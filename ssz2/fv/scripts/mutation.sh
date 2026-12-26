#!/usr/bin/env bash
# Is a wrong model noticed, by a statement or by the tests? Runs the mutants of mutation/mutants
# (docs/MUTATION.md).
#
# Usage: scripts/mutation.sh [-j workers] [-t seconds] [id ...]
#        scripts/mutation.sh -m      print the table of docs/MUTATION.md from mutation/results.tsv
#
#   -j   mutants to run at the same time, 1 to 6 (default 1). Each takes up to 2 GB, 4 threads for
#        Lean and 4 processes for the tests.
#   -t   time limit for a build or for the tests of a mutant (default 900)
#   id   mutants to run, for example T05 V21 (default: all)
#
# The results go to mutation/results.tsv, in the place of earlier ones for the same mutants.
#
# Every mutant is a patch of a copy of the repository, and gets three verdicts.
#
# 1. The build of the proofs. The mutant is
#   noticed    if the build fails in a proof,
#   survived   if the build succeeds,
#   no model   if the changed model does not compile, and the patch says in `Stops:` why,
#   timeout    if it takes too long, and
#   invalid    if the patch does not apply, or the changed model does not compile for another reason.
#
# 2. The claims. A build can also fail because the script of a proof does not fit a changed
# definition, although the statement still holds. So the claims are looked at as well. They are
#   false      if mutation/Check.lean evaluates an instance of a claim to false, or
#              mutation/refutations/<id>.lean proves that a claim is false,
#   hold       if every proof goes through, or does after the changes to the proofs in
#              mutation/repairs/<id>.patch, without anything that scripts/lint.sh rejects, and
#   open       otherwise.
# mutation/witness/<id>.lean, if there is one, evaluates something that the mutant changes. Its
# output has to differ from the one for the original.
#
# 3. The tests: `difftest` and `trace` replay the traces of the Go functions on the changed model, as
# scripts/conformance.sh and scripts/trace.sh do on the original. They
#   notice     if a line of a trace differs,
#   no program if none does, but `trace` does not compile with the mutant, and
#   pass       if all lines are the same.
# For a mutant with a false claim, they stop at the first part of the traces that differs. For the
# others, mutation/results.tsv has the number of lines that differ, by function.
set -uo pipefail
export LC_ALL=C LEAN_NUM_THREADS=4
here="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
mutation="$here/mutation"
scratch="$mutation/build"
base="$scratch/base"
logs="$scratch/logs"
export traces="$scratch/traces"
target=FvSsz2.Proofs.All
workers=1 limit=900 child=

die() { echo "mutation: $*" >&2; exit 1; }

# The value of a header line of a patch: field <id> <name>.
field() { sed -n "/^--- /q; s/^$2: //p" "$mutation/mutants/$1.patch"; }

# All ids: the mutants in the order of the model files, then the controls.
ids() {
  local prefix
  for prefix in B H T R V A C; do (cd "$mutation/mutants" && ls "$prefix"*.patch | sed 's/\.patch$//'); done
}

# The model that a mutant changes, for example Tree.
model_of() { sed -n 's,^+++ b/lean/FvSsz2/Model/\(.*\)\.lean$,\1,p' "$mutation/mutants/$1.patch"; }

# The first three of a list of claims, and how many more there are.
shorten() {
  awk -F', ' '{ shown = NF > 4 ? 3 : NF
    for (i = 1; i <= shown; i++) printf "%s%s", (i > 1 ? ", " : ""), $i
    if (NF > shown) printf " and %d more", NF - shown }' <<< "$1"
}

table() {
  local id name verdict first failing false_claims witness claims tests lines fault
  echo '| Id | Model, Go line | Fault | Build | Claims | Tests |'
  echo '|---|---|---|---|---|---|'
  while IFS='|' read -r id verdict first failing false_claims witness claims tests lines; do
    [ "$verdict" = noticed ] && verdict="noticed in \`${first#FvSsz2.Proofs.}\`"
    [ "$claims" = false ] && claims="false: $(shorten "$false_claims")"
    fault=$(for name in Fault Equivalent Stops; do field "$id" "$name"; done | paste -sd' ')
    echo "| $id | $(model_of "$id"), \`$(field "$id" Go)\` | $fault | $verdict | $claims | $tests |"
  done < <(tail -n +2 "$mutation/results.tsv" | tr '\t' '|')
}

while getopts j:t:m option; do
  case $option in
    j) workers=$OPTARG ;;
    t) limit=$OPTARG ;;
    m) table; exit ;;
    *) die "usage: mutation.sh [-j workers] [-t seconds] [id ...], or mutation.sh -m" ;;
  esac
done
shift $((OPTIND - 1))
[[ $workers =~ ^[1-6]$ ]] || die "-j takes 1 to 6 workers"
[[ $limit =~ ^[1-9][0-9]*$ ]] || die "-t takes a number of seconds"
if [ $# -gt 0 ]; then selected=("$@"); else mapfile -t selected < <(ids); fi
for id in "${selected[@]}"; do [ -f "$mutation/mutants/$id.patch" ] || die "no mutant $id"; done

# Copies both Lean packages with their build directories, so that Lake rebuilds only what a patch
# changes, and the scripts: copy <from> <to>. The programs are left out: a program in a copy is one
# that was built from the model of that copy.
copy() {
  mkdir -p "$2" && rsync -a --delete --delete-excluded --exclude=/lean/.lake/build/bin \
    "$1/lean" "$1/ethlibspec" "$1/scripts" "$2/"
}

# Starts a command in the Lean package of a copy, with the time limit, and leaves its process in
# `child`: start <copy> <log> <command>. `timeout` ends what the command has started as well.
start() {
  local dir=$1 log=$2
  shift 2
  (cd "$dir/lean" && exec timeout -k 10 "$limit" "$@") > "$log" 2>&1 &
  child=$!
}

# The same, and waits for the command.
limited() { start "$@"; wait "$child"; }

# Runs Lean without Lake in a copy whose models are built, so that it can run next to a build.
lean_in() {
  local lib=.lake/build/lib/lean how=$1 dir=$2 log=$3
  shift 3
  LEAN_PATH="$dir/lean/$lib:$dir/ethlibspec/$lib" "$how" "$dir" "$log" lean "$@"
}

# Makes the traces of the Go functions, as scripts/conformance.sh and scripts/trace.sh do. They come
# from the Go code alone, so that all mutants share them.
make_traces() {
  local go="$traces/go" tags trace
  rm -rf "$traces" && mkdir -p "$go/difftest" &&
    "$here/scripts/go-source.sh" "$go" &&
    rm -f "$go"/ssz2/*_test.go && cp "$here"/go/trace/*_test.go "$go/ssz2/" &&
    cp "$here"/go/difftest/{main,trace_*,permutation_*}.go "$go/difftest/" || return
  for tags in export export_amd64 export_purego; do
    cp "$here/go/difftest/$tags.go" "$go/ssz2/difftest_$tags.go" || return
  done
  export GOTOOLCHAIN=auto
  (cd "$go" && go build -tags purego -o "$traces/generic" ./difftest &&
    go build -o "$traces/avx2" ./difftest) || return
  for tags in generic avx2; do "$traces/$tags" "$traces/$tags.jsonl" "$tags" || return; done
  for tags in amd64 purego; do
    trace="$traces/$tags"
    (cd "$go" && SSZ2_TRACE="$trace" SSZ2_SEED=1 go test -tags "${tags#amd64}" ./ssz2/ \
      -run '^TestTrace$' -count=1) || return
    # Every part has lines of almost every function.
    awk -v d="$trace" '{ print > sprintf("%s-%02d", d, NR % 64) }' "$trace" || return
  done
  { echo difftest
    paste -d'\n' <(cd "$traces" && ls amd64-*) <(cd "$traces" && ls purego-*); } > "$traces/parts"
}

# Replays a part of the traces on the model of a copy: replay <copy> <log> <part>. If a line differs
# and a claim is known to be false, there is nothing more to find out.
replay() {
  local bin="$1/lean/.lake/build/bin" out="$2.replay/$3"
  [ -e "$2.differs" ] && grep -q '^[A-Z]' "$2.claims" && return
  case $3 in
    difftest) "$bin/difftest" "$traces/generic.jsonl" "$traces/avx2.jsonl" ;;
    amd64-*) "$bin/trace" "$traces/$3" ;;
    # The build without assembly has the hashPairs of hash_generic.go.
    purego-*) "$bin/trace" "$traces/$3" generic ;;
  esac > "$out" 2>&1
  [ $? = 1 ] && grep -qE '^(TOTAL|difftest total)' "$out" && touch "$2.differs"
  return 0
}
export -f replay

# Starts the tests of a copy whose models are built: start_tests <copy> <log> <processes>.
start_tests() {
  local dir=$1 log=$2 parts="$2.parts"
  rm -rf "$log.replay" "$log.differs" && mkdir -p "$log.replay"
  limited "$dir" "$log.programs" lake build difftest trace
  cp "$traces/parts" "$parts"
  [ -x "$dir/lean/.lake/build/bin/trace" ] || sed -i '/^difftest$/!d' "$parts"
  start "$dir" "$log.tests" xargs -a "$parts" -P "$3" -I{} \
    bash -c 'replay "$@"' _ "$dir" "$log" {}
}

# The verdict of the tests, when they are done, and the number of lines that differ, by function:
# result_of_tests <log>.
result_of_tests() {
  local log=$1 differ verdict ended
  # `trace` writes "<function> <n> lines, <m> differ", and `difftest` a total only.
  differ=$(cat "$log.replay"/* | awk '
    /^[a-z0-9]+ [0-9]+ lines, [0-9]+ differ$/ && $4 > 0 { n[$1] += $4 }
    /^difftest total: / && $5 > 0 { n["difftest"] = $5 }
    END { for (f in n) print f, n[f] }' | sort | paste -sd, | sed 's/,/, /g')
  ended=$(grep -lE '^(TOTAL|difftest total)' "$log.replay"/* | wc -l)
  if [ -n "$differ" ]; then verdict=notice
  elif [ "$ended" != "$(wc -l < "$log.parts")" ]; then verdict=stopped
  elif [ "$ended" = 1 ]; then verdict='no program'
  else verdict=pass; fi
  # The numbers mean something only if the tests did not stop early.
  [ "$ended" = "$(wc -l < "$log.parts")" ] || differ=-
  [ -s "$log.parts" ] && ! grep -q '^amd64' "$log.parts" && differ="${differ:+$differ, }trace does not compile"
  printf '%s\t%s' "$verdict" "$differ"
}

# Runs one mutant in the copy of a worker: run <copy> <id>.
run() {
  local dir=$1 id=$2 log="$logs/$2" model check tests verdict first='' failing='' false_claims=''
  local witness=- claims=- noticed=$'-\t'
  copy "$base" "$dir"
  model=$(model_of "$id")
  if ! patch -s -p1 -F0 -d "$dir" < "$mutation/mutants/$id.patch" > "$log.patch" 2>&1; then
    verdict=invalid
  elif ! limited "$dir" "$log.models" lake build FvSsz2.Claims; then
    # Without a model there is nothing to prove and nothing to test.
    verdict=invalid
    [ -n "$(field "$id" Stops)" ] && grep -qx -- "- FvSsz2.Model.$model" "$log.models" &&
      verdict='no model'
  elif [ -n "$(field "$id" Stops)" ]; then
    verdict=invalid
  else
    : > "$log.claims"
    start_tests "$dir" "$log" 4
    tests=$child
    # The check takes one of the four threads.
    lean_in start "$dir" "$log.claims" --run "$mutation/Check.lean" "$model"
    check=$child
    LEAN_NUM_THREADS=3 limited "$dir" "$log.build" lake build "$target"
    case $? in 0) verdict=survived ;; 124 | 137) verdict=timeout ;; *) verdict=noticed ;; esac
    wait "$check"
  fi
  if [ "$verdict" = noticed ]; then
    # Lake goes on with the modules that do not depend on a failed one. The first is the first in
    # the order of the imports, which does not depend on how long the modules take.
    failing=$(sed -n 's/^- \(FvSsz2\.[A-Za-z0-9.]*\).*/\1/p' "$log.build")
    failing=$(grep -Fx "$failing" "$scratch/modules")
    first=${failing%%$'\n'*}
    # A crash is not an error of a proof.
    [ -n "$first" ] && ! grep 'exited with code' "$log.build" | grep -qv 'code 1$' || verdict=invalid
  fi
  if [ -n "${tests-}" ]; then
    claims=open
    false_claims=$(grep -E '^[A-Z][A-Za-z0-9]*$' "$log.claims" | paste -sd, | sed 's/,/, /g')
    if [ -f "$mutation/witness/$id.lean" ]; then
      lean_in limited "$dir" "$log.witness" "$mutation/witness/$id.lean"
      cmp -s "$log.witness" "$logs/$id.original" && witness=same || witness=differs
    fi
    if [ -n "$false_claims" ]; then
      claims=false
      # Every claim is proved for a mutant that survives, so that this is an error of the check.
      [ "$verdict" = survived ] && claims=contradiction
    elif [ "$(tail -n 1 "$log.claims")" != done ]; then
      claims=unchecked
    elif [ "$verdict" = survived ]; then
      claims=hold
    elif [ -f "$mutation/refutations/$id.lean" ]; then
      # Its last line prints the axioms of the theorem `not_<claim>`.
      lean_in limited "$dir" "$log.refutation" "$mutation/refutations/$id.lean" &&
        ! grep -q sorryAx "$log.refutation" && claims=false &&
        false_claims=$(sed -n "s/^'not_\([A-Za-z0-9]*\)' depends on.*/\1/p" "$log.refutation")
    elif [ -f "$mutation/repairs/$id.patch" ]; then
      patch -s -p1 -F0 -d "$dir" < "$mutation/repairs/$id.patch" > "$log.patch" 2>&1 &&
        limited "$dir" "$log.repair" lake build "$target" &&
        "$dir/scripts/lint.sh" > "$log.lint" && claims=hold
    fi
    wait "$tests"
    noticed=$(result_of_tests "$log")
  fi
  printf '%s\t%s\t%s\t%s\t%s\t%s\t%s\t%s\n' "$id" "$verdict" "$first" "$(paste -sd' ' <<< "$failing")" \
    "$false_claims" "$witness" "$claims" "$noticed" > "$scratch/results/$id"
  printf '%s  %-8s  %-24s  tests: %-10s  claims: %s\n' "$id" "$verdict" "${first#FvSsz2.Proofs.}" \
    "${noticed%%$'\t'*}" "$claims${false_claims:+ ($false_claims)}"
}

# Takes mutants that no other worker has taken, until none is left: worker <number>.
worker() {
  local id
  trap 'kill $(jobs -p) 2> /dev/null; exit 130' INT TERM
  for id in "${selected[@]}"; do
    mkdir "$scratch/taken/$id" 2> /dev/null && run "$scratch/worker$1" "$id"
  done
}

rm -rf "$scratch/taken" "$scratch/results" "$logs"
mkdir -p "$scratch/taken" "$scratch/results" "$logs"
trap 'kill $(jobs -p) 2> /dev/null; wait; exit 130' INT TERM

# Nothing can be said about a mutant unless the original builds, and passes the check and the tests.
make_traces > "$logs/original.traces" 2>&1 || die "no traces of the Go code, see $logs/original.traces"
copy "$here" "$base"
limited "$base" "$logs/original.build" lake build "$target" ||
  die "the original does not build, see $logs/original.build"
start_tests "$base" "$logs/original" $((4 * workers))
tests=$child
lean_in limited "$base" "$logs/original.claims" --run "$mutation/Check.lean"
[ "$(cat "$logs/original.claims")" = done ] ||
  die "mutation/Check.lean fails for the original, see $logs/original.claims"
for id in "${selected[@]}"; do
  repair="$mutation/repairs/$id.patch"
  [ -f "$repair" ] && grep '^+++' "$repair" |
    grep -qvE '^\+\+\+ b/lean/FvSsz2/Proofs/([^A]|A[^l])' && die "$repair changes more than proofs"
  [ -f "$mutation/witness/$id.lean" ] || continue
  lean_in limited "$base" "$logs/$id.original" "$mutation/witness/$id.lean" ||
    die "mutation/witness/$id.lean fails for the original, see $logs/$id.original"
done
wait "$tests"
[ "$(result_of_tests "$logs/original")" = $'pass\t' ] ||
  die "the tests do not pass for the original, see $logs/original.replay"
cat "$logs/original.replay"/* | awk '/^TOTAL/ { n += $2 } /^difftest total/ { n += $3 }
  END { print "original: every claim checked, " n " lines of traces, none differs" }'
# The modules, each after the ones that it imports.
(cd "$base/lean" && find FvSsz2 -name '*.lean' | sort | while read -r file; do
  module=$(tr / . <<< "${file%.lean}")
  echo "$module $module"
  sed -n "s/^import \(FvSsz2\..*\)/\1 $module/p" "$file"
done | tsort) > "$scratch/modules"

for ((n = 1; n <= workers; n++)); do worker "$n" & done
wait

results=$(for id in "${selected[@]}"; do cat "$scratch/results/$id"; done)
{ printf 'id\tbuild\tfirst module\tfailing modules\tfalse claims\twitness\tclaims\ttests\tlines that differ\n'
  for id in $(ids); do
    cat "$scratch/results/$id" 2> /dev/null || grep "^$id"$'\t' "$mutation/results.tsv" 2> /dev/null
  done; } > "$scratch/results.tsv"
mv "$scratch/results.tsv" "$mutation/results.tsv"
echo "$results" | awk -F'\t' '
  { kind = $1 ~ /^C/ ? "controls" : "mutants"
    count[kind]++
    count[kind, $2]++
    claims = $2 == "invalid" ? $2 : $7
    count[kind, claims, $8]++
    names[kind, claims, $8] = names[kind, claims, $8] " " $1
    if ($2 == "timeout" || $2 == "invalid" || $7 == "contradiction" || $7 == "unchecked" ||
        $6 == "same" || $8 == "stopped") {
      print "to look at: " $1 " (" $2 ", claims " $7 ", witness " $6 ", tests " $8 ")"; bad = 1 } }
  # How many mutants have these two verdicts, and which ones if asked for.
  function group(kind, claims, tests, text, list) {
    if (count[kind, claims, tests])
      printf "    %4d  %s%s\n", count[kind, claims, tests], text, list ? ":" names[kind, claims, tests] : "" }
  function total(kind, order, i, n, text) {
    if (!count[kind]) return
    printf "%s: %d. The build fails in a proof for %d and succeeds for %d, %d have no model, %d timeouts, %d invalid\n",
      kind, count[kind], count[kind, "noticed"], count[kind, "survived"], count[kind, "no model"],
      count[kind, "timeout"], count[kind, "invalid"]
    n = split("false open hold", order, " ")
    text["false"] = "a claim is false"; text["open"] = "open"; text["hold"] = "every claim holds"
    for (i = 1; i <= n; i++) {
      group(kind, order[i], "notice", text[order[i]] ", the tests notice", order[i] != "false")
      group(kind, order[i], "no program", text[order[i]] ", the tests do not compile", 1)
      group(kind, order[i], "pass", text[order[i]] ", the tests pass", 1) }
    group(kind, "-", "-", "no model", 1) }
  END { total("mutants"); total("controls"); exit bad }'
