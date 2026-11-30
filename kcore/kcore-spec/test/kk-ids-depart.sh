#!/usr/bin/env bash
# Exercise the full-id checker's findings on a scratch registry and catalogue.
set -euo pipefail
cd "$(dirname "$0")/.."
scratch=$(mktemp -d)
trap 'rm -rf "$scratch"' EXIT
mkdir -p "$scratch/texts/sample" "$scratch/texts/withrest" "$scratch/cases"
printf '[[reading]]\nname = "%s"\n' chosen other > "$scratch/texts/sample/entry.toml"
registry="$scratch/registry.toml"
expected="$scratch/expected"
evidence='evidence = "kcore/open-points.toml:1"'
departure="{ source = \"llvm\", outcome = \"abort\", relation = \"departs\", mutant = \"abort\", $evidence }"
unmeasured='{ source = "text", outcome = "unmeasured" }'

# Each row decides a separate point. Compare the complete findings, including the bad column's index.
row() {
    printf '[[parameter]]\nname = "%s"\npoint = "%s"\nentry = "kk:sample"\n' "$1" "$1" >> "$registry"
    printf '%s\n' "${@:2}" >> "$registry"
}
decided() { row "$1" 'status = "decided"' 'default = "chosen"' "${@:2}"; }
expect() { printf '%s\tkk:sample\tregistry.toml:%s%s\n' "$1" "$2" "${3:-}" >> "$expected"; }
bad_column() {
    decided "$1" 'kind = "depart"' "columns = [$departure, $3]"
    expect "$2" "$1" '.columns[1]'
}

decided plain
row shared 'status = "decided"' 'policy = "by-instance"' 'picks = ["chosen", "other"]' 'kind = "depart"' \
    "columns = [$departure, ${departure/llvm/haskell}, $unmeasured,
      { source = \"kompile\", outcome = \"chosen\", relation = \"agrees\", evidence = \"kcore/open-points.toml\" },
      { source = \"krust\", outcome = \"open\", relation = \"unsettled\", $evidence }]"
decided kind-only 'kind = "depart"'
expect reg-kind kind-only
decided columns-only "columns = [$departure]"
expect reg-kind columns-only
decided unknown-kind 'kind = "other"' "columns = [$departure]"
expect reg-kind unknown-kind
row undecided 'status = "undecided"' 'kind = "depart"' "columns = [$departure]"
expect reg-depart-status undecided
row no-picks 'status = "decided"' 'policy = "by-instance"' 'kind = "depart"' "columns = [$departure]"
expect reg-depart-status no-picks
decided two-choices 'policy = "by-instance"' 'picks = ["chosen", "other"]' 'kind = "depart"' "columns = [$departure]"
expect reg-depart-status two-choices
row scalar-picks 'status = "decided"' 'policy = "by-instance"' 'picks = "chosen"' 'kind = "depart"' "columns = [$departure]"
expect reg-depart-status scalar-picks
expect reg-default scalar-picks
decided scalar 'kind = "depart"' 'columns = "text"'
expect reg-columns scalar
decided none-depart 'kind = "depart"' "columns = [$unmeasured]"
expect reg-no-departure none-depart
bad_column scalar-column reg-columns '"text"'
bad_column extra-field reg-columns '{ source = "text", outcome = "unmeasured", readings = [] }'
bad_column unknown-source reg-source "${unmeasured/text/kcore-theory}"
bad_column duplicate-source reg-source "${unmeasured/text/llvm}"
bad_column missing-outcome reg-outcome '{ source = "text" }'
bad_column unmeasured-relation reg-unmeasured '{ source = "text", outcome = "unmeasured", relation = "agrees" }'
bad_column unmeasured-mutant reg-unmeasured '{ source = "text", outcome = "unmeasured", mutant = "abort" }'
bad_column unmeasured-evidence reg-unmeasured "{ source = \"text\", outcome = \"unmeasured\", $evidence }"
bad_column missing-relation reg-relation "{ source = \"text\", outcome = \"chosen\", $evidence }"
bad_column unknown-relation reg-relation "{ source = \"text\", outcome = \"chosen\", relation = \"other\", $evidence }"
agree='source = "text", outcome = "chosen", relation = "agrees"'
bad_column missing-evidence reg-evidence "{ $agree }"
bad_column missing-file reg-evidence "{ $agree, evidence = \"kcore/no-such-file\" }"
bad_column absolute-path reg-evidence "{ $agree, evidence = \"$PWD/test/kkids.py\" }"
bad_column bad-line reg-evidence "{ $agree, evidence = \"kcore/open-points.toml:zero\" }"
bad_column missing-mutant reg-mutant "{ source = \"text\", outcome = \"abort\", relation = \"departs\", $evidence }"

# rest is decided only where the entry has a [[reading]] rest (a8, 2026-11-30, withdrawing the departure
# exemption of 2026-11-28): no row may decide it without one, by default or as a pick, a departure included.
row rest-depart 'status = "decided"' 'default = "rest"' 'kind = "depart"' "columns = [$departure]"
printf 'reg-default\tkk:sample#rest\tregistry.toml:rest-depart\n' >> "$expected"
row rest-pick 'status = "decided"' 'policy = "by-instance"' 'picks = ["chosen", "rest"]' 'kind = "depart"' "columns = [$departure]"
printf 'reg-default\tkk:sample#rest\tregistry.toml:rest-pick\n' >> "$expected"
row rest-plain 'status = "decided"' 'default = "rest"'
printf 'reg-default\tkk:sample#rest\tregistry.toml:rest-plain\n' >> "$expected"
# A row deciding rest where the entry has the reading rest is no finding.
printf '[[reading]]\nname = "%s"\n' chosen other rest > "$scratch/texts/withrest/entry.toml"
printf '[[parameter]]\nname = "rest-read"\npoint = "rest-read"\nentry = "kk:withrest"\nstatus = "decided"\ndefault = "rest"\nkind = "depart"\ncolumns = [%s]\n' "$departure" >> "$registry"

# An alternative only an implementation shows is no reading (a8, 2026-11-30): a departure may not decide it,
# even where a measured kompile, haskell or llvm column agrees with it, nor where only krust shows it, nor
# where the column is unmeasured or departs, nor on a plain row.
impl="{ source = \"llvm\", outcome = \"shown\", relation = \"agrees\", $evidence }"
text_departs="{ source = \"text\", outcome = \"chosen\", relation = \"departs\", mutant = \"chosen\", $evidence }"
row impl-depart 'status = "decided"' 'default = "shown"' 'kind = "depart"' "columns = [$text_departs, $impl]"
printf 'reg-default\tkk:sample#shown\tregistry.toml:impl-depart\n' >> "$expected"
row impl-pick 'status = "decided"' 'policy = "by-instance"' 'picks = ["chosen", "shown"]' 'kind = "depart"' "columns = [$text_departs, $impl]"
printf 'reg-default\tkk:sample#shown\tregistry.toml:impl-pick\n' >> "$expected"
row impl-krust 'status = "decided"' 'default = "shown"' 'kind = "depart"' "columns = [$text_departs, ${impl/llvm/krust}]"
printf 'reg-default\tkk:sample#shown\tregistry.toml:impl-krust\n' >> "$expected"
row impl-departs 'status = "decided"' 'default = "shown"' 'kind = "depart"' "columns = [{ source = \"llvm\", outcome = \"shown\", relation = \"departs\", mutant = \"shown\", $evidence }]"
printf 'reg-default\tkk:sample#shown\tregistry.toml:impl-departs\n' >> "$expected"
row impl-unmeasured 'status = "decided"' 'default = "shown"' 'kind = "depart"' "columns = [$text_departs, { source = \"llvm\", outcome = \"unmeasured\" }]"
printf 'reg-default\tkk:sample#shown\tregistry.toml:impl-unmeasured\n' >> "$expected"
row impl-plain 'status = "decided"' 'default = "shown"'
printf 'reg-default\tkk:sample#shown\tregistry.toml:impl-plain\n' >> "$expected"

python3 -I test/kkids.py "$scratch" "$registry" /dev/null "$expected"
