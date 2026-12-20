#!/bin/sh
set -eu
cd "$(dirname "$0")"
lake build Challenge Solution Examples
report=$(mktemp)
trap 'rm -f "$report"' EXIT
lake env lean Solution.lean > "$report"
cat "$report"
python3 - "$report" <<'PYTHON'
from pathlib import Path
import re, sys
text = Path(sys.argv[1]).read_text()
expected = {'I55.main', 'I55.ant_main', 'I55.covers', 'I55.exists_possible', 'I55.exists_ant_possible'}
reports = re.findall(r"'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)", text)
assert {name for name, _ in reports} == expected, 'missing or unexpected axiom reports'
for name, used in reports:
    extra = {a.strip() for a in used.split(',') if a.strip()} - {'propext', 'Classical.choice', 'Quot.sound'}
    assert not extra, (name, extra)
for path in [*Path('.').glob('I55*.lean'), Path('Solution.lean'), Path('Examples.lean')]:
    code = re.sub(r'/-.*?-/|--[^\n]*', '', path.read_text(), flags=re.S)
    assert not re.search(r'\b(sorry|admit|axiom|native_decide|unsafe|implemented_by|extern)\b', code), path
print('All five axiom reports and proof-source checks passed')
PYTHON
lake env leanchecker I55Model I55Phase I55Board I55Run I55Layer I55Lift I55Sym I55Main I55AntModel I55Ant
