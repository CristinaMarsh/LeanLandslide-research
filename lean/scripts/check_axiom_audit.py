"""Check exact audit-name coverage and an explicit foundational allowlist."""
import re
import sys
from pathlib import Path

ALLOWED = {"propext", "Classical.choice", "Quot.sound"}

def check(source, log):
    names = re.findall(r"^#print axioms\s+(\S+)\s*$", source, re.M)
    if not names or len(set(names)) != len(names):
        raise ValueError("Missing or repeated audit directives")
    observed = {}
    for line in log.splitlines():
        if "depends on axioms:" in line:
            m = re.fullmatch(r"'([^']+)' depends on axioms: \[([^\]]*)\]", line.strip())
            if not m:
                raise ValueError(f"Malformed audit line: {line}")
            name, deps = m.groups()
            dependencies = {x.strip() for x in deps.split(",") if x.strip()}
        elif "does not depend on any axioms" in line:
            m = re.fullmatch(r"'([^']+)' does not depend on any axioms", line.strip())
            if not m:
                raise ValueError(f"Malformed audit line: {line}")
            name, dependencies = m.group(1), set()
        else:
            continue
        if name in observed or not dependencies <= ALLOWED:
            raise ValueError(f"Duplicate theorem or disallowed dependencies: {name}: {dependencies}")
        observed[name] = dependencies
    if set(names) != set(observed):
        raise ValueError(f"Audit coverage mismatch: missing={set(names)-set(observed)}, unexpected={set(observed)-set(names)}")
    return len(observed)

if __name__ == "__main__":
    n = check(Path(sys.argv[1]).read_text(), Path(sys.argv[2]).read_text())
    print(f"Verified {n} audit names; all dependencies are allowed.")
