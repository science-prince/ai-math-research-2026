#!/usr/bin/env python3
"""Rebuild exact stock stdin, locally; no service/job triggers.
Pass a checkout of the research archive at 1e4ab3e79a0850527b90daeceb2facf61c34e003.
Run: python3 recreate_joined.py THAT_CHECKOUT | lean --threads=1 --stdin
"""
import hashlib
from pathlib import Path
import re
import subprocess
import sys

old = Path(sys.argv[1])/"research"/"mse-3202090"/"20261230-cubic-determinant-weighted-limit-lean"/"replay.py"
prefix = subprocess.check_output([sys.executable,str(old)])
assert hashlib.sha256(prefix).hexdigest()=="5cc28abf510f07d30d9bfdf59e17f5c50ae131cfd5b99f5fb18cfbd1dd10a433"
prefix=re.sub(br"(?m)^#print axioms [^\n]*$",b"",prefix)
data = prefix+(Path(__file__).resolve().parent/"exact-appended-modules.init.lean.txt").read_bytes()
assert hashlib.sha256(data).hexdigest()=="e762b51f3650bd557b7222f777f41e9ef04ffe53c99feb07dd7dfa5c66ec9cb2"
sys.stdout.buffer.write(data)
