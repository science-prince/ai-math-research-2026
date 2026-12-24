# Reproduction

Use Lean 4.33.1, strict trust 0, one thread. From this packet:

    sha256sum -c SHA256SUMS
    lean --stdin --trust=0 --threads=1 -DwarningAsError=true < Core.lean > /tmp/mo111568-axioms.log
    diff -u AXIOMS.txt /tmp/mo111568-axioms.log
    python3 -I -B replay.py

The named axioms are only propext, Classical.choice and Quot.sound, or none. No sorry, extra axiom, or native_decide. replay.py exact integer assertions precede reported diagnostics, and the 768-bit numeric logs/integrals are floating displays. Modest machine/platform rounding variation in the displayed last decimals is possible.
