# Adds up the pieces written by run8.sh and prints t(8), c(8), p(8) with the built-in consistency checks.
import re, sys
d = sys.argv[1] if len(sys.argv) > 1 else "res8"
T8, P8 = 642779354, 431723379
t = p = seen = 0; E = [0] * 8
for r in range(32):
    s = open(f"{d}/t_{r}.txt").read()
    m = re.search(r"shortcut:\s+t = (\d+)\s+p = (\d+)", s); t += int(m.group(1)); p += int(m.group(2))
    seen += int(re.search(r"full operators seen = (\d+)", s).group(1))
    E = [a + b for a, b in zip(E, map(int, re.search(r"E\[k\] from extensions:((?: \d+)+)", s).group(1).split()))]
pp = sub = 0
for r in range(8):
    m = re.search(r"PP = (\d+)\s+\(subset operators seen = (\d+)\)", open(f"{d}/pp_{r}.txt").read()); pp += int(m.group(1)); sub += int(m.group(2))
xs = open(f"{d}/x.txt").read()
X = int(re.search(r"X \(formula\) = (\d+)", xs).group(1))
Ee = list(map(int, re.search(r"E\[k\] from e\(\.,\.\):\s+((?:\d+ ?)+)", xs).group(1).split()))
c = t + 2 * X + pp
print("t(8) =", t); print("c(8) =", c, "  (X =", X, " PP =", pp, ")"); print("p(8) =", p)
print("checks: all 8-point topologies seen:", seen == T8, "| subset operators seen:", sub == 82564031,
      "| up-closed counts agree two ways:", E == Ee, "| parity t, c, p:", t % 2 == T8 % 2, c % 2 == (T8 + sub) % 2, p % 2 == P8 % 2)
