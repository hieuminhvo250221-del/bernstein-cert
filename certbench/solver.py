"""Untrusted search. Only the generated Lean theorems certify answers."""

from __future__ import annotations

from dataclasses import dataclass
from fractions import Fraction as Q
from typing import Literal

Controls = tuple[Q, Q, Q, Q]
Band = tuple[Q, Q]


@dataclass(frozen=True)
class Problem:
    power: Controls
    band: Band

    def __post_init__(self):
        if len(self.power) != 4 or len(self.band) != 2:
            raise ValueError("expected four power coefficients and two bounds")
        if not all(isinstance(x, Q) for x in (*self.power, *self.band)):
            raise TypeError("use Fraction for all inputs")
        if self.band[0] > self.band[1]:
            raise ValueError("reversed band")

    def at(self, x: Q) -> Q:
        a, b, c, d = self.power
        return ((d*x + c)*x + b)*x + a

    def controls(self) -> Controls:
        a, b, c, d = self.power
        return a, a + b/3, a + (2*b + c)/3, a + b + c + d


@dataclass(frozen=True)
class Tree:
    children: tuple[Tree, Tree] | None = None

    def leaves(self) -> int:
        return sum(c.leaves() for c in self.children) if self.children else 1

    def depth(self) -> int:
        return 1 + max(c.depth() for c in self.children) if self.children else 0


@dataclass(frozen=True)
class Result:
    status: Literal["proved", "refuted", "unknown"]
    tree: Tree | None = None
    cut: Q | None = None
    point: Q | None = None


def split(p: Controls, r: Q) -> tuple[Controls, Controls]:
    """Triangular interpolation, independent of Lean's expanded expressions."""
    a, b, c, d = p

    def mix(u: Q, v: Q) -> Q:
        return u + r*(v-u)

    ab, bc, cd = mix(a, b), mix(b, c), mix(c, d)
    abc, bcd = mix(ab, bc), mix(bc, cd)
    joint = mix(abc, bcd)
    return (a, ab, abc, joint), (joint, bcd, cd, d)


def solve(problem: Problem, depth: int, cut: Q | None = None) -> Result:
    """The optional initial rational cut is additional to the dyadic budget."""
    if type(depth) is not int or not 0 <= depth <= 16:
        raise ValueError("depth must be an integer from 0 to 16")
    if cut is not None and (not isinstance(cut, Q) or not 0 < cut < 1):
        raise ValueError("the cut must be a rational strictly between 0 and 1")
    lo, hi = problem.band

    def visit(p: Controls, a: Q, b: Q, n: int, first: Q | None = None) -> Result:
        for x, y in ((a, p[0]), (b, p[3])):
            if not lo <= y <= hi:
                return Result("refuted", point=x)
        if first is None:
            if lo <= min(p) and max(p) <= hi:
                return Result("proved", tree=Tree())
            if n == 0:
                return Result("unknown")
        r = first if first is not None else Q(1, 2)
        left, right = split(p, r)
        m = a + r*(b-a)
        budget = n if first is not None else n-1
        s = visit(left, a, m, budget)
        if s.status == "refuted":
            return s
        # An inconclusive left subtree must not hide a violation on the right.
        t = visit(right, m, b, budget)
        if t.status == "refuted":
            return t
        if s.tree and t.tree:
            return Result("proved", tree=Tree((s.tree, t.tree)), cut=first)
        return Result("unknown")

    return visit(problem.controls(), Q(0), Q(1), depth, cut)
