import json
import unittest
from fractions import Fraction as Q
from itertools import product
from pathlib import Path

from certbench.__main__ import generate
from certbench.emit import theorem
from certbench.solver import Problem, Result, solve, split


def problem(power, band):
    return Problem(tuple(map(Q, power)), tuple(map(Q, band)))


def bernstein(p, x):
    a, b, c, d = p
    return a*(1-x)**3 + 3*b*x*(1-x)**2 + 3*c*x*x*(1-x) + d*x**3


def mesh(p):
    return max(abs(x-y) for x, y in zip(p, p[1:]))


class Properties(unittest.TestCase):
    def test_basis_and_subdivision(self):
        for coeff in product(range(-1, 2), repeat=4):
            p = problem(coeff, [-4, 4])
            controls = p.controls()
            for r in [Q(1, 3), Q(1, 2), Q(3, 4)]:
                left, right = split(controls, r)
                self.assertEqual(left[-1], right[0])
                self.assertLessEqual(mesh(left), r*mesh(controls))
                self.assertLessEqual(mesh(right), (1-r)*mesh(controls))
                for x in [Q(0), Q(2, 5), Q(1)]:
                    self.assertEqual(bernstein(left, x), p.at(r*x))
                    self.assertEqual(bernstein(right, x), p.at(r+(1-r)*x))

    def test_exhaustive_small_inputs(self):
        for coeff in product(range(-2, 3), repeat=4):
            p = problem(coeff, [-1, 1])
            r = solve(p, 3)
            if r.status == "proved":
                self.assertLessEqual(r.tree.depth(), 3)
                self.assertTrue(all(abs(p.at(Q(i, 17))) <= 1 for i in range(18)))
                self.assertEqual(solve(p, 4).status, "proved")
            elif r.status == "refuted":
                self.assertTrue(0 <= r.point <= 1)
                self.assertGreater(abs(p.at(r.point)), 1)
            else:
                self.assertTrue(all(abs(p.at(Q(i, 8))) <= 1 for i in range(9)))

    def test_non_dyadic_zero(self):
        p = problem([1, -6, 9, 0], [0, 4])
        self.assertEqual(solve(p, 16).status, "unknown")
        self.assertEqual(solve(p, 0, Q(1, 3)).tree.leaves(), 2)

    def test_shallow_unknown_does_not_mask_right_violation(self):
        # At x = 0, 1/4, 1/2, 3/4, 1 the values are 1, -1, 1, 3, 1.
        p = problem([1, "-64/3", 64, "-128/3"], [-1, 1])
        self.assertEqual(solve(p, 2).point, Q(3, 4))

    def test_grid_trap(self):
        p = problem(["4355/4", -8448, 16384, 0], [0, 9025])
        self.assertTrue(all(p.at(Q(i, 64)) >= 0 for i in range(65)))
        self.assertEqual(solve(p, 6).status, "unknown")
        self.assertEqual(solve(p, 7).point, Q(33, 128))

    def test_input_validation(self):
        with self.assertRaises(ValueError):
            problem([1, 2, 3], [1, 2])
        with self.assertRaises(ValueError):
            problem([0]*4, [2, 1])
        with self.assertRaises(TypeError):
            Problem((0.1, 0, 0, 0), (0, 1))
        for depth, cut in [(-1, None), (17, None), (True, None), (0, Q(0)), (1, Q(1))]:
            with self.assertRaises(ValueError):
                solve(problem([0]*4, [0, 1]), depth, cut)

    def test_no_emission_for_unknown_or_invalid_name(self):
        p = problem([0]*4, [0, 1])
        with self.assertRaises(ValueError):
            theorem("test", p, Result("unknown"))
        with self.assertRaises(ValueError):
            theorem("malformed name", p, solve(p, 0))

    def test_corpus_and_regeneration(self):
        rows = json.loads(Path("cases.json").read_text())
        replay = Path("examples/Replay.lean").read_text(encoding="utf-8")
        self.assertEqual(generate(rows)[0], replay)
        with self.assertRaises(ValueError):
            generate(rows + rows[:1])
        with self.assertRaises(ValueError):
            generate([{**rows[0], "expected": "refuted"}])
        with self.assertRaises(ValueError):
            generate([{**rows[0], "band": [0.1, 1]}])
