# Erdős Problem 210 at seven points: $f(7) = 3$, in Lean 4

Let $f(n)$ be the least number of ordinary lines (lines containing exactly two of the points)
determined by $n$ points in the plane, not all on a line.
[Erdős Problem 210](https://www.erdosproblems.com/210) asks whether $f(n) \to \infty$; Motzkin
proved that it does, Kelly and Moser proved $f(n) \ge 3n/7$, and they gave a seven-point
configuration with three ordinary lines. This repository contains a machine-checked proof of

$$f(7) = 3 .$$

The statement is `Erdos210.erdos_210.variants.seven` of
[google-deepmind/formal-conjectures](https://github.com/google-deepmind/formal-conjectures/blob/4cd9f908559b43f5c381bd90efdee87d94377ad2/FormalConjectures/ErdosProblems/210.lean),
where it is stated without proof. The definitions are copied verbatim: `Erdos210.f` from that
file, `EuclideanGeometry.ordinaryLines` from
[`FormalConjecturesForMathlib/Geometry/OrdinaryLines.lean`](https://github.com/google-deepmind/formal-conjectures/blob/4cd9f908559b43f5c381bd90efdee87d94377ad2/FormalConjecturesForMathlib/Geometry/OrdinaryLines.lean)
and the notation `ℝ²` (`EuclideanSpace ℝ (Fin 2)`) from
[`FormalConjecturesForMathlib/Geometry/2d.lean`](https://github.com/google-deepmind/formal-conjectures/blob/4cd9f908559b43f5c381bd90efdee87d94377ad2/FormalConjecturesForMathlib/Geometry/2d.lean).

## Layout

- `Challenge.lean`: the notation, the two definitions and the statement, with `sorry`. This is
  the part to audit.
- `Solution.lean`: the same statement, proved.
- `Erdos210Seven/Defs.lean`: the definitions, with the same imports as `Challenge.lean`.
- `Erdos210Seven/SylvesterGallai.lean`: the Sylvester–Gallai theorem for `ordinaryLines`,
  copied from formal-conjectures (`FormalConjecturesForMathlib/Geometry/OrdinaryLines.lean`).
- `Erdos210Seven/Basic.lean`: the API lemmas about `f` from `FormalConjectures/ErdosProblems/210.lean`.
- `Erdos210Seven/Seven.lean`: the argument.
- `comparator.json`, `formalization.yaml`: [Palomar](https://palomar-registry.org/) metadata.

## The argument

Upper bound: the seven points $(0,0), (6,0), (0,6), (3,0), (0,3), (3,3), (2,2)$ are not collinear,
and every ordinary line they determine is one of three explicit lines, so $f(7) \le 3$.

Lower bound: let $s$ have seven points, not all collinear, and let $ab$ be an ordinary line
(Sylvester–Gallai). If $s \setminus \{a\}$ is collinear, $s$ is a near-pencil and has at least
$6$ ordinary lines. Otherwise $s \setminus \{a\}$ is a noncollinear six-point set, and the same
analysis for four, five and six points, together with a count of how deleting $a$ can create or
destroy ordinary lines, gives at least three ordinary lines of $s$.

## Checking

```text
lake exe cache get
lake build
./scripts/verify-comparator.sh
```

Lean `v4.37.0-rc1`, Mathlib pinned in `lake-manifest.json`. The theorem depends only on
`propext`, `Classical.choice` and `Quot.sound`.

## Provenance and disclosure

The proof in `Erdos210Seven/Seven.lean` was written by AI agents and checked by Lean; no human
edited the Lean source, and no human has reviewed the mathematics line by line. It was first
written for formal-conjectures (pull request google-deepmind/formal-conjectures#9284) and moved
here, unchanged apart from the theorem's name, because long proofs are kept outside that
repository. `Erdos210Seven/SylvesterGallai.lean` and `Erdos210Seven/Basic.lean` are the work of
The Formal Conjectures Authors (Apache-2.0) and keep their copyright notice. Details are in
`formalization.yaml`.

Palomar submissions go through <https://submit.palomar-registry.org/>.

## References

- L. M. Kelly, W. O. J. Moser, *On the number of ordinary lines determined by n points*,
  Canad. J. Math. 10 (1958), 210–219.
- T. S. Motzkin, *The lines and planes connecting the points of a finite set*,
  Trans. Amer. Math. Soc. 70 (1951), 451–464.
