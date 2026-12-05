/-
Copyright 2026 Alp Albayrak. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Set.Card
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
public import Mathlib.Tactic

@[expose] public section

/-!
# Erdős Problem 210 at seven points: $f(7) = 3$

Let $f(n)$ be the least number of ordinary lines (lines through exactly two of the points) over
all sets of $n$ points in the plane, not all on a line
([erdosproblems.com/210](https://www.erdosproblems.com/210)). Kelly and Moser proved
$f(n) \ge 3n/7$ and gave a seven-point configuration with three ordinary lines, so $f(7) = 3$.

The notation `ℝ²` and the definition `EuclideanGeometry.ordinaryLines` are copied verbatim from
`FormalConjecturesForMathlib/Geometry/2d.lean` and
`FormalConjecturesForMathlib/Geometry/OrdinaryLines.lean`; the definition `Erdos210.f` and the
statement are copied verbatim from `FormalConjectures/ErdosProblems/210.lean`, all in
`google-deepmind/formal-conjectures`. Everything else is Mathlib.

*References:*
- [KeMo58] Kelly, L. M. and Moser, W. O. J., *On the number of ordinary lines determined by
  n points*. Canadian Journal of Mathematics 10 (1958), 210–219.
-/

scoped[EuclideanGeometry] notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

namespace EuclideanGeometry

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The distinct ordinary lines of a finite point set. The image removes duplicate lines. -/
noncomputable def ordinaryLines (s : Finset V) : Finset (AffineSubspace ℝ V) := by
  classical
  exact (((s ×ˢ s).filter fun p => p.1 ≠ p.2).image
    fun p => line[ℝ, p.1, p.2]).filter fun L => (s.filter fun p => p ∈ L).card = 2

end EuclideanGeometry

namespace Erdos210

open EuclideanGeometry Filter

/-- The sharp ordinary-line guarantee for noncollinear sets of $n$ points.
For $n<3$, there are no such configurations, and the infimum is $0$. -/
noncomputable def f (n : ℕ) : ℕ :=
  sInf {m : ℕ | ∃ s : Finset ℝ²,
    s.card = n ∧ ¬ Collinear ℝ (s : Set ℝ²) ∧ (ordinaryLines s).card = m}

/-- Kelly and Moser [KeMo58] give a seven-point configuration with three ordinary
lines, attaining their lower bound at $n=7$.

This is `Erdos210.erdos_210.variants.seven` of `google-deepmind/formal-conjectures`
(`FormalConjectures/ErdosProblems/210.lean`). -/
theorem erdos_210.variants.seven : f 7 = 3 := by
  sorry

end Erdos210
