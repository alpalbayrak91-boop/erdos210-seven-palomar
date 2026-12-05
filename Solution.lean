/-
Copyright 2026 Alp Albayrak. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Erdos210Seven

@[expose] public section

/-!
# Erdős Problem 210 at seven points: $f(7) = 3$, proved

The statement is that of `Challenge.lean`; the proof is in `Erdos210Seven.Seven`.
-/

namespace Erdos210

/-- Kelly and Moser [KeMo58] give a seven-point configuration with three ordinary
lines, attaining their lower bound at $n=7$.

This is `Erdos210.erdos_210.variants.seven` of `google-deepmind/formal-conjectures`
(`FormalConjectures/ErdosProblems/210.lean`). -/
theorem erdos_210.variants.seven : f 7 = 3 :=
  f_seven_eq_three

end Erdos210
