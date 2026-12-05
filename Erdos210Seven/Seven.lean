/-
Copyright 2026 Alp Albayrak. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Erdos210Seven.Basic
public import Erdos210Seven.SylvesterGallai
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Set.Card
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
public import Mathlib.Tactic

@[expose] public section

/-!
# Erdős Problem 210: $f(7) = 3$

The lower bound $f(7) \ge 3$ is a case analysis. Take an ordinary line $ab$ (Sylvester–Gallai). If
the points other than $a$ are collinear, the configuration is a near-pencil and has at least
$n - 1 \ge 3$ ordinary lines. Otherwise the configuration $s \setminus \{a\}$ is noncollinear and
has an ordinary line, which is checked to give further ordinary lines of $s$; the cases $n = 4, 5,
6$ are used along the way. The upper bound $f(7) \le 3$ is the Kelly–Moser configuration
$(0,0), (6,0), (0,6), (3,0), (0,3), (3,3), (2,2)$: every ordinary line of it is one of three
explicit lines.

The proof was written for `google-deepmind/formal-conjectures`; the theorem is stated here as
`Erdos210.f_seven_eq_three`.
-/

namespace Erdos210

open EuclideanGeometry Filter

section
open scoped Classical

private lemma collinear_line (a b : ℝ²) : Collinear ℝ (line[ℝ, a, b] : Set ℝ²) := by
  rw [collinear_iff_exists_forall_eq_smul_vadd]
  refine ⟨a, b -ᵥ a, fun p hp => ?_⟩
  obtain ⟨t, ht⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hp
  exact ⟨t, by simpa [AffineMap.lineMap_apply] using ht.symm⟩

private lemma line_eq_of_mem_mem {a b p q : ℝ²}
    (hp : p ∈ line[ℝ, a, b]) (hq : q ∈ line[ℝ, a, b]) (hpq : p ≠ q) :
    line[ℝ, p, q] = line[ℝ, a, b] :=
  affineSpan_pair_eq_of_mem_of_mem_of_ne hp hq hpq

private lemma eq_of_mem_two_lines {a₁ b₁ a₂ b₂ p q : ℝ²}
    (hne : line[ℝ, a₁, b₁] ≠ line[ℝ, a₂, b₂])
    (hp₁ : p ∈ line[ℝ, a₁, b₁]) (hp₂ : p ∈ line[ℝ, a₂, b₂])
    (hq₁ : q ∈ line[ℝ, a₁, b₁]) (hq₂ : q ∈ line[ℝ, a₂, b₂]) : p = q := by
  by_contra hpq
  exact hne ((line_eq_of_mem_mem hp₁ hq₁ hpq).symm.trans (line_eq_of_mem_mem hp₂ hq₂ hpq))

private lemma eq_of_mem_two_ordinaryLines {s : Finset ℝ²} {L₁ L₂ : AffineSubspace ℝ ℝ²}
    {p q : ℝ²} (h₁ : L₁ ∈ ordinaryLines s) (h₂ : L₂ ∈ ordinaryLines s) (hne : L₁ ≠ L₂)
    (hp₁ : p ∈ L₁) (hp₂ : p ∈ L₂) (hq₁ : q ∈ L₁) (hq₂ : q ∈ L₂) : p = q := by
  obtain ⟨⟨a₁, _, b₁, _, _, rfl⟩, _⟩ := mem_ordinaryLines.mp h₁
  obtain ⟨⟨a₂, _, b₂, _, _, rfl⟩, _⟩ := mem_ordinaryLines.mp h₂
  exact eq_of_mem_two_lines hne hp₁ hp₂ hq₁ hq₂

private lemma mem_ordinaryLines_of_only_two {s : Finset ℝ²} {a b : ℝ²}
    (ha : a ∈ s) (hb : b ∈ s) (hab : a ≠ b)
    (honly : ∀ p ∈ s, p ∈ line[ℝ, a, b] → p = a ∨ p = b) :
    line[ℝ, a, b] ∈ ordinaryLines s := by
  refine mem_ordinaryLines.mpr ⟨⟨a, ha, b, hb, hab, rfl⟩, ?_⟩
  have heq : (s.filter fun p => p ∈ line[ℝ, a, b]) = {a, b} := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · exact fun hp => honly p hp.1 hp.2
    · rintro (hp | hp)
      · rw [hp]; exact ⟨ha, left_mem_affineSpan_pair ℝ a b⟩
      · rw [hp]; exact ⟨hb, right_mem_affineSpan_pair ℝ a b⟩
  simp [heq, hab]

private lemma ordinary_of_erase_not_mem {s : Finset ℝ²} {a : ℝ²} {L : AffineSubspace ℝ ℝ²}
    (hL : L ∈ ordinaryLines (s.erase a)) (haL : a ∉ L) : L ∈ ordinaryLines s := by
  obtain ⟨⟨u, hu, v, hv, huv, rfl⟩, hcard⟩ := mem_ordinaryLines.mp hL
  refine mem_ordinaryLines.mpr ⟨⟨u, Finset.mem_of_mem_erase hu, v, Finset.mem_of_mem_erase hv, huv, rfl⟩, ?_⟩
  have heq : (s.filter fun p => p ∈ line[ℝ, u, v]) = ((s.erase a).filter fun p => p ∈ line[ℝ, u, v]) := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_erase]
    constructor
    · intro ⟨hp, hpL⟩
      exact ⟨⟨fun hpa => haL (hpa ▸ hpL), hp⟩, hpL⟩
    · intro ⟨⟨_, hp⟩, hpL⟩
      exact ⟨hp, hpL⟩
  rw [heq, hcard]

private lemma mem_filter_ordinary_eq_pair {s : Finset ℝ²} {a b : ℝ²}
    (hL : line[ℝ, a, b] ∈ ordinaryLines s) (ha : a ∈ s) (hb : b ∈ s) (hab : a ≠ b) :
    (s.filter fun p => p ∈ line[ℝ, a, b]) = {a, b} := by
  have hcard := (mem_ordinaryLines.mp hL).2
  have hsub : ({a, b} : Finset ℝ²) ⊆ s.filter fun p => p ∈ line[ℝ, a, b] := by
    intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    simp only [Finset.mem_filter]
    rcases hp with hp | hp
    · rw [hp]; exact ⟨ha, left_mem_affineSpan_pair ℝ a b⟩
    · rw [hp]; exact ⟨hb, right_mem_affineSpan_pair ℝ a b⟩
  exact (Finset.eq_of_subset_of_card_le hsub (by rw [hcard, Finset.card_pair hab])).symm

private lemma nearPencil_ordinaryLines_ge {s : Finset ℝ²} {a : ℝ²}
    (ha : a ∈ s) (hs : ¬ Collinear ℝ (s : Set ℝ²))
    (herase : Collinear ℝ ((s.erase a : Finset ℝ²) : Set ℝ²)) :
    (s.erase a).card ≤ (ordinaryLines s).card := by
  let img := (s.erase a).image (fun x => line[ℝ, a, x])
  have hsub : img ⊆ ordinaryLines s := by
    intro L hL
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hL
    have hxa : x ≠ a := (Finset.mem_erase.mp hx).1
    have hxs : x ∈ s := (Finset.mem_erase.mp hx).2
    refine mem_ordinaryLines_of_only_two ha hxs hxa.symm fun p hp hpL => ?_
    by_contra! hne
    have hp' : p ∈ s.erase a := Finset.mem_erase.mpr ⟨hne.1, hp⟩
    have ha_in : a ∈ line[ℝ, x, p] := by
      have heq := line_eq_of_mem_mem (right_mem_affineSpan_pair ℝ a x) hpL (Ne.symm hne.2)
      rw [heq]
      exact left_mem_affineSpan_pair ℝ a x
    apply hs
    refine (collinear_line x p).subset ?_
    intro q hq
    by_cases hqa : q = a
    · rw [hqa]; exact ha_in
    · have hq' : q ∈ (s.erase a : Finset ℝ²) := Finset.mem_erase.mpr ⟨hqa, hq⟩
      exact herase.mem_affineSpan_of_mem_of_ne hx hp' hq' (Ne.symm hne.2)
  have hinj : Set.InjOn (fun x => line[ℝ, a, x]) (s.erase a : Set ℝ²) := by
    intro x hx y hy hxy
    dsimp only at hxy
    by_contra hne
    have hy_in : y ∈ line[ℝ, a, x] := by
      rw [hxy]
      exact right_mem_affineSpan_pair ℝ a y
    have hx_mem := hsub (Finset.mem_image_of_mem _ hx)
    have hxa : x ≠ a := (Finset.mem_erase.mp hx).1
    have hxs : x ∈ s := (Finset.mem_erase.mp hx).2
    have hys : y ∈ s := (Finset.mem_erase.mp hy).2
    have hya : y ≠ a := (Finset.mem_erase.mp hy).1
    have heq := mem_filter_ordinary_eq_pair hx_mem ha hxs hxa.symm
    have hyf : y ∈ ({a, x} : Finset ℝ²) := by
      rw [← heq]
      exact Finset.mem_filter.mpr ⟨hys, hy_in⟩
    simp [hya, Ne.symm hne] at hyf
  calc (s.erase a).card = img.card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ (ordinaryLines s).card := Finset.card_le_card hsub

/-! ### Lower bound 3 ≤ (ordinaryLines s).card for n = 4, 5, 6, 7 -/

private lemma three_ordinary_of_card_four {s : Finset ℝ²}
    (hcard : s.card = 4) (hs : ¬ Collinear ℝ (s : Set ℝ²)) :
    3 ≤ (ordinaryLines s).card := by
  by_cases hcol : ∃ a ∈ s, Collinear ℝ ((s.erase a : Finset ℝ²) : Set ℝ²)
  · obtain ⟨a, ha, herase⟩ := hcol
    have h := nearPencil_ordinaryLines_ge ha hs herase
    rw [Finset.card_erase_of_mem ha, hcard] at h
    exact h
  · push Not at hcol
    have hne : s.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨a, ha⟩ := hne
    let img := (s.erase a).image (fun x => line[ℝ, a, x])
    have hsub : img ⊆ ordinaryLines s := by
      intro L hL
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hL
      have hxa : x ≠ a := (Finset.mem_erase.mp hx).1
      have hxs : x ∈ s := (Finset.mem_erase.mp hx).2
      refine mem_ordinaryLines_of_only_two ha hxs hxa.symm fun p hp hpL => ?_
      by_contra! hne
      have hrem : ∃ q ∈ s, q ≠ a ∧ q ≠ x ∧ q ≠ p := by
        have hsub3 : ({a, x, p} : Finset ℝ²) ⊆ s := by
          intro r hr
          simp only [Finset.mem_insert, Finset.mem_singleton] at hr
          rcases hr with hr | hr | hr <;> (rw [hr]; assumption)
        have hc3 : ({a, x, p} : Finset ℝ²).card = 3 := by
          rw [Finset.card_insert_of_notMem (by simp [hxa.symm, hne.1.symm]), Finset.card_pair (Ne.symm hne.2)]
        have hne_sdiff : (s \ {a, x, p}).Nonempty := by
          rw [← Finset.card_pos, Finset.card_sdiff, Finset.inter_eq_left.mpr hsub3, hcard, hc3]
          omega
        obtain ⟨q, hq⟩ := hne_sdiff
        rw [Finset.mem_sdiff] at hq
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hq
        exact ⟨q, hq.1, hq.2.1, hq.2.2.1, hq.2.2.2⟩
      obtain ⟨q, hqs, hqa, hqx, hqp⟩ := hrem
      apply hcol q hqs
      refine (collinear_line a x).subset ?_
      intro r hr
      have hrs : r ∈ s := (Finset.mem_erase.mp hr).2
      have hrq : r ≠ q := (Finset.mem_erase.mp hr).1
      have heq4 : s = {a, x, p, q} := by
        have hsub4 : ({a, x, p, q} : Finset ℝ²) ⊆ s := by
          intro t ht
          simp only [Finset.mem_insert, Finset.mem_singleton] at ht
          rcases ht with ht | ht | ht | ht <;> (rw [ht]; assumption)
        have hc4 : ({a, x, p, q} : Finset ℝ²).card = 4 := by
          rw [Finset.card_insert_of_notMem (by simp [hxa.symm, hne.1.symm, hqa.symm]),
              Finset.card_insert_of_notMem (by simp [hne.2.symm, hqx.symm]),
              Finset.card_pair hqp.symm]
        exact (Finset.eq_of_subset_of_card_le hsub4 (by rw [hcard, hc4])).symm
      rw [heq4] at hrs
      simp only [Finset.mem_insert, Finset.mem_singleton] at hrs
      rcases hrs with hr | hr | hr | hr
      · rw [hr]; exact left_mem_affineSpan_pair ℝ a x
      · rw [hr]; exact right_mem_affineSpan_pair ℝ a x
      · rw [hr]; exact hpL
      · exact (hrq hr).elim
    have hinj : Set.InjOn (fun x => line[ℝ, a, x]) (s.erase a : Set ℝ²) := by
      intro x hx y hy hxy
      dsimp only at hxy
      by_contra hne
      have hy_in : y ∈ line[ℝ, a, x] := hxy ▸ right_mem_affineSpan_pair ℝ a y
      have hx_mem := hsub (Finset.mem_image_of_mem _ hx)
      have hxa : x ≠ a := (Finset.mem_erase.mp hx).1
      have hxs : x ∈ s := (Finset.mem_erase.mp hx).2
      have hys : y ∈ s := (Finset.mem_erase.mp hy).2
      have hya : y ≠ a := (Finset.mem_erase.mp hy).1
      have heq := mem_filter_ordinary_eq_pair hx_mem ha hxs hxa.symm
      have hyf : y ∈ ({a, x} : Finset ℝ²) := heq ▸ Finset.mem_filter.mpr ⟨hys, hy_in⟩
      simp [hya, Ne.symm hne] at hyf
    have hle : (s.erase a).card ≤ (ordinaryLines s).card := by
      calc (s.erase a).card = img.card := (Finset.card_image_of_injOn hinj).symm
        _ ≤ (ordinaryLines s).card := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem ha, hcard] at hle
    exact hle

private lemma erase_ordinary_bound {s : Finset ℝ²} {a b : ℝ²}
    (ha : a ∈ s) (hb : b ∈ s) (hab : a ≠ b)
    (hL₁ : line[ℝ, a, b] ∈ ordinaryLines s) :
    let s' := s.erase a
    let Oa := (ordinaryLines s').filter (fun L => a ∈ L)
    let Onot := (ordinaryLines s').filter (fun L => a ∉ L)
    (ordinaryLines s').card = Oa.card + Onot.card ∧
    Onot.card + 1 ≤ (ordinaryLines s).card ∧
    2 * Oa.card + 1 ≤ s'.card ∧
    (Oa.biUnion (fun L => s'.filter (fun p => p ∈ L))).card = 2 * Oa.card ∧
    b ∉ Oa.biUnion (fun L => s'.filter (fun p => p ∈ L)) := by
  intro s' Oa Onot
  have hpart : (ordinaryLines s').card = Oa.card + Onot.card :=
    (Finset.card_filter_add_card_filter_not (s := ordinaryLines s') (p := fun L => a ∈ L)).symm
  have hnot_sub : Onot ⊆ (ordinaryLines s).erase line[ℝ, a, b] := by
    intro L hL
    obtain ⟨hLo, haL⟩ := Finset.mem_filter.mp hL
    refine Finset.mem_erase.mpr ⟨?_, ordinary_of_erase_not_mem hLo haL⟩
    intro heq
    exact haL (heq ▸ left_mem_affineSpan_pair ℝ a b)
  have hnot_le : Onot.card + 1 ≤ (ordinaryLines s).card := by
    have h1 := Finset.card_le_card hnot_sub
    rw [Finset.card_erase_of_mem hL₁] at h1
    have hpos : 1 ≤ (ordinaryLines s).card := Finset.card_pos.mpr ⟨line[ℝ, a, b], hL₁⟩
    omega
  have hdisj : (Oa : Set (AffineSubspace ℝ ℝ²)).PairwiseDisjoint (fun L => s'.filter (fun p => p ∈ L)) := by
    intro L₁ h₁ L₂ h₂ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro p hp₁ hp₂
    have hp₁' := Finset.mem_filter.mp hp₁
    have hp₂' := Finset.mem_filter.mp hp₂
    have h₁' := Finset.mem_filter.mp h₁
    have h₂' := Finset.mem_filter.mp h₂
    have hpa : p ≠ a := (Finset.mem_erase.mp hp₁'.1).1
    exact hpa (eq_of_mem_two_ordinaryLines h₁'.1 h₂'.1 hne hp₁'.2 hp₂'.2 h₁'.2 h₂'.2)
  have hbi_card : (Oa.biUnion (fun L => s'.filter (fun p => p ∈ L))).card = 2 * Oa.card := by
    rw [Finset.card_biUnion hdisj]
    have hsum : ∀ L ∈ Oa, (s'.filter (fun p => p ∈ L)).card = 2 := fun L hL =>
      (mem_ordinaryLines.mp (Finset.mem_filter.mp hL).1).2
    rw [Finset.sum_congr rfl hsum, Finset.sum_const, smul_eq_mul, mul_comm]
  have hb_not : b ∉ Oa.biUnion (fun L => s'.filter (fun p => p ∈ L)) := by
    intro hbm
    obtain ⟨L, hL, hbp⟩ := Finset.mem_biUnion.mp hbm
    have hL' := Finset.mem_filter.mp hL
    have hbL : b ∈ L := (Finset.mem_filter.mp hbp).2
    obtain ⟨⟨u, hu, v, hv, huv, rfl⟩, hcardL⟩ := mem_ordinaryLines.mp hL'.1
    have heqL : line[ℝ, a, b] = line[ℝ, u, v] :=
      line_eq_of_mem_mem hL'.2 hbL hab
    have hbf : s'.filter (fun p => p ∈ line[ℝ, u, v]) ⊆ ({b} : Finset ℝ²) := by
      intro p hp
      have hp' := Finset.mem_filter.mp hp
      have hps : p ∈ s := Finset.mem_of_mem_erase hp'.1
      have hpa : p ≠ a := (Finset.mem_erase.mp hp'.1).1
      have hpab : p ∈ line[ℝ, a, b] := heqL ▸ hp'.2
      have hpair := mem_filter_ordinary_eq_pair hL₁ ha hb hab
      have : p ∈ ({a, b} : Finset ℝ²) := hpair ▸ Finset.mem_filter.mpr ⟨hps, hpab⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at this ⊢
      exact this.resolve_left hpa
    have hle1 := Finset.card_le_card hbf
    rw [hcardL, Finset.card_singleton] at hle1
    omega
  have hbi_sub : insert b (Oa.biUnion (fun L => s'.filter (fun p => p ∈ L))) ⊆ s' := by
    intro p hp
    simp only [Finset.mem_insert] at hp
    rcases hp with hp | hp
    · rw [hp]; exact Finset.mem_erase.mpr ⟨hab.symm, hb⟩
    · obtain ⟨L, _, hpm⟩ := Finset.mem_biUnion.mp hp
      exact (Finset.mem_filter.mp hpm).1
  have hle_s' : 2 * Oa.card + 1 ≤ s'.card := by
    have h1 := Finset.card_le_card hbi_sub
    rw [Finset.card_insert_of_notMem hb_not, hbi_card] at h1
    omega
  exact ⟨hpart, hnot_le, hle_s', hbi_card, hb_not⟩

private lemma three_ordinary_of_card_five {s : Finset ℝ²}
    (hcard : s.card = 5) (hs : ¬ Collinear ℝ (s : Set ℝ²)) :
    3 ≤ (ordinaryLines s).card := by
  obtain ⟨L₁, hL₁⟩ := ordinaryLines_nonempty hs
  obtain ⟨⟨a, ha, b, hb, hab, rfl⟩, _⟩ := mem_ordinaryLines.mp hL₁
  by_cases herase : Collinear ℝ ((s.erase a : Finset ℝ²) : Set ℝ²)
  · have h := nearPencil_ordinaryLines_ge ha hs herase
    rw [Finset.card_erase_of_mem ha, hcard] at h
    omega
  · have h4 : 3 ≤ (ordinaryLines (s.erase a)).card :=
      three_ordinary_of_card_four (by rw [Finset.card_erase_of_mem ha, hcard]) herase
    obtain ⟨hpart, hnot_le, hle_s', _, _⟩ := erase_ordinary_bound ha hb hab hL₁
    rw [Finset.card_erase_of_mem ha, hcard] at hle_s'
    omega

private lemma three_ordinary_of_card_six {s : Finset ℝ²}
    (hcard : s.card = 6) (hs : ¬ Collinear ℝ (s : Set ℝ²)) :
    3 ≤ (ordinaryLines s).card := by
  obtain ⟨L₁, hL₁⟩ := ordinaryLines_nonempty hs
  obtain ⟨⟨a, ha, b, hb, hab, rfl⟩, _⟩ := mem_ordinaryLines.mp hL₁
  by_cases herase : Collinear ℝ ((s.erase a : Finset ℝ²) : Set ℝ²)
  · have h := nearPencil_ordinaryLines_ge ha hs herase
    rw [Finset.card_erase_of_mem ha, hcard] at h
    omega
  · have h5 : 3 ≤ (ordinaryLines (s.erase a)).card :=
      three_ordinary_of_card_five (by rw [Finset.card_erase_of_mem ha, hcard]) herase
    obtain ⟨hpart, hnot_le, hle_s', hbi_card, hb_not⟩ := erase_ordinary_bound ha hb hab hL₁
    let s' := s.erase a
    let Oa := (ordinaryLines s').filter (fun L => a ∈ L)
    have hs'5 : s'.card = 5 := by rw [Finset.card_erase_of_mem ha, hcard]
    by_cases hOa : Oa.card ≤ 1
    · dsimp only [s', Oa] at hOa; omega
    · have hOa2 : Oa.card = 2 := by dsimp only [s', Oa] at hOa ⊢; rw [hs'5] at hle_s'; omega
      obtain ⟨M₁, M₂, hMne, hOaeq⟩ := Finset.card_eq_two.mp hOa2
      have hM₁ : M₁ ∈ Oa := by rw [hOaeq]; simp
      have hM₂ : M₂ ∈ Oa := by rw [hOaeq]; simp
      have hM₁_ord : M₁ ∈ ordinaryLines s' := (Finset.mem_filter.mp hM₁).1
      have hM₂_ord : M₂ ∈ ordinaryLines s' := (Finset.mem_filter.mp hM₂).1
      have haM₁ : a ∈ M₁ := (Finset.mem_filter.mp hM₁).2
      have haM₂ : a ∈ M₂ := (Finset.mem_filter.mp hM₂).2
      obtain ⟨u₁, u₂, hu_ne, hUeq⟩ := Finset.card_eq_two.mp (mem_ordinaryLines.mp hM₁_ord).2
      obtain ⟨v₁, v₂, hv_ne, hVeq⟩ := Finset.card_eq_two.mp (mem_ordinaryLines.mp hM₂_ord).2
      have hu₁ : u₁ ∈ s' ∧ u₁ ∈ M₁ := Finset.mem_filter.mp (hUeq ▸ by simp)
      have hu₂ : u₂ ∈ s' ∧ u₂ ∈ M₁ := Finset.mem_filter.mp (hUeq ▸ by simp)
      have hv₁ : v₁ ∈ s' ∧ v₁ ∈ M₂ := Finset.mem_filter.mp (hVeq ▸ by simp)
      have hv₂ : v₂ ∈ s' ∧ v₂ ∈ M₂ := Finset.mem_filter.mp (hVeq ▸ by simp)
      have hM₁_eq : line[ℝ, u₁, u₂] = M₁ := by
        obtain ⟨⟨p, _, q, _, _, rfl⟩, _⟩ := mem_ordinaryLines.mp hM₁_ord
        exact line_eq_of_mem_mem hu₁.2 hu₂.2 hu_ne
      have hM₂_eq : line[ℝ, v₁, v₂] = M₂ := by
        obtain ⟨⟨p, _, q, _, _, rfl⟩, _⟩ := mem_ordinaryLines.mp hM₂_ord
        exact line_eq_of_mem_mem hv₁.2 hv₂.2 hv_ne
      have hu_not_M₂ : ∀ u ∈ ({u₁, u₂} : Finset ℝ²), u ∉ M₂ := by
        intro u hu huM₂
        have hu' : u ∈ s' ∧ u ∈ M₁ := Finset.mem_filter.mp (hUeq ▸ hu)
        exact (Finset.mem_erase.mp hu'.1).1 (eq_of_mem_two_ordinaryLines hM₁_ord hM₂_ord hMne hu'.2 huM₂ haM₁ haM₂)
      have hv_not_M₁ : ∀ v ∈ ({v₁, v₂} : Finset ℝ²), v ∉ M₁ := by
        intro v hv hvM₁
        have hv' : v ∈ s' ∧ v ∈ M₂ := Finset.mem_filter.mp (hVeq ▸ hv)
        exact (Finset.mem_erase.mp hv'.1).1 (eq_of_mem_two_ordinaryLines hM₁_ord hM₂_ord hMne hvM₁ hv'.2 haM₁ haM₂)
      have hbi_eq : Oa.biUnion (fun L => s'.filter (fun p => p ∈ L)) = {u₁, u₂, v₁, v₂} := by
        rw [hOaeq, Finset.biUnion_insert, Finset.singleton_biUnion, hUeq, hVeq]
        ext p; simp; tauto
      have hs_eq : s = {a, b, u₁, u₂, v₁, v₂} := by
        have hsub' : insert b ({u₁, u₂, v₁, v₂} : Finset ℝ²) ⊆ s' := by
          rw [← hbi_eq]
          intro p hp
          simp only [Finset.mem_insert] at hp
          rcases hp with hp | hp
          · rw [hp]; exact Finset.mem_erase.mpr ⟨hab.symm, hb⟩
          · obtain ⟨L, _, hpm⟩ := Finset.mem_biUnion.mp hp
            exact (Finset.mem_filter.mp hpm).1
        have hc_ins : (insert b ({u₁, u₂, v₁, v₂} : Finset ℝ²)).card = 5 := by
          rw [← hbi_eq, Finset.card_insert_of_notMem hb_not, hbi_card, hOa2]
        have hs'_eq : s' = insert b ({u₁, u₂, v₁, v₂} : Finset ℝ²) :=
          (Finset.eq_of_subset_of_card_le hsub' (by rw [hs'5, hc_ins])).symm
        rw [← Finset.insert_erase ha]
        change insert a s' = {a, b, u₁, u₂, v₁, v₂}
        rw [hs'_eq]
      have hcross_ord : ∀ u ∈ ({u₁, u₂} : Finset ℝ²), ∀ v ∈ ({v₁, v₂} : Finset ℝ²),
          b ∉ line[ℝ, u, v] → line[ℝ, u, v] ∈ ordinaryLines s := by
        intro u hu v hv hbuv
        have hu' : u ∈ s' ∧ u ∈ M₁ := Finset.mem_filter.mp (hUeq ▸ hu)
        have hv' : v ∈ s' ∧ v ∈ M₂ := Finset.mem_filter.mp (hVeq ▸ hv)
        have huv : u ≠ v := fun h => hu_not_M₂ u hu (h ▸ hv'.2)
        refine mem_ordinaryLines_of_only_two (Finset.mem_of_mem_erase hu'.1)
          (Finset.mem_of_mem_erase hv'.1) huv fun p hp hpL => ?_
        rw [hs_eq] at hp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hp
        rcases hp with hp | hp | hp | hp | hp | hp
        · exfalso; rw [hp] at hpL
          have hMa : line[ℝ, a, u] = M₁ := by
            rw [← hM₁_eq]
            exact line_eq_of_mem_mem (hM₁_eq ▸ haM₁) (hM₁_eq ▸ hu'.2) (Finset.mem_erase.mp hu'.1).1.symm
          have hvM₁ : v ∈ M₁ := by
            rw [← hMa, line_eq_of_mem_mem hpL (left_mem_affineSpan_pair ℝ u v) (Finset.mem_erase.mp hu'.1).1.symm]
            exact right_mem_affineSpan_pair ℝ u v
          exact hv_not_M₁ v hv hvM₁
        · rw [hp] at hpL; exact (hbuv hpL).elim
        · rw [hp] at hpL ⊢
          by_cases h : u₁ = u
          · exact Or.inl h
          · exfalso
            have hMu : line[ℝ, u₁, u] = M₁ := by
              rw [← hM₁_eq]
              exact line_eq_of_mem_mem (hM₁_eq ▸ hu₁.2) (hM₁_eq ▸ hu'.2) h
            have hvM₁ : v ∈ M₁ := by
              rw [← hMu, line_eq_of_mem_mem hpL (left_mem_affineSpan_pair ℝ u v) h]
              exact right_mem_affineSpan_pair ℝ u v
            exact hv_not_M₁ v hv hvM₁
        · rw [hp] at hpL ⊢
          by_cases h : u₂ = u
          · exact Or.inl h
          · exfalso
            have hMu : line[ℝ, u₂, u] = M₁ := by
              rw [← hM₁_eq]
              exact line_eq_of_mem_mem (hM₁_eq ▸ hu₂.2) (hM₁_eq ▸ hu'.2) h
            have hvM₁ : v ∈ M₁ := by
              rw [← hMu, line_eq_of_mem_mem hpL (left_mem_affineSpan_pair ℝ u v) h]
              exact right_mem_affineSpan_pair ℝ u v
            exact hv_not_M₁ v hv hvM₁
        · rw [hp] at hpL ⊢
          by_cases h : v₁ = v
          · exact Or.inr h
          · exfalso
            have hMv : line[ℝ, v₁, v] = M₂ := by
              rw [← hM₂_eq]
              exact line_eq_of_mem_mem (hM₂_eq ▸ hv₁.2) (hM₂_eq ▸ hv'.2) h
            have huM₂ : u ∈ M₂ := by
              rw [← hMv, line_eq_of_mem_mem hpL (right_mem_affineSpan_pair ℝ u v) h]
              exact left_mem_affineSpan_pair ℝ u v
            exact hu_not_M₂ u hu huM₂
        · rw [hp] at hpL ⊢
          by_cases h : v₂ = v
          · exact Or.inr h
          · exfalso
            have hMv : line[ℝ, v₂, v] = M₂ := by
              rw [← hM₂_eq]
              exact line_eq_of_mem_mem (hM₂_eq ▸ hv₂.2) (hM₂_eq ▸ hv'.2) h
            have huM₂ : u ∈ M₂ := by
              rw [← hMv, line_eq_of_mem_mem hpL (right_mem_affineSpan_pair ℝ u v) h]
              exact left_mem_affineSpan_pair ℝ u v
            exact hu_not_M₂ u hu huM₂
      have hb_not_both : ∀ u ∈ ({u₁, u₂} : Finset ℝ²),
          b ∉ line[ℝ, u, v₁] ∨ b ∉ line[ℝ, u, v₂] := by
        intro u hu
        by_contra! hboth
        have hbu : b ≠ u := by
          intro h
          apply hb_not
          rw [hbi_eq, h]
          simp only [Finset.mem_insert, Finset.mem_singleton] at hu ⊢
          tauto
        have h1 : v₁ ∈ line[ℝ, b, u] := by
          rw [line_eq_of_mem_mem hboth.1 (left_mem_affineSpan_pair ℝ u v₁) hbu]
          exact right_mem_affineSpan_pair ℝ u v₁
        have h2 : v₂ ∈ line[ℝ, b, u] := by
          rw [line_eq_of_mem_mem hboth.2 (left_mem_affineSpan_pair ℝ u v₂) hbu]
          exact right_mem_affineSpan_pair ℝ u v₂
        have heq := line_eq_of_mem_mem h1 h2 hv_ne
        have huM₂ : u ∈ M₂ := by
          rw [← hM₂_eq, heq]
          exact right_mem_affineSpan_pair ℝ b u
        exact hu_not_M₂ u hu huM₂
      obtain ⟨vA, hvA_mem, hbvA⟩ : ∃ v ∈ ({v₁, v₂} : Finset ℝ²), b ∉ line[ℝ, u₁, v] := by
        rcases hb_not_both u₁ (by simp) with h | h
        · exact ⟨v₁, by simp, h⟩
        · exact ⟨v₂, by simp, h⟩
      obtain ⟨vB, hvB_mem, hbvB⟩ : ∃ v ∈ ({v₁, v₂} : Finset ℝ²), b ∉ line[ℝ, u₂, v] := by
        rcases hb_not_both u₂ (by simp) with h | h
        · exact ⟨v₁, by simp, h⟩
        · exact ⟨v₂, by simp, h⟩
      have hLA : line[ℝ, u₁, vA] ∈ ordinaryLines s := hcross_ord u₁ (by simp) vA hvA_mem hbvA
      have hLB : line[ℝ, u₂, vB] ∈ ordinaryLines s := hcross_ord u₂ (by simp) vB hvB_mem hbvB
      have hne_L1_LA : line[ℝ, a, b] ≠ line[ℝ, u₁, vA] := fun h => hbvA (h ▸ right_mem_affineSpan_pair ℝ a b)
      have hne_L1_LB : line[ℝ, a, b] ≠ line[ℝ, u₂, vB] := fun h => hbvB (h ▸ right_mem_affineSpan_pair ℝ a b)
      have hne_LA_LB : line[ℝ, u₁, vA] ≠ line[ℝ, u₂, vB] := by
        intro heq
        have hu₂_in : u₂ ∈ line[ℝ, u₁, vA] := heq ▸ left_mem_affineSpan_pair ℝ u₂ vB
        have hvA' : vA ∈ s' ∧ vA ∈ M₂ := Finset.mem_filter.mp (hVeq ▸ hvA_mem)
        have huvA : u₁ ≠ vA := fun h => hu_not_M₂ u₁ (by simp) (h ▸ hvA'.2)
        have hf := mem_filter_ordinary_eq_pair hLA (Finset.mem_of_mem_erase hu₁.1)
          (Finset.mem_of_mem_erase hvA'.1) huvA
        have : u₂ ∈ ({u₁, vA} : Finset ℝ²) :=
          hf ▸ Finset.mem_filter.mpr ⟨Finset.mem_of_mem_erase hu₂.1, hu₂_in⟩
        simp only [Finset.mem_insert, Finset.mem_singleton] at this
        rcases this with h | h
        · exact hu_ne h.symm
        · exact hu_not_M₂ u₂ (by simp) (h ▸ hvA'.2)
      have hsub3 : ({line[ℝ, a, b], line[ℝ, u₁, vA], line[ℝ, u₂, vB]} : Finset (AffineSubspace ℝ ℝ²)) ⊆
          ordinaryLines s := by
        intro L hL
        simp only [Finset.mem_insert, Finset.mem_singleton] at hL
        rcases hL with hL | hL | hL <;> (rw [hL]; assumption)
      have hc3 : ({line[ℝ, a, b], line[ℝ, u₁, vA], line[ℝ, u₂, vB]} : Finset (AffineSubspace ℝ ℝ²)).card = 3 := by
        rw [Finset.card_insert_of_notMem (by simp [hne_L1_LA, hne_L1_LB]), Finset.card_pair hne_LA_LB]
      exact hc3 ▸ Finset.card_le_card hsub3

private lemma three_ordinary_of_card_seven {s : Finset ℝ²}
    (hcard : s.card = 7) (hs : ¬ Collinear ℝ (s : Set ℝ²)) :
    3 ≤ (ordinaryLines s).card := by
  obtain ⟨L₁, hL₁⟩ := ordinaryLines_nonempty hs
  obtain ⟨⟨a, ha, b, hb, hab, rfl⟩, _⟩ := mem_ordinaryLines.mp hL₁
  by_cases herase : Collinear ℝ ((s.erase a : Finset ℝ²) : Set ℝ²)
  · have h := nearPencil_ordinaryLines_ge ha hs herase
    rw [Finset.card_erase_of_mem ha, hcard] at h
    omega
  · have h6 : 3 ≤ (ordinaryLines (s.erase a)).card :=
      three_ordinary_of_card_six (by rw [Finset.card_erase_of_mem ha, hcard]) herase
    obtain ⟨hpart, hnot_le, hle_s', hbi_card, hb_not⟩ := erase_ordinary_bound ha hb hab hL₁
    let s' := s.erase a
    let Oa := (ordinaryLines s').filter (fun L => a ∈ L)
    let Onot := (ordinaryLines s').filter (fun L => a ∉ L)
    have hs'6 : s'.card = 6 := by rw [Finset.card_erase_of_mem ha, hcard]
    by_cases hOa : Oa.card ≤ 1
    · dsimp only [s', Oa] at hOa; omega
    · have hOa2 : Oa.card = 2 := by dsimp only [s', Oa] at hOa ⊢; rw [hs'6] at hle_s'; omega
      have hOnot1 : 1 ≤ Onot.card := by dsimp only [s', Oa, Onot] at hOa2 ⊢; omega
      obtain ⟨L₂, hL₂_mem⟩ := Finset.card_pos.mp hOnot1
      have hL₂ : L₂ ∈ ordinaryLines s :=
        ordinary_of_erase_not_mem (Finset.mem_filter.mp hL₂_mem).1 (Finset.mem_filter.mp hL₂_mem).2
      have ha_not_L₂ : a ∉ L₂ := (Finset.mem_filter.mp hL₂_mem).2
      let covered := insert b (Oa.biUnion (fun L => s'.filter (fun p => p ∈ L)))
      have hcov_card : covered.card = 5 := by
        rw [Finset.card_insert_of_notMem hb_not, hbi_card, hOa2]
      have hcov_sub : covered ⊆ s' := by
        intro p hp
        simp only [covered, Finset.mem_insert] at hp
        rcases hp with hp | hp
        · rw [hp]; exact Finset.mem_erase.mpr ⟨hab.symm, hb⟩
        · obtain ⟨L, _, hpm⟩ := Finset.mem_biUnion.mp hp
          exact (Finset.mem_filter.mp hpm).1
      have hrem : (s' \ covered).Nonempty := by
        rw [← Finset.card_pos, Finset.card_sdiff, Finset.inter_eq_left.mpr hcov_sub, hs'6, hcov_card]
        omega
      obtain ⟨x, hx_sdiff⟩ := hrem
      have hx_s' : x ∈ s' := (Finset.mem_sdiff.mp hx_sdiff).1
      have hx_not_cov : x ∉ covered := (Finset.mem_sdiff.mp hx_sdiff).2
      have hxs : x ∈ s := Finset.mem_of_mem_erase hx_s'
      have hxa : x ≠ a := (Finset.mem_erase.mp hx_s').1
      have hxb : x ≠ b := fun h => hx_not_cov (by simp [covered, h])
      have hLx : line[ℝ, a, x] ∈ ordinaryLines s := by
        refine mem_ordinaryLines_of_only_two ha hxs hxa.symm fun p hp hpL => ?_
        by_cases hpa : p = a
        · exact Or.inl hpa
        · by_cases hpx : p = x
          · exact Or.inr hpx
          · exfalso
            have hp_s' : p ∈ s' := Finset.mem_erase.mpr ⟨hpa, hp⟩
            have hp_cov : p ∈ covered := by
              have hc_ins : (insert x covered).card = 6 := by
                rw [Finset.card_insert_of_notMem hx_not_cov, hcov_card]
              have hsub_ins : insert x covered ⊆ s' := Finset.insert_subset hx_s' hcov_sub
              have heq_s' : s' = insert x covered :=
                (Finset.eq_of_subset_of_card_le hsub_ins (by rw [hs'6, hc_ins])).symm
              have : p ∈ insert x covered := heq_s' ▸ hp_s'
              exact (Finset.mem_insert.mp this).resolve_left hpx
            simp only [covered, Finset.mem_insert] at hp_cov
            rcases hp_cov with hpb | hp_bi
            · rw [hpb] at hpL hpa
              have hx_ab : x ∈ line[ℝ, a, b] := by
                rw [line_eq_of_mem_mem (left_mem_affineSpan_pair ℝ a x) hpL (Ne.symm hpa)]
                exact right_mem_affineSpan_pair ℝ a x
              have hpair := mem_filter_ordinary_eq_pair hL₁ ha hb hab
              have : x ∈ ({a, b} : Finset ℝ²) := hpair ▸ Finset.mem_filter.mpr ⟨hxs, hx_ab⟩
              simp [hxa, hxb] at this
            · obtain ⟨L, hL_Oa, hpm⟩ := Finset.mem_biUnion.mp hp_bi
              have hL_ord : L ∈ ordinaryLines s' := (Finset.mem_filter.mp hL_Oa).1
              have haL : a ∈ L := (Finset.mem_filter.mp hL_Oa).2
              have hpL_M : p ∈ L := (Finset.mem_filter.mp hpm).2
              obtain ⟨⟨u, _, v, _, _, rfl⟩, _⟩ := mem_ordinaryLines.mp hL_ord
              have heq_ax : line[ℝ, a, x] = line[ℝ, u, v] := by
                rw [← line_eq_of_mem_mem (left_mem_affineSpan_pair ℝ a x) hpL (Ne.symm hpa)]
                exact line_eq_of_mem_mem haL hpL_M (Ne.symm hpa)
              have hx_bi : x ∈ Oa.biUnion (fun L => s'.filter (fun q => q ∈ L)) :=
                Finset.mem_biUnion.mpr ⟨line[ℝ, u, v], hL_Oa,
                  Finset.mem_filter.mpr ⟨hx_s', heq_ax ▸ right_mem_affineSpan_pair ℝ a x⟩⟩
              exact hx_not_cov (Finset.mem_insert_of_mem hx_bi)
      have hne_12 : line[ℝ, a, b] ≠ L₂ := fun h => ha_not_L₂ (h ▸ left_mem_affineSpan_pair ℝ a b)
      have hne_x2 : line[ℝ, a, x] ≠ L₂ := fun h => ha_not_L₂ (h ▸ left_mem_affineSpan_pair ℝ a x)
      have hne_1x : line[ℝ, a, b] ≠ line[ℝ, a, x] := by
        intro heq
        have hx_ab : x ∈ line[ℝ, a, b] := heq ▸ right_mem_affineSpan_pair ℝ a x
        have hpair := mem_filter_ordinary_eq_pair hL₁ ha hb hab
        have : x ∈ ({a, b} : Finset ℝ²) := hpair ▸ Finset.mem_filter.mpr ⟨hxs, hx_ab⟩
        simp [hxa, hxb] at this
      have hsub3 : ({line[ℝ, a, b], line[ℝ, a, x], L₂} : Finset (AffineSubspace ℝ ℝ²)) ⊆
          ordinaryLines s := by
        intro L hL
        simp only [Finset.mem_insert, Finset.mem_singleton] at hL
        rcases hL with hL | hL | hL <;> (rw [hL]; assumption)
      have hc3 : ({line[ℝ, a, b], line[ℝ, a, x], L₂} : Finset (AffineSubspace ℝ ℝ²)).card = 3 := by
        rw [Finset.card_insert_of_notMem (by simp [hne_1x, hne_12]), Finset.card_pair hne_x2]
      exact hc3 ▸ Finset.card_le_card hsub3

/-! ### Upper bound f 7 ≤ 3 via the 7-point Kelly–Moser configuration -/

private def kmPt : Fin 7 → ℝ²
  | 0 => !₂[(0 : ℝ), 0]
  | 1 => !₂[(6 : ℝ), 0]
  | 2 => !₂[(0 : ℝ), 6]
  | 3 => !₂[(3 : ℝ), 0]
  | 4 => !₂[(0 : ℝ), 3]
  | 5 => !₂[(3 : ℝ), 3]
  | 6 => !₂[(2 : ℝ), 2]

private lemma kmPt_injective : Function.Injective kmPt := by
  intro i j h
  have h0 := congrArg (fun p : ℝ² => p 0) h
  have h1 := congrArg (fun p : ℝ² => p 1) h
  fin_cases i <;> fin_cases j <;> simp [kmPt] at h0 h1 <;> try rfl

private noncomputable def km7 : Finset ℝ² :=
  Finset.univ.image kmPt

private lemma km7_card : km7.card = 7 := by
  rw [km7, Finset.card_image_of_injective _ kmPt_injective, Finset.card_fin]

private lemma km7_not_collinear : ¬ Collinear ℝ (km7 : Set ℝ²) := by
  intro h
  have hne : kmPt 0 ≠ kmPt 1 := kmPt_injective.ne (by decide)
  have h0 : kmPt 0 ∈ (km7 : Set ℝ²) := Finset.mem_image_of_mem _ (Finset.mem_univ 0)
  have h1 : kmPt 1 ∈ (km7 : Set ℝ²) := Finset.mem_image_of_mem _ (Finset.mem_univ 1)
  have h2 : kmPt 2 ∈ (km7 : Set ℝ²) := Finset.mem_image_of_mem _ (Finset.mem_univ 2)
  have hm : kmPt 2 ∈ line[ℝ, kmPt 0, kmPt 1] :=
    h.mem_affineSpan_of_mem_of_ne h0 h1 h2 hne
  obtain ⟨t, ht⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hm
  have := congrArg (fun p : ℝ² => p 1) ht
  norm_num [kmPt, AffineMap.lineMap_apply] at this

private lemma km_mem_line {i j k : Fin 7} (t : ℝ)
    (h0 : kmPt k 0 = (1 - t) * kmPt i 0 + t * kmPt j 0)
    (h1 : kmPt k 1 = (1 - t) * kmPt i 1 + t * kmPt j 1) :
    kmPt k ∈ line[ℝ, kmPt i, kmPt j] := by
  apply mem_affineSpan_pair_iff_exists_lineMap_eq.mpr
  refine ⟨t, ?_⟩
  ext r
  fin_cases r <;> simp [AffineMap.lineMap_apply] <;> linarith

private lemma km_not_ord {i j k : Fin 7} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (t : ℝ)
    (h0 : kmPt k 0 = (1 - t) * kmPt i 0 + t * kmPt j 0)
    (h1 : kmPt k 1 = (1 - t) * kmPt i 1 + t * kmPt j 1) :
    line[ℝ, kmPt i, kmPt j] ∉ ordinaryLines km7 := by
  intro hord
  have hcard := (mem_ordinaryLines.mp hord).2
  have hsub : ({kmPt i, kmPt j, kmPt k} : Finset ℝ²) ⊆ km7.filter (fun p => p ∈ line[ℝ, kmPt i, kmPt j]) := by
    intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    simp only [Finset.mem_filter]
    rcases hp with hp | hp | hp
    · rw [hp]; exact ⟨Finset.mem_image_of_mem _ (Finset.mem_univ i), left_mem_affineSpan_pair ℝ _ _⟩
    · rw [hp]; exact ⟨Finset.mem_image_of_mem _ (Finset.mem_univ j), right_mem_affineSpan_pair ℝ _ _⟩
    · rw [hp]; exact ⟨Finset.mem_image_of_mem _ (Finset.mem_univ k), km_mem_line t h0 h1⟩
  have hc3 : ({kmPt i, kmPt j, kmPt k} : Finset ℝ²).card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [kmPt_injective.ne hij, kmPt_injective.ne hik]),
        Finset.card_pair (kmPt_injective.ne hjk)]
  have hle := Finset.card_le_card hsub
  omega

private lemma km_kill_triple {i j k : Fin 7} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (t : ℝ)
    (h0 : kmPt k 0 = (1 - t) * kmPt i 0 + t * kmPt j 0)
    (h1 : kmPt k 1 = (1 - t) * kmPt i 1 + t * kmPt j 1) :
    (line[ℝ, kmPt i, kmPt j] ∉ ordinaryLines km7) ∧
    (line[ℝ, kmPt j, kmPt i] ∉ ordinaryLines km7) ∧
    (line[ℝ, kmPt i, kmPt k] ∉ ordinaryLines km7) ∧
    (line[ℝ, kmPt k, kmPt i] ∉ ordinaryLines km7) ∧
    (line[ℝ, kmPt j, kmPt k] ∉ ordinaryLines km7) ∧
    (line[ℝ, kmPt k, kmPt j] ∉ ordinaryLines km7) := by
  have hbase := km_not_ord hij hik hjk t h0 h1
  have hk_in : kmPt k ∈ line[ℝ, kmPt i, kmPt j] := km_mem_line t h0 h1
  have heq_ji : line[ℝ, kmPt j, kmPt i] = line[ℝ, kmPt i, kmPt j] := AffineSubspace.affineSpan_pair_comm
  have heq_ik : line[ℝ, kmPt i, kmPt k] = line[ℝ, kmPt i, kmPt j] :=
    line_eq_of_mem_mem (left_mem_affineSpan_pair ℝ _ _) hk_in (kmPt_injective.ne hik)
  have heq_ki : line[ℝ, kmPt k, kmPt i] = line[ℝ, kmPt i, kmPt j] :=
    AffineSubspace.affineSpan_pair_comm.trans heq_ik
  have heq_jk : line[ℝ, kmPt j, kmPt k] = line[ℝ, kmPt i, kmPt j] :=
    line_eq_of_mem_mem (right_mem_affineSpan_pair ℝ _ _) hk_in (kmPt_injective.ne hjk)
  have heq_kj : line[ℝ, kmPt k, kmPt j] = line[ℝ, kmPt i, kmPt j] :=
    AffineSubspace.affineSpan_pair_comm.trans heq_jk
  refine ⟨hbase, heq_ji ▸ hbase, heq_ik ▸ hbase, heq_ki ▸ hbase, heq_jk ▸ hbase, heq_kj ▸ hbase⟩

private lemma km7_ordinaryLines_le : (ordinaryLines km7).card ≤ 3 := by
  have h013 := km_kill_triple (i := 0) (j := 1) (k := 3) (by decide) (by decide) (by decide) (1 / 2)
    (by norm_num [kmPt]) (by norm_num [kmPt])
  have h024 := km_kill_triple (i := 0) (j := 2) (k := 4) (by decide) (by decide) (by decide) (1 / 2)
    (by norm_num [kmPt]) (by norm_num [kmPt])
  have h125 := km_kill_triple (i := 1) (j := 2) (k := 5) (by decide) (by decide) (by decide) (1 / 2)
    (by norm_num [kmPt]) (by norm_num [kmPt])
  have h056 := km_kill_triple (i := 0) (j := 5) (k := 6) (by decide) (by decide) (by decide) (2 / 3)
    (by norm_num [kmPt]) (by norm_num [kmPt])
  have h146 := km_kill_triple (i := 1) (j := 4) (k := 6) (by decide) (by decide) (by decide) (2 / 3)
    (by norm_num [kmPt]) (by norm_num [kmPt])
  have h236 := km_kill_triple (i := 2) (j := 3) (k := 6) (by decide) (by decide) (by decide) (2 / 3)
    (by norm_num [kmPt]) (by norm_num [kmPt])
  have hsub : ordinaryLines km7 ⊆
      {line[ℝ, kmPt 3, kmPt 4], line[ℝ, kmPt 3, kmPt 5], line[ℝ, kmPt 4, kmPt 5]} := by
    intro L hL
    obtain ⟨⟨a, ha, b, hb, hab, rfl⟩, _⟩ := mem_ordinaryLines.mp hL
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hb
    fin_cases i <;> fin_cases j
    all_goals
      first
      | exact (hab rfl).elim
      | exact (h013.1 hL).elim | exact (h013.2.1 hL).elim | exact (h013.2.2.1 hL).elim
      | exact (h013.2.2.2.1 hL).elim | exact (h013.2.2.2.2.1 hL).elim | exact (h013.2.2.2.2.2 hL).elim
      | exact (h024.1 hL).elim | exact (h024.2.1 hL).elim | exact (h024.2.2.1 hL).elim
      | exact (h024.2.2.2.1 hL).elim | exact (h024.2.2.2.2.1 hL).elim | exact (h024.2.2.2.2.2 hL).elim
      | exact (h125.1 hL).elim | exact (h125.2.1 hL).elim | exact (h125.2.2.1 hL).elim
      | exact (h125.2.2.2.1 hL).elim | exact (h125.2.2.2.2.1 hL).elim | exact (h125.2.2.2.2.2 hL).elim
      | exact (h056.1 hL).elim | exact (h056.2.1 hL).elim | exact (h056.2.2.1 hL).elim
      | exact (h056.2.2.2.1 hL).elim | exact (h056.2.2.2.2.1 hL).elim | exact (h056.2.2.2.2.2 hL).elim
      | exact (h146.1 hL).elim | exact (h146.2.1 hL).elim | exact (h146.2.2.1 hL).elim
      | exact (h146.2.2.2.1 hL).elim | exact (h146.2.2.2.2.1 hL).elim | exact (h146.2.2.2.2.2 hL).elim
      | exact (h236.1 hL).elim | exact (h236.2.1 hL).elim | exact (h236.2.2.1 hL).elim
      | exact (h236.2.2.2.1 hL).elim | exact (h236.2.2.2.2.1 hL).elim | exact (h236.2.2.2.2.2 hL).elim
      | (simp only [Finset.mem_insert, Finset.mem_singleton]
         first
         | exact Or.inl rfl
         | exact Or.inr (Or.inl rfl)
         | exact Or.inr (Or.inr rfl)
         | exact Or.inl AffineSubspace.affineSpan_pair_comm
         | exact Or.inr (Or.inl AffineSubspace.affineSpan_pair_comm)
         | exact Or.inr (Or.inr AffineSubspace.affineSpan_pair_comm))
  exact (Finset.card_le_card hsub).trans Finset.card_le_three


/-- $f(7) = 3$: the lower bound by case analysis, the upper bound by the Kelly–Moser
configuration. -/
theorem f_seven_eq_three : f 7 = 3 := by
  apply Nat.le_antisymm
  · exact (f_le km7_card km7_not_collinear).trans km7_ordinaryLines_le
  · exact (le_f_iff (by norm_num)).mpr fun s hs hc => three_ordinary_of_card_seven hs hc

end

end Erdos210
