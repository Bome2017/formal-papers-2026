module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhenlu Wang, "Refined sum formulas for
   finite multiple zeta values of level two", arXiv:2609.23562,
   https://arxiv.org/abs/2609.23562. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_23562.Defs
public import PaperLib.NumberTheory.MultipleZeta.FiniteLevelTwo
public import PaperLib.RingTheory.MvPowerSeries.ExpLog

import Mathlib.RingTheory.MvPowerSeries.Derivative
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Papers.arxiv_2609_23562.OhnoZagier
import TauCeti.RingTheory.PowerSeries.Substitution

/-!
# Fixed Weight/Depth, Height-Zero, and Height-One Sum Formulas for Level-Two FMZVs

This module derives generating series identities, depth-reduction relations, and closed-form
evaluations for sums of level-two finite multiple zeta values of fixed weight and depth, height
zero, and height one from Zhenlu Wang's *"Refined sum formulas for finite multiple zeta values of
level two"* (`arXiv:2609.23562`).

All results in this module are proved under standard Lean axioms.

## Main declarations

- `fixedWeightDepthSeries_eq_formalExp`: exponential generating series formula for fixed weight
  and depth sums $S(k, r)$ in $\mathcal{A}[[x, y]]$.
- `subst_sub_fixedWeightDepthSeries`, `fixedWeightDepthSum_eq_alternating_sum`,
  `fixedWeightDepthSum_of_odd_sub`, `sum_choose_fixedWeightDepthSum_of_even_sub`: invariance
  under $x \mapsto y - x$ and depth-reduction relations for $S(k, r)$.
- `heightZeroSeries_eq_formalExp`, `mul_finiteMultipleZetaLevelTwo_all_ones`,
  `finiteMultipleZetaLevelTwo_one_one`, `finiteMultipleZetaLevelTwo_one_one_one`,
  `finiteMultipleZetaLevelTwo_four_ones`: exponential generating series, odd-weight depth-one
  recurrence, and low-depth evaluations for $\zeta_{\mathcal{A}}^{(2)}(\{1\}^r)$.
- `heightSum_one_eq_sum_list`, `subst_u_zero_pderiv_ozPolyTerm`, `subst_u_zero_pderiv_ozSeries`,
  `heightSum_one_eq`, `heightSum_depth_three_one`, `heightSum_four_three_one`,
  `heightSum_five_three_one`: index decomposition, $u$-derivative generating series, closed-form
  height-one sum formula, and depth-three evaluations for $S(k, r, 1)$.

## Source correspondence

Corresponds to `Sum_FMZVLevTwo.tex` (`arXiv:2609.23562`),
Subsections 3.2 and 3.3:
- Fixed weight and depth generating series:
  `fixedWeightDepthSeries_eq_formalExp`.
- Invariance and depth reduction:
  `subst_sub_fixedWeightDepthSeries`, `fixedWeightDepthSum_eq_alternating_sum`,
  `fixedWeightDepthSum_of_odd_sub`, `sum_choose_fixedWeightDepthSum_of_even_sub`.
- Height-zero generating series, recurrence, and examples:
  `heightZeroSeries_eq_formalExp`, `mul_finiteMultipleZetaLevelTwo_all_ones`,
  `finiteMultipleZetaLevelTwo_one_one`, `finiteMultipleZetaLevelTwo_one_one_one`,
  `finiteMultipleZetaLevelTwo_four_ones`.
- Height-one sum formula and depth-three examples:
  `heightSum_one_eq_sum_list`, `subst_u_zero_pderiv_ozPolyTerm`, `subst_u_zero_pderiv_ozSeries`,
  `heightSum_one_eq`, `heightSum_depth_three_one`, `heightSum_four_three_one`,
  `heightSum_five_three_one`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_23562

open MultipleZeta MvPowerSeries

noncomputable section

/-! ### 1. Fixed Weight and Depth Generating Series -/

section FixedWeightDepth

private def liftDeg (e : Fin 2 →₀ ℕ) (h : ℕ) : Fin 3 →₀ ℕ :=
  Finsupp.single 0 (e 0) + Finsupp.single 1 (e 1) + Finsupp.single 2 h
private def projXY (d : Fin 3 →₀ ℕ) : Fin 2 →₀ ℕ :=
  Finsupp.single 0 (d 0) + Finsupp.single 1 (d 1)
private def pairDeg (a b : ℕ) : Fin 2 →₀ ℕ :=
  Finsupp.single 0 a + Finsupp.single 1 b

@[simp] private lemma liftDeg_zero (e : Fin 2 →₀ ℕ) (h : ℕ) : liftDeg e h 0 = e 0 := by
  simp [liftDeg]
@[simp] private lemma liftDeg_one (e : Fin 2 →₀ ℕ) (h : ℕ) : liftDeg e h 1 = e 1 := by
  simp [liftDeg]
@[simp] private lemma liftDeg_two (e : Fin 2 →₀ ℕ) (h : ℕ) : liftDeg e h 2 = h := by
  simp [liftDeg]
@[simp] private lemma projXY_zero (d : Fin 3 →₀ ℕ) : projXY d 0 = d 0 := by simp [projXY]
@[simp] private lemma projXY_one (d : Fin 3 →₀ ℕ) : projXY d 1 = d 1 := by simp [projXY]
@[simp] private lemma pairDeg_zero (a b : ℕ) : pairDeg a b 0 = a := by simp [pairDeg]
@[simp] private lemma pairDeg_one (a b : ℕ) : pairDeg a b 1 = b := by simp [pairDeg]

private lemma fin2_ext {e₁ e₂ : Fin 2 →₀ ℕ} (h0 : e₁ 0 = e₂ 0) (h1 : e₁ 1 = e₂ 1) : e₁ = e₂ := by
  ext i; fin_cases i <;> assumption
private lemma fin3_ext {d₁ d₂ : Fin 3 →₀ ℕ} (h0 : d₁ 0 = d₂ 0) (h1 : d₁ 1 = d₂ 1)
    (h2 : d₁ 2 = d₂ 2) : d₁ = d₂ := by
  ext i; fin_cases i <;> assumption

private lemma liftDeg_projXY (d : Fin 3 →₀ ℕ) : liftDeg (projXY d) (d 2) = d :=
  fin3_ext (by simp) (by simp) (by simp)
private lemma projXY_liftDeg (e : Fin 2 →₀ ℕ) (h : ℕ) : projXY (liftDeg e h) = e :=
  fin2_ext (by simp) (by simp)
private lemma projXY_add (d₁ d₂ : Fin 3 →₀ ℕ) : projXY (d₁ + d₂) = projXY d₁ + projXY d₂ :=
  fin2_ext (by simp) (by simp)
private lemma liftDeg_add (e₁ e₂ : Fin 2 →₀ ℕ) (h₁ h₂ : ℕ) :
    liftDeg (e₁ + e₂) (h₁ + h₂) = liftDeg e₁ h₁ + liftDeg e₂ h₂ :=
  fin3_ext (by simp) (by simp) (by simp)

private lemma degree_fin2 (e : Fin 2 →₀ ℕ) : e.degree = e 0 + e 1 := by
  change (e.sum fun _ n ↦ n) = e 0 + e 1
  rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fin.sum_univ_two]

private lemma coeff_X0_pow_mul_X1_pow {R : Type*} [CommRing R] (u v : ℕ) (e : Fin 2 →₀ ℕ) :
    coeff e ((X 0 : MvPowerSeries (Fin 2) R) ^ u * (X 1) ^ v) =
      if e 0 = u ∧ e 1 = v then 1 else 0 := by
  classical
  have hm : ((X 0 : MvPowerSeries (Fin 2) R) ^ u * (X 1) ^ v) = monomial (pairDeg u v) 1 := by
    rw [monomial_one_eq, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), Fin.prod_univ_two]; simp
  rw [hm, coeff_monomial]
  exact if_congr ⟨fun h ↦ by subst h; simp,
    fun ⟨h0, h1⟩ ↦ fin2_ext (by simpa using h0) (by simpa using h1)⟩ rfl rfl

private def isUBounded {R : Type*} [CommRing R] (F : MvPowerSeries (Fin 3) R) : Prop :=
  ∀ d : Fin 3 →₀ ℕ, d 0 + d 1 < d 2 → coeff d F = 0

private def evalUOne {R : Type*} [CommRing R]
    (F : MvPowerSeries (Fin 3) R) : MvPowerSeries (Fin 2) R :=
  fun e ↦ ∑ h ∈ Finset.range (e 0 + e 1 + 1), coeff (liftDeg e h) F

private lemma coeff_evalUOne {R : Type*} [CommRing R] (F : MvPowerSeries (Fin 3) R)
    (e : Fin 2 →₀ ℕ) :
    coeff e (evalUOne F) = ∑ h ∈ Finset.range (e 0 + e 1 + 1), coeff (liftDeg e h) F := rfl

private lemma evalUOne_neg {R : Type*} [CommRing R] (F : MvPowerSeries (Fin 3) R) :
    evalUOne (-F) = -evalUOne F := by ext e; simp [coeff_evalUOne, Finset.sum_neg_distrib]

private lemma evalUOne_sub {R : Type*} [CommRing R] (F G : MvPowerSeries (Fin 3) R) :
    evalUOne (F - G) = evalUOne F - evalUOne G := by
  ext e; simp [coeff_evalUOne, Finset.sum_sub_distrib]

private lemma evalUOne_monomial {R : Type*} [CommRing R] {d : Fin 3 →₀ ℕ} (hd : d 2 ≤ d 0 + d 1)
    (c : R) : isUBounded (monomial d c) ∧ evalUOne (monomial d c) = monomial (projXY d) c := by
  classical
  refine ⟨fun d' hd' ↦ by rw [coeff_monomial, ite_eq_right]; rintro rfl; omega, ?_⟩
  ext e; rw [coeff_evalUOne, coeff_monomial]
  split_ifs with he
  · subst he; rw [Finset.sum_eq_single (d 2)]
    · rw [liftDeg_projXY, coeff_monomial_same]
    · intro h _ hh; rw [coeff_monomial, ite_eq_right]
      exact fun hs ↦ hh (by simpa using congrArg (fun m : Fin 3 →₀ ℕ ↦ m 2) hs)
    · exact fun hnot ↦ absurd (Finset.mem_range.mpr (by simp; omega)) hnot
  · refine Finset.sum_eq_zero fun h _ ↦ ?_
    rw [coeff_monomial, ite_eq_right]; exact fun hs ↦ he (by rw [← projXY_liftDeg e h, hs])

private lemma isUBounded_and_evalUOne_C {R : Type*} [CommRing R] (c : R) :
    isUBounded (C c : MvPowerSeries (Fin 3) R) ∧
      evalUOne (C c : MvPowerSeries (Fin 3) R) = C c := by
  classical
  have hc3 : (C c : MvPowerSeries (Fin 3) R) = monomial 0 c := by
    ext d; simp [MvPowerSeries.coeff_C]
  have hc2 : (C c : MvPowerSeries (Fin 2) R) = monomial 0 c := by
    ext e; simp [MvPowerSeries.coeff_C]
  rw [hc3, hc2, ← show projXY 0 = 0 from fin2_ext (by simp) (by simp)]
  exact evalUOne_monomial (by simp) c

private lemma isUBounded_and_evalUOne_X {R : Type*} [CommRing R] (i : Fin 2) :
    isUBounded (X i.castSucc : MvPowerSeries (Fin 3) R) ∧
      evalUOne (X i.castSucc : MvPowerSeries (Fin 3) R) = X i := by
  classical
  have hx3 : (X i.castSucc : MvPowerSeries (Fin 3) R) = monomial (Finsupp.single i.castSucc 1) 1 :=
    by ext d; simp [MvPowerSeries.coeff_X, coeff_monomial]
  have hx2 : (X i : MvPowerSeries (Fin 2) R) = monomial (Finsupp.single i 1) 1 := by
    ext e; simp [MvPowerSeries.coeff_X, coeff_monomial]
  have hp : projXY (Finsupp.single i.castSucc 1) = Finsupp.single i 1 := by
    fin_cases i <;> exact fin2_ext (by simp) (by simp)
  rw [hx3, hx2, ← hp]
  exact evalUOne_monomial (by fin_cases i <;> simp) (1 : R)

private lemma isUBounded_sub {R : Type*} [CommRing R] {F G : MvPowerSeries (Fin 3) R}
    (hF : isUBounded F) (hG : isUBounded G) : isUBounded (F - G) :=
  fun d hd ↦ by rw [map_sub, hF d hd, hG d hd, sub_zero]

private lemma isUBounded_mul {R : Type*} [CommRing R] {F G : MvPowerSeries (Fin 3) R}
    (hF : isUBounded F) (hG : isUBounded G) : isUBounded (F * G) := by
  classical
  intro d hd; rw [MvPowerSeries.coeff_mul]
  refine Finset.sum_eq_zero fun p hp ↦ ?_
  rw [Finset.mem_antidiagonal] at hp
  have h0 := congrArg (fun m : Fin 3 →₀ ℕ ↦ m 0) hp
  have h1 := congrArg (fun m : Fin 3 →₀ ℕ ↦ m 1) hp
  have h2 := congrArg (fun m : Fin 3 →₀ ℕ ↦ m 2) hp
  simp only [Finsupp.add_apply] at h0 h1 h2
  by_cases hb1 : p.1 0 + p.1 1 < p.1 2
  · rw [hF p.1 hb1, zero_mul]
  · rw [hG p.2 (by omega), mul_zero]

private lemma evalUOne_mul {R : Type*} [CommRing R] {F G : MvPowerSeries (Fin 3) R}
    (hF : isUBounded F) (hG : isUBounded G) :
    evalUOne (F * G) = evalUOne F * evalUOne G := by
  classical
  ext e; rw [coeff_evalUOne, MvPowerSeries.coeff_mul]
  simp_rw [MvPowerSeries.coeff_mul, coeff_evalUOne, Finset.sum_mul_sum, ← Finset.sum_product']
  rw [Finset.sum_sigma', Finset.sum_sigma']
  set S₁ := (Finset.range (e 0 + e 1 + 1)).sigma fun h ↦ Finset.antidiagonal (liftDeg e h)
  set S₁' := S₁.filter fun y ↦ y.2.1 2 ≤ y.2.1 0 + y.2.1 1 ∧ y.2.2 2 ≤ y.2.2 0 + y.2.2 1
  set S₂ := (Finset.antidiagonal e).sigma fun p ↦
    Finset.range (p.1 0 + p.1 1 + 1) ×ˢ Finset.range (p.2 0 + p.2 1 + 1)
  have hS₁ : S₁' ⊆ S₁ := Finset.filter_subset _ S₁
  rw [← Finset.sum_subset hS₁]
  · symm
    refine Finset.sum_bij
      (fun x _ ↦ ⟨x.2.1 + x.2.2, (liftDeg x.1.1 x.2.1, liftDeg x.1.2 x.2.2)⟩) ?_ ?_ ?_ ?_
    · intro ⟨⟨e₁, e₂⟩, ⟨h₁, h₂⟩⟩ hx
      simp only [S₂, Finset.mem_sigma, Finset.mem_antidiagonal, Finset.mem_product,
        Finset.mem_range] at hx
      rcases hx with ⟨he, hh₁, hh₂⟩
      have he0 : e₁ 0 + e₂ 0 = e 0 := by rw [← he]; simp
      have he1 : e₁ 1 + e₂ 1 = e 1 := by rw [← he]; simp
      simp only [S₁', S₁, Finset.mem_filter, Finset.mem_sigma, Finset.mem_range,
        Finset.mem_antidiagonal, liftDeg_zero, liftDeg_one, liftDeg_two]
      exact ⟨⟨by omega, by rw [← liftDeg_add, he]⟩, by omega, by omega⟩
    · intro ⟨⟨e₁, e₂⟩, ⟨h₁, h₂⟩⟩ _ ⟨⟨e₁', e₂'⟩, ⟨h₁', h₂'⟩⟩ _ heq
      have hd := congrArg Sigma.snd heq
      have hd1 : liftDeg e₁ h₁ = liftDeg e₁' h₁' := congrArg Prod.fst hd
      have hd2 : liftDeg e₂ h₂ = liftDeg e₂' h₂' := congrArg Prod.snd hd
      have he1 : e₁ = e₁' := by rw [← projXY_liftDeg e₁ h₁, hd1, projXY_liftDeg]
      have he2 : e₂ = e₂' := by rw [← projXY_liftDeg e₂ h₂, hd2, projXY_liftDeg]
      have hh1 : h₁ = h₁' := by simpa using congrArg (fun m : Fin 3 →₀ ℕ ↦ m 2) hd1
      have hh2 : h₂ = h₂' := by simpa using congrArg (fun m : Fin 3 →₀ ℕ ↦ m 2) hd2
      subst he1 he2 hh1 hh2; rfl
    · intro ⟨h, ⟨d₁, d₂⟩⟩ hy
      simp only [S₁', S₁, Finset.mem_filter, Finset.mem_sigma, Finset.mem_range,
        Finset.mem_antidiagonal] at hy
      rcases hy with ⟨⟨hh, hd⟩, hb1, hb2⟩
      refine ⟨⟨(projXY d₁, projXY d₂), (d₁ 2, d₂ 2)⟩, ?_, ?_⟩
      · simp only [S₂, Finset.mem_sigma, Finset.mem_antidiagonal, Finset.mem_product,
          Finset.mem_range, projXY_zero, projXY_one]
        exact ⟨by rw [← projXY_add, hd, projXY_liftDeg], by omega, by omega⟩
      · have hd2 : d₁ 2 + d₂ 2 = h := by simpa using congrArg (fun m : Fin 3 →₀ ℕ ↦ m 2) hd
        exact Sigma.ext hd2 (heq_of_eq (Prod.ext (liftDeg_projXY d₁) (liftDeg_projXY d₂)))
    · intro _ _; rfl
  · intro ⟨h, ⟨d₁, d₂⟩⟩ hy hnot
    rw [Finset.mem_filter] at hnot; dsimp only at hnot
    by_cases hb1 : d₁ 0 + d₁ 1 < d₁ 2
    · rw [hF d₁ hb1, zero_mul]
    · rw [hG d₂ (by by_contra hle; exact hnot ⟨hy, by omega, by omega⟩), mul_zero]

private lemma isUBounded_and_evalUOne_pow {R : Type*} [CommRing R] {F : MvPowerSeries (Fin 3) R}
    (hF : isUBounded F) (n : ℕ) : isUBounded (F ^ n) ∧ evalUOne (F ^ n) = (evalUOne F) ^ n := by
  induction n with
  | zero => simpa [pow_zero] using isUBounded_and_evalUOne_C (1 : R)
  | succ n ih =>
    exact ⟨by rw [pow_succ]; exact isUBounded_mul ih.1 hF,
      by rw [pow_succ, evalUOne_mul ih.1 hF, ih.2, pow_succ]⟩

private lemma isUBounded_and_evalUOne_X0_X1_one_sub_X2 {R : Type*} [CommRing R] :
    isUBounded (X 0 * X 1 * (1 - X 2) : MvPowerSeries (Fin 3) R) ∧
      evalUOne (X 0 * X 1 * (1 - X 2) : MvPowerSeries (Fin 3) R) = 0 := by
  have hxyz : (X 0 * X 1 * X 2 : MvPowerSeries (Fin 3) R) =
      monomial (liftDeg (pairDeg 1 1) 1) 1 := by
    rw [monomial_one_eq, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), Fin.prod_univ_three]
    simp [mul_assoc]
  have hxy : (X 0 * X 1 : MvPowerSeries (Fin 2) R) = monomial (pairDeg 1 1) 1 := by
    rw [monomial_one_eq, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), Fin.prod_univ_two]; simp
  have hmon := evalUOne_monomial (d := liftDeg (pairDeg 1 1) 1) (by simp) (1 : R)
  rw [projXY_liftDeg, ← hxyz, ← hxy] at hmon
  have hx0 : isUBounded (X 0 : MvPowerSeries (Fin 3) R) ∧
      evalUOne (X 0 : MvPowerSeries (Fin 3) R) = X 0 := isUBounded_and_evalUOne_X 0
  have hx1 : isUBounded (X 1 : MvPowerSeries (Fin 3) R) ∧
      evalUOne (X 1 : MvPowerSeries (Fin 3) R) = X 1 := isUBounded_and_evalUOne_X 1
  have heq : (X 0 * X 1 * (1 - X 2) : MvPowerSeries (Fin 3) R) =
      X 0 * X 1 - X 0 * X 1 * X 2 := by ring
  exact ⟨by rw [heq]; exact isUBounded_sub (isUBounded_mul hx0.1 hx1.1) hmon.1,
    by rw [heq, evalUOne_sub, evalUOne_mul hx0.1 hx1.1, hx0.2, hx1.2, hmon.2, sub_self]⟩

private lemma isUBounded_and_evalUOne_twoVarPowerSum {R : Type*} [CommRing R]
    {e₁ e₂ : MvPowerSeries (Fin 3) R} (he₁ : isUBounded e₁) (he₂ : isUBounded e₂) (n : ℕ) :
    isUBounded (twoVarPowerSum e₁ e₂ n) ∧
      evalUOne (twoVarPowerSum e₁ e₂ n) = twoVarPowerSum (evalUOne e₁) (evalUOne e₂) n := by
  suffices h : ∀ m : ℕ,
      (isUBounded (twoVarPowerSum e₁ e₂ m) ∧
        evalUOne (twoVarPowerSum e₁ e₂ m) = twoVarPowerSum (evalUOne e₁) (evalUOne e₂) m) ∧
      (isUBounded (twoVarPowerSum e₁ e₂ (m + 1)) ∧
        evalUOne (twoVarPowerSum e₁ e₂ (m + 1)) =
          twoVarPowerSum (evalUOne e₁) (evalUOne e₂) (m + 1)) from (h n).1
  intro m; induction m with
  | zero =>
    refine ⟨⟨?_, ?_⟩, ⟨by simpa only [zero_add, twoVarPowerSum_one] using he₁,
        by simp only [zero_add, twoVarPowerSum_one]⟩⟩
    · rw [twoVarPowerSum_zero, ← map_ofNat C 2]; exact (isUBounded_and_evalUOne_C 2).1
    · rw [twoVarPowerSum_zero, twoVarPowerSum_zero, ← map_ofNat C 2,
        (isUBounded_and_evalUOne_C 2).2, map_ofNat]
  | succ m ih =>
    exact ⟨ih.2, ⟨by rw [twoVarPowerSum_add_two]; exact
        isUBounded_sub (isUBounded_mul he₁ ih.2.1) (isUBounded_mul he₂ ih.1.1),
      by rw [twoVarPowerSum_add_two, twoVarPowerSum_add_two, evalUOne_sub,
        evalUOne_mul he₁ ih.2.1, evalUOne_mul he₂ ih.1.1, ih.2.2, ih.1.2]⟩⟩

private lemma isUBounded_ozPolyTerm {R : Type*} [CommRing R] (n : ℕ) :
    isUBounded (ozPolyTerm (R := R) n) := by
  have hx0 : isUBounded (X 0 : MvPowerSeries (Fin 3) R) := (isUBounded_and_evalUOne_X 0).1
  have hx1 : isUBounded (X 1 : MvPowerSeries (Fin 3) R) := (isUBounded_and_evalUOne_X 1).1
  have hneg : isUBounded (-(X 0 * X 1 * (1 - X 2)) : MvPowerSeries (Fin 3) R) :=
    fun d hd ↦ by rw [map_neg, isUBounded_and_evalUOne_X0_X1_one_sub_X2.1 d hd, neg_zero]
  rw [ozPolyTerm_def]
  exact isUBounded_sub (isUBounded_and_evalUOne_pow hx0 n).1
    (isUBounded_and_evalUOne_twoVarPowerSum (isUBounded_sub hx0 hx1) hneg n).1

private lemma evalUOne_ozPolyTerm {R : Type*} [CommRing R] {n : ℕ} (hn : 1 ≤ n) :
    evalUOne (ozPolyTerm (R := R) n) = (X 0) ^ n - (X 0 - X 1) ^ n := by
  have hx0 : isUBounded (X 0 : MvPowerSeries (Fin 3) R) ∧
      evalUOne (X 0 : MvPowerSeries (Fin 3) R) = X 0 := isUBounded_and_evalUOne_X 0
  have hx1 : isUBounded (X 1 : MvPowerSeries (Fin 3) R) ∧
      evalUOne (X 1 : MvPowerSeries (Fin 3) R) = X 1 := isUBounded_and_evalUOne_X 1
  have hneg : isUBounded (-(X 0 * X 1 * (1 - X 2)) : MvPowerSeries (Fin 3) R) :=
    fun d hd ↦ by rw [map_neg, isUBounded_and_evalUOne_X0_X1_one_sub_X2.1 d hd, neg_zero]
  rw [ozPolyTerm_def, evalUOne_sub, (isUBounded_and_evalUOne_pow hx0.1 n).2, hx0.2,
    (isUBounded_and_evalUOne_twoVarPowerSum (isUBounded_sub hx0.1 hx1.1) hneg n).2,
    evalUOne_sub, hx0.2, hx1.2, evalUOne_neg, isUBounded_and_evalUOne_X0_X1_one_sub_X2.2,
    neg_zero, twoVarPowerSum_zero_right _ hn]

private lemma evalUOne_ozSeries : evalUOne ozSeries = fixedWeightDepthSeries := by
  ext e
  rw [coeff_evalUOne, coeff_fixedWeightDepthSeries, ← sum_heightSum_eq_fixedWeightDepthSum,
    ← Finset.sum_subset (Finset.range_mono (by omega : e 1 + 1 ≤ e 0 + e 1 + 1))]
  · exact Finset.sum_congr rfl fun h _ ↦ by simp [coeff_ozSeries]
  · intro h _ hnot; rw [Finset.mem_range] at hnot
    simp only [coeff_ozSeries, liftDeg_zero, liftDeg_one, liftDeg_two]
    rw [heightSum_def, heightIndexSet_eq_empty_of_gt (by omega), Finset.sum_empty]

private lemma isUBounded_ozLogExponent : isUBounded ozLogExponent := fun d hd ↦ by
  rw [coeff_ozLogExponent]
  split_ifs with h0
  · rfl
  · rw [isUBounded_ozPolyTerm (d 0 + d 1) d hd, mul_zero]

private lemma evalUOne_ozLogExponent : evalUOne ozLogExponent = fixedWeightDepthLogExponent := by
  ext e; rw [coeff_evalUOne, coeff_fixedWeightDepthLogExponent]
  by_cases h0 : e 0 + e 1 = 0
  · rw [ite_eq_left h0]
    exact Finset.sum_eq_zero fun h _ ↦ by
      rw [coeff_ozLogExponent, liftDeg_zero, liftDeg_one, ite_eq_left h0]
  · rw [ite_eq_right h0]
    have hsum : (∑ h ∈ Finset.range (e 0 + e 1 + 1), coeff (liftDeg e h) ozLogExponent) =
        ∑ h ∈ Finset.range (e 0 + e 1 + 1),
          (algebraMap ℚ KanekoZagierRing ((e 0 + e 1 : ℕ) : ℚ)⁻¹ *
            finiteMultipleZetaLevelTwo ![e 0 + e 1]) *
            coeff (liftDeg e h) (ozPolyTerm (e 0 + e 1)) :=
      Finset.sum_congr rfl fun h _ ↦ by
        rw [coeff_ozLogExponent, liftDeg_zero, liftDeg_one, ite_eq_right h0]
    rw [hsum, ← Finset.mul_sum, ← coeff_evalUOne, evalUOne_ozPolyTerm (by omega)]

private lemma coeff_pow_eq_zero_of_xy_lt {A : Type*} [CommRing A]
    {L : MvPowerSeries (Fin 3) A} (hL0 : ∀ d : Fin 3 →₀ ℕ, d 0 + d 1 = 0 → coeff d L = 0) :
    ∀ (j : ℕ) (d : Fin 3 →₀ ℕ), d 0 + d 1 < j → coeff d (L ^ j) = 0
  | 0, _, hd => absurd hd (Nat.not_lt_zero _)
  | j + 1, d, hd => by
    classical
    rw [pow_succ, MvPowerSeries.coeff_mul]
    refine Finset.sum_eq_zero fun p hp ↦ ?_
    rw [Finset.mem_antidiagonal] at hp
    have h0 := congrArg (fun m : Fin 3 →₀ ℕ ↦ m 0) hp
    have h1 := congrArg (fun m : Fin 3 →₀ ℕ ↦ m 1) hp
    simp only [Finsupp.add_apply] at h0 h1
    by_cases h2 : p.2 0 + p.2 1 = 0
    · rw [hL0 p.2 h2, mul_zero]
    · rw [coeff_pow_eq_zero_of_xy_lt hL0 j p.1 (by omega), zero_mul]

private lemma evalUOne_formalExp {A : Type*} [CommRing A] [Algebra ℚ A]
    {L : MvPowerSeries (Fin 3) A} (hL : isUBounded L) (hL0 : constantCoeff L = 0) :
    evalUOne (formalExp L) = formalExp (evalUOne L) := by
  have hxy0 : ∀ d : Fin 3 →₀ ℕ, d 0 + d 1 = 0 → coeff d L = 0 := fun d hd ↦ by
    by_cases hd2 : d 2 = 0
    · have hd0 : d = 0 := fin3_ext (by simp; omega) (by simp; omega) (by simpa using hd2)
      rwa [hd0, coeff_zero_eq_constantCoeff]
    · exact hL d (by omega)
  have heval0 : constantCoeff (evalUOne L) = 0 := by
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_evalUOne]
    simp only [Finsupp.coe_zero, Pi.zero_apply, add_zero, zero_add, Finset.sum_range_one]
    exact hxy0 _ (by simp)
  ext e
  rw [coeff_evalUOne, formalExp_def (evalUOne L),
    PowerSeries.coeff_subst_eq_sum_range_degree heval0, degree_fin2]
  have hterm : ∀ h ∈ Finset.range (e 0 + e 1 + 1),
      coeff (liftDeg e h) (formalExp L) =
        ∑ j ∈ Finset.range (e 0 + e 1 + 1),
          PowerSeries.coeff j (PowerSeries.exp A) • coeff (liftDeg e h) (L ^ j) := by
    intro h _; rw [formalExp_def, PowerSeries.coeff_subst_eq_sum_range_degree hL0]
    have hdeg : e 0 + e 1 ≤ (liftDeg e h).degree := by
      change e 0 + e 1 ≤ (liftDeg e h).sum fun _ n ↦ n
      rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fin.sum_univ_three]; simp
    symm; refine Finset.sum_subset (Finset.range_mono (by omega)) fun j _ hjnot ↦ ?_
    rw [Finset.mem_range] at hjnot
    rw [coeff_pow_eq_zero_of_xy_lt hxy0 j (liftDeg e h) (by simp; omega), smul_zero]
  rw [Finset.sum_congr rfl hterm, Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ ↦ by
    rw [← Finset.smul_sum, ← coeff_evalUOne, (isUBounded_and_evalUOne_pow hL j).2]

/-- Exponential generating series formula for sums $S(k, r)$ of level-two finite multiple zeta
values of fixed weight $k$ and depth $r$:
$$1 + \sum_{k \ge r \ge 1} S(k, r)\, x^{k-r} y^r =
  \exp\!\left(\sum_{n \ge 1} \frac{\zeta_{\mathcal{A}}^{(2)}(n)}{n}
    \bigl(x^n - (x - y)^n\bigr)\right)$$
in $\mathcal{A}[[x, y]]$. -/
theorem fixedWeightDepthSeries_eq_formalExp :
    fixedWeightDepthSeries = MvPowerSeries.formalExp fixedWeightDepthLogExponent := by
  have h := congrArg evalUOne ozSeries_eq_formalExp
  rwa [evalUOne_ozSeries,
    evalUOne_formalExp isUBounded_ozLogExponent constantCoeff_ozLogExponent,
    evalUOne_ozLogExponent] at h

end FixedWeightDepth

/-! ### 2. Invariance under $x \mapsto y - x$ and Depth-Reduction Relations -/

section DepthReduction

private lemma hasSubst_sub_X1_X0 {R : Type*} [CommRing R] :
    HasSubst (![X 1 - X 0, X 1] : Fin 2 → MvPowerSeries (Fin 2) R) :=
  hasSubst_of_constantCoeff_zero fun s ↦ by fin_cases s <;> simp

private lemma coeff_sub_X1_X0_pow_mul_X1_pow {R : Type*} [CommRing R] (a b : ℕ)
    (e : Fin 2 →₀ ℕ) :
    coeff e (((X 1 - X 0 : MvPowerSeries (Fin 2) R) ^ a) * (X 1) ^ b) =
      if a + b = e 0 + e 1 ∧ e 0 ≤ a then (-1 : R) ^ (e 0) * (a.choose (e 0) : R) else 0 := by
  have hexp : ((X 1 - X 0 : MvPowerSeries (Fin 2) R) ^ a) * (X 1) ^ b =
      ∑ m ∈ Finset.range (a + 1), C ((-1 : R) ^ m * (a.choose m : R)) *
        ((X 0 : MvPowerSeries (Fin 2) R) ^ m * (X 1) ^ (a - m + b)) := by
    rw [sub_eq_add_neg, add_comm, add_pow, Finset.sum_mul]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    have hneg : (-X 0 : MvPowerSeries (Fin 2) R) ^ m = C ((-1 : R) ^ m) * (X 0) ^ m := by
      rw [show (-X 0 : MvPowerSeries (Fin 2) R) = C (-1 : R) * X 0 by
          rw [map_neg, map_one, neg_one_mul], mul_pow, ← map_pow]
    rw [hneg, map_mul, map_natCast, pow_add]; ring
  rw [hexp, map_sum]
  split_ifs with hcond
  · rcases hcond with ⟨hab, hle⟩; rw [Finset.sum_eq_single (e 0)]
    · rw [MvPowerSeries.coeff_C_mul, coeff_X0_pow_mul_X1_pow,
        ite_eq_left ⟨rfl, by omega⟩, mul_one]
    · intro m _ hmne; rw [MvPowerSeries.coeff_C_mul, coeff_X0_pow_mul_X1_pow,
        ite_eq_right (fun h ↦ hmne h.1.symm), mul_zero]
    · exact fun hnot ↦ absurd (Finset.mem_range.mpr (by omega)) hnot
  · refine Finset.sum_eq_zero fun m hm ↦ ?_
    rw [Finset.mem_range] at hm
    rw [MvPowerSeries.coeff_C_mul, coeff_X0_pow_mul_X1_pow, ite_eq_right, mul_zero]
    rintro ⟨he0, he1⟩; exact hcond ⟨by omega, by omega⟩

private lemma subst_sub_fixedWeightDepthLogExponent :
    MvPowerSeries.subst ![MvPowerSeries.X 1 - MvPowerSeries.X 0, MvPowerSeries.X 1]
        fixedWeightDepthLogExponent = fixedWeightDepthLogExponent := by
  set σ_sub : Fin 2 → MvPowerSeries (Fin 2) KanekoZagierRing := ![X 1 - X 0, X 1]
  have hσ : HasSubst σ_sub := hasSubst_sub_X1_X0
  ext e; set M : ℕ := e 0 + e 1
  set S_M : MvPowerSeries (Fin 2) KanekoZagierRing := ∑ n ∈ Finset.Icc 1 M,
    C (algebraMap ℚ KanekoZagierRing (n : ℚ)⁻¹ * finiteMultipleZetaLevelTwo ![n]) *
      ((X 0 : MvPowerSeries (Fin 2) KanekoZagierRing) ^ n - (X 0 - X 1) ^ n)
  have hSM_inv : subst σ_sub S_M = S_M := by
    simp only [S_M, ← substAlgHom_apply hσ, map_sum, map_mul, map_sub, map_pow]
    refine Finset.sum_congr rfl fun n hn ↦ ?_
    have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
    simp only [substAlgHom_apply hσ, subst_C, subst_X hσ, σ_sub, Matrix.cons_val_zero,
      Matrix.cons_val_one, sub_sub_cancel_left]
    by_cases heven : Even n
    · simp [finiteMultipleZetaLevelTwo_of_even_pos hn1 heven]
    · have hodd : Odd n := Nat.not_even_iff_odd.mp heven
      rw [show (X 1 - X 0 : MvPowerSeries (Fin 2) KanekoZagierRing) = -(X 0 - X 1) by ring,
        hodd.neg_pow, hodd.neg_pow]; ring
  have hdiff : coeff e (subst σ_sub (fixedWeightDepthLogExponent - S_M)) = 0 := by
    rw [coeff_subst hσ]; refine finsum_eq_zero_of_forall_eq_zero fun d ↦ ?_
    rw [Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), Fin.prod_univ_two]
    simp only [σ_sub, Matrix.cons_val_zero, Matrix.cons_val_one, coeff_sub_X1_X0_pow_mul_X1_pow]
    split_ifs with hcond
    · rw [map_sub, ← coeff_fixedWeightDepthLogExponent_eq_sum (by omega : d 0 + d 1 ≤ M),
        sub_self, zero_smul]
    · rw [smul_zero]
  have hsub_eq := congrArg (coeff e) (subst_sub hσ fixedWeightDepthLogExponent S_M)
  rw [hdiff, map_sub, hSM_inv] at hsub_eq
  rw [sub_eq_zero.mp hsub_eq.symm, ← coeff_fixedWeightDepthLogExponent_eq_sum (le_refl M)]

/-- Invariance of the fixed weight and depth generating series `fixedWeightDepthSeries` under the
substitution $(x, y) \mapsto (y - x, y)$. -/
theorem subst_sub_fixedWeightDepthSeries :
    MvPowerSeries.subst ![MvPowerSeries.X 1 - MvPowerSeries.X 0, MvPowerSeries.X 1]
        fixedWeightDepthSeries = fixedWeightDepthSeries := by
  rw [fixedWeightDepthSeries_eq_formalExp,
    subst_formalExp hasSubst_sub_X1_X0
      (by rw [constantCoeff_fixedWeightDepthLogExponent]; exact IsNilpotent.zero),
    subst_sub_fixedWeightDepthLogExponent]

private lemma fixedWeightDepthSum_zero_right_of_pos {k : ℕ} (hk : 1 ≤ k) :
    fixedWeightDepthSum k 0 = 0 := by
  rw [fixedWeightDepthSum_def, show weightIndexSet k 0 = ∅ by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro v hv; have := (mem_weightIndexSet_iff.mp hv).2; simp at this; omega, Finset.sum_empty]

/-- Alternating binomial relation for fixed weight and depth level-two sums $S(k, r)$ with
$1 \le r \le k$:
$$S(k, r) = (-1)^{k-r} \sum_{j=1}^r \binom{k - j}{r - j} S(k, j).$$ -/
theorem fixedWeightDepthSum_eq_alternating_sum {k r : ℕ} (hr1 : 1 ≤ r) (hrk : r ≤ k) :
    fixedWeightDepthSum k r =
      (-1 : KanekoZagierRing) ^ (k - r) *
        ∑ j ∈ Finset.Icc 1 r,
          ((k - j).choose (r - j) : KanekoZagierRing) * fixedWeightDepthSum k j := by
  set e : Fin 2 →₀ ℕ := pairDeg (k - r) r
  have hinv := congrArg (coeff e) subst_sub_fixedWeightDepthSeries.symm
  rw [coeff_fixedWeightDepthSeries, show e 0 + e 1 = k by simp [e]; omega] at hinv
  simp only [e, pairDeg_one] at hinv
  rw [hinv, coeff_subst hasSubst_sub_X1_X0]
  set f : (Fin 2 →₀ ℕ) → KanekoZagierRing := fun d ↦ coeff d fixedWeightDepthSeries •
    coeff (pairDeg (k - r) r) (d.prod fun s m ↦
      ((![X 1 - X 0, X 1] : Fin 2 → MvPowerSeries (Fin 2) KanekoZagierRing) s) ^ m)
  have hf_eval (d : Fin 2 →₀ ℕ) : f d = fixedWeightDepthSum (d 0 + d 1) (d 1) *
      (if d 0 + d 1 = k - r + r ∧ k - r ≤ d 0 then
        (-1 : KanekoZagierRing) ^ (k - r) * ((d 0).choose (k - r) : KanekoZagierRing) else 0) := by
    dsimp only [f]; rw [Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), Fin.prod_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, coeff_sub_X1_X0_pow_mul_X1_pow,
      pairDeg_zero, pairDeg_one, coeff_fixedWeightDepthSeries, smul_eq_mul]
  set T : Finset (Fin 2 →₀ ℕ) := (Finset.Icc 1 r).image fun j ↦ pairDeg (k - j) j
  have hsupp : Function.support f ⊆ (T : Set (Fin 2 →₀ ℕ)) := fun d hd ↦ by
    rw [Function.mem_support, hf_eval] at hd; split_ifs at hd with hcond
    · rcases hcond with ⟨hdsum, hdle⟩; rw [show k - r + r = k by omega] at hdsum
      by_cases hd1 : d 1 = 0
      · exact absurd (by rw [hdsum, hd1, fixedWeightDepthSum_zero_right_of_pos (by omega),
          zero_mul]) hd
      · simp only [T, Finset.coe_image, Set.mem_image, Finset.mem_coe, Finset.mem_Icc]
        exact ⟨d 1, ⟨by omega, by omega⟩, fin2_ext (by simp; omega) (by simp)⟩
    · exact absurd (mul_zero _) hd
  rw [finsum_eq_sum_of_support_subset f hsupp, Finset.sum_image]
  · rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [Finset.mem_Icc] at hj
    rw [hf_eval, pairDeg_zero, pairDeg_one, ite_eq_left ⟨by omega, by omega⟩,
      show k - j + j = k by omega, show (k - j).choose (k - r) = (k - j).choose (r - j) by
        rw [← show k - j - (r - j) = k - r by omega, Nat.choose_symm (by omega)]]; ring
  · intro j₁ _ j₂ _ heq; simpa using congrArg (fun d : Fin 2 →₀ ℕ ↦ d 1) heq

/-- Explicit depth-reduction formula for $S(k, r)$ when $k - r$ is odd and $1 \le r \le k$:
$$S(k, r) = -\frac{1}{2} \sum_{j=1}^{r-1} \binom{k - j}{r - j} S(k, j).$$ -/
theorem fixedWeightDepthSum_of_odd_sub {k r : ℕ} (hr1 : 1 ≤ r) (hrk : r ≤ k)
    (hodd : Odd (k - r)) :
    fixedWeightDepthSum k r =
      algebraMap ℚ KanekoZagierRing (-1 / 2) *
        ∑ j ∈ Finset.Icc 1 (r - 1),
          ((k - j).choose (r - j) : KanekoZagierRing) * fixedWeightDepthSum k j := by
  have hsplit : Finset.Icc 1 r = insert r (Finset.Icc 1 (r - 1)) := by
    ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  have halt := fixedWeightDepthSum_eq_alternating_sum hr1 hrk
  rw [hodd.neg_one_pow, hsplit, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega)] at halt
  simp only [Nat.sub_self, Nat.choose_zero_right, Nat.cast_one, one_mul] at halt
  have htwo : (2 : KanekoZagierRing) * fixedWeightDepthSum k r =
      -∑ j ∈ Finset.Icc 1 (r - 1),
        ((k - j).choose (r - j) : KanekoZagierRing) * fixedWeightDepthSum k j := by
    linear_combination halt
  have hhalf : algebraMap ℚ KanekoZagierRing (1 / 2) * (2 : KanekoZagierRing) = 1 := by
    rw [← map_ofNat (algebraMap ℚ KanekoZagierRing) 2, ← map_mul]; norm_num
  rw [show algebraMap ℚ KanekoZagierRing (-1 / 2) = -algebraMap ℚ KanekoZagierRing (1 / 2) by
    rw [← map_neg]; congr 1; norm_num]
  linear_combination -hhalf * fixedWeightDepthSum k r +
    algebraMap ℚ KanekoZagierRing (1 / 2) * htwo

/-- Vanishing binomial relation among lower-depth level-two sums when $k - r$ is even and
$1 \le r \le k$:
$$\sum_{j=1}^{r-1} \binom{k - j}{r - j} S(k, j) = 0.$$ -/
theorem sum_choose_fixedWeightDepthSum_of_even_sub {k r : ℕ} (hr1 : 1 ≤ r) (hrk : r ≤ k)
    (heven : Even (k - r)) :
    ∑ j ∈ Finset.Icc 1 (r - 1),
      ((k - j).choose (r - j) : KanekoZagierRing) * fixedWeightDepthSum k j = 0 := by
  have hsplit : Finset.Icc 1 r = insert r (Finset.Icc 1 (r - 1)) := by
    ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  have halt := fixedWeightDepthSum_eq_alternating_sum hr1 hrk
  rw [heven.neg_one_pow, one_mul, hsplit,
    Finset.sum_insert (by simp only [Finset.mem_Icc]; omega)] at halt
  simp only [Nat.sub_self, Nat.choose_zero_right, Nat.cast_one, one_mul] at halt
  linear_combination -halt

end DepthReduction

/-! ### 3. Height-Zero Generating Series, Recurrence, and Evaluations -/

section HeightZero

private lemma vec3_zero {α : Type*} (a b c : α) : (![a, b, c] : Fin 3 → α) 0 = a := rfl
private lemma vec3_one {α : Type*} (a b c : α) : (![a, b, c] : Fin 3 → α) 1 = b := rfl
private lemma vec3_two {α : Type*} (a b c : α) : (![a, b, c] : Fin 3 → α) 2 = c := rfl

private lemma hasSubst_zero_X_zero {R : Type*} [CommRing R] :
    HasSubst (![0, PowerSeries.X, 0] : Fin 3 → PowerSeries R) :=
  hasSubst_of_constantCoeff_zero fun s ↦ by fin_cases s <;> simp [← PowerSeries.constantCoeff_eq]

private lemma coeff_subst_zero_X_zero {R : Type*} [CommRing R]
    (F : MvPowerSeries (Fin 3) R) (r : ℕ) :
    PowerSeries.coeff r (MvPowerSeries.subst ![0, PowerSeries.X, 0] F) =
      coeff (Finsupp.single 1 r) F := by
  rw [← PowerSeries.coeff_coeToMvPowerSeries, coeff_subst hasSubst_zero_X_zero,
    finsum_eq_single _ (Finsupp.single 1 r)]
  · rw [Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), Fin.prod_univ_three,
      vec3_zero, vec3_one, vec3_two]
    have h0 : (Finsupp.single (1 : Fin 3) r) 0 = 0 := by simp
    have h1 : (Finsupp.single (1 : Fin 3) r) 1 = r := by simp
    have h2 : (Finsupp.single (1 : Fin 3) r) 2 = 0 := by simp
    rw [h0, h2, pow_zero, h1, one_mul, mul_one, PowerSeries.coeff_coeToMvPowerSeries,
      PowerSeries.coeff_X_pow_self, smul_eq_mul, mul_one]
  · intro d hd
    rw [Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), Fin.prod_univ_three,
      vec3_zero, vec3_one, vec3_two]
    by_cases hd0 : d 0 = 0
    · by_cases hd2 : d 2 = 0
      · have hd1 : d 1 ≠ r := fun h1 ↦ hd
          (fin3_ext (by simp [hd0]) (by simp [h1]) (by simp [hd2]))
        simp only [hd0, hd2, pow_zero, one_mul, mul_one, PowerSeries.coeff_coeToMvPowerSeries]
        rw [PowerSeries.coeff_X_pow, ite_eq_right hd1.symm, smul_zero]
      · rw [zero_pow hd2, mul_zero, map_zero, smul_zero]
    · rw [zero_pow hd0, zero_mul, zero_mul, map_zero, smul_zero]

private lemma subst_zero_X_zero_ozSeries :
    MvPowerSeries.subst (![0, PowerSeries.X, 0] : Fin 3 → PowerSeries KanekoZagierRing)
        ozSeries = heightZeroSeries := by
  ext r; rw [coeff_subst_zero_X_zero, coeff_ozSeries, coeff_heightZeroSeries]
  simp [heightSum_zero_self]

private lemma subst_zero_X_zero_ozLogExponent :
    MvPowerSeries.subst (![0, PowerSeries.X, 0] : Fin 3 → PowerSeries KanekoZagierRing)
        ozLogExponent = heightZeroLogExponent := by
  have hσ : HasSubst (![0, PowerSeries.X, 0] : Fin 3 → PowerSeries KanekoZagierRing) :=
    hasSubst_zero_X_zero
  let φ := substAlgHom (R := KanekoZagierRing) hσ
  ext n; rw [coeff_subst_zero_X_zero, coeff_ozLogExponent, coeff_heightZeroLogExponent]
  simp only [Fin.isValue, ne_eq, zero_ne_one, not_false_eq_true, Finsupp.single_eq_of_ne,
    Finsupp.single_eq_same, zero_add]
  by_cases hn0 : n = 0
  · subst hn0; simp
  · rw [ite_eq_right hn0, ← coeff_subst_zero_X_zero]
    have hpoly : MvPowerSeries.subst
        (![0, PowerSeries.X, 0] : Fin 3 → PowerSeries KanekoZagierRing)
        (ozPolyTerm (R := KanekoZagierRing) n) =
        -(-PowerSeries.X : PowerSeries KanekoZagierRing) ^ n := by
      rw [← substAlgHom_apply (R := KanekoZagierRing) hσ]
      change φ (ozPolyTerm (R := KanekoZagierRing) n) = _
      rw [ozPolyTerm_def, map_sub, map_pow]
      change (φ (X 0 : MvPowerSeries (Fin 3) KanekoZagierRing)) ^ n - φ.toRingHom
        (twoVarPowerSum (X 0 - X 1 : MvPowerSeries (Fin 3) KanekoZagierRing)
          (-(X 0 * X 1 * (1 - X 2))) n) = _
      rw [map_twoVarPowerSum φ.toRingHom]
      simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, φ, map_sub, map_neg, map_mul, map_one,
        substAlgHom_apply (R := KanekoZagierRing) hσ, subst_X hσ, vec3_zero, vec3_one, vec3_two,
        zero_sub, zero_mul, neg_zero]
      rw [zero_pow hn0, twoVarPowerSum_zero_right _ (by omega), zero_sub]
    rw [hpoly]; split_ifs with hodd
    · rw [hodd.neg_pow, neg_neg, PowerSeries.coeff_X_pow_self, mul_one]
    · rw [finiteMultipleZetaLevelTwo_of_even_pos (by omega) (Nat.not_odd_iff_even.mp hodd),
        mul_zero, zero_mul]

/-- Exponential generating series formula for height-zero level-two finite multiple zeta values
$\zeta_{\mathcal{A}}^{(2)}(\{1\}^r)$:
$$\sum_{r \ge 0} \zeta_{\mathcal{A}}^{(2)}(\{1\}^r)\, y^r =
  \exp\!\left(\sum_{\substack{n \ge 1 \\ n\text{ odd}}}
    \frac{\zeta_{\mathcal{A}}^{(2)}(n)}{n}\, y^n\right)$$
in $\mathcal{A}[[y]]$. -/
theorem heightZeroSeries_eq_formalExp :
    heightZeroSeries = MvPowerSeries.formalExp heightZeroLogExponent := by
  have h := congrArg
    (MvPowerSeries.subst (![0, PowerSeries.X, 0] : Fin 3 → PowerSeries KanekoZagierRing))
    ozSeries_eq_formalExp
  rwa [subst_zero_X_zero_ozSeries,
    subst_formalExp hasSubst_zero_X_zero
      (by rw [constantCoeff_ozLogExponent]; exact IsNilpotent.zero),
    subst_zero_X_zero_ozLogExponent] at h

/-- Recursive relation expressing $r\,\zeta_{\mathcal{A}}^{(2)}(\{1\}^r)$ for $r \ge 1$ in terms
of odd-weight depth-one level-two finite multiple zeta values:
$$r\,\zeta_{\mathcal{A}}^{(2)}(\{1\}^r) =
  \sum_{\substack{1 \le n \le r \\ n\text{ odd}}}
    \zeta_{\mathcal{A}}^{(2)}(n)\,\zeta_{\mathcal{A}}^{(2)}(\{1\}^{r-n}).$$ -/
theorem mul_finiteMultipleZetaLevelTwo_all_ones {r : ℕ} (hr : 1 ≤ r) :
    (r : KanekoZagierRing) * finiteMultipleZetaLevelTwo (fun _ : Fin r ↦ 1) =
      ∑ n ∈ (Finset.Icc 1 r).filter Odd,
        finiteMultipleZetaLevelTwo ![n] *
          finiteMultipleZetaLevelTwo (fun _ : Fin (r - n) ↦ 1) := by
  have h0 : MvPowerSeries.constantCoeff heightZeroLogExponent = 0 := by
    rw [← PowerSeries.constantCoeff_eq, constantCoeff_heightZeroLogExponent]
  have hderiv : pderiv () heightZeroSeries =
      heightZeroSeries * pderiv () heightZeroLogExponent := by
    conv_lhs => rw [heightZeroSeries_eq_formalExp]
    rw [pderiv_formalExp h0 (), ← heightZeroSeries_eq_formalExp]
  have hc := congrArg (PowerSeries.coeff (r - 1)) hderiv
  have hlhs : PowerSeries.coeff (r - 1) (pderiv () heightZeroSeries) =
      (r : KanekoZagierRing) * finiteMultipleZetaLevelTwo (fun _ : Fin r ↦ 1) := by
    rw [← PowerSeries.coeff_coeToMvPowerSeries, coeff_pderiv,
      show Finsupp.single () (r - 1) + Finsupp.single () 1 = Finsupp.single () r by
        rw [← Finsupp.single_add, Nat.sub_add_cancel hr],
      PowerSeries.coeff_coeToMvPowerSeries, coeff_heightZeroSeries, Finsupp.single_eq_same,
      show ((r - 1 : ℕ) : KanekoZagierRing) + 1 = (r : KanekoZagierRing) by
        exact_mod_cast Nat.sub_add_cancel hr, mul_comm]
  rw [hlhs, PowerSeries.coeff_mul] at hc; rw [hc, Finset.sum_filter]
  refine Finset.sum_bij (fun p _ ↦ p.2 + 1) ?_ ?_ ?_ ?_
  · intro p hp; rw [Finset.mem_antidiagonal] at hp; rw [Finset.mem_Icc]; omega
  · intro p₁ hp₁ p₂ hp₂ heq
    rw [Finset.mem_antidiagonal] at hp₁ hp₂; exact Prod.ext (by omega) (by omega)
  · intro n hn; rw [Finset.mem_Icc] at hn
    exact ⟨(r - n, n - 1), Finset.mem_antidiagonal.mpr (by omega), by omega⟩
  · intro p hp; rw [Finset.mem_antidiagonal] at hp
    rw [coeff_heightZeroSeries, ← PowerSeries.coeff_coeToMvPowerSeries, coeff_pderiv,
      ← Finsupp.single_add, PowerSeries.coeff_coeToMvPowerSeries, coeff_heightZeroLogExponent,
      show r - (p.2 + 1) = p.1 by omega, Finsupp.single_eq_same]
    split_ifs with hodd
    · have hinv : algebraMap ℚ KanekoZagierRing ((p.2 + 1 : ℕ) : ℚ)⁻¹ *
          ((p.2 : KanekoZagierRing) + 1) = 1 := by
        rw [show ((p.2 : KanekoZagierRing) + 1) =
            algebraMap ℚ KanekoZagierRing ((p.2 + 1 : ℕ) : ℚ) by rw [map_natCast]; push_cast; rfl,
          ← map_mul, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (by omega)), map_one]
      linear_combination finiteMultipleZetaLevelTwo ![p.2 + 1] *
        finiteMultipleZetaLevelTwo (fun _ : Fin p.1 ↦ 1) * hinv
    · simp

private lemma all_ones_eq_vec_one : (fun _ : Fin 1 ↦ (1 : ℕ)) = ![1] := by ext i; fin_cases i; rfl
private lemma all_ones_eq_vec_two : (fun _ : Fin 2 ↦ (1 : ℕ)) = ![1, 1] := by
  ext i; fin_cases i <;> rfl
private lemma all_ones_eq_vec_three : (fun _ : Fin 3 ↦ (1 : ℕ)) = ![1, 1, 1] := by
  ext i; fin_cases i <;> rfl
private lemma all_ones_eq_vec_four : (fun _ : Fin 4 ↦ (1 : ℕ)) = ![1, 1, 1, 1] := by
  ext i; fin_cases i <;> rfl

private lemma cancel_nat_mul_kanekoZagier {n : ℕ} (hn : n ≠ 0) {x y : KanekoZagierRing}
    (h : (n : KanekoZagierRing) * x = y) :
    x = algebraMap ℚ KanekoZagierRing (1 / (n : ℚ)) * y := by
  rw [← h, ← mul_assoc, ← map_natCast (algebraMap ℚ KanekoZagierRing) n, ← map_mul,
    one_div_mul_cancel (Nat.cast_ne_zero.mpr hn), map_one, one_mul]

/-- Closed-form evaluation of $\zeta_{\mathcal{A}}^{(2)}(1, 1)$:
$$\zeta_{\mathcal{A}}^{(2)}(1, 1) = \frac{1}{2}\bigl(\zeta_{\mathcal{A}}^{(2)}(1)\bigr)^2.$$ -/
theorem finiteMultipleZetaLevelTwo_one_one :
    finiteMultipleZetaLevelTwo ![1, 1] =
      algebraMap ℚ KanekoZagierRing (1 / 2) * (finiteMultipleZetaLevelTwo ![1]) ^ 2 := by
  have h := mul_finiteMultipleZetaLevelTwo_all_ones (r := 2) (by omega)
  rw [all_ones_eq_vec_two, show (Finset.Icc 1 2).filter Odd = {1} by decide,
    Finset.sum_singleton] at h
  change (2 : ℕ) * finiteMultipleZetaLevelTwo ![1, 1] =
    finiteMultipleZetaLevelTwo ![1] * finiteMultipleZetaLevelTwo (fun _ : Fin 1 ↦ 1) at h
  rw [all_ones_eq_vec_one, ← sq] at h
  simpa using cancel_nat_mul_kanekoZagier (n := 2) (by omega) h

/-- Closed-form evaluation of $\zeta_{\mathcal{A}}^{(2)}(1, 1, 1)$:
$$\zeta_{\mathcal{A}}^{(2)}(1, 1, 1) =
  \frac{1}{6}\bigl(\zeta_{\mathcal{A}}^{(2)}(1)\bigr)^3 +
    \frac{1}{3}\,\zeta_{\mathcal{A}}^{(2)}(3).$$ -/
theorem finiteMultipleZetaLevelTwo_one_one_one :
    finiteMultipleZetaLevelTwo ![1, 1, 1] =
      algebraMap ℚ KanekoZagierRing (1 / 6) * (finiteMultipleZetaLevelTwo ![1]) ^ 3 +
        algebraMap ℚ KanekoZagierRing (1 / 3) * finiteMultipleZetaLevelTwo ![3] := by
  have h := mul_finiteMultipleZetaLevelTwo_all_ones (r := 3) (by omega)
  rw [all_ones_eq_vec_three, show (Finset.Icc 1 3).filter Odd = {1, 3} by decide,
    Finset.sum_pair (by decide)] at h
  change (3 : ℕ) * finiteMultipleZetaLevelTwo ![1, 1, 1] =
    finiteMultipleZetaLevelTwo ![1] * finiteMultipleZetaLevelTwo (fun _ : Fin 2 ↦ 1) +
      finiteMultipleZetaLevelTwo ![3] * finiteMultipleZetaLevelTwo (fun _ : Fin 0 ↦ 1) at h
  rw [all_ones_eq_vec_two, finiteMultipleZetaLevelTwo_one_one,
    finiteMultipleZetaLevelTwo_depth_zero, mul_one] at h
  have h3 := cancel_nat_mul_kanekoZagier (n := 3) (by omega) h
  have hrat : algebraMap ℚ KanekoZagierRing (1 / 3) * algebraMap ℚ KanekoZagierRing (1 / 2) =
      algebraMap ℚ KanekoZagierRing (1 / 6) := by rw [← map_mul]; congr 1; norm_num
  rw [h3]; push_cast
  linear_combination hrat * (finiteMultipleZetaLevelTwo ![1]) ^ 3

/-- Closed-form evaluation of $\zeta_{\mathcal{A}}^{(2)}(1, 1, 1, 1)$:
$$\zeta_{\mathcal{A}}^{(2)}(1, 1, 1, 1) =
  \frac{1}{24}\bigl(\zeta_{\mathcal{A}}^{(2)}(1)\bigr)^4 +
    \frac{1}{3}\,\zeta_{\mathcal{A}}^{(2)}(1)\,\zeta_{\mathcal{A}}^{(2)}(3).$$ -/
theorem finiteMultipleZetaLevelTwo_four_ones :
    finiteMultipleZetaLevelTwo ![1, 1, 1, 1] =
      algebraMap ℚ KanekoZagierRing (1 / 24) * (finiteMultipleZetaLevelTwo ![1]) ^ 4 +
        algebraMap ℚ KanekoZagierRing (1 / 3) *
          finiteMultipleZetaLevelTwo ![1] * finiteMultipleZetaLevelTwo ![3] := by
  have h := mul_finiteMultipleZetaLevelTwo_all_ones (r := 4) (by omega)
  rw [all_ones_eq_vec_four, show (Finset.Icc 1 4).filter Odd = {1, 3} by decide,
    Finset.sum_pair (by decide)] at h
  change (4 : ℕ) * finiteMultipleZetaLevelTwo ![1, 1, 1, 1] =
    finiteMultipleZetaLevelTwo ![1] * finiteMultipleZetaLevelTwo (fun _ : Fin 3 ↦ 1) +
      finiteMultipleZetaLevelTwo ![3] * finiteMultipleZetaLevelTwo (fun _ : Fin 1 ↦ 1) at h
  rw [all_ones_eq_vec_three, finiteMultipleZetaLevelTwo_one_one_one, all_ones_eq_vec_one] at h
  have h4 := cancel_nat_mul_kanekoZagier (n := 4) (by omega) h
  have hrat1 : algebraMap ℚ KanekoZagierRing (1 / 4) * algebraMap ℚ KanekoZagierRing (1 / 6) =
      algebraMap ℚ KanekoZagierRing (1 / 24) := by rw [← map_mul]; congr 1; norm_num
  have hrat2 : algebraMap ℚ KanekoZagierRing (1 / 4) *
      (algebraMap ℚ KanekoZagierRing (1 / 3) + 1) = algebraMap ℚ KanekoZagierRing (1 / 3) := by
    rw [← map_one (algebraMap ℚ KanekoZagierRing), ← map_add, ← map_mul]; congr 1; norm_num
  rw [h4]; push_cast
  linear_combination hrat1 * (finiteMultipleZetaLevelTwo ![1]) ^ 4 +
    hrat2 * finiteMultipleZetaLevelTwo ![1] * finiteMultipleZetaLevelTwo ![3]

end HeightZero

/-! ### 4. Height-One Sum Formula and Depth-Three Evaluations -/

section HeightOne

private lemma finiteMultipleZetaLevelTwo_congr_len {r₁ r₂ : ℕ} (h : r₁ = r₂)
    (u : Fin r₁ → ℕ) (w : Fin r₂ → ℕ) (huw : ∀ i : Fin r₁, u i = w (Fin.cast h i)) :
    finiteMultipleZetaLevelTwo u = finiteMultipleZetaLevelTwo w := by
  subst h; congr 1; ext i; exact huw i

private def heightOneTuple (k r a : ℕ) (j : Fin r) : ℕ :=
  if j.1 = a then k - r + 1 else 1

/-- Index-sum representation of the height-one level-two sum $S(k, r, 1)$ for $1 \le r$ and
$r + 1 \le k$:
$$S(k, r, 1) = \sum_{a=0}^{r-1}
  \zeta_{\mathcal{A}}^{(2)}(\{1\}^a, k - r + 1, \{1\}^{r - 1 - a}).$$ -/
theorem heightSum_one_eq_sum_list {k r : ℕ} (hr1 : 1 ≤ r) (hkr : r + 1 ≤ k) :
    heightSum k r 1 =
      ∑ a ∈ Finset.range r,
        finiteMultipleZetaLevelTwoList
          (List.replicate a 1 ++ (k - r + 1) :: List.replicate (r - 1 - a) 1) := by
  rcases r with _ | m
  · omega
  rw [heightSum_def]; symm
  refine Finset.sum_bij (fun a _ ↦ heightOneTuple k (m + 1) a) ?_ ?_ ?_ ?_
  · intro a ha; rw [Finset.mem_range] at ha; rw [mem_heightIndexSet_iff]
    refine ⟨fun j ↦ by dsimp [heightOneTuple]; split_ifs <;> omega, ?_, ?_⟩
    · have hmem : (⟨a, ha⟩ : Fin (m + 1)) ∈ Finset.univ := Finset.mem_univ _
      rw [← Finset.add_sum_erase _ _ hmem,
        Finset.sum_congr rfl (fun j hj ↦ show heightOneTuple k (m + 1) a j = 1 by
          have hne : j.1 ≠ a := fun heq ↦ (Finset.mem_erase.mp hj).1 (Fin.ext heq)
          simp [heightOneTuple, hne]),
        Finset.sum_const, Finset.card_erase_of_mem hmem, Finset.card_fin]
      simp only [heightOneTuple, ↓reduceIte, smul_eq_mul, mul_one]; omega
    · rw [indexHeight_eq_one_iff]
      refine ⟨⟨a, ha⟩, by simp [heightOneTuple]; omega, fun j hj ↦ ?_⟩
      dsimp [heightOneTuple] at hj; split_ifs at hj with hja
      · exact Fin.ext hja
      · omega
  · intro a₁ ha₁ a₂ ha₂ heq; rw [Finset.mem_range] at ha₁ ha₂
    have hval := congrFun heq ⟨a₁, ha₁⟩; simp only [heightOneTuple, ↓reduceIte] at hval
    split_ifs at hval with h12
    · exact h12
    · omega
  · intro v hv
    rcases mem_heightIndexSet_iff.mp hv with ⟨hge, hsum, hht⟩
    rcases indexHeight_eq_one_iff.mp hht with ⟨j₀, hj₀, huniq⟩
    have hv_other (j : Fin (m + 1)) (hjne : j ≠ j₀) : v j = 1 := by
      have hlt2 : ¬ 2 ≤ v j := fun h2 ↦ hjne (huniq j h2)
      have := hge j; omega
    have hv_j0 : v j₀ = k - (m + 1) + 1 := by
      have hmem : j₀ ∈ Finset.univ := Finset.mem_univ j₀
      rw [← Finset.add_sum_erase _ _ hmem,
        Finset.sum_congr rfl (fun j hj ↦ hv_other j (Finset.mem_erase.mp hj).1),
        Finset.sum_const, Finset.card_erase_of_mem hmem, Finset.card_fin, smul_eq_mul,
        mul_one] at hsum; omega
    refine ⟨j₀.1, Finset.mem_range.mpr j₀.2, ?_⟩
    ext j; dsimp [heightOneTuple]; split_ifs with hja
    · rw [Fin.ext hja, hv_j0]
    · exact (hv_other j (fun heq ↦ hja (congrArg Fin.val heq))).symm
  · intro a ha; rw [Finset.mem_range] at ha; rw [finiteMultipleZetaLevelTwoList_def]
    set L := List.replicate a 1 ++ (k - (m + 1) + 1) :: List.replicate (m + 1 - 1 - a) 1
    have hlen : L.length = m + 1 := by simp [L]; omega
    refine finiteMultipleZetaLevelTwo_congr_len hlen L.get (heightOneTuple k (m + 1) a) fun i ↦ ?_
    simp only [List.get_eq_getElem, Fin.val_cast, heightOneTuple]
    by_cases hlt : i.1 < a
    · rw [ite_eq_right (by omega), List.getElem_append_left (by simp; omega),
        List.getElem_replicate]
    · have hge_len : (List.replicate a 1).length ≤ i.1 := by simp; omega
      by_cases heq : i.1 = a
      · rw [ite_eq_left heq, List.getElem_append_right hge_len]; simp [heq]
      · rw [ite_eq_right heq, List.getElem_append_right hge_len]
        simp only [List.length_replicate, List.getElem_cons, List.getElem_replicate]
        split_ifs <;> omega

private lemma hasSubst_XY_zero {R : Type*} [CommRing R] :
    HasSubst (![X 0, X 1, 0] : Fin 3 → MvPowerSeries (Fin 2) R) :=
  hasSubst_of_constantCoeff_zero fun s ↦ by fin_cases s <;> simp

private lemma coeff_subst_XY_zero {R : Type*} [CommRing R]
    (F : MvPowerSeries (Fin 3) R) (e : Fin 2 →₀ ℕ) :
    coeff e (MvPowerSeries.subst ![X 0, X 1, 0] F) = coeff (liftDeg e 0) F := by
  rw [coeff_subst hasSubst_XY_zero, finsum_eq_single _ (liftDeg e 0)]
  · rw [Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), Fin.prod_univ_three,
      vec3_zero, vec3_one, vec3_two]
    simp only [liftDeg_zero, liftDeg_one, liftDeg_two, pow_zero, mul_one,
      coeff_X0_pow_mul_X1_pow, and_self, ↓reduceIte, smul_eq_mul]
  · intro d hd
    rw [Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), Fin.prod_univ_three,
      vec3_zero, vec3_one, vec3_two]
    by_cases hd2 : d 2 = 0
    · rw [hd2, pow_zero, mul_one, coeff_X0_pow_mul_X1_pow, ite_eq_right, smul_zero]
      rintro ⟨he0, he1⟩
      exact hd (fin3_ext (by simp [he0]) (by simp [he1]) (by simp [hd2]))
    · rw [zero_pow hd2, mul_zero, map_zero, smul_zero]

private def altGeomSum {R : Type*} [CommRing R] (m : ℕ) : MvPowerSeries (Fin 2) R :=
  ∑ j ∈ Finset.range m, (-1 : MvPowerSeries (Fin 2) R) ^ j * (X 0) ^ (m - 1 - j) * (X 1) ^ j

private lemma altGeomSum_succ_right {R : Type*} [CommRing R] (m : ℕ) :
    altGeomSum (R := R) (m + 1) = (X 0) * altGeomSum m + (-X 1) ^ m := by
  unfold altGeomSum; rw [Finset.sum_range_succ, Finset.mul_sum]
  simp only [Nat.add_sub_cancel, Nat.sub_self, pow_zero, mul_one]; congr 1
  · refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [Finset.mem_range] at hj; rw [show m - j = (m - 1 - j) + 1 by omega, pow_succ]; ring
  · rw [show (-X 1 : MvPowerSeries (Fin 2) R) = (-1) * X 1 by ring, mul_pow]

private lemma altGeomSum_succ_left {R : Type*} [CommRing R] (m : ℕ) :
    altGeomSum (R := R) (m + 1) = (X 0) ^ m - (X 1) * altGeomSum m := by
  unfold altGeomSum; rw [Finset.sum_range_succ', Finset.mul_sum]
  simp only [Nat.add_sub_cancel, Nat.sub_zero, pow_zero, one_mul, mul_one]
  have hsum : (∑ k ∈ Finset.range m,
      (-1 : MvPowerSeries (Fin 2) R) ^ (k + 1) * (X 0) ^ (m - (k + 1)) * (X 1) ^ (k + 1)) =
      -(∑ k ∈ Finset.range m,
        (X 1 : MvPowerSeries (Fin 2) R) * ((-1) ^ k * (X 0) ^ (m - 1 - k) * (X 1) ^ k)) := by
    rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [show m - (k + 1) = m - 1 - k by omega, pow_succ, pow_succ]; ring
  rw [hsum]; ring

private lemma pderiv_two_ozPolyTerm_one {R : Type*} [CommRing R] :
    pderiv 2 (ozPolyTerm (R := R) 1) = 0 := by
  rw [ozPolyTerm_def, pow_one, twoVarPowerSum_one, map_sub, map_sub,
    pderiv_X_of_ne (by decide), pderiv_X_of_ne (by decide), sub_zero, sub_zero]

private lemma subst_u_zero_pderiv_ozPolyTerm_succ_succ {R : Type*} [CommRing R] (m : ℕ) :
    MvPowerSeries.subst (![X 0, X 1, 0] : Fin 3 → MvPowerSeries (Fin 2) R)
        (pderiv 2 (ozPolyTerm (R := R) (m + 2))) =
      ((m + 2 : ℕ) : MvPowerSeries (Fin 2) R) * X 0 * X 1 * altGeomSum (m + 1) := by
  let φ := substAlgHom (R := R) (hasSubst_XY_zero (R := R))
  set P : ℕ → MvPowerSeries (Fin 3) R := twoVarPowerSum (X 0 - X 1) (-(X 0 * X 1 * (1 - X 2)))
  have hP_eval (q : ℕ) : φ (P q) = (X 0) ^ q + (-X 1) ^ q := by
    change φ.toRingHom (twoVarPowerSum (X 0 - X 1) (-(X 0 * X 1 * (1 - X 2))) q) = _
    rw [map_twoVarPowerSum φ.toRingHom]
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, φ, map_sub, map_neg, map_mul, map_one,
      substAlgHom_apply, subst_X hasSubst_XY_zero, vec3_zero, vec3_one, vec3_two, sub_zero,
      mul_one, twoVarPowerSum_add_neg_mul]
  have hpderiv_oz (q : ℕ) : pderiv 2 (ozPolyTerm (R := R) q) = -pderiv 2 (P q) := by
    rw [ozPolyTerm_def, map_sub, pderiv_pow, pderiv_X_of_ne (by decide), mul_zero, zero_sub]
  have hbase0 : φ (-pderiv 2 (P 0)) = 0 := by
    rw [show P 0 = C 2 by dsimp [P]; rw [twoVarPowerSum_zero, map_ofNat],
      pderiv_C, neg_zero, map_zero]
  have hbase1 : φ (-pderiv 2 (P 1)) = 0 := by
    rw [show P 1 = X 0 - X 1 from twoVarPowerSum_one _ _, map_sub,
      pderiv_X_of_ne (by decide), pderiv_X_of_ne (by decide), sub_zero, neg_zero, map_zero]
  have hstep (q : ℕ) : φ (-pderiv 2 (P (q + 2))) =
      (X 0 - X 1) * φ (-pderiv 2 (P (q + 1))) + X 0 * X 1 * φ (-pderiv 2 (P q)) +
        X 0 * X 1 * ((X 0) ^ q + (-X 1) ^ q) := by
    have hrec : P (q + 2) = (X 0 - X 1) * P (q + 1) + X 0 * X 1 * (1 - X 2) * P q := by
      dsimp only [P]; rw [twoVarPowerSum_add_two]; ring
    have hd1 : pderiv 2 (X 0 - X 1 : MvPowerSeries (Fin 3) R) = 0 := by
      rw [map_sub, pderiv_X_of_ne (by decide), pderiv_X_of_ne (by decide), sub_zero]
    have hd2 : pderiv 2 (X 0 * X 1 * (1 - X 2) : MvPowerSeries (Fin 3) R) = -(X 0 * X 1) := by
      have hdxy : pderiv 2 (X 0 * X 1 : MvPowerSeries (Fin 3) R) = 0 := by
        rw [Derivation.leibniz, pderiv_X_of_ne (by decide), pderiv_X_of_ne (by decide)]; simp
      rw [show (X 0 * X 1 * (1 - X 2) : MvPowerSeries (Fin 3) R) =
          (X 0 * X 1) - (X 0 * X 1) * X 2 by ring, map_sub, hdxy, Derivation.leibniz, hdxy,
          pderiv_X_self]; simp [smul_eq_mul]
    have hpderiv_step : -pderiv 2 (P (q + 2)) = (X 0 - X 1) * (-pderiv 2 (P (q + 1))) +
        X 0 * X 1 * (1 - X 2) * (-pderiv 2 (P q)) + X 0 * X 1 * P q := by
      rw [hrec, map_add, Derivation.leibniz, Derivation.leibniz, hd1, hd2]
      simp only [smul_eq_mul]; ring
    rw [hpderiv_step]; simp only [map_add, map_mul, map_sub, map_one, hP_eval q, φ,
      substAlgHom_apply, subst_X hasSubst_XY_zero, vec3_zero, vec3_one, vec3_two, sub_zero, mul_one]
  suffices hpair : ∀ q : ℕ,
      φ (-pderiv 2 (P (q + 1))) =
        ((q + 1 : ℕ) : MvPowerSeries (Fin 2) R) * X 0 * X 1 * altGeomSum q ∧
      φ (-pderiv 2 (P (q + 2))) =
        ((q + 2 : ℕ) : MvPowerSeries (Fin 2) R) * X 0 * X 1 * altGeomSum (q + 1) by
    rw [hpderiv_oz, ← substAlgHom_apply (R := R) hasSubst_XY_zero]; exact (hpair m).2
  intro q; induction q with
  | zero =>
    refine ⟨by simp [hbase1, altGeomSum], ?_⟩
    rw [hstep 0, hbase1, hbase0, show altGeomSum (R := R) 1 = 1 by simp [altGeomSum]]
    push_cast; ring
  | succ k ih =>
    refine ⟨ih.2, ?_⟩; rw [hstep (k + 1), ih.2, ih.1]
    have hA1 := altGeomSum_succ_right (R := R) k
    have hA2 := altGeomSum_succ_right (R := R) (k + 1)
    have hB2 := altGeomSum_succ_left (R := R) (k + 1)
    have hhom : altGeomSum (R := R) (k + 2) =
        (X 0 - X 1) * altGeomSum (k + 1) + X 0 * X 1 * altGeomSum k := by
      rw [hA2, show (-X 1 : MvPowerSeries (Fin 2) R) ^ (k + 1) =
          (-X 1) * (altGeomSum (k + 1) - X 0 * altGeomSum k) by rw [pow_succ', hA1]; ring]; ring
    have hsum2 : (X 0 - X 1) * altGeomSum (R := R) (k + 1) +
        (X 0) ^ (k + 1) + (-X 1) ^ (k + 1) = 2 * altGeomSum (k + 2) := by
      linear_combination -hA2 - hB2
    push_cast
    linear_combination
      ((k : MvPowerSeries (Fin 2) R) + 1) * X 0 * X 1 * hhom.symm + X 0 * X 1 * hsum2

/-- Evaluation at $u = 0$ of the formal $u$-derivative of `ozPolyTerm n` for $n \ge 2$:
$$\left.\frac{\partial}{\partial u}(x^n - \alpha^n - \beta^n)\right|_{u=0} =
  n x y \sum_{j=0}^{n-2} (-1)^j x^{n-2-j} y^j$$
in $R[[x, y]]$. -/
theorem subst_u_zero_pderiv_ozPolyTerm {R : Type*} [CommRing R] {n : ℕ} (hn : 2 ≤ n) :
    MvPowerSeries.subst (![MvPowerSeries.X 0, MvPowerSeries.X 1, 0] :
          Fin 3 → MvPowerSeries (Fin 2) R)
        (MvPowerSeries.pderiv 2 (ozPolyTerm (R := R) n)) =
      (n : MvPowerSeries (Fin 2) R) * MvPowerSeries.X 0 * MvPowerSeries.X 1 *
        ∑ j ∈ Finset.range (n - 1),
          (-1 : MvPowerSeries (Fin 2) R) ^ j *
            (MvPowerSeries.X 0) ^ (n - 2 - j) * (MvPowerSeries.X 1) ^ j := by
  rcases n with _ | _ | m
  · omega
  · omega
  · exact subst_u_zero_pderiv_ozPolyTerm_succ_succ m

private lemma subst_XY_zero_ozSeries :
    MvPowerSeries.subst (![X 0, X 1, 0] : Fin 3 → MvPowerSeries (Fin 2) KanekoZagierRing)
        ozSeries = heightZeroSeries.subst (X 1) := by
  have hX10 : constantCoeff (X 1 : MvPowerSeries (Fin 2) KanekoZagierRing) = 0 := by simp
  ext e; rw [coeff_subst_XY_zero, coeff_ozSeries,
    PowerSeries.coeff_subst_eq_sum_range_degree hX10, degree_fin2]
  simp only [liftDeg_zero, liftDeg_one, liftDeg_two]
  by_cases he0 : e 0 = 0
  · rw [he0, zero_add, heightSum_zero_self]; symm; rw [Finset.sum_eq_single (e 1)]
    · rw [coeff_heightZeroSeries,
        show coeff e ((X 1 : MvPowerSeries (Fin 2) KanekoZagierRing) ^ (e 1)) = 1 by
          simpa [he0] using coeff_X0_pow_mul_X1_pow (R := KanekoZagierRing) 0 (e 1) e,
        smul_eq_mul, mul_one]
    · intro m _ hmne
      rw [show coeff e ((X 1 : MvPowerSeries (Fin 2) KanekoZagierRing) ^ m) = 0 by
          simpa [he0, hmne.symm] using coeff_X0_pow_mul_X1_pow (R := KanekoZagierRing) 0 m e,
        smul_zero]
    · simp
  · rw [heightSum_zero_of_ne (by omega)]; symm; refine Finset.sum_eq_zero fun m _ ↦ ?_
    rw [show coeff e ((X 1 : MvPowerSeries (Fin 2) KanekoZagierRing) ^ m) = 0 by
        simpa [he0] using coeff_X0_pow_mul_X1_pow (R := KanekoZagierRing) 0 m e, smul_zero]

private lemma coeff_subst_XY_zero_pderiv_ozLogExponent (e : Fin 2 →₀ ℕ) :
    coeff e (MvPowerSeries.subst
        (![X 0, X 1, 0] : Fin 3 → MvPowerSeries (Fin 2) KanekoZagierRing)
        (pderiv 2 ozLogExponent)) =
      if 1 ≤ e 0 ∧ 1 ≤ e 1 then
        (-1 : KanekoZagierRing) ^ (e 1 - 1) * finiteMultipleZetaLevelTwo ![e 0 + e 1] else 0 := by
  have hpderiv_coeff (F : MvPowerSeries (Fin 3) KanekoZagierRing) :
      coeff e (MvPowerSeries.subst ![X 0, X 1, 0] (pderiv 2 F)) = coeff (liftDeg e 1) F := by
    rw [coeff_subst_XY_zero, coeff_pderiv,
      show liftDeg e 0 + Finsupp.single 2 1 = liftDeg e 1 from
        fin3_ext (by simp) (by simp) (by simp), liftDeg_two]; simp
  rw [hpderiv_coeff, coeff_ozLogExponent]; simp only [liftDeg_zero, liftDeg_one]
  set n : ℕ := e 0 + e 1
  by_cases hn0 : n = 0
  · rw [ite_eq_left hn0, ite_eq_right (by omega)]
  · rw [ite_eq_right hn0, ← hpderiv_coeff (ozPolyTerm n)]
    by_cases hn1 : n = 1
    · rw [hn1, pderiv_two_ozPolyTerm_one,
        ← substAlgHom_apply (R := KanekoZagierRing) hasSubst_XY_zero, map_zero, map_zero, mul_zero,
        ite_eq_right (by omega)]
    · rw [subst_u_zero_pderiv_ozPolyTerm (by omega : 2 ≤ n)]
      have hcast : (n : MvPowerSeries (Fin 2) KanekoZagierRing) * X 0 * X 1 *
            (∑ j ∈ Finset.range (n - 1), (-1 : MvPowerSeries (Fin 2) KanekoZagierRing) ^ j *
              (X 0) ^ (n - 2 - j) * (X 1) ^ j) =
          C (n : KanekoZagierRing) * ∑ j ∈ Finset.range (n - 1),
            C ((-1 : KanekoZagierRing) ^ j) *
              ((X 0 : MvPowerSeries (Fin 2) KanekoZagierRing) ^ (n - 1 - j) * (X 1) ^ (j + 1)) := by
        rw [map_natCast, Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        rw [Finset.mem_range] at hj
        rw [map_pow, map_neg, map_one, show n - 1 - j = (n - 2 - j) + 1 by omega,
          pow_succ, pow_succ]; ring
      rw [hcast, MvPowerSeries.coeff_C_mul, map_sum]
      have hinv : algebraMap ℚ KanekoZagierRing (n : ℚ)⁻¹ * (n : KanekoZagierRing) = 1 := by
        rw [← map_natCast (algebraMap ℚ KanekoZagierRing) n, ← map_mul,
          inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hn0), map_one]
      have hcancel (s : KanekoZagierRing) :
          algebraMap ℚ KanekoZagierRing (n : ℚ)⁻¹ * finiteMultipleZetaLevelTwo ![n] *
            ((n : KanekoZagierRing) * s) = finiteMultipleZetaLevelTwo ![n] * s := by
        linear_combination finiteMultipleZetaLevelTwo ![n] * s * hinv
      rw [hcancel]; split_ifs with hpos
      · rcases hpos with ⟨he0, he1⟩; rw [Finset.sum_eq_single (e 1 - 1)]
        · rw [MvPowerSeries.coeff_C_mul, coeff_X0_pow_mul_X1_pow,
            ite_eq_left ⟨by omega, by omega⟩, mul_one, mul_comm]
        · intro j _ hjne; rw [MvPowerSeries.coeff_C_mul, coeff_X0_pow_mul_X1_pow,
            ite_eq_right (fun h ↦ hjne (by omega)), mul_zero]
        · exact fun hnot ↦ absurd (Finset.mem_range.mpr (by omega)) hnot
      · convert mul_zero (finiteMultipleZetaLevelTwo ![n])
        refine Finset.sum_eq_zero fun j hj ↦ ?_
        rw [Finset.mem_range] at hj
        rw [MvPowerSeries.coeff_C_mul, coeff_X0_pow_mul_X1_pow, ite_eq_right, mul_zero]
        rintro ⟨he0, he1⟩; exact hpos ⟨by omega, by omega⟩

/-- Generating series factorization for height-one level-two sums $S(k, r, 1)$ obtained by
differentiating the Ohno--Zagier relation with respect to $u$ at $u = 0$:
$$\sum_{r \ge 1} \sum_{k \ge r + 1} S(k, r, 1)\, x^{k-r} y^r =
  \left(\sum_{d \ge 0} \zeta_{\mathcal{A}}^{(2)}(\{1\}^d)\, y^d\right)
  \left(\sum_{n \ge 2} \zeta_{\mathcal{A}}^{(2)}(n)
    \sum_{j=0}^{n-2} (-1)^j x^{n-1-j} y^{j+1}\right)$$
in $\mathcal{A}[[x, y]]$. -/
theorem subst_u_zero_pderiv_ozSeries :
    MvPowerSeries.subst (![MvPowerSeries.X 0, MvPowerSeries.X 1, 0] :
          Fin 3 → MvPowerSeries (Fin 2) KanekoZagierRing)
        (MvPowerSeries.pderiv 2 ozSeries) =
      heightZeroSeries.subst (MvPowerSeries.X 1) *
        MvPowerSeries.subst (![MvPowerSeries.X 0, MvPowerSeries.X 1, 0] :
            Fin 3 → MvPowerSeries (Fin 2) KanekoZagierRing)
          (MvPowerSeries.pderiv 2 ozLogExponent) := by
  have hpderiv : pderiv 2 ozSeries = ozSeries * pderiv 2 ozLogExponent := by
    conv_lhs => rw [ozSeries_eq_formalExp]
    rw [pderiv_formalExp constantCoeff_ozLogExponent 2, ← ozSeries_eq_formalExp]
  rw [hpderiv, subst_mul hasSubst_XY_zero, subst_XY_zero_ozSeries]

/-- Closed-form sum formula for level-two finite multiple zeta values of height one ($1 \le r$ and
$r + 1 \le k$):
$$S(k, r, 1) = \sum_{j=0}^{r-1} (-1)^j\,
  \zeta_{\mathcal{A}}^{(2)}(k - r + j + 1)\,\zeta_{\mathcal{A}}^{(2)}(\{1\}^{r - 1 - j}).$$ -/
theorem heightSum_one_eq {k r : ℕ} (hr1 : 1 ≤ r) (hkr : r + 1 ≤ k) :
    heightSum k r 1 =
      ∑ j ∈ Finset.range r,
        (-1 : KanekoZagierRing) ^ j *
          finiteMultipleZetaLevelTwo ![k - r + j + 1] *
          finiteMultipleZetaLevelTwo (fun _ : Fin (r - 1 - j) ↦ 1) := by
  rcases r with _ | m
  · omega
  change heightSum k (m + 1) 1 = ∑ j ∈ Finset.range (m + 1),
    (-1 : KanekoZagierRing) ^ j * finiteMultipleZetaLevelTwo ![k - (m + 1) + j + 1] *
      finiteMultipleZetaLevelTwo (fun _ : Fin (m - j) ↦ 1)
  set e : Fin 2 →₀ ℕ := pairDeg (k - (m + 1)) (m + 1)
  have hgen := congrArg (coeff e) subst_u_zero_pderiv_ozSeries
  have hlhs : coeff e (MvPowerSeries.subst ![X 0, X 1, 0] (pderiv 2 ozSeries)) =
      heightSum k (m + 1) 1 := by
    rw [coeff_subst_XY_zero, coeff_pderiv,
      show liftDeg e 0 + Finsupp.single 2 1 = liftDeg e 1 from
        fin3_ext (by simp) (by simp) (by simp), coeff_ozSeries]
    simp only [e, liftDeg_zero, liftDeg_one, liftDeg_two, pairDeg_zero, pairDeg_one,
      Nat.cast_zero, zero_add, mul_one]
    congr 2; omega
  rw [hlhs, ← subst_XY_zero_ozSeries, MvPowerSeries.coeff_mul] at hgen; rw [hgen]
  set S_valid : Finset ((Fin 2 →₀ ℕ) × (Fin 2 →₀ ℕ)) :=
    (Finset.range (m + 1)).image fun j ↦ (pairDeg 0 (m - j), pairDeg (k - (m + 1)) (j + 1))
  have hsub : S_valid ⊆ Finset.antidiagonal e := fun p hp ↦ by
    simp only [S_valid, Finset.mem_image, Finset.mem_range] at hp
    rcases hp with ⟨j, hj, rfl⟩
    rw [Finset.mem_antidiagonal]; exact fin2_ext (by simp [e]) (by simp [e]; omega)
  rw [← Finset.sum_subset hsub]
  · rw [Finset.sum_image]
    · refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [Finset.mem_range] at hj
      rw [coeff_subst_XY_zero, coeff_ozSeries, coeff_subst_XY_zero_pderiv_ozLogExponent]
      simp only [liftDeg_zero, liftDeg_one, liftDeg_two, pairDeg_zero, pairDeg_one, zero_add,
        Nat.add_sub_cancel, heightSum_zero_self]
      rw [ite_eq_left ⟨by omega, by omega⟩,
        show k - (m + 1) + (j + 1) = k - (m + 1) + j + 1 by omega]; ring
    · intro j₁ _ j₂ _ heq
      have := congrArg (fun p : (Fin 2 →₀ ℕ) × (Fin 2 →₀ ℕ) ↦ p.2 1) heq; simp at this; omega
  · intro p hp hnot; rw [Finset.mem_antidiagonal] at hp
    have hp0 : p.1 0 + p.2 0 = k - (m + 1) := by
      simpa [e] using congrArg (fun q : Fin 2 →₀ ℕ ↦ q 0) hp
    have hp1 : p.1 1 + p.2 1 = m + 1 := by
      simpa [e] using congrArg (fun q : Fin 2 →₀ ℕ ↦ q 1) hp
    rw [coeff_subst_XY_zero, coeff_ozSeries, coeff_subst_XY_zero_pderiv_ozLogExponent]
    simp only [liftDeg_zero, liftDeg_one, liftDeg_two]
    by_cases hp10 : p.1 0 = 0
    · by_cases hp21 : 1 ≤ p.2 1
      · exfalso; apply hnot
        simp only [S_valid, Finset.mem_image, Finset.mem_range]
        exact ⟨p.2 1 - 1, by omega, Prod.ext (fin2_ext (by simp [hp10]) (by simp; omega))
          (fin2_ext (by simp; omega) (by simp; omega))⟩
      · rw [ite_eq_right (fun h ↦ hp21 h.2), mul_zero]
    · rw [heightSum_zero_of_ne (by omega), zero_mul]

private lemma finiteMultipleZetaLevelTwoList_triple (a b c : ℕ) :
    finiteMultipleZetaLevelTwoList [a, b, c] = finiteMultipleZetaLevelTwo ![a, b, c] := by
  rw [finiteMultipleZetaLevelTwoList_def]; congr 1; ext i; fin_cases i <;> rfl

/-- Explicit depth-three height-one evaluation for weight $k \ge 4$:
$$\zeta_{\mathcal{A}}^{(2)}(k - 2, 1, 1) + \zeta_{\mathcal{A}}^{(2)}(1, k - 2, 1) +
  \zeta_{\mathcal{A}}^{(2)}(1, 1, k - 2) =
  \frac{1}{2}\,\zeta_{\mathcal{A}}^{(2)}(k - 2)\bigl(\zeta_{\mathcal{A}}^{(2)}(1)\bigr)^2 -
    \zeta_{\mathcal{A}}^{(2)}(k - 1)\,\zeta_{\mathcal{A}}^{(2)}(1) +
    \zeta_{\mathcal{A}}^{(2)}(k).$$ -/
theorem heightSum_depth_three_one {k : ℕ} (hk : 4 ≤ k) :
    finiteMultipleZetaLevelTwo ![k - 2, 1, 1] +
        finiteMultipleZetaLevelTwo ![1, k - 2, 1] +
        finiteMultipleZetaLevelTwo ![1, 1, k - 2] =
      algebraMap ℚ KanekoZagierRing (1 / 2) *
          finiteMultipleZetaLevelTwo ![k - 2] * (finiteMultipleZetaLevelTwo ![1]) ^ 2 -
        finiteMultipleZetaLevelTwo ![k - 1] * finiteMultipleZetaLevelTwo ![1] +
        finiteMultipleZetaLevelTwo ![k] := by
  have hlhs := heightSum_one_eq_sum_list (k := k) (r := 3) (by omega) (by omega)
  have hrhs := heightSum_one_eq (k := k) (r := 3) (by omega) (by omega)
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one] at hlhs hrhs
  simp only [show k - 3 + 1 = k - 2 by omega, show 3 - 1 - 0 = 2 by rfl,
    show 3 - 1 - 1 = 1 by rfl, show 3 - 1 - 2 = 0 by rfl, List.replicate, List.nil_append,
    List.cons_append, finiteMultipleZetaLevelTwoList_triple] at hlhs
  rw [show k - 3 + 2 + 1 = k by omega, show k - 3 + 1 + 1 = k - 1 by omega,
    show k - 3 + 0 + 1 = k - 2 by omega, show 3 - 1 - 0 = 2 by rfl,
    show 3 - 1 - 1 = 1 by rfl, show 3 - 1 - 2 = 0 by rfl, all_ones_eq_vec_two,
    finiteMultipleZetaLevelTwo_one_one, all_ones_eq_vec_one,
    finiteMultipleZetaLevelTwo_depth_zero, hlhs] at hrhs
  linear_combination hrhs

/-- Weight-$4$, depth-$3$, height-$1$ evaluation:
$$\zeta_{\mathcal{A}}^{(2)}(2, 1, 1) + \zeta_{\mathcal{A}}^{(2)}(1, 2, 1) +
  \zeta_{\mathcal{A}}^{(2)}(1, 1, 2) =
  -\zeta_{\mathcal{A}}^{(2)}(3)\,\zeta_{\mathcal{A}}^{(2)}(1).$$ -/
theorem heightSum_four_three_one :
    finiteMultipleZetaLevelTwo ![2, 1, 1] +
        finiteMultipleZetaLevelTwo ![1, 2, 1] +
        finiteMultipleZetaLevelTwo ![1, 1, 2] =
      -finiteMultipleZetaLevelTwo ![3] * finiteMultipleZetaLevelTwo ![1] := by
  have h := heightSum_depth_three_one (k := 4) (by omega)
  norm_num at h
  rw [finiteMultipleZetaLevelTwo_of_even_pos (k := 2) (by omega) (by decide),
    finiteMultipleZetaLevelTwo_of_even_pos (k := 4) (by omega) (by decide)] at h
  linear_combination h

/-- Weight-$5$, depth-$3$, height-$1$ evaluation:
$$\zeta_{\mathcal{A}}^{(2)}(3, 1, 1) + \zeta_{\mathcal{A}}^{(2)}(1, 3, 1) +
  \zeta_{\mathcal{A}}^{(2)}(1, 1, 3) =
  \frac{1}{2}\,\zeta_{\mathcal{A}}^{(2)}(3)\bigl(\zeta_{\mathcal{A}}^{(2)}(1)\bigr)^2 +
    \zeta_{\mathcal{A}}^{(2)}(5).$$ -/
theorem heightSum_five_three_one :
    finiteMultipleZetaLevelTwo ![3, 1, 1] +
        finiteMultipleZetaLevelTwo ![1, 3, 1] +
        finiteMultipleZetaLevelTwo ![1, 1, 3] =
      algebraMap ℚ KanekoZagierRing (1 / 2) *
          finiteMultipleZetaLevelTwo ![3] * (finiteMultipleZetaLevelTwo ![1]) ^ 2 +
        finiteMultipleZetaLevelTwo ![5] := by
  have h := heightSum_depth_three_one (k := 5) (by omega)
  norm_num at h
  rw [finiteMultipleZetaLevelTwo_of_even_pos (k := 4) (by omega) (by decide)] at h
  linear_combination h

end HeightOne

end

end Papers.arxiv_2609_23562
