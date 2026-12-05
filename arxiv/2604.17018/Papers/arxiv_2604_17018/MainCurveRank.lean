module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alen Andrašek, "On Regular Higher Power
   Rational Diophantine Triples", arXiv:2604.17018, https://arxiv.org/abs/2604.17018. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Module.Torsion.Basic
public import Mathlib.GroupTheory.Torsion
public import Mathlib.LinearAlgebra.Dimension.Finite
public import Papers.arxiv_2604_17018.MainCurveClasses

import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.Field
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Proposition 2: Mordell--Weil Rank $0$ and Full Torsion Structure of $E_r(\mathbb{Q}(r))$

This module completes the proof of **Proposition 2** (lines 248--258 of Alen Andrašek, *On Regular
Higher Power Rational Diophantine Triples*, `arXiv:2604.17018v2`) under standard Lean axioms,
building on the denominator and square-class classification from `MainCurve.lean` and
`MainCurveClasses.lean`:

* $3$-point Lagrange interpolation on `WeierstrassCurve.Affine.μ` establishing
  $E_r(\mathbb{Q}(r)) = G_8 + 2 E_r(\mathbb{Q}(r))$ (`mainCurve_exists_coset_two_nsmul`).
* Polynomial height descent on $4 E_r(\mathbb{Q}(r))$ establishing $4 \cdot P = 0$ for every
  $P \in E_r(\mathbb{Q}(r))$ (`mainCurve_four_nsmul_eq_zero`).
* **Proposition 2**: `mainCurve_points_eq_finset`, `mainCurvePointsEquiv`,
  `mainCurve_torsion_eq_top`, `mainCurveTorsionEquiv`, `mainCurve_rank_eq_zero`,
  `mainCurve_finrank_eq_zero`, and `mainCurve_freeRank_eq_zero`.
-/

public section

namespace Papers.arxiv_2604_17018

open Polynomial

/-! ### Step 2b: $3$-point Lagrange interpolation on `mainCurve.toAffine.M` -/

private noncomputable def lagrange3 (z₁ z₂ z₃ : RatFunc ℚ) : (RatFunc ℚ)[X] :=
  C (z₁ / ((mainRoot1 - mainRoot2) * (mainRoot1 - mainRoot3))) *
      (X - C mainRoot2) * (X - C mainRoot3) +
    C (z₂ / ((mainRoot2 - mainRoot1) * (mainRoot2 - mainRoot3))) *
      (X - C mainRoot1) * (X - C mainRoot3) +
    C (z₃ / ((mainRoot3 - mainRoot1) * (mainRoot3 - mainRoot2))) *
      (X - C mainRoot1) * (X - C mainRoot2)

private lemma lagrange3_eval (z₁ z₂ z₃ : RatFunc ℚ) :
    (lagrange3 z₁ z₂ z₃).eval mainRoot1 = z₁ ∧
    (lagrange3 z₁ z₂ z₃).eval mainRoot2 = z₂ ∧
    (lagrange3 z₁ z₂ z₃).eval mainRoot3 = z₃ := by
  obtain ⟨h12, h13, h23⟩ := mainRoot_pairwise_ne
  have d1 : (mainRoot1 - mainRoot2) * (mainRoot1 - mainRoot3) ≠ 0 :=
    mul_ne_zero (sub_ne_zero.mpr h12) (sub_ne_zero.mpr h13)
  have d2 : (mainRoot2 - mainRoot1) * (mainRoot2 - mainRoot3) ≠ 0 :=
    mul_ne_zero (sub_ne_zero.mpr h12.symm) (sub_ne_zero.mpr h23)
  have d3 : (mainRoot3 - mainRoot1) * (mainRoot3 - mainRoot2) ≠ 0 :=
    mul_ne_zero (sub_ne_zero.mpr h13.symm) (sub_ne_zero.mpr h23.symm)
  refine ⟨?_, ?_, ?_⟩
  · simp only [lagrange3, eval_add, eval_mul, eval_sub, eval_X, eval_C, sub_self, mul_zero,
      zero_mul, add_zero]
    rw [mul_assoc, div_mul_cancel₀ _ d1]
  · simp only [lagrange3, eval_add, eval_mul, eval_sub, eval_X, eval_C, sub_self, mul_zero,
      zero_mul, zero_add, add_zero]
    rw [mul_assoc, div_mul_cancel₀ _ d2]
  · simp only [lagrange3, eval_add, eval_mul, eval_sub, eval_X, eval_C, sub_self, mul_zero,
      zero_add]
    rw [mul_assoc, div_mul_cancel₀ _ d3]

private lemma isCoprime_X_sub_C_of_ne {K : Type*} [Field K] {a b : K} (hab : a ≠ b) :
    IsCoprime (X - C a) (X - C b) := by
  refine ⟨-C (a - b)⁻¹, C (a - b)⁻¹, ?_⟩
  have h : -C (a - b)⁻¹ * (X - C a) + C (a - b)⁻¹ * (X - C b) =
      C (a - b)⁻¹ * C (a - b) := by rw [C_sub]; ring
  rw [h, ← C_mul, inv_mul_cancel₀ (sub_ne_zero.mpr hab), map_one]

private lemma dvd_f_of_eval_three_roots {P : (RatFunc ℚ)[X]}
    (h1 : P.eval mainRoot1 = 0) (h2 : P.eval mainRoot2 = 0) (h3 : P.eval mainRoot3 = 0) :
    mainCurve.toAffine.f ∣ P := by
  obtain ⟨h12, h13, h23⟩ := mainRoot_pairwise_ne
  have hd1 : X - C mainRoot1 ∣ P := dvd_iff_isRoot.mpr h1
  have hd2 : X - C mainRoot2 ∣ P := dvd_iff_isRoot.mpr h2
  have hd3 : X - C mainRoot3 ∣ P := dvd_iff_isRoot.mpr h3
  have hd12 : (X - C mainRoot1) * (X - C mainRoot2) ∣ P :=
    (isCoprime_X_sub_C_of_ne h12).mul_dvd hd1 hd2
  have hcop12_3 : IsCoprime ((X - C mainRoot1) * (X - C mainRoot2)) (X - C mainRoot3) :=
    (isCoprime_X_sub_C_of_ne h13).mul_left (isCoprime_X_sub_C_of_ne h23)
  rw [mainCurve_f_eq_prod]
  exact hcop12_3.mul_dvd hd12 hd3

private lemma mainCurve_mk_unit_eq {p q : (RatFunc ℚ)[X]}
    (hp : IsUnit (AdjoinRoot.mk mainCurve.toAffine.f p))
    (hq : IsUnit (AdjoinRoot.mk mainCurve.toAffine.f q))
    {z₁ z₂ z₃ : RatFunc ℚ}
    (hz1 : z₁ ^ 2 = p.eval mainRoot1 * q.eval mainRoot1)
    (hz2 : z₂ ^ 2 = p.eval mainRoot2 * q.eval mainRoot2)
    (hz3 : z₃ ^ 2 = p.eval mainRoot3 * q.eval mainRoot3) :
    (hp.unit : mainCurve.toAffine.M) = (hq.unit : mainCurve.toAffine.M) := by
  obtain ⟨L, hL⟩ : ∃ L, L = lagrange3 z₁ z₂ z₃ := ⟨_, rfl⟩
  obtain ⟨hl1, hl2, hl3⟩ := lagrange3_eval z₁ z₂ z₃
  rw [← hL] at hl1 hl2 hl3
  have hdvd : mainCurve.toAffine.f ∣ L ^ 2 - p * q * 1 := by
    refine dvd_f_of_eval_three_roots ?_ ?_ ?_
    · simp [hl1, hz1]
    · simp [hl2, hz2]
    · simp [hl3, hz3]
  have hmk : (AdjoinRoot.mk mainCurve.toAffine.f L) ^ 2 =
      AdjoinRoot.mk mainCurve.toAffine.f p * AdjoinRoot.mk mainCurve.toAffine.f q * 1 := by
    rw [← map_pow, ← map_mul, ← map_one (AdjoinRoot.mk mainCurve.toAffine.f), ← map_mul]
    exact AdjoinRoot.mk_eq_mk.mpr hdvd
  have hone1 : IsUnit (1 : mainCurve.toAffine.A) := isUnit_one
  have hmul1 : (hp.unit : mainCurve.toAffine.M) * (hq.unit : mainCurve.toAffine.M) *
      (hone1.unit : mainCurve.toAffine.M) = 1 :=
    (WeierstrassCurve.Affine.M.mk_mul_mk_mul_mk_eq_one_iff hp hq hone1).mpr
      ⟨AdjoinRoot.mk mainCurve.toAffine.f L, hmk⟩
  have hone : (hone1.unit : mainCurve.toAffine.M) = 1 := by
    have hu : hone1.unit = 1 := by ext; simp
    rw [hu, QuotientGroup.mk_one]
  rw [hone, mul_one] at hmul1
  calc (hp.unit : mainCurve.toAffine.M)
      = (hp.unit : mainCurve.toAffine.M) *
          ((hq.unit : mainCurve.toAffine.M) * (hq.unit : mainCurve.toAffine.M)) := by
          rw [WeierstrassCurve.Affine.M.mul_self, mul_one]
    _ = ((hp.unit : mainCurve.toAffine.M) * (hq.unit : mainCurve.toAffine.M)) *
          (hq.unit : mainCurve.toAffine.M) := by rw [mul_assoc]
    _ = (hq.unit : mainCurve.toAffine.M) := by rw [hmul1, one_mul]

private lemma eq_add_two_nsmul_of_mu_eq [DecidableEq (RatFunc ℚ)]
    {P T : mainCurve.toAffine.Point}
    (hμ : mainCurve.toAffine.μ₀ P = mainCurve.toAffine.μ₀ T) :
    ∃ Q : mainCurve.toAffine.Point, P = T + (2 : ℕ) • Q := by
  have hker : Multiplicative.ofAdd (P - T) ∈ mainCurve.toAffine.μ.ker := by
    rw [MonoidHom.mem_ker, sub_eq_add_neg, ofAdd_add, map_mul, ofAdd_neg, map_inv,
      WeierstrassCurve.Affine.M.inv_eq_self, WeierstrassCurve.Affine.μ_apply,
      WeierstrassCurve.Affine.μ_apply, hμ, WeierstrassCurve.Affine.M.mul_self]
  rw [WeierstrassCurve.Affine.ker_μ_eq, Multiplicative.mem_toSubgroup, toAdd_ofAdd,
    AddMonoidHom.mem_range] at hker
  obtain ⟨Q, hQ⟩ := hker
  simp only [nsmulAddMonoidHom_apply] at hQ
  exact ⟨Q, eq_add_of_sub_eq' hQ.symm⟩

private lemma eval_f_roots :
    mainCurve.toAffine.f.eval mainRoot1 = 0 ∧
    mainCurve.toAffine.f.eval mainRoot2 = 0 ∧
    mainCurve.toAffine.f.eval mainRoot3 = 0 := by
  rw [mainCurve_f_eq_prod]
  refine ⟨by simp, by simp, by simp⟩

/-- Every point $P \in E_r(\mathbb{Q}(r))$ lies in $G_8 + 2 E_r(\mathbb{Q}(r))$. -/
theorem mainCurve_exists_coset_two_nsmul [DecidableEq (RatFunc ℚ)]
    (P : mainCurve.toAffine.Point) :
    ∃ T ∈ mainTorsionFinset, ∃ Q : mainCurve.toAffine.Point, P = T + (2 : ℕ) • Q := by
  rcases P with _ | ⟨x, y, h⟩
  · exact ⟨0, by simp, 0,
      by rw [← WeierstrassCurve.Affine.Point.zero_def]; simp⟩
  · by_cases hfx : mainCurve.toAffine.f.eval x = 0
    · have hy0 : y = 0 := mainCurve.toAffine.y_eq_zero_of_eval_f_eq_zero h.1 hfx
      subst hy0
      have hprod : (x - mainRoot1) * (x - mainRoot2) * (x - mainRoot3) = 0 := by
        simpa [mainCurve_f_eq_prod] using hfx
      rcases mul_eq_zero.mp hprod with h12 | h3
      · rcases mul_eq_zero.mp h12 with h1 | h2
        · have hx1 : x = mainRoot1 := sub_eq_zero.mp h1
          subst hx1
          exact ⟨mainPointNegTwoR2, by simp, 0, by simp [mainPointNegTwoR2_def]⟩
        · have hx2 : x = mainRoot2 := sub_eq_zero.mp h2
          subst hx2
          exact ⟨mainPointTwoR2, by simp, 0, by simp [mainPointTwoR2_def]⟩
      · have hx3 : x = mainRoot3 := sub_eq_zero.mp h3
        subst hx3
        exact ⟨mainPointR4Add1, by simp, 0, by simp [mainPointR4Add1_def]⟩
    · have hy_ne : y ≠ 0 := mainCurve.toAffine.y_ne_zero_of_eval_f_ne_zero h.1 hfx
      obtain ⟨A, B, D, hD_mon, hAD, hx_eq, hy_eq, hB2⟩ := ratFunc_point_denom_structure h.1
      have hB_ne : B ≠ 0 := fun hB0 ↦ hy_ne (by rw [hy_eq, hB0, map_zero, zero_div])
      have hD_ne : algebraMap ℚ[X] (RatFunc ℚ) D ≠ 0 := RatFunc.algebraMap_ne_zero hD_mon.ne_zero
      have hD2_eq : algebraMap ℚ[X] (RatFunc ℚ) (D ^ 2) =
          (algebraMap ℚ[X] (RatFunc ℚ) D) ^ 2 := map_pow _ D 2
      set F₁ := A + 2 * X ^ 2 * D ^ 2
      set F₂ := A - 2 * X ^ 2 * D ^ 2
      set F₃ := A - (X ^ 4 + 1) * D ^ 2
      have hx_e1 : x - mainRoot1 =
          algebraMap ℚ[X] (RatFunc ℚ) F₁ / (algebraMap ℚ[X] (RatFunc ℚ) D) ^ 2 := by
        rw [hx_eq, hD2_eq, div_sub' (pow_ne_zero 2 hD_ne)]
        congr 1
        simp only [F₁, mainRoot1_def, map_add, map_mul, map_pow, map_ofNat, RatFunc.algebraMap_X]
        ring
      have hx_e2 : x - mainRoot2 =
          algebraMap ℚ[X] (RatFunc ℚ) F₂ / (algebraMap ℚ[X] (RatFunc ℚ) D) ^ 2 := by
        rw [hx_eq, hD2_eq, div_sub' (pow_ne_zero 2 hD_ne)]
        congr 1
        simp only [F₂, mainRoot2_def, map_sub, map_mul, map_pow, map_ofNat, RatFunc.algebraMap_X]
        ring
      have hx_e3 : x - mainRoot3 =
          algebraMap ℚ[X] (RatFunc ℚ) F₃ / (algebraMap ℚ[X] (RatFunc ℚ) D) ^ 2 := by
        rw [hx_eq, hD2_eq, div_sub' (pow_ne_zero 2 hD_ne)]
        congr 1
        simp only [F₃, mainRoot3_def, map_sub, map_add, map_mul, map_pow, map_one,
          RatFunc.algebraMap_X]
        ring
      have hp := mainCurve.toAffine.isUnit_mk_sub_X_of_eval_f_ne_zero hfx
      have hμP : mainCurve.toAffine.μ₀ (.some x y h) = (hp.unit : mainCurve.toAffine.M) := by
        rw [WeierstrassCurve.Affine.μ₀_some, WeierstrassCurve.Affine.μX_of_eval_f_ne_zero hfx]
      rcases mainCurve_poly_four_classes hD_mon hAD hB_ne hB2 with
        ⟨U₁, U₂, U₃, hF1, hF2, hF3⟩ | ⟨U₁, U₂, U₃, hF1, hF2, hF3⟩ |
        ⟨U₁, U₂, U₃, hF1, hF2, hF3⟩ | ⟨U₁, U₂, U₃, hF1, hF2, hF3⟩
      · -- Class 1 -> T = 0
        change F₁ = U₁ ^ 2 at hF1
        change F₂ = U₂ ^ 2 at hF2
        change F₃ = U₃ ^ 2 at hF3
        have hone1 : IsUnit (AdjoinRoot.mk mainCurve.toAffine.f 1) := by
          rw [map_one]; exact isUnit_one
        have hone : (hone1.unit : mainCurve.toAffine.M) = 1 := by
          have hu : hone1.unit = 1 := by ext; simp
          rw [hu, QuotientGroup.mk_one]
        have hμ0 : mainCurve.toAffine.μ₀ (.some x y h) = mainCurve.toAffine.μ₀ 0 := by
          rw [hμP, WeierstrassCurve.Affine.μ₀_zero, ← hone]
          refine mainCurve_mk_unit_eq hp hone1
            (z₁ := algebraMap ℚ[X] (RatFunc ℚ) U₁ / algebraMap ℚ[X] (RatFunc ℚ) D)
            (z₂ := algebraMap ℚ[X] (RatFunc ℚ) U₂ / algebraMap ℚ[X] (RatFunc ℚ) D)
            (z₃ := algebraMap ℚ[X] (RatFunc ℚ) U₃ / algebraMap ℚ[X] (RatFunc ℚ) D) ?_ ?_ ?_
          · rw [eval_sub, eval_C, eval_X, eval_one, mul_one, hx_e1, hF1, map_pow, div_pow]
          · rw [eval_sub, eval_C, eval_X, eval_one, mul_one, hx_e2, hF2, map_pow, div_pow]
          · rw [eval_sub, eval_C, eval_X, eval_one, mul_one, hx_e3, hF3, map_pow, div_pow]
        obtain ⟨Q, hQ⟩ := eq_add_two_nsmul_of_mu_eq hμ0
        exact ⟨0, by simp, Q, hQ⟩
      · -- Class 2 -> T = mainPointTwoR2
        change F₁ = U₁ ^ 2 at hF1
        change F₂ = -(U₂ ^ 2) at hF2
        change F₃ = -(U₃ ^ 2) at hF3
        have hfe2 : mainCurve.toAffine.f.eval mainRoot2 = 0 := eval_f_roots.2.1
        have hq := mainCurve.toAffine.isUnit_mk_sub_X_add_fCofactor_of_eval_f_eq_zero hfe2
        have hfc : mainCurve.toAffine.fCofactor mainRoot2 =
            (X - C mainRoot1) * (X - C mainRoot3) :=
          mainCurve.toAffine.fCofactor_eq_of_f_eq_mul (by rw [mainCurve_f_eq_prod]; ring)
        have hμT : mainCurve.toAffine.μ₀ (.some x y h) = mainCurve.toAffine.μ₀ mainPointTwoR2 := by
          rw [hμP, mainPointTwoR2_def, WeierstrassCurve.Affine.μ₀_some,
            WeierstrassCurve.Affine.μX_of_eval_f_eq_zero hfe2]
          refine mainCurve_mk_unit_eq hp hq
            (z₁ := (algebraMap ℚ[X] (RatFunc ℚ) U₁ / algebraMap ℚ[X] (RatFunc ℚ) D) *
              (2 * (RatFunc.X : RatFunc ℚ)))
            (z₂ := (algebraMap ℚ[X] (RatFunc ℚ) U₂ / algebraMap ℚ[X] (RatFunc ℚ) D) *
              (2 * (RatFunc.X : RatFunc ℚ) * ((RatFunc.X : RatFunc ℚ) ^ 2 - 1)))
            (z₃ := (algebraMap ℚ[X] (RatFunc ℚ) U₃ / algebraMap ℚ[X] (RatFunc ℚ) D) *
              ((RatFunc.X : RatFunc ℚ) ^ 2 - 1)) ?_ ?_ ?_
          · rw [hfc, eval_sub, eval_C, eval_X, eval_add, eval_sub, eval_C, eval_X, eval_mul,
              eval_sub, eval_X, eval_C, eval_sub, eval_X, eval_C, hx_e1, hF1, map_pow]
            simp only [mainRoot1_def, mainRoot2_def, mainRoot3_def]; ring
          · rw [hfc, eval_sub, eval_C, eval_X, eval_add, eval_sub, eval_C, eval_X, eval_mul,
              eval_sub, eval_X, eval_C, eval_sub, eval_X, eval_C, hx_e2, hF2, map_neg, map_pow]
            simp only [mainRoot1_def, mainRoot2_def, mainRoot3_def]; ring
          · rw [hfc, eval_sub, eval_C, eval_X, eval_add, eval_sub, eval_C, eval_X, eval_mul,
              eval_sub, eval_X, eval_C, eval_sub, eval_X, eval_C, hx_e3, hF3, map_neg, map_pow]
            simp only [mainRoot1_def, mainRoot2_def, mainRoot3_def]; ring
        obtain ⟨Q, hQ⟩ := eq_add_two_nsmul_of_mu_eq hμT
        exact ⟨mainPointTwoR2, by simp, Q, hQ⟩
      · -- Class 3 -> T = mainPointTwoR4Pos
        change F₁ = C 2 * (X ^ 2 + 1) * U₁ ^ 2 at hF1
        change F₂ = C 2 * (X ^ 2 - 1) * U₂ ^ 2 at hF2
        change F₃ = (X ^ 4 - 1) * U₃ ^ 2 at hF3
        have hf2r4 : mainCurve.toAffine.f.eval (2 * (RatFunc.X : RatFunc ℚ) ^ 4) ≠ 0 := by
          have heq : mainCurve.toAffine.Equation (2 * (RatFunc.X : RatFunc ℚ) ^ 4)
              (2 * (RatFunc.X : RatFunc ℚ) ^ 2 * ((RatFunc.X : RatFunc ℚ) ^ 4 - 1)) :=
            (mainCurve_nonsingular_iff _ _).mpr
              (by simp only [mainRoot1_def, mainRoot2_def, mainRoot3_def]; ring) |>.1
          rw [WeierstrassCurve.Affine.equation_iff_eval_f_eq_sq] at heq
          rw [heq]
          exact pow_ne_zero 2 (mul_ne_zero (mul_ne_zero two_ne_zero
            (pow_ne_zero 2 ratFunc_X_ne_zero)) ratFunc_X_pow_four_sub_one_ne_zero)
        have hq := mainCurve.toAffine.isUnit_mk_sub_X_of_eval_f_ne_zero hf2r4
        have hμT :
            mainCurve.toAffine.μ₀ (.some x y h) = mainCurve.toAffine.μ₀ mainPointTwoR4Pos := by
          rw [hμP, mainPointTwoR4Pos_def, WeierstrassCurve.Affine.μ₀_some,
            WeierstrassCurve.Affine.μX_of_eval_f_ne_zero hf2r4]
          refine mainCurve_mk_unit_eq hp hq
            (z₁ := 2 * (RatFunc.X : RatFunc ℚ) * ((RatFunc.X : RatFunc ℚ) ^ 2 + 1) *
              (algebraMap ℚ[X] (RatFunc ℚ) U₁ / algebraMap ℚ[X] (RatFunc ℚ) D))
            (z₂ := 2 * (RatFunc.X : RatFunc ℚ) * ((RatFunc.X : RatFunc ℚ) ^ 2 - 1) *
              (algebraMap ℚ[X] (RatFunc ℚ) U₂ / algebraMap ℚ[X] (RatFunc ℚ) D))
            (z₃ := ((RatFunc.X : RatFunc ℚ) ^ 4 - 1) *
              (algebraMap ℚ[X] (RatFunc ℚ) U₃ / algebraMap ℚ[X] (RatFunc ℚ) D)) ?_ ?_ ?_
          · rw [eval_sub, eval_C, eval_X, eval_sub, eval_C, eval_X, hx_e1, hF1, map_mul, map_mul,
              RatFunc.algebraMap_C, map_add, map_pow, RatFunc.algebraMap_X, map_one, map_pow]
            norm_num [mainRoot1_def]; ring
          · rw [eval_sub, eval_C, eval_X, eval_sub, eval_C, eval_X, hx_e2, hF2, map_mul, map_mul,
              RatFunc.algebraMap_C, map_sub, map_pow, RatFunc.algebraMap_X, map_one, map_pow]
            norm_num [mainRoot2_def]; ring
          · rw [eval_sub, eval_C, eval_X, eval_sub, eval_C, eval_X, hx_e3, hF3, map_mul, map_sub,
              map_pow, RatFunc.algebraMap_X, map_one, map_pow]
            simp only [mainRoot3_def]; ring
        obtain ⟨Q, hQ⟩ := eq_add_two_nsmul_of_mu_eq hμT
        exact ⟨mainPointTwoR4Pos, by simp, Q, hQ⟩
      · -- Class 4 -> T = mainPointTwoPos
        change F₁ = C 2 * (X ^ 2 + 1) * U₁ ^ 2 at hF1
        change F₂ = -(C 2 * (X ^ 2 - 1) * U₂ ^ 2) at hF2
        change F₃ = -((X ^ 4 - 1) * U₃ ^ 2) at hF3
        have hf2 : mainCurve.toAffine.f.eval (2 : RatFunc ℚ) ≠ 0 := by
          have heq : mainCurve.toAffine.Equation (2 : RatFunc ℚ)
              (2 * ((RatFunc.X : RatFunc ℚ) ^ 4 - 1)) :=
            (mainCurve_nonsingular_iff _ _).mpr
              (by simp only [mainRoot1_def, mainRoot2_def, mainRoot3_def]; ring) |>.1
          rw [WeierstrassCurve.Affine.equation_iff_eval_f_eq_sq] at heq
          rw [heq]
          exact pow_ne_zero 2 (mul_ne_zero two_ne_zero ratFunc_X_pow_four_sub_one_ne_zero)
        have hq := mainCurve.toAffine.isUnit_mk_sub_X_of_eval_f_ne_zero hf2
        have hμT :
            mainCurve.toAffine.μ₀ (.some x y h) = mainCurve.toAffine.μ₀ mainPointTwoPos := by
          rw [hμP, mainPointTwoPos_def, WeierstrassCurve.Affine.μ₀_some,
            WeierstrassCurve.Affine.μX_of_eval_f_ne_zero hf2]
          refine mainCurve_mk_unit_eq hp hq
            (z₁ := 2 * ((RatFunc.X : RatFunc ℚ) ^ 2 + 1) *
              (algebraMap ℚ[X] (RatFunc ℚ) U₁ / algebraMap ℚ[X] (RatFunc ℚ) D))
            (z₂ := 2 * ((RatFunc.X : RatFunc ℚ) ^ 2 - 1) *
              (algebraMap ℚ[X] (RatFunc ℚ) U₂ / algebraMap ℚ[X] (RatFunc ℚ) D))
            (z₃ := ((RatFunc.X : RatFunc ℚ) ^ 4 - 1) *
              (algebraMap ℚ[X] (RatFunc ℚ) U₃ / algebraMap ℚ[X] (RatFunc ℚ) D)) ?_ ?_ ?_
          · rw [eval_sub, eval_C, eval_X, eval_sub, eval_C, eval_X, hx_e1, hF1, map_mul, map_mul,
              RatFunc.algebraMap_C, map_add, map_pow, RatFunc.algebraMap_X, map_one, map_pow]
            norm_num [mainRoot1_def]; ring
          · rw [eval_sub, eval_C, eval_X, eval_sub, eval_C, eval_X, hx_e2, hF2, map_neg, map_mul,
              map_mul, RatFunc.algebraMap_C, map_sub, map_pow, RatFunc.algebraMap_X, map_one,
              map_pow]
            norm_num [mainRoot2_def]; ring
          · rw [eval_sub, eval_C, eval_X, eval_sub, eval_C, eval_X, hx_e3, hF3, map_neg, map_mul,
              map_sub, map_pow, RatFunc.algebraMap_X, map_one, map_pow]
            simp only [mainRoot3_def]; ring
        obtain ⟨Q, hQ⟩ := eq_add_two_nsmul_of_mu_eq hμT
        exact ⟨mainPointTwoPos, by simp, Q, hQ⟩

/-! ### Step 3a: Knapp double-point criterion and intersection $4 E_r \cap G_8 = \{0\}$ -/

private lemma poly_isSquare_of_ratFunc_isSquare {P : ℚ[X]}
    (hsq : IsSquare (algebraMap ℚ[X] (RatFunc ℚ) P)) :
    ∃ U : ℚ[X], P = U ^ 2 := by
  obtain ⟨u, hu⟩ := hsq
  rw [← sq] at hu
  set R := u.num
  set Q := u.denom
  have hQ_mon : Q.Monic := RatFunc.monic_denom u
  have hRQ : IsCoprime R Q := RatFunc.isCoprime_num_denom u
  have hu_eq : u = algebraMap ℚ[X] (RatFunc ℚ) R / algebraMap ℚ[X] (RatFunc ℚ) Q :=
    (RatFunc.num_div_denom u).symm
  have hQ_ne : algebraMap ℚ[X] (RatFunc ℚ) Q ≠ 0 := RatFunc.algebraMap_ne_zero hQ_mon.ne_zero
  rw [hu_eq, div_pow, eq_div_iff (pow_ne_zero 2 hQ_ne), ← map_pow, ← map_pow, ← map_mul] at hu
  have hpoly : P * Q ^ 2 = R ^ 2 := FaithfulSMul.algebraMap_injective ℚ[X] (RatFunc ℚ) hu
  have hcop2 : IsCoprime (R ^ 2) (Q ^ 2) := hRQ.pow
  have hQ2_unit : IsUnit (Q ^ 2) := hcop2.isUnit_of_dvd' ⟨P, by rw [mul_comm]; exact hpoly.symm⟩
    dvd_rfl
  have hQ_unit : IsUnit Q := isUnit_of_mul_isUnit_left (by rwa [sq] at hQ2_unit)
  have hQ1 : Q = 1 := eq_of_monic_of_associated hQ_mon monic_one (associated_one_iff_isUnit.mpr
    hQ_unit)
  rw [hQ1, one_pow, mul_one] at hpoly
  exact ⟨R, hpoly⟩

private lemma poly_not_isSquare_ratFunc_of_eval_neg {P : ℚ[X]} {r₀ : ℚ} (hneg : P.eval r₀ < 0) :
    ¬ IsSquare (algebraMap ℚ[X] (RatFunc ℚ) P) := by
  intro hsq
  obtain ⟨U, rfl⟩ := poly_isSquare_of_ratFunc_isSquare hsq
  have hev : (U ^ 2).eval r₀ = U.eval r₀ ^ 2 := by simp
  rw [hev] at hneg
  linarith [sq_nonneg (U.eval r₀)]

private lemma two_nsmul_isSquare_sub_root [DecidableEq (RatFunc ℚ)] {x y e : RatFunc ℚ}
    (h : mainCurve.toAffine.Nonsingular x y) (he : mainCurve.toAffine.f.eval e = 0)
    (h2 : ∃ Z : mainCurve.toAffine.Point, .some x y h = (2 : ℕ) • Z) :
    IsSquare (x - e) := by
  have h2z : ∃ Z : mainCurve.toAffine.Point, .some x y h = 2 • Z := by
    obtain ⟨Z, hZ⟩ := h2
    exact ⟨Z, by rwa [two_smul, ← two_nsmul]⟩
  obtain ⟨ξ, l, m, H⟩ := (mainCurve.toAffine.exists_eq_two_smul_iff h).mp h2z
  have hξ_ne : ξ ≠ e := by
    rintro rfl
    have hev := congrArg (eval ξ) H
    simp only [eval_mul, eval_pow, eval_sub, eval_X, eval_C, eval_add, he, sub_self,
      zero_pow two_ne_zero, zero_mul, zero_sub] at hev
    have hlm0 : l * ξ + m = 0 := sq_eq_zero_iff.mp (neg_eq_zero.mp hev.symm)
    have hm_eq : m = -(l * ξ) := eq_neg_of_add_eq_zero_right hlm0
    have hlin : (C l * X + C m : (RatFunc ℚ)[X]) = C l * (X - C ξ) := by
      rw [hm_eq, map_neg, C_mul]; ring
    have hdvd : (X - C ξ) * (X - C ξ) ∣ mainCurve.toAffine.f := by
      refine ⟨X - C x + C (l ^ 2), ?_⟩
      have H2 : mainCurve.toAffine.f = (X - C ξ) ^ 2 * (X - C x) + (C l * X + C m) ^ 2 := by
        linear_combination -H
      rw [H2, hlin, C_pow]
      ring
    have hirr : Irreducible (X - C ξ) :=
      Polynomial.irreducible_of_degree_eq_one (by compute_degree!)
    exact hirr.not_isUnit (mainCurve.toAffine.squarefree_f (X - C ξ) hdvd)
  have hev := congrArg (eval e) H
  simp only [eval_mul, eval_pow, eval_sub, eval_X, eval_C, eval_add, he, zero_sub] at hev
  have hsub_ne : e - ξ ≠ 0 := sub_ne_zero.mpr hξ_ne.symm
  refine ⟨(l * e + m) / (e - ξ), ?_⟩
  rw [← sq, div_pow, eq_div_iff (pow_ne_zero 2 hsub_ne)]
  linear_combination -hev

private lemma six_torsion_points_not_in_two_nsmul [DecidableEq (RatFunc ℚ)] :
    (∀ Z, mainPointNegTwoR2 ≠ (2 : ℕ) • Z) ∧
    (∀ Z, mainPointTwoR2 ≠ (2 : ℕ) • Z) ∧
    (∀ Z, mainPointTwoPos ≠ (2 : ℕ) • Z) ∧
    (∀ Z, mainPointTwoNeg ≠ (2 : ℕ) • Z) ∧
    (∀ Z, mainPointTwoR4Pos ≠ (2 : ℕ) • Z) ∧
    (∀ Z, mainPointTwoR4Neg ≠ (2 : ℕ) • Z) := by
  obtain ⟨he1, he2, he3⟩ := eval_f_roots
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro Z hZ
    have hsq := two_nsmul_isSquare_sub_root _ he2 ⟨Z, hZ⟩
    have hmap : mainRoot1 - mainRoot2 = algebraMap ℚ[X] (RatFunc ℚ) (-(4 * X ^ 2)) := by
      simp only [mainRoot1_def, mainRoot2_def, map_neg, map_mul, map_ofNat, map_pow,
        RatFunc.algebraMap_X]
      ring
    rw [hmap] at hsq
    exact poly_not_isSquare_ratFunc_of_eval_neg (r₀ := 1) (by norm_num) hsq
  · intro Z hZ
    have hsq := two_nsmul_isSquare_sub_root _ he3 ⟨Z, hZ⟩
    have hmap : mainRoot2 - mainRoot3 = algebraMap ℚ[X] (RatFunc ℚ) (-((X ^ 2 - 1) ^ 2)) := by
      simp only [mainRoot2_def, mainRoot3_def, map_neg, map_pow, map_sub, map_one,
        RatFunc.algebraMap_X]
      ring
    rw [hmap] at hsq
    exact poly_not_isSquare_ratFunc_of_eval_neg (r₀ := 2) (by norm_num) hsq
  · intro Z hZ
    have hsq := two_nsmul_isSquare_sub_root _ he3 ⟨Z, hZ⟩
    have hmap : (2 : RatFunc ℚ) - mainRoot3 = algebraMap ℚ[X] (RatFunc ℚ) (-(X ^ 4 - 1)) := by
      simp only [mainRoot3_def, map_neg, map_sub, map_pow, map_one, RatFunc.algebraMap_X]
      ring
    rw [hmap] at hsq
    exact poly_not_isSquare_ratFunc_of_eval_neg (r₀ := 2) (by norm_num) hsq
  · intro Z hZ
    have hsq := two_nsmul_isSquare_sub_root _ he3 ⟨Z, hZ⟩
    have hmap : (2 : RatFunc ℚ) - mainRoot3 = algebraMap ℚ[X] (RatFunc ℚ) (-(X ^ 4 - 1)) := by
      simp only [mainRoot3_def, map_neg, map_sub, map_pow, map_one, RatFunc.algebraMap_X]
      ring
    rw [hmap] at hsq
    exact poly_not_isSquare_ratFunc_of_eval_neg (r₀ := 2) (by norm_num) hsq
  · intro Z hZ
    have hsq := two_nsmul_isSquare_sub_root _ he3 ⟨Z, hZ⟩
    have hmap : 2 * (RatFunc.X : RatFunc ℚ) ^ 4 - mainRoot3 =
        algebraMap ℚ[X] (RatFunc ℚ) (X ^ 4 - 1) := by
      simp only [mainRoot3_def, map_sub, map_pow, map_one, RatFunc.algebraMap_X]
      ring
    rw [hmap] at hsq
    exact poly_not_isSquare_ratFunc_of_eval_neg (r₀ := 0) (by norm_num) hsq
  · intro Z hZ
    have hsq := two_nsmul_isSquare_sub_root _ he3 ⟨Z, hZ⟩
    have hmap : 2 * (RatFunc.X : RatFunc ℚ) ^ 4 - mainRoot3 =
        algebraMap ℚ[X] (RatFunc ℚ) (X ^ 4 - 1) := by
      simp only [mainRoot3_def, map_sub, map_pow, map_one, RatFunc.algebraMap_X]
      ring
    rw [hmap] at hsq
    exact poly_not_isSquare_ratFunc_of_eval_neg (r₀ := 0) (by norm_num) hsq

private lemma mainCurve_eq_of_two_nsmul_eq_zero [DecidableEq (RatFunc ℚ)]
    {W : mainCurve.toAffine.Point} (hW : (2 : ℕ) • W = 0) :
    W = 0 ∨ W = mainPointNegTwoR2 ∨ W = mainPointTwoR2 ∨ W = mainPointR4Add1 := by
  rcases W with _ | ⟨x, y, h⟩
  · exact Or.inl rfl
  · rw [two_nsmul] at hW
    have hneg : WeierstrassCurve.Affine.Point.some _ _ h =
        -WeierstrassCurve.Affine.Point.some _ _ h := eq_neg_of_add_eq_zero_left hW
    rw [WeierstrassCurve.Affine.Point.neg_some, WeierstrassCurve.Affine.Point.some.injEq,
      WeierstrassCurve.Affine.negY_of_isCharNeTwoNF] at hneg
    have hy0 : y = 0 := CharZero.eq_neg_self_iff.mp hneg.2
    subst hy0
    have hfx : mainCurve.toAffine.f.eval x = 0 := by
      have heq := (WeierstrassCurve.Affine.equation_iff_eval_f_eq_sq _ x 0).mp h.1
      simpa using heq
    have hprod : (x - mainRoot1) * (x - mainRoot2) * (x - mainRoot3) = 0 := by
      simpa [mainCurve_f_eq_prod] using hfx
    rcases mul_eq_zero.mp hprod with h12 | h3
    · rcases mul_eq_zero.mp h12 with h1 | h2
      · have hx1 : x = mainRoot1 := sub_eq_zero.mp h1
        subst hx1; exact Or.inr (Or.inl rfl)
      · have hx2 : x = mainRoot2 := sub_eq_zero.mp h2
        subst hx2; exact Or.inr (Or.inr (Or.inl rfl))
    · have hx3 : x = mainRoot3 := sub_eq_zero.mp h3
      subst hx3; exact Or.inr (Or.inr (Or.inr rfl))

private lemma four_nsmul_eq_zero_of_mem_finset [DecidableEq (RatFunc ℚ)]
    {T : mainCurve.toAffine.Point} (hT : T ∈ mainTorsionFinset) : (4 : ℕ) • T = 0 := by
  have hmem : T ∈ Set.range mainTorsionHom := by rwa [range_mainTorsionHom_eq_finset]
  obtain ⟨⟨a, b⟩, rfl⟩ := hmem
  rw [← map_nsmul]
  have h0 : (4 : ℕ) • (a, b) = (0 : ZMod 2 × ZMod 4) := by
    fin_cases a <;> fin_cases b <;> decide
  rw [h0, map_zero]

private lemma exists_double_in_four_range [DecidableEq (RatFunc ℚ)]
    {Y : mainCurve.toAffine.Point} (hY : ∃ P, (4 : ℕ) • P = Y) :
    ∃ Y', (∃ Q, (4 : ℕ) • Q = Y') ∧ Y = (2 : ℕ) • Y' := by
  obtain ⟨P, rfl⟩ := hY
  obtain ⟨T, hT, Q, rfl⟩ := mainCurve_exists_coset_two_nsmul P
  refine ⟨(4 : ℕ) • Q, ⟨Q, rfl⟩, ?_⟩
  rw [nsmul_add, four_nsmul_eq_zero_of_mem_finset hT, zero_add, ← mul_smul, ← mul_smul]
  rfl

private lemma not_mem_torsion_of_four_nsmul_ne_zero [DecidableEq (RatFunc ℚ)]
    {Q : mainCurve.toAffine.Point} (hne : (4 : ℕ) • Q ≠ 0) :
    (4 : ℕ) • Q ∉ mainTorsionFinset := by
  obtain ⟨hn1, hn2, hn3, hn4, hn5, hn6⟩ := six_torsion_points_not_in_two_nsmul
  have h2Q : (4 : ℕ) • Q = (2 : ℕ) • ((2 : ℕ) • Q) := by rw [← mul_smul]; rfl
  intro hmem
  rw [mem_mainTorsionFinset_iff] at hmem
  rcases hmem with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7
  · exact hne h0
  · exact hn1 ((2 : ℕ) • Q) (h1.symm.trans h2Q)
  · exact hn2 ((2 : ℕ) • Q) (h2.symm.trans h2Q)
  · -- (4 : ℕ) • Q = mainPointR4Add1 = 2 • mainPointTwoPos
    have hdiff : (2 : ℕ) • ((2 : ℕ) • Q - mainPointTwoPos) = 0 := by
      rw [nsmul_sub, ← h2Q, h3, mainPointTwoPos_two_nsmul, sub_self]
    obtain ⟨h00, h01, h02, h03, h10, h11, h12, h13⟩ := mainTorsionHom_values
    rcases mainCurve_eq_of_two_nsmul_eq_zero hdiff with hw | hw | hw | hw
    · have hW : (2 : ℕ) • Q = mainPointTwoPos := sub_eq_zero.mp hw
      exact hn3 Q hW.symm
    · have hW : (2 : ℕ) • Q = mainPointNegTwoR2 + mainPointTwoPos := eq_add_of_sub_eq hw
      rw [← h12, ← h01, ← map_add] at hW
      have h13_eq : ((1, 2) + (0, 1) : ZMod 2 × ZMod 4) = (1, 3) := by decide
      rw [h13_eq, h13] at hW
      exact hn6 Q hW.symm
    · have hW : (2 : ℕ) • Q = mainPointTwoR2 + mainPointTwoPos := eq_add_of_sub_eq hw
      rw [← h10, ← h01, ← map_add] at hW
      have h11_eq : ((1, 0) + (0, 1) : ZMod 2 × ZMod 4) = (1, 1) := by decide
      rw [h11_eq, h11] at hW
      exact hn5 Q hW.symm
    · have hW : (2 : ℕ) • Q = mainPointR4Add1 + mainPointTwoPos := eq_add_of_sub_eq hw
      rw [← h02, ← h01, ← map_add] at hW
      have h03_eq : ((0, 2) + (0, 1) : ZMod 2 × ZMod 4) = (0, 3) := by decide
      rw [h03_eq, h03] at hW
      exact hn4 Q hW.symm
  · exact hn5 ((2 : ℕ) • Q) (h4.symm.trans h2Q)
  · exact hn6 ((2 : ℕ) • Q) (h5.symm.trans h2Q)
  · exact hn3 ((2 : ℕ) • Q) (h6.symm.trans h2Q)
  · exact hn4 ((2 : ℕ) • Q) (h7.symm.trans h2Q)

/-! ### Step 3b: Polynomial height strictly increases under doubling on $4 E_r \setminus \{0\}$ -/

/-- Weighted polynomial height on `mainCurve`: $\max(\deg \mathrm{num}(x - e_3),\, 4 + \deg
\mathrm{denom}(x - e_3))$. -/
private noncomputable def mainHeight (P : mainCurve.toAffine.Point) : ℕ :=
  max (P.xCoord - mainRoot3).num.natDegree (4 + (P.xCoord - mainRoot3).denom.natDegree)

private noncomputable def unitCRat {r : ℚ} (hr : r ≠ 0) : ℚ[X]ˣ where
  val := C r
  inv := C r⁻¹
  val_inv := by rw [← C_mul, mul_inv_cancel₀ hr, map_one]
  inv_val := by rw [← C_mul, inv_mul_cancel₀ hr, map_one]

private lemma poly_natDegree_add_of_pos_lc {P S : ℚ[X]} (hP : 0 < P.leadingCoeff)
    (hS : 0 < S.leadingCoeff) :
    (P + S).natDegree = max P.natDegree S.natDegree := by
  rcases lt_trichotomy P.natDegree S.natDegree with hlt | heq | hgt
  · rw [Polynomial.natDegree_add_eq_right_of_natDegree_lt hlt, max_eq_right hlt.le]
  · rw [heq, max_self]
    have hle : (P + S).natDegree ≤ S.natDegree := by
      simpa [heq] using Polynomial.natDegree_add_le P S
    have hcoeff : (P + S).coeff S.natDegree ≠ 0 := by
      rw [coeff_add, ← heq, Polynomial.coeff_natDegree, heq, Polynomial.coeff_natDegree]
      linarith
    exact le_antisymm hle (Polynomial.le_natDegree_of_ne_zero hcoeff)
  · rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt hgt, max_eq_left hgt.le]

private lemma denom_deg_pos_of_three_squares {U₁ U₂ U₃ D : ℚ[X]} (hD_mon : D.Monic)
    (hU₃_ne : U₃ ≠ 0) (hdiff12 : U₁ ^ 2 - U₂ ^ 2 = 4 * X ^ 2 * D ^ 2)
    (hdiff13 : U₁ ^ 2 - U₃ ^ 2 = (X ^ 2 + 1) ^ 2 * D ^ 2) :
    1 ≤ D.natDegree := by
  by_contra hlt
  have hd0 : D.natDegree = 0 := by omega
  have hD1 : D = 1 := Polynomial.eq_one_of_monic_natDegree_zero hD_mon hd0
  rw [hD1, one_pow, mul_one] at hdiff12 hdiff13
  have hU1_0_ne : U₁.eval 0 ≠ 0 := by
    intro hu0
    have hev := congrArg (eval (0 : ℚ)) hdiff13
    simp only [eval_sub, eval_pow, eval_add, eval_X, eval_one, hu0, zero_pow two_ne_zero] at hev
    nlinarith [sq_nonneg (U₃.eval 0)]
  have hfac : (U₁ - U₂) * (U₁ + U₂) = 4 * X ^ 2 := by linear_combination hdiff12
  have h_unit_or : IsUnit (U₁ - U₂) ∨ IsUnit (U₁ + U₂) := by
    by_contra hnot
    have hnu1 : ¬ IsUnit (U₁ - U₂) := fun h ↦ hnot (Or.inl h)
    have hnu2 : ¬ IsUnit (U₁ + U₂) := fun h ↦ hnot (Or.inr h)
    have hprod_ne : (U₁ - U₂) * (U₁ + U₂) ≠ 0 := by
      rw [hfac]
      exact mul_ne_zero (by norm_num) (pow_ne_zero 2 X_ne_zero)
    have hX_dvd_of_dvd : ∀ M : ℚ[X], ¬ IsUnit M → M ≠ 0 → M ∣ 4 * X ^ 2 → X ∣ M := by
      intro M hnu hne hdvd
      obtain ⟨q, hq_i, hqM⟩ := WfDvdMonoid.exists_irreducible_factor hnu hne
      have hq_lc : q.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hq_i.ne_zero
      set p := C q.leadingCoeff⁻¹ * q
      have hp_mon : p.Monic := by
        rw [Monic, leadingCoeff_mul, leadingCoeff_C, inv_mul_cancel₀ hq_lc]
      have hp_assoc : Associated q p := ⟨unitCRat (inv_ne_zero hq_lc), by dsimp [p, unitCRat]; ring⟩
      have hp_i : Irreducible p := hp_assoc.irreducible hq_i
      obtain ⟨k4, hk4⟩ := hp_assoc.symm.dvd.trans (hqM.trans hdvd)
      have hpX2 : p ∣ X ^ 2 := ⟨C (1 / 4 : ℚ) * k4, by
        calc X ^ 2 = C (1 / 4 : ℚ) * (C 4 * X ^ 2) := by rw [← mul_assoc, ← C_mul]; norm_num
          _ = C (1 / 4 : ℚ) * (p * k4) := by simpa [C_ofNat] using congrArg (C (1 / 4 : ℚ) * ·) hk4
          _ = p * (C (1 / 4 : ℚ) * k4) := by ring⟩
      have hp_X : p = X := eq_of_monic_of_associated hp_mon monic_X
        (hp_i.associated_of_dvd irreducible_X (hp_i.prime.dvd_of_dvd_pow hpX2))
      exact hp_X ▸ hp_assoc.symm.dvd.trans hqM
    have hx1 : X ∣ U₁ - U₂ := hX_dvd_of_dvd (U₁ - U₂) hnu1 (left_ne_zero_of_mul hprod_ne)
      ⟨U₁ + U₂, hfac.symm⟩
    have hx2 : X ∣ U₁ + U₂ := hX_dvd_of_dvd (U₁ + U₂) hnu2 (right_ne_zero_of_mul hprod_ne)
      ⟨U₁ - U₂, by rw [mul_comm (U₁ + U₂)]; exact hfac.symm⟩
    obtain ⟨w, hw⟩ := dvd_add hx1 hx2
    have hev := congrArg (eval (0 : ℚ)) hw
    simp only [eval_add, eval_sub, eval_mul, eval_X, zero_mul] at hev
    exact hU1_0_ne (by linarith)
  have hex_c : ∃ c : ℚ, c ≠ 0 ∧ U₁ ^ 2 = C (4 / c ^ 2) * X ^ 4 + 2 * X ^ 2 + C (c ^ 2 / 4) := by
    rcases h_unit_or with hu1 | hu2
    · have hd0 : (U₁ - U₂).natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit hu1
      have hc_eq := Polynomial.eq_C_of_natDegree_eq_zero hd0
      set c := (U₁ - U₂).coeff 0
      have hc0 : c ≠ 0 := fun h0 ↦ hu1.ne_zero (by rw [hc_eq, h0, map_zero])
      have hplus : U₁ + U₂ = C (4 / c) * X ^ 2 := by
        apply mul_left_cancel₀ (C_ne_zero.mpr hc0)
        calc C c * (U₁ + U₂) = (U₁ - U₂) * (U₁ + U₂) := by rw [← hc_eq]
          _ = C 4 * X ^ 2 := by simpa [C_ofNat] using hfac
          _ = C c * (C (4 / c) * X ^ 2) := by
              rw [← mul_assoc, ← C_mul, mul_div_cancel₀ _ hc0]
      have h2U1 : C 2 * U₁ = C (4 / c) * X ^ 2 + C c := by
        calc C 2 * U₁ = (U₁ + U₂) + (U₁ - U₂) := by simp only [C_ofNat]; ring
          _ = C (4 / c) * X ^ 2 + C c := by rw [hplus, ← hc_eq]
      have hU1_eq : U₁ = C (2 / c) * X ^ 2 + C (c / 2) := by
        apply mul_left_cancel₀ (C_ne_zero.mpr (two_ne_zero : (2 : ℚ) ≠ 0))
        rw [h2U1, mul_add, ← mul_assoc, ← C_mul, ← C_mul]
        have h24 : (2 : ℚ) * (2 / c) = 4 / c := by ring
        have h22 : (2 : ℚ) * (c / 2) = c := by ring
        rw [h24, h22]
      refine ⟨c, hc0, ?_⟩
      rw [hU1_eq]
      have h1 : C (2 / c) ^ 2 = C (4 / c ^ 2) := by rw [← C_pow]; congr 1; ring
      have h2 : 2 * C (2 / c) * C (c / 2) = 2 := by
        have : C (2 / c) * C (c / 2) = 1 := by
          rw [← C_mul, show (2 / c) * (c / 2) = 1 by field, map_one]
        linear_combination 2 * this
      have h3 : C (c / 2) ^ 2 = C (c ^ 2 / 4) := by rw [← C_pow]; congr 1; ring
      linear_combination X ^ 4 * h1 + X ^ 2 * h2 + h3
    · have hd0 : (U₁ + U₂).natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit hu2
      have hc_eq := Polynomial.eq_C_of_natDegree_eq_zero hd0
      set c := (U₁ + U₂).coeff 0
      have hc0 : c ≠ 0 := fun h0 ↦ hu2.ne_zero (by rw [hc_eq, h0, map_zero])
      have hminus : U₁ - U₂ = C (4 / c) * X ^ 2 := by
        apply mul_left_cancel₀ (C_ne_zero.mpr hc0)
        calc C c * (U₁ - U₂) = (U₁ - U₂) * (U₁ + U₂) := by rw [← hc_eq, mul_comm]
          _ = C 4 * X ^ 2 := by simpa [C_ofNat] using hfac
          _ = C c * (C (4 / c) * X ^ 2) := by
              rw [← mul_assoc, ← C_mul, mul_div_cancel₀ _ hc0]
      have h2U1 : C 2 * U₁ = C (4 / c) * X ^ 2 + C c := by
        calc C 2 * U₁ = (U₁ - U₂) + (U₁ + U₂) := by simp only [C_ofNat]; ring
          _ = C (4 / c) * X ^ 2 + C c := by rw [hminus, ← hc_eq]
      have hU1_eq : U₁ = C (2 / c) * X ^ 2 + C (c / 2) := by
        apply mul_left_cancel₀ (C_ne_zero.mpr (two_ne_zero : (2 : ℚ) ≠ 0))
        rw [h2U1, mul_add, ← mul_assoc, ← C_mul, ← C_mul]
        have h24 : (2 : ℚ) * (2 / c) = 4 / c := by ring
        have h22 : (2 : ℚ) * (c / 2) = c := by ring
        rw [h24, h22]
      refine ⟨c, hc0, ?_⟩
      rw [hU1_eq]
      have h1 : C (2 / c) ^ 2 = C (4 / c ^ 2) := by rw [← C_pow]; congr 1; ring
      have h2 : 2 * C (2 / c) * C (c / 2) = 2 := by
        have : C (2 / c) * C (c / 2) = 1 := by
          rw [← C_mul, show (2 / c) * (c / 2) = 1 by field, map_one]
        linear_combination 2 * this
      have h3 : C (c / 2) ^ 2 = C (c ^ 2 / 4) := by rw [← C_pow]; congr 1; ring
      linear_combination X ^ 4 * h1 + X ^ 2 * h2 + h3
  obtain ⟨c, hc0, hU1_sq⟩ := hex_c
  have hU3_sq : U₃ ^ 2 = C (4 / c ^ 2 - 1) * X ^ 4 + C (c ^ 2 / 4 - 1) := by
    have h1 : C (4 / c ^ 2 - 1) = C (4 / c ^ 2) - 1 := by rw [C_sub, map_one]
    have h2 : C (c ^ 2 / 4 - 1) = C (c ^ 2 / 4) - 1 := by rw [C_sub, map_one]
    rw [h1, h2]
    linear_combination hU1_sq - hdiff13
  have hc2_ge4 : 4 ≤ c ^ 2 := by
    have hev := congrArg (eval (0 : ℚ)) hU3_sq
    simp only [eval_pow, eval_add, eval_mul, eval_C, eval_X, zero_pow (by omega : 4 ≠ 0),
      mul_zero, zero_add] at hev
    nlinarith [sq_nonneg (U₃.eval 0)]
  have ha_nonneg : 0 ≤ 4 / c ^ 2 - 1 := by
    by_contra ha_neg
    have ha_lt : 4 / c ^ 2 - 1 < 0 := not_le.mp ha_neg
    have ha_ne : 4 / c ^ 2 - 1 ≠ 0 := ha_lt.ne
    have hdeg4 : (C (4 / c ^ 2 - 1) * X ^ 4 : ℚ[X]).natDegree = 4 := by
      rw [Polynomial.natDegree_C_mul ha_ne, Polynomial.natDegree_X_pow]
    have hlc_rhs : (C (4 / c ^ 2 - 1) * X ^ 4 + C (c ^ 2 / 4 - 1) : ℚ[X]).leadingCoeff =
        4 / c ^ 2 - 1 := by
      rw [add_comm, Polynomial.leadingCoeff_add_of_degree_lt]
      · rw [leadingCoeff_mul, leadingCoeff_C, (monic_X_pow 4).leadingCoeff, mul_one]
      · refine lt_of_le_of_lt Polynomial.degree_C_le ?_
        rw [Polynomial.degree_eq_natDegree (mul_ne_zero (C_ne_zero.mpr ha_ne)
          (pow_ne_zero 4 X_ne_zero)), hdeg4]
        decide
    have hlc_lhs : 0 ≤ (U₃ ^ 2).leadingCoeff := by
      rw [leadingCoeff_pow]; exact sq_nonneg _
    rw [hU3_sq, hlc_rhs] at hlc_lhs
    linarith
  have hc2_le4 : c ^ 2 ≤ 4 := by
    have hc2_pos : 0 < c ^ 2 := sq_pos_of_ne_zero hc0
    have hm := mul_nonneg ha_nonneg hc2_pos.le
    have hsim : (4 / c ^ 2 - 1) * c ^ 2 = 4 - c ^ 2 := by field
    linarith
  have hc2_eq4 : c ^ 2 = 4 := le_antisymm hc2_le4 hc2_ge4
  rw [hc2_eq4] at hU3_sq
  norm_num at hU3_sq
  exact hU₃_ne hU3_sq

private lemma dvd_prod_pow_three {G p₁ p₂ p₃ : ℚ[X]} (hG : G ≠ 0)
    (hfac : ∀ q : ℚ[X], q.Monic → Irreducible q → q ∣ G → q = p₁ ∨ q = p₂ ∨ q = p₃)
    (e₁ e₂ e₃ : ℕ) (he1 : ¬ p₁ ^ (e₁ + 1) ∣ G) (he2 : ¬ p₂ ^ (e₂ + 1) ∣ G)
    (he3 : ¬ p₃ ^ (e₃ + 1) ∣ G) :
    G ∣ p₁ ^ e₁ * p₂ ^ e₂ * p₃ ^ e₃ := by
  suffices ∀ s : ℕ, ∀ G : ℚ[X], ∀ e₁ e₂ e₃ : ℕ, e₁ + e₂ + e₃ = s → G ≠ 0 →
      (∀ q : ℚ[X], q.Monic → Irreducible q → q ∣ G → q = p₁ ∨ q = p₂ ∨ q = p₃) →
      ¬ p₁ ^ (e₁ + 1) ∣ G → ¬ p₂ ^ (e₂ + 1) ∣ G → ¬ p₃ ^ (e₃ + 1) ∣ G →
      G ∣ p₁ ^ e₁ * p₂ ^ e₂ * p₃ ^ e₃ from
    this (e₁ + e₂ + e₃) G e₁ e₂ e₃ rfl hG hfac he1 he2 he3
  intro s
  induction s using Nat.strong_induction_on with
  | ind s ih =>
    intro G e₁ e₂ e₃ hs hG0 hf h1 h2 h3
    by_cases hu : IsUnit G
    · exact hu.dvd
    · obtain ⟨q₀, hq0_i, hq0_dvd⟩ := WfDvdMonoid.exists_irreducible_factor hu hG0
      have hq_lc : q₀.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hq0_i.ne_zero
      set q := C q₀.leadingCoeff⁻¹ * q₀
      have hq_mon : q.Monic := by
        rw [Monic, leadingCoeff_mul, leadingCoeff_C, inv_mul_cancel₀ hq_lc]
      have hq_assoc : Associated q₀ q :=
        ⟨unitCRat (inv_ne_zero hq_lc), by dsimp [q, unitCRat]; ring⟩
      have hq_i : Irreducible q := hq_assoc.irreducible hq0_i
      obtain ⟨G', hG_eq⟩ := hq_assoc.symm.dvd.trans hq0_dvd
      have hG'_ne : G' ≠ 0 := fun h0 ↦ hG0 (by rw [hG_eq, h0, mul_zero])
      have hf' : ∀ r : ℚ[X], r.Monic → Irreducible r → r ∣ G' → r = p₁ ∨ r = p₂ ∨ r = p₃ :=
        fun r hrm hri hrd ↦ hf r hrm hri (hrd.trans ⟨q, by rw [hG_eq, mul_comm]⟩)
      rcases hf q hq_mon hq_i ⟨G', hG_eq⟩ with hq1 | hq2 | hq3
      · rcases e₁ with _ | e₁'
        · exact False.elim (h1 (by rw [zero_add, pow_one, ← hq1]; exact ⟨G', hG_eq⟩))
        · have h1' : ¬ p₁ ^ (e₁' + 1) ∣ G' := fun hd ↦ h1 (by
            rw [pow_succ', hG_eq, hq1]; exact mul_dvd_mul_left p₁ hd)
          have h2' : ¬ p₂ ^ (e₂ + 1) ∣ G' := fun hd ↦ h2 (hd.trans ⟨q, by rw [hG_eq, mul_comm]⟩)
          have h3' : ¬ p₃ ^ (e₃ + 1) ∣ G' := fun hd ↦ h3 (hd.trans ⟨q, by rw [hG_eq, mul_comm]⟩)
          have hd' := ih (e₁' + e₂ + e₃) (by omega) G' e₁' e₂ e₃ rfl hG'_ne hf' h1' h2' h3'
          rw [hG_eq, hq1, pow_succ', mul_assoc, mul_assoc]
          exact mul_dvd_mul_left p₁ (by rwa [← mul_assoc])
      · rcases e₂ with _ | e₂'
        · exact False.elim (h2 (by rw [zero_add, pow_one, ← hq2]; exact ⟨G', hG_eq⟩))
        · have h1' : ¬ p₁ ^ (e₁ + 1) ∣ G' := fun hd ↦ h1 (hd.trans ⟨q, by rw [hG_eq, mul_comm]⟩)
          have h2' : ¬ p₂ ^ (e₂' + 1) ∣ G' := fun hd ↦ h2 (by
            rw [pow_succ', hG_eq, hq2]; exact mul_dvd_mul_left p₂ hd)
          have h3' : ¬ p₃ ^ (e₃ + 1) ∣ G' := fun hd ↦ h3 (hd.trans ⟨q, by rw [hG_eq, mul_comm]⟩)
          have hd' := ih (e₁ + e₂' + e₃) (by omega) G' e₁ e₂' e₃ rfl hG'_ne hf' h1' h2' h3'
          have hgoal : p₁ ^ e₁ * p₂ ^ (e₂' + 1) * p₃ ^ e₃ =
              p₂ * (p₁ ^ e₁ * p₂ ^ e₂' * p₃ ^ e₃) := by rw [pow_succ']; ring
          rw [hG_eq, hq2, hgoal]
          exact mul_dvd_mul_left p₂ hd'
      · rcases e₃ with _ | e₃'
        · exact False.elim (h3 (by rw [zero_add, pow_one, ← hq3]; exact ⟨G', hG_eq⟩))
        · have h1' : ¬ p₁ ^ (e₁ + 1) ∣ G' := fun hd ↦ h1 (hd.trans ⟨q, by rw [hG_eq, mul_comm]⟩)
          have h2' : ¬ p₂ ^ (e₂ + 1) ∣ G' := fun hd ↦ h2 (hd.trans ⟨q, by rw [hG_eq, mul_comm]⟩)
          have h3' : ¬ p₃ ^ (e₃' + 1) ∣ G' := fun hd ↦ h3 (by
            rw [pow_succ', hG_eq, hq3]; exact mul_dvd_mul_left p₃ hd)
          have hd' := ih (e₁ + e₂ + e₃') (by omega) G' e₁ e₂ e₃' rfl hG'_ne hf' h1' h2' h3'
          have hgoal : p₁ ^ e₁ * p₂ ^ e₂ * p₃ ^ (e₃' + 1) =
              p₃ * (p₁ ^ e₁ * p₂ ^ e₂ * p₃ ^ e₃') := by rw [pow_succ']; ring
          rw [hG_eq, hq3, hgoal]
          exact mul_dvd_mul_left p₃ hd'

private lemma mainHeight_lt_two_nsmul [DecidableEq (RatFunc ℚ)] {P : mainCurve.toAffine.Point}
    (h4 : (4 : ℕ) • P ≠ 0) :
    mainHeight ((4 : ℕ) • P) < mainHeight ((2 : ℕ) • ((4 : ℕ) • P)) := by
  set Y' := (4 : ℕ) • P
  have hnot_tor : Y' ∉ mainTorsionFinset := not_mem_torsion_of_four_nsmul_ne_zero h4
  obtain ⟨x, y, h, hY'_eq⟩ := WeierstrassCurve.Affine.Point.exists_eq_some_of_ne_zero h4
  have hfx : mainCurve.toAffine.f.eval x ≠ 0 := by
    intro h0
    have hy0 : y = 0 := mainCurve.toAffine.y_eq_zero_of_eval_f_eq_zero h.1 h0
    have hprod : (x - mainRoot1) * (x - mainRoot2) * (x - mainRoot3) = 0 := by
      simpa [mainCurve_f_eq_prod] using h0
    rcases mul_eq_zero.mp hprod with h12 | h3
    · rcases mul_eq_zero.mp h12 with h1 | h2
      · have hx1 : x = mainRoot1 := sub_eq_zero.mp h1
        exact hnot_tor (by simp [hY'_eq, hx1, hy0, mainPointNegTwoR2_def])
      · have hx2 : x = mainRoot2 := sub_eq_zero.mp h2
        exact hnot_tor (by simp [hY'_eq, hx2, hy0, mainPointTwoR2_def])
    · have hx3 : x = mainRoot3 := sub_eq_zero.mp h3
      exact hnot_tor (by simp [hY'_eq, hx3, hy0, mainPointR4Add1_def])
  have hy_ne : y ≠ 0 := mainCurve.toAffine.y_ne_zero_of_eval_f_ne_zero h.1 hfx
  have h2_ex : ∃ Z : mainCurve.toAffine.Point,
      WeierstrassCurve.Affine.Point.some x y h = (2 : ℕ) • Z :=
    ⟨(2 : ℕ) • P, by rw [← hY'_eq, ← mul_smul]; rfl⟩
  obtain ⟨he1, he2, he3⟩ := eval_f_roots
  obtain ⟨A, B, D, hD_mon, hAD, hx_eq, hy_eq, hB2⟩ := ratFunc_point_denom_structure h.1
  have hB_ne : B ≠ 0 := fun hB0 ↦ hy_ne (by rw [hy_eq, hB0, map_zero, zero_div])
  have hD_ne : algebraMap ℚ[X] (RatFunc ℚ) D ≠ 0 := RatFunc.algebraMap_ne_zero hD_mon.ne_zero
  have hD2_eq : algebraMap ℚ[X] (RatFunc ℚ) (D ^ 2) =
      (algebraMap ℚ[X] (RatFunc ℚ) D) ^ 2 := map_pow _ D 2
  have hD3_eq : algebraMap ℚ[X] (RatFunc ℚ) (D ^ 3) =
      (algebraMap ℚ[X] (RatFunc ℚ) D) ^ 3 := map_pow _ D 3
  set F₁ := A + 2 * X ^ 2 * D ^ 2
  set F₂ := A - 2 * X ^ 2 * D ^ 2
  set F₃ := A - (X ^ 4 + 1) * D ^ 2
  have hx_e1 : x - mainRoot1 =
      algebraMap ℚ[X] (RatFunc ℚ) F₁ / (algebraMap ℚ[X] (RatFunc ℚ) D) ^ 2 := by
    rw [hx_eq, hD2_eq, div_sub' (pow_ne_zero 2 hD_ne)]
    congr 1
    simp only [F₁, mainRoot1_def, map_add, map_mul, map_pow, map_ofNat, RatFunc.algebraMap_X]; ring
  have hx_e2 : x - mainRoot2 =
      algebraMap ℚ[X] (RatFunc ℚ) F₂ / (algebraMap ℚ[X] (RatFunc ℚ) D) ^ 2 := by
    rw [hx_eq, hD2_eq, div_sub' (pow_ne_zero 2 hD_ne)]
    congr 1
    simp only [F₂, mainRoot2_def, map_sub, map_mul, map_pow, map_ofNat, RatFunc.algebraMap_X]
    ring
  have hx_e3 : x - mainRoot3 =
      algebraMap ℚ[X] (RatFunc ℚ) F₃ / (algebraMap ℚ[X] (RatFunc ℚ) D) ^ 2 := by
    rw [hx_eq, hD2_eq, div_sub' (pow_ne_zero 2 hD_ne)]
    congr 1
    simp only [F₃, mainRoot3_def, map_sub, map_add, map_mul, map_pow, map_one,
      RatFunc.algebraMap_X]
    ring
  have hsq_mul : ∀ {F : ℚ[X]},
      IsSquare (algebraMap ℚ[X] (RatFunc ℚ) F / (algebraMap ℚ[X] (RatFunc ℚ) D) ^ 2) →
      ∃ U : ℚ[X], F = U ^ 2 := by
    intro F ⟨w, hw⟩
    refine poly_isSquare_of_ratFunc_isSquare ⟨w * algebraMap ℚ[X] (RatFunc ℚ) D, ?_⟩
    have hdiv := (div_eq_iff (pow_ne_zero 2 hD_ne)).mp hw
    linear_combination hdiv
  obtain ⟨U₁, hF1_U⟩ := hsq_mul (hx_e1 ▸ two_nsmul_isSquare_sub_root h he1 h2_ex)
  obtain ⟨U₂, hF2_U⟩ := hsq_mul (hx_e2 ▸ two_nsmul_isSquare_sub_root h he2 h2_ex)
  obtain ⟨U₃, hF3_U⟩ := hsq_mul (hx_e3 ▸ two_nsmul_isSquare_sub_root h he3 h2_ex)
  change B ^ 2 = F₁ * F₂ * F₃ at hB2
  have hF123_ne : F₁ * F₂ * F₃ ≠ 0 := hB2 ▸ pow_ne_zero 2 hB_ne
  have hU₁_ne : U₁ ≠ 0 := fun h0 ↦ left_ne_zero_of_mul (left_ne_zero_of_mul hF123_ne)
    (by rw [hF1_U, h0, zero_pow two_ne_zero])
  have hU₂_ne : U₂ ≠ 0 := fun h0 ↦ right_ne_zero_of_mul (left_ne_zero_of_mul hF123_ne)
    (by rw [hF2_U, h0, zero_pow two_ne_zero])
  have hU₃_ne : U₃ ≠ 0 := fun h0 ↦ right_ne_zero_of_mul hF123_ne
    (by rw [hF3_U, h0, zero_pow two_ne_zero])
  have hF3D : IsCoprime F₃ D := by
    have : F₃ = A + D * (-(X ^ 4 + 1) * D) := by dsimp [F₃]; ring
    rw [this]; exact hAD.add_mul_left_left _
  have hU3D : IsCoprime U₃ D := IsCoprime.of_mul_left_left (by rwa [← sq, ← hF3_U])
  have hF3D2 : IsCoprime (U₃ ^ 2) (D ^ 2) := hU3D.pow
  have hnum_Y' : (x - mainRoot3).num = U₃ ^ 2 ∧ (x - mainRoot3).denom = D ^ 2 :=
    (RatFunc.num_eq_and_denom_eq_iff_eq_div hF3D2 (hD_mon.pow 2)).mpr
      (by rw [hx_e3, hF3_U, hD2_eq])
  set h₀ := max U₃.natDegree (2 + D.natDegree)
  have hheight_Y' : mainHeight Y' = 2 * h₀ := by
    simp only [mainHeight, hY'_eq, WeierstrassCurve.Affine.Point.xCoord_some, hnum_Y'.1, hnum_Y'.2,
      Polynomial.natDegree_pow, h₀]
    omega
  have hdiff12 : U₁ ^ 2 - U₂ ^ 2 = 4 * X ^ 2 * D ^ 2 := by
    rw [← hF1_U, ← hF2_U]; dsimp [F₁, F₂]; ring
  have hdiff13 : U₁ ^ 2 - U₃ ^ 2 = (X ^ 2 + 1) ^ 2 * D ^ 2 := by
    rw [← hF1_U, ← hF3_U]; dsimp [F₁, F₃]; ring
  have hD_deg_ge1 : 1 ≤ D.natDegree := denom_deg_pos_of_three_squares hD_mon hU₃_ne hdiff12 hdiff13
  have hh0_ge3 : 3 ≤ h₀ := le_trans (by omega) (le_max_right _ _)
  -- Compute ((2 : ℕ) • Y').xCoord - mainRoot3 = (Q / R) ^ 2
  have hy_not_neg : y ≠ mainCurve.toAffine.negY x y := by
    rw [WeierstrassCurve.Affine.negY_of_isCharNeTwoNF]
    exact fun he ↦ hy_ne (CharZero.eq_neg_self_iff.mp he)
  have hx2_coord : ((2 : ℕ) • Y').xCoord =
      mainCurve.toAffine.addX x x (mainCurve.toAffine.slope x x y y) := by
    rw [hY'_eq, two_nsmul, WeierstrassCurve.Affine.Point.add_self_of_Y_ne hy_not_neg,
      WeierstrassCurve.Affine.Point.xCoord_some]
  have hsl : mainCurve.toAffine.slope x x y y =
      (3 * x ^ 2 + 2 * mainCurve.a₂ * x + mainCurve.a₄) / (2 * y) := by
    rw [WeierstrassCurve.Affine.slope_of_Y_ne rfl hy_not_neg,
      WeierstrassCurve.Affine.negY_of_isCharNeTwoNF]
    simp only [mainCurve_def, mainCurveOver_a₁, mainCurveOver_a₂, mainCurveOver_a₄]
    congr 1 <;> ring
  have h2y_ne : (2 : RatFunc ℚ) * y ≠ 0 := mul_ne_zero two_ne_zero hy_ne
  have heq_aff : y ^ 2 = (x - mainRoot1) * (x - mainRoot2) * (x - mainRoot3) :=
    (mainCurve_nonsingular_iff x y).mp h
  have hx2_id : ((2 : ℕ) • Y').xCoord - mainRoot3 =
      ((x - mainRoot3) ^ 2 - ((RatFunc.X : RatFunc ℚ) ^ 4 - 1) ^ 2) ^ 2 / (2 * y) ^ 2 := by
    rw [hx2_coord, hsl, WeierstrassCurve.Affine.addX]
    simp only [mainCurve_def, mainCurveOver_a₁, mainCurveOver_a₂, mainCurveOver_a₄,
      mainRoot1_def, mainRoot2_def, mainRoot3_def, zero_mul, add_zero] at heq_aff ⊢
    rw [eq_div_iff (pow_ne_zero 2 h2y_ne)]
    set num_sl : RatFunc ℚ :=
      3 * x ^ 2 + 2 * -((RatFunc.X : RatFunc ℚ) ^ 4 + 1) * x + -4 * (RatFunc.X : RatFunc ℚ) ^ 4
    have hmul_sl : (num_sl / (2 * y)) ^ 2 * (2 * y) ^ 2 = num_sl ^ 2 := by
      rw [div_pow, div_mul_cancel₀ _ (pow_ne_zero 2 h2y_ne)]
    have hdistrib : (num_sl / (2 * y)) ^ 2 - -((RatFunc.X : RatFunc ℚ) ^ 4 + 1) - x - x -
        ((RatFunc.X : RatFunc ℚ) ^ 4 + 1) = (num_sl / (2 * y)) ^ 2 - 2 * x := by ring
    rw [hdistrib, sub_mul, hmul_sl]
    dsimp [num_sl]
    linear_combination -8 * x * heq_aff
  set Q : ℚ[X] := U₃ ^ 4 - (X ^ 4 - 1) ^ 2 * D ^ 4
  set R : ℚ[X] := 2 * B * D
  have hR_ne : R ≠ 0 := mul_ne_zero (mul_ne_zero (by norm_num) hB_ne) hD_mon.ne_zero
  have hQ_ne : Q ≠ 0 := by
    intro hQ0
    have hfacQ : (F₃ - (X ^ 4 - 1) * D ^ 2) * (F₃ + (X ^ 4 - 1) * D ^ 2) = 0 := by
      rw [hF3_U]; linear_combination hQ0
    rcases mul_eq_zero.mp hfacQ with hpos | hneg
    · have hx_val : x = 2 * (RatFunc.X : RatFunc ℚ) ^ 4 := by
        have hF3_eq : F₃ = (X ^ 4 - 1) * D ^ 2 := sub_eq_zero.mp hpos
        have hsub : x - mainRoot3 = (RatFunc.X : RatFunc ℚ) ^ 4 - 1 := by
          rw [hx_e3, hF3_eq, map_mul, map_pow, mul_div_cancel_right₀ _ (pow_ne_zero 2 hD_ne)]
          simp [RatFunc.algebraMap_X]
        rw [mainRoot3_def] at hsub
        linear_combination hsub
      rw [hx_val] at heq_aff
      have hy_sq : y ^ 2 =
          (2 * (RatFunc.X : RatFunc ℚ) ^ 2 * ((RatFunc.X : RatFunc ℚ) ^ 4 - 1)) ^ 2 := by
        rw [heq_aff]; simp only [mainRoot1_def, mainRoot2_def, mainRoot3_def]; ring
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hy_sq with hy_p | hy_n
      · exact hnot_tor (by simp [hY'_eq, hx_val, hy_p, mainPointTwoR4Pos_def])
      · exact hnot_tor (by simp [hY'_eq, hx_val, hy_n, mainPointTwoR4Neg_def])
    · have hx_val : x = 2 := by
        have hF3_eq : F₃ = -((X ^ 4 - 1) * D ^ 2) := eq_neg_of_add_eq_zero_left hneg
        have hsub : x - mainRoot3 = -((RatFunc.X : RatFunc ℚ) ^ 4 - 1) := by
          rw [hx_e3, hF3_eq, map_neg, map_mul, map_pow, neg_div,
            mul_div_cancel_right₀ _ (pow_ne_zero 2 hD_ne)]
          simp [RatFunc.algebraMap_X]
        rw [mainRoot3_def] at hsub
        linear_combination hsub
      rw [hx_val] at heq_aff
      have hy_sq : y ^ 2 = (2 * ((RatFunc.X : RatFunc ℚ) ^ 4 - 1)) ^ 2 := by
        rw [heq_aff]; simp only [mainRoot1_def, mainRoot2_def, mainRoot3_def]; ring
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hy_sq with hy_p | hy_n
      · exact hnot_tor (by simp [hY'_eq, hx_val, hy_p, mainPointTwoPos_def])
      · exact hnot_tor (by simp [hY'_eq, hx_val, hy_n, mainPointTwoNeg_def])
  set w : RatFunc ℚ := algebraMap ℚ[X] (RatFunc ℚ) Q / algebraMap ℚ[X] (RatFunc ℚ) R
  have hx2_eq_w2 : ((2 : ℕ) • Y').xCoord - mainRoot3 = w ^ 2 := by
    rw [hx2_id, hx_e3, hF3_U, map_pow, hy_eq, hD3_eq]
    have hR_rf : algebraMap ℚ[X] (RatFunc ℚ) R ≠ 0 := RatFunc.algebraMap_ne_zero hR_ne
    have hQ_map : algebraMap ℚ[X] (RatFunc ℚ) Q =
        (algebraMap ℚ[X] (RatFunc ℚ) U₃) ^ 4 -
          ((RatFunc.X : RatFunc ℚ) ^ 4 - 1) ^ 2 * (algebraMap ℚ[X] (RatFunc ℚ) D) ^ 4 := by
      simp [Q, RatFunc.algebraMap_X]
    have hR_map : algebraMap ℚ[X] (RatFunc ℚ) R =
        2 * algebraMap ℚ[X] (RatFunc ℚ) B * algebraMap ℚ[X] (RatFunc ℚ) D := by
      dsimp [R]; rw [map_mul, map_mul, map_ofNat]
    dsimp only [w]
    rw [hQ_map, hR_map]
    field
  set Q₀ := w.num
  set R₀ := w.denom
  have hR0_mon : R₀.Monic := RatFunc.monic_denom w
  have hQR0 : IsCoprime Q₀ R₀ := RatFunc.isCoprime_num_denom w
  have hw_div : w = algebraMap ℚ[X] (RatFunc ℚ) Q₀ / algebraMap ℚ[X] (RatFunc ℚ) R₀ :=
    (RatFunc.num_div_denom w).symm
  have hnum_2Y' : (((2 : ℕ) • Y').xCoord - mainRoot3).num = Q₀ ^ 2 ∧
      (((2 : ℕ) • Y').xCoord - mainRoot3).denom = R₀ ^ 2 :=
    (RatFunc.num_eq_and_denom_eq_iff_eq_div hQR0.pow (hR0_mon.pow 2)).mpr
      (by rw [hx2_eq_w2, hw_div, div_pow, map_pow, map_pow])
  have hheight_2Y' : mainHeight ((2 : ℕ) • Y') = 2 * max Q₀.natDegree (2 + R₀.natDegree) := by
    simp only [mainHeight, hnum_2Y'.1, hnum_2Y'.2, Polynomial.natDegree_pow]
    omega
  have hcross : Q₀ * R = Q * R₀ := (RatFunc.num_mul_eq_mul_denom_iff hR_ne).mpr rfl
  have hR0_dvd_R : R₀ ∣ R :=
    hQR0.symm.dvd_of_dvd_mul_left ⟨Q, by linear_combination hcross⟩
  obtain ⟨G₀, hR_G⟩ := hR0_dvd_R
  have hG0_ne : G₀ ≠ 0 := fun h0 ↦ hR_ne (by rw [hR_G, h0, mul_zero])
  have hQ_G : Q = Q₀ * G₀ := mul_left_cancel₀ hR0_mon.ne_zero
    (by linear_combination -hcross + Q₀ * hR_G)
  have hQ0_ne : Q₀ ≠ 0 := fun h0 ↦ hQ_ne (by rw [hQ_G, h0, zero_mul])
  -- Bound G₀.natDegree ≤ 8
  set p₁ : ℚ[X] := X - 1
  set p₂ : ℚ[X] := X + 1
  set p₃ : ℚ[X] := X ^ 2 + 1
  have hp1_mon : p₁.Monic := by dsimp [p₁]; monicity!
  have hp2_mon : p₂.Monic := by dsimp [p₂]; monicity!
  have hp3_mon : p₃.Monic := by dsimp [p₃]; monicity!
  have hp1_i : Irreducible p₁ :=
    Polynomial.irreducible_of_degree_eq_one (by dsimp [p₁]; compute_degree!)
  have hp2_i : Irreducible p₂ :=
    Polynomial.irreducible_of_degree_eq_one (by dsimp [p₂]; compute_degree!)
  have hp3_i : Irreducible p₃ := by
    have hdeg : p₃.natDegree = 2 := by dsimp [p₃]; compute_degree!
    refine ⟨fun hu ↦ by linarith [Polynomial.natDegree_eq_zero_of_isUnit hu], ?_⟩
    intro a b hab
    have ha0 : a ≠ 0 := left_ne_zero_of_mul (hab ▸ hp3_mon.ne_zero)
    have hb0 : b ≠ 0 := right_ne_zero_of_mul (hab ▸ hp3_mon.ne_zero)
    have hsum : a.natDegree + b.natDegree = 2 := by
      rw [← Polynomial.natDegree_mul ha0 hb0, ← hab, hdeg]
    by_cases ha_deg : a.natDegree = 0
    · have hc := Polynomial.eq_C_of_natDegree_eq_zero ha_deg
      rw [hc] at ha0 ⊢; exact Or.inl (unitCRat (C_ne_zero.mp ha0)).isUnit
    · by_cases hb_deg : b.natDegree = 0
      · have hc := Polynomial.eq_C_of_natDegree_eq_zero hb_deg
        rw [hc] at hb0 ⊢; exact Or.inr (unitCRat (C_ne_zero.mp hb0)).isUnit
      · exfalso
        have ha1 : a.natDegree = 1 := by omega
        obtain ⟨c, d, ha_eq⟩ := Polynomial.exists_eq_X_add_C_of_natDegree_le_one (le_of_eq ha1)
        have hc0 : c ≠ 0 := fun hc ↦ by
          rw [ha_eq, hc, map_zero, zero_mul, zero_add, natDegree_C] at ha1
          exact zero_ne_one ha1
        have hev := congrArg (eval (-d / c)) hab
        simp only [p₃, ha_eq, eval_mul, eval_add, eval_pow, eval_X, eval_C, eval_one] at hev
        rw [mul_div_cancel₀ _ hc0, neg_add_cancel, zero_mul] at hev
        nlinarith [sq_nonneg (-d / c)]
  have hX4_fac : (X ^ 4 - 1 : ℚ[X]) = p₁ * p₂ * p₃ := by dsimp [p₁, p₂, p₃]; ring
  have hG0_fac : ∀ q : ℚ[X], q.Monic → Irreducible q → q ∣ G₀ → q = p₁ ∨ q = p₂ ∨ q = p₃ := by
    intro q hq_m hq_i hqG
    have hqQ : q ∣ Q := hqG.trans ⟨Q₀, by rw [hQ_G, mul_comm]⟩
    have hqR : q ∣ R := hqG.trans ⟨R₀, by rw [hR_G, mul_comm]⟩
    have hqR2 : q ∣ 4 * (F₁ * F₂) * U₃ ^ 2 * D ^ 2 := by
      have hR2 : R ^ 2 = 4 * (F₁ * F₂) * U₃ ^ 2 * D ^ 2 := by
        dsimp [R]; rw [mul_pow, mul_pow, hB2, hF3_U]; ring
      rw [← hR2]; exact hqR.trans ⟨R, sq R⟩
    have hq_not_D : ¬ q ∣ D := by
      intro hqD
      have hqU3_4 : q ∣ U₃ ^ 4 := by
        have hU4 : U₃ ^ 4 = Q + (X ^ 4 - 1) ^ 2 * D ^ 4 := by dsimp [Q]; ring
        rw [hU4]
        exact dvd_add hqQ (hqD.trans ⟨(X ^ 4 - 1) ^ 2 * D ^ 3, by ring⟩)
      have hqU3 : q ∣ U₃ := hq_i.prime.dvd_of_dvd_pow hqU3_4
      exact hq_i.not_isUnit (hU3D.isUnit_of_dvd' hqU3 hqD)
    have hqX4 : q ∣ X ^ 4 - 1 := by
      rcases hq_i.prime.dvd_or_dvd hqR2 with h123 | hD2
      · rcases hq_i.prime.dvd_or_dvd h123 with h4_12 | hU3_2
        · rcases hq_i.prime.dvd_or_dvd h4_12 with h4c | hF12
          · exfalso
            exact hq_i.not_isUnit (isUnit_of_dvd_unit h4c
              (unitCRat (by norm_num : (4 : ℚ) ≠ 0)).isUnit)
          · -- q ∣ F₁ * F₂ and q ∣ Q -> q ∣ -8 * X^4 * (X^4 - 1)^2 * D^6
            have hres : 8 * X ^ 4 * (X ^ 4 - 1) ^ 2 * D ^ 6 =
                ((X ^ 4 + 1) * F₃ - (X ^ 4 - 1) ^ 2 * D ^ 2) * (F₁ * F₂ - Q) -
                2 * D ^ 2 * (X ^ 4 + 1) ^ 2 * Q := by
              have hF1_3 : F₁ = U₃ ^ 2 + (X ^ 2 + 1) ^ 2 * D ^ 2 := by
                rw [← hF3_U]; dsimp [F₁, F₃]; ring
              have hF2_3 : F₂ = U₃ ^ 2 + (X ^ 2 - 1) ^ 2 * D ^ 2 := by
                rw [← hF3_U]; dsimp [F₂, F₃]; ring
              dsimp [Q]; rw [hF1_3, hF2_3, hF3_U]; ring
            have hqd_res : q ∣ 8 * X ^ 4 * (X ^ 4 - 1) ^ 2 * D ^ 6 := by
              rw [hres]
              exact dvd_sub (dvd_mul_of_dvd_right (dvd_sub hF12 hqQ) _)
                (dvd_mul_of_dvd_right hqQ _)
            rcases hq_i.prime.dvd_or_dvd hqd_res with h8X | hD6
            · rcases hq_i.prime.dvd_or_dvd h8X with h8X4 | hX4_2
              · rcases hq_i.prime.dvd_or_dvd h8X4 with h8c | hX4
                · exfalso
                  exact hq_i.not_isUnit (isUnit_of_dvd_unit h8c
                    (unitCRat (by norm_num : (8 : ℚ) ≠ 0)).isUnit)
                · exfalso
                  have hq_X : q = X := eq_of_monic_of_associated hq_m monic_X
                    (hq_i.associated_of_dvd irreducible_X (hq_i.prime.dvd_of_dvd_pow hX4))
                  rw [hq_X] at hF12
                  obtain ⟨k0, hk0⟩ := hF12
                  have hev0 := congrArg (eval (0 : ℚ)) hk0
                  have hF1_0 : F₁.eval 0 = U₃.eval 0 ^ 2 + D.eval 0 ^ 2 := by
                    have h := congrArg (eval (0 : ℚ)) (show F₁ = F₃ + (X ^ 2 + 1) ^ 2 * D ^ 2 by
                      dsimp [F₁, F₃]; ring)
                    rw [hF3_U] at h; simpa using h
                  have hF2_0 : F₂.eval 0 = U₃.eval 0 ^ 2 + D.eval 0 ^ 2 := by
                    have h := congrArg (eval (0 : ℚ)) (show F₂ = F₃ + (X ^ 2 - 1) ^ 2 * D ^ 2 by
                      dsimp [F₂, F₃]; ring)
                    rw [hF3_U] at h; simpa using h
                  simp only [eval_mul, eval_X, zero_mul, hF1_0, hF2_0] at hev0
                  have hsum0 : U₃.eval 0 ^ 2 + D.eval 0 ^ 2 = 0 :=
                    sq_eq_zero_iff.mp (by nlinarith)
                  have hU0 : U₃.eval 0 = 0 := by
                    nlinarith [sq_nonneg (U₃.eval 0), sq_nonneg (D.eval 0)]
                  have hD0 : D.eval 0 = 0 := by
                    nlinarith [sq_nonneg (U₃.eval 0), sq_nonneg (D.eval 0)]
                  exact irreducible_X.not_isUnit (hU3D.isUnit_of_dvd'
                    (by simpa using dvd_iff_isRoot.mpr hU0)
                    (by simpa using dvd_iff_isRoot.mpr hD0))
              · exact hq_i.prime.dvd_of_dvd_pow hX4_2
            · exact False.elim (hq_not_D (hq_i.prime.dvd_of_dvd_pow hD6))
        · have hqU3 : q ∣ U₃ := hq_i.prime.dvd_of_dvd_pow hU3_2
          have hq_diff : q ∣ (X ^ 4 - 1) ^ 2 * D ^ 4 := by
            have hd : (X ^ 4 - 1) ^ 2 * D ^ 4 = U₃ ^ 4 - Q := by dsimp [Q]; ring
            rw [hd]; exact dvd_sub (hqU3.trans ⟨U₃ ^ 3, by ring⟩) hqQ
          rcases hq_i.prime.dvd_or_dvd hq_diff with hX4_2 | hD4
          · exact hq_i.prime.dvd_of_dvd_pow hX4_2
          · exact False.elim (hq_not_D (hq_i.prime.dvd_of_dvd_pow hD4))
      · exact False.elim (hq_not_D (hq_i.prime.dvd_of_dvd_pow hD2))
    rw [hX4_fac] at hqX4
    rcases hq_i.prime.dvd_or_dvd hqX4 with hp12 | hp3d
    · rcases hq_i.prime.dvd_or_dvd hp12 with hp1d | hp2d
      · exact Or.inl (eq_of_monic_of_associated hq_m hp1_mon (hq_i.associated_of_dvd hp1_i hp1d))
      · exact Or.inr (Or.inl (eq_of_monic_of_associated hq_m hp2_mon
          (hq_i.associated_of_dvd hp2_i hp2d)))
    · exact Or.inr (Or.inr (eq_of_monic_of_associated hq_m hp3_mon
        (hq_i.associated_of_dvd hp3_i hp3d)))
  have hnot_cube : ∀ {p r : ℚ[X]}, Irreducible p → IsCoprime p r →
      (X ^ 4 - 1 : ℚ[X]) = p * r → ¬ p ^ 3 ∣ G₀ := by
    intro p r hp_i hpr hfac_pr hp3G
    have hp3Q : p ^ 3 ∣ Q := hp3G.trans ⟨Q₀, by rw [hQ_G, mul_comm]⟩
    have hpQ : p ∣ Q := (dvd_pow_self p (by omega : 3 ≠ 0)).trans hp3Q
    have hpU4 : p ∣ U₃ ^ 4 := by
      have hU4 : U₃ ^ 4 = Q + p ^ 2 * r ^ 2 * D ^ 4 := by
        dsimp [Q]; rw [hfac_pr]; ring
      rw [hU4]
      exact dvd_add hpQ ⟨p * r ^ 2 * D ^ 4, by ring⟩
    have hpU : p ∣ U₃ := hp_i.prime.dvd_of_dvd_pow hpU4
    have hp_not_D : ¬ p ∣ D := fun hpD ↦ hp_i.not_isUnit (hU3D.isUnit_of_dvd' hpU hpD)
    have hp3_rhs : p ^ 3 ∣ p ^ 2 * (r ^ 2 * D ^ 4) := by
      have hrhs : p ^ 2 * (r ^ 2 * D ^ 4) = U₃ ^ 4 - Q := by
        dsimp [Q]; rw [hfac_pr]; ring
      rw [hrhs]
      exact dvd_sub (pow_dvd_pow_of_dvd hpU 3 |>.trans ⟨U₃, by ring⟩) hp3Q
    have hp_rD : p ∣ r ^ 2 * D ^ 4 :=
      (mul_dvd_mul_iff_left (pow_ne_zero 2 hp_i.ne_zero)).mp
        (by simpa [pow_succ] using hp3_rhs)
    rcases hp_i.prime.dvd_or_dvd hp_rD with hpr2 | hpD4
    · exact hp_i.not_isUnit (hpr.isUnit_of_dvd' dvd_rfl (hp_i.prime.dvd_of_dvd_pow hpr2))
    · exact hp_not_D (hp_i.prime.dvd_of_dvd_pow hpD4)
  have h2c : C (1 / 2 : ℚ) + C (1 / 2 : ℚ) = 1 := by rw [← C_add]; norm_num
  have hc12 : IsCoprime p₁ p₂ :=
    ⟨-C (1 / 2 : ℚ), C (1 / 2 : ℚ), by dsimp [p₁, p₂]; linear_combination h2c⟩
  have hc13 : IsCoprime p₁ p₃ :=
    ⟨-C (1 / 2 : ℚ) * (X + 1), C (1 / 2 : ℚ), by dsimp [p₁, p₃]; linear_combination h2c⟩
  have hc23 : IsCoprime p₂ p₃ :=
    ⟨-C (1 / 2 : ℚ) * (X - 1), C (1 / 2 : ℚ), by dsimp [p₂, p₃]; linear_combination h2c⟩
  have hcop_p1 : IsCoprime p₁ (p₂ * p₃) := hc12.mul_right hc13
  have hcop_p2 : IsCoprime p₂ (p₁ * p₃) := hc12.symm.mul_right hc23
  have hcop_p3 : IsCoprime p₃ (p₁ * p₂) := hc13.symm.mul_right hc23.symm
  have hG0_dvd : G₀ ∣ p₁ ^ 2 * p₂ ^ 2 * p₃ ^ 2 :=
    dvd_prod_pow_three hG0_ne hG0_fac 2 2 2
      (hnot_cube hp1_i hcop_p1 (by rw [hX4_fac]; ring))
      (hnot_cube hp2_i hcop_p2 (by rw [hX4_fac]; ring))
      (hnot_cube hp3_i hcop_p3 (by rw [hX4_fac]; ring))
  have hG0_deg_le8 : G₀.natDegree ≤ 8 := by
    have hprod_eq : p₁ ^ 2 * p₂ ^ 2 * p₃ ^ 2 = (X ^ 4 - 1) ^ 2 := by rw [hX4_fac]; ring
    rw [hprod_eq] at hG0_dvd
    have hmon8 : ((X ^ 4 - 1) ^ 2 : ℚ[X]).Monic := (by monicity! : (X ^ 4 - 1 : ℚ[X]).Monic).pow 2
    have hdeg8 : ((X ^ 4 - 1) ^ 2 : ℚ[X]).natDegree = 8 := by compute_degree!
    exact (Polynomial.natDegree_le_of_dvd hG0_dvd hmon8.ne_zero).trans (le_of_eq hdeg8)
  -- Compute max Q.natDegree (2 + R.natDegree) = 4 * h₀
  have hU3_2_lc : 0 < (U₃ ^ 2 : ℚ[X]).leadingCoeff := by
    rw [leadingCoeff_pow]; exact sq_pos_of_ne_zero (leadingCoeff_ne_zero.mpr hU₃_ne)
  have hX2p1_mon : ((X ^ 2 + 1) ^ 2 * D ^ 2 : ℚ[X]).Monic := (hp3_mon.pow 2).mul (hD_mon.pow 2)
  have hX2m1_mon : ((X ^ 2 - 1) ^ 2 * D ^ 2 : ℚ[X]).Monic :=
    ((by monicity! : (X ^ 2 - 1 : ℚ[X]).Monic).pow 2).mul (hD_mon.pow 2)
  have hdeg_X2p1 : ((X ^ 2 + 1) ^ 2 * D ^ 2 : ℚ[X]).natDegree = 4 + 2 * D.natDegree := by
    rw [Polynomial.natDegree_mul (hp3_mon.pow 2).ne_zero (hD_mon.pow 2).ne_zero,
      Polynomial.natDegree_pow, Polynomial.natDegree_pow]
    have hd : (X ^ 2 + 1 : ℚ[X]).natDegree = 2 := by compute_degree!
    rw [hd]
  have hdeg_X2m1 : ((X ^ 2 - 1) ^ 2 * D ^ 2 : ℚ[X]).natDegree = 4 + 2 * D.natDegree := by
    rw [Polynomial.natDegree_mul ((by monicity! : (X ^ 2 - 1 : ℚ[X]).Monic).pow 2).ne_zero
      (hD_mon.pow 2).ne_zero, Polynomial.natDegree_pow, Polynomial.natDegree_pow]
    have hd : (X ^ 2 - 1 : ℚ[X]).natDegree = 2 := by compute_degree!
    rw [hd]
  have hF1_deg : F₁.natDegree = 2 * h₀ := by
    have hF1_sum : F₁ = U₃ ^ 2 + (X ^ 2 + 1) ^ 2 * D ^ 2 := by
      rw [← hF3_U]; dsimp [F₁, F₃]; ring
    rw [hF1_sum, poly_natDegree_add_of_pos_lc hU3_2_lc (by rw [hX2p1_mon.leadingCoeff]; norm_num),
      Polynomial.natDegree_pow, hdeg_X2p1]
    dsimp [h₀]; omega
  have hF2_deg : F₂.natDegree = 2 * h₀ := by
    have hF2_sum : F₂ = U₃ ^ 2 + (X ^ 2 - 1) ^ 2 * D ^ 2 := by
      rw [← hF3_U]; dsimp [F₂, F₃]; ring
    rw [hF2_sum, poly_natDegree_add_of_pos_lc hU3_2_lc (by rw [hX2m1_mon.leadingCoeff]; norm_num),
      Polynomial.natDegree_pow, hdeg_X2m1]
    dsimp [h₀]; omega
  have hB_deg : B.natDegree = 2 * h₀ + U₃.natDegree := by
    have hB2_deg := congrArg Polynomial.natDegree hB2
    rw [Polynomial.natDegree_pow, Polynomial.natDegree_mul (left_ne_zero_of_mul hF123_ne)
      (right_ne_zero_of_mul hF123_ne), Polynomial.natDegree_mul
      (left_ne_zero_of_mul (left_ne_zero_of_mul hF123_ne))
      (right_ne_zero_of_mul (left_ne_zero_of_mul hF123_ne)), hF1_deg, hF2_deg, hF3_U,
      Polynomial.natDegree_pow] at hB2_deg
    omega
  have hR_deg : R.natDegree = 2 * h₀ + U₃.natDegree + D.natDegree := by
    have hR_c : R = C 2 * (B * D) := by dsimp [R]; simp only [C_ofNat]; ring
    rw [hR_c, Polynomial.natDegree_C_mul (by norm_num), Polynomial.natDegree_mul hB_ne
      hD_mon.ne_zero, hB_deg]
  have hX4D4_deg : ((X ^ 4 - 1) ^ 2 * D ^ 4 : ℚ[X]).natDegree = 8 + 4 * D.natDegree := by
    rw [Polynomial.natDegree_mul ((by monicity! : (X ^ 4 - 1 : ℚ[X]).Monic).pow 2).ne_zero
      (hD_mon.pow 4).ne_zero, Polynomial.natDegree_pow, Polynomial.natDegree_pow]
    have hd : (X ^ 4 - 1 : ℚ[X]).natDegree = 4 := by compute_degree!
    rw [hd]
  have hmax_QR : max Q.natDegree (2 + R.natDegree) = 4 * h₀ := by
    have hQ_sub : Q = U₃ ^ 4 + (-((X ^ 4 - 1) ^ 2 * D ^ 4)) := by dsimp [Q]; ring
    rcases lt_trichotomy U₃.natDegree (2 + D.natDegree) with hlt | heq | hgt
    · have hQ_d : Q.natDegree = 8 + 4 * D.natDegree := by
        rw [hQ_sub, Polynomial.natDegree_add_eq_right_of_natDegree_lt, Polynomial.natDegree_neg,
          hX4D4_deg]
        rw [Polynomial.natDegree_neg, Polynomial.natDegree_pow, hX4D4_deg]; omega
      rw [hQ_d, hR_deg]; dsimp [h₀]; omega
    · have hQ_le : Q.natDegree ≤ 4 * h₀ := by
        refine (Polynomial.natDegree_sub_le _ _).trans ?_
        rw [Polynomial.natDegree_pow, hX4D4_deg]; dsimp [h₀]; omega
      have hR_eq : 2 + R.natDegree = 4 * h₀ := by rw [hR_deg]; dsimp [h₀]; omega
      omega
    · have hQ_d : Q.natDegree = 4 * U₃.natDegree := by
        rw [hQ_sub, Polynomial.natDegree_add_eq_left_of_natDegree_lt, Polynomial.natDegree_pow]
        rw [Polynomial.natDegree_neg, Polynomial.natDegree_pow, hX4D4_deg]; omega
      rw [hQ_d, hR_deg]; dsimp [h₀]; omega
  have hQ_split : Q.natDegree = Q₀.natDegree + G₀.natDegree := by
    rw [hQ_G, Polynomial.natDegree_mul hQ0_ne hG0_ne]
  have hR_split : R.natDegree = R₀.natDegree + G₀.natDegree := by
    rw [hR_G, Polynomial.natDegree_mul hR0_mon.ne_zero hG0_ne]
  rw [hheight_Y', hheight_2Y']
  omega

/-- Every point $P \in E_r(\mathbb{Q}(r))$ is killed by multiplication by $4$. -/
theorem mainCurve_four_nsmul_eq_zero [DecidableEq (RatFunc ℚ)]
    (P : mainCurve.toAffine.Point) : (4 : ℕ) • P = 0 := by
  classical
  by_contra hne
  have hex : ∃ n : ℕ, ∃ Q : mainCurve.toAffine.Point,
      (4 : ℕ) • Q ≠ 0 ∧ mainHeight ((4 : ℕ) • Q) = n :=
    ⟨mainHeight ((4 : ℕ) • P), P, hne, rfl⟩
  set n₀ := Nat.find hex
  obtain ⟨Q₀, hQ0_ne, hQ0_h⟩ := Nat.find_spec hex
  obtain ⟨Y', ⟨Q₁, hQ1_eq⟩, hY'_double⟩ := exists_double_in_four_range ⟨Q₀, rfl⟩
  subst hQ1_eq
  have hQ1_ne : (4 : ℕ) • Q₁ ≠ 0 := fun h0 ↦ hQ0_ne (by rw [hY'_double, h0, smul_zero])
  have hlt := mainHeight_lt_two_nsmul hQ1_ne
  rw [← hY'_double, hQ0_h] at hlt
  exact Nat.find_min hex hlt ⟨Q₁, hQ1_ne, rfl⟩

/-! ### Proposition 2: Full Mordell--Weil group, torsion structure, and rank $0$ -/

/-- **Proposition 2 (Point set)** (lines 248--258): The Mordell--Weil group $E_r(\mathbb{Q}(r))$
consists of the exact $8$ points in `mainTorsionFinset`. -/
theorem mainCurve_points_eq_finset (P : mainCurve.toAffine.Point) :
    P ∈ mainTorsionFinset := by
  classical
  obtain ⟨T, hT, Q, hPQ⟩ := mainCurve_exists_coset_two_nsmul P
  obtain ⟨S, hS, R, hQR⟩ := mainCurve_exists_coset_two_nsmul Q
  have hP_sum : P = T + (2 : ℕ) • S := by
    rw [hPQ, hQR, nsmul_add, ← mul_smul, show 2 * 2 = 4 from rfl, mainCurve_four_nsmul_eq_zero R,
      add_zero]
  have hT_rng : T ∈ Set.range mainTorsionHom := by rwa [range_mainTorsionHom_eq_finset]
  have hS_rng : S ∈ Set.range mainTorsionHom := by rwa [range_mainTorsionHom_eq_finset]
  obtain ⟨gT, rfl⟩ := hT_rng
  obtain ⟨gS, rfl⟩ := hS_rng
  have hP_rng : P ∈ Set.range mainTorsionHom := by
    refine ⟨gT + (2 : ℕ) • gS, ?_⟩
    rw [map_add, map_nsmul, hP_sum]
  rwa [← Finset.mem_coe, ← range_mainTorsionHom_eq_finset]

/-- `mainTorsionHom` is surjective onto $E_r(\mathbb{Q}(r))$. -/
theorem mainTorsionHom_surjective [DecidableEq (RatFunc ℚ)] :
    Function.Surjective mainTorsionHom := fun P ↦ by
  have hP : P ∈ (mainTorsionFinset : Set mainCurve.toAffine.Point) := mainCurve_points_eq_finset P
  rwa [← range_mainTorsionHom_eq_finset] at hP

/-- **Proposition 2 (Group isomorphism)**:
$E_r(\mathbb{Q}(r)) \simeq+ \mathbb{Z}/2\mathbb{Z} \times \mathbb{Z}/4\mathbb{Z}$. -/
noncomputable def mainCurvePointsEquiv [DecidableEq (RatFunc ℚ)] :
    (ZMod 2 × ZMod 4) ≃+ mainCurve.toAffine.Point :=
  AddEquiv.ofBijective mainTorsionHom ⟨mainTorsionHom_injective, mainTorsionHom_surjective⟩

/-- **Proposition 2 (Torsion subgroup)**: Every $\mathbb{Q}(r)$-rational point on $E_r$ is torsion:
`AddCommGroup.torsion mainCurve.toAffine.Point = ⊤`. -/
theorem mainCurve_torsion_eq_top [DecidableEq (RatFunc ℚ)] :
    AddCommGroup.torsion mainCurve.toAffine.Point = ⊤ := by
  rw [eq_top_iff]
  intro P _
  rw [AddCommGroup.mem_torsion, isOfFinAddOrder_iff_nsmul_eq_zero]
  exact ⟨4, by omega, mainCurve_four_nsmul_eq_zero P⟩

/-- **Proposition 2 (Torsion isomorphism)**:
$E_r(\mathbb{Q}(r))_{\mathrm{tors}} \simeq+
\mathbb{Z}/2\mathbb{Z} \times \mathbb{Z}/4\mathbb{Z}$. -/
noncomputable def mainCurveTorsionEquiv [DecidableEq (RatFunc ℚ)] :
    AddCommGroup.torsion mainCurve.toAffine.Point ≃+ (ZMod 2 × ZMod 4) :=
  (AddSubgroup.topEquiv.symm.trans (AddEquiv.addSubgroupCongr mainCurve_torsion_eq_top.symm)).symm
    |>.trans mainCurvePointsEquiv.symm

/-- `mainCurve.toAffine.Point` is a finite group of cardinality $8$. -/
instance mainCurve_finite : Finite mainCurve.toAffine.Point := by
  classical
  exact Finite.of_surjective mainTorsionHom mainTorsionHom_surjective

/-- **Proposition 2 (Mordell--Weil rank $0$ as $\mathbb{Z}$-module rank)**:
$\mathrm{rank}_{\mathbb{Z}}\, E_r(\mathbb{Q}(r)) = 0$. -/
theorem mainCurve_rank_eq_zero [DecidableEq (RatFunc ℚ)] :
    Module.rank ℤ mainCurve.toAffine.Point = 0 :=
  rank_eq_zero_iff.mpr fun P ↦ ⟨(4 : ℤ), by norm_num, by
    rw [show (4 : ℤ) = ((4 : ℕ) : ℤ) by rfl, natCast_zsmul]
    exact mainCurve_four_nsmul_eq_zero P⟩

/-- **Proposition 2 (Mordell--Weil rank $0$ as `Module.finrank`)**:
$\mathrm{finrank}_{\mathbb{Z}}\, E_r(\mathbb{Q}(r)) = 0$. -/
theorem mainCurve_finrank_eq_zero [DecidableEq (RatFunc ℚ)] :
    Module.finrank ℤ mainCurve.toAffine.Point = 0 := by
  refine Module.finrank_eq_zero_of_not_faithfulSMul fun hf ↦ ?_
  have h40 : (4 : ℤ) = 0 := hf.eq_of_smul_eq_smul fun P : mainCurve.toAffine.Point ↦ by
    rw [zero_smul, show (4 : ℤ) = ((4 : ℕ) : ℤ) by rfl, natCast_zsmul]
    exact mainCurve_four_nsmul_eq_zero P
  norm_num at h40

/-- **Proposition 2 (Mordell--Weil free rank $0$)**:
`AddCommGroup.freeRank mainCurve.toAffine.Point = 0`. -/
theorem mainCurve_freeRank_eq_zero [DecidableEq (RatFunc ℚ)] :
    AddCommGroup.freeRank mainCurve.toAffine.Point = 0 :=
  AddCommGroup.freeRank_eq_zero_of_finite

end Papers.arxiv_2604_17018

end
