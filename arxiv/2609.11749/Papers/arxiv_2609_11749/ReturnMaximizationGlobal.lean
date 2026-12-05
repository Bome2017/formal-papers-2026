module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Deniz Akkaya, Emre Can Yayla, Buse Şen,
   Mustafa Ç. Pınar, "Sparsity Regularized and Robust Mean Variance Portfolio Selection Under
   Ellipsoidal Uncertainty", arXiv:2609.11749, https://arxiv.org/abs/2609.11749. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Topology.Semicontinuity.Basic
public import Papers.arxiv_2609_11749.ReturnMaximizationSubproblem
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Data.Fintype.Powerset

/-!
# Global Minimizers of `(𝒫²)`: Bounds, Existence, and Penalty Thresholds

This module formalizes Section 4.3 (`Global Minimizers of (P2)`, lines 660–732) of *Sparsity
Regularized and Robust Mean Variance Portfolio Selection Under Ellipsoidal Uncertainty*
(`arXiv:2609.11749`) under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2609_11749.IsGlobalMinP2`: global minimizer predicate for `(𝒫²)` over `𝒴`.
* `Papers.arxiv_2609_11749.globalMin_ne_zero_P2`,
  `Papers.arxiv_2609_11749.globalMin_matNorm_eq_P2`,
  `Papers.arxiv_2609_11749.globalMin_linfty_bound_P2`: Remark 11 (lines 662–664), proving
  `x̂ ≠ 0`, active risk constraint `‖x̂‖_D = T`, and box bound `‖x̂‖_∞ ≤ T / √(s_N(D))`.
* `Papers.arxiv_2609_11749.globalMin_component_lower_bound_P2`: Theorem 3 (`\label{thm:globup2}`,
  lines 666–672), proving the positive lower bound on every nonzero entry `i ∈ σ(x̂)`.
* `Papers.arxiv_2609_11749.isCompact_feasibleSetP2`,
  `Papers.arxiv_2609_11749.objP2_lowerSemicontinuous`,
  `Papers.arxiv_2609_11749.exists_globalMin_P2`: Lemma 6 (lines 715–717) and Theorem 4
  (lines 721–727), establishing compactness of `𝒴`, lower semicontinuity of `𝒢_β`, and
  existence of global minimizers.
* `Papers.arxiv_2609_11749.exists_penalty_threshold_P2`,
  `Papers.arxiv_2609_11749.card_nonzero_localMins_le_P2`: Section 4.3 (line 731), establishing
  sufficiently large sparsity penalties `β > β_k` and the `2^N - 1` bound on nonzero local
  minimizers.

## Source correspondence

* Section 4.3 (lines 660–732) of `main.tex`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_11749

open Matrix Finset Filter
open scoped Topology

section GlobalBoundsP2

variable {N : ℕ}

private lemma objP2_eq (D : Matrix (Fin N) (Fin N) ℝ) (rC : ℝ) (rHat : Fin N → ℝ)
    (γ β : ℝ) (x : Fin N → ℝ) :
    objP2 D rC rHat γ β x =
      γ * matNorm D x - dotProduct (excessReturn rHat rC) x + β * l0Norm x := rfl

private lemma sharpeRatio_eq (D : Matrix (Fin N) (Fin N) ℝ) (rC : ℝ) (rHat : Fin N → ℝ) :
    sharpeRatio D rC rHat = matNorm D⁻¹ (excessReturn rHat rC) := rfl

private lemma isLocalMinOn_of_isGlobalMinP2 {D : Matrix (Fin N) (Fin N) ℝ} {rC : ℝ}
    {rHat : Fin N → ℝ} {γ β T : ℝ} {xHat : Fin N → ℝ}
    (hxHat : ∀ x ∈ feasibleSetP2 D T, objP2 D rC rHat γ β xHat ≤ objP2 D rC rHat γ β x) :
    IsLocalMinOn (objP2 D rC rHat γ β) (feasibleSetP2 D T) xHat :=
  eventually_nhdsWithin_of_forall fun z hz ↦ hxHat z hz

/-- Predicate asserting that `xHat` is a global minimizer of `(𝒫²)` over `𝒴`. -/
def IsGlobalMinP2 (D : Matrix (Fin N) (Fin N) ℝ) (rC : ℝ) (rHat : Fin N → ℝ)
    (γ β T : ℝ) (xHat : Fin N → ℝ) : Prop :=
  xHat ∈ feasibleSetP2 D T ∧
    ∀ x ∈ feasibleSetP2 D T, objP2 D rC rHat γ β xHat ≤ objP2 D rC rHat γ β x

@[simp]
lemma isGlobalMinP2_iff {D : Matrix (Fin N) (Fin N) ℝ} {rC : ℝ} {rHat : Fin N → ℝ}
    {γ β T : ℝ} {xHat : Fin N → ℝ} :
    IsGlobalMinP2 D rC rHat γ β T xHat ↔
      xHat ∈ feasibleSetP2 D T ∧
        ∀ x ∈ feasibleSetP2 D T, objP2 D rC rHat γ β xHat ≤ objP2 D rC rHat γ β x :=
  Iff.rfl

/-- Under `ReturnMaxRiskAssumption` and `β > 0`, no global minimizer of `(𝒫²)` is the zero
portfolio. -/
theorem globalMin_ne_zero_P2 [NeZero N] {D : Matrix (Fin N) (Fin N) ℝ} (hD : D.PosDef)
    {rC : ℝ} {rHat : Fin N → ℝ} {γ β T : ℝ} (hβ : 0 < β)
    (hrisk : ReturnMaxRiskAssumption D rC rHat γ β T) {xHat : Fin N → ℝ}
    (hxHat : IsGlobalMinP2 D rC rHat γ β T xHat) :
    xHat ≠ 0 := by
  intro hzero
  obtain ⟨x₀, hx₀_feas, hx₀_neg⟩ := exists_neg_objP2 hD hβ hrisk
  have hle := hxHat.2 x₀ hx₀_feas
  rw [hzero, objP2_zero] at hle
  linarith

/-- Every global minimizer `x̂` of `(𝒫²)` satisfies the active risk budget `‖x̂‖_D = T`. -/
theorem globalMin_matNorm_eq_P2 [NeZero N] {D : Matrix (Fin N) (Fin N) ℝ} (hD : D.PosDef)
    {rC : ℝ} {rHat : Fin N → ℝ} {γ β T : ℝ} (hβ : 0 < β)
    (hrisk : ReturnMaxRiskAssumption D rC rHat γ β T) {xHat : Fin N → ℝ}
    (hxHat : IsGlobalMinP2 D rC rHat γ β T xHat) :
    matNorm D xHat = T := by
  have hx_ne : xHat ≠ 0 := globalMin_ne_zero_P2 hD hβ hrisk hxHat
  have hT : 0 < T := hrisk.T_pos hD hβ
  have hloc : IsLocalMinOn (objP2 D rC rHat γ β) (feasibleSetP2 D T) xHat :=
    isLocalMinOn_of_isGlobalMinP2 hxHat.2
  have heq : xHat = piPadded D rC rHat T (support xHat) :=
    nonzero_localMin_eq_piPadded_support hD hrisk.1 hβ hT hxHat.1 hx_ne hloc
  have hω : (support xHat).Nonempty := support_nonempty_iff.mpr hx_ne
  rw [heq, piPadded_def, matNorm_zeroPad, piSubproblem_constraint_active hD hrisk.1 hω hT]

/-- Every global minimizer `x̂` of `(𝒫²)` satisfies `‖x̂‖_∞ ≤ T / √(s_N(D))`. -/
theorem globalMin_linfty_bound_P2 [NeZero N] {D : Matrix (Fin N) (Fin N) ℝ} (hD : D.PosDef)
    {rC : ℝ} {rHat : Fin N → ℝ} {γ β T : ℝ} (hβ : 0 < β)
    (hrisk : ReturnMaxRiskAssumption D rC rHat γ β T) {xHat : Fin N → ℝ}
    (hxHat : IsGlobalMinP2 D rC rHat γ β T xHat) :
    ‖xHat‖ ≤ T / Real.sqrt (minSingVal hD) := by
  have hs_pos : 0 < minSingVal hD := minSingVal_pos hD
  have hsqrt_pos : 0 < Real.sqrt (minSingVal hD) := Real.sqrt_pos.mpr hs_pos
  have hT_pos : 0 < T := hrisk.T_pos hD hβ
  have hnorm_eq : matNorm D xHat = T := globalMin_matNorm_eq_P2 hD hβ hrisk hxHat
  have h1 : minSingVal hD * ‖xHat‖ ^ 2 ≤ minSingVal hD * (∑ i : Fin N, (xHat i) ^ 2) :=
    mul_le_mul_of_nonneg_left (sq_norm_le_l2Sq xHat) hs_pos.le
  have h2 : minSingVal hD * (∑ i : Fin N, (xHat i) ^ 2) ≤ dotProduct xHat (D *ᵥ xHat) :=
    minSingVal_mul_l2Sq_le_dotProduct hD xHat
  have h3 : dotProduct xHat (D *ᵥ xHat) = T ^ 2 := by
    rw [← matNorm_sq hD xHat, hnorm_eq]
  have hsq : ‖xHat‖ ^ 2 ≤ (T / Real.sqrt (minSingVal hD)) ^ 2 := by
    rw [div_pow, Real.sq_sqrt hs_pos.le, le_div_iff₀ hs_pos]
    nlinarith
  have hrhs_nn : 0 ≤ T / Real.sqrt (minSingVal hD) := div_nonneg hT_pos.le hsqrt_pos.le
  nlinarith [norm_nonneg xHat]

/-- For `β > 0` and any global minimizer `x̂` of `(𝒫²)`, every active coordinate `i ∈ σ(x̂)`
satisfies `|x̂[i]| ≥ min { β / (|𝔯[i]| + H √(D[i,i])), T / √(D[i,i]) }`. -/
theorem globalMin_component_lower_bound_P2 [NeZero N] {D : Matrix (Fin N) (Fin N) ℝ} (hD : D.PosDef)
    {rC : ℝ} {rHat : Fin N → ℝ} {γ β T : ℝ} (hβ : 0 < β)
    (hrisk : ReturnMaxRiskAssumption D rC rHat γ β T) {xHat : Fin N → ℝ}
    (hxHat : IsGlobalMinP2 D rC rHat γ β T xHat) {i : Fin N} (hi : i ∈ support xHat) :
    min (β / (|excessReturn rHat rC i| + sharpeRatio D rC rHat * Real.sqrt (D i i)))
      (T / Real.sqrt (D i i)) ≤ |xHat i| := by
  have hT : 0 < T := hrisk.T_pos hD hβ
  have hfeas : FeasibilityAssumption D rC rHat γ := hrisk.1
  have hγ : 0 < γ := hfeas.gamma_pos
  have hdiag : 0 < D i i := hD.diag_pos
  have hsqrt_d : 0 < Real.sqrt (D i i) := Real.sqrt_pos.mpr hdiag
  have hnorm_xHat : matNorm D xHat = T := globalMin_matNorm_eq_P2 hD hβ hrisk hxHat
  have hH_gt_γ : γ < sharpeRatio D rC rHat :=
    lt_of_lt_of_le (hfeas.2 i)
      (le_trans (subproblemSharpeRatio_ge_entry hD rC rHat (Finset.mem_singleton_self i))
        (subproblemSharpeRatio_le_sharpeRatio hD rC rHat {i}))
  have hH_pos : 0 < sharpeRatio D rC rHat := lt_trans hγ hH_gt_γ
  let den : ℝ := |excessReturn rHat rC i| + sharpeRatio D rC rHat * Real.sqrt (D i i)
  have hden_pos : 0 < den := by
    have h1 : 0 ≤ |excessReturn rHat rC i| := abs_nonneg _
    have h2 : 0 < sharpeRatio D rC rHat * Real.sqrt (D i i) := mul_pos hH_pos hsqrt_d
    dsimp only [den]; linarith
  have hcard_pos : 1 ≤ (support xHat).card := Finset.one_le_card.mpr ⟨i, hi⟩
  rcases Nat.eq_or_lt_of_le hcard_pos with hcard1 | hcard2
  · have hsupp_eq : support xHat = {i} := by
      obtain ⟨j, hj⟩ := Finset.card_eq_one.mp hcard1.symm
      rw [hj] at hi ⊢
      rw [Finset.mem_singleton.mp hi]
    have hx_single : xHat = xHat i • Pi.single i 1 := by
      ext j
      classical
      by_cases hji : j = i
      · subst hji; simp
      · have hj_not : j ∉ support xHat := by rw [hsupp_eq]; simp [hji]
        have hxj0 : xHat j = 0 := by
          by_contra hne; exact hj_not (mem_support_iff.mpr hne)
        simp [hji, hxj0]
    have hT_eq : T = |xHat i| * Real.sqrt (D i i) := by
      have hnorm_single : matNorm D xHat = |xHat i| * Real.sqrt (D i i) := by
        conv_lhs => rw [hx_single, matNorm_smul, matNorm_single]
      rw [← hnorm_xHat, hnorm_single]
    have hcomp_eq : |xHat i| = T / Real.sqrt (D i i) := by
      rw [eq_div_iff hsqrt_d.ne', hT_eq]
    exact le_trans (min_le_right _ _) hcomp_eq.ge
  · let g : Fin N → ℝ := xHat - xHat i • Pi.single i 1
    have hx_decomp : xHat = g + xHat i • Pi.single i 1 := (sub_add_cancel xHat _).symm
    have hsupp_g : support g = (support xHat).erase i := by
      ext j
      classical
      simp only [mem_support_iff, g, Pi.sub_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul,
        Finset.mem_erase]
      by_cases hji : j = i
      · subst hji; simp
      · simp [hji]
    have hl0_g : l0Norm g = l0Norm xHat - 1 := by
      rw [l0Norm_def, l0Norm_def, hsupp_g, Finset.card_erase_of_mem hi,
        Nat.cast_sub hcard_pos, Nat.cast_one]
    have hdot_xHat : dotProduct (excessReturn rHat rC) xHat =
        dotProduct (excessReturn rHat rC) g + excessReturn rHat rC i * xHat i := by
      have hsingle : dotProduct (excessReturn rHat rC) (xHat i • Pi.single i 1) =
          excessReturn rHat rC i * xHat i := by
        classical
        simp [dotProduct, Pi.single_apply, mul_comm]
      calc
        dotProduct (excessReturn rHat rC) xHat
          = dotProduct (excessReturn rHat rC) (g + xHat i • Pi.single i 1) := by
              rw [← hx_decomp]
        _ = dotProduct (excessReturn rHat rC) g +
              dotProduct (excessReturn rHat rC) (xHat i • Pi.single i 1) :=
              dotProduct_add _ _ _
        _ = dotProduct (excessReturn rHat rC) g + excessReturn rHat rC i * xHat i := by
              rw [hsingle]
    have hbound_den : β ≤ den * |xHat i| := by
      by_cases hg_le : matNorm D g ≤ T
      · have hg_feas : g ∈ feasibleSetP2 D T := mem_feasibleSetP2_iff.mpr hg_le
        have hmin := hxHat.2 g hg_feas
        rw [objP2_eq, objP2_eq, hnorm_xHat, hdot_xHat, hl0_g] at hmin
        have hgam_le : γ * matNorm D g ≤ γ * T := mul_le_mul_of_nonneg_left hg_le hγ.le
        have hbeta_le : β ≤ excessReturn rHat rC i * xHat i := by linarith
        have habs_le : excessReturn rHat rC i * xHat i ≤ |excessReturn rHat rC i| * |xHat i| := by
          rw [← abs_mul]; exact le_abs_self _
        have hden_ge : |excessReturn rHat rC i| ≤ den := by
          have h2 : 0 ≤ sharpeRatio D rC rHat * Real.sqrt (D i i) :=
            mul_nonneg hH_pos.le hsqrt_d.le
          dsimp only [den]; linarith
        nlinarith [abs_nonneg (xHat i)]
      · push Not at hg_le
        have hg_pos : 0 < matNorm D g := lt_trans hT hg_le
        let c : ℝ := T / matNorm D g
        have hc_pos : 0 < c := div_pos hT hg_pos
        let uHat : Fin N → ℝ := c • g
        have hu_norm : matNorm D uHat = T := by
          dsimp only [uHat, c]
          rw [matNorm_smul, abs_of_pos (div_pos hT hg_pos), div_mul_cancel₀ _ hg_pos.ne']
        have hu_feas : uHat ∈ feasibleSetP2 D T := mem_feasibleSetP2_iff.mpr hu_norm.le
        have hsupp_u : support uHat = support g := by
          ext j
          simp only [mem_support_iff, uHat, Pi.smul_apply, smul_eq_mul, mul_ne_zero_iff,
            and_iff_right_iff_imp]
          intro _; exact hc_pos.ne'
        have hl0_u : l0Norm uHat = l0Norm xHat - 1 := by
          rw [l0Norm_def, hsupp_u, ← l0Norm_def, hl0_g]
        have hmin := hxHat.2 uHat hu_feas
        rw [objP2_eq, objP2_eq, hnorm_xHat, hu_norm, hdot_xHat, hl0_u] at hmin
        have hdot_u : dotProduct (excessReturn rHat rC) uHat =
            c * dotProduct (excessReturn rHat rC) g := by
          simp only [uHat, dotProduct_smul, smul_eq_mul]
        rw [hdot_u] at hmin
        have hbeta_le : β ≤ excessReturn rHat rC i * xHat i +
            (1 - c) * dotProduct (excessReturn rHat rC) g := by linarith
        have h1c_pos : 0 < 1 - c := by
          dsimp only [c]
          rw [sub_pos, div_lt_one hg_pos]
          exact hg_le
        have hcs : dotProduct (excessReturn rHat rC) g ≤
            sharpeRatio D rC rHat * matNorm D g := by
          have h1 := (abs_le.mp (abs_dotProduct_le_matNorm_inv_mul_matNorm hD
            (excessReturn rHat rC) g)).2
          rwa [← sharpeRatio_eq] at h1
        have h1c_mul : (1 - c) * dotProduct (excessReturn rHat rC) g ≤
            sharpeRatio D rC rHat * (matNorm D g - T) := by
          have h1 : (1 - c) * dotProduct (excessReturn rHat rC) g ≤
              (1 - c) * (sharpeRatio D rC rHat * matNorm D g) :=
            mul_le_mul_of_nonneg_left hcs h1c_pos.le
          have h2 : (1 - c) * (sharpeRatio D rC rHat * matNorm D g) =
              sharpeRatio D rC rHat * (matNorm D g - T) := by
            dsimp only [c]
            field_simp [hg_pos.ne']
          linarith
        have htri : matNorm D g ≤ T + |xHat i| * Real.sqrt (D i i) := by
          calc
            matNorm D g ≤ matNorm D xHat + matNorm D (xHat i • Pi.single i 1) :=
              matNorm_sub_le hD xHat (xHat i • Pi.single i 1)
            _ = T + |xHat i| * Real.sqrt (D i i) := by
              rw [hnorm_xHat, matNorm_smul, matNorm_single]
        have habs_term : excessReturn rHat rC i * xHat i ≤
            |excessReturn rHat rC i| * |xHat i| := by
          rw [← abs_mul]; exact le_abs_self _
        have hH_term : sharpeRatio D rC rHat * (matNorm D g - T) ≤
            (sharpeRatio D rC rHat * Real.sqrt (D i i)) * |xHat i| := by
          nlinarith [hH_pos]
        dsimp only [den]
        linarith
    have hdiv_le : β / den ≤ |xHat i| := (div_le_iff₀ hden_pos).mpr (by linarith)
    exact le_trans (min_le_left _ _) hdiv_le

end GlobalBoundsP2

section ExistenceAndThresholdsP2

variable {N : ℕ}

private lemma objP2_eq' (D : Matrix (Fin N) (Fin N) ℝ) (rC : ℝ) (rHat : Fin N → ℝ)
    (γ β : ℝ) (x : Fin N → ℝ) :
    objP2 D rC rHat γ β x =
      γ * matNorm D x - dotProduct (excessReturn rHat rC) x + β * l0Norm x := rfl

private lemma sharpeRatio_eq' (D : Matrix (Fin N) (Fin N) ℝ) (rC : ℝ) (rHat : Fin N → ℝ) :
    sharpeRatio D rC rHat = matNorm D⁻¹ (excessReturn rHat rC) := rfl

private lemma continuous_sum_fin {ι : Type*} (s : Finset ι) {f : ι → (Fin N → ℝ) → ℝ}
    (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous fun x : Fin N → ℝ ↦ ∑ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    have h1 : Continuous (f a) := hf a (Finset.mem_insert_self a s)
    have h2 : Continuous fun x : Fin N → ℝ ↦ ∑ i ∈ s, f i x :=
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    simp only [Finset.sum_insert ha]
    exact h1.add h2

private lemma continuous_quadForm (D : Matrix (Fin N) (Fin N) ℝ) :
    Continuous fun x : Fin N → ℝ ↦ dotProduct x (D *ᵥ x) := by
  simp only [dotProduct, mulVec]
  refine continuous_sum_fin Finset.univ fun i _ ↦ ?_
  refine (continuous_apply i).mul ?_
  refine continuous_sum_fin Finset.univ fun j _ ↦ ?_
  exact continuous_const.mul (continuous_apply j)

private lemma continuous_matNorm (D : Matrix (Fin N) (Fin N) ℝ) :
    Continuous fun x : Fin N → ℝ ↦ matNorm D x :=
  (continuous_quadForm D).sqrt

private lemma l0Norm_lowerSemicontinuous : LowerSemicontinuous (l0Norm (N := N)) := by
  intro x y hy
  by_cases hne : (support x).Nonempty
  · let r : ℝ := (support x).inf' hne fun i ↦ |x i|
    have hr_pos : 0 < r := by
      rw [Finset.lt_inf'_iff]
      intro i hi
      exact abs_pos.mpr (mem_support_iff.mp hi)
    refine Filter.eventually_of_mem (Metric.ball_mem_nhds x hr_pos) fun x' hx' ↦ ?_
    rw [Metric.mem_ball, dist_eq_norm] at hx'
    have hsub : support x ⊆ support x' := by
      intro i hi_mem
      have hri : r ≤ |x i| := Finset.inf'_le _ hi_mem
      have hdiff : |x' i - x i| < |x i| :=
        lt_of_le_of_lt (norm_le_pi_norm (x' - x) i) (lt_of_lt_of_le hx' hri)
      rw [mem_support_iff]
      intro hx'i
      rw [hx'i, zero_sub, abs_neg] at hdiff
      exact lt_irrefl _ hdiff
    have hle : l0Norm x ≤ l0Norm x' := by
      rw [l0Norm_def, l0Norm_def]
      exact Nat.cast_le.mpr (Finset.card_le_card hsub)
    exact lt_of_lt_of_le hy hle
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    have hl0 : l0Norm x = 0 := by simp [l0Norm_def, hne]
    rw [hl0] at hy
    exact Filter.Eventually.of_forall fun x' ↦ lt_of_lt_of_le hy (l0Norm_nonneg x')

/-- The variance-budget feasible set `𝒴 = {x ∈ ℝ^N : ‖x‖_D ≤ T}` is compact for any
positive-definite covariance matrix `D`. -/
theorem isCompact_feasibleSetP2 [NeZero N] {D : Matrix (Fin N) (Fin N) ℝ} (hD : D.PosDef)
    (T : ℝ) :
    IsCompact (feasibleSetP2 D T) := by
  refine Metric.isCompact_of_isClosed_isBounded ?_ ?_
  · exact isClosed_Iic.preimage (continuous_matNorm D)
  · have hs_pos : 0 < minSingVal hD := minSingVal_pos hD
    have hsqrt_pos : 0 < Real.sqrt (minSingVal hD) := Real.sqrt_pos.mpr hs_pos
    let R : ℝ := max T 0 / Real.sqrt (minSingVal hD)
    refine Metric.isBounded_closedBall (x := (0 : Fin N → ℝ)) (r := R) |>.subset ?_
    intro x hx
    rw [Metric.mem_closedBall, dist_zero_right]
    have hx_le : matNorm D x ≤ max T 0 := le_trans (mem_feasibleSetP2_iff.mp hx) (le_max_left T 0)
    have h1 : minSingVal hD * ‖x‖ ^ 2 ≤ minSingVal hD * (∑ i : Fin N, (x i) ^ 2) :=
      mul_le_mul_of_nonneg_left (sq_norm_le_l2Sq x) hs_pos.le
    have h2 : minSingVal hD * (∑ i : Fin N, (x i) ^ 2) ≤ dotProduct x (D *ᵥ x) :=
      minSingVal_mul_l2Sq_le_dotProduct hD x
    have h3 : dotProduct x (D *ᵥ x) ≤ (max T 0) ^ 2 := by
      rw [← matNorm_sq hD x]
      nlinarith [matNorm_nonneg D x]
    have hsq : ‖x‖ ^ 2 ≤ R ^ 2 := by
      dsimp only [R]
      rw [div_pow, Real.sq_sqrt hs_pos.le, le_div_iff₀ hs_pos]
      nlinarith
    have hR_nn : 0 ≤ R := div_nonneg (le_max_right T 0) hsqrt_pos.le
    nlinarith [norm_nonneg x]

/-- Lower semicontinuity of the return-maximization objective `𝒢_β` for `β ≥ 0` on `ℝ^N`. -/
theorem objP2_lowerSemicontinuous (D : Matrix (Fin N) (Fin N) ℝ)
    (rC : ℝ) (rHat : Fin N → ℝ) (γ : ℝ) {β : ℝ} (hβ : 0 ≤ β) :
    LowerSemicontinuous (objP2 D rC rHat γ β) := by
  have hlin : Continuous fun x : Fin N → ℝ ↦ dotProduct (excessReturn rHat rC) x := by
    simp only [dotProduct]
    refine continuous_sum_fin Finset.univ fun i _ ↦ ?_
    exact continuous_const.mul (continuous_apply i)
  have hcont_lsc : LowerSemicontinuous fun x : Fin N → ℝ ↦
      γ * matNorm D x - dotProduct (excessReturn rHat rC) x :=
    ((continuous_const.mul (continuous_matNorm D)).sub hlin).lowerSemicontinuous
  have hpen_lsc : LowerSemicontinuous fun x : Fin N → ℝ ↦ β * l0Norm x := by
    rcases eq_or_lt_of_le hβ with rfl | hβ_pos
    · simpa using (continuous_const (y := (0 : ℝ))).lowerSemicontinuous
    · intro x y hy
      have hy' : y / β < l0Norm x := (div_lt_iff₀' hβ_pos).mpr hy
      filter_upwards [l0Norm_lowerSemicontinuous x (y / β) hy'] with x' hx'
      exact (div_lt_iff₀' hβ_pos).mp hx'
  have hsum : LowerSemicontinuous fun x : Fin N → ℝ ↦
      (γ * matNorm D x - dotProduct (excessReturn rHat rC) x) + β * l0Norm x :=
    hcont_lsc.add hpen_lsc
  have heq : objP2 D rC rHat γ β = fun x : Fin N → ℝ ↦
      (γ * matNorm D x - dotProduct (excessReturn rHat rC) x) + β * l0Norm x :=
    funext (objP2_eq' D rC rHat γ β)
  rw [heq]
  exact hsum

/-- Existence of global minimizers of `(𝒫²)` over `𝒴` for any `T ≥ 0`, `β ≥ 0`, and positive
definite `D`. -/
theorem exists_globalMin_P2 [NeZero N] {D : Matrix (Fin N) (Fin N) ℝ} (hD : D.PosDef)
    (rC : ℝ) (rHat : Fin N → ℝ) (γ : ℝ) {β T : ℝ} (hT : 0 ≤ T) (hβ : 0 ≤ β) :
    ∃ xHat : Fin N → ℝ, IsGlobalMinP2 D rC rHat γ β T xHat := by
  have hne : (feasibleSetP2 D T).Nonempty := ⟨0, by simp [mem_feasibleSetP2_iff, hT]⟩
  have hcomp : IsCompact (feasibleSetP2 D T) := isCompact_feasibleSetP2 hD T
  have hlsc : LowerSemicontinuousOn (objP2 D rC rHat γ β) (feasibleSetP2 D T) :=
    (objP2_lowerSemicontinuous D rC rHat γ hβ).lowerSemicontinuousOn _
  obtain ⟨xHat, hxHat_mem, hxHat_min⟩ := hlsc.exists_isMinOn hne hcomp
  exact ⟨xHat, hxHat_mem, fun x hx ↦ hxHat_min hx⟩

/-- For every `1 ≤ k ≤ N - 1`, there exists `β_k > 0` such that whenever `β > β_k`, every global
minimizer `x̂` of `(𝒫²)` satisfies `‖x̂‖₀ ≤ k`. -/
theorem exists_penalty_threshold_P2 [NeZero N] {D : Matrix (Fin N) (Fin N) ℝ} (hD : D.PosDef)
    {rC : ℝ} {rHat : Fin N → ℝ} {γ T : ℝ} (hfeas : FeasibilityAssumption D rC rHat γ)
    (hT : 0 < T) {k : ℕ} (hk1 : 1 ≤ k) (_hkN : k ≤ N - 1) :
    ∃ β_k > 0, ∀ {β : ℝ}, β_k < β → ∀ {xHat : Fin N → ℝ},
      IsGlobalMinP2 D rC rHat γ β T xHat → l0Norm xHat ≤ (k : ℝ) := by
  let x₀ := piPadded D rC rHat T ({0} : Finset (Fin N))
  have hx₀_mem : x₀ ∈ feasibleSetP2 D T :=
    (piPadded_mem_feasibleSetP2_inter_supportSubspace hD hfeas
      (Finset.singleton_nonempty (0 : Fin N)) hT).1
  have hl0_x₀ : l0Norm x₀ ≤ (k : ℝ) := by
    rw [l0Norm_def]
    have hsub : support x₀ ⊆ ({0} : Finset (Fin N)) :=
      support_piPadded_subset D rC rHat T ({0} : Finset (Fin N))
    have hcard : (support x₀).card ≤ k :=
      (Finset.card_le_card hsub).trans (by simpa using hk1)
    exact Nat.cast_le.mpr hcard
  let f₀ : (Fin N → ℝ) → ℝ := fun x ↦ γ * matNorm D x - dotProduct (excessReturn rHat rC) x
  let β_k : ℝ := max (f₀ x₀ + sharpeRatio D rC rHat * T) 0 + 1
  have hβ_k_pos : 0 < β_k := by
    dsimp only [β_k]
    linarith [le_max_right (f₀ x₀ + sharpeRatio D rC rHat * T) 0]
  refine ⟨β_k, hβ_k_pos, fun {β} hβ {xHat} hxHat ↦ ?_⟩
  by_contra hgt
  push Not at hgt
  have hβ_pos : 0 < β := lt_trans hβ_k_pos hβ
  have hcard_gt : k < (support xHat).card := by
    rw [l0Norm_def] at hgt
    exact_mod_cast hgt
  have hl0_ge : (k : ℝ) + 1 ≤ l0Norm xHat := by
    rw [l0Norm_def]
    have hcast : ((k + 1 : ℕ) : ℝ) ≤ ((support xHat).card : ℝ) :=
      Nat.cast_le.mpr hcard_gt
    simpa [Nat.cast_add] using hcast
  have hf₀_low : -(sharpeRatio D rC rHat * T) ≤ f₀ xHat := by
    have h1 : 0 ≤ γ * matNorm D xHat :=
      mul_nonneg hfeas.gamma_pos.le (matNorm_nonneg D xHat)
    have h2 : dotProduct (excessReturn rHat rC) xHat ≤
        sharpeRatio D rC rHat * matNorm D xHat := by
      have hcs := (abs_le.mp (abs_dotProduct_le_matNorm_inv_mul_matNorm hD
        (excessReturn rHat rC) xHat)).2
      rwa [← sharpeRatio_eq'] at hcs
    have h3 : sharpeRatio D rC rHat * matNorm D xHat ≤ sharpeRatio D rC rHat * T :=
      mul_le_mul_of_nonneg_left (mem_feasibleSetP2_iff.mp hxHat.1) (matNorm_nonneg _ _)
    dsimp only [f₀]
    linarith
  have hobj_xHat : -(sharpeRatio D rC rHat * T) + β * ((k : ℝ) + 1) ≤
      objP2 D rC rHat γ β xHat := by
    rw [objP2_eq']
    change -(sharpeRatio D rC rHat * T) + β * ((k : ℝ) + 1) ≤ f₀ xHat + β * l0Norm xHat
    nlinarith
  have hobj_x₀ : objP2 D rC rHat γ β x₀ < -(sharpeRatio D rC rHat * T) + β * ((k : ℝ) + 1) := by
    rw [objP2_eq']
    have h1 : f₀ x₀ + sharpeRatio D rC rHat * T < β := by
      have hmax := le_max_left (f₀ x₀ + sharpeRatio D rC rHat * T) 0
      dsimp only [β_k] at hβ
      linarith
    have h2 : β * l0Norm x₀ ≤ β * (k : ℝ) :=
      mul_le_mul_of_nonneg_left hl0_x₀ hβ_pos.le
    change f₀ x₀ + β * l0Norm x₀ < _
    linarith
  have hle := hxHat.2 x₀ hx₀_mem
  linarith

/-- For any `β > 0`, every nonzero local minimizer of `(𝒫²)` has the form `Π(ω)` for a nonempty
support `ω ⊆ 𝕀_N`, so the set of distinct nonzero local minimizers is finite with cardinality at
most `2^N - 1`. -/
theorem card_nonzero_localMins_le_P2 {D : Matrix (Fin N) (Fin N) ℝ} (hD : D.PosDef)
    {rC : ℝ} {rHat : Fin N → ℝ} {γ : ℝ} (hfeas : FeasibilityAssumption D rC rHat γ)
    {β T : ℝ} (hβ : 0 < β) (hT : 0 < T) :
    let locMins := {x ∈ feasibleSetP2 D T |
      x ≠ 0 ∧ IsLocalMinOn (objP2 D rC rHat γ β) (feasibleSetP2 D T) x}
    locMins ⊆ Set.range (fun ω : {ω : Finset (Fin N) // ω.Nonempty} ↦
      piPadded D rC rHat T ω.1) ∧
      locMins.Finite ∧
      Nat.card locMins ≤ 2 ^ N - 1 := by
  classical
  intro locMins
  let f : {ω : Finset (Fin N) // ω.Nonempty} → (Fin N → ℝ) :=
    fun ω ↦ piPadded D rC rHat T ω.1
  have hsub : locMins ⊆ Set.range f := by
    intro x hx
    have hσ : (support x).Nonempty := support_nonempty_iff.mpr hx.2.1
    refine ⟨⟨support x, hσ⟩, ?_⟩
    exact (nonzero_localMin_eq_piPadded_support hD hfeas hβ hT hx.1 hx.2.1 hx.2.2).symm
  let img : Finset (Fin N → ℝ) := Finset.univ.image f
  have hsub_img : locMins ⊆ (img : Set (Fin N → ℝ)) := by
    intro x hx
    obtain ⟨ω, rfl⟩ := hsub hx
    exact Finset.mem_coe.mpr (Finset.mem_image_of_mem f (Finset.mem_univ ω))
  have hfin : locMins.Finite := img.finite_toSet.subset hsub_img
  have hcard1 : Nat.card locMins ≤ Nat.card (img : Set (Fin N → ℝ)) :=
    Nat.card_mono img.finite_toSet hsub_img
  have hcard2 : Nat.card (img : Set (Fin N → ℝ)) = img.card :=
    (Nat.card_coe_set_eq (img : Set (Fin N → ℝ))).trans (Set.ncard_coe_finset img)
  have hcard3 : img.card ≤ Fintype.card {ω : Finset (Fin N) // ω.Nonempty} :=
    (Finset.card_image_le).trans (by simp)
  have hcard_sub : Fintype.card {ω : Finset (Fin N) // ω.Nonempty} = 2 ^ N - 1 := by
    have hsum := Fintype.card_subtype_compl (fun ω : Finset (Fin N) ↦ ω.Nonempty)
    have hempty : Fintype.card {ω : Finset (Fin N) // ¬ ω.Nonempty} = 1 := by
      rw [Fintype.card_eq_one_iff]
      refine ⟨⟨∅, by simp⟩, fun ⟨ω, hω⟩ ↦ ?_⟩
      ext1
      exact Finset.not_nonempty_iff_eq_empty.mp hω
    rw [hempty, Fintype.card_finset, Fintype.card_fin] at hsum
    omega
  exact ⟨hsub, hfin, by omega⟩

end ExistenceAndThresholdsP2

end Papers.arxiv_2609_11749
