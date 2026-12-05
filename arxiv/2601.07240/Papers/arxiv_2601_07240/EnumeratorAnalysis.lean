module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammad Rowshan, "Bias-Aware BP Decoding
   of Quantum Codes via Directional Degeneracy", arXiv:2601.07240 (v1),
   https://arxiv.org/abs/2601.07240. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Coding.CSSCode
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Papers.arxiv_2601_07240.DirectionalEnumerator
public import Papers.arxiv_2601_07240.GlobalMacWilliams

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.FinCases

/-!
# CSS Duality Analysis, Enumerator Cumulants, and Concrete Witnesses

This module formalizes the CSS duality inclusions (`C_X^\perp \subseteq C_Z`,
`C_Z^\perp \subseteq C_X`) and counterexample to the reversed inclusions, the first and second
derivatives of the directional degeneracy enumerator `\Gamma_X(s_Z; \beta)` and its logarithm at
`\beta = 0`, the Gibbs coordinate occupancy derivative and monotonicity for the global directional
enumerator `\Gamma(\bm w; \alpha)`, and a joint non-vacuity witness on the
`\llbracket 4, 2, 2\rrbracket` CSS code from Sections 2–4 of Mohammad Rowshan,
*Bias-Aware BP Decoding of Quantum Codes via Directional Degeneracy* (`arXiv:2601.07240v1`).

## Main declarations

* `Papers.arxiv_2601_07240.css_true_dual_inclusions`,
  `Papers.arxiv_2601_07240.not_zCode_le_xCode_dual_of_logicalDim_pos`,
  `Papers.arxiv_2601_07240.not_fourTwoTwo_zCode_le_xCode_dual`:
  CSS dual inclusions and refutation of the reversed inclusions when `0 < Q.logicalDim`.
* `Papers.arxiv_2601_07240.classScoreMean`,
  `Papers.arxiv_2601_07240.classScoreVariance`,
  `Papers.arxiv_2601_07240.hasDerivAt_directionalEnumeratorX_zero`,
  `Papers.arxiv_2601_07240.hasDerivAt_log_directionalEnumeratorX_zero`,
  `Papers.arxiv_2601_07240.deriv_deriv_directionalEnumeratorX_zero`,
  `Papers.arxiv_2601_07240.hasDerivAt_deriv_log_directionalEnumeratorX_zero`:
  first and second derivatives of `\Gamma_X` and `\log \Gamma_X` at `\beta = 0`.
* `Papers.arxiv_2601_07240.macWilliams_codeIntersection`,
  `Papers.arxiv_2601_07240.expectedCoord`, `Papers.arxiv_2601_07240.varCoord`,
  `Papers.arxiv_2601_07240.hasDerivAt_expected_coord_eq_alpha_var`,
  `Papers.arxiv_2601_07240.strictMono_expectedCoord_coord`,
  `Papers.arxiv_2601_07240.fourTwoTwo_main_theorems_witness`:
  MacWilliams specialization to `C_X \cap C_Z`, Gibbs occupancy derivative and strict monotonicity,
  and joint non-vacuity witness on `InformationTheory.fourTwoTwoCSSCode`.

## Source correspondence

Compiled source: `Anisotropic_Decoding_qLDPC_short.tex`
(`arXiv:2601.07240v1`), Sections 2, 3.2, and 4.3.
-/

public section

namespace Papers.arxiv_2601_07240

open Finset
open scoped Matrix

/-! ### 1. Section 2 CSS duality inclusions and erratum disproof -/

/-- True CSS duality inclusions: `C_X^\perp \subseteq C_Z` and `C_Z^\perp \subseteq C_X`. -/
theorem css_true_dual_inclusions {mX mZ ι : Type*} [Fintype ι] [Fintype mX] [Fintype mZ]
    (Q : InformationTheory.CSSCode (ZMod 2) mX mZ ι) :
    Q.xCode.euclideanDual ≤ Q.zCode ∧ Q.zCode.euclideanDual ≤ Q.xCode := by
  rw [Q.euclideanDual_xCode, Q.euclideanDual_zCode]
  exact ⟨Q.xStabilizer_le_zCode, Q.zStabilizer_le_xCode⟩

/-- Disproof of `C_Z \subseteq C_X^\perp` and `C_X \subseteq C_Z^\perp`
(`Anisotropic_Decoding_qLDPC_short.tex:76`) whenever `0 < Q.logicalDim`. -/
theorem not_zCode_le_xCode_dual_of_logicalDim_pos {mX mZ ι : Type*}
    [Fintype ι] [Fintype mX] [Fintype mZ]
    (Q : InformationTheory.CSSCode (ZMod 2) mX mZ ι) (hdim : 0 < Q.logicalDim) :
    ¬ (Q.zCode ≤ Q.xCode.euclideanDual) ∧ ¬ (Q.xCode ≤ Q.zCode.euclideanDual) := by
  rw [Q.euclideanDual_xCode, Q.euclideanDual_zCode]
  exact ⟨not_le_of_gt (Q.logicalDim_pos_iff_xStabilizer_lt_zCode.mp hdim),
    not_le_of_gt (Q.logicalDim_pos_iff_zStabilizer_lt_xCode.mp hdim)⟩

/-- Concrete counterexample on `InformationTheory.fourTwoTwoCSSCode` refuting both reversed
duality inclusions `C_Z \subseteq C_X^\perp` and `C_X \subseteq C_Z^\perp`. -/
theorem not_fourTwoTwo_zCode_le_xCode_dual :
    0 < InformationTheory.fourTwoTwoCSSCode.logicalDim ∧
      ¬ (InformationTheory.fourTwoTwoCSSCode.zCode ≤
          InformationTheory.fourTwoTwoCSSCode.xCode.euclideanDual) ∧
      ¬ (InformationTheory.fourTwoTwoCSSCode.xCode ≤
          InformationTheory.fourTwoTwoCSSCode.zCode.euclideanDual) := by
  have hdim : 0 < InformationTheory.fourTwoTwoCSSCode.logicalDim := by
    rw [InformationTheory.logicalDim_fourTwoTwoCSSCode]; decide
  exact ⟨hdim, not_zCode_le_xCode_dual_of_logicalDim_pos _ hdim⟩

/-! ### 2. First and second derivatives of `directionalEnumeratorX` and its logarithm -/

section EnumeratorDerivatives

variable {mX mZ ι : Type*} [Fintype ι] [Fintype mX] [Fintype mZ]
  (Q : InformationTheory.CSSCode (ZMod 2) mX mZ ι)

/-- Uniform mean class score `2^{-k} \sum_{[e] \in \mathcal{D}_X(s_Z)} \Delta_*([e])`. -/
@[expose] noncomputable def classScoreMean (e₀ : ι → ZMod 2) (w : ι → ℝ)
    [Fintype Q.xStabilizer] : ℝ :=
  (Nat.card (DegeneracyClassX Q e₀) : ℝ)⁻¹ * ∑ c : DegeneracyClassX Q e₀, classScore Q e₀ w c

/-- Definitional unfolding of `classScoreMean`. -/
theorem classScoreMean_def (e₀ : ι → ZMod 2) (w : ι → ℝ) [Fintype Q.xStabilizer] :
    classScoreMean Q e₀ w = (Nat.card (DegeneracyClassX Q e₀) : ℝ)⁻¹ *
      ∑ c : DegeneracyClassX Q e₀, classScore Q e₀ w c := rfl

/-- Uniform class score variance
`2^{-k} \sum_{[e] \in \mathcal{D}_X(s_Z)} (\Delta_*([e]) - \overline{\Delta}_*)^2`. -/
@[expose] noncomputable def classScoreVariance (e₀ : ι → ZMod 2) (w : ι → ℝ)
    [Fintype Q.xStabilizer] : ℝ :=
  (Nat.card (DegeneracyClassX Q e₀) : ℝ)⁻¹ *
    ∑ c : DegeneracyClassX Q e₀, (classScore Q e₀ w c - classScoreMean Q e₀ w) ^ 2

/-- Definitional unfolding of `classScoreVariance`. -/
theorem classScoreVariance_def (e₀ : ι → ZMod 2) (w : ι → ℝ) [Fintype Q.xStabilizer] :
    classScoreVariance Q e₀ w = (Nat.card (DegeneracyClassX Q e₀) : ℝ)⁻¹ *
      ∑ c : DegeneracyClassX Q e₀, (classScore Q e₀ w c - classScoreMean Q e₀ w) ^ 2 := rfl

/-- The class score variance `classScoreVariance Q e₀ w` is nonnegative. -/
theorem classScoreVariance_nonneg (e₀ : ι → ZMod 2) (w : ι → ℝ) [Fintype Q.xStabilizer] :
    0 ≤ classScoreVariance Q e₀ w := by
  rw [classScoreVariance_def]
  exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

private lemma hasDerivAt_neg_mul_exp (s β : ℝ) :
    HasDerivAt (fun t ↦ Real.exp (-t * s)) (- (s * Real.exp (-β * s))) β :=
  (by simpa using (hasDerivAt_id β).neg.mul_const s :
    HasDerivAt (fun t ↦ -t * s) (-s) β).exp.congr_deriv (by ring)

/-- First derivative of `directionalEnumeratorX Q e₀ w` with respect to `\beta`. -/
theorem hasDerivAt_directionalEnumeratorX (e₀ : ι → ZMod 2) (w : ι → ℝ)
    [Fintype Q.xStabilizer] (β : ℝ) :
    HasDerivAt (directionalEnumeratorX Q e₀ w) (- ∑ c : DegeneracyClassX Q e₀,
      classScore Q e₀ w c * Real.exp (-β * classScore Q e₀ w c)) β := by
  rw [show directionalEnumeratorX Q e₀ w =
      fun t ↦ ∑ c : DegeneracyClassX Q e₀, Real.exp (-t * classScore Q e₀ w c) from
    funext fun t ↦ directionalEnumeratorX_def Q e₀ w t]
  simpa only [Finset.sum_neg_distrib] using HasDerivAt.fun_sum
    fun c (_ : c ∈ (Finset.univ : Finset (DegeneracyClassX Q e₀))) ↦
      hasDerivAt_neg_mul_exp (classScore Q e₀ w c) β

/-- First derivative of `directionalEnumeratorX Q e₀ w` at `\beta = 0`. -/
theorem hasDerivAt_directionalEnumeratorX_zero (e₀ : ι → ZMod 2) (w : ι → ℝ)
    [Fintype Q.xStabilizer] : HasDerivAt (directionalEnumeratorX Q e₀ w)
      (- (2 : ℝ) ^ Q.logicalDim * classScoreMean Q e₀ w) 0 := by
  refine (hasDerivAt_directionalEnumeratorX Q e₀ w 0).congr_deriv ?_
  have hpow_ne : (2 : ℝ) ^ Q.logicalDim ≠ 0 := by positivity
  simp only [neg_zero, zero_mul, Real.exp_zero, mul_one]
  rw [classScoreMean_def, card_degeneracyClassX Q e₀, Nat.cast_pow, Nat.cast_ofNat]
  field_simp [hpow_ne]

/-- First derivative of `\log \Gamma_X(s_Z; \beta)` at `\beta = 0`. -/
theorem hasDerivAt_log_directionalEnumeratorX_zero (e₀ : ι → ZMod 2) (w : ι → ℝ)
    [Fintype Q.xStabilizer] : HasDerivAt (fun β ↦ Real.log (directionalEnumeratorX Q e₀ w β))
      (- classScoreMean Q e₀ w) 0 := by
  refine ((hasDerivAt_directionalEnumeratorX_zero Q e₀ w).log
    (directionalEnumeratorX_pos Q e₀ w 0).ne').congr_deriv ?_
  have hpow_ne : (2 : ℝ) ^ Q.logicalDim ≠ 0 := by positivity
  rw [directionalEnumeratorX_zero]; field_simp [hpow_ne]

/-- Second derivative of `directionalEnumeratorX Q e₀ w` at general `\beta`. -/
theorem hasDerivAt_deriv_directionalEnumeratorX (e₀ : ι → ZMod 2) (w : ι → ℝ)
    [Fintype Q.xStabilizer] (β : ℝ) :
    HasDerivAt (deriv (directionalEnumeratorX Q e₀ w)) (∑ c : DegeneracyClassX Q e₀,
      classScore Q e₀ w c ^ 2 * Real.exp (-β * classScore Q e₀ w c)) β := by
  have hterm : ∀ c : DegeneracyClassX Q e₀,
      HasDerivAt (fun t ↦ classScore Q e₀ w c * Real.exp (-t * classScore Q e₀ w c))
        (- (classScore Q e₀ w c ^ 2 * Real.exp (-β * classScore Q e₀ w c))) β := fun c ↦
    ((hasDerivAt_neg_mul_exp (classScore Q e₀ w c) β).const_mul
      (classScore Q e₀ w c)).congr_deriv (by ring)
  have hneg : HasDerivAt (fun t ↦ - ∑ c : DegeneracyClassX Q e₀,
      classScore Q e₀ w c * Real.exp (-t * classScore Q e₀ w c)) (∑ c : DegeneracyClassX Q e₀,
      classScore Q e₀ w c ^ 2 * Real.exp (-β * classScore Q e₀ w c)) β := by
    simpa only [Finset.sum_neg_distrib, neg_neg] using
      (HasDerivAt.fun_sum fun c (_ : c ∈ (Finset.univ : Finset (DegeneracyClassX Q e₀))) ↦
        hterm c).fun_neg
  exact hneg.congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun t ↦ (hasDerivAt_directionalEnumeratorX Q e₀ w t).deriv)

/-- Second derivative of `directionalEnumeratorX Q e₀ w` at `\beta = 0`. -/
theorem deriv_deriv_directionalEnumeratorX_zero (e₀ : ι → ZMod 2) (w : ι → ℝ)
    [Fintype Q.xStabilizer] : deriv (deriv (directionalEnumeratorX Q e₀ w)) 0 =
      (2 : ℝ) ^ Q.logicalDim * (classScoreVariance Q e₀ w + (classScoreMean Q e₀ w) ^ 2) := by
  rw [(hasDerivAt_deriv_directionalEnumeratorX Q e₀ w 0).deriv]
  simp only [neg_zero, zero_mul, Real.exp_zero, mul_one]
  set N : ℝ := (Nat.card (DegeneracyClassX Q e₀) : ℝ)
  have hN_eq : N = (2 : ℝ) ^ Q.logicalDim := by
    dsimp [N]; rw [card_degeneracyClassX Q e₀, Nat.cast_pow, Nat.cast_ofNat]
  have hN_ne : N ≠ 0 := by rw [hN_eq]; positivity
  set μ : ℝ := classScoreMean Q e₀ w
  have hsum_mean : ∑ c : DegeneracyClassX Q e₀, classScore Q e₀ w c = N * μ := by
    have hm := classScoreMean_def Q e₀ w; change μ = N⁻¹ * _ at hm
    field_simp [hN_ne] at hm ⊢; linarith
  have hvar_expand : classScoreVariance Q e₀ w =
      N⁻¹ * (∑ c : DegeneracyClassX Q e₀, classScore Q e₀ w c ^ 2) - μ ^ 2 := by
    rw [classScoreVariance_def, Finset.sum_congr rfl fun c _ ↦
        show (classScore Q e₀ w c - μ) ^ 2 =
          classScore Q e₀ w c ^ 2 - 2 * μ * classScore Q e₀ w c + μ ^ 2 by ring,
      Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul, ← Nat.card_eq_fintype_card, hsum_mean]
    field_simp [hN_ne]; ring
  rw [← hN_eq, hvar_expand]; field_simp [hN_ne]; ring

/-- Second derivative of `\log \Gamma_X(s_Z; \beta)` at `\beta = 0`. -/
theorem hasDerivAt_deriv_log_directionalEnumeratorX_zero (e₀ : ι → ZMod 2) (w : ι → ℝ)
    [Fintype Q.xStabilizer] : HasDerivAt (deriv fun β ↦ Real.log (directionalEnumeratorX Q e₀ w β))
      (classScoreVariance Q e₀ w) 0 := by
  refine (((hasDerivAt_deriv_directionalEnumeratorX Q e₀ w 0).differentiableAt.hasDerivAt.div
    (hasDerivAt_directionalEnumeratorX_zero Q e₀ w).differentiableAt.hasDerivAt
    (directionalEnumeratorX_pos Q e₀ w 0).ne').congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun β : ℝ ↦
      ((hasDerivAt_directionalEnumeratorX Q e₀ w β).differentiableAt.hasDerivAt.log
        (directionalEnumeratorX_pos Q e₀ w β).ne').deriv)).congr_deriv ?_
  have hpow_ne : (2 : ℝ) ^ Q.logicalDim ≠ 0 := by positivity
  rw [directionalEnumeratorX_zero, (hasDerivAt_directionalEnumeratorX_zero Q e₀ w).deriv,
    deriv_deriv_directionalEnumeratorX_zero Q e₀ w]
  field_simp [hpow_ne]; ring

end EnumeratorDerivatives

/-! ### 3. Section 4.3 specialization, Gibbs occupancy derivative, and concrete witnesses -/

section GlobalAndWitnesses

/-- Specialization of `macWilliams_directional_enumerator` to `codeIntersection Q`. -/
theorem macWilliams_codeIntersection {mX mZ ι : Type*} [Fintype ι] [Fintype mX] [Fintype mZ]
    (Q : InformationTheory.CSSCode (ZMod 2) mX mZ ι)
    [Fintype (codeIntersection Q)] [Fintype (codeIntersection Q).euclideanDual]
    (w : ι → ℝ) (α : ℝ) : globalDirectionalEnumerator (codeIntersection Q) w α =
      (Nat.card (codeIntersection Q).euclideanDual : ℝ)⁻¹ *
        ∑ u : (codeIntersection Q).euclideanDual,
          ∏ i : ι, (1 + (-1 : ℝ) ^ ((u : ι → ZMod 2) i).val * Real.exp (α * w i)) :=
  macWilliams_directional_enumerator (codeIntersection Q) w α

/-- Expected coordinate occupancy `\mathbb{E}_{\pi_{\alpha,\bm w}}[v_i]` under `gibbsProb`. -/
@[expose] noncomputable def expectedCoord {ι : Type*} [Fintype ι]
    (C : TauCeti.LinearCode (ZMod 2) ι) [Fintype C] (w : ι → ℝ) (α : ℝ) (i : ι) : ℝ :=
  ∑ v : C, gibbsProb C w α v * (((v : ι → ZMod 2) i).val : ℝ)

/-- Definitional unfolding of `expectedCoord`. -/
theorem expectedCoord_def {ι : Type*} [Fintype ι]
    (C : TauCeti.LinearCode (ZMod 2) ι) [Fintype C] (w : ι → ℝ) (α : ℝ) (i : ι) :
    expectedCoord C w α i = ∑ v : C, gibbsProb C w α v * (((v : ι → ZMod 2) i).val : ℝ) := rfl

/-- Gibbs variance `\mathrm{Var}_{\pi_{\alpha,\bm w}}(v_i)` of coordinate `i`. -/
@[expose] noncomputable def varCoord {ι : Type*} [Fintype ι]
    (C : TauCeti.LinearCode (ZMod 2) ι) [Fintype C] (w : ι → ℝ) (α : ℝ) (i : ι) : ℝ :=
  ∑ v : C, gibbsProb C w α v * ((((v : ι → ZMod 2) i).val : ℝ) - expectedCoord C w α i) ^ 2

/-- Definitional unfolding of `varCoord`. -/
theorem varCoord_def {ι : Type*} [Fintype ι]
    (C : TauCeti.LinearCode (ZMod 2) ι) [Fintype C] (w : ι → ℝ) (α : ℝ) (i : ι) :
    varCoord C w α i = ∑ v : C,
      gibbsProb C w α v * ((((v : ι → ZMod 2) i).val : ℝ) - expectedCoord C w α i) ^ 2 := rfl

/-- The Gibbs coordinate variance `varCoord C w α i` is nonnegative. -/
theorem varCoord_nonneg {ι : Type*} [Fintype ι] (C : TauCeti.LinearCode (ZMod 2) ι) [Fintype C]
    (w : ι → ℝ) (α : ℝ) (i : ι) : 0 ≤ varCoord C w α i :=
  varCoord_def C w α i ▸ Finset.sum_nonneg fun v _ ↦ mul_nonneg (gibbsProb_nonneg C w α v)
    (sq_nonneg _)

/-- Whenever coordinate `i` takes two distinct values on `C`, `varCoord C w α i > 0`. -/
theorem varCoord_pos_of_ne {ι : Type*} [Fintype ι]
    (C : TauCeti.LinearCode (ZMod 2) ι) [Fintype C] (w : ι → ℝ) (α : ℝ) (i : ι)
    {u v : C} (huv : (u : ι → ZMod 2) i ≠ (v : ι → ZMod 2) i) : 0 < varCoord C w α i := by
  obtain ⟨c, hc⟩ : ∃ c : C, (((c : ι → ZMod 2) i).val : ℝ) ≠ expectedCoord C w α i := by
    by_cases hu : (((u : ι → ZMod 2) i).val : ℝ) = expectedCoord C w α i
    · exact ⟨v, fun hv ↦ huv (ZMod.val_injective 2 (Nat.cast_injective (hu.trans hv.symm)))⟩
    · exact ⟨u, hu⟩
  rw [varCoord_def]
  exact (mul_pos (div_pos (Real.exp_pos _) (globalDirectionalEnumerator_pos C w α))
    (sq_pos_of_ne_zero (sub_ne_zero.mpr hc))).trans_le (Finset.single_le_sum
      (f := fun d : C ↦
        gibbsProb C w α d * ((((d : ι → ZMod 2) i).val : ℝ) - expectedCoord C w α i) ^ 2)
      (fun d _ ↦ mul_nonneg (gibbsProb_nonneg C w α d) (sq_nonneg _)) (Finset.mem_univ c))

private lemma hasDerivAt_exp_directionalCost_coord {ι : Type*} [Fintype ι] [DecidableEq ι]
    (w : ι → ℝ) (α : ℝ) (i : ι) (v : ι → ZMod 2) :
    HasDerivAt (fun t ↦ Real.exp (α * directionalCost (Function.update w i t) v))
      (Real.exp (α * directionalCost w v) * (α * ((v i).val : ℝ))) (w i) := by
  have hcost_eq : (fun t ↦ α * directionalCost (Function.update w i t) v) =
      fun t ↦ α * (t * ((v i).val : ℝ) +
        ∑ j ∈ Finset.univ.erase i, w j * ((v j).val : ℝ)) := by
    ext t; rw [directionalCost_def, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i),
      Function.update_self]
    exact congrArg (α * ·) (congrArg _ (Finset.sum_congr rfl fun j hj ↦ by
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]))
  have hlin : HasDerivAt (fun t ↦ α * (t * ((v i).val : ℝ) +
      ∑ j ∈ Finset.univ.erase i, w j * ((v j).val : ℝ))) (α * ((v i).val : ℝ)) (w i) := by
    simpa using (((hasDerivAt_id (w i)).mul_const ((v i).val : ℝ)).add_const
      (∑ j ∈ Finset.univ.erase i, w j * ((v j).val : ℝ))).const_mul α
  rw [← hcost_eq] at hlin
  exact hlin.exp.congr_deriv (by rw [Function.update_eq_self])

/-- **Gibbs coordinate occupancy derivative**:
`\frac{\partial}{\partial w_i} \mathbb{E}_{\pi_{\alpha,\bm w}}[v_i] =`
`\alpha\,\mathrm{Var}_{\pi_{\alpha,\bm w}}(v_i) \ge 0` (for `\alpha > 0`). -/
theorem hasDerivAt_expected_coord_eq_alpha_var {ι : Type*} [Fintype ι] [DecidableEq ι]
    (C : TauCeti.LinearCode (ZMod 2) ι) [Fintype C] (w : ι → ℝ) (α : ℝ) (i : ι) :
    HasDerivAt (fun t ↦ expectedCoord C (Function.update w i t) α i)
      (α * varCoord C w α i) (w i) := by
  let x : C → ℝ := fun v ↦ (((v : ι → ZMod 2) i).val : ℝ)
  let g : C → ℝ → ℝ := fun v t ↦
    Real.exp (α * directionalCost (Function.update w i t) (v : ι → ZMod 2))
  let Z : ℝ → ℝ := fun t ↦ globalDirectionalEnumerator C (Function.update w i t) α
  let N : ℝ → ℝ := fun t ↦ ∑ v : C, g v t * x v
  have hexp_eq : (fun t ↦ expectedCoord C (Function.update w i t) α i) = N / Z := by
    ext t; simp only [expectedCoord_def, gibbsProb_def, div_eq_mul_inv, Pi.div_apply, N, g, Z, x]
    rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun v _ ↦ by ring
  have hg : ∀ v : C, HasDerivAt (g v) (g v (w i) * (α * x v)) (w i) := fun v ↦ by
    simpa only [g, Function.update_eq_self, x] using
      hasDerivAt_exp_directionalCost_coord w α i (v : ι → ZMod 2)
  have hZ : HasDerivAt Z (∑ v : C, g v (w i) * (α * x v)) (w i) := by
    rw [show Z = fun t ↦ ∑ v : C, g v t from
      funext fun t ↦ globalDirectionalEnumerator_def C (Function.update w i t) α]
    exact HasDerivAt.fun_sum fun v _ ↦ hg v
  set E := globalDirectionalEnumerator C w α
  have hne : E ≠ 0 := globalDirectionalEnumerator_ne_zero C w α
  have hZ0_eq : Z (w i) = E := by simp only [Z, E, Function.update_eq_self]
  have hdiv := (HasDerivAt.fun_sum fun v (_ : v ∈ (Finset.univ : Finset C)) ↦
    (hg v).mul_const (x v)).div hZ (hZ0_eq ▸ hne)
  rw [← hexp_eq] at hdiv; refine hdiv.congr_deriv ?_
  have hg_prob : ∀ v : C, g v (w i) = E * gibbsProb C w α v := fun v ↦ by
    rw [gibbsProb_def, mul_div_cancel₀ _ hne]; simp only [g, Function.update_eq_self]
  have hN0 : ∑ v : C, g v (w i) * x v = E * expectedCoord C w α i := by
    simp only [hg_prob, expectedCoord_def, Finset.mul_sum, mul_assoc, x]
  have hZ' : (∑ v : C, g v (w i) * (α * x v)) = α * E * expectedCoord C w α i := by
    simp only [hg_prob, expectedCoord_def, Finset.mul_sum]
    exact Finset.sum_congr rfl fun v _ ↦ by ring
  have hN' : (∑ v : C, (g v (w i) * (α * x v)) * x v) =
      α * E * ∑ v : C, gibbsProb C w α v * x v ^ 2 := by
    simp only [hg_prob, Finset.mul_sum]; exact Finset.sum_congr rfl fun v _ ↦ by ring
  have hvar : varCoord C w α i =
      (∑ v : C, gibbsProb C w α v * x v ^ 2) - (expectedCoord C w α i) ^ 2 := by
    rw [varCoord_def, Finset.sum_congr rfl fun v _ ↦
        show gibbsProb C w α v * (x v - expectedCoord C w α i) ^ 2 =
          gibbsProb C w α v * x v ^ 2 - 2 * expectedCoord C w α i * (gibbsProb C w α v * x v) +
            expectedCoord C w α i ^ 2 * gibbsProb C w α v by ring,
      Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      ← expectedCoord_def, sum_gibbsProb C w α]; ring
  rw [hN', hZ0_eq, hN0, hZ', hvar]; field_simp [hne]

/-- For `\alpha > 0` and any coordinate `i` taking two distinct values on `C`, increasing `w_i`
strictly increases the Gibbs expected occupancy `\mathbb{E}_{\pi_{\alpha,\bm w}}[v_i]`. -/
theorem strictMono_expectedCoord_coord {ι : Type*} [Fintype ι] [DecidableEq ι]
    (C : TauCeti.LinearCode (ZMod 2) ι) [Fintype C] (w : ι → ℝ) {α : ℝ} (hα : 0 < α) (i : ι)
    {u v : C} (huv : (u : ι → ZMod 2) i ≠ (v : ι → ZMod 2) i) :
    StrictMono (fun t ↦ expectedCoord C (Function.update w i t) α i) := by
  have hderiv : ∀ t : ℝ,
      HasDerivAt (fun s ↦ expectedCoord C (Function.update w i s) α i)
        (α * varCoord C (Function.update w i t) α i) t := fun t ↦ by
    have h := hasDerivAt_expected_coord_eq_alpha_var C (Function.update w i t) α i
    simpa only [Function.update_idem, Function.update_self] using h
  exact strictMono_of_deriv_pos fun t ↦ by
    rw [(hderiv t).deriv]
    exact mul_pos hα (varCoord_pos_of_ne C (Function.update w i t) α i huv)

private lemma fourTwoTwo_xStabilizer_ne_bot :
    InformationTheory.fourTwoTwoCSSCode.xStabilizer ≠ ⊥ := fun hbot ↦
  one_ne_zero (congrFun ((Submodule.mem_bot _).mp (hbot ▸
    InformationTheory.fourTwoTwoCSSCode.mem_xStabilizer_iff.mpr ⟨fun _ ↦ 1, by
      ext i; fin_cases i <;> decide⟩) : (![1, 1, 1, 1] : Fin 4 → ZMod 2) = 0) 0)

private lemma fourTwoTwo_distance_witness :
    let Q := InformationTheory.fourTwoTwoCSSCode
    let w := fourTwoTwoDirectionalAnnotation.perQubitWeight
    weightMin w = 1 ∧ weightMax w = 4 ∧ Q.stabilizerMinDistance = 4 ∧ Q.minDistance = 2 ∧
      4 ≤ directionalStabilizerMinDistance Q w ∧ directionalStabilizerMinDistance Q w ≤ 16 ∧
      2 ≤ directionalLogicalMinDistance Q w ∧ directionalLogicalMinDistance Q w ≤ 8 := by
  dsimp only
  set Q := InformationTheory.fourTwoTwoCSSCode
  set w := fourTwoTwoDirectionalAnnotation.perQubitWeight
  have hw_eq : ∀ i : Fin 4, w i = (i.1 + 1 : ℝ) := fourTwoTwoDirectionalAnnotation_perQubitWeight
  have hw_min : weightMin w = 1 := le_antisymm
    ((weightMin_le w 0).trans_eq (by rw [hw_eq 0]; norm_num))
    (Finset.le_inf' Finset.univ_nonempty w fun i _ ↦ by
      rw [hw_eq i]; linarith [Nat.cast_nonneg (α := ℝ) i.1])
  have hw_max : weightMax w = 4 := le_antisymm
    (Finset.sup'_le Finset.univ_nonempty w fun i _ ↦ by
      rw [hw_eq i]; linarith [show (i.1 : ℝ) ≤ 3 by exact_mod_cast Nat.lt_succ_iff.mp i.2])
    ((by rw [hw_eq 3]; norm_num : (4 : ℝ) = w 3).trans_le (le_weightMax w 3))
  have hstab_dist : Q.stabilizerMinDistance = 4 := le_antisymm
    ((Q.stabilizerMinDistance_le (v := ![1, 1, 1, 1]) (Q.mem_nontrivialStabilizerSet_iff.mpr
      ⟨Or.inl (Q.mem_xStabilizer_iff.mpr ⟨fun _ ↦ 1, by ext i; fin_cases i <;> decide⟩),
        fun h ↦ one_ne_zero (congrFun h 0)⟩)).trans_eq (by decide))
    (by obtain ⟨v, hv_mem, hv_wt⟩ :=
          Q.exists_hammingNorm_eq_stabilizerMinDistance (Or.inl fourTwoTwo_xStabilizer_ne_bot)
        rw [Q.mem_nontrivialStabilizerSet_iff] at hv_mem
        obtain ⟨a, rfl⟩ := Q.mem_xStabilizer_iff.mp
          ((show Q.zStabilizer = Q.xStabilizer by rw [Q.zStabilizer_def, Q.xStabilizer_def]; rfl) ▸
            hv_mem.1.elim id id)
        rcases (by generalize a 0 = x; fin_cases x <;> [exact Or.inl rfl; exact Or.inr rfl] :
            a 0 = 0 ∨ a 0 = 1) with ha | ha
        · exact absurd (by rw [show a = 0 from funext fun j ↦ Subsingleton.elim j 0 ▸ ha,
            Matrix.zero_vecMul] : (a ᵥ* Q.hX) = 0) hv_mem.2
        · rw [show (a ᵥ* Q.hX) = ![1, 1, 1, 1] by
            rw [show a = fun _ ↦ 1 from funext fun j ↦ Subsingleton.elim j 0 ▸ ha]
            ext i; fin_cases i <;> decide] at hv_wt
          exact (by decide : 4 ≤ hammingNorm (![1, 1, 1, 1] : Fin 4 → ZMod 2)).trans hv_wt.le)
  have hstab_cmp := (directional_vs_hamming_distance Q
    fourTwoTwoDirectionalAnnotation.perQubitWeight_nonneg).1 (Or.inl fourTwoTwo_xStabilizer_ne_bot)
  have hlog_cmp := (directional_vs_hamming_distance Q
    fourTwoTwoDirectionalAnnotation.perQubitWeight_nonneg).2
    (by rw [InformationTheory.logicalDim_fourTwoTwoCSSCode]; decide)
  rw [hw_min, hw_max, hstab_dist] at hstab_cmp
  rw [hw_min, hw_max, InformationTheory.minDistance_fourTwoTwoCSSCode] at hlog_cmp
  norm_num at hstab_cmp hlog_cmp
  exact ⟨hw_min, hw_max, hstab_dist, InformationTheory.minDistance_fourTwoTwoCSSCode,
    hstab_cmp.1, hstab_cmp.2, hlog_cmp.1, hlog_cmp.2⟩

private lemma fourTwoTwo_codeIntersection_cards :
    Nat.card (codeIntersection InformationTheory.fourTwoTwoCSSCode) = 8 ∧
      Nat.card (codeIntersection InformationTheory.fourTwoTwoCSSCode).euclideanDual = 2 := by
  set Q := InformationTheory.fourTwoTwoCSSCode
  have hfin_stab : Module.finrank (ZMod 2) Q.xStabilizer = 1 := le_antisymm
    (by rw [Q.xStabilizer_def, Matrix.generatedBy_def]
        exact (LinearMap.finrank_range_le _).trans_eq (by simp))
    (Submodule.one_le_finrank_iff.mpr fourTwoTwo_xStabilizer_ne_bot)
  have hinter_eq : codeIntersection Q = Q.xCode := by
    rw [codeIntersection_def, show Q.zCode = Q.xCode by rw [Q.zCode_def, Q.xCode_def]; rfl,
      inf_idem]
  have hfin_inter : Module.finrank (ZMod 2) (codeIntersection Q) = 3 := by
    have hsum := Submodule.finrank_add_finrank_euclideanDual Q.xCode
    rw [Q.euclideanDual_xCode, hfin_stab, Fintype.card_fin] at hsum; rw [hinter_eq]; omega
  have hcard_fn : ∀ S : Submodule (ZMod 2) (Fin 4 → ZMod 2),
      Nat.card S = 2 ^ Module.finrank (ZMod 2) S := fun S ↦ by
    have _ : Fintype S := Fintype.ofFinite _; rw [Nat.card_eq_fintype_card,
      Module.card_eq_pow_finrank (K := ZMod 2), ZMod.card 2]
  rw [hcard_fn (codeIntersection Q), hfin_inter, show (codeIntersection Q).euclideanDual =
      Q.xStabilizer by rw [hinter_eq, Q.euclideanDual_xCode], hcard_fn Q.xStabilizer, hfin_stab]
  norm_num

/-- Joint non-vacuity witness on `Q = InformationTheory.fourTwoTwoCSSCode` and
`w = fourTwoTwoDirectionalAnnotation.perQubitWeight` verifying nontrivial stabilizers, positive
logical dimension, `directional_vs_hamming_distance` bounds, strict
`concentrationFactor = 1 / 4 < 1` in `directionality_induced_degeneracy_bound`, and non-trivial
`macWilliams_directional_enumerator (codeIntersection Q)` cardinalities and coordinate variance. -/
theorem fourTwoTwo_main_theorems_witness :
    let Q := InformationTheory.fourTwoTwoCSSCode
    let w := fourTwoTwoDirectionalAnnotation.perQubitWeight
    (Q.xStabilizer ≠ ⊥ ∧ 0 < Q.logicalDim) ∧
    (weightMin w = 1 ∧ weightMax w = 4 ∧ Q.stabilizerMinDistance = 4 ∧ Q.minDistance = 2 ∧
      4 ≤ directionalStabilizerMinDistance Q w ∧ directionalStabilizerMinDistance Q w ≤ 16 ∧
      2 ≤ directionalLogicalMinDistance Q w ∧ directionalLogicalMinDistance Q w ≤ 8) ∧
    (concentrationFactor Q (fun _ ↦ {0}) = 1 / 4 ∧ concentrationFactor Q (fun _ ↦ {0}) < 1 ∧
      (Nat.card ({0} : Set (DegeneracyClassX Q 0)) : ℝ) ≤
        (2 : ℝ) ^ Q.logicalDim * concentrationFactor Q (fun _ ↦ {0}) ∧
      (2 : ℝ) ^ Q.logicalDim * concentrationFactor Q (fun _ ↦ {0}) ≤
        (2 : ℝ) ^ ((Fintype.card (Fin 4) : ℤ) - 2 * Q.minDistance + 2) *
          concentrationFactor Q (fun _ ↦ {0})) ∧
    (Nat.card (codeIntersection Q) = 8 ∧ Nat.card (codeIntersection Q).euclideanDual = 2 ∧
      (∀ [Fintype (codeIntersection Q)] [Fintype (codeIntersection Q).euclideanDual] (α : ℝ),
        globalDirectionalEnumerator (codeIntersection Q) w α =
          (2 : ℝ)⁻¹ * ∑ u : (codeIntersection Q).euclideanDual,
            ∏ i : Fin 4,
              (1 + (-1 : ℝ) ^ ((u : Fin 4 → ZMod 2) i).val * Real.exp (α * w i))) ∧
      ∀ [Fintype (codeIntersection Q)], 0 < varCoord (codeIntersection Q) w 1 0) := by
  dsimp only; set Q := InformationTheory.fourTwoTwoCSSCode
  set w := fourTwoTwoDirectionalAnnotation.perQubitWeight
  have hdim_pos : 0 < Q.logicalDim := by rw [InformationTheory.logicalDim_fourTwoTwoCSSCode]; decide
  have hconc : concentrationFactor Q (fun _ ↦ {0}) = 1 / 4 := by
    have hratio : ∀ e₀ : Fin 4 → ZMod 2, (Nat.card (({0} : Set (DegeneracyClassX Q e₀))) : ℝ) /
        (Nat.card (DegeneracyClassX Q e₀) : ℝ) = 1 / 4 := fun e₀ ↦ by
      rw [Nat.card_coe_set_eq, Set.ncard_singleton, card_degeneracyClassX Q e₀,
        InformationTheory.logicalDim_fourTwoTwoCSSCode]; norm_num
    exact le_antisymm
      (csSup_le (Set.range_nonempty _) (by rintro _ ⟨e₀, rfl⟩; exact (hratio e₀).le))
      ((hratio 0).symm.trans_le (le_csSup (Set.finite_range _).bddAbove ⟨0, rfl⟩))
  have hdeg := directionality_induced_degeneracy_bound Q (fun _ ↦ {0}) 0
  obtain ⟨hcard_inter, hcard_dual⟩ := fourTwoTwo_codeIntersection_cards
  dsimp only [Q, w] at *
  refine ⟨⟨fourTwoTwo_xStabilizer_ne_bot, hdim_pos⟩, fourTwoTwo_distance_witness,
    ⟨hconc, by rw [hconc]; norm_num, hdeg.1, hdeg.2 hdim_pos⟩,
    ⟨hcard_inter, hcard_dual, fun α ↦ by
      rw [macWilliams_codeIntersection _ _ α, hcard_dual]; norm_num,
      varCoord_pos_of_ne _ _ 1 0 (u := ⟨0, (codeIntersection _).zero_mem⟩) (v := ⟨![1, 1, 0, 0], by
        rw [mem_codeIntersection_iff]; constructor <;> ext i <;> fin_cases i <;> decide⟩)
        (by decide)⟩⟩

end GlobalAndWitnesses

end Papers.arxiv_2601_07240
