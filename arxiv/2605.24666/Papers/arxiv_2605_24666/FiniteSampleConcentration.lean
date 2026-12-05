module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hyukpyo Hong, Qin Li, Matthew J. Colbrook,
   Hanbaek Lyu, "Finding Koopman Invariant Subspaces via Personalized PageRank",
   arXiv:2605.24666, https://arxiv.org/abs/2605.24666. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2605_24666.FiniteSampleSpectral

import PaperLib.Probability.RandomMatrix.Hermitization
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Finite-Sample EDMD Matrix Bernstein Concentration

Formalization of the finite-sample Extended Dynamic Mode Decomposition (EDMD) concentration
inequality under standard Lean axioms:

- `edmd_concentration` (and `edmd_concentration_lt`): high-probability full-column-rank and
  operator-norm / transpose infinity-norm bound `‖(K_{Ntilde, m} - K_pop)ᵀ‖_∞ ≤ ε_m`.

## Source correspondence

- `neurips_2026_ver-for-arXiv-3.tex` (`arXiv:2605.24666`), Appendix
  `\label{sec:proofs-finite}`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Finset Function MeasureTheory ProbabilityTheory
open scoped ComplexConjugate ComplexOrder ENNReal InnerProductSpace Matrix NNReal

namespace Papers.arxiv_2605_24666

section Concentration

open scoped Matrix.Norms.L2Operator MatrixOrder

private lemma integrable_finset_sum_aux {Ω ι E : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [NormedAddCommGroup E]
    (s : Finset ι) (f : ι → Ω → E) (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun ω ↦ ∑ i ∈ s, f i ω) μ := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a t ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a t)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integral_finset_sum_aux {Ω ι E : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s : Finset ι) (f : ι → Ω → E) (hf : ∀ i ∈ s, Integrable (f i) μ) :
    (∫ ω, ∑ i ∈ s, f i ω ∂μ) = ∑ i ∈ s, ∫ ω, f i ω ∂μ := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a t ha ih =>
    simp_rw [Finset.sum_insert ha]
    rw [integral_add (hf a (Finset.mem_insert_self a t))
      (integrable_finset_sum_aux μ t f fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private noncomputable def realifyCLM (Ntilde : ℕ) :
    Matrix (Fin Ntilde) (Fin Ntilde) ℂ →L[ℝ]
      Matrix (Fin Ntilde ⊕ Fin Ntilde) (Fin Ntilde ⊕ Fin Ntilde) ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := Matrix.realify
      map_add' := Matrix.realify_add
      map_smul' := fun r M ↦ Matrix.realify_smul r M }

private noncomputable def hermRealifyCLM (Ntilde : ℕ) :
    Matrix (Fin Ntilde) (Fin Ntilde) ℂ →L[ℝ]
      Matrix ((Fin Ntilde ⊕ Fin Ntilde) ⊕ (Fin Ntilde ⊕ Fin Ntilde))
        ((Fin Ntilde ⊕ Fin Ntilde) ⊕ (Fin Ntilde ⊕ Fin Ntilde)) ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun M ↦ (M.hermitize).realify
      map_add' := fun M N ↦ by rw [Matrix.hermitize_add, Matrix.realify_add]
      map_smul' := fun r M ↦ by
        change (r • M).hermitize.realify = r • M.hermitize.realify
        rw [Matrix.hermitize_real_smul, Matrix.realify_smul] }

private lemma mul_sqrt_two_log_div_le_quarter {κ L m : ℝ} (hκ : 0 < κ) (hL : 0 < L)
    (hm : 32 * κ ^ 2 * L ≤ m) : κ * Real.sqrt (2 * L / m) ≤ 1 / 4 := by
  have hm_pos : 0 < m := lt_of_lt_of_le (by positivity) hm
  refine (sq_le_sq₀ (by positivity) (by norm_num)).mp ?_
  rw [mul_pow, Real.sq_sqrt (by positivity)]
  calc
    κ ^ 2 * (2 * L / m)
        ≤ κ ^ 2 * (2 * L / (32 * κ ^ 2 * L)) :=
          mul_le_mul_of_nonneg_left
            (div_le_div_of_nonneg_left (by positivity) (by positivity) hm) (sq_nonneg κ)
    _ = (1 / 4) ^ 2 := by
          field_simp [hκ.ne', hL.ne']
          ring

private lemma gram_bernstein_prob_le {M Ω : Type*} [MeasurableSpace M] (μ : Measure M)
    [IsProbabilityMeasure μ] [MeasurableSpace Ω] (P_prob : Measure Ω)
    [IsProbabilityMeasure P_prob] {Ntilde m : ℕ} (hNtilde : 0 < Ntilde)
    {κ rho : ℝ} (hκ_ge : 1 ≤ κ) (hrho0 : 0 < rho) (hrho1 : rho < 1 / 2)
    (hm_ge_κ : 32 * κ ^ 2 * Real.log (2 * Ntilde / rho) ≤ m)
    (uOf : M → Fin Ntilde → ℂ) (hu_meas : ∀ i, Measurable (fun x ↦ uOf x i))
    (hu_norm_sq : ∀ x, ∑ i : Fin Ntilde, ‖uOf x i‖ ^ 2 ≤ κ)
    (hint_outerSelf : ∀ i j : Fin Ntilde,
      (∫ x, outerSelf (uOf x) i j ∂μ) = (1 : Matrix (Fin Ntilde) (Fin Ntilde) ℂ) i j)
    (X : Fin m → Ω → M) (hX_ind : iIndepFun X P_prob)
    (hX_meas : ∀ k, Measurable (X k)) (hX_dist : ∀ k, P_prob.map (X k) = μ) :
    let d₁ := Fin Ntilde ⊕ Fin Ntilde
    let Z₁ : Fin m → Ω → Matrix d₁ d₁ ℝ :=
      fun k ω ↦ ((m : ℝ)⁻¹) • ((outerSelf (uOf (X k ω))).realify - 1)
    let L : ℝ := Real.log (2 * Ntilde / rho)
    let t : ℝ := Real.sqrt (2 * L / m)
    let c : ℝ := 2 * Real.sqrt 2 / 3
    let s₁ : ℝ := 2 * Real.sqrt κ * (c * t)
    P_prob.real {ω | s₁ ≤ ‖∑ k : Fin m, Z₁ k ω‖} ≤ rho := by
  intro d₁ Z₁ L t c s₁
  have hNtilde_ge : (1 : ℝ) ≤ Ntilde := Nat.one_le_cast.mpr hNtilde
  have hκ_pos : 0 < κ := lt_of_lt_of_le zero_lt_one hκ_ge
  have hratio_gt4 : 4 < 2 * (Ntilde : ℝ) / rho := by
    rw [lt_div_iff₀ hrho0]
    linarith
  have hL_pos : 0 < L := Real.log_pos (by linarith)
  have hm_pos_r : (0 : ℝ) < m := lt_of_lt_of_le (by positivity) hm_ge_κ
  have ht_pos : 0 < t := Real.sqrt_pos.mpr (by positivity)
  have hκt_le : κ * t ≤ 1 / 4 := mul_sqrt_two_log_div_le_quarter hκ_pos hL_pos hm_ge_κ
  have hsqrtκ_le : Real.sqrt κ ≤ κ :=
    (sq_le_sq₀ (Real.sqrt_nonneg _) hκ_pos.le).mp
      (by rw [Real.sq_sqrt hκ_pos.le, sq]; exact le_mul_of_one_le_left hκ_pos.le hκ_ge)
  have hsqrtκ_t_le : Real.sqrt κ * t ≤ 1 / 4 :=
    (mul_le_mul_of_nonneg_right hsqrtκ_le ht_pos.le).trans hκt_le
  have hc_sq : c ^ 2 = 8 / 9 := by
    simp only [c]
    ring_nf
    norm_num
  have hc_lt_one : c < 1 := by nlinarith [sq_nonneg c]
  let R₁ : M → Matrix d₁ d₁ ℝ := fun x ↦ (outerSelf (uOf x)).realify
  let U₁ : M → Matrix (Fin Ntilde) (Fin Ntilde) ℂ := fun x ↦ outerSelf (uOf x)
  have hU₁_meas : Measurable U₁ :=
    measurable_pi_iff.mpr fun i ↦ measurable_pi_iff.mpr fun j ↦
      (hu_meas i).mul (continuous_star.measurable.comp (hu_meas j))
  have hR₁_meas : Measurable R₁ := (realifyCLM Ntilde).continuous.measurable.comp hU₁_meas
  have hZ₁_meas : ∀ k, Measurable (Z₁ k) := fun k ↦
    ((hR₁_meas.comp (hX_meas k)).sub_const (1 : Matrix d₁ d₁ ℝ)).const_smul ((m : ℝ)⁻¹)
  have hZ₁_ind : iIndepFun Z₁ P_prob := hX_ind.comp (fun _ x ↦ ((m : ℝ)⁻¹) • (R₁ x - 1))
    (fun _ ↦ (hR₁_meas.sub_const (1 : Matrix d₁ d₁ ℝ)).const_smul ((m : ℝ)⁻¹))
  have hR₁_symm : ∀ x, (R₁ x).IsSymm := fun x ↦ (isHermitian_outerSelf (uOf x)).isSymm_realify
  have hZ₁_symm : ∀ k, ∀ᵐ ω ∂P_prob, (Z₁ k ω).IsSymm := fun k ↦
    Eventually.of_forall fun ω ↦ ((hR₁_symm (X k ω)).sub Matrix.isSymm_one).smul _
  have hR₁_norm : ∀ x, ‖R₁ x‖ ≤ κ := fun x ↦ by
    rw [l2_opNorm_realify]
    exact l2_opNorm_outerSelf_le (uOf x) (hu_norm_sq x)
  have hR₁_int : Integrable R₁ μ :=
    Integrable.of_bound hR₁_meas.aestronglyMeasurable κ (Eventually.of_forall hR₁_norm)
  have hU₁_int : Integrable U₁ μ :=
    Integrable.of_bound hU₁_meas.aestronglyMeasurable κ
      (Eventually.of_forall fun x ↦ l2_opNorm_outerSelf_le (uOf x) (hu_norm_sq x))
  have hEU₁ : ∫ x, U₁ x ∂μ = 1 := by
    ext i j
    let eCLM : Matrix (Fin Ntilde) (Fin Ntilde) ℂ →L[ℝ] ℂ := LinearMap.toContinuousLinearMap
      { toFun := fun M ↦ M i j
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    change eCLM (∫ x, U₁ x ∂μ) = (1 : Matrix (Fin Ntilde) (Fin Ntilde) ℂ) i j
    rw [← ContinuousLinearMap.integral_comp_comm eCLM hU₁_int]
    exact hint_outerSelf i j
  have hER₁ : ∫ x, R₁ x ∂μ = 1 := by
    change ∫ x, realifyCLM Ntilde (U₁ x) ∂μ = 1
    rw [ContinuousLinearMap.integral_comp_comm (realifyCLM Ntilde) hU₁_int, hEU₁]
    exact Matrix.realify_one
  have hZ₁_mean : ∀ k, ∫ ω, Z₁ k ω ∂P_prob = 0 := fun k ↦ by
    change ∫ ω, ((m : ℝ)⁻¹) • (R₁ (X k ω) - 1) ∂P_prob = 0
    rw [integral_smul, ← integral_map (hX_meas k).aemeasurable
      (hR₁_meas.sub_const _).aestronglyMeasurable, hX_dist k,
      integral_sub hR₁_int (integrable_const _), integral_const,
      Measure.real, measure_univ, ENNReal.toReal_one, one_smul, hER₁, sub_self, smul_zero]
  have hZ₁_bdd : ∀ k, ∀ᵐ ω ∂P_prob, ‖Z₁ k ω‖ ≤ κ / m := fun k ↦
    Eventually.of_forall fun ω ↦ by
      have : Nonempty d₁ := ⟨Sum.inl ⟨0, hNtilde⟩⟩
      have hs : (R₁ (X k ω) - 1).IsSymm := (hR₁_symm (X k ω)).sub Matrix.isSymm_one
      have hle : R₁ (X k ω) - 1 ≤ κ • (1 : Matrix d₁ d₁ ℝ) := by
        have hpsd : (R₁ (X k ω)).PosSemidef := posSemidef_realify (posSemidef_outerSelf _)
        have hle1 : R₁ (X k ω) ≤ κ • (1 : Matrix d₁ d₁ ℝ) :=
          ((hR₁_symm (X k ω)).lambdaMax_le_iff_le_smul_one κ).mp
            (hpsd.lambdaMax_eq_norm.symm ▸ hR₁_norm (X k ω))
        rw [Matrix.le_iff] at hle1 ⊢
        have hsub : κ • (1 : Matrix d₁ d₁ ℝ) - (R₁ (X k ω) - 1) =
            (κ • (1 : Matrix d₁ d₁ ℝ) - R₁ (X k ω)) + 1 := by abel
        rw [hsub]
        exact hle1.add Matrix.PosDef.one.posSemidef
      have hge : -(R₁ (X k ω) - 1) ≤ κ • (1 : Matrix d₁ d₁ ℝ) := by
        have hpsd : (R₁ (X k ω)).PosSemidef := posSemidef_realify (posSemidef_outerSelf _)
        rw [Matrix.le_iff]
        have hsub : κ • (1 : Matrix d₁ d₁ ℝ) - -(R₁ (X k ω) - 1) =
            (κ - 1) • (1 : Matrix d₁ d₁ ℝ) + R₁ (X k ω) := by
          ext a b
          simp [sub_smul, one_smul]
          ring
        rw [hsub]
        exact (Matrix.PosDef.one.posSemidef.smul (sub_nonneg.mpr hκ_ge)).add hpsd
      have hnorm_sub : ‖R₁ (X k ω) - 1‖ ≤ κ :=
        (hs.norm_le_iff_lambdaMax_le κ).mpr
          ⟨(hs.lambdaMax_le_iff_le_smul_one κ).mpr hle,
            (hs.neg.lambdaMax_le_iff_le_smul_one κ).mpr hge⟩
      change ‖((m : ℝ)⁻¹) • (R₁ (X k ω) - 1)‖ ≤ κ / m
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hm_pos_r.le), div_eq_inv_mul]
      exact mul_le_mul_of_nonneg_left hnorm_sub (inv_nonneg.mpr hm_pos_r.le)
  have hZ₁_sq_le : ∑ k : Fin m, ∫ ω, Z₁ k ω ^ 2 ∂P_prob ≤
      (κ / m) • (1 : Matrix d₁ d₁ ℝ) := by
    have hterm : ∀ k : Fin m, ∫ ω, Z₁ k ω ^ 2 ∂P_prob ≤
        ((κ / m) / m) • (1 : Matrix d₁ d₁ ℝ) := fun k ↦ by
      have hcomp : ∫ ω, Z₁ k ω ^ 2 ∂P_prob =
          ((m : ℝ)⁻¹ ^ 2) • ∫ x, (R₁ x - 1) ^ 2 ∂μ := by
        have hZ2 : (fun ω ↦ Z₁ k ω ^ 2) =
            fun ω ↦ ((m : ℝ)⁻¹ ^ 2) • ((R₁ (X k ω) - 1) ^ 2) := by
          ext ω i j
          simp only [Z₁, sq, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_apply, smul_eq_mul]
          ring
        have hm2 : Measurable (fun x ↦ (R₁ x - 1) ^ 2) := by
          simp_rw [sq]
          exact (hR₁_meas.sub_const _).mul (hR₁_meas.sub_const _)
        rw [hZ2, integral_smul, ← integral_map (hX_meas k).aemeasurable hm2.aestronglyMeasurable,
          hX_dist k]
      have hR1_sq_int : Integrable (fun x ↦ R₁ x ^ 2) μ := by
        have hm2 : Measurable (fun x ↦ R₁ x ^ 2) := by
          simp_rw [sq]
          exact hR₁_meas.mul hR₁_meas
        refine Integrable.of_bound hm2.aestronglyMeasurable (κ ^ 2)
          (Eventually.of_forall fun x ↦ ?_)
        rw [sq]
        exact ((Matrix.l2_opNorm_mul _ _).trans_eq (sq (‖R₁ x‖)).symm).trans
          (pow_le_pow_left₀ (norm_nonneg _) (hR₁_norm x) 2)
      have hcent : ∫ x, (R₁ x - 1) ^ 2 ∂μ ≤ ∫ x, R₁ x ^ 2 ∂μ := by
        simpa [hER₁] using integral_sub_integral_sq_le μ hR₁_int hR1_sq_int hR₁_symm
      have hsq_le : ∫ x, R₁ x ^ 2 ∂μ ≤ κ • (1 : Matrix d₁ d₁ ℝ) := by
        have hle_ae : ∀ᵐ x ∂μ, R₁ x ^ 2 ≤ κ • R₁ x := Eventually.of_forall fun x ↦ by
          change (outerSelf (uOf x)).realify ^ 2 ≤ κ • (outerSelf (uOf x)).realify
          rw [sq, ← Matrix.realify_mul, ← sq, ← Matrix.realify_smul]
          exact realify_le_realify (outerSelf_sq_le (uOf x) (hu_norm_sq x))
        have h1 := integral_le_of_ae_le μ hR1_sq_int (hR₁_int.smul κ) hle_ae
        refine h1.trans_eq ?_
        change ∫ x, κ • R₁ x ∂μ = κ • 1
        rw [integral_smul κ R₁, hER₁]
      rw [hcomp]
      have hcomb := hcent.trans hsq_le
      rw [Matrix.le_iff] at hcomb ⊢
      have hsm : ((κ / m) / m) • (1 : Matrix d₁ d₁ ℝ) -
          ((m : ℝ)⁻¹ ^ 2) • ∫ x, (R₁ x - 1) ^ 2 ∂μ =
          ((m : ℝ)⁻¹ ^ 2) • (κ • (1 : Matrix d₁ d₁ ℝ) - ∫ x, (R₁ x - 1) ^ 2 ∂μ) := by
        ext i j
        simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
        ring
      rw [hsm]
      exact hcomb.smul (sq_nonneg _)
    calc
      ∑ k : Fin m, ∫ ω, Z₁ k ω ^ 2 ∂P_prob
          ≤ ∑ _k : Fin m, ((κ / m) / m) • (1 : Matrix d₁ d₁ ℝ) :=
            Finset.sum_le_sum fun k _ ↦ hterm k
      _ = (κ / m) • (1 : Matrix d₁ d₁ ℝ) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
              ← Nat.cast_smul_eq_nsmul ℝ m, smul_smul]
            congr 1
            field_simp [hm_pos_r.ne']
  have hs₁_pos : 0 < s₁ := by positivity
  have hs₁_half : s₁ ≤ 1 / 2 := by
    calc
      s₁ = 2 * c * (Real.sqrt κ * t) := by ring
      _ ≤ 2 * 1 * (1 / 4) := by
          refine mul_le_mul (mul_le_mul_of_nonneg_left hc_lt_one.le zero_le_two)
            hsqrtκ_t_le (by positivity) (by norm_num)
      _ = 1 / 2 := by norm_num
  have htail₁_exp : 4 * (Fintype.card d₁ : ℝ) *
      Real.exp (-(s₁ ^ 2 / 2) / (κ / m + (κ / m) * s₁ / 3)) ≤ rho := by
    have hcard₁ : (Fintype.card d₁ : ℝ) = 2 * Ntilde := by
      simp [d₁, two_mul]
    have hexp_le : 3 * L ≤ (s₁ ^ 2 / 2) / (κ / m + (κ / m) * s₁ / 3) := by
      have hs₁_sq : s₁ ^ 2 / 2 = (32 / 9) * (κ / m) * L := by
        simp only [s₁, t]
        rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt hκ_pos.le, hc_sq, Real.sq_sqrt (by positivity)]
        ring
      have hms : (κ / m) * s₁ ≤ (κ / m) * (1 / 2) :=
        mul_le_mul_of_nonneg_left hs₁_half (by positivity)
      have hden_le : κ / m + (κ / m) * s₁ / 3 ≤ (7 / 6) * (κ / m) := by linarith
      have hden_pos : 0 < κ / m + (κ / m) * s₁ / 3 := by positivity
      calc
        3 * L ≤ (64 / 21) * L := by linarith
        _ = ((32 / 9) * (κ / m) * L) / ((7 / 6) * (κ / m)) := by
              field_simp [hκ_pos.ne', hm_pos_r.ne']
              ring
        _ ≤ (s₁ ^ 2 / 2) / (κ / m + (κ / m) * s₁ / 3) := by
              rw [hs₁_sq]
              exact div_le_div_of_nonneg_left (by positivity) hden_pos hden_le
    rw [hcard₁]
    have h8 : 4 * (2 * (Ntilde : ℝ)) = 8 * Ntilde := by ring
    have hrho_le_N : rho ≤ (Ntilde : ℝ) := by linarith
    calc
      4 * (2 * (Ntilde : ℝ)) * Real.exp (-(s₁ ^ 2 / 2) / (κ / m + (κ / m) * s₁ / 3))
          = 8 * Ntilde * Real.exp (-(s₁ ^ 2 / 2) / (κ / m + (κ / m) * s₁ / 3)) := by rw [h8]
      _ ≤ 8 * Ntilde * Real.exp (-3 * L) := by
            refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
            rw [neg_div, neg_mul]
            exact neg_le_neg hexp_le
      _ = 8 * Ntilde * (Real.exp (-L)) ^ 3 := by
            rw [← Real.exp_nat_mul]
            ring_nf
      _ = 8 * Ntilde * (rho / (2 * Ntilde)) ^ 3 := by
            rw [Real.exp_neg, Real.exp_log (by positivity), inv_div]
      _ = rho * (rho / Ntilde) ^ 2 := by
            field_simp [(by positivity : (Ntilde : ℝ) ≠ 0)]
            ring
      _ ≤ rho * (1 : ℝ) ^ 2 :=
            mul_le_mul_of_nonneg_left
              (pow_le_pow_left₀ (by positivity)
                (div_le_one_of_le₀ hrho_le_N (Nat.cast_nonneg Ntilde)) 2)
              hrho0.le
      _ = rho := by ring
  have : Nonempty d₁ := ⟨Sum.inl ⟨0, hNtilde⟩⟩
  exact bernstein_tail_le_rho_of_le hZ₁_ind (fun k ↦ (hZ₁_meas k).aemeasurable)
    (by positivity) hZ₁_symm hZ₁_mean hZ₁_bdd (by positivity) hZ₁_sq_le hs₁_pos htail₁_exp

private lemma cross_bernstein_prob_le {M Ω : Type*} [MeasurableSpace M] (μ : Measure M)
    [IsProbabilityMeasure μ] [MeasurableSpace Ω] (P_prob : Measure Ω)
    [IsProbabilityMeasure P_prob] {Ntilde m : ℕ} (hNtilde : 0 < Ntilde)
    {D lamMin κ rho : ℝ} (hD : 0 < D) (hlam : 0 < lamMin) (hκ_ge : 1 ≤ κ)
    (hND : (Ntilde : ℝ) * D ^ 2 = κ * lamMin) (hrho0 : 0 < rho) (hrho1 : rho < 1 / 2)
    (hm_ge_κ : 32 * κ ^ 2 * Real.log (2 * Ntilde / rho) ≤ m)
    (uOf wOf : M → Fin Ntilde → ℂ) (M_pop : Matrix (Fin Ntilde) (Fin Ntilde) ℂ)
    (hu_meas : ∀ i, Measurable (fun x ↦ uOf x i))
    (hw_meas : ∀ j, Measurable (fun x ↦ wOf x j))
    (hu_norm_sq : ∀ x, ∑ i : Fin Ntilde, ‖uOf x i‖ ^ 2 ≤ κ)
    (hw_norm_sq : ∀ x, ∑ j : Fin Ntilde, ‖wOf x j‖ ^ 2 ≤ Ntilde * D ^ 2)
    (hM_norm : ‖M_pop‖ ≤ Real.sqrt Ntilde * D)
    (hint_outerSelf : ∀ i j : Fin Ntilde,
      (∫ x, outerSelf (uOf x) i j ∂μ) = (1 : Matrix (Fin Ntilde) (Fin Ntilde) ℂ) i j)
    (hint_outerProd : ∀ i j : Fin Ntilde,
      (∫ x, outerProd (uOf x) (wOf x) i j ∂μ) = M_pop i j)
    (X : Fin m → Ω → M) (hX_ind : iIndepFun X P_prob)
    (hX_meas : ∀ k, Measurable (X k)) (hX_dist : ∀ k, P_prob.map (X k) = μ) :
    let d₁ := Fin Ntilde ⊕ Fin Ntilde
    let d₂ := d₁ ⊕ d₁
    let Z₂ : Fin m → Ω → Matrix d₂ d₂ ℝ := fun k ω ↦
      ((m : ℝ)⁻¹) • (hermRealifyCLM Ntilde (outerProd (uOf (X k ω)) (wOf (X k ω))) -
        hermRealifyCLM Ntilde M_pop)
    let L : ℝ := Real.log (2 * Ntilde / rho)
    let t : ℝ := Real.sqrt (2 * L / m)
    let c : ℝ := 2 * Real.sqrt 2 / 3
    let s₂ : ℝ := 2 * κ * Real.sqrt lamMin * (c * t)
    P_prob.real {ω | s₂ ≤ ‖∑ k : Fin m, Z₂ k ω‖} ≤ rho := by
  intro d₁ d₂ Z₂ L t c s₂
  have hNtilde_ge : (1 : ℝ) ≤ Ntilde := Nat.one_le_cast.mpr hNtilde
  have hκ_pos : 0 < κ := lt_of_lt_of_le zero_lt_one hκ_ge
  have hratio_gt4 : 4 < 2 * (Ntilde : ℝ) / rho := by
    rw [lt_div_iff₀ hrho0]
    linarith
  have hL_pos : 0 < L := Real.log_pos (by linarith)
  have hm_pos_r : (0 : ℝ) < m := lt_of_lt_of_le (by positivity) hm_ge_κ
  have ht_pos : 0 < t := Real.sqrt_pos.mpr (by positivity)
  have hκt_le : κ * t ≤ 1 / 4 := by
    refine (sq_le_sq₀ (mul_nonneg hκ_pos.le ht_pos.le) (by norm_num)).mp ?_
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    calc
      κ ^ 2 * (2 * L / m)
          ≤ κ ^ 2 * (2 * L / (32 * κ ^ 2 * L)) :=
            mul_le_mul_of_nonneg_left
              (div_le_div_of_nonneg_left (by positivity) (by positivity) hm_ge_κ) (sq_nonneg κ)
      _ = (1 / 4) ^ 2 := by
            field_simp [hκ_pos.ne', hL_pos.ne']
            ring
  have ht_le : t ≤ 1 / 4 := by
    calc
      t = 1 * t := (one_mul t).symm
      _ ≤ κ * t := mul_le_mul_of_nonneg_right hκ_ge ht_pos.le
      _ ≤ 1 / 4 := hκt_le
  have hc_sq : c ^ 2 = 8 / 9 := by
    simp only [c]
    ring_nf
    norm_num
  have hc_lt_one : c < 1 := by nlinarith [sq_nonneg c]
  let U₁ : M → Matrix (Fin Ntilde) (Fin Ntilde) ℂ := fun x ↦ outerSelf (uOf x)
  have hU₁_meas : Measurable U₁ :=
    measurable_pi_iff.mpr fun i ↦ measurable_pi_iff.mpr fun j ↦
      (hu_meas i).mul (continuous_star.measurable.comp (hu_meas j))
  have hU₁_int : Integrable U₁ μ :=
    Integrable.of_bound hU₁_meas.aestronglyMeasurable κ
      (Eventually.of_forall fun x ↦ l2_opNorm_outerSelf_le (uOf x) (hu_norm_sq x))
  have hEU₁ : ∫ x, U₁ x ∂μ = 1 := by
    ext i j
    let eCLM : Matrix (Fin Ntilde) (Fin Ntilde) ℂ →L[ℝ] ℂ := LinearMap.toContinuousLinearMap
      { toFun := fun M ↦ M i j
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    change eCLM (∫ x, U₁ x ∂μ) = (1 : Matrix (Fin Ntilde) (Fin Ntilde) ℂ) i j
    rw [← ContinuousLinearMap.integral_comp_comm eCLM hU₁_int]
    exact hint_outerSelf i j
  let B₂ : M → Matrix (Fin Ntilde) (Fin Ntilde) ℂ := fun x ↦ outerProd (uOf x) (wOf x)
  have hB₂_meas : Measurable B₂ :=
    measurable_pi_iff.mpr fun i ↦ measurable_pi_iff.mpr fun j ↦ (hu_meas i).mul (hw_meas j)
  let R₂ : M → Matrix d₂ d₂ ℝ := fun x ↦ hermRealifyCLM Ntilde (B₂ x)
  let E₂ : Matrix d₂ d₂ ℝ := hermRealifyCLM Ntilde M_pop
  have hR₂_meas : Measurable R₂ := (hermRealifyCLM Ntilde).continuous.measurable.comp hB₂_meas
  have hZ₂_meas : ∀ k, Measurable (Z₂ k) := fun k ↦
    ((hR₂_meas.comp (hX_meas k)).sub_const E₂).const_smul ((m : ℝ)⁻¹)
  have hZ₂_ind : iIndepFun Z₂ P_prob := hX_ind.comp (fun _ x ↦ ((m : ℝ)⁻¹) • (R₂ x - E₂))
    (fun _ ↦ (hR₂_meas.sub_const E₂).const_smul ((m : ℝ)⁻¹))
  have hR₂_symm : ∀ x, (R₂ x).IsSymm := fun x ↦
    (Matrix.isHermitian_hermitize _).isSymm_realify
  have hE₂_symm : E₂.IsSymm := (Matrix.isHermitian_hermitize _).isSymm_realify
  have hZ₂_symm : ∀ k, ∀ᵐ ω ∂P_prob, (Z₂ k ω).IsSymm := fun k ↦
    Eventually.of_forall fun ω ↦ ((hR₂_symm (X k ω)).sub hE₂_symm).smul _
  have hR₂_norm : ∀ x, ‖R₂ x‖ ≤ κ * Real.sqrt lamMin := fun x ↦ by
    change ‖((B₂ x).hermitize).realify‖ ≤ κ * Real.sqrt lamMin
    rw [l2_opNorm_realify, Matrix.l2_opNorm_hermitize]
    calc
      ‖outerProd (uOf x) (wOf x)‖
          ≤ Real.sqrt (∑ i : Fin Ntilde, ‖uOf x i‖ ^ 2) *
              Real.sqrt (∑ j : Fin Ntilde, ‖wOf x j‖ ^ 2) := l2_opNorm_outerProd_le _ _
      _ ≤ Real.sqrt κ * Real.sqrt (Ntilde * D ^ 2) :=
            mul_le_mul (Real.sqrt_le_sqrt (hu_norm_sq x)) (Real.sqrt_le_sqrt (hw_norm_sq x))
              (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
      _ = κ * Real.sqrt lamMin := by
            rw [hND, Real.sqrt_mul hκ_pos.le, ← mul_assoc, Real.mul_self_sqrt hκ_pos.le]
  have hE₂_norm : ‖E₂‖ ≤ κ * Real.sqrt lamMin := by
    change ‖(M_pop.hermitize).realify‖ ≤ κ * Real.sqrt lamMin
    rw [l2_opNorm_realify, Matrix.l2_opNorm_hermitize]
    calc
      ‖M_pop‖ ≤ Real.sqrt Ntilde * D := hM_norm
      _ = Real.sqrt (κ * lamMin) := by
            rw [← Real.sqrt_sq hD.le, ← Real.sqrt_mul (Nat.cast_nonneg Ntilde), hND]
      _ = Real.sqrt κ * Real.sqrt lamMin := Real.sqrt_mul hκ_pos.le _
      _ ≤ κ * Real.sqrt lamMin := by
            have hsk : Real.sqrt κ ≤ κ :=
              (sq_le_sq₀ (Real.sqrt_nonneg _) hκ_pos.le).mp
                (by rw [Real.sq_sqrt hκ_pos.le, sq]; exact le_mul_of_one_le_left hκ_pos.le hκ_ge)
            exact mul_le_mul_of_nonneg_right hsk (Real.sqrt_nonneg _)
  have hR₂_int : Integrable R₂ μ :=
    Integrable.of_bound hR₂_meas.aestronglyMeasurable (κ * Real.sqrt lamMin)
      (Eventually.of_forall hR₂_norm)
  have hB₂_norm : ∀ x, ‖B₂ x‖ ≤ κ * Real.sqrt lamMin := fun x ↦ by
    have h : ‖((B₂ x).hermitize).realify‖ ≤ κ * Real.sqrt lamMin := hR₂_norm x
    rwa [l2_opNorm_realify, Matrix.l2_opNorm_hermitize] at h
  have hB₂_int : Integrable B₂ μ :=
    Integrable.of_bound hB₂_meas.aestronglyMeasurable (κ * Real.sqrt lamMin)
      (Eventually.of_forall hB₂_norm)
  have hEB₂ : ∫ x, B₂ x ∂μ = M_pop := by
    ext i j
    let eCLM : Matrix (Fin Ntilde) (Fin Ntilde) ℂ →L[ℝ] ℂ := LinearMap.toContinuousLinearMap
      { toFun := fun M ↦ M i j
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    change eCLM (∫ x, B₂ x ∂μ) = M_pop i j
    rw [← ContinuousLinearMap.integral_comp_comm eCLM hB₂_int]
    exact hint_outerProd i j
  have hER₂ : ∫ x, R₂ x ∂μ = E₂ := by
    change ∫ x, hermRealifyCLM Ntilde (B₂ x) ∂μ = hermRealifyCLM Ntilde M_pop
    rw [ContinuousLinearMap.integral_comp_comm (hermRealifyCLM Ntilde) hB₂_int, hEB₂]
  have hZ₂_mean : ∀ k, ∫ ω, Z₂ k ω ∂P_prob = 0 := fun k ↦ by
    change ∫ ω, ((m : ℝ)⁻¹) • (R₂ (X k ω) - E₂) ∂P_prob = 0
    rw [integral_smul, ← integral_map (hX_meas k).aemeasurable
      (hR₂_meas.sub_const _).aestronglyMeasurable, hX_dist k,
      integral_sub hR₂_int (integrable_const _), integral_const,
      Measure.real, measure_univ, ENNReal.toReal_one, one_smul, hER₂, sub_self, smul_zero]
  have hZ₂_bdd : ∀ k, ∀ᵐ ω ∂P_prob, ‖Z₂ k ω‖ ≤ 2 * κ * Real.sqrt lamMin / m := fun k ↦
    Eventually.of_forall fun ω ↦ by
      change ‖((m : ℝ)⁻¹) • (R₂ (X k ω) - E₂)‖ ≤ 2 * κ * Real.sqrt lamMin / m
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hm_pos_r.le)]
      calc
        (m : ℝ)⁻¹ * ‖R₂ (X k ω) - E₂‖
            ≤ (m : ℝ)⁻¹ * (‖R₂ (X k ω)‖ + ‖E₂‖) :=
              mul_le_mul_of_nonneg_left (norm_sub_le _ _) (inv_nonneg.mpr hm_pos_r.le)
        _ ≤ (m : ℝ)⁻¹ * (κ * Real.sqrt lamMin + κ * Real.sqrt lamMin) :=
              mul_le_mul_of_nonneg_left (add_le_add (hR₂_norm (X k ω)) hE₂_norm)
                (inv_nonneg.mpr hm_pos_r.le)
        _ = 2 * κ * Real.sqrt lamMin / m := by ring
  let v₂ : ℝ := κ ^ 2 * lamMin / m
  have hv₂_pos : 0 < v₂ := by positivity
  have hZ₂_sq_le : ∑ k : Fin m, ∫ ω, Z₂ k ω ^ 2 ∂P_prob ≤ v₂ • (1 : Matrix d₂ d₂ ℝ) := by
    have hterm : ∀ k : Fin m,
        ∫ ω, Z₂ k ω ^ 2 ∂P_prob ≤ (v₂ / m) • (1 : Matrix d₂ d₂ ℝ) := fun k ↦ by
      have hcomp : ∫ ω, Z₂ k ω ^ 2 ∂P_prob = ((m : ℝ)⁻¹ ^ 2) • ∫ x, (R₂ x - E₂) ^ 2 ∂μ := by
        have hZ2 : (fun ω ↦ Z₂ k ω ^ 2) =
            fun ω ↦ ((m : ℝ)⁻¹ ^ 2) • ((R₂ (X k ω) - E₂) ^ 2) := by
          ext ω i j
          simp only [Z₂, sq, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_apply, smul_eq_mul]
          ring
        have hm2 : Measurable (fun x ↦ (R₂ x - E₂) ^ 2) := by
          simp_rw [sq]
          exact (hR₂_meas.sub_const _).mul (hR₂_meas.sub_const _)
        rw [hZ2, integral_smul, ← integral_map (hX_meas k).aemeasurable hm2.aestronglyMeasurable,
          hX_dist k]
      have hR2_sq_int : Integrable (fun x ↦ R₂ x ^ 2) μ := by
        have hm2 : Measurable (fun x ↦ R₂ x ^ 2) := by
          simp_rw [sq]
          exact hR₂_meas.mul hR₂_meas
        refine Integrable.of_bound hm2.aestronglyMeasurable ((κ * Real.sqrt lamMin) ^ 2)
          (Eventually.of_forall fun x ↦ ?_)
        rw [sq]
        exact ((Matrix.l2_opNorm_mul _ _).trans_eq (sq (‖R₂ x‖)).symm).trans
          (pow_le_pow_left₀ (norm_nonneg _) (hR₂_norm x) 2)
      have hcent : ∫ x, (R₂ x - E₂) ^ 2 ∂μ ≤ ∫ x, R₂ x ^ 2 ∂μ := by
        simpa [hER₂] using integral_sub_integral_sq_le μ hR₂_int hR2_sq_int hR₂_symm
      let topBlockCLM : Matrix (Fin Ntilde) (Fin Ntilde) ℂ →L[ℝ] Matrix d₂ d₂ ℝ :=
        LinearMap.toContinuousLinearMap
          { toFun := fun P ↦ (Matrix.fromBlocks (((κ * lamMin : ℝ) : ℂ) • P) 0 0 0).realify
            map_add' := fun P Q ↦ by
              ext ((i | i) | (i | i)) ((j | j) | (j | j)) <;>
                simp [Matrix.realify_apply_inl_inl, Matrix.realify_apply_inl_inr,
                  Matrix.realify_apply_inr_inl, Matrix.realify_apply_inr_inr, smul_add]; ring
            map_smul' := fun r P ↦ by
              ext ((i | i) | (i | i)) ((j | j) | (j | j)) <;>
                simp [Matrix.realify_apply_inl_inl, Matrix.realify_apply_inl_inr,
                  Matrix.realify_apply_inr_inl, Matrix.realify_apply_inr_inr,
                  Matrix.smul_apply, smul_eq_mul, Complex.real_smul] <;> ring }
      let botConst : Matrix d₂ d₂ ℝ :=
        (Matrix.fromBlocks (0 : Matrix (Fin Ntilde) (Fin Ntilde) ℂ) 0 0
          (((κ ^ 2 * lamMin : ℝ) : ℂ) • 1)).realify
      have hpw : ∀ x : M, R₂ x ^ 2 ≤ topBlockCLM (U₁ x) + botConst := fun x ↦ by
        have hsq_eq : R₂ x ^ 2 =
            (Matrix.fromBlocks (B₂ x * (B₂ x)ᴴ) 0 0 ((B₂ x)ᴴ * B₂ x)).realify := by
          change ((B₂ x).hermitize).realify ^ 2 = _
          rw [sq, ← Matrix.realify_mul, ← sq, Matrix.hermitize_sq]
        have hsum_eq : topBlockCLM (U₁ x) + botConst =
            (Matrix.fromBlocks (((κ * lamMin : ℝ) : ℂ) • U₁ x) 0 0
              (((κ ^ 2 * lamMin : ℝ) : ℂ) • 1)).realify := by
          change (Matrix.fromBlocks (((κ * lamMin : ℝ) : ℂ) • U₁ x) 0 0 0).realify +
            (Matrix.fromBlocks 0 0 0 (((κ ^ 2 * lamMin : ℝ) : ℂ) • 1)).realify = _
          rw [← Matrix.realify_add]
          congr 1
          ext (i | i) (j | j) <;> simp
        rw [hsq_eq, hsum_eq]
        refine realify_fromBlocks_le ?_ ?_
        · have hBBh : B₂ x * (B₂ x)ᴴ =
              ((∑ l : Fin Ntilde, ‖wOf x l‖ ^ 2 : ℝ) : ℂ) • U₁ x := by
            ext i j
            simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, B₂, outerProd_apply, U₁,
              outerSelf_apply, Matrix.smul_apply, smul_eq_mul, Complex.ofReal_sum, Finset.sum_mul]
            refine Finset.sum_congr rfl fun l _ ↦ ?_
            have hl : ((‖wOf x l‖ ^ 2 : ℝ) : ℂ) = wOf x l * star (wOf x l) := by
              rw [mul_comm, Complex.star_def, Complex.conj_mul']
              norm_cast
            rw [hl, star_mul]
            ring
          rw [hBBh, Matrix.le_iff]
          have hsub : ((κ * lamMin : ℝ) : ℂ) • U₁ x -
              ((∑ l : Fin Ntilde, ‖wOf x l‖ ^ 2 : ℝ) : ℂ) • U₁ x =
              ((κ * lamMin - ∑ l : Fin Ntilde, ‖wOf x l‖ ^ 2 : ℝ) : ℂ) • U₁ x := by
            ext i j
            simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Complex.ofReal_sub]
            ring
          rw [hsub]
          exact (posSemidef_outerSelf (uOf x)).smul
            (RCLike.ofReal_nonneg.mpr (sub_nonneg.mpr ((hw_norm_sq x).trans_eq hND)))
        · let wStar : Fin Ntilde → ℂ := fun j ↦ star (wOf x j)
          have hBhB : (B₂ x)ᴴ * B₂ x =
              ((∑ l : Fin Ntilde, ‖uOf x l‖ ^ 2 : ℝ) : ℂ) • outerSelf wStar := by
            ext i j
            simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, B₂, outerProd_apply,
              outerSelf_apply, wStar, Matrix.smul_apply, smul_eq_mul, Complex.ofReal_sum,
              Finset.sum_mul]
            refine Finset.sum_congr rfl fun l _ ↦ ?_
            have hl : ((‖uOf x l‖ ^ 2 : ℝ) : ℂ) = star (uOf x l) * uOf x l := by
              rw [Complex.star_def, Complex.conj_mul']
              norm_cast
            rw [hl, star_mul, star_star]
            ring
          have hw_one : outerSelf wStar ≤ ((κ * lamMin : ℝ) : ℂ) • 1 := by
            rw [Matrix.le_iff]
            have hherm : (((κ * lamMin : ℝ) : ℂ) • (1 : Matrix (Fin Ntilde) (Fin Ntilde) ℂ) -
                outerSelf wStar).IsHermitian := by
              rw [Matrix.IsHermitian, Matrix.conjTranspose_sub, Matrix.conjTranspose_smul,
                Matrix.conjTranspose_one, (isHermitian_outerSelf wStar).eq]
              simp
            refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hherm fun v ↦ ?_
            have hcs : ‖∑ j : Fin Ntilde, star (wStar j) * v j‖ ^ 2 ≤
                (κ * lamMin) * ∑ j : Fin Ntilde, ‖v j‖ ^ 2 := by
              calc
                ‖∑ j : Fin Ntilde, star (wStar j) * v j‖ ^ 2
                    ≤ (∑ j : Fin Ntilde, ‖star (wStar j) * v j‖) ^ 2 :=
                      pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2
                _ = (∑ j : Fin Ntilde, ‖wOf x j‖ * ‖v j‖) ^ 2 := by
                      simp only [norm_mul, norm_star, wStar]
                _ ≤ (∑ j : Fin Ntilde, ‖wOf x j‖ ^ 2) * ∑ j : Fin Ntilde, ‖v j‖ ^ 2 :=
                      Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j ↦ ‖wOf x j‖)
                        (fun j ↦ ‖v j‖)
                _ ≤ (κ * lamMin) * ∑ j : Fin Ntilde, ‖v j‖ ^ 2 :=
                      mul_le_mul_of_nonneg_right ((hw_norm_sq x).trans_eq hND)
                        (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
            have hval : star v ⬝ᵥ
                ((((κ * lamMin : ℝ) : ℂ) • (1 : Matrix (Fin Ntilde) (Fin Ntilde) ℂ) -
                  outerSelf wStar) *ᵥ v) =
                (((κ * lamMin) * ∑ j : Fin Ntilde, ‖v j‖ ^ 2 -
                  ‖∑ j : Fin Ntilde, star (wStar j) * v j‖ ^ 2 : ℝ) : ℂ) := by
              rw [Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec, Matrix.one_mulVec,
                dotProduct_smul, smul_eq_mul]
              have hvv : star v ⬝ᵥ v = ((∑ j : Fin Ntilde, ‖v j‖ ^ 2 : ℝ) : ℂ) := by
                simp only [dotProduct, Pi.star_apply, Complex.star_def, Complex.conj_mul',
                  Complex.ofReal_sum, Complex.ofReal_pow]
              have houter : star v ⬝ᵥ (outerSelf wStar *ᵥ v) =
                  ((‖∑ j : Fin Ntilde, star (wStar j) * v j‖ ^ 2 : ℝ) : ℂ) := by
                rw [Complex.sq_norm, Complex.normSq_eq_conj_mul_self, starRingEnd_apply, star_sum]
                simp only [dotProduct, Matrix.mulVec, outerSelf_apply, Pi.star_apply,
                  Finset.sum_mul, Finset.mul_sum]
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
                simp_rw [star_mul, star_star]
                ring
              rw [hvv, houter, Complex.ofReal_sub, Complex.ofReal_mul]
              push_cast
              rfl
            rw [hval]
            exact Complex.zero_le_real.mpr (sub_nonneg.mpr hcs)
          have h1 : (B₂ x)ᴴ * B₂ x ≤ (κ : ℂ) • outerSelf wStar := by
            rw [hBhB, Matrix.le_iff]
            have hsub : (κ : ℂ) • outerSelf wStar -
                ((∑ l : Fin Ntilde, ‖uOf x l‖ ^ 2 : ℝ) : ℂ) • outerSelf wStar =
                ((κ - ∑ l : Fin Ntilde, ‖uOf x l‖ ^ 2 : ℝ) : ℂ) • outerSelf wStar := by
              ext i j
              simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Complex.ofReal_sub]
              ring
            rw [hsub]
            exact (posSemidef_outerSelf wStar).smul
              (RCLike.ofReal_nonneg.mpr (sub_nonneg.mpr (hu_norm_sq x)))
          have h2 : (κ : ℂ) • outerSelf wStar ≤ ((κ ^ 2 * lamMin : ℝ) : ℂ) • 1 := by
            rw [Matrix.le_iff] at hw_one ⊢
            have hsm : ((κ ^ 2 * lamMin : ℝ) : ℂ) • (1 : Matrix (Fin Ntilde) (Fin Ntilde) ℂ) -
                (κ : ℂ) • outerSelf wStar =
                (κ : ℂ) • (((κ * lamMin : ℝ) : ℂ) • 1 - outerSelf wStar) := by
              ext i j
              simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Complex.ofReal_mul,
                Complex.ofReal_pow]
              ring
            rw [hsm]
            exact hw_one.smul (RCLike.ofReal_nonneg.mpr hκ_pos.le)
          exact h1.trans h2
      have hsq_le : ∫ x, R₂ x ^ 2 ∂μ ≤ (κ ^ 2 * lamMin) • (1 : Matrix d₂ d₂ ℝ) := by
        have hint_top : Integrable (fun x ↦ topBlockCLM (U₁ x) + botConst) μ :=
          (topBlockCLM.integrable_comp hU₁_int).add (integrable_const _)
        have hle1 := integral_le_of_ae_le μ hR2_sq_int hint_top (Eventually.of_forall hpw)
        rw [integral_add (topBlockCLM.integrable_comp hU₁_int) (integrable_const _),
          ContinuousLinearMap.integral_comp_comm topBlockCLM hU₁_int, hEU₁,
          integral_const, Measure.real, measure_univ, ENNReal.toReal_one, one_smul] at hle1
        have htop_bot : topBlockCLM 1 + botConst ≤ (κ ^ 2 * lamMin) • (1 : Matrix d₂ d₂ ℝ) := by
          have hsum_eq : topBlockCLM 1 + botConst =
              (Matrix.fromBlocks
                (((κ * lamMin : ℝ) : ℂ) • (1 : Matrix (Fin Ntilde) (Fin Ntilde) ℂ)) 0 0
                (((κ ^ 2 * lamMin : ℝ) : ℂ) • 1)).realify := by
            change (Matrix.fromBlocks
              (((κ * lamMin : ℝ) : ℂ) • (1 : Matrix (Fin Ntilde) (Fin Ntilde) ℂ)) 0 0 0).realify +
              (Matrix.fromBlocks 0 0 0 (((κ ^ 2 * lamMin : ℝ) : ℂ) • 1)).realify = _
            rw [← Matrix.realify_add]
            congr 1
            ext (i | i) (j | j) <;> simp
          have hid_eq : (κ ^ 2 * lamMin) • (1 : Matrix d₂ d₂ ℝ) =
              (Matrix.fromBlocks
                (((κ ^ 2 * lamMin : ℝ) : ℂ) • (1 : Matrix (Fin Ntilde) (Fin Ntilde) ℂ))
                0 0 (((κ ^ 2 * lamMin : ℝ) : ℂ) • 1)).realify := by
            rw [← Matrix.realify_one (𝕜 := ℂ), ← Matrix.realify_smul]
            congr 1
            ext (i | i) (j | j) <;> simp [Matrix.one_apply, Complex.real_smul]
          rw [hsum_eq, hid_eq]
          refine realify_fromBlocks_le ?_ le_rfl
          rw [Matrix.le_iff]
          have hsub : ((κ ^ 2 * lamMin : ℝ) : ℂ) • (1 : Matrix (Fin Ntilde) (Fin Ntilde) ℂ) -
              ((κ * lamMin : ℝ) : ℂ) • 1 =
              (((κ ^ 2 - κ) * lamMin : ℝ) : ℂ) • 1 := by
            ext i j
            simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Complex.ofReal_sub,
              Complex.ofReal_mul, Complex.ofReal_pow]
            ring
          rw [hsub]
          exact Matrix.PosDef.one.posSemidef.smul
            (RCLike.ofReal_nonneg.mpr (mul_nonneg (by nlinarith) hlam.le))
        exact hle1.trans htop_bot
      rw [hcomp]
      have hcomb := hcent.trans hsq_le
      rw [Matrix.le_iff] at hcomb ⊢
      have hsm : (v₂ / m) • (1 : Matrix d₂ d₂ ℝ) -
          ((m : ℝ)⁻¹ ^ 2) • ∫ x, (R₂ x - E₂) ^ 2 ∂μ =
          ((m : ℝ)⁻¹ ^ 2) • ((κ ^ 2 * lamMin) • (1 : Matrix d₂ d₂ ℝ) -
            ∫ x, (R₂ x - E₂) ^ 2 ∂μ) := by
        ext i j
        simp only [v₂, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
        ring
      rw [hsm]
      exact hcomb.smul (sq_nonneg _)
    calc
      ∑ k : Fin m, ∫ ω, Z₂ k ω ^ 2 ∂P_prob
          ≤ ∑ _k : Fin m, (v₂ / m) • (1 : Matrix d₂ d₂ ℝ) :=
            Finset.sum_le_sum fun k _ ↦ hterm k
      _ = v₂ • (1 : Matrix d₂ d₂ ℝ) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
              ← Nat.cast_smul_eq_nsmul ℝ m, smul_smul, mul_div_cancel₀ _ hm_pos_r.ne']
  let b₂ : ℝ := 2 * κ * Real.sqrt lamMin / m
  have hs₂_pos : 0 < s₂ := by positivity
  have htail₂_exp : 4 * (Fintype.card d₂ : ℝ) *
      Real.exp (-(s₂ ^ 2 / 2) / (v₂ + b₂ * s₂ / 3)) ≤ rho := by
    have hcard₂ : (Fintype.card d₂ : ℝ) = 4 * Ntilde := by
      simp [d₂, d₁]
      ring
    have hexp_le : (8 / 3) * L ≤ (s₂ ^ 2 / 2) / (v₂ + b₂ * s₂ / 3) := by
      have hs₂_sq : s₂ ^ 2 / 2 = (32 / 9) * v₂ * L := by
        simp only [s₂, v₂, t]
        rw [mul_pow, mul_pow, mul_pow, mul_pow, Real.sq_sqrt hlam.le, hc_sq,
          Real.sq_sqrt (by positivity)]
        ring
      have hbs : b₂ * s₂ / 3 = (4 / 3) * v₂ * c * t := by
        simp only [b₂, s₂, v₂]
        have hsq : Real.sqrt lamMin * Real.sqrt lamMin = lamMin := Real.mul_self_sqrt hlam.le
        calc
          2 * κ * Real.sqrt lamMin / ↑m * (2 * κ * Real.sqrt lamMin * (c * t)) / 3
              = (4 * κ ^ 2 * (Real.sqrt lamMin * Real.sqrt lamMin) / ↑m) * c * t / 3 := by ring
          _ = 4 / 3 * (κ ^ 2 * lamMin / ↑m) * c * t := by rw [hsq]; ring
      have hct : c * t ≤ 1 / 4 := by
        calc
          c * t ≤ 1 * (1 / 4) := mul_le_mul hc_lt_one.le ht_le ht_pos.le zero_le_one
          _ = 1 / 4 := one_mul _
      have hct_mul : v₂ * (c * t) ≤ v₂ * (1 / 4) :=
        mul_le_mul_of_nonneg_left hct hv₂_pos.le
      have hden_le : v₂ + b₂ * s₂ / 3 ≤ (4 / 3) * v₂ := by
        rw [hbs]
        linarith
      have hden_pos : 0 < v₂ + b₂ * s₂ / 3 := by positivity
      calc
        (8 / 3) * L = ((32 / 9) * v₂ * L) / ((4 / 3) * v₂) := by
              field_simp [hv₂_pos.ne']
              ring
        _ ≤ (s₂ ^ 2 / 2) / (v₂ + b₂ * s₂ / 3) := by
              rw [hs₂_sq]
              exact div_le_div_of_nonneg_left (by positivity) hden_pos hden_le
    have hexp23 : Real.exp (-(2 / 3) * L) < 1 / 2 := by
      have hlog_lt : Real.log 2 < (2 / 3) * L := by
        have h32 : 3 * Real.log 2 < 2 * L := by
          rw [← Real.log_rpow zero_lt_two 3, ← Real.log_rpow (by positivity) 2]
          refine Real.log_lt_log (by norm_num) ?_
          norm_num
          nlinarith
        linarith
      calc
        Real.exp (-(2 / 3) * L) < Real.exp (-Real.log 2) := Real.exp_lt_exp.mpr (by linarith)
        _ = 1 / 2 := by rw [Real.exp_neg, Real.exp_log zero_lt_two, one_div]
    rw [hcard₂]
    have h16 : 4 * (4 * (Ntilde : ℝ)) = 16 * Ntilde := by ring
    calc
      4 * (4 * (Ntilde : ℝ)) * Real.exp (-(s₂ ^ 2 / 2) / (v₂ + b₂ * s₂ / 3))
          = 16 * Ntilde * Real.exp (-(s₂ ^ 2 / 2) / (v₂ + b₂ * s₂ / 3)) := by rw [h16]
      _ ≤ 16 * Ntilde * Real.exp (-(8 / 3) * L) := by
            refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
            rw [neg_div, neg_mul]
            exact neg_le_neg hexp_le
      _ = 16 * Ntilde * (Real.exp (-L)) ^ 2 * Real.exp (-(2 / 3) * L) := by
            rw [← Real.exp_nat_mul, mul_assoc (16 * (Ntilde : ℝ)), ← Real.exp_add]
            ring_nf
      _ = 16 * Ntilde * (rho / (2 * Ntilde)) ^ 2 * Real.exp (-(2 / 3) * L) := by
            rw [Real.exp_neg, Real.exp_log (by positivity), inv_div]
      _ ≤ 16 * Ntilde * (rho / (2 * Ntilde)) ^ 2 * (1 / 2) :=
            mul_le_mul_of_nonneg_left hexp23.le (by positivity)
      _ = 2 * rho * (rho / Ntilde) := by
            field_simp [(by positivity : (Ntilde : ℝ) ≠ 0)]
            ring
      _ ≤ 2 * rho * (1 / 2) :=
            mul_le_mul_of_nonneg_left
              (by rw [div_le_iff₀ (Nat.cast_pos.mpr hNtilde)]; linarith) (by positivity)
      _ = rho := by ring
  have : Nonempty d₂ := ⟨Sum.inl (Sum.inl ⟨0, hNtilde⟩)⟩
  exact bernstein_tail_le_rho_of_le hZ₂_ind (fun k ↦ (hZ₂_meas k).aemeasurable)
    (by positivity) hZ₂_symm hZ₂_mean hZ₂_bdd hv₂_pos hZ₂_sq_le hs₂_pos htail₂_exp

/-- Strict-inequality variant of `edmd_concentration` on the empirical EDMD residual. -/
theorem edmd_concentration_lt {M : Type*} [MeasurableSpace M] (μ : Measure M)
    [IsProbabilityMeasure μ] (F : M → M) (hF : Measurable F)
    {C : ℝ≥0∞} (hC : C ≠ ∞) (hmap : μ.map F ≤ C • μ)
    {Ntilde : ℕ} (hNtilde : 0 < Ntilde) (ψ : Fin Ntilde → M → ℂ)
    (hψ_meas : ∀ i, Measurable (ψ i)) {D : ℝ} (hD : 0 < D)
    (hψ_bdd : ∀ i x, ‖ψ i x‖ ≤ D) (hψF_bdd : ∀ i x, ‖ψ i (F x)‖ ≤ D)
    (hlin : LinearIndependent ℂ (dictLp μ ψ hψ_meas hψ_bdd))
    {rho : ℝ} (hrho0 : 0 < rho) (hrho1 : rho < 1 / 2)
    {Ω : Type*} [MeasurableSpace Ω] (P_prob : Measure Ω) [IsProbabilityMeasure P_prob]
    {m : ℕ} (X : Fin m → Ω → M) (hX_ind : iIndepFun X P_prob)
    (hX_meas : ∀ k, Measurable (X k)) (hX_dist : ∀ k, P_prob.map (X k) = μ)
    (hm : (32 * (Ntilde : ℝ) ^ 2 * D ^ 4 /
        (popGramMinEig μ (dictLp μ ψ hψ_meas hψ_bdd) hNtilde) ^ 2) *
        Real.log (2 * Ntilde / rho) ≤ m) :
    let ψL2 := dictLp μ ψ hψ_meas hψ_bdd
    let lamMin := popGramMinEig μ ψL2 hNtilde
    let G := popGramMatrix μ ψL2
    let K_pop := popEdmdMatrix μ ψL2 (koopmanOp F hF hC hmap)
    let epsM := edmdConcConst Ntilde D lamMin (l2OpNorm G) *
      Real.sqrt (2 * Real.log (2 * Ntilde / rho) / m)
    1 - 2 * rho ≤
      P_prob.real {ω | Function.Injective (evalMatrix ψ (fun k ↦ X k ω)).mulVec ∧
        linftyOpNorm (edmdMatrix ψ F (fun k ↦ X k ω) - K_pop)ᵀ < epsM} := by
  intro ψL2 lamMin G K_pop epsM
  let hG := isHermitian_popGramMatrix μ ψL2
  let A := popCrossMatrix ψL2 (koopmanOp F hF hC hmap)
  have hlam : 0 < lamMin := popGramMinEig_pos μ ψL2 hNtilde hlin
  have hle_eig : ∀ i, lamMin ≤ hG.eigenvalues i := fun i ↦
    Finset.inf'_le _ (Finset.mem_univ i)
  have hGpos : ∀ i, 0 < hG.eigenvalues i := fun i ↦ hlam.trans_le (hle_eig i)
  have hlam_le_D2 : lamMin ≤ D ^ 2 :=
    popGramMinEig_le_sq_of_bound μ ψL2 hNtilde fun i ↦ norm_dictLp_le μ ψ hψ_meas hD.le hψ_bdd i
  have hNtilde_ge : (1 : ℝ) ≤ Ntilde := Nat.one_le_cast.mpr hNtilde
  let κ : ℝ := Ntilde * D ^ 2 / lamMin
  have hκ_ge : 1 ≤ κ := by
    rw [le_div_iff₀ hlam, one_mul]
    calc
      lamMin ≤ D ^ 2 := hlam_le_D2
      _ = 1 * D ^ 2 := (one_mul _).symm
      _ ≤ Ntilde * D ^ 2 := mul_le_mul_of_nonneg_right hNtilde_ge (sq_nonneg D)
  have hκ_pos : 0 < κ := lt_of_lt_of_le zero_lt_one hκ_ge
  have hND_eq : (Ntilde : ℝ) * D ^ 2 = κ * lamMin := by
    simp only [κ]
    field_simp [hlam.ne']
  have hratio_gt4 : 4 < 2 * (Ntilde : ℝ) / rho := by
    rw [lt_div_iff₀ hrho0]
    linarith
  let L : ℝ := Real.log (2 * Ntilde / rho)
  have hL_pos : 0 < L := Real.log_pos (by linarith)
  have hm_ge_κ : 32 * κ ^ 2 * L ≤ m := by
    have heq : 32 * κ ^ 2 * L = (32 * (Ntilde : ℝ) ^ 2 * D ^ 4 / lamMin ^ 2) * L := by
      simp only [κ]
      ring
    rwa [heq]
  have hm_pos_r : (0 : ℝ) < m := lt_of_lt_of_le (by positivity) hm_ge_κ
  have hm_pos : 0 < m := Nat.cast_pos.mp hm_pos_r
  let t : ℝ := Real.sqrt (2 * L / m)
  have ht_pos : 0 < t := Real.sqrt_pos.mpr (by positivity)
  have hκt_le : κ * t ≤ 1 / 4 := mul_sqrt_two_log_div_le_quarter hκ_pos hL_pos hm_ge_κ
  have hsqrtκ_le : Real.sqrt κ ≤ κ :=
    (sq_le_sq₀ (Real.sqrt_nonneg _) hκ_pos.le).mp
      (by rw [Real.sq_sqrt hκ_pos.le, sq]; exact le_mul_of_one_le_left hκ_pos.le hκ_ge)
  have hsqrtκ_t_le : Real.sqrt κ * t ≤ 1 / 4 :=
    (mul_le_mul_of_nonneg_right hsqrtκ_le ht_pos.le).trans hκt_le
  let c : ℝ := 2 * Real.sqrt 2 / 3
  have hc_pos : 0 < c := by positivity
  have hc_sq : c ^ 2 = 8 / 9 := by
    simp only [c]
    ring_nf
    norm_num
  have hc_lt_one : c < 1 := by nlinarith [sq_nonneg c]
  let uOf : M → Fin Ntilde → ℂ := fun x ↦ gramInvSqrt hG *ᵥ fun i ↦ star (ψ i x)
  let wOf : M → Fin Ntilde → ℂ := fun x ↦ fun j ↦ ψ j (F x)
  have hu_norm_sq : ∀ x : M, ∑ i : Fin Ntilde, ‖uOf x i‖ ^ 2 ≤ κ := fun x ↦ by
    calc
      ∑ i : Fin Ntilde, ‖uOf x i‖ ^ 2
          ≤ lamMin⁻¹ * ∑ i : Fin Ntilde, ‖star (ψ i x)‖ ^ 2 :=
            sum_norm_sq_gramInvSqrt_mulVec_le hG hlam hle_eig _
      _ ≤ lamMin⁻¹ * ∑ _i : Fin Ntilde, D ^ 2 := by
            refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_)
              (inv_nonneg.mpr hlam.le)
            rw [norm_star]
            exact pow_le_pow_left₀ (norm_nonneg _) (hψ_bdd i x) 2
      _ = κ := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, κ]
            ring
  have hw_norm_sq : ∀ x : M, ∑ j : Fin Ntilde, ‖wOf x j‖ ^ 2 ≤ Ntilde * D ^ 2 := fun x ↦ by
    calc
      ∑ j : Fin Ntilde, ‖wOf x j‖ ^ 2
          ≤ ∑ _j : Fin Ntilde, D ^ 2 :=
            Finset.sum_le_sum fun j _ ↦ pow_le_pow_left₀ (norm_nonneg _) (hψF_bdd j x) 2
      _ = Ntilde * D ^ 2 := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hu_meas : ∀ i : Fin Ntilde, Measurable (fun x ↦ uOf x i) := fun i ↦ by
    simp only [uOf, Matrix.mulVec, dotProduct]
    exact Finset.measurable_sum Finset.univ fun j _ ↦
      measurable_const.mul (continuous_star.measurable.comp (hψ_meas j))
  have hw_meas : ∀ j : Fin Ntilde, Measurable (fun x ↦ wOf x j) := fun j ↦
    (hψ_meas j).comp hF
  have hint_gram : ∀ i j : Fin Ntilde,
      (∫ x, star (ψ i x) * ψ j x ∂μ) = G i j := fun i j ↦ by
    change (∫ x, star (ψ i x) * ψ j x ∂μ) = ⟪ψL2 i, ψL2 j⟫_ℂ
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [dictLp_coeFn μ ψ hψ_meas hψ_bdd i,
      dictLp_coeFn μ ψ hψ_meas hψ_bdd j] with x hi hj
    rw [hi, hj, RCLike.inner_apply, Complex.star_def]
    ring
  have hint_cross : ∀ i j : Fin Ntilde,
      (∫ x, star (ψ i x) * ψ j (F x) ∂μ) = A i j := fun i j ↦ by
    change (∫ x, star (ψ i x) * ψ j (F x) ∂μ) = ⟪ψL2 i, koopmanOp F hF hC hmap (ψL2 j)⟫_ℂ
    rw [L2.inner_def]
    have hmem : MemLp (ψ j) 2 μ :=
      MemLp.of_bound (p := 2) (μ := μ) (hψ_meas j).aestronglyMeasurable D
        (Eventually.of_forall (hψ_bdd j))
    have hcomp := memLp_comp_of_map_le_smul hF hC hmap hmem
    have hj_eq : ⇑(koopmanOp F hF hC hmap (ψL2 j)) =ᵐ[μ] fun x ↦ ψ j (F x) := by
      change ⇑(koopmanOp F hF hC hmap (hmem.toLp (ψ j))) =ᵐ[μ] ψ j ∘ F
      rw [← toLp_comp_eq_koopmanOp hF hC hmap hmem]
      exact hcomp.coeFn_toLp
    refine integral_congr_ae ?_
    filter_upwards [dictLp_coeFn μ ψ hψ_meas hψ_bdd i, hj_eq] with x hi hj
    rw [hi, hj, RCLike.inner_apply, Complex.star_def]
    ring
  have hint_outerSelf : ∀ i j : Fin Ntilde,
      (∫ x, outerSelf (uOf x) i j ∂μ) = (1 : Matrix (Fin Ntilde) (Fin Ntilde) ℂ) i j :=
    fun i j ↦ by
      have hsub : ∀ x : M, outerSelf (uOf x) i j =
          ∑ a : Fin Ntilde, ∑ b : Fin Ntilde,
            gramInvSqrt hG i a * (star (ψ a x) * ψ b x) * gramInvSqrt hG b j := fun x ↦ by
        simp only [outerSelf_apply, uOf, Matrix.mulVec, dotProduct,
          star_sum, star_mul, Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
        have hhb : star (gramInvSqrt hG j b) = gramInvSqrt hG b j := by
          simpa [Matrix.conjTranspose_apply] using
            congrFun (congrFun (isHermitian_gramInvSqrt hG).eq b) j
        rw [hhb, star_star]
        ring
      simp_rw [hsub]
      have hint_ab : ∀ a b : Fin Ntilde,
          Integrable (fun x ↦ gramInvSqrt hG i a * (star (ψ a x) * ψ b x) * gramInvSqrt hG b j)
            μ := fun a b ↦
        Integrable.of_bound
          ((measurable_const.mul ((continuous_star.measurable.comp (hψ_meas a)).mul
            (hψ_meas b))).mul measurable_const).aestronglyMeasurable
          (‖gramInvSqrt hG i a‖ * (D * D) * ‖gramInvSqrt hG b j‖)
          (Eventually.of_forall fun x ↦ by
            simp only [norm_mul, norm_star]
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left
                (mul_le_mul (hψ_bdd a x) (hψ_bdd b x) (norm_nonneg _) hD.le) (norm_nonneg _))
              (norm_nonneg _))
      rw [integral_finset_sum_aux μ _ _ fun a _ ↦
        integrable_finset_sum_aux μ _ _ fun b _ ↦ hint_ab a b]
      simp_rw [integral_finset_sum_aux μ _ _ fun b _ ↦ hint_ab _ b]
      have hsum_eq : (∑ a : Fin Ntilde, ∑ b : Fin Ntilde,
          ∫ x, gramInvSqrt hG i a * (star (ψ a x) * ψ b x) * gramInvSqrt hG b j ∂μ) =
          (gramInvSqrt hG * G * gramInvSqrt hG) i j := by
        simp only [Matrix.mul_apply, Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun a _ ↦ ?_
        rw [integral_mul_const, integral_const_mul, hint_gram a b]
      rw [hsum_eq, gramInvSqrt_mul_gram_mul_gramInvSqrt hG hGpos]
  have hint_outerProd : ∀ i j : Fin Ntilde,
      (∫ x, outerProd (uOf x) (wOf x) i j ∂μ) = (gramInvSqrt hG * A) i j := fun i j ↦ by
    have hsub : ∀ x : M, outerProd (uOf x) (wOf x) i j =
        ∑ a : Fin Ntilde, gramInvSqrt hG i a * (star (ψ a x) * ψ j (F x)) := fun x ↦ by
      simp only [outerProd_apply, uOf, wOf, Matrix.mulVec, dotProduct, Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      ring
    simp_rw [hsub]
    have hint_a : ∀ a : Fin Ntilde,
        Integrable (fun x ↦ gramInvSqrt hG i a * (star (ψ a x) * ψ j (F x))) μ := fun a ↦
      Integrable.of_bound
        (measurable_const.mul ((continuous_star.measurable.comp (hψ_meas a)).mul
          ((hψ_meas j).comp hF))).aestronglyMeasurable
        (‖gramInvSqrt hG i a‖ * (D * D))
        (Eventually.of_forall fun x ↦ by
          simp only [norm_mul, norm_star]
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul (hψ_bdd a x) (hψF_bdd j x) (norm_nonneg _) hD.le) (norm_nonneg _))
    rw [integral_finset_sum_aux μ _ _ fun a _ ↦ hint_a a]
    simp only [Matrix.mul_apply]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [integral_const_mul, hint_cross a j]
  have hbPop : ‖gramInvSqrt hG * A‖ ≤ Real.sqrt Ntilde * D :=
    l2_opNorm_gramInvSqrt_mul_popCrossMatrix_le μ ψL2 hlin (koopmanOp F hF hC hmap)
      hD.le fun j ↦ norm_koopmanOp_dictLp_le μ F hF hC hmap ψ hψ_meas hD.le hψ_bdd hψF_bdd j
  let d₁ := Fin Ntilde ⊕ Fin Ntilde
  let d₂ := d₁ ⊕ d₁
  let Z₁ : Fin m → Ω → Matrix d₁ d₁ ℝ :=
    fun k ω ↦ ((m : ℝ)⁻¹) • ((outerSelf (uOf (X k ω))).realify - 1)
  let Z₂ : Fin m → Ω → Matrix d₂ d₂ ℝ := fun k ω ↦
    ((m : ℝ)⁻¹) • (hermRealifyCLM Ntilde (outerProd (uOf (X k ω)) (wOf (X k ω))) -
      hermRealifyCLM Ntilde (gramInvSqrt hG * A))
  let s₁ : ℝ := 2 * Real.sqrt κ * (c * t)
  let s₂ : ℝ := 2 * κ * Real.sqrt lamMin * (c * t)
  have hs₁_pos : 0 < s₁ := by positivity
  have hs₂_pos : 0 < s₂ := by positivity
  have hs₁_half : s₁ ≤ 1 / 2 := by
    calc
      s₁ = 2 * c * (Real.sqrt κ * t) := by ring
      _ ≤ 2 * 1 * (1 / 4) := by
          refine mul_le_mul (mul_le_mul_of_nonneg_left hc_lt_one.le zero_le_two)
            hsqrtκ_t_le (by positivity) (by norm_num)
      _ = 1 / 2 := by norm_num
  have hprob₁ : P_prob.real {ω | s₁ ≤ ‖∑ k : Fin m, Z₁ k ω‖} ≤ rho :=
    gram_bernstein_prob_le μ P_prob hNtilde hκ_ge hrho0 hrho1 hm_ge_κ uOf hu_meas hu_norm_sq
      hint_outerSelf X hX_ind hX_meas hX_dist
  have hprob₂ : P_prob.real {ω | s₂ ≤ ‖∑ k : Fin m, Z₂ k ω‖} ≤ rho :=
    cross_bernstein_prob_le μ P_prob hNtilde hD hlam hκ_ge hND_eq hrho0 hrho1 hm_ge_κ uOf wOf
      (gramInvSqrt hG * A) hu_meas hw_meas hu_norm_sq hw_norm_sq hbPop hint_outerSelf
      hint_outerProd X hX_ind hX_meas hX_dist
  have hZ₁_meas : ∀ k, Measurable (Z₁ k) := fun k ↦ by
    have hU₁ : Measurable (fun x ↦ outerSelf (uOf x)) :=
      measurable_pi_iff.mpr fun i ↦ measurable_pi_iff.mpr fun j ↦
        (hu_meas i).mul (continuous_star.measurable.comp (hu_meas j))
    exact (((realifyCLM Ntilde).continuous.measurable.comp hU₁).comp
      (hX_meas k) |>.sub_const (1 : Matrix d₁ d₁ ℝ)).const_smul ((m : ℝ)⁻¹)
  have hZ₂_meas : ∀ k, Measurable (Z₂ k) := fun k ↦ by
    have hB₂ : Measurable (fun x ↦ outerProd (uOf x) (wOf x)) :=
      measurable_pi_iff.mpr fun i ↦ measurable_pi_iff.mpr fun j ↦ (hu_meas i).mul (hw_meas j)
    exact (((hermRealifyCLM Ntilde).continuous.measurable.comp hB₂).comp
      (hX_meas k) |>.sub_const _).const_smul ((m : ℝ)⁻¹)
  let Bad₁ : Set Ω := {ω | s₁ ≤ ‖∑ k : Fin m, Z₁ k ω‖}
  let Bad₂ : Set Ω := {ω | s₂ ≤ ‖∑ k : Fin m, Z₂ k ω‖}
  let Good₀ : Set Ω := {ω | ‖∑ k : Fin m, Z₁ k ω‖ < s₁ ∧ ‖∑ k : Fin m, Z₂ k ω‖ < s₂}
  have hGood₀_meas : MeasurableSet Good₀ := by
    have hm1 : Measurable (fun ω ↦ ‖∑ k : Fin m, Z₁ k ω‖) :=
      continuous_norm.measurable.comp (Finset.measurable_sum Finset.univ fun k _ ↦ hZ₁_meas k)
    have hm2 : Measurable (fun ω ↦ ‖∑ k : Fin m, Z₂ k ω‖) :=
      continuous_norm.measurable.comp (Finset.measurable_sum Finset.univ fun k _ ↦ hZ₂_meas k)
    exact (hm1 measurableSet_Iio).inter (hm2 measurableSet_Iio)
  have hcompl : Good₀ᶜ = Bad₁ ∪ Bad₂ := by
    ext ω
    change ¬(‖∑ k : Fin m, Z₁ k ω‖ < s₁ ∧ ‖∑ k : Fin m, Z₂ k ω‖ < s₂) ↔
      s₁ ≤ ‖∑ k : Fin m, Z₁ k ω‖ ∨ s₂ ≤ ‖∑ k : Fin m, Z₂ k ω‖
    rw [not_and_or, not_lt, not_lt]
  have hGood₀_prob : 1 - 2 * rho ≤ P_prob.real Good₀ := by
    have hadd_enn : P_prob Good₀ + P_prob Good₀ᶜ = 1 := by
      rw [measure_add_measure_compl hGood₀_meas, measure_univ]
    have hadd_real : P_prob.real Good₀ + P_prob.real Good₀ᶜ = 1 := by
      rw [Measure.real, Measure.real,
        ← ENNReal.toReal_add (measure_ne_top P_prob Good₀) (measure_ne_top P_prob Good₀ᶜ),
        hadd_enn, ENNReal.toReal_one]
    have hunion : P_prob.real Good₀ᶜ ≤ 2 * rho := by
      rw [hcompl]
      exact (measureReal_union_le Bad₁ Bad₂).trans
        ((add_le_add hprob₁ hprob₂).trans_eq (two_mul rho).symm)
    exact (sub_le_sub_left hunion 1).trans_eq (eq_sub_of_add_eq hadd_real).symm
  refine hGood₀_prob.trans (measureReal_mono (fun ω hω ↦ ?_) (measure_ne_top P_prob _))
  rcases hω with ⟨hω₁, hω₂⟩
  let xSamp : Fin m → M := fun k ↦ X k ω
  let Xmat : Matrix (Fin m) (Fin Ntilde) ℂ := evalMatrix ψ xSamp
  let Ymat : Matrix (Fin m) (Fin Ntilde) ℂ := evalMatrix ψ (F ∘ xSamp)
  let φ : Fin m → Fin Ntilde → ℂ := fun k i ↦ star (ψ i (xSamp k))
  have hXX : Xmatᴴ * Xmat = ∑ k : Fin m, outerSelf (φ k) := by
    ext i j
    simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Xmat,
      evalMatrix_apply, outerSelf_apply, φ, star_star]
  have hXY : Xmatᴴ * Ymat = ∑ k : Fin m, outerProd (φ k) (wOf (xSamp k)) := by
    ext i j
    simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Xmat, Ymat,
      evalMatrix_apply, Function.comp_apply, outerProd_apply, φ, wOf]
  have houterS : ∀ k : Fin m,
      gramInvSqrt hG * outerSelf (φ k) * gramInvSqrt hG = outerSelf (uOf (xSamp k)) := fun k ↦ by
    ext i j
    simp only [Matrix.mul_apply, outerSelf_apply, uOf, Matrix.mulVec, dotProduct,
      star_sum, star_mul, Finset.sum_mul, Finset.mul_sum, φ]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
    have hha : star (gramInvSqrt hG j a) = gramInvSqrt hG a j := by
      simpa [Matrix.conjTranspose_apply] using
        congrFun (congrFun (isHermitian_gramInvSqrt hG).eq a) j
    rw [hha, star_star]
    ring
  have houterP : ∀ k : Fin m,
      gramInvSqrt hG * outerProd (φ k) (wOf (xSamp k)) =
        outerProd (uOf (xSamp k)) (wOf (xSamp k)) := fun k ↦ by
    ext i j
    simp only [Matrix.mul_apply, outerProd_apply, uOf, Matrix.mulVec, dotProduct,
      Finset.sum_mul, mul_assoc, φ]
  have hm_inv : ((Complex.ofReal (m : ℝ))⁻¹) = Complex.ofReal ((m : ℝ)⁻¹) :=
    (Complex.ofReal_inv (m : ℝ)).symm
  have hGhat_eq : (gramInvSqrt hG * (((m : ℝ)⁻¹ : ℂ) • (Xmatᴴ * Xmat)) *
      gramInvSqrt hG - 1).realify = ∑ k : Fin m, Z₁ k ω := by
    have hmat : gramInvSqrt hG * (((m : ℝ)⁻¹ : ℂ) • (Xmatᴴ * Xmat)) * gramInvSqrt hG - 1 =
        ∑ k : Fin m, ((m : ℝ)⁻¹) • (outerSelf (uOf (xSamp k)) - 1) := by
      rw [hXX, Finset.smul_sum, Matrix.mul_sum, Matrix.sum_mul]
      have hsum1 : (∑ _k : Fin m, ((m : ℝ)⁻¹ : ℂ) • (1 : Matrix (Fin Ntilde) (Fin Ntilde) ℂ)) =
          1 := by
        rw [← Finset.sum_smul, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        simp [(Nat.cast_pos.mpr hm_pos).ne']
      conv_lhs => rw [← hsum1, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Matrix.mul_smul, Matrix.smul_mul, houterS k, smul_sub, hm_inv, Complex.coe_smul,
        Complex.coe_smul]
    rw [hmat]
    change realifyCLM Ntilde
      (∑ k : Fin m, ((m : ℝ)⁻¹) • (outerSelf (uOf (xSamp k)) - 1)) = ∑ k : Fin m, Z₁ k ω
    have hterm : ∀ k : Fin m,
        realifyCLM Ntilde (((m : ℝ)⁻¹) • (outerSelf (uOf (xSamp k)) - 1)) = Z₁ k ω := fun k ↦ by
      rw [(realifyCLM Ntilde).map_smul, map_sub,
        show realifyCLM Ntilde 1 = 1 from Matrix.realify_one]
      rfl
    have hsum_clm : ∀ s : Finset (Fin m),
        realifyCLM Ntilde (∑ k ∈ s, ((m : ℝ)⁻¹) • (outerSelf (uOf (xSamp k)) - 1)) =
          ∑ k ∈ s, Z₁ k ω := fun s ↦ by
      induction s using Finset.induction with
      | empty =>
        rw [Finset.sum_empty, Finset.sum_empty]
        exact (realifyCLM Ntilde).map_zero
      | @insert k s hk ih =>
        rw [Finset.sum_insert hk, Finset.sum_insert hk, map_add, hterm, ih]
    exact hsum_clm Finset.univ
  have hAhat_eq : ((gramInvSqrt hG * (((m : ℝ)⁻¹ : ℂ) • (Xmatᴴ * Ymat)) -
      gramInvSqrt hG * A).hermitize).realify = ∑ k : Fin m, Z₂ k ω := by
    have hmat : gramInvSqrt hG * (((m : ℝ)⁻¹ : ℂ) • (Xmatᴴ * Ymat)) - gramInvSqrt hG * A =
        ∑ k : Fin m, ((m : ℝ)⁻¹) • (outerProd (uOf (xSamp k)) (wOf (xSamp k)) -
          gramInvSqrt hG * A) := by
      rw [hXY, Finset.smul_sum, Matrix.mul_sum]
      have hsumA : (∑ _k : Fin m, ((m : ℝ)⁻¹ : ℂ) • (gramInvSqrt hG * A)) =
          gramInvSqrt hG * A := by
        rw [← Finset.sum_smul, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        simp [(Nat.cast_pos.mpr hm_pos).ne']
      conv_lhs => rw [← hsumA, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Matrix.mul_smul, houterP k, smul_sub, hm_inv, Complex.coe_smul, Complex.coe_smul]
    rw [hmat]
    change hermRealifyCLM Ntilde
      (∑ k : Fin m, ((m : ℝ)⁻¹) • (outerProd (uOf (xSamp k)) (wOf (xSamp k)) -
        gramInvSqrt hG * A)) = ∑ k : Fin m, Z₂ k ω
    have hterm : ∀ k : Fin m,
        hermRealifyCLM Ntilde (((m : ℝ)⁻¹) • (outerProd (uOf (xSamp k)) (wOf (xSamp k)) -
          gramInvSqrt hG * A)) = Z₂ k ω := fun k ↦ by
      rw [(hermRealifyCLM Ntilde).map_smul, map_sub]
    have hsum_clm : ∀ s : Finset (Fin m),
        hermRealifyCLM Ntilde
          (∑ k ∈ s, ((m : ℝ)⁻¹) • (outerProd (uOf (xSamp k)) (wOf (xSamp k)) -
            gramInvSqrt hG * A)) = ∑ k ∈ s, Z₂ k ω := fun s ↦ by
      induction s using Finset.induction with
      | empty =>
        rw [Finset.sum_empty, Finset.sum_empty]
        exact (hermRealifyCLM Ntilde).map_zero
      | @insert k s hk ih =>
        rw [Finset.sum_insert hk, Finset.sum_insert hk, map_add, hterm, ih]
    exact hsum_clm Finset.univ
  have hn1 : ‖gramInvSqrt hG * (((m : ℝ)⁻¹ : ℂ) • (Xmatᴴ * Xmat)) * gramInvSqrt hG - 1‖ ≤ s₁ := by
    rw [← l2_opNorm_realify, hGhat_eq]
    exact hω₁.le
  have hn2 : ‖gramInvSqrt hG * (((m : ℝ)⁻¹ : ℂ) • (Xmatᴴ * Ymat)) - gramInvSqrt hG * A‖ ≤ s₂ := by
    have hZ : ∑ k : Fin m, Z₂ k ω =
        ((gramInvSqrt hG * (((m : ℝ)⁻¹ : ℂ) • (Xmatᴴ * Ymat)) -
          gramInvSqrt hG * A).hermitize).realify := hAhat_eq.symm
    rw [hZ] at hω₂
    rw [← Matrix.l2_opNorm_hermitize, ← l2_opNorm_realify]
    exact hω₂.le
  obtain ⟨hinj, herr⟩ := edmd_error_of_whitened_bounds hm_pos hG hlam hle_eig A
    hbPop Xmat Ymat hs₁_pos.le hs₁_half hn1 hn2
  refine ⟨hinj, ?_⟩
  have hND : Real.sqrt Ntilde * D = Real.sqrt κ * Real.sqrt lamMin := by
    rw [← Real.sqrt_sq hD.le, ← Real.sqrt_mul (Nat.cast_nonneg Ntilde), hND_eq,
      Real.sqrt_mul hκ_pos.le]
  have hl2_le : l2OpNorm (edmdMatrix ψ F xSamp - K_pop) ≤ 8 * κ * c * t := by
    rw [l2OpNorm_eq_norm]
    refine herr.trans ?_
    rw [hND]
    have hs1_1 : 2 * s₁ + 1 ≤ 2 := add_le_of_le_sub_right
      ((mul_le_mul_of_nonneg_left hs₁_half zero_le_two).trans_eq
        (by norm_num : (2 : ℝ) * (1 / 2) = 2 - 1))
    calc
      (Real.sqrt lamMin)⁻¹ * (2 * s₁ * (Real.sqrt κ * Real.sqrt lamMin) + (2 * s₁ + 1) * s₂)
          ≤ (Real.sqrt lamMin)⁻¹ *
              (2 * s₁ * (Real.sqrt κ * Real.sqrt lamMin) + 2 * s₂) := by
            refine mul_le_mul_of_nonneg_left
              (add_le_add le_rfl (mul_le_mul_of_nonneg_right hs1_1 hs₂_pos.le))
              (by positivity)
      _ = 8 * κ * c * t := by
            simp only [s₁, s₂]
            field_simp [(Real.sqrt_pos.mpr hlam).ne']
            rw [Real.sq_sqrt hκ_pos.le]
            ring
  have heps_ge : Real.sqrt Ntilde * (8 * κ * t) ≤ epsM :=
    sqrt_mul_eight_mul_le_edmdConcConst hlam (popGramMinEig_le_l2OpNorm μ ψL2 hNtilde)
      ht_pos.le
  have heps_pos : 0 < epsM := by
    have hG_nn : 0 ≤ l2OpNorm G := by
      rw [l2OpNorm_eq_norm]
      exact norm_nonneg G
    exact mul_pos (edmdConcConst_pos hNtilde hD hlam hG_nn) ht_pos
  calc
    linftyOpNorm (edmdMatrix ψ F xSamp - K_pop)ᵀ
        ≤ Real.sqrt Ntilde * l2OpNorm (edmdMatrix ψ F xSamp - K_pop) :=
          linftyOpNorm_transpose_le_sqrt_mul_l2OpNorm _
    _ ≤ Real.sqrt Ntilde * (8 * κ * c * t) :=
          mul_le_mul_of_nonneg_left hl2_le (Real.sqrt_nonneg _)
    _ = c * (Real.sqrt Ntilde * (8 * κ * t)) := by ring
    _ ≤ c * epsM := mul_le_mul_of_nonneg_left heps_ge hc_pos.le
    _ < 1 * epsM := mul_lt_mul_of_pos_right hc_lt_one heps_pos
    _ = epsM := one_mul epsM

/-- **Finite-sample EDMD concentration**: for
`m ≥ (32 * Ntilde ^ 2 * D ^ 4 / λ_min ^ 2) * log (2 * Ntilde / ρ)` i.i.d. samples from `μ`,
with probability at least `1 - 2 * ρ` the empirical design matrix `evalMatrix ψ X` has full
column rank and `‖(K_{Ntilde, m} - K_pop)ᵀ‖_∞ ≤ C_EDMD * √(2 * log (2 * Ntilde / ρ) / m)`. -/
theorem edmd_concentration {M : Type*} [MeasurableSpace M] (μ : Measure M)
    [IsProbabilityMeasure μ] (F : M → M) (hF : Measurable F)
    {C : ℝ≥0∞} (hC : C ≠ ∞) (hmap : μ.map F ≤ C • μ)
    {Ntilde : ℕ} (hNtilde : 0 < Ntilde) (ψ : Fin Ntilde → M → ℂ)
    (hψ_meas : ∀ i, Measurable (ψ i)) {D : ℝ} (hD : 0 < D)
    (hψ_bdd : ∀ i x, ‖ψ i x‖ ≤ D) (hψF_bdd : ∀ i x, ‖ψ i (F x)‖ ≤ D)
    (hlin : LinearIndependent ℂ (dictLp μ ψ hψ_meas hψ_bdd))
    {rho : ℝ} (hrho0 : 0 < rho) (hrho1 : rho < 1 / 2)
    {Ω : Type*} [MeasurableSpace Ω] (P_prob : Measure Ω) [IsProbabilityMeasure P_prob]
    {m : ℕ} (X : Fin m → Ω → M) (hX_ind : iIndepFun X P_prob)
    (hX_meas : ∀ k, Measurable (X k)) (hX_dist : ∀ k, P_prob.map (X k) = μ)
    (hm : (32 * (Ntilde : ℝ) ^ 2 * D ^ 4 /
        (popGramMinEig μ (dictLp μ ψ hψ_meas hψ_bdd) hNtilde) ^ 2) *
        Real.log (2 * Ntilde / rho) ≤ m) :
    let ψL2 := dictLp μ ψ hψ_meas hψ_bdd
    let lamMin := popGramMinEig μ ψL2 hNtilde
    let G := popGramMatrix μ ψL2
    let K_pop := popEdmdMatrix μ ψL2 (koopmanOp F hF hC hmap)
    let epsM := edmdConcConst Ntilde D lamMin (l2OpNorm G) *
      Real.sqrt (2 * Real.log (2 * Ntilde / rho) / m)
    1 - 2 * rho ≤
      P_prob.real {ω | Function.Injective (evalMatrix ψ (fun k ↦ X k ω)).mulVec ∧
        linftyOpNorm (edmdMatrix ψ F (fun k ↦ X k ω) - K_pop)ᵀ ≤ epsM} := by
  exact (edmd_concentration_lt μ F hF hC hmap hNtilde ψ hψ_meas hD hψ_bdd hψF_bdd
    hlin hrho0 hrho1 P_prob X hX_ind hX_meas hX_dist hm).trans
    (measureReal_mono (fun ω ⟨h1, h2⟩ ↦ ⟨h1, h2.le⟩) (measure_ne_top P_prob _))

end Concentration

end Papers.arxiv_2605_24666
