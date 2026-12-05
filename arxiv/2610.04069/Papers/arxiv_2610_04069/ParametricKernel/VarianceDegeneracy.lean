module
/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Romain Azaïs, Benoît Henry, Henri Péchoux,
"Mean squared error reduction of (plug-in) look-ahead estimators for Markov chains",
arXiv:2610.04069 (v1), https://arxiv.org/abs/2610.04069. Original paper copyright (c) 2026
the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See Papers/arxiv-2610.04069/README.md.
-/

public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Papers.arxiv_2610_04069.ParametricKernel.Expansion

import PaperLib.Probability.MarkovChain.DoeblinCLT
import PaperLib.Probability.MarkovChain.PositiveRecurrence
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import TauCeti.MeasureTheory.Measure.TotalVariation.Countable

/-!
# Parametric Look-Ahead Estimators: Variance Degeneracy and Asymptotic Rate Limits

Formalizes Remark 3.3 (`rem:mse:zero`), variance ratios (`R_k`, `R_θ`), split-fraction parameters
(`α*`, `ψ⁻`, `ψ⁺`), third-moment/covariance bounds, and the shared plug-in asymptotic MSE
convergence and lower-bound infrastructure of Section 3.3 (`subsec:parametric-data-partition`) and
Appendix 2 (`appendix2.tex:204-399`) in `arXiv:2610.04069v1`.
-/

public section

noncomputable section

open Asymptotics Filter Function MeasureTheory ProbabilityTheory Set TauCeti TauCeti.Probability
open scoped BigOperators ENNReal InnerProductSpace Matrix NNReal RealInnerProductSpace
open scoped Topology

namespace Papers.arxiv_2610_04069

/-! ### 1. Remark 3.3: Characterization of Zero Asymptotic Variance -/

section Remark3_3

variable {𝒳 : Type*} [MeasurableSpace 𝒳] [Countable 𝒳] [MeasurableSingletonClass 𝒳]

private lemma geom_shift_sum {C ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (r : ℕ) :
    Summable (fun j : ℕ ↦ C * ρ ^ (j + r)) ∧
      ∑' j : ℕ, C * ρ ^ (j + r) = C * ρ ^ r / (1 - ρ) := by
  have heq : (fun j : ℕ ↦ C * ρ ^ (j + r)) = fun j ↦ (C * ρ ^ r) * ρ ^ j :=
    funext fun j ↦ by rw [pow_add]; ring
  exact ⟨heq ▸ (summable_geometric_of_lt_one hρ0 hρ1).mul_left _,
    by rw [heq, tsum_mul_left, tsum_geometric_of_lt_one hρ0 hρ1, div_eq_mul_inv]⟩

omit [Countable 𝒳] in
private lemma abs_pow_sub_pi_le {P : Kernel 𝒳 𝒳} [IsMarkovKernel P] {π : Measure 𝒳}
    [IsProbabilityMeasure π] {C ρ : ℝ} (htv : ∀ j y, tvDist ((P ^ j) y) π ≤ C * ρ ^ j)
    (j : ℕ) (x y : 𝒳) : |((P ^ j) y).real {x} - π.real {x}| ≤ C * ρ ^ j :=
  (abs_measureReal_sub_le_tvDist_div_two (by simp) (measurableSet_singleton x)).trans
    (by have := tvDist_nonneg (μ := (P ^ j) y) (ν := π); linarith [htv j y])

private lemma poissonSolution_lookAheadContrib_eq_tsum {P : Kernel 𝒳 𝒳} [IsMarkovKernel P]
    {π : Measure 𝒳} [IsProbabilityMeasure π] (hπ : P.Invariant π) (r : ℕ) (x w : 𝒳) :
    P.poissonSolution π (lookAheadContrib P r x) w =
      ∑' j : ℕ, (((P ^ (j + r)) w).real {x} - π.real {x}) := by
  let fx : 𝒳 → ℝ := ({x} : Set 𝒳).indicator 1
  have he_op (j : ℕ) (y : 𝒳) : (P ^ j).integralOp fx y = lookAheadContrib P j x y := by
    rw [Kernel.integralOp_apply, integral_indicator_one (measurableSet_singleton x),
      lookAheadContrib_def]
  rw [Kernel.poissonSolution_apply]; refine tsum_congr fun j ↦ ?_
  have hop_sub : (P ^ j).integralOp (fun y ↦ lookAheadContrib P r x y - π.real {x}) w =
      (P ^ j).integralOp (lookAheadContrib P r x) w - π.real {x} := by
    rw [Kernel.integralOp_apply, Kernel.integralOp_apply,
      integral_sub (memLp_lookAheadContrib_mu r x _ |>.integrable one_le_two) (integrable_const _),
      integral_const, probReal_univ, one_smul]
  have hop_comp : (P ^ j).integralOp (lookAheadContrib P r x) w = ((P ^ (j + r)) w).real {x} := by
    have h1 := Kernel.integralOp_comp (P ^ r) (P ^ j) (f := fx) (M := 1)
      (measurable_const.indicator (measurableSet_singleton x))
      (fun y ↦ by by_cases hy : y = x <;> simp [fx, hy]) w
    rw [← funext (he_op r), ← h1, ← Kernel.pow_add P r j, add_comm r j, he_op (j + r) w,
      lookAheadContrib_def]
  rw [integral_lookAheadContrib_eq hπ r x, hop_sub, hop_comp]

private lemma poissonSolution_lookAheadContrib_eq_zero_of_var_zero {P : Kernel 𝒳 𝒳}
    [IsMarkovKernel P] [P.IsIrreducible Measure.count] {π : Measure 𝒳} [IsProbabilityMeasure π]
    (hP : IsUniformlyErgodic P π) (hπ : P.Invariant π) {k : ℕ}
    (hvar_x : ∀ x : 𝒳, P.asymptoticVariance π (lookAheadContrib P k x) = 0) (x₀ y : 𝒳) :
    P.poissonSolution π (lookAheadContrib P k x₀) y = 0 := by
  obtain ⟨n₀, ε, ν, hn₀, hε, _, hD⟩ := hP.exists_isDoeblinMinorized
  obtain ⟨C, _, ρ, hρ0, hρ1, htv⟩ := isUniformlyErgodic_iff_forall_dirac.mp hP
  let u := fun x ↦ P.poissonSolution π (lookAheadContrib P k x)
  have hae_sing {μ : Measure 𝒳} {p : 𝒳 → Prop} (hp : ∀ᵐ z ∂μ, p z) (z : 𝒳) (hz : 0 < μ {z}) :
      p z := by_contra fun hnp ↦
    hz.ne' (measure_mono_null (Set.singleton_subset_iff.mpr hnp) (ae_iff.mp hp))
  have hsing_ae {μ : Measure 𝒳} {p : 𝒳 → Prop} (hp : ∀ z, 0 < μ {z} → p z) : ∀ᵐ z ∂μ, p z := by
    rw [ae_iff, ← Measure.sum_smul_dirac μ, Measure.sum_apply _ (Set.to_countable _).measurableSet]
    refine tsum_eq_zero_iff.mpr fun z ↦ ?_
    by_cases hz : p z
    · simp [hz]
    · simp [le_antisymm (not_lt.mp fun h ↦ hz (hp z h)) bot_le]
  have h_coboundary (x a z : 𝒳) (hp : 0 < P a {z}) : u x z = P.integralOp (u x) a :=
    hae_sing (hae_sing ((Kernel.asymptoticVariance_eq_zero_iff hD hn₀ hε hπ
      (measurable_lookAheadContrib P k x) (fun _ ↦ abs_lookAheadContrib_le_one P k x _)).mp
      (hvar_x x)) a (hπ.apply_singleton_pos_of_isIrreducible a)) z hp
  let v : ℕ → 𝒳 → ℝ := fun m ↦ P.poissonSolution π (lookAheadContrib P (m + k) x₀)
  have hv_sum_x (m : ℕ) (w : 𝒳) :
      (Summable fun x ↦ |lookAheadContrib P m x₀ x * u x w|) ∧
      (∑' x : 𝒳, |lookAheadContrib P m x₀ x * u x w| ≤ C * ρ ^ k / (1 - ρ)) ∧
      v m w = ∑' x : 𝒳, lookAheadContrib P m x₀ x * u x w := by
    let F : ℕ × 𝒳 → ℝ := fun p ↦
      lookAheadContrib P m x₀ p.2 * (((P ^ (p.1 + k)) w).real {p.2} - π.real {p.2})
    obtain ⟨hsum_geom, htsum⟩ := geom_shift_sum (C := C) hρ0 hρ1 k
    have hF_abs_le (j : ℕ) (x : 𝒳) : |F (j, x)| ≤ |((P ^ (j + k)) w).real {x} - π.real {x}| := by
      dsimp only [F]; rw [abs_mul, abs_of_nonneg (lookAheadContrib_nonneg _ _ _ _)]
      exact mul_le_of_le_one_left (abs_nonneg _) (lookAheadContrib_le_one _ _ _ _)
    have hF_abs (j : ℕ) : Summable fun x : 𝒳 ↦ |F (j, x)| :=
      (summable_abs_measureReal_singleton_sub (μ := (P ^ (j + k)) w) (ν := π)).of_nonneg_of_le
        (fun _ ↦ abs_nonneg _) (hF_abs_le j)
    have hF_j_le (j : ℕ) : ∑' x : 𝒳, |F (j, x)| ≤ C * ρ ^ (j + k) :=
      ((hF_abs j).tsum_le_tsum (hF_abs_le j) (summable_abs_measureReal_singleton_sub
        (μ := (P ^ (j + k)) w) (ν := π))).trans
        (by rw [← tvDist_eq_tsum_abs_singleton]; exact htv (j + k) w)
    have hF_outer : Summable fun j : ℕ ↦ ∑' x : 𝒳, |F (j, x)| :=
      hsum_geom.of_nonneg_of_le (fun _ ↦ tsum_nonneg fun _ ↦ abs_nonneg _) hF_j_le
    have hF_prod : Summable fun p ↦ |F p| :=
      (summable_prod_of_nonneg fun _ ↦ abs_nonneg _).mpr ⟨hF_abs, hF_outer⟩
    have hpt (x : 𝒳) : |lookAheadContrib P m x₀ x * u x w| ≤ ∑' j : ℕ, |F (j, x)| := by
      rw [abs_mul, abs_of_nonneg (lookAheadContrib_nonneg _ _ _ _)]
      have hux : |u x w| ≤ ∑' j : ℕ, |((P ^ (j + k)) w).real {x} - π.real {x}| := by
        dsimp only [u]; rw [poissonSolution_lookAheadContrib_eq_tsum hπ k x w, ← Real.norm_eq_abs]
        exact norm_tsum_le_tsum_norm (hsum_geom.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
          fun j ↦ by simpa only [Real.norm_eq_abs] using abs_pow_sub_pi_le htv (j + k) x w)
      calc lookAheadContrib P m x₀ x * |u x w|
          ≤ lookAheadContrib P m x₀ x * ∑' j : ℕ, |((P ^ (j + k)) w).real {x} - π.real {x}| :=
            mul_le_mul_of_nonneg_left hux (lookAheadContrib_nonneg _ _ _ _)
        _ = ∑' j : ℕ, |F (j, x)| := by
            rw [← tsum_mul_left]; exact tsum_congr fun j ↦ by
              dsimp only [F]; rw [abs_mul, abs_of_nonneg (lookAheadContrib_nonneg _ _ _ _)]
    have hs : Summable fun x ↦ |lookAheadContrib P m x₀ x * u x w| :=
      hF_prod.prod_symm.prod.of_nonneg_of_le (fun _ ↦ abs_nonneg _) hpt
    refine ⟨hs, (hs.tsum_le_tsum hpt hF_prod.prod_symm.prod).trans ?_, ?_⟩
    · rw [hF_prod.tsum_comm' hF_abs hF_prod.prod_symm.prod_factor]
      exact (hF_outer.tsum_le_tsum hF_j_le hsum_geom).trans_eq htsum
    · have hsum_j (j : ℕ) :
          ∑' x : 𝒳, F (j, x) = ((P ^ (j + (m + k))) w).real {x₀} - π.real {x₀} := by
        have hb := bind_pow_real_singleton P m ((P ^ (j + k)) w) x₀
        rw [show (P ^ m : Kernel 𝒳 𝒳) ∘ₘ ((P ^ (j + k)) w) = (P ^ (j + (m + k))) w by
          rw [← Kernel.comp_apply, ← Kernel.pow_add P m (j + k)]; congr 2; omega] at hb
        rw [show (fun x ↦ F (j, x)) = fun x ↦ (((P ^ (j + k)) w).real {x} - π.real {x}) *
            lookAheadContrib P m x₀ x from funext fun _ ↦ by dsimp only [F]; ring,
          tsum_sub_measureReal_mul ((P ^ (j + k)) w) π (abs_lookAheadContrib_le_one P m x₀),
          ← hb, ← bind_pow_real_singleton P m π x₀, hπ.pow_comp m]
      dsimp only [v]; rw [poissonSolution_lookAheadContrib_eq_tsum hπ (m + k) x₀ w]
      have hcomm := hF_prod.of_abs.tsum_comm' hF_prod.of_abs.prod_factor
        hF_prod.of_abs.prod_symm.prod_factor
      simp_rw [← hsum_j, ← hcomm]
      exact tsum_congr fun x ↦ by
        dsimp only [F, u]; rw [poissonSolution_lookAheadContrib_eq_tsum hπ k x w, tsum_mul_left]
  have hv_cob (m : ℕ) (a z : 𝒳) (hp : 0 < P a {z}) : v m z = P.integralOp (v m) a := by
    have hmeas_x (x : 𝒳) :
        AEStronglyMeasurable (fun w ↦ lookAheadContrib P m x₀ x * u x w) (P a) :=
      (measurable_const.mul (Kernel.measurable_poissonSolution hD hn₀ hε hπ
        (measurable_lookAheadContrib P k x)
        (fun _ ↦ abs_lookAheadContrib_le_one P k x _))).aestronglyMeasurable
    have hne_top : ∑' x : 𝒳, ∫⁻ w, ‖lookAheadContrib P m x₀ x * u x w‖ₑ ∂(P a) ≠ ⊤ := by
      rw [← lintegral_tsum fun x ↦ (hmeas_x x).eNorm]
      refine ne_of_lt ((lintegral_mono (g := fun _ ↦ ENNReal.ofReal (C * ρ ^ k / (1 - ρ)))
        fun w ↦ ?_).trans_lt (by simp [ENNReal.ofReal_lt_top]))
      simp_rw [Real.eNorm_eq_ofReal_abs,
        ← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ abs_nonneg _) (hv_sum_x m w).1]
      exact ENNReal.ofReal_le_ofReal (hv_sum_x m w).2.1
    rw [(hv_sum_x m z).2.2, Kernel.integralOp_apply,
      show v m = fun w ↦ ∑' x, lookAheadContrib P m x₀ x * u x w from
        funext fun w ↦ (hv_sum_x m w).2.2, integral_tsum hmeas_x hne_top]
    exact tsum_congr fun x ↦ by
      rw [integral_const_mul, ← Kernel.integralOp_apply, ← h_coboundary x a z hp]
  have hv_step (m : ℕ) (a : 𝒳) : P.integralOp (v m) a = v (m + 1) a := by
    have hm_raw (j : ℕ) : Integrable (fun w ↦ ((P ^ (j + (m + k))) w).real {x₀}) (P a) :=
      Integrable.of_bound (((P ^ (j + (m + k))).measurable_coe
        (measurableSet_singleton x₀)).ennreal_toReal).aestronglyMeasurable 1
        (.of_forall fun _ ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg]; exact measureReal_le_one)
    have hne_top :
        ∑' j : ℕ, ∫⁻ w, ‖((P ^ (j + (m + k))) w).real {x₀} - π.real {x₀}‖ₑ ∂(P a) ≠ ⊤ := by
      refine ne_of_lt ((_root_.tsum_le_tsum fun j ↦ (lintegral_mono (g := fun _ ↦
        ENNReal.ofReal (C * ρ ^ (j + (m + k)))) fun w ↦ by
          rw [Real.eNorm_eq_ofReal_abs]
          exact ENNReal.ofReal_le_ofReal (abs_pow_sub_pi_le htv _ x₀ w)).trans_eq
          (by rw [lintegral_const, measure_univ, mul_one])).trans_lt ?_)
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun j ↦ (abs_nonneg _).trans
        (abs_pow_sub_pi_le htv (j + (m + k)) x₀ a)) (geom_shift_sum (C := C) hρ0 hρ1 (m + k)).1]
      exact ENNReal.ofReal_lt_top
    have hint_t := integral_tsum (μ := P a)
      (f := fun j w ↦ ((P ^ (j + (m + k))) w).real {x₀} - π.real {x₀})
      (fun j ↦ ((hm_raw j).sub (integrable_const _)).aestronglyMeasurable) hne_top
    dsimp only [v]; rw [Kernel.integralOp_apply,
      show (fun w ↦ P.poissonSolution π (lookAheadContrib P (m + k) x₀) w) =
        fun w ↦ ∑' j : ℕ, (((P ^ (j + (m + k))) w).real {x₀} - π.real {x₀}) from
      funext (poissonSolution_lookAheadContrib_eq_tsum hπ (m + k) x₀), hint_t,
      poissonSolution_lookAheadContrib_eq_tsum hπ (m + 1 + k) x₀ a]
    refine tsum_congr fun j ↦ ?_
    rw [integral_sub (hm_raw j) (integrable_const _), integral_const, probReal_univ, one_smul]
    have hbind : ((P ^ (j + (m + k)) : Kernel 𝒳 𝒳) ∘ₘ (P a)).real {x₀} =
        ((P ^ (j + (m + 1 + k))) a).real {x₀} := by
      rw [← Kernel.comp_apply, show (P ^ (j + (m + k)) : Kernel 𝒳 𝒳) ∘ₖ P = P ^ (j + (m + 1 + k))
        by conv_lhs => rhs; rw [← pow_one P]
           rw [← Kernel.pow_add P (j + (m + k)) 1]; congr 1; omega]
    congr 1; rw [← hbind, integral_countable (hm_raw j), bind_apply_singleton_real]
    exact tsum_congr fun w ↦ by rw [smul_eq_mul, mul_comm]
  have hv_const (m : ℕ) : ∫ a, v 0 a ^ 2 ∂π = ∫ a, v m a ^ 2 ∂π := by
    induction m with | zero => rfl | succ m ih =>
      refine ih.trans ?_
      have h0 : P.asymptoticVariance π (lookAheadContrib P (m + k) x₀) = 0 :=
        (Kernel.asymptoticVariance_eq_zero_iff hD hn₀ hε hπ
          (measurable_lookAheadContrib P (m + k) x₀)
          (fun _ ↦ abs_lookAheadContrib_le_one _ _ _ _)).mpr
          (.of_forall fun a ↦ hsing_ae fun z hp ↦ hv_cob m a z hp)
      have hsub := Kernel.asymptoticVariance_eq_sub hD hn₀ hε hπ
        (measurable_lookAheadContrib P (m + k) x₀) (fun _ ↦ abs_lookAheadContrib_le_one _ _ _ _)
      rw [h0] at hsub; simp_rw [← hv_step m]
      change 0 = ∫ a, v m a ^ 2 ∂π - ∫ a, P.integralOp (v m) a ^ 2 ∂π at hsub; linarith
  have hv_bd (m : ℕ) (z : 𝒳) : |v m z| ≤ C * ρ ^ (m + k) / (1 - ρ) := by
    dsimp only [v]
    rw [poissonSolution_lookAheadContrib_eq_tsum hπ (m + k) x₀ z, ← Real.norm_eq_abs]
    obtain ⟨hsum_bd, htsum⟩ := geom_shift_sum (C := C) hρ0 hρ1 (m + k)
    have hsum_norm : Summable fun j : ℕ ↦ ‖((P ^ (j + (m + k))) z).real {x₀} - π.real {x₀}‖ :=
      hsum_bd.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun j ↦ by
        simpa only [Real.norm_eq_abs] using abs_pow_sub_pi_le htv (j + (m + k)) x₀ z
    exact (norm_tsum_le_tsum_norm hsum_norm).trans ((hsum_norm.tsum_le_tsum (fun j ↦ by
      simpa only [Real.norm_eq_abs] using abs_pow_sub_pi_le htv (j + (m + k)) x₀ z)
      hsum_bd).trans_eq htsum)
  have hv_m_int (m : ℕ) : Integrable (fun z ↦ v m z ^ 2) π := Integrable.of_bound
    ((Kernel.measurable_poissonSolution hD hn₀ hε hπ (measurable_lookAheadContrib P (m + k) x₀)
      (fun _ ↦ abs_lookAheadContrib_le_one _ _ _ _)).pow_const 2).aestronglyMeasurable
    ((C * ρ ^ (m + k) / (1 - ρ)) ^ 2) (.of_forall fun z ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hv_bd m z) 2)
  have hv0_int_zero : ∫ a, v 0 a ^ 2 ∂π = 0 := le_antisymm
    (ge_of_tendsto (by simpa using ((((tendsto_pow_atTop_nhds_zero_of_lt_one hρ0 hρ1).comp
      (tendsto_add_atTop_nat k)).const_mul C).div_const (1 - ρ)).pow 2) (.of_forall fun m ↦ by
      rw [hv_const m]
      exact (integral_mono (hv_m_int m) (integrable_const _) fun a ↦ by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hv_bd m a) 2).trans_eq
        (by simp [probReal_univ]))) (integral_nonneg fun _ ↦ sq_nonneg _)
  have hae := (integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _) (hv_m_int 0)).mp hv0_int_zero
  simpa only [v, zero_add] using
    sq_eq_zero_iff.mp (hae_sing hae y (hπ.apply_singleton_pos_of_isIrreducible y))

/-- **Remark 3.3 (`rem:mse:zero`)**: for a uniformly ergodic, counting-measure irreducible Markov
kernel `P` with invariant probability measure `π`, `∑' x, σ_k^2(x) = 0 ↔ ∀ y, (P ^ k) y = π`. -/
theorem rem_3_3_tsum_asymptoticVarPt_eq_zero_iff {P : Kernel 𝒳 𝒳} [IsMarkovKernel P]
    [P.IsIrreducible Measure.count] {π : Measure 𝒳} [IsProbabilityMeasure π]
    (hP : IsUniformlyErgodic P π) (hπ : P.Invariant π) (k : ℕ) :
    (∑' x : 𝒳, asymptoticVarPt P π k x = 0) ↔ ∀ y : 𝒳, (P ^ k) y = π := by
  constructor
  · intro hsum_zero
    obtain ⟨n₀, ε, ν, hn₀, hε, _, hD⟩ := hP.exists_isDoeblinMinorized
    have hvar_x (x : 𝒳) : P.asymptoticVariance π (lookAheadContrib P k x) = 0 := by
      have h1 : asymptoticVarPt P π k x = 0 := le_antisymm
        (((summable_asymptoticVarPt hP hπ k).le_tsum x fun _ _ ↦
          asymptoticVarPt_nonneg hP hπ k _).trans_eq hsum_zero) (asymptoticVarPt_nonneg hP hπ k x)
      rw [asymptoticVarPt_eq_asymptoticVarFun_indicator hπ k x,
        asymptoticVarFun_eq_asymptoticVariance hP hπ (M := 1)
          (fun y ↦ by by_cases hy : y = x <;> simp [hy]) k] at h1
      rwa [show (P ^ k).integralOp (({x} : Set 𝒳).indicator 1) = lookAheadContrib P k x from
        funext fun y ↦ by rw [Kernel.integralOp_apply,
          integral_indicator_one (measurableSet_singleton x), lookAheadContrib_def]] at h1
    intro y; refine Measure.ext_iff_singleton.mpr fun x₀ ↦ ?_
    have hpois := Kernel.poissonSolution_sub_integralOp hD hn₀ hε hπ
      (measurable_lookAheadContrib P k x₀) (fun _ ↦ abs_lookAheadContrib_le_one _ _ _ _) y
    have h0 := poissonSolution_lookAheadContrib_eq_zero_of_var_zero hP hπ hvar_x x₀
    rw [h0 y, Kernel.integralOp_apply, show ∫ z, P.poissonSolution π (lookAheadContrib P k x₀) z
      ∂(P y) = 0 from by simp_rw [h0, integral_zero], sub_zero,
      integral_lookAheadContrib_eq hπ k x₀, lookAheadContrib_def] at hpois
    exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp
      (by simp only [Measure.real] at hpois; linarith)
  · intro hrow
    have hpt (x : 𝒳) : asymptoticVarPt P π k x = 0 := by
      have hc1 (y : 𝒳) : lookAheadContrib P k x y = π.real {x} := by
        rw [lookAheadContrib_def, hrow y]
      have hc2 (i : ℕ) (y : 𝒳) : lookAheadContrib P (i + 1 + k) x y = π.real {x} := by
        rw [lookAheadContrib_def, show (P ^ (i + 1 + k) : Kernel 𝒳 𝒳) y =
          (P ^ (i + 1) : Kernel 𝒳 𝒳) ∘ₘ ((P ^ k) y) by
            rw [Kernel.pow_add P (i + 1) k, Kernel.comp_apply], hrow y, hπ.pow_comp (i + 1)]
      simp_rw [asymptoticVarPt_def, hc1, hc2, sub_self, mul_zero, tsum_zero, mul_zero, add_zero,
        tsum_mul_right, tsum_singleton_real_of_prob, one_mul, sub_self]
    simp_rw [hpt, tsum_zero]

/-- On a nontrivial countable state space, `0 < ∑' x, asymptoticVarPt P π 0 x` (`k = 0`). -/
theorem tsum_asymptoticVarPt_zero_pos_of_nontrivial [Nontrivial 𝒳] {P : Kernel 𝒳 𝒳}
    [IsMarkovKernel P] [P.IsIrreducible Measure.count] {π : Measure 𝒳} [IsProbabilityMeasure π]
    (hP : IsUniformlyErgodic P π) (hπ : P.Invariant π) :
    0 < ∑' x : 𝒳, asymptoticVarPt P π 0 x := by
  refine lt_of_le_of_ne (tsum_nonneg fun x ↦ asymptoticVarPt_nonneg hP hπ 0 x) fun h0 ↦ ?_
  have hrow := (rem_3_3_tsum_asymptoticVarPt_eq_zero_iff hP hπ 0).mp h0.symm
  obtain ⟨y₁, y₂, hne⟩ := exists_pair_ne 𝒳
  have h1 := congrArg (fun m : Measure 𝒳 ↦ m.real {y₁}) ((hrow y₁).trans (hrow y₂).symm)
  simp [pow_zero, Kernel.one_def, Kernel.id_apply, Measure.real, hne.symm] at h1

end Remark3_3

/-! ### 2. Variance Ratios, Optimal Split Fractions, and Shared Asymptotic Helpers -/

section DefinitionsAndHelpers

/-- Quadratic parameter-estimation variance trace
`∑_x ∇(π P^k)(x)ᵀ Σ ∇(π P^k)(x)` (coinciding with `Tr(∇(π P^k)ᵀ Σ ∇(π P^k))` when `𝒳` is finite). -/
def gradCovTrace {d : ℕ} {𝒳 : Type*} [MeasurableSpace 𝒳]
    (P : EuclideanSpace ℝ (Fin d) → Kernel 𝒳 𝒳) (π : Measure 𝒳) (k : ℕ)
    (θ_star : EuclideanSpace ℝ (Fin d)) (Sigma : Matrix (Fin d) (Fin d) ℝ) : ℝ :=
  ∑' x : 𝒳, (kernelPiGrad P π k θ_star x).ofLp ⬝ᵥ
    (Sigma *ᵥ (kernelPiGrad P π k θ_star x).ofLp)

/-- Definitional unfolding of `gradCovTrace`. -/
theorem gradCovTrace_def {d : ℕ} {𝒳 : Type*} [MeasurableSpace 𝒳]
    (P : EuclideanSpace ℝ (Fin d) → Kernel 𝒳 𝒳) (π : Measure 𝒳) (k : ℕ)
    (θ_star : EuclideanSpace ℝ (Fin d)) (Sigma : Matrix (Fin d) (Fin d) ℝ) :
    gradCovTrace P π k θ_star Sigma =
      ∑' x : 𝒳, (kernelPiGrad P π k θ_star x).ofLp ⬝ᵥ
        (Sigma *ᵥ (kernelPiGrad P π k θ_star x).ofLp) := by rfl

/-- On finite state spaces, `gradCovTrace` equals `Tr(∇(π P^k)ᵀ Σ ∇(π P^k))`. -/
theorem gradCovTrace_eq_trace_of_fintype {d : ℕ} {𝒳 : Type*} [MeasurableSpace 𝒳] [Fintype 𝒳]
    (P : EuclideanSpace ℝ (Fin d) → Kernel 𝒳 𝒳) (π : Measure 𝒳) (k : ℕ)
    (θ_star : EuclideanSpace ℝ (Fin d)) (Sigma : Matrix (Fin d) (Fin d) ℝ) :
    gradCovTrace P π k θ_star Sigma =
      ((kernelPiGradMatrix P π k θ_star)ᵀ * Sigma * kernelPiGradMatrix P π k θ_star).trace := by
  rw [gradCovTrace_def, tsum_fintype, Matrix.trace]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  simp only [dotProduct, Matrix.mulVec, Matrix.diag_apply, Matrix.mul_apply,
    Matrix.transpose_apply, kernelPiGradMatrix_def, Matrix.of_apply, Finset.mul_sum,
    Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

/-- Look-ahead variance ratio `R_k = (∑_x σ_k^2(x)) / (∑_x σ_0^2(x))`. -/
def ratioLookAhead {𝒳 : Type*} [MeasurableSpace 𝒳] (P : Kernel 𝒳 𝒳) (π : Measure 𝒳) (k : ℕ) :
    ℝ :=
  (∑' x : 𝒳, asymptoticVarPt P π k x) / (∑' x : 𝒳, asymptoticVarPt P π 0 x)

/-- Definitional unfolding of `ratioLookAhead`. -/
theorem ratioLookAhead_def {𝒳 : Type*} [MeasurableSpace 𝒳] (P : Kernel 𝒳 𝒳) (π : Measure 𝒳)
    (k : ℕ) :
    ratioLookAhead P π k =
      (∑' x : 𝒳, asymptoticVarPt P π k x) / (∑' x : 𝒳, asymptoticVarPt P π 0 x) := by rfl

/-- Parameter-estimation variance ratio
`R_θ = gradCovTrace P π k θ_star Σ / (∑_x σ_0^2(x))`. -/
def ratioParam {d : ℕ} {𝒳 : Type*} [MeasurableSpace 𝒳]
    (P : EuclideanSpace ℝ (Fin d) → Kernel 𝒳 𝒳) (π : Measure 𝒳) (k : ℕ)
    (θ_star : EuclideanSpace ℝ (Fin d)) (Sigma : Matrix (Fin d) (Fin d) ℝ) : ℝ :=
  gradCovTrace P π k θ_star Sigma / (∑' x : 𝒳, asymptoticVarPt (P θ_star) π 0 x)

/-- Definitional unfolding of `ratioParam`. -/
theorem ratioParam_def {d : ℕ} {𝒳 : Type*} [MeasurableSpace 𝒳]
    (P : EuclideanSpace ℝ (Fin d) → Kernel 𝒳 𝒳) (π : Measure 𝒳) (k : ℕ)
    (θ_star : EuclideanSpace ℝ (Fin d)) (Sigma : Matrix (Fin d) (Fin d) ℝ) :
    ratioParam P π k θ_star Sigma =
      gradCovTrace P π k θ_star Sigma / (∑' x : 𝒳, asymptoticVarPt (P θ_star) π 0 x) := by rfl

/-- Optimal split fraction `α* = √R_θ / (√R_k + √R_θ)` (`eq:def:optimalsplit`). -/
def optimalSplitFraction (R_k R_θ : ℝ) : ℝ :=
  Real.sqrt R_θ / (Real.sqrt R_k + Real.sqrt R_θ)

/-- Definitional unfolding of `optimalSplitFraction`. -/
theorem optimalSplitFraction_def (R_k R_θ : ℝ) :
    optimalSplitFraction R_k R_θ = Real.sqrt R_θ / (Real.sqrt R_k + Real.sqrt R_θ) := by rfl

/-- Lower boundary `ψ⁻(R_k, R_θ)` of the improving split-fraction interval
(`eq:def:interval:alpha`). -/
def splitIntervalLower (R_k R_θ : ℝ) : ℝ :=
  (1 - R_k + R_θ - Real.sqrt ((R_k - R_θ - 1) ^ 2 - 4 * R_θ)) / 2

/-- Definitional unfolding of `splitIntervalLower`. -/
theorem splitIntervalLower_def (R_k R_θ : ℝ) :
    splitIntervalLower R_k R_θ =
      (1 - R_k + R_θ - Real.sqrt ((R_k - R_θ - 1) ^ 2 - 4 * R_θ)) / 2 := by rfl

/-- Upper boundary `ψ⁺(R_k, R_θ)` of the improving split-fraction interval
(`eq:def:interval:alpha`). -/
def splitIntervalUpper (R_k R_θ : ℝ) : ℝ :=
  (1 - R_k + R_θ + Real.sqrt ((R_k - R_θ - 1) ^ 2 - 4 * R_θ)) / 2

/-- Definitional unfolding of `splitIntervalUpper`. -/
theorem splitIntervalUpper_def (R_k R_θ : ℝ) :
    splitIntervalUpper R_k R_θ =
      (1 - R_k + R_θ + Real.sqrt ((R_k - R_θ - 1) ^ 2 - 4 * R_θ)) / 2 := by rfl

/-- If `Sigma` is positive semidefinite, then `gradCovTrace P π k θ_star Sigma ≥ 0`. -/
theorem gradCovTrace_nonneg_of_posSemidef {d : ℕ} {𝒳 : Type*} [MeasurableSpace 𝒳]
    (P : EuclideanSpace ℝ (Fin d) → Kernel 𝒳 𝒳) (π : Measure 𝒳) (k : ℕ)
    (θ_star : EuclideanSpace ℝ (Fin d)) {Sigma : Matrix (Fin d) (Fin d) ℝ}
    (hSigma : Sigma.PosSemidef) :
    0 ≤ gradCovTrace P π k θ_star Sigma := by
  rw [gradCovTrace_def]
  exact tsum_nonneg fun x ↦ (Matrix.posSemidef_iff_dotProduct_mulVec.mp hSigma).2 _

/-- `E[‖Δ‖^2] = Tr(E[Δ Δᵀ])`. -/
theorem integral_norm_sq_eq_trace_paramErrCovMatrix {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {Q : Measure Ω} {Δ : Ω → EuclideanSpace ℝ (Fin d)} (hΔ : MemLp Δ 2 Q) :
    ∫ ω, ‖Δ ω‖ ^ 2 ∂Q = (paramErrCovMatrix Δ Q).trace := by
  have hcoord (i : Fin d) : MemLp (fun ω ↦ Δ ω i) 2 Q := hΔ.mono
    ((EuclideanSpace.proj i).continuous.comp_aestronglyMeasurable hΔ.aestronglyMeasurable)
    (.of_forall fun _ ↦ PiLp.norm_apply_le _ _)
  have hpt (ω : Ω) : ‖Δ ω‖ ^ 2 = ∑ i : Fin d, Δ ω i * Δ ω i := by
    rw [EuclideanSpace.norm_sq_eq]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Real.norm_eq_abs, sq_abs, sq]
  simp_rw [hpt, Matrix.trace, Matrix.diag_apply, paramErrCovMatrix_def, Matrix.of_apply]
  exact integral_finsetSum _ fun i _ ↦ (hcoord i).integrable_mul (hcoord i)

/-- Lyapunov / Jensen third-moment inequality `(E[‖Δ‖^2])^3 ≤ (E[‖Δ‖^3])^2`. -/
theorem sq_integral_norm_cube_le {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {Q : Measure Ω}
    [IsProbabilityMeasure Q] {Δ : Ω → EuclideanSpace ℝ (Fin d)} (hΔ : MemLp Δ 3 Q) :
    (∫ ω, ‖Δ ω‖ ^ 2 ∂Q) ^ 3 ≤ (∫ ω, ‖Δ ω‖ ^ 3 ∂Q) ^ 2 := by
  have hΔ2 : MemLp (fun ω ↦ ‖Δ ω‖) 2 Q := (hΔ.mono_exponent (by norm_num)).norm
  have hint2 : Integrable (fun ω ↦ ‖Δ ω‖ ^ 2) Q :=
    (memLp_two_iff_integrable_sq hΔ2.aestronglyMeasurable).mp hΔ2
  have hint3 : Integrable (fun ω ↦ ‖Δ ω‖ ^ 3) Q :=
    (hΔ.integrable_norm_rpow (by norm_num) (by norm_num)).congr (.of_forall fun ω ↦ by
      simp only [show (3 : ℝ≥0∞).toReal = (3 : ℝ) by norm_num, Real.rpow_ofNat])
  set I₂ := ∫ ω, ‖Δ ω‖ ^ 2 ∂Q; set I₃ := ∫ ω, ‖Δ ω‖ ^ 3 ∂Q
  have hI₂0 : 0 ≤ I₂ := integral_nonneg fun _ ↦ sq_nonneg _
  have hI₃0 : 0 ≤ I₃ := integral_nonneg fun _ ↦ pow_nonneg (norm_nonneg _) 3
  by_cases h0 : I₃ = 0
  · have hae : (fun ω ↦ ‖Δ ω‖ ^ 3) =ᵐ[Q] 0 :=
      (integral_eq_zero_iff_of_nonneg (fun _ ↦ pow_nonneg (norm_nonneg _) 3) hint3).mp h0
    have hI₂z : I₂ = 0 := by
      rw [show I₂ = ∫ ω, (0 : ℝ) ∂Q from integral_congr_ae (hae.mono fun ω hω ↦ by
        simp only [Pi.zero_apply, pow_eq_zero_iff (by norm_num : 3 ≠ 0)] at hω; simp [hω]),
        integral_zero]
    simp [h0, hI₂z]
  · set t : ℝ := I₃ ^ ((3 : ℝ)⁻¹)
    have ht0 : 0 < t := Real.rpow_pos_of_pos (lt_of_le_of_ne hI₃0 (Ne.symm h0)) _
    have ht3 : t ^ 3 = I₃ := by
      dsimp only [t]; rw [← Real.rpow_natCast, ← Real.rpow_mul hI₃0]; norm_num
    have hint_le : 3 * t * I₂ ≤ 2 * I₃ + t ^ 3 := by
      have h1 := integral_mono (hint2.const_mul (3 * t))
        ((hint3.const_mul 2).add (integrable_const (t ^ 3))) fun ω ↦ by
        have hdiff : 2 * ‖Δ ω‖ ^ 3 + t ^ 3 - 3 * t * ‖Δ ω‖ ^ 2 =
            (‖Δ ω‖ - t) ^ 2 * (2 * ‖Δ ω‖ + t) := by ring
        have hnn : 0 ≤ (‖Δ ω‖ - t) ^ 2 * (2 * ‖Δ ω‖ + t) :=
          mul_nonneg (sq_nonneg _) (add_nonneg (mul_nonneg zero_le_two (norm_nonneg _)) ht0.le)
        change 3 * t * ‖Δ ω‖ ^ 2 ≤ 2 * ‖Δ ω‖ ^ 3 + t ^ 3
        linarith [hdiff, hnn]
      dsimp only [Pi.add_apply] at h1
      rw [integral_const_mul, integral_add (hint3.const_mul 2) (integrable_const _),
        integral_const_mul, integral_const, probReal_univ, one_smul] at h1
      exact h1
    have hI₂_le : I₂ ≤ t ^ 2 := by nlinarith
    calc I₂ ^ 3 ≤ (t ^ 2) ^ 3 := pow_le_pow_left₀ hI₂0 hI₂_le 3
      _ = (t ^ 3) ^ 2 := by ring
      _ = I₃ ^ 2 := by rw [ht3]

private lemma summable_inner_kernelPiGrad_sq_of_mem_span {d : ℕ} {𝒳 : Type*} [MeasurableSpace 𝒳]
    {P : EuclideanSpace ℝ (Fin d) → Kernel 𝒳 𝒳} {π : Measure 𝒳}
    {Θ : Set (EuclideanSpace ℝ (Fin d))} {θ_star : EuclideanSpace ℝ (Fin d)} {k : ℕ}
    (hB : ConditionB P π Θ θ_star k) {v : EuclideanSpace ℝ (Fin d)}
    (hv : v ∈ Submodule.span ℝ ((fun θ ↦ θ - θ_star) '' Θ)) :
    Summable fun x : 𝒳 ↦ ⟪kernelPiGrad P π k θ_star x, v⟫_ℝ ^ 2 := by
  rw [conditionB_def] at hB
  obtain ⟨_, _, hrem⟩ := hB.2.2.2
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hv
  · rintro _ ⟨θ, hθ, rfl⟩
    exact (hrem θ hθ).2.1
  · simp only [inner_zero_right, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
    exact summable_zero
  · intro u w _ _ hu hw
    refine Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun x ↦ ?_)
      ((hu.mul_left 2).add (hw.mul_left 2))
    rw [inner_add_right]
    have hdiff : 2 * ⟪kernelPiGrad P π k θ_star x, u⟫_ℝ ^ 2 +
        2 * ⟪kernelPiGrad P π k θ_star x, w⟫_ℝ ^ 2 -
        (⟪kernelPiGrad P π k θ_star x, u⟫_ℝ + ⟪kernelPiGrad P π k θ_star x, w⟫_ℝ) ^ 2 =
        (⟪kernelPiGrad P π k θ_star x, u⟫_ℝ - ⟪kernelPiGrad P π k θ_star x, w⟫_ℝ) ^ 2 := by ring
    linarith [sq_nonneg
      (⟪kernelPiGrad P π k θ_star x, u⟫_ℝ - ⟪kernelPiGrad P π k θ_star x, w⟫_ℝ)]
  · intro c u _ hu
    simpa only [inner_smul_right, mul_pow] using hu.mul_left (c ^ 2)

private lemma summable_inner_kernelPiGrad_mul_of_mem_span {d : ℕ} {𝒳 : Type*}
    [MeasurableSpace 𝒳] {P : EuclideanSpace ℝ (Fin d) → Kernel 𝒳 𝒳} {π : Measure 𝒳}
    {Θ : Set (EuclideanSpace ℝ (Fin d))} {θ_star : EuclideanSpace ℝ (Fin d)} {k : ℕ}
    (hB : ConditionB P π Θ θ_star k) {u v : EuclideanSpace ℝ (Fin d)}
    (hu : u ∈ Submodule.span ℝ ((fun θ ↦ θ - θ_star) '' Θ))
    (hv : v ∈ Submodule.span ℝ ((fun θ ↦ θ - θ_star) '' Θ)) :
    Summable fun x : 𝒳 ↦
      ⟪kernelPiGrad P π k θ_star x, u⟫_ℝ * ⟪kernelPiGrad P π k θ_star x, v⟫_ℝ := by
  refine Summable.of_norm_bounded ((summable_inner_kernelPiGrad_sq_of_mem_span hB hu).add
    (summable_inner_kernelPiGrad_sq_of_mem_span hB hv)) fun x ↦ ?_
  rw [Real.norm_eq_abs, abs_le]
  have ha := sq_nonneg
    (⟪kernelPiGrad P π k θ_star x, u⟫_ℝ - ⟪kernelPiGrad P π k θ_star x, v⟫_ℝ)
  have hb := sq_nonneg
    (⟪kernelPiGrad P π k θ_star x, u⟫_ℝ + ⟪kernelPiGrad P π k θ_star x, v⟫_ℝ)
  constructor <;> nlinarith

/-- Bilinear covariance identity `uᵀ E[Δ Δᵀ] v = E[⟪u, Δ⟫ ⟪v, Δ⟫]`. -/
theorem dotProduct_mulVec_paramErrCovMatrix_eq_integral {d : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {Q : Measure Ω} {Δ : Ω → EuclideanSpace ℝ (Fin d)} (hΔ : MemLp Δ 2 Q)
    (u v : EuclideanSpace ℝ (Fin d)) :
    u.ofLp ⬝ᵥ (paramErrCovMatrix Δ Q *ᵥ v.ofLp) = ∫ ω, ⟪u, Δ ω⟫_ℝ * ⟪v, Δ ω⟫_ℝ ∂Q := by
  have hcoord (i : Fin d) : MemLp (fun ω ↦ Δ ω i) 2 Q := hΔ.mono
    ((EuclideanSpace.proj i).continuous.comp_aestronglyMeasurable hΔ.aestronglyMeasurable)
    (.of_forall fun _ ↦ PiLp.norm_apply_le _ _)
  have hint (i j : Fin d) : Integrable (fun ω ↦ (u i * v j) * (Δ ω i * Δ ω j)) Q :=
    ((hcoord i).integrable_mul (hcoord j)).const_mul _
  have hpt (ω : Ω) : ⟪u, Δ ω⟫_ℝ * ⟪v, Δ ω⟫_ℝ =
      ∑ i : Fin d, ∑ j : Fin d, (u i * v j) * (Δ ω i * Δ ω j) := by
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  simp_rw [hpt]
  rw [integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hint i j]
  simp_rw [integral_finsetSum _ fun j _ ↦ hint _ j, integral_const_mul]
  simp only [dotProduct, Matrix.mulVec, paramErrCovMatrix_def, Matrix.of_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

private lemma mulVec_eq_zero_of_posSemidef_of_dotProduct_eq_zero {d : ℕ}
    {Sigma : Matrix (Fin d) (Fin d) ℝ} (hSigma : Sigma.PosSemidef) {w : Fin d → ℝ}
    (hw : w ⬝ᵥ (Sigma *ᵥ w) = 0) : Sigma *ᵥ w = 0 := by
  have hpd := Matrix.posSemidef_iff_dotProduct_mulVec.mp hSigma
  have hsym (i j : Fin d) : Sigma i j = Sigma j i := by simpa using (hpd.1.apply i j).symm
  set v : Fin d → ℝ := Sigma *ᵥ w
  have hwv : w ⬝ᵥ (Sigma *ᵥ v) = v ⬝ᵥ v := by
    simp only [v, dotProduct, Matrix.mulVec, Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦
      Finset.sum_congr rfl fun k _ ↦ by rw [hsym i j]; ring
  have hvw : v ⬝ᵥ (Sigma *ᵥ w) = v ⬝ᵥ v := rfl
  have hstar (u : Fin d → ℝ) : star u = u := funext fun _ ↦ star_trivial _
  have hquad (t : ℝ) : 0 ≤ 2 * t * (v ⬝ᵥ v) + t ^ 2 * (v ⬝ᵥ (Sigma *ᵥ v)) := by
    have h0 := hpd.2 (w + t • v)
    rw [hstar] at h0
    simp only [Matrix.mulVec_add, Matrix.mulVec_smul, dotProduct_add, add_dotProduct,
      dotProduct_smul, smul_dotProduct, smul_eq_mul] at h0
    rw [show Sigma *ᵥ w = v from rfl, hw, hwv, hvw] at h0
    linarith
  have hv0 : v ⬝ᵥ v = 0 := by
    by_contra hne
    have hpos : 0 < v ⬝ᵥ v :=
      lt_of_le_of_ne (Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _) (Ne.symm hne)
    have hA0 : 0 ≤ v ⬝ᵥ (Sigma *ᵥ v) := hpd.2 v
    set B := v ⬝ᵥ v; set A := v ⬝ᵥ (Sigma *ᵥ v); set t : ℝ := -B / (A + 1)
    have hneg : 2 * t * B + t ^ 2 * A < 0 := by
      have hid : 2 * t * B + t ^ 2 * A = -(B ^ 2 * (A + 2)) / (A + 1) ^ 2 := by
        dsimp only [t]; field_simp [show A + 1 ≠ 0 by linarith]; ring
      rw [hid]; exact div_neg_of_neg_of_pos (by nlinarith) (by positivity)
    linarith [hquad t]
  ext i
  have hsq : v i * v i = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ mul_self_nonneg _).mp hv0 i (Finset.mem_univ i)
  exact mul_self_eq_zero.mp hsq

/-- Any vector `w` orthogonal to `span((· - θ_star) '' Θ)` lies in the kernel of `Sigma`. -/
theorem mulVec_eq_zero_of_orthogonal_of_cov {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {Θ : Set (EuclideanSpace ℝ (Fin d))} {θ_star : EuclideanSpace ℝ (Fin d)}
    {Sigma : Matrix (Fin d) (Fin d) ℝ} (hSigma : Sigma.PosSemidef) {Q : Measure Ω}
    {thetaHat : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {g : ℕ → ℝ} {m : ℕ → ℕ}
    (hcov : ∀ i j, (fun r : ℕ ↦ paramErrCovMatrix (fun ω ↦ thetaHat r ω - θ_star) Q i j -
      g r * Sigma i j) =o[atTop] g)
    (hg_ne : ∀ᶠ n in atTop, g (m n) ≠ 0) (hm_top : Tendsto m atTop atTop)
    (hTheta : ∀ᶠ n in atTop, ∀ ω, thetaHat (m n) ω ∈ Θ)
    (hL2 : ∀ᶠ r in atTop, MemLp (fun ω ↦ thetaHat r ω - θ_star) 2 Q)
    {w : EuclideanSpace ℝ (Fin d)}
    (hw : w ∈ (Submodule.span ℝ ((fun θ ↦ θ - θ_star) '' Θ))ᗮ) : Sigma *ᵥ w.ofLp = 0 := by
  have hdiff_o : (fun n : ℕ ↦
      w.ofLp ⬝ᵥ (paramErrCovMatrix (fun ω ↦ thetaHat (m n) ω - θ_star) Q *ᵥ w.ofLp) -
        g (m n) * (w.ofLp ⬝ᵥ (Sigma *ᵥ w.ofLp))) =o[atTop] fun n : ℕ ↦ g (m n) := by
    have heq : (fun n : ℕ ↦
        w.ofLp ⬝ᵥ (paramErrCovMatrix (fun ω ↦ thetaHat (m n) ω - θ_star) Q *ᵥ w.ofLp) -
          g (m n) * (w.ofLp ⬝ᵥ (Sigma *ᵥ w.ofLp))) = fun n ↦
        ∑ i : Fin d, ∑ j : Fin d, (w i * w j) *
          (paramErrCovMatrix (fun ω ↦ thetaHat (m n) ω - θ_star) Q i j -
            g (m n) * Sigma i j) := by
      ext n
      simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    rw [heq]
    exact (Asymptotics.IsLittleO.sum (s := (Finset.univ : Finset (Fin d))) fun i _ ↦
      Asymptotics.IsLittleO.sum (s := (Finset.univ : Finset (Fin d))) fun j _ ↦
        ((hcov i j).comp_tendsto hm_top).const_mul_left (w i * w j)).congr_left fun _ ↦
          by simp [Finset.sum_apply]
  have hdiv : Tendsto (fun n : ℕ ↦
      (w.ofLp ⬝ᵥ (paramErrCovMatrix (fun ω ↦ thetaHat (m n) ω - θ_star) Q *ᵥ w.ofLp) -
        g (m n) * (w.ofLp ⬝ᵥ (Sigma *ᵥ w.ofLp))) / g (m n)) atTop (𝓝 0) :=
    hdiff_o.tendsto_div_nhds_zero
  have hev_const : Tendsto (fun _ : ℕ ↦ -(w.ofLp ⬝ᵥ (Sigma *ᵥ w.ofLp))) atTop (𝓝 0) := by
    refine hdiv.congr' (hg_ne.and (hTheta.and (hm_top.eventually hL2)) |>.mono
      fun n ⟨hgn, hΘ, hl2⟩ ↦ ?_)
    have hzero : w.ofLp ⬝ᵥ
        (paramErrCovMatrix (fun ω ↦ thetaHat (m n) ω - θ_star) Q *ᵥ w.ofLp) = 0 := by
      rw [dotProduct_mulVec_paramErrCovMatrix_eq_integral hl2 w w]
      refine integral_eq_zero_of_ae (.of_forall fun ω ↦ ?_)
      have hmem : thetaHat (m n) ω - θ_star ∈ Submodule.span ℝ ((fun θ ↦ θ - θ_star) '' Θ) :=
        Submodule.subset_span ⟨thetaHat (m n) ω, hΘ ω, rfl⟩
      simp only [(Submodule.mem_orthogonal' _ _).mp hw _ hmem, zero_mul, Pi.zero_apply]
    rw [hzero, zero_sub, neg_div, mul_div_cancel_left₀ _ hgn]
  have hdot0 : w.ofLp ⬝ᵥ (Sigma *ᵥ w.ofLp) = 0 := by
    have hneg0 : -(w.ofLp ⬝ᵥ (Sigma *ᵥ w.ofLp)) = 0 :=
      tendsto_nhds_unique tendsto_const_nhds hev_const
    linarith
  exact mulVec_eq_zero_of_posSemidef_of_dotProduct_eq_zero hSigma hdot0

/-- Countable-`𝒳` Condition B upper bound:
`∑'_x E[⟪∇(π P^k)(x), Δ⟫²] ≤ K_g * E[‖Δ‖²]` whenever `Δ` takes values in
`span((· - θ_star) '' Θ)`. -/
theorem tsum_integral_inner_kernelPiGrad_sq_le_of_conditionB {d : ℕ} {𝒳 : Type*}
    [MeasurableSpace 𝒳] {P : EuclideanSpace ℝ (Fin d) → Kernel 𝒳 𝒳} {π : Measure 𝒳}
    {Θ : Set (EuclideanSpace ℝ (Fin d))} {θ_star : EuclideanSpace ℝ (Fin d)} (k : ℕ)
    (hB : ConditionB P π Θ θ_star k) :
    ∃ K_g ≥ (0 : ℝ), ∀ {Ω : Type*} [MeasurableSpace Ω] {Q : Measure Ω}
      {Δ : Ω → EuclideanSpace ℝ (Fin d)}, MemLp Δ 2 Q →
      (∀ ω, Δ ω ∈ Submodule.span ℝ ((fun θ ↦ θ - θ_star) '' Θ)) →
      Summable (fun x : 𝒳 ↦ ∫ ω, ⟪kernelPiGrad P π k θ_star x, Δ ω⟫_ℝ ^ 2 ∂Q) ∧
      0 ≤ (∑' x : 𝒳, ∫ ω, ⟪kernelPiGrad P π k θ_star x, Δ ω⟫_ℝ ^ 2 ∂Q) ∧
      (∑' x : 𝒳, ∫ ω, ⟪kernelPiGrad P π k θ_star x, Δ ω⟫_ℝ ^ 2 ∂Q) ≤
        K_g * ∫ ω, ‖Δ ω‖ ^ 2 ∂Q := by
  let S : Submodule ℝ (EuclideanSpace ℝ (Fin d)) :=
    Submodule.span ℝ ((fun θ ↦ θ - θ_star) '' Θ)
  let b := stdOrthonormalBasis ℝ S
  let r := Module.finrank ℝ S
  let u : Fin r → EuclideanSpace ℝ (Fin d) := fun i ↦ (b i).1
  have hu_mem (i : Fin r) : u i ∈ S := (b i).2
  have hu_sum (i : Fin r) : Summable fun x : 𝒳 ↦ ⟪kernelPiGrad P π k θ_star x, u i⟫_ℝ ^ 2 :=
    summable_inner_kernelPiGrad_sq_of_mem_span hB (hu_mem i)
  let K_g : ℝ := ∑ i : Fin r, ∑' x : 𝒳, ⟪kernelPiGrad P π k θ_star x, u i⟫_ℝ ^ 2
  have hK_nn : 0 ≤ K_g := Finset.sum_nonneg fun i _ ↦ tsum_nonneg fun _ ↦ sq_nonneg _
  refine ⟨K_g, hK_nn, fun {Ω} _ {Q} {Δ} hΔ hΔ_mem ↦ ?_⟩
  have hrep {y : EuclideanSpace ℝ (Fin d)} (hy : y ∈ S) :
      ∑ i : Fin r, ⟪u i, y⟫_ℝ • u i = y := by
    have hr := congrArg Subtype.val (b.sum_repr' ⟨y, hy⟩)
    simpa [u, Submodule.coe_sum, Submodule.coe_smul_of_tower, Submodule.coe_inner] using hr
  have hint2 : Integrable (fun ω ↦ ‖Δ ω‖ ^ 2) Q :=
    (memLp_two_iff_integrable_sq hΔ.norm.aestronglyMeasurable).mp hΔ.norm
  have hpt_le (x : 𝒳) :
      ∫ ω, ⟪kernelPiGrad P π k θ_star x, Δ ω⟫_ℝ ^ 2 ∂Q ≤
        (∑ i : Fin r, ⟪kernelPiGrad P π k θ_star x, u i⟫_ℝ ^ 2) * ∫ ω, ‖Δ ω‖ ^ 2 ∂Q := by
    have hm_x : MemLp (fun ω ↦ ⟪kernelPiGrad P π k θ_star x, Δ ω⟫_ℝ) 2 Q :=
      (hΔ.norm.const_mul ‖kernelPiGrad P π k θ_star x‖).mono
        ((continuous_const.inner continuous_id).comp_aestronglyMeasurable hΔ.aestronglyMeasurable)
        (.of_forall fun ω ↦ by
          simpa only [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
            using abs_real_inner_le_norm (kernelPiGrad P π k θ_star x) (Δ ω))
    have hint_x : Integrable (fun ω ↦ ⟪kernelPiGrad P π k θ_star x, Δ ω⟫_ℝ ^ 2) Q :=
      (memLp_two_iff_integrable_sq hm_x.aestronglyMeasurable).mp hm_x
    calc ∫ ω, ⟪kernelPiGrad P π k θ_star x, Δ ω⟫_ℝ ^ 2 ∂Q
        ≤ ∫ ω, (∑ i : Fin r, ⟪kernelPiGrad P π k θ_star x, u i⟫_ℝ ^ 2) * ‖Δ ω‖ ^ 2 ∂Q := by
          refine integral_mono hint_x (hint2.const_mul _) fun ω ↦ ?_
          have hlin : ⟪kernelPiGrad P π k θ_star x, Δ ω⟫_ℝ =
              ∑ i : Fin r, ⟪kernelPiGrad P π k θ_star x, u i⟫_ℝ * ⟪u i, Δ ω⟫_ℝ := by
            conv_lhs => rw [← hrep (hΔ_mem ω)]
            simp only [inner_sum, real_inner_smul_right]
            exact Finset.sum_congr rfl fun i _ ↦ by ring
          have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin r))
            (fun i ↦ ⟪kernelPiGrad P π k θ_star x, u i⟫_ℝ) (fun i ↦ ⟪u i, Δ ω⟫_ℝ)
          have hnorm : ∑ i : Fin r, ⟪u i, Δ ω⟫_ℝ ^ 2 = ‖Δ ω‖ ^ 2 := by
            have h1 : ⟪Δ ω, Δ ω⟫_ℝ = ∑ i : Fin r, ⟪u i, Δ ω⟫_ℝ ^ 2 := by
              calc ⟪Δ ω, Δ ω⟫_ℝ
                  = ⟪∑ i : Fin r, ⟪u i, Δ ω⟫_ℝ • u i, Δ ω⟫_ℝ := by rw [hrep (hΔ_mem ω)]
                _ = ∑ i : Fin r, ⟪u i, Δ ω⟫_ℝ ^ 2 := by
                  simp only [sum_inner, real_inner_smul_left, sq]
            rw [← real_inner_self_eq_norm_sq, h1]
          rwa [← hlin, hnorm] at hcs
      _ = (∑ i : Fin r, ⟪kernelPiGrad P π k θ_star x, u i⟫_ℝ ^ 2) * ∫ ω, ‖Δ ω‖ ^ 2 ∂Q :=
          integral_const_mul _ _
  have hsum_maj : Summable fun x : 𝒳 ↦
      (∑ i : Fin r, ⟪kernelPiGrad P π k θ_star x, u i⟫_ℝ ^ 2) * ∫ ω, ‖Δ ω‖ ^ 2 ∂Q :=
    (summable_sum fun i _ ↦ hu_sum i).mul_right _
  have hsum_int : Summable fun x : 𝒳 ↦ ∫ ω, ⟪kernelPiGrad P π k θ_star x, Δ ω⟫_ℝ ^ 2 ∂Q :=
    Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _) hpt_le hsum_maj
  refine ⟨hsum_int, tsum_nonneg fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _, ?_⟩
  calc ∑' x : 𝒳, ∫ ω, ⟪kernelPiGrad P π k θ_star x, Δ ω⟫_ℝ ^ 2 ∂Q
      ≤ ∑' x : 𝒳, (∑ i : Fin r, ⟪kernelPiGrad P π k θ_star x, u i⟫_ℝ ^ 2) *
          ∫ ω, ‖Δ ω‖ ^ 2 ∂Q := hsum_int.tsum_le_tsum hpt_le hsum_maj
    _ = K_g * ∫ ω, ‖Δ ω‖ ^ 2 ∂Q := by
        rw [tsum_mul_right, Summable.tsum_finsetSum fun i _ ↦ hu_sum i]

/-- Countable-`𝒳` trace asymptotic expansion under `ConditionB`, `Sigma.PosSemidef`, and
parameter support `Θ`. -/
theorem tsum_integral_inner_kernelPiGrad_sq_sub_isLittleO_of_cov {d : ℕ} {𝒳 Ω : Type*}
    [MeasurableSpace 𝒳] [MeasurableSpace Ω]
    {P : EuclideanSpace ℝ (Fin d) → Kernel 𝒳 𝒳} {π : Measure 𝒳}
    {Θ : Set (EuclideanSpace ℝ (Fin d))} {θ_star : EuclideanSpace ℝ (Fin d)} (k : ℕ)
    (hB : ConditionB P π Θ θ_star k) {Sigma : Matrix (Fin d) (Fin d) ℝ}
    (hSigma : Sigma.PosSemidef) {Q : Measure Ω}
    {thetaHat : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {g : ℕ → ℝ} {m : ℕ → ℕ}
    (hcov : ∀ i j, (fun r : ℕ ↦ paramErrCovMatrix (fun ω ↦ thetaHat r ω - θ_star) Q i j -
      g r * Sigma i j) =o[atTop] g)
    (hg_ne : ∀ᶠ n in atTop, g (m n) ≠ 0) (hm_top : Tendsto m atTop atTop)
    (hTheta : ∀ᶠ n in atTop, ∀ ω, thetaHat (m n) ω ∈ Θ)
    (hL2 : ∀ᶠ r in atTop, MemLp (fun ω ↦ thetaHat r ω - θ_star) 2 Q) :
    Summable (fun x : 𝒳 ↦ (kernelPiGrad P π k θ_star x).ofLp ⬝ᵥ
        (Sigma *ᵥ (kernelPiGrad P π k θ_star x).ofLp)) ∧
      (fun n : ℕ ↦
        (∑' x : 𝒳, ∫ ω, ⟪kernelPiGrad P π k θ_star x, thetaHat (m n) ω - θ_star⟫_ℝ ^ 2 ∂Q) -
          g (m n) * gradCovTrace P π k θ_star Sigma) =o[atTop] fun n : ℕ ↦ g (m n) := by
  let S : Submodule ℝ (EuclideanSpace ℝ (Fin d)) :=
    Submodule.span ℝ ((fun θ ↦ θ - θ_star) '' Θ)
  let b := stdOrthonormalBasis ℝ S
  let r := Module.finrank ℝ S
  let u : Fin r → EuclideanSpace ℝ (Fin d) := fun i ↦ (b i).1
  have hu_mem (i : Fin r) : u i ∈ S := (b i).2
  have hu_mul (i j : Fin r) : Summable fun x : 𝒳 ↦
      ⟪kernelPiGrad P π k θ_star x, u i⟫_ℝ * ⟪kernelPiGrad P π k θ_star x, u j⟫_ℝ :=
    summable_inner_kernelPiGrad_mul_of_mem_span hB (hu_mem i) (hu_mem j)
  have hrep {y : EuclideanSpace ℝ (Fin d)} (hy : y ∈ S) :
      ∑ i : Fin r, ⟪u i, y⟫_ℝ • u i = y := by
    have hr := congrArg Subtype.val (b.sum_repr' ⟨y, hy⟩)
    simpa [u, Submodule.coe_sum, Submodule.coe_smul_of_tower, Submodule.coe_inner] using hr
  have h_orth_zero : ∀ w ∈ Sᗮ, Sigma *ᵥ w.ofLp = 0 := fun w hw ↦
    mulVec_eq_zero_of_orthogonal_of_cov hSigma hcov hg_ne hm_top hTheta hL2 hw
  have hpd := Matrix.posSemidef_iff_dotProduct_mulVec.mp hSigma
  have hsym (a c : Fin d) : Sigma a c = Sigma c a := by simpa using (hpd.1.apply a c).symm
  have hgrad_pt (v : EuclideanSpace ℝ (Fin d)) :
      v.ofLp ⬝ᵥ (Sigma *ᵥ v.ofLp) = ∑ i : Fin r, ∑ j : Fin r,
        (⟪v, u i⟫_ℝ * ⟪v, u j⟫_ℝ) * ((u i).ofLp ⬝ᵥ (Sigma *ᵥ (u j).ofLp)) := by
    let v_S : EuclideanSpace ℝ (Fin d) := ∑ i : Fin r, ⟪u i, v⟫_ℝ • u i
    have hv_S_mem : v_S ∈ S := S.sum_mem fun i _ ↦ S.smul_mem _ (hu_mem i)
    have hv_orth : v - v_S ∈ Sᗮ := by
      rw [Submodule.mem_orthogonal]
      intro y hy
      have hj_zero (j : Fin r) : ⟪u j, v - v_S⟫_ℝ = 0 := by
        have hdot : ⟪u j, v_S⟫_ℝ = ⟪u j, v⟫_ℝ := by
          dsimp only [v_S]
          simp only [inner_sum, real_inner_smul_right]
          rw [Finset.sum_eq_single j]
          · have h1 : ⟪u j, u j⟫_ℝ = 1 :=
              (Submodule.coe_inner _ (b j) (b j)).symm.trans
                (by rw [orthonormal_iff_ite.mp b.orthonormal j j]; simp)
            rw [h1, mul_one]
          · intro i _ hij
            have h0 : ⟪u j, u i⟫_ℝ = 0 :=
              (Submodule.coe_inner _ (b j) (b i)).symm.trans
                (by rw [orthonormal_iff_ite.mp b.orthonormal j i]; simp [hij.symm])
            rw [h0, mul_zero]
          · intro hn; exact absurd (Finset.mem_univ j) hn
        rw [inner_sub_right, hdot, sub_self]
      calc ⟪y, v - v_S⟫_ℝ
          = ⟪∑ i : Fin r, ⟪u i, y⟫_ℝ • u i, v - v_S⟫_ℝ := by rw [hrep hy]
        _ = 0 := by
          simp only [sum_inner, real_inner_smul_left, hj_zero, mul_zero, Finset.sum_const_zero]
    have hmul_orth : Sigma *ᵥ (v - v_S).ofLp = 0 := h_orth_zero (v - v_S) hv_orth
    have hv_eq : v.ofLp = v_S.ofLp + (v - v_S).ofLp := by ext a; simp
    have hmul_eq : Sigma *ᵥ v.ofLp = Sigma *ᵥ v_S.ofLp := by
      rw [hv_eq, Matrix.mulVec_add, hmul_orth, add_zero]
    have hcross : (v - v_S).ofLp ⬝ᵥ (Sigma *ᵥ v_S.ofLp) = 0 := by
      have hswap : (v - v_S).ofLp ⬝ᵥ (Sigma *ᵥ v_S.ofLp) =
          (Sigma *ᵥ (v - v_S).ofLp) ⬝ᵥ v_S.ofLp := by
        simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun c _ ↦ by
          rw [hsym a c]; ring
      rw [hswap, hmul_orth, zero_dotProduct]
    calc v.ofLp ⬝ᵥ (Sigma *ᵥ v.ofLp)
        = (v_S.ofLp + (v - v_S).ofLp) ⬝ᵥ (Sigma *ᵥ v_S.ofLp) := by rw [hmul_eq, ← hv_eq]
      _ = v_S.ofLp ⬝ᵥ (Sigma *ᵥ v_S.ofLp) := by rw [add_dotProduct, hcross, add_zero]
      _ = ∑ i : Fin r, ∑ j : Fin r,
            (⟪v, u i⟫_ℝ * ⟪v, u j⟫_ℝ) * ((u i).ofLp ⬝ᵥ (Sigma *ᵥ (u j).ofLp)) := by
          have hv_S_fun : v_S.ofLp = ∑ i : Fin r, ⟪v, u i⟫_ℝ • (u i).ofLp := by
            dsimp only [v_S]; rw [WithLp.ofLp_sum]; simp_rw [WithLp.ofLp_smul, real_inner_comm]
          rw [hv_S_fun]
          simp only [Matrix.mulVec_sum, Matrix.mulVec_smul, sum_dotProduct, dotProduct_sum,
            smul_dotProduct, dotProduct_smul, smul_eq_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
          have hswap_u : (u j).ofLp ⬝ᵥ (Sigma *ᵥ (u i).ofLp) =
              (u i).ofLp ⬝ᵥ (Sigma *ᵥ (u j).ofLp) := by
            simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun c _ ↦ by
              rw [hsym a c]; ring
          rw [hswap_u]; ring
  have hsum_tr : Summable fun x : 𝒳 ↦
      (kernelPiGrad P π k θ_star x).ofLp ⬝ᵥ (Sigma *ᵥ (kernelPiGrad P π k θ_star x).ofLp) := by
    simp_rw [hgrad_pt]
    exact summable_sum fun i _ ↦ summable_sum fun j _ ↦ (hu_mul i j).mul_right _
  have htr_exp : gradCovTrace P π k θ_star Sigma = ∑ i : Fin r, ∑ j : Fin r,
      (∑' x : 𝒳, ⟪kernelPiGrad P π k θ_star x, u i⟫_ℝ * ⟪kernelPiGrad P π k θ_star x, u j⟫_ℝ) *
        ((u i).ofLp ⬝ᵥ (Sigma *ᵥ (u j).ofLp)) := by
    rw [gradCovTrace_def]; simp_rw [hgrad_pt]
    rw [Summable.tsum_finsetSum fun i _ ↦ summable_sum fun j _ ↦ (hu_mul i j).mul_right _]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Summable.tsum_finsetSum fun j _ ↦ (hu_mul i j).mul_right _]
    exact Finset.sum_congr rfl fun j _ ↦ tsum_mul_right
  have hev_eq : ∀ᶠ n in atTop,
      (∑' x : 𝒳, ∫ ω, ⟪kernelPiGrad P π k θ_star x, thetaHat (m n) ω - θ_star⟫_ℝ ^ 2 ∂Q) -
        g (m n) * gradCovTrace P π k θ_star Sigma =
      ∑ i : Fin r, ∑ j : Fin r,
        (∑' x : 𝒳, ⟪kernelPiGrad P π k θ_star x, u i⟫_ℝ * ⟪kernelPiGrad P π k θ_star x, u j⟫_ℝ) *
          ((u i).ofLp ⬝ᵥ
            (paramErrCovMatrix (fun ω ↦ thetaHat (m n) ω - θ_star) Q *ᵥ (u j).ofLp) -
            g (m n) * ((u i).ofLp ⬝ᵥ (Sigma *ᵥ (u j).ofLp))) := by
    filter_upwards [hTheta, hm_top.eventually hL2] with n hΘ hl2
    have htsum_lhs :
        ∑' x : 𝒳, ∫ ω, ⟪kernelPiGrad P π k θ_star x, thetaHat (m n) ω - θ_star⟫_ℝ ^ 2 ∂Q =
        ∑ i : Fin r, ∑ j : Fin r,
          (∑' x : 𝒳,
            ⟪kernelPiGrad P π k θ_star x, u i⟫_ℝ * ⟪kernelPiGrad P π k θ_star x, u j⟫_ℝ) *
            ((u i).ofLp ⬝ᵥ
              (paramErrCovMatrix (fun ω ↦ thetaHat (m n) ω - θ_star) Q *ᵥ (u j).ofLp)) := by
      have hint_x (x : 𝒳) :
          ∫ ω, ⟪kernelPiGrad P π k θ_star x, thetaHat (m n) ω - θ_star⟫_ℝ ^ 2 ∂Q =
          ∑ i : Fin r, ∑ j : Fin r,
            (⟪kernelPiGrad P π k θ_star x, u i⟫_ℝ * ⟪kernelPiGrad P π k θ_star x, u j⟫_ℝ) *
              ((u i).ofLp ⬝ᵥ
                (paramErrCovMatrix (fun ω ↦ thetaHat (m n) ω - θ_star) Q *ᵥ (u j).ofLp)) := by
        have hcoord (i : Fin r) : MemLp (fun ω ↦ ⟪u i, thetaHat (m n) ω - θ_star⟫_ℝ) 2 Q :=
          (hl2.norm.const_mul ‖u i‖).mono
            ((continuous_const.inner continuous_id).comp_aestronglyMeasurable
              hl2.aestronglyMeasurable)
            (.of_forall fun ω ↦ by
              simpa only [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (norm_nonneg _)
                (norm_nonneg _))] using abs_real_inner_le_norm (u i) (thetaHat (m n) ω - θ_star))
        have hpt (ω : Ω) :
            ⟪kernelPiGrad P π k θ_star x, thetaHat (m n) ω - θ_star⟫_ℝ ^ 2 =
            ∑ i : Fin r, ∑ j : Fin r,
              (⟪kernelPiGrad P π k θ_star x, u i⟫_ℝ * ⟪kernelPiGrad P π k θ_star x, u j⟫_ℝ) *
                (⟪u i, thetaHat (m n) ω - θ_star⟫_ℝ * ⟪u j, thetaHat (m n) ω - θ_star⟫_ℝ) := by
          have hmem : thetaHat (m n) ω - θ_star ∈ S :=
            Submodule.subset_span ⟨thetaHat (m n) ω, hΘ ω, rfl⟩
          have hlin : ⟪kernelPiGrad P π k θ_star x, thetaHat (m n) ω - θ_star⟫_ℝ =
              ∑ i : Fin r, ⟪kernelPiGrad P π k θ_star x, u i⟫_ℝ *
                ⟪u i, thetaHat (m n) ω - θ_star⟫_ℝ := by
            calc ⟪kernelPiGrad P π k θ_star x, thetaHat (m n) ω - θ_star⟫_ℝ
                = ⟪kernelPiGrad P π k θ_star x,
                    ∑ i : Fin r, ⟪u i, thetaHat (m n) ω - θ_star⟫_ℝ • u i⟫_ℝ := by
                    rw [hrep hmem]
              _ = ∑ i : Fin r, ⟪kernelPiGrad P π k θ_star x, u i⟫_ℝ *
                    ⟪u i, thetaHat (m n) ω - θ_star⟫_ℝ := by
                  simp only [inner_sum, real_inner_smul_right]
                  exact Finset.sum_congr rfl fun i _ ↦ by ring
          rw [hlin, sq, Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ ↦ by ring
        have hint_ij (i j : Fin r) : Integrable (fun ω ↦
            (⟪kernelPiGrad P π k θ_star x, u i⟫_ℝ * ⟪kernelPiGrad P π k θ_star x, u j⟫_ℝ) *
              (⟪u i, thetaHat (m n) ω - θ_star⟫_ℝ * ⟪u j, thetaHat (m n) ω - θ_star⟫_ℝ)) Q :=
          ((hcoord i).integrable_mul (hcoord j)).const_mul _
        rw [show (fun ω ↦ ⟪kernelPiGrad P π k θ_star x, thetaHat (m n) ω - θ_star⟫_ℝ ^ 2) =
            fun ω ↦ ∑ i : Fin r, ∑ j : Fin r,
              (⟪kernelPiGrad P π k θ_star x, u i⟫_ℝ * ⟪kernelPiGrad P π k θ_star x, u j⟫_ℝ) *
                (⟪u i, thetaHat (m n) ω - θ_star⟫_ℝ * ⟪u j, thetaHat (m n) ω - θ_star⟫_ℝ) from
            funext hpt]
        rw [integral_finsetSum Finset.univ fun i _ ↦
          integrable_finsetSum Finset.univ fun j _ ↦ hint_ij i j]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [integral_finsetSum Finset.univ fun j _ ↦ hint_ij i j]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [integral_const_mul, dotProduct_mulVec_paramErrCovMatrix_eq_integral hl2]
      simp_rw [hint_x]
      rw [Summable.tsum_finsetSum fun i _ ↦ summable_sum fun j _ ↦ (hu_mul i j).mul_right _]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Summable.tsum_finsetSum fun j _ ↦ (hu_mul i j).mul_right _]
      exact Finset.sum_congr rfl fun j _ ↦ tsum_mul_right
    rw [htsum_lhs, htr_exp, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  refine ⟨hsum_tr, ?_⟩
  have hdiff_ij (i j : Fin r) : (fun n : ℕ ↦
      (∑' x : 𝒳, ⟪kernelPiGrad P π k θ_star x, u i⟫_ℝ * ⟪kernelPiGrad P π k θ_star x, u j⟫_ℝ) *
        ((u i).ofLp ⬝ᵥ
          (paramErrCovMatrix (fun ω ↦ thetaHat (m n) ω - θ_star) Q *ᵥ (u j).ofLp) -
          g (m n) * ((u i).ofLp ⬝ᵥ (Sigma *ᵥ (u j).ofLp)))) =o[atTop] fun n ↦ g (m n) := by
    have heq_coord : (fun n : ℕ ↦ (u i).ofLp ⬝ᵥ
          (paramErrCovMatrix (fun ω ↦ thetaHat (m n) ω - θ_star) Q *ᵥ (u j).ofLp) -
          g (m n) * ((u i).ofLp ⬝ᵥ (Sigma *ᵥ (u j).ofLp))) = fun n ↦
        ∑ a : Fin d, ∑ b : Fin d, (u i a * u j b) *
          (paramErrCovMatrix (fun ω ↦ thetaHat (m n) ω - θ_star) Q a b -
            g (m n) * Sigma a b) := by
      ext n
      simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring
    refine Asymptotics.IsLittleO.const_mul_left ?_ _
    rw [heq_coord]
    exact (Asymptotics.IsLittleO.sum (s := (Finset.univ : Finset (Fin d))) fun a _ ↦
      Asymptotics.IsLittleO.sum (s := (Finset.univ : Finset (Fin d))) fun b _ ↦
        ((hcov a b).comp_tendsto hm_top).const_mul_left (u i a * u j b)).congr_left fun _ ↦
          by simp [Finset.sum_apply]
  exact ((Asymptotics.IsLittleO.sum (s := (Finset.univ : Finset (Fin r))) fun i _ ↦
    Asymptotics.IsLittleO.sum (s := (Finset.univ : Finset (Fin r))) fun j _ ↦
      hdiff_ij i j).congr_left fun _ ↦ by simp [Finset.sum_apply]).congr'
    (hev_eq.mono fun _ h ↦ h.symm) (.of_forall fun _ ↦ rfl)

private lemma memLp_lookAheadEst_data {𝒳 Ω : Type*} [MeasurableSpace 𝒳]
    [MeasurableSingletonClass 𝒳] [MeasurableSpace Ω] {P : Kernel 𝒳 𝒳} [IsMarkovKernel P]
    {π : Measure 𝒳} [IsProbabilityMeasure π] (hπ : P.Invariant π) {Y : ℕ → Ω → 𝒳}
    {Q : Measure Ω} (hY : IsMarkovScheme Y π P Q) (k N : ℕ) (x : 𝒳) :
    MemLp (lookAheadEst P Y k N x) 2 Q := by
  have := hY.isProbabilityMeasure
  have hs : MemLp (fun ω ↦ ∑ i ∈ Finset.Icc 1 N, lookAheadContrib P k x (Y i ω)) 2 Q := by
    rw [show (fun ω ↦ ∑ i ∈ Finset.Icc 1 N, lookAheadContrib P k x (Y i ω)) =
        ∑ i ∈ Finset.Icc 1 N, fun ω ↦ lookAheadContrib P k x (Y i ω) by ext; simp]
    exact memLp_finsetSum' _ fun i hi ↦ MemLp.of_bound
      ((measurable_lookAheadContrib P k x).comp_aemeasurable
        (hY.hasLaw_stationary hπ (Finset.mem_Icc.mp hi).1).aemeasurable).aestronglyMeasurable
      1 (.of_forall fun _ ↦ by simpa [Real.norm_eq_abs] using abs_lookAheadContrib_le_one _ _ _ _)
  exact (hs.const_mul (N : ℝ)⁻¹).ae_eq (.of_forall fun _ ↦ by simp [lookAheadEst_def])

theorem totalMSE_lookAheadEst_eq_totalVariance {𝒳 Ω : Type*} [MeasurableSpace 𝒳]
    [Countable 𝒳] [MeasurableSingletonClass 𝒳] [MeasurableSpace Ω] {P : Kernel 𝒳 𝒳}
    [IsMarkovKernel P] {π : Measure 𝒳} [IsProbabilityMeasure π] (hπ : P.Invariant π)
    {X : ℕ → Ω → 𝒳} {Q : Measure Ω} (hX : IsMarkovScheme X π P Q) (k : ℕ) {N : ℕ} (hN : 0 < N) :
    totalMSE (lookAheadEst P X k N) π Q = totalVariance (lookAheadEst P X k N) Q := by
  have := hX.isProbabilityMeasure
  rw [totalMSE_def, totalVariance_def]
  refine tsum_congr fun x ↦ ?_
  rw [pointwiseMSE_eq_sq_bias_add_variance (π.real {x}) (memLp_lookAheadEst_data hπ hX k N x),
    pointwiseBias_def, integral_lookAheadEst_eq_of_isMarkovScheme hπ hX k hN x,
    sub_self, sq, mul_zero, zero_add]

private lemma exists_pos_lower_bound_totalMSE_lookAheadEst {𝒳 Ω : Type*} [MeasurableSpace 𝒳]
    [Countable 𝒳] [MeasurableSingletonClass 𝒳] [MeasurableSpace Ω] {P : Kernel 𝒳 𝒳}
    [IsMarkovKernel P] {π : Measure 𝒳} [IsProbabilityMeasure π] (hP : IsUniformlyErgodic P π)
    (hπ : P.Invariant π) {X : ℕ → Ω → 𝒳} {Q : Measure Ω} (hX : IsMarkovScheme X π P Q) (k : ℕ)
    (hV : 0 < ∑' x : 𝒳, asymptoticVarPt P π k x) :
    ∃ c > (0 : ℝ), ∀ N : ℕ, 0 < N → c / (N : ℝ) ≤ totalMSE (lookAheadEst P X k N) π Q := by
  have := hX.isProbabilityMeasure
  have hmse_pos {N : ℕ} (hN : 0 < N) : 0 < totalMSE (lookAheadEst P X k N) π Q := by
    have hmse_nn : 0 ≤ totalMSE (lookAheadEst P X k N) π Q := by
      rw [totalMSE_def]; exact tsum_nonneg fun x ↦ by
        rw [pointwiseMSE_def]; exact integral_nonneg fun _ ↦ sq_nonneg _
    refine lt_of_le_of_ne hmse_nn fun h0 ↦ ?_
    have hZ_meas (m : ℕ) : AEMeasurable (fun ω ↦ X (m + 1) ω) Q :=
      (measurable_pi_apply m).comp_aemeasurable (isMarkovScheme_iff.mp hX).aemeasurable
    let Z : ℕ → Ω → 𝒳 := fun m ↦ (hZ_meas m).mk (fun ω ↦ X (m + 1) ω)
    have hZ_m (m : ℕ) : Measurable (Z m) := (hZ_meas m).measurable_mk
    have hZ_ae : ∀ᵐ ω ∂Q, ∀ m, Z m ω = X (m + 1) ω :=
      ae_all_iff.mpr fun m ↦ (hZ_meas m).ae_eq_mk.symm
    have hZ_law : HasLaw (fun ω m ↦ Z m ω) (markovChainLaw π P) Q :=
      ⟨(Measurable.of_eval hZ_m).aemeasurable, by
        rw [← (isMarkovScheme_iff.mp hX).map_eq]
        exact Measure.map_congr (hZ_ae.mono fun _ ↦ funext)⟩
    have hblock_ae (b : ℕ) (x : 𝒳) :
        (fun ω ↦ tailOracleLookAheadEst (fun (_ : EuclideanSpace ℝ (Fin 0)) ↦ P) 0 X
          (fun _ ↦ b * N) k ((b + 1) * N) x ω) =ᵐ[Q] fun _ ↦ π.real {x} := by
      let Y : ℕ → Ω → 𝒳 := fun i ω ↦ X (b * N + i) ω
      have hY_mc : IsMarkovScheme Y π P Q := by
        rw [isMarkovScheme_iff]
        have hshift : HasLaw (processShift Z (b * N)) (markovChainLaw π P) Q :=
          ⟨(measurable_processShift fun _ ↦ hZ_m _).aemeasurable, by
            rw [processShift_eq_shift_iterate, ← Measure.map_map (measurable_shift_iterate (b * N))
              (Measurable.of_eval hZ_m), hZ_law.map_eq, Measure.markovChainLaw_map_shift_iterate,
              hπ.pow_comp (b * N)]⟩
        exact hshift.congr (hZ_ae.mono fun ω hω ↦ funext fun j ↦ by
          dsimp only [Y]; rw [processShift_apply, hω (b * N + j), add_assoc])
      have hsub : (b + 1) * N - b * N = N := by rw [add_mul, one_mul, Nat.add_sub_cancel_left]
      have hsh : tailOracleLookAheadEst (fun (_ : EuclideanSpace ℝ (Fin 0)) ↦ P) 0 X
          (fun _ ↦ b * N) k ((b + 1) * N) = lookAheadEst P Y k N := by
        simpa [Y, hsub] using tailOracleLookAheadEst_eq_lookAheadEst_shift
          (fun (_ : EuclideanSpace ℝ (Fin 0)) ↦ P) 0 X (fun _ ↦ b * N) k ((b + 1) * N)
      have hvar_b : totalVariance (lookAheadEst P Y k N) Q = 0 := by
        rw [← totalMSE_lookAheadEst_eq_totalVariance hπ hY_mc k hN, ← hsh,
          totalMSE_tailOracleLookAheadEst_eq_lookAheadEst hπ hX
          (P := fun (_ : EuclideanSpace ℝ (Fin 0)) ↦ P), hsub, ← h0]
      have hpt0 : Var[lookAheadEst P Y k N x; Q] = 0 := le_antisymm
        (((summable_variance_lookAheadEst_of_isMarkovScheme hY_mc k N).le_tsum x fun _ _ ↦
          variance_nonneg _ _).trans_eq (by simpa only [totalVariance_def] using hvar_b))
        (variance_nonneg _ _)
      have hae_c := ae_eq_integral_of_variance_eq_zero (memLp_lookAheadEst_data hπ hY_mc k N x) hpt0
      rw [integral_lookAheadEst_eq_of_isMarkovScheme hπ hY_mc k hN x] at hae_c
      exact hae_c.mono fun ω hω ↦ by dsimp only; rwa [hsh]
    have hblocks_sum (r : ℕ) (x : 𝒳) (ω : Ω) :
        ∑ i ∈ Finset.Icc 1 ((r + 1) * N), lookAheadContrib P k x (X i ω) =
          ∑ b ∈ Finset.range (r + 1), ∑ i ∈ Finset.Icc (b * N + 1) ((b + 1) * N),
            lookAheadContrib P k x (X i ω) := by
      induction r with | zero => simp | succ r ih =>
        rw [Finset.sum_range_succ, ← ih, ← Finset.sum_union (Finset.disjoint_left.mpr fun i h1 h2 ↦
          by have := (Finset.mem_Icc.mp h1).2; have := (Finset.mem_Icc.mp h2).1; omega)]
        refine Finset.sum_congr (Finset.ext fun i ↦ ?_) fun _ _ ↦ rfl
        simp only [Finset.mem_Icc, Finset.mem_union]
        exact ⟨fun ⟨h1, h2⟩ ↦ if hi : i ≤ (r + 1) * N then Or.inl ⟨h1, hi⟩
            else Or.inr ⟨by omega, h2⟩,
          fun h ↦ by rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> constructor <;> nlinarith⟩
    have hmult (r : ℕ) : totalMSE (lookAheadEst P X k ((r + 1) * N)) π Q = 0 := by
      have hae_x (x : 𝒳) :
          pointwiseMSE (lookAheadEst P X k ((r + 1) * N) x) (π.real {x}) Q = 0 := by
        rw [pointwiseMSE_def]
        have hae0 : (fun ω ↦ (lookAheadEst P X k ((r + 1) * N) x ω - π.real {x}) ^ 2) =ᵐ[Q]
            fun _ ↦ (0 : ℝ) := ((ae_ball_iff (Finset.countable_toSet _)).mpr fun b _ ↦
          hblock_ae b x).mono fun ω hω ↦ by
            have hbs (b : ℕ) (hb : b ∈ Finset.range (r + 1)) :
                ∑ i ∈ Finset.Icc (b * N + 1) ((b + 1) * N), lookAheadContrib P k x (X i ω) =
                  (N : ℝ) * π.real {x} := by
              have hb' := hω b hb
              dsimp only at hb'
              rw [tailOracleLookAheadEst_def, show (b + 1) * N - b * N = N by
                rw [add_mul, one_mul, Nat.add_sub_cancel_left]] at hb'
              calc _ = (N : ℝ) * ((N : ℝ)⁻¹ * ∑ i ∈ Finset.Icc (b * N + 1) ((b + 1) * N),
                    lookAheadContrib P k x (X i ω)) := by
                    field_simp [Nat.cast_ne_zero.mpr hN.ne']
                _ = (N : ℝ) * π.real {x} := by rw [hb']
            have hval : lookAheadEst P X k ((r + 1) * N) x ω = π.real {x} := by
              rw [lookAheadEst_def, hblocks_sum, Finset.sum_congr rfl hbs, Finset.sum_const,
                Finset.card_range, nsmul_eq_mul, Nat.cast_mul, mul_inv]
              field_simp [Nat.cast_ne_zero.mpr hN.ne',
                (by positivity : ((r + 1 : ℕ) : ℝ) ≠ 0)]
            simp [hval]
        rw [integral_congr_ae hae0, integral_zero]
      rw [totalMSE_def]; simp_rw [hae_x, tsum_zero]
    have hlim_sub := (tendsto_mul_totalVariance_of_isMarkovScheme hP hπ hX k).comp
      (f := fun r ↦ (r + 1) * N)
      (tendsto_atTop_atTop.mpr fun M ↦ ⟨M, fun r hr ↦ by nlinarith⟩)
    have hzero_sub : (fun r : ℕ ↦
        (((r + 1) * N : ℕ) : ℝ) * totalVariance (lookAheadEst P X k ((r + 1) * N)) Q) =
        fun _ ↦ 0 := funext fun r ↦ by
      rw [← totalMSE_lookAheadEst_eq_totalVariance hπ hX k (Nat.mul_pos (Nat.succ_pos r) hN),
        hmult r, mul_zero]
    have hlim0 : Tendsto (fun r : ℕ ↦ (0 : ℝ)) atTop (𝓝 (∑' x : 𝒳, asymptoticVarPt P π k x)) :=
      hlim_sub.congr (fun r ↦ congrFun hzero_sub r)
    exact hV.ne (tendsto_nhds_unique tendsto_const_nhds hlim0)
  have hlim := tendsto_mul_totalVariance_of_isMarkovScheme hP hπ hX k
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp ((tendsto_order.mp hlim).1
    ((∑' x : 𝒳, asymptoticVarPt P π k x) / 2) (by linarith))
  let s : Finset ℕ := Finset.Icc 1 (N₀ + 1)
  let f : ℕ → ℝ := fun r ↦ (r : ℝ) * totalMSE (lookAheadEst P X k r) π Q
  obtain ⟨r₀, hr₀_mem, hr₀_min⟩ := s.exists_min_image f ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩⟩
  have hr₀_pos : 0 < f r₀ := mul_pos (by exact_mod_cast (Finset.mem_Icc.mp hr₀_mem).1)
    (hmse_pos (Finset.mem_Icc.mp hr₀_mem).1)
  refine ⟨min ((∑' x : 𝒳, asymptoticVarPt P π k x) / 2) (f r₀), lt_min (by linarith) hr₀_pos,
    fun N hN ↦ ?_⟩
  rw [div_le_iff₀ (by exact_mod_cast hN : (0 : ℝ) < (N : ℝ)), mul_comm]
  by_cases hle : N ≤ N₀ + 1
  · exact (min_le_right _ _).trans (hr₀_min N (Finset.mem_Icc.mpr ⟨hN, hle⟩))
  · exact (min_le_left _ _).trans ((totalMSE_lookAheadEst_eq_totalVariance hπ hX k hN).symm ▸
      (hN₀ N (by omega)).le)

/-- Quadratic matrix-trace asymptotic equivalence helper:
`A m = g m * Sigma + o(g m)` entrywise implies `Tr(Gᵀ A m G) = g m * Tr(Gᵀ Sigma G) + o(g m)`. -/
theorem trace_quad_sub_isLittleO {d : ℕ} {𝒳 : Type*} [Fintype 𝒳]
    (G : Matrix (Fin d) 𝒳 ℝ) {A : ℕ → Matrix (Fin d) (Fin d) ℝ}
    {Sigma : Matrix (Fin d) (Fin d) ℝ} {g : ℕ → ℝ}
    (hcov : ∀ i j, (fun m ↦ A m i j - g m * Sigma i j) =o[atTop] g) :
    (fun m ↦ (Gᵀ * A m * G).trace - g m * (Gᵀ * Sigma * G).trace) =o[atTop] g := by
  have heq : (fun m ↦ (Gᵀ * A m * G).trace - g m * (Gᵀ * Sigma * G).trace) = fun m ↦
      ∑ x : 𝒳, ∑ i : Fin d, ∑ j : Fin d, (G i x * G j x) * (A m i j - g m * Sigma i j) := by
    ext m; simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply,
      Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun x _ ↦ ?_; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  rw [heq]
  exact (Asymptotics.IsLittleO.sum (s := (Finset.univ : Finset 𝒳)) fun x _ ↦
    Asymptotics.IsLittleO.sum (s := (Finset.univ : Finset (Fin d))) fun i _ ↦
      Asymptotics.IsLittleO.sum (s := (Finset.univ : Finset (Fin d))) fun j _ ↦
        (hcov i j).const_mul_left (G i x * G j x)).congr_left fun m ↦ by simp [Finset.sum_apply]

/-- Covariance second-moment rate `E[‖Δ_m‖^2] = O(g(m))` from `E[Δ_m Δ_mᵀ] = g(m) Σ + o(g(m))`. -/
theorem integral_norm_sq_isBigO_of_cov {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {Q : Measure Ω} {Δ : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {Sigma : Matrix (Fin d) (Fin d) ℝ}
    {g : ℕ → ℝ} (hL2 : ∀ᶠ m in atTop, MemLp (Δ m) 2 Q)
    (hcov : ∀ i j, (fun m ↦ paramErrCovMatrix (Δ m) Q i j - g m * Sigma i j) =o[atTop] g) :
    (fun m ↦ ∫ ω, ‖Δ m ω‖ ^ 2 ∂Q) =O[atTop] g := by
  have htr_o : (fun m ↦ (paramErrCovMatrix (Δ m) Q).trace - g m * Sigma.trace) =o[atTop] g := by
    rw [show (fun m ↦ (paramErrCovMatrix (Δ m) Q).trace - g m * Sigma.trace) =
        fun m ↦ ∑ i : Fin d, (paramErrCovMatrix (Δ m) Q i i - g m * Sigma i i) from
      funext fun m ↦ by simp [Matrix.trace, Finset.mul_sum, Finset.sum_sub_distrib]]
    exact (Asymptotics.IsLittleO.sum (s := (Finset.univ : Finset (Fin d))) fun i _ ↦
      hcov i i).congr_left fun m ↦ by simp [Finset.sum_apply]
  have hsum : (fun m ↦ (paramErrCovMatrix (Δ m) Q).trace) =O[atTop] g := by
    simpa only [sub_add_cancel] using
      htr_o.isBigO.add (((Asymptotics.isBigO_refl g atTop).const_mul_left Sigma.trace).congr_left
        fun m ↦ mul_comm _ _)
  refine hsum.congr' (hL2.mono fun m hm ↦ (integral_norm_sq_eq_trace_paramErrCovMatrix hm).symm)
    (.of_forall fun _ ↦ rfl)

/-- Lower bound on `n * MSE(plugIn)` combining the oracle variance `c_or / (n - m)` and the
parameter gradient-covariance trace `gradCovTrace P π k θ_star Sigma * g(m)` on countable `𝒳`. -/
theorem mse_lower_bound_of_cov {d : ℕ} {𝒳 Ω : Type*} [MeasurableSpace 𝒳] [Countable 𝒳]
    [MeasurableSingletonClass 𝒳] [MeasurableSpace Ω]
    {P : EuclideanSpace ℝ (Fin d) → Kernel 𝒳 𝒳} {π : Measure 𝒳} [IsProbabilityMeasure π]
    {Θ : Set (EuclideanSpace ℝ (Fin d))} {θ_star : EuclideanSpace ℝ (Fin d)} (k : ℕ)
    [IsMarkovKernel (P θ_star)] (hUE : IsUniformlyErgodic (P θ_star) π)
    (hinv : (P θ_star).Invariant π) (hA : ConditionA P Θ θ_star k)
    (hB : ConditionB P π Θ θ_star k) (hMarkov : ∀ θ ∈ Θ, IsMarkovKernel (P θ))
    {Sigma : Matrix (Fin d) (Fin d) ℝ} (hSigma : Sigma.PosSemidef)
    (hTr_ne : gradCovTrace P π k θ_star Sigma ≠ 0)
    (hV_pos : 0 < ∑' x : 𝒳, asymptoticVarPt (P θ_star) π k x)
    {Q : Measure Ω} {X : ℕ → Ω → 𝒳} {thetaHat : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    {g : ℕ → ℝ} {m : ℕ → ℕ} (hX : IsMarkovScheme X π (P θ_star) Q)
    (hcov : ∀ i j, (fun r : ℕ ↦ paramErrCovMatrix (fun ω ↦ thetaHat r ω - θ_star) Q i j -
      g r * Sigma i j) =o[atTop] g)
    (hg_lim : Tendsto g atTop (𝓝 0)) (hg_pos_m : ∀ᶠ n in atTop, 0 < g (m n))
    (hL3_o : (fun r : ℕ ↦ ∫ ω, ‖thetaHat r ω - θ_star‖ ^ 3 ∂Q) =o[atTop] g)
    (hm_top : Tendsto m atTop atTop) (hm_pos : ∀ᶠ n in atTop, 0 < m n)
    (hmn : ∀ᶠ n in atTop, m n < n) (hTheta : ∀ᶠ n in atTop, ∀ ω, thetaHat (m n) ω ∈ Θ)
    (hhat_meas : ∀ᶠ n in atTop, Measurable[MeasurableSpace.comap
      (fun ω (i : Fin (m n)) ↦ X (i.1 + 1) ω) inferInstance] (thetaHat (m n)))
    (hL3 : ∀ᶠ r in atTop, MemLp (fun ω ↦ thetaHat r ω - θ_star) 3 Q) :
    ∃ c_or > (0 : ℝ), ∀ᶠ n : ℕ in atTop,
      (c_or / 2) * ((n : ℝ) / ((n - m n : ℕ) : ℝ)) +
        (gradCovTrace P π k θ_star Sigma / 4) * ((n : ℝ) * g (m n)) ≤
        (n : ℝ) * totalMSE (plugInLookAheadEst P X thetaHat m k n) π Q := by
  have := hX.isProbabilityMeasure
  set c_tr := gradCovTrace P π k θ_star Sigma
  have hc_tr_pos : 0 < c_tr :=
    lt_of_le_of_ne (gradCovTrace_nonneg_of_posSemidef P π k θ_star hSigma) (Ne.symm hTr_ne)
  obtain ⟨c_or, hc_or_pos, hor_lb⟩ :=
    exists_pos_lower_bound_totalMSE_lookAheadEst hUE hinv hX k hV_pos
  obtain ⟨C₁, _, C₂, hC₂, C₃, hC₃, hbd⟩ := thm_3_1_mse_expansion_bound k hUE hinv hA hB hMarkov
  have hL2 : ∀ᶠ r in atTop, MemLp (fun ω ↦ thetaHat r ω - θ_star) 2 Q :=
    hL3.mono fun _ h ↦ h.mono_exponent (by norm_num)
  have htr_o := (tsum_integral_inner_kernelPiGrad_sq_sub_isLittleO_of_cov k hB hSigma hcov
    (hg_pos_m.mono fun _ h ↦ h.ne') hm_top hTheta hL2).2
  obtain ⟨K₂, hK₂_ev⟩ := Asymptotics.isBigO_iff.mp (integral_norm_sq_isBigO_of_cov hL2 hcov)
  set M₂ := max K₂ 1
  have hL3_small : ∀ᶠ n in atTop,
      C₁ * (∫ ω, ‖thetaHat (m n) ω - θ_star‖ ^ 3 ∂Q) ≤ (c_tr / 4) * g (m n) := by
    have hbd_r := (Asymptotics.isLittleO_iff.mp (hL3_o.comp_tendsto hm_top))
      (by positivity : 0 < c_tr / (4 * (C₁ + 1)))
    filter_upwards [hbd_r, hg_pos_m] with n hn hgp
    dsimp only [Function.comp_apply] at hn
    rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ ↦ pow_nonneg (norm_nonneg _) 3),
      Real.norm_eq_abs, abs_of_pos hgp] at hn
    calc C₁ * ∫ ω, ‖thetaHat (m n) ω - θ_star‖ ^ 3 ∂Q
        ≤ (C₁ + 1) * (c_tr / (4 * (C₁ + 1)) * g (m n)) := mul_le_mul (by linarith) hn
          (integral_nonneg fun _ ↦ pow_nonneg (norm_nonneg _) 3) (by positivity)
      _ = c_tr / 4 * g (m n) := by field_simp [show C₁ + 1 ≠ 0 by linarith]
  have hg_small : ∀ᶠ r in atTop, C₂ * Real.sqrt (M₂ * g r) + C₃ * (M₂ * g r) ≤ c_or / 2 := by
    have ht_mul : Tendsto (fun r : ℕ ↦ M₂ * g r) atTop (𝓝 0) :=
      by simpa only [mul_zero] using hg_lim.const_mul M₂
    have ht : Tendsto (fun r : ℕ ↦ C₂ * Real.sqrt (M₂ * g r) + C₃ * (M₂ * g r)) atTop (𝓝 0) := by
      simpa using ((Real.continuous_sqrt.tendsto 0).comp ht_mul).const_mul C₂ |>.add
        (ht_mul.const_mul C₃)
    exact ((tendsto_order.mp ht).2 (c_or / 2) (by linarith)).mono fun _ h ↦ h.le
  have htr_lb : ∀ᶠ n in atTop, (c_tr / 2) * g (m n) ≤
      ∑' x : 𝒳, ∫ ω, ⟪kernelPiGrad P π k θ_star x, thetaHat (m n) ω - θ_star⟫_ℝ ^ 2 ∂Q := by
    filter_upwards [(Asymptotics.isLittleO_iff.mp htr_o) (by linarith : (0 : ℝ) < c_tr / 2),
      hg_pos_m] with n hn hgp
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hgp] at hn
    have := (abs_sub_le_iff.mp hn).2
    change g (m n) * c_tr - _ ≤ _ at this; linarith
  refine ⟨c_or, hc_or_pos, ?_⟩
  filter_upwards [hm_pos, hmn, hTheta, hhat_meas, hm_top.eventually hL3,
    hm_top.eventually hK₂_ev, hg_pos_m, hL3_small, hm_top.eventually hg_small, htr_lb] with
    n hmp hmn' hΘ hhm hl3 hK2 hgp hl3s hgs htrlb
  have hN_pos : 0 < n - m n := by omega
  have hN_real : (0 : ℝ) < ((n - m n : ℕ) : ℝ) := by exact_mod_cast hN_pos
  have hL2_le : ∫ ω, ‖thetaHat (m n) ω - θ_star‖ ^ 2 ∂Q ≤ M₂ * g (m n) := by
    rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ ↦ sq_nonneg _),
      Real.norm_eq_abs, abs_of_pos hgp] at hK2
    exact hK2.trans (mul_le_mul_of_nonneg_right (le_max_left K₂ 1) hgp.le)
  have hdiff := hbd hX hmp hmn' hΘ hhm hl3
  rw [totalMSE_tailOracleLookAheadEst_eq_lookAheadEst hinv hX] at hdiff
  have hrem_abs := (abs_sub_le_iff.mp hdiff).2
  have hor := hor_lb (n - m n) hN_pos
  have hsq : C₂ * (Real.sqrt (∫ ω, ‖thetaHat (m n) ω - θ_star‖ ^ 2 ∂Q) /
        ((n - m n : ℕ) : ℝ)) +
      C₃ * ((∫ ω, ‖thetaHat (m n) ω - θ_star‖ ^ 2 ∂Q) / ((n - m n : ℕ) : ℝ)) ≤
      (c_or / 2) / ((n - m n : ℕ) : ℝ) := by
    rw [show C₂ * (Real.sqrt (∫ ω, ‖thetaHat (m n) ω - θ_star‖ ^ 2 ∂Q) / ((n - m n : ℕ) : ℝ)) +
        C₃ * ((∫ ω, ‖thetaHat (m n) ω - θ_star‖ ^ 2 ∂Q) / ((n - m n : ℕ) : ℝ)) =
        (C₂ * Real.sqrt (∫ ω, ‖thetaHat (m n) ω - θ_star‖ ^ 2 ∂Q) +
          C₃ * ∫ ω, ‖thetaHat (m n) ω - θ_star‖ ^ 2 ∂Q) / ((n - m n : ℕ) : ℝ) by ring]
    exact div_le_div_of_nonneg_right ((add_le_add (mul_le_mul_of_nonneg_left
      (Real.sqrt_le_sqrt hL2_le) hC₂) (mul_le_mul_of_nonneg_left hL2_le hC₃)).trans hgs) hN_real.le
  set orac := totalMSE (lookAheadEst (P θ_star) X k (n - m n)) π Q
  set tr := ∑' x : 𝒳, ∫ ω, ⟪kernelPiGrad P π k θ_star x, thetaHat (m n) ω - θ_star⟫_ℝ ^ 2 ∂Q
  set plug := totalMSE (plugInLookAheadEst P X thetaHat m k n) π Q
  set rem₁ := C₁ * ∫ ω, ‖thetaHat (m n) ω - θ_star‖ ^ 3 ∂Q
  set rem₂ := C₂ * (Real.sqrt (∫ ω, ‖thetaHat (m n) ω - θ_star‖ ^ 2 ∂Q) / ((n - m n : ℕ) : ℝ)) +
    C₃ * ((∫ ω, ‖thetaHat (m n) ω - θ_star‖ ^ 2 ∂Q) / ((n - m n : ℕ) : ℝ))
  have hrem_le : orac + tr - plug ≤ rem₁ + rem₂ := by linarith
  have htr_sub : (c_tr / 4) * g (m n) ≤ tr - rem₁ := by
    change (c_tr / 2) * g (m n) ≤ tr at htrlb; linarith
  have hor_sub : (c_or / 2) / ((n - m n : ℕ) : ℝ) ≤ orac - rem₂ := by
    have hhalf : c_or / ((n - m n : ℕ) : ℝ) - (c_or / 2) / ((n - m n : ℕ) : ℝ) =
        (c_or / 2) / ((n - m n : ℕ) : ℝ) := by ring
    linarith
  have hmse_lb : (c_or / 2) / ((n - m n : ℕ) : ℝ) + (c_tr / 4) * g (m n) ≤ plug := by linarith
  have hmul := mul_le_mul_of_nonneg_left hmse_lb (Nat.cast_nonneg n)
  calc (c_or / 2) * ((n : ℝ) / ((n - m n : ℕ) : ℝ)) + (c_tr / 4) * ((n : ℝ) * g (m n))
      = (n : ℝ) * ((c_or / 2) / ((n - m n : ℕ) : ℝ) + (c_tr / 4) * g (m n)) := by ring
    _ ≤ (n : ℝ) * plug := hmul

/-- If `g ~[atTop] (fun r ↦ (r : ℝ)⁻¹)`, then `(r : ℝ) * g r → 1` as `r → ∞`. -/
theorem tendsto_nat_mul_eq_one_of_equiv_inv {g : ℕ → ℝ}
    (hg : g ~[atTop] fun r : ℕ ↦ (r : ℝ)⁻¹) :
    Tendsto (fun r : ℕ ↦ (r : ℝ) * g r) atTop (𝓝 1) := by
  have h1 := (Asymptotics.isEquivalent_iff_tendsto_one
    (eventually_ge_atTop 1 |>.mono fun r hr ↦ inv_ne_zero (Nat.cast_ne_zero.mpr (by omega)))).mp hg
  exact h1.congr' (eventually_ge_atTop 1 |>.mono fun r _ ↦ by
    dsimp only [Pi.div_apply]; rw [div_inv_eq_mul, mul_comm])

/-- If `u > 0` eventually and `u =o(n)`, then `(n : ℝ) / u n → ∞`. -/
theorem tendsto_inv_ratio_of_isLittleO {u : ℕ → ℝ} (hu_pos : ∀ᶠ n in atTop, 0 < u n)
    (hu_o : u =o[atTop] fun n : ℕ ↦ (n : ℝ)) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) / u n) atTop atTop := by
  have hdiv : Tendsto (fun n : ℕ ↦ u n / (n : ℝ)) atTop (𝓝 0) :=
    (Asymptotics.isLittleO_iff_tendsto' (eventually_ge_atTop 1 |>.mono fun n hn h0 ↦
      absurd h0 (Nat.cast_ne_zero.mpr (by omega)))).mp hu_o
  exact (tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
    hdiv (hu_pos.and (eventually_ge_atTop 1) |>.mono fun n ⟨hup, hn⟩ ↦
      div_pos hup (by exact_mod_cast hn)))).congr fun n ↦ inv_div _ _

/-- Shared asymptotic MSE formula for `plugInLookAheadEst` on countable `𝒳` from split limit
`n / (n - m) → L_sub`, parameter-rate limit `n * g(m) → L_ng`, `g(m) → 0`, and
`n * m^{-3/2} → 0`. -/
theorem amse_plugIn_of_limits {d : ℕ} {𝒳 Ω : Type*} [MeasurableSpace 𝒳] [Countable 𝒳]
    [MeasurableSingletonClass 𝒳] [MeasurableSpace Ω]
    {P : EuclideanSpace ℝ (Fin d) → Kernel 𝒳 𝒳} {π : Measure 𝒳} [IsProbabilityMeasure π]
    {Θ : Set (EuclideanSpace ℝ (Fin d))} {θ_star : EuclideanSpace ℝ (Fin d)} (k : ℕ)
    [IsMarkovKernel (P θ_star)] (hUE : IsUniformlyErgodic (P θ_star) π)
    (hinv : (P θ_star).Invariant π) (hA : ConditionA P Θ θ_star k)
    (hB : ConditionB P π Θ θ_star k) (hMarkov : ∀ θ ∈ Θ, IsMarkovKernel (P θ))
    {Sigma : Matrix (Fin d) (Fin d) ℝ} (hSigma : Sigma.PosSemidef) {Q : Measure Ω}
    {X : ℕ → Ω → 𝒳} {thetaHat : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {g : ℕ → ℝ} {m : ℕ → ℕ}
    (hX : IsMarkovScheme X π (P θ_star) Q)
    (hcov : ∀ i j, (fun r : ℕ ↦ paramErrCovMatrix (fun ω ↦ thetaHat r ω - θ_star) Q i j -
      g r * Sigma i j) =o[atTop] g)
    (hL3_O : (fun r : ℕ ↦ ∫ ω, ‖thetaHat r ω - θ_star‖ ^ 3 ∂Q) =O[atTop]
      fun r : ℕ ↦ (r : ℝ) ^ (-(3 / 2 : ℝ)))
    (hm_top : Tendsto m atTop atTop) (hm_pos : ∀ᶠ n in atTop, 0 < m n)
    (hmn : ∀ᶠ n in atTop, m n < n) (hsub_top : Tendsto (fun n ↦ n - m n) atTop atTop)
    {L_sub L_ng : ℝ}
    (hratio_sub : Tendsto (fun n : ℕ ↦ (n : ℝ) / ((n - m n : ℕ) : ℝ)) atTop (𝓝 L_sub))
    (hng_lim : Tendsto (fun n : ℕ ↦ (n : ℝ) * g (m n)) atTop (𝓝 L_ng))
    (hg_zero : Tendsto (fun n : ℕ ↦ g (m n)) atTop (𝓝 0))
    (hg_ne : ∀ᶠ n in atTop, g (m n) ≠ 0)
    (hnm32 : Tendsto (fun n : ℕ ↦ (n : ℝ) * (m n : ℝ) ^ (-(3 / 2 : ℝ))) atTop (𝓝 0))
    (hTheta : ∀ᶠ n in atTop, ∀ ω, thetaHat (m n) ω ∈ Θ)
    (hhat_meas : ∀ᶠ n in atTop, Measurable[MeasurableSpace.comap
      (fun ω (i : Fin (m n)) ↦ X (i.1 + 1) ω) inferInstance] (thetaHat (m n)))
    (hL3 : ∀ᶠ r in atTop, MemLp (fun ω ↦ thetaHat r ω - θ_star) 3 Q) :
    asymptoticMSE (plugInLookAheadEst P X thetaHat m k) π Q =
      ENNReal.ofReal ((∑' x : 𝒳, asymptoticVarPt (P θ_star) π k x) * L_sub +
        L_ng * gradCovTrace P π k θ_star Sigma) := by
  have := hX.isProbabilityMeasure
  have horac_lim :
      Tendsto (fun n : ℕ ↦ (n : ℝ) * totalMSE (tailOracleLookAheadEst P θ_star X m k n) π Q)
        atTop (𝓝 ((∑' x : 𝒳, asymptoticVarPt (P θ_star) π k x) * L_sub)) := by
    have h1 := ((tendsto_mul_totalVariance_of_isMarkovScheme hUE hinv hX k).comp hsub_top).mul
      hratio_sub
    refine h1.congr' (hmn.mono fun n hmn' ↦ ?_)
    have hN : 0 < n - m n := by omega
    have hNp : (0 : ℝ) < ((n - m n : ℕ) : ℝ) := by exact_mod_cast hN
    dsimp only [Function.comp_apply]
    rw [totalMSE_tailOracleLookAheadEst_eq_lookAheadEst hinv hX,
      totalMSE_lookAheadEst_eq_totalVariance hinv hX k hN]
    field_simp [hNp.ne']
  set c_tr := gradCovTrace P π k θ_star Sigma
  have hL2 : ∀ᶠ r in atTop, MemLp (fun ω ↦ thetaHat r ω - θ_star) 2 Q :=
    hL3.mono fun _ h ↦ h.mono_exponent (by norm_num)
  have hquad_lim : Tendsto (fun n : ℕ ↦ (n : ℝ) *
      ∑' x : 𝒳, ∫ ω, ⟪kernelPiGrad P π k θ_star x, thetaHat (m n) ω - θ_star⟫_ℝ ^ 2 ∂Q)
      atTop (𝓝 (L_ng * c_tr)) := by
    have htr_o := (tsum_integral_inner_kernelPiGrad_sq_sub_isLittleO_of_cov k hB hSigma hcov
      hg_ne hm_top hTheta hL2).2
    have hdiv : Tendsto (fun n : ℕ ↦
        ((∑' x : 𝒳, ∫ ω, ⟪kernelPiGrad P π k θ_star x, thetaHat (m n) ω - θ_star⟫_ℝ ^ 2 ∂Q) -
          g (m n) * c_tr) / g (m n)) atTop (𝓝 0) :=
      htr_o.tendsto_div_nhds_zero
    have hmul0 : Tendsto (fun n : ℕ ↦
        (((∑' x : 𝒳, ∫ ω, ⟪kernelPiGrad P π k θ_star x, thetaHat (m n) ω - θ_star⟫_ℝ ^ 2 ∂Q) -
          g (m n) * c_tr) / g (m n)) * ((n : ℝ) * g (m n))) atTop (𝓝 (0 * L_ng)) :=
      hdiv.mul hng_lim
    rw [zero_mul] at hmul0
    have hsub : Tendsto (fun n : ℕ ↦ (n : ℝ) *
        ((∑' x : 𝒳, ∫ ω, ⟪kernelPiGrad P π k θ_star x, thetaHat (m n) ω - θ_star⟫_ℝ ^ 2 ∂Q) -
          g (m n) * c_tr)) atTop (𝓝 0) := by
      refine hmul0.congr' (hg_ne.mono fun n hgn ↦ ?_)
      field_simp [hgn]
    have hadd := hsub.add (hng_lim.mul_const c_tr)
    rw [zero_add] at hadd; exact hadd.congr fun n ↦ by ring
  have hL3_lim : Tendsto (fun n : ℕ ↦ (n : ℝ) * ∫ ω, ‖thetaHat (m n) ω - θ_star‖ ^ 3 ∂Q)
      atTop (𝓝 0) := by
    obtain ⟨C, hC⟩ := Asymptotics.isBigO_iff.mp (hL3_O.comp_tendsto hm_top)
    refine squeeze_zero_norm'
      (a := fun (n : ℕ) ↦ max C 0 * ((n : ℝ) * (m n : ℝ) ^ (-(3 / 2 : ℝ))))
      ?_ (by simpa only [mul_zero] using hnm32.const_mul (max C 0))
    filter_upwards [hC, hm_pos] with n hn hmp
    have hmp' : (0 : ℝ) < (m n : ℝ) := by exact_mod_cast hmp
    have hnn3 : 0 ≤ ∫ ω, ‖thetaHat (m n) ω - θ_star‖ ^ 3 ∂Q :=
      integral_nonneg fun _ ↦ pow_nonneg (norm_nonneg _) 3
    dsimp only [Function.comp_apply] at hn
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Nat.cast_nonneg n), abs_of_nonneg hnn3]
    rw [Real.norm_eq_abs, abs_of_nonneg hnn3, Real.norm_eq_abs,
      abs_of_pos (Real.rpow_pos_of_pos hmp' _)] at hn
    calc (n : ℝ) * ∫ ω, ‖thetaHat (m n) ω - θ_star‖ ^ 3 ∂Q
        ≤ (n : ℝ) * (max C 0 * (m n : ℝ) ^ (-(3 / 2 : ℝ))) :=
          mul_le_mul_of_nonneg_left (hn.trans (mul_le_mul_of_nonneg_right (le_max_left C 0)
            (Real.rpow_nonneg hmp'.le _))) (Nat.cast_nonneg n)
      _ = max C 0 * ((n : ℝ) * (m n : ℝ) ^ (-(3 / 2 : ℝ))) := by ring
  have hL2_O := integral_norm_sq_isBigO_of_cov hL2 hcov
  have hL2_lim : Tendsto (fun n : ℕ ↦ ∫ ω, ‖thetaHat (m n) ω - θ_star‖ ^ 2 ∂Q) atTop (𝓝 0) := by
    obtain ⟨C, hC⟩ := Asymptotics.isBigO_iff.mp (hL2_O.comp_tendsto hm_top)
    refine squeeze_zero_norm' (a := fun (n : ℕ) ↦ max C 0 * |g (m n)|) ?_
      (by simpa only [abs_zero, mul_zero] using hg_zero.abs.const_mul (max C 0))
    filter_upwards [hC] with n hn; rw [Real.norm_eq_abs] at hn ⊢
    exact hn.trans (mul_le_mul_of_nonneg_right (le_max_left C 0) (abs_nonneg _))
  have hrem_lim : Tendsto (fun n : ℕ ↦ (n : ℝ) *
      ((∫ ω, ‖thetaHat (m n) ω - θ_star‖ ^ 3 ∂Q) +
        Real.sqrt (∫ ω, ‖thetaHat (m n) ω - θ_star‖ ^ 2 ∂Q) / ((n - m n : ℕ) : ℝ) +
        (∫ ω, ‖thetaHat (m n) ω - θ_star‖ ^ 2 ∂Q) / ((n - m n : ℕ) : ℝ))) atTop (𝓝 0) := by
    have hsqrt_lim : Tendsto (fun n : ℕ ↦ Real.sqrt (∫ ω, ‖thetaHat (m n) ω - θ_star‖ ^ 2 ∂Q) *
        ((n : ℝ) / ((n - m n : ℕ) : ℝ))) atTop (𝓝 0) := by
      simpa using ((Real.continuous_sqrt.tendsto 0).comp hL2_lim).mul hratio_sub
    have hsq_lim : Tendsto (fun n : ℕ ↦ (∫ ω, ‖thetaHat (m n) ω - θ_star‖ ^ 2 ∂Q) *
        ((n : ℝ) / ((n - m n : ℕ) : ℝ))) atTop (𝓝 0) := by
      simpa using hL2_lim.mul hratio_sub
    have hadd := (hL3_lim.add hsqrt_lim).add hsq_lim
    rw [zero_add, zero_add] at hadd; exact hadd.congr fun (n : ℕ) ↦ by ring
  obtain ⟨C, hC⟩ := Asymptotics.isBigO_iff.mp
    (thm_3_1_mse_expansion k hUE hinv hA hB hMarkov hX hm_pos hmn hTheta hhat_meas
      (hm_top.eventually hL3))
  have hexp_lim : Tendsto (fun n : ℕ ↦ (n : ℝ) *
      (totalMSE (plugInLookAheadEst P X thetaHat m k n) π Q -
        totalMSE (tailOracleLookAheadEst P θ_star X m k n) π Q -
        ∑' x : 𝒳, ∫ ω, ⟪kernelPiGrad P π k θ_star x, thetaHat (m n) ω - θ_star⟫_ℝ ^ 2 ∂Q))
      atTop (𝓝 0) := by
    refine squeeze_zero_norm' (a := fun (n : ℕ) ↦ max C 0 * ((n : ℝ) *
        ((∫ ω, ‖thetaHat (m n) ω - θ_star‖ ^ 3 ∂Q) +
          Real.sqrt (∫ ω, ‖thetaHat (m n) ω - θ_star‖ ^ 2 ∂Q) / ((n - m n : ℕ) : ℝ) +
          (∫ ω, ‖thetaHat (m n) ω - θ_star‖ ^ 2 ∂Q) / ((n - m n : ℕ) : ℝ)))) ?_
      (by simpa only [mul_zero] using hrem_lim.const_mul (max C 0))
    filter_upwards [hC] with n hn
    have hnn : 0 ≤ (∫ ω, ‖thetaHat (m n) ω - θ_star‖ ^ 3 ∂Q) +
        Real.sqrt (∫ ω, ‖thetaHat (m n) ω - θ_star‖ ^ 2 ∂Q) / ((n - m n : ℕ) : ℝ) +
        (∫ ω, ‖thetaHat (m n) ω - θ_star‖ ^ 2 ∂Q) / ((n - m n : ℕ) : ℝ) := by
      have := integral_nonneg (μ := Q) fun ω ↦
        pow_nonneg (norm_nonneg (thetaHat (m n) ω - θ_star)) 3
      have := integral_nonneg (μ := Q) fun ω ↦ sq_nonneg (‖thetaHat (m n) ω - θ_star‖)
      positivity
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hnn] at hn
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Nat.cast_nonneg n)]
    calc (n : ℝ) * |totalMSE (plugInLookAheadEst P X thetaHat m k n) π Q -
          totalMSE (tailOracleLookAheadEst P θ_star X m k n) π Q -
          ∑' x : 𝒳, ∫ ω, ⟪kernelPiGrad P π k θ_star x, thetaHat (m n) ω - θ_star⟫_ℝ ^ 2 ∂Q|
        ≤ (n : ℝ) * (max C 0 * _) :=
          mul_le_mul_of_nonneg_left (hn.trans (mul_le_mul_of_nonneg_right (le_max_left C 0) hnn))
            (Nat.cast_nonneg n)
      _ = max C 0 * ((n : ℝ) * _) := by ring
  have hplug_lim : Tendsto (fun n : ℕ ↦
      (n : ℝ) * totalMSE (plugInLookAheadEst P X thetaHat m k n) π Q) atTop
      (𝓝 ((∑' x : 𝒳, asymptoticVarPt (P θ_star) π k x) * L_sub + L_ng * c_tr)) := by
    have hcomb := (hexp_lim.add horac_lim).add hquad_lim
    rw [zero_add] at hcomb; exact hcomb.congr fun n ↦ by ring
  rw [asymptoticMSE_def]; exact ((ENNReal.continuous_ofReal.tendsto _).comp hplug_lim).limsup_eq

end DefinitionsAndHelpers

end Papers.arxiv_2610_04069

end
end
