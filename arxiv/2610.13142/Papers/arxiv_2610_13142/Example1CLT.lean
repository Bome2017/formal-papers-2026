module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yoshiaki Inoue, Michel Mandjes, Liron
   Ravner, "Structure-Aware Online Optimization of the Age of Information with Unknown System
   Statistics", arXiv:2610.13142 (v1), https://arxiv.org/abs/2610.13142. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_13142.Example1CLTCov
public import Mathlib.Probability.Independence.InfinitePi
public import TauCeti.Probability.Distributions.Exponential.Basic

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Real.Sqrt
import Mathlib.MeasureTheory.Integral.Bochner.Set
import TauCeti.MeasureTheory.Function.TendstoInDistribution

/-!
# Example 1 (Part IIIb): Jacobians, Delta-Method CLTs, Variance Consistency, and CIs

This module completes the formalization of Appendix D of `arXiv:2610.13142v1` for Example 1
under standard Lean axioms, building on `Example1CLTCov`:

* **Exact Jacobians and Fréchet derivatives (`\eqref{eq:J-A}`, `\eqref{eq:JA-A}`)**:
  `fcfsGradJacobian`, `hasFDerivAt_fcfsGrad`, `fcfsMeanAoIParam`, `fcfsMeanAoIJacobian`, and
  `hasFDerivAt_fcfsMeanAoIParam`.
* **Delta-method CLTs (`\eqref{eq:CLT-g-A}` and objective CLT)**:
  `fcfsGradVar`, `fcfs_grad_clt_raw`, `fcfs_grad_clt_trunc`, `fcfsMeanAoIVar`,
  `fcfs_meanAoI_clt_raw`, and `fcfs_meanAoI_clt_trunc`.
* **Consistent plug-in variance estimators and asymptotic intervals (`\eqref{eq:CI-A}`)**:
  `fcfsGradVarHat`, `fcfsMeanAoIVarHat`, `fcfsGradCIHalfWidth`, `fcfsMeanAoICIHalfWidth`,
  almost-sure and in-probability consistency, Studentized CLTs, and CI coverage limits.
* **Non-vacuity witness**:
  `exists_fcfs_clt_witness` on `ProbabilityTheory.expMeasure 1` at `lam = 1 / 2`.

## Source correspondence

* `arXiv:2610.13142v1`, Appendix D (`\label{app:delta}`, `\eqref{eq:J-A}`–`\eqref{eq:JA-A}`,
  `\eqref{eq:CI-A}`).
-/

public section

open Filter Finset MeasureTheory ProbabilityTheory Set Topology
open scoped MeasureTheory ProbabilityTheory RealInnerProductSpace NNReal

namespace Papers.arxiv_2610_13142

/-! ### Internal Measurability, Calculus, Continuity, and Slutsky Helpers -/

private lemma measurable_coord (j : Fin 4) :
    Measurable (fun θ : EuclideanSpace ℝ (Fin 4) ↦ θ j) :=
  (PiLp.continuous_apply 2 (fun _ ↦ ℝ) j).measurable

private lemma measurable_fcfsGrad (lam : ℝ) : Measurable (fcfsGrad lam) := by
  rw [fcfsGrad_def]
  exact (((measurable_coord 1 |>.div
      (((measurable_const.sub (measurable_const.mul (measurable_coord 0))).pow_const 2).const_mul
        2)).sub
      ((measurable_coord 3).div (measurable_const.mul ((measurable_coord 2).pow_const 2)))).sub
    (measurable_const.div (measurable_const.mul (measurable_coord 2)))).add
    (((measurable_coord 0).mul (measurable_coord 3)).div ((measurable_coord 2).pow_const 2))

private lemma measurable_fcfsMeanAoIParam (lam : ℝ) :
    Measurable (fun θ : EuclideanSpace ℝ (Fin 4) ↦
      lam * θ 1 / (2 * (1 - lam * θ 0)) + θ 0 + (1 - lam * θ 0) / (lam * θ 2)) :=
  (((measurable_const.mul (measurable_coord 1)).div
      (measurable_const.mul (measurable_const.sub
        (measurable_const.mul (measurable_coord 0))))).add (measurable_coord 0)).add
    ((measurable_const.sub (measurable_const.mul (measurable_coord 0))).div
      (measurable_const.mul (measurable_coord 2)))

private lemma hasFDerivAt_div_euclidean {f g : EuclideanSpace ℝ (Fin 4) → ℝ}
    {f' g' : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ} {θ : EuclideanSpace ℝ (Fin 4)}
    (hf : HasFDerivAt f f' θ) (hg : HasFDerivAt g g' θ) (hg0 : g θ ≠ 0) :
    HasFDerivAt (fun x ↦ f x / g x) ((g θ)⁻¹ • f' - (f θ / g θ ^ 2) • g') θ := by
  have hinv : HasFDerivAt (fun x ↦ (g x)⁻¹) ((-(g θ ^ 2)⁻¹) • g') θ :=
    (hasDerivAt_inv hg0).comp_hasFDerivAt θ hg
  have hmul : HasFDerivAt (fun x ↦ f x * (g x)⁻¹)
      (f θ • ((-(g θ ^ 2)⁻¹) • g') + (g θ)⁻¹ • f') θ := hf.mul hinv
  simp_rw [← div_eq_mul_inv] at hmul
  refine hmul.congr_fderiv ?_
  ext v
  simp only [add_apply, sub_apply, smul_apply, smul_eq_mul, div_eq_mul_inv]
  ring

private lemma quadForm_continuous :
    Continuous (fun p : EuclideanSpace ℝ (Fin 4) × Matrix (Fin 4) (Fin 4) ℝ ↦
      p.1.ofLp ⬝ᵥ p.2.mulVec p.1.ofLp) := by
  have hcoord : ∀ a : Fin 4, Continuous (fun p : EuclideanSpace ℝ (Fin 4) ×
      Matrix (Fin 4) (Fin 4) ℝ ↦ p.1 a) := fun a ↦
    (PiLp.continuous_apply 2 (fun _ ↦ ℝ) a).comp continuous_fst
  have hmat : ∀ a b : Fin 4, Continuous (fun p : EuclideanSpace ℝ (Fin 4) ×
      Matrix (Fin 4) (Fin 4) ℝ ↦ p.2 a b) := fun a b ↦ by
    have h1 : Continuous (fun M : Matrix (Fin 4) (Fin 4) ℝ ↦ M a b) := by fun_prop
    exact h1.comp continuous_snd
  have heq : (fun p : EuclideanSpace ℝ (Fin 4) × Matrix (Fin 4) (Fin 4) ℝ ↦
      p.1.ofLp ⬝ᵥ p.2.mulVec p.1.ofLp) =
      fun p ↦ ∑ a : Fin 4, p.1 a * ∑ b : Fin 4, p.2 a b * p.1 b := by
    ext p; simp [dotProduct, Matrix.mulVec]
  rw [heq]
  exact continuous_finsetSum Finset.univ fun a _ ↦
    (hcoord a).mul (continuous_finsetSum Finset.univ fun b _ ↦ (hmat a b).mul (hcoord b))

private lemma tendsto_measureReal_ci_of_studentized {Ω Ω' Ω'' : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] [MeasurableSpace Ω'] {P' : Measure Ω'}
    [IsProbabilityMeasure P'] [MeasurableSpace Ω''] {P'' : Measure Ω''}
    [IsProbabilityMeasure P''] {gHat vHat : ℕ → Ω → ℝ} {gTrue v z : ℝ} {W : Ω' → ℝ}
    {Wstd : Ω'' → ℝ} (hv : 0 < v) (hz : 0 ≤ z)
    (hCLT : TendstoInDistribution (fun (n : ℕ) ω ↦ √(n : ℝ) * (gHat n ω - gTrue)) atTop
      W (fun _ ↦ P) P')
    (hW : HasLaw W (gaussianReal 0 (NNReal.mk v hv.le)) P')
    (hWstd : HasLaw Wstd (gaussianReal 0 1) P'')
    (hvHat_aem : ∀ n, AEMeasurable (vHat n) P)
    (hvHat_prob : ∀ ε > 0, Tendsto (fun n ↦ P.real {ω | ε ≤ |vHat n ω - v|}) atTop (𝓝 0)) :
    TendstoInDistribution (fun (n : ℕ) ω ↦ √(n : ℝ) * (gHat n ω - gTrue) / √(vHat n ω)) atTop
      Wstd (fun _ ↦ P) P'' ∧
    Tendsto (fun (n : ℕ) ↦ P.real {ω | gTrue ∈ Set.Icc
        (gHat n ω - z * √(vHat n ω) / √(n : ℝ)) (gHat n ω + z * √(vHat n ω) / √(n : ℝ))})
      atTop (𝓝 (cdf (gaussianReal 0 1) z - cdf (gaussianReal 0 1) (-z))) := by
  let c : ℝ := √v
  have hc : 0 < c := Real.sqrt_pos.mpr hv
  have hsq : NNReal.mk (c ^ 2) (sq_nonneg c) = NNReal.mk v hv.le := by
    ext; exact Real.sq_sqrt hv.le
  have hWc : HasLaw W (gaussianReal 0 (NNReal.mk (c ^ 2) (sq_nonneg c))) P' := hsq ▸ hW
  have hs_aem : ∀ n, AEMeasurable (fun ω ↦ √(vHat n ω)) P := fun n ↦
    Real.continuous_sqrt.measurable.comp_aemeasurable (hvHat_aem n)
  have hs_prob : ∀ ε > 0, Tendsto (fun n ↦ P.real {ω | ε ≤ |√(vHat n ω) - c|}) atTop (𝓝 0) := by
    intro ε hε
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp
      (Real.continuous_sqrt.continuousAt (x := v)) ε hε
    refine squeeze_zero (fun _ ↦ measureReal_nonneg)
      (fun n ↦ measureReal_mono (s₂ := {ω | δ ≤ |vHat n ω - v|})
        fun ω (hω : ε ≤ |√(vHat n ω) - c|) ↦ ?_)
      (hvHat_prob δ hδ_pos)
    change δ ≤ |vHat n ω - v|
    by_contra! hlt
    exact not_lt_of_ge hω (by simpa only [Real.dist_eq] using hδ (by rwa [Real.dist_eq]))
  have hStud : TendstoInDistribution (fun (n : ℕ) ω ↦ √(n : ℝ) * (gHat n ω - gTrue) / √(vHat n ω))
      atTop Wstd (fun _ ↦ P) P'' :=
    tendstoInDistribution_div_gaussianReal_std hc hCLT hWc hWstd hs_aem hs_prob
  refine ⟨hStud, ?_⟩
  let T : ℕ → Ω → ℝ := fun n ω ↦ √(n : ℝ) * (gHat n ω - gTrue) / √(vHat n ω)
  have hStud1 : TendstoInDistribution T atTop (id : ℝ → ℝ) (fun _ ↦ P) (gaussianReal 0 1) :=
    tendstoInDistribution_div_gaussianReal_std hc hCLT hWc HasLaw.id hs_aem hs_prob
  have hsup := (ProbabilityTheory.tendstoInDistribution_iff_tendsto_sSup_abs_cdf_gaussianReal_sub
    one_ne_zero hStud1.forall_aemeasurable HasLaw.id).mp hStud1
  have h_le (x : ℝ) :
      Tendsto (fun n ↦ P.real {ω | T n ω ≤ x}) atTop (𝓝 (cdf (gaussianReal 0 1) x)) := by
    refine tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
      hsup)
    rw [Real.norm_eq_abs]
    refine le_csSup ⟨P.real Set.univ + 1, by
      rintro _ ⟨y, rfl⟩
      exact (abs_sub _ _).trans (add_le_add
        ((abs_of_nonneg measureReal_nonneg).trans_le (measureReal_mono (Set.subset_univ _)))
        ((abs_of_nonneg (cdf_nonneg _ y)).trans_le (cdf_le_one _ y)))⟩ ⟨x, rfl⟩
  have h_Ioc {a b : ℝ} (hab : a ≤ b) :
      Tendsto (fun n ↦ P.real {ω | T n ω ∈ Set.Ioc a b}) atTop
        (𝓝 (cdf (gaussianReal 0 1) b - cdf (gaussianReal 0 1) a)) := by
    have heq (n : ℕ) : P.real {ω | T n ω ∈ Set.Ioc a b} =
        P.real {ω | T n ω ≤ b} - P.real {ω | T n ω ≤ a} := by
      have hm : P.real {ω | T n ω ∈ Set.Ioc a b} = (P.map (T n)).real (Set.Ioc a b) := by
        rw [Measure.real_def, Measure.real_def,
          Measure.map_apply_of_aemeasurable (hStud1.forall_aemeasurable n) measurableSet_Ioc]; rfl
      rw [hm, (P.map (T n)).measureReal_Ioc_eq_cdf_sub hab,
        Measure.cdf_map P (T n) (hStud1.forall_aemeasurable n),
        Measure.cdf_map P (T n) (hStud1.forall_aemeasurable n)]
      rfl
    simp_rw [heq]
    exact (h_le b).sub (h_le a)
  have h_Icc : Tendsto (fun n ↦ P.real {ω | T n ω ∈ Set.Icc (-z) z}) atTop
      (𝓝 (cdf (gaussianReal 0 1) z - cdf (gaussianReal 0 1) (-z))) := by
    have : NullSingletonClass (gaussianReal 0 1) := nullSingletonClass_gaussianReal one_ne_zero
    have hcdf_cont : Continuous (cdf (gaussianReal 0 1)) :=
      Measure.continuous_cdf_of_noAtoms (gaussianReal 0 1)
    let pLim : ℝ := cdf (gaussianReal 0 1) z - cdf (gaussianReal 0 1) (-z)
    rw [Metric.tendsto_nhds]; intro ε hε
    obtain ⟨η, hη_pos, hη⟩ := Metric.continuousAt_iff.mp (hcdf_cont.continuousAt (x := -z))
      (ε / 2) (half_pos hε)
    let a : ℝ := -z - η / 2
    have hcdf_diff : cdf (gaussianReal 0 1) (-z) - cdf (gaussianReal 0 1) a < ε / 2 := by
      have hd : dist a (-z) < η := by
        dsimp [a]; rw [Real.dist_eq, show -z - η / 2 - -z = -(η / 2) by ring, abs_neg,
          abs_of_pos (half_pos hη_pos)]
        linarith
      have hdist := hη hd
      rw [Real.dist_eq] at hdist
      linarith [(abs_lt.mp hdist).1]
    have hlo := (h_Ioc (by linarith : -z ≤ z)).eventually
      (Ioi_mem_nhds (by dsimp [pLim]; linarith :
        pLim - ε / 2 < cdf (gaussianReal 0 1) z - cdf (gaussianReal 0 1) (-z)))
    have hhi := (h_Ioc (by dsimp [a]; linarith : a ≤ z)).eventually
      (Iio_mem_nhds (by dsimp [pLim]; linarith :
        cdf (gaussianReal 0 1) z - cdf (gaussianReal 0 1) a < pLim + ε / 2))
    filter_upwards [hlo, hhi] with n hn_lo hn_hi
    have hle1 : P.real {ω | T n ω ∈ Set.Ioc (-z) z} ≤ P.real {ω | T n ω ∈ Set.Icc (-z) z} :=
      measureReal_mono (s₂ := {ω | T n ω ∈ Set.Icc (-z) z}) fun ω hω ↦ ⟨hω.1.le, hω.2⟩
    have hle2 : P.real {ω | T n ω ∈ Set.Icc (-z) z} ≤ P.real {ω | T n ω ∈ Set.Ioc a z} :=
      measureReal_mono (s₂ := {ω | T n ω ∈ Set.Ioc a z}) fun ω hω ↦
        ⟨by dsimp [a]; linarith [hω.1], hω.2⟩
    rw [Real.dist_eq, abs_sub_lt_iff]
    exact ⟨by linarith, by linarith⟩
  have hB : Tendsto (fun n ↦ P.real {ω | vHat n ω ≤ 0}) atTop (𝓝 0) :=
    squeeze_zero (fun _ ↦ measureReal_nonneg)
      (fun n ↦ measureReal_mono (s₂ := {ω | v ≤ |vHat n ω - v|}) fun ω (hω : vHat n ω ≤ 0) ↦ by
        change v ≤ |vHat n ω - v|
        rw [abs_sub_comm, abs_of_pos (by linarith)]
        linarith)
      (hvHat_prob v hv)
  have hCA : Tendsto (fun n ↦
      P.real {ω | gTrue ∈ Set.Icc (gHat n ω - z * √(vHat n ω) / √(n : ℝ))
          (gHat n ω + z * √(vHat n ω) / √(n : ℝ))} -
        P.real {ω | T n ω ∈ Set.Icc (-z) z}) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ hB
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hsn_pos : 0 < √(n : ℝ) := Real.sqrt_pos.mpr hn_pos
    let A := {ω | T n ω ∈ Set.Icc (-z) z}
    let C := {ω | gTrue ∈ Set.Icc (gHat n ω - z * √(vHat n ω) / √(n : ℝ))
      (gHat n ω + z * √(vHat n ω) / √(n : ℝ))}
    let B := {ω | vHat n ω ≤ 0}
    have hsub1 : A ⊆ C ∪ B := by
      intro ω hω
      by_cases hv0 : vHat n ω ≤ 0
      · exact Or.inr hv0
      · left
        have hsv_pos : 0 < √(vHat n ω) := Real.sqrt_pos.mpr (not_le.mp hv0)
        obtain ⟨hlo, hhi⟩ := hω
        have h1 : -z * √(vHat n ω) ≤ √(n : ℝ) * (gHat n ω - gTrue) :=
          (le_div_iff₀ hsv_pos).mp hlo
        have h2 : √(n : ℝ) * (gHat n ω - gTrue) ≤ z * √(vHat n ω) :=
          (div_le_iff₀ hsv_pos).mp hhi
        have h1' : -(z * √(vHat n ω) / √(n : ℝ)) ≤ gHat n ω - gTrue := by
          rw [← neg_div, div_le_iff₀ hsn_pos]; linarith
        have h2' : gHat n ω - gTrue ≤ z * √(vHat n ω) / √(n : ℝ) := by
          rw [le_div_iff₀ hsn_pos]; linarith
        exact ⟨by linarith, by linarith⟩
    have hsub2 : C ⊆ A ∪ B := by
      intro ω hω
      by_cases hv0 : vHat n ω ≤ 0
      · exact Or.inr hv0
      · left
        have hsv_pos : 0 < √(vHat n ω) := Real.sqrt_pos.mpr (not_le.mp hv0)
        obtain ⟨hlo, hhi⟩ := hω
        have h1 : -(z * √(vHat n ω)) ≤ √(n : ℝ) * (gHat n ω - gTrue) := by
          have : -(z * √(vHat n ω) / √(n : ℝ)) ≤ gHat n ω - gTrue := by linarith
          rw [← neg_div, div_le_iff₀ hsn_pos] at this; linarith
        have h2 : √(n : ℝ) * (gHat n ω - gTrue) ≤ z * √(vHat n ω) := by
          have : gHat n ω - gTrue ≤ z * √(vHat n ω) / √(n : ℝ) := by linarith
          rw [le_div_iff₀ hsn_pos] at this; linarith
        exact ⟨(le_div_iff₀ hsv_pos).mpr (by linarith), (div_le_iff₀ hsv_pos).mpr h2⟩
    have hleA : P.real A ≤ P.real C + P.real B :=
      (measureReal_mono hsub1).trans (measureReal_union_le C B)
    have hleC : P.real C ≤ P.real A + P.real B :=
      (measureReal_mono hsub2).trans (measureReal_union_le A B)
    rw [Real.norm_eq_abs, abs_sub_le_iff]
    exact ⟨by linarith, by linarith⟩
  simpa only [sub_add_cancel, zero_add] using hCA.add h_Icc

/-! ### 4. Exact Jacobians and Fréchet Derivatives (`\eqref{eq:J-A}`, `\eqref{eq:JA-A}`) -/

/-- Gradient Jacobian $J(\lambda; \theta) = \nabla_\theta g(\lambda; \theta)$ of `fcfsGrad lam`
from `\eqref{eq:J-A}`. -/
noncomputable def fcfsGradJacobian (lam : ℝ) (θ : EuclideanSpace ℝ (Fin 4)) :
    EuclideanSpace ℝ (Fin 4) :=
  WithLp.toLp 2 ![
    lam * θ 1 / (1 - lam * θ 0) ^ 3 + θ 3 / (θ 2) ^ 2,
    1 / (2 * (1 - lam * θ 0) ^ 2),
    2 * θ 3 / (lam * (θ 2) ^ 3) + 1 / (lam ^ 2 * (θ 2) ^ 2) - 2 * θ 0 * θ 3 / (θ 2) ^ 3,
    (lam * θ 0 - 1) / (lam * (θ 2) ^ 2)]

/-- Unapplied characterization of `fcfsGradJacobian`. -/
theorem fcfsGradJacobian_def (lam : ℝ) :
    fcfsGradJacobian lam = fun θ ↦ WithLp.toLp 2 ![
      lam * θ 1 / (1 - lam * θ 0) ^ 3 + θ 3 / (θ 2) ^ 2,
      1 / (2 * (1 - lam * θ 0) ^ 2),
      2 * θ 3 / (lam * (θ 2) ^ 3) + 1 / (lam ^ 2 * (θ 2) ^ 2) - 2 * θ 0 * θ 3 / (θ 2) ^ 3,
      (lam * θ 0 - 1) / (lam * (θ 2) ^ 2)] := by rfl

@[simp] theorem fcfsGradJacobian_zero (lam : ℝ) (θ : EuclideanSpace ℝ (Fin 4)) :
    fcfsGradJacobian lam θ 0 = lam * θ 1 / (1 - lam * θ 0) ^ 3 + θ 3 / (θ 2) ^ 2 := by rfl

@[simp] theorem fcfsGradJacobian_one (lam : ℝ) (θ : EuclideanSpace ℝ (Fin 4)) :
    fcfsGradJacobian lam θ 1 = 1 / (2 * (1 - lam * θ 0) ^ 2) := by rfl

@[simp] theorem fcfsGradJacobian_two (lam : ℝ) (θ : EuclideanSpace ℝ (Fin 4)) :
    fcfsGradJacobian lam θ 2 =
      2 * θ 3 / (lam * (θ 2) ^ 3) + 1 / (lam ^ 2 * (θ 2) ^ 2) - 2 * θ 0 * θ 3 / (θ 2) ^ 3 := by
  rfl

@[simp] theorem fcfsGradJacobian_three (lam : ℝ) (θ : EuclideanSpace ℝ (Fin 4)) :
    fcfsGradJacobian lam θ 3 = (lam * θ 0 - 1) / (lam * (θ 2) ^ 2) := by rfl

/-- Exact Fréchet derivative of `fcfsGrad lam` on the open regular locus
`{θ | 1 - lam * θ 0 ≠ 0 ∧ θ 2 ≠ 0}` for `lam ≠ 0`. -/
theorem hasFDerivAt_fcfsGrad {lam : ℝ} {θ : EuclideanSpace ℝ (Fin 4)} (hlam : lam ≠ 0)
    (h1 : 1 - lam * θ 0 ≠ 0) (h2 : θ 2 ≠ 0) :
    HasFDerivAt (fcfsGrad lam) (innerSL ℝ (fcfsGradJacobian lam θ)) θ := by
  let p0 : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ := EuclideanSpace.proj 0
  let p1 : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ := EuclideanSpace.proj 1
  let p2 : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ := EuclideanSpace.proj 2
  let p3 : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ := EuclideanSpace.proj 3
  have hp0 (x : EuclideanSpace ℝ (Fin 4)) : p0 x = x 0 := rfl
  have hp1 (x : EuclideanSpace ℝ (Fin 4)) : p1 x = x 1 := rfl
  have hp2 (x : EuclideanSpace ℝ (Fin 4)) : p2 x = x 2 := rfl
  have hp3 (x : EuclideanSpace ℝ (Fin 4)) : p3 x = x 3 := rfl
  have hconst1 : HasFDerivAt (fun _ : EuclideanSpace ℝ (Fin 4) ↦ (1 : ℝ)) 0 θ :=
    hasFDerivAt_const (𝕜 := ℝ) (1 : ℝ) θ
  have hd_sub : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 4) ↦ 1 - lam * x 0)
      ((-lam) • p0) θ :=
    (hconst1.sub (p0.hasFDerivAt.const_mul lam)).congr_fderiv (by ext v; simp)
  have hd_sub_sq : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 4) ↦ 2 * (1 - lam * x 0) ^ 2)
      ((2 : ℝ) • ((2 • (1 - lam * θ 0) ^ (2 - 1)) • ((-lam) • p0))) θ :=
    (hd_sub.pow 2).const_mul 2
  have hd_p2_sq : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 4) ↦ lam * (x 2) ^ 2)
      (lam • ((2 • (θ 2) ^ (2 - 1)) • p2)) θ :=
    (p2.hasFDerivAt.pow 2).const_mul lam
  have hd_p2_sq1 : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 4) ↦ (x 2) ^ 2)
      ((2 • (θ 2) ^ (2 - 1)) • p2) θ := p2.hasFDerivAt.pow 2
  have ht1 := hasFDerivAt_div_euclidean p1.hasFDerivAt hd_sub_sq
    (mul_ne_zero two_ne_zero (pow_ne_zero 2 h1))
  have ht2 := hasFDerivAt_div_euclidean p3.hasFDerivAt hd_p2_sq
    (mul_ne_zero hlam (pow_ne_zero 2 h2))
  have ht3 := hasFDerivAt_div_euclidean hconst1 (p2.hasFDerivAt.const_mul (lam ^ 2))
    (mul_ne_zero (pow_ne_zero 2 hlam) h2)
  have ht4 := hasFDerivAt_div_euclidean (p0.hasFDerivAt.mul p3.hasFDerivAt) hd_p2_sq1
    (pow_ne_zero 2 h2)
  rw [fcfsGrad_def]
  refine (((ht1.sub ht2).sub ht3).add ht4).congr_fderiv ?_
  ext v
  simp only [add_apply, sub_apply, smul_apply, zero_apply, Pi.mul_apply, smul_eq_mul,
    nsmul_eq_mul, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, hp0, hp1, hp2, hp3,
    innerSL_apply_apply, PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_four,
    fcfsGradJacobian_zero, fcfsGradJacobian_one, fcfsGradJacobian_two, fcfsGradJacobian_three]
  field_simp [hlam, h1, h2]
  ring

/-- Continuity of `fcfsGradJacobian lam` on `{θ | 1 - lam * θ 0 ≠ 0 ∧ θ 2 ≠ 0}` for `lam ≠ 0`. -/
theorem continuousOn_fcfsGradJacobian {lam : ℝ} (hlam : lam ≠ 0) :
    ContinuousOn (fcfsGradJacobian lam)
      {θ : EuclideanSpace ℝ (Fin 4) | 1 - lam * θ 0 ≠ 0 ∧ θ 2 ≠ 0} := by
  let S : Set (EuclideanSpace ℝ (Fin 4)) := {θ | 1 - lam * θ 0 ≠ 0 ∧ θ 2 ≠ 0}
  have h0 : ContinuousOn (fun θ : EuclideanSpace ℝ (Fin 4) ↦ θ 0) S :=
    (PiLp.continuous_apply 2 (fun _ ↦ ℝ) 0).continuousOn
  have h1 : ContinuousOn (fun θ : EuclideanSpace ℝ (Fin 4) ↦ θ 1) S :=
    (PiLp.continuous_apply 2 (fun _ ↦ ℝ) 1).continuousOn
  have h2 : ContinuousOn (fun θ : EuclideanSpace ℝ (Fin 4) ↦ θ 2) S :=
    (PiLp.continuous_apply 2 (fun _ ↦ ℝ) 2).continuousOn
  have h3 : ContinuousOn (fun θ : EuclideanSpace ℝ (Fin 4) ↦ θ 3) S :=
    (PiLp.continuous_apply 2 (fun _ ↦ ℝ) 3).continuousOn
  change ContinuousOn (fcfsGradJacobian lam) S
  refine (PiLp.continuous_toLp 2 (fun _ : Fin 4 ↦ ℝ)).comp_continuousOn ?_
  rw [continuousOn_pi]
  intro j
  fin_cases j
  · refine (((h1.const_mul lam).div
        (((continuousOn_const (s := S)).sub (h0.const_mul lam)).pow 3)
        fun θ hθ ↦ pow_ne_zero 3 hθ.1).add
      (h3.div (h2.pow 2) fun θ hθ ↦ pow_ne_zero 2 hθ.2)).congr fun _ _ ↦ rfl
  · exact ((continuousOn_const (s := S)).div
      ((((continuousOn_const (s := S)).sub (h0.const_mul lam)).pow 2).const_mul 2)
      fun θ hθ ↦ mul_ne_zero two_ne_zero (pow_ne_zero 2 hθ.1)).congr fun _ _ ↦ rfl
  · refine (((((h3.const_mul 2).div ((h2.pow 3).const_mul lam)
          fun θ hθ ↦ mul_ne_zero hlam (pow_ne_zero 3 hθ.2)).add
        ((continuousOn_const (s := S)).div ((h2.pow 2).const_mul (lam ^ 2))
          fun θ hθ ↦ mul_ne_zero (pow_ne_zero 2 hlam) (pow_ne_zero 2 hθ.2))).sub
      (((h0.const_mul 2).mul h3).div (h2.pow 3)
        fun θ hθ ↦ pow_ne_zero 3 hθ.2))).congr fun _ _ ↦ rfl
  · exact (((h0.const_mul lam).sub (continuousOn_const (s := S))).div
      ((h2.pow 2).const_mul lam)
      fun θ hθ ↦ mul_ne_zero hlam (pow_ne_zero 2 hθ.2)).congr fun _ _ ↦ rfl

/-- Parametric mean AoI functional $\mathbb{E}_\lambda[A]$ in `\eqref{eq:EA}` expressed as a
function of $\boldsymbol{\theta} = (h_1, h_2, h_3, h_4) \in \mathbb{R}^4$. -/
noncomputable def fcfsMeanAoIParam (lam : ℝ) (θ : EuclideanSpace ℝ (Fin 4)) : ℝ :=
  lam * θ 1 / (2 * (1 - lam * θ 0)) + θ 0 + (1 - lam * θ 0) / (lam * θ 2)

/-- Unapplied characterization of `fcfsMeanAoIParam`. -/
theorem fcfsMeanAoIParam_def (lam : ℝ) :
    fcfsMeanAoIParam lam = fun θ ↦
      lam * θ 1 / (2 * (1 - lam * θ 0)) + θ 0 + (1 - lam * θ 0) / (lam * θ 2) := by rfl

@[simp] theorem fcfsMeanAoIParam_apply (lam : ℝ) (θ : EuclideanSpace ℝ (Fin 4)) :
    fcfsMeanAoIParam lam θ =
      lam * θ 1 / (2 * (1 - lam * θ 0)) + θ 0 + (1 - lam * θ 0) / (lam * θ 2) := by rfl

/-- Evaluating `fcfsMeanAoIParam lam` at `fcfsTrueParam μH lam` recovers `fcfsMeanAoI μH lam`. -/
theorem fcfsMeanAoIParam_trueParam (μH : Measure ℝ) (lam : ℝ) :
    fcfsMeanAoIParam lam (fcfsTrueParam μH lam) = fcfsMeanAoI μH lam := by
  rw [fcfsMeanAoIParam_apply, fcfsMeanAoI_apply, fcfsTrueParam_zero, fcfsTrueParam_one,
    fcfsTrueParam_two]

/-- Objective Jacobian $J^A(\lambda; \theta) = \nabla_\theta \mathbb{E}_\lambda[A]$ from
`\eqref{eq:JA-A}` (fourth coordinate vanishes). -/
noncomputable def fcfsMeanAoIJacobian (lam : ℝ) (θ : EuclideanSpace ℝ (Fin 4)) :
    EuclideanSpace ℝ (Fin 4) :=
  WithLp.toLp 2 ![
    lam ^ 2 * θ 1 / (2 * (1 - lam * θ 0) ^ 2) + 1 - 1 / θ 2,
    lam / (2 * (1 - lam * θ 0)),
    -(1 - lam * θ 0) / (lam * (θ 2) ^ 2),
    0]

/-- Unapplied characterization of `fcfsMeanAoIJacobian`. -/
theorem fcfsMeanAoIJacobian_def (lam : ℝ) :
    fcfsMeanAoIJacobian lam = fun θ ↦ WithLp.toLp 2 ![
      lam ^ 2 * θ 1 / (2 * (1 - lam * θ 0) ^ 2) + 1 - 1 / θ 2,
      lam / (2 * (1 - lam * θ 0)),
      -(1 - lam * θ 0) / (lam * (θ 2) ^ 2),
      0] := by rfl

@[simp] theorem fcfsMeanAoIJacobian_zero (lam : ℝ) (θ : EuclideanSpace ℝ (Fin 4)) :
    fcfsMeanAoIJacobian lam θ 0 =
      lam ^ 2 * θ 1 / (2 * (1 - lam * θ 0) ^ 2) + 1 - 1 / θ 2 := by rfl

@[simp] theorem fcfsMeanAoIJacobian_one (lam : ℝ) (θ : EuclideanSpace ℝ (Fin 4)) :
    fcfsMeanAoIJacobian lam θ 1 = lam / (2 * (1 - lam * θ 0)) := by rfl

@[simp] theorem fcfsMeanAoIJacobian_two (lam : ℝ) (θ : EuclideanSpace ℝ (Fin 4)) :
    fcfsMeanAoIJacobian lam θ 2 = -(1 - lam * θ 0) / (lam * (θ 2) ^ 2) := by rfl

@[simp] theorem fcfsMeanAoIJacobian_three (lam : ℝ) (θ : EuclideanSpace ℝ (Fin 4)) :
    fcfsMeanAoIJacobian lam θ 3 = 0 := by rfl

/-- Exact Fréchet derivative of `fcfsMeanAoIParam lam` on `{θ | 1 - lam * θ 0 ≠ 0 ∧ θ 2 ≠ 0}`
for `lam ≠ 0`. -/
theorem hasFDerivAt_fcfsMeanAoIParam {lam : ℝ} {θ : EuclideanSpace ℝ (Fin 4)} (hlam : lam ≠ 0)
    (h1 : 1 - lam * θ 0 ≠ 0) (h2 : θ 2 ≠ 0) :
    HasFDerivAt (fcfsMeanAoIParam lam) (innerSL ℝ (fcfsMeanAoIJacobian lam θ)) θ := by
  let p0 : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ := EuclideanSpace.proj 0
  let p1 : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ := EuclideanSpace.proj 1
  let p2 : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ := EuclideanSpace.proj 2
  have hp0 (x : EuclideanSpace ℝ (Fin 4)) : p0 x = x 0 := rfl
  have hp1 (x : EuclideanSpace ℝ (Fin 4)) : p1 x = x 1 := rfl
  have hp2 (x : EuclideanSpace ℝ (Fin 4)) : p2 x = x 2 := rfl
  have hconst1 : HasFDerivAt (fun _ : EuclideanSpace ℝ (Fin 4) ↦ (1 : ℝ)) 0 θ :=
    hasFDerivAt_const (𝕜 := ℝ) (1 : ℝ) θ
  have hd_sub : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 4) ↦ 1 - lam * x 0)
      ((-lam) • p0) θ :=
    (hconst1.sub (p0.hasFDerivAt.const_mul lam)).congr_fderiv (by ext v; simp)
  have ht1 := hasFDerivAt_div_euclidean (p1.hasFDerivAt.const_mul lam) (hd_sub.const_mul 2)
    (mul_ne_zero two_ne_zero h1)
  have ht3 := hasFDerivAt_div_euclidean hd_sub (p2.hasFDerivAt.const_mul lam)
    (mul_ne_zero hlam h2)
  rw [fcfsMeanAoIParam_def]
  refine ((ht1.add p0.hasFDerivAt).add ht3).congr_fderiv ?_
  ext v
  simp only [add_apply, sub_apply, smul_apply, smul_eq_mul, hp0, hp1, hp2,
    innerSL_apply_apply, PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_four,
    fcfsMeanAoIJacobian_zero, fcfsMeanAoIJacobian_one, fcfsMeanAoIJacobian_two,
    fcfsMeanAoIJacobian_three]
  field_simp [hlam, h1, h2]
  ring

/-- Continuity of `fcfsMeanAoIJacobian lam` on `{θ | 1 - lam * θ 0 ≠ 0 ∧ θ 2 ≠ 0}` for
`lam ≠ 0`. -/
theorem continuousOn_fcfsMeanAoIJacobian {lam : ℝ} (hlam : lam ≠ 0) :
    ContinuousOn (fcfsMeanAoIJacobian lam)
      {θ : EuclideanSpace ℝ (Fin 4) | 1 - lam * θ 0 ≠ 0 ∧ θ 2 ≠ 0} := by
  let S : Set (EuclideanSpace ℝ (Fin 4)) := {θ | 1 - lam * θ 0 ≠ 0 ∧ θ 2 ≠ 0}
  have h0 : ContinuousOn (fun θ : EuclideanSpace ℝ (Fin 4) ↦ θ 0) S :=
    (PiLp.continuous_apply 2 (fun _ ↦ ℝ) 0).continuousOn
  have h1 : ContinuousOn (fun θ : EuclideanSpace ℝ (Fin 4) ↦ θ 1) S :=
    (PiLp.continuous_apply 2 (fun _ ↦ ℝ) 1).continuousOn
  have h2 : ContinuousOn (fun θ : EuclideanSpace ℝ (Fin 4) ↦ θ 2) S :=
    (PiLp.continuous_apply 2 (fun _ ↦ ℝ) 2).continuousOn
  change ContinuousOn (fcfsMeanAoIJacobian lam) S
  refine (PiLp.continuous_toLp 2 (fun _ : Fin 4 ↦ ℝ)).comp_continuousOn ?_
  rw [continuousOn_pi]
  intro j
  fin_cases j
  · refine ((((h1.const_mul (lam ^ 2)).div
          ((((continuousOn_const (s := S)).sub (h0.const_mul lam)).pow 2).const_mul 2)
          fun θ hθ ↦ mul_ne_zero two_ne_zero (pow_ne_zero 2 hθ.1)).add
        (continuousOn_const (s := S))).sub
      ((continuousOn_const (s := S)).div h2 fun θ hθ ↦ hθ.2)).congr fun _ _ ↦ rfl
  · exact ((continuousOn_const (s := S)).div
      (((continuousOn_const (s := S)).sub (h0.const_mul lam)).const_mul 2)
      fun θ hθ ↦ mul_ne_zero two_ne_zero hθ.1).congr fun _ _ ↦ rfl
  · exact ((((continuousOn_const (s := S)).sub (h0.const_mul lam)).neg).div
      ((h2.pow 2).const_mul lam)
      fun θ hθ ↦ mul_ne_zero hlam (pow_ne_zero 2 hθ.2)).congr fun _ _ ↦ rfl
  · exact continuousOn_const

/-! ### 5. Delta-Method Central Limit Theorems (`\eqref{eq:CLT-g-A}` and Objective CLT) -/

/-- Asymptotic delta-method variance $\sigma_g^2(\lambda) = J(\lambda)^\top \Sigma(\lambda)
J(\lambda)$ for the gradient estimator (`\eqref{eq:CLT-g-A}`). -/
noncomputable def fcfsGradVar (μH : Measure ℝ) (lam : ℝ) : ℝ :=
  let J := fcfsGradJacobian lam (fcfsTrueParam μH lam)
  J.ofLp ⬝ᵥ (fcfsCovMatrix μH lam).mulVec J.ofLp

/-- Unapplied characterization of `fcfsGradVar`. -/
theorem fcfsGradVar_def (μH : Measure ℝ) :
    fcfsGradVar μH = fun lam ↦
      let J := fcfsGradJacobian lam (fcfsTrueParam μH lam)
      J.ofLp ⬝ᵥ (fcfsCovMatrix μH lam).mulVec J.ofLp := by rfl

/-- Pointwise evaluation of `fcfsGradVar`. -/
@[simp] theorem fcfsGradVar_apply (μH : Measure ℝ) (lam : ℝ) :
    fcfsGradVar μH lam =
      (fcfsGradJacobian lam (fcfsTrueParam μH lam)).ofLp ⬝ᵥ
        (fcfsCovMatrix μH lam).mulVec (fcfsGradJacobian lam (fcfsTrueParam μH lam)).ofLp := by
  rfl

/-- Nonnegativity of `fcfsGradVar μH lam`. -/
theorem fcfsGradVar_nonneg {μH : Measure ℝ} [IsProbabilityMeasure μH]
    (hsupp : μH (Set.Iio 0) = 0) (hH4 : MemLp id 4 μH) {lam : ℝ} (hlam : 0 ≤ lam) :
    0 ≤ fcfsGradVar μH lam :=
  (posSemidef_fcfsCovMatrix hsupp hH4 hlam).dotProduct_mulVec_nonneg _

/-- Asymptotic delta-method variance $\sigma_A^2(\lambda) = J^A(\lambda)^\top \Sigma(\lambda)
J^A(\lambda)$ for the objective estimator. -/
noncomputable def fcfsMeanAoIVar (μH : Measure ℝ) (lam : ℝ) : ℝ :=
  let J := fcfsMeanAoIJacobian lam (fcfsTrueParam μH lam)
  J.ofLp ⬝ᵥ (fcfsCovMatrix μH lam).mulVec J.ofLp

/-- Unapplied characterization of `fcfsMeanAoIVar`. -/
theorem fcfsMeanAoIVar_def (μH : Measure ℝ) :
    fcfsMeanAoIVar μH = fun lam ↦
      let J := fcfsMeanAoIJacobian lam (fcfsTrueParam μH lam)
      J.ofLp ⬝ᵥ (fcfsCovMatrix μH lam).mulVec J.ofLp := by rfl

/-- Pointwise evaluation of `fcfsMeanAoIVar`. -/
@[simp] theorem fcfsMeanAoIVar_apply (μH : Measure ℝ) (lam : ℝ) :
    fcfsMeanAoIVar μH lam =
      (fcfsMeanAoIJacobian lam (fcfsTrueParam μH lam)).ofLp ⬝ᵥ
        (fcfsCovMatrix μH lam).mulVec (fcfsMeanAoIJacobian lam (fcfsTrueParam μH lam)).ofLp := by
  rfl

/-- Nonnegativity of `fcfsMeanAoIVar μH lam`. -/
theorem fcfsMeanAoIVar_nonneg {μH : Measure ℝ} [IsProbabilityMeasure μH]
    (hsupp : μH (Set.Iio 0) = 0) (hH4 : MemLp id 4 μH) {lam : ℝ} (hlam : 0 ≤ lam) :
    0 ≤ fcfsMeanAoIVar μH lam :=
  (posSemidef_fcfsCovMatrix hsupp hH4 hlam).dotProduct_mulVec_nonneg _

/-- **Delta-method CLT for the raw gradient estimator (`\eqref{eq:CLT-g-A}`)**:
$\sqrt{n}\bigl(g(\lambda; \hat{\boldsymbol{\theta}}_{\mathrm{raw}, n}) -
g(\lambda; \boldsymbol{\theta}_\lambda)\bigr) \xrightarrow{d}
\mathrm{N}(0, \sigma_g^2(\lambda))$. -/
theorem fcfs_grad_clt_raw {Ω Ω' : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {μH : Measure ℝ} [IsProbabilityMeasure μH] (hsupp : μH (Set.Iio 0) = 0)
    (hH4 : MemLp id 4 μH) {lam : ℝ} (hlam : 0 < lam) (hrho : lam * ∫ h, h ∂μH < 1)
    {H : ℕ → Ω → ℝ} (hH_law : ∀ k, HasLaw (H k) μH P) (hH_indep : iIndepFun H P) {W : Ω' → ℝ}
    (hW : HasLaw W (gaussianReal 0 ⟨fcfsGradVar μH lam, fcfsGradVar_nonneg hsupp hH4 hlam.le⟩)
      P') :
    TendstoInDistribution
      (fun (n : ℕ) ω ↦ √(n : ℝ) * (fcfsGrad lam (fcfsRawEstimator lam (fun i : Fin n ↦ H i.1 ω)) -
        fcfsGrad lam (fcfsTrueParam μH lam)))
      atTop W (fun _ ↦ P) P' := by
  have hS := posSemidef_fcfsCovMatrix hsupp hH4 hlam.le
  have hXZ := fcfs_rawEstimator_clt hsupp hH4 hlam.le hH_law hH_indep
    (HasLaw.id (μ := multivariateGaussian 0 (fcfsCovMatrix μH lam)))
  have hgY : ∀ n, AEMeasurable (fun ω ↦
      fcfsGrad lam (fcfsRawEstimator lam (fun i : Fin n ↦ H i.1 ω))) P := fun n ↦
    (measurable_fcfsGrad lam).comp_aemeasurable
      (aemeasurable_fcfsRawEstimator (fun k ↦ (hH_law k).aemeasurable) n)
  have hfderiv : HasFDerivAt (fcfsGrad lam)
      (innerSL ℝ (fcfsGradJacobian lam (fcfsTrueParam μH lam))) (fcfsTrueParam μH lam) :=
    hasFDerivAt_fcfsGrad hlam.ne' (by rw [fcfsTrueParam_zero]; linarith)
      (by rw [fcfsTrueParam_two]; exact (ProbabilityTheory.serviceLaplace_pos hsupp hlam.le).ne')
  exact ProbabilityTheory.tendstoInDistribution_smul_sub_gaussianReal_of_hasFDerivAt hS
    (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop) hXZ HasLaw.id hgY hfderiv hW

/-- **Delta-method CLT for the truncated gradient estimator (`\eqref{eq:CLT-g-A}`)**:
$\sqrt{n}\bigl(g(\lambda; \hat{\boldsymbol{\theta}}_n) -
g(\lambda; \boldsymbol{\theta}_\lambda)\bigr) \xrightarrow{d}
\mathrm{N}(0, \sigma_g^2(\lambda))$. -/
theorem fcfs_grad_clt_trunc {Ω Ω' : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {μH : Measure ℝ} [IsProbabilityMeasure μH] (hsupp : μH (Set.Iio 0) = 0)
    (hH4 : MemLp id 4 μH) {lamMin lamMax K ε lam : ℝ} (hlamMin : 0 < lamMin) (hl : lamMin ≤ lam)
    (hu : lam ≤ lamMax) (hrho : lam * ∫ h, h ∂μH < 1)
    (hε_lt : ε < min (lamMax⁻¹ - ∫ h, h ∂μH)
      (min (K - ∫ h, h ^ 2 ∂μH) (ProbabilityTheory.serviceLaplace μH lamMax)))
    {H : ℕ → Ω → ℝ} (hH_law : ∀ k, HasLaw (H k) μH P) (hH_indep : iIndepFun H P) {W : Ω' → ℝ}
    (hW : HasLaw W (gaussianReal 0 ⟨fcfsGradVar μH lam,
      fcfsGradVar_nonneg hsupp hH4 (hlamMin.trans_le hl).le⟩) P') :
    TendstoInDistribution
      (fun (n : ℕ) ω ↦ √(n : ℝ) *
        (fcfsGrad lam (fcfsTruncEstimator lamMin lamMax K ε lam (fun i : Fin n ↦ H i.1 ω)) -
          fcfsGrad lam (fcfsTrueParam μH lam)))
      atTop W (fun _ ↦ P) P' := by
  have hraw := fcfs_grad_clt_raw hsupp hH4 (hlamMin.trans_le hl) hrho hH_law hH_indep hW
  have htrunc_aem : ∀ n : ℕ, AEMeasurable (fun ω ↦ √(n : ℝ) *
      (fcfsGrad lam (fcfsTruncEstimator lamMin lamMax K ε lam (fun i : Fin n ↦ H i.1 ω)) -
        fcfsGrad lam (fcfsTrueParam μH lam))) P := fun n ↦
    aemeasurable_const.mul
      (((measurable_fcfsGrad lam).comp_aemeasurable
        (aemeasurable_fcfsTruncEstimator (fun k ↦ (hH_law k).aemeasurable) n)).sub_const _)
  refine tendstoInDistribution_of_tendsto_measureReal_ne hraw htrunc_aem ?_
  exact squeeze_zero (fun _ ↦ measureReal_nonneg)
    (fun n ↦ measureReal_mono
      (s₂ := {ω | fcfsTruncEstimator lamMin lamMax K ε lam (fun i : Fin n ↦ H i.1 ω) ≠
        fcfsRawEstimator lam (fun i : Fin n ↦ H i.1 ω)})
      fun ω hne heq ↦ hne (by rw [heq]))
    (tendsto_measureReal_fcfsTruncEstimator_ne_raw hsupp hH4 hlamMin hl hu hε_lt
      hH_law hH_indep)

/-- **Delta-method CLT for the raw objective estimator**:
$\sqrt{n}\bigl(\hat{\mathbb{E}}_\lambda[A]_{\mathrm{raw}, n} - \mathbb{E}_\lambda[A]\bigr)
\xrightarrow{d} \mathrm{N}(0, \sigma_A^2(\lambda))$. -/
theorem fcfs_meanAoI_clt_raw {Ω Ω' : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {μH : Measure ℝ} [IsProbabilityMeasure μH] (hsupp : μH (Set.Iio 0) = 0)
    (hH4 : MemLp id 4 μH) {lam : ℝ} (hlam : 0 < lam) (hrho : lam * ∫ h, h ∂μH < 1)
    {H : ℕ → Ω → ℝ} (hH_law : ∀ k, HasLaw (H k) μH P) (hH_indep : iIndepFun H P) {W : Ω' → ℝ}
    (hW : HasLaw W (gaussianReal 0 ⟨fcfsMeanAoIVar μH lam,
      fcfsMeanAoIVar_nonneg hsupp hH4 hlam.le⟩) P') :
    TendstoInDistribution
      (fun (n : ℕ) ω ↦ √(n : ℝ) *
        (fcfsMeanAoIParam lam (fcfsRawEstimator lam (fun i : Fin n ↦ H i.1 ω)) -
          fcfsMeanAoI μH lam))
      atTop W (fun _ ↦ P) P' := by
  have hS := posSemidef_fcfsCovMatrix hsupp hH4 hlam.le
  have hXZ := fcfs_rawEstimator_clt hsupp hH4 hlam.le hH_law hH_indep
    (HasLaw.id (μ := multivariateGaussian 0 (fcfsCovMatrix μH lam)))
  have hgY : ∀ n, AEMeasurable (fun ω ↦
      fcfsMeanAoIParam lam (fcfsRawEstimator lam (fun i : Fin n ↦ H i.1 ω))) P := fun n ↦
    (by rw [fcfsMeanAoIParam_def]; exact measurable_fcfsMeanAoIParam lam :
      Measurable (fcfsMeanAoIParam lam)).comp_aemeasurable
      (aemeasurable_fcfsRawEstimator (fun k ↦ (hH_law k).aemeasurable) n)
  have hfderiv : HasFDerivAt (fcfsMeanAoIParam lam)
      (innerSL ℝ (fcfsMeanAoIJacobian lam (fcfsTrueParam μH lam))) (fcfsTrueParam μH lam) :=
    hasFDerivAt_fcfsMeanAoIParam hlam.ne' (by rw [fcfsTrueParam_zero]; linarith)
      (by rw [fcfsTrueParam_two]; exact (ProbabilityTheory.serviceLaplace_pos hsupp hlam.le).ne')
  have hr : Tendsto (fun (n : ℕ) ↦ √(n : ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  simpa only [fcfsMeanAoIParam_trueParam] using
    ProbabilityTheory.tendstoInDistribution_smul_sub_gaussianReal_of_hasFDerivAt hS
      hr hXZ HasLaw.id hgY hfderiv hW

/-- **Delta-method CLT for the truncated objective estimator**:
$\sqrt{n}\bigl(\hat{\mathbb{E}}_\lambda[A]_n - \mathbb{E}_\lambda[A]\bigr) \xrightarrow{d}
\mathrm{N}(0, \sigma_A^2(\lambda))$. -/
theorem fcfs_meanAoI_clt_trunc {Ω Ω' : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {μH : Measure ℝ} [IsProbabilityMeasure μH] (hsupp : μH (Set.Iio 0) = 0)
    (hH4 : MemLp id 4 μH) {lamMin lamMax K ε lam : ℝ} (hlamMin : 0 < lamMin) (hl : lamMin ≤ lam)
    (hu : lam ≤ lamMax) (hrho : lam * ∫ h, h ∂μH < 1)
    (hε_lt : ε < min (lamMax⁻¹ - ∫ h, h ∂μH)
      (min (K - ∫ h, h ^ 2 ∂μH) (ProbabilityTheory.serviceLaplace μH lamMax)))
    {H : ℕ → Ω → ℝ} (hH_law : ∀ k, HasLaw (H k) μH P) (hH_indep : iIndepFun H P) {W : Ω' → ℝ}
    (hW : HasLaw W (gaussianReal 0 ⟨fcfsMeanAoIVar μH lam,
      fcfsMeanAoIVar_nonneg hsupp hH4 (hlamMin.trans_le hl).le⟩) P') :
    TendstoInDistribution
      (fun (n : ℕ) ω ↦ √(n : ℝ) *
        (fcfsMeanAoIParam lam
          (fcfsTruncEstimator lamMin lamMax K ε lam (fun i : Fin n ↦ H i.1 ω)) -
          fcfsMeanAoI μH lam))
      atTop W (fun _ ↦ P) P' := by
  have hraw := fcfs_meanAoI_clt_raw hsupp hH4 (hlamMin.trans_le hl) hrho hH_law hH_indep hW
  have htrunc_aem : ∀ n : ℕ, AEMeasurable (fun ω ↦ √(n : ℝ) *
      (fcfsMeanAoIParam lam
        (fcfsTruncEstimator lamMin lamMax K ε lam (fun i : Fin n ↦ H i.1 ω)) -
        fcfsMeanAoI μH lam)) P := fun n ↦
    aemeasurable_const.mul
      (((by rw [fcfsMeanAoIParam_def]; exact measurable_fcfsMeanAoIParam lam :
          Measurable (fcfsMeanAoIParam lam)).comp_aemeasurable
        (aemeasurable_fcfsTruncEstimator (fun k ↦ (hH_law k).aemeasurable) n)).sub_const _)
  refine tendstoInDistribution_of_tendsto_measureReal_ne hraw htrunc_aem ?_
  exact squeeze_zero (fun _ ↦ measureReal_nonneg)
    (fun n ↦ measureReal_mono
      (s₂ := {ω | fcfsTruncEstimator lamMin lamMax K ε lam (fun i : Fin n ↦ H i.1 ω) ≠
        fcfsRawEstimator lam (fun i : Fin n ↦ H i.1 ω)})
      fun ω hne heq ↦ hne (by rw [heq]))
    (tendsto_measureReal_fcfsTruncEstimator_ne_raw hsupp hH4 hlamMin hl hu hε_lt
      hH_law hH_indep)

/-! ### 6. Plug-In Variance Estimators, Consistency, and Confidence Intervals (`\eqref{eq:CI-A}`) -/

/-- Plug-in variance estimator $\hat{\sigma}_g^2(\lambda) = J(\lambda; \theta)^\top S
J(\lambda; \theta)$ (`\eqref{eq:CI-A}`). -/
noncomputable def fcfsGradVarHat (lam : ℝ) (θ : EuclideanSpace ℝ (Fin 4))
    (S : Matrix (Fin 4) (Fin 4) ℝ) : ℝ :=
  let J := fcfsGradJacobian lam θ
  J.ofLp ⬝ᵥ S.mulVec J.ofLp

/-- Unapplied characterization of `fcfsGradVarHat`. -/
theorem fcfsGradVarHat_def (lam : ℝ) (θ : EuclideanSpace ℝ (Fin 4)) :
    fcfsGradVarHat lam θ = fun S ↦
      let J := fcfsGradJacobian lam θ
      J.ofLp ⬝ᵥ S.mulVec J.ofLp := by rfl

@[simp] theorem fcfsGradVarHat_apply (lam : ℝ) (θ : EuclideanSpace ℝ (Fin 4))
    (S : Matrix (Fin 4) (Fin 4) ℝ) :
    fcfsGradVarHat lam θ S =
      (fcfsGradJacobian lam θ).ofLp ⬝ᵥ S.mulVec (fcfsGradJacobian lam θ).ofLp := by rfl

/-- Nonnegativity of `fcfsGradVarHat` for any positive semidefinite matrix `S`. -/
theorem fcfsGradVarHat_nonneg (lam : ℝ) (θ : EuclideanSpace ℝ (Fin 4))
    {S : Matrix (Fin 4) (Fin 4) ℝ} (hS : S.PosSemidef) : 0 ≤ fcfsGradVarHat lam θ S :=
  hS.dotProduct_mulVec_nonneg _

/-- Plug-in variance estimator $\hat{\sigma}_A^2(\lambda) = J^A(\lambda; \theta)^\top S
J^A(\lambda; \theta)$ for the objective confidence interval. -/
noncomputable def fcfsMeanAoIVarHat (lam : ℝ) (θ : EuclideanSpace ℝ (Fin 4))
    (S : Matrix (Fin 4) (Fin 4) ℝ) : ℝ :=
  let J := fcfsMeanAoIJacobian lam θ
  J.ofLp ⬝ᵥ S.mulVec J.ofLp

/-- Unapplied characterization of `fcfsMeanAoIVarHat`. -/
theorem fcfsMeanAoIVarHat_def (lam : ℝ) (θ : EuclideanSpace ℝ (Fin 4)) :
    fcfsMeanAoIVarHat lam θ = fun S ↦
      let J := fcfsMeanAoIJacobian lam θ
      J.ofLp ⬝ᵥ S.mulVec J.ofLp := by rfl

@[simp] theorem fcfsMeanAoIVarHat_apply (lam : ℝ) (θ : EuclideanSpace ℝ (Fin 4))
    (S : Matrix (Fin 4) (Fin 4) ℝ) :
    fcfsMeanAoIVarHat lam θ S =
      (fcfsMeanAoIJacobian lam θ).ofLp ⬝ᵥ S.mulVec (fcfsMeanAoIJacobian lam θ).ofLp := by rfl

/-- Nonnegativity of `fcfsMeanAoIVarHat` for any positive semidefinite matrix `S`. -/
theorem fcfsMeanAoIVarHat_nonneg (lam : ℝ) (θ : EuclideanSpace ℝ (Fin 4))
    {S : Matrix (Fin 4) (Fin 4) ℝ} (hS : S.PosSemidef) : 0 ≤ fcfsMeanAoIVarHat lam θ S :=
  hS.dotProduct_mulVec_nonneg _

/-- Asymptotic confidence interval half-width $z \hat{\sigma}_g(\lambda) / \sqrt{n}$ from
`\eqref{eq:CI-A}` (e.g., $z = z_{0.975}$ for a nominal $95\%$ interval). -/
noncomputable def fcfsGradCIHalfWidth (lam : ℝ) (θ : EuclideanSpace ℝ (Fin 4))
    (S : Matrix (Fin 4) (Fin 4) ℝ) (z : ℝ) (n : ℕ) : ℝ :=
  z * √(fcfsGradVarHat lam θ S) / √(n : ℝ)

/-- Unapplied characterization of `fcfsGradCIHalfWidth`. -/
theorem fcfsGradCIHalfWidth_def (lam : ℝ) (θ : EuclideanSpace ℝ (Fin 4))
    (S : Matrix (Fin 4) (Fin 4) ℝ) (z : ℝ) :
    fcfsGradCIHalfWidth lam θ S z = fun (n : ℕ) ↦ z * √(fcfsGradVarHat lam θ S) / √(n : ℝ) := by
  rfl

@[simp] theorem fcfsGradCIHalfWidth_apply (lam : ℝ) (θ : EuclideanSpace ℝ (Fin 4))
    (S : Matrix (Fin 4) (Fin 4) ℝ) (z : ℝ) (n : ℕ) :
    fcfsGradCIHalfWidth lam θ S z n = z * √(fcfsGradVarHat lam θ S) / √(n : ℝ) := by rfl

/-- Asymptotic confidence interval half-width $z \hat{\sigma}_A(\lambda) / \sqrt{n}$ for the
mean AoI objective. -/
noncomputable def fcfsMeanAoICIHalfWidth (lam : ℝ) (θ : EuclideanSpace ℝ (Fin 4))
    (S : Matrix (Fin 4) (Fin 4) ℝ) (z : ℝ) (n : ℕ) : ℝ :=
  z * √(fcfsMeanAoIVarHat lam θ S) / √(n : ℝ)

/-- Unapplied characterization of `fcfsMeanAoICIHalfWidth`. -/
theorem fcfsMeanAoICIHalfWidth_def (lam : ℝ) (θ : EuclideanSpace ℝ (Fin 4))
    (S : Matrix (Fin 4) (Fin 4) ℝ) (z : ℝ) :
    fcfsMeanAoICIHalfWidth lam θ S z =
      fun (n : ℕ) ↦ z * √(fcfsMeanAoIVarHat lam θ S) / √(n : ℝ) := by rfl

@[simp] theorem fcfsMeanAoICIHalfWidth_apply (lam : ℝ) (θ : EuclideanSpace ℝ (Fin 4))
    (S : Matrix (Fin 4) (Fin 4) ℝ) (z : ℝ) (n : ℕ) :
    fcfsMeanAoICIHalfWidth lam θ S z n = z * √(fcfsMeanAoIVarHat lam θ S) / √(n : ℝ) := by rfl

private lemma measurable_fcfsGradJacobian (lam : ℝ) : Measurable (fcfsGradJacobian lam) := by
  rw [fcfsGradJacobian_def]
  refine (PiLp.continuous_toLp 2 (fun _ : Fin 4 ↦ ℝ)).measurable.comp
    (measurable_pi_iff.mpr fun j ↦ ?_)
  fin_cases j
  · exact ((measurable_const.mul (measurable_coord 1)).div
      ((measurable_const.sub (measurable_const.mul (measurable_coord 0))).pow_const 3)).add
      ((measurable_coord 3).div ((measurable_coord 2).pow_const 2))
  · exact measurable_const.div
      (((measurable_const.sub (measurable_const.mul (measurable_coord 0))).pow_const 2).const_mul
        2)
  · exact ((measurable_const.mul (measurable_coord 3)).div
      (measurable_const.mul ((measurable_coord 2).pow_const 3))).add
      (measurable_const.div (measurable_const.mul ((measurable_coord 2).pow_const 2))) |>.sub
      (((measurable_const.mul (measurable_coord 0)).mul (measurable_coord 3)).div
        ((measurable_coord 2).pow_const 3))
  · exact ((measurable_const.mul (measurable_coord 0)).sub measurable_const).div
      (measurable_const.mul ((measurable_coord 2).pow_const 2))

private lemma measurable_fcfsMeanAoIJacobian (lam : ℝ) :
    Measurable (fcfsMeanAoIJacobian lam) := by
  rw [fcfsMeanAoIJacobian_def]
  refine (PiLp.continuous_toLp 2 (fun _ : Fin 4 ↦ ℝ)).measurable.comp
    (measurable_pi_iff.mpr fun j ↦ ?_)
  fin_cases j
  · exact (((measurable_const.mul (measurable_coord 1)).div
        (((measurable_const.sub
          (measurable_const.mul (measurable_coord 0))).pow_const 2).const_mul 2)).add
      measurable_const).sub (measurable_const.div (measurable_coord 2))
  · exact measurable_const.div
      ((measurable_const.sub (measurable_const.mul (measurable_coord 0))).const_mul 2)
  · exact ((measurable_const.sub (measurable_const.mul (measurable_coord 0))).neg).div
      (measurable_const.mul ((measurable_coord 2).pow_const 2))
  · exact measurable_const

private lemma aemeasurable_varHat {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {lam : ℝ}
    {J : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4)} (hJm : Measurable J)
    {θHat : ℕ → Ω → EuclideanSpace ℝ (Fin 4)} (hθ : ∀ n, AEMeasurable (θHat n) P)
    {H : ℕ → Ω → ℝ} (hH : ∀ k, AEMeasurable (H k) P) (n : ℕ) :
    AEMeasurable (fun ω ↦
      (J (θHat n ω)).ofLp ⬝ᵥ (fcfsSampleCovMatrix lam (fun i : Fin n ↦ H i.1 ω)).mulVec
        (J (θHat n ω)).ofLp) P := by
  simp only [dotProduct, Matrix.mulVec]
  have hJ : ∀ a : Fin 4, AEMeasurable (fun ω ↦ J (θHat n ω) a) P := fun a ↦
    (PiLp.continuous_apply 2 (fun _ ↦ ℝ) a).measurable.comp_aemeasurable
      (hJm.comp_aemeasurable (hθ n))
  exact Finset.aemeasurable_fun_sum Finset.univ fun a _ ↦
    (hJ a).mul (Finset.aemeasurable_fun_sum Finset.univ fun b _ ↦
      (aemeasurable_fcfsSampleCovMatrix_entry hH n a b).mul (hJ b))

private lemma nhds_mem_regularLocus {μH : Measure ℝ} [IsProbabilityMeasure μH]
    (hsupp : μH (Set.Iio 0) = 0) {lam : ℝ} (hlam : 0 < lam) (hrho : lam * ∫ h, h ∂μH < 1) :
    {θ : EuclideanSpace ℝ (Fin 4) | 1 - lam * θ 0 ≠ 0 ∧ θ 2 ≠ 0} ∈
      𝓝 (fcfsTrueParam μH lam) := by
  have hopen : IsOpen {θ : EuclideanSpace ℝ (Fin 4) | 1 - lam * θ 0 ≠ 0 ∧ θ 2 ≠ 0} :=
    (isOpen_ne.preimage (continuous_const.sub
      (continuous_const.mul (PiLp.continuous_apply 2 (fun _ ↦ ℝ) 0)))).inter
      (isOpen_ne.preimage (PiLp.continuous_apply 2 (fun _ ↦ ℝ) 2))
  refine hopen.mem_nhds ⟨?_, ?_⟩
  · rw [fcfsTrueParam_zero]; linarith
  · rw [fcfsTrueParam_two]; exact (ProbabilityTheory.serviceLaplace_pos hsupp hlam.le).ne'

private lemma tendsto_ae_varHat {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {J : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4)}
    {θHat : ℕ → Ω → EuclideanSpace ℝ (Fin 4)} {SHat : ℕ → Ω → Matrix (Fin 4) (Fin 4) ℝ}
    {θTrue : EuclideanSpace ℝ (Fin 4)} {STrue : Matrix (Fin 4) (Fin 4) ℝ}
    (hJ : ContinuousAt J θTrue)
    (hθ : ∀ᵐ ω ∂P, Tendsto (fun n ↦ θHat n ω) atTop (𝓝 θTrue))
    (hS : ∀ᵐ ω ∂P, Tendsto (fun n ↦ SHat n ω) atTop (𝓝 STrue)) :
    ∀ᵐ ω ∂P, Tendsto (fun n ↦ (J (θHat n ω)).ofLp ⬝ᵥ (SHat n ω).mulVec (J (θHat n ω)).ofLp)
      atTop (𝓝 ((J θTrue).ofLp ⬝ᵥ STrue.mulVec (J θTrue).ofLp)) := by
  filter_upwards [hθ, hS] with ω hωθ hωS
  exact quadForm_continuous.continuousAt.tendsto.comp ((hJ.tendsto.comp hωθ).prodMk_nhds hωS)

/-- Almost-sure consistency of `fcfsGradVarHat` using `fcfsRawEstimator`. -/
theorem tendsto_ae_fcfsGradVarHat_raw {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {μH : Measure ℝ} [IsProbabilityMeasure μH]
    (hsupp : μH (Set.Iio 0) = 0) (hH4 : MemLp id 4 μH) {lam : ℝ} (hlam : 0 < lam)
    (hrho : lam * ∫ h, h ∂μH < 1) {H : ℕ → Ω → ℝ} (hH_law : ∀ k, HasLaw (H k) μH P)
    (hH_indep : iIndepFun H P) :
    ∀ᵐ ω ∂P, Tendsto (fun (n : ℕ) ↦
        fcfsGradVarHat lam (fcfsRawEstimator lam (fun i : Fin n ↦ H i.1 ω))
          (fcfsSampleCovMatrix lam (fun i : Fin n ↦ H i.1 ω)))
      atTop (𝓝 (fcfsGradVar μH lam)) :=
  tendsto_ae_varHat
    ((continuousOn_fcfsGradJacobian hlam.ne').continuousAt (nhds_mem_regularLocus hsupp hlam hrho))
    (tendsto_ae_fcfsRawEstimator hsupp hH4 hlam.le hH_law hH_indep)
    (tendsto_ae_fcfsSampleCovMatrix hsupp hH4 hlam.le hH_law hH_indep)

/-- Consistency in probability of `fcfsGradVarHat` using `fcfsRawEstimator`. -/
theorem tendsto_measureReal_fcfsGradVarHat_raw {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {μH : Measure ℝ} [IsProbabilityMeasure μH]
    (hsupp : μH (Set.Iio 0) = 0) (hH4 : MemLp id 4 μH) {lam : ℝ} (hlam : 0 < lam)
    (hrho : lam * ∫ h, h ∂μH < 1) {H : ℕ → Ω → ℝ} (hH_law : ∀ k, HasLaw (H k) μH P)
    (hH_indep : iIndepFun H P) :
    ∀ δ > 0, Tendsto (fun (n : ℕ) ↦ P.real {ω |
        δ ≤ |fcfsGradVarHat lam (fcfsRawEstimator lam (fun i : Fin n ↦ H i.1 ω))
          (fcfsSampleCovMatrix lam (fun i : Fin n ↦ H i.1 ω)) - fcfsGradVar μH lam|})
      atTop (𝓝 0) :=
  tendsto_measureReal_abs_sub_ge_of_tendsto_ae
    (aemeasurable_varHat (measurable_fcfsGradJacobian lam)
      (fun n ↦ aemeasurable_fcfsRawEstimator (fun k ↦ (hH_law k).aemeasurable) n)
      (fun k ↦ (hH_law k).aemeasurable))
    (tendsto_ae_fcfsGradVarHat_raw hsupp hH4 hlam hrho hH_law hH_indep)

/-- Almost-sure consistency of `fcfsGradVarHat` using `fcfsTruncEstimator` (`\eqref{eq:CI-A}`). -/
theorem tendsto_ae_fcfsGradVarHat_trunc {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {μH : Measure ℝ} [IsProbabilityMeasure μH]
    (hsupp : μH (Set.Iio 0) = 0) (hH4 : MemLp id 4 μH) {lamMin lamMax K ε lam : ℝ}
    (hlamMin : 0 < lamMin) (hl : lamMin ≤ lam) (hu : lam ≤ lamMax)
    (hrho : lam * ∫ h, h ∂μH < 1)
    (hε1 : ε ≤ lamMax⁻¹ - ∫ h, h ∂μH) (hε2 : ε ≤ K - ∫ h, h ^ 2 ∂μH)
    (hε3 : ε ≤ ProbabilityTheory.serviceLaplace μH lamMax)
    {H : ℕ → Ω → ℝ} (hH_law : ∀ k, HasLaw (H k) μH P) (hH_indep : iIndepFun H P) :
    ∀ᵐ ω ∂P, Tendsto (fun (n : ℕ) ↦
        fcfsGradVarHat lam
          (fcfsTruncEstimator lamMin lamMax K ε lam (fun i : Fin n ↦ H i.1 ω))
          (fcfsSampleCovMatrix lam (fun i : Fin n ↦ H i.1 ω)))
      atTop (𝓝 (fcfsGradVar μH lam)) :=
  have hlam : 0 < lam := hlamMin.trans_le hl
  tendsto_ae_varHat
    ((continuousOn_fcfsGradJacobian hlam.ne').continuousAt (nhds_mem_regularLocus hsupp hlam hrho))
    (tendsto_ae_fcfsTruncEstimator hsupp hH4 hlamMin hl hu hε1 hε2 hε3 hH_law hH_indep)
    (tendsto_ae_fcfsSampleCovMatrix hsupp hH4 hlam.le hH_law hH_indep)

/-- Consistency in probability of `fcfsGradVarHat` using `fcfsTruncEstimator`
(`\eqref{eq:CI-A}`). -/
theorem tendsto_measureReal_fcfsGradVarHat_trunc {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {μH : Measure ℝ} [IsProbabilityMeasure μH]
    (hsupp : μH (Set.Iio 0) = 0) (hH4 : MemLp id 4 μH) {lamMin lamMax K ε lam : ℝ}
    (hlamMin : 0 < lamMin) (hl : lamMin ≤ lam) (hu : lam ≤ lamMax)
    (hrho : lam * ∫ h, h ∂μH < 1)
    (hε1 : ε ≤ lamMax⁻¹ - ∫ h, h ∂μH) (hε2 : ε ≤ K - ∫ h, h ^ 2 ∂μH)
    (hε3 : ε ≤ ProbabilityTheory.serviceLaplace μH lamMax)
    {H : ℕ → Ω → ℝ} (hH_law : ∀ k, HasLaw (H k) μH P) (hH_indep : iIndepFun H P) :
    ∀ δ > 0, Tendsto (fun (n : ℕ) ↦ P.real {ω |
        δ ≤ |fcfsGradVarHat lam
          (fcfsTruncEstimator lamMin lamMax K ε lam (fun i : Fin n ↦ H i.1 ω))
          (fcfsSampleCovMatrix lam (fun i : Fin n ↦ H i.1 ω)) - fcfsGradVar μH lam|})
      atTop (𝓝 0) :=
  tendsto_measureReal_abs_sub_ge_of_tendsto_ae
    (aemeasurable_varHat (measurable_fcfsGradJacobian lam)
      (fun n ↦ aemeasurable_fcfsTruncEstimator (fun k ↦ (hH_law k).aemeasurable) n)
      (fun k ↦ (hH_law k).aemeasurable))
    (tendsto_ae_fcfsGradVarHat_trunc hsupp hH4 hlamMin hl hu hrho hε1 hε2 hε3 hH_law hH_indep)

/-- Almost-sure consistency of `fcfsMeanAoIVarHat` using `fcfsRawEstimator`. -/
theorem tendsto_ae_fcfsMeanAoIVarHat_raw {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {μH : Measure ℝ} [IsProbabilityMeasure μH]
    (hsupp : μH (Set.Iio 0) = 0) (hH4 : MemLp id 4 μH) {lam : ℝ} (hlam : 0 < lam)
    (hrho : lam * ∫ h, h ∂μH < 1) {H : ℕ → Ω → ℝ} (hH_law : ∀ k, HasLaw (H k) μH P)
    (hH_indep : iIndepFun H P) :
    ∀ᵐ ω ∂P, Tendsto (fun (n : ℕ) ↦
        fcfsMeanAoIVarHat lam (fcfsRawEstimator lam (fun i : Fin n ↦ H i.1 ω))
          (fcfsSampleCovMatrix lam (fun i : Fin n ↦ H i.1 ω)))
      atTop (𝓝 (fcfsMeanAoIVar μH lam)) :=
  tendsto_ae_varHat
    ((continuousOn_fcfsMeanAoIJacobian hlam.ne').continuousAt
      (nhds_mem_regularLocus hsupp hlam hrho))
    (tendsto_ae_fcfsRawEstimator hsupp hH4 hlam.le hH_law hH_indep)
    (tendsto_ae_fcfsSampleCovMatrix hsupp hH4 hlam.le hH_law hH_indep)

/-- Consistency in probability of `fcfsMeanAoIVarHat` using `fcfsRawEstimator`. -/
theorem tendsto_measureReal_fcfsMeanAoIVarHat_raw {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {μH : Measure ℝ} [IsProbabilityMeasure μH]
    (hsupp : μH (Set.Iio 0) = 0) (hH4 : MemLp id 4 μH) {lam : ℝ} (hlam : 0 < lam)
    (hrho : lam * ∫ h, h ∂μH < 1) {H : ℕ → Ω → ℝ} (hH_law : ∀ k, HasLaw (H k) μH P)
    (hH_indep : iIndepFun H P) :
    ∀ δ > 0, Tendsto (fun (n : ℕ) ↦ P.real {ω |
        δ ≤ |fcfsMeanAoIVarHat lam (fcfsRawEstimator lam (fun i : Fin n ↦ H i.1 ω))
          (fcfsSampleCovMatrix lam (fun i : Fin n ↦ H i.1 ω)) - fcfsMeanAoIVar μH lam|})
      atTop (𝓝 0) :=
  tendsto_measureReal_abs_sub_ge_of_tendsto_ae
    (aemeasurable_varHat (measurable_fcfsMeanAoIJacobian lam)
      (fun n ↦ aemeasurable_fcfsRawEstimator (fun k ↦ (hH_law k).aemeasurable) n)
      (fun k ↦ (hH_law k).aemeasurable))
    (tendsto_ae_fcfsMeanAoIVarHat_raw hsupp hH4 hlam hrho hH_law hH_indep)

/-- Almost-sure consistency of `fcfsMeanAoIVarHat` using `fcfsTruncEstimator`. -/
theorem tendsto_ae_fcfsMeanAoIVarHat_trunc {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {μH : Measure ℝ} [IsProbabilityMeasure μH]
    (hsupp : μH (Set.Iio 0) = 0) (hH4 : MemLp id 4 μH) {lamMin lamMax K ε lam : ℝ}
    (hlamMin : 0 < lamMin) (hl : lamMin ≤ lam) (hu : lam ≤ lamMax)
    (hrho : lam * ∫ h, h ∂μH < 1)
    (hε1 : ε ≤ lamMax⁻¹ - ∫ h, h ∂μH) (hε2 : ε ≤ K - ∫ h, h ^ 2 ∂μH)
    (hε3 : ε ≤ ProbabilityTheory.serviceLaplace μH lamMax)
    {H : ℕ → Ω → ℝ} (hH_law : ∀ k, HasLaw (H k) μH P) (hH_indep : iIndepFun H P) :
    ∀ᵐ ω ∂P, Tendsto (fun (n : ℕ) ↦
        fcfsMeanAoIVarHat lam
          (fcfsTruncEstimator lamMin lamMax K ε lam (fun i : Fin n ↦ H i.1 ω))
          (fcfsSampleCovMatrix lam (fun i : Fin n ↦ H i.1 ω)))
      atTop (𝓝 (fcfsMeanAoIVar μH lam)) :=
  have hlam : 0 < lam := hlamMin.trans_le hl
  tendsto_ae_varHat
    ((continuousOn_fcfsMeanAoIJacobian hlam.ne').continuousAt
      (nhds_mem_regularLocus hsupp hlam hrho))
    (tendsto_ae_fcfsTruncEstimator hsupp hH4 hlamMin hl hu hε1 hε2 hε3 hH_law hH_indep)
    (tendsto_ae_fcfsSampleCovMatrix hsupp hH4 hlam.le hH_law hH_indep)

/-- Consistency in probability of `fcfsMeanAoIVarHat` using `fcfsTruncEstimator`. -/
theorem tendsto_measureReal_fcfsMeanAoIVarHat_trunc {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {μH : Measure ℝ} [IsProbabilityMeasure μH]
    (hsupp : μH (Set.Iio 0) = 0) (hH4 : MemLp id 4 μH) {lamMin lamMax K ε lam : ℝ}
    (hlamMin : 0 < lamMin) (hl : lamMin ≤ lam) (hu : lam ≤ lamMax)
    (hrho : lam * ∫ h, h ∂μH < 1)
    (hε1 : ε ≤ lamMax⁻¹ - ∫ h, h ∂μH) (hε2 : ε ≤ K - ∫ h, h ^ 2 ∂μH)
    (hε3 : ε ≤ ProbabilityTheory.serviceLaplace μH lamMax)
    {H : ℕ → Ω → ℝ} (hH_law : ∀ k, HasLaw (H k) μH P) (hH_indep : iIndepFun H P) :
    ∀ δ > 0, Tendsto (fun (n : ℕ) ↦ P.real {ω |
        δ ≤ |fcfsMeanAoIVarHat lam
          (fcfsTruncEstimator lamMin lamMax K ε lam (fun i : Fin n ↦ H i.1 ω))
          (fcfsSampleCovMatrix lam (fun i : Fin n ↦ H i.1 ω)) - fcfsMeanAoIVar μH lam|})
      atTop (𝓝 0) :=
  tendsto_measureReal_abs_sub_ge_of_tendsto_ae
    (aemeasurable_varHat (measurable_fcfsMeanAoIJacobian lam)
      (fun n ↦ aemeasurable_fcfsTruncEstimator (fun k ↦ (hH_law k).aemeasurable) n)
      (fun k ↦ (hH_law k).aemeasurable))
    (tendsto_ae_fcfsMeanAoIVarHat_trunc hsupp hH4 hlamMin hl hu hrho hε1 hε2 hε3 hH_law hH_indep)

/-- **Studentized CLT and asymptotic CI coverage for the raw gradient estimator
(`\eqref{eq:CI-A}`)**: under $\sigma_g^2(\lambda) > 0$,
$\sqrt{n}\bigl(g(\lambda; \hat{\boldsymbol{\theta}}_{\mathrm{raw}, n}) -
g(\lambda; \boldsymbol{\theta}_\lambda)\bigr) / \hat{\sigma}_g(\lambda) \xrightarrow{d}
\mathrm{N}(0, 1)$, and the symmetric interval around
$g(\lambda; \hat{\boldsymbol{\theta}}_{\mathrm{raw}, n})$ with half-width `fcfsGradCIHalfWidth`
has asymptotic coverage $\Phi(z) - \Phi(-z)$ for $z \ge 0$. -/
theorem fcfs_grad_studentized_clt_and_ci_raw {Ω Ω'' : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] [MeasurableSpace Ω''] {P'' : Measure Ω''} [IsProbabilityMeasure P'']
    {μH : Measure ℝ} [IsProbabilityMeasure μH] (hsupp : μH (Set.Iio 0) = 0)
    (hH4 : MemLp id 4 μH) {lam z : ℝ} (hlam : 0 < lam) (hrho : lam * ∫ h, h ∂μH < 1)
    (hvar : 0 < fcfsGradVar μH lam) (hz : 0 ≤ z)
    {H : ℕ → Ω → ℝ} (hH_law : ∀ k, HasLaw (H k) μH P) (hH_indep : iIndepFun H P)
    {Wstd : Ω'' → ℝ} (hWstd : HasLaw Wstd (gaussianReal 0 1) P'') :
    let θHat : ℕ → Ω → EuclideanSpace ℝ (Fin 4) := fun n ω ↦
      fcfsRawEstimator lam (fun i : Fin n ↦ H i.1 ω)
    let SHat : ℕ → Ω → Matrix (Fin 4) (Fin 4) ℝ := fun n ω ↦
      fcfsSampleCovMatrix lam (fun i : Fin n ↦ H i.1 ω)
    TendstoInDistribution (fun (n : ℕ) ω ↦
        √(n : ℝ) * (fcfsGrad lam (θHat n ω) - fcfsGrad lam (fcfsTrueParam μH lam)) /
          √(fcfsGradVarHat lam (θHat n ω) (SHat n ω)))
      atTop Wstd (fun _ ↦ P) P'' ∧
    Tendsto (fun (n : ℕ) ↦ P.real {ω | fcfsGrad lam (fcfsTrueParam μH lam) ∈ Set.Icc
        (fcfsGrad lam (θHat n ω) - fcfsGradCIHalfWidth lam (θHat n ω) (SHat n ω) z n)
        (fcfsGrad lam (θHat n ω) + fcfsGradCIHalfWidth lam (θHat n ω) (SHat n ω) z n)})
      atTop (𝓝 (cdf (gaussianReal 0 1) z - cdf (gaussianReal 0 1) (-z))) :=
  tendsto_measureReal_ci_of_studentized hvar hz
    (fcfs_grad_clt_raw hsupp hH4 hlam hrho hH_law hH_indep
      (HasLaw.id (μ := gaussianReal 0 (NNReal.mk (fcfsGradVar μH lam) hvar.le))))
    (HasLaw.id (μ := gaussianReal 0 (NNReal.mk (fcfsGradVar μH lam) hvar.le))) hWstd
    (aemeasurable_varHat (measurable_fcfsGradJacobian lam)
      (fun n ↦ aemeasurable_fcfsRawEstimator (fun k ↦ (hH_law k).aemeasurable) n)
      (fun k ↦ (hH_law k).aemeasurable))
    (tendsto_measureReal_fcfsGradVarHat_raw hsupp hH4 hlam hrho hH_law hH_indep)

/-- **Studentized CLT and asymptotic CI coverage for the truncated gradient estimator
(`\eqref{eq:CI-A}`)**: under $\sigma_g^2(\lambda) > 0$,
$\sqrt{n}\bigl(g(\lambda; \hat{\boldsymbol{\theta}}_n) -
g(\lambda; \boldsymbol{\theta}_\lambda)\bigr) / \hat{\sigma}_g(\lambda) \xrightarrow{d}
\mathrm{N}(0, 1)$, and the symmetric interval around
$g(\lambda; \hat{\boldsymbol{\theta}}_n)$ with half-width `fcfsGradCIHalfWidth`
has asymptotic coverage $\Phi(z) - \Phi(-z)$ for $z \ge 0$. -/
theorem fcfs_grad_studentized_clt_and_ci_trunc {Ω Ω'' : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] [MeasurableSpace Ω''] {P'' : Measure Ω''}
    [IsProbabilityMeasure P''] {μH : Measure ℝ} [IsProbabilityMeasure μH]
    (hsupp : μH (Set.Iio 0) = 0) (hH4 : MemLp id 4 μH) {lamMin lamMax K ε lam z : ℝ}
    (hlamMin : 0 < lamMin) (hl : lamMin ≤ lam) (hu : lam ≤ lamMax)
    (hrho : lam * ∫ h, h ∂μH < 1)
    (hε_lt : ε < min (lamMax⁻¹ - ∫ h, h ∂μH)
      (min (K - ∫ h, h ^ 2 ∂μH) (ProbabilityTheory.serviceLaplace μH lamMax)))
    (hvar : 0 < fcfsGradVar μH lam) (hz : 0 ≤ z)
    {H : ℕ → Ω → ℝ} (hH_law : ∀ k, HasLaw (H k) μH P) (hH_indep : iIndepFun H P)
    {Wstd : Ω'' → ℝ} (hWstd : HasLaw Wstd (gaussianReal 0 1) P'') :
    let θHat : ℕ → Ω → EuclideanSpace ℝ (Fin 4) := fun n ω ↦
      fcfsTruncEstimator lamMin lamMax K ε lam (fun i : Fin n ↦ H i.1 ω)
    let SHat : ℕ → Ω → Matrix (Fin 4) (Fin 4) ℝ := fun n ω ↦
      fcfsSampleCovMatrix lam (fun i : Fin n ↦ H i.1 ω)
    TendstoInDistribution (fun (n : ℕ) ω ↦
        √(n : ℝ) * (fcfsGrad lam (θHat n ω) - fcfsGrad lam (fcfsTrueParam μH lam)) /
          √(fcfsGradVarHat lam (θHat n ω) (SHat n ω)))
      atTop Wstd (fun _ ↦ P) P'' ∧
    Tendsto (fun (n : ℕ) ↦ P.real {ω | fcfsGrad lam (fcfsTrueParam μH lam) ∈ Set.Icc
        (fcfsGrad lam (θHat n ω) - fcfsGradCIHalfWidth lam (θHat n ω) (SHat n ω) z n)
        (fcfsGrad lam (θHat n ω) + fcfsGradCIHalfWidth lam (θHat n ω) (SHat n ω) z n)})
      atTop (𝓝 (cdf (gaussianReal 0 1) z - cdf (gaussianReal 0 1) (-z))) :=
  have hε1 : ε ≤ lamMax⁻¹ - ∫ h, h ∂μH := (lt_of_lt_of_le hε_lt (min_le_left _ _)).le
  have hε2 : ε ≤ K - ∫ h, h ^ 2 ∂μH :=
    (lt_of_lt_of_le hε_lt ((min_le_right _ _).trans (min_le_left _ _))).le
  have hε3 : ε ≤ ProbabilityTheory.serviceLaplace μH lamMax :=
    (lt_of_lt_of_le hε_lt ((min_le_right _ _).trans (min_le_right _ _))).le
  tendsto_measureReal_ci_of_studentized hvar hz
    (fcfs_grad_clt_trunc hsupp hH4 hlamMin hl hu hrho hε_lt hH_law hH_indep
      (HasLaw.id (μ := gaussianReal 0 (NNReal.mk (fcfsGradVar μH lam) hvar.le))))
    (HasLaw.id (μ := gaussianReal 0 (NNReal.mk (fcfsGradVar μH lam) hvar.le))) hWstd
    (aemeasurable_varHat (measurable_fcfsGradJacobian lam)
      (fun n ↦ aemeasurable_fcfsTruncEstimator (fun k ↦ (hH_law k).aemeasurable) n)
      (fun k ↦ (hH_law k).aemeasurable))
    (tendsto_measureReal_fcfsGradVarHat_trunc hsupp hH4 hlamMin hl hu hrho hε1 hε2 hε3 hH_law
      hH_indep)

/-- **Studentized CLT and asymptotic CI coverage for the raw objective estimator**. -/
theorem fcfs_meanAoI_studentized_clt_and_ci_raw {Ω Ω'' : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] [MeasurableSpace Ω''] {P'' : Measure Ω''}
    [IsProbabilityMeasure P''] {μH : Measure ℝ} [IsProbabilityMeasure μH]
    (hsupp : μH (Set.Iio 0) = 0) (hH4 : MemLp id 4 μH) {lam z : ℝ} (hlam : 0 < lam)
    (hrho : lam * ∫ h, h ∂μH < 1) (hvar : 0 < fcfsMeanAoIVar μH lam) (hz : 0 ≤ z)
    {H : ℕ → Ω → ℝ} (hH_law : ∀ k, HasLaw (H k) μH P) (hH_indep : iIndepFun H P)
    {Wstd : Ω'' → ℝ} (hWstd : HasLaw Wstd (gaussianReal 0 1) P'') :
    let θHat : ℕ → Ω → EuclideanSpace ℝ (Fin 4) := fun n ω ↦
      fcfsRawEstimator lam (fun i : Fin n ↦ H i.1 ω)
    let SHat : ℕ → Ω → Matrix (Fin 4) (Fin 4) ℝ := fun n ω ↦
      fcfsSampleCovMatrix lam (fun i : Fin n ↦ H i.1 ω)
    TendstoInDistribution (fun (n : ℕ) ω ↦
        √(n : ℝ) * (fcfsMeanAoIParam lam (θHat n ω) - fcfsMeanAoI μH lam) /
          √(fcfsMeanAoIVarHat lam (θHat n ω) (SHat n ω)))
      atTop Wstd (fun _ ↦ P) P'' ∧
    Tendsto (fun (n : ℕ) ↦ P.real {ω | fcfsMeanAoI μH lam ∈ Set.Icc
        (fcfsMeanAoIParam lam (θHat n ω) - fcfsMeanAoICIHalfWidth lam (θHat n ω) (SHat n ω) z n)
        (fcfsMeanAoIParam lam (θHat n ω) + fcfsMeanAoICIHalfWidth lam (θHat n ω) (SHat n ω) z n)})
      atTop (𝓝 (cdf (gaussianReal 0 1) z - cdf (gaussianReal 0 1) (-z))) :=
  tendsto_measureReal_ci_of_studentized hvar hz
    (fcfs_meanAoI_clt_raw hsupp hH4 hlam hrho hH_law hH_indep
      (HasLaw.id (μ := gaussianReal 0 (NNReal.mk (fcfsMeanAoIVar μH lam) hvar.le))))
    (HasLaw.id (μ := gaussianReal 0 (NNReal.mk (fcfsMeanAoIVar μH lam) hvar.le))) hWstd
    (aemeasurable_varHat (measurable_fcfsMeanAoIJacobian lam)
      (fun n ↦ aemeasurable_fcfsRawEstimator (fun k ↦ (hH_law k).aemeasurable) n)
      (fun k ↦ (hH_law k).aemeasurable))
    (tendsto_measureReal_fcfsMeanAoIVarHat_raw hsupp hH4 hlam hrho hH_law hH_indep)

/-- **Studentized CLT and asymptotic CI coverage for the truncated objective estimator**. -/
theorem fcfs_meanAoI_studentized_clt_and_ci_trunc {Ω Ω'' : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] [MeasurableSpace Ω''] {P'' : Measure Ω''}
    [IsProbabilityMeasure P''] {μH : Measure ℝ} [IsProbabilityMeasure μH]
    (hsupp : μH (Set.Iio 0) = 0) (hH4 : MemLp id 4 μH) {lamMin lamMax K ε lam z : ℝ}
    (hlamMin : 0 < lamMin) (hl : lamMin ≤ lam) (hu : lam ≤ lamMax)
    (hrho : lam * ∫ h, h ∂μH < 1)
    (hε_lt : ε < min (lamMax⁻¹ - ∫ h, h ∂μH)
      (min (K - ∫ h, h ^ 2 ∂μH) (ProbabilityTheory.serviceLaplace μH lamMax)))
    (hvar : 0 < fcfsMeanAoIVar μH lam) (hz : 0 ≤ z)
    {H : ℕ → Ω → ℝ} (hH_law : ∀ k, HasLaw (H k) μH P) (hH_indep : iIndepFun H P)
    {Wstd : Ω'' → ℝ} (hWstd : HasLaw Wstd (gaussianReal 0 1) P'') :
    let θHat : ℕ → Ω → EuclideanSpace ℝ (Fin 4) := fun n ω ↦
      fcfsTruncEstimator lamMin lamMax K ε lam (fun i : Fin n ↦ H i.1 ω)
    let SHat : ℕ → Ω → Matrix (Fin 4) (Fin 4) ℝ := fun n ω ↦
      fcfsSampleCovMatrix lam (fun i : Fin n ↦ H i.1 ω)
    TendstoInDistribution (fun (n : ℕ) ω ↦
        √(n : ℝ) * (fcfsMeanAoIParam lam (θHat n ω) - fcfsMeanAoI μH lam) /
          √(fcfsMeanAoIVarHat lam (θHat n ω) (SHat n ω)))
      atTop Wstd (fun _ ↦ P) P'' ∧
    Tendsto (fun (n : ℕ) ↦ P.real {ω | fcfsMeanAoI μH lam ∈ Set.Icc
        (fcfsMeanAoIParam lam (θHat n ω) - fcfsMeanAoICIHalfWidth lam (θHat n ω) (SHat n ω) z n)
        (fcfsMeanAoIParam lam (θHat n ω) + fcfsMeanAoICIHalfWidth lam (θHat n ω) (SHat n ω) z n)})
      atTop (𝓝 (cdf (gaussianReal 0 1) z - cdf (gaussianReal 0 1) (-z))) :=
  have hε1 : ε ≤ lamMax⁻¹ - ∫ h, h ∂μH := (lt_of_lt_of_le hε_lt (min_le_left _ _)).le
  have hε2 : ε ≤ K - ∫ h, h ^ 2 ∂μH :=
    (lt_of_lt_of_le hε_lt ((min_le_right _ _).trans (min_le_left _ _))).le
  have hε3 : ε ≤ ProbabilityTheory.serviceLaplace μH lamMax :=
    (lt_of_lt_of_le hε_lt ((min_le_right _ _).trans (min_le_right _ _))).le
  tendsto_measureReal_ci_of_studentized hvar hz
    (fcfs_meanAoI_clt_trunc hsupp hH4 hlamMin hl hu hrho hε_lt hH_law hH_indep
      (HasLaw.id (μ := gaussianReal 0 (NNReal.mk (fcfsMeanAoIVar μH lam) hvar.le))))
    (HasLaw.id (μ := gaussianReal 0 (NNReal.mk (fcfsMeanAoIVar μH lam) hvar.le))) hWstd
    (aemeasurable_varHat (measurable_fcfsMeanAoIJacobian lam)
      (fun n ↦ aemeasurable_fcfsTruncEstimator (fun k ↦ (hH_law k).aemeasurable) n)
      (fun k ↦ (hH_law k).aemeasurable))
    (tendsto_measureReal_fcfsMeanAoIVarHat_trunc hsupp hH4 hlamMin hl hu hrho hε1 hε2 hε3 hH_law
      hH_indep)

/-! ### 7. Non-Vacuity Witness on `expMeasure 1` -/

/-- **Non-vacuity witness for Appendix D**: for i.i.d. unit exponential service times
$H_k \sim \mathrm{Exp}(1)$ on `(ℕ → ℝ, Measure.infinitePi (fun _ ↦ expMeasure 1))` at arrival
rate $\lambda = 1 / 2$ (with $\lambda_{\min} = 1 / 4$, $\lambda_{\max} = 3 / 4$, $K = 3$,
$\epsilon = 1 / 20$), all standing hypotheses hold jointly, $\sigma_g^2(1/2) > 0$,
$\sigma_A^2(1/2) > 0$, and the multivariate CLT, truncation inactivity, delta-method CLTs,
sample covariance consistency, and Studentized CIs hold simultaneously. -/
theorem exists_fcfs_clt_witness :
    let μH : Measure ℝ := ProbabilityTheory.expMeasure 1
    let Ω := ℕ → ℝ
    let P : Measure Ω := Measure.infinitePi (fun _ : ℕ ↦ μH)
    let H : ℕ → Ω → ℝ := fun k ω ↦ ω k
    let lam : ℝ := 1 / 2
    let lamMin : ℝ := 1 / 4
    let lamMax : ℝ := 3 / 4
    let K : ℝ := 3
    let ε : ℝ := 1 / 20
    let θHat : ℕ → Ω → EuclideanSpace ℝ (Fin 4) := fun n ω ↦
      fcfsTruncEstimator lamMin lamMax K ε lam (fun i : Fin n ↦ H i.1 ω)
    let SHat : ℕ → Ω → Matrix (Fin 4) (Fin 4) ℝ := fun n ω ↦
      fcfsSampleCovMatrix lam (fun i : Fin n ↦ H i.1 ω)
    have : IsProbabilityMeasure μH := ProbabilityTheory.isProbabilityMeasure_expMeasure one_pos
    μH (Set.Iio 0) = 0 ∧
    MemLp id 4 μH ∧
    lam * ∫ h, h ∂μH < 1 ∧
    ε < min (lamMax⁻¹ - ∫ h, h ∂μH)
      (min (K - ∫ h, h ^ 2 ∂μH) (ProbabilityTheory.serviceLaplace μH lamMax)) ∧
    0 < fcfsGradVar μH lam ∧
    0 < fcfsMeanAoIVar μH lam ∧
    TendstoInDistribution
      (fun (n : ℕ) ω ↦ √(n : ℝ) •
        (fcfsRawEstimator lam (fun i : Fin n ↦ H i.1 ω) - fcfsTrueParam μH lam))
      atTop (id : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4)) (fun _ ↦ P)
      (multivariateGaussian 0 (fcfsCovMatrix μH lam)) ∧
    Tendsto (fun (n : ℕ) ↦ P.real {ω |
        θHat n ω ≠ fcfsRawEstimator lam (fun i : Fin n ↦ H i.1 ω)})
      atTop (𝓝 0) ∧
    (∀ᵐ ω ∂P, Tendsto (fun (n : ℕ) ↦ SHat n ω) atTop (𝓝 (fcfsCovMatrix μH lam))) ∧
    (∀ z : ℝ, 0 ≤ z →
      (TendstoInDistribution (fun (n : ℕ) ω ↦
          √(n : ℝ) * (fcfsGrad lam (θHat n ω) - fcfsGrad lam (fcfsTrueParam μH lam)) /
            √(fcfsGradVarHat lam (θHat n ω) (SHat n ω)))
        atTop (id : ℝ → ℝ) (fun _ ↦ P) (gaussianReal 0 1) ∧
      Tendsto (fun (n : ℕ) ↦ P.real {ω | fcfsGrad lam (fcfsTrueParam μH lam) ∈ Set.Icc
          (fcfsGrad lam (θHat n ω) - fcfsGradCIHalfWidth lam (θHat n ω) (SHat n ω) z n)
          (fcfsGrad lam (θHat n ω) + fcfsGradCIHalfWidth lam (θHat n ω) (SHat n ω) z n)})
        atTop (𝓝 (cdf (gaussianReal 0 1) z - cdf (gaussianReal 0 1) (-z))))) ∧
    (∀ z : ℝ, 0 ≤ z →
      (TendstoInDistribution (fun (n : ℕ) ω ↦
          √(n : ℝ) * (fcfsMeanAoIParam lam (θHat n ω) - fcfsMeanAoI μH lam) /
            √(fcfsMeanAoIVarHat lam (θHat n ω) (SHat n ω)))
        atTop (id : ℝ → ℝ) (fun _ ↦ P) (gaussianReal 0 1) ∧
      Tendsto (fun (n : ℕ) ↦ P.real {ω | fcfsMeanAoI μH lam ∈ Set.Icc
        (fcfsMeanAoIParam lam (θHat n ω) - fcfsMeanAoICIHalfWidth lam (θHat n ω) (SHat n ω) z n)
        (fcfsMeanAoIParam lam (θHat n ω) + fcfsMeanAoICIHalfWidth lam (θHat n ω) (SHat n ω) z n)})
        atTop (𝓝 (cdf (gaussianReal 0 1) z - cdf (gaussianReal 0 1) (-z))))) := by
  let μH : Measure ℝ := ProbabilityTheory.expMeasure 1
  have : IsProbabilityMeasure μH := ProbabilityTheory.isProbabilityMeasure_expMeasure one_pos
  let Ω := ℕ → ℝ
  let P : Measure Ω := Measure.infinitePi (fun _ : ℕ ↦ μH)
  let H : ℕ → Ω → ℝ := fun k ω ↦ ω k
  let lam : ℝ := 1 / 2
  let lamMin : ℝ := 1 / 4
  let lamMax : ℝ := 3 / 4
  let K : ℝ := 3
  let ε : ℝ := 1 / 20
  have hsupp : μH (Set.Iio 0) = 0 :=
    measure_mono_null (fun _ (hx : _ < 0) ↦ not_lt_of_ge hx.le)
      (ae_iff.mp (TauCeti.Probability.ae_pos_expMeasure 1))
  have hH4 : MemLp id 4 μH := by
    have h4 : Integrable (fun x : ℝ ↦ ‖(id x : ℝ)‖ ^ ENNReal.toReal 4) μH := by
      refine (TauCeti.Probability.integrable_pow_expMeasure one_pos 4).congr
        (Filter.Eventually.of_forall fun x ↦ ?_)
      simp only [id_eq, Real.norm_eq_abs, show ENNReal.toReal 4 = ((4 : ℕ) : ℝ) from rfl,
        Real.rpow_natCast]
      rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, pow_mul, sq_abs]
    have hmem1 : MemLp (fun x : ℝ ↦ ‖(id x : ℝ)‖ ^ ENNReal.toReal 4) (4 / 4) μH := by
      rw [ENNReal.div_self (by norm_num) (by norm_num), memLp_one_iff_integrable]; exact h4
    exact (MeasureTheory.memLp_norm_rpow_iff aestronglyMeasurable_id (by norm_num)
      (by norm_num)).mp hmem1
  have hm1 : ∫ h, h ∂μH = 1 := by
    simpa only [inv_one] using TauCeti.Probability.integral_id_expMeasure one_pos
  have hm2 : ∫ h, h ^ 2 ∂μH = 2 := by
    simpa only [one_pow, div_one] using TauCeti.Probability.integral_sq_expMeasure one_pos
  have hLmax : ProbabilityTheory.serviceLaplace μH lamMax = 4 / 7 := by
    have h : ProbabilityTheory.serviceLaplace (expMeasure 1) (3 / 4) = 4 / 7 := by
      rw [ProbabilityTheory.serviceLaplace_expMeasure one_pos (by norm_num)]; norm_num
    exact h
  have hLhalf : ProbabilityTheory.serviceLaplace μH lam = 2 / 3 := by
    have h : ProbabilityTheory.serviceLaplace (expMeasure 1) (1 / 2) = 2 / 3 := by
      rw [ProbabilityTheory.serviceLaplace_expMeasure one_pos (by norm_num)]; norm_num
    exact h
  have hDhalf : ProbabilityTheory.serviceLaplaceDeriv1 μH lam = -4 / 9 := by
    have hD := ProbabilityTheory.hasDerivAt_serviceLaplace hsupp (by norm_num : (0 : ℝ) < 1 / 2)
    have hderiv_alg : HasDerivAt (fun θ : ℝ ↦ (1 + θ)⁻¹) (-4 / 9) (1 / 2) := by
      have hlin : HasDerivAt (fun θ : ℝ ↦ (1 : ℝ) + θ) 1 (1 / 2) :=
        (hasDerivAt_id (1 / 2 : ℝ)).const_add 1
      exact (hlin.inv (by norm_num : (1 : ℝ) + 1 / 2 ≠ 0)).congr_deriv (by norm_num)
    have hEq_ev : ProbabilityTheory.serviceLaplace μH =ᶠ[𝓝 (1 / 2 : ℝ)]
        fun θ : ℝ ↦ (1 + θ)⁻¹ :=
      Filter.eventually_of_mem (Ioi_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)) fun θ hθ ↦ by
        have h : ProbabilityTheory.serviceLaplace (expMeasure 1) θ = 1 / (1 + θ) :=
          ProbabilityTheory.serviceLaplace_expMeasure one_pos hθ.le
        simpa only [one_div] using h
    exact ((hderiv_alg.congr_of_eventuallyEq hEq_ev).unique hD).symm
  have hrho : lam * ∫ h, h ∂μH < 1 := by rw [hm1]; dsimp [lam]; norm_num
  have hε_lt : ε < min (lamMax⁻¹ - ∫ h, h ∂μH)
      (min (K - ∫ h, h ^ 2 ∂μH) (ProbabilityTheory.serviceLaplace μH lamMax)) := by
    rw [hm1, hm2, hLmax]; dsimp [lamMax, K, ε]; norm_num
  have hpos_of_Ioi4 : ∀ (J : EuclideanSpace ℝ (Fin 4)),
      (∀ h > (4 : ℝ), 1 ≤ ∑ a : Fin 4, J a * (fcfsObsVec lam h a - fcfsTrueParam μH lam a)) →
      0 < J.ofLp ⬝ᵥ (fcfsCovMatrix μH lam).mulVec J.ofLp := by
    intro J hJ4
    rw [quadForm_fcfsCovMatrix_eq_integral hsupp hH4 (by norm_num : (0 : ℝ) ≤ lam) J]
    let f : ℝ → ℝ := fun h ↦ (∑ a : Fin 4, J a * (fcfsObsVec lam h a - fcfsTrueParam μH lam a)) ^ 2
    have hMem_sum : MemLp
        (fun h ↦ ∑ a : Fin 4, J a * (fcfsObsVec lam h a - fcfsTrueParam μH lam a)) 2 μH := by
      have hc (a : Fin 4) : MemLp
          (fun h ↦ J a * (fcfsObsVec lam h a - fcfsTrueParam μH lam a)) 2 μH :=
        ((memLp_fcfsObsVec_coord hsupp hH4 (by norm_num) a).sub (memLp_const _)).const_mul (J a)
      have hsum_eq : (fun h ↦ ∑ a : Fin 4, J a * (fcfsObsVec lam h a - fcfsTrueParam μH lam a)) =
          ((fun h ↦ J 0 * (fcfsObsVec lam h 0 - fcfsTrueParam μH lam 0)) +
            fun h ↦ J 1 * (fcfsObsVec lam h 1 - fcfsTrueParam μH lam 1)) +
            ((fun h ↦ J 2 * (fcfsObsVec lam h 2 - fcfsTrueParam μH lam 2)) +
              fun h ↦ J 3 * (fcfsObsVec lam h 3 - fcfsTrueParam μH lam 3)) := by
        ext h; simp only [Pi.add_apply, Fin.sum_univ_four]; ring
      rw [hsum_eq]
      exact ((hc 0).add (hc 1)).add ((hc 2).add (hc 3))
    have hf_int : Integrable f μH := hMem_sum.integrable_sq
    have hset_ge : (expMeasure (1 : ℝ)).real (Set.Ioi 4) ≤ ∫ h in Set.Ioi 4, f h ∂μH := by
      have h1 : (expMeasure (1 : ℝ)).real (Set.Ioi 4) = ∫ _h in Set.Ioi 4, (1 : ℝ) ∂μH := by
        rw [setIntegral_const, smul_eq_mul, mul_one]
      rw [h1]
      refine setIntegral_mono_on (integrableOn_const (hs := measure_ne_top _ _))
        hf_int.integrableOn measurableSet_Ioi fun h hh ↦ ?_
      have h1le := hJ4 h hh
      nlinarith
    have hmeas_pos : 0 < (expMeasure (1 : ℝ)).real (Set.Ioi 4) := by
      rw [TauCeti.Probability.measureReal_Ioi_expMeasure one_pos 4,
        ite_eq_left_iff.mpr fun h ↦ absurd (by norm_num : (0 : ℝ) ≤ 4) h]
      exact Real.exp_pos _
    exact hmeas_pos.trans_le (hset_ge.trans (setIntegral_le_integral hf_int
      (Filter.Eventually.of_forall fun h ↦ sq_nonneg _)))
  have hvarG : 0 < fcfsGradVar μH lam := by
    rw [fcfsGradVar_apply]
    refine hpos_of_Ioi4 _ fun h hh ↦ ?_
    simp only [Fin.sum_univ_four, fcfsGradJacobian_zero, fcfsGradJacobian_one,
      fcfsGradJacobian_two, fcfsGradJacobian_three, fcfsObsVec_zero, fcfsObsVec_one,
      fcfsObsVec_two, fcfsObsVec_three, fcfsTrueParam_zero, fcfsTrueParam_one,
      fcfsTrueParam_two, fcfsTrueParam_three, hm1, hm2, hLhalf, hDhalf]
    have hJ0 : lam * 2 / (1 - lam * 1) ^ 3 + (-4 / 9) / (2 / 3) ^ 2 = 7 := by
      dsimp [lam]; norm_num
    have hJ1 : 1 / (2 * (1 - lam * 1) ^ 2) = 2 := by dsimp [lam]; norm_num
    have hJ2 : 2 * (-4 / 9) / (lam * (2 / 3) ^ 3) + 1 / (lam ^ 2 * (2 / 3) ^ 2) -
        2 * 1 * (-4 / 9) / (2 / 3) ^ 3 = 6 := by dsimp [lam]; norm_num
    have hJ3 : (lam * 1 - 1) / (lam * (2 / 3) ^ 2) = -9 / 4 := by dsimp [lam]; norm_num
    rw [hJ0, hJ1, hJ2, hJ3]
    have hexp_pos : 0 < Real.exp (-(lam * h)) := Real.exp_pos _
    nlinarith
  have hvarA : 0 < fcfsMeanAoIVar μH lam := by
    rw [fcfsMeanAoIVar_apply]
    refine hpos_of_Ioi4 _ fun h hh ↦ ?_
    simp only [Fin.sum_univ_four, fcfsMeanAoIJacobian_zero, fcfsMeanAoIJacobian_one,
      fcfsMeanAoIJacobian_two, fcfsMeanAoIJacobian_three, fcfsObsVec_zero, fcfsObsVec_one,
      fcfsObsVec_two, fcfsObsVec_three, fcfsTrueParam_zero, fcfsTrueParam_one,
      fcfsTrueParam_two, fcfsTrueParam_three, hm1, hm2, hLhalf, hDhalf]
    have hJ0 : lam ^ 2 * 2 / (2 * (1 - lam * 1) ^ 2) + 1 - 1 / (2 / 3) = 1 / 2 := by
      dsimp [lam]; norm_num
    have hJ1 : lam / (2 * (1 - lam * 1)) = 1 / 2 := by dsimp [lam]; norm_num
    have hJ2 : -(1 - lam * 1) / (lam * (2 / 3) ^ 2) = -9 / 4 := by dsimp [lam]; norm_num
    rw [hJ0, hJ1, hJ2]
    have hexp_le : Real.exp (-(lam * h)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by dsimp [lam]; nlinarith)
    nlinarith
  have hH_law : ∀ k, HasLaw (H k) μH P := fun k ↦
    ⟨(measurePreserving_eval_infinitePi (fun _ : ℕ ↦ μH) k).measurable.aemeasurable,
      (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ μH) k).map_eq⟩
  have hH_indep : iIndepFun H P :=
    ProbabilityTheory.iIndepFun_infinitePi (P := fun _ : ℕ ↦ μH) (X := fun _ x ↦ x)
      (fun _ ↦ measurable_id)
  refine ⟨hsupp, hH4, hrho, hε_lt, hvarG, hvarA,
    fcfs_rawEstimator_clt hsupp hH4 (by norm_num : (0 : ℝ) ≤ lam) hH_law hH_indep HasLaw.id,
    tendsto_measureReal_fcfsTruncEstimator_ne_raw hsupp hH4 (by norm_num) (by norm_num)
      (by norm_num) hε_lt hH_law hH_indep,
    tendsto_ae_fcfsSampleCovMatrix hsupp hH4 (by norm_num : (0 : ℝ) ≤ lam) hH_law hH_indep,
    fun z hz ↦ fcfs_grad_studentized_clt_and_ci_trunc hsupp hH4 (by norm_num) (by norm_num)
      (by norm_num) hrho hε_lt hvarG hz hH_law hH_indep HasLaw.id,
    fun z hz ↦ fcfs_meanAoI_studentized_clt_and_ci_trunc hsupp hH4 (by norm_num) (by norm_num)
      (by norm_num) hrho hε_lt hvarA hz hH_law hH_indep HasLaw.id⟩

end Papers.arxiv_2610_13142
