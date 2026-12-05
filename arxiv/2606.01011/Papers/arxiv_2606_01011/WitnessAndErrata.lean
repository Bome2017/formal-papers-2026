module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yin Tang, Yanyuan Ma, Bing Li,
   "Semiparametric Efficiency of Residual Correlation Testing under Gaussian Additive Noise
   Models", arXiv:2606.01011, https://arxiv.org/abs/2606.01011. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Probability.ProductMeasure
public import Papers.arxiv_2606_01011.AsymptoticExpansion
public import Papers.arxiv_2606_01011.SemiparametricEfficiency

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Moments.Variance

/-!
# Oracle Estimator, Nonlinear GANM Witness, and Remainder-Order Counterexample

This module formalizes three self-contained components for Tang, Ma, and Li (`arXiv:2606.01011`):

1. **Oracle residual correlation estimator** (`sec:estimator`): `rhoHatOracle`, its unnormalized
   sum-of-products ratio identity `rhoHatOracle_eq_sum_ratio`, and its coincidence
   `rhoHatCrossFit_oracle_eq` with the cross-fitted estimator `rhoHatCrossFit` when plugged in
   with the true conditional means $m_x, m_y$.
2. **Non-degenerate nonlinear intended-domain witness** (`sec:simulation`, Model 3):
   `model3Mx`, `model3My`, and `nonlinearGANMWitness`, witnessing joint satisfiability of
   `GANMModel` with genuinely nonlinear conditional means (`model3Mx_nonlinear`) under both the
   conditional independence null $\rho = 0$ (`nonlinearGANMWitness_null_condIndep`) and the
   dependent alternative $\rho = 1/2$ (`nonlinearGANMWitness_alt_not_condIndep`).
3. **Remainder-order counterexample** (Theorem 1, \eqref{eq:rho-if}):
   `erratum_remainder_order_counterexample`, showing that under the $o_p(n_1^{-1/4})$ nuisance
   rate condition \eqref{eq:rate-cond-1},
   $n^{1/2}(\hat\rho - \rho) - n^{-1/2}\sum_{i=1}^n \phi_{\mathrm{eff}}(X_i, Y_i, \mathbf{Z}_i)$
   can have nonvanishing deterministic bias of order $n^{-1/6}$ and therefore need not be
   $O_p(n^{-1/2})$.
-/

public section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2606_01011

section OracleEstimator

variable {Ω 𝒵 : Type*}

/-- Oracle residual correlation estimator $\hat\rho_{\mathrm{orc}}$ (`sec:estimator`) computed
from the true conditional mean functions $m_x, m_y$. -/
@[expose] noncomputable def rhoHatOracle (n : ℕ) (X Y : ℕ → Ω → ℝ) (Z : ℕ → Ω → 𝒵)
    (mx my : 𝒵 → ℝ) (ω : Ω) : ℝ :=
  ((n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, (X i ω - mx (Z i ω)) * (Y i ω - my (Z i ω))) /
    (Real.sqrt ((n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, (X i ω - mx (Z i ω)) ^ 2) *
      Real.sqrt ((n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, (Y i ω - my (Z i ω)) ^ 2))

@[simp] theorem rhoHatOracle_apply (n : ℕ) (X Y : ℕ → Ω → ℝ) (Z : ℕ → Ω → 𝒵)
    (mx my : 𝒵 → ℝ) (ω : Ω) :
    rhoHatOracle n X Y Z mx my ω =
      ((n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, (X i ω - mx (Z i ω)) * (Y i ω - my (Z i ω))) /
        (Real.sqrt ((n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, (X i ω - mx (Z i ω)) ^ 2) *
          Real.sqrt ((n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, (Y i ω - my (Z i ω)) ^ 2)) := rfl

/-- Unnormalized sum-of-products ratio representation of $\hat\rho_{\mathrm{orc}}$ (`sec:estimator`)
when $0 < n$. -/
theorem rhoHatOracle_eq_sum_ratio {n : ℕ} (hn : 0 < n) (X Y : ℕ → Ω → ℝ) (Z : ℕ → Ω → 𝒵)
    (mx my : 𝒵 → ℝ) (ω : Ω) :
    rhoHatOracle n X Y Z mx my ω =
      (∑ i ∈ Finset.range n, (X i ω - mx (Z i ω)) * (Y i ω - my (Z i ω))) /
        (Real.sqrt (∑ i ∈ Finset.range n, (X i ω - mx (Z i ω)) ^ 2) *
          Real.sqrt (∑ i ∈ Finset.range n, (Y i ω - my (Z i ω)) ^ 2)) := by
  have hn_nonneg : (0 : ℝ) ≤ (n : ℝ)⁻¹ := by positivity
  have hn_ne : (n : ℝ)⁻¹ ≠ 0 := by positivity
  simp only [rhoHatOracle_apply]
  rw [Real.sqrt_mul hn_nonneg, Real.sqrt_mul hn_nonneg]
  have hden :
      (Real.sqrt (n : ℝ)⁻¹ *
          Real.sqrt (∑ i ∈ Finset.range n, (X i ω - mx (Z i ω)) ^ 2)) *
        (Real.sqrt (n : ℝ)⁻¹ *
          Real.sqrt (∑ i ∈ Finset.range n, (Y i ω - my (Z i ω)) ^ 2)) =
      (n : ℝ)⁻¹ *
        (Real.sqrt (∑ i ∈ Finset.range n, (X i ω - mx (Z i ω)) ^ 2) *
          Real.sqrt (∑ i ∈ Finset.range n, (Y i ω - my (Z i ω)) ^ 2)) := by
    calc _ = (Real.sqrt (n : ℝ)⁻¹ * Real.sqrt (n : ℝ)⁻¹) *
            (Real.sqrt (∑ i ∈ Finset.range n, (X i ω - mx (Z i ω)) ^ 2) *
              Real.sqrt (∑ i ∈ Finset.range n, (Y i ω - my (Z i ω)) ^ 2)) := by ring
      _ = _ := by rw [Real.mul_self_sqrt hn_nonneg]
  rw [hden, mul_div_mul_left _ _ hn_ne]

/-- Plugging in the true conditional mean functions $m_x, m_y$ into `rhoHat1` recovers
`rhoHatOracle`. -/
theorem rhoHat1_oracle_eq (m n₂ : ℕ) (X Y : ℕ → Ω → ℝ) (Z : ℕ → Ω → 𝒵)
    (mx my : 𝒵 → ℝ) (ω : Ω) :
    rhoHat1 m n₂ X Y Z (fun _ ↦ mx) (fun _ ↦ my) ω = rhoHatOracle m X Y Z mx my ω := rfl

/-- When plugged in with the true conditional mean functions $m_x, m_y$, the cross-fitted
estimator `rhoHatCrossFit` averages the two fold-wise oracle estimators and its first-fold
component equals `rhoHatOracle`. -/
theorem rhoHatCrossFit_oracle_eq (m : ℕ) (X Y : ℕ → Ω → ℝ) (Z : ℕ → Ω → 𝒵)
    (mx my : 𝒵 → ℝ) (ω : Ω) :
    rhoHatCrossFit m m X Y Z (fun _ ↦ mx) (fun _ ↦ my) (fun _ ↦ mx) (fun _ ↦ my) ω =
      (rhoHat2 m m X Y Z (fun _ ↦ mx) (fun _ ↦ my) ω +
        rhoHat1 m m X Y Z (fun _ ↦ mx) (fun _ ↦ my) ω) / 2 ∧
    rhoHat1 m m X Y Z (fun _ ↦ mx) (fun _ ↦ my) ω = rhoHatOracle m X Y Z mx my ω :=
  ⟨by simp only [rhoHatCrossFit_apply, add_comm], rfl⟩

end OracleEstimator

section NonlinearWitness

/-- Nonlinear conditional mean $m_x(z_1, z_2) = \sin(2\pi z_1) + 4(z_2 - 1/2)^2$ from Model 3
(`sec:simulation`). -/
@[expose] noncomputable def model3Mx (z : ℝ × ℝ) : ℝ :=
  Real.sin (2 * Real.pi * z.1) + 4 * (z.2 - 1 / 2) ^ 2

/-- Nonlinear conditional mean $m_y(z_1, z_2) = \cos(4\pi z_1) + 4(z_2 - 1/2)^2$ from Model 3
(`sec:simulation`). -/
@[expose] noncomputable def model3My (z : ℝ × ℝ) : ℝ :=
  Real.cos (4 * Real.pi * z.1) + 4 * (z.2 - 1 / 2) ^ 2

@[simp] theorem model3Mx_apply (z : ℝ × ℝ) :
    model3Mx z = Real.sin (2 * Real.pi * z.1) + 4 * (z.2 - 1 / 2) ^ 2 := rfl

@[simp] theorem model3My_apply (z : ℝ × ℝ) :
    model3My z = Real.cos (4 * Real.pi * z.1) + 4 * (z.2 - 1 / 2) ^ 2 := rfl

/-- Explicit `GANMModel` witness with nonlinear Model 3 regression functions (`sec:simulation`)
for arbitrary $\sigma_x, \sigma_y > 0$ and $\rho \in (-1, 1)$. -/
@[expose] noncomputable def nonlinearGANMWitness {σx σy ρ : ℝ} (hσx : 0 < σx) (hσy : 0 < σy)
    (hρ : ρ ∈ Set.Ioo (-1 : ℝ) 1) :
    GANMModel ((ℝ × ℝ) × (ℝ × ℝ)) (ℝ × ℝ)
      ((bivariateStdGaussian ρ).prod ((gaussianReal 0 1).prod (gaussianReal 0 1))) where
  X ω := model3Mx ω.2 + σx * ω.1.1
  Y ω := model3My ω.2 + σy * ω.1.2
  Z ω := ω.2
  mx := model3Mx
  my := model3My
  σx := σx
  σy := σy
  ρ := ρ
  measurable_X := by
    unfold model3Mx
    fun_prop
  measurable_Y := by
    unfold model3My
    fun_prop
  measurable_Z := measurable_snd
  measurable_mx := by
    unfold model3Mx
    fun_prop
  measurable_my := by
    unfold model3My
    fun_prop
  σx_pos := hσx
  σy_pos := hσy
  ρ_mem_Ioo := hρ
  indep_err_Z := by
    have hind : IndepFun (Prod.fst : (ℝ × ℝ) × (ℝ × ℝ) → ℝ × ℝ) Prod.snd
        ((bivariateStdGaussian ρ).prod ((gaussianReal 0 1).prod (gaussianReal 0 1))) := by
      rw [indepFun_iff_map_prod_eq_prod_map_map measurable_fst.aemeasurable
        measurable_snd.aemeasurable]
      simp [Measure.map_fst_prod, Measure.map_snd_prod]
    have hφ : Measurable (fun p : ℝ × ℝ ↦ (σx * p.1, σy * p.2)) :=
      (measurable_const.mul measurable_fst).prodMk (measurable_const.mul measurable_snd)
    have heq : (fun ω : (ℝ × ℝ) × (ℝ × ℝ) ↦
        (model3Mx ω.2 + σx * ω.1.1 - model3Mx ω.2, model3My ω.2 + σy * ω.1.2 - model3My ω.2)) =
        (fun p : ℝ × ℝ ↦ (σx * p.1, σy * p.2)) ∘ Prod.fst := by
      ext ω <;> simp
    rw [heq]
    exact hind.comp hφ measurable_id
  hasLaw_stdErr := by
    have heq : (fun ω : (ℝ × ℝ) × (ℝ × ℝ) ↦
        ((model3Mx ω.2 + σx * ω.1.1 - model3Mx ω.2) / σx,
          (model3My ω.2 + σy * ω.1.2 - model3My ω.2) / σy)) = Prod.fst := by
      ext ω <;> simp [hσx.ne', hσy.ne']
    rw [heq]
    exact ⟨measurable_fst.aemeasurable, by simp [Measure.map_fst_prod]⟩

/-- Non-constancy and nonlinearity of `model3Mx`: $m_x(0, 0) = 1 \neq 2 = m_x(1/4, 0)$. -/
theorem model3Mx_nonlinear : model3Mx (0, 0) ≠ model3Mx (1 / 4, 0) := by
  simp only [model3Mx_apply, mul_zero, Real.sin_zero, zero_add]
  have hpi : 2 * Real.pi * ((1 : ℝ) / 4) = Real.pi / 2 := by ring
  rw [hpi, Real.sin_pi_div_two]
  norm_num

/-- Under $\rho = 0$, the nonlinear Model 3 witness satisfies conditional independence
$X \perp\!\!\!\perp Y \mid \mathbf{Z}$. -/
theorem nonlinearGANMWitness_null_condIndep {σx σy : ℝ} (hσx : 0 < σx) (hσy : 0 < σy)
    (h0 : (0 : ℝ) ∈ Set.Ioo (-1 : ℝ) 1 := by norm_num) :
    CondIndepFun
      (MeasurableSpace.comap (nonlinearGANMWitness hσx hσy h0).Z inferInstance)
      (nonlinearGANMWitness hσx hσy h0).measurable_Z.comap_le
      (nonlinearGANMWitness hσx hσy h0).X
      (nonlinearGANMWitness hσx hσy h0).Y
      ((bivariateStdGaussian 0).prod ((gaussianReal 0 1).prod (gaussianReal 0 1))) :=
  (nonlinearGANMWitness hσx hσy h0).condIndep_iff_corr_eq_zero.mpr rfl

/-- Under $\rho = 1/2$, the nonlinear Model 3 witness violates conditional independence
$X \perp\!\!\!\perp Y \mid \mathbf{Z}$. -/
theorem nonlinearGANMWitness_alt_not_condIndep {σx σy : ℝ} (hσx : 0 < σx) (hσy : 0 < σy)
    (hhalf : ((1 : ℝ) / 2) ∈ Set.Ioo (-1 : ℝ) 1 := by norm_num) :
    ¬ CondIndepFun
      (MeasurableSpace.comap (nonlinearGANMWitness hσx hσy hhalf).Z inferInstance)
      (nonlinearGANMWitness hσx hσy hhalf).measurable_Z.comap_le
      (nonlinearGANMWitness hσx hσy hhalf).X
      (nonlinearGANMWitness hσx hσy hhalf).Y
      ((bivariateStdGaussian (1 / 2)).prod ((gaussianReal 0 1).prod (gaussianReal 0 1))) := by
  refine (nonlinearGANMWitness hσx hσy hhalf).condIndep_iff_corr_eq_zero.not.mpr ?_
  dsimp only [nonlinearGANMWitness]
  norm_num

end NonlinearWitness

section RemainderOrderCounterexample

/-- Infinite i.i.d. product measure on
$\mathbb{N} \to (\mathbb{R} \times \mathbb{R}) \times \mathbb{R}$ with standard bivariate
Gaussian errors ($\rho = 1/2$, $\sigma_x = \sigma_y = 1$) and $Z_i \sim N(0, 1)$, used in
`erratum_remainder_order_counterexample`. -/
noncomputable def counterexampleMeasure : Measure (ℕ → (ℝ × ℝ) × ℝ) :=
  Measure.infinitePi (fun _ : ℕ ↦ (bivariateStdGaussian (1 / 2)).prod (gaussianReal 0 1))

instance instIsProbabilityMeasure_counterexampleMeasure :
    IsProbabilityMeasure counterexampleMeasure := by
  unfold counterexampleMeasure
  infer_instance

/-- $i$-th observation $X_i(\omega) = (\omega_i)_{1,1}$ in
`erratum_remainder_order_counterexample`. -/
@[expose] def counterexampleX (i : ℕ) (ω : ℕ → (ℝ × ℝ) × ℝ) : ℝ := (ω i).1.1

/-- $i$-th observation $Y_i(\omega) = (\omega_i)_{1,2}$ in
`erratum_remainder_order_counterexample`. -/
@[expose] def counterexampleY (i : ℕ) (ω : ℕ → (ℝ × ℝ) × ℝ) : ℝ := (ω i).1.2

/-- $i$-th covariate $Z_i(\omega) = (\omega_i)_2$ in `erratum_remainder_order_counterexample`. -/
@[expose] def counterexampleZ (i : ℕ) (ω : ℕ → (ℝ × ℝ) × ℝ) : ℝ := (ω i).2

/-- Deterministic nuisance estimator $\hat m_{x1}(z) = (m + 1)^{-1/3}$ satisfying
$\|\hat m_{x1} - 0\|_2 = o_p(m^{-1/4})$ in `erratum_remainder_order_counterexample`. -/
@[expose] noncomputable def counterexampleGx1 (m : ℕ) (_ : Unit) (_ : ℝ) : ℝ :=
  ((m + 1 : ℝ) ^ ((1 : ℝ) / 3))⁻¹

/-- Deterministic nuisance estimator $\hat m_{y1}(z) = 0$ in
`erratum_remainder_order_counterexample`. -/
@[expose] def counterexampleGy1 (_ : ℕ) (_ : Unit) (_ : ℝ) : ℝ := 0

/-- Scaled residual expansion remainder
$R_m(\omega) = (2m)^{1/2}(\hat\rho - 1/2) -
(2m)^{-1/2}\sum_{i=0}^{2m-1} \phi_{\mathrm{eff}}(X_i, Y_i, Z_i)$
in `erratum_remainder_order_counterexample`. -/
@[expose] noncomputable def counterexampleRemainder (m : ℕ) (ω : ℕ → (ℝ × ℝ) × ℝ) : ℝ :=
  Real.sqrt ((2 * m : ℕ) : ℝ) *
    (rhoHatCrossFit m m counterexampleX counterexampleY counterexampleZ
      (fun _ z ↦ counterexampleGx1 m () z) (fun _ z ↦ counterexampleGy1 m () z)
      (fun _ z ↦ counterexampleGx1 m () z) (fun _ z ↦ counterexampleGy1 m () z) ω - 1 / 2) -
    (Real.sqrt ((2 * m : ℕ) : ℝ))⁻¹ * ∑ i ∈ Finset.range (2 * m),
      efficientInfluenceFormula (1 / 2) 1 1 (fun _ ↦ 0) (fun _ ↦ 0)
        (counterexampleX i ω) (counterexampleY i ω) (counterexampleZ i ω)

/-- Each coordinate $(X_i, Y_i, Z_i)$ of `counterexampleMeasure` is a genuine `GANMModel` with
$\sigma_x = \sigma_y = 1$, $\rho = 1/2$, and $m_x = m_y = 0$. -/
noncomputable def counterexampleGANMModel (i : ℕ) :
    GANMModel (ℕ → (ℝ × ℝ) × ℝ) ℝ counterexampleMeasure where
  X := counterexampleX i
  Y := counterexampleY i
  Z := counterexampleZ i
  mx _ := 0
  my _ := 0
  σx := 1
  σy := 1
  ρ := 1 / 2
  measurable_X := (measurable_fst.comp measurable_fst).comp (measurable_pi_apply i)
  measurable_Y := (measurable_snd.comp measurable_fst).comp (measurable_pi_apply i)
  measurable_Z := measurable_snd.comp (measurable_pi_apply i)
  measurable_mx := measurable_const
  measurable_my := measurable_const
  σx_pos := zero_lt_one
  σy_pos := zero_lt_one
  ρ_mem_Ioo := by norm_num
  indep_err_Z := by
    have hmp : MeasurePreserving (Function.eval i) counterexampleMeasure
        ((bivariateStdGaussian (1 / 2)).prod (gaussianReal 0 1)) :=
      measurePreserving_eval_infinitePi
        (fun _ : ℕ ↦ (bivariateStdGaussian (1 / 2)).prod (gaussianReal 0 1)) i
    have heq : (fun ω : ℕ → (ℝ × ℝ) × ℝ ↦
        (counterexampleX i ω - 0, counterexampleY i ω - 0)) =
        Prod.fst ∘ Function.eval i := by
      ext ω <;> simp [counterexampleX, counterexampleY]
    rw [heq]
    change IndepFun (Prod.fst ∘ Function.eval i) (Prod.snd ∘ Function.eval i)
      counterexampleMeasure
    rw [indepFun_iff_map_prod_eq_prod_map_map
      (measurable_fst.comp (measurable_pi_apply i)).aemeasurable
      (measurable_snd.comp (measurable_pi_apply i)).aemeasurable]
    have h1 : counterexampleMeasure.map
        (fun ω : ℕ → (ℝ × ℝ) × ℝ ↦
          ((Prod.fst ∘ Function.eval i) ω, (Prod.snd ∘ Function.eval i) ω)) =
        (bivariateStdGaussian (1 / 2)).prod (gaussianReal 0 1) := by
      change counterexampleMeasure.map (Function.eval i) = _
      exact hmp.map_eq
    have h2 : counterexampleMeasure.map (Prod.fst ∘ Function.eval i) =
        bivariateStdGaussian (1 / 2) := by
      rw [← Measure.map_map measurable_fst (measurable_pi_apply i), hmp.map_eq]
      simp [Measure.map_fst_prod]
    have h3 : counterexampleMeasure.map (Prod.snd ∘ Function.eval i) = gaussianReal 0 1 := by
      rw [← Measure.map_map measurable_snd (measurable_pi_apply i), hmp.map_eq]
      simp [Measure.map_snd_prod]
    rw [h1, h2, h3]
  hasLaw_stdErr := by
    have hmp : MeasurePreserving (Function.eval i) counterexampleMeasure
        ((bivariateStdGaussian (1 / 2)).prod (gaussianReal 0 1)) :=
      measurePreserving_eval_infinitePi
        (fun _ : ℕ ↦ (bivariateStdGaussian (1 / 2)).prod (gaussianReal 0 1)) i
    have heq : (fun ω : ℕ → (ℝ × ℝ) × ℝ ↦
        ((counterexampleX i ω - 0) / 1, (counterexampleY i ω - 0) / 1)) =
        Prod.fst ∘ Function.eval i := by
      ext ω <;> simp [counterexampleX, counterexampleY]
    rw [heq]
    refine ⟨(measurable_fst.comp (measurable_pi_apply i)).aemeasurable, ?_⟩
    rw [← Measure.map_map measurable_fst (measurable_pi_apply i), hmp.map_eq]
    simp [Measure.map_fst_prod]

private lemma integrable_finset_sum_ce {ι α : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x ↦ ∑ i ∈ s, f i x) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      exact (hf a (Finset.mem_insert_self a s)).add
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma memLp_finset_sum_ce {ι α : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ} {p : ℝ≥0∞} (hf : ∀ i ∈ s, MemLp (f i) p μ) :
    MemLp (fun x ↦ ∑ i ∈ s, f i x) p μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      exact (hf a (Finset.mem_insert_self a s)).add
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integral_finset_sum_ce {ι α : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ x, ∑ i ∈ s, f i x ∂μ = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      rw [integral_add (hf a (Finset.mem_insert_self a s))
        (integrable_finset_sum_ce s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
        ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private lemma avg_chebyshev_ce {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {f : ℕ → Ω → ℝ} (hind : ∀ i j, i ≠ j → IndepFun (f i) (f j) P)
    (hLp : ∀ i, MemLp (f i) 2 P) {μ₀ V : ℝ} (hmean : ∀ i, ∫ ω, f i ω ∂P = μ₀)
    (hvar : ∀ i, Var[f i; P] ≤ V) {s : Finset ℕ} (hs : s.Nonempty) {c : ℝ} (hc : 0 < c) :
    P.real {ω | c ≤ |(s.card : ℝ)⁻¹ * ∑ i ∈ s, f i ω - μ₀|} ≤ V / ((s.card : ℝ) * c ^ 2) := by
  have hcard_pos : (0 : ℝ) < (s.card : ℝ) := Nat.cast_pos.mpr hs.card_pos
  have hcard_ne : (s.card : ℝ) ≠ 0 := hcard_pos.ne'
  let A : Ω → ℝ := fun ω ↦ (s.card : ℝ)⁻¹ * ∑ i ∈ s, f i ω
  have hA_Lp : MemLp A 2 P :=
    (memLp_finset_sum_ce s fun i _ ↦ hLp i).const_mul (s.card : ℝ)⁻¹
  have hA_mean : P[A] = μ₀ := by
    change ∫ ω, (s.card : ℝ)⁻¹ * ∑ i ∈ s, f i ω ∂P = μ₀
    rw [integral_const_mul, integral_finset_sum_ce s fun i _ ↦ (hLp i).integrable one_le_two]
    simp only [hmean, Finset.sum_const, nsmul_eq_mul]
    rw [← mul_assoc, inv_mul_cancel₀ hcard_ne, one_mul]
  have hsum_var : Var[fun ω ↦ ∑ i ∈ s, f i ω; P] = ∑ i ∈ s, Var[f i; P] := by
    rw [variance_fun_sum' fun i _ ↦ hLp i]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [Finset.sum_eq_single i]
    · exact covariance_self (hLp i).aemeasurable
    · intro j _ hji; exact (hind i j hji.symm).covariance_eq_zero (hLp i) (hLp j)
    · intro hi'; exact absurd hi hi'
  have hA_var : Var[A; P] ≤ V / (s.card : ℝ) := by
    change Var[fun ω ↦ (s.card : ℝ)⁻¹ * ∑ i ∈ s, f i ω; P] ≤ V / (s.card : ℝ)
    rw [variance_const_mul, hsum_var]
    have hsum_le : ∑ i ∈ s, Var[f i; P] ≤ (s.card : ℝ) * V := by
      calc ∑ i ∈ s, Var[f i; P] ≤ ∑ _i ∈ s, V := Finset.sum_le_sum fun i _ ↦ hvar i
        _ = (s.card : ℝ) * V := by simp [nsmul_eq_mul]
    calc ((s.card : ℝ)⁻¹) ^ 2 * ∑ i ∈ s, Var[f i; P]
        ≤ ((s.card : ℝ)⁻¹) ^ 2 * ((s.card : ℝ) * V) :=
          mul_le_mul_of_nonneg_left hsum_le (sq_nonneg _)
      _ = V / (s.card : ℝ) := by field_simp [hcard_ne]
  have hcheb := meas_ge_le_variance_div_sq hA_Lp hc
  rw [hA_mean] at hcheb
  have hreal : P.real {ω | c ≤ |A ω - μ₀|} ≤ Var[A; P] / c ^ 2 := by
    have h1 := ENNReal.toReal_mono ENNReal.ofReal_ne_top hcheb
    rwa [ENNReal.toReal_ofReal (div_nonneg (variance_nonneg A P) (sq_nonneg c))] at h1
  calc P.real {ω | c ≤ |A ω - μ₀|} ≤ Var[A; P] / c ^ 2 := hreal
    _ ≤ (V / (s.card : ℝ)) / c ^ 2 := div_le_div_of_nonneg_right hA_var (sq_nonneg c)
    _ = V / ((s.card : ℝ) * c ^ 2) := by rw [div_div]

private lemma iIndepFun_counterexample_coord {φ : ℝ × ℝ → ℝ} (hφ : Measurable φ) :
    iIndepFun (fun (i : ℕ) (ω : ℕ → (ℝ × ℝ) × ℝ) ↦ φ (ω i).1) counterexampleMeasure := by
  have hmeas : ∀ i : ℕ, Measurable (fun p : (ℝ × ℝ) × ℝ ↦ φ p.1) :=
    fun _ ↦ hφ.comp measurable_fst
  exact iIndepFun_infinitePi hmeas

private lemma hasLaw_counterexample_coord {φ : ℝ × ℝ → ℝ} (hφ : Measurable φ) (i : ℕ) :
    HasLaw (fun ω : ℕ → (ℝ × ℝ) × ℝ ↦ φ (ω i).1)
      ((bivariateStdGaussian (1 / 2)).map φ) counterexampleMeasure := by
  have hmp : MeasurePreserving (Function.eval i) counterexampleMeasure
      ((bivariateStdGaussian (1 / 2)).prod (gaussianReal 0 1)) :=
    measurePreserving_eval_infinitePi
      (fun _ : ℕ ↦ (bivariateStdGaussian (1 / 2)).prod (gaussianReal 0 1)) i
  have hmeas : Measurable (fun ω : ℕ → (ℝ × ℝ) × ℝ ↦ φ (ω i).1) :=
    (hφ.comp measurable_fst).comp (measurable_pi_apply i)
  refine ⟨hmeas.aemeasurable, ?_⟩
  change counterexampleMeasure.map ((φ ∘ Prod.fst) ∘ Function.eval i) = _
  rw [← Measure.map_map (hφ.comp measurable_fst) (measurable_pi_apply i), hmp.map_eq,
    ← Measure.map_map hφ measurable_fst]
  simp [Measure.map_fst_prod]

private lemma memLp_counterexample_X_4 (i : ℕ) :
    MemLp (fun ω : ℕ → (ℝ × ℝ) × ℝ ↦ (ω i).1.1) 4 counterexampleMeasure := by
  have hlaw : HasLaw (fun ω : ℕ → (ℝ × ℝ) × ℝ ↦ (ω i).1.1)
      ((bivariateStdGaussian (1 / 2)).map Prod.fst) counterexampleMeasure :=
    hasLaw_counterexample_coord measurable_fst i
  rw [map_fst_bivariateStdGaussian] at hlaw
  have hmap : MemLp id 4 (counterexampleMeasure.map (fun ω : ℕ → (ℝ × ℝ) × ℝ ↦ (ω i).1.1)) := by
    rw [hlaw.map_eq]
    exact memLp_id_gaussianReal 4
  exact (memLp_map_measure_iff aestronglyMeasurable_id
    (measurable_fst.comp (measurable_fst.comp (measurable_pi_apply i))).aemeasurable).mp hmap

private lemma memLp_counterexample_Y_4 (i : ℕ) :
    MemLp (fun ω : ℕ → (ℝ × ℝ) × ℝ ↦ (ω i).1.2) 4 counterexampleMeasure := by
  have hlaw : HasLaw (fun ω : ℕ → (ℝ × ℝ) × ℝ ↦ (ω i).1.2)
      ((bivariateStdGaussian (1 / 2)).map Prod.snd) counterexampleMeasure :=
    hasLaw_counterexample_coord measurable_snd i
  rw [map_snd_bivariateStdGaussian (by norm_num)] at hlaw
  have hmap : MemLp id 4 (counterexampleMeasure.map (fun ω : ℕ → (ℝ × ℝ) × ℝ ↦ (ω i).1.2)) := by
    rw [hlaw.map_eq]
    exact memLp_id_gaussianReal 4
  exact (memLp_map_measure_iff aestronglyMeasurable_id
    (measurable_snd.comp (measurable_fst.comp (measurable_pi_apply i))).aemeasurable).mp hmap

private lemma memLp_counterexample_X (i : ℕ) :
    MemLp (counterexampleX i) 2 counterexampleMeasure :=
  (memLp_counterexample_X_4 i).mono_exponent (by norm_num)

private lemma memLp_counterexample_Y (i : ℕ) :
    MemLp (counterexampleY i) 2 counterexampleMeasure :=
  (memLp_counterexample_Y_4 i).mono_exponent (by norm_num)

private lemma memLp_counterexample_X_sq (i : ℕ) :
    MemLp (fun ω ↦ counterexampleX i ω ^ 2) 2 counterexampleMeasure := by
  have h4 := memLp_counterexample_X_4 i
  have htr : ENNReal.HolderTriple 4 4 2 := ⟨by
    rw [show (4 : ℝ≥0∞) = 2 * 2 by norm_num, ENNReal.mul_inv (Or.inr (by norm_num))
      (Or.inr (by norm_num)), ← two_mul, ← mul_assoc, ENNReal.mul_inv_cancel (by norm_num)
      (by norm_num), one_mul]⟩
  simpa only [counterexampleX, sq] using h4.fun_mul h4

private lemma memLp_counterexample_Y_sq (i : ℕ) :
    MemLp (fun ω ↦ counterexampleY i ω ^ 2) 2 counterexampleMeasure := by
  have h4 := memLp_counterexample_Y_4 i
  have htr : ENNReal.HolderTriple 4 4 2 := ⟨by
    rw [show (4 : ℝ≥0∞) = 2 * 2 by norm_num, ENNReal.mul_inv (Or.inr (by norm_num))
      (Or.inr (by norm_num)), ← two_mul, ← mul_assoc, ENNReal.mul_inv_cancel (by norm_num)
      (by norm_num), one_mul]⟩
  simpa only [counterexampleY, sq] using h4.fun_mul h4

private lemma memLp_counterexample_XY (i : ℕ) :
    MemLp (fun ω ↦ counterexampleX i ω * counterexampleY i ω) 2 counterexampleMeasure := by
  have h4X := memLp_counterexample_X_4 i
  have h4Y := memLp_counterexample_Y_4 i
  have htr : ENNReal.HolderTriple 4 4 2 := ⟨by
    rw [show (4 : ℝ≥0∞) = 2 * 2 by norm_num, ENNReal.mul_inv (Or.inr (by norm_num))
      (Or.inr (by norm_num)), ← two_mul, ← mul_assoc, ENNReal.mul_inv_cancel (by norm_num)
      (by norm_num), one_mul]⟩
  simpa only [counterexampleX, counterexampleY] using h4X.fun_mul h4Y

private lemma integral_counterexample_coord {φ : ℝ × ℝ → ℝ} (hφ : Measurable φ) (i : ℕ) :
    ∫ ω, φ (ω i).1 ∂counterexampleMeasure = ∫ p : ℝ × ℝ, φ p ∂(bivariateStdGaussian (1 / 2)) := by
  have hlaw := hasLaw_counterexample_coord hφ i
  change ∫ ω, (id ∘ fun ω' : ℕ → (ℝ × ℝ) × ℝ ↦ φ (ω' i).1) ω ∂counterexampleMeasure = _
  rw [hlaw.integral_comp aestronglyMeasurable_id, integral_map hφ.aemeasurable
    aestronglyMeasurable_id]
  rfl

private lemma variance_le_integral_sq_ce {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {f : Ω → ℝ} (hf : MemLp f 2 P) :
    Var[f; P] ≤ ∫ ω, f ω ^ 2 ∂P := by
  rw [variance_eq_sub hf]
  simp only [Pi.pow_apply]
  linarith [sq_nonneg (∫ ω, f ω ∂P)]

private lemma chebyshev_counterexample_X {s : Finset ℕ} (hs : s.Nonempty) {c : ℝ} (hc : 0 < c) :
    counterexampleMeasure.real
      {ω | c ≤ |(s.card : ℝ)⁻¹ * ∑ i ∈ s, counterexampleX i ω - 0|} ≤
      1 / ((s.card : ℝ) * c ^ 2) := by
  refine avg_chebyshev_ce
    (fun i j hij ↦ (iIndepFun_counterexample_coord measurable_fst).indepFun hij)
    memLp_counterexample_X (fun i ↦ ?_) (fun i ↦ ?_) hs hc
  · rw [integral_counterexample_coord measurable_fst i]
    exact integral_fst_bivariateStdGaussian (1 / 2)
  · refine (variance_le_integral_sq_ce (memLp_counterexample_X i)).trans ?_
    change ∫ ω, (ω i).1.1 ^ 2 ∂counterexampleMeasure ≤ 1
    rw [integral_counterexample_coord (measurable_fst.pow_const 2) i,
      integral_fst_sq_bivariateStdGaussian]

private lemma chebyshev_counterexample_Y {s : Finset ℕ} (hs : s.Nonempty) {c : ℝ} (hc : 0 < c) :
    counterexampleMeasure.real
      {ω | c ≤ |(s.card : ℝ)⁻¹ * ∑ i ∈ s, counterexampleY i ω - 0|} ≤
      1 / ((s.card : ℝ) * c ^ 2) := by
  refine avg_chebyshev_ce
    (fun i j hij ↦ (iIndepFun_counterexample_coord measurable_snd).indepFun hij)
    memLp_counterexample_Y (fun i ↦ ?_) (fun i ↦ ?_) hs hc
  · rw [integral_counterexample_coord measurable_snd i]
    exact integral_snd_bivariateStdGaussian (by norm_num)
  · refine (variance_le_integral_sq_ce (memLp_counterexample_Y i)).trans ?_
    change ∫ ω, (ω i).1.2 ^ 2 ∂counterexampleMeasure ≤ 1
    rw [integral_counterexample_coord (measurable_snd.pow_const 2) i,
      integral_snd_sq_bivariateStdGaussian (by norm_num)]

private lemma chebyshev_counterexample_X_sq {s : Finset ℕ} (hs : s.Nonempty) {c : ℝ} (hc : 0 < c) :
    counterexampleMeasure.real
      {ω | c ≤ |(s.card : ℝ)⁻¹ * ∑ i ∈ s, counterexampleX i ω ^ 2 - 1|} ≤
      3 / ((s.card : ℝ) * c ^ 2) := by
  refine avg_chebyshev_ce
    (fun i j hij ↦ (iIndepFun_counterexample_coord (measurable_fst.pow_const 2)).indepFun hij)
    memLp_counterexample_X_sq (fun i ↦ ?_) (fun i ↦ ?_) hs hc
  · rw [integral_counterexample_coord (measurable_fst.pow_const 2) i]
    exact integral_fst_sq_bivariateStdGaussian (1 / 2)
  · refine (variance_le_integral_sq_ce (memLp_counterexample_X_sq i)).trans ?_
    have hpow : (fun ω : ℕ → (ℝ × ℝ) × ℝ ↦ (counterexampleX i ω ^ 2) ^ 2) =
        fun ω ↦ ((ω i).1.1) ^ 4 := by ext ω; simp [counterexampleX]; ring
    rw [hpow, integral_counterexample_coord (measurable_fst.pow_const 4) i,
      integral_fst_pow_four_bivariateStdGaussian]

private lemma chebyshev_counterexample_Y_sq {s : Finset ℕ} (hs : s.Nonempty) {c : ℝ} (hc : 0 < c) :
    counterexampleMeasure.real
      {ω | c ≤ |(s.card : ℝ)⁻¹ * ∑ i ∈ s, counterexampleY i ω ^ 2 - 1|} ≤
      3 / ((s.card : ℝ) * c ^ 2) := by
  refine avg_chebyshev_ce
    (fun i j hij ↦ (iIndepFun_counterexample_coord (measurable_snd.pow_const 2)).indepFun hij)
    memLp_counterexample_Y_sq (fun i ↦ ?_) (fun i ↦ ?_) hs hc
  · rw [integral_counterexample_coord (measurable_snd.pow_const 2) i]
    exact integral_snd_sq_bivariateStdGaussian (by norm_num)
  · refine (variance_le_integral_sq_ce (memLp_counterexample_Y_sq i)).trans ?_
    have hpow : (fun ω : ℕ → (ℝ × ℝ) × ℝ ↦ (counterexampleY i ω ^ 2) ^ 2) =
        fun ω ↦ ((ω i).1.2) ^ 4 := by ext ω; simp [counterexampleY]; ring
    rw [hpow, integral_counterexample_coord (measurable_snd.pow_const 4) i,
      integral_snd_pow_four_bivariateStdGaussian (by norm_num)]

private lemma chebyshev_counterexample_XY {s : Finset ℕ} (hs : s.Nonempty) {c : ℝ} (hc : 0 < c) :
    counterexampleMeasure.real
      {ω | c ≤ |(s.card : ℝ)⁻¹ * ∑ i ∈ s, counterexampleX i ω * counterexampleY i ω - 1 / 2|} ≤
      (3 / 2) / ((s.card : ℝ) * c ^ 2) := by
  refine avg_chebyshev_ce
    (fun i j hij ↦
      (iIndepFun_counterexample_coord (measurable_fst.mul measurable_snd)).indepFun hij)
    memLp_counterexample_XY (fun i ↦ ?_) (fun i ↦ ?_) hs hc
  · rw [integral_counterexample_coord (measurable_fst.mul measurable_snd) i]
    exact integral_fst_mul_snd_bivariateStdGaussian (1 / 2)
  · refine (variance_le_integral_sq_ce (memLp_counterexample_XY i)).trans ?_
    have hpow : (fun ω : ℕ → (ℝ × ℝ) × ℝ ↦ (counterexampleX i ω * counterexampleY i ω) ^ 2) =
        fun ω ↦ ((ω i).1.1) ^ 2 * ((ω i).1.2) ^ 2 := by
      ext ω; simp [counterexampleX, counterexampleY]; ring
    rw [hpow,
      integral_counterexample_coord (φ := fun p : ℝ × ℝ ↦ p.1 ^ 2 * p.2 ^ 2) (by fun_prop) i,
      integral_fst_sq_mul_snd_sq_bivariateStdGaussian (by norm_num)]
    norm_num

private lemma tendsto_bias_seq_atTop :
    Tendsto (fun m : ℕ ↦ (1 / 2 : ℝ) * (m : ℝ) * (((m + 1 : ℝ) ^ ((1 : ℝ) / 3))⁻¹) ^ 2)
      atTop atTop := by
  have h1 : Tendsto (fun m : ℕ ↦ (2 : ℝ) ^ (-(2 : ℝ) / 3 - 1) * (m : ℝ) ^ ((1 : ℝ) / 3))
      atTop atTop :=
    Filter.Tendsto.const_mul_atTop (by positivity)
      ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 3)).comp tendsto_natCast_atTop_atTop)
  refine tendsto_atTop_mono' atTop ?_ h1
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with m hm
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  have hm_ge1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hmp1_le : (m + 1 : ℝ) ≤ 2 * m := by linarith
  have hrpow_le : (m + 1 : ℝ) ^ ((1 : ℝ) / 3) ≤ (2 * m : ℝ) ^ ((1 : ℝ) / 3) :=
    Real.rpow_le_rpow (by positivity) hmp1_le (by norm_num)
  have hinv_ge : ((2 * m : ℝ) ^ ((1 : ℝ) / 3))⁻¹ ≤ ((m + 1 : ℝ) ^ ((1 : ℝ) / 3))⁻¹ :=
    inv_anti₀ (Real.rpow_pos_of_pos (by positivity) _) hrpow_le
  have hsq_ge : (((2 * m : ℝ) ^ ((1 : ℝ) / 3))⁻¹) ^ 2 ≤
      (((m + 1 : ℝ) ^ ((1 : ℝ) / 3))⁻¹) ^ 2 :=
    pow_le_pow_left₀ (by positivity) hinv_ge 2
  have h2m_eq : (((2 * m : ℝ) ^ ((1 : ℝ) / 3))⁻¹) ^ 2 =
      (2 : ℝ) ^ (-(2 : ℝ) / 3) * (m : ℝ) ^ (-(2 : ℝ) / 3) := by
    rw [Real.mul_rpow (by norm_num) hm_pos.le, mul_inv, mul_pow,
      ← Real.rpow_neg (by norm_num), ← Real.rpow_neg hm_pos.le,
      ← Real.rpow_natCast ((2 : ℝ) ^ _), ← Real.rpow_natCast ((m : ℝ) ^ _),
      ← Real.rpow_mul (by norm_num), ← Real.rpow_mul hm_pos.le]
    norm_num
  have hmul_eq : (1 / 2 : ℝ) * (m : ℝ) *
      ((2 : ℝ) ^ (-(2 : ℝ) / 3) * (m : ℝ) ^ (-(2 : ℝ) / 3)) =
      (2 : ℝ) ^ (-(2 : ℝ) / 3 - 1) * (m : ℝ) ^ ((1 : ℝ) / 3) := by
    have h2 : (1 / 2 : ℝ) * (2 : ℝ) ^ (-(2 : ℝ) / 3) = (2 : ℝ) ^ (-(2 : ℝ) / 3 - 1) := by
      rw [show (1 / 2 : ℝ) = (2 : ℝ) ^ (-1 : ℝ) by norm_num, ← Real.rpow_add (by norm_num)]
      ring_nf
    have hm_pow : (m : ℝ) * (m : ℝ) ^ (-(2 : ℝ) / 3) = (m : ℝ) ^ ((1 : ℝ) / 3) := by
      calc (m : ℝ) * (m : ℝ) ^ (-(2 : ℝ) / 3)
          = (m : ℝ) ^ (1 : ℝ) * (m : ℝ) ^ (-(2 : ℝ) / 3) := by rw [Real.rpow_one]
        _ = (m : ℝ) ^ ((1 : ℝ) + -(2 : ℝ) / 3) := (Real.rpow_add hm_pos _ _).symm
        _ = (m : ℝ) ^ ((1 : ℝ) / 3) := by norm_num
    calc (1 / 2 : ℝ) * (m : ℝ) * ((2 : ℝ) ^ (-(2 : ℝ) / 3) * (m : ℝ) ^ (-(2 : ℝ) / 3))
        = ((1 / 2 : ℝ) * (2 : ℝ) ^ (-(2 : ℝ) / 3)) * ((m : ℝ) * (m : ℝ) ^ (-(2 : ℝ) / 3)) := by ring
      _ = (2 : ℝ) ^ (-(2 : ℝ) / 3 - 1) * (m : ℝ) ^ ((1 : ℝ) / 3) := by rw [h2, hm_pow]
  calc (2 : ℝ) ^ (-(2 : ℝ) / 3 - 1) * (m : ℝ) ^ ((1 : ℝ) / 3)
      = (1 / 2 : ℝ) * (m : ℝ) * (((2 * m : ℝ) ^ ((1 : ℝ) / 3))⁻¹) ^ 2 := by
        rw [h2m_eq, hmul_eq]
    _ ≤ (1 / 2 : ℝ) * (m : ℝ) * (((m + 1 : ℝ) ^ ((1 : ℝ) / 3))⁻¹) ^ 2 := by
        gcongr

private lemma tendsto_delta_zero :
    Tendsto (fun m : ℕ ↦ ((m + 1 : ℝ) ^ ((1 : ℝ) / 3))⁻¹) atTop (𝓝 0) := by
  have h1 : Tendsto (fun m : ℕ ↦ ((m : ℝ) + (1 : ℝ)) ^ (-((1 : ℝ) / 3))) atTop (𝓝 0) := by
    change Tendsto ((fun x : ℝ ↦ x ^ (-((1 : ℝ) / 3))) ∘ fun m : ℕ ↦ (m : ℝ) + (1 : ℝ))
      atTop (𝓝 0)
    exact (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 3)).comp
      (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (1 : ℝ))))
  refine h1.congr fun m ↦ ?_
  rw [← Real.rpow_neg (by positivity)]

private lemma fold_taylor_error_bound {m : ℕ} {s : Finset ℕ} (hs : s.card = m) (hm : 1 ≤ m)
    (δ : ℝ) (hδ_pos : 0 < δ) (hδ_le : δ ≤ 1 / 256) (ω : ℕ → (ℝ × ℝ) × ℝ)
    (hSx : |(m : ℝ)⁻¹ * ∑ i ∈ s, counterexampleX i ω ^ 2 - 1| ≤ δ / 256)
    (hX : |(m : ℝ)⁻¹ * ∑ i ∈ s, counterexampleX i ω| ≤ 1 / 256)
    (hSy : |(m : ℝ)⁻¹ * ∑ i ∈ s, counterexampleY i ω ^ 2 - 1| ≤ δ / 256)
    (hSxy : |(m : ℝ)⁻¹ * ∑ i ∈ s, counterexampleX i ω * counterexampleY i ω - 1 / 2| ≤ δ / 256)
    (hY : |(m : ℝ)⁻¹ * ∑ i ∈ s, counterexampleY i ω| ≤ 1 / 256) :
    let u := (m : ℝ)⁻¹ * ∑ i ∈ s, (counterexampleX i ω - δ) ^ 2
    let v := (m : ℝ)⁻¹ * ∑ i ∈ s, (counterexampleY i ω - 0) ^ 2
    let w := (m : ℝ)⁻¹ * ∑ i ∈ s, (counterexampleX i ω - δ) * (counterexampleY i ω - 0)
    |(w / (Real.sqrt u * Real.sqrt v) - 1 / 2) -
      ((w - 1 / 2) - (1 / 4) * (u - 1) - (1 / 4) * (v - 1))| ≤ (1 / 32) * δ ^ 2 := by
  intro u v w
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  have hm_ne : (m : ℝ) ≠ 0 := hm_pos.ne'
  have hu_eq : u - 1 = ((m : ℝ)⁻¹ * ∑ i ∈ s, counterexampleX i ω ^ 2 - 1) -
      2 * δ * ((m : ℝ)⁻¹ * ∑ i ∈ s, counterexampleX i ω) + δ ^ 2 := by
    have hsum : ∑ i ∈ s, (counterexampleX i ω - δ) ^ 2 =
        ∑ i ∈ s, counterexampleX i ω ^ 2 - 2 * δ * ∑ i ∈ s, counterexampleX i ω +
        (m : ℝ) * δ ^ 2 := by
      calc ∑ i ∈ s, (counterexampleX i ω - δ) ^ 2
          = ∑ i ∈ s, (counterexampleX i ω ^ 2 - 2 * δ * counterexampleX i ω + δ ^ 2) :=
            Finset.sum_congr rfl fun i _ ↦ by ring
        _ = ∑ i ∈ s, counterexampleX i ω ^ 2 -
              2 * δ * ∑ i ∈ s, counterexampleX i ω + ∑ _i ∈ s, δ ^ 2 := by
            rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.mul_sum]
        _ = _ := by simp [hs, nsmul_eq_mul]
    dsimp only [u]; rw [hsum]; field_simp [hm_ne]; ring
  have hv_eq : v - 1 = (m : ℝ)⁻¹ * ∑ i ∈ s, counterexampleY i ω ^ 2 - 1 := by
    dsimp only [v]; simp
  have hw_eq : w - 1 / 2 =
      ((m : ℝ)⁻¹ * ∑ i ∈ s, counterexampleX i ω * counterexampleY i ω - 1 / 2) -
      δ * ((m : ℝ)⁻¹ * ∑ i ∈ s, counterexampleY i ω) := by
    have hsum : ∑ i ∈ s, (counterexampleX i ω - δ) * (counterexampleY i ω - 0) =
        ∑ i ∈ s, counterexampleX i ω * counterexampleY i ω -
        δ * ∑ i ∈ s, counterexampleY i ω := by
      calc ∑ i ∈ s, (counterexampleX i ω - δ) * (counterexampleY i ω - 0)
          = ∑ i ∈ s, (counterexampleX i ω * counterexampleY i ω - δ * counterexampleY i ω) :=
            Finset.sum_congr rfl fun i _ ↦ by ring
        _ = _ := by rw [Finset.sum_sub_distrib, Finset.mul_sum]
    dsimp only [w]; rw [hsum]; field_simp [hm_ne]; ring
  have hδ_sq_le : δ ^ 2 ≤ δ / 256 := by nlinarith
  have hu_abs : |u - 1| ≤ δ / 64 := by
    let a : ℝ := (m : ℝ)⁻¹ * ∑ i ∈ s, counterexampleX i ω ^ 2 - 1
    let b : ℝ := 2 * δ * ((m : ℝ)⁻¹ * ∑ i ∈ s, counterexampleX i ω)
    have hab : |a - b| ≤ |a| + |b| := abs_sub a b
    have h1 : |a - b + δ ^ 2| ≤ |a| + |b| + δ ^ 2 := by
      calc |a - b + δ ^ 2| ≤ |a - b| + |δ ^ 2| := abs_add_le (a - b) (δ ^ 2)
        _ = |a - b| + δ ^ 2 := by rw [abs_of_nonneg (sq_nonneg δ)]
        _ ≤ |a| + |b| + δ ^ 2 := by linarith
    have hb_abs : |b| = 2 * δ * |(m : ℝ)⁻¹ * ∑ i ∈ s, counterexampleX i ω| := by
      dsimp only [b]
      rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * δ)]
    have hu_eq' : u - 1 = a - b + δ ^ 2 := hu_eq
    rw [hu_eq']
    nlinarith [show |a| ≤ δ / 256 from hSx]
  have hv_abs : |v - 1| ≤ δ / 64 := by
    calc |v - 1| = |(m : ℝ)⁻¹ * ∑ i ∈ s, counterexampleY i ω ^ 2 - 1| := congrArg abs hv_eq
      _ ≤ δ / 64 := by linarith
  have hw_abs : |w - 1 / 2| ≤ δ / 64 := by
    have h1 : |((m : ℝ)⁻¹ * ∑ i ∈ s, counterexampleX i ω * counterexampleY i ω - 1 / 2) -
        δ * ((m : ℝ)⁻¹ * ∑ i ∈ s, counterexampleY i ω)| ≤
        |(m : ℝ)⁻¹ * ∑ i ∈ s, counterexampleX i ω * counterexampleY i ω - 1 / 2| +
          δ * |(m : ℝ)⁻¹ * ∑ i ∈ s, counterexampleY i ω| := by
      calc _ ≤ |(m : ℝ)⁻¹ * ∑ i ∈ s, counterexampleX i ω * counterexampleY i ω - 1 / 2| +
              |δ * ((m : ℝ)⁻¹ * ∑ i ∈ s, counterexampleY i ω)| := abs_sub _ _
        _ = _ := by rw [abs_mul, abs_of_pos hδ_pos]
    calc |w - 1 / 2|
        = |((m : ℝ)⁻¹ * ∑ i ∈ s, counterexampleX i ω * counterexampleY i ω - 1 / 2) -
            δ * ((m : ℝ)⁻¹ * ∑ i ∈ s, counterexampleY i ω)| := congrArg abs hw_eq
      _ ≤ δ / 64 := by nlinarith
  have htb := taylor_quad_bound (σx := 1) (σy := 1) (σxy := 1 / 2) (u := u) (v := v) (w := w)
    zero_lt_one zero_lt_one (by linarith) (by linarith) (by linarith)
  have hlin_id :
      (w / (Real.sqrt u * Real.sqrt v) - (1 / 2) / (1 * 1)) -
        ((1 * 1)⁻¹ * (w - 1 / 2) - (1 / 2) / (2 * 1 ^ 3 * 1) * (u - 1 ^ 2) -
          (1 / 2) / (2 * 1 * 1 ^ 3) * (v - 1 ^ 2)) =
      (w / (Real.sqrt u * Real.sqrt v) - 1 / 2) -
        ((w - 1 / 2) - (1 / 4) * (u - 1) - (1 / 4) * (v - 1)) := by ring
  rw [hlin_id] at htb
  have hsq_u : (u - 1) ^ 2 ≤ (δ / 64) ^ 2 := by
    rw [← sq_abs (u - 1)]
    exact pow_le_pow_left₀ (abs_nonneg _) hu_abs 2
  have hsq_v : (v - 1) ^ 2 ≤ (δ / 64) ^ 2 := by
    rw [← sq_abs (v - 1)]
    exact pow_le_pow_left₀ (abs_nonneg _) hv_abs 2
  have hsq_w : (w - 1 / 2) ^ 2 ≤ (δ / 64) ^ 2 := by
    rw [← sq_abs (w - 1 / 2)]
    exact pow_le_pow_left₀ (abs_nonneg _) hw_abs 2
  have hcoeff :
      (4 / ((1 : ℝ) ^ 3 * 1) + 4 / (1 * 1 ^ 3) +
        4 * (|(1 : ℝ) / 2| + 1) / (1 ^ 3 * 1 ^ 3) +
        6 * (|(1 : ℝ) / 2| + 1) / (1 ^ 5 * 1) +
        6 * (|(1 : ℝ) / 2| + 1) / (1 * 1 ^ 5)) = 32 := by
    rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    norm_num
  rw [hcoeff] at htb
  nlinarith [sq_nonneg δ]

private lemma efficientInfluenceFormula_eq {𝒵 : Type*} (ρ σx σy : ℝ) (mx my : 𝒵 → ℝ)
    (x y : ℝ) (z : 𝒵) :
    efficientInfluenceFormula ρ σx σy mx my x y z =
      -(2 : ℝ)⁻¹ *
        (ρ * ((x - mx z) / σx) ^ 2 - 2 * ((x - mx z) / σx) * ((y - my z) / σy) +
          ρ * ((y - my z) / σy) ^ 2) := rfl

private lemma scaled_remainder_decomp {m : ℕ} (hm : 1 ≤ m) (ω : ℕ → (ℝ × ℝ) × ℝ) :
    let δ := counterexampleGx1 m () 0
    let u₁ := (m : ℝ)⁻¹ * ∑ i ∈ Finset.range m, (counterexampleX i ω - δ) ^ 2
    let v₁ := (m : ℝ)⁻¹ * ∑ i ∈ Finset.range m, (counterexampleY i ω - 0) ^ 2
    let w₁ := (m : ℝ)⁻¹ * ∑ i ∈ Finset.range m,
      (counterexampleX i ω - δ) * (counterexampleY i ω - 0)
    let u₂ := (m : ℝ)⁻¹ * ∑ i ∈ Finset.Ico m (m + m), (counterexampleX i ω - δ) ^ 2
    let v₂ := (m : ℝ)⁻¹ * ∑ i ∈ Finset.Ico m (m + m), (counterexampleY i ω - 0) ^ 2
    let w₂ := (m : ℝ)⁻¹ * ∑ i ∈ Finset.Ico m (m + m),
      (counterexampleX i ω - δ) * (counterexampleY i ω - 0)
    let r₁ := (w₁ / (Real.sqrt u₁ * Real.sqrt v₁) - 1 / 2) -
      ((w₁ - 1 / 2) - (1 / 4) * (u₁ - 1) - (1 / 4) * (v₁ - 1))
    let r₂ := (w₂ / (Real.sqrt u₂ * Real.sqrt v₂) - 1 / 2) -
      ((w₂ - 1 / 2) - (1 / 4) * (u₂ - 1) - (1 / 4) * (v₂ - 1))
    Real.sqrt ((2 * m : ℕ) : ℝ) * counterexampleRemainder m ω =
      (m : ℝ) * r₁ + (m : ℝ) * r₂ - (1 / 2 : ℝ) * (m : ℝ) * δ ^ 2 +
        (m : ℝ) * δ * (((2 * m : ℕ) : ℝ)⁻¹ * ∑ i ∈ Finset.range (2 * m), counterexampleX i ω) -
        2 * (m : ℝ) * δ *
          (((2 * m : ℕ) : ℝ)⁻¹ * ∑ i ∈ Finset.range (2 * m), counterexampleY i ω) := by
  intro δ u₁ v₁ w₁ u₂ v₂ w₂ r₁ r₂
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  have hm_ne : (m : ℝ) ≠ 0 := hm_pos.ne'
  have h2m_nonneg : (0 : ℝ) ≤ ((2 * m : ℕ) : ℝ) := Nat.cast_nonneg _
  have h2m_ne : ((2 * m : ℕ) : ℝ) ≠ 0 := by positivity
  have hsqrt_sq : Real.sqrt ((2 * m : ℕ) : ℝ) * Real.sqrt ((2 * m : ℕ) : ℝ) =
      ((2 * m : ℕ) : ℝ) := Real.mul_self_sqrt h2m_nonneg
  have hsqrt_inv : Real.sqrt ((2 * m : ℕ) : ℝ) * (Real.sqrt ((2 * m : ℕ) : ℝ))⁻¹ = 1 :=
    mul_inv_cancel₀ (Real.sqrt_pos.mpr (by positivity)).ne'
  have hcf : rhoHatCrossFit m m counterexampleX counterexampleY counterexampleZ
      (fun _ z ↦ counterexampleGx1 m () z) (fun _ z ↦ counterexampleGy1 m () z)
      (fun _ z ↦ counterexampleGx1 m () z) (fun _ z ↦ counterexampleGy1 m () z) ω - 1 / 2 =
      ((w₁ / (Real.sqrt u₁ * Real.sqrt v₁) - 1 / 2) +
        (w₂ / (Real.sqrt u₂ * Real.sqrt v₂) - 1 / 2)) / 2 := by
    simp only [rhoHatCrossFit_apply, rhoHat1_apply, rhoHat2_apply, sigmaHatXY1_apply,
      sigmaHatX1Sq_apply, sigmaHatY1Sq_apply, sigmaHatXY2_apply, sigmaHatX2Sq_apply,
      sigmaHatY2Sq_apply, residX1_apply, residY1_apply, residX2_apply, residY2_apply,
      counterexampleGx1, counterexampleGy1, u₁, v₁, w₁, u₂, v₂, w₂, δ]
    ring
  have hlin1 : (w₁ - 1 / 2) - (1 / 4) * (u₁ - 1) - (1 / 4) * (v₁ - 1) =
      (m : ℝ)⁻¹ * ∑ i ∈ Finset.range m,
        efficientInfluenceFormula (1 / 2) 1 1 (fun _ ↦ 0) (fun _ ↦ 0)
          (counterexampleX i ω) (counterexampleY i ω) (counterexampleZ i ω) -
      (1 / 4 : ℝ) * δ ^ 2 +
      (1 / 2 : ℝ) * δ * ((m : ℝ)⁻¹ * ∑ i ∈ Finset.range m, counterexampleX i ω) -
      δ * ((m : ℝ)⁻¹ * ∑ i ∈ Finset.range m, counterexampleY i ω) := by
    have hsum_eif : ∑ i ∈ Finset.range m,
        efficientInfluenceFormula (1 / 2) 1 1 (fun _ ↦ 0) (fun _ ↦ 0)
          (counterexampleX i ω) (counterexampleY i ω) (counterexampleZ i ω) =
        ∑ i ∈ Finset.range m, counterexampleX i ω * counterexampleY i ω -
        (1 / 4 : ℝ) * ∑ i ∈ Finset.range m, counterexampleX i ω ^ 2 -
        (1 / 4 : ℝ) * ∑ i ∈ Finset.range m, counterexampleY i ω ^ 2 := by
      calc ∑ i ∈ Finset.range m,
              efficientInfluenceFormula (1 / 2) 1 1 (fun _ ↦ 0) (fun _ ↦ 0)
                (counterexampleX i ω) (counterexampleY i ω) (counterexampleZ i ω)
          = ∑ i ∈ Finset.range m, (counterexampleX i ω * counterexampleY i ω -
              (1 / 4 : ℝ) * counterexampleX i ω ^ 2 - (1 / 4 : ℝ) * counterexampleY i ω ^ 2) :=
            Finset.sum_congr rfl fun i _ ↦ by
              rw [efficientInfluenceFormula_eq]; ring
        _ = _ := by
            rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.mul_sum, Finset.mul_sum]
    have hsum_u : ∑ i ∈ Finset.range m, (counterexampleX i ω - δ) ^ 2 =
        ∑ i ∈ Finset.range m, counterexampleX i ω ^ 2 -
        2 * δ * ∑ i ∈ Finset.range m, counterexampleX i ω + (m : ℝ) * δ ^ 2 := by
      calc ∑ i ∈ Finset.range m, (counterexampleX i ω - δ) ^ 2
          = ∑ i ∈ Finset.range m, (counterexampleX i ω ^ 2 - 2 * δ * counterexampleX i ω + δ ^ 2) :=
            Finset.sum_congr rfl fun i _ ↦ by ring
        _ = ∑ i ∈ Finset.range m, counterexampleX i ω ^ 2 -
              2 * δ * ∑ i ∈ Finset.range m, counterexampleX i ω + ∑ _i ∈ Finset.range m, δ ^ 2 := by
            rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.mul_sum]
        _ = _ := by simp [nsmul_eq_mul]
    have hsum_w :
        ∑ i ∈ Finset.range m, (counterexampleX i ω - δ) * (counterexampleY i ω - 0) =
        ∑ i ∈ Finset.range m, counterexampleX i ω * counterexampleY i ω -
        δ * ∑ i ∈ Finset.range m, counterexampleY i ω := by
      calc ∑ i ∈ Finset.range m, (counterexampleX i ω - δ) * (counterexampleY i ω - 0)
          = ∑ i ∈ Finset.range m,
              (counterexampleX i ω * counterexampleY i ω - δ * counterexampleY i ω) :=
            Finset.sum_congr rfl fun i _ ↦ by ring
        _ = _ := by rw [Finset.sum_sub_distrib, Finset.mul_sum]
    dsimp only [u₁, v₁, w₁]
    rw [hsum_eif, hsum_u, hsum_w]
    simp only [sub_zero]
    field_simp [hm_ne]
    ring
  have hlin2 : (w₂ - 1 / 2) - (1 / 4) * (u₂ - 1) - (1 / 4) * (v₂ - 1) =
      (m : ℝ)⁻¹ * ∑ i ∈ Finset.Ico m (m + m),
        efficientInfluenceFormula (1 / 2) 1 1 (fun _ ↦ 0) (fun _ ↦ 0)
          (counterexampleX i ω) (counterexampleY i ω) (counterexampleZ i ω) -
      (1 / 4 : ℝ) * δ ^ 2 +
      (1 / 2 : ℝ) * δ * ((m : ℝ)⁻¹ * ∑ i ∈ Finset.Ico m (m + m), counterexampleX i ω) -
      δ * ((m : ℝ)⁻¹ * ∑ i ∈ Finset.Ico m (m + m), counterexampleY i ω) := by
    have hsum_eif : ∑ i ∈ Finset.Ico m (m + m),
        efficientInfluenceFormula (1 / 2) 1 1 (fun _ ↦ 0) (fun _ ↦ 0)
          (counterexampleX i ω) (counterexampleY i ω) (counterexampleZ i ω) =
        ∑ i ∈ Finset.Ico m (m + m), counterexampleX i ω * counterexampleY i ω -
        (1 / 4 : ℝ) * ∑ i ∈ Finset.Ico m (m + m), counterexampleX i ω ^ 2 -
        (1 / 4 : ℝ) * ∑ i ∈ Finset.Ico m (m + m), counterexampleY i ω ^ 2 := by
      calc ∑ i ∈ Finset.Ico m (m + m),
              efficientInfluenceFormula (1 / 2) 1 1 (fun _ ↦ 0) (fun _ ↦ 0)
                (counterexampleX i ω) (counterexampleY i ω) (counterexampleZ i ω)
          = ∑ i ∈ Finset.Ico m (m + m), (counterexampleX i ω * counterexampleY i ω -
              (1 / 4 : ℝ) * counterexampleX i ω ^ 2 - (1 / 4 : ℝ) * counterexampleY i ω ^ 2) :=
            Finset.sum_congr rfl fun i _ ↦ by
              rw [efficientInfluenceFormula_eq]; ring
        _ = _ := by
            rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.mul_sum, Finset.mul_sum]
    have hsum_u : ∑ i ∈ Finset.Ico m (m + m), (counterexampleX i ω - δ) ^ 2 =
        ∑ i ∈ Finset.Ico m (m + m), counterexampleX i ω ^ 2 -
        2 * δ * ∑ i ∈ Finset.Ico m (m + m), counterexampleX i ω + (m : ℝ) * δ ^ 2 := by
      calc ∑ i ∈ Finset.Ico m (m + m), (counterexampleX i ω - δ) ^ 2
          = ∑ i ∈ Finset.Ico m (m + m),
              (counterexampleX i ω ^ 2 - 2 * δ * counterexampleX i ω + δ ^ 2) :=
            Finset.sum_congr rfl fun i _ ↦ by ring
        _ = ∑ i ∈ Finset.Ico m (m + m), counterexampleX i ω ^ 2 -
              2 * δ * ∑ i ∈ Finset.Ico m (m + m), counterexampleX i ω +
              ∑ _i ∈ Finset.Ico m (m + m), δ ^ 2 := by
            rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.mul_sum]
        _ = _ := by simp [nsmul_eq_mul]
    have hsum_w : ∑ i ∈ Finset.Ico m (m + m),
        (counterexampleX i ω - δ) * (counterexampleY i ω - 0) =
        ∑ i ∈ Finset.Ico m (m + m), counterexampleX i ω * counterexampleY i ω -
        δ * ∑ i ∈ Finset.Ico m (m + m), counterexampleY i ω := by
      calc ∑ i ∈ Finset.Ico m (m + m), (counterexampleX i ω - δ) * (counterexampleY i ω - 0)
          = ∑ i ∈ Finset.Ico m (m + m),
              (counterexampleX i ω * counterexampleY i ω - δ * counterexampleY i ω) :=
            Finset.sum_congr rfl fun i _ ↦ by ring
        _ = _ := by rw [Finset.sum_sub_distrib, Finset.mul_sum]
    dsimp only [u₂, v₂, w₂]
    rw [hsum_eif, hsum_u, hsum_w]
    simp only [sub_zero]
    field_simp [hm_ne]
    ring
  have hsplit_eif : ∑ i ∈ Finset.range (2 * m),
      efficientInfluenceFormula (1 / 2) 1 1 (fun _ ↦ 0) (fun _ ↦ 0)
        (counterexampleX i ω) (counterexampleY i ω) (counterexampleZ i ω) =
      (∑ i ∈ Finset.range m, efficientInfluenceFormula (1 / 2) 1 1 (fun _ ↦ 0) (fun _ ↦ 0)
        (counterexampleX i ω) (counterexampleY i ω) (counterexampleZ i ω)) +
      (∑ i ∈ Finset.Ico m (m + m), efficientInfluenceFormula (1 / 2) 1 1 (fun _ ↦ 0) (fun _ ↦ 0)
        (counterexampleX i ω) (counterexampleY i ω) (counterexampleZ i ω)) := by
    rw [two_mul, Finset.sum_range_add_sum_Ico _ (Nat.le_add_right m m)]
  have hsplit_X : ∑ i ∈ Finset.range (2 * m), counterexampleX i ω =
      (∑ i ∈ Finset.range m, counterexampleX i ω) +
      (∑ i ∈ Finset.Ico m (m + m), counterexampleX i ω) := by
    rw [two_mul, Finset.sum_range_add_sum_Ico _ (Nat.le_add_right m m)]
  have hsplit_Y : ∑ i ∈ Finset.range (2 * m), counterexampleY i ω =
      (∑ i ∈ Finset.range m, counterexampleY i ω) +
      (∑ i ∈ Finset.Ico m (m + m), counterexampleY i ω) := by
    rw [two_mul, Finset.sum_range_add_sum_Ico _ (Nat.le_add_right m m)]
  have hw1_id : w₁ / (Real.sqrt u₁ * Real.sqrt v₁) - 1 / 2 =
      r₁ + ((w₁ - 1 / 2) - (1 / 4) * (u₁ - 1) - (1 / 4) * (v₁ - 1)) := by dsimp only [r₁]; ring
  have hw2_id : w₂ / (Real.sqrt u₂ * Real.sqrt v₂) - 1 / 2 =
      r₂ + ((w₂ - 1 / 2) - (1 / 4) * (u₂ - 1) - (1 / 4) * (v₂ - 1)) := by dsimp only [r₂]; ring
  dsimp only [counterexampleRemainder]
  rw [hcf, hw1_id, hw2_id, hlin1, hlin2, hsplit_eif, hsplit_X, hsplit_Y]
  have h2m_cast : ((2 * m : ℕ) : ℝ) = 2 * (m : ℝ) := by push_cast; ring
  let s₁ : ℝ := ∑ i ∈ Finset.range m,
    efficientInfluenceFormula (1 / 2) 1 1 (fun _ ↦ 0) (fun _ ↦ 0)
      (counterexampleX i ω) (counterexampleY i ω) (counterexampleZ i ω)
  let s₂ : ℝ := ∑ i ∈ Finset.Ico m (m + m),
    efficientInfluenceFormula (1 / 2) 1 1 (fun _ ↦ 0) (fun _ ↦ 0)
      (counterexampleX i ω) (counterexampleY i ω) (counterexampleZ i ω)
  let sx₁ : ℝ := ∑ i ∈ Finset.range m, counterexampleX i ω
  let sx₂ : ℝ := ∑ i ∈ Finset.Ico m (m + m), counterexampleX i ω
  let sy₁ : ℝ := ∑ i ∈ Finset.range m, counterexampleY i ω
  let sy₂ : ℝ := ∑ i ∈ Finset.Ico m (m + m), counterexampleY i ω
  change Real.sqrt ((2 * m : ℕ) : ℝ) *
      (Real.sqrt ((2 * m : ℕ) : ℝ) *
        ((r₁ + ((m : ℝ)⁻¹ * s₁ - (1 / 4 : ℝ) * δ ^ 2 +
          (1 / 2 : ℝ) * δ * ((m : ℝ)⁻¹ * sx₁) - δ * ((m : ℝ)⁻¹ * sy₁)) +
        (r₂ + ((m : ℝ)⁻¹ * s₂ - (1 / 4 : ℝ) * δ ^ 2 +
          (1 / 2 : ℝ) * δ * ((m : ℝ)⁻¹ * sx₂) - δ * ((m : ℝ)⁻¹ * sy₂)))) / 2) -
        (Real.sqrt ((2 * m : ℕ) : ℝ))⁻¹ * (s₁ + s₂)) =
    (m : ℝ) * r₁ + (m : ℝ) * r₂ - (1 / 2 : ℝ) * (m : ℝ) * δ ^ 2 +
      (m : ℝ) * δ * (((2 * m : ℕ) : ℝ)⁻¹ * (sx₁ + sx₂)) -
      2 * (m : ℝ) * δ * (((2 * m : ℕ) : ℝ)⁻¹ * (sy₁ + sy₂))
  calc Real.sqrt ((2 * m : ℕ) : ℝ) *
          (Real.sqrt ((2 * m : ℕ) : ℝ) *
            ((r₁ + ((m : ℝ)⁻¹ * s₁ - (1 / 4 : ℝ) * δ ^ 2 +
              (1 / 2 : ℝ) * δ * ((m : ℝ)⁻¹ * sx₁) - δ * ((m : ℝ)⁻¹ * sy₁)) +
            (r₂ + ((m : ℝ)⁻¹ * s₂ - (1 / 4 : ℝ) * δ ^ 2 +
              (1 / 2 : ℝ) * δ * ((m : ℝ)⁻¹ * sx₂) - δ * ((m : ℝ)⁻¹ * sy₂)))) / 2) -
            (Real.sqrt ((2 * m : ℕ) : ℝ))⁻¹ * (s₁ + s₂))
      = (Real.sqrt ((2 * m : ℕ) : ℝ) * Real.sqrt ((2 * m : ℕ) : ℝ)) *
          ((r₁ + ((m : ℝ)⁻¹ * s₁ - (1 / 4 : ℝ) * δ ^ 2 +
            (1 / 2 : ℝ) * δ * ((m : ℝ)⁻¹ * sx₁) - δ * ((m : ℝ)⁻¹ * sy₁)) +
          (r₂ + ((m : ℝ)⁻¹ * s₂ - (1 / 4 : ℝ) * δ ^ 2 +
            (1 / 2 : ℝ) * δ * ((m : ℝ)⁻¹ * sx₂) - δ * ((m : ℝ)⁻¹ * sy₂)))) / 2) -
          (Real.sqrt ((2 * m : ℕ) : ℝ) * (Real.sqrt ((2 * m : ℕ) : ℝ))⁻¹) * (s₁ + s₂) := by ring
    _ = ((2 * m : ℕ) : ℝ) *
          ((r₁ + ((m : ℝ)⁻¹ * s₁ - (1 / 4 : ℝ) * δ ^ 2 +
            (1 / 2 : ℝ) * δ * ((m : ℝ)⁻¹ * sx₁) - δ * ((m : ℝ)⁻¹ * sy₁)) +
          (r₂ + ((m : ℝ)⁻¹ * s₂ - (1 / 4 : ℝ) * δ ^ 2 +
            (1 / 2 : ℝ) * δ * ((m : ℝ)⁻¹ * sx₂) - δ * ((m : ℝ)⁻¹ * sy₂)))) / 2) -
          1 * (s₁ + s₂) := by
        rw [hsqrt_sq, hsqrt_inv]
    _ = _ := by
        rw [h2m_cast]
        field_simp [hm_ne, h2m_ne]
        ring

private lemma measurable_counterexampleRemainder (m : ℕ) :
    Measurable (counterexampleRemainder m) := by
  have hX (i : ℕ) : Measurable (counterexampleX i) :=
    measurable_fst.comp (measurable_fst.comp (measurable_pi_apply i))
  have hY (i : ℕ) : Measurable (counterexampleY i) :=
    measurable_snd.comp (measurable_fst.comp (measurable_pi_apply i))
  have hr1 : Measurable (rhoHat1 m m counterexampleX counterexampleY counterexampleZ
      (fun _ z ↦ counterexampleGx1 m () z) (fun _ z ↦ counterexampleGy1 m () z)) := by
    refine Measurable.div ?_ (Measurable.mul ?_ ?_)
    · exact measurable_const.mul (Finset.measurable_sum _ fun i _ ↦
        ((hX i).sub measurable_const).mul ((hY i).sub measurable_const))
    · exact (measurable_const.mul (Finset.measurable_sum _ fun i _ ↦
        ((hX i).sub measurable_const).pow_const 2)).sqrt
    · exact (measurable_const.mul (Finset.measurable_sum _ fun i _ ↦
        ((hY i).sub measurable_const).pow_const 2)).sqrt
  have hr2 : Measurable (rhoHat2 m m counterexampleX counterexampleY counterexampleZ
      (fun _ z ↦ counterexampleGx1 m () z) (fun _ z ↦ counterexampleGy1 m () z)) := by
    refine Measurable.div ?_ (Measurable.mul ?_ ?_)
    · exact measurable_const.mul (Finset.measurable_sum _ fun i _ ↦
        ((hX i).sub measurable_const).mul ((hY i).sub measurable_const))
    · exact (measurable_const.mul (Finset.measurable_sum _ fun i _ ↦
        ((hX i).sub measurable_const).pow_const 2)).sqrt
    · exact (measurable_const.mul (Finset.measurable_sum _ fun i _ ↦
        ((hY i).sub measurable_const).pow_const 2)).sqrt
  have heif : Measurable (fun ω ↦ ∑ i ∈ Finset.range (2 * m),
      efficientInfluenceFormula (1 / 2) 1 1 (fun _ ↦ 0) (fun _ ↦ 0)
        (counterexampleX i ω) (counterexampleY i ω) (counterexampleZ i ω)) := by
    refine Finset.measurable_sum _ fun i _ ↦ ?_
    simp_rw [efficientInfluenceFormula_eq]
    exact measurable_const.mul
      (((measurable_const.mul (((hX i).sub measurable_const).div_const _ |>.pow_const 2)).sub
        ((measurable_const.mul (((hX i).sub measurable_const).div_const _)).mul
          (((hY i).sub measurable_const).div_const _))).add
        (measurable_const.mul (((hY i).sub measurable_const).div_const _ |>.pow_const 2)))
  exact (measurable_const.mul (((hr1.add hr2).div_const 2).sub measurable_const)).sub
    (measurable_const.mul heif)

/-- Counterexample showing that the $O_p(n^{-1/2})$ remainder order claimed in Theorem 1
\eqref{eq:rho-if} does not hold under the $o_p(n_1^{-1/4})$ nuisance convergence rate
\eqref{eq:rate-cond-1} alone: with $X_i, Y_i$ standard bivariate normal ($\rho = 1/2$),
$m_x = m_y = 0$, and deterministic estimators $\hat m_{xk}(z) = (m + 1)^{-1/3}$, $\hat m_{yk} = 0$,
the rate assumption \eqref{eq:rate-cond-1} holds ($m^{1/4}(m+1)^{-1/3} \to 0$), yet
$(2m)^{1/2} |R_m| \xrightarrow{P} \infty$ because the squared nuisance bias
$-\frac{1}{2} m (m + 1)^{-2/3} \sim -\frac{1}{2} m^{1/3}$ dominates the $O_p(m^{1/6})$ stochastic
fluctuations. -/
theorem erratum_remainder_order_counterexample :
    (∀ δ > 0, Tendsto (fun m : ℕ ↦ counterexampleMeasure.real
      (Set.ofPred fun _ ↦ δ ≤ (m : ℝ) ^ ((1 : ℝ) / 4) *
        Real.sqrt (∫ z, (counterexampleGx1 m () z - 0) ^ 2 ∂(gaussianReal 0 1))))
      atTop (𝓝 0)) ∧
    (∀ C > 0, Tendsto (fun m : ℕ ↦ counterexampleMeasure.real
      {ω | C ≤ Real.sqrt ((2 * m : ℕ) : ℝ) * |counterexampleRemainder m ω|})
      atTop (𝓝 1)) := by
  refine ⟨?_, ?_⟩
  · intro δ hδ
    have hlim : Tendsto (fun m : ℕ ↦ (m : ℝ) ^ ((1 : ℝ) / 4) * ((m + 1 : ℝ) ^ ((1 : ℝ) / 3))⁻¹)
        atTop (𝓝 0) := by
      have h1 : Tendsto (fun m : ℕ ↦ ((m : ℝ) + (1 : ℝ)) ^ (-((1 : ℝ) / 12))) atTop (𝓝 0) := by
        change Tendsto ((fun x : ℝ ↦ x ^ (-((1 : ℝ) / 12))) ∘ fun m : ℕ ↦ (m : ℝ) + (1 : ℝ))
          atTop (𝓝 0)
        exact (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 12)).comp
          (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (1 : ℝ))))
      refine squeeze_zero (fun m ↦ by positivity) (fun m ↦ ?_) h1
      rcases eq_or_ne m 0 with rfl | hm
      · simp
      · have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm)
        have hle : (m : ℝ) ^ ((1 : ℝ) / 4) ≤ (m + 1 : ℝ) ^ ((1 : ℝ) / 4) :=
          Real.rpow_le_rpow hm_pos.le (by linarith) (by norm_num)
        calc (m : ℝ) ^ ((1 : ℝ) / 4) * ((m + 1 : ℝ) ^ ((1 : ℝ) / 3))⁻¹
            ≤ (m + 1 : ℝ) ^ ((1 : ℝ) / 4) * ((m + 1 : ℝ) ^ ((1 : ℝ) / 3))⁻¹ := by
              gcongr
          _ = (m + 1 : ℝ) ^ ((1 : ℝ) / 4) * (m + 1 : ℝ) ^ (-(1 : ℝ) / 3) := by
              rw [← Real.rpow_neg (by positivity)]; ring_nf
          _ = ((m : ℝ) + (1 : ℝ)) ^ (-((1 : ℝ) / 12)) := by
              rw [← Real.rpow_add (by positivity)]; norm_num
    have hev : ∀ᶠ m : ℕ in atTop,
        counterexampleMeasure.real (Set.ofPred fun _ ↦ δ ≤ (m : ℝ) ^ ((1 : ℝ) / 4) *
          Real.sqrt (∫ z, (counterexampleGx1 m () z - 0) ^ 2 ∂(gaussianReal 0 1))) = 0 := by
      filter_upwards [hlim.eventually (gt_mem_nhds (show (0 : ℝ) < δ from hδ))] with m hm
      have hint : Real.sqrt (∫ z, (counterexampleGx1 m () z - 0) ^ 2 ∂(gaussianReal 0 1)) =
          ((m + 1 : ℝ) ^ ((1 : ℝ) / 3))⁻¹ := by
        simp only [counterexampleGx1, sub_zero, integral_const, probReal_univ, one_smul]
        exact Real.sqrt_sq (by positivity)
      have hemp : (Set.ofPred fun _ : ℕ → (ℝ × ℝ) × ℝ ↦ δ ≤ (m : ℝ) ^ ((1 : ℝ) / 4) *
          Real.sqrt (∫ z, (counterexampleGx1 m () z - 0) ^ 2 ∂(gaussianReal 0 1))) = ∅ := by
        ext ω
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le]
        rw [hint]
        exact hm
      rw [hemp, measureReal_empty]
    exact tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm)
  · intro C hC
    have hcomp_lim : Tendsto (fun m : ℕ ↦ counterexampleMeasure.real
        {ω | Real.sqrt ((2 * m : ℕ) : ℝ) * |counterexampleRemainder m ω| < C})
        atTop (𝓝 0) := by
      let B : ℕ → ℝ := fun m ↦ (1 / 2 : ℝ) * (m : ℝ) * (((m + 1 : ℝ) ^ ((1 : ℝ) / 3))⁻¹) ^ 2
      have hB_lim : Tendsto B atTop atTop := tendsto_bias_seq_atTop
      have hB_inv : Tendsto (fun m ↦ (B m)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp hB_lim
      have hm_inv : Tendsto (fun m : ℕ ↦ (m : ℝ)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
      let U : ℕ → ℝ := fun m ↦
        ((3 / 2) * 256 ^ 2 + (3 / 2) * 256 ^ 2 + (3 / 4) * 256 ^ 2 +
          (3 / 2) * 256 ^ 2 + (3 / 2) * 256 ^ 2 + (3 / 4) * 256 ^ 2 + 64 + 256) * (B m)⁻¹ +
        (4 * 256 ^ 2) * (m : ℝ)⁻¹
      have hU_lim : Tendsto U atTop (𝓝 0) := by
        have h1 := hB_inv.const_mul
          ((3 / 2) * 256 ^ 2 + (3 / 2) * 256 ^ 2 + (3 / 4) * 256 ^ 2 +
            (3 / 2) * 256 ^ 2 + (3 / 2) * 256 ^ 2 + (3 / 4) * 256 ^ 2 + 64 + 256 : ℝ)
        have h2 := hm_inv.const_mul (4 * 256 ^ 2 : ℝ)
        simpa [U] using h1.add h2
      have h256 : (0 : ℝ) < (1 : ℝ) / 256 := by norm_num
      refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_ hU_lim
      filter_upwards [eventually_ge_atTop (1 : ℕ),
        tendsto_delta_zero.eventually_le_const h256,
        hB_lim.eventually (eventually_ge_atTop (4 * C))] with m hm hδ_le hB_ge
      set δ : ℝ := ((m + 1 : ℝ) ^ ((1 : ℝ) / 3))⁻¹
      have hδ_pos : 0 < δ := by positivity
      have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
      have hm_ne : (m : ℝ) ≠ 0 := hm_pos.ne'
      have hB_pos : 0 < B m := by dsimp only [B]; positivity
      have hs1_ne : (Finset.range m).Nonempty := Finset.nonempty_range_iff.mpr (by omega)
      have hs2_ne : (Finset.Ico m (m + m)).Nonempty :=
        Finset.nonempty_Ico.mpr (by omega)
      have hs12_ne : (Finset.range (2 * m)).Nonempty :=
        Finset.nonempty_range_iff.mpr (by omega)
      have hico_card : (Finset.Ico m (m + m)).card = m := by
        rw [Nat.card_Ico]; omega
      let E₁ := {ω | δ / 256 ≤ |(m : ℝ)⁻¹ * ∑ i ∈ Finset.range m, counterexampleX i ω ^ 2 - 1|}
      let E₂ := {ω | 1 / 256 ≤ |(m : ℝ)⁻¹ * ∑ i ∈ Finset.range m, counterexampleX i ω - 0|}
      let E₃ := {ω | δ / 256 ≤ |(m : ℝ)⁻¹ * ∑ i ∈ Finset.range m, counterexampleY i ω ^ 2 - 1|}
      let E₄ := {ω | δ / 256 ≤
        |(m : ℝ)⁻¹ * ∑ i ∈ Finset.range m, counterexampleX i ω * counterexampleY i ω - 1 / 2|}
      let E₅ := {ω | 1 / 256 ≤ |(m : ℝ)⁻¹ * ∑ i ∈ Finset.range m, counterexampleY i ω - 0|}
      let E₆ := {ω | δ / 256 ≤
        |(m : ℝ)⁻¹ * ∑ i ∈ Finset.Ico m (m + m), counterexampleX i ω ^ 2 - 1|}
      let E₇ := {ω | 1 / 256 ≤
        |(m : ℝ)⁻¹ * ∑ i ∈ Finset.Ico m (m + m), counterexampleX i ω - 0|}
      let E₈ := {ω | δ / 256 ≤
        |(m : ℝ)⁻¹ * ∑ i ∈ Finset.Ico m (m + m), counterexampleY i ω ^ 2 - 1|}
      let E₉ := {ω | δ / 256 ≤
        |(m : ℝ)⁻¹ * ∑ i ∈ Finset.Ico m (m + m), counterexampleX i ω * counterexampleY i ω - 1 / 2|}
      let E₁₀ := {ω | 1 / 256 ≤
        |(m : ℝ)⁻¹ * ∑ i ∈ Finset.Ico m (m + m), counterexampleY i ω - 0|}
      let E₁₁ := {ω | δ / 16 ≤
        |((2 * m : ℕ) : ℝ)⁻¹ * ∑ i ∈ Finset.range (2 * m), counterexampleX i ω - 0|}
      let E₁₂ := {ω | δ / 32 ≤
        |((2 * m : ℕ) : ℝ)⁻¹ * ∑ i ∈ Finset.range (2 * m), counterexampleY i ω - 0|}
      have hsub : {ω | Real.sqrt ((2 * m : ℕ) : ℝ) * |counterexampleRemainder m ω| < C} ⊆
          E₁ ∪ E₂ ∪ E₃ ∪ E₄ ∪ E₅ ∪ E₆ ∪ E₇ ∪ E₈ ∪ E₉ ∪ E₁₀ ∪ E₁₁ ∪ E₁₂ := by
        intro ω hω
        by_contra hnot
        simp only [mem_union, not_or] at hnot
        rcases hnot with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩, h12⟩
        dsimp only [E₁, E₂, E₃, E₄, E₅, E₆, E₇, E₈, E₉, E₁₀, E₁₁, E₁₂,
          Set.mem_ofPred_eq] at h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12
        rw [not_le] at h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12
        rw [sub_zero] at h2 h5 h7 h10 h11 h12
        have hb1 := fold_taylor_error_bound (Finset.card_range m) hm δ hδ_pos hδ_le ω
          h1.le h2.le h3.le h4.le h5.le
        have hb2 := fold_taylor_error_bound hico_card hm δ hδ_pos hδ_le ω
          h6.le h7.le h8.le h9.le h10.le
        have hdecomp := scaled_remainder_decomp hm ω
        set r₁ := (((m : ℝ)⁻¹ * ∑ i ∈ Finset.range m,
            (counterexampleX i ω - δ) * (counterexampleY i ω - 0)) /
          (Real.sqrt ((m : ℝ)⁻¹ * ∑ i ∈ Finset.range m, (counterexampleX i ω - δ) ^ 2) *
            Real.sqrt ((m : ℝ)⁻¹ * ∑ i ∈ Finset.range m, (counterexampleY i ω - 0) ^ 2)) - 1 / 2) -
          ((((m : ℝ)⁻¹ * ∑ i ∈ Finset.range m,
            (counterexampleX i ω - δ) * (counterexampleY i ω - 0)) - 1 / 2) -
            (1 / 4) * (((m : ℝ)⁻¹ * ∑ i ∈ Finset.range m, (counterexampleX i ω - δ) ^ 2) - 1) -
            (1 / 4) * (((m : ℝ)⁻¹ * ∑ i ∈ Finset.range m, (counterexampleY i ω - 0) ^ 2) - 1))
        set r₂ := (((m : ℝ)⁻¹ * ∑ i ∈ Finset.Ico m (m + m),
            (counterexampleX i ω - δ) * (counterexampleY i ω - 0)) /
          (Real.sqrt ((m : ℝ)⁻¹ * ∑ i ∈ Finset.Ico m (m + m), (counterexampleX i ω - δ) ^ 2) *
            Real.sqrt ((m : ℝ)⁻¹ * ∑ i ∈ Finset.Ico m (m + m), (counterexampleY i ω - 0) ^ 2)) -
            1 / 2) -
          ((((m : ℝ)⁻¹ * ∑ i ∈ Finset.Ico m (m + m),
            (counterexampleX i ω - δ) * (counterexampleY i ω - 0)) - 1 / 2) -
            (1 / 4) *
              (((m : ℝ)⁻¹ * ∑ i ∈ Finset.Ico m (m + m), (counterexampleX i ω - δ) ^ 2) - 1) -
            (1 / 4) * (((m : ℝ)⁻¹ * ∑ i ∈ Finset.Ico m (m + m), (counterexampleY i ω - 0) ^ 2) - 1))
        have hr1_le : |(m : ℝ) * r₁| ≤ (1 / 16) * B m := by
          rw [abs_mul, abs_of_pos hm_pos]
          have : (m : ℝ) * |r₁| ≤ (m : ℝ) * ((1 / 32) * δ ^ 2) :=
            mul_le_mul_of_nonneg_left hb1 hm_pos.le
          dsimp only [B, δ] at this ⊢; linarith
        have hr2_le : |(m : ℝ) * r₂| ≤ (1 / 16) * B m := by
          rw [abs_mul, abs_of_pos hm_pos]
          have : (m : ℝ) * |r₂| ≤ (m : ℝ) * ((1 / 32) * δ ^ 2) :=
            mul_le_mul_of_nonneg_left hb2 hm_pos.le
          dsimp only [B, δ] at this ⊢; linarith
        have hx2m_le : |(m : ℝ) * δ *
            (((2 * m : ℕ) : ℝ)⁻¹ * ∑ i ∈ Finset.range (2 * m), counterexampleX i ω)| ≤
            (1 / 8) * B m := by
          rw [abs_mul, abs_of_pos (mul_pos hm_pos hδ_pos)]
          have : (m : ℝ) * δ *
              |((2 * m : ℕ) : ℝ)⁻¹ * ∑ i ∈ Finset.range (2 * m), counterexampleX i ω| ≤
              (m : ℝ) * δ * (δ / 16) :=
            mul_le_mul_of_nonneg_left h11.le (mul_pos hm_pos hδ_pos).le
          dsimp only [B, δ] at this ⊢; linarith
        have hy2m_le : |2 * (m : ℝ) * δ *
            (((2 * m : ℕ) : ℝ)⁻¹ * ∑ i ∈ Finset.range (2 * m), counterexampleY i ω)| ≤
            (1 / 8) * B m := by
          rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * (m : ℝ) * δ)]
          have : 2 * (m : ℝ) * δ *
              |((2 * m : ℕ) : ℝ)⁻¹ * ∑ i ∈ Finset.range (2 * m), counterexampleY i ω| ≤
              2 * (m : ℝ) * δ * (δ / 32) :=
            mul_le_mul_of_nonneg_left h12.le (by positivity)
          dsimp only [B, δ] at this ⊢; linarith
        have htot_err : |(m : ℝ) * r₁ + (m : ℝ) * r₂ +
            (m : ℝ) * δ *
              (((2 * m : ℕ) : ℝ)⁻¹ * ∑ i ∈ Finset.range (2 * m), counterexampleX i ω) -
            2 * (m : ℝ) * δ *
              (((2 * m : ℕ) : ℝ)⁻¹ * ∑ i ∈ Finset.range (2 * m), counterexampleY i ω)| ≤
            (1 / 2) * B m := by
          have h12 := abs_add_le ((m : ℝ) * r₁) ((m : ℝ) * r₂)
          have h123 := abs_add_le ((m : ℝ) * r₁ + (m : ℝ) * r₂)
            ((m : ℝ) * δ *
              (((2 * m : ℕ) : ℝ)⁻¹ * ∑ i ∈ Finset.range (2 * m), counterexampleX i ω))
          have h1234 := abs_sub
            ((m : ℝ) * r₁ + (m : ℝ) * r₂ +
              (m : ℝ) * δ *
                (((2 * m : ℕ) : ℝ)⁻¹ * ∑ i ∈ Finset.range (2 * m), counterexampleX i ω))
            (2 * (m : ℝ) * δ *
              (((2 * m : ℕ) : ℝ)⁻¹ * ∑ i ∈ Finset.range (2 * m), counterexampleY i ω))
          linarith
        have hprod_abs : Real.sqrt ((2 * m : ℕ) : ℝ) * |counterexampleRemainder m ω| =
            |Real.sqrt ((2 * m : ℕ) : ℝ) * counterexampleRemainder m ω| := by
          rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
        have hrew : Real.sqrt ((2 * m : ℕ) : ℝ) * counterexampleRemainder m ω =
            ((m : ℝ) * r₁ + (m : ℝ) * r₂ +
              (m : ℝ) * δ *
                (((2 * m : ℕ) : ℝ)⁻¹ * ∑ i ∈ Finset.range (2 * m), counterexampleX i ω) -
              2 * (m : ℝ) * δ *
                (((2 * m : ℕ) : ℝ)⁻¹ * ∑ i ∈ Finset.range (2 * m), counterexampleY i ω)) -
            B m := by
          dsimp only [counterexampleGx1, B, δ, r₁, r₂] at hdecomp ⊢
          linarith
        have hlb : (1 / 2) * B m ≤ Real.sqrt ((2 * m : ℕ) : ℝ) * |counterexampleRemainder m ω| := by
          rw [hprod_abs, hrew]
          have hrev := abs_sub_abs_le_abs_sub (B m)
            ((m : ℝ) * r₁ + (m : ℝ) * r₂ +
              (m : ℝ) * δ *
                (((2 * m : ℕ) : ℝ)⁻¹ * ∑ i ∈ Finset.range (2 * m), counterexampleX i ω) -
              2 * (m : ℝ) * δ *
                (((2 * m : ℕ) : ℝ)⁻¹ * ∑ i ∈ Finset.range (2 * m), counterexampleY i ω))
          rw [abs_of_pos hB_pos, abs_sub_comm (B m)] at hrev
          linarith
        simp only [Set.mem_ofPred_eq] at hω
        linarith
      have hcard_ico : ((Finset.Ico m (m + m)).card : ℝ) = m := by
        rw [hico_card]
      have hcard_2m : ((Finset.range (2 * m)).card : ℝ) = ((2 * m : ℕ) : ℝ) := by
        rw [Finset.card_range]
      have hE1 : counterexampleMeasure.real E₁ ≤ (3 / 2) * 256 ^ 2 * (B m)⁻¹ := by
        have h := chebyshev_counterexample_X_sq hs1_ne (by positivity : 0 < δ / 256)
        rw [Finset.card_range] at h
        refine h.trans_eq ?_
        dsimp only [B, δ]; field_simp [hm_ne, hδ_pos.ne']
      have hE2 : counterexampleMeasure.real E₂ ≤ 256 ^ 2 * (m : ℝ)⁻¹ := by
        have h := chebyshev_counterexample_X hs1_ne (by norm_num : (0 : ℝ) < 1 / 256)
        rw [Finset.card_range] at h
        refine h.trans_eq ?_
        field_simp [hm_ne]
      have hE3 : counterexampleMeasure.real E₃ ≤ (3 / 2) * 256 ^ 2 * (B m)⁻¹ := by
        have h := chebyshev_counterexample_Y_sq hs1_ne (by positivity : 0 < δ / 256)
        rw [Finset.card_range] at h
        refine h.trans_eq ?_
        dsimp only [B, δ]; field_simp [hm_ne, hδ_pos.ne']
      have hE4 : counterexampleMeasure.real E₄ ≤ (3 / 4) * 256 ^ 2 * (B m)⁻¹ := by
        have h := chebyshev_counterexample_XY hs1_ne (by positivity : 0 < δ / 256)
        rw [Finset.card_range] at h
        refine h.trans_eq ?_
        dsimp only [B, δ]; field_simp [hm_ne, hδ_pos.ne']; ring
      have hE5 : counterexampleMeasure.real E₅ ≤ 256 ^ 2 * (m : ℝ)⁻¹ := by
        have h := chebyshev_counterexample_Y hs1_ne (by norm_num : (0 : ℝ) < 1 / 256)
        rw [Finset.card_range] at h
        refine h.trans_eq ?_
        field_simp [hm_ne]
      have hE6 : counterexampleMeasure.real E₆ ≤ (3 / 2) * 256 ^ 2 * (B m)⁻¹ := by
        have h := chebyshev_counterexample_X_sq hs2_ne (by positivity : 0 < δ / 256)
        rw [hcard_ico] at h
        refine h.trans_eq ?_
        dsimp only [B, δ]; field_simp [hm_ne, hδ_pos.ne']
      have hE7 : counterexampleMeasure.real E₇ ≤ 256 ^ 2 * (m : ℝ)⁻¹ := by
        have h := chebyshev_counterexample_X hs2_ne (by norm_num : (0 : ℝ) < 1 / 256)
        rw [hcard_ico] at h
        refine h.trans_eq ?_
        field_simp [hm_ne]
      have hE8 : counterexampleMeasure.real E₈ ≤ (3 / 2) * 256 ^ 2 * (B m)⁻¹ := by
        have h := chebyshev_counterexample_Y_sq hs2_ne (by positivity : 0 < δ / 256)
        rw [hcard_ico] at h
        refine h.trans_eq ?_
        dsimp only [B, δ]; field_simp [hm_ne, hδ_pos.ne']
      have hE9 : counterexampleMeasure.real E₉ ≤ (3 / 4) * 256 ^ 2 * (B m)⁻¹ := by
        have h := chebyshev_counterexample_XY hs2_ne (by positivity : 0 < δ / 256)
        rw [hcard_ico] at h
        refine h.trans_eq ?_
        dsimp only [B, δ]; field_simp [hm_ne, hδ_pos.ne']; ring
      have hE10 : counterexampleMeasure.real E₁₀ ≤ 256 ^ 2 * (m : ℝ)⁻¹ := by
        have h := chebyshev_counterexample_Y hs2_ne (by norm_num : (0 : ℝ) < 1 / 256)
        rw [hcard_ico] at h
        refine h.trans_eq ?_
        field_simp [hm_ne]
      have hE11 : counterexampleMeasure.real E₁₁ ≤ 64 * (B m)⁻¹ := by
        have h := chebyshev_counterexample_X hs12_ne (by positivity : 0 < δ / 16)
        rw [hcard_2m] at h
        refine h.trans_eq ?_
        have h2m_cast : ((2 * m : ℕ) : ℝ) = 2 * (m : ℝ) := by push_cast; ring
        rw [h2m_cast]
        dsimp only [B, δ]; field_simp [hm_ne, hδ_pos.ne']; ring
      have hE12 : counterexampleMeasure.real E₁₂ ≤ 256 * (B m)⁻¹ := by
        have h := chebyshev_counterexample_Y hs12_ne (by positivity : 0 < δ / 32)
        rw [hcard_2m] at h
        refine h.trans_eq ?_
        have h2m_cast : ((2 * m : ℕ) : ℝ) = 2 * (m : ℝ) := by push_cast; ring
        rw [h2m_cast]
        dsimp only [B, δ]; field_simp [hm_ne, hδ_pos.ne']; ring
      have hu12 : counterexampleMeasure.real (E₁ ∪ E₂) ≤
          counterexampleMeasure.real E₁ + counterexampleMeasure.real E₂ :=
        measureReal_union_le E₁ E₂
      have hu13 : counterexampleMeasure.real (E₁ ∪ E₂ ∪ E₃) ≤
          counterexampleMeasure.real (E₁ ∪ E₂) + counterexampleMeasure.real E₃ :=
        measureReal_union_le _ _
      have hu14 : counterexampleMeasure.real (E₁ ∪ E₂ ∪ E₃ ∪ E₄) ≤
          counterexampleMeasure.real (E₁ ∪ E₂ ∪ E₃) + counterexampleMeasure.real E₄ :=
        measureReal_union_le _ _
      have hu15 : counterexampleMeasure.real (E₁ ∪ E₂ ∪ E₃ ∪ E₄ ∪ E₅) ≤
          counterexampleMeasure.real (E₁ ∪ E₂ ∪ E₃ ∪ E₄) + counterexampleMeasure.real E₅ :=
        measureReal_union_le _ _
      have hu16 : counterexampleMeasure.real (E₁ ∪ E₂ ∪ E₃ ∪ E₄ ∪ E₅ ∪ E₆) ≤
          counterexampleMeasure.real (E₁ ∪ E₂ ∪ E₃ ∪ E₄ ∪ E₅) + counterexampleMeasure.real E₆ :=
        measureReal_union_le _ _
      have hu17 : counterexampleMeasure.real (E₁ ∪ E₂ ∪ E₃ ∪ E₄ ∪ E₅ ∪ E₆ ∪ E₇) ≤
          counterexampleMeasure.real (E₁ ∪ E₂ ∪ E₃ ∪ E₄ ∪ E₅ ∪ E₆) +
            counterexampleMeasure.real E₇ :=
        measureReal_union_le _ _
      have hu18 : counterexampleMeasure.real (E₁ ∪ E₂ ∪ E₃ ∪ E₄ ∪ E₅ ∪ E₆ ∪ E₇ ∪ E₈) ≤
          counterexampleMeasure.real (E₁ ∪ E₂ ∪ E₃ ∪ E₄ ∪ E₅ ∪ E₆ ∪ E₇) +
            counterexampleMeasure.real E₈ :=
        measureReal_union_le _ _
      have hu19 : counterexampleMeasure.real (E₁ ∪ E₂ ∪ E₃ ∪ E₄ ∪ E₅ ∪ E₆ ∪ E₇ ∪ E₈ ∪ E₉) ≤
          counterexampleMeasure.real (E₁ ∪ E₂ ∪ E₃ ∪ E₄ ∪ E₅ ∪ E₆ ∪ E₇ ∪ E₈) +
            counterexampleMeasure.real E₉ :=
        measureReal_union_le _ _
      have hu110 :
          counterexampleMeasure.real (E₁ ∪ E₂ ∪ E₃ ∪ E₄ ∪ E₅ ∪ E₆ ∪ E₇ ∪ E₈ ∪ E₉ ∪ E₁₀) ≤
          counterexampleMeasure.real (E₁ ∪ E₂ ∪ E₃ ∪ E₄ ∪ E₅ ∪ E₆ ∪ E₇ ∪ E₈ ∪ E₉) +
            counterexampleMeasure.real E₁₀ :=
        measureReal_union_le _ _
      have hu111 :
          counterexampleMeasure.real (E₁ ∪ E₂ ∪ E₃ ∪ E₄ ∪ E₅ ∪ E₆ ∪ E₇ ∪ E₈ ∪ E₉ ∪ E₁₀ ∪ E₁₁) ≤
          counterexampleMeasure.real (E₁ ∪ E₂ ∪ E₃ ∪ E₄ ∪ E₅ ∪ E₆ ∪ E₇ ∪ E₈ ∪ E₉ ∪ E₁₀) +
            counterexampleMeasure.real E₁₁ :=
        measureReal_union_le _ _
      have hu112 :
          counterexampleMeasure.real
            (E₁ ∪ E₂ ∪ E₃ ∪ E₄ ∪ E₅ ∪ E₆ ∪ E₇ ∪ E₈ ∪ E₉ ∪ E₁₀ ∪ E₁₁ ∪ E₁₂) ≤
          counterexampleMeasure.real (E₁ ∪ E₂ ∪ E₃ ∪ E₄ ∪ E₅ ∪ E₆ ∪ E₇ ∪ E₈ ∪ E₉ ∪ E₁₀ ∪ E₁₁) +
            counterexampleMeasure.real E₁₂ :=
        measureReal_union_le _ _
      have hunion := measureReal_mono (μ := counterexampleMeasure) hsub
      dsimp only [U]
      linarith
    have hprob_eq : (fun m : ℕ ↦ counterexampleMeasure.real
        {ω | C ≤ Real.sqrt ((2 * m : ℕ) : ℝ) * |counterexampleRemainder m ω|}) =
        fun m : ℕ ↦ 1 - counterexampleMeasure.real
          {ω | Real.sqrt ((2 * m : ℕ) : ℝ) * |counterexampleRemainder m ω| < C} := by
      ext m
      have hset : {ω | C ≤ Real.sqrt ((2 * m : ℕ) : ℝ) * |counterexampleRemainder m ω|} =
          {ω | Real.sqrt ((2 * m : ℕ) : ℝ) * |counterexampleRemainder m ω| < C}ᶜ := by
        ext ω; simp [not_lt]
      have hmeas : MeasurableSet
          {ω | Real.sqrt ((2 * m : ℕ) : ℝ) * |counterexampleRemainder m ω| < C} :=
        measurableSet_lt
          (measurable_const.mul (measurable_norm.comp (measurable_counterexampleRemainder m)))
          measurable_const
      rw [hset, measureReal_compl hmeas, probReal_univ]
    rw [hprob_eq]
    simpa using tendsto_const_nhds.sub hcomp_lim

end RemainderOrderCounterexample

end Papers.arxiv_2606_01011
