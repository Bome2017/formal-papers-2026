module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xin Bing, Chao Wang, "Adaptive Kernel Ridge
   Regression with Linear Structure: Sharp Oracle Inequalities and Minimax Optimality",
   arXiv:2605.11806, https://arxiv.org/abs/2605.11806. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.KullbackLeibler.Gaussian
public import PaperLib.Statistics.HighDimensional.MetricAssouad
public import PaperLib.Statistics.HighDimensional.MinimaxRisk
public import Papers.arxiv_2605_11806.MinimaxRates
public import Papers.arxiv_2605_11806.NonVacuity

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Positivity
import TauCeti.InformationTheory.KullbackLeibler.ChainRule

/-!
# Random-Design Minimax Lower Bounds (`arXiv:2605.11806`)

Formalizes the random-design minimax lower bounds of Section 3.2, Remark 6 (*Minimax optimality*,
`main.tex`, lines 551–560) of Bing and Wang (`arXiv:2605.11806`) under i.i.d. Gaussian regression
observations `(X_i, Y_i)` with `X_i ~ ρ` and `Y_i | X_i ~ N(f*(X_i), σ^2)`:

* `gaussianRegSingleKernel`, `gaussianRegSampleKernel`, `l2PredLoss`, `l2PredLoss_toLp_eq`:
  canonical Markov-kernel statistical experiment and $L^2(\rho)$ squared prediction error loss.
* `rkhsUnitBall_minimaxRisk_lower_bound`, `rkhsUnitBall_minimaxRisk_lower_bound_of_log_two`:
  minimax lower bound $\Omega(\delta_n)$ over $\mathcal{B}_{\mathcal{H}_K}$ (`rkhsUnitBall H`) for
  regular kernels (`IsRegularKernel`) with positive statistical dimension (`1 ≤ d(δ_n)`, and in
  particular `d(δ_n) ≥ 128 log 2`).
* `linear_minimaxRisk_lower_bound`: minimax lower bound $\frac{1}{16}\sigma^2 d / n$ over linear
  predictors $\langle \alpha, \cdot \rangle$ when $\Sigma = \mathbb{E}[X X^\top] \succ 0$.
* `adaptiveModelClass_minimaxRisk_lower_bound`,
  `adaptiveModelClass_minimaxRisk_lower_bound_of_log_two`,
  `adaptiveModelClass_iSup_risk_lower_bound`: minimax lower bound
  $\Omega(\sigma^2 d / n + \delta_n)$ over the additive linear-plus-RKHS function class
  $\mathcal{F}$ (`adaptiveModelClass H ρ`), matching the AKRR upper rate of
  `akrr_random_predRisk_adaptiveModelClass_le`.
* `minimax_optimality_joint_nonvacuity`: concrete compact-domain Mercer model jointly satisfying
  all hypotheses with strictly positive minimax risk.
-/

@[expose] public section

namespace Papers.arxiv_2605_11806

open Filter InformationTheory Matrix MeasureTheory ProbabilityTheory RKHS Topology
open scoped BigOperators ENNReal InnerProductSpace NNReal

/-! ### Gaussian random-design regression experiment and $L^2(\rho)$ loss -/

/-- Borel `MeasurableSpace` instance on `Lp ℝ 2 μ` for Markov-kernel decision rules. -/
noncomputable scoped instance instMeasurableSpaceLp {α : Type*} [MeasurableSpace α]
    (μ : Measure α) : MeasurableSpace (Lp ℝ 2 μ) :=
  borel (Lp ℝ 2 μ)

scoped instance instBorelSpaceLp {α : Type*} [MeasurableSpace α] (μ : Measure α) :
    BorelSpace (Lp ℝ 2 μ) :=
  ⟨rfl⟩

section ExperimentAndAssouad

variable {Θ : Type*} [MeasurableSpace Θ]
variable {d : ℕ} {𝒳 : Set (EuclideanSpace ℝ (Fin d))} [MeasurableSpace ↥𝒳]

/-- Conditional Gaussian response kernel `(θ, x) ↦ gaussianReal (F (θ, x)) v`. -/
noncomputable def gaussianRespKernel (v : ℝ≥0) {F : Θ × ↥𝒳 → ℝ} (hF : Measurable F) :
    Kernel (Θ × ↥𝒳) ℝ where
  toFun p := gaussianReal (F p) v
  measurable' := ProbabilityTheory.measurable_gaussianReal.comp (hF.prodMk measurable_const)

@[simp]
theorem gaussianRespKernel_apply (v : ℝ≥0) {F : Θ × ↥𝒳 → ℝ} (hF : Measurable F) (p : Θ × ↥𝒳) :
    gaussianRespKernel v hF p = gaussianReal (F p) v := rfl

instance (v : ℝ≥0) {F : Θ × ↥𝒳 → ℝ} (hF : Measurable F) :
    IsMarkovKernel (gaussianRespKernel v hF) :=
  ⟨fun p ↦ by rw [gaussianRespKernel_apply]; infer_instance⟩

/-- Pointwise conditional Gaussian kernel `x ↦ gaussianReal (f x) v` on `↥𝒳`. -/
noncomputable def gaussianPointKernel (v : ℝ≥0) {f : ↥𝒳 → ℝ} (hf : Measurable f) :
    Kernel ↥𝒳 ℝ where
  toFun x := gaussianReal (f x) v
  measurable' := ProbabilityTheory.measurable_gaussianReal.comp (hf.prodMk measurable_const)

@[simp]
theorem gaussianPointKernel_apply (v : ℝ≥0) {f : ↥𝒳 → ℝ} (hf : Measurable f) (x : ↥𝒳) :
    gaussianPointKernel v hf x = gaussianReal (f x) v := rfl

instance (v : ℝ≥0) {f : ↥𝒳 → ℝ} (hf : Measurable f) :
    IsMarkovKernel (gaussianPointKernel v hf) :=
  ⟨fun x ↦ by rw [gaussianPointKernel_apply]; infer_instance⟩

/-- Single-observation random-design Gaussian regression kernel `θ ↦ ρ ⊗ₘ N(F(θ, ·), v)`. -/
noncomputable def gaussianRegSingleKernel (ρ : Measure ↥𝒳) (v : ℝ≥0)
    {F : Θ × ↥𝒳 → ℝ} (hF : Measurable F) : Kernel Θ (↥𝒳 × ℝ) :=
  (Kernel.const Θ ρ) ⊗ₖ gaussianRespKernel v hF

instance (ρ : Measure ↥𝒳) [IsProbabilityMeasure ρ] (v : ℝ≥0) {F : Θ × ↥𝒳 → ℝ}
    (hF : Measurable F) : IsMarkovKernel (gaussianRegSingleKernel ρ v hF) := by
  dsimp only [gaussianRegSingleKernel]
  infer_instance

theorem gaussianRegSingleKernel_apply (ρ : Measure ↥𝒳) [IsProbabilityMeasure ρ] (v : ℝ≥0)
    {F : Θ × ↥𝒳 → ℝ} (hF : Measurable F) (θ : Θ) :
    gaussianRegSingleKernel ρ v hF θ =
      ρ ⊗ₘ gaussianPointKernel v (hF.comp ((measurable_const (a := θ)).prodMk measurable_id)) := by
  refine Measure.ext fun s hs ↦ ?_
  rw [gaussianRegSingleKernel, Kernel.compProd_apply hs, Measure.compProd_apply hs]
  simp [Kernel.const_apply]

/-- `n`-sample i.i.d. random-design Gaussian regression kernel
`θ ↦ (ρ ⊗ₘ N(F(θ, ·), v))^{⊗ n}`. -/
noncomputable def gaussianRegSampleKernel (ρ : Measure ↥𝒳) [IsProbabilityMeasure ρ] (v : ℝ≥0)
    {F : Θ × ↥𝒳 → ℝ} (hF : Measurable F) (n : ℕ) : Kernel Θ (Fin n → ↥𝒳 × ℝ) :=
  ProbabilityTheory.iidSampleKernel (gaussianRegSingleKernel ρ v hF) n

instance (ρ : Measure ↥𝒳) [IsProbabilityMeasure ρ] (v : ℝ≥0) {F : Θ × ↥𝒳 → ℝ}
    (hF : Measurable F) (n : ℕ) : IsMarkovKernel (gaussianRegSampleKernel ρ v hF n) := by
  dsimp only [gaussianRegSampleKernel]
  infer_instance

@[simp]
theorem gaussianRegSampleKernel_apply (ρ : Measure ↥𝒳) [IsProbabilityMeasure ρ] (v : ℝ≥0)
    {F : Θ × ↥𝒳 → ℝ} (hF : Measurable F) (n : ℕ) (θ : Θ) :
    gaussianRegSampleKernel ρ v hF n θ =
      Measure.pi fun _ : Fin n ↦ gaussianRegSingleKernel ρ v hF θ := rfl

omit [MeasurableSpace Θ] in
/-- Squared $L^2(\rho)$ prediction error loss `‖y - f_θ‖_{L^2(ρ)}^2` on action space `Lp ℝ 2 ρ`. -/
noncomputable def l2PredLoss {ρ : Measure ↥𝒳} {F : Θ × ↥𝒳 → ℝ}
    (hF_lp : ∀ θ, MemLp (fun x ↦ F (θ, x)) 2 ρ) (θ : Θ) (y : Lp ℝ 2 ρ) : ℝ≥0∞ :=
  ENNReal.ofReal (‖y - (hF_lp θ).toLp (fun x ↦ F (θ, x))‖ ^ 2)

omit [MeasurableSpace Θ] in
theorem l2PredLoss_def {ρ : Measure ↥𝒳} {F : Θ × ↥𝒳 → ℝ}
    (hF_lp : ∀ θ, MemLp (fun x ↦ F (θ, x)) 2 ρ) (θ : Θ) (y : Lp ℝ 2 ρ) :
    l2PredLoss hF_lp θ y = ENNReal.ofReal (‖y - (hF_lp θ).toLp (fun x ↦ F (θ, x))‖ ^ 2) := rfl

omit [MeasurableSpace Θ] in
/-- On any `L^2(ρ)` function `g`, `l2PredLoss` equals `∫ x, (g x - F (θ, x)) ^ 2 ∂ρ`. -/
theorem l2PredLoss_toLp_eq {ρ : Measure ↥𝒳} {F : Θ × ↥𝒳 → ℝ}
    (hF_lp : ∀ θ, MemLp (fun x ↦ F (θ, x)) 2 ρ) (θ : Θ) {g : ↥𝒳 → ℝ} (hg : MemLp g 2 ρ) :
    l2PredLoss hF_lp θ (hg.toLp g) = ENNReal.ofReal (∫ x, (g x - F (θ, x)) ^ 2 ∂ρ) := by
  rw [l2PredLoss_def]
  congr 1
  let diff := hg.toLp g - (hF_lp θ).toLp (fun x ↦ F (θ, x))
  calc ‖diff‖ ^ 2 = ⟪diff, diff⟫_ℝ := (real_inner_self_eq_norm_sq diff).symm
    _ = ∫ x, ⟪diff x, diff x⟫_ℝ ∂ρ := L2.inner_def diff diff
    _ = ∫ x, (g x - F (θ, x)) ^ 2 ∂ρ := by
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_sub (hg.toLp g) ((hF_lp θ).toLp (fun x ↦ F (θ, x))),
          hg.coeFn_toLp, (hF_lp θ).coeFn_toLp] with x hsub hgx hfx
        rw [hsub, Pi.sub_apply, hgx, hfx, RCLike.inner_apply, conj_trivial, sq]

/-- Exact KL divergence of two single-sample Gaussian regression laws `ρ ⊗ₘ N(f₁, v)` and
`ρ ⊗ₘ N(f₂, v)`: `klDiv = ENNReal.ofReal (∫ (f₁ - f₂)^2 ∂ρ / (2 v))`. -/
private lemma klDiv_gaussianRegSingleKernel_eq {ρ : Measure ↥𝒳} [IsProbabilityMeasure ρ]
    {v : ℝ≥0} (hv : v ≠ 0) {F : Θ × ↥𝒳 → ℝ} (hF : Measurable F)
    (hF_lp : ∀ θ, MemLp (fun x ↦ F (θ, x)) 2 ρ) (θ₁ θ₂ : Θ) :
    klDiv (gaussianRegSingleKernel ρ v hF θ₁) (gaussianRegSingleKernel ρ v hF θ₂) =
      ENNReal.ofReal ((∫ x, (F (θ₁, x) - F (θ₂, x)) ^ 2 ∂ρ) / (2 * (v : ℝ))) := by
  rw [gaussianRegSingleKernel_apply, gaussianRegSingleKernel_apply, TauCeti.klDiv_compProd_right]
  have hdiff_lp : MemLp (fun x ↦ F (θ₁, x) - F (θ₂, x)) 2 ρ := (hF_lp θ₁).sub (hF_lp θ₂)
  have hint_sq : Integrable (fun x ↦ (F (θ₁, x) - F (θ₂, x)) ^ 2) ρ :=
    (hdiff_lp.integrable_mul hdiff_lp).congr (ae_of_all _ fun x ↦ (sq _).symm)
  have hint : Integrable (fun x ↦ (F (θ₁, x) - F (θ₂, x)) ^ 2 / (2 * (v : ℝ))) ρ :=
    hint_sq.div_const _
  have hnn : ∀ᵐ x ∂ρ, 0 ≤ (F (θ₁, x) - F (θ₂, x)) ^ 2 / (2 * (v : ℝ)) :=
    ae_of_all _ fun x ↦ div_nonneg (sq_nonneg _) (by positivity)
  calc (∫⁻ x, klDiv
          (gaussianPointKernel v (hF.comp ((measurable_const (a := θ₁)).prodMk measurable_id)) x)
          (gaussianPointKernel v (hF.comp ((measurable_const (a := θ₂)).prodMk measurable_id)) x)
          ∂ρ)
      = ∫⁻ x, ENNReal.ofReal ((F (θ₁, x) - F (θ₂, x)) ^ 2 / (2 * (v : ℝ))) ∂ρ := by
        refine lintegral_congr fun x ↦ ?_
        simp only [gaussianPointKernel_apply, Function.comp_apply]
        exact InformationTheory.klDiv_gaussianReal_same_var (F (θ₁, x)) (F (θ₂, x)) hv
    _ = ENNReal.ofReal (∫ x, (F (θ₁, x) - F (θ₂, x)) ^ 2 / (2 * (v : ℝ)) ∂ρ) :=
        (ofReal_integral_eq_lintegral_ofReal hint hnn).symm
    _ = ENNReal.ofReal ((∫ x, (F (θ₁, x) - F (θ₂, x)) ^ 2 ∂ρ) / (2 * (v : ℝ))) := by
        rw [integral_div]

/-- General Assouad minimax lower bound along an `m`-dimensional `L^2(ρ)`-orthonormal hypercube. -/
private lemma assouad_orthonormal_minimaxRisk_ge {ρ : Measure ↥𝒳} [IsProbabilityMeasure ρ]
    {F : Θ × ↥𝒳 → ℝ} (hF : Measurable F) (hF_lp : ∀ θ, MemLp (fun x ↦ F (θ, x)) 2 ρ)
    {n m : ℕ} {σ η : ℝ} (hσ : 0 < σ) (hη : 0 ≤ η)
    {ψ : Fin m → ↥𝒳 → ℝ} (hψ_lp : ∀ j, MemLp (ψ j) 2 ρ)
    (hψ_orth : Orthonormal ℝ (fun j ↦ (hψ_lp j).toLp (ψ j)))
    (θ : (Fin m → Bool) → Θ)
    (hθ_eval : ∀ (u : Fin m → Bool) (x : ↥𝒳),
      F (θ u, x) = η * ∑ j : Fin m, (if u j then (1 : ℝ) else -1) * ψ j x)
    (hb : 2 * (n : ℝ) * η ^ 2 / σ ^ 2 ≤ 1 / 2) :
    let v : ℝ≥0 := ⟨σ ^ 2, sq_nonneg σ⟩
    ENNReal.ofReal ((m : ℝ) * η ^ 2 / 4) ≤
      minimaxRisk (l2PredLoss hF_lp) (gaussianRegSampleKernel ρ v hF n) := by
  intro v
  have hv_ne : v ≠ 0 := by
    intro h
    have h0 : (v : ℝ) = 0 := congrArg NNReal.toReal h
    have hsq : σ ^ 2 > 0 := sq_pos_of_pos hσ
    have hv_coe : (v : ℝ) = σ ^ 2 := rfl
    linarith
  let e : Fin m → Lp ℝ 2 ρ := fun j ↦ (hψ_lp j).toLp (ψ j)
  let signB : Bool → ℝ := fun b ↦ if b then 1 else -1
  let ℓCoord : Fin m → Bool → Lp ℝ 2 ρ → ℝ≥0∞ :=
    fun j b y ↦ ENNReal.ofReal ((⟪e j, y⟫_ℝ - η * signB b) ^ 2)
  have hdecomp : ∀ (u : Fin m → Bool) (y : Lp ℝ 2 ρ),
      ∑ j : Fin m, ℓCoord j (u j) y ≤ l2PredLoss hF_lp (θ u) y := fun u y ↦ by
    have htoLp_eq : (hF_lp (θ u)).toLp (fun x ↦ F (θ u, x)) =
        ∑ j : Fin m, (η * signB (u j)) • e j := by
      have hae1 : (hF_lp (θ u)).toLp (fun x ↦ F (θ u, x)) =ᵐ[ρ] fun x ↦ F (θ u, x) :=
        (hF_lp (θ u)).coeFn_toLp
      have hae2 : (↑(∑ j : Fin m, (η * signB (u j)) • e j) : ↥𝒳 → ℝ) =ᵐ[ρ]
          fun x ↦ ∑ j : Fin m, (η * signB (u j)) * ψ j x := by
        have hfin : ∀ s : Finset (Fin m),
            (↑(∑ j ∈ s, (η * signB (u j)) • e j) : ↥𝒳 → ℝ) =ᵐ[ρ]
              fun x ↦ ∑ j ∈ s, (η * signB (u j)) * ψ j x := by
          intro s
          induction s using Finset.induction_on with
          | empty =>
            simp only [Finset.sum_empty]
            exact Lp.coeFn_zero ℝ 2 ρ
          | @insert a s has ih =>
            simp only [Finset.sum_insert has]
            filter_upwards [Lp.coeFn_add ((η * signB (u a)) • e a)
              (∑ j ∈ s, (η * signB (u j)) • e j),
              Lp.coeFn_smul (η * signB (u a)) (e a), (hψ_lp a).coeFn_toLp, ih]
              with x hadd hsm hp hih
            rw [hadd, Pi.add_apply, hsm, Pi.smul_apply, smul_eq_mul, hp, hih]
        exact hfin Finset.univ
      refine Lp.ext_iff.mpr ?_
      filter_upwards [hae1, hae2] with x hx1 hx2
      rw [hx1, hx2, hθ_eval u x, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by dsimp only [signB]; ring
    let z : Lp ℝ 2 ρ := y - (hF_lp (θ u)).toLp (fun x ↦ F (θ u, x))
    have hinner_z : ∀ j : Fin m, ⟪e j, z⟫_ℝ = ⟪e j, y⟫_ℝ - η * signB (u j) := fun j ↦ by
      dsimp only [z]
      rw [inner_sub_right, htoLp_eq, inner_sum]
      have hterm : ∑ k : Fin m, ⟪e j, (η * signB (u k)) • e k⟫_ℝ = η * signB (u j) := by
        have hcongr : ∀ k ∈ (Finset.univ : Finset (Fin m)),
            ⟪e j, (η * signB (u k)) • e k⟫_ℝ = if j = k then η * signB (u j) else 0 := fun k _ ↦ by
          rw [real_inner_smul_right, orthonormal_iff_ite.mp hψ_orth j k]
          split_ifs with hjk
          · subst hjk; ring
          · ring
        rw [Finset.sum_congr rfl hcongr, Finset.sum_ite_eq, ite_eq_left (Finset.mem_univ j)]
      rw [hterm]
    have hbessel : ∑ j : Fin m, (⟪e j, y⟫_ℝ - η * signB (u j)) ^ 2 ≤ ‖z‖ ^ 2 := by
      have hb0 := hψ_orth.sum_inner_products_le (s := Finset.univ) z
      refine (le_of_eq ?_).trans hb0
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [hinner_z j, Real.norm_eq_abs, sq_abs]
    rw [l2PredLoss_def, ← ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ sq_nonneg _)]
    exact ENNReal.ofReal_le_ofReal hbessel
  have hmeas : ∀ j : Fin m, Measurable (ℓCoord j false) := fun j ↦ by
    have hcont : Continuous (fun y : Lp ℝ 2 ρ ↦ (⟪e j, y⟫_ℝ - η * signB false) ^ 2) :=
      (((innerSL ℝ (e j)).continuous.sub continuous_const).pow 2)
    exact ENNReal.continuous_ofReal.measurable.comp hcont.measurable
  have hsep : ∀ (j : Fin m) (y : Lp ℝ 2 ρ),
      ENNReal.ofReal (η ^ 2) ≤ max (ℓCoord j false y) (ℓCoord j true y) := fun j y ↦ by
    rcases le_or_gt 0 ⟪e j, y⟫_ℝ with ht | ht
    · refine le_trans ?_ (le_max_left _ _)
      dsimp only [ℓCoord, signB]
      simp only [Bool.false_eq_true, ↓reduceIte]
      refine ENNReal.ofReal_le_ofReal ?_
      nlinarith [sq_nonneg ⟪e j, y⟫_ℝ, mul_nonneg ht hη]
    · refine le_trans ?_ (le_max_right _ _)
      dsimp only [ℓCoord, signB]
      simp only [↓reduceIte]
      refine ENNReal.ofReal_le_ofReal ?_
      nlinarith [sq_nonneg ⟪e j, y⟫_ℝ, mul_nonpos_of_nonpos_of_nonneg ht.le hη]
  have hkl : ∀ (j : Fin m) (u : Fin m → Bool), u j = false →
      klDiv (gaussianRegSampleKernel ρ v hF n (θ u))
        (gaussianRegSampleKernel ρ v hF n (θ (hypercubeFlip u j))) ≤
        ENNReal.ofReal (1 / 2 : ℝ) := fun j u huj ↦ by
    rw [gaussianRegSampleKernel_apply, gaussianRegSampleKernel_apply,
      InformationTheory.klDiv_pi_fin_const _ _ n,
      klDiv_gaussianRegSingleKernel_eq hv_ne hF hF_lp]
    have hdiff_pt : ∀ x : ↥𝒳,
        F (θ u, x) - F (θ (hypercubeFlip u j), x) = -2 * η * ψ j x := fun x ↦ by
      rw [hθ_eval u x, hθ_eval (hypercubeFlip u j) x, ← mul_sub,
        ← Finset.sum_sub_distrib]
      have hsingle : ∑ k : Fin m,
          ((if u k then (1 : ℝ) else -1) * ψ k x -
            (if hypercubeFlip u j k then (1 : ℝ) else -1) * ψ k x) =
          -2 * ψ j x := by
        rw [Finset.sum_eq_single j]
        · rw [huj, hypercubeFlip_self, huj]
          norm_num
          ring
        · intro k _ hkj
          rw [hypercubeFlip_of_ne u hkj, sub_self]
        · intro hm
          exact False.elim (hm (Finset.mem_univ j))
      rw [hsingle]
      ring
    have hint_psi_sq : ∫ x : ↥𝒳, (ψ j x) ^ 2 ∂ρ = 1 := by
      have hon : ⟪e j, e j⟫_ℝ = 1 := by
        have h := orthonormal_iff_ite.mp hψ_orth j j
        rwa [ite_eq_left rfl] at h
      rw [L2.inner_def] at hon
      have hae : (fun x : ↥𝒳 ↦ ⟪e j x, e j x⟫_ℝ) =ᵐ[ρ] fun x ↦ (ψ j x) ^ 2 := by
        filter_upwards [(hψ_lp j).coeFn_toLp] with x hx
        rw [hx, RCLike.inner_apply, conj_trivial, sq]
      rwa [integral_congr_ae hae] at hon
    have hint_diff : ∫ x : ↥𝒳, (F (θ u, x) - F (θ (hypercubeFlip u j), x)) ^ 2 ∂ρ =
        4 * η ^ 2 := by
      have hfn : (fun x : ↥𝒳 ↦ (F (θ u, x) - F (θ (hypercubeFlip u j), x)) ^ 2) =
          fun x ↦ (4 * η ^ 2) * (ψ j x) ^ 2 := by
        ext x; rw [hdiff_pt x]; ring
      rw [hfn, integral_const_mul, hint_psi_sq, mul_one]
    have hval : (∫ x : ↥𝒳, (F (θ u, x) - F (θ (hypercubeFlip u j), x)) ^ 2 ∂ρ) /
        (2 * (v : ℝ)) = 2 * η ^ 2 / σ ^ 2 := by
      rw [hint_diff]
      have hv_coe : (v : ℝ) = σ ^ 2 := rfl
      rw [hv_coe]
      field_simp [hσ.ne']
      ring
    rw [hval, ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul (Nat.cast_nonneg n)]
    refine ENNReal.ofReal_le_ofReal ?_
    calc (n : ℝ) * (2 * η ^ 2 / σ ^ 2) = 2 * (n : ℝ) * η ^ 2 / σ ^ 2 := by ring
      _ ≤ 1 / 2 := hb
  have hassouad := ProbabilityTheory.assouad_minimaxRisk_lower_bound_of_klDiv_le
    (P := gaussianRegSampleKernel ρ v hF n) (θ := θ) (ℓ := l2PredLoss hF_lp)
    (ℓCoord := ℓCoord) (sq_nonneg η) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    hdecomp hmeas hsep hkl
  refine le_trans ?_ hassouad
  refine ENNReal.ofReal_le_ofReal ?_
  have hsqrt : Real.sqrt ((1 / 2 : ℝ) / 2) = 1 / 2 := by
    rw [show ((1 / 2 : ℝ) / 2) = (1 / 2 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [hsqrt, show max (1 - (1 / 2 : ℝ)) 0 = 1 / 2 by norm_num]
  linarith

end ExperimentAndAssouad

/-! ### Minimax lower bounds over $\mathcal{B}_{\mathcal{H}_K}$, linear class, and $\mathcal{F}$ -/

section MinimaxLowerBounds

variable {d : ℕ} {𝒳 : Set (EuclideanSpace ℝ (Fin d))}

/-- Joint continuity of `(g, x) ↦ g x` on `H × ↥𝒳` under `HasMercerDecomposition`. -/
theorem continuous_rkhsEvalPair [MeasurableSpace ↥𝒳] {ρ : Measure ↥𝒳}
    (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H ↥𝒳 ℝ]
    (M : HasMercerDecomposition ρ H) :
    Continuous (fun p : H × ↥𝒳 ↦ p.1 p.2) := by
  have heq : (fun p : H × ↥𝒳 ↦ p.1 p.2) =
      fun p : H × ↥𝒳 ↦ (RKHS.eval H p.2) p.1 := by
    ext p; simp
  rw [heq]
  exact isBoundedBilinearMap_apply.continuous.comp
    (M.continuous_eval.comp continuous_snd |>.prodMk continuous_fst)

/-- Evaluation `(g, x) ↦ (g : H) x` restricted to `↥(rkhsUnitBall H) × ↥𝒳`. -/
def rkhsBallEval (H : Type*) [NormedAddCommGroup H] [FunLike H ↥𝒳 ℝ]
    (p : ↥(rkhsUnitBall H) × ↥𝒳) : ℝ :=
  p.1.1 p.2

theorem measurable_rkhsBallEval [MeasurableSpace ↥𝒳] [BorelSpace ↥𝒳] {ρ : Measure ↥𝒳}
    (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H ↥𝒳 ℝ]
    [MeasurableSpace H] [BorelSpace H] (M : HasMercerDecomposition ρ H) :
    Measurable (rkhsBallEval (𝒳 := 𝒳) H) :=
  ((continuous_rkhsEvalPair H M).comp
    (continuous_subtype_val.comp continuous_fst |>.prodMk continuous_snd)).measurable

theorem memLp_rkhsBallEval [MeasurableSpace ↥𝒳] [BorelSpace ↥𝒳] {ρ : Measure ↥𝒳}
    (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H ↥𝒳 ℝ]
    (M : HasMercerDecomposition ρ H) (g : ↥(rkhsUnitBall H)) :
    MemLp (fun x ↦ rkhsBallEval H (g, x)) 2 ρ :=
  memLp_rkhs_of_mercer M g.1

/-- Linear evaluation `(α, x) ↦ ⟪x, α⟫_ℝ` on `EuclideanSpace ℝ (Fin d) × ↥𝒳`. -/
noncomputable def linearEval (p : EuclideanSpace ℝ (Fin d) × ↥𝒳) : ℝ :=
  ⟪(p.2 : EuclideanSpace ℝ (Fin d)), p.1⟫_ℝ

theorem measurable_linearEval [MeasurableSpace ↥𝒳] [BorelSpace ↥𝒳] :
    Measurable (linearEval (𝒳 := 𝒳)) :=
  (continuous_inner.comp (continuous_subtype_val.comp continuous_snd |>.prodMk
    continuous_fst)).measurable

theorem memLp_linearEval [MeasurableSpace ↥𝒳] [BorelSpace ↥𝒳] {ρ : Measure ↥𝒳}
    (hX2 : Integrable (fun x : ↥𝒳 ↦ ‖(x : EuclideanSpace ℝ (Fin d))‖ ^ 2) ρ)
    (α : EuclideanSpace ℝ (Fin d)) :
    MemLp (fun x ↦ linearEval (α, x)) 2 ρ :=
  memLp_linear_of_integrable_sq hX2 α

/-- Adaptive additive evaluation `((α, g), x) ↦ ⟪x, α⟫_ℝ + g x` parameterizing
`adaptiveModelClass H ρ` (`main.tex`, line 557). -/
noncomputable def adaptiveEval (H : Type*) [NormedAddCommGroup H] [FunLike H ↥𝒳 ℝ]
    (p : (EuclideanSpace ℝ (Fin d) × ↥(rkhsUnitBall H)) × ↥𝒳) : ℝ :=
  ⟪(p.2 : EuclideanSpace ℝ (Fin d)), p.1.1⟫_ℝ + p.1.2.1 p.2

theorem measurable_adaptiveEval [MeasurableSpace ↥𝒳] [BorelSpace ↥𝒳] {ρ : Measure ↥𝒳}
    (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H ↥𝒳 ℝ]
    [MeasurableSpace H] [BorelSpace H] (M : HasMercerDecomposition ρ H) :
    Measurable (adaptiveEval (𝒳 := 𝒳) H) := by
  have h1 : Continuous (fun p : (EuclideanSpace ℝ (Fin d) × ↥(rkhsUnitBall H)) × ↥𝒳 ↦
      ⟪(p.2 : EuclideanSpace ℝ (Fin d)), p.1.1⟫_ℝ) :=
    continuous_inner.comp (continuous_subtype_val.comp continuous_snd |>.prodMk
      (continuous_fst.comp continuous_fst))
  have h2 : Continuous (fun p : (EuclideanSpace ℝ (Fin d) × ↥(rkhsUnitBall H)) × ↥𝒳 ↦
      p.1.2.1 p.2) :=
    (continuous_rkhsEvalPair H M).comp
      ((continuous_subtype_val.comp (continuous_snd.comp continuous_fst)).prodMk continuous_snd)
  exact (h1.add h2).measurable

theorem memLp_adaptiveEval [MeasurableSpace ↥𝒳] [BorelSpace ↥𝒳] {ρ : Measure ↥𝒳}
    (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H ↥𝒳 ℝ]
    (M : HasMercerDecomposition ρ H)
    (hX2 : Integrable (fun x : ↥𝒳 ↦ ‖(x : EuclideanSpace ℝ (Fin d))‖ ^ 2) ρ)
    (θ : EuclideanSpace ℝ (Fin d) × ↥(rkhsUnitBall H)) :
    MemLp (fun x ↦ adaptiveEval H (θ, x)) 2 ρ :=
  (memLp_linear_of_integrable_sq hX2 θ.1).add (memLp_rkhs_of_mercer M θ.2.1)

theorem adaptiveEval_mem_adaptiveModelClass [MeasurableSpace ↥𝒳] [BorelSpace ↥𝒳] {ρ : Measure ↥𝒳}
    (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H ↥𝒳 ℝ]
    (M : HasMercerDecomposition ρ H)
    (hX2 : Integrable (fun x : ↥𝒳 ↦ ‖(x : EuclideanSpace ℝ (Fin d))‖ ^ 2) ρ)
    (θ : EuclideanSpace ℝ (Fin d) × ↥(rkhsUnitBall H)) :
    (fun x ↦ adaptiveEval H (θ, x)) ∈ adaptiveModelClass H ρ :=
  ⟨memLp_adaptiveEval H M hX2 θ, θ.1, θ.2.1, θ.2.2, fun _ ↦ rfl⟩

/-- **Random-design minimax lower bound over the RKHS unit ball $\mathcal{B}_{\mathcal{H}_K}$**
(`main.tex`, Remark *Minimax optimality*, lines 554–556): for any `c`-regular kernel with
`1 ≤ statDim M.μ δ_n`, the minimax $L^2(\rho)$ prediction risk is at least
`1 / 4 * min 1 (σ ^ 2 / (4 * (1 + c))) * δ_n`. -/
theorem rkhsUnitBall_minimaxRisk_lower_bound [MeasurableSpace ↥𝒳] [BorelSpace ↥𝒳]
    {ρ : Measure ↥𝒳} [IsProbabilityMeasure ρ]
    (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H ↥𝒳 ℝ]
    [MeasurableSpace H] [BorelSpace H]
    {n : ℕ} (hn : 0 < n) (M : HasMercerDecomposition ρ H) {c : ℝ}
    (hreg : IsRegularKernel M.μ (criticalRadius hn M.mu_nonneg M.summable_mu M.mu_zero_pos) c)
    (hm : 1 ≤ statDim M.μ (criticalRadius hn M.mu_nonneg M.summable_mu M.mu_zero_pos))
    (σ : ℝ) :
    let δn := criticalRadius hn M.mu_nonneg M.summable_mu M.mu_zero_pos
    let v : ℝ≥0 := ⟨σ ^ 2, sq_nonneg σ⟩
    ENNReal.ofReal ((1 / 4) * min 1 (σ ^ 2 / (4 * (1 + c))) * δn) ≤
      minimaxRisk (l2PredLoss (memLp_rkhsBallEval H M))
        (gaussianRegSampleKernel ρ v (measurable_rkhsBallEval H M) n) := by
  intro δn v
  by_cases hσ0 : σ = 0
  · subst hσ0
    simp
  have hσ : 0 < |σ| := abs_pos.mpr hσ0
  have hv_eq : (⟨|σ| ^ 2, sq_nonneg |σ|⟩ : ℝ≥0) = v := by
    ext; simp [v, sq_abs]
  set m : ℕ := statDim M.μ δn
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hdn_pos : 0 < δn := criticalRadius_pos hn M.mu_nonneg M.summable_mu M.mu_zero_pos
  have hc_pos : 0 < c := hreg.1
  have h1c_pos : 0 < 1 + c := by linarith
  have hdn_le : δn ≤ (1 + c) * (m : ℝ) / (n : ℝ) :=
    criticalRadius_le_one_add_mul_statDim_div hn M.mu_nonneg M.summable_mu M.mu_zero_pos hreg
  have hndn_div : (n : ℝ) * δn / (m : ℝ) ≤ 1 + c := by
    rw [div_le_iff₀ hm_pos]
    have h := (le_div_iff₀ hn_pos).mp hdn_le
    linarith
  set c₀ : ℝ := min 1 (|σ| / (2 * Real.sqrt (1 + c)))
  have hc₀_nn : 0 ≤ c₀ := le_min zero_le_one (by positivity)
  have hc₀_le_one : c₀ ≤ 1 := min_le_left _ _
  have hc₀_sq_eq : c₀ ^ 2 = min 1 (σ ^ 2 / (4 * (1 + c))) := by
    dsimp only [c₀]
    rcases le_total 1 (|σ| / (2 * Real.sqrt (1 + c))) with hle | hle
    · have hsq : 1 ≤ σ ^ 2 / (4 * (1 + c)) := by
        have h1 := pow_le_pow_left₀ zero_le_one hle 2
        rw [one_pow, div_pow, sq_abs, mul_pow, Real.sq_sqrt h1c_pos.le] at h1
        convert h1 using 2
        ring
      rw [min_eq_left hle, min_eq_left hsq, one_pow]
    · have hsq : σ ^ 2 / (4 * (1 + c)) ≤ 1 := by
        have h1 := pow_le_pow_left₀ (by positivity) hle 2
        rw [one_pow, div_pow, sq_abs, mul_pow, Real.sq_sqrt h1c_pos.le] at h1
        convert h1 using 2
        ring
      rw [min_eq_right hle, min_eq_right hsq, div_pow, sq_abs, mul_pow, Real.sq_sqrt h1c_pos.le]
      ring
  set η : ℝ := c₀ * Real.sqrt (δn / (m : ℝ))
  have hμ_ge : ∀ j : Fin m, δn ≤ M.μ j.1 := fun j ↦
    statDim_mem M.summable_mu hdn_pos j.1 j.2
  have hμ_pos : ∀ j : Fin m, 0 < M.μ j.1 := fun j ↦ lt_of_lt_of_le hdn_pos (hμ_ge j)
  let gVec : (Fin m → Bool) → H := fun u ↦
    ∑ j : Fin m,
      ((c₀ / Real.sqrt (m : ℝ)) * (if u j then (1 : ℝ) else -1) *
        Real.sqrt (δn / M.μ j.1)) • M.rkhsEigVec ⟨j.1, hμ_pos j⟩
  have hgVec_mem : ∀ u : Fin m → Bool, gVec u ∈ rkhsUnitBall H := fun u ↦ by
    rw [mem_rkhsUnitBall_iff]
    let coeff : Fin m → ℝ := fun j ↦
      (c₀ / Real.sqrt (m : ℝ)) * (if u j then (1 : ℝ) else -1) * Real.sqrt (δn / M.μ j.1)
    have hg_eq : gVec u = ∑ j : Fin m, coeff j • M.rkhsEigVec ⟨j.1, hμ_pos j⟩ := rfl
    have hon := orthonormal_iff_ite.mp M.orthonormal_rkhsEigVec
    have hnorm_sq : ‖gVec u‖ ^ 2 = ∑ j : Fin m, (coeff j) ^ 2 := by
      calc ‖gVec u‖ ^ 2 = ⟪gVec u, gVec u⟫_ℝ := (real_inner_self_eq_norm_sq _).symm
        _ = ∑ j : Fin m, ∑ k : Fin m,
              ⟪coeff j • M.rkhsEigVec ⟨j.1, hμ_pos j⟩,
                coeff k • M.rkhsEigVec ⟨k.1, hμ_pos k⟩⟫_ℝ := by
            rw [hg_eq, sum_inner]
            exact Finset.sum_congr rfl fun j _ ↦ inner_sum _ _ _
        _ = ∑ j : Fin m, (coeff j) ^ 2 := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            have hcongr : ∀ k ∈ (Finset.univ : Finset (Fin m)),
                ⟪coeff j • M.rkhsEigVec ⟨j.1, hμ_pos j⟩,
                  coeff k • M.rkhsEigVec ⟨k.1, hμ_pos k⟩⟫_ℝ =
                if j = k then (coeff j) ^ 2 else 0 := fun k _ ↦ by
              rw [real_inner_smul_left, real_inner_smul_right,
                hon ⟨j.1, hμ_pos j⟩ ⟨k.1, hμ_pos k⟩]
              by_cases hjk : j = k
              · subst hjk; simp [sq]
              · have hne : (⟨j.1, hμ_pos j⟩ : {i : ℕ // 0 < M.μ i}) ≠ ⟨k.1, hμ_pos k⟩ :=
                  fun h ↦ hjk (Fin.ext (Subtype.mk.inj h))
                simp [hjk, hne]
            rw [Finset.sum_congr rfl hcongr, Finset.sum_ite_eq, ite_eq_left (Finset.mem_univ j)]
    rw [hnorm_sq]
    have hle_each : ∀ j : Fin m, (coeff j) ^ 2 ≤ c₀ ^ 2 / (m : ℝ) := fun j ↦ by
      dsimp only [coeff]
      have hsign : (if u j then (1 : ℝ) else -1) ^ 2 = 1 := by cases u j <;> norm_num
      have hrat_le : δn / M.μ j.1 ≤ 1 := (div_le_one (hμ_pos j)).mpr (hμ_ge j)
      have hrat_nn : 0 ≤ δn / M.μ j.1 := div_nonneg hdn_pos.le (hμ_pos j).le
      calc ((c₀ / Real.sqrt (m : ℝ)) * (if u j then (1 : ℝ) else -1) *
              Real.sqrt (δn / M.μ j.1)) ^ 2
          = (c₀ ^ 2 / (Real.sqrt (m : ℝ)) ^ 2) *
              (if u j then (1 : ℝ) else -1) ^ 2 * (Real.sqrt (δn / M.μ j.1)) ^ 2 := by ring
        _ = (c₀ ^ 2 / (m : ℝ)) * (δn / M.μ j.1) := by
            rw [Real.sq_sqrt hm_pos.le, hsign, mul_one, Real.sq_sqrt hrat_nn]
        _ ≤ (c₀ ^ 2 / (m : ℝ)) * 1 := mul_le_mul_of_nonneg_left hrat_le (by positivity)
        _ = c₀ ^ 2 / (m : ℝ) := mul_one _
    calc ∑ j : Fin m, (coeff j) ^ 2
        ≤ ∑ _j : Fin m, c₀ ^ 2 / (m : ℝ) := Finset.sum_le_sum fun j _ ↦ hle_each j
      _ = (m : ℝ) * (c₀ ^ 2 / (m : ℝ)) := by simp [nsmul_eq_mul]
      _ = c₀ ^ 2 := mul_div_cancel₀ _ hm_pos.ne'
      _ ≤ 1 := by nlinarith [hc₀_nn, hc₀_le_one]
  let θ : (Fin m → Bool) → ↥(rkhsUnitBall H) := fun u ↦ ⟨gVec u, hgVec_mem u⟩
  let ψ : Fin m → ↥𝒳 → ℝ := fun j ↦ M.φ j.1
  have hψ_lp : ∀ j : Fin m, MemLp (ψ j) 2 ρ := fun j ↦ M.phi_memLp j.1
  have hψ_orth : Orthonormal ℝ (fun j : Fin m ↦ (hψ_lp j).toLp (ψ j)) := by
    rw [orthonormal_iff_ite]
    intro j k
    have h := orthonormal_iff_ite.mp M.phi_orthonormal j.1 k.1
    simpa [Fin.ext_iff] using h
  have hθ_eval : ∀ (u : Fin m → Bool) (x : ↥𝒳),
      rkhsBallEval H (θ u, x) = η * ∑ j : Fin m, (if u j then (1 : ℝ) else -1) * ψ j x := by
    intro u x
    dsimp only [rkhsBallEval, θ, gVec, η, ψ]
    rw [← RKHS.eval_apply, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_smul, RKHS.eval_apply, smul_eq_mul, M.rkhsEigVec_apply]
    have hμj_pos : 0 < M.μ j.1 := hμ_pos j
    rw [Real.sqrt_div hdn_pos.le, Real.sqrt_div hdn_pos.le]
    have hsr_μ : Real.sqrt (M.μ j.1) ≠ 0 := (Real.sqrt_pos.mpr hμj_pos).ne'
    have hsr_m : Real.sqrt (m : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hm_pos).ne'
    field_simp [hsr_μ, hsr_m]
  have hb : 2 * (n : ℝ) * η ^ 2 / |σ| ^ 2 ≤ 1 / 2 := by
    have hη_sq : η ^ 2 = c₀ ^ 2 * (δn / (m : ℝ)) := by
      dsimp only [η]
      rw [mul_pow, Real.sq_sqrt (div_nonneg hdn_pos.le hm_pos.le)]
    have hc₀_ub : c₀ ^ 2 ≤ |σ| ^ 2 / (4 * (1 + c)) := by
      have h1 : c₀ ≤ |σ| / (2 * Real.sqrt (1 + c)) := min_le_right _ _
      have h2 := pow_le_pow_left₀ hc₀_nn h1 2
      rw [div_pow, mul_pow, Real.sq_sqrt h1c_pos.le] at h2
      convert h2 using 1
      ring
    rw [hη_sq]
    calc 2 * (n : ℝ) * (c₀ ^ 2 * (δn / (m : ℝ))) / |σ| ^ 2
        = (2 * c₀ ^ 2 / |σ| ^ 2) * ((n : ℝ) * δn / (m : ℝ)) := by ring
      _ ≤ (2 * c₀ ^ 2 / |σ| ^ 2) * (1 + c) :=
          mul_le_mul_of_nonneg_left hndn_div (by positivity)
      _ ≤ (2 * (|σ| ^ 2 / (4 * (1 + c))) / |σ| ^ 2) * (1 + c) := by
          gcongr
      _ = 1 / 2 := by
          field_simp [hσ.ne', h1c_pos.ne']
          ring
  have hassouad := assouad_orthonormal_minimaxRisk_ge (measurable_rkhsBallEval H M)
    (memLp_rkhsBallEval H M) hσ (by positivity) hψ_lp hψ_orth θ hθ_eval hb
  dsimp only at hassouad
  rw [hv_eq] at hassouad
  refine le_trans ?_ hassouad
  refine ENNReal.ofReal_le_ofReal ?_
  have hη_sq : η ^ 2 = c₀ ^ 2 * (δn / (m : ℝ)) := by
    dsimp only [η]
    rw [mul_pow, Real.sq_sqrt (div_nonneg hdn_pos.le hm_pos.le)]
  rw [hη_sq, ← hc₀_sq_eq]
  field_simp [hm_pos.ne']
  linarith

/-- Specialization of `rkhsUnitBall_minimaxRisk_lower_bound` to the hypothesis
`128 * Real.log 2 ≤ statDim M.μ δ_n` of `main.tex` line 555. -/
theorem rkhsUnitBall_minimaxRisk_lower_bound_of_log_two [MeasurableSpace ↥𝒳] [BorelSpace ↥𝒳]
    {ρ : Measure ↥𝒳} [IsProbabilityMeasure ρ]
    (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H ↥𝒳 ℝ]
    [MeasurableSpace H] [BorelSpace H]
    {n : ℕ} (hn : 0 < n) (M : HasMercerDecomposition ρ H) {c : ℝ}
    (hreg : IsRegularKernel M.μ (criticalRadius hn M.mu_nonneg M.summable_mu M.mu_zero_pos) c)
    (hlog : 128 * Real.log 2 ≤
      (statDim M.μ (criticalRadius hn M.mu_nonneg M.summable_mu M.mu_zero_pos) : ℝ))
    (σ : ℝ) :
    let δn := criticalRadius hn M.mu_nonneg M.summable_mu M.mu_zero_pos
    let v : ℝ≥0 := ⟨σ ^ 2, sq_nonneg σ⟩
    ENNReal.ofReal ((1 / 4) * min 1 (σ ^ 2 / (4 * (1 + c))) * δn) ≤
      minimaxRisk (l2PredLoss (memLp_rkhsBallEval H M))
        (gaussianRegSampleKernel ρ v (measurable_rkhsBallEval H M) n) := by
  refine rkhsUnitBall_minimaxRisk_lower_bound H hn M hreg ?_ σ
  have h2 := Real.log_two_gt_d9
  norm_num at h2
  have h1 : (1 : ℝ) ≤
      (statDim M.μ (criticalRadius hn M.mu_nonneg M.summable_mu M.mu_zero_pos) : ℝ) :=
    by linarith
  exact_mod_cast h1

/-- **Random-design minimax lower bound over linear predictors** (`main.tex`, line 559): when
`popCovMatrix ρ` is positive definite, the minimax $L^2(\rho)$ prediction risk over
`EuclideanSpace ℝ (Fin d)` is at least `(1 / 16) * σ ^ 2 * (d / n)`. -/
theorem linear_minimaxRisk_lower_bound [MeasurableSpace ↥𝒳] [BorelSpace ↥𝒳]
    {ρ : Measure ↥𝒳} [IsProbabilityMeasure ρ]
    {n : ℕ} (hn : 0 < n)
    (hX2 : Integrable (fun x : ↥𝒳 ↦ ‖(x : EuclideanSpace ℝ (Fin d))‖ ^ 2) ρ)
    (hSigma : (popCovMatrix ρ).PosDef) (σ : ℝ) :
    let v : ℝ≥0 := ⟨σ ^ 2, sq_nonneg σ⟩
    ENNReal.ofReal ((1 / 16) * σ ^ 2 * ((d : ℝ) / (n : ℝ))) ≤
      minimaxRisk (l2PredLoss (memLp_linearEval hX2))
        (gaussianRegSampleKernel ρ v measurable_linearEval n) := by
  intro v
  by_cases hσ0 : σ = 0
  · subst hσ0
    simp
  have hσ : 0 < |σ| := abs_pos.mpr hσ0
  have hv_eq : (⟨|σ| ^ 2, sq_nonneg |σ|⟩ : ℝ≥0) = v := by
    ext; simp [v, sq_abs]
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hH : (popCovMatrix ρ).IsHermitian := hSigma.isHermitian
  let eig : Fin d → ℝ := hH.eigenvalues
  let uBasis : Fin d → EuclideanSpace ℝ (Fin d) := fun j ↦ hH.eigenvectorBasis j
  have heig_pos : ∀ j : Fin d, 0 < eig j := fun j ↦ hSigma.eigenvalues_pos j
  let αBasis : Fin d → EuclideanSpace ℝ (Fin d) :=
    fun j ↦ (Real.sqrt (eig j))⁻¹ • uBasis j
  have hcov_quad : ∀ a b : EuclideanSpace ℝ (Fin d),
      ∫ x : ↥𝒳, ⟪(x : EuclideanSpace ℝ (Fin d)), a⟫_ℝ *
        ⟪(x : EuclideanSpace ℝ (Fin d)), b⟫_ℝ ∂ρ =
      a.ofLp ⬝ᵥ (popCovMatrix ρ *ᵥ b.ofLp) := fun a b ↦ by
    have hint_coord : ∀ j k : Fin d, Integrable (fun x : ↥𝒳 ↦
        (a.ofLp j * b.ofLp k) * ((x : EuclideanSpace ℝ (Fin d)) j *
          (x : EuclideanSpace ℝ (Fin d)) k)) ρ := fun j k ↦ by
      have hcont : Continuous (fun x : ↥𝒳 ↦ (x : EuclideanSpace ℝ (Fin d)) j *
          (x : EuclideanSpace ℝ (Fin d)) k) :=
        ((PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) j).comp continuous_subtype_val).mul
          ((PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) k).comp continuous_subtype_val)
      refine (Integrable.mono' hX2 hcont.aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)).const_mul _
      rw [Real.norm_eq_abs, abs_mul, sq]
      have hj : |(x : EuclideanSpace ℝ (Fin d)) j| ≤ ‖(x : EuclideanSpace ℝ (Fin d))‖ := by
        simpa only [Real.norm_eq_abs] using
          PiLp.norm_apply_le (p := 2) (x : EuclideanSpace ℝ (Fin d)) j
      have hk : |(x : EuclideanSpace ℝ (Fin d)) k| ≤ ‖(x : EuclideanSpace ℝ (Fin d))‖ := by
        simpa only [Real.norm_eq_abs] using
          PiLp.norm_apply_le (p := 2) (x : EuclideanSpace ℝ (Fin d)) k
      exact mul_le_mul hj hk (abs_nonneg _) (norm_nonneg _)
    have hfn : (fun x : ↥𝒳 ↦ ⟪(x : EuclideanSpace ℝ (Fin d)), a⟫_ℝ *
          ⟪(x : EuclideanSpace ℝ (Fin d)), b⟫_ℝ) =
        fun x : ↥𝒳 ↦ ∑ j : Fin d, ∑ k : Fin d, (a.ofLp j * b.ofLp k) *
          ((x : EuclideanSpace ℝ (Fin d)) j * (x : EuclideanSpace ℝ (Fin d)) k) := by
      ext x
      rw [PiLp.inner_apply, PiLp.inner_apply, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp only [RCLike.inner_apply, conj_trivial]
      ring
    rw [hfn, integral_finsetSum _ fun j _ ↦ integrable_finsetSum _ fun k _ ↦ hint_coord j k]
    simp only [dotProduct, Matrix.mulVec, popCovMatrix_def, Matrix.of_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [integral_finsetSum _ fun k _ ↦ hint_coord j k, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [integral_const_mul]
    ring
  let ψ : Fin d → ↥𝒳 → ℝ := fun j x ↦ ⟪(x : EuclideanSpace ℝ (Fin d)), αBasis j⟫_ℝ
  have hψ_lp : ∀ j : Fin d, MemLp (ψ j) 2 ρ := fun j ↦
    memLp_linear_of_integrable_sq hX2 (αBasis j)
  have hψ_orth : Orthonormal ℝ (fun j : Fin d ↦ (hψ_lp j).toLp (ψ j)) := by
    rw [orthonormal_iff_ite]
    intro j k
    rw [L2.inner_def]
    have hae : (fun x : ↥𝒳 ↦ ⟪(hψ_lp j).toLp (ψ j) x, (hψ_lp k).toLp (ψ k) x⟫_ℝ) =ᵐ[ρ]
        fun x ↦ ψ j x * ψ k x := by
      filter_upwards [(hψ_lp j).coeFn_toLp, (hψ_lp k).coeFn_toLp] with x hxj hxk
      rw [hxj, hxk, RCLike.inner_apply, conj_trivial, mul_comm]
    rw [integral_congr_ae hae]
    dsimp only [ψ]
    rw [hcov_quad (αBasis j) (αBasis k)]
    have hmul_eig : popCovMatrix ρ *ᵥ (uBasis k).ofLp = eig k • (uBasis k).ofLp :=
      hH.mulVec_eigenvectorBasis k
    dsimp only [αBasis]
    have hofLp : ∀ i : Fin d, ((Real.sqrt (eig i))⁻¹ • uBasis i).ofLp =
        (Real.sqrt (eig i))⁻¹ • (uBasis i).ofLp := fun _ ↦ rfl
    rw [hofLp j, hofLp k, Matrix.mulVec_smul, hmul_eig, smul_dotProduct, dotProduct_smul,
      dotProduct_smul, smul_eq_mul, smul_eq_mul, smul_eq_mul]
    have hu_orth : (uBasis j).ofLp ⬝ᵥ (uBasis k).ofLp = if j = k then 1 else 0 := by
      have h1 := orthonormal_iff_ite.mp hH.eigenvectorBasis.orthonormal j k
      rwa [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm] at h1
    rw [hu_orth]
    by_cases hjk : j = k
    · subst hjk
      have hsr : Real.sqrt (eig j) ≠ 0 := (Real.sqrt_pos.mpr (heig_pos j)).ne'
      have hsq : Real.sqrt (eig j) * Real.sqrt (eig j) = eig j :=
        Real.mul_self_sqrt (heig_pos j).le
      simp only [↓reduceIte, mul_one]
      field_simp [hsr]
      linarith
    · simp [hjk]
  set η : ℝ := |σ| / (2 * Real.sqrt (n : ℝ))
  let θ : (Fin d → Bool) → EuclideanSpace ℝ (Fin d) :=
    fun u ↦ η • ∑ j : Fin d, (if u j then (1 : ℝ) else -1) • αBasis j
  have hθ_eval : ∀ (u : Fin d → Bool) (x : ↥𝒳),
      linearEval (θ u, x) = η * ∑ j : Fin d, (if u j then (1 : ℝ) else -1) * ψ j x := by
    intro u x
    dsimp only [linearEval, θ, ψ]
    rw [inner_smul_right, inner_sum]
    congr 1
    exact Finset.sum_congr rfl fun j _ ↦ inner_smul_right _ _ _
  have hb : 2 * (n : ℝ) * η ^ 2 / |σ| ^ 2 ≤ 1 / 2 := by
    dsimp only [η]
    rw [div_pow, mul_pow, Real.sq_sqrt hn_pos.le]
    field_simp [hσ.ne', hn_pos.ne']
    norm_num
  have hassouad := assouad_orthonormal_minimaxRisk_ge measurable_linearEval
    (memLp_linearEval hX2) hσ (by positivity) hψ_lp hψ_orth θ hθ_eval hb
  dsimp only at hassouad
  rw [hv_eq] at hassouad
  refine le_trans ?_ hassouad
  refine ENNReal.ofReal_le_ofReal ?_
  dsimp only [η]
  rw [div_pow, sq_abs, mul_pow, Real.sq_sqrt hn_pos.le]
  field_simp [hn_pos.ne']
  linarith

/-- Monotonicity of `minimaxRisk` under parameter-space re-indexing when observation kernels and
losses agree pointwise along `ι : Θ₁ → Θ₂`. -/
private lemma minimaxRisk_le_of_reindex {Θ₁ Θ₂ X Y : Type*}
    [MeasurableSpace Θ₁] [MeasurableSpace Θ₂] [MeasurableSpace X] [MeasurableSpace Y]
    {ℓ₁ : Θ₁ → Y → ℝ≥0∞} {ℓ₂ : Θ₂ → Y → ℝ≥0∞} {P₁ : Kernel Θ₁ X} {P₂ : Kernel Θ₂ X}
    (ι : Θ₁ → Θ₂) (hP : ∀ θ, P₁ θ = P₂ (ι θ)) (hℓ : ∀ θ y, ℓ₁ θ y ≤ ℓ₂ (ι θ) y) :
    minimaxRisk ℓ₁ P₁ ≤ minimaxRisk ℓ₂ P₂ := by
  rw [minimaxRisk_eq_iInf_iSup_estimatorRisk, minimaxRisk_eq_iInf_iSup_estimatorRisk]
  refine iInf₂_mono fun κ _ ↦ iSup_le fun θ ↦ ?_
  refine le_trans ?_ (le_iSup (fun θ₂ ↦ estimatorRisk ℓ₂ P₂ κ θ₂) (ι θ))
  rw [estimatorRisk_def, estimatorRisk_def, Kernel.comp_apply, Kernel.comp_apply, hP θ]
  exact lintegral_mono (hℓ θ)

/-- **Random-design minimax lower bound over the adaptive function class $\mathcal{F}$**
(`main.tex`, Remark *Minimax optimality*, lines 556–560): when $\Sigma \succ 0$ and the kernel is
`c`-regular with `1 ≤ d(δ_n)`, the minimax $L^2(\rho)$ prediction risk over
`EuclideanSpace ℝ (Fin d) × ↥(rkhsUnitBall H)` is bounded below by
`1 / 32 * σ ^ 2 * (d / n) + 1 / 8 * min 1 (σ ^ 2 / (4 * (1 + c))) * δ_n`. -/
theorem adaptiveModelClass_minimaxRisk_lower_bound [MeasurableSpace ↥𝒳] [BorelSpace ↥𝒳]
    {ρ : Measure ↥𝒳} [IsProbabilityMeasure ρ]
    (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H ↥𝒳 ℝ]
    [MeasurableSpace H] [BorelSpace H]
    {n : ℕ} (hn : 0 < n) (M : HasMercerDecomposition ρ H)
    (hX2 : Integrable (fun x : ↥𝒳 ↦ ‖(x : EuclideanSpace ℝ (Fin d))‖ ^ 2) ρ)
    (hSigma : (popCovMatrix ρ).PosDef) {c : ℝ}
    (hreg : IsRegularKernel M.μ (criticalRadius hn M.mu_nonneg M.summable_mu M.mu_zero_pos) c)
    (hm : 1 ≤ statDim M.μ (criticalRadius hn M.mu_nonneg M.summable_mu M.mu_zero_pos))
    (σ : ℝ) :
    let δn := criticalRadius hn M.mu_nonneg M.summable_mu M.mu_zero_pos
    let v : ℝ≥0 := ⟨σ ^ 2, sq_nonneg σ⟩
    ENNReal.ofReal ((1 / 32) * σ ^ 2 * ((d : ℝ) / (n : ℝ)) +
        (1 / 8) * min 1 (σ ^ 2 / (4 * (1 + c))) * δn) ≤
      minimaxRisk (l2PredLoss (memLp_adaptiveEval H M hX2))
        (gaussianRegSampleKernel ρ v (measurable_adaptiveEval H M) n) := by
  intro δn v
  have zero_mem_ball : (0 : H) ∈ rkhsUnitBall H := by rw [mem_rkhsUnitBall_iff]; simp
  let ιLin : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) × ↥(rkhsUnitBall H) :=
    fun α ↦ (α, ⟨0, zero_mem_ball⟩)
  let ιRkhs : ↥(rkhsUnitBall H) → EuclideanSpace ℝ (Fin d) × ↥(rkhsUnitBall H) :=
    fun g ↦ (0, g)
  have hLin_eval : ∀ α x, linearEval (α, x) = adaptiveEval H (ιLin α, x) := fun α x ↦ by
    simp [linearEval, adaptiveEval, ιLin]
  have hRkhs_eval : ∀ g x, rkhsBallEval H (g, x) = adaptiveEval H (ιRkhs g, x) := fun g x ↦ by
    simp [rkhsBallEval, adaptiveEval, ιRkhs]
  have hLin_le : minimaxRisk (l2PredLoss (memLp_linearEval hX2))
      (gaussianRegSampleKernel ρ v measurable_linearEval n) ≤
      minimaxRisk (l2PredLoss (memLp_adaptiveEval H M hX2))
        (gaussianRegSampleKernel ρ v (measurable_adaptiveEval H M) n) := by
    refine minimaxRisk_le_of_reindex ιLin (fun α ↦ ?_) (fun α y ↦ ?_)
    · rw [gaussianRegSampleKernel_apply, gaussianRegSampleKernel_apply]
      refine congrArg Measure.pi (funext fun _ ↦ ?_)
      rw [gaussianRegSingleKernel_apply, gaussianRegSingleKernel_apply]
      refine congrArg (ρ ⊗ₘ ·) (Kernel.ext fun x ↦ ?_)
      simp [hLin_eval α x]
    · have hlp : (memLp_linearEval hX2 α).toLp (fun x ↦ linearEval (α, x)) =
          (memLp_adaptiveEval H M hX2 (ιLin α)).toLp (fun x ↦ adaptiveEval H (ιLin α, x)) := by
        refine Lp.ext_iff.mpr ?_
        filter_upwards [(memLp_linearEval hX2 α).coeFn_toLp,
          (memLp_adaptiveEval H M hX2 (ιLin α)).coeFn_toLp] with x hx1 hx2
        rw [hx1, hx2, hLin_eval α x]
      rw [l2PredLoss_def, l2PredLoss_def, hlp]
  have hRkhs_le : minimaxRisk (l2PredLoss (memLp_rkhsBallEval H M))
      (gaussianRegSampleKernel ρ v (measurable_rkhsBallEval H M) n) ≤
      minimaxRisk (l2PredLoss (memLp_adaptiveEval H M hX2))
        (gaussianRegSampleKernel ρ v (measurable_adaptiveEval H M) n) := by
    refine minimaxRisk_le_of_reindex ιRkhs (fun g ↦ ?_) (fun g y ↦ ?_)
    · rw [gaussianRegSampleKernel_apply, gaussianRegSampleKernel_apply]
      refine congrArg Measure.pi (funext fun _ ↦ ?_)
      rw [gaussianRegSingleKernel_apply, gaussianRegSingleKernel_apply]
      refine congrArg (ρ ⊗ₘ ·) (Kernel.ext fun x ↦ ?_)
      simp [hRkhs_eval g x]
    · have hlp : (memLp_rkhsBallEval H M g).toLp (fun x ↦ rkhsBallEval H (g, x)) =
          (memLp_adaptiveEval H M hX2 (ιRkhs g)).toLp (fun x ↦ adaptiveEval H (ιRkhs g, x)) := by
        refine Lp.ext_iff.mpr ?_
        filter_upwards [(memLp_rkhsBallEval H M g).coeFn_toLp,
          (memLp_adaptiveEval H M hX2 (ιRkhs g)).coeFn_toLp] with x hx1 hx2
        rw [hx1, hx2, hRkhs_eval g x]
      rw [l2PredLoss_def, l2PredLoss_def, hlp]
  have hb1 := (linear_minimaxRisk_lower_bound hn hX2 hSigma σ).trans hLin_le
  have hb2 := (rkhsUnitBall_minimaxRisk_lower_bound H hn M hreg hm σ).trans hRkhs_le
  set A : ℝ := (1 / 16) * σ ^ 2 * ((d : ℝ) / (n : ℝ))
  set B : ℝ := (1 / 4) * min 1 (σ ^ 2 / (4 * (1 + c))) * δn
  rcases le_total A B with hAB | hBA
  · refine le_trans ?_ hb2
    refine ENNReal.ofReal_le_ofReal ?_
    dsimp only [A, B] at hAB ⊢
    linarith
  · refine le_trans ?_ hb1
    refine ENNReal.ofReal_le_ofReal ?_
    dsimp only [A, B] at hBA ⊢
    linarith

/-- Specialization of `adaptiveModelClass_minimaxRisk_lower_bound` under `128 * Real.log 2 ≤ d(δ_n)`
(`main.tex`, lines 555–560). -/
theorem adaptiveModelClass_minimaxRisk_lower_bound_of_log_two [MeasurableSpace ↥𝒳] [BorelSpace ↥𝒳]
    {ρ : Measure ↥𝒳} [IsProbabilityMeasure ρ]
    (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H ↥𝒳 ℝ]
    [MeasurableSpace H] [BorelSpace H]
    {n : ℕ} (hn : 0 < n) (M : HasMercerDecomposition ρ H)
    (hX2 : Integrable (fun x : ↥𝒳 ↦ ‖(x : EuclideanSpace ℝ (Fin d))‖ ^ 2) ρ)
    (hSigma : (popCovMatrix ρ).PosDef) {c : ℝ}
    (hreg : IsRegularKernel M.μ (criticalRadius hn M.mu_nonneg M.summable_mu M.mu_zero_pos) c)
    (hlog : 128 * Real.log 2 ≤
      (statDim M.μ (criticalRadius hn M.mu_nonneg M.summable_mu M.mu_zero_pos) : ℝ))
    (σ : ℝ) :
    let δn := criticalRadius hn M.mu_nonneg M.summable_mu M.mu_zero_pos
    let v : ℝ≥0 := ⟨σ ^ 2, sq_nonneg σ⟩
    ENNReal.ofReal ((1 / 32) * σ ^ 2 * ((d : ℝ) / (n : ℝ)) +
        (1 / 8) * min 1 (σ ^ 2 / (4 * (1 + c))) * δn) ≤
      minimaxRisk (l2PredLoss (memLp_adaptiveEval H M hX2))
        (gaussianRegSampleKernel ρ v (measurable_adaptiveEval H M) n) := by
  refine adaptiveModelClass_minimaxRisk_lower_bound H hn M hX2 hSigma hreg ?_ σ
  have h2 := Real.log_two_gt_d9
  norm_num at h2
  have h1 : (1 : ℝ) ≤
      (statDim M.μ (criticalRadius hn M.mu_nonneg M.summable_mu M.mu_zero_pos) : ℝ) :=
    by linarith
  exact_mod_cast h1

/-- Direct supremum-risk lower bound over `fStar ∈ adaptiveModelClass H ρ` for any measurable
estimator `est : (Fin n → ↥𝒳 × ℝ) → Lp ℝ 2 ρ`. -/
theorem adaptiveModelClass_iSup_risk_lower_bound [MeasurableSpace ↥𝒳] [BorelSpace ↥𝒳]
    {ρ : Measure ↥𝒳} [IsProbabilityMeasure ρ]
    (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H ↥𝒳 ℝ]
    [MeasurableSpace H] [BorelSpace H]
    {n : ℕ} (hn : 0 < n) (M : HasMercerDecomposition ρ H)
    (hX2 : Integrable (fun x : ↥𝒳 ↦ ‖(x : EuclideanSpace ℝ (Fin d))‖ ^ 2) ρ)
    (hSigma : (popCovMatrix ρ).PosDef) {c : ℝ}
    (hreg : IsRegularKernel M.μ (criticalRadius hn M.mu_nonneg M.summable_mu M.mu_zero_pos) c)
    (hm : 1 ≤ statDim M.μ (criticalRadius hn M.mu_nonneg M.summable_mu M.mu_zero_pos))
    (σ : ℝ) {est : (Fin n → ↥𝒳 × ℝ) → Lp ℝ 2 ρ} (hest : Measurable est) :
    let δn := criticalRadius hn M.mu_nonneg M.summable_mu M.mu_zero_pos
    let v : ℝ≥0 := ⟨σ ^ 2, sq_nonneg σ⟩
    ENNReal.ofReal ((1 / 32) * σ ^ 2 * ((d : ℝ) / (n : ℝ)) +
        (1 / 8) * min 1 (σ ^ 2 / (4 * (1 + c))) * δn) ≤
      ⨆ (fStar : ↥𝒳 → ℝ) (_ : fStar ∈ adaptiveModelClass H ρ)
        (hf_lp : MemLp fStar 2 ρ) (hf_meas : Measurable fStar),
        ∫⁻ z : Fin n → ↥𝒳 × ℝ,
          ENNReal.ofReal (‖est z - hf_lp.toLp fStar‖ ^ 2) ∂
            (Measure.pi fun _ : Fin n ↦ ρ ⊗ₘ gaussianPointKernel v hf_meas) := by
  intro δn v
  let κ : Kernel (Fin n → ↥𝒳 × ℝ) (Lp ℝ 2 ρ) := Kernel.deterministic est hest
  have h0 : ENNReal.ofReal ((1 / 32) * σ ^ 2 * ((d : ℝ) / (n : ℝ)) +
        (1 / 8) * min 1 (σ ^ 2 / (4 * (1 + c))) * δn) ≤
      minimaxRisk (l2PredLoss (memLp_adaptiveEval H M hX2))
        (gaussianRegSampleKernel ρ v (measurable_adaptiveEval H M) n) :=
    adaptiveModelClass_minimaxRisk_lower_bound H hn M hX2 hSigma hreg hm σ
  have hlb := (le_minimaxRisk_iff.mp h0) κ inferInstance
  refine hlb.trans (iSup_le fun θ ↦ ?_)
  let fθ : ↥𝒳 → ℝ := fun x ↦ adaptiveEval H (θ, x)
  have hfθ_mem : fθ ∈ adaptiveModelClass H ρ := adaptiveEval_mem_adaptiveModelClass H M hX2 θ
  have hfθ_lp : MemLp fθ 2 ρ := memLp_adaptiveEval H M hX2 θ
  have hfθ_meas : Measurable fθ :=
    (measurable_adaptiveEval H M).comp ((measurable_const (a := θ)).prodMk measurable_id)
  refine le_trans ?_ (le_iSup₂ fθ hfθ_mem)
  refine le_trans ?_ (le_iSup₂ hfθ_lp hfθ_meas)
  dsimp only [κ]
  rw [estimatorRisk_def, Kernel.deterministic_comp_eq_map, Kernel.map_apply _ hest,
    gaussianRegSampleKernel_apply]
  have hlaw : (Measure.pi fun _ : Fin n ↦
        gaussianRegSingleKernel ρ v (measurable_adaptiveEval H M) θ) =
      Measure.pi fun _ : Fin n ↦ ρ ⊗ₘ gaussianPointKernel v hfθ_meas :=
    congrArg Measure.pi (funext fun _ ↦
      gaussianRegSingleKernel_apply ρ v (measurable_adaptiveEval H M) θ)
  rw [hlaw,
    lintegral_map (by
      have hcont : Continuous (fun y : Lp ℝ 2 ρ ↦ ‖y - hfθ_lp.toLp fθ‖ ^ 2) :=
        ((continuous_id.sub continuous_const).norm.pow 2)
      exact ENNReal.continuous_ofReal.measurable.comp hcont.measurable) hest]
  rfl

end MinimaxLowerBounds

/-! ### Joint non-vacuity witness for minimax optimality -/

section MinimaxNonVacuity

private noncomputable def regWitnessMu (j : ℕ) : ℝ :=
  if j < 100 then 1 else (1 / 4 : ℝ) ^ (j - 100 + 1)

private lemma regWitnessMu_nonneg (j : ℕ) : 0 ≤ regWitnessMu j := by
  dsimp only [regWitnessMu]; split_ifs <;> positivity

private lemma regWitnessMu_antitone : Antitone regWitnessMu := by
  intro i j hij
  dsimp only [regWitnessMu]
  have hpow_le : ∀ m : ℕ, (1 / 4 : ℝ) ^ (m + 1) ≤ 1 / 4 := fun m ↦ by
    calc (1 / 4 : ℝ) ^ (m + 1) = (1 / 4 : ℝ) ^ m * (1 / 4 : ℝ) := pow_succ _ _
      _ ≤ 1 * (1 / 4 : ℝ) :=
          mul_le_mul_of_nonneg_right (pow_le_one₀ (by norm_num) (by norm_num)) (by norm_num)
      _ = 1 / 4 := one_mul _
  split_ifs
  · norm_num
  · omega
  · linarith [hpow_le (j - 100)]
  · have hpow : (1 / 4 : ℝ) ^ (j - 100 + 1) ≤ (1 / 4 : ℝ) ^ (i - 100 + 1) :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    exact hpow

private lemma regWitnessMu_hasSum_tail :
    HasSum (fun k : ℕ ↦ regWitnessMu (k + 100)) (1 / 3 : ℝ) := by
  have hgeom := (hasSum_geometric_of_lt_one (by norm_num)
    (by norm_num : (1 / 4 : ℝ) < 1)).mul_left (1 / 4 : ℝ)
  have heq : (1 / 4 : ℝ) * (1 - 1 / 4)⁻¹ = 1 / 3 := by norm_num
  rw [heq] at hgeom
  refine hgeom.congr_fun fun k ↦ ?_
  dsimp only [regWitnessMu]
  rw [ite_eq_right (by omega), Nat.add_sub_cancel, pow_succ']

private lemma regWitnessMu_hasSum : HasSum regWitnessMu (301 / 3 : ℝ) := by
  have hhead : ∑ j ∈ Finset.range 100, regWitnessMu j = 100 := by
    have hc : ∀ j ∈ Finset.range 100, regWitnessMu j = 1 := fun j hj ↦ by
      dsimp only [regWitnessMu]; exact ite_eq_left (Finset.mem_range.mp hj)
    rw [Finset.sum_congr rfl hc, Finset.sum_const, Finset.card_range]
    norm_num
  have hval : (301 / 3 : ℝ) - ∑ j ∈ Finset.range 100, regWitnessMu j = 1 / 3 := by
    rw [hhead]; norm_num
  rw [← hasSum_nat_add_iff' 100, hval]
  exact regWitnessMu_hasSum_tail

/-- Concrete compact-domain Mercer RKHS witness jointly satisfying `[IsProbabilityMeasure ρ]`,
`HasMercerDecomposition ρ H`, `(popCovMatrix ρ).PosDef`, `IsRegularKernel M.μ δ_n 1`, and
`128 * Real.log 2 ≤ statDim M.μ δ_n`, with strictly positive minimax risk over `adaptiveModelClass`.
-/
theorem minimax_optimality_joint_nonvacuity :
    ∃ (n d : ℕ) (hn : 0 < n) (𝒳 : Set (EuclideanSpace ℝ (Fin d))) (_ : MeasurableSpace ↥𝒳)
      (_ : BorelSpace ↥𝒳) (_ : CompactSpace ↥𝒳) (ρ : Measure ↥𝒳) (_ : IsProbabilityMeasure ρ)
      (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℝ H) (_ : CompleteSpace H)
      (_ : RKHS ℝ H ↥𝒳 ℝ) (_ : MeasurableSpace H) (_ : BorelSpace H)
      (M : HasMercerDecomposition ρ H)
      (hX2 : Integrable (fun x : ↥𝒳 ↦ ‖(x : EuclideanSpace ℝ (Fin d))‖ ^ 2) ρ),
      (popCovMatrix ρ).PosDef ∧
      IsRegularKernel M.μ (criticalRadius hn M.mu_nonneg M.summable_mu M.mu_zero_pos) 1 ∧
      128 * Real.log 2 ≤
        (statDim M.μ (criticalRadius hn M.mu_nonneg M.summable_mu M.mu_zero_pos) : ℝ) ∧
      0 < minimaxRisk (l2PredLoss (memLp_adaptiveEval H M hX2))
        (gaussianRegSampleKernel ρ 1 (measurable_adaptiveEval H M) n) := by
  let n : ℕ := 101
  have hn : 0 < n := by omega
  let w : ℕ → ℝ := fun k ↦ (1 / 2 : ℝ) ^ (k + 1)
  have hw_pos : ∀ k, 0 < w k := fun k ↦ by dsimp only [w]; positivity
  have hw_nn : ∀ k, 0 ≤ w k := fun k ↦ (hw_pos k).le
  have hw_sum : HasSum w 1 := by
    have h := (hasSum_geometric_of_lt_one (by norm_num) (by norm_num : (1 / 2 : ℝ) < 1)).mul_left
      (1 / 2 : ℝ)
    have heq : (1 / 2 : ℝ) * (1 - 1 / 2)⁻¹ = 1 := by norm_num
    rw [heq] at h
    simpa [w, pow_succ'] using h
  let μ : ℕ → ℝ := regWitnessMu
  have hμ_nn : ∀ j, 0 ≤ μ j := regWitnessMu_nonneg
  have hμ_anti : Antitone μ := regWitnessMu_antitone
  have hμ_pos : 0 < μ 0 := by simp [μ, regWitnessMu]
  have htend : Tendsto (fun k ↦ μ k / w k) atTop (𝓝 0) := by
    have ht_ev : ∀ k : ℕ, 100 ≤ k → μ k / w k = ((2 : ℝ) ^ 199) * (1 / 2 : ℝ) ^ k := fun k hk ↦ by
      rw [div_eq_iff (hw_pos k).ne']
      dsimp only [μ, regWitnessMu, w]
      rw [ite_eq_right (by omega)]
      have hexp : k + (k + 1) = 199 + 2 * (k - 100 + 1) := by omega
      calc (1 / 4 : ℝ) ^ (k - 100 + 1)
          = ((2 : ℝ) * (1 / 2 : ℝ)) ^ 199 * (((1 / 2 : ℝ) ^ 2) ^ (k - 100 + 1)) := by norm_num
        _ = (2 : ℝ) ^ 199 * ((1 / 2 : ℝ) ^ 199 * (1 / 2 : ℝ) ^ (2 * (k - 100 + 1))) := by
            rw [mul_pow, ← pow_mul, mul_assoc]
        _ = (2 : ℝ) ^ 199 * (1 / 2 : ℝ) ^ (k + (k + 1)) := by rw [← pow_add, ← hexp]
        _ = ((2 : ℝ) ^ 199 * (1 / 2 : ℝ) ^ k) * (1 / 2 : ℝ) ^ (k + 1) := by
            rw [pow_add]; ring
    have h0 : Tendsto (fun k : ℕ ↦ (1 / 2 : ℝ) ^ k) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    exact (by simpa [mul_zero] using h0.const_mul ((2 : ℝ) ^ 199) :
      Tendsto (fun k ↦ ((2 : ℝ) ^ 199) * (1 / 2 : ℝ) ^ k) atTop (𝓝 0)).congr'
      (eventually_atTop.mpr ⟨100, fun k hk ↦ (ht_ev k hk).symm⟩)
  let m𝒳 : MeasurableSpace ↥atomicCompactSet := borel ↥atomicCompactSet
  let hB : BorelSpace ↥atomicCompactSet := ⟨rfl⟩
  let _ := m𝒳
  let _ := hB
  let ρ := atomicMeasure m𝒳 w
  let _ := isProbabilityMeasure_atomicMeasure m𝒳 hw_nn hw_sum
  let _ : CompactSpace ↥atomicCompactSet := isCompact_iff_compactSpace.mp isCompact_atomicCompactSet
  let hk := posSemidef_atomicKernel w μ hw_nn hμ_nn
  let _ := hk.rkhs
  let H := hk.KolmogorovSpace
  let mH : MeasurableSpace H := borel H
  let hBH : BorelSpace H := ⟨rfl⟩
  let _ := mH
  let _ := hBH
  let M := atomicMercerDecomposition m𝒳 hB w μ hw_pos hw_sum hμ_nn hμ_anti hμ_pos htend
  have hX2 : Integrable (fun x : ↥atomicCompactSet ↦ ‖(x : EuclideanSpace ℝ (Fin 1))‖ ^ 2) ρ :=
    integrable_norm_sq_atomicMeasure m𝒳 hB hw_nn hw_sum
  have hSigma_pos : (popCovMatrix ρ).PosDef := by
    have hentry_pos : 0 < popCovMatrix ρ 0 0 := by
      rw [popCovMatrix_def, Matrix.of_apply]
      have hc0 : (atomicZero : EuclideanSpace ℝ (Fin 1)) 0 = 0 := rfl
      have hck : ∀ k : ℕ, (atomicPt k : EuclideanSpace ℝ (Fin 1)) 0 = (1 / 2 : ℝ) ^ k :=
        atomicVec_coord
      have hbd : ∀ x : ↥atomicCompactSet,
          |(x : EuclideanSpace ℝ (Fin 1)) 0 * (x : EuclideanSpace ℝ (Fin 1)) 0| ≤ 1 := fun x ↦ by
        rcases mem_atomicCompactSet_eq x with rfl | ⟨k, rfl⟩
        · rw [hc0, zero_mul, abs_zero]
          exact zero_le_one
        · rw [hck k, abs_of_nonneg (mul_self_nonneg _)]
          have hle : (1 / 2 : ℝ) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
          nlinarith [(by positivity : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ k)]
      have hint := integrable_atomicMeasure_of_bound m𝒳 hB hw_nn hw_sum hbd
      rw [hint.2]
      have hsum_term : Summable (fun k : ℕ ↦ w k *
          ((atomicPt k : EuclideanSpace ℝ (Fin 1)) 0 *
            (atomicPt k : EuclideanSpace ℝ (Fin 1)) 0)) := by
        refine Summable.of_nonneg_of_le (fun k ↦ mul_nonneg (hw_nn k) (mul_self_nonneg _))
          (fun k ↦ ?_) hw_sum.summable
        rw [hck k]
        have hle : (1 / 2 : ℝ) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
        have hsq : (1 / 2 : ℝ) ^ k * (1 / 2 : ℝ) ^ k ≤ 1 := by
          nlinarith [(by positivity : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ k)]
        exact mul_le_of_le_one_right (hw_nn k) hsq
      have h0_le := hsum_term.sum_le_tsum ({0} : Finset ℕ)
        fun k _ ↦ mul_nonneg (hw_nn k) (mul_self_nonneg _)
      simp only [Finset.sum_singleton, w, zero_add, pow_one, hck 0, pow_zero] at h0_le
      linarith
    refine Matrix.PosDef.of_dotProduct_mulVec_pos (popCovMatrix_posSemidef hX2).isHermitian ?_
    intro x hx
    have hx0 : x 0 ≠ 0 := fun h0 ↦ hx (funext fun i ↦ by fin_cases i; exact h0)
    simp only [star_trivial, dotProduct, Matrix.mulVec, Fin.sum_univ_one, Fin.isValue]
    have hsq : 0 < x 0 * x 0 := mul_self_pos.mpr hx0
    nlinarith
  set δn := criticalRadius hn M.mu_nonneg M.summable_mu M.mu_zero_pos
  have hδn_lt_one : δn < 1 := by
    have hkc_lt : kernelComplexity n M.μ 1 < 1 := by
      have hmin : ∀ j, min 1 (M.μ j) = regWitnessMu j := fun j ↦ by
        refine min_eq_right ?_
        change regWitnessMu j ≤ 1
        dsimp only [regWitnessMu]
        split_ifs
        · norm_num
        · exact pow_le_one₀ (by norm_num) (by norm_num)
      rw [kernelComplexity_def]
      simp_rw [hmin, regWitnessMu_hasSum.tsum_eq]
      dsimp only [n]
      rw [Real.sqrt_lt' zero_lt_one]
      norm_num
    by_contra hge
    rw [not_lt] at hge
    have hle :=
      (le_criticalRadius_iff hn M.mu_nonneg M.summable_mu M.mu_zero_pos zero_lt_one).mp hge
    linarith
  have hδn_gt_quarter : (1 / 4 : ℝ) < δn := by
    have hkc_gt : (1 / 4 : ℝ) < kernelComplexity n M.μ (1 / 4) := by
      rw [kernelComplexity_def, Real.lt_sqrt (by norm_num)]
      have hsum_min :=
        summable_min_eigenvalue M.mu_nonneg M.summable_mu (by norm_num : (0 : ℝ) ≤ 1 / 4)
      have h100 := hsum_min.sum_le_tsum (Finset.range 100)
        fun j _ ↦ le_min (by norm_num) (M.mu_nonneg j)
      have hcongr : ∀ j ∈ Finset.range 100, min (1 / 4 : ℝ) (M.μ j) = 1 / 4 := fun j hj ↦ by
        change min (1 / 4 : ℝ) (regWitnessMu j) = 1 / 4
        dsimp only [regWitnessMu]
        rw [ite_eq_left (Finset.mem_range.mp hj)]
        norm_num
      rw [Finset.sum_congr rfl hcongr, Finset.sum_const, Finset.card_range] at h100
      dsimp only [n]
      have hdiv : ((101 : ℕ) : ℝ)⁻¹ * ∑' j : ℕ, min (1 / 4 : ℝ) (M.μ j) ≥
          (101 : ℝ)⁻¹ * (100 * (1 / 4 : ℝ)) := by
        push_cast
        exact mul_le_mul_of_nonneg_left (by simpa using h100) (by norm_num)
      linarith
    by_contra hle
    rw [not_lt] at hle
    have hkc_le :=
      (criticalRadius_le_iff hn M.mu_nonneg M.summable_mu M.mu_zero_pos (by norm_num)).mp hle
    linarith
  have hstat : statDim M.μ δn = 100 := by
    have hdn_pos : 0 < δn := criticalRadius_pos hn M.mu_nonneg M.summable_mu M.mu_zero_pos
    have hge : 100 ≤ statDim M.μ δn := by
      rw [le_statDim_iff M.summable_mu hdn_pos]
      intro j hj
      change δn ≤ regWitnessMu j
      dsimp only [regWitnessMu]
      rw [ite_eq_left hj]
      exact hδn_lt_one.le
    have hlt : statDim M.μ δn < 101 := by
      by_contra h
      rw [not_lt] at h
      have h100 := statDim_mem M.summable_mu hdn_pos 100 (by omega)
      have hμ100 : M.μ 100 = 1 / 4 := by
        change regWitnessMu 100 = 1 / 4
        simp [regWitnessMu]
      linarith
    omega
  have hreg : IsRegularKernel M.μ δn 1 := by
    refine ⟨zero_lt_one, ?_, ?_⟩
    · rw [hstat]
      exact regWitnessMu_hasSum_tail.summable
    · rw [hstat, show (∑' k : ℕ, M.μ (k + 100)) = 1 / 3 from regWitnessMu_hasSum_tail.tsum_eq]
      push_cast
      linarith
  have hlog : 128 * Real.log 2 ≤ (statDim M.μ δn : ℝ) := by
    rw [hstat]
    have h2 := Real.log_two_lt_d9
    norm_num at h2 ⊢
    linarith
  have hlb : ENNReal.ofReal ((1 / 32) * (1 : ℝ) ^ 2 * (((1 : ℕ) : ℝ) / (n : ℝ)) +
        (1 / 8) * min 1 ((1 : ℝ) ^ 2 / (4 * (1 + 1))) * δn) ≤
      minimaxRisk (l2PredLoss (memLp_adaptiveEval H M hX2))
        (gaussianRegSampleKernel ρ 1 (measurable_adaptiveEval H M) n) := by
    have h :=
      adaptiveModelClass_minimaxRisk_lower_bound_of_log_two H hn M hX2 hSigma_pos hreg hlog 1
    dsimp only at h
    have hv1 : (⟨(1 : ℝ) ^ 2, sq_nonneg 1⟩ : ℝ≥0) = 1 := by ext; norm_num
    rwa [hv1] at h
  have hpos_rhs : (0 : ℝ≥0∞) < ENNReal.ofReal ((1 / 32) * (1 : ℝ) ^ 2 * (((1 : ℕ) : ℝ) / (n : ℝ)) +
      (1 / 8) * min 1 ((1 : ℝ) ^ 2 / (4 * (1 + 1))) * δn) := by
    rw [ENNReal.ofReal_pos]
    dsimp only [n]
    have hm_pos : (0 : ℝ) < min 1 ((1 : ℝ) ^ 2 / (4 * (1 + 1))) := by norm_num
    positivity
  exact ⟨n, 1, hn, atomicCompactSet, m𝒳, hB, inferInstance, ρ, inferInstance, H,
    inferInstance, inferInstance, inferInstance, hk.rkhs, mH, hBH, M, hX2, hSigma_pos, hreg,
    hlog, hpos_rhs.trans_le hlb⟩

end MinimaxNonVacuity

end Papers.arxiv_2605_11806
