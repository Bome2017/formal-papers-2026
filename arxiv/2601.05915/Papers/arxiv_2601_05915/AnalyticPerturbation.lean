module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matias Alvarado, Nicolás Arévalo-Hurtado,
   "The Lyapunov spectrum for Schneider map on $p\mathbb{Z}_p$", arXiv:2601.05915,
   https://arxiv.org/abs/2601.05915, DOI: https://doi.org/10.3934/dcds.2026169. Original paper
   copyright (c) 2027 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_05915.HolderTransferAlgebra

import PaperLib.Dynamics.ThermodynamicFormalism.LocalPressureDuality
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

/-!
# Real-Analytic Symbolic Pressure Perturbation and the Bowen–Pesin–Weiss Temperature Function

One-parameter real analyticity, convexity, and Ruelle's exact equilibrium derivative formula for
symbolic topological pressure on `Dynamics.OneSidedMarkovSpace (Dynamics.FullRel ι)`, together with
existence, uniqueness, two-parameter real analyticity, exact slope $-\mathcal{T}'(q)$, convexity,
and second-derivative nonnegativity of the Bowen–Pesin–Weiss multifractal temperature function
`Papers.arxiv_2601_05915.symbolicTemp` under standard Lean axioms.

## Main declarations
- One-parameter pressure perturbation & convexity:
  `Papers.arxiv_2601_05915.convexOn_sftTopologicalPressure_holder`,
  `Papers.arxiv_2601_05915.convexOn_sftTopologicalPressure_add_smul`,
  `Papers.arxiv_2601_05915.analyticAt_sftTopologicalPressure_add_smul`,
  `Papers.arxiv_2601_05915.analyticOnNhd_sftTopologicalPressure_add_smul`,
  `Papers.arxiv_2601_05915.hasDerivAt_sftTopologicalPressure_add_smul`.
- Bowen–Pesin–Weiss temperature function $\mathcal{T}(q)$:
  `Papers.arxiv_2601_05915.strictAnti_sftTopologicalPressure_neg_smul`,
  `Papers.arxiv_2601_05915.continuous_sftTopologicalPressure_neg_smul`,
  `Papers.arxiv_2601_05915.tendsto_sftTopologicalPressure_neg_smul_atBot`,
  `Papers.arxiv_2601_05915.tendsto_sftTopologicalPressure_neg_smul_atTop`,
  `Papers.arxiv_2601_05915.existsUnique_sftTopologicalPressure_neg_smul_eq_zero`,
  `Papers.arxiv_2601_05915.symbolicTemp`, `Papers.arxiv_2601_05915.symbolicTemp_spec`,
  `Papers.arxiv_2601_05915.symbolicTemp_eq_iff`,
  `Papers.arxiv_2601_05915.analyticAt_symbolicTemp`,
  `Papers.arxiv_2601_05915.analyticOnNhd_symbolicTemp`,
  `Papers.arxiv_2601_05915.hasDerivAt_symbolicTemp`,
  `Papers.arxiv_2601_05915.neg_deriv_symbolicTemp`,
  `Papers.arxiv_2601_05915.convexOn_symbolicTemp`,
  `Papers.arxiv_2601_05915.deriv_deriv_symbolicTemp_nonneg`,
  `Papers.arxiv_2601_05915.deriv_deriv_symbolicTemp_zero_nonneg`,
  `Papers.arxiv_2601_05915.symbolicTemp_one_eq_zero`,
  `Papers.arxiv_2601_05915.neg_deriv_symbolicTemp_nonneg`.

## Source correspondence
Corresponds to `arXiv:2601.05915` (`Lyapunov_scheinder.tex`):
- Section 3: Ruelle pressure derivative
  `hasDerivAt_sftTopologicalPressure_add_smul`, unique Bowen–Pesin–Weiss root `symbolicTemp`, real
  analyticity `analyticOnNhd_symbolicTemp`, normalization `symbolicTemp_one_eq_zero`, and convexity
  / second-derivative sign `convexOn_symbolicTemp`, `deriv_deriv_symbolicTemp_zero_nonneg`.
- Section 6.2 (`\label{Lemma3}` and proof of `\label{PrincipalPesinWeiss}`): exact multifractal
  slope $\alpha(q) = -\mathcal{T}'(q)$ (`neg_deriv_symbolicTemp`) and nonnegativity
  `neg_deriv_symbolicTemp_nonneg`.

## Formalization Notes
None.
-/

@[expose] public section

open Dynamics Filter Function MeasureTheory Set Topology
open scoped ContDiff

namespace Papers.arxiv_2601_05915

/-! ### 1. Eigenfunction Pressure Criterion and 1-Parameter Analytic Perturbation -/

section OneParameterPerturbation

private lemma sftTopologicalPressure_eq_log_of_pos_eigenfunction {ι : Type*} [Fintype ι]
    {T : ι → ι → Prop} [hne : Nonempty (OneSidedMarkovSpace T)]
    {ξ h : OneSidedMarkovSpace T → ℝ} {lam c₀ M : ℝ}
    (hlam : 0 < lam) (hc₀ : 0 < c₀) (hM : 0 < M)
    (hlo : ∀ x, c₀ ≤ h x) (hhi : ∀ x, h x ≤ M)
    (heig : ∀ x, sftTransferOp T ξ h x = lam * h x) :
    sftTopologicalPressure T ξ = Real.log lam := by
  have heig_iter : ∀ (n : ℕ) (x : OneSidedMarkovSpace T),
      (sftTransferOp T ξ)^[n] h x = lam ^ n * h x := fun n ↦ by
    induction n with
    | zero => intro _; simp
    | succ k ih =>
      intro x
      rw [Function.iterate_succ_apply', show (sftTransferOp T ξ)^[k] h = (lam ^ k) • h from
        funext ih, sftTransferOp_smul, heig x, pow_succ]; ring
  have hmono_iter : ∀ {φ₁ φ₂ : OneSidedMarkovSpace T → ℝ}, (∀ y, φ₁ y ≤ φ₂ y) →
      ∀ (n : ℕ) (x : OneSidedMarkovSpace T),
        (sftTransferOp T ξ)^[n] φ₁ x ≤ (sftTransferOp T ξ)^[n] φ₂ x := by
    intro φ₁ φ₂ hle n
    induction n with
    | zero => exact hle
    | succ k ih =>
      intro x; rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      exact sftTransferOp_mono ih x
  have hsmul_iter : ∀ (c : ℝ) (φ : OneSidedMarkovSpace T → ℝ) (n : ℕ) (x),
      (sftTransferOp T ξ)^[n] (c • φ) x = c * (sftTransferOp T ξ)^[n] φ x := by
    intro c φ n
    induction n with
    | zero => intro _; rfl
    | succ k ih =>
      intro x
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
        show (sftTransferOp T ξ)^[k] (c • φ) = c • (sftTransferOp T ξ)^[k] φ from funext ih,
        sftTransferOp_smul]
  have hZ : ∀ n : ℕ, (c₀ / M) * lam ^ n ≤ sftPartitionSum T ξ n ∧
      sftPartitionSum T ξ n ≤ (M / c₀) * lam ^ n := fun n ↦ by
    have hup : ∀ x, (sftTransferOp T ξ)^[n] (fun _ ↦ 1) x ≤ (M / c₀) * lam ^ n := fun x ↦ by
      have h2 := hmono_iter (φ₁ := fun _ ↦ 1) (φ₂ := c₀⁻¹ • h)
        (fun y ↦ by simp [inv_mul_eq_div, one_le_div hc₀, hlo y]) n x
      rw [hsmul_iter, heig_iter] at h2
      have : 0 ≤ c₀⁻¹ * lam ^ n := by positivity
      nlinarith [hhi x, show c₀⁻¹ * (lam ^ n * h x) = (c₀⁻¹ * lam ^ n) * h x by ring,
        show (M / c₀) * lam ^ n = (c₀⁻¹ * lam ^ n) * M by ring]
    have hdn : ∀ x, (c₀ / M) * lam ^ n ≤ (sftTransferOp T ξ)^[n] (fun _ ↦ 1) x := fun x ↦ by
      have h2 := hmono_iter (φ₁ := M⁻¹ • h) (φ₂ := fun _ ↦ 1)
        (fun y ↦ by simp [inv_mul_eq_div, div_le_one hM, hhi y]) n x
      rw [hsmul_iter, heig_iter] at h2
      have : 0 ≤ M⁻¹ * lam ^ n := by positivity
      nlinarith [hlo x, show M⁻¹ * (lam ^ n * h x) = (M⁻¹ * lam ^ n) * h x by ring,
        show (c₀ / M) * lam ^ n = (M⁻¹ * lam ^ n) * c₀ by ring]
    let x₀ := hne.some; rw [sftPartitionSum_def]
    exact ⟨(hdn x₀).trans (le_csSup ⟨_, by rintro _ ⟨x, rfl⟩; exact hup x⟩ ⟨x₀, rfl⟩),
      csSup_le ⟨_, ⟨x₀, rfl⟩⟩ fun _ ⟨x, hr⟩ ↦ hr ▸ hup x⟩
  have hlog : ∀ (c : ℝ), 0 < c → ∀ {n : ℕ}, 1 ≤ n →
      Real.log (c * lam ^ n) / (n : ℝ) = Real.log c / (n : ℝ) + Real.log lam := by
    intro c hc n hn; have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [Real.log_mul hc.ne' (pow_pos hlam n).ne', Real.log_pow, add_div,
      mul_div_cancel_left₀ _ hn0]
  have ht : ∀ c : ℝ,
      Tendsto (fun n : ℕ ↦ c / (n : ℝ) + Real.log lam) atTop (𝓝 (Real.log lam)) := fun c ↦ by
    simpa [zero_add] using (tendsto_const_nhds (x := c).div_atTop tendsto_natCast_atTop_atTop).add
      tendsto_const_nhds
  exact sftTopologicalPressure_eq_of_tendsto (tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (ht (Real.log (c₀ / M))) (ht (Real.log (M / c₀)))
    (eventually_atTop.mpr ⟨1, fun n hn ↦ by
      rw [← hlog _ (div_pos hc₀ hM) hn]
      exact div_le_div_of_nonneg_right (Real.log_le_log (mul_pos (div_pos hc₀ hM)
        (pow_pos hlam n)) (hZ n).1) (Nat.cast_nonneg n)⟩)
    (eventually_atTop.mpr ⟨1, fun n hn ↦ by
      rw [← hlog _ (div_pos hM hc₀) hn]
      exact div_le_div_of_nonneg_right (Real.log_le_log (lt_of_lt_of_le
        (mul_pos (div_pos hc₀ hM) (pow_pos hlam n)) (hZ n).1) (hZ n).2)
        (Nat.cast_nonneg n)⟩))

private lemma sftTransferOp_exp_mul_eq_add {ι : Type*} [Fintype ι] {T : ι → ι → Prop}
    (φ₀ δ g : OneSidedMarkovSpace T → ℝ) (x : OneSidedMarkovSpace T) :
    sftTransferOp T φ₀ (fun y ↦ Real.exp (δ y) * g y) x = sftTransferOp T (φ₀ + δ) g x := by
  rw [sftTransferOp_apply, sftTransferOp_apply, sftBranchTransferOp_def, sftBranchTransferOp_def]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  by_cases hx : x ∈ oneSidedBranchDomain T a
  · rw [branchWeight_of_mem hx, branchWeight_of_mem hx, Pi.add_apply, Real.exp_add, mul_assoc]
  · rw [branchWeight_of_notMem hx, branchWeight_of_notMem hx, zero_mul, zero_mul]

/-- **Convexity of symbolic topological pressure** on the space of $\theta$-Hölder potentials
($\theta \in (0, 1)$) over `Dynamics.OneSidedMarkovSpace (Dynamics.FullRel ι)`. -/
theorem convexOn_sftTopologicalPressure_holder {ι : Type*} [Fintype ι] [Nonempty ι]
    {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) :
    ConvexOn ℝ {f : OneSidedMarkovSpace (FullRel ι) → ℝ | IsOneSidedHolder θ f}
      (sftTopologicalPressure (FullRel ι)) := by
  classical
  let _ : TopologicalSpace ι := ⊥; have : DiscreteTopology ι := ⟨rfl⟩
  let _ : MeasurableSpace ι := ⊤; have : DiscreteMeasurableSpace ι := ⟨fun _ ↦ trivial⟩
  refine ⟨fun f₁ hf₁ f₂ hf₂ a b _ _ _ ↦ (hf₁.smul a).add (hf₂.smul b),
    fun f₁ hf₁ f₂ hf₂ a b ha hb hab ↦ ?_⟩
  obtain ⟨ν, ⟨hν_prob, hν_mp, hν_fe⟩, _⟩ := existsUnique_oneSided_equilibrium
    isPrimitive_transitionMatrix_fullRel hθ0 hθ1 ((hf₁.smul a).add (hf₂.smul b))
  set σ := oneSidedMarkovShift (FullRel ι)
  have hf₁_int : Integrable f₁ ν := hf₁.integrable hθ1 ν
  have hf₂_int : Integrable f₂ ν := hf₂.integrable hθ1 ν
  have hfe_comb : measureFreeEnergy σ (a • f₁ + b • f₂) ν =
      a * measureFreeEnergy σ f₁ ν + b * measureFreeEnergy σ f₂ ν := by
    rw [measureFreeEnergy_def, measureFreeEnergy_def, measureFreeEnergy_def]
    have hint : (∫ x, (a • f₁ + b • f₂) x ∂ν) = a * (∫ x, f₁ x ∂ν) + b * (∫ x, f₂ x ∂ν) := by
      change (∫ x, a * f₁ x + b * f₂ x ∂ν) = _
      rw [integral_add (hf₁_int.const_mul a) (hf₂_int.const_mul b),
        integral_const_mul, integral_const_mul]
    rw [hint]
    calc (kolmogorovSinaiEntropy σ ν).toReal + (a * ∫ x, f₁ x ∂ν + b * ∫ x, f₂ x ∂ν)
        = (a + b) * (kolmogorovSinaiEntropy σ ν).toReal +
            (a * ∫ x, f₁ x ∂ν + b * ∫ x, f₂ x ∂ν) := by rw [hab, one_mul]
      _ = a * ((kolmogorovSinaiEntropy σ ν).toReal + ∫ x, f₁ x ∂ν) +
          b * ((kolmogorovSinaiEntropy σ ν).toReal + ∫ x, f₂ x ∂ν) := by ring
  rw [← hν_fe, hfe_comb, smul_eq_mul, smul_eq_mul]
  exact add_le_add
    (mul_le_mul_of_nonneg_left (measureFreeEnergy_oneSided_le_sftTopologicalPressure
      isPrimitive_transitionMatrix_fullRel hθ0 hθ1 hf₁ hν_mp) ha)
    (mul_le_mul_of_nonneg_left (measureFreeEnergy_oneSided_le_sftTopologicalPressure
      isPrimitive_transitionMatrix_fullRel hθ0 hθ1 hf₂ hν_mp) hb)

/-- **One-parameter convexity of symbolic topological pressure**:
$t \mapsto P_{\mathrm{FullRel}\,\iota}(\varphi + t \psi)$ is convex on $\mathbb{R}$. -/
theorem convexOn_sftTopologicalPressure_add_smul {ι : Type*} [Fintype ι] [Nonempty ι]
    {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1)
    {φ ψ : OneSidedMarkovSpace (FullRel ι) → ℝ}
    (hφ : IsOneSidedHolder θ φ) (hψ : IsOneSidedHolder θ ψ) :
    ConvexOn ℝ Set.univ
      (fun t : ℝ ↦ sftTopologicalPressure (FullRel ι) (φ + t • ψ)) := by
  have hconv := convexOn_sftTopologicalPressure_holder (ι := ι) hθ0 hθ1
  refine ⟨convex_univ, fun t₁ _ t₂ _ a b ha hb hab ↦ ?_⟩
  have hlin : φ + (a • t₁ + b • t₂) • ψ = a • (φ + t₁ • ψ) + b • (φ + t₂ • ψ) := by
    ext x; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    calc φ x + (a * t₁ + b * t₂) * ψ x
        = (a + b) * φ x + (a * t₁ + b * t₂) * ψ x := by rw [hab, one_mul]
      _ = a * (φ x + t₁ * ψ x) + b * (φ x + t₂ * ψ x) := by ring
  dsimp only
  rw [hlin]
  exact hconv.2 (hφ.add (hψ.smul t₁)) (hφ.add (hψ.smul t₂)) ha hb hab

private lemma exists_local_analytic_pressure_branch {ι : Type*} [Fintype ι]
    [Nonempty ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1)
    {φ ψ : OneSidedMarkovSpace (FullRel ι) → ℝ}
    (hφ : IsOneSidedHolder θ φ) (hψ : IsOneSidedHolder θ ψ) (t₀ : ℝ) :
    ∃ (p_loc : ℝ → ℝ) (ν₀ : Measure (OneSidedMarkovSpace (FullRel ι))),
      IsProbabilityMeasure ν₀ ∧
      MeasurePreserving (oneSidedMarkovShift (FullRel ι)) ν₀ ν₀ ∧
      measureFreeEnergy (oneSidedMarkovShift (FullRel ι)) (φ + t₀ • ψ) ν₀ =
        sftTopologicalPressure (FullRel ι) (φ + t₀ • ψ) ∧
      AnalyticAt ℝ p_loc 0 ∧
      deriv p_loc 0 = (∫ x, ψ x ∂ν₀) ∧
      (∀ᶠ s in 𝓝 0, sftTopologicalPressure (FullRel ι) (φ + (t₀ + s) • ψ) = p_loc s) := by
  classical
  let _ : TopologicalSpace ι := ⊥; have : DiscreteTopology ι := ⟨rfl⟩
  let _ : Fact (0 < θ) := ⟨hθ0⟩; let _ : Fact (θ < 1) := ⟨hθ1⟩
  have hne : Nonempty (OneSidedMarkovSpace (FullRel ι)) :=
    ⟨constOneSidedFull (Classical.arbitrary ι)⟩
  let φ₀ := φ + t₀ • ψ
  obtain ⟨lam₀, h₀, μ₀, ν₀, νHat₀, hRG⟩ := ruelle_perronFrobenius_gibbs_of_isPrimitive
    isPrimitive_transitionMatrix_fullRel hθ0 hθ1 (hφ.add (hψ.smul t₀))
  have := hRG.isProbabilityMeasure_m
  let L₀ : HolderAlg (FullRel ι) θ →L[ℝ] HolderAlg (FullRel ι) θ :=
    sftTransferCLM hRG.isOneSidedHolder_potential
  let ν_clm : HolderAlg (FullRel ι) θ →L[ℝ] ℝ := holderIntCLM μ₀
  let h_alg : HolderAlg (FullRel ι) θ := ⟨h₀, hRG.isOneSidedHolder_eigenfunc⟩
  let ψ_alg : HolderAlg (FullRel ι) θ := ⟨ψ, hψ⟩
  have hL₀_eig : L₀ h_alg = lam₀ • h_alg := HolderAlg.ext fun x ↦ hRG.sftTransferOp_eigenfunc x
  have hνL : ν_clm.comp L₀ = lam₀ • ν_clm := ContinuousLinearMap.ext fun g ↦
    hRG.integral_sftTransferOp_m g (g.isHolder.measurable hθ1) ⟨‖g‖, HolderAlg.abs_apply_le_norm g⟩
  obtain ⟨h_br, lam_br, hh_an, _, hh0, _, h_ev, hp_an, hp'0, _, _⟩ :=
    exists_contDiffAt_simpleEigenvalue_mul_exp_greenKubo (ψ := ψ_alg) hRG.eigval_pos hL₀_eig
      hRG.integral_eigenfunc_m hνL (summable_norm_pow_reduced_sftTransferCLM hRG)
  obtain ⟨c₀, hc₀, hlo₀⟩ := exists_pos_le_of_isOneSidedHolder hRG.isOneSidedHolder_eigenfunc hθ1
    hRG.eigenfunc_pos
  have hh_close : ∀ᶠ s in 𝓝 0, ‖h_br s - h_alg‖ < c₀ / 2 := by
    have hcont := Metric.continuousAt_iff'.mp hh_an.continuousAt (c₀ / 2) (half_pos hc₀)
    simpa [hh0, dist_eq_norm] using hcont
  refine ⟨fun s ↦ Real.log (lam_br s), ν₀, hRG.isProbabilityMeasure_nu,
    hRG.measurePreserving_oneSidedMarkovShift_nu, hRG.measureFreeEnergy_eq_sftTopologicalPressure,
    hp_an, ?_, ?_⟩
  · rw [hp'0, holderIntCLM_apply, hRG.integral_nu_eq]
    exact integral_congr_ae (Eventually.of_forall fun x ↦ mul_comm (ψ x) (h₀ x))
  · filter_upwards [h_ev, hh_close] with s ⟨heig_s, _, hlam_pos⟩ hnorm_lt
    have hlo_s : ∀ x, c₀ / 2 ≤ h_br s x := fun x ↦ by
      have hdiff : |h_br s x - h₀ x| < c₀ / 2 :=
        (HolderAlg.abs_apply_le_norm (h_br s - h_alg) x).trans_lt hnorm_lt
      linarith [(abs_lt.mp hdiff).1, hlo₀ x]
    have hhi_s : ∀ x, h_br s x ≤ ‖h_br s‖ + 1 := fun x ↦
      ((le_abs_self _).trans (HolderAlg.abs_apply_le_norm (h_br s) x)).trans (by linarith)
    have hM_pos : 0 < ‖h_br s‖ + 1 :=
      (half_pos hc₀).trans_le ((hlo_s hne.some).trans (hhi_s hne.some))
    rw [show φ + (t₀ + s) • ψ = φ₀ + s • ψ by ext x; simp [φ₀, add_mul, add_assoc]]
    refine sftTopologicalPressure_eq_log_of_pos_eigenfunction hlam_pos (half_pos hc₀) hM_pos
      hlo_s hhi_s fun x ↦ ?_
    have hpt := DFunLike.congr_fun heig_s x
    rw [sftTransferCLM_apply, HolderAlg.smul_apply,
      show ⇑(NormedSpace.exp (s • ψ_alg) * h_br s) =
        fun y ↦ Real.exp ((s • ψ) y) * h_br s y from funext fun y ↦ by
          rw [HolderAlg.mul_apply, HolderAlg.exp_apply, HolderAlg.smul_apply]; rfl,
      sftTransferOp_exp_mul_eq_add] at hpt
    exact hpt

/-- **Pointwise real analyticity** of $t \mapsto P_{\mathrm{FullRel}\,\iota}(\varphi + t \psi)$ at
every $t_0 \in \mathbb{R}$. -/
theorem analyticAt_sftTopologicalPressure_add_smul {ι : Type*} [Fintype ι] [Nonempty ι]
    {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1)
    {φ ψ : OneSidedMarkovSpace (FullRel ι) → ℝ}
    (hφ : IsOneSidedHolder θ φ) (hψ : IsOneSidedHolder θ ψ) (t₀ : ℝ) :
    AnalyticAt ℝ (fun t : ℝ ↦ sftTopologicalPressure (FullRel ι) (φ + t • ψ)) t₀ := by
  let _ : MeasurableSpace ι := ⊤; have : DiscreteMeasurableSpace ι := ⟨fun _ ↦ trivial⟩
  obtain ⟨p_loc, _, _, _, _, hp_an, _, h_ev⟩ :=
    exists_local_analytic_pressure_branch hθ0 hθ1 hφ hψ t₀
  have hcomp : AnalyticAt ℝ (fun t : ℝ ↦ p_loc (t - t₀)) t₀ :=
    AnalyticAt.comp (by simpa using hp_an) (analyticAt_id.sub analyticAt_const)
  have hsub_cont : Continuous (fun t : ℝ ↦ t - t₀) := continuous_id.sub continuous_const
  have htend : Tendsto (fun t : ℝ ↦ t - t₀) (𝓝 t₀) (𝓝 0) := by
    simpa [sub_self] using (hsub_cont.continuousAt (x := t₀)).tendsto
  refine hcomp.congr ?_
  filter_upwards [htend.eventually h_ev] with t ht
  simpa [add_sub_cancel] using ht.symm

/-- **Global real analyticity** of $t \mapsto P_{\mathrm{FullRel}\,\iota}(\varphi + t \psi)$ on
$\mathbb{R}$. -/
theorem analyticOnNhd_sftTopologicalPressure_add_smul {ι : Type*} [Fintype ι] [Nonempty ι]
    {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1)
    {φ ψ : OneSidedMarkovSpace (FullRel ι) → ℝ}
    (hφ : IsOneSidedHolder θ φ) (hψ : IsOneSidedHolder θ ψ) :
    AnalyticOnNhd ℝ (fun t : ℝ ↦ sftTopologicalPressure (FullRel ι) (φ + t • ψ)) Set.univ :=
  fun t₀ _ ↦ analyticAt_sftTopologicalPressure_add_smul hθ0 hθ1 hφ hψ t₀

/-- **Ruelle's derivative formula for symbolic topological pressure**: for every equilibrium state
$\nu_t$ of $\varphi + t_0 \psi$,
$\frac{d}{dt} P_{\mathrm{FullRel}\,\iota}(\varphi + t \psi)\big|_{t = t_0} = \int \psi\,d\nu_t$. -/
theorem hasDerivAt_sftTopologicalPressure_add_smul {ι : Type*} [Fintype ι]
    [Nonempty ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1)
    {φ ψ : OneSidedMarkovSpace (FullRel ι) → ℝ}
    (hφ : IsOneSidedHolder θ φ) (hψ : IsOneSidedHolder θ ψ) (t₀ : ℝ)
    {ν_t : Measure (OneSidedMarkovSpace (FullRel ι))} [IsProbabilityMeasure ν_t]
    (hν_mp : MeasurePreserving (oneSidedMarkovShift (FullRel ι)) ν_t ν_t)
    (hν_fe : measureFreeEnergy (oneSidedMarkovShift (FullRel ι)) (φ + t₀ • ψ) ν_t =
      sftTopologicalPressure (FullRel ι) (φ + t₀ • ψ)) :
    HasDerivAt (fun t : ℝ ↦ sftTopologicalPressure (FullRel ι) (φ + t • ψ))
      (∫ x, ψ x ∂ν_t) t₀ := by
  classical
  let _ : TopologicalSpace ι := ⊥; have : DiscreteTopology ι := ⟨rfl⟩
  obtain ⟨p_loc, ν₀, hν₀_prob, hν₀_mp, hν₀_fe, hp_an, hp'0, h_ev⟩ :=
    exists_local_analytic_pressure_branch hθ0 hθ1 hφ hψ t₀
  obtain ⟨_, _, huniq⟩ := existsUnique_oneSided_equilibrium isPrimitive_transitionMatrix_fullRel
    hθ0 hθ1 (hφ.add (hψ.smul t₀))
  have hν_eq : ν_t = ν₀ :=
    (huniq ν_t ⟨‹_›, hν_mp, hν_fe⟩).trans (huniq ν₀ ⟨hν₀_prob, hν₀_mp, hν₀_fe⟩).symm
  have hd_loc : HasDerivAt p_loc (∫ x, ψ x ∂ν_t) ((fun t : ℝ ↦ t - t₀) t₀) := by
    dsimp only; rw [sub_self, hν_eq, ← hp'0]; exact hp_an.differentiableAt.hasDerivAt
  have hsub_d : HasDerivAt (fun t : ℝ ↦ t - t₀) 1 t₀ := by
    simpa using (hasDerivAt_id t₀).sub_const t₀
  have hd_comp : HasDerivAt (fun t : ℝ ↦ p_loc (t - t₀)) (∫ x, ψ x ∂ν_t) t₀ := by
    simpa [Function.comp_def] using HasDerivAt.comp (h := fun t : ℝ ↦ t - t₀) t₀ hd_loc hsub_d
  have hsub_cont : Continuous (fun t : ℝ ↦ t - t₀) := continuous_id.sub continuous_const
  have htend : Tendsto (fun t : ℝ ↦ t - t₀) (𝓝 t₀) (𝓝 0) := by
    simpa [sub_self] using (hsub_cont.continuousAt (x := t₀)).tendsto
  refine hd_comp.congr_of_eventuallyEq ?_
  filter_upwards [htend.eventually h_ev] with t ht
  simpa [add_sub_cancel] using ht

end OneParameterPerturbation

/-! ### 2. Two-Parameter Bowen–Pesin–Weiss Temperature Function $\mathcal{T}(q)$ -/

section BowenPesinWeiss

/-- Symbolic Bowen–Pesin–Weiss temperature function $\mathcal{T}(q)$, defined as the unique
$t \in \mathbb{R}$ satisfying $P_{\mathrm{FullRel}\,\iota}(-t L_{\mathrm{pos}} + q \eta) = 0$ when
such a unique root exists (and $0$ otherwise). -/
noncomputable def symbolicTemp {ι : Type*} [Fintype ι]
    (L_pos η : OneSidedMarkovSpace (FullRel ι) → ℝ) (q : ℝ) : ℝ := by
  classical exact
    if h : ∃! t : ℝ, sftTopologicalPressure (FullRel ι) ((-t) • L_pos + q • η) = 0
    then h.choose else 0

lemma symbolicTemp_def {ι : Type*} [Fintype ι]
    (L_pos η : OneSidedMarkovSpace (FullRel ι) → ℝ) (q : ℝ) :
    symbolicTemp L_pos η q = (by
      classical exact
        if h : ∃! t : ℝ, sftTopologicalPressure (FullRel ι) ((-t) • L_pos + q • η) = 0
        then h.choose else 0) := rfl

private lemma neg_smul_add_eq {X : Type*} (L_pos η : X → ℝ) (t q : ℝ) :
    (-t) • L_pos + q • η = q • η + t • (-L_pos) := by
  ext x; simp [add_comm]

/-- For $L_{\mathrm{pos}} \ge c_0 > 0$,
$t \mapsto P_{\mathrm{FullRel}\,\iota}(-t L_{\mathrm{pos}} + q \eta)$ is strictly decreasing. -/
theorem strictAnti_sftTopologicalPressure_neg_smul {ι : Type*} [Fintype ι] [Nonempty ι]
    {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1)
    {L_pos η : OneSidedMarkovSpace (FullRel ι) → ℝ}
    (hL : IsOneSidedHolder θ L_pos) (hη : IsOneSidedHolder θ η)
    (hL_pos : ∃ c₀ > 0, ∀ x, c₀ ≤ L_pos x) (q : ℝ) :
    StrictAnti (fun t : ℝ ↦ sftTopologicalPressure (FullRel ι) ((-t) • L_pos + q • η)) := by
  classical
  let _ : TopologicalSpace ι := ⊥; have : DiscreteTopology ι := ⟨rfl⟩
  let _ : MeasurableSpace ι := ⊤; have : DiscreteMeasurableSpace ι := ⟨fun _ ↦ trivial⟩
  let ⟨c₀, hc₀, hlo⟩ := hL_pos
  have hnegL : IsOneSidedHolder θ (-L_pos) :=
    (show -L_pos = (-1 : ℝ) • L_pos by ext x; simp) ▸ hL.smul (-1)
  refine strictAnti_of_deriv_neg fun t ↦ ?_
  obtain ⟨ν, ⟨hν_prob, hν_mp, hν_fe⟩, _⟩ := existsUnique_oneSided_equilibrium
    isPrimitive_transitionMatrix_fullRel hθ0 hθ1 ((hη.smul q).add (hnegL.smul t))
  have hd := hasDerivAt_sftTopologicalPressure_add_smul hθ0 hθ1 (hη.smul q) hnegL t hν_mp hν_fe
  simp_rw [← neg_smul_add_eq L_pos η] at hd
  have hge : c₀ ≤ ∫ x, L_pos x ∂ν :=
    (by rw [integral_const, probReal_univ, one_smul] : c₀ = ∫ _x, c₀ ∂ν).trans_le
      (integral_mono (integrable_const c₀) (hL.integrable hθ1 ν) hlo)
  have hneg_int : (∫ x, (-L_pos) x ∂ν) = -∫ x, L_pos x ∂ν := integral_neg L_pos
  rw [hd.deriv, hneg_int]
  linarith

/-- Continuity of $t \mapsto P_{\mathrm{FullRel}\,\iota}(-t L_{\mathrm{pos}} + q \eta)$. -/
theorem continuous_sftTopologicalPressure_neg_smul {ι : Type*} [Fintype ι] [Nonempty ι]
    {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1)
    {L_pos η : OneSidedMarkovSpace (FullRel ι) → ℝ}
    (hL : IsOneSidedHolder θ L_pos) (hη : IsOneSidedHolder θ η) (q : ℝ) :
    Continuous (fun t : ℝ ↦ sftTopologicalPressure (FullRel ι) ((-t) • L_pos + q • η)) := by
  have hnegL : IsOneSidedHolder θ (-L_pos) :=
    (show -L_pos = (-1 : ℝ) • L_pos by ext x; simp) ▸ hL.smul (-1)
  simp_rw [neg_smul_add_eq L_pos η]
  exact continuousOn_univ.mp
    (analyticOnNhd_sftTopologicalPressure_add_smul hθ0 hθ1 (hη.smul q) hnegL).continuousOn

/-- Coercivity at $-\infty$:
$P_{\mathrm{FullRel}\,\iota}(-t L_{\mathrm{pos}} + q \eta) \to +\infty$ as $t \to -\infty$. -/
theorem tendsto_sftTopologicalPressure_neg_smul_atBot {ι : Type*} [Fintype ι] [Nonempty ι]
    {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1)
    {L_pos η : OneSidedMarkovSpace (FullRel ι) → ℝ}
    (hL : IsOneSidedHolder θ L_pos) (hη : IsOneSidedHolder θ η)
    (hL_pos : ∃ c₀ > 0, ∀ x, c₀ ≤ L_pos x) (q : ℝ) :
    Tendsto (fun t : ℝ ↦ sftTopologicalPressure (FullRel ι) ((-t) • L_pos + q • η))
      atBot atTop := by
  classical
  let _ : TopologicalSpace ι := ⊥; have : DiscreteTopology ι := ⟨rfl⟩
  let _ : MeasurableSpace ι := ⊤; have : DiscreteMeasurableSpace ι := ⟨fun _ ↦ trivial⟩
  let ⟨c₀, hc₀, hlo⟩ := hL_pos
  obtain ⟨ν₀, ⟨hν₀_prob, hν₀_mp, hν₀_fe⟩, _⟩ :=
    existsUnique_oneSided_equilibrium isPrimitive_transitionMatrix_fullRel hθ0 hθ1 (hη.smul q)
  set P₀ := sftTopologicalPressure (FullRel ι) (q • η)
  have hint_ge : c₀ ≤ ∫ x, L_pos x ∂ν₀ :=
    (by rw [integral_const, probReal_univ, one_smul] : c₀ = ∫ _x, c₀ ∂ν₀).trans_le
      (integral_mono (integrable_const c₀) (hL.integrable hθ1 ν₀) hlo)
  have hlin_tend : Tendsto (fun t : ℝ ↦ P₀ + c₀ * (-t)) atBot atTop :=
    tendsto_const_nhds.add_atTop (Tendsto.const_mul_atTop hc₀ tendsto_neg_atBot_atTop)
  refine tendsto_atTop_mono' atBot ?_ hlin_tend
  filter_upwards [eventually_le_atBot (0 : ℝ)] with t ht
  have hvar := measureFreeEnergy_oneSided_le_sftTopologicalPressure
    isPrimitive_transitionMatrix_fullRel hθ0 hθ1 ((hL.smul (-t)).add (hη.smul q)) hν₀_mp
  have hfe : measureFreeEnergy (oneSidedMarkovShift (FullRel ι)) ((-t) • L_pos + q • η) ν₀ =
      P₀ + (-t) * ∫ x, L_pos x ∂ν₀ := by
    rw [measureFreeEnergy_def, ← hν₀_fe, measureFreeEnergy_def]
    have hint : (∫ x, ((-t) • L_pos + q • η) x ∂ν₀) =
        (-t) * (∫ x, L_pos x ∂ν₀) + ∫ x, (q • η) x ∂ν₀ := by
      change (∫ x, (-t) * L_pos x + (q • η) x ∂ν₀) = _
      rw [integral_add ((hL.integrable hθ1 ν₀).const_mul (-t)) ((hη.smul q).integrable hθ1 ν₀),
        integral_const_mul]
    rw [hint]; ring
  linarith [mul_le_mul_of_nonneg_left hint_ge (show 0 ≤ -t by linarith)]

/-- Coercivity at $+\infty$:
$P_{\mathrm{FullRel}\,\iota}(-t L_{\mathrm{pos}} + q \eta) \to -\infty$ as $t \to +\infty$. -/
theorem tendsto_sftTopologicalPressure_neg_smul_atTop {ι : Type*} [Fintype ι] [Nonempty ι]
    {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1)
    {L_pos η : OneSidedMarkovSpace (FullRel ι) → ℝ}
    (hL : IsOneSidedHolder θ L_pos) (hη : IsOneSidedHolder θ η)
    (hL_pos : ∃ c₀ > 0, ∀ x, c₀ ≤ L_pos x) (q : ℝ) :
    Tendsto (fun t : ℝ ↦ sftTopologicalPressure (FullRel ι) ((-t) • L_pos + q • η))
      atTop atBot := by
  classical
  let _ : TopologicalSpace ι := ⊥; have : DiscreteTopology ι := ⟨rfl⟩
  let _ : MeasurableSpace ι := ⊤; have : DiscreteMeasurableSpace ι := ⟨fun _ ↦ trivial⟩
  let ⟨c₀, hc₀, hlo⟩ := hL_pos
  set P₀ := sftTopologicalPressure (FullRel ι) (q • η)
  have hlin_tend : Tendsto (fun t : ℝ ↦ P₀ + -(c₀ * t)) atTop atBot :=
    tendsto_const_nhds.add_atBot
      (tendsto_neg_atTop_atBot.comp (Tendsto.const_mul_atTop hc₀ tendsto_id))
  refine tendsto_atBot_mono' atTop ?_ hlin_tend
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  obtain ⟨ν_t, ⟨hν_prob, hν_mp, hν_fe⟩, _⟩ := existsUnique_oneSided_equilibrium
    isPrimitive_transitionMatrix_fullRel hθ0 hθ1 ((hL.smul (-t)).add (hη.smul q))
  have hint_ge : c₀ ≤ ∫ x, L_pos x ∂ν_t :=
    (by rw [integral_const, probReal_univ, one_smul] : c₀ = ∫ _x, c₀ ∂ν_t).trans_le
      (integral_mono (integrable_const c₀) (hL.integrable hθ1 ν_t) hlo)
  have hvar := measureFreeEnergy_oneSided_le_sftTopologicalPressure
    isPrimitive_transitionMatrix_fullRel hθ0 hθ1 (hη.smul q) hν_mp
  have hfe : measureFreeEnergy (oneSidedMarkovShift (FullRel ι)) ((-t) • L_pos + q • η) ν_t =
      measureFreeEnergy (oneSidedMarkovShift (FullRel ι)) (q • η) ν_t -
        t * ∫ x, L_pos x ∂ν_t := by
    rw [measureFreeEnergy_def, measureFreeEnergy_def]
    have hint : (∫ x, ((-t) • L_pos + q • η) x ∂ν_t) =
        (-t) * (∫ x, L_pos x ∂ν_t) + ∫ x, (q • η) x ∂ν_t := by
      change (∫ x, (-t) * L_pos x + (q • η) x ∂ν_t) = _
      rw [integral_add ((hL.integrable hθ1 ν_t).const_mul (-t)) ((hη.smul q).integrable hθ1 ν_t),
        integral_const_mul]
    rw [hint]; ring
  linarith [hν_fe, mul_le_mul_of_nonneg_left hint_ge ht]

/-- **Existence and uniqueness of the Bowen–Pesin–Weiss root**: for every $q \in \mathbb{R}$,
there exists a unique $t \in \mathbb{R}$ with
$P_{\mathrm{FullRel}\,\iota}(-t L_{\mathrm{pos}} + q \eta) = 0$. -/
theorem existsUnique_sftTopologicalPressure_neg_smul_eq_zero {ι : Type*} [Fintype ι] [Nonempty ι]
    {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1)
    {L_pos η : OneSidedMarkovSpace (FullRel ι) → ℝ}
    (hL : IsOneSidedHolder θ L_pos) (hη : IsOneSidedHolder θ η)
    (hL_pos : ∃ c₀ > 0, ∀ x, c₀ ≤ L_pos x) (q : ℝ) :
    ∃! t : ℝ, sftTopologicalPressure (FullRel ι) ((-t) • L_pos + q • η) = 0 := by
  let f : ℝ → ℝ := fun t ↦ sftTopologicalPressure (FullRel ι) ((-t) • L_pos + q • η)
  have hanti : StrictAnti f := strictAnti_sftTopologicalPressure_neg_smul hθ0 hθ1 hL hη hL_pos q
  have hcont : Continuous f := continuous_sftTopologicalPressure_neg_smul hθ0 hθ1 hL hη q
  obtain ⟨a, ha⟩ := (tendsto_atTop.mp
    (tendsto_sftTopologicalPressure_neg_smul_atBot hθ0 hθ1 hL hη hL_pos q) 0).exists
  obtain ⟨b, hb⟩ := (tendsto_atBot.mp
    (tendsto_sftTopologicalPressure_neg_smul_atTop hθ0 hθ1 hL hη hL_pos q) 0).exists
  obtain ⟨t₀, _, ht₀⟩ := intermediate_value_Icc' (le_max_left a b) hcont.continuousOn
    ⟨(hanti.antitone (le_max_right a b)).trans hb, ha⟩
  exact ⟨t₀, ht₀, fun t₁ ht₁ ↦ hanti.injective (ht₁.trans ht₀.symm)⟩

/-- Defining Bowen–Pesin–Weiss identity
$P_{\mathrm{FullRel}\,\iota}(-\mathcal{T}(q) L_{\mathrm{pos}} + q \eta) = 0$. -/
theorem symbolicTemp_spec {ι : Type*} [Fintype ι] [Nonempty ι]
    {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1)
    {L_pos η : OneSidedMarkovSpace (FullRel ι) → ℝ}
    (hL : IsOneSidedHolder θ L_pos) (hη : IsOneSidedHolder θ η)
    (hL_pos : ∃ c₀ > 0, ∀ x, c₀ ≤ L_pos x) (q : ℝ) :
    sftTopologicalPressure (FullRel ι) ((-(symbolicTemp L_pos η q)) • L_pos + q • η) = 0 := by
  classical
  have hex := existsUnique_sftTopologicalPressure_neg_smul_eq_zero hθ0 hθ1 hL hη hL_pos q
  rw [symbolicTemp_def, dite_eq_left hex]
  exact hex.choose_spec.1

/-- Uniqueness characterization of `symbolicTemp`: $\mathcal{T}(q) = t$ if and only if
$P_{\mathrm{FullRel}\,\iota}(-t L_{\mathrm{pos}} + q \eta) = 0$. -/
theorem symbolicTemp_eq_iff {ι : Type*} [Fintype ι] [Nonempty ι]
    {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1)
    {L_pos η : OneSidedMarkovSpace (FullRel ι) → ℝ}
    (hL : IsOneSidedHolder θ L_pos) (hη : IsOneSidedHolder θ η)
    (hL_pos : ∃ c₀ > 0, ∀ x, c₀ ≤ L_pos x) {q t : ℝ} :
    symbolicTemp L_pos η q = t ↔
      sftTopologicalPressure (FullRel ι) ((-t) • L_pos + q • η) = 0 := by
  have hex := existsUnique_sftTopologicalPressure_neg_smul_eq_zero hθ0 hθ1 hL hη hL_pos q
  have hspec := symbolicTemp_spec hθ0 hθ1 hL hη hL_pos q
  exact ⟨fun h ↦ h ▸ hspec, fun ht ↦ hex.unique hspec ht⟩

private noncomputable def tempPerturbCLE {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
    (L₀ Q : B →L[ℝ] B) (h₀ wL wη : B) (ν₀ : B →L[ℝ] ℝ)
    (hL₀ : L₀ h₀ = h₀) (hνh : ν₀ h₀ = 1) (hνL : ν₀.comp L₀ = ν₀) (hwL_ne : ν₀ wL ≠ 0)
    (hQr : (1 - (L₀ - ContinuousLinearMap.smulRight ν₀ h₀)) * Q = 1)
    (hQl : Q * (1 - (L₀ - ContinuousLinearMap.smulRight ν₀ h₀)) = 1) :
    (ℝ × (B × ℝ)) ≃L[ℝ] (ℝ × (B × ℝ)) := by
  set U : B →L[ℝ] B := L₀ - ContinuousLinearMap.smulRight ν₀ h₀
  have hνL' : ∀ x : B, ν₀ (L₀ x) = ν₀ x := fun x ↦ by
    simpa [ContinuousLinearMap.comp_apply] using DFunLike.congr_fun hνL x
  have hUh₀ : U h₀ = 0 := by simp [U, hL₀, hνh]
  have hνU : ∀ x : B, ν₀ (U x) = 0 := fun x ↦ by simp [U, hνL', hνh]
  have hνQ : ∀ x : B, ν₀ (Q x) = ν₀ x := fun x ↦ by
    have h1 : (1 - U) (Q x) = x := by
      simpa [ContinuousLinearMap.mul_def] using DFunLike.congr_fun hQr x
    have h2 : ν₀ ((1 - U) (Q x)) = ν₀ (Q x) := by simp [hνU]
    rw [← h2, h1]
  have hL_sub : ∀ x : B, (L₀ - 1) x = -((1 - U) (x - ν₀ x • h₀)) := fun x ↦ by
    have h1 : (1 - U) h₀ = h₀ := by simp [hUh₀]
    rw [map_sub, map_smul, h1]
    simp only [U, sub_apply, one_apply_eq_self, ContinuousLinearMap.smulRight_apply]; abel
  set α₀ : ℝ := ν₀ wL
  let A : (B × ℝ) →L[ℝ] (B × ℝ) :=
    ((L₀ - (1 : B →L[ℝ] B)).comp (ContinuousLinearMap.fst ℝ B ℝ) -
      (ContinuousLinearMap.toSpanSingleton ℝ wL).comp (ContinuousLinearMap.snd ℝ B ℝ)).prod
      (ν₀.comp (ContinuousLinearMap.fst ℝ B ℝ))
  let P_w : B →L[ℝ] B := (1 : B →L[ℝ] B) - ContinuousLinearMap.smulRight (α₀⁻¹ • ν₀) wL
  let Ainv : (B × ℝ) →L[ℝ] (B × ℝ) :=
    ((ContinuousLinearMap.toSpanSingleton ℝ h₀).comp (ContinuousLinearMap.snd ℝ B ℝ) -
      (Q.comp P_w).comp (ContinuousLinearMap.fst ℝ B ℝ)).prod
      (((-α₀⁻¹) • ν₀).comp (ContinuousLinearMap.fst ℝ B ℝ))
  have hAAinv : ∀ p : B × ℝ, A (Ainv p) = p := by
    rintro ⟨y, s⟩
    have hPw : P_w y = y - (α₀⁻¹ * ν₀ y) • wL := rfl
    have hνPw : ν₀ (P_w y) = 0 := by
      simp only [hPw, map_sub, map_smul, smul_eq_mul, α₀]
      rw [mul_comm (ν₀ wL)⁻¹, mul_assoc, inv_mul_cancel₀ hwL_ne, mul_one, sub_self]
    have hνQPw : ν₀ (Q (P_w y)) = 0 := by rw [hνQ, hνPw]
    have h1UQ : (1 - U) (Q (P_w y)) = P_w y := by
      simpa [ContinuousLinearMap.mul_def] using DFunLike.congr_fun hQr (P_w y)
    apply Prod.ext
    · change (L₀ - 1) (s • h₀ - Q (P_w y)) - (-α₀⁻¹ * ν₀ y) • wL = y
      have hLh₀ : (L₀ - 1) h₀ = 0 := by simp [hL₀]
      rw [map_sub, map_smul, hLh₀, smul_zero, zero_sub, hL_sub (Q (P_w y)), hνQPw,
        zero_smul, sub_zero, neg_neg, h1UQ, hPw, neg_mul, neg_smul, sub_neg_eq_add, sub_add_cancel]
    · change ν₀ (s • h₀ - Q (P_w y)) = s
      rw [map_sub, map_smul, hνh, hνQPw, smul_eq_mul, mul_one, sub_zero]
  have hAinvA : ∀ v : B × ℝ, Ainv (A v) = v := by
    rintro ⟨dh, dt⟩
    have hνy : ν₀ ((L₀ - 1) dh - dt • wL) = -dt * α₀ := by
      simp [map_sub, map_smul, hνL', smul_eq_mul, α₀]
    have hPwy : P_w ((L₀ - 1) dh - dt • wL) = (L₀ - 1) dh := by
      change ((L₀ - 1) dh - dt • wL) - (α₀⁻¹ * ν₀ ((L₀ - 1) dh - dt • wL)) • wL = (L₀ - 1) dh
      rw [hνy, show α₀⁻¹ * (-dt * α₀) = -dt by field_simp [hwL_ne], neg_smul,
        sub_neg_eq_add, sub_add_cancel]
    have hQ1U : Q ((1 - U) (dh - ν₀ dh • h₀)) = dh - ν₀ dh • h₀ := by
      simpa [ContinuousLinearMap.mul_def] using DFunLike.congr_fun hQl (dh - ν₀ dh • h₀)
    apply Prod.ext
    · change ν₀ dh • h₀ - Q (P_w ((L₀ - 1) dh - dt • wL)) = dh
      rw [hPwy, hL_sub dh, map_neg, hQ1U, sub_neg_eq_add, add_sub_cancel]
    · change -α₀⁻¹ * ν₀ ((L₀ - 1) dh - dt • wL) = dt
      rw [hνy]; field_simp [hwL_ne]
  let b : B × ℝ := (wη, 0)
  let D : (ℝ × (B × ℝ)) →L[ℝ] (ℝ × (B × ℝ)) :=
    (ContinuousLinearMap.fst ℝ ℝ (B × ℝ)).prod
      ((ContinuousLinearMap.toSpanSingleton ℝ b).comp (ContinuousLinearMap.fst ℝ ℝ (B × ℝ)) +
        A.comp (ContinuousLinearMap.snd ℝ ℝ (B × ℝ)))
  let Dinv : (ℝ × (B × ℝ)) →L[ℝ] (ℝ × (B × ℝ)) :=
    (ContinuousLinearMap.fst ℝ ℝ (B × ℝ)).prod
      (Ainv.comp (ContinuousLinearMap.snd ℝ ℝ (B × ℝ) -
        (ContinuousLinearMap.toSpanSingleton ℝ b).comp (ContinuousLinearMap.fst ℝ ℝ (B × ℝ))))
  exact ContinuousLinearEquiv.equivOfInverse D Dinv
    (fun ⟨dq, v⟩ ↦ Prod.ext rfl (by
      change Ainv (dq • b + A v - dq • b) = v; rw [add_sub_cancel_left, hAinvA]))
    (fun ⟨dq, w⟩ ↦ Prod.ext rfl (by
      change dq • b + A (Ainv (w - dq • b)) = w; rw [hAAinv, add_sub_cancel]))

private lemma hasFDerivAt_exp_zero {B : Type*} [NormedCommRing B] [NormedAlgebra ℝ B]
    [CompleteSpace B] :
    HasFDerivAt (NormedSpace.exp : B → B) (ContinuousLinearMap.id ℝ B) 0 := by
  have hf := (NormedSpace.exp_hasFPowerSeriesAt_zero (𝕂 := ℝ) (𝔸 := B)).hasFDerivAt
  have hId : (continuousMultilinearCurryFin1 ℝ B B) (NormedSpace.expSeries ℝ B 1) =
      ContinuousLinearMap.id ℝ B := by
    ext x; have hvec : (fun _ : Fin 1 ↦ x) = ![x] := by ext i; fin_cases i; rfl
    change NormedSpace.expSeries ℝ B 1 ![x] = x
    rw [← hvec, NormedSpace.expSeries_apply_eq]; simp
  rwa [hId] at hf

private lemma exists_local_analytic_symbolicTemp_branch {ι : Type*} [Fintype ι]
    [Nonempty ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1)
    {L_pos η : OneSidedMarkovSpace (FullRel ι) → ℝ}
    (hL : IsOneSidedHolder θ L_pos) (hη : IsOneSidedHolder θ η)
    (hL_pos : ∃ c₀ > 0, ∀ x, c₀ ≤ L_pos x) (q₀ : ℝ) :
    ∃ (t_loc : ℝ → ℝ) (μ_q : Measure (OneSidedMarkovSpace (FullRel ι))),
      IsProbabilityMeasure μ_q ∧
      MeasurePreserving (oneSidedMarkovShift (FullRel ι)) μ_q μ_q ∧
      measureFreeEnergy (oneSidedMarkovShift (FullRel ι))
        ((-(symbolicTemp L_pos η q₀)) • L_pos + q₀ • η) μ_q = 0 ∧
      AnalyticAt ℝ t_loc q₀ ∧
      HasDerivAt t_loc ((∫ x, η x ∂μ_q) / (∫ x, L_pos x ∂μ_q)) q₀ ∧
      (∀ᶠ q in 𝓝 q₀, symbolicTemp L_pos η q = t_loc q) := by
  classical
  let _ : TopologicalSpace ι := ⊥; have : DiscreteTopology ι := ⟨rfl⟩
  let _ : Fact (0 < θ) := ⟨hθ0⟩; let _ : Fact (θ < 1) := ⟨hθ1⟩
  have hne : Nonempty (OneSidedMarkovSpace (FullRel ι)) :=
    ⟨constOneSidedFull (Classical.arbitrary ι)⟩
  let ⟨cL, hcL, hL_lo⟩ := hL_pos
  set t₀ := symbolicTemp L_pos η q₀
  have hP0 : sftTopologicalPressure (FullRel ι) ((-t₀) • L_pos + q₀ • η) = 0 :=
    symbolicTemp_spec hθ0 hθ1 hL hη hL_pos q₀
  let φ₀ := (-t₀) • L_pos + q₀ • η
  obtain ⟨lam₀, h₀, μ₀, μ_q, νHat₀, hRG⟩ := ruelle_perronFrobenius_gibbs_of_isPrimitive
    isPrimitive_transitionMatrix_fullRel hθ0 hθ1 ((hL.smul (-t₀)).add (hη.smul q₀))
  have := hRG.isProbabilityMeasure_m; have := hRG.isProbabilityMeasure_nu
  have hlam₀_one : lam₀ = 1 := by
    have hlog := hRG.sftTopologicalPressure_eq_log_eigval; rw [hP0] at hlog
    rw [← Real.exp_log hRG.eigval_pos, ← hlog, Real.exp_zero]
  let B := HolderAlg (FullRel ι) θ
  let L₀ : B →L[ℝ] B := sftTransferCLM hRG.isOneSidedHolder_potential
  let ν₀ : B →L[ℝ] ℝ := holderIntCLM μ₀
  let h_alg : B := ⟨h₀, hRG.isOneSidedHolder_eigenfunc⟩
  let L_alg : B := ⟨L_pos, hL⟩
  let η_alg : B := ⟨η, hη⟩
  have hL₀_eig : L₀ h_alg = h_alg := HolderAlg.ext fun x ↦ by
    rw [sftTransferCLM_apply, HolderAlg.coe_mk, hRG.sftTransferOp_eigenfunc x, hlam₀_one, one_mul]
  have hνh : ν₀ h_alg = 1 := hRG.integral_eigenfunc_m
  have hνL : ν₀.comp L₀ = ν₀ := ContinuousLinearMap.ext fun g ↦ by
    rw [ContinuousLinearMap.comp_apply, holderIntCLM_apply, holderIntCLM_apply]
    have hm := hRG.integral_sftTransferOp_m g (g.isHolder.measurable hθ1)
      ⟨‖g‖, HolderAlg.abs_apply_le_norm g⟩
    rw [hlam₀_one, one_mul] at hm
    exact hm
  have hU_sum : Summable (fun k : ℕ ↦ ‖(L₀ - ContinuousLinearMap.smulRight ν₀ h_alg) ^ k‖) := by
    have hs : Summable (fun k : ℕ ↦
      ‖(lam₀⁻¹ • L₀ - ContinuousLinearMap.smulRight ν₀ h_alg) ^ k‖) :=
        summable_norm_pow_reduced_sftTransferCLM hRG
    rwa [hlam₀_one, inv_one, one_smul] at hs
  let U : B →L[ℝ] B := L₀ - ContinuousLinearMap.smulRight ν₀ h_alg
  let Q : B →L[ℝ] B := ∑' k : ℕ, U ^ k
  have hQr : (1 - U) * Q = 1 := one_sub_mul_tsum_pow_eq_one hU_sum
  have hQl : Q * (1 - U) = 1 := tsum_pow_mul_one_sub_eq_one hU_sum
  let wL : B := L₀ (L_alg * h_alg)
  let wη : B := L₀ (η_alg * h_alg)
  have hνwL : ν₀ wL = ∫ x, L_pos x ∂μ_q := by
    rw [show ν₀ wL = ν₀ (L_alg * h_alg) from DFunLike.congr_fun hνL _, holderIntCLM_apply,
      hRG.integral_nu_eq]
    exact integral_congr_ae (Eventually.of_forall fun x ↦ mul_comm (L_pos x) (h₀ x))
  have hνwη : ν₀ wη = ∫ x, η x ∂μ_q := by
    rw [show ν₀ wη = ν₀ (η_alg * h_alg) from DFunLike.congr_fun hνL _, holderIntCLM_apply,
      hRG.integral_nu_eq]
    exact integral_congr_ae (Eventually.of_forall fun x ↦ mul_comm (η x) (h₀ x))
  have hint_L_pos : 0 < ∫ x, L_pos x ∂μ_q :=
    lt_of_lt_of_le hcL ((by rw [integral_const, probReal_univ, one_smul] :
      cL = ∫ _x, cL ∂μ_q).trans_le (integral_mono (integrable_const cL) (hL.integrable hθ1 μ_q)
        hL_lo))
  have hwL_ne : ν₀ wL ≠ 0 := hνwL ▸ hint_L_pos.ne'
  let γ : ℝ × (B × ℝ) → B := fun z ↦ (t₀ - z.2.2) • L_alg + (z.1 - q₀) • η_alg
  let z₀ : ℝ × (B × ℝ) := (q₀, (h_alg, t₀))
  have hγz₀ : γ z₀ = 0 := by simp [γ, z₀]
  let Φ : ℝ × (B × ℝ) → ℝ × (B × ℝ) :=
    fun z ↦ (z.1, (L₀ (NormedSpace.exp (γ z) * z.2.1) - z.2.1, ν₀ z.2.1 - 1))
  have hΦz₀ : Φ z₀ = (q₀, (0, 0)) := by simp [Φ, z₀, hγz₀, NormedSpace.exp_zero, hL₀_eig, hνh]
  have hΦ_cd : ContDiffAt ℝ ω Φ z₀ := by
    have hγ_cd : ContDiffAt ℝ ω γ z₀ :=
      ((contDiffAt_const.sub (contDiffAt_snd.comp z₀ contDiffAt_snd)).smul
        contDiffAt_const).add ((contDiffAt_fst.sub contDiffAt_const).smul contDiffAt_const)
    have hexp_cd : ContDiffAt ℝ ω (fun z ↦ NormedSpace.exp (γ z)) z₀ :=
      (NormedSpace.exp_analytic (γ z₀)).contDiffAt.comp z₀ hγ_cd
    have hh_cd : ContDiffAt ℝ ω (fun z : ℝ × (B × ℝ) ↦ z.2.1) z₀ :=
      contDiffAt_fst.comp z₀ contDiffAt_snd
    have hmul_cd : ContDiffAt ℝ ω (fun z ↦ NormedSpace.exp (γ z) * z.2.1) z₀ :=
      ((ContinuousLinearMap.mul ℝ B).contDiff.contDiffAt.comp z₀ hexp_cd).clm_apply hh_cd
    exact contDiffAt_fst.prodMk (((L₀.contDiff.contDiffAt.comp z₀ hmul_cd).sub hh_cd).prodMk
      ((ν₀.contDiff.contDiffAt.comp z₀ hh_cd).sub contDiffAt_const))
  let DΦ := tempPerturbCLE L₀ Q h_alg wL wη ν₀ hL₀_eig hνh hνL hwL_ne hQr hQl
  have hΦ_fderiv : HasFDerivAt Φ (DΦ : (ℝ × (B × ℝ)) →L[ℝ] (ℝ × (B × ℝ))) z₀ := by
    have hf_q : HasFDerivAt (fun z : ℝ × (B × ℝ) ↦ z.1)
        (ContinuousLinearMap.fst ℝ ℝ (B × ℝ)) z₀ := hasFDerivAt_fst
    have hf_h : HasFDerivAt (fun z : ℝ × (B × ℝ) ↦ z.2.1)
        ((ContinuousLinearMap.fst ℝ B ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (B × ℝ))) z₀ :=
      hasFDerivAt_fst.comp z₀ hasFDerivAt_snd
    have hf_t : HasFDerivAt (fun z : ℝ × (B × ℝ) ↦ z.2.2)
        ((ContinuousLinearMap.snd ℝ B ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (B × ℝ))) z₀ :=
      hasFDerivAt_snd.comp z₀ hasFDerivAt_snd
    have hf_γ : HasFDerivAt γ _ z₀ :=
      (((hasFDerivAt_const t₀ z₀).sub hf_t).smul_const L_alg).add
        ((hf_q.sub_const q₀).smul_const η_alg)
    have hf_exp0 : HasFDerivAt (NormedSpace.exp : B → B) (ContinuousLinearMap.id ℝ B) (γ z₀) := by
      rw [hγz₀]; exact hasFDerivAt_exp_zero (B := B)
    have hf_exp := hf_exp0.comp z₀ hf_γ
    let hbilin : B →L[ℝ] (B →L[ℝ] B) := ContinuousLinearMap.mul ℝ B
    have hf_mul := (hbilin.hasFDerivAt.comp z₀ hf_exp).clm_apply hf_h
    have hprod := hf_q.prodMk (((L₀.hasFDerivAt.comp z₀ hf_mul).sub hf_h).prodMk
      ((ν₀.hasFDerivAt.comp z₀ hf_h).sub_const 1))
    convert hprod using 1
    · ext ⟨q, h, t⟩ <;> rfl
    · apply ContinuousLinearMap.ext; rintro ⟨dq, dh, dt⟩
      refine Prod.ext rfl (Prod.ext ?_ (by simp [DΦ, tempPerturbCLE]))
      simp [DΦ, tempPerturbCLE, hbilin, z₀, hγz₀, NormedSpace.exp_zero, wL, wη]
      abel
  have hn0 : (ω : WithTop ℕ∞) ≠ 0 := by simp
  let Ψ := hΦ_cd.localInverse hΦ_fderiv hn0
  have hΨ_cd : ContDiffAt ℝ ω Ψ (q₀, (0, 0)) := by
    rw [← hΦz₀]; exact hΦ_cd.to_localInverse hΦ_fderiv hn0
  have hΨ_fderiv : HasFDerivAt Ψ (DΦ.symm : (ℝ × (B × ℝ)) →L[ℝ] (ℝ × (B × ℝ))) (q₀, (0, 0)) := by
    rw [← hΦz₀]; exact (hΦ_cd.hasStrictFDerivAt hΦ_fderiv hn0).to_localInverse.hasFDerivAt
  have hΨ_z₀ : Ψ (q₀, (0, 0)) = z₀ := by
    rw [← hΦz₀]; exact hΦ_cd.localInverse_apply_image hΦ_fderiv hn0
  have hΨ_rinv : ∀ᶠ w in 𝓝 (q₀, (0, 0)), Φ (Ψ w) = w := by
    rw [← hΦz₀]; exact (hΦ_cd.hasStrictFDerivAt hΦ_fderiv hn0).eventually_right_inverse
  let ι_map : ℝ → ℝ × (B × ℝ) := fun q ↦ (q, (0, 0))
  have hι_cd : ContDiff ℝ ω ι_map := contDiff_id.prodMk contDiff_const
  let h_loc : ℝ → B := fun q ↦ (Ψ (ι_map q)).2.1
  let t_loc : ℝ → ℝ := fun q ↦ (Ψ (ι_map q)).2.2
  have hΨι_cd : ContDiffAt ℝ ω (fun q ↦ Ψ (ι_map q)) q₀ := hΨ_cd.comp q₀ hι_cd.contDiffAt
  have hh_loc_cd : ContDiffAt ℝ ω h_loc q₀ := (contDiffAt_fst.comp _ contDiffAt_snd).comp q₀ hΨι_cd
  have ht_loc_cd : ContDiffAt ℝ ω t_loc q₀ := (contDiffAt_snd.comp _ contDiffAt_snd).comp q₀ hΨι_cd
  have hh_q₀ : h_loc q₀ = h_alg := by simp [h_loc, ι_map, hΨ_z₀, z₀]
  have ht_deriv : HasDerivAt t_loc ((∫ x, η x ∂μ_q) / (∫ x, L_pos x ∂μ_q)) q₀ := by
    have hf_ι : HasDerivAt ι_map (1, (0, 0)) q₀ :=
      (hasDerivAt_id q₀).prodMk (hasDerivAt_const q₀ ((0 : B), (0 : ℝ)))
    have hf_comp : HasDerivAt (Ψ ∘ ι_map) (DΦ.symm (1, (0, 0))) q₀ :=
      hΨ_fderiv.comp_hasDerivAt q₀ hf_ι
    have hf_proj : HasDerivAt t_loc ((DΦ.symm (1, (0, 0))).2.2) q₀ :=
      ((ContinuousLinearMap.snd ℝ B ℝ).comp
        (ContinuousLinearMap.snd ℝ ℝ (B × ℝ))).hasFDerivAt.comp_hasDerivAt q₀ hf_comp
    convert hf_proj using 1
    have hsymm : (DΦ.symm (1, (0, 0))).2.2 = (ν₀ wL)⁻¹ * ν₀ wη := by simp [DΦ, tempPerturbCLE]
    rw [hsymm, hνwL, hνwη, inv_mul_eq_div]
  obtain ⟨ch, hch, hh_lo₀⟩ := exists_pos_le_of_isOneSidedHolder hRG.isOneSidedHolder_eigenfunc
    hθ1 hRG.eigenfunc_pos
  have hh_close : ∀ᶠ q in 𝓝 q₀, ‖h_loc q - h_alg‖ < ch / 2 := by
    have hcont := Metric.continuousAt_iff'.mp hh_loc_cd.continuousAt (ch / 2) (half_pos hch)
    simpa [hh_q₀, dist_eq_norm] using hcont
  refine ⟨t_loc, μ_q, hRG.isProbabilityMeasure_nu, hRG.measurePreserving_oneSidedMarkovShift_nu,
    by rw [hRG.measureFreeEnergy_eq_sftTopologicalPressure, hP0],
    ht_loc_cd.analyticAt, ht_deriv, ?_⟩
  filter_upwards [hι_cd.continuous.continuousAt.tendsto.eventually hΨ_rinv, hh_close] with q
    hrinv hnorm_lt
  have hq1 : (Ψ (ι_map q)).1 = q := congrArg Prod.fst hrinv
  have heig_q : L₀ (NormedSpace.exp (γ (Ψ (ι_map q))) * h_loc q) = h_loc q :=
    sub_eq_zero.mp (congrArg (fun w ↦ w.2.1) hrinv)
  have hγ_eq : ⇑(γ (Ψ (ι_map q))) = (t₀ - t_loc q) • L_pos + (q - q₀) • η := by
    ext x
    change (t₀ - t_loc q) * L_pos x + ((Ψ (ι_map q)).1 - q₀) * η x =
      (t₀ - t_loc q) * L_pos x + (q - q₀) * η x
    rw [hq1]
  have hlo_q : ∀ x, ch / 2 ≤ h_loc q x := fun x ↦ by
    have hdiff : |h_loc q x - h₀ x| < ch / 2 :=
      (HolderAlg.abs_apply_le_norm (h_loc q - h_alg) x).trans_lt hnorm_lt
    linarith [(abs_lt.mp hdiff).1, hh_lo₀ x]
  have hhi_q : ∀ x, h_loc q x ≤ ‖h_loc q‖ + 1 := fun x ↦
    ((le_abs_self _).trans (HolderAlg.abs_apply_le_norm (h_loc q) x)).trans (by linarith)
  have hM_pos : 0 < ‖h_loc q‖ + 1 :=
    (half_pos hch).trans_le ((hlo_q hne.some).trans (hhi_q hne.some))
  have hpot_eq : (-t_loc q) • L_pos + q • η = φ₀ + ⇑(γ (Ψ (ι_map q))) := by
    rw [hγ_eq]; ext x; simp only [φ₀, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  refine (symbolicTemp_eq_iff hθ0 hθ1 hL hη hL_pos).mpr ?_
  rw [hpot_eq]
  have hlog1 := sftTopologicalPressure_eq_log_of_pos_eigenfunction zero_lt_one (half_pos hch)
    hM_pos hlo_q hhi_q (ξ := φ₀ + ⇑(γ (Ψ (ι_map q)))) (h := ⇑(h_loc q)) fun x ↦ by
      rw [one_mul, ← sftTransferOp_exp_mul_eq_add φ₀ ⇑(γ (Ψ (ι_map q))) ⇑(h_loc q) x]
      have hpt := DFunLike.congr_fun heig_q x
      rw [sftTransferCLM_apply, show ⇑(NormedSpace.exp (γ (Ψ (ι_map q))) * h_loc q) =
        fun y ↦ Real.exp (γ (Ψ (ι_map q)) y) * h_loc q y from funext fun y ↦ by
          rw [HolderAlg.mul_apply, HolderAlg.exp_apply]] at hpt
      exact hpt
  simpa using hlog1

/-- **Pointwise real analyticity of `symbolicTemp`** at every $q \in \mathbb{R}$. -/
theorem analyticAt_symbolicTemp {ι : Type*} [Fintype ι] [Nonempty ι]
    {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1)
    {L_pos η : OneSidedMarkovSpace (FullRel ι) → ℝ}
    (hL : IsOneSidedHolder θ L_pos) (hη : IsOneSidedHolder θ η)
    (hL_pos : ∃ c₀ > 0, ∀ x, c₀ ≤ L_pos x) (q : ℝ) :
    AnalyticAt ℝ (symbolicTemp L_pos η) q := by
  let _ : MeasurableSpace ι := ⊤; have : DiscreteMeasurableSpace ι := ⟨fun _ ↦ trivial⟩
  obtain ⟨t_loc, _, _, _, _, ht_an, _, h_ev⟩ :=
    exists_local_analytic_symbolicTemp_branch hθ0 hθ1 hL hη hL_pos q
  exact ht_an.congr (h_ev.mono fun _ h ↦ h.symm)

/-- **Global two-parameter real analyticity** of $q \mapsto \mathcal{T}(q)$ on $\mathbb{R}$. -/
theorem analyticOnNhd_symbolicTemp {ι : Type*} [Fintype ι] [Nonempty ι]
    {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1)
    {L_pos η : OneSidedMarkovSpace (FullRel ι) → ℝ}
    (hL : IsOneSidedHolder θ L_pos) (hη : IsOneSidedHolder θ η)
    (hL_pos : ∃ c₀ > 0, ∀ x, c₀ ≤ L_pos x) :
    AnalyticOnNhd ℝ (symbolicTemp L_pos η) Set.univ :=
  fun q _ ↦ analyticAt_symbolicTemp hθ0 hθ1 hL hη hL_pos q

/-- **Exact derivative of `symbolicTemp`**: for every equilibrium state $\mu_q$ of
$-\mathcal{T}(q) L_{\mathrm{pos}} + q \eta$,
$\mathcal{T}'(q) = \left(\int \eta\,d\mu_q\right) / \left(\int L_{\mathrm{pos}}\,d\mu_q\right)$. -/
theorem hasDerivAt_symbolicTemp {ι : Type*} [Fintype ι]
    [Nonempty ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1)
    {L_pos η : OneSidedMarkovSpace (FullRel ι) → ℝ}
    (hL : IsOneSidedHolder θ L_pos) (hη : IsOneSidedHolder θ η)
    (hL_pos : ∃ c₀ > 0, ∀ x, c₀ ≤ L_pos x) (q : ℝ)
    {μ_q : Measure (OneSidedMarkovSpace (FullRel ι))} [IsProbabilityMeasure μ_q]
    (hμ_mp : MeasurePreserving (oneSidedMarkovShift (FullRel ι)) μ_q μ_q)
    (hμ_fe : measureFreeEnergy (oneSidedMarkovShift (FullRel ι))
      ((-(symbolicTemp L_pos η q)) • L_pos + q • η) μ_q =
        sftTopologicalPressure (FullRel ι)
          ((-(symbolicTemp L_pos η q)) • L_pos + q • η)) :
    HasDerivAt (symbolicTemp L_pos η) ((∫ x, η x ∂μ_q) / (∫ x, L_pos x ∂μ_q)) q := by
  classical
  let _ : TopologicalSpace ι := ⊥; have : DiscreteTopology ι := ⟨rfl⟩
  obtain ⟨t_loc, μ₀_q, hμ₀_prob, hμ₀_mp, hμ₀_fe0, _, ht_deriv, h_ev⟩ :=
    exists_local_analytic_symbolicTemp_branch hθ0 hθ1 hL hη hL_pos q
  have hP0 := symbolicTemp_spec hθ0 hθ1 hL hη hL_pos q
  obtain ⟨_, _, huniq⟩ := existsUnique_oneSided_equilibrium isPrimitive_transitionMatrix_fullRel
    hθ0 hθ1 ((hL.smul (-(symbolicTemp L_pos η q))).add (hη.smul q))
  have hμ_eq : μ_q = μ₀_q :=
    (huniq μ_q ⟨‹_›, hμ_mp, hμ_fe⟩).trans
      (huniq μ₀_q ⟨hμ₀_prob, hμ₀_mp, hμ₀_fe0.trans hP0.symm⟩).symm
  rw [hμ_eq]
  exact ht_deriv.congr_of_eventuallyEq h_ev

/-- **Multifractal slope identity**
$-\mathcal{T}'(q) = \left(-\int \eta\,d\mu_q\right) / \left(\int L_{\mathrm{pos}}\,d\mu_q\right)$
for the unique equilibrium state $\mu_q$ of $-\mathcal{T}(q) L_{\mathrm{pos}} + q \eta$. -/
theorem neg_deriv_symbolicTemp {ι : Type*} [Fintype ι]
    [Nonempty ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1)
    {L_pos η : OneSidedMarkovSpace (FullRel ι) → ℝ}
    (hL : IsOneSidedHolder θ L_pos) (hη : IsOneSidedHolder θ η)
    (hL_pos : ∃ c₀ > 0, ∀ x, c₀ ≤ L_pos x) (q : ℝ)
    {μ_q : Measure (OneSidedMarkovSpace (FullRel ι))} [IsProbabilityMeasure μ_q]
    (hμ_mp : MeasurePreserving (oneSidedMarkovShift (FullRel ι)) μ_q μ_q)
    (hμ_fe : measureFreeEnergy (oneSidedMarkovShift (FullRel ι))
      ((-(symbolicTemp L_pos η q)) • L_pos + q • η) μ_q =
        sftTopologicalPressure (FullRel ι)
          ((-(symbolicTemp L_pos η q)) • L_pos + q • η)) :
    -deriv (symbolicTemp L_pos η) q = (-∫ x, η x ∂μ_q) / (∫ x, L_pos x ∂μ_q) := by
  rw [(hasDerivAt_symbolicTemp hθ0 hθ1 hL hη hL_pos q hμ_mp hμ_fe).deriv, neg_div]

/-- **Convexity of the Bowen–Pesin–Weiss temperature function** $\mathcal{T}(q)$ on $\mathbb{R}$. -/
theorem convexOn_symbolicTemp {ι : Type*} [Fintype ι] [Nonempty ι]
    {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1)
    {L_pos η : OneSidedMarkovSpace (FullRel ι) → ℝ}
    (hL : IsOneSidedHolder θ L_pos) (hη : IsOneSidedHolder θ η)
    (hL_pos : ∃ c₀ > 0, ∀ x, c₀ ≤ L_pos x) :
    ConvexOn ℝ Set.univ (symbolicTemp L_pos η) := by
  have hconvP := convexOn_sftTopologicalPressure_holder (ι := ι) hθ0 hθ1
  refine ⟨convex_univ, fun q₁ _ q₂ _ a b ha hb hab ↦ ?_⟩
  set t₁ := symbolicTemp L_pos η q₁; set t₂ := symbolicTemp L_pos η q₂
  set qm := a • q₁ + b • q₂; set tm := a • t₁ + b • t₂
  set t_star := symbolicTemp L_pos η qm
  have hcomb : (-tm) • L_pos + qm • η =
      a • ((-t₁) • L_pos + q₁ • η) + b • ((-t₂) • L_pos + q₂ • η) := by
    ext x; simp only [tm, qm, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  have hPle : sftTopologicalPressure (FullRel ι) ((-tm) • L_pos + qm • η) ≤ 0 := by
    rw [hcomb]
    refine (hconvP.2 ((hL.smul (-t₁)).add (hη.smul q₁)) ((hL.smul (-t₂)).add (hη.smul q₂))
      ha hb hab).trans_eq ?_
    rw [symbolicTemp_spec hθ0 hθ1 hL hη hL_pos q₁,
      symbolicTemp_spec hθ0 hθ1 hL hη hL_pos q₂, smul_zero, smul_zero, add_zero]
  have hPstar := symbolicTemp_spec hθ0 hθ1 hL hη hL_pos qm
  have hanti := strictAnti_sftTopologicalPressure_neg_smul hθ0 hθ1 hL hη hL_pos qm
  by_contra hlt; push Not at hlt
  linarith [hanti hlt]

/-- **Second-derivative nonnegativity** $\mathcal{T}''(q) \ge 0$ for all $q \in \mathbb{R}$. -/
theorem deriv_deriv_symbolicTemp_nonneg {ι : Type*} [Fintype ι] [Nonempty ι]
    {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1)
    {L_pos η : OneSidedMarkovSpace (FullRel ι) → ℝ}
    (hL : IsOneSidedHolder θ L_pos) (hη : IsOneSidedHolder θ η)
    (hL_pos : ∃ c₀ > 0, ∀ x, c₀ ≤ L_pos x) (q : ℝ) :
    0 ≤ deriv (deriv (symbolicTemp L_pos η)) q :=
  (monotoneOn_univ.mp ((convexOn_symbolicTemp hθ0 hθ1 hL hη hL_pos).monotoneOn_deriv
    fun x _ ↦ (analyticAt_symbolicTemp hθ0 hθ1 hL hη hL_pos x).differentiableAt)).deriv_nonneg

/-- **Second-derivative nonnegativity at $q = 0$**: $\mathcal{T}''(0) \ge 0$. -/
theorem deriv_deriv_symbolicTemp_zero_nonneg {ι : Type*} [Fintype ι] [Nonempty ι]
    {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1)
    {L_pos η : OneSidedMarkovSpace (FullRel ι) → ℝ}
    (hL : IsOneSidedHolder θ L_pos) (hη : IsOneSidedHolder θ η)
    (hL_pos : ∃ c₀ > 0, ∀ x, c₀ ≤ L_pos x) :
    0 ≤ deriv (deriv (symbolicTemp L_pos η)) 0 :=
  deriv_deriv_symbolicTemp_nonneg hθ0 hθ1 hL hη hL_pos 0

/-- **Normalized root at $q = 1$**: when $P_{\mathrm{FullRel}\,\iota}(\eta) = 0$,
$\mathcal{T}(1) = 0$. -/
theorem symbolicTemp_one_eq_zero {ι : Type*} [Fintype ι] [Nonempty ι]
    {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1)
    {L_pos η : OneSidedMarkovSpace (FullRel ι) → ℝ}
    (hL : IsOneSidedHolder θ L_pos) (hη : IsOneSidedHolder θ η)
    (hL_pos : ∃ c₀ > 0, ∀ x, c₀ ≤ L_pos x)
    (hPη : sftTopologicalPressure (FullRel ι) η = 0) :
    symbolicTemp L_pos η 1 = 0 := by
  rw [symbolicTemp_eq_iff hθ0 hθ1 hL hη hL_pos]; simpa using hPη

/-- **Nonnegativity of the multifractal slope $-\mathcal{T}'(q)$**: when
$P_{\mathrm{FullRel}\,\iota}(\eta) = 0$, $0 \le -\mathcal{T}'(q)$ for every $q \in \mathbb{R}$. -/
theorem neg_deriv_symbolicTemp_nonneg {ι : Type*} [Fintype ι] [Nonempty ι]
    {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1)
    {L_pos η : OneSidedMarkovSpace (FullRel ι) → ℝ}
    (hL : IsOneSidedHolder θ L_pos) (hη : IsOneSidedHolder θ η)
    (hL_pos : ∃ c₀ > 0, ∀ x, c₀ ≤ L_pos x)
    (hPη : sftTopologicalPressure (FullRel ι) η = 0) (q : ℝ) :
    0 ≤ -deriv (symbolicTemp L_pos η) q := by
  classical
  let _ : TopologicalSpace ι := ⊥; have : DiscreteTopology ι := ⟨rfl⟩
  let _ : MeasurableSpace ι := ⊤; have : DiscreteMeasurableSpace ι := ⟨fun _ ↦ trivial⟩
  let ⟨c₀, hc₀, hlo⟩ := hL_pos
  obtain ⟨μ_q, ⟨hμ_prob, hμ_mp, hμ_fe⟩, _⟩ := existsUnique_oneSided_equilibrium
    isPrimitive_transitionMatrix_fullRel hθ0 hθ1
    ((hL.smul (-(symbolicTemp L_pos η q))).add (hη.smul q))
  rw [neg_deriv_symbolicTemp hθ0 hθ1 hL hη hL_pos q hμ_mp hμ_fe]
  have hden_pos : 0 < ∫ x, L_pos x ∂μ_q :=
    lt_of_lt_of_le hc₀ ((by rw [integral_const, probReal_univ, one_smul] :
      c₀ = ∫ _x, c₀ ∂μ_q).trans_le (integral_mono (integrable_const c₀) (hL.integrable hθ1 μ_q)
        hlo))
  have hvar := measureFreeEnergy_oneSided_le_sftTopologicalPressure
    isPrimitive_transitionMatrix_fullRel hθ0 hθ1 hη hμ_mp
  rw [hPη, measureFreeEnergy_def] at hvar
  exact div_nonneg (by linarith [ENNReal.toReal_nonneg (a := kolmogorovSinaiEntropy
    (oneSidedMarkovShift (FullRel ι)) μ_q)]) hden_pos.le

end BowenPesinWeiss

end Papers.arxiv_2601_05915
