module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Natsuki Kurita, Hiroshi Kori, "Diagnosing
   parameter unidentifiability in stochastic dynamics with an application to flocking models",
   arXiv:2610.38615 (v1), https://arxiv.org/abs/2610.38615. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2610_38615.HessianSubmartingale
public import Mathlib.Analysis.Asymptotics.Defs

/-!
# Asymptotic Minimum-Eigenvalue Diagnostic and Degeneracy Envelope

Asymptotic minimum-eigenvalue growth dichotomy and the $o(\sqrt{t}\log t)$ sublinear growth
envelope under complete parameter degeneracy from `main_arxiv.tex`
(arXiv:2610.38615v1).

## Main declarations

* `asymptotic_growth_rate`, `asymptotic_growth_rate_isLittleO`,
  `linear_growth_of_pos_lambdaMin`, `sublinear_stagnation_of_zero_lambdaMin`:
  asymptotic linear/sublinear growth dichotomy for the minimum log-Hessian eigenvalue.
* `IsCompletelyDegenerate`, `isCompletelyDegenerate_def`,
  `exists_null_vector_of_completelyDegenerate`, `ae_lambdaMin_logHessianPredictable_eq_zero`,
  `ae_abs_lambdaMin_le_frobenius_norm_martingale`, `eigenvalue_envelope_completely_degenerate`,
  `eigenvalue_envelope_of_step_sq_cond_bdd`:
  complete parameter degeneracy and the $o(\sqrt{t}\log t)$ minimum-eigenvalue envelope bound.

## Source correspondence

From `main_arxiv.tex` (arXiv:2610.38615v1):
* Section 3.2 (`\label{thm:asymptotic_growth_rate}`): `asymptotic_growth_rate`,
  `asymptotic_growth_rate_isLittleO`, `linear_growth_of_pos_lambdaMin`,
  `sublinear_stagnation_of_zero_lambdaMin`.
* Section 3.2 (`\label{thm:eigenvalue_envelope_completely_degenerate}`): `IsCompletelyDegenerate`,
  `exists_null_vector_of_completelyDegenerate`, `eigenvalue_envelope_completely_degenerate`,
  `eigenvalue_envelope_of_step_sq_cond_bdd`.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Topology
open scoped ENNReal InnerProductSpace Matrix MatrixOrder NNReal Matrix.Norms.Frobenius

namespace Papers.arxiv_2610_38615

/-! ### 1. Asymptotic Growth Rate Dichotomy -/

section AsymptoticGrowth

variable {N d_a d_p : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
  {a σ : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin d_a) →
    EuclideanSpace ℝ (Fin d_p) → Fin N → ℝ}
  {Pset : Set (EuclideanSpace ℝ (Fin d_p))} {Δt : ℝ}
  {X : ℕ → Ω → EuclideanSpace ℝ (Fin N)} {Y : ℕ → Ω → EuclideanSpace ℝ (Fin d_a)}
  {P : Measure Ω} [IsProbabilityMeasure P]
  (hreg : IsSdeRegular a σ Pset) (hΔt : 0 < Δt)
  {q_star : EuclideanSpace ℝ (Fin d_p)} (hq_star : paramExp q_star ∈ Pset)
  (H_inf : Matrix (Fin d_p) (Fin d_p) ℝ)
  (hlim : ∀ᵐ ω ∂P, Tendsto (fun t : ℕ ↦ (t : ℝ)⁻¹ •
    logHessian a σ Δt (fun m ↦ X m ω) (fun m ↦ Y m ω) t q_star) atTop (𝓝 H_inf))
include hreg hΔt hq_star hlim

/-- Asymptotic growth rate of the minimum log-Hessian eigenvalue: if
$t^{-1}\mathcal{H}_t(\boldsymbol{q}^*) \to H_\infty$ a.s. in Frobenius norm, then $H_\infty$ is
symmetric and $(\lambda^{\min}(\mathcal{H}_t(\boldsymbol{q}^*)) - \lambda^{\min}(H_\infty)\,t)/t
\to 0$ a.s. -/
theorem asymptotic_growth_rate :
    H_inf.IsSymm ∧ ∀ᵐ ω ∂P, Tendsto (fun t : ℕ ↦
      ((logHessian a σ Δt (fun m ↦ X m ω) (fun m ↦ Y m ω) t q_star).lambdaMin -
        H_inf.lambdaMin * (t : ℝ)) / (t : ℝ)) atTop (𝓝 0) := by
  have hsymm_inf : H_inf.IsSymm := by
    obtain ⟨ω₀, hω₀⟩ := hlim.exists
    let A : ℕ → Matrix (Fin d_p) (Fin d_p) ℝ := fun t ↦
      (t : ℝ)⁻¹ • logHessian a σ Δt (fun m ↦ X m ω₀) (fun m ↦ Y m ω₀) t q_star
    have hentry : ∀ i j, Tendsto (fun n ↦ A n i j) atTop (𝓝 (H_inf i j)) := fun i j ↦ by
      rw [Metric.tendsto_atTop] at hω₀ ⊢; intro ε hε; obtain ⟨M, hM⟩ := hω₀ ε hε
      refine ⟨M, fun n hn ↦ ?_⟩; rw [Real.dist_eq]
      exact (Matrix.norm_apply_le_frobenius_norm (A n - H_inf) i j).trans_lt
        (by simpa only [dist_eq_norm] using hM n hn)
    ext k l; exact tendsto_nhds_unique (hentry l k) ((funext fun t ↦ congrFun (congrFun
      ((logHessian_isSymm hreg hΔt (fun m ↦ X m ω₀) (fun m ↦ Y m ω₀) t hq_star).smul (t : ℝ)⁻¹)
      k) l : (fun n ↦ A n l k) = fun n ↦ A n k l) ▸ hentry k l)
  refine ⟨hsymm_inf, ?_⟩
  filter_upwards [hlim] with ω hω
  have hlam := Matrix.IsSymm.tendsto_lambdaMin_of_tendsto_frobenius
    (fun t ↦ (logHessian_isSymm hreg hΔt (fun m ↦ X m ω) (fun m ↦ Y m ω) t hq_star).smul _)
    hsymm_inf hω
  refine (by simpa only [sub_self] using hlam.sub (tendsto_const_nhds (x := H_inf.lambdaMin)) :
    Tendsto (fun t : ℕ ↦
      ((t : ℝ)⁻¹ • logHessian a σ Δt (fun m ↦ X m ω) (fun m ↦ Y m ω) t q_star).lambdaMin -
        H_inf.lambdaMin) atTop (𝓝 0)).congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with t ht
  have ht_pos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr ht
  rw [(logHessian_isSymm hreg hΔt (fun m ↦ X m ω) (fun m ↦ Y m ω) t hq_star).lambdaMin_smul
    (inv_nonneg.mpr ht_pos.le)]
  have ht_ne : (t : ℝ) ≠ 0 := ht_pos.ne'; field_simp [ht_ne]

/-- Little-$o$ formulation:
$\lambda^{\min}(\mathcal{H}_t(\boldsymbol{q}^*)) - \lambda^{\min}(H_\infty)\,t = o(t)$ a.s. -/
theorem asymptotic_growth_rate_isLittleO :
    ∀ᵐ ω ∂P, (fun t : ℕ ↦
      (logHessian a σ Δt (fun m ↦ X m ω) (fun m ↦ Y m ω) t q_star).lambdaMin -
        H_inf.lambdaMin * (t : ℝ)) =o[atTop] (fun t : ℕ ↦ (t : ℝ)) := by
  filter_upwards [(asymptotic_growth_rate hreg hΔt hq_star H_inf hlim).2] with ω hω
  rw [Asymptotics.isLittleO_iff]; intro c hc; obtain ⟨M, hM⟩ := Metric.tendsto_atTop.mp hω c hc
  filter_upwards [Filter.eventually_ge_atTop (max M 1)] with t ht
  have ht_pos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr (le_trans (le_max_right M 1) ht)
  have hdist := hM t (le_trans (le_max_left M 1) ht)
  rw [Real.dist_eq, sub_zero, abs_div, abs_of_pos ht_pos, div_lt_iff₀ ht_pos] at hdist
  simpa only [Real.norm_eq_abs, abs_of_pos ht_pos] using hdist.le

/-- Identifiable regime ($\lambda^{\min}(H_\infty) > 0$): linear growth at rate
$\lambda^{\min}(H_\infty)$ and divergence to $+\infty$ almost surely. -/
theorem linear_growth_of_pos_lambdaMin (hpos : 0 < H_inf.lambdaMin) :
    ∀ᵐ ω ∂P,
      Tendsto (fun t : ℕ ↦
        (logHessian a σ Δt (fun m ↦ X m ω) (fun m ↦ Y m ω) t q_star).lambdaMin / (t : ℝ))
        atTop (𝓝 H_inf.lambdaMin) ∧
      Tendsto (fun t : ℕ ↦
        (logHessian a σ Δt (fun m ↦ X m ω) (fun m ↦ Y m ω) t q_star).lambdaMin)
        atTop atTop := by
  filter_upwards [(asymptotic_growth_rate hreg hΔt hq_star H_inf hlim).2] with ω hω
  have hdiv : Tendsto (fun t : ℕ ↦
      (logHessian a σ Δt (fun m ↦ X m ω) (fun m ↦ Y m ω) t q_star).lambdaMin / (t : ℝ))
      atTop (𝓝 H_inf.lambdaMin) := by
    refine (by simpa only [zero_add] using hω.add tendsto_const_nhds : Tendsto (fun t : ℕ ↦
        ((logHessian a σ Δt (fun m ↦ X m ω) (fun m ↦ Y m ω) t q_star).lambdaMin -
          H_inf.lambdaMin * (t : ℝ)) / (t : ℝ) + H_inf.lambdaMin)
        atTop (𝓝 H_inf.lambdaMin)).congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with t ht
    have ht_ne : (t : ℝ) ≠ 0 := (Nat.cast_pos.mpr ht).ne'; field_simp [ht_ne]; ring
  refine ⟨hdiv, tendsto_atTop_mono' atTop ?_ (Tendsto.const_mul_atTop (r := H_inf.lambdaMin / 2)
    (by positivity) tendsto_natCast_atTop_atTop)⟩
  filter_upwards [(tendsto_order.mp hdiv).1 (H_inf.lambdaMin / 2) (by linarith),
    Filter.eventually_ge_atTop 1] with t ht_gt ht1
  exact ((lt_div_iff₀ (Nat.cast_pos.mpr ht1)).mp ht_gt).le

/-- Unidentifiable regime ($\lambda^{\min}(H_\infty) = 0$): strictly sublinear $o(t)$ growth a.s. -/
theorem sublinear_stagnation_of_zero_lambdaMin (hzero : H_inf.lambdaMin = 0) :
    ∀ᵐ ω ∂P,
      Tendsto (fun t : ℕ ↦
        (logHessian a σ Δt (fun m ↦ X m ω) (fun m ↦ Y m ω) t q_star).lambdaMin / (t : ℝ))
        atTop (𝓝 0) ∧
      (fun t : ℕ ↦
        (logHessian a σ Δt (fun m ↦ X m ω) (fun m ↦ Y m ω) t q_star).lambdaMin) =o[atTop]
        (fun t : ℕ ↦ (t : ℝ)) := by
  filter_upwards [(asymptotic_growth_rate hreg hΔt hq_star H_inf hlim).2,
    asymptotic_growth_rate_isLittleO hreg hΔt hq_star H_inf hlim] with ω h1 h2
  rw [hzero] at h1 h2
  exact ⟨by simpa only [zero_mul, sub_zero] using h1, by simpa only [zero_mul, sub_zero] using h2⟩

end AsymptoticGrowth

/-! ### 2. Complete Degeneracy and the `o(√t log t)` Eigenvalue Envelope -/

section DegeneracyDef

variable {N d_a d_p : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
  (a σ : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin d_a) →
    EuclideanSpace ℝ (Fin d_p) → Fin N → ℝ)
  (X : ℕ → Ω → EuclideanSpace ℝ (Fin N)) (Y : ℕ → Ω → EuclideanSpace ℝ (Fin d_a))
  (P : Measure Ω) (p_star : EuclideanSpace ℝ (Fin d_p))

/-- Complete parameter degeneracy at `p_star`: there exists a differentiable curve
$\gamma : \mathbb{R} \to \mathbb{R}^{d_p}$ with $\gamma(0) = \boldsymbol{p}^*$,
$\gamma'(0) \neq 0$, along which $a_i$ and $\sigma_i$ remain locally constant around $s = 0$
almost surely at every step $n$. -/
def IsCompletelyDegenerate : Prop :=
  ∃ γ : ℝ → EuclideanSpace ℝ (Fin d_p),
    γ 0 = p_star ∧ DifferentiableAt ℝ γ 0 ∧ deriv γ 0 ≠ 0 ∧
    ∀ n, ∀ᵐ ω ∂P, ∀ i,
      (∀ᶠ s in 𝓝 0, a (X n ω) (Y n ω) (γ s) i = a (X n ω) (Y n ω) p_star i) ∧
      (∀ᶠ s in 𝓝 0, σ (X n ω) (Y n ω) (γ s) i = σ (X n ω) (Y n ω) p_star i)

/-- Definitional characterization of `IsCompletelyDegenerate`. -/
theorem isCompletelyDegenerate_def :
    IsCompletelyDegenerate a σ X Y P p_star ↔
      ∃ γ : ℝ → EuclideanSpace ℝ (Fin d_p),
        γ 0 = p_star ∧ DifferentiableAt ℝ γ 0 ∧ deriv γ 0 ≠ 0 ∧
        ∀ n, ∀ᵐ ω ∂P, ∀ i,
          (∀ᶠ s in 𝓝 0, a (X n ω) (Y n ω) (γ s) i = a (X n ω) (Y n ω) p_star i) ∧
          (∀ᶠ s in 𝓝 0, σ (X n ω) (Y n ω) (γ s) i = σ (X n ω) (Y n ω) p_star i) := Iff.rfl

end DegeneracyDef

private lemma paramPart_eq_fderiv' {d_p : ℕ} (f : EuclideanSpace ℝ (Fin d_p) → ℝ)
    (k : Fin d_p) (p : EuclideanSpace ℝ (Fin d_p)) :
    paramPart f k p = fderiv ℝ f p (EuclideanSpace.single k 1) := by
  rw [paramPart_def, TauCeti.coordinateDeriv_cons, TauCeti.coordinateDeriv_nil]

private lemma fderiv_apply_eq_sum_paramPart' {d_p : ℕ} (f : EuclideanSpace ℝ (Fin d_p) → ℝ)
    (p v : EuclideanSpace ℝ (Fin d_p)) : fderiv ℝ f p v = ∑ k, paramPart f k p * v k := by
  rw [(fderiv ℝ f p).apply_eq_sum_single v]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [smul_eq_mul, mul_comm, paramPart_eq_fderiv']

private lemma frobenius_norm_sq_eq_sum_sq {d_p : ℕ} (A : Matrix (Fin d_p) (Fin d_p) ℝ) :
    ‖A‖ ^ 2 = ∑ p : Fin d_p × Fin d_p, (A p.1 p.2) ^ 2 := by
  rw [Matrix.frobenius_norm_def, ← Real.rpow_natCast,
    ← Real.rpow_mul (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity),
    Fintype.sum_prod_type]; simp

private lemma condExp_scalar_sub_sq_le {Ω : Type*} {𝒢 mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] (h𝒢 : 𝒢 ≤ mΩ)
    {f : Ω → ℝ} (hf_sm : StronglyMeasurable f) (hf_sq : Integrable (fun ω ↦ f ω ^ 2) P) :
    Integrable (fun ω ↦ (f ω - P[f | 𝒢] ω) ^ 2) P ∧
      P[fun ω' ↦ (f ω' - P[f | 𝒢] ω') ^ 2 | 𝒢] ≤ᵐ[P] P[fun ω' ↦ f ω' ^ 2 | 𝒢] := by
  have hf_L2 : MemLp f 2 P := (memLp_two_iff_integrable_sq_norm hf_sm.aestronglyMeasurable).mpr
    (hf_sq.congr (ae_of_all _ fun ω ↦ by simp [Real.norm_eq_abs, sq_abs]))
  let g : Ω → ℝ := P[f | 𝒢]; have hg_sm : StronglyMeasurable[𝒢] g := stronglyMeasurable_condExp
  have hg_L2 : MemLp g 2 P := hf_L2.condExp one_le_two
  have hg_sq : Integrable (fun ω ↦ g ω ^ 2) P :=
    (memLp_two_iff_integrable_sq_norm (hg_sm.mono h𝒢).aestronglyMeasurable).mp hg_L2 |>.congr
      (ae_of_all _ fun ω ↦ by simp [Real.norm_eq_abs, sq_abs])
  have hfg_int : Integrable (fun ω ↦ f ω * g ω) P :=
    ((hf_sq.add hg_sq).const_mul (1 / 2)).mono'
      (hf_sm.aestronglyMeasurable.mul (hg_sm.mono h𝒢).aestronglyMeasurable) (ae_of_all _ fun ω ↦ by
        simp only [Real.norm_eq_abs, Pi.add_apply, abs_mul]
        nlinarith [sq_nonneg (|f ω| - |g ω|), sq_abs (f ω), sq_abs (g ω)])
  have h2ce : P[fun ω ↦ 2 * (f ω * g ω) | 𝒢] =ᵐ[P] fun ω ↦ 2 * g ω ^ 2 := by
    rw [show (fun ω ↦ 2 * (f ω * g ω)) = (2 : ℝ) • fun ω ↦ f ω * g ω from rfl]
    filter_upwards [condExp_smul (μ := P) (2 : ℝ) (fun ω ↦ f ω * g ω) 𝒢,
      condExp_mul_of_stronglyMeasurable_right (μ := P) hg_sm hfg_int
        (hf_L2.integrable one_le_two)] with ω hc h1
    rw [hc, Pi.smul_apply, smul_eq_mul]; change 2 * P[f * g | 𝒢] ω = 2 * g ω ^ 2
    rw [h1, Pi.mul_apply, sq]
  refine ⟨(memLp_two_iff_integrable_sq_norm
      (hf_sm.sub (hg_sm.mono h𝒢)).aestronglyMeasurable).mp (hf_L2.sub hg_L2) |>.congr
      (ae_of_all _ fun ω ↦ by simp [g, Real.norm_eq_abs, sq_abs]), ?_⟩
  rw [show (fun ω ↦ (f ω - g ω) ^ 2) = fun ω ↦ (f ω ^ 2 - 2 * (f ω * g ω)) + g ω ^ 2 from
    funext fun ω ↦ by ring]
  filter_upwards [condExp_add (hf_sq.sub (hfg_int.const_mul 2)) hg_sq 𝒢,
    condExp_sub hf_sq (hfg_int.const_mul 2) 𝒢, h2ce,
    ae_of_all _ (congrFun (condExp_of_stronglyMeasurable h𝒢 (hg_sm.pow 2) hg_sq))]
    with ω hadd hsub h2 hg2
  change P[((fun ω' ↦ f ω' ^ 2) - fun ω' ↦ 2 * (f ω' * g ω')) + fun ω' ↦ g ω' ^ 2 | 𝒢] ω ≤
    P[fun ω' ↦ f ω' ^ 2 | 𝒢] ω
  rw [hadd, Pi.add_apply, hsub, Pi.sub_apply, h2]
  have h3 : P[fun ω' ↦ g ω' ^ 2 | 𝒢] ω = g ω ^ 2 := hg2
  rw [h3]
  nlinarith [sq_nonneg (g ω)]

private lemma condExp_frobenius_norm_sub_condExp_sq_le {d_p : ℕ} {Ω : Type*}
    {𝒢 mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] (h𝒢 : 𝒢 ≤ mΩ)
    {Z : Ω → Matrix (Fin d_p) (Fin d_p) ℝ}
    (hZ_sm : StronglyMeasurable Z) (hZ_sq : Integrable (fun ω ↦ ‖Z ω‖ ^ 2) P) :
    Integrable (fun ω ↦ ‖Z ω - P[Z | 𝒢] ω‖ ^ 2) P ∧
      P[fun ω' ↦ ‖Z ω' - P[Z | 𝒢] ω'‖ ^ 2 | 𝒢] ≤ᵐ[P] P[fun ω' ↦ ‖Z ω'‖ ^ 2 | 𝒢] := by
  have hZ_int : Integrable Z P :=
    ((memLp_two_iff_integrable_sq_norm hZ_sm.aestronglyMeasurable).mpr hZ_sq).integrable one_le_two
  let φ : Fin d_p × Fin d_p → Matrix (Fin d_p) (Fin d_p) ℝ →L[ℝ] ℝ := fun p ↦
    LinearMap.toContinuousLinearMap
      { toFun := fun A ↦ A p.1 p.2, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  have hentry_sm : ∀ p : Fin d_p × Fin d_p, StronglyMeasurable (fun ω ↦ Z ω p.1 p.2) :=
    fun p ↦ (φ p).continuous.comp_stronglyMeasurable hZ_sm
  have hentry_sq : ∀ p : Fin d_p × Fin d_p, Integrable (fun ω ↦ (Z ω p.1 p.2) ^ 2) P := fun p ↦
    hZ_sq.mono' ((hentry_sm p).pow 2).aestronglyMeasurable (ae_of_all _ fun ω ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      simpa only [Real.norm_eq_abs, sq_abs] using
        pow_le_pow_left₀ (norm_nonneg _) (Matrix.norm_apply_le_frobenius_norm (Z ω) p.1 p.2) 2)
  have hdiff_entry : ∀ p : Fin d_p × Fin d_p,
      Integrable (fun ω ↦ (Z ω p.1 p.2 - P[Z | 𝒢] ω p.1 p.2) ^ 2) P ∧
      P[fun ω' ↦ (Z ω' p.1 p.2 - P[Z | 𝒢] ω' p.1 p.2) ^ 2 | 𝒢] ≤ᵐ[P]
        P[fun ω' ↦ (Z ω' p.1 p.2) ^ 2 | 𝒢] := fun p ↦ by
    obtain ⟨h1, h2⟩ := condExp_scalar_sub_sq_le h𝒢 (hentry_sm p) (hentry_sq p)
    have hae : (fun ω ↦ (Z ω p.1 p.2 - P[Z | 𝒢] ω p.1 p.2) ^ 2) =ᵐ[P]
        fun ω ↦ (Z ω p.1 p.2 - P[fun ω' ↦ Z ω' p.1 p.2 | 𝒢] ω) ^ 2 := by
      filter_upwards [(φ p).comp_condExp_comm (m := 𝒢) hZ_int] with ω hω
      change (P[Z | 𝒢] ω) p.1 p.2 = P[fun ω' ↦ Z ω' p.1 p.2 | 𝒢] ω at hω; rw [hω]
    refine ⟨h1.congr hae.symm, ?_⟩
    filter_upwards [condExp_congr_ae (μ := P) (m := 𝒢) hae, h2] with ω hc hle; exact hc ▸ hle
  rw [show (fun ω ↦ ‖Z ω - P[Z | 𝒢] ω‖ ^ 2) =
      ∑ p : Fin d_p × Fin d_p, fun ω ↦ (Z ω p.1 p.2 - P[Z | 𝒢] ω p.1 p.2) ^ 2 from
    funext fun ω ↦ by rw [frobenius_norm_sq_eq_sum_sq, Finset.sum_apply]; rfl]
  rw [show (fun ω ↦ ‖Z ω‖ ^ 2) = ∑ p : Fin d_p × Fin d_p, fun ω ↦ (Z ω p.1 p.2) ^ 2 from
    funext fun ω ↦ by rw [frobenius_norm_sq_eq_sum_sq, Finset.sum_apply]]
  refine ⟨integrable_finsetSum Finset.univ (fun p _ ↦ (hdiff_entry p).1) |>.congr
    (ae_of_all _ fun ω ↦ by simp [Finset.sum_apply]), ?_⟩
  filter_upwards [condExp_finsetSum (μ := P) (fun p _ ↦ (hdiff_entry p).1) 𝒢,
    condExp_finsetSum (μ := P) (fun p _ ↦ hentry_sq p) 𝒢,
    (ae_all_iff).mpr fun p ↦ (hdiff_entry p).2] with ω h1 h2 hp
  rw [h1, h2, Finset.sum_apply, Finset.sum_apply]; exact Finset.sum_le_sum fun p _ ↦ hp p

private lemma sum_paramPart_mul_eq_zero_of_eventually_const {d_p : ℕ}
    {f : EuclideanSpace ℝ (Fin d_p) → ℝ} {p_star : EuclideanSpace ℝ (Fin d_p)}
    (hf : DifferentiableAt ℝ f p_star) {γ : ℝ → EuclideanSpace ℝ (Fin d_p)} (hγ0 : γ 0 = p_star)
    (hγ_diff : DifferentiableAt ℝ γ 0) (hconst : ∀ᶠ s in 𝓝 0, f (γ s) = f p_star) :
    ∑ l : Fin d_p, paramPart f l p_star * deriv γ 0 l = 0 := by
  rw [← fderiv_apply_eq_sum_paramPart']
  exact (hf.hasFDerivAt.comp_hasDerivAt_of_eq 0 hγ_diff.hasDerivAt hγ0.symm).unique
    ((hasDerivAt_const (0 : ℝ) (f p_star)).congr_of_eventuallyEq hconst)

section CompleteDegeneracy

variable {N d_a d_p : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
  {a σ : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin d_a) →
    EuclideanSpace ℝ (Fin d_p) → Fin N → ℝ}
  {Pset : Set (EuclideanSpace ℝ (Fin d_p))} {Δt : ℝ}
  {X : ℕ → Ω → EuclideanSpace ℝ (Fin N)} {Y : ℕ → Ω → EuclideanSpace ℝ (Fin d_a)}
  {ℱ : Filtration ℕ mΩ} {P : Measure Ω} {p_star : EuclideanSpace ℝ (Fin d_p)}

/-- Under complete degeneracy at $p^* \in \mathcal{P}$, a single nonzero deterministic vector
$v \in \mathbb{R}^{d_p}$ is annihilated almost surely by every conditional log-Hessian
increment. -/
theorem exists_null_vector_of_completelyDegenerate (Δt : ℝ)
    (hreg : IsSdeRegular a σ Pset) (hp_star : p_star ∈ Pset)
    (hdeg : IsCompletelyDegenerate a σ X Y P p_star) :
    ∃ v : Fin d_p → ℝ, v ≠ 0 ∧
      ∀ n, ∀ᵐ ω ∂P,
        logHessianCondInc a σ Δt (X n ω) (Y n ω) (paramLog p_star) *ᵥ v = 0 := by
  obtain ⟨γ, hγ0, hγ_diff, hγ_deriv, hconst⟩ := hdeg
  have hp_pos : ∀ k, 0 < p_star k := hreg.subset_positiveOrthant hp_star
  let u : EuclideanSpace ℝ (Fin d_p) := deriv γ 0
  let v : Fin d_p → ℝ := fun k ↦ u k / p_star k
  refine ⟨v, fun hv0 ↦ ?_, fun n ↦ ?_⟩
  · have hu : ∃ k, u k ≠ 0 := by by_contra h; push Not at h; exact hγ_deriv (PiLp.ext h)
    obtain ⟨k, hk⟩ := hu; exact div_ne_zero hk (hp_pos k).ne' (congrFun hv0 k)
  filter_upwards [hconst n] with ω hω
  have hda : ∀ i, ∑ l, paramPart (fun p' ↦ a (X n ω) (Y n ω) p' i) l p_star * u l = 0 := fun i ↦
    sum_paramPart_mul_eq_zero_of_eventually_const
      ((hreg.contDiffAt_a (X n ω) (Y n ω) i hp_star).differentiableAt two_ne_zero)
      hγ0 hγ_diff (hω i).1
  have hds : ∀ i, ∑ l, paramPart (fun p' ↦ σ (X n ω) (Y n ω) p' i) l p_star * u l = 0 := fun i ↦
    sum_paramPart_mul_eq_zero_of_eventually_const
      ((hreg.contDiffAt_sigma (X n ω) (Y n ω) i hp_star).differentiableAt two_ne_zero)
      hγ0 hγ_diff (hω i).2
  have hDv : paramDiag p_star *ᵥ v = fun l ↦ u l := by
    ext l; simp only [Matrix.mulVec, dotProduct, paramDiag_apply, v]
    rw [Finset.sum_eq_single l (fun j _ hjl ↦ by simp [hjl.symm]) (by simp)]
    simp only [↓reduceIte]; exact mul_div_cancel₀ _ (hp_pos l).ne'
  have hraw : rawHessianCondInc a σ Δt (X n ω) (Y n ω) p_star *ᵥ (fun l ↦ u l) = 0 := by
    ext k; simp only [Matrix.mulVec, dotProduct, rawHessianCondInc_def, Matrix.of_apply,
      Pi.zero_apply, Finset.sum_mul]
    rw [Finset.sum_comm]; refine Finset.sum_eq_zero fun i _ ↦ ?_
    have hsplit : (∑ l, (1 / (σ (X n ω) (Y n ω) p_star i) ^ 2) *
        (2 * (paramPart (fun p' ↦ σ (X n ω) (Y n ω) p' i) k p_star *
            paramPart (fun p' ↦ σ (X n ω) (Y n ω) p' i) l p_star) +
          Δt * (paramPart (fun p' ↦ a (X n ω) (Y n ω) p' i) k p_star *
            paramPart (fun p' ↦ a (X n ω) (Y n ω) p' i) l p_star)) * u l) =
        (1 / (σ (X n ω) (Y n ω) p_star i) ^ 2) *
          (2 * paramPart (fun p' ↦ σ (X n ω) (Y n ω) p' i) k p_star *
              (∑ l, paramPart (fun p' ↦ σ (X n ω) (Y n ω) p' i) l p_star * u l) +
            Δt * paramPart (fun p' ↦ a (X n ω) (Y n ω) p' i) k p_star *
              (∑ l, paramPart (fun p' ↦ a (X n ω) (Y n ω) p' i) l p_star * u l)) := by
      simp only [mul_add, Finset.mul_sum]; rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun l _ ↦ by ring
    rw [hsplit, hds i, hda i]; ring
  rw [logHessianCondInc_def, paramExp_paramLog hp_pos, ← Matrix.mulVec_mulVec,
    ← Matrix.mulVec_mulVec, hDv, hraw, Matrix.mulVec_zero]

section DegenerateEnvelope

variable (hreg : IsSdeRegular a σ Pset) (hmeas : IsSdeMeasurable a σ) (hΔt : 0 < Δt)
  (hp_star : p_star ∈ Pset) (hEM : IsEulerMaruyamaTrajectory a σ Δt hΔt X Y ℱ P p_star)
  (hint : IsQmleIntegrable a σ X Y P p_star) (hdeg : IsCompletelyDegenerate a σ X Y P p_star)
include hreg hmeas hΔt hp_star hEM hint hdeg

/-- Under complete degeneracy at $p^* \in \mathcal{P}$, `logHessianPredictable` has minimum
eigenvalue $0$ almost surely at every time step $t$. -/
theorem ae_lambdaMin_logHessianPredictable_eq_zero (t : ℕ) :
    ∀ᵐ ω ∂P, (logHessianPredictable a σ Δt X Y ℱ P p_star t ω).lambdaMin = 0 := by
  obtain ⟨v, hv_ne, hv_null⟩ := exists_null_vector_of_completelyDegenerate Δt hreg hp_star hdeg
  filter_upwards [ae_eq_sum_logHessianCondInc hreg hmeas hΔt hp_star hEM hint t,
    ae_posSemidef_logHessianPredictable hreg hmeas hΔt hp_star hEM hint t,
    (ae_all_iff).mpr hv_null] with ω hsum hpsd hnull
  refine hpsd.lambdaMin_eq_zero_of_mulVec_eq_zero hv_ne ?_
  rw [hsum, Matrix.sum_mulVec]; exact Finset.sum_eq_zero fun k _ ↦ hnull k

/-- Under complete degeneracy at $p^* \in \mathcal{P}$, $|\lambda^{\min}(\mathcal{H}_t)|$ is
bounded almost surely by the Frobenius norm of `logHessianMartingale`. -/
theorem ae_abs_lambdaMin_le_frobenius_norm_martingale (t : ℕ) :
    ∀ᵐ ω ∂P,
      |(logHessian a σ Δt (fun m ↦ X m ω) (fun m ↦ Y m ω) t (paramLog p_star)).lambdaMin| ≤
        ‖logHessianMartingale a σ Δt X Y ℱ P p_star t ω‖ := by
  have hq : paramExp (paramLog p_star) ∈ Pset := by
    rwa [paramExp_paramLog (hreg.subset_positiveOrthant hp_star)]
  filter_upwards [ae_lambdaMin_logHessianPredictable_eq_zero hreg hmeas hΔt hp_star hEM hint hdeg t,
    ae_isSymm_logHessianPredictable hreg hmeas hΔt hp_star hEM hint t] with ω hlam hsymm_A
  have hbound := (logHessian_isSymm hreg hΔt (fun m ↦ X m ω) (fun m ↦ Y m ω) t hq
    ).abs_lambdaMin_sub_le_frobenius_norm hsymm_A
  rwa [hlam, sub_zero, show logHessian a σ Δt (fun m ↦ X m ω) (fun m ↦ Y m ω) t (paramLog p_star) -
      logHessianPredictable a σ Δt X Y ℱ P p_star t ω =
      logHessianMartingale a σ Δt X Y ℱ P p_star t ω by
    rw [logHessian_eq_predictable_add_martingale, add_sub_cancel_left]] at hbound

variable [IsProbabilityMeasure P]

/-- **Eigenvalue envelope for completely degenerate models**: under complete degeneracy at
$p^* \in \mathcal{P}$ and uniformly bounded conditional Frobenius variance of the log-Hessian
martingale increments, $\lambda^{\min}(\mathcal{H}_t(\boldsymbol{q}^*)) / (\sqrt{t}\log t) \to 0$
almost surely. -/
theorem eigenvalue_envelope_completely_degenerate
    (hM_sq_int : ∀ k, Integrable (fun ω ↦
      ‖logHessianMartingale a σ Δt X Y ℱ P p_star (k + 1) ω -
        logHessianMartingale a σ Δt X Y ℱ P p_star k ω‖ ^ 2) P)
    (hM_cond_bdd : ∃ C : ℝ, 0 < C ∧ ∀ k, ∀ᵐ ω ∂P,
      P[fun ω' ↦ ‖logHessianMartingale a σ Δt X Y ℱ P p_star (k + 1) ω' -
        logHessianMartingale a σ Δt X Y ℱ P p_star k ω'‖ ^ 2 | ℱ k] ω ≤ C) :
    ∀ᵐ ω ∂P, Tendsto (fun t : ℕ ↦
      (logHessian a σ Δt (fun m ↦ X m ω) (fun m ↦ Y m ω) t (paramLog p_star)).lambdaMin /
        (Real.sqrt (t : ℝ) * Real.log (t : ℝ))) atTop (𝓝 0) := by
  obtain ⟨C, _, hC⟩ := hM_cond_bdd
  filter_upwards [(ae_all_iff).mpr
    (ae_abs_lambdaMin_le_frobenius_norm_martingale hreg hmeas hΔt hp_star hEM hint hdeg),
    (martingale_logHessianMartingale hreg hmeas hΔt hp_star hEM hint
      ).ae_tendsto_inv_smul_sqrt_mul_log_zero hM_sq_int ⟨C, hC⟩] with ω hbound hlim
  rw [tendsto_zero_iff_abs_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ abs_nonneg _) ?_
    (tendsto_zero_iff_norm_tendsto_zero.mp hlim)
  filter_upwards [Filter.eventually_ge_atTop 3] with t ht
  dsimp only [Function.comp_def]
  have hs_pos : 0 < Real.sqrt (t : ℝ) * Real.log (t : ℝ) :=
    mul_pos (Real.sqrt_pos.mpr (by positivity))
      (Real.log_pos (by exact_mod_cast (by omega : 1 < t)))
  rw [abs_div, abs_of_pos hs_pos, div_eq_inv_mul, norm_smul,
    Real.norm_of_nonneg (inv_nonneg.mpr hs_pos.le)]
  exact mul_le_mul_of_nonneg_left (hbound t) (inv_nonneg.mpr hs_pos.le)

/-- Helper corollary deriving the $o(\sqrt{t}\log t)$ eigenvalue envelope directly from
square-integrability and uniformly bounded conditional second moments of `logHessianStep`. -/
theorem eigenvalue_envelope_of_step_sq_cond_bdd
    (hstep_sq_int : ∀ k, Integrable (fun ω ↦
      ‖logHessianStep a σ Δt (fun m ↦ X m ω) (fun m ↦ Y m ω) k (paramLog p_star)‖ ^ 2) P)
    (hstep_cond_bdd : ∃ C : ℝ, 0 < C ∧ ∀ k, ∀ᵐ ω ∂P,
      P[fun ω' ↦ ‖logHessianStep a σ Δt (fun m ↦ X m ω') (fun m ↦ Y m ω') k
        (paramLog p_star)‖ ^ 2 | ℱ k] ω ≤ C) :
    ∀ᵐ ω ∂P, Tendsto (fun t : ℕ ↦
      (logHessian a σ Δt (fun m ↦ X m ω) (fun m ↦ Y m ω) t (paramLog p_star)).lambdaMin /
        (Real.sqrt (t : ℝ) * Real.log (t : ℝ))) atTop (𝓝 0) := by
  have hq : paramExp (paramLog p_star) ∈ Pset := by
    rwa [paramExp_paramLog (hreg.subset_positiveOrthant hp_star)]
  have hpyth : ∀ k,
      Integrable (fun ω ↦ ‖logHessianMartingale a σ Δt X Y ℱ P p_star (k + 1) ω -
        logHessianMartingale a σ Δt X Y ℱ P p_star k ω‖ ^ 2) P ∧
      P[fun ω' ↦ ‖logHessianMartingale a σ Δt X Y ℱ P p_star (k + 1) ω' -
        logHessianMartingale a σ Δt X Y ℱ P p_star k ω'‖ ^ 2 | ℱ k] ≤ᵐ[P]
        P[fun ω' ↦ ‖logHessianStep a σ Δt (fun m ↦ X m ω') (fun m ↦ Y m ω') k
          (paramLog p_star)‖ ^ 2 | ℱ k] := fun k ↦ by
    let D : Ω → Matrix (Fin d_p) (Fin d_p) ℝ := fun ω ↦
      logHessianStep a σ Δt (fun m ↦ X m ω) (fun m ↦ Y m ω) k (paramLog p_star)
    obtain ⟨h1, h2⟩ := condExp_frobenius_norm_sub_condExp_sq_le (ℱ.le k)
      ((stronglyMeasurable_logHessianStep_succ hEM.adapted_X hEM.adapted_Y
        hreg hmeas hΔt hp_star k).mono (ℱ.le (k + 1))) (hstep_sq_int k)
    have hdiff_eq : (fun ω ↦ logHessianMartingale a σ Δt X Y ℱ P p_star (k + 1) ω -
        logHessianMartingale a σ Δt X Y ℱ P p_star k ω) = fun ω ↦ D ω - P[D | ℱ k] ω := by
      have hsucc : (fun ω' ↦
          logHessian a σ Δt (fun m ↦ X m ω') (fun m ↦ Y m ω') (k + 1) (paramLog p_star) -
            logHessian a σ Δt (fun m ↦ X m ω') (fun m ↦ Y m ω') k (paramLog p_star)) = D :=
        funext fun ω' ↦ by
          rw [logHessian_succ hreg hΔt (fun m ↦ X m ω') (fun m ↦ Y m ω') k hq, add_sub_cancel_left]
      ext ω i j
      rw [logHessianMartingale_def, logHessianMartingale_def,
        MeasureTheory.matrixDoobMartingale_def, MeasureTheory.matrixDoobMartingale_def,
        MeasureTheory.matrixDoobPredictable_succ, hsucc]
      simp only [Matrix.sub_apply, Matrix.add_apply]
      have hsk := congrFun (congrFun (congrFun hsucc ω) i) j
      rw [Matrix.sub_apply] at hsk; dsimp only [D] at hsk; linarith
    exact ⟨h1.congr (ae_of_all _ fun ω ↦ by dsimp only; rw [congrFun hdiff_eq ω]),
      (congrArg (fun g : Ω → Matrix (Fin d_p) (Fin d_p) ℝ ↦
        P[fun ω' ↦ ‖g ω'‖ ^ 2 | ℱ k]) hdiff_eq) ▸ h2⟩
  obtain ⟨C, hC_pos, hC⟩ := hstep_cond_bdd
  refine eigenvalue_envelope_completely_degenerate hreg hmeas hΔt hp_star hEM hint hdeg
    (fun k ↦ (hpyth k).1) ⟨C, hC_pos, fun k ↦ ?_⟩
  filter_upwards [(hpyth k).2, hC k] with ω h1 h2; exact h1.trans h2

end DegenerateEnvelope

end CompleteDegeneracy

end Papers.arxiv_2610_38615
