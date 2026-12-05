module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Silouanos Brazitikos, Colin Tang, Tomasz
   Tkocz, "Moments of sums of exponentials, beyond CHS", arXiv:2602.03058,
   https://arxiv.org/abs/2602.03058. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_03058.Defs
public import Papers.arxiv_2602_03058.AuxLemmas
public import Papers.arxiv_2602_03058.HunterBeyondCHS
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Group.Convolution
import Mathlib.MeasureTheory.Integral.Prod
import PaperLib.Probability.ExtremeValue.OrderStatisticSpacing.Renyi
import PaperLib.Probability.RandomMatrix.SpectralConcentration

/-!
# Asymptotic Sharpness and Concluding Remarks (`arXiv:2602.03058`)

This module formalizes Remark 2 (asymptotic sharpness of Theorem 1 along the balanced alternating
vectors) and Section 4 (the Gamma-exponential identity and log-convexity of the Gaussian moment
ratio for symmetric paired coefficients) of:

* Silouanos Brazitikos, Colin Tang, and Tomasz Tkocz,
  *"Moments of sums of exponentials, beyond CHS"*, `arXiv:2602.03058`.

## Main results

* `Papers.arxiv_2602_03058.expLinearCombMoment_symmetric_paired` and
  `Papers.arxiv_2602_03058.expLinearCombMoment_div_stdGaussianAbsMoment_symmetric_paired`:
  Gaussian scale-mixture moment factorization for symmetric paired coefficients
  (`exps-moments.tex:191, 758–760`).
* `Papers.arxiv_2602_03058.tendsto_expLinearCombLpNorm_balancedAlternatingVec`: **Remark 2**
  (, `exps-moments.tex:191`),
  `‖S_{x_⋆(m)}‖_p → ‖G‖_p` as `m → ∞` for `p ≥ 2`.
* `Papers.arxiv_2602_03058.integral_mul_gammaMeasure_eq_add_exp`: Section 4.1 Gamma-exponential
  identity (`exps-moments.tex:735`), `𝔼[X Φ(X)] = γ 𝔼[Φ(X + ℰ)]` for independent `X ∼ Γ(γ, 1)`
  and `ℰ ∼ Exp(1)`.
* `Papers.arxiv_2602_03058.convexOn_log_moment_ratio_symmetric_paired_Ici` and
  `Papers.arxiv_2602_03058.convexOn_log_moment_ratio_symmetric_paired`: Section 4.2
  log-convexity of `p ↦ 𝔼|S_x|^p / 𝔼|G|^p` for symmetric paired coefficients
  (`exps-moments.tex:758–760`).

All results are proved under standard Lean axioms.
-/

public section

open scoped BigOperators ENNReal NNReal Topology ProbabilityTheory
open Filter MeasureTheory ProbabilityTheory Real Set

namespace Papers.arxiv_2602_03058

private theorem isProb_map' {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} [IsProbabilityMeasure μ] {f : α → β} (hf : Measurable f) :
    IsProbabilityMeasure (μ.map f) :=
  ⟨by rw [Measure.map_apply hf MeasurableSet.univ, preimage_univ, measure_univ]⟩

/-! ### 1. Symmetric paired Gaussian scale mixture representation -/

/-- Exact moment factorization for symmetric paired coefficients (`exps-moments.tex:191, 758–760`):
if `x : Fin (2 * m) → ℝ` has pairs `(a_k, -a_k)`, then for every `p ≥ 0`,
`𝔼|S_x|^p = 𝔼|G|^p · 𝔼[(2 ∑_{k=1}^m a_k^2 ℰ_k)^(p/2)]`. -/
theorem expLinearCombMoment_symmetric_paired {m : ℕ} (a : Fin m → ℝ)
    {x : Fin (2 * m) → ℝ}
    (hx : ∀ k : Fin m, x ⟨2 * k.1, by omega⟩ = a k ∧ x ⟨2 * k.1 + 1, by omega⟩ = -a k)
    {p : ℝ} (hp : 0 ≤ p) :
    expLinearCombMoment p x =
      stdGaussianAbsMoment p *
        ∫ ω, (2 * ∑ k : Fin m, (a k) ^ 2 * ω k) ^ (p / 2) ∂iidExpMeasure m := by
  let ν : Measure ℝ := (expMeasure 1).map (fun t : ℝ ↦ Real.sqrt (2 * t))
  have hmeas_sqrt : Measurable (fun t : ℝ ↦ Real.sqrt (2 * t)) := by fun_prop
  have _ : IsProbabilityMeasure ν := isProb_map' hmeas_sqrt
  let X : Fin m → (Fin (2 * m) → ℝ) → ℝ :=
    fun k ω ↦ ω ⟨2 * k.1, by omega⟩ - ω ⟨2 * k.1 + 1, by omega⟩
  have hsum_eq : ∀ ω : Fin (2 * m) → ℝ, expLinearComb x ω = ∑ k : Fin m, a k * X k ω := by
    intro ω
    rw [expLinearComb_apply]
    let e : Fin m × Fin 2 ≃ Fin (2 * m) :=
      { toFun := fun p ↦ ⟨2 * p.1.1 + p.2.1, by omega⟩
        invFun := fun i ↦ (⟨i.1 / 2, by omega⟩, ⟨i.1 % 2, by omega⟩)
        left_inv := fun ⟨⟨k, hk⟩, ⟨r, hr⟩⟩ ↦ by
          ext <;> dsimp <;> omega
        right_inv := fun ⟨i, hi⟩ ↦ by
          ext; dsimp; omega }
    rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Fin.sum_univ_two]
    dsimp only [e, Equiv.coe_fn_mk, Fin.val_zero, Fin.val_one, X]
    simp only [add_zero]
    rw [(hx k).1, (hx k).2]
    ring
  have hindep : iIndepFun X (iidExpMeasure (2 * m)) := by
    let S : Fin m → Finset (Fin (2 * m)) :=
      fun k ↦ {⟨2 * k.1, by omega⟩, ⟨2 * k.1 + 1, by omega⟩}
    have hdisj : Pairwise (Function.onFun Disjoint S) := by
      intro k₁ k₂ hne
      simp only [Function.onFun, S, Finset.disjoint_iff_ne]
      intro u hu v hv huv
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
      rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;>
        have hval := congr_arg Fin.val huv <;> dsimp at hval <;>
        exact hne (Fin.ext (by omega))
    have hfin := ProbabilityTheory.iIndepFun.finsets_comp
      (fun j : Fin (2 * m) ↦ (measurable_pi_apply j).aemeasurable)
      (iIndepFun_eval_iidExpMeasure (2 * m)) S hdisj
    let g : (k : Fin m) → (S k → ℝ) → ℝ := fun k f ↦
      f ⟨⟨2 * k.1, by omega⟩, by simp [S]⟩ - f ⟨⟨2 * k.1 + 1, by omega⟩, by simp [S]⟩
    have hg : ∀ k : Fin m, Measurable (g k) := fun k ↦
      (measurable_pi_apply _).sub (measurable_pi_apply _)
    exact hfin.comp g hg
  have hlaw : ∀ k : Fin m, HasLaw (X k) (gaussianScaleMixture ν) (iidExpMeasure (2 * m)) := by
    intro k
    have hne : (⟨2 * k.1, by omega⟩ : Fin (2 * m)) ≠ ⟨2 * k.1 + 1, by omega⟩ := by
      intro h; have := congr_arg Fin.val h; dsimp at this; omega
    have hind := (iIndepFun_eval_iidExpMeasure (2 * m)).indepFun hne
    have hpair : (iidExpMeasure (2 * m)).map
        (fun ω : Fin (2 * m) → ℝ ↦ (ω ⟨2 * k.1, by omega⟩, ω ⟨2 * k.1 + 1, by omega⟩)) =
        (expMeasure 1).prod (expMeasure 1) := by
      rw [(indepFun_iff_map_prod_eq_prod_map_map (measurable_pi_apply _).aemeasurable
        (measurable_pi_apply _).aemeasurable).mp hind,
        (hasLaw_eval_iidExpMeasure _).map_eq, (hasLaw_eval_iidExpMeasure _).map_eq]
    have hX_meas : Measurable (X k) := (measurable_pi_apply _).sub (measurable_pi_apply _)
    refine ⟨hX_meas.aemeasurable, ?_⟩
    have hcomp : X k = (fun q : ℝ × ℝ ↦ q.1 - q.2) ∘
        (fun ω : Fin (2 * m) → ℝ ↦ (ω ⟨2 * k.1, by omega⟩, ω ⟨2 * k.1 + 1, by omega⟩)) := rfl
    have hsub_meas : Measurable (fun q : ℝ × ℝ ↦ q.1 - q.2) := by fun_prop
    have hpair_meas : Measurable
        (fun ω : Fin (2 * m) → ℝ ↦ (ω ⟨2 * k.1, by omega⟩, ω ⟨2 * k.1 + 1, by omega⟩)) :=
      (measurable_pi_apply _).prodMk (measurable_pi_apply _)
    rw [hcomp, ← Measure.map_map hsub_meas hpair_meas, hpair]
    exact expSubExp_eq_gaussianScaleMixture
  have hmix := integral_rpow_abs_sum_mul_gaussianScaleMixture hindep hlaw a hp
  have hPν : (iidExpMeasure m).map (fun ω : Fin m → ℝ ↦ fun k : Fin m ↦ Real.sqrt (2 * ω k)) =
      Measure.pi (fun _ : Fin m ↦ ν) := by
    rw [iidExpMeasure_def, Measure.pi_map_pi (fun _ ↦ hmeas_sqrt.aemeasurable)]
  have hmeas_sq : Measurable (fun ω : Fin m → ℝ ↦ fun k : Fin m ↦ Real.sqrt (2 * ω k)) :=
    Measurable.of_eval fun k ↦ hmeas_sqrt.comp (measurable_pi_apply k)
  have hcont_y : Continuous (fun y : Fin m → ℝ ↦ (∑ k : Fin m, (a k) ^ 2 * (y k) ^ 2) ^ (p / 2)) :=
    (by fun_prop : Continuous fun y : Fin m → ℝ ↦ ∑ k : Fin m, (a k) ^ 2 * (y k) ^ 2).rpow_const
      fun _ ↦ Or.inr (by linarith)
  rw [expLinearCombMoment_def]
  simp_rw [hsum_eq]
  rw [hmix, ← hPν, integral_map hmeas_sq.aemeasurable hcont_y.aestronglyMeasurable]
  congr 1
  refine integral_congr_ae ?_
  filter_upwards [ae_forall_pos_iidExpMeasure m] with ω hω
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Real.sq_sqrt (by linarith [hω k])]; ring

/-! ### 2. Remark 2: Asymptotic sharpness along the balanced alternating vectors -/

/-- **Remark 2, asymptotic sharpness** (`exps-moments.tex:191`):
for every `p ≥ 2`, `‖S_{x_⋆(m)}‖_p → ‖G‖_p` as `m → ∞` along the balanced alternating unit
vectors `balancedAlternatingVec m`. -/
theorem tendsto_expLinearCombLpNorm_balancedAlternatingVec {p : ℝ} (hp : 2 ≤ p) :
    Tendsto (fun m : ℕ ↦ expLinearCombLpNorm p (balancedAlternatingVec m))
      atTop (𝓝 (stdGaussianLpNorm p)) := by
  have hp0 : 0 < p := by linarith
  have hmom : Tendsto (fun m : ℕ ↦ expLinearCombMoment p (balancedAlternatingVec m))
      atTop (𝓝 (stdGaussianAbsMoment p)) := by
    have hshift : Tendsto (fun m : ℕ ↦ (m : ℝ) - 1 / 2) atTop atTop :=
      tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
    have hpsi : Tendsto (fun m : ℕ ↦ psiSpecialFun (p / 2) ((m : ℝ) - 1 / 2))
        atTop (𝓝 1) :=
      (tendsto_psiSpecialFun_atTop (by linarith : 0 < p / 2)).comp hshift
    have hfactor : Tendsto (fun m : ℕ ↦ (1 - 1 / (2 * (m : ℝ))) ^ (p / 2)) atTop (𝓝 1) := by
      have hdiv : Tendsto (fun m : ℕ ↦ (1 : ℝ) / (2 * (m : ℝ))) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop
          (tendsto_natCast_atTop_atTop.const_mul_atTop zero_lt_two)
      have hsub : Tendsto (fun m : ℕ ↦ 1 - 1 / (2 * (m : ℝ))) atTop (𝓝 1) := by
        simpa using tendsto_const_nhds.sub hdiv
      have hrpow := (continuousAt_rpow_const (1 : ℝ) (p / 2) (Or.inl one_ne_zero)).tendsto.comp hsub
      simpa [Function.comp_def, one_rpow] using hrpow
    have hprod : Tendsto (fun m : ℕ ↦ stdGaussianAbsMoment p *
        ((1 - 1 / (2 * (m : ℝ))) ^ (p / 2) * psiSpecialFun (p / 2) ((m : ℝ) - 1 / 2)))
        atTop (𝓝 (stdGaussianAbsMoment p)) := by
      simpa using (hfactor.mul hpsi).const_mul (stdGaussianAbsMoment p)
    refine hprod.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with m hm
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
    let a : Fin m → ℝ := fun _ ↦ 1 / Real.sqrt (2 * (m : ℝ))
    have hx : ∀ k : Fin m,
        balancedAlternatingVec m ⟨2 * k.1, by omega⟩ = a k ∧
          balancedAlternatingVec m ⟨2 * k.1 + 1, by omega⟩ = -a k := by
      intro k
      constructor
      · simp only [balancedAlternatingVec_def, a, Even.neg_one_pow (even_two_mul k.1)]
      · simp only [balancedAlternatingVec_def, a, pow_succ, Even.neg_one_pow (even_two_mul k.1),
          one_mul, neg_div]
    rw [expLinearCombMoment_symmetric_paired a hx hp0.le]
    congr 1
    have hscale : ∀ ω : Fin m → ℝ,
        (2 * ∑ k : Fin m, (a k) ^ 2 * ω k) = (m : ℝ)⁻¹ * ∑ k : Fin m, ω k := by
      intro ω
      have ha2 : ∀ k : Fin m, (a k) ^ 2 = (2 * (m : ℝ))⁻¹ := fun _ ↦ by
        dsimp only [a]; rw [one_div, inv_pow, Real.sq_sqrt (by positivity)]
      simp_rw [ha2, ← Finset.mul_sum]
      field_simp [hm_pos.ne']
    have hint_eq : (∫ ω, (2 * ∑ k : Fin m, (a k) ^ 2 * ω k) ^ (p / 2) ∂iidExpMeasure m) =
        (m : ℝ) ^ (-(p / 2)) * ∫ ω, (∑ k : Fin m, ω k) ^ (p / 2) ∂iidExpMeasure m := by
      rw [← integral_const_mul]
      refine integral_congr_ae ?_
      filter_upwards [ae_forall_pos_iidExpMeasure m] with ω hω
      rw [hscale ω, mul_rpow (inv_nonneg.mpr hm_pos.le) (Finset.sum_nonneg fun k _ ↦ (hω k).le),
        inv_rpow hm_pos.le, rpow_neg hm_pos.le]
    have hgamma : (∫ ω, (∑ k : Fin m, ω k) ^ (p / 2) ∂iidExpMeasure m) =
        Real.Gamma ((m : ℝ) + p / 2) / Real.Gamma (m : ℝ) := by
      have hmap := ProbabilityTheory.map_sum_pi_expMeasure_eq_gammaMeasure hm zero_lt_one
      rw [← iidExpMeasure_def] at hmap
      have hmeas_sum : Measurable (fun ω : Fin m → ℝ ↦ ∑ k : Fin m, ω k) := by fun_prop
      have hcont_rpow : Continuous (fun t : ℝ ↦ t ^ (p / 2)) :=
        continuous_id.rpow_const fun _ ↦ Or.inr (by linarith)
      have h1 := integral_map (μ := iidExpMeasure m) hmeas_sum.aemeasurable
        hcont_rpow.aestronglyMeasurable
      rw [hmap, TauCeti.Probability.integral_rpow_gammaMeasure hm_pos zero_lt_one (by linarith)]
        at h1
      simpa using h1.symm
    rw [hint_eq, hgamma, psiSpecialFun_def]
    have hm_half : (0 : ℝ) < (m : ℝ) - 1 / 2 := by
      have : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
      linarith
    have harg1 : (m : ℝ) - 1 / 2 + p / 2 + 1 / 2 = (m : ℝ) + p / 2 := by ring
    have harg2 : (m : ℝ) - 1 / 2 + 1 / 2 = (m : ℝ) := by ring
    rw [harg1, harg2]
    have hsub_eq : 1 - 1 / (2 * (m : ℝ)) = ((m : ℝ) - 1 / 2) / (m : ℝ) := by
      field_simp [hm_pos.ne']
    rw [hsub_eq, div_rpow hm_half.le hm_pos.le, rpow_neg hm_pos.le]
    have hmhp : ((m : ℝ) - 1 / 2) ^ (p / 2) ≠ 0 := (rpow_pos_of_pos hm_half _).ne'
    have hmul : (((m : ℝ) - 1 / 2) ^ (p / 2) / (m : ℝ) ^ (p / 2)) *
        (Real.Gamma ((m : ℝ) + p / 2) / (((m : ℝ) - 1 / 2) ^ (p / 2) * Real.Gamma (m : ℝ))) =
        ((m : ℝ) ^ (p / 2))⁻¹ * (Real.Gamma ((m : ℝ) + p / 2) / Real.Gamma (m : ℝ)) := by
      have hden : (m : ℝ) ^ (p / 2) * (((m : ℝ) - 1 / 2) ^ (p / 2) * Real.Gamma (m : ℝ)) =
          ((m : ℝ) ^ (p / 2) * Real.Gamma (m : ℝ)) * ((m : ℝ) - 1 / 2) ^ (p / 2) := by ring
      rw [div_mul_div_comm, mul_comm (((m : ℝ) - 1 / 2) ^ (p / 2)) (Real.Gamma _),
        hden, mul_div_mul_right _ _ hmhp, inv_mul_eq_div, div_div, mul_comm (Real.Gamma _)]
    exact hmul
  have hcont : ContinuousAt (fun t : ℝ ↦ t ^ (1 / p)) (stdGaussianAbsMoment p) :=
    continuousAt_rpow_const _ _ (Or.inl (stdGaussianAbsMoment_pos hp0.le).ne')
  simpa [expLinearCombLpNorm_def, stdGaussianLpNorm_def, Function.comp_def] using
    hcont.tendsto.comp hmom

/-! ### 3. Section 4.1: Gamma-exponential identity -/

private theorem expMeasure_one_eq_gammaMeasure : expMeasure 1 = gammaMeasure 1 1 := by
  have h := ProbabilityTheory.map_sum_pi_expMeasure_eq_gammaMeasure (k := 1) one_pos zero_lt_one
  simp only [Nat.cast_one, Fin.sum_univ_one] at h
  rw [← h]
  exact (measurePreserving_eval (fun _ : Fin 1 ↦ expMeasure 1) 0).map_eq.symm

/-- **Section 4.1 Gamma-exponential identity** (`exps-moments.tex:735`):
for every `γ > 0` and `Φ : ℝ → ℝ` with `x ↦ x * Φ x` integrable under `Γ(γ, 1)`,
`𝔼[X Φ(X)] = γ 𝔼[Φ(X + ℰ)]` for independent `X ∼ Γ(γ, 1)` and `ℰ ∼ Exp(1)`. -/
theorem integral_mul_gammaMeasure_eq_add_exp {γ : ℝ} (hγ : 0 < γ) {Φ : ℝ → ℝ}
    (hΦ : Integrable (fun x : ℝ ↦ x * Φ x) (gammaMeasure γ 1)) :
    (∫ x, x * Φ x ∂gammaMeasure γ 1) =
      γ * ∫ p, Φ (p.1 + p.2) ∂((gammaMeasure γ 1).prod (expMeasure 1)) := by
  have hconv : ((gammaMeasure γ 1).prod (expMeasure 1)).map (fun p : ℝ × ℝ ↦ p.1 + p.2) =
      gammaMeasure (γ + 1) 1 := by
    rw [expMeasure_one_eq_gammaMeasure]
    exact TauCeti.Probability.gammaMeasure_conv_gammaMeasure hγ zero_lt_one zero_lt_one
  have hΦ_int_gam1 : Integrable Φ (gammaMeasure (γ + 1) 1) := by
    rw [TauCeti.Probability.integrable_gammaMeasure_iff_integrableOn_Ioi (by linarith) zero_lt_one]
    have h1 := (TauCeti.Probability.integrable_gammaMeasure_iff_integrableOn_Ioi hγ zero_lt_one
      (fun x : ℝ ↦ x * Φ x)).mp hΦ
    have h2 : IntegrableOn
        (fun x : ℝ ↦ γ⁻¹ * ((1 ^ γ / Real.Gamma γ * x ^ (γ - 1) * Real.exp (-(1 * x))) •
          (x * Φ x))) (Ioi 0) :=
      h1.const_mul γ⁻¹
    refine h2.congr_fun (fun x hx ↦ ?_) measurableSet_Ioi
    have hx0 : 0 < x := hx
    simp only [smul_eq_mul, one_rpow, one_mul, Real.Gamma_add_one hγ.ne']
    have hpow : x ^ (γ + 1 - 1) = x ^ (γ - 1) * x := by
      rw [show γ + 1 - 1 = (γ - 1) + 1 by ring, rpow_add_one hx0.ne']
    rw [hpow]
    have hGne : Real.Gamma γ ≠ 0 := (Real.Gamma_pos_of_pos hγ).ne'
    field_simp [hγ.ne', hGne]
  have hmap_int : (∫ p, Φ (p.1 + p.2) ∂((gammaMeasure γ 1).prod (expMeasure 1))) =
      ∫ x, Φ x ∂gammaMeasure (γ + 1) 1 := by
    rw [← hconv, integral_map (by fun_prop) (by rw [hconv]; exact hΦ_int_gam1.aestronglyMeasurable)]
  rw [hmap_int,
    TauCeti.Probability.integral_gammaMeasure_eq_integral_Ioi hγ zero_lt_one,
    TauCeti.Probability.integral_gammaMeasure_eq_integral_Ioi (by linarith) zero_lt_one,
    ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_
  have hx0 : 0 < x := hx
  simp only [smul_eq_mul, one_rpow, one_mul, Real.Gamma_add_one hγ.ne']
  have hpow : x ^ (γ + 1 - 1) = x ^ (γ - 1) * x := by
    rw [show γ + 1 - 1 = (γ - 1) + 1 by ring, rpow_add_one hx0.ne']
  rw [hpow]
  have hGne : Real.Gamma γ ≠ 0 := (Real.Gamma_pos_of_pos hγ).ne'
  field_simp [hγ.ne', hGne]

/-! ### 4. Section 4.2: Log-convexity for symmetric paired coefficients -/

/-- Exact moment-ratio formula for symmetric paired coefficients (`exps-moments.tex:759`):
`𝔼|S_x|^p / 𝔼|G|^p = 𝔼[(2 ∑_{k=1}^m a_k^2 ℰ_k)^(p/2)]` for all `p ≥ 0`. -/
theorem expLinearCombMoment_div_stdGaussianAbsMoment_symmetric_paired {m : ℕ} (a : Fin m → ℝ)
    {x : Fin (2 * m) → ℝ}
    (hx : ∀ k : Fin m, x ⟨2 * k.1, by omega⟩ = a k ∧ x ⟨2 * k.1 + 1, by omega⟩ = -a k)
    {p : ℝ} (hp : 0 ≤ p) :
    expLinearCombMoment p x / stdGaussianAbsMoment p =
      ∫ ω, (2 * ∑ k : Fin m, (a k) ^ 2 * ω k) ^ (p / 2) ∂iidExpMeasure m := by
  rw [expLinearCombMoment_symmetric_paired a hx hp,
    mul_div_cancel_left₀ _ (stdGaussianAbsMoment_pos hp).ne']

/-- **Section 4.2 Log-convexity for symmetric paired coefficients** (`exps-moments.tex:758–760`):
if `x : Fin (2 * m) → ℝ` has symmetric pairs `(a_k, -a_k)` with some `a_k ≠ 0`, then
`p ↦ log (𝔼|S_x|^p / 𝔼|G|^p)` is convex on `[0, +∞)`. -/
theorem convexOn_log_moment_ratio_symmetric_paired_Ici {m : ℕ} (a : Fin m → ℝ)
    (ha : ∃ k : Fin m, a k ≠ 0) {x : Fin (2 * m) → ℝ}
    (hx : ∀ k : Fin m, x ⟨2 * k.1, by omega⟩ = a k ∧ x ⟨2 * k.1 + 1, by omega⟩ = -a k) :
    ConvexOn ℝ (Ici (0 : ℝ))
      (fun p : ℝ ↦ Real.log (expLinearCombMoment p x / stdGaussianAbsMoment p)) := by
  let R : (Fin m → ℝ) → ℝ := fun ω ↦ 2 * ∑ k : Fin m, (a k) ^ 2 * ω k
  have hR_cont : Continuous R := by
    dsimp only [R]; fun_prop
  have hR_ae_pos : ∀ᵐ ω ∂iidExpMeasure m, 0 < R ω := by
    filter_upwards [ae_forall_pos_iidExpMeasure m] with ω hω
    rcases ha with ⟨k₀, hk₀⟩
    have hterm : 0 < (a k₀) ^ 2 * ω k₀ := mul_pos (sq_pos_of_ne_zero hk₀) (hω k₀)
    have hle := Finset.single_le_sum (f := fun k : Fin m ↦ (a k) ^ 2 * ω k)
      (fun k _ ↦ mul_nonneg (sq_nonneg (a k)) (hω k).le) (Finset.mem_univ k₀)
    dsimp only [R]; linarith
  have hR_int : ∀ {q : ℝ}, 0 ≤ q → Integrable (fun ω ↦ (R ω) ^ q) (iidExpMeasure m) := by
    intro q hq
    have h1 := integrable_rpow_abs_expLinearComb (fun k : Fin m ↦ 2 * (a k) ^ 2) hq
    refine h1.congr ?_
    filter_upwards [ae_forall_pos_iidExpMeasure m] with ω hω
    have heq : expLinearComb (fun k : Fin m ↦ 2 * (a k) ^ 2) ω = R ω := by
      dsimp only [R]; rw [expLinearComb_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ by ring
    have hnn : 0 ≤ R ω :=
      mul_nonneg zero_le_two (Finset.sum_nonneg fun k _ ↦ mul_nonneg (sq_nonneg _) (hω k).le)
    rw [heq, abs_of_nonneg hnn]
  have hR_int_pos : ∀ {q : ℝ}, 0 ≤ q → 0 < ∫ ω, (R ω) ^ q ∂iidExpMeasure m := by
    intro q hq
    rw [integral_pos_iff_support_of_nonneg_ae
      (hR_ae_pos.mono fun ω hω ↦ rpow_nonneg hω.le q) (hR_int hq)]
    have hnull : iidExpMeasure m (Function.support fun ω ↦ (R ω) ^ q)ᶜ = 0 :=
      ae_iff.mp (hR_ae_pos.mono fun ω hω ↦ (rpow_pos_of_pos hω q).ne')
    have h1 : (1 : ℝ≥0∞) ≤ iidExpMeasure m (Function.support fun ω ↦ (R ω) ^ q) := by
      calc
        (1 : ℝ≥0∞) = iidExpMeasure m univ := measure_univ.symm
        _ = iidExpMeasure m ((Function.support fun ω ↦ (R ω) ^ q) ∪
              (Function.support fun ω ↦ (R ω) ^ q)ᶜ) := by rw [union_compl_self]
        _ ≤ iidExpMeasure m (Function.support fun ω ↦ (R ω) ^ q) +
              iidExpMeasure m (Function.support fun ω ↦ (R ω) ^ q)ᶜ := measure_union_le _ _
        _ = iidExpMeasure m (Function.support fun ω ↦ (R ω) ^ q) := by rw [hnull, add_zero]
    exact lt_of_lt_of_le zero_lt_one h1
  refine ⟨convex_Ici 0, fun p₁ hp₁ p₂ hp₂ t₁ t₂ ht₁ ht₂ ht12 ↦ ?_⟩
  have hp1 : 0 ≤ p₁ := hp₁
  have hp2 : 0 ≤ p₂ := hp₂
  have hp12 : 0 ≤ t₁ * p₁ + t₂ * p₂ := by nlinarith
  simp only [smul_eq_mul]
  rw [expLinearCombMoment_div_stdGaussianAbsMoment_symmetric_paired a hx hp1,
    expLinearCombMoment_div_stdGaussianAbsMoment_symmetric_paired a hx hp2,
    expLinearCombMoment_div_stdGaussianAbsMoment_symmetric_paired a hx hp12]
  change Real.log (∫ ω, (R ω) ^ ((t₁ * p₁ + t₂ * p₂) / 2) ∂iidExpMeasure m) ≤
    t₁ * Real.log (∫ ω, (R ω) ^ (p₁ / 2) ∂iidExpMeasure m) +
      t₂ * Real.log (∫ ω, (R ω) ^ (p₂ / 2) ∂iidExpMeasure m)
  rcases eq_or_lt_of_le ht₁ with rfl | ht₁_pos
  · have ht₂_eq : t₂ = 1 := by linarith
    rw [ht₂_eq]; simp
  rcases eq_or_lt_of_le ht₂ with rfl | ht₂_pos
  · have ht₁_eq : t₁ = 1 := by linarith
    rw [ht₁_eq]; simp
  have hr1 : 1 < 1 / t₁ := by rw [one_lt_div ht₁_pos]; linarith
  have hr2 : 1 < 1 / t₂ := by rw [one_lt_div ht₂_pos]; linarith
  have hconj : (1 / t₁).HolderConjugate (1 / t₂) := by
    rw [Real.holderConjugate_iff]
    refine ⟨hr1, ?_⟩
    simp [one_div, inv_inv, ht12]
  let f : (Fin m → ℝ) → ℝ := fun ω ↦ (R ω) ^ (t₁ * (p₁ / 2))
  let g : (Fin m → ℝ) → ℝ := fun ω ↦ (R ω) ^ (t₂ * (p₂ / 2))
  have hf_nn : 0 ≤ᵐ[iidExpMeasure m] f := hR_ae_pos.mono fun ω hω ↦ rpow_nonneg hω.le _
  have hg_nn : 0 ≤ᵐ[iidExpMeasure m] g := hR_ae_pos.mono fun ω hω ↦ rpow_nonneg hω.le _
  have hf_meas : AEStronglyMeasurable f (iidExpMeasure m) :=
    (hR_cont.rpow_const fun _ ↦ Or.inr (by positivity)).aestronglyMeasurable
  have hg_meas : AEStronglyMeasurable g (iidExpMeasure m) :=
    (hR_cont.rpow_const fun _ ↦ Or.inr (by positivity)).aestronglyMeasurable
  have hf_lp : MemLp f (ENNReal.ofReal (1 / t₁)) (iidExpMeasure m) := by
    rw [← integrable_norm_rpow_iff hf_meas (ENNReal.ofReal_pos.mpr (by positivity)).ne'
      ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal (by positivity)]
    refine (hR_int (by linarith : 0 ≤ p₁ / 2)).congr ?_
    filter_upwards [hR_ae_pos] with ω hω
    dsimp only [f]
    rw [Real.norm_of_nonneg (rpow_nonneg hω.le _), ← rpow_mul hω.le,
      show t₁ * (p₁ / 2) * (1 / t₁) = p₁ / 2 by field_simp [ht₁_pos.ne']]
  have hg_lp : MemLp g (ENNReal.ofReal (1 / t₂)) (iidExpMeasure m) := by
    rw [← integrable_norm_rpow_iff hg_meas (ENNReal.ofReal_pos.mpr (by positivity)).ne'
      ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal (by positivity)]
    refine (hR_int (by linarith : 0 ≤ p₂ / 2)).congr ?_
    filter_upwards [hR_ae_pos] with ω hω
    dsimp only [g]
    rw [Real.norm_of_nonneg (rpow_nonneg hω.le _), ← rpow_mul hω.le,
      show t₂ * (p₂ / 2) * (1 / t₂) = p₂ / 2 by field_simp [ht₂_pos.ne']]
  have hholder := integral_mul_le_Lp_mul_Lq_of_nonneg hconj hf_nn hg_nn hf_lp hg_lp
  have hprod_eq : (∫ ω, f ω * g ω ∂iidExpMeasure m) =
      ∫ ω, (R ω) ^ ((t₁ * p₁ + t₂ * p₂) / 2) ∂iidExpMeasure m := by
    refine integral_congr_ae ?_
    filter_upwards [hR_ae_pos] with ω hω
    dsimp only [f, g]
    rw [← rpow_add hω]
    congr 1; ring
  have hf_int_eq : (∫ ω, f ω ^ (1 / t₁) ∂iidExpMeasure m) =
      ∫ ω, (R ω) ^ (p₁ / 2) ∂iidExpMeasure m := by
    refine integral_congr_ae ?_
    filter_upwards [hR_ae_pos] with ω hω
    dsimp only [f]
    rw [← rpow_mul hω.le, show t₁ * (p₁ / 2) * (1 / t₁) = p₁ / 2 by field_simp [ht₁_pos.ne']]
  have hg_int_eq : (∫ ω, g ω ^ (1 / t₂) ∂iidExpMeasure m) =
      ∫ ω, (R ω) ^ (p₂ / 2) ∂iidExpMeasure m := by
    refine integral_congr_ae ?_
    filter_upwards [hR_ae_pos] with ω hω
    dsimp only [g]
    rw [← rpow_mul hω.le, show t₂ * (p₂ / 2) * (1 / t₂) = p₂ / 2 by field_simp [ht₂_pos.ne']]
  rw [hprod_eq, hf_int_eq, hg_int_eq, one_div_one_div, one_div_one_div] at hholder
  have hpos12 := hR_int_pos (q := (t₁ * p₁ + t₂ * p₂) / 2) (by linarith)
  have hpos1 := hR_int_pos (q := p₁ / 2) (by linarith)
  have hpos2 := hR_int_pos (q := p₂ / 2) (by linarith)
  have hlog := Real.log_le_log hpos12 hholder
  rw [Real.log_mul (rpow_pos_of_pos hpos1 t₁).ne' (rpow_pos_of_pos hpos2 t₂).ne',
    Real.log_rpow hpos1, Real.log_rpow hpos2] at hlog
  exact hlog

/-- **Section 4.2 Log-convexity on `(2, +∞)`** (`exps-moments.tex:756–760`): restriction of
`convexOn_log_moment_ratio_symmetric_paired_Ici` to `(2, +∞)`. -/
theorem convexOn_log_moment_ratio_symmetric_paired {m : ℕ} (a : Fin m → ℝ)
    (ha : ∃ k : Fin m, a k ≠ 0) {x : Fin (2 * m) → ℝ}
    (hx : ∀ k : Fin m, x ⟨2 * k.1, by omega⟩ = a k ∧ x ⟨2 * k.1 + 1, by omega⟩ = -a k) :
    ConvexOn ℝ (Ioi (2 : ℝ))
      (fun p : ℝ ↦ Real.log (expLinearCombMoment p x / stdGaussianAbsMoment p)) :=
  (convexOn_log_moment_ratio_symmetric_paired_Ici a ha hx).subset
    (fun t (ht : 2 < t) ↦ show 0 ≤ t by linarith) (convex_Ioi 2)

end Papers.arxiv_2602_03058

end
