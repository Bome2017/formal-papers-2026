module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhankun Luo, M. Berk Sahin, Antesh
   Upadhyay, Behzad Sharif, Abolfazl Hashemi, "RAMPAGE: RAndomized Mid-Point for debiAsed
   Gradient Extrapolation", arXiv:2603.22155 (v2), https://arxiv.org/abs/2603.22155. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Papers.arxiv_2603_22155.GeneralizedLipschitzAndGap

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.Positivity

/-!
# Root-Finding Convergence Guarantees for RAMPAGE

Formalization of Appendix E.1 (`sec:rampage`, lines 645–682) and Appendix G (`sec:esrmp_cocoercive`,
`sec:es_rmp_convergence`, `sec:rampage_alpha_monotone`, lines 1160–1368) of `arXiv:2603.22155v2`.

## Main declarations

- `rampageCocoerciveConst_pos`, `esrmp_cocoercive_descent`, `esrmp_cocoercive`: `O(1/k)` expected
  convergence for Lipschitz cocoercive operators (`0 < η ≤ 2 μ` and `η < 1 / (√2 L)`).
- `rampageCohypoConst_zero_pos_iff`, `es_rmp_convergence_descent`, `es_rmp_convergence`,
  `thm_es_rmp_monotone`: `O(1/k)` expected convergence for Lipschitz cohypomonotone and monotone
  operators with restored `η²` denominator factor.
- `continuous_alphaStepSize_rampageStep`, `rampage_alpha_monotone_descent`,
  `rampage_alpha_monotone`, `rampage_alpha_monotone_tendstoInMeasure`,
  `rampage_alpha_monotone_exists_tendstoInMeasure`, `rampage_alpha_monotone_L1_zero`,
  `rampage_alpha_monotone_half_rate`: adaptive RAMPAGE `O(1/k)` weighted bound, convergence in
  probability, `L₁ = 0` specialization, and Remark 2 `α = 1/2` rate.

## Source correspondence

Read against `arXiv.tex` (`arXiv:2603.22155v2`):
- Theorem 7 (`thm:esrmp_cocoercive`, Appendix E.1, lines 648–654; Appendix G.1,
  `sec:esrmp_cocoercive`, lines 1160–1214): `esrmp_cocoercive_descent`, `esrmp_cocoercive`.
- Theorem 8 (`thm:es_rmp_convergence`, Appendix E.1, lines 657–668; Appendix G.2,
  `sec:es_rmp_convergence`, lines 1217–1281): `rampageCohypoConst_zero_pos_iff`,
  `es_rmp_convergence_descent`, `es_rmp_convergence`, `thm_es_rmp_monotone`.
- Theorem 9 (`thm:rampage_alpha_monotone`, Appendix E.1, lines 671–682; Appendix G.3,
  `sec:rampage_alpha_monotone`, lines 1284–1368): `rampage_alpha_monotone_descent`,
  `rampage_alpha_monotone`, `rampage_alpha_monotone_tendstoInMeasure`,
  `rampage_alpha_monotone_exists_tendstoInMeasure`, `rampage_alpha_monotone_L1_zero`.
- Remark 2 (`rem:alpha_rampage`, Section 3.1, lines 315–324): `rampage_alpha_monotone_half_rate`.

## Source divergence note

- Theorem 8 (`thm:es_rmp_convergence`, `arXiv.tex` line 664 and proof line 1274): omits the `η²`
  factor multiplying `rampageCohypoConst L ρ η` in the denominator; `es_rmp_convergence` and its
  corollaries retain the `η²` factor derived at line 1270.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped InnerProductSpace RealInnerProductSpace

namespace Papers.arxiv_2603_22155

section SharedRootFindingHelpers

private def pickFin (n : ℕ) (p : (Fin n → ℝ) × ℝ) (j : ℕ) : ℝ :=
  if hj : j < n then p.1 ⟨j, hj⟩ else if j = n then p.2 else 0

private lemma pickFin_continuous (n j : ℕ) : Continuous (fun p ↦ pickFin n p j) := by
  by_cases hj : j < n
  · exact ((continuous_apply (⟨j, hj⟩ : Fin n)).comp continuous_fst).congr fun _ ↦ by
      simp [pickFin, hj]
  · by_cases heq : j = n <;> simp [pickFin, hj, heq, continuous_snd, continuous_const]

private lemma pickFin_eq_u {Ω : Type*} (u : ℕ → Ω → ℝ) (t : ℕ) (ω : Ω) {j : ℕ} (hj : j ≤ t) :
    pickFin t (fun i : Fin t ↦ u i.1 ω, u t ω) j = u j ω := by
  by_cases hlt : j < t; · simp [pickFin, hlt]
  · obtain rfl := le_antisymm hj (not_lt.mp hlt); simp [pickFin]

private lemma rampageSeq_congr {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : E → E) (ηFun : E → ℝ) {u₁ u₂ : ℕ → ℝ} (θ₀ : E) (t : ℕ) (h : ∀ j < t, u₁ j = u₂ j) :
    rampageSeq F ηFun u₁ θ₀ t = rampageSeq F ηFun u₂ θ₀ t := by
  induction t with | zero => rfl | succ t ih =>
    simp only [rampageSeq_succ]; rw [ih fun j hj ↦ h j (by omega), h t (by omega)]

private lemma rampageSeq_continuous_of_continuous {E α : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [TopologicalSpace α] {F : E → E} {ηFun : E → ℝ}
    (hstep : Continuous (fun p : E × ℝ ↦ rampageStep F (ηFun p.1) p.2 p.1))
    {u : α → ℕ → ℝ} (hu : ∀ j, Continuous (fun a ↦ u a j)) (θ₀ : E) (t : ℕ) :
    Continuous (fun a ↦ rampageSeq F ηFun (u a) θ₀ t) := by
  induction t with
  | zero => simpa only [rampageSeq_zero] using continuous_const
  | succ t ih => simp only [rampageSeq_succ]; exact hstep.comp (ih.prodMk (hu t))

private lemma continuous_const_rampageStep {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : E → E} (hF : Continuous F) (η : ℝ) :
    Continuous (fun p : E × ℝ ↦ rampageStep F η p.2 p.1) :=
  continuous_fst.sub (continuous_const.smul (hF.comp (continuous_fst.sub
    ((continuous_const.mul continuous_snd).smul (hF.comp continuous_fst)))))

private lemma integral_sq_diff_le_poly3 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : E → E} {η : ℝ} {x θStar : E} (hstep : Continuous (fun s : ℝ ↦ rampageStep F η s x))
    (a₀ a₁ a₂ a₃ : ℝ) (hpt : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      ‖rampageStep F η s x - θStar‖ ^ 2 - ‖x - θStar‖ ^ 2 ≤ a₀ + a₁ * s + a₂ * s ^ 2 + a₃ * s ^ 3) :
    ∫ s in (0 : ℝ)..1, (‖rampageStep F η s x - θStar‖ ^ 2 - ‖x - θStar‖ ^ 2) ≤
      a₀ + a₁ / 2 + a₂ / 3 + a₃ / 4 := by
  have hd : ∀ s ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt
      (fun s ↦ a₀ * s + a₁ / 2 * s ^ 2 + a₂ / 3 * s ^ 3 + a₃ / 4 * s ^ 4)
      (a₀ + a₁ * s + a₂ * s ^ 2 + a₃ * s ^ 3) s := fun s _ ↦
    (((((hasDerivAt_id s).const_mul a₀).add ((hasDerivAt_pow 2 s).const_mul (a₁ / 2))).add
      ((hasDerivAt_pow 3 s).const_mul (a₂ / 3))).add ((hasDerivAt_pow 4 s).const_mul (a₃ / 4)))
      |>.congr_deriv (by norm_num; ring)
  have hc2 : Continuous (fun s : ℝ ↦ a₀ + a₁ * s + a₂ * s ^ 2 + a₃ * s ^ 3) :=
    ((continuous_const.add (continuous_const.mul continuous_id)).add
      (continuous_const.mul (continuous_pow 2))).add (continuous_const.mul (continuous_pow 3))
  exact (intervalIntegral.integral_mono_on zero_le_one ((((hstep.sub continuous_const).norm.pow 2)
    |>.sub continuous_const).intervalIntegrable 0 1) (hc2.intervalIntegrable 0 1) hpt).trans_eq
    ((intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      (hc2.intervalIntegrable 0 1)).trans (by ring))

private lemma rampage_sq_diff_eq_mid {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (F : E → E) (η s : ℝ) (θ θStar : E) :
    ‖rampageStep F η s θ - θStar‖ ^ 2 - ‖θ - θStar‖ ^ 2 =
      -2 * η * ⟪F (rampageMid F η s θ), rampageMid F η s θ - θStar⟫_ℝ +
        η ^ 2 * (1 - 2 * s) * ‖F (rampageMid F η s θ)‖ ^ 2 -
        2 * η ^ 2 * s * ‖F θ‖ ^ 2 + 2 * η ^ 2 * s * ‖F (rampageMid F η s θ) - F θ‖ ^ 2 := by
  set y := rampageMid F η s θ
  have hnorm : ‖rampageStep F η s θ - θStar‖ ^ 2 =
      ‖θ - θStar‖ ^ 2 - 2 * η * ⟪F y, θ - θStar⟫_ℝ + η ^ 2 * ‖F y‖ ^ 2 := by
    rw [show rampageStep F η s θ - θStar = (θ - θStar) - η • F y by simp [y]; abel,
      norm_sub_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
      real_inner_comm (θ - θStar)]; ring
  have hsplit : ⟪F y, θ - θStar⟫_ℝ = ⟪F y, y - θStar⟫_ℝ + 2 * η * s * ⟪F y, F θ⟫_ℝ := by
    rw [show θ - θStar = (y - θStar) + (2 * η * s) • F θ by simp [y]; abel,
      inner_add_right, inner_smul_right]
  have hpol : -2 * ⟪F y, F θ⟫_ℝ = ‖F y - F θ‖ ^ 2 - ‖F y‖ ^ 2 - ‖F θ‖ ^ 2 := by
    rw [norm_sub_sq_real]; ring
  rw [hnorm, hsplit]; linear_combination 2 * η ^ 2 * s * hpol

private lemma rampage_sq_diff_grad_bound {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {F : E → E} {η s : ℝ} {x θStar : E} {c₁ a : ℝ} (ha : 0 < a)
    (hmono : -2 * η * ⟪F (rampageMid F η s x), rampageMid F η s x - θStar⟫_ℝ ≤
      c₁ * ‖F (rampageMid F η s x)‖ ^ 2) :
    ‖rampageStep F η s x - θStar‖ ^ 2 - ‖x - θStar‖ ^ 2 ≤
      (η ^ 2 * (1 - 4 * s) + c₁ + a / 2) * ‖F x‖ ^ 2 +
        (η ^ 2 + c₁ + 2 * (η ^ 2 * (1 - 2 * s) + c₁) ^ 2 / a) *
          ‖F (rampageMid F η s x) - F x‖ ^ 2 := by
  set y := rampageMid F η s x; set A := F y - F x; set b := η ^ 2 * (1 - 2 * s) + c₁
  have hFy : ‖F y‖ ^ 2 = ‖F x‖ ^ 2 + 2 * ⟪F x, A⟫_ℝ + ‖A‖ ^ 2 := by
    rw [show F y = F x + A by simp only [A]; abel, norm_add_sq_real]
  have hgrad : ‖rampageStep F η s x - θStar‖ ^ 2 - ‖x - θStar‖ ^ 2 =
      -2 * η * ⟪F y, y - θStar⟫_ℝ + η ^ 2 * (1 - 4 * s) * ‖F x‖ ^ 2 +
        2 * η ^ 2 * (1 - 2 * s) * ⟪F x, A⟫_ℝ + η ^ 2 * ‖A‖ ^ 2 := by
    linear_combination rampage_sq_diff_eq_mid F η s x θStar + η ^ 2 * (1 - 2 * s) * hFy
  have h1 := hmono.trans_eq (by rw [hFy])
  have h2 : 2 * b * ⟪F x, A⟫_ℝ ≤ (a / 2) * ‖F x‖ ^ 2 + (2 * b ^ 2 / a) * ‖A‖ ^ 2 := by
    have hsq : 0 ≤ ‖a • F x - (2 * b) • A‖ ^ 2 := sq_nonneg _
    rw [norm_sub_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
      real_inner_smul_left, real_inner_smul_right, mul_pow, mul_pow, sq_abs, sq_abs] at hsq
    have heq : a * (a / 2 * ‖F x‖ ^ 2 + 2 * b ^ 2 / a * ‖A‖ ^ 2) =
        (a ^ 2 * ‖F x‖ ^ 2 + (2 * b) ^ 2 * ‖A‖ ^ 2) / 2 := by field_simp [ha.ne']
    refine (mul_le_mul_iff_of_pos_left ha).mp ?_
    dsimp only [b] at hsq heq ⊢; linarith only [hsq, heq]
  have h3 : ‖rampageStep F η s x - θStar‖ ^ 2 - ‖x - θStar‖ ^ 2 ≤ 2 * b * ⟪F x, A⟫_ℝ +
      (η ^ 2 * (1 - 4 * s) + c₁) * ‖F x‖ ^ 2 + (η ^ 2 + c₁) * ‖A‖ ^ 2 := by
    rw [hgrad]
    exact (add_le_add (add_le_add (add_le_add h1 le_rfl) le_rfl) le_rfl).trans_eq
      (by dsimp only [b]; ring)
  exact (h3.trans (add_le_add (add_le_add h2 le_rfl) le_rfl)).trans_eq (by ring)

private lemma rampageMid_lip_sq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : E → E} {L : ℝ} (hLip : IsLipschitzOp L F) (η s : ℝ) (x : E) :
    ‖F (rampageMid F η s x) - F x‖ ^ 2 ≤ 4 * L ^ 2 * η ^ 2 * s ^ 2 * ‖F x‖ ^ 2 := by
  have hL := pow_le_pow_left₀ (norm_nonneg _) (hLip.norm_sub_le (rampageMid F η s x) x) 2
  rw [show rampageMid F η s x - x = -(2 * η * s) • F x by simp, norm_smul, Real.norm_eq_abs,
    abs_neg, mul_pow, mul_pow, sq_abs] at hL; linarith only [hL]

private lemma rpow_one_add_alpha_div {x α : ℝ} (hx : 0 < x) (hα : α ≠ 1) :
    x * x ^ (α / (1 - α)) = x ^ (1 / (1 - α)) := by
  calc x * x ^ (α / (1 - α)) = x ^ (1 : ℝ) * x ^ (α / (1 - α)) := by rw [Real.rpow_one]
    _ = x ^ (1 + α / (1 - α)) := (Real.rpow_add hx 1 (α / (1 - α))).symm
    _ = x ^ (1 / (1 - α)) := by congr 1; field_simp [sub_ne_zero.mpr hα.symm]; ring

private lemma rampage_integrable_comp {E Ω : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {u : ℕ → Ω → ℝ}
    (hindep : iIndepFun u P) (hlaw : ∀ i, HasLaw (u i) (TauCeti.Probability.uniformMeasure 0 1) P)
    {F : E → E} {ηFun : E → ℝ}
    (hstep : Continuous (fun p : E × ℝ ↦ rampageStep F (ηFun p.1) p.2 p.1))
    {φ : E → ℝ} (hφ : Continuous φ) (θ₀ : E) (t : ℕ) :
    Integrable (fun ω ↦ φ (rampageSeq F ηFun (fun i ↦ u i ω) θ₀ t)) P :=
  ((integral_comp_finPrefix_step hindep hlaw t (hφ.comp (rampageSeq_continuous_of_continuous hstep
    (pickFin_continuous t) θ₀ t))).1).congr (ae_of_all P fun ω ↦ congrArg φ
      (rampageSeq_congr F ηFun θ₀ t fun _ hj ↦ pickFin_eq_u u t ω hj.le))

private lemma rampage_prefix_descent_step {E Ω : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {u : ℕ → Ω → ℝ}
    (hindep : iIndepFun u P) (hlaw : ∀ i, HasLaw (u i) (TauCeti.Probability.uniformMeasure 0 1) P)
    (F : E → E) (ηFun : E → ℝ) (g : E → ℝ) (c : ℝ)
    (hstep : Continuous (fun p : E × ℝ ↦ rampageStep F (ηFun p.1) p.2 p.1))
    (hg : Continuous g) (θ₀ θStar : E) (h_int : ∀ x : E,
      ∫ s in (0 : ℝ)..1, (‖rampageStep F (ηFun x) s x - θStar‖ ^ 2 - ‖x - θStar‖ ^ 2) ≤
        -(c * g x)) (t : ℕ) :
    let θ := fun m ω ↦ rampageSeq F ηFun (fun i ↦ u i ω) θ₀ m
    Integrable (fun ω ↦ ‖θ t ω - θStar‖ ^ 2) P ∧ Integrable (fun ω ↦ g (θ t ω)) P ∧
      ∫ ω, ‖θ (t + 1) ω - θStar‖ ^ 2 ∂P ≤
        ∫ ω, ‖θ t ω - θStar‖ ^ 2 ∂P - c * ∫ ω, g (θ t ω) ∂P := by
  intro θ
  let Φ : E × ℝ → ℝ := fun p ↦
    ‖rampageStep F (ηFun p.1) p.2 p.1 - θStar‖ ^ 2 - ‖p.1 - θStar‖ ^ 2 + c * g p.1
  have hΦ : Continuous Φ := (((hstep.sub continuous_const).norm.pow 2).sub
    ((continuous_fst.sub continuous_const).norm.pow 2)).add
      (continuous_const.mul (hg.comp continuous_fst))
  let θ_d : (Fin t → ℝ) × ℝ → E := fun p ↦ rampageSeq F ηFun (pickFin t p) θ₀ t
  have hθ_c := rampageSeq_continuous_of_continuous hstep (pickFin_continuous t) θ₀ t
  have hsq_c : Continuous (fun x : E ↦ ‖x - θStar‖ ^ 2) :=
    (continuous_id.sub continuous_const).norm.pow 2
  have hp := rampage_integrable_comp hindep hlaw hstep hsq_c θ₀ t
  have hn := rampage_integrable_comp hindep hlaw hstep hsq_c θ₀ (t + 1)
  have hgi := rampage_integrable_comp hindep hlaw hstep hg θ₀ t
  have h_np : ∫ ω, (‖θ (t + 1) ω - θStar‖ ^ 2 - ‖θ t ω - θStar‖ ^ 2 + c * g (θ t ω)) ∂P ≤ 0 := by
    have hΦd : Continuous (fun p : (Fin t → ℝ) × ℝ ↦ Φ (θ_d p, p.2)) :=
      hΦ.comp (hθ_c.prodMk continuous_snd)
    rw [show (fun ω ↦ ‖θ (t + 1) ω - θStar‖ ^ 2 - ‖θ t ω - θStar‖ ^ 2 + c * g (θ t ω)) =
        fun ω ↦ Φ (θ_d (fun i : Fin t ↦ u i.1 ω, u t ω), u t ω) from funext fun ω ↦ by
      have ha := rampageSeq_congr F ηFun θ₀ t fun j hj ↦ pickFin_eq_u u t ω hj.le
      simp [Φ, θ_d, θ, rampageSeq_succ, ha], (integral_comp_finPrefix_step hindep hlaw t hΦd).2.2]
    refine integral_nonpos fun ω ↦ ?_; let x := θ_d (fun i : Fin t ↦ u i.1 ω, 0)
    have hc : ∀ s : ℝ, θ_d (fun i : Fin t ↦ u i.1 ω, s) = x :=
      fun s ↦ rampageSeq_congr F ηFun θ₀ t fun j hj ↦ by simp [pickFin, hj]
    have h1_c : Continuous (fun s : ℝ ↦
        ‖rampageStep F (ηFun x) s x - θStar‖ ^ 2 - ‖x - θStar‖ ^ 2) :=
      ((hstep.comp (continuous_const.prodMk continuous_id)).sub continuous_const).norm.pow 2
        |>.sub continuous_const
    rw [show (fun s : ℝ ↦ Φ (θ_d (fun i : Fin t ↦ u i.1 ω, s), s)) = fun s ↦
        (‖rampageStep F (ηFun x) s x - θStar‖ ^ 2 - ‖x - θStar‖ ^ 2) + c * g x from
      funext fun s ↦ by simp only [Φ, hc s], intervalIntegral.integral_add
      (h1_c.intervalIntegrable 0 1) (continuous_const.intervalIntegrable 0 1),
      intervalIntegral.integral_const, sub_zero, one_smul]
    change _ ≤ (0 : ℝ); linarith only [h_int x]
  have hsub := integral_sub hn hp; have hadd := integral_add (hn.sub hp) (hgi.const_mul c)
  have hcm : ∫ ω, c * g (θ t ω) ∂P = c * ∫ ω, g (θ t ω) ∂P := integral_const_mul c _
  dsimp only [Pi.sub_apply] at hadd; exact ⟨hp, hgi, by linarith only [h_np, hsub, hcm, hadd]⟩

private lemma rampage_conv_of_descent {E Ω : Type*} [NormedAddCommGroup E] [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (θ : ℕ → Ω → E) (g : E → ℝ) (θ₀ θStar : E)
    {c : ℝ} (hc : 0 < c) (hdesc : ∀ t, Integrable (fun ω ↦ ‖θ t ω - θStar‖ ^ 2) P ∧
      Integrable (fun ω ↦ g (θ t ω)) P ∧ ∫ ω, ‖θ (t + 1) ω - θStar‖ ^ 2 ∂P ≤
        ∫ ω, ‖θ t ω - θStar‖ ^ 2 ∂P - c * ∫ ω, g (θ t ω) ∂P)
    (hθ0 : ∀ ω, θ 0 ω = θ₀) (k : ℕ) :
    (∀ t, Integrable (fun ω ↦ g (θ t ω)) P) ∧
      ((k : ℝ) + 1)⁻¹ * ∑ l ∈ Finset.range (k + 1), ∫ ω, g (θ l ω) ∂P ≤
        ‖θ₀ - θStar‖ ^ 2 / (c * ((k : ℝ) + 1)) ∧
      ∃ lStar ≤ k, (∀ l ≤ k, ∫ ω, g (θ lStar ω) ∂P ≤ ∫ ω, g (θ l ω) ∂P) ∧
        ∫ ω, g (θ lStar ω) ∂P ≤ ((k : ℝ) + 1)⁻¹ * ∑ l ∈ Finset.range (k + 1), ∫ ω, g (θ l ω) ∂P ∧
        ∫ ω, g (θ lStar ω) ∂P ≤ ‖θ₀ - θStar‖ ^ 2 / (c * ((k : ℝ) + 1)) := by
  let a : ℕ → ℝ := fun t ↦ ∫ ω, ‖θ t ω - θStar‖ ^ 2 ∂P; let b : ℕ → ℝ := fun t ↦ ∫ ω, g (θ t ω) ∂P
  have ha0 : a 0 = ‖θ₀ - θStar‖ ^ 2 := by simp [a, hθ0, integral_const]
  have hk_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hsum_le : c * ∑ l ∈ Finset.range (k + 1), b l ≤ ‖θ₀ - θStar‖ ^ 2 := by
    have h1 : c * ∑ l ∈ Finset.range (k + 1), b l ≤ ∑ l ∈ Finset.range (k + 1), (a l - a (l + 1)) :=
      (Finset.mul_sum _ _ _).trans_le
        (Finset.sum_le_sum fun l _ ↦ (by linarith only [(hdesc l).2.2] : c * b l ≤ a l - a (l + 1)))
    linarith only [h1, Finset.sum_range_sub' a (k + 1), ha0,
      (integral_nonneg fun _ ↦ sq_nonneg _ : 0 ≤ a (k + 1))]
  have havg : ((k : ℝ) + 1)⁻¹ * ∑ l ∈ Finset.range (k + 1), b l ≤
      ‖θ₀ - θStar‖ ^ 2 / (c * ((k : ℝ) + 1)) :=
    (mul_le_mul_of_nonneg_left ((le_div_iff₀ hc).mpr (by linarith only [hsum_le] :
      (∑ l ∈ Finset.range (k + 1), b l) * c ≤ ‖θ₀ - θStar‖ ^ 2))
      (inv_nonneg.mpr hk_pos.le)).trans_eq (by rw [mul_comm, ← div_eq_mul_inv, div_div])
  obtain ⟨lStar, hm, hmin⟩ :=
    Finset.exists_min_image (Finset.range (k + 1)) b ⟨0, Finset.mem_range.mpr (Nat.succ_pos k)⟩
  have hma : b lStar ≤ ((k : ℝ) + 1)⁻¹ * ∑ l ∈ Finset.range (k + 1), b l :=
    (le_of_eq (by field_simp)).trans (mul_le_mul_of_nonneg_left
      ((by simp : ((k : ℝ) + 1) * b lStar = ∑ _l ∈ Finset.range (k + 1), b lStar).trans_le
        (Finset.sum_le_sum hmin)) (inv_nonneg.mpr hk_pos.le))
  exact ⟨fun t ↦ (hdesc t).2.1, havg, lStar, Nat.lt_succ_iff.mp (Finset.mem_range.mp hm),
    fun l hl ↦ hmin l (Finset.mem_range.mpr (Nat.lt_succ_of_le hl)), hma, hma.trans havg⟩

private lemma tendstoInMeasure_of_monotone_bound {E Ω : Type*} [NormedAddCommGroup E]
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {F : E → E} {θ : ℕ → Ω → E}
    {lStar : ℕ → ℕ} {M : ℝ → ℝ} {C_bd : ℝ} (hM_pos : ∀ {ε}, 0 < ε → 0 < M ε)
    (hM_mono : ∀ {ε x}, 0 < ε → ε ≤ x → M ε ≤ M x) (hM_nn : ∀ x, 0 ≤ x → 0 ≤ M x)
    (hint : ∀ k, Integrable (fun ω ↦ M ‖F (θ (lStar k) ω)‖) P)
    (hbd : ∀ k : ℕ, ∫ ω, M ‖F (θ (lStar k) ω)‖ ∂P ≤ C_bd / ((k : ℝ) + 1)) :
    TendstoInMeasure P (fun k ω ↦ ‖F (θ (lStar k) ω)‖) Filter.atTop 0 := by
  rw [tendstoInMeasure_iff_measureReal_norm]; intro ε hε; have hMε := hM_pos hε
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (by
    simpa only [zero_div] using ((tendsto_const_nhds (x := C_bd)).div_atTop
      (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (1 : ℝ))))).div_const
      (M ε)) (fun _ ↦ measureReal_nonneg) fun k ↦ ?_
  have hsub : {ω | ε ≤ ‖‖F (θ (lStar k) ω)‖ - (0 : Ω → ℝ) ω‖} ⊆
      {ω | M ε ≤ M ‖F (θ (lStar k) ω)‖} := fun ω hω ↦ by
    simp only [Set.mem_ofPred_eq, Pi.zero_apply, sub_zero,
      Real.norm_of_nonneg (norm_nonneg _)] at hω ⊢; exact hM_mono hε hω
  have hmk := mul_meas_ge_le_integral_of_nonneg
    (ae_of_all P fun _ ↦ hM_nn _ (norm_nonneg _)) (hint k) (M ε)
  exact (measureReal_mono (μ := P) hsub).trans (((le_div_iff₀ hMε).mpr (by
    linarith only [hmk, mul_comm (M ε) (P.real {ω | M ε ≤ M ‖F (θ (lStar k) ω)‖})])).trans
      (div_le_div_of_nonneg_right (hbd k) hMε.le))

end SharedRootFindingHelpers

section CocoerciveConvergence

/-- Strict step-size bound `0 < η < 1 / (√2 * L)` ensures `rampageCocoerciveConst L η > 0`. -/
theorem rampageCocoerciveConst_pos {L η : ℝ} (hL : 0 < L) (hη0 : 0 < η)
    (hηL : η < 1 / (Real.sqrt 2 * L)) : 0 < rampageCocoerciveConst L η := by
  rw [rampageCocoerciveConst_def]
  have h1 := pow_lt_pow_left₀ (by simpa [mul_comm] using
    (lt_div_iff₀ (mul_pos (Real.sqrt_pos.mpr zero_lt_two) hL)).mp hηL) (by positivity) two_ne_zero
  rw [mul_pow, mul_pow, Real.sq_sqrt zero_le_two, one_pow] at h1
  exact mul_pos (sq_pos_of_pos hη0) (sub_pos.mpr (by linarith only [h1]))

section
variable {E Ω : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- Single-step expected squared-distance descent for RAMPAGE on an `L`-Lipschitz,
`μ`-cocoercive operator. -/
theorem esrmp_cocoercive_descent {F : E → E} {L μ η : ℝ} (hLip : IsLipschitzOp L F)
    (hCoco : IsCocoerciveOp μ F) {θStar : E} (hzer : F θStar = 0) (hη0 : 0 < η) (hημ : η ≤ 2 * μ)
    {u : ℕ → Ω → ℝ} (hindep : iIndepFun u P)
    (hlaw : ∀ i, HasLaw (u i) (TauCeti.Probability.uniformMeasure 0 1) P) (θ₀ : E) (t : ℕ) :
    let θ := fun m ω ↦ rampageSeq F (fun _ ↦ η) (fun i ↦ u i ω) θ₀ m
    Integrable (fun ω ↦ ‖θ t ω - θStar‖ ^ 2) P ∧ Integrable (fun ω ↦ ‖F (θ t ω)‖ ^ 2) P ∧
      ∫ ω, ‖θ (t + 1) ω - θStar‖ ^ 2 ∂P ≤
        ∫ ω, ‖θ t ω - θStar‖ ^ 2 ∂P - rampageCocoerciveConst L η * ∫ ω, ‖F (θ t ω)‖ ^ 2 ∂P := by
  have hstep_cont := continuous_const_rampageStep hLip.continuous η
  refine rampage_prefix_descent_step hindep hlaw F (fun _ ↦ η) (fun x ↦ ‖F x‖ ^ 2)
    (rampageCocoerciveConst L η) hstep_cont (hLip.continuous.norm.pow 2) θ₀ θStar (fun x ↦ ?_) t
  refine (integral_sq_diff_le_poly3 (hstep_cont.comp (continuous_const.prodMk continuous_id)) 0
    (-2 * η ^ 2 * ‖F x‖ ^ 2) 0 (8 * η ^ 4 * L ^ 2 * ‖F x‖ ^ 2) fun s hs ↦ ?_).trans_eq
    (by rw [rampageCocoerciveConst_def]; ring)
  set y := rampageMid F η s x
  have hc : μ * ‖F y‖ ^ 2 ≤ ⟪F y, y - θStar⟫_ℝ := by
    simpa [hzer] using (isCocoerciveOp_iff.mp hCoco).2 y θStar
  have h1 : -2 * η * ⟪F y, y - θStar⟫_ℝ ≤ -2 * η * μ * ‖F y‖ ^ 2 := by nlinarith only [hc, hη0]
  have h2 : η ^ 2 * (1 - 2 * s) * ‖F y‖ ^ 2 ≤ 2 * η * μ * ‖F y‖ ^ 2 :=
    mul_le_mul_of_nonneg_right (by nlinarith only [hη0, hημ, hs.1]) (sq_nonneg _)
  have h3 : 2 * η ^ 2 * s * ‖F y - F x‖ ^ 2 ≤ 8 * η ^ 4 * L ^ 2 * s ^ 3 * ‖F x‖ ^ 2 :=
    (mul_le_mul_of_nonneg_left (rampageMid_lip_sq hLip η s x)
      (mul_nonneg (by positivity) hs.1)).trans_eq (by ring)
  exact ((rampage_sq_diff_eq_mid F η s x θStar).trans_le
    (add_le_add (sub_le_sub (add_le_add h1 h2) le_rfl) h3)).trans_eq (by ring)

/-- Expected `O(1/k)` convergence of RAMPAGE for `L`-Lipschitz, `μ`-cocoercive operators
under `0 < η ≤ 2 * μ` and `η < 1 / (√2 * L)`. -/
theorem esrmp_cocoercive {F : E → E} {L μ η : ℝ} (hLip : IsLipschitzOp L F)
    (hCoco : IsCocoerciveOp μ F) {θStar : E} (hzer : F θStar = 0)
    (hη0 : 0 < η) (hημ : η ≤ 2 * μ) (hηL : η < 1 / (Real.sqrt 2 * L))
    {u : ℕ → Ω → ℝ} (hindep : iIndepFun u P)
    (hlaw : ∀ i, HasLaw (u i) (TauCeti.Probability.uniformMeasure 0 1) P) (θ₀ : E) (k : ℕ) :
    let θ := fun t ω ↦ rampageSeq F (fun _ ↦ η) (fun i ↦ u i ω) θ₀ t
    0 < rampageCocoerciveConst L η ∧ (∀ t, Integrable (fun ω ↦ ‖F (θ t ω)‖ ^ 2) P) ∧
      ((k : ℝ) + 1)⁻¹ * ∑ l ∈ Finset.range (k + 1), ∫ ω, ‖F (θ l ω)‖ ^ 2 ∂P ≤
        ‖θ₀ - θStar‖ ^ 2 / (rampageCocoerciveConst L η * ((k : ℝ) + 1)) ∧
      ∃ lStar ≤ k, (∀ l ≤ k, ∫ ω, ‖F (θ lStar ω)‖ ^ 2 ∂P ≤ ∫ ω, ‖F (θ l ω)‖ ^ 2 ∂P) ∧
        ∫ ω, ‖F (θ lStar ω)‖ ^ 2 ∂P ≤ ((k : ℝ) + 1)⁻¹ *
          ∑ l ∈ Finset.range (k + 1), ∫ ω, ‖F (θ l ω)‖ ^ 2 ∂P ∧
        ∫ ω, ‖F (θ lStar ω)‖ ^ 2 ∂P ≤
          ‖θ₀ - θStar‖ ^ 2 / (rampageCocoerciveConst L η * ((k : ℝ) + 1)) := by
  intro θ; have hc_pos := rampageCocoerciveConst_pos hLip.pos hη0 hηL
  exact ⟨hc_pos, rampage_conv_of_descent θ (fun x ↦ ‖F x‖ ^ 2) θ₀ θStar hc_pos
    (fun t ↦ esrmp_cocoercive_descent hLip hCoco hzer hη0 hημ hindep hlaw θ₀ t)
    (fun _ ↦ rampageSeq_zero ..) k⟩

end

end CocoerciveConvergence

section CohypomonotoneConvergence

/-- Positivity equivalence `0 < rampageCohypoConst L 0 η ↔ η < Real.sqrt 2 / (4 * L)` for
`0 < L` and `0 < η`. -/
theorem rampageCohypoConst_zero_pos_iff {L η : ℝ} (hL : 0 < L) (hη : 0 < η) :
    0 < rampageCohypoConst L 0 η ↔ η < Real.sqrt 2 / (4 * L) := by
  rw [rampageCohypoConst_zero, sub_pos, lt_div_iff₀ (by positivity : 0 < 4 * L)]
  have h1 : 2 * (4 * L * η) ^ 2 < 2 * (Real.sqrt 2) ^ 2 ↔ 4 * L ^ 2 * η ^ 2 < 1 / 2 := by
    rw [Real.sq_sqrt zero_le_two]; constructor <;> intro h <;> linarith only [h]
  rw [← h1]
  exact ⟨fun h ↦ lt_of_pow_lt_pow_left₀ 2 (Real.sqrt_nonneg 2) (by linarith only [h]),
    fun h ↦ by linarith only [pow_lt_pow_left₀ h (by positivity) two_ne_zero]⟩

section
variable {E Ω : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- Single-step expected squared-distance descent for RAMPAGE on an `L`-Lipschitz,
`ρ`-cohypomonotone operator with factor `η ^ 2 * rampageCohypoConst L ρ η`. -/
theorem es_rmp_convergence_descent {F : E → E} {L ρ η : ℝ} (hLip : IsLipschitzOp L F)
    (hCohypo : IsCohypomonotoneOp ρ F) {θStar : E} (hzer : F θStar = 0) (hη0 : 0 < η)
    {u : ℕ → Ω → ℝ} (hindep : iIndepFun u P)
    (hlaw : ∀ i, HasLaw (u i) (TauCeti.Probability.uniformMeasure 0 1) P) (θ₀ : E) (t : ℕ) :
    let θ := fun m ω ↦ rampageSeq F (fun _ ↦ η) (fun i ↦ u i ω) θ₀ m
    Integrable (fun ω ↦ ‖θ t ω - θStar‖ ^ 2) P ∧ Integrable (fun ω ↦ ‖F (θ t ω)‖ ^ 2) P ∧
      ∫ ω, ‖θ (t + 1) ω - θStar‖ ^ 2 ∂P ≤
        ∫ ω, ‖θ t ω - θStar‖ ^ 2 ∂P -
          η ^ 2 * rampageCohypoConst L ρ η * ∫ ω, ‖F (θ t ω)‖ ^ 2 ∂P := by
  have hstep_cont := continuous_const_rampageStep hLip.continuous η
  let β : ℝ := η ^ 2 + 2 * η * ρ + 2 * (η + 2 * ρ) ^ 2
  refine rampage_prefix_descent_step hindep hlaw F (fun _ ↦ η) (fun x ↦ ‖F x‖ ^ 2)
    (η ^ 2 * rampageCohypoConst L ρ η) hstep_cont (hLip.continuous.norm.pow 2) θ₀ θStar
    (fun x ↦ ?_) t
  have hρ : 0 ≤ ρ := (isCohypomonotoneOp_iff.mp hCohypo).1
  refine (integral_sq_diff_le_poly3 (hstep_cont.comp (continuous_const.prodMk continuous_id))
    ((3 / 2 * η ^ 2 + 2 * η * ρ) * ‖F x‖ ^ 2) (-4 * η ^ 2 * ‖F x‖ ^ 2)
    (4 * β * L ^ 2 * η ^ 2 * ‖F x‖ ^ 2) 0 fun s hs ↦ ?_).trans_eq
    (by rw [rampageCohypoConst_def]; dsimp only [β]; field_simp [hη0.ne']; ring)
  set y := rampageMid F η s x; let αs : ℝ := η ^ 2 * (1 - 2 * s) + 2 * η * ρ
  have hc : -ρ * ‖F y‖ ^ 2 ≤ ⟪F y, y - θStar⟫_ℝ := by
    simpa [hzer] using (isCohypomonotoneOp_iff.mp hCohypo).2 y θStar
  have hmono : -2 * η * ⟪F y, y - θStar⟫_ℝ ≤ (2 * η * ρ) * ‖F y‖ ^ 2 := by nlinarith only [hc, hη0]
  have hα_abs : |αs| ≤ η * (η + 2 * ρ) := (abs_add_le _ _).trans (by
    have h12s : |1 - 2 * s| ≤ 1 := abs_le.mpr ⟨by linarith only [hs.2], by linarith only [hs.1]⟩
    simp only [abs_mul, abs_of_nonneg (sq_nonneg η), abs_of_nonneg hη0.le, abs_of_nonneg hρ,
      abs_two]; nlinarith only [h12s, hη0])
  have hα_bd : 2 * αs ^ 2 / η ^ 2 ≤ 2 * (η + 2 * ρ) ^ 2 :=
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ((sq_abs αs).symm ▸
      pow_le_pow_left₀ (abs_nonneg _) hα_abs 2) zero_le_two) (sq_nonneg η)).trans_eq
      (by field_simp [hη0.ne'])
  have hA_bd : (η ^ 2 + 2 * η * ρ + 2 * αs ^ 2 / η ^ 2) * ‖F y - F x‖ ^ 2 ≤
      4 * β * L ^ 2 * η ^ 2 * s ^ 2 * ‖F x‖ ^ 2 :=
    (mul_le_mul (by dsimp only [β]; linarith only [hα_bd] :
        η ^ 2 + 2 * η * ρ + 2 * αs ^ 2 / η ^ 2 ≤ β)
      (rampageMid_lip_sq hLip η s x) (sq_nonneg _)
      (by dsimp only [β]; positivity)).trans_eq (by ring)
  exact ((rampage_sq_diff_grad_bound (sq_pos_of_pos hη0) hmono).trans
    (add_le_add le_rfl hA_bd)).trans_eq (by ring)

/-- Expected `O(1/k)` convergence of RAMPAGE for `L`-Lipschitz, `ρ`-cohypomonotone operators
when `0 < η` and `0 < rampageCohypoConst L ρ η`, with denominator `η ^ 2 * rampageCohypoConst`. -/
theorem es_rmp_convergence {F : E → E} {L ρ η : ℝ} (hLip : IsLipschitzOp L F)
    (hCohypo : IsCohypomonotoneOp ρ F) {θStar : E} (hzer : F θStar = 0)
    (hη0 : 0 < η) (hC : 0 < rampageCohypoConst L ρ η)
    {u : ℕ → Ω → ℝ} (hindep : iIndepFun u P)
    (hlaw : ∀ i, HasLaw (u i) (TauCeti.Probability.uniformMeasure 0 1) P) (θ₀ : E) (k : ℕ) :
    let θ := fun t ω ↦ rampageSeq F (fun _ ↦ η) (fun i ↦ u i ω) θ₀ t
    (∀ t, Integrable (fun ω ↦ ‖F (θ t ω)‖ ^ 2) P) ∧
      ((k : ℝ) + 1)⁻¹ * ∑ l ∈ Finset.range (k + 1), ∫ ω, ‖F (θ l ω)‖ ^ 2 ∂P ≤
        ‖θ₀ - θStar‖ ^ 2 / (η ^ 2 * rampageCohypoConst L ρ η * ((k : ℝ) + 1)) ∧
      ∃ lStar ≤ k, (∀ l ≤ k, ∫ ω, ‖F (θ lStar ω)‖ ^ 2 ∂P ≤ ∫ ω, ‖F (θ l ω)‖ ^ 2 ∂P) ∧
        ∫ ω, ‖F (θ lStar ω)‖ ^ 2 ∂P ≤ ((k : ℝ) + 1)⁻¹ *
          ∑ l ∈ Finset.range (k + 1), ∫ ω, ‖F (θ l ω)‖ ^ 2 ∂P ∧
        ∫ ω, ‖F (θ lStar ω)‖ ^ 2 ∂P ≤
          ‖θ₀ - θStar‖ ^ 2 / (η ^ 2 * rampageCohypoConst L ρ η * ((k : ℝ) + 1)) := by
  intro θ
  exact rampage_conv_of_descent θ (fun x ↦ ‖F x‖ ^ 2) θ₀ θStar (mul_pos (sq_pos_of_pos hη0) hC)
    (fun t ↦ es_rmp_convergence_descent hLip hCohypo hzer hη0 hindep hlaw θ₀ t)
    (fun _ ↦ rampageSeq_zero ..) k

/-- Monotone specialization (`ρ = 0`) of `es_rmp_convergence` for
`0 < η < Real.sqrt 2 / (4 * L)`. -/
theorem thm_es_rmp_monotone {F : E → E} {L η : ℝ} (hMono : IsMonotoneOp F)
    (hLip : IsLipschitzOp L F) {θStar : E} (hzer : F θStar = 0)
    (hη0 : 0 < η) (hηL : η < Real.sqrt 2 / (4 * L)) {u : ℕ → Ω → ℝ} (hindep : iIndepFun u P)
    (hlaw : ∀ i, HasLaw (u i) (TauCeti.Probability.uniformMeasure 0 1) P) (θ₀ : E) (k : ℕ) :
    let θ := fun t ω ↦ rampageSeq F (fun _ ↦ η) (fun i ↦ u i ω) θ₀ t
    0 < rampageCohypoConst L 0 η ∧ (∀ t, Integrable (fun ω ↦ ‖F (θ t ω)‖ ^ 2) P) ∧
      ((k : ℝ) + 1)⁻¹ * ∑ l ∈ Finset.range (k + 1), ∫ ω, ‖F (θ l ω)‖ ^ 2 ∂P ≤
        ‖θ₀ - θStar‖ ^ 2 / (η ^ 2 * (1 / 2 - 4 * L ^ 2 * η ^ 2) * ((k : ℝ) + 1)) ∧
      ∃ lStar ≤ k, (∀ l ≤ k, ∫ ω, ‖F (θ lStar ω)‖ ^ 2 ∂P ≤ ∫ ω, ‖F (θ l ω)‖ ^ 2 ∂P) ∧
        ∫ ω, ‖F (θ lStar ω)‖ ^ 2 ∂P ≤ ((k : ℝ) + 1)⁻¹ *
          ∑ l ∈ Finset.range (k + 1), ∫ ω, ‖F (θ l ω)‖ ^ 2 ∂P ∧
        ∫ ω, ‖F (θ lStar ω)‖ ^ 2 ∂P ≤
          ‖θ₀ - θStar‖ ^ 2 / (η ^ 2 * (1 / 2 - 4 * L ^ 2 * η ^ 2) * ((k : ℝ) + 1)) := by
  have hC := (rampageCohypoConst_zero_pos_iff hLip.pos hη0).mpr hηL
  have hconv := es_rmp_convergence hLip hMono.isCohypomonotoneOp_zero hzer hη0 hC hindep hlaw θ₀ k
  rw [rampageCohypoConst_zero] at hconv; exact ⟨hC, hconv⟩

end

end CohypomonotoneConvergence

section AlphaSymmetricMonotoneConvergence

private lemma alphaC_pos {L₁ α : ℝ} (hL₁ : 0 < L₁) (hα : α ∈ Ioo (0 : ℝ) 1) : 0 < alphaC L₁ α := by
  have h1α : 0 < 1 - α := sub_pos.mpr hα.2; rw [alphaC_def, prop1K1_def, prop1K2_def]; positivity

/-- Continuity of the adaptive RAMPAGE step `(θ, s) ↦ rampageStep F (η θ) s θ` when
`α ∈ (0, 1)` and `0 < L₀ ∨ 0 < L₁` (including at roots `F θ = 0` when `L₀ = 0`). -/
theorem continuous_alphaStepSize_rampageStep {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {L₀ L₁ α ν : ℝ} {F : E → E} (hAlpha : IsAlphaSymmetricLipschitz L₀ L₁ α F)
    (hα : α ∈ Ioo (0 : ℝ) 1) (hL : 0 < L₀ ∨ 0 < L₁) (hν : 0 ≤ ν) :
    Continuous (fun p : E × ℝ ↦ rampageStep F (alphaStepSize L₀ L₁ α ν F p.1) p.2 p.1) := by
  rcases eq_or_lt_of_le hν with rfl | hν_pos
  · simpa [alphaStepSize_def, rampageStep_apply] using continuous_fst
  have hF_c := hAlpha.continuous hα; have h1α : 0 < 1 - α := sub_pos.mpr hα.2
  have hL₁_nn : 0 ≤ L₁ := hAlpha.2.1
  have hg := continuous_alphaStepSize_smul hAlpha hα hL hν_pos.le
  have hK0_nn : 0 ≤ prop1K0 L₀ α := by rw [prop1K0_def]; exact mul_nonneg hAlpha.1 (by positivity)
  have hC_nn : 0 ≤ alphaC L₁ α := by rw [alphaC_def, prop1K1_def, prop1K2_def]; positivity
  let mid : E × ℝ → E := fun p ↦ p.1 - (2 * p.2) • (alphaStepSize L₀ L₁ α ν F p.1 • F p.1)
  have hmid_c : Continuous mid :=
    continuous_fst.sub ((continuous_const.mul continuous_snd).smul (hg.comp continuous_fst))
  refine Continuous.congr (f := fun p : E × ℝ ↦ p.1 - alphaStepSize L₀ L₁ α ν F p.1 • F (mid p))
    (continuous_fst.sub ?_) fun p ↦ by simp only [rampageStep_apply, mid, smul_smul]; ring_nf
  rw [continuous_iff_continuousAt]; rintro ⟨θ, s⟩
  by_cases hdenom : prop1K0 L₀ α + alphaC L₁ α * ‖F θ‖ ^ α ≠ 0
  · refine ((continuousAt_const.div (continuousAt_const.add (continuousAt_const.mul
      ((Real.continuous_rpow_const hα.1.le).continuousAt.comp
        (hF_c.norm.continuousAt.comp continuousAt_fst)))) hdenom).congr
      (Filter.Eventually.of_forall fun p ↦ (alphaStepSize_def L₀ L₁ α ν F p.1).symm)).smul
      (hF_c.continuousAt.comp hmid_c.continuousAt)
  · push Not at hdenom
    have hK0_z : prop1K0 L₀ α = 0 :=
      by linarith only [hdenom, hK0_nn, mul_nonneg hC_nn (Real.rpow_nonneg (norm_nonneg (F θ)) α)]
    have hC_pos : 0 < alphaC L₁ α := alphaC_pos (hL.resolve_left (by
      linarith only [(mul_eq_zero.mp (by rwa [prop1K0_def] at hK0_z)).resolve_right
        (by positivity)])) hα
    have hF_z : F θ = 0 := norm_eq_zero.mp ((Real.rpow_eq_zero (norm_nonneg _) hα.1.ne').mp
      ((mul_eq_zero.mp (by linarith only [hdenom, hK0_z])).resolve_left hC_pos.ne'))
    rw [ContinuousAt, show alphaStepSize L₀ L₁ α ν F θ • F (mid (θ, s)) = 0 by simp [mid, hF_z],
      tendsto_zero_iff_norm_tendsto_zero]
    let M_s : ℝ := 2 * (|s| + 1); set A_c := ν / alphaC L₁ α
    let C_bd : ℝ := 1 + (prop1K1 L₁ α * A_c +
      prop1K2 L₁ α * (M_s ^ (α / (1 - α)) * A_c ^ (1 / (1 - α)))) * M_s
    have hlim : Filter.Tendsto (fun p : E × ℝ ↦
        C_bd * ‖alphaStepSize L₀ L₁ α ν F p.1 • F p.1‖) (nhds (θ, s)) (nhds 0) := by
      simpa [hF_z] using tendsto_const_nhds.mul (hg.norm.continuousAt.comp continuousAt_fst :
        ContinuousAt (fun p : E × ℝ ↦ ‖alphaStepSize L₀ L₁ α ν F p.1 • F p.1‖) (θ, s))
    refine squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
      (((continuous_snd.abs.tendsto (θ, s)).eventually (gt_mem_nhds (lt_add_one |s|))).mono
        fun p hs_lt ↦ ?_) hlim
    rcases p with ⟨θ', s'⟩; change |s'| < |s| + 1 at hs_lt
    rcases eq_or_ne (F θ') 0 with h0 | hne; · simp [mid, h0]
    set η' := alphaStepSize L₀ L₁ α ν F θ'; set r := η' * ‖F θ'‖
    have hFx_pos : 0 < ‖F θ'‖ := norm_pos_iff.mpr hne
    have hη'_pos : 0 < η' := div_pos hν_pos
      (by linarith only [hK0_z, mul_pos hC_pos (Real.rpow_pos_of_pos hFx_pos α)])
    have hη'_pow : η' * ‖F θ'‖ ^ α = A_c := by
      dsimp only [η', A_c]; rw [alphaStepSize_def, hK0_z, zero_add]
      field_simp [hC_pos.ne', (Real.rpow_pos_of_pos hFx_pos α).ne']
    have hmid_bd : ‖θ' - mid (θ', s')‖ ≤ M_s * r := by
      rw [show θ' - mid (θ', s') = (2 * s' * η') • F θ' by simp only [mid, smul_smul]; module,
        norm_smul, Real.norm_eq_abs, abs_mul, abs_mul, abs_two, abs_of_pos hη'_pos]
      calc 2 * |s'| * η' * ‖F θ'‖ = (2 * |s'|) * r := by dsimp only [r]; ring
        _ ≤ M_s * r := mul_le_mul_of_nonneg_right (by dsimp only [M_s]; linarith only [hs_lt])
            (by positivity)
    have hmul_p : η' * (M_s * r) ^ (α / (1 - α)) = M_s ^ (α / (1 - α)) * A_c ^ (1 / (1 - α)) := by
      rw [Real.mul_rpow (by positivity) (by positivity), Real.mul_rpow hη'_pos.le hFx_pos.le,
        show η' * (M_s ^ (α / (1 - α)) * (η' ^ (α / (1 - α)) * ‖F θ'‖ ^ (α / (1 - α)))) =
          M_s ^ (α / (1 - α)) * ((η' * η' ^ (α / (1 - α))) * ‖F θ'‖ ^ (α / (1 - α))) by ring,
        rpow_one_add_alpha_div hη'_pos hα.2.ne, ← hη'_pow,
        Real.mul_rpow hη'_pos.le (Real.rpow_nonneg hFx_pos.le _), ← Real.rpow_mul hFx_pos.le,
        show α * (1 / (1 - α)) = α / (1 - α) by ring]
    have hprop1 := norm_sub_le_of_isAlphaSymmetricLipschitz hAlpha hα θ' (mid (θ', s'))
    rw [hK0_z, zero_add] at hprop1
    have hp := hprop1.trans (mul_le_mul (add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (norm_nonneg _) hmid_bd (div_pos hα.1 h1α).le)
      (by rw [prop1K2_def]; positivity))) hmid_bd (norm_nonneg _)
      (by rw [prop1K1_def, prop1K2_def]; positivity))
    have htri := norm_le_norm_add_norm_sub' (F (mid (θ', s'))) (F θ')
    rw [norm_sub_rev] at htri; rw [norm_smul, Real.norm_of_nonneg hη'_pos.le]
    refine ((mul_le_mul_of_nonneg_left htri hη'_pos.le).trans_eq (mul_add _ _ _)).trans ?_
    refine (add_le_add le_rfl ((mul_le_mul_of_nonneg_left hp hη'_pos.le).trans_eq (by
      rw [show η' * ((prop1K1 L₁ α * ‖F θ'‖ ^ α + prop1K2 L₁ α * (M_s * r) ^ (α / (1 - α))) *
        (M_s * r)) = (prop1K1 L₁ α * (η' * ‖F θ'‖ ^ α) + prop1K2 L₁ α *
        (η' * (M_s * r) ^ (α / (1 - α)))) * (M_s * r) by ring, hη'_pow, hmul_p]))).trans_eq ?_
    rw [norm_smul, Real.norm_of_nonneg hη'_pos.le]; dsimp only [C_bd, r]; ring

private lemma alphaStepSize_Q_le_quarter {L₀ L₁ α ν z : ℝ} (hL₀ : 0 ≤ L₀) (hL₁ : 0 < L₁)
    (hα : α ∈ Ioo (0 : ℝ) 1) (hν0 : 0 < ν)
    (hν_le : ν ≤ min (alphaC L₁ α / (8 * (alphaC L₁ α + prop1K1 L₁ α)))
      (alphaC L₁ α * (1 / (8 * (alphaC L₁ α - prop1K1 L₁ α))) ^ (1 - α))) (hz : 0 < z) :
    let η := ν / (prop1K0 L₀ α + alphaC L₁ α * z ^ α)
    η * (prop1K0 L₀ α + prop1K1 L₁ α * z ^ α +
      prop1K2 L₁ α * (2 * η * z) ^ (α / (1 - α))) ≤ 1 / 4 := by
  intro η; have h1α : 0 < 1 - α := sub_pos.mpr hα.2
  set K₀ := prop1K0 L₀ α; set K₁ := prop1K1 L₁ α; set K₂ := prop1K2 L₁ α; set C := alphaC L₁ α
  have hK₀_nn : 0 ≤ K₀ := by dsimp only [K₀]; rw [prop1K0_def]; exact mul_nonneg hL₀ (by positivity)
  have hCK₁ : C - K₁ = 2 ^ (α / (1 - α)) * K₂ := by dsimp only [C, K₁, K₂]; rw [alphaC_def]; ring
  have hCK₁_pos : 0 < C - K₁ := by rw [hCK₁]; dsimp only [K₂]; rw [prop1K2_def]; positivity
  have hK₁_pos : 0 < K₁ := by dsimp only [K₁]; rw [prop1K1_def]; positivity
  have hC_pos : 0 < C := by linarith only [hK₁_pos, hCK₁_pos]
  have hza_pos : 0 < z ^ α := Real.rpow_pos_of_pos hz α
  have hη_pos : 0 < η := div_pos hν0 (by positivity)
  have hη_le : η ≤ ν / (C * z ^ α) :=
    div_le_div_of_nonneg_left hν0.le (mul_pos hC_pos hza_pos) (le_add_of_nonneg_left hK₀_nn)
  have hp1 : η * K₀ ≤ ν := ((mul_le_mul_of_nonneg_left ((div_le_one (by positivity :
    0 < K₀ + C * z ^ α)).mpr (le_add_of_nonneg_right (by positivity))) hν0.le).trans_eq
    (mul_one ν)).trans_eq' (by dsimp only [η]; ring)
  have hp2 : η * (K₁ * z ^ α) ≤ ν * (K₁ / C) := (mul_le_mul_of_nonneg_right hη_le
    (by positivity)).trans_eq (by field_simp [hC_pos.ne', hza_pos.ne'])
  have hν1 : ν * (1 + K₁ / C) ≤ 1 / 8 :=
    (mul_le_mul_of_nonneg_right (hν_le.trans (min_le_left _ _)) (by positivity)).trans_eq (by
      rw [← div_self hC_pos.ne', ← add_div]; field_simp [hC_pos.ne', (add_pos hC_pos hK₁_pos).ne'])
  have h_p12 : η * (K₀ + K₁ * z ^ α) ≤ 1 / 8 := by
    linarith only [hp1, hp2, hν1, show η * (K₀ + K₁ * z ^ α) = η * K₀ + η * (K₁ * z ^ α) by ring,
      show ν + ν * (K₁ / C) = ν * (1 + K₁ / C) by ring]
  have hη_rpow : η ^ (1 / (1 - α)) ≤ (ν / C) ^ (1 / (1 - α)) / z ^ (α / (1 - α)) := by
    have h1 := Real.rpow_le_rpow hη_pos.le hη_le (by positivity : 0 ≤ 1 / (1 - α))
    rwa [show ν / (C * z ^ α) = (ν / C) / z ^ α by ring, Real.div_rpow (by positivity) hza_pos.le,
      ← Real.rpow_mul hz.le, show α * (1 / (1 - α)) = α / (1 - α) by ring] at h1
  have hν_rpow : (ν / C) ^ (1 / (1 - α)) ≤ 1 / (8 * (C - K₁)) := by
    have h1 := Real.rpow_le_rpow (by positivity) ((div_le_iff₀ hC_pos).mpr
      ((hν_le.trans (min_le_right _ _)).trans_eq (mul_comm C _))) (by positivity : 0 ≤ 1 / (1 - α))
    rwa [← Real.rpow_mul (by positivity), mul_one_div_cancel h1α.ne', Real.rpow_one] at h1
  have h_part3 : η * (K₂ * (2 * η * z) ^ (α / (1 - α))) ≤ 1 / 8 := by
    rw [mul_assoc 2 η z, Real.mul_rpow (by positivity) (by positivity),
      Real.mul_rpow hη_pos.le hz.le, show η * (K₂ * (2 ^ (α / (1 - α)) * (η ^ (α / (1 - α)) *
        z ^ (α / (1 - α))))) = (2 ^ (α / (1 - α)) * K₂) * ((η * η ^ (α / (1 - α))) *
        z ^ (α / (1 - α))) by ring, rpow_one_add_alpha_div hη_pos hα.2.ne, ← hCK₁]
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hη_rpow (by positivity))
      hCK₁_pos.le).trans ((le_of_eq (by
        rw [div_mul_cancel₀ _ (Real.rpow_pos_of_pos hz _).ne'])).trans
      ((mul_le_mul_of_nonneg_left hν_rpow hCK₁_pos.le).trans_eq (by field_simp [hCK₁_pos.ne'])))
  linarith only [h_p12, h_part3]

section
variable {E Ω : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- Single-step expected squared-distance descent for adaptive RAMPAGE on monotone
`α`-symmetric `(L₀, L₁)`-Lipschitz operators (`0 < L₁`, `α ∈ (0, 1)`). -/
theorem rampage_alpha_monotone_descent {F : E → E} {L₀ L₁ α ν : ℝ} (hMono : IsMonotoneOp F)
    (hAlpha : IsAlphaSymmetricLipschitz L₀ L₁ α F) (hα : α ∈ Ioo (0 : ℝ) 1) (hL₁ : 0 < L₁)
    {θStar : E} (hzer : F θStar = 0) (hν0 : 0 < ν)
    (hν_le : ν ≤ min (alphaC L₁ α / (8 * (alphaC L₁ α + prop1K1 L₁ α)))
      (alphaC L₁ α * (1 / (8 * (alphaC L₁ α - prop1K1 L₁ α))) ^ (1 - α)))
    {u : ℕ → Ω → ℝ} (hindep : iIndepFun u P)
    (hlaw : ∀ i, HasLaw (u i) (TauCeti.Probability.uniformMeasure 0 1) P) (θ₀ : E) (t : ℕ) :
    let ηFun := alphaStepSize L₀ L₁ α ν F
    let θ := fun m ω ↦ rampageSeq F ηFun (fun i ↦ u i ω) θ₀ m
    Integrable (fun ω ↦ ‖θ t ω - θStar‖ ^ 2) P ∧
      Integrable (fun ω ↦ ηFun (θ t ω) ^ 2 * ‖F (θ t ω)‖ ^ 2) P ∧
      ∫ ω, ‖θ (t + 1) ω - θStar‖ ^ 2 ∂P ≤
        ∫ ω, ‖θ t ω - θStar‖ ^ 2 ∂P -
          (1 / 4 : ℝ) * ∫ ω, ηFun (θ t ω) ^ 2 * ‖F (θ t ω)‖ ^ 2 ∂P := by
  intro ηFun _θ
  have hstep_cont := continuous_alphaStepSize_rampageStep hAlpha hα (Or.inr hL₁) hν0.le
  refine rampage_prefix_descent_step hindep hlaw F ηFun (fun x ↦ ηFun x ^ 2 * ‖F x‖ ^ 2)
    (1 / 4) hstep_cont (continuous_alphaStepSize_sq_norm_sq hAlpha hα (Or.inr hL₁) hν0.le)
    θ₀ θStar (fun x ↦ ?_) t
  set η := ηFun x
  rcases eq_or_ne (F x) 0 with hFx0 | hFx_ne; · simp [rampageStep_apply, hFx0]
  have hFx_pos : 0 < ‖F x‖ := norm_pos_iff.mpr hFx_ne; have h1α : 0 < 1 - α := sub_pos.mpr hα.2
  have hC_pos : 0 < alphaC L₁ α := alphaC_pos hL₁ hα
  have hK₀_nn : 0 ≤ prop1K0 L₀ α := by rw [prop1K0_def]; exact mul_nonneg hAlpha.1 (by positivity)
  have hK2_nn : 0 ≤ prop1K2 L₁ α := by rw [prop1K2_def]; positivity
  have hη_pos : 0 < η := div_pos hν0
    (add_pos_of_nonneg_of_pos hK₀_nn (mul_pos hC_pos (Real.rpow_pos_of_pos hFx_pos _)))
  let A₀ : ℝ := prop1K0 L₀ α + prop1K1 L₁ α * ‖F x‖ ^ α
  let B₀ : ℝ := prop1K2 L₁ α * (2 * η * ‖F x‖) ^ (α / (1 - α))
  have hpt : ∀ s ∈ Set.Icc (0 : ℝ) 1, ‖rampageStep F η s x - θStar‖ ^ 2 - ‖x - θStar‖ ^ 2 ≤
      3 / 2 * η ^ 2 * ‖F x‖ ^ 2 + (-4 * η ^ 2 * ‖F x‖ ^ 2) * s +
        (12 * η ^ 4 * (A₀ + B₀) ^ 2 * ‖F x‖ ^ 2) * s ^ 2 + 0 * s ^ 3 := fun s hs ↦ by
    set y := rampageMid F η s x; set A := F y - F x; have hs0 : 0 ≤ s := hs.1
    have hmono : -2 * η * ⟪F y, y - θStar⟫_ℝ ≤ 0 * ‖F y‖ ^ 2 := by
      have hm : 0 ≤ ⟪F y, y - θStar⟫_ℝ := by simpa [hzer] using (isMonotoneOp_iff.mp hMono) y θStar
      nlinarith only [hη_pos, hm]
    have hA_norm : ‖A‖ ≤ (A₀ + B₀) * (2 * η * s * ‖F x‖) := by
      have hyx : ‖x - y‖ = 2 * η * s * ‖F x‖ := by
        rw [show x - y = (2 * η * s) • F x by simp only [y, rampageMid_apply]; module,
          norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      have hp1 := norm_sub_le_of_isAlphaSymmetricLipschitz hAlpha hα x y
      rw [norm_sub_rev (F x) (F y), hyx] at hp1
      have h_rpow : (2 * η * s * ‖F x‖) ^ (α / (1 - α)) ≤ (2 * η * ‖F x‖) ^ (α / (1 - α)) := by
        rw [show 2 * η * s * ‖F x‖ = (2 * η * ‖F x‖) * s by ring, Real.mul_rpow (by positivity) hs0]
        exact mul_le_of_le_one_right (by positivity)
          (Real.rpow_le_one hs0 hs.2 (div_pos hα.1 h1α).le)
      exact hp1.trans (mul_le_mul_of_nonneg_right
        (add_le_add le_rfl (mul_le_mul_of_nonneg_left h_rpow hK2_nn)) (by positivity))
    have h1 : 1 + 2 * (1 - 2 * s) ^ 2 ≤ 3 := by nlinarith only [hs.1, hs.2]
    have hA_sq : (η ^ 2 + 0 + 2 * (η ^ 2 * (1 - 2 * s) + 0) ^ 2 / η ^ 2) * ‖A‖ ^ 2 ≤
        12 * η ^ 4 * (A₀ + B₀) ^ 2 * s ^ 2 * ‖F x‖ ^ 2 := by
      rw [show η ^ 2 + 0 + 2 * (η ^ 2 * (1 - 2 * s) + 0) ^ 2 / η ^ 2 =
          η ^ 2 * (1 + 2 * (1 - 2 * s) ^ 2) by field_simp [hη_pos.ne']; ring]
      exact (mul_le_mul (mul_le_mul_of_nonneg_left h1 (sq_nonneg η))
        (pow_le_pow_left₀ (norm_nonneg _) hA_norm 2) (sq_nonneg _)
        (by positivity)).trans_eq (by ring)
    exact ((rampage_sq_diff_grad_bound (sq_pos_of_pos hη_pos) hmono).trans
      (add_le_add le_rfl hA_sq)).trans_eq (by ring)
  have hA₀ : 0 ≤ A₀ := add_nonneg hK₀_nn (mul_nonneg (by rw [prop1K1_def]; positivity)
    (Real.rpow_nonneg hFx_pos.le _))
  have hB₀ : 0 ≤ B₀ := mul_nonneg hK2_nn (Real.rpow_nonneg (by positivity) _)
  have hQ_sq : (η * (A₀ + B₀)) ^ 2 ≤ 1 / 16 := (pow_le_pow_left₀ (mul_nonneg hη_pos.le
    (add_nonneg hA₀ hB₀)) (alphaStepSize_Q_le_quarter hAlpha.1 hL₁ hα hν0 hν_le hFx_pos) 2).trans_eq
    (by norm_num)
  have hstep_x : Continuous (fun s : ℝ ↦ rampageStep F η s x) :=
    hstep_cont.comp (continuous_const.prodMk continuous_id)
  refine (integral_sq_diff_le_poly3 hstep_x (3 / 2 * η ^ 2 * ‖F x‖ ^ 2) (-4 * η ^ 2 * ‖F x‖ ^ 2)
    (12 * η ^ 4 * (A₀ + B₀) ^ 2 * ‖F x‖ ^ 2) 0 hpt).trans ?_
  calc 3 / 2 * η ^ 2 * ‖F x‖ ^ 2 + (-4 * η ^ 2 * ‖F x‖ ^ 2) / 2 +
        (12 * η ^ 4 * (A₀ + B₀) ^ 2 * ‖F x‖ ^ 2) / 3 + 0 / 4
      = (-1 / 2 + 4 * (η * (A₀ + B₀)) ^ 2) * (η ^ 2 * ‖F x‖ ^ 2) := by ring
    _ ≤ -(1 / 4 : ℝ) * (η ^ 2 * ‖F x‖ ^ 2) :=
        mul_le_mul_of_nonneg_right (by linarith only [hQ_sq]) (by positivity)
    _ = -(1 / 4 * (η ^ 2 * ‖F x‖ ^ 2)) := by ring

/-- Expected `O(1/k)` weighted average and best-iterate bound
`E[η_l^2 ‖F(θ_l)‖^2] ≤ 4 ‖θ₀ - θ*‖^2 / (k + 1)` for adaptive RAMPAGE (`0 < L₁`, `α ∈ (0, 1)`). -/
theorem rampage_alpha_monotone {F : E → E} {L₀ L₁ α ν : ℝ} (hMono : IsMonotoneOp F)
    (hAlpha : IsAlphaSymmetricLipschitz L₀ L₁ α F) (hα : α ∈ Ioo (0 : ℝ) 1) (hL₁ : 0 < L₁)
    {θStar : E} (hzer : F θStar = 0) (hν0 : 0 < ν)
    (hν_le : ν ≤ min (alphaC L₁ α / (8 * (alphaC L₁ α + prop1K1 L₁ α)))
      (alphaC L₁ α * (1 / (8 * (alphaC L₁ α - prop1K1 L₁ α))) ^ (1 - α)))
    {u : ℕ → Ω → ℝ} (hindep : iIndepFun u P)
    (hlaw : ∀ i, HasLaw (u i) (TauCeti.Probability.uniformMeasure 0 1) P) (θ₀ : E) (k : ℕ) :
    let ηFun := alphaStepSize L₀ L₁ α ν F
    let θ := fun t ω ↦ rampageSeq F ηFun (fun i ↦ u i ω) θ₀ t
    (∀ t, Integrable (fun ω ↦ ηFun (θ t ω) ^ 2 * ‖F (θ t ω)‖ ^ 2) P) ∧
      ((k : ℝ) + 1)⁻¹ * ∑ l ∈ Finset.range (k + 1),
        ∫ ω, ηFun (θ l ω) ^ 2 * ‖F (θ l ω)‖ ^ 2 ∂P ≤ 4 * ‖θ₀ - θStar‖ ^ 2 / ((k : ℝ) + 1) ∧
      ∃ lStar ≤ k, (∀ l ≤ k, ∫ ω, ηFun (θ lStar ω) ^ 2 * ‖F (θ lStar ω)‖ ^ 2 ∂P ≤
          ∫ ω, ηFun (θ l ω) ^ 2 * ‖F (θ l ω)‖ ^ 2 ∂P) ∧
        ∫ ω, ηFun (θ lStar ω) ^ 2 * ‖F (θ lStar ω)‖ ^ 2 ∂P ≤ ((k : ℝ) + 1)⁻¹ *
          ∑ l ∈ Finset.range (k + 1), ∫ ω, ηFun (θ l ω) ^ 2 * ‖F (θ l ω)‖ ^ 2 ∂P ∧
        ∫ ω, ηFun (θ lStar ω) ^ 2 * ‖F (θ lStar ω)‖ ^ 2 ∂P ≤
          4 * ‖θ₀ - θStar‖ ^ 2 / ((k : ℝ) + 1) := by
  intro ηFun θ
  have hconv := rampage_conv_of_descent θ (fun x ↦ ηFun x ^ 2 * ‖F x‖ ^ 2) θ₀ θStar
    (by norm_num : (0 : ℝ) < 1 / 4)
    (fun t ↦ rampage_alpha_monotone_descent hMono hAlpha hα hL₁ hzer hν0 hν_le hindep hlaw θ₀ t)
    (fun _ ↦ rampageSeq_zero ..) k
  rwa [show ‖θ₀ - θStar‖ ^ 2 / ((1 / 4 : ℝ) * ((k : ℝ) + 1)) =
    4 * ‖θ₀ - θStar‖ ^ 2 / ((k : ℝ) + 1) by field_simp] at hconv

/-- Convergence in probability (`TendstoInMeasure` to `0`) of `‖F (θ (lStar k) ω)‖` for any
best-iterate index sequence `lStar k ≤ k` minimizing `E[η_l^2 ‖F(θ_l)‖^2]` over `0 ≤ l ≤ k`. -/
theorem rampage_alpha_monotone_tendstoInMeasure {F : E → E} {L₀ L₁ α ν : ℝ} (hMono : IsMonotoneOp F)
    (hAlpha : IsAlphaSymmetricLipschitz L₀ L₁ α F) (hα : α ∈ Ioo (0 : ℝ) 1) (hL₁ : 0 < L₁)
    {θStar : E} (hzer : F θStar = 0) (hν0 : 0 < ν)
    (hν_le : ν ≤ min (alphaC L₁ α / (8 * (alphaC L₁ α + prop1K1 L₁ α)))
      (alphaC L₁ α * (1 / (8 * (alphaC L₁ α - prop1K1 L₁ α))) ^ (1 - α)))
    {u : ℕ → Ω → ℝ} (hindep : iIndepFun u P)
    (hlaw : ∀ i, HasLaw (u i) (TauCeti.Probability.uniformMeasure 0 1) P)
    (θ₀ : E) {lStar : ℕ → ℕ} (hlStar_min : ∀ k l, l ≤ k →
      let ηFun := alphaStepSize L₀ L₁ α ν F
      let θ := fun t ω ↦ rampageSeq F ηFun (fun i ↦ u i ω) θ₀ t
      ∫ ω, ηFun (θ (lStar k) ω) ^ 2 * ‖F (θ (lStar k) ω)‖ ^ 2 ∂P ≤
        ∫ ω, ηFun (θ l ω) ^ 2 * ‖F (θ l ω)‖ ^ 2 ∂P) :
    let θ := fun t ω ↦ rampageSeq F (alphaStepSize L₀ L₁ α ν F) (fun i ↦ u i ω) θ₀ t
    TendstoInMeasure P (fun k ω ↦ ‖F (θ (lStar k) ω)‖) Filter.atTop 0 := by
  intro θ
  have hmain := fun k ↦ rampage_alpha_monotone hMono hAlpha hα hL₁ hzer hν0 hν_le hindep hlaw θ₀ k
  have hK₀_nn : 0 ≤ prop1K0 L₀ α := by rw [prop1K0_def]; exact mul_nonneg hAlpha.1 (by positivity)
  have hC_pos : 0 < alphaC L₁ α := alphaC_pos hL₁ hα
  let M : ℝ → ℝ := alphaScaleSq (prop1K0 L₀ α) (alphaC L₁ α) α ν
  have hM_strict := strictMonoOn_alphaScaleSq hK₀_nn hC_pos.le (Or.inr hC_pos) hα hν0
  have hM_eq : ∀ t ω, M ‖F (θ t ω)‖ = alphaStepSize L₀ L₁ α ν F (θ t ω) ^ 2 * ‖F (θ t ω)‖ ^ 2 :=
    fun t ω ↦ by dsimp only [M]; rw [alphaScaleSq_def, alphaStepSize_def]; ring
  refine tendstoInMeasure_of_monotone_bound (M := M) (C_bd := 4 * ‖θ₀ - θStar‖ ^ 2)
    (fun {ε} hε ↦ by simpa only [M, alphaScaleSq_zero hα.1] using hM_strict le_rfl hε.le hε)
    (fun {ε x} hε hx ↦ hM_strict.monotoneOn hε.le (hε.le.trans hx) hx)
    (fun x _ ↦ alphaScaleSq_nonneg _ _ _ _ x)
    (fun k ↦ ((hmain 0).1 (lStar k)).congr (ae_of_all P fun ω ↦ (hM_eq (lStar k) ω).symm))
    fun k ↦ by
      obtain ⟨_, _, l', hl', _, _, hl'_bd⟩ := hmain k
      simpa only [hM_eq] using (hlStar_min k l' hl').trans hl'_bd

/-- Existence of a best-iterate index sequence `lStar : ℕ → ℕ` with `lStar k ≤ k` satisfying
the `O(1/k)` weighted bound and `‖F (θ (lStar k))‖ → 0` in `P`-measure. -/
theorem rampage_alpha_monotone_exists_tendstoInMeasure {F : E → E} {L₀ L₁ α ν : ℝ}
    (hMono : IsMonotoneOp F) (hAlpha : IsAlphaSymmetricLipschitz L₀ L₁ α F)
    (hα : α ∈ Ioo (0 : ℝ) 1) (hL₁ : 0 < L₁) {θStar : E} (hzer : F θStar = 0) (hν0 : 0 < ν)
    (hν_le : ν ≤ min (alphaC L₁ α / (8 * (alphaC L₁ α + prop1K1 L₁ α)))
      (alphaC L₁ α * (1 / (8 * (alphaC L₁ α - prop1K1 L₁ α))) ^ (1 - α)))
    {u : ℕ → Ω → ℝ} (hindep : iIndepFun u P)
    (hlaw : ∀ i, HasLaw (u i) (TauCeti.Probability.uniformMeasure 0 1) P) (θ₀ : E) :
    let ηFun := alphaStepSize L₀ L₁ α ν F
    let θ := fun t ω ↦ rampageSeq F ηFun (fun i ↦ u i ω) θ₀ t
    ∃ lStar : ℕ → ℕ, (∀ k, lStar k ≤ k ∧
        (∀ l ≤ k, ∫ ω, ηFun (θ (lStar k) ω) ^ 2 * ‖F (θ (lStar k) ω)‖ ^ 2 ∂P ≤
          ∫ ω, ηFun (θ l ω) ^ 2 * ‖F (θ l ω)‖ ^ 2 ∂P) ∧
        ∫ ω, ηFun (θ (lStar k) ω) ^ 2 * ‖F (θ (lStar k) ω)‖ ^ 2 ∂P ≤
          4 * ‖θ₀ - θStar‖ ^ 2 / ((k : ℝ) + 1)) ∧
      TendstoInMeasure P (fun k ω ↦ ‖F (θ (lStar k) ω)‖) Filter.atTop 0 := by
  intro ηFun θ; classical
  let lStar : ℕ → ℕ := fun k ↦ Classical.choose
    (rampage_alpha_monotone hMono hAlpha hα hL₁ hzer hν0 hν_le hindep hlaw θ₀ k).2.2
  have hlStar : ∀ k, lStar k ≤ k ∧ (∀ l ≤ k, ∫ ω, ηFun (θ (lStar k) ω) ^ 2 *
        ‖F (θ (lStar k) ω)‖ ^ 2 ∂P ≤ ∫ ω, ηFun (θ l ω) ^ 2 * ‖F (θ l ω)‖ ^ 2 ∂P) ∧
      ∫ ω, ηFun (θ (lStar k) ω) ^ 2 * ‖F (θ (lStar k) ω)‖ ^ 2 ∂P ≤
        4 * ‖θ₀ - θStar‖ ^ 2 / ((k : ℝ) + 1) := fun k ↦
    let h := Classical.choose_spec
      (rampage_alpha_monotone hMono hAlpha hα hL₁ hzer hν0 hν_le hindep hlaw θ₀ k).2.2
    ⟨h.1, h.2.1, h.2.2.2⟩
  exact ⟨lStar, hlStar, rampage_alpha_monotone_tendstoInMeasure hMono hAlpha hα hL₁ hzer hν0 hν_le
    hindep hlaw θ₀ (fun k l hl ↦ (hlStar k).2.1 l hl)⟩

/-- Constant step-size specialization of adaptive RAMPAGE convergence when `L₁ = 0` and
`0 < L₀`, valid for any `0 < η ≤ 1 / (8 * L₀)`. -/
theorem rampage_alpha_monotone_L1_zero {F : E → E} {L₀ α η : ℝ} (hMono : IsMonotoneOp F)
    (hAlpha : IsAlphaSymmetricLipschitz L₀ 0 α F) (hL₀ : 0 < L₀) {θStar : E}
    (hzer : F θStar = 0) (hη0 : 0 < η) (hη_le : η ≤ 1 / (8 * L₀))
    {u : ℕ → Ω → ℝ} (hindep : iIndepFun u P)
    (hlaw : ∀ i, HasLaw (u i) (TauCeti.Probability.uniformMeasure 0 1) P) (θ₀ : E) :
    let θ := fun t ω ↦ rampageSeq F (fun _ ↦ η) (fun i ↦ u i ω) θ₀ t
    (∀ t, Integrable (fun ω ↦ ‖F (θ t ω)‖ ^ 2) P) ∧
      (∀ k : ℕ, ((k : ℝ) + 1)⁻¹ * ∑ l ∈ Finset.range (k + 1), ∫ ω, ‖F (θ l ω)‖ ^ 2 ∂P ≤
          4 * ‖θ₀ - θStar‖ ^ 2 / (η ^ 2 * ((k : ℝ) + 1))) ∧
      ∃ lStar : ℕ → ℕ, (∀ k, lStar k ≤ k ∧
          (∀ l ≤ k, ∫ ω, ‖F (θ (lStar k) ω)‖ ^ 2 ∂P ≤ ∫ ω, ‖F (θ l ω)‖ ^ 2 ∂P) ∧
          ∫ ω, ‖F (θ (lStar k) ω)‖ ^ 2 ∂P ≤ 4 * ‖θ₀ - θStar‖ ^ 2 / (η ^ 2 * ((k : ℝ) + 1))) ∧
        TendstoInMeasure P (fun k ω ↦ ‖F (θ (lStar k) ω)‖) Filter.atTop 0 := by
  intro θ
  have hLip : IsLipschitzOp L₀ F := ⟨hL₀, fun x y ↦ by
    simpa only [zero_mul, add_zero] using (isAlphaSymmetricLipschitz_iff.mp hAlpha).2.2.2.2 x y⟩
  have hsq1 : (1 : ℝ) < Real.sqrt 2 :=
    lt_of_pow_lt_pow_left₀ 2 (Real.sqrt_nonneg 2) (by rw [Real.sq_sqrt zero_le_two]; norm_num)
  have hη_lt : η < Real.sqrt 2 / (4 * L₀) := hη_le.trans_lt
    (by rw [div_lt_div_iff₀ (by positivity) (by positivity)]; nlinarith only [hsq1, hL₀])
  have hmono_conv := fun k : ℕ ↦ thm_es_rmp_monotone hMono hLip hzer hη0 hη_lt hindep hlaw θ₀ k
  have hLη : L₀ * η ≤ 1 / 8 :=
    by linarith only [(le_div_iff₀ (by positivity : 0 < 8 * L₀)).mp hη_le]
  have hconst_ge : 1 / 4 ≤ 1 / 2 - 4 * L₀ ^ 2 * η ^ 2 := by
    linarith only [(pow_le_pow_left₀ (mul_nonneg hL₀.le hη0.le) hLη 2).trans_eq'
      (by ring : (L₀ * η) ^ 2 = L₀ ^ 2 * η ^ 2)]
  have hbd_le : ∀ k : ℕ, ‖θ₀ - θStar‖ ^ 2 / (η ^ 2 * (1 / 2 - 4 * L₀ ^ 2 * η ^ 2) *
      ((k : ℝ) + 1)) ≤ 4 * ‖θ₀ - θStar‖ ^ 2 / (η ^ 2 * ((k : ℝ) + 1)) := fun k ↦
    (div_le_div_of_nonneg_left (sq_nonneg _) (mul_pos (mul_pos (sq_pos_of_pos hη0) (by norm_num))
      (by positivity)) (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hconst_ge
      (sq_nonneg η)) (by positivity))).trans_eq (by field_simp)
  classical
  let lStar : ℕ → ℕ := fun k ↦ Classical.choose (hmono_conv k).2.2.2
  have hlStar_spec : ∀ k, lStar k ≤ k ∧
      (∀ l ≤ k, ∫ ω, ‖F (θ (lStar k) ω)‖ ^ 2 ∂P ≤ ∫ ω, ‖F (θ l ω)‖ ^ 2 ∂P) ∧
      ∫ ω, ‖F (θ (lStar k) ω)‖ ^ 2 ∂P ≤ 4 * ‖θ₀ - θStar‖ ^ 2 / (η ^ 2 * ((k : ℝ) + 1)) :=
    fun k ↦ let h := Classical.choose_spec (hmono_conv k).2.2.2
      ⟨h.1, h.2.1, h.2.2.2.trans (hbd_le k)⟩
  refine ⟨(hmono_conv 0).2.1, fun k ↦ (hmono_conv k).2.2.1.trans (hbd_le k), lStar, hlStar_spec,
    tendstoInMeasure_of_monotone_bound (M := fun x ↦ x ^ 2) (C_bd := 4 * ‖θ₀ - θStar‖ ^ 2 / η ^ 2)
      (fun hε ↦ sq_pos_of_pos hε) (fun hε h ↦ pow_le_pow_left₀ hε.le h 2)
      (fun _ _ ↦ sq_nonneg _) (fun k ↦ (hmono_conv 0).2.1 (lStar k))
      fun k ↦ (hlStar_spec k).2.2.trans_eq (by rw [div_div])⟩

/-- Explicit `α = 1 / 2` expected residual rate `4 C² ν⁻² ‖θ₀ - θ*‖² / (k + 1) +
(2 K₀ / ν) √(4 ‖θ₀ - θ*‖² / (k + 1))` for adaptive RAMPAGE via
`rem_alpha_rampage_half_corrected`. -/
theorem rampage_alpha_monotone_half_rate {F : E → E} {L₀ L₁ ν : ℝ} (hMono : IsMonotoneOp F)
    (hAlpha : IsAlphaSymmetricLipschitz L₀ L₁ (1 / 2) F) (hL₁ : 0 < L₁) {θStar : E}
    (hzer : F θStar = 0) (hν0 : 0 < ν)
    (hν_le : ν ≤ min (alphaC L₁ (1 / 2) / (8 * (alphaC L₁ (1 / 2) + prop1K1 L₁ (1 / 2))))
      (alphaC L₁ (1 / 2) *
        (1 / (8 * (alphaC L₁ (1 / 2) - prop1K1 L₁ (1 / 2)))) ^ (1 - (1 / 2 : ℝ))))
    {u : ℕ → Ω → ℝ} (hindep : iIndepFun u P)
    (hlaw : ∀ i, HasLaw (u i) (TauCeti.Probability.uniformMeasure 0 1) P) (θ₀ : E) (k : ℕ) :
    let θ := fun t ω ↦ rampageSeq F (alphaStepSize L₀ L₁ (1 / 2) ν F) (fun i ↦ u i ω) θ₀ t
    let K₀ := prop1K0 L₀ (1 / 2); let C := alphaC L₁ (1 / 2)
    ∃ lMin ≤ k, (∀ l ≤ k, ∫ ω, ‖F (θ lMin ω)‖ ∂P ≤ ∫ ω, ‖F (θ l ω)‖ ∂P) ∧
      ∫ ω, ‖F (θ lMin ω)‖ ∂P ≤
        alphaScaleSqInvHalf K₀ C ν (4 * ‖θ₀ - θStar‖ ^ 2 / ((k : ℝ) + 1)) ∧
      ∫ ω, ‖F (θ lMin ω)‖ ∂P ≤
        4 * C ^ 2 * ν ^ (-2 : ℝ) * ‖θ₀ - θStar‖ ^ 2 / ((k : ℝ) + 1) +
          (2 * K₀ / ν) * Real.sqrt (4 * ‖θ₀ - θStar‖ ^ 2 / ((k : ℝ) + 1)) := by
  intro θ K₀ C
  have hα : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hK₀_nn : 0 ≤ K₀ := by
    dsimp only [K₀]; rw [prop1K0_def]; exact mul_nonneg hAlpha.1 (by positivity)
  have hC_pos : 0 < C := alphaC_pos hL₁ hα
  have hstep_cont := continuous_alphaStepSize_rampageStep hAlpha hα (Or.inr hL₁) hν0.le
  have hX_int : ∀ l ≤ k, Integrable (fun ω ↦ ‖F (θ l ω)‖) P := fun l _ ↦
    rampage_integrable_comp hindep hlaw hstep_cont (hAlpha.continuous hα).norm θ₀ l
  obtain ⟨h_int_all, _, lStar, hlStar_le, _, _, hlStar_bd⟩ :=
    rampage_alpha_monotone hMono hAlpha hα hL₁ hzer hν0 hν_le hindep hlaw θ₀ k
  have hM_eq : ∀ l ω, alphaScaleSq K₀ C (1 / 2) ν ‖F (θ l ω)‖ =
      alphaStepSize L₀ L₁ (1 / 2) ν F (θ l ω) ^ 2 * ‖F (θ l ω)‖ ^ 2 := fun l ω ↦ by
    dsimp only [K₀, C]; rw [alphaScaleSq_def, alphaStepSize_def]; ring
  have hrem := rem_alpha_rampage_half_corrected hK₀_nn hC_pos.le (Or.inr hC_pos) hν0
    (fun _ _ ↦ ae_of_all P fun _ ↦ norm_nonneg _) hX_int
    (fun l _ ↦ (h_int_all l).congr (ae_of_all P fun ω ↦ (hM_eq l ω).symm)) hlStar_le
    (hlStar_bd.trans_eq' (by congr 1; ext ω; exact (hM_eq lStar ω).symm))
  obtain ⟨lMin, hm, hmin⟩ := Finset.exists_min_image (Finset.range (k + 1))
    (fun l ↦ ∫ ω, ‖F (θ l ω)‖ ∂P) ⟨0, Finset.mem_range.mpr (Nat.succ_pos k)⟩
  have hmin_all : ∀ l ≤ k, ∫ ω, ‖F (θ lMin ω)‖ ∂P ≤ ∫ ω, ‖F (θ l ω)‖ ∂P :=
    fun l hl ↦ hmin l (Finset.mem_range.mpr (Nat.lt_succ_of_le hl))
  exact ⟨lMin, Nat.lt_succ_iff.mp (Finset.mem_range.mp hm), hmin_all,
    (hmin_all lStar hlStar_le).trans hrem.1, (hmin_all lStar hlStar_le).trans hrem.2⟩

end

end AlphaSymmetricMonotoneConvergence

end Papers.arxiv_2603_22155
