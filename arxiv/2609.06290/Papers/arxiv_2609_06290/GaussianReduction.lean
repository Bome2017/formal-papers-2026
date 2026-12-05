module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Weinan Wang, "The entropy production is not
   always monotone for the Kac equation", arXiv:2609.06290v1,
   https://arxiv.org/abs/2609.06290. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_06290.Operators

import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Gaussian Reduction and Lemma 3.1 (`lem:quadratic`)

Section 3 of `arXiv:2609.06290v1`: Gaussian-envelope and Kac-gain linearity helpers, temperature
profile $T_R(\theta)$, Gaussian average $G_R$, collision profile $A_R$ (`eq:G-A`, `eq:Q-A`),
angular constant $K = \langle |\sin\theta|^{-1/2} \rangle_\theta$, Gaussian $L^2$ ratio
estimate (`eq:gain-L2`), and the uniform $L^2(1/f_R)$ bound (`lem:quadratic`,
`eq:quadratic-bound`).

## Main declarations

- `HasGaussBound`: continuity and pointwise Gaussian envelope helper predicate.
- `tempProfile`: convex temperature profile $T_R(\theta) = \cos^2\theta + R\sin^2\theta$.
- `avgGaussian`: angularly averaged Gaussian $G_R = \langle M_{T_R(\theta)} \rangle_\theta$.
- `collisionProfile`: signed Kac collision profile $A_R = G_R - \frac{1}{2}M_1 - \frac{1}{2}M_R$.
- `kacCollision_twoTempMixture`: identity $Q(f_R, f_R) = 2p(1 - p)A_R$.
- `sinNegHalfAvg`: angular constant $K = \langle |\sin\theta|^{-1/2}\rangle_\theta$.
- `quadratic_collisionProfile_bound`: uniform $L^2(1/f_R)$ bound on $A_R$ (`lem:quadratic`).

## Source correspondence

- `main0905.tex` (`arXiv:2609.06290v1`): Section 3
  (`eq:G-A`, `eq:Q-A`, `lem:quadratic`, `eq:gain-L2`, `eq:quadratic-bound`).

## Formalization notes

None.
-/

public section
noncomputable section

namespace Papers.arxiv_2609_06290

open Filter InformationTheory MeasureTheory Real Set
open scoped NNReal Topology

/-! ### 1. Shared Fubini, Gaussian envelope, and Kac gain helpers -/

private abbrev μθ : Measure ℝ := volume.restrict (Ioc (0 : ℝ) (2 * π))
private theorem finite_μθ : IsFiniteMeasure μθ := ⟨by
  rw [Measure.restrict_apply .univ, univ_inter, Real.volume_Ioc]; exact ENNReal.ofReal_lt_top⟩
private theorem integral_const_μθ (c : ℝ) : ∫ _ : ℝ, c ∂μθ = (2 * π) * c := by
  rw [integral_const, smul_eq_mul, Measure.real_def, Measure.restrict_apply .univ, univ_inter,
    Real.volume_Ioc, sub_zero, ENNReal.toReal_ofReal (by positivity)]
private theorem gaussianPDF_le_mul_of_le {a b T : ℝ} (ha : 0 < a) (haT : a ≤ T) (hTb : T ≤ b)
    (v : ℝ) : isotropicGaussianPDF T v ≤ Real.sqrt (b / a) * isotropicGaussianPDF b v := by
  have hT : 0 < T := ha.trans_le haT; have hb : 0 < b := hT.trans_le hTb
  rw [isotropicGaussianPDF_real_apply hT, isotropicGaussianPDF_real_apply hb]
  have hEq : Real.sqrt (b / a) * (Real.sqrt (2 * π * b))⁻¹ = (Real.sqrt (2 * π * a))⁻¹ := by
    refine (sq_eq_sq₀ (by positivity) (by positivity)).mp ?_
    simp only [mul_pow, inv_pow, sq_sqrt (by positivity : 0 ≤ b / a),
      sq_sqrt (by positivity : 0 ≤ 2 * π * b), sq_sqrt (by positivity : 0 ≤ 2 * π * a)]
    field_simp [Real.pi_ne_zero, ha.ne', hb.ne']
  have hpre : (Real.sqrt (2 * π * T))⁻¹ ≤ Real.sqrt (b / a) * (Real.sqrt (2 * π * b))⁻¹ := by
    rw [hEq]; exact inv_anti₀ (Real.sqrt_pos.mpr (by positivity))
      (Real.sqrt_le_sqrt (by nlinarith [Real.pi_pos]))
  have hexp : Real.exp (-v ^ 2 / (2 * T)) ≤ Real.exp (-v ^ 2 / (2 * b)) := by
    rw [Real.exp_le_exp, neg_div, neg_div, neg_le_neg_iff]
    exact div_le_div_of_nonneg_left (sq_nonneg v) (by positivity) (by linarith)
  exact (mul_le_mul hpre hexp (Real.exp_pos _).le (by positivity)).trans_eq (by ring)
/-- Joint continuity of `(x, v) ↦ M_{T(x)}(v)` for a positive continuous temperature `T`. -/
theorem continuous_isotropicGaussianPDF_comp {X : Type*} [TopologicalSpace X]
    {T : X → ℝ} (hT_cont : Continuous T) (hT_pos : ∀ x, 0 < T x) :
    Continuous (fun p : X × ℝ ↦ isotropicGaussianPDF (T p.1) p.2) := by
  simp_rw [show ∀ p : X × ℝ, isotropicGaussianPDF (T p.1) p.2 =
      (Real.sqrt (2 * π * T p.1))⁻¹ * Real.exp (-p.2 ^ 2 / (2 * T p.1)) from
    fun p ↦ isotropicGaussianPDF_real_apply (hT_pos p.1) p.2]
  have h1 : Continuous fun p : X × ℝ ↦ 2 * π * T p.1 :=
    continuous_const.mul (hT_cont.comp continuous_fst)
  have h2 : Continuous fun p : X × ℝ ↦ 2 * T p.1 :=
    continuous_const.mul (hT_cont.comp continuous_fst)
  exact (h1.sqrt.inv₀ fun p ↦ (Real.sqrt_pos.mpr (by positivity [hT_pos p.1])).ne').mul
    (Real.continuous_exp.comp ((continuous_snd.pow 2).neg.div h2 fun p ↦
      (mul_pos two_pos (hT_pos p.1)).ne'))
/-- Continuity of `x ↦ M_{T(x)}(v)` for a positive continuous temperature `T`. -/
theorem continuous_isotropicGaussianPDF_of_pos {X : Type*} [TopologicalSpace X]
    {T : X → ℝ} (hT_cont : Continuous T) (hT_pos : ∀ x, 0 < T x) (v : ℝ) :
    Continuous (fun x : X ↦ isotropicGaussianPDF (T x) v) :=
  (continuous_isotropicGaussianPDF_comp hT_cont hT_pos).comp (continuous_id.prodMk continuous_const)
/-- Fubini swap between Lebesgue integration on $\mathbb{R}$ and uniform angular averaging. -/
theorem integral_angularAvg_swap {F : ℝ → ℝ → ℝ}
    (hF : Integrable (Function.uncurry F)
      ((volume.restrict (Ioc (0 : ℝ) (2 * π))).prod volume)) :
    Integrable (fun v ↦ angularAvg fun θ ↦ F θ v) volume ∧
      ∫ v : ℝ, (angularAvg fun θ ↦ F θ v) = angularAvg fun θ ↦ ∫ v : ℝ, F θ v := by
  have hrew (v : ℝ) : angularAvg (fun θ ↦ F θ v) = (2 * π)⁻¹ * ∫ θ : ℝ, F θ v ∂μθ := by
    rw [angularAvg_apply, intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 2 * π)]
  simp_rw [hrew]; refine ⟨hF.integral_prod_right.const_mul _, ?_⟩
  rw [integral_const_mul, ← integral_integral_swap hF, angularAvg_apply,
    intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 2 * π)]

/-- Continuity and a pointwise Gaussian envelope $|g(x)| \le C e^{-b x^2}$ with $b > 0$. -/
def HasGaussBound (g : ℝ → ℝ) : Prop :=
  Continuous g ∧ ∃ C b : ℝ, 0 < b ∧ ∀ x : ℝ, |g x| ≤ C * Real.exp (-b * x ^ 2)
/-- A function with a Gaussian envelope is continuous. -/
theorem HasGaussBound.continuous {g : ℝ → ℝ} (hg : HasGaussBound g) : Continuous g := hg.1
/-- Equivalence characterizing `HasGaussBound`. -/
theorem hasGaussBound_iff (g : ℝ → ℝ) :
    HasGaussBound g ↔
      Continuous g ∧ ∃ C b : ℝ, 0 < b ∧ ∀ x : ℝ, |g x| ≤ C * Real.exp (-b * x ^ 2) :=
  Iff.rfl
/-- Every isotropic Gaussian density $M_T$ ($T > 0$) admits a Gaussian envelope. -/
theorem hasGaussBound_isotropicGaussianPDF {T : ℝ} (hT : 0 < T) :
    HasGaussBound (isotropicGaussianPDF T) :=
  ⟨(contDiff_isotropicGaussianPDF T (k := 0)).continuous, (Real.sqrt (2 * π * T))⁻¹,
    (2 * T)⁻¹, by positivity, fun x ↦ by
      rw [abs_of_nonneg (isotropicGaussianPDF_nonneg T x), isotropicGaussianPDF_real_apply hT]
      exact le_of_eq (by congr 2; ring)⟩
/-- Gaussian envelopes are closed under scalar multiplication. -/
theorem hasGaussBound_const_mul (c : ℝ) {g : ℝ → ℝ} (hg : HasGaussBound g) :
    HasGaussBound (fun x ↦ c * g x) := by
  rcases hg with ⟨hc, C, b, hb, hbd⟩
  exact ⟨continuous_const.mul hc, |c| * C, b, hb, fun x ↦ by
    rw [abs_mul, mul_assoc]; exact mul_le_mul_of_nonneg_left (hbd x) (abs_nonneg c)⟩
/-- Gaussian envelopes are closed under addition. -/
theorem hasGaussBound_add {g h : ℝ → ℝ} (hg : HasGaussBound g) (hh : HasGaussBound h) :
    HasGaussBound (fun x ↦ g x + h x) := by
  rcases hg with ⟨hg_c, C₁, b₁, hb₁, hgb⟩; rcases hh with ⟨hh_c, C₂, b₂, hb₂, hhb⟩
  refine ⟨hg_c.add hh_c, |C₁| + |C₂|, min b₁ b₂, lt_min hb₁ hb₂, fun x ↦ ?_⟩
  have h1 : |g x| ≤ |C₁| * Real.exp (-min b₁ b₂ * x ^ 2) := (hgb x).trans (mul_le_mul
    (le_abs_self C₁) (Real.exp_le_exp.mpr (by nlinarith [min_le_left b₁ b₂, sq_nonneg x]))
    (Real.exp_pos _).le (abs_nonneg C₁))
  have h2 : |h x| ≤ |C₂| * Real.exp (-min b₁ b₂ * x ^ 2) := (hhb x).trans (mul_le_mul
    (le_abs_self C₂) (Real.exp_le_exp.mpr (by nlinarith [min_le_right b₁ b₂, sq_nonneg x]))
    (Real.exp_pos _).le (abs_nonneg C₂))
  exact (abs_add_le _ _).trans (by linarith)
private theorem hasGaussBound_sub {g h : ℝ → ℝ} (hg : HasGaussBound g) (hh : HasGaussBound h) :
    HasGaussBound (fun x ↦ g x - h x) := by
  rcases hasGaussBound_add hg (hasGaussBound_const_mul (-1) hh) with ⟨hc, C, b, hb, hbd⟩
  exact ⟨by simpa [sub_eq_add_neg] using hc, C, b, hb, fun x ↦ by
    simpa [sub_eq_add_neg] using hbd x⟩
/-- Any function admitting a Gaussian envelope is integrable on $\mathbb{R}$. -/
theorem hasGaussBound_integrable {g : ℝ → ℝ} (hg : HasGaussBound g) : Integrable g volume := by
  rcases hg with ⟨hc, C, b, hb, hbd⟩
  exact ((integrable_exp_neg_mul_sq hb).const_mul C).mono' hc.aestronglyMeasurable
    (ae_of_all _ fun x ↦ by simpa only [Real.norm_eq_abs] using hbd x)
/-- Joint continuity of `(vStar, θ) ↦ kacVel' v vStar θ`. -/
theorem continuous_kacVel'_pair (v : ℝ) : Continuous (fun p : ℝ × ℝ ↦ kacVel' v p.1 p.2) := by
  simp_rw [kacVel'_apply]
  exact (continuous_const.mul (Real.continuous_cos.comp continuous_snd)).sub
    (continuous_fst.mul (Real.continuous_sin.comp continuous_snd))
/-- Joint continuity of `(vStar, θ) ↦ kacVelStar' v vStar θ`. -/
theorem continuous_kacVelStar'_pair (v : ℝ) :
    Continuous (fun p : ℝ × ℝ ↦ kacVelStar' v p.1 p.2) := by
  simp_rw [kacVelStar'_apply]
  exact (continuous_const.mul (Real.continuous_sin.comp continuous_snd)).add
    (continuous_fst.mul (Real.continuous_cos.comp continuous_snd))
/-- Slice and angular integrability of the Kac collision integrand for Gaussian-bounded maps. -/
theorem hasGaussBound_kacIntegrable {g h : ℝ → ℝ} (hg : HasGaussBound g) (hh : HasGaussBound h)
    (v : ℝ) :
    (∀ θ : ℝ, Integrable (fun vStar ↦ g (kacVel' v vStar θ) * h (kacVelStar' v vStar θ))
      volume) ∧ IntervalIntegrable (fun θ ↦
      ∫ vStar : ℝ, g (kacVel' v vStar θ) * h (kacVelStar' v vStar θ)) volume 0 (2 * π) := by
  rcases hg with ⟨hg_c, C₁, b₁, hb₁, hgb⟩; rcases hh with ⟨hh_c, C₂, b₂, hb₂, hhb⟩
  set b := min b₁ b₂; have hb : 0 < b := lt_min hb₁ hb₂
  have hC₁ : 0 ≤ C₁ := (abs_nonneg _).trans (by simpa using hgb 0)
  have hC₂ : 0 ≤ C₂ := (abs_nonneg _).trans (by simpa using hhb 0)
  have hbd (θ vStar : ℝ) :
      |g (kacVel' v vStar θ) * h (kacVelStar' v vStar θ)| ≤
        (C₁ * C₂) * Real.exp (-b * vStar ^ 2) := by
    have h1 : |g (kacVel' v vStar θ)| ≤ C₁ * Real.exp (-b * kacVel' v vStar θ ^ 2) :=
      (hgb _).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
        (by nlinarith [min_le_left b₁ b₂, sq_nonneg (kacVel' v vStar θ)])) hC₁)
    have h2 : |h (kacVelStar' v vStar θ)| ≤ C₂ * Real.exp (-b * kacVelStar' v vStar θ ^ 2) :=
      (hhb _).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
        (by nlinarith [min_le_right b₁ b₂, sq_nonneg (kacVelStar' v vStar θ)])) hC₂)
    rw [abs_mul]
    calc |g (kacVel' v vStar θ)| * |h (kacVelStar' v vStar θ)|
        ≤ (C₁ * Real.exp (-b * kacVel' v vStar θ ^ 2)) *
            (C₂ * Real.exp (-b * kacVelStar' v vStar θ ^ 2)) :=
          mul_le_mul h1 h2 (abs_nonneg _) (by positivity)
      _ = (C₁ * C₂) * Real.exp (-b * (v ^ 2 + vStar ^ 2)) := by
          rw [mul_mul_mul_comm, ← Real.exp_add, ← kacVel'_sq_add_kacVelStar'_sq v vStar θ]
          congr 2; ring
      _ ≤ (C₁ * C₂) * Real.exp (-b * vStar ^ 2) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith [sq_nonneg v, hb]))
            (by positivity)
  have hmeas (θ : ℝ) :
      Continuous (fun vStar ↦ g (kacVel' v vStar θ) * h (kacVelStar' v vStar θ)) :=
    (hg_c.comp ((continuous_kacVel'_pair v).comp (continuous_id.prodMk continuous_const))).mul
      (hh_c.comp ((continuous_kacVelStar'_pair v).comp (continuous_id.prodMk continuous_const)))
  have hint_bd : Integrable (fun vStar : ℝ ↦ (C₁ * C₂) * Real.exp (-b * vStar ^ 2)) volume :=
    (integrable_exp_neg_mul_sq hb).const_mul _
  refine ⟨fun θ ↦ hint_bd.mono' (hmeas θ).aestronglyMeasurable
    (ae_of_all _ fun vStar ↦ by simpa only [Real.norm_eq_abs] using hbd θ vStar), ?_⟩
  refine (continuous_of_dominated (fun θ ↦ (hmeas θ).aestronglyMeasurable)
    (fun θ ↦ ae_of_all _ fun vStar ↦ by simpa only [Real.norm_eq_abs] using hbd θ vStar)
    hint_bd (ae_of_all _ fun vStar ↦ ?_)).intervalIntegrable 0 (2 * π)
  exact (hg_c.comp ((continuous_kacVel'_pair v).comp (continuous_const.prodMk continuous_id))).mul
    (hh_c.comp ((continuous_kacVelStar'_pair v).comp (continuous_const.prodMk continuous_id)))
/-- Left additivity of `kacGain` for functions with Gaussian envelopes. -/
theorem kacGain_add_left {g₁ g₂ h : ℝ → ℝ} (hg₁ : HasGaussBound g₁) (hg₂ : HasGaussBound g₂)
    (hh : HasGaussBound h) (v : ℝ) :
    kacGain (fun x ↦ g₁ x + g₂ x) h v = kacGain g₁ h v + kacGain g₂ h v := by
  obtain ⟨hv₁, ht₁⟩ := hasGaussBound_kacIntegrable hg₁ hh v
  obtain ⟨hv₂, ht₂⟩ := hasGaussBound_kacIntegrable hg₂ hh v
  simp only [kacGain_apply, fun θ ↦ show (∫ vStar : ℝ, (g₁ (kacVel' v vStar θ) +
      g₂ (kacVel' v vStar θ)) * h (kacVelStar' v vStar θ)) =
      (∫ vStar : ℝ, g₁ (kacVel' v vStar θ) * h (kacVelStar' v vStar θ)) +
        ∫ vStar : ℝ, g₂ (kacVel' v vStar θ) * h (kacVelStar' v vStar θ) by
    simp_rw [add_mul]; exact integral_add (hv₁ θ) (hv₂ θ)]
  exact angularAvg_add ht₁ ht₂
/-- Left scalar homogeneity of `kacGain`. -/
theorem kacGain_const_mul_left (c : ℝ) (g h : ℝ → ℝ) (v : ℝ) :
    kacGain (fun x ↦ c * g x) h v = c * kacGain g h v := by
  simp_rw [kacGain_apply, mul_assoc, integral_const_mul, angularAvg_const_mul]
/-- Left subtractivity of `kacGain` for functions with Gaussian envelopes. -/
theorem kacGain_sub_left {g₁ g₂ h : ℝ → ℝ} (hg₁ : HasGaussBound g₁) (hg₂ : HasGaussBound g₂)
    (hh : HasGaussBound h) (v : ℝ) :
    kacGain (fun x ↦ g₁ x - g₂ x) h v = kacGain g₁ h v - kacGain g₂ h v := by
  rw [show (fun x ↦ g₁ x - g₂ x) = fun x ↦ g₁ x + (-1) * g₂ x from funext fun _ ↦ by ring,
    kacGain_add_left hg₁ (hasGaussBound_const_mul (-1) hg₂) hh, kacGain_const_mul_left]; ring
/-- Right additivity of `kacGain` for functions with Gaussian envelopes. -/
theorem kacGain_add_right {g h₁ h₂ : ℝ → ℝ} (hg : HasGaussBound g) (hh₁ : HasGaussBound h₁)
    (hh₂ : HasGaussBound h₂) (v : ℝ) :
    kacGain g (fun x ↦ h₁ x + h₂ x) v = kacGain g h₁ v + kacGain g h₂ v := by
  rw [kacGain_comm g, kacGain_comm g h₁, kacGain_comm g h₂]; exact kacGain_add_left hh₁ hh₂ hg v
/-- Right scalar homogeneity of `kacGain`. -/
theorem kacGain_const_mul_right (c : ℝ) (g h : ℝ → ℝ) (v : ℝ) :
    kacGain g (fun x ↦ c * h x) v = c * kacGain g h v := by
  rw [kacGain_comm g, kacGain_const_mul_left, kacGain_comm g h]
/-- Self-gain identity $P(M_a, M_a) = M_a$ for $a > 0$. -/
theorem kacGain_isotropicGaussianPDF_self {a : ℝ} (ha : 0 < a) (v : ℝ) :
    kacGain (isotropicGaussianPDF a) (isotropicGaussianPDF a) v = isotropicGaussianPDF a v := by
  have h0 := kacCollision_isotropicGaussianPDF_self ha v
  have hb := hasGaussBound_kacIntegrable (hasGaussBound_isotropicGaussianPDF ha)
    (hasGaussBound_isotropicGaussianPDF ha) v
  rw [kacCollision_eq_kacGain_sub (integrable_isotropicGaussianPDF a) (fun θ _ ↦ hb.1 θ) hb.2,
    integral_isotropicGaussianPDF ha, mul_one] at h0
  linarith

/-! ### 2. Temperature profile `T_R`, Gaussian average `G_R`, and collision profile `A_R` -/

/-- Convex temperature profile $T_R(\theta) = \cos^2\theta + R\sin^2\theta$. -/
def tempProfile (R θ : ℝ) : ℝ := Real.cos θ ^ 2 + R * Real.sin θ ^ 2
theorem tempProfile_def : tempProfile = fun R θ ↦ Real.cos θ ^ 2 + R * Real.sin θ ^ 2 := by
  ext R θ; rw [tempProfile]
theorem tempProfile_apply (R θ : ℝ) :
    tempProfile R θ = Real.cos θ ^ 2 + R * Real.sin θ ^ 2 := by rw [tempProfile]
/-- Positivity of $T_R(\theta)$ when $R > 0$. -/
theorem tempProfile_pos {R : ℝ} (hR : 0 < R) (θ : ℝ) : 0 < tempProfile R θ := by
  rw [tempProfile_apply]; have hm := lt_min one_pos hR
  nlinarith [Real.cos_sq_add_sin_sq θ, sq_nonneg (Real.cos θ), sq_nonneg (Real.sin θ),
    min_le_left 1 R, min_le_right 1 R]
/-- Lower bound $1 \le T_R(\theta)$ when $R \ge 1$. -/
theorem one_le_tempProfile {R : ℝ} (hR : 1 ≤ R) (θ : ℝ) : 1 ≤ tempProfile R θ := by
  rw [tempProfile_apply]; nlinarith [Real.cos_sq_add_sin_sq θ, sq_nonneg (Real.sin θ)]
/-- Upper bound $T_R(\theta) \le R$ when $R \ge 1$. -/
theorem tempProfile_le {R : ℝ} (hR : 1 ≤ R) (θ : ℝ) : tempProfile R θ ≤ R := by
  rw [tempProfile_apply]; nlinarith [Real.cos_sq_add_sin_sq θ, sq_nonneg (Real.cos θ)]
/-- Sine lower bound $R \sin^2 \theta \le T_R(\theta)$. -/
theorem mul_sin_sq_le_tempProfile (R θ : ℝ) : R * Real.sin θ ^ 2 ≤ tempProfile R θ := by
  rw [tempProfile_apply]; linarith [sq_nonneg (Real.cos θ)]
/-- General lower bound $\min(1, R) \le T_R(\theta)$. -/
theorem min_le_tempProfile (R θ : ℝ) : min 1 R ≤ tempProfile R θ := by
  rw [tempProfile_apply]; nlinarith [Real.cos_sq_add_sin_sq θ, sq_nonneg (Real.cos θ),
    sq_nonneg (Real.sin θ), min_le_left 1 R, min_le_right 1 R]
/-- General upper bound $T_R(\theta) \le \max(1, R)$. -/
theorem tempProfile_le_max (R θ : ℝ) : tempProfile R θ ≤ max 1 R := by
  rw [tempProfile_apply]; nlinarith [Real.cos_sq_add_sin_sq θ, sq_nonneg (Real.cos θ),
    sq_nonneg (Real.sin θ), le_max_left 1 R, le_max_right 1 R]
/-- Continuity of $\theta \mapsto T_R(\theta)$. -/
theorem continuous_tempProfile (R : ℝ) : Continuous (tempProfile R) := by
  simp_rw [tempProfile_def]
  exact (Real.continuous_cos.pow 2).add (continuous_const.mul (Real.continuous_sin.pow 2))
private theorem angularAvg_tempProfile (R : ℝ) : angularAvg (tempProfile R) = (1 + R) / 2 := by
  have hper : Function.Periodic (fun θ : ℝ ↦ Real.cos θ ^ 2) (2 * π) := fun θ ↦ by
    simp [Real.cos_add_two_pi]
  have hcs : angularAvg (fun θ ↦ Real.cos θ ^ 2) = angularAvg (fun θ ↦ Real.sin θ ^ 2) := by
    rw [← angularAvg_add_right hper (π / 2)]; simp only [Real.cos_add_pi_div_two, neg_sq]
  have hc_int : IntervalIntegrable (fun θ : ℝ ↦ Real.cos θ ^ 2) volume 0 (2 * π) :=
    (Real.continuous_cos.pow 2).intervalIntegrable _ _
  have hs_int : IntervalIntegrable (fun θ : ℝ ↦ Real.sin θ ^ 2) volume 0 (2 * π) :=
    (Real.continuous_sin.pow 2).intervalIntegrable _ _
  have hsum : angularAvg (fun θ ↦ Real.cos θ ^ 2) + angularAvg (fun θ ↦ Real.sin θ ^ 2) = 1 := by
    rw [← angularAvg_add hc_int hs_int]; simp only [Real.cos_sq_add_sin_sq, angularAvg_const]
  have ha : angularAvg (fun θ ↦ Real.cos θ ^ 2) = 1 / 2 := by linarith
  rw [show tempProfile R = fun θ ↦ Real.cos θ ^ 2 + R * Real.sin θ ^ 2 from
      funext (tempProfile_apply R),
    angularAvg_add hc_int (hs_int.const_mul R), angularAvg_const_mul, ← hcs, ha]
  ring

/-- Angularly averaged Gaussian $G_R(v) = \langle M_{T_R(\theta)}(v) \rangle_\theta$
(`eq:G-A`). -/
def avgGaussian (R v : ℝ) : ℝ :=
  angularAvg fun θ ↦ InformationTheory.isotropicGaussianPDF (tempProfile R θ) v
theorem avgGaussian_def : avgGaussian = fun R v ↦
    angularAvg fun θ ↦ InformationTheory.isotropicGaussianPDF (tempProfile R θ) v := by
  ext R v; rw [avgGaussian]
theorem avgGaussian_apply (R v : ℝ) : avgGaussian R v =
    angularAvg fun θ ↦ InformationTheory.isotropicGaussianPDF (tempProfile R θ) v := by
  rw [avgGaussian]
/-- Identification $G_R = P(M_1, M_R)$ for $R > 0$. -/
theorem avgGaussian_eq_kacGain {R : ℝ} (hR : 0 < R) (v : ℝ) :
    avgGaussian R v = kacGain (InformationTheory.isotropicGaussianPDF 1)
      (InformationTheory.isotropicGaussianPDF R) v := by
  rw [avgGaussian_apply, kacGain_isotropicGaussianPDF one_pos hR]
  simp_rw [one_mul, tempProfile_apply]
/-- Commuted identification $G_R = P(M_R, M_1)$ for $R > 0$. -/
theorem avgGaussian_eq_kacGain_comm {R : ℝ} (hR : 0 < R) (v : ℝ) :
    avgGaussian R v = kacGain (InformationTheory.isotropicGaussianPDF R)
      (InformationTheory.isotropicGaussianPDF 1) v := by
  rw [avgGaussian_eq_kacGain hR, kacGain_comm]
/-- Nonnegativity of $G_R(v)$. -/
theorem avgGaussian_nonneg (R v : ℝ) : 0 ≤ avgGaussian R v := by
  rw [avgGaussian_apply]; exact angularAvg_nonneg fun θ _ ↦ isotropicGaussianPDF_nonneg _ _
/-- Evenness $G_R(-v) = G_R(v)$. -/
theorem avgGaussian_even (R v : ℝ) : avgGaussian R (-v) = avgGaussian R v := by
  simp only [avgGaussian_apply, InformationTheory.isotropicGaussianPDF_neg]
private theorem avgGaussian_le_gaussian {R : ℝ} (hR : 0 < R) (v : ℝ) :
    avgGaussian R v ≤ Real.sqrt (max 1 R / min 1 R) * isotropicGaussianPDF (max 1 R) v := by
  rw [avgGaussian_apply]
  exact (angularAvg_mono ((continuous_isotropicGaussianPDF_of_pos (continuous_tempProfile R)
    (tempProfile_pos hR) v).intervalIntegrable 0 (2 * π)) intervalIntegrable_const fun θ _ ↦
    gaussianPDF_le_mul_of_le (lt_min one_pos hR) (min_le_tempProfile R θ)
      (tempProfile_le_max R θ) v).trans_eq (angularAvg_const _)
/-- Gaussian envelope for $G_R$ when $R > 0$. -/
theorem hasGaussBound_avgGaussian {R : ℝ} (hR : 0 < R) : HasGaussBound (avgGaussian R) := by
  set a := min 1 R; set b := max 1 R; have ha : 0 < a := lt_min one_pos hR
  have hb : 0 < b := lt_max_of_lt_left one_pos; have hT_pos := tempProfile_pos hR
  have hcomp := continuous_isotropicGaussianPDF_comp (continuous_tempProfile R) hT_pos
  have hconst_bd (θ v : ℝ) :
      |isotropicGaussianPDF (tempProfile R θ) v| ≤ (Real.sqrt (2 * π * a))⁻¹ := by
    rw [abs_of_nonneg (isotropicGaussianPDF_nonneg _ _), isotropicGaussianPDF_real_apply (hT_pos θ)]
    have hexp : Real.exp (-v ^ 2 / (2 * tempProfile R θ)) ≤ 1 := Real.exp_le_one_iff.mpr
      (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg v)) (by positivity [hT_pos θ]))
    have hpre : (Real.sqrt (2 * π * tempProfile R θ))⁻¹ ≤ (Real.sqrt (2 * π * a))⁻¹ :=
      inv_anti₀ (Real.sqrt_pos.mpr (by positivity))
        (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (min_le_tempProfile R θ) (by positivity)))
    exact (mul_le_of_le_one_right (by positivity) hexp).trans hpre
  have hcont : Continuous (avgGaussian R) := by
    rw [show avgGaussian R = fun v ↦ (2 * π)⁻¹ * ∫ θ in (0 : ℝ)..(2 * π),
        isotropicGaussianPDF (tempProfile R θ) v from funext fun v ↦ by
      rw [avgGaussian_apply, angularAvg_apply]]
    refine continuous_const.mul (intervalIntegral.continuous_of_dominated_interval
      (bound := fun _ ↦ (Real.sqrt (2 * π * a))⁻¹) (fun v ↦
        (continuous_isotropicGaussianPDF_of_pos (continuous_tempProfile R) hT_pos v
          ).aestronglyMeasurable)
      (fun v ↦ ae_of_all _ fun θ _ ↦ by simpa only [Real.norm_eq_abs] using hconst_bd θ v)
      intervalIntegrable_const (ae_of_all _ fun θ _ ↦
        hcomp.comp (continuous_const.prodMk continuous_id)))
  refine ⟨hcont, Real.sqrt (b / a) * (Real.sqrt (2 * π * b))⁻¹, (2 * b)⁻¹, by positivity,
    fun v ↦ ?_⟩
  rw [abs_of_nonneg (avgGaussian_nonneg R v)]
  refine (avgGaussian_le_gaussian hR v).trans_eq ?_
  rw [isotropicGaussianPDF_real_apply hb, ← mul_assoc,
    show -v ^ 2 / (2 * b) = -(2 * b)⁻¹ * v ^ 2 by ring]
/-- Continuity of $G_R$ for $R > 0$. -/
theorem continuous_avgGaussian {R : ℝ} (hR : 0 < R) : Continuous (avgGaussian R) :=
  (hasGaussBound_avgGaussian hR).1
/-- Integrability of $G_R$ on $\mathbb{R}$ for $R > 0$. -/
theorem integrable_avgGaussian {R : ℝ} (hR : 0 < R) : Integrable (avgGaussian R) volume :=
  hasGaussBound_integrable (hasGaussBound_avgGaussian hR)
private theorem integrable_tempProfile_prod_mul {R : ℝ} (hR : 0 < R) {φ : ℝ → ℝ}
    (hφc : Continuous φ)
    (hint : Integrable (fun v ↦ |φ v| * isotropicGaussianPDF (max 1 R) v) volume) :
    Integrable (Function.uncurry fun θ v ↦ φ v * isotropicGaussianPDF (tempProfile R θ) v)
      (μθ.prod volume) := by
  have : IsFiniteMeasure μθ := finite_μθ
  refine ((hint.const_mul (Real.sqrt (max 1 R / min 1 R))).comp_snd μθ).mono'
    ((hφc.comp continuous_snd).mul (continuous_isotropicGaussianPDF_comp
      (continuous_tempProfile R) (tempProfile_pos hR))).aestronglyMeasurable
    (ae_of_all _ fun z ↦ ?_)
  change |φ z.2 * isotropicGaussianPDF (tempProfile R z.1) z.2| ≤ _
  rw [abs_mul, abs_of_nonneg (isotropicGaussianPDF_nonneg _ _), mul_left_comm]
  exact mul_le_mul_of_nonneg_left (gaussianPDF_le_mul_of_le (lt_min one_pos hR)
    (min_le_tempProfile R z.1) (tempProfile_le_max R z.1) z.2) (by positivity)
/-- Unit mass $\int_{\mathbb{R}} G_R(v)\,dv = 1$ for $R > 0$. -/
theorem integral_avgGaussian {R : ℝ} (hR : 0 < R) : ∫ v : ℝ, avgGaussian R v = 1 := by
  have hint_prod := integrable_tempProfile_prod_mul hR (φ := fun _ ↦ (1 : ℝ)) continuous_const
    ((integrable_isotropicGaussianPDF (max 1 R)).congr (ae_of_all _ fun v ↦ by simp))
  rw [show avgGaussian R = fun v ↦ angularAvg fun θ ↦ (1 : ℝ) *
      isotropicGaussianPDF (tempProfile R θ) v from funext fun v ↦ by
    rw [avgGaussian_apply]; simp_rw [one_mul], (integral_angularAvg_swap hint_prod).2,
    angularAvg_congr fun θ _ ↦ by
      simp_rw [one_mul]; exact integral_isotropicGaussianPDF (tempProfile_pos hR θ),
    angularAvg_const]
/-- Integrability of $v^2 G_R(v)$ on $\mathbb{R}$ for $R > 0$. -/
theorem integrable_sq_mul_avgGaussian {R : ℝ} (hR : 0 < R) :
    Integrable (fun v : ℝ ↦ v ^ 2 * avgGaussian R v) volume := by
  refine ((integrable_norm_sq_mul_isotropicGaussianPDF (E := ℝ) (max 1 R)).const_mul
    (Real.sqrt (max 1 R / min 1 R))).mono'
    ((continuous_pow 2).mul (continuous_avgGaussian hR)).aestronglyMeasurable
    (ae_of_all _ fun v ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg v) (avgGaussian_nonneg R v)),
    Real.norm_eq_abs, sq_abs]
  exact (mul_le_mul_of_nonneg_left (avgGaussian_le_gaussian hR v) (sq_nonneg v)).trans_eq (by ring)
/-- Second moment $\int_{\mathbb{R}} v^2 G_R(v)\,dv = (1 + R)/2$ for $R > 0$. -/
theorem integral_sq_mul_avgGaussian {R : ℝ} (hR : 0 < R) :
    ∫ v : ℝ, v ^ 2 * avgGaussian R v = (1 + R) / 2 := by
  have hint_prod := integrable_tempProfile_prod_mul hR (φ := fun v : ℝ ↦ v ^ 2) (continuous_pow 2)
    ((integrable_norm_sq_mul_isotropicGaussianPDF (E := ℝ) (max 1 R)).congr
      (ae_of_all _ fun v ↦ by simp [Real.norm_eq_abs]))
  simp_rw [show ∀ v, v ^ 2 * avgGaussian R v =
      angularAvg fun θ ↦ v ^ 2 * isotropicGaussianPDF (tempProfile R θ) v from fun v ↦ by
    rw [avgGaussian_apply, angularAvg_const_mul]]
  rw [(integral_angularAvg_swap hint_prod).2, angularAvg_congr fun θ _ ↦ by
    simpa [densitySecondMoment_def] using
      densitySecondMoment_isotropicGaussianPDF (E := ℝ) (tempProfile_pos hR θ),
    angularAvg_tempProfile]

/-- Signed Kac collision profile $A_R = G_R - \frac{1}{2} M_1 - \frac{1}{2} M_R$ (`eq:G-A`). -/
def collisionProfile (R v : ℝ) : ℝ :=
  avgGaussian R v - (1 / 2 : ℝ) * InformationTheory.isotropicGaussianPDF 1 v -
    (1 / 2 : ℝ) * InformationTheory.isotropicGaussianPDF R v
theorem collisionProfile_def : collisionProfile = fun R v ↦
    avgGaussian R v - (1 / 2 : ℝ) * InformationTheory.isotropicGaussianPDF 1 v -
      (1 / 2 : ℝ) * InformationTheory.isotropicGaussianPDF R v := by
  ext R v; rw [collisionProfile]
theorem collisionProfile_apply (R v : ℝ) : collisionProfile R v =
    avgGaussian R v - (1 / 2 : ℝ) * InformationTheory.isotropicGaussianPDF 1 v -
      (1 / 2 : ℝ) * InformationTheory.isotropicGaussianPDF R v := by rw [collisionProfile]
/-- Evenness $A_R(-v) = A_R(v)$. -/
theorem collisionProfile_even (R v : ℝ) : collisionProfile R (-v) = collisionProfile R v := by
  simp only [collisionProfile_apply, avgGaussian_even, InformationTheory.isotropicGaussianPDF_neg]
/-- Gaussian envelope for $A_R$ when $R > 0$. -/
theorem hasGaussBound_collisionProfile {R : ℝ} (hR : 0 < R) :
    HasGaussBound (collisionProfile R) := by
  rw [show collisionProfile R = fun v ↦ avgGaussian R v -
      ((1 / 2 : ℝ) * isotropicGaussianPDF 1 v + (1 / 2 : ℝ) * isotropicGaussianPDF R v) from
    funext fun v ↦ by rw [collisionProfile_apply]; ring]
  exact hasGaussBound_sub (hasGaussBound_avgGaussian hR)
    (hasGaussBound_add (hasGaussBound_const_mul _ (hasGaussBound_isotropicGaussianPDF one_pos))
      (hasGaussBound_const_mul _ (hasGaussBound_isotropicGaussianPDF hR)))
/-- Continuity of $A_R$ for $R > 0$. -/
theorem continuous_collisionProfile {R : ℝ} (hR : 0 < R) : Continuous (collisionProfile R) :=
  (hasGaussBound_collisionProfile hR).1
/-- Integrability of $A_R$ on $\mathbb{R}$ for $R > 0$. -/
theorem integrable_collisionProfile {R : ℝ} (hR : 0 < R) :
    Integrable (collisionProfile R) volume :=
  hasGaussBound_integrable (hasGaussBound_collisionProfile hR)
/-- Zero-mass identity $\int_{\mathbb{R}} A_R(v)\,dv = 0$ (`eq:Q-A`). -/
theorem integral_collisionProfile {R : ℝ} (hR : 0 < R) : ∫ v : ℝ, collisionProfile R v = 0 := by
  have hi1 := (integrable_isotropicGaussianPDF (E := ℝ) 1).const_mul (1 / 2 : ℝ)
  have hiR := (integrable_isotropicGaussianPDF (E := ℝ) R).const_mul (1 / 2 : ℝ)
  have hsub : Integrable (fun v ↦ avgGaussian R v - 1 / 2 * isotropicGaussianPDF 1 v) volume :=
    (integrable_avgGaussian hR).sub hi1
  simp_rw [collisionProfile_apply]
  rw [integral_sub hsub hiR, integral_sub (integrable_avgGaussian hR) hi1, integral_const_mul,
    integral_const_mul, integral_avgGaussian hR, integral_isotropicGaussianPDF (E := ℝ) one_pos,
    integral_isotropicGaussianPDF (E := ℝ) hR]; ring
/-- Integrability of $v^2 A_R(v)$ on $\mathbb{R}$ for $R > 0$. -/
theorem integrable_sq_mul_collisionProfile {R : ℝ} (hR : 0 < R) :
    Integrable (fun v : ℝ ↦ v ^ 2 * collisionProfile R v) volume := by
  rw [show (fun v : ℝ ↦ v ^ 2 * collisionProfile R v) = fun v ↦
      v ^ 2 * avgGaussian R v - (1 / 2 : ℝ) * (‖v‖ ^ 2 * isotropicGaussianPDF 1 v) -
        (1 / 2 : ℝ) * (‖v‖ ^ 2 * isotropicGaussianPDF R v) from funext fun v ↦ by
    rw [collisionProfile_apply, Real.norm_eq_abs, sq_abs]; ring]
  exact ((integrable_sq_mul_avgGaussian hR).sub
    ((integrable_norm_sq_mul_isotropicGaussianPDF (E := ℝ) 1).const_mul _)).sub
    ((integrable_norm_sq_mul_isotropicGaussianPDF (E := ℝ) R).const_mul _)
/-- Zero-second-moment identity $\int_{\mathbb{R}} v^2 A_R(v)\,dv = 0$ (`eq:Q-A`). -/
theorem integral_sq_mul_collisionProfile {R : ℝ} (hR : 0 < R) :
    ∫ v : ℝ, v ^ 2 * collisionProfile R v = 0 := by
  have hi1 := (integrable_norm_sq_mul_isotropicGaussianPDF (E := ℝ) 1).const_mul (1 / 2 : ℝ)
  have hiR := (integrable_norm_sq_mul_isotropicGaussianPDF (E := ℝ) R).const_mul (1 / 2 : ℝ)
  have hsub : Integrable (fun v ↦ v ^ 2 * avgGaussian R v -
      1 / 2 * (‖v‖ ^ 2 * isotropicGaussianPDF 1 v)) volume :=
    (integrable_sq_mul_avgGaussian hR).sub hi1
  have hm1 : ∫ v : ℝ, ‖v‖ ^ 2 * isotropicGaussianPDF 1 v = 1 := by
    simpa [densitySecondMoment_def] using densitySecondMoment_isotropicGaussianPDF (E := ℝ) one_pos
  have hmR : ∫ v : ℝ, ‖v‖ ^ 2 * isotropicGaussianPDF R v = R := by
    simpa [densitySecondMoment_def] using densitySecondMoment_isotropicGaussianPDF (E := ℝ) hR
  simp_rw [show ∀ v : ℝ, v ^ 2 * collisionProfile R v =
      v ^ 2 * avgGaussian R v - (1 / 2 : ℝ) * (‖v‖ ^ 2 * isotropicGaussianPDF 1 v) -
        (1 / 2 : ℝ) * (‖v‖ ^ 2 * isotropicGaussianPDF R v) from fun v ↦ by
    rw [collisionProfile_apply, Real.norm_eq_abs, sq_abs]; ring]
  rw [integral_sub hsub hiR, integral_sub (integrable_sq_mul_avgGaussian hR) hi1,
    integral_const_mul, integral_const_mul, integral_sq_mul_avgGaussian hR, hm1, hmR]; ring
/-- Gaussian envelope for the two-temperature mixture $f_R$ when $R > 0$. -/
theorem hasGaussBound_twoTempMixture (p : ℝ) {R : ℝ} (hR : 0 < R) :
    HasGaussBound (twoTempMixture p R) := by
  rw [show twoTempMixture p R = fun v ↦ (1 - p) * isotropicGaussianPDF 1 v +
      p * isotropicGaussianPDF R v from funext (twoTempMixture_apply p R)]
  exact hasGaussBound_add (hasGaussBound_const_mul _ (hasGaussBound_isotropicGaussianPDF one_pos))
    (hasGaussBound_const_mul _ (hasGaussBound_isotropicGaussianPDF hR))
/-- Equation `\eqref{eq:Q-A}`: $Q(f_R, f_R) = 2p(1 - p) A_R$ for $R > 0$. -/
theorem kacCollision_twoTempMixture (p : ℝ) {R : ℝ} (hR : 0 < R) (v : ℝ) :
    kacCollision (twoTempMixture p R) (twoTempMixture p R) v =
      2 * p * (1 - p) * collisionProfile R v := by
  have hg := hasGaussBound_twoTempMixture p hR
  obtain ⟨hvs, hth⟩ := hasGaussBound_kacIntegrable hg hg v
  rw [kacCollision_eq_kacGain_sub (integrable_twoTempMixture p R) (fun θ _ ↦ hvs θ) hth,
    integral_twoTempMixture p R hR, mul_one]
  set f₁ : ℝ → ℝ := fun x ↦ (1 - p) * isotropicGaussianPDF 1 x
  set f₂ : ℝ → ℝ := fun x ↦ p * isotropicGaussianPDF R x
  have hc1 := hasGaussBound_const_mul (1 - p) (hasGaussBound_isotropicGaussianPDF one_pos)
  have hcR := hasGaussBound_const_mul p (hasGaussBound_isotropicGaussianPDF hR)
  rw [show twoTempMixture p R = fun x ↦ f₁ x + f₂ x from funext (twoTempMixture_apply p R),
    kacGain_add_left hc1 hcR (hasGaussBound_add hc1 hcR) v,
    kacGain_add_right hc1 hc1 hcR v, kacGain_add_right hcR hc1 hcR v]
  dsimp only [f₁, f₂]
  simp only [kacGain_const_mul_left, kacGain_const_mul_right,
    kacGain_isotropicGaussianPDF_self one_pos, kacGain_isotropicGaussianPDF_self hR,
    ← avgGaussian_eq_kacGain hR, ← avgGaussian_eq_kacGain_comm hR]
  rw [collisionProfile_apply]; ring

/-! ### 3. Angular constant `sinNegHalfAvg`, Gaussian $L^2$ ratio, and Lemma 3.1 -/

/-- Angular constant $K = \langle |\sin \theta|^{-1/2} \rangle_\theta$. -/
def sinNegHalfAvg : ℝ := angularAvg fun θ ↦ |Real.sin θ| ^ (-(1 / 2 : ℝ))
theorem sinNegHalfAvg_def :
    sinNegHalfAvg = angularAvg fun θ ↦ |Real.sin θ| ^ (-(1 / 2 : ℝ)) := by rw [sinNegHalfAvg]
private theorem intervalIntegrable_abs_sin_rpow_neg_half_quarter :
    IntervalIntegrable (fun θ : ℝ ↦ |Real.sin θ| ^ (-(1 / 2 : ℝ))) volume 0 (π / 2) := by
  have hg_meas : AEStronglyMeasurable (fun θ : ℝ ↦ |Real.sin θ| ^ (-(1 / 2 : ℝ))) volume :=
    (Real.continuous_sin.abs.measurable.pow_const (-(1 / 2 : ℝ))).aestronglyMeasurable
  have h_rpow : IntervalIntegrable
      (fun θ : ℝ ↦ (2 / π) ^ (-(1 / 2 : ℝ)) * θ ^ (-(1 / 2 : ℝ))) volume 0 (π / 2) :=
    (intervalIntegral.intervalIntegrable_rpow' (by norm_num : (-1 : ℝ) < -(1 / 2 : ℝ))).const_mul _
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by positivity : (0 : ℝ) ≤ π / 2)] at h_rpow ⊢
  refine h_rpow.mono' hg_meas.restrict ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with θ ⟨hθ0, hθpi⟩
  have hsin_low := Real.mul_le_sin hθ0.le hθpi
  have h2pi_pos : 0 < 2 / π * θ := mul_pos (div_pos two_pos Real.pi_pos) hθ0
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
  exact (Real.rpow_le_rpow_of_nonpos h2pi_pos (hsin_low.trans (le_abs_self _))
    (by norm_num)).trans_eq (Real.mul_rpow (by positivity) hθ0.le)
/-- Interval integrability of $|\sin\theta|^{-1/2}$ on $[0, 2\pi]$. -/
theorem intervalIntegrable_abs_sin_rpow_neg_half :
    IntervalIntegrable (fun θ : ℝ ↦ |Real.sin θ| ^ (-(1 / 2 : ℝ))) volume 0 (2 * π) := by
  have hq := intervalIntegrable_abs_sin_rpow_neg_half_quarter
  have hs : IntervalIntegrable (fun θ : ℝ ↦ |Real.sin θ| ^ (-(1 / 2 : ℝ))) volume (π / 2) π := by
    have hc := (hq.comp_sub_left π).symm
    simp only [sub_zero, show π - π / 2 = π / 2 by ring] at hc
    exact hc.congr_ae (ae_of_all _ fun θ ↦ by simp [Real.sin_pi_sub])
  have hh := hq.trans hs
  have hs2 : IntervalIntegrable (fun θ : ℝ ↦ |Real.sin θ| ^ (-(1 / 2 : ℝ))) volume π (2 * π) := by
    have hc := hh.comp_sub_right π; rw [zero_add, show π + π = 2 * π by ring] at hc
    exact hc.congr_ae (ae_of_all _ fun θ ↦ by
      dsimp only [Function.comp_apply]
      rw [show θ - π = -(π - θ) by ring, Real.sin_neg, abs_neg, Real.sin_pi_sub])
  exact hh.trans hs2
/-- Nonnegativity of $K = \langle |\sin\theta|^{-1/2} \rangle_\theta$. -/
theorem sinNegHalfAvg_nonneg : 0 ≤ sinNegHalfAvg := by
  rw [sinNegHalfAvg_def]; exact angularAvg_nonneg fun θ _ ↦ Real.rpow_nonneg (abs_nonneg _) _
/-- Strict positivity $0 < K$ of $K = \langle |\sin\theta|^{-1/2} \rangle_\theta$. -/
theorem sinNegHalfAvg_pos : 0 < sinNegHalfAvg := by
  rw [sinNegHalfAvg_def, angularAvg_apply]; refine mul_pos (by positivity) ?_
  have hint := intervalIntegrable_abs_sin_rpow_neg_half
  have hsub (a b : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 2 * π) :
      IntervalIntegrable (fun θ : ℝ ↦ |Real.sin θ| ^ (-(1 / 2 : ℝ))) volume a b :=
    hint.mono_set (by
      rw [uIcc_of_le hab, uIcc_of_le (by positivity : (0 : ℝ) ≤ 2 * π)]
      exact Icc_subset_Icc ha hb)
  have h1 := hsub 0 (π / 4) le_rfl (by positivity) (by linarith [Real.pi_pos])
  have h2 := hsub (π / 4) (3 * π / 4) (by positivity) (by linarith [Real.pi_pos])
    (by linarith [Real.pi_pos])
  have h3 := hsub (3 * π / 4) (2 * π) (by positivity) (by linarith [Real.pi_pos]) le_rfl
  rw [← intervalIntegral.integral_add_adjacent_intervals (h1.trans h2) h3,
    ← intervalIntegral.integral_add_adjacent_intervals h1 h2]
  have hnn {a b : ℝ} (hab : a ≤ b) :
      0 ≤ ∫ θ in a..b, |Real.sin θ| ^ (-(1 / 2 : ℝ)) :=
    intervalIntegral.integral_nonneg hab fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _
  have hn1 := hnn (by positivity : (0 : ℝ) ≤ π / 4)
  have hn3 := hnn (by linarith [Real.pi_pos] : 3 * π / 4 ≤ 2 * π)
  have hmid : π / 2 ≤ ∫ θ in (π / 4)..(3 * π / 4), |Real.sin θ| ^ (-(1 / 2 : ℝ)) := by
    have hle := intervalIntegral.integral_mono_on (by linarith [Real.pi_pos] : π / 4 ≤ 3 * π / 4)
      (intervalIntegrable_const (c := (1 : ℝ))) h2 fun θ hθ ↦ by
        have hs0 : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi
          (by linarith [hθ.1, Real.pi_pos]) (by linarith [hθ.2, Real.pi_pos])
        simpa only [Real.one_rpow] using Real.rpow_le_rpow_of_nonpos
          (abs_pos.mpr hs0.ne') (Real.abs_sin_le_one θ) (by norm_num : -(1 / 2 : ℝ) ≤ 0)
    simp only [intervalIntegral.integral_const, smul_eq_mul, mul_one] at hle; linarith
  linarith [Real.pi_pos]
/-- Interval integrability of $|\cos\theta|^{-1/2}$ on $[0, 2\pi]$. -/
theorem intervalIntegrable_abs_cos_rpow_neg_half :
    IntervalIntegrable (fun θ : ℝ ↦ |Real.cos θ| ^ (-(1 / 2 : ℝ))) volume 0 (2 * π) := by
  have h1 : IntervalIntegrable (fun θ : ℝ ↦ |Real.sin θ| ^ (-(1 / 2 : ℝ))) volume (π / 2) (2 * π) :=
    intervalIntegrable_abs_sin_rpow_neg_half.mono_set (by
      rw [uIcc_of_le (by linarith [Real.pi_pos] : π / 2 ≤ 2 * π),
        uIcc_of_le (by positivity : (0 : ℝ) ≤ 2 * π)]
      exact Icc_subset_Icc (by positivity) le_rfl)
  have h2 : IntervalIntegrable (fun θ : ℝ ↦ |Real.sin θ| ^ (-(1 / 2 : ℝ)))
      volume (2 * π) (2 * π + π / 2) := by
    have hc := intervalIntegrable_abs_sin_rpow_neg_half_quarter.comp_sub_right (2 * π)
    rw [zero_add, add_comm (π / 2) (2 * π)] at hc
    exact hc.congr_ae (ae_of_all _ fun θ ↦ by simp [Real.sin_sub_two_pi])
  have hcomp := (h1.trans h2).comp_add_right (π / 2)
  rw [sub_self, add_sub_cancel_right] at hcomp
  exact hcomp.congr_ae (ae_of_all _ fun θ ↦ by simp [Real.sin_add_pi_div_two])
/-- Shift symmetry $\langle |\cos\theta|^{-1/2} \rangle_\theta = K$. -/
theorem angularAvg_abs_cos_rpow_neg_half :
    angularAvg (fun θ ↦ |Real.cos θ| ^ (-(1 / 2 : ℝ))) = sinNegHalfAvg := by
  have hper : Function.Periodic (fun θ : ℝ ↦ |Real.sin θ| ^ (-(1 / 2 : ℝ))) (2 * π) :=
    fun θ ↦ by simp only [Real.sin_add_two_pi]
  rw [sinNegHalfAvg_def, ← angularAvg_add_right hper (π / 2)]
  simp only [Real.sin_add_pi_div_two]
private theorem gaussianPDF_sq_div_eq {T R : ℝ} (hT : 0 < T) (hR : 0 < R) (v : ℝ) :
    isotropicGaussianPDF T v ^ 2 / isotropicGaussianPDF R v =
      (Real.sqrt (2 * π * R) / (2 * π * T)) * Real.exp (-((2 * R - T) / (2 * T * R)) * v ^ 2) := by
  rw [isotropicGaussianPDF_real_apply hT, isotropicGaussianPDF_real_apply hR, mul_pow, inv_pow,
    Real.sq_sqrt (by positivity), sq, ← Real.exp_add]
  have hpre : (2 * π * T)⁻¹ / (Real.sqrt (2 * π * R))⁻¹ = Real.sqrt (2 * π * R) / (2 * π * T) := by
    rw [inv_div_inv, div_eq_mul_inv]
  have hexp : -v ^ 2 / (2 * T) + -v ^ 2 / (2 * T) - -v ^ 2 / (2 * R) =
      -((2 * R - T) / (2 * T * R)) * v ^ 2 := by field_simp [hT.ne', hR.ne']; ring
  rw [mul_div_mul_comm, hpre, ← Real.exp_sub, hexp]
/-- Integrability of $M_T^2 / M_R$ when $0 < T < 2R$. -/
theorem integrable_isotropicGaussianPDF_sq_div {T R : ℝ} (hT : 0 < T) (hR : 0 < R)
    (hTR : T < 2 * R) : Integrable (fun v : ℝ ↦
      InformationTheory.isotropicGaussianPDF T v ^ 2 /
        InformationTheory.isotropicGaussianPDF R v) volume := by
  simp_rw [gaussianPDF_sq_div_eq hT hR]
  exact (integrable_exp_neg_mul_sq (div_pos (sub_pos.mpr hTR) (by positivity))).const_mul _
/-- Closed-form Gaussian ratio integral $\int M_T^2 / M_R\,dv = R / \sqrt{T(2R - T)}$. -/
theorem integral_isotropicGaussianPDF_sq_div {T R : ℝ} (hT : 0 < T) (hR : 0 < R)
    (hTR : T < 2 * R) : ∫ v : ℝ, InformationTheory.isotropicGaussianPDF T v ^ 2 /
      InformationTheory.isotropicGaussianPDF R v = R / Real.sqrt (T * (2 * R - T)) := by
  simp_rw [gaussianPDF_sq_div_eq hT hR]; rw [integral_const_mul, integral_gaussian]
  refine (sq_eq_sq₀ (by positivity) (by positivity)).mp ?_
  have hc : 0 < 2 * R - T := sub_pos.mpr hTR
  simp only [mul_pow, div_pow, Real.sq_sqrt (by positivity : 0 ≤ 2 * π * R),
    Real.sq_sqrt (by positivity : 0 ≤ π / ((2 * R - T) / (2 * T * R))),
    Real.sq_sqrt (by positivity : 0 ≤ T * (2 * R - T))]
  field_simp [Real.pi_ne_zero, hT.ne', hR.ne', hc.ne']
/-- Gaussian ratio bound $\int M_T^2 / M_R\,dv \le \sqrt{R/T}$ for $0 < T \le R$. -/
theorem integral_isotropicGaussianPDF_sq_div_le {T R : ℝ} (hT : 0 < T) (hTR : T ≤ R) :
    ∫ v : ℝ, InformationTheory.isotropicGaussianPDF T v ^ 2 /
      InformationTheory.isotropicGaussianPDF R v ≤ Real.sqrt (R / T) := by
  have hR : 0 < R := hT.trans_le hTR
  rw [integral_isotropicGaussianPDF_sq_div hT hR (by linarith)]
  refine (div_le_div_of_nonneg_left hR.le (Real.sqrt_pos.mpr (mul_pos hT hR))
    (Real.sqrt_le_sqrt (show T * R ≤ T * (2 * R - T) by nlinarith))).trans_eq ?_
  refine (sq_eq_sq₀ (by positivity) (by positivity)).mp ?_
  simp only [div_pow, Real.sq_sqrt (by positivity : 0 ≤ T * R),
    Real.sq_sqrt (by positivity : 0 ≤ R / T)]
  field_simp [hT.ne', hR.ne']
private theorem integral_mul_le_sqrt_mul_sqrt {f g : ℝ → ℝ}
    (hfm : AEStronglyMeasurable f volume) (hgm : AEStronglyMeasurable g volume)
    (hf2 : Integrable (fun v ↦ f v ^ 2) volume) (hg2 : Integrable (fun v ↦ g v ^ 2) volume) :
    Integrable (fun v ↦ f v * g v) volume ∧
      ∫ v : ℝ, f v * g v ≤ Real.sqrt (∫ v : ℝ, f v ^ 2) * Real.sqrt (∫ v : ℝ, g v ^ 2) := by
  set A := ∫ v : ℝ, f v ^ 2; set B := ∫ v : ℝ, g v ^ 2
  have hA : 0 ≤ A := integral_nonneg fun _ ↦ sq_nonneg _
  have hB : 0 ≤ B := integral_nonneg fun _ ↦ sq_nonneg _
  have hfg_int : Integrable (fun v ↦ f v * g v) volume :=
    ((hf2.add hg2).div_const 2).mono' (hfm.mul hgm) (ae_of_all _ fun v ↦ by
      rw [Real.norm_eq_abs, abs_mul]; dsimp only [Pi.add_apply]
      nlinarith [sq_nonneg (|f v| - |g v|), sq_abs (f v), sq_abs (g v)])
  refine ⟨hfg_int, ?_⟩
  rcases hA.eq_or_lt with hA0 | hApos
  · have hfg0 : (fun v ↦ f v * g v) =ᵐ[volume] fun _ ↦ (0 : ℝ) :=
      ((integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ fun _ ↦ sq_nonneg _) hf2).mp hA0.symm).mono
        fun v hv ↦ by simp only [Pi.zero_apply, sq_eq_zero_iff] at hv; dsimp only; rw [hv, zero_mul]
    rw [integral_congr_ae hfg0, integral_zero, ← hA0, Real.sqrt_zero, zero_mul]
  rcases hB.eq_or_lt with hB0 | hBpos
  · have hfg0 : (fun v ↦ f v * g v) =ᵐ[volume] fun _ ↦ (0 : ℝ) :=
      ((integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ fun _ ↦ sq_nonneg _) hg2).mp hB0.symm).mono
        fun v hv ↦ by simp only [Pi.zero_apply, sq_eq_zero_iff] at hv; dsimp only; rw [hv, mul_zero]
    rw [integral_congr_ae hfg0, integral_zero, ← hB0, Real.sqrt_zero, mul_zero]
  have hA' : Real.sqrt A ^ 2 = A := Real.sq_sqrt hA
  have hB' : Real.sqrt B ^ 2 = B := Real.sq_sqrt hB
  have hint := integral_mono (hfg_int.const_mul (2 * Real.sqrt A * Real.sqrt B))
    ((hf2.const_mul B).add (hg2.const_mul A)) fun v ↦ by
      dsimp only [Pi.add_apply]
      have hs := sq_nonneg (Real.sqrt B * f v - Real.sqrt A * g v); nlinarith
  simp only [Pi.add_apply] at hint
  rw [integral_const_mul, integral_add (hf2.const_mul B) (hg2.const_mul A), integral_const_mul,
    integral_const_mul, ← le_div_iff₀' (by positivity : 0 < 2 * Real.sqrt A * Real.sqrt B)] at hint
  refine hint.trans_eq ?_
  change (B * A + A * B) / (2 * Real.sqrt A * Real.sqrt B) = Real.sqrt A * Real.sqrt B
  have hsA : Real.sqrt A ≠ 0 := (Real.sqrt_pos.mpr hApos).ne'
  have hsB : Real.sqrt B ≠ 0 := (Real.sqrt_pos.mpr hBpos).ne'
  field_simp [hsA, hsB]; rw [hA', hB']; ring
/-- Integrability of $G_R^2 / M_R$ on $\mathbb{R}$ for $R \ge 1$. -/
theorem integrable_avgGaussian_sq_div_gaussian {R : ℝ} (hR : 1 ≤ R) :
    Integrable
      (fun v : ℝ ↦ avgGaussian R v ^ 2 / InformationTheory.isotropicGaussianPDF R v) volume := by
  have hR0 : 0 < R := zero_lt_one.trans_le hR
  have hpt (v : ℝ) :
      |avgGaussian R v ^ 2 / isotropicGaussianPDF R v| ≤ R * isotropicGaussianPDF R v := by
    have hMpos := isotropicGaussianPDF_pos hR0 v
    have hG_bd : avgGaussian R v ≤ Real.sqrt R * isotropicGaussianPDF R v := by
      simpa only [max_eq_right hR, min_eq_left hR, div_one] using avgGaussian_le_gaussian hR0 v
    rw [abs_of_nonneg (div_nonneg (sq_nonneg _) hMpos.le), div_le_iff₀ hMpos]
    exact (sq_le_sq'
      (by linarith [avgGaussian_nonneg R v, mul_nonneg (Real.sqrt_nonneg R) hMpos.le])
      hG_bd).trans_eq (by rw [mul_pow, Real.sq_sqrt hR0.le]; ring)
  exact ((integrable_isotropicGaussianPDF R).const_mul R).mono'
    ((((continuous_avgGaussian hR0).pow 2).div (contDiff_isotropicGaussianPDF R (k := 0)).continuous
      fun v ↦ (isotropicGaussianPDF_pos hR0 v).ne').aestronglyMeasurable) (ae_of_all _ hpt)

/-- Uniform $L^2(1/M_R)$ bound `\eqref{eq:gain-L2}`:
$\int_{\mathbb{R}} G_R^2 / M_R\,dv \le K^2$ for $R \ge 1$. -/
theorem integral_avgGaussian_sq_div_gaussian {R : ℝ} (hR : 1 ≤ R) :
    ∫ v : ℝ, avgGaussian R v ^ 2 / InformationTheory.isotropicGaussianPDF R v ≤
      sinNegHalfAvg ^ 2 := by
  have hR0 : 0 < R := zero_lt_one.trans_le hR; have : IsFiniteMeasure μθ := finite_μθ
  let H : (ℝ × ℝ) × ℝ → ℝ := fun z ↦
    isotropicGaussianPDF (tempProfile R z.1.1) z.2 *
      isotropicGaussianPDF (tempProfile R z.1.2) z.2 / isotropicGaussianPDF R z.2
  have hT_pos := tempProfile_pos hR0
  have hH_cont : Continuous H := by
    have hc1 := continuous_isotropicGaussianPDF_comp (continuous_tempProfile R) hT_pos
    have hc2 := (contDiff_isotropicGaussianPDF (E := ℝ) R (k := 0)).continuous
    exact ((hc1.comp ((continuous_fst.comp continuous_fst).prodMk continuous_snd)).mul
      (hc1.comp ((continuous_snd.comp continuous_fst).prodMk continuous_snd))).div
      (hc2.comp continuous_snd) fun z ↦ (isotropicGaussianPDF_pos hR0 z.2).ne'
  have hH_bd (z : (ℝ × ℝ) × ℝ) : |H z| ≤ R * isotropicGaussianPDF R z.2 := by
    have hMpos := isotropicGaussianPDF_pos hR0 z.2
    have hbd (θ : ℝ) :
        isotropicGaussianPDF (tempProfile R θ) z.2 ≤ Real.sqrt R * isotropicGaussianPDF R z.2 := by
      simpa only [div_one] using gaussianPDF_le_mul_of_le one_pos
        (one_le_tempProfile hR θ) (tempProfile_le hR θ) z.2
    rw [abs_of_nonneg (div_nonneg (mul_nonneg (isotropicGaussianPDF_nonneg _ _)
      (isotropicGaussianPDF_nonneg _ _)) hMpos.le), div_le_iff₀ hMpos]
    exact (mul_le_mul (hbd z.1.1) (hbd z.1.2) (isotropicGaussianPDF_nonneg _ _)
      (by positivity)).trans_eq (by rw [mul_mul_mul_comm, ← sq, Real.sq_sqrt hR0.le]; ring)
  have hH_int : Integrable H ((μθ.prod μθ).prod volume) :=
    (((integrable_isotropicGaussianPDF R).const_mul R).comp_snd (μθ.prod μθ)).mono'
      hH_cont.aestronglyMeasurable (ae_of_all _ hH_bd)
  have hrew (v : ℝ) : avgGaussian R v ^ 2 / isotropicGaussianPDF R v =
      (2 * π)⁻¹ * (2 * π)⁻¹ * ∫ p : ℝ × ℝ, H (p, v) ∂(μθ.prod μθ) := by
    have hG1 : avgGaussian R v =
        (2 * π)⁻¹ * ∫ θ : ℝ, isotropicGaussianPDF (tempProfile R θ) v ∂μθ := by
      rw [avgGaussian_apply, angularAvg_apply,
        intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 2 * π)]
    have hmul := (integral_prod_mul (μ := μθ) (ν := μθ)
      (fun θ ↦ isotropicGaussianPDF (tempProfile R θ) v)
      (fun ϑ ↦ isotropicGaussianPDF (tempProfile R ϑ) v)).symm
    rw [hG1, sq, show ((2 * π)⁻¹ * ∫ θ : ℝ, isotropicGaussianPDF (tempProfile R θ) v ∂μθ) *
          ((2 * π)⁻¹ * ∫ ϑ : ℝ, isotropicGaussianPDF (tempProfile R ϑ) v ∂μθ) /
          isotropicGaussianPDF R v =
        (2 * π)⁻¹ * (2 * π)⁻¹ * ((isotropicGaussianPDF R v)⁻¹ *
          ((∫ θ : ℝ, isotropicGaussianPDF (tempProfile R θ) v ∂μθ) *
            (∫ ϑ : ℝ, isotropicGaussianPDF (tempProfile R ϑ) v ∂μθ))) by ring,
      hmul, ← integral_const_mul]
    congr 2; ext p; dsimp only [H]; rw [div_eq_inv_mul]
  simp_rw [hrew]; rw [integral_const_mul, ← integral_integral_swap hH_int]
  have hinner (p : ℝ × ℝ) (hs1 : Real.sin p.1 ≠ 0) (hs2 : Real.sin p.2 ≠ 0) :
      ∫ v : ℝ, H (p, v) ≤ |Real.sin p.1| ^ (-(1 / 2 : ℝ)) * |Real.sin p.2| ^ (-(1 / 2 : ℝ)) := by
    let f (θ v : ℝ) :=
      isotropicGaussianPDF (tempProfile R θ) v / Real.sqrt (isotropicGaussianPDF R v)
    have hf_prod (v : ℝ) : H (p, v) = f p.1 v * f p.2 v := by
      dsimp only [H, f]; rw [div_mul_div_comm, Real.mul_self_sqrt (isotropicGaussianPDF_nonneg R v)]
    have hf_sq (θ v : ℝ) : f θ v ^ 2 =
        isotropicGaussianPDF (tempProfile R θ) v ^ 2 / isotropicGaussianPDF R v := by
      dsimp only [f]; rw [div_pow, Real.sq_sqrt (isotropicGaussianPDF_nonneg R v)]
    have hc_meas (θ : ℝ) : AEStronglyMeasurable (f θ) volume :=
      (((contDiff_isotropicGaussianPDF (tempProfile R θ) (k := 0)).continuous).div
        ((contDiff_isotropicGaussianPDF R (k := 0)).continuous.sqrt)
        fun v ↦ (Real.sqrt_pos.mpr (isotropicGaussianPDF_pos hR0 v)).ne').aestronglyMeasurable
    have hint (θ : ℝ) : Integrable (fun v ↦ f θ v ^ 2) volume := by
      simpa only [hf_sq] using
        integrable_isotropicGaussianPDF_sq_div (hT_pos θ) hR0 (by linarith [tempProfile_le hR θ])
    have hroot (θ : ℝ) (hs : Real.sin θ ≠ 0) :
        Real.sqrt (∫ v : ℝ, f θ v ^ 2) ≤ |Real.sin θ| ^ (-(1 / 2 : ℝ)) := by
      simp_rw [hf_sq]
      have h2 : R / tempProfile R θ ≤ (|Real.sin θ| ^ 2)⁻¹ := by
        rw [sq_abs, le_inv_comm₀ (div_pos hR0 (hT_pos θ)) (sq_pos_iff.mpr hs), inv_div,
          le_div_iff₀ hR0]
        simpa only [mul_comm] using mul_sin_sq_le_tempProfile R θ
      have h3 : Real.sqrt (R / tempProfile R θ) ≤ (|Real.sin θ|)⁻¹ :=
        (Real.sqrt_le_sqrt h2).trans_eq (by rw [Real.sqrt_inv, Real.sqrt_sq (abs_nonneg _)])
      exact (Real.sqrt_le_sqrt (integral_isotropicGaussianPDF_sq_div_le (hT_pos θ)
        (tempProfile_le hR θ))).trans ((Real.sqrt_le_sqrt h3).trans_eq
          (by rw [Real.sqrt_inv, Real.sqrt_eq_rpow, ← Real.rpow_neg (abs_nonneg _)]))
    simp_rw [hf_prod]
    exact (integral_mul_le_sqrt_mul_sqrt (hc_meas p.1) (hc_meas p.2) (hint p.1)
      (hint p.2)).2.trans (mul_le_mul (hroot p.1 hs1) (hroot p.2 hs2) (Real.sqrt_nonneg _)
        (Real.rpow_nonneg (abs_nonneg _) _))
  have hae_sin : ∀ᵐ θ ∂μθ, Real.sin θ ≠ 0 := by
    refine ae_restrict_of_ae ?_; rw [ae_iff]; simp_rw [not_not]
    rw [show {θ : ℝ | Real.sin θ = 0} = Set.range (fun k : ℤ ↦ (k : ℝ) * π) from
      Set.ext fun θ ↦ by simp [Real.sin_eq_zero_iff]]
    exact (Set.countable_range _).measure_zero volume
  have hae_prod : ∀ᵐ p : ℝ × ℝ ∂(μθ.prod μθ), Real.sin p.1 ≠ 0 ∧ Real.sin p.2 ≠ 0 :=
    (Measure.quasiMeasurePreserving_fst.ae hae_sin).and
      (Measure.quasiMeasurePreserving_snd.ae hae_sin)
  have hsin_int : Integrable (fun θ : ℝ ↦ |Real.sin θ| ^ (-(1 / 2 : ℝ))) μθ :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le (by positivity : (0 : ℝ) ≤ 2 * π)).mp
      intervalIntegrable_abs_sin_rpow_neg_half
  have hmono := integral_mono_ae hH_int.integral_prod_left (hsin_int.mul_prod hsin_int)
    (hae_prod.mono fun p ⟨hs1, hs2⟩ ↦ hinner p hs1 hs2)
  refine (mul_le_mul_of_nonneg_left hmono (by positivity)).trans_eq ?_
  rw [integral_prod_mul (μ := μθ) (ν := μθ) (fun θ ↦ |Real.sin θ| ^ (-(1 / 2 : ℝ)))
    (fun θ ↦ |Real.sin θ| ^ (-(1 / 2 : ℝ))), sinNegHalfAvg_def, angularAvg_apply,
    intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 2 * π), sq]; ring

/-- **Lemma 3.1** (`lem:quadratic`, `\eqref{eq:quadratic-bound}`): uniform $L^2(1/f_R)$
bound $\int_{\mathbb{R}} \frac{A_R^2}{f_R}\,dv \le C_p$ for $R \ge 1$. -/
theorem quadratic_collisionProfile_bound {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ R : ℝ, 1 ≤ R →
      Integrable (fun v : ℝ ↦ collisionProfile R v ^ 2 / twoTempMixture p R v) volume ∧
        ∫ v : ℝ, collisionProfile R v ^ 2 / twoTempMixture p R v ≤ C := by
  refine ⟨3 * (sinNegHalfAvg ^ 2 / p + (4 * (1 - p))⁻¹ + (4 * p)⁻¹), by positivity, fun R hR ↦ ?_⟩
  have hR0 : 0 < R := zero_lt_one.trans_le hR; have hp1_sub : 0 < 1 - p := sub_pos.mpr hp1
  let B₁ (v : ℝ) := p⁻¹ * (avgGaussian R v ^ 2 / isotropicGaussianPDF R v)
  let B₂ (v : ℝ) := (4 * (1 - p))⁻¹ * isotropicGaussianPDF 1 v
  let B₃ (v : ℝ) := (4 * p)⁻¹ * isotropicGaussianPDF R v
  let B : ℝ → ℝ := fun v ↦ 3 * (B₁ v + (B₂ v + B₃ v))
  have hB₁ : Integrable B₁ volume := (integrable_avgGaussian_sq_div_gaussian hR).const_mul _
  have hB₂ : Integrable B₂ volume := (integrable_isotropicGaussianPDF 1).const_mul _
  have hB₃ : Integrable B₃ volume := (integrable_isotropicGaussianPDF R).const_mul _
  have hB23 : Integrable (fun v ↦ B₂ v + B₃ v) volume := hB₂.add hB₃
  have hB_int : Integrable B volume := (hB₁.add hB23).const_mul 3
  have hpt (v : ℝ) : |collisionProfile R v ^ 2 / twoTempMixture p R v| ≤ B v := by
    have hfpos := twoTempMixture_pos hp0 hp1 hR0 v
    have hM1pos := isotropicGaussianPDF_pos one_pos v; have hMRpos := isotropicGaussianPDF_pos hR0 v
    have hf1 : (1 - p) * isotropicGaussianPDF 1 v ≤ twoTempMixture p R v := by
      rw [twoTempMixture_apply]; linarith [mul_nonneg hp0.le hMRpos.le]
    have hfR : p * isotropicGaussianPDF R v ≤ twoTempMixture p R v := by
      rw [twoTempMixture_apply]; linarith [mul_nonneg hp1_sub.le hM1pos.le]
    have hsq : collisionProfile R v ^ 2 ≤ 3 * (avgGaussian R v ^ 2 +
        (1 / 4 : ℝ) * isotropicGaussianPDF 1 v ^ 2 +
          (1 / 4 : ℝ) * isotropicGaussianPDF R v ^ 2) := by
      rw [collisionProfile_apply]
      nlinarith [sq_nonneg (avgGaussian R v + (1 / 2 : ℝ) * isotropicGaussianPDF 1 v),
        sq_nonneg (avgGaussian R v + (1 / 2 : ℝ) * isotropicGaussianPDF R v),
        sq_nonneg ((1 / 2 : ℝ) * isotropicGaussianPDF 1 v - (1 / 2 : ℝ) * isotropicGaussianPDF R v)]
    have h1 : avgGaussian R v ^ 2 / twoTempMixture p R v ≤ B₁ v :=
      (div_le_iff₀ hfpos).mpr ((le_of_eq (by dsimp only [B₁]; field_simp [hp0.ne', hMRpos.ne'])
        ).trans (mul_le_mul_of_nonneg_left hfR (by positivity)))
    have h2 : (1 / 4 : ℝ) * isotropicGaussianPDF 1 v ^ 2 / twoTempMixture p R v ≤ B₂ v :=
      (div_le_iff₀ hfpos).mpr ((le_of_eq (by dsimp only [B₂]; field_simp [hp1_sub.ne'])
        ).trans (mul_le_mul_of_nonneg_left hf1 (by positivity)))
    have h3 : (1 / 4 : ℝ) * isotropicGaussianPDF R v ^ 2 / twoTempMixture p R v ≤ B₃ v :=
      (div_le_iff₀ hfpos).mpr ((le_of_eq (by dsimp only [B₃]; field_simp [hp0.ne'])
        ).trans (mul_le_mul_of_nonneg_left hfR (by positivity)))
    rw [abs_of_nonneg (div_nonneg (sq_nonneg _) hfpos.le)]
    refine (div_le_div_of_nonneg_right hsq hfpos.le).trans ?_
    rw [show 3 * (avgGaussian R v ^ 2 + (1 / 4 : ℝ) * isotropicGaussianPDF 1 v ^ 2 +
        (1 / 4 : ℝ) * isotropicGaussianPDF R v ^ 2) / twoTempMixture p R v =
      3 * (avgGaussian R v ^ 2 / twoTempMixture p R v +
        (1 / 4 : ℝ) * isotropicGaussianPDF 1 v ^ 2 / twoTempMixture p R v +
        (1 / 4 : ℝ) * isotropicGaussianPDF R v ^ 2 / twoTempMixture p R v) by ring]
    dsimp only [B]; linarith
  have hm : AEStronglyMeasurable
      (fun v : ℝ ↦ collisionProfile R v ^ 2 / twoTempMixture p R v) volume :=
    (((continuous_collisionProfile hR0).pow 2).div (contDiff_twoTempMixture p R (k := 0)).continuous
      fun v ↦ (twoTempMixture_pos hp0 hp1 hR0 v).ne').aestronglyMeasurable
  have hLHS_int := hB_int.mono' hm (ae_of_all _ hpt)
  refine ⟨hLHS_int, (integral_mono hLHS_int hB_int fun v ↦ (abs_le.mp (hpt v)).2).trans ?_⟩
  have hB_eq : ∫ v : ℝ, B v =
      3 * ((∫ v : ℝ, avgGaussian R v ^ 2 / isotropicGaussianPDF R v) / p +
        (4 * (1 - p))⁻¹ + (4 * p)⁻¹) := by
    dsimp only [B]
    rw [integral_const_mul, integral_add hB₁ hB23, integral_add hB₂ hB₃]
    dsimp only [B₁, B₂, B₃]
    rw [integral_const_mul, integral_const_mul, integral_const_mul,
      integral_isotropicGaussianPDF (E := ℝ) one_pos, integral_isotropicGaussianPDF (E := ℝ) hR0,
      mul_one, mul_one, ← div_eq_inv_mul]; ring
  rw [hB_eq]
  have hdiv := div_le_div_of_nonneg_right (integral_avgGaussian_sq_div_gaussian hR) hp0.le
  linarith

end Papers.arxiv_2609_06290
