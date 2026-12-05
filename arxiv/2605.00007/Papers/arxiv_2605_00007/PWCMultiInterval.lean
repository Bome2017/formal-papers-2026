module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Chertkov, "Mean-Field Path-Integral
   Diffusion: From Samples to Interacting Agents", arXiv:2605.00007 (v1),
   https://arxiv.org/abs/2605.00007. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Papers.arxiv_2605_00007.Defs
public import Papers.arxiv_2605_00007.MarginalDensity
public import Papers.arxiv_2605_00007.MixtureToMixture
public import Papers.arxiv_2605_00007.PWCProtocol
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import TauCeti.Analysis.SpecialFunctions.Hyperbolic

/-!
# Multi-Interval PWC Stitching and Chapman-Kolmogorov Preservation

Building on `PWCGrid` and `pwcGuidance` from `Papers.arxiv_2605_00007.Defs`, this module
formalizes unique forward Riccati phase matching, single-interval and multi-interval backward
Chapman-Kolmogorov compatibility preservation, and a concrete 2-interval Gaussian-mixture
transport witness.

## Main declarations

* `Papers.arxiv_2605_00007.pwcAPlusPhase` and
  `Papers.arxiv_2605_00007.exists_unique_pwcAPlus_phase`: unique forward Riccati phase
  $\varphi > 0$ matching $a^{(+)}(t_0) = a_0$ for $a_0 > \sqrt{\beta}$ (`SI:eq:a-plus-pwc`).
* `Papers.arxiv_2605_00007.pwc_chapman_kolmogorov_interval`,
  `Papers.arxiv_2605_00007.pwc_chapman_kolmogorov_initial_interval`, and
  `Papers.arxiv_2605_00007.pwc_chapman_kolmogorov_terminal_interval`: preservation of
  $K_t > 0$, $b_t^{(-)} \neq 0$, and the three Chapman-Kolmogorov compatibility identities
  across arbitrary PWC intervals (`SI:quad:closedforms`, `SI:quad:nonzero-IC`).
* `Papers.arxiv_2605_00007.pwc_two_interval_chapman_kolmogorov_witness`: 2-interval PWC
  protocol witness with jumping $\beta$ and $\nu$, phase matching, backward stitching across
  $t_1 = 1/2$, and exact $J \times K$ Gaussian-mixture closure.

## Source correspondence

* `mf_arXiv02_23_26.tex`, lines 1506-1586 and 1627-1678 (`\label{SI:quad:closedforms}`,
  `\label{SI:eq:a-plus-pwc}`, `\label{SI:quad:nonzero-IC}`) in `arXiv:2605.00007` (v1),
  building on `PWCGrid` and `pwcGuidance` (`\label{SI:quad:pwc}`, `\label{SI:eq:nu-pwc-explicit}`,
  lines 1422-1461) in `Papers.arxiv_2605_00007.Defs`.

## Formalization notes

* Uses the backward shift-propagator signs $-\lambda_x^{(-)}(t) z$ and
  $-\lambda_y^{(-)}(t) z$ established in `Papers.arxiv_2605_00007.PWCProtocol`
  (`SI:eq:theta-shifted`).
-/

public section

namespace Papers.arxiv_2605_00007

open Convexity InnerProductSpace MeasureTheory TauCeti.Probability
open scoped RealInnerProductSpace NNReal Matrix

section PhaseMatching

/-- Explicit forward Riccati phase
$\varphi = \frac{1}{2}\log\frac{a_0 + \sqrt{\beta}}{a_0 - \sqrt{\beta}}$ matching
$a^{(+)}(t_0) = a_0$ for $a_0 > \sqrt{\beta} > 0$ (`SI:eq:a-plus-pwc`). -/
noncomputable def pwcAPlusPhase (β a₀ : ℝ) : ℝ :=
  (1 / 2 : ℝ) * Real.log ((a₀ + Real.sqrt β) / (a₀ - Real.sqrt β))

theorem pwcAPlusPhase_def (β a₀ : ℝ) :
    pwcAPlusPhase β a₀ = (1 / 2 : ℝ) * Real.log ((a₀ + Real.sqrt β) / (a₀ - Real.sqrt β)) := by
  rfl

theorem pwcAPlusPhase_pos {β a₀ : ℝ} (hβ : 0 < β) (ha : Real.sqrt β < a₀) :
    0 < pwcAPlusPhase β a₀ := by
  have hω : 0 < Real.sqrt β := Real.sqrt_pos.mpr hβ
  have hsub : 0 < a₀ - Real.sqrt β := sub_pos.mpr ha
  have hgt : 1 < (a₀ + Real.sqrt β) / (a₀ - Real.sqrt β) := by
    rw [one_lt_div hsub]; linarith
  rw [pwcAPlusPhase_def]
  exact mul_pos (by norm_num) (Real.log_pos hgt)

theorem pwcAPlus_at_left_phase {β a₀ : ℝ} (t₀ : ℝ) (hβ : 0 < β) (ha : Real.sqrt β < a₀) :
    pwcAPlus β t₀ (pwcAPlusPhase β a₀) t₀ = a₀ := by
  set ω := Real.sqrt β
  set r := (a₀ + ω) / (a₀ - ω)
  set φ := pwcAPlusPhase β a₀
  have hω : 0 < ω := Real.sqrt_pos.mpr hβ
  have hsub : 0 < a₀ - ω := sub_pos.mpr ha
  have hr_pos : 0 < r := div_pos (by linarith) hsub
  have hr_gt : 1 < r := by rw [one_lt_div hsub]; linarith
  have h2φ : 2 * φ = Real.log r := by
    dsimp only [φ]; rw [pwcAPlusPhase_def]; ring
  set e := Real.exp φ
  have he_pos : 0 < e := Real.exp_pos φ
  have hee : e * e = r := by
    dsimp only [e]; rw [← Real.exp_add, ← two_mul, h2φ, Real.exp_log hr_pos]
  have he_ne1 : e ≠ 1 := fun h ↦ by
    have hr1 : r = 1 := by rw [← hee, h, one_mul]
    linarith
  have hsh : Real.sinh φ = (e - e⁻¹) / 2 := by
    rw [Real.sinh_eq, Real.exp_neg]
  have hch : Real.cosh φ = (e + e⁻¹) / 2 := by
    rw [Real.cosh_eq, Real.exp_neg]
  have hsh_ne : Real.sinh φ ≠ 0 := (Real.sinh_pos_iff.mpr (pwcAPlusPhase_pos hβ ha)).ne'
  rw [pwcAPlus_at_left, show Real.sqrt β = ω from rfl, hch, hsh]
  have hee1 : e * e - 1 ≠ 0 := sub_ne_zero.mpr (by rw [hee]; exact hr_gt.ne')
  calc ω * ((e + e⁻¹) / 2) / ((e - e⁻¹) / 2)
      = ω * (e * e + 1) / (e * e - 1) := by field_simp
    _ = ω * (r + 1) / (r - 1) := by rw [hee]
    _ = a₀ := by
        dsimp only [r]
        have hrat : (a₀ + ω) / (a₀ - ω) + 1 = 2 * a₀ / (a₀ - ω) := by field_simp; ring
        have hrat2 : (a₀ + ω) / (a₀ - ω) - 1 = 2 * ω / (a₀ - ω) := by field_simp; ring
        rw [hrat, hrat2]
        field_simp [hsub.ne', hω.ne']

/-- For $\beta > 0$ and $\varphi > 0$, $a^{(+)}(t) > \sqrt{\beta}$ for all $t \ge t_0$. -/
theorem pwcAPlus_gt_sqrt {β t₀ φ t : ℝ} (hβ : 0 < β) (hφ : 0 < φ) (ht : t₀ ≤ t) :
    Real.sqrt β < pwcAPlus β t₀ φ t := by
  have hω : 0 < Real.sqrt β := Real.sqrt_pos.mpr hβ
  have hu : 0 < Real.sqrt β * (t - t₀) + φ :=
    add_pos_of_nonneg_of_pos (mul_nonneg hω.le (sub_nonneg.mpr ht)) hφ
  have hsh : 0 < Real.sinh (Real.sqrt β * (t - t₀) + φ) := Real.sinh_pos_iff.mpr hu
  rw [pwcAPlus_apply, lt_div_iff₀ hsh]
  exact mul_lt_mul_of_pos_left (Real.sinh_lt_cosh _) hω

/-- **Unique forward phase matching (`SI:eq:a-plus-pwc`)**: for $\beta > 0$ and
$a_0 > \sqrt{\beta}$, there exists a unique phase $\varphi > 0$ with
`pwcAPlus β t₀ φ t₀ = a₀`. -/
theorem exists_unique_pwcAPlus_phase (t₀ : ℝ) {β a₀ : ℝ} (hβ : 0 < β)
    (ha : Real.sqrt β < a₀) :
    ∃! φ, 0 < φ ∧ pwcAPlus β t₀ φ t₀ = a₀ := by
  refine ⟨pwcAPlusPhase β a₀, ⟨pwcAPlusPhase_pos hβ ha, pwcAPlus_at_left_phase t₀ hβ ha⟩, ?_⟩
  rintro ψ ⟨hψ, heq⟩
  set ω := Real.sqrt β
  set r := (a₀ + ω) / (a₀ - ω)
  have hω : 0 < ω := Real.sqrt_pos.mpr hβ
  have hsub : 0 < a₀ - ω := sub_pos.mpr ha
  set y := Real.exp ψ
  have hy_pos : 0 < y := Real.exp_pos ψ
  have hy_gt : 1 < y := Real.one_lt_exp_iff.mpr hψ
  have hsh : Real.sinh ψ = (y - y⁻¹) / 2 := by rw [Real.sinh_eq, Real.exp_neg]
  have hch : Real.cosh ψ = (y + y⁻¹) / 2 := by rw [Real.cosh_eq, Real.exp_neg]
  rw [pwcAPlus_at_left, show Real.sqrt β = ω from rfl, hch, hsh] at heq
  have hy2_ne : y * y - 1 ≠ 0 := by nlinarith
  have hrat : ω * (y * y + 1) / (y * y - 1) = a₀ := by
    rw [← heq]; field_simp
  have hy2_eq : y * y = r := by
    rw [div_eq_iff hy2_ne] at hrat
    dsimp only [r]
    rw [eq_div_iff hsub.ne']
    linear_combination -hrat
  have h2ψ : Real.exp (2 * ψ) = r := by
    rw [two_mul, Real.exp_add]; exact hy2_eq
  have hlog : 2 * ψ = Real.log r := by
    rw [← h2ψ, Real.log_exp]
  rw [pwcAPlusPhase_def]
  change ψ = (1 / 2 : ℝ) * Real.log r
  linarith

theorem pwcAPlus_shift_base (β t_base t₀ φ s : ℝ) :
    pwcAPlus β t₀ (Real.sqrt β * (t₀ - t_base) + φ) s = pwcAPlus β t_base φ s := by
  simp only [pwcAPlus_apply]
  rw [show Real.sqrt β * (s - t₀) + (Real.sqrt β * (t₀ - t_base) + φ) =
    Real.sqrt β * (s - t_base) + φ by ring]

theorem pwcThetaPlus_shift_base {V : Type*} [AddCommGroup V] [Module ℝ V]
    {β t_base t₀ φ : ℝ} (harg : Real.sqrt β * (t₀ - t_base) + φ ≠ 0) (θ₀ ν : V) (s : ℝ) :
    pwcThetaPlus β t₀ (Real.sqrt β * (t₀ - t_base) + φ)
      (pwcThetaPlus β t_base φ θ₀ ν t₀) ν s = pwcThetaPlus β t_base φ θ₀ ν s := by
  set ω := Real.sqrt β
  set φ' := ω * (t₀ - t_base) + φ
  set u := ω * (s - t_base) + φ
  have hu : ω * (s - t₀) + φ' = u := by dsimp only [φ', u]; ring
  have hsh' : Real.sinh φ' ≠ 0 := Real.sinh_ne_zero.mpr harg
  simp only [pwcThetaPlus_apply, show Real.sqrt β = ω from rfl,
    show ω * (t₀ - t_base) + φ = φ' from rfl, hu, show ω * (s - t_base) + φ = u from rfl]
  rw [smul_add, smul_smul, smul_smul, add_assoc, ← add_smul]
  refine congrArg₂ (· + ·) (congrArg (· • θ₀) ?_) (congrArg (· • ν) ?_)
  · field_simp
  · by_cases hω : ω = 0
    · simp [hω]
    · field_simp; ring

theorem lambdaPlus_shift_base {β t_base t₀ φ : ℝ}
    (harg : Real.sqrt β * (t₀ - t_base) + φ ≠ 0) (lam0 s : ℝ) :
    lambdaPlus β t₀ (Real.sqrt β * (t₀ - t_base) + φ)
      (lambdaPlus β t_base φ lam0 t₀) s = lambdaPlus β t_base φ lam0 s := by
  simp only [lambdaPlus_apply]
  exact pwcThetaPlus_shift_base harg lam0 (1 : ℝ) s

theorem lambdaPlus_at_left (β t₀ : ℝ) {φ : ℝ} (hφ : φ ≠ 0) (lam0 : ℝ) :
    lambdaPlus β t₀ φ lam0 t₀ = lam0 := by
  simp only [lambdaPlus_apply]
  exact pwcThetaPlus_at_left β t₀ hφ lam0 (1 : ℝ)

theorem lambdaXMinus_at_right {β t₁ a₁ b₁ : ℝ} (hβ : 0 < β) (hne : a₁ ^ 2 ≠ β)
    (hb : 0 < b₁) (lamx1 : ℝ) :
    lambdaXMinus β t₁ a₁ b₁ lamx1 t₁ = lamx1 := by
  simp only [lambdaXMinus_apply]
  exact pwcThetaXMinus_at_right hβ hne hb lamx1 (1 : ℝ)

theorem lambdaYMinus_at_right {β t₁ a₁ b₁ c₁ : ℝ} (hβ : 0 < β) (hne : a₁ ^ 2 ≠ β)
    (hb : b₁ ≠ 0) (lamx1 lamy1 : ℝ) :
    lambdaYMinus β t₁ a₁ b₁ c₁ lamx1 lamy1 t₁ = lamy1 := by
  simp only [lambdaYMinus_apply]
  exact pwcThetaYMinus_at_right hβ hne hb lamx1 lamy1 (1 : ℝ)

end PhaseMatching

section ChapmanKolmogorovPreservation

private theorem eq_right_of_hasDerivAt_zero_on_Icc {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : ℝ → E} {t₀ t₁ t : ℝ} (ht : t ∈ Set.Icc t₀ t₁)
    (hf : ∀ s ∈ Set.Icc t₀ t₁, HasDerivAt f 0 s) : f t = f t₁ := by
  rcases eq_or_lt_of_le ht.2 with rfl | hlt
  · rfl
  · have hsub : Set.Icc t t₁ ⊆ Set.Icc t₀ t₁ := fun s hs ↦ ⟨ht.1.trans hs.1, hs.2⟩
    have hdiff : DifferentiableOn ℝ f (Set.Icc t t₁) :=
      fun s hs ↦ (hf s (hsub hs)).differentiableAt.differentiableWithinAt
    have h0 : (ContinuousLinearMap.id ℝ ℝ).smulRight (0 : E) = 0 := by ext; simp
    have hderiv : ∀ s ∈ Set.Icc t t₁, fderivWithin ℝ f (Set.Icc t t₁) s = 0 := fun s hs ↦
      ((hf s (hsub hs)).hasFDerivAt.congr_fderiv h0).hasFDerivWithinAt.fderivWithin
        (uniqueDiffOn_Icc hlt s hs)
    exact (convex_Icc t t₁).is_const_of_fderivWithin_eq_zero hdiff hderiv
      ⟨le_rfl, hlt.le⟩ ⟨hlt.le, le_rfl⟩

private theorem hasDerivAt_sinh_shift_aux {β t₀ φ t : ℝ}
    (harg : Real.sqrt β * (t - t₀) + φ ≠ 0) :
    HasDerivAt (fun s ↦ Real.sinh (Real.sqrt β * (s - t₀) + φ))
      (pwcAPlus β t₀ φ t * Real.sinh (Real.sqrt β * (t - t₀) + φ)) t := by
  have hu : HasDerivAt (fun s ↦ Real.sqrt β * (s - t₀) + φ) (Real.sqrt β) t :=
    ((((hasDerivAt_id t).sub_const t₀).const_mul (Real.sqrt β)).add_const φ).congr_deriv (by ring)
  refine ((Real.hasDerivAt_sinh _).comp t hu).congr_deriv ?_
  have hsh : Real.sinh (Real.sqrt β * (t - t₀) + φ) ≠ 0 := Real.sinh_ne_zero.mpr harg
  rw [pwcAPlus_apply]
  field_simp

private theorem pwcAPlus_pos_of_arg_pos_aux {β t₀ φ t : ℝ} (hβ : 0 < β)
    (harg : 0 < Real.sqrt β * (t - t₀) + φ) : 0 < pwcAPlus β t₀ φ t := by
  rw [pwcAPlus_apply]
  exact div_pos (mul_pos (Real.sqrt_pos.mpr hβ) (Real.cosh_pos _)) (Real.sinh_pos_iff.mpr harg)

private theorem pwcAMinus_nonneg_aux {β t₁ a₁ t : ℝ} (hβ : 0 < β) (ha : 0 ≤ a₁) (ht : t ≤ t₁) :
    0 ≤ pwcAMinus β t₁ a₁ t := by
  have hD := pwcDenom_pos hβ ha ht
  rw [pwcAMinus_eq_cosh_sinh hD.ne']
  have hω : 0 < Real.sqrt β := Real.sqrt_pos.mpr hβ
  have hsh : 0 ≤ Real.sinh (Real.sqrt β * (t₁ - t)) :=
    Real.sinh_nonneg_iff.mpr (mul_nonneg hω.le (sub_nonneg.mpr ht))
  exact div_nonneg (mul_nonneg hω.le (add_nonneg (mul_nonneg ha (Real.cosh_pos _).le)
    (mul_nonneg hω.le hsh))) hD.le

private theorem pwc_quad_invariant_on_Icc {β t₀ t₁ φ a₁ b₁ c₁ aPlus1 : ℝ}
    (hβ : 0 < β) (hφ : 0 < φ) (ha₁ : 0 ≤ a₁) (hb₁ : 0 < b₁) (hne : a₁ ^ 2 ≠ β)
    (hK₁ : 0 < marginalK c₁ aPlus1)
    (hQuad₁ : pwcAPlus β t₀ φ t₁ + a₁ - b₁ ^ 2 / marginalK c₁ aPlus1 = 0) :
    ∀ t ∈ Set.Icc t₀ t₁,
      0 < marginalK (pwcCMinus β t₁ a₁ b₁ c₁ t) aPlus1 ∧
        0 < pwcBMinus β t₁ a₁ b₁ t ∧
        pwcAPlus β t₀ φ t + pwcAMinus β t₁ a₁ t -
          pwcBMinus β t₁ a₁ b₁ t ^ 2 / marginalK (pwcCMinus β t₁ a₁ b₁ c₁ t) aPlus1 = 0 := by
  let aP := pwcAPlus β t₀ φ
  let aM := pwcAMinus β t₁ a₁
  let bM := pwcBMinus β t₁ a₁ b₁
  let cM := pwcCMinus β t₁ a₁ b₁ c₁
  let K : ℝ → ℝ := fun s ↦ cM s - aPlus1
  let S : ℝ → ℝ := fun s ↦ Real.sinh (Real.sqrt β * (s - t₀) + φ)
  let Δ : ℝ → ℝ := fun s ↦ (aP s + aM s) * K s - bM s ^ 2
  let Q : ℝ → ℝ := fun s ↦ (S s / bM s) * Δ s
  have hω : 0 < Real.sqrt β := Real.sqrt_pos.mpr hβ
  have harg : ∀ s ∈ Set.Icc t₀ t₁, 0 < Real.sqrt β * (s - t₀) + φ := fun s hs ↦
    add_pos_of_nonneg_of_pos (mul_nonneg hω.le (sub_nonneg.mpr hs.1)) hφ
  have hbM_pos : ∀ s ∈ Set.Icc t₀ t₁, 0 < bM s := fun s hs ↦
    pwcBMinus_pos hβ hne hb₁ (pwcDenom_pos hβ ha₁ hs.2)
  have hQ_deriv : ∀ s ∈ Set.Icc t₀ t₁, HasDerivAt Q 0 s := fun s hs ↦ by
    have hD := pwcDenom_pos hβ ha₁ hs.2
    have hS : HasDerivAt S (aP s * S s) s := hasDerivAt_sinh_shift_aux (harg s hs).ne'
    have haP : HasDerivAt aP (β - aP s ^ 2) s := pwcAPlus_hasDerivAt hβ (harg s hs).ne'
    have haM : HasDerivAt aM (aM s ^ 2 - β) s := pwcAMinus_hasDerivAt hβ hD.ne'
    have hbM : HasDerivAt bM (aM s * bM s) s := pwcBMinus_hasDerivAt hβ hne hD
    have hcM : HasDerivAt cM (bM s ^ 2) s := pwcCMinus_hasDerivAt hβ hne hD.ne'
    have hK : HasDerivAt K (bM s ^ 2) s := hcM.sub_const aPlus1
    have hΔ : HasDerivAt Δ ((aM s - aP s) * Δ s) s := by
      refine (((haP.add haM).mul hK).sub (hbM.pow 2)).congr_deriv ?_
      have hsum : (aP + aM) s = aP s + aM s := rfl
      dsimp only [Δ]; rw [hsum]; ring
    have hbs_ne : bM s ≠ 0 := (hbM_pos s hs).ne'
    refine ((hS.div hbM hbs_ne).mul hΔ).congr_deriv ?_
    have hdiv : (S / bM) s = S s / bM s := rfl
    rw [hdiv]
    field_simp
    ring
  intro t ht
  have ht₁ : t₁ ∈ Set.Icc t₀ t₁ := ⟨ht.1.trans ht.2, le_rfl⟩
  have hΔ₁ : Δ t₁ = 0 := by
    dsimp only [Δ, aP, aM, bM, K, cM]
    rw [pwcAMinus_at_right hβ, pwcBMinus_at_right hβ hne, pwcCMinus_at_right hβ]
    rw [marginalK_apply] at hK₁ hQuad₁
    have hKne : c₁ - aPlus1 ≠ 0 := hK₁.ne'
    field_simp at hQuad₁ ⊢
    linarith
  have hQ₁ : Q t₁ = 0 := by dsimp only [Q]; rw [hΔ₁, mul_zero]
  have hQt : Q t = 0 := (eq_right_of_hasDerivAt_zero_on_Icc ht hQ_deriv).trans hQ₁
  have hSt_pos : 0 < S t := Real.sinh_pos_iff.mpr (harg t ht)
  have hbMt_pos : 0 < bM t := hbM_pos t ht
  have hΔt : Δ t = 0 := by
    have hmul : (S t / bM t) * Δ t = 0 := hQt
    rcases mul_eq_zero.mp hmul with hdiv | h0
    · exfalso; exact (div_pos hSt_pos hbMt_pos).ne' hdiv
    · exact h0
  have hsum_pos : 0 < aP t + aM t :=
    add_pos_of_pos_of_nonneg (pwcAPlus_pos_of_arg_pos_aux hβ (harg t ht))
      (pwcAMinus_nonneg_aux hβ ha₁ ht.2)
  have hprod_eq : (aP t + aM t) * K t = bM t ^ 2 := by
    dsimp only [Δ] at hΔt; linarith
  have hKt_pos : 0 < K t := by
    by_contra hle
    push Not at hle
    have h1 : (aP t + aM t) * K t ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hsum_pos.le hle
    have h2 : 0 < bM t ^ 2 := sq_pos_of_pos hbMt_pos
    linarith
  rw [marginalK_apply]
  refine ⟨hKt_pos, hbMt_pos, ?_⟩
  have hKt_ne : K t ≠ 0 := hKt_pos.ne'
  change aP t + aM t - bM t ^ 2 / K t = 0
  field_simp
  linarith

private theorem pwc_linear_invariant_on_Icc {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {β t₀ t₁ φ a₁ b₁ c₁ aPlus1 : ℝ} {θP₀ ν θx₁ θy₁ θPlus1 : E}
    (hβ : 0 < β) (hφ : 0 < φ) (ha₁ : 0 ≤ a₁) (hb₁ : 0 < b₁) (hne : a₁ ^ 2 ≠ β)
    (hquad_all : ∀ s ∈ Set.Icc t₀ t₁,
      0 < marginalK (pwcCMinus β t₁ a₁ b₁ c₁ s) aPlus1 ∧
        0 < pwcBMinus β t₁ a₁ b₁ s ∧
        pwcAPlus β t₀ φ s + pwcAMinus β t₁ a₁ s -
          pwcBMinus β t₁ a₁ b₁ s ^ 2 / marginalK (pwcCMinus β t₁ a₁ b₁ c₁ s) aPlus1 = 0)
    (hLin0₁ : pwcThetaPlus β t₀ φ θP₀ ν t₁ + θx₁ +
      (b₁ / marginalK c₁ aPlus1) • (θy₁ - θPlus1) = 0) :
    ∀ t ∈ Set.Icc t₀ t₁,
      pwcThetaPlus β t₀ φ θP₀ ν t + pwcThetaXMinus β t₁ a₁ b₁ θx₁ ν t +
        (pwcBMinus β t₁ a₁ b₁ t / marginalK (pwcCMinus β t₁ a₁ b₁ c₁ t) aPlus1) •
          (pwcThetaYMinus β t₁ a₁ b₁ c₁ θx₁ θy₁ ν t - θPlus1) = 0 := by
  let aP := pwcAPlus β t₀ φ
  let aM := pwcAMinus β t₁ a₁
  let bM := pwcBMinus β t₁ a₁ b₁
  let cM := pwcCMinus β t₁ a₁ b₁ c₁
  let K : ℝ → ℝ := fun s ↦ cM s - aPlus1
  let θP := pwcThetaPlus β t₀ φ θP₀ ν
  let θxM := pwcThetaXMinus β t₁ a₁ b₁ θx₁ ν
  let θyM := pwcThetaYMinus β t₁ a₁ b₁ c₁ θx₁ θy₁ ν
  let S : ℝ → ℝ := fun s ↦ Real.sinh (Real.sqrt β * (s - t₀) + φ)
  let F : ℝ → E := fun s ↦ S s • θP s + S s • θxM s + (S s * bM s / K s) • (θyM s - θPlus1)
  have hω : 0 < Real.sqrt β := Real.sqrt_pos.mpr hβ
  have harg : ∀ s ∈ Set.Icc t₀ t₁, 0 < Real.sqrt β * (s - t₀) + φ := fun s hs ↦
    add_pos_of_nonneg_of_pos (mul_nonneg hω.le (sub_nonneg.mpr hs.1)) hφ
  have hF_deriv : ∀ s ∈ Set.Icc t₀ t₁, HasDerivAt F 0 s := fun s hs ↦ by
    rcases hquad_all s hs with ⟨hKs_pos, _, hQuad_s⟩
    rw [marginalK_apply] at hKs_pos hQuad_s
    have hD := pwcDenom_pos hβ ha₁ hs.2
    have hS : HasDerivAt S (aP s * S s) s := hasDerivAt_sinh_shift_aux (harg s hs).ne'
    have hbM : HasDerivAt bM (aM s * bM s) s := pwcBMinus_hasDerivAt hβ hne hD
    have hcM : HasDerivAt cM (bM s ^ 2) s := pwcCMinus_hasDerivAt hβ hne hD.ne'
    have hK : HasDerivAt K (bM s ^ 2) s := hcM.sub_const aPlus1
    have hθP : HasDerivAt θP (-(aP s) • θP s + β • ν) s :=
      pwcThetaPlus_hasDerivAt hβ (harg s hs).ne' θP₀ ν
    have hθxM : HasDerivAt θxM (aM s • θxM s - β • ν) s :=
      pwcThetaXMinus_hasDerivAt hβ hne hD θx₁ ν
    have hθyM : HasDerivAt θyM (-(bM s) • θxM s) s :=
      pwcThetaYMinus_hasDerivAt hβ hne hb₁.ne' hD θx₁ θy₁ ν
    have h1 : HasDerivAt (fun r ↦ S r • θP r) ((S s * β) • ν) s :=
      (hS.smul hθP).congr_deriv (by module)
    have h2 : HasDerivAt (fun r ↦ S r • θxM r)
        ((S s * (aP s + aM s)) • θxM s - (S s * β) • ν) s :=
      (hS.smul hθxM).congr_deriv (by module)
    have hKs_ne : K s ≠ 0 := hKs_pos.ne'
    have hprod_eq : (aP s + aM s) * K s = bM s ^ 2 := by
      change aP s + aM s - bM s ^ 2 / K s = 0 at hQuad_s
      field_simp at hQuad_s; linarith
    have hSbK : HasDerivAt (fun r ↦ S r * bM r / K r) 0 s := by
      refine ((hS.mul hbM).div hK hKs_ne).congr_deriv ?_
      have hSb : (S * bM) s = S s * bM s := rfl
      have hnum : (aP s * S s * bM s + S s * (aM s * bM s)) * K s -
          S s * bM s * bM s ^ 2 = 0 := by
        calc (aP s * S s * bM s + S s * (aM s * bM s)) * K s - S s * bM s * bM s ^ 2
            = S s * bM s * ((aP s + aM s) * K s - bM s ^ 2) := by ring
          _ = 0 := by rw [hprod_eq, sub_self, mul_zero]
      rw [hSb, hnum, zero_div]
    have h3 : HasDerivAt (fun r ↦ (S r * bM r / K r) • (θyM r - θPlus1))
        (-(S s * bM s ^ 2 / K s) • θxM s) s := by
      refine (hSbK.smul (hθyM.sub_const θPlus1)).congr_deriv ?_
      rw [zero_smul, add_zero, smul_smul]
      congr 1; ring
    refine ((h1.add h2).add h3).congr_deriv ?_
    have ha_eq : aP s + aM s = bM s ^ 2 / K s := eq_div_of_mul_eq hKs_ne hprod_eq
    rw [ha_eq]; module
  intro t ht
  have ht₁ : t₁ ∈ Set.Icc t₀ t₁ := ⟨ht.1.trans ht.2, le_rfl⟩
  have hF₁ : F t₁ = 0 := by
    have hR₁ : θP t₁ + θxM t₁ + (bM t₁ / K t₁) • (θyM t₁ - θPlus1) = 0 := by
      dsimp only [θP, θxM, θyM, bM, K, cM]
      rw [pwcThetaXMinus_at_right hβ hne hb₁, pwcThetaYMinus_at_right hβ hne hb₁.ne',
        pwcBMinus_at_right hβ hne, pwcCMinus_at_right hβ, ← marginalK_apply]
      exact hLin0₁
    calc F t₁ = S t₁ • (θP t₁ + θxM t₁ + (bM t₁ / K t₁) • (θyM t₁ - θPlus1)) := by
          dsimp only [F]; rw [smul_add, smul_add, smul_smul, mul_div_assoc]
      _ = 0 := by rw [hR₁, smul_zero]
  have hFt : F t = 0 := (eq_right_of_hasDerivAt_zero_on_Icc ht hF_deriv).trans hF₁
  have hS_ne : S t ≠ 0 := (Real.sinh_pos_iff.mpr (harg t ht)).ne'
  have hsmul : S t • (θP t + θxM t + (bM t / K t) • (θyM t - θPlus1)) = 0 := by
    rw [smul_add, smul_add, smul_smul, ← mul_div_assoc]; exact hFt
  have hres := (smul_eq_zero.mp hsmul).resolve_left hS_ne
  rw [marginalK_apply]
  exact hres

/-- **Single-interval Chapman-Kolmogorov preservation**: on any PWC interval $[t_0, t_1]$
($t_0 < t_1$) with $\beta > 0$, forward phase $\varphi > 0$, and right-endpoint anchors
satisfying $K_{t_1} > 0$, $b_1 > 0$, $a_1 \ge 0$, $a_1^2 \neq \beta$, and the three
compatibility identities at $t_1$, all five compatibility conditions hold for every
$t \in [t_0, t_1]$. -/
theorem pwc_chapman_kolmogorov_interval {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {β t₀ t₁ φ a₁ b₁ c₁ aPlus1 lamP₀ lamx₁ lamy₁ lamPlus1 : ℝ}
    {θP₀ ν θx₁ θy₁ θPlus1 : E}
    (_ht : t₀ < t₁) (hβ : 0 < β) (hφ : 0 < φ)
    (ha₁ : 0 ≤ a₁) (hb₁ : 0 < b₁) (hne : a₁ ^ 2 ≠ β)
    (hK₁ : 0 < marginalK c₁ aPlus1)
    (hQuad₁ : pwcAPlus β t₀ φ t₁ + a₁ - b₁ ^ 2 / marginalK c₁ aPlus1 = 0)
    (hLin0₁ : pwcThetaPlus β t₀ φ θP₀ ν t₁ + θx₁ +
      (b₁ / marginalK c₁ aPlus1) • (θy₁ - θPlus1) = 0)
    (hLinShift₁ : lambdaPlus β t₀ φ lamP₀ t₁ + lamx₁ +
      b₁ * ((lamy₁ - lamPlus1) / marginalK c₁ aPlus1) = 0) :
    ∀ t ∈ Set.Icc t₀ t₁,
      let aP := pwcAPlus β t₀ φ t
      let aM := pwcAMinus β t₁ a₁ t
      let bM := pwcBMinus β t₁ a₁ b₁ t
      let cM := pwcCMinus β t₁ a₁ b₁ c₁ t
      let K := marginalK cM aPlus1
      let θP := pwcThetaPlus β t₀ φ θP₀ ν t
      let θxM := pwcThetaXMinus β t₁ a₁ b₁ θx₁ ν t
      let θyM := pwcThetaYMinus β t₁ a₁ b₁ c₁ θx₁ θy₁ ν t
      let lamP := lambdaPlus β t₀ φ lamP₀ t
      let lamxM := lambdaXMinus β t₁ a₁ b₁ lamx₁ t
      let lamyM := lambdaYMinus β t₁ a₁ b₁ c₁ lamx₁ lamy₁ t
      0 < K ∧ bM ≠ 0 ∧ aP + aM - bM ^ 2 / K = 0 ∧
        θP + θxM + (bM / K) • (θyM - θPlus1) = 0 ∧
        lamP + lamxM + bM * ((lamyM - lamPlus1) / K) = 0 := by
  have hquad_all := pwc_quad_invariant_on_Icc hβ hφ ha₁ hb₁ hne hK₁ hQuad₁
  have hlin_all := pwc_linear_invariant_on_Icc hβ hφ ha₁ hb₁ hne hquad_all hLin0₁
  have hLin0_lam : pwcThetaPlus β t₀ φ lamP₀ (1 : ℝ) t₁ + lamx₁ +
      (b₁ / marginalK c₁ aPlus1) • (lamy₁ - lamPlus1) = 0 := by
    simp only [← lambdaPlus_apply, smul_eq_mul]
    linear_combination hLinShift₁
  have hlam_all := pwc_linear_invariant_on_Icc hβ hφ ha₁ hb₁ hne hquad_all hLin0_lam
  intro t ht
  rcases hquad_all t ht with ⟨hKt, hbMt, hQuadt⟩
  have hLint := hlin_all t ht
  have hlamt := hlam_all t ht
  simp only [← lambdaPlus_apply, ← lambdaXMinus_apply, ← lambdaYMinus_apply, smul_eq_mul] at hlamt
  refine ⟨hKt, hbMt.ne', hQuadt, hLint, ?_⟩
  linear_combination hlamt

/-- **Initial-interval Chapman-Kolmogorov preservation**: on the first PWC interval $(0, t_1]$
with $\varphi = 0$ ($a^{(+)}(t) = \sqrt{\beta}\coth(\sqrt{\beta} t)$), backward stitching from
compatible anchors at $t_1$ preserves all five compatibility conditions on $(0, t_1]$. -/
theorem pwc_chapman_kolmogorov_initial_interval {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {β t₁ a₁ b₁ c₁ aPlus1 lamP₀ lamx₁ lamy₁ lamPlus1 : ℝ}
    {θP₀ ν θx₁ θy₁ θPlus1 : E}
    (_ht₁ : 0 < t₁) (hβ : 0 < β) (ha₁ : 0 ≤ a₁) (hb₁ : 0 < b₁) (hne : a₁ ^ 2 ≠ β)
    (hK₁ : 0 < marginalK c₁ aPlus1)
    (hQuad₁ : pwcAPlus β 0 0 t₁ + a₁ - b₁ ^ 2 / marginalK c₁ aPlus1 = 0)
    (hLin0₁ : pwcThetaPlus β 0 0 θP₀ ν t₁ + θx₁ +
      (b₁ / marginalK c₁ aPlus1) • (θy₁ - θPlus1) = 0)
    (hLinShift₁ : lambdaPlus β 0 0 lamP₀ t₁ + lamx₁ +
      b₁ * ((lamy₁ - lamPlus1) / marginalK c₁ aPlus1) = 0) :
    ∀ t ∈ Set.Ioc 0 t₁,
      let aP := pwcAPlus β 0 0 t
      let aM := pwcAMinus β t₁ a₁ t
      let bM := pwcBMinus β t₁ a₁ b₁ t
      let cM := pwcCMinus β t₁ a₁ b₁ c₁ t
      let K := marginalK cM aPlus1
      let θP := pwcThetaPlus β 0 0 θP₀ ν t
      let θxM := pwcThetaXMinus β t₁ a₁ b₁ θx₁ ν t
      let θyM := pwcThetaYMinus β t₁ a₁ b₁ c₁ θx₁ θy₁ ν t
      let lamP := lambdaPlus β 0 0 lamP₀ t
      let lamxM := lambdaXMinus β t₁ a₁ b₁ lamx₁ t
      let lamyM := lambdaYMinus β t₁ a₁ b₁ c₁ lamx₁ lamy₁ t
      0 < K ∧ bM ≠ 0 ∧ aP + aM - bM ^ 2 / K = 0 ∧
        θP + θxM + (bM / K) • (θyM - θPlus1) = 0 ∧
        lamP + lamxM + bM * ((lamyM - lamPlus1) / K) = 0 := by
  intro t ht
  rcases eq_or_lt_of_le ht.2 with rfl | hlt
  · rw [pwcAMinus_at_right hβ, pwcBMinus_at_right hβ hne, pwcCMinus_at_right hβ,
      pwcThetaXMinus_at_right hβ hne hb₁, pwcThetaYMinus_at_right hβ hne hb₁.ne',
      lambdaXMinus_at_right hβ hne hb₁, lambdaYMinus_at_right hβ hne hb₁.ne']
    exact ⟨hK₁, hb₁.ne', hQuad₁, hLin0₁, hLinShift₁⟩
  · have hω : 0 < Real.sqrt β := Real.sqrt_pos.mpr hβ
    have hφ' : 0 < Real.sqrt β * (t - 0) + 0 := by
      rw [sub_zero, add_zero]; exact mul_pos hω ht.1
    have hQuad₁' : pwcAPlus β t (Real.sqrt β * (t - 0) + 0) t₁ + a₁ -
        b₁ ^ 2 / marginalK c₁ aPlus1 = 0 := by
      rw [pwcAPlus_shift_base]; exact hQuad₁
    have hLin0₁' : pwcThetaPlus β t (Real.sqrt β * (t - 0) + 0)
        (pwcThetaPlus β 0 0 θP₀ ν t) ν t₁ + θx₁ +
        (b₁ / marginalK c₁ aPlus1) • (θy₁ - θPlus1) = 0 := by
      rw [pwcThetaPlus_shift_base hφ'.ne']; exact hLin0₁
    have hLinShift₁' : lambdaPlus β t (Real.sqrt β * (t - 0) + 0)
        (lambdaPlus β 0 0 lamP₀ t) t₁ + lamx₁ +
        b₁ * ((lamy₁ - lamPlus1) / marginalK c₁ aPlus1) = 0 := by
      rw [lambdaPlus_shift_base hφ'.ne']; exact hLinShift₁
    have hiv := pwc_chapman_kolmogorov_interval hlt hβ hφ' ha₁ hb₁ hne hK₁
      hQuad₁' hLin0₁' hLinShift₁' t ⟨le_rfl, hlt.le⟩
    dsimp only at hiv ⊢
    rwa [pwcAPlus_shift_base, pwcThetaPlus_shift_base hφ'.ne',
      lambdaPlus_shift_base hφ'.ne'] at hiv

private theorem terminal_lin_id_aux {W : Type*} [AddCommGroup W] [Module ℝ W]
    {β t₁ φ₁ t : ℝ} (hβ : 0 < β) (hφ : 0 < φ₁) (ht : t ∈ Set.Ico t₁ 1)
    (hbK : pwcBMinusTerminal β t /
      marginalK (pwcCMinusTerminal β t) (pwcAPlus β t₁ φ₁ 1) =
      Real.sinh (Real.sqrt β * (t - t₁) + φ₁ + Real.sqrt β * (1 - t)) /
        Real.sinh (Real.sqrt β * (t - t₁) + φ₁))
    (θ₀ ν : W) :
    pwcThetaPlus β t₁ φ₁ θ₀ ν t +
      (pwcAMinusTerminal β t - pwcBMinusTerminal β t) • ν +
      (pwcBMinusTerminal β t /
        marginalK (pwcCMinusTerminal β t) (pwcAPlus β t₁ φ₁ 1)) •
        ((pwcCMinusTerminal β t - pwcBMinusTerminal β t) • ν -
          pwcThetaPlus β t₁ φ₁ θ₀ ν 1) = 0 := by
  set ω := Real.sqrt β
  have hω : 0 < ω := Real.sqrt_pos.mpr hβ
  have hω2 : ω ^ 2 = β := Real.sq_sqrt hβ.le
  set u := ω * (t - t₁) + φ₁
  set v := ω * (1 - t)
  have hu : 0 < u := add_pos_of_nonneg_of_pos (mul_nonneg hω.le (sub_nonneg.mpr ht.1)) hφ
  have hv : 0 < v := mul_pos hω (sub_pos.mpr ht.2)
  have huv : ω * (1 - t₁) + φ₁ = u + v := by dsimp only [u, v]; ring
  have hsu : 0 < Real.sinh u := Real.sinh_pos_iff.mpr hu
  have hsv : 0 < Real.sinh v := Real.sinh_pos_iff.mpr hv
  have hsuv : 0 < Real.sinh (u + v) := Real.sinh_pos_iff.mpr (add_pos hu hv)
  have hdiff : pwcAMinusTerminal β t - pwcBMinusTerminal β t =
      ω * ((Real.cosh v - 1) / Real.sinh v) := by
    rw [pwcAMinusTerminal_apply, pwcBMinusTerminal_apply, show Real.sqrt β = ω from rfl]
    change ω * Real.cosh v / Real.sinh v - ω / Real.sinh v = _
    ring
  have hbw : β / ω = ω := by rw [← hω2, sq, mul_div_cancel_right₀ _ hω.ne']
  rw [hbK, pwcCMinusTerminal_eq_pwcAMinusTerminal, hdiff]
  simp only [pwcThetaPlus_apply, show Real.sqrt β = ω from rfl, huv, hbw,
    show ω * (t - t₁) + φ₁ = u from rfl, smul_sub, smul_add, smul_smul]
  have hθ_zero : (Real.sinh φ₁ / Real.sinh u -
      (Real.sinh (u + v) / Real.sinh u) * (Real.sinh φ₁ / Real.sinh (u + v))) • θ₀ = 0 := by
    have hc : Real.sinh φ₁ / Real.sinh u -
        (Real.sinh (u + v) / Real.sinh u) * (Real.sinh φ₁ / Real.sinh (u + v)) = 0 := by
      field_simp [hsu.ne', hsuv.ne']; ring
    rw [hc, zero_smul]
  have hν_zero : (ω * ((Real.cosh u - Real.cosh φ₁) / Real.sinh u) +
      ω * ((Real.cosh v - 1) / Real.sinh v) +
      ((Real.sinh (u + v) / Real.sinh u) * (ω * ((Real.cosh v - 1) / Real.sinh v)) -
        (Real.sinh (u + v) / Real.sinh u) *
          (ω * ((Real.cosh (u + v) - Real.cosh φ₁) / Real.sinh (u + v))))) • ν = 0 := by
    have hc : ω * ((Real.cosh u - Real.cosh φ₁) / Real.sinh u) +
        ω * ((Real.cosh v - 1) / Real.sinh v) +
        ((Real.sinh (u + v) / Real.sinh u) * (ω * ((Real.cosh v - 1) / Real.sinh v)) -
          (Real.sinh (u + v) / Real.sinh u) *
            (ω * ((Real.cosh (u + v) - Real.cosh φ₁) / Real.sinh (u + v)))) = 0 := by
      field_simp [hsu.ne', hsv.ne', hsuv.ne']
      rw [Real.sinh_add u v, Real.cosh_add u v]
      have hcs := Real.cosh_sq_sub_sinh_sq v
      linear_combination ω * Real.sinh u * hcs
    rw [hc, zero_smul]
  calc (Real.sinh φ₁ / Real.sinh u) • θ₀ +
        (ω * ((Real.cosh u - Real.cosh φ₁) / Real.sinh u)) • ν +
        (ω * ((Real.cosh v - 1) / Real.sinh v)) • ν +
        (((Real.sinh (u + v) / Real.sinh u) * (ω * ((Real.cosh v - 1) / Real.sinh v))) • ν -
          (((Real.sinh (u + v) / Real.sinh u) * (Real.sinh φ₁ / Real.sinh (u + v))) • θ₀ +
            ((Real.sinh (u + v) / Real.sinh u) *
              (ω * ((Real.cosh (u + v) - Real.cosh φ₁) / Real.sinh (u + v)))) • ν))
      = (Real.sinh φ₁ / Real.sinh u -
          (Real.sinh (u + v) / Real.sinh u) * (Real.sinh φ₁ / Real.sinh (u + v))) • θ₀ +
        (ω * ((Real.cosh u - Real.cosh φ₁) / Real.sinh u) +
          ω * ((Real.cosh v - 1) / Real.sinh v) +
          ((Real.sinh (u + v) / Real.sinh u) * (ω * ((Real.cosh v - 1) / Real.sinh v)) -
            (Real.sinh (u + v) / Real.sinh u) *
              (ω * ((Real.cosh (u + v) - Real.cosh φ₁) / Real.sinh (u + v))))) • ν := by module
    _ = 0 := by rw [hθ_zero, hν_zero, add_zero]

/-- **Terminal-interval Chapman-Kolmogorov identity**: on the terminal interval $[t_1, 1)$ with
$\beta > 0$ and phase $\varphi_1 > 0$, the terminal backward Green coefficients satisfy all five
Chapman-Kolmogorov compatibility conditions for every $t \in [t_1, 1)$ (in particular at the
knot $t_1$). -/
theorem pwc_chapman_kolmogorov_terminal_interval {E : Type*} [AddCommGroup E] [Module ℝ E]
    {β t₁ φ₁ : ℝ} (hβ : 0 < β) (hφ : 0 < φ₁) (θP₁ ν₁ : E) (lamP₁ : ℝ) :
    ∀ t ∈ Set.Ico t₁ 1,
      let aP := pwcAPlus β t₁ φ₁ t
      let aPlus1 := pwcAPlus β t₁ φ₁ 1
      let aM := pwcAMinusTerminal β t
      let bM := pwcBMinusTerminal β t
      let cM := pwcCMinusTerminal β t
      let K := marginalK cM aPlus1
      let θP := pwcThetaPlus β t₁ φ₁ θP₁ ν₁ t
      let θPlus1 := pwcThetaPlus β t₁ φ₁ θP₁ ν₁ 1
      let θxM := (aM - bM) • ν₁
      let θyM := (cM - bM) • ν₁
      let lamP := lambdaPlus β t₁ φ₁ lamP₁ t
      let lamPlus1 := lambdaPlus β t₁ φ₁ lamP₁ 1
      let lamxM := aM - bM
      let lamyM := cM - bM
      0 < K ∧ bM ≠ 0 ∧ aP + aM - bM ^ 2 / K = 0 ∧
        θP + θxM + (bM / K) • (θyM - θPlus1) = 0 ∧
        lamP + lamxM + bM * ((lamyM - lamPlus1) / K) = 0 := by
  intro t ht
  set ω := Real.sqrt β
  have hω : 0 < ω := Real.sqrt_pos.mpr hβ
  set u := ω * (t - t₁) + φ₁
  set v := ω * (1 - t)
  have hu : 0 < u := add_pos_of_nonneg_of_pos (mul_nonneg hω.le (sub_nonneg.mpr ht.1)) hφ
  have hv : 0 < v := mul_pos hω (sub_pos.mpr ht.2)
  have huv : ω * (1 - t₁) + φ₁ = u + v := by dsimp only [u, v]; ring
  have hsu : 0 < Real.sinh u := Real.sinh_pos_iff.mpr hu
  have hsv : 0 < Real.sinh v := Real.sinh_pos_iff.mpr hv
  have hsuv : 0 < Real.sinh (u + v) := Real.sinh_pos_iff.mpr (add_pos hu hv)
  have hsh_sub : Real.sinh u =
      Real.sinh (u + v) * Real.cosh v - Real.cosh (u + v) * Real.sinh v := by
    rw [← Real.sinh_sub]; congr 1; ring
  have hK_eq : marginalK (pwcCMinusTerminal β t) (pwcAPlus β t₁ φ₁ 1) =
      ω * Real.sinh u / (Real.sinh v * Real.sinh (u + v)) := by
    rw [marginalK_apply, pwcCMinusTerminal_apply, pwcAPlus_apply,
      show Real.sqrt β = ω from rfl, huv]
    rw [div_sub_div _ _ hsv.ne' hsuv.ne']
    have hnum : ω * Real.cosh v * Real.sinh (u + v) - Real.sinh v * (ω * Real.cosh (u + v)) =
        ω * (Real.sinh (u + v) * Real.cosh v - Real.cosh (u + v) * Real.sinh v) := by ring
    rw [hnum, ← hsh_sub]
  have hK_pos : 0 < marginalK (pwcCMinusTerminal β t) (pwcAPlus β t₁ φ₁ 1) := by
    rw [hK_eq]; positivity
  have hb_ne : pwcBMinusTerminal β t ≠ 0 := by
    rw [pwcBMinusTerminal_apply]; positivity
  have hQuad : pwcAPlus β t₁ φ₁ t + pwcAMinusTerminal β t -
      pwcBMinusTerminal β t ^ 2 /
        marginalK (pwcCMinusTerminal β t) (pwcAPlus β t₁ φ₁ 1) = 0 := by
    rw [pwcAPlus_apply, pwcAMinusTerminal_apply, pwcBMinusTerminal_apply,
      show Real.sqrt β = ω from rfl, hK_eq]
    change ω * Real.cosh u / Real.sinh u + ω * Real.cosh v / Real.sinh v -
      (ω / Real.sinh v) ^ 2 / (ω * Real.sinh u / (Real.sinh v * Real.sinh (u + v))) = 0
    have h1 : ω * Real.cosh u / Real.sinh u + ω * Real.cosh v / Real.sinh v =
        ω * Real.sinh (u + v) / (Real.sinh u * Real.sinh v) := by
      rw [div_add_div _ _ hsu.ne' hsv.ne']
      have hn : ω * Real.cosh u * Real.sinh v + Real.sinh u * (ω * Real.cosh v) =
          ω * (Real.sinh u * Real.cosh v + Real.cosh u * Real.sinh v) := by ring
      rw [hn, ← Real.sinh_add u v]
    have h2 : (ω / Real.sinh v) ^ 2 / (ω * Real.sinh u / (Real.sinh v * Real.sinh (u + v))) =
        ω * Real.sinh (u + v) / (Real.sinh u * Real.sinh v) := by
      field_simp [hω.ne', hsu.ne', hsv.ne', hsuv.ne']
    rw [h1, h2, sub_self]
  have hbK : pwcBMinusTerminal β t /
      marginalK (pwcCMinusTerminal β t) (pwcAPlus β t₁ φ₁ 1) =
      Real.sinh (Real.sqrt β * (t - t₁) + φ₁ + Real.sqrt β * (1 - t)) /
        Real.sinh (Real.sqrt β * (t - t₁) + φ₁) := by
    rw [pwcBMinusTerminal_apply, show Real.sqrt β = ω from rfl, hK_eq]
    change (ω / Real.sinh v) / (ω * Real.sinh u / (Real.sinh v * Real.sinh (u + v))) =
      Real.sinh (u + v) / Real.sinh u
    field_simp [hω.ne', hsu.ne', hsv.ne', hsuv.ne']
  have hlam := terminal_lin_id_aux hβ hφ ht hbK lamP₁ (1 : ℝ)
  simp only [← lambdaPlus_apply, smul_eq_mul, mul_one] at hlam
  refine ⟨hK_pos, hb_ne, hQuad, terminal_lin_id_aux hβ hφ ht hbK θP₁ ν₁, ?_⟩
  linear_combination hlam

end ChapmanKolmogorovPreservation

section TwoIntervalWitness

/-- **Concrete 2-interval PWC protocol witness**: on the 2-interval partition
$0 = t_0 < t_1 = 1/2 < t_2 = 1$ with jumping interaction strength $(\beta_0, \beta_1) = (4, 1)$
and distinct guidance vectors $\nu_0 \neq \nu_1$ on $\mathbb{R}^2$:
1. Forward phase matching at $t_1 = 1/2$ yields a unique $\varphi_1 > 0$ matching
   $a^{(+)}(1/2^+) = a^{(+)}(1/2^-)$.
2. Backward stitching from the terminal interval $[1/2, 1)$ across $t_1 = 1/2$ discharges
   `pwc_chapman_kolmogorov_interval` on $[1/4, 1/2]$ (and
   `pwc_chapman_kolmogorov_initial_interval` on $(0, 1/2]$) as well as
   `pwc_chapman_kolmogorov_terminal_interval` on $[1/2, 1)$.
3. Substituting the stitched coefficients into `repaired_nonzeroIC_marginal_exact_mixture`
   establishes exact $2 \times 2$ Gaussian-mixture closure on both intervals. -/
theorem pwc_two_interval_chapman_kolmogorov_witness :
    let g : PWCGrid 2 :=
      { knots := ![0, 1 / 2, 1]
        knot_zero := rfl
        knot_last := rfl
        strictMono := by
          intro i j hij
          fin_cases i <;> fin_cases j <;> simp_all
          norm_num }
    let πIn : StdSimplex ℝ≥0 (Fin 2) :=
      { weights := Finsupp.equivFunOnFinite.symm ![(1 / 2 : ℝ≥0), 1 / 2]
        nonneg _ := bot_le
        total := by rw [Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_two]; norm_num }
    let mIn : Fin 2 → EuclideanSpace ℝ (Fin 2) :=
      ![WithLp.toLp 2 ![(-1 : ℝ), 0], WithLp.toLp 2 ![(1 : ℝ), 0]]
    let SigIn : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ :=
      ![ar1CovMatrix 2 (1 / 4) (1 / 2), ar1CovMatrix 2 (1 / 9) (1 / 2)]
    let πTar : StdSimplex ℝ≥0 (Fin 2) :=
      { weights := Finsupp.equivFunOnFinite.symm ![(1 / 2 : ℝ≥0), 1 / 2]
        nonneg _ := bot_le
        total := by rw [Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_two]; norm_num }
    let mTar : Fin 2 → EuclideanSpace ℝ (Fin 2) :=
      ![WithLp.toLp 2 ![(1 : ℝ), 3], WithLp.toLp 2 ![(3 : ℝ), 1]]
    let SigTar : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ :=
      ![ar1CovMatrix 2 (1 / 16) (1 / 3), ar1CovMatrix 2 (1 / 25) (1 / 3)]
    let mInBar : EuclideanSpace ℝ (Fin 2) := 0
    let mTarBar : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(2 : ℝ), 2]
    let ν₀ := pwcGuidance g mInBar mTarBar 0
    let ν₁ := pwcGuidance g mInBar mTarBar 1
    let β₀ : ℝ := 4
    let β₁ : ℝ := 1
    let aPlusMid := pwcAPlus β₀ 0 0 (1 / 2)
    β₀ ≠ β₁ ∧ ν₀ ≠ ν₁ ∧
      (∃! φ₁, 0 < φ₁ ∧ pwcAPlus β₁ (1 / 2) φ₁ (1 / 2) = aPlusMid) ∧
      ∃ φ₁, 0 < φ₁ ∧ pwcAPlus β₁ (1 / 2) φ₁ (1 / 2) = aPlusMid ∧
        let θP₁ := pwcThetaPlus β₀ 0 0 0 ν₀ (1 / 2)
        let lamP₁ := lambdaPlus β₀ 0 0 0 (1 / 2)
        let a₁ := pwcAMinusTerminal β₁ (1 / 2)
        let b₁ := pwcBMinusTerminal β₁ (1 / 2)
        let c₁ := pwcCMinusTerminal β₁ (1 / 2)
        let θx₁ := (a₁ - b₁) • ν₁
        let θy₁ := (c₁ - b₁) • ν₁
        let lamx₁ := a₁ - b₁
        let lamy₁ := c₁ - b₁
        let aPlus1 := pwcAPlus β₁ (1 / 2) φ₁ 1
        let θPlus1 := pwcThetaPlus β₁ (1 / 2) φ₁ θP₁ ν₁ 1
        let lamPlus1 := lambdaPlus β₁ (1 / 2) φ₁ lamP₁ 1
        let φ₀' := Real.sqrt β₀ * (1 / 4)
        let θP₀' := pwcThetaPlus β₀ 0 0 0 ν₀ (1 / 4)
        let lamP₀' := lambdaPlus β₀ 0 0 0 (1 / 4)
        (∀ t ∈ Set.Icc (1 / 4 : ℝ) (1 / 2),
          let aP := pwcAPlus β₀ (1 / 4) φ₀' t
          let aM := pwcAMinus β₀ (1 / 2) a₁ t
          let bM := pwcBMinus β₀ (1 / 2) a₁ b₁ t
          let cM := pwcCMinus β₀ (1 / 2) a₁ b₁ c₁ t
          let K := marginalK cM aPlus1
          let θP := pwcThetaPlus β₀ (1 / 4) φ₀' θP₀' ν₀ t
          let θxM := pwcThetaXMinus β₀ (1 / 2) a₁ b₁ θx₁ ν₀ t
          let θyM := pwcThetaYMinus β₀ (1 / 2) a₁ b₁ c₁ θx₁ θy₁ ν₀ t
          let lamP := lambdaPlus β₀ (1 / 4) φ₀' lamP₀' t
          let lamxM := lambdaXMinus β₀ (1 / 2) a₁ b₁ lamx₁ t
          let lamyM := lambdaYMinus β₀ (1 / 2) a₁ b₁ c₁ lamx₁ lamy₁ t
          0 < K ∧ bM ≠ 0 ∧ aP + aM - bM ^ 2 / K = 0 ∧
            θP + θxM + (bM / K) • (θyM - θPlus1) = 0 ∧
            lamP + lamxM + bM * ((lamyM - lamPlus1) / K) = 0) ∧
        (let t := (1 / 4 : ℝ)
         let aP := pwcAPlus β₀ (1 / 4) φ₀' t
         let aM := pwcAMinus β₀ (1 / 2) a₁ t
         let bM := pwcBMinus β₀ (1 / 2) a₁ b₁ t
         let cM := pwcCMinus β₀ (1 / 2) a₁ b₁ c₁ t
         let K := marginalK cM aPlus1
         let θP := pwcThetaPlus β₀ (1 / 4) φ₀' θP₀' ν₀ t
         let θxM := pwcThetaXMinus β₀ (1 / 2) a₁ b₁ θx₁ ν₀ t
         let θyM := pwcThetaYMinus β₀ (1 / 2) a₁ b₁ c₁ θx₁ θy₁ ν₀ t
         let lamP := lambdaPlus β₀ (1 / 4) φ₀' lamP₀' t
         let lamxM := lambdaXMinus β₀ (1 / 2) a₁ b₁ lamx₁ t
         let lamyM := lambdaYMinus β₀ (1 / 2) a₁ b₁ c₁ lamx₁ lamy₁ t
         let sP := θP - aP • ν₀
         let rM := θxM - (aM - bM) • ν₀
         let sM := θyM - (cM - bM) • ν₀
         let sP1 := θPlus1 - aPlus1 • ν₁
         let dBar := marginalDBar bM cM sM aPlus1 sP1 ν₀ ν₁
         let Mk := fun k ↦ marginalMk aP aM bM K (SigTar k)
         let Ak := fun k ↦ shiftedCondMatrix aP aM bM K (SigTar k) lamP lamxM lamyM lamPlus1
         let ck := fun k ↦ shiftedCondOffset aP aM bM K sP rM dBar ν₀ (mTar k) (SigTar k)
         let pIn := multivariateGaussianMixturePDFReal πIn mIn SigIn
         let pCond := shiftedCondMarginal πTar mTar SigTar aP sP 1 aM bM cM rM sM 1
           aPlus1 sP1 1 lamP lamxM lamyM lamPlus1 ν₀ ν₁
         ∀ x, ∫ z, pIn z * pCond z x =
           multivariateGaussianMixturePDFReal (productSimplex πIn πTar)
             (fun p ↦ (Ak p.2).toEuclideanLin (mIn p.1) + ck p.2)
             (fun p ↦ (Mk p.2)⁻¹ + Ak p.2 * SigIn p.1 * (Ak p.2)ᵀ) x) := by
  intro g πIn mIn SigIn πTar mTar SigTar mInBar mTarBar ν₀ ν₁ β₀ β₁ aPlusMid
  have hβ₀ : (0 : ℝ) < β₀ := by norm_num [β₀]
  have hβ₁ : (0 : ℝ) < β₁ := by norm_num [β₁]
  have hβ_ne : β₀ ≠ β₁ := by norm_num [β₀, β₁]
  have hν_ne : ν₀ ≠ ν₁ := by
    intro h
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h
    have hν₀0 : ν₀ 0 = 0 := by
      dsimp only [ν₀, g]
      rw [pwcGuidance_apply, linearInterpolant_apply]
      simp [mInBar]
    have hν₁0 : ν₁ 0 = 1 := by
      dsimp only [ν₁, g]
      rw [pwcGuidance_apply, linearInterpolant_apply]
      simp [mInBar, mTarBar]
    linarith
  have hsqrt4 : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have ha_mid : Real.sqrt β₁ < aPlusMid := by
    dsimp only [aPlusMid, β₀, β₁]
    rw [pwcAPlus_apply, Real.sqrt_one, hsqrt4]
    simp only [sub_zero, add_zero, show (2 : ℝ) * (1 / 2) = 1 by norm_num]
    have hsh1 : 0 < Real.sinh 1 := Real.sinh_pos_iff.mpr one_pos
    rw [lt_div_iff₀ hsh1, one_mul]
    linarith [Real.sinh_lt_cosh 1]
  have huniq := exists_unique_pwcAPlus_phase (1 / 2 : ℝ) hβ₁ ha_mid
  rcases huniq with ⟨φ₁, ⟨hφ₁_pos, hφ₁_eq⟩, hφ₁_uniq⟩
  refine ⟨hβ_ne, hν_ne, ⟨φ₁, ⟨hφ₁_pos, hφ₁_eq⟩, hφ₁_uniq⟩, φ₁, hφ₁_pos, hφ₁_eq, ?_⟩
  intro θP₁ lamP₁ a₁ b₁ c₁ θx₁ θy₁ lamx₁ lamy₁ aPlus1 θPlus1 lamPlus1 φ₀' θP₀' lamP₀'
  have hterm_half := pwc_chapman_kolmogorov_terminal_interval hβ₁ hφ₁_pos θP₁ ν₁ lamP₁
    (1 / 2 : ℝ) ⟨le_rfl, by norm_num⟩
  rcases hterm_half with ⟨hK₁, hb₁_ne, hQuad₁_term, hLin0₁_term, hLinShift₁_term⟩
  have hb₁_pos : 0 < b₁ := by
    dsimp only [b₁]; rw [pwcBMinusTerminal_apply]; positivity
  have ha₁_gt2 : 2 < a₁ := by
    dsimp only [a₁, β₁]
    rw [pwcAMinusTerminal_apply, Real.sqrt_one, one_mul,
      show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, one_mul]
    have hsh : 0 < Real.sinh (1 / 2) := Real.sinh_pos_iff.mpr (by norm_num)
    rw [lt_div_iff₀ hsh, Real.cosh_eq, Real.sinh_eq]
    have hexp1 : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    have hexp_half : Real.exp (1 / 2) < 3 * Real.exp (-(1 / 2)) := by
      calc Real.exp (1 / 2) = Real.exp 1 * Real.exp (-(1 / 2)) := by
            rw [← Real.exp_add]; congr 1; ring
        _ < 3 * Real.exp (-(1 / 2)) := mul_lt_mul_of_pos_right hexp1 (Real.exp_pos _)
    linarith
  have ha₁_nn : 0 ≤ a₁ := by linarith
  have ha₁_ne : a₁ ^ 2 ≠ β₀ := by
    have hsq : 4 < a₁ ^ 2 := by nlinarith
    dsimp only [β₀]; linarith
  have hφ₀' : 0 < φ₀' := by
    dsimp only [φ₀', β₀]; rw [hsqrt4]; norm_num
  have hφ₀_eq : φ₀' = Real.sqrt β₀ * ((1 / 4 : ℝ) - 0) + 0 := by
    dsimp only [φ₀']; ring
  have hQuad₁ : pwcAPlus β₀ (1 / 4) φ₀' (1 / 2) + a₁ - b₁ ^ 2 / marginalK c₁ aPlus1 = 0 := by
    have hsh : pwcAPlus β₀ (1 / 4) φ₀' (1 / 2) = aPlusMid := by
      rw [hφ₀_eq]; exact pwcAPlus_shift_base β₀ 0 (1 / 4) 0 (1 / 2)
    rw [hsh, ← hφ₁_eq]
    exact hQuad₁_term
  have hLin0₁ : pwcThetaPlus β₀ (1 / 4) φ₀' θP₀' ν₀ (1 / 2) + θx₁ +
      (b₁ / marginalK c₁ aPlus1) • (θy₁ - θPlus1) = 0 := by
    have harg : Real.sqrt β₀ * ((1 / 4 : ℝ) - 0) + 0 ≠ 0 := by
      dsimp only [β₀]; rw [hsqrt4]; norm_num
    have hsh : pwcThetaPlus β₀ (1 / 4) φ₀' θP₀' ν₀ (1 / 2) = θP₁ := by
      dsimp only [θP₀', θP₁]
      rw [hφ₀_eq]
      exact pwcThetaPlus_shift_base harg (0 : EuclideanSpace ℝ (Fin 2)) ν₀ (1 / 2)
    rw [hsh]
    rw [pwcThetaPlus_at_left β₁ (1 / 2) hφ₁_pos.ne' θP₁ ν₁] at hLin0₁_term
    exact hLin0₁_term
  have hLinShift₁ : lambdaPlus β₀ (1 / 4) φ₀' lamP₀' (1 / 2) + lamx₁ +
      b₁ * ((lamy₁ - lamPlus1) / marginalK c₁ aPlus1) = 0 := by
    have harg : Real.sqrt β₀ * ((1 / 4 : ℝ) - 0) + 0 ≠ 0 := by
      dsimp only [β₀]; rw [hsqrt4]; norm_num
    have hsh : lambdaPlus β₀ (1 / 4) φ₀' lamP₀' (1 / 2) = lamP₁ := by
      dsimp only [lamP₀', lamP₁]
      rw [hφ₀_eq]
      exact lambdaPlus_shift_base harg 0 (1 / 2)
    rw [hsh]
    rw [lambdaPlus_at_left β₁ (1 / 2) hφ₁_pos.ne' lamP₁] at hLinShift₁_term
    exact hLinShift₁_term
  have hiv := pwc_chapman_kolmogorov_interval (by norm_num : (1 / 4 : ℝ) < 1 / 2) hβ₀ hφ₀'
    ha₁_nn hb₁_pos ha₁_ne hK₁ hQuad₁ hLin0₁ hLinShift₁
  refine ⟨hiv, ?_⟩
  intro t aP aM bM cM K θP θxM θyM lamP lamxM lamyM sP rM sM sP1 dBar Mk Ak ck pIn pCond x
  rcases hiv t ⟨le_rfl, by norm_num⟩ with ⟨hKt, hbMt, hQuadt, hLint, hlamt⟩
  have hSigIn : ∀ j, (SigIn j).PosDef := fun j ↦ by
    fin_cases j <;> exact ar1CovMatrix_posDef 2 (by norm_num) (by norm_num)
  have hSigTar : ∀ k, (SigTar k).PosDef := fun k ↦ by
    fin_cases k <;> exact ar1CovMatrix_posDef 2 (by norm_num) (by norm_num)
  have hsP : thetaPlus sP aP ν₀ = θP := by
    dsimp only [sP]; rw [thetaPlus_apply, sub_add_cancel]
  have hrM : thetaXMinus rM aM bM ν₀ = θxM := by
    dsimp only [rM]; rw [thetaXMinus_apply, sub_add_cancel]
  have hsM : thetaYMinus sM cM bM ν₀ = θyM := by
    dsimp only [sM]; rw [thetaYMinus_apply, sub_add_cancel]
  have hsP1 : thetaPlus sP1 aPlus1 ν₁ = θPlus1 := by
    dsimp only [sP1]; rw [thetaPlus_apply, sub_add_cancel]
  have hdBar : marginalDBar bM cM sM aPlus1 sP1 ν₀ ν₁ = (1 / K) • (θyM - θPlus1) := by
    dsimp only [K]; rw [marginalDBar_apply, hsM, hsP1]
  have hLin0_mix : thetaPlus sP aP ν₀ + thetaXMinus rM aM bM ν₀ +
      bM • marginalDBar bM cM sM aPlus1 sP1 ν₀ ν₁ = 0 := by
    rw [hsP, hrM, hdBar, smul_smul, mul_one_div]
    exact hLint
  exact (repaired_nonzeroIC_marginal_exact_mixture πIn mIn SigIn hSigIn πTar mTar SigTar hSigTar
    aP sP 1 aM bM cM rM sM 1 aPlus1 sP1 1 one_pos one_pos one_pos hKt hbMt
    lamP lamxM lamyM lamPlus1 ν₀ ν₁ hQuadt hLin0_mix hlamt).2.2 x

end TwoIntervalWitness

end Papers.arxiv_2605_00007
