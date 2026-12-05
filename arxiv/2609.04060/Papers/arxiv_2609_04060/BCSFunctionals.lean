module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christian Hainzl, Riccardo Panza, "A simple
   derivation of the zero-temperature BCS functional from the reduced BCS Hamiltonian",
   arXiv:2609.04060 (v1), https://arxiv.org/abs/2609.04060. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2609_04060.Defs
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Scalar Reduction of Finite- and Infinite-Volume BCS Functionals

Formalizes Section 2 (`prop:scalar-reduction`), establishing the pointwise two-dimensional
Cauchy--Schwarz minimization, the exact equivalence of the $(\gamma, \alpha)$, pure-$\alpha$, and
scalar formulations of the finite- and infinite-volume BCS functionals, and the existence and
strict positivity of the infinite-volume BCS gap minimizer $\Delta_\mu > 0$.

## Source correspondence

Corresponds to `BCS_HP.tex` (`arXiv:2609.04060v1`), Section 1
(`eq:BCS-functional`, `eq:intro-shell-BCS`) and Section 2 (`prop:scalar-reduction`,
`eq:finite-gamma-alpha`, `eq:infinite-gamma-alpha`).

## Formalization Notes

None.
-/

public section
noncomputable section

namespace Papers.arxiv_2609_04060

/-! ### Pointwise Two-Dimensional Cauchy--Schwarz and Minimizer Profile -/

private lemma two_mul_mul_sub_ite (ε γ : ℝ) :
    2 * ε * (γ - if ε < 0 then 1 else 0) = |ε| + ε * (2 * γ - 1) := by
  by_cases hε : ε < 0
  · simp only [hε, ↓reduceIte, abs_of_neg hε]; ring
  · simp only [hε, ↓reduceIte, sub_zero, abs_of_nonneg (not_lt.mp hε)]; ring

private lemma mul_norm_sq_sub_ofReal_mul {c : ℝ} (hc : c ≠ 0) (Δ I : ℂ) :
    c * ‖Δ - ((c⁻¹ : ℝ) : ℂ) * I‖ ^ 2 =
      c * ‖Δ‖ ^ 2 - 2 * RCLike.re (star Δ * I) + c⁻¹ * ‖I‖ ^ 2 := by
  have hnorm : ‖Δ - ((c⁻¹ : ℝ) : ℂ) * I‖ ^ 2 =
      ‖Δ‖ ^ 2 - 2 * (c⁻¹ * RCLike.re (star Δ * I)) + (c⁻¹) ^ 2 * ‖I‖ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
      Complex.normSq_apply, Complex.normSq_apply, Complex.normSq_apply]
    change (Δ - ((c⁻¹ : ℝ) : ℂ) * I).re * (Δ - ((c⁻¹ : ℝ) : ℂ) * I).re +
        (Δ - ((c⁻¹ : ℝ) : ℂ) * I).im * (Δ - ((c⁻¹ : ℝ) : ℂ) * I).im =
      (Δ.re * Δ.re + Δ.im * Δ.im) - 2 * (c⁻¹ * (star Δ * I).re) +
        (c⁻¹) ^ 2 * (I.re * I.re + I.im * I.im)
    simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.star_def, Complex.conj_re, Complex.conj_im]
    ring
  rw [hnorm]; field_simp

/-- Elementary two-dimensional Cauchy--Schwarz bound for single-mode BCS minimization. -/
theorem pointwise_bcs_lower_bound (ε : ℝ) (Δ : ℂ) {γ : ℝ} {α : ℂ}
    (hγ : γ ∈ Set.Icc (0 : ℝ) 1) (hα : ‖α‖ ^ 2 = γ * (1 - γ)) :
    |ε| - Real.sqrt (ε ^ 2 + ‖Δ‖ ^ 2) ≤
      2 * ε * (γ - if ε < 0 then 1 else 0) - 2 * RCLike.re (star Δ * α) := by
  have _ := hγ; rw [two_mul_mul_sub_ite]
  have hnorm1 : (2 * γ - 1) ^ 2 + (2 * ‖α‖) ^ 2 = 1 := by
    calc _ = (2 * γ - 1) ^ 2 + 4 * ‖α‖ ^ 2 := by ring
      _ = (2 * γ - 1) ^ 2 + 4 * (γ * (1 - γ)) := by rw [hα]
      _ = 1 := by ring
  have hre : RCLike.re (star Δ * α) ≤ ‖Δ‖ * ‖α‖ := (RCLike.re_le_norm _).trans (by simp)
  have hcs : (-ε * (2 * γ - 1) + ‖Δ‖ * (2 * ‖α‖)) ≤ Real.sqrt (ε ^ 2 + ‖Δ‖ ^ 2) := by
    refine Real.le_sqrt_of_sq_le ?_
    have hid : (-ε * (2 * γ - 1) + ‖Δ‖ * (2 * ‖α‖)) ^ 2 +
        (-ε * (2 * ‖α‖) - ‖Δ‖ * (2 * γ - 1)) ^ 2 =
        (ε ^ 2 + ‖Δ‖ ^ 2) * ((2 * γ - 1) ^ 2 + (2 * ‖α‖) ^ 2) := by ring
    rw [hnorm1, mul_one] at hid; nlinarith [sq_nonneg (-ε * (2 * ‖α‖) - ‖Δ‖ * (2 * γ - 1))]
  linarith

/-- Optimal single-mode one-particle occupation $\gamma(\varepsilon, \Delta)$. -/
@[expose] def optGamma (ε : ℝ) (Δ : ℂ) : ℝ :=
  if ε = 0 ∧ Δ = 0 then 1 else (1 / 2) * (1 - ε / Real.sqrt (ε ^ 2 + ‖Δ‖ ^ 2))

/-- Definitional equation for `optGamma`. -/
lemma optGamma_def (ε : ℝ) (Δ : ℂ) :
    optGamma ε Δ =
      if ε = 0 ∧ Δ = 0 then 1 else (1 / 2) * (1 - ε / Real.sqrt (ε ^ 2 + ‖Δ‖ ^ 2)) := rfl

/-- Optimal single-mode pairing amplitude $\alpha(\varepsilon, \Delta)$. -/
@[expose] def optAlpha (ε : ℝ) (Δ : ℂ) : ℂ :=
  Δ / (2 * (Real.sqrt (ε ^ 2 + ‖Δ‖ ^ 2) : ℂ))

/-- Definitional equation for `optAlpha`. -/
lemma optAlpha_def (ε : ℝ) (Δ : ℂ) :
    optAlpha ε Δ = Δ / (2 * (Real.sqrt (ε ^ 2 + ‖Δ‖ ^ 2) : ℂ)) := rfl

/-- Explicit formula for `optGamma ε Δ` when `Δ ≠ 0`. -/
lemma optGamma_of_ne_zero {ε : ℝ} {Δ : ℂ} (hΔ : Δ ≠ 0) :
    optGamma ε Δ = (1 / 2) * (1 - ε / Real.sqrt (ε ^ 2 + ‖Δ‖ ^ 2)) := by simp [optGamma, hΔ]

/-- The optimal single-mode occupation `optGamma ε Δ` lies in `[0, 1]`. -/
lemma optGamma_mem_Icc (ε : ℝ) (Δ : ℂ) : optGamma ε Δ ∈ Set.Icc (0 : ℝ) 1 := by
  by_cases h0 : ε = 0 ∧ Δ = 0
  · simp [optGamma, h0]
  · simp only [optGamma, h0, ↓reduceIte]
    set r := Real.sqrt (ε ^ 2 + ‖Δ‖ ^ 2)
    have hr_pos : 0 < r := Real.sqrt_pos.mpr (by
      rcases not_and_or.mp h0 with hε | hΔ
      · have := sq_pos_of_ne_zero hε; positivity
      · have := sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hΔ); positivity)
    have habs : |ε| ≤ r := by
      rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg _))
    have h1 := (div_le_one hr_pos).mpr ((le_abs_self ε).trans habs)
    have h2 : -1 ≤ ε / r :=
      (le_div_iff₀ hr_pos).mpr (by linarith [neg_abs_le ε, show (-1 : ℝ) * r = -r by ring])
    constructor <;> linarith

/-- Pure-state admissibility identity `‖optAlpha ε Δ‖ ^ 2 = optGamma ε Δ * (1 - optGamma ε Δ)`. -/
lemma norm_sq_optAlpha (ε : ℝ) (Δ : ℂ) :
    ‖optAlpha ε Δ‖ ^ 2 = optGamma ε Δ * (1 - optGamma ε Δ) := by
  by_cases h0 : ε = 0 ∧ Δ = 0
  · rcases h0 with ⟨rfl, rfl⟩; simp [optAlpha, optGamma]
  · simp only [optGamma, optAlpha, h0, ↓reduceIte]
    set r := Real.sqrt (ε ^ 2 + ‖Δ‖ ^ 2)
    have hr_sq : r ^ 2 = ε ^ 2 + ‖Δ‖ ^ 2 := Real.sq_sqrt (by positivity)
    have hr_ne : r ≠ 0 := by
      intro hr0; rw [hr0, sq, zero_mul] at hr_sq
      rcases not_and_or.mp h0 with hε | hΔ
      · exact absurd (sq_pos_of_ne_zero hε) (by linarith [sq_nonneg ‖Δ‖])
      · exact absurd (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hΔ)) (by linarith [sq_nonneg ε])
    rw [norm_div, norm_mul, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    change (‖Δ‖ / (2 * r)) ^ 2 = (1 / 2) * (1 - ε / r) * (1 - (1 / 2) * (1 - ε / r))
    field_simp; linarith

/-- Equality holds in `pointwise_bcs_lower_bound` at `(optGamma ε Δ, optAlpha ε Δ)`. -/
theorem pointwise_bcs_eq_opt (ε : ℝ) (Δ : ℂ) :
    |ε| - Real.sqrt (ε ^ 2 + ‖Δ‖ ^ 2) =
      2 * ε * (optGamma ε Δ - if ε < 0 then 1 else 0) - 2 * RCLike.re (star Δ * optAlpha ε Δ) := by
  rw [two_mul_mul_sub_ite]
  by_cases h0 : ε = 0 ∧ Δ = 0
  · rcases h0 with ⟨rfl, rfl⟩; simp [optGamma, optAlpha]
  · simp only [optGamma, optAlpha, h0, ↓reduceIte]
    set r := Real.sqrt (ε ^ 2 + ‖Δ‖ ^ 2)
    have hr_sq : r ^ 2 = ε ^ 2 + ‖Δ‖ ^ 2 := Real.sq_sqrt (by positivity)
    have hr_ne : r ≠ 0 := by
      intro hr0; rw [hr0, sq, zero_mul] at hr_sq
      rcases not_and_or.mp h0 with hε | hΔ
      · exact absurd (sq_pos_of_ne_zero hε) (by linarith [sq_nonneg ‖Δ‖])
      · exact absurd (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hΔ)) (by linarith [sq_nonneg ε])
    have hre : RCLike.re (star Δ * (Δ / (2 * (r : ℂ)))) = ‖Δ‖ ^ 2 / (2 * r) := by
      have hmul : star Δ * (Δ / (2 * (r : ℂ))) = ((‖Δ‖ ^ 2 / (2 * r) : ℝ) : ℂ) := by
        rw [← mul_div_assoc, RCLike.star_def, Complex.conj_mul']; push_cast; rfl
      change (star Δ * (Δ / (2 * (r : ℂ)))).re = ‖Δ‖ ^ 2 / (2 * r); rw [hmul, Complex.ofReal_re]
    rw [hre]
    change |ε| - r = |ε| + ε * (2 * ((1 / 2) * (1 - ε / r)) - 1) - 2 * (‖Δ‖ ^ 2 / (2 * r))
    field_simp; linarith

/-- Uniqueness of single-mode minimizers when `Δ ≠ 0`. -/
lemma eq_optGamma_optAlpha_of_pointwise_eq {ε : ℝ} {Δ : ℂ} (hΔ : Δ ≠ 0) {γ : ℝ} {α : ℂ}
    (hγ : γ ∈ Set.Icc (0 : ℝ) 1) (hα : ‖α‖ ^ 2 = γ * (1 - γ))
    (heq : |ε| - Real.sqrt (ε ^ 2 + ‖Δ‖ ^ 2) =
      2 * ε * (γ - if ε < 0 then 1 else 0) - 2 * RCLike.re (star Δ * α)) :
    γ = optGamma ε Δ ∧ α = optAlpha ε Δ := by
  have _ := hγ; rw [two_mul_mul_sub_ite] at heq
  set r := Real.sqrt (ε ^ 2 + ‖Δ‖ ^ 2)
  have hΔ_pos : 0 < ‖Δ‖ := norm_pos_iff.mpr hΔ
  have hr_pos : 0 < r := Real.sqrt_pos.mpr (by positivity)
  have hr_sq : r ^ 2 = ε ^ 2 + ‖Δ‖ ^ 2 := Real.sq_sqrt (by positivity)
  have hnorm1 : (2 * γ - 1) ^ 2 + (2 * ‖α‖) ^ 2 = 1 := by
    calc _ = (2 * γ - 1) ^ 2 + 4 * ‖α‖ ^ 2 := by ring
      _ = (2 * γ - 1) ^ 2 + 4 * (γ * (1 - γ)) := by rw [hα]
      _ = 1 := by ring
  have hre_le : RCLike.re (star Δ * α) ≤ ‖Δ‖ * ‖α‖ := (RCLike.re_le_norm _).trans (by simp)
  have hcs_le : -ε * (2 * γ - 1) + ‖Δ‖ * (2 * ‖α‖) ≤ r := by
    refine Real.le_sqrt_of_sq_le ?_
    have hid : (-ε * (2 * γ - 1) + ‖Δ‖ * (2 * ‖α‖)) ^ 2 +
        (-ε * (2 * ‖α‖) - ‖Δ‖ * (2 * γ - 1)) ^ 2 =
        (ε ^ 2 + ‖Δ‖ ^ 2) * ((2 * γ - 1) ^ 2 + (2 * ‖α‖) ^ 2) := by ring
    rw [hnorm1, mul_one] at hid; nlinarith [sq_nonneg (-ε * (2 * ‖α‖) - ‖Δ‖ * (2 * γ - 1))]
  have hre_eq : RCLike.re (star Δ * α) = ‖Δ‖ * ‖α‖ := by linarith
  have hcs_eq : -ε * (2 * γ - 1) + ‖Δ‖ * (2 * ‖α‖) = r := by linarith
  have horth : -ε * (2 * ‖α‖) - ‖Δ‖ * (2 * γ - 1) = 0 := by
    have hid : (-ε * (2 * γ - 1) + ‖Δ‖ * (2 * ‖α‖)) ^ 2 +
        (-ε * (2 * ‖α‖) - ‖Δ‖ * (2 * γ - 1)) ^ 2 =
        (ε ^ 2 + ‖Δ‖ ^ 2) * ((2 * γ - 1) ^ 2 + (2 * ‖α‖) ^ 2) := by ring
    rw [hcs_eq, hnorm1, mul_one, hr_sq] at hid
    nlinarith [sq_nonneg (-ε * (2 * ‖α‖) - ‖Δ‖ * (2 * γ - 1))]
  have hr_ne : r ≠ 0 := hr_pos.ne'
  have hx : 2 * γ - 1 = -ε / r := by
    have h1 : r ^ 2 * (2 * γ - 1) = -ε * r := by
      calc r ^ 2 * (2 * γ - 1) = (ε ^ 2 + ‖Δ‖ ^ 2) * (2 * γ - 1) := by rw [hr_sq]
        _ = -ε * (-ε * (2 * γ - 1) + ‖Δ‖ * (2 * ‖α‖)) -
              ‖Δ‖ * (-ε * (2 * ‖α‖) - ‖Δ‖ * (2 * γ - 1)) := by ring
        _ = -ε * r := by rw [hcs_eq, horth]; ring
    field_simp; nlinarith
  have hy : 2 * ‖α‖ = ‖Δ‖ / r := by
    have h1 : r ^ 2 * (2 * ‖α‖) = ‖Δ‖ * r := by
      calc r ^ 2 * (2 * ‖α‖) = (ε ^ 2 + ‖Δ‖ ^ 2) * (2 * ‖α‖) := by rw [hr_sq]
        _ = ‖Δ‖ * (-ε * (2 * γ - 1) + ‖Δ‖ * (2 * ‖α‖)) -
              ε * (-ε * (2 * ‖α‖) - ‖Δ‖ * (2 * γ - 1)) := by ring
        _ = ‖Δ‖ * r := by rw [hcs_eq, horth]; ring
    field_simp; nlinarith
  have hγ_eq : γ = optGamma ε Δ := by
    rw [optGamma_of_ne_zero hΔ]; dsimp only [r] at hx
    have : (1 / 2) * (1 - ε / Real.sqrt (ε ^ 2 + ‖Δ‖ ^ 2)) =
        (1 + (-ε / Real.sqrt (ε ^ 2 + ‖Δ‖ ^ 2))) / 2 := by ring
    linarith
  refine ⟨hγ_eq, ?_⟩
  set z : ℂ := star Δ * α
  have hz_im : z.im = 0 := by
    have hns : Complex.normSq z = ‖z‖ ^ 2 := Complex.normSq_eq_norm_sq z
    rw [Complex.normSq_apply, show z.re = ‖Δ‖ * ‖α‖ from hre_eq,
      show ‖z‖ = ‖Δ‖ * ‖α‖ by simp [z]] at hns; nlinarith [sq_nonneg z.im]
  have hz_eq : star Δ * α = ((‖Δ‖ * ‖α‖ : ℝ) : ℂ) := Complex.ext hre_eq hz_im
  have hΔ_mul : Δ * (star Δ * α) = ((‖Δ‖ ^ 2 : ℝ) : ℂ) * α := by
    rw [← mul_assoc, RCLike.star_def, Complex.mul_conj']; push_cast; rfl
  rw [hz_eq] at hΔ_mul
  have hΔ_ne_c : ((‖Δ‖ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hΔ_pos.ne'
  have hr_ne_c : ((r : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr_ne
  have hα_norm_c : ((‖α‖ : ℝ) : ℂ) = ((‖Δ‖ : ℝ) : ℂ) / (2 * (r : ℂ)) := by
    have : 2 * r * ‖α‖ = ‖Δ‖ := by field_simp at hy; linarith
    exact_mod_cast (eq_div_iff (by positivity : (2 * r : ℝ) ≠ 0)).mpr (by linarith)
  calc α = (((‖Δ‖ : ℝ) : ℂ) ^ 2 * α) / ((‖Δ‖ : ℝ) : ℂ) ^ 2 := by field_simp
    _ = (Δ * ((‖Δ‖ * ‖α‖ : ℝ) : ℂ)) / ((‖Δ‖ : ℝ) : ℂ) ^ 2 := by push_cast at hΔ_mul ⊢; rw [hΔ_mul]
    _ = Δ * ((‖α‖ : ℝ) : ℂ) / ((‖Δ‖ : ℝ) : ℂ) := by push_cast; field_simp
    _ = Δ * (((‖Δ‖ : ℝ) : ℂ) / (2 * (r : ℂ))) / ((‖Δ‖ : ℝ) : ℂ) := by rw [hα_norm_c]
    _ = optAlpha ε Δ := by
      have : ((r : ℝ) : ℂ) = (Real.sqrt (ε ^ 2 + ‖Δ‖ ^ 2) : ℂ) := rfl
      rw [this]; unfold optAlpha; field_simp

private lemma optGamma_kinetic_eq (ε : ℝ) (Δ : ℂ) :
    |ε| * (1 - |2 * optGamma ε Δ - 1|) = 2 * ε * (optGamma ε Δ - if ε < 0 then 1 else 0) := by
  by_cases h0 : ε = 0 ∧ Δ = 0
  · rcases h0 with ⟨rfl, rfl⟩; simp
  · simp only [optGamma, h0, ↓reduceIte]
    set r := Real.sqrt (ε ^ 2 + ‖Δ‖ ^ 2)
    have hr_pos : 0 < r := Real.sqrt_pos.mpr (by
      rcases not_and_or.mp h0 with hε | hΔ
      · have := sq_pos_of_ne_zero hε; positivity
      · have := sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hΔ); positivity)
    rw [show 2 * ((1 / 2) * (1 - ε / r)) - 1 = -(ε / r) by ring, abs_neg]
    by_cases hε : ε < 0
    · simp only [hε, ↓reduceIte, abs_of_neg hε, abs_of_neg (div_neg_of_neg_of_pos hε hr_pos)]; ring
    · have hnonneg : 0 ≤ ε := not_lt.mp hε
      simp only [hε, ↓reduceIte, sub_zero, abs_of_nonneg hnonneg,
        abs_of_nonneg (div_nonneg hnonneg hr_pos.le)]; ring

private lemma measurable_optGamma (μ : ℝ) (Δ : ℂ) :
    Measurable (fun p : Momentum3 ↦ optGamma (‖p‖ ^ 2 - μ) Δ) :=
  Measurable.ite ((isClosed_eq ((continuous_norm.pow 2).sub continuous_const)
    continuous_const).measurableSet.inter
    (isClosed_eq continuous_const continuous_const).measurableSet) measurable_const (by fun_prop)

private lemma measurable_optAlpha (μ : ℝ) (Δ : ℂ) :
    Measurable (fun p : Momentum3 ↦ optAlpha (‖p‖ ^ 2 - μ) Δ) := by unfold optAlpha; fun_prop

/-! ### Finite- and Infinite-Volume Scalar Reduction -/

private lemma quad_sub_linear_bdd {c N x : ℝ} (hc : 0 < c) :
    -N ^ 2 / (4 * c) ≤ c * x ^ 2 - N * x := by
  have hsq : 0 ≤ c * (x - N / (2 * c)) ^ 2 := mul_nonneg hc.le (sq_nonneg _)
  have hc_ne : c ≠ 0 := hc.ne'; field_simp at hsq ⊢; linarith

/-- Coercivity lower bound `0 < c * x ^ 2 - N * x` for sufficiently large `x`. -/
lemma quad_sub_linear_pos {c N x : ℝ} (hc : 0 < c) (hx1 : 1 < x) (hx2 : (N + 1) / c < x) :
    0 < c * x ^ 2 - N * x := by
  have h1 : N + 1 < x * c := (div_lt_iff₀ hc).mp hx2; nlinarith

private lemma abs_sub_sqrt_sq_add_ge_neg_norm (ε : ℝ) {x : ℝ} (hx : 0 ≤ x) :
    -x ≤ |ε| - Real.sqrt (|ε| ^ 2 + x ^ 2) := by
  have hsq : Real.sqrt (|ε| ^ 2 + x ^ 2) ≤ |ε| + x :=
    Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith [abs_nonneg ε]⟩
  linarith

/-- Quadratic-minus-linear lower bound on `bcsScalarEnergyFin L μ g Δ`. -/
lemma bcsScalarEnergyFin_lower_quad {L μ g : ℝ} (hμ : 1 < μ) (hg : 0 < g) (Δ : ℂ) :
    (Real.sqrt μ * L ^ 3 / g) * ‖Δ‖ ^ 2 - ((shellFinset L μ).card : ℝ) * ‖Δ‖ ≤
      bcsScalarEnergyFin L μ g Δ := by
  have _ := hμ; have _ := hg; rw [bcsScalarEnergyFin_def]
  have hsum : -((shellFinset L μ).card : ℝ) * ‖Δ‖ ≤
      ∑ n ∈ shellFinset L μ,
        (|modeEnergy L μ n| - Real.sqrt (|modeEnergy L μ n| ^ 2 + ‖Δ‖ ^ 2)) := by
    calc _ = ∑ _n ∈ shellFinset L μ, (-‖Δ‖) := by simp [neg_mul]
      _ ≤ _ := Finset.sum_le_sum fun n _ ↦ abs_sub_sqrt_sq_add_ge_neg_norm _ (norm_nonneg Δ)
  linarith

/-- The range of `bcsScalarEnergyFin L μ g` is bounded below. -/
lemma bddBelow_range_bcsScalarEnergyFin {L μ g : ℝ} (hL : 0 < L) (hμ : 1 < μ) (hg : 0 < g) :
    BddBelow (Set.range (bcsScalarEnergyFin L μ g)) := by
  set c : ℝ := Real.sqrt μ * L ^ 3 / g; set N : ℝ := ((shellFinset L μ).card : ℝ)
  refine ⟨-N ^ 2 / (4 * c), ?_⟩; rintro _ ⟨Δ, rfl⟩
  exact (quad_sub_linear_bdd (by positivity) (x := ‖Δ‖)).trans
    (bcsScalarEnergyFin_lower_quad hμ hg Δ)

/-- Completing-the-square identity relating `bcsFunctionalFin` and a scalar field `Δ`. -/
lemma bcsFunctionalFin_add_sq_of_pointwise {L μ g : ℝ} (hL : 0 < L) (hμ : 1 < μ)
    (hg : 0 < g) (γ : (Fin 3 → ℤ) → ℝ) (α : (Fin 3 → ℤ) → ℂ) (Δ : ℂ) :
    bcsFunctionalFin L μ g γ α +
        (Real.sqrt μ * L ^ 3 / g) *
          ‖Δ - ((g / (Real.sqrt μ * L ^ 3) : ℝ) : ℂ) * ∑ n ∈ shellFinset L μ, α n‖ ^ 2 =
      (Real.sqrt μ * L ^ 3 / g) * ‖Δ‖ ^ 2 +
        ∑ n ∈ shellFinset L μ,
          (2 * modeEnergy L μ n * (γ n - if modeEnergy L μ n < 0 then 1 else 0) -
            2 * RCLike.re (star Δ * α n)) := by
  have hμ_pos : 0 < Real.sqrt μ := Real.sqrt_pos.mpr (by linarith)
  set c : ℝ := Real.sqrt μ * L ^ 3 / g; have hc : c ≠ 0 := by simp only [c]; positivity
  set S : ℂ := ∑ n ∈ shellFinset L μ, α n
  have hsq_exp := mul_norm_sq_sub_ofReal_mul hc Δ S
  have hc_inv : c⁻¹ = g / (Real.sqrt μ * L ^ 3) := by simp only [c, inv_div]
  have hre_sum : RCLike.re (star Δ * S) = ∑ n ∈ shellFinset L μ, RCLike.re (star Δ * α n) := by
    simp only [S, Finset.mul_sum, map_sum]
  have hsum_mode :
      2 * ∑ n ∈ shellFinset L μ,
        modeEnergy L μ n * (γ n - if ‖latticePoint L n‖ ^ 2 < μ then 1 else 0) =
      2 * ∑ n ∈ shellFinset L μ,
        modeEnergy L μ n * (γ n - if modeEnergy L μ n < 0 then 1 else 0) :=
    congrArg (2 * ·) (Finset.sum_congr rfl fun n _ ↦ by simp only [modeEnergy_def, sub_neg])
  have h2re : 2 * ∑ n ∈ shellFinset L μ, RCLike.re (star Δ * α n) =
      ∑ n ∈ shellFinset L μ, 2 * RCLike.re (star Δ * α n) :=
    Finset.mul_sum _ _ _
  rw [bcsFunctionalFin_def, ← hc_inv]; dsimp only [c, S] at hsq_exp hre_sum ⊢
  rw [hsq_exp, hre_sum, hsum_mode, h2re, Finset.mul_sum, Finset.sum_sub_distrib]
  ring

/-- Lower bound of the finite-volume $(\gamma, \alpha)$ BCS functional by `bcsMinEnergyFin`. -/
theorem bcsScalarEnergyFin_le_bcsFunctionalFin {L μ g : ℝ} (hL : 0 < L) (hμ : 1 < μ) (hg : 0 < g)
    {γ : (Fin 3 → ℤ) → ℝ} {α : (Fin 3 → ℤ) → ℂ} (hadm : IsAdmissibleDensityFin L μ γ α) :
    bcsMinEnergyFin L μ g ≤ bcsFunctionalFin L μ g γ α := by
  set Δ₀ : ℂ := ((g / (Real.sqrt μ * L ^ 3) : ℝ) : ℂ) * ∑ n ∈ shellFinset L μ, α n
  have h1 := csInf_le (bddBelow_range_bcsScalarEnergyFin hL hμ hg) ⟨Δ₀, rfl⟩
  have h2 : bcsScalarEnergyFin L μ g Δ₀ ≤ bcsFunctionalFin L μ g γ α := by
    have heq := bcsFunctionalFin_add_sq_of_pointwise hL hμ hg γ α Δ₀
    simp only [Δ₀, sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      mul_zero, add_zero] at heq
    rw [bcsScalarEnergyFin_def, heq]
    refine add_le_add_right (Finset.sum_le_sum fun n hn ↦ ?_) _
    rw [sq_abs]
    exact pointwise_bcs_lower_bound (modeEnergy L μ n) Δ₀ (hadm n hn).1 (hadm n hn).2
  exact h1.trans h2

/-- Equivalence of eq. (2.4) and the finite-volume scalar BCS minimum. -/
theorem bcsMinEnergyFin_eq_inf_bcsFunctionalFin {L μ g : ℝ} (hL : 0 < L) (hμ : 1 < μ) (hg : 0 < g) :
    bcsMinEnergyFin L μ g =
      sInf {E : ℝ | ∃ γ α, IsAdmissibleDensityFin L μ γ α ∧ E = bcsFunctionalFin L μ g γ α} := by
  set S_fun : Set ℝ :=
    {E : ℝ | ∃ γ α, IsAdmissibleDensityFin L μ γ α ∧ E = bcsFunctionalFin L μ g γ α}
  have hlower : ∀ E ∈ S_fun, bcsMinEnergyFin L μ g ≤ E := by
    rintro _ ⟨γ, α, hadm, rfl⟩; exact bcsScalarEnergyFin_le_bcsFunctionalFin hL hμ hg hadm
  have hne : S_fun.Nonempty := ⟨_, fun _ ↦ 1 / 2, fun _ ↦ (1 / 2 : ℂ), fun _ _ ↦ by norm_num, rfl⟩
  refine le_antisymm (le_csInf hne hlower) ?_
  rw [bcsMinEnergyFin_def]; refine le_csInf (Set.range_nonempty _) ?_
  rintro _ ⟨Δ, rfl⟩
  let γΔ : (Fin 3 → ℤ) → ℝ := fun n ↦ optGamma (modeEnergy L μ n) Δ
  let αΔ : (Fin 3 → ℤ) → ℂ := fun n ↦ optAlpha (modeEnergy L μ n) Δ
  have h1 := csInf_le ⟨bcsMinEnergyFin L μ g, hlower⟩
    ⟨γΔ, αΔ, fun n _ ↦ ⟨optGamma_mem_Icc _ _, norm_sq_optAlpha _ _⟩, rfl⟩
  have heq := bcsFunctionalFin_add_sq_of_pointwise hL hμ hg γΔ αΔ Δ
  have hsum_pt : ∑ n ∈ shellFinset L μ,
      (|modeEnergy L μ n| - Real.sqrt (|modeEnergy L μ n| ^ 2 + ‖Δ‖ ^ 2)) =
      ∑ n ∈ shellFinset L μ,
        (2 * modeEnergy L μ n * (γΔ n - if modeEnergy L μ n < 0 then 1 else 0) -
          2 * RCLike.re (star Δ * αΔ n)) :=
    Finset.sum_congr rfl fun n _ ↦ by rw [sq_abs]; exact pointwise_bcs_eq_opt (modeEnergy L μ n) Δ
  have hsc : bcsScalarEnergyFin L μ g Δ = bcsFunctionalFin L μ g γΔ αΔ +
      (Real.sqrt μ * L ^ 3 / g) *
        ‖Δ - ((g / (Real.sqrt μ * L ^ 3) : ℝ) : ℂ) * ∑ n ∈ shellFinset L μ, αΔ n‖ ^ 2 := by
    rw [bcsScalarEnergyFin_def, hsum_pt, ← heq]
  have hnonneg : 0 ≤ (Real.sqrt μ * L ^ 3 / g) *
      ‖Δ - ((g / (Real.sqrt μ * L ^ 3) : ℝ) : ℂ) * ∑ n ∈ shellFinset L μ, αΔ n‖ ^ 2 := by positivity
  linarith

/-! ### Infinite-Volume Shell Compactness and Scalar Reduction -/

/-- The continuous interacting momentum shell `shellCont μ` is compact. -/
lemma isCompact_shellCont (μ : ℝ) : IsCompact (shellCont μ) := by
  have hclosed : IsClosed (shellCont μ) := by
    rw [shellCont_def]
    exact isClosed_le (continuous_abs.comp ((continuous_norm.pow 2).sub continuous_const))
      continuous_const
  have hsub : shellCont μ ⊆ Metric.closedBall (0 : Momentum3) (Real.sqrt (max 0 (μ + 1))) := by
    intro p hp; rw [Metric.mem_closedBall, dist_zero_right]; rw [mem_shellCont_iff] at hp
    exact Real.le_sqrt_of_sq_le
      ((by linarith [le_abs_self (‖p‖ ^ 2 - μ)] : ‖p‖ ^ 2 ≤ μ + 1).trans (le_max_right _ _))
  exact (isCompact_closedBall (0 : Momentum3) (Real.sqrt (max 0 (μ + 1)))).of_isClosed_subset
    hclosed hsub

/-- The continuous interacting momentum shell `shellCont μ` is measurable. -/
lemma measurableSet_shellCont (μ : ℝ) : MeasurableSet (shellCont μ) :=
  (isCompact_shellCont μ).measurableSet

/-- The continuous interacting momentum shell `shellCont μ` has finite Lebesgue measure. -/
lemma volume_shellCont_lt_top (μ : ℝ) : MeasureTheory.volume (shellCont μ) < ⊤ :=
  (isCompact_shellCont μ).measure_lt_top

private lemma bcsScalarEnergyInf_lower_quad {μ g : ℝ} (hμ : 1 < μ) (hg : 0 < g) (Δ : ℂ) :
    (Real.sqrt μ / g) * ‖Δ‖ ^ 2 -
        (MeasureTheory.volume.real (shellCont μ) * (2 * Real.pi)⁻¹ ^ 3) * ‖Δ‖ ≤
      bcsScalarEnergyInf μ g Δ := by
  have _ := hμ; have _ := hg; rw [bcsScalarEnergyInf_def]
  have hle : ∫ p in shellCont μ, (-‖Δ‖) * (2 * Real.pi)⁻¹ ^ 3 ≤
      ∫ p in shellCont μ,
        (|‖p‖ ^ 2 - μ| - Real.sqrt ((‖p‖ ^ 2 - μ) ^ 2 + ‖Δ‖ ^ 2)) * (2 * Real.pi)⁻¹ ^ 3 := by
    refine MeasureTheory.setIntegral_mono_on
      (MeasureTheory.integrableOn_const (hs := (volume_shellCont_lt_top μ).ne))
      (ContinuousOn.integrableOn_compact (isCompact_shellCont μ) (by fun_prop))
      (measurableSet_shellCont μ) fun p _ ↦ ?_
    refine mul_le_mul_of_nonneg_right ?_ (by positivity : 0 ≤ (2 * Real.pi)⁻¹ ^ 3)
    have h1 := abs_sub_sqrt_sq_add_ge_neg_norm (‖p‖ ^ 2 - μ) (norm_nonneg Δ)
    rw [sq_abs] at h1; exact h1
  have hconst_val : ∫ _p in shellCont μ, (-‖Δ‖) * (2 * Real.pi)⁻¹ ^ 3 =
      -(MeasureTheory.volume.real (shellCont μ) * (2 * Real.pi)⁻¹ ^ 3) * ‖Δ‖ := by
    rw [MeasureTheory.setIntegral_const, smul_eq_mul]; ring
  linarith

/-- The range of `bcsScalarEnergyInf μ g` is bounded below. -/
lemma bddBelow_range_bcsScalarEnergyInf {μ g : ℝ} (hμ : 1 < μ) (hg : 0 < g) :
    BddBelow (Set.range (bcsScalarEnergyInf μ g)) := by
  set c : ℝ := Real.sqrt μ / g
  set V : ℝ := MeasureTheory.volume.real (shellCont μ) * (2 * Real.pi)⁻¹ ^ 3
  refine ⟨-V ^ 2 / (4 * c), ?_⟩; rintro _ ⟨Δ, rfl⟩
  exact (quad_sub_linear_bdd (by positivity) (x := ‖Δ‖)).trans
    (bcsScalarEnergyInf_lower_quad hμ hg Δ)

private lemma integrableOn_shell_kin {μ : ℝ} {γ : Momentum3 → ℝ} (hγ_meas : Measurable γ)
    (hγ_Icc : ∀ p ∈ shellCont μ, γ p ∈ Set.Icc (0 : ℝ) 1) :
    MeasureTheory.IntegrableOn
      (fun p : Momentum3 ↦ (‖p‖ ^ 2 - μ) * (γ p - if ‖p‖ ^ 2 < μ then 1 else 0) *
        (2 * Real.pi)⁻¹ ^ 3) (shellCont μ) := by
  set w : ℝ := (2 * Real.pi)⁻¹ ^ 3; have hw : 0 ≤ w := by positivity
  have hset : MeasurableSet {p : Momentum3 | ‖p‖ ^ 2 < μ} :=
    isOpen_lt (continuous_norm.pow 2) continuous_const |>.measurableSet
  have hmeas : Measurable
      (fun p : Momentum3 ↦ (‖p‖ ^ 2 - μ) * (γ p - if ‖p‖ ^ 2 < μ then 1 else 0) * w) :=
    (((continuous_norm.pow 2).sub continuous_const).measurable.mul
      (hγ_meas.sub (Measurable.ite hset measurable_const measurable_const))).mul_const w
  refine MeasureTheory.Integrable.mono'
    (MeasureTheory.integrableOn_const (volume_shellCont_lt_top μ).ne (C := 1 * 1 * w))
    hmeas.aestronglyMeasurable ?_
  rw [MeasureTheory.ae_restrict_iff' (measurableSet_shellCont μ)]
  refine Filter.Eventually.of_forall fun p hp_mem ↦ ?_
  rw [mem_shellCont_iff] at hp_mem; rcases hγ_Icc p hp_mem with ⟨h0, h1⟩
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg hw]
  refine mul_le_mul_of_nonneg_right (mul_le_mul hp_mem ?_ (abs_nonneg _) zero_le_one) hw
  rw [abs_le]; split_ifs <;> constructor <;> linarith

private lemma bcsFunctionalInf_add_sq_of_pointwise {μ g : ℝ} (hμ : 1 < μ) (hg : 0 < g)
    {γ : Momentum3 → ℝ} {α : Momentum3 → ℂ} (hγ_meas : Measurable γ) (hα_meas : Measurable α)
    (hγ_Icc : ∀ p ∈ shellCont μ, γ p ∈ Set.Icc (0 : ℝ) 1)
    (hα_ae : ∀ᵐ p ∂(MeasureTheory.volume.restrict (shellCont μ)), ‖α p‖ ^ 2 = γ p * (1 - γ p))
    (Δ : ℂ) :
    bcsFunctionalInf μ g γ α +
        (Real.sqrt μ / g) *
          ‖Δ - ((g / Real.sqrt μ : ℝ) : ℂ) *
            ∫ p in shellCont μ, α p * ((2 * Real.pi)⁻¹ ^ 3 : ℂ)‖ ^ 2 =
      (Real.sqrt μ / g) * ‖Δ‖ ^ 2 +
        ∫ p in shellCont μ,
          (2 * (‖p‖ ^ 2 - μ) * (γ p - if ‖p‖ ^ 2 < μ then 1 else 0) -
            2 * RCLike.re (star Δ * α p)) * (2 * Real.pi)⁻¹ ^ 3 := by
  have hμ_pos : 0 < Real.sqrt μ := Real.sqrt_pos.mpr (by linarith)
  set c : ℝ := Real.sqrt μ / g; have hc : c ≠ 0 := by simp only [c]; positivity
  set w : ℝ := (2 * Real.pi)⁻¹ ^ 3; have hw : 0 ≤ w := by positivity
  set Iα : ℂ := ∫ p in shellCont μ, α p * (w : ℂ)
  have hint_α : MeasureTheory.IntegrableOn (fun p : Momentum3 ↦ α p * (w : ℂ)) (shellCont μ) := by
    refine MeasureTheory.Integrable.mono'
      (MeasureTheory.integrableOn_const (volume_shellCont_lt_top μ).ne (C := (1 / 2) * w))
      ((hα_meas.mul_const _).aestronglyMeasurable) ?_
    rw [MeasureTheory.ae_restrict_iff' (measurableSet_shellCont μ)]
    filter_upwards [MeasureTheory.ae_of_all _ hγ_Icc,
      (MeasureTheory.ae_restrict_iff' (measurableSet_shellCont μ)).mp hα_ae] with p hγp hαp hp_mem
    rcases hγp hp_mem with ⟨h0, h1⟩
    have hα_sq : ‖α p‖ ^ 2 ≤ (1 / 2) ^ 2 := by rw [hαp hp_mem]; nlinarith [sq_nonneg (γ p - 1 / 2)]
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hw]
    exact mul_le_mul_of_nonneg_right ((sq_le_sq₀ (norm_nonneg _) (by norm_num)).mp hα_sq) hw
  have hint_kin := integrableOn_shell_kin hγ_meas hγ_Icc
  have hint_re : MeasureTheory.IntegrableOn (fun p : Momentum3 ↦ RCLike.re (star Δ * α p) * w)
      (shellCont μ) := by
    refine (Complex.reCLM.integrable_comp (hint_α.const_mul (star Δ))).congr
      (Filter.Eventually.of_forall fun p ↦ ?_)
    have : star Δ * (α p * (w : ℂ)) = (star Δ * α p) * (w : ℂ) := by ring
    change (star Δ * (α p * (w : ℂ))).re = (star Δ * α p).re * w
    rw [this, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]; ring
  have hre_int : RCLike.re (star Δ * Iα) = ∫ p in shellCont μ, RCLike.re (star Δ * α p) * w := by
    have hmul : star Δ * Iα = ∫ p in shellCont μ, star Δ * (α p * (w : ℂ)) :=
      (MeasureTheory.integral_const_mul (star Δ) _).symm
    have hcomp := Complex.reCLM.integral_comp_comm (hint_α.const_mul (star Δ))
    change (star Δ * Iα).re = _; rw [hmul, ← Complex.reCLM_apply, ← hcomp]
    refine MeasureTheory.setIntegral_congr_fun (measurableSet_shellCont μ) fun p _ ↦ ?_
    have : star Δ * (α p * (w : ℂ)) = (star Δ * α p) * (w : ℂ) := by ring
    change (star Δ * (α p * (w : ℂ))).re = (star Δ * α p).re * w
    rw [this, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]; ring
  have hsq_exp := mul_norm_sq_sub_ofReal_mul hc Δ Iα
  have hc_inv : c⁻¹ = g / Real.sqrt μ := by simp only [c, inv_div]
  have hsub_int :
      2 * (∫ p in shellCont μ, (‖p‖ ^ 2 - μ) * (γ p - if ‖p‖ ^ 2 < μ then 1 else 0) * w) -
        2 * (∫ p in shellCont μ, RCLike.re (star Δ * α p) * w) =
      ∫ p in shellCont μ,
        (2 * (‖p‖ ^ 2 - μ) * (γ p - if ‖p‖ ^ 2 < μ then 1 else 0) -
          2 * RCLike.re (star Δ * α p)) * w := by
    rw [← MeasureTheory.integral_const_mul, ← MeasureTheory.integral_const_mul,
      ← MeasureTheory.integral_sub (hint_kin.const_mul 2) (hint_re.const_mul 2)]
    refine MeasureTheory.setIntegral_congr_fun (measurableSet_shellCont μ) fun p _ ↦ ?_; ring
  rw [bcsFunctionalInf_def]
  have hcast : ((2 * Real.pi)⁻¹ ^ 3 : ℂ) = (((2 * Real.pi)⁻¹ ^ 3 : ℝ) : ℂ) := by push_cast; rfl
  rw [hcast, ← hc_inv]; dsimp only [c, w, Iα] at hsq_exp hre_int hsub_int ⊢
  rw [hsq_exp, hre_int]; linarith

/-- Lower bound of the infinite-volume $(\gamma, \alpha)$ BCS functional by `bcsMinEnergyInf`. -/
theorem bcsScalarEnergyInf_le_bcsFunctionalInf {μ g : ℝ} (hμ : 1 < μ) (hg : 0 < g)
    {γ : Momentum3 → ℝ} {α : Momentum3 → ℂ} (hadm : IsAdmissibleDensityInf μ γ α) :
    bcsMinEnergyInf μ g ≤ bcsFunctionalInf μ g γ α := by
  rcases hadm with ⟨hγ_meas, hα_meas, hγ_Icc, hα_ae⟩
  set Δ₀ : ℂ := ((g / Real.sqrt μ : ℝ) : ℂ) * ∫ p in shellCont μ, α p * ((2 * Real.pi)⁻¹ ^ 3 : ℂ)
  have h1 := csInf_le (bddBelow_range_bcsScalarEnergyInf hμ hg) ⟨Δ₀, rfl⟩
  have heq := bcsFunctionalInf_add_sq_of_pointwise hμ hg hγ_meas hα_meas hγ_Icc hα_ae Δ₀
  simp only [Δ₀, sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    mul_zero, add_zero] at heq
  have hint_sc : MeasureTheory.IntegrableOn (fun p : Momentum3 ↦
        (|‖p‖ ^ 2 - μ| - Real.sqrt ((‖p‖ ^ 2 - μ) ^ 2 + ‖Δ₀‖ ^ 2)) * (2 * Real.pi)⁻¹ ^ 3)
      (shellCont μ) MeasureTheory.volume :=
    ContinuousOn.integrableOn_compact (isCompact_shellCont μ) (by fun_prop)
  have hint_rhs : MeasureTheory.IntegrableOn (fun p : Momentum3 ↦
        (2 * (‖p‖ ^ 2 - μ) * (γ p - if ‖p‖ ^ 2 < μ then 1 else 0) -
          2 * RCLike.re (star Δ₀ * α p)) * (2 * Real.pi)⁻¹ ^ 3)
      (shellCont μ) MeasureTheory.volume := by
    have hre_int : MeasureTheory.IntegrableOn (fun p : Momentum3 ↦
          2 * RCLike.re (star Δ₀ * α p) * (2 * Real.pi)⁻¹ ^ 3) (shellCont μ) := by
      have hm : Measurable
          (fun p : Momentum3 ↦ 2 * RCLike.re (star Δ₀ * α p) * (2 * Real.pi)⁻¹ ^ 3) :=
        (measurable_const.mul
          (Complex.measurable_re.comp (measurable_const.mul hα_meas))).mul_const _
      refine MeasureTheory.Integrable.mono'
        (MeasureTheory.integrableOn_const (volume_shellCont_lt_top μ).ne
          (C := 2 * (‖Δ₀‖ * (1 / 2)) * (2 * Real.pi)⁻¹ ^ 3)) hm.aestronglyMeasurable ?_
      rw [MeasureTheory.ae_restrict_iff' (measurableSet_shellCont μ)]
      filter_upwards [MeasureTheory.ae_of_all _ hγ_Icc,
        (MeasureTheory.ae_restrict_iff' (measurableSet_shellCont μ)).mp hα_ae] with p hγp hαp hp_mem
      rcases hγp hp_mem with ⟨h0, h1'⟩
      have hα_le : ‖α p‖ ≤ 1 / 2 := (sq_le_sq₀ (norm_nonneg _) (by norm_num)).mp
        (by rw [hαp hp_mem]; nlinarith [sq_nonneg (γ p - 1 / 2)])
      have hre_le : |RCLike.re (star Δ₀ * α p)| ≤ ‖Δ₀‖ * (1 / 2) :=
        (Complex.abs_re_le_norm _).trans (by simp; nlinarith [norm_nonneg Δ₀, hα_le])
      rw [Real.norm_eq_abs, abs_mul, abs_mul, Nat.abs_ofNat,
        abs_of_nonneg (by positivity : 0 ≤ (2 * Real.pi)⁻¹ ^ 3)]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hre_le zero_le_two)
        (by positivity : 0 ≤ (2 * Real.pi)⁻¹ ^ 3)
    exact ((integrableOn_shell_kin hγ_meas hγ_Icc).const_mul 2 |>.sub hre_int).congr
      (Filter.Eventually.of_forall fun p ↦ by
        change 2 * ((‖p‖ ^ 2 - μ) * (γ p - if ‖p‖ ^ 2 < μ then 1 else 0) * (2 * Real.pi)⁻¹ ^ 3) -
          2 * RCLike.re (star Δ₀ * α p) * (2 * Real.pi)⁻¹ ^ 3 = _; ring)
  have h2 : bcsScalarEnergyInf μ g Δ₀ ≤ bcsFunctionalInf μ g γ α := by
    rw [bcsScalarEnergyInf_def, heq]
    refine add_le_add_right (MeasureTheory.setIntegral_mono_ae_restrict hint_sc hint_rhs ?_) _
    rw [Filter.EventuallyLE, MeasureTheory.ae_restrict_iff' (measurableSet_shellCont μ)]
    filter_upwards [MeasureTheory.ae_of_all _ hγ_Icc,
      (MeasureTheory.ae_restrict_iff' (measurableSet_shellCont μ)).mp hα_ae] with p hγp hαp hp_mem
    have hpt := pointwise_bcs_lower_bound (‖p‖ ^ 2 - μ) Δ₀ (hγp hp_mem) (hαp hp_mem)
    simp only [sub_neg] at hpt
    exact mul_le_mul_of_nonneg_right hpt (by positivity : 0 ≤ (2 * Real.pi)⁻¹ ^ 3)
  exact h1.trans h2

/-- Equivalence of eq. (2.5) and the infinite-volume scalar BCS minimum. -/
theorem bcsMinEnergyInf_eq_inf_bcsFunctionalInf {μ g : ℝ} (hμ : 1 < μ) (hg : 0 < g) :
    bcsMinEnergyInf μ g =
      sInf {E : ℝ | ∃ γ α, IsAdmissibleDensityInf μ γ α ∧ E = bcsFunctionalInf μ g γ α} := by
  set S_fun : Set ℝ :=
    {E : ℝ | ∃ γ α, IsAdmissibleDensityInf μ γ α ∧ E = bcsFunctionalInf μ g γ α}
  have hlower : ∀ E ∈ S_fun, bcsMinEnergyInf μ g ≤ E := by
    rintro _ ⟨γ, α, hadm, rfl⟩; exact bcsScalarEnergyInf_le_bcsFunctionalInf hμ hg hadm
  have hne : S_fun.Nonempty := ⟨_, fun _ ↦ 1 / 2, fun _ ↦ (1 / 2 : ℂ),
    ⟨measurable_const, measurable_const, fun _ _ ↦ by norm_num,
      Filter.Eventually.of_forall fun _ ↦ by norm_num⟩, rfl⟩
  refine le_antisymm (le_csInf hne hlower) ?_
  rw [bcsMinEnergyInf_def]; refine le_csInf (Set.range_nonempty _) ?_
  rintro _ ⟨Δ, rfl⟩
  let γΔ : Momentum3 → ℝ := fun p ↦ optGamma (‖p‖ ^ 2 - μ) Δ
  let αΔ : Momentum3 → ℂ := fun p ↦ optAlpha (‖p‖ ^ 2 - μ) Δ
  have h1 := csInf_le ⟨bcsMinEnergyInf μ g, hlower⟩
    ⟨γΔ, αΔ, ⟨measurable_optGamma μ Δ, measurable_optAlpha μ Δ,
      fun p _ ↦ optGamma_mem_Icc _ _,
      Filter.Eventually.of_forall fun p ↦ norm_sq_optAlpha _ _⟩, rfl⟩
  have heq := bcsFunctionalInf_add_sq_of_pointwise hμ hg (measurable_optGamma μ Δ)
    (measurable_optAlpha μ Δ) (fun p _ ↦ optGamma_mem_Icc _ _)
    (Filter.Eventually.of_forall fun p ↦ norm_sq_optAlpha _ _) Δ
  have hsc : bcsScalarEnergyInf μ g Δ = bcsFunctionalInf μ g γΔ αΔ +
      (Real.sqrt μ / g) * ‖Δ - ((g / Real.sqrt μ : ℝ) : ℂ) *
        ∫ p in shellCont μ, αΔ p * ((2 * Real.pi)⁻¹ ^ 3 : ℂ)‖ ^ 2 := by
    rw [bcsScalarEnergyInf_def, heq]; congr 1
    refine MeasureTheory.setIntegral_congr_fun (measurableSet_shellCont μ) fun p _ ↦ ?_
    have hpt := pointwise_bcs_eq_opt (‖p‖ ^ 2 - μ) Δ; simp only [sub_neg] at hpt; rw [← hpt]
  have hnonneg : 0 ≤ (Real.sqrt μ / g) * ‖Δ - ((g / Real.sqrt μ : ℝ) : ℂ) *
      ∫ p in shellCont μ, αΔ p * ((2 * Real.pi)⁻¹ ^ 3 : ℂ)‖ ^ 2 := by positivity
  linarith

/-- Equivalence of eq. (1.4) and the infinite-volume scalar BCS minimum. -/
theorem bcsMinEnergyInf_eq_inf_bcsFunctionalAlphaInf {μ g : ℝ} (hμ : 1 < μ) (hg : 0 < g) :
    bcsMinEnergyInf μ g =
      sInf {E : ℝ | ∃ α, IsAdmissibleAlphaInf μ α ∧ E = bcsFunctionalAlphaInf μ g α} := by
  set S_fun : Set ℝ :=
    {E : ℝ | ∃ α, IsAdmissibleAlphaInf μ α ∧ E = bcsFunctionalAlphaInf μ g α}
  have hlower : ∀ E ∈ S_fun, bcsMinEnergyInf μ g ≤ E := by
    rintro _ ⟨α, ⟨hα_meas, hα_le, hint⟩, rfl⟩
    let γ : Momentum3 → ℝ := fun p ↦
      if ‖p‖ ^ 2 < μ then (1 / 2) * (1 + Real.sqrt (1 - 4 * ‖α p‖ ^ 2))
      else (1 / 2) * (1 - Real.sqrt (1 - 4 * ‖α p‖ ^ 2))
    have hset_lt : MeasurableSet {p : Momentum3 | ‖p‖ ^ 2 < μ} :=
      (isOpen_lt (continuous_norm.pow 2) continuous_const).measurableSet
    have hadm_dens : IsAdmissibleDensityInf μ γ α := by
      refine ⟨Measurable.ite hset_lt (by fun_prop) (by fun_prop), hα_meas, fun p _ ↦ ?_,
        Filter.Eventually.of_forall fun p ↦ ?_⟩
      · have h0 : 0 ≤ 1 - 4 * ‖α p‖ ^ 2 := by have := hα_le p; nlinarith [norm_nonneg (α p)]
        have h1 : Real.sqrt (1 - 4 * ‖α p‖ ^ 2) ≤ 1 :=
          Real.sqrt_le_iff.mpr ⟨zero_le_one, by nlinarith [sq_nonneg ‖α p‖]⟩
        have h2 := Real.sqrt_nonneg (1 - 4 * ‖α p‖ ^ 2)
        dsimp only [γ]; split_ifs <;> constructor <;> linarith
      · have h0 : 0 ≤ 1 - 4 * ‖α p‖ ^ 2 := by have := hα_le p; nlinarith [norm_nonneg (α p)]
        dsimp only [γ]; have hsq := Real.sq_sqrt h0; split_ifs <;> nlinarith
    have h1 := bcsScalarEnergyInf_le_bcsFunctionalInf hμ hg hadm_dens
    have h2 : bcsFunctionalInf μ g γ α ≤ bcsFunctionalAlphaInf μ g α := by
      rw [bcsFunctionalInf_def, bcsFunctionalAlphaInf_def]
      have h_eq_on : 2 * (∫ p in shellCont μ,
            (‖p‖ ^ 2 - μ) * (γ p - if ‖p‖ ^ 2 < μ then 1 else 0) * (2 * Real.pi)⁻¹ ^ 3) =
          ∫ p in shellCont μ,
            |‖p‖ ^ 2 - μ| * (1 - Real.sqrt (1 - 4 * ‖α p‖ ^ 2)) * (2 * Real.pi)⁻¹ ^ 3 := by
        rw [← MeasureTheory.integral_const_mul]
        refine MeasureTheory.setIntegral_congr_fun (measurableSet_shellCont μ) fun p _ ↦ ?_
        dsimp only [γ]
        by_cases hp : ‖p‖ ^ 2 < μ
        · simp only [hp, ↓reduceIte, abs_of_neg (sub_neg.mpr hp)]; ring
        · simp only [hp, ↓reduceIte, sub_zero, abs_of_nonneg (sub_nonneg.mpr (not_lt.mp hp))]; ring
      have h_set_le := MeasureTheory.setIntegral_le_integral (s := shellCont μ) hint
        (Filter.Eventually.of_forall fun p ↦ by
          have h0 : 0 ≤ 1 - 4 * ‖α p‖ ^ 2 := by have := hα_le p; nlinarith [norm_nonneg (α p)]
          have h1 : Real.sqrt (1 - 4 * ‖α p‖ ^ 2) ≤ 1 :=
            Real.sqrt_le_iff.mpr ⟨zero_le_one, by nlinarith [sq_nonneg ‖α p‖]⟩
          have : 0 ≤ 1 - Real.sqrt (1 - 4 * ‖α p‖ ^ 2) := by linarith
          positivity)
      linarith
    exact h1.trans h2
  have hne : S_fun.Nonempty := ⟨_, fun _ ↦ 0, ⟨measurable_const, fun _ ↦ by norm_num, by simp⟩, rfl⟩
  refine le_antisymm (le_csInf hne hlower) ?_
  rw [bcsMinEnergyInf_def]; refine le_csInf (Set.range_nonempty _) ?_
  rintro _ ⟨Δ, rfl⟩
  let αΔ : Momentum3 → ℂ := Set.indicator (shellCont μ) (fun p ↦ optAlpha (‖p‖ ^ 2 - μ) Δ)
  have heq_ind : (fun p : Momentum3 ↦
        |‖p‖ ^ 2 - μ| * (1 - Real.sqrt (1 - 4 * ‖αΔ p‖ ^ 2)) * (2 * Real.pi)⁻¹ ^ 3) =
      Set.indicator (shellCont μ) (fun p : Momentum3 ↦
        |‖p‖ ^ 2 - μ| * (1 - Real.sqrt (1 - 4 * ‖optAlpha (‖p‖ ^ 2 - μ) Δ‖ ^ 2)) *
          (2 * Real.pi)⁻¹ ^ 3) := by
    ext p; by_cases hp : p ∈ shellCont μ <;> simp [αΔ, hp]
  have hadmΔ : IsAdmissibleAlphaInf μ αΔ := by
    refine ⟨(measurable_optAlpha μ Δ).indicator (measurableSet_shellCont μ), fun p ↦ ?_, ?_⟩
    · by_cases hp : p ∈ shellCont μ
      · simp only [αΔ, Set.indicator_of_mem hp]
        have hsq : ‖optAlpha (‖p‖ ^ 2 - μ) Δ‖ ^ 2 ≤ (1 / 2) ^ 2 := by
          rw [norm_sq_optAlpha]; have := optGamma_mem_Icc (‖p‖ ^ 2 - μ) Δ
          nlinarith [sq_nonneg (optGamma (‖p‖ ^ 2 - μ) Δ - 1 / 2)]
        exact (sq_le_sq₀ (norm_nonneg _) (by norm_num)).mp hsq
      · simp [αΔ, hp]
    · rw [heq_ind]
      refine MeasureTheory.IntegrableOn.integrable_indicator ?_ (measurableSet_shellCont μ)
      have hmeas : Measurable (fun p : Momentum3 ↦
          |‖p‖ ^ 2 - μ| * (1 - Real.sqrt (1 - 4 * ‖optAlpha (‖p‖ ^ 2 - μ) Δ‖ ^ 2)) *
            (2 * Real.pi)⁻¹ ^ 3) :=
        (((continuous_norm.pow 2).sub continuous_const).abs.measurable.mul
          (measurable_const.sub (Real.continuous_sqrt.measurable.comp (measurable_const.sub
            (measurable_const.mul ((measurable_optAlpha μ Δ).norm.pow_const 2)))))).mul_const _
      refine MeasureTheory.Integrable.mono'
        (MeasureTheory.integrableOn_const (volume_shellCont_lt_top μ).ne
          (C := 1 * 2 * (2 * Real.pi)⁻¹ ^ 3)) hmeas.aestronglyMeasurable ?_
      rw [MeasureTheory.ae_restrict_iff' (measurableSet_shellCont μ)]
      refine Filter.Eventually.of_forall fun p hp_mem ↦ ?_
      rw [mem_shellCont_iff] at hp_mem
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_abs,
        abs_of_nonneg (by positivity : 0 ≤ (2 * Real.pi)⁻¹ ^ 3)]
      refine mul_le_mul_of_nonneg_right
        (mul_le_mul hp_mem ?_ (abs_nonneg _) zero_le_one) (by positivity : 0 ≤ (2 * Real.pi)⁻¹ ^ 3)
      have h0 := Real.sqrt_nonneg (1 - 4 * ‖optAlpha (‖p‖ ^ 2 - μ) Δ‖ ^ 2)
      have h1 : Real.sqrt (1 - 4 * ‖optAlpha (‖p‖ ^ 2 - μ) Δ‖ ^ 2) ≤ 1 :=
        Real.sqrt_le_iff.mpr ⟨zero_le_one, by nlinarith [sq_nonneg ‖optAlpha (‖p‖ ^ 2 - μ) Δ‖]⟩
      rw [abs_le]; constructor <;> linarith
  have h1 := csInf_le ⟨bcsMinEnergyInf μ g, hlower⟩ ⟨αΔ, hadmΔ, rfl⟩
  have heq_f : bcsFunctionalAlphaInf μ g αΔ =
      bcsFunctionalInf μ g (fun p ↦ optGamma (‖p‖ ^ 2 - μ) Δ)
        (fun p ↦ optAlpha (‖p‖ ^ 2 - μ) Δ) := by
    rw [bcsFunctionalAlphaInf_def, bcsFunctionalInf_def, heq_ind,
      MeasureTheory.integral_indicator (measurableSet_shellCont μ)]
    have h_int_a : ∫ p in shellCont μ, αΔ p * ((2 * Real.pi)⁻¹ ^ 3 : ℂ) =
        ∫ p in shellCont μ, optAlpha (‖p‖ ^ 2 - μ) Δ * ((2 * Real.pi)⁻¹ ^ 3 : ℂ) :=
      MeasureTheory.setIntegral_congr_fun (measurableSet_shellCont μ) fun p hp ↦ by simp [αΔ, hp]
    rw [h_int_a]; congr 1; rw [← MeasureTheory.integral_const_mul]
    refine MeasureTheory.setIntegral_congr_fun (measurableSet_shellCont μ) fun p _ ↦ ?_
    rw [norm_sq_optAlpha,
      show 1 - 4 * (optGamma (‖p‖ ^ 2 - μ) Δ * (1 - optGamma (‖p‖ ^ 2 - μ) Δ)) =
        (2 * optGamma (‖p‖ ^ 2 - μ) Δ - 1) ^ 2 by ring, Real.sqrt_sq_eq_abs]
    have hpt := optGamma_kinetic_eq (‖p‖ ^ 2 - μ) Δ; simp only [sub_neg] at hpt
    calc _ = (2 * (‖p‖ ^ 2 - μ) * (optGamma (‖p‖ ^ 2 - μ) Δ - if ‖p‖ ^ 2 < μ then 1 else 0)) *
          (2 * Real.pi)⁻¹ ^ 3 := by rw [hpt]
      _ = _ := by ring
  have heq_sq := bcsFunctionalInf_add_sq_of_pointwise hμ hg (measurable_optGamma μ Δ)
    (measurable_optAlpha μ Δ) (fun p _ ↦ optGamma_mem_Icc _ _)
    (Filter.Eventually.of_forall fun p ↦ norm_sq_optAlpha _ _) Δ
  have hsc : bcsScalarEnergyInf μ g Δ =
      bcsFunctionalInf μ g (fun p ↦ optGamma (‖p‖ ^ 2 - μ) Δ) (fun p ↦ optAlpha (‖p‖ ^ 2 - μ) Δ) +
        (Real.sqrt μ / g) * ‖Δ - ((g / Real.sqrt μ : ℝ) : ℂ) *
          ∫ p in shellCont μ, optAlpha (‖p‖ ^ 2 - μ) Δ * ((2 * Real.pi)⁻¹ ^ 3 : ℂ)‖ ^ 2 := by
    rw [bcsScalarEnergyInf_def, heq_sq]; congr 1
    refine MeasureTheory.setIntegral_congr_fun (measurableSet_shellCont μ) fun p _ ↦ ?_
    have hpt := pointwise_bcs_eq_opt (‖p‖ ^ 2 - μ) Δ; simp only [sub_neg] at hpt; rw [← hpt]
  have hnonneg : 0 ≤ (Real.sqrt μ / g) * ‖Δ - ((g / Real.sqrt μ : ℝ) : ℂ) *
      ∫ p in shellCont μ, optAlpha (‖p‖ ^ 2 - μ) Δ * ((2 * Real.pi)⁻¹ ^ 3 : ℂ)‖ ^ 2 := by positivity
  linarith

/-! ### Existence of Minimizers and Gap Equations (`prop:scalar-reduction`) -/

/-- Phase-invariance of `bcsScalarEnergyFin L μ g` in `Δ`. -/
lemma bcsScalarEnergyFin_norm (L μ g : ℝ) (Δ : ℂ) :
    bcsScalarEnergyFin L μ g (‖Δ‖ : ℂ) = bcsScalarEnergyFin L μ g Δ := by
  simp [bcsScalarEnergyFin_def]

/-- Vanishing of `bcsScalarEnergyFin L μ g` at `Δ = 0`. -/
lemma bcsScalarEnergyFin_zero (L μ g : ℝ) : bcsScalarEnergyFin L μ g 0 = 0 := by
  simp [bcsScalarEnergyFin_def, Real.sqrt_sq_eq_abs]

private lemma bcsScalarEnergyInf_norm (μ g : ℝ) (Δ : ℂ) :
    bcsScalarEnergyInf μ g (‖Δ‖ : ℂ) = bcsScalarEnergyInf μ g Δ := by simp [bcsScalarEnergyInf_def]

private lemma bcsScalarEnergyInf_zero (μ g : ℝ) : bcsScalarEnergyInf μ g 0 = 0 := by
  simp [bcsScalarEnergyInf_def, Real.sqrt_sq_eq_abs]

/-- Continuity of `t ↦ bcsScalarEnergyInf μ g (t : ℂ)` on `ℝ`. -/
lemma continuous_bcsScalarEnergyInf_ofReal (μ g : ℝ) :
    Continuous (fun t : ℝ ↦ bcsScalarEnergyInf μ g (t : ℂ)) := by
  refine continuous_iff_continuousAt.mpr fun t₀ ↦ ?_
  simp only [bcsScalarEnergyInf_def, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  refine Filter.Tendsto.add
    ((by fun_prop : Continuous fun t : ℝ ↦ Real.sqrt μ / g * t ^ 2).tendsto t₀) ?_
  refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence
    (fun _ : Momentum3 ↦ (1 + Real.sqrt (1 + (|t₀| + 1) ^ 2)) * (2 * Real.pi)⁻¹ ^ 3)
    (Filter.Eventually.of_forall fun t ↦ (by fun_prop : Continuous fun p : Momentum3 ↦
      (|‖p‖ ^ 2 - μ| - Real.sqrt ((‖p‖ ^ 2 - μ) ^ 2 + t ^ 2)) *
        (2 * Real.pi)⁻¹ ^ 3).aestronglyMeasurable) ?_
    (MeasureTheory.integrableOn_const (hs := (volume_shellCont_lt_top μ).ne))
    (Filter.Eventually.of_forall fun p ↦ (by fun_prop : Continuous fun t : ℝ ↦
      (|‖p‖ ^ 2 - μ| - Real.sqrt ((‖p‖ ^ 2 - μ) ^ 2 + t ^ 2)) *
        (2 * Real.pi)⁻¹ ^ 3).tendsto t₀)
  filter_upwards [Metric.ball_mem_nhds t₀ zero_lt_one] with t ht
  rw [MeasureTheory.ae_restrict_iff' (measurableSet_shellCont μ)]
  refine Filter.Eventually.of_forall fun p hp_mem ↦ ?_; rw [mem_shellCont_iff] at hp_mem
  have ht_le : |t| ≤ |t₀| + 1 := by
    rw [Metric.mem_ball, Real.dist_eq] at ht; linarith [abs_sub_abs_le_abs_sub t t₀]
  have hsq1 : (‖p‖ ^ 2 - μ) ^ 2 ≤ 1 := by
    have : (‖p‖ ^ 2 - μ) ^ 2 = |‖p‖ ^ 2 - μ| ^ 2 := (sq_abs _).symm
    nlinarith [abs_nonneg (‖p‖ ^ 2 - μ)]
  have hsq2 : t ^ 2 ≤ (|t₀| + 1) ^ 2 := by
    have : t ^ 2 = |t| ^ 2 := (sq_abs _).symm; nlinarith [abs_nonneg t]
  have hsr := Real.sqrt_le_sqrt (by linarith : (‖p‖ ^ 2 - μ) ^ 2 + t ^ 2 ≤ 1 + (|t₀| + 1) ^ 2)
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (2 * Real.pi)⁻¹ ^ 3)]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  have hsub := abs_sub_le (|‖p‖ ^ 2 - μ|) 0 (Real.sqrt ((‖p‖ ^ 2 - μ) ^ 2 + t ^ 2))
  simp only [sub_zero, zero_sub, abs_neg, abs_abs,
    abs_of_nonneg (Real.sqrt_nonneg ((‖p‖ ^ 2 - μ) ^ 2 + t ^ 2))] at hsub
  linarith

/-- Derivative of `s ↦ bcsScalarEnergyInf μ g (s : ℂ)` at `t > 0`. -/
lemma hasDerivAt_bcsScalarEnergyInf {μ g t : ℝ} (hμ : 1 < μ) (hg : 0 < g) (ht : 0 < t) :
    HasDerivAt (fun s : ℝ ↦ bcsScalarEnergyInf μ g (s : ℂ))
      (2 * (Real.sqrt μ / g) * t -
        t * ∫ p in shellCont μ,
          (Real.sqrt (|‖p‖ ^ 2 - μ| ^ 2 + t ^ 2))⁻¹ * (2 * Real.pi)⁻¹ ^ 3) t := by
  have _ := hμ; have _ := hg
  have hcont_d : Continuous (fun p : Momentum3 ↦
      (-(t / Real.sqrt ((‖p‖ ^ 2 - μ) ^ 2 + t ^ 2))) * (2 * Real.pi)⁻¹ ^ 3) :=
    (Continuous.neg (Continuous.div continuous_const
      (Real.continuous_sqrt.comp (by fun_prop)) fun _ ↦
      Real.sqrt_ne_zero'.mpr (by positivity))).mul continuous_const
  have hderiv_int : HasDerivAt
      (fun s : ℝ ↦ ∫ p in shellCont μ,
        (|‖p‖ ^ 2 - μ| - Real.sqrt ((‖p‖ ^ 2 - μ) ^ 2 + s ^ 2)) * (2 * Real.pi)⁻¹ ^ 3)
      (∫ p in shellCont μ,
        (-(t / Real.sqrt ((‖p‖ ^ 2 - μ) ^ 2 + t ^ 2))) * (2 * Real.pi)⁻¹ ^ 3) t := by
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F' := fun s p ↦ (-(s / Real.sqrt ((‖p‖ ^ 2 - μ) ^ 2 + s ^ 2))) * (2 * Real.pi)⁻¹ ^ 3)
      (Metric.ball_mem_nhds t (by linarith))
      (Filter.Eventually.of_forall fun s ↦ (by fun_prop : Continuous fun p : Momentum3 ↦
        (|‖p‖ ^ 2 - μ| - Real.sqrt ((‖p‖ ^ 2 - μ) ^ 2 + s ^ 2)) *
          (2 * Real.pi)⁻¹ ^ 3).aestronglyMeasurable)
      (ContinuousOn.integrableOn_compact (isCompact_shellCont μ) (by fun_prop))
      hcont_d.aestronglyMeasurable ?_
      (MeasureTheory.integrableOn_const (volume_shellCont_lt_top μ).ne
        (C := (2 * Real.pi)⁻¹ ^ 3)) ?_).2
    · refine Filter.Eventually.of_forall fun p s hs ↦ ?_
      rw [Metric.mem_ball, Real.dist_eq] at hs
      have hs_pos : 0 < s := by linarith [neg_abs_le (s - t)]
      have hsr_ge : s ≤ Real.sqrt ((‖p‖ ^ 2 - μ) ^ 2 + s ^ 2) := by
        calc s = Real.sqrt (s ^ 2) := (Real.sqrt_sq hs_pos.le).symm
          _ ≤ Real.sqrt ((‖p‖ ^ 2 - μ) ^ 2 + s ^ 2) :=
            Real.sqrt_le_sqrt (by linarith [sq_nonneg (‖p‖ ^ 2 - μ)])
      rw [Real.norm_eq_abs, abs_mul, abs_neg, abs_div, abs_of_pos hs_pos,
        abs_of_pos (Real.sqrt_pos.mpr (by positivity)),
        abs_of_nonneg (by positivity : 0 ≤ (2 * Real.pi)⁻¹ ^ 3)]
      exact (mul_le_mul_of_nonneg_right ((div_le_one (by positivity)).mpr hsr_ge)
        (by positivity : 0 ≤ (2 * Real.pi)⁻¹ ^ 3)).trans_eq (one_mul _)
    · refine Filter.Eventually.of_forall fun p s hs ↦ ?_
      rw [Metric.mem_ball, Real.dist_eq] at hs
      have hs_pos : 0 < s := by linarith [neg_abs_le (s - t)]
      have h1 : HasDerivAt (fun r : ℝ ↦ (‖p‖ ^ 2 - μ) ^ 2 + r ^ 2) (2 * s) s := by
        simpa using (hasDerivAt_pow 2 s).const_add ((‖p‖ ^ 2 - μ) ^ 2)
      have h3 := ((h1.sqrt (by positivity)).const_sub (|‖p‖ ^ 2 - μ|)).mul_const
        ((2 * Real.pi)⁻¹ ^ 3)
      convert h3 using 1
      have hsr_ne : Real.sqrt ((‖p‖ ^ 2 - μ) ^ 2 + s ^ 2) ≠ 0 := by positivity
      field_simp
  have h1 : HasDerivAt (fun s : ℝ ↦ (Real.sqrt μ / g) * s ^ 2) (2 * (Real.sqrt μ / g) * t) t := by
    convert (hasDerivAt_pow 2 t).const_mul (Real.sqrt μ / g) using 1; ring
  have hpull : (∫ p in shellCont μ,
        (-(t / Real.sqrt ((‖p‖ ^ 2 - μ) ^ 2 + t ^ 2))) * (2 * Real.pi)⁻¹ ^ 3) =
      -(t * ∫ p in shellCont μ,
        (Real.sqrt (|‖p‖ ^ 2 - μ| ^ 2 + t ^ 2))⁻¹ * (2 * Real.pi)⁻¹ ^ 3) := by
    rw [← MeasureTheory.integral_const_mul, ← MeasureTheory.integral_neg]
    refine MeasureTheory.setIntegral_congr_fun (measurableSet_shellCont μ) fun p _ ↦ ?_
    rw [sq_abs]; ring
  convert h1.add hderiv_int using 1
  · ext s; rw [bcsScalarEnergyInf_def]; simp [Complex.norm_real, Real.norm_eq_abs, sq_abs]
  · rw [hpull]; ring

/-- Existence of a nonnegative finite-volume BCS gap minimizer $\Delta_{L,\mu} \ge 0$. -/
theorem exists_gapFin {L μ g : ℝ} (hL : 0 < L) (hμ : 1 < μ) (hg : 0 < g) :
    ∃ Δ₀ : ℝ, 0 ≤ Δ₀ ∧ bcsScalarEnergyFin L μ g (Δ₀ : ℂ) = bcsMinEnergyFin L μ g := by
  let f : ℝ → ℝ := fun t ↦ bcsScalarEnergyFin L μ g (t : ℂ)
  have hf_cont : Continuous f := by unfold f; simp only [bcsScalarEnergyFin_def]; fun_prop
  set c : ℝ := Real.sqrt μ * L ^ 3 / g; set N : ℝ := ((shellFinset L μ).card : ℝ)
  have hc : 0 < c := by positivity
  set R : ℝ := max 1 ((N + 1) / c)
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  rcases isCompact_Icc.exists_isMinOn (Set.nonempty_Icc.mpr hR_pos.le) hf_cont.continuousOn with
    ⟨Δ₀, hΔ₀_mem, hΔ₀_min⟩
  refine ⟨Δ₀, hΔ₀_mem.1, le_antisymm ?_
    (csInf_le (bddBelow_range_bcsScalarEnergyFin hL hμ hg) ⟨(Δ₀ : ℂ), rfl⟩)⟩
  rw [bcsMinEnergyFin_def]; refine le_csInf (Set.range_nonempty _) ?_
  rintro _ ⟨Δ, rfl⟩; rw [← bcsScalarEnergyFin_norm L μ g Δ]
  by_cases hR : ‖Δ‖ ≤ R
  · exact hΔ₀_min ⟨norm_nonneg Δ, hR⟩
  · push Not at hR
    have h0 : f Δ₀ ≤ 0 := (hΔ₀_min ⟨le_rfl, hR_pos.le⟩).trans_eq (bcsScalarEnergyFin_zero L μ g)
    have hquad := bcsScalarEnergyFin_lower_quad (L := L) hμ hg (‖Δ‖ : ℂ)
    have hpos := quad_sub_linear_pos hc ((le_max_left _ _).trans_lt hR)
      ((le_max_right _ _).trans_lt hR)
    change f Δ₀ ≤ bcsScalarEnergyFin L μ g (‖Δ‖ : ℂ)
    simp only [Complex.norm_real, Real.norm_of_nonneg (norm_nonneg Δ)] at hquad; linarith

private def shellAnn (μ δ : ℝ) (k : ℕ) : Set Momentum3 :=
  Metric.ball (0 : Momentum3) (Real.sqrt μ + ((k : ℝ) + 1) * δ) \
    Metric.closedBall (0 : Momentum3) (Real.sqrt μ + ((k : ℝ) + 1 / 2) * δ)

private lemma shellAnn_subset_shellCont {μ δ : ℝ} (hμ : 1 < μ) (hδ : 0 < δ) {k : ℕ}
    (hk : ((k : ℝ) + 1) * δ ≤ 1 / (3 * Real.sqrt μ)) : shellAnn μ δ k ⊆ shellCont μ := by
  intro p hp
  rw [shellAnn, Set.mem_sdiff, Metric.mem_ball, Metric.mem_closedBall, dist_zero_right,
    not_le] at hp
  rw [mem_shellCont_iff, abs_le]
  have hlo : μ < ‖p‖ ^ 2 := by
    have : Real.sqrt μ ≤ Real.sqrt μ + ((k : ℝ) + 1 / 2) * δ := by
      linarith [show 0 ≤ ((k : ℝ) + 1 / 2) * δ by positivity]
    nlinarith [Real.sq_sqrt (by linarith : 0 ≤ μ), norm_nonneg p, Real.sqrt_nonneg μ]
  have hdiff_nonneg : 0 ≤ ‖p‖ - Real.sqrt μ := by
    linarith [show 0 ≤ ((k : ℝ) + 1 / 2) * δ by positivity]
  have hdiff_le : ‖p‖ - Real.sqrt μ ≤ 1 / (3 * Real.sqrt μ) := by linarith
  have h2 : ‖p‖ + Real.sqrt μ ≤ 3 * Real.sqrt μ := by
    have : 1 / (3 * Real.sqrt μ) ≤ Real.sqrt μ := by
      rw [div_le_iff₀ (by positivity)]; nlinarith [Real.sq_sqrt (by linarith : 0 ≤ μ)]
    linarith
  have h3 : ‖p‖ ^ 2 - μ = (‖p‖ - Real.sqrt μ) * (‖p‖ + Real.sqrt μ) := by
    nlinarith [Real.sq_sqrt (by linarith : 0 ≤ μ)]
  have hprod1 : (1 / (3 * Real.sqrt μ)) * (3 * Real.sqrt μ) = 1 := by field_simp
  constructor
  · linarith
  · rw [h3]; nlinarith [norm_nonneg p, Real.sqrt_nonneg μ]

private lemma volume_real_shellAnn_ge {μ δ : ℝ} (hμ : 0 < μ) (hδ : 0 < δ) (k : ℕ) :
    (μ * δ / 2) * MeasureTheory.volume.real (Metric.ball (0 : Momentum3) 1) ≤
      MeasureTheory.volume.real (shellAnn μ δ k) := by
  set r₁ := Real.sqrt μ + ((k : ℝ) + 1 / 2) * δ
  set r₂ := Real.sqrt μ + ((k : ℝ) + 1) * δ
  have hr₁ : 0 ≤ r₁ := by positivity
  have hr₂ : 0 ≤ r₂ := by positivity
  have hr_lt : r₁ < r₂ := by dsimp only [r₁, r₂]; linarith
  have hcb_ne : MeasureTheory.volume (Metric.closedBall (0 : Momentum3) r₁) ≠ ⊤ :=
    (MeasureTheory.measure_closedBall_lt_top (x := (0 : Momentum3)) (r := r₁)).ne
  have hdiff := MeasureTheory.measure_sdiff (Metric.closedBall_subset_ball hr_lt)
    measurableSet_closedBall.nullMeasurableSet hcb_ne
  have hvol_real : MeasureTheory.volume.real (shellAnn μ δ k) =
      MeasureTheory.volume.real (Metric.ball (0 : Momentum3) r₂) -
        MeasureTheory.volume.real (Metric.closedBall (0 : Momentum3) r₁) := by
    dsimp only [shellAnn]; rw [MeasureTheory.measureReal_def, hdiff,
      ENNReal.toReal_sub_of_le (MeasureTheory.measure_mono (Metric.closedBall_subset_ball hr_lt))
        MeasureTheory.measure_ball_lt_top.ne]
    rfl
  set r₁' := r₁ + δ / 4; have hr₁' : 0 ≤ r₁' := by positivity
  have hcb_le' : MeasureTheory.volume.real (Metric.closedBall (0 : Momentum3) r₁) ≤
      r₁' ^ 3 * MeasureTheory.volume.real (Metric.ball (0 : Momentum3) 1) := by
    have hr₁_lt' : r₁ < r₁' := by dsimp only [r₁']; linarith
    have hm' := ENNReal.toReal_mono (MeasureTheory.measure_ball_lt_top (μ := MeasureTheory.volume)
      (x := (0 : Momentum3)) (r := r₁')).ne
      (MeasureTheory.measure_mono (Metric.closedBall_subset_ball hr₁_lt'))
    rw [MeasureTheory.measureReal_def, MeasureTheory.measureReal_def]
    rw [MeasureTheory.Measure.addHaar_ball MeasureTheory.volume (0 : Momentum3) hr₁',
      finrank_euclideanSpace, Fintype.card_fin, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (by positivity)] at hm'
    exact hm'
  have hb_r₂_real : MeasureTheory.volume.real (Metric.ball (0 : Momentum3) r₂) =
      r₂ ^ 3 * MeasureTheory.volume.real (Metric.ball (0 : Momentum3) 1) := by
    rw [MeasureTheory.measureReal_def,
      MeasureTheory.Measure.addHaar_ball MeasureTheory.volume (0 : Momentum3) hr₂,
      finrank_euclideanSpace, Fintype.card_fin, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (by positivity)]
    rfl
  have hcube : μ * δ / 2 ≤ r₂ ^ 3 - r₁' ^ 3 := by
    have hd : r₂ - r₁' = δ / 4 := by dsimp only [r₁', r₁, r₂]; ring
    have hfac : r₂ ^ 3 - r₁' ^ 3 = (r₂ - r₁') * (r₂ ^ 2 + r₂ * r₁' + r₁' ^ 2) := by ring
    have hr2_ge : Real.sqrt μ ≤ r₂ := by
      dsimp only [r₂]; linarith [show 0 ≤ ((k : ℝ) + 1) * δ by positivity]
    have hr1_ge : Real.sqrt μ ≤ r₁' := by
      dsimp only [r₁', r₁]; linarith [show 0 ≤ ((k : ℝ) + 1 / 2) * δ + δ / 4 by positivity]
    have hsqμ : Real.sqrt μ ^ 2 = μ := Real.sq_sqrt hμ.le
    have hsr0 : 0 ≤ Real.sqrt μ := Real.sqrt_nonneg μ
    have hsum3 : 3 * μ ≤ r₂ ^ 2 + r₂ * r₁' + r₁' ^ 2 := by nlinarith
    rw [hfac, hd]; nlinarith
  have hv1 : 0 ≤ MeasureTheory.volume.real (Metric.ball (0 : Momentum3) 1) :=
    MeasureTheory.measureReal_nonneg
  rw [hvol_real, hb_r₂_real]; nlinarith

private lemma pointwise_shellAnn_bound {μ δ : ℝ} (hμ : 1 < μ) (hδ : 0 < δ) {k : ℕ}
    (hk : ((k : ℝ) + 1) * δ ≤ 1 / (3 * Real.sqrt μ)) {p : Momentum3}
    (hp : p ∈ shellAnn μ δ k) :
    |‖p‖ ^ 2 - μ| - Real.sqrt ((‖p‖ ^ 2 - μ) ^ 2 + δ ^ 2) ≤
      -δ ^ 2 / (9 * Real.sqrt μ * ((k : ℝ) + 1) * δ) := by
  rw [shellAnn, Set.mem_sdiff, Metric.mem_ball, Metric.mem_closedBall, dist_zero_right,
    not_le] at hp
  have he_pos : 0 < ‖p‖ ^ 2 - μ := by
    have : Real.sqrt μ ≤ Real.sqrt μ + ((k : ℝ) + 1 / 2) * δ := by
      linarith [show 0 ≤ ((k : ℝ) + 1 / 2) * δ by positivity]
    nlinarith [Real.sq_sqrt (by linarith : 0 ≤ μ), norm_nonneg p, Real.sqrt_nonneg μ]
  have he_le : |‖p‖ ^ 2 - μ| ≤ 3 * Real.sqrt μ * ((k : ℝ) + 1) * δ := by
    rw [abs_of_pos he_pos]
    have h2 : 1 / (3 * Real.sqrt μ) ≤ Real.sqrt μ := by
      rw [div_le_iff₀ (by positivity)]; nlinarith [Real.sq_sqrt (by linarith : 0 ≤ μ)]
    have hdiff_nonneg : 0 ≤ ‖p‖ - Real.sqrt μ := by
      linarith [show 0 ≤ ((k : ℝ) + 1 / 2) * δ by positivity]
    have hdiff_le : ‖p‖ - Real.sqrt μ ≤ ((k : ℝ) + 1) * δ := by linarith
    have hsum_le : ‖p‖ + Real.sqrt μ ≤ 3 * Real.sqrt μ := by linarith
    have h3 : ‖p‖ ^ 2 - μ = (‖p‖ - Real.sqrt μ) * (‖p‖ + Real.sqrt μ) := by
      nlinarith [Real.sq_sqrt (by linarith : 0 ≤ μ)]
    rw [h3]
    calc (‖p‖ - Real.sqrt μ) * (‖p‖ + Real.sqrt μ) ≤
          ((k : ℝ) + 1) * δ * (3 * Real.sqrt μ) :=
        mul_le_mul hdiff_le hsum_le (by positivity) (by positivity)
      _ = 3 * Real.sqrt μ * ((k : ℝ) + 1) * δ := by ring
  have hsr_le : Real.sqrt ((‖p‖ ^ 2 - μ) ^ 2 + δ ^ 2) + |‖p‖ ^ 2 - μ| ≤
      9 * Real.sqrt μ * ((k : ℝ) + 1) * δ := by
    have hδ_le_e : δ ≤ 3 * Real.sqrt μ * ((k : ℝ) + 1) * δ := by
      have hk1 : 1 ≤ (k : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
      have hμ1 : 1 ≤ Real.sqrt μ := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hμ.le
      calc δ = 1 * 1 * δ := by ring
        _ ≤ (3 * Real.sqrt μ) * ((k : ℝ) + 1) * δ := by gcongr; linarith
    have hsr1 : Real.sqrt ((‖p‖ ^ 2 - μ) ^ 2 + δ ^ 2) ≤ |‖p‖ ^ 2 - μ| + δ := by
      refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
      rw [← sq_abs (‖p‖ ^ 2 - μ)]; nlinarith [abs_nonneg (‖p‖ ^ 2 - μ), hδ]
    have hsum9 : 2 * (3 * Real.sqrt μ * ((k : ℝ) + 1) * δ) +
        (3 * Real.sqrt μ) * ((k : ℝ) + 1) * δ = 9 * Real.sqrt μ * ((k : ℝ) + 1) * δ := by ring
    linarith
  have hsq_rt : Real.sqrt ((‖p‖ ^ 2 - μ) ^ 2 + δ ^ 2) ^ 2 = (‖p‖ ^ 2 - μ) ^ 2 + δ ^ 2 :=
    Real.sq_sqrt (by positivity)
  have hid : (|‖p‖ ^ 2 - μ| - Real.sqrt ((‖p‖ ^ 2 - μ) ^ 2 + δ ^ 2)) *
      (Real.sqrt ((‖p‖ ^ 2 - μ) ^ 2 + δ ^ 2) + |‖p‖ ^ 2 - μ|) = -δ ^ 2 := by
    have habs2 : |‖p‖ ^ 2 - μ| ^ 2 = (‖p‖ ^ 2 - μ) ^ 2 := sq_abs _
    calc (|‖p‖ ^ 2 - μ| - Real.sqrt ((‖p‖ ^ 2 - μ) ^ 2 + δ ^ 2)) *
          (Real.sqrt ((‖p‖ ^ 2 - μ) ^ 2 + δ ^ 2) + |‖p‖ ^ 2 - μ|) =
        |‖p‖ ^ 2 - μ| ^ 2 - Real.sqrt ((‖p‖ ^ 2 - μ) ^ 2 + δ ^ 2) ^ 2 := by ring
      _ = -δ ^ 2 := by linarith
  have hden_pos : 0 < Real.sqrt ((‖p‖ ^ 2 - μ) ^ 2 + δ ^ 2) + |‖p‖ ^ 2 - μ| := by positivity
  rw [le_div_iff₀ (by positivity)]
  calc (|‖p‖ ^ 2 - μ| - Real.sqrt ((‖p‖ ^ 2 - μ) ^ 2 + δ ^ 2)) *
        (9 * Real.sqrt μ * ((k : ℝ) + 1) * δ) ≤
      (|‖p‖ ^ 2 - μ| - Real.sqrt ((‖p‖ ^ 2 - μ) ^ 2 + δ ^ 2)) *
        (Real.sqrt ((‖p‖ ^ 2 - μ) ^ 2 + δ ^ 2) + |‖p‖ ^ 2 - μ|) := by
        refine mul_le_mul_of_nonpos_left hsr_le ?_
        have : |‖p‖ ^ 2 - μ| ≤ Real.sqrt ((‖p‖ ^ 2 - μ) ^ 2 + δ ^ 2) := by
          rw [← Real.sqrt_sq_eq_abs]
          exact Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg _))
        linarith
    _ = -δ ^ 2 := hid

private lemma exists_bcsScalarEnergyInf_lt_zero {μ g : ℝ} (hμ : 1 < μ) (hg : 0 < g) :
    ∃ δ : ℝ, 0 < δ ∧ bcsScalarEnergyInf μ g (δ : ℂ) < 0 := by
  set c : ℝ := Real.sqrt μ / g
  have hc : 0 < c := by positivity
  have hvol1_pos : 0 < MeasureTheory.volume.real (Metric.ball (0 : Momentum3) 1) :=
    ENNReal.toReal_pos
      (Metric.isOpen_ball.measure_pos _ (Metric.nonempty_ball.mpr zero_lt_one)).ne'
      MeasureTheory.measure_ball_lt_top.ne
  set α₀ : ℝ := μ * MeasureTheory.volume.real (Metric.ball (0 : Momentum3) 1) / (18 * Real.sqrt μ)
  have hα₀ : 0 < α₀ := by positivity
  rcases Filter.eventually_atTop.mp
    ((Real.tendsto_sum_range_one_div_nat_succ_atTop.const_mul_atTop hα₀).eventually_gt_atTop
      (c / (2 * Real.pi)⁻¹ ^ 3 + 1)) with ⟨K, hK⟩
  have hK1 := hK K le_rfl
  set δ : ℝ := 1 / (3 * Real.sqrt μ * ((K : ℝ) + 1)); have hδ_pos : 0 < δ := by positivity
  have hk_bound : ∀ k ∈ Finset.range K, ((k : ℝ) + 1) * δ ≤ 1 / (3 * Real.sqrt μ) := by
    intro k hk; rw [Finset.mem_range] at hk
    have hk' : ((k : ℝ) + 1) ≤ (K : ℝ) + 1 := by exact_mod_cast Nat.succ_le_succ hk.le
    dsimp only [δ]; rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [Real.sqrt_pos.mpr (by linarith : 0 < μ)]
  have hsub_shell : ∀ k ∈ Finset.range K, shellAnn μ δ k ⊆ shellCont μ :=
    fun k hk ↦ shellAnn_subset_shellCont hμ hδ_pos (hk_bound k hk)
  have hdisj : Set.PairwiseDisjoint (Finset.range K : Set ℕ) (shellAnn μ δ) := by
    intro i _ j _ hij; rw [Function.onFun, Set.disjoint_left]; intro p hpi hpj
    rw [shellAnn, Set.mem_sdiff, Metric.mem_ball, Metric.mem_closedBall, dist_zero_right,
      not_le] at hpi hpj
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · have : ((i : ℝ) + 1) ≤ (j : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
      nlinarith
    · have : ((j : ℝ) + 1) ≤ (i : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hgt
      nlinarith
  refine ⟨δ, hδ_pos, ?_⟩
  have hsc_def : bcsScalarEnergyInf μ g (δ : ℂ) = c * δ ^ 2 + ∫ p in shellCont μ,
      (|‖p‖ ^ 2 - μ| - Real.sqrt ((‖p‖ ^ 2 - μ) ^ 2 + δ ^ 2)) * (2 * Real.pi)⁻¹ ^ 3 := by
    dsimp only [c]; rw [bcsScalarEnergyInf_def]
    simp [Complex.norm_real, Real.norm_of_nonneg hδ_pos.le]
  have hint_sh : MeasureTheory.IntegrableOn (fun p : Momentum3 ↦
        (|‖p‖ ^ 2 - μ| - Real.sqrt ((‖p‖ ^ 2 - μ) ^ 2 + δ ^ 2)) * (2 * Real.pi)⁻¹ ^ 3)
      (shellCont μ) := ContinuousOn.integrableOn_compact (isCompact_shellCont μ) (by fun_prop)
  have hunion_sub : (⋃ k ∈ Finset.range K, shellAnn μ δ k) ⊆ shellCont μ :=
    Set.iUnion₂_subset hsub_shell
  have hunion_meas : MeasurableSet (⋃ k ∈ Finset.range K, shellAnn μ δ k) :=
    Finset.measurableSet_biUnion _ fun k _ ↦
      MeasurableSet.diff measurableSet_ball measurableSet_closedBall
  have h_le_union :
      ∫ p in shellCont μ,
        (|‖p‖ ^ 2 - μ| - Real.sqrt ((‖p‖ ^ 2 - μ) ^ 2 + δ ^ 2)) * (2 * Real.pi)⁻¹ ^ 3 ≤
      ∑ k ∈ Finset.range K, ∫ p in shellAnn μ δ k,
        (|‖p‖ ^ 2 - μ| - Real.sqrt ((‖p‖ ^ 2 - μ) ^ 2 + δ ^ 2)) * (2 * Real.pi)⁻¹ ^ 3 := by
    have hsplit := MeasureTheory.setIntegral_union disjoint_sdiff_self_left
      hunion_meas (hint_sh.mono_set Set.sdiff_subset) (hint_sh.mono_set hunion_sub)
    rw [Set.sdiff_union_of_subset hunion_sub] at hsplit
    have hnonpos : ∫ p in shellCont μ \ ⋃ k ∈ Finset.range K, shellAnn μ δ k,
        (|‖p‖ ^ 2 - μ| - Real.sqrt ((‖p‖ ^ 2 - μ) ^ 2 + δ ^ 2)) * (2 * Real.pi)⁻¹ ^ 3 ≤ 0 := by
      refine MeasureTheory.setIntegral_nonpos ((measurableSet_shellCont μ).diff hunion_meas)
        fun p _ ↦ mul_nonpos_of_nonpos_of_nonneg ?_ (by positivity)
      have : |‖p‖ ^ 2 - μ| ≤ Real.sqrt ((‖p‖ ^ 2 - μ) ^ 2 + δ ^ 2) := by
        rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg _))
      linarith
    have hbi := MeasureTheory.integral_biUnion_finset (Finset.range K)
      (fun k _ ↦ MeasurableSet.diff measurableSet_ball measurableSet_closedBall) hdisj
      (fun k hk ↦ hint_sh.mono_set (hsub_shell k hk))
    dsimp only [shellAnn] at hsplit hnonpos ⊢
    rw [← hbi]; linarith
  have hterm_le : ∀ k ∈ Finset.range K,
      ∫ p in shellAnn μ δ k,
        (|‖p‖ ^ 2 - μ| - Real.sqrt ((‖p‖ ^ 2 - μ) ^ 2 + δ ^ 2)) * (2 * Real.pi)⁻¹ ^ 3 ≤
      -(δ ^ 2 * α₀ * (1 / ((k : ℝ) + 1))) * (2 * Real.pi)⁻¹ ^ 3 := by
    intro k hk
    have hpt : ∀ p ∈ shellAnn μ δ k,
        (|‖p‖ ^ 2 - μ| - Real.sqrt ((‖p‖ ^ 2 - μ) ^ 2 + δ ^ 2)) * (2 * Real.pi)⁻¹ ^ 3 ≤
        (-δ ^ 2 / (9 * Real.sqrt μ * ((k : ℝ) + 1) * δ)) * (2 * Real.pi)⁻¹ ^ 3 :=
      fun p hp ↦ mul_le_mul_of_nonneg_right
        (pointwise_shellAnn_bound hμ hδ_pos (hk_bound k hk) hp) (by positivity)
    have hmono := MeasureTheory.setIntegral_mono_on (hint_sh.mono_set (hsub_shell k hk))
      (MeasureTheory.integrableOn_const (lt_of_le_of_lt
        (MeasureTheory.measure_mono (hsub_shell k hk)) (volume_shellCont_lt_top μ)).ne)
      (MeasurableSet.diff measurableSet_ball measurableSet_closedBall) hpt
    rw [MeasureTheory.setIntegral_const, smul_eq_mul] at hmono
    refine hmono.trans ?_
    have hva := volume_real_shellAnn_ge (by linarith : 0 < μ) hδ_pos k
    have hneg_fac : (-δ ^ 2 / (9 * Real.sqrt μ * ((k : ℝ) + 1) * δ)) * (2 * Real.pi)⁻¹ ^ 3 ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg
        (div_nonpos_of_nonpos_of_nonneg (by nlinarith [sq_nonneg δ]) (by positivity))
        (by positivity)
    have hcalc : (μ * δ / 2 * MeasureTheory.volume.real (Metric.ball (0 : Momentum3) 1)) *
        ((-δ ^ 2 / (9 * Real.sqrt μ * ((k : ℝ) + 1) * δ)) * (2 * Real.pi)⁻¹ ^ 3) =
        -(δ ^ 2 * α₀ * (1 / ((k : ℝ) + 1))) * (2 * Real.pi)⁻¹ ^ 3 := by
      dsimp only [α₀]; have : δ ≠ 0 := hδ_pos.ne'; have : Real.sqrt μ ≠ 0 := by positivity
      have : (k : ℝ) + 1 ≠ 0 := by positivity
      field_simp; ring
    nlinarith
  have hsum_le' :
      ∑ k ∈ Finset.range K, ∫ p in shellAnn μ δ k,
        (|‖p‖ ^ 2 - μ| - Real.sqrt ((‖p‖ ^ 2 - μ) ^ 2 + δ ^ 2)) * (2 * Real.pi)⁻¹ ^ 3 ≤
      -(δ ^ 2 * α₀ * (2 * Real.pi)⁻¹ ^ 3 * ∑ k ∈ Finset.range K, 1 / ((k : ℝ) + 1)) := by
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
    exact (Finset.sum_le_sum hterm_le).trans_eq (Finset.sum_congr rfl fun k _ ↦ by ring)
  have hw_pos : 0 < (2 * Real.pi)⁻¹ ^ 3 := by positivity
  have hδ2_pos : 0 < δ ^ 2 := sq_pos_of_pos hδ_pos
  have hK1' : c * δ ^ 2 <
      δ ^ 2 * α₀ * (2 * Real.pi)⁻¹ ^ 3 * ∑ i ∈ Finset.range K, 1 / ((i : ℝ) + 1) := by
    have hmulw : c < α₀ * (2 * Real.pi)⁻¹ ^ 3 * ∑ i ∈ Finset.range K, 1 / ((i : ℝ) + 1) := by
      have := (div_lt_iff₀ hw_pos).mp (by linarith :
        c / (2 * Real.pi)⁻¹ ^ 3 < α₀ * ∑ i ∈ Finset.range K, 1 / ((i : ℝ) + 1))
      nlinarith
    nlinarith
  linarith

/-- Existence of a strictly positive infinite-volume BCS gap minimizer $\Delta_\mu > 0$
satisfying the infinite-volume gap equation. -/
theorem exists_gapInf {μ g : ℝ} (hμ : 1 < μ) (hg : 0 < g) :
    ∃ Δ₀ : ℝ, 0 < Δ₀ ∧ bcsScalarEnergyInf μ g (Δ₀ : ℂ) = bcsMinEnergyInf μ g ∧
      1 = (g / (2 * Real.sqrt μ)) *
        ∫ p in shellCont μ,
          (Real.sqrt (|‖p‖ ^ 2 - μ| ^ 2 + Δ₀ ^ 2))⁻¹ * (2 * Real.pi)⁻¹ ^ 3 := by
  let f : ℝ → ℝ := fun t ↦ bcsScalarEnergyInf μ g (t : ℂ)
  set c : ℝ := Real.sqrt μ / g
  set V : ℝ := MeasureTheory.volume.real (shellCont μ) * (2 * Real.pi)⁻¹ ^ 3
  have hc : 0 < c := by positivity
  set R : ℝ := max 1 ((V + 1) / c)
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  rcases isCompact_Icc.exists_isMinOn (Set.nonempty_Icc.mpr hR_pos.le)
    (continuous_bcsScalarEnergyInf_ofReal μ g).continuousOn with ⟨Δ₀, hΔ₀_mem, hΔ₀_min⟩
  have hmin : f Δ₀ = bcsMinEnergyInf μ g := by
    refine le_antisymm ?_ (csInf_le (bddBelow_range_bcsScalarEnergyInf hμ hg) ⟨(Δ₀ : ℂ), rfl⟩)
    rw [bcsMinEnergyInf_def]; refine le_csInf (Set.range_nonempty _) ?_
    rintro _ ⟨Δ, rfl⟩; rw [← bcsScalarEnergyInf_norm μ g Δ]
    by_cases hR : ‖Δ‖ ≤ R
    · exact hΔ₀_min ⟨norm_nonneg Δ, hR⟩
    · push Not at hR
      have h0 : f Δ₀ ≤ 0 := (hΔ₀_min ⟨le_rfl, hR_pos.le⟩).trans_eq (bcsScalarEnergyInf_zero μ g)
      have hquad := bcsScalarEnergyInf_lower_quad hμ hg (‖Δ‖ : ℂ)
      have hpos := quad_sub_linear_pos hc ((le_max_left _ _).trans_lt hR)
        ((le_max_right _ _).trans_lt hR)
      change f Δ₀ ≤ bcsScalarEnergyInf μ g (‖Δ‖ : ℂ)
      simp only [Complex.norm_real, Real.norm_of_nonneg (norm_nonneg Δ)] at hquad; linarith
  have hΔ₀_pos : 0 < Δ₀ := by
    refine lt_of_le_of_ne hΔ₀_mem.1 ?_
    intro h0; rw [← h0, show f 0 = 0 from bcsScalarEnergyInf_zero μ g] at hmin
    rcases exists_bcsScalarEnergyInf_lt_zero hμ hg with ⟨δ, _, hδ⟩
    have hmin_le : bcsMinEnergyInf μ g ≤ f δ :=
      csInf_le (bddBelow_range_bcsScalarEnergyInf hμ hg) ⟨(δ : ℂ), rfl⟩
    linarith
  have hloc : IsLocalMin f Δ₀ := by
    refine Filter.eventually_of_mem
      (Ioo_mem_nhds (a := 0) (b := R + 1) (by linarith) (by linarith [hΔ₀_mem.2])) fun t _ ↦ ?_
    change f Δ₀ ≤ bcsScalarEnergyInf μ g (t : ℂ)
    rw [hmin]; exact csInf_le (bddBelow_range_bcsScalarEnergyInf hμ hg) ⟨(t : ℂ), rfl⟩
  have hzero := hloc.hasDerivAt_eq_zero (hasDerivAt_bcsScalarEnergyInf hμ hg hΔ₀_pos)
  refine ⟨Δ₀, hΔ₀_pos, hmin, ?_⟩
  have hfact : Δ₀ * (2 * c - ∫ p in shellCont μ,
      (Real.sqrt (|‖p‖ ^ 2 - μ| ^ 2 + Δ₀ ^ 2))⁻¹ * (2 * Real.pi)⁻¹ ^ 3) = 0 := by linarith
  have h2 : 2 * c = ∫ p in shellCont μ,
      (Real.sqrt (|‖p‖ ^ 2 - μ| ^ 2 + Δ₀ ^ 2))⁻¹ * (2 * Real.pi)⁻¹ ^ 3 := by
    rcases mul_eq_zero.mp hfact with h0 | h0
    · exact absurd h0 hΔ₀_pos.ne'
    · linarith
  dsimp only [c] at h2
  have hg_ne : g ≠ 0 := hg.ne'; have hμ_ne : Real.sqrt μ ≠ 0 := by positivity
  rw [← mul_div_assoc, div_eq_iff (by positivity)] at h2
  rw [div_mul_eq_mul_div, eq_div_iff (by positivity)]; linarith

/-- Strict negativity of the infinite-volume minimum BCS energy `bcsMinEnergyInf μ g < 0`. -/
lemma bcsMinEnergyInf_lt_zero {μ g : ℝ} (hμ : 1 < μ) (hg : 0 < g) :
    bcsMinEnergyInf μ g < 0 := by
  rcases exists_bcsScalarEnergyInf_lt_zero hμ hg with ⟨δ, _, hδ⟩
  exact (csInf_le (bddBelow_range_bcsScalarEnergyInf hμ hg) ⟨(δ : ℂ), rfl⟩).trans_lt hδ

private lemma gapInf_pos_and_eq_of_min {μ g Δ₀ : ℝ} (hμ : 1 < μ) (hg : 0 < g)
    (hΔ₀_nonneg : 0 ≤ Δ₀) (hΔ₀_min : bcsScalarEnergyInf μ g (Δ₀ : ℂ) = bcsMinEnergyInf μ g) :
    0 < Δ₀ ∧
      1 = (g / (2 * Real.sqrt μ)) *
        ∫ p in shellCont μ,
          (Real.sqrt (|‖p‖ ^ 2 - μ| ^ 2 + Δ₀ ^ 2))⁻¹ * (2 * Real.pi)⁻¹ ^ 3 := by
  have hΔ₀_pos : 0 < Δ₀ := by
    refine lt_of_le_of_ne hΔ₀_nonneg ?_
    rintro rfl
    rw [Complex.ofReal_zero, bcsScalarEnergyInf_zero] at hΔ₀_min
    linarith [bcsMinEnergyInf_lt_zero hμ hg]
  refine ⟨hΔ₀_pos, ?_⟩
  let f : ℝ → ℝ := fun t ↦ bcsScalarEnergyInf μ g (t : ℂ)
  have hloc : IsLocalMin f Δ₀ := Filter.Eventually.of_forall fun t ↦ by
    change bcsScalarEnergyInf μ g (Δ₀ : ℂ) ≤ bcsScalarEnergyInf μ g (t : ℂ)
    rw [hΔ₀_min]; exact csInf_le (bddBelow_range_bcsScalarEnergyInf hμ hg) ⟨(t : ℂ), rfl⟩
  have hzero := hloc.hasDerivAt_eq_zero (hasDerivAt_bcsScalarEnergyInf hμ hg hΔ₀_pos)
  set c : ℝ := Real.sqrt μ / g
  have hfact : Δ₀ * (2 * c - ∫ p in shellCont μ,
      (Real.sqrt (|‖p‖ ^ 2 - μ| ^ 2 + Δ₀ ^ 2))⁻¹ * (2 * Real.pi)⁻¹ ^ 3) = 0 := by linarith
  have h2 : 2 * c = ∫ p in shellCont μ,
      (Real.sqrt (|‖p‖ ^ 2 - μ| ^ 2 + Δ₀ ^ 2))⁻¹ * (2 * Real.pi)⁻¹ ^ 3 := by
    rcases mul_eq_zero.mp hfact with h0 | h0
    · exact absurd h0 hΔ₀_pos.ne'
    · linarith
  dsimp only [c] at h2
  have hg_ne : g ≠ 0 := hg.ne'; have hμ_ne : Real.sqrt μ ≠ 0 := by positivity
  rw [← mul_div_assoc, div_eq_iff (by positivity)] at h2
  rw [div_mul_eq_mul_div, eq_div_iff (by positivity)]; linarith

private lemma gapInf_unique_of_eq {μ g Δ₁ Δ₂ : ℝ} (hμ : 1 < μ) (hg : 0 < g)
    (hΔ₁ : 0 < Δ₁) (hΔ₂ : 0 < Δ₂)
    (heq₁ : 1 = (g / (2 * Real.sqrt μ)) *
      ∫ p in shellCont μ, (Real.sqrt (|‖p‖ ^ 2 - μ| ^ 2 + Δ₁ ^ 2))⁻¹ * (2 * Real.pi)⁻¹ ^ 3)
    (heq₂ : 1 = (g / (2 * Real.sqrt μ)) *
      ∫ p in shellCont μ, (Real.sqrt (|‖p‖ ^ 2 - μ| ^ 2 + Δ₂ ^ 2))⁻¹ * (2 * Real.pi)⁻¹ ^ 3) :
    Δ₁ = Δ₂ := by
  have hI_anti : ∀ t₁ t₂ : ℝ, 0 < t₁ → t₁ < t₂ →
      ∫ p in shellCont μ, (Real.sqrt (|‖p‖ ^ 2 - μ| ^ 2 + t₂ ^ 2))⁻¹ * (2 * Real.pi)⁻¹ ^ 3 <
        ∫ p in shellCont μ, (Real.sqrt (|‖p‖ ^ 2 - μ| ^ 2 + t₁ ^ 2))⁻¹ * (2 * Real.pi)⁻¹ ^ 3 := by
    intro t₁ t₂ ht₁ hlt
    have ht₂ : 0 < t₂ := lt_trans ht₁ hlt
    have hcont_t : ∀ t > 0, Continuous (fun p : Momentum3 ↦
        (Real.sqrt (|‖p‖ ^ 2 - μ| ^ 2 + t ^ 2))⁻¹ * (2 * Real.pi)⁻¹ ^ 3) := fun t ht ↦
      ((Real.continuous_sqrt.comp (by fun_prop)).inv₀ fun p ↦
        (Real.sqrt_pos.mpr (add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos ht))).ne').mul
        continuous_const
    let g₁ : Momentum3 → ℝ := fun p ↦
      (Real.sqrt (|‖p‖ ^ 2 - μ| ^ 2 + t₁ ^ 2))⁻¹ * (2 * Real.pi)⁻¹ ^ 3
    let g₂ : Momentum3 → ℝ := fun p ↦
      (Real.sqrt (|‖p‖ ^ 2 - μ| ^ 2 + t₂ ^ 2))⁻¹ * (2 * Real.pi)⁻¹ ^ 3
    have hg₁ : MeasureTheory.IntegrableOn g₁ (shellCont μ) :=
      (hcont_t t₁ ht₁).continuousOn.integrableOn_compact (isCompact_shellCont μ)
    have hg₂ : MeasureTheory.IntegrableOn g₂ (shellCont μ) :=
      (hcont_t t₂ ht₂).continuousOn.integrableOn_compact (isCompact_shellCont μ)
    let x₀ : Momentum3 := Real.sqrt μ • EuclideanSpace.single 0 1
    have hx₀_norm : ‖x₀‖ = Real.sqrt μ := by
      dsimp only [x₀]
      rw [norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _), PiLp.norm_single,
        norm_one, mul_one]
    have hdiff_pos : 0 < g₁ x₀ - g₂ x₀ := by
      dsimp only [g₁, g₂]
      have hsq : |‖x₀‖ ^ 2 - μ| ^ 2 + t₁ ^ 2 < |‖x₀‖ ^ 2 - μ| ^ 2 + t₂ ^ 2 := by nlinarith
      exact sub_pos.mpr (mul_lt_mul_of_pos_right
        (inv_strictAnti₀ (Real.sqrt_pos.mpr (by positivity))
          (Real.sqrt_lt_sqrt (by positivity) hsq)) (by positivity))
    have hcont_diff : Continuous (fun p : Momentum3 ↦ g₁ p - g₂ p) :=
      (hcont_t t₁ ht₁).sub (hcont_t t₂ ht₂)
    rcases Metric.continuousAt_iff.mp (hcont_diff.continuousAt (x := x₀))
      ((g₁ x₀ - g₂ x₀) / 2) (by linarith) with ⟨r₁, hr₁, hr₁_mem⟩
    set r : ℝ := min r₁ (1 / (4 * Real.sqrt μ))
    have hr : 0 < r := lt_min hr₁ (by positivity)
    have hb_sub : Metric.ball x₀ r ⊆ shellCont μ := by
      intro p hp
      rw [mem_shellCont_iff]; rw [Metric.mem_ball, dist_eq_norm] at hp
      have hpr : ‖p - x₀‖ < 1 / (4 * Real.sqrt μ) := hp.trans_le (min_le_right _ _)
      have habs : |‖p‖ - Real.sqrt μ| ≤ ‖p - x₀‖ := by
        rw [← hx₀_norm]; exact abs_norm_sub_norm_le p x₀
      have hsr_ge : 1 ≤ Real.sqrt μ := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hμ.le
      have hsum_le : ‖p‖ + Real.sqrt μ ≤ 3 * Real.sqrt μ := by
        have h1 : ‖p‖ - Real.sqrt μ ≤ 1 / (4 * Real.sqrt μ) :=
          (le_abs_self _).trans (habs.trans hpr.le)
        have h2 : 1 / (4 * Real.sqrt μ) ≤ Real.sqrt μ := by
          rw [div_le_iff₀ (by positivity)]; nlinarith [Real.sq_sqrt (by linarith : 0 ≤ μ)]
        linarith
      have hfac : |‖p‖ ^ 2 - μ| = |‖p‖ - Real.sqrt μ| * (‖p‖ + Real.sqrt μ) := by
        have hsq : ‖p‖ ^ 2 - μ = (‖p‖ - Real.sqrt μ) * (‖p‖ + Real.sqrt μ) := by
          nlinarith [Real.sq_sqrt (by linarith : 0 ≤ μ)]
        rw [hsq, abs_mul, abs_of_nonneg (add_nonneg (norm_nonneg p) (Real.sqrt_nonneg μ))]
      rw [hfac]
      calc |‖p‖ - Real.sqrt μ| * (‖p‖ + Real.sqrt μ) ≤
            (1 / (4 * Real.sqrt μ)) * (3 * Real.sqrt μ) :=
          mul_le_mul (habs.trans hpr.le) hsum_le (by positivity) (by positivity)
        _ = 3 / 4 := by
          have : Real.sqrt μ ≠ 0 := by positivity
          field_simp
        _ ≤ 1 := by norm_num
    have hsplit := MeasureTheory.setIntegral_union disjoint_sdiff_self_left
      measurableSet_ball ((hg₁.sub hg₂).mono_set Set.sdiff_subset)
      ((hg₁.sub hg₂).mono_set hb_sub)
    rw [Set.sdiff_union_of_subset hb_sub] at hsplit
    have hnonneg_rest : 0 ≤ ∫ p in shellCont μ \ Metric.ball x₀ r, (g₁ - g₂) p := by
      refine MeasureTheory.setIntegral_nonneg ((measurableSet_shellCont μ).diff measurableSet_ball)
        fun p _ ↦ sub_nonneg.mpr ?_
      exact mul_le_mul_of_nonneg_right (inv_anti₀ (Real.sqrt_pos.mpr (by positivity))
        (Real.sqrt_le_sqrt (by nlinarith))) (by positivity)
    have hpos_ball : 0 < ∫ p in Metric.ball x₀ r, (g₁ - g₂) p := by
      have hmono := MeasureTheory.setIntegral_mono_on
        (MeasureTheory.integrableOn_const
          (MeasureTheory.measure_ball_lt_top (μ := MeasureTheory.volume) (x := x₀) (r := r)).ne
          (C := (g₁ x₀ - g₂ x₀) / 2))
        ((hg₁.sub hg₂).mono_set hb_sub) measurableSet_ball fun p hp ↦ ?_
      · rw [MeasureTheory.setIntegral_const, smul_eq_mul, MeasureTheory.Measure.real] at hmono
        have hvol := ENNReal.toReal_pos
          ((Metric.isOpen_ball (x := x₀) (ε := r)).measure_pos _
            (Metric.nonempty_ball.mpr hr)).ne'
          (MeasureTheory.measure_ball_lt_top (μ := MeasureTheory.volume) (x := x₀) (r := r)).ne
        nlinarith
      · have hp1 := hr₁_mem ((Metric.mem_ball.mp hp).trans_le (min_le_left _ _))
        rw [Real.dist_eq, abs_lt] at hp1; change (g₁ x₀ - g₂ x₀) / 2 ≤ g₁ p - g₂ p; linarith
    change ∫ p in shellCont μ, (g₁ p - g₂ p) = _ at hsplit
    rw [MeasureTheory.integral_sub hg₁ hg₂] at hsplit; linarith
  by_contra hne
  have hc_pos : 0 < g / (2 * Real.sqrt μ) := by positivity
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have := hI_anti Δ₁ Δ₂ hΔ₁ hlt; nlinarith
  · have := hI_anti Δ₂ Δ₁ hΔ₂ hgt; nlinarith

/-- Classification of infinite-volume $(\gamma, \alpha)$ BCS minimizers up to a global phase
(`prop:scalar-reduction`, `eq:minimizers-form`). -/
theorem bcsFunctionalInf_minimizer_eq_opt {μ g Δ₀ : ℝ} (hμ : 1 < μ) (hg : 0 < g)
    (hΔ₀_nonneg : 0 ≤ Δ₀) (hΔ₀_min : bcsScalarEnergyInf μ g (Δ₀ : ℂ) = bcsMinEnergyInf μ g)
    {γ : Momentum3 → ℝ} {α : Momentum3 → ℂ} (hadm : IsAdmissibleDensityInf μ γ α)
    (hmin_fun : bcsFunctionalInf μ g γ α = bcsMinEnergyInf μ g) :
    ∃ θ ∈ Set.Ico (0 : ℝ) (2 * Real.pi),
      ∀ᵐ p ∂(MeasureTheory.volume.restrict (shellCont μ)),
        γ p = optGamma (‖p‖ ^ 2 - μ) (Δ₀ : ℂ) ∧
        α p = Complex.exp ((θ : ℂ) * Complex.I) * optAlpha (‖p‖ ^ 2 - μ) (Δ₀ : ℂ) := by
  rcases gapInf_pos_and_eq_of_min hμ hg hΔ₀_nonneg hΔ₀_min with ⟨hΔ₀_pos, hgap₀⟩
  rcases hadm with ⟨hγ_meas, hα_meas, hγ_Icc, hα_ae⟩
  set Δ_v : ℂ := ((g / Real.sqrt μ : ℝ) : ℂ) * ∫ p in shellCont μ, α p * ((2 * Real.pi)⁻¹ ^ 3 : ℂ)
  have heq := bcsFunctionalInf_add_sq_of_pointwise hμ hg hγ_meas hα_meas hγ_Icc hα_ae Δ_v
  simp only [Δ_v, sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    mul_zero, add_zero] at heq
  let f_sc : Momentum3 → ℝ := fun p ↦
    (|‖p‖ ^ 2 - μ| - Real.sqrt ((‖p‖ ^ 2 - μ) ^ 2 + ‖Δ_v‖ ^ 2)) * (2 * Real.pi)⁻¹ ^ 3
  let f_rhs : Momentum3 → ℝ := fun p ↦
    (2 * (‖p‖ ^ 2 - μ) * (γ p - if ‖p‖ ^ 2 < μ then 1 else 0) -
      2 * RCLike.re (star Δ_v * α p)) * (2 * Real.pi)⁻¹ ^ 3
  have hint_sc : MeasureTheory.IntegrableOn f_sc (shellCont μ) :=
    ContinuousOn.integrableOn_compact (isCompact_shellCont μ) (by fun_prop)
  have hint_rhs : MeasureTheory.IntegrableOn f_rhs (shellCont μ) := by
    have hre_int : MeasureTheory.IntegrableOn (fun p : Momentum3 ↦
          2 * RCLike.re (star Δ_v * α p) * (2 * Real.pi)⁻¹ ^ 3) (shellCont μ) := by
      have hm : Measurable
          (fun p : Momentum3 ↦ 2 * RCLike.re (star Δ_v * α p) * (2 * Real.pi)⁻¹ ^ 3) :=
        (measurable_const.mul
          (Complex.measurable_re.comp (measurable_const.mul hα_meas))).mul_const _
      refine MeasureTheory.Integrable.mono'
        (MeasureTheory.integrableOn_const (volume_shellCont_lt_top μ).ne
          (C := 2 * (‖Δ_v‖ * (1 / 2)) * (2 * Real.pi)⁻¹ ^ 3)) hm.aestronglyMeasurable ?_
      rw [MeasureTheory.ae_restrict_iff' (measurableSet_shellCont μ)]
      filter_upwards [MeasureTheory.ae_of_all _ hγ_Icc,
        (MeasureTheory.ae_restrict_iff' (measurableSet_shellCont μ)).mp hα_ae] with p hγp hαp hp_mem
      rcases hγp hp_mem with ⟨h0, h1'⟩
      have hα_le : ‖α p‖ ≤ 1 / 2 := (sq_le_sq₀ (norm_nonneg _) (by norm_num)).mp
        (by rw [hαp hp_mem]; nlinarith [sq_nonneg (γ p - 1 / 2)])
      have hre_le : |RCLike.re (star Δ_v * α p)| ≤ ‖Δ_v‖ * (1 / 2) :=
        (Complex.abs_re_le_norm _).trans (by simp; nlinarith [norm_nonneg Δ_v, hα_le])
      rw [Real.norm_eq_abs, abs_mul, abs_mul, Nat.abs_ofNat,
        abs_of_nonneg (by positivity : 0 ≤ (2 * Real.pi)⁻¹ ^ 3)]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hre_le zero_le_two)
        (by positivity : 0 ≤ (2 * Real.pi)⁻¹ ^ 3)
    exact ((integrableOn_shell_kin hγ_meas hγ_Icc).const_mul 2 |>.sub hre_int).congr
      (Filter.Eventually.of_forall fun p ↦ by
        change 2 * ((‖p‖ ^ 2 - μ) * (γ p - if ‖p‖ ^ 2 < μ then 1 else 0) * (2 * Real.pi)⁻¹ ^ 3) -
          2 * RCLike.re (star Δ_v * α p) * (2 * Real.pi)⁻¹ ^ 3 = f_rhs p; dsimp only [f_rhs]; ring)
  have h_ae_le : f_sc ≤ᵐ[MeasureTheory.volume.restrict (shellCont μ)] f_rhs := by
    rw [Filter.EventuallyLE, MeasureTheory.ae_restrict_iff' (measurableSet_shellCont μ)]
    filter_upwards [MeasureTheory.ae_of_all _ hγ_Icc,
      (MeasureTheory.ae_restrict_iff' (measurableSet_shellCont μ)).mp hα_ae] with p hγp hαp hp_mem
    have hpt := pointwise_bcs_lower_bound (‖p‖ ^ 2 - μ) Δ_v (hγp hp_mem) (hαp hp_mem)
    simp only [sub_neg] at hpt
    exact mul_le_mul_of_nonneg_right hpt (by positivity : 0 ≤ (2 * Real.pi)⁻¹ ^ 3)
  have hsc_le : bcsScalarEnergyInf μ g Δ_v ≤ bcsFunctionalInf μ g γ α := by
    rw [bcsScalarEnergyInf_def, heq]
    exact add_le_add_right (MeasureTheory.setIntegral_mono_ae_restrict hint_sc hint_rhs h_ae_le) _
  have hge_sc : bcsMinEnergyInf μ g ≤ bcsScalarEnergyInf μ g Δ_v :=
    csInf_le (bddBelow_range_bcsScalarEnergyInf hμ hg) ⟨Δ_v, rfl⟩
  have hsc_eq : bcsScalarEnergyInf μ g Δ_v = bcsMinEnergyInf μ g := by linarith
  rcases gapInf_pos_and_eq_of_min hμ hg (norm_nonneg Δ_v)
    (by rw [bcsScalarEnergyInf_norm, hsc_eq]) with ⟨hΔv_pos, hgap_v⟩
  have hΔv_ne : Δ_v ≠ 0 := norm_ne_zero_iff.mp hΔv_pos.ne'
  have hnorm_eq : ‖Δ_v‖ = Δ₀ := gapInf_unique_of_eq hμ hg hΔv_pos hΔ₀_pos hgap_v hgap₀
  have h_int_eq : ∫ p in shellCont μ, f_sc p = ∫ p in shellCont μ, f_rhs p := by
    have : bcsScalarEnergyInf μ g Δ_v = bcsFunctionalInf μ g γ α := hsc_eq.trans hmin_fun.symm
    rw [bcsScalarEnergyInf_def, heq] at this; linarith
  have h_ae_eq : f_sc =ᵐ[MeasureTheory.volume.restrict (shellCont μ)] f_rhs :=
    (MeasureTheory.integral_eq_iff_of_ae_le hint_sc hint_rhs h_ae_le).mp h_int_eq
  let θ₀ := Complex.arg Δ_v; let θ := if 0 ≤ θ₀ then θ₀ else θ₀ + 2 * Real.pi
  have hθ_mem : θ ∈ Set.Ico (0 : ℝ) (2 * Real.pi) := by
    have h1 := Complex.neg_pi_lt_arg Δ_v; have h2 := Complex.arg_le_pi Δ_v
    dsimp only [θ, θ₀]; split_ifs with h <;> constructor <;> linarith [Real.pi_pos]
  have hΔv_polar : Δ_v = Complex.exp ((θ : ℂ) * Complex.I) * (Δ₀ : ℂ) := by
    have hpol := Complex.norm_mul_exp_arg_mul_I Δ_v; rw [hnorm_eq] at hpol
    have hexp : Complex.exp ((θ : ℂ) * Complex.I) = Complex.exp ((θ₀ : ℂ) * Complex.I) := by
      dsimp only [θ, θ₀]; split_ifs
      · rfl
      · push_cast; rw [add_mul, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
    rw [hexp, ← hpol]; ring
  refine ⟨θ, hθ_mem, ?_⟩
  rw [MeasureTheory.ae_restrict_iff' (measurableSet_shellCont μ)]
  filter_upwards [MeasureTheory.ae_of_all _ hγ_Icc,
    (MeasureTheory.ae_restrict_iff' (measurableSet_shellCont μ)).mp hα_ae,
    (MeasureTheory.ae_restrict_iff' (measurableSet_shellCont μ)).mp h_ae_eq]
    with p hγp hαp heqp hp_mem
  have hw_ne : ((2 * Real.pi)⁻¹ ^ 3 : ℝ) ≠ 0 := by positivity
  have hpt_eq :
      |‖p‖ ^ 2 - μ| - Real.sqrt ((‖p‖ ^ 2 - μ) ^ 2 + ‖Δ_v‖ ^ 2) =
        2 * (‖p‖ ^ 2 - μ) * (γ p - if ‖p‖ ^ 2 < μ then 1 else 0) -
          2 * RCLike.re (star Δ_v * α p) :=
    mul_right_cancel₀ hw_ne (heqp hp_mem)
  rcases eq_optGamma_optAlpha_of_pointwise_eq (ε := ‖p‖ ^ 2 - μ) hΔv_ne (hγp hp_mem) (hαp hp_mem)
    (by simpa only [sub_neg] using hpt_eq) with ⟨hγp_eq, hαp_eq⟩
  refine ⟨?_, ?_⟩
  · rw [hγp_eq, optGamma_of_ne_zero hΔv_ne,
      optGamma_of_ne_zero (Complex.ofReal_ne_zero.mpr hΔ₀_pos.ne'),
      hnorm_eq, Complex.norm_real, Real.norm_of_nonneg hΔ₀_pos.le]
  · rw [hαp_eq, optAlpha_def, optAlpha_def, hnorm_eq, hΔv_polar, Complex.norm_real,
      Real.norm_of_nonneg hΔ₀_pos.le]
    ring

/-- Classification of infinite-volume Cooper-pair minimizers $\alpha$ of eq. (1.4) up to a global
phase (`prop:scalar-reduction`, `cor:high-density`, `eq:minimizers-form`). -/
theorem bcsFunctionalAlphaInf_minimizer_eq_opt {μ g Δ₀ : ℝ} (hμ : 1 < μ) (hg : 0 < g)
    (hΔ₀_nonneg : 0 ≤ Δ₀) (hΔ₀_min : bcsScalarEnergyInf μ g (Δ₀ : ℂ) = bcsMinEnergyInf μ g)
    {α : Momentum3 → ℂ} (hadm : IsAdmissibleAlphaInf μ α)
    (hmin_fun : bcsFunctionalAlphaInf μ g α = bcsMinEnergyInf μ g) :
    ∃ θ ∈ Set.Ico (0 : ℝ) (2 * Real.pi),
      ∀ᵐ p ∂(MeasureTheory.volume.restrict (shellCont μ)),
        α p = Complex.exp ((θ : ℂ) * Complex.I) * optAlpha (‖p‖ ^ 2 - μ) (Δ₀ : ℂ) := by
  rcases hadm with ⟨hα_meas, hα_le, hint⟩
  let γ : Momentum3 → ℝ := fun p ↦
    if ‖p‖ ^ 2 < μ then (1 / 2) * (1 + Real.sqrt (1 - 4 * ‖α p‖ ^ 2))
    else (1 / 2) * (1 - Real.sqrt (1 - 4 * ‖α p‖ ^ 2))
  have hset_lt : MeasurableSet {p : Momentum3 | ‖p‖ ^ 2 < μ} :=
    (isOpen_lt (continuous_norm.pow 2) continuous_const).measurableSet
  have hadm_dens : IsAdmissibleDensityInf μ γ α := by
    refine ⟨Measurable.ite hset_lt (by fun_prop) (by fun_prop), hα_meas, fun p _ ↦ ?_,
      Filter.Eventually.of_forall fun p ↦ ?_⟩
    · have h0 : 0 ≤ 1 - 4 * ‖α p‖ ^ 2 := by have := hα_le p; nlinarith [norm_nonneg (α p)]
      have h1 : Real.sqrt (1 - 4 * ‖α p‖ ^ 2) ≤ 1 :=
        Real.sqrt_le_iff.mpr ⟨zero_le_one, by nlinarith [sq_nonneg ‖α p‖]⟩
      have h2 := Real.sqrt_nonneg (1 - 4 * ‖α p‖ ^ 2)
      dsimp only [γ]; split_ifs <;> constructor <;> linarith
    · have h0 : 0 ≤ 1 - 4 * ‖α p‖ ^ 2 := by have := hα_le p; nlinarith [norm_nonneg (α p)]
      dsimp only [γ]; have hsq := Real.sq_sqrt h0; split_ifs <;> nlinarith
  have h1 := bcsScalarEnergyInf_le_bcsFunctionalInf hμ hg hadm_dens
  have h2 : bcsFunctionalInf μ g γ α ≤ bcsFunctionalAlphaInf μ g α := by
    rw [bcsFunctionalInf_def, bcsFunctionalAlphaInf_def]
    have h_eq_on : 2 * (∫ p in shellCont μ,
          (‖p‖ ^ 2 - μ) * (γ p - if ‖p‖ ^ 2 < μ then 1 else 0) * (2 * Real.pi)⁻¹ ^ 3) =
        ∫ p in shellCont μ,
          |‖p‖ ^ 2 - μ| * (1 - Real.sqrt (1 - 4 * ‖α p‖ ^ 2)) * (2 * Real.pi)⁻¹ ^ 3 := by
      rw [← MeasureTheory.integral_const_mul]
      refine MeasureTheory.setIntegral_congr_fun (measurableSet_shellCont μ) fun p _ ↦ ?_
      dsimp only [γ]
      by_cases hp : ‖p‖ ^ 2 < μ
      · simp only [hp, ↓reduceIte, abs_of_neg (sub_neg.mpr hp)]; ring
      · simp only [hp, ↓reduceIte, sub_zero, abs_of_nonneg (sub_nonneg.mpr (not_lt.mp hp))]; ring
    have h_set_le := MeasureTheory.setIntegral_le_integral (s := shellCont μ) hint
      (Filter.Eventually.of_forall fun p ↦ by
        have h0 : 0 ≤ 1 - 4 * ‖α p‖ ^ 2 := by have := hα_le p; nlinarith [norm_nonneg (α p)]
        have h1' : Real.sqrt (1 - 4 * ‖α p‖ ^ 2) ≤ 1 :=
          Real.sqrt_le_iff.mpr ⟨zero_le_one, by nlinarith [sq_nonneg ‖α p‖]⟩
        have : 0 ≤ 1 - Real.sqrt (1 - 4 * ‖α p‖ ^ 2) := by linarith
        positivity)
    linarith
  have hmin_dens : bcsFunctionalInf μ g γ α = bcsMinEnergyInf μ g := by linarith
  rcases bcsFunctionalInf_minimizer_eq_opt hμ hg hΔ₀_nonneg hΔ₀_min hadm_dens hmin_dens with
    ⟨θ, hθ, h_ae⟩
  refine ⟨θ, hθ, ?_⟩
  filter_upwards [h_ae] with p hp
  exact hp.2

end Papers.arxiv_2609_04060
