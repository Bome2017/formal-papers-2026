module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Muhammad Adil, Pranavkumar Pathak, Salman
   A. Alqahtani, "Secrecy Outage Analysis over Correlated Composite Generalized-Gamma Fading
   Channels", arXiv:2608.29414 (v1), https://arxiv.org/abs/2608.29414. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.MellinTransform.Inversion
public import PaperLib.Analysis.MellinTransform.Strip
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

import PaperLib.Analysis.SpecialFunctions.VerticalStirling
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta

/-!
# Mellin--Barnes Theory of Fox's $H$-Function

This module defines the Mellin--Barnes kernel `foxHKernel` and contour integral `foxH` (with
real-valued specialization `foxHReal`) following the convention of Mathai--Saxena--Haubold and
`arXiv:2608.29414v1`, and proves holomorphy, uniform vertical Stirling exponential decay, vertical
integrability, contour-shift invariance across open vertical strips, forward-of-inverse Mellin
identities, real-valuedness on `(0, ∞)`, real analyticity on `(0, ∞)`, and strip admissibility for
the $H^{2,0}_{0,2}$, $H^{3,0}_{1,3}$, and $H^{3,2}_{3,3}$ instances.

## Main declarations

- `Papers.«arxiv-2608.29414».foxHKernel`, `Papers.«arxiv-2608.29414».foxHKernel_def`
- `Papers.«arxiv-2608.29414».foxHDelta`, `Papers.«arxiv-2608.29414».foxHDelta_def`
- `Papers.«arxiv-2608.29414».IsFoxHStrip`, `Papers.«arxiv-2608.29414».isFoxHStrip_iff`
- `Papers.«arxiv-2608.29414».foxH`, `Papers.«arxiv-2608.29414».foxH_def`
- `Papers.«arxiv-2608.29414».foxHReal`, `Papers.«arxiv-2608.29414».foxHReal_def`
- `Papers.«arxiv-2608.29414».norm_Gamma_add_mul_I_le`
- `Papers.«arxiv-2608.29414».differentiableOn_foxHKernel`
- `Papers.«arxiv-2608.29414».exists_exp_decay_foxHKernel`,
  `Papers.«arxiv-2608.29414».verticalIntegrable_foxHKernel`
- `Papers.«arxiv-2608.29414».foxH_eq_of_isFoxHStrip`,
  `Papers.«arxiv-2608.29414».foxHReal_eq_of_isFoxHStrip`
- `Papers.«arxiv-2608.29414».hasMellin_foxH_of_isFoxHStrip`,
  `Papers.«arxiv-2608.29414».foxH_im_eq_zero`,
  `Papers.«arxiv-2608.29414».ofReal_foxHReal`,
  `Papers.«arxiv-2608.29414».hasMellin_foxHReal_of_isFoxHStrip`
- `Papers.«arxiv-2608.29414».continuousOn_foxHReal`,
  `Papers.«arxiv-2608.29414».analyticOnNhd_foxHReal`
- `Papers.«arxiv-2608.29414».isFoxHStrip_two_zero`,
  `Papers.«arxiv-2608.29414».isFoxHStrip_three_zero`,
  `Papers.«arxiv-2608.29414».isFoxHStrip_three_two`
- `Papers.«arxiv-2608.29414».foxHKernel_two_zero`,
  `Papers.«arxiv-2608.29414».foxHKernel_three_zero`,
  `Papers.«arxiv-2608.29414».foxHKernel_three_two`

## Source correspondence

Corresponds to the Mellin--Barnes definition and properties of the Fox $H$-function invoked in
Sections 3 and 5 (`prop:1prime`, `prop:3prime`, `prop:4prime`) of
`SOP_Composite_GG.tex` (`arXiv:2608.29414v1`).
-/

@[expose] public section

noncomputable section

open Complex Filter MeasureTheory Real Set
open scoped ComplexConjugate Topology

namespace Papers.arxiv_2608_29414

/-! ### Mellin--Barnes kernel, contour integral, and strip admissibility -/

/-- Mellin--Barnes kernel `\Theta(s)` of the Fox $H$-function `H^{m, n}_{p, q}` with upper pairs
`a : Fin p → ℝ × ℝ` and lower pairs `b : Fin q → ℝ × ℝ`, using `(Gamma ·)⁻¹` for the
denominator factors so reciprocal Gammas remain entire. -/
def foxHKernel (m n : ℕ) {p q : ℕ} (a : Fin p → ℝ × ℝ) (b : Fin q → ℝ × ℝ) (s : ℂ) : ℂ :=
  (∏ j ∈ Finset.univ.filter (fun j : Fin q ↦ (j : ℕ) < m),
      Complex.Gamma ((b j).1 + (b j).2 * s)) *
    (∏ j ∈ Finset.univ.filter (fun j : Fin p ↦ (j : ℕ) < n),
      Complex.Gamma (1 - (a j).1 - (a j).2 * s)) *
    (∏ j ∈ Finset.univ.filter (fun j : Fin q ↦ m ≤ (j : ℕ)),
      (Complex.Gamma (1 - (b j).1 - (b j).2 * s))⁻¹) *
    (∏ j ∈ Finset.univ.filter (fun j : Fin p ↦ n ≤ (j : ℕ)),
      (Complex.Gamma ((a j).1 + (a j).2 * s))⁻¹)

/-- Unfolding formula for `foxHKernel`. -/
theorem foxHKernel_def (m n : ℕ) {p q : ℕ} (a : Fin p → ℝ × ℝ) (b : Fin q → ℝ × ℝ) (s : ℂ) :
    foxHKernel m n a b s =
      (∏ j ∈ Finset.univ.filter (fun j : Fin q ↦ (j : ℕ) < m),
          Complex.Gamma ((b j).1 + (b j).2 * s)) *
        (∏ j ∈ Finset.univ.filter (fun j : Fin p ↦ (j : ℕ) < n),
          Complex.Gamma (1 - (a j).1 - (a j).2 * s)) *
        (∏ j ∈ Finset.univ.filter (fun j : Fin q ↦ m ≤ (j : ℕ)),
          (Complex.Gamma (1 - (b j).1 - (b j).2 * s))⁻¹) *
        (∏ j ∈ Finset.univ.filter (fun j : Fin p ↦ n ≤ (j : ℕ)),
          (Complex.Gamma ((a j).1 + (a j).2 * s))⁻¹) := rfl

/-- Decay balance parameter `\Delta = \sum_{j < m} B_j + \sum_{j < n} A_j -
\sum_{j \ge m} B_j - \sum_{j \ge n} A_j` governing exponential convergence along vertical
contours. -/
def foxHDelta (m n : ℕ) {p q : ℕ} (a : Fin p → ℝ × ℝ) (b : Fin q → ℝ × ℝ) : ℝ :=
  (∑ j ∈ Finset.univ.filter (fun j : Fin q ↦ (j : ℕ) < m), (b j).2) +
    (∑ j ∈ Finset.univ.filter (fun j : Fin p ↦ (j : ℕ) < n), (a j).2) -
    (∑ j ∈ Finset.univ.filter (fun j : Fin q ↦ m ≤ (j : ℕ)), (b j).2) -
    (∑ j ∈ Finset.univ.filter (fun j : Fin p ↦ n ≤ (j : ℕ)), (a j).2)

/-- Unfolding formula for `foxHDelta`. -/
theorem foxHDelta_def (m n : ℕ) {p q : ℕ} (a : Fin p → ℝ × ℝ) (b : Fin q → ℝ × ℝ) :
    foxHDelta m n a b =
      (∑ j ∈ Finset.univ.filter (fun j : Fin q ↦ (j : ℕ) < m), (b j).2) +
        (∑ j ∈ Finset.univ.filter (fun j : Fin p ↦ (j : ℕ) < n), (a j).2) -
        (∑ j ∈ Finset.univ.filter (fun j : Fin q ↦ m ≤ (j : ℕ)), (b j).2) -
        (∑ j ∈ Finset.univ.filter (fun j : Fin p ↦ n ≤ (j : ℕ)), (a j).2) := rfl

/-- Open vertical strip admissibility `(cLo, cHi)` for the Fox $H$-function: positive scaling
coefficients `A_j, B_j > 0`, nonempty strip `cLo < cHi`, separation of left and right numerator
poles from `{s | cLo < s.re ∧ s.re < cHi}`, and positive decay parameter `0 < foxHDelta`. -/
def IsFoxHStrip (m n : ℕ) {p q : ℕ} (a : Fin p → ℝ × ℝ) (b : Fin q → ℝ × ℝ)
    (cLo cHi : ℝ) : Prop :=
  (∀ j : Fin p, 0 < (a j).2) ∧
  (∀ j : Fin q, 0 < (b j).2) ∧
  cLo < cHi ∧
  (∀ j : Fin q, (j : ℕ) < m → 0 < (b j).1 + (b j).2 * cLo) ∧
  (∀ j : Fin p, (j : ℕ) < n → 0 < 1 - (a j).1 - (a j).2 * cHi) ∧
  0 < foxHDelta m n a b

/-- Equivalence characterization for `IsFoxHStrip`. -/
theorem isFoxHStrip_iff (m n : ℕ) {p q : ℕ} (a : Fin p → ℝ × ℝ) (b : Fin q → ℝ × ℝ)
    (cLo cHi : ℝ) :
    IsFoxHStrip m n a b cLo cHi ↔
      (∀ j : Fin p, 0 < (a j).2) ∧
      (∀ j : Fin q, 0 < (b j).2) ∧
      cLo < cHi ∧
      (∀ j : Fin q, (j : ℕ) < m → 0 < (b j).1 + (b j).2 * cLo) ∧
      (∀ j : Fin p, (j : ℕ) < n → 0 < 1 - (a j).1 - (a j).2 * cHi) ∧
      0 < foxHDelta m n a b := Iff.rfl

/-- Fox $H$-function evaluated along the vertical contour `Re s = c`:
`H^{m, n}_{p, q}[z | a; b] = (2πi)^{-1} ∫_{Re s = c} \Theta(s) z^{-s} ds`. -/
def foxH (c : ℝ) (m n : ℕ) {p q : ℕ} (a : Fin p → ℝ × ℝ) (b : Fin q → ℝ × ℝ) (z : ℝ) : ℂ :=
  mellinInv c (foxHKernel m n a b) z

/-- Unfolding formula for `foxH`. -/
theorem foxH_def (c : ℝ) (m n : ℕ) {p q : ℕ} (a : Fin p → ℝ × ℝ) (b : Fin q → ℝ × ℝ)
    (z : ℝ) : foxH c m n a b z = mellinInv c (foxHKernel m n a b) z := rfl

/-- Function-level unfolding formula for `foxH`. -/
theorem foxH_eq_mellinInv (c : ℝ) (m n : ℕ) {p q : ℕ} (a : Fin p → ℝ × ℝ) (b : Fin q → ℝ × ℝ) :
    foxH c m n a b = mellinInv c (foxHKernel m n a b) := rfl

/-- Real part of the Fox $H$-function along the contour `Re s = c`. For positive `z` and real
parameters on an admissible strip, `foxH` is real-valued so `(foxHReal ... : ℂ) = foxH ...`. -/
def foxHReal (c : ℝ) (m n : ℕ) {p q : ℕ} (a : Fin p → ℝ × ℝ) (b : Fin q → ℝ × ℝ) (z : ℝ) : ℝ :=
  (foxH c m n a b z).re

/-- Unfolding formula for `foxHReal`. -/
theorem foxHReal_def (c : ℝ) (m n : ℕ) {p q : ℕ} (a : Fin p → ℝ × ℝ) (b : Fin q → ℝ × ℝ)
    (z : ℝ) : foxHReal c m n a b z = (foxH c m n a b z).re := rfl

/-! ### Uniform vertical Gamma bound on the right half-plane -/

/-- For positive real `a` and any `y : ℝ`, `‖Complex.Gamma (a + y * I)‖ ≤ Real.Gamma a`. -/
theorem norm_Gamma_add_mul_I_le {a : ℝ} (ha : 0 < a) (y : ℝ) :
    ‖Complex.Gamma ((a : ℂ) + (y : ℂ) * Complex.I)‖ ≤ Real.Gamma a := by
  have hre : 0 < ((a : ℂ) + (y : ℂ) * Complex.I).re := by simpa using ha
  rw [Complex.Gamma_eq_integral hre, Complex.GammaIntegral]
  refine (norm_integral_le_integral_norm _).trans_eq ?_
  rw [Real.Gamma_eq_integral ha]
  refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
  have ht0 : 0 < t := ht
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
    Complex.norm_cpow_eq_rpow_re_of_pos ht0]
  simp

/-! ### Conjugation symmetry and holomorphy on admissible strips -/

private lemma foxHKernel_conj {m n : ℕ} {p q : ℕ} (a : Fin p → ℝ × ℝ) (b : Fin q → ℝ × ℝ)
    (s : ℂ) : foxHKernel m n a b (conj s) = conj (foxHKernel m n a b s) := by
  rw [foxHKernel_def, foxHKernel_def, map_mul, map_mul, map_mul,
    map_prod, map_prod, map_prod, map_prod]
  simp only [map_inv₀, ← Complex.Gamma_conj, map_sub, map_add, map_one, map_mul,
    Complex.conj_ofReal]

/-- On an admissible strip `{s : ℂ | cLo < s.re ∧ s.re < cHi}`, `foxHKernel` is holomorphic. -/
theorem differentiableOn_foxHKernel {m n : ℕ} {p q : ℕ} {a : Fin p → ℝ × ℝ} {b : Fin q → ℝ × ℝ}
    {cLo cHi : ℝ} (hadm : IsFoxHStrip m n a b cLo cHi) :
    DifferentiableOn ℂ (foxHKernel m n a b) {s : ℂ | cLo < s.re ∧ s.re < cHi} := by
  rcases hadm with ⟨ha_pos, hb_pos, _, hb_lo, ha_hi, _⟩
  intro s hs
  refine DifferentiableAt.differentiableWithinAt ?_
  rw [funext (foxHKernel_def m n a b)]
  refine (((DifferentiableAt.fun_finsetProd fun j hj ↦ ?_).mul
    (DifferentiableAt.fun_finsetProd fun j hj ↦ ?_)).mul
    (DifferentiableAt.fun_finsetProd fun j hj ↦ ?_)).mul
    (DifferentiableAt.fun_finsetProd fun j hj ↦ ?_)
  · have hjm : (j : ℕ) < m := (Finset.mem_filter.mp hj).2
    have hre : 0 < (((b j).1 : ℂ) + ((b j).2 : ℂ) * s).re := by
      have h1 : 0 < (b j).1 + (b j).2 * cLo := hb_lo j hjm
      have h2 : (b j).2 * cLo < (b j).2 * s.re := mul_lt_mul_of_pos_left hs.1 (hb_pos j)
      simpa using by linarith
    exact (Complex.differentiableAt_Gamma _ fun k hk ↦ by
      have h0 : 0 < (-(k : ℝ)) := by simpa [hk] using hre
      linarith [Nat.cast_nonneg (α := ℝ) k]).comp s
      ((differentiableAt_const _).add (differentiableAt_id.const_mul _))
  · have hjn : (j : ℕ) < n := (Finset.mem_filter.mp hj).2
    have hre : 0 < (1 - ((a j).1 : ℂ) - ((a j).2 : ℂ) * s).re := by
      have h1 : 0 < 1 - (a j).1 - (a j).2 * cHi := ha_hi j hjn
      have h2 : (a j).2 * s.re < (a j).2 * cHi := mul_lt_mul_of_pos_left hs.2 (ha_pos j)
      simpa using by linarith
    exact (Complex.differentiableAt_Gamma _ fun k hk ↦ by
      have h0 : 0 < (-(k : ℝ)) := by simpa [hk] using hre
      linarith [Nat.cast_nonneg (α := ℝ) k]).comp s
      (((differentiableAt_const _).sub (differentiableAt_const _)).sub
        (differentiableAt_id.const_mul _))
  · exact (Complex.differentiable_one_div_Gamma _).comp s
      (((differentiableAt_const _).sub (differentiableAt_const _)).sub
        (differentiableAt_id.const_mul _))
  · exact (Complex.differentiable_one_div_Gamma _).comp s
      ((differentiableAt_const _).add (differentiableAt_id.const_mul _))

/-! ### Uniform vertical Stirling exponential decay -/

private lemma rpow_le_max_endpoints {B x₁ x₂ x : ℝ} (hB : 0 < B) (hx₁ : x₁ ≤ x) (hx₂ : x ≤ x₂) :
    B ^ x ≤ max (B ^ x₁) (B ^ x₂) := by
  rcases le_or_gt 1 B with hB1 | hB1
  · exact (Real.rpow_le_rpow_of_exponent_le hB1 hx₂).trans (le_max_right _ _)
  · exact (Real.rpow_le_rpow_of_exponent_ge hB hB1.le hx₁).trans (le_max_left _ _)

private lemma exists_tail_gamma_num_bound (α B σ₁ σ₂ : ℝ) (hB : 0 < B) :
    ∃ T₀ ≥ (1 : ℝ), ∃ C > 0, ∃ K : ℝ, ∀ σ ∈ Set.Icc σ₁ σ₂, ∀ t : ℝ, T₀ ≤ |t| →
      ‖Complex.Gamma ((α : ℂ) + (B : ℂ) * ((σ : ℂ) + (t : ℂ) * Complex.I))‖ ≤
        C * |t| ^ K * Real.exp (-Real.pi * B / 2 * |t|) := by
  obtain ⟨_, c₂, _, hc₂, hbd⟩ :=
    Complex.exists_vertical_strip_Gamma_bounds (α + B * σ₁) (α + B * σ₂)
  let K : ℝ := α + B * σ₂ - 1 / 2
  let M_B : ℝ := max (B ^ (α + B * σ₁ - 1 / 2)) (B ^ (α + B * σ₂ - 1 / 2))
  refine ⟨max 1 B⁻¹, le_max_left _ _, c₂ * M_B,
    mul_pos hc₂ (lt_max_of_lt_left (Real.rpow_pos_of_pos hB _)), K, fun σ hσ t ht ↦ ?_⟩
  have ht1 : 1 ≤ |t| := (le_max_left 1 B⁻¹).trans ht
  have hBt1 : 1 ≤ |B * t| := by
    rw [abs_mul, abs_of_pos hB]
    calc (1 : ℝ) = B * B⁻¹ := (mul_inv_cancel₀ hB.ne').symm
      _ ≤ B * |t| := mul_le_mul_of_nonneg_left ((le_max_right 1 B⁻¹).trans ht) hB.le
  have hσ_mem : α + B * σ ∈ Set.Icc (α + B * σ₁) (α + B * σ₂) :=
    ⟨by nlinarith [hσ.1], by nlinarith [hσ.2]⟩
  have hgam := (hbd (α + B * σ) hσ_mem (B * t) hBt1).2
  have heq : ((α : ℂ) + (B : ℂ) * ((σ : ℂ) + (t : ℂ) * Complex.I)) =
      ((α + B * σ : ℝ) : ℂ) + ((B * t : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [heq]
  have hrpow : |B * t| ^ (α + B * σ - 1 / 2) =
      B ^ (α + B * σ - 1 / 2) * |t| ^ (α + B * σ - 1 / 2) := by
    rw [abs_mul, abs_of_pos hB, Real.mul_rpow hB.le (abs_nonneg t)]
  have hBpow : B ^ (α + B * σ - 1 / 2) ≤ M_B :=
    rpow_le_max_endpoints hB (by nlinarith [hσ.1]) (by nlinarith [hσ.2])
  have htpow : |t| ^ (α + B * σ - 1 / 2) ≤ |t| ^ K :=
    Real.rpow_le_rpow_of_exponent_le ht1 (by dsimp [K]; nlinarith [hσ.2])
  have hexp : Real.exp (-Real.pi * |B * t| / 2) = Real.exp (-Real.pi * B / 2 * |t|) := by
    rw [abs_mul, abs_of_pos hB]; ring_nf
  calc ‖Complex.Gamma (((α + B * σ : ℝ) : ℂ) + ((B * t : ℝ) : ℂ) * Complex.I)‖
      ≤ c₂ * |B * t| ^ (α + B * σ - 1 / 2) * Real.exp (-Real.pi * |B * t| / 2) := hgam
    _ = c₂ * (B ^ (α + B * σ - 1 / 2) * |t| ^ (α + B * σ - 1 / 2)) *
          Real.exp (-Real.pi * B / 2 * |t|) := by rw [hrpow, hexp]
    _ ≤ c₂ * (M_B * |t| ^ K) * Real.exp (-Real.pi * B / 2 * |t|) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left
            (mul_le_mul hBpow htpow (Real.rpow_nonneg (abs_nonneg t) _)
              (le_max_of_le_left (Real.rpow_pos_of_pos hB _).le))
            hc₂.le)
          (Real.exp_pos _).le
    _ = c₂ * M_B * |t| ^ K * Real.exp (-Real.pi * B / 2 * |t|) := by ring

private lemma exists_tail_gamma_num_refl_bound (α A σ₁ σ₂ : ℝ) (hA : 0 < A) :
    ∃ T₀ ≥ (1 : ℝ), ∃ C > 0, ∃ K : ℝ, ∀ σ ∈ Set.Icc σ₁ σ₂, ∀ t : ℝ, T₀ ≤ |t| →
      ‖Complex.Gamma (1 - (α : ℂ) - (A : ℂ) * ((σ : ℂ) + (t : ℂ) * Complex.I))‖ ≤
        C * |t| ^ K * Real.exp (-Real.pi * A / 2 * |t|) := by
  obtain ⟨T₀, hT₀, C, hC, K, hbd⟩ := exists_tail_gamma_num_bound (1 - α) A (-σ₂) (-σ₁) hA
  refine ⟨T₀, hT₀, C, hC, K, fun σ hσ t ht ↦ ?_⟩
  have heq : 1 - (α : ℂ) - (A : ℂ) * ((σ : ℂ) + (t : ℂ) * Complex.I) =
      ((1 - α : ℝ) : ℂ) + (A : ℂ) * (((-σ : ℝ) : ℂ) + ((-t : ℝ) : ℂ) * Complex.I) := by
    push_cast; ring
  rw [heq]
  have hbd' := hbd (-σ) ⟨by linarith [hσ.2], by linarith [hσ.1]⟩ (-t) (by simpa [abs_neg] using ht)
  simpa [abs_neg] using hbd'

private lemma exists_tail_gamma_inv_bound (α B σ₁ σ₂ : ℝ) (hB : 0 < B) :
    ∃ T₀ ≥ (1 : ℝ), ∃ C > 0, ∃ K : ℝ, ∀ σ ∈ Set.Icc σ₁ σ₂, ∀ t : ℝ, T₀ ≤ |t| →
      ‖(Complex.Gamma ((α : ℂ) + (B : ℂ) * ((σ : ℂ) + (t : ℂ) * Complex.I)))⁻¹‖ ≤
        C * |t| ^ K * Real.exp (Real.pi * B / 2 * |t|) := by
  obtain ⟨c₁, _, hc₁, _, hbd⟩ :=
    Complex.exists_vertical_strip_Gamma_bounds (α + B * σ₁) (α + B * σ₂)
  let K : ℝ := -(α + B * σ₁ - 1 / 2)
  let M_B : ℝ := max (B ^ (-(α + B * σ₂ - 1 / 2))) (B ^ (-(α + B * σ₁ - 1 / 2)))
  refine ⟨max 1 B⁻¹, le_max_left _ _, c₁⁻¹ * M_B,
    mul_pos (inv_pos.mpr hc₁) (lt_max_of_lt_left (Real.rpow_pos_of_pos hB _)),
    K, fun σ hσ t ht ↦ ?_⟩
  have ht1 : 1 ≤ |t| := (le_max_left 1 B⁻¹).trans ht
  have hBt1 : 1 ≤ |B * t| := by
    rw [abs_mul, abs_of_pos hB]
    calc (1 : ℝ) = B * B⁻¹ := (mul_inv_cancel₀ hB.ne').symm
      _ ≤ B * |t| := mul_le_mul_of_nonneg_left ((le_max_right 1 B⁻¹).trans ht) hB.le
  have hσ_mem : α + B * σ ∈ Set.Icc (α + B * σ₁) (α + B * σ₂) :=
    ⟨by nlinarith [hσ.1], by nlinarith [hσ.2]⟩
  have hgam := (hbd (α + B * σ) hσ_mem (B * t) hBt1).1
  have heq : ((α : ℂ) + (B : ℂ) * ((σ : ℂ) + (t : ℂ) * Complex.I)) =
      ((α + B * σ : ℝ) : ℂ) + ((B * t : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [heq, norm_inv]
  have hden_pos : 0 < c₁ * |B * t| ^ (α + B * σ - 1 / 2) * Real.exp (-Real.pi * |B * t| / 2) :=
    mul_pos (mul_pos hc₁ (Real.rpow_pos_of_pos (by linarith) _)) (Real.exp_pos _)
  have hinv := inv_anti₀ hden_pos hgam
  have hinv_eq :
      (c₁ * |B * t| ^ (α + B * σ - 1 / 2) * Real.exp (-Real.pi * |B * t| / 2))⁻¹ =
        c₁⁻¹ * (B ^ (-(α + B * σ - 1 / 2)) * |t| ^ (-(α + B * σ - 1 / 2))) *
          Real.exp (Real.pi * B / 2 * |t|) := by
    have hBt_pos : 0 < |B * t| := by linarith
    have ht_pos : 0 < |t| := by linarith
    rw [mul_inv, mul_inv, abs_mul, abs_of_pos hB, Real.mul_rpow hB.le ht_pos.le,
      mul_inv, ← Real.rpow_neg hB.le, ← Real.rpow_neg ht_pos.le, ← Real.exp_neg]
    have hexp_arg : -(-Real.pi * (B * |t|) / 2) = Real.pi * B / 2 * |t| := by ring
    rw [hexp_arg]
  have hBpow : B ^ (-(α + B * σ - 1 / 2)) ≤ M_B :=
    rpow_le_max_endpoints hB (by nlinarith [hσ.2]) (by nlinarith [hσ.1])
  have htpow : |t| ^ (-(α + B * σ - 1 / 2)) ≤ |t| ^ K :=
    Real.rpow_le_rpow_of_exponent_le ht1 (by dsimp [K]; nlinarith [hσ.1])
  calc (‖Complex.Gamma (((α + B * σ : ℝ) : ℂ) + ((B * t : ℝ) : ℂ) * Complex.I)‖)⁻¹
      ≤ c₁⁻¹ * (B ^ (-(α + B * σ - 1 / 2)) * |t| ^ (-(α + B * σ - 1 / 2))) *
          Real.exp (Real.pi * B / 2 * |t|) := by rw [← hinv_eq]; exact hinv
    _ ≤ c₁⁻¹ * (M_B * |t| ^ K) * Real.exp (Real.pi * B / 2 * |t|) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left
            (mul_le_mul hBpow htpow (Real.rpow_nonneg (abs_nonneg t) _)
              (le_max_of_le_left (Real.rpow_pos_of_pos hB _).le))
            (inv_nonneg.mpr hc₁.le))
          (Real.exp_pos _).le
    _ = c₁⁻¹ * M_B * |t| ^ K * Real.exp (Real.pi * B / 2 * |t|) := by ring

private lemma exists_tail_gamma_inv_refl_bound (α B σ₁ σ₂ : ℝ) (hB : 0 < B) :
    ∃ T₀ ≥ (1 : ℝ), ∃ C > 0, ∃ K : ℝ, ∀ σ ∈ Set.Icc σ₁ σ₂, ∀ t : ℝ, T₀ ≤ |t| →
      ‖(Complex.Gamma (1 - (α : ℂ) - (B : ℂ) * ((σ : ℂ) + (t : ℂ) * Complex.I)))⁻¹‖ ≤
        C * |t| ^ K * Real.exp (Real.pi * B / 2 * |t|) := by
  obtain ⟨T₀, hT₀, C, hC, K, hbd⟩ := exists_tail_gamma_inv_bound (1 - α) B (-σ₂) (-σ₁) hB
  refine ⟨T₀, hT₀, C, hC, K, fun σ hσ t ht ↦ ?_⟩
  have heq : 1 - (α : ℂ) - (B : ℂ) * ((σ : ℂ) + (t : ℂ) * Complex.I) =
      ((1 - α : ℝ) : ℂ) + (B : ℂ) * (((-σ : ℝ) : ℂ) + ((-t : ℝ) : ℂ) * Complex.I) := by
    push_cast; ring
  rw [heq]
  have hbd' := hbd (-σ) ⟨by linarith [hσ.2], by linarith [hσ.1]⟩ (-t) (by simpa [abs_neg] using ht)
  simpa [abs_neg] using hbd'

private lemma exists_finset_prod_tail_bound {ι : Type*} (s : Finset ι)
    (f : ι → ℂ → ℂ) (ε : ι → ℝ) (σ₁ σ₂ : ℝ)
    (hf : ∀ j ∈ s, ∃ T₀ ≥ (1 : ℝ), ∃ C > 0, ∃ K : ℝ, ∀ σ ∈ Set.Icc σ₁ σ₂, ∀ t : ℝ, T₀ ≤ |t| →
      ‖f j ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤ C * |t| ^ K * Real.exp (ε j * |t|)) :
    ∃ T₀ ≥ (1 : ℝ), ∃ C > 0, ∃ K : ℝ, ∀ σ ∈ Set.Icc σ₁ σ₂, ∀ t : ℝ, T₀ ≤ |t| →
      ‖∏ j ∈ s, f j ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤
        C * |t| ^ K * Real.exp ((∑ j ∈ s, ε j) * |t|) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨1, le_rfl, 1, one_pos, 0, fun _ _ _ _ ↦ ?_⟩
    simp
  | insert a s ha ih =>
    obtain ⟨Ta, hTa, Ca, hCa, Ka, hfa⟩ := hf a (Finset.mem_insert_self a s)
    obtain ⟨Ts, hTs, Cs, hCs, Ks, hfs⟩ :=
      ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)
    refine ⟨max Ta Ts, le_max_of_le_left hTa, Ca * Cs, mul_pos hCa hCs, Ka + Ks,
      fun σ hσ t ht ↦ ?_⟩
    have htTa : Ta ≤ |t| := (le_max_left Ta Ts).trans ht
    have htTs : Ts ≤ |t| := (le_max_right Ta Ts).trans ht
    have ht0 : 0 < |t| := lt_of_lt_of_le one_pos (hTa.trans htTa)
    rw [Finset.prod_insert ha, norm_mul, Finset.sum_insert ha, add_mul, Real.exp_add,
      Real.rpow_add ht0]
    have hmul := mul_le_mul (hfa σ hσ t htTa) (hfs σ hσ t htTs) (norm_nonneg _)
      (mul_nonneg (mul_nonneg hCa.le (Real.rpow_nonneg ht0.le _)) (Real.exp_pos _).le)
    refine hmul.trans_eq ?_
    ring

/-- **Uniform exponential decay of `foxHKernel` on compact vertical sub-strips**: if
`IsFoxHStrip m n a b cLo cHi` and `[σ₁, σ₂] ⊆ (cLo, cHi)`, then `‖foxHKernel m n a b (σ + t * I)‖`
decays uniformly like `M * exp (-(π * foxHDelta m n a b / 4) * |t|)` for all `σ ∈ [σ₁, σ₂]` and
all `t : ℝ`. -/
theorem exists_exp_decay_foxHKernel {m n : ℕ} {p q : ℕ} {a : Fin p → ℝ × ℝ} {b : Fin q → ℝ × ℝ}
    {cLo cHi σ₁ σ₂ : ℝ} (hadm : IsFoxHStrip m n a b cLo cHi)
    (hσ₁ : cLo < σ₁) (hσ₂ : σ₂ < cHi) :
    ∃ M > 0, ∀ σ ∈ Set.Icc σ₁ σ₂, ∀ t : ℝ,
      ‖foxHKernel m n a b ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤
        M * Real.exp (-(Real.pi * foxHDelta m n a b / 4) * |t|) := by
  rcases lt_or_ge σ₂ σ₁ with hlt | hσle
  · exact ⟨1, one_pos, fun _ hσ _ ↦ absurd (hσ.1.trans hσ.2) (not_le.mpr hlt)⟩
  have hadm' := hadm
  rcases hadm' with ⟨ha_pos, hb_pos, _, _, _, hΔ⟩
  let s₁ := Finset.univ.filter (fun j : Fin q ↦ (j : ℕ) < m)
  let s₂ := Finset.univ.filter (fun j : Fin p ↦ (j : ℕ) < n)
  let s₃ := Finset.univ.filter (fun j : Fin q ↦ m ≤ (j : ℕ))
  let s₄ := Finset.univ.filter (fun j : Fin p ↦ n ≤ (j : ℕ))
  obtain ⟨T₁, hT₁, C₁, hC₁, K₁, hb₁⟩ := exists_finset_prod_tail_bound s₁
    (fun j s ↦ Complex.Gamma ((b j).1 + (b j).2 * s))
    (fun j ↦ -Real.pi * (b j).2 / 2) σ₁ σ₂ fun j _ ↦
      exists_tail_gamma_num_bound (b j).1 (b j).2 σ₁ σ₂ (hb_pos j)
  obtain ⟨T₂, hT₂, C₂, hC₂, K₂, hb₂⟩ := exists_finset_prod_tail_bound s₂
    (fun j s ↦ Complex.Gamma (1 - (a j).1 - (a j).2 * s))
    (fun j ↦ -Real.pi * (a j).2 / 2) σ₁ σ₂ fun j _ ↦
      exists_tail_gamma_num_refl_bound (a j).1 (a j).2 σ₁ σ₂ (ha_pos j)
  obtain ⟨T₃, hT₃, C₃, hC₃, K₃, hb₃⟩ := exists_finset_prod_tail_bound s₃
    (fun j s ↦ (Complex.Gamma (1 - (b j).1 - (b j).2 * s))⁻¹)
    (fun j ↦ Real.pi * (b j).2 / 2) σ₁ σ₂ fun j _ ↦
      exists_tail_gamma_inv_refl_bound (b j).1 (b j).2 σ₁ σ₂ (hb_pos j)
  obtain ⟨T₄, hT₄, C₄, hC₄, K₄, hb₄⟩ := exists_finset_prod_tail_bound s₄
    (fun j s ↦ (Complex.Gamma ((a j).1 + (a j).2 * s))⁻¹)
    (fun j ↦ Real.pi * (a j).2 / 2) σ₁ σ₂ fun j _ ↦
      exists_tail_gamma_inv_bound (a j).1 (a j).2 σ₁ σ₂ (ha_pos j)
  let T₀ : ℝ := max (max T₁ T₂) (max T₃ T₄)
  have hT₀ : 1 ≤ T₀ := le_max_of_le_left (le_max_of_le_left hT₁)
  let C : ℝ := C₁ * C₂ * C₃ * C₄
  have hC : 0 < C := by positivity
  let K : ℝ := K₁ + K₂ + K₃ + K₄
  let η : ℝ := Real.pi * foxHDelta m n a b / 4
  have hη : 0 < η := by dsimp [η]; positivity
  have htail_poly : ∀ σ ∈ Set.Icc σ₁ σ₂, ∀ t : ℝ, T₀ ≤ |t| →
      ‖foxHKernel m n a b ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤
        C * |t| ^ K * Real.exp (-(2 * η) * |t|) := by
    intro σ hσ t ht
    have ht₁ : T₁ ≤ |t| := ((le_max_left T₁ T₂).trans (le_max_left _ _)).trans ht
    have ht₂ : T₂ ≤ |t| := ((le_max_right T₁ T₂).trans (le_max_left _ _)).trans ht
    have ht₃ : T₃ ≤ |t| := ((le_max_left T₃ T₄).trans (le_max_right _ _)).trans ht
    have ht₄ : T₄ ≤ |t| := ((le_max_right T₃ T₄).trans (le_max_right _ _)).trans ht
    have ht_pos : 0 < |t| := lt_of_lt_of_le one_pos (hT₀.trans ht)
    rw [foxHKernel_def, norm_mul, norm_mul, norm_mul]
    have h12 := mul_le_mul (hb₁ σ hσ t ht₁) (hb₂ σ hσ t ht₂) (norm_nonneg _)
      (by positivity)
    have h123 := mul_le_mul h12 (hb₃ σ hσ t ht₃) (norm_nonneg _) (by positivity)
    have h1234 := mul_le_mul h123 (hb₄ σ hσ t ht₄) (norm_nonneg _) (by positivity)
    refine h1234.trans_eq ?_
    have hrpow : |t| ^ K₁ * |t| ^ K₂ * |t| ^ K₃ * |t| ^ K₄ = |t| ^ K := by
      simp only [K]
      rw [← Real.rpow_add ht_pos, ← Real.rpow_add ht_pos, ← Real.rpow_add ht_pos]
    have hexp_sum :
        (∑ j ∈ s₁, -Real.pi * (b j).2 / 2) + (∑ j ∈ s₂, -Real.pi * (a j).2 / 2) +
          (∑ j ∈ s₃, Real.pi * (b j).2 / 2) + (∑ j ∈ s₄, Real.pi * (a j).2 / 2) =
          -(2 * η) := by
      have hs₁ : (∑ j ∈ s₁, -Real.pi * (b j).2 / 2) =
          -(Real.pi / 2) * ∑ j ∈ s₁, (b j).2 := by
        simp_rw [show ∀ x : ℝ, -Real.pi * x / 2 = -(Real.pi / 2) * x from fun x ↦ by ring,
          ← Finset.mul_sum]
      have hs₂ : (∑ j ∈ s₂, -Real.pi * (a j).2 / 2) =
          -(Real.pi / 2) * ∑ j ∈ s₂, (a j).2 := by
        simp_rw [show ∀ x : ℝ, -Real.pi * x / 2 = -(Real.pi / 2) * x from fun x ↦ by ring,
          ← Finset.mul_sum]
      have hs₃ : (∑ j ∈ s₃, Real.pi * (b j).2 / 2) =
          (Real.pi / 2) * ∑ j ∈ s₃, (b j).2 := by
        simp_rw [show ∀ x : ℝ, Real.pi * x / 2 = (Real.pi / 2) * x from fun x ↦ by ring,
          ← Finset.mul_sum]
      have hs₄ : (∑ j ∈ s₄, Real.pi * (a j).2 / 2) =
          (Real.pi / 2) * ∑ j ∈ s₄, (a j).2 := by
        simp_rw [show ∀ x : ℝ, Real.pi * x / 2 = (Real.pi / 2) * x from fun x ↦ by ring,
          ← Finset.mul_sum]
      rw [hs₁, hs₂, hs₃, hs₄]
      dsimp [η, foxHDelta, s₁, s₂, s₃, s₄]
      ring
    calc C₁ * |t| ^ K₁ * Real.exp ((∑ j ∈ s₁, -Real.pi * (b j).2 / 2) * |t|) *
            (C₂ * |t| ^ K₂ * Real.exp ((∑ j ∈ s₂, -Real.pi * (a j).2 / 2) * |t|)) *
            (C₃ * |t| ^ K₃ * Real.exp ((∑ j ∈ s₃, Real.pi * (b j).2 / 2) * |t|)) *
            (C₄ * |t| ^ K₄ * Real.exp ((∑ j ∈ s₄, Real.pi * (a j).2 / 2) * |t|))
        = (C₁ * C₂ * C₃ * C₄) * (|t| ^ K₁ * |t| ^ K₂ * |t| ^ K₃ * |t| ^ K₄) *
            (Real.exp ((∑ j ∈ s₁, -Real.pi * (b j).2 / 2) * |t|) *
              Real.exp ((∑ j ∈ s₂, -Real.pi * (a j).2 / 2) * |t|) *
              Real.exp ((∑ j ∈ s₃, Real.pi * (b j).2 / 2) * |t|) *
              Real.exp ((∑ j ∈ s₄, Real.pi * (a j).2 / 2) * |t|)) := by ring
      _ = C * |t| ^ K * Real.exp (-(2 * η) * |t|) := by
          rw [hrpow, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add, ← add_mul, ← add_mul,
            ← add_mul, hexp_sum]
  let N : ℕ := Nat.ceil (max K 0)
  have hKN : K ≤ (N : ℝ) := (le_max_left K 0).trans (Nat.le_ceil _)
  let Ctail : ℝ := C * ((Nat.factorial N : ℝ) / η ^ N)
  have hCtail : 0 < Ctail := by positivity
  let rect : Set (ℝ × ℝ) := Set.Icc σ₁ σ₂ ×ˢ Set.Icc (-T₀) T₀
  have hrect_ne : rect.Nonempty := ⟨(σ₁, 0), ⟨le_rfl, hσle⟩, by linarith, by linarith⟩
  have hrect_sub : ∀ p ∈ rect, ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I) ∈
      {s : ℂ | cLo < s.re ∧ s.re < cHi} := fun p hp ↦ by
    simpa only [Set.mem_ofPred_eq, add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im,
      mul_one, sub_self, add_zero] using ⟨hσ₁.trans_le hp.1.1, hp.1.2.trans_lt hσ₂⟩
  have hcont : ContinuousOn
      (fun p : ℝ × ℝ ↦ ‖foxHKernel m n a b ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I)‖) rect := by
    refine ContinuousOn.norm ?_
    have hdiff := (differentiableOn_foxHKernel hadm).continuousOn
    refine hdiff.comp (Continuous.continuousOn (by fun_prop)) fun p hp ↦ hrect_sub p hp
  obtain ⟨pmax, _, hpmax⟩ := (isCompact_Icc.prod isCompact_Icc).exists_isMaxOn hrect_ne hcont
  let M₀ : ℝ := max 1 ‖foxHKernel m n a b ((pmax.1 : ℂ) + (pmax.2 : ℂ) * Complex.I)‖
  have hM₀ : 0 < M₀ := lt_max_of_lt_left one_pos
  let M : ℝ := max Ctail (M₀ * Real.exp (η * T₀))
  refine ⟨M, lt_max_of_lt_left hCtail, fun σ hσ t ↦ ?_⟩
  rcases le_or_gt T₀ |t| with ht | ht
  · have ht1 : 1 ≤ |t| := hT₀.trans ht
    have hpow_le : |t| ^ K ≤ |t| ^ N := by
      simpa [Real.rpow_natCast] using Real.rpow_le_rpow_of_exponent_le ht1 hKN
    have hexp_tay : (η * |t|) ^ N / (Nat.factorial N : ℝ) ≤ Real.exp (η * |t|) :=
      @Real.pow_div_factorial_le_exp (η * |t|) (mul_nonneg hη.le (abs_nonneg t)) N
    have hpoly_exp : |t| ^ N * Real.exp (-η * |t|) ≤ (Nat.factorial N : ℝ) / η ^ N := by
      have h1 : (η * |t|) ^ N ≤ (Nat.factorial N : ℝ) * Real.exp (η * |t|) := by
        rw [div_le_iff₀ (by positivity), mul_comm (Real.exp _)] at hexp_tay
        exact hexp_tay
      rw [mul_pow] at h1
      have h2 : |t| ^ N ≤ ((Nat.factorial N : ℝ) / η ^ N) * Real.exp (η * |t|) := by
        rw [div_mul_eq_mul_div, le_div_iff₀' (pow_pos hη N)]
        exact h1
      have h3 := mul_le_mul_of_nonneg_right h2 (Real.exp_pos (-η * |t|)).le
      refine h3.trans_eq ?_
      rw [mul_assoc, ← Real.exp_add, show η * |t| + -η * |t| = 0 by ring, Real.exp_zero, mul_one]
    have hsplit : Real.exp (-(2 * η) * |t|) = Real.exp (-η * |t|) * Real.exp (-η * |t|) := by
      rw [← Real.exp_add]; congr 1; ring
    calc ‖foxHKernel m n a b ((σ : ℂ) + (t : ℂ) * Complex.I)‖
        ≤ C * |t| ^ K * Real.exp (-(2 * η) * |t|) := htail_poly σ hσ t ht
      _ ≤ C * |t| ^ N * Real.exp (-(2 * η) * |t|) := by
          gcongr
      _ = C * (|t| ^ N * Real.exp (-η * |t|)) * Real.exp (-η * |t|) := by rw [hsplit]; ring
      _ ≤ C * ((Nat.factorial N : ℝ) / η ^ N) * Real.exp (-η * |t|) := by gcongr
      _ ≤ M * Real.exp (-η * |t|) := by
          gcongr
          exact le_max_left _ _
  · have ht_mem : (σ, t) ∈ rect := ⟨hσ, abs_le.mp ht.le⟩
    have hbd0 : ‖foxHKernel m n a b ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤ M₀ :=
      (hpmax ht_mem).trans (le_max_right _ _)
    have hexp_le : Real.exp (η * |t|) ≤ Real.exp (η * T₀) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.le hη.le)
    calc ‖foxHKernel m n a b ((σ : ℂ) + (t : ℂ) * Complex.I)‖
        ≤ M₀ := hbd0
      _ = M₀ * Real.exp (η * |t|) * Real.exp (-η * |t|) := by
          rw [mul_assoc, ← Real.exp_add, show η * |t| + -η * |t| = 0 by ring,
            Real.exp_zero, mul_one]
      _ ≤ M₀ * Real.exp (η * T₀) * Real.exp (-η * |t|) := by gcongr
      _ ≤ M * Real.exp (-η * |t|) := by
          gcongr
          exact le_max_right _ _

/-! ### Vertical integrability, contour invariance, Mellin inversion, and real analyticity -/

private lemma integrable_exp_neg_mul_abs_local {η : ℝ} (hη : 0 < η) :
    Integrable (fun t : ℝ ↦ Real.exp (-η * |t|)) volume := by
  have hIoi : IntegrableOn (fun t : ℝ ↦ Real.exp (-η * |t|)) (Ioi 0) volume :=
    (integrableOn_exp_mul_Ioi (a := -η) (neg_lt_zero.mpr hη) 0).congr_fun
      (fun t ht ↦ by simp only [abs_of_pos ht]) measurableSet_Ioi
  have hIic : IntegrableOn (fun t : ℝ ↦ Real.exp (-η * |t|)) (Iic 0) volume :=
    (integrableOn_exp_mul_Iic (a := η) hη 0).congr_fun
      (fun t ht ↦ by rw [abs_of_nonpos ht, mul_neg, neg_mul, neg_neg]) measurableSet_Iic
  rw [← integrableOn_univ, ← Iic_union_Ioi (a := (0 : ℝ))]
  exact hIic.union hIoi

private lemma continuous_foxHKernel_vertical {m n : ℕ} {p q : ℕ} {a : Fin p → ℝ × ℝ}
    {b : Fin q → ℝ × ℝ} {cLo cHi c : ℝ} (hadm : IsFoxHStrip m n a b cLo cHi)
    (hc : c ∈ Set.Ioo cLo cHi) :
    Continuous (fun t : ℝ ↦ foxHKernel m n a b ((c : ℂ) + (t : ℂ) * Complex.I)) := by
  have hopen : IsOpen {s : ℂ | cLo < s.re ∧ s.re < cHi} :=
    (isOpen_lt continuous_const Complex.continuous_re).inter
      (isOpen_lt Complex.continuous_re continuous_const)
  rw [continuous_iff_continuousAt]
  intro t
  have hmem : ((c : ℂ) + (t : ℂ) * Complex.I) ∈ {s : ℂ | cLo < s.re ∧ s.re < cHi} := by
    simpa using hc
  have hcat := ((differentiableOn_foxHKernel hadm).differentiableAt
    (hopen.mem_nhds hmem)).continuousAt
  have hline : Continuous (fun y : ℝ ↦ (c : ℂ) + (y : ℂ) * Complex.I) := by fun_prop
  exact ContinuousAt.comp (g := foxHKernel m n a b) hcat (hline.continuousAt (x := t))

/-- Vertical integrability of `foxHKernel` at every abscissa `c ∈ (cLo, cHi)` on an admissible
strip. -/
theorem verticalIntegrable_foxHKernel {m n : ℕ} {p q : ℕ} {a : Fin p → ℝ × ℝ}
    {b : Fin q → ℝ × ℝ} {cLo cHi c : ℝ} (hadm : IsFoxHStrip m n a b cLo cHi)
    (hc : c ∈ Set.Ioo cLo cHi) :
    Complex.VerticalIntegrable (foxHKernel m n a b) c := by
  obtain ⟨M, _, hM⟩ := exists_exp_decay_foxHKernel hadm hc.1 hc.2
  have hη : 0 < Real.pi * foxHDelta m n a b / 4 := by
    rcases hadm with ⟨_, _, _, _, _, hΔ⟩; positivity
  refine ((integrable_exp_neg_mul_abs_local hη).const_mul M).mono'
    (continuous_foxHKernel_vertical hadm hc).aestronglyMeasurable (.of_forall fun t ↦ ?_)
  exact hM c (Set.left_mem_Icc.mpr le_rfl) t

private lemma horizontal_decay_foxHKernel {m n : ℕ} {p q : ℕ} {a : Fin p → ℝ × ℝ}
    {b : Fin q → ℝ × ℝ} {cLo cHi σ₁ σ₂ : ℝ} (hadm : IsFoxHStrip m n a b cLo cHi)
    (hσ₁ : cLo < σ₁) (hσ₂ : σ₂ < cHi) :
    ∀ ε > 0, ∃ T₀ : ℝ, ∀ t : ℝ, T₀ ≤ |t| →
      ∀ σ ∈ Set.Icc σ₁ σ₂, ‖foxHKernel m n a b ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤ ε := by
  obtain ⟨M, hM_pos, hbd⟩ := exists_exp_decay_foxHKernel hadm hσ₁ hσ₂
  have hΔ_ne : foxHDelta m n a b ≠ 0 := by
    rcases hadm with ⟨_, _, _, _, _, hΔ⟩; exact hΔ.ne'
  have hη : 0 < Real.pi * foxHDelta m n a b / 4 := by
    rcases hadm with ⟨_, _, _, _, _, hΔ⟩; positivity
  intro ε hε
  let T₀ : ℝ := max 0 (Real.log (M / ε) / (Real.pi * foxHDelta m n a b / 4))
  refine ⟨T₀, fun t ht σ hσ ↦ (hbd σ hσ t).trans ?_⟩
  have hlog : Real.log (M / ε) ≤ (Real.pi * foxHDelta m n a b / 4) * |t| := by
    calc Real.log (M / ε)
        = (Real.pi * foxHDelta m n a b / 4) *
            (Real.log (M / ε) / (Real.pi * foxHDelta m n a b / 4)) := by
            field_simp [Real.pi_ne_zero, hΔ_ne]
      _ ≤ (Real.pi * foxHDelta m n a b / 4) * |t| :=
          mul_le_mul_of_nonneg_left ((le_max_right _ _).trans ht) hη.le
  calc M * Real.exp (-(Real.pi * foxHDelta m n a b / 4) * |t|)
      ≤ M * Real.exp (-Real.log (M / ε)) := by
        gcongr; linarith
    _ = M * (ε / M) := by rw [Real.exp_neg, Real.exp_log (div_pos hM_pos hε), inv_div]
    _ = ε := mul_div_cancel₀ ε hM_pos.ne'

/-- Contour-shift invariance of `foxH` across any two abscissae in an admissible strip for `z > 0`.
-/
theorem foxH_eq_of_isFoxHStrip {m n : ℕ} {p q : ℕ} {a : Fin p → ℝ × ℝ} {b : Fin q → ℝ × ℝ}
    {cLo cHi c₁ c₂ z : ℝ} (hadm : IsFoxHStrip m n a b cLo cHi)
    (hc₁ : c₁ ∈ Set.Ioo cLo cHi) (hc₂ : c₂ ∈ Set.Ioo cLo cHi) (hz : 0 < z) :
    foxH c₁ m n a b z = foxH c₂ m n a b z := by
  rw [foxH_def, foxH_def]
  exact mellinInv_eq_of_differentiableOn_strip hc₁ hc₂ hz (differentiableOn_foxHKernel hadm)
    (verticalIntegrable_foxHKernel hadm hc₁) (verticalIntegrable_foxHKernel hadm hc₂)
    (horizontal_decay_foxHKernel hadm (lt_min hc₁.1 hc₂.1) (max_lt hc₁.2 hc₂.2))

/-- Contour-shift invariance of `foxHReal` across an admissible strip for `z > 0`. -/
theorem foxHReal_eq_of_isFoxHStrip {m n : ℕ} {p q : ℕ} {a : Fin p → ℝ × ℝ} {b : Fin q → ℝ × ℝ}
    {cLo cHi c₁ c₂ z : ℝ} (hadm : IsFoxHStrip m n a b cLo cHi)
    (hc₁ : c₁ ∈ Set.Ioo cLo cHi) (hc₂ : c₂ ∈ Set.Ioo cLo cHi) (hz : 0 < z) :
    foxHReal c₁ m n a b z = foxHReal c₂ m n a b z :=
  congrArg Complex.re (foxH_eq_of_isFoxHStrip hadm hc₁ hc₂ hz)

/-- Forward-of-inverse Mellin transform of `foxH`: inside an admissible strip `cLo < s.re < cHi`,
`HasMellin (foxH c m n a b) s (foxHKernel m n a b s)`. -/
theorem hasMellin_foxH_of_isFoxHStrip {m n : ℕ} {p q : ℕ} {a : Fin p → ℝ × ℝ}
    {b : Fin q → ℝ × ℝ} {cLo cHi c : ℝ} {s : ℂ} (hadm : IsFoxHStrip m n a b cLo cHi)
    (hc : c ∈ Set.Ioo cLo cHi) (hs₁ : cLo < s.re) (hs₂ : s.re < cHi) :
    HasMellin (foxH c m n a b) s (foxHKernel m n a b s) := by
  rw [show foxH c m n a b = mellinInv c (foxHKernel m n a b) from funext (foxH_def c m n a b)]
  exact hasMellin_mellinInv_of_strip hc hs₁ hs₂ (differentiableOn_foxHKernel hadm)
    (fun _ hσ ↦ verticalIntegrable_foxHKernel hadm hσ)
    (fun _ _ hσ₁ hσ₂ ↦ horizontal_decay_foxHKernel hadm hσ₁ hσ₂)

/-- For `z > 0`, `foxH c m n a b z` has zero imaginary part (real-valuedness on `(0, ∞)`). -/
theorem foxH_im_eq_zero (c : ℝ) (m n : ℕ) {p q : ℕ} (a : Fin p → ℝ × ℝ) (b : Fin q → ℝ × ℝ)
    {z : ℝ} (hz : 0 < z) : (foxH c m n a b z).im = 0 := by
  have hconj_eq : conj (foxH c m n a b z) = foxH c m n a b z := by
    rw [foxH_def, _root_.mellinInv, one_div, Complex.real_smul, map_mul, Complex.conj_ofReal]
    congr 1
    rw [← integral_conj, ← integral_neg_eq_self]
    refine integral_congr_ae (.of_forall fun t ↦ ?_)
    dsimp only
    rw [smul_eq_mul, smul_eq_mul, map_mul]
    have harg : (z : ℂ).arg ≠ Real.pi := by
      rw [Complex.arg_ofReal_of_nonneg hz.le]; exact Real.pi_pos.ne
    have hcp := (Complex.cpow_conj (z : ℂ) (-((c : ℂ) + ((-t : ℝ) : ℂ) * Complex.I)) harg).symm
    rw [Complex.conj_ofReal] at hcp
    rw [hcp, ← foxHKernel_conj]
    simp only [map_neg, map_add, map_mul, Complex.conj_ofReal, Complex.conj_I, Complex.ofReal_neg]
    congr 2 <;> ring
  exact Complex.conj_eq_iff_im.mp hconj_eq

/-- Casting `foxHReal c m n a b z` to `ℂ` recovers `foxH c m n a b z` for every `z > 0`. -/
theorem ofReal_foxHReal (c : ℝ) (m n : ℕ) {p q : ℕ} (a : Fin p → ℝ × ℝ) (b : Fin q → ℝ × ℝ)
    {z : ℝ} (hz : 0 < z) : (foxHReal c m n a b z : ℂ) = foxH c m n a b z :=
  Complex.ext rfl (foxH_im_eq_zero c m n a b hz).symm

/-- Real-valued Mellin transform of `foxHReal` across an admissible strip `cLo < s.re < cHi`. -/
theorem hasMellin_foxHReal_of_isFoxHStrip {m n : ℕ} {p q : ℕ} {a : Fin p → ℝ × ℝ}
    {b : Fin q → ℝ × ℝ} {cLo cHi c : ℝ} {s : ℂ} (hadm : IsFoxHStrip m n a b cLo cHi)
    (hc : c ∈ Set.Ioo cLo cHi) (hs₁ : cLo < s.re) (hs₂ : s.re < cHi) :
    HasMellin (fun z : ℝ ↦ (foxHReal c m n a b z : ℂ)) s (foxHKernel m n a b s) := by
  have hm := hasMellin_foxH_of_isFoxHStrip hadm hc hs₁ hs₂
  refine ⟨hm.1.congr_fun (fun z hz ↦ ?_) measurableSet_Ioi, ?_⟩
  · dsimp only
    rw [ofReal_foxHReal c m n a b hz]
  · rw [← hm.2]
    refine setIntegral_congr_fun measurableSet_Ioi fun z hz ↦ ?_
    dsimp only
    rw [ofReal_foxHReal c m n a b hz]

/-- Continuity of `foxHReal` on `(0, ∞)` when `c ∈ (cLo, cHi)` on an admissible strip. -/
theorem continuousOn_foxHReal {m n : ℕ} {p q : ℕ} {a : Fin p → ℝ × ℝ} {b : Fin q → ℝ × ℝ}
    {cLo cHi c : ℝ} (hadm : IsFoxHStrip m n a b cLo cHi) (hc : c ∈ Set.Ioo cLo cHi) :
    ContinuousOn (foxHReal c m n a b) (Ioi 0) := by
  rw [show foxHReal c m n a b = fun z ↦ (mellinInv c (foxHKernel m n a b) z).re from
    funext fun z ↦ by rw [foxHReal_def, foxH_def]]
  exact Complex.continuous_re.comp_continuousOn
    (continuousOn_mellinInv (verticalIntegrable_foxHKernel hadm hc))

/-- Real analyticity of `foxHReal` on `(0, ∞)` when `c ∈ (cLo, cHi)` on an admissible strip. -/
theorem analyticOnNhd_foxHReal {m n : ℕ} {p q : ℕ} {a : Fin p → ℝ × ℝ} {b : Fin q → ℝ × ℝ}
    {cLo cHi c : ℝ} (hadm : IsFoxHStrip m n a b cLo cHi) (hc : c ∈ Set.Ioo cLo cHi) :
    AnalyticOnNhd ℝ (foxHReal c m n a b) (Ioi 0) := by
  have hη : 0 < Real.pi * foxHDelta m n a b / 4 := by
    rcases hadm with ⟨_, _, _, _, _, hΔ⟩; positivity
  obtain ⟨M, _, hM⟩ := exists_exp_decay_foxHKernel hadm hc.1 hc.2
  have hC : AnalyticOnNhd ℝ (foxH c m n a b) (Ioi 0) := by
    rw [show foxH c m n a b = mellinInv c (foxHKernel m n a b) from funext (foxH_def c m n a b)]
    exact analyticOnNhd_real_mellinInv_of_exp_decay hη
      (continuous_foxHKernel_vertical hadm hc).aestronglyMeasurable
      fun t ↦ hM c (Set.left_mem_Icc.mpr le_rfl) t
  intro x hx
  exact Complex.reCLM.analyticAt _ |>.comp (hC x hx)

/-! ### Admissibility and kernel formulas for `H^{2,0}_{0,2}`, `H^{3,0}_{1,3}`, `H^{3,2}_{3,3}` -/

/-- Explicit evaluation of the `H^{2,0}_{0,2}` kernel appearing in single-link composite GG/GG
densities. -/
theorem foxHKernel_two_zero (a₁ B₁ a₂ B₂ : ℝ) (s : ℂ) :
    foxHKernel 2 0 ![] ![(a₁, B₁), (a₂, B₂)] s =
      Complex.Gamma ((a₁ : ℂ) + (B₁ : ℂ) * s) * Complex.Gamma ((a₂ : ℂ) + (B₂ : ℂ) * s) := by
  rw [foxHKernel_def]
  have hf₁ : Finset.univ.filter (fun j : Fin 2 ↦ (j : ℕ) < 2) = Finset.univ := by
    ext j; fin_cases j <;> simp
  have hf₂ : Finset.univ.filter (fun j : Fin 0 ↦ (j : ℕ) < 0) = ∅ := by ext j; exact j.elim0
  have hf₃ : Finset.univ.filter (fun j : Fin 2 ↦ 2 ≤ (j : ℕ)) = ∅ := by
    ext j; simp [not_le.mpr j.isLt]
  have hf₄ : Finset.univ.filter (fun j : Fin 0 ↦ 0 ≤ (j : ℕ)) = ∅ := by ext j; exact j.elim0
  rw [hf₁, hf₂, hf₃, hf₄, Fin.prod_univ_two]
  simp

/-- Strip admissibility for the `H^{2,0}_{0,2}` kernel when `B₁, B₂ > 0` and
`max (-a₁ / B₁) (-a₂ / B₂) < cLo < cHi`. -/
theorem isFoxHStrip_two_zero {a₁ B₁ a₂ B₂ cLo cHi : ℝ} (hB₁ : 0 < B₁) (hB₂ : 0 < B₂)
    (hc₁ : 0 < a₁ + B₁ * cLo) (hc₂ : 0 < a₂ + B₂ * cLo) (hc : cLo < cHi) :
    IsFoxHStrip 2 0 ![] ![(a₁, B₁), (a₂, B₂)] cLo cHi := by
  rw [isFoxHStrip_iff]
  refine ⟨fun j ↦ j.elim0, fun j ↦ ?_, hc, fun j _ ↦ ?_, fun j ↦ j.elim0, ?_⟩
  · fin_cases j <;> simpa
  · fin_cases j <;> simpa
  · rw [foxHDelta_def]
    have hf₁ : Finset.univ.filter (fun j : Fin 2 ↦ (j : ℕ) < 2) = Finset.univ := by
      ext j; fin_cases j <;> simp
    have hf₃ : Finset.univ.filter (fun j : Fin 2 ↦ 2 ≤ (j : ℕ)) = ∅ := by
      ext j; simp [not_le.mpr j.isLt]
    rw [hf₁, hf₃]
    simp [add_pos hB₁ hB₂]

/-- Explicit evaluation of the `H^{3,0}_{1,3}` kernel appearing in the composite GG/GG survival
function. -/
theorem foxHKernel_three_zero (b₁ B₁ b₂ B₂ : ℝ) (s : ℂ) :
    foxHKernel 3 0 ![(1, 1)] ![(b₁, B₁), (b₂, B₂), (0, 1)] s =
      Complex.Gamma ((b₁ : ℂ) + (B₁ : ℂ) * s) * Complex.Gamma ((b₂ : ℂ) + (B₂ : ℂ) * s) *
        (Complex.Gamma s / Complex.Gamma (1 + s)) := by
  rw [foxHKernel_def]
  have hf₁ : Finset.univ.filter (fun j : Fin 3 ↦ (j : ℕ) < 3) = Finset.univ := by
    ext j; fin_cases j <;> simp
  have hf₂ : Finset.univ.filter (fun j : Fin 1 ↦ (j : ℕ) < 0) = ∅ := by
    ext j; simp
  have hf₃ : Finset.univ.filter (fun j : Fin 3 ↦ 3 ≤ (j : ℕ)) = ∅ := by
    ext j; simp [not_le.mpr j.isLt]
  have hf₄ : Finset.univ.filter (fun j : Fin 1 ↦ 0 ≤ (j : ℕ)) = Finset.univ := by
    ext j; simp
  rw [hf₁, hf₂, hf₃, hf₄, Fin.prod_univ_three, Fin.prod_univ_one]
  simp [div_eq_mul_inv, mul_assoc]

/-- Strip admissibility for the `H^{3,0}_{1,3}` survival kernel on any `(cLo, cHi)` with
`0 < cLo < cHi` and `b₁, b₂, B₁, B₂ > 0`. -/
theorem isFoxHStrip_three_zero {b₁ B₁ b₂ B₂ cLo cHi : ℝ} (hb₁ : 0 < b₁) (hB₁ : 0 < B₁)
    (hb₂ : 0 < b₂) (hB₂ : 0 < B₂) (hcLo : 0 < cLo) (hc : cLo < cHi) :
    IsFoxHStrip 3 0 ![(1, 1)] ![(b₁, B₁), (b₂, B₂), (0, 1)] cLo cHi := by
  rw [isFoxHStrip_iff]
  refine ⟨fun j ↦ ?_, fun j ↦ ?_, hc, fun j _ ↦ ?_, fun j hj ↦ ?_, ?_⟩
  · fin_cases j; simp
  · fin_cases j <;> simp [hB₁, hB₂]
  · fin_cases j
    · simpa using add_pos hb₁ (mul_pos hB₁ hcLo)
    · simpa using add_pos hb₂ (mul_pos hB₂ hcLo)
    · simpa using hcLo
  · exact absurd hj (by simp)
  · rw [foxHDelta_def]
    have hf₁ : Finset.univ.filter (fun j : Fin 3 ↦ (j : ℕ) < 3) = Finset.univ := by
      ext j; fin_cases j <;> simp
    have hf₂ : Finset.univ.filter (fun j : Fin 1 ↦ (j : ℕ) < 0) = ∅ := by
      ext j; simp
    have hf₃ : Finset.univ.filter (fun j : Fin 3 ↦ 3 ≤ (j : ℕ)) = ∅ := by
      ext j; simp [not_le.mpr j.isLt]
    have hf₄ : Finset.univ.filter (fun j : Fin 1 ↦ 0 ≤ (j : ℕ)) = Finset.univ := by
      ext j; simp
    rw [hf₁, hf₂, hf₃, hf₄, Fin.sum_univ_three, Fin.sum_univ_one]
    simp only [Finset.sum_empty, add_zero, sub_zero, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
    linarith

/-- Explicit evaluation of the `H^{3,2}_{3,3}` kernel appearing in the closed-form zero-rate
secrecy probability `Q_{ij}`. -/
theorem foxHKernel_three_two (mE κE sE βE mB κB sB βB : ℝ) (q : ℂ) :
    foxHKernel 3 2 ![(1 - mE, κE⁻¹), (1 - sE, βE⁻¹), (1, 1)]
      ![(mB, κB⁻¹), (sB, βB⁻¹), (0, 1)] q =
      (Complex.Gamma ((mB : ℂ) + (κB⁻¹ : ℝ) * q) *
          Complex.Gamma ((sB : ℂ) + (βB⁻¹ : ℝ) * q) * (Complex.Gamma q / Complex.Gamma (1 + q))) *
        (Complex.Gamma ((mE : ℂ) - (κE⁻¹ : ℝ) * q) *
          Complex.Gamma ((sE : ℂ) - (βE⁻¹ : ℝ) * q)) := by
  rw [foxHKernel_def]
  have hf₁ : Finset.univ.filter (fun j : Fin 3 ↦ (j : ℕ) < 3) = Finset.univ := by
    ext j; fin_cases j <;> simp
  have hf₂ : Finset.univ.filter (fun j : Fin 3 ↦ (j : ℕ) < 2) = {0, 1} := by
    ext j; fin_cases j <;> simp
  have hf₃ : Finset.univ.filter (fun j : Fin 3 ↦ 3 ≤ (j : ℕ)) = ∅ := by
    ext j; simp [not_le.mpr j.isLt]
  have hf₄ : Finset.univ.filter (fun j : Fin 3 ↦ 2 ≤ (j : ℕ)) = {2} := by
    ext j; fin_cases j <;> simp
  rw [hf₁, hf₂, hf₃, hf₄, Fin.prod_univ_three]
  have hprod₂ : (∏ j ∈ ({0, 1} : Finset (Fin 3)),
      Complex.Gamma (1 - ((![(1 - mE, κE⁻¹), (1 - sE, βE⁻¹), (1, 1)] j).1 : ℂ) -
        ((![(1 - mE, κE⁻¹), (1 - sE, βE⁻¹), (1, 1)] j).2 : ℂ) * q)) =
      Complex.Gamma ((mE : ℂ) - (κE⁻¹ : ℝ) * q) *
        Complex.Gamma ((sE : ℂ) - (βE⁻¹ : ℝ) * q) := by
    rw [Finset.prod_pair (by decide)]
    simp
  rw [hprod₂, Finset.prod_singleton, Finset.prod_empty]
  simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.tail_cons, Matrix.head_cons, Complex.ofReal_zero, zero_add,
    Complex.ofReal_one, one_mul, mul_one]
  ring

/-- Strip admissibility for the `H^{3,2}_{3,3}` kernel on
`(cLo, cHi) ⊆ (0, min (κE * mE) (βE * sE))`. -/
theorem isFoxHStrip_three_two {mE κE sE βE mB κB sB βB cLo cHi : ℝ}
    (hκE : 0 < κE) (hβE : 0 < βE)
    (hmB : 0 < mB) (hκB : 0 < κB) (hsB : 0 < sB) (hβB : 0 < βB)
    (hcLo : 0 < cLo) (hc : cLo < cHi) (hcHi₁ : cHi < κE * mE) (hcHi₂ : cHi < βE * sE) :
    IsFoxHStrip 3 2 ![(1 - mE, κE⁻¹), (1 - sE, βE⁻¹), (1, 1)]
      ![(mB, κB⁻¹), (sB, βB⁻¹), (0, 1)] cLo cHi := by
  rw [isFoxHStrip_iff]
  refine ⟨fun j ↦ ?_, fun j ↦ ?_, hc, fun j _ ↦ ?_, fun j hj ↦ ?_, ?_⟩
  · fin_cases j <;> simp [hκE, hβE]
  · fin_cases j <;> simp [hκB, hβB]
  · fin_cases j
    · simpa using add_pos hmB (mul_pos (inv_pos.mpr hκB) hcLo)
    · simpa using add_pos hsB (mul_pos (inv_pos.mpr hβB) hcLo)
    · simpa using hcLo
  · fin_cases j
    · change 0 < 1 - (1 - mE) - κE⁻¹ * cHi
      have hdiv : cHi / κE < mE := (div_lt_iff₀ hκE).mpr (by linarith)
      linarith [show κE⁻¹ * cHi = cHi / κE from inv_mul_eq_div κE cHi]
    · change 0 < 1 - (1 - sE) - βE⁻¹ * cHi
      have hdiv : cHi / βE < sE := (div_lt_iff₀ hβE).mpr (by linarith)
      linarith [show βE⁻¹ * cHi = cHi / βE from inv_mul_eq_div βE cHi]
    · exact absurd hj (by simp)
  · rw [foxHDelta_def]
    have hf₁ : Finset.univ.filter (fun j : Fin 3 ↦ (j : ℕ) < 3) = Finset.univ := by
      ext j; fin_cases j <;> simp
    have hf₂ : Finset.univ.filter (fun j : Fin 3 ↦ (j : ℕ) < 2) = {0, 1} := by
      ext j; fin_cases j <;> simp
    have hf₃ : Finset.univ.filter (fun j : Fin 3 ↦ 3 ≤ (j : ℕ)) = ∅ := by
      ext j; simp [not_le.mpr j.isLt]
    have hf₄ : Finset.univ.filter (fun j : Fin 3 ↦ 2 ≤ (j : ℕ)) = {2} := by
      ext j; fin_cases j <;> simp
    rw [hf₁, hf₂, hf₃, hf₄, Fin.sum_univ_three, Finset.sum_pair (by decide),
      Finset.sum_singleton, Finset.sum_empty]
    simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons]
    have h1 : 0 < κB⁻¹ := inv_pos.mpr hκB
    have h2 : 0 < βB⁻¹ := inv_pos.mpr hβB
    have h3 : 0 < κE⁻¹ := inv_pos.mpr hκE
    have h4 : 0 < βE⁻¹ := inv_pos.mpr hβE
    linarith

end Papers.arxiv_2608_29414
