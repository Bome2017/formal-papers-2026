module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Omid Khosravi and Mehdi Tatari,
   "Characteristic-Based Physics-Informed Neural Networks for Advection Equations with a Focus
   on Discontinuous Solutions", arXiv:2601.20978v2, https://arxiv.org/abs/2601.20978v2. Original
   paper copyright (c) 2026 the authors, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (Section 5,
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_20978.AdvectionProblem
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Characteristic-Based Loss Functions and Characteristic Sampling

Formalizes Section 2 (`\label{sec:char_loss}`, lines 101--169) and Section 3.1
(`\label{sec:adaptive_sampling}`, lines 175--192) of Khosravi & Tatari (`arXiv:2601.20978v2`,
`PINNs_en.tex`) using standard Lean axioms.
-/

public section
noncomputable section
namespace Papers.arxiv_2601_20978
open Set
open scoped Topology

/-! ### 1. Elementary Derivative-Bound Lemmas -/
section QuadratureLemmas
private lemma nonneg_of_hasDerivAt_nonneg {φ φ' : ℝ → ℝ} {b : ℝ} (hb : 0 ≤ b) (h0 : 0 ≤ φ 0)
    (hd : ∀ s ∈ Icc 0 b, HasDerivAt φ (φ' s) s) (hnn : ∀ s ∈ Icc 0 b, 0 ≤ φ' s) :
    ∀ s ∈ Icc 0 b, 0 ≤ φ s :=
  have hm : MonotoneOn φ (Icc 0 b) := monotoneOn_of_deriv_nonneg (convex_Icc 0 b)
    (fun s hs ↦ (hd s hs).continuousAt.continuousWithinAt)
    (fun s hs ↦ (hd s (interior_subset hs)).differentiableAt.differentiableWithinAt)
    fun s hs ↦ by rw [(hd s (interior_subset hs)).deriv]; exact hnn s (interior_subset hs)
  fun s hs ↦ h0.trans (hm ⟨le_rfl, hb⟩ hs hs.1)
private lemma le_div_pow_of_deriv_le {φ φ' : ℝ → ℝ} {b C : ℝ} (k : ℕ) (hb : 0 ≤ b)
    (h0 : φ 0 ≤ 0) (hd : ∀ s ∈ Icc 0 b, HasDerivAt φ (φ' s) s)
    (hbd : ∀ s ∈ Icc 0 b, φ' s ≤ C * s ^ k) :
    ∀ s ∈ Icc 0 b, φ s ≤ C / ((k : ℝ) + 1) * s ^ (k + 1) := fun s hs ↦ by
  linarith [nonneg_of_hasDerivAt_nonneg (φ := fun τ ↦ C / ((k : ℝ) + 1) * τ ^ (k + 1) - φ τ)
    (φ' := fun τ ↦ C * τ ^ k - φ' τ) hb
    (by rw [zero_pow (Nat.succ_ne_zero k), mul_zero, zero_sub]; exact neg_nonneg.mpr h0)
    (fun τ hτ ↦ (((hasDerivAt_pow (k + 1) τ).const_mul (C / ((k : ℝ) + 1))).sub
      (hd τ hτ)).congr_deriv (by
      push_cast; have : (k : ℝ) + 1 ≠ 0 := by { positivity }; field_simp))
    (fun τ hτ ↦ sub_nonneg.mpr (hbd τ hτ)) s hs]
private lemma abs_le_div_pow {φ φ' : ℝ → ℝ} {b C : ℝ} (k : ℕ) (hb : 0 ≤ b) (h0 : φ 0 = 0)
    (hd : ∀ s ∈ Icc 0 b, HasDerivAt φ (φ' s) s) (hbd : ∀ s ∈ Icc 0 b, |φ' s| ≤ C * s ^ k) :
    ∀ s ∈ Icc 0 b, |φ s| ≤ C / ((k : ℝ) + 1) * s ^ (k + 1) := fun s hs ↦ by
  have hup := le_div_pow_of_deriv_le (φ := φ) (φ' := φ') (C := C) k hb h0.le hd
    (fun τ hτ ↦ (le_abs_self _).trans (hbd τ hτ)) s hs
  have hlo := le_div_pow_of_deriv_le (φ := fun τ ↦ -φ τ) (φ' := fun τ ↦ -φ' τ) (C := C) k hb
    (by linarith) (fun τ hτ ↦ (hd τ hτ).neg)
    (fun τ hτ ↦ by linarith [(neg_le_abs (φ' τ)).trans (hbd τ hτ)]) s hs
  exact abs_le.mpr ⟨by linarith [show (-φ) s = -φ s from rfl], hup⟩
private lemma mean_sq_le_of_pointwise {ι : Type*} [Fintype ι] {r : ι → ℝ} {B : ℝ}
    (hr : ∀ i, |r i| ≤ B) : (∑ i : ι, |r i| ^ 2) / (Fintype.card ι : ℝ) ≤ B ^ 2 := by
  by_cases hι : IsEmpty ι
  · rw [Fintype.card_eq_zero, Nat.cast_zero, div_zero]; exact sq_nonneg B
  · rw [not_isEmpty_iff] at hι
    have hc : (0 : ℝ) < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
    have hsum : (∑ i : ι, |r i| ^ 2) ≤ (Fintype.card ι : ℝ) * B ^ 2 :=
      (Finset.sum_le_sum fun i _ ↦ pow_le_pow_left₀ (abs_nonneg _) (hr i) 2).trans_eq (by simp)
    exact (div_le_div_of_nonneg_right hsum hc.le).trans_eq (by field_simp [hc.ne'])
/-- First-order forward-difference bound for a `C^2` function on `[0, h]`. -/
theorem forwardDiff_sub_deriv_le {η η' η'' : ℝ → ℝ} {h M₂ : ℝ} (hh : 0 < h)
    (hη1 : ∀ s ∈ Icc 0 h, HasDerivAt η (η' s) s) (hη2 : ∀ s ∈ Icc 0 h, HasDerivAt η' (η'' s) s)
    (hM2 : ∀ s ∈ Icc 0 h, |η'' s| ≤ M₂) : |(η h - η 0) / h - η' 0| ≤ (M₂ / 2) * h := by
  have h1 := abs_le_div_pow (φ := fun s ↦ η' s - η' 0) (φ' := η'') (C := M₂) 0 hh.le
    (sub_self _) (fun s hs ↦ ((hη2 s hs).sub_const _).congr_deriv (by ring))
    fun s hs ↦ (hM2 s hs).trans_eq (by ring)
  have h2 := abs_le_div_pow (φ := fun s ↦ η s - η 0 - s * η' 0) (φ' := fun s ↦ η' s - η' 0)
    (C := M₂) 1 hh.le (by ring) (fun s hs ↦ (((hη1 s hs).sub_const _).sub
      ((hasDerivAt_id s).mul_const _)).congr_deriv (by ring))
    (fun s hs ↦ (h1 s hs).trans_eq (by norm_num)) h (right_mem_Icc.mpr hh.le)
  rw [show (η h - η 0) / h - η' 0 = (η h - η 0 - h * η' 0) / h by field_simp [hh.ne'], abs_div,
    abs_of_pos hh]
  exact (div_le_div_of_nonneg_right h2 hh.le).trans_eq (by norm_num; field_simp [hh.ne'])
/-- Midpoint quadrature error bound on `[t, t + h]`. -/
theorem midpoint_avg_sub_deriv_le {g g' g'' g''' : ℝ → ℝ} {t h M₃ : ℝ} (hh : 0 < h)
    (hg1 : ∀ s ∈ Icc t (t + h), HasDerivAt g (g' s) s)
    (hg2 : ∀ s ∈ Icc t (t + h), HasDerivAt g' (g'' s) s)
    (hg3 : ∀ s ∈ Icc t (t + h), HasDerivAt g'' (g''' s) s)
    (hM3 : ∀ s ∈ Icc t (t + h), |g''' s| ≤ M₃) :
    |(g (t + h) - g t) / h - g' (t + h / 2)| ≤ (M₃ / 24) * h ^ 2 := by
  let m : ℝ := t + h / 2; have hm : 0 ≤ h / 2 := by linarith
  have hma {r} (hr : r ∈ Icc 0 (h / 2)) : m + r ∈ Icc t (t + h) :=
    ⟨by dsimp [m]; linarith [hr.1, hh], by dsimp [m]; linarith [hr.2]⟩
  have hms {r} (hr : r ∈ Icc 0 (h / 2)) : m - r ∈ Icc t (t + h) :=
    ⟨by dsimp [m]; linarith [hr.2], by dsimp [m]; linarith [hr.1, hh]⟩
  have ha (r : ℝ) : HasDerivAt (fun τ ↦ m + τ) 1 r := (hasDerivAt_id r).const_add m
  have hs (r : ℝ) : HasDerivAt (fun τ ↦ m - τ) (-1) r := (hasDerivAt_id r).const_sub m
  have h1 := abs_le_div_pow (φ := fun r ↦ g'' (m + r) - g'' (m - r))
    (φ' := fun r ↦ g''' (m + r) + g''' (m - r)) (C := 2 * M₃) 0 hm
    (by simp only [add_zero, sub_zero, sub_self])
    (fun r hr ↦ (((hg3 _ (hma hr)).comp r (ha r)).sub
      ((hg3 _ (hms hr)).comp r (hs r))).congr_deriv (by ring))
    (fun r hr ↦ ((abs_add_le _ _).trans (add_le_add (hM3 _ (hma hr))
      (hM3 _ (hms hr)))).trans_eq (by ring))
  have h2 := abs_le_div_pow (φ := fun r ↦ g' (m + r) + g' (m - r) - 2 * g' m)
    (φ' := fun r ↦ g'' (m + r) - g'' (m - r)) (C := 2 * M₃) 1 hm (by simp; ring)
    (fun r hr ↦ ((((hg2 _ (hma hr)).comp r (ha r)).add
      ((hg2 _ (hms hr)).comp r (hs r))).sub_const _).congr_deriv (by ring))
    fun r hr ↦ (h1 r hr).trans_eq (by norm_num)
  have h3 := abs_le_div_pow (φ := fun r ↦ g (m + r) - g (m - r) - 2 * r * g' m)
    (φ' := fun r ↦ g' (m + r) + g' (m - r) - 2 * g' m) (C := M₃) 2 hm (by simp)
    (fun r hr ↦ ((((hg1 _ (hma hr)).comp r (ha r)).sub ((hg1 _ (hms hr)).comp r (hs r))).sub
      (((hasDerivAt_id r).const_mul 2).mul_const _)).congr_deriv (by ring))
    (fun r hr ↦ (h2 r hr).trans_eq (by norm_num)) (h / 2) (right_mem_Icc.mpr hm)
  rw [show g (m + h / 2) - g (m - h / 2) - 2 * (h / 2) * g' m = g (t + h) - g t - h * g' m by
    dsimp [m]; rw [show t + h / 2 + h / 2 = t + h by ring,
      show t + h / 2 - h / 2 = t by ring]; ring] at h3
  rw [show (g (t + h) - g t) / h - g' (t + h / 2) = (g (t + h) - g t - h * g' m) / h by
    dsimp [m]; field_simp [hh.ne'], abs_div, abs_of_pos hh]
  exact (div_le_div_of_nonneg_right h3 hh.le).trans_eq (by norm_num; field_simp [hh.ne']; ring)
end QuadratureLemmas

/-! ### 2. Linear Characteristic-Based PDE Loss (Section 2.1) -/
section LinearCharacteristicLoss
section Definitions
variable {d : ℕ} (f : (Fin d → ℝ) → ℝ → ℝ) (h : ℝ) (u : (Fin d → ℝ) × ℝ → ℝ)
  (x xTilde xBar : Fin d → ℝ) (t : ℝ)
/-- Linear characteristic residual (`\label{eq:char_relation}`, line 121). -/
def linearCharResidual : ℝ := (u (xTilde, t + h) - u (x, t)) / h - f xBar (t + h / 2)
theorem linearCharResidual_def : linearCharResidual f h u = fun x xTilde xBar t ↦
    (u (xTilde, t + h) - u (x, t)) / h - f xBar (t + h / 2) := by ext; rw [linearCharResidual]
@[simp, grind =] theorem linearCharResidual_apply : linearCharResidual f h u x xTilde xBar t =
    (u (xTilde, t + h) - u (x, t)) / h - f xBar (t + h / 2) := by rw [linearCharResidual]
/-- Linear characteristic-based PDE loss (`\label{eq:char_loss}`, lines 127--135). -/
def linearCharPDELoss {ι : Type*} [Fintype ι] (pts : ι → (Fin d → ℝ) × ℝ)
    (feet midpts : ι → Fin d → ℝ) (u : (Fin d → ℝ) × ℝ → ℝ) : ℝ :=
  (∑ i : ι, |linearCharResidual f h u (pts i).1 (feet i) (midpts i) (pts i).2| ^ 2) /
    (Fintype.card ι : ℝ)
theorem linearCharPDELoss_def {ι : Type*} [Fintype ι] (pts : ι → (Fin d → ℝ) × ℝ)
    (feet midpts : ι → Fin d → ℝ) (u : (Fin d → ℝ) × ℝ → ℝ) : linearCharPDELoss f h pts feet
    midpts u = (∑ i : ι, |linearCharResidual f h u (pts i).1 (feet i) (midpts i)
    (pts i).2| ^ 2) / (Fintype.card ι : ℝ) := by rw [linearCharPDELoss]
end Definitions
section LossAPI
variable {d : ℕ} {ι : Type*} [Fintype ι] (f : (Fin d → ℝ) → ℝ → ℝ) (h : ℝ)
  (pts : ι → (Fin d → ℝ) × ℝ) (feet midpts : ι → Fin d → ℝ) (u : (Fin d → ℝ) × ℝ → ℝ)
theorem linearCharPDELoss_nonneg : 0 ≤ linearCharPDELoss f h pts feet midpts u := by
  rw [linearCharPDELoss_def]; positivity
theorem linearCharPDELoss_eq_zero_of_isEmpty [IsEmpty ι] : linearCharPDELoss f h pts feet
    midpts u = 0 := by rw [linearCharPDELoss_def, Fintype.card_eq_zero, Nat.cast_zero, div_zero]
theorem linearCharPDELoss_eq_zero_iff [Nonempty ι] : linearCharPDELoss f h pts feet midpts u = 0 ↔
    ∀ i, linearCharResidual f h u (pts i).1 (feet i) (midpts i) (pts i).2 = 0 := by
  rw [linearCharPDELoss_def, div_eq_zero_iff, or_iff_left (Nat.cast_ne_zero.mpr
    Fintype.card_ne_zero), Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _]; simp
theorem isMinOn_linearCharPDELoss_of_exact {u : (Fin d → ℝ) × ℝ → ℝ}
    (hex : ∀ i, linearCharResidual f h u (pts i).1 (feet i) (midpts i) (pts i).2 = 0) :
    IsMinOn (linearCharPDELoss f h pts feet midpts) Set.univ u := fun v _ ↦ by
  refine (linearCharPDELoss_nonneg f h pts feet midpts v).trans_eq' ?_
  rw [linearCharPDELoss_def, Finset.sum_eq_zero (fun i _ ↦ by rw [hex i]; norm_num), zero_div]
end LossAPI
/-- Residual decomposition along an exact characteristic curve `x`. -/
theorem linearCharResidual_error_le {d : ℕ} {a : (Fin d → ℝ) → ℝ → Fin d → ℝ}
    {f : (Fin d → ℝ) → ℝ → ℝ} {S : Set ((Fin d → ℝ) × ℝ)} {u : (Fin d → ℝ) × ℝ → ℝ}
    {x : ℝ → Fin d → ℝ} {x₀ xTilde xBar : Fin d → ℝ} {t h M₃ : ℝ} {f₁ f₂ : ℝ → ℝ} (hh : 0 < h)
    (hu_sol : IsClassicalAdvectionSolutionDim (fun y s _ ↦ a y s) f S u) (hx_init : x t = x₀)
    (hx_mem : ∀ s ∈ Icc t (t + h), (x s, s) ∈ S)
    (hx_deriv : ∀ s ∈ Icc t (t + h), HasDerivAt x (a (x s) s) s)
    (hf1 : ∀ s ∈ Icc t (t + h), HasDerivAt (fun τ ↦ f (x τ) τ) (f₁ s) s)
    (hf2 : ∀ s ∈ Icc t (t + h), HasDerivAt f₁ (f₂ s) s) (hM3 : ∀ s ∈ Icc t (t + h), |f₂ s| ≤ M₃) :
    |linearCharResidual f h u x₀ xTilde xBar t| ≤ |u (xTilde, t + h) - u (x (t + h), t + h)| / h +
      (M₃ / 24) * h ^ 2 + |f xBar (t + h / 2) - f (x (t + h / 2)) (t + h / 2)| := by
  rw [isClassicalAdvectionSolutionDim_def] at hu_sol
  have hmid := midpoint_avg_sub_deriv_le hh (fun s hs ↦ hasDerivAt_along_characteristicDim
    (hu_sol (x s, s) (hx_mem s hs)).1 (hx_deriv s hs) (hu_sol (x s, s) (hx_mem s hs)).2)
    hf1 hf2 hM3
  rw [show linearCharResidual f h u x₀ xTilde xBar t = (u (xTilde, t + h) -
    u (x (t + h), t + h)) / h + ((u (x (t + h), t + h) - u (x t, t)) / h -
    f (x (t + h / 2)) (t + h / 2)) + (f (x (t + h / 2)) (t + h / 2) - f xBar (t + h / 2)) by
      rw [linearCharResidual_apply, hx_init]; ring]
  refine (abs_add_le _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans ?_)
  rw [abs_div, abs_of_pos hh, abs_sub_comm (f (x (t + h / 2)) (t + h / 2))]; linarith
/-- **Second-order consistency of linear characteristic residual (line 123)**. -/
theorem linearCharResidual_error_le_sq {d : ℕ} {a : (Fin d → ℝ) → ℝ → Fin d → ℝ}
    {f : (Fin d → ℝ) → ℝ → ℝ} {S : Set ((Fin d → ℝ) × ℝ)} {u : (Fin d → ℝ) × ℝ → ℝ}
    {x : ℝ → Fin d → ℝ} {x₀ xTilde xBar : Fin d → ℝ} {t h L_u L_f M₃ C₁ C₂ : ℝ} {f₁ f₂ : ℝ → ℝ}
    (hh : 0 < h) (hLu : 0 ≤ L_u) (hLf : 0 ≤ L_f)
    (hu_sol : IsClassicalAdvectionSolutionDim (fun y s _ ↦ a y s) f S u) (hx_init : x t = x₀)
    (hx_mem : ∀ s ∈ Icc t (t + h), (x s, s) ∈ S)
    (hx_deriv : ∀ s ∈ Icc t (t + h), HasDerivAt x (a (x s) s) s)
    (hf1 : ∀ s ∈ Icc t (t + h), HasDerivAt (fun τ ↦ f (x τ) τ) (f₁ s) s)
    (hf2 : ∀ s ∈ Icc t (t + h), HasDerivAt f₁ (f₂ s) s) (hM3 : ∀ s ∈ Icc t (t + h), |f₂ s| ≤ M₃)
    (hu_lip : |u (xTilde, t + h) - u (x (t + h), t + h)| ≤ L_u * ‖xTilde - x (t + h)‖)
    (hf_lip : |f xBar (t + h / 2) - f (x (t + h / 2)) (t + h / 2)| ≤ L_f * ‖xBar - x (t + h / 2)‖)
    (hfoot : ‖xTilde - x (t + h)‖ ≤ C₁ * h ^ 3) (hmid : ‖xBar - x (t + h / 2)‖ ≤ C₂ * h ^ 2) :
    |linearCharResidual f h u x₀ xTilde xBar t| ≤ (L_u * C₁ + M₃ / 24 + L_f * C₂) * h ^ 2 := by
  have h1 : |u (xTilde, t + h) - u (x (t + h), t + h)| / h ≤ L_u * C₁ * h ^ 2 :=
    (div_le_div_of_nonneg_right (hu_lip.trans (mul_le_mul_of_nonneg_left hfoot hLu))
      hh.le).trans_eq (by field_simp [hh.ne'])
  have h2 : |f xBar (t + h / 2) - f (x (t + h / 2)) (t + h / 2)| ≤ L_f * C₂ * h ^ 2 :=
    hf_lip.trans ((mul_le_mul_of_nonneg_left hmid hLf).trans_eq (by ring))
  linarith [linearCharResidual_error_le (xTilde := xTilde) (xBar := xBar) hh hu_sol hx_init
    hx_mem hx_deriv hf1 hf2 hM3]
/-- Squared-loss `O(h^4)` bound for `linearCharPDELoss`. -/
theorem linearCharPDELoss_le_pow_four {d : ℕ} {ι : Type*} [Fintype ι] (f : (Fin d → ℝ) → ℝ → ℝ)
    (h C : ℝ) (pts : ι → (Fin d → ℝ) × ℝ) (feet midpts : ι → Fin d → ℝ) (u : (Fin d → ℝ) × ℝ → ℝ)
    (hres : ∀ i, |linearCharResidual f h u (pts i).1 (feet i) (midpts i) (pts i).2| ≤ C * h ^ 2) :
    linearCharPDELoss f h pts feet midpts u ≤ C ^ 2 * h ^ 4 := by
  rw [linearCharPDELoss_def]; exact (mean_sq_le_of_pointwise hres).trans_eq (by ring)
/-- **Zero-source reduction (exact foot, line 124)**: residual vanishes for exact foot. -/
theorem linearCharResidual_zero_source_exact {d : ℕ} {a : (Fin d → ℝ) → ℝ → Fin d → ℝ}
    {S : Set ((Fin d → ℝ) × ℝ)} {u : (Fin d → ℝ) × ℝ → ℝ} {x : ℝ → Fin d → ℝ}
    {x₀ xBar : Fin d → ℝ} {t h : ℝ} (hh : 0 ≤ h)
    (hu_sol : IsClassicalAdvectionSolutionDim (fun y s _ ↦ a y s) (fun _ _ ↦ 0) S u)
    (hx_init : x t = x₀) (hx_mem : ∀ s ∈ Icc t (t + h), (x s, s) ∈ S)
    (hx_deriv : ∀ s ∈ Icc t (t + h), HasDerivAt x (a (x s) s) s) :
    linearCharResidual (fun _ _ ↦ 0) h u x₀ (x (t + h)) xBar t = 0 := by
  rw [linearCharResidual_apply, isClassicalAdvectionSolutionDim_const_along_characteristic hu_sol
    hx_mem (fun s hs ↦ hx_deriv s hs) (right_mem_Icc.mpr (by linarith)), hx_init]; simp
/-- **Zero-source reduction (approximate foot, line 124)**: residual equals foot error `/ |h|`. -/
theorem linearCharResidual_zero_source_approx {d : ℕ} {a : (Fin d → ℝ) → ℝ → Fin d → ℝ}
    {S : Set ((Fin d → ℝ) × ℝ)} {u : (Fin d → ℝ) × ℝ → ℝ} {x : ℝ → Fin d → ℝ}
    {x₀ xTilde xBar : Fin d → ℝ} {t h L_u : ℝ} (hh : 0 ≤ h)
    (hu_sol : IsClassicalAdvectionSolutionDim (fun y s _ ↦ a y s) (fun _ _ ↦ 0) S u)
    (hx_init : x t = x₀) (hx_mem : ∀ s ∈ Icc t (t + h), (x s, s) ∈ S)
    (hx_deriv : ∀ s ∈ Icc t (t + h), HasDerivAt x (a (x s) s) s)
    (hu_lip : |u (xTilde, t + h) - u (x (t + h), t + h)| ≤ L_u * ‖xTilde - x (t + h)‖) :
    |linearCharResidual (fun _ _ ↦ 0) h u x₀ xTilde xBar t| =
        |u (xTilde, t + h) - u (x (t + h), t + h)| / |h| ∧
      |linearCharResidual (fun _ _ ↦ 0) h u x₀ xTilde xBar t| ≤
        L_u * ‖xTilde - x (t + h)‖ / |h| := by
  rw [linearCharResidual_apply, sub_zero, ← hx_init,
    ← isClassicalAdvectionSolutionDim_const_along_characteristic hu_sol hx_mem hx_deriv
      (right_mem_Icc.mpr (by linarith)), abs_div]
  exact ⟨rfl, div_le_div_of_nonneg_right hu_lip (abs_nonneg h)⟩
end LinearCharacteristicLoss

/-! ### 3. ODE Solvers & Sharpness Witness on 2D Rigid-Body Rotation (Section 2.1 & 4.1) -/
section ODESolversAndSharpness
section SolverDefs
variable {d : ℕ} (a : (Fin d → ℝ) → ℝ → Fin d → ℝ) (h : ℝ) (x : Fin d → ℝ) (t : ℝ)
/-- Explicit forward Euler ODE step `x + h • a(x, t)`. -/
def eulerStep : Fin d → ℝ := x + h • a x t
theorem eulerStep_def : eulerStep a h = fun x t ↦ x + h • a x t := by ext; rw [eulerStep]
@[simp, grind =] theorem eulerStep_apply : eulerStep a h x t = x + h • a x t := by rw [eulerStep]
/-- Explicit midpoint (RK2) ODE step `x + h • a(x + (h / 2) • a(x, t), t + h / 2)`. -/
def rk2MidpointStep : Fin d → ℝ := x + h • a (x + (h / 2) • a x t) (t + h / 2)
theorem rk2MidpointStep_def : rk2MidpointStep a h = fun x t ↦
    x + h • a (x + (h / 2) • a x t) (t + h / 2) := by ext; rw [rk2MidpointStep]
@[simp, grind =] theorem rk2MidpointStep_apply : rk2MidpointStep a h x t =
    x + h • a (x + (h / 2) • a x t) (t + h / 2) := by rw [rk2MidpointStep]
/-- Classical fourth-order Runge-Kutta (RK4) step for `dx/dt = a(x, t)`. -/
def rk4Step : Fin d → ℝ :=
  let k1 := a x t
  let k2 := a (x + (h / 2) • k1) (t + h / 2)
  let k3 := a (x + (h / 2) • k2) (t + h / 2)
  x + (h / 6) • (k1 + (2 : ℝ) • k2 + (2 : ℝ) • k3 + a (x + h • k3) (t + h))
theorem rk4Step_def : rk4Step a h = fun x t ↦ x + (h / 6) • (a x t +
    (2 : ℝ) • a (x + (h / 2) • a x t) (t + h / 2) +
    (2 : ℝ) • a (x + (h / 2) • a (x + (h / 2) • a x t) (t + h / 2)) (t + h / 2) +
    a (x + h • a (x + (h / 2) • a (x + (h / 2) • a x t) (t + h / 2)) (t + h / 2)) (t + h)) := by
  ext; rw [rk4Step]
@[simp, grind =] theorem rk4Step_apply : rk4Step a h x t = x + (h / 6) • (a x t +
    (2 : ℝ) • a (x + (h / 2) • a x t) (t + h / 2) +
    (2 : ℝ) • a (x + (h / 2) • a (x + (h / 2) • a x t) (t + h / 2)) (t + h / 2) +
    a (x + h • a (x + (h / 2) • a (x + (h / 2) • a x t) (t + h / 2)) (t + h / 2)) (t + h)) := by
  rw [rk4Step]
end SolverDefs
/-- Section 4.1 2D rigid-body rotation velocity field `a(x, t) = (-(x₁ - 1), x₀ - 1)`. -/
def rot2DField (x : Fin 2 → ℝ) (_t : ℝ) : Fin 2 → ℝ := ![-(x 1 - 1), x 0 - 1]
theorem rot2DField_def : rot2DField = fun x _ ↦ ![-(x 1 - 1), x 0 - 1] := by ext; rw [rot2DField]
@[simp, grind =] theorem rot2DField_apply (x : Fin 2 → ℝ) (t : ℝ) :
    rot2DField x t = ![-(x 1 - 1), x 0 - 1] := by rw [rot2DField]
theorem isLinearAdvectionVelocity_rot2DField :
    IsLinearAdvectionVelocity (fun x t _ ↦ rot2DField x t) := isLinearAdvectionVelocity_rot2D
/-- Exact characteristic flow map for 2D rigid-body rotation about `(1, 1)`. -/
def rot2DCharFlow (s : ℝ) (x : Fin 2 → ℝ) : Fin 2 → ℝ :=
  ![1 + (x 0 - 1) * Real.cos s - (x 1 - 1) * Real.sin s,
    1 + (x 0 - 1) * Real.sin s + (x 1 - 1) * Real.cos s]
theorem rot2DCharFlow_def (s : ℝ) : rot2DCharFlow s = fun x ↦
    ![1 + (x 0 - 1) * Real.cos s - (x 1 - 1) * Real.sin s,
      1 + (x 0 - 1) * Real.sin s + (x 1 - 1) * Real.cos s] := by ext; rw [rot2DCharFlow]
@[simp, grind =] theorem rot2DCharFlow_apply (s : ℝ) (x : Fin 2 → ℝ) : rot2DCharFlow s x =
    ![1 + (x 0 - 1) * Real.cos s - (x 1 - 1) * Real.sin s,
      1 + (x 0 - 1) * Real.sin s + (x 1 - 1) * Real.cos s] := by rw [rot2DCharFlow]
theorem rot2DCharFlow_zero (x : Fin 2 → ℝ) : rot2DCharFlow 0 x = x := by
  funext i; fin_cases i <;> simp
theorem rot2DCharFlow_add (s₁ s₂ : ℝ) (x : Fin 2 → ℝ) :
    rot2DCharFlow s₁ (rot2DCharFlow s₂ x) = rot2DCharFlow (s₁ + s₂) x := by
  funext i; fin_cases i <;> simp [Real.cos_add, Real.sin_add] <;> ring
theorem hasDerivAt_rot2DCharFlow (x₀ : Fin 2 → ℝ) (t s : ℝ) :
    HasDerivAt (fun τ ↦ rot2DCharFlow (τ - t) x₀) (rot2DField (rot2DCharFlow (s - t) x₀) s) s := by
  have hl : HasDerivAt (· - t) 1 s := ((hasDerivAt_id s).sub_const t).congr_deriv (by ring)
  have hc := hl.cos.congr_deriv (by ring : -Real.sin (s - t) * 1 = -Real.sin (s - t))
  have hs := hl.sin.congr_deriv (by ring : Real.cos (s - t) * 1 = Real.cos (s - t))
  refine hasDerivAt_pi.mpr (Fin.forall_fin_two.mpr ⟨?_, ?_⟩)
  · exact ((((hc.const_mul (x₀ 0 - 1)).const_add 1).sub (hs.const_mul (x₀ 1 - 1))).congr_deriv
      (by simp; ring)).congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ by simp)
  · exact ((((hs.const_mul (x₀ 0 - 1)).const_add 1).add (hc.const_mul (x₀ 1 - 1))).congr_deriv
      (by simp; ring)).congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ by simp)
section TrigTaylor
private lemma nonneg_at_zero {φ φ' : ℝ → ℝ} {h : ℝ} (hh : 0 ≤ h) (h0 : φ 0 = 0)
    (hd : ∀ s, HasDerivAt φ (φ' s) s) (hnn : ∀ s ∈ Icc 0 h, 0 ≤ φ' s) : 0 ≤ φ h :=
  nonneg_of_hasDerivAt_nonneg hh h0.symm.le (fun s _ ↦ hd s) hnn h (right_mem_Icc.mpr hh)
private lemma sub_cube_div_six_le_sin {h : ℝ} (hh : 0 ≤ h) : h - h ^ 3 / 6 ≤ Real.sin h :=
  hh.eq_or_lt.elim (fun h0 ↦ by subst h0; simp) fun hp ↦ (Real.sin_gt_sub_cube hp).le
private lemma cos_le_taylor4 {h : ℝ} (hh : 0 ≤ h) : Real.cos h ≤ 1 - h ^ 2 / 2 + h ^ 4 / 24 := by
  linarith [nonneg_at_zero (φ := fun s ↦ 1 - s ^ 2 / 2 + s ^ 4 / 24 - Real.cos s)
    (φ' := fun s ↦ Real.sin s - (s - s ^ 3 / 6)) hh (by simp) (fun s ↦ ((((hasDerivAt_const s
    (1 : ℝ)).sub ((hasDerivAt_pow 2 s).div_const 2)).add ((hasDerivAt_pow 4 s).div_const 24)).sub
    (Real.hasDerivAt_cos s)).congr_deriv (by ring)) (fun s hs ↦ sub_nonneg.mpr
    (sub_cube_div_six_le_sin hs.1))]
private lemma sin_le_taylor5 {h : ℝ} (hh : 0 ≤ h) : Real.sin h ≤ h - h ^ 3 / 6 + h ^ 5 / 120 := by
  linarith [nonneg_at_zero (φ := fun s ↦ s - s ^ 3 / 6 + s ^ 5 / 120 - Real.sin s)
    (φ' := fun s ↦ 1 - s ^ 2 / 2 + s ^ 4 / 24 - Real.cos s) hh (by simp) (fun s ↦
    ((((hasDerivAt_id s).sub ((hasDerivAt_pow 3 s).div_const 6)).add ((hasDerivAt_pow 5
    s).div_const 120)).sub (Real.hasDerivAt_sin s)).congr_deriv (by ring)) (fun s hs ↦
    sub_nonneg.mpr (cos_le_taylor4 hs.1))]
private lemma taylor6_le_cos {h : ℝ} (hh : 0 ≤ h) :
    1 - h ^ 2 / 2 + h ^ 4 / 24 - h ^ 6 / 720 ≤ Real.cos h := by
  linarith [nonneg_at_zero (φ := fun s ↦ Real.cos s - (1 - s ^ 2 / 2 + s ^ 4 / 24 - s ^ 6 / 720))
    (φ' := fun s ↦ s - s ^ 3 / 6 + s ^ 5 / 120 - Real.sin s) hh (by simp) (fun s ↦
    ((Real.hasDerivAt_cos s).sub ((((hasDerivAt_const s (1 : ℝ)).sub ((hasDerivAt_pow 2
    s).div_const 2)).add ((hasDerivAt_pow 4 s).div_const 24)).sub ((hasDerivAt_pow 6 s).div_const
    720))).congr_deriv (by ring)) (fun s hs ↦ sub_nonneg.mpr (sin_le_taylor5 hs.1))]
end TrigTaylor
private lemma vec2_zero (a b : ℝ) : (![a, b] : Fin 2 → ℝ) 0 = a := rfl
private lemma vec2_one (a b : ℝ) : (![a, b] : Fin 2 → ℝ) 1 = b := rfl
private lemma rot2D_step_norm_le {α β B : ℝ} {x : Fin 2 → ℝ} (v : Fin 2 → ℝ)
    (h0 : v 0 = α * (x 0 - 1) - β * (x 1 - 1)) (h1 : v 1 = α * (x 1 - 1) + β * (x 0 - 1))
    (hB : |α| + |β| ≤ B) : ‖v‖ ≤ B * ‖x - fun _ ↦ (1 : ℝ)‖ := by
  have hk (k : Fin 2) : |x k - 1| ≤ ‖x - fun _ ↦ (1 : ℝ)‖ :=
    (Real.norm_eq_abs _).symm.trans_le (norm_le_pi_norm (x - fun _ ↦ (1 : ℝ)) k)
  have hbd (a₀ b₀) (ha : |a₀| ≤ ‖x - fun _ ↦ (1 : ℝ)‖) (hb : |b₀| ≤ ‖x - fun _ ↦ (1 : ℝ)‖) :
      |α * a₀ + β * b₀| ≤ B * ‖x - fun _ ↦ (1 : ℝ)‖ := by
    have htri := (abs_add_le (α * a₀) (β * b₀)).trans_eq (by rw [abs_mul, abs_mul])
    nlinarith [mul_le_mul_of_nonneg_left ha (abs_nonneg α),
      mul_le_mul_of_nonneg_left hb (abs_nonneg β), norm_nonneg (x - fun _ ↦ (1 : ℝ))]
  refine (pi_norm_le_iff_of_nonneg (mul_nonneg ((add_nonneg (abs_nonneg α)
    (abs_nonneg β)).trans hB) (norm_nonneg _))).mpr (Fin.forall_fin_two.mpr ⟨?_, ?_⟩)
  · rw [Real.norm_eq_abs, h0, show α * (x 0 - 1) - β * (x 1 - 1) = α * (x 0 - 1) +
      β * (-(x 1 - 1)) by ring]; exact hbd _ _ (hk 0) (by rw [abs_neg]; exact hk 1)
  · rw [Real.norm_eq_abs, h1]; exact hbd _ _ (hk 1) (hk 0)
/-- Explicit Euler on 2D rigid rotation has `O(h^2)` local truncation error (`h ∈ [0, 1]`). -/
theorem eulerStep_rot2D_error_le {h t : ℝ} (hh0 : 0 ≤ h) (hh1 : h ≤ 1) (x : Fin 2 → ℝ) :
    ‖eulerStep rot2DField h x t - rot2DCharFlow h x‖ ≤ ‖x - fun _ ↦ (1 : ℝ)‖ * h ^ 2 := by
  have hα : |1 - Real.cos h| ≤ h ^ 2 / 2 := abs_le.mpr
    ⟨by linarith [Real.cos_le_one h, sq_nonneg h],
     by linarith [Real.one_sub_sq_div_two_le_cos (x := h)]⟩
  have hβ : |h - Real.sin h| ≤ h ^ 3 / 6 := abs_le.mpr
    ⟨by linarith [Real.sin_le hh0, pow_nonneg hh0 3], by linarith [sub_cube_div_six_le_sin hh0]⟩
  refine (rot2D_step_norm_le _ (α := 1 - Real.cos h) (β := h - Real.sin h) (B := h ^ 2) ?_ ?_
    (by linarith [mul_le_of_le_one_right (sq_nonneg h) hh1, sq_nonneg h])).trans_eq
    (mul_comm _ _) <;> (simp only [eulerStep_apply, rot2DField_apply, rot2DCharFlow_apply,
      Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, vec2_zero, vec2_one]; ring)
/-- Sharpness lower bound: explicit Euler on 2D rigid rotation has local error `≥ h^2 / 3`. -/
theorem eulerStep_rot2D_error_lower {h t : ℝ} (hh0 : 0 ≤ h) (hh1 : h ≤ 1) :
    h ^ 2 / 3 ≤ ‖eulerStep rot2DField h ![2, 1] t - rot2DCharFlow h ![2, 1]‖ := by
  have h0 : |1 - Real.cos h| ≤ ‖eulerStep rot2DField h ![2, 1] t - rot2DCharFlow h ![2, 1]‖ := by
    have hn := norm_le_pi_norm (eulerStep rot2DField h ![2, 1] t - rot2DCharFlow h ![2, 1]) 0
    rw [Real.norm_eq_abs, show (eulerStep rot2DField h ![2, 1] t - rot2DCharFlow h ![2, 1]) 0 =
      1 - Real.cos h by simp only [eulerStep_apply, rot2DField_apply, rot2DCharFlow_apply,
        Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, vec2_zero, vec2_one]; ring] at hn
    exact hn
  have hq := nonneg_at_zero (φ := fun s ↦ 1 - Real.cos s - s ^ 2 / 3)
    (φ' := fun s ↦ Real.sin s - 2 * s / 3) hh0 (by simp)
    (fun s ↦ (((hasDerivAt_const s (1 : ℝ)).sub (Real.hasDerivAt_cos s)).sub
      ((hasDerivAt_pow 2 s).div_const 3)).congr_deriv (by ring))
    (fun s hs ↦ by nlinarith [hs.1, hs.2.trans hh1, sq_nonneg s, sub_cube_div_six_le_sin hs.1])
  linarith [le_abs_self (1 - Real.cos h)]
/-- Midpoint RK2 on 2D rigid rotation has `O(h^3)` local truncation error (`h ∈ [0, 1]`). -/
theorem rk2MidpointStep_rot2D_error_le {h t : ℝ} (hh0 : 0 ≤ h) (hh1 : h ≤ 1) (x : Fin 2 → ℝ) :
    ‖rk2MidpointStep rot2DField h x t - rot2DCharFlow h x‖ ≤
      (1 / 4 : ℝ) * ‖x - fun _ ↦ (1 : ℝ)‖ * h ^ 3 := by
  have hα : |(1 - h ^ 2 / 2) - Real.cos h| ≤ h ^ 4 / 24 := abs_le.mpr
    ⟨by linarith [cos_le_taylor4 hh0],
     by linarith [Real.one_sub_sq_div_two_le_cos (x := h), pow_nonneg hh0 4]⟩
  have hβ : |h - Real.sin h| ≤ h ^ 3 / 6 := abs_le.mpr
    ⟨by linarith [Real.sin_le hh0, pow_nonneg hh0 3], by linarith [sub_cube_div_six_le_sin hh0]⟩
  have h4 := mul_le_of_le_one_right (pow_nonneg hh0 3) hh1
  refine (rot2D_step_norm_le _ (α := (1 - h ^ 2 / 2) - Real.cos h) (β := h - Real.sin h)
    (B := (1 / 4 : ℝ) * h ^ 3) ?_ ?_ (by linarith [add_le_add hα hβ, pow_nonneg hh0 3])).trans_eq
    (by ring) <;>
    (simp only [rk2MidpointStep_apply, rot2DField_apply, rot2DCharFlow_apply, Pi.sub_apply,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul, vec2_zero, vec2_one]; ring)
/-- Classical RK4 on 2D rigid rotation has `O(h^5)` local truncation error (`h ∈ [0, 1]`). -/
theorem rk4Step_rot2D_error_le {h t : ℝ} (hh0 : 0 ≤ h) (hh1 : h ≤ 1) (x : Fin 2 → ℝ) :
    ‖rk4Step rot2DField h x t - rot2DCharFlow h x‖ ≤
      (1 / 100 : ℝ) * ‖x - fun _ ↦ (1 : ℝ)‖ * h ^ 5 := by
  have hα : |(1 - h ^ 2 / 2 + h ^ 4 / 24) - Real.cos h| ≤ h ^ 6 / 720 := abs_le.mpr
    ⟨by linarith [cos_le_taylor4 hh0, pow_nonneg hh0 6], by linarith [taylor6_le_cos hh0]⟩
  have hβ : |(h - h ^ 3 / 6) - Real.sin h| ≤ h ^ 5 / 120 := abs_le.mpr
    ⟨by linarith [sin_le_taylor5 hh0],
     by linarith [sub_cube_div_six_le_sin hh0, pow_nonneg hh0 5]⟩
  have h6 := mul_le_of_le_one_right (pow_nonneg hh0 5) hh1
  refine (rot2D_step_norm_le _ (α := (1 - h ^ 2 / 2 + h ^ 4 / 24) - Real.cos h)
    (β := (h - h ^ 3 / 6) - Real.sin h) (B := (1 / 100 : ℝ) * h ^ 5) ?_ ?_
    (by linarith [add_le_add hα hβ, pow_nonneg hh0 5])).trans_eq (by ring) <;>
    (simp only [rk4Step_apply, rot2DField_apply, rot2DCharFlow_apply, Pi.sub_apply, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul, vec2_zero, vec2_one]; ring)
/-- Smooth non-stationary exact solution `(x₀ - 1) cos t + (x₁ - 1) sin t` of 2D rotation. -/
def rot2DExactWave (p : (Fin 2 → ℝ) × ℝ) : ℝ :=
  (p.1 0 - 1) * Real.cos p.2 + (p.1 1 - 1) * Real.sin p.2
@[simp, grind =] theorem rot2DExactWave_apply (x : Fin 2 → ℝ) (t : ℝ) : rot2DExactWave (x, t) =
    (x 0 - 1) * Real.cos t + (x 1 - 1) * Real.sin t := by rw [rot2DExactWave]
private lemma rot2DExactWave_lip (y z : Fin 2 → ℝ) (s : ℝ) :
    |rot2DExactWave (y, s) - rot2DExactWave (z, s)| ≤ 2 * ‖y - z‖ := by
  have hk (k : Fin 2) : |y k - z k| ≤ ‖y - z‖ :=
    (Real.norm_eq_abs _).symm.trans_le (norm_le_pi_norm (y - z) k)
  rw [show rot2DExactWave (y, s) - rot2DExactWave (z, s) = (y 0 - z 0) * Real.cos s +
    (y 1 - z 1) * Real.sin s by simp only [rot2DExactWave_apply]; ring]
  refine (abs_add_le _ _).trans ?_; rw [abs_mul, abs_mul]
  linarith [mul_le_mul (hk 0) (Real.abs_cos_le_one s) (abs_nonneg _) (norm_nonneg _),
    mul_le_mul (hk 1) (Real.abs_sin_le_one s) (abs_nonneg _) (norm_nonneg _)]
theorem rot2DExactWave_isClassicalSolution :
    IsClassicalAdvectionSolutionDim (fun x t _ ↦ rot2DField x t) (fun _ _ ↦ 0)
      Set.univ rot2DExactWave := by
  rw [isClassicalAdvectionSolutionDim_iff]; intro x t _
  refine ⟨(((differentiableAt_pi.mp differentiableAt_fst 0).sub_const 1).mul
    differentiableAt_snd.cos).add (((differentiableAt_pi.mp differentiableAt_fst 1).sub_const
    1).mul differentiableAt_snd.sin), ?_⟩
  have ht : HasDerivAt (fun s ↦ rot2DExactWave (x, s)) (-(x 0 - 1) * Real.sin t +
      (x 1 - 1) * Real.cos t) t := ((((Real.hasDerivAt_cos t).const_mul (x 0 - 1)).add
    ((Real.hasDerivAt_sin t).const_mul (x 1 - 1))).congr_deriv (by ring)).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun _ ↦ (rot2DExactWave_apply _ _).symm)
  have hx0 : HasDerivAt (fun y ↦ rot2DExactWave (Function.update x 0 y, t)) (Real.cos t) (x 0) :=
    ((((hasDerivAt_id (x 0)).sub_const 1).mul_const (Real.cos t)).add_const
      ((x 1 - 1) * Real.sin t)).congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ by
        simp) |>.congr_deriv (by ring)
  have hx1 : HasDerivAt (fun y ↦ rot2DExactWave (Function.update x 1 y, t)) (Real.sin t) (x 1) :=
    ((((hasDerivAt_id (x 1)).sub_const 1).mul_const (Real.sin t)).const_add
      ((x 0 - 1) * Real.cos t)).congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ by
        simp) |>.congr_deriv (by ring)
  rw [advectionOpDim_apply, timePartialDim_apply, Fin.sum_univ_two, spaceGradDim_apply,
    spaceGradDim_apply, ht.deriv, hx0.deriv, hx1.deriv]; simp; ring
/-- **RK2 `O(h^2)` vs. Euler `O(h)` residual contrast (line 123)**. -/
theorem linearCharResidual_rot2D_rk2_vs_euler_contrast {h : ℝ} (hh : h ∈ Ioc 0 1)
    (xBar : Fin 2 → ℝ) : let x₀ : Fin 2 → ℝ := ![2, 1]
    |linearCharResidual (fun _ _ ↦ 0) h rot2DExactWave x₀ (rk2MidpointStep rot2DField h x₀ 0)
        xBar 0| ≤ h ^ 2 / 2 ∧
      h / 3 ≤ |linearCharResidual (fun _ _ ↦ 0) h rot2DExactWave x₀
        (eulerStep rot2DField h x₀ 0) xBar 0| := by
  intro x₀; have hh0 : 0 < h := hh.1
  have hdiff : ‖x₀ - fun _ ↦ (1 : ℝ)‖ ≤ 1 := (pi_norm_le_iff_of_nonneg zero_le_one).mpr
    (Fin.forall_fin_two.mpr ⟨by simp [x₀]; norm_num, by simp [x₀]⟩)
  have hrk2 : ‖rk2MidpointStep rot2DField h x₀ 0 - rot2DCharFlow h x₀‖ ≤ (1 / 4 : ℝ) * h ^ 3 :=
    (rk2MidpointStep_rot2D_error_le hh0.le hh.2 x₀).trans (by nlinarith [pow_nonneg hh0.le 3])
  have hlip : |rot2DExactWave (rk2MidpointStep rot2DField h x₀ 0, 0 + h) -
      rot2DExactWave (rot2DCharFlow (0 + h) x₀, 0 + h)| ≤
      2 * ‖rk2MidpointStep rot2DField h x₀ 0 - rot2DCharFlow (0 + h) x₀‖ := by
    simpa only [zero_add] using rot2DExactWave_lip _ (rot2DCharFlow h x₀) h
  have hzero := (linearCharResidual_zero_source_approx (x := fun s ↦ rot2DCharFlow s x₀) (xBar :=
    xBar)
    hh0.le rot2DExactWave_isClassicalSolution (rot2DCharFlow_zero x₀) (fun _ _ ↦ Set.mem_univ _)
    (fun s _ ↦ by simpa using hasDerivAt_rot2DCharFlow x₀ 0 s) hlip).2
  rw [zero_add, abs_of_pos hh0] at hzero
  refine ⟨hzero.trans ((div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hrk2 (by norm_num))
    hh0.le).trans_eq (by field_simp [hh0.ne']; ring)), ?_⟩
  have h4 : h ^ 4 ≤ h ^ 2 := by
    nlinarith [mul_nonneg (sq_nonneg h) (sub_nonneg.mpr (by nlinarith [hh0, hh.2] : h ^ 2 ≤ 1))]
  have hnum : h ^ 2 / 3 ≤ rot2DExactWave (eulerStep rot2DField h x₀ 0, h) -
      rot2DExactWave (x₀, 0) := by
    rw [show rot2DExactWave (eulerStep rot2DField h x₀ 0, h) - rot2DExactWave (x₀, 0) =
      Real.cos h + h * Real.sin h - 1 by simp [x₀]; ring]
    nlinarith [Real.one_sub_sq_div_two_le_cos (x := h), sub_cube_div_six_le_sin hh0.le, h4]
  rw [linearCharResidual_apply, zero_add, sub_zero]
  exact ((div_le_div_of_nonneg_right hnum hh0.le).trans'
    (le_of_eq (by field_simp [hh0.ne']))).trans (le_abs_self _)
/-- **RK2 `O(h^2)` consistency with non-zero source on 2D rigid rotation**. -/
theorem linearCharResidual_rot2D_rk2_nonhomog_le {f : (Fin 2 → ℝ) → ℝ → ℝ}
    {S : Set ((Fin 2 → ℝ) × ℝ)} {u : (Fin 2 → ℝ) × ℝ → ℝ} {x₀ : Fin 2 → ℝ}
    {t h L_u L_f M₃ : ℝ} {f₁ f₂ : ℝ → ℝ} (hh : h ∈ Ioc 0 1) (hLu : 0 ≤ L_u) (hLf : 0 ≤ L_f)
    (hu_sol : IsClassicalAdvectionSolutionDim (fun y s _ ↦ rot2DField y s) f S u)
    (hx_mem : ∀ s ∈ Icc t (t + h), (rot2DCharFlow (s - t) x₀, s) ∈ S)
    (hf1 : ∀ s ∈ Icc t (t + h), HasDerivAt (fun τ ↦ f (rot2DCharFlow (τ - t) x₀) τ) (f₁ s) s)
    (hf2 : ∀ s ∈ Icc t (t + h), HasDerivAt f₁ (f₂ s) s) (hM3 : ∀ s ∈ Icc t (t + h), |f₂ s| ≤ M₃)
    (hu_lip : |u (rk2MidpointStep rot2DField h x₀ t, t + h) - u (rot2DCharFlow h x₀, t + h)| ≤
      L_u * ‖rk2MidpointStep rot2DField h x₀ t - rot2DCharFlow h x₀‖)
    (hf_lip : |f (rk2MidpointStep rot2DField (h / 2) x₀ t) (t +
      h / 2) - f (rot2DCharFlow (h / 2) x₀)
      (t + h / 2)| ≤ L_f * ‖rk2MidpointStep rot2DField (h / 2) x₀ t - rot2DCharFlow (h / 2) x₀‖) :
    let R := ‖x₀ - fun _ ↦ (1 : ℝ)‖
    |linearCharResidual f h u x₀ (rk2MidpointStep rot2DField h x₀ t)
      (rk2MidpointStep rot2DField (h / 2) x₀ t) t| ≤
      (L_u * (R / 4) + M₃ / 24 + L_f * (R / 32)) * h ^ 2 := by
  intro R; have hh0 : 0 < h := hh.1
  have hfoot : ‖rk2MidpointStep rot2DField h x₀ t - rot2DCharFlow (t + h - t) x₀‖ ≤
      (R / 4) * h ^ 3 := by
    rw [add_sub_cancel_left]
    exact (rk2MidpointStep_rot2D_error_le (t := t) hh0.le hh.2 x₀).trans_eq (by dsimp [R]; ring)
  have hmid : ‖rk2MidpointStep rot2DField (h / 2) x₀ t - rot2DCharFlow (t + h / 2 - t) x₀‖ ≤
      (R / 32) * h ^ 2 := by
    rw [add_sub_cancel_left]
    have h1 := rk2MidpointStep_rot2D_error_le (h := h / 2) (t := t) (by linarith [hh.1])
      (by linarith [hh.2]) x₀
    nlinarith [mul_le_of_le_one_right (sq_nonneg h) hh.2, norm_nonneg (x₀ - fun _ ↦ (1 : ℝ))]
  exact linearCharResidual_error_le_sq hh0 hLu hLf hu_sol (by simpa using rot2DCharFlow_zero x₀)
    hx_mem (fun s _ ↦ hasDerivAt_rot2DCharFlow x₀ t s) hf1 hf2 hM3
    (by simpa [add_sub_cancel_left] using hu_lip)
    (by simpa [add_sub_cancel_left] using hf_lip) hfoot hmid
end ODESolversAndSharpness

/-! ### 4. Nonlinear Characteristic Loss & Neumann BC -/
section NonlinearAndNeumann
section NonlinearDefs
variable {d : ℕ} (a : (Fin d → ℝ) → ℝ → ℝ → Fin d → ℝ) (f : (Fin d → ℝ) → ℝ → ℝ)
  (h : ℝ) (u : (Fin d → ℝ) × ℝ → ℝ) (x : Fin d → ℝ) (t : ℝ)
/-- Explicit Euler characteristic foot for nonlinear advection (`PINNs_en.tex:149`). -/
def nonlinearEulerFoot : Fin d → ℝ := x + h • a x t (u (x, t))
theorem nonlinearEulerFoot_def : nonlinearEulerFoot a h u =
    fun x t ↦ x + h • a x t (u (x, t)) := by ext; rw [nonlinearEulerFoot]
@[simp, grind =] theorem nonlinearEulerFoot_apply : nonlinearEulerFoot a h u x t =
    x + h • a x t (u (x, t)) := by rw [nonlinearEulerFoot]
/-- Nonlinear Euler characteristic residual (`PINNs_en.tex:153,160--162`). -/
def nonlinearCharResidual : ℝ := (u (nonlinearEulerFoot a h u x t, t + h) - u (x, t)) / h - f x t
theorem nonlinearCharResidual_def : nonlinearCharResidual a f h u =
    fun x t ↦ (u (nonlinearEulerFoot a h u x t, t + h) - u (x, t)) / h - f x t := by
  ext; rw [nonlinearCharResidual]
@[simp, grind =] theorem nonlinearCharResidual_apply : nonlinearCharResidual a f h u x t =
    (u (x + h • a x t (u (x, t)), t + h) - u (x, t)) / h - f x t := by
  rw [nonlinearCharResidual, nonlinearEulerFoot_apply]
/-- Nonlinear characteristic-based PDE loss (`\label{eq:char_loss_nonlinear}`, lines 156--164). -/
def nonlinearCharPDELoss {ι : Type*} [Fintype ι] (pts : ι → (Fin d → ℝ) × ℝ) : ℝ :=
  (∑ i : ι, |nonlinearCharResidual a f h u (pts i).1 (pts i).2| ^ 2) / (Fintype.card ι : ℝ)
theorem nonlinearCharPDELoss_def {ι : Type*} [Fintype ι] (pts : ι → (Fin d → ℝ) × ℝ) :
    nonlinearCharPDELoss a f h u pts = (∑ i : ι, |nonlinearCharResidual a f h u (pts i).1
      (pts i).2| ^ 2) / (Fintype.card ι : ℝ) := by rw [nonlinearCharPDELoss]
end NonlinearDefs
section NonlinearLossAPI
variable {d : ℕ} {ι : Type*} [Fintype ι] (a : (Fin d → ℝ) → ℝ → ℝ → Fin d → ℝ)
  (f : (Fin d → ℝ) → ℝ → ℝ) (h : ℝ) (pts : ι → (Fin d → ℝ) × ℝ) (u : (Fin d → ℝ) × ℝ → ℝ)
theorem nonlinearCharPDELoss_eq_physicsLoss : nonlinearCharPDELoss a f h u pts =
    NeuralNetwork.physicsLoss (fun v p ↦ nonlinearCharResidual a f h v p.1 p.2) 0 pts u := by
  rw [nonlinearCharPDELoss_def, NeuralNetwork.physicsLoss_def]
  simp [NeuralNetwork.physicsResidual_apply, Real.norm_eq_abs]
theorem nonlinearCharPDELoss_nonneg : 0 ≤ nonlinearCharPDELoss a f h u pts := by
  rw [nonlinearCharPDELoss_def]; positivity
theorem nonlinearCharPDELoss_eq_zero_of_isEmpty [IsEmpty ι] : nonlinearCharPDELoss a f h u pts =
    0 := by rw [nonlinearCharPDELoss_def, Fintype.card_eq_zero, Nat.cast_zero, div_zero]
theorem nonlinearCharPDELoss_eq_zero_iff [Nonempty ι] : nonlinearCharPDELoss a f h u pts = 0 ↔
    ∀ i, nonlinearCharResidual a f h u (pts i).1 (pts i).2 = 0 := by
  rw [nonlinearCharPDELoss_eq_physicsLoss, NeuralNetwork.physicsLoss_eq_zero_iff]; rfl
theorem isMinOn_nonlinearCharPDELoss_of_exact {u : (Fin d → ℝ) × ℝ → ℝ}
    (hex : ∀ i, nonlinearCharResidual a f h u (pts i).1 (pts i).2 = 0) :
    IsMinOn (fun v ↦ nonlinearCharPDELoss a f h v pts) Set.univ u := fun v _ ↦ by
  refine (nonlinearCharPDELoss_nonneg a f h pts v).trans_eq' ?_; dsimp
  rw [nonlinearCharPDELoss_def, Finset.sum_eq_zero (fun i _ ↦ by rw [hex i]; norm_num), zero_div]
end NonlinearLossAPI
/-- Initial-slope identity along the frozen-velocity Euler ray `s ↦ (x + s • v, t + s)`. -/
theorem hasDerivAt_along_eulerRay {d : ℕ} {a : (Fin d → ℝ) → ℝ → ℝ → Fin d → ℝ}
    {f : (Fin d → ℝ) → ℝ → ℝ} {u : (Fin d → ℝ) × ℝ → ℝ} {x : Fin d → ℝ} {t : ℝ}
    (hu_diff : DifferentiableAt ℝ u (x, t)) (hpde : advectionOpDim a f u (x, t) = 0) :
    HasDerivAt (fun s ↦ u (x + s • a x t (u (x, t)), t + s)) (f x t) 0 := by
  set v := a x t (u (x, t)); let γ : ℝ → Fin d → ℝ := fun s ↦ x + (s - t) • v
  have hγt : γ t = x := by simp [γ]
  have hl : HasDerivAt (fun s : ℝ ↦ s - t) 1 t := (hasDerivAt_id t).sub_const t
  have hγd : HasDerivAt γ v t := ((hasDerivAt_const t x).add (hl.smul_const v)).congr_deriv
    (by simp)
  rw [← hγt] at hu_diff hpde
  have hd : HasDerivAt (fun s ↦ u (γ s, s)) (f (γ (t + 0)) (t + 0)) (t + 0) := by
    simpa [add_zero] using hasDerivAt_along_characteristicDim hu_diff (hγt ▸ hγd) hpde
  have hshift : HasDerivAt (fun s : ℝ ↦ t + s) 1 0 := (hasDerivAt_id 0).const_add t
  exact ((hd.comp 0 hshift).congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ by
    simp [γ])).congr_deriv (by simp [hγt])
/-- **First-order `O(h)` consistency of nonlinear Euler characteristic residual (line 165)**. -/
theorem nonlinearCharResidual_error_le {d : ℕ} {a : (Fin d → ℝ) → ℝ → ℝ → Fin d → ℝ}
    {f : (Fin d → ℝ) → ℝ → ℝ} {u : (Fin d → ℝ) × ℝ → ℝ} {x : Fin d → ℝ} {t h M₂ : ℝ}
    {φ' φ'' : ℝ → ℝ} (hh : 0 < h) (hu_diff : DifferentiableAt ℝ u (x, t))
    (hpde : advectionOpDim a f u (x, t) = 0)
    (hφ1 : ∀ s ∈ Icc 0 h, HasDerivAt (fun τ ↦ u (x + τ • a x t (u (x, t)), t + τ)) (φ' s) s)
    (hφ2 : ∀ s ∈ Icc 0 h, HasDerivAt φ' (φ'' s) s) (hM2 : ∀ s ∈ Icc 0 h, |φ'' s| ≤ M₂) :
    |nonlinearCharResidual a f h u x t| ≤ (M₂ / 2) * h := by
  have hbd := forwardDiff_sub_deriv_le hh hφ1 hφ2 hM2
  rw [(hφ1 0 (left_mem_Icc.mpr hh.le)).unique (hasDerivAt_along_eulerRay hu_diff hpde)] at hbd
  simpa [nonlinearCharResidual_apply] using hbd
/-- Squared-loss `O(h^2)` bound for `nonlinearCharPDELoss`. -/
theorem nonlinearCharPDELoss_le_sq {d : ℕ} {ι : Type*} [Fintype ι]
    (a : (Fin d → ℝ) → ℝ → ℝ → Fin d → ℝ) (f : (Fin d → ℝ) → ℝ → ℝ) (h M₂ : ℝ)
    (pts : ι → (Fin d → ℝ) × ℝ) (u : (Fin d → ℝ) × ℝ → ℝ)
    (hres : ∀ i, |nonlinearCharResidual a f h u (pts i).1 (pts i).2| ≤ (M₂ / 2) * h) :
    nonlinearCharPDELoss a f h u pts ≤ (M₂ / 2) ^ 2 * h ^ 2 := by
  rw [nonlinearCharPDELoss_def]; exact (mean_sq_le_of_pointwise hres).trans_eq (by ring)
/-- **Non-vacuity and sharpness witness for nonlinear Euler residual (line 165)**. -/
theorem exists_nonlinearCharResidual_sharp_witness {h : ℝ} (hh : 0 < h) :
    let a : (Fin 1 → ℝ) → ℝ → ℝ → Fin 1 → ℝ := fun _ _ v _ ↦ v
    let u : (Fin 1 → ℝ) × ℝ → ℝ := fun p ↦ (p.1 0) ^ 2 + p.2
    let f : (Fin 1 → ℝ) → ℝ → ℝ := fun x t ↦ 1 + 2 * x 0 * (x 0 ^ 2 + t)
    let x₀ : Fin 1 → ℝ := fun _ ↦ 1
    ¬ IsLinearAdvectionVelocity a ∧ IsClassicalAdvectionSolutionDim a f Set.univ u ∧
      nonlinearCharResidual a f h u x₀ 0 = h ∧
      |nonlinearCharResidual a f h u x₀ 0| = (2 / 2 : ℝ) * h := by
  intro a u f x₀
  have hnonlin : ¬ IsLinearAdvectionVelocity a := fun hlin ↦ by
    rw [isLinearAdvectionVelocity_iff] at hlin
    have := congr_fun (hlin 0 0 0 1) 0; norm_num [a] at this
  have hsol : IsClassicalAdvectionSolutionDim a f Set.univ u := by
    rw [isClassicalAdvectionSolutionDim_iff]; intro x t _
    refine ⟨((differentiableAt_pi.mp differentiableAt_fst 0).pow 2).add differentiableAt_snd, ?_⟩
    have ht : HasDerivAt (fun s ↦ u (x, s)) 1 t := (hasDerivAt_id t).const_add (x 0 ^ 2)
    have hx : HasDerivAt (fun y ↦ u (Function.update x 0 y, t)) (2 * x 0) (x 0) :=
      (((hasDerivAt_pow 2 (x 0)).add_const t).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun _ ↦ by simp [u])).congr_deriv (by ring)
    rw [advectionOpDim_apply, timePartialDim_apply, Fin.sum_univ_one, spaceGradDim_apply,
      ht.deriv, hx.deriv]; simp [a, f, u]; ring
  have hres : nonlinearCharResidual a f h u x₀ 0 = h := by
    rw [nonlinearCharResidual_apply]
    simp only [a, u, f, x₀, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; field_simp [hh.ne']; ring
  exact ⟨hnonlin, hsol, hres, by rw [hres, abs_of_pos hh]; ring⟩
/-- First-order forward-difference Neumann normal-derivative approximation (line 169). -/
def neumannForwardDiff {d : ℕ} (u : (Fin d → ℝ) → ℝ) (n : Fin d → ℝ) (h : ℝ)
    (x : Fin d → ℝ) : ℝ := (u x - u (x - h • n)) / h
theorem neumannForwardDiff_def {d : ℕ} (u : (Fin d → ℝ) → ℝ) (n : Fin d → ℝ) (h : ℝ) :
    neumannForwardDiff u n h = fun x ↦ (u x - u (x - h • n)) / h := by ext; rw [neumannForwardDiff]
@[simp, grind =] theorem neumannForwardDiff_apply {d : ℕ} (u : (Fin d → ℝ) → ℝ) (n : Fin d → ℝ)
    (h : ℝ) (x : Fin d → ℝ) : neumannForwardDiff u n h x = (u x - u (x - h • n)) / h := by
  rw [neumannForwardDiff]
/-- Directional derivative along the inward ray `s ↦ u (x - s • n)` equals `-fderiv ℝ u x n`. -/
theorem hasDerivAt_neumann_ray {d : ℕ} {u : (Fin d → ℝ) → ℝ} {n x : Fin d → ℝ}
    (hu : DifferentiableAt ℝ u x) :
    HasDerivAt (fun s : ℝ ↦ u (x - s • n)) (-(fderiv ℝ u x n)) 0 := by
  have hline : HasDerivAt (fun s : ℝ ↦ x - s • n) (-n) 0 := ((hasDerivAt_const (0 : ℝ) x).sub
    ((hasDerivAt_id (0 : ℝ)).smul_const n)).congr_deriv (by simp)
  have hu0 : HasFDerivAt u (fderiv ℝ u x) (x - (0 : ℝ) • n) := by simpa using hu.hasFDerivAt
  exact (hu0.comp_hasDerivAt 0 hline).congr_deriv (by simp)
/-- **First-order accuracy of the Neumann forward difference (line 169)**. -/
theorem neumannForwardDiff_error_le {d : ℕ} {u : (Fin d → ℝ) → ℝ} {n x : Fin d → ℝ}
    {h dn M₂ : ℝ} {ψ' ψ'' : ℝ → ℝ} (hh : 0 < h)
    (hψ1 : ∀ s ∈ Icc 0 h, HasDerivAt (fun τ : ℝ ↦ u (x - τ • n)) (ψ' s) s)
    (hψ2 : ∀ s ∈ Icc 0 h, HasDerivAt ψ' (ψ'' s) s) (hM2 : ∀ s ∈ Icc 0 h, |ψ'' s| ≤ M₂)
    (h0 : HasDerivAt (fun τ : ℝ ↦ u (x - τ • n)) (-dn) 0) :
    |neumannForwardDiff u n h x - dn| ≤ (M₂ / 2) * h := by
  have hbd := forwardDiff_sub_deriv_le hh hψ1 hψ2 hM2
  rw [(hψ1 0 (left_mem_Icc.mpr hh.le)).unique h0] at hbd
  simpa only [neumannForwardDiff_apply, zero_smul, sub_zero, neg_sub, sub_neg_eq_add,
    show (u x - u (x - h • n)) / h - dn = -((u (x - h • n) - u x) / h + dn) by ring, abs_neg]
    using hbd
/-- **First-order accuracy of the Neumann forward difference with `dn = fderiv ℝ u x n`**. -/
theorem neumannForwardDiff_fderiv_error_le {d : ℕ} {u : (Fin d → ℝ) → ℝ} {n x : Fin d → ℝ}
    {h M₂ : ℝ} {ψ' ψ'' : ℝ → ℝ} (hh : 0 < h) (hu : DifferentiableAt ℝ u x)
    (hψ1 : ∀ s ∈ Icc 0 h, HasDerivAt (fun τ : ℝ ↦ u (x - τ • n)) (ψ' s) s)
    (hψ2 : ∀ s ∈ Icc 0 h, HasDerivAt ψ' (ψ'' s) s) (hM2 : ∀ s ∈ Icc 0 h, |ψ'' s| ≤ M₂) :
    |neumannForwardDiff u n h x - fderiv ℝ u x n| ≤ (M₂ / 2) * h :=
  neumannForwardDiff_error_le hh hψ1 hψ2 hM2 (hasDerivAt_neumann_ray hu)
/-- **Sharp quadratic witness for Neumann forward difference**: `|error| = |h|` for `h ≠ 0`. -/
theorem exists_neumannForwardDiff_sharp_witness {h : ℝ} (hh : h ≠ 0) :
    let u : (Fin 1 → ℝ) → ℝ := fun x ↦ (x 0) ^ 2
    let x₀ : Fin 1 → ℝ := fun _ ↦ 1
    let n : Fin 1 → ℝ := fun _ ↦ 1
    fderiv ℝ u x₀ n = 2 ∧ |neumannForwardDiff u n h x₀ - fderiv ℝ u x₀ n| = |h| := by
  intro u x₀ n
  have hu : DifferentiableAt ℝ u x₀ := (differentiableAt_pi.mp differentiableAt_id 0).pow 2
  have hline : HasDerivAt (fun s : ℝ ↦ u (x₀ - s • n)) (-2) 0 :=
    (((hasDerivAt_const (0 : ℝ) (1 : ℝ)).sub (hasDerivAt_id 0)).pow 2 |>.congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ ↦ by simp [u, x₀, n])).congr_deriv (by simp)
  have hfd : fderiv ℝ u x₀ n = 2 := neg_inj.mp ((hasDerivAt_neumann_ray (n := n) hu).unique hline)
  have hdiff : neumannForwardDiff u n h x₀ - 2 = -h := by
    rw [neumannForwardDiff_apply]; simp [u, x₀, n]; field_simp; ring
  exact ⟨hfd, by rw [hfd, hdiff, abs_neg]⟩
end NonlinearAndNeumann

/-! ### 5. Characteristic-Based Discontinuity & Peak Tracking (Section 3.1) -/
section DiscontinuityAndPeakTracking
section FlowTransport
variable {X : Type*} [TopologicalSpace X] (Φ : X ≃ₜ X)
  {u₀ u : X → ℝ} (hflow : ∀ y, u (Φ y) = u₀ y)
include hflow
/-- Continuity equivalence along any homeomorphic characteristic flow map `Φ : X ≃ₜ X`. -/
theorem continuousAt_along_char_flow (x₀ : X) : ContinuousAt u₀ x₀ ↔ ContinuousAt u (Φ x₀) :=
  ⟨fun h ↦ ((by simpa using h : ContinuousAt u₀ (Φ.symm (Φ x₀))).comp
      Φ.symm.continuous.continuousAt).congr (Filter.Eventually.of_forall fun z ↦ by
      change u₀ (Φ.symm z) = u z; rw [← hflow (Φ.symm z), Φ.apply_symm_apply]),
   fun h ↦ (h.comp Φ.continuous.continuousAt).congr (Filter.Eventually.of_forall hflow)⟩
/-- **Jump discontinuity tracking along characteristics (Section 3.1, lines 180--185)**. -/
theorem not_continuousAt_along_char_flow (x₀ : X) : ¬ ContinuousAt u₀ x₀ ↔
    ¬ ContinuousAt u (Φ x₀) := not_congr (continuousAt_along_char_flow Φ hflow x₀)
/-- **Offset sampling away from transported jumps (Section 3.1, lines 178--184)**. -/
theorem continuousAt_away_from_char_jump {Γ₀ : Set X} (hΓ : ∀ y, ¬ ContinuousAt u₀ y → y ∈ Γ₀)
    {z : X} (hz : z ∉ Φ '' Γ₀) : ContinuousAt u z := by
  by_contra hdis; exact hz ⟨Φ.symm z, hΓ _ ((not_continuousAt_along_char_flow Φ hflow
    (Φ.symm z)).mpr (by simpa using hdis)), Φ.apply_symm_apply z⟩
/-- **Local extremum tracking along characteristics (Section 3.1, line 192)**. -/
theorem isLocalMax_along_char_flow (x₀ : X) : IsLocalMax u₀ x₀ ↔ IsLocalMax u (Φ x₀) :=
  ⟨fun h ↦ ((by simpa using (Φ.symm.continuous.continuousAt (x := Φ x₀)).tendsto :
      Filter.Tendsto Φ.symm (𝓝 (Φ x₀)) (𝓝 x₀)).eventually h).mono fun z hz ↦ by
    simpa only [← hflow (Φ.symm z), Φ.apply_symm_apply, ← hflow x₀] using hz,
   fun h ↦ (Φ.continuous.continuousAt.tendsto.eventually h).mono fun y hy ↦ by
    change u₀ y ≤ u₀ x₀; simpa [hflow y, hflow x₀] using hy⟩
/-- **Strict local peak tracking along characteristics (Section 3.1, line 192)**. -/
theorem isStrictLocalMax_along_char_flow (x₀ : X) :
    (∀ᶠ y in 𝓝[≠] x₀, u₀ y < u₀ x₀) ↔ (∀ᶠ z in 𝓝[≠] (Φ x₀), u z < u (Φ x₀)) := by
  rw [eventually_nhdsWithin_iff, eventually_nhdsWithin_iff]
  exact ⟨fun h ↦ ((by simpa using (Φ.symm.continuous.continuousAt (x := Φ x₀)).tendsto :
      Filter.Tendsto Φ.symm (𝓝 (Φ x₀)) (𝓝 x₀)).eventually h).mono fun z hz hzne ↦ by
    have hlt := hz fun heq ↦ hzne (show z = Φ x₀ by rw [← heq, Φ.apply_symm_apply])
    rw [← hflow (Φ.symm z), Φ.apply_symm_apply] at hlt; simpa [hflow x₀] using hlt,
   fun h ↦ (Φ.continuous.continuousAt.tendsto.eventually h).mono fun y hy hyne ↦ by
    simpa [hflow y, hflow x₀] using hy (Φ.injective.ne hyne)⟩
end FlowTransport
private lemma rot2DCharFlow_continuous (s : ℝ) : Continuous (rot2DCharFlow s) :=
  continuous_pi fun i ↦ by simp only [rot2DCharFlow_apply]; fin_cases i <;> fun_prop
/-- The 2D rigid-body rotation flow `rot2DCharFlow s` packaged as a homeomorphism. -/
def rot2DCharFlowHomeomorph (s : ℝ) : (Fin 2 → ℝ) ≃ₜ (Fin 2 → ℝ) where
  toFun := rot2DCharFlow s; invFun := rot2DCharFlow (-s)
  left_inv x := by rw [rot2DCharFlow_add, neg_add_cancel, rot2DCharFlow_zero]
  right_inv x := by rw [rot2DCharFlow_add, add_neg_cancel, rot2DCharFlow_zero]
  continuous_toFun := rot2DCharFlow_continuous s; continuous_invFun := rot2DCharFlow_continuous (-s)
/-- **Section 3.1 concrete witnesses on 2D rigid rotation**: square-pulse boundary discontinuity
at `(1.3, 1)` and narrow Gaussian peak at `(1, 0)` transport along `rot2DCharFlow s`. -/
theorem rot2D_discontinuity_and_peak_witness (s : ℝ) :
    let Φ := rot2DCharFlowHomeomorph s
    let u₀ : (Fin 2 → ℝ) → ℝ := fun x ↦ if |x 0 - 1| ≤ 0.3 ∧ |x 1 - 1| ≤ 0.3 then 1 else 0
    let u : (Fin 2 → ℝ) → ℝ := fun x ↦ u₀ (Φ.symm x)
    let g₀ : (Fin 2 → ℝ) → ℝ := fun x ↦ Real.exp (-20 * ((x 0 - 1) ^ 2 + (x 1) ^ 2))
    let g : (Fin 2 → ℝ) → ℝ := fun x ↦ g₀ (Φ.symm x)
    ¬ ContinuousAt u (Φ ![1.3, 1]) ∧ IsLocalMax g (Φ ![1, 0]) ∧
      (∀ᶠ z in 𝓝[≠] (Φ ![1, 0]), g z < g (Φ ![1, 0])) := by
  intro Φ u₀ u g₀ g
  have hg_flow (y) : g (Φ y) = g₀ y := by simp [g]
  have hdisc0 : ¬ ContinuousAt u₀ ![1.3, 1] := fun hcont ↦ by
    have h1 : Filter.Tendsto (fun ε : ℝ ↦ (1.3 : ℝ) + ε) (𝓝 (0 : ℝ)) (𝓝 ((1.3 : ℝ) + 0)) :=
      (continuousAt_const.add continuousAt_id).tendsto
    have htend : Filter.Tendsto (fun ε : ℝ ↦ (![1.3 + ε, 1] : Fin 2 → ℝ)) (𝓝[>] 0) (𝓝 ![1.3, 1]) :=
      tendsto_pi_nhds.mpr (Fin.forall_fin_two.mpr
        ⟨(add_zero (1.3 : ℝ) ▸ h1).mono_left nhdsWithin_le_nhds, tendsto_const_nhds⟩)
    obtain ⟨ε, h05, hpos⟩ := ((htend.eventually (hcont.tendsto.eventually (Ioi_mem_nhds
      (by norm_num [u₀] : (0.5 : ℝ) < u₀ ![1.3, 1])))).and eventually_mem_nhdsWithin).exists
    have hzero : u₀ ![1.3 + ε, 1] = 0 := ite_eq_right_iff.mpr fun h ↦ by
      have hle := abs_le.mp h.1; simp at hle; linarith [mem_Ioi.mp hpos]
    linarith
  have hg_strict (y : Fin 2 → ℝ) (hy : y ≠ ![1, 0]) : g₀ y < g₀ ![1, 0] := by
    have hpos : 0 < (y 0 - 1) ^ 2 + (y 1) ^ 2 := by
      by_contra hle; push Not at hle
      exact hy (funext fun i ↦ by
        fin_cases i <;> simp <;> nlinarith [sq_nonneg (y 0 - 1), sq_nonneg (y 1)])
    simpa [g₀] using Real.exp_lt_exp.mpr (by linarith)
  exact ⟨(not_continuousAt_along_char_flow Φ (fun y ↦ by simp [u]) ![1.3, 1]).mp hdisc0,
    (isLocalMax_along_char_flow Φ hg_flow ![1, 0]).mp (Filter.Eventually.of_forall fun y ↦ by
      by_cases hy : y = ![1, 0] <;> [simp [hy]; exact (hg_strict y hy).le]),
    (isStrictLocalMax_along_char_flow Φ hg_flow ![1, 0]).mp
      (eventually_nhdsWithin_iff.mpr (Filter.Eventually.of_forall hg_strict))⟩
end DiscontinuityAndPeakTracking
end Papers.arxiv_2601_20978
