module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicholas Gismondi, Kunyi, Ma, Mandon
   Pathak, Alexandru F. Radu, "Non-unique solutions to the periodic gKdV equation",
   arXiv:2606.06916, https://arxiv.org/abs/2606.06916. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2606_06916.Defs

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.ContinuousMap.Compact
import TauCeti.Analysis.Fourier.AddCircle

/-!
# Weighted Wiener Spaces and Kato–Ponce Product Estimates

Formalizes Section 2.1 (`sec:wws`, L566–770) of `arXiv:2606.06916`: homogeneous and inhomogeneous
spatial and spacetime weighted Wiener spaces $\dot{\mathbb{A}}^s$, $\dot{\mathbb{A}}^s_{x,t}$,
$\mathbb{A}^s$, $\mathbb{A}^s_{x,t}$, strict inclusion
$\dot{\mathbb{A}}^s_{x,t} \subsetneq C_t^0 \dot{\mathbb{A}}^s_x$, Peetre's inequality,
Lemma 2.5, the algebra property of $\mathbb{A}^0_{x,t}$,
rapid Fourier decay, and product-to-convolution identities for smooth periodic and spacetime
functions.

## Formalization Notes

None in this module.
-/

public section
noncomputable section

open Complex MeasureTheory AddCircle Set Filter Topology
open scoped ContDiff

namespace Papers.arxiv_2606_06916

private theorem summable_le_and_tsum {α : Type*} (f : α → ℝ) {g : α → ℝ}
    (hf0 : ∀ x, 0 ≤ f x) (hle : ∀ x, f x ≤ g x) (hg : Summable g) :
    Summable f ∧ ∑' x, f x ≤ ∑' x, g x :=
  let hf := Summable.of_nonneg_of_le hf0 hle hg; ⟨hf, Summable.tsum_le_tsum hle hf hg⟩

/-! ### 1. Japanese Bracket -/

/-- The Japanese bracket $\langle \xi \rangle = \sqrt{1 + \xi^2}$ on integer frequencies. -/
def japaneseBracket (ξ : ℤ) : ℝ := Real.sqrt (1 + (ξ : ℝ) ^ 2)
theorem japaneseBracket_def (ξ : ℤ) : japaneseBracket ξ = Real.sqrt (1 + (ξ : ℝ) ^ 2) := by rfl
theorem japaneseBracket_pos (ξ : ℤ) : 0 < japaneseBracket ξ := Real.sqrt_pos.mpr (by positivity)
theorem japaneseBracket_nonneg (ξ : ℤ) : 0 ≤ japaneseBracket ξ := (japaneseBracket_pos ξ).le
theorem one_le_japaneseBracket (ξ : ℤ) : 1 ≤ japaneseBracket ξ :=
  Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg (ξ : ℝ)])
@[simp] theorem japaneseBracket_neg (ξ : ℤ) : japaneseBracket (-ξ) = japaneseBracket ξ := by
  simp [japaneseBracket]
theorem abs_le_japaneseBracket (ξ : ℤ) : |(ξ : ℝ)| ≤ japaneseBracket ξ :=
  Real.le_sqrt_of_sq_le (by rw [sq_abs]; linarith)
theorem japaneseBracket_le_one_add_abs (ξ : ℤ) : japaneseBracket ξ ≤ 1 + |(ξ : ℝ)| :=
  Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith [sq_abs (ξ : ℝ), abs_nonneg (ξ : ℝ)]⟩
theorem one_add_abs_le_sqrt_two_mul_japaneseBracket (ξ : ℤ) :
    1 + |(ξ : ℝ)| ≤ Real.sqrt 2 * japaneseBracket ξ := by
  rw [japaneseBracket, ← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
  exact Real.le_sqrt_of_sq_le (by nlinarith [sq_abs (ξ : ℝ), sq_nonneg (1 - |(ξ : ℝ)|)])

/-! ### 2. Weighted Wiener Spaces and Basic Norm Properties -/

/-- Homogeneous weighted Wiener space $\dot{\mathbb{A}}^s(\mathbb{T})$. -/
def MemDotWiener (s : ℝ) (c : ℤ → ℂ) : Prop :=
  Summable fun ξ : ℤ ↦ if ξ = 0 then (0 : ℝ) else |(ξ : ℝ)| ^ s * ‖c ξ‖
/-- Homogeneous weighted Wiener seminorm $\|f\|_{\dot{\mathbb{A}}^s}$. -/
def dotWienerNorm (s : ℝ) (c : ℤ → ℂ) : ℝ :=
  ∑' ξ : ℤ, if ξ = 0 then (0 : ℝ) else |(ξ : ℝ)| ^ s * ‖c ξ‖
/-- Spacetime homogeneous weighted Wiener space $\dot{\mathbb{A}}^s_{x,t}$. -/
def MemDotWienerST (s : ℝ) (u : TimeCoeff) : Prop :=
  Summable fun ξ : ℤ ↦ if ξ = 0 then (0 : ℝ) else |(ξ : ℝ)| ^ s * ‖u ξ‖
/-- Spacetime homogeneous weighted Wiener seminorm $\|u\|_{\dot{\mathbb{A}}^s_{x,t}}$. -/
def dotWienerSTNorm (s : ℝ) (u : TimeCoeff) : ℝ :=
  ∑' ξ : ℤ, if ξ = 0 then (0 : ℝ) else |(ξ : ℝ)| ^ s * ‖u ξ‖
/-- Continuous-in-time homogeneous Wiener norm $\|u\|_{C_t^0 \dot{\mathbb{A}}^s_x}$. -/
def dotWienerSupNorm (s : ℝ) (u : TimeCoeff) : ℝ :=
  ⨆ t : TimeIcc, dotWienerNorm s (fun ξ ↦ u ξ t)
/-- Inhomogeneous weighted Wiener space $\mathbb{A}^s(\mathbb{T})$. -/
def MemWiener (s : ℝ) (c : ℤ → ℂ) : Prop := Summable fun ξ : ℤ ↦ japaneseBracket ξ ^ s * ‖c ξ‖
/-- Inhomogeneous weighted Wiener norm $\|f\|_{\mathbb{A}^s}$. -/
def wienerNorm (s : ℝ) (c : ℤ → ℂ) : ℝ := ∑' ξ : ℤ, japaneseBracket ξ ^ s * ‖c ξ‖
/-- Spacetime inhomogeneous weighted Wiener space $\mathbb{A}^s_{x,t}$. -/
def MemWienerST (s : ℝ) (u : TimeCoeff) : Prop :=
  Summable fun ξ : ℤ ↦ japaneseBracket ξ ^ s * ‖u ξ‖
/-- Spacetime inhomogeneous weighted Wiener norm $\|u\|_{\mathbb{A}^s_{x,t}}$. -/
def wienerSTNorm (s : ℝ) (u : TimeCoeff) : ℝ := ∑' ξ : ℤ, japaneseBracket ξ ^ s * ‖u ξ‖

section WienerAPI
variable {s s₁ s₂ : ℝ} {c c₁ c₂ : ℤ → ℂ} {u u₁ u₂ : TimeCoeff}

theorem memDotWiener_def (s : ℝ) (c : ℤ → ℂ) : MemDotWiener s c ↔
    Summable fun ξ : ℤ ↦ if ξ = 0 then (0 : ℝ) else |(ξ : ℝ)| ^ s * ‖c ξ‖ := by rfl
theorem dotWienerNorm_def (s : ℝ) (c : ℤ → ℂ) : dotWienerNorm s c =
    ∑' ξ : ℤ, if ξ = 0 then (0 : ℝ) else |(ξ : ℝ)| ^ s * ‖c ξ‖ := by rfl
theorem memDotWienerST_def (s : ℝ) (u : TimeCoeff) : MemDotWienerST s u ↔
    Summable fun ξ : ℤ ↦ if ξ = 0 then (0 : ℝ) else |(ξ : ℝ)| ^ s * ‖u ξ‖ := by rfl
theorem dotWienerSTNorm_def (s : ℝ) (u : TimeCoeff) : dotWienerSTNorm s u =
    ∑' ξ : ℤ, if ξ = 0 then (0 : ℝ) else |(ξ : ℝ)| ^ s * ‖u ξ‖ := by rfl
theorem dotWienerSupNorm_def (s : ℝ) (u : TimeCoeff) :
    dotWienerSupNorm s u = ⨆ t : TimeIcc, dotWienerNorm s (fun ξ ↦ u ξ t) := by rfl
theorem memWiener_def (s : ℝ) (c : ℤ → ℂ) :
    MemWiener s c ↔ Summable fun ξ : ℤ ↦ japaneseBracket ξ ^ s * ‖c ξ‖ := by rfl
theorem wienerNorm_def (s : ℝ) (c : ℤ → ℂ) :
    wienerNorm s c = ∑' ξ : ℤ, japaneseBracket ξ ^ s * ‖c ξ‖ := by rfl
theorem memWienerST_def (s : ℝ) (u : TimeCoeff) :
    MemWienerST s u ↔ Summable fun ξ : ℤ ↦ japaneseBracket ξ ^ s * ‖u ξ‖ := by rfl
theorem wienerSTNorm_def (s : ℝ) (u : TimeCoeff) :
    wienerSTNorm s u = ∑' ξ : ℤ, japaneseBracket ξ ^ s * ‖u ξ‖ := by rfl

theorem dotWienerNorm_nonneg (s : ℝ) (c : ℤ → ℂ) : 0 ≤ dotWienerNorm s c :=
  tsum_nonneg fun _ ↦ by split_ifs <;> positivity
theorem dotWienerSTNorm_nonneg (s : ℝ) (u : TimeCoeff) : 0 ≤ dotWienerSTNorm s u :=
  tsum_nonneg fun _ ↦ by split_ifs <;> positivity
theorem dotWienerSupNorm_nonneg (s : ℝ) (u : TimeCoeff) : 0 ≤ dotWienerSupNorm s u :=
  Real.iSup_nonneg fun t ↦ dotWienerNorm_nonneg s (fun ξ ↦ u ξ t)
theorem wienerNorm_nonneg (s : ℝ) (c : ℤ → ℂ) : 0 ≤ wienerNorm s c :=
  tsum_nonneg fun ξ ↦ mul_nonneg (Real.rpow_nonneg (japaneseBracket_nonneg ξ) s) (norm_nonneg _)
theorem wienerSTNorm_nonneg (s : ℝ) (u : TimeCoeff) : 0 ≤ wienerSTNorm s u :=
  tsum_nonneg fun ξ ↦ mul_nonneg (Real.rpow_nonneg (japaneseBracket_nonneg ξ) s) (norm_nonneg _)
@[simp] theorem dotWienerSTNorm_zero (s : ℝ) : dotWienerSTNorm s (0 : TimeCoeff) = 0 := by
  simp [dotWienerSTNorm]
theorem memDotWienerST_zero (s : ℝ) : MemDotWienerST s (0 : TimeCoeff) := by
  simp [MemDotWienerST, summable_zero]

private theorem weighted_add_aux {E : Type*} [NormedAddCommGroup E] {w : ℤ → ℝ}
    (hw : ∀ ξ, 0 ≤ w ξ) {f g : ℤ → E} (hf : Summable fun ξ ↦ w ξ * ‖f ξ‖)
    (hg : Summable fun ξ ↦ w ξ * ‖g ξ‖) :
    Summable (fun ξ ↦ w ξ * ‖(f + g) ξ‖) ∧
      (∑' ξ, w ξ * ‖(f + g) ξ‖) ≤ (∑' ξ, w ξ * ‖f ξ‖) + ∑' ξ, w ξ * ‖g ξ‖ := by
  rw [← hf.tsum_add hg]; exact summable_le_and_tsum _ (fun ξ ↦ mul_nonneg (hw ξ) (norm_nonneg _))
    (fun ξ ↦ by rw [← mul_add]; exact mul_le_mul_of_nonneg_left (norm_add_le _ _) (hw ξ))
    (hf.add hg)

private theorem dot_add_aux {E : Type*} [NormedAddCommGroup E] {f g : ℤ → E}
    (hf : Summable fun ξ : ℤ ↦ if ξ = 0 then (0 : ℝ) else |(ξ : ℝ)| ^ s * ‖f ξ‖)
    (hg : Summable fun ξ : ℤ ↦ if ξ = 0 then (0 : ℝ) else |(ξ : ℝ)| ^ s * ‖g ξ‖) :
    Summable (fun ξ : ℤ ↦ if ξ = 0 then (0 : ℝ) else |(ξ : ℝ)| ^ s * ‖(f + g) ξ‖) ∧
      (∑' ξ : ℤ, if ξ = 0 then (0 : ℝ) else |(ξ : ℝ)| ^ s * ‖(f + g) ξ‖) ≤
        (∑' ξ : ℤ, if ξ = 0 then (0 : ℝ) else |(ξ : ℝ)| ^ s * ‖f ξ‖) +
          ∑' ξ : ℤ, if ξ = 0 then (0 : ℝ) else |(ξ : ℝ)| ^ s * ‖g ξ‖ := by
  have h : ∀ k : ℤ → E, (fun ξ : ℤ ↦ if ξ = 0 then (0 : ℝ) else |(ξ : ℝ)| ^ s * ‖k ξ‖) =
      fun ξ : ℤ ↦ (if ξ = 0 then (0 : ℝ) else |(ξ : ℝ)| ^ s) * ‖k ξ‖ :=
    fun _ ↦ funext fun _ ↦ by split_ifs <;> simp
  rw [h f] at hf; rw [h g] at hg; simp only [h]
  exact weighted_add_aux (fun _ ↦ by split_ifs <;> positivity) hf hg

theorem memDotWiener_add (h₁ : MemDotWiener s c₁) (h₂ : MemDotWiener s c₂) :
    MemDotWiener s (c₁ + c₂) := (dot_add_aux h₁ h₂).1
theorem dotWienerNorm_add_le (h₁ : MemDotWiener s c₁) (h₂ : MemDotWiener s c₂) :
    dotWienerNorm s (c₁ + c₂) ≤ dotWienerNorm s c₁ + dotWienerNorm s c₂ := (dot_add_aux h₁ h₂).2
theorem memDotWienerST_add (h₁ : MemDotWienerST s u₁) (h₂ : MemDotWienerST s u₂) :
    MemDotWienerST s (u₁ + u₂) := (dot_add_aux h₁ h₂).1
theorem dotWienerSTNorm_add_le (h₁ : MemDotWienerST s u₁) (h₂ : MemDotWienerST s u₂) :
    dotWienerSTNorm s (u₁ + u₂) ≤ dotWienerSTNorm s u₁ + dotWienerSTNorm s u₂ :=
  (dot_add_aux h₁ h₂).2
theorem memWiener_add (h₁ : MemWiener s c₁) (h₂ : MemWiener s c₂) : MemWiener s (c₁ + c₂) :=
  (weighted_add_aux (fun ξ ↦ Real.rpow_nonneg (japaneseBracket_nonneg ξ) s) h₁ h₂).1
theorem wienerNorm_add_le (h₁ : MemWiener s c₁) (h₂ : MemWiener s c₂) :
    wienerNorm s (c₁ + c₂) ≤ wienerNorm s c₁ + wienerNorm s c₂ :=
  (weighted_add_aux (fun ξ ↦ Real.rpow_nonneg (japaneseBracket_nonneg ξ) s) h₁ h₂).2
theorem memWienerST_add (h₁ : MemWienerST s u₁) (h₂ : MemWienerST s u₂) :
    MemWienerST s (u₁ + u₂) :=
  (weighted_add_aux (fun ξ ↦ Real.rpow_nonneg (japaneseBracket_nonneg ξ) s) h₁ h₂).1
theorem wienerSTNorm_add_le (h₁ : MemWienerST s u₁) (h₂ : MemWienerST s u₂) :
    wienerSTNorm s (u₁ + u₂) ≤ wienerSTNorm s u₁ + wienerSTNorm s u₂ :=
  (weighted_add_aux (fun ξ ↦ Real.rpow_nonneg (japaneseBracket_nonneg ξ) s) h₁ h₂).2

theorem memDotWienerST_smul {𝕜 : Type*} [NormedField 𝕜] [NormedSpace 𝕜 ℂ]
    (a : 𝕜) (hu : MemDotWienerST s u) : MemDotWienerST s (a • u) :=
  (hu.mul_left ‖a‖).congr fun _ ↦ by split_ifs <;> [simp; (rw [Pi.smul_apply, norm_smul]; ring)]
theorem dotWienerSTNorm_smul {𝕜 : Type*} [NormedField 𝕜] [NormedSpace 𝕜 ℂ]
    (a : 𝕜) (s : ℝ) (u : TimeCoeff) : dotWienerSTNorm s (a • u) = ‖a‖ * dotWienerSTNorm s u := by
  rw [dotWienerSTNorm, dotWienerSTNorm, ← tsum_mul_left]
  exact tsum_congr fun _ ↦ by split_ifs <;> [simp; (rw [Pi.smul_apply, norm_smul]; ring)]
theorem memWienerST_smul {𝕜 : Type*} [NormedField 𝕜] [NormedSpace 𝕜 ℂ]
    (a : 𝕜) (hu : MemWienerST s u) : MemWienerST s (a • u) :=
  (hu.mul_left ‖a‖).congr fun _ ↦ by rw [Pi.smul_apply, norm_smul]; ring
theorem wienerSTNorm_smul {𝕜 : Type*} [NormedField 𝕜] [NormedSpace 𝕜 ℂ]
    (a : 𝕜) (s : ℝ) (u : TimeCoeff) : wienerSTNorm s (a • u) = ‖a‖ * wienerSTNorm s u := by
  rw [wienerSTNorm, wienerSTNorm, ← tsum_mul_left]
  exact tsum_congr fun _ ↦ by rw [Pi.smul_apply, norm_smul]; ring
theorem wienerSTNorm_mul_timeFun_le (h : C(TimeIcc, ℂ)) (hu : MemWienerST s u) :
    MemWienerST s (fun ξ ↦ h * u ξ) ∧
      wienerSTNorm s (fun ξ ↦ h * u ξ) ≤ ‖h‖ * wienerSTNorm s u := by
  rw [wienerSTNorm, wienerSTNorm, ← tsum_mul_left]
  exact summable_le_and_tsum _
    (fun ξ ↦ mul_nonneg (Real.rpow_nonneg (japaneseBracket_nonneg ξ) s) (norm_nonneg _))
    (fun ξ ↦ (mul_le_mul_of_nonneg_left (norm_mul_le h (u ξ))
      (Real.rpow_nonneg (japaneseBracket_nonneg ξ) s)).trans_eq (by ring)) (hu.mul_left ‖h‖)

private theorem dotWienerST_finset_sum_aux {ι : Type*} (I : Finset ι) {f : ι → TimeCoeff}
    (hf : ∀ i ∈ I, MemDotWienerST s (f i)) : MemDotWienerST s (∑ i ∈ I, f i) ∧
      dotWienerSTNorm s (∑ i ∈ I, f i) ≤ ∑ i ∈ I, dotWienerSTNorm s (f i) := by
  classical
  induction I using Finset.induction_on with
  | empty => exact ⟨by simpa using memDotWienerST_zero s, by simp⟩
  | @insert a I ha ih =>
    have hI := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have ha' := hf a (Finset.mem_insert_self a I); rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact ⟨memDotWienerST_add ha' hI.1,
      (dotWienerSTNorm_add_le ha' hI.1).trans (add_le_add le_rfl hI.2)⟩
theorem memDotWienerST_finset_sum {ι : Type*} (I : Finset ι) {f : ι → TimeCoeff}
    (hf : ∀ i ∈ I, MemDotWienerST s (f i)) : MemDotWienerST s (∑ i ∈ I, f i) :=
  (dotWienerST_finset_sum_aux I hf).1
theorem dotWienerSTNorm_finset_sum_le {ι : Type*} (I : Finset ι) {f : ι → TimeCoeff}
    (hf : ∀ i ∈ I, MemDotWienerST s (f i)) :
    dotWienerSTNorm s (∑ i ∈ I, f i) ≤ ∑ i ∈ I, dotWienerSTNorm s (f i) :=
  (dotWienerST_finset_sum_aux I hf).2
theorem dotWienerNorm_of_zero_mode_only (hc : ∀ ξ ≠ 0, c ξ = 0) : dotWienerNorm s c = 0 := by
  rw [dotWienerNorm, show (fun ξ : ℤ ↦ if ξ = 0 then (0 : ℝ) else |(ξ : ℝ)| ^ s * ‖c ξ‖) =
    fun _ ↦ 0 from funext fun ξ ↦ by split_ifs with hξ <;> simp [hc, hξ], tsum_zero]
theorem dotWienerSTNorm_of_zero_mode_only (hu : ∀ ξ ≠ 0, u ξ = 0) : dotWienerSTNorm s u = 0 := by
  rw [dotWienerSTNorm, show (fun ξ : ℤ ↦ if ξ = 0 then (0 : ℝ) else |(ξ : ℝ)| ^ s * ‖u ξ‖) =
    fun _ ↦ 0 from funext fun ξ ↦ by split_ifs with hξ <;> simp [hu, hξ], tsum_zero]

private theorem dot_mono_aux {E : Type*} [NormedAddCommGroup E] (h : s₁ ≤ s₂) {f : ℤ → E}
    (hf : Summable fun ξ : ℤ ↦ if ξ = 0 then (0 : ℝ) else |(ξ : ℝ)| ^ s₂ * ‖f ξ‖) :
    Summable (fun ξ : ℤ ↦ if ξ = 0 then (0 : ℝ) else |(ξ : ℝ)| ^ s₁ * ‖f ξ‖) ∧
      (∑' ξ : ℤ, if ξ = 0 then (0 : ℝ) else |(ξ : ℝ)| ^ s₁ * ‖f ξ‖) ≤
        ∑' ξ : ℤ, if ξ = 0 then (0 : ℝ) else |(ξ : ℝ)| ^ s₂ * ‖f ξ‖ :=
  summable_le_and_tsum _ (fun _ ↦ by split_ifs <;> positivity) (fun ξ ↦ by
    split_ifs with hξ <;> [exact le_rfl; exact mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast Int.one_le_abs hξ) h) (norm_nonneg _)])
    hf
theorem memDotWienerST_mono (h : s₁ ≤ s₂) (hu : MemDotWienerST s₂ u) : MemDotWienerST s₁ u :=
  (dot_mono_aux h hu).1
theorem dotWienerSTNorm_mono (h : s₁ ≤ s₂) (hu : MemDotWienerST s₂ u) :
    dotWienerSTNorm s₁ u ≤ dotWienerSTNorm s₂ u := (dot_mono_aux h hu).2

private theorem dot_le_wiener_aux {E : Type*} [NormedAddCommGroup E] (hs : 0 ≤ s) {f : ℤ → E}
    (hf : Summable fun ξ : ℤ ↦ japaneseBracket ξ ^ s * ‖f ξ‖) :
    Summable (fun ξ : ℤ ↦ if ξ = 0 then (0 : ℝ) else |(ξ : ℝ)| ^ s * ‖f ξ‖) ∧
      (∑' ξ : ℤ, if ξ = 0 then (0 : ℝ) else |(ξ : ℝ)| ^ s * ‖f ξ‖) ≤
        ∑' ξ : ℤ, japaneseBracket ξ ^ s * ‖f ξ‖ :=
  summable_le_and_tsum _ (fun _ ↦ by split_ifs <;> positivity) (fun ξ ↦ by
    split_ifs <;>
      [exact mul_nonneg (Real.rpow_nonneg (japaneseBracket_nonneg ξ) s) (norm_nonneg _);
       exact mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow (abs_nonneg _) (abs_le_japaneseBracket ξ) hs) (norm_nonneg _)]) hf
theorem memDotWiener_of_memWiener (hs : 0 ≤ s) (hc : MemWiener s c) : MemDotWiener s c :=
  (dot_le_wiener_aux hs hc).1
theorem dotWienerNorm_le_wienerNorm (hs : 0 ≤ s) (hc : MemWiener s c) :
    dotWienerNorm s c ≤ wienerNorm s c := (dot_le_wiener_aux hs hc).2
theorem memDotWienerST_of_memWienerST (hs : 0 ≤ s) (hu : MemWienerST s u) : MemDotWienerST s u :=
  (dot_le_wiener_aux hs hu).1
theorem dotWienerSTNorm_le_wienerSTNorm (hs : 0 ≤ s) (hu : MemWienerST s u) :
    dotWienerSTNorm s u ≤ wienerSTNorm s u := (dot_le_wiener_aux hs hu).2

private theorem dotSobolev_of_dotWiener_aux (hc : MemDotWiener s c) :
    MemDotSobolev s c ∧ dotSobolevNormSq s c ≤ dotWienerNorm s c ^ 2 := by
  have hsq : ∀ ξ : ℤ, (if ξ = 0 then (0 : ℝ) else |(ξ : ℝ)| ^ (2 * s) * ‖c ξ‖ ^ 2) =
      (if ξ = 0 then (0 : ℝ) else |(ξ : ℝ)| ^ s * ‖c ξ‖) ^ 2 := fun ξ ↦ by
    split_ifs <;> [simp; rw [mul_pow, ← Real.rpow_natCast (|(ξ : ℝ)| ^ s),
      ← Real.rpow_mul (abs_nonneg _), Nat.cast_ofNat, mul_comm s]]
  have hle : ∀ ξ : ℤ, (if ξ = 0 then (0 : ℝ) else |(ξ : ℝ)| ^ s * ‖c ξ‖) ^ 2 ≤
      dotWienerNorm s c * (if ξ = 0 then (0 : ℝ) else |(ξ : ℝ)| ^ s * ‖c ξ‖) := fun ξ ↦ by
    rw [sq]; exact mul_le_mul_of_nonneg_right
      (hc.le_tsum ξ fun _ _ ↦ by split_ifs <;> positivity) (by split_ifs <;> positivity)
  obtain ⟨hsum, hts⟩ := summable_le_and_tsum _ (fun _ ↦ sq_nonneg _) hle (hc.mul_left _)
  refine ⟨by rw [memDotSobolev_def]; simpa only [hsq] using hsum, ?_⟩
  rw [dotSobolevNormSq_def, tsum_congr hsq]; exact hts.trans_eq (by rw [tsum_mul_left, sq]; rfl)
/-- Embedding $\dot{\mathbb{A}}^s(\mathbb{T}) \hookrightarrow \dot{H}^s(\mathbb{T})$. -/
theorem memDotSobolev_of_memDotWiener (hc : MemDotWiener s c) : MemDotSobolev s c :=
  (dotSobolev_of_dotWiener_aux hc).1
/-- Contractive norm embedding $\|f\|_{\dot{H}^s} \le \|f\|_{\dot{\mathbb{A}}^s}$. -/
theorem dotSobolevNorm_le_dotWienerNorm (hc : MemDotWiener s c) :
    dotSobolevNorm s c ≤ dotWienerNorm s c := by
  rw [dotSobolevNorm_def, ← Real.sqrt_sq (dotWienerNorm_nonneg s c)]
  exact Real.sqrt_le_sqrt (dotSobolev_of_dotWiener_aux hc).2

/-- For `s > 1`, the $p$-series $\sum_{\xi \neq 0} |\xi|^{-s}$ converges. -/
theorem summable_abs_int_rpow_neg (hs : 1 < s) :
    Summable fun ξ : ℤ ↦ if ξ = 0 then (0 : ℝ) else |(ξ : ℝ)| ^ (-s) :=
  (Real.summable_abs_int_rpow hs).congr fun ξ ↦ by
    split_ifs with hξ <;> [simp [hξ, Real.zero_rpow (show (-s : ℝ) ≠ 0 by linarith)]; rfl]
/-- Uniform frequency bound gives $\dot{\mathbb{A}}^{-s}_{x,t}$ control for `s > 1`. -/
theorem dotWienerSTNorm_le_const_mul_sup_norm {M : ℝ} (hs : 1 < s) (hu : ∀ ξ ≠ 0, ‖u ξ‖ ≤ M) :
    MemDotWienerST (-s) u ∧
      dotWienerSTNorm (-s) u ≤ (∑' ξ : ℤ, if ξ = 0 then (0 : ℝ) else |(ξ : ℝ)| ^ (-s)) * M := by
  rw [dotWienerSTNorm, ← tsum_mul_right]
  exact summable_le_and_tsum _ (fun _ ↦ by split_ifs <;> positivity) (fun ξ ↦ by
    split_ifs with hξ <;> [simp; exact mul_le_mul_of_nonneg_left (hu ξ hξ) (by positivity)])
    ((summable_abs_int_rpow_neg hs).mul_right M)
end WienerAPI

/-! ### 3. Continuous Embedding and Strict Inclusion -/

private theorem dotWiener_eval_aux {s : ℝ} {u : TimeCoeff} (hu : MemDotWienerST s u)
    (t : TimeIcc) :
    MemDotWiener s (fun ξ ↦ u ξ t) ∧ dotWienerNorm s (fun ξ ↦ u ξ t) ≤ dotWienerSTNorm s u :=
  summable_le_and_tsum _ (fun _ ↦ by split_ifs <;> positivity) (fun ξ ↦ by
    split_ifs <;> [exact le_rfl;
      exact mul_le_mul_of_nonneg_left (ContinuousMap.norm_coe_le_norm (u ξ) t) (by positivity)]) hu
theorem memDotWiener_eval_of_memDotWienerST {s : ℝ} {u : TimeCoeff} (hu : MemDotWienerST s u)
    (t : TimeIcc) : MemDotWiener s (fun ξ ↦ u ξ t) := (dotWiener_eval_aux hu t).1
theorem dotWienerNorm_eval_le_dotWienerSTNorm {s : ℝ} {u : TimeCoeff} (hu : MemDotWienerST s u)
    (t : TimeIcc) : dotWienerNorm s (fun ξ ↦ u ξ t) ≤ dotWienerSTNorm s u :=
  (dotWiener_eval_aux hu t).2
/-- Continuous embedding $\dot{\mathbb{A}}^s_{x,t} \hookrightarrow C_t^0 \dot{\mathbb{A}}^s_x$. -/
theorem dotWienerSupNorm_le_dotWienerSTNorm {s : ℝ} {u : TimeCoeff} (hu : MemDotWienerST s u) :
    dotWienerSupNorm s u ≤ dotWienerSTNorm s u :=
  ciSup_le fun t ↦ dotWienerNorm_eval_le_dotWienerSTNorm hu t

private def dyadicTent (n : ℕ) (t : ℝ) : ℝ := max 0 (1 - |(2 : ℝ) ^ (n + 2) * t - 3|)
private theorem dyadicTent_support {n : ℕ} {t : ℝ} (ht : dyadicTent n t ≠ 0) :
    2 < (2 : ℝ) ^ (n + 2) * t ∧ (2 : ℝ) ^ (n + 2) * t < 4 := by
  have h := abs_sub_lt_iff.mp (sub_pos.mp (lt_of_not_ge fun h ↦ ht (max_eq_left h)))
  exact ⟨by linarith, by linarith⟩
private theorem dyadicTent_disjoint {m n : ℕ} (hmn : m ≠ n) {t : ℝ}
    (htm : dyadicTent m t ≠ 0) : dyadicTent n t = 0 := by
  by_contra htn; have h1 := dyadicTent_support htm; have h2 := dyadicTent_support htn
  have ht : 0 < t := pos_of_mul_pos_right (by linarith : 0 < (2 : ℝ) ^ (m + 2) * t) (by positivity)
  have hp : 2 * (2 : ℝ) ^ (min m n + 2) ≤ (2 : ℝ) ^ (max m n + 2) := by
    rw [← pow_succ']; exact pow_le_pow_right₀ one_le_two (by omega)
  rcases lt_or_gt_of_ne hmn with hlt | hgt
  · rw [min_eq_left hlt.le, max_eq_right hlt.le] at hp; nlinarith
  · rw [min_eq_right hgt.le, max_eq_left hgt.le] at hp; nlinarith

/-- Strict inclusion $\dot{\mathbb{A}}^s_{x,t} \subsetneq C_t^0 \dot{\mathbb{A}}^s_x$
(Section 2.1 Remark): for every `s : ℝ`, there exists `u : TimeCoeff` in
$C^0([0, 1]; \dot{\mathbb{A}}^s(\mathbb{T}))$ with `dotWienerSupNorm s u ≤ 1` outside
$\dot{\mathbb{A}}^s_{x,t}$. -/
theorem exists_strict_dotWienerSup_not_memDotWienerST (s : ℝ) :
    ∃ u : TimeCoeff, (∀ t, MemDotWiener s (fun ξ ↦ u ξ t)) ∧
      (∀ t₀ : TimeIcc,
        Tendsto (fun t ↦ dotWienerNorm s (fun ξ ↦ u ξ t - u ξ t₀)) (𝓝 t₀) (𝓝 0)) ∧
      dotWienerSupNorm s u ≤ 1 ∧ ¬ MemDotWienerST s u := by
  classical
  let u : TimeCoeff := fun ξ ↦ match ξ with
    | Int.ofNat (n + 1) =>
      ⟨fun t ↦ ((((n : ℝ) + 1) ^ (-s) / ((n : ℝ) + 1) * dyadicTent n t.1 : ℝ) : ℂ),
        by unfold dyadicTent; fun_prop⟩
    | _ => 0
  have hdt0 : ∀ n r, 0 ≤ dyadicTent n r := fun _ _ ↦ le_max_left _ _
  have hdt1 : ∀ n r, dyadicTent n r ≤ 1 :=
    fun _ _ ↦ max_le zero_le_one (sub_le_self 1 (abs_nonneg _))
  have hu_pos : ∀ (n : ℕ) (t : TimeIcc),
      |(((n + 1 : ℕ) : ℤ) : ℝ)| ^ s * ‖u ((n + 1 : ℕ) : ℤ) t‖ =
        dyadicTent n t.1 / ((n : ℝ) + 1) := fun n t ↦ by
    have hp : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    change |(((n + 1 : ℕ) : ℤ) : ℝ)| ^ s *
      ‖((((n : ℝ) + 1) ^ (-s) / ((n : ℝ) + 1) * dyadicTent n t.1 : ℝ) : ℂ)‖ = _
    rw [Complex.norm_real, Real.norm_of_nonneg (mul_nonneg (by positivity) (hdt0 n t.1)),
      Int.cast_natCast, Nat.cast_add, Nat.cast_one, abs_of_pos hp, ← mul_assoc, mul_div_assoc',
      ← Real.rpow_add hp, add_neg_cancel, Real.rpow_zero]; ring
  have hterm0 : ∀ (ξ : ℤ) (t : TimeIcc),
      (∀ n : ℕ, ξ = ((n + 1 : ℕ) : ℤ) → dyadicTent n t.1 = 0) → u ξ t = 0 := fun ξ t h ↦ by
    cases ξ with
    | ofNat k => cases k with
      | zero => rfl
      | succ n =>
        change ((((n : ℝ) + 1) ^ (-s) / ((n : ℝ) + 1) * dyadicTent n t.1 : ℝ) : ℂ) = 0
        simp [h n rfl]
    | negSucc _ => rfl
  have hsingle : ∀ (t : TimeIcc) (N : ℕ), (∀ n ≠ N, dyadicTent n t.1 = 0) →
      MemDotWiener s (fun ξ ↦ u ξ t) ∧
        dotWienerNorm s (fun ξ ↦ u ξ t) = dyadicTent N t.1 / ((N : ℝ) + 1) := fun t N hN ↦ by
    have hsupp : ∀ ξ ≠ ((N + 1 : ℕ) : ℤ),
        (if ξ = 0 then (0 : ℝ) else |(ξ : ℝ)| ^ s * ‖u ξ t‖) = 0 := fun ξ hne ↦ by
      split_ifs <;> [rfl; (rw [hterm0 ξ t fun n hn ↦ hN n (by omega)]; simp)]
    refine ⟨summable_of_ne_finset_zero (s := {((N + 1 : ℕ) : ℤ)}) fun ξ hξ ↦
      hsupp ξ (Finset.notMem_singleton.mp hξ), ?_⟩
    rw [dotWienerNorm, tsum_eq_single ((N + 1 : ℕ) : ℤ) hsupp]
    simp only [show ((N + 1 : ℕ) : ℤ) ≠ 0 by omega, ↓reduceIte, hu_pos N t]
  have hat_t : ∀ t : TimeIcc, ∃ N : ℕ, ∀ n ≠ N, dyadicTent n t.1 = 0 := fun t ↦
    if hex : ∃ N, dyadicTent N t.1 ≠ 0 then
      let ⟨N, hN⟩ := hex; ⟨N, fun n hne ↦ dyadicTent_disjoint hne.symm hN⟩
    else ⟨0, fun n _ ↦ by_contra fun h ↦ hex ⟨n, h⟩⟩
  refine ⟨u, fun t ↦ let ⟨N, hN⟩ := hat_t t; (hsingle t N hN).1, ?_, ciSup_le fun t ↦ ?_, ?_⟩
  · intro t₀; rw [Metric.tendsto_nhds]; intro ε hε
    by_cases ht₀ : t₀.1 = 0
    · obtain ⟨M, hM⟩ := exists_nat_one_div_lt hε
      filter_upwards [(isOpen_lt continuous_subtype_val continuous_const).mem_nhds
        (show t₀.1 < 2 / (2 : ℝ) ^ (M + 2) by rw [ht₀]; positivity)] with t ht
      have hsub : (fun ξ ↦ u ξ t - u ξ t₀) = fun ξ ↦ u ξ t := funext fun ξ ↦ by
        rw [hterm0 ξ t₀ fun n _ ↦ by unfold dyadicTent; rw [ht₀]; norm_num, sub_zero]
      obtain ⟨N, hN⟩ := hat_t t
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (dotWienerNorm_nonneg _ _),
        hsub, (hsingle t N hN).2]
      by_cases hN0 : dyadicTent N t.1 = 0
      · rwa [hN0, zero_div]
      · have hMN : M < N := by
          by_contra hge
          have hp : (2 : ℝ) ^ (N + 2) ≤ (2 : ℝ) ^ (M + 2) := pow_le_pow_right₀ one_le_two (by omega)
          have ht2 : (2 : ℝ) ^ (M + 2) * t.1 < 2 := by
            rwa [lt_div_iff₀ (by positivity), mul_comm] at ht
          nlinarith [(dyadicTent_support hN0).1, t.2.1]
        have hle : (M : ℝ) + 1 ≤ (N : ℝ) + 1 := by exact_mod_cast (by omega : M + 1 ≤ N + 1)
        exact (div_le_div_of_nonneg_right (hdt1 N t.1) (by positivity)).trans_lt
          ((one_div_le_one_div_of_le (by positivity) hle).trans_lt hM)
    · have ht₀_pos : 0 < t₀.1 := lt_of_le_of_ne t₀.2.1 (Ne.symm ht₀)
      obtain ⟨N, hN⟩ := exists_nat_gt (8 / t₀.1)
      let F : Finset ℤ := Finset.Icc (1 : ℤ) (N : ℤ)
      have hfin : ∀ t : TimeIcc, t₀.1 / 2 < t.1 →
          dotWienerNorm s (fun ξ ↦ u ξ t - u ξ t₀) =
            ∑ ξ ∈ F, |(ξ : ℝ)| ^ s * ‖u ξ t - u ξ t₀‖ := fun t ht ↦ by
        rw [dotWienerNorm, tsum_eq_sum (s := F)]
        · exact Finset.sum_congr rfl fun ξ hξF ↦ by
            simp [show ξ ≠ 0 by have := (Finset.mem_Icc.mp hξF).1; omega]
        · intro ξ hξF; split_ifs
          · rfl
          · have hdt : ∀ (n : ℕ) (r : ℝ), ξ = ((n + 1 : ℕ) : ℤ) → t₀.1 / 2 < r →
                dyadicTent n r = 0 := fun n r hξn hr ↦ by
              by_contra hnz
              have hNn : N ≤ n := by
                by_contra hlt; exact hξF (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
              have hpow : (n : ℝ) < (2 : ℝ) ^ (n + 2) :=
                (show (n : ℝ) < (2 : ℝ) ^ n by exact_mod_cast Nat.lt_two_pow_self).trans_le
                  (pow_le_pow_right₀ one_le_two (by omega))
              have h8 : (8 : ℝ) < (2 : ℝ) ^ (n + 2) * t₀.1 := by
                have hNnR : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast hNn
                have := (div_lt_iff₀ ht₀_pos).mp (hN.trans_le hNnR)
                nlinarith
              nlinarith [(dyadicTent_support hnz).2, hr,
                show (0 : ℝ) < (2 : ℝ) ^ (n + 2) by positivity]
            rw [hterm0 ξ t fun n h ↦ hdt n t.1 h ht,
              hterm0 ξ t₀ fun n h ↦ hdt n t₀.1 h (by linarith)]; simp
      have htend : Tendsto (fun t : TimeIcc ↦ ∑ ξ ∈ F, |(ξ : ℝ)| ^ s * ‖u ξ t - u ξ t₀‖)
          (𝓝 t₀) (𝓝 0) := by
        have h0 : (∑ ξ ∈ F, |(ξ : ℝ)| ^ s * ‖u ξ t₀ - u ξ t₀‖) = 0 :=
          Finset.sum_eq_zero fun _ _ ↦ by simp
        have hc_sum : Continuous fun t : TimeIcc ↦ ∑ ξ ∈ F, |(ξ : ℝ)| ^ s * ‖u ξ t - u ξ t₀‖ := by
          fun_prop
        simpa [h0] using (hc_sum.continuousAt (x := t₀)).tendsto
      filter_upwards [(isOpen_lt continuous_const continuous_subtype_val).mem_nhds
        (show t₀.1 / 2 < t₀.1 by linarith),
        htend.eventually (Metric.ball_mem_nhds 0 hε)] with t ht hball
      rwa [hfin t ht]
  · obtain ⟨N, hN⟩ := hat_t t; rw [(hsingle t N hN).2]
    exact div_le_one_of_le₀ ((hdt1 N t.1).trans (by linarith [Nat.cast_nonneg (α := ℝ) N]))
      (by positivity)
  · intro hmem
    have hge : ∀ n : ℕ, 1 / ((n : ℝ) + 1) ≤ if ((n + 1 : ℕ) : ℤ) = 0 then (0 : ℝ) else
        |(((n + 1 : ℕ) : ℤ) : ℝ)| ^ s * ‖u ((n + 1 : ℕ) : ℤ)‖ := fun n ↦ by
      have hm : (3 : ℝ) / (2 : ℝ) ^ (n + 2) ∈ Set.Icc (0 : ℝ) 1 := ⟨by positivity,
        div_le_one_of_le₀ ((by norm_num : (3 : ℝ) ≤ (2 : ℝ) ^ 2).trans
          (pow_le_pow_right₀ one_le_two (by omega))) (by positivity)⟩
      have hmid : dyadicTent n ((3 : ℝ) / (2 : ℝ) ^ (n + 2)) = 1 := by
        unfold dyadicTent; rw [mul_div_cancel₀ _ (by positivity)]; norm_num
      simp only [show ((n + 1 : ℕ) : ℤ) ≠ 0 by omega, ↓reduceIte]
      calc 1 / ((n : ℝ) + 1) = |(((n + 1 : ℕ) : ℤ) : ℝ)| ^ s * ‖u ((n + 1 : ℕ) : ℤ) ⟨_, hm⟩‖ := by
            rw [hu_pos n ⟨_, hm⟩, hmid]
        _ ≤ _ := mul_le_mul_of_nonneg_left
            (ContinuousMap.norm_coe_le_norm (u ((n + 1 : ℕ) : ℤ)) ⟨_, hm⟩) (by positivity)
    exact Real.not_summable_one_div_natCast ((summable_nat_add_iff 1).mp <| by
      simpa [Nat.cast_add, Nat.cast_one] using Summable.of_nonneg_of_le (fun _ ↦ by positivity) hge
        (hmem.comp_injective fun a b (h : ((a + 1 : ℕ) : ℤ) = ((b + 1 : ℕ) : ℤ)) ↦ by omega))

/-! ### 4. Peetre's Inequality, Fourier Convolution, and Lemma 2.5 -/

/-- Peetre-type homogeneous weight inequality: for `s ≥ 0` and nonzero `ξ, η : ℤ`,
$|\xi|^{-s} \le 2^{s/2} |\eta|^{-s} \langle \xi - \eta \rangle^s$. -/
theorem peetre_dot_ineq {s : ℝ} (hs : 0 ≤ s) {ξ η : ℤ} (hξ : ξ ≠ 0) (hη : η ≠ 0) :
    |(ξ : ℝ)| ^ (-s) ≤ (2 : ℝ) ^ (s / 2) * |(η : ℝ)| ^ (-s) * japaneseBracket (ξ - η) ^ s := by
  have hξ1 : (1 : ℝ) ≤ |(ξ : ℝ)| := by exact_mod_cast Int.one_le_abs hξ
  have hξ0 : (0 : ℝ) < |(ξ : ℝ)| := zero_lt_one.trans_le hξ1
  have hη0 : (0 : ℝ) < |(η : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr hη)
  have htri : |(η : ℝ)| ≤ |(ξ : ℝ)| * (Real.sqrt 2 * japaneseBracket (ξ - η)) :=
    (show |(η : ℝ)| ≤ |(ξ : ℝ)| + |((ξ - η : ℤ) : ℝ)| by
      rw [show (η : ℝ) = (ξ : ℝ) - ((ξ - η : ℤ) : ℝ) by push_cast; ring]; exact abs_sub _ _).trans
      ((by nlinarith [abs_nonneg ((ξ - η : ℤ) : ℝ)] :
        |(ξ : ℝ)| + |((ξ - η : ℤ) : ℝ)| ≤ |(ξ : ℝ)| * (1 + |((ξ - η : ℤ) : ℝ)|)).trans
        (mul_le_mul_of_nonneg_left (one_add_abs_le_sqrt_two_mul_japaneseBracket (ξ - η)) hξ0.le))
  have hrpow := Real.rpow_le_rpow hη0.le htri hs
  rw [Real.mul_rpow hξ0.le (mul_nonneg (Real.sqrt_nonneg 2) (japaneseBracket_nonneg _)),
    Real.mul_rpow (Real.sqrt_nonneg 2) (japaneseBracket_nonneg _), Real.sqrt_eq_rpow,
    ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), one_div_mul_eq_div] at hrpow
  have hposξ := Real.rpow_pos_of_pos hξ0 s; have hposη := Real.rpow_pos_of_pos hη0 s
  rw [Real.rpow_neg hξ0.le, Real.rpow_neg hη0.le, inv_le_iff_one_le_mul₀ hposξ]
  have hmul := mul_le_mul_of_nonneg_left hrpow (inv_nonneg.mpr hposη.le)
  rw [inv_mul_cancel₀ hposη.ne'] at hmul; exact hmul.trans_eq (by ring)

/-- Discrete Fourier convolution $(a * b)(\xi) = \sum_\eta a(\xi - \eta) b(\eta)$. -/
def fourierConv (a b : ℤ → ℂ) (ξ : ℤ) : ℂ := ∑' η : ℤ, a (ξ - η) * b η
theorem fourierConv_def (a b : ℤ → ℂ) (ξ : ℤ) :
    fourierConv a b ξ = ∑' η : ℤ, a (ξ - η) * b η := by rfl
/-- Spacetime discrete Fourier convolution $(\alpha * \beta)(t, \xi)$. -/
def fourierConvST (α β : TimeCoeff) (ξ : ℤ) (t : TimeIcc) : ℂ := ∑' η : ℤ, α (ξ - η) t * β η t
theorem fourierConvST_def (α β : TimeCoeff) (ξ : ℤ) (t : TimeIcc) :
    fourierConvST α β ξ t = ∑' η : ℤ, α (ξ - η) t * β η t := by rfl
theorem continuous_fourierConvST {α β : TimeCoeff} {ξ : ℤ}
    (h : Summable fun η : ℤ ↦ ‖α (ξ - η)‖ * ‖β η‖) : Continuous (fourierConvST α β ξ) :=
  continuous_tsum (fun η ↦ (α (ξ - η)).continuous.mul (β η).continuous) h fun η t ↦ by
    rw [norm_mul]; exact mul_le_mul (ContinuousMap.norm_coe_le_norm _ t)
      (ContinuousMap.norm_coe_le_norm _ t) (norm_nonneg _) (norm_nonneg _)
/-- Bundled continuous-in-time spacetime Fourier convolution. -/
def fourierConvSTMap {α β : TimeCoeff}
    (h : ∀ ξ : ℤ, Summable fun η : ℤ ↦ ‖α (ξ - η)‖ * ‖β η‖) : TimeCoeff :=
  fun ξ ↦ ⟨fourierConvST α β ξ, continuous_fourierConvST (h ξ)⟩
@[simp] theorem fourierConvSTMap_apply {α β : TimeCoeff}
    (h : ∀ ξ : ℤ, Summable fun η : ℤ ↦ ‖α (ξ - η)‖ * ‖β η‖) (ξ : ℤ) (t : TimeIcc) :
    fourierConvSTMap h ξ t = fourierConvST α β ξ t := by rfl
theorem norm_fourierConvSTMap_le {α β : TimeCoeff}
    (h : ∀ ξ : ℤ, Summable fun η : ℤ ↦ ‖α (ξ - η)‖ * ‖β η‖) (ξ : ℤ) :
    ‖fourierConvSTMap h ξ‖ ≤ ∑' η : ℤ, ‖α (ξ - η)‖ * ‖β η‖ := by
  refine (ContinuousMap.norm_le _ (tsum_nonneg fun _ ↦ by positivity)).mpr fun t ↦ ?_
  have hle_pt : ∀ η : ℤ, ‖α (ξ - η) t * β η t‖ ≤ ‖α (ξ - η)‖ * ‖β η‖ := fun η ↦ by
    rw [norm_mul]
    exact mul_le_mul (ContinuousMap.norm_coe_le_norm _ t)
      (ContinuousMap.norm_coe_le_norm _ t) (norm_nonneg _) (norm_nonneg _)
  have hs := summable_le_and_tsum (fun η : ℤ ↦ ‖α (ξ - η) t * β η t‖) (fun _ ↦ norm_nonneg _)
    hle_pt (h ξ)
  exact (norm_tsum_le_tsum_norm hs.1).trans hs.2

private theorem real_conv_fubini (F : ℤ × ℤ → ℝ) {P Q : ℤ → ℝ} {K : ℝ}
    (hP0 : ∀ m, 0 ≤ P m) (hQ0 : ∀ η, 0 ≤ Q η) (hP : Summable P) (hQ : Summable Q)
    (hF0 : ∀ p, 0 ≤ F p) (hFle : ∀ ξ η, F (ξ, η) ≤ K * (P (ξ - η) * Q η)) :
    (∀ ξ, Summable fun η ↦ F (ξ, η)) ∧ Summable (fun ξ ↦ ∑' η, F (ξ, η)) ∧
      (∑' ξ, ∑' η, F (ξ, η)) ≤ K * (∑' m, P m) * (∑' η, Q η) := by
  let e : ℤ × ℤ ≃ ℤ × ℤ :=
    ⟨fun p ↦ (p.1 + p.2, p.2), fun p ↦ (p.1 - p.2, p.2), fun ⟨_, _⟩ ↦ by simp, fun ⟨_, _⟩ ↦ by simp⟩
  let g : ℤ × ℤ → ℝ := fun p ↦ K * (P (p.1 - p.2) * Q p.2)
  have hprod := hP.mul_of_nonneg hQ hP0 hQ0
  have hg : Summable g := e.summable_iff.mp ((hprod.mul_left K).congr fun ⟨_, _⟩ ↦ by simp [g, e])
  have hF : Summable F := Summable.of_nonneg_of_le hF0 (fun ⟨ξ, η⟩ ↦ hFle ξ η) hg
  have houter := hF.hasSum.prod_fiberwise fun ξ ↦ (hF.prod_factor ξ).hasSum
  refine ⟨fun ξ ↦ hF.prod_factor ξ, houter.summable, ?_⟩
  rw [houter.tsum_eq]
  refine (Summable.tsum_le_tsum (fun ⟨ξ, η⟩ ↦ hFle ξ η) hF hg).trans_eq ?_
  rw [← e.tsum_eq g, show (fun p : ℤ × ℤ ↦ g (e p)) = fun p ↦ K * (P p.1 * Q p.2) by
    ext ⟨_, _⟩; simp [g, e], tsum_mul_left, ← hP.tsum_mul_tsum hQ hprod, mul_assoc]

private theorem peetre_real_conv {s : ℝ} (hs : 0 ≤ s) {A B : ℤ → ℝ}
    (hA0 : ∀ ξ, 0 ≤ A ξ) (hB0 : ∀ ξ, 0 ≤ B ξ) (hBzero : B 0 = 0)
    (hA : Summable fun ξ : ℤ ↦ japaneseBracket ξ ^ s * A ξ)
    (hB : Summable fun ξ : ℤ ↦ if ξ = 0 then (0 : ℝ) else |(ξ : ℝ)| ^ (-s) * B ξ) :
    (∀ ξ : ℤ, Summable fun η : ℤ ↦ A (ξ - η) * B η) ∧
    Summable (fun ξ : ℤ ↦ if ξ = 0 then (0 : ℝ) else |(ξ : ℝ)| ^ (-s) * ∑' η : ℤ, A (ξ - η) * B η) ∧
    (∑' ξ : ℤ, if ξ = 0 then (0 : ℝ) else |(ξ : ℝ)| ^ (-s) * ∑' η : ℤ, A (ξ - η) * B η) ≤
      (2 : ℝ) ^ (s / 2) * (∑' m : ℤ, japaneseBracket m ^ s * A m) *
        (∑' η : ℤ, if η = 0 then (0 : ℝ) else |(η : ℝ)| ^ (-s) * B η) := by
  let F : ℤ × ℤ → ℝ := fun p ↦
    if p.1 = 0 ∨ p.2 = 0 then 0 else |(p.1 : ℝ)| ^ (-s) * (A (p.1 - p.2) * B p.2)
  have hP0 : ∀ m : ℤ, 0 ≤ japaneseBracket m ^ s * A m :=
    fun m ↦ mul_nonneg (Real.rpow_nonneg (japaneseBracket_nonneg m) s) (hA0 m)
  have hQ0 : ∀ η : ℤ, 0 ≤ if η = 0 then (0 : ℝ) else |(η : ℝ)| ^ (-s) * B η :=
    fun η ↦ by split_ifs <;> [exact le_rfl; exact mul_nonneg (by positivity) (hB0 η)]
  obtain ⟨hF_fib, hF_out, hF_le⟩ := real_conv_fubini F (K := (2 : ℝ) ^ (s / 2)) hP0 hQ0 hA hB
    (fun ⟨_, _⟩ ↦ by dsimp [F]; split_ifs <;>
      [exact le_rfl; exact mul_nonneg (by positivity) (mul_nonneg (hA0 _) (hB0 _))])
    (fun ξ η ↦ by
      dsimp [F]; by_cases h0 : ξ = 0 ∨ η = 0
      · simp only [h0, ↓reduceIte]; exact mul_nonneg (by positivity) (mul_nonneg (hP0 _) (hQ0 _))
      · push Not at h0; simp only [h0.1, h0.2, or_self, ↓reduceIte]
        exact (mul_le_mul_of_nonneg_right (peetre_dot_ineq hs h0.1 h0.2)
          (mul_nonneg (hA0 _) (hB0 _))).trans_eq (by ring))
  have hfib_sum : ∀ ξ : ℤ, Summable fun η : ℤ ↦ A (ξ - η) * B η := fun ξ ↦ by
    by_cases hξ : ξ = 0
    · subst hξ
      refine Summable.of_nonneg_of_le (fun _ ↦ mul_nonneg (hA0 _) (hB0 _))
        (fun η ↦ ?_) (hB.mul_left (∑' m : ℤ, japaneseBracket m ^ s * A m))
      rw [zero_sub]; by_cases hη : η = 0
      · subst hη; simp [hBzero]
      · simp only [hη, ↓reduceIte]
        have hη0 : (0 : ℝ) < |(η : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr hη)
        have h1 : |(η : ℝ)| ^ s * A (-η) ≤ ∑' m : ℤ, japaneseBracket m ^ s * A m := by
          have hjb : |(η : ℝ)| ^ s * A (-η) ≤ japaneseBracket (-η) ^ s * A (-η) :=
            mul_le_mul_of_nonneg_right (by
              rw [japaneseBracket_neg η]
              exact Real.rpow_le_rpow hη0.le (abs_le_japaneseBracket η) hs) (hA0 _)
          exact hjb.trans (hA.le_tsum (-η) fun m _ ↦ hP0 m)
        calc A (-η) * B η = (|(η : ℝ)| ^ s * A (-η)) * (|(η : ℝ)| ^ (-s) * B η) := by
              rw [mul_mul_mul_comm, ← Real.rpow_add hη0, add_neg_cancel, Real.rpow_zero, one_mul]
          _ ≤ _ := mul_le_mul_of_nonneg_right h1 (mul_nonneg (by positivity) (hB0 η))
    · refine ((hF_fib ξ).mul_left (|(ξ : ℝ)| ^ s)).congr fun η ↦ ?_
      by_cases hη : η = 0
      · subst hη; simp [F, hBzero]
      · simp only [F, hξ, hη, or_self, ↓reduceIte, ← mul_assoc,
          ← Real.rpow_add (abs_pos.mpr (Int.cast_ne_zero.mpr hξ)), add_neg_cancel,
          Real.rpow_zero, one_mul]
  have hfib_eq : ∀ ξ : ℤ, (∑' η : ℤ, F (ξ, η)) =
      if ξ = 0 then (0 : ℝ) else |(ξ : ℝ)| ^ (-s) * ∑' η : ℤ, A (ξ - η) * B η := fun ξ ↦ by
    by_cases hξ : ξ = 0
    · subst hξ; simp [F]
    · simp only [hξ, ↓reduceIte, ← tsum_mul_left]
      exact tsum_congr fun η ↦ by by_cases hη : η = 0 <;> [subst hη; skip] <;> simp [F, *]
  exact ⟨hfib_sum, hF_out.congr hfib_eq, by rw [← tsum_congr hfib_eq]; exact hF_le⟩

theorem summable_norm_fourierConvST_of_wiener {s : ℝ} (hs : 0 ≤ s) {α β : TimeCoeff}
    (hα : MemWienerST s α) (hβ : MemDotWienerST (-s) β) (hβ0 : β 0 = 0) (ξ : ℤ) :
    Summable fun η : ℤ ↦ ‖α (ξ - η)‖ * ‖β η‖ :=
  (peetre_real_conv hs (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _) (by simp [hβ0]) hα hβ).1 ξ
theorem summable_norm_fourierConvST_of_wiener_zero {α β : TimeCoeff}
    (hα : MemWienerST 0 α) (hβ : MemWienerST 0 β) (ξ : ℤ) :
    Summable fun η : ℤ ↦ ‖α (ξ - η)‖ * ‖β η‖ :=
  (real_conv_fubini (fun p : ℤ × ℤ ↦ ‖α (p.1 - p.2)‖ * ‖β p.2‖) (K := 1)
    (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _)
    (by simpa [MemWienerST] using hα) (by simpa [MemWienerST] using hβ)
    (fun _ ↦ by positivity) (fun _ _ ↦ by simp)).1 ξ

/-- Stationary Lemma 2.5. -/
theorem dotWienerNorm_fourierConv_le {s : ℝ} (hs : 0 ≤ s) {a b : ℤ → ℂ}
    (ha : MemWiener s a) (hb : MemDotWiener (-s) b) (hb0 : b 0 = 0) :
    MemDotWiener (-s) (fourierConv a b) ∧ dotWienerNorm (-s) (fourierConv a b) ≤
      (2 : ℝ) ^ (s / 2) * wienerNorm s a * dotWienerNorm (-s) b := by
  obtain ⟨hfib, hsum, hle⟩ := peetre_real_conv hs (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _)
    (by simp [hb0]) ha hb
  have h := summable_le_and_tsum
    (fun ξ : ℤ ↦ if ξ = 0 then (0 : ℝ) else |(ξ : ℝ)| ^ (-s) * ‖fourierConv a b ξ‖)
    (fun _ ↦ by split_ifs <;> positivity) (fun ξ ↦ by
      split_ifs
      · exact le_rfl
      · have hs' : Summable fun η : ℤ ↦ ‖a (ξ - η) * b η‖ := by simpa only [norm_mul] using hfib ξ
        exact mul_le_mul_of_nonneg_left
          (by simpa only [fourierConv, norm_mul] using norm_tsum_le_tsum_norm hs') (by positivity))
    hsum
  exact ⟨h.1, h.2.trans hle⟩

/-- Spacetime Lemma 2.5. -/
theorem dotWienerSTNorm_fourierConvST_le {s : ℝ} (hs : 0 ≤ s) {α β : TimeCoeff}
    (hα : MemWienerST s α) (hβ : MemDotWienerST (-s) β) (hβ0 : β 0 = 0) :
    MemDotWienerST (-s) (fourierConvSTMap (summable_norm_fourierConvST_of_wiener hs hα hβ hβ0)) ∧
      dotWienerSTNorm (-s)
          (fourierConvSTMap (summable_norm_fourierConvST_of_wiener hs hα hβ hβ0)) ≤
        (2 : ℝ) ^ (s / 2) * wienerSTNorm s α * dotWienerSTNorm (-s) β := by
  obtain ⟨_, hsum, hle⟩ := peetre_real_conv hs (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _)
    (by simp [hβ0]) hα hβ
  have h := summable_le_and_tsum
    (fun ξ : ℤ ↦ if ξ = 0 then (0 : ℝ) else |(ξ : ℝ)| ^ (-s) *
      ‖fourierConvSTMap (summable_norm_fourierConvST_of_wiener hs hα hβ hβ0) ξ‖)
    (fun _ ↦ by split_ifs <;> positivity) (fun ξ ↦ by
      split_ifs <;> [exact le_rfl;
        exact mul_le_mul_of_nonneg_left (norm_fourierConvSTMap_le _ ξ) (by positivity)]) hsum
  exact ⟨h.1, h.2.trans hle⟩

/-- Banach algebra property of $\mathbb{A}^0_{x,t}$ under discrete Fourier convolution. -/
theorem wienerSTNorm_zero_fourierConvST_le {α β : TimeCoeff}
    (hα : MemWienerST 0 α) (hβ : MemWienerST 0 β) :
    MemWienerST 0 (fourierConvSTMap (summable_norm_fourierConvST_of_wiener_zero hα hβ)) ∧
      wienerSTNorm 0 (fourierConvSTMap (summable_norm_fourierConvST_of_wiener_zero hα hβ)) ≤
        wienerSTNorm 0 α * wienerSTNorm 0 β := by
  obtain ⟨_, hdom, hle⟩ := real_conv_fubini (fun p : ℤ × ℤ ↦ ‖α (p.1 - p.2)‖ * ‖β p.2‖) (K := 1)
    (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _)
    (by simpa [MemWienerST] using hα) (by simpa [MemWienerST] using hβ)
    (fun _ ↦ by positivity) (fun _ _ ↦ by simp)
  have h := summable_le_and_tsum
    (fun ξ : ℤ ↦ japaneseBracket ξ ^ (0 : ℝ) *
      ‖fourierConvSTMap (summable_norm_fourierConvST_of_wiener_zero hα hβ) ξ‖)
    (fun _ ↦ by positivity) (fun ξ ↦ by
      simpa using norm_fourierConvSTMap_le (summable_norm_fourierConvST_of_wiener_zero hα hβ) ξ)
    hdom
  exact ⟨h.1, h.2.trans (by simpa [wienerSTNorm] using hle)⟩

/-! ### 5. Smooth Functions: Rapid Decay, Product-to-Convolution, and Smooth Lemma 2.5 -/

namespace SmoothPeriodicFun
/-- Pointwise product of two smooth `1`-periodic functions. -/
def mul (f g : SmoothPeriodicFun) : SmoothPeriodicFun :=
  ⟨fun x ↦ f.liftFun x * g.liftFun x, f.smooth.mul g.smooth,
    fun x ↦ by simp [f.periodic x, g.periodic x]⟩
@[simp] theorem mul_eval (f g : SmoothPeriodicFun) (x : UnitCircle) :
    (f.mul g).eval x = f.eval x * g.eval x := by
  induction x using QuotientAddGroup.induction_on with | H r => simp [mul, eval_coe]
end SmoothPeriodicFun

namespace SmoothSpacetimeFun
/-- Pointwise product of two smooth `1`-periodic spacetime functions. -/
def mul (u v : SmoothSpacetimeFun) : SmoothSpacetimeFun :=
  ⟨fun t x ↦ u.liftFun t x * v.liftFun t x, u.smooth.mul v.smooth,
    fun t x ↦ by simp [u.periodic_x t x, v.periodic_x t x]⟩
@[simp] theorem mul_eval (u v : SmoothSpacetimeFun) (t : ℝ) (x : UnitCircle) :
    (u.mul v).eval t x = u.eval t x * v.eval t x := by
  induction x using QuotientAddGroup.induction_on with | H r => simp [mul, eval_coe]
/-- Pointwise `n`-th power of a smooth `1`-periodic spacetime function. -/
def pow (u : SmoothSpacetimeFun) (n : ℕ) : SmoothSpacetimeFun :=
  ⟨fun t x ↦ u.liftFun t x ^ n, u.smooth.pow n, fun t x ↦ by simp [u.periodic_x t x]⟩
@[simp] theorem pow_eval (u : SmoothSpacetimeFun) (n : ℕ) (t : ℝ) (x : UnitCircle) :
    (u.pow n).eval t x = u.eval t x ^ n := by
  induction x using QuotientAddGroup.induction_on with | H r => simp [pow, eval_coe]
theorem pow_succ_eq_mul (u : SmoothSpacetimeFun) (n : ℕ) : u.pow (n + 1) = (u.pow n).mul u := by
  ext t x; simp [pow, mul, _root_.pow_succ]

private def dx1 (u : SmoothSpacetimeFun) : SmoothSpacetimeFun where
  liftFun := fun t x ↦ deriv (u.liftFun t) x
  smooth := by
    rw [show Function.uncurry (fun t x ↦ deriv (u.liftFun t) x) =
        fun p : ℝ × ℝ ↦ fderiv ℝ (Function.uncurry u.liftFun) p (0, 1) from by
      ext ⟨t, x⟩; change deriv (u.liftFun t) x = _
      have hd := (u.smooth.differentiable (by simp)).differentiableAt.hasFDerivAt.comp x
        ((hasDerivAt_const x t).hasFDerivAt.prodMk (hasDerivAt_id x).hasFDerivAt)
      simpa [Function.comp_def] using hd.hasDerivAt.deriv]
    exact (ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ))).contDiff.comp
      (u.smooth.fderiv_right (by simp))
  periodic_x := fun t x ↦ Function.Periodic.deriv (u.periodic_x t) x

private def dxSmooth (u : SmoothSpacetimeFun) : ℕ → SmoothSpacetimeFun
  | 0 => u | n + 1 => dx1 (dxSmooth u n)

private theorem dxSmooth_eval_eq_slice_derivN (u : SmoothSpacetimeFun) (n : ℕ) (t : ℝ)
    (x : UnitCircle) : ((u.slice t).derivN n).eval x = (dxSmooth u n).eval t x := by
  have hlift : ∀ m r, (dxSmooth u m).liftFun t r = iteratedDeriv m (u.liftFun t) r := fun m ↦ by
    induction m with
    | zero => intro _; simp [dxSmooth]
    | succ k ih => intro r; rw [iteratedDeriv_succ]; exact congrArg (deriv · r) (funext ih)
  have hslice : (u.slice t).liftFun = u.liftFun t := funext fun r ↦ by
    rw [← SmoothPeriodicFun.eval_coe, u.slice_eval, u.eval_coe]
  induction x using QuotientAddGroup.induction_on with
  | H r => rw [SmoothPeriodicFun.derivN_eval_coe, eval_coe, hlift n r, hslice]
end SmoothSpacetimeFun

private theorem norm_realFourierCoeff_le_div_pow (f : SmoothPeriodicFun) (M : ℕ) {ξ : ℤ}
    (hξ : ξ ≠ 0) :
    ‖realFourierCoeff f.eval ξ‖ ≤
      ((∫ x : UnitCircle, |(f.derivN M).eval x| ∂circleMeasure) / (2 * Real.pi) ^ M) *
        |(ξ : ℝ)| ^ (-(M : ℝ)) := by
  have hξ0 : (0 : ℝ) < |(ξ : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr hξ)
  have hderiv := congrArg (fun z : ℂ ↦ ‖z‖) (f.realFourierCoeff_derivN M ξ)
  rw [norm_mul, show ‖(2 * (Real.pi : ℂ) * I * (ξ : ℂ)) ^ M‖ = (2 * Real.pi * |(ξ : ℝ)|) ^ M by
    simp] at hderiv
  refine ((le_div_iff₀' (by positivity)).mpr
    (hderiv ▸ norm_realFourierCoeff_le (f.derivN M).eval ξ)).trans_eq ?_
  rw [mul_pow, ← div_div, Real.rpow_neg hξ0.le, Real.rpow_natCast, div_eq_mul_inv]

/-- Rapid polynomial decay of Fourier coefficients of a smooth periodic function. -/
theorem exists_norm_realFourierCoeff_le_pow (f : SmoothPeriodicFun) (M : ℕ) :
    ∃ C ≥ 0, ∀ ξ ≠ 0, ‖realFourierCoeff f.eval ξ‖ ≤ C * |(ξ : ℝ)| ^ (-(M : ℝ)) :=
  ⟨(∫ x : UnitCircle, |(f.derivN M).eval x| ∂circleMeasure) / (2 * Real.pi) ^ M,
    div_nonneg (integral_nonneg fun _ ↦ abs_nonneg _) (by positivity),
    fun _ hξ ↦ norm_realFourierCoeff_le_div_pow f M hξ⟩

/-- Rapid uniform-in-time polynomial decay of Fourier coefficients of a smooth spacetime function.
-/
theorem exists_norm_toTimeCoeff_le_pow (u : SmoothSpacetimeFun) (M : ℕ) :
    ∃ C ≥ 0, ∀ ξ ≠ 0, ‖u.toTimeCoeff ξ‖ ≤ C * |(ξ : ℝ)| ^ (-(M : ℝ)) := by
  obtain ⟨B₀, hB₀⟩ := (isCompact_Icc.prod isCompact_univ).bddAbove_image
    (u.dxSmooth M).continuous_eval_uncurry.norm.continuousOn
  refine ⟨max B₀ 0 / (2 * Real.pi) ^ M, div_nonneg (le_max_right _ _) (by positivity), fun ξ hξ ↦
    (ContinuousMap.norm_le _ (by positivity)).mpr fun t ↦ ?_⟩
  rw [SmoothSpacetimeFun.toTimeCoeff_apply, ← SmoothSpacetimeFun.slice_eval]
  refine (norm_realFourierCoeff_le_div_pow (u.slice t.1) M hξ).trans
    (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right ?_ (by positivity)) (by positivity))
  refine (integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ abs_nonneg _)
    (integrable_const (max B₀ 0)) (Eventually.of_forall fun x ↦ by
      dsimp only; rw [SmoothSpacetimeFun.dxSmooth_eval_eq_slice_derivN, ← Real.norm_eq_abs]
      exact (hB₀ ⟨(t.1, x), ⟨t.2, Set.mem_univ x⟩, rfl⟩).trans (le_max_left _ _))).trans_eq ?_
  rw [integral_const, smul_eq_mul, MeasureTheory.measureReal_def, measure_univ,
    ENNReal.toReal_one, one_mul]

private theorem summable_japaneseBracket_of_rapid_decay {E : Type*} [NormedAddCommGroup E]
    {a : ℤ → E} (hdecay : ∀ M : ℕ, ∃ C ≥ 0, ∀ ξ ≠ 0, ‖a ξ‖ ≤ C * |(ξ : ℝ)| ^ (-(M : ℝ)))
    (s : ℝ) : Summable fun ξ : ℤ ↦ japaneseBracket ξ ^ s * ‖a ξ‖ := by
  let s' : ℝ := max s 0; let M : ℕ := ⌈s'⌉₊ + 2; obtain ⟨C, hC, hbound⟩ := hdecay M
  refine Summable.of_norm_bounded_eventually
    ((summable_abs_int_rpow_neg (by norm_num : (1 : ℝ) < 2)).mul_left (2 ^ s' * C)) ?_
  filter_upwards [eventually_cofinite_ne 0] with ξ hξ
  simp only [hξ, ↓reduceIte, Real.norm_of_nonneg
    (mul_nonneg (Real.rpow_nonneg (japaneseBracket_nonneg ξ) s) (norm_nonneg _))]
  have hξ1 : (1 : ℝ) ≤ |(ξ : ℝ)| := by exact_mod_cast Int.one_le_abs hξ
  have hξ0 : (0 : ℝ) < |(ξ : ℝ)| := zero_lt_one.trans_le hξ1
  have hjb : japaneseBracket ξ ^ s ≤ 2 ^ s' * |(ξ : ℝ)| ^ s' :=
    (Real.rpow_le_rpow_of_exponent_le (one_le_japaneseBracket ξ) (le_max_left s 0)).trans <|
      (Real.rpow_le_rpow (japaneseBracket_nonneg ξ)
        ((japaneseBracket_le_one_add_abs ξ).trans (by linarith)) (le_max_right s 0)).trans_eq
        (Real.mul_rpow (by norm_num) hξ0.le)
  calc japaneseBracket ξ ^ s * ‖a ξ‖
      ≤ (2 ^ s' * |(ξ : ℝ)| ^ s') * (C * |(ξ : ℝ)| ^ (-(M : ℝ))) :=
        mul_le_mul hjb (hbound ξ hξ) (norm_nonneg _) (by positivity)
    _ = (2 ^ s' * C) * |(ξ : ℝ)| ^ (s' + -(M : ℝ)) := by rw [mul_mul_mul_comm, ← Real.rpow_add hξ0]
    _ ≤ (2 ^ s' * C) * |(ξ : ℝ)| ^ (-2 : ℝ) := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le hξ1 (by
          have := Nat.le_ceil s'; simp only [M, Nat.cast_add, Nat.cast_ofNat]; linarith))
        (by positivity)

theorem SmoothPeriodicFun.memWiener (f : SmoothPeriodicFun) (s : ℝ) :
    MemWiener s (realFourierCoeff f.eval) :=
  summable_japaneseBracket_of_rapid_decay (exists_norm_realFourierCoeff_le_pow f) s
theorem SmoothPeriodicFun.memDotWiener (f : SmoothPeriodicFun) (s : ℝ) :
    MemDotWiener s (realFourierCoeff f.eval) :=
  (dot_mono_aux (le_max_left s 0)
    (memDotWiener_of_memWiener (le_max_right s 0) (f.memWiener (max s 0)))).1
theorem SmoothSpacetimeFun.memWienerST (u : SmoothSpacetimeFun) (s : ℝ) :
    MemWienerST s u.toTimeCoeff :=
  summable_japaneseBracket_of_rapid_decay (exists_norm_toTimeCoeff_le_pow u) s
theorem SmoothSpacetimeFun.memDotWienerST (u : SmoothSpacetimeFun) (s : ℝ) :
    MemDotWienerST s u.toTimeCoeff :=
  memDotWienerST_mono (le_max_left s 0)
    (memDotWienerST_of_memWienerST (le_max_right s 0) (u.memWienerST (max s 0)))

/-- Product-to-convolution identity for smooth periodic functions:
$\widehat{fg}(\xi) = \sum_{\eta \in \mathbb{Z}} \hat{f}(\xi - \eta)\hat{g}(\eta)$. -/
theorem realFourierCoeff_mul (f g : SmoothPeriodicFun) (ξ : ℤ) :
    realFourierCoeff (fun x ↦ f.eval x * g.eval x) ξ =
      fourierConv (realFourierCoeff f.eval) (realFourierCoeff g.eval) ξ := by
  have hg_norm : Summable fun η : ℤ ↦ ‖realFourierCoeff g.eval η‖ := by
    simpa [MemWiener] using g.memWiener 0
  let G : C(UnitCircle, ℂ) :=
    ⟨fun x ↦ (g.eval x : ℂ), Complex.continuous_ofReal.comp g.continuous_eval⟩
  have hGc : fourierCoeff G = realFourierCoeff g.eval :=
    funext fun η ↦ (realFourierCoeff_apply g.eval η).symm
  have hpt : ∀ x : UnitCircle, fourier (-ξ) x • ((f.eval x * g.eval x : ℝ) : ℂ) =
      ∑' η : ℤ, (fourier (-(ξ - η)) x • (f.eval x : ℂ)) * realFourierCoeff g.eval η := fun x ↦ by
    have hgx : (g.eval x : ℂ) = ∑' η : ℤ, realFourierCoeff g.eval η * fourier η x := by
      have h := (has_pointwise_sum_fourier_series_of_summable (hGc ▸ hg_norm.of_norm) x).tsum_eq
      rw [hGc] at h; simpa [G, smul_eq_mul] using h.symm
    have hs : Summable fun η : ℤ ↦ realFourierCoeff g.eval η * fourier η x :=
      Summable.of_norm (by simpa [norm_mul, fourier_apply] using hg_norm)
    rw [Complex.ofReal_mul, smul_eq_mul, hgx, ← mul_assoc, ← hs.tsum_mul_left]
    exact tsum_congr fun η ↦ by
      rw [smul_eq_mul, neg_sub, sub_eq_add_neg, add_comm, fourier_add]; ring
  have hint : ∀ η : ℤ, Integrable (fun x : UnitCircle ↦
      (fourier (-(ξ - η)) x • (f.eval x : ℂ)) * realFourierCoeff g.eval η) circleMeasure :=
    fun η ↦ (((fourier (-(ξ - η))).continuous.smul
      (Complex.continuous_ofReal.comp f.continuous_eval)).mul continuous_const)
      |>.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hdom : Summable fun η : ℤ ↦ ∫ x : UnitCircle,
      ‖(fourier (-(ξ - η)) x • (f.eval x : ℂ)) * realFourierCoeff g.eval η‖ ∂circleMeasure := by
    rw [show (fun η : ℤ ↦ ∫ x : UnitCircle,
        ‖(fourier (-(ξ - η)) x • (f.eval x : ℂ)) * realFourierCoeff g.eval η‖ ∂circleMeasure) =
        fun η ↦ (∫ x : UnitCircle, |f.eval x| ∂circleMeasure) * ‖realFourierCoeff g.eval η‖ by
      ext η; rw [← integral_mul_const]
      exact integral_congr_ae (Eventually.of_forall fun x ↦ by simp [smul_eq_mul, fourier_apply])]
    exact hg_norm.mul_left _
  rw [realFourierCoeff_apply, fourierCoeff, fourierConv]; simp_rw [hpt]
  rw [← integral_tsum_of_summable_integral_norm hint hdom]
  exact tsum_congr fun η ↦ by
    rw [integral_mul_const]; congr 1; exact (realFourierCoeff_apply f.eval (ξ - η)).symm

/-- Spacetime product-to-convolution identity on `SmoothSpacetimeFun`. -/
theorem SmoothSpacetimeFun.toTimeCoeff_mul (u v : SmoothSpacetimeFun) :
    (u.mul v).toTimeCoeff = fourierConvSTMap
      (summable_norm_fourierConvST_of_wiener_zero (u.memWienerST 0) (v.memWienerST 0)) := by
  ext ξ t
  rw [toTimeCoeff_apply, fourierConvSTMap_apply, fourierConvST,
    show (u.mul v).eval t.1 = fun x ↦ (u.slice t.1).eval x * (v.slice t.1).eval x from
      funext fun x ↦ by rw [u.mul_eval v t.1 x, u.slice_eval, v.slice_eval],
    realFourierCoeff_mul, fourierConv]
  exact tsum_congr fun η ↦ by simp [toTimeCoeff_apply, slice_eval]

/-- Lemma 2.5 on smooth periodic functions. -/
theorem SmoothPeriodicFun.dotWienerNorm_mul_le (f g : SmoothPeriodicFun) {s : ℝ} (hs : 0 ≤ s)
    (hg0 : realFourierCoeff g.eval 0 = 0) :
    dotWienerNorm (-s) (realFourierCoeff (fun x ↦ f.eval x * g.eval x)) ≤
      (2 : ℝ) ^ (s / 2) * wienerNorm s (realFourierCoeff f.eval) *
        dotWienerNorm (-s) (realFourierCoeff g.eval) := by
  rw [show realFourierCoeff (fun x ↦ f.eval x * g.eval x) =
      fourierConv (realFourierCoeff f.eval) (realFourierCoeff g.eval) from
    funext fun ξ ↦ realFourierCoeff_mul f g ξ]
  exact (dotWienerNorm_fourierConv_le hs (f.memWiener s) (g.memDotWiener (-s)) hg0).2

/-- Lemma 2.5 on smooth spacetime functions. -/
theorem SmoothSpacetimeFun.dotWienerSTNorm_mul_le (u v : SmoothSpacetimeFun) {s : ℝ} (hs : 0 ≤ s)
    (hv0 : ∀ t : TimeIcc, realFourierCoeff (v.eval t.1) 0 = 0) :
    dotWienerSTNorm (-s) (u.mul v).toTimeCoeff ≤
      (2 : ℝ) ^ (s / 2) * wienerSTNorm s u.toTimeCoeff * dotWienerSTNorm (-s) v.toTimeCoeff := by
  have hv0' : v.toTimeCoeff 0 = 0 := by ext t; rw [toTimeCoeff_apply, hv0 t]; rfl
  rw [u.toTimeCoeff_mul]
  exact (dotWienerSTNorm_fourierConvST_le hs (u.memWienerST s) (v.memDotWienerST (-s)) hv0').2

/-- Algebra inequality for smooth spacetime products in $\mathbb{A}^0_{x,t}$. -/
theorem SmoothSpacetimeFun.wienerSTNorm_zero_mul_le (u v : SmoothSpacetimeFun) :
    wienerSTNorm 0 (u.mul v).toTimeCoeff ≤
      wienerSTNorm 0 u.toTimeCoeff * wienerSTNorm 0 v.toTimeCoeff := by
  rw [u.toTimeCoeff_mul]
  exact (wienerSTNorm_zero_fourierConvST_le (u.memWienerST 0) (v.memWienerST 0)).2

/-- Submultiplicativity of powers in $\mathbb{A}^0_{x,t}$ for smooth spacetime functions. -/
theorem SmoothSpacetimeFun.wienerSTNorm_zero_pow_le (u : SmoothSpacetimeFun) (n : ℕ) :
    wienerSTNorm 0 (u.pow n).toTimeCoeff ≤ wienerSTNorm 0 u.toTimeCoeff ^ n := by
  induction n with
  | zero =>
    have hcoeff : ∀ ξ : ℤ, ‖(u.pow 0).toTimeCoeff ξ‖ = if ξ = 0 then (1 : ℝ) else 0 := fun ξ ↦ by
      have hpt : ∀ t : TimeIcc, (u.pow 0).toTimeCoeff ξ t = if ξ = 0 then (1 : ℂ) else 0 :=
        fun t ↦ by
          rw [toTimeCoeff_apply,
            show (u.pow 0).eval t.1 = fun _ ↦ (1 : ℝ) from funext fun _ ↦ by simp,
            realFourierCoeff_const]; split_ifs <;> simp
      refine le_antisymm ((ContinuousMap.norm_le _ (by split_ifs <;> norm_num)).mpr fun t ↦ by
          rw [hpt t]; split_ifs <;> simp) ?_
      have h0 := ContinuousMap.norm_coe_le_norm ((u.pow 0).toTimeCoeff ξ)
        ⟨0, left_mem_Icc.mpr zero_le_one⟩
      rw [hpt] at h0; split_ifs at h0 ⊢ <;> [simpa using h0; simp]
    rw [wienerSTNorm, _root_.pow_zero]; simp_rw [Real.rpow_zero, one_mul, hcoeff]
    rw [tsum_eq_single (0 : ℤ) (fun ξ hξ ↦ by simp [hξ])]; simp
  | succ k ih =>
    rw [pow_succ_eq_mul, _root_.pow_succ]
    exact (wienerSTNorm_zero_mul_le (u.pow k) u).trans
      (mul_le_mul_of_nonneg_right ih (wienerSTNorm_nonneg 0 u.toTimeCoeff))

end Papers.arxiv_2606_06916
