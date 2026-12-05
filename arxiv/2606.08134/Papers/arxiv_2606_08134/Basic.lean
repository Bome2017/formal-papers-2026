/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrea Braides, Abdilaziz Zoir Ugli
   Komilov, "Homogenization in fractional phase transitions at the critical scale",
   arXiv:2606.08134, https://arxiv.org/abs/2606.08134v1. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.BoundedVariation.BinaryJump
public import PaperLib.Analysis.CalculusOfVariations.FilterGamma
public import PaperLib.Analysis.Sobolev.FractionalInterval.TransitionLowerBound
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# Critical-Scale Fractional Phase Transitions with Periodic Oscillations

Definitions, assumptions `(A1)`–`(A3)`, critical oscillation scale exponent, kernel invariants,
energy functionals `criticalEnergy`, sharp-interface limit `sharpInterfaceLimit`, and interval
superadditivity for the $H^{1/2}$ phase-transition functionals of Braides–Komilov
(`arXiv:2606.08134`, Sections 2–4).

## Main declarations

* `Papers.arxiv_2606_08134.IsDoubleWellPotential`: assumptions `(A1)`–`(A2)` on a nonnegative
  continuous double-well potential `W : ℝ → ℝ` with wells at `{-1, 1}`.
* `Papers.arxiv_2606_08134.wellGapHeight`,
  `Papers.arxiv_2606_08134.IsDoubleWellPotential.wellGapHeight_pos`: positive lower bound
  `σ(τ) > 0` of `W` away from `{-1, 1}`.
* `Papers.arxiv_2606_08134.IsPeriodicKernel`, `Papers.arxiv_2606_08134.symmKernel`:
  assumption `(A3)` on a continuous, symmetric, `1`-periodic kernel `a : ℝ → ℝ → [α, β]`
  (`α > 0`), and its symmetrization.
* `Papers.arxiv_2606_08134.kernelDiagMin`, `Papers.arxiv_2606_08134.kernelMean`: diagonal
  minimum `a_min` and unit-square mean `ā`.
* `Papers.arxiv_2606_08134.IsCriticalOscillationScale`,
  `Papers.arxiv_2606_08134.effScaleExponent`, `Papers.arxiv_2606_08134.effectiveSurfaceDensity`:
  critical logarithmic scale ratio `λ₀`, effective exponent `λ = min λ₀ 1`, and surface energy
  density `8 ((1 - λ) a_min + λ ā)`.
* `Papers.arxiv_2606_08134.criticalEnergyOn`, `Papers.arxiv_2606_08134.criticalEnergyFun`,
  `Papers.arxiv_2606_08134.criticalEnergy`, `Papers.arxiv_2606_08134.sharpInterfaceLimitFun`,
  `Papers.arxiv_2606_08134.sharpInterfaceLimit`: critical-scale phase-transition energies and
  sharp-interface `Γ`-limit functional on `Lp ℝ 2 (volume.restrict (Ioo 0 1))`.

## Source correspondence

* `2026BK.tex`:
  * Section 2 (`(A1)`–`(A3)`, `\eqref{Functional}`, `\eqref{Gamma limit}`):
    `IsDoubleWellPotential`, `IsPeriodicKernel`, `symmKernel`, `IsCriticalOscillationScale`,
    `effScaleExponent`, `effectiveSurfaceDensity`, `criticalEnergy`, `sharpInterfaceLimit`.
  * Section 3 (`\ref{lower bound lemma}` well gap): `wellGapHeight`,
    `IsDoubleWellPotential.wellGapHeight_pos`.
  * Section 4 (localized functional `F_ε(u, I)`): `criticalEnergyOn`,
    `sum_criticalEnergyOn_le_criticalEnergyOn`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace TauCeti

export PaperLib.Analysis.CalculusOfVariations
  (HasGammaLiminf HasGammaLimsup TendstoGammaFilter
   hasGammaLiminf_iff hasGammaLimsup_iff tendstoGammaFilter_iff tendstoGammaFilter_atTop_iff)

end TauCeti

namespace Papers.arxiv_2606_08134

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal Interval

/-! ### Double-well potentials `(A1)`–`(A2)` and well-gap height -/

section Potential

/-- Double-well potential assumptions `(A1)`–`(A2)`: `W : ℝ → [0, ∞)` is continuous, satisfies
the `2`-growth condition `W x ≥ c₁ x² - c₂` (`c₁, c₂ > 0`), and vanishes precisely on
`{-1, 1}`. -/
def IsDoubleWellPotential (W : ℝ → ℝ) : Prop :=
  Continuous W ∧ (∀ x, 0 ≤ W x) ∧
    (∃ c₁ > 0, ∃ c₂ > 0, ∀ x, c₁ * x ^ 2 - c₂ ≤ W x) ∧
    (∀ x, W x = 0 ↔ x = -1 ∨ x = 1)

@[simp, grind =]
theorem isDoubleWellPotential_iff {W : ℝ → ℝ} :
    IsDoubleWellPotential W ↔
      Continuous W ∧ (∀ x, 0 ≤ W x) ∧
        (∃ c₁ > 0, ∃ c₂ > 0, ∀ x, c₁ * x ^ 2 - c₂ ≤ W x) ∧
        (∀ x, W x = 0 ↔ x = -1 ∨ x = 1) :=
  Iff.rfl

theorem IsDoubleWellPotential.continuous {W : ℝ → ℝ} (hW : IsDoubleWellPotential W) :
    Continuous W :=
  hW.1

theorem IsDoubleWellPotential.nonneg {W : ℝ → ℝ} (hW : IsDoubleWellPotential W) (x : ℝ) :
    0 ≤ W x :=
  hW.2.1 x

theorem IsDoubleWellPotential.growth {W : ℝ → ℝ} (hW : IsDoubleWellPotential W) :
    ∃ c₁ > 0, ∃ c₂ > 0, ∀ x, c₁ * x ^ 2 - c₂ ≤ W x :=
  hW.2.2.1

theorem IsDoubleWellPotential.eq_zero_iff {W : ℝ → ℝ} (hW : IsDoubleWellPotential W) (x : ℝ) :
    W x = 0 ↔ x = -1 ∨ x = 1 :=
  hW.2.2.2 x

theorem IsDoubleWellPotential.apply_neg_one {W : ℝ → ℝ} (hW : IsDoubleWellPotential W) :
    W (-1) = 0 :=
  (hW.eq_zero_iff (-1)).mpr (Or.inl rfl)

theorem IsDoubleWellPotential.apply_one {W : ℝ → ℝ} (hW : IsDoubleWellPotential W) :
    W 1 = 0 :=
  (hW.eq_zero_iff 1).mpr (Or.inr rfl)

theorem IsDoubleWellPotential.pos_of_ne {W : ℝ → ℝ} (hW : IsDoubleWellPotential W) {x : ℝ}
    (hm : x ≠ -1) (hp : x ≠ 1) : 0 < W x :=
  lt_of_le_of_ne (hW.nonneg x) fun h0 ↦ by
    rcases (hW.eq_zero_iff x).mp h0.symm with rfl | rfl <;> contradiction

/-- Minimum height `σ(τ) := inf {W(x) | ||x| - 1| ≥ τ}` of `W` outside `τ`-neighborhoods of
the wells `{-1, 1}`. -/
def wellGapHeight (W : ℝ → ℝ) (τ : ℝ) : ℝ :=
  sInf (W '' {x : ℝ | τ ≤ |(|x| - 1)|})

theorem wellGapHeight_def (W : ℝ → ℝ) (τ : ℝ) :
    wellGapHeight W τ = sInf (W '' {x : ℝ | τ ≤ |(|x| - 1)|}) :=
  rfl

/-- Every point `x` with `τ ≤ |(|x| - 1)|` satisfies `wellGapHeight W τ ≤ W x`. -/
theorem IsDoubleWellPotential.wellGapHeight_le {W : ℝ → ℝ} (hW : IsDoubleWellPotential W)
    {τ x : ℝ} (hx : τ ≤ |(|x| - 1)|) :
    wellGapHeight W τ ≤ W x := by
  rw [wellGapHeight_def]
  refine csInf_le ⟨0, ?_⟩ ⟨x, hx, rfl⟩
  rintro _ ⟨_, -, rfl⟩
  exact hW.nonneg _

/-- For any `τ > 0` and double-well potential `W`, the gap height `wellGapHeight W τ` is strictly
positive. -/
theorem IsDoubleWellPotential.wellGapHeight_pos {W : ℝ → ℝ} (hW : IsDoubleWellPotential W)
    {τ : ℝ} (hτ : 0 < τ) :
    0 < wellGapHeight W τ := by
  obtain ⟨c₁, hc₁, c₂, hc₂, hgrow⟩ := hW.growth
  let R : ℝ := max (τ + 1) (Real.sqrt ((c₂ + 1) / c₁) + 1)
  let K : Set ℝ := Icc (-R) R ∩ {x : ℝ | τ ≤ |(|x| - 1)|}
  have hK_comp : IsCompact K :=
    isCompact_Icc.inter_right
      (isClosed_le continuous_const ((continuous_abs.sub continuous_const).abs))
  have hx₀_mem : τ + 1 ∈ K := by
    refine ⟨⟨by linarith [le_max_left (τ + 1) (Real.sqrt ((c₂ + 1) / c₁) + 1)],
        le_max_left _ _⟩, ?_⟩
    simp only [mem_ofPred_eq, abs_of_pos (by linarith : 0 < τ + 1), add_sub_cancel_right,
      abs_of_pos hτ, le_refl]
  obtain ⟨x₀, hx₀, hx₀_min⟩ := hK_comp.exists_isMinOn ⟨τ + 1, hx₀_mem⟩ hW.continuous.continuousOn
  have hx₀_abs_ne : |x₀| ≠ 1 := fun h ↦ by
    have hge : τ ≤ |(|x₀| - 1)| := hx₀.2
    rw [h, sub_self, abs_zero] at hge
    linarith
  have hm₀_pos : 0 < W x₀ := hW.pos_of_ne
    (fun h ↦ hx₀_abs_ne (by rw [h, abs_neg, abs_one]))
    (fun h ↦ hx₀_abs_ne (by rw [h, abs_one]))
  have hlb : ∀ x, τ ≤ |(|x| - 1)| → min (W x₀) 1 ≤ W x := fun x hx ↦ by
    by_cases hxR : |x| ≤ R
    · exact (min_le_left _ _).trans (hx₀_min ⟨abs_le.mp hxR, hx⟩)
    · push Not at hxR
      have hsq : (c₂ + 1) / c₁ ≤ x ^ 2 := by
        have hR_ge : Real.sqrt ((c₂ + 1) / c₁) ≤ R :=
          (by linarith : Real.sqrt ((c₂ + 1) / c₁) ≤ Real.sqrt ((c₂ + 1) / c₁) + 1).trans
            (le_max_right _ _)
        have hsqrt : Real.sqrt ((c₂ + 1) / c₁) ≤ |x| := hR_ge.trans hxR.le
        have hle := pow_le_pow_left₀ (Real.sqrt_nonneg _) hsqrt 2
        rwa [Real.sq_sqrt (div_nonneg (by linarith) hc₁.le), sq_abs] at hle
      have hWx : 1 ≤ W x := by
        have hc1_le : c₂ + 1 ≤ c₁ * x ^ 2 := by
          simpa only [mul_comm] using (div_le_iff₀ hc₁).mp hsq
        linarith [hgrow x]
      exact (min_le_right _ _).trans hWx
  have hpos_min : 0 < min (W x₀) 1 := lt_min hm₀_pos zero_lt_one
  refine lt_of_lt_of_le hpos_min ?_
  rw [wellGapHeight_def]
  refine le_csInf ⟨W (τ + 1), ⟨τ + 1, hx₀_mem.2, rfl⟩⟩ ?_
  rintro _ ⟨x, hx, rfl⟩
  exact hlb x hx

/-- For any real `x`, `|(|x| - 1)| ≤ min |x - (-1)| |x - 1|`. -/
theorem abs_abs_sub_one_le_min_abs {x : ℝ} : |(|x| - 1)| ≤ min |x - (-1)| |x - 1| := by
  rw [sub_neg_eq_add]
  rcases le_total 0 x with hx | hx
  · rw [abs_of_nonneg hx]
    refine le_min ?_ le_rfl
    rw [abs_of_nonneg (by linarith : 0 ≤ x + 1)]
    rcases le_total x 1 with h | h
    · rw [abs_of_nonpos (by linarith)]; linarith
    · rw [abs_of_nonneg (by linarith)]; linarith
  · rw [abs_of_nonpos hx, show -x - 1 = -(x + 1) by ring, abs_neg]
    refine le_min le_rfl ?_
    rw [abs_of_nonpos (by linarith : x - 1 ≤ 0)]
    exact abs_le.mpr ⟨by linarith, by linarith⟩

end Potential

/-! ### Periodic symmetric kernels `(A3)`, kernel invariants, and uniform continuity -/

section Kernel

/-- Periodic coefficient assumptions `(A3)`: `a : ℝ² → [α, β]` is continuous, symmetric,
`1`-periodic in both variables, and uniformly bounded away from zero (`α > 0`). -/
def IsPeriodicKernel (a : ℝ → ℝ → ℝ) (α β : ℝ) : Prop :=
  0 < α ∧ Continuous (Function.uncurry a) ∧
    (∀ s t, a s t = a t s) ∧
    (∀ t, Function.Periodic (fun s ↦ a s t) 1) ∧
    (∀ s, Function.Periodic (fun t ↦ a s t) 1) ∧
    (∀ s t, a s t ∈ Icc α β)

@[simp, grind =]
theorem isPeriodicKernel_iff {a : ℝ → ℝ → ℝ} {α β : ℝ} :
    IsPeriodicKernel a α β ↔
      0 < α ∧ Continuous (Function.uncurry a) ∧
        (∀ s t, a s t = a t s) ∧
        (∀ t, Function.Periodic (fun s ↦ a s t) 1) ∧
        (∀ s, Function.Periodic (fun t ↦ a s t) 1) ∧
        (∀ s t, a s t ∈ Icc α β) :=
  Iff.rfl

theorem IsPeriodicKernel.alpha_pos {a : ℝ → ℝ → ℝ} {α β : ℝ}
    (ha : IsPeriodicKernel a α β) : 0 < α :=
  ha.1

theorem IsPeriodicKernel.alpha_le_beta {a : ℝ → ℝ → ℝ} {α β : ℝ}
    (ha : IsPeriodicKernel a α β) : α ≤ β :=
  (ha.2.2.2.2.2 0 0).1.trans (ha.2.2.2.2.2 0 0).2

theorem IsPeriodicKernel.beta_pos {a : ℝ → ℝ → ℝ} {α β : ℝ}
    (ha : IsPeriodicKernel a α β) : 0 < β :=
  ha.alpha_pos.trans_le ha.alpha_le_beta

theorem IsPeriodicKernel.continuous {a : ℝ → ℝ → ℝ} {α β : ℝ}
    (ha : IsPeriodicKernel a α β) : Continuous (Function.uncurry a) :=
  ha.2.1

theorem IsPeriodicKernel.symm {a : ℝ → ℝ → ℝ} {α β : ℝ}
    (ha : IsPeriodicKernel a α β) (s t : ℝ) : a s t = a t s :=
  ha.2.2.1 s t

theorem IsPeriodicKernel.periodic_fst {a : ℝ → ℝ → ℝ} {α β : ℝ}
    (ha : IsPeriodicKernel a α β) (t : ℝ) : Function.Periodic (fun s ↦ a s t) 1 :=
  ha.2.2.2.1 t

theorem IsPeriodicKernel.periodic_snd {a : ℝ → ℝ → ℝ} {α β : ℝ}
    (ha : IsPeriodicKernel a α β) (s : ℝ) : Function.Periodic (fun t ↦ a s t) 1 :=
  ha.2.2.2.2.1 s

theorem IsPeriodicKernel.mem_Icc {a : ℝ → ℝ → ℝ} {α β : ℝ}
    (ha : IsPeriodicKernel a α β) (s t : ℝ) : a s t ∈ Icc α β :=
  ha.2.2.2.2.2 s t

theorem IsPeriodicKernel.alpha_le {a : ℝ → ℝ → ℝ} {α β : ℝ}
    (ha : IsPeriodicKernel a α β) (s t : ℝ) : α ≤ a s t :=
  (ha.mem_Icc s t).1

theorem IsPeriodicKernel.le_beta {a : ℝ → ℝ → ℝ} {α β : ℝ}
    (ha : IsPeriodicKernel a α β) (s t : ℝ) : a s t ≤ β :=
  (ha.mem_Icc s t).2

theorem IsPeriodicKernel.nonneg {a : ℝ → ℝ → ℝ} {α β : ℝ}
    (ha : IsPeriodicKernel a α β) (s t : ℝ) : 0 ≤ a s t :=
  ha.alpha_pos.le.trans (ha.alpha_le s t)

/-- A continuous `(1, 1)`-periodic function on `ℝ²` is globally uniformly continuous. -/
theorem IsPeriodicKernel.uniformContinuous {a : ℝ → ℝ → ℝ} {α β : ℝ}
    (ha : IsPeriodicKernel a α β) : UniformContinuous (Function.uncurry a) := by
  let B : Set (ℝ × ℝ) := Icc (-1 : ℝ) 2 ×ˢ Icc (-1 : ℝ) 2
  have hB : IsCompact B := isCompact_Icc.prod isCompact_Icc
  have huc : UniformContinuousOn (Function.uncurry a) B :=
    hB.uniformContinuousOn_of_continuous ha.continuous.continuousOn
  rw [Metric.uniformContinuous_iff]
  intro η hη
  obtain ⟨δ₀, hδ₀, huc_δ⟩ := Metric.uniformContinuousOn_iff.mp huc η hη
  refine ⟨min δ₀ (1 / 2), lt_min hδ₀ (by norm_num), fun {p q} hpq ↦ ?_⟩
  let m : ℤ := ⌊q.1⌋
  let n : ℤ := ⌊q.2⌋
  let p' : ℝ × ℝ := (p.1 - m, p.2 - n)
  let q' : ℝ × ℝ := (q.1 - m, q.2 - n)
  have hqm : q.1 - m ∈ Ico (0 : ℝ) 1 :=
    ⟨sub_nonneg.mpr (Int.floor_le q.1), sub_lt_iff_lt_add'.mpr (Int.lt_floor_add_one q.1)⟩
  have hqn : q.2 - n ∈ Ico (0 : ℝ) 1 :=
    ⟨sub_nonneg.mpr (Int.floor_le q.2), sub_lt_iff_lt_add'.mpr (Int.lt_floor_add_one q.2)⟩
  have hpq_max : max |p.1 - q.1| |p.2 - q.2| < min δ₀ (1 / 2) := by
    simpa only [Prod.dist_eq, Real.dist_eq] using hpq
  have hpq1 : |p.1 - q.1| < 1 / 2 :=
    (le_max_left _ _).trans_lt (hpq_max.trans_le (min_le_right _ _))
  have hpq2 : |p.2 - q.2| < 1 / 2 :=
    (le_max_right _ _).trans_lt (hpq_max.trans_le (min_le_right _ _))
  have hp'_mem : p' ∈ B := by
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
    · have := (abs_lt.mp hpq1).1; dsimp [p']; linarith [hqm.1]
    · have := (abs_lt.mp hpq1).2; dsimp [p']; linarith [hqm.2]
    · have := (abs_lt.mp hpq2).1; dsimp [p']; linarith [hqn.1]
    · have := (abs_lt.mp hpq2).2; dsimp [p']; linarith [hqn.2]
  have hq'_mem : q' ∈ B :=
    ⟨⟨by linarith [hqm.1], by linarith [hqm.2]⟩, ⟨by linarith [hqn.1], by linarith [hqn.2]⟩⟩
  have hdist_eq : dist p' q' = dist p q := by
    simp only [Prod.dist_eq, Real.dist_eq, p', q']
    congr 1 <;> congr 1 <;> ring
  have hap : Function.uncurry a p = Function.uncurry a p' := by
    simp only [Function.uncurry_apply_pair, p']
    have h1 := ((ha.periodic_fst p.2).sub_int_mul_eq m (x := p.1)).symm
    have h2 := ((ha.periodic_snd (p.1 - m)).sub_int_mul_eq n (x := p.2)).symm
    simp only [mul_one] at h1 h2
    exact h1.trans h2
  have haq : Function.uncurry a q = Function.uncurry a q' := by
    simp only [Function.uncurry_apply_pair, q']
    have h1 := ((ha.periodic_fst q.2).sub_int_mul_eq m (x := q.1)).symm
    have h2 := ((ha.periodic_snd (q.1 - m)).sub_int_mul_eq n (x := q.2)).symm
    simp only [mul_one] at h1 h2
    exact h1.trans h2
  rw [hap, haq]
  exact huc_δ p' hp'_mem q' hq'_mem (hdist_eq.symm ▸ hpq.trans_le (min_le_left _ _))

/-- Symmetrized kernel `a_sym(s, t) := (a(s, t) + a(t, s)) / 2`. -/
def symmKernel (a : ℝ → ℝ → ℝ) (s t : ℝ) : ℝ :=
  (a s t + a t s) / 2

theorem symmKernel_def (a : ℝ → ℝ → ℝ) (s t : ℝ) :
    symmKernel a s t = (a s t + a t s) / 2 :=
  rfl

/-- Diagonal minimum `a_min := min {a(t, t) | t ∈ [0, 1]}`. -/
def kernelDiagMin (a : ℝ → ℝ → ℝ) : ℝ :=
  sInf ((fun t ↦ a t t) '' Icc 0 1)

theorem kernelDiagMin_def (a : ℝ → ℝ → ℝ) :
    kernelDiagMin a = sInf ((fun t ↦ a t t) '' Icc 0 1) :=
  rfl

/-- Unit-square integral mean `ā := ∫_0^1 ∫_0^1 a(s, t) dt ds`. -/
def kernelMean (a : ℝ → ℝ → ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..1, ∫ t in (0 : ℝ)..1, a s t

theorem kernelMean_def (a : ℝ → ℝ → ℝ) :
    kernelMean a = ∫ s in (0 : ℝ)..1, ∫ t in (0 : ℝ)..1, a s t :=
  rfl

theorem IsPeriodicKernel.kernelDiagMin_attained {a : ℝ → ℝ → ℝ} {α β : ℝ}
    (ha : IsPeriodicKernel a α β) :
    ∃ t_bar ∈ Icc (0 : ℝ) 1, a t_bar t_bar = kernelDiagMin a := by
  have hcont : Continuous fun t : ℝ ↦ a t t :=
    ha.continuous.comp (continuous_id.prodMk continuous_id)
  obtain ⟨t_bar, ht_bar, hmin⟩ := isCompact_Icc.exists_isMinOn ⟨(0 : ℝ), le_rfl, zero_le_one⟩
    hcont.continuousOn
  refine ⟨t_bar, ht_bar, ?_⟩
  symm
  refine csInf_eq_of_forall_ge_of_forall_gt_exists_lt
    ((nonempty_Icc.mpr (zero_le_one (α := ℝ))).image _) ?_ ?_
  · rintro _ ⟨t, ht, rfl⟩
    exact hmin ht
  · intro w hw
    exact ⟨a t_bar t_bar, ⟨t_bar, ht_bar, rfl⟩, hw⟩

theorem IsPeriodicKernel.kernelDiagMin_le {a : ℝ → ℝ → ℝ} {α β : ℝ}
    (ha : IsPeriodicKernel a α β) (t : ℝ) : kernelDiagMin a ≤ a t t := by
  have hper : Function.Periodic (fun s : ℝ ↦ a s s) 1 := fun s ↦ by
    have h1 := ha.periodic_fst (s + 1) s
    have h2 := ha.periodic_snd s s
    exact h1.trans h2
  have heq : a t t = a (Int.fract t) (Int.fract t) := by
    have h := hper.sub_int_mul_eq ⌊t⌋ (x := t)
    simpa only [Int.fract, mul_one] using h.symm
  rw [heq, kernelDiagMin_def]
  refine csInf_le ⟨α, ?_⟩ ⟨Int.fract t, ⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩, rfl⟩
  rintro _ ⟨s, -, rfl⟩
  exact ha.alpha_le s s

theorem IsPeriodicKernel.alpha_le_kernelDiagMin {a : ℝ → ℝ → ℝ} {α β : ℝ}
    (ha : IsPeriodicKernel a α β) : α ≤ kernelDiagMin a := by
  rw [kernelDiagMin_def]
  refine le_csInf ((nonempty_Icc.mpr (zero_le_one (α := ℝ))).image _) ?_
  rintro _ ⟨t, -, rfl⟩
  exact ha.alpha_le t t

theorem IsPeriodicKernel.kernelDiagMin_le_beta {a : ℝ → ℝ → ℝ} {α β : ℝ}
    (ha : IsPeriodicKernel a α β) : kernelDiagMin a ≤ β :=
  (ha.kernelDiagMin_le 0).trans (ha.le_beta 0 0)

theorem IsPeriodicKernel.kernelDiagMin_pos {a : ℝ → ℝ → ℝ} {α β : ℝ}
    (ha : IsPeriodicKernel a α β) : 0 < kernelDiagMin a :=
  ha.alpha_pos.trans_le ha.alpha_le_kernelDiagMin

theorem IsPeriodicKernel.alpha_le_kernelMean {a : ℝ → ℝ → ℝ} {α β : ℝ}
    (ha : IsPeriodicKernel a α β) : α ≤ kernelMean a := by
  rw [kernelMean_def]
  have hint_const : ∫ _s in (0 : ℝ)..1, ∫ _t in (0 : ℝ)..1, α = α := by simp
  rw [← hint_const]
  refine intervalIntegral.integral_mono_on zero_le_one
    (intervalIntegrable_const (μ := volume) (c := ∫ _t in (0 : ℝ)..1, α)) ?_ fun s _ ↦ ?_
  · exact Continuous.intervalIntegrable
      (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' ha.continuous 0 1) 0 1
  · refine intervalIntegral.integral_mono_on zero_le_one
      (intervalIntegrable_const (μ := volume) (c := α))
      ((ha.continuous.comp (continuous_const.prodMk continuous_id)).intervalIntegrable 0 1)
      fun t _ ↦ ha.alpha_le s t

theorem IsPeriodicKernel.kernelMean_le_beta {a : ℝ → ℝ → ℝ} {α β : ℝ}
    (ha : IsPeriodicKernel a α β) : kernelMean a ≤ β := by
  rw [kernelMean_def]
  have hint_const : ∫ _s in (0 : ℝ)..1, ∫ _t in (0 : ℝ)..1, β = β := by simp
  rw [← hint_const]
  refine intervalIntegral.integral_mono_on zero_le_one ?_
    (intervalIntegrable_const (μ := volume) (c := ∫ _t in (0 : ℝ)..1, β)) fun s _ ↦ ?_
  · exact Continuous.intervalIntegrable
      (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' ha.continuous 0 1) 0 1
  · refine intervalIntegral.integral_mono_on zero_le_one
      ((ha.continuous.comp (continuous_const.prodMk continuous_id)).intervalIntegrable 0 1)
      (intervalIntegrable_const (μ := volume) (c := β)) fun t _ ↦ ha.le_beta s t

theorem IsPeriodicKernel.kernelMean_pos {a : ℝ → ℝ → ℝ} {α β : ℝ}
    (ha : IsPeriodicKernel a α β) : 0 < kernelMean a :=
  ha.alpha_pos.trans_le ha.alpha_le_kernelMean

end Kernel

/-! ### Critical oscillation scale, effective surface density, and functionals -/

section Functionals

/-- Effective scale-coexistence exponent `λ := min λ₀ 1`. -/
def effScaleExponent (lam₀ : ℝ) : ℝ :=
  min lam₀ 1

theorem effScaleExponent_def (lam₀ : ℝ) : effScaleExponent lam₀ = min lam₀ 1 :=
  rfl

theorem effScaleExponent_le_one (lam₀ : ℝ) : effScaleExponent lam₀ ≤ 1 :=
  min_le_right _ _

/-- Assumption that the oscillation period `δ(ε)` satisfies `δ(ε) → 0⁺` and
`log δ(ε) / log ε → λ₀` as `ε → 0⁺`. -/
def IsCriticalOscillationScale (δ : ℝ → ℝ) (lam₀ : ℝ) : Prop :=
  Tendsto δ (𝓝[>] (0 : ℝ)) (𝓝[>] (0 : ℝ)) ∧
    Tendsto (fun ε ↦ Real.log (δ ε) / Real.log ε) (𝓝[>] (0 : ℝ)) (𝓝 lam₀)

@[simp, grind =]
theorem isCriticalOscillationScale_iff {δ : ℝ → ℝ} {lam₀ : ℝ} :
    IsCriticalOscillationScale δ lam₀ ↔
      Tendsto δ (𝓝[>] (0 : ℝ)) (𝓝[>] (0 : ℝ)) ∧
        Tendsto (fun ε ↦ Real.log (δ ε) / Real.log ε) (𝓝[>] (0 : ℝ)) (𝓝 lam₀) :=
  Iff.rfl

theorem IsCriticalOscillationScale.tendsto_pos {δ : ℝ → ℝ} {lam₀ : ℝ}
    (hδ : IsCriticalOscillationScale δ lam₀) : Tendsto δ (𝓝[>] (0 : ℝ)) (𝓝[>] (0 : ℝ)) :=
  hδ.1

theorem IsCriticalOscillationScale.tendsto_zero {δ : ℝ → ℝ} {lam₀ : ℝ}
    (hδ : IsCriticalOscillationScale δ lam₀) : Tendsto δ (𝓝[>] (0 : ℝ)) (𝓝 0) :=
  tendsto_nhds_of_tendsto_nhdsWithin hδ.1

theorem IsCriticalOscillationScale.tendsto_log_div {δ : ℝ → ℝ} {lam₀ : ℝ}
    (hδ : IsCriticalOscillationScale δ lam₀) :
    Tendsto (fun ε ↦ Real.log (δ ε) / Real.log ε) (𝓝[>] (0 : ℝ)) (𝓝 lam₀) :=
  hδ.2

/-- Every critical oscillation scale limit ratio `λ₀` is nonnegative. -/
theorem IsCriticalOscillationScale.nonneg {δ : ℝ → ℝ} {lam₀ : ℝ}
    (hδ : IsCriticalOscillationScale δ lam₀) : 0 ≤ lam₀ := by
  refine ge_of_tendsto hδ.2 ?_
  have h1 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε ∈ Ioo 0 1 := Ioo_mem_nhdsGT zero_lt_one
  have h2 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), δ ε ∈ Ioo 0 1 := hδ.1 (Ioo_mem_nhdsGT zero_lt_one)
  filter_upwards [h1, h2] with ε hε hδε
  exact div_nonneg_of_nonpos (Real.log_neg hδε.1 hδε.2).le (Real.log_neg hε.1 hε.2).le

theorem effScaleExponent_mem_Icc {lam₀ : ℝ} (hlam₀ : 0 ≤ lam₀) :
    effScaleExponent lam₀ ∈ Icc 0 1 :=
  ⟨le_min hlam₀ zero_le_one, min_le_right _ _⟩

/-- Effective sharp-interface surface energy density `8 ((1 - λ) a_min + λ ā)`. -/
def effectiveSurfaceDensity (a : ℝ → ℝ → ℝ) (lamEff : ℝ) : ℝ :=
  8 * ((1 - lamEff) * kernelDiagMin a + lamEff * kernelMean a)

theorem effectiveSurfaceDensity_def (a : ℝ → ℝ → ℝ) (lamEff : ℝ) :
    effectiveSurfaceDensity a lamEff =
      8 * ((1 - lamEff) * kernelDiagMin a + lamEff * kernelMean a) :=
  rfl

theorem IsPeriodicKernel.effectiveSurfaceDensity_pos {a : ℝ → ℝ → ℝ} {α β lamEff : ℝ}
    (ha : IsPeriodicKernel a α β) (hlam : lamEff ∈ Icc 0 1) :
    0 < effectiveSurfaceDensity a lamEff := by
  rw [effectiveSurfaceDensity_def]
  have hmin : α ≤ kernelDiagMin a := ha.alpha_le_kernelDiagMin
  have hmean : α ≤ kernelMean a := ha.alpha_le_kernelMean
  have hlin : α ≤ (1 - lamEff) * kernelDiagMin a + lamEff * kernelMean a := by
    calc α = (1 - lamEff) * α + lamEff * α := by ring
      _ ≤ (1 - lamEff) * kernelDiagMin a + lamEff * kernelMean a :=
        add_le_add (mul_le_mul_of_nonneg_left hmin (sub_nonneg.mpr hlam.2))
          (mul_le_mul_of_nonneg_left hmean hlam.1)
  linarith [ha.alpha_pos]

/-- Localized critical-scale transition energy `F_ε(u, (l, r))` on an open interval `(l, r)`. -/
def criticalEnergyOn (W : ℝ → ℝ) (a : ℝ → ℝ → ℝ) (δ ε l r : ℝ) (u : ℝ → ℝ) : EReal :=
  (slobodeckijTransitionEnergyWeighted W (fun s t ↦ a (s / δ) (t / δ)) ε l r u : EReal)

theorem criticalEnergyOn_def (W : ℝ → ℝ) (a : ℝ → ℝ → ℝ) (δ ε l r : ℝ) (u : ℝ → ℝ) :
    criticalEnergyOn W a δ ε l r u =
      (slobodeckijTransitionEnergyWeighted W (fun s t ↦ a (s / δ) (t / δ)) ε l r u : EReal) :=
  rfl

theorem criticalEnergyOn_nonneg (W : ℝ → ℝ) (a : ℝ → ℝ → ℝ) (δ ε l r : ℝ) (u : ℝ → ℝ) :
    0 ≤ criticalEnergyOn W a δ ε l r u :=
  EReal.coe_ennreal_nonneg _

theorem criticalEnergyOn_congr_ae (W : ℝ → ℝ) (a : ℝ → ℝ → ℝ) (δ ε l r : ℝ)
    {u v : ℝ → ℝ} (h : u =ᵐ[volume.restrict (Ioo l r)] v) :
    criticalEnergyOn W a δ ε l r u = criticalEnergyOn W a δ ε l r v := by
  simp only [criticalEnergyOn_def, slobodeckijTransitionEnergyWeighted_def]
  congr 1
  have hW : ∫⁻ t in Ioo l r, ENNReal.ofReal (W (u t)) =
      ∫⁻ t in Ioo l r, ENNReal.ofReal (W (v t)) :=
    lintegral_congr_ae (h.mono fun _ ht ↦ by dsimp only; rw [ht])
  have hK :
      (∫⁻ t in Ioo l r, ∫⁻ s in Ioo l r,
          ENNReal.ofReal (a (s / δ) (t / δ)) *
            (‖u t - u s‖ₑ ^ 2 / ENNReal.ofReal ((t - s) ^ 2))) =
        ∫⁻ t in Ioo l r, ∫⁻ s in Ioo l r,
          ENNReal.ofReal (a (s / δ) (t / δ)) *
            (‖v t - v s‖ₑ ^ 2 / ENNReal.ofReal ((t - s) ^ 2)) :=
    lintegral_congr_ae (h.mono fun _ ht ↦
      lintegral_congr_ae (h.mono fun _ hs ↦ by dsimp only; rw [ht, hs]))
  rw [hW, hK]

theorem criticalEnergyOn_mono_interval (W : ℝ → ℝ) (a : ℝ → ℝ → ℝ) (δ ε : ℝ)
    {l l' r' r : ℝ} (hl : l ≤ l') (hr : r' ≤ r) (u : ℝ → ℝ) :
    criticalEnergyOn W a δ ε l' r' u ≤ criticalEnergyOn W a δ ε l r u := by
  simp only [criticalEnergyOn_def, EReal.coe_ennreal_le_coe_ennreal_iff,
    slobodeckijTransitionEnergyWeighted_def]
  have hsub : Ioo l' r' ⊆ Ioo l r := Ioo_subset_Ioo hl hr
  refine add_le_add (mul_le_mul' le_rfl (lintegral_mono_set hsub))
    (mul_le_mul' le_rfl ?_)
  refine (lintegral_mono_set hsub).trans (lintegral_mono fun _ ↦ lintegral_mono_set hsub)

/-- Superadditivity of `criticalEnergyOn` over a finite family of pairwise disjoint subintervals
of `(l, r)`. -/
theorem sum_criticalEnergyOn_le_criticalEnergyOn {ι : Type*} (S : Finset ι)
    (l_sub r_sub : ι → ℝ) (W : ℝ → ℝ) (a : ℝ → ℝ → ℝ) (δ ε l r : ℝ)
    (hsub : ∀ i ∈ S, Ioo (l_sub i) (r_sub i) ⊆ Ioo l r)
    (hdisj : (S : Set ι).PairwiseDisjoint fun i ↦ Ioo (l_sub i) (r_sub i))
    (u : ℝ → ℝ) :
    ∑ i ∈ S, criticalEnergyOn W a δ ε (l_sub i) (r_sub i) u ≤
      criticalEnergyOn W a δ ε l r u := by
  let k : ℝ → ℝ → ℝ := fun s t ↦ a (s / δ) (t / δ)
  let ΦW : ℝ → ℝ≥0∞ := fun t ↦ ENNReal.ofReal (W (u t))
  let ΦK : ℝ → ℝ → ℝ≥0∞ := fun t s ↦
    ENNReal.ofReal (k s t) * (‖u t - u s‖ₑ ^ 2 / ENNReal.ofReal ((t - s) ^ 2))
  let E : ι → ℝ≥0∞ := fun i ↦
    slobodeckijTransitionEnergyWeighted W k ε (l_sub i) (r_sub i) u
  have hsum_coe :
      ∑ i ∈ S, criticalEnergyOn W a δ ε (l_sub i) (r_sub i) u =
        ((∑ i ∈ S, E i : ℝ≥0∞) : EReal) := by
    clear hsub hdisj
    induction S using Finset.cons_induction with
    | empty => simp
    | cons i S hi ih =>
      rw [Finset.sum_cons, Finset.sum_cons, EReal.coe_ennreal_add, ih]
      rfl
  rw [hsum_coe, criticalEnergyOn_def, EReal.coe_ennreal_le_coe_ennreal_iff]
  have hW_sum :
      ∑ i ∈ S, ∫⁻ t in Ioo (l_sub i) (r_sub i), ΦW t ≤ ∫⁻ t in Ioo l r, ΦW t := by
    rw [← lintegral_biUnion_finset hdisj (fun _ _ ↦ measurableSet_Ioo)]
    exact lintegral_mono_set (iUnion₂_subset hsub)
  have hK_sum :
      ∑ i ∈ S, ∫⁻ t in Ioo (l_sub i) (r_sub i), ∫⁻ s in Ioo (l_sub i) (r_sub i), ΦK t s ≤
        ∫⁻ t in Ioo l r, ∫⁻ s in Ioo l r, ΦK t s := by
    calc ∑ i ∈ S, ∫⁻ t in Ioo (l_sub i) (r_sub i), ∫⁻ s in Ioo (l_sub i) (r_sub i), ΦK t s
        ≤ ∑ i ∈ S, ∫⁻ t in Ioo (l_sub i) (r_sub i), ∫⁻ s in Ioo l r, ΦK t s :=
          Finset.sum_le_sum fun i hi ↦ lintegral_mono fun _ ↦ lintegral_mono_set (hsub i hi)
      _ = ∫⁻ t in ⋃ i ∈ S, Ioo (l_sub i) (r_sub i), ∫⁻ s in Ioo l r, ΦK t s :=
          (lintegral_biUnion_finset hdisj (fun _ _ ↦ measurableSet_Ioo) _).symm
      _ ≤ ∫⁻ t in Ioo l r, ∫⁻ s in Ioo l r, ΦK t s :=
          lintegral_mono_set (iUnion₂_subset hsub)
  calc ∑ i ∈ S, E i
      = ∑ i ∈ S, ((ENNReal.ofReal (ε * |Real.log ε|))⁻¹ * (∫⁻ t in Ioo (l_sub i) (r_sub i), ΦW t) +
          (ENNReal.ofReal |Real.log ε|)⁻¹ *
            ∫⁻ t in Ioo (l_sub i) (r_sub i), ∫⁻ s in Ioo (l_sub i) (r_sub i), ΦK t s) := rfl
    _ = (ENNReal.ofReal (ε * |Real.log ε|))⁻¹ *
            (∑ i ∈ S, ∫⁻ t in Ioo (l_sub i) (r_sub i), ΦW t) +
          (ENNReal.ofReal |Real.log ε|)⁻¹ *
            (∑ i ∈ S,
              ∫⁻ t in Ioo (l_sub i) (r_sub i), ∫⁻ s in Ioo (l_sub i) (r_sub i), ΦK t s) := by
          rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
    _ ≤ (ENNReal.ofReal (ε * |Real.log ε|))⁻¹ * (∫⁻ t in Ioo l r, ΦW t) +
          (ENNReal.ofReal |Real.log ε|)⁻¹ *
            ∫⁻ t in Ioo l r, ∫⁻ s in Ioo l r, ΦK t s :=
          add_le_add (mul_le_mul' le_rfl hW_sum) (mul_le_mul' le_rfl hK_sum)
    _ = slobodeckijTransitionEnergyWeighted W k ε l r u :=
          (slobodeckijTransitionEnergyWeighted_def W k ε l r u).symm

/-- Global critical-scale energy `F_ε(u)` evaluated on a function `u : ℝ → ℝ` over `(0, 1)`. -/
def criticalEnergyFun (W : ℝ → ℝ) (a : ℝ → ℝ → ℝ) (δ ε : ℝ) (u : ℝ → ℝ) : EReal :=
  criticalEnergyOn W a δ ε 0 1 u

theorem criticalEnergyFun_def (W : ℝ → ℝ) (a : ℝ → ℝ → ℝ) (δ ε : ℝ) (u : ℝ → ℝ) :
    criticalEnergyFun W a δ ε u = criticalEnergyOn W a δ ε 0 1 u :=
  rfl

theorem criticalEnergyFun_nonneg (W : ℝ → ℝ) (a : ℝ → ℝ → ℝ) (δ ε : ℝ) (u : ℝ → ℝ) :
    0 ≤ criticalEnergyFun W a δ ε u :=
  criticalEnergyOn_nonneg W a δ ε 0 1 u

theorem criticalEnergyFun_congr_ae (W : ℝ → ℝ) (a : ℝ → ℝ → ℝ) (δ ε : ℝ) {u v : ℝ → ℝ}
    (h : u =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] v) :
    criticalEnergyFun W a δ ε u = criticalEnergyFun W a δ ε v :=
  criticalEnergyOn_congr_ae W a δ ε 0 1 h

/-- Critical-scale energy functional `F_ε(u)` on the canonical space
`Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) 1))`. -/
def criticalEnergy (W : ℝ → ℝ) (a : ℝ → ℝ → ℝ) (δ ε : ℝ)
    (u : Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) 1))) : EReal :=
  criticalEnergyFun W a δ ε u

theorem criticalEnergy_def (W : ℝ → ℝ) (a : ℝ → ℝ → ℝ) (δ ε : ℝ)
    (u : Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) 1))) :
    criticalEnergy W a δ ε u = criticalEnergyFun W a δ ε u :=
  rfl

theorem criticalEnergy_nonneg (W : ℝ → ℝ) (a : ℝ → ℝ → ℝ) (δ ε : ℝ)
    (u : Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) 1))) :
    0 ≤ criticalEnergy W a δ ε u :=
  criticalEnergyFun_nonneg W a δ ε u

/-- Symmetrizing a nonnegative continuous kernel `a` leaves `criticalEnergyOn` unchanged for
every `AEMeasurable` function on `(l, r)`. -/
theorem criticalEnergyOn_symmKernel (W : ℝ → ℝ) {a : ℝ → ℝ → ℝ}
    (ha_cont : Continuous (Function.uncurry a)) (ha_nn : ∀ s t, 0 ≤ a s t)
    (δ ε l r : ℝ) {u : ℝ → ℝ} (hu : AEMeasurable u (volume.restrict (Ioo l r))) :
    criticalEnergyOn W (symmKernel a) δ ε l r u = criticalEnergyOn W a δ ε l r u := by
  let u₀ := hu.mk u
  have hae : u =ᵐ[volume.restrict (Ioo l r)] u₀ := hu.ae_eq_mk
  rw [criticalEnergyOn_congr_ae W (symmKernel a) δ ε l r hae,
    criticalEnergyOn_congr_ae W a δ ε l r hae]
  simp only [criticalEnergyOn_def, slobodeckijTransitionEnergyWeighted_def]
  congr 1; congr 1; congr 1
  let Q : ℝ → ℝ → ℝ≥0∞ := fun t s ↦ ‖u₀ t - u₀ s‖ₑ ^ 2 / ENNReal.ofReal ((t - s) ^ 2)
  let k : ℝ → ℝ → ℝ≥0∞ := fun s t ↦ ENNReal.ofReal (a (s / δ) (t / δ))
  have hk_meas : Measurable fun p : ℝ × ℝ ↦ k p.1 p.2 :=
    (ENNReal.continuous_ofReal.comp
      (ha_cont.comp ((continuous_fst.div_const δ).prodMk (continuous_snd.div_const δ)))).measurable
  have hQ_meas : Measurable fun p : ℝ × ℝ ↦ Q p.1 p.2 :=
    (((hu.measurable_mk.comp measurable_fst).sub
      (hu.measurable_mk.comp measurable_snd)).eNorm.pow_const 2).div
      (((measurable_fst.sub measurable_snd).pow_const 2).ennreal_ofReal)
  have hm_rev : Measurable fun p : ℝ × ℝ ↦ k p.1 p.2 * Q p.1 p.2 := hk_meas.mul hQ_meas
  have hswap : (∫⁻ t in Ioo l r, ∫⁻ s in Ioo l r, k t s * Q t s) =
      ∫⁻ t in Ioo l r, ∫⁻ s in Ioo l r, k s t * Q t s := by
    rw [lintegral_lintegral_swap hm_rev.aemeasurable]
    refine lintegral_congr fun s ↦ lintegral_congr fun t ↦ ?_
    dsimp only [Q]
    rw [show ‖u₀ s - u₀ t‖ₑ = ‖u₀ t - u₀ s‖ₑ by rw [← eNorm_neg, neg_sub],
      show (s - t) ^ 2 = (t - s) ^ 2 by ring]
  have hsplit : (∫⁻ t in Ioo l r, ∫⁻ s in Ioo l r,
        ENNReal.ofReal (symmKernel a (s / δ) (t / δ)) * Q t s) =
      (2 : ℝ≥0∞)⁻¹ *
        ((∫⁻ t in Ioo l r, ∫⁻ s in Ioo l r, k s t * Q t s) +
         (∫⁻ t in Ioo l r, ∫⁻ s in Ioo l r, k t s * Q t s)) := by
    have hmL : Measurable fun p : ℝ × ℝ ↦ k p.2 p.1 * Q p.1 p.2 :=
      (hk_meas.comp measurable_swap).mul hQ_meas
    have hinner : ∀ t : ℝ, (∫⁻ s in Ioo l r,
          ENNReal.ofReal (symmKernel a (s / δ) (t / δ)) * Q t s) =
        (2 : ℝ≥0∞)⁻¹ * ((∫⁻ s in Ioo l r, k s t * Q t s) + (∫⁻ s in Ioo l r, k t s * Q t s)) :=
      fun t ↦ by
        have hm1 : Measurable fun s ↦ k s t * Q t s :=
          hmL.comp (measurable_const.prodMk measurable_id)
        rw [← lintegral_add_left hm1, ← lintegral_const_mul' _ _ (by simp)]
        refine lintegral_congr fun s ↦ ?_
        simp only [symmKernel_def, k, div_eq_inv_mul,
          ENNReal.ofReal_mul (inv_nonneg.mpr zero_le_two),
          ENNReal.ofReal_add (ha_nn _ _) (ha_nn _ _)]
        have h2inv : ENNReal.ofReal (2 : ℝ)⁻¹ = (2 : ℝ≥0∞)⁻¹ := by
          rw [ENNReal.ofReal_inv_of_pos zero_lt_two, ENNReal.ofReal_ofNat]
        rw [h2inv, mul_add, add_mul, mul_assoc, mul_assoc, mul_add]
    simp_rw [hinner]
    rw [lintegral_const_mul' _ _ (by simp), lintegral_add_left hmL.lintegral_prod_right']
  rw [hsplit, hswap, ← two_mul, ← mul_assoc, ENNReal.inv_mul_cancel (by simp) (by simp), one_mul]

/-- Replacing an asymmetric continuous `(1, 1)`-periodic `[α, β]`-valued kernel `a` by its
symmetrization `symmKernel a` produces a valid `IsPeriodicKernel`. -/
theorem isPeriodicKernel_symmKernel {a : ℝ → ℝ → ℝ} {α β : ℝ} (hα : 0 < α)
    (hcont : Continuous (Function.uncurry a))
    (hper₁ : ∀ t, Function.Periodic (fun s ↦ a s t) 1)
    (hper₂ : ∀ s, Function.Periodic (fun t ↦ a s t) 1)
    (hbound : ∀ s t, a s t ∈ Icc α β) :
    IsPeriodicKernel (symmKernel a) α β := by
  refine ⟨hα, ?_, fun s t ↦ ?_, fun t s ↦ ?_, fun s t ↦ ?_, fun s t ↦ ?_⟩
  · have hcont' : Continuous fun p : ℝ × ℝ ↦ (a p.1 p.2 + a p.2 p.1) / 2 :=
      (hcont.add (hcont.comp continuous_swap)).div_const 2
    exact hcont'
  · simp only [symmKernel_def]; ring
  · simp only [symmKernel_def, hper₁ t s, hper₂ t s]
  · simp only [symmKernel_def, hper₂ s t, hper₁ s t]
  · simp only [symmKernel_def]
    exact ⟨by linarith [(hbound s t).1, (hbound t s).1],
      by linarith [(hbound s t).2, (hbound t s).2]⟩

/-- Symmetrizing the kernel leaves `criticalEnergy` on `Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) 1))`
unchanged. -/
theorem criticalEnergy_symmKernel (W : ℝ → ℝ) {a : ℝ → ℝ → ℝ}
    (ha_cont : Continuous (Function.uncurry a)) (ha_nn : ∀ s t, 0 ≤ a s t)
    (δ ε : ℝ) (u : Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) 1))) :
    criticalEnergy W (symmKernel a) δ ε u = criticalEnergy W a δ ε u := by
  rw [criticalEnergy_def, criticalEnergy_def, criticalEnergyFun_def, criticalEnergyFun_def]
  exact criticalEnergyOn_symmKernel W ha_cont ha_nn δ ε 0 1 (Lp.aestronglyMeasurable u).aemeasurable

/-- Critical-scale energy restricted to an arbitrary measurable subset `S ⊆ ℝ`. -/
def criticalEnergyOnSet (W : ℝ → ℝ) (a : ℝ → ℝ → ℝ) (δ ε : ℝ) (S : Set ℝ)
    (u : ℝ → ℝ) : EReal :=
  (((ENNReal.ofReal (ε * |Real.log ε|))⁻¹ * (∫⁻ t in S, ENNReal.ofReal (W (u t))) +
    (ENNReal.ofReal |Real.log ε|)⁻¹ *
      ∫⁻ t in S, ∫⁻ s in S,
        ENNReal.ofReal (a (s / δ) (t / δ)) *
          (‖u t - u s‖ₑ ^ 2 / ENNReal.ofReal ((t - s) ^ 2)) : ℝ≥0∞) : EReal)

theorem criticalEnergyOnSet_def (W : ℝ → ℝ) (a : ℝ → ℝ → ℝ) (δ ε : ℝ) (S : Set ℝ)
    (u : ℝ → ℝ) :
    criticalEnergyOnSet W a δ ε S u =
      (((ENNReal.ofReal (ε * |Real.log ε|))⁻¹ * (∫⁻ t in S, ENNReal.ofReal (W (u t))) +
        (ENNReal.ofReal |Real.log ε|)⁻¹ *
          ∫⁻ t in S, ∫⁻ s in S,
            ENNReal.ofReal (a (s / δ) (t / δ)) *
              (‖u t - u s‖ₑ ^ 2 / ENNReal.ofReal ((t - s) ^ 2)) : ℝ≥0∞) : EReal) :=
  rfl

theorem criticalEnergyOnSet_nonneg (W : ℝ → ℝ) (a : ℝ → ℝ → ℝ) (δ ε : ℝ) (S : Set ℝ)
    (u : ℝ → ℝ) :
    0 ≤ criticalEnergyOnSet W a δ ε S u :=
  EReal.coe_ennreal_nonneg _

theorem criticalEnergyOnSet_Ioo (W : ℝ → ℝ) (a : ℝ → ℝ → ℝ) (δ ε l r : ℝ) (u : ℝ → ℝ) :
    criticalEnergyOnSet W a δ ε (Ioo l r) u = criticalEnergyOn W a δ ε l r u := by
  rw [criticalEnergyOnSet_def, criticalEnergyOn_def, slobodeckijTransitionEnergyWeighted_def]

/-- Superadditivity separating a measurable subinterval `I ⊆ (l, r)` from its complement
`(l, r) \ I`. -/
theorem criticalEnergyOn_add_sdiff_le (W : ℝ → ℝ) (a : ℝ → ℝ → ℝ) (δ ε l r : ℝ)
    {I : Set ℝ} (hI_meas : MeasurableSet I) (hI_sub : I ⊆ Ioo l r) (u : ℝ → ℝ) :
    criticalEnergyOnSet W a δ ε I u + criticalEnergyOnSet W a δ ε (Ioo l r \ I) u ≤
      criticalEnergyOn W a δ ε l r u := by
  rw [criticalEnergyOnSet_def, criticalEnergyOnSet_def, criticalEnergyOn_def,
    slobodeckijTransitionEnergyWeighted_def, ← EReal.coe_ennreal_add,
    EReal.coe_ennreal_le_coe_ennreal_iff]
  have hdisj : Disjoint I (Ioo l r \ I) := disjoint_sdiff_self_right
  have hunion : I ∪ (Ioo l r \ I) = Ioo l r := union_sdiff_cancel hI_sub
  have hW : (∫⁻ t in I, ENNReal.ofReal (W (u t))) +
        (∫⁻ t in Ioo l r \ I, ENNReal.ofReal (W (u t))) =
      ∫⁻ t in Ioo l r, ENNReal.ofReal (W (u t)) := by
    rw [← lintegral_union (measurableSet_Ioo.diff hI_meas) hdisj, hunion]
  let ΦK : ℝ → ℝ → ℝ≥0∞ := fun t s ↦
    ENNReal.ofReal (a (s / δ) (t / δ)) * (‖u t - u s‖ₑ ^ 2 / ENNReal.ofReal ((t - s) ^ 2))
  have hK : (∫⁻ t in I, ∫⁻ s in I, ΦK t s) +
        (∫⁻ t in Ioo l r \ I, ∫⁻ s in Ioo l r \ I, ΦK t s) ≤
      ∫⁻ t in Ioo l r, ∫⁻ s in Ioo l r, ΦK t s := by
    calc (∫⁻ t in I, ∫⁻ s in I, ΦK t s) +
          (∫⁻ t in Ioo l r \ I, ∫⁻ s in Ioo l r \ I, ΦK t s)
        ≤ (∫⁻ t in I, ∫⁻ s in Ioo l r, ΦK t s) +
            (∫⁻ t in Ioo l r \ I, ∫⁻ s in Ioo l r, ΦK t s) :=
          add_le_add (lintegral_mono fun _ ↦ lintegral_mono_set hI_sub)
            (lintegral_mono fun _ ↦ lintegral_mono_set sdiff_subset)
      _ = ∫⁻ t in I ∪ (Ioo l r \ I), ∫⁻ s in Ioo l r, ΦK t s :=
          (lintegral_union (measurableSet_Ioo.diff hI_meas) hdisj).symm
      _ = ∫⁻ t in Ioo l r, ∫⁻ s in Ioo l r, ΦK t s := by rw [hunion]
  calc (ENNReal.ofReal (ε * |Real.log ε|))⁻¹ * (∫⁻ t in I, ENNReal.ofReal (W (u t))) +
        (ENNReal.ofReal |Real.log ε|)⁻¹ * (∫⁻ t in I, ∫⁻ s in I, ΦK t s) +
        ((ENNReal.ofReal (ε * |Real.log ε|))⁻¹ *
            (∫⁻ t in Ioo l r \ I, ENNReal.ofReal (W (u t))) +
          (ENNReal.ofReal |Real.log ε|)⁻¹ *
            (∫⁻ t in Ioo l r \ I, ∫⁻ s in Ioo l r \ I, ΦK t s))
      = (ENNReal.ofReal (ε * |Real.log ε|))⁻¹ *
            ((∫⁻ t in I, ENNReal.ofReal (W (u t))) +
              (∫⁻ t in Ioo l r \ I, ENNReal.ofReal (W (u t)))) +
          (ENNReal.ofReal |Real.log ε|)⁻¹ *
            ((∫⁻ t in I, ∫⁻ s in I, ΦK t s) +
              (∫⁻ t in Ioo l r \ I, ∫⁻ s in Ioo l r \ I, ΦK t s)) := by
        simp only [mul_add]; ac_rfl
    _ ≤ (ENNReal.ofReal (ε * |Real.log ε|))⁻¹ *
            (∫⁻ t in Ioo l r, ENNReal.ofReal (W (u t))) +
          (ENNReal.ofReal |Real.log ε|)⁻¹ *
            (∫⁻ t in Ioo l r, ∫⁻ s in Ioo l r, ΦK t s) := by
        rw [hW]; exact add_le_add le_rfl (mul_le_mul' le_rfl hK)

/-- The limiting sharp-interface energy `F(u)` on raw functions `u : ℝ → ℝ`:
`8 ((1 - λ) a_min + λ ā) #(S(u))` if `u ∈ BV((0, 1); {-1, 1})`, and `+∞` otherwise. -/
def sharpInterfaceLimitFun (a : ℝ → ℝ → ℝ) (lamEff : ℝ) (u : ℝ → ℝ) : EReal := by
  classical
  exact if MeasureTheory.MemBinaryBV 0 1 u then
    ((effectiveSurfaceDensity a lamEff *
        ((MeasureTheory.binaryJumpSet 0 1 u).card : ℝ) : ℝ) : EReal)
  else ⊤

theorem sharpInterfaceLimitFun_of_mem {a : ℝ → ℝ → ℝ} {lamEff : ℝ} {u : ℝ → ℝ}
    (hu : MeasureTheory.MemBinaryBV 0 1 u) :
    sharpInterfaceLimitFun a lamEff u =
      ((effectiveSurfaceDensity a lamEff *
          ((MeasureTheory.binaryJumpSet 0 1 u).card : ℝ) : ℝ) : EReal) := by
  classical
  simp [sharpInterfaceLimitFun, hu]

theorem sharpInterfaceLimitFun_of_not_mem {a : ℝ → ℝ → ℝ} {lamEff : ℝ} {u : ℝ → ℝ}
    (hu : ¬ MeasureTheory.MemBinaryBV 0 1 u) :
    sharpInterfaceLimitFun a lamEff u = ⊤ := by
  classical
  simp [sharpInterfaceLimitFun, hu]

theorem sharpInterfaceLimitFun_congr_ae (a : ℝ → ℝ → ℝ) (lamEff : ℝ) {u v : ℝ → ℝ}
    (h : u =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] v) :
    sharpInterfaceLimitFun a lamEff u = sharpInterfaceLimitFun a lamEff v := by
  by_cases hu : MeasureTheory.MemBinaryBV 0 1 u
  · have hv := hu.congr_ae h
    rw [sharpInterfaceLimitFun_of_mem hu, sharpInterfaceLimitFun_of_mem hv,
      MeasureTheory.binaryJumpSet_congr_ae h]
  · have hv : ¬ MeasureTheory.MemBinaryBV 0 1 v := fun hv' ↦ hu (hv'.congr_ae h.symm)
    rw [sharpInterfaceLimitFun_of_not_mem hu, sharpInterfaceLimitFun_of_not_mem hv]

@[simp]
theorem sharpInterfaceLimitFun_neg (a : ℝ → ℝ → ℝ) (lamEff : ℝ) (u : ℝ → ℝ) :
    sharpInterfaceLimitFun a lamEff (-u) = sharpInterfaceLimitFun a lamEff u := by
  by_cases hu : MeasureTheory.MemBinaryBV 0 1 u
  · have hneg : MeasureTheory.MemBinaryBV 0 1 (-u) :=
      (MeasureTheory.memBinaryBV_neg_iff 0 1 u).mpr hu
    rw [sharpInterfaceLimitFun_of_mem hneg, sharpInterfaceLimitFun_of_mem hu,
      MeasureTheory.binaryJumpSet_neg]
  · have hneg : ¬ MeasureTheory.MemBinaryBV 0 1 (-u) :=
      fun h ↦ hu ((MeasureTheory.memBinaryBV_neg_iff 0 1 u).mp h)
    rw [sharpInterfaceLimitFun_of_not_mem hneg, sharpInterfaceLimitFun_of_not_mem hu]

/-- Limiting sharp-interface energy `F(u)` on `Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) 1))`. -/
def sharpInterfaceLimit (a : ℝ → ℝ → ℝ) (lamEff : ℝ)
    (u : Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) 1))) : EReal :=
  sharpInterfaceLimitFun a lamEff u

theorem sharpInterfaceLimit_def (a : ℝ → ℝ → ℝ) (lamEff : ℝ)
    (u : Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) 1))) :
    sharpInterfaceLimit a lamEff u = sharpInterfaceLimitFun a lamEff u :=
  rfl

theorem sharpInterfaceLimit_of_mem {a : ℝ → ℝ → ℝ} {lamEff : ℝ}
    {u : Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) 1))} (hu : MeasureTheory.MemBinaryBV 0 1 u) :
    sharpInterfaceLimit a lamEff u =
      ((effectiveSurfaceDensity a lamEff *
          ((MeasureTheory.binaryJumpSet 0 1 u).card : ℝ) : ℝ) : EReal) :=
  sharpInterfaceLimitFun_of_mem hu

theorem sharpInterfaceLimit_of_not_mem {a : ℝ → ℝ → ℝ} {lamEff : ℝ}
    {u : Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) 1))} (hu : ¬ MeasureTheory.MemBinaryBV 0 1 u) :
    sharpInterfaceLimit a lamEff u = ⊤ :=
  sharpInterfaceLimitFun_of_not_mem hu

end Functionals

end Papers.arxiv_2606_08134

end
