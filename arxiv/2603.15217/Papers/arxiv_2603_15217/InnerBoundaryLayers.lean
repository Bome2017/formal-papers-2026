module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eleonora Agostinelli, Keith L. Chambers,
   Helen M. Byrne, Mohit P. Dalwadi, "A multiscale discrete-to-continuum framework for
   structured population models", arXiv:2603.15217 (v3), https://arxiv.org/abs/2603.15217.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.FiniteDifference.InnerMultiscale
public import PaperLib.NumericalAnalysis.FiniteDifference.PeriodicAdvection
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Order.Filter.AtTopBot.Defs
public import Mathlib.Order.Interval.Set.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Data.Finset.Max
import Mathlib.Topology.Algebra.GroupWithZero
import Mathlib.Topology.Continuous

/-!
# Section 4 (Part II): Inner Boundary Layers Across Characteristics and Wavefronts

Formalization of the moving-frame inner boundary-layer multiple-scales analysis across general
characteristic curves and the left and right wavefronts from Subsection 4.6
(`\label{sec:characteristics BL}`, "Resolving discontinuities across characteristics") of
Agostinelli, Chambers, Byrne, and Dalwadi (`arXiv:2603.15217v3`), proved under standard Lean axioms:

1. **Characteristic inner coordinates, coefficients, and leading-order structure**: defines the
   stretched characteristic coordinate `charInnerCoord`, diffusion coefficient `charDiffusionCoeff`,
   spatial advection-velocity derivative `charVelDeriv` (with `charVelDeriv_eq_sub`), and
   characteristic curve predicate `IsCharacteristicCurve`; proves leading-order short-scale
   structure (`characteristic_inner_leading_order_const`) for both `k^+_c ≠ k^-_c` and the
   equal-rate stagnation limit `k^+_c = k^-_c ≠ 0`; and proves focusing `K'_c < 0`
   (`characteristic_focusing_neg`).
2. **Wavefront trajectories, parabolic inner PDE, `O(√ε)` discrete residuals, and steady-state
   coalescence**: defines `IsWavefrontCharacteristic` (`s₀ = 0` for the left wavefront and `s₀ = 1`
   for the right wavefront) and links it to `IsCharacteristicCurve`
   (`isWavefrontCharacteristic_iff_curve`); defines `IsWavefrontInnerSol` and its alias
   `IsCharacteristicInnerSol` (with divergence-form equivalences `wavefront_inner_flux_eq` and
   `characteristic_inner_flux_eq`); proves `O(1/√ε)`/`O(1)` periodic solvability and `O(√ε)`
   moving-frame discrete residual bounds (`wavefront_inner_pde_and_remainder` and the
   `ε`-rescaled expansion `characteristic_inner_rescaled_remainder`); and proves steady-state
   coalescence at the limiting stagnation point `s_c`
   (`wavefront_coalesces_at_stagnation_steady_state`).

## Main declarations

* Characteristic inner layer: `charInnerCoord`, `charInnerCoord_def`, `charInnerCoord_apply`,
  `charInnerCoord_eq_div`, `charDiffusionCoeff`, `charDiffusionCoeff_def`,
  `charDiffusionCoeff_apply`, `charVelDeriv`, `charVelDeriv_def`, `charVelDeriv_apply`,
  `charVelDeriv_eq_sub`, `IsCharacteristicCurve`, `isCharacteristicCurve_def`,
  `isCharacteristicCurve_iff`, `characteristic_inner_leading_order_const`,
  `characteristic_focusing_neg`.
* Wavefront inner layers and coalescence: `IsWavefrontCharacteristic`,
  `isWavefrontCharacteristic_def`, `isWavefrontCharacteristic_iff`,
  `isWavefrontCharacteristic_iff_curve`, `IsWavefrontInnerSol`, `isWavefrontInnerSol_def`,
  `isWavefrontInnerSol_iff`, `IsCharacteristicInnerSol`, `wavefront_inner_flux_eq`,
  `characteristic_inner_flux_eq`, `wavefront_inner_pde_and_remainder`,
  `characteristic_inner_rescaled_remainder`, `wavefront_coalesces_at_stagnation_steady_state`.

## Source correspondence

* `main.tex` (`arXiv:2603.15217v3`, Subsection 4.6,
  `\label{sec:characteristics BL}`):
  - `\label{eq:characteristic definition}`: `IsCharacteristicCurve`, `isCharacteristicCurve_def`,
    `isCharacteristicCurve_iff`.
  - `\label{eq:inner_variables_definition_characteristic}`: `charInnerCoord`,
    `charInnerCoord_def`, `charInnerCoord_apply`, `charInnerCoord_eq_div`.
  - `\label{eq:asymptotic_expansion_zero_advection_BL}`:
    `characteristic_inner_rescaled_remainder`.
  - `\label{eq:stagnation BL leading order eq}`, `\label{eq:stagnantion BL leading order solution}`:
    `characteristic_inner_leading_order_const`.
  - `\label{eq:order_sqrt_characteristics_BL}`, `\label{eq:next_order_equality}`,
    `\label{eq:characteristics BL solvability condition}`: `charDiffusionCoeff`, `charVelDeriv`,
    `charVelDeriv_eq_sub`, `IsWavefrontInnerSol`, `IsCharacteristicInnerSol`,
    `wavefront_inner_flux_eq`, `characteristic_inner_flux_eq`, `characteristic_focusing_neg`,
    `wavefront_inner_pde_and_remainder`.
  - `\label{eq:wavefronts ICs}` and steady-state coalescence into IN4:
    `IsWavefrontCharacteristic`, `isWavefrontCharacteristic_iff_curve`,
    `wavefront_coalesces_at_stagnation_steady_state`.
-/

public section

namespace Papers.arxiv_2603_15217

open Filter Metric Real Set
open scoped Nat Topology

noncomputable section

section PeriodicHelpers

private lemma periodicAdvDiffOp_eq_const_imp_zero
    (p : ℕ) [NeZero p] (kPlus kMinus h : ℝ) (v : EuclideanSpace ℝ (Fin p))
    (hv : NumericalAnalysis.periodicAdvDiffOp (p := p) kPlus kMinus v =
      NumericalAnalysis.periodicConst ℝ p h) :
    h = 0 := by
  have hsum : ∑ i : Fin p,
      NumericalAnalysis.periodicAdvDiffOp (p := p) kPlus kMinus v i = (p : ℝ) * h := by
    rw [hv]
    simp [NumericalAnalysis.periodicConst_apply]
  have hzero : ∑ i : Fin p,
      NumericalAnalysis.periodicAdvDiffOp (p := p) kPlus kMinus v i = 0 := by
    simp_rw [NumericalAnalysis.periodicAdvDiffOp_apply, Finset.sum_add_distrib,
      Finset.sum_sub_distrib, ← Finset.mul_sum]
    have hs1 : ∑ i : Fin p, v (i + 1) = ∑ i : Fin p, v i :=
      Equiv.sum_comp (Equiv.addRight (1 : Fin p)) v
    have hs2 : ∑ i : Fin p, v (i - 1) = ∑ i : Fin p, v i :=
      Equiv.sum_comp (Equiv.subRight (1 : Fin p)) v
    rw [hs1, hs2]
    ring
  have hp_ne : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne p)
  exact (mul_eq_zero.mp (hsum.symm.trans hzero)).resolve_left hp_ne

private lemma periodicAdvDiffOp_eq_zero_iff_const
    (p : ℕ) [NeZero p] {kPlus kMinus : ℝ} (hkPlus : 0 ≤ kPlus) (hkMinus : 0 ≤ kMinus)
    (hpos : 0 < kPlus + kMinus) (v : EuclideanSpace ℝ (Fin p)) :
    NumericalAnalysis.periodicAdvDiffOp (p := p) kPlus kMinus v = 0 ↔
      ∃ c : ℝ, v = NumericalAnalysis.periodicConst ℝ p c := by
  refine ⟨fun hv ↦ ?_, ?_⟩
  · obtain ⟨i₀, _, hi₀⟩ := Finset.exists_max_image Finset.univ v Finset.univ_nonempty
    have hmax_step : ∀ i : Fin p, v i = v i₀ →
        (0 < kMinus → v (i + 1) = v i₀) ∧ (0 < kPlus → v (i - 1) = v i₀) := by
      intro i hi
      have hi_op : kMinus * (v (i + 1) - v i) + kPlus * (v (i - 1) - v i) = 0 := by
        have hvi : NumericalAnalysis.periodicAdvDiffOp (p := p) kPlus kMinus v i = 0 := by
          rw [hv, PiLp.zero_apply]
        rw [NumericalAnalysis.periodicAdvDiffOp_apply] at hvi
        linarith
      have h1_le : v (i + 1) - v i ≤ 0 := sub_nonpos.mpr (hi ▸ hi₀ (i + 1) (Finset.mem_univ _))
      have h2_le : v (i - 1) - v i ≤ 0 := sub_nonpos.mpr (hi ▸ hi₀ (i - 1) (Finset.mem_univ _))
      have hm1 : kMinus * (v (i + 1) - v i) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hkMinus h1_le
      have hm2 : kPlus * (v (i - 1) - v i) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hkPlus h2_le
      refine ⟨fun hkm ↦ ?_, fun hkp ↦ ?_⟩
      · have hprod0 : kMinus * (v (i + 1) - v i) = 0 := by linarith
        have hdiff0 : v (i + 1) - v i = 0 := (mul_eq_zero.mp hprod0).resolve_left hkm.ne'
        linarith
      · have hprod0 : kPlus * (v (i - 1) - v i) = 0 := by linarith
        have hdiff0 : v (i - 1) - v i = 0 := (mul_eq_zero.mp hprod0).resolve_left hkp.ne'
        linarith
    refine ⟨v i₀, ?_⟩
    ext j
    rw [NumericalAnalysis.periodicConst_apply]
    have hofNat_succ : ∀ k : ℕ, Fin.ofNat p (k + 1) = Fin.ofNat p k + 1 :=
      fun k ↦ Fin.ext (by simp [Fin.add_def, Nat.add_mod])
    have hofNat_self : ∀ i : Fin p, Fin.ofNat p i.val = i :=
      fun i ↦ Fin.ext (Nat.mod_eq_of_lt i.isLt)
    by_cases hkm : 0 < kMinus
    · have hnat : ∀ k : ℕ, v (i₀ + Fin.ofNat p k) = v i₀ := by
        intro k
        induction k with
        | zero => simp
        | succ m ih =>
          rw [hofNat_succ, ← add_assoc]
          exact (hmax_step (i₀ + Fin.ofNat p m) ih).1 hkm
      have hj : i₀ + Fin.ofNat p (j - i₀).val = j := by
        rw [hofNat_self, add_sub_cancel]
      simpa only [hj] using hnat (j - i₀).val
    · have hkp : 0 < kPlus := by linarith
      have hnat : ∀ k : ℕ, v (i₀ - Fin.ofNat p k) = v i₀ := by
        intro k
        induction k with
        | zero => simp
        | succ m ih =>
          rw [hofNat_succ, ← sub_sub]
          exact (hmax_step (i₀ - Fin.ofNat p m) ih).2 hkp
      have hj : i₀ - Fin.ofNat p (i₀ - j).val = j := by
        rw [hofNat_self, sub_sub_cancel]
      simpa only [hj] using hnat (i₀ - j).val
  · rintro ⟨c, rfl⟩
    exact NumericalAnalysis.periodicAdvDiffOp_periodicConst_eq_zero kPlus kMinus c

private lemma periodicAdvDiffOp_balance_iff
    (p : ℕ) [NeZero p] {kPlus kMinus : ℝ} (hkPlus : 0 ≤ kPlus) (hkMinus : 0 ≤ kMinus)
    (hpos : 0 < kPlus + kMinus) (lhs rhs : ℝ) (u₁Per : EuclideanSpace ℝ (Fin p)) :
    (∀ i : Fin p,
      lhs = rhs + NumericalAnalysis.periodicAdvDiffOp (p := p) kPlus kMinus u₁Per i) ↔
      ((∃ b : ℝ, u₁Per = NumericalAnalysis.periodicConst ℝ p b) ∧ lhs = rhs) := by
  refine ⟨fun hbal ↦ ?_, ?_⟩
  · set h : ℝ := lhs - rhs
    have hop :
        NumericalAnalysis.periodicAdvDiffOp (p := p) kPlus kMinus u₁Per =
          NumericalAnalysis.periodicConst ℝ p h := by
      ext i
      rw [NumericalAnalysis.periodicConst_apply]
      linarith [hbal i]
    have hh0 : h = 0 := periodicAdvDiffOp_eq_const_imp_zero p kPlus kMinus h u₁Per hop
    have hpde : lhs = rhs := by linarith
    have hop0 : NumericalAnalysis.periodicAdvDiffOp (p := p) kPlus kMinus u₁Per = 0 := by
      rw [hop, hh0, NumericalAnalysis.periodicConst_zero]
    exact ⟨(periodicAdvDiffOp_eq_zero_iff_const p hkPlus hkMinus hpos u₁Per).mp hop0, hpde⟩
  · rintro ⟨⟨b, rfl⟩, hpde⟩ i
    have hzero :
        NumericalAnalysis.periodicAdvDiffOp (p := p) kPlus kMinus
          (NumericalAnalysis.periodicConst ℝ p b) i = 0 := by
      rw [NumericalAnalysis.periodicAdvDiffOp_periodicConst_eq_zero, PiLp.zero_apply]
    linarith

end PeriodicHelpers

/-! ## 1. Characteristic Inner Boundary Layer Coordinates and Leading-Order Structure -/

section CharacteristicInnerLayer

/-- Stretched moving-frame inner coordinate `Real.sqrt ε * (n - c t / ε)` around a
characteristic curve `s = c t` (`\label{eq:inner_variables_definition_characteristic}`). -/
def charInnerCoord (c : ℝ → ℝ) (ε : ℝ) (n : ℕ) (t : ℝ) : ℝ :=
  Real.sqrt ε * ((n : ℝ) - c t / ε)

/-- Definitional expansion of `charInnerCoord`. -/
theorem charInnerCoord_def (c : ℝ → ℝ) (ε : ℝ) (n : ℕ) (t : ℝ) :
    charInnerCoord c ε n t = Real.sqrt ε * ((n : ℝ) - c t / ε) := by rfl

/-- Evaluation of `charInnerCoord`. -/
@[simp, grind =]
theorem charInnerCoord_apply (c : ℝ → ℝ) (ε : ℝ) (n : ℕ) (t : ℝ) :
    charInnerCoord c ε n t = Real.sqrt ε * ((n : ℝ) - c t / ε) := by rfl

/-- Quotient representation `((n : ℝ) * ε - c t) / Real.sqrt ε` of `charInnerCoord` when
`0 < ε`. -/
theorem charInnerCoord_eq_div (c : ℝ → ℝ) {ε : ℝ} (hε : 0 < ε) (n : ℕ) (t : ℝ) :
    charInnerCoord c ε n t = ((n : ℝ) * ε - c t) / Real.sqrt ε := by
  have hsqrt_ne : Real.sqrt ε ≠ 0 := (Real.sqrt_pos.mpr hε).ne'
  rw [charInnerCoord_apply]
  field_simp
  rw [Real.sq_sqrt hε.le]

/-- Effective inner diffusion coefficient `D_c(t) = (k^+(c(t), t) + k^-(c(t), t)) / 2` along a
characteristic curve `c` (`\label{eq:characteristics BL solvability condition}`). -/
def charDiffusionCoeff (kPlus kMinus : ℝ → ℝ → ℝ) (c : ℝ → ℝ) (t : ℝ) : ℝ :=
  (kPlus (c t) t + kMinus (c t) t) / 2

/-- Definitional expansion of `charDiffusionCoeff`. -/
theorem charDiffusionCoeff_def (kPlus kMinus : ℝ → ℝ → ℝ) (c : ℝ → ℝ) (t : ℝ) :
    charDiffusionCoeff kPlus kMinus c t = (kPlus (c t) t + kMinus (c t) t) / 2 := by rfl

/-- Evaluation of `charDiffusionCoeff`. -/
@[simp, grind =]
theorem charDiffusionCoeff_apply (kPlus kMinus : ℝ → ℝ → ℝ) (c : ℝ → ℝ) (t : ℝ) :
    charDiffusionCoeff kPlus kMinus c t = (kPlus (c t) t + kMinus (c t) t) / 2 := by rfl

/-- Spatial derivative of the advection velocity `K'_c(t) = ∂_s (k^+ - k^-)(c(t), t)` along a
characteristic curve `c` (`\label{eq:characteristics BL solvability condition}`). -/
def charVelDeriv (kPlus kMinus : ℝ → ℝ → ℝ) (c : ℝ → ℝ) (t : ℝ) : ℝ :=
  deriv (fun y ↦ kPlus y t - kMinus y t) (c t)

/-- Definitional expansion of `charVelDeriv`. -/
theorem charVelDeriv_def (kPlus kMinus : ℝ → ℝ → ℝ) (c : ℝ → ℝ) (t : ℝ) :
    charVelDeriv kPlus kMinus c t = deriv (fun y ↦ kPlus y t - kMinus y t) (c t) := by rfl

/-- Evaluation of `charVelDeriv`. -/
@[simp, grind =]
theorem charVelDeriv_apply (kPlus kMinus : ℝ → ℝ → ℝ) (c : ℝ → ℝ) (t : ℝ) :
    charVelDeriv kPlus kMinus c t = deriv (fun y ↦ kPlus y t - kMinus y t) (c t) := by rfl

/-- Decomposition `K'_c(t) = ∂^1 k^+_c(t) - ∂^1 k^-_c(t)` when both rates are differentiable in
structure space at `c t`. -/
theorem charVelDeriv_eq_sub {kPlus kMinus : ℝ → ℝ → ℝ} {c : ℝ → ℝ} {t : ℝ}
    (hkPlus : DifferentiableAt ℝ (fun y ↦ kPlus y t) (c t))
    (hkMinus : DifferentiableAt ℝ (fun y ↦ kMinus y t) (c t)) :
    charVelDeriv kPlus kMinus c t =
      deriv (fun y ↦ kPlus y t) (c t) - deriv (fun y ↦ kMinus y t) (c t) := by
  rw [charVelDeriv_apply]
  exact deriv_fun_sub hkPlus hkMinus

/-- Characteristic curve predicate `c'(t) = k^+(c(t), t) - k^-(c(t), t)` on time set `I`
(`\label{eq:characteristic definition}`). -/
def IsCharacteristicCurve (kPlus kMinus : ℝ → ℝ → ℝ) (I : Set ℝ) (c : ℝ → ℝ) : Prop :=
  ∀ t ∈ I, HasDerivAt c (kPlus (c t) t - kMinus (c t) t) t

/-- Definitional expansion of `IsCharacteristicCurve`. -/
theorem isCharacteristicCurve_def (kPlus kMinus : ℝ → ℝ → ℝ) (I : Set ℝ) (c : ℝ → ℝ) :
    IsCharacteristicCurve kPlus kMinus I c =
      (∀ t ∈ I, HasDerivAt c (kPlus (c t) t - kMinus (c t) t) t) := by rfl

/-- Characterization of `IsCharacteristicCurve`. -/
@[simp, grind =]
theorem isCharacteristicCurve_iff (kPlus kMinus : ℝ → ℝ → ℝ) (I : Set ℝ) (c : ℝ → ℝ) :
    IsCharacteristicCurve kPlus kMinus I c ↔
      ∀ t ∈ I, HasDerivAt c (kPlus (c t) t - kMinus (c t) t) t := by rfl

/-- Leading-order discrete equation in the characteristic inner boundary layer
(`\label{eq:stagnation BL leading order eq}`–`\label{eq:stagnantion BL leading order solution}`):
(1) when `0 < kPlus x₀ t`, `0 < kMinus x₀ t`, and `kPlus x₀ t ≠ kMinus x₀ t`, any `u₀ : ℤ → ℝ`
annihilated by `NumericalAnalysis.seqAdvDiffOp (kPlus x₀ t) (kMinus x₀ t)` has the exponential
form `A + B * (kPlus x₀ t / kMinus x₀ t) ^ n`, and boundedness forces it to be constant;
(2) at the equal-rate stagnation case `kPlus x₀ t = kMinus x₀ t ≠ 0`, boundedness also forces
`u₀` to be constant in `n`. -/
theorem characteristic_inner_leading_order_const
    {kPlus kMinus : ℝ → ℝ → ℝ} {x₀ t : ℝ} {u₀ : ℤ → ℝ}
    (hu₀ : ∀ n : ℤ, NumericalAnalysis.seqAdvDiffOp (kPlus x₀ t) (kMinus x₀ t) u₀ n = 0) :
    ((0 < kPlus x₀ t → 0 < kMinus x₀ t → kPlus x₀ t ≠ kMinus x₀ t →
      (∃ A B : ℝ, ∀ n : ℤ, u₀ n = A + B * (kPlus x₀ t / kMinus x₀ t) ^ n) ∧
      ((∃ M : ℝ, ∀ n : ℤ, |u₀ n| ≤ M) → ∀ n : ℤ, u₀ n = u₀ 0))) ∧
    ((kPlus x₀ t = kMinus x₀ t → kPlus x₀ t ≠ 0 →
      (∃ M : ℝ, ∀ n : ℤ, |u₀ n| ≤ M) → ∀ n : ℤ, u₀ n = u₀ 0)) := by
  refine ⟨fun hkP hkM hne ↦ ⟨(NumericalAnalysis.seqAdvDiffOp_eq_zero_iff_zpow
    hkP.ne' hkM.ne' hne u₀).mp hu₀, fun hbdd n ↦ ?_⟩, fun heq hne hbdd n ↦ ?_⟩
  · obtain ⟨A, hA⟩ :=
      NumericalAnalysis.eq_const_of_seqAdvDiffOp_eq_zero_of_bdd hkP hkM hne hu₀ hbdd
    exact (hA n).trans (hA 0).symm
  · rw [← heq] at hu₀
    obtain ⟨A, hA⟩ := NumericalAnalysis.eq_const_of_seqAdvDiffOp_same_eq_zero_of_bdd hne hu₀ hbdd
    exact (hA n).trans (hA 0).symm

/-- Focusing sign `K'_c(t) < 0` along a characteristic curve `c`: when `kPlus (·, t)` is antitone
and `kMinus (·, t)` is monotone with nonzero spatial derivative `K'_c(t) ≠ 0`, the characteristic
advection gradient is strictly negative, focusing the inner layer towards `s̃ = 0`. -/
theorem characteristic_focusing_neg {kPlus kMinus : ℝ → ℝ → ℝ} {c : ℝ → ℝ} {t : ℝ}
    (hkPlus_anti : Antitone (fun y ↦ kPlus y t))
    (hkMinus_mono : Monotone (fun y ↦ kMinus y t))
    (hne : deriv (fun y ↦ kPlus y t - kMinus y t) (c t) ≠ 0) :
    charVelDeriv kPlus kMinus c t < 0 := by
  have hanti : Antitone (fun y ↦ kPlus y t - kMinus y t) := by
    intro x y hxy
    exact sub_le_sub (hkPlus_anti hxy) (hkMinus_mono hxy)
  rw [charVelDeriv_apply]
  exact lt_of_le_of_ne hanti.deriv_nonpos hne

end CharacteristicInnerLayer

/-! ## 2. Inner Boundary Layers at the Left and Right Wavefronts -/

section WavefrontInnerLayers

/-- Characteristic wavefront trajectory predicate on `[0, T]` starting at endpoint `s₀`
(`s₀ = 0` for the left wavefront and `s₀ = 1` for the right wavefront) and evolving with
characteristic speed `dsCurve/dt = kPlus (sCurve t) t - kMinus (sCurve t) t` on `(0, T)`. -/
def IsWavefrontCharacteristic (kPlus kMinus : ℝ → ℝ → ℝ) (s₀ T : ℝ)
    (sCurve : ℝ → ℝ) : Prop :=
  ContinuousOn sCurve (Set.Icc 0 T) ∧
    sCurve 0 = s₀ ∧
    ∀ t ∈ Set.Ioo 0 T, HasDerivAt sCurve (kPlus (sCurve t) t - kMinus (sCurve t) t) t

/-- Definitional expansion of `IsWavefrontCharacteristic`. -/
theorem isWavefrontCharacteristic_def (kPlus kMinus : ℝ → ℝ → ℝ) (s₀ T : ℝ)
    (sCurve : ℝ → ℝ) :
    IsWavefrontCharacteristic kPlus kMinus s₀ T sCurve =
      (ContinuousOn sCurve (Set.Icc 0 T) ∧
        sCurve 0 = s₀ ∧
        ∀ t ∈ Set.Ioo 0 T, HasDerivAt sCurve (kPlus (sCurve t) t - kMinus (sCurve t) t) t) := by
  rfl

/-- Characterization of `IsWavefrontCharacteristic`. -/
@[simp, grind =]
theorem isWavefrontCharacteristic_iff (kPlus kMinus : ℝ → ℝ → ℝ) (s₀ T : ℝ)
    (sCurve : ℝ → ℝ) :
    IsWavefrontCharacteristic kPlus kMinus s₀ T sCurve ↔
      ContinuousOn sCurve (Set.Icc 0 T) ∧
        sCurve 0 = s₀ ∧
        ∀ t ∈ Set.Ioo 0 T, HasDerivAt sCurve (kPlus (sCurve t) t - kMinus (sCurve t) t) t := by
  rfl

/-- Equivalence expressing the interior velocity condition of `IsWavefrontCharacteristic` via
`IsCharacteristicCurve`. -/
theorem isWavefrontCharacteristic_iff_curve (kPlus kMinus : ℝ → ℝ → ℝ) (s₀ T : ℝ)
    (sCurve : ℝ → ℝ) :
    IsWavefrontCharacteristic kPlus kMinus s₀ T sCurve ↔
      ContinuousOn sCurve (Set.Icc 0 T) ∧
        sCurve 0 = s₀ ∧
        IsCharacteristicCurve kPlus kMinus (Set.Ioo 0 T) sCurve := by
  rfl

/-- Solution predicate for the parabolic advection-diffusion PDE in the inner boundary layer
around a moving characteristic wavefront `s = sCurve t` on time set `I` and inner coordinate
set `Ξ`. -/
def IsWavefrontInnerSol (kPlus kMinus beta : ℝ → ℝ → ℝ) (sCurve : ℝ → ℝ)
    (I Ξ : Set ℝ) (uFront : ℝ → ℝ → ℝ) : Prop :=
  ∀ ξ ∈ Ξ, ∀ t ∈ I,
    DifferentiableAt ℝ (uFront ξ) t ∧
    DifferentiableAt ℝ (fun z ↦ uFront z t) ξ ∧
    DifferentiableAt ℝ (deriv (fun z ↦ uFront z t)) ξ ∧
    deriv (uFront ξ) t =
      ((kPlus (sCurve t) t + kMinus (sCurve t) t) / 2) *
        deriv^[2] (fun z ↦ uFront z t) ξ +
      (deriv (fun y ↦ kMinus y t) (sCurve t) -
          deriv (fun y ↦ kPlus y t) (sCurve t)) *
        (ξ * deriv (fun z ↦ uFront z t) ξ + uFront ξ t) -
      beta (sCurve t) t * uFront ξ t

/-- Definitional expansion of `IsWavefrontInnerSol`. -/
theorem isWavefrontInnerSol_def (kPlus kMinus beta : ℝ → ℝ → ℝ) (sCurve : ℝ → ℝ)
    (I Ξ : Set ℝ) (uFront : ℝ → ℝ → ℝ) :
    IsWavefrontInnerSol kPlus kMinus beta sCurve I Ξ uFront =
      (∀ ξ ∈ Ξ, ∀ t ∈ I,
        DifferentiableAt ℝ (uFront ξ) t ∧
        DifferentiableAt ℝ (fun z ↦ uFront z t) ξ ∧
        DifferentiableAt ℝ (deriv (fun z ↦ uFront z t)) ξ ∧
        deriv (uFront ξ) t =
          ((kPlus (sCurve t) t + kMinus (sCurve t) t) / 2) *
            deriv^[2] (fun z ↦ uFront z t) ξ +
          (deriv (fun y ↦ kMinus y t) (sCurve t) -
              deriv (fun y ↦ kPlus y t) (sCurve t)) *
            (ξ * deriv (fun z ↦ uFront z t) ξ + uFront ξ t) -
          beta (sCurve t) t * uFront ξ t) := by rfl

/-- Characterization of `IsWavefrontInnerSol`. -/
@[simp, grind =]
theorem isWavefrontInnerSol_iff (kPlus kMinus beta : ℝ → ℝ → ℝ) (sCurve : ℝ → ℝ)
    (I Ξ : Set ℝ) (uFront : ℝ → ℝ → ℝ) :
    IsWavefrontInnerSol kPlus kMinus beta sCurve I Ξ uFront ↔
      ∀ ξ ∈ Ξ, ∀ t ∈ I,
        DifferentiableAt ℝ (uFront ξ) t ∧
        DifferentiableAt ℝ (fun z ↦ uFront z t) ξ ∧
        DifferentiableAt ℝ (deriv (fun z ↦ uFront z t)) ξ ∧
        deriv (uFront ξ) t =
          ((kPlus (sCurve t) t + kMinus (sCurve t) t) / 2) *
            deriv^[2] (fun z ↦ uFront z t) ξ +
          (deriv (fun y ↦ kMinus y t) (sCurve t) -
              deriv (fun y ↦ kPlus y t) (sCurve t)) *
            (ξ * deriv (fun z ↦ uFront z t) ξ + uFront ξ t) -
          beta (sCurve t) t * uFront ξ t := by rfl

/-- Alias for the characteristic inner boundary-layer PDE predicate `IsWavefrontInnerSol`
(`\label{eq:characteristics BL solvability condition}`). -/
abbrev IsCharacteristicInnerSol := IsWavefrontInnerSol

/-- Equivalence between the divergence-advection form
`(1/2)(k^+_ℓ + k^-_ℓ) ∂^2_ξ uFront + (∂k^-_ℓ - ∂k^+_ℓ) ∂_ξ(ξ uFront) - β_ℓ uFront`
and the expanded RHS of `IsWavefrontInnerSol`. -/
theorem wavefront_inner_flux_eq
    (kPlus kMinus beta : ℝ → ℝ → ℝ) (sCurve : ℝ → ℝ) (ξ t : ℝ) (uFront : ℝ → ℝ → ℝ)
    (hu₁ : DifferentiableAt ℝ (fun z ↦ uFront z t) ξ) :
    ((kPlus (sCurve t) t + kMinus (sCurve t) t) / 2) *
        deriv^[2] (fun z ↦ uFront z t) ξ +
      (deriv (fun y ↦ kMinus y t) (sCurve t) -
          deriv (fun y ↦ kPlus y t) (sCurve t)) *
        deriv (fun z ↦ z * uFront z t) ξ -
      beta (sCurve t) t * uFront ξ t =
      ((kPlus (sCurve t) t + kMinus (sCurve t) t) / 2) *
        deriv^[2] (fun z ↦ uFront z t) ξ +
      (deriv (fun y ↦ kMinus y t) (sCurve t) -
          deriv (fun y ↦ kPlus y t) (sCurve t)) *
        (ξ * deriv (fun z ↦ uFront z t) ξ + uFront ξ t) -
      beta (sCurve t) t * uFront ξ t := by
  have hprod : HasDerivAt (fun z ↦ z * uFront z t)
      (1 * uFront ξ t + ξ * deriv (fun z ↦ uFront z t) ξ) ξ :=
    (hasDerivAt_id ξ).mul hu₁.hasDerivAt
  rw [hprod.deriv]; ring

/-- Equivalence between the characteristic divergence-flux form
`∂_ξ(D_c ∂_ξ uFront - K'_c ξ uFront) - β_c uFront`
(`\label{eq:characteristics BL solvability condition}`) and the expanded RHS of
`IsWavefrontInnerSol`. -/
theorem characteristic_inner_flux_eq
    (kPlus kMinus beta : ℝ → ℝ → ℝ) (sCurve : ℝ → ℝ) (ξ t : ℝ) (uFront : ℝ → ℝ → ℝ)
    (hkPlus : DifferentiableAt ℝ (fun y ↦ kPlus y t) (sCurve t))
    (hkMinus : DifferentiableAt ℝ (fun y ↦ kMinus y t) (sCurve t))
    (hu₁ : DifferentiableAt ℝ (fun z ↦ uFront z t) ξ)
    (hu₂ : DifferentiableAt ℝ (deriv (fun z ↦ uFront z t)) ξ) :
    deriv (fun z ↦ charDiffusionCoeff kPlus kMinus sCurve t * deriv (fun w ↦ uFront w t) z -
        charVelDeriv kPlus kMinus sCurve t * z * uFront z t) ξ -
      beta (sCurve t) t * uFront ξ t =
      ((kPlus (sCurve t) t + kMinus (sCurve t) t) / 2) *
        deriv^[2] (fun z ↦ uFront z t) ξ +
      (deriv (fun y ↦ kMinus y t) (sCurve t) -
          deriv (fun y ↦ kPlus y t) (sCurve t)) *
        (ξ * deriv (fun z ↦ uFront z t) ξ + uFront ξ t) -
      beta (sCurve t) t * uFront ξ t := by
  set D : ℝ := charDiffusionCoeff kPlus kMinus sCurve t
  set K' : ℝ := charVelDeriv kPlus kMinus sCurve t
  have hK' : K' = deriv (fun y ↦ kPlus y t) (sCurve t) -
      deriv (fun y ↦ kMinus y t) (sCurve t) :=
    charVelDeriv_eq_sub hkPlus hkMinus
  have hd1 : HasDerivAt (fun z ↦ D * deriv (fun w ↦ uFront w t) z)
      (D * deriv (deriv (fun w ↦ uFront w t)) ξ) ξ := hu₂.hasDerivAt.const_mul D
  have hlin : HasDerivAt (fun z ↦ K' * z) K' ξ := hasDerivAt_const_mul K'
  have hd2 : HasDerivAt (fun z ↦ K' * z * uFront z t)
      (K' * uFront ξ t + K' * ξ * deriv (fun z ↦ uFront z t) ξ) ξ :=
    hlin.mul hu₁.hasDerivAt
  rw [(hd1.fun_sub hd2).deriv]
  change (D * deriv^[2] (fun z ↦ uFront z t) ξ -
    (K' * uFront ξ t + K' * ξ * deriv (fun z ↦ uFront z t) ξ)) -
    beta (sCurve t) t * uFront ξ t = _
  rw [hK']
  dsimp only [D, charDiffusionCoeff]
  ring

/-- Wavefront inner multiscale solvability and `O(√ε)` discrete residual theorem: along any
characteristic wavefront `sCurve` (`IsWavefrontCharacteristic kPlus kMinus s₀ T sCurve`) and
interior time `t ∈ (0, T)`,
(1) the singular drift and `∂_ξ uHalf` coefficient `kMinus x₀ t - kPlus x₀ t + deriv sCurve t`
vanishes identically and `p`-periodicity forces any `O(√ε)` corrector `uHalfPer` to be constant;
(2) `O(1)` periodic solvability for `u₁Per` holds if and only if `u₁Per` is constant and `uFront`
satisfies the wavefront inner PDE equation at `(ξ, t)`; and
(3) when `uFront` solves `IsWavefrontInnerSol`, the moving-frame discrete balance on
`NumericalAnalysis.innerMultiscaleAnsatz` holds up to `M ^ 2 * (18 + 11 * |ξ| + 4 * ξ ^ 2) * √ε`. -/
theorem wavefront_inner_pde_and_remainder
    (p : ℕ) [NeZero p]
    {kPlus kMinus beta uFront uHalf : ℝ → ℝ → ℝ} {u₁ : ℤ → ℝ → ℝ → ℝ}
    {sCurve : ℝ → ℝ} {s₀ T : ℝ} {I Ξ : Set ℝ} {n : ℤ} {ξ t R M ε : ℝ}
    (hξ : ξ ∈ Ξ) (ht : t ∈ I) (hsCurve : IsWavefrontCharacteristic kPlus kMinus s₀ T sCurve)
    (ht_ioo : t ∈ Set.Ioo 0 T) (hkPlus_nonneg : 0 ≤ kPlus (sCurve t) t)
    (hkMinus_nonneg : 0 ≤ kMinus (sCurve t) t)
    (hk_sum_pos : 0 < kPlus (sCurve t) t + kMinus (sCurve t) t)
    (hu₁_per : ∀ m : ℤ, ∀ z : ℝ, u₁ m z t = u₁ 0 z t)
    (hM : 0 ≤ M) (hε₀ : 0 < ε) (hε₁ : ε ≤ 1) (hR : Real.sqrt ε * (|ξ| + 1) ≤ R)
    (hkPlus : ContDiff ℝ 3 (fun y ↦ kPlus y t))
    (hkPlus_bd : ∀ j ≤ 3, ∀ y ∈ Set.Icc (sCurve t - R) (sCurve t + R),
      |deriv^[j] (fun z ↦ kPlus z t) y| ≤ M)
    (hkMinus : ContDiff ℝ 3 (fun y ↦ kMinus y t))
    (hkMinus_bd : ∀ j ≤ 3, ∀ y ∈ Set.Icc (sCurve t - R) (sCurve t + R),
      |deriv^[j] (fun z ↦ kMinus z t) y| ≤ M)
    (hbeta : ContDiff ℝ 1 (fun y ↦ beta y t))
    (hbeta_bd : ∀ j ≤ 1, ∀ y ∈ Set.Icc (sCurve t - R) (sCurve t + R),
      |deriv^[j] (fun z ↦ beta z t) y| ≤ M)
    (huFront : ContDiff ℝ 3 (fun z ↦ uFront z t))
    (huFront_bd : ∀ j ≤ 3, ∀ z ∈ Set.Icc (ξ - 1) (ξ + 1), |deriv^[j] (fun w ↦ uFront w t) z| ≤ M)
    (huHalf : ContDiff ℝ 2 (fun z ↦ uHalf z t))
    (huHalf_bd : ∀ j ≤ 2, ∀ z ∈ Set.Icc (ξ - 1) (ξ + 1), |deriv^[j] (fun w ↦ uHalf w t) z| ≤ M)
    (hu₁ : ContDiff ℝ 1 (fun z ↦ u₁ 0 z t))
    (hu₁_bd : ∀ j ≤ 1, ∀ z ∈ Set.Icc (ξ - 1) (ξ + 1), |deriv^[j] (fun w ↦ u₁ 0 w t) z| ≤ M) :
    let x₀ := sCurve t
    ((kMinus x₀ t - kPlus x₀ t + deriv sCurve t = 0) ∧
      ∀ uHalfPer : EuclideanSpace ℝ (Fin p),
        (∀ i : Fin p,
          ((kMinus x₀ t - kPlus x₀ t + deriv sCurve t) / Real.sqrt ε) *
            deriv (fun z ↦ uFront z t) ξ +
            NumericalAnalysis.periodicAdvDiffOp (p := p) (kPlus x₀ t) (kMinus x₀ t) uHalfPer i =
              0) →
        ∃ a : ℝ, uHalfPer = NumericalAnalysis.periodicConst ℝ p a) ∧
    (∀ u₁Per : EuclideanSpace ℝ (Fin p),
      (∀ i : Fin p,
        deriv (uFront ξ) t =
          (kMinus x₀ t - kPlus x₀ t + deriv sCurve t) * deriv (fun z ↦ uHalf z t) ξ +
          ((kPlus x₀ t + kMinus x₀ t) / 2) * deriv^[2] (fun z ↦ uFront z t) ξ +
          (deriv (fun y ↦ kMinus y t) x₀ - deriv (fun y ↦ kPlus y t) x₀) *
            (ξ * deriv (fun z ↦ uFront z t) ξ + uFront ξ t) -
          beta x₀ t * uFront ξ t +
          NumericalAnalysis.periodicAdvDiffOp (p := p) (kPlus x₀ t) (kMinus x₀ t) u₁Per i) ↔
      ((∃ b : ℝ, u₁Per = NumericalAnalysis.periodicConst ℝ p b) ∧
        deriv (uFront ξ) t =
          ((kPlus x₀ t + kMinus x₀ t) / 2) * deriv^[2] (fun z ↦ uFront z t) ξ +
          (deriv (fun y ↦ kMinus y t) x₀ - deriv (fun y ↦ kPlus y t) x₀) *
            (ξ * deriv (fun z ↦ uFront z t) ξ + uFront ξ t) -
          beta x₀ t * uFront ξ t)) ∧
    (IsWavefrontInnerSol kPlus kMinus beta sCurve I Ξ uFront →
      |NumericalAnalysis.fluxAdvDiffOp
          (fun y ↦ kPlus y t) (fun y ↦ kMinus y t) (fun y ↦ beta y t)
          (NumericalAnalysis.innerMultiscaleAnsatz
            (fun z ↦ uFront z t) (fun z ↦ uHalf z t) (fun m z ↦ u₁ m z t) x₀ ε (n - 1))
          (NumericalAnalysis.innerMultiscaleAnsatz
            (fun z ↦ uFront z t) (fun z ↦ uHalf z t) (fun m z ↦ u₁ m z t) x₀ ε n)
          (NumericalAnalysis.innerMultiscaleAnsatz
            (fun z ↦ uFront z t) (fun z ↦ uHalf z t) (fun m z ↦ u₁ m z t) x₀ ε (n + 1))
          ε (x₀ + Real.sqrt ε * ξ) +
        (deriv sCurve t / Real.sqrt ε) *
          (deriv (fun z ↦ uFront z t) ξ + Real.sqrt ε * deriv (fun z ↦ uHalf z t) ξ) -
        deriv (uFront ξ) t| ≤
        M ^ 2 * (18 + 11 * |ξ| + 4 * ξ ^ 2) * Real.sqrt ε) := by
  intro x₀
  have hderiv_curve : deriv sCurve t = kPlus x₀ t - kMinus x₀ t := (hsCurve.2.2 t ht_ioo).deriv
  have hdrift0 : kMinus x₀ t - kPlus x₀ t + deriv sCurve t = 0 := by rw [hderiv_curve]; ring
  refine ⟨⟨hdrift0, fun uHalfPer huHalf ↦ ?_⟩, fun u₁Per ↦ ?_, fun hsol ↦ ?_⟩
  · have hop :
        NumericalAnalysis.periodicAdvDiffOp (p := p) (kPlus x₀ t) (kMinus x₀ t) uHalfPer = 0 := by
      ext i
      have hi := huHalf i
      rw [hdrift0, zero_div, zero_mul, zero_add] at hi
      exact hi
    exact (periodicAdvDiffOp_eq_zero_iff_const
      p hkPlus_nonneg hkMinus_nonneg hk_sum_pos uHalfPer).mp hop
  · rw [hdrift0, zero_mul, zero_add]
    set rhs : ℝ :=
      ((kPlus x₀ t + kMinus x₀ t) / 2) * deriv^[2] (fun z ↦ uFront z t) ξ +
        (deriv (fun y ↦ kMinus y t) x₀ - deriv (fun y ↦ kPlus y t) x₀) *
          (ξ * deriv (fun z ↦ uFront z t) ξ + uFront ξ t) -
        beta x₀ t * uFront ξ t
    exact periodicAdvDiffOp_balance_iff p hkPlus_nonneg hkMinus_nonneg hk_sum_pos
      (deriv (uFront ξ) t) rhs u₁Per
  · have hrem := NumericalAnalysis.fluxAdvDiffOp_wavefront_inner_remainder_le
      (kPlus := fun y ↦ kPlus y t) (kMinus := fun y ↦ kMinus y t) (beta := fun y ↦ beta y t)
      (W := fun z ↦ uFront z t) (WHalf := fun z ↦ uHalf z t) (w₁ := fun m z ↦ u₁ m z t)
      (n := n) (x₀ := x₀) (ξ := ξ) (R := R) (M := M) (ε := ε) hM hε₀ hε₁ hR
      ⟨funext fun z ↦ (hu₁_per (n - 1) z).trans (hu₁_per n z).symm,
        funext fun z ↦ (hu₁_per (n + 1) z).trans (hu₁_per n z).symm⟩
      hkPlus hkPlus_bd hkMinus hkMinus_bd hbeta hbeta_bd huFront huFront_bd huHalf huHalf_bd
      (fun m _ ↦ by simpa only [funext (hu₁_per m)] using hu₁)
      (fun m _ j hj z hz ↦ by simpa only [funext (hu₁_per m)] using hu₁_bd j hj z hz)
    have hpde :
        ((kPlus x₀ t + kMinus x₀ t) / 2) * deriv^[2] (fun z ↦ uFront z t) ξ +
          (deriv (fun y ↦ kMinus y t) x₀ - deriv (fun y ↦ kPlus y t) x₀) *
            (ξ * deriv (fun z ↦ uFront z t) ξ + uFront ξ t) -
          beta x₀ t * uFront ξ t = deriv (uFront ξ) t :=
      (hsol ξ hξ t ht).2.2.2.symm
    dsimp only at hrem
    rwa [← hderiv_curve, hpde] at hrem

/-- Rescaled discrete balance remainder for the `ε`-scaled characteristic inner expansion
`u_n(s̃, t) = ε * (uFront(s̃, t) + √ε * uHalf(s̃, t) + ε * u₁(n, s̃, t))`
(`\label{eq:asymptotic_expansion_zero_advection_BL}`) along any characteristic curve `sCurve`:
when `uFront` solves `IsCharacteristicInnerSol` and `u₁` is independent of the short-scale index,
the rescaled discrete flux plus the moving-frame drift approximates `∂_t uFront` up to
`M ^ 2 * (18 + 11 * |ξ| + 4 * ξ ^ 2) * Real.sqrt ε`. -/
theorem characteristic_inner_rescaled_remainder
    {kPlus kMinus beta uFront uHalf : ℝ → ℝ → ℝ} {u₁ : ℤ → ℝ → ℝ → ℝ}
    {sCurve : ℝ → ℝ} {I Ξ : Set ℝ} {n : ℤ} {ξ t R M ε : ℝ}
    (hξ : ξ ∈ Ξ) (ht : t ∈ I) (hsCurve : IsCharacteristicCurve kPlus kMinus I sCurve)
    (hsol : IsCharacteristicInnerSol kPlus kMinus beta sCurve I Ξ uFront)
    (hu₁_per : ∀ m : ℤ, ∀ z : ℝ, u₁ m z t = u₁ 0 z t)
    (hM : 0 ≤ M) (hε₀ : 0 < ε) (hε₁ : ε ≤ 1) (hR : Real.sqrt ε * (|ξ| + 1) ≤ R)
    (hkPlus : ContDiff ℝ 3 (fun y ↦ kPlus y t))
    (hkPlus_bd : ∀ j ≤ 3, ∀ y ∈ Set.Icc (sCurve t - R) (sCurve t + R),
      |deriv^[j] (fun z ↦ kPlus z t) y| ≤ M)
    (hkMinus : ContDiff ℝ 3 (fun y ↦ kMinus y t))
    (hkMinus_bd : ∀ j ≤ 3, ∀ y ∈ Set.Icc (sCurve t - R) (sCurve t + R),
      |deriv^[j] (fun z ↦ kMinus z t) y| ≤ M)
    (hbeta : ContDiff ℝ 1 (fun y ↦ beta y t))
    (hbeta_bd : ∀ j ≤ 1, ∀ y ∈ Set.Icc (sCurve t - R) (sCurve t + R),
      |deriv^[j] (fun z ↦ beta z t) y| ≤ M)
    (huFront : ContDiff ℝ 3 (fun z ↦ uFront z t))
    (huFront_bd : ∀ j ≤ 3, ∀ z ∈ Set.Icc (ξ - 1) (ξ + 1), |deriv^[j] (fun w ↦ uFront w t) z| ≤ M)
    (huHalf : ContDiff ℝ 2 (fun z ↦ uHalf z t))
    (huHalf_bd : ∀ j ≤ 2, ∀ z ∈ Set.Icc (ξ - 1) (ξ + 1), |deriv^[j] (fun w ↦ uHalf w t) z| ≤ M)
    (hu₁ : ContDiff ℝ 1 (fun z ↦ u₁ 0 z t))
    (hu₁_bd : ∀ j ≤ 1, ∀ z ∈ Set.Icc (ξ - 1) (ξ + 1), |deriv^[j] (fun w ↦ u₁ 0 w t) z| ≤ M) :
    let x₀ := sCurve t
    let uAnsatz : ℤ → ℝ → ℝ := fun m y ↦
      ε * NumericalAnalysis.innerMultiscaleAnsatz
        (fun z ↦ uFront z t) (fun z ↦ uHalf z t) (fun k z ↦ u₁ k z t) x₀ ε m y
    |ε⁻¹ * NumericalAnalysis.fluxAdvDiffOp
        (fun y ↦ kPlus y t) (fun y ↦ kMinus y t) (fun y ↦ beta y t)
        (uAnsatz (n - 1)) (uAnsatz n) (uAnsatz (n + 1)) ε (x₀ + Real.sqrt ε * ξ) +
      (deriv sCurve t / Real.sqrt ε) *
        (deriv (fun z ↦ uFront z t) ξ + Real.sqrt ε * deriv (fun z ↦ uHalf z t) ξ) -
      deriv (uFront ξ) t| ≤
      M ^ 2 * (18 + 11 * |ξ| + 4 * ξ ^ 2) * Real.sqrt ε := by
  intro x₀ uAnsatz
  have hmul :
      NumericalAnalysis.fluxAdvDiffOp
        (fun y ↦ kPlus y t) (fun y ↦ kMinus y t) (fun y ↦ beta y t)
        (uAnsatz (n - 1)) (uAnsatz n) (uAnsatz (n + 1)) ε (x₀ + Real.sqrt ε * ξ) =
      ε * NumericalAnalysis.fluxAdvDiffOp
        (fun y ↦ kPlus y t) (fun y ↦ kMinus y t) (fun y ↦ beta y t)
        (NumericalAnalysis.innerMultiscaleAnsatz
          (fun z ↦ uFront z t) (fun z ↦ uHalf z t) (fun k z ↦ u₁ k z t) x₀ ε (n - 1))
        (NumericalAnalysis.innerMultiscaleAnsatz
          (fun z ↦ uFront z t) (fun z ↦ uHalf z t) (fun k z ↦ u₁ k z t) x₀ ε n)
        (NumericalAnalysis.innerMultiscaleAnsatz
          (fun z ↦ uFront z t) (fun z ↦ uHalf z t) (fun k z ↦ u₁ k z t) x₀ ε (n + 1))
        ε (x₀ + Real.sqrt ε * ξ) := by
    dsimp only [uAnsatz]
    exact NumericalAnalysis.fluxAdvDiffOp_const_mul ε _ _ _ _ _ _ ε _
  rw [hmul, ← mul_assoc, inv_mul_cancel₀ hε₀.ne', one_mul]
  have hderiv_curve : deriv sCurve t = kPlus x₀ t - kMinus x₀ t := (hsCurve t ht).deriv
  have hrem := NumericalAnalysis.fluxAdvDiffOp_wavefront_inner_remainder_le
    (kPlus := fun y ↦ kPlus y t) (kMinus := fun y ↦ kMinus y t) (beta := fun y ↦ beta y t)
    (W := fun z ↦ uFront z t) (WHalf := fun z ↦ uHalf z t) (w₁ := fun k z ↦ u₁ k z t)
    (n := n) (x₀ := x₀) (ξ := ξ) (R := R) (M := M) (ε := ε) hM hε₀ hε₁ hR
    ⟨funext fun z ↦ (hu₁_per (n - 1) z).trans (hu₁_per n z).symm,
      funext fun z ↦ (hu₁_per (n + 1) z).trans (hu₁_per n z).symm⟩
    hkPlus hkPlus_bd hkMinus hkMinus_bd hbeta hbeta_bd huFront huFront_bd huHalf huHalf_bd
    (fun m _ ↦ by simpa only [funext (hu₁_per m)] using hu₁)
    (fun m _ j hj z hz ↦ by simpa only [funext (hu₁_per m)] using hu₁_bd j hj z hz)
  have hpde :
      ((kPlus x₀ t + kMinus x₀ t) / 2) * deriv^[2] (fun z ↦ uFront z t) ξ +
        (deriv (fun y ↦ kMinus y t) x₀ - deriv (fun y ↦ kPlus y t) x₀) *
          (ξ * deriv (fun z ↦ uFront z t) ξ + uFront ξ t) -
        beta x₀ t * uFront ξ t = deriv (uFront ξ) t :=
    (hsol ξ hξ t ht).2.2.2.symm
  dsimp only at hrem
  rwa [← hderiv_curve, hpde] at hrem

/-- Steady-state coalescence at the limiting stagnation point `s_c` (`K(s_c) = 0`): for
time-independent limiting rates `kPlusLim`, `kMinusLim`, `betaLim` satisfying
`kPlusLim s_c = kMinusLim s_c`:
(1) the constant trajectory `t ↦ s_c` is a characteristic curve on `Set.univ`;
(2) if a wavefront trajectory `sCurve t` converges to `s_c` as `t → ∞` and `kPlusLim`, `kMinusLim`,
`deriv (kPlusLim - kMinusLim)`, `betaLim` are continuous at `s_c`, then the inner PDE
coefficients converge to `(kPlusLim s_c + kMinusLim s_c) / 2`,
`deriv (fun s ↦ kPlusLim s - kMinusLim s) s_c`, and `betaLim s_c`; and
(3) when `sCurve` coincides with `s_c` on `I`, `IsWavefrontInnerSol` along `sCurve` coincides with
`IsWavefrontInnerSol` at the stationary stagnation point `s_c` (coalescing into region IN4). -/
theorem wavefront_coalesces_at_stagnation_steady_state
    (kPlusLim kMinusLim betaLim : ℝ → ℝ) (s_c : ℝ)
    (hstag : kPlusLim s_c = kMinusLim s_c) :
    IsCharacteristicCurve
      (fun s _ ↦ kPlusLim s) (fun s _ ↦ kMinusLim s) univ (fun _ ↦ s_c) ∧
    (∀ (sCurve : ℝ → ℝ),
      Tendsto sCurve atTop (𝓝 s_c) →
      ContinuousAt kPlusLim s_c →
      ContinuousAt kMinusLim s_c →
      ContinuousAt (deriv (fun s ↦ kPlusLim s - kMinusLim s)) s_c →
      ContinuousAt betaLim s_c →
      Tendsto (charDiffusionCoeff (fun s _ ↦ kPlusLim s) (fun s _ ↦ kMinusLim s) sCurve)
        atTop (𝓝 ((kPlusLim s_c + kMinusLim s_c) / 2)) ∧
      Tendsto (charVelDeriv (fun s _ ↦ kPlusLim s) (fun s _ ↦ kMinusLim s) sCurve)
        atTop (𝓝 (deriv (fun s ↦ kPlusLim s - kMinusLim s) s_c)) ∧
      Tendsto (fun t ↦ betaLim (sCurve t)) atTop (𝓝 (betaLim s_c))) ∧
    (∀ (sCurve : ℝ → ℝ) (I Ξ : Set ℝ) (u : ℝ → ℝ → ℝ),
      (∀ t ∈ I, sCurve t = s_c) →
      (IsWavefrontInnerSol
        (fun s _ ↦ kPlusLim s) (fun s _ ↦ kMinusLim s) (fun s _ ↦ betaLim s) sCurve I Ξ u ↔
       IsWavefrontInnerSol
        (fun s _ ↦ kPlusLim s) (fun s _ ↦ kMinusLim s) (fun s _ ↦ betaLim s)
          (fun _ ↦ s_c) I Ξ u)) := by
  refine ⟨?_, fun sCurve hsCurve hkP_cont hkM_cont hK'_cont hbeta_cont ↦ ?_,
    fun sCurve I Ξ u hsI ↦ ?_⟩
  · rw [isCharacteristicCurve_iff]
    intro t _
    rw [sub_eq_zero.mpr hstag]
    exact hasDerivAt_const t s_c
  · have hkP_lim : Tendsto (fun t ↦ kPlusLim (sCurve t)) atTop (𝓝 (kPlusLim s_c)) :=
      hkP_cont.tendsto.comp hsCurve
    have hkM_lim : Tendsto (fun t ↦ kMinusLim (sCurve t)) atTop (𝓝 (kMinusLim s_c)) :=
      hkM_cont.tendsto.comp hsCurve
    have hD : Tendsto (fun t ↦ (kPlusLim (sCurve t) + kMinusLim (sCurve t)) / 2)
        atTop (𝓝 ((kPlusLim s_c + kMinusLim s_c) / 2)) :=
      (hkP_lim.add hkM_lim).div_const 2
    have hK' : Tendsto (fun t ↦ deriv (fun y ↦ kPlusLim y - kMinusLim y) (sCurve t))
        atTop (𝓝 (deriv (fun s ↦ kPlusLim s - kMinusLim s) s_c)) :=
      hK'_cont.tendsto.comp hsCurve
    exact ⟨hD, hK', hbeta_cont.tendsto.comp hsCurve⟩
  · simp only [isWavefrontInnerSol_iff]
    refine forall₂_congr fun ξ _ ↦ forall₂_congr fun t ht ↦ ?_
    rw [hsI t ht]

end WavefrontInnerLayers

end

end Papers.arxiv_2603_15217
