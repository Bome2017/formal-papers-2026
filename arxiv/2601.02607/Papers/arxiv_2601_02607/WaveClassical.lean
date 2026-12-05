module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elisio Juvenal Muchave, Pedro Henrique
   Silva Coutinho, Tiago Roux Oliveira, Miroslav Krstić, "Extremum Seeking Control for Wave-PDE
   Actuation with Distributed Effects", arXiv:2601.02607v1, https://arxiv.org/abs/2601.02607.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_02607.WaveRegularity

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import TauCeti.Analysis.Sobolev.WeakDeriv.Interval
import TauCeti.Analysis.Sobolev.Wkp.LineDeriv
import TauCeti.MeasureTheory.Function.LocallyIntegrable

/-!
# Classical Regularity and Smooth Eigenmode Witnesses for Lemma 2

Formalization under standard Lean axioms of the classical $C^2$ regularity statement and nontrivial
smooth eigenmode witnesses complementing Lemma 2 (`\label{Lema:2}`, line 513) of Muchave,
Coutinho, Oliveira, and Krstić (`arXiv:2601.02607v1`), *Extremum Seeking Control for Wave-PDE
Actuation with Distributed Effects*:
- `IsCompatibleSmoothInitialData`: second-order boundary compatibility conditions for classical
  $(C^2 \times C^1)$ initial data $(\vartheta_0, u_0, v_0)$.
- `lemma2_classical_solution_of_smooth_data`: under `IsAdmissibleBacksteppingParams D c₀ KBar`
  and `IsCompatibleSmoothInitialData`, constructs a global $C^2$ classical solution $(\vartheta, u)$
  of `IsDistributedErrorSystem D ϑ u (idealControlLaw D c₀ KBar ϑ u)` satisfying the initial
  conditions and uniform exponential decay of `stateEnergyOmega`.
- `exists_smooth_compatible_h2_mode`, `exists_nonzero_compatibleH2InitialData`: explicit smooth
  exponential eigenmode witness with strictly positive initial energy.

## Main declarations

- `Papers.arxiv_2601_02607.IsCompatibleSmoothInitialData`: classical $C^2 \times C^1$ boundary
  compatibility predicate.
- `Papers.arxiv_2601_02607.lemma2_classical_solution_of_smooth_data`: global $C^2$ classical
  closed-loop solution and exponential decay (`\label{Lema:2}`, `\eqref{eq:34}`).
- `Papers.arxiv_2601_02607.exists_smooth_compatible_h2_mode`,
  `Papers.arxiv_2601_02607.exists_nonzero_compatibleH2InitialData`: non-trivial smooth and
  $H^2 \times H^1$ compatible initial-data witnesses.

## Source correspondence

- `SCL_two_column_template.tex` (`arXiv:2601.02607v1`):
  Section 3.1, Lemma 2 (`\label{Lema:2}`, lines 481–514, `\eqref{eq:30}`–`\eqref{eq:35}`).
-/

public section

namespace Papers.arxiv_2601_02607

open MeasureTheory Set Filter Topology
open scoped ENNReal Interval

noncomputable section

/-! ### Section 1: Classical Compatibility Conditions and Smooth Calculus Helpers -/

/-- Second-order boundary compatibility conditions for classical initial data
$(\vartheta_0, u_0, v_0)$ with $u_0 \in C^2([0, D])$ and $v_0 \in C^1([0, D])$:
1. $u_0(D) = \overline{K} Z_0 - c_0 \int_0^D v_0(y)\,dy$,
2. $u_0'(0) = 0$,
3. $v_0(D) = D\overline{K}^2 Z_0 - c_0 u_0'(D)$,
4. $v_0'(0) = 0$,
5. $u_0''(D) + c_0 v_0'(D) = D^2\overline{K}^3 Z_0$. -/
def IsCompatibleSmoothInitialData (D c₀ KBar ϑ₀ : ℝ) (u₀ v₀ : ℝ → ℝ) : Prop :=
  let Z₀ := ϑ₀ - deriv (backsteppingG D) D * c₀ * (∫ y in (0 : ℝ)..D, u₀ y) +
    ∫ y in (0 : ℝ)..D, backsteppingG D y * v₀ y
  u₀ D = KBar * Z₀ - c₀ * ∫ y in (0 : ℝ)..D, v₀ y ∧
  deriv u₀ 0 = 0 ∧
  v₀ D = D * KBar ^ 2 * Z₀ - c₀ * deriv u₀ D ∧
  deriv v₀ 0 = 0 ∧
  deriv (deriv u₀) D + c₀ * deriv v₀ D = D ^ 2 * KBar ^ 3 * Z₀

theorem isCompatibleSmoothInitialData_def (D c₀ KBar ϑ₀ : ℝ) (u₀ v₀ : ℝ → ℝ) :
    IsCompatibleSmoothInitialData D c₀ KBar ϑ₀ u₀ v₀ =
      (let Z₀ := ϑ₀ - deriv (backsteppingG D) D * c₀ * (∫ y in (0 : ℝ)..D, u₀ y) +
          ∫ y in (0 : ℝ)..D, backsteppingG D y * v₀ y
       u₀ D = KBar * Z₀ - c₀ * ∫ y in (0 : ℝ)..D, v₀ y ∧
       deriv u₀ 0 = 0 ∧
       v₀ D = D * KBar ^ 2 * Z₀ - c₀ * deriv u₀ D ∧
       deriv v₀ 0 = 0 ∧
       deriv (deriv u₀) D + c₀ * deriv v₀ D = D ^ 2 * KBar ^ 3 * Z₀) := by rfl

@[simp, grind =] theorem isCompatibleSmoothInitialData_iff
    (D c₀ KBar ϑ₀ : ℝ) (u₀ v₀ : ℝ → ℝ) :
    IsCompatibleSmoothInitialData D c₀ KBar ϑ₀ u₀ v₀ ↔
      let Z₀ := ϑ₀ - deriv (backsteppingG D) D * c₀ * (∫ y in (0 : ℝ)..D, u₀ y) +
          ∫ y in (0 : ℝ)..D, backsteppingG D y * v₀ y
      u₀ D = KBar * Z₀ - c₀ * ∫ y in (0 : ℝ)..D, v₀ y ∧
      deriv u₀ 0 = 0 ∧
      v₀ D = D * KBar ^ 2 * Z₀ - c₀ * deriv u₀ D ∧
      deriv v₀ 0 = 0 ∧
      deriv (deriv u₀) D + c₀ * deriv v₀ D = D ^ 2 * KBar ^ 3 * Z₀ := by rfl

private lemma integral_pos_of_nonneg_of_pos {D : ℝ} (hD : 0 < D) {f : ℝ → ℝ}
    (hfCont : Continuous f) (hfNn : ∀ y, 0 ≤ f y) {c : ℝ} (hc : c ∈ Icc (0 : ℝ) D)
    (hPos : 0 < f c) : 0 < ∫ y in (0 : ℝ)..D, f y := by
  by_contra hLe
  have h0 : (∫ y in (0 : ℝ)..D, f y) = 0 :=
    le_antisymm (not_lt.mp hLe) (intervalIntegral.integral_nonneg hD.le fun _ _ ↦ hfNn _)
  obtain ⟨δ, hδPos, hδBall⟩ := Metric.continuousAt_iff.mp hfCont.continuousAt (f c / 2)
    (half_pos hPos)
  set r : ℝ := min (δ / 2) (D / 2)
  have hrPos : 0 < r := lt_min (half_pos hδPos) (half_pos hD)
  have hSub : ∃ a b, 0 ≤ a ∧ a < b ∧ b ≤ D ∧ ∀ z ∈ Icc a b, f c / 2 ≤ f z := by
    rcases le_or_gt c (D / 2) with hcL | hcR
    · refine ⟨c, c + r, hc.1, by linarith, by linarith [min_le_right (δ / 2) (D / 2)], ?_⟩
      intro z hz
      have hdist : dist z c < δ := by
        rw [Real.dist_eq, abs_of_nonneg (by linarith [hz.1])]
        linarith [hz.2, min_le_left (δ / 2) (D / 2)]
      linarith [(abs_lt.mp (Real.dist_eq (f z) (f c) ▸ hδBall hdist)).1]
    · refine ⟨c - r, c, by linarith [min_le_right (δ / 2) (D / 2)], by linarith, hc.2, ?_⟩
      intro z hz
      have hdist : dist z c < δ := by
        rw [Real.dist_eq, abs_of_nonpos (by linarith [hz.2])]
        linarith [hz.1, min_le_left (δ / 2) (D / 2)]
      linarith [(abs_lt.mp (Real.dist_eq (f z) (f c) ▸ hδBall hdist)).1]
  obtain ⟨a, b, ha0, hab, hbD, hLow⟩ := hSub
  have hSubPos : 0 < ∫ z in a..b, f z := by
    have hm := intervalIntegral.integral_mono_on hab.le (intervalIntegrable_const (μ := volume))
      (hfCont.intervalIntegrable a b) hLow
    rw [intervalIntegral.integral_const, smul_eq_mul] at hm
    exact lt_of_lt_of_le (mul_pos (by linarith) (half_pos hPos)) hm
  have h1 := intervalIntegral.integral_add_adjacent_intervals
    (hfCont.intervalIntegrable (μ := volume) 0 a) (hfCont.intervalIntegrable (μ := volume) a b)
  have h2 := intervalIntegral.integral_add_adjacent_intervals
    (hfCont.intervalIntegrable (μ := volume) 0 b) (hfCont.intervalIntegrable (μ := volume) b D)
  have hn1 : 0 ≤ ∫ z in (0 : ℝ)..a, f z :=
    intervalIntegral.integral_nonneg ha0 fun z _ ↦ hfNn z
  have hn2 : 0 ≤ ∫ z in b..D, f z :=
    intervalIntegral.integral_nonneg hbD fun z _ ↦ hfNn z
  linarith

private lemma contDiff_of_hasDerivAt_local {F f : ℝ → ℝ} {m : ℕ}
    (hF : ∀ t, HasDerivAt F (f t) t) (hf : ContDiff ℝ m f) : ContDiff ℝ (m + 1) F := by
  have hEq : deriv F = f := funext fun t ↦ (hF t).deriv
  change ContDiff ℝ ((m : WithTop ℕ∞) + 1) F
  exact contDiff_succ_iff_deriv.mpr ⟨fun t ↦ (hF t).differentiableAt,
    fun h ↦ absurd h (WithTop.coe_ne_top), by rwa [hEq]⟩

private lemma hasDerivAt_integral_c1 {g : ℝ → ℝ → ℝ}
    (hg : ContDiff ℝ 1 (Function.uncurry g)) (a b t : ℝ) :
    HasDerivAt (fun s ↦ ∫ y in a..b, g y s) (∫ y in a..b, deriv (fun s ↦ g y s) t) t := by
  have hgSwap : ContDiff ℝ 1 (Function.uncurry fun s y ↦ g y s) :=
    hg.comp (contDiff_snd.prodMk contDiff_fst)
  have hIntDeriv := (intervalIntegral.hasFDerivAt_integral_of_contDiffOn (μ := volume)
    (f := fun s y ↦ g y s) (x₀ := t) (u := univ) Filter.univ_mem
    (a := a) (b := b) hgSwap.contDiffOn).hasDerivAt
  have hFderivInt : IntervalIntegrable (fun y ↦ fderiv ℝ (fun s ↦ g y s) t) volume a b := by
    have heq : (fun y ↦ fderiv ℝ (fun s ↦ g y s) t) =
        fun y ↦ (fderiv ℝ (Function.uncurry g) (y, t)).comp
          (ContinuousLinearMap.inr ℝ ℝ ℝ) := funext fun y ↦
      ((hg.differentiable (by decide) (y, t)).hasFDerivAt.comp t
        ((hasFDerivAt_const y t).prodMk (hasFDerivAt_id t))).fderiv
    rw [heq]; exact (((hg.fderiv_right (m := 0) le_rfl).continuous.comp
      (continuous_id.prodMk (continuous_const (y := t)))).clm_comp
      continuous_const).intervalIntegrable a b
  have hEval : (∫ y in a..b, fderiv ℝ (fun s ↦ g y s) t) 1 =
      ∫ y in a..b, deriv (fun s ↦ g y s) t := by
    have hpt : ∀ y, (fderiv ℝ (fun s ↦ g y s) t) 1 = deriv (fun s ↦ g y s) t := fun y ↦
      ((((hg.differentiable (by decide)).comp
        ((differentiable_const y).prodMk differentiable_id)).differentiableAt).hasDerivAt).deriv
        |>.symm
    simp only [intervalIntegral, sub_apply, ContinuousLinearMap.integral_apply hFderivInt.1,
      ContinuousLinearMap.integral_apply hFderivInt.2, hpt]
  rwa [hEval] at hIntDeriv

private lemma integral_backsteppingG_mul_uxx {D : ℝ} (hD : 0 ≤ D) {f : ℝ → ℝ}
    (hf1 : ∀ y ∈ Icc (0 : ℝ) D, HasDerivAt f (deriv f y) y)
    (hf2 : ∀ y ∈ Icc (0 : ℝ) D, HasDerivAt (deriv f) (deriv (deriv f) y) y)
    (hCont2 : ContinuousOn (fun y ↦ deriv (deriv f) y) (Icc (0 : ℝ) D))
    (hNeu : deriv f 0 = 0) :
    ∫ y in (0 : ℝ)..D, backsteppingG D y * deriv (fun z ↦ deriv f z) y =
      D * f D - ∫ y in (0 : ℝ)..D, f y := by
  have huIcc : [[(0 : ℝ), D]] = Icc (0 : ℝ) D := uIcc_of_le hD
  have hCont1 : ContinuousOn (deriv f) (Icc (0 : ℝ) D) := fun y hy ↦
    (hf2 y hy).continuousAt.continuousWithinAt
  have hInt1 : IntervalIntegrable (deriv f) volume 0 D := (huIcc ▸ hCont1).intervalIntegrable
  have hInt2 : IntervalIntegrable (fun y ↦ deriv (deriv f) y) volume 0 D :=
    (huIcc ▸ hCont2).intervalIntegrable
  have hIntG' : IntervalIntegrable (deriv (backsteppingG D)) volume 0 D := by
    rw [show deriv (backsteppingG D) = fun y ↦ -y from funext (deriv_backsteppingG D)]
    exact (by fun_prop : Continuous fun y : ℝ ↦ -y).intervalIntegrable 0 D
  have hIBP1 := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (fun y _ ↦ (hasDerivAt_backsteppingG D y).congr_deriv (deriv_backsteppingG D y).symm)
    (fun y hy ↦ hf2 y (huIcc ▸ hy)) hIntG' hInt2
  have hIBP2 := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (fun y _ ↦ hasDerivAt_deriv_backsteppingG D y)
    (fun y hy ↦ hf1 y (huIcc ▸ hy)) intervalIntegrable_const hInt1
  have hNegInt : (∫ y in (0 : ℝ)..D, (-1 : ℝ) * f y) = -∫ y in (0 : ℝ)..D, f y := by
    simp_rw [neg_one_mul]; exact intervalIntegral.integral_neg
  rw [hIBP1, backsteppingG_self, hNeu, mul_zero, zero_mul, sub_self, zero_sub,
    hIBP2, deriv_backsteppingG_self, deriv_backsteppingG_zero, hNegInt]
  ring

/-! ### Section 2: Classical Characteristic Gluing on $[-D, \infty)$ -/

private def classicalPBaseDeriv (D : ℝ) (w₀'' w₁' : ℝ → ℝ) (τ : ℝ) : ℝ :=
  if τ < D then (1 / 2) * (w₁' τ + w₀'' τ) else (1 / 2) * (w₁' (2 * D - τ) - w₀'' (2 * D - τ))

private def classicalPDeriv (D c₀ : ℝ) (w₀'' w₁' : ℝ → ℝ) (τ : ℝ) : ℝ :=
  riemannMu c₀ ^ Int.toNat ⌊τ / (2 * D)⌋ *
    classicalPBaseDeriv D w₀'' w₁' (τ - 2 * D * (Int.toNat ⌊τ / (2 * D)⌋ : ℝ))

private def classicalJDeriv (D c₀ KBar Z₀ : ℝ) (w₀'' w₁' : ℝ → ℝ) (s : ℝ) : ℝ :=
  let lam := -D * KBar; let γ0 := backsteppingGamma D c₀ KBar 0
  if 0 ≤ s then
    (2 / (c₀ + 1)) * classicalPDeriv D c₀ w₀'' w₁' s + lam ^ 2 * γ0 * Z₀ * Real.exp (-lam * s)
  else -(w₁' (-s) - w₀'' (-s)) / (1 - c₀) + lam ^ 2 * γ0 * Z₀ * Real.exp (-lam * s)

private lemma classicalPDeriv_of_lt {D c₀ : ℝ} {w₀'' w₁' : ℝ → ℝ} {τ : ℝ}
    (h0 : 0 ≤ τ) (h2 : τ < 2 * D) :
    classicalPDeriv D c₀ w₀'' w₁' τ = classicalPBaseDeriv D w₀'' w₁' τ := by
  have hD0 : 0 < 2 * D := by linarith
  have hk : ⌊τ / (2 * D)⌋ = 0 :=
    Int.floor_eq_zero_iff.mpr ⟨div_nonneg h0 hD0.le, (div_lt_one hD0).mpr h2⟩
  dsimp only [classicalPDeriv]; rw [hk]; simp

private lemma classicalPDeriv_shift_twoD {D c₀ : ℝ} (hD : 0 < D) (w₀'' w₁' : ℝ → ℝ)
    {τ : ℝ} (hτ : 0 ≤ τ) :
    classicalPDeriv D c₀ w₀'' w₁' (τ + 2 * D) =
      riemannMu c₀ * classicalPDeriv D c₀ w₀'' w₁' τ := by
  have hD2 : 0 < 2 * D := by linarith
  have hk0 : 0 ≤ ⌊τ / (2 * D)⌋ := Int.floor_nonneg.mpr (div_nonneg hτ hD2.le)
  have hk : ⌊(τ + 2 * D) / (2 * D)⌋ = ⌊τ / (2 * D)⌋ + 1 := by
    rw [show (τ + 2 * D) / (2 * D) = τ / (2 * D) + 1 by field_simp [hD2.ne'], Int.floor_add_one]
  dsimp only [classicalPDeriv]; rw [hk]
  have hToNat : Int.toNat (⌊τ / (2 * D)⌋ + 1) = Int.toNat ⌊τ / (2 * D)⌋ + 1 := by omega
  rw [hToNat, pow_succ', mul_assoc]; congr 1
  rw [Nat.cast_add, Nat.cast_one]; congr 2; ring

private lemma classicalPDeriv_continuousOn_Ici {D c₀ : ℝ} (hD : 0 < D) (hc₀ : 0 < c₀)
    {w₀'' w₁' : ℝ → ℝ} (hw₀'' : Continuous w₀'') (hw₁' : Continuous w₁')
    (hw₀''D : w₀'' D = 0) (hw₁'0 : w₁' 0 = c₀ * w₀'' 0) :
    ContinuousOn (classicalPDeriv D c₀ w₀'' w₁') (Ici 0) := by
  let pBaseCont : ℝ → ℝ := fun τ ↦
    if τ ≤ D then (1 / 2) * (w₁' τ + w₀'' τ) else (1 / 2) * (w₁' (2 * D - τ) - w₀'' (2 * D - τ))
  have hpBaseCont : Continuous pBaseCont := by
    refine Continuous.if_le ?_ ?_ continuous_id continuous_const fun τ hτ ↦ ?_
    · fun_prop
    · fun_prop
    · rw [hτ, show 2 * D - D = D by ring, hw₀''D]; ring
  have hpBaseEq : ∀ {τ : ℝ}, τ < 2 * D →
      classicalPBaseDeriv D w₀'' w₁' τ = pBaseCont τ := fun {τ} _ ↦ by
    dsimp only [classicalPBaseDeriv, pBaseCont]
    rcases lt_trichotomy τ D with h | h | h
    · simp only [h, h.le, ↓reduceIte]
    · simp only [h, lt_irrefl D, le_rfl, ↓reduceIte, show 2 * D - D = D by ring, hw₀''D]; ring
    · simp only [not_lt.mpr h.le, not_le.mpr h, ↓reduceIte]
  have hShift : ∀ (k : ℕ) {τ : ℝ}, (k : ℝ) * (2 * D) ≤ τ →
      classicalPDeriv D c₀ w₀'' w₁' τ =
        riemannMu c₀ ^ k * classicalPDeriv D c₀ w₀'' w₁' (τ - (k : ℝ) * (2 * D)) := by
    intro k; induction k with
    | zero => intro τ _; simp
    | succ m ih =>
      intro τ hτ
      have hτ2 : (m : ℝ) * (2 * D) ≤ τ - 2 * D := by push_cast at hτ; linarith
      have h2 := ih hτ2
      have hNonneg : 0 ≤ τ - 2 * D :=
        le_trans (mul_nonneg (Nat.cast_nonneg m) (by linarith)) hτ2
      have h3 := classicalPDeriv_shift_twoD (c₀ := c₀) hD w₀'' w₁' hNonneg
      rw [sub_add_cancel] at h3
      rw [h3, h2, pow_succ', mul_assoc,
        show τ - 2 * D - (m : ℝ) * (2 * D) = τ - ((m + 1 : ℕ) : ℝ) * (2 * D) by push_cast; ring]
  have hpStep : ∀ k : ℕ, ContinuousOn (classicalPDeriv D c₀ w₀'' w₁')
      (Icc ((k : ℝ) * (2 * D)) (((k : ℝ) + 1) * (2 * D))) := fun k ↦ by
    have hSub : EqOn (classicalPDeriv D c₀ w₀'' w₁')
        (fun τ ↦ riemannMu c₀ ^ k * pBaseCont (τ - (k : ℝ) * (2 * D)))
        (Icc ((k : ℝ) * (2 * D)) (((k : ℝ) + 1) * (2 * D))) := fun τ hτ ↦ by
      rw [hShift k hτ.1]
      rcases eq_or_lt_of_le hτ.2 with hEq | hLt
      · dsimp only
        rw [hEq, show ((k : ℝ) + 1) * (2 * D) - (k : ℝ) * (2 * D) = 0 + 2 * D by ring]
        rw [classicalPDeriv_shift_twoD hD w₀'' w₁' le_rfl,
          classicalPDeriv_of_lt le_rfl (by linarith)]
        dsimp only [classicalPBaseDeriv, pBaseCont]
        have hNotLe : ¬ (0 + 2 * D ≤ D) := by linarith
        rw [show (if (0 : ℝ) < D then (1 / 2) * (w₁' 0 + w₀'' 0)
              else (1 / 2) * (w₁' (2 * D - 0) - w₀'' (2 * D - 0))) =
              (1 / 2) * (w₁' 0 + w₀'' 0) from by simp only [hD, ↓reduceIte],
            show (if 0 + 2 * D ≤ D then (1 / 2) * (w₁' (0 + 2 * D) + w₀'' (0 + 2 * D))
              else (1 / 2) * (w₁' (2 * D - (0 + 2 * D)) - w₀'' (2 * D - (0 + 2 * D)))) =
              (1 / 2) * (w₁' 0 - w₀'' 0) from by
              simp only [hNotLe, ↓reduceIte, show 2 * D - (0 + 2 * D) = 0 by ring] ]
        rw [riemannMu_apply, hw₁'0]
        have h1pc : c₀ + 1 ≠ 0 := by linarith
        field_simp [h1pc]
      · have h0' : 0 ≤ τ - (k : ℝ) * (2 * D) := sub_nonneg.mpr hτ.1
        have h2' : τ - (k : ℝ) * (2 * D) < 2 * D := by linarith
        rw [classicalPDeriv_of_lt h0' h2', hpBaseEq h2']
    exact ((continuous_const.mul (hpBaseCont.comp (continuous_id.sub
      continuous_const))).continuousOn).congr hSub
  have hpPref : ∀ n : ℕ, ContinuousOn (classicalPDeriv D c₀ w₀'' w₁')
      (Icc 0 (((n : ℝ) + 1) * (2 * D))) := fun n ↦ by
    induction n with
    | zero => simpa using hpStep 0
    | succ n ih =>
      have hUn : Icc (0 : ℝ) ((((n + 1 : ℕ) : ℝ) + 1) * (2 * D)) =
          Icc 0 (((n : ℝ) + 1) * (2 * D)) ∪
            Icc (((n : ℝ) + 1) * (2 * D)) ((((n + 1 : ℕ) : ℝ) + 1) * (2 * D)) := by
        ext x; constructor
        · intro ⟨hx0, hxU⟩
          rcases le_or_gt x (((n : ℝ) + 1) * (2 * D)) with hL | hR
          · exact Or.inl ⟨hx0, hL⟩
          · exact Or.inr ⟨hR.le, hxU⟩
        · rintro (⟨hx0, hxU⟩ | ⟨hxL, hxU⟩)
          · exact ⟨hx0, hxU.trans (by push_cast; linarith)⟩
          · have hkN : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
            exact ⟨le_trans (by positivity) hxL, hxU⟩
      have hCont : ContinuousOn (classicalPDeriv D c₀ w₀'' w₁')
          (Icc (0 : ℝ) (((n : ℝ) + 1) * (2 * D)) ∪
            Icc (((n : ℝ) + 1) * (2 * D)) ((((n + 1 : ℕ) : ℝ) + 1) * (2 * D))) :=
        ih.union_of_isClosed (by simpa using hpStep (n + 1)) isClosed_Icc isClosed_Icc
      simpa only [← hUn] using hCont
  intro s (hs : 0 ≤ s)
  obtain ⟨n, hn⟩ := exists_nat_gt (s / (2 * D))
  have hsLt : s < ((n : ℝ) + 1) * (2 * D) := by
    have := (div_lt_iff₀ (by linarith : 0 < 2 * D)).mp hn; linarith
  exact ((hpPref n) s ⟨hs, hsLt.le⟩).mono_of_mem_nhdsWithin
    (mem_nhdsWithin.mpr ⟨Iio (((n : ℝ) + 1) * (2 * D)), isOpen_Iio, hsLt,
      fun r hr ↦ ⟨hr.2, hr.1.le⟩⟩)

private lemma classicalJDeriv_continuousOn {D c₀ KBar Z₀ : ℝ} (hD : 0 < D) (hc₀ : 0 < c₀)
    (hc1 : c₀ ≠ 1) {w₀'' w₁' : ℝ → ℝ} (hw₀'' : Continuous w₀'') (hw₁' : Continuous w₁')
    (hw₀''D : w₀'' D = 0) (hw₁'0 : w₁' 0 = c₀ * w₀'' 0) :
    ContinuousOn (classicalJDeriv D c₀ KBar Z₀ w₀'' w₁') (Ici (-D)) := by
  let lam := -D * KBar; let γ0 := backsteppingGamma D c₀ KBar 0
  have hpIci := classicalPDeriv_continuousOn_Ici hD hc₀ hw₀'' hw₁' hw₀''D hw₁'0
  have hjPos : ContinuousOn (classicalJDeriv D c₀ KBar Z₀ w₀'' w₁') (Ici 0) := by
    have hExp : ContinuousOn (fun s : ℝ ↦ lam ^ 2 * γ0 * Z₀ * Real.exp (-lam * s)) (Ici 0) :=
      (by fun_prop : Continuous fun s : ℝ ↦
        lam ^ 2 * γ0 * Z₀ * Real.exp (-lam * s)).continuousOn
    exact ((hpIci.const_mul (2 / (c₀ + 1))).add hExp).congr fun s (hs : 0 ≤ s) ↦ by
      dsimp only [classicalJDeriv, lam, γ0]; simp only [hs, ↓reduceIte]; rfl
  have hjNeg : ContinuousOn (classicalJDeriv D c₀ KBar Z₀ w₀'' w₁') (Icc (-D) 0) := by
    have hC : ContinuousOn (fun s ↦ -(w₁' (-s) - w₀'' (-s)) / (1 - c₀) +
        lam ^ 2 * γ0 * Z₀ * Real.exp (-lam * s)) (Icc (-D) 0) := by
      have _ := hw₀''; have _ := hw₁'; fun_prop
    refine hC.congr fun s hs ↦ ?_
    rcases eq_or_lt_of_le hs.2 with rfl | hNeg
    · rw [classicalJDeriv]; simp only [le_rfl, ↓reduceIte, neg_zero]
      rw [classicalPDeriv_of_lt le_rfl (by linarith)]
      dsimp only [classicalPBaseDeriv]; simp only [hD, ↓reduceIte, hw₁'0]
      have h1pc : c₀ + 1 ≠ 0 := by linarith
      have h1c : 1 - c₀ ≠ 0 := sub_ne_zero.mpr hc1.symm
      congr 1; field_simp [h1pc, h1c]; ring
    · dsimp only [classicalJDeriv, lam, γ0]; simp only [not_le.mpr hNeg, ↓reduceIte]
  have hUn : Ici (-D) = Icc (-D) 0 ∪ Ici 0 := by
    ext s; constructor
    · intro hs; rcases le_or_gt s 0 with hL | hR
      · exact Or.inl ⟨hs, hL⟩
      · exact Or.inr hR.le
    · rintro (⟨hs, _⟩ | hs)
      · exact hs
      · exact (neg_nonpos.mpr hD.le).trans hs
  rw [hUn]; exact hjNeg.union_of_isClosed hjPos isClosed_Icc isClosed_Ici

private lemma riemannP_sub_zero_eq_integral_classical {D c₀ : ℝ} (hD : 0 < D) (hc₀ : 0 < c₀)
    {w₀' w₁ w₀'' w₁' : ℝ → ℝ}
    (hw₀d : ∀ x, HasDerivAt w₀' (w₀'' x) x) (hw₁d : ∀ x, HasDerivAt w₁ (w₁' x) x)
    (hw₀'' : Continuous w₀'') (hw₁' : Continuous w₁') (hw₁D : w₁ D = 0)
    (hw₀''D : w₀'' D = 0) (hw₁'0 : w₁' 0 = c₀ * w₀'' 0)
    (hw₂DMatch : -(1 / 2 : ℝ) * (w₁ 0 - w₀' 0) = riemannMu c₀ * ((1 / 2 : ℝ) * (w₁ 0 + w₀' 0)))
    {τ : ℝ} (hτ : 0 ≤ τ) :
    riemannP D c₀ w₀' w₁ τ - riemannP D c₀ w₀' w₁ 0 =
      ∫ r in (0 : ℝ)..τ, classicalPDeriv D c₀ w₀'' w₁' r := by
  have hpCont := classicalPDeriv_continuousOn_Ici hD hc₀ hw₀'' hw₁' hw₀''D hw₁'0
  have hpIntOf : ∀ {a b : ℝ}, 0 ≤ a → 0 ≤ b →
      IntervalIntegrable (classicalPDeriv D c₀ w₀'' w₁') volume a b := fun {a b} ha hb ↦ by
    refine (hpCont.mono ?_).intervalIntegrable
    rcases le_or_gt a b with h | h
    · rw [uIcc_of_le h]; exact fun _ hr ↦ ha.trans hr.1
    · rw [uIcc_of_ge h.le]; exact fun _ hr ↦ hb.trans hr.1
  have hSub0D : ∀ x ∈ Icc (0 : ℝ) D, (∫ r in (0 : ℝ)..x, classicalPDeriv D c₀ w₀'' w₁' r) =
      (1 / 2) * ((w₁ x - w₁ 0) + (w₀' x - w₀' 0)) := fun x hx ↦ by
    have hAe : ∀ᵐ r ∂volume, r ∈ Ι (0 : ℝ) x →
        classicalPDeriv D c₀ w₀'' w₁' r = (1 / 2) * (w₁' r + w₀'' r) := by
      filter_upwards [volume.ae_ne x] with r hrNe hr
      rw [uIoc_of_le hx.1] at hr
      have hrD : r < D := (lt_of_le_of_ne hr.2 hrNe).trans_le hx.2
      rw [classicalPDeriv_of_lt hr.1.le (hrD.trans (by linarith)), classicalPBaseDeriv]
      simp only [hrD, ↓reduceIte]
    have hFtc : (∫ r in (0 : ℝ)..x, (1 / 2 : ℝ) * (w₁' r + w₀'' r)) =
        (1 / 2) * ((w₁ x - w₁ 0) + (w₀' x - w₀' 0)) := by
      have hd : ∀ r, HasDerivAt (fun z ↦ (1 / 2 : ℝ) * (w₁ z + w₀' z))
          ((1 / 2 : ℝ) * (w₁' r + w₀'' r)) r := fun r ↦ ((hw₁d r).add (hw₀d r)).const_mul (1 / 2)
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ ↦ hd r)
        ((by fun_prop : Continuous fun r ↦ (1 / 2 : ℝ) * (w₁' r + w₀'' r)).intervalIntegrable
          0 x)]
      ring
    rw [intervalIntegral.integral_congr_ae hAe, hFtc]
  have hSubD2 : ∀ x ∈ Icc D (2 * D), (∫ r in D..x, classicalPDeriv D c₀ w₀'' w₁' r) =
      (1 / 2) * ((w₁ D - w₁ (2 * D - x)) - (w₀' D - w₀' (2 * D - x))) := fun x hx ↦ by
    have hAe : ∀ᵐ r ∂volume, r ∈ Ι D x →
        classicalPDeriv D c₀ w₀'' w₁' r = (1 / 2) * (w₁' (2 * D - r) - w₀'' (2 * D - r)) := by
      filter_upwards [volume.ae_ne (2 * D)] with r hrNe hr
      rw [uIoc_of_le hx.1] at hr
      have hr2 : r < 2 * D := lt_of_le_of_ne (hr.2.trans hx.2) hrNe
      rw [classicalPDeriv_of_lt (hD.le.trans hr.1.le) hr2, classicalPBaseDeriv]
      simp only [not_lt.mpr hr.1.le, ↓reduceIte]
    have hd : ∀ r, HasDerivAt (fun z ↦ -(1 / 2 : ℝ) * (w₁ (2 * D - z) - w₀' (2 * D - z)))
        ((1 / 2 : ℝ) * (w₁' (2 * D - r) - w₀'' (2 * D - r))) r := fun r ↦ by
      have d1 : HasDerivAt (fun z ↦ w₁ (2 * D - z)) (-w₁' (2 * D - r)) r :=
        ((hw₁d (2 * D - r)).comp r ((hasDerivAt_id r).const_sub (2 * D))).congr_deriv (by ring)
      have d0 : HasDerivAt (fun z ↦ w₀' (2 * D - z)) (-w₀'' (2 * D - r)) r :=
        ((hw₀d (2 * D - r)).comp r ((hasDerivAt_id r).const_sub (2 * D))).congr_deriv (by ring)
      exact ((d1.sub d0).const_mul (-(1 / 2))).congr_deriv (by ring)
    have hFtc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ ↦ hd r)
      ((by fun_prop : Continuous fun r ↦ (1 / 2 : ℝ) * (w₁' (2 * D - r) -
        w₀'' (2 * D - r))).intervalIntegrable D x)
    rw [intervalIntegral.integral_congr_ae hAe, hFtc, show 2 * D - D = D by ring]; ring
  have hP0 : riemannP D c₀ w₀' w₁ (2 * D) - riemannP D c₀ w₀' w₁ 0 =
      ∫ r in (0 : ℝ)..(2 * D), classicalPDeriv D c₀ w₀'' w₁' r := by
    have hD2 : (0 : ℝ) ≤ 2 * D := by linarith
    have hSplit := intervalIntegral.integral_add_adjacent_intervals
      (hpIntOf le_rfl hD.le) (hpIntOf hD.le hD2)
    have hP2D : riemannP D c₀ w₀' w₁ (2 * D) = riemannMu c₀ * riemannP D c₀ w₀' w₁ 0 := by
      have h := riemannP_shift_twoD (c₀ := c₀) hD w₀' w₁ (τ := 0) le_rfl; rwa [zero_add] at h
    have hPZero : riemannP D c₀ w₀' w₁ 0 = (1 / 2) * (w₁ 0 + w₀' 0) := by
      rw [riemannP_of_lt le_rfl (by linarith), riemannBase_apply]; simp only [hD, ↓reduceIte]
    rw [← hSplit, hSub0D D (right_mem_Icc.mpr hD.le), hSubD2 (2 * D) ⟨by linarith, le_rfl⟩,
      show 2 * D - 2 * D = 0 by ring, hP2D, hPZero]
    linarith [hw₁D, hw₂DMatch]
  have hBase : ∀ τ₀ : ℝ, 0 ≤ τ₀ → τ₀ < 2 * D →
      riemannP D c₀ w₀' w₁ τ₀ - riemannP D c₀ w₀' w₁ 0 =
        ∫ r in (0 : ℝ)..τ₀, classicalPDeriv D c₀ w₀'' w₁' r := fun τ₀ hτ0 hτ2 ↦ by
    rcases lt_or_ge τ₀ D with hτD | hDτ
    · rw [riemannP_of_lt hτ0 hτ2, riemannP_of_lt le_rfl (by linarith), riemannBase_apply,
        riemannBase_apply, hSub0D τ₀ ⟨hτ0, hτD.le⟩]
      simp only [hτD, hD, ↓reduceIte]; ring
    · have hSplit := intervalIntegral.integral_add_adjacent_intervals
        (hpIntOf le_rfl hD.le) (hpIntOf hD.le hτ0)
      rw [← hSplit, hSub0D D (right_mem_Icc.mpr hD.le), hSubD2 τ₀ ⟨hDτ, hτ2.le⟩,
        riemannP_of_lt hτ0 hτ2, riemannP_of_lt le_rfl (by linarith), riemannBase_apply,
        riemannBase_apply]
      simp only [not_lt.mpr hDτ, hD, ↓reduceIte, hw₁D]; ring
  have hk_step : ∀ k : ℕ, ∀ s : ℝ, 0 ≤ s → s < 2 * D →
      riemannP D c₀ w₀' w₁ (s + (k : ℝ) * (2 * D)) - riemannP D c₀ w₀' w₁ 0 =
        ∫ r in (0 : ℝ)..(s + (k : ℝ) * (2 * D)), classicalPDeriv D c₀ w₀'' w₁' r := by
    intro k; induction k with
    | zero => intro s hs0 hs2; simpa using hBase s hs0 hs2
    | succ k ih =>
      intro s hs0 hs2
      have hk0 : 0 ≤ s + (k : ℝ) * (2 * D) := by positivity
      have hSplit1 := intervalIntegral.integral_add_adjacent_intervals
        (hpIntOf le_rfl (by linarith : 0 ≤ 2 * D))
        (hpIntOf (by linarith : 0 ≤ 2 * D) (by linarith : 0 ≤ s + (k : ℝ) * (2 * D) + 2 * D))
      have hComp := intervalIntegral.integral_comp_add_right
        (f := classicalPDeriv D c₀ w₀'' w₁') (a := 0) (b := s + (k : ℝ) * (2 * D)) (2 * D)
      rw [zero_add] at hComp
      have hIntShift : (∫ r in (0 : ℝ)..(s + (k : ℝ) * (2 * D)),
            classicalPDeriv D c₀ w₀'' w₁' (r + 2 * D)) =
          riemannMu c₀ * ∫ r in (0 : ℝ)..(s + (k : ℝ) * (2 * D)),
            classicalPDeriv D c₀ w₀'' w₁' r := by
        rw [← intervalIntegral.integral_const_mul]
        exact intervalIntegral.integral_congr fun r hr ↦
          classicalPDeriv_shift_twoD hD w₀'' w₁' (uIcc_of_le hk0 ▸ hr).1
      have hPShift := riemannP_shift_twoD (c₀ := c₀) hD w₀' w₁ hk0
      have hEnd : s + ((↑(k + 1) : ℝ) * (2 * D)) = s + (k : ℝ) * (2 * D) + 2 * D := by
        push_cast; ring
      have hP2D : riemannP D c₀ w₀' w₁ (2 * D) = riemannMu c₀ * riemannP D c₀ w₀' w₁ 0 := by
        have h := riemannP_shift_twoD (c₀ := c₀) hD w₀' w₁ (τ := 0) le_rfl; rwa [zero_add] at h
      rw [hEnd, ← hSplit1, ← hComp, hIntShift, ← ih s hs0 hs2, ← hP0, hPShift, hP2D]; ring
  have hk_nn : 0 ≤ ⌊τ / (2 * D)⌋ := Int.floor_nonneg.mpr (div_nonneg hτ (by linarith))
  set k : ℕ := Int.toNat ⌊τ / (2 * D)⌋
  have hkEq : (k : ℝ) = (⌊τ / (2 * D)⌋ : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hk_nn
  set s := τ - (k : ℝ) * (2 * D)
  have hs0 : 0 ≤ s := by
    dsimp only [s]; rw [hkEq]
    exact sub_nonneg.mpr ((le_div_iff₀ (by linarith : (0 : ℝ) < 2 * D)).mp (Int.floor_le _))
  have hs2 : s < 2 * D := by
    dsimp only [s]; rw [hkEq, mul_comm]
    have := (div_lt_iff₀ (by linarith : (0 : ℝ) < 2 * D)).mp (Int.lt_floor_add_one (τ / (2 * D)))
    linarith
  have hτEq : s + (k : ℝ) * (2 * D) = τ := by dsimp only [s]; ring
  rw [← hτEq]; exact hk_step k s hs0 hs2

private lemma classicalJ_sub_zero_eq_integral {D c₀ KBar Z₀ : ℝ} (hD : 0 < D) (hc₀ : 0 < c₀)
    (hc1 : c₀ ≠ 1) {w₀' w₁ w₀'' w₁' : ℝ → ℝ}
    (hw₀d : ∀ x, HasDerivAt w₀' (w₀'' x) x) (hw₁d : ∀ x, HasDerivAt w₁ (w₁' x) x)
    (hw₀'' : Continuous w₀'') (hw₁' : Continuous w₁') (hw₁D : w₁ D = 0)
    (hw₀''D : w₀'' D = 0) (hw₁'0 : w₁' 0 = c₀ * w₀'' 0)
    (hu0'_0 : w₁ 0 - w₀' 0 = (1 - c₀) * ((1 / (c₀ + 1)) * (w₁ 0 + w₀' 0)))
    {s : ℝ} (_hs : -D ≤ s) :
    invWaveJ D c₀ KBar Z₀ w₀' w₁ s - invWaveJ D c₀ KBar Z₀ w₀' w₁ 0 =
      ∫ r in (0 : ℝ)..s, classicalJDeriv D c₀ KBar Z₀ w₀'' w₁' r := by
  set lam := -D * KBar; set γ0 := backsteppingGamma D c₀ KBar 0
  have h1pc : 1 + c₀ ≠ 0 := by linarith
  have h1c : 1 - c₀ ≠ 0 := sub_ne_zero.mpr hc1.symm
  have hw₂DMatch :
      -(1 / 2 : ℝ) * (w₁ 0 - w₀' 0) = riemannMu c₀ * ((1 / 2 : ℝ) * (w₁ 0 + w₀' 0)) := by
    rw [riemannMu_apply, hu0'_0]; field_simp [h1pc]; ring
  have hExpFTC : ∀ x : ℝ,
      (-(lam * γ0 * Z₀ * Real.exp (-lam * x)) - -(lam * γ0 * Z₀ * Real.exp (-lam * 0))) =
        ∫ r in (0 : ℝ)..x, lam ^ 2 * γ0 * Z₀ * Real.exp (-lam * r) := fun x ↦ by
    have hd : ∀ r, HasDerivAt (fun τ ↦ -(lam * γ0 * Z₀ * Real.exp (-lam * τ)))
        (lam ^ 2 * γ0 * Z₀ * Real.exp (-lam * r)) r := fun r ↦ by
      have h := (((Real.hasDerivAt_exp (-lam * r)).comp r
        ((hasDerivAt_id r).const_mul (-lam))).const_mul (-(lam * γ0 * Z₀)))
      exact (h.congr_of_eventuallyEq (Eventually.of_forall fun τ ↦ by
        dsimp only [Function.comp_def, id_eq]; ring)).congr_deriv (by ring)
    exact (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ ↦ hd r)
      ((continuous_const.mul (Real.continuous_exp.comp
        (continuous_const.mul continuous_id))).intervalIntegrable 0 x)).symm
  have hExpInt : IntervalIntegrable (fun r ↦ lam ^ 2 * γ0 * Z₀ * Real.exp (-lam * r)) volume 0 s :=
    (continuous_const.mul (Real.continuous_exp.comp
      (continuous_const.mul continuous_id))).intervalIntegrable 0 s
  rcases le_or_gt 0 s with hs0 | hsNeg
  · have hP := riemannP_sub_zero_eq_integral_classical hD hc₀ hw₀d hw₁d hw₀'' hw₁' hw₁D
      hw₀''D hw₁'0 hw₂DMatch hs0
    have hpCont := classicalPDeriv_continuousOn_Ici hD hc₀ hw₀'' hw₁' hw₀''D hw₁'0
    have hPR : IntervalIntegrable (classicalPDeriv D c₀ w₀'' w₁') volume 0 s :=
      (hpCont.mono (by rw [uIcc_of_le hs0]; exact fun _ hr ↦ hr.1)).intervalIntegrable
    have hCong : (∫ r in (0 : ℝ)..s, classicalJDeriv D c₀ KBar Z₀ w₀'' w₁' r) =
        ∫ r in (0 : ℝ)..s, ((2 / (c₀ + 1)) * classicalPDeriv D c₀ w₀'' w₁' r +
          lam ^ 2 * γ0 * Z₀ * Real.exp (-lam * r)) :=
      intervalIntegral.integral_congr fun r hr ↦ by
        have hr0 : 0 ≤ r := (uIcc_of_le hs0 ▸ hr).1
        simp [classicalJDeriv, hr0, lam, γ0]
    rw [invWaveJ_nonneg hs0, invWaveJ_nonneg le_rfl, hCong,
      intervalIntegral.integral_add (hPR.const_mul _) hExpInt, intervalIntegral.integral_const_mul,
      ← hP, ← hExpFTC s]
    dsimp only [lam, γ0]; ring
  · have hP0 : riemannP D c₀ w₀' w₁ 0 = (1 / 2) * (w₁ 0 + w₀' 0) := by
      rw [riemannP_of_lt le_rfl (by linarith), riemannBase_apply]; simp only [hD, ↓reduceIte]
    have hNegFtc :
        (w₁ (-s) - w₀' (-s)) / (1 - c₀) - (w₁ 0 - w₀' 0) / (1 - c₀) =
          ∫ r in (0 : ℝ)..s, -(w₁' (-r) - w₀'' (-r)) / (1 - c₀) := by
      have hd : ∀ r, HasDerivAt (fun τ ↦ (w₁ (-τ) - w₀' (-τ)) / (1 - c₀))
          (-(w₁' (-r) - w₀'' (-r)) / (1 - c₀)) r := fun r ↦ by
        have d1 : HasDerivAt (fun τ ↦ w₁ (-τ)) (-w₁' (-r)) r :=
          ((hw₁d (-r)).comp r (hasDerivAt_neg r)).congr_deriv (by ring)
        have d0 : HasDerivAt (fun τ ↦ w₀' (-τ)) (-w₀'' (-r)) r :=
          ((hw₀d (-r)).comp r (hasDerivAt_neg r)).congr_deriv (by ring)
        exact ((d1.sub d0).div_const (1 - c₀)).congr_deriv (by ring)
      have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ ↦ hd r)
        ((by fun_prop : Continuous fun r ↦ -(w₁' (-r) - w₀'' (-r)) / (1 - c₀)).intervalIntegrable
          0 s)
      simpa only [neg_zero] using hi.symm
    have hNegInt : IntervalIntegrable (fun r ↦ -(w₁' (-r) - w₀'' (-r)) / (1 - c₀)) volume 0 s :=
      (by fun_prop : Continuous fun r ↦ -(w₁' (-r) - w₀'' (-r)) / (1 - c₀)).intervalIntegrable 0 s
    have hCong : (∫ r in (0 : ℝ)..s, classicalJDeriv D c₀ KBar Z₀ w₀'' w₁' r) =
        ∫ r in (0 : ℝ)..s, (-(w₁' (-r) - w₀'' (-r)) / (1 - c₀) +
          lam ^ 2 * γ0 * Z₀ * Real.exp (-lam * r)) := by
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards [volume.ae_ne 0] with r hr0 hr
      rw [uIoc_of_ge hsNeg.le] at hr
      have hrNeg : r < 0 := lt_of_le_of_ne hr.2 hr0
      simp [classicalJDeriv, not_le.mpr hrNeg, lam, γ0]
    rw [invWaveJ_neg hsNeg, invWaveJ_nonneg le_rfl, hP0, hCong,
      intervalIntegral.integral_add hNegInt hExpInt, ← hNegFtc, ← hExpFTC s]
    have hBaseMatch : (2 / (c₀ + 1)) * ((1 / 2) * (w₁ 0 + w₀' 0)) = (w₁ 0 - w₀' 0) / (1 - c₀) := by
      rw [hu0'_0]; field_simp [h1c]
    dsimp only [lam, γ0]; rw [hBaseMatch]; ring

private lemma invWaveJ_u_x_zero_pt {D c₀ KBar Z₀ : ℝ} (hD : 0 < D) (hc₀ : 0 < c₀)
    (hc1 : c₀ ≠ 1) (u₀' v₀ : ℝ → ℝ) {y : ℝ} (hy : y ∈ Ioo (0 : ℝ) D) :
    let lam := -D * KBar
    let w₀' := fun x ↦ u₀' x - deriv (backsteppingGamma D c₀ KBar) x * Z₀ + c₀ * v₀ x
    let w₁ := fun x ↦ v₀ x + lam * backsteppingGamma D c₀ KBar x * Z₀ + c₀ * u₀' x
    (1 / 2) * (invWaveJ D c₀ KBar Z₀ w₀' w₁ (0 + y) -
      invWaveJ D c₀ KBar Z₀ w₀' w₁ (0 - y)) = u₀' y := by
  intro lam w₀' w₁
  have h1c2 : 1 - c₀ ^ 2 ≠ 0 := by
    rw [show 1 - c₀ ^ 2 = (1 - c₀) * (1 + c₀) by ring]
    exact mul_ne_zero (sub_ne_zero.mpr hc1.symm) (by linarith)
  rw [invWaveJ_add_eq_target_plus (D := D) hc₀ hc1 w₀' w₁ hy.1.le le_rfl,
    invWaveJ_sub_eq_target_minus hD hc₀ hc1 w₀' w₁ hy.2.le le_rfl,
    show riemannP D c₀ w₀' w₁ (0 + y) = (1 / 2) * (w₁ y + w₀' y) from by
      rw [zero_add, riemannP_of_lt hy.1.le (hy.2.trans (by linarith)), riemannBase_apply,
        ite_eq_left hy.2],
    show riemannP D c₀ w₀' w₁ (0 + 2 * D - y) = -(1 / 2) * (w₁ y - w₀' y) from by
      rw [zero_add, riemannP_of_lt (by linarith [hy.2]) (by linarith [hy.1]), riemannBase_apply,
        ite_eq_right (not_lt.mpr (by linarith [hy.2])), show 2 * D - (2 * D - y) = y by ring],
    mul_zero, Real.exp_zero, mul_one]
  dsimp only [w₁, w₀', lam]; field_simp [h1c2]; ring

/-! ### Section 3: Lemma 2 Global $C^2$ Classical Solutions -/

/-- **Lemma 2 (`\label{Lema:2}`, line 513), classical $C^2$ regularity**: under
`IsAdmissibleBacksteppingParams D c₀ KBar`, for any second-order compatible classical initial data
$(\vartheta_0, u_0, v_0)$ with $u_0 \in C^2$ and $v_0 \in C^1$, there exists a global $C^2$
classical closed-loop solution $(\vartheta, u)$ of
`IsDistributedErrorSystem D ϑ u (idealControlLaw D c₀ KBar ϑ u)` satisfying the initial
conditions and uniform exponential decay `stateEnergyOmega D ϑ u t ≤ κ * stateEnergyOmega D ϑ u 0
* Real.exp (-ρ * t)` (`\eqref{eq:34}`). -/
theorem lemma2_classical_solution_of_smooth_data {D c₀ KBar : ℝ}
    (hParams : IsAdmissibleBacksteppingParams D c₀ KBar) :
    ∃ κ > 0, ∃ ρ > 0, ∀ {ϑ₀ : ℝ} {u₀ v₀ : ℝ → ℝ},
      ContDiff ℝ 2 u₀ → ContDiff ℝ 1 v₀ →
      IsCompatibleSmoothInitialData D c₀ KBar ϑ₀ u₀ v₀ →
      ∃ (ϑ : ℝ → ℝ) (u : ℝ → ℝ → ℝ),
        ContDiff ℝ 2 (Function.uncurry u) ∧
        IsDistributedErrorSystem D ϑ u (idealControlLaw D c₀ KBar ϑ u) ∧
        ϑ 0 = ϑ₀ ∧
        (∀ x ∈ Icc (0 : ℝ) D, u x 0 = u₀ x) ∧
        (∀ x ∈ Icc (0 : ℝ) D, deriv (fun s ↦ u x s) 0 = v₀ x) ∧
        (∀ t ≥ 0, stateEnergyOmega D ϑ u t ≤ κ * stateEnergyOmega D ϑ u 0 * Real.exp (-ρ * t)) := by
  obtain ⟨κ, hκ, ρ, hρ, hDecay⟩ := uniform_stateEnergyOmega_exp_decay hParams
  refine ⟨κ, hκ, ρ, hρ, fun {ϑ₀ u₀ v₀} hu₀CD hv₀CD hCompat ↦ ?_⟩
  rcases hParams with ⟨hD, hc₀, hc1, hK, hDenom⟩
  have hParams' : IsAdmissibleBacksteppingParams D c₀ KBar := ⟨hD, hc₀, hc1, hK, hDenom⟩
  set lam := -D * KBar
  set Z₀ : ℝ := ϑ₀ - deriv (backsteppingG D) D * c₀ * (∫ y in (0 : ℝ)..D, u₀ y) +
    ∫ y in (0 : ℝ)..D, backsteppingG D y * v₀ y
  rcases hCompat with ⟨hcDir0, hcNeu0, hcDir1, hcNeu1, hcDir2⟩
  let w₀_rep : ℝ → ℝ := fun x ↦ u₀ x - backsteppingGamma D c₀ KBar x * Z₀ +
    c₀ * ∫ y in (0 : ℝ)..x, v₀ y
  let w₀' : ℝ → ℝ := fun x ↦ deriv u₀ x - deriv (backsteppingGamma D c₀ KBar) x * Z₀ + c₀ * v₀ x
  let w₁ : ℝ → ℝ := fun x ↦ v₀ x + lam * backsteppingGamma D c₀ KBar x * Z₀ + c₀ * deriv u₀ x
  let w₀'' : ℝ → ℝ := fun x ↦
    deriv (deriv u₀) x - lam ^ 2 * backsteppingGamma D c₀ KBar x * Z₀ + c₀ * deriv v₀ x
  let w₁' : ℝ → ℝ := fun x ↦
    deriv v₀ x + lam * deriv (backsteppingGamma D c₀ KBar) x * Z₀ + c₀ * deriv (deriv u₀) x
  have hu₀1 : ContDiff ℝ 1 (deriv u₀) := (contDiff_succ_iff_deriv.mp hu₀CD).2.2
  have hu₀d : ∀ x, HasDerivAt u₀ (deriv u₀ x) x := fun x ↦
    (hu₀CD.differentiable (by decide) x).hasDerivAt
  have hu₀dd : ∀ x, HasDerivAt (deriv u₀) (deriv (deriv u₀) x) x := fun x ↦
    (hu₀1.differentiable (by decide) x).hasDerivAt
  have hv₀d : ∀ x, HasDerivAt v₀ (deriv v₀ x) x := fun x ↦
    (hv₀CD.differentiable (by decide) x).hasDerivAt
  have hu₀''Cont : Continuous (deriv (deriv u₀)) := (contDiff_one_iff_deriv.mp hu₀1).2
  have hv₀'Cont : Continuous (deriv v₀) := (contDiff_one_iff_deriv.mp hv₀CD).2
  have hGamCont : Continuous (backsteppingGamma D c₀ KBar) := by
    rw [backsteppingGamma_def]; fun_prop
  have hGam'Cont : Continuous (deriv (backsteppingGamma D c₀ KBar)) :=
    continuous_iff_continuousAt.mpr fun x ↦
      (hasDerivAt_deriv_backsteppingGamma D c₀ KBar x).continuousAt
  have hw₀''Cont : Continuous w₀'' := by
    have _ := hu₀''Cont; have _ := hv₀'Cont; have _ := hGamCont; dsimp only [w₀'']; fun_prop
  have hw₁'Cont : Continuous w₁' := by
    have _ := hu₀''Cont; have _ := hv₀'Cont; have _ := hGam'Cont; dsimp only [w₁']; fun_prop
  have hw₀d : ∀ x, HasDerivAt w₀' (w₀'' x) x := fun x ↦ by
    have hg := ((hasDerivAt_deriv_backsteppingGamma D c₀ KBar x).mul_const Z₀).congr_deriv
      (by dsimp only [lam])
    exact ((hu₀dd x).sub hg).add ((hv₀d x).const_mul c₀)
  have hw₁d : ∀ x, HasDerivAt w₁ (w₁' x) x := fun x ↦ by
    have hg : HasDerivAt (fun z ↦ lam * backsteppingGamma D c₀ KBar z * Z₀)
        (lam * deriv (backsteppingGamma D c₀ KBar) x * Z₀) x := by
      simpa only [mul_assoc] using
        (((hasDerivAt_backsteppingGamma D c₀ KBar x).congr_deriv
          (deriv_backsteppingGamma D c₀ KBar x).symm).mul_const Z₀).const_mul lam
    exact ((hv₀d x).add hg).add ((hu₀dd x).const_mul c₀)
  have hw₁D : w₁ D = 0 := by
    dsimp only [w₁, lam]
    rw [backsteppingGamma_self (by simpa [lam] using hDenom), hcDir1]; ring
  have hw₀''D : w₀'' D = 0 := by
    dsimp only [w₀'', lam]
    rw [backsteppingGamma_self (by simpa [lam] using hDenom)]
    linear_combination hcDir2
  have hw₁'0 : w₁' 0 = c₀ * w₀'' 0 := by
    have hg0 : deriv (backsteppingGamma D c₀ KBar) 0 =
        -c₀ * lam * backsteppingGamma D c₀ KBar 0 := by
      dsimp only [lam]; exact deriv_backsteppingGamma_zero hc1
    dsimp only [w₁', w₀'']; rw [hcNeu1, hg0]; ring
  have hu0'_0 : w₁ 0 - w₀' 0 = (1 - c₀) * ((1 / (c₀ + 1)) * (w₁ 0 + w₀' 0)) := by
    have hg0 : deriv (backsteppingGamma D c₀ KBar) 0 =
        -c₀ * lam * backsteppingGamma D c₀ KBar 0 := by
      dsimp only [lam]; exact deriv_backsteppingGamma_zero hc1
    dsimp only [w₁, w₀']; rw [hcNeu0, hg0]
    have h1pc : c₀ + 1 ≠ 0 := by linarith
    field_simp [h1pc]; ring
  have hJCont := classicalJDeriv_continuousOn (Z₀ := Z₀) (KBar := KBar) hD hc₀ hc1 hw₀''Cont
    hw₁'Cont hw₀''D hw₁'0
  let jExt : ℝ → ℝ := fun r ↦
    if -D ≤ r then classicalJDeriv D c₀ KBar Z₀ w₀'' w₁' r
    else classicalJDeriv D c₀ KBar Z₀ w₀'' w₁' (-D)
  have hjExtCont : Continuous jExt := by
    rw [← continuousOn_univ, show (univ : Set ℝ) = Iic (-D) ∪ Ici (-D) from
      (Iic_union_Ici).symm]
    refine ContinuousOn.union_of_isClosed ?_ ?_ isClosed_Iic isClosed_Ici
    · exact (continuousOn_const (c := classicalJDeriv D c₀ KBar Z₀ w₀'' w₁' (-D))).congr
        fun r (hr : r ≤ -D) ↦ by
        rcases eq_or_lt_of_le hr with rfl | hlt
        · dsimp only [jExt]; simp only [le_rfl, ↓reduceIte]
        · dsimp only [jExt]; simp only [not_le.mpr hlt, ↓reduceIte]
    · exact hJCont.congr fun r (hr : -D ≤ r) ↦ by simp [jExt, hr]
  let JcExt : ℝ → ℝ := fun s ↦ invWaveJ D c₀ KBar Z₀ w₀' w₁ 0 + ∫ r in (0 : ℝ)..s, jExt r
  have hJcDeriv : ∀ s, HasDerivAt JcExt (jExt s) s := fun s ↦
    (intervalIntegral.integral_hasDerivAt_right (hjExtCont.intervalIntegrable 0 s)
      (hjExtCont.stronglyMeasurableAtFilter _ _) hjExtCont.continuousAt).const_add _
  have hJcCD1 : ContDiff ℝ 1 JcExt := contDiff_of_hasDerivAt_local hJcDeriv
    (contDiff_zero.mpr hjExtCont)
  have hJcEq : ∀ {s : ℝ}, -D ≤ s → JcExt s = invWaveJ D c₀ KBar Z₀ w₀' w₁ s := fun {s} hs ↦ by
    have hftc := classicalJ_sub_zero_eq_integral (Z₀ := Z₀) (KBar := KBar) hD hc₀ hc1
      hw₀d hw₁d hw₀''Cont hw₁'Cont hw₁D hw₀''D hw₁'0 hu0'_0 hs
    have hIntEq : (∫ r in (0 : ℝ)..s, jExt r) =
        ∫ r in (0 : ℝ)..s, classicalJDeriv D c₀ KBar Z₀ w₀'' w₁' r := by
      refine intervalIntegral.integral_congr fun r hr ↦ ?_
      have hrD : -D ≤ r := by
        rcases le_or_gt 0 s with h | h
        · exact (neg_nonpos.mpr hD.le).trans (uIcc_of_le h ▸ hr).1
        · exact hs.trans (uIcc_of_ge h.le ▸ hr).1
      simp [jExt, hrD]
    dsimp only [JcExt]; rw [hIntEq, ← hftc]; ring
  let Φ : ℝ → ℝ := fun s ↦ ∫ r in (0 : ℝ)..s, JcExt r
  have hΦDeriv : ∀ s, HasDerivAt Φ (JcExt s) s := fun s ↦
    intervalIntegral.integral_hasDerivAt_right (hJcCD1.continuous.intervalIntegrable 0 s)
      (hJcCD1.continuous.stronglyMeasurableAtFilter _ _) hJcCD1.continuous.continuousAt
  have hΦCD2 : ContDiff ℝ 2 Φ := contDiff_of_hasDerivAt_local hΦDeriv hJcCD1
  let u : ℝ → ℝ → ℝ := fun x t ↦ u₀ 0 + (1 / 2) * (Φ (t + x) + Φ (t - x))
  have huCD2 : ContDiff ℝ 2 (Function.uncurry u) := by
    change ContDiff ℝ 2 fun p : ℝ × ℝ ↦ u₀ 0 + (1 / 2) * (Φ (p.2 + p.1) + Φ (p.2 - p.1))
    exact contDiff_const.add (contDiff_const.mul
      ((hΦCD2.comp (contDiff_snd.add contDiff_fst)).add
        (hΦCD2.comp (contDiff_snd.sub contDiff_fst))))
  have huDt : ∀ x t, HasDerivAt (fun s ↦ u x s) ((1 / 2) * (JcExt (t + x) + JcExt (t - x))) t :=
    fun x t ↦ by
      have d1 := (hΦDeriv (t + x)).comp t ((hasDerivAt_id t).add_const x)
      have d2 := (hΦDeriv (t - x)).comp t ((hasDerivAt_id t).sub_const x)
      exact (((d1.add d2).const_mul (1 / 2)).const_add (u₀ 0)).congr_deriv (by ring)
  have huDx : ∀ x t, HasDerivAt (fun z ↦ u z t) ((1 / 2) * (JcExt (t + x) - JcExt (t - x))) x :=
    fun x t ↦ by
      have d1 := (hΦDeriv (t + x)).comp x ((hasDerivAt_id x).const_add t)
      have d2 := (hΦDeriv (t - x)).comp x ((hasDerivAt_id x).const_sub t)
      exact (((d1.add d2).const_mul (1 / 2)).const_add (u₀ 0)).congr_deriv (by ring)
  have huDtt : ∀ x t, HasDerivAt (fun s ↦ deriv (fun r ↦ u x r) s)
      ((1 / 2) * (jExt (t + x) + jExt (t - x))) t := fun x t ↦ by
    rw [show (fun s ↦ deriv (fun r ↦ u x r) s) =
        fun s ↦ (1 / 2) * (JcExt (s + x) + JcExt (s - x)) from funext fun s ↦ (huDt x s).deriv]
    have d1 := (hJcDeriv (t + x)).comp t ((hasDerivAt_id t).add_const x)
    have d2 := (hJcDeriv (t - x)).comp t ((hasDerivAt_id t).sub_const x)
    exact ((d1.add d2).const_mul (1 / 2)).congr_deriv (by ring)
  have huDxx : ∀ x t, HasDerivAt (fun z ↦ deriv (fun w ↦ u w t) z)
      ((1 / 2) * (jExt (t + x) + jExt (t - x))) x := fun x t ↦ by
    rw [show (fun z ↦ deriv (fun w ↦ u w t) z) =
        fun z ↦ (1 / 2) * (JcExt (t + z) - JcExt (t - z)) from funext fun z ↦ (huDx z t).deriv]
    have d1 := (hJcDeriv (t + x)).comp x ((hasDerivAt_id x).const_add t)
    have d2 := (hJcDeriv (t - x)).comp x ((hasDerivAt_id x).const_sub t)
    exact ((d1.sub d2).const_mul (1 / 2)).congr_deriv (by ring)
  have hWaveAll : ∀ x t,
      deriv (fun s ↦ deriv (fun r ↦ u x r) s) t = deriv (fun z ↦ deriv (fun w ↦ u w t) z) x :=
    fun x t ↦ by rw [(huDtt x t).deriv, (huDxx x t).deriv]
  have hNeuAll : ∀ t, deriv (fun z ↦ u z t) 0 = 0 := fun t ↦ by
    rw [(huDx 0 t).deriv, add_zero, sub_zero, sub_self, mul_zero]
  have hw₀'_mem : MemLp w₀' 2 (volume.restrict (Ioo (0 : ℝ) D)) :=
    memLp_of_continuousOn_bounded measurableSet_Ioo Ioo_subset_Icc_self
      ((hu₀1.continuous.sub (hGam'Cont.mul continuous_const)).add
        (continuous_const.mul hv₀CD.continuous)).continuousOn
  have hw₁_mem : MemLp w₁ 2 (volume.restrict (Ioo (0 : ℝ) D)) :=
    memLp_of_continuousOn_bounded measurableSet_Ioo Ioo_subset_Icc_self
      ((hv₀CD.continuous.add ((continuous_const.mul hGamCont).mul continuous_const)).add
        (continuous_const.mul hu₀1.continuous)).continuousOn
  have hJIntEq : ∀ {s : ℝ}, -D ≤ s →
      (∫ r in (0 : ℝ)..s, invWaveJ D c₀ KBar Z₀ w₀' w₁ r) = Φ s := fun {s} hs ↦
    intervalIntegral.integral_congr fun r hr ↦ by
      have hrD : -D ≤ r := by
        rcases le_or_gt 0 s with h | h
        · exact (neg_nonpos.mpr hD.le).trans (uIcc_of_le h ▸ hr).1
        · exact hs.trans (uIcc_of_ge h.le ▸ hr).1
      exact (hJcEq hrD).symm
  have hw₀_ftc : ∀ x ∈ Icc (0 : ℝ) D, w₀_rep x - w₀_rep 0 = ∫ y in (0 : ℝ)..x, w₀' y :=
    fun x hx ↦ by
      have hu_ftc : u₀ x - u₀ 0 = ∫ y in (0 : ℝ)..x, deriv u₀ y :=
        (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ ↦ hu₀d y)
          (hu₀1.continuous.intervalIntegrable 0 x)).symm
      have hg_ftc : backsteppingGamma D c₀ KBar x * Z₀ - backsteppingGamma D c₀ KBar 0 * Z₀ =
          ∫ y in (0 : ℝ)..x, deriv (backsteppingGamma D c₀ KBar) y * Z₀ :=
        (intervalIntegral.integral_eq_sub_of_hasDerivAt
          (fun y _ ↦ ((hasDerivAt_backsteppingGamma D c₀ KBar y).congr_deriv
            (deriv_backsteppingGamma D c₀ KBar y).symm).mul_const Z₀)
          ((hGam'Cont.mul_const Z₀).intervalIntegrable 0 x)).symm
      have hv_int := hv₀CD.continuous.intervalIntegrable (μ := volume) 0 x
      have hu'_int := hu₀1.continuous.intervalIntegrable (μ := volume) 0 x
      have hg_int := (hGam'Cont.mul_const Z₀).intervalIntegrable (μ := volume) 0 x
      dsimp only [w₀_rep, w₀']
      rw [intervalIntegral.integral_same, mul_zero, add_zero,
        intervalIntegral.integral_add (hu'_int.sub hg_int) (hv_int.const_mul c₀),
        intervalIntegral.integral_sub hu'_int hg_int, intervalIntegral.integral_const_mul,
        ← hu_ftc, ← hg_ftc]
      ring
  have hw₀_rep_D : w₀_rep D = 0 := by
    dsimp only [w₀_rep]
    rw [backsteppingGamma_self (by simpa [lam] using hDenom), hcDir0]; ring
  let ϑ : ℝ → ℝ := fun t ↦ Z₀ * Real.exp (-lam * t) +
    deriv (backsteppingG D) D * c₀ * (∫ y in (0 : ℝ)..D, u y t) -
    ∫ y in (0 : ℝ)..D, backsteppingG D y * deriv (fun s ↦ u y s) t
  have hZ_eq : ∀ t, backsteppingZ D c₀ ϑ u t = Z₀ * Real.exp (-lam * t) := fun t ↦ by
    rw [backsteppingZ_apply]; dsimp only [ϑ]; ring
  have hDirD : ∀ t ≥ 0, u D t = idealControlLaw D c₀ KBar ϑ u t := fun t ht ↦ by
    have hDMatch := targetW_integral_eq_backstepping_diff (Z₀ := Z₀) hParams' hw₀_rep_D hw₀_ftc
      hw₀'_mem hw₁_mem (right_mem_Icc.mpr hD.le) ht
    have hP0 : (∫ τ in (0 : ℝ)..(t + D), riemannP D c₀ w₀' w₁ τ) -
        ∫ τ in (0 : ℝ)..(t + 2 * D - D), riemannP D c₀ w₀' w₁ τ = 0 := by
      rw [show t + 2 * D - D = t + D by ring, sub_self]
    have hVInt : (1 / 2 : ℝ) * ∫ y in (0 : ℝ)..D,
          (invWaveJ D c₀ KBar Z₀ w₀' w₁ (t + y) + invWaveJ D c₀ KBar Z₀ w₀' w₁ (t - y)) =
        ∫ y in (0 : ℝ)..D, deriv (fun s ↦ u y s) t := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun y hy ↦ ?_
      have hyI := uIcc_of_le hD.le ▸ hy
      rw [(huDt y t).deriv, hJcEq (by linarith [ht, hyI.1, hD]), hJcEq (by linarith [ht, hyI.2])]
    have hu00 : w₀_rep 0 + backsteppingGamma D c₀ KBar 0 * Z₀ = u₀ 0 := by
      dsimp only [w₀_rep]; rw [intervalIntegral.integral_same, mul_zero]; ring
    rw [idealControlLaw_apply, hZ_eq t]
    dsimp only [u]; rw [← hJIntEq (by linarith : -D ≤ t + D), ← hJIntEq (by linarith : -D ≤ t - D)]
    rw [hu00] at hDMatch
    have hDMatch' := hDMatch
    rw [hP0, zero_add, hVInt, backsteppingGamma_self (by simpa [lam] using hDenom)] at hDMatch'
    linarith
  have hϑDeriv : ∀ t ≥ 0, HasDerivAt ϑ (∫ y in (0 : ℝ)..D, u y t) t := fun t ht ↦ by
    have hZ0d : HasDerivAt (fun s ↦ Z₀ * Real.exp (-lam * s))
        (-lam * (Z₀ * Real.exp (-lam * t))) t :=
      (((Real.hasDerivAt_exp (-lam * t)).comp t (hasDerivAt_const_mul (-lam))).const_mul
        Z₀).congr_deriv (by ring)
    have hUd : HasDerivAt (fun s ↦ ∫ y in (0 : ℝ)..D, u y s)
        (∫ y in (0 : ℝ)..D, deriv (fun s ↦ u y s) t) t :=
      hasDerivAt_integral_c1 (huCD2.of_le (by decide)) 0 D t
    have hGCont : ContDiff ℝ 1 (backsteppingG D) := by rw [backsteppingG_def]; fun_prop
    have hUtCD1 : ContDiff ℝ 1 (Function.uncurry fun y s ↦ deriv (fun r ↦ u y r) s) := by
      rw [show (Function.uncurry fun y s ↦ deriv (fun r ↦ u y r) s) =
          fun p : ℝ × ℝ ↦ (1 / 2) * (JcExt (p.2 + p.1) + JcExt (p.2 - p.1)) from
        funext fun p ↦ (huDt p.1 p.2).deriv]
      exact contDiff_const.mul ((hJcCD1.comp (contDiff_snd.add contDiff_fst)).add
        (hJcCD1.comp (contDiff_snd.sub contDiff_fst)))
    have hGUtCD1 : ContDiff ℝ 1 (Function.uncurry fun y s ↦
        backsteppingG D y * deriv (fun r ↦ u y r) s) :=
      (hGCont.comp contDiff_fst).mul hUtCD1
    have hGUtd : HasDerivAt (fun s ↦ ∫ y in (0 : ℝ)..D,
          backsteppingG D y * deriv (fun r ↦ u y r) s)
        (∫ y in (0 : ℝ)..D, backsteppingG D y *
          deriv (fun s ↦ deriv (fun r ↦ u y r) s) t) t := by
      refine (hasDerivAt_integral_c1 hGUtCD1 0 D t).congr_deriv ?_
      refine intervalIntegral.integral_congr fun y _ ↦ ?_
      exact (((huDtt y t).congr_deriv (huDtt y t).deriv.symm).const_mul
        (backsteppingG D y)).deriv
    have hibp := integral_backsteppingG_mul_uxx hD.le (f := fun y ↦ u y t)
      (fun y _ ↦ (huDx y t).congr_deriv ((huDx y t).deriv.symm))
      (fun y _ ↦ (huDxx y t).congr_deriv ((huDxx y t).deriv.symm))
      ((by fun_prop : Continuous fun y ↦ (1 / 2) * (jExt (t + y) + jExt (t - y))).congr fun y ↦
        ((huDxx y t).deriv).symm).continuousOn
      (hNeuAll t)
    have hWaveInt : (∫ y in (0 : ℝ)..D, backsteppingG D y *
          deriv (fun s ↦ deriv (fun r ↦ u y r) s) t) =
        (∫ y in (0 : ℝ)..D, backsteppingG D y * deriv (fun z ↦ deriv (fun w ↦ u w t) z) y) :=
      intervalIntegral.integral_congr fun y _ ↦ by rw [hWaveAll y t]
    refine ((hZ0d.add (hUd.const_mul _)).sub hGUtd).congr_deriv ?_
    rw [hWaveInt, hibp, hDirD t ht, idealControlLaw_apply, hZ_eq t, deriv_backsteppingG_self]
    dsimp only [lam]; ring
  have hSys : IsDistributedErrorSystem D ϑ u (idealControlLaw D c₀ KBar ϑ u) :=
    { dot_vartheta := hϑDeriv
      integrable_space := fun t _ ↦
        (huCD2.continuous.comp (continuous_id.prodMk continuous_const)).intervalIntegrable 0 D
      integrable_dt := fun t _ ↦
        ((by fun_prop : Continuous fun y ↦ (1 / 2) * (JcExt (t + y) + JcExt (t - y))).congr
          fun y ↦ ((huDt y t).deriv).symm).intervalIntegrable 0 D
      hasDeriv_xx := fun x _ t _ ↦ (huDxx x t).congr_deriv ((huDxx x t).deriv.symm)
      hasDeriv_tt := fun x _ t _ ↦ (huDtt x t).congr_deriv ((huDtt x t).deriv.symm)
      wave_eq := fun x _ t _ ↦ hWaveAll x t
      neumann_zero := fun t _ ↦ hNeuAll t
      dirichlet_D := hDirD }
  have hv0Eq : ∀ x ∈ Icc (0 : ℝ) D, deriv (fun s ↦ u x s) 0 = v₀ x := fun x hx ↦ by
    have hContAll : Continuous fun y ↦ deriv (fun s ↦ u y s) 0 := by
      rw [show (fun y ↦ deriv (fun s ↦ u y s) 0) =
          fun y ↦ (1 / 2) * (JcExt (0 + y) + JcExt (0 - y)) from funext fun y ↦ (huDt y 0).deriv]
      have _ := hJcCD1.continuous; fun_prop
    have hEqOpen : EqOn (fun y ↦ deriv (fun s ↦ u y s) 0) v₀ (Ioo 0 D) := fun y hy ↦ by
      dsimp only
      rw [(huDt y 0).deriv, hJcEq (by linarith [hy.1, hD]), hJcEq (by linarith [hy.2])]
      exact invWaveJ_v_zero_pt hD hc₀ hc1 (deriv u₀) v₀ hy
    exact (closure_minimal (fun y hy ↦ hEqOpen hy) (isClosed_eq hContAll hv₀CD.continuous))
      (closure_Ioo hD.ne ▸ hx)
  have hu0Eq : ∀ x ∈ Icc (0 : ℝ) D, u x 0 = u₀ x := fun x hx ↦ by
    have hU0_0 : u 0 0 = u₀ 0 := by dsimp only [u, Φ]; simp
    have hContDx : Continuous fun y ↦ deriv (fun z ↦ u z 0) y := by
      rw [show (fun y ↦ deriv (fun z ↦ u z 0) y) =
          fun y ↦ (1 / 2) * (JcExt (0 + y) - JcExt (0 - y)) from funext fun y ↦ (huDx y 0).deriv]
      have _ := hJcCD1.continuous; fun_prop
    have hIntU : u x 0 - u 0 0 = ∫ y in (0 : ℝ)..x, deriv (fun z ↦ u z 0) y :=
      (intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun y _ ↦ (huDx y 0).congr_deriv ((huDx y 0).deriv.symm))
        (hContDx.intervalIntegrable (μ := volume) 0 x)).symm
    have hIntU0 : u₀ x - u₀ 0 = ∫ y in (0 : ℝ)..x, deriv u₀ y :=
      (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ ↦ hu₀d y)
        (hu₀1.continuous.intervalIntegrable (μ := volume) 0 x)).symm
    have hCong : (∫ y in (0 : ℝ)..x, deriv (fun z ↦ u z 0) y) = ∫ y in (0 : ℝ)..x, deriv u₀ y := by
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards [volume.ae_ne x] with y hyx hy
      rw [uIoc_of_le hx.1] at hy
      have hyI : y ∈ Ioo (0 : ℝ) D := ⟨hy.1, (lt_of_le_of_ne hy.2 hyx).trans_le hx.2⟩
      rw [(huDx y 0).deriv, hJcEq (by linarith [hyI.1, hD]), hJcEq (by linarith [hyI.2])]
      exact invWaveJ_u_x_zero_pt hD hc₀ hc1 (deriv u₀) v₀ hyI
    linarith
  have hϑ0 : ϑ 0 = ϑ₀ := by
    dsimp only [ϑ]
    have h1 : (∫ y in (0 : ℝ)..D, u y 0) = ∫ y in (0 : ℝ)..D, u₀ y :=
      intervalIntegral.integral_congr fun y hy ↦ hu0Eq y (uIcc_of_le hD.le ▸ hy)
    have h2 : (∫ y in (0 : ℝ)..D, backsteppingG D y * deriv (fun s ↦ u y s) 0) =
        ∫ y in (0 : ℝ)..D, backsteppingG D y * v₀ y :=
      intervalIntegral.integral_congr fun y hy ↦ by rw [hv0Eq y (uIcc_of_le hD.le ▸ hy)]
    rw [mul_zero, Real.exp_zero, mul_one, h1, h2]
    dsimp only [Z₀]; ring
  exact ⟨ϑ, u, huCD2, hSys, hϑ0, hu0Eq, hv0Eq, hDecay hSys huCD2⟩

/-! ### Section 4: Smooth Eigenmode and Non-Trivial $H^2 \times H^1$ Initial-Data Witnesses -/

/-- Explicit smooth exponential eigenmode witness solving the closed-loop error PDE-ODE system with
strictly positive initial energy and satisfying `IsCompatibleSmoothInitialData`. -/
theorem exists_smooth_compatible_h2_mode {D c₀ KBar : ℝ}
    (hParams : IsAdmissibleBacksteppingParams D c₀ KBar) :
    ∃ (ϑ₀ : ℝ) (u₀ v₀ : ℝ → ℝ) (ϑ : ℝ → ℝ) (u : ℝ → ℝ → ℝ),
      ContDiff ℝ ⊤ u₀ ∧ ContDiff ℝ ⊤ v₀ ∧ ContDiff ℝ ⊤ (Function.uncurry u) ∧
      IsCompatibleSmoothInitialData D c₀ KBar ϑ₀ u₀ v₀ ∧
      IsDistributedErrorSystem D ϑ u (idealControlLaw D c₀ KBar ϑ u) ∧
      ϑ 0 = ϑ₀ ∧ (∀ x, u x 0 = u₀ x) ∧ (∀ x, deriv (fun s ↦ u x s) 0 = v₀ x) ∧
      0 < stateEnergyOmega D ϑ u 0 := by
  rcases hParams with ⟨hD, hc₀, hc1, hK, hDenom⟩
  set lam := -D * KBar
  have hLamPos := backsteppingLambda_pos hD hK
  have h1c2 : 1 - c₀ ^ 2 ≠ 0 := by
    rw [show 1 - c₀ ^ 2 = (1 - c₀) * (1 + c₀) by ring]
    exact mul_ne_zero (sub_ne_zero.mpr hc1.symm) (by linarith)
  set γ := backsteppingGamma D c₀ KBar
  let vFn : ℝ → ℝ := fun x ↦ (-lam * γ x - c₀ * deriv γ x) / (1 - c₀ ^ 2)
  let uxFn : ℝ → ℝ := fun x ↦ (deriv γ x + c₀ * lam * γ x) / (1 - c₀ ^ 2)
  let uFn : ℝ → ℝ := fun x ↦ γ x - c₀ * ∫ y in (0 : ℝ)..x, vFn y
  have hGamCD : ContDiff ℝ ⊤ γ := by
    dsimp only [γ]; rw [backsteppingGamma_def, backsteppingR_def]; fun_prop
  have hGam'Eq : deriv γ = fun x ↦
      KBar * (-D * KBar) *
          (Real.exp ((-D * KBar) * x) - backsteppingR c₀ * Real.exp (-(-D * KBar) * x)) /
        (Real.exp ((-D * KBar) * D) + backsteppingR c₀ * Real.exp (-(-D * KBar) * D)) :=
    funext (deriv_backsteppingGamma D c₀ KBar)
  have hGam'CD : ContDiff ℝ ⊤ (deriv γ) := by rw [hGam'Eq, backsteppingR_def]; fun_prop
  have hvCD : ContDiff ℝ ⊤ vFn :=
    ((contDiff_const.mul hGamCD).sub (contDiff_const.mul hGam'CD)).div_const _
  have huxCD : ContDiff ℝ ⊤ uxFn :=
    (hGam'CD.add (contDiff_const.mul hGamCD)).div_const _
  have huDeriv : ∀ x, HasDerivAt uFn (uxFn x) x := fun x ↦ by
    have h1 := (hasDerivAt_backsteppingGamma D c₀ KBar x).congr_deriv
      (deriv_backsteppingGamma D c₀ KBar x).symm
    have h2 := (intervalIntegral.integral_hasDerivAt_right (hvCD.continuous.intervalIntegrable 0 x)
      (hvCD.continuous.stronglyMeasurableAtFilter _ _) hvCD.continuous.continuousAt).const_mul c₀
    exact (h1.sub h2).congr_deriv (by dsimp only [vFn, uxFn, γ]; field_simp [h1c2]; ring)
  have hvEqLam : ∀ x, vFn x = -lam * uFn x := fun x ↦ by
    have hDiff0 : ∀ y, HasDerivAt (fun z ↦ vFn z + lam * uFn z) 0 y := fun y ↦ by
      have hv' : HasDerivAt vFn ((-lam * deriv γ y - c₀ * (lam ^ 2 * γ y)) / (1 - c₀ ^ 2)) y := by
        have dg :=
          (hasDerivAt_deriv_backsteppingGamma D c₀ KBar y).congr_deriv (by dsimp only [lam])
        have dg0 := (hasDerivAt_backsteppingGamma D c₀ KBar y).congr_deriv
          (deriv_backsteppingGamma D c₀ KBar y).symm
        exact (((dg0.const_mul (-lam)).sub (dg.const_mul c₀)).div_const _).congr_deriv (by ring)
      exact (hv'.add ((huDeriv y).const_mul lam)).congr_deriv (by
        dsimp only [uxFn]; field_simp [h1c2]; ring)
    have h0 : vFn 0 + lam * uFn 0 = 0 := by
      have hg0 : deriv γ 0 = -c₀ * lam * γ 0 := by
        dsimp only [γ, lam]; exact deriv_backsteppingGamma_zero hc1
      dsimp only [vFn, uFn]; rw [intervalIntegral.integral_same, mul_zero, sub_zero, hg0]
      field_simp [h1c2]; ring
    have hc := is_const_of_deriv_eq_zero (fun y ↦ (hDiff0 y).differentiableAt)
      (fun y ↦ (hDiff0 y).deriv) x 0
    linarith
  have huEqV : uFn = fun x ↦ (-1 / lam) * vFn x := funext fun x ↦ by
    have h := hvEqLam x; have hLamNe : lam ≠ 0 := hLamPos.ne'
    calc uFn x = (-1 / lam) * (-lam * uFn x) := by field_simp [hLamNe]
      _ = (-1 / lam) * vFn x := by rw [← h]
  have huCD : ContDiff ℝ ⊤ uFn := by rw [huEqV]; exact contDiff_const.mul hvCD
  have huxDeriv : ∀ x, HasDerivAt uxFn (lam ^ 2 * uFn x) x := fun x ↦ by
    have dg := (hasDerivAt_deriv_backsteppingGamma D c₀ KBar x).congr_deriv (by dsimp only [lam])
    have dg0 := (hasDerivAt_backsteppingGamma D c₀ KBar x).congr_deriv
      (deriv_backsteppingGamma D c₀ KBar x).symm
    have h1 := ((dg.add (dg0.const_mul (c₀ * lam))).div_const (1 - c₀ ^ 2))
    refine h1.congr_deriv ?_
    have heq := hvEqLam x
    have hmul : (lam ^ 2 * γ x + c₀ * lam * deriv γ x) / (1 - c₀ ^ 2) = -lam * vFn x := by
      dsimp only [vFn]; field_simp [h1c2]; ring
    rw [hmul, heq]; ring
  have hvDeriv : ∀ x, HasDerivAt vFn (-lam * uxFn x) x := fun x ↦ by
    rw [show vFn = fun y ↦ -lam * uFn y from funext hvEqLam]
    exact (huDeriv x).const_mul (-lam)
  let ϑ₀ : ℝ := 1 + deriv (backsteppingG D) D * c₀ * (∫ y in (0 : ℝ)..D, uFn y) -
    ∫ y in (0 : ℝ)..D, backsteppingG D y * vFn y
  have hZ₀ : ϑ₀ - deriv (backsteppingG D) D * c₀ * (∫ y in (0 : ℝ)..D, uFn y) +
      ∫ y in (0 : ℝ)..D, backsteppingG D y * vFn y = 1 := by dsimp only [ϑ₀]; ring
  have hGamD : γ D = KBar := backsteppingGamma_self (by simpa [lam] using hDenom)
  have hNeu0 : uxFn 0 = 0 := by
    have hg0 : deriv γ 0 = -c₀ * lam * γ 0 := by
      dsimp only [γ, lam]; exact deriv_backsteppingGamma_zero hc1
    dsimp only [uxFn]; rw [hg0]; ring
  have hCompat : IsCompatibleSmoothInitialData D c₀ KBar ϑ₀ uFn vFn := by
    rw [isCompatibleSmoothInitialData_iff]; dsimp only
    rw [hZ₀, show deriv uFn = uxFn from funext fun x ↦ (huDeriv x).deriv,
      show deriv uxFn = fun x ↦ lam ^ 2 * uFn x from funext fun x ↦ (huxDeriv x).deriv,
      show deriv vFn = fun x ↦ -lam * uxFn x from funext fun x ↦ (hvDeriv x).deriv]
    refine ⟨?_, hNeu0, ?_, ?_, ?_⟩
    · dsimp only [uFn]; rw [hGamD]; ring
    · have hB : vFn D = (-lam * KBar - c₀ * deriv γ D) / (1 - c₀ ^ 2) := by
        dsimp only [vFn]; rw [hGamD]
      have hUx : uxFn D = (deriv γ D + c₀ * lam * KBar) / (1 - c₀ ^ 2) := by
        dsimp only [uxFn]; rw [hGamD]
      rw [hB, hUx]; dsimp only [lam]; field_simp [h1c2]; ring
    · dsimp only; rw [hNeu0, mul_zero]
    · have heq := hvEqLam D
      rw [show lam ^ 2 * uFn D + c₀ * (-lam * uxFn D) =
          (lam ^ 2 * γ D + c₀ * lam * deriv γ D + c₀ * (-lam * deriv γ D - c₀ * lam ^ 2 * γ D)) /
            (1 - c₀ ^ 2) from by
        have : lam ^ 2 * uFn D = -lam * vFn D := by rw [heq]; ring
        rw [this]; dsimp only [vFn, uxFn]; field_simp [h1c2]; ring]
      rw [hGamD]; dsimp only [lam]; field_simp [h1c2]; ring
  have hU''Eq : (fun y ↦ deriv (deriv uFn) y) = fun y ↦ lam ^ 2 * uFn y := funext fun y ↦ by
    rw [show deriv uFn = uxFn from funext fun z ↦ (huDeriv z).deriv, (huxDeriv y).deriv]
  have hibpU := integral_backsteppingG_mul_uxx hD.le (f := uFn)
    (fun y _ ↦ (huDeriv y).congr_deriv ((huDeriv y).deriv.symm))
    (fun y _ ↦ by
      rw [show deriv uFn = uxFn from funext fun z ↦ (huDeriv z).deriv]
      exact (huxDeriv y).congr_deriv ((huxDeriv y).deriv.symm))
    (hU''Eq ▸ (continuous_const.mul huCD.continuous).continuousOn)
    (by rw [(huDeriv 0).deriv]; exact hNeu0)
  have hIntUxx : (∫ y in (0 : ℝ)..D, backsteppingG D y *
        deriv (fun z ↦ deriv uFn z) y) =
      -lam * ∫ y in (0 : ℝ)..D, backsteppingG D y * vFn y := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun y _ ↦ ?_
    rw [show deriv uFn = uxFn from funext fun z ↦ (huDeriv z).deriv, (huxDeriv y).deriv,
      hvEqLam y]
    ring
  have hϑ₀Lam : -lam * ϑ₀ = ∫ y in (0 : ℝ)..D, uFn y := by
    have hUD : uFn D = KBar - c₀ * ∫ y in (0 : ℝ)..D, vFn y := by dsimp only [uFn]; rw [hGamD]
    have hIntUV : (∫ y in (0 : ℝ)..D, vFn y) = -lam * ∫ y in (0 : ℝ)..D, uFn y := by
      rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun y _ ↦ hvEqLam y
    rw [hIntUV] at hUD
    have hGIBP : D * uFn D - ∫ y in (0 : ℝ)..D, uFn y =
        -lam * ∫ y in (0 : ℝ)..D, backsteppingG D y * vFn y := hibpU.symm.trans hIntUxx
    have hlam : D * KBar + lam = 0 := by dsimp only [lam]; ring
    dsimp only [ϑ₀]; rw [deriv_backsteppingG_self]
    linear_combination hGIBP - D * hUD - hlam
  let ϑ : ℝ → ℝ := fun t ↦ Real.exp (-lam * t) * ϑ₀
  let u : ℝ → ℝ → ℝ := fun x t ↦ Real.exp (-lam * t) * uFn x
  have huCD_all : ContDiff ℝ ⊤ (Function.uncurry u) :=
    ((Real.contDiff_exp.comp (contDiff_const.mul contDiff_snd))).mul
      (huCD.comp contDiff_fst)
  have huDt : ∀ x t, HasDerivAt (fun s ↦ u x s) (Real.exp (-lam * t) * vFn x) t := fun x t ↦ by
    have hd := ((Real.hasDerivAt_exp (-lam * t)).comp t (hasDerivAt_const_mul (-lam))).mul_const
      (uFn x)
    exact hd.congr_deriv (by rw [hvEqLam x]; ring)
  have huDx : ∀ x t, HasDerivAt (fun z ↦ u z t) (Real.exp (-lam * t) * uxFn x) x := fun x t ↦
    (huDeriv x).const_mul (Real.exp (-lam * t))
  have hSys : IsDistributedErrorSystem D ϑ u (idealControlLaw D c₀ KBar ϑ u) :=
    { dot_vartheta := fun t _ ↦ by
        have hd := ((Real.hasDerivAt_exp (-lam * t)).comp t (hasDerivAt_const_mul (-lam))).mul_const
          ϑ₀
        refine hd.congr_deriv ?_
        rw [show (∫ y in (0 : ℝ)..D, u y t) = Real.exp (-lam * t) * ∫ y in (0 : ℝ)..D, uFn y from
          intervalIntegral.integral_const_mul _ _, ← hϑ₀Lam]
        ring
      integrable_space := fun t _ ↦ (huCD.continuous.const_mul _).intervalIntegrable 0 D
      integrable_dt := fun t _ ↦ by
        rw [show (fun y ↦ deriv (fun s ↦ u y s) t) = fun y ↦ Real.exp (-lam * t) * vFn y from
          funext fun y ↦ (huDt y t).deriv]
        exact (hvCD.continuous.const_mul _).intervalIntegrable 0 D
      hasDeriv_xx := fun x _ t _ ↦ by
        rw [show (fun ξ ↦ deriv (fun z ↦ u z t) ξ) = fun ξ ↦ Real.exp (-lam * t) * uxFn ξ from
          funext fun ξ ↦ (huDx ξ t).deriv]
        exact ((huxDeriv x).const_mul _).congr_deriv
          ((((huxDeriv x).const_mul _).deriv).symm)
      hasDeriv_tt := fun x _ t _ ↦ by
        rw [show (fun τ ↦ deriv (fun s ↦ u x s) τ) = fun τ ↦ Real.exp (-lam * τ) * vFn x from
          funext fun τ ↦ (huDt x τ).deriv]
        have hd := ((Real.hasDerivAt_exp (-lam * t)).comp t (hasDerivAt_const_mul (-lam))).mul_const
          (vFn x)
        exact hd.congr_deriv (hd.deriv.symm)
      wave_eq := fun x _ t _ ↦ by
        rw [show (fun τ ↦ deriv (fun s ↦ u x s) τ) = fun τ ↦ Real.exp (-lam * τ) * vFn x from
            funext fun τ ↦ (huDt x τ).deriv,
          show (fun ξ ↦ deriv (fun z ↦ u z t) ξ) = fun ξ ↦ Real.exp (-lam * t) * uxFn ξ from
            funext fun ξ ↦ (huDx ξ t).deriv]
        have hdT :=
          ((Real.hasDerivAt_exp (-lam * t)).comp t (hasDerivAt_const_mul (-lam))).mul_const
            (vFn x)
        have hdX := (huxDeriv x).const_mul (Real.exp (-lam * t))
        change deriv (fun y ↦ (Real.exp ∘ HMul.hMul (-lam)) y * vFn x) t = _
        rw [hdT.deriv, hdX.deriv, hvEqLam x]; ring
      neumann_zero := fun t _ ↦ by rw [(huDx 0 t).deriv, hNeu0, mul_zero]
      dirichlet_D := fun t _ ↦ by
        have hZ : backsteppingZ D c₀ ϑ u t = Real.exp (-lam * t) := by
          rw [backsteppingZ_apply,
            show (∫ y in (0 : ℝ)..D, u y t) = Real.exp (-lam * t) * ∫ y in (0 : ℝ)..D, uFn y from
              intervalIntegral.integral_const_mul _ _,
            show (∫ y in (0 : ℝ)..D, backsteppingG D y * deriv (fun s ↦ u y s) t) =
                Real.exp (-lam * t) * ∫ y in (0 : ℝ)..D, backsteppingG D y * vFn y from by
              rw [← intervalIntegral.integral_const_mul]
              exact intervalIntegral.integral_congr fun y _ ↦ by rw [(huDt y t).deriv]; ring]
          dsimp only [ϑ]
          calc Real.exp (-lam * t) * ϑ₀ -
                deriv (backsteppingG D) D * c₀ * (Real.exp (-lam * t) * ∫ y in (0 : ℝ)..D, uFn y) +
                Real.exp (-lam * t) * ∫ y in (0 : ℝ)..D, backsteppingG D y * vFn y
              = Real.exp (-lam * t) * (ϑ₀ - deriv (backsteppingG D) D * c₀ *
                  (∫ y in (0 : ℝ)..D, uFn y) + ∫ y in (0 : ℝ)..D, backsteppingG D y * vFn y) := by
                ring
            _ = Real.exp (-lam * t) := by rw [hZ₀, mul_one]
        rw [idealControlLaw_apply, hZ,
          show (∫ y in (0 : ℝ)..D, deriv (fun s ↦ u y s) t) =
              Real.exp (-lam * t) * ∫ y in (0 : ℝ)..D, vFn y from by
            rw [← intervalIntegral.integral_const_mul]
            exact intervalIntegral.integral_congr fun y _ ↦ (huDt y t).deriv]
        dsimp only [u, uFn]; rw [hGamD]; ring }
  have hNonZero : 0 < stateEnergyOmega D ϑ u 0 := by
    have hV0_nn : 0 ≤ ∫ y in (0 : ℝ)..D, vFn y ^ 2 :=
      intervalIntegral.integral_nonneg hD.le fun _ _ ↦ sq_nonneg _
    have hU0_nn : 0 ≤ ∫ y in (0 : ℝ)..D, uxFn y ^ 2 :=
      intervalIntegral.integral_nonneg hD.le fun _ _ ↦ sq_nonneg _
    have hSumPos : 0 < (∫ y in (0 : ℝ)..D, uxFn y ^ 2) + ∫ y in (0 : ℝ)..D, vFn y ^ 2 := by
      have hv0_ne : vFn (D / 2) ^ 2 + uxFn (D / 2) ^ 2 ≠ 0 := fun h0 ↦ by
        have hV0 : vFn (D / 2) = 0 :=
          sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (uxFn (D / 2))])
        have hU0 : uxFn (D / 2) = 0 :=
          sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (vFn (D / 2))])
        have hN1 : -lam * γ (D / 2) - c₀ * deriv γ (D / 2) = 0 := by
          simpa [vFn, h1c2] using (div_eq_zero_iff.mp hV0).resolve_right h1c2
        have hN2 : deriv γ (D / 2) + c₀ * lam * γ (D / 2) = 0 := by
          simpa [uxFn, h1c2] using (div_eq_zero_iff.mp hU0).resolve_right h1c2
        have hG0 : γ (D / 2) = 0 :=
          (mul_eq_zero.mp (show lam * (1 - c₀ ^ 2) * γ (D / 2) = 0 by
            linear_combination -(c₀ * hN2 + hN1))).resolve_left
            (mul_ne_zero hLamPos.ne' h1c2)
        have hG'0 : deriv γ (D / 2) = 0 := (mul_eq_zero.mp
          (show c₀ * deriv γ (D / 2) = 0 by linear_combination -hN1 - lam * hG0)).resolve_left
          hc₀.ne'
        have hC :=
          (gamma_deriv_pm_lam_mul (D := D) (c₀ := c₀) (KBar := KBar) (x := D / 2) hc1).2
        rw [show deriv (backsteppingGamma D c₀ KBar) (D / 2) = deriv γ (D / 2) from rfl,
          show backsteppingGamma D c₀ KBar (D / 2) = γ (D / 2) from rfl, hG0, hG'0,
          mul_zero, add_zero] at hC
        have h1c : 1 - c₀ ≠ 0 := sub_ne_zero.mpr hc1.symm
        have hGam0 := (mul_eq_zero.mp ((mul_eq_zero.mp hC.symm).resolve_right
          (Real.exp_ne_zero _))).resolve_left (mul_ne_zero hLamPos.ne' h1c)
        rw [backsteppingGamma_apply, backsteppingR_apply] at hGam0
        simp only [mul_zero, Real.exp_zero] at hGam0
        have hNum := (div_eq_zero_iff.mp hGam0).resolve_right (by simpa [lam] using hDenom)
        rw [show 1 + (1 + c₀) / (1 - c₀) * 1 = 2 / (1 - c₀) by field_simp [h1c]; ring] at hNum
        exact mul_ne_zero hK.ne (div_ne_zero two_ne_zero h1c) hNum
      have hv0_or : vFn (D / 2) ^ 2 ≠ 0 ∨ uxFn (D / 2) ^ 2 ≠ 0 := by
        by_contra h; push Not at h; exact hv0_ne (by rw [h.1, h.2, add_zero])
      have hvAt : vFn (D / 2) ≠ 0 ∨ uxFn (D / 2) ≠ 0 :=
        hv0_or.imp (fun h h0 ↦ h (by rw [h0, zero_pow two_ne_zero]))
          (fun h h0 ↦ h (by rw [h0, zero_pow two_ne_zero]))
      rcases hvAt with hvNe | huxNe
      · have hPosV := integral_pos_of_nonneg_of_pos hD (hvCD.continuous.pow 2)
          (fun _ ↦ sq_nonneg _) ⟨by linarith, by linarith⟩ (sq_pos_of_ne_zero hvNe)
        change 0 < ∫ y in (0 : ℝ)..D, vFn y ^ 2 at hPosV
        linarith
      · have hPosUx := integral_pos_of_nonneg_of_pos hD (huxCD.continuous.pow 2)
          (fun _ ↦ sq_nonneg _) ⟨by linarith, by linarith⟩ (sq_pos_of_ne_zero huxNe)
        change 0 < ∫ y in (0 : ℝ)..D, uxFn y ^ 2 at hPosUx
        linarith
    rw [stateEnergyOmega_apply,
      show (∫ y in (0 : ℝ)..D, deriv (fun z ↦ u z 0) y ^ 2) = ∫ y in (0 : ℝ)..D, uxFn y ^ 2 from
        intervalIntegral.integral_congr fun y _ ↦ by
          rw [(huDx y 0).deriv, mul_zero, Real.exp_zero, one_mul],
      show (∫ y in (0 : ℝ)..D, deriv (fun s ↦ u y s) 0 ^ 2) = ∫ y in (0 : ℝ)..D, vFn y ^ 2 from
        intervalIntegral.integral_congr fun y _ ↦ by
          rw [(huDt y 0).deriv, mul_zero, Real.exp_zero, one_mul],
      add_assoc]
    exact add_pos_of_nonneg_of_pos (sq_nonneg (ϑ 0)) hSumPos
  refine ⟨ϑ₀, uFn, vFn, ϑ, u, huCD, hvCD, huCD_all, hCompat, hSys, by simp [ϑ],
    fun x ↦ by simp [u],
    fun x ↦ by rw [(huDt x 0).deriv, mul_zero, Real.exp_zero, one_mul], hNonZero⟩

/-- Nontriviality witness for `IsCompatibleH2InitialData`: for any admissible parameter tuple
`(D, c₀, KBar)`, there exists `(ϑ₀, u₀, v₀) ∈ ℝ × H²(0, D) × H¹(0, D)` satisfying
`IsCompatibleH2InitialData` with strictly positive initial energy. -/
theorem exists_nonzero_compatibleH2InitialData {D c₀ KBar : ℝ}
    (hParams : IsAdmissibleBacksteppingParams D c₀ KBar) :
    ∃ (ϑ₀ : ℝ) (u₀ : H2Ioo D) (v₀ : H1Ioo D),
      IsCompatibleH2InitialData D c₀ KBar hParams.1 ϑ₀ u₀ v₀ ∧
      0 < sobolevEnergyOmega D ϑ₀ (TauCeti.Wkp.lowerOrder 1 u₀) (TauCeti.W1p.value v₀) := by
  have hD := hParams.1
  obtain ⟨ϑ₀, uFn, vFn, ϑ, u, huCD, hvCD, _, hCompat, _, hϑ0, hu0, hv0, hEnergyPos⟩ :=
    exists_smooth_compatible_h2_mode hParams
  have huCD2 : ContDiff ℝ 2 uFn := huCD.of_le (by decide)
  have hu1CD : ContDiff ℝ 1 (deriv uFn) := (contDiff_succ_iff_deriv.mp huCD2).2.2
  have hvCD1 : ContDiff ℝ 1 vFn := hvCD.of_le (by decide)
  have hu2Cont : Continuous (deriv (deriv uFn)) := (contDiff_one_iff_deriv.mp hu1CD).2
  have hv1Cont : Continuous (deriv vFn) := (contDiff_one_iff_deriv.mp hvCD1).2
  have huMem := memLp_of_continuousOn_bounded measurableSet_Ioo Ioo_subset_Icc_self
    (huCD.continuous.continuousOn (s := Icc 0 D))
  have hu'Mem := memLp_of_continuousOn_bounded measurableSet_Ioo Ioo_subset_Icc_self
    (hu1CD.continuous.continuousOn (s := Icc 0 D))
  have hu''Mem := memLp_of_continuousOn_bounded measurableSet_Ioo Ioo_subset_Icc_self
    (hu2Cont.continuousOn (s := Icc 0 D))
  have hvMem := memLp_of_continuousOn_bounded measurableSet_Ioo Ioo_subset_Icc_self
    (hvCD.continuous.continuousOn (s := Icc 0 D))
  have hv'Mem := memLp_of_continuousOn_bounded measurableSet_Ioo Ioo_subset_Icc_self
    (hv1Cont.continuousOn (s := Icc 0 D))
  have hdU1 : TauCeti.HasWeakLineDerivOn volume ⟨Ioo (0 : ℝ) D, isOpen_Ioo⟩
      uFn (deriv uFn) 1 :=
    TauCeti.hasWeakLineDerivOn_of_hasLineDerivAt
      (huCD.continuous.locallyIntegrable.locallyIntegrableOn _)
      (hu1CD.continuous.locallyIntegrable.locallyIntegrableOn _) fun x _ ↦ by
        simpa using (huCD2.differentiable (by decide) x).hasDerivAt.hasFDerivAt.hasLineDerivAt 1
  have hdU2 : TauCeti.HasWeakLineDerivOn volume ⟨Ioo (0 : ℝ) D, isOpen_Ioo⟩
      (deriv uFn) (deriv (deriv uFn)) 1 :=
    TauCeti.hasWeakLineDerivOn_of_hasLineDerivAt
      (hu1CD.continuous.locallyIntegrable.locallyIntegrableOn _)
      (hu2Cont.locallyIntegrable.locallyIntegrableOn _) fun x _ ↦ by
        simpa using (hu1CD.differentiable (by decide) x).hasDerivAt.hasFDerivAt.hasLineDerivAt 1
  have hdV1 : TauCeti.HasWeakLineDerivOn volume ⟨Ioo (0 : ℝ) D, isOpen_Ioo⟩
      vFn (deriv vFn) 1 :=
    TauCeti.hasWeakLineDerivOn_of_hasLineDerivAt
      (hvCD.continuous.locallyIntegrable.locallyIntegrableOn _)
      (hv1Cont.locallyIntegrable.locallyIntegrableOn _) fun x _ ↦ by
        simpa using (hvCD1.differentiable (by decide) x).hasDerivAt.hasFDerivAt.hasLineDerivAt 1
  obtain ⟨u₀, hu₀Val, hu₀Grad, _⟩ :=
    TauCeti.Wkp.exists_two_of_hasWeakLineDerivOn huMem hu'Mem hu''Mem hdU1 hdU2
  let u₀' : H1Ioo D := TauCeti.Wkp.lowerOrder 1 u₀
  have hu₀Val1 : (TauCeti.W1p.value u₀' : ℝ → ℝ) =ᵐ[volume.restrict (Ioo (0 : ℝ) D)] uFn := by
    change (TauCeti.W1p.value (TauCeti.Wkp.lowerOrder 1 u₀) : ℝ → ℝ) =ᵐ[
      volume.restrict (Ioo (0 : ℝ) D)] uFn
    simpa only [TauCeti.Wkp.value_lowerOrder_one] using hu₀Val
  have hu₀Grad1 : (TauCeti.W1p.gradient u₀' : ℝ → ℝ) =ᵐ[volume.restrict (Ioo (0 : ℝ) D)]
      deriv uFn := hu₀Grad
  let v₀ : H1Ioo D := TauCeti.W1p.mk (hvMem.toLp vFn) (hv'Mem.toLp (deriv vFn)) <| by
    refine TauCeti.hasWeakFDerivOn_iff.2 fun dir ↦ ?_
    have hsm := hdV1.smul_direction dir
    simp only [smul_eq_mul, mul_one] at hsm
    refine (hsm.congr_ae hvMem.coeFn_toLp.symm).congr_ae_deriv ?_
    filter_upwards [hv'Mem.coeFn_toLp] with x hx
    simp only [Pi.smul_apply, smul_eq_mul, hx, innerSL_apply_apply, RCLike.inner_apply,
      conj_trivial]
  let v₀' : L2Ioo D := TauCeti.W1p.value v₀
  have hv₀Val : (v₀' : ℝ → ℝ) =ᵐ[volume.restrict (Ioo (0 : ℝ) D)] vFn := by
    dsimp only [v₀']; rw [TauCeti.W1p.value_mk]; exact hvMem.coeFn_toLp
  have huRep : TauCeti.W1p.intervalRepresentativeL hD u₀' =
      ⟨fun x : Icc (0 : ℝ) D ↦ uFn x.1, huCD.continuous.comp continuous_subtype_val⟩ := by
    rw [TauCeti.W1p.intervalRepresentativeL_eq_iff]
    filter_upwards [hu₀Val1, ae_restrict_mem measurableSet_Ioo] with y hy hyI
    rw [hy]; simp [projIcc_of_mem hD.le (Ioo_subset_Icc_self hyI)]
  have hu'Rep : TauCeti.Wkp.derivIntervalRepresentativeL hD u₀ =
      ⟨fun x : Icc (0 : ℝ) D ↦ deriv uFn x.1, hu1CD.continuous.comp continuous_subtype_val⟩ := by
    rw [TauCeti.Wkp.derivIntervalRepresentativeL_def, TauCeti.W1p.intervalRepresentativeL_eq_iff,
      TauCeti.Wkp.value_derivW1pL]
    filter_upwards [hu₀Grad, ae_restrict_mem measurableSet_Ioo] with y hy hyI
    rw [hy]; simp [projIcc_of_mem hD.le (Ioo_subset_Icc_self hyI)]
  have hvRep : TauCeti.W1p.intervalRepresentativeL hD v₀ =
      ⟨fun x : Icc (0 : ℝ) D ↦ vFn x.1, hvCD.continuous.comp continuous_subtype_val⟩ := by
    rw [TauCeti.W1p.intervalRepresentativeL_eq_iff]
    filter_upwards [hv₀Val, ae_restrict_mem measurableSet_Ioo] with y hy hyI
    dsimp only [v₀'] at hy; rw [hy]; simp [projIcc_of_mem hD.le (Ioo_subset_Icc_self hyI)]
  have hIntU : (∫ y in Ioo (0 : ℝ) D, TauCeti.W1p.value u₀' y) = ∫ y in (0 : ℝ)..D, uFn y := by
    rw [integral_congr_ae hu₀Val1, ← intervalIntegral_zero_eq_setIntegral_Ioo hD.le]
  have hIntV : (∫ y in Ioo (0 : ℝ) D, v₀' y) = ∫ y in (0 : ℝ)..D, vFn y := by
    rw [integral_congr_ae hv₀Val, ← intervalIntegral_zero_eq_setIntegral_Ioo hD.le]
  have hIntGV : (∫ y in Ioo (0 : ℝ) D, backsteppingG D y * v₀' y) =
      ∫ y in (0 : ℝ)..D, backsteppingG D y * vFn y := by
    have hAe : (fun y ↦ backsteppingG D y * v₀' y) =ᵐ[volume.restrict (Ioo (0 : ℝ) D)]
        fun y ↦ backsteppingG D y * vFn y := hv₀Val.mono fun y hy ↦ by dsimp only; rw [hy]
    rw [integral_congr_ae hAe, ← intervalIntegral_zero_eq_setIntegral_Ioo hD.le]
  have hZEq : sobolevBacksteppingZ D c₀ ϑ₀ u₀' v₀' =
      ϑ₀ - deriv (backsteppingG D) D * c₀ * (∫ y in (0 : ℝ)..D, uFn y) +
        ∫ y in (0 : ℝ)..D, backsteppingG D y * vFn y := by
    rw [sobolevBacksteppingZ_apply, hIntU, hIntGV]
  rw [isCompatibleSmoothInitialData_iff] at hCompat
  rcases hCompat with ⟨hcDir, hcNeu, hcDir1, _, _⟩
  have hComp1 : IsCompatibleH1InitialData D c₀ KBar hD ϑ₀ u₀' v₀' := by
    rw [isCompatibleH1InitialData_iff, sobolevIdealControlLaw_apply, hZEq, hIntV]
    rw [DFunLike.congr_fun huRep ⟨D, right_mem_Icc.mpr hD.le⟩]; exact hcDir
  have hComp2 : TauCeti.Wkp.derivIntervalRepresentativeL hD u₀ ⟨0, left_mem_Icc.mpr hD.le⟩ = 0 := by
    rw [DFunLike.congr_fun hu'Rep ⟨0, left_mem_Icc.mpr hD.le⟩]; exact hcNeu
  have hComp3 : TauCeti.W1p.intervalRepresentativeL hD v₀ ⟨D, right_mem_Icc.mpr hD.le⟩ =
      D * KBar ^ 2 * sobolevBacksteppingZ D c₀ ϑ₀ u₀' v₀' -
        c₀ * TauCeti.Wkp.derivIntervalRepresentativeL hD u₀ ⟨D, right_mem_Icc.mpr hD.le⟩ := by
    rw [hZEq, DFunLike.congr_fun hvRep ⟨D, right_mem_Icc.mpr hD.le⟩,
      DFunLike.congr_fun hu'Rep ⟨D, right_mem_Icc.mpr hD.le⟩]
    exact hcDir1
  have hIntV2 : (∫ y in (0 : ℝ)..D, vFn y ^ 2) =
      ∫ y in (0 : ℝ)..D, deriv (fun s ↦ u y s) 0 ^ 2 :=
    intervalIntegral.integral_congr fun y _ ↦ by rw [hv0 y]
  have hEqE : sobolevEnergyOmega D ϑ₀ u₀' v₀' = stateEnergyOmega D ϑ u 0 := by
    rw [sobolevEnergyOmega_apply, stateEnergyOmega_apply,
      norm_lp_sq_eq_intervalIntegral_ae hD.le hu₀Grad1,
      norm_lp_sq_eq_intervalIntegral_ae hD.le hv₀Val, hϑ0,
      show (fun z ↦ u z 0) = uFn from funext hu0, hIntV2]
  refine ⟨ϑ₀, u₀, v₀, ?_, ?_⟩
  · rw [isCompatibleH2InitialData_iff]
    exact ⟨hComp1, hComp2, hComp3⟩
  · change 0 < sobolevEnergyOmega D ϑ₀ u₀' v₀'
    rwa [hEqE]

end

end Papers.arxiv_2601_02607
