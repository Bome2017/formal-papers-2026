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

public import Papers.arxiv_2601_02607.WaveExistence
public import PaperLib.Analysis.Sobolev.OneDimensionalHigher

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Sobolev.Wkp.LineDeriv
import TauCeti.MeasureTheory.Function.LocallyIntegrable
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Higher Sobolev ($H^2 \times H^1$) Regularity for Lemma 2

Formalization under standard Lean axioms of the higher-regularity statement of Lemma 2
(`\label{Lema:2}`, line 513) of Muchave, Coutinho, Oliveira, and Krstić (`arXiv:2601.02607v1`),
*Extremum Seeking Control for Wave-PDE Actuation with Distributed Effects*, on the canonical
second-order Sobolev carrier `TauCeti.Wkp volume ⟨Ioo 0 D, isOpen_Ioo⟩ 2 2` ($H^2(0, D)$):
- `H2Ioo D` and `IsCompatibleH2InitialData`: $H^2(0, D) \times H^1(0, D)$ boundary compatibility
  conditions ($u_0(D) = U_0$, $u_0'(0) = 0$, $v_0(D) = D\overline{K}^2 Z_0 - c_0 u_0'(D)$),
  precisely matching the continuity of the target Riemann invariant `riemannP` and `invWaveJ`
  across $\tau = D$, $\tau = 2kD$, and $s = 0$.
- `lemma2_h2_strong_regularity`: upgrades the unique weak closed-loop solution $(\vartheta, u, v)$
  into a strongly continuous trajectory in $C([0, \infty), \mathbb{R} \times H^2(0, D) \times
  H^1(0, D))$ satisfying the homogeneous Neumann boundary trace $u_x(0, t) = 0$, first-order
  boundary compatibility for all $t \ge 0$, and pointwise time differentiability
  $\partial_t u(x, t) = v(x, t)$.

## Main declarations

- `Papers.arxiv_2601_02607.H2Ioo`,
  `Papers.arxiv_2601_02607.IsCompatibleH2InitialData`:
  canonical $H^2(0, D)$ space and $H^2 \times H^1$ compatibility conditions.
- `Papers.arxiv_2601_02607.lemma2_h2_strong_regularity`:
  Lemma 2 $H^2(0, D) \times H^1(0, D)$ strong regularity.

## Source correspondence

- `SCL_two_column_template.tex` (`arXiv:2601.02607v1`):
  Section 3.1, Lemma 2 (`\label{Lema:2}`, line 513).
-/

public section

namespace Papers.arxiv_2601_02607

open MeasureTheory Set Filter Topology
open scoped ENNReal Interval

noncomputable section

/-- Canonical second-order Sobolev space $H^2(0, D)$ on $(0, D)$. -/
abbrev H2Ioo (D : ℝ) := TauCeti.Wkp volume ⟨Ioo (0 : ℝ) D, isOpen_Ioo⟩ 2 2

/-- Full first-order compatibility conditions for initial data
$(\vartheta_0, u_0, v_0) \in \mathbb{R} \times H^2(0, D) \times H^1(0, D)$:
1. zero-order Dirichlet compatibility $u_0(D) = U(\vartheta_0, u_0, v_0)$,
2. homogeneous Neumann condition $u_0'(0) = 0$,
3. first-order time-differentiated Dirichlet compatibility
   $v_0(D) = D\overline{K}^2 Z_0 - c_0 u_0'(D)$. -/
def IsCompatibleH2InitialData (D c₀ KBar : ℝ) (hD : 0 < D) (ϑ₀ : ℝ)
    (u₀ : H2Ioo D) (v₀ : H1Ioo D) : Prop :=
  IsCompatibleH1InitialData D c₀ KBar hD ϑ₀ (TauCeti.Wkp.lowerOrder 1 u₀) (TauCeti.W1p.value v₀) ∧
  TauCeti.Wkp.derivIntervalRepresentativeL hD u₀ ⟨0, left_mem_Icc.mpr hD.le⟩ = 0 ∧
  TauCeti.W1p.intervalRepresentativeL hD v₀ ⟨D, right_mem_Icc.mpr hD.le⟩ =
    D * KBar ^ 2 * sobolevBacksteppingZ D c₀ ϑ₀
        (TauCeti.Wkp.lowerOrder 1 u₀) (TauCeti.W1p.value v₀) -
      c₀ * TauCeti.Wkp.derivIntervalRepresentativeL hD u₀ ⟨D, right_mem_Icc.mpr hD.le⟩

theorem isCompatibleH2InitialData_def (D c₀ KBar : ℝ) (hD : 0 < D) (ϑ₀ : ℝ)
    (u₀ : H2Ioo D) (v₀ : H1Ioo D) :
    IsCompatibleH2InitialData D c₀ KBar hD ϑ₀ u₀ v₀ =
      (IsCompatibleH1InitialData D c₀ KBar hD ϑ₀
          (TauCeti.Wkp.lowerOrder 1 u₀) (TauCeti.W1p.value v₀) ∧
        TauCeti.Wkp.derivIntervalRepresentativeL hD u₀ ⟨0, left_mem_Icc.mpr hD.le⟩ = 0 ∧
        TauCeti.W1p.intervalRepresentativeL hD v₀ ⟨D, right_mem_Icc.mpr hD.le⟩ =
          D * KBar ^ 2 * sobolevBacksteppingZ D c₀ ϑ₀
              (TauCeti.Wkp.lowerOrder 1 u₀) (TauCeti.W1p.value v₀) -
            c₀ * TauCeti.Wkp.derivIntervalRepresentativeL hD u₀ ⟨D, right_mem_Icc.mpr hD.le⟩) := by
  rfl

@[simp, grind =] theorem isCompatibleH2InitialData_iff (D c₀ KBar : ℝ) (hD : 0 < D) (ϑ₀ : ℝ)
    (u₀ : H2Ioo D) (v₀ : H1Ioo D) :
    IsCompatibleH2InitialData D c₀ KBar hD ϑ₀ u₀ v₀ ↔
      IsCompatibleH1InitialData D c₀ KBar hD ϑ₀
          (TauCeti.Wkp.lowerOrder 1 u₀) (TauCeti.W1p.value v₀) ∧
        TauCeti.Wkp.derivIntervalRepresentativeL hD u₀ ⟨0, left_mem_Icc.mpr hD.le⟩ = 0 ∧
        TauCeti.W1p.intervalRepresentativeL hD v₀ ⟨D, right_mem_Icc.mpr hD.le⟩ =
          D * KBar ^ 2 * sobolevBacksteppingZ D c₀ ϑ₀
              (TauCeti.Wkp.lowerOrder 1 u₀) (TauCeti.W1p.value v₀) -
            c₀ * TauCeti.Wkp.derivIntervalRepresentativeL hD u₀ ⟨D, right_mem_Icc.mpr hD.le⟩ := by
  rfl

/-! ### Characteristic Derivative `riemannPDeriv` and `invWaveJDeriv` -/

private def riemannBaseDeriv (D : ℝ) (w₀'' w₁' : ℝ → ℝ) (τ : ℝ) : ℝ :=
  if τ < D then (1 / 2) * (w₁' τ + w₀'' τ) else (1 / 2) * (w₁' (2 * D - τ) - w₀'' (2 * D - τ))

private def riemannPDeriv (D c₀ : ℝ) (w₀'' w₁' : ℝ → ℝ) (τ : ℝ) : ℝ :=
  let k : ℤ := ⌊τ / (2 * D)⌋
  riemannMu c₀ ^ Int.toNat k * riemannBaseDeriv D w₀'' w₁' (τ - 2 * D * (k : ℝ))

private def invWaveJDeriv (D c₀ KBar Z₀ : ℝ) (w₀'' w₁' : ℝ → ℝ) (s : ℝ) : ℝ :=
  let lam := -D * KBar; let γ0 := backsteppingGamma D c₀ KBar 0
  if 0 ≤ s then
    (2 / (c₀ + 1)) * riemannPDeriv D c₀ w₀'' w₁' s + lam ^ 2 * γ0 * Z₀ * Real.exp (-lam * s)
  else -(w₁' (-s) - w₀'' (-s)) / (1 - c₀) + lam ^ 2 * γ0 * Z₀ * Real.exp (-lam * s)

private lemma riemannBaseDeriv_memLp_Ioo {D : ℝ} (_hD : 0 < D) {w₀'' w₁' : ℝ → ℝ}
    (hw₀'' : MemLp w₀'' 2 (volume.restrict (Ioo (0 : ℝ) D)))
    (hw₁' : MemLp w₁' 2 (volume.restrict (Ioo (0 : ℝ) D))) :
    MemLp (riemannBaseDeriv D w₀'' w₁') 2 (volume.restrict (Ioo (0 : ℝ) (2 * D))) := by
  have hL : MemLp (fun τ ↦ (1 / 2 : ℝ) * (w₁' τ + w₀'' τ)) 2 (volume.restrict (Ioo (0 : ℝ) D)) :=
    (hw₁'.add hw₀'').const_mul (1 / 2)
  have hR : MemLp (fun τ ↦ (1 / 2 : ℝ) * (w₁' (2 * D - τ) - w₀'' (2 * D - τ))) 2
      (volume.restrict (Ioo D (2 * D))) := by
    have hmp : MeasurePreserving (fun τ : ℝ ↦ 2 * D - τ)
        (volume.restrict (Ioo D (2 * D))) (volume.restrict (Ioo 0 D)) := by
      simpa [sub_self, show 2 * D - D = D by ring] using
        measurePreserving_sub_left_restrict (c := 2 * D) (a := 0) (b := D)
    exact ((hw₁'.sub hw₀'').comp_measurePreserving hmp).const_mul (1 / 2)
  exact (memLp_piecewise_ite_Ioo hL hR).ae_eq (.of_forall fun _ ↦ rfl)

private lemma riemannPDeriv_of_lt {D c₀ : ℝ} {w₀'' w₁' : ℝ → ℝ} {τ : ℝ}
    (h0 : 0 ≤ τ) (h2 : τ < 2 * D) :
    riemannPDeriv D c₀ w₀'' w₁' τ = riemannBaseDeriv D w₀'' w₁' τ := by
  have hD0 : 0 < 2 * D := by linarith
  have hdiv0 : 0 ≤ τ / (2 * D) := div_nonneg h0 hD0.le
  have hdiv1 : τ / (2 * D) < 1 := (div_lt_one hD0).mpr h2
  have hk : ⌊τ / (2 * D)⌋ = 0 := Int.floor_eq_zero_iff.mpr ⟨hdiv0, hdiv1⟩
  dsimp only [riemannPDeriv]; rw [hk]; simp

private lemma riemannPDeriv_shift_twoD {D c₀ : ℝ} (hD : 0 < D) (w₀'' w₁' : ℝ → ℝ)
    {τ : ℝ} (hτ : 0 ≤ τ) :
    riemannPDeriv D c₀ w₀'' w₁' (τ + 2 * D) = riemannMu c₀ * riemannPDeriv D c₀ w₀'' w₁' τ := by
  have hD2 : 0 < 2 * D := by linarith
  have hk0 : 0 ≤ ⌊τ / (2 * D)⌋ := Int.floor_nonneg.mpr (div_nonneg hτ hD2.le)
  have hDiv : (τ + 2 * D) / (2 * D) = τ / (2 * D) + 1 := by field_simp [hD2.ne']
  have hk : ⌊(τ + 2 * D) / (2 * D)⌋ = ⌊τ / (2 * D)⌋ + 1 := by rw [hDiv, Int.floor_add_one]
  dsimp only [riemannPDeriv]; rw [hk]
  have hToNat : Int.toNat (⌊τ / (2 * D)⌋ + 1) = Int.toNat ⌊τ / (2 * D)⌋ + 1 := by omega
  rw [hToNat, pow_succ', mul_assoc]; congr 1
  rw [show ((⌊τ / (2 * D)⌋ + 1 : ℤ) : ℝ) = (⌊τ / (2 * D)⌋ : ℝ) + 1 by push_cast; ring]
  congr 2; ring

private lemma riemannPDeriv_memLp_Ioo {D c₀ : ℝ} (hD : 0 < D) {w₀'' w₁' : ℝ → ℝ}
    (hw₀'' : MemLp w₀'' 2 (volume.restrict (Ioo (0 : ℝ) D)))
    (hw₁' : MemLp w₁' 2 (volume.restrict (Ioo (0 : ℝ) D))) (a b : ℝ) (ha : 0 ≤ a) :
    MemLp (riemannPDeriv D c₀ w₀'' w₁') 2 (volume.restrict (Ioo a b)) := by
  have hStep : ∀ k : ℕ, MemLp (riemannPDeriv D c₀ w₀'' w₁') 2
      (volume.restrict (Ioo (0 : ℝ) (((k : ℝ) + 1) * (2 * D)))) := by
    intro k; induction k with
    | zero =>
      rw [Nat.cast_zero, zero_add, one_mul]
      exact (riemannBaseDeriv_memLp_Ioo hD hw₀'' hw₁').ae_eq <|
        (ae_restrict_mem measurableSet_Ioo).mono fun τ hτ ↦
          (riemannPDeriv_of_lt hτ.1.le hτ.2).symm
    | succ k ih =>
      set c := ((k : ℝ) + 1) * (2 * D)
      have hc0 : 0 ≤ c := by positivity
      have hRight : MemLp (riemannPDeriv D c₀ w₀'' w₁') 2
          (volume.restrict (Ioo c (((↑(k + 1) : ℝ) + 1) * (2 * D)))) := by
        have hEnd : c + 2 * D = ((↑(k + 1) : ℝ) + 1) * (2 * D) := by push_cast; ring
        have hmp : MeasurePreserving (fun τ : ℝ ↦ τ - 2 * D)
            (volume.restrict (Ioo c (c + 2 * D)))
            (volume.restrict (Ioo (c - 2 * D) c)) := by
          simpa [sub_eq_add_neg] using
            measurePreserving_add_right_restrict (d := -(2 * D)) (a := c) (b := c + 2 * D)
        have hkN : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
        have hSub : Ioo (c - 2 * D) c ⊆ Ioo 0 c :=
          Ioo_subset_Ioo_left (by dsimp only [c]; nlinarith [hD, hkN])
        have hShift := ((ih.mono_measure (Measure.restrict_mono hSub le_rfl)).comp_measurePreserving
          hmp).const_mul (riemannMu c₀)
        rw [← hEnd]
        refine hShift.ae_eq <| (ae_restrict_mem measurableSet_Ioo).mono fun τ hτ ↦ ?_
        have hτ0 : 0 ≤ τ - 2 * D := by nlinarith [hτ.1, hD, hkN]
        have heq := riemannPDeriv_shift_twoD (c₀ := c₀) hD w₀'' w₁' hτ0
        rw [sub_add_cancel] at heq; exact heq.symm
      exact (memLp_piecewise_ite_Ioo ih hRight).ae_eq <|
        (ae_restrict_mem measurableSet_Ioo).mono fun _ _ ↦ by split_ifs <;> rfl
  obtain ⟨k, hk⟩ := exists_nat_gt (b / (2 * D))
  have hbLe : b ≤ ((k : ℝ) + 1) * (2 * D) := by
    have := (div_lt_iff₀ (by linarith : (0 : ℝ) < 2 * D)).mp hk; linarith
  exact (hStep k).mono_measure (Measure.restrict_mono (Ioo_subset_Ioo ha hbLe) le_rfl)

private lemma invWaveJDeriv_memLp_Ioo {D c₀ KBar Z₀ : ℝ} (hD : 0 < D) (_hc1 : c₀ ≠ 1)
    {w₀'' w₁' : ℝ → ℝ} (hw₀'' : MemLp w₀'' 2 (volume.restrict (Ioo (0 : ℝ) D)))
    (hw₁' : MemLp w₁' 2 (volume.restrict (Ioo (0 : ℝ) D))) (b : ℝ) :
    MemLp (invWaveJDeriv D c₀ KBar Z₀ w₀'' w₁') 2 (volume.restrict (Ioo (-D) b)) := by
  let lam := -D * KBar; let γ0 := backsteppingGamma D c₀ KBar 0
  have hExp := memLp_of_continuousOn_bounded measurableSet_Ioo (s := Ioo (-D) b)
    Ioo_subset_Icc_self (by fun_prop : Continuous fun s : ℝ ↦
      lam ^ 2 * γ0 * Z₀ * Real.exp (-lam * s)).continuousOn
  have hNeg : MemLp (fun s ↦ -(w₁' (-s) - w₀'' (-s)) / (1 - c₀)) 2
      (volume.restrict (Ioo (-D) 0)) := by
    simpa [div_eq_mul_inv, neg_div, sub_zero, zero_sub] using
      (((hw₁'.sub hw₀'').comp_measurePreserving
        (measurePreserving_sub_left_restrict (c := 0) (a := 0) (b := D))).neg).mul_const
        (1 - c₀)⁻¹
  let baseJ : ℝ → ℝ := fun s ↦
    if s < 0 then -(w₁' (-s) - w₀'' (-s)) / (1 - c₀)
    else (2 / (c₀ + 1)) * riemannPDeriv D c₀ w₀'' w₁' s
  have hBase : MemLp baseJ 2 (volume.restrict (Ioo (-D) b)) := by
    rcases le_or_gt b 0 with hb0 | hb0
    · exact (hNeg.mono_measure (Measure.restrict_mono (Ioo_subset_Ioo_right hb0) le_rfl)).ae_eq
        ((ae_restrict_mem measurableSet_Ioo).mono fun s hs ↦ by simp [baseJ, hs.2.trans_le hb0])
    · exact memLp_piecewise_ite_Ioo hNeg
        ((riemannPDeriv_memLp_Ioo hD hw₀'' hw₁' 0 b le_rfl).const_mul (2 / (c₀ + 1)))
  refine (hBase.add hExp).ae_eq (.of_forall fun s ↦ ?_)
  dsimp only [invWaveJDeriv, baseJ]; by_cases hs : 0 ≤ s
  · simp [hs, not_lt.mpr hs, lam, γ0]
  · simp [hs, not_le.mp hs, lam, γ0]

private lemma invWaveJDeriv_intervalIntegrable {D c₀ KBar Z₀ : ℝ} (hD : 0 < D) (hc1 : c₀ ≠ 1)
    {w₀'' w₁' : ℝ → ℝ} (hw₀'' : MemLp w₀'' 2 (volume.restrict (Ioo (0 : ℝ) D)))
    (hw₁' : MemLp w₁' 2 (volume.restrict (Ioo (0 : ℝ) D))) (a b : ℝ) (ha : -D ≤ a)
    (hb : -D ≤ b) :
    IntervalIntegrable (invWaveJDeriv D c₀ KBar Z₀ w₀'' w₁') volume a b :=
  (intervalIntegrable_of_memLp_Ioo (by linarith [le_max_left a b] : -D ≤ max a b + 1)
    (invWaveJDeriv_memLp_Ioo (Z₀ := Z₀) (KBar := KBar) hD hc1 hw₀'' hw₁' (max a b + 1))).mono_set
    ((uIcc_of_le (by linarith [le_max_left a b] : -D ≤ max a b + 1)).symm ▸
      uIcc_subset_Icc ⟨ha, (le_max_left a b).trans (by linarith)⟩
        ⟨hb, (le_max_right a b).trans (by linarith)⟩)

private lemma invWaveJDeriv_slice_memLp_Ioo {D c₀ KBar Z₀ : ℝ} (hD : 0 < D) (hc1 : c₀ ≠ 1)
    {w₀'' w₁' : ℝ → ℝ} (hw₀'' : MemLp w₀'' 2 (volume.restrict (Ioo (0 : ℝ) D)))
    (hw₁' : MemLp w₁' 2 (volume.restrict (Ioo (0 : ℝ) D))) {t : ℝ} (ht : 0 ≤ t) :
    MemLp (fun x ↦ invWaveJDeriv D c₀ KBar Z₀ w₀'' w₁' (t + x)) 2
        (volume.restrict (Ioo (0 : ℝ) D)) ∧
    MemLp (fun x ↦ invWaveJDeriv D c₀ KBar Z₀ w₀'' w₁' (t - x)) 2
        (volume.restrict (Ioo (0 : ℝ) D)) :=
  have hBig := invWaveJDeriv_memLp_Ioo (Z₀ := Z₀) (KBar := KBar) hD hc1 hw₀'' hw₁' (t + D)
  ⟨(hBig.mono_measure (Measure.restrict_mono (Ioo_subset_Ioo (by linarith) le_rfl)
      le_rfl)).comp_measurePreserving (by simpa [add_zero] using
        measurePreserving_add_left_restrict (d := t) (a := 0) (b := D)),
    (hBig.mono_measure (Measure.restrict_mono (Ioo_subset_Ioo (by linarith : -D ≤ t - D)
      (by linarith : t ≤ t + D)) le_rfl)).comp_measurePreserving (by
        simpa [sub_sub_cancel, sub_self] using
          measurePreserving_sub_left_restrict (c := t) (a := t - D) (b := t))⟩

/-! ### FTC Gluing for `riemannP` and `invWaveJ` Under Compatibility -/

private lemma riemannP_sub_zero_eq_integral_twoD {D c₀ : ℝ} (hD : 0 < D) (_hc₀ : 0 < c₀)
    {w₀' w₁ w₀'' w₁' : ℝ → ℝ}
    (hw₀_ftc : ∀ x ∈ Icc (0 : ℝ) D, w₀' x - w₀' 0 = ∫ y in (0 : ℝ)..x, w₀'' y)
    (hw₁_ftc : ∀ x ∈ Icc (0 : ℝ) D, w₁ x - w₁ 0 = ∫ y in (0 : ℝ)..x, w₁' y)
    (hw₁D : w₁ D = 0)
    (hw₀'' : MemLp w₀'' 2 (volume.restrict (Ioo (0 : ℝ) D)))
    (hw₁' : MemLp w₁' 2 (volume.restrict (Ioo (0 : ℝ) D)))
    {τ : ℝ} (hτ0 : 0 ≤ τ) (hτ2 : τ < 2 * D) :
    riemannP D c₀ w₀' w₁ τ - riemannP D c₀ w₀' w₁ 0 =
      ∫ r in (0 : ℝ)..τ, riemannPDeriv D c₀ w₀'' w₁' r := by
  have hPInt : IntervalIntegrable (riemannPDeriv D c₀ w₀'' w₁') volume 0 (2 * D) :=
    intervalIntegrable_of_memLp_Ioo (by linarith) (riemannPDeriv_memLp_Ioo hD hw₀'' hw₁' 0 (2 * D)
      le_rfl)
  have hw₁'Int : IntervalIntegrable w₁' volume 0 D := intervalIntegrable_of_memLp_Ioo hD.le hw₁'
  have hw₀''Int : IntervalIntegrable w₀'' volume 0 D := intervalIntegrable_of_memLp_Ioo hD.le hw₀''
  have hSub01 : ∀ x ∈ Icc (0 : ℝ) D,
      (∫ r in (0 : ℝ)..x, riemannPDeriv D c₀ w₀'' w₁' r) =
        (1 / 2) * ((w₁ x - w₁ 0) + (w₀' x - w₀' 0)) := fun x hx ↦ by
    have hAe : ∀ᵐ r ∂volume, r ∈ Ι (0 : ℝ) x →
        riemannPDeriv D c₀ w₀'' w₁' r = (1 / 2) * (w₁' r + w₀'' r) := by
      filter_upwards [volume.ae_ne x] with r hrNe hr
      rw [uIoc_of_le hx.1] at hr
      have hrD : r < D := (lt_of_le_of_ne hr.2 hrNe).trans_le hx.2
      rw [riemannPDeriv_of_lt hr.1.le (hrD.trans (by linarith)), riemannBaseDeriv]
      simp only [hrD, ↓reduceIte]
    have hm1 := hw₁'Int.mono_set (uIcc_of_le hD.le ▸ uIcc_of_le hx.1 ▸ Icc_subset_Icc_right hx.2)
    have hm0 := hw₀''Int.mono_set (uIcc_of_le hD.le ▸ uIcc_of_le hx.1 ▸ Icc_subset_Icc_right hx.2)
    rw [intervalIntegral.integral_congr_ae hAe, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_add hm1 hm0, ← hw₁_ftc x hx, ← hw₀_ftc x hx]
  rcases lt_or_ge τ D with hτD | hDτ
  · rw [riemannP_of_lt hτ0 hτ2, riemannP_of_lt le_rfl (by linarith), riemannBase_apply,
      riemannBase_apply, hSub01 τ ⟨hτ0, hτD.le⟩]
    simp only [hτD, hD, ↓reduceIte]; ring
  · have hP_D : riemannP D c₀ w₀' w₁ D - riemannP D c₀ w₀' w₁ 0 =
        ∫ r in (0 : ℝ)..D, riemannPDeriv D c₀ w₀'' w₁' r := by
      rw [riemannP_of_lt hD.le (by linarith), riemannP_of_lt le_rfl (by linarith),
        riemannBase_apply, riemannBase_apply, hSub01 D (right_mem_Icc.mpr hD.le)]
      simp only [lt_irrefl D, hD, ↓reduceIte, show 2 * D - D = D by ring, hw₁D]; ring
    have hSplit := intervalIntegral.integral_add_adjacent_intervals (a := 0) (b := D) (c := τ)
      (hPInt.mono_set (by
        rw [uIcc_of_le (by linarith : (0 : ℝ) ≤ 2 * D), uIcc_of_le hD.le]
        exact Icc_subset_Icc_right (by linarith)))
      (hPInt.mono_set (by
        rw [uIcc_of_le (by linarith : (0 : ℝ) ≤ 2 * D), uIcc_of_le hDτ]
        exact Icc_subset_Icc hD.le hτ2.le))
    have hDτ_int : (∫ r in D..τ, riemannPDeriv D c₀ w₀'' w₁' r) =
        (1 / 2) * ((w₁ D - w₁ (2 * D - τ)) - (w₀' D - w₀' (2 * D - τ))) := by
      have hAe : ∀ᵐ r ∂volume, r ∈ Ι D τ →
          riemannPDeriv D c₀ w₀'' w₁' r = (1 / 2) * (w₁' (2 * D - r) - w₀'' (2 * D - r)) := by
        filter_upwards with r hr
        rw [uIoc_of_le hDτ] at hr
        have hr2 : r < 2 * D := hr.2.trans_lt hτ2
        rw [riemannPDeriv_of_lt (hD.le.trans hr.1.le) hr2, riemannBaseDeriv]
        simp only [not_lt.mpr hr.1.le, ↓reduceIte]
      have hSubI : uIcc (2 * D - τ) D ⊆ uIcc 0 D := by
        rw [uIcc_of_le hD.le, uIcc_of_le (by linarith : 2 * D - τ ≤ D)]
        exact Icc_subset_Icc_left (by linarith)
      have hm1 := hw₁'Int.mono_set hSubI
      have hm0 := hw₀''Int.mono_set hSubI
      have hcomp := intervalIntegral.integral_comp_sub_left
        (f := fun y ↦ (1 / 2) * (w₁' y - w₀'' y)) (a := D) (b := τ) (2 * D)
      have hFlip : (∫ y in (2 * D - τ)..D, (1 / 2 : ℝ) * (w₁' y - w₀'' y)) =
          (1 / 2 : ℝ) * ((∫ y in (0 : ℝ)..D, w₁' y - w₀'' y) -
            ∫ y in (0 : ℝ)..(2 * D - τ), w₁' y - w₀'' y) := by
        have hS := intervalIntegral.integral_add_adjacent_intervals
          ((hw₁'Int.sub hw₀''Int).mono_set (by
            rw [uIcc_of_le hD.le, uIcc_of_le (by linarith : 0 ≤ 2 * D - τ)]
            exact Icc_subset_Icc_right (by linarith)))
          (hw₁'Int.sub hw₀''Int |>.mono_set hSubI)
        rw [intervalIntegral.integral_const_mul]; linarith
      rw [intervalIntegral.integral_congr_ae hAe]
      change (∫ r in D..τ, (1 / 2) * (w₁' (2 * D - r) - w₀'' (2 * D - r))) = _
      rw [show (∫ r in D..τ, (1 / 2) * (w₁' (2 * D - r) - w₀'' (2 * D - r))) =
          ∫ y in (2 * D - τ)..D, (1 / 2) * (w₁' y - w₀'' y) by
        rw [show 2 * D - D = D by ring] at hcomp; exact hcomp,
        hFlip, intervalIntegral.integral_sub hw₁'Int hw₀''Int,
        intervalIntegral.integral_sub
          (hw₁'Int.mono_set (by
            rw [uIcc_of_le hD.le, uIcc_of_le (by linarith : 0 ≤ 2 * D - τ)]
            exact Icc_subset_Icc_right (by linarith)))
          (hw₀''Int.mono_set (by
            rw [uIcc_of_le hD.le, uIcc_of_le (by linarith : 0 ≤ 2 * D - τ)]
            exact Icc_subset_Icc_right (by linarith))),
        ← hw₁_ftc D (right_mem_Icc.mpr hD.le), ← hw₀_ftc D (right_mem_Icc.mpr hD.le),
        ← hw₁_ftc (2 * D - τ) ⟨by linarith, by linarith⟩,
        ← hw₀_ftc (2 * D - τ) ⟨by linarith, by linarith⟩]
      ring
    rw [← hSplit, ← hP_D, hDτ_int, riemannP_of_lt (hD.le.trans hDτ) hτ2,
      riemannP_of_lt hD.le (by linarith), riemannBase_apply, riemannBase_apply]
    simp only [not_lt.mpr hDτ, lt_irrefl D, ↓reduceIte, show 2 * D - D = D by ring, hw₁D]; ring

private lemma riemannP_sub_zero_eq_integral {D c₀ : ℝ} (hD : 0 < D) (hc₀ : 0 < c₀)
    {w₀' w₁ w₀'' w₁' : ℝ → ℝ}
    (hw₀_ftc : ∀ x ∈ Icc (0 : ℝ) D, w₀' x - w₀' 0 = ∫ y in (0 : ℝ)..x, w₀'' y)
    (hw₁_ftc : ∀ x ∈ Icc (0 : ℝ) D, w₁ x - w₁ 0 = ∫ y in (0 : ℝ)..x, w₁' y)
    (hw₁D : w₁ D = 0)
    (hw₂DMatch : -(1 / 2 : ℝ) * (w₁ 0 - w₀' 0) = riemannMu c₀ * ((1 / 2 : ℝ) * (w₁ 0 + w₀' 0)))
    (hw₀'' : MemLp w₀'' 2 (volume.restrict (Ioo (0 : ℝ) D)))
    (hw₁' : MemLp w₁' 2 (volume.restrict (Ioo (0 : ℝ) D)))
    {τ : ℝ} (hτ : 0 ≤ τ) :
    riemannP D c₀ w₀' w₁ τ - riemannP D c₀ w₀' w₁ 0 =
      ∫ r in (0 : ℝ)..τ, riemannPDeriv D c₀ w₀'' w₁' r := by
  have hP0 : riemannP D c₀ w₀' w₁ (2 * D) - riemannP D c₀ w₀' w₁ 0 =
      ∫ r in (0 : ℝ)..(2 * D), riemannPDeriv D c₀ w₀'' w₁' r := by
    have hD2 : (0 : ℝ) ≤ 2 * D := by linarith
    have hw₁'Int := intervalIntegrable_of_memLp_Ioo hD.le hw₁'
    have hw₀''Int := intervalIntegrable_of_memLp_Ioo hD.le hw₀''
    have hPInt : IntervalIntegrable (riemannPDeriv D c₀ w₀'' w₁') volume 0 (2 * D) :=
      intervalIntegrable_of_memLp_Ioo hD2 (riemannPDeriv_memLp_Ioo hD hw₀'' hw₁' 0 (2 * D) le_rfl)
    have hSplit := intervalIntegral.integral_add_adjacent_intervals
      (a := 0) (b := D) (c := 2 * D)
      (hPInt.mono_set (by
        rw [uIcc_of_le hD2, uIcc_of_le hD.le]; exact Icc_subset_Icc_right (by linarith)))
      (hPInt.mono_set (by
        rw [uIcc_of_le hD2, uIcc_of_le (by linarith : D ≤ 2 * D)]
        exact Icc_subset_Icc_left hD.le))
    have h0D : (∫ r in (0 : ℝ)..D, riemannPDeriv D c₀ w₀'' w₁' r) =
        (1 / 2) * ((w₁ D - w₁ 0) + (w₀' D - w₀' 0)) := by
      have hAe : ∀ᵐ r ∂volume, r ∈ Ι (0 : ℝ) D →
          riemannPDeriv D c₀ w₀'' w₁' r = (1 / 2) * (w₁' r + w₀'' r) := by
        filter_upwards [volume.ae_ne D] with r hrNe hr
        rw [uIoc_of_le hD.le] at hr
        have hrD : r < D := lt_of_le_of_ne hr.2 hrNe
        rw [riemannPDeriv_of_lt hr.1.le (hrD.trans (by linarith)), riemannBaseDeriv]
        simp only [hrD, ↓reduceIte]
      rw [intervalIntegral.integral_congr_ae hAe, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_add hw₁'Int hw₀''Int,
        ← hw₁_ftc D (right_mem_Icc.mpr hD.le), ← hw₀_ftc D (right_mem_Icc.mpr hD.le)]
    have hD2D : (∫ r in D..(2 * D), riemannPDeriv D c₀ w₀'' w₁' r) =
        (1 / 2) * ((w₁ D - w₁ 0) - (w₀' D - w₀' 0)) := by
      have hAe : ∀ᵐ r ∂volume, r ∈ Ι D (2 * D) →
          riemannPDeriv D c₀ w₀'' w₁' r = (1 / 2) * (w₁' (2 * D - r) - w₀'' (2 * D - r)) := by
        filter_upwards [volume.ae_ne (2 * D)] with r hrNe hr
        rw [uIoc_of_le (by linarith : D ≤ 2 * D)] at hr
        have hr2 : r < 2 * D := lt_of_le_of_ne hr.2 hrNe
        rw [riemannPDeriv_of_lt (hD.le.trans hr.1.le) hr2, riemannBaseDeriv]
        simp only [not_lt.mpr hr.1.le, ↓reduceIte]
      have hcomp := intervalIntegral.integral_comp_sub_left
        (f := fun y ↦ (1 / 2) * (w₁' y - w₀'' y)) (a := D) (b := 2 * D) (2 * D)
      rw [sub_self, show 2 * D - D = D by ring] at hcomp
      rw [intervalIntegral.integral_congr_ae hAe]
      change (∫ r in D..(2 * D), (1 / 2) * (w₁' (2 * D - r) - w₀'' (2 * D - r))) = _
      rw [hcomp, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_sub hw₁'Int hw₀''Int,
        ← hw₁_ftc D (right_mem_Icc.mpr hD.le), ← hw₀_ftc D (right_mem_Icc.mpr hD.le)]
    have hP2D : riemannP D c₀ w₀' w₁ (2 * D) = riemannMu c₀ * riemannP D c₀ w₀' w₁ 0 := by
      have h := riemannP_shift_twoD (c₀ := c₀) hD w₀' w₁ (τ := 0) le_rfl; rwa [zero_add] at h
    have hPZero : riemannP D c₀ w₀' w₁ 0 = (1 / 2) * (w₁ 0 + w₀' 0) := by
      rw [riemannP_of_lt le_rfl (by linarith), riemannBase_apply]; simp only [hD, ↓reduceIte]
    rw [← hSplit, h0D, hD2D, hP2D, hPZero]; linarith [hw₁D, hw₂DMatch]
  have hk_step : ∀ k : ℕ, ∀ s : ℝ, 0 ≤ s → s < 2 * D →
      riemannP D c₀ w₀' w₁ (s + (k : ℝ) * (2 * D)) - riemannP D c₀ w₀' w₁ 0 =
        ∫ r in (0 : ℝ)..(s + (k : ℝ) * (2 * D)), riemannPDeriv D c₀ w₀'' w₁' r := by
    intro k; induction k with
    | zero =>
      intro s hs0 hs2; rw [Nat.cast_zero, zero_mul, add_zero]
      exact riemannP_sub_zero_eq_integral_twoD hD hc₀ hw₀_ftc hw₁_ftc hw₁D hw₀'' hw₁' hs0 hs2
    | succ k ih =>
      intro s hs0 hs2
      have hk0 : 0 ≤ s + (k : ℝ) * (2 * D) := by positivity
      have hBig : 0 ≤ s + ((k : ℝ) + 1) * (2 * D) := by positivity
      have hIntFull : IntervalIntegrable (riemannPDeriv D c₀ w₀'' w₁') volume 0
          (s + ((k : ℝ) + 1) * (2 * D)) :=
        intervalIntegrable_of_memLp_Ioo hBig (riemannPDeriv_memLp_Ioo hD hw₀'' hw₁' 0 _ le_rfl)
      have hSplit1 := intervalIntegral.integral_add_adjacent_intervals
        (a := 0) (b := 2 * D) (c := s + (k : ℝ) * (2 * D) + 2 * D)
        (hIntFull.mono_set (by
          rw [uIcc_of_le hBig, uIcc_of_le (by linarith : (0 : ℝ) ≤ 2 * D)]
          exact Icc_subset_Icc_right (by linarith)))
        (hIntFull.mono_set (by
          rw [uIcc_of_le hBig, uIcc_of_le (by linarith : 2 * D ≤ s + (k : ℝ) * (2 * D) + 2 * D)]
          exact Icc_subset_Icc (by linarith) (by linarith)))
      have hComp := intervalIntegral.integral_comp_add_right
        (f := riemannPDeriv D c₀ w₀'' w₁') (a := 0) (b := s + (k : ℝ) * (2 * D)) (2 * D)
      rw [zero_add] at hComp
      have hIntShift : (∫ r in (0 : ℝ)..(s + (k : ℝ) * (2 * D)),
            riemannPDeriv D c₀ w₀'' w₁' (r + 2 * D)) =
          riemannMu c₀ * ∫ r in (0 : ℝ)..(s + (k : ℝ) * (2 * D)),
            riemannPDeriv D c₀ w₀'' w₁' r := by
        rw [← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr fun r hr ↦ ?_
        exact riemannPDeriv_shift_twoD hD w₀'' w₁' (uIcc_of_le hk0 ▸ hr).1
      have hPShift := riemannP_shift_twoD (c₀ := c₀) hD w₀' w₁ hk0
      have hEnd : s + ((↑(k + 1) : ℝ) * (2 * D)) = s + (k : ℝ) * (2 * D) + 2 * D := by
        push_cast; ring
      have hP2D : riemannP D c₀ w₀' w₁ (2 * D) = riemannMu c₀ * riemannP D c₀ w₀' w₁ 0 := by
        have h := riemannP_shift_twoD (c₀ := c₀) hD w₀' w₁ (τ := 0) le_rfl; rwa [zero_add] at h
      rw [hEnd, ← hSplit1, ← hComp, hIntShift, ← ih s hs0 hs2, ← hP0, hPShift, hP2D]; ring
  have hk_nn : 0 ≤ ⌊τ / (2 * D)⌋ := Int.floor_nonneg.mpr (div_nonneg hτ (by linarith))
  set k : ℕ := Int.toNat ⌊τ / (2 * D)⌋
  have hkEq : (k : ℝ) = (⌊τ / (2 * D)⌋ : ℝ) := by
    exact_mod_cast Int.toNat_of_nonneg hk_nn
  set s := τ - (k : ℝ) * (2 * D)
  have hs0 : 0 ≤ s := by
    dsimp only [s]; rw [hkEq]
    have := Int.floor_le (τ / (2 * D))
    exact sub_nonneg.mpr ((le_div_iff₀ (by linarith : (0 : ℝ) < 2 * D)).mp this)
  have hs2 : s < 2 * D := by
    dsimp only [s]; rw [hkEq, mul_comm]
    have := Int.lt_floor_add_one (τ / (2 * D))
    have := (div_lt_iff₀ (by linarith : (0 : ℝ) < 2 * D)).mp this; linarith
  have hτEq : s + (k : ℝ) * (2 * D) = τ := by dsimp only [s]; ring
  rw [← hτEq]; exact hk_step k s hs0 hs2

private lemma invWaveJ_sub_zero_eq_integral {D c₀ KBar Z₀ : ℝ} (hD : 0 < D) (hc₀ : 0 < c₀)
    (hc1 : c₀ ≠ 1) {w₀' w₁ w₀'' w₁' : ℝ → ℝ}
    (hw₀_ftc : ∀ x ∈ Icc (0 : ℝ) D, w₀' x - w₀' 0 = ∫ y in (0 : ℝ)..x, w₀'' y)
    (hw₁_ftc : ∀ x ∈ Icc (0 : ℝ) D, w₁ x - w₁ 0 = ∫ y in (0 : ℝ)..x, w₁' y)
    (hw₁D : w₁ D = 0)
    (hu0'_0 : w₁ 0 - w₀' 0 = (1 - c₀) * ((1 / (c₀ + 1)) * (w₁ 0 + w₀' 0)))
    (hw₀'' : MemLp w₀'' 2 (volume.restrict (Ioo (0 : ℝ) D)))
    (hw₁' : MemLp w₁' 2 (volume.restrict (Ioo (0 : ℝ) D)))
    {s : ℝ} (hs : -D ≤ s) :
    invWaveJ D c₀ KBar Z₀ w₀' w₁ s - invWaveJ D c₀ KBar Z₀ w₀' w₁ 0 =
      ∫ r in (0 : ℝ)..s, invWaveJDeriv D c₀ KBar Z₀ w₀'' w₁' r := by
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
  · have hP := riemannP_sub_zero_eq_integral hD hc₀ hw₀_ftc hw₁_ftc hw₁D hw₂DMatch hw₀'' hw₁' hs0
    have hPR : IntervalIntegrable (riemannPDeriv D c₀ w₀'' w₁') volume 0 s :=
      intervalIntegrable_of_memLp_Ioo hs0 (riemannPDeriv_memLp_Ioo hD hw₀'' hw₁' 0 s le_rfl)
    have hAe : ∀ᵐ r ∂volume, r ∈ Ι (0 : ℝ) s →
        invWaveJDeriv D c₀ KBar Z₀ w₀'' w₁' r =
          (2 / (c₀ + 1)) * riemannPDeriv D c₀ w₀'' w₁' r +
            lam ^ 2 * γ0 * Z₀ * Real.exp (-lam * r) := by
      filter_upwards with r hr
      rw [uIoc_of_le hs0] at hr
      dsimp only [invWaveJDeriv, lam, γ0]; simp only [hr.1.le, ↓reduceIte]
    rw [intervalIntegral.integral_congr_ae hAe,
      intervalIntegral.integral_add (hPR.const_mul _) hExpInt,
      intervalIntegral.integral_const_mul, ← hP, ← hExpFTC s, invWaveJ_nonneg hs0,
      invWaveJ_nonneg le_rfl]
    dsimp only [lam, γ0]; ring
  · have hw₀''Int := intervalIntegrable_of_memLp_Ioo hD.le hw₀''
    have hw₁'Int := intervalIntegrable_of_memLp_Ioo hD.le hw₁'
    have hSubI : uIcc 0 (-s) ⊆ uIcc 0 D := by
      rw [uIcc_of_le hD.le, uIcc_of_le (by linarith : 0 ≤ -s)]
      exact Icc_subset_Icc_right (by linarith)
    have hNegI : IntervalIntegrable (fun r ↦ -(w₁' (-r) - w₀'' (-r)) / (1 - c₀)) volume 0 s := by
      have h1 := ((hw₁'Int.sub hw₀''Int).mono_set hSubI).comp_sub_left 0
      simpa [zero_sub, div_eq_mul_inv, neg_div] using (h1.neg).mul_const (1 - c₀)⁻¹
    have hNegEq : (∫ r in (0 : ℝ)..s, -(w₁' (-r) - w₀'' (-r)) / (1 - c₀)) =
        ((w₁ (-s) - w₀' (-s)) - (w₁ 0 - w₀' 0)) / (1 - c₀) := by
      have h1 : (∫ r in (0 : ℝ)..s, -(w₁' (-r) - w₀'' (-r)) / (1 - c₀)) =
          (1 / (1 - c₀)) * ∫ r in (0 : ℝ)..s, -(w₁' (-r) - w₀'' (-r)) := by
        rw [← intervalIntegral.integral_const_mul]
        exact intervalIntegral.integral_congr fun r _ ↦ by ring
      have h2 := intervalIntegral.integral_comp_neg (f := fun y ↦ w₁' y - w₀'' y) (a := s) (b := 0)
      rw [neg_zero] at h2
      have h3 : (∫ r in (0 : ℝ)..s, -(w₁' (-r) - w₀'' (-r))) =
          ∫ y in (0 : ℝ)..(-s), (w₁' y - w₀'' y) := by
        rw [intervalIntegral.integral_neg, ← intervalIntegral.integral_symm 0 s]; exact h2
      have h4 : (∫ y in (0 : ℝ)..(-s), (w₁' y - w₀'' y)) =
          (w₁ (-s) - w₁ 0) - (w₀' (-s) - w₀' 0) := by
        rw [intervalIntegral.integral_sub (hw₁'Int.mono_set hSubI) (hw₀''Int.mono_set hSubI),
          ← hw₁_ftc (-s) ⟨by linarith, by linarith⟩,
          ← hw₀_ftc (-s) ⟨by linarith, by linarith⟩]
      rw [h1, h3, h4]; ring
    have hAe : ∀ᵐ r ∂volume, r ∈ Ι (0 : ℝ) s →
        invWaveJDeriv D c₀ KBar Z₀ w₀'' w₁' r =
          -(w₁' (-r) - w₀'' (-r)) / (1 - c₀) + lam ^ 2 * γ0 * Z₀ * Real.exp (-lam * r) := by
      filter_upwards [volume.ae_ne 0] with r hrNe hr
      rw [uIoc_of_ge hsNeg.le] at hr
      have hrNeg : r < 0 := lt_of_le_of_ne hr.2 hrNe
      dsimp only [invWaveJDeriv, lam, γ0]; simp only [not_le.mpr hrNeg, ↓reduceIte]
    have hMatch0 : (w₁ 0 - w₀' 0) / (1 - c₀) = (2 / (c₀ + 1)) * riemannP D c₀ w₀' w₁ 0 := by
      rw [riemannP_of_lt le_rfl (by linarith), riemannBase_apply]
      simp only [hD, ↓reduceIte, hu0'_0]; field_simp [h1c, h1pc]
    rw [intervalIntegral.integral_congr_ae hAe, intervalIntegral.integral_add hNegI hExpInt,
      hNegEq, ← hExpFTC s, invWaveJ_neg hsNeg, invWaveJ_nonneg le_rfl]
    dsimp only [lam, γ0] at hMatch0 ⊢
    rw [sub_div (w₁ (-s) - w₀' (-s)) (w₁ 0 - w₀' 0) (1 - c₀),
      sub_div (w₁ (-s)) (w₀' (-s)) (1 - c₀), hMatch0]; ring

/-! ### Local `L²` Shift Continuity Helper -/

private lemma continuousOn_toLp_shift_signed_reg {D : ℝ} (hD : 0 < D) {T : ℝ}
    (σ : ℝ) (hσ : σ = 1 ∨ σ = -1)
    {J : ℝ → ℝ} (hJ : MemLp J 2 (volume.restrict (Ioo (-D) (T + D + 1))))
    (hSlice : ∀ t ∈ Icc (0 : ℝ) T,
      MemLp (fun x ↦ J (t + σ * x)) 2 (volume.restrict (Ioo (0 : ℝ) D))) :
    ContinuousOn (fun t : ℝ ↦
      if ht : t ∈ Icc (0 : ℝ) T then (hSlice t ht).toLp (fun x ↦ J (t + σ * x)) else 0)
      (Icc 0 T) := by
  have hDom : ∀ t ∈ Icc (0 : ℝ) T, ∀ x ∈ Ioo (0 : ℝ) D, t + σ * x ∈ Icc (-D) (T + D + 1) := by
    intro t ht x hx
    rcases hσ with rfl | rfl <;> exact ⟨by linarith [ht.1, hx.1, hx.2],
      by linarith [ht.2, hx.1, hx.2, hD]⟩
  have hMp : ∀ t ∈ Icc (0 : ℝ) T, ∃ S : Set ℝ, S ⊆ Ioo (-D) (T + D + 1) ∧
      MeasurePreserving (fun x : ℝ ↦ t + σ * x)
        (volume.restrict (Ioo (0 : ℝ) D)) (volume.restrict S) := fun t ht ↦ by
    rcases hσ with rfl | rfl
    · refine ⟨Ioo t (t + D), fun s hs ↦ ⟨by linarith [ht.1, hs.1], by linarith [ht.2, hs.2]⟩, ?_⟩
      simpa [one_mul, add_zero] using
        measurePreserving_add_left_restrict (d := t) (a := 0) (b := D)
    · refine ⟨Ioo (t - D) t,
        fun s hs ↦ ⟨by linarith [ht.1, hs.1], by linarith [ht.2, hs.2, hD]⟩, ?_⟩
      simpa [neg_one_mul, sub_eq_add_neg, sub_sub_cancel, sub_self] using
        measurePreserving_sub_left_restrict (c := t) (a := t - D) (b := t)
  intro t₀ ht₀; rw [Metric.continuousWithinAt_iff]; intro ε hε
  have hε4 : ENNReal.ofReal (ε / 4) ≠ 0 := by
    simp [ENNReal.ofReal_eq_zero, not_le, div_pos hε (by norm_num : (0 : ℝ) < 4)]
  obtain ⟨g, hgNorm, hgMem⟩ :=
    hJ.exists_boundedContinuous_eLpNorm_sub_le (by decide : (2 : ℝ≥0∞) ≠ ⊤) hε4
  let Cvol : ℝ := volume.real (Ioo (0 : ℝ) D) ^ (2 : ℝ)⁻¹ + 1
  have hCvol : 0 < Cvol := by positivity
  have hUC := isCompact_Icc.uniformContinuousOn_of_continuous
    (g.continuous.continuousOn (s := Icc (-D) (T + D + 1)))
  rw [Metric.uniformContinuousOn_iff] at hUC
  obtain ⟨δ, hδpos, hδ⟩ := hUC (ε / (4 * Cvol)) (div_pos hε (by positivity))
  refine ⟨δ, hδpos, fun {t} ht hdist ↦ ?_⟩
  have hdt : |t - t₀| < δ := by simpa [Real.dist_eq] using hdist
  simp only [ht, ht₀, ↓reduceDIte, dist_eq_norm]
  have hgSliceMem : ∀ s ∈ Icc (0 : ℝ) T,
      MemLp (fun x ↦ g (s + σ * x)) 2 (volume.restrict (Ioo (0 : ℝ) D)) := fun s _ ↦
    memLp_of_continuousOn_bounded measurableSet_Ioo Ioo_subset_Icc_self
      (g.continuous.comp (continuous_const.add (continuous_const.mul continuous_id))).continuousOn
  have hBound_g : ‖(hgSliceMem t ht).toLp (fun x ↦ g (t + σ * x)) -
      (hgSliceMem t₀ ht₀).toLp (fun x ↦ g (t₀ + σ * x))‖ ≤ ε / 4 := by
    rw [← MemLp.toLp_sub (hgSliceMem t ht) (hgSliceMem t₀ ht₀)]
    have hAe : ∀ᵐ x ∂volume.restrict (Ioo (0 : ℝ) D),
        ‖((fun x ↦ g (t + σ * x)) - fun x ↦ g (t₀ + σ * x)) x‖ ≤ ε / (4 * Cvol) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
      have hdg := hδ _ (hDom t ht x hx) _ (hDom t₀ ht₀ x hx) <| by
        simpa [Real.dist_eq, add_sub_add_right_eq_sub] using hdt
      simpa [Real.dist_eq, Real.norm_eq_abs] using hdg.le
    have hLe := MemLp.norm_toLp_le_measureReal_rpow_mul (p := 2) (by norm_num)
      measure_Ioo_lt_top.ne ((hgSliceMem t ht).sub (hgSliceMem t₀ ht₀)) hAe
    simp only [ENNReal.toReal_ofNat] at hLe
    have hEqC : Cvol * (ε / (4 * Cvol)) = ε / 4 := by field_simp [hCvol.ne']
    exact hLe.trans ((mul_le_mul_of_nonneg_right (by dsimp [Cvol]; linarith)
      (by positivity)).trans_eq hEqC)
  have hTail : ∀ (s : ℝ) (hs : s ∈ Icc (0 : ℝ) T),
      ‖(hSlice s hs).toLp (fun x ↦ J (s + σ * x)) -
        (hgSliceMem s hs).toLp (fun x ↦ g (s + σ * x))‖ ≤ ε / 4 := fun s hs ↦ by
    obtain ⟨S, hSsub, hSmp⟩ := hMp s hs
    rw [← MemLp.toLp_sub (hSlice s hs) (hgSliceMem s hs), Lp.norm_toLp]
    have hSubAe := (hJ.aestronglyMeasurable.sub hgMem.aestronglyMeasurable).mono_measure
      (Measure.restrict_mono hSsub le_rfl)
    have hComp := eLpNorm_comp_measurePreserving (p := 2) (f := fun x ↦ s + σ * x)
      (g := fun y ↦ J y - g y) hSubAe hSmp
    have hMono := eLpNorm_mono_measure (p := 2) (fun y ↦ J y - g y)
      (@Measure.restrict_mono ℝ _ S (Ioo (-D) (T + D + 1)) hSsub volume volume le_rfl)
    have h1 : (eLpNorm (fun x ↦ J (s + σ * x) - g (s + σ * x)) 2
        (volume.restrict (Ioo (0 : ℝ) D))).toReal ≤ (ENNReal.ofReal (ε / 4)).toReal :=
      ENNReal.toReal_mono ENNReal.ofReal_ne_top (hComp ▸ hMono.trans hgNorm)
    rwa [ENNReal.toReal_ofReal (by positivity)] at h1
  have h1 := norm_sub_le_norm_sub_add_norm_sub ((hSlice t ht).toLp (fun x ↦ J (t + σ * x)))
    ((hgSliceMem t ht).toLp (fun x ↦ g (t + σ * x)))
    ((hSlice t₀ ht₀).toLp (fun x ↦ J (t₀ + σ * x)))
  have h2 := norm_sub_le_norm_sub_add_norm_sub
    ((hgSliceMem t ht).toLp (fun x ↦ g (t + σ * x)))
    ((hgSliceMem t₀ ht₀).toLp (fun x ↦ g (t₀ + σ * x)))
    ((hSlice t₀ ht₀).toLp (fun x ↦ J (t₀ + σ * x)))
  rw [norm_sub_rev ((hgSliceMem t₀ ht₀).toLp _) ((hSlice t₀ ht₀).toLp _)] at h2
  linarith [hTail t ht, hBound_g, hTail t₀ ht₀]

private lemma invWaveJDeriv_continuous_shift_Lp {D c₀ KBar Z₀ : ℝ} (hD : 0 < D) (hc1 : c₀ ≠ 1)
    {w₀'' w₁' : ℝ → ℝ} (hw₀'' : MemLp w₀'' 2 (volume.restrict (Ioo (0 : ℝ) D)))
    (hw₁' : MemLp w₁' 2 (volume.restrict (Ioo (0 : ℝ) D))) :
    ContinuousOn (fun t : ℝ ↦
        (invWaveJDeriv_slice_memLp_Ioo (Z₀ := Z₀) (KBar := KBar) hD hc1 hw₀'' hw₁'
          (le_max_right t 0)).1.toLp
          (fun x ↦ invWaveJDeriv D c₀ KBar Z₀ w₀'' w₁' (max t 0 + x))) (Ici 0) ∧
    ContinuousOn (fun t : ℝ ↦
        (invWaveJDeriv_slice_memLp_Ioo (Z₀ := Z₀) (KBar := KBar) hD hc1 hw₀'' hw₁'
          (le_max_right t 0)).2.toLp
          (fun x ↦ invWaveJDeriv D c₀ KBar Z₀ w₀'' w₁' (max t 0 - x))) (Ici 0) := by
  let J' := invWaveJDeriv D c₀ KBar Z₀ w₀'' w₁'
  have hAux : ∀ {T : ℝ}, 0 < T →
      ContinuousOn (fun t : ℝ ↦
        (invWaveJDeriv_slice_memLp_Ioo hD hc1 hw₀'' hw₁' (le_max_right t 0)).1.toLp
          (fun x ↦ J' (max t 0 + x))) (Iio T ∩ Ici 0) ∧
      ContinuousOn (fun t : ℝ ↦
        (invWaveJDeriv_slice_memLp_Ioo hD hc1 hw₀'' hw₁' (le_max_right t 0)).2.toLp
          (fun x ↦ J' (max t 0 - x))) (Iio T ∩ Ici 0) := fun {T} _ ↦ by
    have hJbig := invWaveJDeriv_memLp_Ioo (Z₀ := Z₀) (KBar := KBar) hD hc1 hw₀'' hw₁' (T + D + 1)
    let hSP : ∀ t ∈ Icc (0 : ℝ) T, MemLp (fun x ↦ J' (t + 1 * x)) 2
        (volume.restrict (Ioo (0 : ℝ) D)) :=
      fun t ht ↦ by simpa [one_mul] using
        (invWaveJDeriv_slice_memLp_Ioo (Z₀ := Z₀) (KBar := KBar) hD hc1 hw₀'' hw₁' ht.1).1
    let hSM : ∀ t ∈ Icc (0 : ℝ) T, MemLp (fun x ↦ J' (t + (-1) * x)) 2
        (volume.restrict (Ioo (0 : ℝ) D)) :=
      fun t ht ↦ by simpa [neg_one_mul, sub_eq_add_neg] using
        (invWaveJDeriv_slice_memLp_Ioo (Z₀ := Z₀) (KBar := KBar) hD hc1 hw₀'' hw₁' ht.1).2
    have hSub : Iio T ∩ Ici 0 ⊆ Icc 0 T := fun t ht ↦ ⟨ht.2, ht.1.le⟩
    refine ⟨((continuousOn_toLp_shift_signed_reg hD 1 (Or.inl rfl) hJbig hSP).mono hSub).congr
        fun t ht ↦ ?_,
      ((continuousOn_toLp_shift_signed_reg hD (-1) (Or.inr rfl) hJbig hSM).mono hSub).congr
        fun t ht ↦ ?_⟩
    · have htIcc : t ∈ Icc (0 : ℝ) T := ⟨ht.2, ht.1.le⟩
      simp only [htIcc, ↓reduceDIte]; refine Lp.ext ?_
      filter_upwards [(hSP t htIcc).coeFn_toLp,
        (invWaveJDeriv_slice_memLp_Ioo (Z₀ := Z₀) (KBar := KBar) hD hc1 hw₀'' hw₁'
          (le_max_right t 0)).1.coeFn_toLp] with x h1 h2
      rw [h1, h2, one_mul, max_eq_left ht.2]
    · have htIcc : t ∈ Icc (0 : ℝ) T := ⟨ht.2, ht.1.le⟩
      simp only [htIcc, ↓reduceDIte]; refine Lp.ext ?_
      filter_upwards [(hSM t htIcc).coeFn_toLp,
        (invWaveJDeriv_slice_memLp_Ioo (Z₀ := Z₀) (KBar := KBar) hD hc1 hw₀'' hw₁'
          (le_max_right t 0)).2.coeFn_toLp] with x h1 h2
      rw [h1, h2, neg_one_mul, ← sub_eq_add_neg, max_eq_left ht.2]
  exact ⟨fun t₀ (ht₀ : 0 ≤ t₀) ↦ ((hAux (T := t₀ + 1) (by linarith)).1 t₀
      ⟨lt_add_one t₀, ht₀⟩).mono_of_mem_nhdsWithin
      (inter_mem (nhdsWithin_le_nhds (Iio_mem_nhds (lt_add_one t₀))) self_mem_nhdsWithin),
    fun t₀ (ht₀ : 0 ≤ t₀) ↦ ((hAux (T := t₀ + 1) (by linarith)).2 t₀
      ⟨lt_add_one t₀, ht₀⟩).mono_of_mem_nhdsWithin
      (inter_mem (nhdsWithin_le_nhds (Iio_mem_nhds (lt_add_one t₀))) self_mem_nhdsWithin)⟩

/-! ### Strong $H^2 \times H^1$ Regularity for Lemma 2 -/

private lemma hasWeakLineDerivOn_intervalIntegral_signed_deriv {D c₀ KBar Z₀ : ℝ}
    (hD : 0 < D) (hc1 : c₀ ≠ 1) {w₀'' w₁' : ℝ → ℝ}
    (hw₀'' : MemLp w₀'' 2 (volume.restrict (Ioo (0 : ℝ) D)))
    (hw₁' : MemLp w₁' 2 (volume.restrict (Ioo (0 : ℝ) D)))
    (ε c : ℝ) (hε : ε = 1 ∨ ε = -1) {s : ℝ} (hs : 0 ≤ s) :
    let J' := invWaveJDeriv D c₀ KBar Z₀ w₀'' w₁'
    TauCeti.HasWeakLineDerivOn volume ⟨Ioo (0 : ℝ) D, isOpen_Ioo⟩
      (fun x ↦ c + (1 / 2) * ((∫ r in (0 : ℝ)..(s + x), J' r) +
        ε * ∫ r in (0 : ℝ)..(s - x), J' r))
      (fun x ↦ (1 / 2) * (J' (s + x) - ε * J' (s - x))) 1 := by
  intro J'
  have hD0 : -D ≤ 0 := neg_nonpos.mpr hD.le
  have h0s := invWaveJDeriv_intervalIntegrable (Z₀ := Z₀) (KBar := KBar) hD hc1 hw₀'' hw₁' 0 s
    hD0 (hD0.trans hs)
  have hSlice := invWaveJDeriv_slice_memLp_Ioo (Z₀ := Z₀) (KBar := KBar) hD hc1 hw₀'' hw₁' hs
  have hIooP : IntegrableOn (fun z ↦ (1 / 2 : ℝ) * J' (s + z)) (Ioo (0 : ℝ) D) volume :=
    (hSlice.1.const_mul (1 / 2)).integrable one_le_two
  have hIooM : IntegrableOn (fun z ↦ -(ε / 2 : ℝ) * J' (s - z)) (Ioo (0 : ℝ) D) volume :=
    (hSlice.2.const_mul (-(ε / 2))).integrable one_le_two
  have hW1 := (TauCeti.hasWeakLineDerivOn_const (μ := volume) (Ω := ⟨Ioo (0 : ℝ) D, isOpen_Ioo⟩)
    (v := (1 : ℝ)) (c + (1 / 2) * ∫ r in (0 : ℝ)..s, J' r)).add
    (TauCeti.hasWeakLineDerivOn_intervalIntegral_left hIooP)
  have hW2 := (TauCeti.hasWeakLineDerivOn_const (μ := volume) (Ω := ⟨Ioo (0 : ℝ) D, isOpen_Ioo⟩)
    (v := (1 : ℝ)) ((ε / 2) * ∫ r in (0 : ℝ)..s, J' r)).add
    (TauCeti.hasWeakLineDerivOn_intervalIntegral_left hIooM)
  have hEq1 : (fun x ↦ (c + (1 / 2) * ∫ r in (0 : ℝ)..s, J' r) +
        ∫ z in (0 : ℝ)..x, (1 / 2 : ℝ) * J' (s + z)) =ᵐ[volume.restrict (Ioo (0 : ℝ) D)]
      fun x ↦ c + (1 / 2) * ∫ r in (0 : ℝ)..(s + x), J' r := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    have hInt := invWaveJDeriv_intervalIntegrable (Z₀ := Z₀) (KBar := KBar) hD hc1 hw₀'' hw₁'
      s (s + x) (by linarith) (by linarith [hx.1])
    have hS := intervalIntegral.integral_add_adjacent_intervals h0s hInt
    have hC := intervalIntegral.integral_comp_add_left (f := J') (a := (0 : ℝ)) (b := x) s
    rw [add_zero] at hC; rw [intervalIntegral.integral_const_mul]; linarith
  have hEq2 : (fun x ↦ (ε / 2) * (∫ r in (0 : ℝ)..s, J' r) +
        ∫ z in (0 : ℝ)..x, -(ε / 2 : ℝ) * J' (s - z)) =ᵐ[volume.restrict (Ioo (0 : ℝ) D)]
      fun x ↦ (ε / 2) * ∫ r in (0 : ℝ)..(s - x), J' r := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    have hInt := invWaveJDeriv_intervalIntegrable (Z₀ := Z₀) (KBar := KBar) hD hc1 hw₀'' hw₁'
      s (s - x) (by linarith) (by linarith [hx.2])
    have hS := intervalIntegral.integral_add_adjacent_intervals h0s hInt
    have hC := intervalIntegral.integral_comp_sub_left (f := J') (a := (0 : ℝ)) (b := x) s
    rw [sub_zero, intervalIntegral.integral_symm s (s - x)] at hC
    rw [intervalIntegral.integral_const_mul]
    calc
      (ε / 2) * (∫ r in (0 : ℝ)..s, J' r) + -(ε / 2) * ∫ z in (0 : ℝ)..x, J' (s - z)
          = (ε / 2) * ((∫ r in (0 : ℝ)..s, J' r) + ∫ r in s..(s - x), J' r) := by
            rw [hC]; ring
      _ = (ε / 2) * ∫ r in (0 : ℝ)..(s - x), J' r := by rw [hS]
  have hW := ((hW1.congr_ae hEq1).congr_ae_deriv (.of_forall fun _ ↦ zero_add _)).add
    ((hW2.congr_ae hEq2).congr_ae_deriv (.of_forall fun _ ↦ zero_add _))
  refine (hW.congr_ae (.of_forall fun _ ↦ by dsimp only [Pi.add_apply]; ring)).congr_ae_deriv
    (.of_forall fun x ↦ ?_)
  rcases hε with rfl | rfl <;> (simp only [Pi.add_apply]; ring)

private lemma riemannP_congr_ae_Ioo {D c₀ : ℝ} (hD : 0 < D) {w₀' w₁ w₀c' w₁c : ℝ → ℝ}
    (hw₀ : w₀' =ᵐ[volume.restrict (Ioo (0 : ℝ) D)] w₀c')
    (hw₁ : w₁ =ᵐ[volume.restrict (Ioo (0 : ℝ) D)] w₁c) (b : ℝ) :
    riemannP D c₀ w₀' w₁ =ᵐ[volume.restrict (Ioo (0 : ℝ) b)] riemannP D c₀ w₀c' w₁c := by
  have hBase : riemannBase D w₀' w₁ =ᵐ[volume.restrict (Ioo (0 : ℝ) (2 * D))]
      riemannBase D w₀c' w₁c := by
    have hL : riemannBase D w₀' w₁ =ᵐ[volume.restrict (Ioo (0 : ℝ) D)] riemannBase D w₀c' w₁c := by
      filter_upwards [ae_restrict_of_ae_restrict_of_subset le_rfl hw₀,
        ae_restrict_of_ae_restrict_of_subset le_rfl hw₁,
        ae_restrict_mem measurableSet_Ioo] with τ h0 h1 hτ
      simp only [riemannBase_apply, hτ.2, ↓reduceIte, h0, h1]
    have hR : riemannBase D w₀' w₁ =ᵐ[volume.restrict (Ioo D (2 * D))]
        riemannBase D w₀c' w₁c := by
      have hmp : MeasurePreserving (fun τ : ℝ ↦ 2 * D - τ)
          (volume.restrict (Ioo D (2 * D))) (volume.restrict (Ioo 0 D)) := by
        simpa [sub_self, show 2 * D - D = D by ring] using
          measurePreserving_sub_left_restrict (c := 2 * D) (a := 0) (b := D)
      have h0R := hmp.quasiMeasurePreserving.ae_eq_comp hw₀
      have h1R := hmp.quasiMeasurePreserving.ae_eq_comp hw₁
      filter_upwards [h0R, h1R, ae_restrict_mem measurableSet_Ioo] with τ h0 h1 hτ
      simp only [riemannBase_apply, not_lt.mpr hτ.1.le, ↓reduceIte]
      change w₀' (2 * D - τ) = w₀c' (2 * D - τ) at h0
      change w₁ (2 * D - τ) = w₁c (2 * D - τ) at h1
      rw [h0, h1]
    have hC : riemannBase D w₀' w₁ =ᵐ[volume.restrict ({D} : Set ℝ)]
        riemannBase D w₀c' w₁c := by
      rw [EventuallyEq, ae_iff, Measure.restrict_eq_zero.mpr Real.volume_singleton]; simp
    have hEq := (ae_restrict_iff' measurableSet_Ioo).mpr <| by
      have h1 := (ae_restrict_iff' measurableSet_Ioo).mp hL
      have h2 := (ae_restrict_iff' measurableSet_Ioo).mp hR
      have h3 := (ae_restrict_iff' (measurableSet_singleton D)).mp hC
      filter_upwards [h1, h2, h3] with τ hL' hR' hC' hτ
      rcases lt_trichotomy τ D with h1' | rfl | h2'
      exacts [hL' ⟨hτ.1, h1'⟩, hC' rfl, hR' ⟨h2', hτ.2⟩]
    exact hEq
  have hStep : ∀ k : ℕ, riemannP D c₀ w₀' w₁ =ᵐ[volume.restrict
      (Ioo (0 : ℝ) (((k : ℝ) + 1) * (2 * D)))] riemannP D c₀ w₀c' w₁c := by
    intro k; induction k with
    | zero =>
      rw [Nat.cast_zero, zero_add, one_mul]
      filter_upwards [hBase, ae_restrict_mem measurableSet_Ioo] with τ hB hτ
      rw [riemannP_of_lt hτ.1.le hτ.2, riemannP_of_lt hτ.1.le hτ.2, hB]
    | succ k ih =>
      set c := ((k : ℝ) + 1) * (2 * D)
      have hkN : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      have hmp : MeasurePreserving (fun τ : ℝ ↦ τ - 2 * D)
          (volume.restrict (Ioo c (c + 2 * D))) (volume.restrict (Ioo (c - 2 * D) c)) := by
        simpa [sub_eq_add_neg] using
          measurePreserving_add_right_restrict (d := -(2 * D)) (a := c) (b := c + 2 * D)
      have hShift : riemannP D c₀ w₀' w₁ =ᵐ[volume.restrict (Ioo c (c + 2 * D))]
          riemannP D c₀ w₀c' w₁c := by
        have hSubIoo : Ioo (c - 2 * D) c ⊆ Ioo 0 c := Ioo_subset_Ioo_left
          (by dsimp only [c]; nlinarith [hD, hkN])
        have ihSub := ae_restrict_of_ae_restrict_of_subset hSubIoo ih
        filter_upwards [hmp.quasiMeasurePreserving.ae_eq_comp ihSub,
          ae_restrict_mem measurableSet_Ioo] with τ hτEq hτ
        have hτ0 : 0 ≤ τ - 2 * D := by nlinarith [hτ.1, hD, hkN]
        have hs1 := riemannP_shift_twoD (c₀ := c₀) hD w₀' w₁ hτ0
        have hs2 := riemannP_shift_twoD (c₀ := c₀) hD w₀c' w₁c hτ0
        rw [sub_add_cancel] at hs1 hs2
        change riemannP D c₀ w₀' w₁ (τ - 2 * D) = riemannP D c₀ w₀c' w₁c (τ - 2 * D) at hτEq
        rw [hs1, hs2, hτEq]
      have hC : riemannP D c₀ w₀' w₁ =ᵐ[volume.restrict ({c} : Set ℝ)]
          riemannP D c₀ w₀c' w₁c := by
        rw [EventuallyEq, ae_iff, Measure.restrict_eq_zero.mpr Real.volume_singleton]; simp
      have hEnd : ((↑(k + 1) : ℝ) + 1) * (2 * D) = c + 2 * D := by push_cast; ring
      rw [hEnd]
      refine (ae_restrict_iff' measurableSet_Ioo).mpr ?_
      have h1 := (ae_restrict_iff' measurableSet_Ioo).mp ih
      have h2 := (ae_restrict_iff' measurableSet_Ioo).mp hShift
      have h3 := (ae_restrict_iff' (measurableSet_singleton c)).mp hC
      filter_upwards [h1, h2, h3] with τ h1' h2' h3' hτ
      rcases lt_trichotomy τ c with hA | rfl | hB
      exacts [h1' ⟨hτ.1, hA⟩, h3' rfl, h2' ⟨hB, hτ.2⟩]
  obtain ⟨k, hk⟩ := exists_nat_gt (b / (2 * D))
  have hbLe : b ≤ ((k : ℝ) + 1) * (2 * D) := by
    have := (div_lt_iff₀ (by linarith : (0 : ℝ) < 2 * D)).mp hk; linarith
  exact ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo_right hbLe) (hStep k)

private lemma invWaveJ_congr_ae_Ioo {D c₀ KBar Z₀ : ℝ} (hD : 0 < D) {w₀' w₁ w₀c' w₁c : ℝ → ℝ}
    (hw₀ : w₀' =ᵐ[volume.restrict (Ioo (0 : ℝ) D)] w₀c')
    (hw₁ : w₁ =ᵐ[volume.restrict (Ioo (0 : ℝ) D)] w₁c) (b : ℝ) :
    invWaveJ D c₀ KBar Z₀ w₀' w₁ =ᵐ[volume.restrict (Ioo (-D) b)]
      invWaveJ D c₀ KBar Z₀ w₀c' w₁c := by
  have hmp : MeasurePreserving (fun s : ℝ ↦ -s)
      (volume.restrict (Ioo (-D) 0)) (volume.restrict (Ioo 0 D)) := by
    simpa [zero_sub, sub_zero] using
      measurePreserving_sub_left_restrict (c := 0) (a := 0) (b := D)
  have hNeg : invWaveJ D c₀ KBar Z₀ w₀' w₁ =ᵐ[volume.restrict (Ioo (-D) 0)]
      invWaveJ D c₀ KBar Z₀ w₀c' w₁c := by
    filter_upwards [hmp.quasiMeasurePreserving.ae_eq_comp hw₀,
      hmp.quasiMeasurePreserving.ae_eq_comp hw₁,
      ae_restrict_mem measurableSet_Ioo] with s h0 h1 hs
    rw [invWaveJ_neg hs.2, invWaveJ_neg hs.2]
    change w₀' (-s) = w₀c' (-s) at h0; change w₁ (-s) = w₁c (-s) at h1; rw [h0, h1]
  have hPos : invWaveJ D c₀ KBar Z₀ w₀' w₁ =ᵐ[volume.restrict (Ioo 0 (max b 0))]
      invWaveJ D c₀ KBar Z₀ w₀c' w₁c := by
    filter_upwards [riemannP_congr_ae_Ioo hD hw₀ hw₁ (max b 0),
      ae_restrict_mem measurableSet_Ioo] with s hP hs
    rw [invWaveJ_nonneg hs.1.le, invWaveJ_nonneg hs.1.le, hP]
  have hC : invWaveJ D c₀ KBar Z₀ w₀' w₁ =ᵐ[volume.restrict ({(0 : ℝ)} : Set ℝ)]
      invWaveJ D c₀ KBar Z₀ w₀c' w₁c := by
    rw [EventuallyEq, ae_iff, Measure.restrict_eq_zero.mpr Real.volume_singleton]; simp
  refine ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo_right (le_max_left b 0)) ?_
  refine (ae_restrict_iff' measurableSet_Ioo).mpr ?_
  have h1 := (ae_restrict_iff' measurableSet_Ioo).mp hNeg
  have h2 := (ae_restrict_iff' measurableSet_Ioo).mp hPos
  have h3 := (ae_restrict_iff' (measurableSet_singleton (0 : ℝ))).mp hC
  filter_upwards [h1, h2, h3] with s h1' h2' h3' hs
  rcases lt_trichotomy s 0 with hA | rfl | hB
  exacts [h1' ⟨hs.1, hA⟩, h3' rfl, h2' ⟨hB, hs.2⟩]

private lemma h2_sub_norm_le {D : ℝ} (a b : H2Ioo D) (x y : H1Ioo D)
    (hx : TauCeti.Wkp.lowerOrder 1 a = x) (hy : TauCeti.Wkp.lowerOrder 1 b = y) :
    ‖a - b‖ ≤ 2 * ‖x - y‖ +
      ‖TauCeti.Wkp.iteratedGradient 1 a - TauCeti.Wkp.iteratedGradient 1 b‖ := by
  have h1 := TauCeti.Wkp.norm_le_sumNormTwo (a - b)
  rw [TauCeti.Wkp.sumNormTwo_eq_sumNorm_add] at h1
  have hS := TauCeti.W1p.sumNorm_le_two_mul_norm (TauCeti.Wkp.lowerOrder 1 (a - b))
  have hLo : TauCeti.Wkp.lowerOrder 1 (a - b) = x - y := by
    rw [← hx, ← hy, ← TauCeti.Wkp.lowerOrderL_apply, map_sub,
      TauCeti.Wkp.lowerOrderL_apply, TauCeti.Wkp.lowerOrderL_apply]; rfl
  have hIg : TauCeti.Wkp.iteratedGradient 1 (a - b) =
      TauCeti.Wkp.iteratedGradient 1 a - TauCeti.Wkp.iteratedGradient 1 b := by
    rw [← TauCeti.Wkp.iteratedGradientL_apply, map_sub,
      TauCeti.Wkp.iteratedGradientL_apply, TauCeti.Wkp.iteratedGradientL_apply]
  rw [hLo] at h1 hS; rw [hIg] at h1; linarith

private lemma invWaveJ_continuousOn_Ici {D c₀ KBar Z₀ : ℝ} (hD : 0 < D) (hc₀ : 0 < c₀)
    (hc1 : c₀ ≠ 1) {w₀c' w₁c w₀'' w₁' : ℝ → ℝ}
    (hw₀c_ftc : ∀ x ∈ Icc (0 : ℝ) D, w₀c' x - w₀c' 0 = ∫ y in (0 : ℝ)..x, w₀'' y)
    (hw₁c_ftc : ∀ x ∈ Icc (0 : ℝ) D, w₁c x - w₁c 0 = ∫ y in (0 : ℝ)..x, w₁' y)
    (hw₁D : w₁c D = 0)
    (hu0'_0 : w₁c 0 - w₀c' 0 = (1 - c₀) * ((1 / (c₀ + 1)) * (w₁c 0 + w₀c' 0)))
    (hw₀''Mem : MemLp w₀'' 2 (volume.restrict (Ioo (0 : ℝ) D)))
    (hw₁'Mem : MemLp w₁' 2 (volume.restrict (Ioo (0 : ℝ) D))) :
    ContinuousOn (invWaveJ D c₀ KBar Z₀ w₀c' w₁c) (Ici (-D)) := by
  let Jc := invWaveJ D c₀ KBar Z₀ w₀c' w₁c
  let Jc' := invWaveJDeriv D c₀ KBar Z₀ w₀'' w₁'
  have hJ_ftc : ∀ {s : ℝ}, -D ≤ s → Jc s - Jc 0 = ∫ r in (0 : ℝ)..s, Jc' r := fun hs ↦
    invWaveJ_sub_zero_eq_integral hD hc₀ hc1 hw₀c_ftc hw₁c_ftc hw₁D hu0'_0 hw₀''Mem hw₁'Mem hs
  intro s (hs : -D ≤ s)
  have hC : ContinuousOn (fun r ↦ Jc 0 + ∫ τ in (0 : ℝ)..r, Jc' τ) (Icc (-D) (max s 0 + 1)) := by
    have h1 := intervalIntegral.continuousOn_primitive_interval' (a := (0 : ℝ))
      (invWaveJDeriv_intervalIntegrable (Z₀ := Z₀) (KBar := KBar) hD hc1 hw₀''Mem hw₁'Mem
        (-D) (max s 0 + 1) le_rfl (by linarith [le_max_right s 0]))
      (by
        rw [uIcc_of_le (by linarith [le_max_right s 0])]
        exact ⟨neg_nonpos.mpr hD.le, by linarith [le_max_right s 0]⟩)
    exact continuousOn_const.add
      (h1.mono (by rw [uIcc_of_le (by linarith [le_max_right s 0])]))
  have hEq : EqOn (fun r ↦ Jc 0 + ∫ τ in (0 : ℝ)..r, Jc' τ) Jc (Icc (-D) (max s 0 + 1)) :=
    fun r hr ↦ by dsimp only; linarith [hJ_ftc hr.1]
  exact ((hC.congr hEq.symm) s ⟨hs, by linarith [le_max_left s 0]⟩).mono_of_mem_nhdsWithin
    (mem_nhdsWithin.mpr ⟨Iio (max s 0 + 1), isOpen_Iio,
      show s < max s 0 + 1 by linarith [le_max_left s 0], fun r hr ↦ ⟨hr.2, hr.1.le⟩⟩)

private lemma exists_h2_h1_lift_of_invWaveJ {D c₀ KBar Z₀ : ℝ} (hD : 0 < D) (hc1 : c₀ ≠ 1)
    {w₀'' w₁' : ℝ → ℝ}
    (hw₀''Mem : MemLp w₀'' 2 (volume.restrict (Ioo (0 : ℝ) D)))
    (hw₁'Mem : MemLp w₁' 2 (volume.restrict (Ioo (0 : ℝ) D)))
    (Jc : ℝ → ℝ)
    (hJ_ftc : ∀ {s : ℝ}, -D ≤ s →
      Jc s - Jc 0 = ∫ r in (0 : ℝ)..s, invWaveJDeriv D c₀ KBar Z₀ w₀'' w₁' r)
    (hJcCont : ContinuousOn Jc (Ici (-D)))
    (u : ℝ → H1Ioo D) (v : ℝ → L2Ioo D)
    (huCont : ContinuousOn u (Ici 0)) (hvCont : ContinuousOn v (Ici 0))
    (hGradAe : ∀ t ≥ 0, (TauCeti.W1p.gradient (u t) : ℝ → ℝ) =ᵐ[volume.restrict (Ioo (0 : ℝ) D)]
      fun x ↦ (1 / 2 : ℝ) * (Jc (t + x) - Jc (t - x)))
    (hVAe : ∀ t ≥ 0, (v t : ℝ → ℝ) =ᵐ[volume.restrict (Ioo (0 : ℝ) D)]
      fun x ↦ (1 / 2 : ℝ) * (Jc (t + x) + Jc (t - x))) :
    ∃ (u₂ : ℝ → H2Ioo D) (v₁ : ℝ → H1Ioo D),
      (∀ t ≥ 0, TauCeti.Wkp.lowerOrder 1 (u₂ t) = u t) ∧
      (∀ t ≥ 0, TauCeti.W1p.value (v₁ t) = v t) ∧
      ContinuousOn u₂ (Ici 0) ∧ ContinuousOn v₁ (Ici 0) ∧
      (∀ t ≥ 0, ∀ (x : Icc (0 : ℝ) D),
        TauCeti.Wkp.derivIntervalRepresentativeL hD (u₂ t) x =
          (1 / 2) * (Jc (t + x.1) - Jc (t - x.1))) ∧
      (∀ t ≥ 0, ∀ (x : Icc (0 : ℝ) D),
        TauCeti.W1p.intervalRepresentativeL hD (v₁ t) x =
          (1 / 2) * (Jc (t + x.1) + Jc (t - x.1))) := by
  let Jc' : ℝ → ℝ := invWaveJDeriv D c₀ KBar Z₀ w₀'' w₁'
  let fp' : ℝ → L2Ioo D := fun t ↦
    (invWaveJDeriv_slice_memLp_Ioo (Z₀ := Z₀) (KBar := KBar) hD hc1 hw₀''Mem hw₁'Mem
      (le_max_right t 0)).1.toLp (fun x ↦ Jc' (max t 0 + x))
  let fm' : ℝ → L2Ioo D := fun t ↦
    (invWaveJDeriv_slice_memLp_Ioo (Z₀ := Z₀) (KBar := KBar) hD hc1 hw₀''Mem hw₁'Mem
      (le_max_right t 0)).2.toLp (fun x ↦ Jc' (max t 0 - x))
  let u₂'' : ℝ → L2Ioo D := fun t ↦ (1 / 2 : ℝ) • (fp' t + fm' t)
  let v₁' : ℝ → L2Ioo D := fun t ↦ (1 / 2 : ℝ) • (fp' t - fm' t)
  have hu₂''Ae : ∀ t ≥ 0, (u₂'' t : ℝ → ℝ) =ᵐ[volume.restrict (Ioo (0 : ℝ) D)]
      fun x ↦ (1 / 2 : ℝ) * (Jc' (t + x) + Jc' (t - x)) := fun t ht ↦ by
    filter_upwards [Lp.coeFn_smul (1 / 2 : ℝ) (fp' t + fm' t), Lp.coeFn_add (fp' t) (fm' t),
      (invWaveJDeriv_slice_memLp_Ioo (Z₀ := Z₀) (KBar := KBar) hD hc1 hw₀''Mem hw₁'Mem
        (le_max_right t 0)).1.coeFn_toLp,
      (invWaveJDeriv_slice_memLp_Ioo (Z₀ := Z₀) (KBar := KBar) hD hc1 hw₀''Mem hw₁'Mem
        (le_max_right t 0)).2.coeFn_toLp] with x h1 h2 h3 h4
    rw [h1, Pi.smul_apply, smul_eq_mul, h2, Pi.add_apply, h3, h4, max_eq_left ht]
  have hv₁'Ae : ∀ t ≥ 0, (v₁' t : ℝ → ℝ) =ᵐ[volume.restrict (Ioo (0 : ℝ) D)]
      fun x ↦ (1 / 2 : ℝ) * (Jc' (t + x) - Jc' (t - x)) := fun t ht ↦ by
    filter_upwards [Lp.coeFn_smul (1 / 2 : ℝ) (fp' t - fm' t), Lp.coeFn_sub (fp' t) (fm' t),
      (invWaveJDeriv_slice_memLp_Ioo (Z₀ := Z₀) (KBar := KBar) hD hc1 hw₀''Mem hw₁'Mem
        (le_max_right t 0)).1.coeFn_toLp,
      (invWaveJDeriv_slice_memLp_Ioo (Z₀ := Z₀) (KBar := KBar) hD hc1 hw₀''Mem hw₁'Mem
        (le_max_right t 0)).2.coeFn_toLp] with x h1 h2 h3 h4
    rw [h1, Pi.smul_apply, smul_eq_mul, h2, Pi.sub_apply, h3, h4, max_eq_left ht]
  have hUxCont : ∀ t ≥ 0, ContinuousOn (fun x ↦ (1 / 2 : ℝ) * (Jc (t + x) - Jc (t - x)))
      (Icc 0 D) := fun t ht ↦ by
    have hA : ContinuousOn (fun x : ℝ ↦ t + x) (Icc 0 D) := by fun_prop
    have hS : ContinuousOn (fun x : ℝ ↦ t - x) (Icc 0 D) := by fun_prop
    exact ((hJcCont.comp hA fun x hx ↦ show -D ≤ t + x by linarith [ht, hx.1, hD]).sub
      (hJcCont.comp hS fun x hx ↦ show -D ≤ t - x by linarith [ht, hx.2])).const_mul (1 / 2)
  have hVCont : ∀ t ≥ 0, ContinuousOn (fun x ↦ (1 / 2 : ℝ) * (Jc (t + x) + Jc (t - x)))
      (Icc 0 D) := fun t ht ↦ by
    have hA : ContinuousOn (fun x : ℝ ↦ t + x) (Icc 0 D) := by fun_prop
    have hS : ContinuousOn (fun x : ℝ ↦ t - x) (Icc 0 D) := by fun_prop
    exact ((hJcCont.comp hA fun x hx ↦ show -D ≤ t + x by linarith [ht, hx.1, hD]).add
      (hJcCont.comp hS fun x hx ↦ show -D ≤ t - x by linarith [ht, hx.2])).const_mul (1 / 2)
  have hWeakUx : ∀ t ≥ 0, TauCeti.HasWeakLineDerivOn volume ⟨Ioo (0 : ℝ) D, isOpen_Ioo⟩
      (fun x ↦ (1 / 2 : ℝ) * (Jc (t + x) - Jc (t - x)))
      (fun x ↦ (1 / 2 : ℝ) * (Jc' (t + x) + Jc' (t - x))) 1 := fun t ht ↦ by
    have hW := hasWeakLineDerivOn_intervalIntegral_signed_deriv (Z₀ := Z₀) (KBar := KBar) hD hc1
      hw₀''Mem hw₁'Mem (-1) 0 (Or.inr rfl) ht
    refine (hW.congr_ae ((ae_restrict_mem measurableSet_Ioo).mono fun x hx ↦ ?_)).congr_ae_deriv
      (.of_forall fun x ↦ ?_)
    · have h1 := hJ_ftc (by linarith [ht, hx.1, hD] : -D ≤ t + x)
      have h2 := hJ_ftc (by linarith [ht, hx.2] : -D ≤ t - x)
      dsimp only; rw [← h1, ← h2]; ring
    · dsimp only; ring
  have hWeakV : ∀ t ≥ 0, TauCeti.HasWeakLineDerivOn volume ⟨Ioo (0 : ℝ) D, isOpen_Ioo⟩
      (fun x ↦ (1 / 2 : ℝ) * (Jc (t + x) + Jc (t - x)))
      (fun x ↦ (1 / 2 : ℝ) * (Jc' (t + x) - Jc' (t - x))) 1 := fun t ht ↦ by
    have hW := hasWeakLineDerivOn_intervalIntegral_signed_deriv (Z₀ := Z₀) (KBar := KBar) hD hc1
      hw₀''Mem hw₁'Mem 1 (Jc 0) (Or.inl rfl) ht
    refine (hW.congr_ae ((ae_restrict_mem measurableSet_Ioo).mono fun x hx ↦ ?_)).congr_ae_deriv
      (.of_forall fun x ↦ ?_)
    · have h1 := hJ_ftc (by linarith [ht, hx.1, hD] : -D ≤ t + x)
      have h2 := hJ_ftc (by linarith [ht, hx.2] : -D ≤ t - x)
      dsimp only; rw [← h1, ← h2]; ring
    · dsimp only; ring
  let smulOne : ℝ →L[ℝ] (ℝ →L[ℝ] ℝ) := ContinuousLinearMap.smulRightL ℝ ℝ ℝ (1 : ℝ →L[ℝ] ℝ)
  have hu₂Data : ∀ t : ℝ, ∃ w : H2Ioo D, ∀ (_ : 0 ≤ t), TauCeti.Wkp.lowerOrder 1 w = u t ∧
      TauCeti.Wkp.iteratedGradient 1 w =
        smulOne.compLpL 2 (volume.restrict (Ioo (0 : ℝ) D)) (u₂'' t) := by
    intro t
    by_cases ht : 0 ≤ t
    · have hwU1' : TauCeti.HasWeakLineDerivOn volume ⟨Ioo (0 : ℝ) D, isOpen_Ioo⟩
          (TauCeti.W1p.value (u t)) (TauCeti.W1p.gradient (u t)) 1 := by
        simpa using (TauCeti.W1p.hasWeakFDerivOn (u t)).hasWeakLineDerivOn (1 : ℝ)
      obtain ⟨w, hw0, _, hw2⟩ := TauCeti.Wkp.exists_two_of_hasWeakLineDerivOn
        (Lp.memLp (TauCeti.W1p.value (u t)))
        (memLp_of_continuousOn_bounded measurableSet_Ioo Ioo_subset_Icc_self (hUxCont t ht))
        (Lp.memLp (u₂'' t)) (hwU1'.congr_ae_deriv (hGradAe t ht))
        ((hWeakUx t ht).congr_ae_deriv (hu₂''Ae t ht).symm)
      refine ⟨w, fun _ ↦ ⟨?_, ?_⟩⟩
      · apply TauCeti.W1p.ext_value; apply Lp.ext; rw [TauCeti.Wkp.value_lowerOrder_one]; exact hw0
      · apply Lp.ext
        filter_upwards [smulOne.coeFn_compLpL (μ := volume.restrict (Ioo (0 : ℝ) D)) (p := 2)
            (u₂'' t), hw2] with x hx1 hx2
        apply ContinuousLinearMap.ext fun r ↦ ?_
        have h1 : TauCeti.Wkp.iteratedGradient 1 w x r =
            r * TauCeti.Wkp.iteratedGradient 1 w x 1 := by
          simpa only [smul_eq_mul, mul_one] using map_smul (TauCeti.Wkp.iteratedGradient 1 w x) r 1
        rw [h1, hx2, hx1]; rfl
    · exact ⟨0, fun h ↦ absurd h ht⟩
  have hv₁Data : ∀ t : ℝ, ∃ w : H1Ioo D, ∀ (_ : 0 ≤ t),
      TauCeti.W1p.value w = v t ∧ TauCeti.W1p.gradient w = v₁' t := by
    intro t
    by_cases ht : 0 ≤ t
    · have hw : TauCeti.HasWeakLineDerivOn volume ⟨Ioo (0 : ℝ) D, isOpen_Ioo⟩ (v t) (v₁' t) 1 :=
        ((hWeakV t ht).congr_ae (hVAe t ht).symm).congr_ae_deriv (hv₁'Ae t ht).symm
      refine ⟨TauCeti.W1p.mk (v t) (v₁' t) ?_,
        fun _ ↦ ⟨TauCeti.W1p.value_mk _ _ _, TauCeti.W1p.gradient_mk _ _ _⟩⟩
      refine TauCeti.hasWeakFDerivOn_iff.2 fun dir ↦ ?_
      have hsm := hw.smul_direction dir
      simp only [smul_eq_mul, mul_one] at hsm
      refine hsm.congr_ae_deriv (.of_forall fun x ↦ ?_)
      simp only [Pi.smul_apply, smul_eq_mul, innerSL_apply_apply, RCLike.inner_apply, conj_trivial]
    · exact ⟨0, fun h ↦ absurd h ht⟩
  obtain ⟨u₂, hu₂Spec⟩ : ∃ u₂ : ℝ → H2Ioo D, ∀ (t : ℝ) (_ : 0 ≤ t),
      TauCeti.Wkp.lowerOrder 1 (u₂ t) = u t ∧
      TauCeti.Wkp.iteratedGradient 1 (u₂ t) =
        smulOne.compLpL 2 (volume.restrict (Ioo (0 : ℝ) D)) (u₂'' t) :=
    ⟨fun t ↦ Classical.choose (hu₂Data t), fun t ht ↦ Classical.choose_spec (hu₂Data t) ht⟩
  obtain ⟨v₁, hv₁Spec⟩ : ∃ v₁ : ℝ → H1Ioo D, ∀ (t : ℝ) (_ : 0 ≤ t),
      TauCeti.W1p.value (v₁ t) = v t ∧ TauCeti.W1p.gradient (v₁ t) = v₁' t :=
    ⟨fun t ↦ Classical.choose (hv₁Data t), fun t ht ↦ Classical.choose_spec (hv₁Data t) ht⟩
  have hu₂Lo : ∀ t ≥ 0, TauCeti.Wkp.lowerOrder 1 (u₂ t) = u t := fun t ht ↦ (hu₂Spec t ht).1
  have hv₁Val : ∀ t ≥ 0, TauCeti.W1p.value (v₁ t) = v t := fun t ht ↦ (hv₁Spec t ht).1
  have hShift' := invWaveJDeriv_continuous_shift_Lp (Z₀ := Z₀) (KBar := KBar) hD hc1
    hw₀''Mem hw₁'Mem
  have hu₂''Cont : ContinuousOn u₂'' (Ici 0) :=
    ((hShift'.1.add hShift'.2).const_smul (1 / 2 : ℝ)).congr fun _ _ ↦ rfl
  have hv₁'Cont : ContinuousOn v₁' (Ici 0) :=
    ((hShift'.1.sub hShift'.2).const_smul (1 / 2 : ℝ)).congr fun _ _ ↦ rfl
  have hCont_uxx : ContinuousOn (fun t ↦ TauCeti.Wkp.iteratedGradient 1 (u₂ t)) (Ici 0) :=
    ((ContinuousLinearMap.continuous
        (smulOne.compLpL 2 (volume.restrict (Ioo (0 : ℝ) D)))).comp_continuousOn
      hu₂''Cont).congr fun t ht ↦ (hu₂Spec t ht).2
  have hCont_vx : ContinuousOn (fun t ↦ TauCeti.W1p.gradient (v₁ t)) (Ici 0) :=
    hv₁'Cont.congr fun t ht ↦ (hv₁Spec t ht).2
  have hCont_u₂ : ContinuousOn u₂ (Ici 0) := fun t₀ (ht₀ : 0 ≤ t₀) ↦ by
    rw [ContinuousWithinAt, Metric.tendsto_nhdsWithin_nhds]
    intro ε hε
    obtain ⟨δ₁, hδ1, hd1⟩ := Metric.tendsto_nhdsWithin_nhds.mp (huCont t₀ ht₀) (ε / 4)
      (by positivity)
    obtain ⟨δ₂, hδ2, hd2⟩ := Metric.tendsto_nhdsWithin_nhds.mp (hCont_uxx t₀ ht₀) (ε / 2)
      (by positivity)
    refine ⟨min δ₁ δ₂, lt_min hδ1 hδ2, fun {t} ht hdist ↦ ?_⟩
    have hNorm := h2_sub_norm_le (u₂ t) (u₂ t₀) (u t) (u t₀) (hu₂Lo t ht) (hu₂Lo t₀ ht₀)
    have h1 := hd1 ht (hdist.trans_le (min_le_left _ _))
    have h2 := hd2 ht (hdist.trans_le (min_le_right _ _))
    rw [dist_eq_norm] at h1 h2 ⊢; linarith
  have hCont_v₁ : ContinuousOn v₁ (Ici 0) := fun t₀ (ht₀ : 0 ≤ t₀) ↦ by
    rw [ContinuousWithinAt, Metric.tendsto_nhdsWithin_nhds]
    intro ε hε
    obtain ⟨δ₁, hδ1, hd1⟩ := Metric.tendsto_nhdsWithin_nhds.mp (hvCont t₀ ht₀) (ε / 2)
      (by positivity)
    obtain ⟨δ₂, hδ2, hd2⟩ := Metric.tendsto_nhdsWithin_nhds.mp (hCont_vx t₀ ht₀) (ε / 2)
      (by positivity)
    refine ⟨min δ₁ δ₂, lt_min hδ1 hδ2, fun {t} ht hdist ↦ ?_⟩
    have hNorm : ‖v₁ t - v₁ t₀‖ ≤ ‖v t - v t₀‖ +
        ‖TauCeti.W1p.gradient (v₁ t) - TauCeti.W1p.gradient (v₁ t₀)‖ := by
      have h1 := TauCeti.W1p.norm_le_norm_value_add_norm_gradient (v₁ t - v₁ t₀)
      rw [← TauCeti.W1p.valueL_apply, map_sub, TauCeti.W1p.valueL_apply,
        TauCeti.W1p.valueL_apply, hv₁Val t ht, hv₁Val t₀ ht₀,
        ← TauCeti.W1p.gradientL_apply, map_sub, TauCeti.W1p.gradientL_apply,
        TauCeti.W1p.gradientL_apply] at h1
      exact h1
    have h1 := hd1 ht (hdist.trans_le (min_le_left _ _))
    have h2 := hd2 ht (hdist.trans_le (min_le_right _ _))
    rw [dist_eq_norm] at h1 h2 ⊢; linarith
  have hu₂Rep : ∀ t ≥ 0, ∀ (x : Icc (0 : ℝ) D),
      TauCeti.Wkp.derivIntervalRepresentativeL hD (u₂ t) x =
        (1 / 2) * (Jc (t + x.1) - Jc (t - x.1)) := fun t ht x ↦ by
    have hRep : TauCeti.Wkp.derivIntervalRepresentativeL hD (u₂ t) =
        ⟨fun z : Icc (0 : ℝ) D ↦ (1 / 2 : ℝ) * (Jc (t + z.1) - Jc (t - z.1)),
          (hUxCont t ht).comp_continuous continuous_subtype_val Subtype.prop⟩ := by
      rw [TauCeti.Wkp.derivIntervalRepresentativeL_def, TauCeti.W1p.intervalRepresentativeL_eq_iff,
        TauCeti.Wkp.value_derivW1pL, hu₂Lo t ht]
      filter_upwards [hGradAe t ht, ae_restrict_mem measurableSet_Ioo] with y hy hyI
      rw [hy]; simp [projIcc_of_mem hD.le (Ioo_subset_Icc_self hyI)]
    exact DFunLike.congr_fun hRep x
  have hv₁Rep : ∀ t ≥ 0, ∀ (x : Icc (0 : ℝ) D),
      TauCeti.W1p.intervalRepresentativeL hD (v₁ t) x =
        (1 / 2) * (Jc (t + x.1) + Jc (t - x.1)) := fun t ht x ↦ by
    have hRep : TauCeti.W1p.intervalRepresentativeL hD (v₁ t) =
        ⟨fun z : Icc (0 : ℝ) D ↦ (1 / 2 : ℝ) * (Jc (t + z.1) + Jc (t - z.1)),
          (hVCont t ht).comp_continuous continuous_subtype_val Subtype.prop⟩ := by
      rw [TauCeti.W1p.intervalRepresentativeL_eq_iff, hv₁Val t ht]
      filter_upwards [hVAe t ht, ae_restrict_mem measurableSet_Ioo] with y hy hyI
      rw [hy]; simp [projIcc_of_mem hD.le (Ioo_subset_Icc_self hyI)]
    exact DFunLike.congr_fun hRep x
  exact ⟨u₂, v₁, hu₂Lo, hv₁Val, hCont_u₂, hCont_v₁, hu₂Rep, hv₁Rep⟩

private lemma hasDerivWithinAt_dalembertU_rep {D c₀ KBar Z₀ u₀0 : ℝ} (hD : 0 < D)
    (w₀' w₁ Jc : ℝ → ℝ)
    (hJAe : ∀ b : ℝ, invWaveJ D c₀ KBar Z₀ w₀' w₁ =ᵐ[volume.restrict (Ioo (-D) b)] Jc)
    (hJcCont : ContinuousOn Jc (Ici (-D)))
    (u : ℝ → H1Ioo D) (v₁ : ℝ → H1Ioo D)
    (hu_rep : ∀ t ≥ 0, ∀ (x : Icc (0 : ℝ) D),
      TauCeti.W1p.intervalRepresentativeL hD (u t) x = dalembertU D c₀ KBar u₀0 Z₀ w₀' w₁ x.1 t)
    (hv₁_rep : ∀ t ≥ 0, ∀ (x : Icc (0 : ℝ) D),
      TauCeti.W1p.intervalRepresentativeL hD (v₁ t) x =
        (1 / 2) * (Jc (t + x.1) + Jc (t - x.1))) :
    ∀ (x : ℝ) (hx : x ∈ Icc (0 : ℝ) D) (t : ℝ), t ≥ 0 →
      HasDerivWithinAt (fun s ↦ TauCeti.W1p.intervalRepresentativeL hD (u s) ⟨x, hx⟩)
        (TauCeti.W1p.intervalRepresentativeL hD (v₁ t) ⟨x, hx⟩) (Ici 0) t := by
  intro x hx t ht
  let JcExt : ℝ → ℝ := fun r ↦ Jc (max r (-D))
  have hJcExtCont : Continuous JcExt :=
    hJcCont.comp_continuous (continuous_id.max continuous_const) fun _ ↦ le_max_right _ _
  have hIntEq : ∀ s' ≥ -D, (∫ r in (0 : ℝ)..s', invWaveJ D c₀ KBar Z₀ w₀' w₁ r) =
      ∫ r in (0 : ℝ)..s', JcExt r := fun s' hs' ↦ by
    have hJae' := hJAe (max s' 0 + 1)
    have hC1 : (∫ r in (0 : ℝ)..s', invWaveJ D c₀ KBar Z₀ w₀' w₁ r) =
        ∫ r in (0 : ℝ)..s', Jc r := by
      rcases le_or_gt 0 s' with h0 | h0
      · rw [intervalIntegral.integral_of_le h0, intervalIntegral.integral_of_le h0,
          integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
        exact integral_congr_ae (ae_restrict_of_ae_restrict_of_subset
          (Ioo_subset_Ioo (by linarith) (by linarith [le_max_left s' 0])) hJae')
      · rw [intervalIntegral.integral_of_ge h0.le, intervalIntegral.integral_of_ge h0.le,
          integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
        congr 1; exact integral_congr_ae (ae_restrict_of_ae_restrict_of_subset
          (Ioo_subset_Ioo hs' (by linarith [le_max_right s' 0])) hJae')
    rw [hC1]; refine intervalIntegral.integral_congr fun r hr ↦ ?_
    have hrD : -D ≤ r := by
      rcases le_or_gt 0 s' with h0 | h0
      · exact (neg_nonpos.mpr hD.le).trans (uIcc_of_le h0 ▸ hr).1
      · exact hs'.trans (uIcc_of_ge h0.le ▸ hr).1
    simp [JcExt, max_eq_left hrD]
  have hFnEq : EqOn (fun s ↦ TauCeti.W1p.intervalRepresentativeL hD (u s) ⟨x, hx⟩)
      (fun s ↦ u₀0 + (1 / 2) * ((∫ r in (0 : ℝ)..(s + x), JcExt r) +
        ∫ r in (0 : ℝ)..(s - x), JcExt r)) (Ici 0) := fun s (hs : 0 ≤ s) ↦ by
    dsimp only
    rw [hu_rep s hs ⟨x, hx⟩, dalembertU_apply, dalembertPhi_apply, dalembertPhi_apply,
      hIntEq (s + x) (by linarith [hs, hx.1, hD]), hIntEq (s - x) (by linarith [hs, hx.2])]
    ring
  have hdP : HasDerivAt (fun s ↦ ∫ r in (0 : ℝ)..(s + x), JcExt r) (JcExt (t + x)) t := by
    have hi := intervalIntegral.integral_hasDerivAt_right
      (hJcExtCont.intervalIntegrable 0 (t + x)) (hJcExtCont.stronglyMeasurableAtFilter _ _)
      hJcExtCont.continuousAt
    exact (hi.comp t ((hasDerivAt_id t).add_const x)).congr_deriv (mul_one _)
  have hdM : HasDerivAt (fun s ↦ ∫ r in (0 : ℝ)..(s - x), JcExt r) (JcExt (t - x)) t := by
    have hi := intervalIntegral.integral_hasDerivAt_right
      (hJcExtCont.intervalIntegrable 0 (t - x)) (hJcExtCont.stronglyMeasurableAtFilter _ _)
      hJcExtCont.continuousAt
    exact (hi.comp t ((hasDerivAt_id t).sub_const x)).congr_deriv (mul_one _)
  have hdTot : HasDerivWithinAt (fun s ↦ u₀0 + (1 / 2) * ((∫ r in (0 : ℝ)..(s + x), JcExt r) +
      ∫ r in (0 : ℝ)..(s - x), JcExt r)) ((1 / 2) * (JcExt (t + x) + JcExt (t - x)))
      (Ici 0) t :=
    (((hdP.add hdM).const_mul (1 / 2)).const_add u₀0).hasDerivWithinAt
  rw [hv₁_rep t ht ⟨x, hx⟩]
  have heqDeriv : (1 / 2) * (JcExt (t + x) + JcExt (t - x)) =
      (1 / 2) * (Jc (t + x) + Jc (t - x)) := by
    dsimp only [JcExt]; rw [max_eq_left (by linarith [ht, hx.1, hD]),
      max_eq_left (by linarith [ht, hx.2])]
  exact (hdTot.congr_deriv heqDeriv).congr hFnEq (hFnEq ht)

/-- **Lemma 2 (`\label{Lema:2}`, line 513), $H^2(0, D) \times H^1(0, D)$ strong regularity**:
under `IsAdmissibleBacksteppingParams D c₀ KBar`, for any initial state
$(\vartheta_0, u_0, v_0) \in \mathbb{R} \times H^2(0, D) \times H^1(0, D)$ satisfying
`IsCompatibleH2InitialData D c₀ KBar hParams.1 ϑ₀ u₀ v₀`, the unique weak closed-loop solution
$(\vartheta, u, v)$ lifts to strongly continuous $H^2 \times H^1$ trajectories
$(u_2, v_1) \in C([0, \infty), H^2(0, D) \times H^1(0, D))$ with $u_2(0) = u_0$, $v_1(0) = v_0$,
homogeneous Neumann boundary trace $(u_2(t))_x(0) = 0$, first-order boundary compatibility for
all $t \ge 0$, and pointwise time differentiability $\partial_t u(x, t) = v(x, t)$. -/
theorem lemma2_h2_strong_regularity {D c₀ KBar : ℝ}
    (hParams : IsAdmissibleBacksteppingParams D c₀ KBar)
    {ϑ₀ : ℝ} {u₀ : H2Ioo D} {v₀ : H1Ioo D}
    (hCompat : IsCompatibleH2InitialData D c₀ KBar hParams.1 ϑ₀ u₀ v₀) :
    ∃ (ϑ : ℝ → ℝ) (u₂ : ℝ → H2Ioo D) (v₁ : ℝ → H1Ioo D),
      IsWeakClosedLoopErrorSolution D c₀ KBar hParams.1 ϑ
        (fun t ↦ TauCeti.Wkp.lowerOrder 1 (u₂ t)) (fun t ↦ TauCeti.W1p.value (v₁ t)) ∧
      ϑ 0 = ϑ₀ ∧ u₂ 0 = u₀ ∧ v₁ 0 = v₀ ∧
      ContinuousOn u₂ (Ici 0) ∧ ContinuousOn v₁ (Ici 0) ∧
      (∀ t ≥ 0, TauCeti.Wkp.derivIntervalRepresentativeL hParams.1 (u₂ t)
        ⟨0, left_mem_Icc.mpr hParams.1.le⟩ = 0) ∧
      (∀ t ≥ 0, TauCeti.W1p.intervalRepresentativeL hParams.1 (v₁ t)
          ⟨D, right_mem_Icc.mpr hParams.1.le⟩ =
        D * KBar ^ 2 * sobolevBacksteppingZ D c₀ (ϑ t)
            (TauCeti.Wkp.lowerOrder 1 (u₂ t)) (TauCeti.W1p.value (v₁ t)) -
          c₀ * TauCeti.Wkp.derivIntervalRepresentativeL hParams.1 (u₂ t)
            ⟨D, right_mem_Icc.mpr hParams.1.le⟩) ∧
      (∀ (x : ℝ) (hx : x ∈ Icc (0 : ℝ) D) (t : ℝ), t ≥ 0 →
        HasDerivWithinAt (fun s ↦ TauCeti.W1p.intervalRepresentativeL hParams.1
            (TauCeti.Wkp.lowerOrder 1 (u₂ s)) ⟨x, hx⟩)
          (TauCeti.W1p.intervalRepresentativeL hParams.1 (v₁ t) ⟨x, hx⟩) (Ici 0) t) := by
  have hParams' := hParams
  rcases hParams with ⟨hD, hc₀, hc1, hK, hDenom⟩
  rcases hCompat with ⟨hCompat1, hNeu0, hCompat2⟩
  set lam := -D * KBar
  set u₀1 : H1Ioo D := TauCeti.Wkp.lowerOrder 1 u₀
  set v₀0L : L2Ioo D := TauCeti.W1p.value v₀
  obtain ⟨ϑ, u, v, hSol, hϑ0, hu0, hv0, hZ_eq, _, hu_rep, hu_grad, hv_ae⟩ :=
    exists_dalembert_weakClosedLoopErrorSolution hParams' ϑ₀ u₀1 v₀0L hCompat1
  set Z₀ : ℝ := sobolevBacksteppingZ D c₀ ϑ₀ u₀1 v₀0L
  let u₀'_rep : ℝ → ℝ := fun x ↦
    TauCeti.Wkp.derivIntervalRepresentativeL hD u₀ (projIcc 0 D hD.le x)
  let v₀_rep : ℝ → ℝ := fun x ↦
    TauCeti.W1p.intervalRepresentativeL hD v₀ (projIcc 0 D hD.le x)
  let u₀'' : ℝ → ℝ := (TauCeti.W1p.gradient (TauCeti.Wkp.derivW1pL 0 D 2 u₀) : ℝ → ℝ)
  let v₀' : ℝ → ℝ := (TauCeti.W1p.gradient v₀ : ℝ → ℝ)
  let w₀c' : ℝ → ℝ := fun x ↦ u₀'_rep x - deriv (backsteppingGamma D c₀ KBar) x * Z₀ + c₀ * v₀_rep x
  let w₁c : ℝ → ℝ := fun x ↦ v₀_rep x + lam * backsteppingGamma D c₀ KBar x * Z₀ + c₀ * u₀'_rep x
  let w₀'' : ℝ → ℝ := fun x ↦ u₀'' x - lam ^ 2 * backsteppingGamma D c₀ KBar x * Z₀ + c₀ * v₀' x
  let w₁' : ℝ → ℝ := fun x ↦ v₀' x + lam * deriv (backsteppingGamma D c₀ KBar) x * Z₀ + c₀ * u₀'' x
  have hGamCont : Continuous (backsteppingGamma D c₀ KBar) := by
    rw [backsteppingGamma_def]; fun_prop
  have hGam'Cont : Continuous (deriv (backsteppingGamma D c₀ KBar)) :=
    continuous_iff_continuousAt.mpr fun x ↦
      (hasDerivAt_deriv_backsteppingGamma D c₀ KBar x).continuousAt
  have hu₀''Mem : MemLp u₀'' 2 (volume.restrict (Ioo (0 : ℝ) D)) :=
    Lp.memLp (TauCeti.W1p.gradient (TauCeti.Wkp.derivW1pL 0 D 2 u₀))
  have hv₀'Mem : MemLp v₀' 2 (volume.restrict (Ioo (0 : ℝ) D)) :=
    Lp.memLp (TauCeti.W1p.gradient v₀)
  have hw₀''Mem : MemLp w₀'' 2 (volume.restrict (Ioo (0 : ℝ) D)) :=
    (hu₀''Mem.sub (((memLp_of_continuousOn_bounded measurableSet_Ioo Ioo_subset_Icc_self
      (hGamCont.continuousOn (s := Icc 0 D))).const_mul (lam ^ 2)).mul_const Z₀)).add
      (hv₀'Mem.const_mul c₀)
  have hw₁'Mem : MemLp w₁' 2 (volume.restrict (Ioo (0 : ℝ) D)) :=
    (hv₀'Mem.add (((memLp_of_continuousOn_bounded measurableSet_Ioo Ioo_subset_Icc_self
      (hGam'Cont.continuousOn (s := Icc 0 D))).const_mul lam).mul_const Z₀)).add
      (hu₀''Mem.const_mul c₀)
  have hU' : ∀ x ∈ Icc (0 : ℝ) D, u₀'_rep x - u₀'_rep 0 = ∫ y in (0 : ℝ)..x, u₀'' y := by
    intro x hx
    have h1 := TauCeti.W1p.integral_gradient_eq_intervalRepresentativeL_sub hD
      (TauCeti.Wkp.derivW1pL 0 D 2 u₀) ⟨0, left_mem_Icc.mpr hD.le⟩ ⟨x, hx⟩
    dsimp only [u₀'_rep, u₀'']
    rw [TauCeti.Wkp.derivIntervalRepresentativeL_def,
      projIcc_of_mem hD.le (left_mem_Icc.mpr hD.le), projIcc_of_mem hD.le hx]
    exact h1.symm
  have hV : ∀ x ∈ Icc (0 : ℝ) D, v₀_rep x - v₀_rep 0 = ∫ y in (0 : ℝ)..x, v₀' y := by
    intro x hx
    have h1 := TauCeti.W1p.integral_gradient_eq_intervalRepresentativeL_sub hD v₀
      ⟨0, left_mem_Icc.mpr hD.le⟩ ⟨x, hx⟩
    dsimp only [v₀_rep, v₀']
    rw [projIcc_of_mem hD.le (left_mem_Icc.mpr hD.le), projIcc_of_mem hD.le hx]
    exact h1.symm
  have hw₀c_ftc : ∀ x ∈ Icc (0 : ℝ) D, w₀c' x - w₀c' 0 = ∫ y in (0 : ℝ)..x, w₀'' y := fun x hx ↦ by
    have hG' : deriv (backsteppingGamma D c₀ KBar) x * Z₀ -
        deriv (backsteppingGamma D c₀ KBar) 0 * Z₀ =
        ∫ y in (0 : ℝ)..x, lam ^ 2 * backsteppingGamma D c₀ KBar y * Z₀ := by
      have hd : ∀ y, HasDerivAt (fun z ↦ deriv (backsteppingGamma D c₀ KBar) z * Z₀)
          (lam ^ 2 * backsteppingGamma D c₀ KBar y * Z₀) y := fun y ↦
        ((hasDerivAt_deriv_backsteppingGamma D c₀ KBar y).mul_const Z₀).congr_deriv (by
          dsimp only [lam])
      exact (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ ↦ hd y)
        (((hGamCont.const_mul (lam ^ 2)).mul_const Z₀).intervalIntegrable 0 x)).symm
    have hIu : IntervalIntegrable u₀'' volume 0 x :=
      (intervalIntegrable_of_memLp_Ioo hD.le hu₀''Mem).mono_set
        (by rw [uIcc_of_le hD.le, uIcc_of_le hx.1]; exact Icc_subset_Icc_right hx.2)
    have hIv : IntervalIntegrable v₀' volume 0 x :=
      (intervalIntegrable_of_memLp_Ioo hD.le hv₀'Mem).mono_set
        (by rw [uIcc_of_le hD.le, uIcc_of_le hx.1]; exact Icc_subset_Icc_right hx.2)
    have hIg : IntervalIntegrable (fun y ↦ lam ^ 2 * backsteppingGamma D c₀ KBar y * Z₀)
        volume 0 x := ((hGamCont.const_mul (lam ^ 2)).mul_const Z₀).intervalIntegrable 0 x
    dsimp only [w₀c', w₀'']
    rw [intervalIntegral.integral_add (hIu.sub hIg) (hIv.const_mul c₀),
      intervalIntegral.integral_sub hIu hIg, intervalIntegral.integral_const_mul,
      ← hU' x hx, ← hV x hx, ← hG']
    ring
  have hw₁c_ftc : ∀ x ∈ Icc (0 : ℝ) D, w₁c x - w₁c 0 = ∫ y in (0 : ℝ)..x, w₁' y := fun x hx ↦ by
    have hG : lam * backsteppingGamma D c₀ KBar x * Z₀ -
        lam * backsteppingGamma D c₀ KBar 0 * Z₀ =
        ∫ y in (0 : ℝ)..x, lam * deriv (backsteppingGamma D c₀ KBar) y * Z₀ := by
      have hd : ∀ y, HasDerivAt (fun z ↦ lam * backsteppingGamma D c₀ KBar z * Z₀)
          (lam * deriv (backsteppingGamma D c₀ KBar) y * Z₀) y := fun y ↦
        (((hasDerivAt_backsteppingGamma D c₀ KBar y).congr_deriv
          (deriv_backsteppingGamma D c₀ KBar y).symm).const_mul lam |>.mul_const Z₀).congr_deriv
          (by ring)
      exact (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ ↦ hd y)
        (((hGam'Cont.const_mul lam).mul_const Z₀).intervalIntegrable 0 x)).symm
    have hIu : IntervalIntegrable u₀'' volume 0 x :=
      (intervalIntegrable_of_memLp_Ioo hD.le hu₀''Mem).mono_set
        (by rw [uIcc_of_le hD.le, uIcc_of_le hx.1]; exact Icc_subset_Icc_right hx.2)
    have hIv : IntervalIntegrable v₀' volume 0 x :=
      (intervalIntegrable_of_memLp_Ioo hD.le hv₀'Mem).mono_set
        (by rw [uIcc_of_le hD.le, uIcc_of_le hx.1]; exact Icc_subset_Icc_right hx.2)
    have hIg : IntervalIntegrable (fun y ↦ lam * deriv (backsteppingGamma D c₀ KBar) y * Z₀)
        volume 0 x := ((hGam'Cont.const_mul lam).mul_const Z₀).intervalIntegrable 0 x
    dsimp only [w₁c, w₁']
    rw [intervalIntegral.integral_add (hIv.add hIg) (hIu.const_mul c₀),
      intervalIntegral.integral_add hIv hIg, intervalIntegral.integral_const_mul,
      ← hU' x hx, ← hV x hx, ← hG]
    ring
  have hw₁D : w₁c D = 0 := by
    dsimp only [w₁c, v₀_rep, u₀'_rep, lam]
    rw [projIcc_of_mem hD.le (right_mem_Icc.mpr hD.le),
      backsteppingGamma_self (by simpa [lam] using hDenom), hCompat2]
    dsimp only [Z₀]; ring
  have hu0'_0 : w₁c 0 - w₀c' 0 = (1 - c₀) * ((1 / (c₀ + 1)) * (w₁c 0 + w₀c' 0)) := by
    have hG0 := (gamma_deriv_pm_lam_mul (D := D) (c₀ := c₀) (KBar := KBar) (x := 0) hc1).1
    have hG0' := (gamma_deriv_pm_lam_mul (D := D) (c₀ := c₀) (KBar := KBar) (x := 0) hc1).2
    rw [mul_zero, Real.exp_zero, mul_one] at hG0 hG0'
    have hGam0 : deriv (backsteppingGamma D c₀ KBar) 0 =
        -c₀ * lam * backsteppingGamma D c₀ KBar 0 := by dsimp only [lam] at *; linarith
    have hu0'_at0 : u₀'_rep 0 = 0 := by
      dsimp only [u₀'_rep]; rw [projIcc_of_mem hD.le (left_mem_Icc.mpr hD.le)]; exact hNeu0
    dsimp only [w₁c, w₀c']; rw [hu0'_at0, hGam0]
    have h1pc : c₀ + 1 ≠ 0 := by linarith
    field_simp [h1pc]; ring
  let w₀' := dalembertW0' D c₀ KBar Z₀ (TauCeti.W1p.gradient u₀1) v₀0L
  let w₁ := dalembertW1 D c₀ KBar Z₀ (TauCeti.W1p.gradient u₀1) v₀0L
  have hw₀Ae : w₀' =ᵐ[volume.restrict (Ioo (0 : ℝ) D)] w₀c' := by
    filter_upwards [TauCeti.Wkp.gradient_lowerOrder_ae_eq_derivIntervalRepresentativeL hD u₀,
      TauCeti.W1p.value_ae_eq_intervalRepresentativeL hD v₀] with y hy1 hy2
    dsimp only [w₀', w₀c', u₀'_rep, v₀_rep, u₀1, v₀0L]; rw [dalembertW0'_apply, hy1, hy2]
  have hw₁Ae : w₁ =ᵐ[volume.restrict (Ioo (0 : ℝ) D)] w₁c := by
    filter_upwards [TauCeti.Wkp.gradient_lowerOrder_ae_eq_derivIntervalRepresentativeL hD u₀,
      TauCeti.W1p.value_ae_eq_intervalRepresentativeL hD v₀] with y hy1 hy2
    dsimp only [w₁, w₁c, u₀'_rep, v₀_rep, u₀1, v₀0L, lam]; rw [dalembertW1_apply, hy1, hy2]
  let Jc : ℝ → ℝ := invWaveJ D c₀ KBar Z₀ w₀c' w₁c
  have hJ_ftc : ∀ {s : ℝ}, -D ≤ s →
      Jc s - Jc 0 = ∫ r in (0 : ℝ)..s, invWaveJDeriv D c₀ KBar Z₀ w₀'' w₁' r := fun hs ↦
    invWaveJ_sub_zero_eq_integral hD hc₀ hc1 hw₀c_ftc hw₁c_ftc hw₁D hu0'_0 hw₀''Mem hw₁'Mem hs
  have hJcCont : ContinuousOn Jc (Ici (-D)) :=
    invWaveJ_continuousOn_Ici hD hc₀ hc1 hw₀c_ftc hw₁c_ftc hw₁D hu0'_0 hw₀''Mem hw₁'Mem
  have hJAe : ∀ b : ℝ, invWaveJ D c₀ KBar Z₀ w₀' w₁ =ᵐ[volume.restrict (Ioo (-D) b)] Jc :=
    fun b ↦ invWaveJ_congr_ae_Ioo hD hw₀Ae hw₁Ae b
  have hSliceAe : ∀ t ≥ 0,
      ((fun x ↦ invWaveJ D c₀ KBar Z₀ w₀' w₁ (t + x)) =ᵐ[volume.restrict (Ioo (0 : ℝ) D)]
        fun x ↦ Jc (t + x)) ∧
      ((fun x ↦ invWaveJ D c₀ KBar Z₀ w₀' w₁ (t - x)) =ᵐ[volume.restrict (Ioo (0 : ℝ) D)]
        fun x ↦ Jc (t - x)) := fun t ht ↦ by
    have hBig := hJAe (t + D + 1)
    have hMp1 : MeasurePreserving (fun x : ℝ ↦ t + x) (volume.restrict (Ioo (0 : ℝ) D))
        (volume.restrict (Ioo t (t + D))) := by
      simpa [add_zero] using measurePreserving_add_left_restrict (d := t) (a := 0) (b := D)
    have hMp2 : MeasurePreserving (fun x : ℝ ↦ t - x) (volume.restrict (Ioo (0 : ℝ) D))
        (volume.restrict (Ioo (t - D) t)) := by
      simpa [sub_sub_cancel, sub_self] using
        measurePreserving_sub_left_restrict (c := t) (a := t - D) (b := t)
    exact ⟨hMp1.quasiMeasurePreserving.ae_eq_comp
        (ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo (by linarith) (by linarith)) hBig),
      hMp2.quasiMeasurePreserving.ae_eq_comp
        (ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo (by linarith) (by linarith)) hBig)⟩
  have hGradAe : ∀ t ≥ 0, (TauCeti.W1p.gradient (u t) : ℝ → ℝ) =ᵐ[volume.restrict (Ioo (0 : ℝ) D)]
      fun x ↦ (1 / 2 : ℝ) * (Jc (t + x) - Jc (t - x)) := fun t ht ↦ by
    filter_upwards [hu_grad t ht, (hSliceAe t ht).1, (hSliceAe t ht).2] with x hx h1 h2
    rw [hx, dalembertUx_apply]
    rw [show invWaveJ D c₀ KBar Z₀ w₀' w₁ (t + x) = Jc (t + x) from h1,
      show invWaveJ D c₀ KBar Z₀ w₀' w₁ (t - x) = Jc (t - x) from h2]
  have hVAe : ∀ t ≥ 0, (v t : ℝ → ℝ) =ᵐ[volume.restrict (Ioo (0 : ℝ) D)]
      fun x ↦ (1 / 2 : ℝ) * (Jc (t + x) + Jc (t - x)) := fun t ht ↦ by
    filter_upwards [hv_ae t ht, (hSliceAe t ht).1, (hSliceAe t ht).2] with x hx h1 h2
    rw [hx, dalembertV_apply]
    rw [show invWaveJ D c₀ KBar Z₀ w₀' w₁ (t + x) = Jc (t + x) from h1,
      show invWaveJ D c₀ KBar Z₀ w₀' w₁ (t - x) = Jc (t - x) from h2]
  obtain ⟨u₂, v₁, hu₂Lo, hv₁Val, hCont_u₂, hCont_v₁, hu₂Rep, hv₁Rep⟩ :=
    exists_h2_h1_lift_of_invWaveJ hD hc1 hw₀''Mem hw₁'Mem Jc hJ_ftc hJcCont u v
      hSol.continuousOn_u hSol.continuousOn_v hGradAe hVAe
  have hu₂0 : u₂ 0 = u₀ := TauCeti.Wkp.ext_lowerOrder 1 ((hu₂Lo 0 le_rfl).trans hu0)
  have hv₁0 : v₁ 0 = v₀ := TauCeti.W1p.ext_value ((hv₁Val 0 le_rfl).trans hv0)
  have hSol' : IsWeakClosedLoopErrorSolution D c₀ KBar hD ϑ
      (fun t ↦ TauCeti.Wkp.lowerOrder 1 (u₂ t)) (fun t ↦ TauCeti.W1p.value (v₁ t)) :=
    { continuousOn_vartheta := hSol.continuousOn_vartheta
      continuousOn_u := hSol.continuousOn_u.congr fun t ht ↦ hu₂Lo t ht
      continuousOn_v := hSol.continuousOn_v.congr fun t ht ↦ hv₁Val t ht
      dot_vartheta := fun t ht ↦ by rw [hu₂Lo t ht]; exact hSol.dot_vartheta t ht
      weak_dt_u := fun φ hφ t ht ↦ by
        rw [hu₂Lo t ht, hu₂Lo 0 le_rfl, hSol.weak_dt_u φ hφ t ht]
        refine intervalIntegral.integral_congr fun s hs ↦ ?_
        rw [hv₁Val s (uIcc_of_le ht ▸ hs).1]
      weak_wave_neumann := fun ψ hψ hψD t ht ↦ by
        rw [hv₁Val t ht, hv₁Val 0 le_rfl, hSol.weak_wave_neumann ψ hψ hψD t ht]; congr 1
        refine intervalIntegral.integral_congr fun s hs ↦ ?_
        rw [hu₂Lo s (uIcc_of_le ht ▸ hs).1]
      dirichlet_D := fun t ht ↦ by
        rw [hu₂Lo t ht, hv₁Val t ht]; exact hSol.dirichlet_D t ht }
  have hNeuT : ∀ t ≥ 0, TauCeti.Wkp.derivIntervalRepresentativeL hD (u₂ t)
      ⟨0, left_mem_Icc.mpr hD.le⟩ = 0 := fun t ht ↦ by
    rw [hu₂Rep t ht ⟨0, left_mem_Icc.mpr hD.le⟩]; simp
  have hDir1T : ∀ t ≥ 0, TauCeti.W1p.intervalRepresentativeL hD (v₁ t)
      ⟨D, right_mem_Icc.mpr hD.le⟩ =
      D * KBar ^ 2 * sobolevBacksteppingZ D c₀ (ϑ t)
          (TauCeti.Wkp.lowerOrder 1 (u₂ t)) (TauCeti.W1p.value (v₁ t)) -
        c₀ * TauCeti.Wkp.derivIntervalRepresentativeL hD (u₂ t)
          ⟨D, right_mem_Icc.mpr hD.le⟩ := fun t ht ↦ by
    rw [hv₁Rep t ht ⟨D, right_mem_Icc.mpr hD.le⟩, hu₂Rep t ht ⟨D, right_mem_Icc.mpr hD.le⟩,
      hu₂Lo t ht, hv₁Val t ht, hZ_eq t ht]
    have hJp := invWaveJ_add_eq_target_plus (D := D) hc₀ hc1 w₀c' w₁c (Z₀ := Z₀) (KBar := KBar)
      hD.le ht
    have hJm := invWaveJ_sub_eq_target_minus hD hc₀ hc1 w₀c' w₁c (Z₀ := Z₀) (KBar := KBar)
      le_rfl ht
    have h1c2 : 1 - c₀ ^ 2 ≠ 0 := by
      rw [show 1 - c₀ ^ 2 = (1 - c₀) * (1 + c₀) by ring]
      exact mul_ne_zero (sub_ne_zero.mpr hc1.symm) (by linarith)
    dsimp only [Jc]
    rw [hJp, hJm, show t + 2 * D - D = t + D by ring,
      backsteppingGamma_self (by simpa [lam] using hDenom)]
    field_simp [h1c2]; ring
  have hDtU : ∀ (x : ℝ) (hx : x ∈ Icc (0 : ℝ) D) (t : ℝ), t ≥ 0 →
      HasDerivWithinAt (fun s ↦ TauCeti.W1p.intervalRepresentativeL hD
          (TauCeti.Wkp.lowerOrder 1 (u₂ s)) ⟨x, hx⟩)
        (TauCeti.W1p.intervalRepresentativeL hD (v₁ t) ⟨x, hx⟩) (Ici 0) t := fun x hx t ht ↦
    (hasDerivWithinAt_dalembertU_rep hD w₀' w₁ Jc hJAe hJcCont u v₁ hu_rep hv₁Rep x hx t ht).congr
      (fun s hs ↦ congrArg (fun w ↦ TauCeti.W1p.intervalRepresentativeL hD w ⟨x, hx⟩)
        (hu₂Lo s hs))
      (congrArg (fun w ↦ TauCeti.W1p.intervalRepresentativeL hD w ⟨x, hx⟩) (hu₂Lo t ht))
  exact ⟨ϑ, u₂, v₁, hSol', hϑ0, hu₂0, hv₁0, hCont_u₂, hCont_v₁, hNeuT, hDir1T, hDtU⟩

end
end Papers.arxiv_2601_02607
