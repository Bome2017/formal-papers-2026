module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shulin Lyu, Yuanfei Lyu, "Hankel
   Determinant for a Perturbed Laguerre Weight with Pole Singularities and Generalized Painlevé
   III' Equation", arXiv:2603.00391 (v1), https://arxiv.org/abs/2603.00391. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_00391.DoubleScaling

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Double-Scaled Coupled PDEs, Erratum Analysis, and Painlevé III Reduction

Formalizes Theorem 4.2, the source erratum analysis of `\eqref{RR*limeq1}`, and Remarks 5–6
from Section 4.1 of Lyu--Lyu (`arXiv:2603.00391v1`) under `t₁ = s₁ / (2 n)`, `t₂ = s₂ / (4 n^2)`:

* Theorem 4.2 (`\eqref{RR*limeq1}`–`\eqref{RR*limeq2}`): asymptotic expansions `\eqref{fngnO}`
  of `\eqref{RnRn*PDE1}`–`\eqref{RnRn*PDE2}` and limiting coupled second-order PDEs for
  `(R, R^*)`.
* Exact algebraic discrepancy (`printed_pde1_sub_repaired_eq` and
  `coupled_pde1_doubleScaling_printed_discrepancy`) identifying the duplicate factor `s₁`
  printed in `\eqref{RR*limeq1}` (lines 751–754 of `arXiv:2603.00391v1`).
* Remarks 5–6 (lines 807–823): `(r, r^*)` PDE system, `s₂ → 0⁺` Painlevé III' reduction,
  and explicit `C(s₁) = 2 R(s₁) / s₁`, `Y(x) = (x / 2) C(x^2 / 8)` conversion to
  Chen--Chen (2015).

## Source correspondence

`pLUEdoubletime.tex` (`arXiv:2603.00391v1`, Section 4.1,
lines 746–825): Theorem 4.2 (`\eqref{RR*limeq1}`–`\eqref{fngnO}`), Remarks 5–6 (lines
807–823).

## Formalization Notes

* Theorem 4.2, eq. `\eqref{RR*limeq1}` (lines 751–754 of `arXiv:2603.00391v1`): the squared
  bracket prints a duplicate factor `s₁` on `∂_{s₁} U`
  (`(s₁ R^* / (2 s₂ R)) · s₁ ∂_{s₁} U - ∂_{s₂} U` instead of
  `(s₁ R^* / (2 s₂ R)) ∂_{s₁} U - ∂_{s₂} U`). `coupled_pde1_doubleScaling` formalizes the
  exact limit equation; see `DoubleScalingSigma.lean` for the explicit cubic witness.
-/

public section

namespace Papers.arxiv_2603_00391

open Filter Set
open scoped Topology
/-! ### Theorem 4.2: Limiting coupled PDEs and erratum refutation -/

/-- Repaired first coupled limiting PDE (`\eqref{RR*limeq1}` without the duplicate factor `s₁` in
the squared bracket). -/
@[expose] noncomputable def doubleScaledPDE1 (α s₁ s₂ R RStar U₁ U₂ U₁₁ U₁₂ : ℝ) : ℝ :=
  let U := R + RStar
  s₁ ^ 2 * U₁₁ + 2 * s₁ * s₂ * U₁₂ +
    2 * s₁ * s₂ * (s₁ * RStar / (2 * s₂ * R) * U₁ - U₂) ^ 2 +
    s₁ * U₁ * (1 - s₁ * U₁ / R) - 2 * R * U -
    s₁ ^ 3 / (8 * s₂) * (RStar / R) ^ 2 - α / 2 * s₁ + s₁ ^ 2 / (4 * R)

theorem doubleScaledPDE1_def (α s₁ s₂ R RStar U₁ U₂ U₁₁ U₁₂ : ℝ) :
    doubleScaledPDE1 α s₁ s₂ R RStar U₁ U₂ U₁₁ U₁₂ =
      let U := R + RStar
      s₁ ^ 2 * U₁₁ + 2 * s₁ * s₂ * U₁₂ +
        2 * s₁ * s₂ * (s₁ * RStar / (2 * s₂ * R) * U₁ - U₂) ^ 2 +
        s₁ * U₁ * (1 - s₁ * U₁ / R) - 2 * R * U -
        s₁ ^ 3 / (8 * s₂) * (RStar / R) ^ 2 - α / 2 * s₁ + s₁ ^ 2 / (4 * R) := rfl

/-- Printed version of `\eqref{RR*limeq1}` (lines 751–759 of `arXiv:2603.00391v1`), containing an
extra factor `s₁` in `(s₁ R^* / (2 s₂ R)) · s₁ ∂_{s₁} U - ∂_{s₂} U`. -/
@[expose] noncomputable def doubleScaledPDE1Printed (α s₁ s₂ R RStar U₁ U₂ U₁₁ U₁₂ : ℝ) : ℝ :=
  let U := R + RStar
  s₁ ^ 2 * U₁₁ + 2 * s₁ * s₂ * U₁₂ +
    2 * s₁ * s₂ * (s₁ * RStar / (2 * s₂ * R) * (s₁ * U₁) - U₂) ^ 2 +
    s₁ * U₁ * (1 - s₁ * U₁ / R) - 2 * R * U -
    s₁ ^ 3 / (8 * s₂) * (RStar / R) ^ 2 - α / 2 * s₁ + s₁ ^ 2 / (4 * R)

theorem doubleScaledPDE1Printed_def (α s₁ s₂ R RStar U₁ U₂ U₁₁ U₁₂ : ℝ) :
    doubleScaledPDE1Printed α s₁ s₂ R RStar U₁ U₂ U₁₁ U₁₂ =
      let U := R + RStar
      s₁ ^ 2 * U₁₁ + 2 * s₁ * s₂ * U₁₂ +
        2 * s₁ * s₂ * (s₁ * RStar / (2 * s₂ * R) * (s₁ * U₁) - U₂) ^ 2 +
        s₁ * U₁ * (1 - s₁ * U₁ / R) - 2 * R * U -
        s₁ ^ 3 / (8 * s₂) * (RStar / R) ^ 2 - α / 2 * s₁ + s₁ ^ 2 / (4 * R) := rfl

/-- Second coupled limiting PDE (`\eqref{RR*limeq2}`, lines 764–772). -/
@[expose] noncomputable def doubleScaledPDE2 (α s₁ s₂ R RStar U₁ U₂ U₂₁ U₂₂ : ℝ) : ℝ :=
  let U := R + RStar
  let V := RStar / R
  4 * s₂ ^ 2 * U₂₂ + 2 * s₁ * s₂ * U₂₁ +
    s₁ / (2 * s₂) * V * (V * s₁ * U₁ - 2 * s₂ * U₂) ^ 2 -
    2 * s₁ * s₂ / R * U₁ * U₂ + V * s₁ * U₁ + 2 * s₂ * U₂ - 2 * RStar * U +
    2 * s₂ / s₁ * R - s₁ * V * (s₁ ^ 2 / (8 * s₂) * V ^ 2 + α / 2)

theorem doubleScaledPDE2_def (α s₁ s₂ R RStar U₁ U₂ U₂₁ U₂₂ : ℝ) :
    doubleScaledPDE2 α s₁ s₂ R RStar U₁ U₂ U₂₁ U₂₂ =
      let U := R + RStar
      let V := RStar / R
      4 * s₂ ^ 2 * U₂₂ + 2 * s₁ * s₂ * U₂₁ +
        s₁ / (2 * s₂) * V * (V * s₁ * U₁ - 2 * s₂ * U₂) ^ 2 -
        2 * s₁ * s₂ / R * U₁ * U₂ + V * s₁ * U₁ + 2 * s₂ * U₂ - 2 * RStar * U +
        2 * s₂ / s₁ * R - s₁ * V * (s₁ ^ 2 / (8 * s₂) * V ^ 2 + α / 2) := rfl

private lemma pde1_ds_expansion_identity (α s₁ s₂ xn yn x1 x2 y1 y2 x11 x12 y11 y12 N : ℝ)
    (hs₁ : s₁ ≠ 0) (hs₂ : s₂ ≠ 0) (hxn : xn ≠ 0) (hN : N ≠ 0) :
    let t₁ := s₁ / (2 * N)
    let t₂ := s₂ / (4 * N ^ 2)
    let Rn := xn / N
    let Rns := yn / N
    let Sn := (xn + yn) / N
    let Tn := yn / xn
    let d1Sn := 2 * (x1 + y1)
    let d2Sn := 4 * N * (x2 + y2)
    let d11Sn := 4 * N * (x11 + y11)
    let d12Sn := 8 * N ^ 2 * (x12 + y12)
    let d1Rn := 2 * x1
    N * (t₁ ^ 2 * d11Sn + 2 * t₁ * t₂ * d12Sn +
        t₁ * t₂ * (Tn / (2 * t₂) * (t₁ * d1Sn) - d2Sn) ^ 2 -
        t₁ ^ 2 / Rn * d1Sn ^ 2 + (1 - Rns) * (t₁ * d1Sn) +
        2 * t₂ * (Rn * d2Sn + d1Rn) - Rn * Sn * (Sn + 2 * N + 1 + α) +
        t₂ / t₁ * Rn * (Rn - 2) - α * t₁ + t₁ ^ 2 / Rn - t₁ ^ 3 / (4 * t₂) * Tn ^ 2) =
      doubleScaledPDE1 α s₁ s₂ xn yn (x1 + y1) (x2 + y2) (x11 + y11) (x12 + y12) +
        (-α * xn ^ 2 - α * xn * yn - s₁ * x1 * yn - s₁ * y1 * yn + s₂ * x1 +
            2 * s₂ * x2 * xn + 2 * s₂ * xn * y2 - xn ^ 2 - xn * yn - s₂ * xn / s₁) / N +
        (-xn ^ 3 - 2 * xn ^ 2 * yn - xn * yn ^ 2 + s₂ * xn ^ 2 / (2 * s₁)) / N ^ 2 := by
  dsimp only
  rw [doubleScaledPDE1_def]
  field_simp [hs₁, hs₂, hxn, hN]
  ring

private lemma pde2_ds_expansion_identity (α s₁ s₂ xn yn x1 x2 y1 y2 x21 x22 y21 y22 N : ℝ)
    (hs₁ : s₁ ≠ 0) (hs₂ : s₂ ≠ 0) (hxn : xn ≠ 0) (hN : N ≠ 0) :
    let t₁ := s₁ / (2 * N)
    let t₂ := s₂ / (4 * N ^ 2)
    let Rn := xn / N
    let Rns := yn / N
    let Sn := (xn + yn) / N
    let Tn := yn / xn
    let d1Sn := 2 * (x1 + y1)
    let d2Sn := 4 * N * (x2 + y2)
    let d21Sn := 8 * N ^ 2 * (x21 + y21)
    let d22Sn := 16 * N ^ 3 * (x22 + y22)
    let d2Rn := 4 * N * x2
    N * (4 * t₂ ^ 2 * d22Sn + 2 * t₁ * t₂ * d21Sn +
        t₁ / (4 * t₂) * Tn * (Tn * (t₁ * d1Sn) - 2 * t₂ * d2Sn) ^ 2 -
        2 * t₁ * t₂ / Rn * d1Sn * d2Sn +
        d1Sn * (t₁ * (Tn + Rns) - 2 * t₂) + (1 - Rn) * (2 * t₂ * d2Sn) +
        4 * t₂ ^ 2 / t₁ * d2Rn +
        (2 * t₂ / t₁ * Rn - Rns * Sn) * (Sn + 2 * N + 1 + α) +
        t₂ / t₁ * Rn * (Rns + 2) - α * t₁ * Tn - t₁ ^ 3 / (4 * t₂) * Tn ^ 3) =
      doubleScaledPDE2 α s₁ s₂ xn yn (x1 + y1) (x2 + y2) (x21 + y21) (x22 + y22) +
        (-α * xn * yn - α * yn ^ 2 + α * s₂ * xn / s₁ + s₁ * x1 * yn + s₁ * y1 * yn -
            s₂ * x1 - 2 * s₂ * x2 * xn - 2 * s₂ * xn * y2 - s₂ * y1 - xn * yn - yn ^ 2 +
            2 * s₂ ^ 2 * x2 / s₁ + 2 * s₂ * xn / s₁) / N +
        (-xn ^ 2 * yn - 2 * xn * yn ^ 2 - yn ^ 3 + s₂ * xn ^ 2 / s₁ +
            3 * s₂ * xn * yn / (2 * s₁)) / N ^ 2 := by
  dsimp only
  rw [doubleScaledPDE2_def]
  field_simp [hs₁, hs₂, hxn, hN]
  ring


/-- Exact finite-`n` asymptotic decomposition (`\eqref{fngnO}` part 1) of `\eqref{RnRn*PDE1}`
under `t₁ = s₁ / (2 n)`, `t₂ = s₂ / (4 n^2)`:
`doubleScaledPDE1(x_n, y_n) + rem₁ / n + rem₂ / n^2 = 0`. -/
theorem doubleScaled_pde1_expansion (α : ℝ) {n : ℕ} (hn : 1 ≤ n) {s₁ s₂ : ℝ} (hs₁ : s₁ ≠ 0)
    (hs₂ : 0 < s₂) :
    let xn := scaledR2 α n s₁ s₂
    let yn := scaledR2Star α n s₁ s₂
    let U₁ := pderiv1 (scaledR2 α n) s₁ s₂ + pderiv1 (scaledR2Star α n) s₁ s₂
    let U₂ := pderiv2 (scaledR2 α n) s₁ s₂ + pderiv2 (scaledR2Star α n) s₁ s₂
    let U₁₁ := pderiv11 (scaledR2 α n) s₁ s₂ + pderiv11 (scaledR2Star α n) s₁ s₂
    let U₁₂ := pderiv12 (scaledR2 α n) s₁ s₂ + pderiv12 (scaledR2Star α n) s₁ s₂
    let x1 := pderiv1 (scaledR2 α n) s₁ s₂
    let x2 := pderiv2 (scaledR2 α n) s₁ s₂
    let y1 := pderiv1 (scaledR2Star α n) s₁ s₂
    let y2 := pderiv2 (scaledR2Star α n) s₁ s₂
    doubleScaledPDE1 α s₁ s₂ xn yn U₁ U₂ U₁₁ U₁₂ +
        (-α * xn ^ 2 - α * xn * yn - s₁ * x1 * yn - s₁ * y1 * yn + s₂ * x1 +
            2 * s₂ * x2 * xn + 2 * s₂ * xn * y2 - xn ^ 2 - xn * yn - s₂ * xn / s₁) / (n : ℝ) +
        (-xn ^ 3 - 2 * xn ^ 2 * yn - xn * yn ^ 2 + s₂ * xn ^ 2 / (2 * s₁)) / (n : ℝ) ^ 2 =
      0 := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have ht1 : dsT1 n s₁ ≠ 0 := dsT1_ne_zero hn hs₁
  have ht2 : 0 < dsT2 n s₂ := dsT2_pos hn hs₂
  have hxn : scaledR2 α n s₁ s₂ ≠ 0 := scaledR2_ne_zero α hn hs₁ hs₂
  have hpde1 := coupled_pde1_twoTime α ht1 ht2 n
  have hs1 := pderiv1_S2_dsScale α hn s₁ hs₂
  have hs2 := pderiv2_S2_dsScale α hn s₁ hs₂
  have hs11 := pderiv11_S2_dsScale α hn s₁ hs₂
  have hs12 := pderiv12_S2_dsScale α hn s₁ hs₂
  have hr1 := pderiv1_dsMulScale (f := fun u v ↦ R2 α u v n) (contDiffOn_R2 α n) hn s₁ hs₂
  change pderiv1 (fun u v ↦ R2 α u v n) (dsT1 n s₁) (dsT2 n s₂) =
      2 * pderiv1 (scaledR2 α n) s₁ s₂ at hr1
  have hRn := R2_dsScale_eq α hn s₁ s₂
  have hRns := R2Star_dsScale_eq α hn s₁ s₂
  have hSn := S2_dsScale_eq α hn s₁ s₂
  have hTn := T2_dsScale_eq α hn s₁ s₂
  have hid := pde1_ds_expansion_identity α s₁ s₂ (scaledR2 α n s₁ s₂) (scaledR2Star α n s₁ s₂)
    (pderiv1 (scaledR2 α n) s₁ s₂) (pderiv2 (scaledR2 α n) s₁ s₂)
    (pderiv1 (scaledR2Star α n) s₁ s₂) (pderiv2 (scaledR2Star α n) s₁ s₂)
    (pderiv11 (scaledR2 α n) s₁ s₂) (pderiv12 (scaledR2 α n) s₁ s₂)
    (pderiv11 (scaledR2Star α n) s₁ s₂) (pderiv12 (scaledR2Star α n) s₁ s₂)
    (n : ℝ) hs₁ hs₂.ne' hxn hn0
  dsimp only at hid
  rw [← dsT1_def n s₁, ← dsT2_def n s₂, ← hRn, ← hRns, ← hSn, ← hTn, ← hs1, ← hs2, ← hs11,
    ← hs12, ← hr1, hpde1, mul_zero] at hid
  exact hid.symm

/-- Exact finite-`n` asymptotic decomposition (`\eqref{fngnO}` part 2) of `\eqref{RnRn*PDE2}`
under `t₁ = s₁ / (2 n)`, `t₂ = s₂ / (4 n^2)`:
`doubleScaledPDE2(x_n, y_n) + rem₁ / n + rem₂ / n^2 = 0`. -/
theorem doubleScaled_pde2_expansion (α : ℝ) {n : ℕ} (hn : 1 ≤ n) {s₁ s₂ : ℝ} (hs₁ : s₁ ≠ 0)
    (hs₂ : 0 < s₂) :
    let xn := scaledR2 α n s₁ s₂
    let yn := scaledR2Star α n s₁ s₂
    let U₁ := pderiv1 (scaledR2 α n) s₁ s₂ + pderiv1 (scaledR2Star α n) s₁ s₂
    let U₂ := pderiv2 (scaledR2 α n) s₁ s₂ + pderiv2 (scaledR2Star α n) s₁ s₂
    let U₂₁ := pderiv21 (scaledR2 α n) s₁ s₂ + pderiv21 (scaledR2Star α n) s₁ s₂
    let U₂₂ := pderiv22 (scaledR2 α n) s₁ s₂ + pderiv22 (scaledR2Star α n) s₁ s₂
    let x1 := pderiv1 (scaledR2 α n) s₁ s₂
    let x2 := pderiv2 (scaledR2 α n) s₁ s₂
    let y1 := pderiv1 (scaledR2Star α n) s₁ s₂
    let y2 := pderiv2 (scaledR2Star α n) s₁ s₂
    doubleScaledPDE2 α s₁ s₂ xn yn U₁ U₂ U₂₁ U₂₂ +
        (-α * xn * yn - α * yn ^ 2 + α * s₂ * xn / s₁ + s₁ * x1 * yn + s₁ * y1 * yn -
            s₂ * x1 - 2 * s₂ * x2 * xn - 2 * s₂ * xn * y2 - s₂ * y1 - xn * yn - yn ^ 2 +
            2 * s₂ ^ 2 * x2 / s₁ + 2 * s₂ * xn / s₁) / (n : ℝ) +
        (-xn ^ 2 * yn - 2 * xn * yn ^ 2 - yn ^ 3 + s₂ * xn ^ 2 / s₁ +
            3 * s₂ * xn * yn / (2 * s₁)) / (n : ℝ) ^ 2 =
      0 := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have ht1 : dsT1 n s₁ ≠ 0 := dsT1_ne_zero hn hs₁
  have ht2 : 0 < dsT2 n s₂ := dsT2_pos hn hs₂
  have hxn : scaledR2 α n s₁ s₂ ≠ 0 := scaledR2_ne_zero α hn hs₁ hs₂
  have hpde2 := coupled_pde2_twoTime α ht1 ht2 n
  have hs1 := pderiv1_S2_dsScale α hn s₁ hs₂
  have hs2 := pderiv2_S2_dsScale α hn s₁ hs₂
  have hs21 := pderiv21_S2_dsScale α hn s₁ hs₂
  have hs22 := pderiv22_S2_dsScale α hn s₁ hs₂
  have hr2 := pderiv2_dsMulScale (f := fun u v ↦ R2 α u v n) (contDiffOn_R2 α n) hn s₁ hs₂
  change pderiv2 (fun u v ↦ R2 α u v n) (dsT1 n s₁) (dsT2 n s₂) =
      4 * (n : ℝ) * pderiv2 (scaledR2 α n) s₁ s₂ at hr2
  have hRn := R2_dsScale_eq α hn s₁ s₂
  have hRns := R2Star_dsScale_eq α hn s₁ s₂
  have hSn := S2_dsScale_eq α hn s₁ s₂
  have hTn := T2_dsScale_eq α hn s₁ s₂
  have hid := pde2_ds_expansion_identity α s₁ s₂ (scaledR2 α n s₁ s₂) (scaledR2Star α n s₁ s₂)
    (pderiv1 (scaledR2 α n) s₁ s₂) (pderiv2 (scaledR2 α n) s₁ s₂)
    (pderiv1 (scaledR2Star α n) s₁ s₂) (pderiv2 (scaledR2Star α n) s₁ s₂)
    (pderiv21 (scaledR2 α n) s₁ s₂) (pderiv22 (scaledR2 α n) s₁ s₂)
    (pderiv21 (scaledR2Star α n) s₁ s₂) (pderiv22 (scaledR2Star α n) s₁ s₂)
    (n : ℝ) hs₁ hs₂.ne' hxn hn0
  dsimp only at hid
  rw [← dsT1_def n s₁, ← dsT2_def n s₂, ← hRn, ← hRns, ← hSn, ← hTn, ← hs1, ← hs2, ← hs21,
    ← hs22, ← hr2, hpde2, mul_zero] at hid
  exact hid.symm

/-- **Theorem 4.2 (first coupled PDE, repaired `\eqref{RR*limeq1}`)**:
as `n → ∞` under `t₁ = s₁ / (2 n)`, `t₂ = s₂ / (4 n^2)` with `s₁ ≠ 0`, `0 < s₂`, and `R ≠ 0`,
if `x_n, y_n` and their partial derivatives converge, `(R, R^*)` satisfies the repaired first
coupled PDE (`doubleScaledPDE1 α s₁ s₂ R R^* U₁ U₂ U₁₁ U₁₂ = 0`). -/
theorem coupled_pde1_doubleScaling (α : ℝ) {s₁ s₂ R RStar x1 x2 y1 y2 x11 x12 y11 y12 : ℝ}
    (hs₁ : s₁ ≠ 0) (hs₂ : 0 < s₂) (hR : R ≠ 0)
    (hx : Tendsto (fun n ↦ scaledR2 α n s₁ s₂) atTop (𝓝 R))
    (hy : Tendsto (fun n ↦ scaledR2Star α n s₁ s₂) atTop (𝓝 RStar))
    (hx1 : Tendsto (fun n ↦ pderiv1 (scaledR2 α n) s₁ s₂) atTop (𝓝 x1))
    (hx2 : Tendsto (fun n ↦ pderiv2 (scaledR2 α n) s₁ s₂) atTop (𝓝 x2))
    (hy1 : Tendsto (fun n ↦ pderiv1 (scaledR2Star α n) s₁ s₂) atTop (𝓝 y1))
    (hy2 : Tendsto (fun n ↦ pderiv2 (scaledR2Star α n) s₁ s₂) atTop (𝓝 y2))
    (hx11 : Tendsto (fun n ↦ pderiv11 (scaledR2 α n) s₁ s₂) atTop (𝓝 x11))
    (hx12 : Tendsto (fun n ↦ pderiv12 (scaledR2 α n) s₁ s₂) atTop (𝓝 x12))
    (hy11 : Tendsto (fun n ↦ pderiv11 (scaledR2Star α n) s₁ s₂) atTop (𝓝 y11))
    (hy12 : Tendsto (fun n ↦ pderiv12 (scaledR2Star α n) s₁ s₂) atTop (𝓝 y12)) :
    doubleScaledPDE1 α s₁ s₂ R RStar (x1 + y1) (x2 + y2) (x11 + y11) (x12 + y12) = 0 := by
  have hU1 := hx1.add hy1
  have hU2 := hx2.add hy2
  have hU11 := hx11.add hy11
  have hU12 := hx12.add hy12
  have hmain : Tendsto (fun n ↦ doubleScaledPDE1 α s₁ s₂ (scaledR2 α n s₁ s₂)
      (scaledR2Star α n s₁ s₂)
      (pderiv1 (scaledR2 α n) s₁ s₂ + pderiv1 (scaledR2Star α n) s₁ s₂)
      (pderiv2 (scaledR2 α n) s₁ s₂ + pderiv2 (scaledR2Star α n) s₁ s₂)
      (pderiv11 (scaledR2 α n) s₁ s₂ + pderiv11 (scaledR2Star α n) s₁ s₂)
      (pderiv12 (scaledR2 α n) s₁ s₂ + pderiv12 (scaledR2Star α n) s₁ s₂)) atTop
      (𝓝 (doubleScaledPDE1 α s₁ s₂ R RStar (x1 + y1) (x2 + y2) (x11 + y11) (x12 + y12))) := by
    simp only [doubleScaledPDE1_def]
    have hV := hy.div hx hR
    have hU := hx.add hy
    have hbr := (((((hU1.const_mul s₁).mul hV).div_const (2 * s₂)).sub hU2).pow 2).const_mul
      (2 * s₁ * s₂)
    have hterm4 := (hU1.const_mul s₁).mul
      ((tendsto_const_nhds (x := (1 : ℝ))).sub ((hU1.const_mul s₁).div hx hR))
    have hterm5 := (hx.const_mul 2).mul hU
    have hterm6 := (hV.pow 2).const_mul (s₁ ^ 3 / (8 * s₂))
    have hterm8 := (tendsto_const_nhds (x := s₁ ^ 2)).div (hx.const_mul 4)
      (mul_ne_zero (by norm_num) hR)
    have hlim := (((((((((hU11.const_mul (s₁ ^ 2)).add (hU12.const_mul (2 * s₁ * s₂))).add
      hbr).add hterm4).sub hterm5).sub hterm6).sub
      (tendsto_const_nhds (x := α / 2 * s₁))).add hterm8))
    convert hlim using 2 with n
    · simp only [Pi.div_apply, div_eq_mul_inv, mul_inv]
      ring
    · simp only [div_eq_mul_inv, mul_inv]
      ring
  have hrem1_num : Tendsto (fun n ↦
      -α * scaledR2 α n s₁ s₂ ^ 2 - α * scaledR2 α n s₁ s₂ * scaledR2Star α n s₁ s₂ -
        s₁ * pderiv1 (scaledR2 α n) s₁ s₂ * scaledR2Star α n s₁ s₂ -
        s₁ * pderiv1 (scaledR2Star α n) s₁ s₂ * scaledR2Star α n s₁ s₂ +
        s₂ * pderiv1 (scaledR2 α n) s₁ s₂ +
        2 * s₂ * pderiv2 (scaledR2 α n) s₁ s₂ * scaledR2 α n s₁ s₂ +
        2 * s₂ * scaledR2 α n s₁ s₂ * pderiv2 (scaledR2Star α n) s₁ s₂ -
        scaledR2 α n s₁ s₂ ^ 2 - scaledR2 α n s₁ s₂ * scaledR2Star α n s₁ s₂ -
        s₂ * scaledR2 α n s₁ s₂ / s₁)
      atTop (𝓝 (-α * R ^ 2 - α * R * RStar - s₁ * x1 * RStar - s₁ * y1 * RStar +
        s₂ * x1 + 2 * s₂ * x2 * R + 2 * s₂ * R * y2 - R ^ 2 - R * RStar - s₂ * R / s₁)) := by
    exact ((((((((((hx.pow 2).const_mul (-α)).sub ((hx.const_mul α).mul hy)).sub
      ((hx1.const_mul s₁).mul hy)).sub ((hy1.const_mul s₁).mul hy)).add
      (hx1.const_mul s₂)).add ((hx2.const_mul (2 * s₂)).mul hx)).add
      ((hx.const_mul (2 * s₂)).mul hy2)).sub (hx.pow 2)).sub (hx.mul hy)).sub
      ((hx.const_mul s₂).div_const s₁)
  have hrem2_num : Tendsto (fun n ↦
      -scaledR2 α n s₁ s₂ ^ 3 - 2 * scaledR2 α n s₁ s₂ ^ 2 * scaledR2Star α n s₁ s₂ -
        scaledR2 α n s₁ s₂ * scaledR2Star α n s₁ s₂ ^ 2 +
        s₂ * scaledR2 α n s₁ s₂ ^ 2 / (2 * s₁))
      atTop (𝓝 (-R ^ 3 - 2 * R ^ 2 * RStar - R * RStar ^ 2 + s₂ * R ^ 2 / (2 * s₁))) := by
    exact (((((hx.pow 3).neg).sub (((hx.pow 2).const_mul 2).mul hy)).sub
      (hx.mul (hy.pow 2))).add (((hx.pow 2).const_mul s₂).div_const (2 * s₁)))
  have htot := (hmain.add (tendsto_div_nat_pow_zero hrem1_num (k := 1) le_rfl)).add
    (tendsto_div_nat_pow_zero hrem2_num (by decide : 1 ≤ 2))
  simp only [pow_one, add_zero] at htot
  have hzero : Tendsto (fun n ↦
      doubleScaledPDE1 α s₁ s₂ (scaledR2 α n s₁ s₂) (scaledR2Star α n s₁ s₂)
        (pderiv1 (scaledR2 α n) s₁ s₂ + pderiv1 (scaledR2Star α n) s₁ s₂)
        (pderiv2 (scaledR2 α n) s₁ s₂ + pderiv2 (scaledR2Star α n) s₁ s₂)
        (pderiv11 (scaledR2 α n) s₁ s₂ + pderiv11 (scaledR2Star α n) s₁ s₂)
        (pderiv12 (scaledR2 α n) s₁ s₂ + pderiv12 (scaledR2Star α n) s₁ s₂) +
      (-α * scaledR2 α n s₁ s₂ ^ 2 - α * scaledR2 α n s₁ s₂ * scaledR2Star α n s₁ s₂ -
        s₁ * pderiv1 (scaledR2 α n) s₁ s₂ * scaledR2Star α n s₁ s₂ -
        s₁ * pderiv1 (scaledR2Star α n) s₁ s₂ * scaledR2Star α n s₁ s₂ +
        s₂ * pderiv1 (scaledR2 α n) s₁ s₂ +
        2 * s₂ * pderiv2 (scaledR2 α n) s₁ s₂ * scaledR2 α n s₁ s₂ +
        2 * s₂ * scaledR2 α n s₁ s₂ * pderiv2 (scaledR2Star α n) s₁ s₂ -
        scaledR2 α n s₁ s₂ ^ 2 - scaledR2 α n s₁ s₂ * scaledR2Star α n s₁ s₂ -
        s₂ * scaledR2 α n s₁ s₂ / s₁) / (n : ℝ) +
      (-scaledR2 α n s₁ s₂ ^ 3 - 2 * scaledR2 α n s₁ s₂ ^ 2 * scaledR2Star α n s₁ s₂ -
        scaledR2 α n s₁ s₂ * scaledR2Star α n s₁ s₂ ^ 2 +
        s₂ * scaledR2 α n s₁ s₂ ^ 2 / (2 * s₁)) / (n : ℝ) ^ 2) atTop (𝓝 0) :=
    tendsto_const_nhds.congr' (by
      filter_upwards [eventually_ge_atTop 1] with n hn
      exact (doubleScaled_pde1_expansion α hn hs₁ hs₂).symm)
  exact tendsto_nhds_unique htot hzero

/-- **Theorem 4.2 (second coupled PDE, `\eqref{RR*limeq2}`)**:
as `n → ∞` under `t₁ = s₁ / (2 n)`, `t₂ = s₂ / (4 n^2)` with `s₁ ≠ 0`, `0 < s₂`, and `R ≠ 0`,
if `x_n, y_n` and their partial derivatives converge, `(R, R^*)` satisfies `\eqref{RR*limeq2}`. -/
theorem coupled_pde2_doubleScaling (α : ℝ) {s₁ s₂ R RStar x1 x2 y1 y2 x21 x22 y21 y22 : ℝ}
    (hs₁ : s₁ ≠ 0) (hs₂ : 0 < s₂) (hR : R ≠ 0)
    (hx : Tendsto (fun n ↦ scaledR2 α n s₁ s₂) atTop (𝓝 R))
    (hy : Tendsto (fun n ↦ scaledR2Star α n s₁ s₂) atTop (𝓝 RStar))
    (hx1 : Tendsto (fun n ↦ pderiv1 (scaledR2 α n) s₁ s₂) atTop (𝓝 x1))
    (hx2 : Tendsto (fun n ↦ pderiv2 (scaledR2 α n) s₁ s₂) atTop (𝓝 x2))
    (hy1 : Tendsto (fun n ↦ pderiv1 (scaledR2Star α n) s₁ s₂) atTop (𝓝 y1))
    (hy2 : Tendsto (fun n ↦ pderiv2 (scaledR2Star α n) s₁ s₂) atTop (𝓝 y2))
    (hx21 : Tendsto (fun n ↦ pderiv21 (scaledR2 α n) s₁ s₂) atTop (𝓝 x21))
    (hx22 : Tendsto (fun n ↦ pderiv22 (scaledR2 α n) s₁ s₂) atTop (𝓝 x22))
    (hy21 : Tendsto (fun n ↦ pderiv21 (scaledR2Star α n) s₁ s₂) atTop (𝓝 y21))
    (hy22 : Tendsto (fun n ↦ pderiv22 (scaledR2Star α n) s₁ s₂) atTop (𝓝 y22)) :
    doubleScaledPDE2 α s₁ s₂ R RStar (x1 + y1) (x2 + y2) (x21 + y21) (x22 + y22) = 0 := by
  have hU1 := hx1.add hy1
  have hU2 := hx2.add hy2
  have hU21 := hx21.add hy21
  have hU22 := hx22.add hy22
  have hmain : Tendsto (fun n ↦ doubleScaledPDE2 α s₁ s₂ (scaledR2 α n s₁ s₂)
      (scaledR2Star α n s₁ s₂)
      (pderiv1 (scaledR2 α n) s₁ s₂ + pderiv1 (scaledR2Star α n) s₁ s₂)
      (pderiv2 (scaledR2 α n) s₁ s₂ + pderiv2 (scaledR2Star α n) s₁ s₂)
      (pderiv21 (scaledR2 α n) s₁ s₂ + pderiv21 (scaledR2Star α n) s₁ s₂)
      (pderiv22 (scaledR2 α n) s₁ s₂ + pderiv22 (scaledR2Star α n) s₁ s₂)) atTop
      (𝓝 (doubleScaledPDE2 α s₁ s₂ R RStar (x1 + y1) (x2 + y2) (x21 + y21) (x22 + y22))) := by
    simp only [doubleScaledPDE2_def]
    have hV := hy.div hx hR
    have hU := hx.add hy
    have hbr := ((hV.const_mul (s₁ / (2 * s₂))).mul
      ((((hV.const_mul s₁).mul hU1).sub (hU2.const_mul (2 * s₂))).pow 2))
    have hterm4 := ((hU1.const_mul (2 * s₁ * s₂)).div hx hR).mul hU2
    have hterm5 := (hV.const_mul s₁).mul hU1
    have hterm6 := hU2.const_mul (2 * s₂)
    have hterm7 := (hy.const_mul 2).mul hU
    have hterm8 := hx.const_mul (2 * s₂ / s₁)
    have hterm9 := (hV.const_mul s₁).mul
      (((hV.pow 2).const_mul (s₁ ^ 2 / (8 * s₂))).add (tendsto_const_nhds (x := α / 2)))
    have hlim := ((((((((hU22.const_mul (4 * s₂ ^ 2)).add (hU21.const_mul (2 * s₁ * s₂))).add
      hbr).sub hterm4).add hterm5).add hterm6).sub hterm7).add hterm8).sub hterm9
    convert hlim using 2 with n
    · simp only [Pi.div_apply, div_eq_mul_inv, mul_inv]
      ring
    · simp only [div_eq_mul_inv, mul_inv]
      ring
  have hrem1_num : Tendsto (fun n ↦
      -α * scaledR2 α n s₁ s₂ * scaledR2Star α n s₁ s₂ - α * scaledR2Star α n s₁ s₂ ^ 2 +
        α * s₂ * scaledR2 α n s₁ s₂ / s₁ +
        s₁ * pderiv1 (scaledR2 α n) s₁ s₂ * scaledR2Star α n s₁ s₂ +
        s₁ * pderiv1 (scaledR2Star α n) s₁ s₂ * scaledR2Star α n s₁ s₂ -
        s₂ * pderiv1 (scaledR2 α n) s₁ s₂ -
        2 * s₂ * pderiv2 (scaledR2 α n) s₁ s₂ * scaledR2 α n s₁ s₂ -
        2 * s₂ * scaledR2 α n s₁ s₂ * pderiv2 (scaledR2Star α n) s₁ s₂ -
        s₂ * pderiv1 (scaledR2Star α n) s₁ s₂ -
        scaledR2 α n s₁ s₂ * scaledR2Star α n s₁ s₂ - scaledR2Star α n s₁ s₂ ^ 2 +
        2 * s₂ ^ 2 * pderiv2 (scaledR2 α n) s₁ s₂ / s₁ + 2 * s₂ * scaledR2 α n s₁ s₂ / s₁)
      atTop (𝓝 (-α * R * RStar - α * RStar ^ 2 + α * s₂ * R / s₁ + s₁ * x1 * RStar +
        s₁ * y1 * RStar - s₂ * x1 - 2 * s₂ * x2 * R - 2 * s₂ * R * y2 - s₂ * y1 -
        R * RStar - RStar ^ 2 + 2 * s₂ ^ 2 * x2 / s₁ + 2 * s₂ * R / s₁)) := by
    exact (((((((((((((hx.const_mul (-α)).mul hy).sub ((hy.pow 2).const_mul α)).add
      ((hx.const_mul (α * s₂)).div_const s₁)).add ((hx1.const_mul s₁).mul hy)).add
      ((hy1.const_mul s₁).mul hy)).sub (hx1.const_mul s₂)).sub
      ((hx2.const_mul (2 * s₂)).mul hx)).sub ((hx.const_mul (2 * s₂)).mul hy2)).sub
      (hy1.const_mul s₂)).sub (hx.mul hy)).sub (hy.pow 2)).add
      ((hx2.const_mul (2 * s₂ ^ 2)).div_const s₁)).add ((hx.const_mul (2 * s₂)).div_const s₁)
  have hrem2_num : Tendsto (fun n ↦
      -scaledR2 α n s₁ s₂ ^ 2 * scaledR2Star α n s₁ s₂ -
        2 * scaledR2 α n s₁ s₂ * scaledR2Star α n s₁ s₂ ^ 2 - scaledR2Star α n s₁ s₂ ^ 3 +
        s₂ * scaledR2 α n s₁ s₂ ^ 2 / s₁ +
        3 * s₂ * scaledR2 α n s₁ s₂ * scaledR2Star α n s₁ s₂ / (2 * s₁))
      atTop (𝓝 (-R ^ 2 * RStar - 2 * R * RStar ^ 2 - RStar ^ 3 + s₂ * R ^ 2 / s₁ +
        3 * s₂ * R * RStar / (2 * s₁))) := by
    exact ((((((hx.pow 2).neg.mul hy).sub ((hx.const_mul 2).mul (hy.pow 2))).sub
      (hy.pow 3)).add (((hx.pow 2).const_mul s₂).div_const s₁)).add
      ((((hx.const_mul (3 * s₂)).mul hy).div_const (2 * s₁))))
  have htot := (hmain.add (tendsto_div_nat_pow_zero hrem1_num (k := 1) le_rfl)).add
    (tendsto_div_nat_pow_zero hrem2_num (by decide : 1 ≤ 2))
  simp only [pow_one, add_zero] at htot
  have hzero : Tendsto (fun n ↦
      doubleScaledPDE2 α s₁ s₂ (scaledR2 α n s₁ s₂) (scaledR2Star α n s₁ s₂)
        (pderiv1 (scaledR2 α n) s₁ s₂ + pderiv1 (scaledR2Star α n) s₁ s₂)
        (pderiv2 (scaledR2 α n) s₁ s₂ + pderiv2 (scaledR2Star α n) s₁ s₂)
        (pderiv21 (scaledR2 α n) s₁ s₂ + pderiv21 (scaledR2Star α n) s₁ s₂)
        (pderiv22 (scaledR2 α n) s₁ s₂ + pderiv22 (scaledR2Star α n) s₁ s₂) +
      (-α * scaledR2 α n s₁ s₂ * scaledR2Star α n s₁ s₂ - α * scaledR2Star α n s₁ s₂ ^ 2 +
        α * s₂ * scaledR2 α n s₁ s₂ / s₁ +
        s₁ * pderiv1 (scaledR2 α n) s₁ s₂ * scaledR2Star α n s₁ s₂ +
        s₁ * pderiv1 (scaledR2Star α n) s₁ s₂ * scaledR2Star α n s₁ s₂ -
        s₂ * pderiv1 (scaledR2 α n) s₁ s₂ -
        2 * s₂ * pderiv2 (scaledR2 α n) s₁ s₂ * scaledR2 α n s₁ s₂ -
        2 * s₂ * scaledR2 α n s₁ s₂ * pderiv2 (scaledR2Star α n) s₁ s₂ -
        s₂ * pderiv1 (scaledR2Star α n) s₁ s₂ -
        scaledR2 α n s₁ s₂ * scaledR2Star α n s₁ s₂ - scaledR2Star α n s₁ s₂ ^ 2 +
        2 * s₂ ^ 2 * pderiv2 (scaledR2 α n) s₁ s₂ / s₁ + 2 * s₂ * scaledR2 α n s₁ s₂ / s₁) /
          (n : ℝ) +
      (-scaledR2 α n s₁ s₂ ^ 2 * scaledR2Star α n s₁ s₂ -
        2 * scaledR2 α n s₁ s₂ * scaledR2Star α n s₁ s₂ ^ 2 - scaledR2Star α n s₁ s₂ ^ 3 +
        s₂ * scaledR2 α n s₁ s₂ ^ 2 / s₁ +
        3 * s₂ * scaledR2 α n s₁ s₂ * scaledR2Star α n s₁ s₂ / (2 * s₁)) / (n : ℝ) ^ 2)
      atTop (𝓝 0) :=
    tendsto_const_nhds.congr' (by
      filter_upwards [eventually_ge_atTop 1] with n hn
      exact (doubleScaled_pde2_expansion α hn hs₁ hs₂).symm)
  exact tendsto_nhds_unique htot hzero

/-! ### Source erratum analysis and explicit counterexample for `\eqref{RR*limeq1}` -/

/-- Exact discrepancy between the printed `\eqref{RR*limeq1}` and the repaired PDE. -/
theorem printed_pde1_sub_repaired_eq (α s₁ s₂ R RStar U₁ U₂ U₁₁ U₁₂ : ℝ)
    (hs₂ : s₂ ≠ 0) (hR : R ≠ 0) :
    doubleScaledPDE1Printed α s₁ s₂ R RStar U₁ U₂ U₁₁ U₁₂ -
        doubleScaledPDE1 α s₁ s₂ R RStar U₁ U₂ U₁₁ U₁₂ =
      (s₁ ^ 2 * RStar * U₁ / R) * (s₁ - 1) *
        (s₁ * (s₁ + 1) * RStar * U₁ / (2 * s₂ * R) - 2 * U₂) := by
  rw [doubleScaledPDE1Printed_def, doubleScaledPDE1_def]
  field_simp [hs₂, hR]
  ring

/-- For any limiting solution of `coupled_pde1_doubleScaling`, the printed equation
`\eqref{RR*limeq1}` (lines 751–759) vanishes if and only if the spurious discrepancy factor
vanishes. -/
theorem coupled_pde1_doubleScaling_printed_discrepancy (α : ℝ)
    {s₁ s₂ R RStar x1 x2 y1 y2 x11 x12 y11 y12 : ℝ}
    (hs₁ : s₁ ≠ 0) (hs₂ : 0 < s₂) (hR : R ≠ 0)
    (hx : Tendsto (fun n ↦ scaledR2 α n s₁ s₂) atTop (𝓝 R))
    (hy : Tendsto (fun n ↦ scaledR2Star α n s₁ s₂) atTop (𝓝 RStar))
    (hx1 : Tendsto (fun n ↦ pderiv1 (scaledR2 α n) s₁ s₂) atTop (𝓝 x1))
    (hx2 : Tendsto (fun n ↦ pderiv2 (scaledR2 α n) s₁ s₂) atTop (𝓝 x2))
    (hy1 : Tendsto (fun n ↦ pderiv1 (scaledR2Star α n) s₁ s₂) atTop (𝓝 y1))
    (hy2 : Tendsto (fun n ↦ pderiv2 (scaledR2Star α n) s₁ s₂) atTop (𝓝 y2))
    (hx11 : Tendsto (fun n ↦ pderiv11 (scaledR2 α n) s₁ s₂) atTop (𝓝 x11))
    (hx12 : Tendsto (fun n ↦ pderiv12 (scaledR2 α n) s₁ s₂) atTop (𝓝 x12))
    (hy11 : Tendsto (fun n ↦ pderiv11 (scaledR2Star α n) s₁ s₂) atTop (𝓝 y11))
    (hy12 : Tendsto (fun n ↦ pderiv12 (scaledR2Star α n) s₁ s₂) atTop (𝓝 y12)) :
    doubleScaledPDE1Printed α s₁ s₂ R RStar (x1 + y1) (x2 + y2) (x11 + y11) (x12 + y12) = 0 ↔
      s₁ = 1 ∨ RStar = 0 ∨ x1 + y1 = 0 ∨
        s₁ * (s₁ + 1) * RStar * (x1 + y1) = 4 * s₂ * R * (x2 + y2) := by
  have hrep := coupled_pde1_doubleScaling α hs₁ hs₂ hR hx hy hx1 hx2 hy1 hy2 hx11 hx12 hy11 hy12
  have hdiff := printed_pde1_sub_repaired_eq α s₁ s₂ R RStar (x1 + y1) (x2 + y2)
    (x11 + y11) (x12 + y12) hs₂.ne' hR
  rw [hrep, sub_zero] at hdiff
  rw [hdiff, mul_eq_zero, mul_eq_zero, div_eq_zero_iff]
  constructor
  · intro h
    rcases h with ((h1 | hR0) | h2) | h3
    · rcases mul_eq_zero.mp h1 with h1a | hu1
      · rcases mul_eq_zero.mp h1a with hs1sq | hrs
        · exact absurd (sq_eq_zero_iff.mp hs1sq) hs₁
        · exact Or.inr (Or.inl hrs)
      · exact Or.inr (Or.inr (Or.inl hu1))
    · exact absurd hR0 hR
    · exact Or.inl (sub_eq_zero.mp h2)
    · right; right; right
      rw [sub_eq_zero] at h3
      field_simp [hs₂.ne', hR] at h3
      linarith
  · intro h
    rcases h with rfl | hrs | hu1 | heq
    · left; right; ring
    · left; left; left; simp [hrs]
    · left; left; left; simp [hu1]
    · right; rw [sub_eq_zero]; field_simp [hs₂.ne', hR]; linarith

/-! ### Remarks 5 and 6: `(r, r^*)` PDEs and `s₂ → 0⁺` Painlevé III reduction -/

/-- **Remark 5 (eq. 1)** (line 807): substituting `R = -r` and `R^* = -r^*` into repaired
`\eqref{RR*limeq1}` yields the coupled PDE for `(r, r^*)`. -/
theorem coupled_pde1_r_doubleScaling {α s₁ s₂ r rStar u₁ u₂ u₁₁ u₁₂ : ℝ}
    (hpde : doubleScaledPDE1 α s₁ s₂ (-r) (-rStar) (-u₁) (-u₂) (-u₁₁) (-u₁₂) = 0) :
    let u := r + rStar
    s₁ ^ 2 * u₁₁ + 2 * s₁ * s₂ * u₁₂ -
        2 * s₁ * s₂ * (s₁ * rStar / (2 * s₂ * r) * u₁ - u₂) ^ 2 +
        s₁ * u₁ * (1 - s₁ * u₁ / r) + 2 * r * u +
        s₁ ^ 3 / (8 * s₂) * (rStar / r) ^ 2 + α / 2 * s₁ + s₁ ^ 2 / (4 * r) =
      0 := by
  dsimp only
  rw [doubleScaledPDE1_def] at hpde
  have hs : s₁ * -rStar / (2 * s₂ * -r) * -u₁ - -u₂ =
      -(s₁ * rStar / (2 * s₂ * r) * u₁ - u₂) := by
    simp only [mul_neg, neg_div_neg_eq, sub_neg_eq_add]
    ring
  have hr1 : s₁ * -u₁ / -r = s₁ * u₁ / r := by rw [mul_neg, neg_div_neg_eq]
  have hr2 : -rStar / -r = rStar / r := neg_div_neg_eq _ _
  have hr3 : s₁ ^ 2 / (4 * -r) = -(s₁ ^ 2 / (4 * r)) := by rw [mul_neg, div_neg]
  rw [hs, hr1, hr2, hr3] at hpde
  linear_combination -hpde

/-- **Remark 5 (eq. 2)** (line 807): substituting `R = -r` and `R^* = -r^*` into
`\eqref{RR*limeq2}` yields the second coupled PDE for `(r, r^*)`. -/
theorem coupled_pde2_r_doubleScaling {α s₁ s₂ r rStar u₁ u₂ u₂₁ u₂₂ : ℝ}
    (hpde : doubleScaledPDE2 α s₁ s₂ (-r) (-rStar) (-u₁) (-u₂) (-u₂₁) (-u₂₂) = 0) :
    let u := r + rStar
    let v := rStar / r
    4 * s₂ ^ 2 * u₂₂ + 2 * s₁ * s₂ * u₂₁ -
        s₁ / (2 * s₂) * v * (v * s₁ * u₁ - 2 * s₂ * u₂) ^ 2 -
        2 * s₁ * s₂ / r * u₁ * u₂ + v * s₁ * u₁ + 2 * s₂ * u₂ + 2 * rStar * u +
        2 * s₂ / s₁ * r + s₁ * v * (s₁ ^ 2 / (8 * s₂) * v ^ 2 + α / 2) =
      0 := by
  dsimp only
  rw [doubleScaledPDE2_def] at hpde
  have hv : -rStar / -r = rStar / r := neg_div_neg_eq _ _
  have hdiv : 2 * s₁ * s₂ / -r = -(2 * s₁ * s₂ / r) := by rw [div_neg]
  rw [hv, hdiv] at hpde
  linear_combination -hpde

/-- **Remark 6 (limit ODE, line 817)**: as `s₂ → 0⁺` with `s₁ ≠ 0`, `R → R₀ ≠ 0`, `R^* → 0`,
`R^* / (2 s₂) → c`, and convergence of the first/second derivatives along solutions of repaired
`\eqref{RR*limeq1}`, `R₀` satisfies
`R₀'' = (R₀')^2 / R₀ - R₀' / s₁ + 2 R₀^2 / s₁^2 + α / (2 s₁) - 1 / (4 R₀)`. -/
theorem doubleScaling_painleve_III_reduction (α : ℝ) {s₁ : ℝ} (hs₁ : s₁ ≠ 0)
    {R RStar U₁ U₂ U₁₁ U₁₂ : ℝ → ℝ} {R₀ dR ddR d2U d12U c : ℝ} (hR₀ : R₀ ≠ 0)
    (hpde : ∀ᶠ s₂ in 𝓝[>] (0 : ℝ),
      doubleScaledPDE1 α s₁ s₂ (R s₂) (RStar s₂) (U₁ s₂) (U₂ s₂) (U₁₁ s₂) (U₁₂ s₂) = 0)
    (hR : Tendsto R (𝓝[>] 0) (𝓝 R₀))
    (hRs : Tendsto RStar (𝓝[>] 0) (𝓝 0))
    (hc : Tendsto (fun s₂ ↦ RStar s₂ / (2 * s₂)) (𝓝[>] 0) (𝓝 c))
    (hU1 : Tendsto U₁ (𝓝[>] 0) (𝓝 dR))
    (hU2 : Tendsto U₂ (𝓝[>] 0) (𝓝 d2U))
    (hU11 : Tendsto U₁₁ (𝓝[>] 0) (𝓝 ddR))
    (hU12 : Tendsto U₁₂ (𝓝[>] 0) (𝓝 d12U)) :
    ddR = dR ^ 2 / R₀ - dR / s₁ + 2 * R₀ ^ 2 / s₁ ^ 2 + α / (2 * s₁) - 1 / (4 * R₀) := by
  have hid : Tendsto (fun s₂ : ℝ ↦ s₂) (𝓝[>] 0) (𝓝 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have hU : Tendsto (fun s₂ ↦ R s₂ + RStar s₂) (𝓝[>] 0) (𝓝 R₀) := by
    simpa using hR.add hRs
  have h1 : Tendsto (fun s₂ ↦ s₁ ^ 2 * U₁₁ s₂) (𝓝[>] 0) (𝓝 (s₁ ^ 2 * ddR)) :=
    hU11.const_mul (s₁ ^ 2)
  have h2 : Tendsto (fun s₂ ↦ 2 * s₁ * s₂ * U₁₂ s₂) (𝓝[>] 0) (𝓝 0) := by
    simpa using (hid.const_mul (2 * s₁)).mul hU12
  have h3 : Tendsto (fun s₂ ↦
      2 * s₁ * s₂ * (s₁ * RStar s₂ / (2 * s₂ * R s₂) * U₁ s₂ - U₂ s₂) ^ 2) (𝓝[>] 0) (𝓝 0) := by
    have hrew : (fun s₂ ↦
        2 * s₁ * s₂ * (s₁ * RStar s₂ / (2 * s₂ * R s₂) * U₁ s₂ - U₂ s₂) ^ 2) =ᶠ[𝓝[>] 0]
        fun s₂ ↦ 2 * s₁ * s₂ * (s₁ * (RStar s₂ / (2 * s₂)) / R s₂ * U₁ s₂ - U₂ s₂) ^ 2 := by
      filter_upwards [self_mem_nhdsWithin] with s₂ _
      ring
    have hbr : Tendsto (fun s₂ ↦
        2 * s₁ * s₂ * (s₁ * (RStar s₂ / (2 * s₂)) / R s₂ * U₁ s₂ - U₂ s₂) ^ 2)
        (𝓝[>] 0) (𝓝 0) := by
      simpa using (hid.const_mul (2 * s₁)).mul
        ((((((hc.const_mul s₁).div hR hR₀).mul hU1).sub hU2).pow 2))
    exact hbr.congr' hrew.symm
  have h4 : Tendsto (fun s₂ ↦ s₁ * U₁ s₂ * (1 - s₁ * U₁ s₂ / R s₂)) (𝓝[>] 0)
      (𝓝 (s₁ * dR * (1 - s₁ * dR / R₀))) :=
    (hU1.const_mul s₁).mul (tendsto_const_nhds.sub ((hU1.const_mul s₁).div hR hR₀))
  have h5 : Tendsto (fun s₂ ↦ 2 * R s₂ * (R s₂ + RStar s₂)) (𝓝[>] 0) (𝓝 (2 * R₀ * R₀)) :=
    (hR.const_mul 2).mul hU
  have h6 : Tendsto (fun s₂ ↦ s₁ ^ 3 / (8 * s₂) * (RStar s₂ / R s₂) ^ 2) (𝓝[>] 0) (𝓝 0) := by
    have hrew : (fun s₂ ↦ s₁ ^ 3 / (8 * s₂) * (RStar s₂ / R s₂) ^ 2) =ᶠ[𝓝[>] 0]
        fun s₂ ↦ (s₁ ^ 3 / 2) * s₂ * ((RStar s₂ / (2 * s₂)) / R s₂) ^ 2 := by
      filter_upwards [self_mem_nhdsWithin] with s₂ (hs₂ : 0 < s₂)
      field_simp [hs₂.ne']
      ring
    have hlim : Tendsto (fun s₂ ↦ (s₁ ^ 3 / 2) * s₂ * ((RStar s₂ / (2 * s₂)) / R s₂) ^ 2)
        (𝓝[>] 0) (𝓝 0) := by
      simpa using (hid.const_mul (s₁ ^ 3 / 2)).mul ((hc.div hR hR₀).pow 2)
    exact hlim.congr' hrew.symm
  have h8 : Tendsto (fun s₂ ↦ s₁ ^ 2 / (4 * R s₂)) (𝓝[>] 0) (𝓝 (s₁ ^ 2 / (4 * R₀))) :=
    tendsto_const_nhds.div (hR.const_mul 4) (mul_ne_zero (by norm_num) hR₀)
  have htot := (((((((h1.add h2).add h3).add h4).sub h5).sub h6).sub
    (tendsto_const_nhds (x := α / 2 * s₁))).add h8)
  have hzero : Tendsto (fun s₂ ↦
      doubleScaledPDE1 α s₁ s₂ (R s₂) (RStar s₂) (U₁ s₂) (U₂ s₂) (U₁₁ s₂) (U₁₂ s₂))
      (𝓝[>] 0) (𝓝 0) :=
    tendsto_const_nhds.congr' (hpde.mono fun _ h ↦ h.symm)
  have heq := tendsto_nhds_unique (htot.congr' (by
    filter_upwards with s₂
    rw [doubleScaledPDE1_def])) hzero
  field_simp [hs₁, hR₀] at heq ⊢
  linarith

/-- **Remark 6 (eq. (2.18) of Chen--Chen 2015, line 822)**: if `R(s₁) = s₁ C(s₁) / 2` satisfies
the `s₂ → 0⁺` Painlevé III' ODE along `(s₁, R, R', R'')`, then `C` satisfies
`C'' = (C')^2 / C - C' / s₁ + C^2 / s₁ + α / s₁^2 - 1 / (s₁^2 C)`. -/
theorem chenChen2015_C_ode_of_R_ode {α s₁ : ℝ} (hs₁ : s₁ ≠ 0) {R C : ℝ → ℝ}
    {C' C'' : ℝ} (hC_ne : C s₁ ≠ 0)
    (hRC : ∀ᶠ u in 𝓝 s₁, R u = u * C u / 2)
    (hC1 : HasDerivAt C C' s₁)
    (hC2 : HasDerivAt (fun u ↦ deriv C u) C'' s₁)
    (hCdiff : ∀ᶠ u in 𝓝 s₁, DifferentiableAt ℝ C u)
    (hode :
      deriv (fun u ↦ deriv R u) s₁ =
        deriv R s₁ ^ 2 / R s₁ - deriv R s₁ / s₁ + 2 * R s₁ ^ 2 / s₁ ^ 2 +
          α / (2 * s₁) - 1 / (4 * R s₁)) :
    C'' = C' ^ 2 / C s₁ - C' / s₁ + C s₁ ^ 2 / s₁ + α / s₁ ^ 2 - 1 / (s₁ ^ 2 * C s₁) := by
  have hdR_ev : (fun u ↦ deriv R u) =ᶠ[𝓝 s₁] fun u ↦ (C u + u * deriv C u) / 2 := by
    have hmem : ∀ᶠ u in 𝓝 s₁, ∀ᶠ v in 𝓝 u, R v = v * C v / 2 :=
      eventually_eventually_nhds.mpr hRC
    filter_upwards [hmem, hCdiff] with u hu hdu
    have hderiv : HasDerivAt (fun v ↦ v * C v / 2) ((C u + u * deriv C u) / 2) u := by
      have hp := ((hasDerivAt_id u).mul hdu.hasDerivAt).div_const 2
      convert hp using 1
      · funext _; rfl
      · simp only [id_eq, one_mul]
    exact (hderiv.congr_of_eventuallyEq hu).deriv
  have hdR_s1 : deriv R s₁ = (C s₁ + s₁ * C') / 2 := by
    have hs := hdR_ev.self_of_nhds
    dsimp only at hs
    rw [hs, hC1.deriv]
  have hddR_s1 : deriv (fun u ↦ deriv R u) s₁ = C' + s₁ * C'' / 2 := by
    have hderiv : HasDerivAt (fun u ↦ (C u + u * deriv C u) / 2) (C' + s₁ * C'' / 2) s₁ := by
      have hp := (hC1.add ((hasDerivAt_id s₁).mul hC2)).div_const 2
      convert hp using 1
      · funext _; rfl
      · simp only [id_eq, one_mul, hC1.deriv]
        ring
    exact (hderiv.congr_of_eventuallyEq hdR_ev).deriv
  have hRs1 : R s₁ = s₁ * C s₁ / 2 := hRC.self_of_nhds
  rw [hRs1, hdR_s1, hddR_s1] at hode
  have hR_ne : s₁ * C s₁ / 2 ≠ 0 := div_ne_zero (mul_ne_zero hs₁ hC_ne) two_ne_zero
  field_simp [hs₁, hC_ne, hR_ne] at hode ⊢
  linarith

/-- **Remark 6 (Painlevé III conversion, line 822)**: under `x ≠ 0` and
`Y(x) = (x / 2) C(x^2 / 8)`, equation `(2.18)` of Chen--Chen (2015) converts into the Painlevé III
equation `Y'' = (Y')^2 / Y - Y' / x + (Y^2 + 2 α) / x - 1 / Y`. -/
theorem painleve_III_Y_ode_of_C_ode {α x : ℝ} (hx : x ≠ 0) {C Y : ℝ → ℝ}
    {Y' Y'' : ℝ} (hY_ne : Y x ≠ 0)
    (hYC : ∀ᶠ t in 𝓝 x, Y t = (t / 2) * C (t ^ 2 / 8))
    (hY1 : HasDerivAt Y Y' x)
    (hY2 : HasDerivAt (fun t ↦ deriv Y t) Y'' x)
    (hYdiff : ∀ᶠ t in 𝓝 x, DifferentiableAt ℝ Y t)
    (hodeC :
      deriv (fun s ↦ deriv C s) (x ^ 2 / 8) =
        deriv C (x ^ 2 / 8) ^ 2 / C (x ^ 2 / 8) - deriv C (x ^ 2 / 8) / (x ^ 2 / 8) +
          C (x ^ 2 / 8) ^ 2 / (x ^ 2 / 8) + α / (x ^ 2 / 8) ^ 2 -
          1 / ((x ^ 2 / 8) ^ 2 * C (x ^ 2 / 8))) :
    Y'' = Y' ^ 2 / Y x - Y' / x + (Y x ^ 2 + 2 * α) / x - 1 / Y x := by
  let s₀ : ℝ := x ^ 2 / 8
  let invG : ℝ → ℝ := fun s ↦ Real.sign x * Real.sqrt (8 * s)
  let F : ℝ → ℝ := fun t ↦ 2 * Y t / t
  let G : ℝ → ℝ := fun t ↦ 8 * (t * deriv Y t - Y t) / t ^ 3
  have hs0_pos : 0 < s₀ := div_pos (sq_pos_of_ne_zero hx) (by norm_num)
  have h8s_pos : ∀ᶠ s in 𝓝 s₀, 0 < 8 * s :=
    (continuous_const.mul continuous_id).continuousAt.eventually
      (isOpen_Ioi.mem_nhds (by positivity : 0 < 8 * s₀))
  have hsg2 : Real.sign x ^ 2 = 1 := sign_sq_eq_one hx
  have hsg_ne : Real.sign x ≠ 0 := mt Real.sign_eq_zero_iff.mp hx
  have hinvG_s0 : invG s₀ = x := by
    dsimp only [invG, s₀]
    rw [show 8 * (x ^ 2 / 8) = x ^ 2 by ring, Real.sqrt_sq_eq_abs, sign_mul_abs]
  have hinvG_sq : ∀ {s : ℝ}, 0 < 8 * s → invG s ^ 2 / 8 = s := by
    intro s hs
    dsimp only [invG]
    rw [mul_pow, Real.sq_sqrt hs.le, hsg2]
    ring
  have hinvG_ne : ∀ {s : ℝ}, 0 < 8 * s → invG s ≠ 0 := by
    intro s hs
    exact mul_ne_zero hsg_ne (Real.sqrt_pos.mpr hs).ne'
  have hinvG_tend : Tendsto invG (𝓝 s₀) (𝓝 x) := by
    have hcont : Continuous invG :=
      continuous_const.mul ((continuous_const.mul continuous_id).sqrt)
    simpa only [hinvG_s0] using (hcont.continuousAt (x := s₀)).tendsto
  have hC_ev : ∀ᶠ s in 𝓝 s₀, C s = F (invG s) := by
    filter_upwards [h8s_pos, hinvG_tend.eventually hYC] with s hs hys
    have hsq := hinvG_sq hs
    have hne := hinvG_ne hs
    rw [hsq] at hys
    dsimp only [F]
    field_simp [hne] at hys ⊢
    linarith
  have hinvG_deriv : ∀ {s : ℝ}, 0 < 8 * s → HasDerivAt invG (4 / invG s) s := by
    intro s hs
    have h8 : HasDerivAt (fun u : ℝ ↦ 8 * u) 8 s := by
      simpa using (hasDerivAt_id s).const_mul (8 : ℝ)
    have hsq := h8.sqrt hs.ne'
    have hmul := hsq.const_mul (Real.sign x)
    convert hmul using 1
    have hrt : Real.sqrt (8 * s) ≠ 0 := (Real.sqrt_pos.mpr hs).ne'
    dsimp only [invG]
    field_simp [hsg_ne, hrt]
    rw [hsg2]
    norm_num
  have hdC_ev : ∀ᶠ s in 𝓝 s₀, deriv C s = G (invG s) := by
    have hmem : ∀ᶠ s in 𝓝 s₀, ∀ᶠ u in 𝓝 s, C u = F (invG u) :=
      eventually_eventually_nhds.mpr hC_ev
    have hne_ev : ∀ᶠ t in 𝓝 x, t ≠ 0 := isOpen_ne.mem_nhds hx
    filter_upwards [h8s_pos, hmem, hinvG_tend.eventually hne_ev,
      hinvG_tend.eventually hYdiff] with s hs hCu htn hYd
    have hF : HasDerivAt F (2 * (invG s * deriv Y (invG s) - Y (invG s)) / invG s ^ 2)
        (invG s) := by
      have hnum := hYd.hasDerivAt.const_mul (2 : ℝ)
      have hdiv := hnum.div (hasDerivAt_id (invG s)) htn
      convert hdiv using 1
      · funext _; rfl
      · simp only [id_eq]
        field_simp [htn]
    have hcomp := hF.comp s (hinvG_deriv hs)
    have hEq : deriv C s = deriv (F ∘ invG) s := Filter.EventuallyEq.deriv_eq hCu
    rw [hEq, hcomp.deriv]
    dsimp only [G]
    field_simp [htn]
    ring
  have hG_deriv : HasDerivAt G (8 * (x ^ 2 * Y'' - 3 * x * Y' + 3 * Y x) / x ^ 4) x := by
    have hnum : HasDerivAt (fun t ↦ 8 * (t * deriv Y t - Y t)) (8 * (x * Y'')) x := by
      have hp := ((hasDerivAt_id x).mul hY2).sub hY1
      have h8 := hp.const_mul (8 : ℝ)
      convert h8 using 1
      · funext _; rfl
      · simp only [id_eq, one_mul, hY1.deriv]
        ring
    have hden : HasDerivAt (fun t : ℝ ↦ t ^ 3) (3 * x ^ 2) x := by
      simpa using hasDerivAt_pow 3 x
    have hq := hnum.div hden (pow_ne_zero 3 hx)
    convert hq using 1
    rw [hY1.deriv]
    field_simp [hx]
    ring
  have hcomp2 : HasDerivAt (G ∘ invG)
      (8 * (x ^ 2 * Y'' - 3 * x * Y' + 3 * Y x) / x ^ 4 * (4 / x)) s₀ := by
    have hinv0 := hinvG_deriv (by positivity : 0 < 8 * s₀)
    rw [hinvG_s0] at hinv0
    have hG' : HasDerivAt G (8 * (x ^ 2 * Y'' - 3 * x * Y' + 3 * Y x) / x ^ 4) (invG s₀) := by
      rw [hinvG_s0]
      exact hG_deriv
    exact hG'.comp s₀ hinv0
  have hCs0 : C s₀ = 2 * Y x / x := by
    have hs := hC_ev.self_of_nhds
    rw [hinvG_s0] at hs
    exact hs
  have hdCs0 : deriv C s₀ = 8 * (x * Y' - Y x) / x ^ 3 := by
    have hs := hdC_ev.self_of_nhds
    rw [hinvG_s0] at hs
    dsimp only [G] at hs
    rw [hY1.deriv] at hs
    exact hs
  have hddCs0 : deriv (fun s ↦ deriv C s) s₀ =
      32 * (x ^ 2 * Y'' - 3 * x * Y' + 3 * Y x) / x ^ 5 := by
    have heq : deriv (fun s ↦ deriv C s) s₀ = deriv (G ∘ invG) s₀ :=
      Filter.EventuallyEq.deriv_eq hdC_ev
    rw [heq, hcomp2.deriv]
    ring
  change deriv (fun s ↦ deriv C s) s₀ =
    deriv C s₀ ^ 2 / C s₀ - deriv C s₀ / s₀ + C s₀ ^ 2 / s₀ + α / s₀ ^ 2 -
      1 / (s₀ ^ 2 * C s₀) at hodeC
  rw [hddCs0, hdCs0, hCs0] at hodeC
  dsimp only [s₀] at hodeC
  have hC_ne : 2 * Y x / x ≠ 0 := div_ne_zero (mul_ne_zero two_ne_zero hY_ne) hx
  field_simp [hx, hY_ne, hC_ne] at hodeC ⊢
  apply mul_left_cancel₀ (mul_ne_zero (by norm_num : (64 : ℝ) ≠ 0) hx)
  linear_combination hodeC


end Papers.arxiv_2603_00391

end
