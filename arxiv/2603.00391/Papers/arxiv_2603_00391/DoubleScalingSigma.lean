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

public import Papers.arxiv_2603_00391.DoubleScalingCoupled

import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Double-Scaled `σ`-Form PDE, Remarks 7–8, and Erratum Witness

Formalizes Theorem 4.3, Remarks 7–8, and the explicit cubic counterexample refuting printed
`\eqref{RR*limeq1}` from Section 4.1 of Lyu--Lyu (`arXiv:2603.00391v1`):

* Theorem 4.3 (`\eqref{HRR*}`, `\eqref{PDEHlargen}`): limiting formula for `H(s₁, s₂)` in
  terms of `(R, R^*)` (`scaledH2_eq_expansion`, `H_doubleScaling_eq`), and second-order
  second-degree PDE for `H` from the `n^{10}` asymptotics of `\eqref{PDEHn}`
  (`sigmaPDE_doubleScaled_expansion`, `sigmaPDE_doubleScaling`).
* Remarks 7–8 (lines 871–890): consistency via `R = -s₁ ∂_{s₁} H`, `R^* = -2 s₂ ∂_{s₂} H`,
  and `s₂ → 0⁺` / Ohyama--Kawamuko--Sakai--Okamoto reductions.
* Explicit cubic witness `(erratumWitnessH, erratumWitnessR, erratumWitnessRStar)` at
  `(α, s₁, s₂) = (1, 2, 1)` proving `coupled_pde1_doubleScaling_printed_erratum`.

## Source correspondence

`pLUEdoubletime.tex` (`arXiv:2603.00391v1`, Section 4.1,
lines 826–891): Theorem 4.3 (`\eqref{HRR*}`–`\eqref{PDEHlargen}`) and Remarks 7–8 (lines
871–890), plus erratum refutation for lines 751–754.

## Formalization Notes

* Theorem 4.2, eq. `\eqref{RR*limeq1}` (lines 751–754 of `arXiv:2603.00391v1`):
  `coupled_pde1_doubleScaling_printed_erratum` exhibits a smooth cubic witness `(H, R, R^*)`
  at `(α, s₁, s₂) = (1, 2, 1)` satisfying `\eqref{PDEHlargen}`, `\eqref{HRR*}`, repaired
  `\eqref{RR*limeq1}`, and `\eqref{RR*limeq2}` where the printed `\eqref{RR*limeq1}`
  evaluates to `4 ≠ 0`.
-/

public section

namespace Papers.arxiv_2603_00391

open Filter Set
open scoped ContDiff Topology

/-! ### Theorem 4.3: Limiting `H` formula and `σ`-form PDE -/

/-- Limiting expression for `H(s₁, s₂)` in terms of `R, R^*` and first partial derivatives of
`R + R^*` (`\eqref{HRR*}`, Theorem 4.3, lines 829–835). -/
@[expose] noncomputable def doubleScaledHExpr (α s₁ s₂ R RStar U₁ U₂ : ℝ) : ℝ :=
  -s₁ * s₂ / R * (s₁ * RStar / (2 * s₂ * R) * U₁ - U₂) ^ 2 +
    (1 / 4 : ℝ) * (s₁ / R * U₁ - 1) ^ 2 - (R + RStar) +
    s₁ ^ 3 * RStar ^ 2 / (16 * s₂ * R ^ 3) -
    (1 / 4 : ℝ) * (s₁ / (2 * R) - α) ^ 2

theorem doubleScaledHExpr_def (α s₁ s₂ R RStar U₁ U₂ : ℝ) :
    doubleScaledHExpr α s₁ s₂ R RStar U₁ U₂ =
      -s₁ * s₂ / R * (s₁ * RStar / (2 * s₂ * R) * U₁ - U₂) ^ 2 +
        (1 / 4 : ℝ) * (s₁ / R * U₁ - 1) ^ 2 - (R + RStar) +
        s₁ ^ 3 * RStar ^ 2 / (16 * s₂ * R ^ 3) -
        (1 / 4 : ℝ) * (s₁ / (2 * R) - α) ^ 2 := rfl

/-- Second-order second-degree PDE operator for `H(s₁, s₂)` (`\eqref{PDEHlargen}`,
Theorem 4.3, lines 840–848). -/
@[expose] noncomputable def doubleScaledSigmaPDE (α s₁ s₂ H H₁ H₂ H₁₁ H₁₂ H₂₁ H₂₂ : ℝ) : ℝ :=
  4 * s₂ * (H₂ * (s₁ * H₁₁ + 2 * s₂ * H₁₂) - H₁ * (2 * s₂ * H₂₂ + s₁ * H₂₁ + H₂)) ^ 2 +
    H₁ * (s₁ * H₁₁ + 2 * s₂ * H₁₂) ^ 2 +
    4 * H₁ ^ 3 * (s₁ * H₁ + 2 * s₂ * H₂ - H) -
    H₁ * (α * H₁ + 1 / 2) ^ 2 - s₂ * H₂ ^ 2

theorem doubleScaledSigmaPDE_def (α s₁ s₂ H H₁ H₂ H₁₁ H₁₂ H₂₁ H₂₂ : ℝ) :
    doubleScaledSigmaPDE α s₁ s₂ H H₁ H₂ H₁₁ H₁₂ H₂₁ H₂₂ =
      4 * s₂ * (H₂ * (s₁ * H₁₁ + 2 * s₂ * H₁₂) - H₁ * (2 * s₂ * H₂₂ + s₁ * H₂₁ + H₂)) ^ 2 +
        H₁ * (s₁ * H₁₁ + 2 * s₂ * H₁₂) ^ 2 +
        4 * H₁ ^ 3 * (s₁ * H₁ + 2 * s₂ * H₂ - H) -
        H₁ * (α * H₁ + 1 / 2) ^ 2 - s₂ * H₂ ^ 2 := rfl


/-- Exact finite-`n` asymptotic decomposition (`H_n = Φ_n + O(n^{-1})`, line 856) of
`\eqref{HnRnRn*D}` under `t₁ = s₁ / (2 n)`, `t₂ = s₂ / (4 n^2)`. -/
theorem scaledH2_eq_expansion (α : ℝ) {n : ℕ} (hn : 1 ≤ n) {s₁ s₂ : ℝ} (hs₁ : s₁ ≠ 0)
    (hs₂ : 0 < s₂) :
    let xn := scaledR2 α n s₁ s₂
    let yn := scaledR2Star α n s₁ s₂
    let U₁ := pderiv1 (scaledR2 α n) s₁ s₂ + pderiv1 (scaledR2Star α n) s₁ s₂
    let U₂ := pderiv2 (scaledR2 α n) s₁ s₂ + pderiv2 (scaledR2Star α n) s₁ s₂
    scaledH2 α n s₁ s₂ =
      doubleScaledHExpr α s₁ s₂ xn yn U₁ U₂ +
        (-α * xn / 2 - α * yn / 2 + s₁ / 4) / (n : ℝ) +
        (-xn ^ 2 / 4 - xn * yn / 2 - yn ^ 2 / 4 + s₂ * xn / (4 * s₁)) / (n : ℝ) ^ 2 := by
  dsimp only
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have ht1 : dsT1 n s₁ ≠ 0 := dsT1_ne_zero hn hs₁
  have ht2 : 0 < dsT2 n s₂ := dsT2_pos hn hs₂
  have hxn : scaledR2 α n s₁ s₂ ≠ 0 := scaledR2_ne_zero α hn hs₁ hs₂
  have hH := H2_eq_R2_R2Star α ht1 ht2 n
  have hs1 := pderiv1_S2_dsScale α hn s₁ hs₂
  have hs2 := pderiv2_S2_dsScale α hn s₁ hs₂
  have hRn := R2_dsScale_eq α hn s₁ s₂
  have hRns := R2Star_dsScale_eq α hn s₁ s₂
  have hSn := S2_dsScale_eq α hn s₁ s₂
  rw [scaledH2_def, hH, hRn, hRns, hSn, hs1, hs2, dsT1_def, dsT2_def, doubleScaledHExpr_def]
  field_simp [hn0, hs₁, hs₂.ne', hxn]
  ring

/-- **Theorem 4.3 (part 1)** (`\eqref{HRR*}`, lines 826–836):
`H(s₁, s₂)` in terms of `R, R^*` and the first partial derivatives of `R + R^*`. -/
theorem H_doubleScaling_eq (α : ℝ) {s₁ s₂ H R RStar x1 x2 y1 y2 : ℝ} (hs₁ : s₁ ≠ 0)
    (hs₂ : 0 < s₂) (hR : R ≠ 0)
    (hH : Tendsto (fun n ↦ scaledH2 α n s₁ s₂) atTop (𝓝 H))
    (hx : Tendsto (fun n ↦ scaledR2 α n s₁ s₂) atTop (𝓝 R))
    (hy : Tendsto (fun n ↦ scaledR2Star α n s₁ s₂) atTop (𝓝 RStar))
    (hx1 : Tendsto (fun n ↦ pderiv1 (scaledR2 α n) s₁ s₂) atTop (𝓝 x1))
    (hx2 : Tendsto (fun n ↦ pderiv2 (scaledR2 α n) s₁ s₂) atTop (𝓝 x2))
    (hy1 : Tendsto (fun n ↦ pderiv1 (scaledR2Star α n) s₁ s₂) atTop (𝓝 y1))
    (hy2 : Tendsto (fun n ↦ pderiv2 (scaledR2Star α n) s₁ s₂) atTop (𝓝 y2)) :
    H = doubleScaledHExpr α s₁ s₂ R RStar (x1 + y1) (x2 + y2) := by
  have hU1 := hx1.add hy1
  have hU2 := hx2.add hy2
  have hmain : Tendsto (fun n ↦ doubleScaledHExpr α s₁ s₂ (scaledR2 α n s₁ s₂)
      (scaledR2Star α n s₁ s₂)
      (pderiv1 (scaledR2 α n) s₁ s₂ + pderiv1 (scaledR2Star α n) s₁ s₂)
      (pderiv2 (scaledR2 α n) s₁ s₂ + pderiv2 (scaledR2Star α n) s₁ s₂)) atTop
      (𝓝 (doubleScaledHExpr α s₁ s₂ R RStar (x1 + y1) (x2 + y2))) := by
    simp only [doubleScaledHExpr_def]
    have ht1 := (((((hU1.const_mul s₁).mul hy).div ((hx.const_mul (2 * s₂)))
      (mul_ne_zero (mul_ne_zero two_ne_zero hs₂.ne') hR)).sub hU2).pow 2).mul
      ((tendsto_const_nhds (x := (1 : ℝ))).div hx hR)
    have ht2 := (((hU1.const_mul s₁).div hx hR).sub (tendsto_const_nhds (x := (1 : ℝ)))).pow 2
      |>.const_mul (1 / 4 : ℝ)
    have ht3 := hx.add hy
    have ht4 := ((hy.pow 2).const_mul (s₁ ^ 3)).div ((hx.pow 3).const_mul (16 * s₂))
      (mul_ne_zero (mul_ne_zero (by norm_num) hs₂.ne') (pow_ne_zero 3 hR))
    have ht5 := ((((tendsto_const_nhds (x := s₁)).div (hx.const_mul 2)
      (mul_ne_zero two_ne_zero hR)).sub (tendsto_const_nhds (x := α))).pow 2).const_mul
      (1 / 4 : ℝ)
    have hlim := (((ht1.const_mul (-s₁ * s₂)).add ht2).sub ht3).add ht4 |>.sub ht5
    convert hlim using 2 with n
    · simp only [Pi.div_apply, div_eq_mul_inv, mul_inv]
      ring
    · simp only [div_eq_mul_inv, mul_inv]
      ring
  have hr1 : Tendsto (fun n ↦ -α * scaledR2 α n s₁ s₂ / 2 -
      α * scaledR2Star α n s₁ s₂ / 2 + s₁ / 4) atTop
      (𝓝 (-α * R / 2 - α * RStar / 2 + s₁ / 4)) :=
    (((hx.const_mul (-α)).div_const 2).sub ((hy.const_mul α).div_const 2)).add tendsto_const_nhds
  have hr2 : Tendsto (fun n ↦ -scaledR2 α n s₁ s₂ ^ 2 / 4 -
      scaledR2 α n s₁ s₂ * scaledR2Star α n s₁ s₂ / 2 -
      scaledR2Star α n s₁ s₂ ^ 2 / 4 + s₂ * scaledR2 α n s₁ s₂ / (4 * s₁)) atTop
      (𝓝 (-R ^ 2 / 4 - R * RStar / 2 - RStar ^ 2 / 4 + s₂ * R / (4 * s₁))) :=
    (((((hx.pow 2).neg.div_const 4).sub ((hx.mul hy).div_const 2)).sub
      ((hy.pow 2).div_const 4)).add ((hx.const_mul s₂).div_const (4 * s₁)))
  have htot := (hmain.add (tendsto_div_nat_pow_zero hr1 (k := 1) le_rfl)).add
    (tendsto_div_nat_pow_zero hr2 (by decide : 1 ≤ 2))
  simp only [pow_one, add_zero] at htot
  have hlim : Tendsto (fun n ↦ scaledH2 α n s₁ s₂) atTop
      (𝓝 (doubleScaledHExpr α s₁ s₂ R RStar (x1 + y1) (x2 + y2))) :=
    htot.congr' (by
      filter_upwards [eventually_ge_atTop 1] with n hn
      exact (scaledH2_eq_expansion α hn hs₁ hs₂).symm)
  exact tendsto_nhds_unique hH hlim

private lemma cubic_sub_sq_poly (l₁ l₂ l₃ l₄ r₂ r₃ r₄ r₅ r₆ N : ℝ) :
    (l₄ * N ^ 4 + l₃ * N ^ 3 + l₂ * N ^ 2 + l₁ * N) ^ 3 -
        (r₆ * N ^ 6 + r₅ * N ^ 5 + r₄ * N ^ 4 + r₃ * N ^ 3 + r₂ * N ^ 2) ^ 2 =
      (l₄ ^ 3 - r₆ ^ 2) * N ^ 12 + (3 * l₄ ^ 2 * l₃ - 2 * r₆ * r₅) * N ^ 11 +
        (3 * l₄ ^ 2 * l₂ + 3 * l₄ * l₃ ^ 2 - 2 * r₆ * r₄ - r₅ ^ 2) * N ^ 10 +
        (3 * l₄ ^ 2 * l₁ + 6 * l₄ * l₃ * l₂ + l₃ ^ 3 - (2 * r₆ * r₃ + 2 * r₅ * r₄)) * N ^ 9 +
        (6 * l₄ * l₃ * l₁ + 3 * l₄ * l₂ ^ 2 + 3 * l₃ ^ 2 * l₂ -
          (2 * r₆ * r₂ + 2 * r₅ * r₃ + r₄ ^ 2)) * N ^ 8 +
        (6 * l₄ * l₂ * l₁ + 3 * l₃ ^ 2 * l₁ + 3 * l₃ * l₂ ^ 2 -
          (2 * r₅ * r₂ + 2 * r₄ * r₃)) * N ^ 7 +
        (3 * l₄ * l₁ ^ 2 + 6 * l₃ * l₂ * l₁ + l₂ ^ 3 - (2 * r₄ * r₂ + r₃ ^ 2)) * N ^ 6 +
        (3 * l₃ * l₁ ^ 2 + 3 * l₂ ^ 2 * l₁ - 2 * r₃ * r₂) * N ^ 5 +
        (3 * l₂ * l₁ ^ 2 - r₂ ^ 2) * N ^ 4 +
        l₁ ^ 3 * N ^ 3 := by
  ring

private lemma cubic_sub_sq_div_N10 (l₁ l₂ l₃ l₄ r₂ r₃ r₄ r₅ r₆ N C₁₀ : ℝ) (hN : N ≠ 0)
    (h12 : l₄ ^ 3 - r₆ ^ 2 = 0)
    (h11 : 3 * l₄ ^ 2 * l₃ - 2 * r₆ * r₅ = 0)
    (h10 : 3 * l₄ ^ 2 * l₂ + 3 * l₄ * l₃ ^ 2 - 2 * r₆ * r₄ - r₅ ^ 2 = C₁₀) :
    ((l₄ * N ^ 4 + l₃ * N ^ 3 + l₂ * N ^ 2 + l₁ * N) ^ 3 -
        (r₆ * N ^ 6 + r₅ * N ^ 5 + r₄ * N ^ 4 + r₃ * N ^ 3 + r₂ * N ^ 2) ^ 2) / N ^ 10 =
      C₁₀ +
        ((3 * l₄ ^ 2 * l₁ + 6 * l₄ * l₃ * l₂ + l₃ ^ 3 - (2 * r₆ * r₃ + 2 * r₅ * r₄)) / N +
          (6 * l₄ * l₃ * l₁ + 3 * l₄ * l₂ ^ 2 + 3 * l₃ ^ 2 * l₂ -
            (2 * r₆ * r₂ + 2 * r₅ * r₃ + r₄ ^ 2)) / N ^ 2 +
          (6 * l₄ * l₂ * l₁ + 3 * l₃ ^ 2 * l₁ + 3 * l₃ * l₂ ^ 2 -
            (2 * r₅ * r₂ + 2 * r₄ * r₃)) / N ^ 3 +
          (3 * l₄ * l₁ ^ 2 + 6 * l₃ * l₂ * l₁ + l₂ ^ 3 - (2 * r₄ * r₂ + r₃ ^ 2)) / N ^ 4 +
          (3 * l₃ * l₁ ^ 2 + 3 * l₂ ^ 2 * l₁ - 2 * r₃ * r₂) / N ^ 5 +
          (3 * l₂ * l₁ ^ 2 - r₂ ^ 2) / N ^ 6 +
          l₁ ^ 3 / N ^ 7) := by
  rw [cubic_sub_sq_poly, h12, h11, h10]
  field_simp [hN]
  ring

/-- Subleading `O(N⁻¹)` remainder in the `N^{10}` asymptotic expansion of `\eqref{PDEHn}` under
double scaling (`q_n n^{10} + O(n^9) = 0`, line 867). -/
noncomputable def sigmaDsRem (α s₁ s₂ φ φ₁ φ₂ φ₁₁ φ₁₂ φ₂₁ φ₂₂ N : ℝ) : ℝ :=
  let B₁ := s₁ * φ₁₁ + 2 * s₂ * φ₁₂
  let B₂ := 2 * s₂ * φ₂₂ + s₁ * φ₂₁ + φ₂
  let E := s₁ * φ₁ + 2 * s₂ * φ₂ - φ
  let l₄ := 16 * φ₁ ^ 2
  let l₃ := 16 * α * φ₁ ^ 2 - 8 * φ₁
  let l₂ := 4 * B₁ ^ 2 + 16 * E * φ₁ ^ 2 - 8 * α * φ₁
  let l₁ := -8 * E * φ₁
  let r₆ := 64 * φ₁ ^ 3
  let r₅ := 96 * α * φ₁ ^ 3 - 48 * φ₁ ^ 2
  let r₄ := 16 * B₁ ^ 2 * φ₁ - 32 * s₂ * (φ₂ * B₁ - φ₁ * B₂) ^ 2 +
    32 * α ^ 2 * φ₁ ^ 3 - 64 * α * φ₁ ^ 2 + 8 * φ₁ + 8 * s₂ * φ₂ ^ 2 + 64 * E * φ₁ ^ 3
  let r₃ := 4 * B₁ ^ 2 * (2 * α * φ₁ - 1) + 16 * s₂ * B₂ * (B₂ * φ₁ - B₁ * φ₂) -
    16 * α ^ 2 * φ₁ ^ 2 + 8 * α * φ₁ + 8 * α * s₂ * φ₂ ^ 2 + 32 * α * E * φ₁ ^ 3 -
    48 * E * φ₁ ^ 2
  let r₂ := 2 * E * (-8 * α * φ₁ ^ 2 + 4 * φ₁ + 4 * s₂ * φ₂ ^ 2)
  (3 * l₄ ^ 2 * l₁ + 6 * l₄ * l₃ * l₂ + l₃ ^ 3 - (2 * r₆ * r₃ + 2 * r₅ * r₄)) / N +
    (6 * l₄ * l₃ * l₁ + 3 * l₄ * l₂ ^ 2 + 3 * l₃ ^ 2 * l₂ -
      (2 * r₆ * r₂ + 2 * r₅ * r₃ + r₄ ^ 2)) / N ^ 2 +
    (6 * l₄ * l₂ * l₁ + 3 * l₃ ^ 2 * l₁ + 3 * l₃ * l₂ ^ 2 -
      (2 * r₅ * r₂ + 2 * r₄ * r₃)) / N ^ 3 +
    (3 * l₄ * l₁ ^ 2 + 6 * l₃ * l₂ * l₁ + l₂ ^ 3 - (2 * r₄ * r₂ + r₃ ^ 2)) / N ^ 4 +
    (3 * l₃ * l₁ ^ 2 + 3 * l₂ ^ 2 * l₁ - 2 * r₃ * r₂) / N ^ 5 +
    (3 * l₂ * l₁ ^ 2 - r₂ ^ 2) / N ^ 6 +
    l₁ ^ 3 / N ^ 7

private lemma sigmaDs_lhs_ring (α φ₁ B₁ E N : ℝ) :
    (2 * N * B₁) ^ 2 + 4 * (N ^ 2 + α * N + E) * (2 * N * φ₁) * (2 * N * φ₁ - 1) =
      (16 * φ₁ ^ 2) * N ^ 4 + (16 * α * φ₁ ^ 2 - 8 * φ₁) * N ^ 3 +
        (4 * B₁ ^ 2 + 16 * E * φ₁ ^ 2 - 8 * α * φ₁) * N ^ 2 + (-8 * E * φ₁) * N := by
  ring

private lemma sigmaDs_rhs_ring (α s₂ φ₁ φ₂ B₁ B₂ E N : ℝ) :
    (2 * N * B₁) ^ 2 * (-8 * s₂ * N ^ 2 * φ₂ ^ 2 + (2 * N + α) * (2 * N * φ₁) - N) +
        2 * s₂ * B₂ *
          ((2 * N * B₁) * (4 * N ^ 2 * φ₂) * (2 * (2 * N * φ₁) - 1) -
            (4 * N ^ 2 * B₂) * (2 * N * φ₁) * (2 * N * φ₁ - 1)) +
        2 * (N ^ 2 + α * N + E) *
          (2 * (2 * N * φ₁) * (2 * N * φ₁ - 1) * ((2 * N + α) * (2 * N * φ₁) - N) +
            4 * s₂ * N ^ 2 * φ₂ ^ 2) =
      (64 * φ₁ ^ 3) * N ^ 6 + (96 * α * φ₁ ^ 3 - 48 * φ₁ ^ 2) * N ^ 5 +
        (16 * B₁ ^ 2 * φ₁ - 32 * s₂ * (φ₂ * B₁ - φ₁ * B₂) ^ 2 +
          32 * α ^ 2 * φ₁ ^ 3 - 64 * α * φ₁ ^ 2 + 8 * φ₁ + 8 * s₂ * φ₂ ^ 2 + 64 * E * φ₁ ^ 3) *
          N ^ 4 +
        (4 * B₁ ^ 2 * (2 * α * φ₁ - 1) + 16 * s₂ * B₂ * (B₂ * φ₁ - B₁ * φ₂) -
          16 * α ^ 2 * φ₁ ^ 2 + 8 * α * φ₁ + 8 * α * s₂ * φ₂ ^ 2 + 32 * α * E * φ₁ ^ 3 -
          48 * E * φ₁ ^ 2) * N ^ 3 +
        (2 * E * (-8 * α * φ₁ ^ 2 + 4 * φ₁ + 4 * s₂ * φ₂ ^ 2)) * N ^ 2 := by
  ring

private lemma sigmaDs_h10_ring (α s₂ φ₁ φ₂ B₁ B₂ E : ℝ) :
    let l₄ := 16 * φ₁ ^ 2
    let l₃ := 16 * α * φ₁ ^ 2 - 8 * φ₁
    let l₂ := 4 * B₁ ^ 2 + 16 * E * φ₁ ^ 2 - 8 * α * φ₁
    let r₆ := 64 * φ₁ ^ 3
    let r₅ := 96 * α * φ₁ ^ 3 - 48 * φ₁ ^ 2
    let r₄ := 16 * B₁ ^ 2 * φ₁ - 32 * s₂ * (φ₂ * B₁ - φ₁ * B₂) ^ 2 +
      32 * α ^ 2 * φ₁ ^ 3 - 64 * α * φ₁ ^ 2 + 8 * φ₁ + 8 * s₂ * φ₂ ^ 2 + 64 * E * φ₁ ^ 3
    3 * l₄ ^ 2 * l₂ + 3 * l₄ * l₃ ^ 2 - 2 * r₆ * r₄ - r₅ ^ 2 =
      1024 * φ₁ ^ 3 *
        (4 * s₂ * (φ₂ * B₁ - φ₁ * B₂) ^ 2 + φ₁ * B₁ ^ 2 + 4 * φ₁ ^ 3 * E -
          φ₁ * (α * φ₁ + 1 / 2) ^ 2 - s₂ * φ₂ ^ 2) := by
  dsimp only
  ring

private lemma sigmaPDE_ds_poly_identity
    (α s₁ s₂ φ φ₁ φ₂ φ₁₁ φ₁₂ φ₂₁ φ₂₂ N : ℝ) (hN : N ≠ 0) :
    let t₁ := s₁ / (2 * N)
    let t₂ := s₂ / (4 * N ^ 2)
    let H₁ := 2 * N * φ₁
    let H₂ := 4 * N ^ 2 * φ₂
    let H₁₁ := 4 * N ^ 2 * φ₁₁
    let H₁₂ := 8 * N ^ 3 * φ₁₂
    let H₂₁ := 8 * N ^ 3 * φ₂₁
    let H₂₂ := 16 * N ^ 4 * φ₂₂
    let β := t₁ * H₁ + 2 * t₂ * H₂ - φ + N * (N + α)
    let b₁ := t₁ * H₁₁ + 2 * t₂ * H₁₂
    let b₂ := t₁ * H₂₁ + 2 * t₂ * H₂₂ + H₂
    ((b₁ ^ 2 + 4 * β * H₁ * (H₁ - 1)) ^ 3 -
        (b₁ ^ 2 * (-2 * t₂ * H₂ ^ 2 + (2 * N + α) * H₁ - N) +
          2 * t₂ * b₂ * (b₁ * H₂ * (2 * H₁ - 1) - b₂ * H₁ * (H₁ - 1)) +
          2 * β * (2 * H₁ * (H₁ - 1) * ((2 * N + α) * H₁ - N) + t₂ * H₂ ^ 2)) ^ 2) / N ^ 10 =
      1024 * φ₁ ^ 3 * doubleScaledSigmaPDE α s₁ s₂ φ φ₁ φ₂ φ₁₁ φ₁₂ φ₂₁ φ₂₂ +
        sigmaDsRem α s₁ s₂ φ φ₁ φ₂ φ₁₁ φ₁₂ φ₂₁ φ₂₂ N := by
  dsimp only
  set B₁ := s₁ * φ₁₁ + 2 * s₂ * φ₁₂
  set B₂ := 2 * s₂ * φ₂₂ + s₁ * φ₂₁ + φ₂
  set E := s₁ * φ₁ + 2 * s₂ * φ₂ - φ
  have hb1 : s₁ / (2 * N) * (4 * N ^ 2 * φ₁₁) + 2 * (s₂ / (4 * N ^ 2)) * (8 * N ^ 3 * φ₁₂) =
      2 * N * B₁ := by dsimp only [B₁]; field_simp [hN]; ring
  have hb2 : s₁ / (2 * N) * (8 * N ^ 3 * φ₂₁) + 2 * (s₂ / (4 * N ^ 2)) * (16 * N ^ 4 * φ₂₂) +
      4 * N ^ 2 * φ₂ = 4 * N ^ 2 * B₂ := by dsimp only [B₂]; field_simp [hN]; ring
  have hβ : s₁ / (2 * N) * (2 * N * φ₁) + 2 * (s₂ / (4 * N ^ 2)) * (4 * N ^ 2 * φ₂) - φ +
      N * (N + α) = N ^ 2 + α * N + E := by dsimp only [E]; field_simp [hN]; ring
  have ht2h : (s₂ / (4 * N ^ 2)) * (4 * N ^ 2 * φ₂) ^ 2 = 4 * s₂ * N ^ 2 * φ₂ ^ 2 := by
    field_simp [hN]
  have h2t2h : -2 * (s₂ / (4 * N ^ 2)) * (4 * N ^ 2 * φ₂) ^ 2 = -8 * s₂ * N ^ 2 * φ₂ ^ 2 := by
    field_simp [hN]; ring
  have h2t2b : 2 * (s₂ / (4 * N ^ 2)) * (4 * N ^ 2 * B₂) = 2 * s₂ * B₂ := by
    field_simp [hN]
  have hL :
      (s₁ / (2 * N) * (4 * N ^ 2 * φ₁₁) + 2 * (s₂ / (4 * N ^ 2)) * (8 * N ^ 3 * φ₁₂)) ^ 2 +
          4 * (s₁ / (2 * N) * (2 * N * φ₁) + 2 * (s₂ / (4 * N ^ 2)) * (4 * N ^ 2 * φ₂) - φ +
            N * (N + α)) * (2 * N * φ₁) * (2 * N * φ₁ - 1) =
        (16 * φ₁ ^ 2) * N ^ 4 + (16 * α * φ₁ ^ 2 - 8 * φ₁) * N ^ 3 +
          (4 * B₁ ^ 2 + 16 * E * φ₁ ^ 2 - 8 * α * φ₁) * N ^ 2 + (-8 * E * φ₁) * N := by
    rw [hb1, hβ]; exact sigmaDs_lhs_ring α φ₁ B₁ E N
  have hR :
      (s₁ / (2 * N) * (4 * N ^ 2 * φ₁₁) + 2 * (s₂ / (4 * N ^ 2)) * (8 * N ^ 3 * φ₁₂)) ^ 2 *
          (-2 * (s₂ / (4 * N ^ 2)) * (4 * N ^ 2 * φ₂) ^ 2 + (2 * N + α) * (2 * N * φ₁) - N) +
        2 * (s₂ / (4 * N ^ 2)) *
          (s₁ / (2 * N) * (8 * N ^ 3 * φ₂₁) + 2 * (s₂ / (4 * N ^ 2)) * (16 * N ^ 4 * φ₂₂) +
            4 * N ^ 2 * φ₂) *
          ((s₁ / (2 * N) * (4 * N ^ 2 * φ₁₁) + 2 * (s₂ / (4 * N ^ 2)) * (8 * N ^ 3 * φ₁₂)) *
              (4 * N ^ 2 * φ₂) * (2 * (2 * N * φ₁) - 1) -
            (s₁ / (2 * N) * (8 * N ^ 3 * φ₂₁) + 2 * (s₂ / (4 * N ^ 2)) * (16 * N ^ 4 * φ₂₂) +
                4 * N ^ 2 * φ₂) * (2 * N * φ₁) * (2 * N * φ₁ - 1)) +
        2 * (s₁ / (2 * N) * (2 * N * φ₁) + 2 * (s₂ / (4 * N ^ 2)) * (4 * N ^ 2 * φ₂) - φ +
            N * (N + α)) *
          (2 * (2 * N * φ₁) * (2 * N * φ₁ - 1) * ((2 * N + α) * (2 * N * φ₁) - N) +
            (s₂ / (4 * N ^ 2)) * (4 * N ^ 2 * φ₂) ^ 2) =
        (64 * φ₁ ^ 3) * N ^ 6 + (96 * α * φ₁ ^ 3 - 48 * φ₁ ^ 2) * N ^ 5 +
          (16 * B₁ ^ 2 * φ₁ - 32 * s₂ * (φ₂ * B₁ - φ₁ * B₂) ^ 2 +
            32 * α ^ 2 * φ₁ ^ 3 - 64 * α * φ₁ ^ 2 + 8 * φ₁ + 8 * s₂ * φ₂ ^ 2 + 64 * E * φ₁ ^ 3) *
            N ^ 4 +
          (4 * B₁ ^ 2 * (2 * α * φ₁ - 1) + 16 * s₂ * B₂ * (B₂ * φ₁ - B₁ * φ₂) -
            16 * α ^ 2 * φ₁ ^ 2 + 8 * α * φ₁ + 8 * α * s₂ * φ₂ ^ 2 + 32 * α * E * φ₁ ^ 3 -
            48 * E * φ₁ ^ 2) * N ^ 3 +
          (2 * E * (-8 * α * φ₁ ^ 2 + 4 * φ₁ + 4 * s₂ * φ₂ ^ 2)) * N ^ 2 := by
    rw [hb1, hb2, hβ, h2t2h, ht2h, h2t2b]
    exact sigmaDs_rhs_ring α s₂ φ₁ φ₂ B₁ B₂ E N
  set l₄ := 16 * φ₁ ^ 2
  set l₃ := 16 * α * φ₁ ^ 2 - 8 * φ₁
  set l₂ := 4 * B₁ ^ 2 + 16 * E * φ₁ ^ 2 - 8 * α * φ₁
  set l₁ := -8 * E * φ₁
  set r₆ := 64 * φ₁ ^ 3
  set r₅ := 96 * α * φ₁ ^ 3 - 48 * φ₁ ^ 2
  set r₄ := 16 * B₁ ^ 2 * φ₁ - 32 * s₂ * (φ₂ * B₁ - φ₁ * B₂) ^ 2 +
    32 * α ^ 2 * φ₁ ^ 3 - 64 * α * φ₁ ^ 2 + 8 * φ₁ + 8 * s₂ * φ₂ ^ 2 + 64 * E * φ₁ ^ 3
  set r₃ := 4 * B₁ ^ 2 * (2 * α * φ₁ - 1) + 16 * s₂ * B₂ * (B₂ * φ₁ - B₁ * φ₂) -
    16 * α ^ 2 * φ₁ ^ 2 + 8 * α * φ₁ + 8 * α * s₂ * φ₂ ^ 2 + 32 * α * E * φ₁ ^ 3 -
    48 * E * φ₁ ^ 2
  set r₂ := 2 * E * (-8 * α * φ₁ ^ 2 + 4 * φ₁ + 4 * s₂ * φ₂ ^ 2)
  have h12 : l₄ ^ 3 - r₆ ^ 2 = 0 := by dsimp only [l₄, r₆]; ring
  have h11 : 3 * l₄ ^ 2 * l₃ - 2 * r₆ * r₅ = 0 := by dsimp only [l₄, l₃, r₆, r₅]; ring
  have h10 : 3 * l₄ ^ 2 * l₂ + 3 * l₄ * l₃ ^ 2 - 2 * r₆ * r₄ - r₅ ^ 2 =
      1024 * φ₁ ^ 3 * doubleScaledSigmaPDE α s₁ s₂ φ φ₁ φ₂ φ₁₁ φ₁₂ φ₂₁ φ₂₂ := by
    rw [doubleScaledSigmaPDE_def]
    exact sigmaDs_h10_ring α s₂ φ₁ φ₂ B₁ B₂ E
  have hpoly := cubic_sub_sq_div_N10 l₁ l₂ l₃ l₄ r₂ r₃ r₄ r₅ r₆ N
    (1024 * φ₁ ^ 3 * doubleScaledSigmaPDE α s₁ s₂ φ φ₁ φ₂ φ₁₁ φ₁₂ φ₂₁ φ₂₂) hN h12 h11 h10
  rw [hL, hR]
  rw [sigmaDsRem]
  exact hpoly

/-- Exact finite-`n` asymptotic decomposition (line 867):
`q_n n^{10} + O(n^9) = 0` after dividing `\eqref{PDEHn}` by `n^{10}` under double scaling. -/
theorem sigmaPDE_doubleScaled_expansion (α : ℝ) {n : ℕ} (hn : 1 ≤ n) {s₁ s₂ : ℝ} (hs₁ : s₁ ≠ 0)
    (hs₂ : 0 < s₂) :
    1024 * pderiv1 (scaledH2 α n) s₁ s₂ ^ 3 *
        doubleScaledSigmaPDE α s₁ s₂ (scaledH2 α n s₁ s₂)
          (pderiv1 (scaledH2 α n) s₁ s₂) (pderiv2 (scaledH2 α n) s₁ s₂)
          (pderiv11 (scaledH2 α n) s₁ s₂) (pderiv12 (scaledH2 α n) s₁ s₂)
          (pderiv21 (scaledH2 α n) s₁ s₂) (pderiv22 (scaledH2 α n) s₁ s₂) +
      sigmaDsRem α s₁ s₂ (scaledH2 α n s₁ s₂)
        (pderiv1 (scaledH2 α n) s₁ s₂) (pderiv2 (scaledH2 α n) s₁ s₂)
        (pderiv11 (scaledH2 α n) s₁ s₂) (pderiv12 (scaledH2 α n) s₁ s₂)
        (pderiv21 (scaledH2 α n) s₁ s₂) (pderiv22 (scaledH2 α n) s₁ s₂) (n : ℝ) = 0 := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have ht1 : dsT1 n s₁ ≠ 0 := dsT1_ne_zero hn hs₁
  have ht2 : 0 < dsT2 n s₂ := dsT2_pos hn hs₂
  have hpde := sigmaPDE_twoTime_H2 α ht1 ht2 n
  dsimp only at hpde
  rw [← scaledH2_def α n s₁ s₂] at hpde
  have hf : ContDiffOn ℝ ∞ (fun s : Fin 2 → ℝ ↦ H2 α (s 0) (s 1) n)
      (ValidParam 2 (by decide)) := contDiffOn_H2 α n
  have h1 := pderiv1_dsScale (f := fun u v ↦ H2 α u v n) hf hn s₁ hs₂
  have h2 := pderiv2_dsScale (f := fun u v ↦ H2 α u v n) hf hn s₁ hs₂
  have h11 := pderiv11_dsScale (f := fun u v ↦ H2 α u v n) hf hn s₁ hs₂
  have h12 := pderiv12_dsScale (f := fun u v ↦ H2 α u v n) hf hn s₁ hs₂
  have h21 := pderiv21_dsScale (f := fun u v ↦ H2 α u v n) hf hn s₁ hs₂
  have h22 := pderiv22_dsScale (f := fun u v ↦ H2 α u v n) hf hn s₁ hs₂
  change pderiv1 (scaledH2 α n) s₁ s₂ = _ at h1
  change pderiv2 (scaledH2 α n) s₁ s₂ = _ at h2
  change pderiv11 (scaledH2 α n) s₁ s₂ = _ at h11
  change pderiv12 (scaledH2 α n) s₁ s₂ = _ at h12
  change pderiv21 (scaledH2 α n) s₁ s₂ = _ at h21
  change pderiv22 (scaledH2 α n) s₁ s₂ = _ at h22
  have h1' : pderiv1 (fun u v ↦ H2 α u v n) (dsT1 n s₁) (dsT2 n s₂) =
      2 * (n : ℝ) * pderiv1 (scaledH2 α n) s₁ s₂ := by rw [h1]; field_simp [hn0]
  have h2' : pderiv2 (fun u v ↦ H2 α u v n) (dsT1 n s₁) (dsT2 n s₂) =
      4 * (n : ℝ) ^ 2 * pderiv2 (scaledH2 α n) s₁ s₂ := by rw [h2]; field_simp [hn0]
  have h11' : pderiv11 (fun u v ↦ H2 α u v n) (dsT1 n s₁) (dsT2 n s₂) =
      4 * (n : ℝ) ^ 2 * pderiv11 (scaledH2 α n) s₁ s₂ := by rw [h11]; field_simp [hn0]
  have h12' : pderiv12 (fun u v ↦ H2 α u v n) (dsT1 n s₁) (dsT2 n s₂) =
      8 * (n : ℝ) ^ 3 * pderiv12 (scaledH2 α n) s₁ s₂ := by rw [h12]; field_simp [hn0]
  have h21' : pderiv21 (fun u v ↦ H2 α u v n) (dsT1 n s₁) (dsT2 n s₂) =
      8 * (n : ℝ) ^ 3 * pderiv21 (scaledH2 α n) s₁ s₂ := by rw [h21]; field_simp [hn0]
  have h22' : pderiv22 (fun u v ↦ H2 α u v n) (dsT1 n s₁) (dsT2 n s₂) =
      16 * (n : ℝ) ^ 4 * pderiv22 (scaledH2 α n) s₁ s₂ := by rw [h22]; field_simp [hn0]
  have hid := sigmaPDE_ds_poly_identity α s₁ s₂ (scaledH2 α n s₁ s₂)
    (pderiv1 (scaledH2 α n) s₁ s₂) (pderiv2 (scaledH2 α n) s₁ s₂)
    (pderiv11 (scaledH2 α n) s₁ s₂) (pderiv12 (scaledH2 α n) s₁ s₂)
    (pderiv21 (scaledH2 α n) s₁ s₂) (pderiv22 (scaledH2 α n) s₁ s₂) (n : ℝ) hn0
  dsimp only at hid
  rw [← dsT1_def n s₁, ← dsT2_def n s₂, ← h1', ← h2', ← h11', ← h12', ← h21', ← h22',
    hpde, sub_self, zero_div] at hid
  exact hid.symm

/-- **Theorem 4.3 (part 2)** (`\eqref{PDEHlargen}`, lines 838–850):
under `t₁ = s₁ / (2 n)`, `t₂ = s₂ / (4 n^2)` with `s₁ ≠ 0`, `0 < s₂`, if `scaledH2` and its
partial derivatives up to order two converge and `∂_{s₁} H ≠ 0`, then `H` satisfies the
second-order second-degree PDE `\eqref{PDEHlargen}`. -/
theorem sigmaPDE_doubleScaling (α : ℝ) {s₁ s₂ H H₁ H₂ H₁₁ H₁₂ H₂₁ H₂₂ : ℝ} (hs₁ : s₁ ≠ 0)
    (hs₂ : 0 < s₂) (hH₁ : H₁ ≠ 0)
    (hH : Tendsto (fun n ↦ scaledH2 α n s₁ s₂) atTop (𝓝 H))
    (hd1 : Tendsto (fun n ↦ pderiv1 (scaledH2 α n) s₁ s₂) atTop (𝓝 H₁))
    (hd2 : Tendsto (fun n ↦ pderiv2 (scaledH2 α n) s₁ s₂) atTop (𝓝 H₂))
    (hd11 : Tendsto (fun n ↦ pderiv11 (scaledH2 α n) s₁ s₂) atTop (𝓝 H₁₁))
    (hd12 : Tendsto (fun n ↦ pderiv12 (scaledH2 α n) s₁ s₂) atTop (𝓝 H₁₂))
    (hd21 : Tendsto (fun n ↦ pderiv21 (scaledH2 α n) s₁ s₂) atTop (𝓝 H₂₁))
    (hd22 : Tendsto (fun n ↦ pderiv22 (scaledH2 α n) s₁ s₂) atTop (𝓝 H₂₂)) :
    doubleScaledSigmaPDE α s₁ s₂ H H₁ H₂ H₁₁ H₁₂ H₂₁ H₂₂ = 0 := by
  have hB₁ : Tendsto (fun n ↦
      s₁ * pderiv11 (scaledH2 α n) s₁ s₂ + 2 * s₂ * pderiv12 (scaledH2 α n) s₁ s₂) atTop
      (𝓝 (s₁ * H₁₁ + 2 * s₂ * H₁₂)) :=
    (hd11.const_mul s₁).add (hd12.const_mul (2 * s₂))
  have hB₂ : Tendsto (fun n ↦
      2 * s₂ * pderiv22 (scaledH2 α n) s₁ s₂ + s₁ * pderiv21 (scaledH2 α n) s₁ s₂ +
        pderiv2 (scaledH2 α n) s₁ s₂) atTop
      (𝓝 (2 * s₂ * H₂₂ + s₁ * H₂₁ + H₂)) :=
    ((hd22.const_mul (2 * s₂)).add (hd21.const_mul s₁)).add hd2
  have hE : Tendsto (fun n ↦
      s₁ * pderiv1 (scaledH2 α n) s₁ s₂ + 2 * s₂ * pderiv2 (scaledH2 α n) s₁ s₂ -
        scaledH2 α n s₁ s₂) atTop
      (𝓝 (s₁ * H₁ + 2 * s₂ * H₂ - H)) :=
    ((hd1.const_mul s₁).add (hd2.const_mul (2 * s₂))).sub hH
  have hpde_lim : Tendsto (fun n ↦ doubleScaledSigmaPDE α s₁ s₂ (scaledH2 α n s₁ s₂)
      (pderiv1 (scaledH2 α n) s₁ s₂) (pderiv2 (scaledH2 α n) s₁ s₂)
      (pderiv11 (scaledH2 α n) s₁ s₂) (pderiv12 (scaledH2 α n) s₁ s₂)
      (pderiv21 (scaledH2 α n) s₁ s₂) (pderiv22 (scaledH2 α n) s₁ s₂)) atTop
      (𝓝 (doubleScaledSigmaPDE α s₁ s₂ H H₁ H₂ H₁₁ H₁₂ H₂₁ H₂₂)) := by
    simp only [doubleScaledSigmaPDE_def]
    have ht1 := (((hd2.mul hB₁).sub (hd1.mul hB₂)).pow 2).const_mul (4 * s₂)
    have ht2 := hd1.mul (hB₁.pow 2)
    have ht3 := ((hd1.pow 3).const_mul 4).mul hE
    have ht4 := hd1.mul (((hd1.const_mul α).add (tendsto_const_nhds (x := (1 / 2 : ℝ)))).pow 2)
    have ht5 := (hd2.pow 2).const_mul s₂
    exact (((ht1.add ht2).add ht3).sub ht4).sub ht5
  have hmain := ((hd1.pow 3).const_mul 1024).mul hpde_lim
  have hl4 : Tendsto (fun n ↦ 16 * pderiv1 (scaledH2 α n) s₁ s₂ ^ 2) atTop
      (𝓝 (16 * H₁ ^ 2)) := (hd1.pow 2).const_mul 16
  have hl3 : Tendsto (fun n ↦ 16 * α * pderiv1 (scaledH2 α n) s₁ s₂ ^ 2 -
      8 * pderiv1 (scaledH2 α n) s₁ s₂) atTop (𝓝 (16 * α * H₁ ^ 2 - 8 * H₁)) :=
    ((hd1.pow 2).const_mul (16 * α)).sub (hd1.const_mul 8)
  have hl2 : Tendsto (fun n ↦
      4 * (s₁ * pderiv11 (scaledH2 α n) s₁ s₂ + 2 * s₂ * pderiv12 (scaledH2 α n) s₁ s₂) ^ 2 +
        16 * (s₁ * pderiv1 (scaledH2 α n) s₁ s₂ + 2 * s₂ * pderiv2 (scaledH2 α n) s₁ s₂ -
          scaledH2 α n s₁ s₂) * pderiv1 (scaledH2 α n) s₁ s₂ ^ 2 -
        8 * α * pderiv1 (scaledH2 α n) s₁ s₂) atTop
      (𝓝 (4 * (s₁ * H₁₁ + 2 * s₂ * H₁₂) ^ 2 + 16 * (s₁ * H₁ + 2 * s₂ * H₂ - H) * H₁ ^ 2 -
        8 * α * H₁)) :=
    (((hB₁.pow 2).const_mul 4).add ((hE.const_mul 16).mul (hd1.pow 2))).sub
      (hd1.const_mul (8 * α))
  have hl1 : Tendsto (fun n ↦
      -8 * (s₁ * pderiv1 (scaledH2 α n) s₁ s₂ + 2 * s₂ * pderiv2 (scaledH2 α n) s₁ s₂ -
        scaledH2 α n s₁ s₂) * pderiv1 (scaledH2 α n) s₁ s₂) atTop
      (𝓝 (-8 * (s₁ * H₁ + 2 * s₂ * H₂ - H) * H₁)) :=
    (hE.const_mul (-8)).mul hd1
  have hr6 : Tendsto (fun n ↦ 64 * pderiv1 (scaledH2 α n) s₁ s₂ ^ 3) atTop
      (𝓝 (64 * H₁ ^ 3)) := (hd1.pow 3).const_mul 64
  have hr5 : Tendsto (fun n ↦ 96 * α * pderiv1 (scaledH2 α n) s₁ s₂ ^ 3 -
      48 * pderiv1 (scaledH2 α n) s₁ s₂ ^ 2) atTop (𝓝 (96 * α * H₁ ^ 3 - 48 * H₁ ^ 2)) :=
    ((hd1.pow 3).const_mul (96 * α)).sub ((hd1.pow 2).const_mul 48)
  have hr4 : Tendsto (fun n ↦
      16 * (s₁ * pderiv11 (scaledH2 α n) s₁ s₂ + 2 * s₂ * pderiv12 (scaledH2 α n) s₁ s₂) ^ 2 *
          pderiv1 (scaledH2 α n) s₁ s₂ -
        32 * s₂ * (pderiv2 (scaledH2 α n) s₁ s₂ *
            (s₁ * pderiv11 (scaledH2 α n) s₁ s₂ + 2 * s₂ * pderiv12 (scaledH2 α n) s₁ s₂) -
          pderiv1 (scaledH2 α n) s₁ s₂ *
            (2 * s₂ * pderiv22 (scaledH2 α n) s₁ s₂ + s₁ * pderiv21 (scaledH2 α n) s₁ s₂ +
              pderiv2 (scaledH2 α n) s₁ s₂)) ^ 2 +
        32 * α ^ 2 * pderiv1 (scaledH2 α n) s₁ s₂ ^ 3 -
        64 * α * pderiv1 (scaledH2 α n) s₁ s₂ ^ 2 + 8 * pderiv1 (scaledH2 α n) s₁ s₂ +
        8 * s₂ * pderiv2 (scaledH2 α n) s₁ s₂ ^ 2 +
        64 * (s₁ * pderiv1 (scaledH2 α n) s₁ s₂ + 2 * s₂ * pderiv2 (scaledH2 α n) s₁ s₂ -
          scaledH2 α n s₁ s₂) * pderiv1 (scaledH2 α n) s₁ s₂ ^ 3) atTop
      (𝓝 (16 * (s₁ * H₁₁ + 2 * s₂ * H₁₂) ^ 2 * H₁ -
        32 * s₂ * (H₂ * (s₁ * H₁₁ + 2 * s₂ * H₁₂) -
          H₁ * (2 * s₂ * H₂₂ + s₁ * H₂₁ + H₂)) ^ 2 +
        32 * α ^ 2 * H₁ ^ 3 - 64 * α * H₁ ^ 2 + 8 * H₁ + 8 * s₂ * H₂ ^ 2 +
        64 * (s₁ * H₁ + 2 * s₂ * H₂ - H) * H₁ ^ 3)) :=
    ((((((((hB₁.pow 2).const_mul 16).mul hd1).sub
      ((((hd2.mul hB₁).sub (hd1.mul hB₂)).pow 2).const_mul (32 * s₂))).add
      ((hd1.pow 3).const_mul (32 * α ^ 2))).sub ((hd1.pow 2).const_mul (64 * α))).add
      (hd1.const_mul 8)).add ((hd2.pow 2).const_mul (8 * s₂))).add
      ((hE.const_mul 64).mul (hd1.pow 3))
  have hr3 : Tendsto (fun n ↦
      4 * (s₁ * pderiv11 (scaledH2 α n) s₁ s₂ + 2 * s₂ * pderiv12 (scaledH2 α n) s₁ s₂) ^ 2 *
          (2 * α * pderiv1 (scaledH2 α n) s₁ s₂ - 1) +
        16 * s₂ * (2 * s₂ * pderiv22 (scaledH2 α n) s₁ s₂ + s₁ * pderiv21 (scaledH2 α n) s₁ s₂ +
            pderiv2 (scaledH2 α n) s₁ s₂) *
          ((2 * s₂ * pderiv22 (scaledH2 α n) s₁ s₂ + s₁ * pderiv21 (scaledH2 α n) s₁ s₂ +
              pderiv2 (scaledH2 α n) s₁ s₂) * pderiv1 (scaledH2 α n) s₁ s₂ -
            (s₁ * pderiv11 (scaledH2 α n) s₁ s₂ + 2 * s₂ * pderiv12 (scaledH2 α n) s₁ s₂) *
              pderiv2 (scaledH2 α n) s₁ s₂) -
        16 * α ^ 2 * pderiv1 (scaledH2 α n) s₁ s₂ ^ 2 + 8 * α * pderiv1 (scaledH2 α n) s₁ s₂ +
        8 * α * s₂ * pderiv2 (scaledH2 α n) s₁ s₂ ^ 2 +
        32 * α * (s₁ * pderiv1 (scaledH2 α n) s₁ s₂ + 2 * s₂ * pderiv2 (scaledH2 α n) s₁ s₂ -
          scaledH2 α n s₁ s₂) * pderiv1 (scaledH2 α n) s₁ s₂ ^ 3 -
        48 * (s₁ * pderiv1 (scaledH2 α n) s₁ s₂ + 2 * s₂ * pderiv2 (scaledH2 α n) s₁ s₂ -
          scaledH2 α n s₁ s₂) * pderiv1 (scaledH2 α n) s₁ s₂ ^ 2) atTop
      (𝓝 (4 * (s₁ * H₁₁ + 2 * s₂ * H₁₂) ^ 2 * (2 * α * H₁ - 1) +
        16 * s₂ * (2 * s₂ * H₂₂ + s₁ * H₂₁ + H₂) *
          ((2 * s₂ * H₂₂ + s₁ * H₂₁ + H₂) * H₁ - (s₁ * H₁₁ + 2 * s₂ * H₁₂) * H₂) -
        16 * α ^ 2 * H₁ ^ 2 + 8 * α * H₁ + 8 * α * s₂ * H₂ ^ 2 +
        32 * α * (s₁ * H₁ + 2 * s₂ * H₂ - H) * H₁ ^ 3 -
        48 * (s₁ * H₁ + 2 * s₂ * H₂ - H) * H₁ ^ 2)) :=
    ((((((((hB₁.pow 2).const_mul 4).mul ((hd1.const_mul (2 * α)).sub tendsto_const_nhds)).add
      ((hB₂.const_mul (16 * s₂)).mul ((hB₂.mul hd1).sub (hB₁.mul hd2)))).sub
      ((hd1.pow 2).const_mul (16 * α ^ 2))).add (hd1.const_mul (8 * α))).add
      ((hd2.pow 2).const_mul (8 * α * s₂))).add
      ((hE.const_mul (32 * α)).mul (hd1.pow 3))).sub ((hE.const_mul 48).mul (hd1.pow 2))
  have hr2 : Tendsto (fun n ↦
      2 * (s₁ * pderiv1 (scaledH2 α n) s₁ s₂ + 2 * s₂ * pderiv2 (scaledH2 α n) s₁ s₂ -
          scaledH2 α n s₁ s₂) *
        (-8 * α * pderiv1 (scaledH2 α n) s₁ s₂ ^ 2 + 4 * pderiv1 (scaledH2 α n) s₁ s₂ +
          4 * s₂ * pderiv2 (scaledH2 α n) s₁ s₂ ^ 2)) atTop
      (𝓝 (2 * (s₁ * H₁ + 2 * s₂ * H₂ - H) * (-8 * α * H₁ ^ 2 + 4 * H₁ + 4 * s₂ * H₂ ^ 2))) :=
    (hE.const_mul 2).mul
      ((((hd1.pow 2).const_mul (-8 * α)).add (hd1.const_mul 4)).add
        ((hd2.pow 2).const_mul (4 * s₂)))
  have hc9 := (((((hl4.pow 2).const_mul 3).mul hl1).add
    (((hl4.const_mul 6).mul hl3).mul hl2)).add (hl3.pow 3)).sub
    (((hr6.const_mul 2).mul hr3).add ((hr5.const_mul 2).mul hr4))
  have hc8 := (((((hl4.const_mul 6).mul hl3).mul hl1).add ((hl4.const_mul 3).mul (hl2.pow 2))).add
    (((hl3.pow 2).const_mul 3).mul hl2)).sub
    ((((hr6.const_mul 2).mul hr2).add ((hr5.const_mul 2).mul hr3)).add (hr4.pow 2))
  have hc7 := (((((hl4.const_mul 6).mul hl2).mul hl1).add
    (((hl3.pow 2).const_mul 3).mul hl1)).add (((hl3.const_mul 3).mul (hl2.pow 2)))).sub
    (((hr5.const_mul 2).mul hr2).add ((hr4.const_mul 2).mul hr3))
  have hc6 := (((((hl4.const_mul 3).mul (hl1.pow 2)).add
    (((hl3.const_mul 6).mul hl2).mul hl1)).add (hl2.pow 3))).sub
    (((hr4.const_mul 2).mul hr2).add (hr3.pow 2))
  have hc5 := ((((hl3.const_mul 3).mul (hl1.pow 2)).add
    (((hl2.pow 2).const_mul 3).mul hl1))).sub ((hr3.const_mul 2).mul hr2)
  have hc4 := ((hl2.const_mul 3).mul (hl1.pow 2)).sub (hr2.pow 2)
  have hc3 := hl1.pow 3
  have hrem : Tendsto (fun n ↦ sigmaDsRem α s₁ s₂ (scaledH2 α n s₁ s₂)
      (pderiv1 (scaledH2 α n) s₁ s₂) (pderiv2 (scaledH2 α n) s₁ s₂)
      (pderiv11 (scaledH2 α n) s₁ s₂) (pderiv12 (scaledH2 α n) s₁ s₂)
      (pderiv21 (scaledH2 α n) s₁ s₂) (pderiv22 (scaledH2 α n) s₁ s₂) (n : ℝ)) atTop (𝓝 0) := by
    have hsum := ((((((tendsto_div_nat_pow_zero hc9 (k := 1) le_rfl).add
      (tendsto_div_nat_pow_zero hc8 (by decide : 1 ≤ 2))).add
      (tendsto_div_nat_pow_zero hc7 (by decide : 1 ≤ 3))).add
      (tendsto_div_nat_pow_zero hc6 (by decide : 1 ≤ 4))).add
      (tendsto_div_nat_pow_zero hc5 (by decide : 1 ≤ 5))).add
      (tendsto_div_nat_pow_zero hc4 (by decide : 1 ≤ 6))).add
      (tendsto_div_nat_pow_zero hc3 (by decide : 1 ≤ 7))
    simp only [pow_one, add_zero] at hsum
    refine hsum.congr' ?_
    filter_upwards with n
    simp only [sigmaDsRem]
  have htot := hmain.add hrem
  rw [add_zero] at htot
  have hzero : Tendsto (fun n ↦
      1024 * pderiv1 (scaledH2 α n) s₁ s₂ ^ 3 *
          doubleScaledSigmaPDE α s₁ s₂ (scaledH2 α n s₁ s₂)
            (pderiv1 (scaledH2 α n) s₁ s₂) (pderiv2 (scaledH2 α n) s₁ s₂)
            (pderiv11 (scaledH2 α n) s₁ s₂) (pderiv12 (scaledH2 α n) s₁ s₂)
            (pderiv21 (scaledH2 α n) s₁ s₂) (pderiv22 (scaledH2 α n) s₁ s₂) +
        sigmaDsRem α s₁ s₂ (scaledH2 α n s₁ s₂)
          (pderiv1 (scaledH2 α n) s₁ s₂) (pderiv2 (scaledH2 α n) s₁ s₂)
          (pderiv11 (scaledH2 α n) s₁ s₂) (pderiv12 (scaledH2 α n) s₁ s₂)
          (pderiv21 (scaledH2 α n) s₁ s₂) (pderiv22 (scaledH2 α n) s₁ s₂) (n : ℝ))
      atTop (𝓝 0) :=
    tendsto_const_nhds.congr' (by
      filter_upwards [eventually_ge_atTop 1] with n hn
      exact (sigmaPDE_doubleScaled_expansion α hn hs₁ hs₂).symm)
  have hprod := tendsto_nhds_unique htot hzero
  exact (mul_eq_zero.mp hprod).resolve_left (mul_ne_zero (by norm_num) (pow_ne_zero 3 hH₁))

/-- **Remark 7** (lines 871–872): substituting `R = -s₁ ∂_{s₁} H` (`R ≠ 0`),
`R^* = -2 s₂ ∂_{s₂} H`, and their first-order partial derivatives (`pderiv12 = pderiv21`) into
`\eqref{HRR*}` yields `\eqref{PDEHlargen}`. -/
theorem H_and_RRStar_to_sigmaPDE_doubleScaling (α : ℝ) {s₁ s₂ : ℝ} (hs₁ : s₁ ≠ 0) (hs₂ : s₂ ≠ 0)
    {H H₁ H₂ H₁₁ H₁₂ H₂₁ H₂₂ : ℝ} (hH₁ : H₁ ≠ 0) (hsch : H₁₂ = H₂₁)
    (hHRR :
      let R := -s₁ * H₁
      let RStar := -2 * s₂ * H₂
      let U₁ := -H₁ - s₁ * H₁₁ - 2 * s₂ * H₁₂
      let U₂ := -s₁ * H₂₁ - 2 * H₂ - 2 * s₂ * H₂₂
      H = doubleScaledHExpr α s₁ s₂ R RStar U₁ U₂) :
    doubleScaledSigmaPDE α s₁ s₂ H H₁ H₂ H₁₁ H₁₂ H₂₁ H₂₂ = 0 := by
  dsimp only at hHRR
  rw [doubleScaledHExpr_def] at hHRR
  rw [doubleScaledSigmaPDE_def]
  subst hsch
  have hR : -s₁ * H₁ ≠ 0 := mul_ne_zero (neg_ne_zero.mpr hs₁) hH₁
  field_simp [hs₁, hs₂, hH₁, hR] at hHRR ⊢
  linear_combination (-1 / 16 : ℝ) * hHRR

/-- **Remark 8 (part 1a, eq. (2.19) of Chen--Chen 2015, `s₂`-independent case)** (lines 874–880):
when `H` is independent of `s₂` (`H₂ = H₁₂ = H₂₁ = H₂₂ = 0`), `\eqref{PDEHlargen}` reduces
for arbitrary `s₂ : ℝ` to `(s₁ H'')^2 + 4 (H')^2 (s₁ H' - H) - (α H' + 1/2)^2 = 0` whenever
`H' ≠ 0`. -/
theorem sigmaPDE_doubleScaling_s2_zero {α s₁ s₂ H H₁ H₁₁ : ℝ} (hH₁ : H₁ ≠ 0)
    (hpde : doubleScaledSigmaPDE α s₁ s₂ H H₁ 0 H₁₁ 0 0 0 = 0) :
    (s₁ * H₁₁) ^ 2 + 4 * H₁ ^ 2 * (s₁ * H₁ - H) - (α * H₁ + 1 / 2) ^ 2 = 0 := by
  rw [doubleScaledSigmaPDE_def] at hpde
  have hprod : H₁ * ((s₁ * H₁₁) ^ 2 + 4 * H₁ ^ 2 * (s₁ * H₁ - H) - (α * H₁ + 1 / 2) ^ 2) = 0 := by
    linear_combination hpde
  exact (mul_eq_zero.mp hprod).resolve_left hH₁

/-- **Remark 8 (part 1b, eq. (2.19) of Chen--Chen 2015, `s₂ → 0⁺` limit)** (lines 874–880):
as `s₂ → 0⁺` along solutions of `\eqref{PDEHlargen}` with `H → H₀`, `H₁ → H₁₀ ≠ 0`,
`H₁₁ → H₁₁₀`, and arbitrary finite limits for `H₂, H₁₂, H₂₁, H₂₂`, we obtain
`(s₁ H₁₁₀)^2 + 4 H₁₀^2 (s₁ H₁₀ - H₀) - (α H₁₀ + 1/2)^2 = 0`. -/
theorem sigmaPDE_doubleScaling_s2_tendsto_zero (α s₁ : ℝ)
    {H H₁ H₂ H₁₁ H₁₂ H₂₁ H₂₂ : ℝ → ℝ}
    {H₀ H₁₀ H₂₀ H₁₁₀ H₁₂₀ H₂₁₀ H₂₂₀ : ℝ} (hH₁₀ : H₁₀ ≠ 0)
    (hpde : ∀ᶠ s₂ in 𝓝[>] (0 : ℝ),
      doubleScaledSigmaPDE α s₁ s₂ (H s₂) (H₁ s₂) (H₂ s₂)
        (H₁₁ s₂) (H₁₂ s₂) (H₂₁ s₂) (H₂₂ s₂) = 0)
    (hH : Tendsto H (𝓝[>] 0) (𝓝 H₀))
    (hH1 : Tendsto H₁ (𝓝[>] 0) (𝓝 H₁₀))
    (hH2 : Tendsto H₂ (𝓝[>] 0) (𝓝 H₂₀))
    (hH11 : Tendsto H₁₁ (𝓝[>] 0) (𝓝 H₁₁₀))
    (hH12 : Tendsto H₁₂ (𝓝[>] 0) (𝓝 H₁₂₀))
    (hH21 : Tendsto H₂₁ (𝓝[>] 0) (𝓝 H₂₁₀))
    (hH22 : Tendsto H₂₂ (𝓝[>] 0) (𝓝 H₂₂₀)) :
    (s₁ * H₁₁₀) ^ 2 + 4 * H₁₀ ^ 2 * (s₁ * H₁₀ - H₀) - (α * H₁₀ + 1 / 2) ^ 2 = 0 := by
  have hid : Tendsto (fun s₂ : ℝ ↦ s₂) (𝓝[>] 0) (𝓝 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have hdx : Tendsto (fun s₂ ↦ s₁ * H₁₁ s₂ + 2 * s₂ * H₁₂ s₂) (𝓝[>] 0) (𝓝 (s₁ * H₁₁₀)) := by
    simpa using (hH11.const_mul s₁).add ((hid.const_mul 2).mul hH12)
  have hdy : Tendsto (fun s₂ ↦ 2 * s₂ * H₂₂ s₂ + s₁ * H₂₁ s₂ + H₂ s₂) (𝓝[>] 0)
      (𝓝 (s₁ * H₂₁₀ + H₂₀)) := by
    simpa using (((hid.const_mul 2).mul hH22).add (hH21.const_mul s₁)).add hH2
  have ht1 : Tendsto (fun s₂ ↦
      4 * s₂ * (H₂ s₂ * (s₁ * H₁₁ s₂ + 2 * s₂ * H₁₂ s₂) -
        H₁ s₂ * (2 * s₂ * H₂₂ s₂ + s₁ * H₂₁ s₂ + H₂ s₂)) ^ 2) (𝓝[>] 0) (𝓝 0) := by
    simpa using (hid.const_mul 4).mul (((hH2.mul hdx).sub (hH1.mul hdy)).pow 2)
  have ht2 : Tendsto (fun s₂ ↦ H₁ s₂ * (s₁ * H₁₁ s₂ + 2 * s₂ * H₁₂ s₂) ^ 2) (𝓝[>] 0)
      (𝓝 (H₁₀ * (s₁ * H₁₁₀) ^ 2)) := hH1.mul (hdx.pow 2)
  have ht3 : Tendsto (fun s₂ ↦ 4 * H₁ s₂ ^ 3 * (s₁ * H₁ s₂ + 2 * s₂ * H₂ s₂ - H s₂))
      (𝓝[>] 0) (𝓝 (4 * H₁₀ ^ 3 * (s₁ * H₁₀ - H₀))) := by
    simpa using ((hH1.pow 3).const_mul 4).mul
      (((hH1.const_mul s₁).add ((hid.const_mul 2).mul hH2)).sub hH)
  have ht4 : Tendsto (fun s₂ ↦ H₁ s₂ * (α * H₁ s₂ + 1 / 2) ^ 2) (𝓝[>] 0)
      (𝓝 (H₁₀ * (α * H₁₀ + 1 / 2) ^ 2)) :=
    hH1.mul (((hH1.const_mul α).add tendsto_const_nhds).pow 2)
  have ht5 : Tendsto (fun s₂ ↦ s₂ * H₂ s₂ ^ 2) (𝓝[>] 0) (𝓝 0) := by
    simpa using hid.mul (hH2.pow 2)
  have htot := (((ht1.add ht2).add ht3).sub ht4).sub ht5
  simp only [zero_add, sub_zero] at htot
  have hzero : Tendsto (fun s₂ ↦
      doubleScaledSigmaPDE α s₁ s₂ (H s₂) (H₁ s₂) (H₂ s₂)
        (H₁₁ s₂) (H₁₂ s₂) (H₂₁ s₂) (H₂₂ s₂)) (𝓝[>] 0) (𝓝 0) :=
    tendsto_const_nhds.congr' (hpde.mono fun _ h ↦ h.symm)
  have heq := tendsto_nhds_unique (htot.congr' (by
    filter_upwards with s₂; rw [doubleScaledSigmaPDE_def])) hzero
  have hprod : H₁₀ * ((s₁ * H₁₁₀) ^ 2 + 4 * H₁₀ ^ 2 * (s₁ * H₁₀ - H₀) -
      (α * H₁₀ + 1 / 2) ^ 2) = 0 := by linear_combination heq
  exact (mul_eq_zero.mp hprod).resolve_left hH₁₀

/-- **Remark 8 (part 2, eq. (2.20) of Chen--Chen 2015)** (lines 881–890):
as `s₂ → 0⁺` with `H → H₀`, `R → R₀ ≠ 0`, `R^* → 0`, `R^* / (2 s₂) → c`, and `U₁ → dR`,
`U₂ → d2U`, `\eqref{HRR*}` reduces to
`H₀ = (1 / 4) (s₁ R₀' / R₀ - 1)^2 - R₀ - (1 / 4) (s₁ / (2 R₀) - α)^2`. -/
theorem H_doubleScaling_s2_zero (α s₁ : ℝ) {H R RStar U₁ U₂ : ℝ → ℝ}
    {H₀ R₀ dR d2U c : ℝ} (hR₀ : R₀ ≠ 0)
    (hH₀ : Tendsto H (𝓝[>] 0) (𝓝 H₀))
    (hH : ∀ᶠ s₂ in 𝓝[>] (0 : ℝ),
      H s₂ = doubleScaledHExpr α s₁ s₂ (R s₂) (RStar s₂) (U₁ s₂) (U₂ s₂))
    (hR : Tendsto R (𝓝[>] 0) (𝓝 R₀))
    (hRs : Tendsto RStar (𝓝[>] 0) (𝓝 0))
    (hc : Tendsto (fun s₂ ↦ RStar s₂ / (2 * s₂)) (𝓝[>] 0) (𝓝 c))
    (hU1 : Tendsto U₁ (𝓝[>] 0) (𝓝 dR))
    (hU2 : Tendsto U₂ (𝓝[>] 0) (𝓝 d2U)) :
    H₀ = (1 / 4 : ℝ) * (s₁ * dR / R₀ - 1) ^ 2 - R₀ - (1 / 4 : ℝ) * (s₁ / (2 * R₀) - α) ^ 2 := by
  have hid : Tendsto (fun s₂ : ℝ ↦ s₂) (𝓝[>] 0) (𝓝 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have ht1 : Tendsto (fun s₂ ↦
      -s₁ * s₂ / R s₂ * (s₁ * RStar s₂ / (2 * s₂ * R s₂) * U₁ s₂ - U₂ s₂) ^ 2)
      (𝓝[>] 0) (𝓝 0) := by
    have hrew : (fun s₂ ↦
        -s₁ * s₂ / R s₂ * (s₁ * RStar s₂ / (2 * s₂ * R s₂) * U₁ s₂ - U₂ s₂) ^ 2) =ᶠ[𝓝[>] 0]
        fun s₂ ↦ (-s₁ * s₂ / R s₂) *
          (s₁ * (RStar s₂ / (2 * s₂)) / R s₂ * U₁ s₂ - U₂ s₂) ^ 2 := by
      filter_upwards [self_mem_nhdsWithin] with s₂ _
      ring
    have hlim : Tendsto (fun s₂ ↦ (-s₁ * s₂ / R s₂) *
        (s₁ * (RStar s₂ / (2 * s₂)) / R s₂ * U₁ s₂ - U₂ s₂) ^ 2) (𝓝[>] 0) (𝓝 0) := by
      simpa using ((hid.const_mul (-s₁)).div hR hR₀).mul
        (((((hc.const_mul s₁).div hR hR₀).mul hU1).sub hU2).pow 2)
    exact hlim.congr' hrew.symm
  have ht2 : Tendsto (fun s₂ ↦ (1 / 4 : ℝ) * (s₁ / R s₂ * U₁ s₂ - 1) ^ 2)
      (𝓝[>] 0) (𝓝 ((1 / 4 : ℝ) * (s₁ * dR / R₀ - 1) ^ 2)) := by
    have hlim := ((((tendsto_const_nhds (x := s₁)).div hR hR₀).mul hU1).sub
      (tendsto_const_nhds (x := (1 : ℝ)))).pow 2 |>.const_mul (1 / 4 : ℝ)
    convert hlim using 2
    ring
  have ht3 : Tendsto (fun s₂ ↦ R s₂ + RStar s₂) (𝓝[>] 0) (𝓝 R₀) := by
    simpa using hR.add hRs
  have ht4 : Tendsto (fun s₂ ↦ s₁ ^ 3 * RStar s₂ ^ 2 / (16 * s₂ * R s₂ ^ 3))
      (𝓝[>] 0) (𝓝 0) := by
    have hrew : (fun s₂ ↦ s₁ ^ 3 * RStar s₂ ^ 2 / (16 * s₂ * R s₂ ^ 3)) =ᶠ[𝓝[>] 0]
        fun s₂ ↦ (s₁ ^ 3 / 4) * s₂ * ((RStar s₂ / (2 * s₂)) ^ 2 / R s₂ ^ 3) := by
      filter_upwards [self_mem_nhdsWithin] with s₂ (hs₂ : 0 < s₂)
      field_simp [hs₂.ne']
      ring
    have hlim : Tendsto (fun s₂ ↦ (s₁ ^ 3 / 4) * s₂ * ((RStar s₂ / (2 * s₂)) ^ 2 / R s₂ ^ 3))
        (𝓝[>] 0) (𝓝 0) := by
      simpa using (hid.const_mul (s₁ ^ 3 / 4)).mul ((hc.pow 2).div (hR.pow 3) (pow_ne_zero 3 hR₀))
    exact hlim.congr' hrew.symm
  have ht5 : Tendsto (fun s₂ ↦ (1 / 4 : ℝ) * (s₁ / (2 * R s₂) - α) ^ 2)
      (𝓝[>] 0) (𝓝 ((1 / 4 : ℝ) * (s₁ / (2 * R₀) - α) ^ 2)) :=
    ((((tendsto_const_nhds (x := s₁)).div (hR.const_mul 2) (mul_ne_zero two_ne_zero hR₀)).sub
      (tendsto_const_nhds (x := α))).pow 2).const_mul (1 / 4 : ℝ)
  have htot := (((ht1.add ht2).sub ht3).add ht4).sub ht5
  simp only [zero_add, add_zero] at htot
  have hH_lim : Tendsto H (𝓝[>] 0)
      (𝓝 ((1 / 4 : ℝ) * (s₁ * dR / R₀ - 1) ^ 2 - R₀ - (1 / 4 : ℝ) * (s₁ / (2 * R₀) - α) ^ 2)) :=
    htot.congr' (hH.mono fun s₂ hs₂ ↦ by rw [hs₂, doubleScaledHExpr_def])
  exact tendsto_nhds_unique hH₀ hH_lim

/-- **Remark 8 (Ohyama--Kawamuko--Sakai--Okamoto equation, line 881)**: under the rescaled shift
`g(s) = H(2 s, 0) - α^2 / 4`, the `s₂ → 0⁺` `σ`-form equation `(2.19)` transforms into
`(s g'')^2 + 4 (g')^2 (s g' - g) - 2 α^2 (g')^2 - 2 α g' - 1 = 0`. -/
theorem ohyama_painleve_III_shift_eq {α s g₀ g₁ g₁₁ : ℝ}
    (hode :
      let s₁ := 2 * s
      let H₀ := g₀ + α ^ 2 / 4
      let H₁ := g₁ / 2
      let H₁₁ := g₁₁ / 4
      (s₁ * H₁₁) ^ 2 + 4 * H₁ ^ 2 * (s₁ * H₁ - H₀) - (α * H₁ + 1 / 2) ^ 2 = 0) :
    (s * g₁₁) ^ 2 + 4 * g₁ ^ 2 * (s * g₁ - g₀) - 2 * α ^ 2 * g₁ ^ 2 - 2 * α * g₁ - 1 = 0 := by
  dsimp only at hode
  linear_combination 4 * hode


/-! ### Explicit cubic counterexample for printed `\eqref{RR*limeq1}` -/

/-- Explicit cubic witness `H(u, v)` around `(s₁, s₂) = (2, 1)` used to refute printed
`\eqref{RR*limeq1}`. -/
noncomputable def erratumWitnessH (u v : ℝ) : ℝ :=
  -5 / 4 - (u - 2) / 2 - (v - 1) / 2 - (u - 2) ^ 2 / 8 -
    5 * (u - 2) ^ 3 / 48 - 5 * (v - 1) ^ 3 / 48

/-- Associated `R(u, v) = -u ∂_u H(u, v)` for `erratumWitnessH`. -/
noncomputable def erratumWitnessR (u v : ℝ) : ℝ := -u * pderiv1 erratumWitnessH u v

/-- Associated `R^*(u, v) = -2 v ∂_v H(u, v)` for `erratumWitnessH`. -/
noncomputable def erratumWitnessRStar (u v : ℝ) : ℝ := -2 * v * pderiv2 erratumWitnessH u v

private lemma pderiv1_erratumWitnessH (u v : ℝ) :
    pderiv1 erratumWitnessH u v = -1 / 2 - (u - 2) / 4 - 5 * (u - 2) ^ 2 / 16 := by
  have hf : HasDerivAt (fun x ↦ erratumWitnessH x v)
      (-1 / 2 - (u - 2) / 4 - 5 * (u - 2) ^ 2 / 16) u := by
    have hsub : HasDerivAt (fun x : ℝ ↦ x - 2) 1 u := (hasDerivAt_id u).sub_const 2
    have h2 : HasDerivAt (fun x : ℝ ↦ (x - 2) ^ 2 / 8) ((u - 2) / 4) u := by
      have hp := (HasDerivAt.pow hsub 2).div_const 8
      convert hp using 1; ring
    have h3 : HasDerivAt (fun x : ℝ ↦ 5 * (x - 2) ^ 3 / 48) (5 * (u - 2) ^ 2 / 16) u := by
      have hp := ((HasDerivAt.pow hsub 3).const_mul 5).div_const 48
      convert hp using 1; ring
    have hlin : HasDerivAt (fun x : ℝ ↦ -5 / 4 - (x - 2) / 2 - (v - 1) / 2) (-1 / 2) u := by
      have hl := ((hasDerivAt_const u (-5 / 4)).sub (hsub.div_const 2)).sub_const ((v - 1) / 2)
      convert hl using 1; ring
    have htot := ((hlin.sub h2).sub h3).sub_const (5 * (v - 1) ^ 3 / 48)
    convert htot using 1
    funext x; dsimp [erratumWitnessH]
  exact hf.deriv

private lemma pderiv2_erratumWitnessH (u v : ℝ) :
    pderiv2 erratumWitnessH u v = -1 / 2 - 5 * (v - 1) ^ 2 / 16 := by
  have hf : HasDerivAt (fun y ↦ erratumWitnessH u y) (-1 / 2 - 5 * (v - 1) ^ 2 / 16) v := by
    have hsub : HasDerivAt (fun y : ℝ ↦ y - 1) 1 v := (hasDerivAt_id v).sub_const 1
    have h3 : HasDerivAt (fun y : ℝ ↦ 5 * (y - 1) ^ 3 / 48) (5 * (v - 1) ^ 2 / 16) v := by
      have hp := ((HasDerivAt.pow hsub 3).const_mul 5).div_const 48
      convert hp using 1; ring
    have hlin : HasDerivAt
        (fun y : ℝ ↦ -5 / 4 - (u - 2) / 2 - (y - 1) / 2 - (u - 2) ^ 2 / 8 - 5 * (u - 2) ^ 3 / 48)
        (-1 / 2) v := by
      have hl := ((((hasDerivAt_const v (-5 / 4 - (u - 2) / 2)).sub (hsub.div_const 2)).sub_const
        ((u - 2) ^ 2 / 8)).sub_const (5 * (u - 2) ^ 3 / 48))
      convert hl using 1; ring
    have htot := hlin.sub h3
    convert htot using 1
    funext y; dsimp [erratumWitnessH]
  exact hf.deriv

/-- **Erratum counterexample** (lines 751–754 of `arXiv:2603.00391v1`): at
`(α, s₁, s₂) = (1, 2, 1)`, the smooth cubic `erratumWitnessH` and its fields
`R = -s₁ ∂_{s₁} H`, `R^* = -2 s₂ ∂_{s₂} H`, `U = R + R^*` satisfy positive domain bounds
(`α > 0, s₁ > 0, s₂ > 0, R = 1 > 0, R^* = 1 > 0, ∂_{s₁} H = -1/2 < 0`), solve
`\eqref{PDEHlargen}`, `\eqref{HRR*}`, repaired `\eqref{RR*limeq1}`, and `\eqref{RR*limeq2}`,
yet the printed `\eqref{RR*limeq1}` evaluates to `4 ≠ 0`. -/
theorem coupled_pde1_doubleScaling_printed_erratum :
    let α : ℝ := 1
    let s₁ : ℝ := 2
    let s₂ : ℝ := 1
    let R := erratumWitnessR
    let RStar := erratumWitnessRStar
    let U : ℝ → ℝ → ℝ := fun u v ↦ R u v + RStar u v
    0 < α + 1 ∧ 0 < s₁ ∧ 0 < s₂ ∧
      0 < R s₁ s₂ ∧ 0 < RStar s₁ s₂ ∧ pderiv1 erratumWitnessH s₁ s₂ < 0 ∧
      doubleScaledSigmaPDE α s₁ s₂
        (erratumWitnessH s₁ s₂)
        (pderiv1 erratumWitnessH s₁ s₂) (pderiv2 erratumWitnessH s₁ s₂)
        (pderiv11 erratumWitnessH s₁ s₂) (pderiv12 erratumWitnessH s₁ s₂)
        (pderiv21 erratumWitnessH s₁ s₂) (pderiv22 erratumWitnessH s₁ s₂) = 0 ∧
      doubleScaledHExpr α s₁ s₂ (R s₁ s₂) (RStar s₁ s₂)
        (pderiv1 U s₁ s₂) (pderiv2 U s₁ s₂) = erratumWitnessH s₁ s₂ ∧
      doubleScaledPDE1 α s₁ s₂ (R s₁ s₂) (RStar s₁ s₂)
        (pderiv1 U s₁ s₂) (pderiv2 U s₁ s₂)
        (pderiv11 U s₁ s₂) (pderiv12 U s₁ s₂) = 0 ∧
      doubleScaledPDE2 α s₁ s₂ (R s₁ s₂) (RStar s₁ s₂)
        (pderiv1 U s₁ s₂) (pderiv2 U s₁ s₂)
        (pderiv21 U s₁ s₂) (pderiv22 U s₁ s₂) = 0 ∧
      doubleScaledPDE1Printed α s₁ s₂ (R s₁ s₂) (RStar s₁ s₂)
        (pderiv1 U s₁ s₂) (pderiv2 U s₁ s₂)
        (pderiv11 U s₁ s₂) (pderiv12 U s₁ s₂) = 4 := by
  have hR_eq : ∀ u v, erratumWitnessR u v = -u * (-1 / 2 - (u - 2) / 4 - 5 * (u - 2) ^ 2 / 16) :=
    fun u v ↦ by rw [erratumWitnessR, pderiv1_erratumWitnessH]
  have hRs_eq : ∀ u v, erratumWitnessRStar u v = -2 * v * (-1 / 2 - 5 * (v - 1) ^ 2 / 16) :=
    fun u v ↦ by rw [erratumWitnessRStar, pderiv2_erratumWitnessH]
  have hH1 : pderiv1 erratumWitnessH 2 1 = -1 / 2 := by
    rw [pderiv1_erratumWitnessH]; norm_num
  have hH2 : pderiv2 erratumWitnessH 2 1 = -1 / 2 := by
    rw [pderiv2_erratumWitnessH]; norm_num
  have hH11 : pderiv11 erratumWitnessH 2 1 = -1 / 4 := by
    have heq : pderiv1 erratumWitnessH = fun u _ ↦ -1 / 2 - (u - 2) / 4 - 5 * (u - 2) ^ 2 / 16 := by
      ext u v; exact pderiv1_erratumWitnessH u v
    rw [pderiv11_def, pderiv1_def, heq]
    have hd : HasDerivAt (fun u : ℝ ↦ -1 / 2 - (u - 2) / 4 - 5 * (u - 2) ^ 2 / 16) (-1 / 4) 2 := by
      have hsub : HasDerivAt (fun u : ℝ ↦ u - 2) 1 (2 : ℝ) := (hasDerivAt_id (2 : ℝ)).sub_const 2
      have hlin := (hasDerivAt_const (2 : ℝ) (-1 / 2 : ℝ)).sub (hsub.div_const 4)
      have hsq := ((HasDerivAt.pow hsub 2).const_mul 5).div_const 16
      convert hlin.sub hsq using 1; norm_num
    exact hd.deriv
  have hH12 : pderiv12 erratumWitnessH 2 1 = 0 := by
    have heq : pderiv2 erratumWitnessH = fun _ v ↦ -1 / 2 - 5 * (v - 1) ^ 2 / 16 := by
      ext u v; exact pderiv2_erratumWitnessH u v
    rw [pderiv12_def, pderiv1_def, heq, deriv_const']
  have hH21 : pderiv21 erratumWitnessH 2 1 = 0 := by
    have heq : pderiv1 erratumWitnessH = fun u _ ↦ -1 / 2 - (u - 2) / 4 - 5 * (u - 2) ^ 2 / 16 := by
      ext u v; exact pderiv1_erratumWitnessH u v
    rw [pderiv21_def, pderiv2_def, heq, deriv_const']
  have hH22 : pderiv22 erratumWitnessH 2 1 = 0 := by
    have heq : pderiv2 erratumWitnessH = fun _ v ↦ -1 / 2 - 5 * (v - 1) ^ 2 / 16 := by
      ext u v; exact pderiv2_erratumWitnessH u v
    rw [pderiv22_def, pderiv2_def, heq]
    have hd : HasDerivAt (fun v : ℝ ↦ -1 / 2 - 5 * (v - 1) ^ 2 / 16) 0 1 := by
      have hsub : HasDerivAt (fun v : ℝ ↦ v - 1) 1 (1 : ℝ) := (hasDerivAt_id (1 : ℝ)).sub_const 1
      have hsq := ((HasDerivAt.pow hsub 2).const_mul 5).div_const 16
      convert (hasDerivAt_const (1 : ℝ) (-1 / 2 : ℝ)).sub hsq using 1; norm_num
    exact hd.deriv
  have hR_val : erratumWitnessR 2 1 = 1 := by rw [hR_eq]; norm_num
  have hRs_val : erratumWitnessRStar 2 1 = 1 := by rw [hRs_eq]; norm_num
  have hp1U : ∀ u v, pderiv1 (fun a b ↦ erratumWitnessR a b + erratumWitnessRStar a b) u v =
      1 / 2 + (u - 1) / 2 + 5 * (u - 2) * (3 * u - 2) / 16 := fun u v ↦ by
    have heqv : (fun a ↦ erratumWitnessR a v + erratumWitnessRStar a v) =
        fun a ↦ -a * (-1 / 2 - (a - 2) / 4 - 5 * (a - 2) ^ 2 / 16) +
          -2 * v * (-1 / 2 - 5 * (v - 1) ^ 2 / 16) := by
      ext a; rw [hR_eq, hRs_eq]
    rw [pderiv1_def, heqv]
    have hd : HasDerivAt (fun a : ℝ ↦ -a * (-1 / 2 - (a - 2) / 4 - 5 * (a - 2) ^ 2 / 16) +
        -2 * v * (-1 / 2 - 5 * (v - 1) ^ 2 / 16))
        (1 / 2 + (u - 1) / 2 + 5 * (u - 2) * (3 * u - 2) / 16) u := by
      have hsub : HasDerivAt (fun a : ℝ ↦ a - 2) 1 u := (hasDerivAt_id u).sub_const 2
      have hlin := (hasDerivAt_const u (-1 / 2 : ℝ)).sub (hsub.div_const 4)
      have hsq := ((HasDerivAt.pow hsub 2).const_mul 5).div_const 16
      have hprod := (hasDerivAt_id u).neg.mul (hlin.sub hsq)
      convert hprod.add_const (-2 * v * (-1 / 2 - 5 * (v - 1) ^ 2 / 16)) using 1
      · funext a
        simp only [Pi.sub_apply, Pi.mul_apply, Pi.neg_apply, Pi.pow_apply, id_eq]
      · simp only [Pi.sub_apply, Pi.pow_apply, Pi.neg_apply, id_eq, Nat.cast_ofNat]
        ring
    exact hd.deriv
  have hp2U : ∀ u v, pderiv2 (fun a b ↦ erratumWitnessR a b + erratumWitnessRStar a b) u v =
      1 + 5 * (v - 1) * (3 * v - 1) / 8 := fun u v ↦ by
    have heqv : (fun b ↦ erratumWitnessR u b + erratumWitnessRStar u b) =
        fun b ↦ -u * (-1 / 2 - (u - 2) / 4 - 5 * (u - 2) ^ 2 / 16) +
          -2 * b * (-1 / 2 - 5 * (b - 1) ^ 2 / 16) := by
      ext b; rw [hR_eq, hRs_eq]
    rw [pderiv2_def, heqv]
    have hd : HasDerivAt (fun b : ℝ ↦ -u * (-1 / 2 - (u - 2) / 4 - 5 * (u - 2) ^ 2 / 16) +
        -2 * b * (-1 / 2 - 5 * (b - 1) ^ 2 / 16))
        (1 + 5 * (v - 1) * (3 * v - 1) / 8) v := by
      have hsub : HasDerivAt (fun b : ℝ ↦ b - 1) 1 v := (hasDerivAt_id v).sub_const 1
      have hsq := ((HasDerivAt.pow hsub 2).const_mul 5).div_const 16
      have hprod := ((hasDerivAt_id v).const_mul (-2)).mul
        ((hasDerivAt_const v (-1 / 2 : ℝ)).sub hsq)
      convert (hasDerivAt_const v (-u * (-1 / 2 - (u - 2) / 4 - 5 * (u - 2) ^ 2 / 16))).add hprod
        using 1
      · funext b
        simp only [Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Pi.pow_apply, id_eq]
      · simp only [Pi.sub_apply, Pi.pow_apply, id_eq, Nat.cast_ofNat]
        ring
    exact hd.deriv
  have hU1_val : pderiv1 (fun u v ↦ erratumWitnessR u v + erratumWitnessRStar u v) 2 1 = 1 := by
    rw [hp1U]; norm_num
  have hU2_val : pderiv2 (fun u v ↦ erratumWitnessR u v + erratumWitnessRStar u v) 2 1 = 1 := by
    rw [hp2U]; norm_num
  have hU11_val :
      pderiv11 (fun u v ↦ erratumWitnessR u v + erratumWitnessRStar u v) 2 1 = 7 / 4 := by
    have heq : pderiv1 (fun u v ↦ erratumWitnessR u v + erratumWitnessRStar u v) =
        fun u _ ↦ 1 / 2 + (u - 1) / 2 + 5 * (u - 2) * (3 * u - 2) / 16 := by
      ext u v; exact hp1U u v
    rw [pderiv11_def, pderiv1_def, heq]
    have hd : HasDerivAt (fun u : ℝ ↦ 1 / 2 + (u - 1) / 2 + 5 * (u - 2) * (3 * u - 2) / 16)
        (7 / 4) 2 := by
      have hlin := (hasDerivAt_const (2 : ℝ) (1 / 2 : ℝ)).add
        (((hasDerivAt_id (2 : ℝ)).sub_const 1).div_const 2)
      have hp := (((((hasDerivAt_id (2 : ℝ)).sub_const 2).const_mul 5).mul
        (((hasDerivAt_id (2 : ℝ)).const_mul 3).sub_const 2))).div_const 16
      convert hlin.add hp using 1
      · funext u; simp only [Pi.add_apply, Pi.mul_apply, id_eq]
      · simp only [id_eq]; norm_num
    exact hd.deriv
  have hU12_val :
      pderiv12 (fun u v ↦ erratumWitnessR u v + erratumWitnessRStar u v) 2 1 = 0 := by
    have heq : pderiv2 (fun u v ↦ erratumWitnessR u v + erratumWitnessRStar u v) =
        fun _ v ↦ 1 + 5 * (v - 1) * (3 * v - 1) / 8 := by
      ext u v; exact hp2U u v
    rw [pderiv12_def, pderiv1_def, heq, deriv_const']
  have hU21_val :
      pderiv21 (fun u v ↦ erratumWitnessR u v + erratumWitnessRStar u v) 2 1 = 0 := by
    have heq : pderiv1 (fun u v ↦ erratumWitnessR u v + erratumWitnessRStar u v) =
        fun u _ ↦ 1 / 2 + (u - 1) / 2 + 5 * (u - 2) * (3 * u - 2) / 16 := by
      ext u v; exact hp1U u v
    rw [pderiv21_def, pderiv2_def, heq, deriv_const']
  have hU22_val :
      pderiv22 (fun u v ↦ erratumWitnessR u v + erratumWitnessRStar u v) 2 1 = 5 / 4 := by
    have heq : pderiv2 (fun u v ↦ erratumWitnessR u v + erratumWitnessRStar u v) =
        fun _ v ↦ 1 + 5 * (v - 1) * (3 * v - 1) / 8 := by
      ext u v; exact hp2U u v
    rw [pderiv22_def, pderiv2_def, heq]
    have hd : HasDerivAt (fun v : ℝ ↦ 1 + 5 * (v - 1) * (3 * v - 1) / 8) (5 / 4) 1 := by
      have hp := ((((hasDerivAt_id (1 : ℝ)).sub_const 1).const_mul 5).mul
        (((hasDerivAt_id (1 : ℝ)).const_mul 3).sub_const 1)).div_const 8
      convert (hasDerivAt_const (1 : ℝ) (1 : ℝ)).add hp using 1
      · funext v; simp only [Pi.add_apply, Pi.mul_apply, id_eq]
      · simp only [id_eq]; norm_num
    exact hd.deriv
  have hH_val : erratumWitnessH 2 1 = -5 / 4 := by
    rw [erratumWitnessH]; norm_num
  refine ⟨by norm_num, by norm_num, by norm_num, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hR_val]; norm_num
  · rw [hRs_val]; norm_num
  · rw [hH1]; norm_num
  · rw [doubleScaledSigmaPDE_def, hH_val, hH1, hH2, hH11, hH12, hH21, hH22]; norm_num
  · rw [doubleScaledHExpr_def, hR_val, hRs_val, hU1_val, hU2_val, hH_val]; norm_num
  · rw [doubleScaledPDE1_def, hR_val, hRs_val, hU1_val, hU2_val, hU11_val, hU12_val]; norm_num
  · rw [doubleScaledPDE2_def, hR_val, hRs_val, hU1_val, hU2_val, hU21_val, hU22_val]; norm_num
  · rw [doubleScaledPDE1Printed_def, hR_val, hRs_val, hU1_val, hU2_val, hU11_val, hU12_val]
    norm_num


end Papers.arxiv_2603_00391

end
