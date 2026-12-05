module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Berthold-Georg Englert, "Thomas-Fermi
   equation revisited: A variation on a theme by Majorana", arXiv:2603.29482 (v2),
   https://arxiv.org/abs/2603.29482v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_29482.Basic
public import Papers.arxiv_2603_29482.MajoranaCase1
public import Papers.arxiv_2603_29482.MajoranaCase2
public import Papers.arxiv_2603_29482.IntegralsAndEnergy
public import Papers.arxiv_2603_29482.IntegralsCase2
public import Mathlib.Algebra.Order.Floor.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.NumberTheory.LSeries.RiemannZeta

import Mathlib.Algebra.Order.Round
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Atomic Binding, Oscillatory, Relativistic, and Ionization Energy Formulas

Formalization of the nonrelativistic binding energy expansion,
the oscillatory shell correction, the relativistic expansion, and the first ionization energy.

## Main declarations

- `Papers.arxiv_2603_29482.energyC7`, `Papers.arxiv_2603_29482.energyC5`,
  `Papers.arxiv_2603_29482.bindingEnergyLeading`, `Papers.arxiv_2603_29482.energyC7_solution`,
  `Papers.arxiv_2603_29482.energyC5_solution`: nonrelativistic binding energy coefficients and
  expansion.
- `Papers.arxiv_2603_29482.nearestIntFrac`, `Papers.arxiv_2603_29482.energyCp`,
  `Papers.arxiv_2603_29482.energyC4Paper`, `Papers.arxiv_2603_29482.energyC4Repaired`,
  `Papers.arxiv_2603_29482.energyC4Paper_eq_three_halves_repaired`,
  `Papers.arxiv_2603_29482.energyOsc`, `Papers.arxiv_2603_29482.energyOsc_abs_le`,
  `Papers.arxiv_2603_29482.energyCp_at_extremum`,
  `Papers.arxiv_2603_29482.energyC4Repaired_at_extremum`: oscillatory binding energy correction.
- `Papers.arxiv_2603_29482.energyRelC0`, `Papers.arxiv_2603_29482.energyRelC1`,
  `Papers.arxiv_2603_29482.energyRelC2`, `Papers.arxiv_2603_29482.energyRelLeading`,
  `Papers.arxiv_2603_29482.energyRelC1_solution`,
  `Papers.arxiv_2603_29482.energyRelC2_solution`: relativistic binding energy coefficients and
  expansion.
- `Papers.arxiv_2603_29482.ionizationEnergy`,
  `Papers.arxiv_2603_29482.ionizationEnergy_eq_ob1`,
  `Papers.arxiv_2603_29482.ionizationEnergy_at_v0`,
  `Papers.arxiv_2603_29482.ionizationEnergy_solution`: first ionization energy formula.

## Source correspondence

- Compiled source `TFM-arXiv-v2.tex` (`arXiv:2603.29482v2`),
  Section 9 (`\label{sec:energy}`, `\label{eq:E1}`--`\label{eq:E7}`).

## Formalization Notes

- In `\label{eq:E4}`, the leading numerical factor of $c_4$ was printed as `4` (`energyC4Paper`)
  instead of $\frac{8}{3}$ (`energyC4Repaired`), while the denominator factor
  $(1 - \frac{1}{2} x_0 \sqrt{x_0 F(x_0)})^{-1/2}$ is algebraically exact.
-/

public section

namespace Papers.arxiv_2603_29482

open intervalIntegral MeasureTheory

private lemma rpow_neg_mul_rpow_self {x a : ℝ} (hx : 0 < x) : x ^ (-a) * x ^ a = 1 := by
  rw [← Real.rpow_add hx, neg_add_cancel, Real.rpow_zero]

private lemma sixteen_thirds_mul_twelve_rpow_two_thirds :
    (16 / 3 : ℝ) ^ ((2 / 3 : ℝ)) * (12 : ℝ) ^ ((2 / 3 : ℝ)) = 16 := by
  rw [← Real.mul_rpow (by norm_num) (by norm_num),
    show (16 / 3 : ℝ) * 12 = (4 : ℝ) ^ (3 : ℝ) by norm_num,
    ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 4)]
  norm_num

private lemma sixteen_thirds_rpow_neg_two_thirds_mul_sixteen :
    (16 / 3 : ℝ) ^ (-(2 / 3 : ℝ)) * 16 = (12 : ℝ) ^ ((2 / 3 : ℝ)) := by
  calc
    (16 / 3 : ℝ) ^ (-(2 / 3 : ℝ)) * 16
      = (16 / 3 : ℝ) ^ (-(2 / 3 : ℝ)) *
          ((16 / 3 : ℝ) ^ ((2 / 3 : ℝ)) * (12 : ℝ) ^ ((2 / 3 : ℝ))) := by
          rw [sixteen_thirds_mul_twelve_rpow_two_thirds]
    _ = ((16 / 3 : ℝ) ^ (-(2 / 3 : ℝ)) * (16 / 3 : ℝ) ^ ((2 / 3 : ℝ))) *
          (12 : ℝ) ^ ((2 / 3 : ℝ)) := by ring
    _ = (12 : ℝ) ^ ((2 / 3 : ℝ)) := by
          rw [rpow_neg_mul_rpow_self (by norm_num : (0 : ℝ) < 16 / 3), one_mul]

/-! ### Section 9: Atomic Binding, Oscillatory, Relativistic & Ionization Energy Formulas
(`\label{eq:E1}`--`\label{eq:E7}`) -/

/-- Leading nonrelativistic Thomas--Fermi binding-energy coefficient
$c_7 = \frac{6}{7}(3\pi/4)^{-2/3} B$. -/
@[expose] noncomputable def energyC7 (B : ℝ) : ℝ :=
  (6 / 7 : ℝ) * (3 * Real.pi / 4) ^ (-(2 / 3 : ℝ)) * B

/-- Subleading $Z^{5/3}$ exchange-correlation energy coefficient
$c_5 = \frac{11}{8}(3\pi/4)^{-4/3} \int_0^\infty F(x)^2\,dx$. -/
@[expose] noncomputable def energyC5 (intF2 : ℝ) : ℝ :=
  (11 / 8 : ℝ) * (3 * Real.pi / 4) ^ (-(4 / 3 : ℝ)) * intF2

/-- Leading three-term nonrelativistic binding energy
$-E = c_7 Z^{7/3} - \frac{1}{2} Z^2 + c_5 Z^{5/3}$. -/
@[expose] noncomputable def bindingEnergyLeading (B intF2 Z : ℝ) : ℝ :=
  energyC7 B * Z ^ ((7 / 3 : ℝ)) - (1 / 2 : ℝ) * Z ^ 2 + energyC5 intF2 * Z ^ ((5 / 3 : ℝ))

/-- Nearest-integer fractional difference $\lceil y \rfloor = y - \mathrm{round}(y)$. -/
@[expose] noncomputable def nearestIntFrac (y : ℝ) : ℝ :=
  y - (round y : ℝ)

/-- Oscillatory binding-energy frequency parameter
$c_{\mathrm{p}} = (3\pi/4)^{1/3}\sqrt{x_0 F(x_0)}$. -/
@[expose] noncomputable def energyCp (x0 Fx0 : ℝ) : ℝ :=
  (3 * Real.pi / 4) ^ ((1 / 3 : ℝ)) * Real.sqrt (x0 * Fx0)

/-- Oscillatory binding-energy amplitude $c_4$ as printed in `\label{eq:E4}` with leading factor `4`
(erratum variant). -/
@[expose] noncomputable def energyC4Paper (x0 Fx0 : ℝ) : ℝ :=
  4 * (3 * Real.pi / 4) ^ (-(2 / 3 : ℝ)) * (Fx0 / x0) *
    (1 - (1 / 2 : ℝ) * x0 * Real.sqrt (x0 * Fx0)) ^ (-(1 / 2 : ℝ))

/-- Repaired oscillatory binding-energy amplitude $c_4$ with leading factor $\frac{8}{3}$. -/
@[expose] noncomputable def energyC4Repaired (x0 Fx0 : ℝ) : ℝ :=
  (8 / 3 : ℝ) * (3 * Real.pi / 4) ^ (-(2 / 3 : ℝ)) * (Fx0 / x0) *
    (1 - (1 / 2 : ℝ) * x0 * Real.sqrt (x0 * Fx0)) ^ (-(1 / 2 : ℝ))

/-- Leading oscillatory binding-energy contribution
$-E_{\mathrm{osc}} = c_4 \lceil c_{\mathrm{p}} Z^{1/3} \rfloor
\bigl(\frac{1}{4} - \lceil c_{\mathrm{p}} Z^{1/3} \rfloor^2\bigr) Z^{4/3}$. -/
@[expose] noncomputable def energyOsc (c4 cp Z : ℝ) : ℝ :=
  c4 * nearestIntFrac (cp * Z ^ ((1 / 3 : ℝ))) *
    (1 / 4 - nearestIntFrac (cp * Z ^ ((1 / 3 : ℝ))) ^ 2) * Z ^ ((4 / 3 : ℝ))

/-- Leading relativistic energy coefficient $c_0^{\mathrm{rel}} = \frac{5\pi^2}{24} - \zeta(3)$. -/
@[expose] noncomputable def energyRelC0 : ℝ :=
  5 * Real.pi ^ 2 / 24 - (riemannZeta 3).re

/-- Subleading relativistic energy coefficient
$c_1^{\mathrm{rel}} = 3 (3\pi/4)^{-4/3}\bigl(B^2 - \int_0^\infty (-F'(x))^3\,dx\bigr)$. -/
@[expose] noncomputable def energyRelC1 (B intNegFDeriv3 : ℝ) : ℝ :=
  3 * (3 * Real.pi / 4) ^ (-(4 / 3 : ℝ)) * (B ^ 2 - intNegFDeriv3)

/-- Next-order relativistic energy coefficient
$c_2^{\mathrm{rel}} = 2 (3\pi/4)^{-2/3} B$. -/
@[expose] noncomputable def energyRelC2 (B : ℝ) : ℝ :=
  2 * (3 * Real.pi / 4) ^ (-(2 / 3 : ℝ)) * B

/-- Leading relativistic binding-energy expansion
$-E_{\mathrm{rel}} = Z^2 (Z \alpha_{\mathrm{fs}})^2
\bigl(c_0^{\mathrm{rel}} - c_1^{\mathrm{rel}} Z^{-1/3} + c_2^{\mathrm{rel}} Z^{-2/3}\bigr)$. -/
@[expose] noncomputable def energyRelLeading (alphaFS B intNegFDeriv3 Z : ℝ) : ℝ :=
  Z ^ 2 * (Z * alphaFS) ^ 2 *
    (energyRelC0 - energyRelC1 B intNegFDeriv3 * Z ^ (-(1 / 3 : ℝ)) +
      energyRelC2 B * Z ^ (-(2 / 3 : ℝ)))

/-- First ionization energy formula for $Z \gg 1$:
$I = \frac{6}{7}(3\pi\Lambda/4)^{-2/3} +
\frac{11}{10}(3\pi\Lambda/4)^{-4/3} (144/\Lambda)^2 \int_0^1 s^3 e^{(10/3) V(s)}\,ds$. -/
@[expose] noncomputable def ionizationEnergy (Lam intV : ℝ) : ℝ :=
  (6 / 7 : ℝ) * (3 * Real.pi * Lam / 4) ^ (-(2 / 3 : ℝ)) +
    (11 / 10 : ℝ) * (3 * Real.pi * Lam / 4) ^ (-(4 / 3 : ℝ)) * (144 / Lam) ^ 2 * intV

lemma energyRelC0_eq : energyRelC0 = 5 * Real.pi ^ 2 / 24 - (riemannZeta 3).re := rfl

@[simp] lemma energyC7_apply (B : ℝ) :
    energyC7 B = (6 / 7 : ℝ) * (3 * Real.pi / 4) ^ (-(2 / 3 : ℝ)) * B := rfl
@[simp] lemma energyC5_apply (intF2 : ℝ) :
    energyC5 intF2 = (11 / 8 : ℝ) * (3 * Real.pi / 4) ^ (-(4 / 3 : ℝ)) * intF2 := rfl
@[simp] lemma bindingEnergyLeading_apply (B intF2 Z : ℝ) : bindingEnergyLeading B intF2 Z =
    energyC7 B * Z ^ ((7 / 3 : ℝ)) - (1 / 2 : ℝ) * Z ^ 2 + energyC5 intF2 * Z ^ ((5 / 3 : ℝ)) := rfl
@[simp] lemma nearestIntFrac_apply (y : ℝ) : nearestIntFrac y = y - (round y : ℝ) := rfl
@[simp] lemma energyCp_apply (x0 Fx0 : ℝ) :
    energyCp x0 Fx0 = (3 * Real.pi / 4) ^ ((1 / 3 : ℝ)) * Real.sqrt (x0 * Fx0) := rfl
@[simp] lemma energyC4Paper_apply (x0 Fx0 : ℝ) : energyC4Paper x0 Fx0 =
    4 * (3 * Real.pi / 4) ^ (-(2 / 3 : ℝ)) * (Fx0 / x0) *
      (1 - (1 / 2 : ℝ) * x0 * Real.sqrt (x0 * Fx0)) ^ (-(1 / 2 : ℝ)) := rfl
@[simp] lemma energyC4Repaired_apply (x0 Fx0 : ℝ) : energyC4Repaired x0 Fx0 =
    (8 / 3 : ℝ) * (3 * Real.pi / 4) ^ (-(2 / 3 : ℝ)) * (Fx0 / x0) *
      (1 - (1 / 2 : ℝ) * x0 * Real.sqrt (x0 * Fx0)) ^ (-(1 / 2 : ℝ)) := rfl
@[simp] lemma energyOsc_apply (c4 cp Z : ℝ) : energyOsc c4 cp Z =
    c4 * nearestIntFrac (cp * Z ^ ((1 / 3 : ℝ))) *
      (1 / 4 - nearestIntFrac (cp * Z ^ ((1 / 3 : ℝ))) ^ 2) * Z ^ ((4 / 3 : ℝ)) := rfl
@[simp] lemma energyRelC1_apply (B intNegFDeriv3 : ℝ) : energyRelC1 B intNegFDeriv3 =
    3 * (3 * Real.pi / 4) ^ (-(4 / 3 : ℝ)) * (B ^ 2 - intNegFDeriv3) := rfl
@[simp] lemma energyRelC2_apply (B : ℝ) :
    energyRelC2 B = 2 * (3 * Real.pi / 4) ^ (-(2 / 3 : ℝ)) * B := rfl
@[simp] lemma energyRelLeading_apply (alphaFS B intNegFDeriv3 Z : ℝ) :
    energyRelLeading alphaFS B intNegFDeriv3 Z = Z ^ 2 * (Z * alphaFS) ^ 2 *
      (energyRelC0 - energyRelC1 B intNegFDeriv3 * Z ^ (-(1 / 3 : ℝ)) +
        energyRelC2 B * Z ^ (-(2 / 3 : ℝ))) := rfl
@[simp] lemma ionizationEnergy_apply (Lam intV : ℝ) : ionizationEnergy Lam intV =
    (6 / 7 : ℝ) * (3 * Real.pi * Lam / 4) ^ (-(2 / 3 : ℝ)) +
      (11 / 10 : ℝ) * (3 * Real.pi * Lam / 4) ^ (-(4 / 3 : ℝ)) * (144 / Lam) ^ 2 * intV := rfl

/-- Exact scaling relation between the printed and repaired formulas in `\label{eq:E4}`:
$c_{4,\mathrm{printed}} = \frac{3}{2} c_{4,\mathrm{repaired}}$. -/
theorem energyC4Paper_eq_three_halves_repaired (x0 Fx0 : ℝ) :
    energyC4Paper x0 Fx0 = (3 / 2 : ℝ) * energyC4Repaired x0 Fx0 := by
  rw [energyC4Paper_apply, energyC4Repaired_apply]
  ring

/-- Bounds on the nearest-integer fractional part:
$|\lceil y \rfloor| \le \frac{1}{2}$ and $0 \le \frac{1}{4} - \lceil y \rfloor^2$. -/
theorem nearestIntFrac_bounds (y : ℝ) :
    |nearestIntFrac y| ≤ 1 / 2 ∧ 0 ≤ 1 / 4 - nearestIntFrac y ^ 2 := by
  have habs : |nearestIntFrac y| ≤ 1 / 2 := abs_sub_round y
  refine ⟨habs, ?_⟩
  have hsq : nearestIntFrac y ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by
    rw [← sq_abs]
    exact sq_le_sq' (by linarith [abs_nonneg (nearestIntFrac y)]) habs
  linarith

/-- Uniform envelope bound $|{-E_{\mathrm{osc}}}| \le \frac{1}{8} c_4 Z^{4/3}$
for $c_4 \ge 0$ and $Z \ge 0$. -/
theorem energyOsc_abs_le {c4 cp Z : ℝ} (hc4 : 0 ≤ c4) (hZ : 0 ≤ Z) :
    |energyOsc c4 cp Z| ≤ (1 / 8 : ℝ) * c4 * Z ^ ((4 / 3 : ℝ)) := by
  rw [energyOsc_apply, abs_mul, abs_mul, abs_mul,
    abs_of_nonneg hc4, abs_of_nonneg (Real.rpow_nonneg hZ _)]
  obtain ⟨hy_abs, hy_nonneg⟩ := nearestIntFrac_bounds (cp * Z ^ ((1 / 3 : ℝ)))
  have hquad : |1 / 4 - nearestIntFrac (cp * Z ^ ((1 / 3 : ℝ))) ^ 2| ≤ 1 / 4 := by
    rw [abs_of_nonneg hy_nonneg]
    linarith [sq_nonneg (nearestIntFrac (cp * Z ^ ((1 / 3 : ℝ))))]
  have hprod : |nearestIntFrac (cp * Z ^ ((1 / 3 : ℝ)))| *
      |1 / 4 - nearestIntFrac (cp * Z ^ ((1 / 3 : ℝ))) ^ 2| ≤ (1 / 2 : ℝ) * (1 / 4 : ℝ) :=
    mul_le_mul hy_abs hquad (abs_nonneg _) (by norm_num)
  calc
    c4 * |nearestIntFrac (cp * Z ^ ((1 / 3 : ℝ)))| *
        |1 / 4 - nearestIntFrac (cp * Z ^ ((1 / 3 : ℝ))) ^ 2| * Z ^ ((4 / 3 : ℝ))
      = c4 * (|nearestIntFrac (cp * Z ^ ((1 / 3 : ℝ)))| *
          |1 / 4 - nearestIntFrac (cp * Z ^ ((1 / 3 : ℝ))) ^ 2|) * Z ^ ((4 / 3 : ℝ)) := by ring
    _ ≤ c4 * ((1 / 2 : ℝ) * (1 / 4 : ℝ)) * Z ^ ((4 / 3 : ℝ)) := by gcongr
    _ = (1 / 8 : ℝ) * c4 * Z ^ ((4 / 3 : ℝ)) := by ring

private lemma three_pi_sq_rpow (p : ℝ) :
    (3 * Real.pi ^ 2) ^ p = (16 / 3 : ℝ) ^ p * (3 * Real.pi / 4) ^ (2 * p) := by
  rw [show 3 * Real.pi ^ 2 = (16 / 3 : ℝ) * (3 * Real.pi / 4) ^ 2 by ring,
    Real.mul_rpow (by norm_num) (sq_nonneg _),
    ← Real.rpow_natCast (3 * Real.pi / 4) 2, ← Real.rpow_mul (by positivity)]
  norm_num

/-- Identity `\label{eq:E2}` for $c_7$:
$c_7 = \frac{6}{7}(3\pi/4)^{-2/3} B = \frac{6}{7}(3\pi^2)^{-1/3} u(0)$. -/
theorem energyC7_eq_u0 {B u0 : ℝ} (hu0 : u0 = (16 / 3 : ℝ) ^ ((1 / 3 : ℝ)) * B) :
    energyC7 B = (6 / 7 : ℝ) * (3 * Real.pi ^ 2) ^ (-(1 / 3 : ℝ)) * u0 := by
  have hc := rpow_neg_mul_rpow_self (by norm_num : (0 : ℝ) < 16 / 3) (a := (1 / 3 : ℝ))
  rw [energyC7_apply, hu0, three_pi_sq_rpow,
    show (2 : ℝ) * -(1 / 3 : ℝ) = -(2 / 3 : ℝ) by norm_num]
  have h1 : (6 / 7 : ℝ) * (3 * Real.pi / 4) ^ (-(2 / 3 : ℝ)) * B =
      (6 / 7 : ℝ) * ((16 / 3 : ℝ) ^ (-(1 / 3 : ℝ)) * (16 / 3 : ℝ) ^ ((1 / 3 : ℝ))) *
        (3 * Real.pi / 4) ^ (-(2 / 3 : ℝ)) * B := by rw [hc]; ring
  rw [h1]; ring

/-- Solution-wired form of `\label{eq:E2}` for $c_7$ along a Case (i) Majorana solution
`IsMajoranaCase1Solution u B`. -/
theorem energyC7_solution {u : ℝ → ℝ} {B : ℝ} (hu : IsMajoranaCase1Solution u B) :
    energyC7 B = (6 / 7 : ℝ) * (3 * Real.pi ^ 2) ^ (-(1 / 3 : ℝ)) * u 0 :=
  energyC7_eq_u0 hu.at_zero

/-- Identity `\label{eq:E2}` for $c_5$:
$c_5 = \frac{264}{5}(3\pi^2)^{-2/3} \int_0^1 t e^{-10 U(t)}\,dt$. -/
theorem energyC5_eq_integral {u : ℝ → ℝ} {intF2 : ℝ}
    (hintF2 : intF2 = (6 * 2 * (12 : ℝ) ^ ((2 / 3 : ℝ)) / 5) *
      ∫ t in (0 : ℝ)..1, t * Real.exp (-10 * majoranaU u t)) :
    energyC5 intF2 = (264 / 5 : ℝ) * (3 * Real.pi ^ 2) ^ (-(2 / 3 : ℝ)) *
      ∫ t in (0 : ℝ)..1, t * Real.exp (-10 * majoranaU u t) := by
  rw [energyC5_apply, hintF2, three_pi_sq_rpow,
    show (2 : ℝ) * -(2 / 3 : ℝ) = -(4 / 3 : ℝ) by norm_num]
  calc (11 / 8 : ℝ) * (3 * Real.pi / 4) ^ (-(4 / 3 : ℝ)) *
        ((6 * 2 * (12 : ℝ) ^ ((2 / 3 : ℝ)) / 5) *
          ∫ t in (0 : ℝ)..1, t * Real.exp (-10 * majoranaU u t))
      = (33 / 10 : ℝ) * (12 : ℝ) ^ ((2 / 3 : ℝ)) * (3 * Real.pi / 4) ^ (-(4 / 3 : ℝ)) *
          ∫ t in (0 : ℝ)..1, t * Real.exp (-10 * majoranaU u t) := by ring
    _ = (264 / 5 : ℝ) * ((16 / 3 : ℝ) ^ (-(2 / 3 : ℝ)) * (3 * Real.pi / 4) ^ (-(4 / 3 : ℝ))) *
          ∫ t in (0 : ℝ)..1, t * Real.exp (-10 * majoranaU u t) := by
        rw [← sixteen_thirds_rpow_neg_two_thirds_mul_sixteen]; ring

/-- Solution-wired form of `\label{eq:E2}` for $c_5$ along a neutral Thomas--Fermi solution $F$
parameterized by a Case (i) Majorana solution $u$. -/
theorem energyC5_solution {F u : ℝ → ℝ} {B beta : ℝ}
    (hF : IsNeutralTFSolution F B beta)
    (hu : IsMajoranaCase1Solution u B)
    (hint : IntervalIntegrable
      (fun t => 1 / (2 * gamma * (1 - t)) - t * u t / (1 - t ^ 2 * u t)) volume 0 1)
    (hF_eq : ∀ s ∈ Set.Ioo 0 1, F (reconstructX1 u s) = reconstructF1 u s) :
    energyC5 (∫ x in Set.Ioi 0, F x ^ 2) =
      (264 / 5 : ℝ) * (3 * Real.pi ^ 2) ^ (-(2 / 3 : ℝ)) *
        ∫ t in (0 : ℝ)..1, t * Real.exp (-10 * majoranaU u t) := by
  have hoa := (oa2a_integral_Ioi (k := (0 : ℝ)) (l := (2 : ℝ)) (by norm_num) (by norm_num)
    hu.continuousOn (fun _ hs => hu.denom_pos hs) hint
    (hF.continuousOn.mono Set.Ioi_subset_Ici_self) (fun _ hx => hF.pos hx.le) hF_eq).2
  have hlhs : (∫ x in Set.Ioi 0, x ^ (0 : ℝ) * F x ^ (2 : ℝ)) = ∫ x in Set.Ioi 0, F x ^ 2 := by
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi (fun x _ => ?_)
    rw [Real.rpow_zero, one_mul, ← Real.rpow_natCast (F x) 2]
    norm_num
  have hrhs : (∫ t in (0 : ℝ)..1, t ^ (2 * (0 : ℝ) + 1) *
        Real.exp (-2 * (3 * (2 : ℝ) - 0 - 1) * majoranaU u t)) =
      ∫ t in (0 : ℝ)..1, t * Real.exp (-10 * majoranaU u t) := by
    refine intervalIntegral.integral_congr (fun t _ => ?_)
    rw [show 2 * (0 : ℝ) + 1 = 1 by norm_num, Real.rpow_one,
      show -2 * (3 * (2 : ℝ) - 0 - 1) = -10 by norm_num]
  rw [hlhs, hrhs, show 2 * ((0 : ℝ) + 1) / 3 = (2 / 3 : ℝ) by norm_num,
    show 3 * (2 : ℝ) - 0 - 1 = 5 by norm_num] at hoa
  exact energyC5_eq_integral hoa

/-- Parametric Case (i) expression for the oscillatory frequency $c_{\mathrm{p}}$
at $x_0 = x(t_0)$ along $F(x(t_0)) = F_{\mathrm{rec}}(t_0)$:
$c_{\mathrm{p}} = (9\pi)^{1/3} t_0 e^{-2 U(t_0)}$. -/
theorem energyCp_at_extremum {F u : ℝ → ℝ} {t0 : ℝ}
    (ht0 : 0 < t0) (hF_eq : F (reconstructX1 u t0) = reconstructF1 u t0) :
    energyCp (reconstructX1 u t0) (F (reconstructX1 u t0)) =
      (9 * Real.pi) ^ ((1 / 3 : ℝ)) * t0 * Real.exp (-2 * majoranaU u t0) := by
  rw [energyCp_apply, hF_eq, reconstructX1_mul_reconstructF1_eq_twelve_rpow]
  have hsq :
      ((12 : ℝ) ^ ((1 / 3 : ℝ)) * t0 * Real.exp (-2 * majoranaU u t0)) ^ 2 =
        (12 : ℝ) ^ ((2 / 3 : ℝ)) * t0 ^ 2 * Real.exp (-4 * majoranaU u t0) := by
    rw [mul_pow, mul_pow, ← Real.rpow_natCast ((12 : ℝ) ^ ((1 / 3 : ℝ))) 2,
      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 12), ← Real.exp_nat_mul,
      show (1 / 3 : ℝ) * ((2 : ℕ) : ℝ) = (2 / 3 : ℝ) by norm_num,
      show ((2 : ℕ) : ℝ) * (-2 * majoranaU u t0) = -4 * majoranaU u t0 by push_cast; ring]
  have hnonneg : 0 ≤ (12 : ℝ) ^ ((1 / 3 : ℝ)) * t0 * Real.exp (-2 * majoranaU u t0) :=
    mul_nonneg (mul_nonneg (Real.rpow_nonneg (by norm_num) _) ht0.le) (Real.exp_nonneg _)
  rw [← hsq, Real.sqrt_sq hnonneg,
    show (3 * Real.pi / 4) ^ ((1 / 3 : ℝ)) *
        ((12 : ℝ) ^ ((1 / 3 : ℝ)) * t0 * Real.exp (-2 * majoranaU u t0)) =
      ((3 * Real.pi / 4) ^ ((1 / 3 : ℝ)) * (12 : ℝ) ^ ((1 / 3 : ℝ))) *
        t0 * Real.exp (-2 * majoranaU u t0) by ring,
    ← Real.mul_rpow (by positivity) (by norm_num : (0 : ℝ) ≤ 12),
    show (3 * Real.pi / 4) * 12 = 9 * Real.pi by ring]

/-- Parametric Case (i) expression for the repaired oscillatory amplitude $c_4$
at the extremum $x_0 = x(t_0)$ along $F(x(t_0)) = F_{\mathrm{rec}}(t_0)$:
$c_{4,\mathrm{rep}} = \frac{8}{3} (9\pi)^{-2/3} t_0^{-2} e^{-8 U(t_0)} (1 - 6 t_0^3)^{-1/2}$. -/
theorem energyC4Repaired_at_extremum {F u : ℝ → ℝ} {t0 : ℝ}
    (ht0 : 0 < t0) (hF_eq : F (reconstructX1 u t0) = reconstructF1 u t0) :
    energyC4Repaired (reconstructX1 u t0) (F (reconstructX1 u t0)) =
      (8 / 3 : ℝ) * (9 * Real.pi) ^ (-(2 / 3 : ℝ)) * t0 ^ (-(2 : ℝ)) *
        Real.exp (-8 * majoranaU u t0) * (1 - 6 * t0 ^ 3) ^ (-(1 / 2 : ℝ)) := by
  have h12 : (0 : ℝ) < (12 : ℝ) ^ ((2 / 3 : ℝ)) := Real.rpow_pos_of_pos (by norm_num) _
  have ht0_ne : t0 ≠ 0 := ht0.ne'
  have hprod_sqrt :
      reconstructX1 u t0 * Real.sqrt (reconstructX1 u t0 * F (reconstructX1 u t0)) =
        12 * t0 ^ 3 := by
    rw [hF_eq, reconstructX1_mul_reconstructF1_eq_twelve_rpow]
    have hsq :
        ((12 : ℝ) ^ ((1 / 3 : ℝ)) * t0 * Real.exp (-2 * majoranaU u t0)) ^ 2 =
          (12 : ℝ) ^ ((2 / 3 : ℝ)) * t0 ^ 2 * Real.exp (-4 * majoranaU u t0) := by
      rw [mul_pow, mul_pow, ← Real.rpow_natCast ((12 : ℝ) ^ ((1 / 3 : ℝ))) 2,
        ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 12), ← Real.exp_nat_mul,
        show (1 / 3 : ℝ) * ((2 : ℕ) : ℝ) = (2 / 3 : ℝ) by norm_num,
        show ((2 : ℕ) : ℝ) * (-2 * majoranaU u t0) = -4 * majoranaU u t0 by push_cast; ring]
    have hnonneg : 0 ≤ (12 : ℝ) ^ ((1 / 3 : ℝ)) * t0 * Real.exp (-2 * majoranaU u t0) :=
      mul_nonneg (mul_nonneg (Real.rpow_nonneg (by norm_num) _) ht0.le) (Real.exp_nonneg _)
    rw [← hsq, Real.sqrt_sq hnonneg, reconstructX1_apply, majoranaScale_eq_twelve_rpow]
    have h12_1 : (12 : ℝ) ^ ((2 / 3 : ℝ)) * (12 : ℝ) ^ ((1 / 3 : ℝ)) = 12 := by
      rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 12)]; norm_num
    have hexp0 : Real.exp (2 * majoranaU u t0) * Real.exp (-2 * majoranaU u t0) = 1 := by
      rw [← Real.exp_add, show 2 * majoranaU u t0 + -2 * majoranaU u t0 = 0 by ring, Real.exp_zero]
    calc
      (12 : ℝ) ^ ((2 / 3 : ℝ)) * t0 ^ 2 * Real.exp (2 * majoranaU u t0) *
          ((12 : ℝ) ^ ((1 / 3 : ℝ)) * t0 * Real.exp (-2 * majoranaU u t0))
        = ((12 : ℝ) ^ ((2 / 3 : ℝ)) * (12 : ℝ) ^ ((1 / 3 : ℝ))) * t0 ^ 3 *
            (Real.exp (2 * majoranaU u t0) * Real.exp (-2 * majoranaU u t0)) := by ring
      _ = 12 * t0 ^ 3 := by rw [h12_1, hexp0, mul_one]
  have hratio :
      F (reconstructX1 u t0) / reconstructX1 u t0 =
        (12 : ℝ) ^ (-(2 / 3 : ℝ)) * t0 ^ (-(2 : ℝ)) * Real.exp (-8 * majoranaU u t0) := by
    rw [hF_eq, reconstructF1_eq_exp, reconstructX1_apply, majoranaScale_eq_twelve_rpow]
    have h12_inv : ((12 : ℝ) ^ ((2 / 3 : ℝ)))⁻¹ = (12 : ℝ) ^ (-(2 / 3 : ℝ)) :=
      (Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 12) (2 / 3)).symm
    have ht_inv : (t0 ^ 2)⁻¹ = t0 ^ (-(2 : ℝ)) := by
      rw [← Real.rpow_natCast t0 2, Real.rpow_neg ht0.le]; norm_num
    have hexp_inv :
        Real.exp (-6 * majoranaU u t0) / Real.exp (2 * majoranaU u t0) =
          Real.exp (-8 * majoranaU u t0) := by
      rw [← Real.exp_sub]; congr 1; ring
    calc
      Real.exp (-6 * majoranaU u t0) /
          ((12 : ℝ) ^ ((2 / 3 : ℝ)) * t0 ^ 2 * Real.exp (2 * majoranaU u t0))
        = ((12 : ℝ) ^ ((2 / 3 : ℝ)))⁻¹ * (t0 ^ 2)⁻¹ *
            (Real.exp (-6 * majoranaU u t0) / Real.exp (2 * majoranaU u t0)) := by
          field_simp [h12.ne', ht0_ne]
      _ = (12 : ℝ) ^ (-(2 / 3 : ℝ)) * t0 ^ (-(2 : ℝ)) * Real.exp (-8 * majoranaU u t0) := by
          rw [h12_inv, ht_inv, hexp_inv]
  have hpi :
      (3 * Real.pi / 4) ^ (-(2 / 3 : ℝ)) * (12 : ℝ) ^ (-(2 / 3 : ℝ)) =
        (9 * Real.pi) ^ (-(2 / 3 : ℝ)) := by
    rw [← Real.mul_rpow (by positivity) (by norm_num : (0 : ℝ) ≤ 12),
      show (3 * Real.pi / 4) * 12 = 9 * Real.pi by ring]
  rw [energyC4Repaired_apply, mul_assoc (1 / 2 : ℝ) (reconstructX1 u t0), hprod_sqrt, hratio,
    show 1 - (1 / 2 : ℝ) * (12 * t0 ^ 3) = 1 - 6 * t0 ^ 3 by ring]
  calc
    (8 / 3 : ℝ) * (3 * Real.pi / 4) ^ (-(2 / 3 : ℝ)) *
        ((12 : ℝ) ^ (-(2 / 3 : ℝ)) * t0 ^ (-(2 : ℝ)) * Real.exp (-8 * majoranaU u t0)) *
        (1 - 6 * t0 ^ 3) ^ (-(1 / 2 : ℝ))
      = (8 / 3 : ℝ) * ((3 * Real.pi / 4) ^ (-(2 / 3 : ℝ)) * (12 : ℝ) ^ (-(2 / 3 : ℝ))) *
          t0 ^ (-(2 : ℝ)) * Real.exp (-8 * majoranaU u t0) * (1 - 6 * t0 ^ 3) ^ (-(1 / 2 : ℝ)) := by
        ring
    _ = (8 / 3 : ℝ) * (9 * Real.pi) ^ (-(2 / 3 : ℝ)) * t0 ^ (-(2 : ℝ)) *
          Real.exp (-8 * majoranaU u t0) * (1 - 6 * t0 ^ 3) ^ (-(1 / 2 : ℝ)) := by
        rw [hpi]

/-- Identity `\label{eq:E6a}` for $c_1^{\mathrm{rel}}$:
$c_1^{\mathrm{rel}} = \frac{(3\pi^2)^{-2/3}}{13}
\bigl(30 u(0)^2 + \frac{24^3}{11} \int_0^1 t e^{-22 U(t)}\,dt\bigr)$. -/
theorem energyRelC1_eq_integral {u : ℝ → ℝ} {B u0 intNegFDeriv3 intF4 : ℝ}
    (hu0 : u0 = (16 / 3 : ℝ) ^ ((1 / 3 : ℝ)) * B)
    (hoa6 : intNegFDeriv3 = (3 / 13 : ℝ) * B ^ 2 - (12 / 13 : ℝ) * intF4)
    (hintF4 : intF4 = (6 * 4 * (12 : ℝ) ^ ((2 / 3 : ℝ)) / 11) *
      ∫ t in (0 : ℝ)..1, t * Real.exp (-22 * majoranaU u t)) :
    energyRelC1 B intNegFDeriv3 =
      ((3 * Real.pi ^ 2) ^ (-(2 / 3 : ℝ)) / 13) *
        (30 * u0 ^ 2 + ((24 : ℝ) ^ 3 / 11) *
          ∫ t in (0 : ℝ)..1, t * Real.exp (-22 * majoranaU u t)) := by
  have hB2 : (16 / 3 : ℝ) ^ ((2 / 3 : ℝ)) * B ^ 2 = u0 ^ 2 := by
    rw [hu0, mul_pow, ← Real.rpow_natCast ((16 / 3 : ℝ) ^ ((1 / 3 : ℝ))) 2,
      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 16 / 3)]
    norm_num
  have hc := rpow_neg_mul_rpow_self (by norm_num : (0 : ℝ) < 16 / 3) (a := (2 / 3 : ℝ))
  rw [energyRelC1_apply, hoa6, hintF4, three_pi_sq_rpow,
    show (2 : ℝ) * -(2 / 3 : ℝ) = -(4 / 3 : ℝ) by norm_num]
  have h1 : (((16 / 3 : ℝ) ^ (-(2 / 3 : ℝ)) * (3 * Real.pi / 4) ^ (-(4 / 3 : ℝ))) / 13) *
      (30 * u0 ^ 2 + ((24 : ℝ) ^ 3 / 11) *
        ∫ t in (0 : ℝ)..1, t * Real.exp (-22 * majoranaU u t)) =
      (30 / 13 : ℝ) * ((16 / 3 : ℝ) ^ (-(2 / 3 : ℝ)) * (16 / 3 : ℝ) ^ ((2 / 3 : ℝ))) *
        (3 * Real.pi / 4) ^ (-(4 / 3 : ℝ)) * B ^ 2 +
      (864 / 143 : ℝ) * ((16 / 3 : ℝ) ^ (-(2 / 3 : ℝ)) * 16) *
        (3 * Real.pi / 4) ^ (-(4 / 3 : ℝ)) *
        ∫ t in (0 : ℝ)..1, t * Real.exp (-22 * majoranaU u t) := by
    rw [← hB2]; ring
  rw [h1, hc, sixteen_thirds_rpow_neg_two_thirds_mul_sixteen]; ring

/-- Solution-wired form of `\label{eq:E6a}` for $c_1^{\mathrm{rel}}$ along a neutral Thomas--Fermi
solution $F$ parameterized by a Case (i) Majorana solution $u$. -/
theorem energyRelC1_solution {F u : ℝ → ℝ} {B beta : ℝ}
    (hF : IsNeutralTFSolution F B beta)
    (hu : IsMajoranaCase1Solution u B)
    (hint : IntervalIntegrable
      (fun t => 1 / (2 * gamma * (1 - t)) - t * u t / (1 - t ^ 2 * u t)) volume 0 1)
    (hF_eq : ∀ s ∈ Set.Ioo 0 1, F (reconstructX1 u s) = reconstructF1 u s) :
    energyRelC1 B (∫ x in Set.Ioi 0, (-deriv F x) ^ 3) =
      ((3 * Real.pi ^ 2) ^ (-(2 / 3 : ℝ)) / 13) *
        (30 * u 0 ^ 2 + ((24 : ℝ) ^ 3 / 11) *
          ∫ t in (0 : ℝ)..1, t * Real.exp (-22 * majoranaU u t)) := by
  have hoa := (oa2a_integral_Ioi (k := (0 : ℝ)) (l := (4 : ℝ)) (by norm_num) (by norm_num)
    hu.continuousOn (fun _ hs => hu.denom_pos hs) hint
    (hF.continuousOn.mono Set.Ioi_subset_Ici_self) (fun _ hx => hF.pos hx.le) hF_eq).2
  have hlhs : (∫ x in Set.Ioi 0, x ^ (0 : ℝ) * F x ^ (4 : ℝ)) = ∫ x in Set.Ioi 0, F x ^ 4 := by
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi (fun x _ => ?_)
    rw [Real.rpow_zero, one_mul, ← Real.rpow_natCast (F x) 4]
    norm_num
  have hrhs : (∫ t in (0 : ℝ)..1, t ^ (2 * (0 : ℝ) + 1) *
        Real.exp (-2 * (3 * (4 : ℝ) - 0 - 1) * majoranaU u t)) =
      ∫ t in (0 : ℝ)..1, t * Real.exp (-22 * majoranaU u t) := by
    refine intervalIntegral.integral_congr (fun t _ => ?_)
    rw [show 2 * (0 : ℝ) + 1 = 1 by norm_num, Real.rpow_one,
      show -2 * (3 * (4 : ℝ) - 0 - 1) = -22 by norm_num]
  rw [hlhs, hrhs, show 2 * ((0 : ℝ) + 1) / 3 = (2 / 3 : ℝ) by norm_num,
    show 3 * (4 : ℝ) - 0 - 1 = 11 by norm_num] at hoa
  exact energyRelC1_eq_integral hu.at_zero (oa6_integral_neg_deriv_cube hF) hoa

/-- Identity `\label{eq:E6a}` for $c_2^{\mathrm{rel}}$:
$c_2^{\mathrm{rel}} = 2(3\pi/4)^{-2/3} B = 2(3\pi^2)^{-1/3} u(0)$. -/
theorem energyRelC2_eq_u0 {B u0 : ℝ} (hu0 : u0 = (16 / 3 : ℝ) ^ ((1 / 3 : ℝ)) * B) :
    energyRelC2 B = 2 * (3 * Real.pi ^ 2) ^ (-(1 / 3 : ℝ)) * u0 := by
  have hc := rpow_neg_mul_rpow_self (by norm_num : (0 : ℝ) < 16 / 3) (a := (1 / 3 : ℝ))
  rw [energyRelC2_apply, hu0, three_pi_sq_rpow,
    show (2 : ℝ) * -(1 / 3 : ℝ) = -(2 / 3 : ℝ) by norm_num]
  have h1 : 2 * (3 * Real.pi / 4) ^ (-(2 / 3 : ℝ)) * B =
      2 * ((16 / 3 : ℝ) ^ (-(1 / 3 : ℝ)) * (16 / 3 : ℝ) ^ ((1 / 3 : ℝ))) *
        (3 * Real.pi / 4) ^ (-(2 / 3 : ℝ)) * B := by rw [hc]; ring
  rw [h1]; ring

/-- Solution-wired form of `\label{eq:E6a}` for $c_2^{\mathrm{rel}}$ along a Case (i) Majorana
solution `IsMajoranaCase1Solution u B`. -/
theorem energyRelC2_solution {u : ℝ → ℝ} {B : ℝ} (hu : IsMajoranaCase1Solution u B) :
    energyRelC2 B = 2 * (3 * Real.pi ^ 2) ^ (-(1 / 3 : ℝ)) * u 0 :=
  energyRelC2_eq_u0 hu.at_zero

/-- First ionization energy `\label{eq:E7}` expressed directly via the Case (ii) quadrature
`\label{eq:OB1}`. -/
theorem ionizationEnergy_eq_ob1 {v : ℝ → ℝ} (Lam : ℝ)
    (hint : IntervalIntegrable
      (fun s => s ^ 3 * Real.exp ((10 / 3 : ℝ) * majoranaV v s)) volume 0 1) :
    ionizationEnergy Lam (∫ s in (0 : ℝ)..1, s ^ 3 * Real.exp ((10 / 3 : ℝ) * majoranaV v s)) =
      (6 / 7 : ℝ) * (3 * Real.pi * Lam / 4) ^ (-(2 / 3 : ℝ)) +
        (11 / 10 : ℝ) * (3 * Real.pi * Lam / 4) ^ (-(4 / 3 : ℝ)) * (144 / Lam) ^ 2 *
          ((1 / (4 * (12 : ℝ) ^ 4)) *
            ∫ s in (0 : ℝ)..1,
              (reconstructX2 v s) ^ (-(5 : ℝ)) *
                deriv (fun r => (reconstructX2 v r) ^ 6 * (reconstructPhi2 v r) ^ 2) s) := by
  rw [ionizationEnergy_apply, (ob1_s_integral v hint).2]

/-- First ionization energy `\label{eq:E7}` wired to a Case (ii) Majorana solution
`IsMajoranaCase2Solution v Lam` ($\Lambda \neq 0$), replacing $(144/\Lambda)^2$ by $48/v(0)$. -/
theorem ionizationEnergy_at_v0 {v : ℝ → ℝ} {Lam : ℝ}
    (hv : IsMajoranaCase2Solution v Lam) (hLam : Lam ≠ 0)
    (hint : IntervalIntegrable
      (fun s => s ^ 3 * Real.exp ((10 / 3 : ℝ) * majoranaV v s)) volume 0 1) :
    ionizationEnergy Lam (∫ s in (0 : ℝ)..1, s ^ 3 * Real.exp ((10 / 3 : ℝ) * majoranaV v s)) =
      (6 / 7 : ℝ) * (3 * Real.pi * Lam / 4) ^ (-(2 / 3 : ℝ)) +
        (11 / 10 : ℝ) * (3 * Real.pi * Lam / 4) ^ (-(4 / 3 : ℝ)) * (48 / v 0) *
          ((1 / (4 * (12 : ℝ) ^ 4)) *
            ∫ s in (0 : ℝ)..1,
              (reconstructX2 v s) ^ (-(5 : ℝ)) *
                deriv (fun r => (reconstructX2 v r) ^ 6 * (reconstructPhi2 v r) ^ 2) s) := by
  have hv0_pos : 0 < v 0 := by simpa using hv.gt_sq (⟨le_rfl, zero_lt_one⟩ : (0 : ℝ) ∈ Set.Ico 0 1)
  have hcoef : (144 / Lam) ^ 2 = 48 / v 0 := by
    rw [hv.at_zero]
    field_simp [hLam, hv0_pos.ne']
    ring
  rw [ionizationEnergy_eq_ob1 Lam hint, hcoef]

/-- First ionization energy `\label{eq:E7}` wired directly to a Case (ii) Majorana solution
`IsMajoranaCase2Solution v Lam` ($\Lambda \neq 0$) and the improper $(0, 1)$ `x`-integral of
`\label{eq:OB1}`. -/
theorem ionizationEnergy_solution {v Phi : ℝ → ℝ} {Lam : ℝ}
    (hv : IsMajoranaCase2Solution v Lam) (hLam : Lam ≠ 0)
    (hint : IntervalIntegrable
      (fun s => 3 / (2 * sigma * (1 - s)) - s / (v s - s ^ 2)) volume 0 1)
    (hPhi_eq : ∀ s ∈ Set.Ioo 0 1, Phi (reconstructX2 v s) = reconstructPhi2 v s) :
    ionizationEnergy Lam
        (-(1 / (4 * (12 : ℝ) ^ 4)) *
          ∫ x in Set.Ioo 0 1, x ^ (-(5 : ℝ)) * deriv (fun y => y ^ 6 * Phi y ^ 2) x) =
      (6 / 7 : ℝ) * (3 * Real.pi * Lam / 4) ^ (-(2 / 3 : ℝ)) +
        (11 / 10 : ℝ) * (3 * Real.pi * Lam / 4) ^ (-(4 / 3 : ℝ)) * (48 / v 0) *
          ∫ s in (0 : ℝ)..1, s ^ 3 * Real.exp ((10 / 3 : ℝ) * majoranaV v s) := by
  have hob := ob1_x_integral_Ioo hv.continuousOn (fun _ hs => hv.gt_sq hs) hint hPhi_eq
  have hv0_pos : 0 < v 0 := by
    simpa using hv.gt_sq (⟨le_rfl, zero_lt_one⟩ : (0 : ℝ) ∈ Set.Ico 0 1)
  have hcoef : (144 / Lam) ^ 2 = 48 / v 0 := by
    rw [hv.at_zero]
    field_simp [hLam, hv0_pos.ne']
    ring
  rw [ionizationEnergy_apply, hob.2, hcoef]

end Papers.arxiv_2603_29482
