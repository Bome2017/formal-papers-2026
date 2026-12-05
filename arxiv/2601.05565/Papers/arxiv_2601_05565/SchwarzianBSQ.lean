module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pengyu Sun, Cheng Zhang, Frank Nijhoff, "On
   consistency around a $3 \times 3\times 3$ cube and Q3 analogue of the lattice Boussinesq
   equation", arXiv:2601.05565 (v1), https://arxiv.org/abs/2601.05565. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.Field.CrossRatio
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Projective
public import Papers.arxiv_2601_05565.Defs
public import Papers.arxiv_2601_05565.PGL3System

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Two-Component Reductions and $PGL_2$-Invariant Lattice-Schwarzian BSQ Equation

Formalization of the second half of Section 4.2 (`main.tex:1838–1885`) of Sun–Zhang–Nijhoff
(`arXiv:2601.05565v1`): rewriting the `PGL_3`-invariant `(u, v, z)` system `\eqref{eq:sl3zuv}`
in cross-ratio form `(4.25a,b)` via `Field.crossRatio`, the two coupled two-component systems
`(4.26a,b)` (`\eqref{eq:uz}`), the lattice-Schwarzian difference variables `z`, `s`, `\Gamma(u)` in
`(4.27)`–`(4.30)` and repaired `(4.31)`, the derivation of the nine-point lattice-Schwarzian BSQ
equation `\eqref{eq:sl2bsq}` (`(4.32)`) for both `u` and `v`, its `PGL(2, K)` Möbius invariance via
`Matrix.ProjGenLinGroup (Fin 2) K` and `TauCeti.moebius_sub_moebius`, a joint rational witness,
and a concrete counterexample refuting the literal printed `(4.31)` formula.

## Main declarations

* `pgl3ZUV_crossRatio_uz`, `pgl3ZUV_crossRatio_vz`: cross-ratio equations `(4.25a,b)` from
  `\eqref{eq:sl3zuv}`.
* `BSQTwoCompUZQuad`, `BSQTwoCompVZQuad`, `BSQTwoCompUZ`, `BSQTwoCompVZ`,
  `pgl3ZUV_to_twoCompUZ`, `pgl3ZUV_to_twoCompVZ`: two-component square systems `(4.26a,b)`.
* `schwarzianZ`, `schwarzianS`, `schwarzianGamma`: lattice-Schwarzian variables `(4.27)`, with
  derivations `(4.28)` (`twoCompUZ_to_4_28`), `(4.29)` (`twoCompUZ_to_4_29`), `(4.30)`
  (`schwarzian_4_30`), and repaired `(4.31)` (`schwarzian_4_31_repaired`).
* `literal_4_31_counterexample`: concrete rational counterexample refuting the literal printed
  equation `(4.31)` (`main.tex:1877`), which omits `\wh{\Gamma}(u)`.
* `schwarzianBSQ9Pt`, `IsSchwarzianBSQ`, `twoCompUZ_to_schwarzianBSQ`,
  `twoCompVZ_to_schwarzianBSQ`: nine-point lattice-Schwarzian BSQ equation `\eqref{eq:sl2bsq}`
  (`(4.32)`).
* `moebiusAct`, `moebiusAct_scalar`, `schwarzianBSQ9Pt_moebius_invariant`,
  `isSchwarzianBSQ_moebius_invariant`, `schwarzianBSQ9Pt_nonvacuous`: `PGL(2, K)` Möbius
  invariance of `(4.32)` and rational non-vacuity witness.

## Source correspondence

* `main.tex` (`arXiv:2601.05565v1`):
  - Eqs. `(4.25a,b)` (lines 1838–1843): `pgl3ZUV_crossRatio_uz`, `pgl3ZUV_crossRatio_vz`
  - Eqs. `\eqref{eq:uz}`, `(4.26a,b)` (lines 1844–1853): `BSQTwoCompUZQuad`, `BSQTwoCompVZQuad`,
    `BSQTwoCompUZ`, `BSQTwoCompVZ`, `pgl3ZUV_to_twoCompUZ`, `pgl3ZUV_to_twoCompVZ`
  - Eqs. `(4.27)`–`(4.31)` (lines 1854–1878): `schwarzianZ`, `schwarzianS`, `schwarzianGamma`,
    `twoCompUZ_to_4_28`, `twoCompUZ_to_4_29`, `schwarzian_4_30`, `schwarzian_4_31_repaired`
  - Eq. `\eqref{eq:sl2bsq}` (`(4.32)`, lines 1879–1884): `schwarzianBSQ9Pt`, `IsSchwarzianBSQ`,
    `twoCompUZ_to_schwarzianBSQ`, `twoCompVZ_to_schwarzianBSQ`, `isSchwarzianBSQ_moebius_invariant`

## Formalization Notes

* `main.tex:1877` (`(4.31)`): the printed right-hand side omits the factor `\wh{\Gamma}(u)` needed
  both for consistency with `(4.28)`–`(4.29)` and for cancelling `(4.30)` into `(4.32)`; witnessed
  by `literal_4_31_counterexample`.
-/

public section

namespace Papers.arxiv_2601_05565

/-! ### 1. Cross-ratio forms `(4.25a,b)` and two-component systems `(4.26a,b)` -/

section TwoComponentSystems

variable {K : Type*} [Field K]

/-- Cross-ratio form `(4.25a)` of the degenerate `(u, v, z)` system `\eqref{eq:sl3zuv}`. -/
theorem pgl3ZUV_crossRatio_uz {p α β u ut uh uth v vt vh z zt zh : K}
    (hb : β ^ 3 - p ^ 3 ≠ 0) (hut_u : ut - u ≠ 0) (huh_u : uh - u ≠ 0)
    (hzh_z : zh - z ≠ 0) (huth_uh : uth - uh ≠ 0)
    (hden : pgl3ZUVDen p α β u ut uh v vt vh z ≠ 0)
    (hzt : zt * (ut - u) = v - vt) (hzh : zh * (uh - u) = v - vh)
    (huth : uth = pgl3ZUVStepU p α β u ut uh v vt vh z) :
    ((α ^ 3 - p ^ 3) * (zt - z)) / ((β ^ 3 - p ^ 3) * (zh - z)) =
      Field.crossRatio ut u uh uth := by
  rw [Field.crossRatio_def]
  have hzt_eq : zt - z = -(vt - v + (ut - u) * z) / (ut - u) := by
    rw [eq_div_iff hut_u]; linear_combination hzt
  have hzh_eq : zh - z = -(vh - v + (uh - u) * z) / (uh - u) := by
    rw [eq_div_iff huh_u]; linear_combination hzh
  rw [pgl3ZUVStepU_def] at huth
  set D := pgl3ZUVDen p α β u ut uh v vt vh z
  have hD : D ≠ 0 := hden
  have huth_ut_eq : uth - ut =
      (-(α ^ 3 - p ^ 3) * (ut - uh) * (vt - v + (ut - u) * z)) / D := by
    rw [huth, eq_div_iff hD, sub_mul, div_mul_cancel₀ _ hD]
    simp only [D, pgl3ZUVDen_def]; ring
  have huth_uh_eq : uth - uh =
      (-(β ^ 3 - p ^ 3) * (ut - uh) * (vh - v + (uh - u) * z)) / D := by
    rw [huth, eq_div_iff hD, sub_mul, div_mul_cancel₀ _ hD]
    simp only [D, pgl3ZUVDen_def]; ring
  have hKh_ne : vh - v + (uh - u) * z ≠ 0 := by
    intro h0; apply hzh_z; rw [hzh_eq, h0, neg_zero, zero_div]
  have hut_uh_ne : ut - uh ≠ 0 := by
    intro h0; apply huth_uh; rw [huth_uh_eq, h0, mul_zero, zero_mul, zero_div]
  rw [hzt_eq, hzh_eq, huth_ut_eq, huth_uh_eq]
  have hd_l : (β ^ 3 - p ^ 3) * (-(vh - v + (uh - u) * z) / (uh - u)) ≠ 0 :=
    mul_ne_zero hb (div_ne_zero (neg_ne_zero.mpr hKh_ne) huh_u)
  have hd_r : (-(β ^ 3 - p ^ 3) * (ut - uh) * (vh - v + (uh - u) * z) / D) * (u - ut) ≠ 0 :=
    mul_ne_zero (div_ne_zero (mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr hb) hut_uh_ne) hKh_ne)
      hD) (by intro h0; apply hut_u; linear_combination -h0)
  rw [div_eq_div_iff hd_l hd_r]
  field_simp [hut_u, huh_u, hD]; ring

/-- Cross-ratio form `(4.25b)` of the degenerate `(u, v, z)` system `\eqref{eq:sl3zuv}`. -/
theorem pgl3ZUV_crossRatio_vz {p α β u ut uh v vt vh vth z zt zh : K}
    (hb : β ^ 3 - p ^ 3 ≠ 0) (hut_u : ut - u ≠ 0) (huh_u : uh - u ≠ 0)
    (hvt_v : vt - v ≠ 0) (hzh_z : zh - z ≠ 0) (hvth_vh : vth - vh ≠ 0)
    (hden : pgl3ZUVDen p α β u ut uh v vt vh z ≠ 0)
    (hzt : zt * (ut - u) = v - vt) (hzh : zh * (uh - u) = v - vh)
    (hvth : vth = pgl3ZUVStepV p α β u ut uh v vt vh z) :
    ((α ^ 3 - p ^ 3) * (zt - z) * zh) / ((β ^ 3 - p ^ 3) * (zh - z) * zt) =
      Field.crossRatio vt v vh vth := by
  rw [Field.crossRatio_def]
  have hzt_val : zt = (v - vt) / (ut - u) := eq_div_of_mul_eq hut_u hzt
  have hzh_val : zh = (v - vh) / (uh - u) := eq_div_of_mul_eq huh_u hzh
  have hzt_ne : zt ≠ 0 := by
    rw [hzt_val]; exact div_ne_zero (by intro h0; apply hvt_v; linear_combination -h0) hut_u
  have hzt_eq : zt - z = -(vt - v + (ut - u) * z) / (ut - u) := by
    rw [eq_div_iff hut_u]; linear_combination hzt
  have hzh_eq : zh - z = -(vh - v + (uh - u) * z) / (uh - u) := by
    rw [eq_div_iff huh_u]; linear_combination hzh
  rw [pgl3ZUVStepV_def] at hvth
  set D := pgl3ZUVDen p α β u ut uh v vt vh z
  have hD : D ≠ 0 := hden
  have hvth_vt_eq : vth - vt =
      (-(α ^ 3 - p ^ 3) * (vt - vh) * (vt - v + (ut - u) * z)) / D := by
    rw [hvth, eq_div_iff hD, sub_mul, div_mul_cancel₀ _ hD]
    simp only [D, pgl3ZUVDen_def]; ring
  have hvth_vh_eq : vth - vh =
      (-(β ^ 3 - p ^ 3) * (vt - vh) * (vh - v + (uh - u) * z)) / D := by
    rw [hvth, eq_div_iff hD, sub_mul, div_mul_cancel₀ _ hD]
    simp only [D, pgl3ZUVDen_def]; ring
  have hKh_ne : vh - v + (uh - u) * z ≠ 0 := by
    intro h0; apply hzh_z; rw [hzh_eq, h0, neg_zero, zero_div]
  have hden_l : (β ^ 3 - p ^ 3) * (zh - z) * zt ≠ 0 :=
    mul_ne_zero (mul_ne_zero hb hzh_z) hzt_ne
  have hden_r : (vth - vh) * (v - vt) ≠ 0 :=
    mul_ne_zero hvth_vh (by intro h0; apply hvt_v; linear_combination -h0)
  rw [div_eq_div_iff hden_l hden_r, hzt_eq, hzh_eq, hzt_val, hzh_val, hvth_vt_eq, hvth_vh_eq]
  field_simp [hut_u, huh_u, hD]

/-- Elementary-square two-component `(u, z)` system `(4.26a)` (`\eqref{eq:uz}`). -/
def BSQTwoCompUZQuad (p α β u ut uh uth z zt zh zth : K) : Prop :=
  ((α ^ 3 - p ^ 3) * (zt - z)) / ((β ^ 3 - p ^ 3) * (zh - z)) = Field.crossRatio ut u uh uth ∧
  zth = (zh * (uh - u) - zt * (ut - u)) / (uh - ut)

/-- Elementary-square two-component `(v, z)` system `(4.26b)`. -/
def BSQTwoCompVZQuad (p α β v vt vh vth z zt zh zth : K) : Prop :=
  ((α ^ 3 - p ^ 3) * (zt - z) * zh) / ((β ^ 3 - p ^ 3) * (zh - z) * zt) =
    Field.crossRatio vt v vh vth ∧
  zth = (zt * zh * (vh - vt)) / (zt * (vh - v) - zh * (vt - v))

theorem bsqTwoCompUZQuad_def (p α β u ut uh uth z zt zh zth : K) :
    BSQTwoCompUZQuad p α β u ut uh uth z zt zh zth =
      (((α ^ 3 - p ^ 3) * (zt - z)) / ((β ^ 3 - p ^ 3) * (zh - z)) =
        Field.crossRatio ut u uh uth ∧
      zth = (zh * (uh - u) - zt * (ut - u)) / (uh - ut)) := by
  rfl

theorem bsqTwoCompVZQuad_def (p α β v vt vh vth z zt zh zth : K) :
    BSQTwoCompVZQuad p α β v vt vh vth z zt zh zth =
      (((α ^ 3 - p ^ 3) * (zt - z) * zh) / ((β ^ 3 - p ^ 3) * (zh - z) * zt) =
        Field.crossRatio vt v vh vth ∧
      zth = (zt * zh * (vh - vt)) / (zt * (vh - v) - zh * (vt - v))) := by
  rfl

/-- Lattice two-component `(u, z)` system `(4.26a)` (`\eqref{eq:uz}`) on `ℤ × ℤ → K`. -/
def BSQTwoCompUZ (p α β : K) (u z : ℤ × ℤ → K) : Prop :=
  ∀ n m : ℤ, BSQTwoCompUZQuad p α β (u (n, m)) (shift2N u (n, m)) (shift2M u (n, m))
    (shift2N (shift2M u) (n, m)) (z (n, m)) (shift2N z (n, m)) (shift2M z (n, m))
    (shift2N (shift2M z) (n, m))

/-- Lattice two-component `(v, z)` system `(4.26b)` on `ℤ × ℤ → K`. -/
def BSQTwoCompVZ (p α β : K) (v z : ℤ × ℤ → K) : Prop :=
  ∀ n m : ℤ, BSQTwoCompVZQuad p α β (v (n, m)) (shift2N v (n, m)) (shift2M v (n, m))
    (shift2N (shift2M v) (n, m)) (z (n, m)) (shift2N z (n, m)) (shift2M z (n, m))
    (shift2N (shift2M z) (n, m))

theorem bsqTwoCompUZ_def (p α β : K) (u z : ℤ × ℤ → K) :
    BSQTwoCompUZ p α β u z =
      ∀ n m : ℤ, BSQTwoCompUZQuad p α β (u (n, m)) (shift2N u (n, m)) (shift2M u (n, m))
        (shift2N (shift2M u) (n, m)) (z (n, m)) (shift2N z (n, m)) (shift2M z (n, m))
        (shift2N (shift2M z) (n, m)) := by
  rfl

theorem bsqTwoCompVZ_def (p α β : K) (v z : ℤ × ℤ → K) :
    BSQTwoCompVZ p α β v z =
      ∀ n m : ℤ, BSQTwoCompVZQuad p α β (v (n, m)) (shift2N v (n, m)) (shift2M v (n, m))
        (shift2N (shift2M v) (n, m)) (z (n, m)) (shift2N z (n, m)) (shift2M z (n, m))
        (shift2N (shift2M z) (n, m)) := by
  rfl

/-- Passing from `(v, z)` solving `BSQTwoCompVZQuad` to `(v, z⁻¹)` solving `BSQTwoCompUZQuad`. -/
theorem bsqTwoCompVZQuad_to_uzQuad {p α β v vt vh vth z zt zh zth : K}
    (hb : β ^ 3 - p ^ 3 ≠ 0) (hz0 : z ≠ 0) (hzt0 : zt ≠ 0) (hzh0 : zh ≠ 0)
    (hzh_z : zh - z ≠ 0) (hvh_vt : vh - vt ≠ 0)
    (hden : zt * (vh - v) - zh * (vt - v) ≠ 0)
    (hquad : BSQTwoCompVZQuad p α β v vt vh vth z zt zh zth) :
    BSQTwoCompUZQuad p α β v vt vh vth z⁻¹ zt⁻¹ zh⁻¹ zth⁻¹ := by
  rw [bsqTwoCompVZQuad_def] at hquad
  rw [bsqTwoCompUZQuad_def]
  have hwh_w : zh⁻¹ - z⁻¹ ≠ 0 := by
    rw [inv_sub_inv hzh0 hz0]
    exact div_ne_zero (by intro h0; apply hzh_z; linear_combination -h0) (mul_ne_zero hzh0 hz0)
  have hden_v : (β ^ 3 - p ^ 3) * (zh - z) * zt ≠ 0 :=
    mul_ne_zero (mul_ne_zero hb hzh_z) hzt0
  have hden_w : (β ^ 3 - p ^ 3) * (zh⁻¹ - z⁻¹) ≠ 0 := mul_ne_zero hb hwh_w
  refine ⟨?_, ?_⟩
  · rw [← hquad.1, div_eq_div_iff hden_w hden_v]; field_simp [hz0, hzt0, hzh0]; ring
  · have h2 := hquad.2
    have hnum : zt * zh * (vh - vt) ≠ 0 := mul_ne_zero (mul_ne_zero hzt0 hzh0) hvh_vt
    rw [h2, inv_div, div_eq_div_iff hnum hvh_vt]; field_simp [hzt0, hzh0]

/-- Any nondegenerate solution of `PGL3ZUVSystem` solves `BSQTwoCompUZ` (`(4.26a)`). -/
theorem pgl3ZUV_to_twoCompUZ {p α β : K} {u v z : ℤ × ℤ → K}
    (hb : β ^ 3 - p ^ 3 ≠ 0) (hsys : PGL3ZUVSystem p α β u v z)
    (hut_u : ∀ n m : ℤ, shift2N u (n, m) - u (n, m) ≠ 0)
    (huh_u : ∀ n m : ℤ, shift2M u (n, m) - u (n, m) ≠ 0)
    (hut_uh : ∀ n m : ℤ, shift2N u (n, m) - shift2M u (n, m) ≠ 0)
    (hzh_z : ∀ n m : ℤ, shift2M z (n, m) - z (n, m) ≠ 0)
    (huth_uh : ∀ n m : ℤ, shift2N (shift2M u) (n, m) - shift2M u (n, m) ≠ 0)
    (huth_ut : ∀ n m : ℤ, shift2N (shift2M u) (n, m) - shift2N u (n, m) ≠ 0)
    (hden : ∀ n m : ℤ, pgl3ZUVDen p α β (u (n, m)) (shift2N u (n, m)) (shift2M u (n, m))
      (v (n, m)) (shift2N v (n, m)) (shift2M v (n, m)) (z (n, m)) ≠ 0) :
    BSQTwoCompUZ p α β u z := by
  rw [pgl3ZUVSystem_def] at hsys
  intro n m
  obtain ⟨hzt, hzh, huth, hvth⟩ := hsys n m
  refine ⟨pgl3ZUV_crossRatio_uz hb (hut_u n m) (huh_u n m) (hzh_z n m) (huth_uh n m)
    (hden n m) hzt hzh huth, ?_⟩
  have hzth_side : shift2N (shift2M z) (n, m) * (shift2N (shift2M u) (n, m) - shift2M u (n, m)) =
      shift2M v (n, m) - shift2N (shift2M v) (n, m) := by
    simpa [shift2N_apply, shift2M_apply, add_comm] using (hsys n (m + 1)).1
  have hzth_eq : shift2N (shift2M z) (n, m) =
      pgl3ZUVSideZT (shift2M u (n, m)) (shift2N (shift2M u) (n, m))
        (shift2M v (n, m)) (shift2N (shift2M v) (n, m)) := by
    rw [pgl3ZUVSideZT_def]; exact eq_div_of_mul_eq (huth_uh n m) hzth_side
  have hic := pgl3ZUV_internal_consistency_z (hden n m) (hut_uh n m)
    (by rw [← huth]; exact huth_uh n m) (by rw [← huth]; exact huth_ut n m)
  dsimp only at hic
  rw [← huth, ← hvth] at hic
  rw [hzth_eq, hic.2]
  have huh_ut : shift2M u (n, m) - shift2N u (n, m) ≠ 0 := by
    intro h0; apply hut_uh n m; linear_combination -h0
  rw [div_eq_div_iff (hut_uh n m) huh_ut]
  have hzdiff : shift2M z (n, m) * (shift2M u (n, m) - u (n, m)) -
      shift2N z (n, m) * (shift2N u (n, m) - u (n, m)) =
      shift2N v (n, m) - shift2M v (n, m) := by
    rw [hzh, hzt]; ring
  rw [hzdiff]; ring

/-- Any nondegenerate solution of `PGL3ZUVSystem` solves `BSQTwoCompVZ` (`(4.26b)`). -/
theorem pgl3ZUV_to_twoCompVZ {p α β : K} {u v z : ℤ × ℤ → K}
    (hb : β ^ 3 - p ^ 3 ≠ 0) (hsys : PGL3ZUVSystem p α β u v z)
    (hut_u : ∀ n m : ℤ, shift2N u (n, m) - u (n, m) ≠ 0)
    (huh_u : ∀ n m : ℤ, shift2M u (n, m) - u (n, m) ≠ 0)
    (hut_uh : ∀ n m : ℤ, shift2N u (n, m) - shift2M u (n, m) ≠ 0)
    (hvt_v : ∀ n m : ℤ, shift2N v (n, m) - v (n, m) ≠ 0)
    (hvh_v : ∀ n m : ℤ, shift2M v (n, m) - v (n, m) ≠ 0)
    (hzh_z : ∀ n m : ℤ, shift2M z (n, m) - z (n, m) ≠ 0)
    (huth_uh : ∀ n m : ℤ, shift2N (shift2M u) (n, m) - shift2M u (n, m) ≠ 0)
    (huth_ut : ∀ n m : ℤ, shift2N (shift2M u) (n, m) - shift2N u (n, m) ≠ 0)
    (hvth_vh : ∀ n m : ℤ, shift2N (shift2M v) (n, m) - shift2M v (n, m) ≠ 0)
    (hden : ∀ n m : ℤ, pgl3ZUVDen p α β (u (n, m)) (shift2N u (n, m)) (shift2M u (n, m))
      (v (n, m)) (shift2N v (n, m)) (shift2M v (n, m)) (z (n, m)) ≠ 0) :
    BSQTwoCompVZ p α β v z := by
  rw [pgl3ZUVSystem_def] at hsys
  intro n m
  obtain ⟨hzt, hzh, huth, hvth⟩ := hsys n m
  refine ⟨pgl3ZUV_crossRatio_vz hb (hut_u n m) (huh_u n m) (hvt_v n m) (hzh_z n m)
    (hvth_vh n m) (hden n m) hzt hzh hvth, ?_⟩
  have hzth_side : shift2N (shift2M z) (n, m) * (shift2N (shift2M u) (n, m) - shift2M u (n, m)) =
      shift2M v (n, m) - shift2N (shift2M v) (n, m) := by
    simpa [shift2N_apply, shift2M_apply, add_comm] using (hsys n (m + 1)).1
  have hzth_eq : shift2N (shift2M z) (n, m) =
      pgl3ZUVSideZT (shift2M u (n, m)) (shift2N (shift2M u) (n, m))
        (shift2M v (n, m)) (shift2N (shift2M v) (n, m)) := by
    rw [pgl3ZUVSideZT_def]; exact eq_div_of_mul_eq (huth_uh n m) hzth_side
  have hic := pgl3ZUV_internal_consistency_z (hden n m) (hut_uh n m)
    (by rw [← huth]; exact huth_uh n m) (by rw [← huth]; exact huth_ut n m)
  dsimp only at hic
  rw [← huth, ← hvth] at hic
  have hzt_ne : shift2N z (n, m) ≠ 0 := by
    intro h0; apply hvt_v n m; rw [h0, zero_mul] at hzt; linear_combination hzt
  have hzh_ne : shift2M z (n, m) ≠ 0 := by
    intro h0; apply hvh_v n m; rw [h0, zero_mul] at hzh; linear_combination hzh
  have hden_vz : shift2N z (n, m) * (shift2M v (n, m) - v (n, m)) -
      shift2M z (n, m) * (shift2N v (n, m) - v (n, m)) ≠ 0 := by
    have heq : shift2N z (n, m) * (shift2M v (n, m) - v (n, m)) -
        shift2M z (n, m) * (shift2N v (n, m) - v (n, m)) =
        shift2N z (n, m) * shift2M z (n, m) * (shift2N u (n, m) - shift2M u (n, m)) := by
      linear_combination shift2N z (n, m) * hzh - shift2M z (n, m) * hzt
    rw [heq]
    exact mul_ne_zero (mul_ne_zero hzt_ne hzh_ne) (hut_uh n m)
  have heq : shift2N z (n, m) * (shift2M v (n, m) - v (n, m)) -
      shift2M z (n, m) * (shift2N v (n, m) - v (n, m)) =
      shift2N z (n, m) * shift2M z (n, m) * (shift2N u (n, m) - shift2M u (n, m)) := by
    linear_combination shift2N z (n, m) * hzh - shift2M z (n, m) * hzt
  rw [hzth_eq, hic.2, div_eq_div_iff (hut_uh n m) hden_vz, heq]; ring

end TwoComponentSystems

/-! ### 2. Lattice-Schwarzian variables `(4.27)`–`(4.31)` and literal `(4.31)` erratum -/

section SchwarzianVariables

variable {K : Type*} [Field K]

/-- Lattice-Schwarzian difference `{\bf z} = \wt{z} - z` (`(4.27)`). -/
def schwarzianZ (z : ℤ × ℤ → K) (q : ℤ × ℤ) : K :=
  shift2N z q - z q

/-- Lattice-Schwarzian difference `{\bf s} = \wh{z} - z` (`(4.27)`). -/
def schwarzianS (z : ℤ × ℤ → K) (q : ℤ × ℤ) : K :=
  shift2M z q - z q

/-- Cross-ratio `\Gamma(u) = Field.crossRatio \wt{u} u \wh{u} \wh{\wt{u}}` (`(4.27)`). -/
def schwarzianGamma (u : ℤ × ℤ → K) (q : ℤ × ℤ) : K :=
  Field.crossRatio (shift2N u q) (u q) (shift2M u q) (shift2N (shift2M u) q)

theorem schwarzianZ_apply (z : ℤ × ℤ → K) (n m : ℤ) :
    schwarzianZ z (n, m) = z (n + 1, m) - z (n, m) := by
  simp only [schwarzianZ, shift2N_apply]

theorem schwarzianS_apply (z : ℤ × ℤ → K) (n m : ℤ) :
    schwarzianS z (n, m) = z (n, m + 1) - z (n, m) := by
  simp only [schwarzianS, shift2M_apply]

theorem schwarzianGamma_apply (u : ℤ × ℤ → K) (n m : ℤ) :
    schwarzianGamma u (n, m) =
      ((u (n + 1, m + 1) - u (n + 1, m)) * (u (n, m + 1) - u (n, m))) /
        ((u (n + 1, m + 1) - u (n, m + 1)) * (u (n + 1, m) - u (n, m))) := by
  rw [schwarzianGamma, Field.crossRatio_def]
  simp only [shift2N_apply, shift2M_apply]
  rw [← neg_sub (u (n, m + 1)) (u (n, m)), ← neg_sub (u (n + 1, m)) (u (n, m)),
    mul_neg, mul_neg, neg_div_neg_eq]

/-- Equations `(4.29)` (`main.tex:1864–1870`):
`{\bf z} - {\bf s} = \wh{\bf z} - \wt{\bf s}`,
`\wh{\bf z} = ({\bf z} - {\bf s})(\wt{u} - u)/(\wt{u} - \wh{u})`, and
`\wt{\bf s} = ({\bf z} - {\bf s})(\wh{u} - u)/(\wt{u} - \wh{u})`. -/
theorem twoCompUZ_to_4_29 {p α β : K} {u z : ℤ × ℤ → K}
    (hsys : BSQTwoCompUZ p α β u z) (n m : ℤ)
    (hut_uh : u (n + 1, m) - u (n, m + 1) ≠ 0) :
    schwarzianZ z (n, m) - schwarzianS z (n, m) =
        shift2M (schwarzianZ z) (n, m) - shift2N (schwarzianS z) (n, m) ∧
      shift2M (schwarzianZ z) (n, m) =
        ((schwarzianZ z (n, m) - schwarzianS z (n, m)) * (u (n + 1, m) - u (n, m))) /
          (u (n + 1, m) - u (n, m + 1)) ∧
      shift2N (schwarzianS z) (n, m) =
        ((schwarzianZ z (n, m) - schwarzianS z (n, m)) * (u (n, m + 1) - u (n, m))) /
          (u (n + 1, m) - u (n, m + 1)) := by
  have h00 := hsys n m
  rw [bsqTwoCompUZQuad_def] at h00
  simp only [shift2N_apply, shift2M_apply] at h00
  have hzth := h00.2
  have huh_ut : u (n, m + 1) - u (n + 1, m) ≠ 0 := by
    intro h0; apply hut_uh; linear_combination -h0
  have hzh_shift : shift2M (schwarzianZ z) (n, m) =
      ((schwarzianZ z (n, m) - schwarzianS z (n, m)) * (u (n + 1, m) - u (n, m))) /
        (u (n + 1, m) - u (n, m + 1)) := by
    simp only [schwarzianZ_apply, schwarzianS_apply, shift2M_apply]
    rw [hzth]; field_simp [huh_ut, hut_uh]; ring
  have hzt_shift : shift2N (schwarzianS z) (n, m) =
      ((schwarzianZ z (n, m) - schwarzianS z (n, m)) * (u (n, m + 1) - u (n, m))) /
        (u (n + 1, m) - u (n, m + 1)) := by
    simp only [schwarzianZ_apply, schwarzianS_apply, shift2N_apply]
    rw [hzth]; field_simp [huh_ut, hut_uh]; ring
  refine ⟨?_, hzh_shift, hzt_shift⟩
  rw [hzh_shift, hzt_shift]; field_simp [hut_uh]; ring

/-- Equations `(4.28)` (`main.tex:1860–1863`):
`((α^3 - p^3)/(β^3 - p^3)) * ({\bf z}/{\bf s}) = \Gamma(u)` and
`\wh{u} \wh{\bf z} - \wt{u} \wt{\bf s} = u {\bf z} - u {\bf s}`. -/
theorem twoCompUZ_to_4_28 {p α β : K} {u z : ℤ × ℤ → K}
    (hsys : BSQTwoCompUZ p α β u z) (n m : ℤ)
    (hut_uh : u (n + 1, m) - u (n, m + 1) ≠ 0) :
    ((α ^ 3 - p ^ 3) / (β ^ 3 - p ^ 3)) *
        (schwarzianZ z (n, m) / schwarzianS z (n, m)) = schwarzianGamma u (n, m) ∧
      shift2M u (n, m) * shift2M (schwarzianZ z) (n, m) -
          shift2N u (n, m) * shift2N (schwarzianS z) (n, m) =
        u (n, m) * schwarzianZ z (n, m) - u (n, m) * schwarzianS z (n, m) := by
  have h00 := hsys n m
  rw [bsqTwoCompUZQuad_def] at h00
  simp only [shift2N_apply, shift2M_apply] at h00
  obtain ⟨_, hzh_shift, hzt_shift⟩ := twoCompUZ_to_4_29 hsys n m hut_uh
  refine ⟨?_, ?_⟩
  · have hgam : schwarzianGamma u (n, m) =
        Field.crossRatio (u (n + 1, m)) (u (n, m)) (u (n, m + 1)) (u (n + 1, m + 1)) := by
      simp only [schwarzianGamma, shift2N_apply, shift2M_apply]
    rw [hgam, ← h00.1, div_mul_div_comm, schwarzianZ_apply, schwarzianS_apply]
  · rw [hzh_shift, hzt_shift]
    simp only [shift2N_apply, shift2M_apply]
    field_simp [hut_uh]; ring

/-- Equation `(4.30)` (`main.tex:1873`):
`((\beta^3 - p^3)/(\alpha^3 - p^3)) \wh{\wt{\Gamma}}(u) = \wh{\wt{\bf z}} / \wh{\wt{\bf s}}` and its
factored nine-point difference quotient. -/
theorem schwarzian_4_30 {p α β : K} {u z : ℤ × ℤ → K}
    (ha : α ^ 3 - p ^ 3 ≠ 0) (hb : β ^ 3 - p ^ 3 ≠ 0)
    (hsys : BSQTwoCompUZ p α β u z) (n m : ℤ)
    (hut_uh_t : u (n + 2, m) - u (n + 1, m + 1) ≠ 0)
    (hut_uh_h : u (n + 1, m + 1) - u (n, m + 2) ≠ 0)
    (hbfz_h_sub : schwarzianZ z (n, m + 1) - schwarzianS z (n, m + 1) ≠ 0)
    (huhh_uh : u (n, m + 2) - u (n, m + 1) ≠ 0)
    (hbfs_th : schwarzianS z (n + 1, m + 1) ≠ 0) :
    ((β ^ 3 - p ^ 3) / (α ^ 3 - p ^ 3)) * schwarzianGamma u (n + 1, m + 1) =
        schwarzianZ z (n + 1, m + 1) / schwarzianS z (n + 1, m + 1) ∧
      schwarzianZ z (n + 1, m + 1) / schwarzianS z (n + 1, m + 1) =
        ((schwarzianZ z (n + 1, m) - schwarzianS z (n + 1, m)) *
            (u (n, m + 2) - u (n + 1, m + 1)) * (u (n + 2, m) - u (n + 1, m))) /
          ((schwarzianZ z (n, m + 1) - schwarzianS z (n, m + 1)) *
            (u (n + 1, m + 1) - u (n + 2, m)) * (u (n, m + 2) - u (n, m + 1))) := by
  have h11 := hsys (n + 1) (m + 1)
  rw [bsqTwoCompUZQuad_def] at h11
  simp only [shift2N_apply, shift2M_apply] at h11
  have h10 := (twoCompUZ_to_4_29 hsys (n + 1) m
    (by simpa [add_assoc] using hut_uh_t)).2.1
  have h01 := (twoCompUZ_to_4_29 hsys n (m + 1)
    (by simpa [add_assoc] using hut_uh_h)).2.2
  simp only [shift2M_apply, shift2N_apply] at h10 h01
  refine ⟨?_, ?_⟩
  · have hgam : schwarzianGamma u (n + 1, m + 1) =
        ((α ^ 3 - p ^ 3) * schwarzianZ z (n + 1, m + 1)) /
          ((β ^ 3 - p ^ 3) * schwarzianS z (n + 1, m + 1)) := by
      have hg : schwarzianGamma u (n + 1, m + 1) = Field.crossRatio (u (n + 1 + 1, m + 1))
          (u (n + 1, m + 1)) (u (n + 1, m + 1 + 1)) (u (n + 1 + 1, m + 1 + 1)) := by
        simp only [schwarzianGamma, shift2N_apply, shift2M_apply]
      rw [hg, ← h11.1, schwarzianZ_apply, schwarzianS_apply]
    rw [hgam]; field_simp [ha, hb, hbfs_th]
  · have hz_eq : schwarzianZ z (n + 1, m + 1) =
        ((schwarzianZ z (n + 1, m) - schwarzianS z (n + 1, m)) *
            (u (n + 2, m) - u (n + 1, m))) /
          (u (n + 2, m) - u (n + 1, m + 1)) := by
      simpa only [add_assoc, show (1 : ℤ) + 1 = 2 by ring] using h10
    have hs_eq : schwarzianS z (n + 1, m + 1) =
        ((schwarzianZ z (n, m + 1) - schwarzianS z (n, m + 1)) *
            (u (n, m + 2) - u (n, m + 1))) /
          (u (n + 1, m + 1) - u (n, m + 2)) := by
      simpa only [add_assoc, show (1 : ℤ) + 1 = 2 by ring] using h01
    have huth_utt : u (n + 1, m + 1) - u (n + 2, m) ≠ 0 := by
      intro h0; apply hut_uh_t; linear_combination -h0
    rw [hz_eq, hs_eq]
    field_simp [hut_uh_t, hut_uh_h, hbfz_h_sub, huth_utt, huhh_uh]; ring

/-- Repaired equation `(4.31)` (`main.tex:1877`), including the omitted factor
`\wh{\Gamma}(u) = schwarzianGamma u (n, m + 1)`:
`(\wt{\bf z} - \wt{\bf s})/(\wh{\bf z} - \wh{\bf s}) =`
`(\wt{\bf s}/\wh{\bf z}) * ((\beta^3 - p^3)/(\alpha^3 - p^3)) * \wh{\Gamma}(u) *`
`((\alpha^3 - p^3) - (\beta^3 - p^3)\wt{\Gamma}(u)) /`
`((\alpha^3 - p^3) - (\beta^3 - p^3)\wh{\Gamma}(u))`. -/
theorem schwarzian_4_31_repaired {p α β : K} {u z : ℤ × ℤ → K}
    (ha : α ^ 3 - p ^ 3 ≠ 0) (hb : β ^ 3 - p ^ 3 ≠ 0)
    (hsys : BSQTwoCompUZ p α β u z) (n m : ℤ)
    (hbfs_t : schwarzianS z (n + 1, m) ≠ 0) (hbfz_h : schwarzianZ z (n, m + 1) ≠ 0)
    (hbfs_h : schwarzianS z (n, m + 1) ≠ 0)
    (hbfz_h_sub : schwarzianZ z (n, m + 1) - schwarzianS z (n, m + 1) ≠ 0)
    (hden : (α ^ 3 - p ^ 3) - (β ^ 3 - p ^ 3) * schwarzianGamma u (n, m + 1) ≠ 0) :
    (schwarzianZ z (n + 1, m) - schwarzianS z (n + 1, m)) /
        (schwarzianZ z (n, m + 1) - schwarzianS z (n, m + 1)) =
      (schwarzianS z (n + 1, m) / schwarzianZ z (n, m + 1)) *
        ((β ^ 3 - p ^ 3) / (α ^ 3 - p ^ 3)) * schwarzianGamma u (n, m + 1) *
        (((α ^ 3 - p ^ 3) - (β ^ 3 - p ^ 3) * schwarzianGamma u (n + 1, m)) /
          ((α ^ 3 - p ^ 3) - (β ^ 3 - p ^ 3) * schwarzianGamma u (n, m + 1))) := by
  have h10 := hsys (n + 1) m
  have h01 := hsys n (m + 1)
  rw [bsqTwoCompUZQuad_def] at h10 h01
  simp only [shift2N_apply, shift2M_apply] at h10 h01
  have hgam_t : schwarzianGamma u (n + 1, m) =
      ((α ^ 3 - p ^ 3) * schwarzianZ z (n + 1, m)) /
        ((β ^ 3 - p ^ 3) * schwarzianS z (n + 1, m)) := by
    have hg : schwarzianGamma u (n + 1, m) = Field.crossRatio (u (n + 1 + 1, m))
        (u (n + 1, m)) (u (n + 1, m + 1)) (u (n + 1 + 1, m + 1)) := by
      simp only [schwarzianGamma, shift2N_apply, shift2M_apply]
    rw [hg, ← h10.1, schwarzianZ_apply, schwarzianS_apply]
  have hgam_h_eq : schwarzianGamma u (n, m + 1) =
      ((α ^ 3 - p ^ 3) * schwarzianZ z (n, m + 1)) /
        ((β ^ 3 - p ^ 3) * schwarzianS z (n, m + 1)) := by
    have hg : schwarzianGamma u (n, m + 1) = Field.crossRatio (u (n + 1, m + 1))
        (u (n, m + 1)) (u (n, m + 1 + 1)) (u (n + 1, m + 1 + 1)) := by
      simp only [schwarzianGamma, shift2N_apply, shift2M_apply]
    rw [hg, ← h01.1, schwarzianZ_apply, schwarzianS_apply]
  rw [hgam_h_eq] at hden
  rw [hgam_t, hgam_h_eq]
  set bfz_t := schwarzianZ z (n + 1, m)
  set bfs_t := schwarzianS z (n + 1, m)
  set bfz_h := schwarzianZ z (n, m + 1)
  set bfs_h := schwarzianS z (n, m + 1)
  have hden' : (α ^ 3 - p ^ 3) - (β ^ 3 - p ^ 3) * (((α ^ 3 - p ^ 3) * bfz_h) /
      ((β ^ 3 - p ^ 3) * bfs_h)) =
      ((α ^ 3 - p ^ 3) * (bfs_h - bfz_h)) / bfs_h := by
    field_simp [hb, hbfs_h]
  rw [hden'] at hden ⊢
  have hs_sub_z : bfs_h - bfz_h ≠ 0 := by
    intro h0; apply hden; rw [h0, mul_zero, zero_div]
  field_simp [ha, hb, hbfs_t, hbfz_h, hbfs_h, hbfz_h_sub, hs_sub_z]; ring

/-- Concrete rational counterexample refuting the literal printed equation `(4.31)`
(`main.tex:1877`), where all local two-component equations `(4.26a)` and nonvanishing conditions
hold on the stencil yet omitting `\wh{\Gamma}(u)` violates `(4.31)`. -/
theorem literal_4_31_counterexample :
    let p : ℚ := 0; let α : ℚ := 1; let β : ℚ := 2
    let u00 : ℚ := 0; let u10 : ℚ := 1; let u01 : ℚ := 2; let u11 : ℚ := 4
    let u20 : ℚ := 3; let u21 : ℚ := 5; let u02 : ℚ := 5; let u12 : ℚ := 7
    let z00 : ℚ := 0; let z10 : ℚ := 24; let z01 : ℚ := 1; let z11 : ℚ := -22
    let z20 : ℚ := -1080; let z21 : ℚ := 2094
    let z02 : ℚ := -5 / 18; let z12 : ℚ := 259 / 6
    let bfz_t := z20 - z10; let bfs_t := z11 - z10
    let bfz_h := z11 - z01; let bfs_h := z02 - z01
    let gam_t := Field.crossRatio u20 u10 u11 u21
    let gam_h := Field.crossRatio u11 u01 u02 u12
    BSQTwoCompUZQuad p α β u00 u10 u01 u11 z00 z10 z01 z11 ∧
    BSQTwoCompUZQuad p α β u10 u20 u11 u21 z10 z20 z11 z21 ∧
    BSQTwoCompUZQuad p α β u01 u11 u02 u12 z01 z11 z02 z12 ∧
    (bfz_t - bfs_t) / (bfz_h - bfs_h) =
      (bfs_t / bfz_h) * ((β ^ 3 - p ^ 3) / (α ^ 3 - p ^ 3)) * gam_h *
        (((α ^ 3 - p ^ 3) - (β ^ 3 - p ^ 3) * gam_t) /
          ((α ^ 3 - p ^ 3) - (β ^ 3 - p ^ 3) * gam_h)) ∧
    (bfz_t - bfs_t) / (bfz_h - bfs_h) ≠
      (bfs_t / bfz_h) * ((β ^ 3 - p ^ 3) / (α ^ 3 - p ^ 3)) *
        (((α ^ 3 - p ^ 3) - (β ^ 3 - p ^ 3) * gam_t) /
          ((α ^ 3 - p ^ 3) - (β ^ 3 - p ^ 3) * gam_h)) := by
  dsimp only
  simp only [bsqTwoCompUZQuad_def, Field.crossRatio_def]
  norm_num

end SchwarzianVariables

/-! ### 3. Nine-point lattice-Schwarzian BSQ equation `(4.32)` and `PGL(2, K)` invariance -/

section SchwarzianBSQEquation

variable {K : Type*} [Field K]

/-- Nine-point lattice-Schwarzian BSQ equation `\eqref{eq:sl2bsq}` (`(4.32)`,
`main.tex:1880–1883`). -/
def schwarzianBSQ9Pt (p α β u ut uh uth utt uhh utth uthh utthh : K) : Prop :=
  ((utthh - utth) * (uth - utt) * (ut - u)) /
      ((utthh - uthh) * (uhh - uth) * (uh - u)) =
    ((α ^ 3 - p ^ 3) * (utth - uth) * (utt - ut) -
        (β ^ 3 - p ^ 3) * (utth - utt) * (uth - ut)) /
      ((α ^ 3 - p ^ 3) * (uthh - uhh) * (uth - uh) -
        (β ^ 3 - p ^ 3) * (uthh - uth) * (uhh - uh))

theorem schwarzianBSQ9Pt_def (p α β u ut uh uth utt uhh utth uthh utthh : K) :
    schwarzianBSQ9Pt p α β u ut uh uth utt uhh utth uthh utthh =
      (((utthh - utth) * (uth - utt) * (ut - u)) /
          ((utthh - uthh) * (uhh - uth) * (uh - u)) =
        ((α ^ 3 - p ^ 3) * (utth - uth) * (utt - ut) -
            (β ^ 3 - p ^ 3) * (utth - utt) * (uth - ut)) /
          ((α ^ 3 - p ^ 3) * (uthh - uhh) * (uth - uh) -
            (β ^ 3 - p ^ 3) * (uthh - uth) * (uhh - uh))) := by
  rfl

/-- Lattice-Schwarzian BSQ equation `\eqref{eq:sl2bsq}` (`(4.32)`) on `ℤ × ℤ → K`. -/
def IsSchwarzianBSQ (p α β : K) (u : ℤ × ℤ → K) : Prop :=
  ∀ n m : ℤ,
    schwarzianBSQ9Pt p α β (u (n, m)) (u (n + 1, m)) (u (n, m + 1)) (u (n + 1, m + 1))
      (u (n + 2, m)) (u (n, m + 2)) (u (n + 2, m + 1)) (u (n + 1, m + 2))
      (u (n + 2, m + 2))

theorem isSchwarzianBSQ_def (p α β : K) (u : ℤ × ℤ → K) :
    IsSchwarzianBSQ p α β u =
      ∀ n m : ℤ,
        schwarzianBSQ9Pt p α β (u (n, m)) (u (n + 1, m)) (u (n, m + 1)) (u (n + 1, m + 1))
          (u (n + 2, m)) (u (n, m + 2)) (u (n + 2, m + 1)) (u (n + 1, m + 2))
          (u (n + 2, m + 2)) := by
  rfl

private lemma schwarzian_alg_elim
    (A B d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 : K)
    (hd2 : d2 ≠ 0) (hd3 : d3 ≠ 0) (hd4 : d4 ≠ 0) (hd5 : d5 ≠ 0) (hd6 : d6 ≠ 0) (hd7 : d7 ≠ 0)
    (hd8 : d8 ≠ 0) (hd9 : d9 ≠ 0) (hd12 : d12 ≠ 0) (hd13 : d13 ≠ 0) (hd14 : d14 ≠ 0)
    (hden46 : A * d8 * d9 - B * d2 * d7 ≠ 0)
    (heq : (d1 * d2) / (d3 * d4) =
      (d5 / d6) * ((d2 * d7) / (d8 * d9)) *
        ((A - B * ((d10 * d11) / (d4 * d12))) / (A - B * ((d2 * d7) / (d8 * d9)))) *
        ((d13 * d12) / (d14 * d7))) :
    (d1 * d14 * d6) / (d3 * d13 * d5) =
      (A * d4 * d12 - B * d10 * d11) / (A * d8 * d9 - B * d2 * d7) := by
  have hden46' : d8 * d9 * A - d2 * d7 * B ≠ 0 := by
    intro h0; apply hden46; linear_combination h0
  have hden' : A - B * ((d2 * d7) / (d8 * d9)) = (A * d8 * d9 - B * d2 * d7) / (d8 * d9) := by
    field_simp [hd8, hd9]
  rw [hden'] at heq
  have hd_lhs : d3 * d13 * d5 ≠ 0 := mul_ne_zero (mul_ne_zero hd3 hd13) hd5
  rw [div_eq_div_iff hd_lhs hden46]
  field_simp [hd3, hd4, hd6, hd7, hd8, hd9, hd12, hd14, hden46, hden46'] at heq
  linear_combination heq

/-- Pointwise derivation of `(4.32)` from the two-component system `(4.26a)` via `(4.30)` and
repaired `(4.31)`. -/
theorem twoCompUZ_to_schwarzianBSQ_at {p α β : K} {u z : ℤ × ℤ → K}
    (ha : α ^ 3 - p ^ 3 ≠ 0) (hb : β ^ 3 - p ^ 3 ≠ 0)
    (hsys : BSQTwoCompUZ p α β u z) (n m : ℤ)
    (hut_uh : u (n + 1, m) - u (n, m + 1) ≠ 0)
    (hut_uh_t : u (n + 2, m) - u (n + 1, m + 1) ≠ 0)
    (hut_uh_h : u (n + 1, m + 1) - u (n, m + 2) ≠ 0)
    (hut_u : u (n + 1, m) - u (n, m) ≠ 0)
    (huh_u : u (n, m + 1) - u (n, m) ≠ 0)
    (hutt_ut : u (n + 2, m) - u (n + 1, m) ≠ 0)
    (huhh_uh : u (n, m + 2) - u (n, m + 1) ≠ 0)
    (huth_uh : u (n + 1, m + 1) - u (n, m + 1) ≠ 0)
    (hutth_uth : u (n + 2, m + 1) - u (n + 1, m + 1) ≠ 0)
    (huthh_uhh : u (n + 1, m + 2) - u (n, m + 2) ≠ 0)
    (hutthh_uthh : u (n + 2, m + 2) - u (n + 1, m + 2) ≠ 0)
    (hbfz_bfs : schwarzianZ z (n, m) - schwarzianS z (n, m) ≠ 0)
    (hbfs_t : schwarzianS z (n + 1, m) ≠ 0)
    (hbfz_h : schwarzianZ z (n, m + 1) ≠ 0)
    (hbfs_h : schwarzianS z (n, m + 1) ≠ 0)
    (hbfs_th : schwarzianS z (n + 1, m + 1) ≠ 0)
    (hbfz_h_sub : schwarzianZ z (n, m + 1) - schwarzianS z (n, m + 1) ≠ 0)
    (hden46 : (α ^ 3 - p ^ 3) * (u (n + 1, m + 2) - u (n, m + 2)) *
        (u (n + 1, m + 1) - u (n, m + 1)) -
      (β ^ 3 - p ^ 3) * (u (n + 1, m + 2) - u (n + 1, m + 1)) *
        (u (n, m + 2) - u (n, m + 1)) ≠ 0) :
    schwarzianBSQ9Pt p α β (u (n, m)) (u (n + 1, m)) (u (n, m + 1)) (u (n + 1, m + 1))
      (u (n + 2, m)) (u (n, m + 2)) (u (n + 2, m + 1)) (u (n + 1, m + 2))
      (u (n + 2, m + 2)) := by
  have hgam_h_ne : schwarzianGamma u (n, m + 1) ≠ 0 := by
    have h28 := (twoCompUZ_to_4_28 hsys n (m + 1) (by simpa [add_assoc] using hut_uh_h)).1
    rw [← h28]
    exact mul_ne_zero (div_ne_zero ha hb) (div_ne_zero hbfz_h hbfs_h)
  have hden45b : (α ^ 3 - p ^ 3) - (β ^ 3 - p ^ 3) * schwarzianGamma u (n, m + 1) ≠ 0 := by
    rw [schwarzianGamma_apply]
    intro h0; apply hden46
    have hh : ((α ^ 3 - p ^ 3) * ((u (n + 1, m + 2) - u (n, m + 2)) *
          (u (n + 1, m + 1) - u (n, m + 1))) -
        (β ^ 3 - p ^ 3) * ((u (n + 1, m + 2) - u (n + 1, m + 1)) *
          (u (n, m + 2) - u (n, m + 1)))) /
        ((u (n + 1, m + 2) - u (n, m + 2)) * (u (n + 1, m + 1) - u (n, m + 1))) = 0 := by
      simp only [add_assoc, show (1 : ℤ) + 1 = 2 by ring] at h0
      rw [← h0]; field_simp [huthh_uhh, huth_uh]
    have hnum := (div_eq_zero_iff.mp hh).resolve_right (mul_ne_zero huthh_uhh huth_uh)
    linear_combination hnum
  have h30 := schwarzian_4_30 ha hb hsys n m hut_uh_t hut_uh_h hbfz_h_sub huhh_uh hbfs_th
  have h31 := schwarzian_4_31_repaired ha hb hsys n m hbfs_t hbfz_h hbfs_h
    hbfz_h_sub hden45b
  have h29 := twoCompUZ_to_4_29 hsys n m hut_uh
  simp only [shift2M_apply, shift2N_apply] at h29
  have hs_z_ratio : schwarzianS z (n + 1, m) / schwarzianZ z (n, m + 1) =
      (u (n, m + 1) - u (n, m)) / (u (n + 1, m) - u (n, m)) := by
    rw [h29.2.1, h29.2.2]
    field_simp [hut_uh, hut_u, hbfz_bfs]
  have hcombined : ((β ^ 3 - p ^ 3) / (α ^ 3 - p ^ 3)) * schwarzianGamma u (n + 1, m + 1) =
      (((u (n, m + 1) - u (n, m)) / (u (n + 1, m) - u (n, m))) *
          ((β ^ 3 - p ^ 3) / (α ^ 3 - p ^ 3)) * schwarzianGamma u (n, m + 1) *
          (((α ^ 3 - p ^ 3) - (β ^ 3 - p ^ 3) * schwarzianGamma u (n + 1, m)) /
            ((α ^ 3 - p ^ 3) - (β ^ 3 - p ^ 3) * schwarzianGamma u (n, m + 1)))) *
        (((u (n, m + 2) - u (n + 1, m + 1)) * (u (n + 2, m) - u (n + 1, m))) /
          ((u (n + 1, m + 1) - u (n + 2, m)) * (u (n, m + 2) - u (n, m + 1)))) := by
    have h1 := h30.1.trans h30.2
    have hfrac : ((schwarzianZ z (n + 1, m) - schwarzianS z (n + 1, m)) *
          (u (n, m + 2) - u (n + 1, m + 1)) * (u (n + 2, m) - u (n + 1, m))) /
        ((schwarzianZ z (n, m + 1) - schwarzianS z (n, m + 1)) *
          (u (n + 1, m + 1) - u (n + 2, m)) * (u (n, m + 2) - u (n, m + 1))) =
        ((schwarzianZ z (n + 1, m) - schwarzianS z (n + 1, m)) /
          (schwarzianZ z (n, m + 1) - schwarzianS z (n, m + 1))) *
        (((u (n, m + 2) - u (n + 1, m + 1)) * (u (n + 2, m) - u (n + 1, m))) /
          ((u (n + 1, m + 1) - u (n + 2, m)) * (u (n, m + 2) - u (n, m + 1)))) := by
      simp only [div_eq_mul_inv, mul_inv]; ring
    rw [hfrac, h31, hs_z_ratio] at h1
    exact h1
  have hba : (β ^ 3 - p ^ 3) / (α ^ 3 - p ^ 3) ≠ 0 := div_ne_zero hb ha
  have hgam_eq : schwarzianGamma u (n + 1, m + 1) =
      ((u (n, m + 1) - u (n, m)) / (u (n + 1, m) - u (n, m))) * schwarzianGamma u (n, m + 1) *
        (((α ^ 3 - p ^ 3) - (β ^ 3 - p ^ 3) * schwarzianGamma u (n + 1, m)) /
          ((α ^ 3 - p ^ 3) - (β ^ 3 - p ^ 3) * schwarzianGamma u (n, m + 1))) *
        (((u (n, m + 2) - u (n + 1, m + 1)) * (u (n + 2, m) - u (n + 1, m))) /
          ((u (n + 1, m + 1) - u (n + 2, m)) * (u (n, m + 2) - u (n, m + 1)))) := by
    apply mul_left_cancel₀ hba
    rw [hcombined]; ring
  rw [schwarzianGamma_apply, schwarzianGamma_apply, schwarzianGamma_apply] at hgam_eq
  simp only [add_assoc, show (1 : ℤ) + 1 = 2 by ring] at hgam_eq
  have huth_utt : u (n + 1, m + 1) - u (n + 2, m) ≠ 0 := by
    intro h0; apply hut_uh_t; linear_combination -h0
  have huhh_uth : u (n, m + 2) - u (n + 1, m + 1) ≠ 0 := by
    intro h0; apply hut_uh_h; linear_combination -h0
  have h112_111 : u (n + 1, m + 2) - u (n + 1, m + 1) ≠ 0 := by
    intro h0; apply hgam_h_ne
    simp only [schwarzianGamma_apply, add_assoc, show (1 : ℤ) + 1 = 2 by ring, h0, zero_mul,
      zero_div]
  have hden46' : (α ^ 3 - p ^ 3) * (u (n + 1, m + 2) - u (n, m + 2)) *
        (u (n + 1, m + 1) - u (n, m + 1)) -
      (β ^ 3 - p ^ 3) * (u (n + 1, m + 2) - u (n + 1, m + 1)) *
        (u (n, m + 2) - u (n, m + 1)) ≠ 0 := hden46
  rw [schwarzianBSQ9Pt_def]
  have hres := schwarzian_alg_elim (α ^ 3 - p ^ 3) (β ^ 3 - p ^ 3)
    (u (n + 2, m + 2) - u (n + 2, m + 1)) (u (n + 1, m + 2) - u (n + 1, m + 1))
    (u (n + 2, m + 2) - u (n + 1, m + 2)) (u (n + 2, m + 1) - u (n + 1, m + 1))
    (u (n, m + 1) - u (n, m)) (u (n + 1, m) - u (n, m))
    (u (n, m + 2) - u (n, m + 1)) (u (n + 1, m + 2) - u (n, m + 2))
    (u (n + 1, m + 1) - u (n, m + 1)) (u (n + 2, m + 1) - u (n + 2, m))
    (u (n + 1, m + 1) - u (n + 1, m)) (u (n + 2, m) - u (n + 1, m))
    (u (n, m + 2) - u (n + 1, m + 1)) (u (n + 1, m + 1) - u (n + 2, m))
    h112_111 hutthh_uthh hutth_uth huh_u hut_u huhh_uh huthh_uhh huth_uh hutt_ut huhh_uth
    huth_utt (by simpa only [mul_assoc] using hden46') hgam_eq
  simpa only [mul_assoc] using hres

/-- Lattice-wide derivation of the nine-point Schwarzian BSQ equation `(4.32)` from the
two-component `(u, z)` system `(4.26a)`. -/
theorem twoCompUZ_to_schwarzianBSQ {p α β : K} {u z : ℤ × ℤ → K}
    (ha : α ^ 3 - p ^ 3 ≠ 0) (hb : β ^ 3 - p ^ 3 ≠ 0)
    (hsys : BSQTwoCompUZ p α β u z)
    (hut_uh : ∀ n m : ℤ, u (n + 1, m) - u (n, m + 1) ≠ 0)
    (hut_u : ∀ n m : ℤ, u (n + 1, m) - u (n, m) ≠ 0)
    (huh_u : ∀ n m : ℤ, u (n, m + 1) - u (n, m) ≠ 0)
    (huth_uh : ∀ n m : ℤ, u (n + 1, m + 1) - u (n, m + 1) ≠ 0)
    (hbfz_bfs : ∀ n m : ℤ, schwarzianZ z (n, m) - schwarzianS z (n, m) ≠ 0)
    (hbfs : ∀ n m : ℤ, schwarzianS z (n, m) ≠ 0)
    (hbfz : ∀ n m : ℤ, schwarzianZ z (n, m) ≠ 0)
    (hden46 : ∀ n m : ℤ, (α ^ 3 - p ^ 3) * (u (n + 1, m + 2) - u (n, m + 2)) *
        (u (n + 1, m + 1) - u (n, m + 1)) -
      (β ^ 3 - p ^ 3) * (u (n + 1, m + 2) - u (n + 1, m + 1)) *
        (u (n, m + 2) - u (n, m + 1)) ≠ 0) :
    IsSchwarzianBSQ p α β u := by
  intro n m
  exact twoCompUZ_to_schwarzianBSQ_at ha hb hsys n m (hut_uh n m)
    (by simpa [add_assoc] using hut_uh (n + 1) m)
    (by simpa [add_assoc] using hut_uh n (m + 1))
    (hut_u n m) (huh_u n m)
    (by simpa [add_assoc] using hut_u (n + 1) m)
    (by simpa [add_assoc] using huh_u n (m + 1))
    (huth_uh n m)
    (by simpa [add_assoc] using huth_uh (n + 1) m)
    (by simpa [add_assoc] using huth_uh n (m + 1))
    (by simpa [add_assoc] using huth_uh (n + 1) (m + 1))
    (hbfz_bfs n m) (hbfs (n + 1) m) (hbfz n (m + 1)) (hbfs n (m + 1)) (hbfs (n + 1) (m + 1))
    (hbfz_bfs n (m + 1)) (hden46 n m)

/-- Lattice-wide derivation of `(4.32)` for the second component `v` from `BSQTwoCompVZ` `(4.26b)`,
reducing directly to `twoCompUZ_to_schwarzianBSQ` via the inversion `z ↦ z⁻¹`. -/
theorem twoCompVZ_to_schwarzianBSQ {p α β : K} {v z : ℤ × ℤ → K}
    (ha : α ^ 3 - p ^ 3 ≠ 0) (hb : β ^ 3 - p ^ 3 ≠ 0)
    (hsys : BSQTwoCompVZ p α β v z)
    (hz0 : ∀ q : ℤ × ℤ, z q ≠ 0)
    (hzh_z : ∀ n m : ℤ, shift2M z (n, m) - z (n, m) ≠ 0)
    (hvh_vt : ∀ n m : ℤ, shift2M v (n, m) - shift2N v (n, m) ≠ 0)
    (hden_vz : ∀ n m : ℤ, shift2N z (n, m) * (shift2M v (n, m) - v (n, m)) -
      shift2M z (n, m) * (shift2N v (n, m) - v (n, m)) ≠ 0)
    (hvt_vh : ∀ n m : ℤ, v (n + 1, m) - v (n, m + 1) ≠ 0)
    (hvt_v : ∀ n m : ℤ, v (n + 1, m) - v (n, m) ≠ 0)
    (hvh_v : ∀ n m : ℤ, v (n, m + 1) - v (n, m) ≠ 0)
    (hvth_vh : ∀ n m : ℤ, v (n + 1, m + 1) - v (n, m + 1) ≠ 0)
    (hwbfz_bfs : ∀ n m : ℤ, schwarzianZ (fun q ↦ (z q)⁻¹) (n, m) -
      schwarzianS (fun q ↦ (z q)⁻¹) (n, m) ≠ 0)
    (hwbfs : ∀ n m : ℤ, schwarzianS (fun q ↦ (z q)⁻¹) (n, m) ≠ 0)
    (hwbfz : ∀ n m : ℤ, schwarzianZ (fun q ↦ (z q)⁻¹) (n, m) ≠ 0)
    (hden46 : ∀ n m : ℤ, (α ^ 3 - p ^ 3) * (v (n + 1, m + 2) - v (n, m + 2)) *
        (v (n + 1, m + 1) - v (n, m + 1)) -
      (β ^ 3 - p ^ 3) * (v (n + 1, m + 2) - v (n + 1, m + 1)) *
        (v (n, m + 2) - v (n, m + 1)) ≠ 0) :
    IsSchwarzianBSQ p α β v := by
  let w : ℤ × ℤ → K := fun q ↦ (z q)⁻¹
  have hsys_w : BSQTwoCompUZ p α β v w := by
    intro n m
    have hq := hsys n m
    have hzh' := hzh_z n m
    have hvh' := hvh_vt n m
    have hden' := hden_vz n m
    simp only [shift2N_apply, shift2M_apply] at hq hzh' hvh' hden'
    simp only [w, shift2N_apply, shift2M_apply]
    exact bsqTwoCompVZQuad_to_uzQuad hb (hz0 (n, m)) (hz0 (n + 1, m)) (hz0 (n, m + 1))
      hzh' hvh' hden' hq
  exact twoCompUZ_to_schwarzianBSQ ha hb hsys_w hvt_vh hvt_v hvh_v hvth_vh hwbfz_bfs
    hwbfs hwbfz hden46

/-- Linear fractional transformation `(m₁₁ x + m₁₂) / (m₂₁ x + m₂₂)` induced by a `2 × 2`
matrix `M`. -/
def moebiusAct (M : Matrix (Fin 2) (Fin 2) K) (x : K) : K :=
  (M 0 0 * x + M 0 1) / (M 1 0 * x + M 1 1)

theorem moebiusAct_def (M : Matrix (Fin 2) (Fin 2) K) (x : K) :
    moebiusAct M x = (M 0 0 * x + M 0 1) / (M 1 0 * x + M 1 1) := by
  rfl

/-- Scalar multiples `c • M` (`c ≠ 0`) act identically under `moebiusAct`, descending cleanly to
`PGL(2, K)` (`Matrix.ProjGenLinGroup (Fin 2) K`). -/
theorem moebiusAct_scalar (M : Matrix (Fin 2) (Fin 2) K) {c : K} (hc : c ≠ 0) (x : K) :
    moebiusAct (c • M) x = moebiusAct M x := by
  simp only [moebiusAct_def, Matrix.smul_apply, smul_eq_mul]
  rw [show c * M 0 0 * x + c * M 0 1 = c * (M 0 0 * x + M 0 1) by ring,
    show c * M 1 0 * x + c * M 1 1 = c * (M 1 0 * x + M 1 1) by ring,
    mul_div_mul_left _ _ hc]

/-- `PGL(2, K)` Möbius invariance of the nine-point lattice-Schwarzian BSQ equation
`\eqref{eq:sl2bsq}` (`(4.32)`): for any `g : PGL(2, K)` and any representative
`M : Matrix.GeneralLinearGroup (Fin 2) K` with `Matrix.ProjGenLinGroup.mk M = g` (scalar multiples
`c • M` act identically by `moebiusAct_scalar`), `moebiusAct M.1` preserves `schwarzianBSQ9Pt`
via `TauCeti.moebius_sub_moebius`. -/
theorem schwarzianBSQ9Pt_moebius_invariant (g : Matrix.ProjGenLinGroup (Fin 2) K)
    {p α β u ut uh uth utt uhh utth uthh utthh : K} :
    ∀ M : Matrix.GeneralLinearGroup (Fin 2) K, Matrix.ProjGenLinGroup.mk M = g →
      M.1 1 0 * u + M.1 1 1 ≠ 0 →
      M.1 1 0 * ut + M.1 1 1 ≠ 0 →
      M.1 1 0 * uh + M.1 1 1 ≠ 0 →
      M.1 1 0 * uth + M.1 1 1 ≠ 0 →
      M.1 1 0 * utt + M.1 1 1 ≠ 0 →
      M.1 1 0 * uhh + M.1 1 1 ≠ 0 →
      M.1 1 0 * utth + M.1 1 1 ≠ 0 →
      M.1 1 0 * uthh + M.1 1 1 ≠ 0 →
      M.1 1 0 * utthh + M.1 1 1 ≠ 0 →
      (utthh - uthh) * (uhh - uth) * (uh - u) ≠ 0 →
      ((α ^ 3 - p ^ 3) * (uthh - uhh) * (uth - uh) -
        (β ^ 3 - p ^ 3) * (uthh - uth) * (uhh - uh)) ≠ 0 →
      (moebiusAct M.1 utthh - moebiusAct M.1 uthh) * (moebiusAct M.1 uhh - moebiusAct M.1 uth) *
        (moebiusAct M.1 uh - moebiusAct M.1 u) ≠ 0 →
      ((α ^ 3 - p ^ 3) * (moebiusAct M.1 uthh - moebiusAct M.1 uhh) *
          (moebiusAct M.1 uth - moebiusAct M.1 uh) -
        (β ^ 3 - p ^ 3) * (moebiusAct M.1 uthh - moebiusAct M.1 uth) *
          (moebiusAct M.1 uhh - moebiusAct M.1 uh)) ≠ 0 →
      schwarzianBSQ9Pt p α β u ut uh uth utt uhh utth uthh utthh →
      schwarzianBSQ9Pt p α β (moebiusAct M.1 u) (moebiusAct M.1 ut) (moebiusAct M.1 uh)
        (moebiusAct M.1 uth) (moebiusAct M.1 utt) (moebiusAct M.1 uhh)
        (moebiusAct M.1 utth) (moebiusAct M.1 uthh) (moebiusAct M.1 utthh) := by
  intro M _ hd0 hdt hdh hdth hdtt hdhh hdtth hdthh hdtthh hlhs hrhs hlhs' hrhs' h
  have hMdet : M.1 0 0 * M.1 1 1 - M.1 0 1 * M.1 1 0 ≠ 0 := by
    rw [← Matrix.det_fin_two]; exact M.det.isUnit.ne_zero
  have hsub : ∀ {x y : K}, M.1 1 0 * x + M.1 1 1 ≠ 0 → M.1 1 0 * y + M.1 1 1 ≠ 0 →
      moebiusAct M.1 x - moebiusAct M.1 y =
        (M.1 0 0 * M.1 1 1 - M.1 0 1 * M.1 1 0) * (x - y) /
          ((M.1 1 0 * x + M.1 1 1) * (M.1 1 0 * y + M.1 1 1)) := by
    intro x y hx hy; rw [moebiusAct_def, moebiusAct_def]
    exact TauCeti.moebius_sub_moebius hy hx
  rw [schwarzianBSQ9Pt_def, div_eq_div_iff hlhs hrhs] at h
  rw [schwarzianBSQ9Pt_def, div_eq_div_iff hlhs' hrhs']
  rw [hsub hdtthh hdtth, hsub hdth hdtt, hsub hdt hd0, hsub hdtthh hdthh, hsub hdhh hdth,
    hsub hdh hd0, hsub hdtth hdth, hsub hdtt hdt, hsub hdtth hdtt, hsub hdth hdt,
    hsub hdthh hdhh, hsub hdth hdh, hsub hdthh hdth, hsub hdhh hdh]
  field_simp [hd0, hdt, hdh, hdth, hdtt, hdhh, hdtth, hdthh, hdtthh, hMdet]
  linear_combination h

/-- Full lattice-system `PGL(2, K)` Möbius invariance of `IsSchwarzianBSQ` (`\eqref{eq:sl2bsq}`,
`(4.32)`): for every `g : PGL(2, K)` and representative `M : GL (Fin 2) K` with
`Matrix.ProjGenLinGroup.mk M = g`, `moebiusAct M.1` preserves `IsSchwarzianBSQ`. -/
theorem isSchwarzianBSQ_moebius_invariant (g : Matrix.ProjGenLinGroup (Fin 2) K) {p α β : K}
    {u : ℤ × ℤ → K} (hsys : IsSchwarzianBSQ p α β u)
    (hlhs : ∀ n m : ℤ, (u (n + 2, m + 2) - u (n + 1, m + 2)) *
      (u (n, m + 2) - u (n + 1, m + 1)) * (u (n, m + 1) - u (n, m)) ≠ 0)
    (hrhs : ∀ n m : ℤ, ((α ^ 3 - p ^ 3) * (u (n + 1, m + 2) - u (n, m + 2)) *
        (u (n + 1, m + 1) - u (n, m + 1)) -
      (β ^ 3 - p ^ 3) * (u (n + 1, m + 2) - u (n + 1, m + 1)) *
        (u (n, m + 2) - u (n, m + 1))) ≠ 0) :
    ∀ M : Matrix.GeneralLinearGroup (Fin 2) K, Matrix.ProjGenLinGroup.mk M = g →
      (∀ q : ℤ × ℤ, M.1 1 0 * u q + M.1 1 1 ≠ 0) →
      (∀ n m : ℤ, (moebiusAct M.1 (u (n + 2, m + 2)) - moebiusAct M.1 (u (n + 1, m + 2))) *
        (moebiusAct M.1 (u (n, m + 2)) - moebiusAct M.1 (u (n + 1, m + 1))) *
        (moebiusAct M.1 (u (n, m + 1)) - moebiusAct M.1 (u (n, m))) ≠ 0) →
      (∀ n m : ℤ, ((α ^ 3 - p ^ 3) * (moebiusAct M.1 (u (n + 1, m + 2)) -
            moebiusAct M.1 (u (n, m + 2))) *
          (moebiusAct M.1 (u (n + 1, m + 1)) - moebiusAct M.1 (u (n, m + 1))) -
        (β ^ 3 - p ^ 3) * (moebiusAct M.1 (u (n + 1, m + 2)) -
            moebiusAct M.1 (u (n + 1, m + 1))) *
          (moebiusAct M.1 (u (n, m + 2)) - moebiusAct M.1 (u (n, m + 1)))) ≠ 0) →
      IsSchwarzianBSQ p α β (fun q ↦ moebiusAct M.1 (u q)) := by
  intro M _ hd hlhs' hrhs' n m
  have hMdet : M.1 0 0 * M.1 1 1 - M.1 0 1 * M.1 1 0 ≠ 0 := by
    rw [← Matrix.det_fin_two]; exact M.det.isUnit.ne_zero
  have hsub : ∀ {x y : K}, M.1 1 0 * x + M.1 1 1 ≠ 0 → M.1 1 0 * y + M.1 1 1 ≠ 0 →
      moebiusAct M.1 x - moebiusAct M.1 y =
        (M.1 0 0 * M.1 1 1 - M.1 0 1 * M.1 1 0) * (x - y) /
          ((M.1 1 0 * x + M.1 1 1) * (M.1 1 0 * y + M.1 1 1)) := by
    intro x y hx hy; rw [moebiusAct_def, moebiusAct_def]
    exact TauCeti.moebius_sub_moebius hy hx
  have h := hsys n m
  rw [schwarzianBSQ9Pt_def, div_eq_div_iff (hlhs n m) (hrhs n m)] at h
  rw [schwarzianBSQ9Pt_def, div_eq_div_iff (hlhs' n m) (hrhs' n m)]
  rw [hsub (hd (n + 2, m + 2)) (hd (n + 2, m + 1)),
    hsub (hd (n + 1, m + 1)) (hd (n + 2, m)), hsub (hd (n + 1, m)) (hd (n, m)),
    hsub (hd (n + 2, m + 2)) (hd (n + 1, m + 2)), hsub (hd (n, m + 2)) (hd (n + 1, m + 1)),
    hsub (hd (n, m + 1)) (hd (n, m)), hsub (hd (n + 2, m + 1)) (hd (n + 1, m + 1)),
    hsub (hd (n + 2, m)) (hd (n + 1, m)), hsub (hd (n + 2, m + 1)) (hd (n + 2, m)),
    hsub (hd (n + 1, m + 1)) (hd (n + 1, m)), hsub (hd (n + 1, m + 2)) (hd (n, m + 2)),
    hsub (hd (n + 1, m + 1)) (hd (n, m + 1)), hsub (hd (n + 1, m + 2)) (hd (n + 1, m + 1)),
    hsub (hd (n, m + 2)) (hd (n, m + 1))]
  field_simp [hd (n, m), hd (n + 1, m), hd (n, m + 1), hd (n + 1, m + 1), hd (n + 2, m),
    hd (n, m + 2), hd (n + 2, m + 1), hd (n + 1, m + 2), hd (n + 2, m + 2), hMdet]
  linear_combination h

/-- Joint rational non-vacuity witness showing all four square equations `(4.26a)`, `(4.30)`,
repaired `(4.31)`, and the nine-point lattice-Schwarzian BSQ equation `(4.32)` hold
simultaneously in `ℚ`. -/
theorem schwarzianBSQ9Pt_nonvacuous :
    let p : ℚ := 0; let α : ℚ := 1; let β : ℚ := 2
    let u00 : ℚ := 0; let u10 : ℚ := 1; let u01 : ℚ := 2; let u11 : ℚ := 4
    let u20 : ℚ := 3; let u21 : ℚ := 5; let u02 : ℚ := 5; let u12 : ℚ := 7
    let u22 : ℚ := 38 / 3
    let z00 : ℚ := 0; let z10 : ℚ := 24; let z01 : ℚ := 1; let z11 : ℚ := -22
    let z20 : ℚ := -1080; let z21 : ℚ := 2094
    let z02 : ℚ := -5 / 18; let z12 : ℚ := 259 / 6; let z22 : ℚ := -3929 / 4
    BSQTwoCompUZQuad p α β u00 u10 u01 u11 z00 z10 z01 z11 ∧
    BSQTwoCompUZQuad p α β u10 u20 u11 u21 z10 z20 z11 z21 ∧
    BSQTwoCompUZQuad p α β u01 u11 u02 u12 z01 z11 z02 z12 ∧
    BSQTwoCompUZQuad p α β u11 u21 u12 u22 z11 z21 z12 z22 ∧
    schwarzianBSQ9Pt p α β u00 u10 u01 u11 u20 u02 u21 u12 u22 := by
  dsimp only
  simp only [bsqTwoCompUZQuad_def, Field.crossRatio_def, schwarzianBSQ9Pt_def]
  norm_num

end SchwarzianBSQEquation

end Papers.arxiv_2601_05565
