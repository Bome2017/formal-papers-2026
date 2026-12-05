module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuyang Wang, "Morrey's Derivation of
   Hydrodynamics from Statistical Mechanics: A Modern Exposition", arXiv:2608.10612,
   https://arxiv.org/abs/2608.10612. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Topology.UniformSpace.UniformConvergence
public import Papers.arxiv_2608_10612.CellJacobian
public import Papers.arxiv_2608_10612.Defs

import PaperLib.Analysis.SpecialFunctions.GaussHypergeomSum
import PaperLib.Analysis.SpecialFunctions.Polygamma
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.MeasureTheory.Group.Integral

/-!
# Iterated Velocity Integrals, One-Cell Factorization, and Conjecture 3

Formalization of the iterated velocity integration `(5.14)`–`(5.16)`, Wendel prefactor asymptotics
`hatK c l → 1`, one-cell energy splitting `(5.17)`–`(5.22)`, and Open Conjecture 3
(`\label{conj:cell}`) of *Morrey's Derivation of Hydrodynamics from Statistical Mechanics: A Modern
Exposition* (`arXiv:2608.10612`, Sections 5.3–5.5).

## Main declarations

* `Papers.«arxiv-2608.10612».iterVelIntegral`, `Papers.«arxiv-2608.10612».cellPrefactor`,
  `Papers.«arxiv-2608.10612».iterVelIntegral_zero_eq`,
  `Papers.«arxiv-2608.10612».iterVelIntegral_eq`,
  `Papers.«arxiv-2608.10612».iterated_velocity_integral_eq`: iterated velocity integration
  `(5.14)` and `(5.16)`.
* `Papers.«arxiv-2608.10612».hatK`, `Papers.«arxiv-2608.10612».hatK_eq_div_cellPrefactor`,
  `Papers.«arxiv-2608.10612».tendsto_hatK_one`,
  `Papers.«arxiv-2608.10612».cellPrefactorPrinted`,
  `Papers.«arxiv-2608.10612».hatK_printed_zero_ne_one`,
  `Papers.«arxiv-2608.10612».tendsto_hatK_printed_atTop`,
  `Papers.«arxiv-2608.10612».tendsto_hatK_printed_ratio_atTop`: Wendel prefactor convergence and
  counterexample to the printed exponent without `l`.
* `Papers.«arxiv-2608.10612».oneCell_energy_splitting_eq`,
  `Papers.«arxiv-2608.10612».C_Nkl_pow`, `Papers.«arxiv-2608.10612».C_Nkl`,
  `Papers.«arxiv-2608.10612».D_Nkl_pow`, `Papers.«arxiv-2608.10612».gamma_Nkl`,
  `Papers.«arxiv-2608.10612».B_shifted`,
  `Papers.«arxiv-2608.10612».kappaNl_oneCell_eq`,
  `Papers.«arxiv-2608.10612».phiNl_oneCell`,
  `Papers.«arxiv-2608.10612».phiGeneral`,
  `Papers.«arxiv-2608.10612».OneCellLimitConjecture`: one-cell splitting, `(5.17)` to
  `(5.20)`/`(5.22)`, and Conjecture 3 (`\label{conj:cell}`).

## Source correspondence

* `main.tex` (`arXiv:2608.10612`):
  - Section 5.3 `(5.14)`, `(5.16)` (lines 1246–1346): `iterVelIntegral_zero_eq` through
    `tendsto_hatK_printed_ratio_atTop`.
  - Section 5.4–5.5 `(5.17)`–`(5.22)` and `\label{conj:cell}` (lines 1347–1652):
    `joinConfig` through `OneCellLimitConjecture`.

## Formalization notes

* Section 5.3 `(5.16)` (line 1338) writes `(3c/2)^{3/2}` instead of `(3c/2)^{3l/2}`, and Remark
  `(iii)` cancels `(3c/2)^{3/2}`; with `l` omitted, `K̂_{c,0} ≠ 1`, `K̂_{c,l} → +∞` (`l ≥ 2`),
  and the ratio diverges (`l ≥ 1`), whereas `(3c/2)^{3l/2}` yields `K̂_{c,l} → 1`.
* Section 5.4 Remark `(i)` omits `2` in `W_{Nl}`/`W_{Nl}^{**}` over `i < j`, `(5.22)` omits `K`
  and `j ≠ k` in `W_l` (and suppresses `c_{Nl}`), and `(5.20)` differs from `(5.17)` by the
  finite-`N` residual
  `C_{N,k_0,l}(B')^{k_0-k_1} * (C_{N,k_0,l}^{n-k_0}(B) / C_{N,k_0,0}^{n-k_0}(B))`.

See `Papers/arxiv-2608.10612/README.md` (`## Formalization Notes`) for details.
-/

@[expose] public section

noncomputable section

open Bornology Filter Finset MeasureTheory Metric Real Set
open scoped InnerProductSpace Nat RealInnerProductSpace Topology

namespace Papers.arxiv_2608_10612

/-! ### 1. Iterated Velocity Integrals and Repaired Prefactor Asymptotics -/

/-- Iterated velocity-space integral over `(v_{l+1}, …, v_{c-2}, v_{c-1}^1, v_{c-1}^2)` of
`K_p^{-1/2}` with `k = c - 2 - l` free 3D velocity integrations. -/
def iterVelIntegral : ℕ → ℝ → Space3 → ℝ
  | 0, R, A =>
      ∫ w in {w : ℝ × ℝ | 0 < R - (1 / 2 : ℝ) * ‖A‖ ^ 2 -
          2 * ((w.1 + (1 / 2 : ℝ) * A 1) ^ 2 + (w.2 + (1 / 2 : ℝ) * A 2) ^ 2)},
        (R - (1 / 2 : ℝ) * ‖A‖ ^ 2 -
          2 * ((w.1 + (1 / 2 : ℝ) * A 1) ^ 2 + (w.2 + (1 / 2 : ℝ) * A 2) ^ 2)) ^ (-1 / 2 : ℝ)
  | k + 1, R, A => ∫ v : Space3, iterVelIntegral k (R - ‖v‖ ^ 2) (A + v)

/-- Repaired cell prefactor `K_{c,l}` carrying the exact `(3c/2)^{3l/2}` exponent. -/
def cellPrefactor (c l : ℕ) (εp : ℝ) : ℝ :=
  ((2 : ℝ) ^ (3 / 2 : ℝ) * Real.Gamma (3 / 2 : ℝ) * Real.pi ^ (3 * ((c : ℝ) - 2) / 2) *
    (2 * (c : ℝ) * εp) ^ ((3 * (c : ℝ) - 5) / 2)) /
    (((c : ℝ) - (l : ℝ)) ^ (3 / 2 : ℝ) * ((3 * (c : ℝ) / 2) ^ (3 * (l : ℝ) / 2)) *
      Real.Gamma (3 * ((c : ℝ) - 1 - (l : ℝ)) / 2))

theorem cellPrefactor_def (c l : ℕ) (εp : ℝ) :
    cellPrefactor c l εp =
      ((2 : ℝ) ^ (3 / 2 : ℝ) * Real.Gamma (3 / 2 : ℝ) * Real.pi ^ (3 * ((c : ℝ) - 2) / 2) *
        (2 * (c : ℝ) * εp) ^ ((3 * (c : ℝ) - 5) / 2)) /
        (((c : ℝ) - (l : ℝ)) ^ (3 / 2 : ℝ) * ((3 * (c : ℝ) / 2) ^ (3 * (l : ℝ) / 2)) *
          Real.Gamma (3 * ((c : ℝ) - 1 - (l : ℝ)) / 2)) := rfl

private lemma iterVelIntegral_eq_aux : ∀ (k : ℕ) (R : ℝ) (A : Space3),
    iterVelIntegral k R A =
      Real.pi * (((2 : ℝ) ^ (3 / 2 : ℝ) * Real.Gamma (3 / 2 : ℝ) * Real.pi ^ (3 * (k : ℝ) / 2)) /
        (((k : ℝ) + 2) ^ (3 / 2 : ℝ) * Real.Gamma (3 * ((k : ℝ) + 1) / 2))) *
        (posPart (R - (1 / ((k : ℝ) + 2)) * ‖A‖ ^ 2)) ^ ((3 * (k : ℝ) + 1) / 2)
  | 0, R, A => by
    dsimp only [iterVelIntegral]
    rcases le_or_gt (R - (1 / 2 : ℝ) * ‖A‖ ^ 2) 0 with hR' | hR'
    · have hemp : {w : ℝ × ℝ | 0 < R - (1 / 2 : ℝ) * ‖A‖ ^ 2 -
          2 * ((w.1 + (1 / 2 : ℝ) * A 1) ^ 2 + (w.2 + (1 / 2 : ℝ) * A 2) ^ 2)} = ∅ := by
        ext w
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_lt]
        have hsq : 0 ≤ 2 * ((w.1 + (1 / 2 : ℝ) * A 1) ^ 2 + (w.2 + (1 / 2 : ℝ) * A 2) ^ 2) := by
          positivity
        linarith
      rw [hemp, setIntegral_empty]
      simp only [Nat.cast_zero, mul_zero, zero_div, Real.rpow_zero, mul_one, zero_add]
      rw [posPart_of_nonpos hR', Real.zero_rpow (by norm_num), mul_zero]
    · let e : ℝ × ℝ ≃ᵐ ℝ × ℝ :=
        (MeasurableEquiv.addRight ((1 / 2 : ℝ) * A 1)).prodCongr
          (MeasurableEquiv.addRight ((1 / 2 : ℝ) * A 2))
      have hmp : MeasurePreserving e volume volume :=
        (measurePreserving_add_right (volume : Measure ℝ) _).prod
          (measurePreserving_add_right (volume : Measure ℝ) _)
      have hshift : ∫ w in {w : ℝ × ℝ | 0 < R - (1 / 2 : ℝ) * ‖A‖ ^ 2 -
            2 * ((w.1 + (1 / 2 : ℝ) * A 1) ^ 2 + (w.2 + (1 / 2 : ℝ) * A 2) ^ 2)},
            (R - (1 / 2 : ℝ) * ‖A‖ ^ 2 -
              2 * ((w.1 + (1 / 2 : ℝ) * A 1) ^ 2 +
                (w.2 + (1 / 2 : ℝ) * A 2) ^ 2)) ^ (-1 / 2 : ℝ) =
          ∫ u in {u : ℝ × ℝ | 0 < R - (1 / 2 : ℝ) * ‖A‖ ^ 2 - 2 * (u.1 ^ 2 + u.2 ^ 2)},
            (R - (1 / 2 : ℝ) * ‖A‖ ^ 2 - 2 * (u.1 ^ 2 + u.2 ^ 2)) ^ (-1 / 2 : ℝ) :=
        hmp.setIntegral_preimage_emb e.measurableEmbedding
          (fun u : ℝ × ℝ ↦
            (R - (1 / 2 : ℝ) * ‖A‖ ^ 2 - 2 * (u.1 ^ 2 + u.2 ^ 2)) ^ (-1 / 2 : ℝ))
          {u : ℝ × ℝ | 0 < R - (1 / 2 : ℝ) * ‖A‖ ^ 2 - 2 * (u.1 ^ 2 + u.2 ^ 2)}
      rw [hshift, integral_disk_neg_half hR'.le]
      have hgam : Real.Gamma (3 * ((0 : ℝ) + 1) / 2) ≠ 0 :=
        (Real.Gamma_pos_of_pos (by norm_num)).ne'
      have h2 : (2 : ℝ) ^ (3 / 2 : ℝ) ≠ 0 := by positivity
      simp only [Nat.cast_zero, mul_zero, zero_div, Real.rpow_zero, mul_one, zero_add]
      rw [posPart_of_nonneg hR'.le]
      field_simp [hgam, h2]
  | k + 1, R, A => by
    dsimp only [iterVelIntegral]
    have hih : (fun v : Space3 ↦ iterVelIntegral k (R - ‖v‖ ^ 2) (A + v)) =
        fun v : Space3 ↦
          (Real.pi * (((2 : ℝ) ^ (3 / 2 : ℝ) * Real.Gamma (3 / 2 : ℝ) *
            Real.pi ^ (3 * (k : ℝ) / 2)) /
            (((k : ℝ) + 2) ^ (3 / 2 : ℝ) * Real.Gamma (3 * ((k : ℝ) + 1) / 2)))) *
            (posPart (posPart (R - (1 / ((k : ℝ) + 3)) * ‖A‖ ^ 2) -
              (((k : ℝ) + 3) / ((k : ℝ) + 2)) * ‖v - (-(1 / ((k : ℝ) + 3)) • A)‖ ^ 2)) ^
                ((3 * (k : ℝ) + 1) / 2) := by
      ext v; rw [iterVelIntegral_eq_aux k (R - ‖v‖ ^ 2) (A + v)]; congr 2
      have hk2 : ((k : ℝ) + 3) - 1 = (k : ℝ) + 2 := by ring
      have hvec := sum_sq_step_identity_vec (m := (k : ℝ) + 3) (by positivity)
        (by rw [hk2]; positivity) A v
      rw [hk2] at hvec
      have hsub : (R - ‖v‖ ^ 2) - (1 / ((k : ℝ) + 2)) * ‖A + v‖ ^ 2 =
          (R - (1 / ((k : ℝ) + 3)) * ‖A‖ ^ 2) -
            (((k : ℝ) + 3) / ((k : ℝ) + 2)) * ‖v - (-(1 / ((k : ℝ) + 3)) • A)‖ ^ 2 := by
        rw [neg_smul, sub_neg_eq_add]; linarith
      rw [hsub, posPart_sub_nonneg_of_le (by positivity)]
    have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    rw [hih, integral_const_mul, integral_pos_sub_sq_norm_eq (p := (3 * (k : ℝ) + 1) / 2)
      (R := posPart (R - (1 / ((k : ℝ) + 3)) * ‖A‖ ^ 2))
      (α := ((k : ℝ) + 3) / ((k : ℝ) + 2)) (by linarith) (posPart_nonneg _)
      (by positivity) (-(1 / ((k : ℝ) + 3)) • A)]
    have hp1 : (3 * (k : ℝ) + 1) / 2 + 1 = 3 * ((k : ℝ) + 1) / 2 := by ring
    have hp2 : (3 * (k : ℝ) + 1) / 2 + 5 / 2 = 3 * (((k + 1 : ℕ) : ℝ) + 1) / 2 := by
      push_cast; ring
    have hp3 : (3 * (k : ℝ) + 1) / 2 + 3 / 2 = (3 * ((k + 1 : ℕ) : ℝ) + 1) / 2 := by
      push_cast; ring
    have hk_add1 : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by push_cast; ring
    rw [hp1, hp2, hp3, hk_add1,
      Real.div_rpow Real.pi_pos.le (by positivity : 0 ≤ ((k : ℝ) + 3) / ((k : ℝ) + 2)),
      Real.div_rpow (by positivity : 0 ≤ (k : ℝ) + 3) (by positivity : 0 ≤ (k : ℝ) + 2)]
    have hpi_pow : Real.pi ^ (3 * (k : ℝ) / 2) * Real.pi ^ (3 / 2 : ℝ) =
        Real.pi ^ (3 * ((k : ℝ) + 1) / 2) := by rw [← Real.rpow_add Real.pi_pos]; congr 1; ring
    have hgam1 : Real.Gamma (3 * ((k : ℝ) + 1) / 2) ≠ 0 :=
      (Real.Gamma_pos_of_pos (by positivity)).ne'
    have hgam2 : Real.Gamma (3 * ((k : ℝ) + 1 + 1) / 2) ≠ 0 :=
      (Real.Gamma_pos_of_pos (by positivity)).ne'
    have hk2_pos : ((k : ℝ) + 2) ^ (3 / 2 : ℝ) ≠ 0 := by positivity
    have hk3_pos : ((k : ℝ) + 3) ^ (3 / 2 : ℝ) ≠ 0 := by positivity
    calc _ = Real.pi * (((2 : ℝ) ^ (3 / 2 : ℝ) * Real.Gamma (3 / 2 : ℝ) *
            (Real.pi ^ (3 * (k : ℝ) / 2) * Real.pi ^ (3 / 2 : ℝ))) /
          (((k : ℝ) + 3) ^ (3 / 2 : ℝ) * Real.Gamma (3 * ((k : ℝ) + 1 + 1) / 2))) *
            (posPart (R - (1 / ((k : ℝ) + 3)) * ‖A‖ ^ 2)) ^ ((3 * ((k : ℝ) + 1) + 1) / 2) := by
          field_simp [hgam1, hgam2, hk2_pos, hk3_pos]
      _ = _ := by rw [hpi_pow]; ring_nf

/-- Base-case `(k = 0)` formula `(5.14)` for `l = c - 2`: integrating `(v_{c-1}^1, v_{c-1}^2)`
yields `π (posPart (R - ½ ‖A_{c-2}‖²))^(1/2)`. -/
theorem iterVelIntegral_zero_eq (R : ℝ) (A : Space3) :
    iterVelIntegral 0 R A = Real.pi * (posPart (R - (1 / 2 : ℝ) * ‖A‖ ^ 2)) ^ (1 / 2 : ℝ) := by
  have h := iterVelIntegral_eq_aux 0 R A
  have hgam : Real.Gamma (3 * ((0 : ℝ) + 1) / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by norm_num)).ne'
  have h2 : (2 : ℝ) ^ (3 / 2 : ℝ) ≠ 0 := by positivity
  simp only [Nat.cast_zero, mul_zero, zero_div, Real.rpow_zero, mul_one, zero_add,
    one_div] at h ⊢
  rw [h]; field_simp [hgam, h2]

/-- Closed-form iterated velocity integral over `k` free 3D velocities and 2 planar coordinates. -/
theorem iterVelIntegral_eq (k : ℕ) (R : ℝ) (A : Space3) :
    iterVelIntegral k R A =
      Real.pi * (((2 : ℝ) ^ (3 / 2 : ℝ) * Real.Gamma (3 / 2 : ℝ) * Real.pi ^ (3 * (k : ℝ) / 2)) /
        (((k : ℝ) + 2) ^ (3 / 2 : ℝ) * Real.Gamma (3 * ((k : ℝ) + 1) / 2))) *
        (posPart (R - (1 / ((k : ℝ) + 2)) * ‖A‖ ^ 2)) ^ ((3 * (k : ℝ) + 1) / 2) :=
  iterVelIntegral_eq_aux k R A

/-- Iterated velocity-space integral producing the exact repaired prefactor `(5.16)` with
`(3c/2)^{3l/2}` and inverse temperature parameter `B = 3 / (4 ε_p)`. -/
theorem iterated_velocity_integral_eq {c l : ℕ} (hl : l + 2 ≤ c) {εp : ℝ} (hε : 0 < εp)
    (W : ℝ) (v : Fin l → Space3) :
    let B : ℝ := 3 / (4 * εp)
    let U : ℝ := (∑ j : Fin l, ‖v j‖ ^ 2) + (1 / ((c - l : ℕ) : ℝ)) * ‖∑ j : Fin l, v j‖ ^ 2
    iterVelIntegral (c - 2 - l) (2 * (c : ℝ) * εp - W - ∑ j : Fin l, ‖v j‖ ^ 2)
        (∑ j : Fin l, v j) =
      Real.pi * cellPrefactor c l εp * (B / Real.pi) ^ (3 * (l : ℝ) / 2) *
        (posPart (1 - (2 * B / (3 * (c : ℝ))) * W - (2 * B / (3 * (c : ℝ))) * U)) ^
          ((3 * (c : ℝ) - 3 * (l : ℝ) - 5) / 2) := by
  intro B U
  have hc_pos : (0 : ℝ) < (c : ℝ) := by exact_mod_cast (by omega : 0 < c)
  have h2cε : 0 < 2 * (c : ℝ) * εp := by positivity
  have hB_pos : 0 < B := by dsimp [B]; positivity
  have hk_cast : ((c - 2 - l : ℕ) : ℝ) = (c : ℝ) - 2 - (l : ℝ) := by
    rw [Nat.cast_sub (by omega : l ≤ c - 2), Nat.cast_sub (by omega : 2 ≤ c), Nat.cast_two]
  have hcl_cast : ((c - l : ℕ) : ℝ) = (c : ℝ) - (l : ℝ) := Nat.cast_sub (by omega : l ≤ c)
  have hfactor : 2 * (c : ℝ) * εp - W - ∑ j : Fin l, ‖v j‖ ^ 2 -
      1 / ((c - l : ℕ) : ℝ) * ‖∑ j : Fin l, v j‖ ^ 2 =
      (2 * (c : ℝ) * εp) * (1 - (2 * B / (3 * (c : ℝ))) * W - (2 * B / (3 * (c : ℝ))) * U) := by
    dsimp only [B, U]; field_simp [hc_pos.ne', hε.ne']; ring
  have hpi_split : Real.pi ^ (3 * ((c : ℝ) - 2 - (l : ℝ)) / 2) =
      Real.pi ^ (3 * ((c : ℝ) - 2) / 2) * Real.pi ^ (-(3 * (l : ℝ) / 2)) := by
    rw [← Real.rpow_add Real.pi_pos]; congr 1; ring
  have hB_split : (B / Real.pi) ^ (3 * (l : ℝ) / 2) =
      B ^ (3 * (l : ℝ) / 2) * Real.pi ^ (-(3 * (l : ℝ) / 2)) := by
    rw [Real.div_rpow hB_pos.le Real.pi_pos.le, Real.rpow_neg Real.pi_pos.le, div_eq_mul_inv]
  have h2cε_inv : ((2 * (c : ℝ) * εp) ^ (3 * (l : ℝ) / 2))⁻¹ =
      ((3 * (c : ℝ) / 2) ^ (3 * (l : ℝ) / 2))⁻¹ * B ^ (3 * (l : ℝ) / 2) := by
    have hmul : 2 * (c : ℝ) * εp = (3 * (c : ℝ) / 2) * B⁻¹ := by
      dsimp only [B]; field_simp [hε.ne']; ring
    rw [hmul, Real.mul_rpow (by positivity) (inv_nonneg.mpr hB_pos.le), mul_inv,
      Real.inv_rpow hB_pos.le, inv_inv]
  rw [iterVelIntegral_eq, hk_cast,
    show (c : ℝ) - 2 - (l : ℝ) + 2 = (c : ℝ) - (l : ℝ) by ring,
    show (c : ℝ) - 2 - (l : ℝ) + 1 = (c : ℝ) - 1 - (l : ℝ) by ring,
    show (3 * ((c : ℝ) - 2 - (l : ℝ)) + 1) / 2 = (3 * (c : ℝ) - 3 * (l : ℝ) - 5) / 2 by ring,
    ← hcl_cast, hfactor, posPart_mul_nonneg h2cε.le, Real.mul_rpow h2cε.le (posPart_nonneg _),
    show (3 * (c : ℝ) - 3 * (l : ℝ) - 5) / 2 = (3 * (c : ℝ) - 5) / 2 + (-(3 * (l : ℝ) / 2)) by
      ring,
    Real.rpow_add h2cε, Real.rpow_neg h2cε.le, hpi_split, hB_split, h2cε_inv,
    cellPrefactor_def, hcl_cast]
  ring

/-- Normalized cell-integral prefactor `hatK c l = K_{c, l} / K_{c, 0}`
(independent of `εp > 0`). -/
def hatK (c l : ℕ) : ℝ := cellPrefactor c l 1 / cellPrefactor c 0 1

theorem hatK_def (c l : ℕ) : hatK c l = cellPrefactor c l 1 / cellPrefactor c 0 1 := rfl

theorem hatK_eq_div_cellPrefactor {c l : ℕ} (hl : l + 2 ≤ c) {εp : ℝ} (hε : 0 < εp) :
    cellPrefactor c l εp / cellPrefactor c 0 εp = hatK c l := by
  have hlR : (l : ℝ) + 2 ≤ c := by exact_mod_cast hl
  have hc_pos : (0 : ℝ) < (c : ℝ) := by linarith
  have hcl_pos : 0 < (c : ℝ) - (l : ℝ) := by linarith
  have hgam_l : Real.Gamma (3 * ((c : ℝ) - 1 - (l : ℝ)) / 2) ≠ 0 :=
    (Real.Gamma_pos_of_pos (by linarith)).ne'
  have hgam_0 : Real.Gamma (3 * ((c : ℝ) - 1 - ((0 : ℕ) : ℝ)) / 2) ≠ 0 :=
    (Real.Gamma_pos_of_pos (by linarith)).ne'
  have hpi_ne : Real.pi ^ (3 * ((c : ℝ) - 2) / 2) ≠ 0 := by positivity
  have hε_ne : (2 * (c : ℝ) * εp) ^ ((3 * (c : ℝ) - 5) / 2) ≠ 0 := by positivity
  have h1_ne : (2 * (c : ℝ) * (1 : ℝ)) ^ ((3 * (c : ℝ) - 5) / 2) ≠ 0 := by positivity
  have hgam32 : Real.Gamma (3 / 2 : ℝ) ≠ 0 := (Real.Gamma_pos_of_pos (by norm_num)).ne'
  dsimp only [hatK, cellPrefactor]
  field_simp [hgam_l, hgam_0, hpi_ne, hε_ne, h1_ne, hgam32, hc_pos.ne', hcl_pos.ne']

private lemma hatK_eq_simplified {c l : ℕ} (hl : l + 2 ≤ c) :
    hatK c l = ((c : ℝ) / ((c : ℝ) - (l : ℝ))) ^ (3 / 2 : ℝ) *
      (Real.Gamma (3 * ((c : ℝ) - 1) / 2) / ((3 * (c : ℝ) / 2) ^ (3 * (l : ℝ) / 2) *
        Real.Gamma (3 * ((c : ℝ) - 1 - (l : ℝ)) / 2))) := by
  have hlR : (l : ℝ) + 2 ≤ c := by exact_mod_cast hl
  have hc_pos : (0 : ℝ) < (c : ℝ) := by linarith
  have hcl_pos : 0 < (c : ℝ) - (l : ℝ) := by linarith
  have hgam_l : Real.Gamma (3 * ((c : ℝ) - 1 - (l : ℝ)) / 2) ≠ 0 :=
    (Real.Gamma_pos_of_pos (by linarith)).ne'
  have hgam_0 : Real.Gamma (3 * ((c : ℝ) - 1) / 2) ≠ 0 :=
    (Real.Gamma_pos_of_pos (by linarith)).ne'
  have htop_ne : (2 : ℝ) ^ (3 / 2 : ℝ) * Real.Gamma (3 / 2 : ℝ) *
      Real.pi ^ (3 * ((c : ℝ) - 2) / 2) * (2 * (c : ℝ) * 1) ^ ((3 * (c : ℝ) - 5) / 2) ≠ 0 := by
    positivity
  have h3c_ne : (3 * (c : ℝ) / 2) ^ (3 * (l : ℝ) / 2) ≠ 0 := by positivity
  rw [hatK, cellPrefactor_def, cellPrefactor_def, Real.div_rpow hc_pos.le hcl_pos.le]
  simp only [Nat.cast_zero, sub_zero, mul_zero, zero_div, Real.rpow_zero, mul_one]
  field_simp [htop_ne, hgam_l, hgam_0, h3c_ne, hc_pos.ne', hcl_pos.ne']

private lemma tendsto_div_three_halves_c (α : ℝ) :
    Tendsto (fun c : ℕ ↦ (3 * ((c : ℝ) - 1) / 2 + α) / (3 * (c : ℝ) / 2)) atTop (𝓝 1) := by
  have hev : (fun c : ℕ ↦ (3 * ((c : ℝ) - 1) / 2 + α) / (3 * (c : ℝ) / 2)) =ᶠ[atTop]
      fun c : ℕ ↦ 1 + (2 * α - 3) / (3 * (c : ℝ)) := by
    filter_upwards [eventually_ge_atTop 1] with c hc
    have hc0 : (c : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp [hc0]; ring
  refine Tendsto.congr' hev.symm ?_
  simpa using (tendsto_const_nhds (x := (1 : ℝ))).add (tendsto_const_nhds.div_atTop
    (tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num : (0 : ℝ) < 3)))

private lemma tendsto_range_prod_one (n : ℕ) (f : ℕ → ℕ → ℝ)
    (hf : ∀ i < n, Tendsto (fun c ↦ f i c) atTop (𝓝 1)) :
    Tendsto (fun c ↦ ∏ i ∈ Finset.range n, f i c) atTop (𝓝 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    simpa only [Finset.prod_range_succ, mul_one] using
      (ih fun i hi ↦ hf i (Nat.lt_succ_of_lt hi)).mul (hf n (Nat.lt_succ_self n))

private lemma tendsto_rpow_one_of_tendsto_one {f : ℕ → ℝ} (p : ℝ) (hf : Tendsto f atTop (𝓝 1)) :
    Tendsto (fun c ↦ (f c) ^ p) atTop (𝓝 1) := by
  have h : Tendsto (fun c ↦ (f c) ^ p) atTop (𝓝 ((1 : ℝ) ^ p)) :=
    (Real.continuousAt_rpow_const (1 : ℝ) p (Or.inl one_ne_zero)).tendsto.comp hf
  simpa only [Real.one_rpow] using h

/-- For every fixed `l : ℕ`, the repaired ratio `hatK c l` converges to `1` as `c → ∞`. -/
theorem tendsto_hatK_one (l : ℕ) : Tendsto (fun c ↦ hatK c l) atTop (𝓝 1) := by
  have hfac1 : Tendsto (fun c : ℕ ↦ ((c : ℝ) / ((c : ℝ) - (l : ℝ))) ^ (3 / 2 : ℝ))
      atTop (𝓝 1) := by
    refine tendsto_rpow_one_of_tendsto_one (3 / 2 : ℝ) ?_
    have hev : (fun c : ℕ ↦ (c : ℝ) / ((c : ℝ) - (l : ℝ))) =ᶠ[atTop]
        fun c : ℕ ↦ (1 - (l : ℝ) / (c : ℝ))⁻¹ := by
      filter_upwards [eventually_ge_atTop (l + 1)] with c hc
      have hc0 : (c : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hcl : (c : ℝ) - (l : ℝ) ≠ 0 := by
        have : (l : ℝ) < c := by exact_mod_cast (by omega : l < c)
        linarith
      field_simp [hc0, hcl]
    refine Tendsto.congr' hev.symm ?_
    have hsub : Tendsto (fun c : ℕ ↦ 1 - (l : ℝ) / (c : ℝ)) atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
        (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
    simpa using hsub.inv₀ one_ne_zero
  have hfac2 : Tendsto (fun c : ℕ ↦ Real.Gamma (3 * ((c : ℝ) - 1) / 2) /
      ((3 * (c : ℝ) / 2) ^ (3 * (l : ℝ) / 2) * Real.Gamma (3 * ((c : ℝ) - 1 - (l : ℝ)) / 2)))
      atTop (𝓝 1) := by
    rcases Nat.even_or_odd' l with ⟨m, rfl | rfl⟩
    · have hprod_lim : Tendsto (fun c : ℕ ↦ ∏ i ∈ Finset.range (3 * m),
          ((3 * ((c : ℝ) - 1 - ((2 * m : ℕ) : ℝ)) / 2 + i) / (3 * (c : ℝ) / 2))) atTop (𝓝 1) :=
        (tendsto_range_prod_one (3 * m) _ fun i _ ↦
          tendsto_div_three_halves_c ((i : ℝ) - 3 * (m : ℝ))).congr fun c ↦
          Finset.prod_congr rfl fun i _ ↦ by push_cast; ring_nf
      refine hprod_lim.congr' ?_
      filter_upwards [eventually_ge_atTop (2 * m + 2)] with c hc
      have hcR : ((2 * m : ℕ) : ℝ) + 2 ≤ c := by exact_mod_cast hc
      have hx : 0 < 3 * ((c : ℝ) - 1 - ((2 * m : ℕ) : ℝ)) / 2 := by linarith
      have harg : 3 * ((c : ℝ) - 1) / 2 =
          3 * ((c : ℝ) - 1 - ((2 * m : ℕ) : ℝ)) / 2 + ((3 * m : ℕ) : ℝ) := by push_cast; ring
      have hpow : (3 * (c : ℝ) / 2) ^ (3 * ((2 * m : ℕ) : ℝ) / 2) =
          (3 * (c : ℝ) / 2) ^ (3 * m) := by
        rw [← Real.rpow_natCast]; congr 1; push_cast; ring
      have hden : (3 * (c : ℝ) / 2) ^ (3 * m) =
          ∏ _ ∈ Finset.range (3 * m), (3 * (c : ℝ) / 2) := by
        rw [Finset.prod_const, Finset.card_range]
      rw [harg, hpow, div_mul_eq_div_div_swap, Real.Gamma_add_nat_div hx (3 * m), hden,
        ← Finset.prod_div_distrib]
    · let n : ℕ := 3 * m + 1
      let x (c : ℕ) : ℝ := 3 * ((c : ℝ) - 1 - ((2 * m + 1 : ℕ) : ℝ)) / 2
      let y (c : ℕ) : ℝ := 3 * (c : ℝ) / 2 - 2
      let W (c : ℕ) : ℝ :=
        (Real.Gamma (y c + 1 / 2) / Real.Gamma (y c)) / (3 * (c : ℝ) / 2) ^ (1 / 2 : ℝ)
      let L (c : ℕ) : ℝ :=
        (y c / (3 * (c : ℝ) / 2)) * ((3 * (c : ℝ) / 2) / (y c + 1 / 2)) ^ (1 / 2 : ℝ)
      let U (c : ℕ) : ℝ := (y c / (3 * (c : ℝ) / 2)) ^ (1 / 2 : ℝ)
      have hy_lim : Tendsto (fun c : ℕ ↦ y c / (3 * (c : ℝ) / 2)) atTop (𝓝 1) :=
        (tendsto_div_three_halves_c (-1 / 2)).congr fun c ↦ by dsimp [y]; ring_nf
      have hy_half_lim : Tendsto (fun c : ℕ ↦ (y c + 1 / 2) / (3 * (c : ℝ) / 2)) atTop (𝓝 1) :=
        (tendsto_div_three_halves_c 0).congr fun c ↦ by dsimp [y]; ring_nf
      have hU_lim : Tendsto U atTop (𝓝 1) := tendsto_rpow_one_of_tendsto_one (1 / 2 : ℝ) hy_lim
      have hL_lim : Tendsto L atTop (𝓝 1) := by
        have hinv : Tendsto (fun c : ℕ ↦ (3 * (c : ℝ) / 2) / (y c + 1 / 2)) atTop (𝓝 1) := by
          simpa only [inv_one] using (hy_half_lim.inv₀ one_ne_zero).congr fun c ↦ by
            simp only [inv_div]
        simpa only [mul_one] using hy_lim.mul (tendsto_rpow_one_of_tendsto_one (1 / 2 : ℝ) hinv)
      have hW_lim : Tendsto W atTop (𝓝 1) := by
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hL_lim hU_lim ?_ ?_
        · filter_upwards [eventually_ge_atTop 2] with c hc
          have hcR : (2 : ℝ) ≤ c := by exact_mod_cast hc
          have hy_pos : 0 < y c := by dsimp [y]; linarith
          have hc3_pos : 0 < 3 * (c : ℝ) / 2 := by positivity
          have hw := Real.mul_rpow_le_Gamma_add_div_Gamma hy_pos (s := 1 / 2)
            ⟨by norm_num, by norm_num⟩
          have hsq : (3 * (c : ℝ) / 2) ^ (1 / 2 : ℝ) * (3 * (c : ℝ) / 2) ^ (1 / 2 : ℝ) =
              3 * (c : ℝ) / 2 := by rw [← Real.rpow_add hc3_pos]; norm_num
          have hL_eq : L c =
              y c * (y c + 1 / 2) ^ (1 / 2 - 1 : ℝ) / (3 * (c : ℝ) / 2) ^ (1 / 2 : ℝ) := by
            dsimp only [L]
            rw [Real.div_rpow hc3_pos.le (by positivity : 0 ≤ y c + 1 / 2),
              show (1 / 2 - 1 : ℝ) = -(1 / 2 : ℝ) by norm_num, Real.rpow_neg (by positivity)]
            have h1 : (y c + 1 / 2) ^ (1 / 2 : ℝ) ≠ 0 := by positivity
            have h2 : (3 * (c : ℝ) / 2) ^ (1 / 2 : ℝ) ≠ 0 := by positivity
            calc _ = (y c * (3 * (c : ℝ) / 2) ^ (1 / 2 : ℝ)) /
                    (((3 * (c : ℝ) / 2) ^ (1 / 2 : ℝ) * (3 * (c : ℝ) / 2) ^ (1 / 2 : ℝ)) *
                      (y c + 1 / 2) ^ (1 / 2 : ℝ)) := by rw [hsq]; ring
              _ = _ := by field_simp [h1, h2]
          exact hL_eq ▸ div_le_div_of_nonneg_right hw (by positivity)
        · filter_upwards [eventually_ge_atTop 2] with c hc
          have hcR : (2 : ℝ) ≤ c := by exact_mod_cast hc
          have hy_pos : 0 < y c := by dsimp [y]; linarith
          have hc3_pos : 0 < 3 * (c : ℝ) / 2 := by linarith
          have hw := Real.Gamma_add_div_Gamma_le_rpow hy_pos (s := 1 / 2)
            ⟨by norm_num, by norm_num⟩
          have hU_eq : U c = (y c) ^ (1 / 2 : ℝ) / (3 * (c : ℝ) / 2) ^ (1 / 2 : ℝ) :=
            Real.div_rpow hy_pos.le hc3_pos.le (1 / 2 : ℝ)
          exact hU_eq ▸ div_le_div_of_nonneg_right hw (by positivity)
      have hprod_lim : Tendsto (fun c : ℕ ↦ ∏ i ∈ Finset.range n, (x c + i) / (3 * (c : ℝ) / 2))
          atTop (𝓝 1) :=
        (tendsto_range_prod_one n _ fun i _ ↦
          tendsto_div_three_halves_c ((i : ℝ) - 3 * (m : ℝ) - 3 / 2)).congr fun c ↦
          Finset.prod_congr rfl fun i _ ↦ by dsimp [x]; push_cast; ring_nf
      have hmul := hW_lim.mul hprod_lim; rw [mul_one] at hmul; refine hmul.congr' ?_
      filter_upwards [eventually_ge_atTop (2 * m + 3)] with c hc
      have hcR : (2 * m + 3 : ℝ) ≤ c := by exact_mod_cast hc
      have hx : 0 < x c := by dsimp [x]; push_cast at hcR ⊢; linarith
      have hy_pos : 0 < y c := by dsimp [y]; linarith
      have hc3_pos : 0 < 3 * (c : ℝ) / 2 := by linarith
      have hy_eq : x c + (n : ℝ) = y c := by dsimp [x, y, n]; push_cast; ring
      have hy_half : 3 * ((c : ℝ) - 1) / 2 = y c + 1 / 2 := by dsimp [y]; ring
      have hpow : (3 * (c : ℝ) / 2) ^ (3 * ((2 * m + 1 : ℕ) : ℝ) / 2) =
          (3 * (c : ℝ) / 2) ^ (1 / 2 : ℝ) * (3 * (c : ℝ) / 2) ^ n := by
        rw [← Real.rpow_natCast (3 * (c : ℝ) / 2) n, ← Real.rpow_add hc3_pos]
        congr 1; dsimp [n]; push_cast; ring
      have hden : (3 * (c : ℝ) / 2) ^ n = ∏ _ ∈ Finset.range n, (3 * (c : ℝ) / 2) := by
        rw [Finset.prod_const, Finset.card_range]
      have hgam_y : Real.Gamma (y c) ≠ 0 := (Real.Gamma_pos_of_pos hy_pos).ne'
      have hgam_x : Real.Gamma (x c) ≠ 0 := (Real.Gamma_pos_of_pos hx).ne'
      have hp1 : (3 * (c : ℝ) / 2) ^ (1 / 2 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hc3_pos _).ne'
      have hp2 : (3 * (c : ℝ) / 2) ^ n ≠ 0 := pow_ne_zero _ hc3_pos.ne'
      dsimp only [W]
      rw [Finset.prod_div_distrib, ← hden, ← Real.Gamma_add_nat_div hx n, hy_eq, hy_half, hpow]
      change _ = Real.Gamma (y c + 1 / 2) / (_ * Real.Gamma (x c))
      field_simp [hgam_y, hgam_x, hp1, hp2]
  have hev : (fun c ↦ hatK c l) =ᶠ[atTop] fun c ↦
      ((c : ℝ) / ((c : ℝ) - (l : ℝ))) ^ (3 / 2 : ℝ) *
        (Real.Gamma (3 * ((c : ℝ) - 1) / 2) / ((3 * (c : ℝ) / 2) ^ (3 * (l : ℝ) / 2) *
          Real.Gamma (3 * ((c : ℝ) - 1 - (l : ℝ)) / 2))) := by
    filter_upwards [eventually_ge_atTop (l + 2)] with c hc; exact hatK_eq_simplified hc
  simpa using (hfac1.mul hfac2).congr' hev.symm

/-- Printed cell prefactor carrying `(3c/2)^{3/2}` without the factor `l` in the exponent. -/
def cellPrefactorPrinted (c l : ℕ) (εp : ℝ) : ℝ :=
  ((2 : ℝ) ^ (3 / 2 : ℝ) * Real.Gamma (3 / 2 : ℝ) * Real.pi ^ (3 * ((c : ℝ) - 2) / 2) *
    (2 * (c : ℝ) * εp) ^ ((3 * (c : ℝ) - 5) / 2)) /
    (((c : ℝ) - (l : ℝ)) ^ (3 / 2 : ℝ) * ((3 * (c : ℝ) / 2) ^ (3 / 2 : ℝ)) *
      Real.Gamma (3 * ((c : ℝ) - 1 - (l : ℝ)) / 2))

/-- Ratio of the printed cell prefactor to the exact base `l = 0` prefactor. -/
def hatK_printed (c l : ℕ) : ℝ := cellPrefactorPrinted c l 1 / cellPrefactor c 0 1

/-- Ratio of printed cell prefactors cancelling `(3c/2)^{3/2}` between numerator and denominator. -/
def hatK_printed_ratio (c l : ℕ) : ℝ := cellPrefactorPrinted c l 1 / cellPrefactorPrinted c 0 1

/-- For `c ≥ 2`, the printed `l = 0` ratio equals `(3c/2)^{-3/2}` and hence differs from `1`. -/
theorem hatK_printed_zero_ne_one {c : ℕ} (hc : 2 ≤ c) : hatK_printed c 0 ≠ 1 := by
  have hcR : (2 : ℝ) ≤ c := by exact_mod_cast hc
  have hpow_gt : 1 < (3 * (c : ℝ) / 2) ^ (3 / 2 : ℝ) := Real.one_lt_rpow (by linarith) (by norm_num)
  have hgam : Real.Gamma (3 * ((c : ℝ) - 1) / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  have htop : (2 : ℝ) ^ (3 / 2 : ℝ) * Real.Gamma (3 / 2 : ℝ) *
      Real.pi ^ (3 * ((c : ℝ) - 2) / 2) * (2 * (c : ℝ) * 1) ^ ((3 * (c : ℝ) - 5) / 2) ≠ 0 := by
    positivity
  have hc0 : (c : ℝ) ≠ 0 := by linarith
  have hp32 : (3 * (c : ℝ) / 2) ^ (3 / 2 : ℝ) ≠ 0 := by positivity
  have heq : hatK_printed c 0 = ((3 * (c : ℝ) / 2) ^ (3 / 2 : ℝ))⁻¹ := by
    dsimp only [hatK_printed, cellPrefactorPrinted, cellPrefactor]
    simp only [Nat.cast_zero, sub_zero, mul_zero, zero_div, Real.rpow_zero, mul_one]
    field_simp [htop, hgam, hc0, hp32]
  rw [heq]; exact ne_of_lt (inv_lt_one_of_one_lt₀ hpow_gt)

private lemma tendsto_rpow_three_halves_mul_hatK {f : ℕ → ℝ} {p : ℝ} (hp : 0 < p) (l : ℕ)
    (hf : ∀ᶠ c in atTop, f c = (3 * (c : ℝ) / 2) ^ p * hatK c l) :
    Tendsto f atTop atTop := by
  have hbase : Tendsto (fun c : ℕ ↦ 3 * (c : ℝ) / 2) atTop atTop :=
    ((tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop
      (by norm_num : (0 : ℝ) < 3 / 2)).congr fun c ↦ by ring
  have hpow : Tendsto (fun c : ℕ ↦ (3 * (c : ℝ) / 2) ^ p) atTop atTop :=
    (tendsto_rpow_atTop hp).comp hbase
  exact ((hpow.atTop_mul_pos zero_lt_one (tendsto_hatK_one l)).congr'
    (hf.mono fun _ h ↦ h.symm))

private lemma hatK_printed_aux {c l : ℕ} (hl : l + 2 ≤ c) :
    hatK_printed c l = (3 * (c : ℝ) / 2) ^ (3 * ((l : ℝ) - 1) / 2) * hatK c l ∧
    hatK_printed_ratio c l = (3 * (c : ℝ) / 2) ^ (3 * (l : ℝ) / 2) * hatK c l := by
  have hlR : (l : ℝ) + 2 ≤ c := by exact_mod_cast hl
  have hc_pos : 0 < (c : ℝ) := by linarith
  have hgam0 : Real.Gamma (3 * ((c : ℝ) - 1) / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  have hgaml : Real.Gamma (3 * ((c : ℝ) - 1 - (l : ℝ)) / 2) ≠ 0 :=
    (Real.Gamma_pos_of_pos (by linarith)).ne'
  have htop : (2 : ℝ) ^ (3 / 2 : ℝ) * Real.Gamma (3 / 2 : ℝ) *
      Real.pi ^ (3 * ((c : ℝ) - 2) / 2) * (2 * (c : ℝ) * 1) ^ ((3 * (c : ℝ) - 5) / 2) ≠ 0 := by
    positivity
  have hcl : ((c : ℝ) - (l : ℝ)) ^ (3 / 2 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos (by linarith) _).ne'
  have hc32 : (c : ℝ) ^ (3 / 2 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hc_pos _).ne'
  have h3c_pos : 0 < 3 * (c : ℝ) / 2 := by linarith
  have hrpow : (3 * (c : ℝ) / 2) ^ (3 * (l : ℝ) / 2) =
      (3 * (c : ℝ) / 2) ^ (3 * ((l : ℝ) - 1) / 2) * (3 * (c : ℝ) / 2) ^ (3 / 2 : ℝ) := by
    rw [← Real.rpow_add h3c_pos]; congr 1; ring
  dsimp only [hatK_printed, hatK_printed_ratio, hatK, cellPrefactorPrinted, cellPrefactor]
  simp only [Nat.cast_zero, sub_zero, mul_zero, zero_div, Real.rpow_zero, mul_one]
  refine ⟨?_, ?_⟩ <;> [rw [hrpow]; skip] <;>
    field_simp [htop, hgam0, hgaml, hcl, hc32, h3c_pos.ne']

/-- With the omitted factor `l` in `(3c/2)^{3/2}`, `hatK_printed c l → +∞` for every `l ≥ 2`. -/
theorem tendsto_hatK_printed_atTop {l : ℕ} (hl : 2 ≤ l) :
    Tendsto (fun c ↦ hatK_printed c l) atTop atTop := by
  have hl2 : (2 : ℝ) ≤ l := by exact_mod_cast hl
  exact tendsto_rpow_three_halves_mul_hatK (by linarith : 0 < 3 * ((l : ℝ) - 1) / 2) l
    ((eventually_ge_atTop (l + 2)).mono fun _ hc ↦ (hatK_printed_aux hc).1)

/-- Cancelling `(3c/2)^{3/2}` between numerator and denominator gives `hatK_printed_ratio c l → +∞`
for every `l ≥ 1`. -/
theorem tendsto_hatK_printed_ratio_atTop {l : ℕ} (hl : 1 ≤ l) :
    Tendsto (fun c ↦ hatK_printed_ratio c l) atTop atTop := by
  have hl1 : (1 : ℝ) ≤ l := by exact_mod_cast hl
  exact tendsto_rpow_three_halves_mul_hatK (by linarith : 0 < 3 * (l : ℝ) / 2) l
    ((eventually_ge_atTop (l + 2)).mono fun _ hc ↦ (hatK_printed_aux hc).2)

/-! ### 2. One-Cell Splitting, Factorization of `phi_{Nl}`, and Conjecture 3 -/

/-- Concatenates `l` prescribed positions `x₀` and `N - l` free positions `y` into `Config3 N`. -/
def joinConfig {N l : ℕ} (hl : l ≤ N) (x₀ : Config3 l) (y : Config3 (N - l)) : Config3 N :=
  fun i ↦ if hi : i.1 < l then x₀ ⟨i.1, hi⟩ else y ⟨i.1 - l, by omega⟩

/-- Prescribed-prescribed pair interaction energy `W_{Nl}` on the first `l` particles. -/
def W_Nl_prescribed {l : ℕ} (K ε : ℝ) (Φ : ℝ → ℝ) (x₀ : Config3 l) : ℝ :=
  K * ∑ i : Fin l, ∑ j ∈ Finset.univ.erase i, Φ (‖x₀ i - x₀ j‖ / ε)

/-- Prescribed-free cross interaction energy `W_{Nl}^*` between `x₀` and `y`. -/
def W_Nl_cross {l m : ℕ} (K ε : ℝ) (Φ : ℝ → ℝ) (x₀ : Config3 l) (y : Config3 m) : ℝ :=
  2 * K * ∑ i : Fin l, ∑ j : Fin m, Φ (‖x₀ i - y j‖ / ε)

/-- Free-free pair interaction energy `W_{Nl}^{**}` on the remaining `m` particles. -/
def W_Nl_free {m : ℕ} (K ε : ℝ) (Φ : ℝ → ℝ) (y : Config3 m) : ℝ :=
  K * ∑ i : Fin m, ∑ j ∈ Finset.univ.erase i, Φ (‖y i - y j‖ / ε)

theorem joinConfig_def {N l : ℕ} (hl : l ≤ N) (x₀ : Config3 l) (y : Config3 (N - l)) :
    joinConfig hl x₀ y =
      fun i ↦ if hi : i.1 < l then x₀ ⟨i.1, hi⟩ else y ⟨i.1 - l, by omega⟩ := rfl

theorem W_Nl_prescribed_def {l : ℕ} (K ε : ℝ) (Φ : ℝ → ℝ) (x₀ : Config3 l) :
    W_Nl_prescribed K ε Φ x₀ =
      K * ∑ i : Fin l, ∑ j ∈ Finset.univ.erase i, Φ (‖x₀ i - x₀ j‖ / ε) := rfl

theorem W_Nl_cross_def {l m : ℕ} (K ε : ℝ) (Φ : ℝ → ℝ) (x₀ : Config3 l) (y : Config3 m) :
    W_Nl_cross K ε Φ x₀ y = 2 * K * ∑ i : Fin l, ∑ j : Fin m, Φ (‖x₀ i - y j‖ / ε) := rfl

theorem W_Nl_free_def {m : ℕ} (K ε : ℝ) (Φ : ℝ → ℝ) (y : Config3 m) :
    W_Nl_free K ε Φ y = K * ∑ i : Fin m, ∑ j ∈ Finset.univ.erase i, Φ (‖y i - y j‖ / ε) := rfl

private lemma two_mul_interactionEnergy_eq_W_Nl_free {N : ℕ} (K ε : ℝ) (Φ : ℝ → ℝ)
    (x : Config3 N) : 2 * interactionEnergy K ε Φ x = W_Nl_free K ε Φ x := by
  rw [interactionEnergy_def, W_Nl_free]; ring

private lemma sum_univ_erase_eq_ite {n : ℕ} (a : Fin n) (h : Fin n → ℝ) :
    (∑ b ∈ Finset.univ.erase a, h b) = ∑ b : Fin n, (if b = a then 0 else h b) := by
  have ha := Finset.add_sum_erase Finset.univ (fun b ↦ if b = a then 0 else h b)
    (Finset.mem_univ a)
  simp only [↓reduceIte, zero_add] at ha
  rw [← ha]; exact Finset.sum_congr rfl fun b hb ↦ by simp [(Finset.mem_erase.mp hb).1]

/-- Exact one-cell splitting of `2 * interactionEnergy` into prescribed, cross, and free sums. -/
theorem oneCell_energy_splitting_eq {N l : ℕ} (hl : l ≤ N) (K ε : ℝ) (Φ : ℝ → ℝ)
    (x₀ : Config3 l) (y : Config3 (N - l)) :
    2 * interactionEnergy K ε Φ (joinConfig hl x₀ y) =
      W_Nl_prescribed K ε Φ x₀ + W_Nl_cross K ε Φ x₀ y + W_Nl_free K ε Φ y := by
  let x := joinConfig hl x₀ y
  let f (u v : Space3) : ℝ := Φ (‖u - v‖ / ε)
  let eSum : Fin l ⊕ Fin (N - l) ≃ Fin N :=
    finSumFinEquiv.trans (finCongr (Nat.add_sub_cancel' hl))
  have hx_inl (i : Fin l) : x (eSum (Sum.inl i)) = x₀ i := by
    have hi : (eSum (Sum.inl i)).1 < l := by simp [eSum]
    simp [x, joinConfig, hi]; rfl
  have hx_inr (j : Fin (N - l)) : x (eSum (Sum.inr j)) = y j := by
    have hj : ¬ (eSum (Sum.inr j)).1 < l := by simp [eSum]
    have hval : (eSum (Sum.inr j)).1 - l = j.1 := by simp [eSum]
    simp [x, joinConfig, hj, hval]
  have hsum_eq : ∑ i : Fin N, ∑ j ∈ Finset.univ.erase i, f (x i) (x j) =
      (∑ i : Fin l, ∑ j ∈ Finset.univ.erase i, f (x₀ i) (x₀ j)) +
      2 * (∑ i : Fin l, ∑ j : Fin (N - l), f (x₀ i) (y j)) +
      (∑ i : Fin (N - l), ∑ j ∈ Finset.univ.erase i, f (y i) (y j)) := by
    simp_rw [sum_univ_erase_eq_ite]
    rw [← Equiv.sum_comp eSum]; simp_rw [← Equiv.sum_comp eSum, eSum.injective.eq_iff,
      Fintype.sum_sum_type, Finset.sum_add_distrib]
    simp only [hx_inl, hx_inr, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq, ↓reduceIte]
    have hcross : (∑ i : Fin (N - l), ∑ j : Fin l, f (y i) (x₀ j)) =
        ∑ j : Fin l, ∑ i : Fin (N - l), f (x₀ j) (y i) := by
      rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by
        simp [f, norm_sub_rev]
    rw [hcross]; ring
  rw [interactionEnergy_def, ← mul_assoc, show (2 : ℝ) * (K / 2) = K by ring]
  change K * ∑ i : Fin N, ∑ j ∈ Finset.univ.erase i, f (x i) (x j) = _
  rw [hsum_eq, W_Nl_prescribed, W_Nl_cross, W_Nl_free]; ring

/-- Normalized free-particle configuration integral `C_{N,k,l}^{n-k}` in `(5.19a)`. -/
def C_Nkl_pow (N : ℕ) (k : ℝ) (l : ℕ) (K ε : ℝ) (Φ : ℝ → ℝ) (R : Set Space3) (b : ℝ) : ℝ :=
  let n : ℝ := 3 * (N : ℝ) / 2
  (volume.real R) ^ (-((N - l : ℕ) : ℝ)) *
    ∫ y in Set.pi Set.univ (fun _ : Fin (N - l) ↦ R),
      (posPart (1 - (b / n) * W_Nl_free K ε Φ y)) ^ (n - k)

/-- Root configuration factor `C_{N,k,l} = (C_{N,k,l}^{n-k})^{1/(n-k)}`. -/
def C_Nkl (N : ℕ) (k : ℝ) (l : ℕ) (K ε : ℝ) (Φ : ℝ → ℝ) (R : Set Space3) (b : ℝ) : ℝ :=
  let n : ℝ := 3 * (N : ℝ) / 2
  (C_Nkl_pow N k l K ε Φ R b) ^ ((n - k)⁻¹)

/-- Normalized prescribed-plus-free configuration integral `D_{N,k,l}^{n-k}` in `(5.19b)`. -/
def D_Nkl_pow (N : ℕ) (k : ℝ) (l : ℕ) (K ε : ℝ) (Φ : ℝ → ℝ) (R : Set Space3)
    (x₀ : Config3 l) (b : ℝ) : ℝ :=
  let n : ℝ := 3 * (N : ℝ) / 2
  (volume.real R) ^ (-((N - l : ℕ) : ℝ)) *
    ∫ y in Set.pi Set.univ (fun _ : Fin (N - l) ↦ R),
      (posPart (1 - (b / n) * W_Nl_free K ε Φ y - (b / n) * W_Nl_cross K ε Φ x₀ y)) ^ (n - k)

/-- Correlation ratio `γ_{N,k,l} = D_{N,k,l}^{n-k} / C_{N,k_0,l}^{n-k}`. -/
def gamma_Nkl (N : ℕ) (k : ℝ) (l : ℕ) (K ε : ℝ) (Φ : ℝ → ℝ) (R : Set Space3)
    (x₀ : Config3 l) (b : ℝ) : ℝ :=
  let n : ℝ := 3 * (N : ℝ) / 2
  D_Nkl_pow N k l K ε Φ R x₀ b / (C_Nkl N (5 / 2) l K ε Φ R b) ^ (n - k)

/-- Shifted inverse-temperature parameter `B' = B / (1 - (B/n) W_{Nl} - (B/n) U_{Nl})`. -/
def B_shifted (N l : ℕ) (K ε : ℝ) (Φ : ℝ → ℝ) (x₀ : Config3 l) (U_Nl B : ℝ) : ℝ :=
  let n : ℝ := 3 * (N : ℝ) / 2
  B / (1 - (B / n) * W_Nl_prescribed K ε Φ x₀ - (B / n) * U_Nl)

theorem C_Nkl_pow_def (N : ℕ) (k : ℝ) (l : ℕ) (K ε : ℝ) (Φ : ℝ → ℝ) (R : Set Space3) (b : ℝ) :
    C_Nkl_pow N k l K ε Φ R b =
      let n : ℝ := 3 * (N : ℝ) / 2
      (volume.real R) ^ (-((N - l : ℕ) : ℝ)) *
        ∫ y in Set.pi Set.univ (fun _ : Fin (N - l) ↦ R),
          (posPart (1 - (b / n) * W_Nl_free K ε Φ y)) ^ (n - k) := rfl

theorem C_Nkl_def (N : ℕ) (k : ℝ) (l : ℕ) (K ε : ℝ) (Φ : ℝ → ℝ) (R : Set Space3) (b : ℝ) :
    C_Nkl N k l K ε Φ R b = (C_Nkl_pow N k l K ε Φ R b) ^ ((3 * (N : ℝ) / 2 - k)⁻¹) := rfl

theorem D_Nkl_pow_def (N : ℕ) (k : ℝ) (l : ℕ) (K ε : ℝ) (Φ : ℝ → ℝ) (R : Set Space3)
    (x₀ : Config3 l) (b : ℝ) :
    D_Nkl_pow N k l K ε Φ R x₀ b =
      let n : ℝ := 3 * (N : ℝ) / 2
      (volume.real R) ^ (-((N - l : ℕ) : ℝ)) *
        ∫ y in Set.pi Set.univ (fun _ : Fin (N - l) ↦ R),
          (posPart (1 - (b / n) * W_Nl_free K ε Φ y - (b / n) * W_Nl_cross K ε Φ x₀ y)) ^
            (n - k) := rfl

theorem gamma_Nkl_def (N : ℕ) (k : ℝ) (l : ℕ) (K ε : ℝ) (Φ : ℝ → ℝ) (R : Set Space3)
    (x₀ : Config3 l) (b : ℝ) :
    gamma_Nkl N k l K ε Φ R x₀ b =
      D_Nkl_pow N k l K ε Φ R x₀ b / (C_Nkl N (5 / 2) l K ε Φ R b) ^ (3 * (N : ℝ) / 2 - k) := rfl

theorem B_shifted_def (N l : ℕ) (K ε : ℝ) (Φ : ℝ → ℝ) (x₀ : Config3 l) (U_Nl B : ℝ) :
    B_shifted N l K ε Φ x₀ U_Nl B =
      let n : ℝ := 3 * (N : ℝ) / 2
      B / (1 - (B / n) * W_Nl_prescribed K ε Φ x₀ - (B / n) * U_Nl) := rfl

/-- Exact finite-`N` algebraic factorization of the one-cell volume ratio `(5.17)` into the
shifted-parameter form `(5.20)` and the explicit residual correction factor. -/
theorem kappaNl_oneCell_eq {N l : ℕ} (hl : l + 2 ≤ N) {K ε : ℝ} (Φ : ℝ → ℝ)
    {R : Set Space3} (hR_pos : 0 < volume.real R)
    {x₀ : Config3 l} {U_Nl B : ℝ}
    (hs : 0 < 1 - (B / (3 * (N : ℝ) / 2)) * W_Nl_prescribed K ε Φ x₀ -
      (B / (3 * (N : ℝ) / 2)) * U_Nl)
    (hCB' : 0 < C_Nkl_pow N (5 / 2) l K ε Φ R (B_shifted N l K ε Φ x₀ U_Nl B))
    (hCB : 0 < C_Nkl_pow N (5 / 2) l K ε Φ R B) :
    let n : ℝ := 3 * (N : ℝ) / 2
    let k₀ : ℝ := 5 / 2
    let k₁ : ℝ := (3 * (l : ℝ) + 5) / 2
    let B' : ℝ := B_shifted N l K ε Φ x₀ U_Nl B
    let κ_raw : ℝ := hatK N l * (B / Real.pi) ^ (3 * (l : ℝ) / 2) *
      ((∫ y in Set.pi Set.univ (fun _ : Fin (N - l) ↦ R),
        (posPart (1 - (B / n) * (2 * interactionEnergy K ε Φ (joinConfig (by omega) x₀ y)) -
          (B / n) * U_Nl)) ^ (n - k₁)) /
       (∫ x in Set.pi Set.univ (fun _ : Fin N ↦ R),
        (posPart (1 - (B / n) * (2 * interactionEnergy K ε Φ x))) ^ (n - k₀)))
    (volume.real R) ^ (l : ℝ) * κ_raw =
      hatK N l * (B / Real.pi) ^ (3 * (l : ℝ) / 2) *
        (posPart (1 - (B / n) * W_Nl_prescribed K ε Φ x₀ - (B / n) * U_Nl)) ^ (n - k₁) *
        (C_Nkl N k₀ l K ε Φ R B' / C_Nkl N k₀ l K ε Φ R B) ^ (n - k₀) *
        gamma_Nkl N k₁ l K ε Φ R x₀ B' *
        ((C_Nkl N k₀ l K ε Φ R B') ^ (k₀ - k₁) *
          (C_Nkl_pow N k₀ l K ε Φ R B / C_Nkl_pow N k₀ 0 K ε Φ R B)) := by
  intro n k₀ k₁ B' κ_raw
  set s : ℝ := 1 - (B / n) * W_Nl_prescribed K ε Φ x₀ - (B / n) * U_Nl
  set r : ℝ := volume.real R
  have hn0 : n ≠ 0 := by
    have : (2 : ℝ) ≤ N := by exact_mod_cast (by omega : 2 ≤ N)
    dsimp [n]; linarith
  have hnk₀ : n - k₀ ≠ 0 := by
    have : (2 : ℝ) ≤ N := by exact_mod_cast (by omega : 2 ≤ N)
    dsimp [n, k₀]; linarith
  have hnum_eq : ∫ y in Set.pi Set.univ (fun _ : Fin (N - l) ↦ R),
      (posPart (1 - (B / n) * (2 * interactionEnergy K ε Φ (joinConfig (by omega) x₀ y)) -
        (B / n) * U_Nl)) ^ (n - k₁) =
      s ^ (n - k₁) * (r ^ ((N - l : ℕ) : ℝ) * D_Nkl_pow N k₁ l K ε Φ R x₀ B') := by
    have heq (y : Config3 (N - l)) :
        (posPart (1 - (B / n) * (2 * interactionEnergy K ε Φ (joinConfig (by omega) x₀ y)) -
          (B / n) * U_Nl)) ^ (n - k₁) =
        s ^ (n - k₁) * (posPart (1 - (B' / n) * W_Nl_free K ε Φ y -
          (B' / n) * W_Nl_cross K ε Φ x₀ y)) ^ (n - k₁) := by
      have hid : 1 - (B / n) * (2 * interactionEnergy K ε Φ (joinConfig (by omega) x₀ y)) -
          (B / n) * U_Nl =
          s * (1 - (B' / n) * W_Nl_free K ε Φ y - (B' / n) * W_Nl_cross K ε Φ x₀ y) := by
        have hB' : B' = B / s := rfl
        rw [oneCell_energy_splitting_eq, hB']
        have h1 : B / n * (W_Nl_prescribed K ε Φ x₀ + W_Nl_cross K ε Φ x₀ y +
            W_Nl_free K ε Φ y) + B / n * U_Nl =
            (1 - s) + B / n * (W_Nl_cross K ε Φ x₀ y + W_Nl_free K ε Φ y) := by
          dsimp only [s]; ring
        have h2 : 1 - (B / n * (W_Nl_prescribed K ε Φ x₀ + W_Nl_cross K ε Φ x₀ y +
            W_Nl_free K ε Φ y)) - B / n * U_Nl =
            s - B / n * (W_Nl_cross K ε Φ x₀ y + W_Nl_free K ε Φ y) := by linarith [h1]
        rw [h2]; field_simp [hs.ne', hn0]; ring
      rw [hid, posPart_mul_nonneg hs.le, Real.mul_rpow hs.le (posPart_nonneg _)]
    simp_rw [heq, integral_const_mul]
    have hrpow : r ^ ((N - l : ℕ) : ℝ) * r ^ (-((N - l : ℕ) : ℝ)) = 1 := by
      rw [← Real.rpow_add hR_pos, add_neg_cancel, Real.rpow_zero]
    dsimp only [D_Nkl_pow]; rw [← mul_assoc (r ^ ((N - l : ℕ) : ℝ))]
    change s ^ (n - k₁) * _ = s ^ (n - k₁) * ((r ^ ((N - l : ℕ) : ℝ) * r ^ (-((N - l : ℕ) : ℝ))) *
      ∫ y in Set.pi Set.univ (fun _ : Fin (N - l) ↦ R),
        (posPart (1 - (B' / n) * W_Nl_free K ε Φ y - (B' / n) * W_Nl_cross K ε Φ x₀ y)) ^
          (n - k₁))
    rw [hrpow, one_mul]
  have hden_eq : ∫ x in Set.pi Set.univ (fun _ : Fin N ↦ R),
      (posPart (1 - (B / n) * (2 * interactionEnergy K ε Φ x))) ^ (n - k₀) =
      r ^ (N : ℝ) * C_Nkl_pow N k₀ 0 K ε Φ R B := by
    simp_rw [two_mul_interactionEnergy_eq_W_Nl_free]
    have hrpow : r ^ (N : ℝ) * r ^ (-((N : ℕ) : ℝ)) = 1 := by
      rw [← Real.rpow_add hR_pos, add_neg_cancel, Real.rpow_zero]
    dsimp only [C_Nkl_pow]; rw [Nat.sub_zero, ← mul_assoc (r ^ (N : ℝ))]
    change _ = (r ^ (N : ℝ) * r ^ (-(N : ℝ))) *
      ∫ x in Set.pi Set.univ (fun _ : Fin N ↦ R),
        (posPart (1 - (B / n) * W_Nl_free K ε Φ x)) ^ (n - k₀)
    rw [hrpow, one_mul]
  have hrN : r ^ (l : ℝ) * r ^ ((N - l : ℕ) : ℝ) = r ^ (N : ℝ) := by
    rw [← Real.rpow_add hR_pos, Nat.cast_sub (by omega : l ≤ N)]; congr 1; ring
  have hcB'_pos : 0 < C_Nkl N k₀ l K ε Φ R B' := Real.rpow_pos_of_pos hCB' _
  have hcB_pos : 0 < C_Nkl N k₀ l K ε Φ R B := Real.rpow_pos_of_pos hCB _
  have hcB_pow : (C_Nkl N k₀ l K ε Φ R B) ^ (n - k₀) = C_Nkl_pow N k₀ l K ε Φ R B := by
    rw [C_Nkl]; dsimp only [n, k₀]; rw [← Real.rpow_mul hCB.le, inv_mul_cancel₀ hnk₀, Real.rpow_one]
  have hcB'_comb : (C_Nkl N k₀ l K ε Φ R B') ^ (n - k₀) /
      (C_Nkl N k₀ l K ε Φ R B') ^ (n - k₁) * (C_Nkl N k₀ l K ε Φ R B') ^ (k₀ - k₁) = 1 := by
    rw [div_eq_mul_inv, ← Real.rpow_neg hcB'_pos.le, ← Real.rpow_add hcB'_pos,
      ← Real.rpow_add hcB'_pos, show n - k₀ + -(n - k₁) + (k₀ - k₁) = 0 by ring, Real.rpow_zero]
  dsimp only [κ_raw]
  rw [hnum_eq, hden_eq, posPart_of_nonneg hs.le,
    Real.div_rpow hcB'_pos.le hcB_pos.le, hcB_pow, gamma_Nkl]
  have hleft_r : r ^ (l : ℝ) * (hatK N l * (B / Real.pi) ^ (3 * (l : ℝ) / 2) *
      (s ^ (n - k₁) * (r ^ ((N - l : ℕ) : ℝ) * D_Nkl_pow N k₁ l K ε Φ R x₀ B') /
        (r ^ (N : ℝ) * C_Nkl_pow N k₀ 0 K ε Φ R B))) =
      hatK N l * (B / Real.pi) ^ (3 * (l : ℝ) / 2) * s ^ (n - k₁) *
        (D_Nkl_pow N k₁ l K ε Φ R x₀ B' / C_Nkl_pow N k₀ 0 K ε Φ R B) := by
    have hrN_ne : r ^ (N : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hR_pos _).ne'
    calc _ = hatK N l * (B / Real.pi) ^ (3 * (l : ℝ) / 2) * s ^ (n - k₁) *
          ((r ^ (N : ℝ) * D_Nkl_pow N k₁ l K ε Φ R x₀ B') /
            (r ^ (N : ℝ) * C_Nkl_pow N k₀ 0 K ε Φ R B)) := by rw [← hrN]; ring
      _ = _ := by rw [mul_div_mul_left _ _ hrN_ne]
  rw [hleft_r]
  have hmid : (C_Nkl N k₀ l K ε Φ R B') ^ (n - k₀) / C_Nkl_pow N k₀ l K ε Φ R B *
      (D_Nkl_pow N k₁ l K ε Φ R x₀ B' / (C_Nkl N (5 / 2) l K ε Φ R B') ^ (n - k₁)) *
      ((C_Nkl N k₀ l K ε Φ R B') ^ (k₀ - k₁) *
        (C_Nkl_pow N k₀ l K ε Φ R B / C_Nkl_pow N k₀ 0 K ε Φ R B)) =
      D_Nkl_pow N k₁ l K ε Φ R x₀ B' / C_Nkl_pow N k₀ 0 K ε Φ R B := by
    change (C_Nkl N k₀ l K ε Φ R B') ^ (n - k₀) / C_Nkl_pow N k₀ l K ε Φ R B *
        (D_Nkl_pow N k₁ l K ε Φ R x₀ B' / (C_Nkl N k₀ l K ε Φ R B') ^ (n - k₁)) *
        ((C_Nkl N k₀ l K ε Φ R B') ^ (k₀ - k₁) *
          (C_Nkl_pow N k₀ l K ε Φ R B / C_Nkl_pow N k₀ 0 K ε Φ R B)) = _
    calc _ = ((C_Nkl N k₀ l K ε Φ R B') ^ (n - k₀) / (C_Nkl N k₀ l K ε Φ R B') ^ (n - k₁) *
            (C_Nkl N k₀ l K ε Φ R B') ^ (k₀ - k₁)) *
          ((D_Nkl_pow N k₁ l K ε Φ R x₀ B' / C_Nkl_pow N k₀ l K ε Φ R B) *
            (C_Nkl_pow N k₀ l K ε Φ R B / C_Nkl_pow N k₀ 0 K ε Φ R B)) := by ring
      _ = 1 * (D_Nkl_pow N k₁ l K ε Φ R x₀ B' / C_Nkl_pow N k₀ 0 K ε Φ R B) := by
        rw [hcB'_comb, div_mul_div_cancel₀ hCB.ne']
      _ = _ := one_mul _
  calc _ = hatK N l * (B / Real.pi) ^ (3 * (l : ℝ) / 2) * s ^ (n - k₁) *
          ((C_Nkl N k₀ l K ε Φ R B') ^ (n - k₀) / C_Nkl_pow N k₀ l K ε Φ R B *
            (D_Nkl_pow N k₁ l K ε Φ R x₀ B' / (C_Nkl N (5 / 2) l K ε Φ R B') ^ (n - k₁)) *
            ((C_Nkl N k₀ l K ε Φ R B') ^ (k₀ - k₁) *
              (C_Nkl_pow N k₀ l K ε Φ R B / C_Nkl_pow N k₀ 0 K ε Φ R B))) := by rw [hmid]
    _ = _ := by ring

/-- One-cell finite-`N` rescaled marginal density `φ_{Nl}` in `(5.22)` evaluated in local relative
coordinates `(x, u, ξ, v)`. -/
def phiNl_oneCell (N l : ℕ) (K ε : ℝ) (Φ : ℝ → ℝ) (R : Set Space3) (ρ B : ℝ)
    (ubar : Space3) (x u : Space3) (ξ v : Fin l → Space3) : ℝ :=
  let n : ℝ := 3 * (N : ℝ) / 2
  let k₀ : ℝ := 5 / 2
  let k₁ : ℝ := (3 * (l : ℝ) + 5) / 2
  let V_Nl : ℝ := (∑ j : Fin l, ‖u - ubar + v j‖ ^ 2) +
    ((N - l : ℕ) : ℝ)⁻¹ * ‖∑ j : Fin l, (u - ubar + v j)‖ ^ 2
  let W_l : ℝ := K * ∑ j : Fin l, ∑ k ∈ Finset.univ.erase j, Φ (‖ξ j - ξ k‖)
  let x₀ : Config3 l := fun j ↦ x + ε • ξ j
  let B' : ℝ := B / (1 - (B / n) * W_l - (B / n) * V_Nl)
  hatK N l * (B / Real.pi) ^ (3 * (l : ℝ) / 2) *
    (posPart (1 - (B / n) * W_l - (B / n) * V_Nl)) ^ (n - k₁) * ρ ^ l *
    (C_Nkl N k₀ l K ε Φ R B' / C_Nkl N k₀ l K ε Φ R B) ^ (n - k₀) *
    gamma_Nkl N k₁ l K ε Φ R x₀ B'

/-- Coordinate projection from `PhaseEuc N` onto the first `l` particles in `PhaseEuc l`. -/
def projFirstPhaseEuc (N l : ℕ) (hl : l ≤ N) (e : PhaseEuc N) : PhaseEuc l :=
  WithLp.toLp 2 fun (b, i, α) ↦ e (b, ⟨i.1, Nat.lt_of_lt_of_le i.2 hl⟩, α)

/-- General rescaled `l`-particle marginal density `φ_{Nl}` obtained from
`constrainedPhaseMeasure` via pushforward marginalization, Radon-Nikodym differentiation against
Lebesgue measure, mass-factorial normalization, and relative coordinates. -/
def phiGeneral (N ν l : ℕ) (hl : l ≤ N) (mN K ε : ℝ) (Φ : ℝ → ℝ)
    (R : Fin ν → Set Space3) (ρField : Space3 → ℝ) (uField : Space3 → Space3)
    (eField : Space3 → ℝ) (x u : Space3) (ξ v : Fin l → Space3) : ℝ :=
  let μ := constrainedPhaseMeasure N ν mN K ε Φ R ρField uField eField
  let μ_l := μ.map (projFirstPhaseEuc N l hl)
  let π_Nl := ((μ Set.univ)⁻¹ • μ_l).rnDeriv volume
  let pt := phase3ToPhaseEuc l (fun j ↦ x + ε • ξ j, fun j ↦ u + v j)
  (mN ^ l * (N ! : ℝ) / ((N - l)! : ℝ)) * (π_Nl pt).toReal

theorem phiNl_oneCell_def (N l : ℕ) (K ε : ℝ) (Φ : ℝ → ℝ) (R : Set Space3) (ρ B : ℝ)
    (ubar : Space3) (x u : Space3) (ξ v : Fin l → Space3) :
    phiNl_oneCell N l K ε Φ R ρ B ubar x u ξ v =
      let n : ℝ := 3 * (N : ℝ) / 2
      let k₀ : ℝ := 5 / 2
      let k₁ : ℝ := (3 * (l : ℝ) + 5) / 2
      let V_Nl : ℝ := (∑ j : Fin l, ‖u - ubar + v j‖ ^ 2) +
        ((N - l : ℕ) : ℝ)⁻¹ * ‖∑ j : Fin l, (u - ubar + v j)‖ ^ 2
      let W_l : ℝ := K * ∑ j : Fin l, ∑ k ∈ Finset.univ.erase j, Φ (‖ξ j - ξ k‖)
      let x₀ : Config3 l := fun j ↦ x + ε • ξ j
      let B' : ℝ := B / (1 - (B / n) * W_l - (B / n) * V_Nl)
      hatK N l * (B / Real.pi) ^ (3 * (l : ℝ) / 2) *
        (posPart (1 - (B / n) * W_l - (B / n) * V_Nl)) ^ (n - k₁) * ρ ^ l *
        (C_Nkl N k₀ l K ε Φ R B' / C_Nkl N k₀ l K ε Φ R B) ^ (n - k₀) *
        gamma_Nkl N k₁ l K ε Φ R x₀ B' := rfl

theorem projFirstPhaseEuc_def (N l : ℕ) (hl : l ≤ N) (e : PhaseEuc N) :
    projFirstPhaseEuc N l hl e =
      WithLp.toLp 2 fun (b, i, α) ↦ e (b, ⟨i.1, Nat.lt_of_lt_of_le i.2 hl⟩, α) := rfl

theorem phiGeneral_def (N ν l : ℕ) (hl : l ≤ N) (mN K ε : ℝ) (Φ : ℝ → ℝ)
    (R : Fin ν → Set Space3) (ρField : Space3 → ℝ) (uField : Space3 → Space3)
    (eField : Space3 → ℝ) (x u : Space3) (ξ v : Fin l → Space3) :
    phiGeneral N ν l hl mN K ε Φ R ρField uField eField x u ξ v =
      let μ := constrainedPhaseMeasure N ν mN K ε Φ R ρField uField eField
      let μ_l := μ.map (projFirstPhaseEuc N l hl)
      let π_Nl := ((μ Set.univ)⁻¹ • μ_l).rnDeriv volume
      let pt := phase3ToPhaseEuc l (fun j ↦ x + ε • ξ j, fun j ↦ u + v j)
      (mN ^ l * (N ! : ℝ) / ((N - l)! : ℝ)) * (π_Nl pt).toReal := rfl

/-- One-cell limit conjecture (`\label{conj:cell}`, Conjecture 3) asserting that along a
subsequence the repaired one-cell rescaled marginal densities (matching `phiNl_oneCell_repaired`
with the `(C_{N,k₀,l}(B'))^{k₀ - k₁}` prefactor of `(5.20)`/`(6.31)`) and the general constrained
marginal densities converge uniformly on bounded subsets of `(u, ξ, v)` (with `ξ 0 = 0` and
`v 0 = 0`) to a common limit. -/
def OneCellLimitConjecture (l : ℕ) (ν : ℕ → ℕ) (R : (N : ℕ) → Fin (ν N) → Set Space3)
    (R_ref : ℕ → Set Space3) (mN ε : ℕ → ℝ) (K : ℝ) (Φ : ℝ → ℝ)
    (ρField : Space3 → ℝ) (uField : Space3 → Space3) (eField : Space3 → ℝ)
    (x : Space3) (ρ B : ℝ) (ubar : Space3) : Prop :=
  ∃ (seq : ℕ → ℕ) (hseq : ∀ k, l ≤ seq k)
    (limFn : Space3 × (Fin l → Space3) × (Fin l → Space3) → ℝ),
    StrictMono seq ∧ ∀ Kset : Set (Space3 × (Fin l → Space3) × (Fin l → Space3)),
      IsBounded Kset →
      (∀ p ∈ Kset, ∀ h0 : 0 < l, p.2.1 ⟨0, h0⟩ = 0 ∧ p.2.2 ⟨0, h0⟩ = 0) →
      TendstoUniformlyOn (fun k p ↦
        let n : ℝ := 3 * (seq k : ℝ) / 2
        let k₀ : ℝ := 5 / 2
        let k₁ : ℝ := (3 * (l : ℝ) + 5) / 2
        let V_Nl : ℝ := (∑ j : Fin l, ‖p.1 - ubar + p.2.2 j‖ ^ 2) +
          ((seq k - l : ℕ) : ℝ)⁻¹ * ‖∑ j : Fin l, (p.1 - ubar + p.2.2 j)‖ ^ 2
        let W_l : ℝ := K * ∑ j : Fin l, ∑ k' ∈ Finset.univ.erase j, Φ (‖p.2.1 j - p.2.1 k'‖)
        let B' : ℝ := B / (1 - (B / n) * W_l - (B / n) * V_Nl)
        phiNl_oneCell (seq k) l K (ε (seq k)) Φ (R_ref (seq k)) ρ B ubar x p.1 p.2.1 p.2.2 *
          (C_Nkl (seq k) k₀ l K (ε (seq k)) Φ (R_ref (seq k)) B') ^ (k₀ - k₁))
        limFn atTop Kset ∧
      TendstoUniformlyOn (fun k p ↦
        phiGeneral (seq k) (ν (seq k)) l (hseq k) (mN (seq k)) K (ε (seq k)) Φ (R (seq k))
          ρField uField eField x p.1 p.2.1 p.2.2)
        limFn atTop Kset

@[simp, grind =]
theorem oneCellLimitConjecture_iff (l : ℕ) (ν : ℕ → ℕ) (R : (N : ℕ) → Fin (ν N) → Set Space3)
    (R_ref : ℕ → Set Space3) (mN ε : ℕ → ℝ) (K : ℝ) (Φ : ℝ → ℝ)
    (ρField : Space3 → ℝ) (uField : Space3 → Space3) (eField : Space3 → ℝ)
    (x : Space3) (ρ B : ℝ) (ubar : Space3) :
    OneCellLimitConjecture l ν R R_ref mN ε K Φ ρField uField eField x ρ B ubar ↔
      ∃ (seq : ℕ → ℕ) (hseq : ∀ k, l ≤ seq k)
        (limFn : Space3 × (Fin l → Space3) × (Fin l → Space3) → ℝ),
        StrictMono seq ∧ ∀ Kset : Set (Space3 × (Fin l → Space3) × (Fin l → Space3)),
          IsBounded Kset →
          (∀ p ∈ Kset, ∀ h0 : 0 < l, p.2.1 ⟨0, h0⟩ = 0 ∧ p.2.2 ⟨0, h0⟩ = 0) →
          TendstoUniformlyOn (fun k p ↦
            let n : ℝ := 3 * (seq k : ℝ) / 2
            let k₀ : ℝ := 5 / 2
            let k₁ : ℝ := (3 * (l : ℝ) + 5) / 2
            let V_Nl : ℝ := (∑ j : Fin l, ‖p.1 - ubar + p.2.2 j‖ ^ 2) +
              ((seq k - l : ℕ) : ℝ)⁻¹ * ‖∑ j : Fin l, (p.1 - ubar + p.2.2 j)‖ ^ 2
            let W_l : ℝ := K * ∑ j : Fin l, ∑ k' ∈ Finset.univ.erase j, Φ (‖p.2.1 j - p.2.1 k'‖)
            let B' : ℝ := B / (1 - (B / n) * W_l - (B / n) * V_Nl)
            phiNl_oneCell (seq k) l K (ε (seq k)) Φ (R_ref (seq k)) ρ B ubar x p.1 p.2.1 p.2.2 *
              (C_Nkl (seq k) k₀ l K (ε (seq k)) Φ (R_ref (seq k)) B') ^ (k₀ - k₁))
            limFn atTop Kset ∧
          TendstoUniformlyOn (fun k p ↦
            phiGeneral (seq k) (ν (seq k)) l (hseq k) (mN (seq k)) K (ε (seq k)) Φ (R (seq k))
              ρField uField eField x p.1 p.2.1 p.2.2)
            limFn atTop Kset := Iff.rfl

end Papers.arxiv_2608_10612
