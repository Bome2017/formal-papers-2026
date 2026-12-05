module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yingying Cai, Cole Jeznach, Xavier Tolsa,
   "Failure of dimension drop for harmonic measure on Ahlfors regular flat boundaries",
   arXiv:2610.15805, https://arxiv.org/abs/2610.15805. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.RootsExtrema

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic

/-!
# Chebyshev Nodes and Preliminary Reciprocal Estimates

This module formalizes the basic identities and reciprocal-sum estimates for the first-kind
Chebyshev nodes $q_j = \cos \theta_j$ with angles $\theta_j = \frac{(2j + 1)\pi}{2N}$
(`j : Fin N`), corresponding to the $1$-indexed nodes $\frac{(2j - 1)\pi}{2N}$ ($1 \le j \le N$).

## Main declarations

All declarations live in `namespace Papers.«arxiv-2610.15805»`:
* `chebAngle`, `chebAngle_def`, `chebAngle_pos`, `chebAngle_lt_pi`, `sin_chebAngle_pos`,
  `chebAngle_rev`: Chebyshev angles and symmetries.
* `chebNode`, `chebNode_def`, `chebNode_rev`, `chebNode_mem_Icc`, `chebNode_strictAnti`,
  `chebNode_inj`, `one_sub_chebNode_sq`, `sin_chebAngle_ge_inv`, `sin_chebAngle_zero_le`,
  `abs_chebNode_le_one`: Chebyshev nodes, monotonicity, and sine lower bounds.
* `chebInteraction`, `chebInteraction_def`, `chebInteractionMax`, `chebInteractionMax_def`,
  `chebProfile`, `chebProfile_def`, `chebMinGap`, `chebMinGap_def`, `chebMinGap_pos`,
  `chebMinGap_le`: logarithmic interaction sums $b_j$, maximum $b_*$, profile
  $\beta_j = b_j - b_*$, and minimal gap $d_N$.
* `sum_chebNode_eq_zero`, `sum_chebNode_pow_three_eq_zero`, `inv_mul_sum_chebNode_sq`,
  `sum_chebNode_sq`: odd and quadratic moment identities.
* `chebyshevT_eq_prod`, `eval_derivative_chebyshevT_chebNode`, `prod_abs_chebNode_sub`:
  product factorization and derivative identities for $T_N$.
* `chebInteraction_eq`, `chebInteractionMax_eq_sup`, `chebProfile_eq`, `chebProfile_le_zero`,
  `sum_inv_chebNode_sub`, `sum_inv_chebNode_sub_sq_eq`, `sum_inv_chebNode_sub_sq_le`,
  `chebMinGap_comparable`, `chebNode_consec_gap_comparable`, `abs_chebNode_sub_ge`,
  `sum_inv_abs_chebNode_sub_le`: explicit logarithmic profiles, reciprocal sums, and gap
  comparability estimates.
* `sum_sin_rpow_div_chebNode_sub_pow_le`, `sum_sin_rpow_div_bilip_chebNode_sub_pow_le`:
  weighted reciprocal-power sums for Chebyshev nodes and their bi-Lipschitz images.

## Source correspondence

* `nodrop12d.tex` (Section 2, lines 504--709,
  inside `namespace Papers.«arxiv-2610.15805»`):
  - Equation `\eqref{eqn:bj}`: `chebInteraction`, `chebInteractionMax`, `chebProfile`.
  - Lemma `\label{lem:cheb0}`: `sum_chebNode_eq_zero`, `sum_chebNode_pow_three_eq_zero`,
    `inv_mul_sum_chebNode_sq`, `sum_chebNode_sq`.
  - Equations `\eqref{eq:def-TN}`--`\eqref{eqTX5}`: `chebyshevT_eq_prod`,
    `eval_derivative_chebyshevT_chebNode`, `prod_abs_chebNode_sub`.
  - Lemma `\label{lem:cheb}` (`\eqref{eqTX20}`--`\eqref{eqTX23}`): `chebInteraction_eq`,
    `chebInteractionMax_eq_sup`, `chebProfile_eq`, `chebProfile_le_zero`, `sum_inv_chebNode_sub`,
    `sum_inv_chebNode_sub_sq_eq`, `sum_inv_chebNode_sub_sq_le`, `chebMinGap_comparable`,
    `chebNode_consec_gap_comparable`, `sum_inv_abs_chebNode_sub_le`.
  - Lemma `\label{lem:weighted}`: `abs_chebNode_sub_ge`,
    `sum_sin_rpow_div_chebNode_sub_pow_le`, `sum_sin_rpow_div_bilip_chebNode_sub_pow_le`.
-/

@[expose] public section

namespace Papers.arxiv_2610_15805

open Polynomial Real

section AnglesAndNodes

/-- The `j`-th Chebyshev angle `((2 * j + 1) * π) / (2 * N)` in `(0, π)` for `j : Fin N`. -/
noncomputable def chebAngle (N : ℕ) (j : Fin N) : ℝ :=
  ((2 * (j : ℝ) + 1) * Real.pi) / (2 * N)

/-- Definitional formula for `Papers.«arxiv-2610.15805».chebAngle`. -/
theorem chebAngle_def (N : ℕ) (j : Fin N) :
    chebAngle N j = ((2 * (j : ℝ) + 1) * Real.pi) / (2 * N) := rfl

/-- Every Chebyshev angle `chebAngle N j` is strictly positive when `1 ≤ N`. -/
theorem chebAngle_pos {N : ℕ} (hN : 1 ≤ N) (j : Fin N) : 0 < chebAngle N j := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  rw [chebAngle_def]
  positivity

/-- Every Chebyshev angle `chebAngle N j` is strictly less than `π` when `1 ≤ N`. -/
theorem chebAngle_lt_pi {N : ℕ} (hN : 1 ≤ N) (j : Fin N) : chebAngle N j < Real.pi := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hj_lt : (j : ℝ) + 1 ≤ N := by exact_mod_cast j.isLt
  rw [chebAngle_def, div_lt_iff₀ (by positivity)]
  nlinarith [Real.pi_pos]

/-- For `1 ≤ N`, `Real.sin (chebAngle N j)` is strictly positive for every `j : Fin N`. -/
theorem sin_chebAngle_pos {N : ℕ} (hN : 1 ≤ N) (j : Fin N) :
    0 < Real.sin (chebAngle N j) :=
  Real.sin_pos_of_pos_of_lt_pi (chebAngle_pos hN j) (chebAngle_lt_pi hN j)

/-- Reversing the index `j ↦ j.rev` reflects `chebAngle N j` across `π / 2`. -/
theorem chebAngle_rev {N : ℕ} (hN : 1 ≤ N) (j : Fin N) :
    chebAngle N j.rev = Real.pi - chebAngle N j := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hj_lt : (j : ℕ) + 1 ≤ N := j.isLt
  have hrev : (j.rev : ℝ) = (N : ℝ) - 1 - (j : ℝ) := by
    rw [Fin.val_rev]
    have hnat : N - ((j : ℕ) + 1) + ((j : ℕ) + 1) = N := Nat.sub_add_cancel hj_lt
    have hcast : ((N - ((j : ℕ) + 1) : ℕ) : ℝ) + ((j : ℝ) + 1) = (N : ℝ) := by
      exact_mod_cast hnat
    linarith
  rw [chebAngle_def, chebAngle_def, hrev]
  field_simp [hNpos.ne']
  ring

/-- The `j`-th Chebyshev node `cos (chebAngle N j)` in `[-1, 1]` for `j : Fin N`. -/
noncomputable def chebNode (N : ℕ) (j : Fin N) : ℝ :=
  Real.cos (chebAngle N j)

/-- Definitional formula for `Papers.«arxiv-2610.15805».chebNode`. -/
theorem chebNode_def (N : ℕ) (j : Fin N) :
    chebNode N j = Real.cos (chebAngle N j) := rfl

/-- Reversing the index `j ↦ j.rev` negates `chebNode N j`. -/
theorem chebNode_rev {N : ℕ} (j : Fin N) : chebNode N j.rev = -chebNode N j := by
  rw [chebNode_def, chebNode_def, chebAngle_rev j.pos, Real.cos_pi_sub]

/-- Every Chebyshev node lies in `[-1, 1]`. -/
theorem chebNode_mem_Icc {N : ℕ} (j : Fin N) : chebNode N j ∈ Set.Icc (-1 : ℝ) 1 :=
  Real.cos_mem_Icc _

/-- For `1 ≤ N`, the Chebyshev nodes `chebNode N` are strictly decreasing on `Fin N`. -/
theorem chebNode_strictAnti {N : ℕ} (hN : 1 ≤ N) : StrictAnti (chebNode N) := by
  intro i j hij
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hijR : (i : ℝ) < (j : ℝ) := Nat.cast_lt.mpr hij
  have hi_mem : chebAngle N i ∈ Set.Icc 0 Real.pi :=
    ⟨(chebAngle_pos hN i).le, (chebAngle_lt_pi hN i).le⟩
  have hj_mem : chebAngle N j ∈ Set.Icc 0 Real.pi :=
    ⟨(chebAngle_pos hN j).le, (chebAngle_lt_pi hN j).le⟩
  have hθ_lt : chebAngle N i < chebAngle N j := by
    rw [chebAngle_def, chebAngle_def]
    gcongr
  exact Real.strictAntiOn_cos hi_mem hj_mem hθ_lt

/-- For `1 ≤ N`, `chebNode N` is injective on `Fin N`. -/
theorem chebNode_inj {N : ℕ} (hN : 1 ≤ N) : Function.Injective (chebNode N) :=
  (chebNode_strictAnti hN).injective

/-- Pythagorean identity `1 - (chebNode N j)^2 = sin(chebAngle N j)^2`. -/
theorem one_sub_chebNode_sq {N : ℕ} (j : Fin N) :
    1 - chebNode N j ^ 2 = Real.sin (chebAngle N j) ^ 2 := by
  rw [chebNode_def]
  linarith [Real.sin_sq_add_cos_sq (chebAngle N j)]

/-- For `1 ≤ N`, `sin (chebAngle N j)` attains its minimum at `j = 0`. -/
theorem sin_chebAngle_zero_le {N : ℕ} (hN : 1 ≤ N) (j : Fin N) :
    Real.sin (chebAngle N ⟨0, hN⟩) ≤ Real.sin (chebAngle N j) := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have h0_nn : -(Real.pi / 2) ≤ chebAngle N ⟨0, hN⟩ :=
    (by linarith [Real.pi_pos] : -(Real.pi / 2) ≤ 0).trans (chebAngle_pos hN ⟨0, hN⟩).le
  have h0_le : ∀ k : Fin N, chebAngle N ⟨0, hN⟩ ≤ chebAngle N k := fun k ↦ by
    rw [chebAngle_def, chebAngle_def]
    have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k.1
    simp only [Nat.cast_zero, mul_zero, zero_add]
    gcongr
    linarith
  rcases le_or_gt (chebAngle N j) (Real.pi / 2) with hj | hj
  · exact Real.sin_le_sin_of_le_of_le_pi_div_two h0_nn hj (h0_le j)
  · have hrev_le : chebAngle N j.rev ≤ Real.pi / 2 := by
      rw [chebAngle_rev hN j]
      linarith
    have hsin_rev : Real.sin (chebAngle N j.rev) = Real.sin (chebAngle N j) := by
      rw [chebAngle_rev hN j, Real.sin_pi_sub]
    rw [← hsin_rev]
    exact Real.sin_le_sin_of_le_of_le_pi_div_two h0_nn hrev_le (h0_le j.rev)

/-- For `1 ≤ N`, `(N : ℝ)⁻¹ ≤ Real.sin (chebAngle N j)` for every `j : Fin N`. -/
theorem sin_chebAngle_ge_inv {N : ℕ} (hN : 1 ≤ N) (j : Fin N) :
    (N : ℝ)⁻¹ ≤ Real.sin (chebAngle N j) := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have h0_nn : 0 ≤ chebAngle N ⟨0, hN⟩ := (chebAngle_pos hN ⟨0, hN⟩).le
  have h0_le_half : chebAngle N ⟨0, hN⟩ ≤ Real.pi / 2 := by
    rw [chebAngle_def]
    simp only [Nat.cast_zero, mul_zero, zero_add, one_mul]
    rw [div_le_div_iff₀ (by positivity) two_pos]
    have h1N : (1 : ℝ) ≤ N := Nat.one_le_cast.mpr hN
    nlinarith [Real.pi_pos]
  have hjordan := Real.mul_le_sin h0_nn h0_le_half
  have hval : 2 / Real.pi * chebAngle N ⟨0, hN⟩ = (N : ℝ)⁻¹ := by
    rw [chebAngle_def]
    simp only [Nat.cast_zero, mul_zero, zero_add, one_mul]
    field_simp [Real.pi_ne_zero, hNpos.ne']
  rw [hval] at hjordan
  exact hjordan.trans (sin_chebAngle_zero_le hN j)

/-- Every Chebyshev node satisfies `|chebNode N j| ≤ 1`. -/
theorem abs_chebNode_le_one {N : ℕ} (j : Fin N) : |chebNode N j| ≤ 1 :=
  Real.abs_cos_le_one (chebAngle N j)

/-- Logarithmic interaction sum `b_j = ∑_{k ≠ j} log |q_j - q_k|`. -/
noncomputable def chebInteraction (N : ℕ) (j : Fin N) : ℝ :=
  ∑ k ∈ Finset.univ.erase j, Real.log |chebNode N j - chebNode N k|

/-- Definitional formula for `Papers.«arxiv-2610.15805».chebInteraction`. -/
theorem chebInteraction_def (N : ℕ) (j : Fin N) :
    chebInteraction N j =
      ∑ k ∈ Finset.univ.erase j, Real.log |chebNode N j - chebNode N k| := rfl

/-- Maximum logarithmic interaction `b_*`, attained at index `0` for `0 < N`
(and `0` if `N = 0`). -/
noncomputable def chebInteractionMax (N : ℕ) : ℝ :=
  if h : 0 < N then chebInteraction N ⟨0, h⟩ else 0

/-- Definitional formula for `Papers.«arxiv-2610.15805».chebInteractionMax`. -/
theorem chebInteractionMax_def (N : ℕ) :
    chebInteractionMax N = if h : 0 < N then chebInteraction N ⟨0, h⟩ else 0 := rfl

/-- Relative logarithmic interaction profile `β_j = b_j - b_*`. -/
noncomputable def chebProfile (N : ℕ) (j : Fin N) : ℝ :=
  chebInteraction N j - chebInteractionMax N

/-- Definitional formula for `Papers.«arxiv-2610.15805».chebProfile`. -/
theorem chebProfile_def (N : ℕ) (j : Fin N) :
    chebProfile N j = chebInteraction N j - chebInteractionMax N := rfl

/-- Minimal pairwise separation `d_N = inf_{j ≠ k} |q_j - q_k|` among `N` Chebyshev nodes. -/
noncomputable def chebMinGap (N : ℕ) : ℝ :=
  sInf {d : ℝ | ∃ j k : Fin N, j ≠ k ∧ d = |chebNode N j - chebNode N k|}

/-- Definitional formula for `Papers.«arxiv-2610.15805».chebMinGap`. -/
theorem chebMinGap_def (N : ℕ) :
    chebMinGap N = sInf {d : ℝ | ∃ j k : Fin N, j ≠ k ∧ d = |chebNode N j - chebNode N k|} := rfl

private lemma chebGapSet_eq_image (N : ℕ) :
    {d : ℝ | ∃ j k : Fin N, j ≠ k ∧ d = |chebNode N j - chebNode N k|} =
      ((Finset.offDiag (Finset.univ : Finset (Fin N))).image
        (fun p : Fin N × Fin N ↦ |chebNode N p.1 - chebNode N p.2|) : Set ℝ) := by
  ext d
  simp only [Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_image, Finset.mem_offDiag,
    Finset.mem_univ, true_and, Prod.exists]
  constructor
  · rintro ⟨j, k, hjk, rfl⟩
    exact ⟨j, k, hjk, rfl⟩
  · rintro ⟨j, k, hjk, rfl⟩
    exact ⟨j, k, hjk, rfl⟩

/-- For `2 ≤ N`, the minimal separation `chebMinGap N` is strictly positive. -/
theorem chebMinGap_pos {N : ℕ} (hN : 2 ≤ N) : 0 < chebMinGap N := by
  rw [chebMinGap_def, chebGapSet_eq_image]
  set T : Finset ℝ :=
    (Finset.offDiag (Finset.univ : Finset (Fin N))).image
      (fun p : Fin N × Fin N ↦ |chebNode N p.1 - chebNode N p.2|)
  have hTne : T.Nonempty := by
    refine ⟨|chebNode N ⟨0, by omega⟩ - chebNode N ⟨1, by omega⟩|,
      Finset.mem_image.mpr ⟨(⟨0, by omega⟩, ⟨1, by omega⟩), ?_, rfl⟩⟩
    rw [Finset.mem_offDiag]
    refine ⟨Finset.mem_univ _, Finset.mem_univ _, ?_⟩
    intro h
    have := congrArg Fin.val h
    simp at this
  have hmin_le : T.min' hTne ≤ sInf (T : Set ℝ) := by
    refine le_csInf (Finset.coe_nonempty.mpr hTne) fun d hd ↦ ?_
    exact Finset.min'_le T d (Finset.mem_coe.mp hd)
  rcases Finset.mem_image.mp (Finset.min'_mem T hTne) with ⟨⟨j, k⟩, hjk, hmin_eq⟩
  rw [Finset.mem_offDiag] at hjk
  have hpos : 0 < T.min' hTne := by
    rw [← hmin_eq]
    exact abs_pos.mpr (sub_ne_zero.mpr ((chebNode_inj (by omega)).ne hjk.2.2))
  exact lt_of_lt_of_le hpos hmin_le

/-- Every distinct pair `j ≠ k` satisfies `chebMinGap N ≤ |chebNode N j - chebNode N k|`. -/
theorem chebMinGap_le {N : ℕ} {j k : Fin N} (hjk : j ≠ k) :
    chebMinGap N ≤ |chebNode N j - chebNode N k| := by
  rw [chebMinGap_def]
  refine csInf_le ⟨0, ?_⟩ ⟨j, k, hjk, rfl⟩
  rintro d ⟨a, b, _, rfl⟩
  exact abs_nonneg _

end AnglesAndNodes

section Moments

/-- The sum of all `N` Chebyshev nodes vanishes for `1 ≤ N`. -/
theorem sum_chebNode_eq_zero {N : ℕ} (hN : 1 ≤ N) :
    ∑ j : Fin N, chebNode N j = 0 := by
  have hsum : ∑ j : Fin N, chebNode N j = -∑ j : Fin N, chebNode N j := by
    calc
      ∑ j : Fin N, chebNode N j
          = ∑ j : Fin N, chebNode N j.rev :=
        (Equiv.sum_comp Fin.revPerm (fun j ↦ chebNode N j)).symm
      _ = ∑ j : Fin N, -chebNode N j := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [chebNode_def, chebAngle_rev hN j, Real.cos_pi_sub, ← chebNode_def]
      _ = -∑ j : Fin N, chebNode N j := by rw [Finset.sum_neg_distrib]
  linarith

/-- The sum of cubes of all `N` Chebyshev nodes vanishes for `1 ≤ N`. -/
theorem sum_chebNode_pow_three_eq_zero {N : ℕ} (hN : 1 ≤ N) :
    ∑ j : Fin N, chebNode N j ^ 3 = 0 := by
  have hsum : ∑ j : Fin N, chebNode N j ^ 3 = -∑ j : Fin N, chebNode N j ^ 3 := by
    calc
      ∑ j : Fin N, chebNode N j ^ 3
          = ∑ j : Fin N, chebNode N j.rev ^ 3 :=
        (Equiv.sum_comp Fin.revPerm (fun j ↦ chebNode N j ^ 3)).symm
      _ = ∑ j : Fin N, -(chebNode N j ^ 3) := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [chebNode_def, chebAngle_rev hN j, Real.cos_pi_sub, ← chebNode_def]
        ring
      _ = -∑ j : Fin N, chebNode N j ^ 3 := by rw [Finset.sum_neg_distrib]
  linarith

private lemma sum_cos_two_mul_chebAngle_eq_zero {N : ℕ} (hN : 2 ≤ N) :
    ∑ j : Fin N, Real.cos (2 * chebAngle N j) = 0 := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hδ_pos : 0 < Real.pi / N := div_pos Real.pi_pos hNpos
  have hδ_lt_pi : Real.pi / N < Real.pi := div_lt_self Real.pi_pos (by exact_mod_cast hN)
  have hsin_ne : Real.sin (Real.pi / N) ≠ 0 :=
    (Real.sin_pos_of_pos_of_lt_pi hδ_pos hδ_lt_pi).ne'
  have htele : ∀ j : Fin N,
      2 * Real.cos (2 * chebAngle N j) * Real.sin (Real.pi / N) =
        Real.sin (2 * ((j : ℝ) + 1) * Real.pi / N) - Real.sin (2 * (j : ℝ) * Real.pi / N) := by
    intro j
    have ha : 2 * chebAngle N j + Real.pi / N = 2 * ((j : ℝ) + 1) * Real.pi / N := by
      rw [chebAngle_def]
      field_simp [hNpos.ne']
      ring
    have hb : 2 * chebAngle N j - Real.pi / N = 2 * (j : ℝ) * Real.pi / N := by
      rw [chebAngle_def]
      field_simp [hNpos.ne']
      ring
    rw [← ha, ← hb, Real.sin_add, Real.sin_sub]
    ring
  have hmul : (∑ j : Fin N, Real.cos (2 * chebAngle N j)) * (2 * Real.sin (Real.pi / N)) = 0 := by
    calc
      (∑ j : Fin N, Real.cos (2 * chebAngle N j)) * (2 * Real.sin (Real.pi / N))
          = ∑ j : Fin N, 2 * Real.cos (2 * chebAngle N j) * Real.sin (Real.pi / N) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ ↦ by ring
      _ = ∑ j : Fin N,
          (Real.sin (2 * ((j : ℝ) + 1) * Real.pi / N) - Real.sin (2 * (j : ℝ) * Real.pi / N)) :=
        Finset.sum_congr rfl fun j _ ↦ htele j
      _ = ∑ j ∈ Finset.range N,
          (Real.sin (2 * ((j : ℝ) + 1) * Real.pi / N) - Real.sin (2 * (j : ℝ) * Real.pi / N)) := by
        exact Fin.sum_univ_eq_sum_range
          (fun k : ℕ ↦ Real.sin (2 * ((k : ℝ) + 1) * Real.pi / N) -
            Real.sin (2 * (k : ℝ) * Real.pi / N)) N
      _ = Real.sin (2 * (N : ℝ) * Real.pi / N) - Real.sin (2 * (0 : ℝ) * Real.pi / N) := by
        simpa using Finset.sum_range_sub (fun k : ℕ ↦ Real.sin (2 * (k : ℝ) * Real.pi / N)) N
      _ = 0 := by
        rw [show 2 * (N : ℝ) * Real.pi / N = 2 * Real.pi by field_simp [hNpos.ne'],
          show 2 * (0 : ℝ) * Real.pi / N = 0 by ring, Real.sin_two_pi, Real.sin_zero, sub_self]
  exact (mul_eq_zero.mp hmul).resolve_right (mul_ne_zero two_ne_zero hsin_ne)

/-- For `2 ≤ N`, the sum of squares of the `N` Chebyshev nodes equals `N / 2`. -/
theorem sum_chebNode_sq {N : ℕ} (hN : 2 ≤ N) :
    ∑ j : Fin N, chebNode N j ^ 2 = (N : ℝ) / 2 := by
  have hsq : ∀ j : Fin N, chebNode N j ^ 2 = (1 + Real.cos (2 * chebAngle N j)) / 2 := fun j ↦ by
    rw [chebNode_def, Real.cos_sq]
    ring
  calc
    ∑ j : Fin N, chebNode N j ^ 2
        = ∑ j : Fin N, (1 / 2 + Real.cos (2 * chebAngle N j) * (1 / 2 : ℝ)) := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [hsq j]
      ring
    _ = ∑ _j : Fin N, (1 / 2 : ℝ) + (∑ j : Fin N, Real.cos (2 * chebAngle N j)) * (1 / 2 : ℝ) := by
      rw [Finset.sum_add_distrib, ← Finset.sum_mul]
    _ = (N : ℝ) / 2 := by
      rw [sum_cos_two_mul_chebAngle_eq_zero hN, zero_mul, add_zero, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring

/-- For `2 ≤ N`, the mean square of the `N` Chebyshev nodes equals `1 / 2`. -/
theorem inv_mul_sum_chebNode_sq {N : ℕ} (hN : 2 ≤ N) :
    (N : ℝ)⁻¹ * ∑ j : Fin N, chebNode N j ^ 2 = 1 / 2 := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  rw [sum_chebNode_sq hN]
  field_simp [hNpos.ne']

end Moments

section PolynomialAndDerivatives

/-- For `1 ≤ N`, `T_N(X)` factors as `2 ^ (N - 1) * ∏ j : Fin N, (X - C (chebNode N j))`. -/
theorem chebyshevT_eq_prod {N : ℕ} (hN : 1 ≤ N) :
    Polynomial.Chebyshev.T ℝ N =
      Polynomial.C ((2 : ℝ) ^ (N - 1)) *
        ∏ j : Fin N, (Polynomial.X - Polynomial.C (chebNode N j)) := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have himage :
      (Finset.univ : Finset (Fin N)).image (chebNode N) =
        (Finset.range N).image (fun k : ℕ ↦ Real.cos ((2 * k + 1) * Real.pi / (2 * N))) := by
    ext x
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_range]
    constructor
    · rintro ⟨j, rfl⟩
      refine ⟨j.1, j.isLt, ?_⟩
      rw [chebNode_def, chebAngle_def]
    · rintro ⟨k, hk, rfl⟩
      refine ⟨⟨k, hk⟩, ?_⟩
      rw [chebNode_def, chebAngle_def]
  have hroots :
      (Polynomial.Chebyshev.T ℝ N).roots =
        ((Finset.univ : Finset (Fin N)).image (chebNode N)).val := by
    rw [himage, show (N : ℤ) = N from rfl]
    exact Polynomial.Chebyshev.roots_T_real N
  have hcard :
      Multiset.card (Polynomial.Chebyshev.T ℝ N).roots =
        (Polynomial.Chebyshev.T ℝ N).natDegree := by
    rw [hroots, Finset.card_val, Finset.card_image_of_injective _ (chebNode_inj hN),
      Finset.card_univ, Fintype.card_fin, Polynomial.Chebyshev.natDegree_T, Int.natAbs_natCast]
  have hfac := Polynomial.C_leadingCoeff_mul_prod_multiset_X_sub_C hcard
  rw [Polynomial.Chebyshev.leadingCoeff_T, Int.natAbs_natCast] at hfac
  have hmap :
      ((Polynomial.Chebyshev.T ℝ N).roots.map fun a ↦ Polynomial.X - Polynomial.C a).prod =
        ∏ j : Fin N, (Polynomial.X - Polynomial.C (chebNode N j)) := by
    rw [hroots]
    change (Finset.image (chebNode N) Finset.univ).prod (fun a ↦ Polynomial.X - Polynomial.C a) = _
    exact Finset.prod_image fun a _ b _ hab ↦ chebNode_inj hN hab
  rw [← hfac, hmap]

private lemma derivative_chebyshevT_chebNode_mul_sin {N : ℕ} (hN : 1 ≤ N) (j : Fin N) :
    (Polynomial.derivative (Polynomial.Chebyshev.T ℝ N)).eval (chebNode N j) *
        Real.sin (chebAngle N j) =
      (-1 : ℝ) ^ (j : ℕ) * (N : ℝ) := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  rw [Polynomial.Chebyshev.T_derivative_eq_U, Polynomial.eval_mul, Polynomial.eval_intCast,
    Int.cast_natCast, chebNode_def]
  have hU := Polynomial.Chebyshev.U_real_cos (chebAngle N j) ((N : ℤ) - 1)
  have harg : ((((N : ℤ) - 1 : ℤ) : ℝ) + 1) * chebAngle N j =
      (j : ℝ) * Real.pi + Real.pi / 2 := by
    push_cast
    rw [chebAngle_def]
    field_simp [hNpos.ne']
    ring
  rw [harg, Real.sin_add_pi_div_two, Real.cos_nat_mul_pi] at hU
  linear_combination (N : ℝ) * hU

/-- For `1 ≤ N`, `|T_N'(q_j)| = N / sin θ_j` at every Chebyshev node `q_j`. -/
theorem eval_derivative_chebyshevT_chebNode {N : ℕ} (hN : 1 ≤ N) (j : Fin N) :
    |(Polynomial.derivative (Polynomial.Chebyshev.T ℝ N)).eval (chebNode N j)| =
      (N : ℝ) / Real.sin (chebAngle N j) := by
  have hsin_pos : 0 < Real.sin (chebAngle N j) := sin_chebAngle_pos hN j
  have hid := congrArg abs (derivative_chebyshevT_chebNode_mul_sin hN j)
  rw [abs_mul, abs_of_pos hsin_pos, abs_mul, abs_neg_one_pow, one_mul,
    abs_of_nonneg (Nat.cast_nonneg N : (0 : ℝ) ≤ N)] at hid
  exact (eq_div_iff hsin_pos.ne').mpr hid

/-- Product of pairwise node distances `∏_{k ≠ j} |q_j - q_k| = N / (2 ^ (N - 1) * sin θ_j)`. -/
theorem prod_abs_chebNode_sub {N : ℕ} (hN : 1 ≤ N) (j : Fin N) :
    ∏ k ∈ Finset.univ.erase j, |chebNode N j - chebNode N k| =
      (N : ℝ) / ((2 : ℝ) ^ (N - 1) * Real.sin (chebAngle N j)) := by
  have hsin_pos : 0 < Real.sin (chebAngle N j) := sin_chebAngle_pos hN j
  have hT := chebyshevT_eq_prod hN
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)] at hT
  set Q : ℝ[X] :=
    Polynomial.C ((2 : ℝ) ^ (N - 1)) *
      ∏ k ∈ Finset.univ.erase j, (Polynomial.X - Polynomial.C (chebNode N k))
  have hTQ : Polynomial.Chebyshev.T ℝ N = (Polynomial.X - Polynomial.C (chebNode N j)) * Q := by
    rw [hT]
    dsimp only [Q]
    ring
  have hdT :
      Polynomial.derivative (Polynomial.Chebyshev.T ℝ N) =
        Q + (Polynomial.X - Polynomial.C (chebNode N j)) * Polynomial.derivative Q := by
    rw [hTQ, Polynomial.derivative_mul, Polynomial.derivative_sub, Polynomial.derivative_X,
      Polynomial.derivative_C, sub_zero, one_mul]
  have heval :
      (Polynomial.derivative (Polynomial.Chebyshev.T ℝ N)).eval (chebNode N j) =
        (2 : ℝ) ^ (N - 1) * ∏ k ∈ Finset.univ.erase j, (chebNode N j - chebNode N k) := by
    have hzero :
        ((Polynomial.X - Polynomial.C (chebNode N j)) * Polynomial.derivative Q).eval
          (chebNode N j) = 0 := by simp
    rw [hdT, Polynomial.eval_add, hzero, add_zero]
    simp only [Q, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod,
      Polynomial.eval_sub, Polynomial.eval_X]
  have habs := congrArg abs heval
  rw [eval_derivative_chebyshevT_chebNode hN j, abs_mul, abs_of_pos (by positivity),
    Finset.abs_prod] at habs
  have h2_ne : (2 : ℝ) ^ (N - 1) ≠ 0 := by positivity
  rw [eq_div_iff (mul_ne_zero h2_ne hsin_pos.ne')]
  calc
    (∏ k ∈ Finset.univ.erase j, |chebNode N j - chebNode N k|) *
        ((2 : ℝ) ^ (N - 1) * Real.sin (chebAngle N j))
        = ((2 : ℝ) ^ (N - 1) * ∏ k ∈ Finset.univ.erase j, |chebNode N j - chebNode N k|) *
          Real.sin (chebAngle N j) := by ring
    _ = ((N : ℝ) / Real.sin (chebAngle N j)) * Real.sin (chebAngle N j) := by rw [← habs]
    _ = (N : ℝ) := div_mul_cancel₀ _ hsin_pos.ne'

end PolynomialAndDerivatives

section LemmaCheb

/-- Closed-form logarithmic interaction `b_j = log N - (N - 1) * log 2 - log (sin θ_j)`. -/
theorem chebInteraction_eq {N : ℕ} (hN : 2 ≤ N) (j : Fin N) :
    chebInteraction N j =
      Real.log N - ((N : ℝ) - 1) * Real.log 2 - Real.log (Real.sin (chebAngle N j)) := by
  have hN1 : 1 ≤ N := by omega
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN1
  have hsin_pos : 0 < Real.sin (chebAngle N j) := sin_chebAngle_pos hN1 j
  rw [chebInteraction_def, ← Real.log_prod (fun k hk ↦ by
    rw [Finset.mem_erase] at hk
    exact abs_ne_zero.mpr (sub_ne_zero.mpr ((chebNode_inj hN1).ne hk.1.symm))),
    prod_abs_chebNode_sub hN1 j,
    Real.log_div hNpos.ne' (mul_ne_zero (by positivity) hsin_pos.ne'),
    Real.log_mul (by positivity) hsin_pos.ne', Real.log_pow]
  have hNsub : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by
    rw [Nat.cast_sub hN1, Nat.cast_one]
  rw [hNsub]
  ring

/-- For `2 ≤ N`, `chebInteractionMax N` equals the supremum of `chebInteraction N` over `Fin N`. -/
theorem chebInteractionMax_eq_sup {N : ℕ} (hN : 2 ≤ N) :
    chebInteractionMax N =
      (Finset.univ : Finset (Fin N)).sup'
        (Finset.univ_nonempty_iff.mpr ⟨⟨0, by omega⟩⟩) (chebInteraction N) := by
  have h0 : 0 < N := by omega
  rw [chebInteractionMax_def]
  split_ifs
  refine le_antisymm ?_ ?_
  · rw [Finset.le_sup'_iff]
    exact ⟨⟨0, h0⟩, Finset.mem_univ _, le_rfl⟩
  · refine Finset.sup'_le _ _ fun j _ ↦ ?_
    rw [chebInteraction_eq hN j, chebInteraction_eq hN ⟨0, h0⟩]
    have hsin0 : 0 < Real.sin (chebAngle N ⟨0, h0⟩) := sin_chebAngle_pos (by omega) ⟨0, h0⟩
    have hlog : Real.log (Real.sin (chebAngle N ⟨0, h0⟩)) ≤ Real.log (Real.sin (chebAngle N j)) :=
      Real.log_le_log hsin0 (sin_chebAngle_zero_le (by omega) j)
    linarith

/-- Closed-form relative interaction profile `β_j = log (sin θ_0 / sin θ_j)` for `2 ≤ N`. -/
theorem chebProfile_eq {N : ℕ} (hN : 2 ≤ N) (j : Fin N) :
    chebProfile N j =
      Real.log (Real.sin (chebAngle N ⟨0, by omega⟩) / Real.sin (chebAngle N j)) := by
  have h0 : 0 < N := by omega
  have hsin0 : 0 < Real.sin (chebAngle N ⟨0, h0⟩) := sin_chebAngle_pos (by omega) ⟨0, h0⟩
  have hsinj : 0 < Real.sin (chebAngle N j) := sin_chebAngle_pos (by omega) j
  rw [chebProfile_def, chebInteractionMax_def]
  split_ifs
  rw [chebInteraction_eq hN j, chebInteraction_eq hN ⟨0, h0⟩, Real.log_div hsin0.ne' hsinj.ne']
  ring

/-- For `2 ≤ N`, the relative interaction profile satisfies `chebProfile N j ≤ 0`. -/
theorem chebProfile_le_zero {N : ℕ} (hN : 2 ≤ N) (j : Fin N) :
    chebProfile N j ≤ 0 := by
  rw [chebProfile_def, chebInteractionMax_eq_sup hN, sub_nonpos, Finset.le_sup'_iff]
  exact ⟨j, Finset.mem_univ j, le_rfl⟩

private lemma iterate_derivative_X_sub_C_mul (a : ℝ) (q : ℝ[X]) :
    ∀ k : ℕ, Polynomial.derivative^[k + 1] ((Polynomial.X - Polynomial.C a) * q) =
      ((k : ℝ[X]) + 1) * Polynomial.derivative^[k] q +
        (Polynomial.X - Polynomial.C a) * Polynomial.derivative^[k + 1] q
  | 0 => by
    simp only [Function.iterate_zero, id_eq, Function.iterate_one, Nat.cast_zero, zero_add,
      one_mul, Polynomial.derivative_mul, Polynomial.derivative_sub, Polynomial.derivative_X,
      Polynomial.derivative_C, sub_zero]
  | k + 1 => by
    have ih := iterate_derivative_X_sub_C_mul a q k
    rw [Function.iterate_succ_apply', ih, Polynomial.derivative_add, Polynomial.derivative_mul,
      Polynomial.derivative_mul, Polynomial.derivative_add, Polynomial.derivative_natCast,
      Polynomial.derivative_one, add_zero, zero_mul, zero_add, Polynomial.derivative_sub,
      Polynomial.derivative_X, Polynomial.derivative_C, sub_zero, one_mul,
      ← Function.iterate_succ_apply' Polynomial.derivative,
      ← Function.iterate_succ_apply' Polynomial.derivative]
    push_cast
    ring

private lemma eval_iterate_derivative_X_sub_C_mul (a : ℝ) (q : ℝ[X]) (k : ℕ) :
    (Polynomial.derivative^[k + 1] ((Polynomial.X - Polynomial.C a) * q)).eval a =
      ((k : ℝ) + 1) * (Polynomial.derivative^[k] q).eval a := by
  rw [iterate_derivative_X_sub_C_mul, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_add,
    Polynomial.eval_natCast, Polynomial.eval_one, Polynomial.eval_mul, Polynomial.eval_sub,
    Polynomial.eval_X, Polynomial.eval_C, sub_self, zero_mul, add_zero]

private lemma sum_sum_erase_eq {ι : Type*} [DecidableEq ι] (s : Finset ι) (f : ι → ℝ) :
    ∑ k ∈ s, ∑ ℓ ∈ s.erase k, f k * f ℓ = (∑ k ∈ s, f k) ^ 2 - ∑ k ∈ s, f k ^ 2 := by
  have hsq : (∑ k ∈ s, f k) ^ 2 =
      ∑ k ∈ s, f k ^ 2 + ∑ k ∈ s, ∑ ℓ ∈ s.erase k, f k * f ℓ := by
    calc
      (∑ k ∈ s, f k) ^ 2 = ∑ k ∈ s, f k * ∑ ℓ ∈ s, f ℓ := by
        rw [sq, Finset.sum_mul]
      _ = ∑ k ∈ s, ∑ ℓ ∈ s, f k * f ℓ := by
        refine Finset.sum_congr rfl fun k _ ↦ Finset.mul_sum s f (f k)
      _ = ∑ k ∈ s, (f k * f k + ∑ ℓ ∈ s.erase k, f k * f ℓ) := by
        refine Finset.sum_congr rfl fun k hk ↦ (Finset.add_sum_erase s (fun ℓ ↦ f k * f ℓ) hk).symm
      _ = ∑ k ∈ s, f k ^ 2 + ∑ k ∈ s, ∑ ℓ ∈ s.erase k, f k * f ℓ := by
        rw [Finset.sum_add_distrib]
        refine congrArg (· + _) (Finset.sum_congr rfl fun k _ ↦ (sq (f k)).symm)
  linarith

private lemma prod_sub_cheb_derivatives {N : ℕ} (hN : 1 ≤ N) (j : Fin N) :
    let t := Finset.univ.erase j
    let a := chebNode N j
    let Q : ℝ[X] := Polynomial.C ((2 : ℝ) ^ (N - 1)) *
      ∏ k ∈ t, (Polynomial.X - Polynomial.C (chebNode N k))
    Q.eval a ≠ 0 ∧
      (Polynomial.derivative Q).eval a = Q.eval a * ∑ k ∈ t, (a - chebNode N k)⁻¹ ∧
      (Polynomial.derivative^[2] Q).eval a =
        Q.eval a * ((∑ k ∈ t, (a - chebNode N k)⁻¹) ^ 2 - ∑ k ∈ t, (a - chebNode N k)⁻¹ ^ 2) := by
  intro t a Q
  set R : ℝ[X] := ∏ k ∈ t, (Polynomial.X - Polynomial.C (chebNode N k))
  have hne : ∀ k ∈ t, a - chebNode N k ≠ 0 := fun k hk ↦ by
    rw [Finset.mem_erase] at hk
    exact sub_ne_zero.mpr ((chebNode_inj hN).ne hk.1.symm)
  have hRa : R.eval a = ∏ k ∈ t, (a - chebNode N k) := by
    simp [R, Polynomial.eval_prod]
  have hRa_ne : R.eval a ≠ 0 := by
    rw [hRa]
    exact Finset.prod_ne_zero_iff.mpr hne
  have hQa : Q.eval a = (2 : ℝ) ^ (N - 1) * R.eval a := by
    simp [Q, R]
  have hQa_ne : Q.eval a ≠ 0 := by
    rw [hQa]
    exact mul_ne_zero (by positivity) hRa_ne
  have hdR_poly :
      Polynomial.derivative R =
        ∑ k ∈ t, ∏ m ∈ t.erase k, (Polynomial.X - Polynomial.C (chebNode N m)) := by
    dsimp only [R]
    rw [Polynomial.derivative_prod_finset]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Polynomial.derivative_sub, Polynomial.derivative_X, Polynomial.derivative_C, sub_zero,
      mul_one]
  have hprod_erase :
      ∀ k ∈ t, ∏ m ∈ t.erase k, (a - chebNode N m) = R.eval a * (a - chebNode N k)⁻¹ := by
    intro k hk
    have hmul : (a - chebNode N k) * ∏ m ∈ t.erase k, (a - chebNode N m) = R.eval a := by
      rw [hRa]
      exact Finset.mul_prod_erase t (fun m ↦ a - chebNode N m) hk
    exact (eq_mul_inv_iff_mul_eq₀ (hne k hk)).mpr (by linarith)
  have hdRa : (Polynomial.derivative R).eval a = R.eval a * ∑ k ∈ t, (a - chebNode N k)⁻¹ := by
    rw [hdR_poly, Polynomial.eval_finsetSum]
    calc
      ∑ k ∈ t, (∏ m ∈ t.erase k, (Polynomial.X - Polynomial.C (chebNode N m))).eval a
          = ∑ k ∈ t, ∏ m ∈ t.erase k, (a - chebNode N m) := by
        refine Finset.sum_congr rfl fun k _ ↦ by simp [Polynomial.eval_prod]
      _ = ∑ k ∈ t, R.eval a * (a - chebNode N k)⁻¹ :=
        Finset.sum_congr rfl hprod_erase
      _ = R.eval a * ∑ k ∈ t, (a - chebNode N k)⁻¹ := (Finset.mul_sum _ _ _).symm
  have hdQa : (Polynomial.derivative Q).eval a = Q.eval a * ∑ k ∈ t, (a - chebNode N k)⁻¹ := by
    have hdQ_poly :
        Polynomial.derivative Q = Polynomial.C ((2 : ℝ) ^ (N - 1)) * Polynomial.derivative R := by
      simp [Q, R]
    rw [hdQ_poly, Polynomial.eval_mul, Polynomial.eval_C, hdRa, hQa, mul_assoc]
  have hd2R_poly :
      Polynomial.derivative^[2] R =
        ∑ k ∈ t, ∑ ℓ ∈ t.erase k,
          ∏ m ∈ (t.erase k).erase ℓ, (Polynomial.X - Polynomial.C (chebNode N m)) := by
    rw [Function.iterate_succ_apply', Function.iterate_one, hdR_poly, map_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Polynomial.derivative_prod_finset]
    refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
    rw [Polynomial.derivative_sub, Polynomial.derivative_X, Polynomial.derivative_C, sub_zero,
      mul_one]
  have hprod_erase2 : ∀ k ∈ t, ∀ ℓ ∈ t.erase k,
      ∏ m ∈ (t.erase k).erase ℓ, (a - chebNode N m) =
        R.eval a * ((a - chebNode N k)⁻¹ * (a - chebNode N ℓ)⁻¹) := by
    intro k hk ℓ hℓ
    have hℓ_ne := hne ℓ (Finset.mem_of_mem_erase hℓ)
    have hmul : (a - chebNode N ℓ) * ∏ m ∈ (t.erase k).erase ℓ, (a - chebNode N m) =
        ∏ m ∈ t.erase k, (a - chebNode N m) :=
      Finset.mul_prod_erase (t.erase k) (fun m ↦ a - chebNode N m) hℓ
    rw [hprod_erase k hk] at hmul
    have hmul' : ∏ m ∈ (t.erase k).erase ℓ, (a - chebNode N m) =
        (R.eval a * (a - chebNode N k)⁻¹) * (a - chebNode N ℓ)⁻¹ :=
      (eq_mul_inv_iff_mul_eq₀ hℓ_ne).mpr (by linarith)
    rw [hmul', mul_assoc]
  have hd2Ra : (Polynomial.derivative^[2] R).eval a =
      R.eval a * ((∑ k ∈ t, (a - chebNode N k)⁻¹) ^ 2 - ∑ k ∈ t, (a - chebNode N k)⁻¹ ^ 2) := by
    rw [hd2R_poly, Polynomial.eval_finsetSum]
    calc
      ∑ k ∈ t, (∑ ℓ ∈ t.erase k,
          ∏ m ∈ (t.erase k).erase ℓ, (Polynomial.X - Polynomial.C (chebNode N m))).eval a
          = ∑ k ∈ t, ∑ ℓ ∈ t.erase k, ∏ m ∈ (t.erase k).erase ℓ, (a - chebNode N m) := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [Polynomial.eval_finsetSum]
        refine Finset.sum_congr rfl fun ℓ _ ↦ by simp [Polynomial.eval_prod]
      _ = ∑ k ∈ t, ∑ ℓ ∈ t.erase k,
            R.eval a * ((a - chebNode N k)⁻¹ * (a - chebNode N ℓ)⁻¹) := by
        refine Finset.sum_congr rfl fun k hk ↦
          Finset.sum_congr rfl fun ℓ hℓ ↦ hprod_erase2 k hk ℓ hℓ
      _ = R.eval a * ∑ k ∈ t, ∑ ℓ ∈ t.erase k, (a - chebNode N k)⁻¹ * (a - chebNode N ℓ)⁻¹ := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ (Finset.mul_sum _ _ _).symm
      _ = R.eval a * ((∑ k ∈ t, (a - chebNode N k)⁻¹) ^ 2 - ∑ k ∈ t, (a - chebNode N k)⁻¹ ^ 2) := by
        rw [sum_sum_erase_eq t (fun k ↦ (a - chebNode N k)⁻¹)]
  have hd2Qa : (Polynomial.derivative^[2] Q).eval a =
      Q.eval a * ((∑ k ∈ t, (a - chebNode N k)⁻¹) ^ 2 - ∑ k ∈ t, (a - chebNode N k)⁻¹ ^ 2) := by
    have hd2Q_poly : Polynomial.derivative^[2] Q =
        Polynomial.C ((2 : ℝ) ^ (N - 1)) * Polynomial.derivative^[2] R := by
      simp only [Function.iterate_succ_apply', Function.iterate_zero, id_eq, Q, R,
        Polynomial.derivative_C_mul]
    rw [hd2Q_poly, Polynomial.eval_mul, Polynomial.eval_C, hd2Ra, hQa, mul_assoc]
  exact ⟨hQa_ne, hdQa, hd2Qa⟩

private lemma chebT_factor_derivatives {N : ℕ} (hN : 1 ≤ N) (j : Fin N) :
    let a := chebNode N j
    let Q : ℝ[X] := Polynomial.C ((2 : ℝ) ^ (N - 1)) *
      ∏ k ∈ Finset.univ.erase j, (Polynomial.X - Polynomial.C (chebNode N k))
    (Polynomial.Chebyshev.T ℝ N).eval a = 0 ∧
      (Polynomial.derivative (Polynomial.Chebyshev.T ℝ N)).eval a = Q.eval a ∧
      (Polynomial.derivative^[2] (Polynomial.Chebyshev.T ℝ N)).eval a =
        2 * (Polynomial.derivative Q).eval a ∧
      (Polynomial.derivative^[3] (Polynomial.Chebyshev.T ℝ N)).eval a =
        3 * (Polynomial.derivative^[2] Q).eval a := by
  intro a Q
  have hTQ : Polynomial.Chebyshev.T ℝ N = (Polynomial.X - Polynomial.C a) * Q := by
    rw [chebyshevT_eq_prod hN, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
    dsimp only [Q, a]
    ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hTQ, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
      sub_self, zero_mul]
  · have h := eval_iterate_derivative_X_sub_C_mul a Q 0
    rw [← hTQ] at h
    simpa only [Function.iterate_zero, id_eq, Function.iterate_one, Nat.cast_zero, zero_add,
      one_mul] using h
  · have h := eval_iterate_derivative_X_sub_C_mul a Q 1
    rw [← hTQ] at h
    simpa only [Function.iterate_one, Nat.cast_one, one_add_one_eq_two] using h
  · have h := eval_iterate_derivative_X_sub_C_mul a Q 2
    rw [← hTQ] at h
    simpa only [Nat.cast_ofNat, show (2 : ℝ) + 1 = 3 by norm_num] using h

/-- For `2 ≤ N`, the reciprocal sum `∑_{k ≠ j} (q_j - q_k)⁻¹` equals `q_j / (2 * (1 - q_j^2))`. -/
theorem sum_inv_chebNode_sub {N : ℕ} (hN : 2 ≤ N) (j : Fin N) :
    ∑ k ∈ Finset.univ.erase j, (chebNode N j - chebNode N k)⁻¹ =
      chebNode N j / (2 * (1 - chebNode N j ^ 2)) := by
  have hN1 : 1 ≤ N := by omega
  set a := chebNode N j
  obtain ⟨hT_root, hT1, hT2, _⟩ := chebT_factor_derivatives hN1 j
  obtain ⟨hQa_ne, hdQa, _⟩ := prod_sub_cheb_derivatives hN1 j
  have hode := Polynomial.Chebyshev.one_sub_X_sq_mul_iterate_derivative_T_eval (R := ℝ) (N : ℤ) 0 a
  simp only [zero_add, Function.iterate_zero, id_eq, Function.iterate_one, Nat.cast_zero,
    mul_zero, one_mul, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero] at hode
  have hsin_sq : 0 < 1 - a ^ 2 := by
    rw [show 1 - a ^ 2 = Real.sin (chebAngle N j) ^ 2 from one_sub_chebNode_sq j]
    exact pow_pos (sin_chebAngle_pos hN1 j) 2
  dsimp only [a] at hode
  rw [hT_root, hT1, hT2, hdQa] at hode
  have hcancel : (1 - a ^ 2) * (2 * ∑ k ∈ Finset.univ.erase j, (a - chebNode N k)⁻¹) = a := by
    apply mul_right_cancel₀ hQa_ne
    linear_combination hode
  rw [eq_div_iff (by positivity)]
  linear_combination hcancel

/-- Exact formula for `∑_{k ≠ j} (q_j - q_k)⁻¹ ^ 2` when `2 ≤ N`. -/
theorem sum_inv_chebNode_sub_sq_eq {N : ℕ} (hN : 2 ≤ N) (j : Fin N) :
    ∑ k ∈ Finset.univ.erase j, (chebNode N j - chebNode N k)⁻¹ ^ 2 =
      ((N : ℝ) ^ 2 - 1) / (3 * (1 - chebNode N j ^ 2)) -
        3 * chebNode N j ^ 2 / (4 * (1 - chebNode N j ^ 2) ^ 2) := by
  have hN1 : 1 ≤ N := by omega
  set a := chebNode N j
  set S₁ : ℝ := ∑ k ∈ Finset.univ.erase j, (a - chebNode N k)⁻¹
  set S₂ : ℝ := ∑ k ∈ Finset.univ.erase j, (a - chebNode N k)⁻¹ ^ 2
  obtain ⟨_, hT1, hT2, hT3⟩ := chebT_factor_derivatives hN1 j
  obtain ⟨hQa_ne, hdQa, hd2Qa⟩ := prod_sub_cheb_derivatives hN1 j
  have hode := Polynomial.Chebyshev.one_sub_X_sq_mul_iterate_derivative_T_eval (R := ℝ) (N : ℤ) 1 a
  simp only [Nat.cast_one, Int.cast_natCast, one_pow, Function.iterate_one] at hode
  rw [hT1, hT2, hT3, hdQa, hd2Qa] at hode
  have hcancel : (1 - a ^ 2) * (3 * (S₁ ^ 2 - S₂)) = 3 * a * (2 * S₁) - ((N : ℝ) ^ 2 - 1) := by
    apply mul_right_cancel₀ hQa_ne
    linear_combination hode
  have hS1 : S₁ = a / (2 * (1 - a ^ 2)) := sum_inv_chebNode_sub hN j
  have hsin_sq : 0 < 1 - a ^ 2 := by
    rw [show 1 - a ^ 2 = Real.sin (chebAngle N j) ^ 2 from one_sub_chebNode_sq j]
    exact pow_pos (sin_chebAngle_pos hN1 j) 2
  have hne1 : 1 - a ^ 2 ≠ 0 := hsin_sq.ne'
  rw [hS1] at hcancel
  have hclear : 3 * (1 - a ^ 2) * S₂ =
      ((N : ℝ) ^ 2 - 1) - 9 * a ^ 2 / (4 * (1 - a ^ 2)) := by
    field_simp [hne1] at hcancel ⊢
    linarith
  field_simp [hne1]
  field_simp [hne1] at hclear
  linarith

/-- Uniform quadratic reciprocal bound `∑_{k ≠ j} |q_j - q_k|⁻¹ ^ 2 ≤ C * N^2 / sin^2 θ_j`. -/
theorem sum_inv_chebNode_sub_sq_le :
    ∃ C > 0, ∀ {N : ℕ}, 2 ≤ N → ∀ j : Fin N,
      ∑ k ∈ Finset.univ.erase j, |chebNode N j - chebNode N k|⁻¹ ^ 2 ≤
        C * (N : ℝ) ^ 2 / Real.sin (chebAngle N j) ^ 2 := by
  refine ⟨1 / 3, by norm_num, fun {N} hN j ↦ ?_⟩
  have hsin_pos : 0 < Real.sin (chebAngle N j) := sin_chebAngle_pos (by omega) j
  have hsum_eq :
      ∑ k ∈ Finset.univ.erase j, |chebNode N j - chebNode N k|⁻¹ ^ 2 =
        ∑ k ∈ Finset.univ.erase j, (chebNode N j - chebNode N k)⁻¹ ^ 2 := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [inv_pow, inv_pow, sq_abs]
  rw [hsum_eq, sum_inv_chebNode_sub_sq_eq hN j, one_sub_chebNode_sq j]
  have hdrop : 0 ≤ 3 * chebNode N j ^ 2 / (4 * (Real.sin (chebAngle N j) ^ 2) ^ 2) := by positivity
  have hnum : ((N : ℝ) ^ 2 - 1) / (3 * Real.sin (chebAngle N j) ^ 2) ≤
      (1 / 3 : ℝ) * (N : ℝ) ^ 2 / Real.sin (chebAngle N j) ^ 2 := by
    rw [show (1 / 3 : ℝ) * (N : ℝ) ^ 2 / Real.sin (chebAngle N j) ^ 2 =
      (N : ℝ) ^ 2 / (3 * Real.sin (chebAngle N j) ^ 2) by ring]
    gcongr
    linarith
  linarith

private lemma sin_half_add_ge_half_sin {u v : ℝ} (hu0 : 0 ≤ u) (huπ : u ≤ Real.pi)
    (hv0 : 0 ≤ v) (hvπ : v ≤ Real.pi) :
    (1 / 2 : ℝ) * Real.sin u ≤ Real.sin ((u + v) / 2) := by
  have hsu_nn : 0 ≤ Real.sin (u / 2) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [Real.pi_pos])
  have hcu_nn : 0 ≤ Real.cos (u / 2) :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], by linarith⟩
  have hsv_nn : 0 ≤ Real.sin (v / 2) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [Real.pi_pos])
  have hcv_nn : 0 ≤ Real.cos (v / 2) :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], by linarith⟩
  have hsum_ge : 1 ≤ Real.cos (v / 2) + Real.sin (v / 2) := by
    nlinarith [Real.sin_sq_add_cos_sq (v / 2), Real.cos_le_one (v / 2), Real.sin_le_one (v / 2)]
  set m : ℝ := min (Real.sin (u / 2)) (Real.cos (u / 2))
  have hm_nn : 0 ≤ m := le_min hsu_nn hcu_nn
  have hprod_le_m : Real.sin (u / 2) * Real.cos (u / 2) ≤ m :=
    le_min (mul_le_of_le_one_right hsu_nn (Real.cos_le_one (u / 2)))
      (mul_le_of_le_one_left hcu_nn (Real.sin_le_one (u / 2)))
  have hsin_u : Real.sin u = 2 * Real.sin (u / 2) * Real.cos (u / 2) := by
    simpa [mul_div_cancel₀] using Real.sin_two_mul (u / 2)
  calc
    (1 / 2 : ℝ) * Real.sin u = Real.sin (u / 2) * Real.cos (u / 2) := by rw [hsin_u]; ring
    _ ≤ m := hprod_le_m
    _ ≤ m * (Real.cos (v / 2) + Real.sin (v / 2)) := le_mul_of_one_le_right hm_nn hsum_ge
    _ = m * Real.cos (v / 2) + m * Real.sin (v / 2) := by ring
    _ ≤ Real.sin (u / 2) * Real.cos (v / 2) + Real.cos (u / 2) * Real.sin (v / 2) := by
      gcongr
      · exact min_le_left _ _
      · exact min_le_right _ _
    _ = Real.sin ((u + v) / 2) := by
      rw [show (u + v) / 2 = u / 2 + v / 2 by ring, Real.sin_add]

/-- Uniform node separation lower bound
`|q_j - q_ℓ| ≥ c * max (sin θ_j) (sin θ_ℓ) * (|j - ℓ| / N)`. -/
theorem abs_chebNode_sub_ge :
    ∃ c > 0, ∀ {N : ℕ}, 2 ≤ N → ∀ j ℓ : Fin N,
      c * max (Real.sin (chebAngle N j)) (Real.sin (chebAngle N ℓ)) *
          (|(j : ℝ) - (ℓ : ℝ)| / N) ≤ |chebNode N j - chebNode N ℓ| := by
  refine ⟨1, one_pos, fun {N} hN j ℓ ↦ ?_⟩
  have hN1 : 1 ≤ N := by omega
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN1
  have hj0 : 0 ≤ chebAngle N j := (chebAngle_pos hN1 j).le
  have hjπ : chebAngle N j ≤ Real.pi := (chebAngle_lt_pi hN1 j).le
  have hℓ0 : 0 ≤ chebAngle N ℓ := (chebAngle_pos hN1 ℓ).le
  have hℓπ : chebAngle N ℓ ≤ Real.pi := (chebAngle_lt_pi hN1 ℓ).le
  have hsum_ge : (1 / 2 : ℝ) * max (Real.sin (chebAngle N j)) (Real.sin (chebAngle N ℓ)) ≤
      Real.sin ((chebAngle N j + chebAngle N ℓ) / 2) := by
    rw [mul_max_of_nonneg _ _ (by norm_num)]
    exact max_le (sin_half_add_ge_half_sin hj0 hjπ hℓ0 hℓπ)
      (by rw [add_comm]; exact sin_half_add_ge_half_sin hℓ0 hℓπ hj0 hjπ)
  have hsum_nn : 0 ≤ Real.sin ((chebAngle N j + chebAngle N ℓ) / 2) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  have hdiff_le : |(chebAngle N j - chebAngle N ℓ) / 2| ≤ Real.pi / 2 := by
    have hdiff_eq : (chebAngle N j - chebAngle N ℓ) / 2 =
        ((j : ℝ) - (ℓ : ℝ)) * Real.pi / (2 * N) := by
      rw [chebAngle_def, chebAngle_def]
      field_simp [hNpos.ne']
      ring
    rw [hdiff_eq, abs_div, abs_mul, abs_of_pos Real.pi_pos,
      abs_of_pos (mul_pos two_pos hNpos)]
    have hjl : |(j : ℝ) - (ℓ : ℝ)| ≤ N := by
      have hjN : (j : ℝ) < N := Nat.cast_lt.mpr j.isLt
      have hℓN : (ℓ : ℝ) < N := Nat.cast_lt.mpr ℓ.isLt
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    rw [div_le_div_iff₀ (by positivity) two_pos]
    nlinarith [Real.pi_pos]
  have hdiff_ge : |(j : ℝ) - (ℓ : ℝ)| / N ≤ |Real.sin ((chebAngle N j - chebAngle N ℓ) / 2)| := by
    have hjordan := Real.mul_abs_le_abs_sin hdiff_le
    have hval : 2 / Real.pi * |(chebAngle N j - chebAngle N ℓ) / 2| = |(j : ℝ) - (ℓ : ℝ)| / N := by
      have hdiff_eq : (chebAngle N j - chebAngle N ℓ) / 2 =
          ((j : ℝ) - (ℓ : ℝ)) * Real.pi / (2 * N) := by
        rw [chebAngle_def, chebAngle_def]
        field_simp [hNpos.ne']
        ring
      rw [hdiff_eq, abs_div, abs_mul, abs_of_pos Real.pi_pos,
        abs_of_pos (mul_pos two_pos hNpos)]
      field_simp [Real.pi_ne_zero, hNpos.ne']
    rwa [hval] at hjordan
  have hcos_sub : |chebNode N j - chebNode N ℓ| =
      2 * Real.sin ((chebAngle N j + chebAngle N ℓ) / 2) *
        |Real.sin ((chebAngle N j - chebAngle N ℓ) / 2)| := by
    rw [chebNode_def, chebNode_def, Real.cos_sub_cos, abs_mul, abs_mul, abs_neg, abs_two,
      abs_of_nonneg hsum_nn]
  rw [one_mul, hcos_sub]
  have hmax_nn : 0 ≤ max (Real.sin (chebAngle N j)) (Real.sin (chebAngle N ℓ)) :=
    le_max_of_le_left (sin_chebAngle_pos hN1 j).le
  calc
    max (Real.sin (chebAngle N j)) (Real.sin (chebAngle N ℓ)) * (|(j : ℝ) - (ℓ : ℝ)| / N)
        = (2 * ((1 / 2 : ℝ) * max (Real.sin (chebAngle N j)) (Real.sin (chebAngle N ℓ)))) *
          (|(j : ℝ) - (ℓ : ℝ)| / N) := by ring
    _ ≤ (2 * Real.sin ((chebAngle N j + chebAngle N ℓ) / 2)) *
          |Real.sin ((chebAngle N j - chebAngle N ℓ) / 2)| := by
      gcongr
    _ = 2 * Real.sin ((chebAngle N j + chebAngle N ℓ) / 2) *
          |Real.sin ((chebAngle N j - chebAngle N ℓ) / 2)| := by ring

/-- Comparability of the minimal Chebyshev node gap `chebMinGap N ≃ N^(-2)` for `2 ≤ N`. -/
theorem chebMinGap_comparable :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ ∀ {N : ℕ}, 2 ≤ N →
      c₁ * (N : ℝ) ^ (-2 : ℤ) ≤ chebMinGap N ∧ chebMinGap N ≤ c₂ * (N : ℝ) ^ (-2 : ℤ) := by
  obtain ⟨c, hcpos, hsub⟩ := abs_chebNode_sub_ge
  refine ⟨c, Real.pi ^ 2, hcpos, sq_pos_of_pos Real.pi_pos, fun {N} hN ↦ ⟨?_, ?_⟩⟩
  · have hN1 : 1 ≤ N := by omega
    have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN1
    rw [chebMinGap_def]
    refine le_csInf ?_ ?_
    · refine ⟨|chebNode N ⟨0, by omega⟩ - chebNode N ⟨1, by omega⟩|,
        ⟨0, by omega⟩, ⟨1, by omega⟩, ?_, rfl⟩
      intro h
      have := congrArg Fin.val h
      simp at this
    · rintro d ⟨j, k, hjk, rfl⟩
      have hjk_nat : 1 ≤ |(j : ℝ) - (k : ℝ)| := by
        have hne : (j : ℕ) ≠ (k : ℕ) := fun h ↦ hjk (Fin.ext h)
        rcases lt_or_gt_of_ne hne with hlt | hlt
        · have h1 : (j : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast hlt
          rw [abs_of_neg (by linarith)]
          linarith
        · have h1 : (k : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast hlt
          rw [abs_of_nonneg (by linarith)]
          linarith
      have hsin_ge : (N : ℝ)⁻¹ ≤ max (Real.sin (chebAngle N j)) (Real.sin (chebAngle N k)) :=
        le_max_of_le_left (sin_chebAngle_ge_inv hN1 j)
      have hmax_nn : 0 ≤ max (Real.sin (chebAngle N j)) (Real.sin (chebAngle N k)) :=
        (inv_pos.mpr hNpos).le.trans hsin_ge
      have hprod_ge : c * (N : ℝ) ^ (-2 : ℤ) ≤
          c * max (Real.sin (chebAngle N j)) (Real.sin (chebAngle N k)) *
            (|(j : ℝ) - (k : ℝ)| / N) := by
        rw [show (N : ℝ) ^ (-2 : ℤ) = (N : ℝ)⁻¹ * ((1 : ℝ) / N) by
          rw [zpow_neg, zpow_two, mul_inv, one_div]]
        rw [mul_assoc c]
        gcongr
      exact hprod_ge.trans (hsub hN j k)
  · have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
    let j0 : Fin N := ⟨0, by omega⟩
    let j1 : Fin N := ⟨1, by omega⟩
    have hj01 : j0 ≠ j1 := by
      intro h
      have := congrArg Fin.val h
      simp [j0, j1] at this
    refine (chebMinGap_le hj01).trans ?_
    have hsum : (chebAngle N j0 + chebAngle N j1) / 2 = Real.pi / N := by
      rw [chebAngle_def, chebAngle_def]
      simp only [Nat.cast_zero, Nat.cast_one, mul_zero, zero_add,
        one_mul, mul_one, j0, j1]
      field_simp [hNpos.ne']
      ring
    have hdiff : (chebAngle N j0 - chebAngle N j1) / 2 = -(Real.pi / (2 * N)) := by
      rw [chebAngle_def, chebAngle_def]
      simp only [Nat.cast_zero, Nat.cast_one, mul_zero, zero_add,
        one_mul, mul_one, j0, j1]
      field_simp [hNpos.ne']
      ring
    have hcos_sub : |chebNode N j0 - chebNode N j1| =
        2 * |Real.sin (Real.pi / N)| * |Real.sin (Real.pi / (2 * N))| := by
      rw [chebNode_def, chebNode_def, Real.cos_sub_cos, hsum, hdiff, Real.sin_neg, abs_mul,
        abs_mul, abs_neg, abs_two, abs_neg]
    have hs1 : |Real.sin (Real.pi / N)| ≤ Real.pi / N := by
      rw [abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (by positivity)
        (div_le_self Real.pi_pos.le (by exact_mod_cast (show 1 ≤ N by omega))))]
      exact Real.sin_le (by positivity)
    have hs2 : |Real.sin (Real.pi / (2 * N))| ≤ Real.pi / (2 * N) := by
      rw [abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (by positivity)
        (div_le_self Real.pi_pos.le (by nlinarith [show (2 : ℝ) ≤ N by exact_mod_cast hN])))]
      exact Real.sin_le (by positivity)
    rw [hcos_sub]
    calc
      2 * |Real.sin (Real.pi / N)| * |Real.sin (Real.pi / (2 * N))|
          ≤ 2 * (Real.pi / N) * (Real.pi / (2 * N)) := by gcongr
      _ = Real.pi ^ 2 * (N : ℝ) ^ (-2 : ℤ) := by
        rw [zpow_neg, zpow_two]
        field_simp [hNpos.ne']

/-- Comparability of consecutive Chebyshev node gaps and sines for `2 ≤ N`. -/
theorem chebNode_consec_gap_comparable :
    ∃ c₁ c₂ c₃ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ 0 < c₃ ∧
      ∀ {N : ℕ}, 2 ≤ N → ∀ (j : Fin N) (hj : (j : ℕ) + 1 < N),
        c₁ * Real.sin (chebAngle N j) / N ≤ |chebNode N j - chebNode N ⟨(j : ℕ) + 1, hj⟩| ∧
        c₂ * Real.sin (chebAngle N ⟨(j : ℕ) + 1, hj⟩) ≤ Real.sin (chebAngle N j) ∧
        Real.sin (chebAngle N j) ≤ c₃ * Real.sin (chebAngle N ⟨(j : ℕ) + 1, hj⟩) := by
  obtain ⟨c, hcpos, hsub⟩ := abs_chebNode_sub_ge
  refine ⟨c, 1 / 3, 3, hcpos, by norm_num, by norm_num, fun {N} hN j hj ↦ ?_⟩
  have hN1 : 1 ≤ N := by omega
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN1
  set j' : Fin N := ⟨(j : ℕ) + 1, hj⟩
  have hsin_pi_div_N : Real.sin (Real.pi / N) ≤ 2 * Real.sin (chebAngle N ⟨0, hN1⟩) := by
    have h2 : 2 * chebAngle N ⟨0, hN1⟩ = Real.pi / N := by
      rw [chebAngle_def]
      simp only [Nat.cast_zero, mul_zero, zero_add, one_mul]
      field_simp [hNpos.ne']
    rw [← h2, Real.sin_two_mul]
    have h0_nn : 0 ≤ Real.sin (chebAngle N ⟨0, hN1⟩) := (sin_chebAngle_pos hN1 ⟨0, hN1⟩).le
    calc
      2 * Real.sin (chebAngle N ⟨0, hN1⟩) * Real.cos (chebAngle N ⟨0, hN1⟩)
          ≤ 2 * Real.sin (chebAngle N ⟨0, hN1⟩) * 1 := by
        gcongr
        exact Real.cos_le_one _
      _ = 2 * Real.sin (chebAngle N ⟨0, hN1⟩) := mul_one _
  have hsin_pi_nn : 0 ≤ Real.sin (Real.pi / N) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by positivity)
      (div_le_self Real.pi_pos.le (by exact_mod_cast hN1))
  have hθ_step : chebAngle N j' = chebAngle N j + Real.pi / N := by
    rw [chebAngle_def, chebAngle_def]
    simp only [j', Nat.cast_add, Nat.cast_one]
    field_simp [hNpos.ne']
    ring
  refine ⟨?_, ?_, ?_⟩
  · have hbound := hsub hN j j'
    have hmax : Real.sin (chebAngle N j) ≤
        max (Real.sin (chebAngle N j)) (Real.sin (chebAngle N j')) := le_max_left _ _
    have hdiff : |(j : ℝ) - (j' : ℝ)| = 1 := by
      simp only [j', Nat.cast_add, Nat.cast_one]
      rw [show (j : ℝ) - ((j : ℝ) + 1) = -1 by ring, abs_neg, abs_one]
    rw [hdiff] at hbound
    calc
      c * Real.sin (chebAngle N j) / N
          = c * Real.sin (chebAngle N j) * (1 / N) := by ring
      _ ≤ c * max (Real.sin (chebAngle N j)) (Real.sin (chebAngle N j')) * (1 / N) := by
        gcongr
      _ ≤ |chebNode N j - chebNode N j'| := hbound
  · have hsin_step : Real.sin (chebAngle N j') ≤ 3 * Real.sin (chebAngle N j) := by
      rw [hθ_step, Real.sin_add]
      have h1 : Real.sin (chebAngle N j) * Real.cos (Real.pi / N) ≤ Real.sin (chebAngle N j) :=
        mul_le_of_le_one_right (sin_chebAngle_pos hN1 j).le (Real.cos_le_one _)
      have h2 : Real.cos (chebAngle N j) * Real.sin (Real.pi / N) ≤ Real.sin (Real.pi / N) :=
        mul_le_of_le_one_left hsin_pi_nn (Real.cos_le_one _)
      have h3 : Real.sin (Real.pi / N) ≤ 2 * Real.sin (chebAngle N j) :=
        hsin_pi_div_N.trans (by gcongr; exact sin_chebAngle_zero_le hN1 j)
      linarith
    linarith
  · have hθ_back : chebAngle N j = chebAngle N j' - Real.pi / N := by linarith
    rw [hθ_back, Real.sin_sub]
    have h1 : Real.sin (chebAngle N j') * Real.cos (Real.pi / N) ≤ Real.sin (chebAngle N j') :=
      mul_le_of_le_one_right (sin_chebAngle_pos hN1 j').le (Real.cos_le_one _)
    have h2 : -Real.sin (Real.pi / N) ≤ Real.cos (chebAngle N j') * Real.sin (Real.pi / N) := by
      have := mul_le_mul_of_nonneg_right (Real.neg_one_le_cos (chebAngle N j')) hsin_pi_nn
      linarith
    have h3 : Real.sin (Real.pi / N) ≤ 2 * Real.sin (chebAngle N j') :=
      hsin_pi_div_N.trans (by gcongr; exact sin_chebAngle_zero_le hN1 j')
    linarith

private lemma sum_erase_abs_sub_le {N : ℕ} (j : Fin N) (f : ℝ → ℝ)
    (hf : ∀ x : ℝ, 0 ≤ x → 0 ≤ f x) :
    ∑ ℓ ∈ Finset.univ.erase j, f |(j : ℝ) - (ℓ : ℝ)| ≤ 2 * ∑ k ∈ Finset.Icc 1 N, f (k : ℝ) := by
  let sLo : Finset (Fin N) := (Finset.univ.erase j).filter fun ℓ ↦ ℓ < j
  let sHi : Finset (Fin N) := (Finset.univ.erase j).filter fun ℓ ↦ j < ℓ
  have hunion : Finset.univ.erase j = sLo ∪ sHi := by
    ext ℓ
    simp only [sLo, sHi, Finset.mem_union, Finset.mem_filter, Finset.mem_erase]
    constructor
    · rintro ⟨h1, h2⟩
      rcases lt_or_gt_of_ne h1 with h | h
      · exact Or.inl ⟨⟨h1, h2⟩, h⟩
      · exact Or.inr ⟨⟨h1, h2⟩, h⟩
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
  have hdisj : Disjoint sLo sHi := Finset.disjoint_left.mpr fun ℓ h1 h2 ↦ by
    simp only [sLo, sHi, Finset.mem_filter] at h1 h2
    exact lt_asymm h1.2 h2.2
  have hLo : ∑ ℓ ∈ sLo, f |(j : ℝ) - (ℓ : ℝ)| ≤ ∑ k ∈ Finset.Icc 1 N, f (k : ℝ) := by
    have hinj : Set.InjOn (fun ℓ : Fin N ↦ j.1 - ℓ.1) sLo := fun a ha b hb hab ↦ by
      simp only [sLo, Finset.mem_coe, Finset.mem_filter] at ha hb
      have hlt1 : a.1 < j.1 := ha.2
      have hlt2 : b.1 < j.1 := hb.2
      exact Fin.ext (by dsimp only at hab; omega)
    have hmap : ∑ ℓ ∈ sLo, f |(j : ℝ) - (ℓ : ℝ)| =
        ∑ ℓ ∈ sLo, f ((j.1 - ℓ.1 : ℕ) : ℝ) := by
      refine Finset.sum_congr rfl fun ℓ hℓ ↦ ?_
      simp only [sLo, Finset.mem_filter] at hℓ
      have hle : (ℓ : ℝ) ≤ (j : ℝ) := Nat.cast_le.mpr hℓ.2.le
      rw [abs_of_nonneg (sub_nonneg.mpr hle), Nat.cast_sub hℓ.2.le]
    rw [hmap, ← Finset.sum_image (f := fun k : ℕ ↦ f (k : ℝ)) hinj]
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun k hk ↦ ?_)
      (fun k _ _ ↦ hf (k : ℝ) (Nat.cast_nonneg k))
    rcases Finset.mem_image.mp hk with ⟨ℓ, hℓ, rfl⟩
    simp only [sLo, Finset.mem_filter] at hℓ
    rw [Finset.mem_Icc]
    have hlt : ℓ.1 < j.1 := hℓ.2
    have hjN : j.1 < N := j.isLt
    omega
  have hHi : ∑ ℓ ∈ sHi, f |(j : ℝ) - (ℓ : ℝ)| ≤ ∑ k ∈ Finset.Icc 1 N, f (k : ℝ) := by
    have hinj : Set.InjOn (fun ℓ : Fin N ↦ ℓ.1 - j.1) sHi := fun a ha b hb hab ↦ by
      simp only [sHi, Finset.mem_coe, Finset.mem_filter] at ha hb
      have hlt1 : j.1 < a.1 := ha.2
      have hlt2 : j.1 < b.1 := hb.2
      exact Fin.ext (by dsimp only at hab; omega)
    have hmap : ∑ ℓ ∈ sHi, f |(j : ℝ) - (ℓ : ℝ)| =
        ∑ ℓ ∈ sHi, f ((ℓ.1 - j.1 : ℕ) : ℝ) := by
      refine Finset.sum_congr rfl fun ℓ hℓ ↦ ?_
      simp only [sHi, Finset.mem_filter] at hℓ
      have hle : (j : ℝ) ≤ (ℓ : ℝ) := Nat.cast_le.mpr hℓ.2.le
      rw [abs_of_nonpos (sub_nonpos.mpr hle), neg_sub, Nat.cast_sub hℓ.2.le]
    rw [hmap, ← Finset.sum_image (f := fun k : ℕ ↦ f (k : ℝ)) hinj]
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun k hk ↦ ?_)
      (fun k _ _ ↦ hf (k : ℝ) (Nat.cast_nonneg k))
    rcases Finset.mem_image.mp hk with ⟨ℓ, hℓ, rfl⟩
    simp only [sHi, Finset.mem_filter] at hℓ
    rw [Finset.mem_Icc]
    have hlt : j.1 < ℓ.1 := hℓ.2
    have hℓN : ℓ.1 < N := ℓ.isLt
    omega
  rw [hunion, Finset.sum_union hdisj]
  linarith

private lemma sum_Icc_inv_le_one_add_log :
    ∀ {N : ℕ}, 1 ≤ N → ∑ k ∈ Finset.Icc 1 N, (k : ℝ)⁻¹ ≤ 1 + Real.log N
  | 0, h => by omega
  | 1, _ => by simp
  | n + 2, _ => by
    have ih := sum_Icc_inv_le_one_add_log (N := n + 1) (by omega)
    rw [Finset.sum_Icc_succ_top (by omega)]
    have hn1 : (0 : ℝ) < (n + 1 : ℕ) := by positivity
    have hn2 : (0 : ℝ) < (n + 2 : ℕ) := by positivity
    have hlog_step : ((n + 2 : ℕ) : ℝ)⁻¹ ≤ Real.log (n + 2 : ℕ) - Real.log (n + 1 : ℕ) := by
      have hle := Real.log_le_sub_one_of_pos (div_pos hn1 hn2)
      rw [Real.log_div hn1.ne' hn2.ne'] at hle
      have hdiff : ((n + 1 : ℕ) : ℝ) / ((n + 2 : ℕ) : ℝ) - 1 = -(((n + 2 : ℕ) : ℝ)⁻¹) := by
        push_cast
        field_simp [hn2.ne']
        ring
      linarith
    push_cast at ih hlog_step ⊢
    rw [show (n : ℝ) + 1 + 1 = (n : ℝ) + 2 by ring]
    linarith

/-- Uniform `O((N log N) / sin θ_j)` upper bound on the unweighted reciprocal sum for `2 ≤ N`. -/
theorem sum_inv_abs_chebNode_sub_le :
    ∃ C > 0, ∀ {N : ℕ}, 2 ≤ N → ∀ j : Fin N,
      ∑ ℓ ∈ Finset.univ.erase j, |chebNode N j - chebNode N ℓ|⁻¹ ≤
        C * (N : ℝ) * Real.log N / Real.sin (chebAngle N j) := by
  obtain ⟨c, hcpos, hsub⟩ := abs_chebNode_sub_ge
  refine ⟨6 / c, by positivity, fun {N} hN j ↦ ?_⟩
  have hN1 : 1 ≤ N := by omega
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN1
  have hsin_pos : 0 < Real.sin (chebAngle N j) := sin_chebAngle_pos hN1 j
  have hterm : ∀ ℓ ∈ Finset.univ.erase j,
      |chebNode N j - chebNode N ℓ|⁻¹ ≤
        (N : ℝ) / (c * Real.sin (chebAngle N j)) * |(j : ℝ) - (ℓ : ℝ)|⁻¹ := by
    intro ℓ hℓ
    rw [Finset.mem_erase] at hℓ
    have hjl_pos : 0 < |(j : ℝ) - (ℓ : ℝ)| := abs_pos.mpr (by
      intro h
      have hval : (j : ℝ) = (ℓ : ℝ) := sub_eq_zero.mp h
      exact hℓ.1 (Fin.ext (by exact_mod_cast hval.symm)))
    have hbd := hsub hN j ℓ
    have hmax : Real.sin (chebAngle N j) ≤
        max (Real.sin (chebAngle N j)) (Real.sin (chebAngle N ℓ)) := le_max_left _ _
    have hlow : c * Real.sin (chebAngle N j) * (|(j : ℝ) - (ℓ : ℝ)| / N) ≤
        |chebNode N j - chebNode N ℓ| :=
      (by gcongr : c * Real.sin (chebAngle N j) * (|(j : ℝ) - (ℓ : ℝ)| / N) ≤
        c * max (Real.sin (chebAngle N j)) (Real.sin (chebAngle N ℓ)) *
          (|(j : ℝ) - (ℓ : ℝ)| / N)).trans hbd
    have hlow_pos : 0 < c * Real.sin (chebAngle N j) * (|(j : ℝ) - (ℓ : ℝ)| / N) := by positivity
    calc
      |chebNode N j - chebNode N ℓ|⁻¹
          ≤ (c * Real.sin (chebAngle N j) * (|(j : ℝ) - (ℓ : ℝ)| / N))⁻¹ :=
        inv_anti₀ hlow_pos hlow
      _ = (N : ℝ) / (c * Real.sin (chebAngle N j)) * |(j : ℝ) - (ℓ : ℝ)|⁻¹ := by
        field_simp [hcpos.ne', hsin_pos.ne', hjl_pos.ne', hNpos.ne']
  have hsum_bd :
      ∑ ℓ ∈ Finset.univ.erase j, |chebNode N j - chebNode N ℓ|⁻¹ ≤
        (N : ℝ) / (c * Real.sin (chebAngle N j)) * (2 * (1 + Real.log N)) := by
    calc
      ∑ ℓ ∈ Finset.univ.erase j, |chebNode N j - chebNode N ℓ|⁻¹
          ≤ ∑ ℓ ∈ Finset.univ.erase j,
              ((N : ℝ) / (c * Real.sin (chebAngle N j)) * |(j : ℝ) - (ℓ : ℝ)|⁻¹) :=
        Finset.sum_le_sum hterm
      _ = (N : ℝ) / (c * Real.sin (chebAngle N j)) *
            ∑ ℓ ∈ Finset.univ.erase j, |(j : ℝ) - (ℓ : ℝ)|⁻¹ := (Finset.mul_sum _ _ _).symm
      _ ≤ (N : ℝ) / (c * Real.sin (chebAngle N j)) *
            (2 * ∑ k ∈ Finset.Icc 1 N, (k : ℝ)⁻¹) := by
        gcongr
        exact sum_erase_abs_sub_le j (fun x ↦ x⁻¹) (fun _ hx ↦ inv_nonneg.mpr hx)
      _ ≤ (N : ℝ) / (c * Real.sin (chebAngle N j)) * (2 * (1 + Real.log N)) := by
        gcongr
        exact sum_Icc_inv_le_one_add_log hN1
  have hlog2 : (1 / 2 : ℝ) < Real.log 2 := by
    have hexp : -(1 / 2 : ℝ) + 1 < Real.exp (-(1 / 2 : ℝ)) := Real.add_one_lt_exp (by norm_num)
    rw [Real.exp_neg, show -(1 / 2 : ℝ) + 1 = 1 / 2 by ring] at hexp
    have hexp_pos : 0 < Real.exp (1 / 2) := Real.exp_pos _
    have hlt2 : Real.exp (1 / 2) < 2 := by
      have hmul := mul_lt_mul_of_pos_left hexp hexp_pos
      rw [mul_inv_cancel₀ hexp_pos.ne'] at hmul
      linarith
    simpa [Real.log_exp] using Real.log_lt_log hexp_pos hlt2
  have hlogN : (1 / 2 : ℝ) < Real.log N :=
    hlog2.trans_le (Real.log_le_log (by norm_num) (by exact_mod_cast hN))
  have h1add : 2 * (1 + Real.log N) ≤ 6 * Real.log N := by linarith
  calc
    ∑ ℓ ∈ Finset.univ.erase j, |chebNode N j - chebNode N ℓ|⁻¹
        ≤ (N : ℝ) / (c * Real.sin (chebAngle N j)) * (2 * (1 + Real.log N)) := hsum_bd
    _ ≤ (N : ℝ) / (c * Real.sin (chebAngle N j)) * (6 * Real.log N) := by gcongr
    _ = (6 / c) * (N : ℝ) * Real.log N / Real.sin (chebAngle N j) := by
      field_simp [hcpos.ne', hsin_pos.ne']

end LemmaCheb

section Weighted

private lemma sum_Icc_inv_sq_le :
    ∀ {N : ℕ}, 1 ≤ N → ∑ k ∈ Finset.Icc 1 N, ((k : ℝ) ^ 2)⁻¹ ≤ 2 - (N : ℝ)⁻¹
  | 0, h => by omega
  | 1, _ => by norm_num
  | n + 2, _ => by
    have ih := sum_Icc_inv_sq_le (N := n + 1) (by omega)
    rw [Finset.sum_Icc_succ_top (by omega)]
    have hn1 : (0 : ℝ) < (n + 1 : ℕ) := by positivity
    have hn2 : (0 : ℝ) < (n + 2 : ℕ) := by positivity
    have hstep : (((n + 2 : ℕ) : ℝ) ^ 2)⁻¹ ≤
        ((n + 1 : ℕ) : ℝ)⁻¹ - ((n + 2 : ℕ) : ℝ)⁻¹ := by
      have hmul : ((n + 1 : ℕ) : ℝ) * ((n + 2 : ℕ) : ℝ) ≤ ((n + 2 : ℕ) : ℝ) ^ 2 := by
        push_cast
        nlinarith
      have hinv := inv_anti₀ (mul_pos hn1 hn2) hmul
      have hpart : (((n + 1 : ℕ) : ℝ) * ((n + 2 : ℕ) : ℝ))⁻¹ =
          ((n + 1 : ℕ) : ℝ)⁻¹ - ((n + 2 : ℕ) : ℝ)⁻¹ := by
        push_cast
        field_simp [hn1.ne', hn2.ne']
        ring
      linarith
    push_cast at ih hstep ⊢
    rw [show (n : ℝ) + 1 + 1 = (n : ℝ) + 2 by ring]
    linarith

private lemma sum_Icc_inv_pow_le {m N : ℕ} (hm : 2 ≤ m) (hN : 1 ≤ N) :
    ∑ k ∈ Finset.Icc 1 N, ((k : ℝ) ^ m)⁻¹ ≤ 2 := by
  have hle : ∑ k ∈ Finset.Icc 1 N, ((k : ℝ) ^ m)⁻¹ ≤ ∑ k ∈ Finset.Icc 1 N, ((k : ℝ) ^ 2)⁻¹ := by
    refine Finset.sum_le_sum fun k hk ↦ ?_
    rw [Finset.mem_Icc] at hk
    have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk.1
    exact inv_anti₀ (by positivity) (pow_le_pow_right₀ hk1 hm)
  exact hle.trans
    ((sum_Icc_inv_sq_le hN).trans (by linarith [inv_nonneg.mpr (Nat.cast_nonneg N : (0 : ℝ) ≤ N)]))

/-- Weighted reciprocal-power estimate for Chebyshev nodes: for `m ≥ 2` and `0 ≤ a ≤ m`,
`∑_{ℓ ≠ j} sin^a θ_ℓ / |q_j - q_ℓ|^m ≲_m N^m / sin^(m - a) θ_j`. -/
theorem sum_sin_rpow_div_chebNode_sub_pow_le :
    ∀ {m : ℕ}, 2 ≤ m → ∃ C > 0, ∀ {N : ℕ}, 2 ≤ N → ∀ {a : ℝ}, 0 ≤ a → a ≤ m → ∀ j : Fin N,
      ∑ ℓ ∈ Finset.univ.erase j,
          Real.sin (chebAngle N ℓ) ^ a / |chebNode N j - chebNode N ℓ| ^ m ≤
        C * (N : ℝ) ^ m / Real.sin (chebAngle N j) ^ ((m : ℝ) - a) := by
  intro m hm
  obtain ⟨c, hcpos, hsub⟩ := abs_chebNode_sub_ge
  refine ⟨4 / c ^ m, by positivity, fun {N} hN {a} ha0 ham j ↦ ?_⟩
  have hN1 : 1 ≤ N := by omega
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN1
  have hsinj : 0 < Real.sin (chebAngle N j) := sin_chebAngle_pos hN1 j
  have hterm : ∀ ℓ ∈ Finset.univ.erase j,
      Real.sin (chebAngle N ℓ) ^ a / |chebNode N j - chebNode N ℓ| ^ m ≤
        ((N : ℝ) ^ m / (c ^ m * Real.sin (chebAngle N j) ^ ((m : ℝ) - a))) *
          (|(j : ℝ) - (ℓ : ℝ)| ^ m)⁻¹ := by
    intro ℓ hℓ
    rw [Finset.mem_erase] at hℓ
    have hsinℓ : 0 < Real.sin (chebAngle N ℓ) := sin_chebAngle_pos hN1 ℓ
    have hjl_pos : 0 < |(j : ℝ) - (ℓ : ℝ)| := abs_pos.mpr (by
      intro h
      have hval : (j : ℝ) = (ℓ : ℝ) := sub_eq_zero.mp h
      exact hℓ.1 (Fin.ext (by exact_mod_cast hval.symm)))
    set M : ℝ := max (Real.sin (chebAngle N j)) (Real.sin (chebAngle N ℓ))
    have hM_pos : 0 < M := lt_of_lt_of_le hsinj (le_max_left _ _)
    have hlow : c * M * (|(j : ℝ) - (ℓ : ℝ)| / N) ≤ |chebNode N j - chebNode N ℓ| :=
      hsub hN j ℓ
    have hlow_pos : 0 < c * M * (|(j : ℝ) - (ℓ : ℝ)| / N) := by positivity
    have hpow_ge : (c * M * (|(j : ℝ) - (ℓ : ℝ)| / N)) ^ m ≤ |chebNode N j - chebNode N ℓ| ^ m :=
      pow_le_pow_left₀ hlow_pos.le hlow m
    have hdiv1 : Real.sin (chebAngle N ℓ) ^ a / |chebNode N j - chebNode N ℓ| ^ m ≤
        Real.sin (chebAngle N ℓ) ^ a / (c * M * (|(j : ℝ) - (ℓ : ℝ)| / N)) ^ m :=
      div_le_div_of_nonneg_left (Real.rpow_nonneg hsinℓ.le a) (pow_pos hlow_pos m) hpow_ge
    have hMa : Real.sin (chebAngle N ℓ) ^ a ≤ M ^ a :=
      Real.rpow_le_rpow hsinℓ.le (le_max_right _ _) ha0
    have hMma : Real.sin (chebAngle N j) ^ ((m : ℝ) - a) ≤ M ^ ((m : ℝ) - a) :=
      Real.rpow_le_rpow hsinj.le (le_max_left _ _) (sub_nonneg.mpr ham)
    have hM_split : M ^ m = M ^ a * M ^ ((m : ℝ) - a) := by
      rw [← Real.rpow_natCast M m, ← Real.rpow_add hM_pos, add_sub_cancel]
    have hfrac : Real.sin (chebAngle N ℓ) ^ a / M ^ m ≤
        (Real.sin (chebAngle N j) ^ ((m : ℝ) - a))⁻¹ := by
      rw [hM_split]
      have ha_pos : 0 < M ^ a := Real.rpow_pos_of_pos hM_pos a
      have hma_pos : 0 < M ^ ((m : ℝ) - a) := Real.rpow_pos_of_pos hM_pos _
      have hsma_pos : 0 < Real.sin (chebAngle N j) ^ ((m : ℝ) - a) :=
        Real.rpow_pos_of_pos hsinj _
      calc
        Real.sin (chebAngle N ℓ) ^ a / (M ^ a * M ^ ((m : ℝ) - a))
            ≤ M ^ a / (M ^ a * M ^ ((m : ℝ) - a)) := by gcongr
        _ = (M ^ ((m : ℝ) - a))⁻¹ := by field_simp [ha_pos.ne', hma_pos.ne']
        _ ≤ (Real.sin (chebAngle N j) ^ ((m : ℝ) - a))⁻¹ := inv_anti₀ hsma_pos hMma
    have hrewrite : Real.sin (chebAngle N ℓ) ^ a / (c * M * (|(j : ℝ) - (ℓ : ℝ)| / N)) ^ m =
        (Real.sin (chebAngle N ℓ) ^ a / M ^ m) *
          ((N : ℝ) ^ m / c ^ m * (|(j : ℝ) - (ℓ : ℝ)| ^ m)⁻¹) := by
      rw [mul_pow, mul_pow, div_pow]
      field_simp [hcpos.ne', hM_pos.ne', hjl_pos.ne', hNpos.ne']
    calc
      Real.sin (chebAngle N ℓ) ^ a / |chebNode N j - chebNode N ℓ| ^ m
          ≤ Real.sin (chebAngle N ℓ) ^ a / (c * M * (|(j : ℝ) - (ℓ : ℝ)| / N)) ^ m := hdiv1
      _ = (Real.sin (chebAngle N ℓ) ^ a / M ^ m) *
            ((N : ℝ) ^ m / c ^ m * (|(j : ℝ) - (ℓ : ℝ)| ^ m)⁻¹) := hrewrite
      _ ≤ (Real.sin (chebAngle N j) ^ ((m : ℝ) - a))⁻¹ *
            ((N : ℝ) ^ m / c ^ m * (|(j : ℝ) - (ℓ : ℝ)| ^ m)⁻¹) := by gcongr
      _ = ((N : ℝ) ^ m / (c ^ m * Real.sin (chebAngle N j) ^ ((m : ℝ) - a))) *
            (|(j : ℝ) - (ℓ : ℝ)| ^ m)⁻¹ := by ring
  calc
    ∑ ℓ ∈ Finset.univ.erase j,
        Real.sin (chebAngle N ℓ) ^ a / |chebNode N j - chebNode N ℓ| ^ m
        ≤ ∑ ℓ ∈ Finset.univ.erase j,
            (((N : ℝ) ^ m / (c ^ m * Real.sin (chebAngle N j) ^ ((m : ℝ) - a))) *
              (|(j : ℝ) - (ℓ : ℝ)| ^ m)⁻¹) := Finset.sum_le_sum hterm
    _ = ((N : ℝ) ^ m / (c ^ m * Real.sin (chebAngle N j) ^ ((m : ℝ) - a))) *
          ∑ ℓ ∈ Finset.univ.erase j, (|(j : ℝ) - (ℓ : ℝ)| ^ m)⁻¹ :=
      (Finset.mul_sum _ _ _).symm
    _ ≤ ((N : ℝ) ^ m / (c ^ m * Real.sin (chebAngle N j) ^ ((m : ℝ) - a))) *
          (2 * ∑ k ∈ Finset.Icc 1 N, ((k : ℝ) ^ m)⁻¹) := by
      gcongr
      exact sum_erase_abs_sub_le j (fun x ↦ (x ^ m)⁻¹) (fun _ hx ↦ inv_nonneg.mpr (pow_nonneg hx m))
    _ ≤ ((N : ℝ) ^ m / (c ^ m * Real.sin (chebAngle N j) ^ ((m : ℝ) - a))) * (2 * 2) := by
      gcongr
      exact sum_Icc_inv_pow_le hm hN1
    _ = (4 / c ^ m) * (N : ℝ) ^ m / Real.sin (chebAngle N j) ^ ((m : ℝ) - a) := by
      have hsma_ne : Real.sin (chebAngle N j) ^ ((m : ℝ) - a) ≠ 0 :=
        (Real.rpow_pos_of_pos hsinj _).ne'
      field_simp [hcpos.ne', hsma_ne]
      ring

/-- Bi-Lipschitz variant of `sum_sin_rpow_div_chebNode_sub_pow_le`: replaces node gaps
`|q_j - q_ℓ|` by `|Q q_j - Q q_ℓ|` under a lower Lipschitz bound
`c_L * |q_j - q_ℓ| ≤ |Q q_j - Q q_ℓ|`. -/
theorem sum_sin_rpow_div_bilip_chebNode_sub_pow_le {m : ℕ} (hm : 2 ≤ m) :
    ∃ C > 0, ∀ {N : ℕ}, 2 ≤ N → ∀ {a : ℝ}, 0 ≤ a → a ≤ m →
      ∀ j : Fin N, ∀ {Q : ℝ → ℝ} {c_L : ℝ}, 0 < c_L →
        (∀ ℓ ∈ Finset.univ.erase j,
          c_L * |chebNode N j - chebNode N ℓ| ≤ |Q (chebNode N j) - Q (chebNode N ℓ)|) →
        ∑ ℓ ∈ Finset.univ.erase j,
            Real.sin (chebAngle N ℓ) ^ a / |Q (chebNode N j) - Q (chebNode N ℓ)| ^ m ≤
          (C / c_L ^ m) * (N : ℝ) ^ m / Real.sin (chebAngle N j) ^ ((m : ℝ) - a) := by
  obtain ⟨C, hCpos, hbound⟩ := sum_sin_rpow_div_chebNode_sub_pow_le hm
  refine ⟨C, hCpos, fun {N} hN {a} ha0 ham j {Q} {c_L} hcL hbilip ↦ ?_⟩
  have hN1 : 1 ≤ N := by omega
  have hterm : ∀ ℓ ∈ Finset.univ.erase j,
      Real.sin (chebAngle N ℓ) ^ a / |Q (chebNode N j) - Q (chebNode N ℓ)| ^ m ≤
        c_L ^ (- (m : ℤ)) *
          (Real.sin (chebAngle N ℓ) ^ a / |chebNode N j - chebNode N ℓ| ^ m) := by
    intro ℓ hℓ
    have hℓ' := Finset.mem_erase.mp hℓ
    have hgap_pos : 0 < |chebNode N j - chebNode N ℓ| :=
      abs_pos.mpr (sub_ne_zero.mpr ((chebNode_inj hN1).ne hℓ'.1.symm))
    have hsinℓ : 0 ≤ Real.sin (chebAngle N ℓ) := (sin_chebAngle_pos hN1 ℓ).le
    have hlow : c_L * |chebNode N j - chebNode N ℓ| ≤ |Q (chebNode N j) - Q (chebNode N ℓ)| :=
      hbilip ℓ hℓ
    have hpow : (c_L * |chebNode N j - chebNode N ℓ|) ^ m ≤
        |Q (chebNode N j) - Q (chebNode N ℓ)| ^ m :=
      pow_le_pow_left₀ (by positivity) hlow m
    have hlow_pos : 0 < (c_L * |chebNode N j - chebNode N ℓ|) ^ m := by positivity
    calc
      Real.sin (chebAngle N ℓ) ^ a / |Q (chebNode N j) - Q (chebNode N ℓ)| ^ m
          ≤ Real.sin (chebAngle N ℓ) ^ a / (c_L * |chebNode N j - chebNode N ℓ|) ^ m :=
        div_le_div_of_nonneg_left (Real.rpow_nonneg hsinℓ a) hlow_pos hpow
      _ = c_L ^ (-(m : ℤ)) *
            (Real.sin (chebAngle N ℓ) ^ a / |chebNode N j - chebNode N ℓ| ^ m) := by
        rw [mul_pow, zpow_neg, zpow_natCast]
        field_simp [hcL.ne', hgap_pos.ne']
  calc
    ∑ ℓ ∈ Finset.univ.erase j,
        Real.sin (chebAngle N ℓ) ^ a / |Q (chebNode N j) - Q (chebNode N ℓ)| ^ m
        ≤ ∑ ℓ ∈ Finset.univ.erase j,
            (c_L ^ (-(m : ℤ)) *
              (Real.sin (chebAngle N ℓ) ^ a / |chebNode N j - chebNode N ℓ| ^ m)) :=
      Finset.sum_le_sum hterm
    _ = c_L ^ (-(m : ℤ)) *
          ∑ ℓ ∈ Finset.univ.erase j,
            Real.sin (chebAngle N ℓ) ^ a / |chebNode N j - chebNode N ℓ| ^ m :=
      (Finset.mul_sum _ _ _).symm
    _ ≤ c_L ^ (-(m : ℤ)) * (C * (N : ℝ) ^ m / Real.sin (chebAngle N j) ^ ((m : ℝ) - a)) := by
      gcongr
      exact hbound hN ha0 ham j
    _ = (C / c_L ^ m) * (N : ℝ) ^ m / Real.sin (chebAngle N j) ^ ((m : ℝ) - a) := by
      rw [zpow_neg, zpow_natCast]
      ring

end Weighted

end Papers.arxiv_2610_15805
