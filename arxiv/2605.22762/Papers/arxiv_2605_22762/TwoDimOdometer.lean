module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Supreeti Kamilya, Jarkko Kari, Katariina
   Paturi, "Minimality, transitivity and sensitivity of non-uniform cellular automata",
   arXiv:2605.22762, https://arxiv.org/abs/2605.22762. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2605_22762.Defs
public import Papers.arxiv_2605_22762.Odometer

import Mathlib.Data.Nat.Sqrt

/-!
# A Minimal, Equicontinuous, Non-Sensitive Two-Dimensional NUCA

This module formalizes Section 4 (*A minimal, non-sensitive two-dimensional NUCA*) of
`arXiv:2605.22762` (*Minimality, transitivity and sensitivity of non-uniform cellular automata* by
Supreeti Kamilya, Jarkko Kari, and Katariina Paturi), embedding the one-dimensional three-state
odometer along an explicit nearest-neighbor spiral bijection `spiral : ℕ ≃ Cell 2`:

1. **Two-dimensional lattice cells and nearest-neighbor spiral**:
   `cell2`, `spiralShell`, `spiralFwd`, `spiralInv`, and the equivalence `spiral : ℕ ≃ Cell 2`
   satisfying `spiral 0 = 0` and nearest-neighbor steps
   `spiral (k + 1) - spiral k ∈ {cell2 1 0, cell2 (-1) 0, cell2 0 1, cell2 0 (-1)}`.
2. **Five local rules and the 2D embedded odometer NUCA**:
   `twoDimZeroRule` at `(0, 0)` and the four oriented neighbor rules `twoDimStepRule v` for the
   four cardinal directions `v ∈ {cell2 1 0, cell2 (-1) 0, cell2 0 1, cell2 0 (-1)}`, packaged
   into `twoDimRuleSet` (of cardinality `5`) and
   `twoDimOdometerNUCA : SubsetNUCA (Fin 3) 2 Set.univ`, which is neither uniform nor spatially
   recurrent.
3. **Topological conjugacy and main dynamical properties**:
   homeomorphisms `twoDimFullConfigEquiv : (Cell 2 → Fin 3) ≃ₜ (ℕ → Fin 3)` and
   `twoDimOdometerConfigEquiv : (↥(Set.univ : Set (Cell 2)) → Fin 3) ≃ₜ (ℕ → Fin 3)`
   semiconjugating `twoDimOdometerNUCA.fullMap` and `twoDimOdometerNUCA.globalMap` to
   `odometerSeqMap`, establishing minimality, topological transitivity, cylinder and metric
   equicontinuity, failure of sensitivity, absence of periodic points, and the existential theorem
   `exists_twoDim_NUCA_minimal_not_sensitive`.

## Main declarations

- `Papers.arxiv_2605_22762.cell2`, `Papers.arxiv_2605_22762.spiral`,
  `Papers.arxiv_2605_22762.spiral_zero`, `Papers.arxiv_2605_22762.spiral_step_mem`,
  `Papers.arxiv_2605_22762.spiral_step_prev_mem`.
- `Papers.arxiv_2605_22762.twoDimZeroRule`, `Papers.arxiv_2605_22762.twoDimStepRule`,
  `Papers.arxiv_2605_22762.twoDimRuleSet`, `Papers.arxiv_2605_22762.twoDimRuleSet_ncard`,
  `Papers.arxiv_2605_22762.twoDimOdometerNUCA`,
  `Papers.arxiv_2605_22762.twoDimOdometer_not_isRecurrent`.
- `Papers.arxiv_2605_22762.twoDimFullConfigEquiv`,
  `Papers.arxiv_2605_22762.twoDimOdometerConfigEquiv`,
  `Papers.arxiv_2605_22762.semiconj_twoDimOdometer_fullMap`,
  `Papers.arxiv_2605_22762.semiconj_twoDimOdometer_globalMap`.
- `Papers.arxiv_2605_22762.twoDimOdometer_isMinimalMap_fullMap`,
  `Papers.arxiv_2605_22762.twoDimOdometer_isTopologicallyTransitive_fullMap`,
  `Papers.arxiv_2605_22762.twoDimOdometer_equicontinuous_fullMap`,
  `Papers.arxiv_2605_22762.twoDimOdometer_not_isSensitive_fullMap`,
  `Papers.arxiv_2605_22762.twoDimOdometer_periodicPts_fullMap`,
  `Papers.arxiv_2605_22762.exists_twoDim_NUCA_minimal_not_sensitive`,
  `Papers.arxiv_2605_22762.exists_twoDim_NUCA_minimal_not_sensitive_globalMap`.

## Source correspondence

Corresponds to Section 4 (`A minimal, non-sensitive two-dimensional NUCA`, Theorem at lines
427–456 of `main.tex`) of Supreeti Kamilya, Jarkko Kari, and Katariina Paturi,
*Minimality, transitivity and sensitivity of non-uniform cellular automata*, `arXiv:2605.22762`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2605_22762

open Filter Function Set TopologicalSpace
open scoped Topology

/-! ### 1. Two-dimensional cells and the nearest-neighbor spiral bijection -/

section SpiralBijection

/-- Canonical 2D lattice cell `(x, y) ∈ ℤ²` inside `Cell 2 = Fin 2 → ℤ`. -/
def cell2 (x y : ℤ) : Cell 2 := fun i ↦ if i = 0 then x else y

/-- Definitional unfolding of `cell2`. -/
lemma cell2_def (x y : ℤ) : cell2 x y = fun i ↦ if i = 0 then x else y := rfl

/-- First coordinate of `cell2`. -/
@[simp, grind =]
lemma cell2_apply_zero (x y : ℤ) : cell2 x y 0 = x := rfl

/-- Second coordinate of `cell2`. -/
@[simp, grind =]
lemma cell2_apply_one (x y : ℤ) : cell2 x y 1 = y := rfl

/-- `cell2 0 0` is the origin `0 : Cell 2`. -/
@[simp]
lemma cell2_zero_zero : cell2 0 0 = 0 := by
  ext i
  fin_cases i <;> rfl

/-- Reconstructing any `z : Cell 2` from its two coordinates. -/
@[simp]
lemma cell2_coord (z : Cell 2) : cell2 (z 0) (z 1) = z := by
  ext i
  fin_cases i <;> rfl

/-- Coordinatewise addition for `cell2`. -/
lemma cell2_add (x₁ y₁ x₂ y₂ : ℤ) :
    cell2 x₁ y₁ + cell2 x₂ y₂ = cell2 (x₁ + x₂) (y₁ + y₂) := by
  ext i
  fin_cases i <;> rfl

/-- Coordinatewise subtraction for `cell2`. -/
lemma cell2_sub (x₁ y₁ x₂ y₂ : ℤ) :
    cell2 x₁ y₁ - cell2 x₂ y₂ = cell2 (x₁ - x₂) (y₁ - y₂) := by
  ext i
  fin_cases i <;> rfl

/-- Coordinatewise negation for `cell2`. -/
lemma cell2_neg (x y : ℤ) : -cell2 x y = cell2 (-x) (-y) := by
  ext i
  fin_cases i <;> rfl

/-- Equality criterion for `cell2`. -/
@[simp]
lemma cell2_eq_iff {x₁ y₁ x₂ y₂ : ℤ} : cell2 x₁ y₁ = cell2 x₂ y₂ ↔ x₁ = x₂ ∧ y₁ = y₂ :=
  ⟨fun h ↦ ⟨congrFun h 0, congrFun h 1⟩, fun ⟨hx, hy⟩ ↦ by subst hx hy; rfl⟩

/-- Shell index `m = ⌊(√k + 1) / 2⌋` for the counterclockwise square spiral on `ℤ²`. -/
def spiralShell (k : ℕ) : ℕ := (Nat.sqrt k + 1) / 2

/-- Point on shell `m ≥ 1` at offset `d ∈ [0, 8m)` in the counterclockwise square spiral. -/
def spiralShellPoint (m d : ℕ) : Cell 2 :=
  if d < 2 * m then cell2 (m : ℤ) ((d : ℤ) + 1 - (m : ℤ))
  else if d < 4 * m then cell2 (3 * (m : ℤ) - 1 - (d : ℤ)) (m : ℤ)
  else if d < 6 * m then cell2 (-(m : ℤ)) (5 * (m : ℤ) - 1 - (d : ℤ))
  else cell2 ((d : ℤ) + 1 - 7 * (m : ℤ)) (-(m : ℤ))

/-- Forward spiral enumeration `ℕ → Cell 2`. -/
def spiralFwd (k : ℕ) : Cell 2 :=
  if k = 0 then 0
  else
    let m : ℕ := spiralShell k
    spiralShellPoint m (k - (2 * m - 1) ^ 2)

/-- Closed-form inverse `Cell 2 → ℕ` of the counterclockwise square spiral. -/
def spiralInv (z : Cell 2) : ℕ :=
  let x : ℤ := z 0
  let y : ℤ := z 1
  let m : ℕ := max x.natAbs y.natAbs
  if m = 0 then 0
  else
    let b : ℕ := (2 * m - 1) ^ 2
    if x = (m : ℤ) ∧ -(m : ℤ) < y then b + (y + (m : ℤ) - 1).toNat
    else if y = (m : ℤ) ∧ x < (m : ℤ) then b + (3 * (m : ℤ) - 1 - x).toNat
    else if x = -(m : ℤ) ∧ y < (m : ℤ) then b + (5 * (m : ℤ) - 1 - y).toNat
    else b + (x + 7 * (m : ℤ) - 1).toNat

private lemma shell_odd_sq_add {m : ℕ} (hm : 1 ≤ m) :
    (2 * m - 1) ^ 2 + 8 * m = (2 * m + 1) ^ 2 := by
  rcases m with _ | m
  · omega
  · rw [show 2 * (m + 1) - 1 = 2 * m + 1 by omega]
    ring

private lemma spiralShell_bounds {k : ℕ} (hk : 0 < k) :
    1 ≤ spiralShell k ∧ (2 * spiralShell k - 1) ^ 2 ≤ k ∧ k < (2 * spiralShell k + 1) ^ 2 := by
  set s := Nat.sqrt k
  have hs_le : s * s ≤ k := Nat.sqrt_le k
  have hs_lt : k < (s + 1) * (s + 1) := Nat.lt_succ_sqrt k
  have hs_pos : 1 ≤ s := by
    by_contra h
    have hs0 : s = 0 := by omega
    rw [hs0] at hs_lt
    omega
  set m := spiralShell k
  have hm_def : m = (s + 1) / 2 := rfl
  rcases Nat.mod_two_eq_zero_or_one s with hpar | hpar
  · have hm_pos : 1 ≤ m := by omega
    have hs_eq : s = 2 * m := by omega
    rcases m with _ | m'
    · omega
    · have h2m_sub : 2 * (m' + 1) - 1 = 2 * m' + 1 := by omega
      have h2m_add : 2 * (m' + 1) + 1 = 2 * m' + 3 := by omega
      refine ⟨hm_pos, ?_, ?_⟩
      · rw [h2m_sub]
        nlinarith
      · rw [h2m_add]
        nlinarith
  · have hm_pos : 1 ≤ m := by omega
    have hs_eq : s = 2 * m - 1 := by omega
    rcases m with _ | m'
    · omega
    · have h2m_sub : 2 * (m' + 1) - 1 = 2 * m' + 1 := by omega
      have h2m_add : 2 * (m' + 1) + 1 = 2 * m' + 3 := by omega
      refine ⟨hm_pos, ?_, ?_⟩
      · rw [h2m_sub]
        nlinarith
      · rw [h2m_add]
        nlinarith

private lemma spiralShell_eq_of_bounds {k m : ℕ} (hm : 1 ≤ m)
    (hlo : (2 * m - 1) ^ 2 ≤ k) (hhi : k < (2 * m + 1) ^ 2) : spiralShell k = m := by
  have hk_pos : 0 < k := by
    rcases m with _ | m'
    · omega
    · rw [show 2 * (m' + 1) - 1 = 2 * m' + 1 by omega] at hlo
      have : 1 ≤ (2 * m' + 1) ^ 2 := by nlinarith
      omega
  obtain ⟨hm', hlo', hhi'⟩ := spiralShell_bounds hk_pos
  set m' := spiralShell k
  rcases lt_trichotomy m' m with hlt | heq | hgt
  · have hbound : 2 * m' + 1 ≤ 2 * m - 1 := by omega
    have hsq : (2 * m' + 1) ^ 2 ≤ (2 * m - 1) ^ 2 := Nat.pow_le_pow_left hbound 2
    omega
  · exact heq
  · have hbound : 2 * m + 1 ≤ 2 * m' - 1 := by omega
    have hsq : (2 * m + 1) ^ 2 ≤ (2 * m' - 1) ^ 2 := Nat.pow_le_pow_left hbound 2
    omega

private lemma spiralFwd_eq_spiralShellPoint {k m d : ℕ} (hm : 1 ≤ m) (hd : d < 8 * m)
    (hk : k = (2 * m - 1) ^ 2 + d) : spiralFwd k = spiralShellPoint m d := by
  have hk_pos : 0 < k := by
    rcases m with _ | m'
    · omega
    · have h1 : 1 ≤ (2 * m' + 1) ^ 2 := by nlinarith
      rw [show 2 * (m' + 1) - 1 = 2 * m' + 1 by omega] at hk
      omega
  have hlo : (2 * m - 1) ^ 2 ≤ k := by omega
  have hhi : k < (2 * m + 1) ^ 2 := by
    have hsq := shell_odd_sq_add hm
    omega
  have hshell : spiralShell k = m := spiralShell_eq_of_bounds hm hlo hhi
  dsimp only [spiralFwd]
  rw [ite_eq_right (Nat.ne_of_gt hk_pos), hshell, hk, Nat.add_sub_cancel_left]

private lemma spiralInv_cell2_eq {x y : ℤ} {m : ℕ} (hm : 1 ≤ m)
    (hm_eq : max x.natAbs y.natAbs = m) :
    spiralInv (cell2 x y) = (2 * m - 1) ^ 2 +
      if x = (m : ℤ) ∧ -(m : ℤ) < y then (y + (m : ℤ) - 1).toNat
      else if y = (m : ℤ) ∧ x < (m : ℤ) then (3 * (m : ℤ) - 1 - x).toNat
      else if x = -(m : ℤ) ∧ y < (m : ℤ) then (5 * (m : ℤ) - 1 - y).toNat
      else (x + 7 * (m : ℤ) - 1).toNat := by
  dsimp only [spiralInv]
  have hmax : max x.natAbs y.natAbs = m := hm_eq
  split_ifs <;> simp only [cell2_apply_zero, cell2_apply_one, hmax] at * <;> omega

private lemma spiralFwd_left_inv (k : ℕ) : spiralInv (spiralFwd k) = k := by
  rcases Nat.eq_zero_or_pos k with rfl | hk_pos
  · simp [spiralFwd, spiralInv]
  · obtain ⟨hm, hlo, hhi⟩ := spiralShell_bounds hk_pos
    set m := spiralShell k
    set d := k - (2 * m - 1) ^ 2
    have hsq := shell_odd_sq_add hm
    have hd : d < 8 * m := by omega
    have hk_eq : k = (2 * m - 1) ^ 2 + d := (Nat.add_sub_of_le hlo).symm
    have hfwd : spiralFwd k = spiralShellPoint m d := spiralFwd_eq_spiralShellPoint hm hd hk_eq
    rw [hfwd]
    dsimp only [spiralShellPoint]
    by_cases h1 : d < 2 * m
    · rw [ite_eq_left h1, spiralInv_cell2_eq hm (by omega)]
      split_ifs <;> omega
    · rw [ite_eq_right h1]
      by_cases h2 : d < 4 * m
      · rw [ite_eq_left h2, spiralInv_cell2_eq hm (by omega)]
        split_ifs <;> omega
      · rw [ite_eq_right h2]
        by_cases h3 : d < 6 * m
        · rw [ite_eq_left h3, spiralInv_cell2_eq hm (by omega)]
          split_ifs <;> omega
        · rw [ite_eq_right h3, spiralInv_cell2_eq hm (by omega)]
          split_ifs <;> omega

private lemma spiralFwd_right_inv (z : Cell 2) : spiralFwd (spiralInv z) = z := by
  set x := z 0
  set y := z 1
  set m := max x.natAbs y.natAbs
  by_cases hm0 : m = 0
  · have hx0 : x = 0 := by omega
    have hy0 : y = 0 := by omega
    have hinv : spiralInv z = 0 := by dsimp only [spiralInv]; exact ite_eq_left hm0
    rw [hinv]
    dsimp only [spiralFwd]
    rw [ite_eq_left rfl]
    ext i
    fin_cases i
    · simpa [x] using hx0.symm
    · simpa [y] using hy0.symm
  · have hm_pos : 1 ≤ m := by omega
    have hxy_eq : x.natAbs = m ∨ y.natAbs = m := by omega
    dsimp only [spiralInv]
    rw [ite_eq_right hm0]
    by_cases h1 : x = (m : ℤ) ∧ -(m : ℤ) < y
    · rw [ite_eq_left h1]
      set d := (y + (m : ℤ) - 1).toNat
      have hd : d < 2 * m := by omega
      rw [spiralFwd_eq_spiralShellPoint hm_pos (by omega : d < 8 * m) rfl]
      dsimp only [spiralShellPoint]
      rw [ite_eq_left hd]
      ext i
      fin_cases i <;> simp <;> omega
    · rw [ite_eq_right h1]
      by_cases h2 : y = (m : ℤ) ∧ x < (m : ℤ)
      · rw [ite_eq_left h2]
        set d := (3 * (m : ℤ) - 1 - x).toNat
        have hnot1 : ¬ d < 2 * m := by omega
        have hd : d < 4 * m := by omega
        rw [spiralFwd_eq_spiralShellPoint hm_pos (by omega : d < 8 * m) rfl]
        dsimp only [spiralShellPoint]
        rw [ite_eq_right hnot1, ite_eq_left hd]
        ext i
        fin_cases i <;> simp <;> omega
      · rw [ite_eq_right h2]
        by_cases h3 : x = -(m : ℤ) ∧ y < (m : ℤ)
        · rw [ite_eq_left h3]
          set d := (5 * (m : ℤ) - 1 - y).toNat
          have hnot1 : ¬ d < 2 * m := by omega
          have hnot2 : ¬ d < 4 * m := by omega
          have hd : d < 6 * m := by omega
          rw [spiralFwd_eq_spiralShellPoint hm_pos (by omega : d < 8 * m) rfl]
          dsimp only [spiralShellPoint]
          rw [ite_eq_right hnot1, ite_eq_right hnot2, ite_eq_left hd]
          ext i
          fin_cases i <;> simp <;> omega
        · rw [ite_eq_right h3]
          set d := (x + 7 * (m : ℤ) - 1).toNat
          have hy_negm : y = -(m : ℤ) := by omega
          have hx_gt : -(m : ℤ) < x := by omega
          have hnot1 : ¬ d < 2 * m := by omega
          have hnot2 : ¬ d < 4 * m := by omega
          have hnot3 : ¬ d < 6 * m := by omega
          have hd : d < 8 * m := by omega
          rw [spiralFwd_eq_spiralShellPoint hm_pos hd rfl]
          dsimp only [spiralShellPoint]
          rw [ite_eq_right hnot1, ite_eq_right hnot2, ite_eq_right hnot3]
          ext i
          fin_cases i <;> simp <;> omega

/-- Nearest-neighbor spiral bijection `ℕ ≃ Cell 2` starting at the origin `(0, 0)`. -/
def spiral : ℕ ≃ Cell 2 where
  toFun := spiralFwd
  invFun := spiralInv
  left_inv := by exact spiralFwd_left_inv
  right_inv := by exact spiralFwd_right_inv

/-- Evaluation of `spiral` at `0`. -/
@[simp]
lemma spiral_zero : spiral 0 = 0 := rfl

/-- Evaluation of `spiral.symm` at `0`. -/
@[simp]
lemma spiral_symm_zero : spiral.symm 0 = 0 := by
  simpa using spiral.symm_apply_apply 0

private lemma spiralShellPoint_step_within {m d : ℕ} (hd : d + 1 < 8 * m) :
    spiralShellPoint m (d + 1) - spiralShellPoint m d ∈
      ({cell2 1 0, cell2 (-1) 0, cell2 0 1, cell2 0 (-1)} : Set (Cell 2)) := by
  dsimp only [spiralShellPoint]
  by_cases h1 : d + 1 < 2 * m
  · have h0 : d < 2 * m := by omega
    rw [ite_eq_left h1, ite_eq_left h0, cell2_sub]
    have heq : cell2 ((m : ℤ) - (m : ℤ))
        (((d + 1 : ℕ) : ℤ) + 1 - (m : ℤ) - ((d : ℤ) + 1 - (m : ℤ))) = cell2 0 1 := by
      rw [cell2_eq_iff]; omega
    rw [heq]
    simp
  · by_cases h1' : d < 2 * m
    · have h0' : d + 1 = 2 * m := by omega
      have h2 : d + 1 < 4 * m := by omega
      rw [ite_eq_right h1, ite_eq_left h2, ite_eq_left h1', cell2_sub]
      have heq : cell2 (3 * (m : ℤ) - 1 - ((d + 1 : ℕ) : ℤ) - (m : ℤ))
          ((m : ℤ) - ((d : ℤ) + 1 - (m : ℤ))) = cell2 (-1) 0 := by
        rw [cell2_eq_iff]; omega
      rw [heq]
      simp
    · by_cases h2 : d + 1 < 4 * m
      · have h2' : d < 4 * m := by omega
        rw [ite_eq_right h1, ite_eq_left h2, ite_eq_right h1', ite_eq_left h2', cell2_sub]
        have heq : cell2 (3 * (m : ℤ) - 1 - ((d + 1 : ℕ) : ℤ) - (3 * (m : ℤ) - 1 - (d : ℤ)))
            ((m : ℤ) - (m : ℤ)) = cell2 (-1) 0 := by
          rw [cell2_eq_iff]; omega
        rw [heq]
        simp
      · by_cases h2' : d < 4 * m
        · have h3 : d + 1 < 6 * m := by omega
          rw [ite_eq_right h1, ite_eq_right h2, ite_eq_left h3,
            ite_eq_right h1', ite_eq_left h2', cell2_sub]
          have heq : cell2 (-(m : ℤ) - (3 * (m : ℤ) - 1 - (d : ℤ)))
              (5 * (m : ℤ) - 1 - ((d + 1 : ℕ) : ℤ) - (m : ℤ)) = cell2 0 (-1) := by
            rw [cell2_eq_iff]; omega
          rw [heq]
          simp
        · by_cases h3 : d + 1 < 6 * m
          · have h3' : d < 6 * m := by omega
            rw [ite_eq_right h1, ite_eq_right h2, ite_eq_left h3,
              ite_eq_right h1', ite_eq_right h2', ite_eq_left h3', cell2_sub]
            have heq : cell2 (-(m : ℤ) - -(m : ℤ))
                (5 * (m : ℤ) - 1 - ((d + 1 : ℕ) : ℤ) - (5 * (m : ℤ) - 1 - (d : ℤ))) =
                cell2 0 (-1) := by
              rw [cell2_eq_iff]; omega
            rw [heq]
            simp
          · by_cases h3' : d < 6 * m
            · rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h3,
                ite_eq_right h1', ite_eq_right h2', ite_eq_left h3', cell2_sub]
              have heq : cell2 (((d + 1 : ℕ) : ℤ) + 1 - 7 * (m : ℤ) - -(m : ℤ))
                  (-(m : ℤ) - (5 * (m : ℤ) - 1 - (d : ℤ))) = cell2 1 0 := by
                rw [cell2_eq_iff]; omega
              rw [heq]
              simp
            · rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h3,
                ite_eq_right h1', ite_eq_right h2', ite_eq_right h3', cell2_sub]
              have heq : cell2 (((d + 1 : ℕ) : ℤ) + 1 - 7 * (m : ℤ) -
                  ((d : ℤ) + 1 - 7 * (m : ℤ))) (-(m : ℤ) - -(m : ℤ)) = cell2 1 0 := by
                rw [cell2_eq_iff]; omega
              rw [heq]
              simp

/-- Every forward step `spiral (k + 1) - spiral k` is one of the four cardinal unit vectors
`{(±1, 0), (0, ±1)}`. -/
theorem spiral_step_mem (k : ℕ) :
    spiral (k + 1) - spiral k ∈
      ({cell2 1 0, cell2 (-1) 0, cell2 0 1, cell2 0 (-1)} : Set (Cell 2)) := by
  change spiralFwd (k + 1) - spiralFwd k ∈ _
  rcases Nat.eq_zero_or_pos k with rfl | hk_pos
  · have h1 : spiralFwd 1 = spiralShellPoint 1 0 :=
      spiralFwd_eq_spiralShellPoint le_rfl (by omega) rfl
    have h0 : spiralFwd 0 = 0 := rfl
    rw [h1, h0, sub_zero]
    have hpt : spiralShellPoint 1 0 = cell2 1 0 := by
      dsimp only [spiralShellPoint]
      rw [ite_eq_left (by omega)]
      simp
    rw [hpt]
    simp
  · obtain ⟨hm, hlo, hhi⟩ := spiralShell_bounds hk_pos
    set m := spiralShell k
    set d := k - (2 * m - 1) ^ 2
    have hsq := shell_odd_sq_add hm
    have hd : d < 8 * m := by omega
    have hk_eq : k = (2 * m - 1) ^ 2 + d := (Nat.add_sub_of_le hlo).symm
    have hfwd_k : spiralFwd k = spiralShellPoint m d := spiralFwd_eq_spiralShellPoint hm hd hk_eq
    by_cases hd_lt : d + 1 < 8 * m
    · have hfwd_k1 : spiralFwd (k + 1) = spiralShellPoint m (d + 1) :=
        spiralFwd_eq_spiralShellPoint hm hd_lt (by omega)
      rw [hfwd_k1, hfwd_k]
      exact spiralShellPoint_step_within hd_lt
    · have hd_eq : d = 8 * m - 1 := by omega
      have hk1_eq : k + 1 = (2 * (m + 1) - 1) ^ 2 + 0 := by
        have h2m_eq : 2 * (m + 1) - 1 = 2 * m + 1 := by omega
        rw [h2m_eq, add_zero]
        omega
      have hfwd_k1 : spiralFwd (k + 1) = spiralShellPoint (m + 1) 0 :=
        spiralFwd_eq_spiralShellPoint (by omega) (by omega) hk1_eq
      rw [hfwd_k1, hfwd_k]
      have hpt1 : spiralShellPoint (m + 1) 0 = cell2 ((m : ℤ) + 1) (-(m : ℤ)) := by
        dsimp only [spiralShellPoint]
        rw [ite_eq_left (by omega), cell2_eq_iff]
        omega
      have hpt0 : spiralShellPoint m d = cell2 (m : ℤ) (-(m : ℤ)) := by
        dsimp only [spiralShellPoint]
        rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
          cell2_eq_iff]
        omega
      rw [hpt1, hpt0, cell2_sub]
      have hdiff : cell2 (((m : ℤ) + 1) - (m : ℤ)) (-(m : ℤ) - -(m : ℤ)) = cell2 1 0 := by
        rw [cell2_eq_iff]; omega
      rw [hdiff]
      simp

/-- Every backward step `spiral (k - 1) - spiral k` (`k > 0`) is one of the four cardinal unit
vectors `{(±1, 0), (0, ±1)}`. -/
theorem spiral_step_prev_mem {k : ℕ} (hk : 0 < k) :
    spiral (k - 1) - spiral k ∈
      ({cell2 1 0, cell2 (-1) 0, cell2 0 1, cell2 0 (-1)} : Set (Cell 2)) := by
  have hmem := spiral_step_mem (k - 1)
  have hk_eq : k - 1 + 1 = k := Nat.sub_add_cancel hk
  rw [hk_eq] at hmem
  have hneg : spiral (k - 1) - spiral k = -(spiral k - spiral (k - 1)) := (neg_sub _ _).symm
  rw [hneg]
  rcases hmem with h | h | h | h
  · rw [h, cell2_neg]; simp
  · rw [h, cell2_neg]; simp
  · rw [h, cell2_neg]; simp
  · rw [h, cell2_neg]; simp

end SpiralBijection

/-! ### 2. Five local rules and the 2D embedded odometer NUCA -/

section TwoDimOdometerRules

/-- Local rule `g` on neighborhood `{0}` cycling `0 ↦ 1 ↦ 2 ↦ 0` at the origin `(0, 0)`. -/
def twoDimZeroRule : LocalRule (Fin 3) 2 where
  neighborhood := {0}
  neighborhood_nonempty := ⟨0, Finset.mem_singleton_self 0⟩
  rule p := p ⟨0, Finset.mem_singleton_self 0⟩ + 1

/-- Oriented odometer local rule `f` on neighborhood `{0, v}` reading neighbor `v` and updating
the current cell via `odomStep`. -/
def twoDimStepRule (v : Cell 2) : LocalRule (Fin 3) 2 where
  neighborhood := {0, v}
  neighborhood_nonempty := ⟨0, Finset.mem_insert_self 0 {v}⟩
  rule p := odomStep (p ⟨v, Finset.mem_insert_of_mem (Finset.mem_singleton_self v)⟩)
    (p ⟨0, Finset.mem_insert_self 0 {v}⟩)

/-- The finite set of five local rules used by the 2D embedded three-state odometer. -/
def twoDimRuleSet : Set (LocalRule (Fin 3) 2) :=
  {twoDimZeroRule, twoDimStepRule (cell2 1 0), twoDimStepRule (cell2 (-1) 0),
    twoDimStepRule (cell2 0 1), twoDimStepRule (cell2 0 (-1))}

/-- Finiteness of `twoDimRuleSet`. -/
lemma twoDimRuleSet_finite : twoDimRuleSet.Finite := by
  dsimp only [twoDimRuleSet]
  exact Set.toFinite _

private lemma twoDimZeroRule_ne_stepRule {v : Cell 2} (hv : v ≠ 0) :
    twoDimZeroRule ≠ twoDimStepRule v := by
  intro h
  have hcard := congrArg (fun r : LocalRule (Fin 3) 2 ↦ r.neighborhood.card) h
  have h1 : twoDimZeroRule.neighborhood.card = 1 := Finset.card_singleton 0
  have h2 : (twoDimStepRule v).neighborhood.card = 2 :=
    Finset.card_pair (Ne.symm hv)
  omega

private lemma twoDimStepRule_inj {u v : Cell 2} (hu : u ≠ 0)
    (heq : twoDimStepRule u = twoDimStepRule v) : u = v := by
  have hN := congrArg LocalRule.neighborhood heq
  have hu_mem : u ∈ (twoDimStepRule v).neighborhood := by
    rw [← hN]
    exact Finset.mem_insert_of_mem (Finset.mem_singleton_self u)
  change u ∈ ({0, v} : Finset (Cell 2)) at hu_mem
  rw [Finset.mem_insert, Finset.mem_singleton] at hu_mem
  exact hu_mem.resolve_left hu

/-- Exact cardinality `5` of `twoDimRuleSet`. -/
theorem twoDimRuleSet_ncard : twoDimRuleSet.ncard = 5 := by
  have h10 : cell2 1 0 ≠ (0 : Cell 2) := by simp [← cell2_zero_zero]
  have hm10 : cell2 (-1) 0 ≠ (0 : Cell 2) := by simp [← cell2_zero_zero]
  have h01 : cell2 0 1 ≠ (0 : Cell 2) := by simp [← cell2_zero_zero]
  have h0m1 : cell2 0 (-1) ≠ (0 : Cell 2) := by simp [← cell2_zero_zero]
  have hfin1 : ({twoDimStepRule (cell2 0 (-1))} : Set (LocalRule (Fin 3) 2)).Finite :=
    Set.finite_singleton _
  have hfin2 : ({twoDimStepRule (cell2 0 1), twoDimStepRule (cell2 0 (-1))} :
      Set (LocalRule (Fin 3) 2)).Finite := hfin1.insert _
  have hfin3 : ({twoDimStepRule (cell2 (-1) 0), twoDimStepRule (cell2 0 1),
      twoDimStepRule (cell2 0 (-1))} : Set (LocalRule (Fin 3) 2)).Finite := hfin2.insert _
  have hfin4 : ({twoDimStepRule (cell2 1 0), twoDimStepRule (cell2 (-1) 0),
      twoDimStepRule (cell2 0 1), twoDimStepRule (cell2 0 (-1))} :
      Set (LocalRule (Fin 3) 2)).Finite := hfin3.insert _
  have hn4 : twoDimZeroRule ∉ ({twoDimStepRule (cell2 1 0), twoDimStepRule (cell2 (-1) 0),
      twoDimStepRule (cell2 0 1), twoDimStepRule (cell2 0 (-1))} :
      Set (LocalRule (Fin 3) 2)) := by
    rintro (h | h | h | h)
    · exact twoDimZeroRule_ne_stepRule h10 h
    · exact twoDimZeroRule_ne_stepRule hm10 h
    · exact twoDimZeroRule_ne_stepRule h01 h
    · exact twoDimZeroRule_ne_stepRule h0m1 h
  have hn3 : twoDimStepRule (cell2 1 0) ∉ ({twoDimStepRule (cell2 (-1) 0),
      twoDimStepRule (cell2 0 1), twoDimStepRule (cell2 0 (-1))} :
      Set (LocalRule (Fin 3) 2)) := by
    rintro (h | h | h)
    · have := twoDimStepRule_inj h10 h; simp at this
    · have := twoDimStepRule_inj h10 h; simp at this
    · have := twoDimStepRule_inj h10 h; simp at this
  have hn2 : twoDimStepRule (cell2 (-1) 0) ∉ ({twoDimStepRule (cell2 0 1),
      twoDimStepRule (cell2 0 (-1))} : Set (LocalRule (Fin 3) 2)) := by
    rintro (h | h)
    · have := twoDimStepRule_inj hm10 h; simp at this
    · have := twoDimStepRule_inj hm10 h; simp at this
  have hn1 : twoDimStepRule (cell2 0 1) ∉
      ({twoDimStepRule (cell2 0 (-1))} : Set (LocalRule (Fin 3) 2)) := by
    intro h
    have := twoDimStepRule_inj h01 h
    simp at this
  dsimp only [twoDimRuleSet]
  rw [Set.ncard_insert_of_notMem hn4 hfin4,
    Set.ncard_insert_of_notMem hn3 hfin3,
    Set.ncard_insert_of_notMem hn2 hfin2,
    Set.ncard_insert_of_notMem hn1 hfin1,
    Set.ncard_singleton]

/-- Upper bound `twoDimRuleSet.ncard ≤ 5`. -/
theorem twoDimRuleSet_ncard_le : twoDimRuleSet.ncard ≤ 5 :=
  twoDimRuleSet_ncard.le

/-- The two-dimensional full NUCA on `ℤ²` obtained by embedding the three-state odometer along
`spiral`. -/
def twoDimOdometerNUCA : SubsetNUCA (Fin 3) 2 Set.univ where
  ruleSet := twoDimRuleSet
  ruleSet_finite := twoDimRuleSet_finite
  dist x :=
    if x.1 = 0 then twoDimZeroRule
    else twoDimStepRule (spiral (spiral.symm x.1 - 1) - x.1)
  dist_mem x := by
    by_cases hx : x.1 = 0
    · rw [ite_eq_left hx]
      exact Set.mem_insert _ _
    · rw [ite_eq_right hx]
      have hk_pos : 0 < spiral.symm x.1 := by
        by_contra h0
        have hk0 : spiral.symm x.1 = 0 := Nat.eq_zero_of_not_pos h0
        have hx0 : x.1 = 0 := by
          simpa [hk0] using (spiral.apply_symm_apply x.1).symm
        exact hx hx0
      have hprev := spiral_step_prev_mem hk_pos
      rw [spiral.apply_symm_apply] at hprev
      rcases hprev with h | h | h | h
      · rw [h]; exact Set.mem_insert_of_mem _ (Set.mem_insert _ _)
      · rw [h]; exact Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
      · rw [h]; exact Set.mem_insert_of_mem _
          (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert _ _)))
      · rw [h]; exact Set.mem_insert_of_mem _
          (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _
            (Set.mem_insert_of_mem _ (Set.mem_singleton _))))
  neighborhood_subset _ _ _ := trivial

/-- Rule assigned by `twoDimOdometerNUCA` at the origin `0`. -/
@[simp]
lemma twoDimOdometerNUCA_dist_zero :
    twoDimOdometerNUCA.dist ⟨0, trivial⟩ = twoDimZeroRule := by
  dsimp only [twoDimOdometerNUCA]
  exact ite_eq_left rfl

/-- Rule assigned by `twoDimOdometerNUCA` at `spiral 0`. -/
lemma twoDimOdometerNUCA_dist_spiral_zero :
    twoDimOdometerNUCA.dist ⟨spiral 0, trivial⟩ = twoDimZeroRule := by
  simp

/-- Rule assigned by `twoDimOdometerNUCA` at `spiral (n + 1)`. -/
@[simp]
lemma twoDimOdometerNUCA_dist_spiral_succ (n : ℕ) :
    twoDimOdometerNUCA.dist ⟨spiral (n + 1), trivial⟩ =
      twoDimStepRule (spiral n - spiral (n + 1)) := by
  have hne : spiral (n + 1) ≠ 0 := by
    intro h0
    have hinj : spiral (n + 1) = spiral 0 := h0.trans spiral_zero.symm
    exact Nat.succ_ne_zero n (spiral.injective hinj)
  dsimp only [twoDimOdometerNUCA]
  rw [ite_eq_right hne, spiral.symm_apply_apply, Nat.add_sub_cancel]

/-- `twoDimOdometerNUCA` is not a uniform cellular automaton. -/
theorem twoDimOdometer_not_isUniformCA : ¬ twoDimOdometerNUCA.IsUniformCA := by
  rw [twoDimOdometerNUCA.isUniformCA_iff_ncard_eq_one]
  change twoDimRuleSet.ncard ≠ 1
  rw [twoDimRuleSet_ncard]
  decide

/-- `twoDimOdometerNUCA` does not have a spatially recurrent rule distribution. -/
theorem twoDimOdometer_not_isRecurrent : ¬ twoDimOdometerNUCA.IsRecurrent := by
  rw [SubsetNUCA.isRecurrent_iff, isRecurrentRuleDist_iff]
  intro hrec
  obtain ⟨x, hx0, hx⟩ := hrec ({0} : Finset (Cell 2))
  have h0x := hx 0 (Finset.mem_singleton_self 0)
  rw [zero_add, twoDimOdometerNUCA_dist_zero] at h0x
  dsimp only [twoDimOdometerNUCA] at h0x
  rw [ite_eq_right hx0] at h0x
  have hprev : spiral (spiral.symm x - 1) - x ≠ 0 := by
    intro heq
    have hx_pos : 0 < spiral.symm x := by
      by_contra h0
      have hk0 : spiral.symm x = 0 := Nat.eq_zero_of_not_pos h0
      have hx' : x = 0 := by simpa [hk0] using (spiral.apply_symm_apply x).symm
      exact hx0 hx'
    have hsp : spiral (spiral.symm x - 1) = x := sub_eq_zero.mp heq
    have heq' : spiral (spiral.symm x - 1) = spiral (spiral.symm x) := by
      rw [hsp, spiral.apply_symm_apply]
    have hind := spiral.injective heq'
    omega
  exact twoDimZeroRule_ne_stepRule hprev h0x.symm

private lemma localRule_eq_congr_full {α : Type*} {d : ℕ} (A : SubsetNUCA α d Set.univ)
    (c : Cell d → α) (x : Cell d) (r : LocalRule α d) (hr : A.dist ⟨x, trivial⟩ = r) :
    A.fullMap c x = r.rule fun n ↦ c (x + n.1) := by
  subst hr
  exact SubsetNUCA.fullMap_apply A c x

/-- One-step evaluation of `twoDimOdometerNUCA.fullMap` at `spiral 0 = 0`. -/
lemma twoDimOdometerNUCA_fullMap_spiral_zero (c : Cell 2 → Fin 3) :
    twoDimOdometerNUCA.fullMap c (spiral 0) = c (spiral 0) + 1 := by
  rw [SubsetNUCA.fullMap_apply, twoDimOdometerNUCA_dist_spiral_zero]
  rfl

/-- One-step evaluation of `twoDimOdometerNUCA.fullMap` at `0`. -/
lemma twoDimOdometerNUCA_fullMap_zero (c : Cell 2 → Fin 3) :
    twoDimOdometerNUCA.fullMap c 0 = c 0 + 1 := by
  simpa using twoDimOdometerNUCA_fullMap_spiral_zero c

/-- One-step evaluation of `twoDimOdometerNUCA.fullMap` at `spiral (n + 1)`. -/
lemma twoDimOdometerNUCA_fullMap_spiral_succ (c : Cell 2 → Fin 3) (n : ℕ) :
    twoDimOdometerNUCA.fullMap c (spiral (n + 1)) =
      odomStep (c (spiral n)) (c (spiral (n + 1))) := by
  rw [localRule_eq_congr_full twoDimOdometerNUCA c (spiral (n + 1)) _
    (twoDimOdometerNUCA_dist_spiral_succ n)]
  dsimp only [twoDimStepRule]
  rw [add_sub_cancel, add_zero]

/-- One-step evaluation of `twoDimOdometerNUCA.globalMap` at `spiral 0 = 0`. -/
lemma twoDimOdometerNUCA_globalMap_spiral_zero
    (c : ↥(Set.univ : Set (Cell 2)) → Fin 3) :
    twoDimOdometerNUCA.globalMap c ⟨spiral 0, trivial⟩ = c ⟨spiral 0, trivial⟩ + 1 :=
  twoDimOdometerNUCA_fullMap_spiral_zero (fullDomainConfigEquiv (Fin 3) 2 c)

/-- One-step evaluation of `twoDimOdometerNUCA.globalMap` at `spiral (n + 1)`. -/
lemma twoDimOdometerNUCA_globalMap_spiral_succ
    (c : ↥(Set.univ : Set (Cell 2)) → Fin 3) (n : ℕ) :
    twoDimOdometerNUCA.globalMap c ⟨spiral (n + 1), trivial⟩ =
      odomStep (c ⟨spiral n, trivial⟩) (c ⟨spiral (n + 1), trivial⟩) :=
  twoDimOdometerNUCA_fullMap_spiral_succ (fullDomainConfigEquiv (Fin 3) 2 c) n

end TwoDimOdometerRules

/-! ### 3. Conjugacy to `odometerSeqMap` and Section 4 dynamical properties -/

section ConjugacyAndMainTheorems

/-- Homeomorphism identifying full 2D configurations `Cell 2 → Fin 3` with sequences `ℕ → Fin 3`
along `spiral`. -/
def twoDimFullConfigEquiv : (Cell 2 → Fin 3) ≃ₜ (ℕ → Fin 3) where
  toFun c n := c (spiral n)
  invFun s z := s (spiral.symm z)
  left_inv c := by ext z; simp
  right_inv s := by ext n; simp
  continuous_toFun := by exact continuous_pi fun n ↦ continuous_apply (spiral n)
  continuous_invFun := by exact continuous_pi fun z ↦ continuous_apply (spiral.symm z)

/-- Forward evaluation of `twoDimFullConfigEquiv`. -/
@[simp, grind =]
lemma twoDimFullConfigEquiv_apply (c : Cell 2 → Fin 3) (n : ℕ) :
    twoDimFullConfigEquiv c n = c (spiral n) := rfl

/-- Inverse evaluation of `twoDimFullConfigEquiv`. -/
@[simp, grind =]
lemma twoDimFullConfigEquiv_symm_apply (s : ℕ → Fin 3) (z : Cell 2) :
    twoDimFullConfigEquiv.symm s z = s (spiral.symm z) := rfl

/-- Homeomorphism identifying `↥(Set.univ : Set (Cell 2)) → Fin 3` with `ℕ → Fin 3` along
`spiral`. -/
def twoDimOdometerConfigEquiv : (↥(Set.univ : Set (Cell 2)) → Fin 3) ≃ₜ (ℕ → Fin 3) :=
  (fullDomainConfigEquiv (Fin 3) 2).trans twoDimFullConfigEquiv

/-- Forward evaluation of `twoDimOdometerConfigEquiv`. -/
@[simp, grind =]
lemma twoDimOdometerConfigEquiv_apply (c : ↥(Set.univ : Set (Cell 2)) → Fin 3) (n : ℕ) :
    twoDimOdometerConfigEquiv c n = c ⟨spiral n, trivial⟩ := rfl

/-- Inverse evaluation of `twoDimOdometerConfigEquiv`. -/
@[simp, grind =]
lemma twoDimOdometerConfigEquiv_symm_apply (s : ℕ → Fin 3)
    (x : ↥(Set.univ : Set (Cell 2))) :
    twoDimOdometerConfigEquiv.symm s x = s (spiral.symm x.1) := rfl

/-- `twoDimFullConfigEquiv` conjugates `twoDimOdometerNUCA.fullMap` to `odometerSeqMap`. -/
theorem semiconj_twoDimOdometer_fullMap :
    Function.Semiconj twoDimFullConfigEquiv twoDimOdometerNUCA.fullMap odometerSeqMap := fun c ↦ by
  ext n
  cases n with
  | zero =>
    rw [twoDimFullConfigEquiv_apply, twoDimOdometerNUCA_fullMap_spiral_zero,
      odometerSeqMap_zero, twoDimFullConfigEquiv_apply]
  | succ n =>
    rw [twoDimFullConfigEquiv_apply, twoDimOdometerNUCA_fullMap_spiral_succ,
      odometerSeqMap_succ, twoDimFullConfigEquiv_apply, twoDimFullConfigEquiv_apply]

/-- `twoDimOdometerConfigEquiv` conjugates `twoDimOdometerNUCA.globalMap` to `odometerSeqMap`. -/
theorem semiconj_twoDimOdometer_globalMap :
    Function.Semiconj twoDimOdometerConfigEquiv twoDimOdometerNUCA.globalMap odometerSeqMap :=
  fun c ↦ by
    dsimp only [twoDimOdometerConfigEquiv, Homeomorph.trans_apply]
    rw [twoDimOdometerNUCA.semiconj_fullDomainConfigEquiv c, semiconj_twoDimOdometer_fullMap]

/-- `twoDimOdometerNUCA.globalMap` is minimal. -/
theorem twoDimOdometer_isMinimalMap_globalMap :
    Dynamics.IsMinimalMap twoDimOdometerNUCA.globalMap :=
  (isMinimalMap_iff_of_homeomorph semiconj_twoDimOdometer_globalMap).mpr
    odometerSeqMap_isMinimalMap

/-- `twoDimOdometerNUCA.fullMap` is minimal. -/
theorem twoDimOdometer_isMinimalMap_fullMap :
    Dynamics.IsMinimalMap twoDimOdometerNUCA.fullMap :=
  (isMinimalMap_iff_of_homeomorph semiconj_twoDimOdometer_fullMap).mpr
    odometerSeqMap_isMinimalMap

/-- `twoDimOdometerNUCA.globalMap` is topologically transitive. -/
theorem twoDimOdometer_isTopologicallyTransitive_globalMap :
    Dynamics.IsTopologicallyTransitive twoDimOdometerNUCA.globalMap :=
  twoDimOdometer_isMinimalMap_globalMap.isTopologicallyTransitive

/-- `twoDimOdometerNUCA.fullMap` is topologically transitive. -/
theorem twoDimOdometer_isTopologicallyTransitive_fullMap :
    Dynamics.IsTopologicallyTransitive twoDimOdometerNUCA.fullMap :=
  twoDimOdometer_isMinimalMap_fullMap.isTopologicallyTransitive

/-- `twoDimOdometerNUCA.globalMap` has no periodic points. -/
theorem twoDimOdometer_periodicPts_globalMap :
    Function.periodicPts twoDimOdometerNUCA.globalMap = ∅ := by
  ext c
  simp only [Set.mem_empty_iff_false, iff_false]
  intro hc
  have hmem := semiconj_twoDimOdometer_globalMap.mapsTo_periodicPts hc
  rw [odometerSeqMap_periodicPts] at hmem
  exact hmem

/-- `twoDimOdometerNUCA.fullMap` has no periodic points. -/
theorem twoDimOdometer_periodicPts_fullMap :
    Function.periodicPts twoDimOdometerNUCA.fullMap = ∅ := by
  ext c
  simp only [Set.mem_empty_iff_false, iff_false]
  intro hc
  have hmem := semiconj_twoDimOdometer_fullMap.mapsTo_periodicPts hc
  rw [odometerSeqMap_periodicPts] at hmem
  exact hmem

/-- No configuration `c : Cell 2 → Fin 3` is fixed by any positive iterate of
`twoDimOdometerNUCA.fullMap`. -/
theorem twoDimOdometer_no_periodicPts_fullMap (c : Cell 2 → Fin 3) {p : ℕ} (hp : 0 < p) :
    twoDimOdometerNUCA.fullMap^[p] c ≠ c := fun h ↦ by
  have hc : c ∈ Function.periodicPts twoDimOdometerNUCA.fullMap := ⟨p, hp, h⟩
  rw [twoDimOdometer_periodicPts_fullMap] at hc
  exact hc

/-- `twoDimOdometerNUCA.globalMap` is cylinder-equicontinuous. -/
theorem twoDimOdometer_isCylinderEquicontinuous :
    IsCylinderEquicontinuous twoDimOdometerNUCA.globalMap := by
  intro E _
  let N : ℕ := E.sup spiral.symm
  let D : Finset (Cell 2) := (Finset.range (N + 1)).image spiral
  refine ⟨D, Set.subset_univ _, fun c e heD r ↦ ?_⟩
  rw [mem_cylinder_iff] at heD ⊢
  have hpre : ∀ k ≤ N, twoDimOdometerConfigEquiv e k = twoDimOdometerConfigEquiv c k := by
    intro k hk
    rw [twoDimOdometerConfigEquiv_apply, twoDimOdometerConfigEquiv_apply]
    exact heD ⟨spiral k, trivial⟩
      (Finset.mem_coe.mpr (Finset.mem_image_of_mem spiral (Finset.mem_range.mpr (by omega))))
  have hiter := odometerSeqMap_iterate_eq_of_eq_le hpre r
  intro x hxE
  have hx_le : spiral.symm x.1 ≤ N := Finset.le_sup (f := spiral.symm) hxE
  have hres := hiter (spiral.symm x.1) hx_le
  rw [← semiconj_twoDimOdometer_globalMap.iterate_right r e,
    ← semiconj_twoDimOdometer_globalMap.iterate_right r c,
    twoDimOdometerConfigEquiv_apply, twoDimOdometerConfigEquiv_apply] at hres
  have hsub : (⟨spiral (spiral.symm x.1), trivial⟩ : ↥(Set.univ : Set (Cell 2))) = x :=
    Subtype.ext (spiral.apply_symm_apply x.1)
  rwa [hsub] at hres

/-- `twoDimOdometerNUCA.globalMap` is not cylinder-sensitive. -/
theorem twoDimOdometer_not_isCylinderSensitive :
    ¬ IsCylinderSensitive twoDimOdometerNUCA.globalMap :=
  not_isCylinderSensitive_of_isCylinderEquicontinuous twoDimOdometer_isCylinderEquicontinuous

/-- `twoDimOdometerNUCA.fullMap` is equicontinuous with respect to `fullCylinder`. -/
theorem twoDimOdometer_isFullCylinderEquicontinuous :
    ∀ E : Finset (Cell 2), ∃ D : Finset (Cell 2), ∀ c e : Cell 2 → Fin 3,
      e ∈ fullCylinder c (D : Set (Cell 2)) →
        ∀ r : ℕ, twoDimOdometerNUCA.fullMap^[r] e ∈
          fullCylinder (twoDimOdometerNUCA.fullMap^[r] c) (E : Set (Cell 2)) := by
  intro E
  obtain ⟨D, -, hD⟩ := twoDimOdometer_isCylinderEquicontinuous E (Set.subset_univ _)
  refine ⟨D, fun c e heD r x hxE ↦ ?_⟩
  let c₀ := (fullDomainConfigEquiv (Fin 3) 2).symm c
  let e₀ := (fullDomainConfigEquiv (Fin 3) 2).symm e
  have he₀ : e₀ ∈ cylinder c₀ (D : Set (Cell 2)) := fun y hyD ↦
    mem_fullCylinder_iff.mp heD y.1 hyD
  have hstep := mem_cylinder_iff.mp (hD c₀ e₀ he₀ r) ⟨x, trivial⟩ hxE
  have hconj1 := congrFun
    ((twoDimOdometerNUCA.semiconj_fullDomainConfigEquiv).iterate_right r e₀) x
  have hconj2 := congrFun
    ((twoDimOdometerNUCA.semiconj_fullDomainConfigEquiv).iterate_right r c₀) x
  simp only [fullDomainConfigEquiv_apply] at hconj1 hconj2
  exact hconj1.symm.trans (hstep.trans hconj2)

/-- `twoDimOdometerNUCA.fullMap` is not sensitive with respect to `fullCylinder`. -/
theorem twoDimOdometer_not_isFullCylinderSensitive :
    ¬ ∃ E : Finset (Cell 2), ∀ (c : Cell 2 → Fin 3) (D : Finset (Cell 2)),
      ∃ e ∈ fullCylinder c (D : Set (Cell 2)), ∃ r : ℕ,
        twoDimOdometerNUCA.fullMap^[r] e ∉
          fullCylinder (twoDimOdometerNUCA.fullMap^[r] c) (E : Set (Cell 2)) := by
  rintro ⟨E, hE⟩
  obtain ⟨D, hD⟩ := twoDimOdometer_isFullCylinderEquicontinuous E
  let c : Cell 2 → Fin 3 := fun _ ↦ 0
  obtain ⟨e, heD, r, hr⟩ := hE c D
  exact hr (hD c e heD r)

section MetricResults

attribute [local instance] configMetricSpace fullConfigMetricSpace

/-- `twoDimOdometerNUCA.globalMap` has an equicontinuous iterate family under
`configMetricSpace (Fin 3) Set.univ`. -/
theorem twoDimOdometer_equicontinuous_globalMap :
    Equicontinuous (fun r : ℕ ↦ twoDimOdometerNUCA.globalMap^[r]) :=
  equicontinuous_iff_isCylinderEquicontinuous.mpr twoDimOdometer_isCylinderEquicontinuous

/-- `twoDimOdometerNUCA.fullMap` has an equicontinuous iterate family under
`fullConfigMetricSpace (Fin 3) 2`. -/
theorem twoDimOdometer_equicontinuous_fullMap :
    Equicontinuous (fun r : ℕ ↦ twoDimOdometerNUCA.fullMap^[r]) :=
  (equicontinuous_iterate_iff_of_homeomorph_compactSpace
    twoDimOdometerNUCA.semiconj_fullDomainConfigEquiv).mp
    twoDimOdometer_equicontinuous_globalMap

/-- `twoDimOdometerNUCA.globalMap` is not sensitive under `configMetricSpace (Fin 3) Set.univ`. -/
theorem twoDimOdometer_not_isSensitive_globalMap :
    ¬ Dynamics.IsSensitive twoDimOdometerNUCA.globalMap :=
  not_isSensitive_of_isCylinderEquicontinuous twoDimOdometer_isCylinderEquicontinuous

/-- `twoDimOdometerNUCA.fullMap` is not sensitive under `fullConfigMetricSpace (Fin 3) 2`. -/
theorem twoDimOdometer_not_isSensitive_fullMap :
    ¬ Dynamics.IsSensitive twoDimOdometerNUCA.fullMap :=
  mt (Dynamics.isSensitive_iff_of_homeomorph_compactSpace
    twoDimOdometerNUCA.semiconj_fullDomainConfigEquiv).mpr
    twoDimOdometer_not_isSensitive_globalMap

/-- Main theorem of Section 4 (`arXiv:2605.22762`): there exists a two-dimensional NUCA
(over `Fin 3`) whose full global transition map is minimal — and hence topologically transitive —
equicontinuous, and not sensitive to initial conditions. -/
theorem exists_twoDim_NUCA_minimal_not_sensitive :
    ∃ A : SubsetNUCA (Fin 3) 2 Set.univ,
      Dynamics.IsMinimalMap A.fullMap ∧
        Dynamics.IsTopologicallyTransitive A.fullMap ∧
        Equicontinuous (fun r : ℕ ↦ A.fullMap^[r]) ∧
        ¬ Dynamics.IsSensitive A.fullMap :=
  ⟨twoDimOdometerNUCA,
    twoDimOdometer_isMinimalMap_fullMap,
    twoDimOdometer_isTopologicallyTransitive_fullMap,
    twoDimOdometer_equicontinuous_fullMap,
    twoDimOdometer_not_isSensitive_fullMap⟩

/-- Global-map and cylinder counterpart of `exists_twoDim_NUCA_minimal_not_sensitive` on
`↥(Set.univ : Set (Cell 2)) → Fin 3`. -/
theorem exists_twoDim_NUCA_minimal_not_sensitive_globalMap :
    ∃ A : SubsetNUCA (Fin 3) 2 Set.univ,
      Dynamics.IsMinimalMap A.globalMap ∧
        Dynamics.IsTopologicallyTransitive A.globalMap ∧
        Equicontinuous (fun r : ℕ ↦ A.globalMap^[r]) ∧
        ¬ Dynamics.IsSensitive A.globalMap ∧
        IsCylinderEquicontinuous A.globalMap ∧
        ¬ IsCylinderSensitive A.globalMap :=
  ⟨twoDimOdometerNUCA,
    twoDimOdometer_isMinimalMap_globalMap,
    twoDimOdometer_isTopologicallyTransitive_globalMap,
    twoDimOdometer_equicontinuous_globalMap,
    twoDimOdometer_not_isSensitive_globalMap,
    twoDimOdometer_isCylinderEquicontinuous,
    twoDimOdometer_not_isCylinderSensitive⟩

end MetricResults

end ConjugacyAndMainTheorems

end Papers.arxiv_2605_22762
