module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hongyu Cheng, Amitabh Basu, "Theoretical
   Challenges in Learning for Branch-and-Cut", arXiv:2601.23249 (v1),
   https://arxiv.org/abs/2601.23249. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_23249.BranchAndBound

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Packing Instance Family and Block-Separable B&B Infrastructure

This module formalizes the binary packing instance family $I_n$ (together with its objective-scaled
variant $\widetilde I_n(\alpha)$), the auxiliary triangle-packing polyhedron lemma, and complete
block-separability of B&B node regions, LP values, candidate branching variables, child
feasibility, and bound improvements from Section 5.2.1 of Hongyu Cheng and Amitabh Basu,
*Theoretical Challenges in Learning for Branch-and-Cut* (`arXiv:2601.23249v1`), in Lean with
standard axioms.

## Main declarations

- `Papers.arxiv_2601_23249.trianglePackSet`, `triangle_pack`: auxiliary triangle-packing LP
  over $Y(t)$ ($t \in [0, 2]$) with maximum $10 t$ uniquely attained at $(t/2, t/2, t/2)$.
- `Papers.arxiv_2601_23249.MILPInstance.IsBinaryPackingInstance`, `packingParam`, `varB`, `varP`,
  `varY1`, `varY2`, `varY3`, `blockVar`, `packingBlockSet`, `packingBlockObj`,
  `scaledPackingInstance`, `packingInstance`: packing gadget family and coordinate API.
- `Papers.arxiv_2601_23249.blockNodeRegion`, `blockLPVal`, `blockOptSet`, `IsFreeBlock`,
  `mem_region_scaledPackingInstance_iff`, `lpVal_scaledPackingInstance_eq`,
  `mem_lpOptSet_scaledPackingInstance_iff`, `both_children_nonempty_scaledPackingInstance`,
  `lpImprovement0_scaledPackingInstance_eq`, `lpImprovement1_scaledPackingInstance_eq`:
  block-separability, child feasibility, and single-block bound-improvement reductions.

## Source correspondence

- , :
  `MILPInstance.IsBinaryPackingInstance`.
- , –: `packingParam`, `varB`, `varP`,
  `varY1`, `varY2`, `varY3`, `blockVar`, `packingBlockSet`, `packingBlockObj`,
  `scaledPackingInstance`, `packingInstance`.
- : `trianglePackSet`, `triangle_pack`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped Matrix

namespace Papers.arxiv_2601_23249

/-! ### 1. Auxiliary Triangle-Packing Polyhedron -/

/-- The three-variable triangle-packing polyhedron
$Y(t) = \{\mathbf{y} \in [0, 1]^3 \mid y_1 + y_2 \le t,\; y_1 + y_3 \le t,\; y_2 + y_3 \le t\}$. -/
def trianglePackSet (t : ℝ) : Set (Fin 3 → ℝ) :=
  {y | Optimization.IsUnitIntervalVec y ∧ y 0 + y 1 ≤ t ∧ y 0 + y 2 ≤ t ∧ y 1 + y 2 ≤ t}

lemma trianglePackSet_def (t : ℝ) :
    trianglePackSet t =
      {y | Optimization.IsUnitIntervalVec y ∧ y 0 + y 1 ≤ t ∧ y 0 + y 2 ≤ t ∧ y 1 + y 2 ≤ t} :=
  rfl

@[simp, grind =]
lemma mem_trianglePackSet_iff {t : ℝ} {y : Fin 3 → ℝ} :
    y ∈ trianglePackSet t ↔
      Optimization.IsUnitIntervalVec y ∧ y 0 + y 1 ≤ t ∧ y 0 + y 2 ≤ t ∧ y 1 + y 2 ≤ t :=
  Iff.rfl

/-- Objective functional $4 y_1 + 8 y_2 + 8 y_3$ on the triangle-packing polyhedron. -/
def trianglePackObj (y : Fin 3 → ℝ) : ℝ :=
  4 * y 0 + 8 * y 1 + 8 * y 2

lemma trianglePackObj_def (y : Fin 3 → ℝ) :
    trianglePackObj y = 4 * y 0 + 8 * y 1 + 8 * y 2 :=
  rfl

/-- For $t \in [0, 2]$, the symmetric point $(t/2, t/2, t/2)$ belongs to `trianglePackSet t`. -/
theorem halfVec_mem_trianglePackSet {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 2) :
    ![t / 2, t / 2, t / 2] ∈ trianglePackSet t := by
  obtain ⟨ht0, ht2⟩ := ht
  refine ⟨fun i ↦ ?_, by dsimp; linarith, by dsimp; linarith, by dsimp; linarith⟩
  fin_cases i <;> exact ⟨by dsimp; linarith, by dsimp; linarith⟩

/-- Every point `y ∈ trianglePackSet t` satisfies `4 * y 0 + 8 * y 1 + 8 * y 2 ≤ 10 * t`. -/
theorem trianglePackObj_le {t : ℝ} {y : Fin 3 → ℝ} (hy : y ∈ trianglePackSet t) :
    4 * y 0 + 8 * y 1 + 8 * y 2 ≤ 10 * t := by
  obtain ⟨_, h01, h02, h12⟩ := hy
  linarith

/-- On `trianglePackSet t`, equality `4 * y 0 + 8 * y 1 + 8 * y 2 = 10 * t` holds if and only if
`y = ![t / 2, t / 2, t / 2]`. -/
theorem trianglePackObj_eq_iff {t : ℝ} {y : Fin 3 → ℝ} (hy : y ∈ trianglePackSet t) :
    4 * y 0 + 8 * y 1 + 8 * y 2 = 10 * t ↔ y = ![t / 2, t / 2, t / 2] := by
  obtain ⟨_, h01, h02, h12⟩ := hy
  constructor
  · intro heq
    have hy0 : y 0 = t / 2 := by linarith
    have hy1 : y 1 = t / 2 := by linarith
    have hy2 : y 2 = t / 2 := by linarith
    ext i
    fin_cases i <;> simp [hy0, hy1, hy2]
  · rintro rfl
    simp
    ring

/-- Auxiliary triangle-packing calculation: for $t \in [0, 2]$, the maximum of
$4 y_1 + 8 y_2 + 8 y_3$ over $Y(t)$ equals $10 t$ and is uniquely attained at
$(t/2, t/2, t/2)$. -/
theorem triangle_pack {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 2) :
    ![t / 2, t / 2, t / 2] ∈ trianglePackSet t ∧
      (∀ y ∈ trianglePackSet t, 4 * y 0 + 8 * y 1 + 8 * y 2 ≤ 10 * t) ∧
      (∀ y ∈ trianglePackSet t,
        4 * y 0 + 8 * y 1 + 8 * y 2 = 10 * t ↔ y = ![t / 2, t / 2, t / 2]) ∧
      sSup ((fun y ↦ 4 * y 0 + 8 * y 1 + 8 * y 2) '' trianglePackSet t) = 10 * t := by
  have hmem := halfVec_mem_trianglePackSet ht
  refine ⟨hmem, fun y hy ↦ trianglePackObj_le hy, fun y hy ↦ trianglePackObj_eq_iff hy, ?_⟩
  apply le_antisymm
  · refine csSup_le ⟨10 * t, ![t / 2, t / 2, t / 2], hmem, by simp; ring⟩ ?_
    rintro _ ⟨y, hy, rfl⟩
    exact trianglePackObj_le hy
  · refine le_csSup ⟨10 * t, ?_⟩ ⟨![t / 2, t / 2, t / 2], hmem, by simp; ring⟩
    rintro _ ⟨y, hy, rfl⟩
    exact trianglePackObj_le hy

/-! ### 2. Binary Packing MILPs and the $n$-Block Packing Gadget Family -/

namespace MILPInstance

/-- A MILP instance `I` is a binary packing instance if it is a pure $0$--$1$ MILP with nonnegative
objective vector whose LP relaxation takes the packing form
$\{\mathbf{x} \in [0, 1]^n \mid A_p \mathbf{x} \le \mathbf{b}_p\}$ for some nonnegative matrix
$A_p \ge 0$ and nonnegative right-hand side $\mathbf{b}_p \ge 0$. -/
def IsBinaryPackingInstance {m n : ℕ} (I : MILPInstance m n) : Prop :=
  I.IsBinaryMILP ∧ (∀ j, 0 ≤ I.c j) ∧
    ∃ (mp : ℕ) (Ap : Matrix (Fin mp) (Fin n) ℝ) (bp : Fin mp → ℝ),
      (∀ r j, 0 ≤ Ap r j) ∧ (∀ r, 0 ≤ bp r) ∧
      I.lpRegion = Ap.halfspacePolyhedron bp ∩ Set.Icc 0 1

lemma isBinaryPackingInstance_def {m n : ℕ} (I : MILPInstance m n) :
    I.IsBinaryPackingInstance =
      (I.IsBinaryMILP ∧ (∀ j, 0 ≤ I.c j) ∧
        ∃ (mp : ℕ) (Ap : Matrix (Fin mp) (Fin n) ℝ) (bp : Fin mp → ℝ),
          (∀ r j, 0 ≤ Ap r j) ∧ (∀ r, 0 ≤ bp r) ∧
          I.lpRegion = Ap.halfspacePolyhedron bp ∩ Set.Icc 0 1) :=
  rfl

@[simp, grind =]
lemma isBinaryPackingInstance_iff {m n : ℕ} {I : MILPInstance m n} :
    I.IsBinaryPackingInstance ↔
      I.IsBinaryMILP ∧ (∀ j, 0 ≤ I.c j) ∧
        ∃ (mp : ℕ) (Ap : Matrix (Fin mp) (Fin n) ℝ) (bp : Fin mp → ℝ),
          (∀ r j, 0 ≤ Ap r j) ∧ (∀ r, 0 ≤ bp r) ∧
          I.lpRegion = Ap.halfspacePolyhedron bp ∩ Set.Icc 0 1 :=
  Iff.rfl

/-- Every binary packing instance is downward closed inside the nonnegative orthant: if
`0 ≤ y`, `y ≤ x`, and `x ∈ I.lpRegion`, then `y ∈ I.lpRegion`. -/
theorem IsBinaryPackingInstance.downward_closed {m n : ℕ} {I : MILPInstance m n}
    (hPack : I.IsBinaryPackingInstance) {x y : Fin n → ℝ}
    (hy0 : 0 ≤ y) (hyx : y ≤ x) (hx : x ∈ I.lpRegion) : y ∈ I.lpRegion := by
  obtain ⟨_, _, mp, Ap, bp, hAp, _, hReg⟩ := hPack
  rw [hReg] at hx ⊢
  refine ⟨fun r ↦ ?_, hy0, hyx.trans hx.2.2⟩
  have hle : (Ap *ᵥ y) r ≤ (Ap *ᵥ x) r := by
    simp only [Matrix.mulVec, dotProduct]
    exact Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (hyx j) (hAp r j)
  exact hle.trans (hx.1 r)

/-- The zero vector is LP-feasible (and MIP-feasible) for every binary packing instance. -/
theorem IsBinaryPackingInstance.zero_mem_lpRegion {m n : ℕ} {I : MILPInstance m n}
    (hPack : I.IsBinaryPackingInstance) : (0 : Fin n → ℝ) ∈ I.lpRegion := by
  obtain ⟨_, _, mp, Ap, bp, _, hbp, hReg⟩ := hPack
  rw [hReg]
  refine ⟨fun r ↦ by simp [hbp r], le_rfl, fun _ ↦ zero_le_one⟩

end MILPInstance

/-- Objective parameter $M = 7n + 8$ of the $n$-block binary packing instance $I_n$. -/
def packingParam (n : ℕ) : ℝ :=
  7 * (n : ℝ) + 8

lemma packingParam_def (n : ℕ) : packingParam n = 7 * (n : ℝ) + 8 := rfl

theorem eight_le_packingParam (n : ℕ) : 8 ≤ packingParam n := by
  rw [packingParam_def]
  have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  linarith

theorem packingParam_pos (n : ℕ) : 0 < packingParam n :=
  lt_of_lt_of_le (by norm_num) (eight_le_packingParam n)

theorem packingParam_add_twenty_seven_pos (n : ℕ) : 0 < packingParam n + 27 := by
  linarith [eight_le_packingParam n]

theorem fifteen_le_packingParam {n : ℕ} (hn : 1 ≤ n) : 15 ≤ packingParam n := by
  have hn' : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  rw [packingParam_def]
  linarith

lemma blockVar_lt_five_mul {n : ℕ} (i : Fin n) (r : Fin 5) :
    r.val * n + i.val < 5 * n := by
  have hi : i.val < n := i.isLt
  have hr : r.val + 1 ≤ 5 := r.isLt
  have hmul : r.val * n + n ≤ 5 * n := by
    calc
      r.val * n + n = (r.val + 1) * n := by ring
      _ ≤ 5 * n := Nat.mul_le_mul_right n hr
  omega

/-- Variable index of $b_i$ in $\mathrm{Fin}(5n)$ under the ordering
$(b_1, \dots, b_n, p_1, \dots, p_n, y_{1,1}, \dots, y_{n,1}, y_{1,2}, \dots, y_{n,2},
y_{1,3}, \dots, y_{n,3})$. -/
def varB {n : ℕ} (i : Fin n) : Fin (5 * n) :=
  ⟨i.val, by omega⟩

/-- Variable index of $p_i$ in $\mathrm{Fin}(5n)$. -/
def varP {n : ℕ} (i : Fin n) : Fin (5 * n) :=
  ⟨n + i.val, by omega⟩

/-- Variable index of $y_{i,1}$ in $\mathrm{Fin}(5n)$. -/
def varY1 {n : ℕ} (i : Fin n) : Fin (5 * n) :=
  ⟨2 * n + i.val, by omega⟩

/-- Variable index of $y_{i,2}$ in $\mathrm{Fin}(5n)$. -/
def varY2 {n : ℕ} (i : Fin n) : Fin (5 * n) :=
  ⟨3 * n + i.val, by omega⟩

/-- Variable index of $y_{i,3}$ in $\mathrm{Fin}(5n)$. -/
def varY3 {n : ℕ} (i : Fin n) : Fin (5 * n) :=
  ⟨4 * n + i.val, by omega⟩

/-- Unified coordinate index for role `r : Fin 5` (`0 = b`, `1 = p`, `2 = y₁`, `3 = y₂`, `4 = y₃`)
of block `i : Fin n` inside `Fin (5 * n)`. -/
def blockVar {n : ℕ} (i : Fin n) (r : Fin 5) : Fin (5 * n) :=
  ⟨r.val * n + i.val, blockVar_lt_five_mul i r⟩

@[simp] lemma val_varB {n : ℕ} (i : Fin n) : (varB i).val = i.val := rfl
@[simp] lemma val_varP {n : ℕ} (i : Fin n) : (varP i).val = n + i.val := rfl
@[simp] lemma val_varY1 {n : ℕ} (i : Fin n) : (varY1 i).val = 2 * n + i.val := rfl
@[simp] lemma val_varY2 {n : ℕ} (i : Fin n) : (varY2 i).val = 3 * n + i.val := rfl
@[simp] lemma val_varY3 {n : ℕ} (i : Fin n) : (varY3 i).val = 4 * n + i.val := rfl
@[simp] lemma val_blockVar {n : ℕ} (i : Fin n) (r : Fin 5) :
    (blockVar i r).val = r.val * n + i.val := rfl

@[simp] lemma blockVar_zero {n : ℕ} (i : Fin n) : blockVar i 0 = varB i := by ext; simp
@[simp] lemma blockVar_one {n : ℕ} (i : Fin n) : blockVar i 1 = varP i := by ext; simp
@[simp] lemma blockVar_two {n : ℕ} (i : Fin n) : blockVar i 2 = varY1 i := by ext; simp
@[simp] lemma blockVar_three {n : ℕ} (i : Fin n) : blockVar i 3 = varY2 i := by ext; simp
@[simp] lemma blockVar_four {n : ℕ} (i : Fin n) : blockVar i 4 = varY3 i := by ext; simp

/-- Block index `j % n` of a global variable `j : Fin (5 * n)`. -/
def blockOfVar {n : ℕ} (j : Fin (5 * n)) : Fin n :=
  ⟨j.val % n, Nat.mod_lt _ (by have := j.isLt; omega)⟩

/-- Role index `j / n : Fin 5` of a global variable `j : Fin (5 * n)`. -/
def roleOfVar {n : ℕ} (j : Fin (5 * n)) : Fin 5 :=
  ⟨j.val / n, Nat.div_lt_of_lt_mul (by have := j.isLt; omega)⟩

@[simp]
lemma blockOfVar_blockVar {n : ℕ} (i : Fin n) (r : Fin 5) :
    blockOfVar (blockVar i r) = i := by
  ext; simp only [blockOfVar, val_blockVar]; rw [Nat.mul_add_mod_of_lt i.isLt]

@[simp]
lemma roleOfVar_blockVar {n : ℕ} (i : Fin n) (r : Fin 5) :
    roleOfVar (blockVar i r) = r := by
  have hn : 0 < n := Nat.zero_lt_of_lt i.isLt
  ext; simp only [roleOfVar, val_blockVar]
  rw [Nat.add_comm, Nat.add_mul_div_right _ _ hn, Nat.div_eq_of_lt i.isLt, zero_add]

@[simp]
lemma blockVar_blockOfVar_roleOfVar {n : ℕ} (j : Fin (5 * n)) :
    blockVar (blockOfVar j) (roleOfVar j) = j := by
  ext; simp only [val_blockVar, blockOfVar, roleOfVar]; rw [mul_comm, Nat.div_add_mod j.val n]

/-- Equivalence `(Fin n × Fin 5) ≃ Fin (5 * n)` given by `blockVar`. -/
def blockVarEquiv (n : ℕ) : (Fin n × Fin 5) ≃ Fin (5 * n) where
  toFun p := blockVar p.1 p.2
  invFun j := (blockOfVar j, roleOfVar j)
  left_inv p := Prod.ext (blockOfVar_blockVar p.1 p.2) (roleOfVar_blockVar p.1 p.2)
  right_inv j := blockVar_blockOfVar_roleOfVar j

@[simp] lemma blockVarEquiv_apply {n : ℕ} (p : Fin n × Fin 5) :
    blockVarEquiv n p = blockVar p.1 p.2 := rfl
@[simp] lemma blockVarEquiv_symm_apply {n : ℕ} (j : Fin (5 * n)) :
    (blockVarEquiv n).symm j = (blockOfVar j, roleOfVar j) := rfl

theorem blockVar_injective {n : ℕ} :
    Function.Injective (fun p : Fin n × Fin 5 ↦ blockVar p.1 p.2) :=
  (blockVarEquiv n).injective

@[simp] theorem blockVar_inj {n : ℕ} {i₁ i₂ : Fin n} {r₁ r₂ : Fin 5} :
    blockVar i₁ r₁ = blockVar i₂ r₂ ↔ i₁ = i₂ ∧ r₁ = r₂ := by
  change blockVarEquiv n (i₁, r₁) = blockVarEquiv n (i₂, r₂) ↔ _
  rw [(blockVarEquiv n).injective.eq_iff, Prod.mk.injEq]

@[simp] theorem varB_inj {n : ℕ} {i j : Fin n} : varB i = varB j ↔ i = j := by
  simp [← blockVar_zero]
@[simp] theorem varP_inj {n : ℕ} {i j : Fin n} : varP i = varP j ↔ i = j := by
  simp [← blockVar_one]
@[simp] theorem varY1_inj {n : ℕ} {i j : Fin n} : varY1 i = varY1 j ↔ i = j := by
  simp [← blockVar_two]
@[simp] theorem varY2_inj {n : ℕ} {i j : Fin n} : varY2 i = varY2 j ↔ i = j := by
  simp [← blockVar_three]
@[simp] theorem varY3_inj {n : ℕ} {i j : Fin n} : varY3 i = varY3 j ↔ i = j := by
  simp [← blockVar_four]

theorem blockVar_lt_blockVar_of_role_lt {n : ℕ} (i j : Fin n) {r₁ r₂ : Fin 5} (hr : r₁ < r₂) :
    blockVar i r₁ < blockVar j r₂ := by
  have hi := i.isLt; have hj := j.isLt; have hr' : r₁.val + 1 ≤ r₂.val := hr
  have hmul : (r₁.val + 1) * n ≤ r₂.val * n := Nat.mul_le_mul_right n hr'
  change (blockVar i r₁).val < (blockVar j r₂).val
  rw [val_blockVar, val_blockVar]; linarith

@[simp] theorem varB_lt_varB_iff {n : ℕ} {i j : Fin n} : varB i < varB j ↔ i < j := Iff.rfl
@[simp] theorem varY1_lt_varY1_iff {n : ℕ} {i j : Fin n} : varY1 i < varY1 j ↔ i < j := by
  change (varY1 i).val < (varY1 j).val ↔ i.val < j.val; simp

theorem varB_lt_varP {n : ℕ} (i j : Fin n) : varB i < varP j := by
  simpa using blockVar_lt_blockVar_of_role_lt i j (show (0 : Fin 5) < 1 by decide)
theorem varP_lt_varY1 {n : ℕ} (i j : Fin n) : varP i < varY1 j := by
  simpa using blockVar_lt_blockVar_of_role_lt i j (show (1 : Fin 5) < 2 by decide)
theorem varY1_lt_varY2 {n : ℕ} (i j : Fin n) : varY1 i < varY2 j := by
  simpa using blockVar_lt_blockVar_of_role_lt i j (show (2 : Fin 5) < 3 by decide)
theorem varY2_lt_varY3 {n : ℕ} (i j : Fin n) : varY2 i < varY3 j := by
  simpa using blockVar_lt_blockVar_of_role_lt i j (show (3 : Fin 5) < 4 by decide)
theorem varB_lt_varY1 {n : ℕ} (i j : Fin n) : varB i < varY1 j :=
  (varB_lt_varP i i).trans (varP_lt_varY1 i j)
theorem varB_lt_varY2 {n : ℕ} (i j : Fin n) : varB i < varY2 j :=
  (varB_lt_varY1 i i).trans (varY1_lt_varY2 i j)
theorem varB_lt_varY3 {n : ℕ} (i j : Fin n) : varB i < varY3 j :=
  (varB_lt_varY2 i i).trans (varY2_lt_varY3 i j)
theorem varB_ne_varY1 {n : ℕ} (i j : Fin n) : varB i ≠ varY1 j := (varB_lt_varY1 i j).ne

@[simp] lemma blockOfVar_varB {n : ℕ} (i : Fin n) : blockOfVar (varB i) = i := by
  rw [← blockVar_zero, blockOfVar_blockVar]
@[simp] lemma blockOfVar_varP {n : ℕ} (i : Fin n) : blockOfVar (varP i) = i := by
  rw [← blockVar_one, blockOfVar_blockVar]
@[simp] lemma blockOfVar_varY1 {n : ℕ} (i : Fin n) : blockOfVar (varY1 i) = i := by
  rw [← blockVar_two, blockOfVar_blockVar]
@[simp] lemma blockOfVar_varY2 {n : ℕ} (i : Fin n) : blockOfVar (varY2 i) = i := by
  rw [← blockVar_three, blockOfVar_blockVar]
@[simp] lemma blockOfVar_varY3 {n : ℕ} (i : Fin n) : blockOfVar (varY3 i) = i := by
  rw [← blockVar_four, blockOfVar_blockVar]
@[simp] lemma roleOfVar_varB {n : ℕ} (i : Fin n) : roleOfVar (varB i) = 0 := by
  rw [← blockVar_zero, roleOfVar_blockVar]
@[simp] lemma roleOfVar_varP {n : ℕ} (i : Fin n) : roleOfVar (varP i) = 1 := by
  rw [← blockVar_one, roleOfVar_blockVar]
@[simp] lemma roleOfVar_varY1 {n : ℕ} (i : Fin n) : roleOfVar (varY1 i) = 2 := by
  rw [← blockVar_two, roleOfVar_blockVar]
@[simp] lemma roleOfVar_varY2 {n : ℕ} (i : Fin n) : roleOfVar (varY2 i) = 3 := by
  rw [← blockVar_three, roleOfVar_blockVar]
@[simp] lemma roleOfVar_varY3 {n : ℕ} (i : Fin n) : roleOfVar (varY3 i) = 4 := by
  rw [← blockVar_four, roleOfVar_blockVar]

/-- Extraction of block `i`'s 5-vector `(b_i, p_i, y_{i,1}, y_{i,2}, y_{i,3})` from a global
vector `x : Fin (5 * n) → ℝ`. -/
def blockSlice {n : ℕ} (x : Fin (5 * n) → ℝ) (i : Fin n) : Fin 5 → ℝ :=
  fun r ↦ x (blockVar i r)

/-- Assembly of a global vector `Fin (5 * n) → ℝ` from per-block 5-vectors
`u : Fin n → Fin 5 → ℝ`. -/
def assembleBlocks {n : ℕ} (u : Fin n → Fin 5 → ℝ) : Fin (5 * n) → ℝ :=
  fun j ↦ u (blockOfVar j) (roleOfVar j)

@[simp]
lemma blockSlice_apply {n : ℕ} (x : Fin (5 * n) → ℝ) (i : Fin n) (r : Fin 5) :
    blockSlice x i r = x (blockVar i r) := rfl

@[simp]
lemma assembleBlocks_blockVar {n : ℕ} (u : Fin n → Fin 5 → ℝ) (i : Fin n) (r : Fin 5) :
    assembleBlocks u (blockVar i r) = u i r := by
  simp [assembleBlocks]

@[simp]
lemma blockSlice_assembleBlocks {n : ℕ} (u : Fin n → Fin 5 → ℝ) (i : Fin n) :
    blockSlice (assembleBlocks u) i = u i := by
  ext r; simp

@[simp]
lemma assembleBlocks_blockSlice {n : ℕ} (x : Fin (5 * n) → ℝ) :
    assembleBlocks (blockSlice x) = x := by
  ext j; simp [assembleBlocks, blockSlice]

theorem assembleBlocks_injective {n : ℕ} :
    Function.Injective (assembleBlocks (n := n)) := by
  intro u₁ u₂ h
  ext i r
  simpa using congr_fun h (blockVar i r)

/-- Single-block LP relaxation polytope in $[0, 1]^5$ with coordinates $(b, p, y_1, y_2, y_3)$:
$2b + p \le 2$, $b + y_1 + y_2 \le 2$, $b + y_1 + y_3 \le 2$, $b + y_2 + y_3 \le 2$. -/
def packingBlockSet : Set (Fin 5 → ℝ) :=
  {u | Optimization.IsUnitIntervalVec u ∧
    2 * u 0 + u 1 ≤ 2 ∧
    u 0 + u 2 + u 3 ≤ 2 ∧
    u 0 + u 2 + u 4 ≤ 2 ∧
    u 0 + u 3 + u 4 ≤ 2}

lemma packingBlockSet_def :
    packingBlockSet =
      {u | Optimization.IsUnitIntervalVec u ∧
        2 * u 0 + u 1 ≤ 2 ∧
        u 0 + u 2 + u 3 ≤ 2 ∧
        u 0 + u 2 + u 4 ≤ 2 ∧
        u 0 + u 3 + u 4 ≤ 2} :=
  rfl

@[simp, grind =]
lemma mem_packingBlockSet_iff {u : Fin 5 → ℝ} :
    u ∈ packingBlockSet ↔
      Optimization.IsUnitIntervalVec u ∧
        2 * u 0 + u 1 ≤ 2 ∧
        u 0 + u 2 + u 3 ≤ 2 ∧
        u 0 + u 2 + u 4 ≤ 2 ∧
        u 0 + u 3 + u 4 ≤ 2 :=
  Iff.rfl

/-- Single-block objective vector `(24, M, 4, 8, 8)` corresponding to
$24 b + M p + 4 y_1 + 8 y_2 + 8 y_3$. -/
def packingBlockObj (M : ℝ) : Fin 5 → ℝ :=
  ![24, M, 4, 8, 8]

lemma packingBlockObj_def (M : ℝ) : packingBlockObj M = ![24, M, 4, 8, 8] := rfl

theorem packingBlockObj_dotProduct (M : ℝ) (u : Fin 5 → ℝ) :
    packingBlockObj M ⬝ᵥ u = 24 * u 0 + M * u 1 + 4 * u 2 + 8 * u 3 + 8 * u 4 := by
  simp [packingBlockObj, Fin.sum_univ_five, dotProduct]

theorem packingBlockSet_subset_Icc : packingBlockSet ⊆ Set.Icc (0 : Fin 5 → ℝ) 1 :=
  fun _ hu ↦ ⟨fun r ↦ (hu.1 r).1, fun r ↦ (hu.1 r).2⟩

theorem isBounded_packingBlockSet : Bornology.IsBounded packingBlockSet :=
  isCompact_Icc.isBounded.subset packingBlockSet_subset_Icc

theorem isClosed_packingBlockSet : IsClosed packingBlockSet := by
  have hEq : packingBlockSet =
      (⋂ r : Fin 5, {u : Fin 5 → ℝ | 0 ≤ u r} ∩ {u : Fin 5 → ℝ | u r ≤ 1}) ∩
      ({u : Fin 5 → ℝ | 2 * u 0 + u 1 ≤ 2} ∩
        ({u : Fin 5 → ℝ | u 0 + u 2 + u 3 ≤ 2} ∩
          ({u : Fin 5 → ℝ | u 0 + u 2 + u 4 ≤ 2} ∩
            {u : Fin 5 → ℝ | u 0 + u 3 + u 4 ≤ 2}))) := by
    ext u
    simp [mem_packingBlockSet_iff, Optimization.isUnitIntervalVec_iff]
  rw [hEq]
  refine IsClosed.inter (isClosed_iInter fun r ↦ IsClosed.inter
    (isClosed_le continuous_const (continuous_apply r))
    (isClosed_le (continuous_apply r) continuous_const)) ?_
  refine IsClosed.inter (isClosed_le (by fun_prop) continuous_const) ?_
  refine IsClosed.inter (isClosed_le (by fun_prop) continuous_const) ?_
  exact IsClosed.inter (isClosed_le (by fun_prop) continuous_const)
    (isClosed_le (by fun_prop) continuous_const)

theorem isCompact_packingBlockSet : IsCompact packingBlockSet :=
  IsCompact.of_isClosed_subset isCompact_Icc isClosed_packingBlockSet packingBlockSet_subset_Icc

/-- Matrix of the 4 packing inequalities for a single block:
$2 u_0 + u_1 \le 2$, $u_0 + u_2 + u_3 \le 2$, $u_0 + u_2 + u_4 \le 2$, $u_0 + u_3 + u_4 \le 2$. -/
def singleBlockPackMatrix : Matrix (Fin 4) (Fin 5) ℝ :=
  Matrix.of ![![2, 1, 0, 0, 0],
    ![1, 0, 1, 1, 0],
    ![1, 0, 1, 0, 1],
    ![1, 0, 0, 1, 1]]

/-- Matrix of all 14 linear inequalities (4 packing + 5 upper bounds + 5 lower bounds) for a
single block. -/
def singleBlockFullMatrix : Matrix (Fin 14) (Fin 5) ℝ :=
  fun q r ↦
    if h4 : q.val < 4 then
      singleBlockPackMatrix ⟨q.val, h4⟩ r
    else if q.val < 9 then
      if r.val = q.val - 4 then 1 else 0
    else
      if r.val = q.val - 9 then -1 else 0

/-- Right-hand side vector for all 14 linear inequalities of a single block. -/
def singleBlockFullRHS : Fin 14 → ℝ :=
  fun q ↦ if q.val < 4 then 2 else if q.val < 9 then 1 else 0

private lemma singleBlockFull_iff (u : Fin 5 → ℝ) :
    (∀ q : Fin 14, (∑ r : Fin 5, singleBlockFullMatrix q r * u r) ≤ singleBlockFullRHS q) ↔
      u ∈ packingBlockSet := by
  constructor
  · intro h
    have h0 := h ⟨0, by omega⟩; have h1 := h ⟨1, by omega⟩
    have h2 := h ⟨2, by omega⟩; have h3 := h ⟨3, by omega⟩
    have hu0 := h ⟨4, by omega⟩; have hu1 := h ⟨5, by omega⟩
    have hu2 := h ⟨6, by omega⟩; have hu3 := h ⟨7, by omega⟩
    have hu4 := h ⟨8, by omega⟩; have hl0 := h ⟨9, by omega⟩
    have hl1 := h ⟨10, by omega⟩; have hl2 := h ⟨11, by omega⟩
    have hl3 := h ⟨12, by omega⟩; have hl4 := h ⟨13, by omega⟩
    simp only [singleBlockFullMatrix, singleBlockPackMatrix, Matrix.of_apply, singleBlockFullRHS,
      Fin.sum_univ_five] at h0 h1 h2 h3 hu0 hu1 hu2 hu3 hu4 hl0 hl1 hl2 hl3 hl4
    norm_num at h0 h1 h2 h3 hu0 hu1 hu2 hu3 hu4 hl0 hl1 hl2 hl3 hl4
    refine ⟨fun r ↦ ?_, by linarith, by linarith, by linarith, by linarith⟩
    fin_cases r <;> simp <;> constructor <;> linarith
  · rintro ⟨hunit, hc1, hc2, hc3, hc4⟩ q
    have u0 := hunit 0; have u1 := hunit 1; have u2 := hunit 2
    have u3 := hunit 3; have u4 := hunit 4
    fin_cases q <;>
      simp only [singleBlockFullMatrix, singleBlockPackMatrix, Matrix.of_apply, singleBlockFullRHS,
        Fin.sum_univ_five] <;>
      norm_num <;> linarith

/-- Global constraint matrix `Matrix (Fin (14 * n)) (Fin (5 * n)) ℝ` placing the 14 single-block
inequalities on each of the `n` blocks. -/
def packingConstraintMatrix (n : ℕ) : Matrix (Fin (14 * n)) (Fin (5 * n)) ℝ :=
  fun row col ↦
    let i : Fin n := ⟨row.val / 14, Nat.div_lt_of_lt_mul (by have := row.isLt; omega)⟩
    let q : Fin 14 := ⟨row.val % 14, Nat.mod_lt _ (by omega)⟩
    if blockOfVar col = i then singleBlockFullMatrix q (roleOfVar col) else 0

/-- Global right-hand side vector `Fin (14 * n) → ℝ` for `packingConstraintMatrix n`. -/
def packingConstraintRHS (n : ℕ) : Fin (14 * n) → ℝ :=
  fun row ↦ singleBlockFullRHS ⟨row.val % 14, Nat.mod_lt _ (by omega)⟩

/-- Unscaled global objective vector `Fin (5 * n) → ℝ` assigning `(24, M, 4, 8, 8)` with
`M = packingParam n` to each block. -/
def packingObjVec (n : ℕ) : Fin (5 * n) → ℝ :=
  fun col ↦ packingBlockObj (packingParam n) (roleOfVar col)

/-- Objective-scaled $n$-block binary packing MILP instance $\widetilde I_n(\alpha)$ with $14n$
linear constraints, $5n$ binary variables, and objective $\alpha \mathbf{c}$. -/
def scaledPackingInstance (n : ℕ) (α : ℝ) : MILPInstance (14 * n) (5 * n) where
  A := packingConstraintMatrix n
  b := packingConstraintRHS n
  c := α • packingObjVec n
  n₁ := 5 * n

/-- The canonical $n$-block binary packing MILP instance $I_n = \widetilde I_n(1)$ with parameter
$M = 7n + 8$. -/
def packingInstance (n : ℕ) : MILPInstance (14 * n) (5 * n) :=
  scaledPackingInstance n 1

lemma packingInstance_def (n : ℕ) : packingInstance n = scaledPackingInstance n 1 := rfl

@[simp]
lemma scaledPackingInstance_A (n : ℕ) (α : ℝ) :
    (scaledPackingInstance n α).A = packingConstraintMatrix n := rfl

@[simp]
lemma scaledPackingInstance_b (n : ℕ) (α : ℝ) :
    (scaledPackingInstance n α).b = packingConstraintRHS n := rfl

@[simp]
lemma scaledPackingInstance_c (n : ℕ) (α : ℝ) :
    (scaledPackingInstance n α).c = α • packingObjVec n := rfl

@[simp]
lemma scaledPackingInstance_n₁ (n : ℕ) (α : ℝ) :
    (scaledPackingInstance n α).n₁ = 5 * n := rfl

@[simp]
lemma intVarSet_scaledPackingInstance (n : ℕ) (α : ℝ) :
    (scaledPackingInstance n α).intVarSet = Set.univ :=
  MILPInstance.intVarSet_eq_univ_of_le le_rfl

/-- Sum over `Fin (5 * n)` decomposes into `∑ i : Fin n, ∑ r : Fin 5` via `blockVar`. -/
theorem sum_fin_five_mul {n : ℕ} {M : Type*} [AddCommMonoid M] (f : Fin (5 * n) → M) :
    ∑ j : Fin (5 * n), f j = ∑ i : Fin n, ∑ r : Fin 5, f (blockVar i r) := by
  rw [← (blockVarEquiv n).sum_comp, Fintype.sum_prod_type]
  rfl

/-- The objective of `scaledPackingInstance n α` decomposes across blocks as
`α * ∑ i : Fin n, packingBlockObj (packingParam n) ⬝ᵥ blockSlice x i`. -/
theorem scaledPackingInstance_obj_eq (n : ℕ) (α : ℝ) (x : Fin (5 * n) → ℝ) :
    (scaledPackingInstance n α).c ⬝ᵥ x =
      α * ∑ i : Fin n, packingBlockObj (packingParam n) ⬝ᵥ blockSlice x i := by
  simp only [scaledPackingInstance_c, dotProduct, Pi.smul_apply, smul_eq_mul, mul_assoc]
  rw [← Finset.mul_sum, sum_fin_five_mul]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp [packingObjVec, blockSlice]

private lemma row_lt_mul {n k : ℕ} (i : Fin n) (q : Fin k) :
    i.val * k + q.val < k * n := by
  have hi : i.val + 1 ≤ n := i.isLt
  have hq : q.val < k := q.isLt
  have hmul : (i.val + 1) * k ≤ n * k := Nat.mul_le_mul_right k hi
  have hcomm : n * k = k * n := mul_comm n k
  have hadd : i.val * k + k ≤ k * n := by linarith [show (i.val + 1) * k = i.val * k + k by ring]
  omega

private lemma mulVec_packingConstraintMatrix (n : ℕ) (x : Fin (5 * n) → ℝ) (i : Fin n)
    (q : Fin 14) :
    (packingConstraintMatrix n *ᵥ x) ⟨i.val * 14 + q.val, row_lt_mul i q⟩ =
      ∑ r : Fin 5, singleBlockFullMatrix q r * blockSlice x i r := by
  have hdiv : (i.val * 14 + q.val) / 14 = i.val := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt q.isLt, zero_add]
  have hmod : (i.val * 14 + q.val) % 14 = q.val := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt q.isLt]
  simp only [Matrix.mulVec, dotProduct, sum_fin_five_mul, packingConstraintMatrix]
  rw [Finset.sum_eq_single i]
  · simp [hdiv, hmod, blockSlice]
  · intro i' _ hne
    have hfin : (⟨(i.val * 14 + q.val) / 14,
        Nat.div_lt_of_lt_mul (by have := row_lt_mul i q; omega)⟩ : Fin n) = i :=
      Fin.ext hdiv
    simp [hfin, hne]
  · intro hi
    exact False.elim (hi (Finset.mem_univ i))

/-- Exact blockwise characterization of `(scaledPackingInstance n α).lpRegion`: a vector `x` is
LP-feasible iff `blockSlice x i ∈ packingBlockSet` for every block `i : Fin n`. -/
theorem mem_lpRegion_scaledPackingInstance_iff {n : ℕ} {α : ℝ} {x : Fin (5 * n) → ℝ} :
    x ∈ (scaledPackingInstance n α).lpRegion ↔ ∀ i : Fin n, blockSlice x i ∈ packingBlockSet := by
  rw [MILPInstance.mem_lpRegion_iff]
  constructor
  · intro hx i
    rw [← singleBlockFull_iff]
    intro q
    let row : Fin (14 * n) := ⟨i.val * 14 + q.val, row_lt_mul i q⟩
    have hrow := hx row
    have hmod : row.val % 14 = q.val := by
      dsimp [row]; rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt q.isLt]
    simpa [row, packingConstraintRHS, hmod, mulVec_packingConstraintMatrix] using hrow
  · intro hx row
    let i : Fin n := ⟨row.val / 14, Nat.div_lt_of_lt_mul (by have := row.isLt; omega)⟩
    let q : Fin 14 := ⟨row.val % 14, Nat.mod_lt _ (by omega)⟩
    have hrowVal : row.val = i.val * 14 + q.val := by
      dsimp [i, q]; linarith [Nat.div_add_mod row.val 14]
    have hrowEq : row = ⟨i.val * 14 + q.val, row_lt_mul i q⟩ := Fin.ext hrowVal
    rw [hrowEq]
    have hq := (singleBlockFull_iff (blockSlice x i)).mpr (hx i) q
    have hmod : (i.val * 14 + q.val) % 14 = q.val := by
      rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt q.isLt]
    simpa [packingConstraintRHS, hmod, mulVec_packingConstraintMatrix] using hq

/-- Scaling the objective leaves `lpRegion` unchanged. -/
@[simp]
theorem lpRegion_scaledPackingInstance_eq (n : ℕ) (α : ℝ) :
    (scaledPackingInstance n α).lpRegion = (packingInstance n).lpRegion := rfl

/-- Scaling the objective leaves `mipRegion` unchanged. -/
@[simp]
theorem mipRegion_scaledPackingInstance_eq (n : ℕ) (α : ℝ) :
    (scaledPackingInstance n α).mipRegion = (packingInstance n).mipRegion := rfl

/-- For every `n` and `α`, `scaledPackingInstance n α` is a pure binary ($0$--$1$) MILP. -/
theorem isBinaryMILP_scaledPackingInstance (n : ℕ) (α : ℝ) :
    (scaledPackingInstance n α).IsBinaryMILP := by
  refine ⟨rfl, fun x hx j ↦ ?_⟩
  have hblk := (mem_lpRegion_scaledPackingInstance_iff.mp hx) (blockOfVar j)
  simpa [blockSlice] using hblk.1 (roleOfVar j)

theorem isBinaryMILP_packingInstance (n : ℕ) : (packingInstance n).IsBinaryMILP :=
  isBinaryMILP_scaledPackingInstance n 1

theorem isZeroOneMILP_scaledPackingInstance (n : ℕ) (α : ℝ) :
    (scaledPackingInstance n α).IsZeroOneMILP :=
  (isBinaryMILP_scaledPackingInstance n α).isZeroOneMILP

theorem isZeroOneMILP_packingInstance (n : ℕ) : (packingInstance n).IsZeroOneMILP :=
  isZeroOneMILP_scaledPackingInstance n 1

/-- Nonnegative $4n \times 5n$ matrix of only the 4 packing constraints per block. -/
private def globalPackOnlyMatrix (n : ℕ) : Matrix (Fin (4 * n)) (Fin (5 * n)) ℝ :=
  fun row col ↦
    let i : Fin n := ⟨row.val / 4, Nat.div_lt_of_lt_mul (by have := row.isLt; omega)⟩
    let q : Fin 4 := ⟨row.val % 4, Nat.mod_lt _ (by omega)⟩
    if blockOfVar col = i then singleBlockPackMatrix q (roleOfVar col) else 0

private lemma singleBlockPack_le_iff (u : Fin 5 → ℝ) :
    (∀ q : Fin 4, (∑ r : Fin 5, singleBlockPackMatrix q r * u r) ≤ 2) ↔
      2 * u 0 + u 1 ≤ 2 ∧ u 0 + u 2 + u 3 ≤ 2 ∧
        u 0 + u 2 + u 4 ≤ 2 ∧ u 0 + u 3 + u 4 ≤ 2 := by
  constructor
  · intro h
    have h0 := h ⟨0, by omega⟩; have h1 := h ⟨1, by omega⟩
    have h2 := h ⟨2, by omega⟩; have h3 := h ⟨3, by omega⟩
    simp only [singleBlockPackMatrix, Matrix.of_apply, Fin.sum_univ_five] at h0 h1 h2 h3
    norm_num at h0 h1 h2 h3
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  · rintro ⟨hc1, hc2, hc3, hc4⟩ q
    fin_cases q <;>
      simp only [singleBlockPackMatrix, Matrix.of_apply, Fin.sum_univ_five] <;>
      norm_num <;> linarith

/-- For `0 ≤ α`, `scaledPackingInstance n α` is a binary packing MILP instance in the canonical
packing form $\max \{\mathbf{c}^\top \mathbf{x} \mid A_p \mathbf{x} \le \mathbf{b}_p,\;
\mathbf{x} \in \{0, 1\}^{5n}\}$ with $A_p \ge 0$, $\mathbf{b}_p \ge 0$, and $\mathbf{c} \ge 0$. -/
theorem isBinaryPackingInstance_scaledPackingInstance (n : ℕ) {α : ℝ} (hα : 0 ≤ α) :
    (scaledPackingInstance n α).IsBinaryPackingInstance := by
  refine ⟨isBinaryMILP_scaledPackingInstance n α, fun j ↦ ?_, 4 * n, globalPackOnlyMatrix n,
    fun _ ↦ 2, fun r j ↦ ?_, fun _ ↦ by norm_num, ?_⟩
  · simp only [scaledPackingInstance_c, Pi.smul_apply, smul_eq_mul, packingObjVec]
    refine mul_nonneg hα ?_
    have hM := (packingParam_pos n).le
    have hrv : ∀ role : Fin 5, 0 ≤ packingBlockObj (packingParam n) role := by
      intro role
      fin_cases role
      · norm_num [packingBlockObj]
      · simpa [packingBlockObj] using hM
      · norm_num [packingBlockObj]
      · norm_num [packingBlockObj]
      · norm_num [packingBlockObj]
    exact hrv (roleOfVar j)
  · simp only [globalPackOnlyMatrix]
    split_ifs with hblk
    · generalize (⟨r.val % 4, Nat.mod_lt _ (by omega)⟩ : Fin 4) = q
      generalize roleOfVar j = role
      fin_cases q <;> fin_cases role <;> simp [singleBlockPackMatrix]
    · exact le_rfl
  · ext x
    rw [mem_lpRegion_scaledPackingInstance_iff]
    simp only [Set.mem_inter_iff, Matrix.mem_halfspacePolyhedron_iff, Set.mem_Icc]
    constructor
    · intro hx
      refine ⟨fun row ↦ ?_, fun j ↦ ?_, fun j ↦ ?_⟩
      · let i : Fin n := ⟨row.val / 4, Nat.div_lt_of_lt_mul (by have := row.isLt; omega)⟩
        let q : Fin 4 := ⟨row.val % 4, Nat.mod_lt _ (by omega)⟩
        have hsum : (globalPackOnlyMatrix n *ᵥ x) row =
            ∑ r : Fin 5, singleBlockPackMatrix q r * blockSlice x i r := by
          simp only [Matrix.mulVec, dotProduct, sum_fin_five_mul, globalPackOnlyMatrix,
            blockOfVar_blockVar, roleOfVar_blockVar]
          rw [Finset.sum_eq_single i]
          · simp [blockSlice, q, i]
          · intro i' _ hne; simp [hne, i]
          · intro hi; exact False.elim (hi (Finset.mem_univ i))
        rw [hsum]
        obtain ⟨_, hc1, hc2, hc3, hc4⟩ := hx i
        exact (singleBlockPack_le_iff (blockSlice x i)).mpr ⟨hc1, hc2, hc3, hc4⟩ q
      · simpa [blockSlice] using ((hx (blockOfVar j)).1 (roleOfVar j)).1
      · simpa [blockSlice] using ((hx (blockOfVar j)).1 (roleOfVar j)).2
    · rintro ⟨hpack, hx0, hx1⟩ i
      have hrow : ∀ q : Fin 4, ∑ r : Fin 5, singleBlockPackMatrix q r * blockSlice x i r ≤ 2 := by
        intro q
        let row : Fin (4 * n) := ⟨i.val * 4 + q.val, row_lt_mul i q⟩
        have hdiv : row.val / 4 = i.val := by
          dsimp [row]; rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega),
            Nat.div_eq_of_lt q.isLt, zero_add]
        have hmod : row.val % 4 = q.val := by
          dsimp [row]; rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt q.isLt]
        have hp := hpack row
        have hsum : (globalPackOnlyMatrix n *ᵥ x) row =
            ∑ r : Fin 5, singleBlockPackMatrix q r * blockSlice x i r := by
          simp only [Matrix.mulVec, dotProduct, sum_fin_five_mul, globalPackOnlyMatrix,
            blockOfVar_blockVar, roleOfVar_blockVar]
          rw [Finset.sum_eq_single i]
          · simp [hdiv, hmod, blockSlice]
          · intro i' _ hne
            have hfin : (⟨row.val / 4,
                Nat.div_lt_of_lt_mul (by have := row.isLt; omega)⟩ : Fin n) = i :=
              Fin.ext hdiv
            simp [hfin, hne]
          · intro hi; exact False.elim (hi (Finset.mem_univ i))
        exact hsum ▸ hp
      obtain ⟨hc1, hc2, hc3, hc4⟩ := (singleBlockPack_le_iff (blockSlice x i)).mp hrow
      exact ⟨fun r ↦ ⟨hx0 (blockVar i r), hx1 (blockVar i r)⟩, hc1, hc2, hc3, hc4⟩

theorem isBinaryPackingInstance_packingInstance (n : ℕ) :
    (packingInstance n).IsBinaryPackingInstance :=
  isBinaryPackingInstance_scaledPackingInstance n zero_le_one

/-! ### 3. Block-Separability Infrastructure for Branch-and-Bound Nodes -/

/-- Constraint imposed on a single block's 5-vector `u : Fin 5 → ℝ` by a global branching step
`step : Fin (5 * n) × Bool × ℤ` when `step` targets block `i` (and `Set.univ` otherwise). -/
def blockStepConstraint {n : ℕ} (i : Fin n) (step : Fin (5 * n) × Bool × ℤ) : Set (Fin 5 → ℝ) :=
  match step with
  | (j, false, k) => if blockOfVar j = i then {u | u (roleOfVar j) ≤ (k : ℝ)} else Set.univ
  | (j, true, k) => if blockOfVar j = i then {u | (k : ℝ) + 1 ≤ u (roleOfVar j)} else Set.univ

/-- Feasible region of block `i : Fin n` at B&B node `N : BBNode (5 * n)`. -/
def blockNodeRegion (n : ℕ) (N : BBNode (5 * n)) (i : Fin n) : Set (Fin 5 → ℝ) :=
  {u ∈ packingBlockSet | ∀ step ∈ N.history, u ∈ blockStepConstraint i step}

lemma blockNodeRegion_def (n : ℕ) (N : BBNode (5 * n)) (i : Fin n) :
    blockNodeRegion n N i =
      {u ∈ packingBlockSet | ∀ step ∈ N.history, u ∈ blockStepConstraint i step} :=
  rfl

@[simp, grind =]
lemma mem_blockNodeRegion_iff {n : ℕ} {N : BBNode (5 * n)} {i : Fin n} {u : Fin 5 → ℝ} :
    u ∈ blockNodeRegion n N i ↔
      u ∈ packingBlockSet ∧ ∀ step ∈ N.history, u ∈ blockStepConstraint i step :=
  Iff.rfl

@[simp]
lemma blockNodeRegion_root (n : ℕ) (i : Fin n) :
    blockNodeRegion n BBNode.root i = packingBlockSet := by
  ext u; simp [blockNodeRegion]

theorem blockNodeRegion_subset_packingBlockSet (n : ℕ) (N : BBNode (5 * n)) (i : Fin n) :
    blockNodeRegion n N i ⊆ packingBlockSet :=
  fun _ hu ↦ hu.1

theorem blockNodeRegion_subset_of_isPrefix {n : ℕ} {N₁ N₂ : BBNode (5 * n)}
    (h : N₁.history <+: N₂.history) (i : Fin n) :
    blockNodeRegion n N₂ i ⊆ blockNodeRegion n N₁ i := by
  obtain ⟨tail, htail⟩ := h
  intro u hu
  refine ⟨hu.1, fun step hstep ↦ hu.2 step ?_⟩
  rw [← htail]
  exact List.mem_append_left tail hstep

theorem blockNodeRegion_child_eq_of_ne {n : ℕ} (N : BBNode (5 * n)) {j : Fin (5 * n)}
    (dir : Bool) (k : ℤ) {i : Fin n} (hne : blockOfVar j ≠ i) :
    blockNodeRegion n (N.child j dir k) i = blockNodeRegion n N i := by
  ext u
  simp only [mem_blockNodeRegion_iff, BBNode.child_history, List.mem_append, List.mem_singleton]
  refine ⟨fun ⟨hu, h⟩ ↦ ⟨hu, fun s hs ↦ h s (Or.inl hs)⟩, fun ⟨hu, h⟩ ↦ ⟨hu, fun s hs ↦ ?_⟩⟩
  rcases hs with hs | rfl
  · exact h s hs
  · cases dir <;> simp [blockStepConstraint, hne]

theorem blockNodeRegion_child0_same {n : ℕ} (N : BBNode (5 * n)) (i : Fin n) (r : Fin 5) (k : ℤ) :
    blockNodeRegion n (N.child0 (blockVar i r) k) i =
      {u ∈ blockNodeRegion n N i | u r ≤ (k : ℝ)} := by
  ext u
  simp only [mem_blockNodeRegion_iff, BBNode.child0_history, List.mem_append, List.mem_singleton,
    Set.mem_ofPred_eq]
  refine ⟨fun ⟨hu, h⟩ ↦ ⟨⟨hu, fun s hs ↦ h s (Or.inl hs)⟩, ?_⟩,
    fun ⟨⟨hu, h⟩, hur⟩ ↦ ⟨hu, fun s hs ↦ ?_⟩⟩
  · have hlast := h (blockVar i r, false, k) (Or.inr rfl)
    simpa [blockStepConstraint] using hlast
  · rcases hs with hs | rfl
    · exact h s hs
    · simpa [blockStepConstraint] using hur

theorem blockNodeRegion_child1_same {n : ℕ} (N : BBNode (5 * n)) (i : Fin n) (r : Fin 5) (k : ℤ) :
    blockNodeRegion n (N.child1 (blockVar i r) k) i =
      {u ∈ blockNodeRegion n N i | (k : ℝ) + 1 ≤ u r} := by
  ext u
  simp only [mem_blockNodeRegion_iff, BBNode.child1_history, List.mem_append, List.mem_singleton,
    Set.mem_ofPred_eq]
  refine ⟨fun ⟨hu, h⟩ ↦ ⟨⟨hu, fun s hs ↦ h s (Or.inl hs)⟩, ?_⟩,
    fun ⟨⟨hu, h⟩, hur⟩ ↦ ⟨hu, fun s hs ↦ ?_⟩⟩
  · have hlast := h (blockVar i r, true, k) (Or.inr rfl)
    simpa [blockStepConstraint] using hlast
  · rcases hs with hs | rfl
    · exact h s hs
    · simpa [blockStepConstraint] using hur

theorem isClosed_blockNodeRegion (n : ℕ) (N : BBNode (5 * n)) (i : Fin n) :
    IsClosed (blockNodeRegion n N i) := by
  have hEq : blockNodeRegion n N i =
      packingBlockSet ∩ ⋂ step ∈ N.history.toFinset, blockStepConstraint i step := by
    ext u; simp [blockNodeRegion]
  rw [hEq]
  refine isClosed_packingBlockSet.inter (isClosed_biInter fun step _ ↦ ?_)
  rcases step with ⟨j, _ | _, k⟩
  · simp only [blockStepConstraint]
    split_ifs
    · exact isClosed_le (continuous_apply _) continuous_const
    · exact isClosed_univ
  · simp only [blockStepConstraint]
    split_ifs
    · exact isClosed_le continuous_const (continuous_apply _)
    · exact isClosed_univ

theorem isCompact_blockNodeRegion (n : ℕ) (N : BBNode (5 * n)) (i : Fin n) :
    IsCompact (blockNodeRegion n N i) :=
  IsCompact.of_isClosed_subset isCompact_packingBlockSet (isClosed_blockNodeRegion n N i)
    (blockNodeRegion_subset_packingBlockSet n N i)

/-- **Block-Separability of Node Regions.** A global vector `x` belongs to
`N.region (scaledPackingInstance n α) ∅` if and only if each block slice
`(fun r ↦ x (blockVar i r))` belongs to `blockNodeRegion n N i`. -/
theorem mem_region_scaledPackingInstance_iff {n : ℕ} {α : ℝ} {N : BBNode (5 * n)}
    {x : Fin (5 * n) → ℝ} :
    x ∈ N.region (scaledPackingInstance n α) ∅ ↔
      ∀ i : Fin n, (fun r ↦ x (blockVar i r)) ∈ blockNodeRegion n N i := by
  rw [BBNode.region_def, MILPInstance.cutRegion_empty]
  simp only [Set.mem_inter_iff, mem_lpRegion_scaledPackingInstance_iff,
    BBNode.mem_historyRegion_iff]
  constructor
  · rintro ⟨hxLP, hxHist⟩ i
    refine ⟨hxLP i, fun step hstep ↦ ?_⟩
    have hs := hxHist step hstep
    rcases step with ⟨j, _ | _, k⟩
    · simp only [blockStepConstraint]
      split_ifs with hji
      · subst hji
        simpa [BBNode.mem_stepConstraint_false, blockVar_blockOfVar_roleOfVar] using hs
      · exact Set.mem_univ _
    · simp only [blockStepConstraint]
      split_ifs with hji
      · subst hji
        simpa [BBNode.mem_stepConstraint_true, blockVar_blockOfVar_roleOfVar] using hs
      · exact Set.mem_univ _
  · intro h
    refine ⟨fun i ↦ (h i).1, fun step hstep ↦ ?_⟩
    have hs := (h (blockOfVar step.1)).2 step hstep
    rcases step with ⟨j, _ | _, k⟩
    · simpa [blockStepConstraint, BBNode.mem_stepConstraint_false,
        blockVar_blockOfVar_roleOfVar] using hs
    · simpa [blockStepConstraint, BBNode.mem_stepConstraint_true,
        blockVar_blockOfVar_roleOfVar] using hs

@[simp]
theorem region_scaledPackingInstance_eq (n : ℕ) (α : ℝ) (N : BBNode (5 * n)) :
    N.region (scaledPackingInstance n α) ∅ = N.region (packingInstance n) ∅ := rfl

/-- **Block-Separability of Node Feasibility.** `N.region (scaledPackingInstance n α) ∅` is nonempty
if and only if every `blockNodeRegion n N i` is nonempty. -/
theorem nonempty_region_scaledPackingInstance_iff {n : ℕ} {α : ℝ} {N : BBNode (5 * n)} :
    (N.region (scaledPackingInstance n α) ∅).Nonempty ↔
      ∀ i : Fin n, (blockNodeRegion n N i).Nonempty := by
  constructor
  · rintro ⟨x, hx⟩ i
    exact ⟨blockSlice x i, (mem_region_scaledPackingInstance_iff.mp hx) i⟩
  · intro h
    choose u hu using h
    exact ⟨assembleBlocks u, mem_region_scaledPackingInstance_iff.mpr fun i ↦ by simpa using hu i⟩

/-- Unscaled single-block LP optimal value $v_i(N)$ of block `i` at B&B node `N`. -/
noncomputable def blockLPVal (n : ℕ) (N : BBNode (5 * n)) (i : Fin n) : ℝ :=
  sSup ((fun u ↦ packingBlockObj (packingParam n) ⬝ᵥ u) '' blockNodeRegion n N i)

lemma blockLPVal_def (n : ℕ) (N : BBNode (5 * n)) (i : Fin n) :
    blockLPVal n N i =
      sSup ((fun u ↦ packingBlockObj (packingParam n) ⬝ᵥ u) '' blockNodeRegion n N i) :=
  rfl

/-- Set of optimal single-block LP solutions of block `i` at B&B node `N`. -/
def blockOptSet (n : ℕ) (N : BBNode (5 * n)) (i : Fin n) : Set (Fin 5 → ℝ) :=
  {u ∈ blockNodeRegion n N i |
    ∀ w ∈ blockNodeRegion n N i,
      packingBlockObj (packingParam n) ⬝ᵥ w ≤ packingBlockObj (packingParam n) ⬝ᵥ u}

lemma blockOptSet_def (n : ℕ) (N : BBNode (5 * n)) (i : Fin n) :
    blockOptSet n N i =
      {u ∈ blockNodeRegion n N i |
        ∀ w ∈ blockNodeRegion n N i,
          packingBlockObj (packingParam n) ⬝ᵥ w ≤ packingBlockObj (packingParam n) ⬝ᵥ u} :=
  rfl

@[simp, grind =]
lemma mem_blockOptSet_iff {n : ℕ} {N : BBNode (5 * n)} {i : Fin n} {u : Fin 5 → ℝ} :
    u ∈ blockOptSet n N i ↔
      u ∈ blockNodeRegion n N i ∧
        ∀ w ∈ blockNodeRegion n N i,
          packingBlockObj (packingParam n) ⬝ᵥ w ≤ packingBlockObj (packingParam n) ⬝ᵥ u :=
  Iff.rfl

theorem nonempty_blockOptSet {n : ℕ} {N : BBNode (5 * n)} {i : Fin n}
    (hne : (blockNodeRegion n N i).Nonempty) :
    (blockOptSet n N i).Nonempty := by
  obtain ⟨uStar, huStar, hmax⟩ := (isCompact_blockNodeRegion n N i).exists_isMaxOn hne
    (continuous_dotProduct_const (packingBlockObj (packingParam n))).continuousOn
  exact ⟨uStar, huStar, fun w hw ↦ isMaxOn_iff.mp hmax w hw⟩

theorem blockLPVal_eq_of_mem_blockOptSet {n : ℕ} {N : BBNode (5 * n)} {i : Fin n}
    {uStar : Fin 5 → ℝ} (hu : uStar ∈ blockOptSet n N i) :
    blockLPVal n N i = packingBlockObj (packingParam n) ⬝ᵥ uStar := by
  apply le_antisymm
  · refine csSup_le ⟨_, uStar, hu.1, rfl⟩ ?_
    rintro _ ⟨w, hw, rfl⟩
    exact hu.2 w hw
  · refine le_csSup ⟨packingBlockObj (packingParam n) ⬝ᵥ uStar, ?_⟩ ⟨uStar, hu.1, rfl⟩
    rintro _ ⟨w, hw, rfl⟩
    exact hu.2 w hw

theorem mem_blockOptSet_iff_eq_blockLPVal {n : ℕ} {N : BBNode (5 * n)} {i : Fin n}
    (hne : (blockNodeRegion n N i).Nonempty) {u : Fin 5 → ℝ} :
    u ∈ blockOptSet n N i ↔
      u ∈ blockNodeRegion n N i ∧ packingBlockObj (packingParam n) ⬝ᵥ u = blockLPVal n N i := by
  obtain ⟨uStar, huStar⟩ := nonempty_blockOptSet hne
  have hval := blockLPVal_eq_of_mem_blockOptSet huStar
  constructor
  · intro hu
    exact ⟨hu.1, (blockLPVal_eq_of_mem_blockOptSet hu).symm⟩
  · rintro ⟨huReg, huEq⟩
    refine ⟨huReg, fun w hw ↦ ?_⟩
    rw [huEq, hval]
    exact huStar.2 w hw

theorem le_blockLPVal_of_mem {n : ℕ} {N : BBNode (5 * n)} {i : Fin n} {u : Fin 5 → ℝ}
    (hu : u ∈ blockNodeRegion n N i) :
    packingBlockObj (packingParam n) ⬝ᵥ u ≤ blockLPVal n N i := by
  obtain ⟨uStar, huStar⟩ := nonempty_blockOptSet ⟨u, hu⟩
  rw [blockLPVal_eq_of_mem_blockOptSet huStar]
  exact huStar.2 u hu

theorem blockLPVal_nonneg {n : ℕ} {N : BBNode (5 * n)} {i : Fin n}
    (hne : (blockNodeRegion n N i).Nonempty) :
    0 ≤ blockLPVal n N i := by
  obtain ⟨u, hu⟩ := hne
  refine (?_ : 0 ≤ packingBlockObj (packingParam n) ⬝ᵥ u).trans (le_blockLPVal_of_mem hu)
  rw [packingBlockObj_dotProduct]
  have hM := (packingParam_pos n).le
  have u0 := (hu.1.1 0).1; have u1 := (hu.1.1 1).1; have u2 := (hu.1.1 2).1
  have u3 := (hu.1.1 3).1; have u4 := (hu.1.1 4).1
  positivity

theorem blockLPVal_mono_of_isPrefix {n : ℕ} {N₁ N₂ : BBNode (5 * n)}
    (h : N₁.history <+: N₂.history) (i : Fin n)
    (hne₂ : (blockNodeRegion n N₂ i).Nonempty) :
    blockLPVal n N₂ i ≤ blockLPVal n N₁ i := by
  obtain ⟨u₂, hu₂⟩ := nonempty_blockOptSet hne₂
  rw [blockLPVal_eq_of_mem_blockOptSet hu₂]
  exact le_blockLPVal_of_mem (blockNodeRegion_subset_of_isPrefix h i hu₂.1)

theorem blockLPVal_child_eq_of_ne {n : ℕ} (N : BBNode (5 * n)) {j : Fin (5 * n)}
    (dir : Bool) (k : ℤ) {i : Fin n} (hne : blockOfVar j ≠ i) :
    blockLPVal n (N.child j dir k) i = blockLPVal n N i := by
  simp [blockLPVal, blockNodeRegion_child_eq_of_ne N dir k hne]

/-- **Block-Separability of Node LP Values.** For `0 ≤ α` and any feasible node `N`,
`N.lpVal (scaledPackingInstance n α) ∅ = ((α * ∑ i : Fin n, blockLPVal n N i : ℝ) : EReal)`. -/
theorem lpVal_scaledPackingInstance_eq {n : ℕ} {α : ℝ} (hα : 0 ≤ α) {N : BBNode (5 * n)}
    (hne : (N.region (scaledPackingInstance n α) ∅).Nonempty) :
    N.lpVal (scaledPackingInstance n α) ∅ =
      ((α * ∑ i : Fin n, blockLPVal n N i : ℝ) : EReal) := by
  have hblkNe := nonempty_region_scaledPackingInstance_iff.mp hne
  have hblkOpt : ∀ i : Fin n, (blockOptSet n N i).Nonempty :=
    fun i ↦ nonempty_blockOptSet (hblkNe i)
  choose uStar huStar using hblkOpt
  let xStar := assembleBlocks uStar
  have hxStar : xStar ∈ N.region (scaledPackingInstance n α) ∅ :=
    mem_region_scaledPackingInstance_iff.mpr fun i ↦ by simpa [xStar] using (huStar i).1
  refine (BBNode.lpVal_eq_coe_of_mem_of_forall_le hxStar (fun y hy ↦ ?_) ?_).1
  · rw [scaledPackingInstance_obj_eq]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_) hα
    rw [blockLPVal_eq_of_mem_blockOptSet (huStar i)]
    exact (huStar i).2 _ ((mem_region_scaledPackingInstance_iff.mp hy) i)
  · rw [scaledPackingInstance_obj_eq]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [xStar, blockLPVal_eq_of_mem_blockOptSet (huStar i)]

/-- **Block-Separability of Node LP Optimal Solutions.** For `0 < α` and any feasible node `N`,
`x ∈ N.lpOptSet (scaledPackingInstance n α) ∅` if and only if each block slice of `x` belongs to
`blockOptSet n N i`. -/
theorem mem_lpOptSet_scaledPackingInstance_iff {n : ℕ} {α : ℝ} (hα : 0 < α) {N : BBNode (5 * n)}
    {x : Fin (5 * n) → ℝ} :
    x ∈ N.lpOptSet (scaledPackingInstance n α) ∅ ↔
      ∀ i : Fin n, (fun r ↦ x (blockVar i r)) ∈ blockOptSet n N i := by
  constructor
  · rintro ⟨hxReg, hxMax⟩
    have hblkNe : ∀ i : Fin n, (blockNodeRegion n N i).Nonempty :=
      nonempty_region_scaledPackingInstance_iff.mp ⟨x, hxReg⟩
    have hblkOpt : ∀ i : Fin n, (blockOptSet n N i).Nonempty :=
      fun i ↦ nonempty_blockOptSet (hblkNe i)
    choose uStar huStar using hblkOpt
    let xStar := assembleBlocks uStar
    have hxStarReg : xStar ∈ N.region (scaledPackingInstance n α) ∅ :=
      mem_region_scaledPackingInstance_iff.mpr fun i ↦ by simpa [xStar] using (huStar i).1
    have hge : (scaledPackingInstance n α).c ⬝ᵥ xStar ≤ (scaledPackingInstance n α).c ⬝ᵥ x :=
      hxMax xStar hxStarReg
    rw [scaledPackingInstance_obj_eq, scaledPackingInstance_obj_eq,
      mul_le_mul_iff_right₀ hα] at hge
    have hle_each : ∀ i : Fin n,
        packingBlockObj (packingParam n) ⬝ᵥ blockSlice x i ≤
          packingBlockObj (packingParam n) ⬝ᵥ blockSlice xStar i := by
      intro i
      simpa [xStar] using (huStar i).2 (blockSlice x i)
        ((mem_region_scaledPackingInstance_iff.mp hxReg) i)
    intro i
    rw [mem_blockOptSet_iff_eq_blockLPVal (hblkNe i)]
    refine ⟨(mem_region_scaledPackingInstance_iff.mp hxReg) i, ?_⟩
    have hEqAll : ∀ t ∈ Finset.univ,
        packingBlockObj (packingParam n) ⬝ᵥ blockSlice x t =
          packingBlockObj (packingParam n) ⬝ᵥ blockSlice xStar t := by
      exact (Finset.sum_eq_sum_iff_of_le fun t _ ↦ hle_each t).mp (le_antisymm
        (Finset.sum_le_sum fun t _ ↦ hle_each t) hge)
    have hi := hEqAll i (Finset.mem_univ i)
    change packingBlockObj (packingParam n) ⬝ᵥ blockSlice x i = blockLPVal n N i
    rw [hi]
    simpa [xStar] using (blockLPVal_eq_of_mem_blockOptSet (huStar i)).symm
  · intro h
    refine ⟨mem_region_scaledPackingInstance_iff.mpr fun i ↦ (h i).1, fun y hy ↦ ?_⟩
    rw [scaledPackingInstance_obj_eq, scaledPackingInstance_obj_eq]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_) hα.le
    exact (h i).2 _ ((mem_region_scaledPackingInstance_iff.mp hy) i)

/-- Positive objective scaling leaves `lpOptSet` invariant at every B&B node. -/
theorem lpOptSet_scaledPackingInstance_eq {n : ℕ} {α : ℝ} (hα : 0 < α) (N : BBNode (5 * n)) :
    N.lpOptSet (scaledPackingInstance n α) ∅ = N.lpOptSet (packingInstance n) ∅ := by
  ext x
  rw [mem_lpOptSet_scaledPackingInstance_iff hα, packingInstance_def,
    mem_lpOptSet_scaledPackingInstance_iff zero_lt_one]

/-- Positive objective scaling leaves `hasIntegralLPOpt` invariant at every B&B node. -/
theorem hasIntegralLPOpt_scaledPackingInstance_iff {n : ℕ} {α : ℝ} (hα : 0 < α)
    (N : BBNode (5 * n)) :
    N.hasIntegralLPOpt (scaledPackingInstance n α) ∅ ↔
      N.hasIntegralLPOpt (packingInstance n) ∅ := by
  simp only [BBNode.hasIntegralLPOpt_def, lpOptSet_scaledPackingInstance_eq hα,
    intVarSet_scaledPackingInstance, packingInstance_def]

/-- Positive objective scaling leaves `candidateVars` invariant at every B&B node, and
`j ∈ N.candidateVars` iff `j`'s role coordinate is fractional at some block LP optimum in
`blockOptSet n N (blockOfVar j)` while all other blocks are feasible. -/
theorem candidateVars_scaledPackingInstance_eq {n : ℕ} {α : ℝ} (hα : 0 < α) (N : BBNode (5 * n)) :
    N.candidateVars (scaledPackingInstance n α) ∅ = N.candidateVars (packingInstance n) ∅ := by
  ext j
  simp only [BBNode.mem_candidateVars_iff, lpOptSet_scaledPackingInstance_eq hα,
    intVarSet_scaledPackingInstance, packingInstance_def]

theorem mem_candidateVars_scaledPackingInstance_iff {n : ℕ} {α : ℝ} (hα : 0 < α)
    {N : BBNode (5 * n)} (hne : (N.region (scaledPackingInstance n α) ∅).Nonempty)
    {j : Fin (5 * n)} :
    j ∈ N.candidateVars (scaledPackingInstance n α) ∅ ↔
      ∃ u ∈ blockOptSet n N (blockOfVar j), ¬ IsIntVal (u (roleOfVar j)) := by
  rw [BBNode.mem_candidateVars_iff, intVarSet_scaledPackingInstance]
  simp only [Set.mem_univ, true_and]
  constructor
  · rintro ⟨x, hxOpt, hni⟩
    have hu := (mem_lpOptSet_scaledPackingInstance_iff hα).mp hxOpt (blockOfVar j)
    exact ⟨blockSlice x (blockOfVar j), hu, by simpa [blockSlice] using hni⟩
  · rintro ⟨u₀, hu₀, hni⟩
    have hblkNe := nonempty_region_scaledPackingInstance_iff.mp hne
    have hblkOpt : ∀ i : Fin n, (blockOptSet n N i).Nonempty :=
      fun i ↦ nonempty_blockOptSet (hblkNe i)
    choose uStar huStar using hblkOpt
    let u' : Fin n → Fin 5 → ℝ := Function.update uStar (blockOfVar j) u₀
    refine ⟨assembleBlocks u', (mem_lpOptSet_scaledPackingInstance_iff hα).mpr fun i ↦ ?_, ?_⟩
    · by_cases hi : i = blockOfVar j
      · subst hi; simpa [u'] using hu₀
      · simpa [u', hi] using huStar i
    · simpa [assembleBlocks, u'] using hni

@[simp]
theorem splitBound_scaledPackingInstance {n : ℕ} (α : ℝ) (N : BBNode (5 * n)) (j : Fin (5 * n)) :
    N.splitBound (scaledPackingInstance n α) ∅ j = 0 :=
  N.splitBound_eq_zero_of_isZeroOneMILP (isZeroOneMILP_scaledPackingInstance n α) ∅ (by simp)

/-- Predicate asserting that no branching step in `N.history` touches block `i`. -/
def IsFreeBlock {n : ℕ} (N : BBNode (5 * n)) (i : Fin n) : Prop :=
  ∀ step ∈ N.history, blockOfVar step.1 ≠ i

lemma isFreeBlock_iff {n : ℕ} {N : BBNode (5 * n)} {i : Fin n} :
    IsFreeBlock N i ↔ ∀ step ∈ N.history, blockOfVar step.1 ≠ i :=
  Iff.rfl

theorem blockNodeRegion_eq_packingBlockSet_of_isFreeBlock {n : ℕ} {N : BBNode (5 * n)} {i : Fin n}
    (hfree : IsFreeBlock N i) :
    blockNodeRegion n N i = packingBlockSet := by
  ext u
  simp only [mem_blockNodeRegion_iff, and_iff_left_iff_imp]
  intro _ step hstep
  have hne := hfree step hstep
  rcases step with ⟨j, _ | _, k⟩ <;> simp [blockStepConstraint, hne]

/-! ### 4. Child Feasibility and Blockwise LP Improvements -/

private lemma blockStepConstraint_sat_of_preserve {n : ℕ} {N : BBNode (5 * n)} {i : Fin n}
    {uOpt v : Fin 5 → ℝ} (huReg : uOpt ∈ blockNodeRegion n N i)
    (hv01 : Optimization.IsUnitIntervalVec v)
    (hZeroPres : ∀ s : Fin 5, uOpt s = 0 → v s = 0)
    (hOnePres : ∀ s : Fin 5, uOpt s = 1 → v s = 1) :
    ∀ step ∈ N.history, v ∈ blockStepConstraint i step := by
  intro step hstep
  have hoptS := huReg.2 step hstep
  rcases step with ⟨j', _ | _, k⟩
  · simp only [blockStepConstraint] at hoptS ⊢
    split_ifs with hji
    · simp only [ite_eq_left hji, Set.mem_ofPred_eq] at hoptS
      simp only [Set.mem_ofPred_eq]
      rcases lt_trichotomy k 0 with hkneg | rfl | hkpos
      · have hk1 : k ≤ -1 := Int.le_sub_one_of_lt hkneg
        have hk' : (k : ℝ) ≤ -1 := by exact_mod_cast hk1
        linarith [(huReg.1.1 (roleOfVar j')).1]
      · have h0s : uOpt (roleOfVar j') = 0 :=
          le_antisymm (by simpa using hoptS) (huReg.1.1 (roleOfVar j')).1
        simp [hZeroPres _ h0s]
      · have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hkpos
        exact (hv01 (roleOfVar j')).2.trans hk1
    · exact Set.mem_univ _
  · simp only [blockStepConstraint] at hoptS ⊢
    split_ifs with hji
    · simp only [ite_eq_left hji, Set.mem_ofPred_eq] at hoptS
      simp only [Set.mem_ofPred_eq]
      rcases lt_trichotomy k 0 with hkneg | rfl | hkpos
      · have hk1 : k ≤ -1 := Int.le_sub_one_of_lt hkneg
        have hk2 : (k : ℝ) ≤ -1 := by exact_mod_cast hk1
        exact (by linarith : (k : ℝ) + 1 ≤ 0).trans (hv01 (roleOfVar j')).1
      · have h1s : uOpt (roleOfVar j') = 1 :=
          le_antisymm (huReg.1.1 (roleOfVar j')).2 (by simpa using hoptS)
        simp [hOnePres _ h1s]
      · have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hkpos
        linarith [(huReg.1.1 (roleOfVar j')).2]
    · exact Set.mem_univ _

/-- For any candidate variable `j` at a feasible node `N` on `scaledPackingInstance n α`
(`0 < α`), the left child `N.child0 j 0` is always LP-feasible. -/
theorem left_child_nonempty_scaledPackingInstance {n : ℕ} {α : ℝ} (hα : 0 < α)
    {N : BBNode (5 * n)} (hne : (N.region (scaledPackingInstance n α) ∅).Nonempty)
    {j : Fin (5 * n)} (hj : j ∈ N.candidateVars (scaledPackingInstance n α) ∅) :
    ((N.child0 j 0).region (scaledPackingInstance n α) ∅).Nonempty := by
  have hblkNe := nonempty_region_scaledPackingInstance_iff.mp hne
  obtain ⟨uOpt, huOpt, hni⟩ := (mem_candidateVars_scaledPackingInstance_iff hα hne).mp hj
  set i := blockOfVar j
  set r := roleOfVar j
  rw [← blockVar_blockOfVar_roleOfVar j, nonempty_region_scaledPackingInstance_iff]
  intro i'
  by_cases hii : i' = i
  · subst hii
    rw [blockNodeRegion_child0_same]
    have huReg : uOpt ∈ blockNodeRegion n N i := huOpt.1
    let v0 : Fin 5 → ℝ := Function.update uOpt r 0
    have hv0_le : v0 ≤ uOpt := fun s ↦ by
      by_cases hsr : s = r
      · subst hsr; simp [v0, (huReg.1.1 r).1]
      · simp [v0, hsr]
    have hv0_01 : Optimization.IsUnitIntervalVec v0 := fun s ↦ by
      by_cases hsr : s = r
      · subst hsr; simp [v0]
      · simp [v0, hsr, huReg.1.1 s]
    have hv0_pack : v0 ∈ packingBlockSet := by
      obtain ⟨_, hc1, hc2, hc3, hc4⟩ := huReg.1
      have l0 := hv0_le 0; have l1 := hv0_le 1; have l2 := hv0_le 2
      have l3 := hv0_le 3; have l4 := hv0_le 4
      exact ⟨hv0_01, by linarith, by linarith, by linarith, by linarith⟩
    refine ⟨v0, ⟨hv0_pack, blockStepConstraint_sat_of_preserve huReg hv0_01 (fun s hs ↦ ?_)
      (fun s hs ↦ ?_)⟩, ?_⟩
    · by_cases hsr : s = r <;> simp [v0, hsr, hs]
    · by_cases hsr : s = r
      · subst hsr; exact False.elim (hni (hs ▸ isIntVal_one))
      · simp [v0, hsr, hs]
    · show v0 (roleOfVar j) ≤ (0 : ℤ); simp [v0, r]
  · change (blockNodeRegion n (N.child (blockVar i r) false 0) i').Nonempty
    rw [blockNodeRegion_child_eq_of_ne N false 0 (by simpa using Ne.symm hii)]
    exact hblkNe i'

private lemma right_child_block_role_zero {n : ℕ} {N : BBNode (5 * n)} {j : Fin (5 * n)}
    {uOpt : Fin 5 → ℝ} (huReg : uOpt ∈ blockNodeRegion n N (blockOfVar j))
    (hni : ¬ IsIntVal (uOpt (roleOfVar j)))
    (huPos : 0 < uOpt (roleOfVar j)) (hr0 : roleOfVar j = 0)
    (hNoP1 : roleOfVar j = 0 → ∀ k : ℤ, 0 ≤ k → (varP (blockOfVar j), true, k) ∉ N.history) :
    {u ∈ blockNodeRegion n N (blockOfVar j) | ((0 : ℤ) : ℝ) + 1 ≤ u (roleOfVar j)}.Nonempty := by
  set i := blockOfVar j
  have hc2 := huReg.1.2.2.1; have hc3 := huReg.1.2.2.2.1; have hc4 := huReg.1.2.2.2.2
  have h01_u : ∀ s : Fin 5, 0 ≤ uOpt s ∧ uOpt s ≤ 1 := huReg.1.1
  let v1 : Fin 5 → ℝ := fun s ↦
    if s = 0 then 1 else if s = 1 then 0 else if uOpt s = 1 then 1 else 0
  have hv1_01 : Optimization.IsUnitIntervalVec v1 := fun s ↦ by
    fin_cases s <;> simp only [v1] <;> split_ifs <;> norm_num
  have hTwoY : ¬ (uOpt 2 = 1 ∧ uOpt 3 = 1) ∧ ¬ (uOpt 2 = 1 ∧ uOpt 4 = 1) ∧
      ¬ (uOpt 3 = 1 ∧ uOpt 4 = 1) := by
    have hpos0 : 0 < uOpt 0 := hr0 ▸ huPos
    exact ⟨fun ⟨h2, h3⟩ ↦ by linarith, fun ⟨h2, h4⟩ ↦ by linarith, fun ⟨h3, h4⟩ ↦ by linarith⟩
  have hv1_0 : v1 0 = 1 := by simp [v1]
  have hv1_1 : v1 1 = 0 := by simp [v1]
  have hv1_y (s : Fin 5) (hs0 : s ≠ 0) (hs1 : s ≠ 1) :
      v1 s = if uOpt s = 1 then 1 else 0 := by simp [v1, hs0, hs1]
  have hv1_2 : v1 2 = if uOpt 2 = 1 then 1 else 0 := hv1_y 2 (by decide) (by decide)
  have hv1_3 : v1 3 = if uOpt 3 = 1 then 1 else 0 := hv1_y 3 (by decide) (by decide)
  have hv1_4 : v1 4 = if uOpt 4 = 1 then 1 else 0 := hv1_y 4 (by decide) (by decide)
  have hv1_pack : v1 ∈ packingBlockSet := by
    refine ⟨hv1_01, by linarith, ?_, ?_, ?_⟩
    · rw [hv1_0, hv1_2, hv1_3]; split_ifs with h2 h3
      · exact False.elim (hTwoY.1 ⟨h2, h3⟩)
      all_goals norm_num
    · rw [hv1_0, hv1_2, hv1_4]; split_ifs with h2 h4
      · exact False.elim (hTwoY.2.1 ⟨h2, h4⟩)
      all_goals norm_num
    · rw [hv1_0, hv1_3, hv1_4]; split_ifs with h3 h4
      · exact False.elim (hTwoY.2.2 ⟨h3, h4⟩)
      all_goals norm_num
  have hv1_hist : ∀ step ∈ N.history, v1 ∈ blockStepConstraint i step := by
    intro step hstep
    have hoptS := huReg.2 step hstep
    rcases step with ⟨j', _ | _, k⟩
    · simp only [blockStepConstraint] at hoptS ⊢
      split_ifs with hji
      · simp only [ite_eq_left hji, Set.mem_ofPred_eq] at hoptS; simp only [Set.mem_ofPred_eq]
        rcases lt_trichotomy k 0 with hkneg | rfl | hkpos
        · have hk' : (k : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hkneg
          linarith [(h01_u (roleOfVar j')).1]
        · have h0s : uOpt (roleOfVar j') = 0 :=
            le_antisymm (by simpa using hoptS) (h01_u (roleOfVar j')).1
          have hsne0 : roleOfVar j' ≠ 0 := fun hEq ↦ by rw [hEq, ← hr0] at h0s; linarith
          simp only [Int.cast_zero]
          rcases eq_or_ne (roleOfVar j') 1 with h1 | hne1
          · rw [h1, hv1_1]
          · rw [hv1_y (roleOfVar j') hsne0 hne1, ite_eq_right (by linarith)]
        · exact (hv1_01 (roleOfVar j')).2.trans (by exact_mod_cast hkpos)
      · exact Set.mem_univ _
    · simp only [blockStepConstraint] at hoptS ⊢
      split_ifs with hji
      · simp only [ite_eq_left hji, Set.mem_ofPred_eq] at hoptS; simp only [Set.mem_ofPred_eq]
        rcases lt_trichotomy k 0 with hkneg | rfl | hkpos
        · have hk2 : (k : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hkneg
          exact (by linarith : (k : ℝ) + 1 ≤ 0).trans (hv1_01 (roleOfVar j')).1
        · have h1s : uOpt (roleOfVar j') = 1 :=
            le_antisymm (h01_u (roleOfVar j')).2 (by simpa using hoptS)
          have hsne1 : roleOfVar j' ≠ 1 := fun hEq ↦ by
            have hj'Eq : j' = varP i := by
              rw [← blockVar_blockOfVar_roleOfVar j', hji, hEq, blockVar_one]
            exact hNoP1 hr0 0 le_rfl (hj'Eq ▸ hstep)
          have hsne0 : roleOfVar j' ≠ 0 :=
            fun hEq ↦ by rw [hEq, ← hr0] at h1s; exact hni (h1s ▸ isIntVal_one)
          simp only [Int.cast_zero, zero_add]
          rw [hv1_y (roleOfVar j') hsne0 hsne1, ite_eq_left h1s]
        · have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hkpos
          linarith [(h01_u (roleOfVar j')).2]
      · exact Set.mem_univ _
  exact ⟨v1, ⟨hv1_pack, hv1_hist⟩, by simp [hr0, hv1_0]⟩

/-- For any candidate variable `j` at a feasible node `N` on `scaledPackingInstance n α`
(`0 < α`), if `j = varB i` then assume no lower-bound step `p_i ≥ 1` appears in `N.history`;
otherwise no extra hypothesis is needed, and the right child `N.child1 j 0` is LP-feasible. -/
theorem right_child_nonempty_scaledPackingInstance {n : ℕ} {α : ℝ} (hα : 0 < α)
    {N : BBNode (5 * n)} (hne : (N.region (scaledPackingInstance n α) ∅).Nonempty)
    {j : Fin (5 * n)} (hj : j ∈ N.candidateVars (scaledPackingInstance n α) ∅)
    (hNoP1 : roleOfVar j = 0 → ∀ k : ℤ, 0 ≤ k → (varP (blockOfVar j), true, k) ∉ N.history) :
    ((N.child1 j 0).region (scaledPackingInstance n α) ∅).Nonempty := by
  have hblkNe := nonempty_region_scaledPackingInstance_iff.mp hne
  obtain ⟨uOpt, huOpt, hni⟩ := (mem_candidateVars_scaledPackingInstance_iff hα hne).mp hj
  set i := blockOfVar j
  set r := roleOfVar j
  have huReg : uOpt ∈ blockNodeRegion n N i := huOpt.1
  have huPos : 0 < uOpt r := by
    by_contra hle; push Not at hle
    exact hni ((le_antisymm hle (huReg.1.1 r).1) ▸ isIntVal_zero)
  rw [← blockVar_blockOfVar_roleOfVar j, nonempty_region_scaledPackingInstance_iff]
  intro i'
  by_cases hii : i' = i
  · subst hii
    rw [blockNodeRegion_child1_same]
    have hc1 := huReg.1.2.1; have hc2 := huReg.1.2.2.1
    have hc3 := huReg.1.2.2.2.1; have hc4 := huReg.1.2.2.2.2
    have h01_u : ∀ s : Fin 5, 0 ≤ uOpt s ∧ uOpt s ≤ 1 := huReg.1.1
    by_cases hr0 : r = 0
    · exact right_child_block_role_zero huReg hni huPos hr0 hNoP1
    · let v1 : Fin 5 → ℝ := fun s ↦ if s = r then 1 else if uOpt s = 1 then 1 else 0
      have hv1_01 : Optimization.IsUnitIntervalVec v1 := fun s ↦ by
        simp only [v1]; split_ifs <;> norm_num
      have hv1_le_of_ne : ∀ s : Fin 5, s ≠ r → v1 s ≤ uOpt s := fun s hs ↦ by
        simp only [v1, hs, ↓reduceIte]; split_ifs with h1 <;> [rw [h1]; exact (h01_u s).1]
      have hv1_c1 : 2 * v1 0 + v1 1 ≤ 2 := by
        by_cases hr1 : r = 1
        · have hu0_lt1 : uOpt 0 < 1 := by have hpos1 : 0 < uOpt 1 := hr1 ▸ huPos; linarith
          have hv0 : v1 0 = 0 := by simp [v1, Ne.symm hr0, hu0_lt1.ne]
          rw [hv0]; have := (hv1_01 1).2; linarith
        · by_cases h0eq : uOpt 0 = 1
          · have hu1_lt1 : uOpt 1 < 1 := by linarith
            have hv1 : v1 1 = 0 := by simp [v1, Ne.symm hr1, hu1_lt1.ne]
            rw [hv1]; have := (hv1_01 0).2; linarith
          · have hv0 : v1 0 = 0 := by simp [v1, Ne.symm hr0, h0eq]
            rw [hv0]; have := (hv1_01 1).2; linarith
      have hTwoY_of_r : ∀ a b : Fin 5, (a = 2 ∨ a = 3 ∨ a = 4) → (b = 2 ∨ b = 3 ∨ b = 4) →
          a ≠ b → (r = a ∨ r = b) → v1 0 + v1 a + v1 b ≤ 2 := by
        intro a b ha hb hab hrab
        have hv1_lt1 : ∀ s : Fin 5, s ≠ r → uOpt s < 1 → v1 s = 0 := fun s hs hlt ↦ by
          simp [v1, hs, hlt.ne]
        by_cases h0eq : uOpt 0 = 1
        · have hSum : uOpt 0 + uOpt a + uOpt b ≤ 2 := by
            rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
              first | exact False.elim (hab rfl) | linarith
          rcases hrab with rfl | rfl
          · have hltb : uOpt b < 1 := by linarith
            have hvb : v1 b = 0 := hv1_lt1 b (Ne.symm hab) hltb
            rw [hvb]; have := (hv1_01 0).2; have := (hv1_01 r).2; linarith
          · have hlta : uOpt a < 1 := by linarith
            have hva : v1 a = 0 := hv1_lt1 a hab hlta
            rw [hva]; have := (hv1_01 0).2; have := (hv1_01 r).2; linarith
        · have hv0 : v1 0 = 0 := by simp [v1, Ne.symm hr0, h0eq]
          rw [hv0]; have := (hv1_01 a).2; have := (hv1_01 b).2; linarith
      have hv1_pack : v1 ∈ packingBlockSet := by
        refine ⟨hv1_01, hv1_c1, ?_, ?_, ?_⟩
        · by_cases hmem : r = 2 ∨ r = 3
          · exact hTwoY_of_r 2 3 (Or.inl rfl) (Or.inr (Or.inl rfl)) (by decide) hmem
          · push Not at hmem
            have l0 := hv1_le_of_ne 0 (Ne.symm hr0)
            have l2 := hv1_le_of_ne 2 (Ne.symm hmem.1)
            have l3 := hv1_le_of_ne 3 (Ne.symm hmem.2); linarith
        · by_cases hmem : r = 2 ∨ r = 4
          · exact hTwoY_of_r 2 4 (Or.inl rfl) (Or.inr (Or.inr rfl)) (by decide) hmem
          · push Not at hmem
            have l0 := hv1_le_of_ne 0 (Ne.symm hr0)
            have l2 := hv1_le_of_ne 2 (Ne.symm hmem.1)
            have l4 := hv1_le_of_ne 4 (Ne.symm hmem.2); linarith
        · by_cases hmem : r = 3 ∨ r = 4
          · exact hTwoY_of_r 3 4 (Or.inr (Or.inl rfl)) (Or.inr (Or.inr rfl)) (by decide) hmem
          · push Not at hmem
            have l0 := hv1_le_of_ne 0 (Ne.symm hr0)
            have l3 := hv1_le_of_ne 3 (Ne.symm hmem.1)
            have l4 := hv1_le_of_ne 4 (Ne.symm hmem.2); linarith
      refine ⟨v1, ⟨hv1_pack, blockStepConstraint_sat_of_preserve huReg hv1_01 (fun s hs ↦ ?_)
        (fun s hs ↦ ?_)⟩, ?_⟩
      · have hsr : s ≠ r := fun hEq ↦ by rw [hEq] at hs; linarith
        simp [v1, hsr, hs]
      · by_cases hsr : s = r <;> simp [v1, hsr, hs]
      · show ((0 : ℤ) : ℝ) + 1 ≤ v1 (roleOfVar j)
        simp [v1, r]
  · change (blockNodeRegion n (N.child (blockVar i r) true 0) i').Nonempty
    rw [blockNodeRegion_child_eq_of_ne N true 0 (by simpa using Ne.symm hii)]
    exact hblkNe i'

/-- Combined child feasibility theorem for `scaledPackingInstance n α` (`0 < α`). -/
theorem both_children_nonempty_scaledPackingInstance {n : ℕ} {α : ℝ} (hα : 0 < α)
    {N : BBNode (5 * n)} (hne : (N.region (scaledPackingInstance n α) ∅).Nonempty)
    {j : Fin (5 * n)} (hj : j ∈ N.candidateVars (scaledPackingInstance n α) ∅)
    (hNoP1 : roleOfVar j = 0 → ∀ k : ℤ, 0 ≤ k → (varP (blockOfVar j), true, k) ∉ N.history) :
    ((N.child0 j 0).region (scaledPackingInstance n α) ∅).Nonempty ∧
      ((N.child1 j 0).region (scaledPackingInstance n α) ∅).Nonempty :=
  ⟨left_child_nonempty_scaledPackingInstance hα hne hj,
    right_child_nonempty_scaledPackingInstance hα hne hj hNoP1⟩

/-- Both children are LP-feasible whenever `j ∈ N.candidateVars` lies in a free block. -/
theorem both_children_nonempty_of_isFreeBlock {n : ℕ} {α : ℝ} (hα : 0 < α)
    {N : BBNode (5 * n)} (hne : (N.region (scaledPackingInstance n α) ∅).Nonempty)
    {j : Fin (5 * n)} (hj : j ∈ N.candidateVars (scaledPackingInstance n α) ∅)
    (hfree : IsFreeBlock N (blockOfVar j)) :
    ((N.child0 j 0).region (scaledPackingInstance n α) ∅).Nonempty ∧
      ((N.child1 j 0).region (scaledPackingInstance n α) ∅).Nonempty :=
  both_children_nonempty_scaledPackingInstance hα hne hj fun _ k _ hmem ↦
    hfree (varP (blockOfVar j), true, k) hmem (by simp)

/-- Left LP bound improvement $\Delta^{(0)}(N, j)$ reduces to the single-block LP drop in
`blockOfVar j`. -/
theorem lpImprovement0_scaledPackingInstance_eq {n : ℕ} {α : ℝ} (hα : 0 ≤ α)
    {N : BBNode (5 * n)} (hne : (N.region (scaledPackingInstance n α) ∅).Nonempty)
    {j : Fin (5 * n)}
    (hc0 : ((N.child0 j 0).region (scaledPackingInstance n α) ∅).Nonempty) :
    N.lpImprovement0 (scaledPackingInstance n α) ∅ j =
      ((α * (blockLPVal n N (blockOfVar j) -
        blockLPVal n (N.child0 j 0) (blockOfVar j)) : ℝ) : EReal) := by
  have hz := lpVal_scaledPackingInstance_eq hα hne
  have hz0 : N.childLPVal0 (scaledPackingInstance n α) ∅ j =
      ((α * ∑ t : Fin n, blockLPVal n (N.child0 j 0) t : ℝ) : EReal) := by
    rw [BBNode.childLPVal0_def, splitBound_scaledPackingInstance]
    exact lpVal_scaledPackingInstance_eq hα hc0
  rw [N.lpImprovement0_eq_coe hz hz0]; congr 1
  have hsum : ∑ t : Fin n, blockLPVal n N t - ∑ t : Fin n, blockLPVal n (N.child0 j 0) t =
      blockLPVal n N (blockOfVar j) - blockLPVal n (N.child0 j 0) (blockOfVar j) := by
    rw [← Finset.sum_sub_distrib, Finset.sum_eq_single (blockOfVar j)]
    · intro t _ hneT
      rw [BBNode.child0_def, blockLPVal_child_eq_of_ne N false 0 (Ne.symm hneT), sub_self]
    · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
  linear_combination α * hsum

/-- Right LP bound improvement $\Delta^{(1)}(N, j)$ reduces to the single-block LP drop in
`blockOfVar j`. -/
theorem lpImprovement1_scaledPackingInstance_eq {n : ℕ} {α : ℝ} (hα : 0 ≤ α)
    {N : BBNode (5 * n)} (hne : (N.region (scaledPackingInstance n α) ∅).Nonempty)
    {j : Fin (5 * n)}
    (hc1 : ((N.child1 j 0).region (scaledPackingInstance n α) ∅).Nonempty) :
    N.lpImprovement1 (scaledPackingInstance n α) ∅ j =
      ((α * (blockLPVal n N (blockOfVar j) -
        blockLPVal n (N.child1 j 0) (blockOfVar j)) : ℝ) : EReal) := by
  have hz := lpVal_scaledPackingInstance_eq hα hne
  have hz1 : N.childLPVal1 (scaledPackingInstance n α) ∅ j =
      ((α * ∑ t : Fin n, blockLPVal n (N.child1 j 0) t : ℝ) : EReal) := by
    rw [BBNode.childLPVal1_def, splitBound_scaledPackingInstance]
    exact lpVal_scaledPackingInstance_eq hα hc1
  rw [N.lpImprovement1_eq_coe hz hz1]; congr 1
  have hsum : ∑ t : Fin n, blockLPVal n N t - ∑ t : Fin n, blockLPVal n (N.child1 j 0) t =
      blockLPVal n N (blockOfVar j) - blockLPVal n (N.child1 j 0) (blockOfVar j) := by
    rw [← Finset.sum_sub_distrib, Finset.sum_eq_single (blockOfVar j)]
    · intro t _ hneT
      rw [BBNode.child1_def, blockLPVal_child_eq_of_ne N true 0 (Ne.symm hneT), sub_self]
    · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
  linear_combination α * hsum

end Papers.arxiv_2601_23249
