module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alejandro Radisic, "Optimal Equivariant
   Matchings on the 6-Cube with an Application to the King Wen Sequence", arXiv:2601.07175 (v3),
   https://arxiv.org/abs/2601.07175. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.GroupTheory.SpecificGroups.KleinFour
public import Mathlib.GroupTheory.GroupAction.Basic
public import Mathlib.InformationTheory.Hamming
public import TauCeti.GroupTheory.SpecificGroups.KleinFour
public import TauCeti.InformationTheory.Hamming

/-!
# Boolean Hypercube Vertices, Klein Four-Group Action, and Reverse-Priority Partner

This module formalizes the Boolean hypercube `CubeVertex n = Fin n → Fin 2` (with `Hexagram`
as `CubeVertex 6`), the bitwise complement `cubeComp` and bit-reversal `cubeRev` involutions,
the Klein four-group `kleinPermSubgroup n` acting on `CubeVertex n`, orbit cardinalities for
palindromic, anti-symmetric, and generic vertices, Hamming distance and Hamming weight formulas
including the no-conflict trichotomy, and the equivariant reverse-priority partner map
`priorityPartner`.

## Main declarations

* `CubeVertex`, `Hexagram`, `card_cubeVertex`, `card_hexagram`: hypercube vertices and counts.
* `flipBit`, `flipBit_def`, `flipBit_zero`, `flipBit_one`, `flipBit_flipBit`, `flipBit_ne`,
  `flipBit_eq_iff`, `eq_flipBit_of_ne`: single-bit complement and its equational API.
* `cubeComp`, `cubeComp_def`, `cubeComp_apply`, `cubeRev`, `cubeRev_def`, `cubeRev_apply`,
  `cubeCompRev`, `cubeCompRev_def`, `cubeCompRev_apply`, `cubeComp_involutive`,
  `cubeRev_involutive`, `cubeComp_cubeRev_comm`, `cubeCompRev_involutive`, `cubeComp_ne_self`,
  `cubeCompRev_eq_cubeComp_iff`, `cubeCompRev_eq_self_iff`: hypercube involutions.
* `cubeCompPerm`, `cubeRevPerm`, `cubeCompRevPerm`, `kleinPermSubgroup`,
  `kleinPermSubgroup_eq_set`, `kleinMulEquiv`, `instIsKleinFourKleinPermSubgroup`,
  `instFactTwoLeSix`: Klein four-group realization in `Equiv.Perm (CubeVertex n)`.
* `kleinOrbit`, `kleinOrbit_eq_insert`, `IsPalindrome`, `isPalindrome_def`,
  `isPalindrome_iff_eq_cubeRev`, `instDecidablePredIsPalindrome`, `isPalindrome_cubeComp`,
  `not_isPalindrome_cubeRev`, `IsAntiSymmetric`, `isAntiSymmetric_def`,
  `isAntiSymmetric_iff_cubeRev_eq_cubeComp`, `isAntiSymmetric_hexagram_iff_fin3`,
  `instDecidablePredIsAntiSymmetric`,
  `not_isPalindrome_of_isAntiSymmetric`, `isAntiSymmetric_cubeComp`, `isAntiSymmetric_cubeRev`,
  `kleinOrbit_ncard_eq_two_of_isPalindrome`, `kleinOrbit_ncard_eq_two_of_isAntiSymmetric`,
  `kleinOrbit_ncard_eq_four_of_generic`, `kleinOrbit_ncard_eq_two_or_four`,
  `kleinOrbit_ncard_eq_two_iff`, `kleinOrbit_ncard_eq_four_iff`: orbit classification and sizes.
* `hammingDist_eq_sum_natAbs`, `hammingDist_cubeComp`, `hammingDist_cubeRev_le`,
  `hammingDist_cubeRev_eq_iff`, `hammingDist_cubeRev_eq_iff'`,
  `hammingDist_cubeRev_add_cubeCompRev`, `not_forall_noConflict_unguarded_exclusive`,
  `noConflict_trichotomy`, `hammingDist_cubeRev_lt_cubeComp`: Hamming distances, unguarded
  exclusivity counterexample, and repaired no-conflict trichotomy.
* `not_forall_sizeTwoOrbit_isPalindrome_hexagram`: Witness that size-2 Klein four-group orbits
  on `Hexagram` include non-palindromic anti-symmetric vertices.
* `priorityPartner`, `priorityPartner_def`, `priorityPartner_of_isPalindrome`,
  `priorityPartner_of_not_isPalindrome`, `priorityPartner_involutive`,
  `priorityPartner_ne_self`, `priorityPartner_cubeComp`, `priorityPartner_cubeRev`,
  `hammingDist_priorityPartner_le_cubeComp`, `hammingDist_priorityPartner_lt_cubeComp`:
  reverse-priority involution, equivariance, and Hamming-cost comparison.
* `hammingNorm_cubeVertex_eq_card_eq_one`, `hammingNorm_cubeVertex_le`, `hammingNorm_cubeRev`,
  `hammingNorm_cubeComp`, `hammingNorm_cubeCompRev`, `hammingNorm_cubeComp_eq_iff`,
  `hammingNorm_cubeCompRev_eq_iff`: Hamming weight identities under `cubeRev`, `cubeComp`, and
  `cubeCompRev`.

## Source correspondence

Formalizes Section 2 (`def:hexagram`, `prop:klein`, `prop:distances`, `lem:noconflict`) and
Section 4.1 (`thm:involution`) of Radisic (`arXiv:2601.07175v3`) under standard Lean axioms,
generalized from `n = 6` to arbitrary dimension `n`.

## Formalization notes

In Lemma 2.12 (, `paper_source.tex:223-231` of `arXiv:2601.07175v3`),
palindromes satisfy both the unguarded strict inequality `0 < 6` in clause (1) and `cubeRev h = h`
in clause (3) (`not_forall_noConflict_unguarded_exclusive`); `noConflict_trichotomy` adds
`cubeRev h ≠ h` to clause (1) for exact mutual exclusivity.
-/

@[expose] public section

namespace Papers.arxiv_2601_07175

/-! ### Hypercube Vertices and Single-Bit Complement -/

/-- A vertex of the `n`-dimensional Boolean hypercube `{0, 1}^n`, represented as a function
`Fin n → Fin 2`. -/
abbrev CubeVertex (n : ℕ) : Type := Fin n → Fin 2

/-- A hexagram, represented as a vertex of the `6`-dimensional Boolean hypercube `{0, 1}^6`. -/
abbrev Hexagram : Type := CubeVertex 6

/-- The `n`-dimensional Boolean hypercube has `2 ^ n` vertices. -/
theorem card_cubeVertex (n : ℕ) : Fintype.card (CubeVertex n) = 2 ^ n := by
  simp

/-- There are `64` hexagrams. -/
theorem card_hexagram : Fintype.card Hexagram = 64 := by
  simp

/-- Bitwise complement on `Fin 2`, sending `0 ↦ 1` and `1 ↦ 0`. -/
def flipBit (b : Fin 2) : Fin 2 := 1 - b

/-- Definitional unfolding of `flipBit`. -/
theorem flipBit_def (b : Fin 2) : flipBit b = 1 - b := rfl

/-- Complementing `0` in `Fin 2` yields `1`. -/
@[simp]
theorem flipBit_zero : flipBit 0 = 1 := rfl

/-- Complementing `1` in `Fin 2` yields `0`. -/
@[simp]
theorem flipBit_one : flipBit 1 = 0 := rfl

/-- Bitwise complement on `Fin 2` is an involution. -/
@[simp]
theorem flipBit_flipBit (b : Fin 2) : flipBit (flipBit b) = b := by
  fin_cases b <;> rfl

/-- A bit in `Fin 2` is never equal to its complement. -/
theorem flipBit_ne (b : Fin 2) : flipBit b ≠ b := by
  fin_cases b <;> decide

/-- Two bits in `Fin 2` are complements if and only if they are distinct. -/
theorem flipBit_eq_iff (a b : Fin 2) : flipBit a = b ↔ a ≠ b := by
  fin_cases a <;> fin_cases b <;> decide

/-- Distinct elements of `Fin 2` are bitwise complements of each other. -/
theorem eq_flipBit_of_ne {a b : Fin 2} (h : a ≠ b) : a = flipBit b :=
  ((flipBit_eq_iff b a).mpr h.symm).symm

/-! ### Cube Involutions: Complement, Reversal, and Their Composition -/

/-- Bitwise complement on `CubeVertex n`, flipping every coordinate. -/
def cubeComp {n : ℕ} (h : CubeVertex n) : CubeVertex n := fun i ↦ flipBit (h i)

/-- Definitional unfolding of `cubeComp`. -/
theorem cubeComp_def {n : ℕ} (h : CubeVertex n) :
    cubeComp h = fun i ↦ flipBit (h i) := rfl

/-- Coordinatewise evaluation of `cubeComp`. -/
@[simp]
theorem cubeComp_apply {n : ℕ} (h : CubeVertex n) (i : Fin n) :
    cubeComp h i = flipBit (h i) := rfl

/-- Bit reversal on `CubeVertex n`, reversing the coordinate order via `Fin.rev`. -/
def cubeRev {n : ℕ} (h : CubeVertex n) : CubeVertex n := fun i ↦ h (Fin.rev i)

/-- Definitional unfolding of `cubeRev`. -/
theorem cubeRev_def {n : ℕ} (h : CubeVertex n) :
    cubeRev h = fun i ↦ h (Fin.rev i) := rfl

/-- Coordinatewise evaluation of `cubeRev`. -/
@[simp]
theorem cubeRev_apply {n : ℕ} (h : CubeVertex n) (i : Fin n) :
    cubeRev h i = h (Fin.rev i) := rfl

/-- Composition of bitwise complement and bit reversal on `CubeVertex n`. -/
def cubeCompRev {n : ℕ} (h : CubeVertex n) : CubeVertex n := cubeComp (cubeRev h)

/-- Definitional unfolding of `cubeCompRev`. -/
theorem cubeCompRev_def {n : ℕ} (h : CubeVertex n) :
    cubeCompRev h = cubeComp (cubeRev h) := rfl

/-- Coordinatewise evaluation of `cubeCompRev`. -/
@[simp]
theorem cubeCompRev_apply {n : ℕ} (h : CubeVertex n) (i : Fin n) :
    cubeCompRev h i = flipBit (h (Fin.rev i)) := rfl

/-- Bitwise complement `cubeComp` is an involution on `CubeVertex n`. -/
theorem cubeComp_involutive (n : ℕ) : Function.Involutive (cubeComp (n := n)) := by
  intro h
  ext i
  simp

/-- Bit reversal `cubeRev` is an involution on `CubeVertex n`. -/
theorem cubeRev_involutive (n : ℕ) : Function.Involutive (cubeRev (n := n)) := by
  intro h
  ext i
  simp

/-- Bitwise complement and bit reversal commute on `CubeVertex n`. -/
theorem cubeComp_cubeRev_comm {n : ℕ} (h : CubeVertex n) :
    cubeComp (cubeRev h) = cubeRev (cubeComp h) := rfl

/-- The composition `cubeCompRev` is an involution on `CubeVertex n`. -/
theorem cubeCompRev_involutive (n : ℕ) : Function.Involutive (cubeCompRev (n := n)) := by
  intro h
  ext i
  simp

/-- In positive dimension `1 ≤ n`, bitwise complement has no fixed points. -/
theorem cubeComp_ne_self {n : ℕ} (hn : 1 ≤ n) (h : CubeVertex n) : cubeComp h ≠ h := by
  intro heq
  have h0 : cubeComp h ⟨0, hn⟩ = h ⟨0, hn⟩ := congrFun heq ⟨0, hn⟩
  rw [cubeComp_apply] at h0
  exact flipBit_ne (h ⟨0, hn⟩) h0

/-- `cubeCompRev h` equals `cubeComp h` if and only if `cubeRev h = h`. -/
theorem cubeCompRev_eq_cubeComp_iff {n : ℕ} (h : CubeVertex n) :
    cubeCompRev h = cubeComp h ↔ cubeRev h = h :=
  (cubeComp_involutive n).injective.eq_iff

/-- `cubeCompRev h` equals `h` if and only if `cubeRev h = cubeComp h`. -/
theorem cubeCompRev_eq_self_iff {n : ℕ} (h : CubeVertex n) :
    cubeCompRev h = h ↔ cubeRev h = cubeComp h :=
  (cubeComp_involutive n).eq_iff

/-! ### Klein Four-Group Realization -/

/-- Bitwise complement as a permutation of `CubeVertex n`. -/
def cubeCompPerm (n : ℕ) : Equiv.Perm (CubeVertex n) :=
  (cubeComp_involutive n).toPerm

/-- Bit reversal as a permutation of `CubeVertex n`. -/
def cubeRevPerm (n : ℕ) : Equiv.Perm (CubeVertex n) :=
  (cubeRev_involutive n).toPerm

/-- Composition of bitwise complement and bit reversal as a permutation of `CubeVertex n`. -/
def cubeCompRevPerm (n : ℕ) : Equiv.Perm (CubeVertex n) :=
  (cubeCompRev_involutive n).toPerm

@[simp]
private theorem cubeCompPerm_apply (n : ℕ) (h : CubeVertex n) :
    cubeCompPerm n h = cubeComp h := rfl

@[simp]
private theorem cubeRevPerm_apply (n : ℕ) (h : CubeVertex n) :
    cubeRevPerm n h = cubeRev h := rfl

@[simp]
private theorem cubeCompRevPerm_apply (n : ℕ) (h : CubeVertex n) :
    cubeCompRevPerm n h = cubeCompRev h := rfl

@[simp]
private theorem cubeCompPerm_mul_self (n : ℕ) :
    cubeCompPerm n * cubeCompPerm n = 1 := by
  ext h
  simp

@[simp]
private theorem cubeRevPerm_mul_self (n : ℕ) :
    cubeRevPerm n * cubeRevPerm n = 1 := by
  ext h
  simp

@[simp]
private theorem cubeCompRevPerm_mul_self (n : ℕ) :
    cubeCompRevPerm n * cubeCompRevPerm n = 1 := by
  ext h
  simp

@[simp]
private theorem cubeCompPerm_mul_cubeRevPerm (n : ℕ) :
    cubeCompPerm n * cubeRevPerm n = cubeCompRevPerm n := rfl

@[simp]
private theorem cubeRevPerm_mul_cubeCompPerm (n : ℕ) :
    cubeRevPerm n * cubeCompPerm n = cubeCompRevPerm n := by
  ext h i
  rfl

@[simp]
private theorem cubeCompPerm_mul_cubeCompRevPerm (n : ℕ) :
    cubeCompPerm n * cubeCompRevPerm n = cubeRevPerm n := by
  ext h
  simp [cubeCompRev_def]

@[simp]
private theorem cubeCompRevPerm_mul_cubeCompPerm (n : ℕ) :
    cubeCompRevPerm n * cubeCompPerm n = cubeRevPerm n := by
  ext h i
  simp

@[simp]
private theorem cubeRevPerm_mul_cubeCompRevPerm (n : ℕ) :
    cubeRevPerm n * cubeCompRevPerm n = cubeCompPerm n := by
  ext h i
  simp

@[simp]
private theorem cubeCompRevPerm_mul_cubeRevPerm (n : ℕ) :
    cubeCompRevPerm n * cubeRevPerm n = cubeCompPerm n := by
  ext h
  simp

@[simp]
private theorem cubeCompPerm_inv (n : ℕ) :
    (cubeCompPerm n)⁻¹ = cubeCompPerm n :=
  inv_eq_of_mul_eq_one_right (cubeCompPerm_mul_self n)

@[simp]
private theorem cubeRevPerm_inv (n : ℕ) :
    (cubeRevPerm n)⁻¹ = cubeRevPerm n :=
  inv_eq_of_mul_eq_one_right (cubeRevPerm_mul_self n)

@[simp]
private theorem cubeCompRevPerm_inv (n : ℕ) :
    (cubeCompRevPerm n)⁻¹ = cubeCompRevPerm n :=
  inv_eq_of_mul_eq_one_right (cubeCompRevPerm_mul_self n)

/-- The Klein four-subgroup of `Equiv.Perm (CubeVertex n)` generated by `cubeCompPerm n` and
`cubeRevPerm n`. -/
def kleinPermSubgroup (n : ℕ) : Subgroup (Equiv.Perm (CubeVertex n)) :=
  Subgroup.closure {cubeCompPerm n, cubeRevPerm n}

private theorem kleinPermSubgroup_def (n : ℕ) :
    kleinPermSubgroup n = Subgroup.closure {cubeCompPerm n, cubeRevPerm n} := rfl

private theorem cubeCompRevPerm_mem_kleinPermSubgroup (n : ℕ) :
    cubeCompRevPerm n ∈ kleinPermSubgroup n := by
  rw [kleinPermSubgroup_def, ← cubeCompPerm_mul_cubeRevPerm]
  exact Subgroup.mul_mem _
    (Subgroup.subset_closure (by simp))
    (Subgroup.subset_closure (by simp))

/-- The underlying set of `kleinPermSubgroup n` consists of `1`, `cubeCompPerm n`,
`cubeRevPerm n`, and `cubeCompRevPerm n`. -/
theorem kleinPermSubgroup_eq_set (n : ℕ) :
    (kleinPermSubgroup n : Set (Equiv.Perm (CubeVertex n))) =
      {1, cubeCompPerm n, cubeRevPerm n, cubeCompRevPerm n} := by
  refine Set.Subset.antisymm ?_ ?_
  · intro g hg
    rw [kleinPermSubgroup_def] at hg
    induction hg using Subgroup.closure_induction with
    | mem x hx =>
      rcases hx with rfl | rfl <;> simp
    | one => simp
    | mul x y _ _ hx hy =>
      rcases hx with rfl | rfl | rfl | rfl <;>
        rcases hy with rfl | rfl | rfl | rfl <;>
        simp
    | inv x _ hx =>
      rcases hx with rfl | rfl | rfl | rfl <;> simp
  · intro g hg
    rcases hg with rfl | rfl | rfl | rfl
    · exact (kleinPermSubgroup n).one_mem
    · exact Subgroup.subset_closure (by simp)
    · exact Subgroup.subset_closure (by simp)
    · exact cubeCompRevPerm_mem_kleinPermSubgroup n

private lemma one_ne_cubeCompPerm {n : ℕ} (hn : 2 ≤ n) :
    (1 : Equiv.Perm (CubeVertex n)) ≠ cubeCompPerm n := by
  intro h
  have hv := congrFun (congrArg DFunLike.coe h) (fun _ : Fin n ↦ 0)
  have h0 := congrFun hv ⟨0, by omega⟩
  simp at h0

private lemma one_ne_cubeRevPerm {n : ℕ} (hn : 2 ≤ n) :
    (1 : Equiv.Perm (CubeVertex n)) ≠ cubeRevPerm n := by
  intro h
  let v : CubeVertex n := fun i ↦ if i.val = 0 then 1 else 0
  have hv := congrFun (congrArg DFunLike.coe h) v
  have h0 := congrFun hv ⟨0, by omega⟩
  simp [v, Fin.rev] at h0
  omega

private lemma one_ne_cubeCompRevPerm {n : ℕ} (hn : 2 ≤ n) :
    (1 : Equiv.Perm (CubeVertex n)) ≠ cubeCompRevPerm n := by
  intro h
  have hv := congrFun (congrArg DFunLike.coe h) (fun _ : Fin n ↦ 0)
  have h0 := congrFun hv ⟨0, by omega⟩
  simp at h0

private lemma cubeCompPerm_ne_cubeRevPerm {n : ℕ} (hn : 2 ≤ n) :
    cubeCompPerm n ≠ cubeRevPerm n := by
  intro h
  have hv := congrFun (congrArg DFunLike.coe h) (fun _ : Fin n ↦ 0)
  have h0 := congrFun hv ⟨0, by omega⟩
  simp at h0

private lemma cubeCompPerm_ne_cubeCompRevPerm {n : ℕ} (hn : 2 ≤ n) :
    cubeCompPerm n ≠ cubeCompRevPerm n := by
  intro h
  let v : CubeVertex n := fun i ↦ if i.val = 0 then 1 else 0
  have hv := congrFun (congrArg DFunLike.coe h) v
  have h0 := congrFun hv ⟨0, by omega⟩
  simp [v, Fin.rev] at h0
  have hlt : n - 1 ≠ 0 := by omega
  simp [hlt] at h0

private lemma cubeRevPerm_ne_cubeCompRevPerm {n : ℕ} (hn : 2 ≤ n) :
    cubeRevPerm n ≠ cubeCompRevPerm n := by
  intro h
  have hv := congrFun (congrArg DFunLike.coe h) (fun _ : Fin n ↦ 0)
  have h0 := congrFun hv ⟨0, by omega⟩
  simp at h0

@[simp]
private lemma kleinInv_cubeCompRevPerm {n : ℕ} (hn : 2 ≤ n) :
    (if cubeCompRevPerm n = 1 then Multiplicative.ofAdd ((0 : ZMod 2), (0 : ZMod 2))
      else if cubeCompRevPerm n = cubeCompPerm n then Multiplicative.ofAdd (1, 0)
      else if cubeCompRevPerm n = cubeRevPerm n then Multiplicative.ofAdd (0, 1)
      else Multiplicative.ofAdd (1, 1)) = Multiplicative.ofAdd (1, 1) := by
  simp [(one_ne_cubeCompRevPerm hn).symm,
    (cubeCompPerm_ne_cubeCompRevPerm hn).symm, (cubeRevPerm_ne_cubeCompRevPerm hn).symm]

@[simp]
private lemma coe_klein_ite (n : ℕ) (c : Prop) [Decidable c]
    (x y : kleinPermSubgroup n) :
    ((if c then x else y : kleinPermSubgroup n) : Equiv.Perm (CubeVertex n)) =
      if c then (x : Equiv.Perm (CubeVertex n)) else (y : Equiv.Perm (CubeVertex n)) :=
  apply_ite Subtype.val c x y

@[simp]
private lemma zmod2_val_zero : ZMod.val (0 : ZMod 2) = 0 := rfl

@[simp]
private lemma zmod2_val_one : ZMod.val (1 : ZMod 2) = 1 := rfl

private lemma zmod2_cases (a : ZMod 2) : a = 0 ∨ a = 1 := by
  fin_cases a
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- Explicit group isomorphism from `Multiplicative (ZMod 2 × ZMod 2)` onto
`kleinPermSubgroup n` for `2 ≤ n`. -/
def kleinMulEquiv (n : ℕ) (hn : 2 ≤ n) :
    Multiplicative (ZMod 2 × ZMod 2) ≃* kleinPermSubgroup n where
  toFun x :=
    if x.toAdd.1.val = 0 then
      if x.toAdd.2.val = 0 then ⟨1, (kleinPermSubgroup n).one_mem⟩
      else ⟨cubeRevPerm n, Subgroup.subset_closure (by simp)⟩
    else
      if x.toAdd.2.val = 0 then ⟨cubeCompPerm n, Subgroup.subset_closure (by simp)⟩
      else ⟨cubeCompRevPerm n, by
        rw [← cubeCompPerm_mul_cubeRevPerm]
        exact Subgroup.mul_mem _
          (Subgroup.subset_closure (by simp))
          (Subgroup.subset_closure (by simp))⟩
  invFun g :=
    if (g : Equiv.Perm (CubeVertex n)) = 1 then Multiplicative.ofAdd (0, 0)
    else if (g : Equiv.Perm (CubeVertex n)) = cubeCompPerm n then Multiplicative.ofAdd (1, 0)
    else if (g : Equiv.Perm (CubeVertex n)) = cubeRevPerm n then Multiplicative.ofAdd (0, 1)
    else Multiplicative.ofAdd (1, 1)
  left_inv x := by
    rcases zmod2_cases x.toAdd.1 with h1 | h1 <;>
      rcases zmod2_cases x.toAdd.2 with h2 | h2
    · rw [show x = Multiplicative.ofAdd (0, 0) from Prod.ext h1 h2]
      simp
    · rw [show x = Multiplicative.ofAdd (0, 1) from Prod.ext h1 h2]
      simp [(one_ne_cubeRevPerm hn).symm, (cubeCompPerm_ne_cubeRevPerm hn).symm]
    · rw [show x = Multiplicative.ofAdd (1, 0) from Prod.ext h1 h2]
      simp [(one_ne_cubeCompPerm hn).symm]
    · rw [show x = Multiplicative.ofAdd (1, 1) from Prod.ext h1 h2]
      simp [kleinInv_cubeCompRevPerm hn]
  right_inv g := by
    rcases g with ⟨g, hg⟩
    have hg' : g ∈ (kleinPermSubgroup n : Set (Equiv.Perm (CubeVertex n))) := hg
    rw [kleinPermSubgroup_eq_set] at hg'
    rcases hg' with rfl | rfl | rfl | rfl
    · simp
    · simp [(one_ne_cubeCompPerm hn).symm]
    · simp [(one_ne_cubeRevPerm hn).symm, (cubeCompPerm_ne_cubeRevPerm hn).symm]
    · simp [kleinInv_cubeCompRevPerm hn]
  map_mul' x y := by
    have hmul1 : (x * y).toAdd.1.val = (x.toAdd.1.val + y.toAdd.1.val) % 2 :=
      ZMod.val_add x.toAdd.1 y.toAdd.1
    have hmul2 : (x * y).toAdd.2.val = (x.toAdd.2.val + y.toAdd.2.val) % 2 :=
      ZMod.val_add x.toAdd.2 y.toAdd.2
    rw [← Subtype.coe_inj]
    rw [hmul1, hmul2]
    rcases zmod2_cases x.toAdd.1 with ha1 | ha1 <;>
      rcases zmod2_cases x.toAdd.2 with hb1 | hb1 <;>
      rcases zmod2_cases y.toAdd.1 with ha2 | ha2 <;>
      rcases zmod2_cases y.toAdd.2 with hb2 | hb2 <;>
      simp [ha1, hb1, ha2, hb2]

/-- For `2 ≤ n`, the permutation subgroup `kleinPermSubgroup n` is a Klein four-group. -/
instance instIsKleinFourKleinPermSubgroup (n : ℕ) [Fact (2 ≤ n)] :
    IsKleinFour (kleinPermSubgroup n) :=
  (kleinMulEquiv n Fact.out).isKleinFour

/-- Fact witness that `2 ≤ 6` for the hexagram hypercube. -/
scoped instance instFactTwoLeSix : Fact (2 ≤ 6) := ⟨by omega⟩

/-! ### Orbits, Palindromes, and Anti-Symmetric Vertices -/

/-- The orbit of a hypercube vertex `h` under the Klein four-group `kleinPermSubgroup n`. -/
def kleinOrbit {n : ℕ} (h : CubeVertex n) : Set (CubeVertex n) :=
  MulAction.orbit (kleinPermSubgroup n) h

/-- The Klein four-group orbit of `h` equals `{h, cubeComp h, cubeRev h, cubeCompRev h}`. -/
theorem kleinOrbit_eq_insert {n : ℕ} (h : CubeVertex n) :
    kleinOrbit h = {h, cubeComp h, cubeRev h, cubeCompRev h} := by
  ext x
  rw [kleinOrbit, MulAction.mem_orbit_iff]
  constructor
  · rintro ⟨⟨g, hg⟩, rfl⟩
    have hg' : g ∈ (kleinPermSubgroup n : Set (Equiv.Perm (CubeVertex n))) := hg
    rw [kleinPermSubgroup_eq_set] at hg'
    rcases hg' with rfl | rfl | rfl | rfl <;> simp
  · rintro (rfl | rfl | rfl | rfl)
    · exact ⟨1, rfl⟩
    · exact ⟨⟨cubeCompPerm n, Subgroup.subset_closure (by simp)⟩, rfl⟩
    · exact ⟨⟨cubeRevPerm n, Subgroup.subset_closure (by simp)⟩, rfl⟩
    · exact ⟨⟨cubeCompRevPerm n, cubeCompRevPerm_mem_kleinPermSubgroup n⟩, rfl⟩

/-- A hypercube vertex `h` is a palindrome if it is invariant under bit reversal:
`cubeRev h = h`. -/
def IsPalindrome {n : ℕ} (h : CubeVertex n) : Prop := cubeRev h = h

/-- Definitional unfolding of `IsPalindrome`. -/
theorem isPalindrome_def {n : ℕ} (h : CubeVertex n) :
    IsPalindrome h ↔ cubeRev h = h := Iff.rfl

/-- Symmetry form of `IsPalindrome`: `h = cubeRev h`. -/
theorem isPalindrome_iff_eq_cubeRev {n : ℕ} (h : CubeVertex n) :
    IsPalindrome h ↔ h = cubeRev h := eq_comm

/-- Decidability of `IsPalindrome` on `CubeVertex n`. -/
instance instDecidablePredIsPalindrome (n : ℕ) :
    DecidablePred (IsPalindrome (n := n)) :=
  fun h ↦ inferInstanceAs (Decidable (cubeRev h = h))

/-- Bitwise complement preserves palindromes. -/
theorem isPalindrome_cubeComp {n : ℕ} {h : CubeVertex n} (hp : IsPalindrome h) :
    IsPalindrome (cubeComp h) := by
  rw [isPalindrome_def, ← cubeComp_cubeRev_comm, (isPalindrome_def h).mp hp]

/-- Bit reversal preserves non-palindromes. -/
theorem not_isPalindrome_cubeRev {n : ℕ} {h : CubeVertex n} (hp : ¬IsPalindrome h) :
    ¬IsPalindrome (cubeRev h) := by
  intro hpr
  apply hp
  rw [isPalindrome_def] at hpr ⊢
  rw [cubeRev_involutive n h] at hpr
  exact hpr.symm

/-- A hypercube vertex `h` is anti-symmetric if every coordinate differs from its reversed
partner: `∀ i : Fin n, h i ≠ h (Fin.rev i)`. -/
def IsAntiSymmetric {n : ℕ} (h : CubeVertex n) : Prop :=
  ∀ i : Fin n, h i ≠ h (Fin.rev i)

/-- Definitional unfolding of `IsAntiSymmetric`. -/
theorem isAntiSymmetric_def {n : ℕ} (h : CubeVertex n) :
    IsAntiSymmetric h ↔ ∀ i : Fin n, h i ≠ h (Fin.rev i) := Iff.rfl

/-- A vertex `h` is anti-symmetric if and only if `cubeRev h = cubeComp h`. -/
theorem isAntiSymmetric_iff_cubeRev_eq_cubeComp {n : ℕ} (h : CubeVertex n) :
    IsAntiSymmetric h ↔ cubeRev h = cubeComp h := by
  rw [isAntiSymmetric_def, funext_iff]
  refine ⟨fun ha i ↦ eq_flipBit_of_ne (ha i).symm, fun hc i ↦ ?_⟩
  have hci := hc i
  rw [cubeRev_apply, cubeComp_apply] at hci
  rw [hci]
  exact (flipBit_ne (h i)).symm

/-- A hexagram `h` is anti-symmetric if and only if `h i ≠ h (5 - i)` for all `i ∈ {0, 1, 2}`. -/
theorem isAntiSymmetric_hexagram_iff_fin3 (h : Hexagram) :
    IsAntiSymmetric h ↔ ∀ i : Fin 3, h ⟨i.val, by omega⟩ ≠ h ⟨5 - i.val, by omega⟩ := by
  rw [isAntiSymmetric_def]
  constructor
  · intro ha i
    simpa [Fin.rev] using ha ⟨i.val, by omega⟩
  · intro h3 i
    fin_cases i
    · exact h3 0
    · exact h3 1
    · exact h3 2
    · exact (h3 2).symm
    · exact (h3 1).symm
    · exact (h3 0).symm

/-- Decidability of `IsAntiSymmetric` on `CubeVertex n`. -/
instance instDecidablePredIsAntiSymmetric (n : ℕ) :
    DecidablePred (IsAntiSymmetric (n := n)) :=
  fun h ↦ inferInstanceAs (Decidable (∀ i : Fin n, h i ≠ h (Fin.rev i)))

/-- In positive dimension `1 ≤ n`, an anti-symmetric vertex is not a palindrome. -/
theorem not_isPalindrome_of_isAntiSymmetric {n : ℕ} (hn : 1 ≤ n) {h : CubeVertex n}
    (ha : IsAntiSymmetric h) : ¬IsPalindrome h := by
  intro hp
  have h1 : cubeRev h = cubeComp h := (isAntiSymmetric_iff_cubeRev_eq_cubeComp h).mp ha
  have h2 : cubeRev h = h := (isPalindrome_def h).mp hp
  exact cubeComp_ne_self hn h (h1.symm.trans h2)

/-- Bitwise complement preserves anti-symmetry. -/
theorem isAntiSymmetric_cubeComp {n : ℕ} {h : CubeVertex n} (ha : IsAntiSymmetric h) :
    IsAntiSymmetric (cubeComp h) := by
  rw [isAntiSymmetric_iff_cubeRev_eq_cubeComp] at ha ⊢
  rw [← cubeComp_cubeRev_comm, ha]

/-- Bit reversal preserves anti-symmetry. -/
theorem isAntiSymmetric_cubeRev {n : ℕ} {h : CubeVertex n} (ha : IsAntiSymmetric h) :
    IsAntiSymmetric (cubeRev h) := by
  rw [isAntiSymmetric_iff_cubeRev_eq_cubeComp] at ha ⊢
  rw [cubeRev_involutive n h, ha, cubeComp_involutive n h]

/-- In positive dimension `1 ≤ n`, the Klein four-group orbit of a palindrome has cardinality
`2`. -/
theorem kleinOrbit_ncard_eq_two_of_isPalindrome {n : ℕ} (hn : 1 ≤ n) {h : CubeVertex n}
    (hp : IsPalindrome h) : (kleinOrbit h).ncard = 2 := by
  have hrev : cubeRev h = h := (isPalindrome_def h).mp hp
  have hset : kleinOrbit h = {h, cubeComp h} := by
    ext x
    simp [kleinOrbit_eq_insert, cubeCompRev_def, hrev]
  rw [hset]
  exact Set.ncard_pair (cubeComp_ne_self hn h).symm

/-- In positive dimension `1 ≤ n`, the Klein four-group orbit of an anti-symmetric vertex has
cardinality `2`. -/
theorem kleinOrbit_ncard_eq_two_of_isAntiSymmetric {n : ℕ} (hn : 1 ≤ n) {h : CubeVertex n}
    (ha : IsAntiSymmetric h) : (kleinOrbit h).ncard = 2 := by
  have hrev : cubeRev h = cubeComp h := (isAntiSymmetric_iff_cubeRev_eq_cubeComp h).mp ha
  have hcr : cubeCompRev h = h := (cubeCompRev_eq_self_iff h).mpr hrev
  have hset : kleinOrbit h = {h, cubeComp h} := by
    ext x
    simp [kleinOrbit_eq_insert, hrev, hcr]
    tauto
  rw [hset]
  exact Set.ncard_pair (cubeComp_ne_self hn h).symm

/-- In positive dimension `1 ≤ n`, the Klein four-group orbit of a generic vertex (neither
palindromic nor anti-symmetric) has cardinality `4`. -/
theorem kleinOrbit_ncard_eq_four_of_generic {n : ℕ} (hn : 1 ≤ n) {h : CubeVertex n}
    (hp : ¬IsPalindrome h) (ha : ¬IsAntiSymmetric h) : (kleinOrbit h).ncard = 4 := by
  rw [kleinOrbit_eq_insert]
  have h12 : h ≠ cubeComp h := (cubeComp_ne_self hn h).symm
  have h13 : h ≠ cubeRev h := fun heq ↦ hp ((isPalindrome_def h).mpr heq.symm)
  have h14 : h ≠ cubeCompRev h := fun heq ↦
    ha ((isAntiSymmetric_iff_cubeRev_eq_cubeComp h).mpr ((cubeCompRev_eq_self_iff h).mp heq.symm))
  have h23 : cubeComp h ≠ cubeRev h := fun heq ↦
    ha ((isAntiSymmetric_iff_cubeRev_eq_cubeComp h).mpr heq.symm)
  have h24 : cubeComp h ≠ cubeCompRev h := fun heq ↦
    hp ((isPalindrome_def h).mpr ((cubeCompRev_eq_cubeComp_iff h).mp heq.symm))
  have h34 : cubeRev h ≠ cubeCompRev h := (cubeComp_ne_self hn (cubeRev h)).symm
  rw [Set.ncard_insert_of_notMem (by simp [h12, h13, h14]),
    Set.ncard_insert_of_notMem (by simp [h23, h24]),
    Set.ncard_insert_of_notMem (by simp [h34]),
    Set.ncard_singleton]

/-- In positive dimension `1 ≤ n`, every Klein four-group orbit has cardinality `2` or `4`. -/
theorem kleinOrbit_ncard_eq_two_or_four {n : ℕ} (hn : 1 ≤ n) (h : CubeVertex n) :
    (kleinOrbit h).ncard = 2 ∨ (kleinOrbit h).ncard = 4 := by
  by_cases hp : IsPalindrome h
  · exact Or.inl (kleinOrbit_ncard_eq_two_of_isPalindrome hn hp)
  · by_cases ha : IsAntiSymmetric h
    · exact Or.inl (kleinOrbit_ncard_eq_two_of_isAntiSymmetric hn ha)
    · exact Or.inr (kleinOrbit_ncard_eq_four_of_generic hn hp ha)

/-- In positive dimension `1 ≤ n`, the Klein four-group orbit of `h` has cardinality `2` if and
only if `h` is a palindrome or anti-symmetric. -/
theorem kleinOrbit_ncard_eq_two_iff {n : ℕ} (hn : 1 ≤ n) (h : CubeVertex n) :
    (kleinOrbit h).ncard = 2 ↔ IsPalindrome h ∨ IsAntiSymmetric h := by
  constructor
  · intro hcard
    by_contra hnot
    push Not at hnot
    have h4 : (kleinOrbit h).ncard = 4 :=
      kleinOrbit_ncard_eq_four_of_generic hn hnot.1 hnot.2
    omega
  · rintro (hp | ha)
    · exact kleinOrbit_ncard_eq_two_of_isPalindrome hn hp
    · exact kleinOrbit_ncard_eq_two_of_isAntiSymmetric hn ha

/-- In positive dimension `1 ≤ n`, the Klein four-group orbit of `h` has cardinality `4` if and
only if `h` is neither a palindrome nor anti-symmetric. -/
theorem kleinOrbit_ncard_eq_four_iff {n : ℕ} (hn : 1 ≤ n) (h : CubeVertex n) :
    (kleinOrbit h).ncard = 4 ↔ ¬IsPalindrome h ∧ ¬IsAntiSymmetric h := by
  constructor
  · intro hcard
    refine ⟨fun hp ↦ ?_, fun ha ↦ ?_⟩
    · have h2 : (kleinOrbit h).ncard = 2 := kleinOrbit_ncard_eq_two_of_isPalindrome hn hp
      omega
    · have h2 : (kleinOrbit h).ncard = 2 := kleinOrbit_ncard_eq_two_of_isAntiSymmetric hn ha
      omega
  · rintro ⟨hp, ha⟩
    exact kleinOrbit_ncard_eq_four_of_generic hn hp ha

/-- Not every hexagram in a size-2 Klein four-group orbit is a palindrome (fixed by `cubeRev`):
the anti-symmetric hexagram `(0, 0, 0, 1, 1, 1)` has orbit cardinality `2` and satisfies
`¬IsPalindrome h`. -/
theorem not_forall_sizeTwoOrbit_isPalindrome_hexagram :
    ¬ ∀ h : Hexagram, (kleinOrbit h).ncard = 2 → IsPalindrome h := by
  intro hall
  let h : Hexagram := fun i ↦ if i.val < 3 then 0 else 1
  have ha : IsAntiSymmetric h := by
    intro i
    fin_cases i <;> decide
  exact not_isPalindrome_of_isAntiSymmetric (by omega : 1 ≤ 6) ha
    (hall h (kleinOrbit_ncard_eq_two_of_isAntiSymmetric (by omega : 1 ≤ 6) ha))

/-! ### Hamming Distances and the No-Conflict Trichotomy -/

private lemma natAbs_sub_finTwo (a b : Fin 2) :
    Int.natAbs ((a : ℤ) - (b : ℤ)) = if a ≠ b then 1 else 0 := by
  fin_cases a <;> fin_cases b <;> rfl

/-- The Hamming distance between two vertices of `CubeVertex n` equals the sum of
`Int.natAbs ((h₁ i : ℤ) - (h₂ i : ℤ))` over all coordinates `i : Fin n`. -/
theorem hammingDist_eq_sum_natAbs {n : ℕ} (h₁ h₂ : CubeVertex n) :
    hammingDist h₁ h₂ = ∑ i : Fin n, Int.natAbs ((h₁ i : ℤ) - (h₂ i : ℤ)) := by
  rw [hammingDist, Finset.card_filter]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  exact (natAbs_sub_finTwo (h₁ i) (h₂ i)).symm

/-- Every vertex of `CubeVertex n` has Hamming distance `n` to its bitwise complement. -/
theorem hammingDist_cubeComp {n : ℕ} (h : CubeVertex n) :
    hammingDist h (cubeComp h) = n := by
  have hfilt : (Finset.univ.filter fun i : Fin n ↦ h i ≠ cubeComp h i) = Finset.univ :=
    Finset.filter_eq_self.mpr fun i _ ↦ (flipBit_ne (h i)).symm
  rw [hammingDist, hfilt, Finset.card_univ, Fintype.card_fin]

/-- The Hamming distance from `h` to `cubeRev h` is at most `n`. -/
theorem hammingDist_cubeRev_le {n : ℕ} (h : CubeVertex n) :
    hammingDist h (cubeRev h) ≤ n := by
  simpa using hammingDist_le_card_fintype (x := h) (y := cubeRev h)

/-- The Hamming distance from `h` to `cubeRev h` equals `n` if and only if `h` is
anti-symmetric. -/
theorem hammingDist_cubeRev_eq_iff {n : ℕ} (h : CubeVertex n) :
    hammingDist h (cubeRev h) = n ↔ IsAntiSymmetric h := by
  rw [hammingDist, isAntiSymmetric_def]
  constructor
  · intro hcard i
    exact Finset.filter_eq_self.mp (Finset.eq_univ_of_card _ (by simpa using hcard)) i
      (Finset.mem_univ i)
  · intro ha
    have hfilt : (Finset.univ.filter fun j : Fin n ↦ h j ≠ cubeRev h j) = Finset.univ :=
      Finset.filter_eq_self.mpr fun j _ ↦ ha j
    rw [hfilt, Finset.card_univ, Fintype.card_fin]

/-- The Hamming distance from `h` to `cubeRev h` equals `n` if and only if
`cubeRev h = cubeComp h`. -/
theorem hammingDist_cubeRev_eq_iff' {n : ℕ} (h : CubeVertex n) :
    hammingDist h (cubeRev h) = n ↔ cubeRev h = cubeComp h :=
  (hammingDist_cubeRev_eq_iff h).trans (isAntiSymmetric_iff_cubeRev_eq_cubeComp h)

/-- For any vertex `h`, the Hamming distances to `cubeRev h` and `cubeCompRev h` sum to `n`. -/
theorem hammingDist_cubeRev_add_cubeCompRev {n : ℕ} (h : CubeVertex n) :
    hammingDist h (cubeRev h) + hammingDist h (cubeCompRev h) = n := by
  rw [hammingDist, hammingDist, Finset.card_filter, Finset.card_filter, ← Finset.sum_add_distrib]
  have hsum : ∑ i : Fin n,
      ((if h i ≠ cubeRev h i then 1 else 0) + (if h i ≠ cubeCompRev h i then 1 else 0)) =
      ∑ _i : Fin n, 1 := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [cubeRev_apply, cubeCompRev_apply]
    rcases Fin.exists_fin_two.mp ⟨h i, rfl⟩ with ha | ha <;>
      rcases Fin.exists_fin_two.mp ⟨h (Fin.rev i), rfl⟩ with hb | hb <;>
      simp [ha, hb]
  rw [hsum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]

/-- When `cubeRev h ≠ h` and `cubeRev h ≠ cubeComp h`, reversal is strictly closer in Hamming
distance than bitwise complement. -/
theorem hammingDist_cubeRev_lt_cubeComp {n : ℕ} {h : CubeVertex n}
    (h1 : cubeRev h ≠ h) (h2 : cubeRev h ≠ cubeComp h) :
    hammingDist h (cubeRev h) < hammingDist h (cubeComp h) := by
  rcases Nat.eq_zero_or_pos n with rfl | _
  · exact absurd (Subsingleton.elim (cubeRev h) h) h1
  · rw [hammingDist_cubeComp]
    exact lt_of_le_of_ne (hammingDist_cubeRev_le h) ((hammingDist_cubeRev_eq_iff' h).not.mpr h2)

/-- Counterexample showing that without the guard `cubeRev h ≠ h` in the first branch, the
first and third clauses of the no-conflict trichotomy are not mutually exclusive: for `1 ≤ n`,
the all-zero palindrome satisfies both `hammingDist h (cubeRev h) < hammingDist h (cubeComp h) = n`
and `cubeRev h = h`. -/
theorem not_forall_noConflict_unguarded_exclusive {n : ℕ} (hn : 1 ≤ n) :
    ¬ ∀ h : CubeVertex n,
      ¬ ((hammingDist h (cubeRev h) < hammingDist h (cubeComp h) ∧
          hammingDist h (cubeComp h) = n) ∧
        cubeRev h = h) := by
  intro hall
  let h : CubeVertex n := fun _ ↦ 0
  have hrev : cubeRev h = h := rfl
  refine hall h ⟨⟨?_, hammingDist_cubeComp h⟩, hrev⟩
  rw [hrev, hammingDist_self, hammingDist_cubeComp]
  omega

/-- No-Conflict Trichotomy: for `1 ≤ n` and every `h : CubeVertex n`, exactly one of the
following three mutually exclusive conditions holds:
1. `cubeRev h ≠ h` and `hammingDist h (cubeRev h) < hammingDist h (cubeComp h) = n`
   (reversal is non-trivial and strictly cheaper than complement),
2. `cubeRev h = cubeComp h` and both Hamming distances equal `n` (reversal and complement
   coincide), or
3. `cubeRev h = h` (`h` is a palindrome, so reversal is trivial). -/
theorem noConflict_trichotomy {n : ℕ} (hn : 1 ≤ n) (h : CubeVertex n) :
    ((cubeRev h ≠ h ∧ hammingDist h (cubeRev h) < hammingDist h (cubeComp h) ∧
        hammingDist h (cubeComp h) = n) ∨
      (cubeRev h = cubeComp h ∧ hammingDist h (cubeRev h) = n ∧
        hammingDist h (cubeComp h) = n) ∨
      cubeRev h = h) ∧
    ¬((cubeRev h ≠ h ∧ hammingDist h (cubeRev h) < hammingDist h (cubeComp h) ∧
        hammingDist h (cubeComp h) = n) ∧
      (cubeRev h = cubeComp h ∧ hammingDist h (cubeRev h) = n ∧
        hammingDist h (cubeComp h) = n)) ∧
    ¬((cubeRev h ≠ h ∧ hammingDist h (cubeRev h) < hammingDist h (cubeComp h) ∧
        hammingDist h (cubeComp h) = n) ∧
      cubeRev h = h) ∧
    ¬((cubeRev h = cubeComp h ∧ hammingDist h (cubeRev h) = n ∧
        hammingDist h (cubeComp h) = n) ∧
      cubeRev h = h) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · by_cases hp : cubeRev h = h
    · exact Or.inr (Or.inr hp)
    · by_cases ha : cubeRev h = cubeComp h
      · exact Or.inr (Or.inl ⟨ha, (hammingDist_cubeRev_eq_iff' h).mpr ha, hammingDist_cubeComp h⟩)
      · exact Or.inl ⟨hp, hammingDist_cubeRev_lt_cubeComp hp ha, hammingDist_cubeComp h⟩
  · rintro ⟨⟨_, hlt, _⟩, ⟨_, hrev, hcomp⟩⟩
    omega
  · rintro ⟨⟨hne, _⟩, heq⟩
    exact hne heq
  · rintro ⟨⟨hrev_comp, _⟩, hrev_self⟩
    exact cubeComp_ne_self hn h (hrev_comp.symm.trans hrev_self)

/-! ### Reverse-Priority Partner Function -/

/-- The reverse-priority partner map on `CubeVertex n`: pair `h` with `cubeComp h` if `h` is a
palindrome, and with `cubeRev h` otherwise. -/
def priorityPartner {n : ℕ} (h : CubeVertex n) : CubeVertex n :=
  if IsPalindrome h then cubeComp h else cubeRev h

/-- Definitional unfolding of `priorityPartner`. -/
theorem priorityPartner_def {n : ℕ} (h : CubeVertex n) :
    priorityPartner h = if IsPalindrome h then cubeComp h else cubeRev h := rfl

/-- On palindromes, `priorityPartner` returns `cubeComp h`. -/
@[simp]
theorem priorityPartner_of_isPalindrome {n : ℕ} {h : CubeVertex n} (hp : IsPalindrome h) :
    priorityPartner h = cubeComp h := by
  simp [priorityPartner_def, hp]

/-- On non-palindromes, `priorityPartner` returns `cubeRev h`. -/
@[simp]
theorem priorityPartner_of_not_isPalindrome {n : ℕ} {h : CubeVertex n} (hp : ¬IsPalindrome h) :
    priorityPartner h = cubeRev h := by
  simp [priorityPartner_def, hp]

/-- The reverse-priority partner map `priorityPartner` is an involution on `CubeVertex n`. -/
theorem priorityPartner_involutive (n : ℕ) :
    Function.Involutive (priorityPartner (n := n)) := by
  intro h
  by_cases hp : IsPalindrome h
  · rw [priorityPartner_of_isPalindrome hp,
      priorityPartner_of_isPalindrome (isPalindrome_cubeComp hp),
      cubeComp_involutive n h]
  · rw [priorityPartner_of_not_isPalindrome hp,
      priorityPartner_of_not_isPalindrome (not_isPalindrome_cubeRev hp),
      cubeRev_involutive n h]

/-- In positive dimension `1 ≤ n`, `priorityPartner` has no fixed points. -/
theorem priorityPartner_ne_self {n : ℕ} (hn : 1 ≤ n) (h : CubeVertex n) :
    priorityPartner h ≠ h := by
  by_cases hp : IsPalindrome h
  · rw [priorityPartner_of_isPalindrome hp]
    exact cubeComp_ne_self hn h
  · rw [priorityPartner_of_not_isPalindrome hp]
    exact fun heq ↦ hp ((isPalindrome_def h).mpr heq)

/-- `priorityPartner` commutes with bitwise complement `cubeComp`. -/
theorem priorityPartner_cubeComp {n : ℕ} (h : CubeVertex n) :
    priorityPartner (cubeComp h) = cubeComp (priorityPartner h) := by
  by_cases hp : IsPalindrome h
  · rw [priorityPartner_of_isPalindrome hp,
      priorityPartner_of_isPalindrome (isPalindrome_cubeComp hp)]
  · have hpc : ¬IsPalindrome (cubeComp h) := fun hcc ↦
      hp (by simpa [cubeComp_involutive n h] using isPalindrome_cubeComp hcc)
    rw [priorityPartner_of_not_isPalindrome hp,
      priorityPartner_of_not_isPalindrome hpc,
      cubeComp_cubeRev_comm]

/-- `priorityPartner` commutes with bit reversal `cubeRev`. -/
theorem priorityPartner_cubeRev {n : ℕ} (h : CubeVertex n) :
    priorityPartner (cubeRev h) = cubeRev (priorityPartner h) := by
  by_cases hp : IsPalindrome h
  · have hrev : cubeRev h = h := (isPalindrome_def h).mp hp
    rw [hrev, priorityPartner_of_isPalindrome hp, ← cubeComp_cubeRev_comm, hrev]
  · rw [priorityPartner_of_not_isPalindrome hp,
      priorityPartner_of_not_isPalindrome (not_isPalindrome_cubeRev hp)]

/-- The Hamming distance to `priorityPartner h` never exceeds the Hamming distance to
`cubeComp h`. -/
theorem hammingDist_priorityPartner_le_cubeComp {n : ℕ} (h : CubeVertex n) :
    hammingDist h (priorityPartner h) ≤ hammingDist h (cubeComp h) := by
  by_cases hp : IsPalindrome h
  · rw [priorityPartner_of_isPalindrome hp]
  · rw [priorityPartner_of_not_isPalindrome hp, hammingDist_cubeComp]
    exact hammingDist_cubeRev_le h

/-- For generic vertices (neither palindromic nor anti-symmetric), the Hamming distance to
`priorityPartner h` is strictly less than the Hamming distance to `cubeComp h`. -/
theorem hammingDist_priorityPartner_lt_cubeComp {n : ℕ} {h : CubeVertex n}
    (hp : ¬IsPalindrome h) (ha : ¬IsAntiSymmetric h) :
    hammingDist h (priorityPartner h) < hammingDist h (cubeComp h) := by
  rw [priorityPartner_of_not_isPalindrome hp]
  exact hammingDist_cubeRev_lt_cubeComp
    ((isPalindrome_def h).not.mp hp)
    ((isAntiSymmetric_iff_cubeRev_eq_cubeComp h).not.mp ha)

/-! ### Hamming Weight (`hammingNorm`) Identities -/

/-- The Hamming weight `hammingNorm h` of a vertex `h : CubeVertex n` counts the coordinates
equal to `1`. -/
theorem hammingNorm_cubeVertex_eq_card_eq_one {n : ℕ} (h : CubeVertex n) :
    hammingNorm h = (Finset.univ.filter fun i : Fin n ↦ h i = 1).card := by
  rw [hammingNorm]
  refine congrArg Finset.card (Finset.filter_congr fun i _ ↦ ?_)
  rcases Fin.exists_fin_two.mp ⟨h i, rfl⟩ with hi | hi <;> simp [hi]

/-- The Hamming weight of `h : CubeVertex n` is at most `n`. -/
theorem hammingNorm_cubeVertex_le {n : ℕ} (h : CubeVertex n) : hammingNorm h ≤ n := by
  simpa using hammingNorm_le_card_fintype (x := h)

/-- Bit reversal preserves Hamming weight on `CubeVertex n`. -/
@[simp]
theorem hammingNorm_cubeRev {n : ℕ} (h : CubeVertex n) :
    hammingNorm (cubeRev h) = hammingNorm h :=
  Equiv.hammingNorm_comp Fin.rev_involutive.toPerm h

/-- Bitwise complement transforms Hamming weight `w` into `n - w`. -/
theorem hammingNorm_cubeComp {n : ℕ} (h : CubeVertex n) :
    hammingNorm (cubeComp h) = n - hammingNorm h := by
  rw [hammingNorm, hammingNorm, Finset.card_filter, Finset.card_filter]
  have hsum :
      (∑ i : Fin n, if cubeComp h i ≠ 0 then 1 else 0) +
        (∑ i : Fin n, if h i ≠ 0 then 1 else 0) =
      ∑ _i : Fin n, 1 := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rcases Fin.exists_fin_two.mp ⟨h i, rfl⟩ with hi | hi <;> simp [cubeComp_apply, hi]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at hsum
  omega

/-- Composition `cubeCompRev` transforms Hamming weight `w` into `n - w`. -/
theorem hammingNorm_cubeCompRev {n : ℕ} (h : CubeVertex n) :
    hammingNorm (cubeCompRev h) = n - hammingNorm h := by
  rw [cubeCompRev_def, hammingNorm_cubeComp, hammingNorm_cubeRev]

/-- Complement preserves Hamming weight iff `2 * hammingNorm h = n`. -/
theorem hammingNorm_cubeComp_eq_iff {n : ℕ} (h : CubeVertex n) :
    hammingNorm (cubeComp h) = hammingNorm h ↔ 2 * hammingNorm h = n := by
  have hle := hammingNorm_cubeVertex_le h
  rw [hammingNorm_cubeComp]
  omega

/-- `cubeCompRev` preserves Hamming weight iff `2 * hammingNorm h = n`. -/
theorem hammingNorm_cubeCompRev_eq_iff {n : ℕ} (h : CubeVertex n) :
    hammingNorm (cubeCompRev h) = hammingNorm h ↔ 2 * hammingNorm h = n := by
  have hle := hammingNorm_cubeVertex_le h
  rw [hammingNorm_cubeCompRev]
  omega

end Papers.arxiv_2601_07175
