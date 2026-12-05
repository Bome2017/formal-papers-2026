module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vivek Bhabani Lama, Suhas B N,
   "Invertibility of Anticommutator and Commutators of Higher Degree of n-potent Elements",
   arXiv:2607.08139 (2026-07-09), https://arxiv.org/abs/2607.08139. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.TriangularSubring
public import PaperLib.RingTheory.Noetherian.FormalTriangular
public import Mathlib.LinearAlgebra.Matrix.Action
public import Papers.arxiv_2607_08139.Defs

import Papers.arxiv_2607_08139.HigherCommutators

/-!
# Properties K_n and \overline{K_n} on Subrings of Matrix Rings

This module formalizes Section 3 of Lama and Suhas B N (`arXiv:2607.08139`), studying Properties
`K_n` and `\overline{K_n}` on constant-diagonal upper-triangular matrix subrings `D_m(S)`,
upper-triangular matrix subrings `T_m(S)`, general unital subrings, and formal triangular matrix
rings `FormalTriangular S₁ S₂ M`.

## Main declarations

- `Papers.arxiv_2607_08139.propertyK_two_iff_exists_idempotents_commutator`,
  `Papers.arxiv_2607_08139.propertyKBar_two_iff_exists_idempotents_anticommutator`,
  `Papers.arxiv_2607_08139.propertyKBar_two_of_propertyK_two`: idempotent characterizations of
  Properties `K_2` and `\overline{K_2}` and the implication `PropertyK S 2 → PropertyKBar S 2`.
- `Papers.arxiv_2607_08139.constDiagDiagRingHom`,
  `Papers.arxiv_2607_08139.constDiagScalarRingHom`,
  `Papers.arxiv_2607_08139.upperTriangularDiagRingHom`,
  `Papers.arxiv_2607_08139.constDiagToUpperTriangularRingHom` (with `_def` and `_apply` APIs):
  canonical diagonal projections, scalar embedding, and subring inclusion between `D_m(S)`,
  `T_m(S)`, and `S`.
- `Papers.arxiv_2607_08139.constDiagUpperTriangularSubring_propertyK_iff`,
  `Papers.arxiv_2607_08139.constDiagUpperTriangularSubring_propertyKBar_iff`: invariance of
  Properties `K_n` and `\overline{K_n}` for `D_m(S)` (`1 ≤ m`) and all `n : ℕ`.
- `Papers.arxiv_2607_08139.propertyK_of_subring`,
  `Papers.arxiv_2607_08139.propertyKBar_of_subring`: subring inheritance of Properties `K_n` and
  `\overline{K_n}`.
- `Papers.arxiv_2607_08139.upperTriangularSubring_propertyK_iff`,
  `Papers.arxiv_2607_08139.upperTriangularSubring_propertyKBar_iff`,
  `Papers.arxiv_2607_08139.upperTriangularSubring_propertyK_two_iff`,
  `Papers.arxiv_2607_08139.upperTriangularSubring_propertyKBar_two_iff`: invariance of Properties
  `K_n` and `\overline{K_n}` for `T_m(S)` (`1 ≤ m`) and all `n : ℕ`, with `n = 2` corollaries.
- `Papers.arxiv_2607_08139.formalTriangular_propertyK_iff`,
  `Papers.arxiv_2607_08139.formalTriangular_propertyKBar_iff`,
  `Papers.arxiv_2607_08139.formalTriangular_propertyK_two_iff`,
  `Papers.arxiv_2607_08139.formalTriangular_propertyKBar_two_iff`: invariance of Properties `K_n`
  and `\overline{K_n}` for `FormalTriangular S₁ S₂ M` and all `n : ℕ`, with `n = 2` corollaries.
- `Papers.arxiv_2607_08139.matrix2_rat_propertyK_two`,
  `Papers.arxiv_2607_08139.matrix2_rat_propertyKBar_two`,
  `Papers.arxiv_2607_08139.matrix2_rat_propertyK_three`,
  `Papers.arxiv_2607_08139.matrix2_rat_propertyKBar_three`,
  `Papers.arxiv_2607_08139.not_propertyK_two_of_commRing`,
  `witness_constDiag_upperTriangular_formalTriangular`: positive and negative
  non-vacuity witnesses on `Matrix (Fin 2) (Fin 2) ℚ`, commutative rings, `D_2`, `T_2`, and
  `FormalTriangular`.

## Source correspondence

- `main.tex` (`arXiv:2607.08139`):
  - `\label{REM: K_n and K_n bar}` (1)–(2):
    `Papers.arxiv_2607_08139.propertyK_two_iff_exists_idempotents_commutator`,
    `Papers.arxiv_2607_08139.propertyKBar_two_iff_exists_idempotents_anticommutator`,
    `Papers.arxiv_2607_08139.propertyKBar_two_of_propertyK_two`.
  - `\label{THM: Property Kn for D_m(S)}` (1)–(2):
    `Papers.arxiv_2607_08139.constDiagUpperTriangularSubring_propertyK_iff`,
    `Papers.arxiv_2607_08139.constDiagUpperTriangularSubring_propertyKBar_iff` (proved for all
    `n : ℕ`).
  - `\label{LEM: Kn and Kn bar on subrings}`:
    `Papers.arxiv_2607_08139.propertyK_of_subring`,
    `Papers.arxiv_2607_08139.propertyKBar_of_subring` (proved for all `n : ℕ`).
  - `\label{THM: Property Kn for T_m(S)}` (1)–(2):
    `Papers.arxiv_2607_08139.upperTriangularSubring_propertyK_iff`,
    `Papers.arxiv_2607_08139.upperTriangularSubring_propertyKBar_iff` (proved for all `n : ℕ`).
  - `\label{COR: Property K2 for T_m(S)}` (1)–(2):
    `Papers.arxiv_2607_08139.upperTriangularSubring_propertyK_two_iff`,
    `Papers.arxiv_2607_08139.upperTriangularSubring_propertyKBar_two_iff`.
  - `\label{THM: Property Kn for triangular matrix rings}` (1)–(2):
    `Papers.arxiv_2607_08139.formalTriangular_propertyK_iff`,
    `Papers.arxiv_2607_08139.formalTriangular_propertyKBar_iff` (proved for all `n : ℕ`).
  - `\label{COR: Property K2 for triangular matrix rings}` (1)–(2):
    `Papers.arxiv_2607_08139.formalTriangular_propertyK_two_iff`,
    `Papers.arxiv_2607_08139.formalTriangular_propertyKBar_two_iff`.
-/

public section

namespace Papers.arxiv_2607_08139

/-! ### Degree-2 Specializations: Properties `K_2` and `\overline{K_2}` -/

/-- A ring `S` satisfies Property `K_2` if and only if there exist idempotent elements `a, b : S`
whose commutator `a * b - b * a` is a unit. -/
theorem propertyK_two_iff_exists_idempotents_commutator (S : Type*) [Ring S] :
    PropertyK S 2 ↔
      ∃ a b : S, IsIdempotentElem a ∧ IsIdempotentElem b ∧ IsUnit (a * b - b * a) := by
  rw [propertyK_iff]
  constructor
  · rintro ⟨a, b, ha, hb, hL, _⟩
    refine ⟨a, b, (isNPotent_two_iff_isIdempotentElem a).mp ha,
      (isNPotent_two_iff_isIdempotentElem b).mp hb, ?_⟩
    simpa [higherLeftCommutator_two] using hL
  · rintro ⟨a, b, ha, hb, hcomm⟩
    have hL : IsUnit (higherLeftCommutator a b 2) := by
      simpa [higherLeftCommutator_two] using hcomm
    have hR : IsUnit (higherRightCommutator a b 2) :=
      (isUnit_higherLeftCommutator_two_iff_higherRightCommutator_two a b).mp hL
    exact ⟨a, b, (isNPotent_two_iff_isIdempotentElem a).mpr ha,
      (isNPotent_two_iff_isIdempotentElem b).mpr hb, hL, hR⟩

/-- A ring `S` satisfies Property `\overline{K_2}` if and only if there exist idempotent elements
`a, b : S` whose anticommutator `a * b + b * a` is a unit. -/
theorem propertyKBar_two_iff_exists_idempotents_anticommutator (S : Type*) [Ring S] :
    PropertyKBar S 2 ↔
      ∃ a b : S, IsIdempotentElem a ∧ IsIdempotentElem b ∧ IsUnit (a * b + b * a) := by
  rw [propertyKBar_iff]
  constructor
  · rintro ⟨a, b, ha, hb, hA⟩
    refine ⟨a, b, (isNPotent_two_iff_isIdempotentElem a).mp ha,
      (isNPotent_two_iff_isIdempotentElem b).mp hb, ?_⟩
    simpa [higherAnticommutator_two] using hA
  · rintro ⟨a, b, ha, hb, hA⟩
    exact ⟨a, b, (isNPotent_two_iff_isIdempotentElem a).mpr ha,
      (isNPotent_two_iff_isIdempotentElem b).mpr hb,
      by simpa [higherAnticommutator_two] using hA⟩

/-- Any ring satisfying Property `K_2` also satisfies Property `\overline{K_2}`. -/
theorem propertyKBar_two_of_propertyK_two {S : Type*} [Ring S] (h : PropertyK S 2) :
    PropertyKBar S 2 := by
  rw [propertyK_iff] at h
  rw [propertyKBar_iff]
  obtain ⟨a, b, ha, hb, hL, _⟩ := h
  exact ⟨a, b, ha, hb, isUnit_higherAnticommutator_two_of_isUnit_higherLeftCommutator
    ((isNPotent_two_iff_isIdempotentElem a).mp ha)
    ((isNPotent_two_iff_isIdempotentElem b).mp hb) hL⟩

/-! ### Canonical Ring Homomorphisms for `D_m(S)` and `T_m(S)` -/

/-- Diagonal projection `D_m(S) →+* S` extracting the `(0, 0)` entry for `1 ≤ m`. -/
def constDiagDiagRingHom (m : ℕ) (hm : 1 ≤ m) (S : Type*) [Ring S] :
    Matrix.constDiagUpperTriangularSubring m S →+* S where
  toFun M := M.1 ⟨0, hm⟩ ⟨0, hm⟩
  map_one' := Matrix.one_apply_eq (⟨0, hm⟩ : Fin m)
  map_mul' A B := by
    have hA := (Matrix.mem_constDiagUpperTriangularSubring.mp A.2).1
    have hB := (Matrix.mem_constDiagUpperTriangularSubring.mp B.2).1
    exact Matrix.mul_apply_diag_of_isUpperTriangular hA hB ⟨0, hm⟩
  map_zero' := rfl
  map_add' _ _ := rfl

/-- Unfolding lemma for `Ring.HigherCommutator.constDiagDiagRingHom`. -/
theorem constDiagDiagRingHom_def (m : ℕ) (hm : 1 ≤ m) (S : Type*) [Ring S] :
    ⇑(constDiagDiagRingHom m hm S) = fun M ↦ M.1 ⟨0, hm⟩ ⟨0, hm⟩ := by
  rfl

@[simp, grind =]
theorem constDiagDiagRingHom_apply (m : ℕ) (hm : 1 ≤ m) (S : Type*) [Ring S]
    (M : Matrix.constDiagUpperTriangularSubring m S) :
    constDiagDiagRingHom m hm S M = M.1 ⟨0, hm⟩ ⟨0, hm⟩ := by
  rfl

/-- Scalar embedding `S →+* D_m(S)` sending `s` to the constant diagonal matrix `s • 1`. -/
def constDiagScalarRingHom (m : ℕ) (S : Type*) [Ring S] :
    S →+* Matrix.constDiagUpperTriangularSubring m S where
  toFun s := ⟨Matrix.diagonal (fun _ ↦ s),
    Matrix.diagonal_const_mem_constDiagUpperTriangularSubring s⟩
  map_one' := Subtype.ext Matrix.diagonal_one
  map_mul' a b := Subtype.ext (Matrix.diagonal_mul_diagonal (fun _ ↦ a) (fun _ ↦ b)).symm
  map_zero' := Subtype.ext Matrix.diagonal_zero
  map_add' a b := Subtype.ext (Matrix.diagonal_add (fun _ ↦ a) (fun _ ↦ b)).symm

/-- Unfolding lemma for `Ring.HigherCommutator.constDiagScalarRingHom`. -/
theorem constDiagScalarRingHom_def (m : ℕ) (S : Type*) [Ring S] :
    ⇑(constDiagScalarRingHom m S) = fun s ↦
      ⟨Matrix.diagonal (fun _ ↦ s),
        Matrix.diagonal_const_mem_constDiagUpperTriangularSubring s⟩ := by
  rfl

@[simp, grind =]
theorem constDiagScalarRingHom_apply (m : ℕ) (S : Type*) [Ring S] (s : S) :
    constDiagScalarRingHom m S s =
      ⟨Matrix.diagonal (fun _ ↦ s),
        Matrix.diagonal_const_mem_constDiagUpperTriangularSubring s⟩ := by
  rfl

/-- Diagonal projection `T_m(S) →+* S` extracting the `(i, i)` entry. -/
def upperTriangularDiagRingHom (m : ℕ) (i : Fin m) (S : Type*) [Ring S] :
    Matrix.upperTriangularSubring (Fin m) S →+* S where
  toFun M := M.1 i i
  map_one' := Matrix.one_apply_eq i
  map_mul' A B := Matrix.mul_apply_diag_of_isUpperTriangular
    (Matrix.mem_upperTriangularSubring.mp A.2) (Matrix.mem_upperTriangularSubring.mp B.2) i
  map_zero' := rfl
  map_add' _ _ := rfl

/-- Unfolding lemma for `Ring.HigherCommutator.upperTriangularDiagRingHom`. -/
theorem upperTriangularDiagRingHom_def (m : ℕ) (i : Fin m) (S : Type*) [Ring S] :
    ⇑(upperTriangularDiagRingHom m i S) = fun M ↦ M.1 i i := by
  rfl

@[simp, grind =]
theorem upperTriangularDiagRingHom_apply (m : ℕ) (i : Fin m) (S : Type*) [Ring S]
    (M : Matrix.upperTriangularSubring (Fin m) S) :
    upperTriangularDiagRingHom m i S M = M.1 i i := by
  rfl

/-- Canonical subring inclusion `D_m(S) →+* T_m(S)`. -/
def constDiagToUpperTriangularRingHom (m : ℕ) (S : Type*) [Ring S] :
    Matrix.constDiagUpperTriangularSubring m S →+* Matrix.upperTriangularSubring (Fin m) S :=
  Subring.inclusion Matrix.constDiagUpperTriangularSubring_le_upperTriangularSubring

/-- Unfolding lemma for `Ring.HigherCommutator.constDiagToUpperTriangularRingHom`. -/
theorem constDiagToUpperTriangularRingHom_def (m : ℕ) (S : Type*) [Ring S] :
    constDiagToUpperTriangularRingHom m S =
      Subring.inclusion Matrix.constDiagUpperTriangularSubring_le_upperTriangularSubring := by
  rfl

@[simp, grind =]
theorem constDiagToUpperTriangularRingHom_apply (m : ℕ) (S : Type*) [Ring S]
    (M : Matrix.constDiagUpperTriangularSubring m S) :
    constDiagToUpperTriangularRingHom m S M =
      ⟨M.1, Matrix.constDiagUpperTriangularSubring_le_upperTriangularSubring M.2⟩ := by
  rfl

/-! ### Properties `K_n` and `\overline{K_n}` for `D_m(S)`, Subrings, and `T_m(S)` -/

/-- For `1 ≤ m` and `n : ℕ`, `D_m(S)` satisfies Property `K_n` if and only if `S` satisfies
Property `K_n`. -/
theorem constDiagUpperTriangularSubring_propertyK_iff {S : Type*} [Ring S] {m : ℕ} (hm : 1 ≤ m)
    (n : ℕ) :
    PropertyK (Matrix.constDiagUpperTriangularSubring m S) n ↔ PropertyK S n :=
  ⟨fun h ↦ h.map (constDiagDiagRingHom m hm S), fun h ↦ h.map (constDiagScalarRingHom m S)⟩

/-- For `1 ≤ m` and `n : ℕ`, `D_m(S)` satisfies Property `\overline{K_n}` if and only if `S`
satisfies Property `\overline{K_n}`. -/
theorem constDiagUpperTriangularSubring_propertyKBar_iff {S : Type*} [Ring S] {m : ℕ}
    (hm : 1 ≤ m) (n : ℕ) :
    PropertyKBar (Matrix.constDiagUpperTriangularSubring m S) n ↔ PropertyKBar S n :=
  ⟨fun h ↦ h.map (constDiagDiagRingHom m hm S), fun h ↦ h.map (constDiagScalarRingHom m S)⟩

/-- If a unital subring `S₂` of `S₁` satisfies Property `K_n`, then `S₁` satisfies
Property `K_n`. -/
theorem propertyK_of_subring {S₁ : Type*} [Ring S₁] (S₂ : Subring S₁) {n : ℕ}
    (h : PropertyK S₂ n) : PropertyK S₁ n :=
  h.map S₂.subtype

/-- If a unital subring `S₂` of `S₁` satisfies Property `\overline{K_n}`, then `S₁` satisfies
Property `\overline{K_n}`. -/
theorem propertyKBar_of_subring {S₁ : Type*} [Ring S₁] (S₂ : Subring S₁) {n : ℕ}
    (h : PropertyKBar S₂ n) : PropertyKBar S₁ n :=
  h.map S₂.subtype

/-- For `1 ≤ m` and `n : ℕ`, `T_m(S)` satisfies Property `K_n` if and only if `S` satisfies
Property `K_n`. -/
theorem upperTriangularSubring_propertyK_iff {S : Type*} [Ring S] {m : ℕ} (hm : 1 ≤ m) (n : ℕ) :
    PropertyK (Matrix.upperTriangularSubring (Fin m) S) n ↔ PropertyK S n :=
  ⟨fun h ↦ h.map (upperTriangularDiagRingHom m ⟨0, hm⟩ S),
    fun h ↦ ((constDiagUpperTriangularSubring_propertyK_iff hm n).mpr h).map
      (constDiagToUpperTriangularRingHom m S)⟩

/-- For `1 ≤ m` and `n : ℕ`, `T_m(S)` satisfies Property `\overline{K_n}` if and only if `S`
satisfies Property `\overline{K_n}`. -/
theorem upperTriangularSubring_propertyKBar_iff {S : Type*} [Ring S] {m : ℕ} (hm : 1 ≤ m)
    (n : ℕ) :
    PropertyKBar (Matrix.upperTriangularSubring (Fin m) S) n ↔ PropertyKBar S n :=
  ⟨fun h ↦ h.map (upperTriangularDiagRingHom m ⟨0, hm⟩ S),
    fun h ↦ ((constDiagUpperTriangularSubring_propertyKBar_iff hm n).mpr h).map
      (constDiagToUpperTriangularRingHom m S)⟩

/-- For `1 ≤ m`, `T_m(S)` satisfies Property `K_2` if and only if `S` satisfies Property `K_2`. -/
theorem upperTriangularSubring_propertyK_two_iff {S : Type*} [Ring S] {m : ℕ} (hm : 1 ≤ m) :
    PropertyK (Matrix.upperTriangularSubring (Fin m) S) 2 ↔ PropertyK S 2 :=
  upperTriangularSubring_propertyK_iff hm 2

/-- For `1 ≤ m`, `T_m(S)` satisfies Property `\overline{K_2}` if and only if `S` satisfies
Property `\overline{K_2}`. -/
theorem upperTriangularSubring_propertyKBar_two_iff {S : Type*} [Ring S] {m : ℕ} (hm : 1 ≤ m) :
    PropertyKBar (Matrix.upperTriangularSubring (Fin m) S) 2 ↔ PropertyKBar S 2 :=
  upperTriangularSubring_propertyKBar_iff hm 2

/-! ### Properties `K_n` and `\overline{K_n}` for Formal Triangular Matrix Rings -/

private lemma isNPotent_prod {S₁ S₂ : Type*} [Monoid S₁] [Monoid S₂] {a₁ : S₁} {a₂ : S₂}
    {n : ℕ} (ha₁ : IsNPotent a₁ n) (ha₂ : IsNPotent a₂ n) : IsNPotent (a₁, a₂) n := by
  rw [isNPotent_iff]
  exact Prod.ext ha₁.eq ha₂.eq

/-- For rings `S₁`, `S₂`, an `(S₁, S₂)`-bimodule `M`, and `n : ℕ`, `FormalTriangular S₁ S₂ M`
satisfies Property `K_n` if and only if both `S₁` and `S₂` satisfy Property `K_n`. -/
theorem formalTriangular_propertyK_iff {S₁ S₂ M : Type*} [Ring S₁] [Ring S₂] [AddCommGroup M]
    [Module S₁ M] [Module S₂ᵐᵒᵖ M] [SMulCommClass S₁ S₂ᵐᵒᵖ M] (n : ℕ) :
    PropertyK (FormalTriangular S₁ S₂ M) n ↔ PropertyK S₁ n ∧ PropertyK S₂ n := by
  constructor
  · intro h
    exact ⟨h.map (FormalTriangular.fstHom S₁ S₂ M), h.map (FormalTriangular.sndHom S₁ S₂ M)⟩
  · rintro ⟨h₁, h₂⟩
    rw [propertyK_iff] at h₁ h₂
    obtain ⟨r₁, r₂, hr₁, hr₂, hrL, hrR⟩ := h₁
    obtain ⟨s₁, s₂, hs₁, hs₂, hsL, hsR⟩ := h₂
    have hprod : PropertyK (S₁ × S₂) n := by
      rw [propertyK_iff]
      refine ⟨(r₁, s₁), (r₂, s₂), isNPotent_prod hr₁ hs₁, isNPotent_prod hr₂ hs₂, ?_, ?_⟩
      · have hL1 : (higherLeftCommutator (r₁, s₁) (r₂, s₂) n).1 =
            higherLeftCommutator r₁ r₂ n :=
          map_higherLeftCommutator (RingHom.fst S₁ S₂) (r₁, s₁) (r₂, s₂) n
        have hL2 : (higherLeftCommutator (r₁, s₁) (r₂, s₂) n).2 =
            higherLeftCommutator s₁ s₂ n :=
          map_higherLeftCommutator (RingHom.snd S₁ S₂) (r₁, s₁) (r₂, s₂) n
        rw [Prod.isUnit_iff, hL1, hL2]
        exact ⟨hrL, hsL⟩
      · have hR1 : (higherRightCommutator (r₁, s₁) (r₂, s₂) n).1 =
            higherRightCommutator r₁ r₂ n :=
          map_higherRightCommutator (RingHom.fst S₁ S₂) (r₁, s₁) (r₂, s₂) n
        have hR2 : (higherRightCommutator (r₁, s₁) (r₂, s₂) n).2 =
            higherRightCommutator s₁ s₂ n :=
          map_higherRightCommutator (RingHom.snd S₁ S₂) (r₁, s₁) (r₂, s₂) n
        rw [Prod.isUnit_iff, hR1, hR2]
        exact ⟨hrR, hsR⟩
    exact hprod.map (FormalTriangular.diagInl S₁ S₂ M)

/-- For rings `S₁`, `S₂`, an `(S₁, S₂)`-bimodule `M`, and `n : ℕ`, `FormalTriangular S₁ S₂ M`
satisfies Property `\overline{K_n}` if and only if both `S₁` and `S₂` satisfy Property
`\overline{K_n}`. -/
theorem formalTriangular_propertyKBar_iff {S₁ S₂ M : Type*} [Ring S₁] [Ring S₂] [AddCommGroup M]
    [Module S₁ M] [Module S₂ᵐᵒᵖ M] [SMulCommClass S₁ S₂ᵐᵒᵖ M] (n : ℕ) :
    PropertyKBar (FormalTriangular S₁ S₂ M) n ↔ PropertyKBar S₁ n ∧ PropertyKBar S₂ n := by
  constructor
  · intro h
    exact ⟨h.map (FormalTriangular.fstHom S₁ S₂ M), h.map (FormalTriangular.sndHom S₁ S₂ M)⟩
  · rintro ⟨h₁, h₂⟩
    rw [propertyKBar_iff] at h₁ h₂
    obtain ⟨r₁, r₂, hr₁, hr₂, hrA⟩ := h₁
    obtain ⟨s₁, s₂, hs₁, hs₂, hsA⟩ := h₂
    have hprod : PropertyKBar (S₁ × S₂) n := by
      rw [propertyKBar_iff]
      refine ⟨(r₁, s₁), (r₂, s₂), isNPotent_prod hr₁ hs₁, isNPotent_prod hr₂ hs₂, ?_⟩
      have hA1 : (higherAnticommutator (r₁, s₁) (r₂, s₂) n).1 =
          higherAnticommutator r₁ r₂ n :=
        map_higherAnticommutator (RingHom.fst S₁ S₂) (r₁, s₁) (r₂, s₂) n
      have hA2 : (higherAnticommutator (r₁, s₁) (r₂, s₂) n).2 =
          higherAnticommutator s₁ s₂ n :=
        map_higherAnticommutator (RingHom.snd S₁ S₂) (r₁, s₁) (r₂, s₂) n
      rw [Prod.isUnit_iff, hA1, hA2]
      exact ⟨hrA, hsA⟩
    exact hprod.map (FormalTriangular.diagInl S₁ S₂ M)

/-- `FormalTriangular S₁ S₂ M` satisfies Property `K_2` if and only if both `S₁` and `S₂` satisfy
Property `K_2`. -/
theorem formalTriangular_propertyK_two_iff {S₁ S₂ M : Type*} [Ring S₁] [Ring S₂] [AddCommGroup M]
    [Module S₁ M] [Module S₂ᵐᵒᵖ M] [SMulCommClass S₁ S₂ᵐᵒᵖ M] :
    PropertyK (FormalTriangular S₁ S₂ M) 2 ↔ PropertyK S₁ 2 ∧ PropertyK S₂ 2 :=
  formalTriangular_propertyK_iff 2

/-- `FormalTriangular S₁ S₂ M` satisfies Property `\overline{K_2}` if and only if both `S₁` and
`S₂` satisfy Property `\overline{K_2}`. -/
theorem formalTriangular_propertyKBar_two_iff {S₁ S₂ M : Type*} [Ring S₁] [Ring S₂]
    [AddCommGroup M] [Module S₁ M] [Module S₂ᵐᵒᵖ M] [SMulCommClass S₁ S₂ᵐᵒᵖ M] :
    PropertyKBar (FormalTriangular S₁ S₂ M) 2 ↔ PropertyKBar S₁ 2 ∧ PropertyKBar S₂ 2 :=
  formalTriangular_propertyKBar_iff 2

/-! ### Positive and Negative Non-Vacuity Witnesses -/

/-- The `2 × 2` rational matrix ring satisfies Property `K_2`. -/
theorem matrix2_rat_propertyK_two : PropertyK (Matrix (Fin 2) (Fin 2) ℚ) 2 := by
  obtain ⟨a, b, _, ha, hb, _, hL, hR, _⟩ := matrix2_idempotent_nonvacuity_witness
  rw [propertyK_iff]
  exact ⟨a, b, (isNPotent_two_iff_isIdempotentElem a).mpr ha,
    (isNPotent_two_iff_isIdempotentElem b).mpr hb, hL, hR⟩

/-- The `2 × 2` rational matrix ring satisfies Property `\overline{K_2}`. -/
theorem matrix2_rat_propertyKBar_two : PropertyKBar (Matrix (Fin 2) (Fin 2) ℚ) 2 :=
  propertyKBar_two_of_propertyK_two matrix2_rat_propertyK_two

/-- The `2 × 2` rational matrix ring satisfies Property `K_3`. -/
theorem matrix2_rat_propertyK_three : PropertyK (Matrix (Fin 2) (Fin 2) ℚ) 3 := by
  obtain ⟨a, b, _, ha, hb, _, _, _, _, _, _, _, _, _, hL, hR, _⟩ :=
    matrix2_tripotent_nonvacuity_witness
  rw [propertyK_iff]
  exact ⟨a, b, ha, hb, hL, hR⟩

/-- The `2 × 2` rational matrix ring satisfies Property `\overline{K_3}`. -/
theorem matrix2_rat_propertyKBar_three : PropertyKBar (Matrix (Fin 2) (Fin 2) ℚ) 3 := by
  obtain ⟨a, b, _, ha, hb, _, _, _, _, _, _, _, _, hA, _⟩ :=
    matrix2_tripotent_nonvacuity_witness
  rw [propertyKBar_iff]
  exact ⟨a, b, ha, hb, hA⟩

/-- No nontrivial commutative ring satisfies Property `K_2`. -/
theorem not_propertyK_two_of_commRing (R : Type*) [CommRing R] [Nontrivial R] :
    ¬ PropertyK R 2 := by
  rw [propertyK_two_iff_exists_idempotents_commutator]
  rintro ⟨a, b, _, _, hu⟩
  rw [mul_comm a b, sub_self] at hu
  exact not_isUnit_zero hu

/-- Joint positive and negative non-vacuity witness showing that `D_2(M_2(ℚ))`, `T_2(M_2(ℚ))`,
and `FormalTriangular M_2(ℚ) M_2(ℚ) M_2(ℚ)` satisfy Property `K_3`, whereas `T_2(ℚ)` and
`FormalTriangular ℚ M_2(ℚ) (Fin 2 → ℚ)` fail Property `K_2` (writing `M_2(ℚ)` for
`Matrix (Fin 2) (Fin 2) ℚ`). -/
theorem witness_constDiag_upperTriangular_formalTriangular :
    PropertyK (Matrix.constDiagUpperTriangularSubring 2 (Matrix (Fin 2) (Fin 2) ℚ)) 3 ∧
    PropertyK (Matrix.upperTriangularSubring (Fin 2) (Matrix (Fin 2) (Fin 2) ℚ)) 3 ∧
    PropertyK (FormalTriangular (Matrix (Fin 2) (Fin 2) ℚ) (Matrix (Fin 2) (Fin 2) ℚ)
      (Matrix (Fin 2) (Fin 2) ℚ)) 3 ∧
    ¬ PropertyK (Matrix.upperTriangularSubring (Fin 2) ℚ) 2 ∧
    ¬ PropertyK (FormalTriangular ℚ (Matrix (Fin 2) (Fin 2) ℚ) (Fin 2 → ℚ)) 2 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact (constDiagUpperTriangularSubring_propertyK_iff (by omega) 3).mpr
      matrix2_rat_propertyK_three
  · exact (upperTriangularSubring_propertyK_iff (by omega) 3).mpr
      matrix2_rat_propertyK_three
  · exact (formalTriangular_propertyK_iff 3).mpr
      ⟨matrix2_rat_propertyK_three, matrix2_rat_propertyK_three⟩
  · intro h
    exact not_propertyK_two_of_commRing ℚ
      ((upperTriangularSubring_propertyK_two_iff (by omega)).mp h)
  · intro h
    exact not_propertyK_two_of_commRing ℚ (formalTriangular_propertyK_two_iff.mp h).1

end Papers.arxiv_2607_08139
