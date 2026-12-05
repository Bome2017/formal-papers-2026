module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jason Yang, "Maximal rank of $4\times
   4\times 4$ and $k\times 4\times 3$ tensors over $\mathbb{F}_2$", arXiv:2609.05648 (v1),
   https://arxiv.org/abs/2609.05648v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Order.PiLex
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.Block
public import Papers.arxiv_2609_05648.Defs

/-!
# Tensor Canonicalization and Non-Isomorphic Enumeration

Row-major lexical ordering, canonicalization of `D`-dimensional tensors, `3`-dimensional tensors,
and matrices under general linear group equivalence, prefix invariance, leading-zero slice bounds,
explicit 2D canonical rank normal forms, prefix dominance (`GeZero`), mode-(1,2) isomorphism
(`Iso12`), stabilizer orbits, and axis-0 canonicalization (`can0`), corresponding to Section 2 of
Jason Yang, "Maximal rank of $4\times 4\times 4$ and $k\times 4\times 3$ tensors over
$\mathbb{F}_2$" (`arXiv:2609.05648v1`).
-/

@[expose] public section

namespace Papers.arxiv_2609_05648

open Matrix BigOperators

/-! ### Row-major lexical ordering on matrices, 3D tensors, and `D`-dimensional tensors -/

section LexOrder
variable {k m n p : ℕ} {F : Type*} [LinearOrder F]

/-- Strict row-major lexical order on `m × n` matrices (row index first, then column index). -/
def matLexLT (M M' : Matrix (Fin m) (Fin n) F) : Prop :=
  toLex (fun j ↦ toLex (M j)) < toLex (fun j ↦ toLex (M' j))
/-- Weak row-major lexical order on `m × n` matrices (row index first, then column index). -/
def matLexLE (M M' : Matrix (Fin m) (Fin n) F) : Prop :=
  toLex (fun j ↦ toLex (M j)) ≤ toLex (fun j ↦ toLex (M' j))
/-- Characterization of `matLexLT` by the first differing row and column. -/
theorem matLexLT_iff (M M' : Matrix (Fin m) (Fin n) F) :
    matLexLT M M' ↔ ∃ j : Fin m, (∀ j' < j, M j' = M' j') ∧
      ∃ l : Fin n, (∀ l' < l, M j l' = M' j l') ∧ M j l < M' j l := Iff.rfl
/-- Reflexivity of `matLexLE`. -/
@[simp] theorem matLexLE_refl (M : Matrix (Fin m) (Fin n) F) : matLexLE M M := le_rfl
/-- Transitivity of `matLexLE`. -/
theorem matLexLE_trans {M₁ M₂ M₃ : Matrix (Fin m) (Fin n) F}
    (h₁₂ : matLexLE M₁ M₂) (h₂₃ : matLexLE M₂ M₃) : matLexLE M₁ M₃ := le_trans h₁₂ h₂₃
/-- Antisymmetry of `matLexLE`. -/
theorem matLexLE_antisymm {M M' : Matrix (Fin m) (Fin n) F}
    (h₁ : matLexLE M M') (h₂ : matLexLE M' M) : M = M' :=
  le_antisymm (α := Lex (Fin m → Lex (Fin n → F))) h₁ h₂
/-- Totality of `matLexLE`. -/
theorem matLexLE_total (M M' : Matrix (Fin m) (Fin n) F) : matLexLE M M' ∨ matLexLE M' M :=
  le_total (toLex (fun j ↦ toLex (M j))) (toLex (fun j ↦ toLex (M' j)))
/-- Irreflexivity of `matLexLT`. -/
@[simp] theorem matLexLT_irrefl (M : Matrix (Fin m) (Fin n) F) : ¬ matLexLT M M :=
  lt_irrefl (toLex (fun j ↦ toLex (M j)))
/-- Transitivity of `matLexLT`. -/
theorem matLexLT_trans {M₁ M₂ M₃ : Matrix (Fin m) (Fin n) F}
    (h₁₂ : matLexLT M₁ M₂) (h₂₃ : matLexLT M₂ M₃) : matLexLT M₁ M₃ := lt_trans h₁₂ h₂₃
/-- Strict matrix lexical order implies weak matrix lexical order. -/
theorem matLexLE_of_matLexLT {M M' : Matrix (Fin m) (Fin n) F} (h : matLexLT M M') :
    matLexLE M M' := le_of_lt h
/-- Strict matrix lexical order excludes the reverse weak inequality. -/
theorem not_matLexLE_of_matLexLT {M M' : Matrix (Fin m) (Fin n) F} (h : matLexLT M M') :
    ¬ matLexLE M' M := not_le_of_gt h
/-- Equivalence between `¬ matLexLE M' M` and `matLexLT M M'`. -/
theorem not_matLexLE_iff_matLexLT {M M' : Matrix (Fin m) (Fin n) F} :
    ¬ matLexLE M' M ↔ matLexLT M M' := not_le
/-- `matLexLT M M'` holds if and only if `matLexLE M M'` and `M ≠ M'`. -/
theorem matLexLT_iff_le_and_ne {M M' : Matrix (Fin m) (Fin n) F} :
    matLexLT M M' ↔ matLexLE M M' ∧ M ≠ M' := lt_iff_le_and_ne

/-- Strict row-major lexical order on 3D tensors (axis-0 slice first, then row, then column). -/
def tensor3LexLT (T T' : Tensor3 k m n F) : Prop :=
  toLex (fun i ↦ toLex (fun j ↦ toLex (T i j))) < toLex (fun i ↦ toLex (fun j ↦ toLex (T' i j)))
/-- Weak row-major lexical order on 3D tensors (axis-0 slice first, then row, then column). -/
def tensor3LexLE (T T' : Tensor3 k m n F) : Prop :=
  toLex (fun i ↦ toLex (fun j ↦ toLex (T i j))) ≤ toLex (fun i ↦ toLex (fun j ↦ toLex (T' i j)))
/-- Characterization of `tensor3LexLT` by the first differing axis-0 slice. -/
theorem tensor3LexLT_iff (T T' : Tensor3 k m n F) :
    tensor3LexLT T T' ↔ ∃ i : Fin k, (∀ i' < i, T i' = T' i') ∧ matLexLT (T i) (T' i) := Iff.rfl
/-- Reflexivity of `tensor3LexLE`. -/
@[simp] theorem tensor3LexLE_refl (T : Tensor3 k m n F) : tensor3LexLE T T := le_rfl
/-- Transitivity of `tensor3LexLE`. -/
theorem tensor3LexLE_trans {T₁ T₂ T₃ : Tensor3 k m n F}
    (h₁₂ : tensor3LexLE T₁ T₂) (h₂₃ : tensor3LexLE T₂ T₃) : tensor3LexLE T₁ T₃ := le_trans h₁₂ h₂₃
/-- Antisymmetry of `tensor3LexLE`. -/
theorem tensor3LexLE_antisymm {T T' : Tensor3 k m n F}
    (h₁ : tensor3LexLE T T') (h₂ : tensor3LexLE T' T) : T = T' :=
  le_antisymm (α := Lex (Fin k → Lex (Fin m → Lex (Fin n → F)))) h₁ h₂
/-- Totality of `tensor3LexLE`. -/
theorem tensor3LexLE_total (T T' : Tensor3 k m n F) : tensor3LexLE T T' ∨ tensor3LexLE T' T :=
  le_total (toLex (fun i ↦ toLex (fun j ↦ toLex (T i j))))
    (toLex (fun i ↦ toLex (fun j ↦ toLex (T' i j))))
/-- Irreflexivity of `tensor3LexLT`. -/
@[simp] theorem tensor3LexLT_irrefl (T : Tensor3 k m n F) : ¬ tensor3LexLT T T :=
  lt_irrefl (toLex (fun i ↦ toLex (fun j ↦ toLex (T i j))))
/-- Transitivity of `tensor3LexLT`. -/
theorem tensor3LexLT_trans {T₁ T₂ T₃ : Tensor3 k m n F}
    (h₁₂ : tensor3LexLT T₁ T₂) (h₂₃ : tensor3LexLT T₂ T₃) : tensor3LexLT T₁ T₃ := lt_trans h₁₂ h₂₃
/-- Strict 3D lexical order implies weak 3D lexical order. -/
theorem tensor3LexLE_of_tensor3LexLT {T T' : Tensor3 k m n F} (h : tensor3LexLT T T') :
    tensor3LexLE T T' := le_of_lt h
/-- Strict 3D lexical order excludes the reverse weak inequality. -/
theorem not_tensor3LexLE_of_tensor3LexLT {T T' : Tensor3 k m n F} (h : tensor3LexLT T T') :
    ¬ tensor3LexLE T' T := not_le_of_gt h
/-- Equivalence between `¬ tensor3LexLE T' T` and `tensor3LexLT T T'`. -/
theorem not_tensor3LexLE_iff_tensor3LexLT {T T' : Tensor3 k m n F} :
    ¬ tensor3LexLE T' T ↔ tensor3LexLT T T' := not_le
/-- `tensor3LexLT T T'` holds if and only if `tensor3LexLE T T'` and `T ≠ T'`. -/
theorem tensor3LexLT_iff_le_and_ne {T T' : Tensor3 k m n F} :
    tensor3LexLT T T' ↔ tensor3LexLE T T' ∧ T ≠ T' := lt_iff_le_and_ne

/-- If a prefix of `T'` is strictly lexically smaller than the corresponding prefix of `T`, then
`T'` is strictly lexically smaller than `T`. -/
theorem tensor3LexLT_of_prefix3 {hp : p ≤ k} {T' T : Tensor3 k m n F}
    (h : tensor3LexLT (prefix3 p hp T') (prefix3 p hp T)) : tensor3LexLT T' T := by
  rcases h with ⟨i, hi, hlt⟩
  exact ⟨i.castLE hp, fun j hj ↦ hi ⟨j.1, lt_trans hj i.isLt⟩ hj, hlt⟩

/-- Weak lexical order on 3D tensors is preserved under taking axis-0 prefixes. -/
theorem tensor3LexLE_prefix3 (hp : p ≤ k) {T' T : Tensor3 k m n F} (h : tensor3LexLE T' T) :
    tensor3LexLE (prefix3 p hp T') (prefix3 p hp T) := by
  by_contra hnot
  exact not_tensor3LexLE_of_tensor3LexLT
    (tensor3LexLT_of_prefix3 (not_tensor3LexLE_iff_tensor3LexLT.mp hnot)) h

/-- If two 3D tensors agree on their first `p` slices and `T'` is strictly smaller at slice `p`,
then the `(p + 1)`-slice prefix of `T'` is strictly lexically smaller than that of `T`. -/
theorem tensor3LexLT_prefix3_succ_of_eq_of_matLexLT {hp : p ≤ k} {hp₁ : p + 1 ≤ k}
    {T' T : Tensor3 k m n F} (heq : prefix3 p hp T' = prefix3 p hp T)
    (hlt : matLexLT (T' ⟨p, hp₁⟩) (T ⟨p, hp₁⟩)) :
    tensor3LexLT (prefix3 (p + 1) hp₁ T') (prefix3 (p + 1) hp₁ T) :=
  ⟨⟨p, Nat.lt_succ_self p⟩, fun i hi ↦ congrFun heq ⟨i.1, hi⟩, hlt⟩

end LexOrder

section TensorLexOrder
variable {D : ℕ} {n : Fin D → ℕ} {F : Type*} [LinearOrder F]

/-- Strict row-major lexical order on `D`-dimensional tensors. -/
def tensorLexLT (T T' : Tensor D n F) : Prop :=
  toLex (fun i : Lex ((d : Fin D) → Fin (n d)) ↦ T (ofLex i)) <
    toLex (fun i : Lex ((d : Fin D) → Fin (n d)) ↦ T' (ofLex i))
/-- Weak row-major lexical order on `D`-dimensional tensors. -/
def tensorLexLE (T T' : Tensor D n F) : Prop :=
  toLex (fun i : Lex ((d : Fin D) → Fin (n d)) ↦ T (ofLex i)) ≤
    toLex (fun i : Lex ((d : Fin D) → Fin (n d)) ↦ T' (ofLex i))
/-- Reflexivity of `tensorLexLE`. -/
@[simp] theorem tensorLexLE_refl (T : Tensor D n F) : tensorLexLE T T := le_rfl
/-- Transitivity of `tensorLexLE`. -/
theorem tensorLexLE_trans {T₁ T₂ T₃ : Tensor D n F}
    (h₁₂ : tensorLexLE T₁ T₂) (h₂₃ : tensorLexLE T₂ T₃) : tensorLexLE T₁ T₃ := le_trans h₁₂ h₂₃
/-- Antisymmetry of `tensorLexLE`. -/
theorem tensorLexLE_antisymm {T T' : Tensor D n F}
    (h₁ : tensorLexLE T T') (h₂ : tensorLexLE T' T) : T = T' :=
  funext fun i ↦ congrFun (le_antisymm (α := Lex (Lex ((d : Fin D) → Fin (n d)) → F)) h₁ h₂)
    (toLex i)
/-- Totality of `tensorLexLE`. -/
theorem tensorLexLE_total (T T' : Tensor D n F) : tensorLexLE T T' ∨ tensorLexLE T' T :=
  le_total (toLex (fun i : Lex ((d : Fin D) → Fin (n d)) ↦ T (ofLex i)))
    (toLex (fun i : Lex ((d : Fin D) → Fin (n d)) ↦ T' (ofLex i)))
/-- Irreflexivity of `tensorLexLT`. -/
@[simp] theorem tensorLexLT_irrefl (T : Tensor D n F) : ¬ tensorLexLT T T :=
  lt_irrefl (toLex (fun i : Lex ((d : Fin D) → Fin (n d)) ↦ T (ofLex i)))
/-- Transitivity of `tensorLexLT`. -/
theorem tensorLexLT_trans {T₁ T₂ T₃ : Tensor D n F}
    (h₁₂ : tensorLexLT T₁ T₂) (h₂₃ : tensorLexLT T₂ T₃) : tensorLexLT T₁ T₃ := lt_trans h₁₂ h₂₃
/-- Strict `D`-dimensional lexical order implies weak lexical order. -/
theorem tensorLexLE_of_tensorLexLT {T T' : Tensor D n F} (h : tensorLexLT T T') :
    tensorLexLE T T' := le_of_lt h
/-- Strict `D`-dimensional lexical order excludes the reverse weak inequality. -/
theorem not_tensorLexLE_of_tensorLexLT {T T' : Tensor D n F} (h : tensorLexLT T T') :
    ¬ tensorLexLE T' T := not_le_of_gt h
/-- Equivalence between `¬ tensorLexLE T' T` and `tensorLexLT T T'`. -/
theorem not_tensorLexLE_iff_tensorLexLT {T T' : Tensor D n F} :
    ¬ tensorLexLE T' T ↔ tensorLexLT T T' := not_le
/-- `tensorLexLT T T'` holds if and only if `tensorLexLE T T'` and `T ≠ T'`. -/
theorem tensorLexLT_iff_le_and_ne {T T' : Tensor D n F} :
    tensorLexLT T T' ↔ tensorLexLE T T' ∧ T ≠ T' := lt_iff_le_and_ne

end TensorLexOrder

/-! ### Canonicalization `can2`, `can3`, and `can` -/

private abbrev MatLex (m n : ℕ) (F : Type*) : Type _ := Lex (Fin m → Lex (Fin n → F))

section Can23
variable {k m n : ℕ} {F : Type*} [CommRing F] [Fintype F]

private noncomputable def iso2LexFinset (M : Matrix (Fin m) (Fin n) F) : Finset (MatLex m n F) :=
  @Finset.filter (MatLex m n F) (fun x ↦ Isomorphic2 M (fun j l ↦ ofLex (ofLex x j) l))
    (Classical.decPred _) Finset.univ

private theorem mem_iso2LexFinset {M : Matrix (Fin m) (Fin n) F} {x : MatLex m n F} :
    x ∈ iso2LexFinset M ↔ Isomorphic2 M (fun j l ↦ ofLex (ofLex x j) l) :=
  @Finset.mem_filter_univ (MatLex m n F) _
    (fun x ↦ Isomorphic2 M (fun j l ↦ ofLex (ofLex x j) l)) (Classical.decPred _) x

private theorem iso2LexFinset_nonempty (M : Matrix (Fin m) (Fin n) F) :
    (iso2LexFinset M).Nonempty :=
  ⟨toLex (fun j ↦ toLex (M j)), mem_iso2LexFinset.mpr (Isomorphic2.refl M)⟩

variable [LinearOrder F]

/-- The canonicalization $\mathrm{can}(M)$ of an `m × n` matrix `M`, defined as the row-major
lexically smallest matrix isomorphic to `M`. -/
@[no_expose] noncomputable def can2 (M : Matrix (Fin m) (Fin n) F) : Matrix (Fin m) (Fin n) F :=
  fun j l ↦ ofLex (ofLex ((iso2LexFinset M).min' (iso2LexFinset_nonempty M)) j) l
/-- Every matrix is isomorphic to its canonicalization `can2 M`. -/
theorem isomorphic2_can2 (M : Matrix (Fin m) (Fin n) F) : Isomorphic2 M (can2 M) :=
  mem_iso2LexFinset.mp (Finset.min'_mem (iso2LexFinset M) (iso2LexFinset_nonempty M))
/-- `can2 M` is lexically at most any matrix `M'` isomorphic to `M`. -/
theorem can2_lexLE_of_isomorphic2 {M M' : Matrix (Fin m) (Fin n) F} (h : Isomorphic2 M M') :
    matLexLE (can2 M) M' :=
  Finset.min'_le (iso2LexFinset M) (toLex (fun j ↦ toLex (M' j))) (mem_iso2LexFinset.mpr h)
/-- `can2 M` is lexically at most `M`. -/
theorem can2_lexLE_self (M : Matrix (Fin m) (Fin n) F) : matLexLE (can2 M) M :=
  can2_lexLE_of_isomorphic2 (Isomorphic2.refl M)
/-- Isomorphic matrices have identical canonicalizations. -/
theorem can2_eq_of_isomorphic2 {M M' : Matrix (Fin m) (Fin n) F} (h : Isomorphic2 M M') :
    can2 M = can2 M' :=
  matLexLE_antisymm (can2_lexLE_of_isomorphic2 (h.trans (isomorphic2_can2 M')))
    (can2_lexLE_of_isomorphic2 (h.symm.trans (isomorphic2_can2 M)))
/-- Matrix canonicalization is idempotent. -/
@[simp] theorem can2_can2 (M : Matrix (Fin m) (Fin n) F) : can2 (can2 M) = can2 M :=
  (can2_eq_of_isomorphic2 (isomorphic2_can2 M)).symm
/-- A matrix `M` is canonical (`can2 M = M`) if and only if it is lexically minimal in its
isomorphism class. -/
theorem can2_eq_self_iff (M : Matrix (Fin m) (Fin n) F) :
    can2 M = M ↔ ∀ M', Isomorphic2 M M' → matLexLE M M' :=
  ⟨fun h _ hM' ↦ h ▸ can2_lexLE_of_isomorphic2 hM',
   fun h ↦ matLexLE_antisymm (can2_lexLE_self M) (h (can2 M) (isomorphic2_can2 M))⟩

end Can23

private abbrev Tensor3Lex (k m n : ℕ) (F : Type*) : Type _ := Lex (Fin k → MatLex m n F)

section Can3
variable {k m n : ℕ} {F : Type*} [CommRing F] [Fintype F]

private noncomputable def iso3LexFinset (T : Tensor3 k m n F) : Finset (Tensor3Lex k m n F) :=
  @Finset.filter (Tensor3Lex k m n F)
    (fun x ↦ Isomorphic3 T (fun i j l ↦ ofLex (ofLex (ofLex x i) j) l))
    (Classical.decPred _) Finset.univ

private theorem mem_iso3LexFinset {T : Tensor3 k m n F} {x : Tensor3Lex k m n F} :
    x ∈ iso3LexFinset T ↔ Isomorphic3 T (fun i j l ↦ ofLex (ofLex (ofLex x i) j) l) :=
  @Finset.mem_filter_univ (Tensor3Lex k m n F) _
    (fun x ↦ Isomorphic3 T (fun i j l ↦ ofLex (ofLex (ofLex x i) j) l)) (Classical.decPred _) x

private theorem iso3LexFinset_nonempty (T : Tensor3 k m n F) : (iso3LexFinset T).Nonempty :=
  ⟨toLex (fun i ↦ toLex (fun j ↦ toLex (T i j))), mem_iso3LexFinset.mpr (Isomorphic3.refl T)⟩

variable [LinearOrder F]

/-- The canonicalization $\mathrm{can}(T)$ of a 3D tensor `T`, defined as the row-major lexically
smallest 3D tensor isomorphic to `T`. -/
@[no_expose] noncomputable def can3 (T : Tensor3 k m n F) : Tensor3 k m n F :=
  fun i j l ↦ ofLex (ofLex (ofLex ((iso3LexFinset T).min' (iso3LexFinset_nonempty T)) i) j) l
/-- Every 3D tensor is isomorphic to its canonicalization `can3 T`. -/
theorem isomorphic3_can3 (T : Tensor3 k m n F) : Isomorphic3 T (can3 T) :=
  mem_iso3LexFinset.mp (Finset.min'_mem (iso3LexFinset T) (iso3LexFinset_nonempty T))
/-- `can3 T` is lexically at most any 3D tensor `T'` isomorphic to `T`. -/
theorem can3_lexLE_of_isomorphic3 {T T' : Tensor3 k m n F} (h : Isomorphic3 T T') :
    tensor3LexLE (can3 T) T' :=
  Finset.min'_le (iso3LexFinset T) (toLex (fun i ↦ toLex (fun j ↦ toLex (T' i j))))
    (mem_iso3LexFinset.mpr h)
/-- `can3 T` is lexically at most `T`. -/
theorem can3_lexLE_self (T : Tensor3 k m n F) : tensor3LexLE (can3 T) T :=
  can3_lexLE_of_isomorphic3 (Isomorphic3.refl T)
/-- Isomorphic 3D tensors have identical canonicalizations. -/
theorem can3_eq_of_isomorphic3 {T T' : Tensor3 k m n F} (h : Isomorphic3 T T') :
    can3 T = can3 T' :=
  tensor3LexLE_antisymm (can3_lexLE_of_isomorphic3 (h.trans (isomorphic3_can3 T')))
    (can3_lexLE_of_isomorphic3 (h.symm.trans (isomorphic3_can3 T)))
/-- 3D tensor canonicalization is idempotent. -/
@[simp] theorem can3_can3 (T : Tensor3 k m n F) : can3 (can3 T) = can3 T :=
  (can3_eq_of_isomorphic3 (isomorphic3_can3 T)).symm
/-- A 3D tensor `T` is canonical (`can3 T = T`) if and only if it is lexically minimal in its
isomorphism class. -/
theorem can3_eq_self_iff (T : Tensor3 k m n F) :
    can3 T = T ↔ ∀ T', Isomorphic3 T T' → tensor3LexLE T T' :=
  ⟨fun h _ hT' ↦ h ▸ can3_lexLE_of_isomorphic3 hT',
   fun h ↦ tensor3LexLE_antisymm (can3_lexLE_self T) (h (can3 T) (isomorphic3_can3 T))⟩

end Can3

private abbrev TensorLex (D : ℕ) (n : Fin D → ℕ) (F : Type*) : Type _ :=
  Lex (Lex ((d : Fin D) → Fin (n d)) → F)

section CanD
variable {D : ℕ} {n : Fin D → ℕ} {F : Type*} [CommRing F] [Fintype F]

private noncomputable def isoLexFinset (T : Tensor D n F) : Finset (TensorLex D n F) :=
  @Finset.filter (TensorLex D n F) (fun x ↦ Isomorphic T (fun i ↦ ofLex x (toLex i)))
    (Classical.decPred _) Finset.univ

private theorem mem_isoLexFinset {T : Tensor D n F} {x : TensorLex D n F} :
    x ∈ isoLexFinset T ↔ Isomorphic T (fun i ↦ ofLex x (toLex i)) :=
  @Finset.mem_filter_univ (TensorLex D n F) _
    (fun x ↦ Isomorphic T (fun i ↦ ofLex x (toLex i))) (Classical.decPred _) x

private theorem isoLexFinset_nonempty (T : Tensor D n F) : (isoLexFinset T).Nonempty :=
  ⟨toLex (fun i ↦ T (ofLex i)), mem_isoLexFinset.mpr (Isomorphic.refl T)⟩

variable [LinearOrder F]

/-- The canonicalization $\mathrm{can}(T)$ of a `D`-dimensional tensor `T`, defined as the
row-major lexically smallest tensor isomorphic to `T`. -/
@[no_expose] noncomputable def can (T : Tensor D n F) : Tensor D n F :=
  fun i ↦ ofLex ((isoLexFinset T).min' (isoLexFinset_nonempty T)) (toLex i)
/-- Every `D`-dimensional tensor is isomorphic to its canonicalization `can T`. -/
theorem isomorphic_can (T : Tensor D n F) : Isomorphic T (can T) :=
  mem_isoLexFinset.mp (Finset.min'_mem (isoLexFinset T) (isoLexFinset_nonempty T))
/-- `can T` is lexically at most any tensor `T'` isomorphic to `T`. -/
theorem can_lexLE_of_isomorphic {T T' : Tensor D n F} (h : Isomorphic T T') :
    tensorLexLE (can T) T' :=
  Finset.min'_le (isoLexFinset T) (toLex (fun i ↦ T' (ofLex i))) (mem_isoLexFinset.mpr h)
/-- `can T` is lexically at most `T`. -/
theorem can_lexLE_self (T : Tensor D n F) : tensorLexLE (can T) T :=
  can_lexLE_of_isomorphic (Isomorphic.refl T)
/-- Isomorphic `D`-dimensional tensors have identical canonicalizations. -/
theorem can_eq_of_isomorphic {T T' : Tensor D n F} (h : Isomorphic T T') : can T = can T' :=
  tensorLexLE_antisymm (can_lexLE_of_isomorphic (h.trans (isomorphic_can T')))
    (can_lexLE_of_isomorphic (h.symm.trans (isomorphic_can T)))
/-- `D`-dimensional tensor canonicalization is idempotent. -/
@[simp] theorem can_can (T : Tensor D n F) : can (can T) = can T :=
  (can_eq_of_isomorphic (isomorphic_can T)).symm
/-- A `D`-dimensional tensor `T` is canonical (`can T = T`) if and only if it is lexically minimal
in its isomorphism class. -/
theorem can_eq_self_iff (T : Tensor D n F) : can T = T ↔ ∀ T', Isomorphic T T' → tensorLexLE T T' :=
  ⟨fun h _ hT' ↦ h ▸ can_lexLE_of_isomorphic hT',
   fun h ↦ tensorLexLE_antisymm (can_lexLE_self T) (h (can T) (isomorphic_can T))⟩

end CanD

/-! ### Prefix canonicality (Section 2, first lemma) -/

private theorem sum_dite_lt {p k : ℕ} {M : Type*} [AddCommMonoid M] (hp : p ≤ k) (f : Fin p → M) :
    (∑ j : Fin k, if hj : j.1 < p then f ⟨j.1, hj⟩ else 0) = ∑ j : Fin p, f j := by
  let e : Fin p ↪ Fin k := ⟨Fin.castLE hp, Fin.castLE_injective hp⟩
  rw [← Finset.sum_subset (s₁ := Finset.univ.map e) (Finset.subset_univ _)]
  · rw [Finset.sum_map]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    change (if hj : (j.castLE hp).1 < p then f ⟨(j.castLE hp).1, hj⟩ else 0) = f j
    split_ifs with hj <;> [rfl; exact (hj j.isLt).elim]
  · intro j _ hj; split_ifs with hlt <;>
      [exact (hj (Finset.mem_map.mpr ⟨⟨j.1, hlt⟩, Finset.mem_univ _, rfl⟩)).elim; rfl]

private def extendMat {p k : ℕ} {F : Type*} [Zero F] [One F]
    (M : Matrix (Fin p) (Fin p) F) : Matrix (Fin k) (Fin k) F :=
  Matrix.of fun i j ↦
    if hi : i.1 < p then if hj : j.1 < p then M ⟨i.1, hi⟩ ⟨j.1, hj⟩ else 0
    else if i = j then 1 else 0
@[simp] private theorem extendMat_apply {p k : ℕ} {F : Type*} [Zero F] [One F]
    (M : Matrix (Fin p) (Fin p) F) (i j : Fin k) :
    extendMat M i j =
      if hi : i.1 < p then if hj : j.1 < p then M ⟨i.1, hi⟩ ⟨j.1, hj⟩ else 0
      else if i = j then 1 else 0 := rfl

private theorem extendMat_one {p k : ℕ} {F : Type*} [Zero F] [One F] :
    extendMat (1 : Matrix (Fin p) (Fin p) F) = (1 : Matrix (Fin k) (Fin k) F) := by
  ext i j
  change (if hi : i.1 < p then
      if hj : j.1 < p then (if (⟨i.1, hi⟩ : Fin p) = ⟨j.1, hj⟩ then (1 : F) else 0) else 0
    else if i = j then 1 else 0) = if i = j then 1 else 0
  split_ifs <;> first
    | rfl
    | (exfalso; rename_i h1 h2 h3 h4; exact h4 (Fin.ext (congrArg (Fin.val : Fin p → ℕ) h3)))
    | (exfalso; rename_i h1 h2 h3 h4; exact h3 (Fin.ext (congrArg (Fin.val : Fin k → ℕ) h4)))
    | (exfalso; subst_vars; contradiction)

private theorem extendMat_mul {p k : ℕ} {F : Type*} [Semiring F] (hp : p ≤ k)
    (M₁ M₂ : Matrix (Fin p) (Fin p) F) :
    extendMat (k := k) (M₁ * M₂) = extendMat M₁ * extendMat M₂ := by
  ext i l; dsimp only [extendMat_apply, Matrix.mul_apply]
  by_cases hi : i.1 < p
  · have hlhs : (if hi' : i.1 < p then
        if hl : l.1 < p then ∑ j : Fin p, M₁ ⟨i.1, hi'⟩ j * M₂ j ⟨l.1, hl⟩ else 0
      else if i = l then 1 else 0) =
      if hl : l.1 < p then ∑ j : Fin p, M₁ ⟨i.1, hi⟩ j * M₂ j ⟨l.1, hl⟩ else 0 := by
      split_ifs <;> rfl
    have hterm : ∀ j : Fin k,
        (if hi' : i.1 < p then if hj : j.1 < p then M₁ ⟨i.1, hi'⟩ ⟨j.1, hj⟩ else 0
         else if i = j then 1 else 0) *
          (if hj : j.1 < p then if hl : l.1 < p then M₂ ⟨j.1, hj⟩ ⟨l.1, hl⟩ else 0
           else if j = l then 1 else 0) =
        if hj : j.1 < p then
          M₁ ⟨i.1, hi⟩ ⟨j.1, hj⟩ * (if hl : l.1 < p then M₂ ⟨j.1, hj⟩ ⟨l.1, hl⟩ else 0)
        else 0 := fun j ↦ by split_ifs <;> simp
    rw [hlhs, Finset.sum_congr rfl fun j _ ↦ hterm j,
      sum_dite_lt hp (fun j ↦ M₁ ⟨i.1, hi⟩ j * if hl : l.1 < p then M₂ j ⟨l.1, hl⟩ else 0)]
    split_ifs with hl <;> [rfl; (symm; exact Finset.sum_eq_zero fun _ _ ↦ mul_zero _)]
  · have hlhs : (if hi' : i.1 < p then
        if hl : l.1 < p then ∑ j : Fin p, M₁ ⟨i.1, hi'⟩ j * M₂ j ⟨l.1, hl⟩ else 0
      else if i = l then 1 else 0) = if i = l then 1 else 0 := by split_ifs <;> rfl
    have hterm : ∀ j : Fin k,
        (if hi' : i.1 < p then if hj : j.1 < p then M₁ ⟨i.1, hi'⟩ ⟨j.1, hj⟩ else 0
         else if i = j then 1 else 0) *
          (if hj : j.1 < p then if hl : l.1 < p then M₂ ⟨j.1, hj⟩ ⟨l.1, hl⟩ else 0
           else if j = l then 1 else 0) =
        if i = j then (if j = l then 1 else 0) else 0 := fun j ↦ by
      split_ifs <;> first | (subst_vars; contradiction) | simp
    rw [hlhs, Finset.sum_congr rfl fun j _ ↦ hterm j, Finset.sum_ite_eq,
      ite_eq_left_iff.mpr fun h ↦ (h (Finset.mem_univ i)).elim]

private def extendGL {p k : ℕ} {F : Type*} [CommRing F] (hp : p ≤ k)
    (Q : GL (Fin p) F) : GL (Fin k) F where
  val := extendMat Q.1
  inv := extendMat (Q⁻¹).1
  val_inv := by rw [← extendMat_mul hp, Units.mul_inv, extendMat_one]
  inv_val := by rw [← extendMat_mul hp, Units.inv_mul, extendMat_one]

private theorem prefix3_mulMode0_extendMat {p k m n : ℕ} {F : Type*} [CommSemiring F]
    (hp : p ≤ k) (M : Matrix (Fin p) (Fin p) F) (T : Tensor3 k m n F) :
    prefix3 p hp (mulMode0 (extendMat M) T) = mulMode0 M (prefix3 p hp T) := by
  ext i j l; dsimp only [prefix3_apply, mulMode0_apply, extendMat_apply]
  have hterm : ∀ x : Fin k,
      (if hi : (i.castLE hp).1 < p then
        if hx : x.1 < p then M ⟨(i.castLE hp).1, hi⟩ ⟨x.1, hx⟩ else 0
      else if i.castLE hp = x then 1 else 0) * T x j l =
        if hx : x.1 < p then M i ⟨x.1, hx⟩ * T (Fin.castLE hp ⟨x.1, hx⟩) j l else 0 := fun x ↦ by
    have hi : (i.castLE hp).1 < p := i.isLt
    split_ifs <;> first | rfl | exact zero_mul _
  rw [Finset.sum_congr rfl fun x _ ↦ hterm x]
  exact sum_dite_lt hp (fun x ↦ M i x * T (Fin.castLE hp x) j l)

/-- Any prefix $T_{:p, \dots}$ of a canonical 3D tensor $T = \mathrm{can}(T)$ is canonical. -/
theorem prefix3_can3_eq_self {k m n p : ℕ} {F : Type*} [CommRing F] [Fintype F] [LinearOrder F]
    {T : Tensor3 k m n F} (hT : can3 T = T) (hp : p ≤ k) :
    can3 (prefix3 p hp T) = prefix3 p hp T := by
  rw [can3_eq_self_iff]; rintro S' ⟨Q₀, Q₁, Q₂, rfl⟩
  let T' := mulMode0 (extendGL hp Q₀).1 (mulMode1 Q₁.1 (mulMode2 Q₂.1 T))
  have hle : tensor3LexLE (prefix3 p hp T) (prefix3 p hp T') :=
    tensor3LexLE_prefix3 hp ((can3_eq_self_iff T).mp hT T' ⟨extendGL hp Q₀, Q₁, Q₂, rfl⟩)
  have hpref : prefix3 p hp T' =
      mulMode0 Q₀.1 (mulMode1 Q₁.1 (mulMode2 Q₂.1 (prefix3 p hp T))) := by
    dsimp [T', extendGL]; rw [prefix3_mulMode0_extendMat]; rfl
  rwa [hpref] at hle

private def embedIdx0 {D : ℕ} [NeZero D] {n : Fin D → ℕ} {p : ℕ} (hp : p ≤ n 0)
    (i : (x : Fin D) → Fin (Function.update n 0 p x)) : (x : Fin D) → Fin (n x) :=
  replaceIdx 0 i (Fin.castLE hp (Fin.cast (Function.update_self 0 p n) (i 0)))
private theorem embedIdx0_val {D : ℕ} [NeZero D] {n : Fin D → ℕ} {p : ℕ} (hp : p ≤ n 0)
    (i : (x : Fin D) → Fin (Function.update n 0 p x)) (x : Fin D) :
    (embedIdx0 hp i x).1 = (i x).1 := by
  dsimp [embedIdx0]; by_cases h : x = 0 <;> [subst h; rw [replaceIdx_of_ne _ _ _ h]] <;> rfl
private theorem embedIdx0_injective {D : ℕ} [NeZero D] {n : Fin D → ℕ} {p : ℕ} (hp : p ≤ n 0) :
    Function.Injective (embedIdx0 (n := n) hp) := fun i₁ i₂ h ↦
  funext fun x ↦ Fin.ext (by rw [← embedIdx0_val hp i₁ x, ← embedIdx0_val hp i₂ x, h])

private def projIdx0 {D : ℕ} [NeZero D] {n : Fin D → ℕ} {p : ℕ}
    (j : (x : Fin D) → Fin (n x)) (hj : (j 0).1 < p) (x : Fin D) :
    Fin (Function.update n 0 p x) :=
  if h : x = 0 then Fin.cast (by rw [h, Function.update_self]) ⟨(j 0).1, hj⟩
  else Fin.cast (Function.update_of_ne h p n).symm (j x)
private theorem projIdx0_val {D : ℕ} [NeZero D] {n : Fin D → ℕ} {p : ℕ}
    (j : (x : Fin D) → Fin (n x)) (hj : (j 0).1 < p) (x : Fin D) :
    (projIdx0 j hj x).1 = (j x).1 := by
  dsimp [projIdx0]; split_ifs with h <;> [subst h; skip] <;> rfl
private theorem embedIdx0_projIdx0 {D : ℕ} [NeZero D] {n : Fin D → ℕ} {p : ℕ} (hp : p ≤ n 0)
    (j : (x : Fin D) → Fin (n x)) (hj : (j 0).1 < p) :
    embedIdx0 hp (projIdx0 j hj) = j :=
  funext fun x ↦ Fin.ext (by rw [embedIdx0_val, projIdx0_val])

/-- If an axis-0 prefix of a `D`-dimensional tensor `T'` is strictly lexically smaller than that of
`T`, then `T'` is strictly lexically smaller than `T`. -/
theorem tensorLexLT_of_prefixTensor_zero {D : ℕ} [NeZero D] {n : Fin D → ℕ} {p : ℕ}
    {F : Type*} [LinearOrder F] {hp : p ≤ n 0} {T' T : Tensor D n F}
    (h : tensorLexLT (prefixTensor 0 p hp T') (prefixTensor 0 p hp T)) :
    tensorLexLT T' T := by
  rcases h with ⟨i, hi, hlt⟩
  refine ⟨toLex (embedIdx0 hp (ofLex i)), fun j hj ↦ ?_, hlt⟩
  rcases hj with ⟨x, hlt_x, hval_x⟩
  have hj0 : (ofLex j 0).1 < p := by
    by_cases hx0 : (0 : Fin D) < x
    · have h0 : (ofLex j 0).1 = (embedIdx0 hp (ofLex i) 0).1 := congrArg Fin.val (hlt_x 0 hx0)
      rw [h0, embedIdx0_val]; exact lt_of_lt_of_eq (ofLex i 0).isLt (Function.update_self 0 p n)
    · have hx : x = 0 := le_antisymm (not_lt.mp hx0) (Fin.zero_le x); subst hx
      have h0 : (ofLex j 0).1 < (embedIdx0 hp (ofLex i) 0).1 := hval_x
      rw [embedIdx0_val] at h0
      exact lt_trans h0 (lt_of_lt_of_eq (ofLex i 0).isLt (Function.update_self 0 p n))
  have hproj_lt : toLex (projIdx0 (ofLex j) hj0) < i := by
    refine ⟨x, fun y hy ↦ Fin.ext ?_, ?_⟩
    · change (projIdx0 (ofLex j) hj0 y).1 = (ofLex i y).1
      have hy0 : (ofLex j y).1 = (embedIdx0 hp (ofLex i) y).1 := congrArg Fin.val (hlt_x y hy)
      rw [projIdx0_val, hy0, embedIdx0_val]
    · change (projIdx0 (ofLex j) hj0 x).1 < (ofLex i x).1
      rw [projIdx0_val, ← embedIdx0_val hp (ofLex i) x]; exact hval_x
  have heq := hi (toLex (projIdx0 (ofLex j) hj0)) hproj_lt
  change T' (embedIdx0 hp (projIdx0 (ofLex j) hj0)) =
    T (embedIdx0 hp (projIdx0 (ofLex j) hj0)) at heq
  rwa [embedIdx0_projIdx0] at heq

/-- Weak lexical order on `D`-dimensional tensors is preserved under taking axis-0 prefixes. -/
theorem tensorLexLE_prefixTensor_zero {D : ℕ} [NeZero D] {n : Fin D → ℕ} {p : ℕ}
    {F : Type*} [LinearOrder F] (hp : p ≤ n 0) {T' T : Tensor D n F} (h : tensorLexLE T' T) :
    tensorLexLE (prefixTensor 0 p hp T') (prefixTensor 0 p hp T) := by
  by_contra hnot
  exact not_tensorLexLE_of_tensorLexLT
    (tensorLexLT_of_prefixTensor_zero (not_tensorLexLE_iff_tensorLexLT.mp hnot)) h

private def reindexMat {a b : ℕ} {F : Type*} (h : a = b) (M : Matrix (Fin a) (Fin a) F) :
    Matrix (Fin b) (Fin b) F := Matrix.of fun i j ↦ M (Fin.cast h.symm i) (Fin.cast h.symm j)
private theorem reindexMat_one {a b : ℕ} {F : Type*} [Zero F] [One F] (h : a = b) :
    reindexMat h (1 : Matrix (Fin a) (Fin a) F) = 1 := by subst h; rfl
private theorem reindexMat_mul {a b : ℕ} {F : Type*} [Semiring F] (h : a = b)
    (M₁ M₂ : Matrix (Fin a) (Fin a) F) :
    reindexMat h (M₁ * M₂) = reindexMat h M₁ * reindexMat h M₂ := by subst h; rfl
private def reindexGL {a b : ℕ} {F : Type*} [CommRing F] (h : a = b)
    (Q : GL (Fin a) F) : GL (Fin b) F where
  val := reindexMat h Q.1
  inv := reindexMat h (Q⁻¹).1
  val_inv := by rw [← reindexMat_mul, Units.mul_inv, reindexMat_one]
  inv_val := by rw [← reindexMat_mul, Units.inv_mul, reindexMat_one]

/-- Any axis-0 prefix $T_{:p, \dots}$ of a canonical `D`-dimensional tensor $T = \mathrm{can}(T)$
is canonical. -/
theorem prefixTensor_can_eq_self {D : ℕ} [NeZero D] {n : Fin D → ℕ} {p : ℕ}
    {F : Type*} [CommRing F] [Fintype F] [LinearOrder F]
    {T : Tensor D n F} (hT : can T = T) (hp : p ≤ n 0) :
    can (prefixTensor 0 p hp T) = prefixTensor 0 p hp T := by
  rw [can_eq_self_iff]; rintro S' ⟨Q, rfl⟩
  let Q' : (d : Fin D) → GL (Fin (n d)) F := fun d ↦
    if h : d = 0 then
      reindexGL (congrArg n h.symm)
        (extendGL hp (reindexGL (by rw [h, Function.update_self]) (Q d)))
    else reindexGL (Function.update_of_ne h p n) (Q d)
  let T' : Tensor D n F := modeTupleProd (fun d ↦ (Q' d).1) T
  have hle : tensorLexLE (prefixTensor 0 p hp T) (prefixTensor 0 p hp T') :=
    tensorLexLE_prefixTensor_zero hp ((can_eq_self_iff T).mp hT T' ⟨Q', rfl⟩)
  have hpref : prefixTensor 0 p hp T' =
      (fun i ↦ ∑ j : (d : Fin D) → Fin (Function.update n 0 p d),
        (∏ d, (Q d).1 (i d) (j d)) * prefixTensor 0 p hp T j) := by
    ext i
    change (∑ j : (d : Fin D) → Fin (n d), (∏ d, (Q' d).1 (embedIdx0 hp i d) (j d)) * T j) =
      ∑ j' : (d : Fin D) → Fin (Function.update n 0 p d),
        (∏ d, (Q d).1 (i d) (j' d)) * T (embedIdx0 hp j')
    let e : ((d : Fin D) → Fin (Function.update n 0 p d)) ↪ ((d : Fin D) → Fin (n d)) :=
      ⟨embedIdx0 hp, embedIdx0_injective hp⟩
    rw [← Finset.sum_subset (s₁ := Finset.univ.map e) (Finset.subset_univ _)]
    · rw [Finset.sum_map]
      refine Finset.sum_congr rfl fun j' _ ↦ congrArg (· * T (embedIdx0 hp j'))
        (Finset.prod_congr rfl fun d _ ↦ ?_)
      dsimp [Q', e]; split_ifs with hd
      · subst hd; dsimp [reindexGL, reindexMat, extendGL, extendMat]
        have hi0 : (embedIdx0 hp i 0).1 < p := by
          rw [embedIdx0_val]; exact lt_of_lt_of_eq (i 0).isLt (Function.update_self 0 p n)
        have hj0 : (embedIdx0 hp j' 0).1 < p := by
          rw [embedIdx0_val]; exact lt_of_lt_of_eq (j' 0).isLt (Function.update_self 0 p n)
        split_ifs
        exact congrArg₂ (Q 0).1 (Fin.ext (embedIdx0_val hp i 0)) (Fin.ext (embedIdx0_val hp j' 0))
      · dsimp [reindexGL, reindexMat]
        exact congrArg₂ (Q d).1 (Fin.ext (embedIdx0_val hp i d)) (Fin.ext (embedIdx0_val hp j' d))
    · intro j _ hj
      have hj0 : ¬ (j 0).1 < p := fun hlt ↦
        hj (Finset.mem_map.mpr ⟨projIdx0 j hlt, Finset.mem_univ _, embedIdx0_projIdx0 hp j hlt⟩)
      have h0 : (Q' 0).1 (embedIdx0 hp i 0) (j 0) = 0 := by
        dsimp [Q', reindexGL, reindexMat, extendGL, extendMat]
        have hi0 : (embedIdx0 hp i 0).1 < p := by
          rw [embedIdx0_val]; exact lt_of_lt_of_eq (i 0).isLt (Function.update_self 0 p n)
        split_ifs; rfl
      rw [Finset.prod_eq_zero (Finset.mem_univ (0 : Fin D)) h0, zero_mul]
  rwa [hpref] at hle

/-! ### Leading-zero slices of canonical tensors (Section 2, second lemma) -/

private noncomputable def basisToGL {k : ℕ} {F : Type*} [CommRing F]
    (b : Module.Basis (Fin k) F (Fin k → F)) : GL (Fin k) F :=
  let M : Matrix (Fin k) (Fin k) F := Matrix.of fun i j ↦ b i j
  let R : Matrix (Fin k) (Fin k) F := Matrix.of fun j i ↦ b.repr (Pi.single j 1) i
  have hRM : R * M = 1 := by
    ext j l; change (∑ i, b.repr (Pi.single j 1) i * b i l) = (1 : Matrix (Fin k) (Fin k) F) j l
    have hsum := congrFun (b.sum_repr (Pi.single j 1)) l
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hsum
    rw [hsum, Matrix.one_apply, Pi.single_apply]
    split_ifs <;> first | rfl | (exfalso; subst_vars; contradiction)
  ⟨M, R, mul_eq_one_comm.mp hRM, hRM⟩
private theorem exists_gl_of_linearIndependent_rows {p k : ℕ} {F : Type*} [Field F]
    (hp : p ≤ k) (u : Fin p → Fin k → F) (hu : LinearIndependent F u) :
    ∃ Q : GL (Fin k) F, ∀ i : Fin p, Q.1 (i.castLE hp) = u i := by
  classical
  let b := Module.Basis.sumExtend hu
  have hfin : Finite (Fin p ⊕ Module.Basis.sumExtendIndex hu) := Module.Finite.finite_basis b
  have hfin_right : Finite (Module.Basis.sumExtendIndex hu) :=
    Finite.of_injective
      (Sum.inr : Module.Basis.sumExtendIndex hu → Fin p ⊕ Module.Basis.sumExtendIndex hu)
      Sum.inr_injective
  let _ : Fintype (Module.Basis.sumExtendIndex hu) := Fintype.ofFinite _
  have hcard : Fintype.card (Fin p ⊕ Module.Basis.sumExtendIndex hu) = k := by
    rw [← Module.finrank_eq_card_basis b, Module.finrank_fin_fun]
  rw [Fintype.card_sum, Fintype.card_fin] at hcard
  let eRight : Module.Basis.sumExtendIndex hu ≃ Fin (k - p) := Fintype.equivFinOfCardEq (by omega)
  let eIdx : Fin p ⊕ Module.Basis.sumExtendIndex hu ≃ Fin k :=
    (Equiv.sumCongr (Equiv.refl (Fin p)) eRight).trans
      (finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hp)))
  let b' : Module.Basis (Fin k) F (Fin k → F) := b.reindex eIdx
  refine ⟨basisToGL b', fun i ↦ ?_⟩; have he : eIdx (Sum.inl i) = i.castLE hp := by ext; simp [eIdx]
  change b' (i.castLE hp) = u i; rw [← he, Module.Basis.reindex_apply, Equiv.symm_apply_apply]
  simp only [b, Module.Basis.sumExtend, Module.Basis.reindex_apply, Module.Basis.coe_extend]; rfl
/-- Canonical linear order `0 < 1` on `ZMod 2` ordered by `ZMod.val`. -/
instance instLinearOrderZModTwo : LinearOrder (ZMod 2) :=
  LinearOrder.lift' (ZMod.val : ZMod 2 → ℕ) (ZMod.val_injective 2)
/-- Prime fact instance for `2`, enabling `Field (ZMod 2)`. -/
instance instFactPrimeTwo : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
private theorem zmod2_zero_le (x : ZMod 2) : (0 : ZMod 2) ≤ x := Nat.zero_le x.val
private theorem zmod2_one_le_of_ne_zero {x : ZMod 2} (hx : x ≠ 0) : (1 : ZMod 2) ≤ x :=
  Nat.pos_of_ne_zero fun h ↦ hx (ZMod.val_injective 2 h)
private theorem exists_gl_sum_smul_eq_zero {k : ℕ} (F : Type*) {V : Type*} [Field F]
    [AddCommGroup V] [Module F V] (s : Fin k → V) :
    ∃ Q : GL (Fin k) F,
      ∀ i : Fin (k - Module.finrank F (Submodule.span F (Set.range s))),
        ∑ j : Fin k,
          Q.1 (i.castLE (Nat.sub_le k (Module.finrank F (Submodule.span F (Set.range s))))) j •
            s j = 0 := by
  let r := Module.finrank F (Submodule.span F (Set.range s))
  let L : (Fin k → F) →ₗ[F] V := Fintype.linearCombination F s
  have hker_dim : Module.finrank F (LinearMap.ker L) = k - r := by
    have h := LinearMap.finrank_range_add_finrank_ker L
    rw [Fintype.range_linearCombination F s, Module.finrank_fin_fun] at h; dsimp [r]; omega
  let bKer : Module.Basis (Fin (k - r)) F (LinearMap.ker L) :=
    (Module.finBasis F (LinearMap.ker L)).reindex (finCongr hker_dim)
  let u : Fin (k - r) → Fin k → F := fun i ↦ (bKer i).1
  have hu : LinearIndependent F u :=
    bKer.linearIndependent.map' (LinearMap.ker L).subtype (Submodule.ker_subtype _)
  obtain ⟨Q, hQ⟩ := exists_gl_of_linearIndependent_rows (Nat.sub_le k r) u hu
  refine ⟨Q, fun i ↦ ?_⟩; rw [hQ i]; have hmem : u i ∈ LinearMap.ker L := (bKer i).2
  simpa [L, Fintype.linearCombination_apply] using hmem
private theorem zero_tensor3LexLE {k m n : ℕ} {F : Type*} [Zero F] [LinearOrder F]
    (h0 : ∀ x : F, 0 ≤ x) (T : Tensor3 k m n F) : tensor3LexLE 0 T :=
  Pi.toLex_monotone fun _ ↦ Pi.toLex_monotone fun _ ↦ Pi.toLex_monotone fun _ ↦ h0 _
private theorem zero_tensorLexLE {D : ℕ} {n : Fin D → ℕ} {F : Type*} [Zero F] [LinearOrder F]
    (h0 : ∀ x : F, 0 ≤ x) (T : Tensor D n F) : tensorLexLE 0 T := Pi.toLex_monotone fun _ ↦ h0 _

/-- If $r = \dim(\mathrm{span}\{T_{i, \dots} : 0 \le i < k\})$ is the axis-0 rank of a 3D tensor
$T$, then the first $k - r$ slices of $\mathrm{can}(T)$ are zero. -/
theorem prefix3_can3_sub_axisRank0_eq_zero {k m n : ℕ} {F : Type*} [Field F] [Fintype F]
    [LinearOrder F] (h0 : ∀ x : F, 0 ≤ x) (T : Tensor3 k m n F) :
    prefix3 (k - axisRank0 T) (Nat.sub_le k (axisRank0 T)) (can3 T) = 0 := by
  obtain ⟨Q₀, hQ₀⟩ := exists_gl_sum_smul_eq_zero F (slice0 T)
  let T' : Tensor3 k m n F := mulMode0 Q₀.1 (mulMode1 (1 : GL (Fin m) F).1
    (mulMode2 (1 : GL (Fin n) F).1 T))
  have hpref_zero : prefix3 (k - axisRank0 T) (Nat.sub_le k (axisRank0 T)) T' = 0 := by
    funext i; change (mulMode0 Q₀.1 (mulMode1 1 (mulMode2 1 T)))
      (i.castLE (Nat.sub_le k (axisRank0 T))) = 0
    rw [mulMode2_one, mulMode1_one, mulMode0_slice]; exact hQ₀ i
  have hle : tensor3LexLE (prefix3 (k - axisRank0 T) (Nat.sub_le k (axisRank0 T)) (can3 T)) 0 := by
    rw [← hpref_zero]; exact tensor3LexLE_prefix3 _ (can3_lexLE_of_isomorphic3 ⟨Q₀, 1, 1, rfl⟩)
  exact tensor3LexLE_antisymm hle (zero_tensor3LexLE h0 _)
/-- Over $\mathbb{F}_2$, the first $k - \mathrm{axisRank}_0(T)$ slices of $\mathrm{can}(T)$ are
zero. -/
theorem prefix3_can3_sub_axisRank0_eq_zero_zmod2 {k m n : ℕ} (T : Tensor3 k m n (ZMod 2)) :
    prefix3 (k - axisRank0 T) (Nat.sub_le k (axisRank0 T)) (can3 T) = 0 :=
  prefix3_can3_sub_axisRank0_eq_zero zmod2_zero_le T

/-- If $r = \mathrm{axisRank}_0(T)$ is the axis-0 rank of a `D`-dimensional tensor $T$ (`D > 0`),
then the first $n_0 - r$ axis-0 slices of $\mathrm{can}(T)$ are zero. -/
theorem prefixTensor_can_sub_axisRank_eq_zero {D : ℕ} [NeZero D] {n : Fin D → ℕ} {F : Type*}
    [Field F] [Fintype F] [LinearOrder F] (h0 : ∀ x : F, 0 ≤ x) (T : Tensor D n F) :
    prefixTensor 0 (n 0 - axisRank 0 T) (Nat.sub_le (n 0) (axisRank 0 T)) (can T) = 0 := by
  obtain ⟨Q₀, hQ₀⟩ := exists_gl_sum_smul_eq_zero F (axisSlice 0 T)
  let Q : (d : Fin D) → GL (Fin (n d)) F := fun d ↦
    if h : d = 0 then reindexGL (congrArg n h.symm) Q₀ else 1
  let T' : Tensor D n F := modeTupleProd (fun d ↦ (Q d).1) T
  let hp : n 0 - axisRank 0 T ≤ n 0 := Nat.sub_le (n 0) (axisRank 0 T)
  have hpref_zero : prefixTensor 0 (n 0 - axisRank 0 T) hp T' = 0 := by
    ext i; change (∑ j : (d : Fin D) → Fin (n d), (∏ d, (Q d).1 (embedIdx0 hp i d) (j d)) * T j) = 0
    let idx0 : Fin (n 0 - axisRank 0 T) :=
      Fin.cast (Function.update_self 0 (n 0 - axisRank 0 T) n) (i 0)
    have hhi := congrFun (hQ₀ idx0) (fun d' ↦ embedIdx0 hp i d'.1)
    simp only [Finset.sum_apply, Pi.smul_apply, axisSlice_apply, smul_eq_mul, Pi.zero_apply] at hhi
    rw [← hhi]
    let f : Fin (n 0) → (d : Fin D) → Fin (n d) := fun j0 x ↦
      if h : x = 0 then Fin.cast (congrArg n h.symm) j0 else embedIdx0 hp i x
    have hf_inj : Function.Injective f := fun a b hab ↦ by simpa [f] using congrFun hab 0
    let ef : Fin (n 0) ↪ ((d : Fin D) → Fin (n d)) := ⟨f, hf_inj⟩
    rw [← Finset.sum_subset (s₁ := Finset.univ.map ef) (Finset.subset_univ _)]
    · rw [Finset.sum_map]; refine Finset.sum_congr rfl fun j0 _ ↦ ?_; congr 1
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (0 : Fin D))]
      have hprod1 : (∏ d ∈ Finset.univ.erase (0 : Fin D),
          (Q d).1 (embedIdx0 hp i d) (ef j0 d)) = 1 := by
        refine Finset.prod_eq_one fun d hd ↦ ?_; have hd0 : d ≠ 0 := (Finset.mem_erase.mp hd).1
        have hQd : Q d = 1 := dite_eq_right_iff.mpr fun h ↦ (hd0 h).elim
        have hfd : ef j0 d = embedIdx0 hp i d := dite_eq_right_iff.mpr fun h ↦ (hd0 h).elim
        rw [hQd, hfd]; exact Matrix.one_apply_eq (embedIdx0 hp i d)
      rw [hprod1, mul_one]; rfl
    · intro j _ hj
      have hne : ∃ d : Fin D, d ≠ 0 ∧ embedIdx0 hp i d ≠ j d := by
        by_contra! hall
        refine hj (Finset.mem_map.mpr ⟨j 0, Finset.mem_univ _, funext fun d ↦ ?_⟩)
        dsimp [ef, f]; split_ifs with hd <;> [subst hd; exact hall d hd]; rfl
      rcases hne with ⟨d, hd0, hdj⟩
      have hQd : (Q d).1 (embedIdx0 hp i d) (j d) = 0 := by
        have hQd1 : Q d = 1 := dite_eq_right_iff.mpr fun h ↦ (hd0 h).elim
        rw [hQd1]; exact Matrix.one_apply_ne hdj
      rw [Finset.prod_eq_zero (Finset.mem_univ d) hQd, zero_mul]
  have hle : tensorLexLE (prefixTensor 0 (n 0 - axisRank 0 T) hp (can T)) 0 := by
    rw [← hpref_zero]; exact tensorLexLE_prefixTensor_zero hp (can_lexLE_of_isomorphic ⟨Q, rfl⟩)
  exact tensorLexLE_antisymm hle (zero_tensorLexLE h0 _)

/-! ### Explicit 2D matrix canonicalization (Section 2, third lemma) -/

/-- The `r × r` reversal (anti-diagonal identity) matrix $H_r$ with `1`s on the anti-diagonal
`i + j + 1 = r` and `0`s elsewhere. -/
def reversalMatrix (r : ℕ) (F : Type*) [Zero F] [One F] : Matrix (Fin r) (Fin r) F :=
  fun i j ↦ if i.1 + j.1 + 1 = r then 1 else 0
/-- Entrywise evaluation of `reversalMatrix`. -/
@[simp] theorem reversalMatrix_apply {r : ℕ} {F : Type*} [Zero F] [One F] (i j : Fin r) :
    reversalMatrix r F i j = if i.1 + j.1 + 1 = r then 1 else 0 := rfl
/-- The canonical `m × n` matrix of rank `r`, with an `r × r` reversal block $H_r$ in the
bottom-right corner and `0` elsewhere. -/
def canonicalMatrix (m n r : ℕ) (F : Type*) [Zero F] [One F] : Matrix (Fin m) (Fin n) F :=
  fun i j ↦
    if m - r ≤ i.1 ∧ n - r ≤ j.1 ∧ (i.1 - (m - r)) + (j.1 - (n - r)) + 1 = r then 1 else 0
/-- Entrywise evaluation of `canonicalMatrix`. -/
@[simp] theorem canonicalMatrix_apply {m n r : ℕ} {F : Type*} [Zero F] [One F]
    (i : Fin m) (j : Fin n) :
    canonicalMatrix m n r F i j =
      if m - r ≤ i.1 ∧ n - r ≤ j.1 ∧ (i.1 - (m - r)) + (j.1 - (n - r)) + 1 = r then 1 else 0 := rfl
/-- Top `m - r` rows of `canonicalMatrix m n r F` are zero. -/
theorem canonicalMatrix_eq_zero_of_row_lt {m n r : ℕ} {F : Type*} [Zero F] [One F]
    {i : Fin m} (hi : i.1 < m - r) (j : Fin n) : canonicalMatrix m n r F i j = 0 := by
  simp only [canonicalMatrix_apply]; split_ifs with h <;> [omega; rfl]
/-- Left `n - r` columns of `canonicalMatrix m n r F` are zero. -/
theorem canonicalMatrix_eq_zero_of_col_lt {m n r : ℕ} {F : Type*} [Zero F] [One F]
    (i : Fin m) {j : Fin n} (hj : j.1 < n - r) : canonicalMatrix m n r F i j = 0 := by
  simp only [canonicalMatrix_apply]; split_ifs with h <;> [omega; rfl]
/-- Bottom-right `r × r` subblock of `canonicalMatrix m n r F` is `reversalMatrix r F`. -/
theorem canonicalMatrix_bottom_right {m n r : ℕ} {F : Type*} [Zero F] [One F]
    (hm : r ≤ m) (hn : r ≤ n) (i j : Fin r) :
    canonicalMatrix m n r F ⟨m - r + i.1, by omega⟩ ⟨n - r + j.1, by omega⟩ =
      reversalMatrix r F i j := by
  simp only [canonicalMatrix_apply, reversalMatrix_apply]; split_ifs <;> first | rfl | omega

/-- Block-matrix decomposition of `canonicalMatrix m n r F` into
$\begin{bmatrix} 0 & 0 \\ 0 & H_r \end{bmatrix}$. -/
theorem canonicalMatrix_eq_fromBlocks {m n r : ℕ} {F : Type*} [Zero F] [One F]
    (hm : r ≤ m) (hn : r ≤ n) :
    canonicalMatrix m n r F =
      (Matrix.fromBlocks (0 : Matrix (Fin (m - r)) (Fin (n - r)) F)
        (0 : Matrix (Fin (m - r)) (Fin r) F) (0 : Matrix (Fin r) (Fin (n - r)) F)
        (reversalMatrix r F)).submatrix
        (finSumFinEquiv.trans (finCongr (Nat.sub_add_cancel hm))).symm
        (finSumFinEquiv.trans (finCongr (Nat.sub_add_cancel hn))).symm := by
  ext i j; simp only [Matrix.submatrix_apply, Equiv.symm_trans_apply, finCongr_symm, finCongr_apply]
  rcases hi : finSumFinEquiv.symm (Fin.cast (Nat.sub_add_cancel hm).symm i) with i₁ | i₂
  · have hi' := congrArg finSumFinEquiv hi
    simp only [Equiv.apply_symm_apply, finSumFinEquiv_apply_left] at hi'
    have hi_lt : i.1 < m - r := by have : i.1 = i₁.1 := congrArg Fin.val hi'; omega
    rw [canonicalMatrix_eq_zero_of_row_lt hi_lt]
    rcases finSumFinEquiv.symm (Fin.cast (Nat.sub_add_cancel hn).symm j) <;> rfl
  · rcases hj : finSumFinEquiv.symm (Fin.cast (Nat.sub_add_cancel hn).symm j) with j₁ | j₂
    · have hj' := congrArg finSumFinEquiv hj
      simp only [Equiv.apply_symm_apply, finSumFinEquiv_apply_left] at hj'
      have hj_lt : j.1 < n - r := by have : j.1 = j₁.1 := congrArg Fin.val hj'; omega
      rw [canonicalMatrix_eq_zero_of_col_lt i hj_lt]; rfl
    · have hi' := congrArg finSumFinEquiv hi; have hj' := congrArg finSumFinEquiv hj
      simp only [Equiv.apply_symm_apply, finSumFinEquiv_apply_right] at hi' hj'
      have hi_val : i.1 = m - r + i₂.1 := congrArg Fin.val hi'
      have hj_val : j.1 = n - r + j₂.1 := congrArg Fin.val hj'
      have hi_eq : i = ⟨m - r + i₂.1, by omega⟩ := Fin.ext hi_val
      have hj_eq : j = ⟨n - r + j₂.1, by omega⟩ := Fin.ext hj_val
      rw [hi_eq, hj_eq, canonicalMatrix_bottom_right hm hn i₂ j₂]; rfl

private def permRowGL {n : ℕ} (F : Type*) [CommRing F] (σ : Equiv.Perm (Fin n)) :
    GL (Fin n) F where
  val := Matrix.of fun i j ↦ if σ i = j then 1 else 0
  inv := Matrix.of fun i j ↦ if σ.symm i = j then 1 else 0
  val_inv := by
    ext i l; simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply, ite_mul, one_mul,
      zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Equiv.symm_apply_eq,
      σ.injective.eq_iff]
  inv_val := by
    ext i l; simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply, ite_mul, one_mul,
      zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Equiv.apply_symm_apply]
private theorem permRowGL_mul_apply {n m : ℕ} {F : Type*} [CommRing F]
    (σ : Equiv.Perm (Fin n)) (A : Matrix (Fin n) (Fin m) F) (i : Fin n) (j : Fin m) :
    ((permRowGL F σ).1 * A) i j = A (σ i) j := by simp [permRowGL, Matrix.mul_apply]
private def transposeGL {n : ℕ} {F : Type*} [CommRing F] (Q : GL (Fin n) F) : GL (Fin n) F where
  val := Q.1ᵀ
  inv := (Q⁻¹).1ᵀ
  val_inv := by rw [← Matrix.transpose_mul, Units.inv_mul, Matrix.transpose_one]
  inv_val := by rw [← Matrix.transpose_mul, Units.mul_inv, Matrix.transpose_one]

/-- Every `m × n` matrix `M` over a field `F` is isomorphic to `canonicalMatrix m n M.rank F`. -/
theorem isomorphic2_canonicalMatrix {m n : ℕ} {F : Type*} [Field F]
    (M : Matrix (Fin m) (Fin n) F) : Isomorphic2 M (canonicalMatrix m n M.rank F) := by
  let r := M.rank; have hm : r ≤ m := M.rank_le_height; have hn : r ≤ n := M.rank_le_width
  have hrow_rank : Module.finrank F (Submodule.span F (Set.range M.row)) = r :=
    M.rank_eq_finrank_span_row.symm
  obtain ⟨P₀, hP₀⟩ := exists_gl_sum_smul_eq_zero F M.row
  let M₁ : Matrix (Fin m) (Fin n) F := P₀.1 * M
  have hM₁_zero : ∀ i : Fin m, i.1 < m - r → M₁ i = 0 := by
    intro i hi
    have hi' : i = (⟨i.1, by omega⟩ : Fin (m - Module.finrank F
        (Submodule.span F (Set.range M.row)))).castLE (Nat.sub_le m _) := rfl
    have h0 := hP₀ ⟨i.1, by omega⟩; rw [← hi'] at h0; ext j
    have h0j := congrFun h0 j
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h0j; exact h0j
  have hiso₁ : Isomorphic2 M M₁ := ⟨P₀, 1, by simp [M₁]⟩
  have hM₁_rank : M₁.rank = r := (matrix_rank_eq_of_isomorphic2 hiso₁).symm
  let u : Fin r → (Fin n → F) := fun i ↦ M₁ ⟨m - r + i.1, by omega⟩
  have hspan_eq : Submodule.span F (Set.range M₁.row) = Submodule.span F (Set.range u) := by
    apply le_antisymm <;> rw [Submodule.span_le] <;> rintro _ ⟨i, rfl⟩
    · by_cases hi : i.1 < m - r
      · change M₁ i ∈ _; rw [hM₁_zero i hi]; exact Submodule.zero_mem _
      · exact Submodule.subset_span ⟨⟨i.1 - (m - r), by omega⟩,
          congrArg M₁ (Fin.ext (by dsimp; omega))⟩
    · exact Submodule.subset_span ⟨⟨m - r + i.1, by omega⟩, rfl⟩
  have hu_finrank : Module.finrank F (Submodule.span F (Set.range u)) = Fintype.card (Fin r) := by
    rw [Fintype.card_fin, ← hspan_eq, ← M₁.rank_eq_finrank_span_row, hM₁_rank]
  have hu : LinearIndependent F u :=
    linearIndependent_iff_card_eq_finrank_span.mpr hu_finrank.symm
  obtain ⟨Q, hQ⟩ := exists_gl_of_linearIndependent_rows hn u hu
  let σ : Equiv.Perm (Fin n) :=
    { toFun := fun x ↦ ⟨n - 1 - x.1, by omega⟩, invFun := fun x ↦ ⟨n - 1 - x.1, by omega⟩
      left_inv := fun _ ↦ by ext; dsimp; omega, right_inv := fun _ ↦ by ext; dsimp; omega }
  let Q₁ : GL (Fin n) F := permRowGL F σ * Q
  have hmul : canonicalMatrix m n r F * Q₁.1 = M₁ := by
    ext k l; simp only [Matrix.mul_apply, canonicalMatrix_apply]
    by_cases hk : k.1 < m - r
    · rw [Finset.sum_eq_zero, hM₁_zero k hk, Pi.zero_apply]
      intro x _; split_ifs with h <;> [omega; exact zero_mul _]
    · let i : Fin r := ⟨k.1 - (m - r), by omega⟩; let x₀ : Fin n := ⟨n - 1 - i.1, by omega⟩
      rw [Fintype.sum_eq_single x₀]
      · have hcond : m - r ≤ k.1 ∧ n - r ≤ x₀.1 ∧ (k.1 - (m - r)) + (x₀.1 - (n - r)) + 1 = r := by
          dsimp [x₀, i]; omega
        rw [ite_eq_left_iff.mpr fun h ↦ (h hcond).elim, one_mul]
        change ((permRowGL F σ).1 * Q.1) x₀ l = M₁ k l; rw [permRowGL_mul_apply]
        have hσ : σ x₀ = i.castLE hn := Fin.ext (by dsimp [σ, x₀, i]; omega)
        rw [hσ, congrFun (hQ i) l]; exact congrFun (congrArg M₁ (Fin.ext (by dsimp [i]; omega))) l
      · intro x hx
        have hnot : ¬ (m - r ≤ k.1 ∧ n - r ≤ x.1 ∧
            (k.1 - (m - r)) + (x.1 - (n - r)) + 1 = r) := by
          rintro ⟨_, h2, h3⟩; apply hx; ext; dsimp [x₀, i]; omega
        rw [ite_eq_right_iff.mpr fun h ↦ (hnot h).elim, zero_mul]
  refine ⟨P₀, transposeGL (Q₁⁻¹), ?_⟩
  change P₀.1 * M * (Q₁⁻¹).1ᵀᵀ = canonicalMatrix m n r F; rw [Matrix.transpose_transpose]
  change M₁ * (Q₁⁻¹).1 = canonicalMatrix m n r F
  rw [← hmul, Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one]
/-- Two `m × n` matrices over a field are isomorphic if and only if they have the same rank. -/
theorem isomorphic2_iff_rank_eq {m n : ℕ} {F : Type*} [Field F]
    (M M' : Matrix (Fin m) (Fin n) F) : Isomorphic2 M M' ↔ M.rank = M'.rank :=
  ⟨matrix_rank_eq_of_isomorphic2, fun h ↦
    (isomorphic2_canonicalMatrix M).trans (h ▸ (isomorphic2_canonicalMatrix M').symm)⟩

private theorem rank_lt_of_matLexLT_canonicalMatrix {m n r : ℕ} {F : Type*} [Field F]
    [LinearOrder F] (hm : r ≤ m) (hn : r ≤ n) (h0 : ∀ x : F, 0 ≤ x)
    (h1 : ∀ x : F, x ≠ 0 → 1 ≤ x) {M' : Matrix (Fin m) (Fin n) F}
    (hlt : matLexLT M' (canonicalMatrix m n r F)) : M'.rank < r := by
  rcases (matLexLT_iff M' (canonicalMatrix m n r F)).mp hlt with ⟨i, hi, j, hj, hij⟩
  have hCij_ne : canonicalMatrix m n r F i j ≠ 0 := fun hzero ↦
    not_le_of_gt (hzero ▸ hij) (h0 (M' i j))
  have hcond : m - r ≤ i.1 ∧ n - r ≤ j.1 ∧ (i.1 - (m - r)) + (j.1 - (n - r)) + 1 = r := by
    by_contra hnot
    exact hCij_ne (by rw [canonicalMatrix_apply, ite_eq_right_iff.mpr fun h ↦ (hnot h).elim])
  rcases hcond with ⟨hmr, hnr, hsum⟩
  have hCij_one : canonicalMatrix m n r F i j = 1 := by
    rw [canonicalMatrix_apply, ite_eq_left_iff.mpr fun h ↦ (h ⟨hmr, hnr, hsum⟩).elim]
  rw [hCij_one] at hij
  have hM'ij_zero : M' i j = 0 := by by_contra hne; exact not_le_of_gt hij (h1 (M' i j) hne)
  have hM'i_le_zero : ∀ l : Fin n, l ≤ j → M' i l = 0 := by
    intro l hl; rcases lt_or_eq_of_le hl with hlt_l | rfl
    · rw [hj l hlt_l]; simp only [canonicalMatrix_apply]
      split_ifs with h <;> [exfalso; rfl]; have : l.1 < j.1 := hlt_l; omega
    · exact hM'ij_zero
  let g : Fin (r - 1) → Fin m := fun a ↦
    ⟨if m - r + a.1 < i.1 then m - r + a.1 else m - r + a.1 + 1, by split_ifs <;> omega⟩
  let W : Submodule F (Fin n → F) := Submodule.span F (Set.range (M'.row ∘ g))
  have hmem_W_of_ne : ∀ x : Fin m, m - r ≤ x.1 → x ≠ i → M' x ∈ W := by
    intro x hmx hne; have hval_ne : x.1 ≠ i.1 := fun h ↦ hne (Fin.ext h)
    by_cases hlt_x : x.1 < i.1
    · exact Submodule.subset_span ⟨⟨x.1 - (m - r), by omega⟩,
        congrArg M' (Fin.ext (by dsimp [g]; split_ifs <;> omega))⟩
    · exact Submodule.subset_span ⟨⟨x.1 - (m - r) - 1, by omega⟩,
        congrArg M' (Fin.ext (by dsimp [g]; split_ifs <;> omega))⟩
  have hterm_mem_W : ∀ l : Fin n, M' i l • (Pi.single l 1 : Fin n → F) ∈ W := by
    intro l; by_cases hle_l : l ≤ j
    · rw [hM'i_le_zero l hle_l, zero_smul]; exact Submodule.zero_mem W
    · have hgt_l : j.1 < l.1 := not_le.mp hle_l
      let x : Fin m := ⟨m - r + (n - 1 - l.1), by omega⟩
      have hx_lt : x < i := by change x.1 < i.1; dsimp [x]; omega
      have hx_mem : M' x ∈ W := hmem_W_of_ne x (by dsimp [x]; omega) (ne_of_lt hx_lt)
      have hx_eq : M' x = Pi.single l 1 := by
        rw [hi x hx_lt]; ext c; simp only [canonicalMatrix_apply, Pi.single_apply]
        split_ifs with h1 h2 h3 <;> first | rfl |
          (exfalso; have hc : c.1 ≠ l.1 := fun h ↦ h2 (Fin.ext h); dsimp [x] at h1; omega) |
          (exfalso; have hc : c.1 = l.1 := congrArg Fin.val h3; dsimp [x] at h1; omega)
      rw [← hx_eq]; exact Submodule.smul_mem W (M' i l) hx_mem
  have hM'i_mem_W : M' i ∈ W := by
    have hdecomp : M' i = ∑ l : Fin n, M' i l • (Pi.single l 1 : Fin n → F) := by
      ext c; simp [Pi.single_apply]
    rw [hdecomp]; exact Submodule.sum_mem W fun l _ ↦ hterm_mem_W l
  have hspan_le : Submodule.span F (Set.range M'.row) ≤ W := by
    rw [Submodule.span_le]; rintro _ ⟨x, rfl⟩; change M' x ∈ W
    by_cases hmx : x.1 < m - r
    · rw [hi x (Nat.lt_of_lt_of_le hmx hmr), show canonicalMatrix m n r F x = 0 from
        funext fun c ↦ canonicalMatrix_eq_zero_of_row_lt hmx c]; exact Submodule.zero_mem W
    · by_cases hxi : x = i
      · subst hxi; exact hM'i_mem_W
      · exact hmem_W_of_ne x (not_lt.mp hmx) hxi
  have hW_dim : Module.finrank F (Submodule.span F (Set.range (M'.row ∘ g))) ≤ r - 1 := by
    rw [← Fintype.range_linearCombination F (M'.row ∘ g)]
    exact (LinearMap.finrank_range_le (Fintype.linearCombination F (M'.row ∘ g))).trans_eq
      (Module.finrank_fin_fun F)
  have hrank_le : M'.rank ≤ r - 1 := by
    rw [M'.rank_eq_finrank_span_row]; exact (Submodule.finrank_mono hspan_le).trans hW_dim
  omega
private theorem canonicalMatrix_lexLE_of_rank_le {m n r : ℕ} {F : Type*} [Field F]
    [LinearOrder F] (hm : r ≤ m) (hn : r ≤ n) (h0 : ∀ x : F, 0 ≤ x)
    (h1 : ∀ x : F, x ≠ 0 → 1 ≤ x) {M' : Matrix (Fin m) (Fin n) F} (hr : r ≤ M'.rank) :
    matLexLE (canonicalMatrix m n r F) M' := by
  by_contra hnot
  exact not_lt_of_ge hr
    (rank_lt_of_matLexLT_canonicalMatrix hm hn h0 h1 (not_matLexLE_iff_matLexLT.mp hnot))

/-- For any `m × n` matrix `M` over a finite field `F` with `0` minimal and `1` minimal among
nonzero elements, $\mathrm{can}(M)$ equals `canonicalMatrix m n M.rank F`. -/
theorem can2_eq_canonicalMatrix {m n : ℕ} {F : Type*} [Field F] [Fintype F] [LinearOrder F]
    (h0 : ∀ x : F, 0 ≤ x) (h1 : ∀ x : F, x ≠ 0 → 1 ≤ x) (M : Matrix (Fin m) (Fin n) F) :
    can2 M = canonicalMatrix m n M.rank F :=
  matLexLE_antisymm (can2_lexLE_of_isomorphic2 (isomorphic2_canonicalMatrix M))
    (canonicalMatrix_lexLE_of_rank_le M.rank_le_height M.rank_le_width h0 h1
      (matrix_rank_eq_of_isomorphic2 (isomorphic2_can2 M)).le)
/-- Over $\mathbb{F}_2$, the canonicalization $\mathrm{can}(M)$ of any `m × n` matrix `M` is
`canonicalMatrix m n M.rank (ZMod 2)`. -/
theorem can2_eq_canonicalMatrix_zmod2 {m n : ℕ} (M : Matrix (Fin m) (Fin n) (ZMod 2)) :
    can2 M = canonicalMatrix m n M.rank (ZMod 2) :=
  can2_eq_canonicalMatrix zmod2_zero_le (fun _ ↦ zmod2_one_le_of_ne_zero) M

private theorem matLexLT_canonicalMatrix_of_lt {m n r₁ r₂ : ℕ} {F : Type*} [Field F]
    [LinearOrder F] (hlt : r₁ < r₂) (hm : r₂ ≤ m) (hn : r₂ ≤ n) (h0 : ∀ x : F, 0 ≤ x) :
    matLexLT (canonicalMatrix m n r₁ F) (canonicalMatrix m n r₂ F) := by
  rw [matLexLT_iff]
  let i : Fin m := ⟨m - r₂, by omega⟩; let j : Fin n := ⟨n - 1, by omega⟩
  refine ⟨i, fun i' hi' ↦ ?_, j, fun j' hj' ↦ ?_, ?_⟩
  · ext c; have hi'₂ : i'.1 < m - r₂ := hi'; have hi'₁ : i'.1 < m - r₁ := by omega
    rw [canonicalMatrix_eq_zero_of_row_lt hi'₁, canonicalMatrix_eq_zero_of_row_lt hi'₂]
  · have hi₁ : i.1 < m - r₁ := by dsimp [i]; omega
    rw [canonicalMatrix_eq_zero_of_row_lt hi₁]; simp only [canonicalMatrix_apply]
    split_ifs with h <;> [exfalso; rfl]; have : j'.1 < n - 1 := hj'; dsimp [i] at h; omega
  · have hi₁ : i.1 < m - r₁ := by dsimp [i]; omega
    rw [canonicalMatrix_eq_zero_of_row_lt hi₁]
    have hC₂ : canonicalMatrix m n r₂ F i j = 1 := by
      simp only [canonicalMatrix_apply]
      split_ifs with h <;> [rfl; (exfalso; dsimp [i, j] at h; omega)]
    rw [hC₂]; exact lt_of_le_of_ne (h0 1) zero_ne_one

/-- Two `m × n` matrices have equal canonicalization if and only if they have equal rank. -/
theorem can2_eq_can2_iff_rank_eq {m n : ℕ} {F : Type*} [Field F] [Fintype F] [LinearOrder F]
    (h0 : ∀ x : F, 0 ≤ x) (h1 : ∀ x : F, x ≠ 0 → 1 ≤ x)
    (M M' : Matrix (Fin m) (Fin n) F) : can2 M = can2 M' ↔ M.rank = M'.rank :=
  ⟨fun h ↦ matrix_rank_eq_of_isomorphic2
    ((isomorphic2_can2 M).trans (h ▸ (isomorphic2_can2 M').symm)),
   fun h ↦ by rw [can2_eq_canonicalMatrix h0 h1 M, can2_eq_canonicalMatrix h0 h1 M', h]⟩
/-- Lower matrix rank corresponds to strictly lower lexical order of matrix canonicalizations. -/
theorem matLexLT_can2_iff_rank_lt {m n : ℕ} {F : Type*} [Field F] [Fintype F] [LinearOrder F]
    (h0 : ∀ x : F, 0 ≤ x) (h1 : ∀ x : F, x ≠ 0 → 1 ≤ x)
    (M M' : Matrix (Fin m) (Fin n) F) : matLexLT (can2 M) (can2 M') ↔ M.rank < M'.rank := by
  rw [can2_eq_canonicalMatrix h0 h1 M, can2_eq_canonicalMatrix h0 h1 M']
  refine ⟨fun h ↦ ?_,
    fun hlt ↦ matLexLT_canonicalMatrix_of_lt hlt M'.rank_le_height M'.rank_le_width h0⟩
  by_contra hnot; rcases lt_or_eq_of_le (not_lt.mp hnot) with hgt | heq
  · exact matLexLT_irrefl _ (matLexLT_trans h
      (matLexLT_canonicalMatrix_of_lt hgt M.rank_le_height M.rank_le_width h0))
  · exact matLexLT_irrefl _ (heq ▸ h)

/-! ### Prefix dominance `GeZero`, mode-(1,2) isomorphism `Iso12`, stabilizer orbits, and `can0` -/

/-- Axis-0 dominance $T \ge_0 S$: $S$ is obtained from $T$ by a rank-$k'$ mode-0 matrix
$P \in F^{k' \times k}$ and invertible mode-1,2 matrices $Q_1 \in \mathrm{GL}_m(F)$,
$Q_2 \in \mathrm{GL}_n(F)$. -/
def GeZero {k k' m n : ℕ} {F : Type*} [CommRing F]
    (T : Tensor3 k m n F) (S : Tensor3 k' m n F) : Prop :=
  ∃ (P : Matrix (Fin k') (Fin k) F) (Q₁ : GL (Fin m) F) (Q₂ : GL (Fin n) F),
    P.rank = k' ∧ mulMode0 P (mulMode1 Q₁.1 (mulMode2 Q₂.1 T)) = S
/-- If $T \ge_0 S$, then the axis-0 dimension $k'$ of $S$ is at most the axis-0 dimension $k$ of
$T$. -/
theorem le_of_geZero {k k' m n : ℕ} {F : Type*} [CommRing F] [StrongRankCondition F]
    {T : Tensor3 k m n F} {S : Tensor3 k' m n F} (h : GeZero T S) : k' ≤ k := by
  rcases h with ⟨P, _, _, hPrank, _⟩; exact hPrank ▸ P.rank_le_width

/-- Over a field, $T \ge_0 S$ holds if and only if $S$ is a $k'$-slice prefix of some tensor $T'$
isomorphic to $T$. -/
theorem exists_isomorphic3_prefix3_of_geZero {k k' m n : ℕ} {F : Type*} [Field F]
    (T : Tensor3 k m n F) (S : Tensor3 k' m n F) :
    GeZero T S ↔
      ∃ (hk' : k' ≤ k) (T' : Tensor3 k m n F), Isomorphic3 T T' ∧ prefix3 k' hk' T' = S := by
  constructor
  · rintro ⟨P, Q₁, Q₂, hPrank, rfl⟩
    have hk' : k' ≤ k := hPrank ▸ P.rank_le_width
    have hP_finrank : Module.finrank F (Submodule.span F (Set.range P.row)) =
        Fintype.card (Fin k') := by rw [Fintype.card_fin, ← P.rank_eq_finrank_span_row, hPrank]
    have hP_li : LinearIndependent F P.row :=
      linearIndependent_iff_card_eq_finrank_span.mpr hP_finrank.symm
    obtain ⟨Q₀, hQ₀⟩ := exists_gl_of_linearIndependent_rows hk' P.row hP_li
    refine ⟨hk', mulMode0 Q₀.1 (mulMode1 Q₁.1 (mulMode2 Q₂.1 T)), ⟨Q₀, Q₁, Q₂, rfl⟩, ?_⟩
    ext i j l; simp only [prefix3_apply, mulMode0_apply]
    refine Finset.sum_congr rfl fun x _ ↦ ?_; rw [congrFun (hQ₀ i) x]; rfl
  · rintro ⟨hk', T', ⟨Q₀, Q₁, Q₂, rfl⟩, rfl⟩
    let P : Matrix (Fin k') (Fin k) F := Matrix.of fun i ↦ Q₀.1 (i.castLE hk')
    have hQ₀_finrank : Module.finrank F (Submodule.span F (Set.range Q₀.1.row)) =
        Fintype.card (Fin k) := by
      rw [← Q₀.1.rank_eq_finrank_span_row, Matrix.rank_of_isUnit Q₀.1 Q₀.isUnit]
    have hQ₀_li : LinearIndependent F Q₀.1.row :=
      linearIndependent_iff_card_eq_finrank_span.mpr hQ₀_finrank.symm
    have hP_li : LinearIndependent F P.row :=
      hQ₀_li.comp (Fin.castLE hk') (Fin.castLE_injective hk')
    exact ⟨P, Q₁, Q₂, by rw [hP_li.rank_matrix, Fintype.card_fin], rfl⟩

/-- Any $k'$-slice prefix of a 3D tensor $T$ satisfies $T \ge_0 T_{:k', \dots}$. -/
theorem geZero_prefix3_self {k k' m n : ℕ} {F : Type*} [Field F]
    (hk' : k' ≤ k) (T : Tensor3 k m n F) : GeZero T (prefix3 k' hk' T) :=
  (exists_isomorphic3_prefix3_of_geZero T _).mpr ⟨hk', T, Isomorphic3.refl T, rfl⟩
/-- Reflexivity of `GeZero`. -/
theorem geZero_refl {k m n : ℕ} {F : Type*} [Field F] (T : Tensor3 k m n F) : GeZero T T :=
  geZero_prefix3_self le_rfl T
/-- Isomorphic 3D tensors satisfy `GeZero`. -/
theorem geZero_of_isomorphic3 {k m n : ℕ} {F : Type*} [Field F]
    {T T' : Tensor3 k m n F} (h : Isomorphic3 T T') : GeZero T T' :=
  (exists_isomorphic3_prefix3_of_geZero T T').mpr ⟨le_rfl, T', h, rfl⟩
/-- Transitivity of `GeZero`. -/
theorem geZero_trans {k₁ k₂ k₃ m n : ℕ} {F : Type*} [Field F]
    {T₁ : Tensor3 k₁ m n F} {T₂ : Tensor3 k₂ m n F} {T₃ : Tensor3 k₃ m n F}
    (h₁₂ : GeZero T₁ T₂) (h₂₃ : GeZero T₂ T₃) : GeZero T₁ T₃ := by
  rcases (exists_isomorphic3_prefix3_of_geZero T₁ T₂).mp h₁₂ with ⟨hk₂, T₁', hiso₁, rfl⟩
  rcases (exists_isomorphic3_prefix3_of_geZero _ T₃).mp h₂₃ with
    ⟨hk₃, T₂', ⟨Q₀, Q₁, Q₂, rfl⟩, rfl⟩
  let T₁'' := mulMode0 (extendGL hk₂ Q₀).1 (mulMode1 Q₁.1 (mulMode2 Q₂.1 T₁'))
  have hiso₂ : Isomorphic3 T₁ T₁'' := hiso₁.trans ⟨extendGL hk₂ Q₀, Q₁, Q₂, rfl⟩
  refine (exists_isomorphic3_prefix3_of_geZero T₁ _).mpr ⟨hk₃.trans hk₂, T₁'', hiso₂, ?_⟩
  have hpref : prefix3 k₂ hk₂ T₁'' =
      mulMode0 Q₀.1 (mulMode1 Q₁.1 (mulMode2 Q₂.1 (prefix3 k₂ hk₂ T₁'))) := by
    dsimp [T₁'', extendGL]; rw [prefix3_mulMode0_extendMat]; rfl
  ext i j l; exact congrFun (congrFun (congrFun hpref (i.castLE hk₃)) j) l

section Iso12AndCan0
variable {k m n : ℕ} {F : Type*} [CommRing F]

/-- Mode-(1,2) isomorphism $T \sim_{1,2} T'$: $Q_1 \times_1 Q_2 \times_2 T = T'$ for some
$Q_1 \in \mathrm{GL}_m(F)$ and $Q_2 \in \mathrm{GL}_n(F)$. -/
def Iso12 (T T' : Tensor3 k m n F) : Prop :=
  ∃ (Q₁ : GL (Fin m) F) (Q₂ : GL (Fin n) F), mulMode1 Q₁.1 (mulMode2 Q₂.1 T) = T'
/-- Reflexivity of `Iso12`. -/
theorem Iso12.refl (T : Tensor3 k m n F) : Iso12 T T := ⟨1, 1, by simp⟩
/-- Symmetry of `Iso12`. -/
theorem Iso12.symm {T T' : Tensor3 k m n F} (h : Iso12 T T') : Iso12 T' T := by
  rcases h with ⟨Q₁, Q₂, rfl⟩; refine ⟨Q₁⁻¹, Q₂⁻¹, ?_⟩
  rw [← mulMode1_mulMode2 Q₁.1 (Q₂⁻¹).1, mulMode1_mulMode1, mulMode2_mulMode2,
    Units.inv_mul, Units.inv_mul, mulMode2_one, mulMode1_one]
/-- Transitivity of `Iso12`. -/
theorem Iso12.trans {T₁ T₂ T₃ : Tensor3 k m n F} (h₁₂ : Iso12 T₁ T₂) (h₂₃ : Iso12 T₂ T₃) :
    Iso12 T₁ T₃ := by
  rcases h₁₂ with ⟨Q₁, Q₂, rfl⟩; rcases h₂₃ with ⟨P₁, P₂, rfl⟩; refine ⟨P₁ * Q₁, P₂ * Q₂, ?_⟩
  rw [← mulMode1_mulMode2 Q₁.1 P₂.1, mulMode1_mulMode1, mulMode2_mulMode2]; rfl
/-- Mode-(1,2) isomorphism implies full 3D tensor isomorphism. -/
theorem Iso12.isomorphic3 {T T' : Tensor3 k m n F} (h : Iso12 T T') : Isomorphic3 T T' := by
  rcases h with ⟨Q₁, Q₂, rfl⟩; exact ⟨1, Q₁, Q₂, by simp⟩

/-- The mode-(1,2) stabilizer $\{(Q_1, Q_2) \in \mathrm{GL}_m(F) \times \mathrm{GL}_n(F) :
Q_1 \times_1 Q_2 \times_2 S = S\}$ of a 3D tensor $S$. -/
def stab12 (S : Tensor3 k m n F) : Set (GL (Fin m) F × GL (Fin n) F) :=
  {Q | mulMode1 Q.1.1 (mulMode2 Q.2.1 S) = S}
/-- The orbit $\{Q_1 M Q_2^\top : (Q_1, Q_2) \in \mathrm{stab}_{1,2}(S)\}$ of a slice
$M \in F^{m \times n}$ under the mode-(1,2) stabilizer of $S$. -/
def orbitStab12 (S : Tensor3 k m n F) (M : Matrix (Fin m) (Fin n) F) :
    Set (Matrix (Fin m) (Fin n) F) :=
  {M' | ∃ Q ∈ stab12 S, Q.1.1 * M * Q.2.1ᵀ = M'}
/-- Two single-slice extensions $\mathrm{cat}_0(S, M)$ and $\mathrm{cat}_0(S, M')$ of the same
base tensor $S$ are $\sim_{1,2}$-isomorphic if and only if $M'$ lies in the
$\mathrm{stab}_{1,2}(S)$-orbit of $M$. -/
theorem iso12_cat0_iff_mem_orbitStab12 (S : Tensor3 k m n F) (M M' : Matrix (Fin m) (Fin n) F) :
    Iso12 (cat0 S M) (cat0 S M') ↔ M' ∈ orbitStab12 S M := by
  constructor
  · rintro ⟨Q₁, Q₂, h⟩; refine ⟨(Q₁, Q₂), funext fun i ↦ ?_, ?_⟩
    · simpa [mulMode1_slice, mulMode2_slice, cat0_castSucc] using congrFun h i.castSucc
    · simpa [mulMode1_slice, mulMode2_slice, cat0_last, Matrix.mul_assoc] using
        congrFun h (Fin.last k)
  · rintro ⟨⟨Q₁, Q₂⟩, hS, hM⟩; refine ⟨Q₁, Q₂, funext fun i ↦ Fin.lastCases ?_ (fun j ↦ ?_) i⟩
    · simpa [mulMode1_slice, mulMode2_slice, cat0_last, Matrix.mul_assoc] using hM
    · simpa [mulMode1_slice, mulMode2_slice, cat0_castSucc] using congrFun hS j

/-- Axis-0 isomorphism $T \sim_0 T'$: $Q_0 \times_0 T = T'$ for some $Q_0 \in \mathrm{GL}_k(F)$. -/
def Iso0 (T T' : Tensor3 k m n F) : Prop := ∃ Q₀ : GL (Fin k) F, mulMode0 Q₀.1 T = T'
/-- Reflexivity of `Iso0`. -/
theorem Iso0.refl (T : Tensor3 k m n F) : Iso0 T T := ⟨1, by simp⟩
/-- Symmetry of `Iso0`. -/
theorem Iso0.symm {T T' : Tensor3 k m n F} (h : Iso0 T T') : Iso0 T' T := by
  rcases h with ⟨Q₀, rfl⟩; exact ⟨Q₀⁻¹, by simp [mulMode0_mulMode0]⟩
/-- Transitivity of `Iso0`. -/
theorem Iso0.trans {T₁ T₂ T₃ : Tensor3 k m n F} (h₁₂ : Iso0 T₁ T₂) (h₂₃ : Iso0 T₂ T₃) :
    Iso0 T₁ T₃ := by
  rcases h₁₂ with ⟨Q₀, rfl⟩; rcases h₂₃ with ⟨P₀, rfl⟩
  exact ⟨P₀ * Q₀, (mulMode0_mulMode0 P₀.1 Q₀.1 T₁).symm⟩
/-- Axis-0 isomorphism implies full 3D tensor isomorphism. -/
theorem Iso0.isomorphic3 {T T' : Tensor3 k m n F} (h : Iso0 T T') : Isomorphic3 T T' := by
  rcases h with ⟨Q₀, rfl⟩; exact ⟨Q₀, 1, 1, by simp⟩

variable [Fintype F]

private noncomputable def iso0LexFinset (T : Tensor3 k m n F) : Finset (Tensor3Lex k m n F) :=
  @Finset.filter (Tensor3Lex k m n F)
    (fun x ↦ Iso0 T (fun i j l ↦ ofLex (ofLex (ofLex x i) j) l))
    (Classical.decPred _) Finset.univ
private theorem mem_iso0LexFinset {T : Tensor3 k m n F} {x : Tensor3Lex k m n F} :
    x ∈ iso0LexFinset T ↔ Iso0 T (fun i j l ↦ ofLex (ofLex (ofLex x i) j) l) :=
  @Finset.mem_filter_univ (Tensor3Lex k m n F) _
    (fun x ↦ Iso0 T (fun i j l ↦ ofLex (ofLex (ofLex x i) j) l)) (Classical.decPred _) x
private theorem iso0LexFinset_nonempty (T : Tensor3 k m n F) : (iso0LexFinset T).Nonempty :=
  ⟨toLex (fun i ↦ toLex (fun j ↦ toLex (T i j))), mem_iso0LexFinset.mpr (Iso0.refl T)⟩

variable [LinearOrder F]

/-- Axis-0 canonicalization $\mathrm{can}_0(T) := \min_{\mathrm{lex}}\{Q_0 \times_0 T :
Q_0 \in \mathrm{GL}_k(F)\}$. -/
@[no_expose] noncomputable def can0 (T : Tensor3 k m n F) : Tensor3 k m n F :=
  fun i j l ↦ ofLex (ofLex (ofLex ((iso0LexFinset T).min' (iso0LexFinset_nonempty T)) i) j) l
/-- Every 3D tensor is axis-0 isomorphic to `can0 T`. -/
theorem iso0_can0 (T : Tensor3 k m n F) : Iso0 T (can0 T) :=
  mem_iso0LexFinset.mp (Finset.min'_mem (iso0LexFinset T) (iso0LexFinset_nonempty T))
/-- Every 3D tensor is isomorphic to `can0 T`. -/
theorem isomorphic3_can0 (T : Tensor3 k m n F) : Isomorphic3 T (can0 T) := (iso0_can0 T).isomorphic3
/-- `can0 T` is lexically at most any tensor `T'` axis-0 isomorphic to `T`. -/
theorem can0_lexLE_of_iso0 {T T' : Tensor3 k m n F} (h : Iso0 T T') : tensor3LexLE (can0 T) T' :=
  Finset.min'_le (iso0LexFinset T) (toLex (fun i ↦ toLex (fun j ↦ toLex (T' i j))))
    (mem_iso0LexFinset.mpr h)
/-- `can0 T` is lexically at most `T`. -/
theorem can0_lexLE_self (T : Tensor3 k m n F) : tensor3LexLE (can0 T) T :=
  can0_lexLE_of_iso0 (Iso0.refl T)
/-- `can3 T` is lexically at most `can0 T`. -/
theorem can3_lexLE_can0 (T : Tensor3 k m n F) : tensor3LexLE (can3 T) (can0 T) :=
  can3_lexLE_of_isomorphic3 (isomorphic3_can0 T)
/-- Axis-0 isomorphic tensors have equal `can0`. -/
theorem can0_eq_of_iso0 {T T' : Tensor3 k m n F} (h : Iso0 T T') : can0 T = can0 T' :=
  tensor3LexLE_antisymm (can0_lexLE_of_iso0 (h.trans (iso0_can0 T')))
    (can0_lexLE_of_iso0 (h.symm.trans (iso0_can0 T)))
/-- `can0` is idempotent. -/
@[simp] theorem can0_can0 (T : Tensor3 k m n F) : can0 (can0 T) = can0 T :=
  (can0_eq_of_iso0 (iso0_can0 T)).symm
/-- Full canonicalization of `can0 T` equals `can3 T`. -/
@[simp] theorem can3_can0 (T : Tensor3 k m n F) : can3 (can0 T) = can3 T :=
  (can3_eq_of_isomorphic3 (isomorphic3_can0 T)).symm
/-- Axis-0 canonicalization of `can3 T` equals `can3 T`. -/
@[simp] theorem can0_can3 (T : Tensor3 k m n F) : can0 (can3 T) = can3 T :=
  tensor3LexLE_antisymm (can0_lexLE_self (can3 T))
    (by simpa only [can3_can3] using can3_lexLE_can0 (can3 T))

end Iso12AndCan0

/-- If $T \in F^{(k+1) \times m \times n}$ satisfies $T \ge_0 S$ for
$S \in F^{k \times m \times n}$, then $T$ is isomorphic to $\mathrm{cat}_0(S, M)$ for some slice
$M \in F^{m \times n}$, and to $\mathrm{cat}_0(S, M')$ for every $M'$ in the
$\mathrm{stab}_{1,2}(S)$-orbit of $M$. -/
theorem exists_cat0_isomorphic3_of_geZero {k m n : ℕ} {F : Type*} [Field F]
    {T : Tensor3 (k + 1) m n F} {S : Tensor3 k m n F} (hge : GeZero T S) :
    ∃ M : Matrix (Fin m) (Fin n) F,
      Isomorphic3 T (cat0 S M) ∧ ∀ M' ∈ orbitStab12 S M, Isomorphic3 T (cat0 S M') := by
  rcases (exists_isomorphic3_prefix3_of_geZero T S).mp hge with ⟨hk, T', hiso, hpref⟩
  let M : Matrix (Fin m) (Fin n) F := T' (Fin.last k)
  have hT'_eq : T' = cat0 S M := by
    funext i; refine Fin.lastCases (by simp [M]) (fun j ↦ ?_) i
    rw [cat0_castSucc, ← hpref]; rfl
  rw [hT'_eq] at hiso
  exact ⟨M, hiso, fun M' hM' ↦
    hiso.trans ((iso12_cat0_iff_mem_orbitStab12 S M M').mpr hM').isomorphic3⟩

/-- If a concise tensor $T \in F^{(k+1) \times m \times n}$ satisfies $T \ge_0 S$ for
$S \in F^{k \times m \times n}$, then $T$ is isomorphic to $\mathrm{cat}_0(S, M)$ for some slice
$M \notin \mathrm{span}\{S_{i, \dots} : 0 \le i < k\}$, and to $\mathrm{cat}_0(S, M')$ for every
$M'$ in the $\mathrm{stab}_{1,2}(S)$-orbit of $M$. -/
theorem exists_orbitStab12_rep_of_geZero_of_isConcise3 {k m n : ℕ} {F : Type*} [Field F]
    {T : Tensor3 (k + 1) m n F} {S : Tensor3 k m n F} (hT : IsConcise3 T) (hge : GeZero T S) :
    ∃ M : Matrix (Fin m) (Fin n) F,
      M ∉ axisSpan0 S ∧ Isomorphic3 T (cat0 S M) ∧
        ∀ M' ∈ orbitStab12 S M, Isomorphic3 T (cat0 S M') := by
  obtain ⟨M, hiso, horb⟩ := exists_cat0_isomorphic3_of_geZero hge
  refine ⟨M, fun hmem ↦ ?_, hiso, horb⟩
  have hspan_le : axisSpan0 (cat0 S M) ≤ axisSpan0 S := by
    change Submodule.span F (Set.range (slice0 (cat0 S M))) ≤ axisSpan0 S
    rw [Submodule.span_le]; rintro _ ⟨i, rfl⟩
    refine Fin.lastCases (by change cat0 S M (Fin.last k) ∈ axisSpan0 S; rwa [cat0_last])
      (fun j ↦ ?_) i
    change cat0 S M j.castSucc ∈ axisSpan0 S; rw [cat0_castSucc]
    exact Submodule.subset_span ⟨j, rfl⟩
  have hle1 : axisRank0 (cat0 S M) ≤ axisRank0 S := Submodule.finrank_mono hspan_le
  have hle2 : axisRank0 S ≤ k := axisRank0_le_left S
  have heq : axisRank0 (cat0 S M) = k + 1 := (axisRank0_eq_of_isomorphic3 hiso).symm.trans hT.1
  omega

end Papers.arxiv_2609_05648
