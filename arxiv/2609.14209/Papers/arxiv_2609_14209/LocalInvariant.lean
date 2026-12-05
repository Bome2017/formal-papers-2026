module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sarah Chehade, Andrew Vlasic, Rebekah
   Herrman, Rick Mukherjee, "Pauli Supported Invariants for Periodic Graphs-Derived
   Hamiltonians", arXiv:2609.14209 (v1), https://arxiv.org/abs/2609.14209. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.Lie.Unitary
public import PaperLib.LinearAlgebra.QuantumInformation.PauliBasis
public import Mathlib.Data.Nat.Log
public import Papers.arxiv_2609_14209.Neighborhoods
public import PaperLib.LinearAlgebra.QuantumInformation.PauliBellBasis
public import PaperLib.LinearAlgebra.QuantumInformation.CliffordGroup

/-!
# Local Pauli-Supported Invariants of Periodic Graphs

This module formalizes the canonical rooted local adjacency matrices, skew-Hermitian local
Hamiltonians, multi-qubit Pauli expansions, local root sets, and global root-set invariants
under standard Lean axioms:

- binary bit-vector encoding `bitsToNat`, `bitstringToFin`, and injective Boolean matrix
  encoding `boolMatToNat`, yielding an explicit, choice-independent canonical rooted adjacency
  matrix `canonicalRootedAdjMatrix` invariant under rooted graph isomorphisms,
- canonical qubit dimension `qubitCount` and zero-padding `padMatrix` into $2^n \times 2^n$
  complex matrices indexed by `Fin n → Bool`,
- local adjacency matrices `localAdjMatrixAt` / `localAdjMatrix`, skew-Hermitian local
  Hamiltonians `localHamiltonianAt` / `localHamiltonian` in `LieAlgebra.Unitary.su`, their
  multi-qubit Pauli expansions, and the local and global Pauli-support root sets
  `localRootSetAt`, `localRootSet`, and `globalRootSet`,
- translation invariance of local root sets in a space graph (`localRootSet_translateVertex`),
  reduction of the global root set to a finite unit-cell union (`globalRootSet_eq_biUnion_unitCell`,
  `finite_globalRootSet_of_spaceGraph`), and invariance of the global root set under graph
  isomorphisms and space-graph equivalence (`globalRootSet_eq_of_spaceGraphEquiv`),
- a non-degenerate two-vertex complete graph witness computing its one-qubit Pauli-$X$ root set.
-/

public section

namespace Papers.arxiv_2609_14209

open scoped BigOperators Matrix

/-! ### Binary Bit-Vector Encoding and Canonical Rooted Adjacency Matrices -/

section CanonicalAdjacency

/-- Binary integer encoding $\sum_{k=0}^{N-1} b_k 2^k$ of an $N$-bit Boolean vector. -/
def bitsToNat {N : ℕ} (f : Fin N → Bool) : ℕ :=
  ∑ k : Fin N, if f k then 2 ^ k.val else 0

/-- Defining formula for `bitsToNat`. -/
theorem bitsToNat_def {N : ℕ} (f : Fin N → Bool) :
    bitsToNat f = ∑ k : Fin N, if f k then 2 ^ k.val else 0 := by
  rfl

private theorem bitsToNat_succ {N : ℕ} (f : Fin (N + 1) → Bool) :
    bitsToNat f = (if f 0 then 1 else 0) + 2 * bitsToNat (fun k : Fin N ↦ f k.succ) := by
  rw [bitsToNat_def, bitsToNat_def, Fin.sum_univ_succ, Finset.mul_sum]
  simp only [Fin.val_zero, pow_zero, Fin.val_succ, pow_succ']
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  cases f k.succ <;> simp

/-- Every $N$-bit vector encodes to a natural number strictly less than $2^N$. -/
theorem bitsToNat_lt {N : ℕ} (f : Fin N → Bool) : bitsToNat f < 2 ^ N := by
  induction N with
  | zero =>
    simp [bitsToNat_def]
  | succ N ih =>
    rw [bitsToNat_succ, pow_succ']
    have hlt := ih (fun k : Fin N ↦ f k.succ)
    cases f 0 <;> simp <;> omega

private theorem testBit_add_two_mul_zero (b : Bool) (m : ℕ) :
    ((if b then 1 else 0) + 2 * m).testBit 0 = b := by
  rw [Nat.testBit_zero]
  cases b <;> simp

private theorem testBit_add_two_mul_succ (b : Bool) (m k : ℕ) :
    ((if b then 1 else 0) + 2 * m).testBit (k + 1) = m.testBit k := by
  rw [Nat.testBit_succ]
  have hdiv : ((if b then 1 else 0) + 2 * m) / 2 = m := by
    cases b <;> dsimp <;> omega
  rw [hdiv]

/-- Extracting bit `k` from `bitsToNat f` recovers `f k`. -/
@[simp]
theorem testBit_bitsToNat {N : ℕ} (f : Fin N → Bool) (k : Fin N) :
    (bitsToNat f).testBit k.val = f k := by
  induction N with
  | zero => exact Fin.elim0 k
  | succ N ih =>
    rw [bitsToNat_succ]
    cases k using Fin.cases with
    | zero =>
      simpa using testBit_add_two_mul_zero (f 0) (bitsToNat fun j : Fin N ↦ f j.succ)
    | succ j =>
      simpa [Fin.val_succ, testBit_add_two_mul_succ] using ih (fun i : Fin N ↦ f i.succ) j

/-- Re-encoding the first $N$ binary bits of any $k < 2^N$ recovers $k$. -/
theorem bitsToNat_testBit {N : ℕ} {k : ℕ} (hk : k < 2 ^ N) :
    bitsToNat (fun i : Fin N ↦ k.testBit i.val) = k := by
  induction N generalizing k with
  | zero =>
    have hk0 : k = 0 := by simpa using hk
    subst hk0
    simp [bitsToNat_def]
  | succ N ih =>
    rw [bitsToNat_succ]
    have hdiv_lt : k / 2 < 2 ^ N := by
      rw [pow_succ'] at hk
      omega
    have hrec : (fun j : Fin N ↦ k.testBit j.succ.val) =
        fun j : Fin N ↦ (k / 2).testBit j.val := by
      funext j
      simpa [Fin.val_succ] using Nat.testBit_succ k j.val
    rw [hrec, ih hdiv_lt, Fin.val_zero, Nat.testBit_zero]
    have hmod : (if decide (k % 2 = 1) then 1 else 0) = k % 2 := by
      rcases Nat.mod_two_eq_zero_or_one k with h | h <;> simp [h]
    rw [hmod]
    omega

/-- `bitsToNat` is injective on `Fin N → Bool`. -/
theorem bitsToNat_injective {N : ℕ} : Function.Injective (bitsToNat (N := N)) := by
  intro f g hfg
  funext k
  rw [← testBit_bitsToNat f k, ← testBit_bitsToNat g k, hfg]

private def finSqEquiv (m : ℕ) : Fin m × Fin m ≃ Fin (m * m) where
  toFun p := ⟨p.1.val * m + p.2.val, by
    calc p.1.val * m + p.2.val
        < p.1.val * m + m := Nat.add_lt_add_left p.2.isLt _
      _ = (p.1.val + 1) * m := by ring
      _ ≤ m * m := Nat.mul_le_mul_right m p.1.isLt⟩
  invFun k :=
    have hm : 0 < m := by
      by_contra h
      have hm0 : m = 0 := Nat.eq_zero_of_not_pos h
      have hk := k.isLt
      simp [hm0] at hk
    (⟨k.val / m, Nat.div_lt_of_lt_mul (by simp)⟩,
      ⟨k.val % m, Nat.mod_lt _ hm⟩)
  left_inv p := by
    have hm : 0 < m := Nat.pos_of_ne_zero fun h ↦ by have := p.1.isLt; simp [h] at this
    ext
    · change (p.1.val * m + p.2.val) / m = p.1.val
      rw [mul_comm p.1.val m, Nat.mul_add_div hm, Nat.div_eq_of_lt p.2.isLt, add_zero]
    · change (p.1.val * m + p.2.val) % m = p.2.val
      rw [mul_comm p.1.val m, Nat.mul_add_mod, Nat.mod_eq_of_lt p.2.isLt]
  right_inv k := by
    ext
    change (k.val / m) * m + k.val % m = k.val
    simpa [mul_comm] using Nat.div_add_mod k.val m

/-- Canonical binary integer encoding of an $m \times m$ Boolean matrix. -/
def boolMatToNat {m : ℕ} (B : Matrix (Fin m) (Fin m) Bool) : ℕ :=
  ∑ i : Fin m, ∑ j : Fin m, if B i j then 2 ^ (i.val * m + j.val) else 0

/-- Defining formula for `boolMatToNat`. -/
theorem boolMatToNat_def {m : ℕ} (B : Matrix (Fin m) (Fin m) Bool) :
    boolMatToNat B =
      ∑ i : Fin m, ∑ j : Fin m, if B i j then 2 ^ (i.val * m + j.val) else 0 := by
  rfl

private theorem boolMatToNat_eq_bitsToNat {m : ℕ} (B : Matrix (Fin m) (Fin m) Bool) :
    boolMatToNat B =
      bitsToNat (fun k : Fin (m * m) ↦ B ((finSqEquiv m).symm k).1 ((finSqEquiv m).symm k).2) := by
  rw [boolMatToNat_def, bitsToNat_def, ← Fintype.sum_prod_type']
  refine Fintype.sum_equiv (finSqEquiv m) _ _ fun p ↦ ?_
  have hsymm : (finSqEquiv m).symm (finSqEquiv m p) = p := (finSqEquiv m).symm_apply_apply p
  rw [hsymm]
  rfl

/-- Inverse decoding of a natural number into an $m \times m$ Boolean matrix via binary bits. -/
def natToBoolMat (m n : ℕ) : Matrix (Fin m) (Fin m) Bool :=
  Matrix.of fun i j ↦ n.testBit (i.val * m + j.val)

/-- Entry evaluation of `natToBoolMat`. -/
@[simp]
theorem natToBoolMat_apply (m n : ℕ) (i j : Fin m) :
    natToBoolMat m n i j = n.testBit (i.val * m + j.val) := by
  rfl

/-- Decoding `boolMatToNat B` recovers `B` identically. -/
@[simp]
theorem natToBoolMat_boolMatToNat {m : ℕ} (B : Matrix (Fin m) (Fin m) Bool) :
    natToBoolMat m (boolMatToNat B) = B := by
  ext i j
  rw [natToBoolMat_apply, boolMatToNat_eq_bitsToNat]
  have hval : (finSqEquiv m (i, j)).val = i.val * m + j.val := rfl
  rw [← hval, testBit_bitsToNat]
  have hsymm : (finSqEquiv m).symm (finSqEquiv m (i, j)) = (i, j) :=
    (finSqEquiv m).symm_apply_apply (i, j)
  rw [hsymm]

/-- `boolMatToNat` is injective on $m \times m$ Boolean matrices. -/
theorem boolMatToNat_injective {m : ℕ} : Function.Injective (boolMatToNat (m := m)) := by
  intro B₁ B₂ h
  have := congrArg (natToBoolMat m) h
  simpa only [natToBoolMat_boolMatToNat] using this

/-- Boolean adjacency matrix of a simple graph `H` under a vertex enumeration `π : Fin m ≃ W`. -/
noncomputable def rootedAdjTable {W : Type*} {m : ℕ} (H : SimpleGraph W) (π : Fin m ≃ W) :
    Matrix (Fin m) (Fin m) Bool := by
  classical
  exact Matrix.of fun i j ↦ decide (H.Adj (π i) (π j))

/-- Entry characterization of `rootedAdjTable`. -/
theorem rootedAdjTable_apply_eq_true_iff {W : Type*} {m : ℕ} (H : SimpleGraph W)
    (π : Fin m ≃ W) (i j : Fin m) :
    rootedAdjTable H π i j = true ↔ H.Adj (π i) (π j) := by
  classical
  change decide (H.Adj (π i) (π j)) = true ↔ H.Adj (π i) (π j)
  exact decide_eq_true_iff

/-- The set of binary encodings of Boolean adjacency matrices of `(H, r)` over all rooted
enumerations sending `0` to `r`. -/
def rootedAdjCodeSet {W : Type*} [Fintype W] (H : SimpleGraph W) (r : W) : Set ℕ :=
  { n : ℕ | ∃ π : Fin (Fintype.card W) ≃ W,
      π ⟨0, Fintype.card_pos_iff.mpr ⟨r⟩⟩ = r ∧ boolMatToNat (rootedAdjTable H π) = n }

/-- Membership characterization for `rootedAdjCodeSet`. -/
theorem mem_rootedAdjCodeSet_iff {W : Type*} [Fintype W] (H : SimpleGraph W) (r : W) (n : ℕ) :
    n ∈ rootedAdjCodeSet H r ↔
      ∃ π : Fin (Fintype.card W) ≃ W,
        π ⟨0, Fintype.card_pos_iff.mpr ⟨r⟩⟩ = r ∧ boolMatToNat (rootedAdjTable H π) = n :=
  Iff.rfl

/-- Every finite rooted graph admits at least one rooted enumeration sending `0` to the root. -/
theorem exists_rooted_equiv {W : Type*} [Fintype W] (r : W) :
    ∃ π : Fin (Fintype.card W) ≃ W, π ⟨0, Fintype.card_pos_iff.mpr ⟨r⟩⟩ = r := by
  let e₀ : Fin (Fintype.card W) ≃ W := (Fintype.equivFin W).symm
  let z : Fin (Fintype.card W) := ⟨0, Fintype.card_pos_iff.mpr ⟨r⟩⟩
  refine ⟨(Equiv.swap z (e₀.symm r)).trans e₀, ?_⟩
  simp [z]

/-- `rootedAdjCodeSet H r` is always nonempty. -/
theorem rootedAdjCodeSet_nonempty {W : Type*} [Fintype W] (H : SimpleGraph W) (r : W) :
    (rootedAdjCodeSet H r).Nonempty := by
  obtain ⟨π, hπ⟩ := exists_rooted_equiv r
  exact ⟨boolMatToNat (rootedAdjTable H π), π, hπ, rfl⟩

private theorem boolMatToNat_rootedAdjTable_iso {W₁ W₂ : Type*} [Fintype W₁] [Fintype W₂]
    {H₁ : SimpleGraph W₁} {H₂ : SimpleGraph W₂} (e : H₁ ≃g H₂)
    (π : Fin (Fintype.card W₁) ≃ W₁) (hcard : Fintype.card W₁ = Fintype.card W₂) :
    boolMatToNat (rootedAdjTable H₂ ((finCongr hcard.symm).trans (π.trans e.toEquiv))) =
      boolMatToNat (rootedAdjTable H₁ π) := by
  rw [boolMatToNat_def, boolMatToNat_def]
  refine Fintype.sum_equiv (finCongr hcard.symm) _ _ fun i ↦ ?_
  refine Fintype.sum_equiv (finCongr hcard.symm) _ _ fun j ↦ ?_
  have hval_i : (finCongr hcard.symm i).val = i.val := rfl
  have hval_j : (finCongr hcard.symm j).val = j.val := rfl
  have hbool :
      rootedAdjTable H₂ ((finCongr hcard.symm).trans (π.trans e.toEquiv)) i j =
        rootedAdjTable H₁ π (finCongr hcard.symm i) (finCongr hcard.symm j) := by
    apply Bool.eq_iff_iff.mpr
    rw [rootedAdjTable_apply_eq_true_iff, rootedAdjTable_apply_eq_true_iff]
    exact e.map_rel_iff
  rw [hbool, hval_i, hval_j]
  simp only [hcard]

/-- Rooted graph isomorphisms preserve `rootedAdjCodeSet` identically. -/
theorem rootedAdjCodeSet_eq_of_rootedIso {W₁ W₂ : Type*} [Fintype W₁] [Fintype W₂]
    {H₁ : SimpleGraph W₁} {H₂ : SimpleGraph W₂} (e : H₁ ≃g H₂) {r₁ : W₁} {r₂ : W₂}
    (hr : e r₁ = r₂) :
    rootedAdjCodeSet H₁ r₁ = rootedAdjCodeSet H₂ r₂ := by
  have hcard : Fintype.card W₁ = Fintype.card W₂ := Fintype.card_congr e.toEquiv
  ext n
  simp only [mem_rootedAdjCodeSet_iff]
  constructor
  · rintro ⟨π, hπ, rfl⟩
    refine ⟨(finCongr hcard.symm).trans (π.trans e.toEquiv), ?_,
      boolMatToNat_rootedAdjTable_iso e π hcard⟩
    change e (π ⟨0, Fintype.card_pos_iff.mpr ⟨r₁⟩⟩) = r₂
    rw [hπ, hr]
  · rintro ⟨π, hπ, rfl⟩
    have hr' : e.symm r₂ = r₁ := by rw [← hr, RelIso.symm_apply_apply]
    refine ⟨(finCongr hcard).trans (π.trans e.symm.toEquiv), ?_,
      boolMatToNat_rootedAdjTable_iso e.symm π hcard.symm⟩
    change e.symm (π ⟨0, Fintype.card_pos_iff.mpr ⟨r₂⟩⟩) = r₁
    rw [hπ, hr']

/-- The canonical minimum binary code among all rooted adjacency tables of `(H, r)`. -/
noncomputable def canonicalRootedCode {W : Type*} [Fintype W]
    (H : SimpleGraph W) (r : W) : ℕ :=
  sInf (rootedAdjCodeSet H r)

/-- Defining formula for `canonicalRootedCode`. -/
theorem canonicalRootedCode_def {W : Type*} [Fintype W] (H : SimpleGraph W) (r : W) :
    canonicalRootedCode H r = sInf (rootedAdjCodeSet H r) := by
  rfl

/-- `canonicalRootedCode H r` is invariant under rooted graph isomorphisms. -/
theorem canonicalRootedCode_eq_of_rootedIso {W₁ W₂ : Type*} [Fintype W₁] [Fintype W₂]
    {H₁ : SimpleGraph W₁} {H₂ : SimpleGraph W₂} (e : H₁ ≃g H₂) {r₁ : W₁} {r₂ : W₂}
    (hr : e r₁ = r₂) :
    canonicalRootedCode H₁ r₁ = canonicalRootedCode H₂ r₂ := by
  rw [canonicalRootedCode_def, canonicalRootedCode_def, rootedAdjCodeSet_eq_of_rootedIso e hr]

/-- The canonical Boolean adjacency matrix of a finite rooted simple graph `(H, r)`, decoded from
the minimum binary code `canonicalRootedCode H r`. -/
noncomputable def canonicalRootedBoolAdj {W : Type*} [Fintype W]
    (H : SimpleGraph W) (r : W) :
    Matrix (Fin (Fintype.card W)) (Fin (Fintype.card W)) Bool :=
  natToBoolMat (Fintype.card W) (canonicalRootedCode H r)

/-- Defining formula for `canonicalRootedBoolAdj`. -/
theorem canonicalRootedBoolAdj_def {W : Type*} [Fintype W] (H : SimpleGraph W) (r : W) :
    canonicalRootedBoolAdj H r = natToBoolMat (Fintype.card W) (canonicalRootedCode H r) := by
  rfl

/-- `canonicalRootedBoolAdj H r` is realized by an explicit rooted vertex enumeration `π` sending
`0` to `r`. -/
theorem exists_rooted_equiv_canonicalRootedBoolAdj {W : Type*} [Fintype W]
    (H : SimpleGraph W) (r : W) :
    ∃ π : Fin (Fintype.card W) ≃ W,
      π ⟨0, Fintype.card_pos_iff.mpr ⟨r⟩⟩ = r ∧
      ∀ i j, canonicalRootedBoolAdj H r i j = true ↔ H.Adj (π i) (π j) := by
  have hmem : canonicalRootedCode H r ∈ rootedAdjCodeSet H r :=
    Nat.sInf_mem (rootedAdjCodeSet_nonempty H r)
  obtain ⟨π, hπ, hcode⟩ := (mem_rootedAdjCodeSet_iff H r _).mp hmem
  refine ⟨π, hπ, fun i j ↦ ?_⟩
  rw [canonicalRootedBoolAdj_def, ← hcode, natToBoolMat_boolMatToNat]
  exact rootedAdjTable_apply_eq_true_iff H π i j

/-- The canonical complex rooted adjacency matrix of a finite rooted simple graph `(H, r)`. -/
noncomputable def canonicalRootedAdjMatrix {W : Type*} [Fintype W]
    (H : SimpleGraph W) (r : W) :
    Matrix (Fin (Fintype.card W)) (Fin (Fintype.card W)) ℂ :=
  Matrix.of fun i j ↦ if canonicalRootedBoolAdj H r i j then 1 else 0

/-- Defining formula for `canonicalRootedAdjMatrix`. -/
theorem canonicalRootedAdjMatrix_def {W : Type*} [Fintype W] (H : SimpleGraph W) (r : W) :
    canonicalRootedAdjMatrix H r =
      Matrix.of fun i j ↦ if canonicalRootedBoolAdj H r i j then 1 else 0 := by
  rfl

/-- Entry evaluation of `canonicalRootedAdjMatrix`. -/
@[simp]
theorem canonicalRootedAdjMatrix_apply {W : Type*} [Fintype W]
    (H : SimpleGraph W) (r : W) (i j : Fin (Fintype.card W)) :
    canonicalRootedAdjMatrix H r i j = if canonicalRootedBoolAdj H r i j then 1 else 0 := by
  rfl

/-- `canonicalRootedAdjMatrix H r` is the adjacency matrix of `H` with respect to some rooted
vertex enumeration sending `0` to `r`. -/
theorem exists_rooted_equiv_canonicalRootedAdjMatrix {W : Type*} [Fintype W]
    (H : SimpleGraph W) [DecidableRel H.Adj] (r : W) :
    ∃ π : Fin (Fintype.card W) ≃ W,
      π ⟨0, Fintype.card_pos_iff.mpr ⟨r⟩⟩ = r ∧
      ∀ i j, canonicalRootedAdjMatrix H r i j = if H.Adj (π i) (π j) then 1 else 0 := by
  obtain ⟨π, hπ, hiff⟩ := exists_rooted_equiv_canonicalRootedBoolAdj H r
  refine ⟨π, hπ, fun i j ↦ ?_⟩
  rw [canonicalRootedAdjMatrix_apply]
  by_cases hadj : H.Adj (π i) (π j)
  · have hb : canonicalRootedBoolAdj H r i j = true := (hiff i j).mpr hadj
    simp [hb, hadj]
  · have hb : canonicalRootedBoolAdj H r i j = false :=
      Bool.eq_false_iff.mpr fun h ↦ hadj ((hiff i j).mp h)
    simp [hb, hadj]

/-- Every canonical rooted adjacency matrix is Hermitian (real symmetric). -/
theorem canonicalRootedAdjMatrix_isHermitian {W : Type*} [Fintype W]
    (H : SimpleGraph W) (r : W) :
    (canonicalRootedAdjMatrix H r).IsHermitian := by
  obtain ⟨π, _, hiff⟩ := exists_rooted_equiv_canonicalRootedBoolAdj H r
  ext i j
  rw [Matrix.conjTranspose_apply, canonicalRootedAdjMatrix_apply, canonicalRootedAdjMatrix_apply]
  have hsymm : canonicalRootedBoolAdj H r j i = canonicalRootedBoolAdj H r i j := by
    apply Bool.eq_iff_iff.mpr
    rw [hiff j i, hiff i j, H.adj_comm]
  rw [hsymm]
  cases canonicalRootedBoolAdj H r i j <;> simp

/-- Every diagonal entry of `canonicalRootedBoolAdj H r` is `false`. -/
@[simp]
theorem canonicalRootedBoolAdj_diag_zero {W : Type*} [Fintype W]
    (H : SimpleGraph W) (r : W) (i : Fin (Fintype.card W)) :
    canonicalRootedBoolAdj H r i i = false := by
  obtain ⟨π, _, hiff⟩ := exists_rooted_equiv_canonicalRootedBoolAdj H r
  exact Bool.eq_false_iff.mpr fun h ↦ H.loopless.irrefl (π i) ((hiff i i).mp h)

/-- Every diagonal entry of `canonicalRootedAdjMatrix H r` vanishes. -/
theorem canonicalRootedAdjMatrix_diag_zero {W : Type*} [Fintype W]
    (H : SimpleGraph W) (r : W) (i : Fin (Fintype.card W)) :
    canonicalRootedAdjMatrix H r i i = 0 := by
  simp

/-- Every canonical rooted adjacency matrix has trace zero. -/
@[simp]
theorem canonicalRootedAdjMatrix_trace_zero {W : Type*} [Fintype W]
    (H : SimpleGraph W) (r : W) :
    (canonicalRootedAdjMatrix H r).trace = 0 := by
  simp only [Matrix.trace, Matrix.diag, canonicalRootedAdjMatrix_diag_zero, Finset.sum_const_zero]

/-- Rooted graph isomorphisms preserve `canonicalRootedAdjMatrix` up to cardinality reindexing. -/
theorem canonicalRootedAdjMatrix_eq_of_rootedIso {W₁ W₂ : Type*} [Fintype W₁] [Fintype W₂]
    {H₁ : SimpleGraph W₁} {H₂ : SimpleGraph W₂} (e : H₁ ≃g H₂) {r₁ : W₁} {r₂ : W₂}
    (hr : e r₁ = r₂) (hcard : Fintype.card W₁ = Fintype.card W₂) :
    Matrix.reindex (finCongr hcard) (finCongr hcard) (canonicalRootedAdjMatrix H₁ r₁) =
      canonicalRootedAdjMatrix H₂ r₂ := by
  ext i j
  rw [Matrix.reindex_apply, Matrix.submatrix_apply, canonicalRootedAdjMatrix_apply,
    canonicalRootedAdjMatrix_apply, canonicalRootedBoolAdj_def, canonicalRootedBoolAdj_def,
    natToBoolMat_apply, natToBoolMat_apply]
  have hi : ((finCongr hcard).symm i).val = i.val := rfl
  have hj : ((finCongr hcard).symm j).val = j.val := rfl
  rw [hi, hj, hcard, canonicalRootedCode_eq_of_rootedIso e hr]

end CanonicalAdjacency

/-! ### Canonical Qubit Dimension, Bitstring Indexing, and Zero-Padding -/

section Padding

/-- Minimum qubit count $\lceil \log_2 m \rceil$ needed to embed an $m \times m$ matrix into a
$2^n \times 2^n$ matrix. -/
def qubitCount (m : ℕ) : ℕ :=
  Nat.clog 2 m

/-- Defining formula for `qubitCount`. -/
theorem qubitCount_def (m : ℕ) : qubitCount m = Nat.clog 2 m := by
  rfl

/-- Every natural number $m$ satisfies $m \le 2^{\lceil \log_2 m \rceil}$. -/
theorem le_two_pow_qubitCount (m : ℕ) : m ≤ 2 ^ qubitCount m := by
  rw [qubitCount_def]
  exact Nat.le_pow_clog (by norm_num : 1 < 2) m

/-- Qubit count of `0` is `0`. -/
@[simp]
theorem qubitCount_zero : qubitCount 0 = 0 := by
  rw [qubitCount_def, Nat.clog_zero_right]

/-- Qubit count of `1` is `0`. -/
@[simp]
theorem qubitCount_one : qubitCount 1 = 0 := by
  rw [qubitCount_def, Nat.clog_one_right]

/-- Qubit count of `2` is `1`. -/
@[simp]
theorem qubitCount_two : qubitCount 2 = 1 := by
  rw [qubitCount_def]
  exact Nat.clog_of_two_le (by norm_num : 1 < 2) le_rfl |>.trans (by simp)

/-- Canonical binary equivalence between $n$-qubit computational basis bitstrings `Fin n → Bool`
and `Fin (2 ^ n)`. -/
def bitstringToFin (n : ℕ) : (Fin n → Bool) ≃ Fin (2 ^ n) where
  toFun b := ⟨bitsToNat b, bitsToNat_lt b⟩
  invFun k i := k.val.testBit i.val
  left_inv b := funext fun i ↦ testBit_bitsToNat b i
  right_inv k := Fin.ext (bitsToNat_testBit k.isLt)

/-- Value formula for `bitstringToFin`. -/
theorem bitstringToFin_val (n : ℕ) (b : Fin n → Bool) :
    (bitstringToFin n b).val = ∑ i : Fin n, if b i then 2 ^ i.val else 0 := by
  rfl

/-- Inverse evaluation formula for `bitstringToFin`. -/
@[simp]
theorem bitstringToFin_symm_apply (n : ℕ) (k : Fin (2 ^ n)) (i : Fin n) :
    (bitstringToFin n).symm k i = k.val.testBit i.val := by
  rfl

/-- Zero-padding of an $m \times m$ complex matrix into a $2^n \times 2^n$ matrix indexed by
$n$-qubit computational basis bitstrings `Fin n → Bool` via `bitstringToFin n`. -/
def padMatrix {m n : ℕ} (M : Matrix (Fin m) (Fin m) ℂ) :
    Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  Matrix.of fun a b ↦
    if ha : (bitstringToFin n a).val < m then
      if hb : (bitstringToFin n b).val < m then
        M ⟨(bitstringToFin n a).val, ha⟩ ⟨(bitstringToFin n b).val, hb⟩
      else 0
    else 0

/-- Defining formula for `padMatrix`. -/
theorem padMatrix_def {m n : ℕ} (M : Matrix (Fin m) (Fin m) ℂ) :
    padMatrix (n := n) M =
      Matrix.of fun a b ↦
        if ha : (bitstringToFin n a).val < m then
          if hb : (bitstringToFin n b).val < m then
            M ⟨(bitstringToFin n a).val, ha⟩ ⟨(bitstringToFin n b).val, hb⟩
          else 0
        else 0 := by
  rfl

/-- Entry evaluation of `padMatrix` inside the embedded $m \times m$ block. -/
theorem padMatrix_apply_lt {m n : ℕ} (M : Matrix (Fin m) (Fin m) ℂ) {a b : Fin n → Bool}
    (ha : (bitstringToFin n a).val < m) (hb : (bitstringToFin n b).val < m) :
    padMatrix M a b = M ⟨(bitstringToFin n a).val, ha⟩ ⟨(bitstringToFin n b).val, hb⟩ := by
  simp [padMatrix_def, ha, hb]

/-- Entry evaluation of `padMatrix` outside the row range returns `0`. -/
theorem padMatrix_apply_ge_left {m n : ℕ} (M : Matrix (Fin m) (Fin m) ℂ) {a b : Fin n → Bool}
    (ha : m ≤ (bitstringToFin n a).val) :
    padMatrix M a b = 0 := by
  rw [padMatrix_def, Matrix.of_apply]
  have hna : ¬ (bitstringToFin n a).val < m := Nat.not_lt.mpr ha
  simp [hna]

/-- Entry evaluation of `padMatrix` outside the column range returns `0`. -/
theorem padMatrix_apply_ge_right {m n : ℕ} (M : Matrix (Fin m) (Fin m) ℂ) {a b : Fin n → Bool}
    (hb : m ≤ (bitstringToFin n b).val) :
    padMatrix M a b = 0 := by
  rw [padMatrix_def, Matrix.of_apply]
  have hnb : ¬ (bitstringToFin n b).val < m := Nat.not_lt.mpr hb
  by_cases ha : (bitstringToFin n a).val < m <;> simp [ha, hnb]

/-- Zero-padding the zero matrix yields the zero matrix. -/
@[simp]
theorem padMatrix_zero {m n : ℕ} :
    padMatrix (n := n) (0 : Matrix (Fin m) (Fin m) ℂ) = 0 := by
  ext a b
  rw [padMatrix_def, Matrix.of_apply]
  split_ifs <;> rfl

/-- Zero-padding preserves Hermiticity. -/
theorem padMatrix_isHermitian {m n : ℕ} {M : Matrix (Fin m) (Fin m) ℂ} (hM : M.IsHermitian) :
    (padMatrix (n := n) M).IsHermitian := by
  ext a b
  rw [Matrix.conjTranspose_apply]
  by_cases ha : (bitstringToFin n a).val < m
  · by_cases hb : (bitstringToFin n b).val < m
    · rw [padMatrix_apply_lt M hb ha, padMatrix_apply_lt M ha hb]
      exact congrFun (congrFun hM.eq ⟨(bitstringToFin n a).val, ha⟩)
        ⟨(bitstringToFin n b).val, hb⟩
    · rw [padMatrix_apply_ge_left M (Nat.not_lt.mp hb),
        padMatrix_apply_ge_right M (Nat.not_lt.mp hb), star_zero]
  · rw [padMatrix_apply_ge_right M (Nat.not_lt.mp ha),
      padMatrix_apply_ge_left M (Nat.not_lt.mp ha), star_zero]

/-- Zero-padding preserves the trace whenever $m \le 2^n$. -/
theorem padMatrix_trace {m n : ℕ} (hm : m ≤ 2 ^ n) (M : Matrix (Fin m) (Fin m) ℂ) :
    (padMatrix (n := n) M).trace = M.trace := by
  simp only [Matrix.trace, Matrix.diag]
  rw [Fintype.sum_equiv (bitstringToFin n) _
    (fun k : Fin (2 ^ n) ↦ if hk : k.val < m then M ⟨k.val, hk⟩ ⟨k.val, hk⟩ else 0)]
  · rw [← Finset.sum_subset (Finset.filter_subset (fun k : Fin (2 ^ n) ↦ k.val < m) Finset.univ)]
    · symm
      refine Finset.sum_bij (fun (i : Fin m) _ ↦ Fin.castLE hm i)
        (fun i _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.isLt⟩)
        (fun i₁ _ i₂ _ h ↦ Fin.ext ((Fin.mk.injEq _ _ _ _).mp h))
        (fun k hk ↦ ⟨⟨k.val, (Finset.mem_filter.mp hk).2⟩, Finset.mem_univ _, Fin.ext rfl⟩)
        (fun i _ ↦ ?_)
      simp [Fin.castLE, i.isLt]
    · intro k _ hk
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
      simp [hk]
  · intro a
    rw [padMatrix_def, Matrix.of_apply]
    split_ifs <;> rfl

/-- If all diagonal entries of `M` vanish, then `padMatrix M` has trace zero for every `n`. -/
theorem padMatrix_trace_zero_of_diag_zero {m n : ℕ} {M : Matrix (Fin m) (Fin m) ℂ}
    (hdiag : ∀ i : Fin m, M i i = 0) :
    (padMatrix (n := n) M).trace = 0 := by
  simp only [Matrix.trace, Matrix.diag]
  refine Finset.sum_eq_zero fun a _ ↦ ?_
  by_cases ha : (bitstringToFin n a).val < m
  · rw [padMatrix_apply_lt M ha ha, hdiag]
  · exact padMatrix_apply_ge_left M (Nat.not_lt.mp ha)

/-- Zero-padding absorbs cardinality casts `Matrix.reindex (finCongr h) (finCongr h)`. -/
theorem padMatrix_reindex_finCongr {m₁ m₂ n : ℕ} (h : m₁ = m₂)
    (M : Matrix (Fin m₁) (Fin m₁) ℂ) :
    padMatrix (n := n) (Matrix.reindex (finCongr h) (finCongr h) M) = padMatrix (n := n) M := by
  subst h
  ext a b
  simp [padMatrix_def]

end Padding

/-! ### Local Adjacency Matrices, Skew-Hermitian Hamiltonians, and Root Sets -/

section LocalInvariants

variable {V V₁ V₂ : Type*} {G : SimpleGraph V} {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}

/-- A graded $n$-qubit Pauli string $(n, (x, z))$ recording the qubit dimension together with the
binary symplectic label $(x, z) \in \{0, 1\}^n \times \{0, 1\}^n$. -/
abbrev PauliString := Σ n : ℕ, (Fin n → Bool) × (Fin n → Bool)

/-- Canonical qubit dimension $\lceil \log_2 |B_h^G(v)| \rceil$ associated with the $h$-hop ball
around `v`. -/
noncomputable def localQubitDim (G : SimpleGraph V) (h : ℕ) (v : V) : ℕ :=
  qubitCount (Nat.card (hopBall G h v))

/-- Defining formula for `localQubitDim`. -/
theorem localQubitDim_def (G : SimpleGraph V) (h : ℕ) (v : V) :
    localQubitDim G h v = qubitCount (Nat.card (hopBall G h v)) := by
  rfl

/-- The cardinality of the $h$-hop ball fits inside $2^{\mathrm{localQubitDim}(G, h, v)}$. -/
theorem natCard_hopBall_le_two_pow_localQubitDim (G : SimpleGraph V) (h : ℕ) (v : V) :
    Nat.card (hopBall G h v) ≤ 2 ^ localQubitDim G h v :=
  le_two_pow_qubitCount (Nat.card (hopBall G h v))

/-- The $0$-hop ball around any vertex is a singleton, so its canonical qubit dimension is `0`. -/
@[simp]
theorem localQubitDim_zero (G : SimpleGraph V) (v : V) :
    localQubitDim G 0 v = 0 := by
  rw [localQubitDim_def, hopBall_zero]
  simp

/-- Any graph isomorphism between induced hop balls preserves `localQubitDim`. -/
theorem localQubitDim_eq_of_iso {h₁ h₂ : ℕ} {v₁ : V₁} {v₂ : V₂}
    (e : G₁.induce (hopBall G₁ h₁ v₁) ≃g G₂.induce (hopBall G₂ h₂ v₂)) :
    localQubitDim G₁ h₁ v₁ = localQubitDim G₂ h₂ v₂ := by
  rw [localQubitDim_def, localQubitDim_def, Nat.card_congr e.toEquiv]

/-- The $n$-qubit zero-padded canonical local adjacency matrix $A_h^G(v)$ of the induced subgraph
on `hopBall G h v`. -/
noncomputable def localAdjMatrixAt (G : SimpleGraph V) (h : ℕ) (v : V)
    (hf : (hopBall G h v).Finite) (n : ℕ) :
    Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  let _ : Fintype (hopBall G h v) := hf.fintype
  padMatrix (n := n) (canonicalRootedAdjMatrix (G.induce (hopBall G h v))
    ⟨v, mem_hopBall_self G h v⟩)

/-- Defining formula for `localAdjMatrixAt`. -/
theorem localAdjMatrixAt_def (G : SimpleGraph V) (h : ℕ) (v : V)
    (hf : (hopBall G h v).Finite) (n : ℕ) :
    localAdjMatrixAt G h v hf n =
      let _ : Fintype (hopBall G h v) := hf.fintype
      padMatrix (n := n) (canonicalRootedAdjMatrix (G.induce (hopBall G h v))
        ⟨v, mem_hopBall_self G h v⟩) := by
  rfl

/-- `localAdjMatrixAt` agrees with `padMatrix (canonicalRootedAdjMatrix ...)` for any `Fintype`
instance on `hopBall G h v`. -/
theorem localAdjMatrixAt_eq_padMatrix (G : SimpleGraph V) (h : ℕ) (v : V)
    (hf : (hopBall G h v).Finite) [inst : Fintype (hopBall G h v)] (n : ℕ) :
    localAdjMatrixAt G h v hf n =
      padMatrix (n := n) (canonicalRootedAdjMatrix (G.induce (hopBall G h v))
        ⟨v, mem_hopBall_self G h v⟩) := by
  rw [localAdjMatrixAt_def, Subsingleton.elim hf.fintype inst]

/-- Every zero-padded local adjacency matrix is Hermitian. -/
theorem localAdjMatrixAt_isHermitian (G : SimpleGraph V) (h : ℕ) (v : V)
    (hf : (hopBall G h v).Finite) (n : ℕ) :
    (localAdjMatrixAt G h v hf n).IsHermitian := by
  let _ : Fintype (hopBall G h v) := hf.fintype
  rw [localAdjMatrixAt_eq_padMatrix]
  exact padMatrix_isHermitian (canonicalRootedAdjMatrix_isHermitian _ _)

/-- Every zero-padded local adjacency matrix has trace zero. -/
@[simp]
theorem localAdjMatrixAt_trace_zero (G : SimpleGraph V) (h : ℕ) (v : V)
    (hf : (hopBall G h v).Finite) (n : ℕ) :
    (localAdjMatrixAt G h v hf n).trace = 0 := by
  let _ : Fintype (hopBall G h v) := hf.fintype
  rw [localAdjMatrixAt_eq_padMatrix]
  exact padMatrix_trace_zero_of_diag_zero (canonicalRootedAdjMatrix_diag_zero _ _)

/-- The $0$-hop local adjacency matrix around any vertex is identically zero. -/
@[simp]
theorem localAdjMatrixAt_zero (G : SimpleGraph V) (v : V)
    (hf : (hopBall G 0 v).Finite) (n : ℕ) :
    localAdjMatrixAt G 0 v hf n = 0 := by
  let _ : Fintype (hopBall G 0 v) := hf.fintype
  rw [localAdjMatrixAt_eq_padMatrix]
  have hzero : canonicalRootedAdjMatrix (G.induce (hopBall G 0 v))
      ⟨v, mem_hopBall_self G 0 v⟩ = 0 := by
    obtain ⟨π, _, hiff⟩ := exists_rooted_equiv_canonicalRootedBoolAdj
      (G.induce (hopBall G 0 v)) ⟨v, mem_hopBall_self G 0 v⟩
    ext i j
    have heq : π i = π j := by
      have hi : (π i).1 = v := by simpa [hopBall_zero] using (π i).2
      have hj : (π j).1 = v := by simpa [hopBall_zero] using (π j).2
      exact Subtype.ext (hi.trans hj.symm)
    have hb : canonicalRootedBoolAdj (G.induce (hopBall G 0 v))
        ⟨v, mem_hopBall_self G 0 v⟩ i j = false := by
      apply Bool.eq_false_iff.mpr
      intro ht
      have hadj := (hiff i j).mp ht
      rw [heq] at hadj
      exact (G.induce (hopBall G 0 v)).loopless.irrefl (π j) hadj
    simp [hb]
  rw [hzero, padMatrix_zero]

/-- Rooted graph isomorphisms between induced hop balls yield identical zero-padded local
adjacency matrices. -/
theorem localAdjMatrixAt_eq_of_rootedIso {h₁ h₂ : ℕ} {v₁ : V₁} {v₂ : V₂}
    {hf₁ : (hopBall G₁ h₁ v₁).Finite} {hf₂ : (hopBall G₂ h₂ v₂).Finite}
    (e : G₁.induce (hopBall G₁ h₁ v₁) ≃g G₂.induce (hopBall G₂ h₂ v₂))
    (hr : e ⟨v₁, mem_hopBall_self G₁ h₁ v₁⟩ = ⟨v₂, mem_hopBall_self G₂ h₂ v₂⟩) (n : ℕ) :
    localAdjMatrixAt G₁ h₁ v₁ hf₁ n = localAdjMatrixAt G₂ h₂ v₂ hf₂ n := by
  let _ : Fintype (hopBall G₁ h₁ v₁) := hf₁.fintype
  let _ : Fintype (hopBall G₂ h₂ v₂) := hf₂.fintype
  have hcard : Fintype.card (hopBall G₁ h₁ v₁) = Fintype.card (hopBall G₂ h₂ v₂) :=
    Fintype.card_congr e.toEquiv
  rw [localAdjMatrixAt_eq_padMatrix, localAdjMatrixAt_eq_padMatrix,
    ← canonicalRootedAdjMatrix_eq_of_rootedIso e hr hcard, padMatrix_reindex_finCongr]

/-- Global graph isomorphisms preserve zero-padded local adjacency matrices around corresponding
vertices. -/
theorem localAdjMatrixAt_eq_of_iso (φ : G₁ ≃g G₂) (h : ℕ) (v : V₁)
    (hf₁ : (hopBall G₁ h v).Finite) (hf₂ : (hopBall G₂ h (φ v)).Finite) (n : ℕ) :
    localAdjMatrixAt G₁ h v hf₁ n = localAdjMatrixAt G₂ h (φ v) hf₂ n :=
  localAdjMatrixAt_eq_of_rootedIso (isoInduceHopBall φ h v) (isoInduceHopBall_root φ h v) n

/-- The skew-Hermitian $n$-qubit local Hamiltonian $H_h^G(v) = -i A_h^G(v)$. -/
noncomputable def localHamiltonianAt (G : SimpleGraph V) (h : ℕ) (v : V)
    (hf : (hopBall G h v).Finite) (n : ℕ) :
    Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  (-Complex.I) • localAdjMatrixAt G h v hf n

/-- Defining formula for `localHamiltonianAt`. -/
theorem localHamiltonianAt_def (G : SimpleGraph V) (h : ℕ) (v : V)
    (hf : (hopBall G h v).Finite) (n : ℕ) :
    localHamiltonianAt G h v hf n = (-Complex.I) • localAdjMatrixAt G h v hf n := by
  rfl

/-- The $0$-hop local Hamiltonian around any vertex is identically zero. -/
@[simp]
theorem localHamiltonianAt_zero (G : SimpleGraph V) (v : V)
    (hf : (hopBall G 0 v).Finite) (n : ℕ) :
    localHamiltonianAt G 0 v hf n = 0 := by
  rw [localHamiltonianAt_def, localAdjMatrixAt_zero, smul_zero]

/-- Every local Hamiltonian lies in the unitary Lie algebra $\mathfrak{u}(2^n)$. -/
theorem localHamiltonianAt_mem_u (G : SimpleGraph V) (h : ℕ) (v : V)
    (hf : (hopBall G h v).Finite) (n : ℕ) :
    localHamiltonianAt G h v hf n ∈ LieAlgebra.Unitary.u (Fin n → Bool) := by
  rw [LieAlgebra.Unitary.mem_u, localHamiltonianAt_def, Matrix.conjTranspose_smul,
    (localAdjMatrixAt_isHermitian G h v hf n).eq, Complex.star_def, map_neg, Complex.conj_I,
    neg_neg, neg_smul, neg_neg]

/-- Every local Hamiltonian has trace zero. -/
@[simp]
theorem localHamiltonianAt_trace_zero (G : SimpleGraph V) (h : ℕ) (v : V)
    (hf : (hopBall G h v).Finite) (n : ℕ) :
    (localHamiltonianAt G h v hf n).trace = 0 := by
  rw [localHamiltonianAt_def, Matrix.trace_smul, localAdjMatrixAt_trace_zero, smul_zero]

/-- Every local Hamiltonian lies in the special unitary Lie algebra $\mathfrak{su}(2^n)$. -/
theorem localHamiltonianAt_mem_su (G : SimpleGraph V) (h : ℕ) (v : V)
    (hf : (hopBall G h v).Finite) (n : ℕ) :
    localHamiltonianAt G h v hf n ∈ LieAlgebra.Unitary.su (Fin n → Bool) :=
  LieAlgebra.Unitary.mem_su_iff_mem_u_and_trace_eq_zero.mpr
    ⟨localHamiltonianAt_mem_u G h v hf n, localHamiltonianAt_trace_zero G h v hf n⟩

/-- Multi-qubit Pauli expansion of the local Hamiltonian `localHamiltonianAt`. -/
theorem localHamiltonianAt_eq_sum_pauli (G : SimpleGraph V) (h : ℕ) (v : V)
    (hf : (hopBall G h v).Finite) (n : ℕ) :
    localHamiltonianAt G h v hf n =
      ∑ p : (Fin n → Bool) × (Fin n → Bool),
        QuantumInformation.pauliNCoeff (localHamiltonianAt G h v hf n) p.1 p.2 •
          QuantumInformation.pauliNMat 0 p.1 p.2 :=
  QuantumInformation.eq_sum_pauliNCoeff (localHamiltonianAt G h v hf n)

/-- Every Pauli coefficient of `localHamiltonianAt` is purely imaginary. -/
theorem localHamiltonianAt_pauliNCoeff_re_eq_zero (G : SimpleGraph V) (h : ℕ) (v : V)
    (hf : (hopBall G h v).Finite) (n : ℕ) (x z : Fin n → Bool) :
    (QuantumInformation.pauliNCoeff (localHamiltonianAt G h v hf n) x z).re = 0 :=
  QuantumInformation.pauliNCoeff_re_eq_zero_of_mem_u (localHamiltonianAt_mem_u G h v hf n) x z

/-- The identity Pauli coefficient of `localHamiltonianAt` vanishes because its trace is zero. -/
@[simp]
theorem localHamiltonianAt_pauliNCoeff_id (G : SimpleGraph V) (h : ℕ) (v : V)
    (hf : (hopBall G h v).Finite) (n : ℕ) :
    QuantumInformation.pauliNCoeff (localHamiltonianAt G h v hf n)
      (fun _ ↦ false) (fun _ ↦ false) = 0 := by
  rw [QuantumInformation.pauliNCoeff_def, QuantumInformation.pauliNMat_zero_false_false,
    QuantumInformation.normalizedHSInner_def, Matrix.conjTranspose_one, Matrix.one_mul,
    localHamiltonianAt_trace_zero, mul_zero]

/-- Rooted graph isomorphisms between induced hop balls yield identical local Hamiltonians. -/
theorem localHamiltonianAt_eq_of_rootedIso {h₁ h₂ : ℕ} {v₁ : V₁} {v₂ : V₂}
    {hf₁ : (hopBall G₁ h₁ v₁).Finite} {hf₂ : (hopBall G₂ h₂ v₂).Finite}
    (e : G₁.induce (hopBall G₁ h₁ v₁) ≃g G₂.induce (hopBall G₂ h₂ v₂))
    (hr : e ⟨v₁, mem_hopBall_self G₁ h₁ v₁⟩ = ⟨v₂, mem_hopBall_self G₂ h₂ v₂⟩) (n : ℕ) :
    localHamiltonianAt G₁ h₁ v₁ hf₁ n = localHamiltonianAt G₂ h₂ v₂ hf₂ n := by
  rw [localHamiltonianAt_def, localHamiltonianAt_def, localAdjMatrixAt_eq_of_rootedIso e hr n]

/-- Global graph isomorphisms preserve local Hamiltonians around corresponding vertices. -/
theorem localHamiltonianAt_eq_of_iso (φ : G₁ ≃g G₂) (h : ℕ) (v : V₁)
    (hf₁ : (hopBall G₁ h v).Finite) (hf₂ : (hopBall G₂ h (φ v)).Finite) (n : ℕ) :
    localHamiltonianAt G₁ h v hf₁ n = localHamiltonianAt G₂ h (φ v) hf₂ n :=
  localHamiltonianAt_eq_of_rootedIso (isoInduceHopBall φ h v) (isoInduceHopBall_root φ h v) n

/-- The fixed-dimension $n$-qubit local root set $R_h^G(v)$: the Pauli support of the local
Hamiltonian `localHamiltonianAt G h v hf n`. -/
noncomputable def localRootSetAt (G : SimpleGraph V) (h : ℕ) (v : V)
    (hf : (hopBall G h v).Finite) (n : ℕ) :
    Finset ((Fin n → Bool) × (Fin n → Bool)) :=
  QuantumInformation.pauliNSupport (localHamiltonianAt G h v hf n)

/-- Defining formula for `localRootSetAt`. -/
theorem localRootSetAt_def (G : SimpleGraph V) (h : ℕ) (v : V)
    (hf : (hopBall G h v).Finite) (n : ℕ) :
    localRootSetAt G h v hf n = QuantumInformation.pauliNSupport (localHamiltonianAt G h v hf n) :=
  by rfl

/-- Membership characterization for `localRootSetAt`. -/
@[simp]
theorem mem_localRootSetAt_iff (G : SimpleGraph V) (h : ℕ) (v : V)
    (hf : (hopBall G h v).Finite) (n : ℕ) (p : (Fin n → Bool) × (Fin n → Bool)) :
    p ∈ localRootSetAt G h v hf n ↔
      QuantumInformation.pauliNCoeff (localHamiltonianAt G h v hf n) p.1 p.2 ≠ 0 :=
  QuantumInformation.mem_pauliNSupport_iff

/-- Scaling by `-i` preserves the Pauli support, so `localRootSetAt` equals the Pauli support of
`localAdjMatrixAt`. -/
theorem localRootSetAt_eq_pauliNSupport_adj (G : SimpleGraph V) (h : ℕ) (v : V)
    (hf : (hopBall G h v).Finite) (n : ℕ) :
    localRootSetAt G h v hf n = QuantumInformation.pauliNSupport (localAdjMatrixAt G h v hf n) :=
  QuantumInformation.pauliNSupport_smul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) _

/-- Pauli expansion of `localHamiltonianAt` restricted to its root set `localRootSetAt`. -/
theorem localHamiltonianAt_eq_sum_localRootSetAt (G : SimpleGraph V) (h : ℕ) (v : V)
    (hf : (hopBall G h v).Finite) (n : ℕ) :
    localHamiltonianAt G h v hf n =
      ∑ p ∈ localRootSetAt G h v hf n,
        QuantumInformation.pauliNCoeff (localHamiltonianAt G h v hf n) p.1 p.2 •
          QuantumInformation.pauliNMat 0 p.1 p.2 :=
  QuantumInformation.eq_sum_pauliNSupport (localHamiltonianAt G h v hf n)

/-- The $0$-hop fixed-dimension local root set is empty. -/
@[simp]
theorem localRootSetAt_zero (G : SimpleGraph V) (v : V)
    (hf : (hopBall G 0 v).Finite) (n : ℕ) :
    localRootSetAt G 0 v hf n = ∅ := by
  rw [localRootSetAt_def, localHamiltonianAt_zero, QuantumInformation.pauliNSupport_zero]

/-- The identity Pauli string never belongs to `localRootSetAt`. -/
theorem id_notMem_localRootSetAt (G : SimpleGraph V) (h : ℕ) (v : V)
    (hf : (hopBall G h v).Finite) (n : ℕ) :
    ((fun _ ↦ false), (fun _ ↦ false)) ∉ localRootSetAt G h v hf n := by
  rw [mem_localRootSetAt_iff, not_not]
  exact localHamiltonianAt_pauliNCoeff_id G h v hf n

/-- Rooted graph isomorphisms between induced hop balls yield identical fixed-dimension local
root sets. -/
theorem localRootSetAt_eq_of_rootedIso {h₁ h₂ : ℕ} {v₁ : V₁} {v₂ : V₂}
    {hf₁ : (hopBall G₁ h₁ v₁).Finite} {hf₂ : (hopBall G₂ h₂ v₂).Finite}
    (e : G₁.induce (hopBall G₁ h₁ v₁) ≃g G₂.induce (hopBall G₂ h₂ v₂))
    (hr : e ⟨v₁, mem_hopBall_self G₁ h₁ v₁⟩ = ⟨v₂, mem_hopBall_self G₂ h₂ v₂⟩) (n : ℕ) :
    localRootSetAt G₁ h₁ v₁ hf₁ n = localRootSetAt G₂ h₂ v₂ hf₂ n := by
  rw [localRootSetAt_def, localRootSetAt_def, localHamiltonianAt_eq_of_rootedIso e hr n]

/-- Global graph isomorphisms preserve fixed-dimension local root sets around corresponding
vertices. -/
theorem localRootSetAt_eq_of_iso (φ : G₁ ≃g G₂) (h : ℕ) (v : V₁)
    (hf₁ : (hopBall G₁ h v).Finite) (hf₂ : (hopBall G₂ h (φ v)).Finite) (n : ℕ) :
    localRootSetAt G₁ h v hf₁ n = localRootSetAt G₂ h (φ v) hf₂ n :=
  localRootSetAt_eq_of_rootedIso (isoInduceHopBall φ h v) (isoInduceHopBall_root φ h v) n

/-- The canonical-dimension zero-padded local adjacency matrix embedded into
$2^{\lceil \log_2 |B_h^G(v)| \rceil}$ dimensions. -/
noncomputable def localAdjMatrix (G : SimpleGraph V) (h : ℕ) (v : V)
    (hf : (hopBall G h v).Finite) :
    Matrix (Fin (localQubitDim G h v) → Bool) (Fin (localQubitDim G h v) → Bool) ℂ :=
  localAdjMatrixAt G h v hf (localQubitDim G h v)

/-- Defining formula for `localAdjMatrix`. -/
theorem localAdjMatrix_def (G : SimpleGraph V) (h : ℕ) (v : V)
    (hf : (hopBall G h v).Finite) :
    localAdjMatrix G h v hf = localAdjMatrixAt G h v hf (localQubitDim G h v) := by
  rfl

/-- The canonical-dimension skew-Hermitian local Hamiltonian $H_h^G(v) = -i A_h^G(v)$ embedded
into $2^{\lceil \log_2 |B_h^G(v)| \rceil}$ dimensions. -/
noncomputable def localHamiltonian (G : SimpleGraph V) (h : ℕ) (v : V)
    (hf : (hopBall G h v).Finite) :
    Matrix (Fin (localQubitDim G h v) → Bool) (Fin (localQubitDim G h v) → Bool) ℂ :=
  localHamiltonianAt G h v hf (localQubitDim G h v)

/-- Defining formula for `localHamiltonian`. -/
theorem localHamiltonian_def (G : SimpleGraph V) (h : ℕ) (v : V)
    (hf : (hopBall G h v).Finite) :
    localHamiltonian G h v hf = localHamiltonianAt G h v hf (localQubitDim G h v) := by
  rfl

/-- `localHamiltonian G h v hf` lies in `LieAlgebra.Unitary.u`. -/
theorem localHamiltonian_mem_u (G : SimpleGraph V) (h : ℕ) (v : V)
    (hf : (hopBall G h v).Finite) :
    localHamiltonian G h v hf ∈ LieAlgebra.Unitary.u (Fin (localQubitDim G h v) → Bool) :=
  localHamiltonianAt_mem_u G h v hf (localQubitDim G h v)

/-- `localHamiltonian G h v hf` lies in `LieAlgebra.Unitary.su`. -/
theorem localHamiltonian_mem_su (G : SimpleGraph V) (h : ℕ) (v : V)
    (hf : (hopBall G h v).Finite) :
    localHamiltonian G h v hf ∈ LieAlgebra.Unitary.su (Fin (localQubitDim G h v) → Bool) :=
  localHamiltonianAt_mem_su G h v hf (localQubitDim G h v)

/-- Multi-qubit Pauli expansion of the canonical-dimension local Hamiltonian. -/
theorem localHamiltonian_eq_sum_pauli (G : SimpleGraph V) (h : ℕ) (v : V)
    (hf : (hopBall G h v).Finite) :
    localHamiltonian G h v hf =
      ∑ p : (Fin (localQubitDim G h v) → Bool) × (Fin (localQubitDim G h v) → Bool),
        QuantumInformation.pauliNCoeff (localHamiltonian G h v hf) p.1 p.2 •
          QuantumInformation.pauliNMat 0 p.1 p.2 :=
  localHamiltonianAt_eq_sum_pauli G h v hf (localQubitDim G h v)

/-- The canonical-dimension local root set $R_h^G(v)$ as a finite set of graded Pauli strings at
qubit dimension $\lceil \log_2 |B_h^G(v)| \rceil$. -/
noncomputable def localRootSet (G : SimpleGraph V) (h : ℕ) (v : V)
    (hf : (hopBall G h v).Finite) : Finset PauliString :=
  (localRootSetAt G h v hf (localQubitDim G h v)).map
    ⟨fun p ↦ ⟨localQubitDim G h v, p⟩, fun _ _ hEq ↦ by simpa using hEq⟩

/-- Defining formula for `localRootSet`. -/
theorem localRootSet_def (G : SimpleGraph V) (h : ℕ) (v : V) (hf : (hopBall G h v).Finite) :
    localRootSet G h v hf =
      (localRootSetAt G h v hf (localQubitDim G h v)).map
        ⟨fun p ↦ ⟨localQubitDim G h v, p⟩, fun _ _ hEq ↦ by simpa using hEq⟩ := by
  rfl

/-- Membership characterization for `localRootSet`. -/
theorem mem_localRootSet_iff (G : SimpleGraph V) (h : ℕ) (v : V) (hf : (hopBall G h v).Finite)
    (s : PauliString) :
    s ∈ localRootSet G h v hf ↔
      ∃ p ∈ localRootSetAt G h v hf (localQubitDim G h v),
        (⟨localQubitDim G h v, p⟩ : PauliString) = s := by
  rw [localRootSet_def, Finset.mem_map]
  rfl

/-- Membership of a graded Pauli string at the canonical dimension `localQubitDim G h v` in
`localRootSet`. -/
@[simp]
theorem mk_mem_localRootSet_iff (G : SimpleGraph V) (h : ℕ) (v : V)
    (hf : (hopBall G h v).Finite)
    (p : (Fin (localQubitDim G h v) → Bool) × (Fin (localQubitDim G h v) → Bool)) :
    (⟨localQubitDim G h v, p⟩ : PauliString) ∈ localRootSet G h v hf ↔
      p ∈ localRootSetAt G h v hf (localQubitDim G h v) := by
  rw [mem_localRootSet_iff]
  constructor
  · rintro ⟨q, hq, hEq⟩
    have hpq : q = p := by simpa using hEq
    rwa [← hpq]
  · intro hp
    exact ⟨p, hp, rfl⟩

/-- The $0$-hop local root set around any vertex is empty. -/
@[simp]
theorem localRootSet_zero (G : SimpleGraph V) (v : V) (hf : (hopBall G 0 v).Finite) :
    localRootSet G 0 v hf = ∅ := by
  rw [localRootSet_def, localRootSetAt_zero, Finset.map_empty]

/-- Cardinality of `localRootSet` equals cardinality of `localRootSetAt` at `localQubitDim`. -/
theorem card_localRootSet (G : SimpleGraph V) (h : ℕ) (v : V) (hf : (hopBall G h v).Finite) :
    (localRootSet G h v hf).card = (localRootSetAt G h v hf (localQubitDim G h v)).card := by
  rw [localRootSet_def, Finset.card_map]

/-- Rooted graph isomorphisms between induced hop balls yield identical local root sets. -/
theorem localRootSet_eq_of_rootedIso {h₁ h₂ : ℕ} {v₁ : V₁} {v₂ : V₂}
    {hf₁ : (hopBall G₁ h₁ v₁).Finite} {hf₂ : (hopBall G₂ h₂ v₂).Finite}
    (e : G₁.induce (hopBall G₁ h₁ v₁) ≃g G₂.induce (hopBall G₂ h₂ v₂))
    (hr : e ⟨v₁, mem_hopBall_self G₁ h₁ v₁⟩ = ⟨v₂, mem_hopBall_self G₂ h₂ v₂⟩) :
    localRootSet G₁ h₁ v₁ hf₁ = localRootSet G₂ h₂ v₂ hf₂ := by
  have hdim : localQubitDim G₁ h₁ v₁ = localQubitDim G₂ h₂ v₂ :=
    localQubitDim_eq_of_iso e
  have hbase :
      localRootSetAt G₁ h₁ v₁ hf₁ (localQubitDim G₁ h₁ v₁) =
        localRootSetAt G₂ h₂ v₂ hf₂ (localQubitDim G₁ h₁ v₁) :=
    localRootSetAt_eq_of_rootedIso e hr (localQubitDim G₁ h₁ v₁)
  ext s
  simp only [mem_localRootSet_iff]
  revert hdim hbase
  generalize localQubitDim G₁ h₁ v₁ = n₁
  generalize localQubitDim G₂ h₂ v₂ = n₂
  rintro rfl hbase
  rw [hbase]

/-- Global graph isomorphisms preserve local root sets around corresponding vertices. -/
theorem localRootSet_eq_of_iso (φ : G₁ ≃g G₂) (h : ℕ) (v : V₁)
    (hf₁ : (hopBall G₁ h v).Finite) (hf₂ : (hopBall G₂ h (φ v)).Finite) :
    localRootSet G₁ h v hf₁ = localRootSet G₂ h (φ v) hf₂ :=
  localRootSet_eq_of_rootedIso (isoInduceHopBall φ h v) (isoInduceHopBall_root φ h v)

/-- The global root set $R_h^G = \bigcup_{v \in V} R_h^G(v)$ collecting all local Pauli roots
across all vertices of `G`. -/
noncomputable def globalRootSet (G : SimpleGraph V) (h : ℕ)
    (hf : ∀ v : V, (hopBall G h v).Finite) : Set PauliString :=
  ⋃ v : V, (localRootSet G h v (hf v) : Set PauliString)

/-- Defining formula for `globalRootSet`. -/
theorem globalRootSet_def (G : SimpleGraph V) (h : ℕ)
    (hf : ∀ v : V, (hopBall G h v).Finite) :
    globalRootSet G h hf = ⋃ v : V, (localRootSet G h v (hf v) : Set PauliString) := by
  rfl

/-- Membership characterization for `globalRootSet`. -/
@[simp]
theorem mem_globalRootSet_iff (G : SimpleGraph V) (h : ℕ)
    (hf : ∀ v : V, (hopBall G h v).Finite) (s : PauliString) :
    s ∈ globalRootSet G h hf ↔ ∃ v : V, s ∈ localRootSet G h v (hf v) := by
  simp [globalRootSet_def]

/-- The $0$-hop global root set of any graph is empty. -/
@[simp]
theorem globalRootSet_zero (G : SimpleGraph V) (hf : ∀ v : V, (hopBall G 0 v).Finite) :
    globalRootSet G 0 hf = ∅ := by
  ext s
  simp

/-- Finiteness of hop balls transfers across graph isomorphisms. -/
theorem finite_hopBall_of_iso (φ : G₁ ≃g G₂) (h : ℕ) (v : V₁)
    (hf : (hopBall G₁ h v).Finite) : (hopBall G₂ h (φ v)).Finite := by
  rw [← iso_image_hopBall φ h v]
  exact hf.image φ

end LocalInvariants

/-! ### Translation Invariance and Unit-Cell Reduction in Space Graphs -/

section SpaceGraphTranslationInvariance

variable {d : ℕ} {Λ : Submodule ℤ (EuclideanSpace ℝ (Fin d))}
variable {V Y : Set (EuclideanSpace ℝ (Fin d))} {G : SimpleGraph V}

/-- Lattice translations preserve the canonical qubit dimension of $h$-hop balls. -/
theorem localQubitDim_translateVertex (hG : IsSpaceGraph Λ G) (lam : Λ) (h : ℕ) (v : V) :
    localQubitDim G h v = localQubitDim G h (hG.translateVertex lam v) :=
  localQubitDim_eq_of_iso (translateInduceHopBall hG lam h v)

/-- Lattice translations preserve zero-padded local adjacency matrices. -/
theorem localAdjMatrixAt_translateVertex (hG : IsSpaceGraph Λ G) (lam : Λ) (h : ℕ) (v : V)
    (hf : (hopBall G h v).Finite) (hf' : (hopBall G h (hG.translateVertex lam v)).Finite)
    (n : ℕ) :
    localAdjMatrixAt G h v hf n = localAdjMatrixAt G h (hG.translateVertex lam v) hf' n :=
  localAdjMatrixAt_eq_of_rootedIso (translateInduceHopBall hG lam h v)
    (translateInduceHopBall_root hG lam h v) n

/-- Lattice translations preserve local Hamiltonians. -/
theorem localHamiltonianAt_translateVertex (hG : IsSpaceGraph Λ G) (lam : Λ) (h : ℕ) (v : V)
    (hf : (hopBall G h v).Finite) (hf' : (hopBall G h (hG.translateVertex lam v)).Finite)
    (n : ℕ) :
    localHamiltonianAt G h v hf n = localHamiltonianAt G h (hG.translateVertex lam v) hf' n :=
  localHamiltonianAt_eq_of_rootedIso (translateInduceHopBall hG lam h v)
    (translateInduceHopBall_root hG lam h v) n

/-- Fixed-dimension local root sets of a space graph are invariant under lattice translations. -/
theorem localRootSetAt_translateVertex (hG : IsSpaceGraph Λ G) (lam : Λ) (h : ℕ) (v : V)
    (hf : (hopBall G h v).Finite) (hf' : (hopBall G h (hG.translateVertex lam v)).Finite)
    (n : ℕ) :
    localRootSetAt G h v hf n = localRootSetAt G h (hG.translateVertex lam v) hf' n :=
  localRootSetAt_eq_of_rootedIso (translateInduceHopBall hG lam h v)
    (translateInduceHopBall_root hG lam h v) n

/-- Canonical-dimension local root sets of a space graph are invariant under lattice
translations: $R_h^G(v) = R_h^G(v + \lambda)$ for all $\lambda \in \Lambda$, $h \in \mathbb{N}$,
and $v \in V$. -/
theorem localRootSet_translateVertex (hG : IsSpaceGraph Λ G) (lam : Λ) (h : ℕ) (v : V)
    (hf : (hopBall G h v).Finite) (hf' : (hopBall G h (hG.translateVertex lam v)).Finite) :
    localRootSet G h v hf = localRootSet G h (hG.translateVertex lam v) hf' :=
  localRootSet_eq_of_rootedIso (translateInduceHopBall hG lam h v)
    (translateInduceHopBall_root hG lam h v)

/-- In a space graph, the global root set reduces to the finite union of local root sets over any
unit cell. -/
theorem globalRootSet_eq_biUnion_unitCell (hG : IsSpaceGraph Λ G)
    (hY : IsFundamentalDomain Λ Y) (h : ℕ) (hf : ∀ v : V, (hopBall G h v).Finite) :
    globalRootSet G h hf =
      ⋃ v ∈ unitCell V Y, (localRootSet G h v (hf v) : Set PauliString) := by
  ext s
  simp only [mem_globalRootSet_iff, Set.mem_iUnion, Finset.mem_coe, exists_prop]
  constructor
  · rintro ⟨v, hv⟩
    obtain ⟨⟨⟨u, hu⟩, lam⟩, hvu, _⟩ := hG.existsUnique_unitCell_translate hY v
    refine ⟨u, hu, ?_⟩
    have hEq := localRootSet_translateVertex hG lam h u (hf u) (hf (hG.translateVertex lam u))
    rw [hEq]
    subst hvu
    exact hv
  · rintro ⟨u, _, hu⟩
    exact ⟨u, hu⟩

/-- The global root set of any space graph with finite $h$-hop balls is finite. -/
theorem finite_globalRootSet_of_spaceGraph (hG : IsSpaceGraph Λ G) (h : ℕ)
    (hf : ∀ v : V, (hopBall G h v).Finite) :
    (globalRootSet G h hf).Finite := by
  obtain ⟨Y, hY⟩ := hG.isLattice.exists_fundamentalDomain
  rw [globalRootSet_eq_biUnion_unitCell hG hY h hf]
  exact (hG.finite_unitCell hY).biUnion fun u _ ↦ (localRootSet G h u (hf u)).finite_toSet

end SpaceGraphTranslationInvariance

/-! ### Invariance of Global Root Sets under Isomorphism and Space-Graph Equivalence -/

section GlobalInvariance

variable {V₁ V₂ : Type*} {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}

/-- Global root sets are invariant under arbitrary graph isomorphisms. -/
theorem globalRootSet_eq_of_iso (φ : G₁ ≃g G₂) (h : ℕ)
    (hf₁ : ∀ v : V₁, (hopBall G₁ h v).Finite) (hf₂ : ∀ w : V₂, (hopBall G₂ h w).Finite) :
    globalRootSet G₁ h hf₁ = globalRootSet G₂ h hf₂ := by
  ext s
  simp only [mem_globalRootSet_iff]
  constructor
  · rintro ⟨v, hv⟩
    exact ⟨φ v, localRootSet_eq_of_iso φ h v (hf₁ v) (hf₂ (φ v)) ▸ hv⟩
  · rintro ⟨w, hw⟩
    exact ⟨φ.symm w, localRootSet_eq_of_iso φ.symm h w (hf₂ w) (hf₁ (φ.symm w)) ▸ hw⟩

variable {d₁ d₂ : ℕ}
variable {Λ₁ : Submodule ℤ (EuclideanSpace ℝ (Fin d₁))}
variable {Λ₂ : Submodule ℤ (EuclideanSpace ℝ (Fin d₂))}
variable {U₁ : Set (EuclideanSpace ℝ (Fin d₁))}
variable {U₂ : Set (EuclideanSpace ℝ (Fin d₂))}
variable {H₁ : SimpleGraph U₁} {H₂ : SimpleGraph U₂}
variable {hG₁ : IsSpaceGraph Λ₁ H₁} {hG₂ : IsSpaceGraph Λ₂ H₂}

/-- Space-graph equivalent periodic graphs have identical global root sets at every hop radius
$h \in \mathbb{N}$. -/
theorem globalRootSet_eq_of_spaceGraphEquiv (e : SpaceGraphEquiv hG₁ hG₂) (h : ℕ)
    (hf₁ : ∀ v : U₁, (hopBall H₁ h v).Finite) (hf₂ : ∀ w : U₂, (hopBall H₂ h w).Finite) :
    globalRootSet H₁ h hf₁ = globalRootSet H₂ h hf₂ :=
  globalRootSet_eq_of_iso e.graphIso h hf₁ hf₂

/-- Existential form of space-graph equivalence invariance for global root sets. -/
theorem globalRootSet_eq_of_areSpaceGraphEquiv (he : AreSpaceGraphEquiv hG₁ hG₂) (h : ℕ)
    (hf₁ : ∀ v : U₁, (hopBall H₁ h v).Finite) (hf₂ : ∀ w : U₂, (hopBall H₂ h w).Finite) :
    globalRootSet H₁ h hf₁ = globalRootSet H₂ h hf₂ := by
  obtain ⟨e⟩ := areSpaceGraphEquiv_iff.mp he
  exact globalRootSet_eq_of_spaceGraphEquiv e h hf₁ hf₂

end GlobalInvariance

/-! ### Concrete Non-Degenerate Witness: Two-Vertex Complete Graph -/

section ConcreteWitness

private theorem hopBall_top_finTwo_one (v : Fin 2) :
    hopBall (⊤ : SimpleGraph (Fin 2)) 1 v = Set.univ := by
  ext u
  simp only [hopBall_one, Set.mem_insert_iff, SimpleGraph.mem_neighborSet, SimpleGraph.top_adj,
    Set.mem_univ, iff_true]
  exact eq_or_ne v u |>.imp_left Eq.symm

private theorem localQubitDim_top_finTwo_one (v : Fin 2) :
    localQubitDim (⊤ : SimpleGraph (Fin 2)) 1 v = 1 := by
  rw [localQubitDim_def, hopBall_top_finTwo_one]
  simp

/-- The $1$-hop local adjacency matrix of the two-vertex complete graph $K_2$ on `Fin 2` equals
the one-qubit Pauli-$X$ matrix. -/
theorem localAdjMatrixAt_top_finTwo_one (v : Fin 2)
    (hf : (hopBall (⊤ : SimpleGraph (Fin 2)) 1 v).Finite) :
    localAdjMatrixAt (⊤ : SimpleGraph (Fin 2)) 1 v hf 1 =
      QuantumInformation.pauliNMat (n := 1) 0 (fun _ ↦ true) (fun _ ↦ false) := by
  let _ : Fintype (hopBall (⊤ : SimpleGraph (Fin 2)) 1 v) := hf.fintype
  have hcard : Fintype.card (hopBall (⊤ : SimpleGraph (Fin 2)) 1 v) = 2 := by
    rw [← Nat.card_eq_fintype_card, hopBall_top_finTwo_one]
    simp
  rw [localAdjMatrixAt_eq_padMatrix]
  obtain ⟨π, _, hiff⟩ := exists_rooted_equiv_canonicalRootedBoolAdj
    ((⊤ : SimpleGraph (Fin 2)).induce (hopBall (⊤ : SimpleGraph (Fin 2)) 1 v))
    ⟨v, mem_hopBall_self _ 1 v⟩
  ext a b
  have ha : (bitstringToFin 1 a).val < Fintype.card (hopBall (⊤ : SimpleGraph (Fin 2)) 1 v) := by
    rw [hcard]
    exact (bitstringToFin 1 a).isLt
  have hb : (bitstringToFin 1 b).val < Fintype.card (hopBall (⊤ : SimpleGraph (Fin 2)) 1 v) := by
    rw [hcard]
    exact (bitstringToFin 1 b).isLt
  rw [padMatrix_apply_lt _ ha hb, canonicalRootedAdjMatrix_apply, QuantumInformation.pauliNMat_def]
  have hfin : (Finset.univ : Finset (Fin 1)) = {0} := by decide
  rw [hfin, Finset.prod_singleton, QuantumInformation.pauliPhase_zero, one_mul]
  have hab : (⟨(bitstringToFin 1 a).val, ha⟩ : Fin _) = ⟨(bitstringToFin 1 b).val, hb⟩ ↔
      a 0 = b 0 := by
    constructor
    · intro hEq
      have hv : (bitstringToFin 1 a).val = (bitstringToFin 1 b).val := (Fin.mk.injEq _ _ _ _).mp hEq
      have hba : a = b := (bitstringToFin 1).injective (Fin.ext hv)
      exact congrFun hba 0
    · intro h0
      have hba : a = b := funext fun i ↦ by fin_cases i; exact h0
      subst hba
      rfl
  have hbool :
      canonicalRootedBoolAdj
        ((⊤ : SimpleGraph (Fin 2)).induce (hopBall (⊤ : SimpleGraph (Fin 2)) 1 v))
        ⟨v, mem_hopBall_self _ 1 v⟩ ⟨(bitstringToFin 1 a).val, ha⟩ ⟨(bitstringToFin 1 b).val, hb⟩ =
        decide (a 0 ≠ b 0) := by
    apply Bool.eq_iff_iff.mpr
    rw [hiff, decide_eq_true_iff]
    change (π ⟨(bitstringToFin 1 a).val, ha⟩).1 ≠ (π ⟨(bitstringToFin 1 b).val, hb⟩).1 ↔ a 0 ≠ b 0
    rw [not_iff_not, ← Subtype.ext_iff, π.injective.eq_iff, hab]
  rw [hbool, QuantumInformation.pauliBitMat_true_false, QuantumInformation.pauliXMatC_apply]
  cases ha0 : a 0 <;> cases hb0 : b 0 <;>
    simp [finTwoEquiv, QuantumInformation.pauliXMat_apply_zero_zero,
      QuantumInformation.pauliXMat_apply_zero_one, QuantumInformation.pauliXMat_apply_one_zero,
      QuantumInformation.pauliXMat_apply_one_one]

/-- Non-degenerate witness: the $1$-hop fixed-dimension local root set of the two-vertex complete
graph $K_2$ is the singleton consisting of the one-qubit Pauli-$X$ string. -/
theorem localRootSetAt_top_finTwo_one (v : Fin 2)
    (hf : (hopBall (⊤ : SimpleGraph (Fin 2)) 1 v).Finite) :
    localRootSetAt (⊤ : SimpleGraph (Fin 2)) 1 v hf 1 =
      {((fun _ ↦ true), (fun _ ↦ false))} := by
  rw [localRootSetAt_eq_pauliNSupport_adj, localAdjMatrixAt_top_finTwo_one v hf,
    QuantumInformation.pauliNSupport_pauliNMat]

/-- The canonical-dimension $1$-hop local root set of $K_2$ has cardinality $1$. -/
theorem card_localRootSet_top_finTwo_one (v : Fin 2)
    (hf : (hopBall (⊤ : SimpleGraph (Fin 2)) 1 v).Finite) :
    (localRootSet (⊤ : SimpleGraph (Fin 2)) 1 v hf).card = 1 := by
  rw [card_localRootSet, localQubitDim_top_finTwo_one, localRootSetAt_top_finTwo_one,
    Finset.card_singleton]

end ConcreteWitness

end Papers.arxiv_2609_14209
