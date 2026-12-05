module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sriram Nagaraj, "Joint Lyapunov
   Certificates for K-Agent Generative AI Governance: Stochastic Stability, Emergent Ensemble
   Risk, and Zero-Knowledge Governance Attestation", arXiv:2608.09087,
   https://arxiv.org/abs/2608.09087. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_09087.IntegerLDLT
public import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Int.ModEq
import Mathlib.FieldTheory.Finite.Basic

/-!
# Repaired Bit-Decomposed `LDLᵀ` R1CS Certificate and Unconditional `ZMod p` Lifting

This module defines the repaired bit-decomposed `O(K ^ 3 + B * K ^ 2)` R1CS circuit
`choleskyRangeR1CS` and proves unconditional prime-field-to-real lifting (`zmod_choleskyRange_lift`)
under `PrimeBound K B scale p` (`(K + 2) * 2 ^ (3 * B) + 2 * scale * 2 ^ (2 * B) < p`). See
`IntegerLDLT.lean` for the underlying Schur-complement integer `LDLᵀ` theorem and bit-decomposition
helpers.
-/

public section

namespace Papers.arxiv_2608_09087

open scoped BigOperators Matrix
open Computability

/-! ### Section 1: Explicit Bit-Decomposed `LDLᵀ` R1CS Circuit Construction -/

/-- Number of private witness wires in `choleskyRangeR1CS K B scale`. -/
def choleskyRangeNumWit (K B : ℕ) : ℕ :=
  K ^ 3 + (2 * B + 7) * K ^ 2 + (2 * B + 1) * K + 3 * B + 6

/-- Definitional expansion of `choleskyRangeNumWit`. -/
theorem choleskyRangeNumWit_def (K B : ℕ) :
    choleskyRangeNumWit K B =
      K ^ 3 + (2 * B + 7) * K ^ 2 + (2 * B + 1) * K + 3 * B + 6 := by rfl

/-- Number of rank-1 constraints in `choleskyRangeR1CS K B scale`. -/
def choleskyRangeConstraints (K B : ℕ) : ℕ :=
  K ^ 3 + (2 * B + 9) * K ^ 2 + (2 * B + 4) * K + 3 * B + 8

/-- Definitional expansion of `choleskyRangeConstraints`. -/
theorem choleskyRangeConstraints_def (K B : ℕ) :
    choleskyRangeConstraints K B =
      K ^ 3 + (2 * B + 9) * K ^ 2 + (2 * B + 4) * K + 3 * B + 8 := by rfl

/-- Explicit `O(K ^ 3 + B * K ^ 2)` constraint-count bound independent of model dimension `d`. -/
theorem choleskyRangeConstraints_le {K : ℕ} (hK : 1 ≤ K) (B : ℕ) :
    choleskyRangeConstraints K B ≤ 3 * K ^ 3 + (4 * B + 14) * K ^ 2 + 3 * B + 8 := by
  dsimp [choleskyRangeConstraints]
  have h1 : K ≤ K ^ 2 := by nlinarith
  have h2 : K ^ 2 ≤ K ^ 3 := by nlinarith
  have h3 : (2 * B + 4) * K ≤ (2 * B + 4) * K ^ 2 := Nat.mul_le_mul_left _ h1
  linarith

private inductive RangeWit (K B : ℕ) : Type
  | A (i j : Fin K)
  | ABit (i j : Fin K) (r : Fin B)
  | alphaBit (r : Fin B)
  | gammaBit (r : Fin B)
  | q
  | qBit (r : Fin B)
  | d (k : Fin K)
  | dBit (k : Fin K) (r : Fin B)
  | L (i j : Fin K)
  | LDiagBit (i : Fin K) (r : Fin B)
  | LBit (i j : Fin K) (r : Fin (B + 1))
  | S (i j : Fin K)
  | LD (i k : Fin K)
  | P (i j k : Fin K)
  | key
  | sq (t : Fin (K * K + 2))
  | st (t : Fin (K * K + 2))

private abbrev RangeWitRepr (K B : ℕ) : Type :=
  (Fin K × Fin K × Fin K) ⊕
  ((Fin K × Fin K × Fin (B + 1)) ⊕ (Fin K × Fin K × Fin B)) ⊕
  ((Bool × Bool) × Fin K × Fin K) ⊕
  ((Bool × Fin K × Fin B) ⊕ Fin K) ⊕
  ((Option Bool × Fin B) ⊕ Bool) ⊕
  (Bool × Fin (K * K + 2))

private def rangeWitToRepr {K B : ℕ} : RangeWit K B → RangeWitRepr K B
  | .P i j k => .inl (i, j, k)
  | .LBit i j r => .inr (.inl (.inl (i, j, r)))
  | .ABit i j r => .inr (.inl (.inr (i, j, r)))
  | .A i j => .inr (.inr (.inl ((false, false), i, j)))
  | .L i j => .inr (.inr (.inl ((false, true), i, j)))
  | .S i j => .inr (.inr (.inl ((true, false), i, j)))
  | .LD i k => .inr (.inr (.inl ((true, true), i, k)))
  | .dBit k r => .inr (.inr (.inr (.inl (.inl (false, k, r)))))
  | .LDiagBit i r => .inr (.inr (.inr (.inl (.inl (true, i, r)))))
  | .d k => .inr (.inr (.inr (.inl (.inr k))))
  | .alphaBit r => .inr (.inr (.inr (.inr (.inl (.inl (none, r))))))
  | .gammaBit r => .inr (.inr (.inr (.inr (.inl (.inl (some false, r))))))
  | .qBit r => .inr (.inr (.inr (.inr (.inl (.inl (some true, r))))))
  | .q => .inr (.inr (.inr (.inr (.inl (.inr false)))))
  | .key => .inr (.inr (.inr (.inr (.inl (.inr true)))))
  | .sq t => .inr (.inr (.inr (.inr (.inr (false, t)))))
  | .st t => .inr (.inr (.inr (.inr (.inr (true, t)))))

private def reprToRangeWit {K B : ℕ} : RangeWitRepr K B → RangeWit K B
  | .inl (i, j, k) => .P i j k
  | .inr (.inl (.inl (i, j, r))) => .LBit i j r
  | .inr (.inl (.inr (i, j, r))) => .ABit i j r
  | .inr (.inr (.inl ((false, false), i, j))) => .A i j
  | .inr (.inr (.inl ((false, true), i, j))) => .L i j
  | .inr (.inr (.inl ((true, false), i, j))) => .S i j
  | .inr (.inr (.inl ((true, true), i, k))) => .LD i k
  | .inr (.inr (.inr (.inl (.inl (false, k, r))))) => .dBit k r
  | .inr (.inr (.inr (.inl (.inl (true, i, r))))) => .LDiagBit i r
  | .inr (.inr (.inr (.inl (.inr k)))) => .d k
  | .inr (.inr (.inr (.inr (.inl (.inl (none, r)))))) => .alphaBit r
  | .inr (.inr (.inr (.inr (.inl (.inl (some false, r)))))) => .gammaBit r
  | .inr (.inr (.inr (.inr (.inl (.inl (some true, r)))))) => .qBit r
  | .inr (.inr (.inr (.inr (.inl (.inr false))))) => .q
  | .inr (.inr (.inr (.inr (.inl (.inr true))))) => .key
  | .inr (.inr (.inr (.inr (.inr (false, t))))) => .sq t
  | .inr (.inr (.inr (.inr (.inr (true, t))))) => .st t

private def equivRangeWitRepr (K B : ℕ) : RangeWit K B ≃ RangeWitRepr K B where
  toFun := rangeWitToRepr
  invFun := reprToRangeWit
  left_inv x := by cases x <;> rfl
  right_inv x := by
    rcases x with ⟨i, j, k⟩ |
      (⟨i, j, r⟩ | ⟨i, j, r⟩) |
      ⟨⟨b1, b2⟩, i, j⟩ |
      (⟨b, k, r⟩ | k) |
      (⟨ob, r⟩ | b) |
      ⟨b, t⟩
    · rfl
    · rfl
    · rfl
    · cases b1 <;> cases b2 <;> rfl
    · cases b <;> rfl
    · rfl
    · rcases ob with _ | (_ | _) <;> rfl
    · cases b <;> rfl
    · cases b <;> rfl

private instance instFintypeRangeWit (K B : ℕ) : Fintype (RangeWit K B) :=
  Fintype.ofEquiv (RangeWitRepr K B) (equivRangeWitRepr K B).symm

private lemma card_rangeWit (K B : ℕ) : Fintype.card (RangeWit K B) = choleskyRangeNumWit K B := by
  rw [Fintype.card_congr (equivRangeWitRepr K B)]
  simp only [RangeWitRepr, choleskyRangeNumWit, Fintype.card_sum, Fintype.card_prod,
    Fintype.card_fin, Fintype.card_bool, Fintype.card_option]
  ring

private noncomputable def rangeWitEquiv (K B : ℕ) :
    RangeWit K B ≃ Fin (choleskyRangeNumWit K B) :=
  Fintype.equivFinOfCardEq (card_rangeWit K B)

private inductive RangeRow (K B : ℕ) : Type
  | alphaBit (r : Fin B)
  | alphaRec
  | gammaBit (r : Fin B)
  | gammaRec
  | qBit (r : Fin B)
  | qRec
  | dBit (k : Fin K) (r : Fin B)
  | dRec (k : Fin K)
  | ABit (i j : Fin K) (r : Fin B)
  | ARec (i j : Fin K)
  | ADiag (i : Fin K)
  | ARow (i : Fin K)
  | LUpper (i j : Fin K)
  | LDiagBit (i : Fin K) (r : Fin B)
  | LDiagRec (i : Fin K)
  | LBit (i j : Fin K) (r : Fin (B + 1))
  | LRec (i j : Fin K)
  | S (i j : Fin K)
  | LD (i k : Fin K)
  | P (i j k : Fin K)
  | eq (i j : Fin K)
  | sq (t : Fin (K * K + 2))
  | st (t : Fin (K * K + 2))
  | out

private abbrev RangeRowRepr (K B : ℕ) : Type :=
  (Fin K × Fin K × Fin K) ⊕
  ((Fin K × Fin K × Fin (B + 1)) ⊕ (Fin K × Fin K × Fin B)) ⊕
  ((Bool × Option Bool) × Fin K × Fin K) ⊕
  ((Bool × Fin K × Fin B) ⊕ ((Bool × Bool) × Fin K)) ⊕
  ((Option Bool × Fin B) ⊕ (Bool × Bool)) ⊕
  (Bool × Fin (K * K + 2))

private def rangeRowToRepr {K B : ℕ} : RangeRow K B → RangeRowRepr K B
  | .P i j k => .inl (i, j, k)
  | .LBit i j r => .inr (.inl (.inl (i, j, r)))
  | .ABit i j r => .inr (.inl (.inr (i, j, r)))
  | .ARec i j => .inr (.inr (.inl ((false, none), i, j)))
  | .LUpper i j => .inr (.inr (.inl ((false, some false), i, j)))
  | .LRec i j => .inr (.inr (.inl ((false, some true), i, j)))
  | .S i j => .inr (.inr (.inl ((true, none), i, j)))
  | .LD i k => .inr (.inr (.inl ((true, some false), i, k)))
  | .eq i j => .inr (.inr (.inl ((true, some true), i, j)))
  | .dBit k r => .inr (.inr (.inr (.inl (.inl (false, k, r)))))
  | .LDiagBit i r => .inr (.inr (.inr (.inl (.inl (true, i, r)))))
  | .dRec k => .inr (.inr (.inr (.inl (.inr ((false, false), k)))))
  | .ADiag i => .inr (.inr (.inr (.inl (.inr ((false, true), i)))))
  | .ARow i => .inr (.inr (.inr (.inl (.inr ((true, false), i)))))
  | .LDiagRec i => .inr (.inr (.inr (.inl (.inr ((true, true), i)))))
  | .alphaBit r => .inr (.inr (.inr (.inr (.inl (.inl (none, r))))))
  | .gammaBit r => .inr (.inr (.inr (.inr (.inl (.inl (some false, r))))))
  | .qBit r => .inr (.inr (.inr (.inr (.inl (.inl (some true, r))))))
  | .alphaRec => .inr (.inr (.inr (.inr (.inl (.inr (false, false))))))
  | .gammaRec => .inr (.inr (.inr (.inr (.inl (.inr (false, true))))))
  | .qRec => .inr (.inr (.inr (.inr (.inl (.inr (true, false))))))
  | .out => .inr (.inr (.inr (.inr (.inl (.inr (true, true))))))
  | .sq t => .inr (.inr (.inr (.inr (.inr (false, t)))))
  | .st t => .inr (.inr (.inr (.inr (.inr (true, t)))))

private def reprToRangeRow {K B : ℕ} : RangeRowRepr K B → RangeRow K B
  | .inl (i, j, k) => .P i j k
  | .inr (.inl (.inl (i, j, r))) => .LBit i j r
  | .inr (.inl (.inr (i, j, r))) => .ABit i j r
  | .inr (.inr (.inl ((false, none), i, j))) => .ARec i j
  | .inr (.inr (.inl ((false, some false), i, j))) => .LUpper i j
  | .inr (.inr (.inl ((false, some true), i, j))) => .LRec i j
  | .inr (.inr (.inl ((true, none), i, j))) => .S i j
  | .inr (.inr (.inl ((true, some false), i, k))) => .LD i k
  | .inr (.inr (.inl ((true, some true), i, j))) => .eq i j
  | .inr (.inr (.inr (.inl (.inl (false, k, r))))) => .dBit k r
  | .inr (.inr (.inr (.inl (.inl (true, i, r))))) => .LDiagBit i r
  | .inr (.inr (.inr (.inl (.inr ((false, false), k))))) => .dRec k
  | .inr (.inr (.inr (.inl (.inr ((false, true), i))))) => .ADiag i
  | .inr (.inr (.inr (.inl (.inr ((true, false), i))))) => .ARow i
  | .inr (.inr (.inr (.inl (.inr ((true, true), i))))) => .LDiagRec i
  | .inr (.inr (.inr (.inr (.inl (.inl (none, r)))))) => .alphaBit r
  | .inr (.inr (.inr (.inr (.inl (.inl (some false, r)))))) => .gammaBit r
  | .inr (.inr (.inr (.inr (.inl (.inl (some true, r)))))) => .qBit r
  | .inr (.inr (.inr (.inr (.inl (.inr (false, false)))))) => .alphaRec
  | .inr (.inr (.inr (.inr (.inl (.inr (false, true)))))) => .gammaRec
  | .inr (.inr (.inr (.inr (.inl (.inr (true, false)))))) => .qRec
  | .inr (.inr (.inr (.inr (.inl (.inr (true, true)))))) => .out
  | .inr (.inr (.inr (.inr (.inr (false, t))))) => .sq t
  | .inr (.inr (.inr (.inr (.inr (true, t))))) => .st t

private def equivRangeRowRepr (K B : ℕ) : RangeRow K B ≃ RangeRowRepr K B where
  toFun := rangeRowToRepr
  invFun := reprToRangeRow
  left_inv x := by cases x <;> rfl
  right_inv x := by
    rcases x with ⟨i, j, k⟩ |
      (⟨i, j, r⟩ | ⟨i, j, r⟩) |
      ⟨⟨b, ob⟩, i, j⟩ |
      (⟨b, k, r⟩ | ⟨⟨b1, b2⟩, i⟩) |
      (⟨ob, r⟩ | ⟨b1, b2⟩) |
      ⟨b, t⟩
    · rfl
    · rfl
    · rfl
    · cases b <;> rcases ob with _ | (_ | _) <;> rfl
    · cases b <;> rfl
    · cases b1 <;> cases b2 <;> rfl
    · rcases ob with _ | (_ | _) <;> rfl
    · cases b1 <;> cases b2 <;> rfl
    · cases b <;> rfl

private instance instFintypeRangeRow (K B : ℕ) : Fintype (RangeRow K B) :=
  Fintype.ofEquiv (RangeRowRepr K B) (equivRangeRowRepr K B).symm

private lemma card_rangeRow (K B : ℕ) :
    Fintype.card (RangeRow K B) = choleskyRangeConstraints K B := by
  rw [Fintype.card_congr (equivRangeRowRepr K B)]
  simp only [RangeRowRepr, choleskyRangeConstraints, Fintype.card_sum, Fintype.card_prod,
    Fintype.card_fin, Fintype.card_bool, Fintype.card_option]
  ring

private noncomputable def rangeRowEquiv (K B : ℕ) :
    RangeRow K B ≃ Fin (choleskyRangeConstraints K B) :=
  Fintype.equivFinOfCardEq (card_rangeRow K B)

/-- Extract the private interaction matrix `A` from a `choleskyRangeR1CS` witness. -/
noncomputable def extractRangeA {F : Type*} {K B : ℕ}
    (w : Fin (choleskyRangeNumWit K B) → F) : Matrix (Fin K) (Fin K) F :=
  Matrix.of fun i j ↦ w (rangeWitEquiv K B (.A i j))

/-- Extract the bit matrix of `A` from a `choleskyRangeR1CS` witness. -/
noncomputable def extractRangeABit {F : Type*} {K B : ℕ}
    (w : Fin (choleskyRangeNumWit K B) → F) (i j : Fin K) (r : Fin B) : F :=
  w (rangeWitEquiv K B (.ABit i j r))

/-- Extract the bit vector of `α_self - 1` from a `choleskyRangeR1CS` witness. -/
noncomputable def extractRangeAlphaBit {F : Type*} {K B : ℕ}
    (w : Fin (choleskyRangeNumWit K B) → F) (r : Fin B) : F :=
  w (rangeWitEquiv K B (.alphaBit r))

/-- Extract the bit vector of `γ` from a `choleskyRangeR1CS` witness. -/
noncomputable def extractRangeGammaBit {F : Type*} {K B : ℕ}
    (w : Fin (choleskyRangeNumWit K B) → F) (r : Fin B) : F :=
  w (rangeWitEquiv K B (.gammaBit r))

/-- Extract the positive `LDLᵀ` scaling multiplier `q` from a `choleskyRangeR1CS` witness. -/
noncomputable def extractRangeQ {F : Type*} {K B : ℕ}
    (w : Fin (choleskyRangeNumWit K B) → F) : F :=
  w (rangeWitEquiv K B .q)

/-- Extract the bit vector of `q - 1` from a `choleskyRangeR1CS` witness. -/
noncomputable def extractRangeQBit {F : Type*} {K B : ℕ}
    (w : Fin (choleskyRangeNumWit K B) → F) (r : Fin B) : F :=
  w (rangeWitEquiv K B (.qBit r))

/-- Extract the `LDLᵀ` diagonal entries `d k` from a `choleskyRangeR1CS` witness. -/
noncomputable def extractRangeD {F : Type*} {K B : ℕ}
    (w : Fin (choleskyRangeNumWit K B) → F) (k : Fin K) : F :=
  w (rangeWitEquiv K B (.d k))

/-- Extract the bit vector of `d k - 1` from a `choleskyRangeR1CS` witness. -/
noncomputable def extractRangeDBit {F : Type*} {K B : ℕ}
    (w : Fin (choleskyRangeNumWit K B) → F) (k : Fin K) (r : Fin B) : F :=
  w (rangeWitEquiv K B (.dBit k r))

/-- Extract the lower-triangular `LDLᵀ` factor `L` from a `choleskyRangeR1CS` witness. -/
noncomputable def extractRangeL {F : Type*} {K B : ℕ}
    (w : Fin (choleskyRangeNumWit K B) → F) : Matrix (Fin K) (Fin K) F :=
  Matrix.of fun i j ↦ w (rangeWitEquiv K B (.L i j))

/-- Extract the bit vector of `L i i - 1` from a `choleskyRangeR1CS` witness. -/
noncomputable def extractRangeLDiagBit {F : Type*} {K B : ℕ}
    (w : Fin (choleskyRangeNumWit K B) → F) (i : Fin K) (r : Fin B) : F :=
  w (rangeWitEquiv K B (.LDiagBit i r))

/-- Extract the bit vector of `L i j + 2 ^ B` (`j < i`) from a `choleskyRangeR1CS` witness. -/
noncomputable def extractRangeLBit {F : Type*} {K B : ℕ}
    (w : Fin (choleskyRangeNumWit K B) → F) (i j : Fin K) (r : Fin (B + 1)) : F :=
  w (rangeWitEquiv K B (.LBit i j r))

/-- Extract the cleared symmetric certificate matrix `S` from a `choleskyRangeR1CS` witness. -/
noncomputable def extractRangeS {F : Type*} {K B : ℕ}
    (w : Fin (choleskyRangeNumWit K B) → F) : Matrix (Fin K) (Fin K) F :=
  Matrix.of fun i j ↦ w (rangeWitEquiv K B (.S i j))

/-- Extract the `L i k * d k` product wires from a `choleskyRangeR1CS` witness. -/
noncomputable def extractRangeLD {F : Type*} {K B : ℕ}
    (w : Fin (choleskyRangeNumWit K B) → F) (i k : Fin K) : F :=
  w (rangeWitEquiv K B (.LD i k))

/-- Extract the `L i k * d k * L j k` product wires from a `choleskyRangeR1CS` witness. -/
noncomputable def extractRangeP {F : Type*} {K B : ℕ}
    (w : Fin (choleskyRangeNumWit K B) → F) (i j k : Fin K) : F :=
  w (rangeWitEquiv K B (.P i j k))

/-- Extract the commitment secret key `key` from a `choleskyRangeR1CS` witness. -/
noncomputable def extractRangeKey {F : Type*} {K B : ℕ}
    (w : Fin (choleskyRangeNumWit K B) → F) : F :=
  w (rangeWitEquiv K B .key)

/-- Extract the cubic sponge squaring auxiliary wire `sq t`. -/
noncomputable def extractRangeSq {F : Type*} {K B : ℕ}
    (w : Fin (choleskyRangeNumWit K B) → F) (t : Fin (K * K + 2)) : F :=
  w (rangeWitEquiv K B (.sq t))

/-- Extract the cubic sponge state auxiliary wire `st t`. -/
noncomputable def extractRangeSt {F : Type*} {K B : ℕ}
    (w : Fin (choleskyRangeNumWit K B) → F) (t : Fin (K * K + 2)) : F :=
  w (rangeWitEquiv K B (.st t))

/-- Assemble a canonical private witness for `choleskyRangeR1CS K B scale rc` from integer data
`(A_int, L_int, d_int, q_int, α_int, γ_int, key)` over any field `F`. -/
noncomputable def choleskyRangeWitness {F : Type*} [Field F] {K B : ℕ} (scale : ℕ)
    (rc : Fin (K * K + 2) → F) (A_int L_int : Matrix (Fin K) (Fin K) ℤ)
    (d_int : Fin K → ℤ) (q_int α_int γ_int : ℤ) (key : F) :
    Fin (choleskyRangeNumWit K B) → F :=
  let A_F : Matrix (Fin K) (Fin K) F := A_int.map Int.cast
  let γ_F : F := (γ_int : F)
  let msg := hashMsg A_F γ_F key
  fun idx ↦
    match (rangeWitEquiv K B).symm idx with
    | .A i j => (A_int i j : F)
    | .ABit i j r => bitOfNat (A_int i j).natAbs r.1
    | .alphaBit r => bitOfNat (α_int - 1).natAbs r.1
    | .gammaBit r => bitOfNat γ_int.natAbs r.1
    | .q => (q_int : F)
    | .qBit r => bitOfNat (q_int - 1).natAbs r.1
    | .d k => (d_int k : F)
    | .dBit k r => bitOfNat (d_int k - 1).natAbs r.1
    | .L i j => (L_int i j : F)
    | .LDiagBit i r => bitOfNat (L_int i i - 1).natAbs r.1
    | .LBit i j r => if j < i then bitOfNat (L_int i j + (2 ^ B : ℤ)).natAbs r.1 else 0
    | .S i j => (if i = j then (2 * (scale : F)) * (α_int : F) else 0) +
        (γ_int : F) * ((A_int i j : F) + (A_int j i : F))
    | .LD i k => (L_int i k : F) * (d_int k : F)
    | .P i j k => ((L_int i k : F) * (d_int k : F)) * (L_int j k : F)
    | .key => key
    | .sq t => (spongeState rc msg t.1 + msg t + rc t) ^ 2
    | .st t => spongeState rc msg (t.1 + 1)

@[simp] theorem extractRangeA_witness {F : Type*} [Field F] {K B : ℕ} (scale : ℕ)
    (rc : Fin (K * K + 2) → F) (A_int L_int : Matrix (Fin K) (Fin K) ℤ)
    (d_int : Fin K → ℤ) (q_int α_int γ_int : ℤ) (key : F) :
    extractRangeA (choleskyRangeWitness (B := B) scale rc A_int L_int d_int q_int α_int γ_int key) =
      A_int.map Int.cast := by
  ext i j; simp [extractRangeA, choleskyRangeWitness]

@[simp] theorem extractRangeKey_witness {F : Type*} [Field F] {K B : ℕ} (scale : ℕ)
    (rc : Fin (K * K + 2) → F) (A_int L_int : Matrix (Fin K) (Fin K) ℤ)
    (d_int : Fin K → ℤ) (q_int α_int γ_int : ℤ) (key : F) :
    extractRangeKey
        (choleskyRangeWitness (B := B) scale rc A_int L_int d_int q_int α_int γ_int key) =
      key := by
  simp [extractRangeKey, choleskyRangeWitness]

private def rConst {K B : ℕ} : Fin (1 + 3 + choleskyRangeNumWit K B) := 0
private def rAlpha {K B : ℕ} : Fin (1 + 3 + choleskyRangeNumWit K B) := RankOneCS.pubIdx 0
private def rGamma {K B : ℕ} : Fin (1 + 3 + choleskyRangeNumWit K B) := RankOneCS.pubIdx 1
private def rHash {K B : ℕ} : Fin (1 + 3 + choleskyRangeNumWit K B) := RankOneCS.pubIdx 2
private noncomputable def rWit {K B : ℕ} (idx : RangeWit K B) :
    Fin (1 + 3 + choleskyRangeNumWit K B) :=
  RankOneCS.witIdx (rangeWitEquiv K B idx)

private noncomputable def rHashMsg {F : Type*} [CommRing F] (K B : ℕ) (t : Fin (K * K + 2)) :
    Fin (1 + 3 + choleskyRangeNumWit K B) → F :=
  if h : t.1 < K * K then
    have hK : 0 < K := Nat.pos_of_ne_zero (by rintro rfl; simp at h)
    Pi.single (rWit (.A ⟨t.1 / K, Nat.div_lt_of_lt_mul h⟩ ⟨t.1 % K, Nat.mod_lt _ hK⟩)) 1
  else if t.1 = K * K then Pi.single rGamma 1
  else Pi.single (rWit .key) 1

private noncomputable def rHashIn {F : Type*} [CommRing F] (K B : ℕ)
    (rc : Fin (K * K + 2) → F) (t : Fin (K * K + 2)) :
    Fin (1 + 3 + choleskyRangeNumWit K B) → F :=
  (if ht : 0 < t.1 then Pi.single (rWit (.st ⟨t.1 - 1, by omega⟩)) 1 else 0) +
    rHashMsg K B t + Pi.single rConst (rc t)

private noncomputable def rRowU {F : Type*} [CommRing F] (K B : ℕ)
    (rc : Fin (K * K + 2) → F) :
    RangeRow K B → Fin (1 + 3 + choleskyRangeNumWit K B) → F
  | .alphaBit r => Pi.single (rWit (.alphaBit r)) 1
  | .alphaRec => Pi.single rConst 1
  | .gammaBit r => Pi.single (rWit (.gammaBit r)) 1
  | .gammaRec => Pi.single rConst 1
  | .qBit r => Pi.single (rWit (.qBit r)) 1
  | .qRec => Pi.single rConst 1
  | .dBit k r => Pi.single (rWit (.dBit k r)) 1
  | .dRec _ => Pi.single rConst 1
  | .ABit i j r => Pi.single (rWit (.ABit i j r)) 1
  | .ARec _ _ => Pi.single rConst 1
  | .ADiag _ => Pi.single rConst 1
  | .ARow _ => Pi.single rConst 1
  | .LUpper i j => if i < j then Pi.single rConst 1 else 0
  | .LDiagBit i r => Pi.single (rWit (.LDiagBit i r)) 1
  | .LDiagRec _ => Pi.single rConst 1
  | .LBit i j r => Pi.single (rWit (.LBit i j r)) 1
  | .LRec i j => if j < i then Pi.single rConst 1 else 0
  | .S _ _ => Pi.single rGamma 1
  | .LD i k => Pi.single (rWit (.L i k)) 1
  | .P i _ k => Pi.single (rWit (.LD i k)) 1
  | .eq _ _ => Pi.single (rWit .q) 1
  | .sq t => rHashIn K B rc t
  | .st t => Pi.single (rWit (.sq t)) 1
  | .out => Pi.single rConst 1

private noncomputable def rRowV {F : Type*} [CommRing F] (K B _scale : ℕ)
    (rc : Fin (K * K + 2) → F) :
    RangeRow K B → Fin (1 + 3 + choleskyRangeNumWit K B) → F
  | .alphaBit r => Pi.single (rWit (.alphaBit r)) 1
  | .alphaRec => Pi.single rConst 1 + ∑ r : Fin B, Pi.single (rWit (.alphaBit r)) ((2 : F) ^ r.1)
  | .gammaBit r => Pi.single (rWit (.gammaBit r)) 1
  | .gammaRec => ∑ r : Fin B, Pi.single (rWit (.gammaBit r)) ((2 : F) ^ r.1)
  | .qBit r => Pi.single (rWit (.qBit r)) 1
  | .qRec => Pi.single rConst 1 + ∑ r : Fin B, Pi.single (rWit (.qBit r)) ((2 : F) ^ r.1)
  | .dBit k r => Pi.single (rWit (.dBit k r)) 1
  | .dRec k => Pi.single rConst 1 + ∑ r : Fin B, Pi.single (rWit (.dBit k r)) ((2 : F) ^ r.1)
  | .ABit i j r => Pi.single (rWit (.ABit i j r)) 1
  | .ARec i j => ∑ r : Fin B, Pi.single (rWit (.ABit i j r)) ((2 : F) ^ r.1)
  | .ADiag i => Pi.single (rWit (.A i i)) 1
  | .ARow i => ∑ j : Fin K, Pi.single (rWit (.A i j)) 1
  | .LUpper i j => if i < j then Pi.single (rWit (.L i j)) 1 else 0
  | .LDiagBit i r => Pi.single (rWit (.LDiagBit i r)) 1
  | .LDiagRec i =>
      Pi.single rConst 1 + ∑ r : Fin B, Pi.single (rWit (.LDiagBit i r)) ((2 : F) ^ r.1)
  | .LBit i j r => Pi.single (rWit (.LBit i j r)) 1
  | .LRec i j => if j < i then
      ∑ r : Fin (B + 1), Pi.single (rWit (.LBit i j r)) ((2 : F) ^ r.1) else 0
  | .S i j => Pi.single (rWit (.A i j)) 1 + Pi.single (rWit (.A j i)) 1
  | .LD _ k => Pi.single (rWit (.d k)) 1
  | .P _ j k => Pi.single (rWit (.L j k)) 1
  | .eq i j => Pi.single (rWit (.S i j)) 1
  | .sq t => rHashIn K B rc t
  | .st t => rHashIn K B rc t
  | .out => Pi.single (rWit (.st ⟨K * K + 1, by omega⟩)) 1

private noncomputable def rRowW {F : Type*} [CommRing F] (K B scale : ℕ) :
    RangeRow K B → Fin (1 + 3 + choleskyRangeNumWit K B) → F
  | .alphaBit r => Pi.single (rWit (.alphaBit r)) 1
  | .alphaRec => Pi.single rAlpha 1
  | .gammaBit r => Pi.single (rWit (.gammaBit r)) 1
  | .gammaRec => Pi.single rGamma 1
  | .qBit r => Pi.single (rWit (.qBit r)) 1
  | .qRec => Pi.single (rWit .q) 1
  | .dBit k r => Pi.single (rWit (.dBit k r)) 1
  | .dRec k => Pi.single (rWit (.d k)) 1
  | .ABit i j r => Pi.single (rWit (.ABit i j r)) 1
  | .ARec i j => Pi.single (rWit (.A i j)) 1
  | .ADiag _ => 0
  | .ARow _ => Pi.single rConst (scale : F)
  | .LUpper _ _ => 0
  | .LDiagBit i r => Pi.single (rWit (.LDiagBit i r)) 1
  | .LDiagRec i => Pi.single (rWit (.L i i)) 1
  | .LBit i j r => Pi.single (rWit (.LBit i j r)) 1
  | .LRec i j => if j < i then Pi.single (rWit (.L i j)) 1 + Pi.single rConst ((2 : F) ^ B) else 0
  | .S i j => Pi.single (rWit (.S i j)) 1 -
      (if i = j then Pi.single rAlpha (2 * (scale : F)) else 0)
  | .LD i k => Pi.single (rWit (.LD i k)) 1
  | .P i j k => Pi.single (rWit (.P i j k)) 1
  | .eq i j => ∑ k : Fin K, Pi.single (rWit (.P i j k)) 1
  | .sq t => Pi.single (rWit (.sq t)) 1
  | .st t => Pi.single (rWit (.st t)) 1
  | .out => Pi.single rHash 1

/-- Repaired bit-decomposed square-root-free `LDLᵀ` R1CS circuit with explicit binary range
constraints on `α_self ∈ [1, 2^B]`, `γ ∈ [0, 2^B - 1]`, `q ∈ [1, 2^B]`, `d_k ∈ [1, 2^B]`,
`A_{ij} ∈ [0, 2^B - 1]` (with `A_{ii} = 0` and row sums `= scale`), `L` lower-triangular
(`L_{ii} ∈ [1, 2^B]`, `L_{ij} ∈ [-(2^B), 2^B - 1]` for `j < i`),
`q * (2 * scale * α_self I + γ (A + Aᵀ)) = L * diagonal d * Lᵀ`, and `cubicSpongeHash`. -/
noncomputable def choleskyRangeR1CS {F : Type*} [CommRing F] (K B scale : ℕ)
    (rc : Fin (K * K + 2) → F) :
    RankOneCS F (choleskyRangeConstraints K B) 3 (choleskyRangeNumWit K B) where
  matU := Matrix.of fun q k ↦ rRowU K B rc ((rangeRowEquiv K B).symm q) k
  matV := Matrix.of fun q k ↦ rRowV K B scale rc ((rangeRowEquiv K B).symm q) k
  matW := Matrix.of fun q k ↦ rRowW K B scale ((rangeRowEquiv K B).symm q) k

private lemma single_dot_range {F : Type*} [CommRing F] {K B : ℕ}
    (x : Fin 3 → F) (w : Fin (choleskyRangeNumWit K B) → F)
    (k : Fin (1 + 3 + choleskyRangeNumWit K B)) (c : F) :
    Pi.single k c ⬝ᵥ RankOneCS.fullVec x w = c * RankOneCS.fullVec x w k := by
  rw [dotProduct, Finset.sum_eq_single k]
  · simp
  · intro j _ hjk; simp [Pi.single_eq_of_ne hjk]
  · intro hk; exact False.elim (hk (Finset.mem_univ k))

private lemma rHashMsg_dot {F : Type*} [CommRing F] {K B : ℕ}
    (α_self γ H_pub : F) (w : Fin (choleskyRangeNumWit K B) → F) (t : Fin (K * K + 2)) :
    rHashMsg K B t ⬝ᵥ RankOneCS.fullVec ![α_self, γ, H_pub] w =
      hashMsg (extractRangeA w) γ (extractRangeKey w) t := by
  dsimp only [rHashMsg]; rw [hashMsg_def]; dsimp only
  split_ifs with h1 h2
  · simp [rWit, extractRangeA]
  · simp [rGamma]
  · simp [rWit, extractRangeKey]

private lemma rHashIn_dot {F : Type*} [CommRing F] {K B : ℕ} (rc : Fin (K * K + 2) → F)
    (α_self γ H_pub : F) (w : Fin (choleskyRangeNumWit K B) → F) (t : Fin (K * K + 2)) :
    rHashIn K B rc t ⬝ᵥ RankOneCS.fullVec ![α_self, γ, H_pub] w =
      (if ht : 0 < t.1 then extractRangeSt w ⟨t.1 - 1, by omega⟩ else 0) +
        hashMsg (extractRangeA w) γ (extractRangeKey w) t + rc t := by
  dsimp only [rHashIn]
  rw [add_dotProduct, add_dotProduct, rHashMsg_dot, single_dot_range]
  simp only [rConst, RankOneCS.fullVec_zero, mul_one]
  congr 2
  split_ifs with ht
  · simp [rWit, extractRangeSt]
  · simp

private lemma range_sponge_eq_state {F : Type*} [CommRing F] {K B : ℕ}
    (rc : Fin (K * K + 2) → F) (γ : F) (w : Fin (choleskyRangeNumWit K B) → F)
    (hsq : ∀ t : Fin (K * K + 2),
      ((if ht : 0 < t.1 then extractRangeSt w ⟨t.1 - 1, by omega⟩ else 0) +
          hashMsg (extractRangeA w) γ (extractRangeKey w) t + rc t) *
        ((if ht : 0 < t.1 then extractRangeSt w ⟨t.1 - 1, by omega⟩ else 0) +
          hashMsg (extractRangeA w) γ (extractRangeKey w) t + rc t) = extractRangeSq w t)
    (hst : ∀ t : Fin (K * K + 2),
      extractRangeSq w t *
        ((if ht : 0 < t.1 then extractRangeSt w ⟨t.1 - 1, by omega⟩ else 0) +
          hashMsg (extractRangeA w) γ (extractRangeKey w) t + rc t) = extractRangeSt w t) :
    ∀ (n : ℕ) (hn : n < K * K + 2),
      extractRangeSt w ⟨n, hn⟩ =
        spongeState rc (hashMsg (extractRangeA w) γ (extractRangeKey w)) (n + 1) := by
  intro n
  induction n with
  | zero =>
    intro hn
    have h1 := hsq ⟨0, hn⟩
    have h2 := hst ⟨0, hn⟩
    simp only [lt_self_iff_false, ↓reduceDIte, zero_add] at h1 h2
    rw [spongeState_succ_of_lt _ _ hn, spongeState_zero, zero_add, ← h2, ← h1]
    ring
  | succ m ih =>
    intro hn
    have hm : m < K * K + 2 := by omega
    have h1 := hsq ⟨m + 1, hn⟩
    have h2 := hst ⟨m + 1, hn⟩
    have hpos : 0 < m + 1 := Nat.succ_pos m
    simp only [hpos, ↓reduceDIte, Nat.add_sub_cancel] at h1 h2
    rw [ih hm] at h1 h2
    rw [spongeState_succ_of_lt _ _ hn, ← h2, ← h1]
    ring

/-- Exact characterization of `choleskyRangeR1CS` satisfaction over any field `F`. -/
theorem choleskyRangeR1CS_satisfies_iff {F : Type*} [Field F] {K B scale : ℕ}
    (rc : Fin (K * K + 2) → F) (α_self γ H_pub : F) (w : Fin (choleskyRangeNumWit K B) → F) :
    (choleskyRangeR1CS K B scale rc).Satisfies ![α_self, γ, H_pub] w ↔
      (∀ r : Fin B,
        extractRangeAlphaBit w r * extractRangeAlphaBit w r = extractRangeAlphaBit w r) ∧
      (1 + ∑ r : Fin B, (2 : F) ^ r.1 * extractRangeAlphaBit w r = α_self) ∧
      (∀ r : Fin B,
        extractRangeGammaBit w r * extractRangeGammaBit w r = extractRangeGammaBit w r) ∧
      (∑ r : Fin B, (2 : F) ^ r.1 * extractRangeGammaBit w r = γ) ∧
      (∀ r : Fin B, extractRangeQBit w r * extractRangeQBit w r = extractRangeQBit w r) ∧
      (1 + ∑ r : Fin B, (2 : F) ^ r.1 * extractRangeQBit w r = extractRangeQ w) ∧
      (∀ k r, extractRangeDBit w k r * extractRangeDBit w k r = extractRangeDBit w k r) ∧
      (∀ k, 1 + ∑ r : Fin B, (2 : F) ^ r.1 * extractRangeDBit w k r = extractRangeD w k) ∧
      (∀ i j r, extractRangeABit w i j r * extractRangeABit w i j r = extractRangeABit w i j r) ∧
      (∀ i j, ∑ r : Fin B, (2 : F) ^ r.1 * extractRangeABit w i j r = extractRangeA w i j) ∧
      (∀ i, extractRangeA w i i = 0) ∧
      (∀ i, ∑ j : Fin K, extractRangeA w i j = (scale : F)) ∧
      (extractRangeL w).IsLowerTriangular ∧
      (∀ i r,
        extractRangeLDiagBit w i r * extractRangeLDiagBit w i r = extractRangeLDiagBit w i r) ∧
      (∀ i, 1 + ∑ r : Fin B, (2 : F) ^ r.1 * extractRangeLDiagBit w i r = extractRangeL w i i) ∧
      (∀ i j r, extractRangeLBit w i j r * extractRangeLBit w i j r = extractRangeLBit w i j r) ∧
      (∀ i j, j < i →
        ∑ r : Fin (B + 1), (2 : F) ^ r.1 * extractRangeLBit w i j r =
          extractRangeL w i j + (2 : F) ^ B) ∧
      (∀ i j, extractRangeS w i j =
        (if i = j then 2 * (scale : F) * α_self else 0) +
          γ * (extractRangeA w i j + extractRangeA w j i)) ∧
      (∀ i k, extractRangeLD w i k = extractRangeL w i k * extractRangeD w k) ∧
      (∀ i j k, extractRangeP w i j k = extractRangeLD w i k * extractRangeL w j k) ∧
      (∀ i j, extractRangeQ w * extractRangeS w i j = ∑ k : Fin K, extractRangeP w i j k) ∧
      cubicSpongeHash rc (extractRangeA w) γ (extractRangeKey w) = H_pub ∧
      (∀ t : Fin (K * K + 2), extractRangeSq w t =
        (spongeState rc (hashMsg (extractRangeA w) γ (extractRangeKey w)) t.1 +
          hashMsg (extractRangeA w) γ (extractRangeKey w) t + rc t) ^ 2) ∧
      (∀ t : Fin (K * K + 2), extractRangeSt w t =
        spongeState rc (hashMsg (extractRangeA w) γ (extractRangeKey w)) (t.1 + 1)) := by
  let x : Fin 3 → F := ![α_self, γ, H_pub]
  let z := RankOneCS.fullVec x w
  have hrow : (choleskyRangeR1CS K B scale rc).Satisfies x w ↔
      ∀ row : RangeRow K B,
        (rRowU K B rc row ⬝ᵥ z) * (rRowV K B scale rc row ⬝ᵥ z) =
          rRowW K B scale row ⬝ᵥ z := by
    rw [RankOneCS.satisfies_iff]
    constructor
    · intro h row; simpa [choleskyRangeR1CS, Matrix.mulVec, z] using h (rangeRowEquiv K B row)
    · intro h q; simpa [choleskyRangeR1CS, Matrix.mulVec, z] using h ((rangeRowEquiv K B).symm q)
  rw [hrow]
  have hall : (∀ row : RangeRow K B,
      (rRowU K B rc row ⬝ᵥ z) * (rRowV K B scale rc row ⬝ᵥ z) =
        rRowW K B scale row ⬝ᵥ z) ↔
      (∀ r : Fin B,
        extractRangeAlphaBit w r * extractRangeAlphaBit w r = extractRangeAlphaBit w r) ∧
      (1 + ∑ r : Fin B, (2 : F) ^ r.1 * extractRangeAlphaBit w r = α_self) ∧
      (∀ r : Fin B,
        extractRangeGammaBit w r * extractRangeGammaBit w r = extractRangeGammaBit w r) ∧
      (∑ r : Fin B, (2 : F) ^ r.1 * extractRangeGammaBit w r = γ) ∧
      (∀ r : Fin B, extractRangeQBit w r * extractRangeQBit w r = extractRangeQBit w r) ∧
      (1 + ∑ r : Fin B, (2 : F) ^ r.1 * extractRangeQBit w r = extractRangeQ w) ∧
      (∀ k r, extractRangeDBit w k r * extractRangeDBit w k r = extractRangeDBit w k r) ∧
      (∀ k, 1 + ∑ r : Fin B, (2 : F) ^ r.1 * extractRangeDBit w k r = extractRangeD w k) ∧
      (∀ i j r, extractRangeABit w i j r * extractRangeABit w i j r = extractRangeABit w i j r) ∧
      (∀ i j, ∑ r : Fin B, (2 : F) ^ r.1 * extractRangeABit w i j r = extractRangeA w i j) ∧
      (∀ i, extractRangeA w i i = 0) ∧
      (∀ i, ∑ j : Fin K, extractRangeA w i j = (scale : F)) ∧
      (∀ i j, i < j → extractRangeL w i j = 0) ∧
      (∀ i r,
        extractRangeLDiagBit w i r * extractRangeLDiagBit w i r = extractRangeLDiagBit w i r) ∧
      (∀ i, 1 + ∑ r : Fin B, (2 : F) ^ r.1 * extractRangeLDiagBit w i r = extractRangeL w i i) ∧
      (∀ i j r, extractRangeLBit w i j r * extractRangeLBit w i j r = extractRangeLBit w i j r) ∧
      (∀ i j, j < i →
        ∑ r : Fin (B + 1), (2 : F) ^ r.1 * extractRangeLBit w i j r =
          extractRangeL w i j + (2 : F) ^ B) ∧
      (∀ i j, γ * (extractRangeA w i j + extractRangeA w j i) =
        extractRangeS w i j - (if i = j then 2 * (scale : F) * α_self else 0)) ∧
      (∀ i k, extractRangeL w i k * extractRangeD w k = extractRangeLD w i k) ∧
      (∀ i j k, extractRangeLD w i k * extractRangeL w j k = extractRangeP w i j k) ∧
      (∀ i j, extractRangeQ w * extractRangeS w i j = ∑ k : Fin K, extractRangeP w i j k) ∧
      (∀ t : Fin (K * K + 2),
        ((if ht : 0 < t.1 then extractRangeSt w ⟨t.1 - 1, by omega⟩ else 0) +
            hashMsg (extractRangeA w) γ (extractRangeKey w) t + rc t) *
          ((if ht : 0 < t.1 then extractRangeSt w ⟨t.1 - 1, by omega⟩ else 0) +
            hashMsg (extractRangeA w) γ (extractRangeKey w) t + rc t) = extractRangeSq w t) ∧
      (∀ t : Fin (K * K + 2),
        extractRangeSq w t *
          ((if ht : 0 < t.1 then extractRangeSt w ⟨t.1 - 1, by omega⟩ else 0) +
            hashMsg (extractRangeA w) γ (extractRangeKey w) t + rc t) = extractRangeSt w t) ∧
      extractRangeSt w ⟨K * K + 1, by omega⟩ = H_pub := by
    have hsplit : (∀ row : RangeRow K B,
        (rRowU K B rc row ⬝ᵥ z) * (rRowV K B scale rc row ⬝ᵥ z) = rRowW K B scale row ⬝ᵥ z) ↔
        (∀ r, (rRowU K B rc (.alphaBit r) ⬝ᵥ z) * (rRowV K B scale rc (.alphaBit r) ⬝ᵥ z) =
          rRowW K B scale (.alphaBit r) ⬝ᵥ z) ∧
        ((rRowU K B rc .alphaRec ⬝ᵥ z) * (rRowV K B scale rc .alphaRec ⬝ᵥ z) =
          rRowW K B scale .alphaRec ⬝ᵥ z) ∧
        (∀ r, (rRowU K B rc (.gammaBit r) ⬝ᵥ z) * (rRowV K B scale rc (.gammaBit r) ⬝ᵥ z) =
          rRowW K B scale (.gammaBit r) ⬝ᵥ z) ∧
        ((rRowU K B rc .gammaRec ⬝ᵥ z) * (rRowV K B scale rc .gammaRec ⬝ᵥ z) =
          rRowW K B scale .gammaRec ⬝ᵥ z) ∧
        (∀ r, (rRowU K B rc (.qBit r) ⬝ᵥ z) * (rRowV K B scale rc (.qBit r) ⬝ᵥ z) =
          rRowW K B scale (.qBit r) ⬝ᵥ z) ∧
        ((rRowU K B rc .qRec ⬝ᵥ z) * (rRowV K B scale rc .qRec ⬝ᵥ z) =
          rRowW K B scale .qRec ⬝ᵥ z) ∧
        (∀ k r, (rRowU K B rc (.dBit k r) ⬝ᵥ z) * (rRowV K B scale rc (.dBit k r) ⬝ᵥ z) =
          rRowW K B scale (.dBit k r) ⬝ᵥ z) ∧
        (∀ k, (rRowU K B rc (.dRec k) ⬝ᵥ z) * (rRowV K B scale rc (.dRec k) ⬝ᵥ z) =
          rRowW K B scale (.dRec k) ⬝ᵥ z) ∧
        (∀ i j r, (rRowU K B rc (.ABit i j r) ⬝ᵥ z) * (rRowV K B scale rc (.ABit i j r) ⬝ᵥ z) =
          rRowW K B scale (.ABit i j r) ⬝ᵥ z) ∧
        (∀ i j, (rRowU K B rc (.ARec i j) ⬝ᵥ z) * (rRowV K B scale rc (.ARec i j) ⬝ᵥ z) =
          rRowW K B scale (.ARec i j) ⬝ᵥ z) ∧
        (∀ i, (rRowU K B rc (.ADiag i) ⬝ᵥ z) * (rRowV K B scale rc (.ADiag i) ⬝ᵥ z) =
          rRowW K B scale (.ADiag i) ⬝ᵥ z) ∧
        (∀ i, (rRowU K B rc (.ARow i) ⬝ᵥ z) * (rRowV K B scale rc (.ARow i) ⬝ᵥ z) =
          rRowW K B scale (.ARow i) ⬝ᵥ z) ∧
        (∀ i j, (rRowU K B rc (.LUpper i j) ⬝ᵥ z) * (rRowV K B scale rc (.LUpper i j) ⬝ᵥ z) =
          rRowW K B scale (.LUpper i j) ⬝ᵥ z) ∧
        (∀ i r, (rRowU K B rc (.LDiagBit i r) ⬝ᵥ z) *
          (rRowV K B scale rc (.LDiagBit i r) ⬝ᵥ z) = rRowW K B scale (.LDiagBit i r) ⬝ᵥ z) ∧
        (∀ i, (rRowU K B rc (.LDiagRec i) ⬝ᵥ z) * (rRowV K B scale rc (.LDiagRec i) ⬝ᵥ z) =
          rRowW K B scale (.LDiagRec i) ⬝ᵥ z) ∧
        (∀ i j r, (rRowU K B rc (.LBit i j r) ⬝ᵥ z) * (rRowV K B scale rc (.LBit i j r) ⬝ᵥ z) =
          rRowW K B scale (.LBit i j r) ⬝ᵥ z) ∧
        (∀ i j, (rRowU K B rc (.LRec i j) ⬝ᵥ z) * (rRowV K B scale rc (.LRec i j) ⬝ᵥ z) =
          rRowW K B scale (.LRec i j) ⬝ᵥ z) ∧
        (∀ i j, (rRowU K B rc (.S i j) ⬝ᵥ z) * (rRowV K B scale rc (.S i j) ⬝ᵥ z) =
          rRowW K B scale (.S i j) ⬝ᵥ z) ∧
        (∀ i k, (rRowU K B rc (.LD i k) ⬝ᵥ z) * (rRowV K B scale rc (.LD i k) ⬝ᵥ z) =
          rRowW K B scale (.LD i k) ⬝ᵥ z) ∧
        (∀ i j k, (rRowU K B rc (.P i j k) ⬝ᵥ z) * (rRowV K B scale rc (.P i j k) ⬝ᵥ z) =
          rRowW K B scale (.P i j k) ⬝ᵥ z) ∧
        (∀ i j, (rRowU K B rc (.eq i j) ⬝ᵥ z) * (rRowV K B scale rc (.eq i j) ⬝ᵥ z) =
          rRowW K B scale (.eq i j) ⬝ᵥ z) ∧
        (∀ t, (rRowU K B rc (.sq t) ⬝ᵥ z) * (rRowV K B scale rc (.sq t) ⬝ᵥ z) =
          rRowW K B scale (.sq t) ⬝ᵥ z) ∧
        (∀ t, (rRowU K B rc (.st t) ⬝ᵥ z) * (rRowV K B scale rc (.st t) ⬝ᵥ z) =
          rRowW K B scale (.st t) ⬝ᵥ z) ∧
        ((rRowU K B rc .out ⬝ᵥ z) * (rRowV K B scale rc .out ⬝ᵥ z) =
          rRowW K B scale .out ⬝ᵥ z) := by
      constructor
      · intro h; refine ⟨fun _ ↦ h _, h _, fun _ ↦ h _, h _, fun _ ↦ h _, h _, fun _ _ ↦ h _,
          fun _ ↦ h _, fun _ _ _ ↦ h _, fun _ _ ↦ h _, fun _ ↦ h _, fun _ ↦ h _, fun _ _ ↦ h _,
          fun _ _ ↦ h _, fun _ ↦ h _, fun _ _ _ ↦ h _, fun _ _ ↦ h _, fun _ _ ↦ h _, fun _ _ ↦ h _,
          fun _ _ _ ↦ h _, fun _ _ ↦ h _, fun _ ↦ h _, fun _ ↦ h _, h _⟩
      · rintro ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18,
          h19, h20, h21, h22, h23, h24⟩ row
        cases row with
        | alphaBit r => exact h1 r
        | alphaRec => exact h2
        | gammaBit r => exact h3 r
        | gammaRec => exact h4
        | qBit r => exact h5 r
        | qRec => exact h6
        | dBit k r => exact h7 k r
        | dRec k => exact h8 k
        | ABit i j r => exact h9 i j r
        | ARec i j => exact h10 i j
        | ADiag i => exact h11 i
        | ARow i => exact h12 i
        | LUpper i j => exact h13 i j
        | LDiagBit i r => exact h14 i r
        | LDiagRec i => exact h15 i
        | LBit i j r => exact h16 i j r
        | LRec i j => exact h17 i j
        | S i j => exact h18 i j
        | LD i k => exact h19 i k
        | P i j k => exact h20 i j k
        | eq i j => exact h21 i j
        | sq t => exact h22 t
        | st t => exact h23 t
        | out => exact h24
    rw [hsplit]
    refine and_congr (forall_congr' fun r ↦ by
        simp [rRowU, rRowV, rRowW, rWit, z, extractRangeAlphaBit])
      (and_congr (by
        simp [rRowU, rRowV, rRowW, rConst, rAlpha, rWit, x, z, add_dotProduct, sum_dotProduct,
          extractRangeAlphaBit])
      (and_congr (forall_congr' fun r ↦ by
        simp [rRowU, rRowV, rRowW, rWit, z, extractRangeGammaBit])
      (and_congr (by
        simp [rRowU, rRowV, rRowW, rConst, rGamma, rWit, x, z, sum_dotProduct,
          extractRangeGammaBit])
      (and_congr (forall_congr' fun r ↦ by
        simp [rRowU, rRowV, rRowW, rWit, z, extractRangeQBit])
      (and_congr (by
        simp [rRowU, rRowV, rRowW, rConst, rWit, x, z, add_dotProduct, sum_dotProduct,
          extractRangeQBit, extractRangeQ])
      (and_congr (forall₂_congr fun k r ↦ by
        simp [rRowU, rRowV, rRowW, rWit, z, extractRangeDBit])
      (and_congr (forall_congr' fun k ↦ by
        simp [rRowU, rRowV, rRowW, rConst, rWit, x, z, add_dotProduct, sum_dotProduct,
          extractRangeDBit, extractRangeD])
      (and_congr (forall₃_congr fun i j r ↦ by
        simp [rRowU, rRowV, rRowW, rWit, z, extractRangeABit])
      (and_congr (forall₂_congr fun i j ↦ by
        simp [rRowU, rRowV, rRowW, rConst, rWit, x, z, sum_dotProduct,
          extractRangeABit, extractRangeA])
      (and_congr (forall_congr' fun i ↦ by
        simp [rRowU, rRowV, rRowW, rConst, rWit, x, z, extractRangeA])
      (and_congr (forall_congr' fun i ↦ by
        simp [rRowU, rRowV, rRowW, rConst, rWit, x, z, sum_dotProduct,
          extractRangeA])
      (and_congr (by
        constructor
        · intro h i j hij; simpa [rRowU, rRowV, rRowW, hij, rConst, rWit, z,
            extractRangeL] using h i j
        · intro h i j; dsimp only [rRowU, rRowV, rRowW]; split_ifs with hij
          · simpa [rConst, rWit, z, extractRangeL] using h i j hij
          · simp)
      (and_congr (forall₂_congr fun i r ↦ by
        simp [rRowU, rRowV, rRowW, rWit, z, extractRangeLDiagBit])
      (and_congr (forall_congr' fun i ↦ by
        simp [rRowU, rRowV, rRowW, rConst, rWit, x, z, add_dotProduct, sum_dotProduct,
          extractRangeLDiagBit, extractRangeL])
      (and_congr (forall₃_congr fun i j r ↦ by
        simp [rRowU, rRowV, rRowW, rWit, z, extractRangeLBit])
      (and_congr (by
        constructor
        · intro h i j hij; simpa [rRowU, rRowV, rRowW, hij, rConst, rWit, x, z,
            sum_dotProduct, add_dotProduct, extractRangeLBit, extractRangeL] using h i j
        · intro h i j; dsimp only [rRowU, rRowV, rRowW]; split_ifs with hij
          · simpa [rConst, rWit, x, z, sum_dotProduct, add_dotProduct,
              extractRangeLBit, extractRangeL] using h i j hij
          · simp)
      (and_congr (forall₂_congr fun i j ↦ by
        dsimp only [rRowU, rRowV, rRowW]
        rw [add_dotProduct, sub_dotProduct, single_dot_range, single_dot_range, single_dot_range]
        by_cases heq : i = j <;>
          simp [heq, rGamma, rAlpha, rWit, x, z, extractRangeA, extractRangeS])
      (and_congr (forall₂_congr fun i k ↦ by
        simp [rRowU, rRowV, rRowW, rWit, z, extractRangeL, extractRangeD, extractRangeLD])
      (and_congr (forall₃_congr fun i j k ↦ by
        simp [rRowU, rRowV, rRowW, rWit, z, extractRangeLD, extractRangeL, extractRangeP])
      (and_congr (forall₂_congr fun i j ↦ by
        dsimp only [rRowU, rRowV, rRowW]; rw [sum_dotProduct]
        simp [rWit, z, extractRangeQ, extractRangeS, extractRangeP])
      (and_congr (forall_congr' fun t ↦ by
        dsimp only [rRowU, rRowV, rRowW]; rw [rHashIn_dot, single_dot_range]
        simp [rWit, extractRangeSq])
      (and_congr (forall_congr' fun t ↦ by
        dsimp only [rRowU, rRowV, rRowW]; rw [rHashIn_dot, single_dot_range, single_dot_range]
        simp [rWit, extractRangeSq, extractRangeSt])
      (by
        simp [rRowU, rRowV, rRowW, rConst, rHash, rWit, x, z,
          extractRangeSt])))))))))))))))))))))))
  rw [hall]
  constructor
  · rintro ⟨haB, haR, hgB, hgR, hqB, hqR, hdB, hdR, hAB, hAR, hAD, hARow, hLU, hLDB, hLDR, hLB,
      hLR, hS, hLD, hP, hEq, hsq, hst, hout⟩
    have hst_all := range_sponge_eq_state rc γ w hsq hst
    have hhash : cubicSpongeHash rc (extractRangeA w) γ (extractRangeKey w) = H_pub := by
      rw [cubicSpongeHash_def, ← hout]
      exact (hst_all (K * K + 1) (by omega)).symm
    have hS' (i j : Fin K) : extractRangeS w i j =
        (if i = j then 2 * (scale : F) * α_self else 0) +
          γ * (extractRangeA w i j + extractRangeA w j i) := by
      linear_combination -(hS i j)
    have hsq_all : ∀ t : Fin (K * K + 2), extractRangeSq w t =
        (spongeState rc (hashMsg (extractRangeA w) γ (extractRangeKey w)) t.1 +
          hashMsg (extractRangeA w) γ (extractRangeKey w) t + rc t) ^ 2 := fun t ↦ by
      rw [← hsq t, sq]
      have hprev : (if ht : 0 < t.1 then extractRangeSt w ⟨t.1 - 1, by omega⟩ else 0) =
          spongeState rc (hashMsg (extractRangeA w) γ (extractRangeKey w)) t.1 := by
        split_ifs with ht
        · have hs := hst_all (t.1 - 1) (by omega)
          have hadd : t.1 - 1 + 1 = t.1 := by omega
          rwa [hadd] at hs
        · have ht0 : t.1 = 0 := by omega
          rw [ht0, spongeState_zero]
      rw [hprev]
    exact ⟨haB, haR, hgB, hgR, hqB, hqR, hdB, hdR, hAB, hAR, hAD, hARow, hLU, hLDB, hLDR, hLB,
      hLR, hS', fun i k ↦ (hLD i k).symm, fun i j k ↦ (hP i j k).symm, hEq, hhash, hsq_all,
      fun t ↦ hst_all t.1 t.2⟩
  · rintro ⟨haB, haR, hgB, hgR, hqB, hqR, hdB, hdR, hAB, hAR, hAD, hARow, hLU, hLDB, hLDR, hLB,
      hLR, hS, hLD, hP, hEq, hhash, hsq, hst⟩
    have hprev : ∀ t : Fin (K * K + 2),
        (if ht : 0 < t.1 then extractRangeSt w ⟨t.1 - 1, by omega⟩ else 0) =
          spongeState rc (hashMsg (extractRangeA w) γ (extractRangeKey w)) t.1 := fun t ↦ by
      split_ifs with ht
      · rw [hst ⟨t.1 - 1, by omega⟩]; congr 1; dsimp; omega
      · have ht0 : t.1 = 0 := by omega
        rw [ht0, spongeState_zero]
    refine ⟨haB, haR, hgB, hgR, hqB, hqR, hdB, hdR, hAB, hAR, hAD, hARow, fun i j hij ↦ hLU hij,
      hLDB, hLDR, hLB, hLR, fun i j ↦ by linear_combination -(hS i j),
      fun i k ↦ (hLD i k).symm, fun i j k ↦ (hP i j k).symm, hEq,
      fun t ↦ by rw [hsq t, sq, hprev t],
      fun t ↦ by rw [hsq t, hst t, spongeState_succ_of_lt _ _ t.2, hprev t]; ring,
      by rw [hst ⟨K * K + 1, by omega⟩, ← cubicSpongeHash_def, hhash]⟩

/-- Canonical witness satisfaction theorem for `choleskyRangeR1CS` over any field `F`. -/
theorem choleskyRangeR1CS_satisfies_witness {F : Type*} [Field F] {K B scale : ℕ}
    (rc : Fin (K * K + 2) → F) {A_int L_int : Matrix (Fin K) (Fin K) ℤ}
    {d_int : Fin K → ℤ} {q_int α_int γ_int : ℤ} {key H_pub : F}
    (hα_lo : 1 ≤ α_int) (hα_hi : α_int ≤ (2 ^ B : ℤ))
    (hγ_lo : 0 ≤ γ_int) (hγ_hi : γ_int < (2 ^ B : ℤ))
    (hq_lo : 1 ≤ q_int) (hq_hi : q_int ≤ (2 ^ B : ℤ))
    (hd_lo : ∀ k, 1 ≤ d_int k) (hd_hi : ∀ k, d_int k ≤ (2 ^ B : ℤ))
    (hA_lo : ∀ i j, 0 ≤ A_int i j) (hA_hi : ∀ i j, A_int i j < (2 ^ B : ℤ))
    (hA_diag : ∀ i, A_int i i = 0) (hA_row : ∀ i, ∑ j : Fin K, A_int i j = (scale : ℤ))
    (hL_tri : L_int.IsLowerTriangular)
    (hL_diag_lo : ∀ i, 1 ≤ L_int i i) (hL_diag_hi : ∀ i, L_int i i ≤ (2 ^ B : ℤ))
    (hL_lo : ∀ i j, j < i → -(2 ^ B : ℤ) ≤ L_int i j)
    (hL_hi : ∀ i j, j < i → L_int i j < (2 ^ B : ℤ))
    (hldlt : L_int * Matrix.diagonal d_int * L_intᵀ =
      q_int • ((2 * (scale : ℤ) * α_int) • 1 + γ_int • (A_int + A_intᵀ)))
    (hhash : cubicSpongeHash rc (A_int.map Int.cast) (γ_int : F) key = H_pub) :
    (choleskyRangeR1CS K B scale rc).Satisfies ![(α_int : F), (γ_int : F), H_pub]
      (choleskyRangeWitness scale rc A_int L_int d_int q_int α_int γ_int key) := by
  rw [choleskyRangeR1CS_satisfies_iff]
  have hnat_rec : ∀ (n_int : ℤ) (hn0 : 0 ≤ n_int) (hn : n_int < (2 ^ B : ℤ)),
      (∀ r : Fin B, bitOfNat (F := F) n_int.natAbs r.1 * bitOfNat n_int.natAbs r.1 =
        bitOfNat n_int.natAbs r.1) ∧
      ∑ r : Fin B, (2 : F) ^ r.1 * bitOfNat (F := F) n_int.natAbs r.1 = (n_int : F) := by
    intro n_int hn0 hn
    have hlt : n_int.natAbs < 2 ^ B := by zify [hn0]; simpa [abs_of_nonneg hn0] using hn
    have hsp := bitOfNat_spec (F := F) hlt
    refine ⟨hsp.1, hsp.2.trans ?_⟩
    rw [← Int.cast_natCast, Int.ofNat_natAbs_of_nonneg hn0]
  have hpos_rec : ∀ (n_int : ℤ) (hn1 : 1 ≤ n_int) (hn : n_int ≤ (2 ^ B : ℤ)),
      (∀ r : Fin B, bitOfNat (F := F) (n_int - 1).natAbs r.1 *
        bitOfNat (n_int - 1).natAbs r.1 = bitOfNat (n_int - 1).natAbs r.1) ∧
      1 + ∑ r : Fin B, (2 : F) ^ r.1 * bitOfNat (F := F) (n_int - 1).natAbs r.1 = (n_int : F) := by
    intro n_int hn1 hn
    have hr := hnat_rec (n_int - 1) (by linarith) (by linarith)
    refine ⟨hr.1, ?_⟩
    rw [hr.2]; push_cast; ring
  have hα := hpos_rec α_int hα_lo hα_hi
  have hγ := hnat_rec γ_int hγ_lo hγ_hi
  have hq := hpos_rec q_int hq_lo hq_hi
  have hd := fun k ↦ hpos_rec (d_int k) (hd_lo k) (hd_hi k)
  have hA := fun i j ↦ hnat_rec (A_int i j) (hA_lo i j) (hA_hi i j)
  have hLD := fun i ↦ hpos_rec (L_int i i) (hL_diag_lo i) (hL_diag_hi i)
  have hLsig (i j : Fin K) (hij : j < i) :
      (∀ r : Fin (B + 1), bitOfNat (F := F) (L_int i j + (2 ^ B : ℤ)).natAbs r.1 *
        bitOfNat (L_int i j + (2 ^ B : ℤ)).natAbs r.1 =
          bitOfNat (L_int i j + (2 ^ B : ℤ)).natAbs r.1) ∧
      ∑ r : Fin (B + 1), (2 : F) ^ r.1 * bitOfNat (F := F) (L_int i j + (2 ^ B : ℤ)).natAbs r.1 =
        (L_int i j : F) + (2 : F) ^ B := by
    have hn0 : 0 ≤ L_int i j + (2 ^ B : ℤ) := by linarith [hL_lo i j hij]
    have hlt : (L_int i j + (2 ^ B : ℤ)).natAbs < 2 ^ (B + 1) := by
      zify [hn0]; rw [pow_succ', abs_of_nonneg hn0]; linarith [hL_hi i j hij]
    have hsp := bitOfNat_spec (F := F) hlt
    refine ⟨hsp.1, hsp.2.trans ?_⟩
    rw [← Int.cast_natCast, Int.ofNat_natAbs_of_nonneg hn0]; push_cast; ring
  refine ⟨fun r ↦ by simp [extractRangeAlphaBit, choleskyRangeWitness, hα.1 r],
    by simpa [extractRangeAlphaBit, choleskyRangeWitness] using hα.2,
    fun r ↦ by simp [extractRangeGammaBit, choleskyRangeWitness, hγ.1 r],
    by simpa [extractRangeGammaBit, choleskyRangeWitness] using hγ.2,
    fun r ↦ by simp [extractRangeQBit, choleskyRangeWitness, hq.1 r],
    by simpa [extractRangeQ, extractRangeQBit, choleskyRangeWitness] using hq.2,
    fun k r ↦ by simp [extractRangeDBit, choleskyRangeWitness, (hd k).1 r],
    fun k ↦ by simpa [extractRangeD, extractRangeDBit, choleskyRangeWitness] using (hd k).2,
    fun i j r ↦ by simp [extractRangeABit, choleskyRangeWitness, (hA i j).1 r],
    fun i j ↦ by simpa [extractRangeA, extractRangeABit, choleskyRangeWitness] using (hA i j).2,
    fun i ↦ by simp [extractRangeA, choleskyRangeWitness, hA_diag i],
    fun i ↦ by
      have hr := congr_arg (Int.cast : ℤ → F) (hA_row i)
      push_cast at hr
      simpa [extractRangeA, choleskyRangeWitness] using hr,
    fun i j hij ↦ by simp [extractRangeL, choleskyRangeWitness, hL_tri hij],
    fun i r ↦ by simp [extractRangeLDiagBit, choleskyRangeWitness, (hLD i).1 r],
    fun i ↦ by simpa [extractRangeL, extractRangeLDiagBit, choleskyRangeWitness] using (hLD i).2,
    fun i j r ↦ by
      dsimp only [extractRangeLBit, choleskyRangeWitness]
      rw [Equiv.symm_apply_apply]
      dsimp only
      by_cases hij : j < i
      · simp [hij, (hLsig i j hij).1 r]
      · simp [hij],
    fun i j hij ↦ by
      simpa [extractRangeL, extractRangeLBit, choleskyRangeWitness, hij] using (hLsig i j hij).2,
    fun i j ↦ by
      simp only [extractRangeS, extractRangeA, Matrix.of_apply, choleskyRangeWitness,
        Equiv.symm_apply_apply],
    fun i k ↦ by simp [extractRangeLD, extractRangeL, extractRangeD, choleskyRangeWitness],
    fun i j k ↦ by simp [extractRangeP, extractRangeLD, extractRangeL, choleskyRangeWitness],
    fun i j ↦ by
      have heq := congr_arg (Int.cast : ℤ → F) (congr_fun₂ hldlt i j)
      rw [Matrix.mul_apply] at heq
      simp only [Matrix.mul_diagonal, Matrix.transpose_apply, Matrix.smul_apply,
        Matrix.add_apply, Matrix.one_apply, smul_eq_mul, mul_ite, mul_one, mul_zero,
        Int.cast_sum, Int.cast_mul, Int.cast_add, Int.cast_ite, Int.cast_zero, Int.cast_ofNat,
        Int.cast_natCast] at heq
      simp only [extractRangeQ, extractRangeS, extractRangeP, Matrix.of_apply,
        choleskyRangeWitness, Equiv.symm_apply_apply]
      linear_combination -heq,
    by rw [extractRangeA_witness, extractRangeKey_witness]; exact hhash,
    fun t ↦ by
      rw [extractRangeA_witness, extractRangeKey_witness]
      simp [extractRangeSq, choleskyRangeWitness],
    fun t ↦ by
      rw [extractRangeA_witness, extractRangeKey_witness]
      simp [extractRangeSt, choleskyRangeWitness]⟩

/-! ### Section 4: Unconditional `ZMod p` Lifting and Uniform Completeness -/

/-- Prime magnitude bound guaranteeing zero modular wraparound in `choleskyRangeR1CS K B scale`
over `ZMod p`. -/
def PrimeBound (K B scale p : ℕ) : Prop :=
  (K + 2) * 2 ^ (3 * B) + 2 * scale * 2 ^ (2 * B) < p

theorem primeBound_def (K B scale p : ℕ) :
    PrimeBound K B scale p = ((K + 2) * 2 ^ (3 * B) + 2 * scale * 2 ^ (2 * B) < p) := by rfl

/-- **Unconditional prime-field to real spectral lifting (`zmod_choleskyRange_lift`)**:
from R1CS satisfaction `(choleskyRangeR1CS K B scale rc).Satisfies ![α_p, γ_p, H_pub] w` over
`ZMod p` alone (for `2 ≤ K`, `0 < scale`, and `PrimeBound K B scale p`), without any external
bounds or admissibility oracle hypotheses, `extractRangeA w` lifts to an integer matrix `A_int`
whose rescaling `A_real = scale⁻¹ • A_int` is admissible, `0 < α_real`, `0 ≤ γ_real`,
`(α_real • 1 + γ_real • symPart A_real).PosDef`, and `γ_real < gammaCert α_real A_real`. -/
theorem zmod_choleskyRange_lift {p K B scale : ℕ} [Fact (Nat.Prime p)]
    (hK : 2 ≤ K) (hscale : 0 < scale) (hp : PrimeBound K B scale p)
    (rc : Fin (K * K + 2) → ZMod p) {α_p γ_p H_pub : ZMod p}
    {w : Fin (choleskyRangeNumWit K B) → ZMod p}
    (hSat : (choleskyRangeR1CS K B scale rc).Satisfies ![α_p, γ_p, H_pub] w) :
    let α_int : ℤ := (ZMod.val α_p : ℤ)
    let γ_int : ℤ := (ZMod.val γ_p : ℤ)
    ∃ A_int : Matrix (Fin K) (Fin K) ℤ,
      let α_real : ℝ := (α_int : ℝ) / (scale : ℝ)
      let γ_real : ℝ := (γ_int : ℝ) / (scale : ℝ)
      let A_real : Matrix (Fin K) (Fin K) ℝ := (scale : ℝ)⁻¹ • A_int.map (Int.cast : ℤ → ℝ)
      (1 ≤ α_int ∧ α_int ≤ (2 ^ B : ℤ)) ∧
      (0 ≤ γ_int ∧ γ_int < (2 ^ B : ℤ)) ∧
      (∀ i j, 0 ≤ A_int i j ∧ A_int i j < (2 ^ B : ℤ)) ∧
      (∀ i, A_int i i = 0) ∧
      (∀ i, ∑ j : Fin K, A_int i j = (scale : ℤ)) ∧
      A_int.map (Int.cast : ℤ → ZMod p) = extractRangeA w ∧
      0 < α_real ∧ 0 ≤ γ_real ∧
      IsAdmissibleAdjacency A_real ∧
      (α_real • (1 : Matrix (Fin K) (Fin K) ℝ) + γ_real • symPart A_real).PosDef ∧
      γ_real < gammaCert α_real A_real ∧
      cubicSpongeHash rc (extractRangeA w) γ_p (extractRangeKey w) = H_pub := by
  classical
  have hp_bd : (K + 2) * 2 ^ (3 * B) + 2 * scale * 2 ^ (2 * B) < p := hp
  have h1B : 1 ≤ 2 ^ B := Nat.one_le_two_pow
  have h2B_lt : 2 ^ B < p := by
    calc 2 ^ B ≤ 2 ^ (3 * B) := Nat.pow_le_pow_right (by norm_num) (by omega)
      _ = 1 * 2 ^ (3 * B) := (one_mul _).symm
      _ ≤ (K + 2) * 2 ^ (3 * B) := Nat.mul_le_mul_right _ (by omega)
      _ ≤ (K + 2) * 2 ^ (3 * B) + 2 * scale * 2 ^ (2 * B) := Nat.le_add_right _ _
      _ < p := hp_bd
  have hscale_lt : scale < p := by
    have h1 : 1 ≤ 2 ^ (2 * B) := Nat.one_le_two_pow
    calc scale ≤ 2 * scale * 2 ^ (2 * B) := by nlinarith
      _ ≤ (K + 2) * 2 ^ (3 * B) + 2 * scale * 2 ^ (2 * B) := Nat.le_add_left _ _
      _ < p := hp_bd
  have hK2B_lt : K * 2 ^ B + scale < p := by
    have h1 : 2 ^ B ≤ 2 ^ (3 * B) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h2 : 1 ≤ 2 ^ (2 * B) := Nat.one_le_two_pow
    have hK_le : K * 2 ^ B ≤ (K + 2) * 2 ^ (3 * B) := by nlinarith
    have hs_le : scale ≤ 2 * scale * 2 ^ (2 * B) := by nlinarith
    omega
  obtain ⟨haB, haR, hgB, hgR, hqB, hqR, hdB, hdR, hAB, hAR, hAD, hARow, hLU, hLDB, hLDR, hLB,
      hLR, hS, hLD, hP, hEq, hhash, -⟩ :=
    (choleskyRangeR1CS_satisfies_iff rc α_p γ_p H_pub w).mp hSat
  let α_nat : ℕ := 1 + bitSumNat (extractRangeAlphaBit w)
  have hα_lt : α_nat ≤ 2 ^ B := by
    have := bitSumNat_lt (extractRangeAlphaBit w)
    dsimp [α_nat]; omega
  have hα_lt_p : α_nat < p := lt_of_le_of_lt hα_lt h2B_lt
  have hα_cast : (α_nat : ZMod p) = α_p := by
    dsimp [α_nat]; push_cast; rw [bitSumNat_cast_eq haB, haR]
  have hα_val : ZMod.val α_p = α_nat := by
    rw [← hα_cast, ZMod.val_natCast_of_lt hα_lt_p]
  let γ_nat : ℕ := bitSumNat (extractRangeGammaBit w)
  have hγ_lt : γ_nat < 2 ^ B := bitSumNat_lt (extractRangeGammaBit w)
  have hγ_lt_p : γ_nat < p := lt_trans hγ_lt h2B_lt
  have hγ_cast : (γ_nat : ZMod p) = γ_p := by
    dsimp [γ_nat]; rw [bitSumNat_cast_eq hgB, hgR]
  have hγ_val : ZMod.val γ_p = γ_nat := by
    rw [← hγ_cast, ZMod.val_natCast_of_lt hγ_lt_p]
  let q_int : ℤ := (1 + bitSumNat (extractRangeQBit w) : ℕ)
  have hq_lo : 1 ≤ q_int := by dsimp [q_int]; omega
  have hq_hi : q_int ≤ (2 ^ B : ℤ) := by
    have hq_nat := bitSumNat_lt (extractRangeQBit w)
    dsimp [q_int]; exact_mod_cast (by omega : 1 + bitSumNat (extractRangeQBit w) ≤ 2 ^ B)
  have hq_cast : (q_int : ZMod p) = extractRangeQ w := by
    dsimp [q_int]; push_cast; rw [bitSumNat_cast_eq hqB, hqR]
  let d_int : Fin K → ℤ := fun k ↦ (1 + bitSumNat (extractRangeDBit w k) : ℕ)
  have hd_lo (k : Fin K) : 1 ≤ d_int k := by dsimp [d_int]; omega
  have hd_hi (k : Fin K) : d_int k ≤ (2 ^ B : ℤ) := by
    have hd_nat := bitSumNat_lt (extractRangeDBit w k)
    dsimp [d_int]; exact_mod_cast (by omega : 1 + bitSumNat (extractRangeDBit w k) ≤ 2 ^ B)
  have hd_cast (k : Fin K) : (d_int k : ZMod p) = extractRangeD w k := by
    dsimp [d_int]; push_cast; rw [bitSumNat_cast_eq (hdB k), hdR k]
  let A_int : Matrix (Fin K) (Fin K) ℤ := Matrix.of fun i j ↦
    (bitSumNat (extractRangeABit w i j) : ℤ)
  have hA_lo (i j : Fin K) : 0 ≤ A_int i j := Int.natCast_nonneg _
  have hA_hi (i j : Fin K) : A_int i j < (2 ^ B : ℤ) := by
    have hAnat := bitSumNat_lt (extractRangeABit w i j)
    dsimp [A_int]; exact_mod_cast hAnat
  have hA_cast (i j : Fin K) : (A_int i j : ZMod p) = extractRangeA w i j := by
    simp only [A_int, Matrix.of_apply, Int.cast_natCast, bitSumNat_cast_eq (hAB i j), hAR i j]
  have hA_map : A_int.map (Int.cast : ℤ → ZMod p) = extractRangeA w := by
    ext i j; exact hA_cast i j
  have hA_diag (i : Fin K) : A_int i i = 0 := by
    have hmod : (A_int i i : ZMod p) = 0 := by rw [hA_cast i i, hAD i]
    have hlt : |A_int i i| < (p : ℤ) := by
      rw [abs_of_nonneg (hA_lo i i)]; exact (hA_hi i i).trans (by exact_mod_cast h2B_lt)
    exact Int.eq_zero_of_abs_lt_dvd ((ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp hmod) hlt
  have hA_row (i : Fin K) : ∑ j : Fin K, A_int i j = (scale : ℤ) := by
    let diff : ℤ := (∑ j : Fin K, A_int i j) - (scale : ℤ)
    have hmod : (diff : ZMod p) = 0 := by
      dsimp [diff]; push_cast; simp_rw [hA_cast]; rw [hARow i, sub_self]
    have hsum_bd : ∑ j : Fin K, A_int i j ≤ (K : ℤ) * (2 ^ B : ℤ) := by
      calc ∑ j : Fin K, A_int i j ≤ ∑ _j : Fin K, (2 ^ B : ℤ) :=
            Finset.sum_le_sum fun j _ ↦ (hA_hi i j).le
        _ = (K : ℤ) * (2 ^ B : ℤ) := by simp
    have hlt : |diff| < (p : ℤ) := by
      have hnonneg : 0 ≤ ∑ j : Fin K, A_int i j := Finset.sum_nonneg fun j _ ↦ hA_lo i j
      rw [abs_lt]; constructor <;> linarith [show ((K * 2 ^ B + scale : ℕ) : ℤ) < (p : ℤ) from by
        exact_mod_cast hK2B_lt, show ((K * 2 ^ B + scale : ℕ) : ℤ) =
        (K : ℤ) * (2 ^ B : ℤ) + (scale : ℤ) by push_cast; ring]
    have hz := Int.eq_zero_of_abs_lt_dvd ((ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp hmod) hlt
    dsimp [diff] at hz; linarith
  let L_int : Matrix (Fin K) (Fin K) ℤ := Matrix.of fun i j ↦
    if i < j then 0
    else if i = j then (1 + bitSumNat (extractRangeLDiagBit w i) : ℤ)
    else (bitSumNat (extractRangeLBit w i j) : ℤ) - (2 ^ B : ℤ)
  have hL_tri : L_int.IsLowerTriangular := fun i j hij ↦ by
    have hij' : i < j := hij
    simp [L_int, hij']
  have hL_diag_lo (i : Fin K) : 1 ≤ L_int i i := by simp [L_int]
  have hL_diag_hi (i : Fin K) : L_int i i ≤ (2 ^ B : ℤ) := by
    have hL_nat := bitSumNat_lt (extractRangeLDiagBit w i)
    simp only [L_int, Matrix.of_apply, lt_self_iff_false, ↓reduceIte]
    exact_mod_cast (by omega : 1 + bitSumNat (extractRangeLDiagBit w i) ≤ 2 ^ B)
  have hL_abs (i j : Fin K) : |L_int i j| ≤ (2 ^ B : ℤ) := by
    dsimp [L_int]; split_ifs with hij heq
    · rw [abs_zero]; positivity
    · have hL_nat := bitSumNat_lt (extractRangeLDiagBit w i)
      have hlo : (0 : ℤ) ≤ 1 + (bitSumNat (extractRangeLDiagBit w i) : ℤ) := by positivity
      have hhi : 1 + (bitSumNat (extractRangeLDiagBit w i) : ℤ) ≤ (2 ^ B : ℤ) := by
        exact_mod_cast (by omega : 1 + bitSumNat (extractRangeLDiagBit w i) ≤ 2 ^ B)
      rw [abs_of_nonneg hlo]; exact hhi
    · have h0 : (0 : ℤ) ≤ (bitSumNat (extractRangeLBit w i j) : ℤ) := Int.natCast_nonneg _
      have hlt : bitSumNat (extractRangeLBit w i j) < 2 ^ (B + 1) := bitSumNat_lt _
      have hlt_z : (bitSumNat (extractRangeLBit w i j) : ℤ) < 2 * (2 ^ B : ℤ) := by
        have hlt_pow : (bitSumNat (extractRangeLBit w i j) : ℤ) < (2 ^ (B + 1) : ℤ) := by
          exact_mod_cast hlt
        rwa [pow_succ'] at hlt_pow
      rw [abs_le]; constructor <;> linarith
  have hL_cast (i j : Fin K) : (L_int i j : ZMod p) = extractRangeL w i j := by
    dsimp [L_int]; split_ifs with hij heq
    · rw [Int.cast_zero, (hLU hij).symm]
    · subst heq; push_cast; rw [bitSumNat_cast_eq (hLDB i), hLDR i]
    · have hji : j < i := lt_of_le_of_ne (not_lt.mp hij) (Ne.symm heq)
      push_cast; rw [bitSumNat_cast_eq (hLB i j), hLR i j hji]; ring
  let α_int : ℤ := (ZMod.val α_p : ℤ)
  let γ_int : ℤ := (ZMod.val γ_p : ℤ)
  have hα_int_eq : α_int = (α_nat : ℤ) := by dsimp [α_int]; rw [hα_val]
  have hγ_int_eq : γ_int = (γ_nat : ℤ) := by dsimp [γ_int]; rw [hγ_val]
  let S_Z : Matrix (Fin K) (Fin K) ℤ :=
    (2 * (scale : ℤ) * α_int) • 1 + γ_int • (A_int + A_intᵀ)
  have hldlt_Z : L_int * Matrix.diagonal d_int * L_intᵀ = q_int • S_Z := by
    ext i j
    let diff : ℤ := (L_int * Matrix.diagonal d_int * L_intᵀ) i j - (q_int • S_Z) i j
    have hmod : (diff : ZMod p) = 0 := by
      have hα_Z : (α_int : ZMod p) = α_p := by rw [hα_int_eq, Int.cast_natCast, hα_cast]
      have hγ_Z : (γ_int : ZMod p) = γ_p := by rw [hγ_int_eq, Int.cast_natCast, hγ_cast]
      dsimp [diff, S_Z]
      rw [Matrix.mul_apply]
      simp only [Matrix.mul_diagonal, Matrix.transpose_apply, Matrix.one_apply, mul_ite, mul_one,
        mul_zero]
      push_cast
      simp_rw [hL_cast, hd_cast, hq_cast, hα_Z, hγ_Z, hA_cast]
      have hP_eq (k : Fin K) : extractRangeL w i k * extractRangeD w k * extractRangeL w j k =
          extractRangeP w i j k := by
        rw [hP i j k, hLD i k]
      simp_rw [hP_eq, ← hEq i j, hS i j]
      ring
    have hbd_lhs : |(L_int * Matrix.diagonal d_int * L_intᵀ) i j| ≤
        (K : ℤ) * (2 ^ (3 * B) : ℤ) := by
      rw [Matrix.mul_apply]
      simp only [Matrix.mul_diagonal, Matrix.transpose_apply]
      calc |∑ k : Fin K, L_int i k * d_int k * L_int j k|
          ≤ ∑ k : Fin K, |L_int i k * d_int k * L_int j k| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _k : Fin K, (2 ^ (3 * B) : ℤ) := by
            refine Finset.sum_le_sum fun k _ ↦ ?_
            have hd0 : 0 ≤ d_int k := by linarith [hd_lo k]
            have hd_abs : |d_int k| = d_int k := abs_of_nonneg hd0
            rw [abs_mul, abs_mul, hd_abs]
            have hm1 := mul_le_mul (hL_abs i k) (hd_hi k) hd0 (by positivity)
            have hm2 := mul_le_mul hm1 (hL_abs j k) (abs_nonneg _) (by positivity)
            calc |L_int i k| * d_int k * |L_int j k|
                ≤ (2 ^ B : ℤ) * (2 ^ B : ℤ) * (2 ^ B : ℤ) := hm2
              _ = (2 ^ (3 * B) : ℤ) := by rw [← pow_add, ← pow_add]; ring_nf
        _ = (K : ℤ) * (2 ^ (3 * B) : ℤ) := by simp
    have hbd_rhs : |(q_int • S_Z) i j| ≤
        (2 : ℤ) * (2 ^ (3 * B) : ℤ) + 2 * (scale : ℤ) * (2 ^ (2 * B) : ℤ) := by
      have hS_nn : 0 ≤ S_Z i j := by
        dsimp [S_Z]
        simp only [Matrix.one_apply, mul_ite, mul_one, mul_zero]
        have ha0 : 0 ≤ α_int := by rw [hα_int_eq]; positivity
        have hg0 : 0 ≤ γ_int := by rw [hγ_int_eq]; positivity
        have hA0 : 0 ≤ A_int i j + A_int j i := add_nonneg (hA_lo i j) (hA_lo j i)
        split_ifs <;> positivity
      have hS_bd : S_Z i j ≤ 2 * (scale : ℤ) * (2 ^ B : ℤ) + 2 * (2 ^ (2 * B) : ℤ) := by
        dsimp [S_Z]
        simp only [Matrix.one_apply, mul_ite, mul_one, mul_zero]
        have hα_le : α_int ≤ (2 ^ B : ℤ) := by rw [hα_int_eq]; exact_mod_cast hα_lt
        have hγ_le : γ_int ≤ (2 ^ B : ℤ) := by rw [hγ_int_eq]; exact_mod_cast hγ_lt.le
        have hA_le : A_int i j + A_int j i ≤ 2 * (2 ^ B : ℤ) := by
          linarith [(hA_hi i j).le, (hA_hi j i).le]
        have hm1 : γ_int * (A_int i j + A_int j i) ≤ (2 ^ B : ℤ) * (2 * (2 ^ B : ℤ)) :=
          mul_le_mul hγ_le hA_le (add_nonneg (hA_lo i j) (hA_lo j i)) (by positivity)
        have hm2 : (2 ^ B : ℤ) * (2 * (2 ^ B : ℤ)) = 2 * (2 ^ (2 * B) : ℤ) := by
          rw [mul_left_comm, ← pow_add]; ring_nf
        have hif : (if i = j then 2 * (scale : ℤ) * α_int else 0) ≤
            2 * (scale : ℤ) * (2 ^ B : ℤ) := by
          split_ifs
          · exact mul_le_mul_of_nonneg_left hα_le (by positivity)
          · positivity
        linarith
      rw [Matrix.smul_apply, smul_eq_mul, abs_of_nonneg (mul_nonneg (by linarith) hS_nn)]
      have hmul := mul_le_mul hq_hi hS_bd hS_nn (by positivity)
      have e1 : (2 ^ B : ℤ) * (2 ^ (2 * B) : ℤ) = (2 ^ (3 * B) : ℤ) := by
        rw [← pow_add]; ring_nf
      have e2 : (2 ^ B : ℤ) * (2 ^ B : ℤ) = (2 ^ (2 * B) : ℤ) := by
        rw [← pow_add]; ring_nf
      calc q_int * S_Z i j
          ≤ (2 ^ B : ℤ) * (2 * (scale : ℤ) * (2 ^ B : ℤ) + 2 * (2 ^ (2 * B) : ℤ)) := hmul
        _ = 2 * ((2 ^ B : ℤ) * (2 ^ (2 * B) : ℤ)) +
              2 * (scale : ℤ) * ((2 ^ B : ℤ) * (2 ^ B : ℤ)) := by ring
        _ = (2 : ℤ) * (2 ^ (3 * B) : ℤ) + 2 * (scale : ℤ) * (2 ^ (2 * B) : ℤ) := by rw [e1, e2]
    have hlt_p : |diff| < (p : ℤ) := by
      have habs : |diff| ≤ |(L_int * Matrix.diagonal d_int * L_intᵀ) i j| + |(q_int • S_Z) i j| :=
        abs_sub _ _
      have hp_z : (((K + 2) * 2 ^ (3 * B) + 2 * scale * 2 ^ (2 * B) : ℕ) : ℤ) < (p : ℤ) := by
        exact_mod_cast hp_bd
      push_cast at hp_z
      linarith
    have hdiff0 := Int.eq_zero_of_abs_lt_dvd ((ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp hmod) hlt_p
    dsimp [diff] at hdiff0; rw [Matrix.smul_apply, smul_eq_mul]; linarith
  have hS_pd : (S_Z.map (Int.cast : ℤ → ℝ)).PosDef :=
    posDef_int_of_ldlt (q := 1 + bitSumNat (extractRangeQBit w)) (by omega) hL_tri
      (fun i ↦ by linarith [hL_diag_lo i]) (fun i ↦ by linarith [hd_lo i]) hldlt_Z
  refine ⟨A_int, ?_⟩
  let α_real : ℝ := (α_int : ℝ) / (scale : ℝ)
  let γ_real : ℝ := (γ_int : ℝ) / (scale : ℝ)
  let A_real : Matrix (Fin K) (Fin K) ℝ := (scale : ℝ)⁻¹ • A_int.map (Int.cast : ℤ → ℝ)
  have hs_pos : (0 : ℝ) < (scale : ℝ) := Nat.cast_pos.mpr hscale
  have hα_pos_r : 0 < α_real := by
    dsimp [α_real]; rw [hα_int_eq]; exact div_pos (by exact_mod_cast (by omega : 0 < α_nat)) hs_pos
  have hγ_nn_r : 0 ≤ γ_real := by
    dsimp [γ_real]; rw [hγ_int_eq]; exact div_nonneg (by positivity) hs_pos.le
  have hA_adm : IsAdmissibleAdjacency A_real := by
    rw [isAdmissibleAdjacency_iff]
    refine ⟨fun i j ↦ ?_, fun i ↦ ?_, fun i ↦ ?_⟩
    · simp only [A_real, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul]
      exact mul_nonneg (inv_nonneg.mpr hs_pos.le) (by exact_mod_cast hA_lo i j)
    · simp only [A_real, Matrix.smul_apply, Matrix.map_apply, hA_diag i, Int.cast_zero, smul_zero]
    · simp only [A_real, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, ← Finset.mul_sum]
      have hsr := congr_arg (Int.cast : ℤ → ℝ) (hA_row i)
      push_cast at hsr
      rw [hsr, inv_mul_cancel₀ hs_pos.ne']
  have hscale_eq : α_real • (1 : Matrix (Fin K) (Fin K) ℝ) + γ_real • symPart A_real =
      (2 * (scale : ℝ) ^ 2)⁻¹ • S_Z.map (Int.cast : ℤ → ℝ) := by
    ext i j
    simp only [α_real, γ_real, A_real, S_Z, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
      symPart_apply, Matrix.transpose_apply, Matrix.map_apply, smul_eq_mul, mul_ite, mul_one,
      mul_zero]
    push_cast
    split_ifs
    · field_simp [hs_pos.ne']
    · field_simp [hs_pos.ne']; ring
  have hpd_r : (α_real • (1 : Matrix (Fin K) (Fin K) ℝ) + γ_real • symPart A_real).PosDef := by
    rw [hscale_eq]; exact hS_pd.smul (inv_pos.mpr (by positivity))
  have hcert : γ_real < gammaCert α_real A_real :=
    (lt_gammaCert_iff_posDef hK hα_pos_r hγ_nn_r hA_adm).mpr hpd_r
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, fun i j ↦ ⟨hA_lo i j, hA_hi i j⟩, hA_diag, hA_row, hA_map,
    hα_pos_r, hγ_nn_r, hA_adm, hpd_r, hcert, ?_⟩
  · change 1 ≤ α_int; rw [hα_int_eq]; exact_mod_cast (by omega : 1 ≤ α_nat)
  · change α_int ≤ (2 ^ B : ℤ); rw [hα_int_eq]; exact_mod_cast hα_lt
  · change 0 ≤ γ_int; rw [hγ_int_eq]; positivity
  · change γ_int < (2 ^ B : ℤ); rw [hγ_int_eq]; exact_mod_cast hγ_lt
  · simpa [hγ_val, hγ_cast] using hhash

end Papers.arxiv_2608_09087

end
