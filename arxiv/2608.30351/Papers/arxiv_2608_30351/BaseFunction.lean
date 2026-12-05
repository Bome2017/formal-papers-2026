module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kaspars Balodis, "An Optimal Separation
   Between Certificate Complexity and Approximate Degree", arXiv:2608.30351,
   https://arxiv.org/abs/2608.30351. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_30351.BinarySearch
public import Papers.arxiv_2608_30351.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The base partial function, canonical certificates, and quadratic hardness

Formalization of Sections 3.1–3.4 of `arXiv:2608.30351`:

* **Section 3.1 (`sec:prior-construction`)**: `matrixIndexEquiv`, `entriesMatch`, `rowsMatch`,
  `isBadRow`, `isCleanMatchingPair`, `IsSparseAssoc`.
* **Section 3.2 (`sec:function`)**:
  - Definition 3.3 (`def:canon`): `decodeZeroDesc`, `encodeZeroDesc`, `decodeOneDesc`.
  - Section 3.2.2 (`sec:validity`): `residualIndicator` (`E_A`), `nonMatchingWitness` (`Z_{u,v}`),
    `residualDeficiency` (`W(A, x)`), `killColCond` (`(K)`), `isValidZeroDesc` (Definition 3.5,
    `def:valid`), and Remark 3.6 (`rem:Z`: `not_rowsMatch_of_nonMatchingWitness`).
  - Definition 3.7 (`def:f`): `basePartialFn` (`f`) and witness predicates `witnessPred`
    (`φ_0, φ_1`).
  - Lemma 3.8 (`lem:A`): `not_cleanMatchingPair_of_validZeroDesc`, `basePartialFn_eq_some_iff`.
* **Section 3.3 (`sec:certificates`)**:
  - Lemma 3.9 (`lem:certificates`): `basePartialFn_certificateComplexity_bounds`
    (`n ≤ C(f) ≤ 2n(ℓ + 2)`).
  - Proposition 3.10 (`prop:persistence`): `persistentCoords`, `card_persistentCoords_le`,
    `witnessPred_persistent`.
* **Section 3.4 (`sec:hardness`)**:
  - `diagonalInput` (`z`), Lemma 3.11 (`lem:B`): `diagonalInput_mem_star`,
    `diagonalInput_coCertOne_ge`, `diagonalInput_coCertZero_ge`.
  - Remark 3.12 (`rem:holeE`): `unstructuredPartialFn`, `basePartialFn_zero_subset_unstructured`.
-/

public section

namespace Papers.arxiv_2608_30351

open Cslib Cslib.BitString Cslib.QueryComplexity Finset

/-! ### Matrix input layout and matching predicates -/

/-- Coordinate equivalence between matrix entries `(i, j, b) ∈ Fin n × Fin n × Bool` and
`Fin (2 * n ^ 2)`. -/
def matrixIndexEquiv (n : ℕ) : (Fin n × Fin n × Bool) ≃ Fin (2 * n ^ 2) :=
  ((Equiv.prodAssoc (Fin n) (Fin n) Bool).symm.trans
    ((Equiv.prodCongr finProdFinEquiv finTwoEquiv.symm).trans
      ((Equiv.prodComm (Fin (n * n)) (Fin 2)).trans finProdFinEquiv))).trans
    (finCongr (by ring))

/-- Read bit `(i, j, b)` of a matrix input `x : BitString (2 * n ^ 2)`. -/
def matrixBit (n : ℕ) (x : BitString (2 * n ^ 2)) (i j : Fin n) (b : Bool) : Bool :=
  x (matrixIndexEquiv n (i, j, b))

/-- Evaluation of `matrixBit` via `matrixIndexEquiv`. -/
theorem matrixBit_apply (n : ℕ) (x : BitString (2 * n ^ 2)) (i j : Fin n) (b : Bool) :
    matrixBit n x i j b = x (matrixIndexEquiv n (i, j, b)) := by
  rfl

/-- Read entry `(i, j)` of a matrix input as a pair of Booleans `(x_{i,j,1}, x_{i,j,2})`. -/
def matrixEntry (n : ℕ) (x : BitString (2 * n ^ 2)) (i j : Fin n) : Bool × Bool :=
  (matrixBit n x i j false, matrixBit n x i j true)

/-- Pair decomposition of `matrixEntry`. -/
theorem matrixEntry_eq (n : ℕ) (x : BitString (2 * n ^ 2)) (i j : Fin n) :
    matrixEntry n x i j = (matrixBit n x i j false, matrixBit n x i j true) := by
  rfl

/-- Two entries `(a₁, a₂)` and `(b₁, b₂)` match iff `(a₁ ∧ b₁) ∨ (a₂ ∧ b₂) = 1`. -/
def entriesMatch (a b : Bool × Bool) : Bool :=
  (a.1 && b.1) || (a.2 && b.2)

/-- Evaluation formula for `entriesMatch`. -/
theorem entriesMatch_eq (a b : Bool × Bool) :
    entriesMatch a b = ((a.1 && b.1) || (a.2 && b.2)) := by
  rfl

/-- Two rows `i₁, i₂` match iff their entries match in every column `j`. -/
def rowsMatch (n : ℕ) (x : BitString (2 * n ^ 2)) (i₁ i₂ : Fin n) : Bool :=
  decide (∀ j : Fin n, entriesMatch (matrixEntry n x i₁ j) (matrixEntry n x i₂ j) = true)

/-- A row `i` is bad iff some entry `(i, j)` equals `(false, false)`. -/
def isBadRow (n : ℕ) (x : BitString (2 * n ^ 2)) (i : Fin n) : Bool :=
  decide (∃ j : Fin n, matrixEntry n x i j = (false, false))

/-- Characterization of a non-bad row. -/
theorem isBadRow_eq_false_iff {n : ℕ} {x : BitString (2 * n ^ 2)} {i : Fin n} :
    isBadRow n x i = false ↔ ∀ j : Fin n, matrixEntry n x i j ≠ (false, false) := by
  simp [isBadRow]

/-- A `(false, false)` entry matches no entry. -/
theorem entriesMatch_false_false_left (b : Bool × Bool) :
    entriesMatch (false, false) b = false := by
  simp [entriesMatch]

/-- A `(false, false)` entry matches no entry on the right. -/
theorem entriesMatch_false_false_right (a : Bool × Bool) :
    entriesMatch a (false, false) = false := by
  simp [entriesMatch]

/-- If rows `i₁, i₂` match, then neither row is bad. -/
theorem not_isBadRow_of_rowsMatch {n : ℕ} {x : BitString (2 * n ^ 2)} {i₁ i₂ : Fin n}
    (hm : rowsMatch n x i₁ i₂ = true) :
    isBadRow n x i₁ = false ∧ isBadRow n x i₂ = false := by
  have hall := of_decide_eq_true hm
  constructor
  · rw [isBadRow, decide_eq_false_iff_not]
    rintro ⟨j, hj⟩
    have := hall j
    rw [hj, entriesMatch_false_false_left] at this
    cases this
  · rw [isBadRow, decide_eq_false_iff_not]
    rintro ⟨j, hj⟩
    have := hall j
    rw [hj, entriesMatch_false_false_right] at this
    cases this

/-- Sparsity property of association maps `r₁, …, r_ℓ` from Lemma 3.2 (`lem:sparsity`). -/
def IsSparseAssoc (ℓ : ℕ)
    (r : Fin ℓ → Fin (paramN ℓ) → Fin (paramN ℓ) → Fin (paramN ℓ)) : Prop :=
  ∀ S : Finset (Fin (paramN ℓ)),
    (#S : ℝ) ≤ paramM0 ℓ →
    #((S ×ˢ S).filter fun p ↦ ∀ k, r k p.1 p.2 ∈ S) ≤ paramL ℓ

/-- Unfolding characterization of `IsSparseAssoc`. -/
theorem isSparseAssoc_iff {ℓ : ℕ}
    {r : Fin ℓ → Fin (paramN ℓ) → Fin (paramN ℓ) → Fin (paramN ℓ)} :
    IsSparseAssoc ℓ r ↔
      ∀ S : Finset (Fin (paramN ℓ)),
        (#S : ℝ) ≤ paramM0 ℓ →
        #((S ×ˢ S).filter fun p ↦ ∀ k, r k p.1 p.2 ∈ S) ≤ paramL ℓ := by
  rfl

/-- An ordered pair `(i₁, i₂)` is a clean matching pair on `x` iff `i₁ ≠ i₂`, rows `i₁, i₂`
match, and none of the associated rows `r_k(i₁, i₂)` is bad. -/
def isCleanMatchingPair (n ℓ : ℕ) (r : Fin ℓ → Fin n → Fin n → Fin n)
    (x : BitString (2 * n ^ 2)) (p : Fin n × Fin n) : Bool :=
  decide (p.1 ≠ p.2 ∧ rowsMatch n x p.1 p.2 = true ∧
    ∀ k : Fin ℓ, isBadRow n x (r k p.1 p.2) = false)

/-- Characterization of `isCleanMatchingPair = true`. -/
theorem isCleanMatchingPair_eq_true_iff {n ℓ : ℕ} {r : Fin ℓ → Fin n → Fin n → Fin n}
    {x : BitString (2 * n ^ 2)} {p : Fin n × Fin n} :
    isCleanMatchingPair n ℓ r x p = true ↔
      p.1 ≠ p.2 ∧
      (∀ j : Fin n, entriesMatch (matrixEntry n x p.1 j) (matrixEntry n x p.2 j) = true) ∧
      (∀ k : Fin ℓ, isBadRow n x (r k p.1 p.2) = false) := by
  simp [isCleanMatchingPair, rowsMatch]

/-! ### Canonical descriptors, validity, and the partial function (`sec:function`) -/

/-- Common descriptor bit length `ℓ' = (1 + M) * ℓ`. -/
noncomputable def descLen (ℓ : ℕ) : ℕ := (1 + paramM ℓ) * ℓ

/-- Two-sided bounds on `descLen ℓ`: `n * ℓ ≤ 2 * descLen ℓ` and `descLen ℓ ≤ n * ℓ` for
`ℓ ≥ 1`. -/
theorem descLen_bounds {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    paramN ℓ * ℓ ≤ 2 * descLen ℓ ∧ descLen ℓ ≤ paramN ℓ * ℓ := by
  unfold descLen
  have hMlo : paramN ℓ / 2 ≤ paramM ℓ := half_paramN_le_paramM hℓ
  have hMhi : paramM ℓ < paramN ℓ := paramM_lt_paramN hℓ
  have heven : 2 * (paramN ℓ / 2) = paramN ℓ := by
    change 2 * (2 ^ ℓ / 2) = 2 ^ ℓ
    cases ℓ with
    | zero => omega
    | succ k => simp [pow_succ, Nat.mul_comm]
  have h2M : paramN ℓ ≤ 2 * (1 + paramM ℓ) := by omega
  have h1M : 1 + paramM ℓ ≤ paramN ℓ := by omega
  constructor
  · calc paramN ℓ * ℓ ≤ (2 * (1 + paramM ℓ)) * ℓ := Nat.mul_le_mul_right ℓ h2M
      _ = 2 * ((1 + paramM ℓ) * ℓ) := by ring
  · exact Nat.mul_le_mul_right ℓ h1M

/-- Coordinate equivalence splitting `BitString (descLen ℓ)` into the `ℓ`-bit kill column
and the `M * ℓ`-bit row list. -/
noncomputable def descSplitEquiv (ℓ : ℕ) :
    Fin (ℓ + paramM ℓ * ℓ) ≃ Fin (descLen ℓ) :=
  finCongr (by unfold descLen; ring)

/-- Decode a descriptor bit string `y : BitString (descLen ℓ)` into a canonical `0`-certificate
descriptor `(j, A)` (Definition 3.3, `def:canon`). -/
noncomputable def decodeZeroDesc (ℓ : ℕ) (y : BitString (descLen ℓ)) :
    Fin (paramN ℓ) × (Fin (paramM ℓ) → Fin (paramN ℓ)) :=
  let w : BitString (ℓ + paramM ℓ * ℓ) := fun idx ↦ y (descSplitEquiv ℓ idx)
  (BitString.equivFin ℓ (fstBits w), decodeRowList (paramM ℓ) ℓ (sndBits w))

/-- Kill-column projection of `decodeZeroDesc`. -/
theorem decodeZeroDesc_fst (ℓ : ℕ) (y : BitString (descLen ℓ)) :
    (decodeZeroDesc ℓ y).1 =
      BitString.equivFin ℓ (fun b ↦ y (descSplitEquiv ℓ (Fin.castAdd (paramM ℓ * ℓ) b))) := by
  unfold decodeZeroDesc
  congr 1

/-- Row-list projection of `decodeZeroDesc`. -/
theorem decodeZeroDesc_snd (ℓ : ℕ) (y : BitString (descLen ℓ)) :
    (decodeZeroDesc ℓ y).2 =
      decodeRowList (paramM ℓ) ℓ (fun p ↦ y (descSplitEquiv ℓ (Fin.natAdd ℓ p))) := by
  unfold decodeZeroDesc
  congr 1

/-- Encode a canonical `0`-certificate descriptor `(j, A)` as a bit string of length
`descLen ℓ`. -/
noncomputable def encodeZeroDesc (ℓ : ℕ) (j : Fin (paramN ℓ))
    (A : Fin (paramM ℓ) → Fin (paramN ℓ)) : BitString (descLen ℓ) :=
  let w : BitString (ℓ + paramM ℓ * ℓ) :=
    Fin.append ((BitString.equivFin ℓ).symm j) (encodeRowList (paramM ℓ) ℓ A)
  fun idx ↦ w ((descSplitEquiv ℓ).symm idx)

/-- Decoding an encoded `0`-descriptor recovers `(j, A)`. -/
theorem decodeZeroDesc_encodeZeroDesc (ℓ : ℕ) (j : Fin (paramN ℓ))
    (A : Fin (paramM ℓ) → Fin (paramN ℓ)) :
    decodeZeroDesc ℓ (encodeZeroDesc ℓ j A) = (j, A) := by
  unfold decodeZeroDesc encodeZeroDesc
  dsimp only
  have hw : (fun idx ↦ Fin.append ((BitString.equivFin ℓ).symm j)
      (encodeRowList (paramM ℓ) ℓ A) ((descSplitEquiv ℓ).symm (descSplitEquiv ℓ idx))) =
      Fin.append ((BitString.equivFin ℓ).symm j) (encodeRowList (paramM ℓ) ℓ A) := by
    funext idx
    simp
  rw [hw, fstBits_append, sndBits_append, Equiv.apply_symm_apply, decodeRowList_encodeRowList]

/-- Decode a padded `1`-descriptor bit string `y : BitString (descLen ℓ)` into an ordered row
pair `(i₁, i₂)` using the first `2 ℓ` bits. -/
noncomputable def decodeOneDesc (ℓ : ℕ) (y : BitString (descLen ℓ)) :
    Fin (paramN ℓ) × Fin (paramN ℓ) :=
  let d := decodeZeroDesc ℓ y
  (d.1, if h : 0 < paramM ℓ then d.2 ⟨0, h⟩ else ⟨0, Nat.two_pow_pos ℓ⟩)

/-- First coordinate of `decodeOneDesc` agrees with the kill-column bits. -/
theorem decodeOneDesc_fst (ℓ : ℕ) (y : BitString (descLen ℓ)) :
    (decodeOneDesc ℓ y).1 = (decodeZeroDesc ℓ y).1 := by
  rfl

/-- Second coordinate of `decodeOneDesc` is entry `0` of the decoded row list when `ℓ ≥ 1`. -/
theorem decodeOneDesc_snd {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (y : BitString (descLen ℓ)) :
    (decodeOneDesc ℓ y).2 = (decodeZeroDesc ℓ y).2 ⟨0, one_le_paramM hℓ⟩ := by
  have hM : 0 < paramM ℓ := one_le_paramM hℓ
  simp [decodeOneDesc, hM]

/-- Encode an ordered row pair `(i₁, i₂)` into a padded `1`-descriptor of length `descLen ℓ`. -/
noncomputable def encodeOneDesc (ℓ : ℕ) (p : Fin (paramN ℓ) × Fin (paramN ℓ)) :
    BitString (descLen ℓ) :=
  encodeZeroDesc ℓ p.1 (fun _ ↦ p.2)

/-- Decoding an encoded `1`-descriptor recovers `p` whenever `1 ≤ ℓ`. -/
theorem decodeOneDesc_encodeOneDesc {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (p : Fin (paramN ℓ) × Fin (paramN ℓ)) :
    decodeOneDesc ℓ (encodeOneDesc ℓ p) = p := by
  have hM : 0 < paramM ℓ := one_le_paramM hℓ
  unfold decodeOneDesc encodeOneDesc
  rw [decodeZeroDesc_encodeZeroDesc]
  simp [hM]

/-- Residual indicator `E_A(u, v) = mem_A(u) · mem_A(v) · ∏_{k} mem_A(r_k(u, v))`. -/
noncomputable def residualIndicator (ℓ : ℕ)
    (r : Fin ℓ → Fin (paramN ℓ) → Fin (paramN ℓ) → Fin (paramN ℓ))
    (A : Fin (paramM ℓ) → Fin (paramN ℓ)) (u v : Fin (paramN ℓ)) : Bool :=
  memList ℓ A u && memList ℓ A v && decide (∀ k : Fin ℓ, memList ℓ A (r k u v) = true)

/-- Boolean conjunction formula for `residualIndicator`. -/
theorem residualIndicator_eq (ℓ : ℕ)
    (r : Fin ℓ → Fin (paramN ℓ) → Fin (paramN ℓ) → Fin (paramN ℓ))
    (A : Fin (paramM ℓ) → Fin (paramN ℓ)) (u v : Fin (paramN ℓ)) :
    residualIndicator ℓ r A u v =
      (memList ℓ A u && memList ℓ A v && decide (∀ k : Fin ℓ, memList ℓ A (r k u v) = true)) := by
  rfl

/-- Canonical non-matching witness at column `v`: `Z_{u,v} = (1 - x_{u,v,1})(1 - x_{v,v,2})`. -/
def nonMatchingWitness (n : ℕ) (x : BitString (2 * n ^ 2)) (u v : Fin n) : Bool :=
  !(matrixBit n x u v false) && !(matrixBit n x v v true)

/-- Boolean formula for `nonMatchingWitness`. -/
theorem nonMatchingWitness_eq (n : ℕ) (x : BitString (2 * n ^ 2)) (u v : Fin n) :
    nonMatchingWitness n x u v = (!(matrixBit n x u v false) && !(matrixBit n x v v true)) := by
  rfl

/-- **Remark 3.6 (`rem:Z`)**: If `Z_{u,v} = 1`, then rows `u` and `v` do not match (specifically,
their entries at column `v` do not match). -/
theorem not_rowsMatch_of_nonMatchingWitness {n : ℕ} {x : BitString (2 * n ^ 2)} {u v : Fin n}
    (hZ : nonMatchingWitness n x u v = true) : rowsMatch n x u v = false := by
  simp only [nonMatchingWitness, Bool.and_eq_true, Bool.not_eq_true'] at hZ
  rw [rowsMatch, decide_eq_false_iff_not]
  intro hall
  have hv := hall v
  simp only [entriesMatch, matrixEntry, hZ.1, hZ.2, Bool.false_and, Bool.and_false,
    Bool.or_false] at hv
  cases hv

/-- Residual deficiency count `W(A, x) = ∑_{u ≠ v} E_A(u, v) (1 - Z_{u, v})`. -/
noncomputable def residualDeficiency (ℓ : ℕ)
    (r : Fin ℓ → Fin (paramN ℓ) → Fin (paramN ℓ) → Fin (paramN ℓ))
    (A : Fin (paramM ℓ) → Fin (paramN ℓ)) (x : BitString (2 * (paramN ℓ) ^ 2)) : ℕ :=
  #((Finset.univ : Finset (Fin (paramN ℓ) × Fin (paramN ℓ))).filter fun p ↦
    p.1 ≠ p.2 ∧ residualIndicator ℓ r A p.1 p.2 = true ∧
      nonMatchingWitness (paramN ℓ) x p.1 p.2 = false)

/-- Sum-of-indicators expression for `residualDeficiency`. -/
theorem residualDeficiency_eq_card (ℓ : ℕ)
    (r : Fin ℓ → Fin (paramN ℓ) → Fin (paramN ℓ) → Fin (paramN ℓ))
    (A : Fin (paramM ℓ) → Fin (paramN ℓ)) (x : BitString (2 * (paramN ℓ) ^ 2)) :
    residualDeficiency ℓ r A x =
      #((Finset.univ : Finset (Fin (paramN ℓ) × Fin (paramN ℓ))).filter fun p ↦
        p.1 ≠ p.2 ∧ residualIndicator ℓ r A p.1 p.2 = true ∧
          nonMatchingWitness (paramN ℓ) x p.1 p.2 = false) := by
  rfl

/-- Condition `(K)` (`eq:K`): every row not in `S_A` has entry `(0, 0)` in kill column `j`. -/
def killColCond (ℓ : ℕ) (x : BitString (2 * (paramN ℓ) ^ 2)) (j : Fin (paramN ℓ))
    (A : Fin (paramM ℓ) → Fin (paramN ℓ)) : Prop :=
  ∀ i : Fin (paramN ℓ), memList ℓ A i = true ∨ matrixEntry (paramN ℓ) x i j = (false, false)

/-- Characterization of the kill-column condition `(K)`. -/
theorem killColCond_iff {ℓ : ℕ} {x : BitString (2 * (paramN ℓ) ^ 2)} {j : Fin (paramN ℓ)}
    {A : Fin (paramM ℓ) → Fin (paramN ℓ)} :
    killColCond ℓ x j A ↔
      ∀ i : Fin (paramN ℓ),
        memList ℓ A i = true ∨ matrixEntry (paramN ℓ) x i j = (false, false) := by
  rfl

/-- **Definition 3.5 (`def:valid`)**: A canonical `0`-certificate descriptor `(j, A)` is valid on
`x` iff `(K)` and `(R)` (`W(A, x) = 0`) both hold. -/
noncomputable def isValidZeroDesc (ℓ : ℕ)
    (r : Fin ℓ → Fin (paramN ℓ) → Fin (paramN ℓ) → Fin (paramN ℓ))
    (x : BitString (2 * (paramN ℓ) ^ 2)) (j : Fin (paramN ℓ))
    (A : Fin (paramM ℓ) → Fin (paramN ℓ)) : Bool := by
  classical
  exact decide (killColCond ℓ x j A ∧ residualDeficiency ℓ r A x = 0)

/-- Characterization of `isValidZeroDesc = true`. -/
theorem isValidZeroDesc_eq_true_iff {ℓ : ℕ}
    {r : Fin ℓ → Fin (paramN ℓ) → Fin (paramN ℓ) → Fin (paramN ℓ)}
    {x : BitString (2 * (paramN ℓ) ^ 2)} {j : Fin (paramN ℓ)}
    {A : Fin (paramM ℓ) → Fin (paramN ℓ)} :
    isValidZeroDesc ℓ r x j A = true ↔ killColCond ℓ x j A ∧ residualDeficiency ℓ r A x = 0 := by
  classical
  unfold isValidZeroDesc
  simp only [decide_eq_true_eq]

/-- Total witness predicates `φ_0` (`false`) and `φ_1` (`true`) on common descriptor length
`descLen ℓ = (1 + M) ℓ`. -/
noncomputable def witnessPred (ℓ : ℕ)
    (r : Fin ℓ → Fin (paramN ℓ) → Fin (paramN ℓ) → Fin (paramN ℓ)) :
    Bool → BitString (2 * (paramN ℓ) ^ 2) → BitString (descLen ℓ) → Bool
  | false, x, y =>
      let d := decodeZeroDesc ℓ y
      isValidZeroDesc ℓ r x d.1 d.2
  | true, x, y =>
      isCleanMatchingPair (paramN ℓ) ℓ r x (decodeOneDesc ℓ y)

/-- Evaluation of the `0`-witness predicate `φ₀`. -/
theorem witnessPred_false (ℓ : ℕ)
    (r : Fin ℓ → Fin (paramN ℓ) → Fin (paramN ℓ) → Fin (paramN ℓ))
    (x : BitString (2 * (paramN ℓ) ^ 2)) (y : BitString (descLen ℓ)) :
    witnessPred ℓ r false x y =
      isValidZeroDesc ℓ r x (decodeZeroDesc ℓ y).1 (decodeZeroDesc ℓ y).2 := by
  rfl

/-- Evaluation of the `1`-witness predicate `φ₁`. -/
theorem witnessPred_true (ℓ : ℕ)
    (r : Fin ℓ → Fin (paramN ℓ) → Fin (paramN ℓ) → Fin (paramN ℓ))
    (x : BitString (2 * (paramN ℓ) ^ 2)) (y : BitString (descLen ℓ)) :
    witnessPred ℓ r true x y =
      isCleanMatchingPair (paramN ℓ) ℓ r x (decodeOneDesc ℓ y) := by
  rfl

/-- **Definition 3.7 (`def:f`)**: The partial Boolean function `f : {0, 1}^{2n²} → {0, 1, *}`. -/
noncomputable def basePartialFn (ℓ : ℕ)
    (r : Fin ℓ → Fin (paramN ℓ) → Fin (paramN ℓ) → Fin (paramN ℓ)) :
    PartialBooleanFunction (2 * (paramN ℓ) ^ 2) := by
  classical
  exact fun x ↦
    if ∃ p, isCleanMatchingPair (paramN ℓ) ℓ r x p = true then some true
    else if ∃ j A, isValidZeroDesc ℓ r x j A = true then some false
    else none

/-! ### Lemma 3.8 (`lem:A`): Soundness and completeness -/

/-- **Lemma 3.8 (`lem:A`)**, mutual exclusivity: no input can simultaneously admit a valid
canonical `0`-certificate descriptor and a clean matching pair. -/
theorem not_cleanMatchingPair_of_validZeroDesc {ℓ : ℕ}
    {r : Fin ℓ → Fin (paramN ℓ) → Fin (paramN ℓ) → Fin (paramN ℓ)}
    {x : BitString (2 * (paramN ℓ) ^ 2)} {j : Fin (paramN ℓ)}
    {A : Fin (paramM ℓ) → Fin (paramN ℓ)} {p : Fin (paramN ℓ) × Fin (paramN ℓ)}
    (hvalid : isValidZeroDesc ℓ r x j A = true)
    (hclean : isCleanMatchingPair (paramN ℓ) ℓ r x p = true) : False := by
  obtain ⟨hK, hR⟩ := isValidZeroDesc_eq_true_iff.1 hvalid
  obtain ⟨hne, hmatch, hassoc⟩ := of_decide_eq_true hclean
  obtain ⟨hbad1, hbad2⟩ := not_isBadRow_of_rowsMatch hmatch
  have hmem_of_not_bad : ∀ i : Fin (paramN ℓ), isBadRow (paramN ℓ) x i = false →
      memList ℓ A i = true := by
    intro i hi
    rcases hK i with hm | h00
    · exact hm
    · exfalso
      rw [isBadRow, decide_eq_false_iff_not] at hi
      exact hi ⟨j, h00⟩
  have hE : residualIndicator ℓ r A p.1 p.2 = true := by
    simp only [residualIndicator, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨⟨hmem_of_not_bad p.1 hbad1, hmem_of_not_bad p.2 hbad2⟩,
      fun k ↦ hmem_of_not_bad (r k p.1 p.2) (hassoc k)⟩
  have hZ : nonMatchingWitness (paramN ℓ) x p.1 p.2 = true := by
    by_contra hZf
    have hZfalse : nonMatchingWitness (paramN ℓ) x p.1 p.2 = false := Bool.eq_false_iff.2 hZf
    have hmem : p ∈ (Finset.univ : Finset (Fin (paramN ℓ) × Fin (paramN ℓ))).filter fun q ↦
        q.1 ≠ q.2 ∧ residualIndicator ℓ r A q.1 q.2 = true ∧
          nonMatchingWitness (paramN ℓ) x q.1 q.2 = false :=
      Finset.mem_filter.2 ⟨Finset.mem_univ p, hne, hE, hZfalse⟩
    have hpos : 0 < residualDeficiency ℓ r A x := Finset.card_pos.2 ⟨p, hmem⟩
    omega
  have hnomatch := not_rowsMatch_of_nonMatchingWitness hZ
  rw [hmatch] at hnomatch
  cases hnomatch

/-- **Lemma 3.8 (`lem:A`)**, witness characterization:
`basePartialFn ℓ r x = some b ↔ ∃ y, witnessPred ℓ r b x y = true`. -/
theorem basePartialFn_eq_some_iff {ℓ : ℕ} (hℓ : 1 ≤ ℓ)
    {r : Fin ℓ → Fin (paramN ℓ) → Fin (paramN ℓ) → Fin (paramN ℓ)}
    (x : BitString (2 * (paramN ℓ) ^ 2)) (b : Bool) :
    basePartialFn ℓ r x = some b ↔ ∃ y : BitString (descLen ℓ), witnessPred ℓ r b x y = true := by
  classical
  unfold basePartialFn
  cases b
  · -- `b = false`
    constructor
    · intro h
      by_cases h1 : ∃ p, isCleanMatchingPair (paramN ℓ) ℓ r x p = true
      · simp [h1] at h
      · simp only [h1, ↓reduceIte] at h
        by_cases h0 : ∃ j A, isValidZeroDesc ℓ r x j A = true
        · obtain ⟨j, A, hjA⟩ := h0
          refine ⟨encodeZeroDesc ℓ j A, ?_⟩
          simp [witnessPred, decodeZeroDesc_encodeZeroDesc, hjA]
        · simp [h0] at h
    · rintro ⟨y, hy⟩
      dsimp only [witnessPred] at hy
      have hno1 : ¬ ∃ p, isCleanMatchingPair (paramN ℓ) ℓ r x p = true := by
        rintro ⟨p, hp⟩
        exact not_cleanMatchingPair_of_validZeroDesc hy hp
      have h0 : ∃ j A, isValidZeroDesc ℓ r x j A = true := ⟨_, _, hy⟩
      simp [hno1, h0]
  · -- `b = true`
    constructor
    · intro h
      by_cases h1 : ∃ p, isCleanMatchingPair (paramN ℓ) ℓ r x p = true
      · obtain ⟨p, hp⟩ := h1
        refine ⟨encodeOneDesc ℓ p, ?_⟩
        simp [witnessPred, decodeOneDesc_encodeOneDesc hℓ, hp]
      · simp only [h1, ↓reduceIte] at h
        by_cases h0 : ∃ j A, isValidZeroDesc ℓ r x j A = true <;> simp [h0] at h
    · rintro ⟨y, hy⟩
      dsimp only [witnessPred] at hy
      have h1 : ∃ p, isCleanMatchingPair (paramN ℓ) ℓ r x p = true := ⟨_, hy⟩
      simp [h1]

/-! ### Proposition 3.10 (`prop:persistence`) & Lemma 3.9 (`lem:certificates`) -/

/-- Upper bound on the number of surviving pairs of `A` under sparsity. -/
theorem card_survivingPairs_le_paramL {ℓ : ℕ}
    {r : Fin ℓ → Fin (paramN ℓ) → Fin (paramN ℓ) → Fin (paramN ℓ)}
    (hr : IsSparseAssoc ℓ r) (A : Fin (paramM ℓ) → Fin (paramN ℓ)) :
    #((Finset.univ : Finset (Fin (paramN ℓ) × Fin (paramN ℓ))).filter fun p ↦
      p.1 ≠ p.2 ∧ residualIndicator ℓ r A p.1 p.2 = true) ≤ paramL ℓ := by
  have hcardS : (#(acceptedSet ℓ A) : ℝ) ≤ paramM0 ℓ :=
    (Nat.cast_le.2 (card_acceptedSet_le A)).trans (paramM_le_paramM0 ℓ)
  have hsp := hr (acceptedSet ℓ A) hcardS
  refine (Finset.card_le_card ?_).trans hsp
  intro p hp
  obtain ⟨_, _, hE⟩ := Finset.mem_filter.1 hp
  simp only [residualIndicator, Bool.and_eq_true, decide_eq_true_eq] at hE
  refine Finset.mem_filter.2 ⟨Finset.mem_product.2 ?_, fun k ↦ ?_⟩
  · exact ⟨mem_acceptedSet.2 hE.1.1, mem_acceptedSet.2 hE.1.2⟩
  · exact mem_acceptedSet.2 (hE.2 k)

/-- Descriptor-dependent persistent coordinate set `I_b(y)` for Proposition 3.10
(`prop:persistence`). -/
noncomputable def persistentCoords (ℓ : ℕ)
    (r : Fin ℓ → Fin (paramN ℓ) → Fin (paramN ℓ) → Fin (paramN ℓ)) :
    Bool → BitString (descLen ℓ) → Finset (Fin (2 * (paramN ℓ) ^ 2))
  | false, y =>
      let e := matrixIndexEquiv (paramN ℓ)
      let j := (decodeZeroDesc ℓ y).1
      let A := (decodeZeroDesc ℓ y).2
      let killSet := (Finset.univ.filter fun i : Fin (paramN ℓ) ↦ memList ℓ A i = false).biUnion
        fun i ↦ {e (i, j, false), e (i, j, true)}
      let survPairs := (Finset.univ : Finset (Fin (paramN ℓ) × Fin (paramN ℓ))).filter fun p ↦
        p.1 ≠ p.2 ∧ residualIndicator ℓ r A p.1 p.2 = true
      let witnessSet := survPairs.biUnion fun p ↦ {e (p.1, p.2, false), e (p.2, p.2, true)}
      killSet ∪ witnessSet
  | true, y =>
      let e := matrixIndexEquiv (paramN ℓ)
      let p := decodeOneDesc ℓ y
      let rows : Finset (Fin (paramN ℓ)) :=
        {p.1, p.2} ∪ (Finset.univ.image fun k : Fin ℓ ↦ r k p.1 p.2)
      rows.biUnion fun i ↦
        (Finset.univ : Finset (Fin (paramN ℓ))).biUnion fun j ↦ {e (i, j, false), e (i, j, true)}

/-- **Proposition 3.10 (`prop:persistence`)**, width bound:
`#(persistentCoords ℓ r b y) ≤ 2 * n * (ℓ + 2)`. -/
theorem card_persistentCoords_le {ℓ : ℕ}
    {r : Fin ℓ → Fin (paramN ℓ) → Fin (paramN ℓ) → Fin (paramN ℓ)}
    (hr : IsSparseAssoc ℓ r) (b : Bool) (y : BitString (descLen ℓ)) :
    #(persistentCoords ℓ r b y) ≤ 2 * paramN ℓ * (ℓ + 2) := by
  let e := matrixIndexEquiv (paramN ℓ)
  cases b
  · -- `b = false`: at most `2n + 2L = 2n(ℓ + 1) ≤ 2n(ℓ + 2)` bits.
    unfold persistentCoords
    dsimp only
    let j := (decodeZeroDesc ℓ y).1
    let A := (decodeZeroDesc ℓ y).2
    have hkill : #((Finset.univ.filter fun i : Fin (paramN ℓ) ↦ memList ℓ A i = false).biUnion
        fun i ↦ ({e (i, j, false), e (i, j, true)} : Finset (Fin (2 * (paramN ℓ) ^ 2)))) ≤
        2 * paramN ℓ := by
      refine Finset.card_biUnion_le.trans ?_
      calc ∑ i ∈ Finset.univ.filter (fun i : Fin (paramN ℓ) ↦ memList ℓ A i = false),
            #({e (i, j, false), e (i, j, true)} : Finset (Fin (2 * (paramN ℓ) ^ 2)))
          ≤ ∑ _i ∈ Finset.univ.filter (fun i : Fin (paramN ℓ) ↦ memList ℓ A i = false), 2 :=
            Finset.sum_le_sum fun _ _ ↦ Finset.card_le_two
        _ ≤ paramN ℓ * 2 := by
            simp only [Finset.sum_const, smul_eq_mul]
            exact Nat.mul_le_mul_right 2
              ((Finset.card_le_univ _).trans_eq (Fintype.card_fin (paramN ℓ)))
        _ = 2 * paramN ℓ := Nat.mul_comm _ _
    have hwit : #(((Finset.univ : Finset (Fin (paramN ℓ) × Fin (paramN ℓ))).filter fun p ↦
        p.1 ≠ p.2 ∧ residualIndicator ℓ r A p.1 p.2 = true).biUnion
        fun p ↦ ({e (p.1, p.2, false), e (p.2, p.2, true)} :
          Finset (Fin (2 * (paramN ℓ) ^ 2)))) ≤ 2 * paramL ℓ := by
      refine Finset.card_biUnion_le.trans ?_
      calc ∑ p ∈ (Finset.univ : Finset (Fin (paramN ℓ) × Fin (paramN ℓ))).filter (fun p ↦
              p.1 ≠ p.2 ∧ residualIndicator ℓ r A p.1 p.2 = true),
            #({e (p.1, p.2, false), e (p.2, p.2, true)} : Finset (Fin (2 * (paramN ℓ) ^ 2)))
          ≤ ∑ _p ∈ (Finset.univ : Finset (Fin (paramN ℓ) × Fin (paramN ℓ))).filter (fun p ↦
              p.1 ≠ p.2 ∧ residualIndicator ℓ r A p.1 p.2 = true), 2 :=
            Finset.sum_le_sum fun _ _ ↦ Finset.card_le_two
        _ ≤ paramL ℓ * 2 := by
            simp only [Finset.sum_const, smul_eq_mul]
            exact Nat.mul_le_mul_right 2 (card_survivingPairs_le_paramL hr A)
        _ = 2 * paramL ℓ := Nat.mul_comm _ _
    have hLdef : paramL ℓ = ℓ * paramN ℓ := rfl
    refine (Finset.card_union_le _ _).trans ?_
    nlinarith
  · -- `b = true`: at most `(2 + ℓ) * n * 2 = 2n(ℓ + 2)` bits.
    unfold persistentCoords
    dsimp only
    let p := decodeOneDesc ℓ y
    let rows : Finset (Fin (paramN ℓ)) :=
      {p.1, p.2} ∪ (Finset.univ.image fun k : Fin ℓ ↦ r k p.1 p.2)
    have hrows : #rows ≤ ℓ + 2 := by
      refine (Finset.card_union_le _ _).trans ?_
      have h1 : #({p.1, p.2} : Finset (Fin (paramN ℓ))) ≤ 2 := Finset.card_le_two
      have h2 : #(Finset.univ.image fun k : Fin ℓ ↦ r k p.1 p.2) ≤ ℓ :=
        Finset.card_image_le.trans (by simp)
      omega
    refine Finset.card_biUnion_le.trans ?_
    calc ∑ i ∈ rows, #((Finset.univ : Finset (Fin (paramN ℓ))).biUnion
          fun j ↦ ({e (i, j, false), e (i, j, true)} : Finset (Fin (2 * (paramN ℓ) ^ 2))))
        ≤ ∑ _i ∈ rows, (2 * paramN ℓ) := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          refine Finset.card_biUnion_le.trans ?_
          calc ∑ j : Fin (paramN ℓ),
                #({e (i, j, false), e (i, j, true)} : Finset (Fin (2 * (paramN ℓ) ^ 2)))
              ≤ ∑ _j : Fin (paramN ℓ), 2 := Finset.sum_le_sum fun _ _ ↦ Finset.card_le_two
            _ = 2 * paramN ℓ := by simp [Nat.mul_comm]
      _ = #rows * (2 * paramN ℓ) := by simp
      _ ≤ (ℓ + 2) * (2 * paramN ℓ) := Nat.mul_le_mul_right (2 * paramN ℓ) hrows
      _ = 2 * paramN ℓ * (ℓ + 2) := Nat.mul_comm _ _

/-- **Proposition 3.10 (`prop:persistence`)**, persistence: if `witnessPred ℓ r b x y = true` and
`x'` agrees with `x` on `persistentCoords ℓ r b y`, then `witnessPred ℓ r b x' y = true`. -/
theorem witnessPred_persistent {ℓ : ℕ}
    {r : Fin ℓ → Fin (paramN ℓ) → Fin (paramN ℓ) → Fin (paramN ℓ)}
    (b : Bool) (x x' : BitString (2 * (paramN ℓ) ^ 2)) (y : BitString (descLen ℓ))
    (hacc : witnessPred ℓ r b x y = true)
    (hagree : ∀ idx ∈ persistentCoords ℓ r b y, x' idx = x idx) :
    witnessPred ℓ r b x' y = true := by
  let e := matrixIndexEquiv (paramN ℓ)
  cases b
  · -- `b = false`
    dsimp only [witnessPred] at hacc ⊢
    let j := (decodeZeroDesc ℓ y).1
    let A := (decodeZeroDesc ℓ y).2
    obtain ⟨hK, hR⟩ := isValidZeroDesc_eq_true_iff.1 hacc
    refine isValidZeroDesc_eq_true_iff.2 ⟨?_, ?_⟩
    · intro i
      rcases hK i with hm | h00
      · exact Or.inl hm
      · by_cases hmi : memList ℓ A i = true
        · exact Or.inl hmi
        · right
          have hmf : memList ℓ A i = false := Bool.eq_false_iff.2 hmi
          have h0 : x' (e (i, j, false)) = x (e (i, j, false)) := by
            apply hagree
            unfold persistentCoords
            refine Finset.mem_union_left _ (Finset.mem_biUnion.2 ⟨i, ?_, by simp [e, j]⟩)
            exact Finset.mem_filter.2 ⟨Finset.mem_univ i, hmf⟩
          have h1 : x' (e (i, j, true)) = x (e (i, j, true)) := by
            apply hagree
            unfold persistentCoords
            refine Finset.mem_union_left _ (Finset.mem_biUnion.2 ⟨i, ?_, by simp [e, j]⟩)
            exact Finset.mem_filter.2 ⟨Finset.mem_univ i, hmf⟩
          simpa [matrixEntry, matrixBit, e, j, h0, h1] using h00
    · unfold residualDeficiency at hR ⊢
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff] at hR ⊢
      intro p _ ⟨hne, hE, hZ'⟩
      have h0 : x' (e (p.1, p.2, false)) = x (e (p.1, p.2, false)) := by
        apply hagree
        unfold persistentCoords
        refine Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨p, ?_, by simp [e]⟩)
        exact Finset.mem_filter.2 ⟨Finset.mem_univ p, hne, hE⟩
      have h1 : x' (e (p.2, p.2, true)) = x (e (p.2, p.2, true)) := by
        apply hagree
        unfold persistentCoords
        refine Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨p, ?_, by simp [e]⟩)
        exact Finset.mem_filter.2 ⟨Finset.mem_univ p, hne, hE⟩
      have hZ : nonMatchingWitness (paramN ℓ) x p.1 p.2 = false := by
        simpa [nonMatchingWitness, matrixBit, e, h0, h1] using hZ'
      exact hR (Finset.mem_univ p) ⟨hne, hE, hZ⟩
  · -- `b = true`
    dsimp only [witnessPred] at hacc ⊢
    let p := decodeOneDesc ℓ y
    obtain ⟨hne, hmatch, hassoc⟩ := of_decide_eq_true hacc
    have hrow_eq : ∀ i : Fin (paramN ℓ),
        i = p.1 ∨ i = p.2 ∨ (∃ k : Fin ℓ, r k p.1 p.2 = i) →
        ∀ j : Fin (paramN ℓ), matrixEntry (paramN ℓ) x' i j = matrixEntry (paramN ℓ) x i j := by
      intro i hi j
      have hi_mem : i ∈ ({p.1, p.2} ∪ Finset.univ.image fun k : Fin ℓ ↦ r k p.1 p.2) := by
        rcases hi with rfl | rfl | ⟨k, rfl⟩
        · exact Finset.mem_union_left _ (by simp)
        · exact Finset.mem_union_left _ (by simp)
        · exact Finset.mem_union_right _ (Finset.mem_image.2 ⟨k, Finset.mem_univ k, rfl⟩)
      have h0 : x' (e (i, j, false)) = x (e (i, j, false)) := by
        apply hagree
        unfold persistentCoords
        exact Finset.mem_biUnion.2 ⟨i, hi_mem,
          Finset.mem_biUnion.2 ⟨j, Finset.mem_univ j, by simp [e]⟩⟩
      have h1 : x' (e (i, j, true)) = x (e (i, j, true)) := by
        apply hagree
        unfold persistentCoords
        exact Finset.mem_biUnion.2 ⟨i, hi_mem,
          Finset.mem_biUnion.2 ⟨j, Finset.mem_univ j, by simp [e]⟩⟩
      simp [matrixEntry, matrixBit, e, h0, h1]
    refine decide_eq_true ⟨hne, ?_, ?_⟩
    · refine decide_eq_true fun j ↦ ?_
      rw [hrow_eq p.1 (Or.inl rfl) j, hrow_eq p.2 (Or.inr (Or.inl rfl)) j]
      exact (of_decide_eq_true hmatch) j
    · intro k
      rw [isBadRow, decide_eq_false_iff_not]
      rintro ⟨j, hj⟩
      rw [hrow_eq (r k p.1 p.2) (Or.inr (Or.inr ⟨k, rfl⟩)) j] at hj
      have hk := hassoc k
      rw [isBadRow, decide_eq_false_iff_not] at hk
      exact hk ⟨j, hj⟩

/-- **Lemma 3.9 (`lem:certificates`)**: `n ≤ C(f) ≤ 2n(ℓ + 2)` for `ℓ ≥ 1` and sparse `r`. -/
theorem basePartialFn_certificateComplexity_bounds {ℓ : ℕ} (hℓ : 1 ≤ ℓ)
    {r : Fin ℓ → Fin (paramN ℓ) → Fin (paramN ℓ) → Fin (paramN ℓ)}
    (hr : IsSparseAssoc ℓ r) :
    paramN ℓ ≤ partialCertificateComplexity (basePartialFn ℓ r) ∧
    partialCertificateComplexity (basePartialFn ℓ r) ≤ 2 * paramN ℓ * (ℓ + 2) := by
  constructor
  · -- Lower bound: `C₁(f, 1^{2n²}) ≥ n`.
    let x1 : BitString (2 * (paramN ℓ) ^ 2) := fun _ ↦ true
    have hn2 : 2 ≤ paramN ℓ := by
      change 2 ≤ 2 ^ ℓ
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ ℓ := Nat.pow_le_pow_right (by norm_num) hℓ
    have hx1_true : basePartialFn ℓ r x1 = some true := by
      rw [basePartialFn_eq_some_iff hℓ]
      refine ⟨encodeOneDesc ℓ (⟨0, by omega⟩, ⟨1, by omega⟩), ?_⟩
      simp only [witnessPred, decodeOneDesc_encodeOneDesc hℓ, isCleanMatchingPair,
        decide_eq_true_eq]
      refine ⟨by simp [Fin.ext_iff], ?_, ?_⟩
      · refine decide_eq_true fun j ↦ by simp [entriesMatch, matrixEntry, matrixBit, x1]
      · intro k
        rw [isBadRow, decide_eq_false_iff_not]
        rintro ⟨j, hj⟩
        simp [matrixEntry, matrixBit, x1] at hj
    refine le_trans ?_ (le_partialCertificateComplexity hx1_true)
    refine le_sigmaCertificateComplexityAt_of_set (by simp [hx1_true]) fun S hS ↦ ?_
    by_contra hlt
    push Not at hlt
    let e := matrixIndexEquiv (paramN ℓ)
    let touchedCols : Finset (Fin (paramN ℓ)) := S.image fun idx ↦ (e.symm idx).2.1
    have hcard_touched : #touchedCols < paramN ℓ := (Finset.card_image_le).trans_lt hlt
    have hne : (Finset.univ \ touchedCols).Nonempty := by
      refine Finset.card_pos.1 ?_
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
      omega
    obtain ⟨j₀, hj₀⟩ := hne
    have hj₀_free : j₀ ∉ touchedCols := (Finset.mem_sdiff.1 hj₀).2
    let x' : BitString (2 * (paramN ℓ) ^ 2) := fun idx ↦
      if (e.symm idx).2.1 = j₀ then false else true
    have hagree : ∀ idx ∈ S, x' idx = x1 idx := by
      intro idx hidx
      have hne_col : (e.symm idx).2.1 ≠ j₀ := fun heq ↦
        hj₀_free (Finset.mem_image.2 ⟨idx, hidx, heq⟩)
      simp [x', x1, hne_col]
    -- Construct valid `0`-descriptor `(j₀, const 0)` on `x'`.
    have hMpos : 1 ≤ paramM ℓ := one_le_paramM hℓ
    let row0 : Fin (paramN ℓ) := ⟨0, by omega⟩
    let A0 : Fin (paramM ℓ) → Fin (paramN ℓ) := fun _ ↦ row0
    have hvalid : isValidZeroDesc ℓ r x' j₀ A0 = true := by
      refine isValidZeroDesc_eq_true_iff.2 ⟨?_, ?_⟩
      · intro i
        right
        simp [matrixEntry, matrixBit, x', e]
      · unfold residualDeficiency
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro p _ ⟨hne_p, hE, _⟩
        simp only [residualIndicator, Bool.and_eq_true] at hE
        obtain ⟨_, h1⟩ := exists_eq_of_memList_eq_true hE.1.1
        obtain ⟨_, h2⟩ := exists_eq_of_memList_eq_true hE.1.2
        exact hne_p (h1.symm.trans h2)
    have hx'_false : basePartialFn ℓ r x' = some false :=
      (basePartialFn_eq_some_iff hℓ x' false).2 ⟨encodeZeroDesc ℓ j₀ A0, by
        simp [witnessPred, decodeZeroDesc_encodeZeroDesc, hvalid]⟩
    have hmem := (isSigmaCertSet_iff.1 hS) x' hagree
    rw [Set.mem_singleton_iff, hx'_false] at hmem
    cases hmem
  · -- Upper bound from persistence.
    refine partialCertificateComplexity_le ?_ ?_
    · refine oneSidedCertificateComplexity_le fun x hx ↦ ?_
      obtain ⟨y, hy⟩ := (basePartialFn_eq_some_iff hℓ x false).1 hx
      refine (sigmaCertificateComplexityAt_le_of_set (S := persistentCoords ℓ r false y)
        (isSigmaCertSet_iff.2 fun x' hx' ↦ ?_)).trans (card_persistentCoords_le hr false y)
      rw [Set.mem_singleton_iff, basePartialFn_eq_some_iff hℓ]
      exact ⟨y, witnessPred_persistent false x x' y hy hx'⟩
    · refine oneSidedCertificateComplexity_le fun x hx ↦ ?_
      obtain ⟨y, hy⟩ := (basePartialFn_eq_some_iff hℓ x true).1 hx
      refine (sigmaCertificateComplexityAt_le_of_set (S := persistentCoords ℓ r true y)
        (isSigmaCertSet_iff.2 fun x' hx' ↦ ?_)).trans (card_persistentCoords_le hr true y)
      rw [Set.mem_singleton_iff, basePartialFn_eq_some_iff hℓ]
      exact ⟨y, witnessPred_persistent true x x' y hy hx'⟩

/-! ### Section 3.4 (`sec:hardness`): Diagonal input and Lemma 3.11 (`lem:B`) -/

/-- The diagonal hard input `z ∈ {0, 1}^{2n²}`: `z_{i,i} = (1, 0)` and `z_{i,j} = (0, 1)` for
`i ≠ j`. -/
def diagonalInput (n : ℕ) : BitString (2 * n ^ 2) :=
  fun idx ↦
    let p := (matrixIndexEquiv n).symm idx
    if p.2.2 = false then decide (p.1 = p.2.1) else decide (p.1 ≠ p.2.1)

/-- Explicit entries of `diagonalInput`. -/
theorem matrixEntry_diagonalInput (n : ℕ) (i j : Fin n) :
    matrixEntry n (diagonalInput n) i j = (decide (i = j), decide (i ≠ j)) := by
  simp [matrixEntry, matrixBit, diagonalInput]

/-- **Lemma 3.11 (`lem:B`)**, part 1: the diagonal input `z` is a `*`-input (`f(z) = none`). -/
theorem diagonalInput_mem_star {ℓ : ℕ} (hℓ : 1 ≤ ℓ)
    {r : Fin ℓ → Fin (paramN ℓ) → Fin (paramN ℓ) → Fin (paramN ℓ)} :
    basePartialFn ℓ r (diagonalInput (paramN ℓ)) = none := by
  let z := diagonalInput (paramN ℓ)
  cases hval : basePartialFn ℓ r z with
  | none => rfl
  | some b =>
    exfalso
    cases b
    · -- `f z = some false` is impossible since `|S_A| ≤ M < n` and `z` has no bad rows.
      obtain ⟨y, hy⟩ := (basePartialFn_eq_some_iff hℓ z false).1 hval
      dsimp only [witnessPred] at hy
      let j := (decodeZeroDesc ℓ y).1
      let A := (decodeZeroDesc ℓ y).2
      obtain ⟨hK, _⟩ := isValidZeroDesc_eq_true_iff.1 hy
      have hlt : #(acceptedSet ℓ A) < 2 ^ ℓ :=
        (card_acceptedSet_le A).trans_lt (paramM_lt_paramN hℓ)
      have hne : (Finset.univ \ acceptedSet ℓ A).Nonempty := by
        refine Finset.card_pos.1 ?_
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
        omega
      obtain ⟨i, hi⟩ := hne
      have hi_not : memList ℓ A i ≠ true := by
        have hnm := (Finset.mem_sdiff.1 hi).2
        simpa [mem_acceptedSet] using hnm
      rcases hK i with hm | h00
      · exact hi_not hm
      · rw [matrixEntry_diagonalInput] at h00
        by_cases hij : i = j <;> simp [hij] at h00
    · -- `f z = some true` is impossible since no two distinct rows of `z` match.
      obtain ⟨y, hy⟩ := (basePartialFn_eq_some_iff hℓ z true).1 hval
      dsimp only [witnessPred] at hy
      obtain ⟨hne, hmatch, _⟩ := of_decide_eq_true hy
      have hcol := (of_decide_eq_true hmatch) (decodeOneDesc ℓ y).1
      rw [matrixEntry_diagonalInput, matrixEntry_diagonalInput] at hcol
      simp [entriesMatch, hne.symm] at hcol

/-- **Lemma 3.11 (`lem:B`)**, part 2: `C_{\bar 1}(f, z) ≥ n(n - 1) / 2`. -/
theorem diagonalInput_coCertOne_ge {ℓ : ℕ} (hℓ : 1 ≤ ℓ)
    {r : Fin ℓ → Fin (paramN ℓ) → Fin (paramN ℓ) → Fin (paramN ℓ)} :
    paramN ℓ * (paramN ℓ - 1) / 2 ≤
      coCertificateComplexityAt (basePartialFn ℓ r) true (diagonalInput (paramN ℓ)) := by
  let z := diagonalInput (paramN ℓ)
  let e := matrixIndexEquiv (paramN ℓ)
  refine le_coCertificateComplexityAt (diagonalInput_mem_star hℓ) fun ρ hρA hlt ↦ ?_
  -- Count ordered pairs `(a, b)` with `a < b`: there are `n(n - 1)/2` of them.
  let pairs : Finset (Fin (paramN ℓ) × Fin (paramN ℓ)) := Finset.univ.filter fun p ↦ p.1 < p.2
  have hpairs_card : #pairs = paramN ℓ * (paramN ℓ - 1) / 2 := by
    have hsym : 2 * #pairs + paramN ℓ = paramN ℓ * paramN ℓ := by
      let pairsGT : Finset (Fin (paramN ℓ) × Fin (paramN ℓ)) :=
        Finset.univ.filter fun p ↦ p.2 < p.1
      let diag : Finset (Fin (paramN ℓ) × Fin (paramN ℓ)) :=
        Finset.univ.filter fun p ↦ p.1 = p.2
      have hgt_eq : #pairsGT = #pairs := by
        refine Finset.card_bij (fun p _ ↦ Prod.swap p) ?_ ?_ ?_
        · intro p hp
          exact Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 hp).2⟩
        · intro _ _ _ _ h; exact Prod.swap_injective h
        · intro p hp
          exact ⟨Prod.swap p, Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 hp).2⟩,
            Prod.swap_swap p⟩
      have hdiag_card : #diag = paramN ℓ := by
        have hbij : diag = Finset.univ.image fun i : Fin (paramN ℓ) ↦ (i, i) := by
          ext ⟨a, b⟩
          simp [diag, eq_comm]
        rw [hbij, Finset.card_image_of_injective _ fun _ _ h ↦ (Prod.mk.inj h).1]
        simp
      have hunion : pairs ∪ pairsGT ∪ diag = Finset.univ := by
        ext ⟨a, b⟩
        simp only [pairs, pairsGT, diag, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
          true_and, iff_true]
        rcases lt_trichotomy a b with h | h | h
        · exact Or.inl (Or.inl h)
        · exact Or.inr h
        · exact Or.inl (Or.inr h)
      have hd1 : Disjoint pairs pairsGT := Finset.disjoint_left.2 fun p h1 h2 ↦
        lt_asymm (Finset.mem_filter.1 h1).2 (Finset.mem_filter.1 h2).2
      have hd2 : Disjoint (pairs ∪ pairsGT) diag := Finset.disjoint_left.2 fun p h1 h2 ↦ by
        have heq := (Finset.mem_filter.1 h2).2
        rcases Finset.mem_union.1 h1 with hl | hr
        · exact (ne_of_lt (Finset.mem_filter.1 hl).2) heq
        · exact (ne_of_gt (Finset.mem_filter.1 hr).2) heq
      have htot := congrArg Finset.card hunion
      rw [Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1, hgt_eq, hdiag_card,
        Finset.card_univ, Fintype.card_prod, Fintype.card_fin] at htot
      omega
    have harith : ∀ c m : ℕ, 2 * c + m = m * m → c = m * (m - 1) / 2 := by
      intro c m hm
      cases m with
      | zero => simp at hm ⊢; omega
      | succ m' =>
        have hsq : (m' + 1) * (m' + 1) = (m' + 1) * m' + (m' + 1) := by ring
        simp only [Nat.add_sub_cancel]
        omega
    exact harith #pairs (paramN ℓ) hsym
  -- Map each pair `p = (a, b)` with `a < b` to the 2-element coordinate set
  -- `{e (a, b, false), e (b, a, false)}`; these sets are pairwise disjoint.
  let slot (p : Fin (paramN ℓ) × Fin (paramN ℓ)) : Finset (Fin (2 * (paramN ℓ) ^ 2)) :=
    {e (p.1, p.2, false), e (p.2, p.1, false)}
  have hslot_disj : (pairs : Set (Fin (paramN ℓ) × Fin (paramN ℓ))).PairwiseDisjoint slot := by
    intro p hp q hq hpq
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro idx h1 h2
    have hplt : p.1 < p.2 := (Finset.mem_filter.1 hp).2
    have hqlt : q.1 < q.2 := (Finset.mem_filter.1 hq).2
    simp only [slot, Finset.mem_insert, Finset.mem_singleton] at h1 h2
    rcases h1 with rfl | rfl <;> rcases h2 with h | h
    · exact hpq (Prod.ext (Prod.mk.inj (e.injective h)).1
        (Prod.mk.inj (Prod.mk.inj (e.injective h)).2).1)
    · have h' := e.injective h
      have h1' : p.1 = q.2 := (Prod.mk.inj h').1
      have h2' : p.2 = q.1 := (Prod.mk.inj (Prod.mk.inj h').2).1
      exact lt_asymm hplt (by rw [h1', h2']; exact hqlt)
    · have h' := e.injective h
      have h1' : p.2 = q.1 := (Prod.mk.inj h').1
      have h2' : p.1 = q.2 := (Prod.mk.inj (Prod.mk.inj h').2).1
      exact lt_asymm hplt (by rw [h1', h2']; exact hqlt)
    · exact hpq (Prod.ext (Prod.mk.inj (Prod.mk.inj (e.injective h)).2).1
        (Prod.mk.inj (e.injective h)).1)
  -- Since `size ρ < #pairs`, some pair `p ∈ pairs` has `Disjoint (slot p) (support ρ)`.
  have hex_free : ∃ p ∈ pairs, Disjoint (slot p) (support ρ) := by
    by_contra hnone
    push Not at hnone
    have hle : #pairs ≤ #(support ρ) := by
      have h1 : #pairs ≤ #(pairs.biUnion fun p ↦ slot p ∩ support ρ) :=
        Finset.card_le_card_biUnion
          (fun p hp q hq hpq ↦ Disjoint.mono Finset.inter_subset_left Finset.inter_subset_left
            (hslot_disj hp hq hpq))
          (fun p hp ↦ Finset.not_disjoint_iff.1 (hnone p hp) |> fun ⟨idx, h1, h2⟩ ↦
            ⟨idx, Finset.mem_inter.2 ⟨h1, h2⟩⟩)
      have h2 : #(pairs.biUnion fun p ↦ slot p ∩ support ρ) ≤ #(support ρ) :=
        Finset.card_le_card (Finset.biUnion_subset.2 fun _ _ ↦ Finset.inter_subset_right)
      exact h1.trans h2
    exact not_lt_of_ge hle (hpairs_card ▸ hlt)
  obtain ⟨⟨a, b⟩, hab_mem, hab_disj⟩ := hex_free
  have hab_lt : a < b := (Finset.mem_filter.1 hab_mem).2
  have hab_ne : a ≠ b := ne_of_lt hab_lt
  -- Flip `(a, b, false)` and `(b, a, false)` to `true` in `z`.
  let x' : BitString (2 * (paramN ℓ) ^ 2) := fun idx ↦
    if idx = e (a, b, false) ∨ idx = e (b, a, false) then true else z idx
  refine ⟨x', ?_, ?_⟩
  · intro idx bit hρi
    have hmem_sup : idx ∈ support ρ := mem_support.2 (by simp [hρi])
    have hnot : idx ∉ slot (a, b) := Finset.disjoint_right.1 hab_disj hmem_sup
    have hcond : ¬ (idx = e (a, b, false) ∨ idx = e (b, a, false)) := by
      simpa [slot] using hnot
    simp only [x', hcond, ↓reduceIte]
    exact hρA idx bit hρi
  · rw [basePartialFn_eq_some_iff hℓ]
    refine ⟨encodeOneDesc ℓ (a, b), ?_⟩
    simp only [witnessPred, decodeOneDesc_encodeOneDesc hℓ, isCleanMatchingPair, decide_eq_true_eq]
    refine ⟨hab_ne, ?_, ?_⟩
    · -- Rows `a` and `b` match in every column `j`.
      refine decide_eq_true fun j ↦ ?_
      by_cases hja : j = a
      · subst j
        have h1 : matrixBit (paramN ℓ) x' a a false = true := by
          simp [matrixBit, x', e, z, diagonalInput]
        have h2 : matrixBit (paramN ℓ) x' b a false = true := by
          simp [matrixBit, x', e]
        simp [entriesMatch, matrixEntry, h1, h2]
      · by_cases hjb : j = b
        · subst j
          have h1 : matrixBit (paramN ℓ) x' a b false = true := by
            simp [matrixBit, x', e]
          have h2 : matrixBit (paramN ℓ) x' b b false = true := by
            simp [matrixBit, x', e, z, diagonalInput]
          simp [entriesMatch, matrixEntry, h1, h2]
        · have h1 : matrixBit (paramN ℓ) x' a j true = true := by
            have hne1 : e (a, j, true) ≠ e (a, b, false) := fun h ↦ by
              have := (Prod.mk.inj (Prod.mk.inj (e.injective h)).2).2; cases this
            have hne2 : e (a, j, true) ≠ e (b, a, false) := fun h ↦ by
              have := (Prod.mk.inj (Prod.mk.inj (e.injective h)).2).2; cases this
            simp [matrixBit, x', e, z, hne1, hne2, diagonalInput, Ne.symm hja]
          have h2 : matrixBit (paramN ℓ) x' b j true = true := by
            have hne1 : e (b, j, true) ≠ e (a, b, false) := fun h ↦ by
              have := (Prod.mk.inj (Prod.mk.inj (e.injective h)).2).2; cases this
            have hne2 : e (b, j, true) ≠ e (b, a, false) := fun h ↦ by
              have := (Prod.mk.inj (Prod.mk.inj (e.injective h)).2).2; cases this
            simp [matrixBit, x', e, z, hne1, hne2, diagonalInput, Ne.symm hjb]
          simp [entriesMatch, matrixEntry, h1, h2]
    · -- `x'` has no bad rows (only flipped `false` to `true`).
      intro k
      rw [isBadRow, decide_eq_false_iff_not]
      rintro ⟨j, hj⟩
      have h0 : matrixBit (paramN ℓ) x' (r k a b) j false = false := (Prod.mk.inj hj).1
      have h1 : matrixBit (paramN ℓ) x' (r k a b) j true = false := (Prod.mk.inj hj).2
      have hnot_true : ¬ (e (r k a b, j, true) = e (a, b, false) ∨
          e (r k a b, j, true) = e (b, a, false)) := by
        rintro (h | h) <;>
          exact absurd (Prod.mk.inj (Prod.mk.inj (e.injective h)).2).2 (by decide)
      simp only [matrixBit, x', e, z, hnot_true, ↓reduceIte, diagonalInput,
        Equiv.symm_apply_apply] at h1
      have heq : r k a b = j := by simpa using h1
      simp only [matrixBit, x', e] at h0
      simp [z, diagonalInput, heq] at h0

/-- **Lemma 3.11 (`lem:B`)**, part 3: `C_{\bar 0}(f, z) ≥ n * M`. -/
theorem diagonalInput_coCertZero_ge {ℓ : ℕ} (hℓ : 1 ≤ ℓ)
    {r : Fin ℓ → Fin (paramN ℓ) → Fin (paramN ℓ) → Fin (paramN ℓ)} :
    paramN ℓ * paramM ℓ ≤
      coCertificateComplexityAt (basePartialFn ℓ r) false (diagonalInput (paramN ℓ)) := by
  let z := diagonalInput (paramN ℓ)
  let e := matrixIndexEquiv (paramN ℓ)
  have hn_pos : 0 < paramN ℓ := by positivity
  have hM_lt : paramM ℓ < paramN ℓ := paramM_lt_paramN hℓ
  refine le_coCertificateComplexityAt (diagonalInput_mem_star hℓ) fun ρ hρA hlt ↦ ?_
  -- Averaging over the `n` columns: find a column `j` with fewer than `M` bits in `support ρ`.
  let colBits (j : Fin (paramN ℓ)) : Finset (Fin (2 * (paramN ℓ) ^ 2)) :=
    (support ρ).filter fun idx ↦ (e.symm idx).2.1 = j
  have hsum_cols : ∑ j : Fin (paramN ℓ), #(colBits j) = size ρ := by
    rw [size, Finset.card_eq_sum_card_fiberwise (f := fun idx ↦ (e.symm idx).2.1) (t := Finset.univ)
      fun _ _ ↦ Finset.mem_univ _]
  have hex_col : ∃ j : Fin (paramN ℓ), #(colBits j) < paramM ℓ := by
    by_contra hall
    push Not at hall
    have hge : paramN ℓ * paramM ℓ ≤ ∑ j : Fin (paramN ℓ), #(colBits j) := by
      calc paramN ℓ * paramM ℓ = ∑ _j : Fin (paramN ℓ), paramM ℓ := by simp
        _ ≤ ∑ j : Fin (paramN ℓ), #(colBits j) := Finset.sum_le_sum fun j _ ↦ hall j
    omega
  obtain ⟨j₀, hj₀⟩ := hex_col
  -- Let `S` be the rows touched by `ρ` in column `j₀`; then `#S ≤ #(colBits j₀) < M`.
  let S : Finset (Fin (paramN ℓ)) := (colBits j₀).image fun idx ↦ (e.symm idx).1
  have hScard : #S ≤ paramM ℓ := (Finset.card_image_le).trans hj₀.le
  -- Form `x'` from `z` by zeroing out `(i, j₀)` for every `i ∉ S`.
  let x' : BitString (2 * (paramN ℓ) ^ 2) := fun idx ↦
    if (e.symm idx).2.1 = j₀ ∧ (e.symm idx).1 ∉ S then false else z idx
  have hx'_agree : Agrees ρ x' := by
    intro idx b hρi
    have hmem_sup : idx ∈ support ρ := mem_support.2 (by simp [hρi])
    have hnot : ¬ ((e.symm idx).2.1 = j₀ ∧ (e.symm idx).1 ∉ S) := by
      rintro ⟨hcol, hiS⟩
      apply hiS
      exact Finset.mem_image.2 ⟨idx, Finset.mem_filter.2 ⟨hmem_sup, hcol⟩, rfl⟩
    simp only [x', hnot, ↓reduceIte]
    exact hρA idx b hρi
  -- Build the sorted padded row list `A` for `S`.
  let A : Fin (paramM ℓ) → Fin (paramN ℓ) := sortedPadList hn_pos S
  have hAmono : Monotone A := sortedPadList_monotone hn_pos S
  have hvalid : isValidZeroDesc ℓ r x' j₀ A = true := by
    refine isValidZeroDesc_eq_true_iff.2 ⟨?_, ?_⟩
    · -- Condition `(K)`: every row `i ∉ S` is zeroed in column `j₀`, and every `i ∈ S` is in `S_A`.
      intro i
      by_cases hiS : i ∈ S
      · left
        rw [memList_eq_true_iff_of_monotone hM_lt hAmono]
        exact (exists_sortedPadList_eq_iff_of_nonempty hn_pos ⟨i, hiS⟩ hScard i).2 hiS
      · right
        simp [matrixEntry, matrixBit, x', e, hiS]
    · -- Condition `(R)`: every distinct pair `(u, v)` has `Z_{u,v}(x') = 1`, since `z` already
      -- has `z_{u,v,1} = 0` (`u ≠ v`) and `z_{v,v,2} = 0`, and `x'` only flips `true` to `false`.
      unfold residualDeficiency
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro p _ ⟨hne, _, hZf⟩
      have h0 : matrixBit (paramN ℓ) x' p.1 p.2 false = false := by
        simp only [matrixBit, x', e, Equiv.symm_apply_apply]
        split_ifs
        · rfl
        · simp [z, diagonalInput, hne]
      have h1 : matrixBit (paramN ℓ) x' p.2 p.2 true = false := by
        simp only [matrixBit, x', e, Equiv.symm_apply_apply]
        split_ifs
        · rfl
        · simp [z, diagonalInput]
      simp [nonMatchingWitness, h0, h1] at hZf
  refine ⟨x', hx'_agree, ?_⟩
  rw [basePartialFn_eq_some_iff hℓ]
  exact ⟨encodeZeroDesc ℓ j₀ A, by simp [witnessPred, decodeZeroDesc_encodeZeroDesc, hvalid]⟩

/-! ### Remark 3.12 (`rem:holeE`): Inclusion into the unstructured partial function `f'` -/

/-- The unstructured partial function `f'` of Balodis (`[Bal]`): `f'(x) = 1` iff `x` has a clean
matching pair; `f'(x) = 0` iff there is a partial assignment of size `≤ (2ℓ + 2) n` consistent
with `x` ruling out clean matching pairs; `*` otherwise. -/
noncomputable def unstructuredPartialFn (ℓ : ℕ)
    (r : Fin ℓ → Fin (paramN ℓ) → Fin (paramN ℓ) → Fin (paramN ℓ)) :
    PartialBooleanFunction (2 * (paramN ℓ) ^ 2) := by
  classical
  exact fun x ↦
    if ∃ p, isCleanMatchingPair (paramN ℓ) ℓ r x p = true then some true
    else if ∃ ρ : QueryComplexity.PartialAssignment (2 * (paramN ℓ) ^ 2),
        Agrees ρ x ∧ size ρ ≤ (2 * ℓ + 2) * paramN ℓ ∧
          ∀ x', Agrees ρ x' → ¬ ∃ p, isCleanMatchingPair (paramN ℓ) ℓ r x' p = true then
      some false
    else none

/-- **Remark 3.12 (`rem:holeE`)**: Every `0`-input of `f` is also a `0`-input of `f'`. -/
theorem basePartialFn_zero_subset_unstructured {ℓ : ℕ} (hℓ : 1 ≤ ℓ)
    {r : Fin ℓ → Fin (paramN ℓ) → Fin (paramN ℓ) → Fin (paramN ℓ)}
    (hr : IsSparseAssoc ℓ r) {x : BitString (2 * (paramN ℓ) ^ 2)}
    (hx : basePartialFn ℓ r x = some false) :
    unstructuredPartialFn ℓ r x = some false := by
  classical
  obtain ⟨y, hy⟩ := (basePartialFn_eq_some_iff hℓ x false).1 hx
  have hno1 : ¬ ∃ p, isCleanMatchingPair (paramN ℓ) ℓ r x p = true := by
    rintro ⟨p, hp⟩
    exact not_cleanMatchingPair_of_validZeroDesc hy hp
  let S := persistentCoords ℓ r false y
  have hScard : #S ≤ (2 * ℓ + 2) * paramN ℓ := by
    let e := matrixIndexEquiv (paramN ℓ)
    let j := (decodeZeroDesc ℓ y).1
    let A := (decodeZeroDesc ℓ y).2
    have hkill : #((Finset.univ.filter fun i : Fin (paramN ℓ) ↦ memList ℓ A i = false).biUnion
        fun i ↦ ({e (i, j, false), e (i, j, true)} : Finset (Fin (2 * (paramN ℓ) ^ 2)))) ≤
        2 * paramN ℓ := by
      refine Finset.card_biUnion_le.trans ?_
      calc ∑ i ∈ Finset.univ.filter (fun i : Fin (paramN ℓ) ↦ memList ℓ A i = false),
            #({e (i, j, false), e (i, j, true)} : Finset (Fin (2 * (paramN ℓ) ^ 2)))
          ≤ ∑ _i ∈ Finset.univ.filter (fun i : Fin (paramN ℓ) ↦ memList ℓ A i = false), 2 :=
            Finset.sum_le_sum fun _ _ ↦ Finset.card_le_two
        _ ≤ paramN ℓ * 2 := by
            simp only [Finset.sum_const, smul_eq_mul]
            exact Nat.mul_le_mul_right 2
              ((Finset.card_le_univ _).trans_eq (Fintype.card_fin (paramN ℓ)))
        _ = 2 * paramN ℓ := Nat.mul_comm _ _
    have hwit : #(((Finset.univ : Finset (Fin (paramN ℓ) × Fin (paramN ℓ))).filter fun p ↦
        p.1 ≠ p.2 ∧ residualIndicator ℓ r A p.1 p.2 = true).biUnion
        fun p ↦ ({e (p.1, p.2, false), e (p.2, p.2, true)} :
          Finset (Fin (2 * (paramN ℓ) ^ 2)))) ≤ 2 * paramL ℓ := by
      refine Finset.card_biUnion_le.trans ?_
      calc ∑ p ∈ (Finset.univ : Finset (Fin (paramN ℓ) × Fin (paramN ℓ))).filter (fun p ↦
              p.1 ≠ p.2 ∧ residualIndicator ℓ r A p.1 p.2 = true),
            #({e (p.1, p.2, false), e (p.2, p.2, true)} : Finset (Fin (2 * (paramN ℓ) ^ 2)))
          ≤ ∑ _p ∈ (Finset.univ : Finset (Fin (paramN ℓ) × Fin (paramN ℓ))).filter (fun p ↦
              p.1 ≠ p.2 ∧ residualIndicator ℓ r A p.1 p.2 = true), 2 :=
            Finset.sum_le_sum fun _ _ ↦ Finset.card_le_two
        _ ≤ paramL ℓ * 2 := by
            simp only [Finset.sum_const, smul_eq_mul]
            exact Nat.mul_le_mul_right 2 (card_survivingPairs_le_paramL hr A)
        _ = 2 * paramL ℓ := Nat.mul_comm _ _
    have hLdef : paramL ℓ = ℓ * paramN ℓ := rfl
    have hsum : 2 * paramN ℓ + 2 * paramL ℓ = (2 * ℓ + 2) * paramN ℓ := by rw [hLdef]; ring
    dsimp only [S, persistentCoords]
    exact (Finset.card_union_le _ _).trans ((Nat.add_le_add hkill hwit).trans_eq hsum)
  unfold unstructuredPartialFn
  simp only [hno1, ↓reduceIte]
  have hex : ∃ ρ : QueryComplexity.PartialAssignment (2 * (paramN ℓ) ^ 2),
      Agrees ρ x ∧ size ρ ≤ (2 * ℓ + 2) * paramN ℓ ∧
        ∀ x', Agrees ρ x' → ¬ ∃ p, isCleanMatchingPair (paramN ℓ) ℓ r x' p = true := by
    refine ⟨QueryComplexity.restrict x S, agrees_restrict_iff.2 fun _ _ ↦ rfl,
      by simpa [size] using hScard, ?_⟩
    rintro x' hx' ⟨p, hp⟩
    have hy' := witnessPred_persistent false x x' y hy (agrees_restrict_iff.1 hx')
    exact not_cleanMatchingPair_of_validZeroDesc hy' hp
  simp only [hex, ↓reduceIte]

end Papers.arxiv_2608_30351
