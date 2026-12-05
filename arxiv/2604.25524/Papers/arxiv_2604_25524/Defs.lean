module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: GunSik Min, Youshin Chung, Yujin Kang, Jun
   Heo, "Defect-Adaptive Lattice Surgery on Irregular Boundary Surface-Code Patches",
   arXiv:2604.25524, https://arxiv.org/abs/2604.25524. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Field.ZMod
public import PaperLib.InformationTheory.Coding.CSSCode.Basic
public import PaperLib.InformationTheory.Coding.StabilizerCode.Basic
public import TauCeti.InformationTheory.Coding.Matrix

import Mathlib.Data.Finset.NoncommProd

/-!
# Defect-Adaptive Lattice Surgery: Core Definitions and Seam Grammars

Core algebraic and quantum-code definitions for the formalization of
"Defect-Adaptive Lattice Surgery on Irregular Boundary Surface-Code Patches"
(`arXiv:2604.25524`, Sections 2 and 3).

## Main definitions

* `Papers.arxiv_2604_25524.PauliType`: merge Pauli type $P \in \{X, Z\}$ with involution
  `PauliType.opp` exchanging $X \leftrightarrow Z$ and embedding `PauliType.pauliOp` into
  `InformationTheory.Coding.PauliOp`.
* `Papers.arxiv_2604_25524.cssSwapXZ` and `Papers.arxiv_2604_25524.cssPauliStabilizer`:
  $X \leftrightarrow Z$ duality and same-type stabilizer subspaces on canonical
  `InformationTheory.Coding.CSSCode`.
* `Papers.arxiv_2604_25524.SeamGrammar`: an admissible effective seam-measurement grammar
  comprising the effective seam matrix $E_P$, separated-state same-type constraints
  $H_P^{\mathrm{sep}}$, retained opposite-type effective constraints $H_{\bar{P}}^{\mathrm{eff}}$,
  raw schedule-tagged gauges $G_P$, and linear inference map $\widetilde{O}_P$ satisfying
  source-admissibility $\widetilde{O}_P G_P = E_P$ and opposite-type compatibility
  $E_P (H_{\bar{P}}^{\mathrm{eff}})^\top = 0$.
* `Papers.arxiv_2604_25524.IsAdmissibleSeamCandidate` and
  `Papers.arxiv_2604_25524.filterAdmissibleSeamGrammar`: the three local admissibility conditions
  of Section 3.2 (`main.tex:300-305`) and Algorithm 1 Step 1 (`main.tex:380`).
* `Papers.arxiv_2604_25524.SeamGrammar.IsExecutable`: physical realizability of a target logical
  operator $\bm{\ell}$ as a product of effective seam rows agreeing with
  $\mathrm{Pauli}_P(\bm{\ell})$ on a separated pre-merge CSS code subspace.

## Source correspondence

* `main.tex`, Sections 2–3.
-/

public section

namespace Papers.arxiv_2604_25524

open Matrix
open InformationTheory.Coding (CSSCode PauliOp QubitHilbert StabilizerCode)
open QuantumCoding.CSSCode (support)

/-- Merge Pauli type $P \in \{X, Z\}$ (`main.tex:310`). -/
inductive PauliType where
  /-- $X$-type Pauli merge ($X_L \otimes X_L$). -/
  | X
  /-- $Z$-type Pauli merge ($Z_L \otimes Z_L$). -/
  | Z
  deriving DecidableEq, Repr

namespace PauliType

/-- Opposite Pauli type $\bar{P}$, exchanging $X \leftrightarrow Z$. -/
@[expose] def opp : PauliType → PauliType
  | .X => .Z
  | .Z => .X

/-- Applying `opp` twice is the identity. -/
@[simp] theorem opp_opp (P : PauliType) : P.opp.opp = P := by
  cases P <;> rfl

/-- `opp` on `X` is `Z`. -/
@[simp] theorem opp_X : PauliType.X.opp = PauliType.Z := by rfl

/-- `opp` on `Z` is `X`. -/
@[simp] theorem opp_Z : PauliType.Z.opp = PauliType.X := by rfl

/-- Pure $P$-type multi-qubit Pauli operator on qubit set `Q` with binary support vector `v`. -/
def pauliOp {Q : Type*} : PauliType → (Q → ZMod 2) → PauliOp Q
  | .X, v => PauliOp.pauliX v
  | .Z, v => PauliOp.pauliZ v

/-- `pauliOp` on `X` is `PauliOp.pauliX`. -/
@[simp] theorem pauliOp_X {Q : Type*} (v : Q → ZMod 2) :
    PauliType.X.pauliOp v = PauliOp.pauliX v := by rfl

/-- `pauliOp` on `Z` is `PauliOp.pauliZ`. -/
@[simp] theorem pauliOp_Z {Q : Type*} (v : Q → ZMod 2) :
    PauliType.Z.pauliOp v = PauliOp.pauliZ v := by rfl

/-- The zero binary vector yields the identity Pauli operator. -/
@[simp] theorem pauliOp_zero {Q : Type*} (P : PauliType) :
    P.pauliOp (0 : Q → ZMod 2) = 1 := by
  cases P <;> simp

/-- Pure $P$-type Pauli operators always have phase `0`. -/
@[simp] theorem phase_pauliOp {Q : Type*} (P : PauliType) (v : Q → ZMod 2) :
    (P.pauliOp v).phase = 0 := by
  cases P <;> simp

/-- Binary addition corresponds to multiplication of same-type Pauli operators. -/
@[simp] theorem pauliOp_add {Q : Type*} [Fintype Q] (P : PauliType) (u v : Q → ZMod 2) :
    P.pauliOp (u + v) = P.pauliOp u * P.pauliOp v := by
  cases P <;> simp

/-- Every pure $P$-type Pauli operator squares to the identity. -/
@[simp] theorem pauliOp_mul_self {Q : Type*} [Fintype Q] (P : PauliType) (v : Q → ZMod 2) :
    P.pauliOp v * P.pauliOp v = 1 := by
  rw [← pauliOp_add]
  have hv : v + v = 0 := funext fun q ↦ by
    have h2 : ∀ a : ZMod 2, a + a = 0 := by decide
    exact h2 (v q)
  rw [hv, pauliOp_zero]

/-- Any two same-type Pauli operators commute. -/
theorem commute_pauliOp_same {Q : Type*} [Fintype Q] (P : PauliType) (u v : Q → ZMod 2) :
    Commute (P.pauliOp u) (P.pauliOp v) := by
  rw [Commute, SemiconjBy, ← pauliOp_add, ← pauliOp_add, add_comm]

/-- Opposite-type Pauli operators commute iff their binary dot product vanishes over `ZMod 2`. -/
theorem commute_pauliOp_opp_iff {Q : Type*} [Fintype Q] (P : PauliType) (u v : Q → ZMod 2) :
    Commute (P.pauliOp u) (P.opp.pauliOp v) ↔ u ⬝ᵥ v = 0 := by
  rw [PauliOp.commute_iff_symplecticInner_eq_zero, PauliOp.symplecticInner_def]
  cases P
  · simp [dotProduct]
  · simp [dotProduct]

/-- Opposite-type Pauli operators commute iff their supports have even overlap. -/
theorem commute_pauliOp_opp_iff_even_inter {Q : Type*} [Fintype Q] [DecidableEq Q]
    (P : PauliType) (u v : Q → ZMod 2) :
    Commute (P.pauliOp u) (P.opp.pauliOp v) ↔ Even (support u ∩ support v).card := by
  rw [commute_pauliOp_opp_iff, QuantumCoding.CSSCode.dotProduct_eq_zero_iff_even_card_inter]

/-- Order-independent group product of pure $P$-type Pauli operators indexed by a finite set `s`,
well-defined because same-type Pauli operators pairwise commute. -/
def pauliProd {Q ι : Type*} [Fintype Q] (P : PauliType) (s : Finset ι)
    (f : ι → Q → ZMod 2) : PauliOp Q :=
  s.noncommProd (fun i ↦ P.pauliOp (f i)) (fun i _ j _ _ ↦ P.commute_pauliOp_same (f i) (f j))

/-- The empty Pauli product is the identity operator. -/
@[simp] theorem pauliProd_empty {Q ι : Type*} [Fintype Q] (P : PauliType)
    (f : ι → Q → ZMod 2) :
    P.pauliProd ∅ f = 1 := by
  exact Finset.noncommProd_empty (fun i ↦ P.pauliOp (f i)) _

/-- Inserting a fresh index multiplies the Pauli product by the new factor. -/
theorem pauliProd_insert {Q ι : Type*} [Fintype Q] [DecidableEq ι] (P : PauliType)
    {a : ι} {s : Finset ι} (ha : a ∉ s) (f : ι → Q → ZMod 2) :
    P.pauliProd (insert a s) f = P.pauliOp (f a) * P.pauliProd s f := by
  simp only [pauliProd]
  exact Finset.noncommProd_insert_of_notMem s a (fun i ↦ P.pauliOp (f i)) _ ha

/-- The Pauli operator of a finite binary sum equals the Pauli product of the terms. -/
theorem pauliOp_sum {Q ι : Type*} [Fintype Q] (P : PauliType) (s : Finset ι)
    (f : ι → Q → ZMod 2) :
    P.pauliOp (∑ i ∈ s, f i) = P.pauliProd s f := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, pauliProd_insert P ha, pauliOp_add, ih]

/-- Indicator vector `i ↦ if i ∈ S then 1 else 0` over `ZMod 2`. -/
def indicatorVec {m : Type*} [DecidableEq m] (S : Finset m) : m → ZMod 2 :=
  fun i ↦ if i ∈ S then 1 else 0

/-- `indicatorVec S i = 1` when `i ∈ S`. -/
@[simp] theorem indicatorVec_of_mem {m : Type*} [DecidableEq m] {S : Finset m} {i : m}
    (hi : i ∈ S) : indicatorVec S i = 1 := by
  simp [indicatorVec, hi]

/-- `indicatorVec S i = 0` when `i ∉ S`. -/
@[simp] theorem indicatorVec_of_notMem {m : Type*} [DecidableEq m] {S : Finset m} {i : m}
    (hi : i ∉ S) : indicatorVec S i = 0 := by
  simp [indicatorVec, hi]

/-- Support Finset of a binary selector vector `α : m → ZMod 2`. -/
def selectorFinset {m : Type*} [Fintype m] (α : m → ZMod 2) : Finset m :=
  Finset.univ.filter fun i ↦ α i = 1

/-- Membership in `selectorFinset`. -/
@[simp] theorem mem_selectorFinset {m : Type*} [Fintype m] (α : m → ZMod 2) (i : m) :
    i ∈ selectorFinset α ↔ α i = 1 := by
  simp [selectorFinset]

/-- Converting a binary selector to its support Finset and back recovers the selector. -/
@[simp] theorem indicatorVec_selectorFinset {m : Type*} [Fintype m] [DecidableEq m]
    (α : m → ZMod 2) :
    indicatorVec (selectorFinset α) = α := by
  ext i
  have hcases : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
  rcases hcases (α i) with h0 | h1
  · have hni : i ∉ selectorFinset α := by simp [h0]
    rw [indicatorVec_of_notMem hni, h0]
  · have hi : i ∈ selectorFinset α := by simp [h1]
    rw [indicatorVec_of_mem hi, h1]

/-- Converting a Finset to its indicator selector and back recovers the Finset. -/
@[simp] theorem selectorFinset_indicatorVec {m : Type*} [Fintype m] [DecidableEq m]
    (S : Finset m) :
    selectorFinset (indicatorVec S) = S := by
  ext i
  by_cases hi : i ∈ S
  · simp [hi]
  · simp [hi]

/-- Binary row-combination `α ᵥ* M` equals the sum of rows selected by `selectorFinset α`. -/
theorem vecMul_eq_sum_selectorFinset {m Q : Type*} [Fintype m]
    (α : m → ZMod 2) (M : Matrix m Q (ZMod 2)) :
    α ᵥ* M = ∑ i ∈ selectorFinset α, M.row i := by
  ext q
  simp only [Matrix.vecMul, dotProduct, Finset.sum_apply, Matrix.row_apply]
  rw [selectorFinset, Finset.sum_filter]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hcases : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
  rcases hcases (α i) with h0 | h1
  · simp [h0]
  · simp [h1]

/-- The Pauli operator of a binary row combination `α ᵥ* M` equals the Pauli product of the
selected rows. -/
theorem pauliOp_vecMul {m Q : Type*} [Fintype m] [Fintype Q]
    (P : PauliType) (α : m → ZMod 2) (M : Matrix m Q (ZMod 2)) :
    P.pauliOp (α ᵥ* M) = P.pauliProd (selectorFinset α) (fun i ↦ M.row i) := by
  rw [vecMul_eq_sum_selectorFinset, pauliOp_sum]

/-- Pauli product over a finite set `S` equals `pauliOp` of the indicator combination
`indicatorVec S ᵥ* M`. -/
theorem pauliProd_row_eq_vecMul {m Q : Type*} [Fintype m] [DecidableEq m] [Fintype Q]
    (P : PauliType) (S : Finset m) (M : Matrix m Q (ZMod 2)) :
    P.pauliProd S (fun i ↦ M.row i) = P.pauliOp (indicatorVec S ᵥ* M) := by
  rw [pauliOp_vecMul, selectorFinset_indicatorVec]

end PauliType

section CSSDuality

variable {mX mZ Q : Type*} [Fintype mX] [Fintype mZ] [Fintype Q] [DecidableEq Q]

/-- Exchange the $X$-type and $Z$-type parity-check matrices of a CSS code (`main.tex:310, 618`). -/
def cssSwapXZ (C : CSSCode mX mZ Q) : CSSCode mZ mX Q where
  hX := C.hZ
  hZ := C.hX
  orth := by
    rw [← Matrix.transpose_transpose C.hZ, ← Matrix.transpose_mul, C.orth, Matrix.transpose_zero]

/-- Swapping $X$ and $Z$ twice recovers the original CSS code. -/
@[simp] theorem cssSwapXZ_cssSwapXZ (C : CSSCode mX mZ Q) :
    cssSwapXZ (cssSwapXZ C) = C := by rfl

/-- The $X$-check matrix of `cssSwapXZ C` is `C.hZ`. -/
@[simp] theorem cssSwapXZ_hX (C : CSSCode mX mZ Q) : (cssSwapXZ C).hX = C.hZ := by rfl

/-- The $Z$-check matrix of `cssSwapXZ C` is `C.hX`. -/
@[simp] theorem cssSwapXZ_hZ (C : CSSCode mX mZ Q) : (cssSwapXZ C).hZ = C.hX := by rfl

/-- The $P$-type binary stabilizer subspace of a CSS code `C`: `C.hX.generatedBy` for `P = X`
and `C.hZ.generatedBy` for `P = Z`. -/
def cssPauliStabilizer (C : CSSCode mX mZ Q) : PauliType → TauCeti.LinearCode (ZMod 2) Q
  | .X => C.hX.generatedBy
  | .Z => C.hZ.generatedBy

/-- `cssPauliStabilizer` on `X` is `C.hX.generatedBy`. -/
@[simp] theorem cssPauliStabilizer_X (C : CSSCode mX mZ Q) :
    cssPauliStabilizer C .X = C.hX.generatedBy := by rfl

/-- `cssPauliStabilizer` on `Z` is `C.hZ.generatedBy`. -/
@[simp] theorem cssPauliStabilizer_Z (C : CSSCode mX mZ Q) :
    cssPauliStabilizer C .Z = C.hZ.generatedBy := by rfl

/-- Swapping $X$ and $Z$ in `C` exchanges the $P$-type and $\bar{P}$-type stabilizer subspaces. -/
@[simp] theorem cssPauliStabilizer_cssSwapXZ (C : CSSCode mX mZ Q) (P : PauliType) :
    cssPauliStabilizer (cssSwapXZ C) P = cssPauliStabilizer C P.opp := by
  cases P <;> rfl

/-- A pure $P$-type Pauli operator belongs to `C.toStabilizerCode.stabilizer` iff its binary vector
belongs to `cssPauliStabilizer C P`. -/
theorem pauliOp_mem_stabilizer_iff (C : CSSCode mX mZ Q) (P : PauliType) (v : Q → ZMod 2) :
    P.pauliOp v ∈ C.toStabilizerCode.stabilizer ↔ v ∈ cssPauliStabilizer C P := by
  cases P
  · simp [CSSCode.mem_stabilizer_toStabilizerCode_iff]
  · simp [CSSCode.mem_stabilizer_toStabilizerCode_iff]

/-- The $P$-type binary normalizer subspace of a CSS code `C`: `C.hZ.checkedBy` for `P = X`
and `C.hX.checkedBy` for `P = Z`. -/
def cssPauliNormalizer (C : CSSCode mX mZ Q) : PauliType → TauCeti.LinearCode (ZMod 2) Q
  | .X => C.hZ.checkedBy
  | .Z => C.hX.checkedBy

/-- `cssPauliNormalizer` on `X` is `C.hZ.checkedBy`. -/
@[simp] theorem cssPauliNormalizer_X (C : CSSCode mX mZ Q) :
    cssPauliNormalizer C .X = C.hZ.checkedBy := by rfl

/-- `cssPauliNormalizer` on `Z` is `C.hX.checkedBy`. -/
@[simp] theorem cssPauliNormalizer_Z (C : CSSCode mX mZ Q) :
    cssPauliNormalizer C .Z = C.hX.checkedBy := by rfl

/-- Swapping $X$ and $Z$ in `C` exchanges the $P$-type and $\bar{P}$-type normalizers. -/
@[simp] theorem cssPauliNormalizer_cssSwapXZ (C : CSSCode mX mZ Q) (P : PauliType) :
    cssPauliNormalizer (cssSwapXZ C) P = cssPauliNormalizer C P.opp := by
  cases P <;> rfl

/-- The $P$-type stabilizer subspace is contained in the $P$-type normalizer subspace. -/
theorem cssPauliStabilizer_le_cssPauliNormalizer (C : CSSCode mX mZ Q) (P : PauliType) :
    cssPauliStabilizer C P ≤ cssPauliNormalizer C P := by
  cases P
  · exact Matrix.generatedBy_le_checkedBy_iff.mpr (by
      rw [← Matrix.transpose_transpose C.hZ, ← Matrix.transpose_mul, C.orth,
        Matrix.transpose_zero])
  · exact Matrix.generatedBy_le_checkedBy_iff.mpr C.orth

/-- A canonical $X$-only CSS code with $X$-stabilizer matrix `H` and no $Z$-checks. -/
def xOnlyCSSCode {mSep : Type*} [Fintype mSep] (H : Matrix mSep Q (ZMod 2)) :
    CSSCode mSep (Fin 0) Q where
  hX := H
  hZ := Matrix.of fun i _ ↦ Fin.elim0 i
  orth := by ext i j; exact Fin.elim0 j

/-- The $X$-check matrix of `xOnlyCSSCode H` is `H`. -/
@[simp] theorem xOnlyCSSCode_hX {mSep : Type*} [Fintype mSep]
    (H : Matrix mSep Q (ZMod 2)) :
    (xOnlyCSSCode H).hX = H := by rfl

/-- The $X$-stabilizer subspace of `xOnlyCSSCode H` is `H.generatedBy`. -/
theorem cssPauliStabilizer_xOnlyCSSCode {mSep : Type*} [Fintype mSep]
    (H : Matrix mSep Q (ZMod 2)) :
    cssPauliStabilizer (xOnlyCSSCode H) .X = H.generatedBy := by rfl

/-- A canonical $Z$-only CSS code with $Z$-stabilizer matrix `H` and no $X$-checks. -/
def zOnlyCSSCode {mSep : Type*} [Fintype mSep] (H : Matrix mSep Q (ZMod 2)) :
    CSSCode (Fin 0) mSep Q where
  hX := Matrix.of fun i _ ↦ Fin.elim0 i
  hZ := H
  orth := by ext i j; exact Fin.elim0 i

/-- The $Z$-check matrix of `zOnlyCSSCode H` is `H`. -/
@[simp] theorem zOnlyCSSCode_hZ {mSep : Type*} [Fintype mSep]
    (H : Matrix mSep Q (ZMod 2)) :
    (zOnlyCSSCode H).hZ = H := by rfl

/-- The $Z$-stabilizer subspace of `zOnlyCSSCode H` is `H.generatedBy`. -/
theorem cssPauliStabilizer_zOnlyCSSCode {mSep : Type*} [Fintype mSep]
    (H : Matrix mSep Q (ZMod 2)) :
    cssPauliStabilizer (zOnlyCSSCode H) .Z = H.generatedBy := by rfl

end CSSDuality

/-- An admissible effective seam-measurement grammar for a $P$-type lattice-surgery merge
(`main.tex:295-336`). It fixes the admissible effective seam matrix $E_P$, the separated-state
same-type constraint matrix $H_P^{\mathrm{sep}}$, the retained opposite-type effective constraints
$H_{\bar{P}}^{\mathrm{eff}}$, the raw schedule-tagged gauge matrix $G_P$, and the linear inference
map $\widetilde{O}_P$ satisfying source-admissibility $\widetilde{O}_P G_P = E_P$ and
opposite-type commutation $E_P (H_{\bar{P}}^{\mathrm{eff}})^\top = 0$. -/
@[ext]
structure SeamGrammar (Q mSeam mSep mOpp mRaw : Type*)
    [Fintype Q] [Fintype mSeam] [Fintype mSep] [Fintype mOpp] [Fintype mRaw] where
  /-- Merge Pauli type $P \in \{X, Z\}$. -/
  pauliType : PauliType
  /-- Admissible effective $P$-type seam matrix $E_P$. -/
  seamMatrix : Matrix mSeam Q (ZMod 2)
  /-- Separated-state same-type constraint matrix $H_P^{\mathrm{sep}}$. -/
  sepCheck : Matrix mSep Q (ZMod 2)
  /-- Retained opposite-type effective constraint matrix $H_{\bar{P}}^{\mathrm{eff}}$. -/
  oppCheck : Matrix mOpp Q (ZMod 2)
  /-- Raw schedule-tagged $P$-type gauge-operator support matrix $G_P$. -/
  rawGaugeMatrix : Matrix mRaw Q (ZMod 2)
  /-- Linear inference map $\widetilde{O}_P$ from raw gauge outcomes to effective seam rows. -/
  inferMap : Matrix mSeam mRaw (ZMod 2)
  /-- Source-admissibility: each effective seam row equals the inferred product of raw gauges
  ($\widetilde{O}_P G_P = E_P$). -/
  infer_eq : inferMap * rawGaugeMatrix = seamMatrix
  /-- Opposite-type admissibility: every admissible effective seam row commutes with every retained
  opposite-type effective constraint ($E_P (H_{\bar{P}}^{\mathrm{eff}})^\top = 0$). -/
  seam_comm_opp : seamMatrix * oppCheck.transpose = 0

namespace SeamGrammar

variable {Q mSeam mSep mOpp mRaw : Type*}
  [Fintype Q] [Fintype mSeam] [Fintype mSep] [Fintype mOpp] [Fintype mRaw]

/-- Transposed grammar exchanging $X \leftrightarrow Z$ (`main.tex:310, 600, 618`). -/
def transposeXZ (G : SeamGrammar Q mSeam mSep mOpp mRaw) :
    SeamGrammar Q mSeam mSep mOpp mRaw where
  pauliType := G.pauliType.opp
  seamMatrix := G.seamMatrix
  sepCheck := G.sepCheck
  oppCheck := G.oppCheck
  rawGaugeMatrix := G.rawGaugeMatrix
  inferMap := G.inferMap
  infer_eq := G.infer_eq
  seam_comm_opp := G.seam_comm_opp

/-- `transposeXZ` flips `pauliType`. -/
@[simp] theorem transposeXZ_pauliType (G : SeamGrammar Q mSeam mSep mOpp mRaw) :
    G.transposeXZ.pauliType = G.pauliType.opp := by rfl

/-- `transposeXZ` preserves `seamMatrix`. -/
@[simp] theorem transposeXZ_seamMatrix (G : SeamGrammar Q mSeam mSep mOpp mRaw) :
    G.transposeXZ.seamMatrix = G.seamMatrix := by rfl

/-- `transposeXZ` preserves `sepCheck`. -/
@[simp] theorem transposeXZ_sepCheck (G : SeamGrammar Q mSeam mSep mOpp mRaw) :
    G.transposeXZ.sepCheck = G.sepCheck := by rfl

/-- `transposeXZ` preserves `oppCheck`. -/
@[simp] theorem transposeXZ_oppCheck (G : SeamGrammar Q mSeam mSep mOpp mRaw) :
    G.transposeXZ.oppCheck = G.oppCheck := by rfl

/-- `transposeXZ` preserves `rawGaugeMatrix`. -/
@[simp] theorem transposeXZ_rawGaugeMatrix (G : SeamGrammar Q mSeam mSep mOpp mRaw) :
    G.transposeXZ.rawGaugeMatrix = G.rawGaugeMatrix := by rfl

/-- `transposeXZ` preserves `inferMap`. -/
@[simp] theorem transposeXZ_inferMap (G : SeamGrammar Q mSeam mSep mOpp mRaw) :
    G.transposeXZ.inferMap = G.inferMap := by rfl

/-- Applying `transposeXZ` twice recovers the original grammar. -/
@[simp] theorem transposeXZ_transposeXZ (G : SeamGrammar Q mSeam mSep mOpp mRaw) :
    G.transposeXZ.transposeXZ = G := by
  ext <;> simp [transposeXZ]

/-- Raw-outcome selector $\bm{\beta} = \widetilde{O}_P^\top \bm{\alpha}$ induced by a seam
selector $\bm{\alpha}$ (`main.tex:329, 359`). -/
def rawSelector (G : SeamGrammar Q mSeam mSep mOpp mRaw) (α : mSeam → ZMod 2) :
    mRaw → ZMod 2 :=
  G.inferMap.transpose *ᵥ α

/-- Formula for `rawSelector`: $\bm{\beta} = \widetilde{O}_P^\top \bm{\alpha}$. -/
theorem rawSelector_eq (G : SeamGrammar Q mSeam mSep mOpp mRaw) (α : mSeam → ZMod 2) :
    G.rawSelector α = G.inferMap.transpose *ᵥ α := by rfl

/-- Executable merge parity $s_{\mathrm{parity}} = \bm{\beta}^\top \bm{s}_P^{[1:T]}$ evaluated on
a raw gauge-outcome stream (`main.tex:333, 363`). -/
def executableParity (G : SeamGrammar Q mSeam mSep mOpp mRaw) (α : mSeam → ZMod 2)
    (sRaw : mRaw → ZMod 2) : ZMod 2 :=
  G.rawSelector α ⬝ᵥ sRaw

/-- Formula for `executableParity`: $s_{\mathrm{parity}} = \bm{\beta}^\top \bm{s}_P^{[1:T]}$. -/
theorem executableParity_eq (G : SeamGrammar Q mSeam mSep mOpp mRaw) (α : mSeam → ZMod 2)
    (sRaw : mRaw → ZMod 2) :
    G.executableParity α sRaw = G.rawSelector α ⬝ᵥ sRaw := by rfl

/-- Seam-level outcome vector $\hat{\bm{s}}_P^{(\mathrm{seam})} = \widetilde{O}_P \bm{s}_P^{[1:T]}$
inferred from raw gauge outcomes (`main.tex:843`). -/
def inferredSeamOutcomes (G : SeamGrammar Q mSeam mSep mOpp mRaw) (sRaw : mRaw → ZMod 2) :
    mSeam → ZMod 2 :=
  G.inferMap *ᵥ sRaw

/-- Formula for `inferredSeamOutcomes`:
$\hat{\bm{s}}_P^{(\mathrm{seam})} = \widetilde{O}_P \bm{s}$. -/
theorem inferredSeamOutcomes_eq (G : SeamGrammar Q mSeam mSep mOpp mRaw) (sRaw : mRaw → ZMod 2) :
    G.inferredSeamOutcomes sRaw = G.inferMap *ᵥ sRaw := by rfl

/-- Algebraic synthesis condition Eq. (1) (`\label{eq:certified_synthesis}`, `main.tex:316`):
existence of binary selectors $\bm{\alpha}, \bm{\gamma}$ with
$\bm{\alpha}^\top E_P \oplus \bm{\gamma}^\top H_P^{\mathrm{sep}} = \bm{\ell}$. -/
def IsSynthesizable (G : SeamGrammar Q mSeam mSep mOpp mRaw) (target : Q → ZMod 2) : Prop :=
  ∃ (α : mSeam → ZMod 2) (γ : mSep → ZMod 2), α ᵥ* G.seamMatrix + γ ᵥ* G.sepCheck = target

/-- Characterization of `SeamGrammar.IsSynthesizable` by Eq. (1). -/
theorem isSynthesizable_iff (G : SeamGrammar Q mSeam mSep mOpp mRaw) (target : Q → ZMod 2) :
    G.IsSynthesizable target ↔
      ∃ (α : mSeam → ZMod 2) (γ : mSep → ZMod 2),
        α ᵥ* G.seamMatrix + γ ᵥ* G.sepCheck = target := by rfl

/-- Physical executability within the fixed admissible seam grammar on a separated CSS code
`C_sep`: there exists a subset `S` of effective seam rows whose product Pauli operator acts
identically to `G.pauliType.pauliOp target` on `C_sep.toStabilizerCode.codeSubspace`
(`main.tex:319-342`). -/
def IsExecutable {mX mZ : Type*} [Fintype mX] [Fintype mZ] [DecidableEq Q]
    (G : SeamGrammar Q mSeam mSep mOpp mRaw) (C_sep : CSSCode mX mZ Q)
    (target : Q → ZMod 2) : Prop :=
  ∃ S : Finset mSeam, ∀ ψ ∈ C_sep.toStabilizerCode.codeSubspace,
    (G.pauliType.pauliProd S (fun i ↦ G.seamMatrix.row i)).toLin ψ =
      (G.pauliType.pauliOp target).toLin ψ

/-- Characterization of `SeamGrammar.IsExecutable` via effective-seam Pauli products. -/
theorem isExecutable_iff {mX mZ : Type*} [Fintype mX] [Fintype mZ] [DecidableEq Q]
    (G : SeamGrammar Q mSeam mSep mOpp mRaw) (C_sep : CSSCode mX mZ Q)
    (target : Q → ZMod 2) :
    G.IsExecutable C_sep target ↔
      ∃ S : Finset mSeam, ∀ ψ ∈ C_sep.toStabilizerCode.codeSubspace,
        (G.pauliType.pauliProd S (fun i ↦ G.seamMatrix.row i)).toLin ψ =
          (G.pauliType.pauliOp target).toLin ψ := by rfl

end SeamGrammar

/-- The three local admissibility conditions for a candidate $P$-type effective seam row
(`main.tex:300-305`, Algorithm 1 Step 1 `main.tex:380`):
1. Source-admissibility: the candidate row is inferred from schedule-available raw gauges via
   `candInfer` and `rawGaugeMatrix`;
2. Opposite-type compatibility: it commutes with all retained opposite-type constraints `oppCheck`;
3. Distance-preservation: it passes the local distance-preservation filter `distPreserving`. -/
def IsAdmissibleSeamCandidate {Q mCand mOpp mRaw : Type*}
    [Fintype Q] [Fintype mRaw]
    (candMatrix : Matrix mCand Q (ZMod 2))
    (candInfer : Matrix mCand mRaw (ZMod 2))
    (rawGaugeMatrix : Matrix mRaw Q (ZMod 2))
    (schedAvail : Set mRaw)
    (oppCheck : Matrix mOpp Q (ZMod 2))
    (distPreserving : mCand → Prop)
    (c : mCand) : Prop :=
  (candInfer.row c ᵥ* rawGaugeMatrix = candMatrix.row c ∧
    ∀ r : mRaw, candInfer c r ≠ 0 → r ∈ schedAvail) ∧
  oppCheck *ᵥ candMatrix.row c = 0 ∧
  distPreserving c

/-- Filtering a family of candidate seam rows by `IsAdmissibleSeamCandidate` constructs an
admissible `SeamGrammar` (`main.tex:300-305`, Algorithm 1 Step 1 `main.tex:380`). -/
def filterAdmissibleSeamGrammar {Q mCand mSep mOpp mRaw : Type*}
    [Fintype Q] [Fintype mCand] [Fintype mSep] [Fintype mOpp] [Fintype mRaw]
    (P : PauliType)
    (candMatrix : Matrix mCand Q (ZMod 2))
    (candInfer : Matrix mCand mRaw (ZMod 2))
    (sepCheck : Matrix mSep Q (ZMod 2))
    (oppCheck : Matrix mOpp Q (ZMod 2))
    (rawGaugeMatrix : Matrix mRaw Q (ZMod 2))
    (schedAvail : Set mRaw)
    (distPreserving : mCand → Prop)
    [DecidablePred
      (IsAdmissibleSeamCandidate candMatrix candInfer rawGaugeMatrix schedAvail oppCheck
        distPreserving)] :
    SeamGrammar Q
      {c : mCand // IsAdmissibleSeamCandidate candMatrix candInfer rawGaugeMatrix schedAvail
        oppCheck distPreserving c}
      mSep mOpp mRaw where
  pauliType := P
  seamMatrix := Matrix.of fun c q ↦ candMatrix c.1 q
  sepCheck := sepCheck
  oppCheck := oppCheck
  rawGaugeMatrix := rawGaugeMatrix
  inferMap := Matrix.of fun c r ↦ candInfer c.1 r
  infer_eq := by
    ext c q
    simpa [Matrix.mul_apply, Matrix.vecMul, dotProduct] using congrFun c.2.1.1 q
  seam_comm_opp := by
    ext c j
    have hcomm := congrFun c.2.2.1 j
    simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct, mul_comm] using hcomm

end Papers.arxiv_2604_25524
