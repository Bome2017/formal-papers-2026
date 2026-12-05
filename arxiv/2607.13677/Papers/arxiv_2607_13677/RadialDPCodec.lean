module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yi-Jun Chang, Yi-Xuan Lee, Meng-Tsung Tsai,
   "Local Certification of Vertex and Edge Connectivity", arXiv:2607.13677,
   https://arxiv.org/abs/2607.13677. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_13677.LocalCodec
public import Papers.arxiv_2607_13677.TreedepthDPTree

import Mathlib.Data.Nat.Pairing
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Canonical Node-ID Encoding and Bitstring Codecs for Treedepth DP Tables

This module provides the finite representations, prefix-free bitstring codecs, and `O(log B)` bit
length bounds for all treedepth dynamic-programming objects transmitted in 1-round local
certification certificates on the augmented radial graph `R(G)`:

1. **Canonical `ℕ` node identifiers for `V ⊕ Face M`**:
   `vertNodeId`, `faceNodeId`, `isVertNat`, `nodeIdOf` (even for `G`-vertices, odd Cantor-paired
   for faces) with injectivity and quadratic upper bounds (`O(log n)` bits).
2. **Dependent `Fin`-indexed sigma codec & color-subset enumeration**:
   `sigmaFinCodec` and `colorSubsets`.
3. **Finite local ancestor info (`FinAncInfo`) & `FourCycleTable` codecs**:
   `finAncInfoCodec`, `finAncInfoCodec_length_le`, `fourCycleTableCodec`,
   `fourCycleTableCodec_length_le`.
4. **Finite `DPTable ℕ t` representation (`FinDPTable`), codecs & size extraction**:
   `allCyclePatterns`, `allStateDescs`, `FinDPTable`, `FinDPTable.toDPTable`,
   `DPTable.toFinDPTable`, `partialSolCodec`, `finDPTableCodec`, `finDPTableCodec_length_le`,
   and `verifiedDPForest_bounds`.
-/

public section

namespace Papers.arxiv_2607_13677

open SimpleGraph

/-! ### 1. Canonical `ℕ` Node Identifiers for `V ⊕ Face M` -/

section NodeIds

/-- Canonical `ℕ` identifier for a `G`-vertex with raw identifier `vId : ℕ` (always even). -/
def vertNodeId (vId : ℕ) : ℕ := 2 * vId

/-- Canonical `ℕ` identifier for a face with canonical root-dart identifier pair `fId : ℕ × ℕ`
(always odd, via Cantor pairing `Nat.pair`). -/
def faceNodeId (fId : ℕ × ℕ) : ℕ := 2 * Nat.pair fId.1 fId.2 + 1

/-- Parity classifier distinguishing vertex node IDs (`true`) from face node IDs (`false`). -/
def isVertNat (x : ℕ) : Bool := decide (x % 2 = 0)

/-- Evaluation formula for `vertNodeId`. -/
theorem vertNodeId_eq (vId : ℕ) : vertNodeId vId = 2 * vId := by rfl

/-- Evaluation formula for `faceNodeId`. -/
theorem faceNodeId_eq (fId : ℕ × ℕ) : faceNodeId fId = 2 * Nat.pair fId.1 fId.2 + 1 := by
  rfl

/-- `isVertNat` returns `true` on every vertex node ID. -/
@[simp] theorem isVertNat_vertNodeId (vId : ℕ) : isVertNat (vertNodeId vId) = true := by
  simp [isVertNat, vertNodeId]

/-- `isVertNat` returns `false` on every face node ID. -/
@[simp] theorem isVertNat_faceNodeId (fId : ℕ × ℕ) : isVertNat (faceNodeId fId) = false := by
  simp [isVertNat, faceNodeId]

/-- `vertNodeId` is injective. -/
theorem vertNodeId_injective : Function.Injective vertNodeId := fun _ _ h ↦ by
  simp only [vertNodeId] at h; omega

/-- `faceNodeId` is injective. -/
theorem faceNodeId_injective : Function.Injective faceNodeId := fun p q h ↦ by
  simp only [faceNodeId] at h
  have hp : Nat.pair p.1 p.2 = Nat.pair q.1 q.2 := by omega
  have hu := congrArg Nat.unpair hp
  simpa only [Nat.unpair_pair] using hu

/-- Vertex node IDs and face node IDs are always disjoint. -/
theorem vertNodeId_ne_faceNodeId (vId : ℕ) (fId : ℕ × ℕ) : vertNodeId vId ≠ faceNodeId fId := by
  simp only [vertNodeId, faceNodeId]; omega

/-- Quadratic upper bound on `Nat.pair a b` when `a ≤ B` and `b ≤ B`. -/
theorem nat_pair_le_sq {a b B : ℕ} (ha : a ≤ B) (hb : b ≤ B) :
    Nat.pair a b ≤ (B + 1) ^ 2 := by
  unfold Nat.pair
  split_ifs <;> nlinarith

/-- Upper bound on `vertNodeId vId` in terms of `B` when `vId ≤ B`. -/
theorem vertNodeId_le_nodeBound {vId B : ℕ} (hv : vId ≤ B) :
    vertNodeId vId ≤ 2 * (B + 1) ^ 2 + 1 := by
  simp only [vertNodeId]; nlinarith

/-- Upper bound on `faceNodeId fId` in terms of `B` when `fId.1 ≤ B` and `fId.2 ≤ B`. -/
theorem faceNodeId_le_nodeBound {fId : ℕ × ℕ} {B : ℕ} (h1 : fId.1 ≤ B) (h2 : fId.2 ≤ B) :
    faceNodeId fId ≤ 2 * (B + 1) ^ 2 + 1 := by
  have hp := nat_pair_le_sq h1 h2
  simp only [faceNodeId]; omega

/-- Combined node-ID map `V ⊕ Face M → ℕ` from vertex IDs `id : V → ℕ` and face IDs
`faceIdFn : Face M → ℕ × ℕ`. -/
@[expose]
def nodeIdOf {V : Type*} {G : SimpleGraph V} {M : PlanarMap G}
    (id : V → ℕ) (faceIdFn : Face M → ℕ × ℕ) : V ⊕ Face M → ℕ
  | .inl v => vertNodeId (id v)
  | .inr f => faceNodeId (faceIdFn f)

/-- `nodeIdOf` on a vertex `.inl v`. -/
@[simp] theorem nodeIdOf_inl {V : Type*} {G : SimpleGraph V} {M : PlanarMap G}
    (id : V → ℕ) (faceIdFn : Face M → ℕ × ℕ) (v : V) :
    nodeIdOf id faceIdFn (.inl v) = vertNodeId (id v) := by rfl

/-- `nodeIdOf` on a face `.inr f`. -/
@[simp] theorem nodeIdOf_inr {V : Type*} {G : SimpleGraph V} {M : PlanarMap G}
    (id : V → ℕ) (faceIdFn : Face M → ℕ × ℕ) (f : Face M) :
    nodeIdOf id faceIdFn (.inr f) = faceNodeId (faceIdFn f) := by rfl

/-- `isVertNat (nodeIdOf id faceIdFn x) = x.isLeft`. -/
@[simp] theorem isVertNat_nodeIdOf {V : Type*} {G : SimpleGraph V} {M : PlanarMap G}
    (id : V → ℕ) (faceIdFn : Face M → ℕ × ℕ) (x : V ⊕ Face M) :
    isVertNat (nodeIdOf id faceIdFn x) = x.isLeft := by
  cases x <;> simp

/-- `nodeIdOf` is injective whenever `id` and `faceIdFn` are both injective. -/
theorem nodeIdOf_injective {V : Type*} {G : SimpleGraph V} {M : PlanarMap G}
    {id : V → ℕ} {faceIdFn : Face M → ℕ × ℕ}
    (hid : Function.Injective id) (hfid : Function.Injective faceIdFn) :
    Function.Injective (nodeIdOf id faceIdFn) := by
  intro x y h
  cases x <;> cases y
  · exact congrArg Sum.inl (hid (vertNodeId_injective h))
  · exact (vertNodeId_ne_faceNodeId _ _ h).elim
  · exact (vertNodeId_ne_faceNodeId _ _ h.symm).elim
  · exact congrArg Sum.inr (hfid (faceNodeId_injective h))

/-- Uniform bound on `nodeIdOf id faceIdFn x` when all `id v ≤ B` and `faceIdFn f` coordinates
are `≤ B`. -/
theorem nodeIdOf_le_nodeBound {V : Type*} {G : SimpleGraph V} {M : PlanarMap G}
    {id : V → ℕ} {faceIdFn : Face M → ℕ × ℕ} {B : ℕ}
    (hid : ∀ v, id v ≤ B) (hfid : ∀ f, (faceIdFn f).1 ≤ B ∧ (faceIdFn f).2 ≤ B)
    (x : V ⊕ Face M) : nodeIdOf id faceIdFn x ≤ 2 * (B + 1) ^ 2 + 1 := by
  cases x with
  | inl v => exact vertNodeId_le_nodeBound (hid v)
  | inr f => exact faceNodeId_le_nodeBound (hfid f).1 (hfid f).2

/-- Logarithmic bound for `2 * (B + 1) ^ 2 + 1` in terms of `Nat.log 2 B`. -/
theorem nat_log_nodeBound_le (B : ℕ) :
    Nat.log 2 (2 * (B + 1) ^ 2 + 1) ≤ 2 * Nat.log 2 B + 6 := by
  have hlt : B < 2 ^ (Nat.log 2 B + 1) := Nat.lt_pow_succ_log_self (by omega) B
  have h1 : B + 1 ≤ 2 ^ (Nat.log 2 B + 1) := hlt
  have hsq : (B + 1) ^ 2 ≤ (2 ^ (Nat.log 2 B + 1)) ^ 2 := Nat.pow_le_pow_left h1 2
  have hpow : (2 ^ (Nat.log 2 B + 1)) ^ 2 = 2 ^ (2 * Nat.log 2 B + 2) := by
    rw [← pow_mul]; congr 1; ring
  have hbound : 2 * (B + 1) ^ 2 + 1 < 2 ^ (2 * Nat.log 2 B + 7) := by
    have hge : 1 ≤ 2 ^ (2 * Nat.log 2 B + 2) := Nat.one_le_pow _ _ (by omega)
    have h2 : 2 ^ (2 * Nat.log 2 B + 7) = 32 * 2 ^ (2 * Nat.log 2 B + 2) := by
      rw [show 2 * Nat.log 2 B + 7 = (2 * Nat.log 2 B + 2) + 5 by omega, pow_add]; ring
    omega
  have hlog := Nat.log_lt_of_lt_pow (by omega) hbound
  omega

end NodeIds

/-! ### 2. Dependent `Fin`-Sigma Codec and Color-Subset Enumeration -/

section SigmaAndSubsets

/-- Prefix-free codec for a dependent sigma type `Σ i : Fin h, F i`. -/
def sigmaFinCodec (h : ℕ) {F : Fin h → Type*} (c : ∀ i : Fin h, Codec (F i)) :
    Codec (Σ i : Fin h, F i) where
  enc x := (finCodec h).enc x.1 ++ (c x.1).enc x.2
  dec bs :=
    match (finCodec h).dec bs with
    | none => none
    | some (i, r1) =>
      match (c i).dec r1 with
      | none => none
      | some (v, r2) => some (⟨i, v⟩, r2)
  dec_enc x rest := by
    simp only [List.append_assoc, (finCodec h).dec_enc, (c x.1).dec_enc]

/-- Exact bit length of `sigmaFinCodec`. -/
@[simp] theorem sigmaFinCodec_length (h : ℕ) {F : Fin h → Type*} (c : ∀ i : Fin h, Codec (F i))
    (x : Σ i : Fin h, F i) :
    ((sigmaFinCodec h c).enc x).length = ((finCodec h).enc x.1).length + ((c x.1).enc x.2).length :=
  by simp [sigmaFinCodec]

/-- Canonical finite list of all color subsets of `Fin C_col` of cardinality at most `p`,
represented as strictly increasing sublists of `List.finRange C_col`. -/
def colorSubsets (C_col p : ℕ) : List (List (Fin C_col)) :=
  (List.finRange C_col).sublists.filter fun L ↦ decide (L.length ≤ p)

/-- Every `L ∈ colorSubsets C_col p` is `Nodup` and has length `≤ p`. -/
theorem colorSubsets_spec {C_col p : ℕ} {L : List (Fin C_col)} (hL : L ∈ colorSubsets C_col p) :
    L.Nodup ∧ L.length ≤ p := by
  simp only [colorSubsets, List.mem_filter, List.mem_sublists, decide_eq_true_eq] at hL
  exact ⟨(List.nodup_finRange C_col).sublist hL.1, hL.2⟩

/-- Every `Finset (Fin C_col)` of cardinality `≤ p` has an identical-membership representative in
`colorSubsets C_col p`. -/
theorem exists_mem_colorSubsets_of_card_le {C_col p : ℕ} (I : Finset (Fin C_col))
    (hI : I.card ≤ p) :
    ∃ idx : Fin (colorSubsets C_col p).length,
      ∀ c : Fin C_col, c ∈ (colorSubsets C_col p)[idx.1]'idx.2 ↔ c ∈ I := by
  let L : List (Fin C_col) := (List.finRange C_col).filter fun c ↦ decide (c ∈ I)
  have hmem_L : ∀ c : Fin C_col, c ∈ L ↔ c ∈ I := fun c ↦ by
    simp [L, List.mem_finRange]
  have hnd_L : L.Nodup := (List.nodup_finRange C_col).sublist List.filter_sublist
  have htoFin : L.toFinset = I := by
    ext c; simp [hmem_L]
  have hlen_L : L.length ≤ p := by
    rw [← List.toFinset_card_of_nodup hnd_L, htoFin]; exact hI
  have hL_in : L ∈ colorSubsets C_col p := by
    simp only [colorSubsets, List.mem_filter, List.mem_sublists, decide_eq_true_eq]
    exact ⟨List.filter_sublist, hlen_L⟩
  obtain ⟨i, hi, heq⟩ := List.getElem_of_mem hL_in
  exact ⟨⟨i, hi⟩, fun c ↦ by rw [heq]; exact hmem_L c⟩

end SigmaAndSubsets

/-! ### 3. Finite `FinAncInfo` and `FourCycleTable` Codecs -/

section AncAndFourCycleCodecs

/-- Finite, `DecidableEq`, bitstring-encodable version of `LocalAncInfo ℕ t` with fixed parity
classifier `isVertNat`. -/
@[ext]
structure FinAncInfo (t : ℕ) where
  /-- Boundary node IDs `anc : Fin t → ℕ`. -/
  anc : Fin t → ℕ
  /-- Radial adjacency matrix on boundary indices. -/
  adjRad : Fin t → Fin t → Bool
  /-- `G`-adjacency matrix on boundary indices. -/
  adjG : Fin t → Fin t → Bool
  /-- Incident face node-ID list (`≤ 2` entries) for each boundary `G`-edge. -/
  edgeFaces : Fin t → Fin t → List ℕ
deriving DecidableEq

/-- Lift `FinAncInfo t` to `LocalAncInfo ℕ t` using `isVertNat`. -/
def FinAncInfo.toLocalAncInfo {t : ℕ} (A : FinAncInfo t) : LocalAncInfo ℕ t where
  anc := A.anc
  isVert := isVertNat
  adjRad := A.adjRad
  adjG := A.adjG
  edgeFaces := A.edgeFaces

/-- `anc` projection of `FinAncInfo.toLocalAncInfo`. -/
@[simp] theorem FinAncInfo.toLocalAncInfo_anc {t : ℕ} (A : FinAncInfo t) :
    A.toLocalAncInfo.anc = A.anc := by rfl

/-- `isVert` projection of `FinAncInfo.toLocalAncInfo`. -/
@[simp] theorem FinAncInfo.toLocalAncInfo_isVert {t : ℕ} (A : FinAncInfo t) :
    A.toLocalAncInfo.isVert = isVertNat := by rfl

/-- `adjRad` projection of `FinAncInfo.toLocalAncInfo`. -/
@[simp] theorem FinAncInfo.toLocalAncInfo_adjRad {t : ℕ} (A : FinAncInfo t) :
    A.toLocalAncInfo.adjRad = A.adjRad := by rfl

/-- `adjG` projection of `FinAncInfo.toLocalAncInfo`. -/
@[simp] theorem FinAncInfo.toLocalAncInfo_adjG {t : ℕ} (A : FinAncInfo t) :
    A.toLocalAncInfo.adjG = A.adjG := by rfl

/-- `edgeFaces` projection of `FinAncInfo.toLocalAncInfo`. -/
@[simp] theorem FinAncInfo.toLocalAncInfo_edgeFaces {t : ℕ} (A : FinAncInfo t) :
    A.toLocalAncInfo.edgeFaces = A.edgeFaces := by rfl

/-- Extract `FinAncInfo t` from `LocalAncInfo ℕ t`. -/
@[expose]
def FinAncInfo.ofLocalAncInfo {t : ℕ} (L : LocalAncInfo ℕ t) : FinAncInfo t where
  anc := L.anc
  adjRad := L.adjRad
  adjG := L.adjG
  edgeFaces := L.edgeFaces

/-- `anc` projection of `FinAncInfo.ofLocalAncInfo`. -/
@[simp] theorem FinAncInfo.ofLocalAncInfo_anc {t : ℕ} (L : LocalAncInfo ℕ t) :
    (FinAncInfo.ofLocalAncInfo L).anc = L.anc := by rfl

/-- `adjRad` projection of `FinAncInfo.ofLocalAncInfo`. -/
@[simp] theorem FinAncInfo.ofLocalAncInfo_adjRad {t : ℕ} (L : LocalAncInfo ℕ t) :
    (FinAncInfo.ofLocalAncInfo L).adjRad = L.adjRad := by rfl

/-- `adjG` projection of `FinAncInfo.ofLocalAncInfo`. -/
@[simp] theorem FinAncInfo.ofLocalAncInfo_adjG {t : ℕ} (L : LocalAncInfo ℕ t) :
    (FinAncInfo.ofLocalAncInfo L).adjG = L.adjG := by rfl

/-- `edgeFaces` projection of `FinAncInfo.ofLocalAncInfo`. -/
@[simp] theorem FinAncInfo.ofLocalAncInfo_edgeFaces {t : ℕ} (L : LocalAncInfo ℕ t) :
    (FinAncInfo.ofLocalAncInfo L).edgeFaces = L.edgeFaces := by rfl

/-- Round-trip: if `L.isVert = isVertNat`, then `(FinAncInfo.ofLocalAncInfo L).toLocalAncInfo = L`.
-/
theorem FinAncInfo.ofLocalAncInfo_toLocalAncInfo {t : ℕ} {L : LocalAncInfo ℕ t}
    (h : L.isVert = isVertNat) : (FinAncInfo.ofLocalAncInfo L).toLocalAncInfo = L := by
  cases L; dsimp only at h; subst h; rfl

/-- Prefix-free codec for `FinAncInfo t`. -/
def finAncInfoCodec (t : ℕ) : Codec (FinAncInfo t) :=
  (pairCodec (finFunCodec t natCodec)
    (pairCodec (finFunCodec t (finFunCodec t boolCodec))
      (pairCodec (finFunCodec t (finFunCodec t boolCodec))
        (finFunCodec t (finFunCodec t (listCodec natCodec)))))).mapEquiv
    { toFun := fun p ↦ ⟨p.1, p.2.1, p.2.2.1, p.2.2.2⟩
      invFun := fun A ↦ (A.anc, (A.adjRad, (A.adjG, A.edgeFaces)))
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

/-- Bit-length bound for `finAncInfoCodec t` when all node IDs are `≤ B` and every `edgeFaces i j`
has length `≤ 2`. -/
theorem finAncInfoCodec_length_le {t B : ℕ} {A : FinAncInfo t}
    (hanc : ∀ i, A.anc i ≤ B)
    (hef_len : ∀ i j, (A.edgeFaces i j).length ≤ 2)
    (hef_le : ∀ i j, ∀ x ∈ A.edgeFaces i j, x ≤ B) :
    ((finAncInfoCodec t).enc A).length ≤
      (2 * t + 4 * t * t) * Nat.log 2 B + (3 * t + 15 * t * t) := by
  have h1 : ((finFunCodec t natCodec).enc A.anc).length ≤ t * (2 * Nat.log 2 B + 3) :=
    finFunCodec_length_le t natCodec fun i ↦ natCodec_length_le_of_le (hanc i)
  have h2 : ((finFunCodec t (finFunCodec t boolCodec)).enc A.adjRad).length ≤ t * (t * 1) :=
    finFunCodec_length_le t _ fun _ ↦ finFunCodec_length_le t boolCodec fun _ ↦ by simp
  have h3 : ((finFunCodec t (finFunCodec t boolCodec)).enc A.adjG).length ≤ t * (t * 1) :=
    finFunCodec_length_le t _ fun _ ↦ finFunCodec_length_le t boolCodec fun _ ↦ by simp
  have h4 : ((finFunCodec t (finFunCodec t (listCodec natCodec))).enc A.edgeFaces).length ≤
      t * (t * (4 * Nat.log 2 B + 13)) := by
    refine finFunCodec_length_le t _ fun i ↦ finFunCodec_length_le t _ fun j ↦ ?_
    have hlist := listCodec_length_le natCodec (L := A.edgeFaces i j)
      (M := 2 * Nat.log 2 B + 3) (fun x hx ↦ natCodec_length_le_of_le (hef_le i j x hx))
    have hlen_c : (natCodec.enc (A.edgeFaces i j).length).length ≤ 7 := by
      have h7 := natCodec_length_le_of_le (hef_len i j)
      have hlog2 : Nat.log 2 2 = 1 := by decide
      omega
    have hmul : (A.edgeFaces i j).length * (2 * Nat.log 2 B + 3) ≤ 2 * (2 * Nat.log 2 B + 3) :=
      Nat.mul_le_mul_right _ (hef_len i j)
    omega
  simp only [finAncInfoCodec, Codec.mapEquiv_length, pairCodec_length, Equiv.coe_fn_symm_mk]
  have hmul1 : t * (2 * Nat.log 2 B + 3) = 2 * t * Nat.log 2 B + 3 * t := by ring
  have hmul4 : t * (t * (4 * Nat.log 2 B + 13)) =
      4 * t * t * Nat.log 2 B + 13 * t * t := by ring
  have hmul2 : t * (t * 1) = t * t := by ring
  have hlhs : (2 * t + 4 * t * t) * Nat.log 2 B + (3 * t + 15 * t * t) =
      (2 * t * Nat.log 2 B + 3 * t) + t * t + t * t +
      (4 * t * t * Nat.log 2 B + 13 * t * t) := by ring
  omega

/-- Prefix-free codec for `FourCycleTable t`. -/
def fourCycleTableCodec (t : ℕ) : Codec (FourCycleTable t) :=
  (pairCodec boolCodec
    (pairCodec (finFunCodec t (finFunCodec t boolCodec))
      (pairCodec (finFunCodec t (finFunCodec t boolCodec))
        (finFunCodec t (finFunCodec t boolCodec))))).mapEquiv
    { toFun := fun p ↦ ⟨p.1, p.2.1, p.2.2.1, p.2.2.2⟩
      invFun := fun T ↦ (T.hasBad4, (T.vertPairFace, (T.vertPairNonEdgeFace, T.facePairVert)))
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

/-- Exact constant bit-length bound for `fourCycleTableCodec t`: `≤ 1 + 3 * t * t` bits. -/
theorem fourCycleTableCodec_length_le (t : ℕ) (T : FourCycleTable t) :
    ((fourCycleTableCodec t).enc T).length ≤ 1 + 3 * t * t := by
  have hb : ∀ f : Fin t → Fin t → Bool,
      ((finFunCodec t (finFunCodec t boolCodec)).enc f).length ≤ t * (t * 1) := fun f ↦
    finFunCodec_length_le t _ fun _ ↦ finFunCodec_length_le t boolCodec fun _ ↦ by simp
  have h1 := hb T.vertPairFace
  have h2 := hb T.vertPairNonEdgeFace
  have h3 := hb T.facePairVert
  simp only [fourCycleTableCodec, Codec.mapEquiv_length, pairCodec_length, boolCodec_length,
    Equiv.coe_fn_symm_mk]
  have hm : t * (t * 1) = t * t := by ring
  have h3t : 3 * t * t = t * t + t * t + t * t := by ring
  omega

end AncAndFourCycleCodecs

/-! ### 4. Finite `DPTable ℕ t` Representation (`FinDPTable`), Codecs, and Size Bounds -/

section FinDPTableCodec

/-- All lists of length `m` with elements drawn from `elems`. -/
def allListsOfLen {α : Type*} (elems : List α) : ℕ → List (List α)
  | 0 => [[]]
  | m + 1 => elems.flatMap fun x ↦ (allListsOfLen elems m).map (x :: ·)

/-- Membership characterization for `allListsOfLen`. -/
theorem mem_allListsOfLen {α : Type*} {elems : List α} {m : ℕ} {L : List α} :
    L ∈ allListsOfLen elems m ↔ L.length = m ∧ ∀ x ∈ L, x ∈ elems := by
  induction m generalizing L with
  | zero =>
    simp only [allListsOfLen, List.mem_singleton]
    constructor
    · rintro rfl; simp
    · rintro ⟨hlen, _⟩; exact List.eq_nil_of_length_eq_zero hlen
  | succ m ih =>
    simp only [allListsOfLen, List.mem_flatMap, List.mem_map]
    constructor
    · rintro ⟨x, hx, tl, htl, rfl⟩
      obtain ⟨hlen, hall⟩ := ih.mp htl
      refine ⟨by simp [hlen], fun y hy ↦ ?_⟩
      rcases List.mem_cons.mp hy with rfl | hytl
      · exact hx
      · exact hall y hytl
    · rintro ⟨hlen, hall⟩
      cases L with
      | nil => simp at hlen
      | cons x tl =>
        exact ⟨x, hall x List.mem_cons_self, tl,
          ih.mpr ⟨by simpa using hlen, fun y hy ↦ hall y (List.mem_cons_of_mem x hy)⟩, rfl⟩

/-- Boolean check for the `CyclePattern.nodup_some` condition. -/
private def checkNodupSome {t : ℕ} (seq : List (Option (Fin t))) : Bool :=
  (List.finRange seq.length).all fun a ↦
    (List.finRange seq.length).all fun b ↦
      match seq[a.1]'a.2, seq[b.1]'b.2 with
      | some i, some j => decide (i = j → a = b)
      | _, _ => true

private lemma checkNodupSome_iff {t : ℕ} (seq : List (Option (Fin t))) :
    checkNodupSome seq = true ↔
      ∀ (a b : Fin seq.length) (i : Fin t), seq[a.1] = some i → seq[b.1] = some i → a = b := by
  simp only [checkNodupSome, List.all_eq_true, List.mem_finRange, true_implies]
  constructor
  · intro h a b i ha hb
    have hab := h a b
    rw [ha, hb] at hab
    exact (of_decide_eq_true hab) rfl
  · intro h a b
    cases ha : seq[a.1]'a.2 with
    | none => rfl
    | some i =>
      cases hb : seq[b.1]'b.2 with
      | none => rfl
      | some j =>
        exact decide_eq_true fun hij ↦ h a b i ha (hij ▸ hb)

/-- Complete finite enumeration of all `CyclePattern t` values. -/
def allCyclePatterns (t : ℕ) : List (CyclePattern t) :=
  let elems : List (Option (Fin t)) := none :: (List.finRange t).map some
  let raw := allListsOfLen elems 6 ++ allListsOfLen elems 8 ++ allListsOfLen elems 10
  raw.filterMap fun seq ↦
    if h : (seq.length = 6 ∨ seq.length = 8 ∨ seq.length = 10) ∧ checkNodupSome seq = true then
      some ⟨seq, h.1, (checkNodupSome_iff seq).mp h.2⟩
    else none

/-- Every `CyclePattern t` belongs to `allCyclePatterns t`. -/
theorem mem_allCyclePatterns {t : ℕ} (π : CyclePattern t) : π ∈ allCyclePatterns t := by
  simp only [allCyclePatterns, List.mem_filterMap]
  have hmem_elems : ∀ x ∈ π.seq, x ∈ none :: (List.finRange t).map some := fun x _ ↦ by
    cases x with
    | none => exact List.mem_cons_self
    | some i => exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩)
  have hraw : π.seq ∈
      allListsOfLen (none :: (List.finRange t).map some) 6 ++
      allListsOfLen (none :: (List.finRange t).map some) 8 ++
      allListsOfLen (none :: (List.finRange t).map some) 10 := by
    simp only [List.mem_append, mem_allListsOfLen]
    rcases π.len_valid with h | h | h
    · exact Or.inl (Or.inl ⟨h, hmem_elems⟩)
    · exact Or.inl (Or.inr ⟨h, hmem_elems⟩)
    · exact Or.inr ⟨h, hmem_elems⟩
  have hcond : (π.seq.length = 6 ∨ π.seq.length = 8 ∨ π.seq.length = 10) ∧
      checkNodupSome π.seq = true :=
    ⟨π.len_valid, (checkNodupSome_iff π.seq).mpr π.nodup_some⟩
  refine ⟨π.seq, hraw, ?_⟩
  rw [dite_eq_left hcond]

/-- Existence of a duplicate-free enumeration of all canonical state descriptors `(π, J)` with
`J.Sublist (patternIntervals π)` at boundary size `t`. -/
private lemma exists_allStateDescs (t : ℕ) :
    ∃ L : List (StateDesc t), L.Nodup ∧
      ∀ sd : StateDesc t, sd ∈ L ↔ sd.2.Sublist (patternIntervals sd.1) := by
  refine ⟨((allCyclePatterns t).flatMap fun π ↦
      (patternIntervals π).sublists.map fun J ↦ (π, J)).dedup,
    List.nodup_dedup _, fun sd ↦ ?_⟩
  simp only [List.mem_dedup, List.mem_flatMap, List.mem_map, List.mem_sublists]
  constructor
  · rintro ⟨π, _, J, hsub, heq⟩
    cases heq; exact hsub
  · intro hsub
    exact ⟨sd.1, mem_allCyclePatterns sd.1, sd.2, hsub, rfl⟩

/-- Canonical duplicate-free finite list of all valid state descriptors `(π, J)` with
`J.Sublist (patternIntervals π)` at boundary size `t` (kept opaque via `Classical.choose` to avoid
exponential kernel unfolding of length-`10` pattern lists). -/
noncomputable def allStateDescs (t : ℕ) : List (StateDesc t) :=
  (exists_allStateDescs t).choose

/-- `allStateDescs t` has no duplicates. -/
theorem allStateDescs_nodup (t : ℕ) : (allStateDescs t).Nodup :=
  (exists_allStateDescs t).choose_spec.1

/-- Membership in `allStateDescs t` is exact:
`sd ∈ allStateDescs t ↔ sd.2.Sublist (patternIntervals sd.1)`. -/
theorem mem_allStateDescs_iff {t : ℕ} (sd : StateDesc t) :
    sd ∈ allStateDescs t ↔ sd.2.Sublist (patternIntervals sd.1) :=
  (exists_allStateDescs t).choose_spec.2 sd

/-- Exact index lookup in a `List α` returning `Option (Fin L.length)`. -/
def listFinIdxOf? {α : Type*} [DecidableEq α] : (L : List α) → α → Option (Fin L.length)
  | [], _ => none
  | hd :: tl, a =>
    if a = hd then some ⟨0, Nat.zero_lt_succ _⟩
    else (listFinIdxOf? tl a).map fun i ↦ ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩

/-- In a `Nodup` list `L`, `listFinIdxOf? L (L[i]'hi) = some ⟨i, hi⟩`. -/
theorem listFinIdxOf?_getElem {α : Type*} [DecidableEq α] {L : List α} (hnd : L.Nodup)
    (i : Fin L.length) : listFinIdxOf? L (L[i.1]'i.2) = some i := by
  induction L with
  | nil => exact Fin.elim0 i
  | cons hd tl ih =>
    obtain ⟨hnot, hnd_tl⟩ := List.nodup_cons.mp hnd
    cases i using Fin.cases with
    | zero => simp [listFinIdxOf?]
    | succ j =>
      have hne : tl[j.1]'j.2 ≠ hd := fun h ↦ hnot (h ▸ List.getElem_mem j.2)
      change listFinIdxOf? (hd :: tl) (tl[j.1]'j.2) = some j.succ
      dsimp only [listFinIdxOf?]
      rw [ite_eq_right hne, ih hnd_tl j]
      rfl

/-- If `a ∉ L`, then `listFinIdxOf? L a = none`. -/
theorem listFinIdxOf?_eq_none {α : Type*} [DecidableEq α] {L : List α} {a : α} (h : a ∉ L) :
    listFinIdxOf? L a = none := by
  induction L with
  | nil => rfl
  | cons hd tl ih =>
    have hne : a ≠ hd := fun heq ↦ h (heq ▸ List.mem_cons_self)
    have htl : a ∉ tl := fun hmem ↦ h (List.mem_cons_of_mem hd hmem)
    simp [listFinIdxOf?, hne, ih htl]

/-- Finite, `DecidableEq`, bitstring-encodable representation of `DPTable ℕ t`:
stores one `List (PartialSol ℕ)` for each canonical state descriptor in `allStateDescs t`, plus
the capped minimum bad-cycle length `ell`. -/
abbrev FinDPTable (t : ℕ) := (Fin (allStateDescs t).length → List (PartialSol ℕ)) × ℕ

/-- Cast a `FinDPTable t₁` across a boundary-size equality `t₁ = t₂`. -/
noncomputable def FinDPTable.cast {t₁ t₂ : ℕ} (h : t₁ = t₂) (F : FinDPTable t₁) : FinDPTable t₂ :=
  h ▸ F

/-- Lift a `FinDPTable t` to a semantic `DPTable ℕ t`. -/
noncomputable def FinDPTable.toDPTable {t : ℕ} (F : FinDPTable t) : DPTable ℕ t where
  entries sd :=
    match listFinIdxOf? (allStateDescs t) sd with
    | some idx => F.1 idx
    | none => []
  ell := F.2

/-- Project a `DPTable ℕ t` to its finite representation `FinDPTable t`. -/
noncomputable def DPTable.toFinDPTable {t : ℕ} (T : DPTable ℕ t) : FinDPTable t :=
  (fun idx ↦ T.entries ((allStateDescs t)[idx.1]'idx.2), T.ell)

/-- `FinDPTable.toDPTable` preserves `ell`. -/
@[simp] theorem FinDPTable.toDPTable_ell {t : ℕ} (F : FinDPTable t) :
    F.toDPTable.ell = F.2 := by rfl

/-- `FinDPTable.toDPTable` commutes with `cast`. -/
theorem FinDPTable.toDPTable_cast {t₁ t₂ : ℕ} (h : t₁ = t₂) (F : FinDPTable t₁) :
    (F.cast h).toDPTable = F.toDPTable.cast h := by
  cases h; rw [DPTable.cast_rfl]; rfl

/-- Round-trip: every `DPTable ℕ t` whose entries vanish off valid sublists recovers itself via
`toFinDPTable.toDPTable`. -/
theorem DPTable.toFinDPTable_toDPTable {t : ℕ} {T : DPTable ℕ t}
    (hbad : ∀ sd : StateDesc t, ¬ sd.2.Sublist (patternIntervals sd.1) → T.entries sd = []) :
    T.toFinDPTable.toDPTable = T := by
  cases T with | mk entries ell =>
  dsimp only [DPTable.toFinDPTable, FinDPTable.toDPTable]
  congr 1; funext sd
  by_cases hsub : sd.2.Sublist (patternIntervals sd.1)
  · have hmem : sd ∈ allStateDescs t := (mem_allStateDescs_iff sd).mpr hsub
    obtain ⟨i, hi, hget⟩ := List.getElem_of_mem hmem
    have hidx : listFinIdxOf? (allStateDescs t) sd = some ⟨i, hi⟩ := by
      rw [← hget]; exact listFinIdxOf?_getElem (allStateDescs_nodup t) ⟨i, hi⟩
    simp [hidx, hget]
  · have hnmem : sd ∉ allStateDescs t := fun h ↦ hsub ((mem_allStateDescs_iff sd).mp h)
    rw [listFinIdxOf?_eq_none hnmem]
    exact (hbad sd hsub).symm

/-- Prefix-free codec for `PartialSol ℕ`. -/
def partialSolCodec : Codec (PartialSol ℕ) :=
  (pairCodec (listCodec (optionCodec natCodec))
    (listCodec (optionCodec (listCodec natCodec)))).mapEquiv
    { toFun := fun p ↦ ⟨p.1, p.2⟩
      invFun := fun Q ↦ (Q.slot, Q.tripleCands)
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

/-- Bit-length bound for `partialSolCodec` on a bounded `PartialSol ℕ` with slot/tripleCands
length `≤ 10`, every candidate list of length `≤ 2`, and every node ID `≤ B`. -/
theorem partialSolCodec_length_le {Q : PartialSol ℕ} {B : ℕ}
    (hslen : Q.slot.length ≤ 10) (hclen : Q.tripleCands.length ≤ 10)
    (hslot_le : ∀ x ∈ Q.slot.filterMap id, x ≤ B)
    (hcand_le : ∀ S ∈ Q.tripleCands.filterMap id, S.length ≤ 2 ∧ ∀ x ∈ S, x ≤ B) :
    (partialSolCodec.enc Q).length ≤ 60 * Nat.log 2 B + 200 := by
  have h10 : (natCodec.enc Q.slot.length).length ≤ 9 := by
    have := natCodec_length_le_of_le hslen
    have hlog10 : Nat.log 2 10 = 3 := by decide
    omega
  have h10c : (natCodec.enc Q.tripleCands.length).length ≤ 9 := by
    have := natCodec_length_le_of_le hclen
    have hlog10 : Nat.log 2 10 = 3 := by decide
    omega
  have hs : ((listCodec (optionCodec natCodec)).enc Q.slot).length ≤
      9 + 10 * (2 * Nat.log 2 B + 4) := by
    have hlist := listCodec_length_le (optionCodec natCodec) (L := Q.slot)
      (M := 2 * Nat.log 2 B + 4) fun o ho ↦ by
        rw [optionCodec_length]
        cases o with
        | none => dsimp only; omega
        | some x =>
          dsimp only
          have hx : x ≤ B := hslot_le x (List.mem_filterMap.mpr ⟨some x, ho, rfl⟩)
          have := natCodec_length_le_of_le hx; omega
    have hmul : Q.slot.length * (2 * Nat.log 2 B + 4) ≤ 10 * (2 * Nat.log 2 B + 4) :=
      Nat.mul_le_mul_right _ hslen
    omega
  have hc : ((listCodec (optionCodec (listCodec natCodec))).enc Q.tripleCands).length ≤
      9 + 10 * (4 * Nat.log 2 B + 14) := by
    have hlist := listCodec_length_le (optionCodec (listCodec natCodec)) (L := Q.tripleCands)
      (M := 4 * Nat.log 2 B + 14) fun o ho ↦ by
        rw [optionCodec_length]
        cases o with
        | none => dsimp only; omega
        | some S =>
          dsimp only
          have hS := hcand_le S (List.mem_filterMap.mpr ⟨some S, ho, rfl⟩)
          have hSlist := listCodec_length_le natCodec (L := S) (M := 2 * Nat.log 2 B + 3)
            (fun x hx ↦ natCodec_length_le_of_le (hS.2 x hx))
          have h2 : (natCodec.enc S.length).length ≤ 7 := by
            have := natCodec_length_le_of_le hS.1
            have hlog2 : Nat.log 2 2 = 1 := by decide
            omega
          have hmulS : S.length * (2 * Nat.log 2 B + 3) ≤ 2 * (2 * Nat.log 2 B + 3) :=
            Nat.mul_le_mul_right _ hS.1
          omega
    have hmul : Q.tripleCands.length * (4 * Nat.log 2 B + 14) ≤ 10 * (4 * Nat.log 2 B + 14) :=
      Nat.mul_le_mul_right _ hclen
    omega
  simp only [partialSolCodec, Codec.mapEquiv_length, pairCodec_length, Equiv.coe_fn_symm_mk]
  omega

/-- Prefix-free codec for `FinDPTable t`. -/
noncomputable def finDPTableCodec (t : ℕ) : Codec (FinDPTable t) :=
  pairCodec (finFunCodec (allStateDescs t).length (listCodec partialSolCodec)) natCodec

/-- Predicate expressing that a `DPTable ℕ t` is well-bounded with all node IDs `≤ B`. -/
def DPTableBounded {t : ℕ} (B : ℕ) (T : DPTable ℕ t) : Prop :=
  T.ell ≤ 10 ∧
  (∀ sd : StateDesc t, ¬ sd.2.Sublist (patternIntervals sd.1) → T.entries sd = []) ∧
  (∀ sd : StateDesc t, (T.entries sd).length ≤ dpTau ∧
    ∀ Q ∈ T.entries sd,
      Q.slot.length ≤ 10 ∧ Q.tripleCands.length ≤ 10 ∧
      (∀ x ∈ Q.slot.filterMap id, x ≤ B) ∧
      (∀ S ∈ Q.tripleCands.filterMap id, S.length ≤ 2 ∧ ∀ x ∈ S, x ≤ B))

/-- Entries of a `DPTableBounded` table vanish off valid interval sublists. -/
theorem DPTableBounded.entries_bad {t B : ℕ} {T : DPTable ℕ t} (hT : DPTableBounded B T)
    (sd : StateDesc t) (hsub : ¬ sd.2.Sublist (patternIntervals sd.1)) :
    T.entries sd = [] :=
  hT.2.1 sd hsub

/-- Slope constant for `finDPTableCodec t` (depends ONLY on `t`). -/
noncomputable def finDPTableSlope (t : ℕ) : ℕ :=
  (allStateDescs t).length * (dpTau * 60)

/-- Additive constant for `finDPTableCodec t` (depends ONLY on `t`). -/
noncomputable def finDPTableConst (t : ℕ) : ℕ :=
  (allStateDescs t).length * (2 * Nat.log 2 dpTau + 3 + dpTau * 200) + 9

/-- `O(log B)` bit-length bound for `finDPTableCodec t` on any `DPTableBounded B T`. -/
theorem finDPTableCodec_length_le {t B : ℕ} {T : DPTable ℕ t} (hT : DPTableBounded B T) :
    ((finDPTableCodec t).enc T.toFinDPTable).length ≤
      finDPTableSlope t * Nat.log 2 B + finDPTableConst t := by
  have hell : (natCodec.enc T.ell).length ≤ 9 := by
    have := natCodec_length_le_of_le (le_trans hT.1 (by omega : 10 ≤ 10))
    have hlog10 : Nat.log 2 10 = 3 := by decide
    omega
  have hrows : ((finFunCodec (allStateDescs t).length (listCodec partialSolCodec)).enc
      T.toFinDPTable.1).length ≤
      (allStateDescs t).length *
        ((2 * Nat.log 2 dpTau + 3) + dpTau * (60 * Nat.log 2 B + 200)) := by
    refine finFunCodec_length_le _ _ fun idx ↦ ?_
    dsimp only [DPTable.toFinDPTable]
    set sd := (allStateDescs t)[idx.1]'idx.2
    obtain ⟨hlen, hQall⟩ := hT.2.2 sd
    have hlist := listCodec_length_le partialSolCodec (L := T.entries sd)
      (M := 60 * Nat.log 2 B + 200) fun Q hQ ↦ by
        obtain ⟨h1, h2, h3, h4⟩ := hQall Q hQ
        exact partialSolCodec_length_le h1 h2 h3 h4
    have hlen_c := natCodec_length_le_of_le hlen
    have hmul : (T.entries sd).length * (60 * Nat.log 2 B + 200) ≤
        dpTau * (60 * Nat.log 2 B + 200) := Nat.mul_le_mul_right _ hlen
    omega
  simp only [finDPTableCodec, pairCodec_length, finDPTableSlope, finDPTableConst]
  change ((finFunCodec (allStateDescs t).length (listCodec partialSolCodec)).enc
      T.toFinDPTable.1).length + (natCodec.enc T.ell).length ≤ _
  have hring :
      (allStateDescs t).length *
        ((2 * Nat.log 2 dpTau + 3) + dpTau * (60 * Nat.log 2 B + 200)) + 9 =
      (allStateDescs t).length * (dpTau * 60) * Nat.log 2 B +
        ((allStateDescs t).length * (2 * Nat.log 2 dpTau + 3 + dpTau * 200) + 9) := by ring
  omega

/-- `DPTableBounded` is preserved by `DPTable.cast`. -/
theorem dpTableBounded_cast {t₁ t₂ B : ℕ} (h : t₁ = t₂) {T : DPTable ℕ t₁}
    (hT : DPTableBounded B T) : DPTableBounded B (T.cast h) := by
  subst h; rw [DPTable.cast_rfl]; exact hT

/-- Helper: every `edgeFaces` list in `(planarLocalAncInfo M anc).map nodeId isVertNat` has length
`≤ 2` and all its elements are `≤ B` when `∀ x, nodeId x ≤ B`. -/
theorem planarLocalAncInfo_map_bounds {V : Type*} {G : SimpleGraph V} (M : PlanarMap G) {t B : ℕ}
    (anc : Fin t → V ⊕ Face M) {nodeId : V ⊕ Face M → ℕ} (hB : ∀ x, nodeId x ≤ B) :
    let info := (planarLocalAncInfo M anc).map nodeId isVertNat
    (∀ i, info.anc i ≤ B) ∧
    (∀ i j, (info.edgeFaces i j).length ≤ 2) ∧
    (∀ i j, ∀ x ∈ info.edgeFaces i j, x ≤ B) := by
  classical
  refine ⟨fun i ↦ by simp only [LocalAncInfo.map_anc]; exact hB _, fun i j ↦ ?_,
    fun i j x hx ↦ ?_⟩
  · simp only [LocalAncInfo.map_edgeFaces, List.length_map]
    exact planarLocalAncInfo_edgeFaces_length_le anc i j
  · simp only [LocalAncInfo.map_edgeFaces, List.mem_map] at hx
    obtain ⟨y, _, rfl⟩ := hx
    exact hB y

/-- Every `VerifiedDPForest` over `nodeId : V ⊕ Face M → ℕ` bounded by `B` satisfies
`DPTableBounded B` at every node table `F.tab v` and every prefix table `F.pref v j`. -/
theorem verifiedDPForest_bounds {V : Type*} {G : SimpleGraph V} {M : PlanarMap G}
    {H_verts : Set (V ⊕ Face M)} {h B : ℕ}
    (S : SpanningTD ((augRadialGraph M).induce H_verts) h)
    {nodeId : V ⊕ Face M → ℕ} (hB : ∀ x, nodeId x ≤ B)
    {children : H_verts → List H_verts}
    (hch_mem : ∀ v u, u ∈ children v ↔ S.td.parent u = some v)
    (F : VerifiedDPForest S nodeId isVertNat children) :
    (∀ v : H_verts, DPTableBounded B (F.tab v)) ∧
    (∀ v : H_verts, ∀ j : Fin (children v).length, DPTableBounded B (F.pref v j)) := by
  have hind : ∀ k : ℕ, ∀ v : H_verts, h - (S.td.level v : ℕ) < k →
      DPTableBounded B (F.tab v) ∧
      ∀ j : Fin (children v).length, DPTableBounded B (F.pref v j) := by
    intro k
    induction k with
    | zero => intro _ hlt; omega
    | succ k ih =>
      intro v hv
      by_cases hnil : children v = []
      · have hleaf := F.leaf_check v hnil
        have hinfo := planarLocalAncInfo_map_bounds M (fun i ↦ (S.ancAtChild v i).1) hB
        have htab : DPTableBounded B (F.tab v) := by
          refine ⟨hleaf.ell_le, hleaf.entries_bad, fun sd ↦ ?_⟩
          by_cases hsub : sd.2.Sublist (patternIntervals sd.1)
          · have hent := hleaf.entries_good sd hsub
            set infoV := (planarLocalAncInfo M (fun i ↦ (S.ancAtChild v i).1)).map nodeId isVertNat
            set Q₀ := mkLeafPartialSol infoV sd.1 sd.2
            have hdp1 : 1 ≤ dpTau := by rw [dpTau_eq]; omega
            refine ⟨by rw [hent]; split_ifs <;> simp [hdp1], fun Q hQ ↦ ?_⟩
            rw [hent] at hQ
            split_ifs at hQ with hok
            · have hQq : Q = Q₀ := List.mem_singleton.mp hQ
              subst hQq
              have hm := sd.1.len_bounds
              obtain ⟨hsl, hcl, hsx, hcs⟩ := mkLeafPartialSol_bounds infoV sd.1 sd.2
              dsimp only [Q₀]
              refine ⟨by omega, by omega, fun x hx ↦ ?_, fun S hS ↦ ?_⟩
              · obtain ⟨i, rfl⟩ := hsx x hx; exact hinfo.1 i
              · rcases hcs S hS with ⟨iu, iw, rfl⟩ | ⟨ifa, rfl⟩
                · exact ⟨hinfo.2.1 iu iw, hinfo.2.2 iu iw⟩
                · exact ⟨by simp, fun x hx ↦ by rw [List.mem_singleton.mp hx]; exact hinfo.1 ifa⟩
            · simp at hQ
          · rw [hleaf.entries_bad sd hsub]; simp
        exact ⟨htab, fun j ↦ (by rw [hnil] at j; exact Fin.elim0 j)⟩
      · have hpos : 0 < (children v).length := List.length_pos_iff.mpr hnil
        have hpar : ∀ u ∈ children v, S.td.parent u = some v := fun u hu ↦ (hch_mem v u).mp hu
        have hchild_bd : ∀ (j : ℕ) (hj : j < (children v).length)
            (hlev : (S.td.level ((children v)[j]'hj) : ℕ) = (S.td.level v : ℕ) + 1),
            DPTableBounded B ((F.tab ((children v)[j]'hj)).cast hlev) := by
          intro j hj hlev
          have hc_lt : h - (S.td.level ((children v)[j]'hj) : ℕ) < k := by
            have := (S.td.level ((children v)[j]'hj)).2; omega
          exact dpTableBounded_cast hlev (ih _ hc_lt).1
        have hpref_bd : ∀ (m : ℕ) (hm : m < (children v).length),
            DPTableBounded B (F.pref v ⟨m, hm⟩) := by
          intro m
          induction m with
          | zero =>
            intro hm
            have hlev0 := S.level_child_eq (hpar _ (List.getElem_mem hm))
            rw [F.pref_zero v hm hlev0]
            exact hchild_bd 0 hm hlev0
          | succ m ihm =>
            intro hm
            have hbd1 := ihm (by omega)
            have hlev_next := S.level_child_eq (hpar _ (List.getElem_mem hm))
            have hbd2 := hchild_bd (m + 1) hm hlev_next
            have hchk := F.pref_succ v m hm hlev_next
            refine ⟨hchk.ell_le_ten, fun sd hnsub ↦ ?_, fun sd ↦ ?_⟩
            · cases hent : (F.pref v ⟨m + 1, hm⟩).entries sd with
              | nil => rfl
              | cons Q _ =>
                have hQ : Q ∈ (F.pref v ⟨m + 1, hm⟩).entries sd := by
                  rw [hent]; exact List.mem_cons_self
                exact (hnsub ((hchk.entries_valid sd).2.2 Q hQ).1).elim
            · refine ⟨(hchk.entries_valid sd).1, fun Q hQ ↦ ?_⟩
              obtain ⟨_, J₁, J₂, _, Q₁, hQ₁, Q₂, hQ₂, rfl⟩ := (hchk.entries_valid sd).2.2 Q hQ
              obtain ⟨hl1, hcl1, hsl1, hca1⟩ := (hbd1.2.2 (sd.1, J₁)).2 Q₁ hQ₁
              obtain ⟨hl2, hcl2, hsl2, hca2⟩ := (hbd2.2.2 (sd.1, J₂)).2 Q₂ hQ₂
              have hslot_bd : ∀ x ∈ (mergePartialSol
                  ((planarLocalAncInfo M (fun i ↦ (S.ancAtChild v i).1)).map nodeId isVertNat)
                  Q₁ Q₂).slot.filterMap id, x ≤ B := by
                intro x hx
                obtain ⟨o, ho, hoid⟩ := List.mem_filterMap.mp hx
                cases o with
                | none => simp at hoid
                | some y =>
                  have hy : y = x := Option.some.inj hoid; subst hy
                  rw [mergePartialSol_slot, List.mem_map] at ho
                  obtain ⟨pos, _, hpos⟩ := ho
                  cases hq1 : Q₁.slot[pos]?.join with
                  | some a =>
                    rw [hq1] at hpos
                    have ha : a = y := Option.some.inj hpos; subst ha
                    have hmem1 : a ∈ Q₁.slot.filterMap id := by
                      cases hp : Q₁.slot[pos]? with
                      | none => simp [hp] at hq1
                      | some o1 =>
                        rw [hp] at hq1; simp only [Option.join_some] at hq1; subst hq1
                        exact List.mem_filterMap.mpr ⟨some a, List.mem_of_getElem? hp, rfl⟩
                    exact hsl1 a hmem1
                  | none =>
                    rw [hq1] at hpos
                    have hmem2 : y ∈ Q₂.slot.filterMap id := by
                      cases hp : Q₂.slot[pos]? with
                      | none => simp [hp] at hpos
                      | some o2 =>
                        rw [hp] at hpos; simp only [Option.join_some] at hpos; subst hpos
                        exact List.mem_filterMap.mpr ⟨some y, List.mem_of_getElem? hp, rfl⟩
                    exact hsl2 y hmem2
              refine ⟨by rw [mergePartialSol_slot]; simp [hl1],
                by rw [mergePartialSol_tripleCands]; simp [hl1], hslot_bd, fun S hS ↦ ?_⟩
              obtain ⟨o, ho, hoid⟩ := List.mem_filterMap.mp hS
              cases o with
              | none => simp at hoid
              | some S' =>
                have hSS : S' = S := Option.some.inj hoid; subst hSS
                rw [mergePartialSol_tripleCands, List.mem_map] at ho
                obtain ⟨pos, _, hpos⟩ := ho
                cases hc1 : Q₁.tripleCands[pos]?.join with
                | some S₁ =>
                  rw [hc1] at hpos
                  have hEq : S₁ = S' := Option.some.inj hpos; subst hEq
                  cases hp : Q₁.tripleCands[pos]? with
                  | none => simp [hp] at hc1
                  | some o1 =>
                    rw [hp] at hc1; simp only [Option.join_some] at hc1; subst hc1
                    exact hca1 S₁ (List.mem_filterMap.mpr ⟨some S₁, List.mem_of_getElem? hp, rfl⟩)
                | none =>
                  rw [hc1] at hpos
                  cases hc2 : Q₂.tripleCands[pos]?.join with
                  | some S₂ =>
                    rw [hc2] at hpos
                    have hEq : S₂ = S' := Option.some.inj hpos; subst hEq
                    cases hp : Q₂.tripleCands[pos]? with
                    | none => simp [hp] at hc2
                    | some o2 =>
                      rw [hp] at hc2; simp only [Option.join_some] at hc2; subst hc2
                      exact hca2 S₂ (List.mem_filterMap.mpr ⟨some S₂, List.mem_of_getElem? hp, rfl⟩)
                  | none =>
                    rw [hc2] at hpos
                    set Qm := mergePartialSol
                      ((planarLocalAncInfo M (fun i ↦ (S.ancAtChild v i).1)).map nodeId isVertNat)
                      Q₁ Q₂
                    cases hs0 : Qm.slot[pos]?.join with
                    | none => rw [hs0] at hpos; simp at hpos
                    | some u =>
                      cases hs1 : Qm.slot[(pos + 1) % Q₁.slot.length]?.join with
                      | none => rw [hs0, hs1] at hpos; simp at hpos
                      | some f =>
                        cases hs2 : Qm.slot[(pos + 2) % Q₁.slot.length]?.join with
                        | none => rw [hs0, hs1, hs2] at hpos; simp at hpos
                        | some w =>
                          rw [hs0, hs1, hs2] at hpos
                          dsimp only at hpos
                          split_ifs at hpos with hvf
                          have hEq : [f] = S' := Option.some.inj hpos
                          rw [← hEq]
                          refine ⟨by simp, fun x hx ↦ ?_⟩
                          rw [List.mem_singleton.mp hx]
                          cases hp : Qm.slot[(pos + 1) % Q₁.slot.length]? with
                          | none => simp [hp] at hs1
                          | some o1 =>
                            rw [hp] at hs1; simp only [Option.join_some] at hs1; subst hs1
                            exact hslot_bd f (List.mem_filterMap.mpr
                              ⟨some f, List.mem_of_getElem? hp, rfl⟩)
        have hbd_last := hpref_bd ((children v).length - 1) (Nat.sub_lt hpos (by omega))
        have hchk_p := F.parent_check v hpos
        have htab : DPTableBounded B (F.tab v) := by
          refine ⟨by rw [hchk_p.ell_eq]; exact hbd_last.1, fun sd hnsub ↦ ?_, fun sd ↦ ?_⟩
          · cases hent : (F.tab v).entries sd with
            | nil => rfl
            | cons Q _ =>
              have hQ : Q ∈ (F.tab v).entries sd := by rw [hent]; exact List.mem_cons_self
              exact (hnsub ((hchk_p.entries_valid sd).2.2 Q hQ).1).elim
          · refine ⟨(hchk_p.entries_valid sd).1, fun Q hQ ↦ ?_⟩
            obtain ⟨_, sdc, _, hQch⟩ := (hchk_p.entries_valid sd).2.2 Q hQ
            exact (hbd_last.2.2 sdc).2 Q hQch
        exact ⟨htab, fun j ↦ hpref_bd j.1 j.2⟩
  exact ⟨fun v ↦ (hind (h + 1) v (by omega)).1, fun v ↦ (hind (h + 1) v (by omega)).2⟩

end FinDPTableCodec

end Papers.arxiv_2607_13677
