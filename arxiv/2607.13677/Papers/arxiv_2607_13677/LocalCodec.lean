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

public import Papers.arxiv_2607_13677.Defs

/-!
# Prefix-Free Bitstring Codecs and Certified Spanning-Tree Sum Aggregation

This module provides two foundational building blocks for the `O(log n)`-bit local certification
schemes in `PlanarMapCert.lean` and `LocalCertification.lean`:

1. **Prefix-free bitstring codecs (`Codec`)**:
   `unitCodec`, `boolCodec`, `natCodec` (with `(natCodec.enc x).length ≤ 2 * Nat.log 2 x + 3`),
   `pairCodec`, `optionCodec`, `sumCodec`, `listCodec`, `finCodec`, `finFunCodec`, and logarithmic
   size bounds for polynomial-bounded identifiers (`nat_log_lt_pow_le`).
2. **1-round certified spanning-tree sum aggregation (`SpanSumCert`)**:
   on any finite connected graph `G` with injective vertex identifiers `id : V → ℕ`, a local
   spanning-tree certificate `SpanSumCert` certifies `totalSum = ∑ v : V, w v` with `O(log n)` bits
   per vertex (`exists_spanSumCert` and `spanSumCert_sound`).
-/

public section

namespace Papers.arxiv_2607_13677

open SimpleGraph

/-! ### 1. Prefix-Free Bitstring Codecs -/

section Codecs

/-- A prefix-free binary codec for `α`: `dec (enc a ++ rest) = some (a, rest)` for all `a` and
trailing bitstrings `rest`. -/
structure Codec (α : Type*) where
  /-- Encode an element of `α` into a bitstring. -/
  enc : α → List Bool
  /-- Decode a prefix from a bitstring, returning the value and remaining suffix. -/
  dec : List Bool → Option (α × List Bool)
  /-- Prefix-free round-trip law. -/
  dec_enc : ∀ a rest, dec (enc a ++ rest) = some (a, rest)

/-- Decode an entire bitstring, requiring no trailing bits. -/
def Codec.decFull {α : Type*} (c : Codec α) (bits : List Bool) : Option α :=
  match c.dec bits with
  | some (a, []) => some a
  | _ => none

/-- Full round-trip law for `Codec.decFull`. -/
@[simp] theorem Codec.decFull_enc {α : Type*} (c : Codec α) (a : α) :
    c.decFull (c.enc a) = some a := by
  have h := c.dec_enc a []
  rw [List.append_nil] at h
  simp [Codec.decFull, h]

/-- Every prefix-free codec has an injective encoder. -/
theorem Codec.enc_injective {α : Type*} (c : Codec α) : Function.Injective c.enc := by
  intro a b h
  have h1 := c.decFull_enc a
  rw [h, c.decFull_enc] at h1
  exact (Option.some.inj h1).symm

/-- Zero-bit codec for `Unit`. -/
def unitCodec : Codec Unit where
  enc _ := []
  dec bs := some ((), bs)
  dec_enc _ _ := rfl

/-- Bit length of `unitCodec.enc`. -/
@[simp] theorem unitCodec_length (u : Unit) : (unitCodec.enc u).length = 0 := by rfl

/-- One-bit codec for `Bool`. -/
def boolCodec : Codec Bool where
  enc b := [b]
  dec
    | b :: rest => some (b, rest)
    | [] => none
  dec_enc _ _ := rfl

/-- Bit length of `boolCodec.enc`. -/
@[simp] theorem boolCodec_length (b : Bool) : (boolCodec.enc b).length = 1 := by rfl

/-- Unary-terminated encoding of `k : ℕ` (`k` copies of `true` followed by `false`). -/
private def unaryEnc (k : ℕ) : List Bool :=
  List.replicate k true ++ [false]

private def unaryDec : List Bool → Option (ℕ × List Bool)
  | [] => none
  | false :: rest => some (0, rest)
  | true :: rest => (unaryDec rest).map fun p ↦ (p.1 + 1, p.2)

private lemma unaryDec_enc (k : ℕ) (rest : List Bool) :
    unaryDec (unaryEnc k ++ rest) = some (k, rest) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [unaryEnc, List.replicate_succ, List.cons_append, unaryDec]
    have h : List.replicate k true ++ [false] ++ rest = unaryEnc k ++ rest := rfl
    rw [h, ih]
    rfl

private def takeExact : ℕ → List Bool → Option (List Bool × List Bool)
  | 0, bs => some ([], bs)
  | _ + 1, [] => none
  | k + 1, b :: bs => (takeExact k bs).map fun p ↦ (b :: p.1, p.2)

private lemma takeExact_append (L rest : List Bool) :
    takeExact L.length (L ++ rest) = some (L, rest) := by
  induction L with
  | nil => rfl
  | cons b tl ih =>
    simp only [List.length_cons, List.cons_append, takeExact, ih, Option.map_some]

/-- LSB-first binary representation of `n : ℕ` (with `natBin 0 = []`). -/
private def natBin : ℕ → List Bool
  | 0 => []
  | n + 1 => ((n + 1) % 2 == 1) :: natBin ((n + 1) / 2)

private def natBinDec : List Bool → ℕ
  | [] => 0
  | b :: bs => 2 * natBinDec bs + if b then 1 else 0

private lemma natBinDec_natBin (n : ℕ) : natBinDec (natBin n) = n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero => simp [natBin, natBinDec]
    | succ m =>
      rw [natBin, natBinDec, ih ((m + 1) / 2) (by omega)]
      by_cases hmod : (m + 1) % 2 = 1
      · simp [hmod]; omega
      · have h0 : (m + 1) % 2 = 0 := by omega
        simp [h0]; omega

private lemma natBin_length_le (n : ℕ) : (natBin n).length ≤ Nat.log 2 n + 1 := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero => simp [natBin]
    | succ m =>
      by_cases hm : m = 0
      · subst hm; simp [natBin]
      · have hge2 : 2 ≤ m + 1 := by omega
        rw [natBin, List.length_cons]
        have hrec := ih ((m + 1) / 2) (by omega)
        have hlog : Nat.log 2 (m + 1) = Nat.log 2 ((m + 1) / 2) + 1 :=
          Nat.log_of_one_lt_of_le (by omega) hge2
        omega

/-- Prefix-free codec for `ℕ` using unary-length-prefixed binary (`≤ 2 * Nat.log 2 n + 3` bits). -/
def natCodec : Codec ℕ where
  enc n := unaryEnc (natBin n).length ++ natBin n
  dec bs := do
    let (k, r1) ← unaryDec bs
    let (bits, r2) ← takeExact k r1
    some (natBinDec bits, r2)
  dec_enc n rest := by
    simp only [List.append_assoc, unaryDec_enc, bind, Option.bind_some, takeExact_append,
      natBinDec_natBin]

/-- Bit-length bound for `natCodec`: `(natCodec.enc n).length ≤ 2 * Nat.log 2 n + 3`. -/
theorem natCodec_length_le (n : ℕ) : (natCodec.enc n).length ≤ 2 * Nat.log 2 n + 3 := by
  have h1 : (natCodec.enc n).length = 2 * (natBin n).length + 1 := by
    simp [natCodec, unaryEnc]; omega
  have h2 := natBin_length_le n
  omega

/-- Monotonicity-friendly bit-length bound for `natCodec` from an upper bound `n ≤ B`. -/
theorem natCodec_length_le_of_le {n B : ℕ} (h : n ≤ B) :
    (natCodec.enc n).length ≤ 2 * Nat.log 2 B + 3 :=
  le_trans (natCodec_length_le n) (by have := Nat.log_mono_right (b := 2) h; omega)

/-- Logarithmic bound for a polynomial-bounded natural number: if `x < n ^ e` (or `x ≤ n ^ e`),
then `Nat.log 2 x ≤ e * (Nat.log 2 n + 1)`. -/
theorem nat_log_le_of_le_pow {x n e : ℕ} (hx : x ≤ n ^ e) :
    Nat.log 2 x ≤ e * (Nat.log 2 n + 1) := by
  by_cases hn : n = 0
  · subst hn
    cases e with
    | zero =>
      simp only [pow_zero] at hx
      have h0 : Nat.log 2 x = 0 := by
        have : x = 0 ∨ x = 1 := by omega
        rcases this with rfl | rfl <;> decide
      omega
    | succ e =>
      simp only [zero_pow (Nat.succ_ne_zero e), Nat.le_zero] at hx
      subst hx; simp
  · have hlt : n < 2 ^ (Nat.log 2 n + 1) := Nat.lt_pow_succ_log_self (by omega) n
    have hpow : n ^ e ≤ (2 ^ (Nat.log 2 n + 1)) ^ e := Nat.pow_le_pow_left (le_of_lt hlt) e
    have hpow' : (2 ^ (Nat.log 2 n + 1)) ^ e = 2 ^ ((Nat.log 2 n + 1) * e) := (pow_mul _ _ _).symm
    have hle : x ≤ 2 ^ (e * (Nat.log 2 n + 1)) := by
      calc x ≤ n ^ e := hx
        _ ≤ (2 ^ (Nat.log 2 n + 1)) ^ e := hpow
        _ = 2 ^ (e * (Nat.log 2 n + 1)) := by rw [hpow', mul_comm]
    have hlt2 : x < 2 ^ (e * (Nat.log 2 n + 1) + 1) := by
      have : 2 ^ (e * (Nat.log 2 n + 1)) < 2 ^ (e * (Nat.log 2 n + 1) + 1) :=
        Nat.pow_lt_pow_right (by omega) (Nat.lt_succ_self _)
      omega
    by_cases hx0 : x = 0
    · subst hx0; simp
    · have hlog := Nat.log_lt_of_lt_pow hx0 hlt2
      omega

/-- Pair codec `Codec (α × β)`. -/
def pairCodec {α β : Type*} (c₁ : Codec α) (c₂ : Codec β) : Codec (α × β) where
  enc p := c₁.enc p.1 ++ c₂.enc p.2
  dec bs :=
    match c₁.dec bs with
    | none => none
    | some (a, r1) =>
      match c₂.dec r1 with
      | none => none
      | some (b, r2) => some ((a, b), r2)
  dec_enc p rest := by
    simp only [List.append_assoc, c₁.dec_enc, c₂.dec_enc]

/-- Bit length of `pairCodec.enc`. -/
@[simp] theorem pairCodec_length {α β : Type*} (c₁ : Codec α) (c₂ : Codec β) (p : α × β) :
    ((pairCodec c₁ c₂).enc p).length = (c₁.enc p.1).length + (c₂.enc p.2).length := by
  simp [pairCodec]

/-- Option codec `Codec (Option α)`. -/
def optionCodec {α : Type*} (c : Codec α) : Codec (Option α) where
  enc
    | none => [false]
    | some a => true :: c.enc a
  dec
    | [] => none
    | false :: rest => some (none, rest)
    | true :: rest => (c.dec rest).map fun p ↦ (some p.1, p.2)
  dec_enc o rest := by
    cases o with
    | none => rfl
    | some a => simp [c.dec_enc]

/-- Bit length of `optionCodec.enc`. -/
theorem optionCodec_length {α : Type*} (c : Codec α) (o : Option α) :
    ((optionCodec c).enc o).length = match o with | none => 1 | some a => 1 + (c.enc a).length := by
  cases o <;> simp [optionCodec, add_comm]

/-- Sum codec `Codec (α ⊕ β)`. -/
def sumCodec {α β : Type*} (c₁ : Codec α) (c₂ : Codec β) : Codec (α ⊕ β) where
  enc
    | .inl a => false :: c₁.enc a
    | .inr b => true :: c₂.enc b
  dec
    | [] => none
    | false :: rest => (c₁.dec rest).map fun p ↦ (.inl p.1, p.2)
    | true :: rest => (c₂.dec rest).map fun p ↦ (.inr p.1, p.2)
  dec_enc s rest := by
    cases s with
    | inl a => simp [c₁.dec_enc]
    | inr b => simp [c₂.dec_enc]

/-- Decode exactly `k` concatenated elements using `c`. -/
private def decListN {α : Type*} (c : Codec α) : ℕ → List Bool → Option (List α × List Bool)
  | 0, bs => some ([], bs)
  | k + 1, bs => do
    let (a, r1) ← c.dec bs
    let (tl, r2) ← decListN c k r1
    some (a :: tl, r2)

private lemma decListN_enc {α : Type*} (c : Codec α) (L : List α) (rest : List Bool) :
    decListN c L.length (L.flatMap c.enc ++ rest) = some (L, rest) := by
  induction L with
  | nil => rfl
  | cons a tl ih =>
    simp only [List.length_cons, List.flatMap_cons, List.append_assoc, decListN, c.dec_enc,
      bind, Option.bind_some, ih]

/-- Length-prefixed list codec `Codec (List α)`. -/
def listCodec {α : Type*} (c : Codec α) : Codec (List α) where
  enc L := natCodec.enc L.length ++ L.flatMap c.enc
  dec bs :=
    match natCodec.dec bs with
    | none => none
    | some (k, r1) => decListN c k r1
  dec_enc L rest := by
    simp only [List.append_assoc, natCodec.dec_enc, decListN_enc]

/-- Bit-length bound for `listCodec`: if every element encodes in `≤ M` bits, then `L` encodes in
`≤ (natCodec.enc L.length).length + L.length * M` bits. -/
theorem listCodec_length_le {α : Type*} (c : Codec α) {L : List α} {M : ℕ}
    (hM : ∀ a ∈ L, (c.enc a).length ≤ M) :
    ((listCodec c).enc L).length ≤ (natCodec.enc L.length).length + L.length * M := by
  suffices hflat : (L.flatMap c.enc).length ≤ L.length * M by
    simp only [listCodec, List.length_append]; omega
  induction L with
  | nil => simp
  | cons a tl ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons]
    have ha := hM a List.mem_cons_self
    have htl := ih (fun x hx ↦ hM x (List.mem_cons_of_mem a hx))
    have : (tl.length + 1) * M = M + tl.length * M := by ring
    omega

/-- Codec for `Fin m` via `natCodec` with range check. -/
def finCodec (m : ℕ) : Codec (Fin m) where
  enc i := natCodec.enc i.1
  dec bs := do
    let (n, rest) ← natCodec.dec bs
    if h : n < m then some (⟨n, h⟩, rest) else none
  dec_enc i rest := by
    simp only [natCodec.dec_enc, bind, Option.bind_some, i.2, ↓reduceDIte]

/-- Bit-length bound for `finCodec m`. -/
theorem finCodec_length_le {m : ℕ} (i : Fin m) :
    ((finCodec m).enc i).length ≤ 2 * Nat.log 2 m + 3 :=
  natCodec_length_le_of_le (le_of_lt i.2)

private lemma decListN_length {α : Type*} (c : Codec α) :
    ∀ (k : ℕ) (bs : List Bool) (L : List α) (r : List Bool),
      decListN c k bs = some (L, r) → L.length = k := by
  intro k
  induction k with
  | zero =>
    intro bs L r h; simp only [decListN, Option.some.injEq, Prod.mk.injEq] at h; simp [← h.1]
  | succ k ih =>
    intro bs L r h
    simp only [decListN, bind] at h
    cases h1 : c.dec bs with
    | none => rw [h1] at h; simp at h
    | some p1 =>
      rw [h1] at h; simp only [Option.bind_some] at h
      cases h2 : decListN c k p1.2 with
      | none => rw [h2] at h; simp at h
      | some p2 =>
        rw [h2] at h
        simp only [Option.bind_some, Option.some.injEq, Prod.mk.injEq] at h
        rw [← h.1, List.length_cons, ih p1.2 p2.1 p2.2 h2]

/-- Fixed-length function codec `Codec (Fin m → α)`. -/
def finFunCodec {α : Type*} (m : ℕ) (c : Codec α) : Codec (Fin m → α) where
  enc f := (List.ofFn f).flatMap c.enc
  dec bs := do
    let (L, rest) ← decListN c m bs
    if h : L.length = m then
      some (fun i : Fin m ↦ L[i.1]'(by omega), rest)
    else none
  dec_enc f rest := by
    have hlen : (List.ofFn f).length = m := List.length_ofFn
    have hdec := decListN_enc c (List.ofFn f) rest
    rw [hlen] at hdec
    simp only [hdec, bind, Option.bind_some, hlen, ↓reduceDIte, Option.some.injEq, Prod.mk.injEq,
      and_true]
    funext i
    simp

/-- Bit-length bound for `finFunCodec m c`: if every value encodes in `≤ M` bits, then any
`f : Fin m → α` encodes in `≤ m * M` bits. -/
theorem finFunCodec_length_le {α : Type*} (m : ℕ) (c : Codec α) {f : Fin m → α} {M : ℕ}
    (hM : ∀ i : Fin m, (c.enc (f i)).length ≤ M) :
    ((finFunCodec m c).enc f).length ≤ m * M := by
  have hflat : ∀ L : List α, (∀ a ∈ L, (c.enc a).length ≤ M) →
      (L.flatMap c.enc).length ≤ L.length * M := by
    intro L
    induction L with
    | nil => intro _; simp
    | cons a tl ih =>
      intro hL
      simp only [List.flatMap_cons, List.length_append, List.length_cons]
      have ha := hL a List.mem_cons_self
      have htl := ih (fun x hx ↦ hL x (List.mem_cons_of_mem a hx))
      have : (tl.length + 1) * M = M + tl.length * M := by ring
      omega
  have h1 := hflat (List.ofFn f) (fun a ha ↦ by
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp ha; exact hM i)
  simpa [finFunCodec, List.length_ofFn] using h1

/-- Transport a `Codec α` across a bijection `e : α ≃ β`. -/
def Codec.mapEquiv {α β : Type*} (c : Codec α) (e : α ≃ β) : Codec β where
  enc b := c.enc (e.symm b)
  dec bs := (c.dec bs).map fun p ↦ (e p.1, p.2)
  dec_enc b rest := by simp [c.dec_enc]

/-- Bit length of `Codec.mapEquiv`. -/
@[simp] theorem Codec.mapEquiv_length {α β : Type*} (c : Codec α) (e : α ≃ β) (b : β) :
    ((c.mapEquiv e).enc b).length = (c.enc (e.symm b)).length := by rfl

end Codecs

/-! ### 2. Certified Spanning-Tree Sum Aggregation on Connected Graphs -/

section SpanSum

/-- Local spanning-tree sum-aggregation certificate stored at each vertex `v` of a connected
graph `G`:
- `rootId`: identifier of the unique tree root;
- `dist`: tree distance from `rootId` (`0` iff `v` is the root);
- `parentId`: identifier of `v`'s parent in the tree (or `id v` at the root);
- `subSum`: sum of vertex weights in `v`'s subtree;
- `totalSum`: broadcast global sum `∑ u : V, w u`. -/
@[ext]
structure SpanSumCert where
  /-- Identifier of the unique root. -/
  rootId : ℕ
  /-- Tree depth from the root (`0` at the root). -/
  dist : ℕ
  /-- Identifier of the parent (or self at the root). -/
  parentId : ℕ
  /-- Subtree sum of weights. -/
  subSum : ℕ
  /-- Broadcast global sum of weights. -/
  totalSum : ℕ
deriving DecidableEq

/-- Prefix-free codec for `SpanSumCert`. -/
def spanSumCodec : Codec SpanSumCert :=
  (pairCodec natCodec
    (pairCodec natCodec (pairCodec natCodec (pairCodec natCodec natCodec)))).mapEquiv
    { toFun := fun p ↦ ⟨p.1, p.2.1, p.2.2.1, p.2.2.2.1, p.2.2.2.2⟩
      invFun := fun c ↦ (c.rootId, (c.dist, (c.parentId, (c.subSum, c.totalSum))))
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

/-- Bit-length bound for `spanSumCodec`: if all five fields are `≤ B`, the encoding uses at most
`10 * Nat.log 2 B + 15` bits. -/
theorem spanSumCodec_length_le {c : SpanSumCert} {B : ℕ}
    (h1 : c.rootId ≤ B) (h2 : c.dist ≤ B) (h3 : c.parentId ≤ B)
    (h4 : c.subSum ≤ B) (h5 : c.totalSum ≤ B) :
    (spanSumCodec.enc c).length ≤ 10 * Nat.log 2 B + 15 := by
  have l1 := natCodec_length_le_of_le h1
  have l2 := natCodec_length_le_of_le h2
  have l3 := natCodec_length_le_of_le h3
  have l4 := natCodec_length_le_of_le h4
  have l5 := natCodec_length_le_of_le h5
  simp only [spanSumCodec, Codec.mapEquiv_length, pairCodec_length, Equiv.coe_fn_symm_mk]
  omega

/-- 1-round local verification predicate for `SpanSumCert` at a vertex with identifier `myId`,
local weight `myWeight`, own certificate `c`, and neighbor `(neighborId, neighborCert)` set
`nbrs`. -/
def checkSpanSum (myId myWeight : ℕ) (c : SpanSumCert) (nbrs : Finset (ℕ × SpanSumCert)) : Bool :=
  let agree := decide (∀ p ∈ nbrs, p.2.rootId = c.rootId ∧ p.2.totalSum = c.totalSum)
  let rootOrParent :=
    if c.dist = 0 then
      decide (c.rootId = myId ∧ c.parentId = myId ∧ c.subSum = c.totalSum)
    else
      decide (c.rootId ≠ myId ∧ ∃ p ∈ nbrs, p.1 = c.parentId ∧ p.2.dist + 1 = c.dist)
  let childSum :=
    ((nbrs.filter fun p ↦ 0 < p.2.dist ∧ p.2.parentId = myId).sum fun p ↦ p.2.subSum)
  agree && rootOrParent && decide (c.subSum = myWeight + childSum)

/-- **Soundness of `SpanSumCert`**: if `G` is finite and connected, `id : V → ℕ` is injective,
and every vertex passes `checkSpanSum`, then every vertex has `(cert v).totalSum = ∑ u, w u`. -/
theorem spanSumCert_sound {V : Type*} [Fintype V] [Nonempty V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hconn : G.Connected) {id : V → ℕ} (hid : Function.Injective id)
    (w : V → ℕ) (cert : V → SpanSumCert)
    (hacc : ∀ v : V,
      checkSpanSum (id v) (w v) (cert v)
        ((G.neighborFinset v).image fun u ↦ (id u, cert u)) = true) :
    ∀ v : V, (cert v).totalSum = ∑ u : V, w u := by
  classical
  have hunpack : ∀ v : V,
      (∀ u, G.Adj v u →
        (cert u).rootId = (cert v).rootId ∧ (cert u).totalSum = (cert v).totalSum) ∧
      (if (cert v).dist = 0 then
          (cert v).rootId = id v ∧ (cert v).parentId = id v ∧ (cert v).subSum = (cert v).totalSum
        else
          (cert v).rootId ≠ id v ∧
          ∃ u, G.Adj v u ∧ id u = (cert v).parentId ∧ (cert u).dist + 1 = (cert v).dist) ∧
      (cert v).subSum = w v +
        ∑ u ∈ (G.neighborFinset v).filter (fun u ↦ 0 < (cert u).dist ∧ (cert u).parentId = id v),
          (cert u).subSum := by
    intro v
    have hv := hacc v
    unfold checkSpanSum at hv
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hv
    obtain ⟨⟨hagree, hrop⟩, hsum⟩ := hv
    refine ⟨?_, ?_, ?_⟩
    · intro u huv
      have hmem : (id u, cert u) ∈ (G.neighborFinset v).image fun x ↦ (id x, cert x) :=
        Finset.mem_image_of_mem _ ((G.mem_neighborFinset v u).mpr huv)
      exact hagree _ hmem
    · split_ifs at hrop ⊢ with h0
      · exact of_decide_eq_true hrop
      · obtain ⟨hne, p, hp_mem, hpid, hdist⟩ := of_decide_eq_true hrop
        obtain ⟨u, hu_nbr, rfl⟩ := Finset.mem_image.mp hp_mem
        exact ⟨hne, u, (G.mem_neighborFinset v u).mp hu_nbr, hpid, hdist⟩
    · rw [hsum]
      congr 1
      have hfilt : ((G.neighborFinset v).image (fun x ↦ (id x, cert x))).filter
            (fun p ↦ 0 < p.2.dist ∧ p.2.parentId = id v) =
          ((G.neighborFinset v).filter
            (fun u ↦ 0 < (cert u).dist ∧ (cert u).parentId = id v)).image
            (fun x ↦ (id x, cert x)) := by
        ext ⟨i, c⟩
        simp only [Finset.mem_filter, Finset.mem_image]
        constructor
        · rintro ⟨⟨u, hu, hpair⟩, hok⟩
          cases hpair
          exact ⟨u, ⟨hu, hok⟩, rfl⟩
        · rintro ⟨u, ⟨hu, hok⟩, hpair⟩
          cases hpair
          exact ⟨⟨u, hu, rfl⟩, hok⟩
      rw [hfilt, Finset.sum_image]
      intro a _ b _ hab
      exact hid (congrArg Prod.fst hab)
  -- Global constancy of `rootId` and `totalSum` via `G.Connected`.
  have hconst : ∀ u v : V,
      (cert u).rootId = (cert v).rootId ∧ (cert u).totalSum = (cert v).totalSum := by
    intro u v
    obtain ⟨p⟩ := hconn u v
    induction p with
    | nil => exact ⟨rfl, rfl⟩
    | @cons a b c hab _ ih =>
      have h1 := (hunpack a).1 b hab
      exact ⟨h1.1.symm.trans ih.1, h1.2.symm.trans ih.2⟩
  -- Pick a vertex `v₀` minimizing `(cert v).dist`.
  obtain ⟨v₀, _, hv₀_min⟩ := Finset.exists_min_image Finset.univ (fun v ↦ (cert v).dist)
    Finset.univ_nonempty
  have hv₀_zero : (cert v₀).dist = 0 := by
    by_contra hne
    have hrop := (hunpack v₀).2.1
    rw [ite_eq_right hne] at hrop
    obtain ⟨_, p, _, _, hpdist⟩ := hrop
    have hle := hv₀_min p (Finset.mem_univ p)
    omega
  have hv₀_spec := (hunpack v₀).2.1
  rw [ite_eq_left hv₀_zero] at hv₀_spec
  -- `v₀` is the unique vertex with `dist = 0`.
  have hzero_iff : ∀ v : V, (cert v).dist = 0 ↔ v = v₀ := by
    intro v
    constructor
    · intro hz
      have hspec := (hunpack v).2.1
      rw [ite_eq_left hz] at hspec
      have heq : id v = id v₀ := by
        rw [← hspec.1, (hconst v v₀).1, hv₀_spec.1]
      exact hid heq
    · rintro rfl; exact hv₀_zero
  -- Every `u ≠ v₀` has a unique parent `p` with `G.Adj p u ∧ id p = (cert u).parentId`.
  have hpar_ex : ∀ u : V, u ≠ v₀ →
      ∃! p : V, G.Adj p u ∧ id p = (cert u).parentId := by
    intro u hu
    have hne : (cert u).dist ≠ 0 := fun h ↦ hu ((hzero_iff u).mp h)
    have hrop := (hunpack u).2.1
    rw [ite_eq_right hne] at hrop
    obtain ⟨_, p, hp_adj, hpid, _⟩ := hrop
    refine ⟨p, ⟨hp_adj.symm, hpid⟩, fun q hq ↦ hid (hq.2.trans hpid.symm)⟩
  -- Sum the local subSum equations over all `v : V` and double-count child subtrees.
  have hsum_all :
      (∑ v : V, (cert v).subSum) =
        (∑ v : V, w v) + ∑ u ∈ Finset.univ.erase v₀, (cert u).subSum := by
    have h1 : (∑ v : V, (cert v).subSum) =
        (∑ v : V, w v) +
        ∑ v : V, ∑ u ∈ (G.neighborFinset v).filter
          (fun u ↦ 0 < (cert u).dist ∧ (cert u).parentId = id v), (cert u).subSum := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun v _ ↦ (hunpack v).2.2
    rw [h1]; congr 1
    -- Express the double sum as a sum over `u ∈ Finset.univ.erase v₀`.
    have h2 :
        (∑ v : V, ∑ u ∈ (G.neighborFinset v).filter
          (fun u ↦ 0 < (cert u).dist ∧ (cert u).parentId = id v), (cert u).subSum) =
        ∑ v : V, ∑ u : V,
          if G.Adj v u ∧ 0 < (cert u).dist ∧ (cert u).parentId = id v then
            (cert u).subSum else 0 := by
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun _ _ ↦ rfl
      ext u; simp [G.mem_neighborFinset]
    rw [h2, Finset.sum_comm]
    have h3 : ∀ u : V,
        (∑ v : V, if G.Adj v u ∧ 0 < (cert u).dist ∧ (cert u).parentId = id v then
          (cert u).subSum else 0) =
        if u ≠ v₀ then (cert u).subSum else 0 := by
      intro u
      by_cases hu : u = v₀
      · subst hu
        rw [ite_eq_right (not_not.mpr rfl)]
        refine Finset.sum_eq_zero fun v _ ↦ ?_
        rw [ite_eq_right]; rintro ⟨_, hpos, _⟩; omega
      · rw [ite_eq_left hu]
        obtain ⟨p, hp, huniq⟩ := hpar_ex u hu
        have hpos : 0 < (cert u).dist := by
          have : (cert u).dist ≠ 0 := fun h ↦ hu ((hzero_iff u).mp h); omega
        rw [Finset.sum_eq_single p]
        · rw [ite_eq_left ⟨hp.1, hpos, hp.2.symm⟩]
        · intro q _ hqp
          rw [ite_eq_right]; rintro ⟨hq_adj, _, hqid⟩
          exact hqp (huniq q ⟨hq_adj, hqid.symm⟩)
        · intro hp_n; exact (hp_n (Finset.mem_univ p)).elim
    simp_rw [h3]
    rw [← Finset.sum_filter, show Finset.univ.filter (fun u : V ↦ u ≠ v₀) = Finset.univ.erase v₀
      by ext u; simp]
  have hsplit : (∑ v : V, (cert v).subSum) =
      (cert v₀).subSum + ∑ u ∈ Finset.univ.erase v₀, (cert u).subSum :=
    (Finset.add_sum_erase Finset.univ (fun v ↦ (cert v).subSum) (Finset.mem_univ v₀)).symm
  have hv₀_sum : (cert v₀).subSum = ∑ u : V, w u := by omega
  intro v
  rw [(hconst v v₀).2, ← hv₀_spec.2.2, hv₀_sum]

/-- **Completeness of `SpanSumCert`**: on any finite connected graph `G` with injective `id`,
there exists a `SpanSumCert` assignment passing `checkSpanSum` at every vertex, with `dist < |V|`,
`subSum ≤ totalSum = ∑ u, w u`, and `rootId, parentId ∈ Set.range id`. -/
theorem exists_spanSumCert {V : Type*} [Fintype V] [Nonempty V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hconn : G.Connected) {id : V → ℕ} (hid : Function.Injective id)
    (w : V → ℕ) :
    ∃ cert : V → SpanSumCert,
      (∀ v : V,
        checkSpanSum (id v) (w v) (cert v)
          ((G.neighborFinset v).image fun u ↦ (id u, cert u)) = true) ∧
      (∀ v : V,
        (cert v).rootId ∈ Set.range id ∧
        (cert v).parentId ∈ Set.range id ∧
        (cert v).dist < Fintype.card V ∧
        (cert v).subSum ≤ ∑ u : V, w u ∧
        (cert v).totalSum = ∑ u : V, w u) := by
  classical
  let v₀ : V := Classical.arbitrary V
  have hreach : ∀ v : V, ∃ k : ℕ, ∃ p : G.Walk v v₀, p.length = k := fun v ↦
    let p := (hconn v v₀).some; ⟨p.length, p, rfl⟩
  let dist : V → ℕ := fun v ↦ Nat.find (hreach v)
  have hdist_zero : dist v₀ = 0 :=
    Nat.eq_zero_of_le_zero (Nat.find_min' (hreach v₀) ⟨SimpleGraph.Walk.nil, rfl⟩)
  have hdist_lt : ∀ v : V, dist v < Fintype.card V := fun v ↦ by
    obtain ⟨p, _⟩ := Nat.find_spec (hreach v)
    let q := p.toPath
    have hle : dist v ≤ q.1.length := Nat.find_min' (hreach v) ⟨q.1, rfl⟩
    have hnd : q.1.support.Nodup := q.2.support_nodup
    have hcard : q.1.support.length ≤ Fintype.card V := hnd.length_le_card
    have hsup : q.1.support.length = q.1.length + 1 := q.1.length_support
    omega
  have hdist_eq_zero_iff : ∀ v : V, dist v = 0 ↔ v = v₀ := fun v ↦ by
    constructor
    · intro h0
      obtain ⟨p, hp⟩ := Nat.find_spec (hreach v)
      change p.length = dist v at hp
      rw [h0] at hp
      cases p with
      | nil => rfl
      | cons _ _ => simp at hp
    · rintro rfl; exact hdist_zero
  have hstep : ∀ v : V, v ≠ v₀ → ∃ u : V, G.Adj v u ∧ dist u + 1 = dist v := fun v hv ↦ by
    have hpos : 0 < dist v := by
      have : dist v ≠ 0 := fun h ↦ hv ((hdist_eq_zero_iff v).mp h); omega
    obtain ⟨p, hp⟩ := Nat.find_spec (hreach v)
    change p.length = dist v at hp
    cases p with
    | nil => simp at hp; omega
    | @cons _ u _ hadj q =>
      simp only [SimpleGraph.Walk.length_cons] at hp
      have hle : dist u ≤ q.length := Nat.find_min' (hreach u) ⟨q, rfl⟩
      have hge : dist v ≤ dist u + 1 := by
        obtain ⟨q', hq'⟩ := Nat.find_spec (hreach u)
        change q'.length = dist u at hq'
        exact Nat.find_min' (hreach v) ⟨SimpleGraph.Walk.cons hadj q', by simp [hq']⟩
      exact ⟨u, hadj, by omega⟩
  let parent : V → Option V := fun v ↦
    if hv : v = v₀ then none else some (hstep v hv).choose
  have hpar_spec : ∀ {v u : V}, parent v = some u → G.Adj v u ∧ dist u + 1 = dist v := by
    intro v u hp
    dsimp only [parent] at hp
    by_cases hv : v = v₀
    · simp [hv] at hp
    · simp only [dite_eq_right hv, Option.some.injEq] at hp
      rw [← hp]; exact (hstep v hv).choose_spec
  have hanc_dist_le : ∀ {a b : V}, IsForestAncestor parent a b → dist a ≤ dist b := by
    intro a b hab
    rw [isForestAncestor_iff] at hab
    induction hab with
    | refl => exact le_rfl
    | @tail c d _ hcd ih =>
      have := (hpar_spec hcd).2; omega
  have hanc_eq_of_dist : ∀ {a b : V}, IsForestAncestor parent a b → dist a = dist b → a = b := by
    intro a b hab hd
    rw [isForestAncestor_iff] at hab
    rcases Relation.ReflTransGen.cases_tail hab with rfl | ⟨c, hac, hcb⟩
    · rfl
    · have h1 := hanc_dist_le (isForestAncestor_iff.mpr hac)
      have h2 := (hpar_spec hcb).2
      omega
  have hanc_split : ∀ (v u : V),
      IsForestAncestor parent v u ↔
        u = v ∨ ∃ c : V, parent c = some v ∧ IsForestAncestor parent c u := by
    intro v u
    constructor
    · intro hvu
      rw [isForestAncestor_iff] at hvu
      rcases Relation.ReflTransGen.cases_head hvu with rfl | ⟨c, hvc, hcu⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨c, hvc, isForestAncestor_iff.mpr hcu⟩
    · rintro (rfl | ⟨c, hcv, hcu⟩)
      · exact isForestAncestor_refl parent u
      · exact (isForestAncestor_of_parent hcv).trans hcu
  have hanc_child_unique : ∀ {v c₁ c₂ u : V},
      parent c₁ = some v → parent c₂ = some v →
      IsForestAncestor parent c₁ u → IsForestAncestor parent c₂ u → c₁ = c₂ := by
    intro v c₁ c₂ u hp₁ hp₂ h₁ h₂
    have htot : ∀ {a b w : V}, IsForestAncestor parent a w → IsForestAncestor parent b w →
        IsForestAncestor parent a b ∨ IsForestAncestor parent b a := by
      intro a b w haw hbw
      rw [isForestAncestor_iff] at haw hbw
      induction haw with
      | refl => exact Or.inr (isForestAncestor_iff.mpr hbw)
      | @tail x y _ hxy ih =>
        rcases Relation.ReflTransGen.cases_tail hbw with rfl | ⟨z, hbz, hzy⟩
        · exact Or.inl (isForestAncestor_iff.mpr (Relation.ReflTransGen.tail ‹_› hxy))
        · have hxz : x = z := Option.some.inj (hxy.symm.trans hzy)
          subst hxz
          exact ih hbz
    have hd1 := (hpar_spec hp₁).2
    have hd2 := (hpar_spec hp₂).2
    rcases htot h₁ h₂ with h12 | h21
    · exact hanc_eq_of_dist h12 (by omega)
    · exact (hanc_eq_of_dist h21 (by omega)).symm
  have hanc_root : ∀ u : V, IsForestAncestor parent v₀ u := by
    suffices ∀ k : ℕ, ∀ u : V, dist u ≤ k → IsForestAncestor parent v₀ u from
      fun u ↦ this (dist u) u le_rfl
    intro k
    induction k with
    | zero =>
      intro u hu
      have : u = v₀ := (hdist_eq_zero_iff u).mp (Nat.eq_zero_of_le_zero hu)
      subst this; exact isForestAncestor_refl parent v₀
    | succ k ih =>
      intro u hu
      by_cases huv : u = v₀
      · subst huv; exact isForestAncestor_refl parent v₀
      · have hp : parent u = some (hstep u huv).choose := by simp [parent, huv]
        have hd := (hstep u huv).choose_spec.2
        exact (ih _ (by omega)).trans (isForestAncestor_of_parent hp)
  let totalSum : ℕ := ∑ u : V, w u
  let subSum : V → ℕ := fun v ↦ ∑ u ∈ Finset.univ.filter (fun u ↦ IsForestAncestor parent v u), w u
  let cert : V → SpanSumCert := fun v ↦
    ⟨id v₀, dist v, match parent v with | none => id v₀ | some p => id p, subSum v, totalSum⟩
  refine ⟨cert, fun v ↦ ?_, fun v ↦ ?_⟩
  · unfold checkSpanSum
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · intro p hp
      obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hp
      exact ⟨rfl, rfl⟩
    · dsimp only [cert]
      split_ifs with h0
      · have hv : v = v₀ := (hdist_eq_zero_iff v).mp h0
        subst hv
        have hsub0 : subSum v₀ = totalSum := by
          dsimp only [subSum, totalSum]
          congr 1; ext u; simp [hanc_root u]
        exact decide_eq_true ⟨rfl, by simp [parent], hsub0⟩
      · have hv : v ≠ v₀ := fun h ↦ h0 ((hdist_eq_zero_iff v).mpr h)
        refine decide_eq_true ⟨fun h ↦ hv (hid h).symm,
          (id (hstep v hv).choose, cert (hstep v hv).choose), ?_, ?_⟩
        · exact Finset.mem_image_of_mem _
            ((G.mem_neighborFinset v _).mpr (hstep v hv).choose_spec.1)
        · simp [parent, hv, cert, (hstep v hv).choose_spec.2]
    · -- Verify `subSum v = w v + childSum`.
      have hfilt_eq :
          (((G.neighborFinset v).image fun u ↦ (id u, cert u)).filter
            fun p ↦ 0 < p.2.dist ∧ p.2.parentId = id v) =
          (Finset.univ.filter fun c : V ↦ parent c = some v).image fun c ↦ (id c, cert c) := by
        ext ⟨i, c⟩
        simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and,
          G.mem_neighborFinset]
        constructor
        · rintro ⟨⟨u, huv, hpair⟩, hpos, hpid⟩
          cases hpair
          have hu : u ≠ v₀ := fun h ↦ by simp [cert, h, hdist_zero] at hpos
          have hp_eq : id (hstep u hu).choose = id v := by simpa [cert, parent, hu] using hpid
          have hchoose : (hstep u hu).choose = v := hid hp_eq
          exact ⟨u, by simp [parent, hu, hchoose], rfl⟩
        · rintro ⟨u, hpu, hpair⟩
          cases hpair
          have hsp := hpar_spec hpu
          have hu : u ≠ v₀ := fun h ↦ by simp [parent, h] at hpu
          refine ⟨⟨u, hsp.1.symm, rfl⟩, by simp [cert]; omega, by simp [cert, hpu]⟩
      rw [hfilt_eq, Finset.sum_image (fun a _ b _ h ↦ hid (congrArg Prod.fst h))]
      dsimp only [cert, subSum]
      have hpart : Finset.univ.filter (fun u ↦ IsForestAncestor parent v u) =
          insert v ((Finset.univ.filter fun c : V ↦ parent c = some v).biUnion
            fun c ↦ Finset.univ.filter fun u ↦ IsForestAncestor parent c u) := by
        ext u
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_biUnion]
        exact hanc_split v u
      have hv_not_mem : v ∉ (Finset.univ.filter fun c : V ↦ parent c = some v).biUnion
          (fun c ↦ Finset.univ.filter fun u ↦ IsForestAncestor parent c u) := by
        simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and, not_exists,
          not_and]
        intro c hcv hcv_anc
        have h1 := (hpar_spec hcv).2
        have h2 := hanc_dist_le hcv_anc
        omega
      have hdisj : Set.PairwiseDisjoint
          (↑(Finset.univ.filter fun c : V ↦ parent c = some v) : Set V)
          (fun c ↦ Finset.univ.filter fun u ↦ IsForestAncestor parent c u) := by
        intro c₁ hc₁ c₂ hc₂ hne
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hc₁ hc₂
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro u hu₁ hu₂
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu₁ hu₂
        exact hne (hanc_child_unique hc₁ hc₂ hu₁ hu₂)
      rw [hpart, Finset.sum_insert hv_not_mem, Finset.sum_biUnion hdisj]
  · refine ⟨⟨v₀, rfl⟩, ?_, hdist_lt v, ?_, rfl⟩
    · dsimp only [cert]
      cases parent v with
      | none => exact ⟨v₀, rfl⟩
      | some p => exact ⟨p, rfl⟩
    · exact Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)

end SpanSum

end Papers.arxiv_2607_13677
