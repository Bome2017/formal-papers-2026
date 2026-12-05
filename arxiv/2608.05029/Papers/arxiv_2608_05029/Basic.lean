module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaoyu Li, Andi Han, Dai Shi, Jiaojiao
   Jiang, Junbin Gao, "On Computational Hardness of Mistake-Bounded Language Generation: A
   Random-Oracle Query Separation", arXiv:2608.05029, https://arxiv.org/abs/2608.05029. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Foundations.Data.BitString
public import Cslib.Probability.PMF
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder
public import Mathlib.Data.ENat.Lattice
public import Mathlib.Probability.Independence.InfinitePi
public import Mathlib.Probability.ProductMeasure

import Mathlib.Data.PNat.Interval

/-!
# Foundations, Random-Oracle Space, and Worked Examples (`arXiv:2608.05029`)

This module formalizes the foundational objects of `arXiv:2608.05029`:

- Random-oracle domain `OracleQuery`, full oracle space `Oracle`, and product measure
  `oracleMeasure` (`def:object`, `app:oracle-space`).
- Self-delimiting binary encoding `encodeTaggedPoint` and total decoder `decodeTaggedPoint?`,
  inducing `pointOf`, `langOf`, `collectionAt`, and `collection` (`def:object`).
- Security-parameterized mistake-bounded language generation (`def:model`), burn-in identity
  (`ex:finite-burn-in`), and closure dimension (`def:closure-dimension`).
- The concrete `λ = 2` oracle window (`ex:oracle-window`) and worked transcript verification
  (`app:worked-generation`).
-/

public section

namespace Papers.arxiv_2608_05029

open MeasureTheory ProbabilityTheory Turing.MultiTapeTM

/-! ### Random oracle domain and product probability space -/

/-- A coordinate of the security-parameterized random oracle: a seed length `λ ≥ 1`, a seed
`b ∈ {0, 1}^λ`, and a positive index `i ≥ 1`. -/
@[ext]
structure OracleQuery where
  /-- Security parameter / seed length `λ ≥ 1`. -/
  len : ℕ+
  /-- Seed bit-string of length `len`. -/
  seed : Cslib.BitString len
  /-- Positive point index `i ≥ 1`. -/
  idx : ℕ+
deriving DecidableEq

/-- `OracleQuery` is countable since each fiber over `(len, idx)` is finite. -/
instance instCountableOracleQuery : Countable OracleQuery := by
  refine Function.Injective.countable (β := Σ p : ℕ+ × ℕ+, Cslib.BitString p.1)
    (f := fun q => ⟨(q.len, q.idx), q.seed⟩) ?_
  intro q₁ q₂ h
  rcases q₁ with ⟨l₁, s₁, i₁⟩
  rcases q₂ with ⟨l₂, s₂, i₂⟩
  cases h
  rfl

/-- A full random-oracle realization mapping every `(b, i)` to a uniform `|b|`-bit string. -/
abbrev Oracle : Type := (q : OracleQuery) → Cslib.BitString q.len

/-- Uniform probability measure on `n`-bit strings `Cslib.BitString n`. -/
@[expose] noncomputable def uniformBitStringMeasure (n : ℕ) : Measure (Cslib.BitString n) :=
  (Cslib.Probability.PMF.uniformOfFintype (Cslib.BitString n)).toMeasure

/-- `uniformBitStringMeasure n` is a probability measure. -/
instance instIsProbabilityMeasureUniformBitString (n : ℕ) :
    IsProbabilityMeasure (uniformBitStringMeasure n) := by
  unfold uniformBitStringMeasure
  infer_instance

/-- Every single `n`-bit string has uniform probability `2^{-n}` under
`uniformBitStringMeasure`. -/
theorem uniformBitStringMeasure_singleton (n : ℕ) (y : Cslib.BitString n) :
    uniformBitStringMeasure n {y} = (2 : ENNReal)⁻¹ ^ n := by
  rw [uniformBitStringMeasure, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton y)]
  rw [Cslib.Probability.PMF.uniformOfFintype_apply, Fintype.card_fun, Fintype.card_bool,
    Fintype.card_fin]
  simp only [Nat.cast_pow, Nat.cast_ofNat, ENNReal.inv_pow]

/-- Cardinality of `Cslib.BitString n` is `2 ^ n`. -/
theorem card_bitString (n : ℕ) : Fintype.card (Cslib.BitString n) = 2 ^ n := by
  rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]

/-- The product probability measure on `Oracle` from `def:object` and `app:oracle-space`. -/
@[expose] noncomputable def oracleMeasure : Measure Oracle :=
  Measure.infinitePi (fun q : OracleQuery => uniformBitStringMeasure q.len)

/-- `oracleMeasure` is a probability measure. -/
instance instIsProbabilityMeasureOracleMeasure : IsProbabilityMeasure oracleMeasure := by
  unfold oracleMeasure
  infer_instance

/-- Pushing `oracleMeasure` forward along evaluation at `q` gives the uniform measure on
`Cslib.BitString q.len`. -/
theorem oracleMeasure_map_eval (q : OracleQuery) :
    oracleMeasure.map (fun H : Oracle => H q) = uniformBitStringMeasure q.len := by
  classical
  ext s hs
  rw [Measure.map_apply (measurable_pi_apply q) hs]
  have hpi : (fun H : Oracle => H q) ⁻¹' s =
      Set.pi (({q} : Finset OracleQuery) : Set OracleQuery)
        (fun q' => if h : q' = q then h ▸ s else Set.univ) := by
    ext H
    simp
  rw [hpi, oracleMeasure, Measure.infinitePi_pi]
  · simp
  · intro q' hq'
    rw [Finset.mem_singleton] at hq'
    subst hq'
    simpa using hs

/-- Coordinate projections on `Oracle` are mutually independent under `oracleMeasure`. -/
theorem oracleMeasure_iIndepFun :
    iIndepFun (fun (q : OracleQuery) (H : Oracle) => H q) oracleMeasure := by
  rw [iIndepFun_iff_map_fun_eq_infinitePi_map (fun q => measurable_pi_apply q)]
  have hid : (fun (H : Oracle) (q : OracleQuery) => H q) = id := rfl
  rw [hid, Measure.map_id, oracleMeasure]
  congr 1
  funext q
  exact (oracleMeasure_map_eval q).symm

/-- Finite-cylinder identity (`app:oracle-space`): for distinct oracle inputs `Q`,
`P_H[∀ q ∈ Q, H q = y q] = ∏ q ∈ Q, 2^{-|q.len|}`. -/
theorem oracleMeasure_eval_finset (Q : Finset OracleQuery)
    (y : (q : OracleQuery) → Cslib.BitString q.len) :
    oracleMeasure { H : Oracle | ∀ q ∈ Q, H q = y q } =
      ∏ q ∈ Q, (2 : ENNReal)⁻¹ ^ (q.len : ℕ) := by
  have hset : { H : Oracle | ∀ q ∈ Q, H q = y q } =
      Set.pi (Q : Set OracleQuery) (fun q => {y q}) := by
    ext H
    simp
  rw [hset, oracleMeasure, Measure.infinitePi_pi]
  · refine Finset.prod_congr rfl ?_
    intro q _
    exact uniformBitStringMeasure_singleton q.len (y q)
  · intro q _
    exact measurableSet_singleton (y q)

/-- Product-cylinder measure identity under `oracleMeasure`. -/
theorem oracleMeasure_pi (s : Finset OracleQuery)
    (t : (q : OracleQuery) → Set (Cslib.BitString q.len))
    (ht : ∀ q ∈ s, MeasurableSet (t q)) :
    oracleMeasure (Set.pi (s : Set OracleQuery) t) =
      ∏ q ∈ s, uniformBitStringMeasure q.len (t q) :=
  Measure.infinitePi_pi _ ht

/-! ### Self-delimiting tagged points and random-function graph collection (`def:object`) -/

/-- A decoded tagged graph point `⟨λ, i, w⟩` with `λ ≥ 1`, `i ≥ 1`, and `w ∈ {0, 1}^λ`. -/
@[ext]
structure TaggedPoint where
  /-- Length tag `λ ≥ 1`. -/
  len : ℕ+
  /-- Positive index `i ≥ 1`. -/
  idx : ℕ+
  /-- Oracle value bit-string of length `len`. -/
  val : Cslib.BitString len
deriving DecidableEq

/-- Framed binary encoding of the triple `(len, idx, bits)`. -/
@[expose] def encPointFields : ℕ × ℕ × List Bool ↪ List Bool :=
  encPair encNat (encPair encNat encBits)

/-- Total polynomial-time decoder for `encPointFields`. -/
@[expose] def pointFieldsDecoder : Decoder encPointFields :=
  Decoder.pair Decoder.nat (Decoder.pair Decoder.nat Decoder.bits)

/-- Self-delimiting binary encoding of a `TaggedPoint` as a `List Bool`. -/
@[expose] def encodeTaggedPoint (p : TaggedPoint) : List Bool :=
  encPointFields (p.len.val, p.idx.val, List.ofFn p.val)

/-- Field-level expansion of `encodeTaggedPoint`. -/
theorem encodeTaggedPoint_eq_encPointFields (p : TaggedPoint) :
    encodeTaggedPoint p = encPointFields (p.len.val, p.idx.val, List.ofFn p.val) := rfl

/-- Decoded tuple of an encoded `TaggedPoint` recovers `(p.len, p.idx, List.ofFn p.val)`. -/
@[simp]
theorem pointFieldsDecoder_encodeTaggedPoint (p : TaggedPoint) :
    pointFieldsDecoder.decode (encodeTaggedPoint p) =
      (p.len.val, p.idx.val, List.ofFn p.val) :=
  pointFieldsDecoder.decode_enc _

/-- Every encoded `TaggedPoint` is nonempty. -/
theorem encodeTaggedPoint_ne_nil (p : TaggedPoint) : encodeTaggedPoint p ≠ [] := by
  intro hnil
  have hlen := congrArg List.length hnil
  simp [encodeTaggedPoint, encPointFields] at hlen

/-- `encodeTaggedPoint` is injective, eliminating any cross-length or cross-field collision. -/
theorem encodeTaggedPoint_injective : Function.Injective encodeTaggedPoint := by
  intro p₁ p₂ h
  have hfields := encPointFields.injective h
  have hlenNat : p₁.len.val = p₂.len.val := (Prod.mk.inj hfields).1
  have hlen : p₁.len = p₂.len := PNat.coe_injective hlenNat
  have hrest := (Prod.mk.inj hfields).2
  have hidxNat : p₁.idx.val = p₂.idx.val := (Prod.mk.inj hrest).1
  have hidx : p₁.idx = p₂.idx := PNat.coe_injective hidxNat
  have hbits : List.ofFn p₁.val = List.ofFn p₂.val := (Prod.mk.inj hrest).2
  rcases p₁ with ⟨l₁, i₁, v₁⟩
  rcases p₂ with ⟨l₂, i₂, v₂⟩
  dsimp only at hlen hidx hbits
  subst hlen
  subst hidx
  have hv : v₁ = v₂ := by
    ext k
    have hget := congrArg (fun l : List Bool => l[k.val]?) hbits
    simpa [List.getElem?_ofFn, k.isLt] using hget
  subst hv
  rfl

/-- Embedding of `TaggedPoint` into `List Bool`. -/
def encodeTaggedPointEmb : TaggedPoint ↪ List Bool :=
  ⟨encodeTaggedPoint, encodeTaggedPoint_injective⟩

/-- Helper parsing decoded triple `(l, i, bits)` against candidate string `x`. -/
@[expose] def decodeTaggedPointAux (x : List Bool) : ℕ × ℕ × List Bool → Option TaggedPoint
  | (l, i, bits) =>
    if h1 : 0 < l then
      if h2 : 0 < i then
        if h3 : bits.length = l then
          if encPointFields (l, i, bits) = x then
            some ⟨⟨l, h1⟩, ⟨i, h2⟩, fun k => bits[k.val]'(by rw [h3]; exact k.isLt)⟩
          else none
        else none
      else none
    else none

/-- Total computable parser for well-formed tagged points in `List Bool`. -/
@[expose] def decodeTaggedPoint? (x : List Bool) : Option TaggedPoint :=
  decodeTaggedPointAux x (pointFieldsDecoder.decode x)

/-- Decoding an encoded `TaggedPoint` recovers it identically. -/
@[simp]
theorem decodeTaggedPoint?_encode (p : TaggedPoint) :
    decodeTaggedPoint? (encodeTaggedPoint p) = some p := by
  unfold decodeTaggedPoint? encodeTaggedPoint
  rw [pointFieldsDecoder.decode_enc]
  simp only [decodeTaggedPointAux, p.len.pos, p.idx.pos, List.length_ofFn, ↓reduceDIte,
    ↓reduceIte]
  congr 1
  congr 1
  funext k
  simp only [PNat.mk_coe, List.getElem_ofFn]
  exact congrArg p.val (Fin.ext rfl)

/-- `decodeTaggedPoint? x = some p` if and only if `encodeTaggedPoint p = x`. -/
theorem decodeTaggedPoint?_eq_some_iff (x : List Bool) (p : TaggedPoint) :
    decodeTaggedPoint? x = some p ↔ encodeTaggedPoint p = x := by
  constructor
  · intro h
    unfold decodeTaggedPoint? decodeTaggedPointAux at h
    rcases hdec : pointFieldsDecoder.decode x with ⟨l, i, bits⟩
    rw [hdec] at h
    dsimp only at h
    split_ifs at h with h1 h2 h3 henc
    cases h
    have hbits : (List.ofFn fun k : Fin l => bits[k.val]'(by rw [h3]; exact k.isLt)) = bits :=
      List.ext_getElem (by simp [h3]) (fun m hm₁ hm₂ => by simp)
    simpa [encodeTaggedPoint, hbits] using henc
  · rintro rfl
    exact decodeTaggedPoint?_encode p

/-- Decoded point of a well-formed string is `none` iff no `TaggedPoint` encodes to `x`. -/
theorem decodeTaggedPoint?_eq_none_iff (x : List Bool) :
    decodeTaggedPoint? x = none ↔ ∀ p : TaggedPoint, encodeTaggedPoint p ≠ x := by
  cases h : decodeTaggedPoint? x with
  | none =>
    simp only [true_iff]
    intro p hp
    rw [(decodeTaggedPoint?_eq_some_iff x p).mpr hp] at h
    cases h
  | some p =>
    simp only [reduceCtorEq, false_iff, not_forall, not_not]
    exact ⟨p, (decodeTaggedPoint?_eq_some_iff x p).mp h⟩

/-- Universe `𝒳_λ` of well-formed tag-`λ` tuples (`def:object`). -/
@[expose] def universeAt (len : ℕ+) : Set (List Bool) :=
  { x : List Bool | ∃ p : TaggedPoint, p.len = len ∧ encodeTaggedPoint p = x }

/-- Different length tags induce disjoint universes `𝒳_λ`. -/
theorem universeAt_disjoint {len₁ len₂ : ℕ+} (hne : len₁ ≠ len₂) :
    Disjoint (universeAt len₁) (universeAt len₂) := by
  rw [Set.disjoint_left]
  rintro x ⟨p₁, hp₁, rfl⟩ ⟨p₂, hp₂, hx⟩
  have heq := encodeTaggedPoint_injective hx
  rw [← hp₁, ← hp₂, heq] at hne
  exact hne rfl

/-- The tagged graph element `E_H(b, i) = ⟨λ, i, H(b, i)⟩` (`def:object`). -/
@[expose] def pointOf (H : Oracle) (len : ℕ+) (b : Cslib.BitString len) (i : ℕ+) : List Bool :=
  encodeTaggedPoint ⟨len, i, H ⟨len, b, i⟩⟩

/-- Equality between `pointOf` and `encodeTaggedPoint`. -/
theorem pointOf_eq_encodeTaggedPoint (H : Oracle) (len : ℕ+) (b : Cslib.BitString len)
    (i : ℕ+) : pointOf H len b i = encodeTaggedPoint ⟨len, i, H ⟨len, b, i⟩⟩ := rfl

/-- Field-level expansion of `pointOf`. -/
theorem pointOf_eq_encPointFields (H : Oracle) (len : ℕ+) (b : Cslib.BitString len)
    (i : ℕ+) :
    pointOf H len b i = encPointFields (len.val, i.val, List.ofFn (H ⟨len, b, i⟩)) := rfl

/-- Every point `pointOf H len b i` is nonempty. -/
theorem pointOf_ne_nil (H : Oracle) (len : ℕ+) (b : Cslib.BitString len) (i : ℕ+) :
    pointOf H len b i ≠ [] :=
  encodeTaggedPoint_ne_nil _

/-- `pointOf H len b i` always lies in `universeAt len`. -/
theorem pointOf_mem_universeAt (H : Oracle) (len : ℕ+) (b : Cslib.BitString len) (i : ℕ+) :
    pointOf H len b i ∈ universeAt len :=
  ⟨⟨len, i, H ⟨len, b, i⟩⟩, rfl, rfl⟩

/-- `pointOf H len b` is injective in the index `i`. -/
theorem pointOf_injective (H : Oracle) (len : ℕ+) (b : Cslib.BitString len) :
    Function.Injective (pointOf H len b) := by
  intro i₁ i₂ h
  have hp := encodeTaggedPoint_injective h
  exact (TaggedPoint.mk.inj hp).2.1

/-- The language `L_b = { E(b, i) : i ∈ ℕ+ }` associated with seed `b ∈ {0, 1}^λ`
(`def:object`). -/
@[expose] def langOf (H : Oracle) (len : ℕ+) (b : Cslib.BitString len) : Set (List Bool) :=
  Set.range (pointOf H len b)

/-- Characterization of membership in `langOf H len b`. -/
theorem mem_langOf_iff (H : Oracle) (len : ℕ+) (b : Cslib.BitString len) (x : List Bool) :
    x ∈ langOf H len b ↔ ∃ i : ℕ+, pointOf H len b i = x :=
  Iff.rfl

/-- Every element of `langOf H len b` belongs to `universeAt len`. -/
theorem langOf_subset_universeAt (H : Oracle) (len : ℕ+) (b : Cslib.BitString len) :
    langOf H len b ⊆ universeAt len := by
  rintro x ⟨i, rfl⟩
  exact pointOf_mem_universeAt H len b i

/-- Every language `L_b` is infinite (`def:object`, `(S1)`). -/
theorem langOf_infinite (H : Oracle) (len : ℕ+) (b : Cslib.BitString len) :
    (langOf H len b).Infinite :=
  Set.infinite_range_of_injective (pointOf_injective H len b)

/-- Languages at distinct lengths `λ₁ ≠ λ₂` are disjoint. -/
theorem langOf_disjoint_len (H : Oracle) {len₁ len₂ : ℕ+} (hne : len₁ ≠ len₂)
    (b₁ : Cslib.BitString len₁) (b₂ : Cslib.BitString len₂) :
    Disjoint (langOf H len₁ b₁) (langOf H len₂ b₂) :=
  (universeAt_disjoint hne).mono
    (langOf_subset_universeAt H len₁ b₁)
    (langOf_subset_universeAt H len₂ b₂)

/-- The length-`λ` collection `ℒ_λ = { L_b : b ∈ {0, 1}^λ }` (`def:object`). -/
@[expose] def collectionAt (H : Oracle) (len : ℕ+) : Set (Set (List Bool)) :=
  Set.range (langOf H len)

/-- The full collection `𝒞* = ⋃_{λ ≥ 1} ℒ_λ` (`def:object`). -/
@[expose] def collection (H : Oracle) : Set (Set (List Bool)) :=
  ⋃ len : ℕ+, collectionAt H len

/-- Membership characterization for `collection H`. -/
theorem mem_collection_iff {H : Oracle} {L : Set (List Bool)} :
    L ∈ collection H ↔ ∃ (len : ℕ+) (b : Cslib.BitString len), L = langOf H len b := by
  simp only [collection, collectionAt, Set.mem_iUnion, Set.mem_range]
  exact ⟨fun ⟨len, b, h⟩ => ⟨len, b, h.symm⟩, fun ⟨len, b, h⟩ => ⟨len, b, h.symm⟩⟩

/-- Canonical ascending enumeration `σ_b = (E(b, 1), E(b, 2), ...)` of `L_b` (`lem:hard`). -/
@[expose] def canonicalEnum (H : Oracle) (len : ℕ+) (b : Cslib.BitString len) :
    ℕ+ → List Bool :=
  pointOf H len b

/-- Evaluation of `canonicalEnum`. -/
@[simp]
theorem canonicalEnum_apply (H : Oracle) (len : ℕ+) (b : Cslib.BitString len) (i : ℕ+) :
    canonicalEnum H len b i = pointOf H len b i := rfl

/-- Equality of functions between `canonicalEnum H len b` and `pointOf H len b`. -/
theorem canonicalEnum_eq_pointOf (H : Oracle) (len : ℕ+) (b : Cslib.BitString len) :
    canonicalEnum H len b = pointOf H len b := rfl

/-! ### Generation game, mistake score, and burn-in identity (`def:model`, `ex:finite-burn-in`) -/

/-- A sequence `σ : ℕ+ → List Bool` is a complete, distinct enumeration of `L` if it is an
injective surjection onto `L` (`def:model`). -/
@[expose] def CompleteDistinctEnum (L : Set (List Bool)) (σ : ℕ+ → List Bool) : Prop :=
  Function.Injective σ ∧ Set.range σ = L

/-- The canonical ascending enumeration `canonicalEnum H len b` is a complete distinct
enumeration of `langOf H len b`. -/
theorem canonicalEnum_completeDistinct (H : Oracle) (len : ℕ+) (b : Cslib.BitString len) :
    CompleteDistinctEnum (langOf H len b) (canonicalEnum H len b) :=
  ⟨pointOf_injective H len b, rfl⟩

/-- The finite history `[x₁, ..., x_t]` revealed before round `t` (`[]` at `t = 0`). -/
@[expose] def history (σ : ℕ+ → List Bool) (t : ℕ) : List (List Bool) :=
  (List.range t).map (fun k => σ ⟨k + 1, Nat.succ_pos k⟩)

/-- At `t = 0`, the history is empty. -/
@[simp]
theorem history_zero (σ : ℕ+ → List Bool) : history σ 0 = [] := rfl

/-- Length of `history σ t` is `t`. -/
@[simp]
theorem length_history (σ : ℕ+ → List Bool) (t : ℕ) : (history σ t).length = t := by
  simp [history]

/-- Membership characterization for `history σ t`. -/
@[simp]
theorem mem_history_iff {σ : ℕ+ → List Bool} {t : ℕ} {x : List Bool} :
    x ∈ history σ t ↔ ∃ k : ℕ, k < t ∧ σ ⟨k + 1, Nat.succ_pos k⟩ = x := by
  simp [history]

/-- Indexing into `history σ t`. -/
@[simp]
theorem getElem_history (σ : ℕ+ → List Bool) (t k : ℕ) (hk : k < t) :
    (history σ t)[k]'(by rw [length_history]; exact hk) = σ ⟨k + 1, Nat.succ_pos k⟩ := by
  simp [history]

/-- Optional indexing into `history σ t`. -/
@[simp]
theorem getElem?_history (σ : ℕ+ → List Bool) (t k : ℕ) :
    (history σ t)[k]? = if k < t then some (σ ⟨k + 1, Nat.succ_pos k⟩) else none := by
  by_cases h : k < t <;> simp [history, h]

/-- Predicate characterizing a valid history prefix at length `λ` (`def:model`, `def:eff`):
all entries are distinct well-formed tag-`λ` strings in `universeAt len`. -/
@[expose] def IsValidHistory (len : ℕ+) (hist : List (List Bool)) : Prop :=
  hist.Nodup ∧ ∀ x ∈ hist, x ∈ universeAt len

/-- Every prefix `history σ t` of a complete distinct enumeration of `langOf H len b` is a valid
history at length `λ`. -/
theorem isValidHistory_of_enum {H : Oracle} {len : ℕ+} {b : Cslib.BitString len}
    {σ : ℕ+ → List Bool} (hσ : CompleteDistinctEnum (langOf H len b) σ) (t : ℕ) :
    IsValidHistory len (history σ t) := by
  refine ⟨?_, ?_⟩
  · unfold history
    refine List.Nodup.map ?_ List.nodup_range
    intro a₁ a₂ heq
    have hinj := congrArg PNat.val (hσ.1 heq)
    dsimp only [PNat.mk_coe] at hinj
    omega
  · intro x hx
    unfold history at hx
    rw [List.mem_map] at hx
    rcases hx with ⟨k, _, rfl⟩
    apply langOf_subset_universeAt H len b
    rw [← hσ.2]
    exact Set.mem_range_self _

/-- The revealed set `{x₁, ..., x_t}` at round `t` (`∅` when `t = 0`) (`def:model`). -/
@[expose] def revealedSet (σ : ℕ+ → List Bool) (t : ℕ) : Set (List Bool) :=
  { x : List Bool | ∃ k : ℕ+, (k : ℕ) ≤ t ∧ σ k = x }

/-- At round `t = 0`, the revealed set is empty. -/
@[simp]
theorem revealedSet_zero (σ : ℕ+ → List Bool) : revealedSet σ 0 = ∅ := by
  ext x
  simp only [revealedSet, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists,
    not_and]
  intro k hk
  exact absurd hk (Nat.not_le_of_lt k.pos)

/-- An element belongs to `history σ t` if and only if it belongs to `revealedSet σ t`. -/
theorem mem_history_iff_mem_revealedSet (σ : ℕ+ → List Bool) (t : ℕ) (x : List Bool) :
    x ∈ history σ t ↔ x ∈ revealedSet σ t := by
  unfold history revealedSet
  rw [List.mem_map]
  constructor
  · rintro ⟨k, hk, rfl⟩
    rw [List.mem_range] at hk
    exact ⟨⟨k + 1, Nat.succ_pos k⟩, hk, rfl⟩
  · rintro ⟨⟨k, hkpos⟩, hk, rfl⟩
    have hk1 : 1 ≤ k := hkpos
    dsimp only [PNat.mk_coe] at hk
    refine ⟨k - 1, List.mem_range.mpr (by omega), ?_⟩
    have hpn : (⟨k - 1 + 1, Nat.succ_pos (k - 1)⟩ : ℕ+) = ⟨k, hkpos⟩ := by
      apply PNat.eq
      dsimp only [PNat.mk_coe]
      omega
    rw [hpn]

/-- A single-round mistake indicator: `1` iff `a ∉ L \ revealedSet σ t` (`def:model`). -/
@[expose] noncomputable def mistakeIndicator (L : Set (List Bool)) (σ : ℕ+ → List Bool)
    (t : ℕ) (a : List Bool) : ℕ :=
  by classical exact if a ∈ L \ revealedSet σ t then 0 else 1

/-- When `a` is valid and unrevealed, `mistakeIndicator` is `0`. -/
@[simp]
theorem mistakeIndicator_of_mem {L : Set (List Bool)} {σ : ℕ+ → List Bool} {t : ℕ}
    {a : List Bool} (h : a ∈ L \ revealedSet σ t) : mistakeIndicator L σ t a = 0 := by
  classical
  simp [mistakeIndicator, h]

/-- When `a` is invalid or already revealed, `mistakeIndicator` is `1`. -/
@[simp]
theorem mistakeIndicator_of_notMem {L : Set (List Bool)} {σ : ℕ+ → List Bool} {t : ℕ}
    {a : List Bool} (h : a ∉ L \ revealedSet σ t) : mistakeIndicator L σ t a = 1 := by
  classical
  simp [mistakeIndicator, h]

/-- Characterization of a zero-mistake round (`mistakeIndicator = 0`). -/
@[simp]
theorem mistakeIndicator_eq_zero_iff {L : Set (List Bool)} {σ : ℕ+ → List Bool} {t : ℕ}
    {a : List Bool} : mistakeIndicator L σ t a = 0 ↔ a ∈ L \ revealedSet σ t := by
  classical
  unfold mistakeIndicator
  split_ifs with h <;> simp [h]

/-- Finite-horizon mistake count `mist_{<W}` over rounds `0 ≤ t < W` (`def:model`). -/
@[expose] noncomputable def mistakesLT (L : Set (List Bool)) (σ : ℕ+ → List Bool)
    (outputs : ℕ → List Bool) (W : ℕ) : ℕ :=
  ∑ t ∈ Finset.range W, mistakeIndicator L σ t (outputs t)

/-- Finite-sum formula for `mistakesLT`. -/
theorem mistakesLT_eq_sum (L : Set (List Bool)) (σ : ℕ+ → List Bool)
    (outputs : ℕ → List Bool) (W : ℕ) :
    mistakesLT L σ outputs W = ∑ t ∈ Finset.range W, mistakeIndicator L σ t (outputs t) := rfl

/-- Total cumulative mistake count `mist` over all `t ≥ 0` in `ℕ∞` (`def:model`). -/
@[expose] noncomputable def mistakesTotal (L : Set (List Bool)) (σ : ℕ+ → List Bool)
    (outputs : ℕ → List Bool) : ℕ∞ :=
  ⨆ W : ℕ, (mistakesLT L σ outputs W : ℕ∞)

/-- `mistakesLT` is at most the horizon `W`. -/
theorem mistakesLT_le (L : Set (List Bool)) (σ : ℕ+ → List Bool)
    (outputs : ℕ → List Bool) (W : ℕ) : mistakesLT L σ outputs W ≤ W := by
  unfold mistakesLT mistakeIndicator
  classical
  calc ∑ t ∈ Finset.range W, (if outputs t ∈ L \ revealedSet σ t then 0 else 1)
      ≤ ∑ _t ∈ Finset.range W, 1 := by
        refine Finset.sum_le_sum ?_
        intro t _
        split_ifs <;> omega
    _ = W := by simp

/-- For every horizon `W`, `mistakesLT ≤ mistakesTotal`. -/
theorem mistakesLT_le_mistakesTotal (L : Set (List Bool)) (σ : ℕ+ → List Bool)
    (outputs : ℕ → List Bool) (W : ℕ) :
    (mistakesLT L σ outputs W : ℕ∞) ≤ mistakesTotal L σ outputs :=
  le_iSup (fun n => (mistakesLT L σ outputs n : ℕ∞)) W

/-- Finite burn-in (`ex:finite-burn-in`): if a run makes mistakes for `0 ≤ t < K` and no mistakes
for `t ≥ K`, then `mist_{<W} = min K W`. -/
theorem finite_burn_in_mistakesLT {L : Set (List Bool)} {σ : ℕ+ → List Bool}
    {outputs : ℕ → List Bool} {K : ℕ}
    (hburn : ∀ t : ℕ, mistakeIndicator L σ t (outputs t) = if t < K then 1 else 0)
    (W : ℕ) :
    mistakesLT L σ outputs W = min K W := by
  unfold mistakesLT
  have hsum : (∑ t ∈ Finset.range W, mistakeIndicator L σ t (outputs t)) =
      ∑ t ∈ Finset.range W, if t < K then 1 else 0 :=
    Finset.sum_congr rfl (fun t _ => hburn t)
  rw [hsum, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul,
    mul_one]
  have hfilter : (Finset.range W).filter (fun t => t < K) = Finset.range (min K W) := by
    ext t
    simp only [Finset.mem_filter, Finset.mem_range, lt_min_iff]
    exact and_comm
  rw [hfilter, Finset.card_range]

/-- Finite burn-in total mistakes (`ex:finite-burn-in`): `mist = K`. -/
theorem finite_burn_in_mistakesTotal {L : Set (List Bool)} {σ : ℕ+ → List Bool}
    {outputs : ℕ → List Bool} {K : ℕ}
    (hburn : ∀ t : ℕ, mistakeIndicator L σ t (outputs t) = if t < K then 1 else 0) :
    mistakesTotal L σ outputs = K := by
  unfold mistakesTotal
  refine le_antisymm ?_ ?_
  · refine iSup_le ?_
    intro W
    rw [finite_burn_in_mistakesLT hburn W]
    exact_mod_cast min_le_left K W
  · calc (K : ℕ∞) = ((min K K : ℕ) : ℕ∞) := by simp
      _ = (mistakesLT L σ outputs K : ℕ∞) := by rw [finite_burn_in_mistakesLT hburn K]
      _ ≤ ⨆ W : ℕ, (mistakesLT L σ outputs W : ℕ∞) :=
        le_iSup (fun W => (mistakesLT L σ outputs W : ℕ∞)) K

/-! ### Closure dimension (`def:closure-dimension`) -/

/-- Version space `𝒱(F) = { L ∈ ℋ : F ⊆ L }` (`def:closure-dimension`). -/
@[expose] def versionSpace {α : Type*} (ℋ : Set (Set α)) (F : Finset α) : Set (Set α) :=
  { L ∈ ℋ | (F : Set α) ⊆ L }

/-- Closure `cl(F)` (`some (⋂ L ∈ 𝒱(F), L)` when `𝒱(F)` is nonempty, else `none`)
(`def:closure-dimension`). -/
@[expose] noncomputable def closure {α : Type*} (ℋ : Set (Set α)) (F : Finset α) :
    Option (Set α) := by
  classical
  exact if (versionSpace ℋ F).Nonempty then some (⋂ L ∈ versionSpace ℋ F, L) else none

/-- Characterization of a nonempty closure `closure ℋ F = some C`. -/
theorem closure_eq_some_iff {α : Type*} {ℋ : Set (Set α)} {F : Finset α} {C : Set α} :
    closure ℋ F = some C ↔
      (versionSpace ℋ F).Nonempty ∧ C = ⋂ L ∈ versionSpace ℋ F, L := by
  classical
  unfold closure
  split_ifs with h
  · simp [h, eq_comm]
  · simp [h]

/-- Whether some `d` distinct elements have a finite, nonempty closure (`def:closure-dimension`). -/
@[expose] def HasFiniteNonemptyClosure {α : Type*} (ℋ : Set (Set α)) (d : ℕ) : Prop :=
  ∃ F : Finset α, F.card = d ∧ ∃ C : Set α, closure ℋ F = some C ∧ C.Finite ∧ C.Nonempty

/-- Closure dimension `Cdim(ℋ)` in `ℕ∞`: the supremum of `d ≥ 1` admitting a finite, nonempty
closure (`0` if no such `d ≥ 1` exists, `⊤` if unbounded) (`def:closure-dimension`). -/
@[expose] noncomputable def closureDim {α : Type*} (ℋ : Set (Set α)) : ℕ∞ :=
  sSup { (d : ℕ∞) | ∃ n : ℕ, 1 ≤ n ∧ d = n ∧ HasFiniteNonemptyClosure ℋ n }

/-- If no nonempty finite example set has a finite nonempty closure, then `Cdim(ℋ) = 0`. -/
theorem closureDim_eq_zero_of_forall_not {α : Type*} (ℋ : Set (Set α))
    (h : ∀ F : Finset α, F.Nonempty → ∀ C : Set α, closure ℋ F = some C → C.Infinite) :
    closureDim ℋ = 0 := by
  unfold closureDim
  have hempty : { d : ℕ∞ | ∃ n : ℕ, 1 ≤ n ∧ d = n ∧ HasFiniteNonemptyClosure ℋ n } = ∅ := by
    ext d
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
    rintro n hn rfl ⟨F, hcard, C, hcl, hfin, _⟩
    have hFne : F.Nonempty := Finset.card_pos.mp (hcard.symm ▸ hn)
    exact (h F hFne C hcl) hfin
  rw [hempty, sSup_empty]
  rfl

/-! ### Worked `λ = 2` oracle window and zero-mistake transcript (`ex:oracle-window`,
`app:worked-generation`) -/

/-- Helper constructing a `2`-bit string from two explicit bits. -/
@[expose] def bits2 (b₀ b₁ : Bool) : Cslib.BitString 2 :=
  fun i => if i.val = 0 then b₀ else b₁

/-- Explicit `(i, b₀, b₁)` table for the `λ = 2` oracle window (`ex:oracle-window`). -/
@[expose] def windowRow2 (jStar : ℕ+) (yStar : Cslib.BitString 2)
    (b₀ b₁ : Bool) (i : ℕ) : Bool × Bool :=
  match i with
  | 1 => if (!b₀) then (true, false)
        else if !b₁ then (false, false)
        else (true, true)
  | 2 => if (!b₀) then (false, true)
        else if !b₁ then (true, false)
        else (false, false)
  | 3 => (true, true)
  | 4 => if (!b₀ && !b₁) then (false, false)
        else if (b₀ && !b₁) then (false, true)
        else (true, false)
  | _ => if i = jStar.val then (yStar 0, yStar 1)
        else if (!b₀ && !b₁) then (false, false)
        else (true, true)

/-- Explicit partial window from `ex:oracle-window` extended consistently to a full `Oracle`,
leaving indices `i ≥ 5` parameterized by an agreement witness `jStar ≥ 5`. -/
@[expose] def workedWindowOracle (jStar : ℕ+) (yStar : Cslib.BitString 2) :
    Oracle := fun q k =>
  if h : 1 < (q.len : ℕ) then
    let b₀ := q.seed ⟨0, by omega⟩
    let b₁ := q.seed ⟨1, h⟩
    let p := windowRow2 jStar yStar b₀ b₁ q.idx.val
    if k.val = 0 then p.1 else p.2
  else false

/-- At index `3` of `ex:oracle-window`, all four length-`2` seeds produce value `11`. -/
theorem workedWindow_index3_universal (jStar : ℕ+) (yStar : Cslib.BitString 2)
    (b : Cslib.BitString 2) :
    encodeTaggedPoint ⟨2, 3, bits2 true true⟩ ∈ langOf (workedWindowOracle jStar yStar) 2 b := by
  refine ⟨3, ?_⟩
  apply congrArg encodeTaggedPoint
  congr 1

/-- On observation `F = {⟨2, 1, 10⟩}` in `ex:oracle-window`, seeds `00` and `01` agree at `i = 2`
with value `01`, placing `⟨2, 2, 01⟩` in both `L_{00}` and `L_{01}` while excluding `L_{10}` and
`L_{11}`. -/
theorem workedWindow_example_points (jStar : ℕ+) (hjStar : 5 ≤ jStar.val)
    (yStar : Cslib.BitString 2) :
    let H := workedWindowOracle jStar yStar
    let s00 := bits2 false false
    let s01 := bits2 false true
    let s10 := bits2 true false
    let s11 := bits2 true true
    let e1 := encodeTaggedPoint ⟨2, 1, bits2 true false⟩
    let e2 := encodeTaggedPoint ⟨2, 2, bits2 false true⟩
    let e3 := encodeTaggedPoint ⟨2, 3, bits2 true true⟩
    let e4 := encodeTaggedPoint ⟨2, 4, bits2 false false⟩
    e1 ∈ langOf H 2 s00 ∧ e1 ∈ langOf H 2 s01 ∧ e1 ∉ langOf H 2 s10 ∧ e1 ∉ langOf H 2 s11 ∧
    e2 ∈ langOf H 2 s00 ∧ e2 ∈ langOf H 2 s01 ∧
    e3 ∈ langOf H 2 s00 ∧ e3 ∈ langOf H 2 s01 ∧ e3 ∈ langOf H 2 s10 ∧ e3 ∈ langOf H 2 s11 ∧
    e4 ∈ langOf H 2 s00 ∧ e4 ∉ langOf H 2 s01 ∧
    pointOf H 2 s00 jStar = encodeTaggedPoint ⟨2, jStar, yStar⟩ ∧
    pointOf H 2 s01 jStar = encodeTaggedPoint ⟨2, jStar, yStar⟩ := by
  dsimp only
  refine ⟨⟨1, ?_⟩, ⟨1, ?_⟩, ?_, ?_, ⟨2, ?_⟩, ⟨2, ?_⟩,
    workedWindow_index3_universal jStar yStar (bits2 false false),
    workedWindow_index3_universal jStar yStar (bits2 false true),
    workedWindow_index3_universal jStar yStar (bits2 true false),
    workedWindow_index3_universal jStar yStar (bits2 true true),
    ⟨4, ?_⟩, ?_, ?_, ?_⟩
  · apply congrArg encodeTaggedPoint; congr 1
  · apply congrArg encodeTaggedPoint; congr 1
  · rintro ⟨i, hi⟩
    have hp := encodeTaggedPoint_injective hi
    have hidx : i = 1 := (TaggedPoint.mk.inj hp).2.1
    subst hidx
    have hval := congrArg (fun p : TaggedPoint => p.val 0) hp
    simp [workedWindowOracle, windowRow2, bits2] at hval
  · rintro ⟨i, hi⟩
    have hp := encodeTaggedPoint_injective hi
    have hidx : i = 1 := (TaggedPoint.mk.inj hp).2.1
    subst hidx
    have hval := congrArg (fun p : TaggedPoint => p.val 1) hp
    simp [workedWindowOracle, windowRow2, bits2] at hval
  · apply congrArg encodeTaggedPoint; congr 1
  · apply congrArg encodeTaggedPoint; congr 1
  · apply congrArg encodeTaggedPoint; congr 1
  · rintro ⟨i, hi⟩
    have hp := encodeTaggedPoint_injective hi
    have hidx : i = 4 := (TaggedPoint.mk.inj hp).2.1
    subst hidx
    have hval := congrArg (fun p : TaggedPoint => p.val 0) hp
    simp [workedWindowOracle, windowRow2, bits2] at hval
  · apply congrArg encodeTaggedPoint; congr 1; funext k
    have hj : ∃ n, jStar.val = n + 5 := ⟨jStar.val - 5, by omega⟩
    rcases hj with ⟨n, hn⟩
    fin_cases k <;> simp [workedWindowOracle, windowRow2, hn]
  · apply congrArg encodeTaggedPoint; congr 1; funext k
    have hj : ∃ n, jStar.val = n + 5 := ⟨jStar.val - 5, by omega⟩
    rcases hj with ⟨n, hn⟩
    fin_cases k <;> simp [workedWindowOracle, windowRow2, hn]

end Papers.arxiv_2608_05029
