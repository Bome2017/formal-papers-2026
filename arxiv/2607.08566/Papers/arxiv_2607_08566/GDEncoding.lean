module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Estéban Gabory, "Algorithms and Indexing
   Lower Bounds for Variable String Matching", arXiv:2607.08566,
   https://arxiv.org/abs/2607.08566. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_08566.Defs
public import Papers.arxiv_2607_08566.OVStreaming
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.StreamFold
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 4.1 (Part 3a): Binary GD-String Encoding and Gibney Reduction Gadgets

This module provides the canonical injective Turing-machine encoding `encGDStringBool` of binary
generalized degenerate strings (`GDString Bool`), together with Gibney's binary GD-string
reduction (`ovChunkToGD`, `ovVecToPattern`) from Orthogonal Vectors, its exact occurrence
characterization (`ovChunkToGD_occurs_iff`), encoded size bounds, and streaming multi-tape
Turing-machine builders (`exists_computableInO_mapPattern`, `exists_computableInO_mapChunkToGD`)
consumed by `GDIndexingLowerBound.lean` to prove **Theorem 6** (`main.tex:324-326`).

## Main definitions

* `Papers.arxiv_2607_08566.gdStringToRaw`: canonical sorted list-of-lists-of-bits
  representation of a binary GD string.
* `Papers.arxiv_2607_08566.encGDStringBool`: canonical injective Turing-machine encoding of
  `GDString Bool`.
* `Papers.arxiv_2607_08566.gdDelim`, `Papers.arxiv_2607_08566.gdEncBit`: binary codewords
  `[false, true, true]` (delimiter), `[false, false]` (`0`), and `[false, true]` (`1`).
* `Papers.arxiv_2607_08566.ovChunkToGD`, `Papers.arxiv_2607_08566.ovVecToPattern`: Gibney's
  binary GD-string text and query pattern encoding an OV chunk and query vector.

## Main results

* `Papers.arxiv_2607_08566.ovChunkToGD_length`,
  `Papers.arxiv_2607_08566.ovVecToPattern_length`,
  `Papers.arxiv_2607_08566.length_encGDStringBool_ovChunkToGD_le`: exact segment/pattern
  lengths and linear encoded size bound.
* `Papers.arxiv_2607_08566.ovChunkToGD_occurs_iff`: exact occurrence characterization.
* `Papers.arxiv_2607_08566.exists_computableInO_mapPattern`,
  `Papers.arxiv_2607_08566.exists_computableInO_mapChunkToGD`: streaming multi-tape TM builders.

## References

* E. Gabory, *Algorithms and Indexing Lower Bounds for Variable String Matching*,
  `arXiv:2607.08566`, Section 4.1.
* D. Gibney, *An efficient elastic-degenerate text index? Not likely*, SPIRE 2020.
-/

public section

namespace Papers.arxiv_2607_08566

open Cslib.Complexity Turing.MultiTapeTM

section BinaryGDEncoding

/-! ### Canonical injective binary encoding of `GDString Bool` -/

private def bitListLE : List Bool → List Bool → Bool
  | [], _ => true
  | _ :: _, [] => false
  | a :: as, b :: bs => if a = b then bitListLE as bs else !a

private def bitListRel (x y : List Bool) : Prop :=
  bitListLE x y = true

private local instance instDecidableRelBitListRel : DecidableRel bitListRel :=
  fun x y ↦ inferInstanceAs (Decidable (bitListLE x y = true))

private lemma bitListRel_trans : ∀ {x y z : List Bool},
    bitListRel x y → bitListRel y z → bitListRel x z
  | [], _, _, _, _ => rfl
  | _ :: _, [], _, hxy, _ => by simp [bitListRel, bitListLE] at hxy
  | _ :: _, _ :: _, [], _, hyz => by simp [bitListRel, bitListLE] at hyz
  | a :: as, b :: bs, c :: cs, hxy, hyz => by
    simp only [bitListRel, bitListLE] at hxy hyz ⊢
    cases a <;> cases b <;> cases c <;>
      simp only [↓reduceIte, Bool.not_false, Bool.not_true, Bool.false_eq_true,
        Bool.true_eq_false] at hxy hyz ⊢
    · exact bitListRel_trans hxy hyz
    · exact bitListRel_trans hxy hyz

private lemma bitListRel_antisymm : ∀ {x y : List Bool},
    bitListRel x y → bitListRel y x → x = y
  | [], [], _, _ => rfl
  | [], _ :: _, _, hyx => by simp [bitListRel, bitListLE] at hyx
  | _ :: _, [], hxy, _ => by simp [bitListRel, bitListLE] at hxy
  | a :: as, b :: bs, hxy, hyx => by
    simp only [bitListRel, bitListLE] at hxy hyx
    cases a <;> cases b <;>
      simp only [↓reduceIte, Bool.not_false, Bool.not_true, Bool.false_eq_true,
        Bool.true_eq_false] at hxy hyx
    · exact congrArg (false :: ·) (bitListRel_antisymm hxy hyx)
    · exact congrArg (true :: ·) (bitListRel_antisymm hxy hyx)

private lemma bitListRel_total : ∀ x y : List Bool, bitListRel x y ∨ bitListRel y x
  | [], _ => Or.inl rfl
  | _ :: _, [] => Or.inr rfl
  | a :: as, b :: bs => by
    cases a <;> cases b
    · simpa [bitListRel, bitListLE] using bitListRel_total as bs
    · exact Or.inl rfl
    · exact Or.inr rfl
    · simpa [bitListRel, bitListLE] using bitListRel_total as bs

private local instance instIsTransBitListRel : IsTrans (List Bool) bitListRel :=
  ⟨fun _ _ _ ↦ bitListRel_trans⟩

private local instance instStdAntisymmBitListRel : Std.Antisymm bitListRel :=
  ⟨fun _ _ ↦ bitListRel_antisymm⟩

private local instance instStdTotalBitListRel : Std.Total bitListRel :=
  ⟨bitListRel_total⟩

/-- Canonical raw list-of-lists-of-bits representation of a binary GD string obtained by sorting
each segment's string set under lexicographic order. -/
def gdStringToRaw (T : GDString Bool) : List (List (List Bool)) :=
  T.segments.map fun seg ↦ seg.strings.sort bitListRel

private lemma gdStringToRaw_injective : Function.Injective gdStringToRaw := by
  intro T₁ T₂ h
  apply GDString.ext
  have hlen : T₁.segments.length = T₂.segments.length := by
    have := congrArg List.length h
    simpa [gdStringToRaw] using this
  apply List.ext_getElem hlen
  intro i hi₁ hi₂
  have hseg : T₁.segments[i].strings.sort bitListRel = T₂.segments[i].strings.sort bitListRel := by
    have := congrArg (fun l ↦ l[i]?) h
    simp only [gdStringToRaw, List.getElem?_map, List.getElem?_eq_getElem hi₁,
      List.getElem?_eq_getElem hi₂, Option.map_some, Option.some.injEq] at this
    exact this
  have hstr : T₁.segments[i].strings = T₂.segments[i].strings := by
    ext s
    rw [← Finset.mem_sort bitListRel, hseg, Finset.mem_sort bitListRel]
  obtain ⟨s₀, hs₀⟩ := T₁.segments[i].nonempty
  have hwid : T₁.segments[i].width = T₂.segments[i].width := by
    have h1 := T₁.segments[i].length_eq s₀ hs₀
    have h2 := T₂.segments[i].length_eq s₀ (hstr ▸ hs₀)
    omega
  exact GDSegment.ext hwid hstr

/-- Canonical injective Turing-machine encoding of binary generalized degenerate strings
(`GDString Bool`, `Fintype.card Bool = 2`). -/
def encGDStringBool : GDString Bool ↪ List Bool where
  toFun T := encList (encList encBits) (gdStringToRaw T)
  inj' := (encList (encList encBits)).injective.comp gdStringToRaw_injective

/-! ### Gibney's binary GD-string construction from Orthogonal Vectors -/

/-- Delimiter codeword `[false, true, true]` (length 3). -/
@[expose] def gdDelim : List Bool := [false, true, true]

/-- Bit codeword: `false ↦ [false, false]`, `true ↦ [false, true]` (length 2). -/
@[expose] def gdEncBit (b : Bool) : List Bool :=
  if b then [false, true] else [false, false]

private def gdDelimSeg : GDSegment Bool where
  strings := {gdDelim}
  nonempty := Finset.singleton_nonempty _
  width := 3
  width_pos := by omega
  length_eq := by intro s hs; rw [Finset.mem_singleton] at hs; subst hs; rfl

private def gdZeroSeg : GDSegment Bool where
  strings := {[false, false]}
  nonempty := Finset.singleton_nonempty _
  width := 2
  width_pos := by omega
  length_eq := by intro s hs; rw [Finset.mem_singleton] at hs; subst hs; rfl

private def gdBothSeg : GDSegment Bool where
  strings := {[false, false], [false, true]}
  nonempty := by simp
  width := 2
  width_pos := by omega
  length_eq := by
    intro s hs; simp only [Finset.mem_insert, Finset.mem_singleton] at hs
    rcases hs with rfl | rfl <;> rfl

private def ovVecGDSegs (d : ℕ) (a : List Bool) : List (GDSegment Bool) :=
  ((List.range d).map fun j ↦ if a.getD j false then gdZeroSeg else gdBothSeg) ++ [gdDelimSeg]

/-- Binary GD string `T` encoding a chunk `X` of vectors in `{0, 1}^d` (Gibney 2020). -/
def ovChunkToGD (d : ℕ) (X : List (List Bool)) : GDString Bool :=
  ⟨gdDelimSeg :: X.flatMap (ovVecGDSegs d)⟩

/-- Binary pattern `P` encoding a query vector `b ∈ {0, 1}^d` (Gibney 2020). -/
def ovVecToPattern (d : ℕ) (b : List Bool) : List Bool :=
  gdDelim ++ ((List.range d).flatMap fun j ↦ gdEncBit (b.getD j false)) ++ gdDelim

/-- Raw sorted segment representation of a single vector block. -/
private def ovVecToRawGD (d : ℕ) (a : List Bool) : List (List (List Bool)) :=
  ((List.range d).map fun j ↦
      if a.getD j false then [[false, false]] else [[false, false], [false, true]]) ++
    [[gdDelim]]

/-- Raw sorted segment representation of `ovChunkToGD d X`. -/
private def ovChunkToRawGD (d : ℕ) (X : List (List Bool)) : List (List (List Bool)) :=
  [gdDelim] :: X.flatMap (ovVecToRawGD d)

private lemma sort_gdBothSeg :
    gdBothSeg.strings.sort bitListRel = [[false, false], [false, true]] := by
  have hlen : (gdBothSeg.strings.sort bitListRel).length = 2 := by
    rw [Finset.length_sort]; decide
  have hnodup : (gdBothSeg.strings.sort bitListRel).Nodup :=
    Finset.sort_nodup gdBothSeg.strings bitListRel
  have hpw : (gdBothSeg.strings.sort bitListRel).Pairwise bitListRel :=
    Finset.pairwise_sort gdBothSeg.strings bitListRel
  have hmem : ∀ u ∈ gdBothSeg.strings.sort bitListRel, u ∈ gdBothSeg.strings := fun u hu ↦
    (Finset.mem_sort bitListRel).mp hu
  generalize gdBothSeg.strings.sort bitListRel = s at hlen hnodup hpw hmem ⊢
  rcases s with _ | ⟨x, _ | ⟨y, _ | ⟨z, rest⟩⟩⟩
  · simp at hlen
  · simp at hlen
  · have hx : x ∈ gdBothSeg.strings := hmem x (by simp)
    have hy : y ∈ gdBothSeg.strings := hmem y (by simp)
    have hxy : bitListRel x y := (List.pairwise_cons.mp hpw).1 y (by simp)
    have hne : x ≠ y := (List.nodup_cons.mp hnodup).1 ∘ fun h ↦ by simp [h]
    simp only [gdBothSeg, Finset.mem_insert, Finset.mem_singleton] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · exact absurd rfl hne
    · rfl
    · cases hxy
    · exact absurd rfl hne
  · simp at hlen

private lemma gdStringToRaw_ovChunkToGD (d : ℕ) (X : List (List Bool)) :
    gdStringToRaw (ovChunkToGD d X) = ovChunkToRawGD d X := by
  have hseg1 : gdDelimSeg.strings.sort bitListRel = [gdDelim] := Finset.sort_singleton _ _
  have hseg2 : gdZeroSeg.strings.sort bitListRel = [[false, false]] := Finset.sort_singleton _ _
  simp only [gdStringToRaw, ovChunkToGD, ovChunkToRawGD, List.map_cons, hseg1, List.map_flatMap]
  congr 1
  refine List.flatMap_congr fun a _ ↦ ?_
  simp only [ovVecGDSegs, ovVecToRawGD, List.map_append, List.map_map, List.map_cons, List.map_nil,
    hseg1, Function.comp_def]
  congr 1
  refine List.map_congr_left fun j _ ↦ ?_
  split_ifs <;> simp [hseg2, sort_gdBothSeg]

/-- Exact segment count of `ovChunkToGD d X`: `|T| = 1 + |X| (d + 1)`. -/
theorem ovChunkToGD_length (d : ℕ) (X : List (List Bool)) :
    (ovChunkToGD d X).length = 1 + X.length * (d + 1) := by
  simp only [ovChunkToGD, GDString.length_mk, List.length_cons, List.length_flatMap]
  have hmap : X.map (fun a ↦ (ovVecGDSegs d a).length) = List.replicate X.length (d + 1) := by
    apply List.ext_getElem <;> simp [ovVecGDSegs]
  rw [hmap, List.sum_replicate, smul_eq_mul]; omega

/-- Exact length of `ovVecToPattern d b`: `|P| = 2 d + 6`. -/
theorem ovVecToPattern_length (d : ℕ) (b : List Bool) :
    (ovVecToPattern d b).length = 2 * d + 6 := by
  simp only [ovVecToPattern, gdDelim, List.length_append, List.length_cons, List.length_nil,
    List.length_flatMap]
  have hmap : ((List.range d).map fun j ↦ (gdEncBit (b.getD j false)).length) =
      List.replicate d 2 := by
    apply List.ext_getElem
    · simp
    · intro i hi _
      simp only [List.getElem_map, List.getElem_range, List.getElem_replicate]
      cases b.getD i false <;> rfl
  rw [hmap, List.sum_replicate, smul_eq_mul]; omega

/-- Encoded length bound for `encGDStringBool (ovChunkToGD d X)`: `O((|X| + 1) (d + 1))`. -/
theorem length_encGDStringBool_ovChunkToGD_le (d : ℕ) (X : List (List Bool)) :
    (encGDStringBool (ovChunkToGD d X)).length ≤ 30 * (X.length + 1) * (d + 1) := by
  rw [encGDStringBool, Function.Embedding.coeFn_mk, gdStringToRaw_ovChunkToGD]
  have hraw : ∀ a : List Bool,
      (encList (encList encBits) (ovVecToRawGD d a)).length ≤ 30 * (d + 1) := by
    intro a
    simp only [ovVecToRawGD, encList_append, List.length_append]
    have h1 : (encList (encList encBits) ((List.range d).map fun j ↦
        if a.getD j false then [[false, false]] else [[false, false], [false, true]])).length ≤
        23 * d := by
      rw [length_encList, List.map_map]
      calc ((List.range d).map fun j ↦ 2 * (encList encBits
              (if a.getD j false then [[false, false]] else [[false, false], [false,
                true]])).length +
              1).sum
          ≤ ((List.range d).map fun _ ↦ 23).sum := by
            apply List.sum_le_sum; intro j _
            split_ifs <;> simp [encBits_apply]
        _ = d * 23 := by simp
        _ = 23 * d := by ring
    have h2 : (encList (encList encBits) [[gdDelim]]).length = 15 := by
      simp [gdDelim]
    omega
  have hflat : (encList (encList encBits) (X.flatMap (ovVecToRawGD d))).length ≤
      30 * X.length * (d + 1) := by
    induction X with
    | nil => simp
    | cons a rest ih =>
      rw [List.flatMap_cons, encList_append, List.length_append, List.length_cons]
      have ha := hraw a
      nlinarith only [ha, ih]
  rw [ovChunkToRawGD, encList_cons, List.length_append, length_frame]
  have hd : (encList encBits [gdDelim]).length = 7 := by simp [gdDelim]
  rw [hd]
  nlinarith only [hflat]

/-! ### Exact `[true, true]` block alignment and occurrence equivalence -/

private def IsBinBlock (c : List Bool) : Prop :=
  c = [false, false] ∨ c = [false, true] ∨ c = [false, true, true]

private def bStart (cs : List (List Bool)) (idx : ℕ) : ℕ :=
  ((cs.take idx).map List.length).sum

private lemma isBinBlock_head_false {c : List Bool} (hc : IsBinBlock c) :
    ∃ rest, c = false :: rest := by
  rcases hc with rfl | rfl | rfl <;> exact ⟨_, rfl⟩

private lemma tt_at_iff_delim {cs : List (List Bool)} (hcs : ∀ c ∈ cs, IsBinBlock c)
    {p : ℕ} (hp : p + 1 < cs.flatten.length) :
    (cs.flatten[p]'(by omega) = true ∧ cs.flatten[p + 1]'hp = true) ↔
      ∃ idx, ∃ h : idx < cs.length, cs[idx]'h = gdDelim ∧ p = bStart cs idx + 1 := by
  induction cs generalizing p with
  | nil => simp at hp
  | cons c rest ih =>
    have hc : IsBinBlock c := hcs c (by simp)
    have hrest : ∀ c' ∈ rest, IsBinBlock c' := fun c' hc' ↦ hcs c' (List.mem_cons_of_mem _ hc')
    simp only [List.flatten_cons, List.length_append] at hp ⊢
    by_cases hlt : p + 1 < c.length
    · rw [List.getElem_append_left (by omega), List.getElem_append_left hlt]
      constructor
      · intro ⟨h1, h2⟩
        rcases hc with rfl | rfl | rfl
        · rcases p with _ | _ | _ <;> simp at hlt h1 h2
        · rcases p with _ | _ | _ <;> simp at hlt h1 h2
        · rcases p with _ | p
          · simp at h1
          · rcases p with _ | p
            · exact ⟨0, by simp, rfl, by simp [bStart]⟩
            · simp at hlt; omega
      · rintro ⟨idx, hidx, hdel, hp_eq⟩
        rcases idx with _ | idx
        · simp only [bStart, List.take_zero, List.map_nil, List.sum_nil, zero_add] at hp_eq
          simp only [List.getElem_cons_zero] at hdel
          subst hp_eq; subst hdel; exact ⟨rfl, rfl⟩
        · have hge : c.length ≤ bStart (c :: rest) (idx + 1) := by simp [bStart]
          omega
    · by_cases heq : p + 1 = c.length
      · have hrest_ne : rest ≠ [] := by
          intro hnil; subst hnil; simp at hp; omega
        obtain ⟨c', rest', rfl⟩ := List.exists_cons_of_ne_nil hrest_ne
        obtain ⟨tail', hc'⟩ := isBinBlock_head_false (hrest c' (by simp))
        have hbit : (c ++ (c' :: rest').flatten)[p + 1]'(by rw [List.length_append]; exact hp) =
            false := by
          rw [List.getElem_append_right (by omega)]
          have hsub : p + 1 - c.length = 0 := by omega
          simp [hsub, hc']
        constructor
        · intro ⟨_, h2⟩; rw [hbit] at h2; cases h2
        · rintro ⟨idx, hidx, hdel, hp_eq⟩
          rcases idx with _ | idx
          · simp only [bStart, List.take_zero, List.map_nil, List.sum_nil, zero_add] at hp_eq
            simp only [List.getElem_cons_zero] at hdel
            rw [hdel] at heq; simp [gdDelim] at heq; omega
          · have hge : c.length ≤ bStart (c :: c' :: rest') (idx + 1) := by simp [bStart]
            omega
      · have hpge : c.length ≤ p := by omega
        rw [List.getElem_append_right hpge, List.getElem_append_right (by omega)]
        have hsub : p + 1 - c.length = (p - c.length) + 1 := by omega
        have hp' : (p - c.length) + 1 < rest.flatten.length := by omega
        have hih := ih hrest hp'
        simp only [hsub]
        rw [hih]
        constructor
        · rintro ⟨idx, hidx, hdel, hpeq⟩
          refine ⟨idx + 1, by simp [hidx], by simpa using hdel, ?_⟩
          have hb_cons : bStart (c :: rest) (idx + 1) = c.length + bStart rest idx := by
            simp [bStart]
          clear ih hih
          omega
        · rintro ⟨idx, hidx, hdel, hpeq⟩
          rcases idx with _ | idx
          · simp only [bStart, List.take_zero, List.map_nil, List.sum_nil, zero_add] at hpeq
            rcases hc with rfl | rfl | rfl <;> simp at hpge <;> omega
          · refine ⟨idx, by simpa using hidx, by simpa using hdel, ?_⟩
            have hb_cons : bStart (c :: rest) (idx + 1) = c.length + bStart rest idx := by
              simp [bStart]
            clear ih hih
            omega

private lemma mem_ed_language_cons_iff {α : Type*} (seg : EDSegment α) (rest : List (EDSegment α))
    (w : List α) :
    w ∈ (EDString.mk (seg :: rest)).language ↔
      ∃ u ∈ seg.strings, ∃ v ∈ (EDString.mk rest).language, w = u ++ v := by
  simp only [EDString.language_mk_cons, mem_stringProd_iff, Finset.mem_coe]

private lemma mem_ed_language_append_iff {α : Type*} (A B : List (EDSegment α)) (w : List α) :
    w ∈ (EDString.mk (A ++ B)).language ↔
      ∃ u ∈ (EDString.mk A).language, ∃ v ∈ (EDString.mk B).language, w = u ++ v := by
  induction A generalizing w with
  | nil => simp
  | cons seg rest ih =>
    simp only [List.cons_append, mem_ed_language_cons_iff, ih]
    constructor
    · rintro ⟨u, hu, _, ⟨v₁, hv₁, v₂, hv₂, rfl⟩, rfl⟩
      exact ⟨u ++ v₁, ⟨u, hu, v₁, hv₁, rfl⟩, v₂, hv₂, (List.append_assoc _ _ _).symm⟩
    · rintro ⟨_, ⟨u, hu, v₁, hv₁, rfl⟩, v₂, hv₂, rfl⟩
      exact ⟨u, hu, v₁ ++ v₂, ⟨v₁, hv₁, v₂, hv₂, rfl⟩, List.append_assoc _ _ _⟩

private lemma mem_ovVecGDSegs_iff (d : ℕ) (a : List Bool) (w : List Bool) :
    w ∈ (EDString.mk ((ovVecGDSegs d a).map GDSegment.toEDSegment)).language ↔
      ∃ bs : List (List Bool), ∃ hlen : bs.length = d,
        (∀ j (hj : j < d), bs[j]'(by omega) ∈
          (if a.getD j false then gdZeroSeg else gdBothSeg).strings) ∧
        w = bs.flatten ++ gdDelim := by
  simp only [ovVecGDSegs, List.map_append, List.map_map, List.map_cons, List.map_nil,
    mem_ed_language_append_iff]
  have hdel : ∀ v : List Bool,
      v ∈ (EDString.mk [gdDelimSeg.toEDSegment]).language ↔ v = gdDelim := by
    intro v; simp [gdDelimSeg, GDSegment.toEDSegment_strings]
  have hbody : ∀ (k : ℕ) (u : List Bool),
      u ∈ (EDString.mk ((List.range k).map
        (fun j ↦ (if a.getD j false then gdZeroSeg else gdBothSeg).toEDSegment))).language ↔
        ∃ bs : List (List Bool), ∃ hlen : bs.length = k,
          (∀ j (hj : j < k), bs[j]'(by omega) ∈
            (if a.getD j false then gdZeroSeg else gdBothSeg).strings) ∧
          u = bs.flatten := by
    intro k
    induction k with
    | zero =>
      intro u
      simp only [List.range_zero, List.map_nil, EDString.language_mk_nil, Set.mem_singleton_iff]
      constructor
      · rintro rfl; exact ⟨[], rfl, fun j hj ↦ absurd hj (Nat.not_lt_zero _), rfl⟩
      · rintro ⟨bs, hlen, _, rfl⟩; rw [List.eq_nil_of_length_eq_zero hlen]; rfl
    | succ k ih =>
      intro u
      rw [List.range_succ, List.map_append, List.map_singleton, mem_ed_language_append_iff]
      simp only [ih, EDString.language_mk_singleton, Finset.mem_coe]
      constructor
      · rintro ⟨_, ⟨bs, hlen, hbs, rfl⟩, x, hx, rfl⟩
        refine ⟨bs ++ [x], by simp [hlen], fun j hj ↦ ?_, by simp⟩
        by_cases hjk : j < k
        · rw [List.getElem_append_left (by omega)]; exact hbs j hjk
        · have heq : j = k := by omega
          subst heq; rw [List.getElem_append_right (by omega)]
          simp only [hlen, Nat.sub_self, List.getElem_singleton]
          exact hx
      · rintro ⟨bs, hlen, hbs, rfl⟩
        have hsplit : bs = bs.take k ++ [bs[k]'(by omega)] := by
          have := List.take_append_drop k bs
          have hd : bs.drop k = [bs[k]'(by omega)] := by
            rw [List.drop_eq_getElem_cons (by omega), List.drop_of_length_le (by omega)]
          rw [← hd, this]
        refine ⟨(bs.take k).flatten, ⟨bs.take k, by simp [hlen], fun j hj ↦ ?_, rfl⟩,
          bs[k]'(by omega), hbs k (by omega), ?_⟩
        · simpa [List.getElem_take] using hbs j (by omega)
        · conv_lhs => rw [hsplit, List.flatten_append, List.flatten_singleton]
  simp only [Function.comp_def, hbody, hdel, exists_eq_left]
  constructor
  · rintro ⟨_, ⟨bs, hlen, hbs, rfl⟩, rfl⟩; exact ⟨bs, hlen, hbs, rfl⟩
  · rintro ⟨bs, hlen, hbs, rfl⟩; exact ⟨bs.flatten, ⟨bs, hlen, hbs, rfl⟩, rfl⟩

private lemma bStart_take_blocks (d : ℕ) (cs : List (List Bool))
    (hdelim : ∀ k (hk : k < cs.length), k % (d + 1) = 0 → cs[k]'hk = gdDelim)
    (hbit : ∀ k (hk : k < cs.length), k % (d + 1) ≠ 0 → (cs[k]'hk).length = 2)
    (i : ℕ) (hi : i * (d + 1) ≤ cs.length) :
    bStart cs (i * (d + 1)) = i * (2 * d + 3) := by
  induction i with
  | zero => simp [bStart]
  | succ i ih =>
    have hstep : ∀ t ≤ d + 1, bStart cs (i * (d + 1) + t) =
        i * (2 * d + 3) + (if t = 0 then 0 else 3 + 2 * (t - 1)) := by
      intro t ht
      induction t with
      | zero => simpa using ih (by nlinarith)
      | succ t iht =>
        have hlt : i * (d + 1) + t < cs.length := by nlinarith
        have htake : cs.take (i * (d + 1) + (t + 1)) =
            cs.take (i * (d + 1) + t) ++ [cs[i * (d + 1) + t]'hlt] := by
          rw [← Nat.add_assoc, List.take_succ_eq_append_getElem hlt]
        simp only [bStart, htake, List.map_append, List.sum_append, List.map_singleton,
          List.sum_singleton]
        change bStart cs (i * (d + 1) + t) + (cs[i * (d + 1) + t]'hlt).length = _
        rw [iht (by omega)]
        rcases t with _ | t
        · have hmod : (i * (d + 1) + 0) % (d + 1) = 0 := by simp
          rw [hdelim _ hlt hmod]; simp [gdDelim]
        · have hmod : (i * (d + 1) + (t + 1)) % (d + 1) ≠ 0 := by
            rw [Nat.add_mod, Nat.mul_mod_left, Nat.zero_add, Nat.mod_mod,
              Nat.mod_eq_of_lt (by omega)]
            omega
          rw [hbit _ hlt hmod]; simp; omega
    have hfin := hstep (d + 1) le_rfl
    have heq : (i + 1) * (d + 1) = i * (d + 1) + (d + 1) := by ring
    rw [heq, hfin]; simp; ring

private lemma getElem_flatten_of_bStart {cs : List (List Bool)} {idx off : ℕ}
    (hidx : idx < cs.length) (hoff : off < (cs[idx]'hidx).length) :
    (cs.flatten)[bStart cs idx + off]'(by
      have hsplit : cs = cs.take idx ++ [cs[idx]'hidx] ++ cs.drop (idx + 1) := by
        have hd := List.drop_eq_getElem_cons hidx
        rw [List.append_assoc, List.singleton_append, ← hd, List.take_append_drop]
      have hlen : cs.flatten.length = bStart cs idx + (cs[idx]'hidx).length +
          (cs.drop (idx + 1)).flatten.length := by
        have hflat0 : cs.flatten =
            (cs.take idx).flatten ++ (cs[idx]'hidx) ++ (cs.drop (idx + 1)).flatten := by
          conv_lhs => rw [hsplit]
          rw [List.flatten_append, List.flatten_append, List.flatten_singleton]
        rw [hflat0, List.length_append, List.length_append]
        simp [bStart, List.length_flatten]
      omega) = (cs[idx]'hidx)[off]'hoff := by
  have hsplit : cs = cs.take idx ++ [cs[idx]'hidx] ++ cs.drop (idx + 1) := by
    have hd := List.drop_eq_getElem_cons hidx
    rw [List.append_assoc, List.singleton_append, ← hd, List.take_append_drop]
  have hflat : cs.flatten =
      (cs.take idx).flatten ++ ((cs[idx]'hidx) ++ (cs.drop (idx + 1)).flatten) := by
    conv_lhs => rw [hsplit]
    rw [List.flatten_append, List.flatten_append, List.flatten_singleton, List.append_assoc]
  have hlen : (cs.take idx).flatten.length = bStart cs idx := by simp [bStart, List.length_flatten]
  have h1 : (cs.flatten)[bStart cs idx + off]'(by rw [hflat]; simp [hlen]; omega) =
      ((cs.take idx).flatten ++ ((cs[idx]'hidx) ++ (cs.drop (idx + 1)).flatten))[bStart cs idx +
        off]'(by simp [hlen]; omega) := by congr 1
  rw [h1, List.getElem_append_right (by omega), List.getElem_append_left (by omega)]
  congr 1; omega

private lemma ovVecToPattern_getElem_bit (d : ℕ) (b : List Bool) (j : ℕ) (hj : j < d) :
    (ovVecToPattern d b)[3 + 2 * j + 1]'(by rw [ovVecToPattern_length]; omega) =
      b.getD j false := by
  have hlen_body : ∀ k, ((List.range k).flatMap fun t ↦ gdEncBit (b.getD t false)).length =
    2 * k := by
    intro k
    rw [List.length_flatMap]
    have hm : ((List.range k).map fun t ↦ (gdEncBit (b.getD t false)).length) =
        List.replicate k 2 := by
      apply List.ext_getElem
      · simp
      · intro i _ _
        simp only [List.getElem_map, List.getElem_range, List.getElem_replicate]
        cases b.getD i false <;> rfl
    rw [hm, List.sum_replicate, smul_eq_mul]; omega
  have hbody : ∀ k (j : ℕ) (hj : j < k),
      (((List.range k).flatMap fun t ↦ gdEncBit (b.getD t false))[2 * j + 1]'(by
        rw [hlen_body]; omega)) = b.getD j false := by
    intro k
    induction k with
    | zero => intro j hj; omega
    | succ k ih =>
      intro j hj
      have hlen_k := hlen_body k
      simp only [List.range_succ, List.flatMap_append, List.flatMap_singleton]
      by_cases hjk : j < k
      · rw [List.getElem_append_left (by omega)]; exact ih j hjk
      · have heq : j = k := by omega
        subst heq
        rw [List.getElem_append_right (by omega)]
        have hsub : 2 * j + 1 -
            ((List.range j).flatMap fun t ↦ gdEncBit (b.getD t false)).length = 1 := by omega
        have hlen_b : (gdEncBit (b.getD j false)).length = 2 := by
          cases b.getD j false <;> rfl
        have hidx_eq : (gdEncBit (b.getD j false))[2 * j + 1 -
            ((List.range j).flatMap fun t ↦ gdEncBit (b.getD t false)).length]'(by omega) =
            (gdEncBit (b.getD j false))[1]'(by omega) := by congr 1
        rw [hidx_eq]
        have hbit_eval : ∀ x : Bool, (gdEncBit x)[1]'(by cases x <;> decide) = x := by
          intro x; cases x <;> rfl
        exact hbit_eval (b.getD j false)
  have hbody_len := hlen_body d
  have hgd_len : gdDelim.length = 3 := rfl
  simp only [ovVecToPattern, List.append_assoc]
  rw [List.getElem_append_right (by omega),
    List.getElem_append_left (by omega)]
  have hsub : 3 + 2 * j + 1 - gdDelim.length = 2 * j + 1 := by omega
  have hidx_eq : ((List.range d).flatMap fun t ↦ gdEncBit (b.getD t false))[3 + 2 * j + 1 -
      gdDelim.length]'(by omega) =
      ((List.range d).flatMap fun t ↦ gdEncBit (b.getD t false))[2 * j + 1]'(by omega) := by
    congr 1
  rw [hidx_eq]
  exact hbody d j hj

/-- **Exact occurrence characterization for Gibney's binary GD-string construction**:
`ovVecToPattern d b` occurs in `ovChunkToGD d X` iff some `a ∈ X` is orthogonal to `b` on
coordinates `< d`. -/
theorem ovChunkToGD_occurs_iff (d : ℕ) (X : List (List Bool)) (b : List Bool) :
    (ovChunkToGD d X).toEDString.Occurs (ovVecToPattern d b) ↔
      ∃ a ∈ X, ∀ j < d, a.getD j false = false ∨ b.getD j false = false := by
  have hX_lang : ∀ (Y : List (List Bool)) (w : List Bool),
      w ∈ (EDString.mk ((Y.flatMap (ovVecGDSegs d)).map GDSegment.toEDSegment)).language ↔
        ∃ cs : List (List Bool), ∃ hlen : cs.length = Y.length * (d + 1),
          (∀ i (hi : i < Y.length),
            (∀ j (hj : j < d),
              cs[i * (d + 1) + j]'(by rw [hlen]; nlinarith) ∈
                (if Y[i].getD j false then gdZeroSeg else gdBothSeg).strings) ∧
            cs[i * (d + 1) + d]'(by rw [hlen]; nlinarith) = gdDelim) ∧
          w = cs.flatten := by
    intro Y
    induction Y with
    | nil =>
      intro w
      simp only [List.flatMap_nil, List.map_nil, EDString.language_mk_nil, Set.mem_singleton_iff,
        List.length_nil, zero_mul]
      constructor
      · rintro rfl; exact ⟨[], rfl, fun i hi ↦ absurd hi (Nat.not_lt_zero _), rfl⟩
      · rintro ⟨cs, hlen, _, rfl⟩; rw [List.eq_nil_of_length_eq_zero hlen]; rfl
    | cons a rest ih =>
      intro w
      rw [List.flatMap_cons, List.map_append, mem_ed_language_append_iff]
      simp only [mem_ovVecGDSegs_iff, ih]
      constructor
      · rintro ⟨_, ⟨bs, hbs_len, hbs, rfl⟩, _, ⟨cs, hcs_len, hcs, rfl⟩, rfl⟩
        refine ⟨(bs ++ [gdDelim]) ++ cs, by simp [hbs_len, hcs_len]; ring, ?_, by simp⟩
        intro i hi
        rcases i with _ | i
        · refine ⟨fun j hj ↦ ?_, ?_⟩
          · rw [List.getElem_append_left (by simp [hbs_len]; omega),
              List.getElem_append_left (by omega)]
            simpa using hbs j hj
          · rw [List.getElem_append_left (by simp [hbs_len]),
              List.getElem_append_right (by omega)]
            simp [hbs_len]
        · have hi' : i < rest.length := by simpa using hi
          have hexp_i : (i + 1) * (d + 1) = i * (d + 1) + (d + 1) := by ring
          have hshift : ∀ t, (i + 1) * (d + 1) + t - (bs ++ [gdDelim]).length =
              i * (d + 1) + t := by
            intro t; simp only [List.length_append, List.length_singleton, hbs_len, hexp_i]; omega
          refine ⟨fun j hj ↦ ?_, ?_⟩
          · have hge_len : (bs ++ [gdDelim]).length ≤ (i + 1) * (d + 1) + j := by
              simp only [List.length_append, List.length_singleton, hbs_len, hexp_i]; omega
            rw [List.getElem_append_right hge_len]
            have h1 := (hcs i hi').1 j hj
            have hget : cs[(i + 1) * (d + 1) + j - (bs ++ [gdDelim]).length]'(by
                rw [hshift, hcs_len]; nlinarith only [hi', hj]) =
                cs[i * (d + 1) + j]'(by rw [hcs_len]; nlinarith only [hi', hj]) := by
              congr 1; exact hshift j
            rw [hget]; exact h1
          · have hge_len : (bs ++ [gdDelim]).length ≤ (i + 1) * (d + 1) + d := by
              simp only [List.length_append, List.length_singleton, hbs_len, hexp_i]; omega
            rw [List.getElem_append_right hge_len]
            have h2 := (hcs i hi').2
            have hget : cs[(i + 1) * (d + 1) + d - (bs ++ [gdDelim]).length]'(by
                rw [hshift, hcs_len]; nlinarith only [hi']) =
                cs[i * (d + 1) + d]'(by rw [hcs_len]; nlinarith only [hi']) := by
              congr 1; exact hshift d
            rw [hget]; exact h2
      · rintro ⟨cs, hlen, hcs, rfl⟩
        have hlen_ge : d + 1 ≤ cs.length := by
          rw [hlen, List.length_cons]
          have : (rest.length + 1) * (d + 1) = rest.length * (d + 1) + (d + 1) := by ring
          omega
        refine ⟨(cs.take d).flatten ++ gdDelim,
          ⟨cs.take d, by simp; omega,
            fun j hj ↦ by
              have h0 := (hcs 0 (by simp)).1 j hj
              simpa [List.getElem_take] using h0, rfl⟩,
          (cs.drop (d + 1)).flatten,
          ⟨cs.drop (d + 1), by
            rw [List.length_drop, hlen, List.length_cons]
            have : (rest.length + 1) * (d + 1) = rest.length * (d + 1) + (d + 1) := by ring
            omega, fun i hi ↦ ?_, rfl⟩, ?_⟩
        · have heq1 : ∀ t, d + 1 + (i * (d + 1) + t) = (i + 1) * (d + 1) + t := by intro t; ring
          refine ⟨fun j hj ↦ ?_, ?_⟩
          · have h1 := (hcs (i + 1) (by simpa using hi)).1 j hj
            simp only [List.getElem_drop]
            have hget : cs[d + 1 + (i * (d + 1) +
              j)]'(by rw [hlen, List.length_cons]; nlinarith only [hi, hj]) =
                cs[(i + 1) * (d + 1) +
                  j]'(by rw [hlen, List.length_cons]; nlinarith only [hi, hj]) := by
              congr 1; exact heq1 j
            rw [hget]; exact h1
          · have h2 := (hcs (i + 1) (by simpa using hi)).2
            simp only [List.getElem_drop]
            have hget : cs[d + 1 + (i * (d + 1) +
              d)]'(by rw [hlen, List.length_cons]; nlinarith only [hi]) =
                cs[(i + 1) * (d + 1) +
                  d]'(by rw [hlen, List.length_cons]; nlinarith only [hi]) := by
              congr 1; exact heq1 d
            rw [hget]; exact h2
        · have hsp : cs = cs.take d ++ [cs[d]'(by omega)] ++ cs.drop (d + 1) := by
            have hd := List.drop_eq_getElem_cons (by omega : d < cs.length)
            rw [List.append_assoc, List.singleton_append, ← hd, List.take_append_drop]
          have hdel : cs[d]'(by omega) = gdDelim := by simpa using (hcs 0 (by simp)).2
          conv_lhs => rw [hsp, hdel]
          simp [List.append_assoc]
  constructor
  · rintro ⟨w, hw, pre, suf, hps⟩
    simp only [ovChunkToGD, GDString.toEDString_mk, List.map_cons, mem_ed_language_cons_iff] at hw
    obtain ⟨u0, hu0, w', hw', rfl⟩ := hw
    have hu0_eq : u0 = gdDelim := by
      simpa [gdDelimSeg, GDSegment.toEDSegment_strings] using hu0
    subst hu0_eq
    obtain ⟨cs', hcs'_len, hcs', rfl⟩ := (hX_lang X w').mp hw'
    set cs := gdDelim :: cs'
    have hflat : cs.flatten = gdDelim ++ cs'.flatten := rfl
    have hcs_len : cs.length = 1 + X.length * (d + 1) := by simp [cs, hcs'_len]; omega
    have hdelim : ∀ k (hk : k < cs.length), k % (d + 1) = 0 → cs[k]'hk = gdDelim := by
      intro k hk hmod
      rcases k with _ | k
      · rfl
      · have hrem : k % (d + 1) = d := by
          have hlt := Nat.mod_lt k (by omega : 0 < d + 1)
          by_contra hne
          have hdiv := Nat.div_add_mod k (d + 1)
          have hdiv2 : k + 1 = (d + 1) * (k / (d + 1)) + (k % (d + 1) + 1) := by omega
          have h1 : (k + 1) % (d + 1) ≠ 0 := by
            rw [hdiv2, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
            omega
          exact h1 hmod
        have hq : k / (d + 1) < X.length := by
          have hdiv := Nat.div_add_mod k (d + 1)
          have hlt_k : k < X.length * (d + 1) := by omega
          nlinarith only [hdiv, hrem, hlt_k]
        have hk_eq : k = (k / (d + 1)) * (d + 1) + d := by
          have hdiv := Nat.div_add_mod k (d + 1); nlinarith only [hdiv, hrem]
        simp only [cs, List.getElem_cons_succ]
        have h2 := (hcs' (k / (d + 1)) hq).2
        have hget_eq : cs'[k]'(by omega) = cs'[(k / (d + 1)) * (d + 1) + d]'(by
            rw [hcs'_len]; nlinarith only [hq]) := by congr 1
        exact hget_eq.trans h2
    have hbit : ∀ k (hk : k < cs.length), k % (d + 1) ≠ 0 →
        ∃ i, ∃ hi : i < X.length, ∃ j, ∃ hj : j < d, k = i * (d + 1) + 1 + j ∧
          cs[k]'hk ∈ (if X[i].getD j false then gdZeroSeg else gdBothSeg).strings := by
      intro k hk hmod
      rcases k with _ | k
      · simp at hmod
      · set i := k / (d + 1)
        set j := k % (d + 1)
        have hdiv : (d + 1) * i + j = k := Nat.div_add_mod k (d + 1)
        have hlt_j : j < d := by
          have hlt := Nat.mod_lt k (by omega : 0 < d + 1)
          by_contra hge
          have hjd : j = d := by omega
          have hzero : (k + 1) % (d + 1) = 0 := by
            have : k + 1 = (i + 1) * (d + 1) := by nlinarith only [hdiv, hjd]
            rw [this]; exact Nat.mul_mod_left _ _
          exact hmod hzero
        have hlt_k : k < X.length * (d + 1) := by omega
        have hi : i < X.length := by nlinarith only [hdiv, hlt_k]
        have hk_eq : k = i * (d + 1) + j := by nlinarith only [hdiv]
        refine ⟨i, hi, j, hlt_j, by omega, ?_⟩
        simp only [cs, List.getElem_cons_succ]
        have h1 := (hcs' i hi).1 j hlt_j
        have hget_eq : cs'[k]'(by omega) = cs'[i * (d + 1) + j]'(by
            rw [hcs'_len]; nlinarith only [hi, hlt_j]) := by congr 1
        rw [hget_eq]
        exact h1
    have hcs_bin : ∀ c ∈ cs, IsBinBlock c := by
      intro c hc
      obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hc
      by_cases hmod : k % (d + 1) = 0
      · rw [hdelim k hk hmod]; exact Or.inr (Or.inr rfl)
      · obtain ⟨i, hi, j, hj, _, hmem⟩ := hbit k hk hmod
        split_ifs at hmem
        · simp only [gdZeroSeg, Finset.mem_singleton] at hmem; exact Or.inl hmem
        · simp only [gdBothSeg, Finset.mem_insert, Finset.mem_singleton] at hmem
          rcases hmem with h | h
          · exact Or.inl h
          · exact Or.inr (Or.inl h)
    have hbit_len : ∀ k (hk : k < cs.length), k % (d + 1) ≠ 0 → (cs[k]'hk).length = 2 := by
      intro k hk hmod
      obtain ⟨i, hi, j, hj, _, hmem⟩ := hbit k hk hmod
      split_ifs at hmem
      · exact gdZeroSeg.length_eq _ hmem
      · exact gdBothSeg.length_eq _ hmem
    have hnot_delim : ∀ k (hk : k < cs.length), cs[k]'hk = gdDelim → k % (d + 1) = 0 := by
      intro k hk hdel
      by_contra hmod
      have hl := hbit_len k hk hmod
      rw [hdel] at hl; simp [gdDelim] at hl
    have hlen_w : pre.length + (2 * d + 6) + suf.length = cs.flatten.length := by
      have := congrArg List.length hps
      simp only [List.length_append, ovVecToPattern_length] at this
      rw [hflat, List.length_append]; exact this
    have hbit_of_pat : ∀ t (ht : t < (ovVecToPattern d b).length),
        cs.flatten[pre.length + t]'(by
          have ht' : t < 2 * d + 6 := by rwa [ovVecToPattern_length] at ht
          omega) = (ovVecToPattern d b)[t]'ht := by
      intro t ht
      have ht' : t < 2 * d + 6 := by rwa [ovVecToPattern_length] at ht
      have h1 : cs.flatten[pre.length + t]'(by omega) =
          (pre ++ (ovVecToPattern d b ++ suf))[pre.length + t]'(by
            simp only [List.length_append, ovVecToPattern_length]; omega) := by
        congr 1; exact (hflat.trans hps.symm).trans (List.append_assoc _ _ _)
      rw [h1, List.getElem_append_right (by omega),
        List.getElem_append_left (by rw [ovVecToPattern_length]; omega)]
      congr 1; omega
    have htt1 : cs.flatten[pre.length + 1]'(by omega) = true ∧
        cs.flatten[pre.length + 2]'(by omega) = true := by
      have h1 := hbit_of_pat 1 (by rw [ovVecToPattern_length]; omega)
      have h2 := hbit_of_pat 2 (by rw [ovVecToPattern_length]; omega)
      have hp1 : (ovVecToPattern d b)[1]'(by rw [ovVecToPattern_length]; omega) = true := by
        simp [ovVecToPattern, gdDelim]
      have hp2 : (ovVecToPattern d b)[2]'(by rw [ovVecToPattern_length]; omega) = true := by
        simp [ovVecToPattern, gdDelim]
      exact ⟨h1.trans hp1, h2.trans hp2⟩
    have htt2 : cs.flatten[pre.length + (2 * d + 4)]'(by omega) = true ∧
        cs.flatten[pre.length + (2 * d + 5)]'(by omega) = true := by
      have h1 := hbit_of_pat (2 * d + 4) (by rw [ovVecToPattern_length]; omega)
      have h2 := hbit_of_pat (2 * d + 5) (by rw [ovVecToPattern_length]; omega)
      have hblen :
          (gdDelim ++ ((List.range d).flatMap fun j ↦ gdEncBit (b.getD j false))).length =
            2 * d + 3 := by
        have := ovVecToPattern_length d b
        simp only [ovVecToPattern, List.length_append, gdDelim, List.length_cons,
          List.length_nil] at this ⊢; omega
      have hp1 : (ovVecToPattern d b)[2 * d + 4]'(by rw [ovVecToPattern_length]; omega) = true := by
        simp only [ovVecToPattern]
        rw [List.getElem_append_right (by omega)]
        have hsub : 2 * d + 4 - (gdDelim ++ ((List.range d).flatMap fun j ↦
            gdEncBit (b.getD j false))).length = 1 := by omega
        have hidx : gdDelim[2 * d + 4 - (gdDelim ++ ((List.range d).flatMap fun j ↦
            gdEncBit (b.getD j false))).length]'(by rw [hsub]; decide) =
            gdDelim[1]'(by decide) := by congr 1
        rw [hidx]; rfl
      have hp2 : (ovVecToPattern d b)[2 * d + 5]'(by rw [ovVecToPattern_length]; omega) = true := by
        simp only [ovVecToPattern]
        rw [List.getElem_append_right (by omega)]
        have hsub : 2 * d + 5 - (gdDelim ++ ((List.range d).flatMap fun j ↦
            gdEncBit (b.getD j false))).length = 2 := by omega
        have hidx : gdDelim[2 * d + 5 - (gdDelim ++ ((List.range d).flatMap fun j ↦
            gdEncBit (b.getD j false))).length]'(by rw [hsub]; decide) =
            gdDelim[2]'(by decide) := by congr 1
        rw [hidx]; rfl
      exact ⟨h1.trans hp1, h2.trans hp2⟩
    obtain ⟨idx₁, hidx₁, hdel₁, hp₁⟩ := (tt_at_iff_delim hcs_bin (by omega)).mp htt1
    obtain ⟨idx₂, hidx₂, hdel₂, hp₂⟩ := (tt_at_iff_delim hcs_bin (by omega)).mp htt2
    have hmod₁ := hnot_delim idx₁ hidx₁ hdel₁
    have hmod₂ := hnot_delim idx₂ hidx₂ hdel₂
    set i₁ := idx₁ / (d + 1)
    set i₂ := idx₂ / (d + 1)
    have hidx₁_eq : idx₁ = i₁ * (d + 1) := by
      have hdiv := Nat.div_add_mod idx₁ (d + 1)
      rw [hmod₁, Nat.add_zero, Nat.mul_comm] at hdiv
      exact hdiv.symm
    have hidx₂_eq : idx₂ = i₂ * (d + 1) := by
      have hdiv := Nat.div_add_mod idx₂ (d + 1)
      rw [hmod₂, Nat.add_zero, Nat.mul_comm] at hdiv
      exact hdiv.symm
    have hbs₁ : bStart cs idx₁ = i₁ * (2 * d + 3) := by
      rw [hidx₁_eq]; exact bStart_take_blocks d cs hdelim hbit_len i₁ (by omega)
    have hbs₂ : bStart cs idx₂ = i₂ * (2 * d + 3) := by
      rw [hidx₂_eq]; exact bStart_take_blocks d cs hdelim hbit_len i₂ (by omega)
    have hi₂_eq : i₂ = i₁ + 1 := by
      have hmul : i₂ * (2 * d + 3) = (i₁ + 1) * (2 * d + 3) := by
        have : i₁ * (2 * d + 3) + (2 * d + 3) = (i₁ + 1) * (2 * d + 3) := by ring
        omega
      exact Nat.eq_of_mul_eq_mul_right (by omega) hmul
    have hi₁_lt : i₁ < X.length := by
      have h1 : (i₁ + 1) * (d + 1) < 1 + X.length * (d + 1) := by
        rw [← hi₂_eq, ← hidx₂_eq, ← hcs_len]; exact hidx₂
      nlinarith only [h1]
    refine ⟨X[i₁]'hi₁_lt, List.getElem_mem hi₁_lt, fun j hj ↦ ?_⟩
    by_cases ha : X[i₁].getD j false = true
    · right
      have hidx_j : i₁ * (d + 1) + 1 + j < cs.length := by
        have hmul : (i₁ + 1) * (d + 1) ≤ X.length * (d + 1) :=
          Nat.mul_le_mul_right (d + 1) hi₁_lt
        have hexp : (i₁ + 1) * (d + 1) = i₁ * (d + 1) + d + 1 := by ring
        omega
      have hmem_j : cs[i₁ * (d + 1) + 1 + j]'hidx_j = [false, false] := by
        have h1 := (hcs' i₁ hi₁_lt).1 j hj
        simp only [ha, ↓reduceIte, gdZeroSeg, Finset.mem_singleton] at h1
        have heq_idx : i₁ * (d + 1) + 1 + j = (i₁ * (d + 1) + j) + 1 := by omega
        have hcast : cs[i₁ * (d + 1) + 1 + j]'hidx_j =
            cs'[(i₁ * (d + 1) + j)]'(by rw [hcs'_len]; nlinarith only [hi₁_lt, hj]) := by
          have : cs[i₁ * (d + 1) + 1 + j]'hidx_j = cs[(i₁ * (d + 1) + j) + 1]'(by omega) := by
            congr 1
          rw [this]; rfl
        exact hcast.trans h1
      have hbs_j : bStart cs (i₁ * (d + 1) + 1 + j) = i₁ * (2 * d + 3) + 3 + 2 * j := by
        have hstep : ∀ t ≤ d, bStart cs (i₁ * (d + 1) + 1 + t) = i₁ * (2 * d + 3) + 3 + 2 * t := by
          intro t ht
          have hmul : (i₁ + 1) * (d + 1) ≤ X.length * (d + 1) :=
            Nat.mul_le_mul_right (d + 1) hi₁_lt
          have hexp : (i₁ + 1) * (d + 1) = i₁ * (d + 1) + d + 1 := by ring
          induction t with
          | zero =>
            have hlt0 : i₁ * (d + 1) < cs.length := by omega
            have htake : cs.take (i₁ * (d + 1) + 1) =
                cs.take (i₁ * (d + 1)) ++ [cs[i₁ * (d + 1)]'hlt0] :=
              List.take_succ_eq_append_getElem hlt0
            simp only [bStart, Nat.add_zero, htake, List.map_append, List.sum_append,
              List.map_singleton, List.sum_singleton]
            change bStart cs (i₁ * (d + 1)) + (cs[i₁ * (d + 1)]'hlt0).length = _
            rw [bStart_take_blocks d cs hdelim hbit_len i₁ (by omega),
              hdelim _ hlt0 (by simp)]
            simp [gdDelim]
          | succ t iht =>
            have hltt : i₁ * (d + 1) + 1 + t < cs.length := by omega
            have htake : cs.take (i₁ * (d + 1) + 1 + (t + 1)) =
                cs.take (i₁ * (d + 1) + 1 + t) ++ [cs[i₁ * (d + 1) + 1 + t]'hltt] := by
              rw [← Nat.add_assoc, List.take_succ_eq_append_getElem hltt]
            simp only [bStart, htake, List.map_append, List.sum_append, List.map_singleton,
              List.sum_singleton]
            change bStart cs (i₁ * (d + 1) + 1 + t) + (cs[i₁ * (d + 1) + 1 + t]'hltt).length = _
            rw [iht (by omega), hbit_len _ hltt (by
              have : i₁ * (d + 1) + 1 + t = (d + 1) * i₁ + (t + 1) := by ring
              rw [this, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]; omega)]
            omega
        exact hstep j (le_of_lt hj)
      have hpos_eq : pre.length + (3 + 2 * j + 1) = bStart cs (i₁ * (d + 1) + 1 + j) + 1 := by
        omega
      have hget1 := hbit_of_pat (3 + 2 * j + 1) (by rw [ovVecToPattern_length]; omega)
      rw [ovVecToPattern_getElem_bit d b j hj] at hget1
      have hget2 := getElem_flatten_of_bStart (cs := cs) (idx := i₁ * (d + 1) + 1 + j) (off := 1)
        hidx_j (by rw [hmem_j]; simp)
      have hval : cs.flatten[pre.length + (3 + 2 * j + 1)]'(by omega) = false := by
        have hcast : cs.flatten[pre.length + (3 + 2 * j + 1)]'(by omega) =
            cs.flatten[bStart cs (i₁ * (d + 1) + 1 + j) + 1]'(by omega) := by congr 1
        rw [hcast, hget2]; simp [hmem_j]
      rw [hval] at hget1
      exact hget1.symm
    · left; cases h : X[i₁].getD j false <;> simp_all
  · rintro ⟨a, ha, horth⟩
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp ha
    let blockWord : ℕ → List Bool := fun t ↦
      (if t = i then ((List.range d).flatMap fun j ↦ gdEncBit (b.getD j false))
       else ((List.range d).flatMap fun _ ↦ [false, false])) ++ gdDelim
    have hblock_mem : ∀ t (ht : t < X.length),
        blockWord t ∈ (EDString.mk ((ovVecGDSegs d X[t]).map GDSegment.toEDSegment)).language := by
      intro t ht
      rw [mem_ovVecGDSegs_iff]
      have hfm : ∀ {α β : Type} (l : List α) (f : α → List β), (l.map f).flatten = l.flatMap f := by
        intro α β l f; induction l with
        | nil => rfl
        | cons x xs ih => simp [ih]
      by_cases hti : t = i
      · subst hti
        refine ⟨(List.range d).map fun j ↦ gdEncBit (b.getD j false), by simp, fun j hj ↦ ?_, ?_⟩
        · simp only [List.getElem_map, List.getElem_range]
          split_ifs with hbit_t
          · have hb0 : b.getD j false = false :=
              (horth j hj).resolve_left (by rw [hbit_t]; decide)
            rw [hb0]; simp [gdEncBit, gdZeroSeg]
          · simp only [gdEncBit, gdBothSeg, Finset.mem_insert, Finset.mem_singleton]
            cases b.getD j false <;> simp
        · simp [blockWord, hfm]
      · refine ⟨(List.range d).map fun _ ↦ [false, false], by simp, fun j hj ↦ ?_, ?_⟩
        · simp only [List.getElem_map]
          split_ifs <;> simp [gdZeroSeg, gdBothSeg]
        · simp only [blockWord, hti, ↓reduceIte, hfm]
    have hall : ∀ (k : ℕ) (hk : k ≤ X.length),
        ((List.range k).flatMap blockWord) ∈
          (EDString.mk (((X.take k).flatMap (ovVecGDSegs d)).map
            GDSegment.toEDSegment)).language := by
      intro k hk
      induction k with
      | zero => simp
      | succ k ih =>
        rw [List.range_succ, List.flatMap_append, List.flatMap_singleton,
          List.take_succ_eq_append_getElem (by omega), List.flatMap_append, List.flatMap_singleton,
          List.map_append, mem_ed_language_append_iff]
        exact ⟨_, ih (by omega), _, hblock_mem k (by omega), rfl⟩
    have hw_full : gdDelim ++ ((List.range X.length).flatMap blockWord) ∈
        (ovChunkToGD d X).toEDString.language := by
      simp only [ovChunkToGD, GDString.toEDString_mk, List.map_cons, mem_ed_language_cons_iff]
      refine ⟨gdDelim, by simp [gdDelimSeg, GDSegment.toEDSegment_strings], _, ?_, rfl⟩
      simpa using hall X.length le_rfl
    refine ⟨gdDelim ++ ((List.range X.length).flatMap blockWord), hw_full, ?_⟩
    have hsplit_range : List.range X.length =
        List.range i ++ [i] ++ (List.range (X.length - (i + 1))).map (fun t ↦ i + 1 + t) := by
      apply List.ext_getElem
      · simp; omega
      · intro t ht1 ht2
        simp only [List.length_range] at ht1
        simp only [List.getElem_range, List.append_assoc]
        by_cases h1 : t < i
        · rw [List.getElem_append_left (by simp [h1])]; simp
        · rw [List.getElem_append_right (by simp; omega)]
          by_cases h2 : t = i
          · subst h2; simp
          · rw [List.getElem_append_right (by simp; omega)]
            simp; omega
    set preW := gdDelim ++ ((List.range i).flatMap blockWord)
    set sufW := ((List.range (X.length - (i + 1))).map (fun t ↦ i + 1 + t)).flatMap blockWord
    have hpre_suf : gdDelim <:+ preW := by
      cases i with
      | zero => exact ⟨[], by simp [preW]⟩
      | succ i' =>
        have hr : List.range (i' + 1) = List.range i' ++ [i'] := List.range_succ
        rw [show preW = gdDelim ++ ((List.range i').flatMap blockWord) ++
            (if i' = i' + 1 then ((List.range d).flatMap fun j ↦ gdEncBit (b.getD j false))
             else ((List.range d).flatMap fun _ ↦ [false, false])) ++ gdDelim by
          simp [preW, hr, blockWord, List.append_assoc]]
        exact ⟨_, rfl⟩
    obtain ⟨uPre, huPre⟩ := hpre_suf
    refine ⟨uPre, sufW, ?_⟩
    have hmain : gdDelim ++ ((List.range X.length).flatMap blockWord) =
        preW ++ blockWord i ++ sufW := by
      conv_lhs => rw [hsplit_range]
      simp [preW, sufW, List.append_assoc]
    rw [hmain, ← huPre]
    simp [blockWord, ovVecToPattern, List.append_assoc]

/-! ### Streaming multi-tape Turing-machine builders -/

private lemma computableInPolyTime_ovVecToRawGD :
    ComputableInPolyTime (fun p : ℕ × List Bool ↦ ovVecToRawGD p.1 p.2)
      (encPair encUnary encBits) (encList (encList encBits)) := by
  open ComputableInPolyTime in
  have hd := fst encUnary encBits
  have hseg : ComputableInPolyTime
      (fun z : (ℕ × List Bool) × ℕ ↦
        (fun (x : ℕ × List Bool) (j : ℕ) ↦
          if x.2.getD j false then [[false, false]] else [[false, false], [false, true]]) z.1 z.2)
      (encPair (encPair encUnary encBits) encUnary) (encList encBits) := by
    have hbit := bitsGetDWithInput ((fst (encPair encUnary encBits) encUnary).snd')
      (snd (encPair encUnary encBits) encUnary) false
    exact hbit.ite' (const [[false, false]]) (const [[false, false], [false, true]])
  have hmap := mapWithInput
    (f := fun (x : ℕ × List Bool) (j : ℕ) ↦
      if x.2.getD j false then [[false, false]] else [[false, false], [false, true]])
    (range.comp hd) hseg
  exact (listAppend (encList encBits)).comp (hmap.prod (const [[gdDelim]]))

private lemma computableInPolyTime_ovChunkToRawGD :
    ComputableInPolyTime (fun p : ℕ × List (List Bool) ↦ ovChunkToRawGD p.1 p.2)
      (encPair encUnary (encList encBits)) (encList (encList encBits)) := by
  open ComputableInPolyTime in
  have hd := fst encUnary (encList encBits)
  have hX := snd encUnary (encList encBits)
  have hflat := flatMapWith computableInPolyTime_ovVecToRawGD hd hX
  exact (cons (encList encBits)).comp ((const [gdDelim]).prod hflat)

private lemma computableInPolyTime_ovVecToPattern :
    ComputableInPolyTime (fun p : ℕ × List Bool ↦ ovVecToPattern p.1 p.2)
      (encPair encUnary encBits) encBits := by
  open ComputableInPolyTime in
  have hd := fst encUnary encBits
  have hstep_list : ComputableInPolyTime
      (fun z : (ℕ × List Bool) × ℕ ↦
        (fun (x : ℕ × List Bool) (j : ℕ) ↦ gdEncBit (x.2.getD j false)) z.1 z.2)
      (encPair (encPair encUnary encBits) encUnary) (encList encBool) := by
    have hbit := bitsGetDWithInput ((fst (encPair encUnary encBits) encUnary).snd')
      (snd (encPair encUnary encBits) encUnary) false
    exact hbit.ite' (const [false, true]) (const [false, false])
  have hbody_list : ComputableInPolyTime
      (fun p : ℕ × List Bool ↦ (List.range p.1).flatMap fun j ↦ gdEncBit (p.2.getD j false))
      (encPair encUnary encBits) (encList encBool) :=
    flatMapWithInput (range.comp hd) hstep_list
  have hbody_bits : ComputableInPolyTime
      (fun p : ℕ × List Bool ↦ (List.range p.1).flatMap fun j ↦ gdEncBit (p.2.getD j false))
      (encPair encUnary encBits) encBits :=
    (bits_encList_polyTime encBool).2.comp hbody_list
  exact bitsAppend (bitsAppend (const gdDelim) hbody_bits) (const gdDelim)

/-- Streaming multi-tape TM mapping `(d, Y)` to `Y.map (ovVecToPattern d)` in time linear in `|Y|`
times `poly(d + max_{y ∈ Y} |y| + 1)`. -/
theorem exists_computableInO_mapPattern :
    ∃ D : ℕ, ComputableInO (fun p : ℕ × List (List Bool) ↦ p.2.map (ovVecToPattern p.1))
      (encPair encUnary (encList encBits)) (encList encBits)
      (fun p ↦ (encPair encUnary (encList encBits) p).length +
        (p.2.length + 1) * (p.1 + listMax List.length p.2 + 1) ^ D)
      (fun p ↦ (encPair encUnary (encList encBits) p).length +
        (p.2.length + 1) * (p.1 + listMax List.length p.2 + 1) ^ D) := by
  have hnext : ComputableInPolyTime (fun z : ℕ × List Bool ↦ z.1)
      (encPair encUnary encBits) encUnary := ComputableInPolyTime.fst encUnary encBits
  have hemit : ComputableInPolyTime (fun z : ℕ × List Bool ↦ [ovVecToPattern z.1 z.2])
      (encPair encUnary encBits) (encList encBits) :=
    (ComputableInPolyTime.cons encBits).comp
      (computableInPolyTime_ovVecToPattern.prod (ComputableInPolyTime.const []))
  have hstream_eq : ∀ p : ℕ × List (List Bool),
      encList encBits (p.2.map (ovVecToPattern p.1)) =
        streamEmit (fun z : ℕ × List Bool ↦ z.1)
          (fun z ↦ encList encBits [ovVecToPattern z.1 z.2]) p.1 p.2 := by
    intro p
    induction p.2 with
    | nil => rw [List.map_nil, encList_nil, streamEmit]
    | cons b rest ih =>
      simp only [List.map_cons, streamEmit, encList_cons, encList_nil, List.append_nil, ih]
  have hst_const : ∀ (d : ℕ) (ys : List (List Bool)) (j : ℕ),
      streamState d (fun z : ℕ × List Bool ↦ z.1) ys j = d := by
    intro d ys j; induction j with
    | zero => rfl
    | succ j ih =>
      by_cases hj : j < ys.length
      · rw [streamState_succ _ _ _ hj]; exact ih
      · simp [streamState, List.take_of_length_le (by omega : ys.length ≤ j + 1),
          List.take_of_length_le (by omega : ys.length ≤ j)] at ih ⊢
  obtain ⟨cP, dP, hst⟩ := ComputableInTimeAndSpace.streamFold_pair_list
    (encA := encBits) (encS := encUnary) (encB := encBits)
    (encIn := encPair encUnary (encList encBits))
    (init := Prod.fst) (elems := Prod.snd) (fun _ ↦ rfl) hnext hemit hstream_eq
    (lMax := fun p ↦ p.1 + listMax List.length p.2)
    (fun p j _ ↦ by rw [hst_const]; simp [encUnary_apply])
    (fun p j hj ↦ by
      have := le_listMax (f := List.length) (List.getElem_mem hj)
      rw [encBits_apply]; omega)
  have hlen_out : ∀ p : ℕ × List (List Bool),
      (encList encBits (p.2.map (ovVecToPattern p.1))).length ≤
        p.2.length * (4 * p.1 + 13) := by
    intro p
    rw [length_encList, List.map_map]
    calc (p.2.map fun b ↦ 2 * (encBits (ovVecToPattern p.1 b)).length + 1).sum
        ≤ (p.2.map fun _ ↦ 4 * p.1 + 13).sum := by
          apply List.sum_le_sum; intro b _
          rw [encBits_apply, ovVecToPattern_length]; omega
      _ = p.2.length * (4 * p.1 + 13) := by simp
  refine ⟨max dP 1, ComputableInO.of_bounds hst (cP + 15) (fun p ↦ ?_) (fun p ↦ ?_) (fun p ↦ ?_)⟩
  · have hpow : (p.1 + listMax List.length p.2 + 1) ^ dP ≤
        (p.1 + listMax List.length p.2 + 1) ^ max dP 1 :=
      Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_left _ _)
    exact Nat.mul_le_mul (Nat.le_add_right cP 15)
      (by have := Nat.mul_le_mul_left (p.2.length + 1) hpow; omega)
  · have hpow : (p.1 + listMax List.length p.2 + 1) ^ dP ≤
        (p.2.length + 1) * (p.1 + listMax List.length p.2 + 1) ^ max dP 1 :=
      (Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_left _ _)).trans
        (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
    exact Nat.mul_le_mul (Nat.le_add_right cP 15) (by omega)
  · have h1 : 4 * p.1 + 13 ≤ 13 * (p.1 + listMax List.length p.2 + 1) ^ max dP 1 := by
      have := Nat.le_self_pow (by omega : max dP 1 ≠ 0) (p.1 + listMax List.length p.2 + 1)
      omega
    have h2 : p.2.length * (4 * p.1 + 13) ≤
        13 * ((p.2.length + 1) * (p.1 + listMax List.length p.2 + 1) ^ max dP 1) := by
      calc p.2.length * (4 * p.1 + 13)
          ≤ (p.2.length + 1) * (13 * (p.1 + listMax List.length p.2 + 1) ^ max dP 1) :=
            Nat.mul_le_mul (Nat.le_succ _) h1
        _ = _ := by ring
    exact (hlen_out p).trans (h2.trans (Nat.mul_le_mul (by omega) (by omega)))

/-- Streaming multi-tape TM mapping `(d, chunks)` to `chunks.map (ovChunkToGD d)` in time linear in
the chunk count times `poly(d + max_chunk_bits + 1)`. -/
theorem exists_computableInO_mapChunkToGD :
    ∃ D : ℕ, ComputableInO
      (fun p : ℕ × List (List (List Bool)) ↦ p.2.map (ovChunkToGD p.1))
      (encPair encUnary (encList (encList encBits))) (encList encGDStringBool)
      (fun p ↦ (encPair encUnary (encList (encList encBits)) p).length +
        (p.2.length + 1) * (p.1 + listMax (fun c ↦ (encList encBits c).length) p.2 + 1) ^ D)
      (fun p ↦ (encPair encUnary (encList (encList encBits)) p).length +
        (p.2.length + 1) * (p.1 + listMax (fun c ↦ (encList encBits c).length) p.2 + 1) ^ D) := by
  have hnext : ComputableInPolyTime (fun z : ℕ × List (List Bool) ↦ z.1)
      (encPair encUnary (encList encBits)) encUnary :=
    ComputableInPolyTime.fst encUnary (encList encBits)
  have hemit_raw : ComputableInPolyTime
      (fun z : ℕ × List (List Bool) ↦ [ovChunkToRawGD z.1 z.2])
      (encPair encUnary (encList encBits)) (encList (encList (encList encBits))) :=
    (ComputableInPolyTime.cons (encList (encList encBits))).comp
      (computableInPolyTime_ovChunkToRawGD.prod (ComputableInPolyTime.const []))
  have hemit : ComputableInPolyTime
      (fun z : ℕ × List (List Bool) ↦ [ovChunkToGD z.1 z.2])
      (encPair encUnary (encList encBits)) (encList encGDStringBool) :=
    hemit_raw.of_enc_eq fun z ↦ by
      simp only [encList_cons, encList_nil, List.append_nil, encGDStringBool,
        Function.Embedding.coeFn_mk, gdStringToRaw_ovChunkToGD]
  have hstream_eq : ∀ p : ℕ × List (List (List Bool)),
      encList encGDStringBool (p.2.map (ovChunkToGD p.1)) =
        streamEmit (fun z : ℕ × List (List Bool) ↦ z.1)
          (fun z ↦ encList encGDStringBool [ovChunkToGD z.1 z.2]) p.1 p.2 := by
    intro p
    induction p.2 with
    | nil => rw [List.map_nil, encList_nil, streamEmit]
    | cons c rest ih =>
      simp only [List.map_cons, streamEmit, encList_cons, encList_nil, List.append_nil, ih]
  have hst_const : ∀ (d : ℕ) (cs : List (List (List Bool))) (j : ℕ),
      streamState d (fun z : ℕ × List (List Bool) ↦ z.1) cs j = d := by
    intro d cs j; induction j with
    | zero => rfl
    | succ j ih =>
      by_cases hj : j < cs.length
      · rw [streamState_succ _ _ _ hj]; exact ih
      · simp [streamState, List.take_of_length_le (by omega : cs.length ≤ j + 1),
          List.take_of_length_le (by omega : cs.length ≤ j)] at ih ⊢
  obtain ⟨cG, dG, hst⟩ := ComputableInTimeAndSpace.streamFold_pair_list
    (encA := encList encBits) (encS := encUnary) (encB := encGDStringBool)
    (encIn := encPair encUnary (encList (encList encBits)))
    (init := Prod.fst) (elems := Prod.snd) (fun _ ↦ rfl) hnext hemit hstream_eq
    (lMax := fun p ↦ p.1 + listMax (fun c ↦ (encList encBits c).length) p.2)
    (fun p j _ ↦ by rw [hst_const]; simp [encUnary_apply])
    (fun p j hj ↦ by
      have := le_listMax (f := fun c ↦ (encList encBits c).length) (List.getElem_mem hj)
      omega)
  have hlen_out : ∀ p : ℕ × List (List (List Bool)),
      (encList encGDStringBool (p.2.map (ovChunkToGD p.1))).length ≤
        61 * (p.2.length + 1) *
          (p.1 + listMax (fun c ↦ (encList encBits c).length) p.2 + 1) ^ 2 := by
    intro p
    rw [length_encList, List.map_map]
    set S := p.1 + listMax (fun c ↦ (encList encBits c).length) p.2 + 1
    have hterm : ∀ c ∈ p.2,
        2 * (encGDStringBool (ovChunkToGD p.1 c)).length + 1 ≤ 61 * S ^ 2 := by
      intro c hc
      have hc_len : c.length ≤ listMax (fun c' ↦ (encList encBits c').length) p.2 :=
        (length_le_length_encList encBits c).trans
          (le_listMax (f := fun c' ↦ (encList encBits c').length) hc)
      have h1 := length_encGDStringBool_ovChunkToGD_le p.1 c
      have h2 : (c.length + 1) * (p.1 + 1) ≤ S ^ 2 := by
        rw [sq]; exact Nat.mul_le_mul (by omega) (by omega)
      have h3 : 1 ≤ S ^ 2 := Nat.one_le_pow _ _ (by omega)
      nlinarith only [h1, h2, h3]
    calc (p.2.map fun c ↦ 2 * (encGDStringBool (ovChunkToGD p.1 c)).length + 1).sum
        ≤ (p.2.map fun _ ↦ 61 * S ^ 2).sum := List.sum_le_sum hterm
      _ = p.2.length * (61 * S ^ 2) := by simp
      _ ≤ (p.2.length + 1) * (61 * S ^ 2) := Nat.mul_le_mul_right _ (Nat.le_succ _)
      _ = 61 * (p.2.length + 1) * S ^ 2 := by ring
  refine ⟨max dG 2, ComputableInO.of_bounds hst (cG + 65) (fun p ↦ ?_) (fun p ↦ ?_) (fun p ↦ ?_)⟩
  · have hpow : (p.1 + listMax (fun c ↦ (encList encBits c).length) p.2 + 1) ^ dG ≤
        (p.1 + listMax (fun c ↦ (encList encBits c).length) p.2 + 1) ^ max dG 2 :=
      Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_left _ _)
    exact Nat.mul_le_mul (Nat.le_add_right cG 65)
      (by have := Nat.mul_le_mul_left (p.2.length + 1) hpow; omega)
  · have hpow : (p.1 + listMax (fun c ↦ (encList encBits c).length) p.2 + 1) ^ dG ≤
        (p.2.length + 1) *
          (p.1 + listMax (fun c ↦ (encList encBits c).length) p.2 + 1) ^ max dG 2 :=
      (Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_left _ _)).trans
        (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
    exact Nat.mul_le_mul (Nat.le_add_right cG 65) (by omega)
  · have hpow : (p.1 + listMax (fun c ↦ (encList encBits c).length) p.2 + 1) ^ 2 ≤
        (p.1 + listMax (fun c ↦ (encList encBits c).length) p.2 + 1) ^ max dG 2 :=
      Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_right _ _)
    have h1 := (hlen_out p).trans (Nat.mul_le_mul_left (61 * (p.2.length + 1)) hpow)
    have h2 : 61 * (p.2.length + 1) *
          (p.1 + listMax (fun c ↦ (encList encBits c).length) p.2 + 1) ^ max dG 2 =
        61 * ((p.2.length + 1) *
          (p.1 + listMax (fun c ↦ (encList encBits c).length) p.2 + 1) ^ max dG 2) := by ring
    rw [h2] at h1
    exact h1.trans (Nat.mul_le_mul (by omega) (by omega))

end BinaryGDEncoding

end Papers.arxiv_2607_08566
