module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ivan Lahtin, Viktor Zamaraev, "Exploration
   of $k$-edge-deficient temporal graphs in linear time", arXiv:2605.15833 (v1),
   https://arxiv.org/abs/2605.15833v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_15833.RoundaboutWalkPolyTime

import Mathlib.Tactic.Ring

/-!
# Polynomial-Time Multi-Epoch Walk Assembly and Prefix Graph Restriction

This module formalizes polynomial-time bit-list slicing (`subBits`), timestamp widening
(`widenTimeBits`), prefix temporal graph restriction (`prefixFinGraph`), walk concatenation bit
identities, and multi-epoch walk assembly (`assembleWalkLen`, `assembleWalkEndVert`,
`assembleWalkVertBits`, `assembleWalkTimeBits`, `assembleWalk_spec`) for Ivan Lahtin and Viktor
Zamaraev, *"Exploration of $k$-edge-deficient temporal graphs in linear time"*
(`arXiv:2605.15833v1`), proved under standard Lean axioms.

## Source correspondence

* `main.tex`, Section 2.3,
  Section 3.1 (`\label{subsec:efficient-given-tree}`, lines 584–594), and Section 1.1: explicit
  walk concatenation across epochs and prefix
  restriction supporting `\label{lem:known-span-exploration}`, and
  `\label{cor:k-deficient-always-connected}`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2605_15833

open SimpleGraph Computability Turing TemporalGraph

private abbrev PBool := (id : List Bool → List Bool)
private lemma pfst {α β αΓ βΓ : Type} [Finite αΓ] [Finite βΓ] {ea : α → List αΓ}
    {eb : β → List βΓ} : ComputableInPolyTime (encodeProdList ea eb) ea Prod.fst :=
  computableInPolyTime_fst ea eb
private lemma psnd {α β αΓ βΓ : Type} [Finite αΓ] [Finite βΓ] {ea : α → List αΓ}
    {eb : β → List βΓ} : ComputableInPolyTime (encodeProdList ea eb) eb Prod.snd :=
  computableInPolyTime_snd ea eb
private lemma finite_of_poly {α β αΓ βΓ : Type} {ea : α → List αΓ} {eb : β → List βΓ}
    {f : α → β} (h : ComputableInPolyTime ea eb f) : Finite αΓ := by
  rcases computableInPolyTime_iff.mp h with ⟨M⟩; let _ := M.tm.Γk₀Fin
  exact Finite.of_equiv _ M.inputAlphabet
private lemma pconst {α β αΓ βΓ : Type} [Finite αΓ] (ea : α → List αΓ)
    (eb : β → List βΓ) (c : β) : ComputableInPolyTime ea eb (fun _ ↦ c) :=
  computableInPolyTime_const ea eb c
private lemma padd {α αΓ : Type} {ea : α → List αΓ} {fa fb : α → ℕ}
    (ha : ComputableInPolyTime ea unaryUnit fa) (hb : ComputableInPolyTime ea unaryUnit fb) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ fa x + fb x) :=
  (ha.prodMk hb).comp computableInPolyTime_add_unary
private lemma psub {α αΓ : Type} {ea : α → List αΓ} {fa fb : α → ℕ}
    (ha : ComputableInPolyTime ea unaryUnit fa) (hb : ComputableInPolyTime ea unaryUnit fb) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ fa x - fb x) :=
  (ha.prodMk hb).comp computableInPolyTime_sub_unary
private lemma pmul {α αΓ : Type} {ea : α → List αΓ} {fa fb : α → ℕ}
    (ha : ComputableInPolyTime ea unaryUnit fa) (hb : ComputableInPolyTime ea unaryUnit fb) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ fa x * fb x) :=
  (ha.prodMk hb).comp computableInPolyTime_mul_unary
private lemma psucc {α αΓ : Type} {ea : α → List αΓ} {fa : α → ℕ}
    (ha : ComputableInPolyTime ea unaryUnit fa) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ fa x + 1) :=
  ha.comp computableInPolyTime_succ_unary
private lemma ple {α αΓ : Type} {ea : α → List αΓ} {fa fb : α → ℕ}
    (ha : ComputableInPolyTime ea unaryUnit fa) (hb : ComputableInPolyTime ea unaryUnit fb) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (fa x ≤ fb x)) :=
  (ha.prodMk hb).comp computableInPolyTime_le_unary
private lemma pgetD {α αΓ : Type} {ea : α → List αΓ} {fl : α → List Bool} {fi : α → ℕ}
    (hl : ComputableInPolyTime ea PBool fl) (hi : ComputableInPolyTime ea unaryUnit fi) :
    ComputableInPolyTime ea encodeBool (fun x ↦ (fl x).getD (fi x) false) :=
  (hl.prodMk hi).comp computableInPolyTime_list_getD
private lemma papp {α αΓ : Type} {ea : α → List αΓ} {fl₁ fl₂ : α → List Bool}
    (h₁ : ComputableInPolyTime ea PBool fl₁) (h₂ : ComputableInPolyTime ea PBool fl₂) :
    ComputableInPolyTime ea PBool (fun x ↦ fl₁ x ++ fl₂ x) :=
  (h₁.prodMk h₂).comp computableInPolyTime_list_append

/-! ### 1. Bit-List Slicing (`subBits`) and Timestamp Widening (`widenTimeBits`) -/

/-- Extract `len` consecutive Boolean entries starting at offset `off` (default `false`). -/
def subBits (off len : ℕ) (st : List Bool) : List Bool :=
  (List.range len).map (fun k ↦ st.getD (off + k) false)

theorem subBits_def (off len : ℕ) (st : List Bool) :
    subBits off len st = (List.range len).map (fun k ↦ st.getD (off + k) false) := by rfl

@[simp] theorem length_subBits (off len : ℕ) (st : List Bool) :
    (subBits off len st).length = len := by simp [subBits]

/-- Extracting `B.length` bits starting at offset `A.length` from `A ++ B ++ C` yields `B`. -/
theorem subBits_mid (A B C : List Bool) :
    subBits A.length B.length (A ++ B ++ C) = B := by
  refine List.ext_getElem (by simp) fun k hk₁ hk₂ ↦ ?_
  rw [← List.getD_eq_getElem _ false hk₁, subBits_def,
    List.getD_eq_getElem _ _ (by simp [hk₂]), List.getElem_map, List.getElem_range,
    List.append_assoc, List.getD_eq_getElem _ _ (by simp; omega),
    List.getElem_append_right (Nat.le_add_right _ _),
    List.getElem_append_left (by rw [Nat.add_sub_cancel_left]; exact hk₂)]
  simp only [Nat.add_sub_cancel_left]

/-- Parameterized polynomial-time combinator for `subBits`. -/
theorem computableInPolyTime_subBits_of {α αΓ : Type} {ea : α → List αΓ}
    {foff flen : α → ℕ} {fst : α → List Bool}
    (hoff : ComputableInPolyTime ea unaryUnit foff)
    (hlen : ComputableInPolyTime ea unaryUnit flen)
    (hst : ComputableInPolyTime ea (id : List Bool → List Bool) fst) :
    ComputableInPolyTime ea (id : List Bool → List Bool)
      (fun x ↦ subBits (foff x) (flen x) (fst x)) := by
  have : Finite αΓ := finite_of_poly hoff
  exact hlen.build_bool_list (pgetD (pfst.comp hst) (padd (pfst.comp hoff) psnd))

private lemma flatMap_finRange_eq_range {β : Type*} (M : ℕ) (f : ℕ → List β) :
    ((List.finRange M).flatMap fun k ↦ f k.1) = (List.range M).flatMap f := by
  have hm : (List.finRange M).map Fin.val = List.range M :=
    List.ext_getElem (by simp) fun _ _ _ ↦ by simp
  rw [← hm, List.flatMap_map]

private lemma flatMap_finRange_cast {β : Type*} {A B : ℕ} (h : A = B) (f : Fin A → List β) :
    (List.finRange A).flatMap f = (List.finRange B).flatMap (fun k ↦ f (k.cast h.symm)) := by
  subst h; rfl

private lemma length_flatMap_range_of_eq {β : Type*} (M W : ℕ) (f : ℕ → List β)
    (hf : ∀ i < M, (f i).length = W) : ((List.range M).flatMap f).length = M * W := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
      List.append_nil, List.length_append, ih fun i hi ↦ hf i (by omega),
      hf M (Nat.lt_succ_self M), Nat.add_one_mul]

private lemma length_flatMap_finRange {β : Type*} (M W : ℕ) (f : Fin M → List β)
    (hf : ∀ i, (f i).length = W) : ((List.finRange M).flatMap f).length = M * W := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [List.finRange_succ, List.flatMap_cons, List.flatMap_map, List.length_append, hf 0,
      ih (fun k ↦ f k.succ) (fun k ↦ hf _), Nat.succ_mul, Nat.add_comm]

private lemma flatMap_finRange_succ {β : Type*} (m : ℕ) (g : Fin (m + 1) → List β) :
    (List.finRange (m + 1)).flatMap g = g 0 ++ (List.finRange m).flatMap (fun k ↦ g k.succ) := by
  rw [List.finRange_succ, List.flatMap_cons, List.flatMap_map]

private lemma flatMap_finRange_add {β : Type*} (a b : ℕ) (f : Fin (a + b) → List β) :
    (List.finRange (a + b)).flatMap f =
      (List.finRange a).flatMap (fun i ↦ f (Fin.castAdd b i)) ++
        (List.finRange b).flatMap (fun j ↦ f (Fin.natAdd a j)) := by
  have h : List.finRange (a + b) =
      (List.finRange a).map (Fin.castAdd b) ++ (List.finRange b).map (Fin.natAdd a) := by
    refine List.ext_getElem (by simp) fun k hk₁ hk₂ ↦ ?_
    simp only [List.getElem_finRange]
    by_cases hka : k < a
    · rw [List.getElem_append_left (by simp [hka])]; simp
    · rw [List.getElem_append_right (by simp; omega)]
      simp only [List.getElem_map, List.getElem_finRange, List.length_map, List.length_finRange,
        Fin.val_natAdd, Fin.val_cast, Fin.ext_iff]
      omega
  rw [h, List.flatMap_append, List.flatMap_map, List.flatMap_map]

private lemma natArrayRead_natCellEncode_zero (W v : ℕ) :
    natArrayRead (natCellEncode W v) W 0 = min v W := by
  simpa [List.finRange_succ] using
    natArrayRead_flatMap_natCellEncode (W := W) (fun _ : Fin 1 ↦ v) ⟨0, Nat.one_pos⟩

private lemma subBits_four {A B C D S : List Bool} {a b c d : ℕ}
    (hS : S = A ++ B ++ C ++ D) (ha : A.length = a) (hb : B.length = b) (hc : C.length = c)
    (hd : D.length = d) :
    subBits 0 a S = A ∧ subBits a b S = B ∧ subBits (a + b) c S = C ∧
      subBits (a + b + c) d S = D := by
  rw [hS]
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa [ha, List.append_assoc] using subBits_mid ([] : List Bool) A (B ++ (C ++ D))
  · rw [List.append_assoc A B C, List.append_assoc]; simpa [ha, hb] using subBits_mid A B (C ++ D)
  · simpa [List.length_append, ha, hb, hc] using subBits_mid (A ++ B) C D
  · have h := subBits_mid ((A ++ B) ++ C) D ([] : List Bool)
    rwa [List.length_append, List.length_append, ha, hb, hc, hd, List.append_nil] at h

/-- Re-encode a `len`-entry unary timestamp array from width `L₁` to width `L₂`. -/
def widenTimeBits (L₁ L₂ len : ℕ) (timeBits : List Bool) : List Bool :=
  (List.range len).flatMap fun r ↦ natCellEncode L₂ (natArrayRead timeBits L₁ r)

theorem widenTimeBits_def (L₁ L₂ len : ℕ) (timeBits : List Bool) :
    widenTimeBits L₁ L₂ len timeBits =
      (List.range len).flatMap fun r ↦ natCellEncode L₂ (natArrayRead timeBits L₁ r) := by rfl

@[simp] theorem length_widenTimeBits (L₁ L₂ len : ℕ) (timeBits : List Bool) :
    (widenTimeBits L₁ L₂ len timeBits).length = len * L₂ := by
  rw [widenTimeBits_def]
  exact length_flatMap_range_of_eq _ _ _ fun _ _ ↦ length_natCellEncode _ _

/-- Parameterized polynomial-time combinator for `widenTimeBits`. -/
theorem computableInPolyTime_widenTimeBits_of {α αΓ : Type} {ea : α → List αΓ}
    {fL₁ fL₂ flen : α → ℕ} {ftime : α → List Bool}
    (hL₁ : ComputableInPolyTime ea unaryUnit fL₁)
    (hL₂ : ComputableInPolyTime ea unaryUnit fL₂)
    (hlen : ComputableInPolyTime ea unaryUnit flen)
    (htime : ComputableInPolyTime ea (id : List Bool → List Bool) ftime) :
    ComputableInPolyTime ea (id : List Bool → List Bool)
      (fun a ↦ widenTimeBits (fL₁ a) (fL₂ a) (flen a) (ftime a)) := by
  have : Finite αΓ := finite_of_poly hL₁
  exact hlen.build_flatMap_bool <|
    computableInPolyTime_natCellEncode_of (pfst.comp hL₂)
      (computableInPolyTime_natArrayRead_of (pfst.comp htime) (pfst.comp hL₁) psnd)

/-- Widening the timestamp bit-array of a prefix walk matches lifting the walk to `G`. -/
theorem widenTimeBits_liftPrefix {n m : ℕ} {G : TemporalGraph (Fin n)} (hm : m ≤ G.lifetime)
    {v u : Fin n} (p : (G.prefixGraph m hm).TemporalWalk v u) :
    widenTimeBits m G.lifetime p.length (walkTimeBits m p.length p.times) =
      walkTimeBits G.lifetime (p.liftPrefix hm).length (p.liftPrefix hm).times := by
  have hwt := walkTimeBits_eq_flatMap_natCellEncode m p.length p.times
  have hwt2 := walkTimeBits_eq_flatMap_natCellEncode G.lifetime
    (p.liftPrefix hm).length (p.liftPrefix hm).times
  have hread : ∀ r : Fin p.length,
      natArrayRead (walkTimeBits m p.length p.times) m r.1 = (p.times r).1 := fun r ↦ by
    rw [hwt, natArrayRead_flatMap_natCellEncode (fun k : Fin p.length ↦ (p.times k).1) r]
    exact min_eq_left (Nat.le_of_lt (p.times r).2)
  rw [widenTimeBits_def, ← flatMap_finRange_eq_range, hwt2]
  refine List.flatMap_congr fun r _ ↦ ?_
  rw [hread r]; dsimp only [TemporalWalk.liftPrefix, TemporalWalk.liftWindow]; rw [Nat.zero_add]

/-! ### 2. Prefix Graph Restriction (`prefixFinGraph`) -/

/-- Prefix restriction of a finite temporal graph `I` to its first `min m I.2.lifetime`
snapshots. -/
def prefixFinGraph (I : FinTemporalGraph) (m : ℕ) : FinTemporalGraph :=
  ⟨I.1, I.2.prefixGraph (min m I.2.lifetime) (min_le_right m I.2.lifetime)⟩

theorem prefixFinGraph_def (I : FinTemporalGraph) (m : ℕ) :
    prefixFinGraph I m =
      ⟨I.1, I.2.prefixGraph (min m I.2.lifetime) (min_le_right m I.2.lifetime)⟩ := by rfl

@[simp] theorem prefixFinGraph_numVerts (I : FinTemporalGraph) (m : ℕ) :
    (prefixFinGraph I m).1 = I.1 := by rfl

@[simp] theorem prefixFinGraph_lifetime (I : FinTemporalGraph) (m : ℕ) :
    (prefixFinGraph I m).2.lifetime = min m I.2.lifetime := by rfl

/-- When `m ≤ I.2.lifetime`, `prefixFinGraph I m` equals `⟨I.1, I.2.prefixGraph m hm⟩`. -/
theorem prefixFinGraph_eq_of_le (I : FinTemporalGraph) {m : ℕ} (hm : m ≤ I.2.lifetime) :
    prefixFinGraph I m = ⟨I.1, I.2.prefixGraph m hm⟩ := by
  have hpg : ∀ (k : ℕ) (hk : k ≤ I.2.lifetime),
      k = m → I.2.prefixGraph k hk = I.2.prefixGraph m hm := by rintro _ _ rfl; rfl
  exact congrArg (Sigma.mk I.1) (hpg _ _ (min_eq_left hm))

private lemma snapBits_prefixFinGraph (I : FinTemporalGraph) (m : ℕ) :
    snapBits (prefixFinGraph I m) =
      subBits 0 (min m I.2.lifetime * (I.1 * I.1)) (snapBits I) := by
  let m' := min m I.2.lifetime
  let f : ℕ → List Bool := fun t ↦
    if ht : t < I.2.lifetime then staticGraphBits ⟨I.1, I.2.snapshot ⟨t, ht⟩⟩
    else List.replicate (I.1 * I.1) false
  have h1 : snapBits (prefixFinGraph I m) = (List.range m').flatMap f := by
    rw [snapBits_def, ← flatMap_finRange_eq_range]
    refine List.flatMap_congr fun t _ ↦ ?_
    have ht : t.1 < I.2.lifetime := lt_of_lt_of_le t.2 (min_le_right m I.2.lifetime)
    dsimp only [f]; split_ifs with h'
    · congr 2; exact I.2.prefixGraph_snapshot m' (min_le_right m I.2.lifetime) t
    · exact (h' ht).elim
  have h2 : snapBits I = (List.range I.2.lifetime).flatMap f := by
    rw [snapBits_def, ← flatMap_finRange_eq_range]
    exact List.flatMap_congr fun t _ ↦ by simp [f, t.2]
  have hsplit : List.range I.2.lifetime =
      List.range m' ++ (List.range (I.2.lifetime - m')).map (m' + ·) := by
    rw [← List.range_add, show m' + (I.2.lifetime - m') = I.2.lifetime by omega]
  rw [h1, h2, hsplit, List.flatMap_append]
  have hlen : ((List.range m').flatMap f).length = m' * (I.1 * I.1) :=
    length_flatMap_range_of_eq m' (I.1 * I.1) f fun t ht ↦ by
      simp [f, lt_of_lt_of_le ht (min_le_right _ _), length_staticGraphBits]
  simpa [hlen] using (subBits_mid ([] : List Bool) ((List.range m').flatMap f)
    (((List.range (I.2.lifetime - m')).map (m' + ·)).flatMap f)).symm

/-- Parameterized polynomial-time combinator for `prefixFinGraph`. -/
theorem computableInPolyTime_prefixFinGraph_of {α αΓ : Type} {ea : α → List αΓ}
    {fI : α → FinTemporalGraph} {fm : α → ℕ}
    (hI : ComputableInPolyTime ea encodeFinTemporalGraph fI)
    (hm : ComputableInPolyTime ea unaryUnit fm) :
    ComputableInPolyTime ea encodeFinTemporalGraph
      (fun a ↦ prefixFinGraph (fI a) (fm a)) := by
  have : Finite αΓ := finite_of_poly hI
  have hn := (hI.comp computableInPolyTime_numVerts).of_eq fun a ↦ numVerts_def (fI a)
  have hL := (hI.comp computableInPolyTime_lifetime).of_eq fun a ↦ lifetime_def (fI a)
  have hmin : ComputableInPolyTime ea unaryUnit (fun a ↦ min (fm a) (fI a).2.lifetime) :=
    (ComputableInPolyTime.ite (ple hm hL) hm hL).of_eq fun a ↦ by
      by_cases h : fm a ≤ (fI a).2.lifetime
      · simp [h]
      · simp [h, Nat.le_of_not_ge h]
  have hbits := computableInPolyTime_subBits_of (pconst ea unaryUnit 0)
    (pmul hmin (pmul hn hn)) (hI.comp computableInPolyTime_snapBits)
  rcases computableInPolyTime_iff.mp ((hn.prodMk hmin).prodMk hbits) with ⟨M⟩
  refine computableInPolyTime_iff.mpr ⟨{ M with outputsFun := fun a ↦ ?_ }⟩
  have henc : encodeFinTemporalGraph (prefixFinGraph (fI a) (fm a)) =
      encodeProdList (encodeProdList unaryUnit unaryUnit) PBool
        (((fI a).1, min (fm a) (fI a).2.lifetime),
          subBits 0 (min (fm a) (fI a).2.lifetime * ((fI a).1 * (fI a).1))
            (snapBits (fI a))) := by
    rw [encodeFinTemporalGraph_def, snapBits_prefixFinGraph]
    congr 2
  simpa [henc] using M.outputsFun a

/-! ### 3. Walk Bit-List Concatenation and Endpoint Extraction -/

private lemma length_walkVertexBits (n m : ℕ) (verts : Fin (m + 1) → Fin n) :
    (walkVertexBits n m verts).length = (m + 1) * n := by
  rw [walkVertexBits_eq_flatMap_natCellEncode]
  exact length_flatMap_finRange _ _ _ fun _ ↦ length_natCellEncode _ _

private lemma length_walkTimeBits (L m : ℕ) (ts : Fin m → Fin L) :
    (walkTimeBits L m ts).length = m * L := by
  rw [walkTimeBits_eq_flatMap_natCellEncode]
  exact length_flatMap_finRange _ _ _ fun _ ↦ length_natCellEncode _ _

/-- Concatenation formula for `walkVertexBits`: appending `p₂` appends all vertices of `p₂`
except its initial vertex. -/
theorem walkVertexBits_append {n : ℕ} {G : TemporalGraph (Fin n)} {v w u : Fin n}
    (p₁ : G.TemporalWalk v w) (p₂ : G.TemporalWalk w u)
    (ht : ∀ (i : Fin p₁.length) (j : Fin p₂.length), p₁.times i < p₂.times j) :
    walkVertexBits n (p₁.append p₂ ht).length (p₁.append p₂ ht).vertices =
      walkVertexBits n p₁.length p₁.vertices ++
        subBits n (p₂.length * n) (walkVertexBits n p₂.length p₂.vertices) := by
  have hlen_eq : (p₁.append p₂ ht).length + 1 = p₁.length + (p₂.length + 1) := by
    change p₁.length + p₂.length + 1 = _; omega
  have hL : walkVertexBits n (p₁.append p₂ ht).length (p₁.append p₂ ht).vertices =
      walkVertexBits n p₁.length p₁.vertices ++
        (List.finRange p₂.length).flatMap fun k ↦ natCellEncode n (p₂.vertices k.succ).1 := by
    rw [walkVertexBits_eq_flatMap_natCellEncode, flatMap_finRange_cast hlen_eq,
      flatMap_finRange_add p₁.length (p₂.length + 1), flatMap_finRange_succ,
      walkVertexBits_eq_flatMap_natCellEncode, flatMap_finRange_add p₁.length 1,
      ← List.append_assoc]
    congr 1
    · congr 1
      · refine List.flatMap_congr fun i _ ↦ ?_
        congr 2; dsimp only [TemporalWalk.append]; split_ifs with h
        · rfl
        · exact absurd (by simp : (Fin.cast hlen_eq.symm
            (Fin.castAdd (p₂.length + 1) i)).1 ≤ p₁.length) h
      · simp only [List.finRange_succ, List.finRange_zero, List.flatMap_cons,
          List.flatMap_nil, List.append_nil, List.map_nil]
        congr 2; dsimp only [TemporalWalk.append]; split_ifs with h
        · exact congrArg p₁.vertices (Fin.ext (by simp))
        · exact absurd (by simp : (Fin.cast hlen_eq.symm
            (Fin.natAdd p₁.length (0 : Fin (p₂.length + 1)))).1 ≤ p₁.length) h
    · refine List.flatMap_congr fun k _ ↦ ?_
      congr 2; dsimp only [TemporalWalk.append]; split_ifs with h
      · exact absurd h (by simp)
      · exact congrArg p₂.vertices (Fin.ext (by simp))
  have hR : subBits n (p₂.length * n) (walkVertexBits n p₂.length p₂.vertices) =
      (List.finRange p₂.length).flatMap fun k ↦ natCellEncode n (p₂.vertices k.succ).1 := by
    rw [walkVertexBits_eq_flatMap_natCellEncode, flatMap_finRange_succ]
    have h1 : (natCellEncode n (p₂.vertices 0).1).length = n := length_natCellEncode _ _
    have h2 : ((List.finRange p₂.length).flatMap fun k ↦
        natCellEncode n (p₂.vertices k.succ).1).length = p₂.length * n :=
      length_flatMap_finRange _ _ _ fun _ ↦ length_natCellEncode _ _
    simpa [h1, h2, List.append_nil] using subBits_mid (natCellEncode n (p₂.vertices 0).1)
      ((List.finRange p₂.length).flatMap fun k ↦ natCellEncode n (p₂.vertices k.succ).1) []
  rw [hL, hR]

/-- Concatenation formula for `walkTimeBits`: appending `p₂` concatenates the timestamp arrays. -/
theorem walkTimeBits_append {n : ℕ} {G : TemporalGraph (Fin n)} {v w u : Fin n}
    (p₁ : G.TemporalWalk v w) (p₂ : G.TemporalWalk w u)
    (ht : ∀ (i : Fin p₁.length) (j : Fin p₂.length), p₁.times i < p₂.times j) :
    walkTimeBits G.lifetime (p₁.append p₂ ht).length (p₁.append p₂ ht).times =
      walkTimeBits G.lifetime p₁.length p₁.times ++
        walkTimeBits G.lifetime p₂.length p₂.times := by
  have hlen_eq : (p₁.append p₂ ht).length = p₁.length + p₂.length := rfl
  rw [walkTimeBits_eq_flatMap_natCellEncode, flatMap_finRange_cast hlen_eq,
    flatMap_finRange_add p₁.length p₂.length,
    walkTimeBits_eq_flatMap_natCellEncode, walkTimeBits_eq_flatMap_natCellEncode]
  congr 1
  · refine List.flatMap_congr fun i _ ↦ ?_
    congr 2; dsimp only [TemporalWalk.append]; split_ifs with h
    · rfl
    · exact absurd (by simp : (Fin.cast hlen_eq.symm
        (Fin.castAdd p₂.length i)).1 < p₁.length) h
  · refine List.flatMap_congr fun j _ ↦ ?_
    congr 2; dsimp only [TemporalWalk.append]; split_ifs with h
    · exact absurd h (by simp)
    · exact congrArg p₂.times (Fin.ext (by simp))

/-- Lifting a walk from a time window preserves its vertex bit encoding. -/
theorem walkVertexBits_liftWindow {n start len : ℕ} {G : TemporalGraph (Fin n)}
    (h : start + len ≤ G.lifetime) {v u : Fin n}
    (p : (G.window start len h).TemporalWalk v u) :
    walkVertexBits n (p.liftWindow h).length (p.liftWindow h).vertices =
      walkVertexBits n p.length p.vertices := rfl

/-- Re-typing a walk's terminal vertex preserves its vertex bit encoding. -/
theorem walkVertexBits_castEnd {n : ℕ} {G : TemporalGraph (Fin n)} {v u₁ u₂ : Fin n}
    (p : G.TemporalWalk v u₁) (h : u₁ = u₂) :
    walkVertexBits n (p.castEnd h).length (p.castEnd h).vertices =
      walkVertexBits n p.length p.vertices := rfl

/-- Re-typing a walk's terminal vertex preserves its timestamp bit encoding. -/
theorem walkTimeBits_castEnd {n : ℕ} {G : TemporalGraph (Fin n)} {v u₁ u₂ : Fin n}
    (p : G.TemporalWalk v u₁) (h : u₁ = u₂) :
    walkTimeBits G.lifetime (p.castEnd h).length (p.castEnd h).times =
      walkTimeBits G.lifetime p.length p.times := rfl

/-- Reading the last `n`-bit vertex block of `walkVertexBits n p.length p.vertices` yields `u.1`. -/
theorem natArrayRead_last_walkVertexBits {n : ℕ} {G : TemporalGraph (Fin n)} {v u : Fin n}
    (p : G.TemporalWalk v u) :
    natArrayRead (subBits (p.length * n) n (walkVertexBits n p.length p.vertices)) n 0 = u.1 := by
  rw [walkVertexBits_eq_flatMap_natCellEncode, flatMap_finRange_add p.length 1]
  have hpre : ((List.finRange p.length).flatMap fun i ↦
      natCellEncode n (p.vertices (Fin.castAdd 1 i)).1).length = p.length * n :=
    length_flatMap_finRange _ _ _ fun _ ↦ length_natCellEncode _ _
  have hlast : (List.finRange 1).flatMap (fun j ↦
      natCellEncode n (p.vertices (Fin.natAdd p.length j)).1) = natCellEncode n u.1 := by
    rw [flatMap_finRange_succ]; simp [Fin.natAdd, show (⟨p.length, Nat.lt_succ_self _⟩ :
      Fin (p.length + 1)) = Fin.last p.length from rfl, p.end_eq]
  rw [hlast]
  have hs := subBits_mid ((List.finRange p.length).flatMap fun i ↦
      natCellEncode n (p.vertices (Fin.castAdd 1 i)).1) (natCellEncode n u.1) []
  rw [hpre, length_natCellEncode, List.append_nil] at hs
  rw [hs, natArrayRead_natCellEncode_zero, min_eq_left (Nat.le_of_lt u.2)]

/-! ### 4. Polynomial-Time Multi-Epoch Walk Assembly (`assembleWalk`) -/

private abbrev WalkInput : Type :=
  (((((((FinTemporalGraph × List Bool) × List Bool) × ℕ) × ℕ) × ℕ) × ℕ) × List Bool) × ℕ

private def wI (p : WalkInput) : FinTemporalGraph := p.1.1.1.1.1.1.1.1
private def wTree (p : WalkInput) : List Bool := p.1.1.1.1.1.1.1.2
private def wTour (p : WalkInput) : List Bool := p.1.1.1.1.1.1.2
private def wK (p : WalkInput) : ℕ := p.1.1.1.1.1.2
private def wDelta (p : WalkInput) : ℕ := p.1.1.1.1.2
private def wT (p : WalkInput) : ℕ := p.1.1.1.2
private def wRho (p : WalkInput) : ℕ := p.1.1.2
private def wTup (p : WalkInput) : List Bool := p.1.2
private def wV (p : WalkInput) : ℕ := p.2

private def assembleWalkInit (p : WalkInput) : List Bool :=
  let I := wI p; let Wmax := wRho p * (wDelta p + wT p + 1) + 1
  natCellEncode I.1 (wV p) ++ natCellEncode Wmax 0 ++ natCellEncode I.1 (wV p) ++ []

private noncomputable def assembleWalkStep (q : (WalkInput × ℕ) × List Bool) : List Bool :=
  let p := q.1.1; let j := q.1.2; let st := q.2
  let I := wI p; let treeBits := wTree p; let tourBits := wTour p
  let k := wK p; let Δ := wDelta p; let t := wT p; let ρ := wRho p; let tupArr := wTup p
  let n := I.1; let L := I.2.lifetime; let N := 2 * (n - 1); let Wmax := ρ * (Δ + t + 1) + 1
  let currV := natArrayRead (subBits 0 n st) n 0
  let wLen := natArrayRead (subBits n Wmax st) Wmax 0
  let Vbits := subBits (n + Wmax) ((wLen + 1) * n) st
  let Tbits := subBits (n + Wmax + (wLen + 1) * n) (wLen * L) st
  let start_j := greedyEpochStart I treeBits k Δ t j
  let agent_j := natArrayRead tupArr N j
  let target_j := natArrayRead tourBits n agent_j
  let rLen := foremostWalkLen I start_j Δ currV target_j
  let rVert := foremostWalkVertBits I start_j Δ currV target_j
  let rTime := foremostWalkTimeBits I start_j Δ currV target_j
  let snaps_j := epochSnapBits I treeBits k Δ t j
  let sLen := simAgentWalkLen I tourBits snaps_j t agent_j
  let sVert := simAgentWalkVertBits I tourBits snaps_j t agent_j
  let sTime := simAgentWalkTimeBits I tourBits snaps_j t agent_j
  let newV := natArrayRead (subBits (sLen * n) n sVert) n 0
  let newLen := wLen + rLen + sLen
  let newVbits := Vbits ++ subBits n (rLen * n) rVert ++ subBits n (sLen * n) sVert
  let newTbits := Tbits ++ rTime ++ sTime
  natCellEncode n newV ++ natCellEncode Wmax newLen ++ newVbits ++ newTbits

/-- Final packed state `endV ++ wLen ++ vertBits ++ timeBits` produced by assembling the `ρ`
epochs of repositioning and roundabout simulation walks starting from `v`. -/
noncomputable def assembleWalkFinal (I : FinTemporalGraph) (treeBits tourBits : List Bool)
    (k Δ t ρ : ℕ) (tupArr : List Bool) (v : ℕ) : List Bool :=
  iterUnary assembleWalkStep assembleWalkInit
    ((((((((I, treeBits), tourBits), k), Δ), t), ρ), tupArr), v) ρ

theorem assembleWalkFinal_def (I : FinTemporalGraph) (treeBits tourBits : List Bool)
    (k Δ t ρ : ℕ) (tupArr : List Bool) (v : ℕ) :
    assembleWalkFinal I treeBits tourBits k Δ t ρ tupArr v =
      iterUnary
        (fun q : (((((((((FinTemporalGraph × List Bool) × List Bool) × ℕ) × ℕ) × ℕ) × ℕ) ×
            List Bool) × ℕ) × ℕ) × List Bool ↦
          let p := q.1.1; let j := q.1.2; let st := q.2
          let I := p.1.1.1.1.1.1.1.1; let treeBits := p.1.1.1.1.1.1.1.2
          let tourBits := p.1.1.1.1.1.1.2; let k := p.1.1.1.1.1.2
          let Δ := p.1.1.1.1.2; let t := p.1.1.1.2; let ρ := p.1.1.2; let tupArr := p.1.2
          let n := I.1; let L := I.2.lifetime; let Wmax := ρ * (Δ + t + 1) + 1
          let currV := natArrayRead (subBits 0 n st) n 0
          let wLen := natArrayRead (subBits n Wmax st) Wmax 0
          let start_j := greedyEpochStart I treeBits k Δ t j
          let agent_j := natArrayRead tupArr (2 * (n - 1)) j
          let target_j := natArrayRead tourBits n agent_j
          let rLen := foremostWalkLen I start_j Δ currV target_j
          let snaps_j := epochSnapBits I treeBits k Δ t j
          let sLen := simAgentWalkLen I tourBits snaps_j t agent_j
          let sVert := simAgentWalkVertBits I tourBits snaps_j t agent_j
          natCellEncode n (natArrayRead (subBits (sLen * n) n sVert) n 0) ++
            natCellEncode Wmax (wLen + rLen + sLen) ++
            (subBits (n + Wmax) ((wLen + 1) * n) st ++
              subBits n (rLen * n) (foremostWalkVertBits I start_j Δ currV target_j) ++
              subBits n (sLen * n) sVert) ++
            (subBits (n + Wmax + (wLen + 1) * n) (wLen * L) st ++
              foremostWalkTimeBits I start_j Δ currV target_j ++
              simAgentWalkTimeBits I tourBits snaps_j t agent_j))
        (fun p ↦
          let I := p.1.1.1.1.1.1.1.1; let Wmax := p.1.1.2 * (p.1.1.1.1.2 + p.1.1.1.2 + 1) + 1
          natCellEncode I.1 p.2 ++ natCellEncode Wmax 0 ++ natCellEncode I.1 p.2 ++ [])
        ((((((((I, treeBits), tourBits), k), Δ), t), ρ), tupArr), v) ρ := by rfl

/-- Reconstructed step length of the assembled multi-epoch exploration walk. -/
noncomputable def assembleWalkLen (I : FinTemporalGraph) (treeBits tourBits : List Bool)
    (k Δ t ρ : ℕ) (tupArr : List Bool) (v : ℕ) : ℕ :=
  let Wmax := ρ * (Δ + t + 1) + 1
  natArrayRead (subBits I.1 Wmax (assembleWalkFinal I treeBits tourBits k Δ t ρ tupArr v))
    Wmax 0

theorem assembleWalkLen_def (I : FinTemporalGraph) (treeBits tourBits : List Bool)
    (k Δ t ρ : ℕ) (tupArr : List Bool) (v : ℕ) :
    assembleWalkLen I treeBits tourBits k Δ t ρ tupArr v =
      natArrayRead (subBits I.1 (ρ * (Δ + t + 1) + 1)
        (assembleWalkFinal I treeBits tourBits k Δ t ρ tupArr v)) (ρ * (Δ + t + 1) + 1) 0 := by rfl

/-- Reconstructed terminal vertex index of the assembled multi-epoch exploration walk. -/
noncomputable def assembleWalkEndVert (I : FinTemporalGraph) (treeBits tourBits : List Bool)
    (k Δ t ρ : ℕ) (tupArr : List Bool) (v : ℕ) : ℕ :=
  natArrayRead (subBits 0 I.1 (assembleWalkFinal I treeBits tourBits k Δ t ρ tupArr v)) I.1 0

theorem assembleWalkEndVert_def (I : FinTemporalGraph) (treeBits tourBits : List Bool)
    (k Δ t ρ : ℕ) (tupArr : List Bool) (v : ℕ) :
    assembleWalkEndVert I treeBits tourBits k Δ t ρ tupArr v =
      natArrayRead (subBits 0 I.1 (assembleWalkFinal I treeBits tourBits k Δ t ρ tupArr v))
        I.1 0 := by rfl

/-- Reconstructed vertex bit-array (`walkVertexBits`) of the assembled multi-epoch walk. -/
noncomputable def assembleWalkVertBits (I : FinTemporalGraph) (treeBits tourBits : List Bool)
    (k Δ t ρ : ℕ) (tupArr : List Bool) (v : ℕ) : List Bool :=
  let wLen := assembleWalkLen I treeBits tourBits k Δ t ρ tupArr v
  let Wmax := ρ * (Δ + t + 1) + 1
  subBits (I.1 + Wmax) ((wLen + 1) * I.1)
    (assembleWalkFinal I treeBits tourBits k Δ t ρ tupArr v)

theorem assembleWalkVertBits_def (I : FinTemporalGraph) (treeBits tourBits : List Bool)
    (k Δ t ρ : ℕ) (tupArr : List Bool) (v : ℕ) :
    assembleWalkVertBits I treeBits tourBits k Δ t ρ tupArr v =
      subBits (I.1 + (ρ * (Δ + t + 1) + 1))
        ((assembleWalkLen I treeBits tourBits k Δ t ρ tupArr v + 1) * I.1)
        (assembleWalkFinal I treeBits tourBits k Δ t ρ tupArr v) := by rfl

/-- Reconstructed timestamp bit-array (`walkTimeBits`) of the assembled multi-epoch walk. -/
noncomputable def assembleWalkTimeBits (I : FinTemporalGraph) (treeBits tourBits : List Bool)
    (k Δ t ρ : ℕ) (tupArr : List Bool) (v : ℕ) : List Bool :=
  let wLen := assembleWalkLen I treeBits tourBits k Δ t ρ tupArr v
  let Wmax := ρ * (Δ + t + 1) + 1
  subBits (I.1 + Wmax + (wLen + 1) * I.1) (wLen * I.2.lifetime)
    (assembleWalkFinal I treeBits tourBits k Δ t ρ tupArr v)

theorem assembleWalkTimeBits_def (I : FinTemporalGraph) (treeBits tourBits : List Bool)
    (k Δ t ρ : ℕ) (tupArr : List Bool) (v : ℕ) :
    assembleWalkTimeBits I treeBits tourBits k Δ t ρ tupArr v =
      subBits (I.1 + (ρ * (Δ + t + 1) + 1) +
          (assembleWalkLen I treeBits tourBits k Δ t ρ tupArr v + 1) * I.1)
        (assembleWalkLen I treeBits tourBits k Δ t ρ tupArr v * I.2.lifetime)
        (assembleWalkFinal I treeBits tourBits k Δ t ρ tupArr v) := by rfl

private noncomputable abbrev encWalkInput :=
  encodeProdList (encodeProdList (encodeProdList (encodeProdList (encodeProdList
    (encodeProdList (encodeProdList (encodeProdList encodeFinTemporalGraph PBool) PBool)
      unaryUnit) unaryUnit) unaryUnit) unaryUnit) PBool) unaryUnit

private lemma pwI : ComputableInPolyTime encWalkInput encodeFinTemporalGraph wI :=
  (((((((pfst.comp pfst).comp pfst).comp pfst).comp pfst).comp pfst).comp pfst).comp pfst).of_eq
    fun _ ↦ rfl
private lemma pwTree : ComputableInPolyTime encWalkInput PBool wTree :=
  (((((((pfst.comp pfst).comp pfst).comp pfst).comp pfst).comp pfst).comp pfst).comp psnd).of_eq
    fun _ ↦ rfl
private lemma pwTour : ComputableInPolyTime encWalkInput PBool wTour :=
  ((((((pfst.comp pfst).comp pfst).comp pfst).comp pfst).comp pfst).comp psnd).of_eq fun _ ↦ rfl
private lemma pwK : ComputableInPolyTime encWalkInput unaryUnit wK :=
  (((((pfst.comp pfst).comp pfst).comp pfst).comp pfst).comp psnd).of_eq fun _ ↦ rfl
private lemma pwDelta : ComputableInPolyTime encWalkInput unaryUnit wDelta :=
  ((((pfst.comp pfst).comp pfst).comp pfst).comp psnd).of_eq fun _ ↦ rfl
private lemma pwT : ComputableInPolyTime encWalkInput unaryUnit wT :=
  (((pfst.comp pfst).comp pfst).comp psnd).of_eq fun _ ↦ rfl
private lemma pwRho : ComputableInPolyTime encWalkInput unaryUnit wRho :=
  ((pfst.comp pfst).comp psnd).of_eq fun _ ↦ rfl
private lemma pwTup : ComputableInPolyTime encWalkInput PBool wTup :=
  (pfst.comp psnd).of_eq fun _ ↦ rfl
private lemma pwV : ComputableInPolyTime encWalkInput unaryUnit wV := psnd.of_eq fun _ ↦ rfl
private lemma pwN : ComputableInPolyTime encWalkInput unaryUnit (fun p ↦ (wI p).1) :=
  (pwI.comp computableInPolyTime_numVerts).of_eq fun p ↦ numVerts_def (wI p)
private lemma pwL : ComputableInPolyTime encWalkInput unaryUnit (fun p ↦ (wI p).2.lifetime) :=
  (pwI.comp computableInPolyTime_lifetime).of_eq fun p ↦ lifetime_def (wI p)

private lemma poly_assembleWalkFinal_base :
    ComputableInPolyTime encWalkInput PBool
      (fun p ↦ iterUnary assembleWalkStep assembleWalkInit p (wRho p)) := by
  have hWmax0 := psucc (pmul pwRho (psucc (padd pwDelta pwT)))
  have hcV0 := computableInPolyTime_natCellEncode_of pwN pwV
  have hinit : ComputableInPolyTime encWalkInput PBool assembleWalkInit :=
    (papp (papp (papp hcV0 (computableInPolyTime_natCellEncode_of hWmax0
      (pconst encWalkInput unaryUnit 0))) hcV0)
      (pconst encWalkInput PBool ([] : List Bool))).of_eq fun _ ↦ rfl
  let encS := encodeProdList (encodeProdList encWalkInput unaryUnit) PBool
  have hpS : ComputableInPolyTime encS encWalkInput (fun q ↦ q.1.1) := pfst.comp pfst
  have hjS : ComputableInPolyTime encS unaryUnit (fun q ↦ q.1.2) := pfst.comp psnd
  have hstS : ComputableInPolyTime encS PBool (fun q ↦ q.2) := psnd
  have hIS := hpS.comp pwI; have htreeS := hpS.comp pwTree; have htourS := hpS.comp pwTour
  have hkS := hpS.comp pwK; have hΔS := hpS.comp pwDelta; have htS := hpS.comp pwT
  have htupS := hpS.comp pwTup; have hnS := hpS.comp pwN; have hLS := hpS.comp pwL
  have hWmaxS := hpS.comp hWmax0
  have hNS := pmul (pconst encS unaryUnit 2) (psub hnS (pconst encS unaryUnit 1))
  have hcurrV := computableInPolyTime_natArrayRead_of
    (computableInPolyTime_subBits_of (pconst encS unaryUnit 0) hnS hstS) hnS
    (pconst encS unaryUnit 0)
  have hwLen := computableInPolyTime_natArrayRead_of
    (computableInPolyTime_subBits_of hnS hWmaxS hstS) hWmaxS (pconst encS unaryUnit 0)
  have hVbits := computableInPolyTime_subBits_of (padd hnS hWmaxS) (pmul (psucc hwLen) hnS) hstS
  have hTbits := computableInPolyTime_subBits_of
    (padd (padd hnS hWmaxS) (pmul (psucc hwLen) hnS)) (pmul hwLen hLS) hstS
  have hstart := computableInPolyTime_greedyEpochStart_of hIS htreeS hkS hΔS htS hjS
  have hagent := computableInPolyTime_natArrayRead_of htupS hNS hjS
  have htarget := computableInPolyTime_natArrayRead_of htourS hnS hagent
  have hrLen := computableInPolyTime_foremostWalkLen_of hIS hstart hΔS hcurrV htarget
  have hrVert := computableInPolyTime_foremostWalkVertBits_of hIS hstart hΔS hcurrV htarget
  have hrTime := computableInPolyTime_foremostWalkTimeBits_of hIS hstart hΔS hcurrV htarget
  have hsnaps := computableInPolyTime_epochSnapBits_of hIS htreeS hkS hΔS htS hjS
  have hsLen := computableInPolyTime_simAgentWalkLen_of hIS htourS hsnaps htS hagent
  have hsVert := computableInPolyTime_simAgentWalkVertBits_of hIS htourS hsnaps htS hagent
  have hsTime := computableInPolyTime_simAgentWalkTimeBits_of hIS htourS hsnaps htS hagent
  have hnewV := computableInPolyTime_natArrayRead_of
    (computableInPolyTime_subBits_of (pmul hsLen hnS) hnS hsVert) hnS (pconst encS unaryUnit 0)
  have hnewVbits := papp (papp hVbits (computableInPolyTime_subBits_of hnS (pmul hrLen hnS) hrVert))
    (computableInPolyTime_subBits_of hnS (pmul hsLen hnS) hsVert)
  have hstep : ComputableInPolyTime encS PBool assembleWalkStep :=
    (papp (papp (papp (computableInPolyTime_natCellEncode_of hnS hnewV)
      (computableInPolyTime_natCellEncode_of hWmaxS (padd (padd hwLen hrLen) hsLen)))
      hnewVbits) (papp (papp hTbits hrTime) hsTime)).of_eq fun _ ↦ rfl
  have hstartPJ := computableInPolyTime_greedyEpochStart_of (pfst.comp pwI) (pfst.comp pwTree)
    (pfst.comp pwK) (pfst.comp pwDelta) (pfst.comp pwT) psnd
  obtain ⟨B_st, hB_st⟩ := hstartPJ.exists_output_length_poly
  let encF := encodeProdList (encodeProdList (encodeProdList
    (encodeProdList encodeFinTemporalGraph unaryUnit) unaryUnit) unaryUnit) unaryUnit
  have hF0 : ComputableInPolyTime encF encodeFinTemporalGraph (fun a ↦ a.1.1.1.1) :=
    ((pfst.comp pfst).comp pfst).comp pfst
  obtain ⟨B_rLen, hB_rLen⟩ := (computableInPolyTime_foremostWalkLen_of hF0
    (((pfst.comp pfst).comp pfst).comp psnd) ((pfst.comp pfst).comp psnd)
    (pfst.comp psnd) psnd).exists_output_length_poly
  obtain ⟨B_rTime, hB_rTime⟩ := (computableInPolyTime_foremostWalkTimeBits_of hF0
    (((pfst.comp pfst).comp pfst).comp psnd) ((pfst.comp pfst).comp psnd)
    (pfst.comp psnd) psnd).exists_output_length_poly
  let encSim := encodeProdList (encodeProdList (encodeProdList
    (encodeProdList encodeFinTemporalGraph PBool) PBool) unaryUnit) unaryUnit
  have hS0 : ComputableInPolyTime encSim encodeFinTemporalGraph (fun b ↦ b.1.1.1.1) :=
    ((pfst.comp pfst).comp pfst).comp pfst
  obtain ⟨B_sLen, hB_sLen⟩ := (computableInPolyTime_simAgentWalkLen_of hS0
    (((pfst.comp pfst).comp pfst).comp psnd) ((pfst.comp pfst).comp psnd)
    (pfst.comp psnd) psnd).exists_output_length_poly
  obtain ⟨B_sTime, hB_sTime⟩ := (computableInPolyTime_simAgentWalkTimeBits_of hS0
    (((pfst.comp pfst).comp pfst).comp psnd) ((pfst.comp pfst).comp psnd)
    (pfst.comp psnd) psnd).exists_output_length_poly
  let PW : Polynomial ℕ := Polynomial.X * (Polynomial.C 2 * Polynomial.X + 1) + 1
  let Q_F : Polynomial ℕ :=
    B_st.comp (Polynomial.C 2 * Polynomial.X) + Polynomial.C 4 * Polynomial.X
  let Q_S : Polynomial ℕ := Polynomial.X * (Polynomial.X + 1) + Polynomial.C 5 * Polynomial.X
  let S : Polynomial ℕ :=
    Polynomial.X + PW + (PW + 1 + B_rLen.comp Q_F + B_sLen.comp Q_S) * Polynomial.X +
      (PW * Polynomial.X + B_rTime.comp Q_F + B_sTime.comp Q_S) + Polynomial.C 2 * Polynomial.X
  refine pwRho.iterate_unary hinit hstep S fun p j hj ↦ ?_
  set X := (encWalkInput p).length
  have hX_eq : X = (encodeFinTemporalGraph (wI p)).length + (wTree p).length + (wTour p).length +
      wK p + wDelta p + wT p + wRho p + (wTup p).length + wV p := by
    dsimp only [X, wI, wTree, wTour, wK, wDelta, wT, wRho, wTup, wV]
    simp only [length_encodeProdList, length_unaryUnit, id_eq]
  have hI_len : (encodeFinTemporalGraph (wI p)).length =
      (wI p).1 + (wI p).2.lifetime + (snapBits (wI p)).length := by
    rw [encodeFinTemporalGraph_def, length_encodeProdList, length_encodeProdList,
      length_unaryUnit, length_unaryUnit, id_eq]
  have hn_le : (wI p).1 ≤ X := by omega
  have hL_le : (wI p).2.lifetime ≤ X := by omega
  have hΔ_le : wDelta p ≤ X := by omega
  have ht_le : wT p ≤ X := by omega
  have hρ_le : wRho p ≤ X := by omega
  have htour_le : (wTour p).length ≤ X := by omega
  have hWmax_le : wRho p * (wDelta p + wT p + 1) + 1 ≤ PW.eval X := by
    simp only [PW, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
      Polynomial.eval_one]
    exact Nat.add_le_add_right (Nat.mul_le_mul hρ_le (by omega)) 1
  cases j with
  | zero =>
    rw [iterUnary_zero]
    have hlen0 : (assembleWalkInit p).length =
        (wI p).1 + (wRho p * (wDelta p + wT p + 1) + 1) + (wI p).1 := by
      simp [assembleWalkInit]; omega
    rw [hlen0]
    simp only [S, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
      Polynomial.eval_one]
    omega
  | succ k =>
    rw [iterUnary_succ]; dsimp only [assembleWalkStep]
    set st := iterUnary assembleWalkStep assembleWalkInit p k
    set n := (wI p).1; set L := (wI p).2.lifetime
    set Wmax := wRho p * (wDelta p + wT p + 1) + 1
    set currV := natArrayRead (subBits 0 n st) n 0
    set wLen := natArrayRead (subBits n Wmax st) Wmax 0
    set start_k := greedyEpochStart (wI p) (wTree p) (wK p) (wDelta p) (wT p) k
    set agent_k := natArrayRead (wTup p) (2 * (n - 1)) k
    set target_k := natArrayRead (wTour p) n agent_k
    set rLen := foremostWalkLen (wI p) start_k (wDelta p) currV target_k
    set rTime := foremostWalkTimeBits (wI p) start_k (wDelta p) currV target_k
    set snaps_k := epochSnapBits (wI p) (wTree p) (wK p) (wDelta p) (wT p) k
    set sLen := simAgentWalkLen (wI p) (wTour p) snaps_k (wT p) agent_k
    set sTime := simAgentWalkTimeBits (wI p) (wTour p) snaps_k (wT p) agent_k
    have hk_le : k ≤ X := le_trans (Nat.le_of_lt hj) hρ_le
    have hwLen_le : wLen ≤ Wmax := natArrayRead_le _ _ _
    have hcurrV_le : currV ≤ n := natArrayRead_le _ _ _
    have htarget_le : target_k ≤ n := natArrayRead_le _ _ _
    have hagent_le : agent_k ≤ 2 * X := le_trans (natArrayRead_le _ _ _) (by omega)
    have hstart_le : start_k ≤ B_st.eval (2 * X) := by
      have hb := hB_st (p, k)
      rw [length_unaryUnit] at hb
      have hlen_pk : (encodeProdList encWalkInput unaryUnit (p, k)).length ≤ 2 * X := by
        rw [length_encodeProdList, length_unaryUnit]
        change X + k ≤ 2 * X; omega
      exact LE.le.trans hb (B_st.monotone_eval_nat hlen_pk)
    have hargF_le : (encF ((((wI p, start_k), wDelta p), currV), target_k)).length ≤
        Q_F.eval X := by
      simp only [encF, length_encodeProdList, length_unaryUnit, Q_F, Polynomial.eval_add,
        Polynomial.eval_comp, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
      omega
    have hrLen_le : rLen ≤ (B_rLen.comp Q_F).eval X := by
      have hb := hB_rLen ((((wI p, start_k), wDelta p), currV), target_k)
      rw [length_unaryUnit] at hb
      exact LE.le.trans hb (by rw [Polynomial.eval_comp]; exact B_rLen.monotone_eval_nat hargF_le)
    have hrTime_le : rTime.length ≤ (B_rTime.comp Q_F).eval X :=
      (hB_rTime ((((wI p, start_k), wDelta p), currV), target_k)).trans
        (by rw [Polynomial.eval_comp]; exact B_rTime.monotone_eval_nat hargF_le)
    have hsnaps_len : snaps_k.length = wT p * (L + 1) := length_epochSnapBits _ _ _ _ _ _
    have hargS_le : (encSim ((((wI p, wTour p), snaps_k), wT p), agent_k)).length ≤
        Q_S.eval X := by
      simp only [encSim, length_encodeProdList, length_unaryUnit, id_eq, hsnaps_len, Q_S,
        Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
        Polynomial.eval_one]
      have hmul := Nat.mul_le_mul ht_le (Nat.add_le_add_right hL_le 1)
      omega
    have hsLen_le : sLen ≤ (B_sLen.comp Q_S).eval X := by
      have hb := hB_sLen ((((wI p, wTour p), snaps_k), wT p), agent_k)
      rw [length_unaryUnit] at hb
      exact LE.le.trans hb (by rw [Polynomial.eval_comp]; exact B_sLen.monotone_eval_nat hargS_le)
    have hsTime_le : sTime.length ≤ (B_sTime.comp Q_S).eval X :=
      (hB_sTime ((((wI p, wTour p), snaps_k), wT p), agent_k)).trans
        (by rw [Polynomial.eval_comp]; exact B_sTime.monotone_eval_nat hargS_le)
    have hlen_step :
        (natCellEncode n (natArrayRead (subBits (sLen * n) n
            (simAgentWalkVertBits (wI p) (wTour p) snaps_k (wT p) agent_k)) n 0) ++
          natCellEncode Wmax (wLen + rLen + sLen) ++
          (subBits (n + Wmax) ((wLen + 1) * n) st ++
            subBits n (rLen * n) (foremostWalkVertBits (wI p) start_k (wDelta p) currV target_k) ++
            subBits n (sLen * n)
              (simAgentWalkVertBits (wI p) (wTour p) snaps_k (wT p) agent_k)) ++
          (subBits (n + Wmax + (wLen + 1) * n) (wLen * L) st ++ rTime ++ sTime)).length =
        n + Wmax + ((wLen + 1 + rLen + sLen) * n) +
          (wLen * L + rTime.length + sTime.length) := by
      simp only [List.length_append, length_natCellEncode, length_subBits]; ring
    rw [hlen_step]
    have hm1 : (wLen + 1 + rLen + sLen) * n ≤
        (PW.eval X + 1 + (B_rLen.comp Q_F).eval X + (B_sLen.comp Q_S).eval X) * X :=
      Nat.mul_le_mul (by omega) hn_le
    have hm2 : wLen * L ≤ PW.eval X * X := Nat.mul_le_mul (hwLen_le.trans hWmax_le) hL_le
    simp only [S, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
      Polynomial.eval_one]
    omega

/-- Parameterized polynomial-time combinator for `assembleWalkFinal`. -/
theorem computableInPolyTime_assembleWalkFinal_of {α αΓ : Type} {ea : α → List αΓ}
    {fI : α → FinTemporalGraph} {ftree ftour : α → List Bool} {fk fΔ ft fρ : α → ℕ}
    {ftup : α → List Bool} {fv : α → ℕ}
    (hI : ComputableInPolyTime ea encodeFinTemporalGraph fI)
    (htree : ComputableInPolyTime ea (id : List Bool → List Bool) ftree)
    (htour : ComputableInPolyTime ea (id : List Bool → List Bool) ftour)
    (hk : ComputableInPolyTime ea unaryUnit fk)
    (hΔ : ComputableInPolyTime ea unaryUnit fΔ) (ht : ComputableInPolyTime ea unaryUnit ft)
    (hρ : ComputableInPolyTime ea unaryUnit fρ)
    (htup : ComputableInPolyTime ea (id : List Bool → List Bool) ftup)
    (hv : ComputableInPolyTime ea unaryUnit fv) :
    ComputableInPolyTime ea (id : List Bool → List Bool)
      (fun a ↦ assembleWalkFinal (fI a) (ftree a) (ftour a) (fk a) (fΔ a) (ft a) (fρ a)
        (ftup a) (fv a)) :=
  ((((((((hI.prodMk htree).prodMk htour).prodMk hk).prodMk hΔ).prodMk ht).prodMk hρ).prodMk
    htup).prodMk hv).comp poly_assembleWalkFinal_base

/-- Parameterized polynomial-time combinator for `assembleWalkLen`. -/
theorem computableInPolyTime_assembleWalkLen_of {α αΓ : Type} {ea : α → List αΓ}
    {fI : α → FinTemporalGraph} {ftree ftour : α → List Bool} {fk fΔ ft fρ : α → ℕ}
    {ftup : α → List Bool} {fv : α → ℕ}
    (hI : ComputableInPolyTime ea encodeFinTemporalGraph fI)
    (htree : ComputableInPolyTime ea (id : List Bool → List Bool) ftree)
    (htour : ComputableInPolyTime ea (id : List Bool → List Bool) ftour)
    (hk : ComputableInPolyTime ea unaryUnit fk)
    (hΔ : ComputableInPolyTime ea unaryUnit fΔ) (ht : ComputableInPolyTime ea unaryUnit ft)
    (hρ : ComputableInPolyTime ea unaryUnit fρ)
    (htup : ComputableInPolyTime ea (id : List Bool → List Bool) ftup)
    (hv : ComputableInPolyTime ea unaryUnit fv) :
    ComputableInPolyTime ea unaryUnit
      (fun a ↦ assembleWalkLen (fI a) (ftree a) (ftour a) (fk a) (fΔ a) (ft a) (fρ a)
        (ftup a) (fv a)) := by
  have : Finite αΓ := finite_of_poly hI
  have hn := (hI.comp computableInPolyTime_numVerts).of_eq fun a ↦ numVerts_def (fI a)
  have hWmax := psucc (pmul hρ (psucc (padd hΔ ht)))
  have hfin := computableInPolyTime_assembleWalkFinal_of hI htree htour hk hΔ ht hρ htup hv
  exact computableInPolyTime_natArrayRead_of (computableInPolyTime_subBits_of hn hWmax hfin) hWmax
    (pconst ea unaryUnit 0)

/-- Parameterized polynomial-time combinator for `assembleWalkEndVert`. -/
theorem computableInPolyTime_assembleWalkEndVert_of {α αΓ : Type} {ea : α → List αΓ}
    {fI : α → FinTemporalGraph} {ftree ftour : α → List Bool} {fk fΔ ft fρ : α → ℕ}
    {ftup : α → List Bool} {fv : α → ℕ}
    (hI : ComputableInPolyTime ea encodeFinTemporalGraph fI)
    (htree : ComputableInPolyTime ea (id : List Bool → List Bool) ftree)
    (htour : ComputableInPolyTime ea (id : List Bool → List Bool) ftour)
    (hk : ComputableInPolyTime ea unaryUnit fk)
    (hΔ : ComputableInPolyTime ea unaryUnit fΔ) (ht : ComputableInPolyTime ea unaryUnit ft)
    (hρ : ComputableInPolyTime ea unaryUnit fρ)
    (htup : ComputableInPolyTime ea (id : List Bool → List Bool) ftup)
    (hv : ComputableInPolyTime ea unaryUnit fv) :
    ComputableInPolyTime ea unaryUnit
      (fun a ↦ assembleWalkEndVert (fI a) (ftree a) (ftour a) (fk a) (fΔ a) (ft a) (fρ a)
        (ftup a) (fv a)) := by
  have : Finite αΓ := finite_of_poly hI
  have hn := (hI.comp computableInPolyTime_numVerts).of_eq fun a ↦ numVerts_def (fI a)
  have hfin := computableInPolyTime_assembleWalkFinal_of hI htree htour hk hΔ ht hρ htup hv
  exact computableInPolyTime_natArrayRead_of
    (computableInPolyTime_subBits_of (pconst ea unaryUnit 0) hn hfin) hn (pconst ea unaryUnit 0)

/-- Parameterized polynomial-time combinator for `assembleWalkVertBits`. -/
theorem computableInPolyTime_assembleWalkVertBits_of {α αΓ : Type} {ea : α → List αΓ}
    {fI : α → FinTemporalGraph} {ftree ftour : α → List Bool} {fk fΔ ft fρ : α → ℕ}
    {ftup : α → List Bool} {fv : α → ℕ}
    (hI : ComputableInPolyTime ea encodeFinTemporalGraph fI)
    (htree : ComputableInPolyTime ea (id : List Bool → List Bool) ftree)
    (htour : ComputableInPolyTime ea (id : List Bool → List Bool) ftour)
    (hk : ComputableInPolyTime ea unaryUnit fk)
    (hΔ : ComputableInPolyTime ea unaryUnit fΔ) (ht : ComputableInPolyTime ea unaryUnit ft)
    (hρ : ComputableInPolyTime ea unaryUnit fρ)
    (htup : ComputableInPolyTime ea (id : List Bool → List Bool) ftup)
    (hv : ComputableInPolyTime ea unaryUnit fv) :
    ComputableInPolyTime ea (id : List Bool → List Bool)
      (fun a ↦ assembleWalkVertBits (fI a) (ftree a) (ftour a) (fk a) (fΔ a) (ft a) (fρ a)
        (ftup a) (fv a)) := by
  have hn := (hI.comp computableInPolyTime_numVerts).of_eq fun a ↦ numVerts_def (fI a)
  have hWmax := psucc (pmul hρ (psucc (padd hΔ ht)))
  have hlen := computableInPolyTime_assembleWalkLen_of hI htree htour hk hΔ ht hρ htup hv
  have hfin := computableInPolyTime_assembleWalkFinal_of hI htree htour hk hΔ ht hρ htup hv
  exact computableInPolyTime_subBits_of (padd hn hWmax) (pmul (psucc hlen) hn) hfin

/-- Parameterized polynomial-time combinator for `assembleWalkTimeBits`. -/
theorem computableInPolyTime_assembleWalkTimeBits_of {α αΓ : Type} {ea : α → List αΓ}
    {fI : α → FinTemporalGraph} {ftree ftour : α → List Bool} {fk fΔ ft fρ : α → ℕ}
    {ftup : α → List Bool} {fv : α → ℕ}
    (hI : ComputableInPolyTime ea encodeFinTemporalGraph fI)
    (htree : ComputableInPolyTime ea (id : List Bool → List Bool) ftree)
    (htour : ComputableInPolyTime ea (id : List Bool → List Bool) ftour)
    (hk : ComputableInPolyTime ea unaryUnit fk)
    (hΔ : ComputableInPolyTime ea unaryUnit fΔ) (ht : ComputableInPolyTime ea unaryUnit ft)
    (hρ : ComputableInPolyTime ea unaryUnit fρ)
    (htup : ComputableInPolyTime ea (id : List Bool → List Bool) ftup)
    (hv : ComputableInPolyTime ea unaryUnit fv) :
    ComputableInPolyTime ea (id : List Bool → List Bool)
      (fun a ↦ assembleWalkTimeBits (fI a) (ftree a) (ftour a) (fk a) (fΔ a) (ft a) (fρ a)
        (ftup a) (fv a)) := by
  have hn := (hI.comp computableInPolyTime_numVerts).of_eq fun a ↦ numVerts_def (fI a)
  have hL := (hI.comp computableInPolyTime_lifetime).of_eq fun a ↦ lifetime_def (fI a)
  have hWmax := psucc (pmul hρ (psucc (padd hΔ ht)))
  have hlen := computableInPolyTime_assembleWalkLen_of hI htree htour hk hΔ ht hρ htup hv
  have hfin := computableInPolyTime_assembleWalkFinal_of hI htree htour hk hΔ ht hρ htup hv
  exact computableInPolyTime_subBits_of (padd (padd hn hWmax) (pmul (psucc hlen) hn))
    (pmul hlen hL) hfin

/-- Specification of `assembleWalkLen`, `assembleWalkEndVert`, `assembleWalkVertBits`, and
`assembleWalkTimeBits`: when `tup` covers all tour states across `ρ` epochs of a valid partition
`E` on a `Δ`-temporally connected graph `I`, the assembled output encodes an exploring temporal
walk in `I.2` starting from `v`. -/
theorem assembleWalk_spec (I : FinTemporalGraph) (treeBits tourBits : List Bool)
    {k Δ t ρ : ℕ} {T : SimpleGraph (Fin I.1)} (tour : DFSTour T (2 * (I.1 - 1)))
    (htour : ∀ i : Fin (2 * (I.1 - 1)), (tour.vertex i).1 = natArrayRead tourBits I.1 i.1)
    (E : MultiEpochPartition I.2 Δ t ρ)
    (hE_start : ∀ j : Fin ρ, E.epochStart j = greedyEpochStart I treeBits k Δ t j.1)
    (hE_snap : ∀ (j : Fin ρ) (s : Fin t),
      (E.roundaboutSnaps j s).1 = greedyEpochSnap I treeBits k Δ t j.1 s.1)
    (hconn : I.2.IsDeltaTemporallyConnected Δ) {tupArr : List Bool}
    {tup : Fin ρ → Fin (2 * (I.1 - 1))}
    (htup : ∀ j : Fin ρ, natArrayRead tupArr (2 * (I.1 - 1)) j.1 = (tup j).1)
    (hcov : Finset.univ.biUnion (fun j : Fin ρ ↦ epochVisitedStates E tour j (tup j)) =
      Finset.univ)
    (v : Fin I.1) :
    ∃ (u : Fin I.1) (p : I.2.TemporalWalk v u),
      p.visitedSet = Set.univ ∧
      u.1 = assembleWalkEndVert I treeBits tourBits k Δ t ρ tupArr v.1 ∧
      p.length = assembleWalkLen I treeBits tourBits k Δ t ρ tupArr v.1 ∧
      walkVertexBits I.1 p.length p.vertices =
        assembleWalkVertBits I treeBits tourBits k Δ t ρ tupArr v.1 ∧
      walkTimeBits I.2.lifetime p.length p.times =
        assembleWalkTimeBits I treeBits tourBits k Δ t ρ tupArr v.1 := by
  classical
  let n := I.1; let L := I.2.lifetime; let Wmax := ρ * (Δ + t + 1) + 1
  have hn : 2 ≤ I.1 := by have := tour.pos; omega
  let inp : WalkInput := ((((((((I, treeBits), tourBits), k), Δ), t), ρ), tupArr), v.1)
  let fn := fun m ↦ iterUnary assembleWalkStep assembleWalkInit inp m
  have hinv : ∀ m ≤ ρ,
      ∃ (u : Fin n) (p : I.2.TemporalWalk v u),
        p.length ≤ m * (Δ + t + 1) ∧
        (∀ r : Fin p.length, ∃ j : Fin ρ, j.1 < m ∧ (p.times r).1 < E.epochEnd j) ∧
        (∀ j : Fin ρ, j.1 < m →
          ∀ q ∈ epochVisitedStates E tour j (tup j), tour.vertex q ∈ p.visitedSet) ∧
        fn m = natCellEncode n u.1 ++ natCellEncode Wmax p.length ++
          walkVertexBits n p.length p.vertices ++ walkTimeBits L p.length p.times := by
    intro m hm; induction m with
    | zero =>
      let p₀ := TemporalWalk.nil I.2 v
      refine ⟨v, p₀, by simp [p₀], fun r ↦ Fin.elim0 r, fun _ hj ↦ (Nat.not_lt_zero _ hj).elim,
        ?_⟩
      have hv0 : walkVertexBits n p₀.length p₀.vertices = natCellEncode n v.1 := by
        rw [walkVertexBits_eq_flatMap_natCellEncode]
        exact (flatMap_finRange_succ 0 _).trans (List.append_nil _)
      have ht0 : walkTimeBits L p₀.length p₀.times = [] := by
        rw [walkTimeBits_eq_flatMap_natCellEncode]; rfl
      rw [show fn 0 = assembleWalkInit inp from iterUnary_zero _ _ _]
      dsimp only [assembleWalkInit, wI, wRho, wDelta, wT, wV, inp]
      rw [hv0, ht0]; rfl
    | succ m ih =>
      obtain ⟨u_m, p_m, hlen_m, htimes_m, hvis_m, hfn_m⟩ := ih (Nat.le_of_lt hm)
      let jm : Fin ρ := ⟨m, hm⟩
      obtain ⟨hS0, hS1, hS2, hS3⟩ := subBits_four hfn_m (length_natCellEncode n u_m.1)
        (length_natCellEncode Wmax p_m.length) (length_walkVertexBits n p_m.length p_m.vertices)
        (length_walkTimeBits L p_m.length p_m.times)
      have hp_lt_Wmax : p_m.length < Wmax := by
        have h1 : m * (Δ + t + 1) ≤ ρ * (Δ + t + 1) :=
          Nat.mul_le_mul_right _ (Nat.le_of_lt hm)
        omega
      have hcurrV : natArrayRead (subBits 0 n (fn m)) n 0 = u_m.1 := by
        rw [hS0, natArrayRead_natCellEncode_zero]; exact min_eq_left (Nat.le_of_lt u_m.2)
      have hwLen : natArrayRead (subBits n Wmax (fn m)) Wmax 0 = p_m.length := by
        rw [hS1, natArrayRead_natCellEncode_zero]; exact min_eq_left (Nat.le_of_lt hp_lt_Wmax)
      have hwin_le : E.epochStart jm + Δ ≤ L :=
        le_trans (E.reposition_le jm) (E.epochEnd_le_lifetime jm)
      obtain ⟨w_rep₀⟩ := (I.2.window (E.epochStart jm) Δ hwin_le).isTemporallyConnected_iff.mp
        (hconn.window (E.epochStart jm) hwin_le) u_m (tour.vertex (tup jm))
      have hs_rep : foremostSuccessBool I (E.epochStart jm) Δ u_m.1 (tour.vertex (tup jm)).1 =
          true :=
        (foremostSuccessBool_eq_true_iff I hwin_le u_m (tour.vertex (tup jm))).mpr ⟨w_rep₀⟩
      obtain ⟨w_rep, hrLen, hrVert, hrTime⟩ :=
        foremostWalk_spec I hwin_le u_m (tour.vertex (tup jm)) hs_rep
      let p_rep := w_rep.liftWindow hwin_le
      have hlt₁ : ∀ (k₁ : Fin p_m.length) (k₂ : Fin p_rep.length),
          p_m.times k₁ < p_rep.times k₂ := fun k₁ k₂ ↦ by
        rcases htimes_m k₁ with ⟨j, hj_lt, hj_time⟩
        have hend_le : E.epochEnd j ≤ E.epochStart jm := E.epochEnd_le_next hj_lt
        have hrep_ge : E.epochStart jm ≤ (p_rep.times k₂).1 :=
          TemporalWalk.liftWindow_times_ge hwin_le w_rep k₂
        change (p_m.times k₁).1 < (p_rep.times k₂).1; omega
      let p₁ := p_m.append p_rep hlt₁
      have hsnaps : ∀ s : Fin t,
          natArrayRead (epochSnapBits I treeBits k Δ t m) (L + 1) s.1 =
            (E.roundaboutSnaps jm s).1 := fun s ↦ by
        rw [epochSnapBits_def, ← flatMap_finRange_eq_range,
          natArrayRead_flatMap_natCellEncode (fun s' : Fin t ↦
            greedyEpochSnap I treeBits k Δ t m s'.1) s, ← hE_snap jm s]
        exact min_eq_left (Nat.le_trans (Nat.le_of_lt (E.roundaboutSnaps jm s).2) (Nat.le_succ _))
      obtain ⟨p_sim, hsLen, hsVert, hsTime, hsim_times, hsim_vis⟩ :=
        simAgentWalk_spec I tourBits (epochSnapBits I treeBits k Δ t m) hn tour htour
          (E.roundaboutSnaps jm) (E.roundaboutSnaps_strictMono jm) hsnaps (tup jm)
      have hlt₂ : ∀ (k₁ : Fin p₁.length) (k₂ : Fin p_sim.length),
          p₁.times k₁ < p_sim.times k₂ := fun k₁ k₂ ↦ by
        rcases hsim_times k₂ with ⟨s, hs_eq⟩
        have hsim_ge : E.epochStart jm + Δ ≤ (p_sim.times k₂).1 := by
          rw [hs_eq]; exact E.roundaboutSnaps_ge jm s
        have hp₁_lt : (p₁.times k₁).1 < E.epochStart jm + Δ := by
          rcases TemporalWalk.append_times_mem p_m p_rep hlt₁ k₁ with ⟨i₁, hi₁⟩ | ⟨j₁, hj₁⟩
          · rcases htimes_m i₁ with ⟨j, hj_lt, hj_time⟩
            have := E.epochEnd_le_next (show j < jm from hj_lt); rw [hi₁]; omega
          · rw [hj₁]; exact TemporalWalk.liftWindow_times_lt hwin_le w_rep j₁
        change (p₁.times k₁).1 < (p_sim.times k₂).1; omega
      let snap_jm : ℕ → SimpleGraph (Fin n) :=
        fun s ↦ if hs : s < t then I.2.snapshot (E.roundaboutSnaps jm ⟨s, hs⟩) else ⊥
      have hsnap_eq : snap_jm = epochSnap E jm := funext fun s ↦ (epochSnap_def E jm s).symm
      let u_next := tour.vertex (agentState tour snap_jm (tup jm) t)
      let p_next := p₁.append p_sim hlt₂
      have hrLen_le : w_rep.length ≤ Δ := by simpa using w_rep.length_le_lifetime
      have hsLen_le : p_sim.length ≤ t := by
        let g : Fin p_sim.length → Fin t := fun r ↦ (hsim_times r).choose
        have hg : Function.Injective g := fun a b hab ↦ p_sim.times_strictMono.injective <|
          (hsim_times a).choose_spec.trans
            ((congrArg (E.roundaboutSnaps jm) hab).trans (hsim_times b).choose_spec.symm)
        simpa using Fintype.card_le_of_injective g hg
      have hlen_next : p_next.length = p_m.length + w_rep.length + p_sim.length := by
        change (p_m.length + (w_rep.liftWindow hwin_le).length) + p_sim.length = _
        simp only [TemporalWalk.liftWindow_length]
      refine ⟨u_next, p_next, ?_, fun r ↦ ?_, fun j hj q hq ↦ ?_, ?_⟩
      · calc p_next.length
          _ = p_m.length + w_rep.length + p_sim.length := hlen_next
          _ ≤ m * (Δ + t + 1) + Δ + t := by omega
          _ ≤ (m + 1) * (Δ + t + 1) := by rw [Nat.add_one_mul]; omega
      · rcases TemporalWalk.append_times_mem p₁ p_sim hlt₂ r with ⟨i₁, hi₁⟩ | ⟨j₁, hj₁⟩
        · rcases TemporalWalk.append_times_mem p_m p_rep hlt₁ i₁ with ⟨i₀, hi₀⟩ | ⟨j₀, hj₀⟩
          · rcases htimes_m i₀ with ⟨j, hj_lt, hj_time⟩
            refine ⟨j, lt_trans hj_lt (Nat.lt_succ_self m), ?_⟩
            dsimp [p_next]; rw [hi₁, hi₀]; exact hj_time
          · refine ⟨jm, Nat.lt_succ_self m, ?_⟩
            have hrep_lt : (p_rep.times j₀).1 < E.epochStart jm + Δ :=
              TemporalWalk.liftWindow_times_lt hwin_le w_rep j₀
            have := E.reposition_le jm; have := congrArg Fin.val (hi₁.trans hj₀)
            dsimp [p_next]; omega
        · rcases hsim_times j₁ with ⟨s, hs_eq⟩
          refine ⟨jm, Nat.lt_succ_self m, ?_⟩
          have := E.roundaboutSnaps_lt jm s; have := congrArg Fin.val (hj₁.trans hs_eq)
          dsimp [p_next]; omega
      · by_cases hjm : j.1 < m
        · exact TemporalWalk.visitedSet_subset_append_left p₁ p_sim hlt₂
            (TemporalWalk.visitedSet_subset_append_left p_m p_rep hlt₁ (hvis_m j hjm q hq))
        · have hjeq : j = jm := Fin.ext (by change j.1 = m; omega)
          subst hjeq
          refine TemporalWalk.visitedSet_subset_append_right p₁ p_sim hlt₂ (hsim_vis q ?_)
          rw [epochVisitedStates_def, ← hsnap_eq] at hq; exact hq
      · have hnewV : natArrayRead (subBits (p_sim.length * n) n
            (walkVertexBits n p_sim.length p_sim.vertices)) n 0 = u_next.1 :=
          natArrayRead_last_walkVertexBits p_sim
        have hV1 : walkVertexBits n p₁.length p₁.vertices =
            walkVertexBits n p_m.length p_m.vertices ++
              subBits n (w_rep.length * n) (walkVertexBits n w_rep.length w_rep.vertices) := by
          rw [walkVertexBits_append p_m p_rep hlt₁]; rfl
        have hV2 : walkVertexBits n p_next.length p_next.vertices =
            walkVertexBits n p₁.length p₁.vertices ++
              subBits n (p_sim.length * n) (walkVertexBits n p_sim.length p_sim.vertices) :=
          walkVertexBits_append p₁ p_sim hlt₂
        have hT1 : walkTimeBits I.2.lifetime p₁.length p₁.times =
            walkTimeBits I.2.lifetime p_m.length p_m.times ++
              walkTimeBits I.2.lifetime w_rep.length (w_rep.liftWindow hwin_le).times :=
          walkTimeBits_append p_m p_rep hlt₁
        have hT2 : walkTimeBits I.2.lifetime p_next.length p_next.times =
            walkTimeBits I.2.lifetime p₁.length p₁.times ++
              walkTimeBits I.2.lifetime p_sim.length p_sim.times :=
          walkTimeBits_append p₁ p_sim hlt₂
        change iterUnary assembleWalkStep assembleWalkInit inp (m + 1) = _
        rw [iterUnary_succ]; dsimp only [assembleWalkStep, wI, wTree, wTour, wK, wDelta, wT, wRho,
          wTup, inp]
        change natCellEncode n (natArrayRead (subBits
              (simAgentWalkLen I tourBits (epochSnapBits I treeBits k Δ t m) t
                (natArrayRead tupArr (2 * (I.1 - 1)) m) * n) n
              (simAgentWalkVertBits I tourBits (epochSnapBits I treeBits k Δ t m) t
                (natArrayRead tupArr (2 * (I.1 - 1)) m))) n 0) ++
            natCellEncode Wmax (natArrayRead (subBits n Wmax (fn m)) Wmax 0 +
              foremostWalkLen I (greedyEpochStart I treeBits k Δ t m) Δ
                (natArrayRead (subBits 0 n (fn m)) n 0)
                (natArrayRead tourBits n (natArrayRead tupArr (2 * (I.1 - 1)) m)) +
              simAgentWalkLen I tourBits (epochSnapBits I treeBits k Δ t m) t
                (natArrayRead tupArr (2 * (I.1 - 1)) m)) ++
            (subBits (n + Wmax) ((natArrayRead (subBits n Wmax (fn m)) Wmax 0 + 1) * n) (fn m) ++
              subBits n (foremostWalkLen I (greedyEpochStart I treeBits k Δ t m) Δ
                (natArrayRead (subBits 0 n (fn m)) n 0)
                (natArrayRead tourBits n (natArrayRead tupArr (2 * (I.1 - 1)) m)) * n)
                (foremostWalkVertBits I (greedyEpochStart I treeBits k Δ t m) Δ
                  (natArrayRead (subBits 0 n (fn m)) n 0)
                  (natArrayRead tourBits n (natArrayRead tupArr (2 * (I.1 - 1)) m))) ++
              subBits n (simAgentWalkLen I tourBits (epochSnapBits I treeBits k Δ t m) t
                (natArrayRead tupArr (2 * (I.1 - 1)) m) * n)
                (simAgentWalkVertBits I tourBits (epochSnapBits I treeBits k Δ t m) t
                  (natArrayRead tupArr (2 * (I.1 - 1)) m))) ++
            (subBits (n + Wmax + (natArrayRead (subBits n Wmax (fn m)) Wmax 0 + 1) * n)
                (natArrayRead (subBits n Wmax (fn m)) Wmax 0 * L) (fn m) ++
              foremostWalkTimeBits I (greedyEpochStart I treeBits k Δ t m) Δ
                (natArrayRead (subBits 0 n (fn m)) n 0)
                (natArrayRead tourBits n (natArrayRead tupArr (2 * (I.1 - 1)) m)) ++
              simAgentWalkTimeBits I tourBits (epochSnapBits I treeBits k Δ t m) t
                (natArrayRead tupArr (2 * (I.1 - 1)) m)) = _
        dsimp only [L] at hS3 ⊢
        rw [hcurrV, hwLen, hS2, hS3, ← hE_start jm, htup jm, ← htour (tup jm), ← hrLen, ← hrVert,
          ← hrTime, ← hsLen, ← hsVert, ← hsTime, hnewV, ← hlen_next, ← hV1, ← hV2, ← hT1, ← hT2]
  obtain ⟨u, p, hlen_ρ, _, hvis_ρ, hfn_ρ⟩ := hinv ρ le_rfl
  have hvis : p.visitedSet = Set.univ := by
    ext x; simp only [Set.mem_univ, iff_true]
    obtain ⟨q, rfl⟩ := tour.surjective x
    have hq : q ∈ Finset.univ.biUnion (fun j : Fin ρ ↦ epochVisitedStates E tour j (tup j)) := by
      rw [hcov]; exact Finset.mem_univ q
    rcases Finset.mem_biUnion.mp hq with ⟨j, _, hqj⟩
    exact hvis_ρ j j.2 q hqj
  obtain ⟨hF0, hF1, hF2, hF3⟩ := subBits_four hfn_ρ (length_natCellEncode n u.1)
    (length_natCellEncode Wmax p.length) (length_walkVertexBits n p.length p.vertices)
    (length_walkTimeBits L p.length p.times)
  have hfin_eq : assembleWalkFinal I treeBits tourBits k Δ t ρ tupArr v.1 = fn ρ := rfl
  have hendV : assembleWalkEndVert I treeBits tourBits k Δ t ρ tupArr v.1 = u.1 := by
    rw [assembleWalkEndVert_def, hfin_eq, hF0, natArrayRead_natCellEncode_zero]
    exact min_eq_left (Nat.le_of_lt u.2)
  have hlen : assembleWalkLen I treeBits tourBits k Δ t ρ tupArr v.1 = p.length := by
    rw [assembleWalkLen_def, hfin_eq]
    change natArrayRead (subBits n Wmax (fn ρ)) Wmax 0 = p.length
    rw [hF1, natArrayRead_natCellEncode_zero]; exact min_eq_left (by omega)
  have hverts : assembleWalkVertBits I treeBits tourBits k Δ t ρ tupArr v.1 =
      walkVertexBits n p.length p.vertices := by
    rw [assembleWalkVertBits_def, hlen, hfin_eq]; exact hF2
  have htimes : assembleWalkTimeBits I treeBits tourBits k Δ t ρ tupArr v.1 =
      walkTimeBits L p.length p.times := by
    rw [assembleWalkTimeBits_def, hlen, hfin_eq]; exact hF3
  exact ⟨u, p, hvis, hendV.symm, hlen.symm, hverts.symm, htimes.symm⟩

end Papers.arxiv_2605_15833
