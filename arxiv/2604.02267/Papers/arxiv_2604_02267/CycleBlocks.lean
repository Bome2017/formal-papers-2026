module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gülnaz Boruzanlı Ekinci, Csilla Bujtás,
   Didem Gözüpek, Aslıhan Gür, "S-packing chromatic critical paths and cycles",
   arXiv:2604.02267, https://arxiv.org/abs/2604.02267. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2604_02267.Defs

/-!
# Cyclic Word and Block-Concatenation Coloring Builders

Reusable cyclic word and block-concatenation $S$-packing coloring builders for cycles `C_n`,
together with the single-vertex color-increment lift `isSPackingColorable_cycleGraph_succ`,
used across Section 4 of *S-packing chromatic critical paths and cycles* (`arXiv:2604.02267`).

## Main declarations

* `wordColor`, `isSPackingColoring_cycleGraph_of_list_le`: explicit word-coloring builder.
* `BlockInternalOK`, `BlockPairOK`, `isSPackingColoring_cycleGraph_of_blocks`: block-concatenation
  coloring engine for cyclic words of arbitrary length.
* `isSPackingColorable_cycleGraph_succ`: inserting one fresh-colored vertex lifts a
  `k`-coloring of `C_m` to a `(k + 1)`-coloring of `C_{m + 1}`.

## Source correspondence

Supporting coloring infrastructure for Section 4 (`\\label{thm-4.1}`, `\\label{thm-4.2}`,
`\\label{thm-4.3}`) of `S-critical-A.tex` (`arXiv:2604.02267`).
-/

public section

namespace Papers.arxiv_2604_02267

open SimpleGraph

/-! ### 1. Cyclic Word and Block-Concatenation Coloring Helpers -/

section BlockColoring

/-- Coloring of `Fin w.length` induced by indexing into a list `w : List (Fin k)`. -/
def wordColor {k : ℕ} (w : List (Fin k)) (i : Fin w.length) : Fin k :=
  w[i.val]

/-- Definitional expansion of `wordColor`. -/
theorem wordColor_def {k : ℕ} (w : List (Fin k)) :
    wordColor w = fun i : Fin w.length ↦ w[i.val] := by rfl

/-- Pointwise evaluation of `wordColor`. -/
@[simp, grind =]
theorem wordColor_apply {k : ℕ} (w : List (Fin k)) (i : Fin w.length) :
    wordColor w i = w[i.val] := by rfl

private lemma two_le_count_of_lt {α : Type*} [BEq α] [LawfulBEq α] :
    ∀ (w : List α) {i j : ℕ} (hi : i < w.length) (hj : j < w.length) (_hij : i < j)
      {c : α}, w[i] = c → w[j] = c → 2 ≤ w.count c
  | [], _, _, hi, _, _, _, _, _ => by simp at hi
  | a :: t, 0, j + 1, _, hj, _, c, ha, hjc => by
    simp only [List.getElem_cons_zero] at ha
    simp only [List.getElem_cons_succ] at hjc
    simp only [List.count_cons, ha, beq_self_eq_true, ↓reduceIte]
    have h1 : 1 ≤ t.count c := List.count_pos_iff.mpr (hjc ▸ List.getElem_mem (by simpa using hj))
    omega
  | _ :: t, i + 1, j + 1, hi, hj, hij, c, hic, hjc => by
    have ht := two_le_count_of_lt t (by simpa using hi) (by simpa using hj) (by omega) hic hjc
    rw [List.count_cons]
    omega

/-- A list `w : List (Fin k)` induces an $S$-packing coloring of `cycleGraph w.length` if
each color `c` either occurs at most once in `w` or satisfies `S c.val ≤ b c` and the cyclic
distance bound `b` on `w`. -/
theorem isSPackingColoring_cycleGraph_of_list_le {k : ℕ} {S : PackingSequence}
    (b : Fin k → ℕ) (w : List (Fin k))
    (hb : ∀ c : Fin k, S c.val ≤ b c ∨ w.count c ≤ 1)
    (hw : ∀ i j : Fin w.length, i < j → w[i.val] = w[j.val] →
      b w[i.val] < min (j.val - i.val) (w.length - (j.val - i.val))) :
    (cycleGraph w.length).IsSPackingColoring S (wordColor w) := by
  rw [isSPackingColoring_cycleGraph_lt_iff]
  intro u v huv heq
  simp only [wordColor_apply] at heq ⊢
  rcases hb w[u.val] with hle | hcnt
  · exact lt_of_le_of_lt hle (hw u v huv heq)
  · have h2 := two_le_count_of_lt w u.isLt v.isLt huv rfl heq.symm
    omega

/-- Intra-block $S$-packing distance condition with respect to a distance bound `b : Fin k → ℕ`. -/
def BlockInternalOK {k : ℕ} (b : Fin k → ℕ) (B : List (Fin k)) : Prop :=
  0 < B.length ∧
    ∀ i j : Fin B.length, i < j → B[i.val] = B[j.val] → b B[i.val] < j.val - i.val

/-- Definitional expansion of `BlockInternalOK`. -/
theorem blockInternalOK_def {k : ℕ} (b : Fin k → ℕ) (B : List (Fin k)) :
    BlockInternalOK b B =
      (0 < B.length ∧
        ∀ i j : Fin B.length, i < j → B[i.val] = B[j.val] → b B[i.val] < j.val - i.val) := by
  rfl

/-- Equivalence for `BlockInternalOK`. -/
@[simp, grind =]
theorem blockInternalOK_iff {k : ℕ} (b : Fin k → ℕ) (B : List (Fin k)) :
    BlockInternalOK b B ↔
      0 < B.length ∧
        ∀ i j : Fin B.length, i < j → B[i.val] = B[j.val] → b B[i.val] < j.val - i.val := by
  rfl

instance {k : ℕ} (b : Fin k → ℕ) (B : List (Fin k)) : Decidable (BlockInternalOK b B) :=
  decidable_of_iff' _ (blockInternalOK_iff b B)

/-- Inter-block distance compatibility from block `B₁` immediately preceding `B₂`. -/
def BlockPairOK {k : ℕ} (b : Fin k → ℕ) (B₁ B₂ : List (Fin k)) : Prop :=
  ∀ i : Fin B₁.length, ∀ j : Fin B₂.length, B₁[i.val] = B₂[j.val] →
    b B₁[i.val] < (B₁.length - i.val) + j.val

/-- Definitional expansion of `BlockPairOK`. -/
theorem blockPairOK_def {k : ℕ} (b : Fin k → ℕ) (B₁ B₂ : List (Fin k)) :
    BlockPairOK b B₁ B₂ =
      (∀ i : Fin B₁.length, ∀ j : Fin B₂.length, B₁[i.val] = B₂[j.val] →
        b B₁[i.val] < (B₁.length - i.val) + j.val) := by
  rfl

/-- Equivalence for `BlockPairOK`. -/
@[simp, grind =]
theorem blockPairOK_iff {k : ℕ} (b : Fin k → ℕ) (B₁ B₂ : List (Fin k)) :
    BlockPairOK b B₁ B₂ ↔
      ∀ i : Fin B₁.length, ∀ j : Fin B₂.length, B₁[i.val] = B₂[j.val] →
        b B₁[i.val] < (B₁.length - i.val) + j.val := by
  rfl

instance {k : ℕ} (b : Fin k → ℕ) (B₁ B₂ : List (Fin k)) : Decidable (BlockPairOK b B₁ B₂) :=
  decidable_of_iff' _ (blockPairOK_iff b B₁ B₂)

private def prefixLen {α : Type*} : List (List α) → ℕ → ℕ
  | [], _ => 0
  | _, 0 => 0
  | B :: bs, r + 1 => B.length + prefixLen bs r

private lemma prefixLen_zero {α : Type*} (bs : List (List α)) : prefixLen bs 0 = 0 := by
  cases bs <;> rfl

private lemma prefixLen_eq_flatten_length {α : Type*} (bs : List (List α)) :
    prefixLen bs bs.length = bs.flatten.length := by
  induction bs with
  | nil => rfl
  | cons B bs ih => simp [prefixLen, List.length_flatten, ih]

private lemma prefixLen_succ {α : Type*} :
    ∀ (bs : List (List α)) (r : ℕ) (hr : r < bs.length),
      prefixLen bs (r + 1) = prefixLen bs r + bs[r].length
  | [], _, hr => by simp at hr
  | B :: bs, 0, _ => by simp [prefixLen, prefixLen_zero]
  | B :: bs, r + 1, hr => by
    have ih := prefixLen_succ bs r (by simpa using hr)
    simp only [prefixLen, List.getElem_cons_succ]
    omega

private lemma prefixLen_mono {α : Type*} :
    ∀ (bs : List (List α)) {r s : ℕ}, r ≤ s → s ≤ bs.length → prefixLen bs r ≤ prefixLen bs s
  | [], _, _, _, _ => by simp [prefixLen]
  | _ :: _, 0, _, _, _ => by simp [prefixLen_zero]
  | _ :: bs, r + 1, s + 1, hrs, hs => by
    simp only [prefixLen]
    have ih := prefixLen_mono bs (Nat.le_of_succ_le_succ hrs) (Nat.le_of_succ_le_succ hs)
    omega

private lemma flatten_index_decomp {α : Type*} :
    ∀ (bs : List (List α)) {x : ℕ} (hx : x < bs.flatten.length),
      ∃ (r : Fin bs.length) (p : Fin bs[r.val].length),
        x = prefixLen bs r.val + p.val ∧ bs.flatten[x] = bs[r.val][p.val]
  | [], _, hx => by simp at hx
  | B :: bs, x, hx => by
    rw [List.flatten_cons, List.length_append] at hx
    by_cases hxB : x < B.length
    · refine ⟨⟨0, by simp⟩, ⟨x, hxB⟩, by simp [prefixLen], ?_⟩
      simp [List.getElem_append_left hxB]
    · have hx' : x - B.length < bs.flatten.length := by omega
      obtain ⟨r, p, hpos, hget⟩ := flatten_index_decomp bs hx'
      refine ⟨⟨r.val + 1, by simp⟩, p, ?_, ?_⟩
      · simp only [prefixLen]
        omega
      · simp only [List.flatten_cons, List.getElem_append_right (by omega : B.length ≤ x),
          List.getElem_cons_succ]
        exact hget

private lemma blockPairOK_of_eq {k : ℕ} {b : Fin k → ℕ} {B₁ B₂ B₂' : List (Fin k)}
    (hB : B₂ = B₂') (h : BlockPairOK b B₁ B₂) : BlockPairOK b B₁ B₂' :=
  hB ▸ h

private lemma list_getElem_congr {α : Type*} {L : List α} {i j : ℕ}
    (_hi : i < L.length) (_hj : j < L.length) (hij : i = j) : L[i] = L[j] := by
  subst hij
  rfl

/-- Block-concatenation theorem for cyclic $S$-packing colorings: if `2 ≤ bs.length`, every
block satisfies `BlockInternalOK b B`, cyclically adjacent blocks satisfy `BlockPairOK b`, and
each color `c` either occurs at most once in `bs.flatten` or satisfies `S c.val ≤ b c` and
`b c < B.length` for every `B ∈ bs`, then `wordColor bs.flatten` is an $S$-packing coloring of
`cycleGraph bs.flatten.length`. -/
theorem isSPackingColoring_cycleGraph_of_blocks {k : ℕ} {S : PackingSequence}
    (b : Fin k → ℕ) (bs : List (List (Fin k))) (hbs : 2 ≤ bs.length)
    (hc : ∀ c : Fin k, (S c.val ≤ b c ∧ ∀ B ∈ bs, b c < B.length) ∨ bs.flatten.count c ≤ 1)
    (hint : ∀ B ∈ bs, BlockInternalOK b B)
    (hpair : ∀ r : Fin bs.length,
      BlockPairOK b bs[r.val] (bs[(r.val + 1) % bs.length]'(Nat.mod_lt _ (by omega)))) :
    (cycleGraph bs.flatten.length).IsSPackingColoring S (wordColor bs.flatten) := by
  refine isSPackingColoring_cycleGraph_of_list_le b bs.flatten
    (fun c ↦ (hc c).imp (fun h ↦ h.1) id) fun u v huv heq ↦ ?_
  have hcnt : 2 ≤ bs.flatten.count bs.flatten[u.val] :=
    two_le_count_of_lt bs.flatten u.isLt v.isLt huv rfl heq.symm
  have hbc : ∀ B ∈ bs, b bs.flatten[u.val] < B.length := by
    rcases hc bs.flatten[u.val] with h | h
    · exact h.2
    · omega
  obtain ⟨r, p, hu, hgetu⟩ := flatten_index_decomp bs u.isLt
  obtain ⟨s, q, hv, hgetv⟩ := flatten_index_decomp bs v.isLt
  have hrs : r.val ≤ s.val := by
    by_contra! hsr
    have h1 : prefixLen bs (s.val + 1) ≤ prefixLen bs r.val :=
      prefixLen_mono bs (by omega) r.isLt.le
    have h2 : v.val < prefixLen bs (s.val + 1) := by
      rw [prefixLen_succ bs s.val s.isLt]; omega
    omega
  have hpq_eq : bs[r.val][p.val] = bs[s.val][q.val] := by
    rw [← hgetu, ← hgetv, heq]
  have hcol_r : b bs[r.val][p.val] = b bs.flatten[u.val] := by rw [hgetu]
  refine lt_min ?_ ?_
  · rcases eq_or_lt_of_le hrs with hrs_eq | hrs_lt
    · obtain rfl : r = s := Fin.ext hrs_eq
      have hpq : p < q := by rw [Fin.lt_def]; omega
      have hOK := (hint bs[r.val] (List.getElem_mem r.isLt)).2 p q hpq hpq_eq
      rw [hcol_r] at hOK
      omega
    · have hsucc_le : prefixLen bs (r.val + 1) ≤ prefixLen bs s.val :=
        prefixLen_mono bs (by omega) s.isLt.le
      by_cases hnext : s.val = r.val + 1
      · have hmod : (r.val + 1) % bs.length = s.val := by
          rw [← hnext, Nat.mod_eq_of_lt s.isLt]
        have hP : BlockPairOK b bs[r.val] bs[s.val] :=
          blockPairOK_of_eq (list_getElem_congr (Nat.mod_lt _ (by omega)) s.isLt hmod) (hpair r)
        have hlt := hP p q hpq_eq
        rw [hcol_r] at hlt
        have hps := prefixLen_succ bs r.val r.isLt
        have hs_pref : prefixLen bs s.val = prefixLen bs (r.val + 1) :=
          congrArg (prefixLen bs) hnext
        rw [hs_pref, hps] at hv
        omega
      · have hle_mid : prefixLen bs (r.val + 1) + bs[r.val + 1].length ≤ prefixLen bs s.val := by
          rw [← prefixLen_succ bs (r.val + 1) (by omega)]
          exact prefixLen_mono bs (by omega) s.isLt.le
        have hb_mid := hbc bs[r.val + 1] (List.getElem_mem (by omega : r.val + 1 < bs.length))
        have hps := prefixLen_succ bs r.val r.isLt
        omega
  · have hlen := prefixLen_eq_flatten_length bs
    rcases eq_or_lt_of_le hrs with hrs_eq | hrs_lt
    · obtain rfl : r = s := Fin.ext hrs_eq
      have hps := prefixLen_succ bs r.val r.isLt
      have hle_tot : prefixLen bs (r.val + 1) ≤ bs.flatten.length := by
        rw [← hlen]; exact prefixLen_mono bs r.isLt le_rfl
      by_cases hlast : r.val + 1 < bs.length
      · have hle2 : prefixLen bs (r.val + 1) + bs[r.val + 1].length ≤ bs.flatten.length := by
          rw [← hlen, ← prefixLen_succ bs (r.val + 1) hlast]
          exact prefixLen_mono bs hlast le_rfl
        have hb_next := hbc bs[r.val + 1] (List.getElem_mem hlast)
        omega
      · have hr_pos : 0 < r.val := by omega
        have h0_le : bs[0].length ≤ prefixLen bs r.val := by
          have h01 : prefixLen bs 1 = bs[0].length := by
            rw [prefixLen_succ bs 0 (by omega), prefixLen_zero, zero_add]
          rw [← h01]
          exact prefixLen_mono bs hr_pos r.isLt.le
        have hb0 := hbc bs[0] (List.getElem_mem (by omega))
        omega
    · have hps_s := prefixLen_succ bs s.val s.isLt
      have hle_s : prefixLen bs (s.val + 1) ≤ bs.flatten.length := by
        rw [← hlen]; exact prefixLen_mono bs s.isLt le_rfl
      by_cases hwrap : r.val = 0 ∧ s.val + 1 = bs.length
      · obtain ⟨hr0, hs_last⟩ := hwrap
        have hmod : (s.val + 1) % bs.length = 0 := by rw [hs_last, Nat.mod_self]
        have hP : BlockPairOK b bs[s.val] bs[r.val] :=
          blockPairOK_of_eq (list_getElem_congr (Nat.mod_lt _ (by omega)) r.isLt
            (by rw [hmod, hr0])) (hpair s)
        have hlt := hP q p hpq_eq.symm
        have hcol_s : b bs[s.val][q.val] = b bs.flatten[u.val] := by
          rw [← hpq_eq, hgetu]
        rw [hcol_s] at hlt
        have hpref0 : prefixLen bs r.val = 0 := by rw [hr0, prefixLen_zero]
        have hpref_end : prefixLen bs (s.val + 1) = bs.flatten.length := by
          rw [hs_last, prefixLen_eq_flatten_length]
        omega
      · by_cases hs_last : s.val + 1 < bs.length
        · have hle2 : prefixLen bs (s.val + 1) + bs[s.val + 1].length ≤ bs.flatten.length := by
            rw [← hlen, ← prefixLen_succ bs (s.val + 1) hs_last]
            exact prefixLen_mono bs hs_last le_rfl
          have hb_next := hbc bs[s.val + 1] (List.getElem_mem hs_last)
          omega
        · have hr_pos : 0 < r.val := by omega
          have h0_le : bs[0].length ≤ prefixLen bs r.val := by
            have h01 : prefixLen bs 1 = bs[0].length := by
              rw [prefixLen_succ bs 0 (by omega), prefixLen_zero, zero_add]
            rw [← h01]
            exact prefixLen_mono bs hr_pos r.isLt.le
          have hb0 := hbc bs[0] (List.getElem_mem (by omega))
          omega

/-- Inserting one vertex with a fresh color `k` into an $S$-packing `k`-colored cycle `C_m`
(`1 ≤ m`) yields an $S$-packing `(k + 1)`-coloring of `C_{m + 1}` for any packing sequence `S`. -/
theorem isSPackingColorable_cycleGraph_succ {m k : ℕ} (_hm : 1 ≤ m) {S : PackingSequence}
    (h : (cycleGraph m).IsSPackingColorable S k) :
    (cycleGraph (m + 1)).IsSPackingColorable S (k + 1) := by
  obtain ⟨c, hc⟩ := isSPackingColorable_iff.mp h
  rw [isSPackingColorable_iff]
  refine ⟨fun i : Fin (m + 1) ↦
    if hi : i.val < m then Fin.castLE (Nat.le_succ k) (c ⟨i.val, hi⟩)
    else ⟨k, Nat.lt_succ_self k⟩, ?_⟩
  rw [isSPackingColoring_cycleGraph_lt_iff]
  intro u v huv heq
  by_cases hv : v.val < m
  · have hu : u.val < m := lt_trans huv hv
    simp only [hu, hv, ↓reduceDIte] at heq ⊢
    have hceq : c ⟨u.val, hu⟩ = c ⟨v.val, hv⟩ :=
      Fin.ext (by simpa [Fin.val_castLE] using congrArg Fin.val heq)
    have hdist := (isSPackingColoring_cycleGraph_lt_iff.mp hc) ⟨u.val, hu⟩ ⟨v.val, hv⟩ huv hceq
    simp only [Fin.val_castLE]
    dsimp at hdist ⊢
    omega
  · have hvm : v.val = m := by omega
    have hu : u.val < m := by omega
    simp only [hu, hv, ↓reduceDIte] at heq
    have hval := congrArg Fin.val heq
    simp only [Fin.val_castLE] at hval
    have hlt := (c ⟨u.val, hu⟩).isLt
    omega

end BlockColoring

end Papers.arxiv_2604_02267
