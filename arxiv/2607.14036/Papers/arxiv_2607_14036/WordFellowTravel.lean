module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Lucía Asencio-Martín and Paloma López-Larios,
"Groups with finitely many shortlex cones", arXiv:2607.14036 (v1),
https://arxiv.org/abs/2607.14036. Original paper copyright (c) 2026 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import PaperLib.GroupTheory.GeometricGroupTheory.FellowTraveller
public import Papers.arxiv_2607_14036.ShortlexCones

/-!
# Group Words, Cayley Walks, and Asynchronous Word Fellow Travelling

This module formalizes the group-word and Cayley-walk fellow-travelling framework of Section 3
(`sec_sl_fftp.tex`, lines 1–18) of Lucía Asencio-Martín and
Paloma López-Larios, *Groups with finitely many shortlex cones* (`arXiv:2607.14036v1`):

- **Word vertices, geodesic group words, and Cayley walks**: `wordVert`, `IsGeodesicGroupWord`,
  `mulCayley_adj_mul_symmGen`, `toMulCayleyWalk`, `isGeodesic_toMulCayleyWalk_iff`, and
  `exists_word_of_mulCayleyWalk`.
- **Asynchronous word fellow travelling**: `WordsAsyncFellowTravel` with word-length
  characterization `wordsAsyncFellowTravel_iff_wordLength_le`, Cayley walk equivalence
  `asyncFellowTravels_toMulCayleyWalk_iff`, equivalence/monotonicity calculus, concatenation and
  subword congruence (`WordsAsyncFellowTravel.append`, `.append_left`, `.append_right`,
  `.append_left_right`), formal inversion symmetry `WordsAsyncFellowTravel.map_symmGenInv_reverse`,
  trivial-letter deletion `wordsAsyncFellowTravel_delete_one`, and inverse-pair cancellation
  `wordsAsyncFellowTravel_cancel_pair`.

## Main declarations

- `Papers.arxiv_2607_14036.wordEval_replicate`, `Papers.arxiv_2607_14036.wordVert`,
  `Papers.arxiv_2607_14036.IsGeodesicGroupWord`,
  `Papers.arxiv_2607_14036.mulCayley_adj_mul_symmGen`,
  `Papers.arxiv_2607_14036.toMulCayleyWalk`,
  `Papers.arxiv_2607_14036.isGeodesic_toMulCayleyWalk_iff`,
  `Papers.arxiv_2607_14036.exists_word_of_mulCayleyWalk`.
- `Papers.arxiv_2607_14036.WordsAsyncFellowTravel`,
  `Papers.arxiv_2607_14036.wordsAsyncFellowTravel_iff_wordLength_le`,
  `Papers.arxiv_2607_14036.asyncFellowTravels_toMulCayleyWalk_iff`,
  `Papers.arxiv_2607_14036.WordsAsyncFellowTravel.refl`,
  `Papers.arxiv_2607_14036.WordsAsyncFellowTravel.symm`,
  `Papers.arxiv_2607_14036.WordsAsyncFellowTravel.trans`,
  `Papers.arxiv_2607_14036.WordsAsyncFellowTravel.mono`,
  `Papers.arxiv_2607_14036.WordsAsyncFellowTravel.append`,
  `Papers.arxiv_2607_14036.WordsAsyncFellowTravel.append_left`,
  `Papers.arxiv_2607_14036.WordsAsyncFellowTravel.append_right`,
  `Papers.arxiv_2607_14036.WordsAsyncFellowTravel.append_left_right`,
  `Papers.arxiv_2607_14036.WordsAsyncFellowTravel.map_symmGenInv_reverse`,
  `Papers.arxiv_2607_14036.wordsAsyncFellowTravel_delete_one`,
  `Papers.arxiv_2607_14036.wordsAsyncFellowTravel_cancel_pair`.

## Source correspondence

Corresponds to Section 3 (`sec_sl_fftp.tex`, lines 1–18):
- Definitions 3.1–3.3 and
  Cayley walk correspondence (`sec_sl_fftp.tex:6-18`): `wordVert`, `IsGeodesicGroupWord`,
  `toMulCayleyWalk`, `isGeodesic_toMulCayleyWalk_iff`, `exists_word_of_mulCayleyWalk`,
  `WordsAsyncFellowTravel`, `wordsAsyncFellowTravel_iff_wordLength_le`,
  `asyncFellowTravels_toMulCayleyWalk_iff`.
-/

@[expose] public section

namespace Papers.arxiv_2607_14036

open scoped Computability Pointwise

/-! ### 1. Word Vertices, Cayley Walks, and Geodesic Group Words -/

section WordVerticesAndWalks
variable {G : Type*} [Group G]

/-- Evaluating a repeated generator word `List.replicate n s` in `G` gives `(s : G) ^ n`. -/
@[simp, grind =] theorem wordEval_replicate {S : Set G} (n : ℕ) (s : ↥(S ∪ S⁻¹)) :
    wordEval (List.replicate n s) = (s : G) ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.replicate_succ, wordEval_cons, ih, pow_succ']

/-- The `i`-th vertex `g * wordEval (w.take i)` visited along `w ∈ (S ∪ S⁻¹)*` from basepoint `g`,
clamping to `g * wordEval w` when `w.length ≤ i`. -/
def wordVert {S : Set G} (g : G) (w : List ↥(S ∪ S⁻¹)) (i : ℕ) : G := g * wordEval (w.take i)

lemma wordVert_def {S : Set G} (g : G) (w : List ↥(S ∪ S⁻¹)) (i : ℕ) :
    wordVert g w i = g * wordEval (w.take i) := rfl

@[simp, grind =] lemma wordVert_zero {S : Set G} (g : G) (w : List ↥(S ∪ S⁻¹)) :
    wordVert g w 0 = g := by simp [wordVert_def]

@[simp, grind =] lemma wordVert_nil {S : Set G} (g : G) (i : ℕ) :
    wordVert g ([] : List ↥(S ∪ S⁻¹)) i = g := by simp [wordVert_def]

lemma wordVert_one {S : Set G} (w : List ↥(S ∪ S⁻¹)) (i : ℕ) :
    wordVert 1 w i = wordEval (w.take i) := by simp [wordVert_def]

@[simp, grind =] lemma wordVert_cons_succ {S : Set G} (g : G) (s : ↥(S ∪ S⁻¹))
    (w : List ↥(S ∪ S⁻¹)) (i : ℕ) :
    wordVert g (s :: w) (i + 1) = wordVert (g * (s : G)) w i := by simp [wordVert_def, mul_assoc]

/-- At index `w.length`, `wordVert g w w.length` reaches the endpoint `g * wordEval w`. -/
@[simp, grind =] theorem wordVert_length {S : Set G} (g : G) (w : List ↥(S ∪ S⁻¹)) :
    wordVert g w w.length = g * wordEval w := by simp [wordVert_def]

/-- For `w.length ≤ i`, `wordVert g w i` equals the terminal vertex `g * wordEval w`. -/
theorem wordVert_of_length_le {S : Set G} (g : G) {w : List ↥(S ∪ S⁻¹)} {i : ℕ}
    (hi : w.length ≤ i) : wordVert g w i = g * wordEval w := by
  rw [wordVert_def, List.take_of_length_le hi]

/-- Left-equivariance of `wordVert` under multiplication in `G`. -/
theorem wordVert_mul_left {S : Set G} (g h : G) (w : List ↥(S ∪ S⁻¹)) (i : ℕ) :
    wordVert (g * h) w i = g * wordVert h w i := by simp [wordVert_def, mul_assoc]

/-- Expresses `wordVert g w i` as left-translation of `wordVert 1 w i` by `g`. -/
theorem wordVert_eq_mul_wordVert_one {S : Set G} (g : G) (w : List ↥(S ∪ S⁻¹)) (i : ℕ) :
    wordVert g w i = g * wordVert 1 w i := by simp [wordVert_def]

/-- Stepping from index `i` to `i + 1` (`i < w.length`) multiplies `wordVert g w i` on the
right by `(w[i] : G)`. -/
theorem wordVert_succ_of_lt {S : Set G} (g : G) {w : List ↥(S ∪ S⁻¹)} {i : ℕ}
    (hi : i < w.length) : wordVert g w (i + 1) = wordVert g w i * (w[i] : G) := by
  induction w generalizing g i with
  | nil => simp at hi
  | cons s w ih =>
    cases i with
    | zero => simp
    | succ k =>
      rw [wordVert_cons_succ, wordVert_cons_succ, ih (g * (s : G)) (Nat.lt_of_succ_lt_succ hi)]
      rfl

/-- Prefix vertex formula along a concatenated word `u ++ v` for `i ≤ u.length`. -/
theorem wordVert_append_of_le {S : Set G} (g : G) {u : List ↥(S ∪ S⁻¹)}
    (v : List ↥(S ∪ S⁻¹)) {i : ℕ} (hi : i ≤ u.length) :
    wordVert g (u ++ v) i = wordVert g u i := by
  rw [wordVert_def, List.take_append, show i - u.length = 0 by omega, List.take_zero,
    List.append_nil, ← wordVert_def]

/-- Suffix vertex formula along a concatenated word `u ++ v` for `u.length ≤ i`. -/
theorem wordVert_append_of_ge {S : Set G} (g : G) (u v : List ↥(S ∪ S⁻¹)) {i : ℕ}
    (hi : u.length ≤ i) : wordVert g (u ++ v) i = wordVert (g * wordEval u) v (i - u.length) := by
  rw [wordVert_def, List.take_append, List.take_of_length_le hi, wordEval_append, ← mul_assoc,
    ← wordVert_def]

/-- Shifted suffix vertex formula along `u ++ v` at index `u.length + k`. -/
@[simp] theorem wordVert_append_add {S : Set G} (g : G) (u v : List ↥(S ∪ S⁻¹)) (k : ℕ) :
    wordVert g (u ++ v) (u.length + k) = wordVert (g * wordEval u) v k := by
  rw [wordVert_append_of_ge g u v (Nat.le_add_right _ _), Nat.add_sub_cancel_left]

/-- Piecewise formula for `wordVert` along a concatenated word `u ++ v`. -/
theorem wordVert_append {S : Set G} (g : G) (u v : List ↥(S ∪ S⁻¹)) (i : ℕ) :
    wordVert g (u ++ v) i =
      if i ≤ u.length then wordVert g u i else wordVert (g * wordEval u) v (i - u.length) := by
  split_ifs with hi
  · exact wordVert_append_of_le g v hi
  · exact wordVert_append_of_ge g u v (by omega)

/-- Vertex formula along a repeated generator word `List.replicate n s`. -/
theorem wordVert_replicate {S : Set G} (g : G) (s : ↥(S ∪ S⁻¹)) (n i : ℕ) :
    wordVert g (List.replicate n s) i = g * (s : G) ^ min i n := by
  rw [wordVert_def, List.take_replicate, wordEval_replicate]

/-- Vertex formula along the formal inverse word `(w.map symmGenInv).reverse` for `i ≤ w.length`. -/
theorem wordVert_map_symmGenInv_reverse {S : Set G} (g : G) (w : List ↥(S ∪ S⁻¹)) {i : ℕ}
    (hi : i ≤ w.length) :
    wordVert g (w.map symmGenInv).reverse i =
      g * (wordEval w)⁻¹ * wordVert 1 w (w.length - i) := by
  let a := w.take (w.length - i); let b := w.drop (w.length - i)
  have hw_eq : w = a ++ b := (List.take_append_drop (w.length - i) w).symm
  have hb_len : (b.map symmGenInv).reverse.length = i := by simp [b]; omega
  have hrev : (w.map symmGenInv).reverse =
      (b.map symmGenInv).reverse ++ (a.map symmGenInv).reverse := by
    conv_lhs => rw [hw_eq]
    rw [List.map_append, List.reverse_append]
  have htake : ((w.map symmGenInv).reverse).take i = (b.map symmGenInv).reverse := by
    rw [hrev, List.take_append, show i - (b.map symmGenInv).reverse.length = 0 by omega,
      List.take_zero, List.append_nil, List.take_of_length_le hb_len.le]
  have hprod : wordEval w = wordEval a * wordEval b := by
    conv_lhs => rw [hw_eq]
    exact wordEval_append a b
  rw [wordVert_def, htake, wordEval_map_symmGenInv_reverse, wordVert_one, hprod, mul_inv_rev]
  simp [a, mul_assoc]

/-- A word `w ∈ (S ∪ S⁻¹)*` is a geodesic group word over `S ⊆ G` if its length equals
`Group.wordLength S (wordEval w)`. -/
def IsGeodesicGroupWord (S : Set G) (w : List ↥(S ∪ S⁻¹)) : Prop :=
  w.length = Group.wordLength S (wordEval w)

lemma isGeodesicGroupWord_def (S : Set G) (w : List ↥(S ∪ S⁻¹)) :
    IsGeodesicGroupWord S w = (w.length = Group.wordLength S (wordEval w)) := rfl

@[simp, grind =] lemma isGeodesicGroupWord_iff {S : Set G} {w : List ↥(S ∪ S⁻¹)} :
    IsGeodesicGroupWord S w ↔ w.length = Group.wordLength S (wordEval w) := Iff.rfl

/-- No letter of a geodesic group word evaluates to `1 ∈ G`. -/
theorem IsGeodesicGroupWord.ne_one_of_mem {S : Set G} {w : List ↥(S ∪ S⁻¹)}
    (hw : IsGeodesicGroupWord S w) {s : ↥(S ∪ S⁻¹)} (hs : s ∈ w) : (s : G) ≠ 1 :=
  ne_one_of_mem_of_length_eq_wordLength hw hs

/-- Every word in `shortlexLanguage S` is a geodesic group word when `S` is a finite generating
set of `G`. -/
theorem IsGeodesicGroupWord.of_mem_shortlexLanguage {S : Set G} [LinearOrder ↥(S ∪ S⁻¹)]
    (hFin : S.Finite) (hGen : Subgroup.closure S = ⊤) {w : List ↥(S ∪ S⁻¹)}
    (hw : w ∈ shortlexLanguage S) : IsGeodesicGroupWord S w :=
  length_eq_wordLength_of_mem_shortlexLanguage hFin hGen hw

/-- For `s ∈ S ∪ S⁻¹` with `(s : G) ≠ 1` and `g ∈ G`, `g` and `g * s` are adjacent in
`SimpleGraph.mulCayley S`. -/
theorem mulCayley_adj_mul_symmGen {S : Set G} (g : G) {s : ↥(S ∪ S⁻¹)} (hs : (s : G) ≠ 1) :
    (SimpleGraph.mulCayley S).Adj g (g * (s : G)) := by
  rw [SimpleGraph.mulCayley_adj]
  refine ⟨fun h ↦ hs (mul_left_cancel (h.symm.trans (mul_one g).symm)), ?_⟩
  exact s.2.elim (fun hS ↦ Or.inl (by simpa using hS))
    (fun hinv ↦ Or.inr (by simpa using Set.mem_inv.mp hinv))

/-- Converts a loopless word `w ∈ (S ∪ S⁻¹)*` (`∀ s ∈ w, (s : G) ≠ 1`) into its combinatorial
walk in `SimpleGraph.mulCayley S` starting at `g` and ending at `g * wordEval w`. -/
def toMulCayleyWalk {S : Set G} (g : G) :
    (w : List ↥(S ∪ S⁻¹)) → (∀ s ∈ w, (s : G) ≠ 1) →
      (SimpleGraph.mulCayley S).Walk g (g * wordEval w)
  | [], _ => SimpleGraph.Walk.nil.copy rfl (by simp)
  | s :: w, hw =>
    (SimpleGraph.Walk.cons (mulCayley_adj_mul_symmGen g (hw s List.mem_cons_self))
      (toMulCayleyWalk (g * (s : G)) w (fun t ht ↦ hw t (List.mem_cons_of_mem s ht)))).copy
      rfl (by simp [mul_assoc])

/-- The walk `toMulCayleyWalk g w hw` has length `w.length`. -/
@[simp, grind =] theorem length_toMulCayleyWalk {S : Set G} (g : G) (w : List ↥(S ∪ S⁻¹))
    (hw : ∀ s ∈ w, (s : G) ≠ 1) : (toMulCayleyWalk g w hw).length = w.length := by
  induction w generalizing g with
  | nil =>
    rw [toMulCayleyWalk, SimpleGraph.Walk.length_copy, SimpleGraph.Walk.length_nil, List.length_nil]
  | cons s w ih =>
    rw [toMulCayleyWalk, SimpleGraph.Walk.length_copy, SimpleGraph.Walk.length_cons, ih,
      List.length_cons]

/-- The `i`-th vertex of `toMulCayleyWalk g w hw` is `wordVert g w i`. -/
@[simp, grind =] theorem getVert_toMulCayleyWalk {S : Set G} (g : G) (w : List ↥(S ∪ S⁻¹))
    (hw : ∀ s ∈ w, (s : G) ≠ 1) (i : ℕ) :
    (toMulCayleyWalk g w hw).getVert i = wordVert g w i := by
  induction w generalizing g i with
  | nil => rw [toMulCayleyWalk, SimpleGraph.Walk.getVert_copy, wordVert_nil]; cases i <;> rfl
  | cons s w ih =>
    cases i with
    | zero =>
      rw [toMulCayleyWalk, SimpleGraph.Walk.getVert_copy, SimpleGraph.Walk.getVert_zero,
        wordVert_zero]
    | succ k =>
      rw [toMulCayleyWalk, SimpleGraph.Walk.getVert_copy, SimpleGraph.Walk.getVert_cons_succ,
        ih, wordVert_cons_succ]

/-- When `⟨S⟩ = G`, `toMulCayleyWalk g w hw` is geodesic in `SimpleGraph.mulCayley S` iff `w`
satisfies `IsGeodesicGroupWord S w`. -/
theorem isGeodesic_toMulCayleyWalk_iff {S : Set G} (hGen : Subgroup.closure S = ⊤) (g : G)
    (w : List ↥(S ∪ S⁻¹)) (hw : ∀ s ∈ w, (s : G) ≠ 1) :
    (toMulCayleyWalk g w hw).IsGeodesic ↔ IsGeodesicGroupWord S w := by
  rw [SimpleGraph.Walk.isGeodesic_iff, length_toMulCayleyWalk,
    SimpleGraph.dist_mulCayley_eq_wordLength hGen, inv_mul_cancel_left, isGeodesicGroupWord_iff]

/-- Every walk `p` from `g` to `h` in `SimpleGraph.mulCayley S` comes from a loopless word `w`
of length `p.length` with `h = g * wordEval w` and `p.getVert i = wordVert g w i`. -/
theorem exists_word_of_mulCayleyWalk {S : Set G} {g h : G}
    (p : (SimpleGraph.mulCayley S).Walk g h) :
    ∃ (w : List ↥(S ∪ S⁻¹)), (∀ s ∈ w, (s : G) ≠ 1) ∧ w.length = p.length ∧
      h = g * wordEval w ∧ ∀ i : ℕ, p.getVert i = wordVert g w i := by
  induction p with
  | @nil u => exact ⟨[], by simp, rfl, by simp, fun i ↦ by cases i <;> simp⟩
  | @cons u m z hadj q ih =>
    rw [SimpleGraph.mulCayley_adj] at hadj; obtain ⟨hne, hmem_or⟩ := hadj
    have hs_ne : u⁻¹ * m ≠ 1 := mt inv_mul_eq_one.mp hne
    have hs_mem : u⁻¹ * m ∈ S ∪ S⁻¹ := hmem_or.elim Or.inl
      (fun hS' ↦ Or.inr (by simpa using Set.inv_mem_inv.mpr hS'))
    let s : ↥(S ∪ S⁻¹) := ⟨u⁻¹ * m, hs_mem⟩
    have hum : u * (s : G) = m := mul_inv_cancel_left u m
    obtain ⟨w', hw'_ne, hw'_len, hw'_eval, hw'_vert⟩ := ih
    refine ⟨s :: w', fun t ht ↦ (List.mem_cons.mp ht).elim (· ▸ hs_ne) (hw'_ne t),
      by simp [hw'_len], by rw [hw'_eval, wordEval_cons, ← mul_assoc, hum], fun i ↦ ?_⟩
    cases i with
    | zero => simp
    | succ k => rw [SimpleGraph.Walk.getVert_cons_succ, hw'_vert k, wordVert_cons_succ, hum]

end WordVerticesAndWalks

/-! ### 2. Asynchronous Fellow Travelling of Group Words -/

section WordsAsyncFellowTravel
variable {G : Type*} [Group G]

/-- Two group words `u, v ∈ (S ∪ S⁻¹)*` asynchronously `K`-fellow travel in
`SimpleGraph.mulCayley S` (from basepoint `1 ∈ G`) if there exist monotone reparametrizations
`f : Fin (u.length + 1) → Fin (v.length + 1)` and `g : Fin (v.length + 1) → Fin (u.length + 1)`
keeping corresponding prefix vertices within bounded walk distance `K`. -/
def WordsAsyncFellowTravel {S : Set G} (K : ℝ) (u v : List ↥(S ∪ S⁻¹)) : Prop :=
  ∃ (f : Fin (u.length + 1) → Fin (v.length + 1)) (g : Fin (v.length + 1) → Fin (u.length + 1)),
    Monotone f ∧ Monotone g ∧
      (∀ i : Fin (u.length + 1),
        (SimpleGraph.mulCayley S).WalkDistLe K (wordVert 1 u i.1) (wordVert 1 v (f i).1)) ∧
      (∀ j : Fin (v.length + 1),
        (SimpleGraph.mulCayley S).WalkDistLe K (wordVert 1 v j.1) (wordVert 1 u (g j).1))

lemma wordsAsyncFellowTravel_def {S : Set G} (K : ℝ) (u v : List ↥(S ∪ S⁻¹)) :
    WordsAsyncFellowTravel K u v =
      (∃ (f : Fin (u.length + 1) → Fin (v.length + 1))
        (g : Fin (v.length + 1) → Fin (u.length + 1)), Monotone f ∧ Monotone g ∧
          (∀ i : Fin (u.length + 1),
            (SimpleGraph.mulCayley S).WalkDistLe K (wordVert 1 u i.1) (wordVert 1 v (f i).1)) ∧
          (∀ j : Fin (v.length + 1),
            (SimpleGraph.mulCayley S).WalkDistLe K (wordVert 1 v j.1) (wordVert 1 u (g j).1))) :=
  rfl

@[grind =] lemma wordsAsyncFellowTravel_iff {S : Set G} {K : ℝ} {u v : List ↥(S ∪ S⁻¹)} :
    WordsAsyncFellowTravel K u v ↔
      ∃ (f : Fin (u.length + 1) → Fin (v.length + 1))
        (g : Fin (v.length + 1) → Fin (u.length + 1)), Monotone f ∧ Monotone g ∧
          (∀ i : Fin (u.length + 1),
            (SimpleGraph.mulCayley S).WalkDistLe K (wordVert 1 u i.1) (wordVert 1 v (f i).1)) ∧
          (∀ j : Fin (v.length + 1),
            (SimpleGraph.mulCayley S).WalkDistLe K (wordVert 1 v j.1) (wordVert 1 u (g j).1)) :=
  Iff.rfl

/-- When `⟨S⟩ = G`, asynchronous `K`-fellow travelling of words `u, v` is characterized directly
by group word lengths `(Group.wordLength S ((wordVert 1 u i)⁻¹ * wordVert 1 v (f i)) : ℝ) ≤ K`
and symmetrically along `g`. -/
theorem wordsAsyncFellowTravel_iff_wordLength_le {S : Set G} (hGen : Subgroup.closure S = ⊤)
    {K : ℝ} {u v : List ↥(S ∪ S⁻¹)} :
    WordsAsyncFellowTravel K u v ↔
      ∃ (f : Fin (u.length + 1) → Fin (v.length + 1))
        (g : Fin (v.length + 1) → Fin (u.length + 1)), Monotone f ∧ Monotone g ∧
          (∀ i : Fin (u.length + 1),
            (Group.wordLength S ((wordVert 1 u i.1)⁻¹ * wordVert 1 v (f i).1) : ℝ) ≤ K) ∧
          (∀ j : Fin (v.length + 1),
            (Group.wordLength S ((wordVert 1 v j.1)⁻¹ * wordVert 1 u (g j).1) : ℝ) ≤ K) := by
  simp_rw [wordsAsyncFellowTravel_iff, SimpleGraph.walkDistLe_mulCayley_iff_wordLength_le hGen]

/-- Transfers `SimpleGraph.Walk.AsyncFellowTravels` between any two `mulCayley S` walks from the
same basepoint `x` into `WordsAsyncFellowTravel` on their underlying words. -/
theorem wordsAsyncFellowTravel_of_walk {S : Set G} {K : ℝ} {x y₁ y₂ : G}
    {p : (SimpleGraph.mulCayley S).Walk x y₁} {q : (SimpleGraph.mulCayley S).Walk x y₂}
    {u v : List ↥(S ∪ S⁻¹)} (hu_len : u.length = p.length) (hv_len : v.length = q.length)
    (hu_vert : ∀ i : ℕ, p.getVert i = wordVert x u i)
    (hv_vert : ∀ j : ℕ, q.getVert j = wordVert x v j)
    (hft : p.AsyncFellowTravels K q) : WordsAsyncFellowTravel K u v := by
  obtain ⟨f₀, g₀, hf₀, hg₀, hpq₀, hqp₀⟩ := hft
  let eu : Fin (u.length + 1) ≃o Fin (p.length + 1) := Fin.castOrderIso (by rw [hu_len])
  let ev : Fin (v.length + 1) ≃o Fin (q.length + 1) := Fin.castOrderIso (by rw [hv_len])
  refine ⟨ev.symm ∘ f₀ ∘ eu, eu.symm ∘ g₀ ∘ ev,
    ev.symm.monotone.comp (hf₀.comp eu.monotone),
    eu.symm.monotone.comp (hg₀.comp ev.monotone), fun i ↦ ?_, fun j ↦ ?_⟩
  · have hi := hpq₀ (eu i); simp only [eu, ev, hu_vert, hv_vert] at hi ⊢
    rw [wordVert_eq_mul_wordVert_one x, wordVert_eq_mul_wordVert_one x] at hi
    exact ((SimpleGraph.mulCayleyMulLeftIso S x).walkDistLe_iff).mp hi
  · have hj := hqp₀ (ev j); simp only [eu, ev, hu_vert, hv_vert] at hj ⊢
    rw [wordVert_eq_mul_wordVert_one x, wordVert_eq_mul_wordVert_one x] at hj
    exact ((SimpleGraph.mulCayleyMulLeftIso S x).walkDistLe_iff).mp hj

/-- For loopless words `u, v ∈ (S ∪ S⁻¹)*` and any basepoint `x ∈ G`, their Cayley walks starting
at `x` asynchronously `K`-fellow travel in `SimpleGraph.mulCayley S` if and only if
`WordsAsyncFellowTravel K u v`. -/
@[simp] theorem asyncFellowTravels_toMulCayleyWalk_iff {S : Set G} {K : ℝ} (x : G)
    (u v : List ↥(S ∪ S⁻¹)) (hu : ∀ s ∈ u, (s : G) ≠ 1) (hv : ∀ s ∈ v, (s : G) ≠ 1) :
    (toMulCayleyWalk x u hu).AsyncFellowTravels K (toMulCayleyWalk x v hv) ↔
      WordsAsyncFellowTravel K u v := by
  refine ⟨wordsAsyncFellowTravel_of_walk (length_toMulCayleyWalk x u hu).symm
      (length_toMulCayleyWalk x v hv).symm (getVert_toMulCayleyWalk x u hu)
      (getVert_toMulCayleyWalk x v hv), fun ⟨f, g, hf, hg, huv, hvu⟩ ↦ ?_⟩
  let eu : Fin ((toMulCayleyWalk x u hu).length + 1) ≃o Fin (u.length + 1) :=
    Fin.castOrderIso (by rw [length_toMulCayleyWalk])
  let ev : Fin ((toMulCayleyWalk x v hv).length + 1) ≃o Fin (v.length + 1) :=
    Fin.castOrderIso (by rw [length_toMulCayleyWalk])
  refine ⟨ev.symm ∘ f ∘ eu, eu.symm ∘ g ∘ ev,
    ev.symm.monotone.comp (hf.comp eu.monotone),
    eu.symm.monotone.comp (hg.comp ev.monotone), fun i ↦ ?_, fun j ↦ ?_⟩
  · simp only [eu, ev, getVert_toMulCayleyWalk]
    rw [wordVert_eq_mul_wordVert_one x, wordVert_eq_mul_wordVert_one x]
    exact ((SimpleGraph.mulCayleyMulLeftIso S x).walkDistLe_iff).mpr (huv (eu i))
  · simp only [eu, ev, getVert_toMulCayleyWalk]
    rw [wordVert_eq_mul_wordVert_one x, wordVert_eq_mul_wordVert_one x]
    exact ((SimpleGraph.mulCayleyMulLeftIso S x).walkDistLe_iff).mpr (hvu (ev j))

/-- Asynchronous `K`-fellow travelling of words forces `0 ≤ K`. -/
lemma WordsAsyncFellowTravel.nonneg {S : Set G} {K : ℝ} {u v : List ↥(S ∪ S⁻¹)}
    (h : WordsAsyncFellowTravel K u v) : 0 ≤ K := by
  obtain ⟨_, _, _, _, hf, _⟩ := h; exact (hf 0).nonneg

/-- Reflexivity of `WordsAsyncFellowTravel` for `0 ≤ K`. -/
lemma WordsAsyncFellowTravel.refl {S : Set G} {K : ℝ} (hK : 0 ≤ K) (u : List ↥(S ∪ S⁻¹)) :
    WordsAsyncFellowTravel K u u :=
  ⟨id, id, monotone_id, monotone_id, fun i ↦ SimpleGraph.WalkDistLe.refl hK (wordVert 1 u i.1),
    fun j ↦ SimpleGraph.WalkDistLe.refl hK (wordVert 1 u j.1)⟩

/-- Symmetry of `WordsAsyncFellowTravel`. -/
lemma WordsAsyncFellowTravel.symm {S : Set G} {K : ℝ} {u v : List ↥(S ∪ S⁻¹)}
    (h : WordsAsyncFellowTravel K u v) : WordsAsyncFellowTravel K v u := by
  obtain ⟨f, g, hf, hg, huv, hvu⟩ := h; exact ⟨g, f, hg, hf, hvu, huv⟩

/-- Transitivity of `WordsAsyncFellowTravel` with additive constant `K₁ + K₂`. -/
lemma WordsAsyncFellowTravel.trans {S : Set G} {K₁ K₂ : ℝ} {u v w : List ↥(S ∪ S⁻¹)}
    (h₁ : WordsAsyncFellowTravel K₁ u v) (h₂ : WordsAsyncFellowTravel K₂ v w) :
    WordsAsyncFellowTravel (K₁ + K₂) u w := by
  obtain ⟨f₁, g₁, hf₁, hg₁, huv, hvu⟩ := h₁; obtain ⟨f₂, g₂, hf₂, hg₂, hvw, hwv⟩ := h₂
  exact ⟨f₂ ∘ f₁, g₁ ∘ g₂, hf₂.comp hf₁, hg₁.comp hg₂, fun i ↦ (huv i).trans (hvw (f₁ i)),
    fun k ↦ add_comm K₂ K₁ ▸ (hwv k).trans (hvu (g₂ k))⟩

/-- Monotonicity of `WordsAsyncFellowTravel` in the bound `K`. -/
lemma WordsAsyncFellowTravel.mono {S : Set G} {K₁ K₂ : ℝ} {u v : List ↥(S ∪ S⁻¹)}
    (h : WordsAsyncFellowTravel K₁ u v) (hK : K₁ ≤ K₂) : WordsAsyncFellowTravel K₂ u v := by
  obtain ⟨f, g, hf, hg, huv, hvu⟩ := h
  exact ⟨f, g, hf, hg, fun i ↦ (huv i).mono hK, fun j ↦ (hvu j).mono hK⟩

private def spliceWordReparam {a₁ b₁ a₂ b₂ : ℕ}
    (f₁ : Fin (a₁ + 1) → Fin (a₂ + 1)) (f₂ : Fin (b₁ + 1) → Fin (b₂ + 1))
    (i : Fin ((a₁ + b₁) + 1)) : Fin ((a₂ + b₂) + 1) :=
  if h : i.1 < a₁ then ⟨(f₁ ⟨i.1, Nat.lt_succ_of_lt h⟩).1, by omega⟩
  else ⟨a₂ + (f₂ ⟨i.1 - a₁, by omega⟩).1, by omega⟩

private lemma spliceWordReparam_mono {a₁ b₁ a₂ b₂ : ℕ}
    {f₁ : Fin (a₁ + 1) → Fin (a₂ + 1)} {f₂ : Fin (b₁ + 1) → Fin (b₂ + 1)}
    (hf₁ : Monotone f₁) (hf₂ : Monotone f₂) : Monotone (spliceWordReparam f₁ f₂) := by
  intro i j hij; have hij_val : i.1 ≤ j.1 := hij
  rw [Fin.le_iff_val_le_val]; simp only [spliceWordReparam]; split_ifs with hi hj
  · exact hf₁ hij_val
  · simp only; have := (f₁ ⟨i.1, Nat.lt_succ_of_lt hi⟩).2; omega
  · omega
  · simp only; exact Nat.add_le_add_left (hf₂ (Nat.sub_le_sub_right hij_val a₁)) a₂

private lemma spliceWordReparam_dist {S : Set G} {K : ℝ} {u₁ v₁ u₂ v₂ : List ↥(S ∪ S⁻¹)}
    (heval : wordEval u₁ = wordEval v₁)
    (f₁ : Fin (u₁.length + 1) → Fin (v₁.length + 1))
    (f₂ : Fin (u₂.length + 1) → Fin (v₂.length + 1))
    (hf₁ : Monotone f₁) (hf₂ : Monotone f₂)
    (h₁ : ∀ i : Fin (u₁.length + 1),
      (SimpleGraph.mulCayley S).WalkDistLe K (wordVert 1 u₁ i.1) (wordVert 1 v₁ (f₁ i).1))
    (h₂ : ∀ i : Fin (u₂.length + 1),
      (SimpleGraph.mulCayley S).WalkDistLe K (wordVert 1 u₂ i.1) (wordVert 1 v₂ (f₂ i).1)) :
    ∃ f : Fin ((u₁ ++ u₂).length + 1) → Fin ((v₁ ++ v₂).length + 1), Monotone f ∧
      ∀ i : Fin ((u₁ ++ u₂).length + 1),
        (SimpleGraph.mulCayley S).WalkDistLe K
          (wordVert 1 (u₁ ++ u₂) i.1) (wordVert 1 (v₁ ++ v₂) (f i).1) := by
  let eu : Fin ((u₁ ++ u₂).length + 1) ≃o Fin ((u₁.length + u₂.length) + 1) :=
    Fin.castOrderIso (by rw [List.length_append])
  let ev : Fin ((v₁ ++ v₂).length + 1) ≃o Fin ((v₁.length + v₂.length) + 1) :=
    Fin.castOrderIso (by rw [List.length_append])
  let F := spliceWordReparam f₁ f₂
  refine ⟨ev.symm ∘ F ∘ eu, ev.symm.monotone.comp ((spliceWordReparam_mono hf₁ hf₂).comp
    eu.monotone), fun i ↦ ?_⟩
  change (SimpleGraph.mulCayley S).WalkDistLe K
    (wordVert 1 (u₁ ++ u₂) i.1) (wordVert 1 (v₁ ++ v₂) (F (eu i)).1)
  by_cases hi : i.1 < u₁.length
  · have hFi : (F (eu i)).1 = (f₁ ⟨i.1, Nat.lt_succ_of_lt hi⟩).1 := by
      simp [F, spliceWordReparam, eu, hi]
    have hle := Nat.lt_succ_iff.mp (f₁ ⟨i.1, Nat.lt_succ_of_lt hi⟩).2
    rw [wordVert_append_of_le 1 u₂ hi.le, hFi, wordVert_append_of_le 1 v₂ hle]
    exact h₁ ⟨i.1, Nat.lt_succ_of_lt hi⟩
  · have hi_bound : i.1 < u₁.length + u₂.length + 1 := (eu i).2
    have hi_sub : i.1 - u₁.length < u₂.length + 1 := by omega
    have hFi : (F (eu i)).1 = v₁.length + (f₂ ⟨i.1 - u₁.length, hi_sub⟩).1 := by
      simp [F, spliceWordReparam, eu, hi]
    rw [wordVert_append_of_ge 1 u₁ u₂ (by omega), hFi, wordVert_append_add, one_mul, one_mul,
      ← heval, wordVert_eq_mul_wordVert_one (wordEval u₁),
      wordVert_eq_mul_wordVert_one (wordEval u₁)]
    exact ((SimpleGraph.mulCayleyMulLeftIso S (wordEval u₁)).walkDistLe_iff).mpr
      (h₂ ⟨i.1 - u₁.length, hi_sub⟩)

/-- Concatenation congruence for `WordsAsyncFellowTravel`: when `wordEval u₁ = wordEval v₁`,
`K`-fellow travelling of `(u₁, v₁)` and `(u₂, v₂)` implies `K`-fellow travelling of
`(u₁ ++ u₂, v₁ ++ v₂)`. -/
theorem WordsAsyncFellowTravel.append {S : Set G} {K : ℝ} {u₁ v₁ u₂ v₂ : List ↥(S ∪ S⁻¹)}
    (h₁ : WordsAsyncFellowTravel K u₁ v₁) (heval : wordEval u₁ = wordEval v₁)
    (h₂ : WordsAsyncFellowTravel K u₂ v₂) : WordsAsyncFellowTravel K (u₁ ++ u₂) (v₁ ++ v₂) := by
  obtain ⟨f₁, g₁, hf₁, hg₁, huv₁, hvu₁⟩ := h₁; obtain ⟨f₂, g₂, hf₂, hg₂, huv₂, hvu₂⟩ := h₂
  obtain ⟨F, hFm, hFd⟩ := spliceWordReparam_dist heval f₁ f₂ hf₁ hf₂ huv₁ huv₂
  obtain ⟨H, hHm, hHd⟩ := spliceWordReparam_dist heval.symm g₁ g₂ hg₁ hg₂ hvu₁ hvu₂
  exact ⟨F, H, hFm, hHm, hFd, hHd⟩

/-- Prepending any common prefix word `w` preserves `WordsAsyncFellowTravel`. -/
theorem WordsAsyncFellowTravel.append_left {S : Set G} {K : ℝ} (w : List ↥(S ∪ S⁻¹))
    {u v : List ↥(S ∪ S⁻¹)} (h : WordsAsyncFellowTravel K u v) :
    WordsAsyncFellowTravel K (w ++ u) (w ++ v) :=
  (WordsAsyncFellowTravel.refl h.nonneg w).append rfl h

/-- Appending any common suffix word `w` preserves `WordsAsyncFellowTravel` whenever `u` and
`v` evaluate to the same group element. -/
theorem WordsAsyncFellowTravel.append_right {S : Set G} {K : ℝ} {u v : List ↥(S ∪ S⁻¹)}
    (h : WordsAsyncFellowTravel K u v) (heval : wordEval u = wordEval v)
    (w : List ↥(S ∪ S⁻¹)) : WordsAsyncFellowTravel K (u ++ w) (v ++ w) :=
  h.append heval (WordsAsyncFellowTravel.refl h.nonneg w)

/-- Replacing an infix `u` by an equal-evaluating word `v` that `K`-fellow travels with `u` yields
a word `p ++ v ++ q` that `K`-fellow travels with `p ++ u ++ q`. -/
theorem WordsAsyncFellowTravel.append_left_right {S : Set G} {K : ℝ}
    (p : List ↥(S ∪ S⁻¹)) {u v : List ↥(S ∪ S⁻¹)} (h : WordsAsyncFellowTravel K u v)
    (heval : wordEval u = wordEval v) (q : List ↥(S ∪ S⁻¹)) :
    WordsAsyncFellowTravel K (p ++ u ++ q) (p ++ v ++ q) :=
  (h.append_left p).append_right (by rw [wordEval_append, wordEval_append, heval]) q

private lemma revReparam_dist {S : Set G} {K : ℝ} {u v : List ↥(S ∪ S⁻¹)}
    (heval : wordEval u = wordEval v) (f : Fin (u.length + 1) → Fin (v.length + 1))
    (hf : Monotone f)
    (huv : ∀ i : Fin (u.length + 1),
      (SimpleGraph.mulCayley S).WalkDistLe K (wordVert 1 u i.1) (wordVert 1 v (f i).1)) :
    ∃ F : Fin ((u.map symmGenInv).reverse.length + 1) →
        Fin ((v.map symmGenInv).reverse.length + 1), Monotone F ∧
      ∀ i, (SimpleGraph.mulCayley S).WalkDistLe K
        (wordVert 1 (u.map symmGenInv).reverse i.1)
        (wordVert 1 (v.map symmGenInv).reverse (F i).1) := by
  let eu : Fin ((u.map symmGenInv).reverse.length + 1) ≃o Fin (u.length + 1) :=
    Fin.castOrderIso (by simp)
  let ev : Fin ((v.map symmGenInv).reverse.length + 1) ≃o Fin (v.length + 1) :=
    Fin.castOrderIso (by simp)
  let revU : Fin (u.length + 1) → Fin (u.length + 1) := fun i ↦ ⟨u.length - i.1, by omega⟩
  let revV : Fin (v.length + 1) → Fin (v.length + 1) := fun j ↦ ⟨v.length - j.1, by omega⟩
  let F : Fin (u.length + 1) → Fin (v.length + 1) := fun i ↦ revV (f (revU i))
  have hFm : Monotone F := fun _ _ hi ↦
    Nat.sub_le_sub_left (hf (Nat.sub_le_sub_left hi u.length)) v.length
  refine ⟨ev.symm ∘ F ∘ eu, ev.symm.monotone.comp (hFm.comp eu.monotone), fun i ↦ ?_⟩
  have hi_le : i.1 ≤ u.length := Nat.lt_succ_iff.mp (eu i).2
  let i' : Fin (u.length + 1) := revU (eu i)
  have hFi_le : (F (eu i)).1 ≤ v.length := Nat.lt_succ_iff.mp (F (eu i)).2
  have hFi_sub : v.length - (F (eu i)).1 = (f i').1 := by
    have := (f i').2; change v.length - (v.length - (f i').1) = (f i').1; omega
  change (SimpleGraph.mulCayley S).WalkDistLe K (wordVert 1 (u.map symmGenInv).reverse i.1)
    (wordVert 1 (v.map symmGenInv).reverse (F (eu i)).1)
  rw [wordVert_map_symmGenInv_reverse 1 u hi_le,
    wordVert_map_symmGenInv_reverse 1 v hFi_le, one_mul, one_mul, ← heval, hFi_sub]
  exact ((SimpleGraph.mulCayleyMulLeftIso S (wordEval u)⁻¹).walkDistLe_iff).mpr (huv i')

/-- Formal word inversion `w ↦ (w.map symmGenInv).reverse` preserves `WordsAsyncFellowTravel`
for equal-evaluating words `u, v`. -/
theorem WordsAsyncFellowTravel.map_symmGenInv_reverse {S : Set G} {K : ℝ}
    {u v : List ↥(S ∪ S⁻¹)} (h : WordsAsyncFellowTravel K u v) (heval : wordEval u = wordEval v) :
    WordsAsyncFellowTravel K (u.map symmGenInv).reverse (v.map symmGenInv).reverse := by
  obtain ⟨f, g, hf, hg, huv, hvu⟩ := h
  obtain ⟨F, hFm, hFd⟩ := revReparam_dist heval f hf huv
  obtain ⟨H, hHm, hHd⟩ := revReparam_dist heval.symm g hg hvu
  exact ⟨F, H, hFm, hHm, hFd, hHd⟩

/-- A single trivial letter `[s]` (`(s : G) = 1`) asynchronously `0`-fellow travels with `[]`. -/
theorem wordsAsyncFellowTravel_singleton_nil_of_eq_one {S : Set G} {s : ↥(S ∪ S⁻¹)}
    (hs : (s : G) = 1) : WordsAsyncFellowTravel 0 [s] [] := by
  refine ⟨fun _ ↦ 0, fun _ ↦ 0, monotone_const, monotone_const, fun i ↦ ?_, fun _ ↦ ?_⟩
  · rcases i with ⟨_ | k, hk⟩
    · simp only [Fin.val_zero, wordVert_zero]; exact SimpleGraph.WalkDistLe.refl le_rfl (1 : G)
    · have hk0 : k = 0 := by simp at hk; omega
      subst hk0; simp only [Fin.val_zero, wordVert_cons_succ, wordVert_zero, one_mul, hs]
      exact SimpleGraph.WalkDistLe.refl le_rfl (1 : G)
  · simp only [Fin.val_zero, wordVert_nil, wordVert_zero]
    exact SimpleGraph.WalkDistLe.refl le_rfl (1 : G)

/-- Deleting a trivial letter `s` (`(s : G) = 1`) inside `u ++ [s] ++ v` asynchronously `0`-fellow
travels with `u ++ v`. -/
theorem wordsAsyncFellowTravel_delete_one {S : Set G} (u v : List ↥(S ∪ S⁻¹)) {s : ↥(S ∪ S⁻¹)}
    (hs : (s : G) = 1) : WordsAsyncFellowTravel 0 (u ++ [s] ++ v) (u ++ v) := by
  simpa using (wordsAsyncFellowTravel_singleton_nil_of_eq_one hs).append_left_right u
    (by simp [hs]) v

/-- An adjacent inverse pair `[s, t]` (`(s : G) * (t : G) = 1`) asynchronously `1`-fellow travels
with `[]`. -/
theorem wordsAsyncFellowTravel_pair_nil_of_mul_eq_one {S : Set G} {s t : ↥(S ∪ S⁻¹)}
    (hst : (s : G) * (t : G) = 1) : WordsAsyncFellowTravel 1 [s, t] [] := by
  refine ⟨fun _ ↦ 0, fun _ ↦ 0, monotone_const, monotone_const, fun i ↦ ?_, fun _ ↦ ?_⟩
  · rcases i with ⟨_ | _ | k, hk⟩
    · simp only [Fin.val_zero, wordVert_zero]; exact SimpleGraph.WalkDistLe.refl zero_le_one (1 : G)
    · simp only [Fin.val_zero, wordVert_cons_succ, wordVert_zero, one_mul]
      by_cases hs1 : (s : G) = 1
      · rw [hs1]; exact SimpleGraph.WalkDistLe.refl zero_le_one (1 : G)
      · have hadj := mulCayley_adj_mul_symmGen 1 hs1
        rw [one_mul] at hadj; exact SimpleGraph.WalkDistLe.of_adj le_rfl hadj.symm
    · have hk0 : k = 0 := by simp at hk; omega
      subst hk0; simp only [Fin.val_zero, wordVert_cons_succ, wordVert_zero, one_mul, hst]
      exact SimpleGraph.WalkDistLe.refl zero_le_one (1 : G)
  · simp only [Fin.val_zero, wordVert_nil, wordVert_zero]
    exact SimpleGraph.WalkDistLe.refl zero_le_one (1 : G)

/-- Cancelling an adjacent inverse pair `s, t` (`(s : G) * (t : G) = 1`) inside
`u ++ [s, t] ++ v` asynchronously `1`-fellow travels with `u ++ v`. -/
theorem wordsAsyncFellowTravel_cancel_pair {S : Set G} (u v : List ↥(S ∪ S⁻¹))
    {s t : ↥(S ∪ S⁻¹)} (hst : (s : G) * (t : G) = 1) :
    WordsAsyncFellowTravel 1 (u ++ [s, t] ++ v) (u ++ v) := by
  simpa using (wordsAsyncFellowTravel_pair_nil_of_mul_eq_one hst).append_left_right u
    (by simp [hst]) v

end WordsAsyncFellowTravel

end Papers.arxiv_2607_14036

end
