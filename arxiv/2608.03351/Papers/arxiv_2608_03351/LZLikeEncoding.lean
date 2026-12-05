module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hiroki Shibata, Yuto Fujie, "Sensitivity
   and Size Relationships of the Lempel-Ziv Factorization", arXiv:2608.03351,
   https://arxiv.org/abs/2608.03351. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Finset.Max
public import Papers.arxiv_2608_03351.LZFactorization

import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Tactic.Ring

/-!
# Height-Bounded LZ-Like Encodings

This module formalizes the LZ-like encoding definitions from Section 4.3 of Shibata and Fujie
(`arXiv:2608.03351`): LZ-like encodings `E = (F, s_1, ..., s_f)`, the transition function `τ_E`,
position depth `depth_E(i)`, encoding height `height(E)`, and minimum height-bounded encoding
size `\hat{z}_h(S)`.

## Main definitions

* `Papers.arxiv_2608_03351.LZLikeEncoding`: an LZ-like encoding `E = (F, s_1, ..., s_f)`.
* `Papers.arxiv_2608_03351.LZLikeEncoding.size`: phrase count `|E| = f`.
* `Papers.arxiv_2608_03351.LZLikeEncoding.tau`: transition function `τ_E : ℕ → Option ℕ`.
* `Papers.arxiv_2608_03351.LZLikeEncoding.depth`, `LZLikeEncoding.height`: depth and height.
* `Papers.arxiv_2608_03351.zHat`: minimum size `\hat{z}_h(S)` of an LZ-like encoding of `S`
  of height at most `h`.

## Main results

* `Papers.arxiv_2608_03351.LZLikeEncoding.tau_lt`: `τ_E(i) = some p → p < i`.
* `Papers.arxiv_2608_03351.LZLikeEncoding.tau_char`: `τ_E(i) = some p → S[p] = S[i]`.
* `Papers.arxiv_2608_03351.LZLikeEncoding.tau_eq_none_iff`: `τ_E(i) = none` iff `i` is the
  leftmost occurrence of `S[i]`.
* `Papers.arxiv_2608_03351.zHat_length_eq_lzSize`: `\hat{z}_{|S|}(S) = z(S)`.
-/

public section

namespace Papers.arxiv_2608_03351

section LZLikeEncodingDefs

variable {α : Type*}

/-- An LZ-like encoding `E = (F, s_1, ..., s_f)` of a string `S` (`main.tex` lines 890--915),
where `sources[j] = none` (`⊥`) precisely for the singleton phrases at leftmost occurrences of
characters, and `sources[j] = some s` specifies a source position `s < b_j` with
`S[s .. s + |F_j| - 1] = F_j`. -/
@[ext]
structure LZLikeEncoding (S : List α) where
  /-- Phrases `F_1, ..., F_f` of the underlying LZ-like factorization. -/
  phrases : List (List α)
  /-- Source position `s_j ∈ Option ℕ` for each phrase (`none` means `⊥`). -/
  sources : List (Option ℕ)
  /-- Concatenation of phrases equals `S`. -/
  flatten_eq : phrases.flatten = S
  /-- Every phrase is nonempty. -/
  ne_nil : ∀ u ∈ phrases, u ≠ []
  /-- One source entry per phrase. -/
  sources_length : sources.length = phrases.length
  /-- Source validity: `none` iff singleton at the leftmost occurrence of its character;
  `some s` means `s < b_j` and `S[s .. s + |F_j| - 1] = F_j`. -/
  source_spec : ∀ j (hj : j < phrases.length),
    match sources[j]'(by rw [sources_length]; exact hj) with
    | none =>
      phrases[j].length = 1 ∧
      ∀ p (hp : p < phraseStart phrases j),
        S[p]'(by
          have h1 := phraseStart_add_length_le phrases hj
          have h2 : 0 < phrases[j].length :=
            List.length_pos_of_ne_nil (ne_nil _ (List.getElem_mem hj))
          rw [flatten_eq] at h1; omega) ≠
        S[phraseStart phrases j]'(by
          have h1 := phraseStart_add_length_le phrases hj
          have h2 : 0 < phrases[j].length :=
            List.length_pos_of_ne_nil (ne_nil _ (List.getElem_mem hj))
          rw [flatten_eq] at h1; omega)
    | some s =>
      s < phraseStart phrases j ∧ (S.drop s).take phrases[j].length = phrases[j]

/-- Number of phrases `|E| = f` of an LZ-like encoding `E`. -/
def LZLikeEncoding.size {S : List α} (E : LZLikeEncoding S) : ℕ := E.phrases.length

/-- Definitional expansion of `LZLikeEncoding.size`. -/
theorem LZLikeEncoding.size_eq {S : List α} (E : LZLikeEncoding S) :
    E.size = E.phrases.length := by
  rfl

/-- The transition function `τ_E : ℕ → Option ℕ` (`main.tex` lines 897--904):
for `i < |S|` lying in phrase `j`, returns `none` if `s_j = ⊥` and
`some (s_j + ((i - b_j) % (b_j - s_j)))` otherwise (and `none` for `i ≥ |S|`). -/
noncomputable def LZLikeEncoding.tau {S : List α} (E : LZLikeEncoding S) (i : ℕ) : Option ℕ := by
  classical
  exact if hi : i < S.length then
    let h := exists_phrase_containing (E.flatten_eq.symm ▸ hi)
    let j := Classical.choose h
    let hj : j < E.phrases.length := Classical.choose (Classical.choose_spec h)
    match E.sources[j]'(by rw [E.sources_length]; exact hj) with
    | none => none
    | some s => some (s + (i - phraseStart E.phrases j) % (phraseStart E.phrases j - s))
  else none

/-- Explicit formula for `E.tau i` given the phrase `j` containing `i`. -/
theorem LZLikeEncoding.tau_eq_of_phrase {S : List α} (E : LZLikeEncoding S) {i j : ℕ}
    (hj : j < E.phrases.length)
    (hlo : phraseStart E.phrases j ≤ i) (hhi : i < phraseStart E.phrases j + E.phrases[j].length) :
    E.tau i =
      match E.sources[j]'(by rw [E.sources_length]; exact hj) with
      | none => none
      | some s => some (s + (i - phraseStart E.phrases j) % (phraseStart E.phrases j - s)) := by
  classical
  have hi : i < S.length := by
    have := phraseStart_add_length_le E.phrases hj
    rw [E.flatten_eq] at this
    omega
  unfold LZLikeEncoding.tau
  simp only [hi, ↓reduceDIte]
  set h := exists_phrase_containing (E.flatten_eq.symm ▸ hi)
  set j' := Classical.choose h
  have hj'_spec := Classical.choose_spec h
  have hj' : j' < E.phrases.length := Classical.choose hj'_spec
  obtain ⟨hlo', hhi'⟩ := Classical.choose_spec hj'_spec
  have hjj : j' = j := phrase_containing_unique hj' hj hlo' hhi' hlo hhi
  subst hjj
  rfl

/-- Whenever `E.tau i = some p`, we have `p < i` (`main.tex` line 906). -/
theorem LZLikeEncoding.tau_lt {S : List α} (E : LZLikeEncoding S) {i p : ℕ}
    (h : E.tau i = some p) : p < i := by
  by_cases hi : i < S.length
  · obtain ⟨j, hj, hlo, hhi⟩ := exists_phrase_containing (E.flatten_eq.symm ▸ hi)
    rw [E.tau_eq_of_phrase hj hlo hhi] at h
    have hspec := E.source_spec j hj
    cases hsrc : E.sources[j]'(by rw [E.sources_length]; exact hj) with
    | none => rw [hsrc] at h; cases h
    | some s =>
      rw [hsrc] at h hspec
      simp only [Option.some.injEq] at h
      have hpos : 0 < phraseStart E.phrases j - s := by omega
      have hmod : (i - phraseStart E.phrases j) % (phraseStart E.phrases j - s) <
          phraseStart E.phrases j - s := Nat.mod_lt _ hpos
      omega
  · unfold LZLikeEncoding.tau at h
    simp only [hi, ↓reduceDIte] at h
    cases h

/-- Whenever `E.tau i = some p`, `p < S.length` and `S[p] = S[i]` (`main.tex` line 906),
even when the phrase overlaps its source. -/
theorem LZLikeEncoding.tau_char {S : List α} (E : LZLikeEncoding S) {i p : ℕ}
    (h : E.tau i = some p) :
    ∃ hi : i < S.length, S[p]'(lt_trans (E.tau_lt h) hi) = S[i]'hi := by
  have hi : i < S.length := by
    by_contra hnot
    unfold LZLikeEncoding.tau at h
    simp only [hnot, ↓reduceDIte] at h
    cases h
  refine ⟨hi, ?_⟩
  obtain ⟨j, hj, hlo, hhi⟩ := exists_phrase_containing (E.flatten_eq.symm ▸ hi)
  rw [E.tau_eq_of_phrase hj hlo hhi] at h
  have hspec := E.source_spec j hj
  cases hsrc : E.sources[j]'(by rw [E.sources_length]; exact hj) with
  | none => rw [hsrc] at h; cases h
  | some s =>
    rw [hsrc] at h hspec
    simp only [Option.some.injEq] at h
    set b := phraseStart E.phrases j
    set L := E.phrases[j].length
    have hL_le : b + L ≤ S.length := by
      have := phraseStart_add_length_le E.phrases hj
      rwa [E.flatten_eq] at this
    have hslice_eq : (S.drop s).take L = (S.drop b).take L := by
      have hfj := getElem_eq_take_drop_flatten E.phrases hj
      rw [E.flatten_eq] at hfj
      exact hspec.2.trans hfj
    have hmatch : ∀ t (ht : t < L), S[s + t]'(by omega) = S[b + t]'(by omega) := by
      intro t ht
      have hget := congrArg (fun l => l[t]?) hslice_eq
      simp only [List.getElem?_take, ht, ↓reduceIte, List.getElem?_drop,
        List.getElem?_eq_getElem (by omega : s + t < S.length),
        List.getElem?_eq_getElem (by omega : b + t < S.length), Option.some.injEq] at hget
      exact hget
    set per := b - s
    have hper_pos : 0 < per := by omega
    set r := (i - b) % per
    set q := (i - b) / per
    have hr_lt : r < per := Nat.mod_lt _ hper_pos
    have hqr : q * per + r = i - b := by
      have := Nat.div_add_mod (i - b) per
      rw [Nat.mul_comm] at this
      exact this
    have hper_ind : ∀ k (hk : k * per + r < L),
        S[s + r]'(by omega) = S[b + (k * per + r)]'(by omega) := by
      intro k
      induction k with
      | zero =>
        intro hk
        simp only [Nat.zero_mul, Nat.zero_add] at hk ⊢
        exact hmatch r hk
      | succ k ih =>
        intro hk
        have hstep : S[s + ((k + 1) * per + r)]'(by omega) =
            S[b + ((k + 1) * per + r)]'(by omega) := hmatch _ hk
        have hshift : s + ((k + 1) * per + r) = b + (k * per + r) := by
          have : (k + 1) * per = k * per + per := by ring
          omega
        have hprev := ih (by
          have : (k + 1) * per = k * per + per := by ring
          omega)
        rw [hprev]
        simpa only [hshift] using hstep
    have hfinal := hper_ind q (by omega)
    have hp_eq : p = s + r := h.symm
    have hi_eq : b + (q * per + r) = i := by omega
    simpa only [hp_eq, hi_eq] using hfinal

/-- `E.tau i = none` iff `i` is the leftmost occurrence of `S[i]` (`main.tex` lines 906--908). -/
theorem LZLikeEncoding.tau_eq_none_iff {S : List α} (E : LZLikeEncoding S) {i : ℕ}
    (hi : i < S.length) :
    E.tau i = none ↔ ∀ p (hp : p < i), S[p]'(lt_trans hp hi) ≠ S[i]'hi := by
  obtain ⟨j, hj, hlo, hhi⟩ := exists_phrase_containing (E.flatten_eq.symm ▸ hi)
  rw [E.tau_eq_of_phrase hj hlo hhi]
  have hspec := E.source_spec j hj
  cases hsrc : E.sources[j]'(by rw [E.sources_length]; exact hj) with
  | none =>
    rw [hsrc] at hspec
    have hi_eq : i = phraseStart E.phrases j := by omega
    constructor
    · intro _ p hp
      simpa only [hi_eq] using hspec.2 p (by omega)
    · intro _; rfl
  | some s =>
    rw [hsrc] at hspec
    constructor
    · intro h; cases h
    · intro hleft
      exfalso
      have htau : E.tau i = some (s + (i - phraseStart E.phrases j) %
          (phraseStart E.phrases j - s)) := by
        rw [E.tau_eq_of_phrase hj hlo hhi, hsrc]
      have hlt := E.tau_lt htau
      obtain ⟨_, hch⟩ := E.tau_char htau
      exact hleft _ hlt hch

/-- Depth `depth_E(i)` of position `i` in the forest of `E` (`main.tex` lines 909--910). -/
noncomputable def LZLikeEncoding.depth {S : List α} (E : LZLikeEncoding S) (i : ℕ) : ℕ :=
  match h : E.tau i with
  | none => 0
  | some p => E.depth p + 1
termination_by i
decreasing_by exact E.tau_lt h

/-- Depth is `0` when `E.tau i = none`. -/
theorem LZLikeEncoding.depth_of_tau_none {S : List α} (E : LZLikeEncoding S) {i : ℕ}
    (h : E.tau i = none) : E.depth i = 0 := by
  rw [LZLikeEncoding.depth]
  split <;> rename_i heq
  · rfl
  · rw [h] at heq; cases heq

/-- Depth satisfies `depth i = depth p + 1` when `E.tau i = some p`. -/
theorem LZLikeEncoding.depth_of_tau_some {S : List α} (E : LZLikeEncoding S) {i p : ℕ}
    (h : E.tau i = some p) : E.depth i = E.depth p + 1 := by
  rw [LZLikeEncoding.depth]
  split <;> rename_i heq
  · rw [h] at heq; cases heq
  · rw [h] at heq; cases heq; rfl

/-- Depth of any position `i` is bounded by `i`. -/
theorem LZLikeEncoding.depth_le_self {S : List α} (E : LZLikeEncoding S) (i : ℕ) :
    E.depth i ≤ i := by
  induction i using Nat.strongRecOn with
  | ind i ih =>
    cases h : E.tau i with
    | none => rw [E.depth_of_tau_none h]; exact Nat.zero_le _
    | some p =>
      rw [E.depth_of_tau_some h]
      have hlt := E.tau_lt h
      have := ih p hlt
      omega

/-- Height `height(E) = max_{i < |S|} depth_E(i)` (`main.tex` line 912). -/
noncomputable def LZLikeEncoding.height {S : List α} (E : LZLikeEncoding S) : ℕ :=
  (Finset.range S.length).sup E.depth

/-- Every position `i < |S|` has depth at most `E.height`. -/
theorem LZLikeEncoding.depth_le_height {S : List α} (E : LZLikeEncoding S) {i : ℕ}
    (hi : i < S.length) : E.depth i ≤ E.height :=
  Finset.le_sup (f := E.depth) (Finset.mem_range.mpr hi)

/-- Height characterization: `E.height ≤ h ↔ ∀ i < S.length, E.depth i ≤ h`. -/
theorem LZLikeEncoding.height_le_iff {S : List α} (E : LZLikeEncoding S) {h : ℕ} :
    E.height ≤ h ↔ ∀ i < S.length, E.depth i ≤ h := by
  unfold LZLikeEncoding.height
  simp

/-- Every LZ-like encoding of `S` has height at most `|S|` (`main.tex` line 917). -/
theorem LZLikeEncoding.height_le_length {S : List α} (E : LZLikeEncoding S) :
    E.height ≤ S.length := by
  rw [E.height_le_iff]
  intro i hi
  exact (E.depth_le_self i).trans hi.le

/-- The underlying phrase list of any LZ-like encoding is an LZ-like factorization. -/
theorem LZLikeEncoding.isLZLike {S : List α} (E : LZLikeEncoding S) :
    IsLZLike S E.phrases := by
  rw [isLZLike_iff]
  refine ⟨E.flatten_eq, ?_⟩
  have hgen : ∀ k (hk : k ≤ E.phrases.length),
      IsLZLikeFrom (S.take (phraseStart E.phrases k)) (E.phrases.drop k) := by
    intro k hk
    induction hrem : E.phrases.length - k generalizing k with
    | zero =>
      have hk_eq : k = E.phrases.length := by omega
      subst hk_eq
      simp
    | succ d ih =>
      have hk_lt : k < E.phrases.length := by omega
      rw [List.drop_eq_getElem_cons hk_lt, isLZLikeFrom_cons]
      have hne : E.phrases[k] ≠ [] := E.ne_nil _ (List.getElem_mem hk_lt)
      refine ⟨hne, ?_, ?_⟩
      · have hspec := E.source_spec k hk_lt
        cases hsrc : E.sources[k]'(by rw [E.sources_length]; exact hk_lt) with
        | none =>
          rw [hsrc] at hspec
          exact Or.inl hspec.1
        | some s =>
          rw [hsrc] at hspec
          refine Or.inr ((hasEarlierOcc_iff_of_ne_nil hne).mpr ⟨s, ?_, ?_⟩)
          · rw [List.length_take]
            have hle := phraseStart_le_flatten_length E.phrases k
            rw [E.flatten_eq] at hle
            omega
          · have hcat : S.take (phraseStart E.phrases k) ++ E.phrases[k] =
                S.take (phraseStart E.phrases k + E.phrases[k].length) := by
              rw [List.take_add]
              congr 1
              have h1 := getElem_eq_take_drop_flatten E.phrases hk_lt
              rwa [E.flatten_eq] at h1
            rw [hcat, List.prefix_iff_eq_take, List.drop_take, List.take_take]
            have hmin : min E.phrases[k].length
                (phraseStart E.phrases k + E.phrases[k].length - s) = E.phrases[k].length :=
              Nat.min_eq_left (by omega)
            rw [hmin]
            exact hspec.2.symm
      · have hcat : S.take (phraseStart E.phrases k) ++ E.phrases[k] =
            S.take (phraseStart E.phrases (k + 1)) := by
          rw [phraseStart_succ E.phrases hk_lt, List.take_add]
          congr 1
          have h1 := getElem_eq_take_drop_flatten E.phrases hk_lt
          rwa [E.flatten_eq] at h1
        rw [hcat]
        exact ih (k + 1) (by omega) (by omega)
  simpa using hgen 0 (Nat.zero_le _)

/-- Every LZ-like factorization `ws` of `S` lifts to an `LZLikeEncoding S` of the same size. -/
theorem exists_lzLikeEncoding_of_isLZLike {S : List α} {ws : List (List α)}
    (h : IsLZLike S ws) : ∃ E : LZLikeEncoding S, E.phrases = ws := by
  classical
  obtain ⟨hflat, hfrom⟩ := isLZLike_iff.mp h
  have hne : ∀ u ∈ ws, u ≠ [] := ne_nil_of_isLZLikeFrom hfrom
  let srcOf : Fin ws.length → Option ℕ := fun j =>
    if h2 : 2 ≤ ws[j.val].length then
      some (Classical.choose (isLZLike_getElem_hasEarlierOcc h j.isLt h2))
    else if hex : ∃ p : ℕ, ∃ hp : p < phraseStart ws j.val,
        S[p]'(by
          have h1 := phraseStart_add_length_le ws j.isLt
          have hpos := List.length_pos_of_ne_nil (hne _ (List.getElem_mem j.isLt))
          rw [hflat] at h1; omega) =
        S[phraseStart ws j.val]'(by
          have h1 := phraseStart_add_length_le ws j.isLt
          have hpos := List.length_pos_of_ne_nil (hne _ (List.getElem_mem j.isLt))
          rw [hflat] at h1; omega) then
      some (Classical.choose hex)
    else none
  refine ⟨{
    phrases := ws
    sources := (List.finRange ws.length).map srcOf
    flatten_eq := hflat
    ne_nil := hne
    sources_length := by simp
    source_spec := fun j hj => by
      have hidx : ((List.finRange ws.length).map srcOf)[j]'(by
          simp only [List.length_map, List.length_finRange]; exact hj) =
          srcOf ⟨j, hj⟩ := by simp
      rw [hidx]
      dsimp only [srcOf]
      split_ifs with h2 hex
      · exact Classical.choose_spec (isLZLike_getElem_hasEarlierOcc h hj h2)
      · obtain ⟨hp_lt, hp_eq⟩ := Classical.choose_spec hex
        have hpos := List.length_pos_of_ne_nil (hne _ (List.getElem_mem hj))
        have hlen1 : ws[j].length = 1 := by omega
        refine ⟨hp_lt, ?_⟩
        have hfj := getElem_eq_take_drop_flatten ws hj
        rw [hflat, hlen1] at hfj
        have h1 := phraseStart_add_length_le ws hj
        rw [hflat] at h1
        calc
          (S.drop (Classical.choose hex)).take ws[j].length
            = (S.drop (Classical.choose hex)).take 1 :=
              congrArg (fun k => (S.drop (Classical.choose hex)).take k) hlen1
          _ = [S[Classical.choose hex]'(by omega)] := by
              rw [List.drop_eq_getElem_cons (by omega)]; rfl
          _ = [S[phraseStart ws j]'(by omega)] := by rw [hp_eq]
          _ = (S.drop (phraseStart ws j)).take 1 := by
              rw [List.drop_eq_getElem_cons (by omega)]; rfl
          _ = ws[j] := hfj.symm
      · have hpos := List.length_pos_of_ne_nil (hne _ (List.getElem_mem hj))
        refine ⟨by omega, fun p hp heq => hex ⟨p, hp, heq⟩⟩
  }, rfl⟩

/-- Every string `S` admits a singleton LZ-like encoding of height at most `1` (pointing every
non-leftmost occurrence directly to the leftmost occurrence of its character). -/
theorem exists_height_one_lzLikeEncoding (S : List α) :
    ∃ E : LZLikeEncoding S, E.height ≤ 1 := by
  classical
  let ws : List (List α) := S.map (fun c => [c])
  have hws_len : ws.length = S.length := by simp [ws]
  have hws_flat : ws.flatten = S := by
    induction S with
    | nil => rfl
    | cons c rest ih => simp [ws, ih]
  have hps : ∀ j ≤ S.length, phraseStart ws j = j := by
    intro j hj
    rw [← length_take_flatten]
    have : (ws.take j).flatten = S.take j := by
      rw [show ws.take j = (S.take j).map (fun c => [c]) by simp [ws, List.map_take]]
      induction (S.take j) with
      | nil => rfl
      | cons c rest ih => simp [ih]
    rw [this, List.length_take, Nat.min_eq_left hj]
  let srcOf : Fin ws.length → Option ℕ := fun j =>
    have hj : j.val < S.length := by rw [← hws_len]; exact j.isLt
    if hex : ∃ p, ∃ hp : p < j.val, S[p]'(lt_trans hp hj) = S[j.val]'hj then
      some (Nat.find hex)
    else none
  let E : LZLikeEncoding S := {
    phrases := ws
    sources := (List.finRange ws.length).map srcOf
    flatten_eq := hws_flat
    ne_nil := fun u hu => by rw [List.mem_map] at hu; rcases hu with ⟨c, _, rfl⟩; simp
    sources_length := by simp
    source_spec := fun j hj => by
      have hjS : j < S.length := by rwa [hws_len] at hj
      have hps_j : phraseStart ws j = j := hps j hjS.le
      have hidx : ((List.finRange ws.length).map srcOf)[j]'(by
          simp only [List.length_map, List.length_finRange]; exact hj) =
          srcOf ⟨j, hj⟩ := by simp
      rw [hidx]
      dsimp only [srcOf]
      split_ifs with hex
      · obtain ⟨hlt, heq⟩ := Nat.find_spec hex
        refine ⟨by rw [hps_j]; exact hlt, ?_⟩
        have hlen1 : ws[j].length = 1 := by simp [ws]
        rw [hlen1, List.drop_eq_getElem_cons (lt_trans hlt hjS)]
        simp [ws, heq]
      · refine ⟨by simp [ws], fun p hp heq => hex ⟨p, by omega, by simpa only [hps_j] using heq⟩⟩
  }
  refine ⟨E, ?_⟩
  rw [E.height_le_iff]
  intro i hi
  have hi_w : i < E.phrases.length := by simpa [E, ws] using hi
  have hps_i : phraseStart E.phrases i = i := hps i hi.le
  have hlo : phraseStart E.phrases i ≤ i := by omega
  have hhi : i < phraseStart E.phrases i + E.phrases[i].length := by
    have : E.phrases[i].length = 1 := by simp [E, ws]
    omega
  have htau := E.tau_eq_of_phrase hi_w hlo hhi
  have hidx : E.sources[i]'(by rw [E.sources_length]; exact hi_w) = srcOf ⟨i, hi_w⟩ := by
    simp [E]
  rw [hidx] at htau
  dsimp only [srcOf] at htau
  split_ifs at htau with hex
  · set p := Nat.find hex
    simp only [hps_i, Nat.sub_self, Nat.zero_mod, Nat.add_zero] at htau
    have hp_lt : p < i := (Nat.find_spec hex).1
    have hp_eq : S[p]'(lt_trans hp_lt hi) = S[i]'hi := (Nat.find_spec hex).2
    have hp_left : E.tau p = none := by
      rw [E.tau_eq_none_iff (lt_trans hp_lt hi)]
      intro q hq hq_eq
      exact Nat.find_min hex hq ⟨lt_trans hq hp_lt, hq_eq.trans hp_eq⟩
    rw [E.depth_of_tau_some htau, E.depth_of_tau_none hp_left]
  · rw [E.depth_of_tau_none htau]
    exact Nat.zero_le 1

/-- Minimum size `\hat{z}_h(S)` of an LZ-like encoding of `S` of height at most `h`
(`main.tex` line 916). Returns `0` only if no height-`≤ h` encoding exists (e.g. `h = 0` on a
string with repeated characters); for every `h ≥ 1`, a height-`≤ 1` encoding always exists. -/
noncomputable def zHat (h : ℕ) (S : List α) : ℕ := by
  classical
  exact if hex : ∃ E : LZLikeEncoding S, E.height ≤ h then
    Nat.find (p := fun k => ∃ E : LZLikeEncoding S, E.height ≤ h ∧ E.size = k)
      (let ⟨E, hE⟩ := hex; ⟨E.size, E, hE, rfl⟩)
  else 0

/-- Any LZ-like encoding `E` of height at most `h` upper-bounds `zHat h S`. -/
theorem zHat_le {h : ℕ} {S : List α} (E : LZLikeEncoding S) (hE : E.height ≤ h) :
    zHat h S ≤ E.size := by
  classical
  unfold zHat
  have hex : ∃ E' : LZLikeEncoding S, E'.height ≤ h := ⟨E, hE⟩
  simp only [hex, ↓reduceDIte]
  exact Nat.find_min' (p := fun k => ∃ E' : LZLikeEncoding S, E'.height ≤ h ∧ E'.size = k)
    (let ⟨E', hE'⟩ := hex; ⟨E'.size, E', hE', rfl⟩) ⟨E, hE, rfl⟩

/-- Whenever `1 ≤ h`, `zHat h S` is attained by some LZ-like encoding of height at most `h`. -/
theorem exists_lzLikeEncoding_eq_zHat {h : ℕ} (hh : 1 ≤ h) (S : List α) :
    ∃ E : LZLikeEncoding S, E.height ≤ h ∧ E.size = zHat h S := by
  classical
  obtain ⟨E₀, hE₀⟩ := exists_height_one_lzLikeEncoding S
  have hex : ∃ E : LZLikeEncoding S, E.height ≤ h := ⟨E₀, hE₀.trans hh⟩
  unfold zHat
  simp only [hex, ↓reduceDIte]
  exact Nat.find_spec (p := fun k => ∃ E : LZLikeEncoding S, E.height ≤ h ∧ E.size = k)
    (let ⟨E, hE⟩ := hex; ⟨E.size, E, hE, rfl⟩)

/-- For every `h ≥ 1`, `z(S) ≤ \hat{z}_h(S)`. -/
theorem lzSize_le_zHat {h : ℕ} (hh : 1 ≤ h) (S : List α) : lzSize S ≤ zHat h S := by
  obtain ⟨E, _, hsz⟩ := exists_lzLikeEncoding_eq_zHat hh S
  rw [← hsz, LZLikeEncoding.size]
  exact lzSize_le_of_isLZLike E.isLZLike

/-- For every string `S`, `\hat{z}_{|S|}(S) = z(S)` (`main.tex` line 917). -/
theorem zHat_length_eq_lzSize (S : List α) : zHat S.length S = lzSize S := by
  classical
  by_cases hS : S = []
  · subst hS
    let E0 : LZLikeEncoding ([] : List α) := {
      phrases := []
      sources := []
      flatten_eq := rfl
      ne_nil := fun _ h => nomatch h
      sources_length := rfl
      source_spec := fun _ h => nomatch h
    }
    have hle : zHat 0 ([] : List α) ≤ 0 := zHat_le E0 (by simp [LZLikeEncoding.height, E0])
    have hz0 : lzSize ([] : List α) ≤ 0 :=
      lzSize_le_of_isLZLike (ws := []) (isLZLike_iff.mpr ⟨rfl, isLZLikeFrom_nil []⟩)
    simp only [List.length_nil]
    omega
  · have hpos : 1 ≤ S.length := List.length_pos_of_ne_nil hS
    apply le_antisymm
    · obtain ⟨E, hE⟩ := exists_lzLikeEncoding_of_isLZLike (isLZLike_lzParse S)
      have hle := zHat_le E E.height_le_length
      rwa [LZLikeEncoding.size, hE, ← lzSize_eq_length_lzParse] at hle
    · exact lzSize_le_zHat hpos S

end LZLikeEncodingDefs

end Papers.arxiv_2608_03351
