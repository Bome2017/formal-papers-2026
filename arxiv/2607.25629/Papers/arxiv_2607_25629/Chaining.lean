module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lilian Marey, Paul Hilaire, Charlotte
   Laclau, "On the Realizability of Edge-Girth Sequences", arXiv:2607.25629,
   https://arxiv.org/abs/2607.25629. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_25629.EdgeRemoval

import Mathlib.Combinatorics.SimpleGraph.Walk.Decomp

/-!
# Appendable Multiplicities and the Chaining Lemma

This module formalizes Sections 5.1–5.2 of *On the Realizability of Edge-Girth Sequences*
(`arXiv:2607.25629`) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):
the sets of appendable multiplicities (`def:D`), the inductive realizability reduction
(`prop:induction`), and the Chaining Lemma (`lem:chain`), which bounds `maxDiam` from below by
decomposing a `g`-cycle into arcs outside `F` and runs inside `F` and greedily chaining the
connected components of `G.deleteEdges F`.

## Main declarations

* `Papers.arxiv_2607_25629.appendableMult`: set of positive multiplicities `m` such that
  `S + Multiset.replicate m g` is finitely realizable (`def:D`).
* `Papers.arxiv_2607_25629.appendableMultLt`, `Papers.arxiv_2607_25629.appendableMultGt`:
  the low (`1 ≤ m ≤ g - 1`) and high (`g + 1 ≤ m ≤ ⌈3g/2⌉ - 1`) appendable multiplicity subsets.
* `Papers.arxiv_2607_25629.finiteRealizable_add_replicate_iff`: inductive characterization of
  realizability when appending copies of `g > maxSeq S` (`prop:induction`).
* `Papers.arxiv_2607_25629.chaining_lemma`, `Papers.arxiv_2607_25629.chaining_maxDiam`,
  `Papers.arxiv_2607_25629.chaining_finiteRealizable`: the Chaining Lemma (`lem:chain`).

## Source correspondence

Corresponds to `main.tex` lines 651–838 (`sec:reduction`,
`sec:chaining`, `def:D`, `prop:induction`, `lem:chain`) and `figures/fig_chaining.tex`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2607_25629

open SimpleGraph

/-! ### 1. Appendable multiplicities and inductive reduction (`def:D`, `prop:induction`) -/

section AppendableMultiplicities

/-- The set `𝒟_S^(g)` of positive multiplicities `m` such that appending `m` copies of `g` to `S`
remains finitely realizable (`def:D`). -/
@[expose] def appendableMult (S : Multiset ℕ∞) (g : ℕ) : Set ℕ :=
  {m : ℕ | 0 < m ∧ FiniteRealizable (S + Multiset.replicate m (g : ℕ∞))}

lemma appendableMult_def (S : Multiset ℕ∞) (g : ℕ) :
    appendableMult S g =
      {m : ℕ | 0 < m ∧ FiniteRealizable (S + Multiset.replicate m (g : ℕ∞))} :=
  rfl

@[simp]
lemma mem_appendableMult_iff {S : Multiset ℕ∞} {g m : ℕ} :
    m ∈ appendableMult S g ↔ 0 < m ∧ FiniteRealizable (S + Multiset.replicate m (g : ℕ∞)) :=
  Iff.rfl

/-- The low-multiplicity subset `𝒟_{S,<}^(g) = {1, …, g - 1} ∩ 𝒟_S^(g)`. -/
@[expose] def appendableMultLt (S : Multiset ℕ∞) (g : ℕ) : Set ℕ :=
  {m : ℕ | 1 ≤ m ∧ m ≤ g - 1} ∩ appendableMult S g

lemma appendableMultLt_def (S : Multiset ℕ∞) (g : ℕ) :
    appendableMultLt S g = {m : ℕ | 1 ≤ m ∧ m ≤ g - 1} ∩ appendableMult S g :=
  rfl

lemma mem_appendableMultLt_inter {S : Multiset ℕ∞} {g m : ℕ} :
    m ∈ appendableMultLt S g ↔ (1 ≤ m ∧ m ≤ g - 1) ∧ m ∈ appendableMult S g :=
  Iff.rfl

@[simp]
lemma mem_appendableMultLt_iff {S : Multiset ℕ∞} {g m : ℕ} :
    m ∈ appendableMultLt S g ↔
      1 ≤ m ∧ m ≤ g - 1 ∧ FiniteRealizable (S + Multiset.replicate m (g : ℕ∞)) := by
  constructor
  · rintro ⟨⟨hm1, hmg⟩, _, hfin⟩
    exact ⟨hm1, hmg, hfin⟩
  · rintro ⟨hm1, hmg, hfin⟩
    exact ⟨⟨hm1, hmg⟩, hm1, hfin⟩

/-- The high-multiplicity subset `𝒟_{S,>}^(g) = {g + 1, …, ⌈3g/2⌉ - 1} ∩ 𝒟_S^(g)`. -/
@[expose] def appendableMultGt (S : Multiset ℕ∞) (g : ℕ) : Set ℕ :=
  {m : ℕ | g + 1 ≤ m ∧ m ≤ (3 * g + 1) / 2 - 1} ∩ appendableMult S g

lemma appendableMultGt_def (S : Multiset ℕ∞) (g : ℕ) :
    appendableMultGt S g = {m : ℕ | g + 1 ≤ m ∧ m ≤ (3 * g + 1) / 2 - 1} ∩ appendableMult S g :=
  rfl

lemma mem_appendableMultGt_inter {S : Multiset ℕ∞} {g m : ℕ} :
    m ∈ appendableMultGt S g ↔
      (g + 1 ≤ m ∧ m ≤ (3 * g + 1) / 2 - 1) ∧ m ∈ appendableMult S g :=
  Iff.rfl

@[simp]
lemma mem_appendableMultGt_iff {S : Multiset ℕ∞} {g m : ℕ} :
    m ∈ appendableMultGt S g ↔
      g + 1 ≤ m ∧ m ≤ (3 * g + 1) / 2 - 1 ∧
        FiniteRealizable (S + Multiset.replicate m (g : ℕ∞)) := by
  constructor
  · rintro ⟨⟨hm1, hmg⟩, _, hfin⟩
    exact ⟨hm1, hmg, hfin⟩
  · rintro ⟨hm1, hmg, hfin⟩
    exact ⟨⟨hm1, hmg⟩, by omega, hfin⟩

/-- Inductive characterization (`prop:induction`): for a finite admissible sequence `S` with
`maxSeq S < g` and `m > 0`, `S + replicate m g` is finitely realizable if and only if `S` is
finitely realizable and `m ∈ appendableMult S g`. -/
theorem finiteRealizable_add_replicate_iff {S : Multiset ℕ∞} (hSfin : IsFiniteAdmissibleSeq S)
    {g m : ℕ} (hmax : maxSeq S < (g : ℕ∞)) (hm : 0 < m) :
    FiniteRealizable (S + Multiset.replicate m (g : ℕ∞)) ↔
      FiniteRealizable S ∧ m ∈ appendableMult S g := by
  constructor
  · intro hreal
    obtain ⟨n, G, _, hGseq⟩ := hreal.realizable
    have hmax_add : maxSeq (S + Multiset.replicate m (g : ℕ∞)) = (g : ℕ∞) := by
      rw [maxSeq_add, maxSeq_replicate hm (g : ℕ∞)]
      exact max_eq_right hmax.le
    have hfilter_S : (S + Multiset.replicate m (g : ℕ∞)).filter (· < (g : ℕ∞)) = S := by
      rw [Multiset.filter_add]
      have h1 : S.filter (· < (g : ℕ∞)) = S := by
        rw [Multiset.filter_eq_self]
        intro a ha
        exact lt_of_le_of_lt (le_maxSeq ha) hmax
      have h2 : (Multiset.replicate m (g : ℕ∞)).filter (· < (g : ℕ∞)) = 0 := by
        rw [Multiset.filter_eq_nil]
        intro a ha
        rw [Multiset.mem_replicate] at ha
        simp [ha.2]
      rw [h1, h2, add_zero]
    have hreal_S : Realizable S := by
      have hfilt := realizable_filter_lt_maxSeq G
      rw [hGseq, hmax_add, hfilter_S] at hfilt
      exact hfilt
    exact ⟨⟨hreal_S, hSfin⟩, hm, hreal⟩
  · rintro ⟨_, hm_mem⟩
    exact hm_mem.2

end AppendableMultiplicities

/-! ### 2. List helpers for boundary rotation, arc extraction, and greedy chaining -/

section ListHelpers

private lemma list_map_attach {α β : Type*} (L : List α) (f : α → β) :
    L.attach.map (fun x => f x.1) = L.map f := by
  induction L with
  | nil => rfl
  | cons a as _ => simp

private lemma list_sum_le_sum {α : Type*} (f g : α → ℕ) :
    ∀ (L : List α), (∀ x ∈ L, f x ≤ g x) → (L.map f).sum ≤ (L.map g).sum
  | [], _ => by simp
  | x :: xs, h => by
    simp only [List.map_cons, List.sum_cons]
    exact Nat.add_le_add (h x (by simp))
      (list_sum_le_sum f g xs fun y hy => h y (List.mem_cons_of_mem _ hy))

private lemma list_filter_complement_length {α : Type*} (p : α → Bool) :
    ∀ (L : List α), (L.filter p).length + (L.filter fun x => !p x).length = L.length
  | [] => by simp
  | x :: xs => by
    have ih := list_filter_complement_length p xs
    cases hpx : p x <;> simp [hpx] <;> omega

private lemma list_count_true_map {α : Type*} (p : α → Bool) :
    ∀ (L : List α), (L.map p).count true = (L.filter p).length
  | [] => by simp
  | x :: xs => by
    have ih := list_count_true_map p xs
    cases hpx : p x <;> simp [hpx, ih]

private lemma list_idxOf_eq_of_lt {α : Type*} [DecidableEq α] :
    ∀ (L : List α) (k : ℕ) (_ : k < L.length) (x : α),
      L[k] = x → (∀ j (_ : j < k), L[j] ≠ x) → L.idxOf x = k
  | [], _, hk, _, _, _ => by simp at hk
  | a :: as, 0, _, x, h0, _ => by
    simp only [List.getElem_cons_zero] at h0
    subst h0
    simp
  | a :: as, k + 1, hk, x, hk1, hlt => by
    have hne : a ≠ x := hlt 0 (Nat.zero_lt_succ k)
    have hk' : k < as.length := by simpa using hk
    have hk1' : as[k]'hk' = x := by simpa using hk1
    have hlt' : ∀ j (hj : j < k), as[j] ≠ x := fun j hj =>
      hlt (j + 1) (Nat.succ_lt_succ hj)
    have ih := list_idxOf_eq_of_lt as k hk' x hk1' hlt'
    rw [List.idxOf_cons_ne _ hne, ih]

private lemma exists_boundary_index (bs : List Bool) (hne : bs ≠ [])
    (htrue : true ∈ bs) (hfalse : false ∈ bs) :
    ∃ (k : ℕ) (hk : k < bs.length),
      bs[k]'hk = true ∧
        bs[(if k = 0 then bs.length - 1 else k - 1)]'(by
          split_ifs <;> omega) = false := by
  classical
  have hlen : 0 < bs.length := List.length_pos_of_ne_nil hne
  by_cases h0 : bs[0]'hlen = false
  · obtain ⟨m, hm, hmt⟩ := List.mem_iff_getElem.1 htrue
    let P : ℕ → Prop := fun k => ∃ hk : k < bs.length, bs[k]'hk = true
    have hex : ∃ k, P k := ⟨m, hm, hmt⟩
    let k := Nat.find hex
    obtain ⟨hk, hkt⟩ := Nat.find_spec hex
    have hk_ne : k ≠ 0 := by
      intro hz
      have hkt' : bs[k]'hk = true := hkt
      simp [hz, h0] at hkt'
    have hprev : bs[k - 1]'(by omega) = false := by
      have hmin := Nat.find_min hex (m := k - 1) (by omega)
      have hnt : bs[k - 1]'(by omega) ≠ true := fun ht => hmin ⟨by omega, ht⟩
      exact Bool.eq_false_iff.mpr hnt
    refine ⟨k, hk, hkt, ?_⟩
    simp [hk_ne, hprev]
  · have h0t : bs[0]'hlen = true := by
      cases hb0 : bs[0]'hlen with
      | false => exact absurd hb0 h0
      | true => rfl
    by_cases hlast : bs[bs.length - 1]'(by omega) = false
    · refine ⟨0, hlen, h0t, ?_⟩
      simp [hlast]
    · have hlastt : bs[bs.length - 1]'(by omega) = true := by
        cases hbl : bs[bs.length - 1]'(by omega) with
        | false => exact absurd hbl hlast
        | true => rfl
      let S : Finset (Fin bs.length) := Finset.univ.filter fun i => bs[i.1] = false
      have hSne : S.Nonempty := by
        obtain ⟨m, hm, hmf⟩ := List.mem_iff_getElem.1 hfalse
        exact ⟨⟨m, hm⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, hmf⟩⟩
      let i := S.max' hSne
      have hiS : i ∈ S := Finset.max'_mem S hSne
      have hif : bs[i.1] = false := (Finset.mem_filter.1 hiS).2
      have hi_lt : i.1 < bs.length - 1 := by
        refine lt_of_le_of_ne (by omega) ?_
        intro heq
        have hif' : bs[bs.length - 1]'(by omega) = false := by
          convert hif
          exact heq.symm
        rw [hlastt] at hif'
        cases hif'
      have hk : i.1 + 1 < bs.length := by omega
      have hkt : bs[i.1 + 1]'hk = true := by
        by_contra hnt
        have hnf : bs[i.1 + 1]'hk = false := Bool.eq_false_iff.mpr hnt
        have hmem : (⟨i.1 + 1, hk⟩ : Fin bs.length) ∈ S :=
          Finset.mem_filter.2 ⟨Finset.mem_univ _, hnf⟩
        have hle := Finset.le_max' S ⟨i.1 + 1, hk⟩ hmem
        change i.1 + 1 ≤ i.1 at hle
        omega
      refine ⟨i.1 + 1, hk, hkt, ?_⟩
      simp [hif]

/-- Extract maximal contiguous `true` intervals `[l, r)` from a `List Bool` starting at offset
`off`. -/
private def extractTrueRuns (off : ℕ) : List Bool → List (ℕ × ℕ)
  | [] => []
  | false :: rest => extractTrueRuns (off + 1) rest
  | true :: rest =>
      let len := 1 + (rest.takeWhile (· == true)).length
      (off, off + len) :: extractTrueRuns (off + len) (rest.dropWhile (· == true))
termination_by bs => bs.length
decreasing_by
  · simp
  · have hlen := congrArg List.length
      (List.takeWhile_append_dropWhile (p := (· == true)) (l := rest))
    rw [List.length_append] at hlen
    simp only [List.length_cons]
    omega

private lemma mem_takeWhile_true :
    ∀ (L : List Bool) (x : Bool), x ∈ L.takeWhile (· == true) → x = true
  | [], _, hx => by simp at hx
  | a :: as, x, hx => by
    cases ha : a with
    | false => simp [List.takeWhile, ha] at hx
    | true =>
      simp only [List.takeWhile, ha, beq_self_eq_true, List.mem_cons] at hx
      rcases hx with rfl | hx'
      · rfl
      · exact mem_takeWhile_true as x hx'

private lemma extractTrueRuns_sum (off : ℕ) (bs : List Bool) :
    ((extractTrueRuns off bs).map fun p => p.2 - p.1).sum = bs.count true := by
  match bs with
  | [] => simp [extractTrueRuns]
  | false :: rest =>
    rw [extractTrueRuns, List.count_cons_of_ne (by decide)]
    exact extractTrueRuns_sum (off + 1) rest
  | true :: rest =>
    have hsplit := List.takeWhile_append_dropWhile (p := (· == true)) (l := rest)
    have hlen_lt : (rest.dropWhile (· == true)).length < (true :: rest).length := by
      have hl := congrArg List.length hsplit
      rw [List.length_append] at hl
      simp only [List.length_cons]
      omega
    have ih := extractTrueRuns_sum
      (off + (1 + (rest.takeWhile (· == true)).length)) (rest.dropWhile (· == true))
    have ht_count : (rest.takeWhile (· == true)).count true =
        (rest.takeWhile (· == true)).length := by
      rw [List.count_eq_length.2]
      intro x hx
      exact (mem_takeWhile_true rest x hx).symm
    have hrest_count : rest.count true =
        (rest.takeWhile (· == true)).length + (rest.dropWhile (· == true)).count true := by
      conv_lhs => rw [← hsplit, List.count_append, ht_count]
    rw [extractTrueRuns, List.map_cons, List.sum_cons, ih, List.count_cons_self, hrest_count]
    omega
termination_by bs.length
decreasing_by
  · simp
  · simp only [List.length_cons]
    omega

private lemma extractTrueRuns_ne_nil (off : ℕ) {bs : List Bool} (hb : bs[0]? = some true) :
    extractTrueRuns off bs ≠ [] := by
  cases bs with
  | nil => simp at hb
  | cons b rest =>
    simp only [List.getElem?_cons_zero, Option.some.injEq] at hb
    subst hb
    simp [extractTrueRuns]

private lemma extractTrueRuns_mem_and_pairwise (off : ℕ) :
    ∀ (bs : List Bool), (∀ b ∈ bs.getLast?, b = false) →
      (∀ p ∈ extractTrueRuns off bs,
        off ≤ p.1 ∧ p.1 < p.2 ∧ p.2 < off + bs.length ∧
          (∀ m, p.1 ≤ m → m < p.2 → bs[m - off]? = some true) ∧
          bs[p.2 - off]? = some false) ∧
      (extractTrueRuns off bs).Pairwise (fun p q => p.2 < q.1)
  | [], _ => by simp [extractTrueRuns]
  | false :: rest, hlast => by
    have hlast' : ∀ b ∈ rest.getLast?, b = false := by
      intro b hb
      apply hlast
      cases rest with
      | nil => simp at hb
      | cons _ _ => simpa [List.getLast?_cons_cons] using hb
    have ih := extractTrueRuns_mem_and_pairwise (off + 1) rest hlast'
    rw [extractTrueRuns]
    refine ⟨fun p hp => ?_, ih.2⟩
    obtain ⟨h1, h2, h3, h4, h5⟩ := ih.1 p hp
    refine ⟨by omega, h2, by simpa [List.length_cons] using by omega, ?_, ?_⟩
    · intro m hm1 hm2
      have hsub : m - off = (m - (off + 1)) + 1 := by omega
      rw [hsub, List.getElem?_cons_succ]
      exact h4 m hm1 hm2
    · have hsub : p.2 - off = (p.2 - (off + 1)) + 1 := by omega
      rw [hsub, List.getElem?_cons_succ]
      exact h5
  | true :: rest, hlast => by
    let t := rest.takeWhile (· == true)
    let d := rest.dropWhile (· == true)
    have hsplit : t ++ d = rest := List.takeWhile_append_dropWhile (p := (· == true)) (l := rest)
    have hd_ne : d ≠ [] := by
      intro hd
      rw [hd, List.append_nil] at hsplit
      have hlast_t : (true :: rest).getLast (List.cons_ne_nil _ _) = false :=
        hlast _ (List.getLast?_eq_some_getLast (List.cons_ne_nil _ _))
      have hmem_last : (true :: rest).getLast (List.cons_ne_nil _ _) ∈ true :: rest :=
        List.getLast_mem _
      rw [← hsplit, List.mem_cons] at hmem_last
      rcases hmem_last with htrue | hmem_t
      · rw [← hsplit] at hlast_t
        rw [htrue] at hlast_t
        cases hlast_t
      · have hbt := mem_takeWhile_true rest _ hmem_t
        rw [← hsplit] at hlast_t
        rw [hlast_t] at hbt
        cases hbt
    have hd_head : d.head hd_ne = false := by
      have hnh := List.head_dropWhile_not (· == true) hd_ne
      simpa [d] using hnh
    have hlast_d : ∀ b ∈ d.getLast?, b = false := by
      intro b hb
      apply hlast
      have hgl : (true :: rest).getLast? = d.getLast? := by
        have hcons : (true :: rest) = (true :: t) ++ d := by rw [← hsplit]; rfl
        rw [hcons, List.getLast?_append_of_ne_nil _ hd_ne]
      rw [hgl]
      exact hb
    have hlen_sum : t.length + d.length = rest.length := by
      have := congrArg List.length hsplit
      simpa [List.length_append] using this
    let len := 1 + t.length
    have hlen_lt : len < (true :: rest).length := by
      have hd_pos : 0 < d.length := List.length_pos_of_ne_nil hd_ne
      simp only [List.length_cons, len]
      omega
    have ih := extractTrueRuns_mem_and_pairwise (off + len) d hlast_d
    rw [extractTrueRuns]
    change (∀ p ∈ (off, off + len) :: extractTrueRuns (off + len) d, _) ∧
      ((off, off + len) :: extractTrueRuns (off + len) d).Pairwise (fun p q => p.2 < q.1)
    have hhead_spec : off ≤ off ∧ off < off + len ∧ off + len < off + (true :: rest).length ∧
        (∀ m, off ≤ m → m < off + len → (true :: rest)[m - off]? = some true) ∧
        (true :: rest)[(off + len) - off]? = some false := by
      refine ⟨le_rfl, by omega, by omega, ?_, ?_⟩
      · intro m hm1 hm2
        by_cases hm0 : m = off
        · subst hm0; simp
        · have hk : m - off = (m - off - 1) + 1 := by omega
          have hlt_t : m - off - 1 < t.length := by omega
          rw [hk, List.getElem?_cons_succ, ← hsplit, List.getElem?_append_left hlt_t]
          have hmt : t[m - off - 1] ∈ t := List.getElem_mem hlt_t
          have hteq : t[m - off - 1] = true := mem_takeWhile_true rest _ hmt
          simp [List.getElem?_eq_getElem hlt_t, hteq]
      · have hsub : (off + len) - off = t.length + 1 := by simp only [len]; omega
        rw [hsub, List.getElem?_cons_succ, ← hsplit, List.getElem?_append_right (le_refl _),
          Nat.sub_self]
        cases hd_eq : d with
        | nil => exact absurd hd_eq hd_ne
        | cons d₀ drest =>
          have hd₀ : d₀ = false := by simpa [hd_eq] using hd_head
          simp [hd₀]
    have htail_gt : ∀ p ∈ extractTrueRuns (off + len) d, off + len < p.1 := by
      intro p hp
      cases hd_eq : d with
      | nil => exact absurd hd_eq hd_ne
      | cons d₀ drest =>
        have hd₀ : d₀ = false := by
          simpa [hd_eq] using hd_head
        subst hd₀
        rw [hd_eq, extractTrueRuns] at hp
        have hlast_dr : ∀ b ∈ drest.getLast?, b = false := by
          intro b hb
          apply hlast_d
          rw [hd_eq]
          cases drest with
          | nil => simp at hb
          | cons _ _ => simpa [List.getLast?_cons_cons] using hb
        have hd_len : (rest.dropWhile (· == true)).length = drest.length + 1 := by
          change d.length = drest.length + 1
          simp [hd_eq]
        have ih' := (extractTrueRuns_mem_and_pairwise (off + len + 1) drest hlast_dr).1 p hp
        omega
    refine ⟨?_, List.pairwise_cons.2 ⟨htail_gt, ih.2⟩⟩
    intro p hp
    rw [List.mem_cons] at hp
    rcases hp with rfl | hp'
    · exact hhead_spec
    · obtain ⟨h1, h2, h3, h4, h5⟩ := ih.1 p hp'
      have hgt : off + len < p.1 := htail_gt p hp'
      have hget_shift : ∀ k, p.1 ≤ k → k < off + (true :: rest).length →
          (true :: rest)[k - off]? = d[k - (off + len)]? := by
        intro k hk1 hk2
        have hk_sub : k - off = (k - off - 1) + 1 := by omega
        have ht_le : t.length ≤ k - off - 1 := by omega
        rw [hk_sub, List.getElem?_cons_succ, ← hsplit, List.getElem?_append_right ht_le]
        congr 1
        dsimp only [len]
        omega
      have h3' : p.2 < off + (true :: rest).length := by
        simp only [List.length_cons]
        dsimp only [len] at h3
        omega
      refine ⟨by omega, h2, h3', ?_, ?_⟩
      · intro m hm1 hm2
        rw [hget_shift m hm1 (by omega)]
        exact h4 m hm1 hm2
      · rw [hget_shift p.2 (by omega) h3']
        exact h5
termination_by bs => bs.length
decreasing_by
  · simp
  · have htd := congrArg List.length
      (List.takeWhile_append_dropWhile (p := (· == true)) (l := rest))
    rw [List.length_append] at htd
    simp only [List.length_cons]
    omega
  · have htd := congrArg List.length
      (List.takeWhile_append_dropWhile (p := (· == true)) (l := rest))
    rw [List.length_append] at htd
    simp only [List.length_cons]
    omega

private lemma intervals_sum_le_span :
    ∀ (M : List (ℕ × ℕ)) (hne : M ≠ []),
      (∀ p ∈ M, p.1 ≤ p.2) →
      M.Pairwise (fun p q => p.2 < q.1) →
      (M.head hne).1 ≤ (M.getLast hne).2 ∧
        (M.map fun p => p.2 - p.1).sum ≤ (M.getLast hne).2 - (M.head hne).1
  | [], hne, _, _ => absurd rfl hne
  | [p], _, hle, _ => ⟨hle p (by simp), by simp⟩
  | p :: q :: rest, _, hle, hpw => by
    have hpw_cons := List.pairwise_cons.1 hpw
    have ih := intervals_sum_le_span (q :: rest) (List.cons_ne_nil _ _)
      (fun x hx => hle x (List.mem_cons_of_mem _ hx)) hpw_cons.2
    have hp_le : p.1 ≤ p.2 := hle p (by simp)
    have hpq : p.2 < q.1 := hpw_cons.1 q (by simp)
    have hhead_q : (q :: rest).head (List.cons_ne_nil _ _) = q := rfl
    have hlast_eq : (p :: q :: rest).getLast (List.cons_ne_nil _ _) =
        (q :: rest).getLast (List.cons_ne_nil _ _) :=
      List.getLast_cons (List.cons_ne_nil q rest)
    rw [hhead_q] at ih
    rw [hlast_eq, List.head_cons, List.map_cons, List.sum_cons]
    constructor <;> omega

/-- Split a list at the last element satisfying `p`, returning `(prefixUpToLast, suffixAfter)`.
If no element satisfies `p`, returns `([], xs)`. -/
private def splitLastAux {α : Type*} (p : α → Bool) : List α → List α × List α
  | [] => ([], [])
  | a :: as =>
    let res := splitLastAux p as
    if res.1.isEmpty then
      if p a then ([a], as) else ([], a :: as)
    else
      (a :: res.1, res.2)

private lemma splitLastAux_spec {α : Type*} (p : α → Bool) :
    ∀ (xs : List α),
      (splitLastAux p xs).1 ++ (splitLastAux p xs).2 = xs ∧
      (∀ y ∈ (splitLastAux p xs).2, p y = false) ∧
      (∀ hne : (splitLastAux p xs).1 ≠ [], p ((splitLastAux p xs).1.getLast hne) = true)
  | [] => by simp [splitLastAux]
  | a :: as => by
    have ih := splitLastAux_spec p as
    dsimp [splitLastAux]
    split_ifs with h1 h2
    · have hnil : (splitLastAux p as).1 = [] := List.isEmpty_iff.1 h1
      have h2eq : (splitLastAux p as).2 = as := by
        have happ := ih.1
        rw [hnil, List.nil_append] at happ
        exact happ
      refine ⟨rfl, ?_, ?_⟩
      · intro y hy
        rw [← h2eq] at hy
        exact ih.2.1 y hy
      · intro _
        simpa using h2
    · have hnil : (splitLastAux p as).1 = [] := List.isEmpty_iff.1 h1
      have h2eq : (splitLastAux p as).2 = as := by
        have happ := ih.1
        rw [hnil, List.nil_append] at happ
        exact happ
      refine ⟨rfl, ?_, fun hne => absurd rfl hne⟩
      intro y hy
      rw [List.mem_cons] at hy
      rcases hy with rfl | hy'
      · exact Bool.eq_false_iff.mpr h2
      · rw [← h2eq] at hy'
        exact ih.2.1 y hy'
    · have hne_as : (splitLastAux p as).1 ≠ [] := fun h => h1 (List.isEmpty_iff.2 h)
      refine ⟨by simp [ih.1], ih.2.1, ?_⟩
      intro _
      rw [List.getLast_cons hne_as]
      exact ih.2.2 hne_as

private lemma splitLastAux_length_snd_le {α : Type*} (p : α → Bool) (xs : List α) :
    (splitLastAux p xs).2.length ≤ xs.length := by
  have h := congrArg List.length (splitLastAux_spec p xs).1
  rw [List.length_append] at h
  omega

/-- Greedily group a list of items by jumping from each head to the last element sharing the same
`comp` value, returning pairs `(head, restOfGroup)` representing non-empty contiguous blocks. -/
private def greedyGroups {α C : Type*} [DecidableEq C] (comp : α → C) :
    List α → List (α × List α)
  | [] => []
  | s :: rest =>
    let sp := splitLastAux (fun a => decide (comp a = comp s)) rest
    (s, sp.1) :: greedyGroups comp sp.2
termination_by xs => xs.length
decreasing_by
  have hle := splitLastAux_length_snd_le (fun a => decide (comp a = comp s)) rest
  simp only [List.length_cons]
  omega

private lemma greedyGroups_flatten {α C : Type*} [DecidableEq C] (comp : α → C) :
    ∀ (xs : List α),
      ((greedyGroups comp xs).map fun g => g.1 :: g.2).flatten = xs
  | [] => by simp [greedyGroups]
  | s :: rest => by
    have hsp := splitLastAux_spec (fun a => decide (comp a = comp s)) rest
    have ih := greedyGroups_flatten comp
      (splitLastAux (fun a => decide (comp a = comp s)) rest).2
    rw [greedyGroups, List.map_cons, List.flatten_cons, ih]
    change s :: ((splitLastAux (fun a => decide (comp a = comp s)) rest).1 ++
      (splitLastAux (fun a => decide (comp a = comp s)) rest).2) = s :: rest
    rw [hsp.1]
termination_by xs => xs.length
decreasing_by
  have hle' := splitLastAux_length_snd_le (fun a => decide (comp a = comp s)) rest
  simp only [List.length_cons]
  omega

private lemma greedyGroups_ne_nil {α C : Type*} [DecidableEq C] (comp : α → C)
    {xs : List α} (hne : xs ≠ []) : greedyGroups comp xs ≠ [] := by
  cases xs with
  | nil => exact absurd rfl hne
  | cons s rest => simp [greedyGroups]

private lemma greedyGroups_mem_sublist {α C : Type*} [DecidableEq C] (comp : α → C)
    (xs : List α) {g : α × List α} (hg : g ∈ greedyGroups comp xs) :
    (g.1 :: g.2).Sublist xs := by
  have hflat : ((greedyGroups comp xs).map fun g => g.1 :: g.2).flatten = xs :=
    greedyGroups_flatten comp xs
  rw [← hflat]
  exact List.sublist_flatten_of_mem (List.mem_map_of_mem hg)

private lemma greedyGroups_comp_last_eq_head {α C : Type*} [DecidableEq C] (comp : α → C) :
    ∀ (xs : List α) (g : α × List α), g ∈ greedyGroups comp xs →
      comp ((g.1 :: g.2).getLast (List.cons_ne_nil _ _)) = comp g.1
  | [], g, hg => by simp [greedyGroups] at hg
  | s :: rest, g, hg => by
    rw [greedyGroups, List.mem_cons] at hg
    rcases hg with rfl | hg'
    · dsimp
      have hsp := splitLastAux_spec (fun a => decide (comp a = comp s)) rest
      by_cases hnil : (splitLastAux (fun a => decide (comp a = comp s)) rest).1 = []
      · simp [hnil]
      · rw [List.getLast_cons hnil]
        simpa using hsp.2.2 hnil
    · exact greedyGroups_comp_last_eq_head comp
        (splitLastAux (fun a => decide (comp a = comp s)) rest).2 g hg'
termination_by xs => xs.length
decreasing_by
  have hle := splitLastAux_length_snd_le (fun a => decide (comp a = comp s)) rest
  simp only [List.length_cons]
  omega

private lemma greedyGroups_nodup_comp {α C : Type*} [DecidableEq C] (comp : α → C) :
    ∀ (xs : List α), ((greedyGroups comp xs).map fun g => comp g.1).Nodup
  | [] => by simp [greedyGroups]
  | s :: rest => by
    let p : α → Bool := fun a => decide (comp a = comp s)
    have hsp := splitLastAux_spec p rest
    have ih := greedyGroups_nodup_comp comp (splitLastAux p rest).2
    rw [greedyGroups, List.map_cons, List.nodup_cons]
    refine ⟨?_, ih⟩
    intro hmem
    rw [List.mem_map] at hmem
    obtain ⟨g, hg, hcomp⟩ := hmem
    have hsub : (g.1 :: g.2).Sublist (splitLastAux p rest).2 :=
      greedyGroups_mem_sublist comp (splitLastAux p rest).2 hg
    have hg1 : g.1 ∈ (splitLastAux p rest).2 := hsub.mem (by simp)
    have hpf : p g.1 = false := hsp.2.1 g.1 hg1
    simp only [p, decide_eq_false_iff_not] at hpf
    exact hpf hcomp
termination_by xs => xs.length
decreasing_by
  have hle := splitLastAux_length_snd_le (fun a => decide (comp a = comp s)) rest
  simp only [List.length_cons]
  omega

end ListHelpers

/-! ### 3. The Chaining Lemma (`lem:chain`) -/

section Chaining

private lemma cycle_rotate_edges_at {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {u₀ : V} {C : G.Walk u₀ u₀} (hC : C.IsCycle) {k : ℕ} (hk : k < C.length) :
    let u := C.getVert k
    let hu : u ∈ C.support := C.getVert_mem_support k
    let C' := C.rotate u hu
    C'.IsCycle ∧ C'.length = C.length ∧ C'.edges ~r C.edges ∧
      C'.edges = C.edges.drop k ++ C.edges.take k := by
  intro u hu C'
  refine ⟨(Walk.isCycle_rotate hu).mpr hC, C.length_rotate u hu, C.rotate_edges u hu, ?_⟩
  have h3 := hC.three_le_length
  have hsupp_len : C.support.length = C.length + 1 := Walk.length_support C
  have hk_supp : k < C.support.length := by omega
  have hget_k : C.support[k]'hk_supp = u :=
    (Walk.getVert_eq_support_getElem C (by omega)).symm
  have hlt_ne : ∀ j (hj : j < k), C.support[j]'(by omega) ≠ u := by
    intro j hj heq
    have hj_le : j ≤ C.length - 1 := by omega
    have hk_le : k ≤ C.length - 1 := by omega
    have hjv : C.support[j]'(by omega) = C.getVert j :=
      (Walk.getVert_eq_support_getElem C (by omega)).symm
    rw [hjv] at heq
    have hjk := hC.getVert_injOn' hj_le hk_le heq
    omega
  have hidx : C.support.idxOf u = k :=
    list_idxOf_eq_of_lt C.support k hk_supp u hget_k hlt_ne
  have htake_len : (C.takeUntil u hu).edges.length = k := by
    rw [Walk.length_edges, Walk.length_takeUntil, hidx]
  have happ_edges : (C.takeUntil u hu).edges ++ (C.dropUntil u hu).edges = C.edges := by
    rw [← Walk.edges_append, C.take_spec hu]
  have htake_eq : (C.takeUntil u hu).edges = C.edges.take k := by
    rw [← happ_edges]
    exact (List.take_left' htake_len).symm
  have hdrop_eq : (C.dropUntil u hu).edges = C.edges.drop k := by
    rw [← happ_edges]
    exact (List.drop_left' htake_len).symm
  change ((C.dropUntil u hu).append (C.takeUntil u hu)).edges = _
  rw [Walk.edges_append, hdrop_eq, htake_eq]

private lemma walk_reachable_deleteEdges_of_edges_not_mem {V : Type*} {G : SimpleGraph V}
    (F : Set (Sym2 V)) {v₀ : V} (C' : G.Walk v₀ v₀) {l r : ℕ} (hlr : l ≤ r)
    (hr : r ≤ C'.length)
    (hnot : ∀ m, l ≤ m → m < r → ∀ e ∈ C'.edges[m]?, e ∉ F) :
    (G.deleteEdges F).Reachable (C'.getVert l) (C'.getVert r) := by
  have hvert : (C'.drop l).getVert (r - l) = C'.getVert r := by
    rw [Walk.drop_getVert]
    congr 1
    omega
  let W : G.Walk (C'.getVert l) (C'.getVert r) := ((C'.drop l).take (r - l)).copy rfl hvert
  have hW_disj : ∀ e ∈ W.edges, e ∉ F := by
    intro e he
    have he' : e ∈ (C'.edges.drop l).take (r - l) := by
      simpa [W, Walk.edges_copy, Walk.edges_take, Walk.edges_drop] using he
    obtain ⟨j, hj, hje⟩ := List.mem_iff_getElem.1 he'
    have hj_lt : j < r - l := by
      have := hj
      simp only [List.length_take, List.length_drop, Walk.length_edges] at this
      omega
    have hlj : l + j < C'.edges.length := by
      rw [Walk.length_edges]
      omega
    have hget : ((C'.edges.drop l).take (r - l))[j]'hj = C'.edges[l + j]'hlj := by
      rw [List.getElem_take, List.getElem_drop]
    rw [hget] at hje
    refine hnot (l + j) (by omega) (by omega) e ?_
    rw [List.getElem?_eq_getElem hlj, hje, Option.mem_def]
  exact (W.toDeleteEdges F hW_disj).reachable

/-- No-Shortcut Claim (`lem:chain`, equation `(chain-segment)`): if `l < r < g`, edge `r` of `C'`
lies in `F`, and `C'.getVert l` and `C'.getVert r` lie in the same component of
`H := G.deleteEdges F`, then `r - l ≤ H.dist (C'.getVert l) (C'.getVert r)`. -/
private lemma no_shortcut_claim {V : Type*} {G : SimpleGraph V} {g : ℕ} {F : Finset (Sym2 V)}
    (hF_girth : ∀ e ∈ F, edgeGirth G e = (g : ℕ∞))
    {v₀ : V} {C' : G.Walk v₀ v₀} (hC' : C'.IsCycle) (hClen' : C'.length = g)
    {l r : ℕ} (hlr : l < r) (hr : r < g)
    (hf : C'.edges[r]'(by rw [Walk.length_edges, hClen']; exact hr) ∈ F)
    (hreach : (G.deleteEdges (F : Set (Sym2 V))).Reachable (C'.getVert l) (C'.getVert r)) :
    r - l ≤ (G.deleteEdges (F : Set (Sym2 V))).dist (C'.getVert l) (C'.getVert r) := by
  classical
  let H := G.deleteEdges (F : Set (Sym2 V))
  obtain ⟨Q, _, hQlen⟩ := hreach.exists_path_of_dist
  let QG : G.Walk (C'.getVert l) (C'.getVert r) := Q.mapLe (G.deleteEdges_le _)
  let R' : G.Walk (C'.getVert r) (C'.getVert l) := (C'.drop r).append (C'.take l)
  let W : G.Walk (C'.getVert l) (C'.getVert l) := QG.append R'
  let f : Sym2 V := C'.edges[r]'(by rw [Walk.length_edges, hClen']; exact hr)
  have hf_not_QG : f ∉ QG.edges := by
    intro hmem
    rw [Walk.edges_mapLe_eq_edges] at hmem
    have hf_set : f ∈ (F : Set (Sym2 V)) := Finset.mem_coe.mpr hf
    revert hf_set hmem
    induction f using Sym2.ind with
    | _ a b =>
      intro hmem hf_set
      have hadj : H.Adj a b := Q.adj_of_mem_edges hmem
      rw [deleteEdges_adj] at hadj
      exact hadj.2 hf_set
  have hR'_edges : R'.edges = C'.edges.drop r ++ C'.edges.take l := by
    simp [R', Walk.edges_append, Walk.edges_drop, Walk.edges_take]
  have hR'_sub : R'.edges.Sublist (C'.edges.drop r ++ C'.edges.take r) := by
    rw [hR'_edges]
    refine List.Sublist.append (List.Sublist.refl _) ?_
    have htake : C'.edges.take l = (C'.edges.take r).take l := by
      rw [List.take_take, min_eq_left hlr.le]
    rw [htake]
    exact List.take_sublist l (C'.edges.take r)
  have hR'_nodup : R'.edges.Nodup := by
    have hrot : (C'.edges.drop r ++ C'.edges.take r).Perm C'.edges := by
      have : C'.edges.take r ++ C'.edges.drop r = C'.edges := List.take_append_drop r C'.edges
      conv_rhs => rw [← this]
      exact List.perm_append_comm
    exact (hrot.nodup_iff.mpr hC'.edges_nodup).sublist hR'_sub
  have hf_R' : f ∈ R'.edges := by
    rw [hR'_edges, List.mem_append]
    left
    have hr' : r < C'.edges.length := by rw [Walk.length_edges, hClen']; exact hr
    have hmem_drop : C'.edges[r]'hr' = (C'.edges.drop r)[0]'(by simp; omega) := by
      simp
    rw [show f = C'.edges[r]'hr' from rfl, hmem_drop]
    exact List.getElem_mem _
  have hcount : W.edges.count f = 1 := by
    rw [Walk.edges_append, List.count_append, List.count_eq_zero.2 hf_not_QG,
      List.count_eq_one_of_mem hR'_nodup hf_R']
  have hle_girth := edgeGirth_le_length_of_closed_walk hcount
  rw [hF_girth f hf] at hle_girth
  have hW_len : W.length =
      (G.deleteEdges (F : Set (Sym2 V))).dist (C'.getVert l) (C'.getVert r) + (g - r + l) := by
    have hl_le : l ≤ C'.length := by omega
    have hr_le : r ≤ C'.length := by omega
    rw [Walk.length_append, Walk.length_mapLe, hQlen]
    simp only [R', Walk.length_append, Walk.drop_length, Walk.take_length, hClen',
      min_eq_left (by omega : l ≤ g)]
  rw [hW_len] at hle_girth
  norm_cast at hle_girth
  omega

/-- Chaining Lemma (`lem:chain`): given `G`, `g`, `F` where every edge in `F` has edge-girth `g`,
every edge in `E(G) \ F` has a realizing cycle disjoint from `F`, and `C` is a `g`-cycle with
`1 ≤ a ≤ g - 1` edges in `F`, the remaining sequence `T := (G.edgeFinset \ F).val.map (edgeGirth G)`
is realizable and admits a connected realization `G'` on `Fin n` with two vertices at distance at
least `g - a`. -/
theorem chaining_lemma {V : Type*} [Finite V] [DecidableEq V] {G : SimpleGraph V}
    [Fintype G.edgeSet] {g : ℕ} {F : Finset (Sym2 V)}
    (hF_girth : ∀ e ∈ F, edgeGirth G e = (g : ℕ∞))
    (havoid : ∀ e ∈ G.edgeFinset \ F, ∃ (u : V) (C : G.Walk u u),
      C.IsCycle ∧ e ∈ C.edges ∧ (C.length : ℕ∞) = edgeGirth G e ∧ ∀ f ∈ C.edges, f ∉ F)
    {u₀ : V} {C : G.Walk u₀ u₀} (hC : C.IsCycle) (hClen : C.length = g)
    (ha1 : 1 ≤ (C.edges.filter (· ∈ F)).length)
    (hag : (C.edges.filter (· ∈ F)).length ≤ g - 1) :
    let T := (G.edgeFinset \ F).val.map (edgeGirth G)
    Realizable T ∧ ∃ (n : ℕ) (G' : SimpleGraph (Fin n)) (x y : Fin n),
      G'.Connected ∧ edgeGirthSeq G' = T ∧ g - (C.edges.filter (· ∈ F)).length ≤ G'.dist x y := by
  classical
  have : Fintype V := Fintype.ofFinite V
  intro T
  let H := G.deleteEdges (F : Set (Sym2 V))
  have : Fintype H.edgeSet := Fintype.ofFinite _
  have : Fintype H.ConnectedComponent := Fintype.ofFinite _
  have : ∀ c : H.ConnectedComponent, Fintype c.supp := fun _ => Fintype.ofFinite _
  have hpres : ∀ e ∈ G.edgeFinset \ F, edgeGirth H e = edgeGirth G e := fun e he =>
    edgeGirth_deleteEdges_eq_of_disjoint (havoid e he)
  have hseq_H : edgeGirthSeq H = T := by
    rw [edgeGirthSeq_eq_map H, edgeFinset_deleteEdges]
    exact Multiset.map_congr rfl fun e he => hpres e he
  have hT_real : Realizable T := realizable_of_edgeGirthSeq_eq hseq_H
  let a := (C.edges.filter (· ∈ F)).length
  have hCedges_len : C.edges.length = g := by rw [Walk.length_edges, hClen]
  have hC_ne : C.edges ≠ [] := by
    intro hemp
    have := hC.three_le_length
    rw [← Walk.length_edges, hemp] at this
    simp at this
  let bs₀ : List Bool := C.edges.map fun e => decide (e ∉ F)
  have hbs₀_len : bs₀.length = g := by simp [bs₀, hCedges_len]
  have hbs₀_ne : bs₀ ≠ [] := by simp [bs₀, hC_ne]
  have htrue₀ : true ∈ bs₀ := by
    have hpos : 0 < (C.edges.filter fun e => decide (e ∉ F)).length := by
      have hpart := list_filter_complement_length (fun e => decide (e ∈ F)) C.edges
      have hcomp : (C.edges.filter fun e => !decide (e ∈ F)) =
          C.edges.filter fun e => decide (e ∉ F) := by
        simp
      rw [hcomp] at hpart
      omega
    obtain ⟨e, he⟩ := List.length_pos_iff_exists_mem.1 hpos
    rw [List.mem_filter] at he
    rw [List.mem_map]
    exact ⟨e, he.1, by simp [he.2]⟩
  have hfalse₀ : false ∈ bs₀ := by
    obtain ⟨e, he⟩ := List.length_pos_iff_exists_mem.1 ha1
    rw [List.mem_filter] at he
    rw [List.mem_map]
    exact ⟨e, he.1, by simp [he.2]⟩
  obtain ⟨k, hk_bs, hkt, hkf⟩ := exists_boundary_index bs₀ hbs₀_ne htrue₀ hfalse₀
  have hk_lt : k < C.length := by omega
  let C' := C.rotate (C.getVert k) (C.getVert_mem_support k)
  have hrot := cycle_rotate_edges_at hC hk_lt
  have hC' : C'.IsCycle := hrot.1
  have hClen' : C'.length = g := hrot.2.1.trans hClen
  have hrot_edges : C'.edges ~r C.edges := hrot.2.2.1
  have hC'edges_eq : C'.edges = C.edges.drop k ++ C.edges.take k := hrot.2.2.2
  have hC'edges_len : C'.edges.length = g := by rw [Walk.length_edges, hClen']
  have ha' : (C'.edges.filter fun e => decide (e ∈ F)).length = a :=
    (hrot_edges.perm.filter _).length_eq
  let bs : List Bool := C'.edges.map fun e => decide (e ∉ F)
  have hbs_len : bs.length = g := by simp [bs, hC'edges_len]
  have hbs_eq : bs = bs₀.drop k ++ bs₀.take k := by
    simp [bs, bs₀, hC'edges_eq, List.map_append, List.map_drop, List.map_take]
  have hbs_head : bs[0]? = some true := by
    have h0_lt : 0 < (bs₀.drop k).length := by simp [hbs₀_len]; omega
    rw [hbs_eq, List.getElem?_append_left h0_lt, List.getElem?_eq_getElem h0_lt]
    congr 1
    simpa using hkt
  have hbs_last : ∀ b ∈ bs.getLast?, b = false := by
    intro b hb
    have hbs_ne : bs ≠ [] := by
      intro hemp
      rw [hemp] at hbs_head
      simp at hbs_head
    have hgl : bs.getLast? =
        some (bs[bs.length - 1]'(by rw [hbs_len]; have := hC.three_le_length; omega)) := by
      rw [List.getLast?_eq_some_getLast hbs_ne, List.getLast_eq_getElem]
    rw [hgl, Option.mem_some_iff] at hb
    rw [← hb]
    by_cases hk0 : k = 0
    · simp only [hk0, ite_true] at hkf
      have : bs[bs.length - 1]'(by rw [hbs_len]; omega) = bs₀[bs₀.length - 1]'(by omega) := by
        simp [hbs_eq, hk0, hbs₀_len]
      rw [this, hkf]
    · simp only [hk0, ite_false] at hkf
      have hge : (bs₀.drop k).length ≤ bs.length - 1 := by
        rw [hbs_len, List.length_drop, hbs₀_len]
        omega
      have hlen_lt : bs.length - 1 < (bs₀.drop k ++ bs₀.take k).length := by
        rw [← hbs_eq]; omega
      have hidx : (bs₀.drop k ++ bs₀.take k)[bs.length - 1]'hlen_lt =
          bs₀[k - 1]'(by omega) := by
        rw [List.getElem_append_right hge, List.getElem_take]
        congr 1
        rw [hbs_len, List.length_drop, hbs₀_len]
        omega
      have hcast : bs[bs.length - 1]'(by rw [hbs_len]; omega) =
          (bs₀.drop k ++ bs₀.take k)[bs.length - 1]'hlen_lt := by
        simp [hbs_eq]
      rw [hcast, hidx, hkf]
  let arcs : List (ℕ × ℕ) := extractTrueRuns 0 bs
  have harcs_ne : arcs ≠ [] := extractTrueRuns_ne_nil 0 hbs_head
  have harcs_sum : (arcs.map fun p => p.2 - p.1).sum = g - a := by
    rw [extractTrueRuns_sum, list_count_true_map]
    have hpart := list_filter_complement_length (fun e => decide (e ∈ F)) C'.edges
    have hcomp : (C'.edges.filter fun e => !decide (e ∈ F)) =
        C'.edges.filter fun e => decide (e ∉ F) := by
      simp
    rw [hcomp] at hpart
    omega
  have harcs_spec := extractTrueRuns_mem_and_pairwise 0 bs hbs_last
  have harcs_reach : ∀ p ∈ arcs, H.Reachable (C'.getVert p.1) (C'.getVert p.2) := by
    intro p hp
    obtain ⟨_, hp12, hp2g, htrue_m, _⟩ := harcs_spec.1 p hp
    refine walk_reachable_deleteEdges_of_edges_not_mem (F : Set (Sym2 V)) C'
      (le_of_lt hp12) (by rw [hClen', ← hbs_len]; omega) ?_
    intro m hm1 hm2 e he
    have htm := htrue_m m hm1 hm2
    simp only [Nat.sub_zero] at htm
    have hm_lt : m < C'.edges.length := by rw [Walk.length_edges, hClen', ← hbs_len]; omega
    have he_eq : C'.edges[m]'hm_lt = e := by
      rw [List.getElem?_eq_getElem hm_lt, Option.mem_def, Option.some.injEq] at he
      exact he
    rw [List.getElem?_map, List.getElem?_eq_getElem hm_lt] at htm
    simp only [Option.map_some, Option.some.injEq, decide_eq_true_eq, he_eq] at htm
    exact htm
  let compOf : (ℕ × ℕ) → H.ConnectedComponent := fun p => H.connectedComponentMk (C'.getVert p.1)
  let groups : List ((ℕ × ℕ) × List (ℕ × ℕ)) := greedyGroups compOf arcs
  have hgroups_ne : groups ≠ [] := greedyGroups_ne_nil compOf harcs_ne
  let mkStep : {grp : (ℕ × ℕ) × List (ℕ × ℕ) // grp ∈ groups} → ChainStep H := fun ⟨grp, hgrp⟩ =>
    let p₁ := grp.1
    let p₂ := (grp.1 :: grp.2).getLast (List.cons_ne_nil _ _)
    have hp₂_mem : p₂ ∈ arcs :=
      (greedyGroups_mem_sublist compOf arcs hgrp).mem (List.getLast_mem _)
    have hcomp_eq : compOf p₂ = compOf p₁ :=
      greedyGroups_comp_last_eq_head compOf arcs grp hgrp
    have hy_supp : C'.getVert p₂.2 ∈ (compOf p₁).supp := by
      rw [ConnectedComponent.mem_supp_iff]
      exact (ConnectedComponent.sound (harcs_reach p₂ hp₂_mem).symm).trans hcomp_eq
    ⟨compOf p₁, ⟨C'.getVert p₁.1, rfl⟩, ⟨C'.getVert p₂.2, hy_supp⟩⟩
  let chain : List (ChainStep H) := groups.attach.map mkStep
  have hchain_ne : chain ≠ [] := by
    intro hemp
    apply hgroups_ne
    simpa [chain] using hemp
  have hchain_comp : chain.map ChainStep.comp = groups.map fun grp => compOf grp.1 := by
    dsimp [chain]
    rw [List.map_map]
    exact list_map_attach groups (fun grp => compOf grp.1)
  have hchain_nodup : (chain.map ChainStep.comp).Nodup := by
    rw [hchain_comp]
    exact greedyGroups_nodup_comp compOf arcs
  have hstep_bound : ∀ x : {grp : (ℕ × ℕ) × List (ℕ × ℕ) // grp ∈ groups},
      ((x.1.1 :: x.1.2).map fun p => p.2 - p.1).sum ≤
        H.dist (mkStep x).entry.1 (mkStep x).exit.1 := by
    rintro ⟨grp, hgrp⟩
    let L := grp.1 :: grp.2
    have hne : L ≠ [] := List.cons_ne_nil _ _
    have hsub : L.Sublist arcs := greedyGroups_mem_sublist compOf arcs hgrp
    have hspan := intervals_sum_le_span L hne
      (fun p hp => le_of_lt (harcs_spec.1 p (hsub.mem hp)).2.1)
      (harcs_spec.2.sublist hsub)
    let p₁ := grp.1
    let p₂ := L.getLast hne
    have hp₁_mem : p₁ ∈ arcs := hsub.mem (by simp [L, p₁])
    have hp₂_mem : p₂ ∈ arcs := hsub.mem (List.getLast_mem _)
    have hp₁_lt : p₁.1 < p₁.2 := (harcs_spec.1 p₁ hp₁_mem).2.1
    dsimp only [p₁] at hp₁_lt
    have hp₁_pos : 1 ≤ (L.map fun p => p.2 - p.1).sum := by
      simp only [L, List.map_cons, List.sum_cons]
      omega
    have hspan1 : (L.head hne).1 ≤ (L.getLast hne).2 := hspan.1
    have hspan2 : (L.map fun p => p.2 - p.1).sum ≤ (L.getLast hne).2 - (L.head hne).1 := hspan.2
    have hhead_eq : L.head hne = p₁ := rfl
    have hlast_eq : L.getLast hne = p₂ := rfl
    rw [hhead_eq, hlast_eq] at hspan1 hspan2
    have hp₁_lt_p₂ : p₁.1 < p₂.2 := by omega
    obtain ⟨_, _, hp₂_lt_bs, _, hp₂_false⟩ := harcs_spec.1 p₂ hp₂_mem
    have hp₂_lt_g : p₂.2 < g := by rw [← hbs_len]; omega
    have hf_p₂ : C'.edges[p₂.2]'(by rw [Walk.length_edges, hClen']; exact hp₂_lt_g) ∈ F := by
      simp only [Nat.sub_zero] at hp₂_false
      have hm_lt : p₂.2 < C'.edges.length := by rw [Walk.length_edges, hClen']; exact hp₂_lt_g
      rw [List.getElem?_map, List.getElem?_eq_getElem hm_lt] at hp₂_false
      simp only [Option.map_some, Option.some.injEq, decide_eq_false_iff_not, Decidable.not_not]
        at hp₂_false
      exact hp₂_false
    have hreach_p₁_p₂ : H.Reachable (C'.getVert p₁.1) (C'.getVert p₂.2) :=
      (mkStep ⟨grp, hgrp⟩).comp.reachable_of_mem_supp
        (mkStep ⟨grp, hgrp⟩).entry.2 (mkStep ⟨grp, hgrp⟩).exit.2
    have hnosc := no_shortcut_claim hF_girth hC' hClen' hp₁_lt_p₂ hp₂_lt_g hf_p₂ hreach_p₁_p₂
    exact hspan2.trans hnosc
  have hsum_ge : g - a ≤ (chain.map fun s => H.dist s.entry.1 s.exit.1).sum := by
    have h1 : (arcs.map fun p => p.2 - p.1).sum =
        (groups.attach.map fun x => ((x.1.1 :: x.1.2).map fun p => p.2 - p.1).sum).sum := by
      have hflat := greedyGroups_flatten compOf arcs
      conv_lhs => rw [← hflat, List.map_flatten, List.sum_flatten, List.map_map, List.map_map]
      congr 1
      exact (list_map_attach groups
        (fun grp => ((grp.1 :: grp.2).map fun p => p.2 - p.1).sum)).symm
    rw [← harcs_sum, h1]
    dsimp [chain]
    rw [List.map_map]
    exact list_sum_le_sum _ _ groups.attach fun x _ => hstep_bound x
  let visited : List H.ConnectedComponent := chain.map ChainStep.comp
  let tail : List (Σ c : H.ConnectedComponent, c.supp) :=
    ((Finset.univ : Finset H.ConnectedComponent).toList.filter fun c => decide (c ∉ visited)).map
      fun c => ⟨c, ⟨c.out, c.out_eq⟩⟩
  have htail_fst : tail.map Sigma.fst =
      (Finset.univ : Finset H.ConnectedComponent).toList.filter fun c => decide (c ∉ visited) := by
    simp [tail, Function.comp_def]
  have htail_nodup : (tail.map Sigma.fst).Nodup := by
    rw [htail_fst]
    exact (Finset.nodup_toList _).filter _
  have hdisj : List.Disjoint (chain.map ChainStep.comp) (tail.map Sigma.fst) := by
    intro c hc1 hc2
    rw [htail_fst, List.mem_filter] at hc2
    simp only [decide_eq_true_eq] at hc2
    exact hc2.2 hc1
  have hnodup_all : (chain.map ChainStep.comp ++ tail.map Sigma.fst).Nodup :=
    List.nodup_append.2 ⟨hchain_nodup, htail_nodup, fun a ha b hb hab => hdisj ha (hab ▸ hb)⟩
  have hmem_all : ∀ c : H.ConnectedComponent,
      c ∈ chain.map ChainStep.comp ++ tail.map Sigma.fst := by
    intro c
    rw [List.mem_append]
    by_cases hc : c ∈ visited
    · exact .inl hc
    · right
      rw [htail_fst, List.mem_filter]
      exact ⟨Finset.mem_toList.mpr (Finset.mem_univ c), decide_eq_true hc⟩
  let acc := rejoinChain chain tail
  have hacc_conn : acc.graph.Connected := rejoinChain_connected hchain_ne tail
  have hacc_seq : edgeGirthSeq acc.graph = T :=
    (rejoinChain_edgeGirthSeq_of_nodup hchain_ne hnodup_all hmem_all).trans hseq_H
  have hacc_dist : g - a ≤ acc.graph.dist acc.startVert acc.endVert := by
    rw [rejoinChain_dist_eq_H hchain_ne tail]
    exact hsum_ge
  let n := Fintype.card acc.Vert
  let e : acc.Vert ≃ Fin n := Fintype.equivFin acc.Vert
  let G' : SimpleGraph (Fin n) := acc.graph.map e.toEmbedding
  let φ : acc.graph ≃g G' :=
    { toEquiv := e
      map_rel_iff' := by
        intro u v
        change (SimpleGraph.map e.toEmbedding acc.graph).Adj (e u) (e v) ↔ acc.graph.Adj u v
        rw [SimpleGraph.map_adj]
        constructor
        · rintro ⟨u', v', huv, hu, hv⟩
          have hu' : u' = u := e.injective hu
          have hv' : v' = v := e.injective hv
          rwa [← hu', ← hv']
        · exact fun huv => ⟨u, v, huv, rfl, rfl⟩ }
  refine ⟨hT_real, n, G', φ acc.startVert, φ acc.endVert,
    (Iso.connected_iff φ).mp hacc_conn, (Iso.edgeGirthSeq_eq φ).symm.trans hacc_seq, ?_⟩
  rw [φ.dist_eq acc.startVert acc.endVert]
  exact hacc_dist

/-- Diameter bound of the Chaining Lemma (`lem:chain`): `g - a ≤ maxDiam T`. -/
theorem chaining_maxDiam {V : Type*} [Finite V] [DecidableEq V] {G : SimpleGraph V}
    [Fintype G.edgeSet] {g : ℕ} {F : Finset (Sym2 V)}
    (hF_girth : ∀ e ∈ F, edgeGirth G e = (g : ℕ∞))
    (havoid : ∀ e ∈ G.edgeFinset \ F, ∃ (u : V) (C : G.Walk u u),
      C.IsCycle ∧ e ∈ C.edges ∧ (C.length : ℕ∞) = edgeGirth G e ∧ ∀ f ∈ C.edges, f ∉ F)
    {u₀ : V} {C : G.Walk u₀ u₀} (hC : C.IsCycle) (hClen : C.length = g)
    (ha1 : 1 ≤ (C.edges.filter (· ∈ F)).length)
    (hag : (C.edges.filter (· ∈ F)).length ≤ g - 1) :
    g - (C.edges.filter (· ∈ F)).length ≤ maxDiam ((G.edgeFinset \ F).val.map (edgeGirth G)) := by
  obtain ⟨_, n, G', x, y, hG'conn, hG'seq, hdist⟩ :=
    chaining_lemma hF_girth havoid hC hClen ha1 hag
  have : Nonempty (Fin n) := hG'conn.nonempty
  have hdiam_le : G'.dist x y ≤ G'.diam :=
    dist_le_diam (connected_iff_ediam_ne_top.mp hG'conn)
  exact hdist.trans (hdiam_le.trans (diam_le_maxDiam hG'conn hG'seq))

/-- Finite realizability of the remaining edge-girth sequence in the Chaining Lemma
(`lem:chain`). -/
theorem chaining_finiteRealizable {V : Type*} [Finite V] [DecidableEq V] {G : SimpleGraph V}
    [Fintype G.edgeSet] {g : ℕ} {F : Finset (Sym2 V)}
    (hF_girth : ∀ e ∈ F, edgeGirth G e = (g : ℕ∞))
    (havoid : ∀ e ∈ G.edgeFinset \ F, ∃ (u : V) (C : G.Walk u u),
      C.IsCycle ∧ e ∈ C.edges ∧ (C.length : ℕ∞) = edgeGirth G e ∧ ∀ f ∈ C.edges, f ∉ F)
    {u₀ : V} {C : G.Walk u₀ u₀} (hC : C.IsCycle) (hClen : C.length = g)
    (ha1 : 1 ≤ (C.edges.filter (· ∈ F)).length)
    (hag : (C.edges.filter (· ∈ F)).length ≤ g - 1) :
    FiniteRealizable ((G.edgeFinset \ F).val.map (edgeGirth G)) := by
  refine ⟨(chaining_lemma hF_girth havoid hC hClen ha1 hag).1, fun k hk => ?_⟩
  obtain ⟨e, he, rfl⟩ := Multiset.mem_map.1 hk
  obtain ⟨u, C_e, _, _, hlen_e, _⟩ := havoid e ((Finset.mem_val).mp he)
  refine ⟨three_le_edgeGirth G e, ?_⟩
  rw [← hlen_e]
  exact WithTop.coe_lt_top _

end Chaining

end Papers.arxiv_2607_25629
