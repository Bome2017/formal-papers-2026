module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lorenzo Campioni, "Unrefinable Partitions
   into Distinct Parts and Numerical Semigroups", arXiv:2601.10227v1,
   https://arxiv.org/abs/2601.10227. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_10227.UnrefinablePartitions
public import Mathlib.Data.ENat.Basic
import Mathlib.Data.Finset.Sort

/-!
# Vector of Forbidden Elements: Iterative Construction and Closure Fixed Point

This module defines the iterative construction of the vector of forbidden elements `p_λ` from
Section 2.1 of Lorenzo Campioni, *Unrefinable Partitions into Distinct Parts and Numerical
Semigroups* (`arXiv:2601.10227v1`), under standard Lean axioms, and proves that `m₁` closure
iterations reach an idempotent fixed point satisfying distinct-residue subadditivity.

## Main declarations

- `Papers.arxiv_2601_10227.forbiddenProgressionStep`,
  `Papers.arxiv_2601_10227.forbiddenMixedSumStep`,
  `Papers.arxiv_2601_10227.forbiddenClosureOnce`,
  `Papers.arxiv_2601_10227.forbiddenClosure`,
  `Papers.arxiv_2601_10227.forbiddenProcessPart`,
  `Papers.arxiv_2601_10227.forbiddenVectorOfList`,
  `Papers.arxiv_2601_10227.sortedNonMexMissingParts`,
  `Papers.arxiv_2601_10227.forbiddenVector`: iterative construction of the vector of forbidden
  elements over `ℕ∞`.
- `Papers.arxiv_2601_10227.forbiddenClosureOnce_forbiddenClosure`,
  `Papers.arxiv_2601_10227.forbiddenClosure_idem`,
  `Papers.arxiv_2601_10227.forbiddenClosure_add_le`,
  `Papers.arxiv_2601_10227.forbiddenClosure_le_self`,
  `Papers.arxiv_2601_10227.forbiddenClosure_eq_or_exists_add`: closure fixed-point theorem,
  idempotence, monotonicity, and decomposition of `forbiddenClosure`.

## Source correspondence

Specification file: `main.tex` (`arXiv:2601.10227v1`).

- `main.tex:156-204` (, Definition 4): `forbiddenProgressionStep`,
  `forbiddenMixedSumStep`, `forbiddenClosureOnce`, `forbiddenClosure`, `forbiddenProcessPart`,
  `forbiddenVectorOfList`, `sortedNonMexMissingParts`, `forbiddenVector`.

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2601_10227

section IterativeConstruction

/-- Step 1 of processing a missing part `μ` modulo `m₁`: set residue `μ % m₁` to
`min (vec (μ % m₁)) μ`, and update the residue classes of `m₁ + k * μ` for
`1 ≤ k ≤ m₁ / gcd(m₁, μ)`. -/
noncomputable def forbiddenProgressionStep (m₁ : ℕ) (vec : Fin m₁ → ℕ∞) (μ : ℕ)
    (i : Fin m₁) : ℕ∞ :=
  min (if i.1 = μ % m₁ then min (vec i) ↑μ else vec i)
    ((Finset.Icc 1 (m₁ / Nat.gcd m₁ μ)).inf fun k ↦
      if (m₁ + k * μ) % m₁ = i.1 then (↑(m₁ + k * μ) : ℕ∞) else ⊤)

theorem forbiddenProgressionStep_def (m₁ : ℕ) (vec : Fin m₁ → ℕ∞) (μ : ℕ) :
    forbiddenProgressionStep m₁ vec μ = fun i ↦
      min (if i.1 = μ % m₁ then min (vec i) ↑μ else vec i)
        ((Finset.Icc 1 (m₁ / Nat.gcd m₁ μ)).inf fun k ↦
          if (m₁ + k * μ) % m₁ = i.1 then (↑(m₁ + k * μ) : ℕ∞) else ⊤) := by
  rfl

@[simp]
theorem forbiddenProgressionStep_apply (m₁ : ℕ) (vec : Fin m₁ → ℕ∞) (μ : ℕ) (i : Fin m₁) :
    forbiddenProgressionStep m₁ vec μ i =
      min (if i.1 = μ % m₁ then min (vec i) ↑μ else vec i)
        ((Finset.Icc 1 (m₁ / Nat.gcd m₁ μ)).inf fun k ↦
          if (m₁ + k * μ) % m₁ = i.1 then (↑(m₁ + k * μ) : ℕ∞) else ⊤) := by
  rfl

/-- Step 2 of processing a missing part `μ` modulo `m₁`: mixed-sum updates `vec j + μ` across all
residue classes `j` distinct from `μ % m₁`. -/
noncomputable def forbiddenMixedSumStep (m₁ : ℕ) (vec : Fin m₁ → ℕ∞) (μ : ℕ) (i : Fin m₁) : ℕ∞ :=
  min (vec i)
    (Finset.univ.inf fun j : Fin m₁ ↦
      if j.1 ≠ μ % m₁ ∧ (j.1 + μ) % m₁ = i.1 then vec j + ↑μ else ⊤)

theorem forbiddenMixedSumStep_def (m₁ : ℕ) (vec : Fin m₁ → ℕ∞) (μ : ℕ) :
    forbiddenMixedSumStep m₁ vec μ = fun i ↦
      min (vec i)
        (Finset.univ.inf fun j : Fin m₁ ↦
          if j.1 ≠ μ % m₁ ∧ (j.1 + μ) % m₁ = i.1 then vec j + ↑μ else ⊤) := by
  rfl

@[simp]
theorem forbiddenMixedSumStep_apply (m₁ : ℕ) (vec : Fin m₁ → ℕ∞) (μ : ℕ) (i : Fin m₁) :
    forbiddenMixedSumStep m₁ vec μ i =
      min (vec i)
        (Finset.univ.inf fun j : Fin m₁ ↦
          if j.1 ≠ μ % m₁ ∧ (j.1 + μ) % m₁ = i.1 then vec j + ↑μ else ⊤) := by
  rfl

/-- One round of pairwise distinct-residue min-sum updates `vec s + vec j` (`s ≠ j`). -/
noncomputable def forbiddenClosureOnce (m₁ : ℕ) (vec : Fin m₁ → ℕ∞) (i : Fin m₁) : ℕ∞ :=
  min (vec i)
    (Finset.univ.inf fun p : Fin m₁ × Fin m₁ ↦
      if p.1 ≠ p.2 ∧ (p.1.1 + p.2.1) % m₁ = i.1 then vec p.1 + vec p.2 else ⊤)

theorem forbiddenClosureOnce_def (m₁ : ℕ) (vec : Fin m₁ → ℕ∞) :
    forbiddenClosureOnce m₁ vec = fun i ↦
      min (vec i)
        (Finset.univ.inf fun p : Fin m₁ × Fin m₁ ↦
          if p.1 ≠ p.2 ∧ (p.1.1 + p.2.1) % m₁ = i.1 then vec p.1 + vec p.2 else ⊤) := by
  rfl

@[simp]
theorem forbiddenClosureOnce_apply (m₁ : ℕ) (vec : Fin m₁ → ℕ∞) (i : Fin m₁) :
    forbiddenClosureOnce m₁ vec i =
      min (vec i)
        (Finset.univ.inf fun p : Fin m₁ × Fin m₁ ↦
          if p.1 ≠ p.2 ∧ (p.1.1 + p.2.1) % m₁ = i.1 then vec p.1 + vec p.2 else ⊤) := by
  rfl

/-- Step 3 of processing a missing part modulo `m₁`: closure under sums across distinct residue
classes, obtained by iterating `forbiddenClosureOnce m₁` `m₁` times. -/
noncomputable def forbiddenClosure (m₁ : ℕ) (vec : Fin m₁ → ℕ∞) : Fin m₁ → ℕ∞ :=
  (forbiddenClosureOnce m₁)^[m₁] vec

theorem forbiddenClosure_def (m₁ : ℕ) (vec : Fin m₁ → ℕ∞) :
    forbiddenClosure m₁ vec = (forbiddenClosureOnce m₁)^[m₁] vec := by
  rfl

/-- Process a single non-minimal missing part `μ` in the iterative construction modulo `m₁`: if
the current entry at `μ % m₁` is already strictly smaller than `μ`, leave `vec` unchanged;
otherwise apply progression updates, mixed-sum updates, and closure. -/
noncomputable def forbiddenProcessPart (m₁ : ℕ) (vec : Fin m₁ → ℕ∞) (μ : ℕ) : Fin m₁ → ℕ∞ :=
  if hm₁ : 0 < m₁ then
    if vec ⟨μ % m₁, Nat.mod_lt μ hm₁⟩ < (μ : ℕ∞) then vec
    else forbiddenClosure m₁ (forbiddenMixedSumStep m₁ (forbiddenProgressionStep m₁ vec μ) μ)
  else vec

theorem forbiddenProcessPart_def (m₁ : ℕ) (vec : Fin m₁ → ℕ∞) (μ : ℕ) :
    forbiddenProcessPart m₁ vec μ =
      if hm₁ : 0 < m₁ then
        if vec ⟨μ % m₁, Nat.mod_lt μ hm₁⟩ < (μ : ℕ∞) then vec
        else forbiddenClosure m₁ (forbiddenMixedSumStep m₁ (forbiddenProgressionStep m₁ vec μ) μ)
      else vec := by
  rfl

theorem forbiddenProcessPart_of_pos {m₁ : ℕ} (hm₁ : 0 < m₁) (vec : Fin m₁ → ℕ∞) (μ : ℕ) :
    forbiddenProcessPart m₁ vec μ =
      if vec ⟨μ % m₁, Nat.mod_lt μ hm₁⟩ < (μ : ℕ∞) then vec
      else forbiddenClosure m₁
        (forbiddenMixedSumStep m₁ (forbiddenProgressionStep m₁ vec μ) μ) := by
  rw [forbiddenProcessPart_def, dite_eq_left_of_eq_true (eq_true hm₁)]

/-- Iterative forbidden-vector construction starting from `(⊤, ..., ⊤)` over an explicit list of
missing parts modulo `m₁`. -/
noncomputable def forbiddenVectorOfList (m₁ : ℕ) (mus : List ℕ) : Fin m₁ → ℕ∞ :=
  mus.foldl (forbiddenProcessPart m₁) (fun _ ↦ ⊤)

theorem forbiddenVectorOfList_def (m₁ : ℕ) (mus : List ℕ) :
    forbiddenVectorOfList m₁ mus = mus.foldl (forbiddenProcessPart m₁) (fun _ ↦ ⊤) := by
  rfl

@[simp]
theorem forbiddenVectorOfList_nil (m₁ : ℕ) :
    forbiddenVectorOfList m₁ [] = fun _ ↦ ⊤ := by
  rfl

@[simp]
theorem forbiddenVectorOfList_cons (m₁ : ℕ) (μ : ℕ) (mus : List ℕ) :
    forbiddenVectorOfList m₁ (μ :: mus) =
      mus.foldl (forbiddenProcessPart m₁) (forbiddenProcessPart m₁ (fun _ ↦ ⊤) μ) := by
  rfl

/-- Increasing list of non-minimal missing parts `M_λ \ {mex(λ)}`. -/
noncomputable def sortedNonMexMissingParts {N : ℕ} (p : N.Partition) : List ℕ :=
  ((missingParts p).erase (distinctMex p)).sort (· ≤ ·)

theorem sortedNonMexMissingParts_def {N : ℕ} (p : N.Partition) :
    sortedNonMexMissingParts p = ((missingParts p).erase (distinctMex p)).sort (· ≤ ·) := by
  rfl

@[simp]
theorem mem_sortedNonMexMissingParts_iff {N : ℕ} {p : N.Partition} {μ : ℕ} :
    μ ∈ sortedNonMexMissingParts p ↔ μ ∈ missingParts p ∧ μ ≠ distinctMex p := by
  rw [sortedNonMexMissingParts_def, Finset.mem_sort, Finset.mem_erase, and_comm]

/-- The vector of forbidden elements `p_λ : Fin (distinctMex p) → ℕ∞` of a partition `p`. -/
noncomputable def forbiddenVector {N : ℕ} (p : N.Partition) : Fin (distinctMex p) → ℕ∞ :=
  forbiddenVectorOfList (distinctMex p) (sortedNonMexMissingParts p)

theorem forbiddenVector_def {N : ℕ} (p : N.Partition) :
    forbiddenVector p = forbiddenVectorOfList (distinctMex p) (sortedNonMexMissingParts p) := by
  rfl

private lemma inf_eq_natCast_exists {α : Type*} (s : Finset α) (f : α → ℕ∞) {w : ℕ}
    (h : s.inf f = (w : ℕ∞)) : ∃ x ∈ s, f x = (w : ℕ∞) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp at h
  | insert a s _ ih =>
    rw [Finset.inf_insert] at h
    rcases le_total (f a) (s.inf f) with hle | hle
    · rw [inf_eq_left.mpr hle] at h
      exact ⟨a, Finset.mem_insert_self a s, h⟩
    · rw [inf_eq_right.mpr hle] at h
      obtain ⟨x, hx, hfx⟩ := ih h
      exact ⟨x, Finset.mem_insert_of_mem hx, hfx⟩

private inductive ClosureTree (m₁ : ℕ) (hm₁ : 0 < m₁) : Fin m₁ → Type where
  | leaf (r : Fin m₁) : ClosureTree m₁ hm₁ r
  | node {s j : Fin m₁} (hne : s ≠ j)
      (left : ClosureTree m₁ hm₁ s) (right : ClosureTree m₁ hm₁ j) :
      ClosureTree m₁ hm₁ ⟨(s.1 + j.1) % m₁, Nat.mod_lt _ hm₁⟩

private def ClosureTree.eval {m₁ : ℕ} {hm₁ : 0 < m₁} (v₀ : Fin m₁ → ℕ∞) :
    {r : Fin m₁} → ClosureTree m₁ hm₁ r → ℕ∞
  | _, .leaf r => v₀ r
  | _, .node _ l ri => l.eval v₀ + ri.eval v₀

private def ClosureTree.height {m₁ : ℕ} {hm₁ : 0 < m₁} :
    {r : Fin m₁} → ClosureTree m₁ hm₁ r → ℕ
  | _, .leaf _ => 0
  | _, .node _ l ri => max l.height ri.height + 1

private def ClosureTree.size {m₁ : ℕ} {hm₁ : 0 < m₁} :
    {r : Fin m₁} → ClosureTree m₁ hm₁ r → ℕ
  | _, .leaf _ => 1
  | _, .node _ l ri => l.size + ri.size + 1

private lemma closureTree_size_pos {m₁ : ℕ} {hm₁ : 0 < m₁} {r : Fin m₁}
    (t : ClosureTree m₁ hm₁ r) : 0 < t.size := by
  cases t <;> simp only [ClosureTree.size] <;> omega

private lemma closureTree_eval_cast {m₁ : ℕ} {hm₁ : 0 < m₁} (v₀ : Fin m₁ → ℕ∞)
    {r₁ r₂ : Fin m₁} (h : r₁ = r₂) (t : ClosureTree m₁ hm₁ r₁) :
    (h ▸ t).eval v₀ = t.eval v₀ := by
  subst h
  rfl

private lemma closureTree_prune_or_chain {m₁ : ℕ} {hm₁ : 0 < m₁} (v₀ : Fin m₁ → ℕ∞)
    {r : Fin m₁} (t : ClosureTree m₁ hm₁ r) :
    (∃ t' : ClosureTree m₁ hm₁ r, t'.size < t.size ∧ t'.eval v₀ ≤ t.eval v₀) ∨
      ∃ S : Finset (Fin m₁), t.height < S.card ∧
        ∀ q ∈ S, ∃ u : ClosureTree m₁ hm₁ q, u.size ≤ t.size ∧ u.eval v₀ ≤ t.eval v₀ := by
  induction t with
  | leaf r =>
    right
    refine ⟨{r}, by simp [ClosureTree.height], fun q hq ↦ ?_⟩
    rcases Finset.mem_singleton.mp hq with rfl
    exact ⟨ClosureTree.leaf (hm₁ := hm₁) q, le_rfl, le_rfl⟩
  | @node s j hne l ri ihl ihr =>
    let rNew : Fin m₁ := ⟨(s.1 + j.1) % m₁, Nat.mod_lt _ hm₁⟩
    rcases ihl with ⟨l', hl'sz, hl'ev⟩ | ⟨Sl, hlht, hlsub⟩
    · left
      refine ⟨ClosureTree.node hne l' ri, ?_, add_le_add hl'ev le_rfl⟩
      simp only [ClosureTree.size]; omega
    · rcases ihr with ⟨ri', hri'sz, hri'ev⟩ | ⟨Sr, hrht, hrsub⟩
      · left
        refine ⟨ClosureTree.node hne l ri', ?_, add_le_add le_rfl hri'ev⟩
        simp only [ClosureTree.size]; omega
      · rcases le_or_gt ri.height l.height with hle | hgt
        · by_cases hmem : rNew ∈ Sl
          · left
            obtain ⟨u, husz, huev⟩ := hlsub rNew hmem
            have hpos := closureTree_size_pos ri
            exact ⟨u, by simp only [ClosureTree.size]; omega, huev.trans le_self_add⟩
          · right
            refine ⟨insert rNew Sl, ?_, fun q hq ↦ ?_⟩
            · rw [Finset.card_insert_of_notMem hmem]
              simp only [ClosureTree.height, max_eq_left hle]
              omega
            · rcases Finset.mem_insert.mp hq with rfl | hq'
              · exact ⟨ClosureTree.node hne l ri, le_rfl, le_rfl⟩
              · obtain ⟨u, husz, huev⟩ := hlsub q hq'
                exact ⟨u, by simp only [ClosureTree.size]; omega, huev.trans le_self_add⟩
        · by_cases hmem : rNew ∈ Sr
          · left
            obtain ⟨u, husz, huev⟩ := hrsub rNew hmem
            have hpos := closureTree_size_pos l
            exact ⟨u, by simp only [ClosureTree.size]; omega, huev.trans le_add_self⟩
          · right
            refine ⟨insert rNew Sr, ?_, fun q hq ↦ ?_⟩
            · rw [Finset.card_insert_of_notMem hmem]
              simp only [ClosureTree.height, max_eq_right hgt.le]
              omega
            · rcases Finset.mem_insert.mp hq with rfl | hq'
              · exact ⟨ClosureTree.node hne l ri, le_rfl, le_rfl⟩
              · obtain ⟨u, husz, huev⟩ := hrsub q hq'
                exact ⟨u, by simp only [ClosureTree.size]; omega, huev.trans le_add_self⟩

private lemma exists_closureTree_height_lt {m₁ : ℕ} {hm₁ : 0 < m₁} (v₀ : Fin m₁ → ℕ∞)
    {r : Fin m₁} (t : ClosureTree m₁ hm₁ r) :
    ∃ t' : ClosureTree m₁ hm₁ r, t'.height < m₁ ∧ t'.eval v₀ ≤ t.eval v₀ := by
  suffices ∀ n : ℕ, ∀ {r : Fin m₁} (t : ClosureTree m₁ hm₁ r), t.size ≤ n →
      ∃ t' : ClosureTree m₁ hm₁ r, t'.height < m₁ ∧ t'.eval v₀ ≤ t.eval v₀ from
    this t.size t le_rfl
  intro n
  induction n with
  | zero =>
    intro r t hsz
    have hpos := closureTree_size_pos t
    omega
  | succ n ih =>
    intro r t hsz
    rcases closureTree_prune_or_chain v₀ t with ⟨t', ht'sz, ht'ev⟩ | ⟨S, hht, _⟩
    · obtain ⟨t'', ht''ht, ht''ev⟩ := ih t' (by omega)
      exact ⟨t'', ht''ht, ht''ev.trans ht'ev⟩
    · have hcard : S.card ≤ m₁ := by simpa using S.card_le_univ
      exact ⟨t, lt_of_lt_of_le hht hcard, le_rfl⟩

private lemma forbiddenClosureOnce_le_self {m₁ : ℕ} (vec : Fin m₁ → ℕ∞) (i : Fin m₁) :
    forbiddenClosureOnce m₁ vec i ≤ vec i :=
  min_le_left _ _

private lemma forbiddenClosureOnce_add_le {m₁ : ℕ} (vec : Fin m₁ → ℕ∞)
    {s j : Fin m₁} (hne : s ≠ j) :
    forbiddenClosureOnce m₁ vec ⟨(s.1 + j.1) % m₁, Nat.mod_lt _ s.pos⟩ ≤ vec s + vec j := by
  rw [forbiddenClosureOnce_apply]
  refine min_le_of_right_le ?_
  have hle := Finset.inf_le (s := Finset.univ)
    (f := fun p : Fin m₁ × Fin m₁ ↦
      if p.1 ≠ p.2 ∧ (p.1.1 + p.2.1) % m₁ = (s.1 + j.1) % m₁ then vec p.1 + vec p.2 else ⊤)
    (Finset.mem_univ (s, j))
  simpa [hne] using hle

private lemma iterate_forbiddenClosureOnce_le_eval {m₁ : ℕ} {hm₁ : 0 < m₁} (v₀ : Fin m₁ → ℕ∞) :
    ∀ (k : ℕ) {r : Fin m₁} (t : ClosureTree m₁ hm₁ r), t.height ≤ k →
      (forbiddenClosureOnce m₁)^[k] v₀ r ≤ t.eval v₀
  | 0, _, .leaf _, _ => le_rfl
  | 0, _, .node _ _ _, hht => by simp [ClosureTree.height] at hht
  | k + 1, _, .leaf r, _ => by
    rw [Function.iterate_succ_apply']
    exact (forbiddenClosureOnce_le_self _ r).trans
      (iterate_forbiddenClosureOnce_le_eval v₀ k (ClosureTree.leaf (hm₁ := hm₁) r) (Nat.zero_le k))
  | k + 1, _, .node hne l ri, hht => by
    rw [Function.iterate_succ_apply']
    simp only [ClosureTree.height] at hht
    have hl : l.height ≤ k := by omega
    have hri : ri.height ≤ k := by omega
    have hstep := forbiddenClosureOnce_add_le ((forbiddenClosureOnce m₁)^[k] v₀) hne
    exact hstep.trans (add_le_add (iterate_forbiddenClosureOnce_le_eval v₀ k l hl)
      (iterate_forbiddenClosureOnce_le_eval v₀ k ri hri))

private lemma exists_closureTree_eq_iterate {m₁ : ℕ} {hm₁ : 0 < m₁} (v₀ : Fin m₁ → ℕ∞) :
    ∀ (k : ℕ) (r : Fin m₁),
      ∃ t : ClosureTree m₁ hm₁ r, t.eval v₀ = (forbiddenClosureOnce m₁)^[k] v₀ r
  | 0, r => ⟨ClosureTree.leaf (hm₁ := hm₁) r, rfl⟩
  | k + 1, r => by
    rw [Function.iterate_succ_apply']
    let vk := (forbiddenClosureOnce m₁)^[k] v₀
    let g : Fin m₁ × Fin m₁ → ℕ∞ := fun p ↦
      if p.1 ≠ p.2 ∧ (p.1.1 + p.2.1) % m₁ = r.1 then vk p.1 + vk p.2 else ⊤
    have hstep : forbiddenClosureOnce m₁ vk r = min (vk r) (Finset.univ.inf g) := rfl
    rcases le_or_gt (vk r) (Finset.univ.inf g) with hle | hlt
    · obtain ⟨t, ht⟩ := exists_closureTree_eq_iterate v₀ k r
      exact ⟨t, ht.trans (by rw [hstep, min_eq_left hle])⟩
    · have hlt_top : Finset.univ.inf g < ⊤ := lt_of_lt_of_le hlt le_top
      lift Finset.univ.inf g to ℕ using WithTop.lt_top_iff_ne_top.mp hlt_top with w hw
      obtain ⟨⟨s, j⟩, _, hp⟩ := inf_eq_natCast_exists Finset.univ g hw.symm
      dsimp only [g] at hp
      split_ifs at hp with hcond
      · obtain ⟨hne, hmod⟩ := hcond
        obtain ⟨tl, htl⟩ := exists_closureTree_eq_iterate v₀ k s
        obtain ⟨tr, htr⟩ := exists_closureTree_eq_iterate v₀ k j
        have hr_eq : (⟨(s.1 + j.1) % m₁, Nat.mod_lt _ hm₁⟩ : Fin m₁) = r := Fin.ext hmod
        refine ⟨hr_eq ▸ ClosureTree.node hne tl tr, ?_⟩
        rw [closureTree_eval_cast]
        change tl.eval v₀ + tr.eval v₀ = forbiddenClosureOnce m₁ vk r
        rw [htl, htr]
        change vk s + vk j = forbiddenClosureOnce m₁ vk r
        rw [hp, hstep, min_eq_right hlt.le]
      · exact absurd hp (ENat.top_ne_natCast w)

/-- Iterating `forbiddenClosureOnce m₁` `m₁` times reaches a genuine fixed point. -/
@[simp]
theorem forbiddenClosureOnce_forbiddenClosure (m₁ : ℕ) (vec : Fin m₁ → ℕ∞) :
    forbiddenClosureOnce m₁ (forbiddenClosure m₁ vec) = forbiddenClosure m₁ vec := by
  rcases Nat.eq_zero_or_pos m₁ with rfl | hm₁
  · funext i
    exact i.elim0
  · funext r
    apply le_antisymm (forbiddenClosureOnce_le_self _ r)
    obtain ⟨t, ht⟩ := exists_closureTree_eq_iterate (hm₁ := hm₁) vec (m₁ + 1) r
    obtain ⟨t', ht'lt, ht'ev⟩ := exists_closureTree_height_lt vec t
    have hle := iterate_forbiddenClosureOnce_le_eval vec m₁ t' (by omega)
    rw [Function.iterate_succ_apply'] at ht
    exact hle.trans (ht'ev.trans_eq ht)

/-- `forbiddenClosure m₁` is idempotent. -/
@[simp]
theorem forbiddenClosure_idem (m₁ : ℕ) (vec : Fin m₁ → ℕ∞) :
    forbiddenClosure m₁ (forbiddenClosure m₁ vec) = forbiddenClosure m₁ vec :=
  Function.iterate_fixed (forbiddenClosureOnce_forbiddenClosure m₁ vec) m₁

/-- Distinct-residue subadditivity of `forbiddenClosure`. -/
theorem forbiddenClosure_add_le {m₁ : ℕ} (vec : Fin m₁ → ℕ∞) {s j : Fin m₁} (hne : s ≠ j) :
    forbiddenClosure m₁ vec ⟨(s.1 + j.1) % m₁, Nat.mod_lt _ s.pos⟩ ≤
      forbiddenClosure m₁ vec s + forbiddenClosure m₁ vec j := by
  have h := forbiddenClosureOnce_add_le (forbiddenClosure m₁ vec) hne
  rwa [forbiddenClosureOnce_forbiddenClosure] at h

/-- `forbiddenClosure m₁` is bounded above by its input vector. -/
theorem forbiddenClosure_le_self {m₁ : ℕ} (vec : Fin m₁ → ℕ∞) :
    forbiddenClosure m₁ vec ≤ vec := by
  rw [forbiddenClosure_def]
  suffices ∀ n : ℕ, (forbiddenClosureOnce m₁)^[n] vec ≤ vec from this m₁
  intro n
  induction n with
  | zero => exact le_rfl
  | succ k ih =>
    intro i
    rw [Function.iterate_succ_apply']
    exact (forbiddenClosureOnce_le_self _ i).trans (ih i)

/-- Every entry of `forbiddenClosure m₁ vec` either agrees with `vec` or decomposes as a sum
of two distinct-class entries of `forbiddenClosure m₁ vec`. -/
theorem forbiddenClosure_eq_or_exists_add {m₁ : ℕ} (hm₁ : 0 < m₁) (vec : Fin m₁ → ℕ∞)
    (r : Fin m₁) :
    forbiddenClosure m₁ vec r = vec r ∨
      ∃ s j : Fin m₁, s ≠ j ∧ (s.1 + j.1) % m₁ = r.1 ∧
        forbiddenClosure m₁ vec r =
          forbiddenClosure m₁ vec s + forbiddenClosure m₁ vec j := by
  obtain ⟨t, ht⟩ := exists_closureTree_eq_iterate (hm₁ := hm₁) vec m₁ r
  change t.eval vec = forbiddenClosure m₁ vec r at ht
  cases t with
  | leaf _ => exact Or.inl ht.symm
  | @node s j hne l ri =>
    right
    refine ⟨s, j, hne, rfl, ?_⟩
    have hvs_le : forbiddenClosure m₁ vec s ≤ l.eval vec := by
      obtain ⟨l', hl'ht, hl'ev⟩ := exists_closureTree_height_lt vec l
      exact (iterate_forbiddenClosureOnce_le_eval vec m₁ l' (by omega)).trans hl'ev
    have hvj_le : forbiddenClosure m₁ vec j ≤ ri.eval vec := by
      obtain ⟨ri', hri'ht, hri'ev⟩ := exists_closureTree_height_lt vec ri
      exact (iterate_forbiddenClosureOnce_le_eval vec m₁ ri' (by omega)).trans hri'ev
    apply le_antisymm (forbiddenClosure_add_le vec hne)
    rw [← ht]
    exact add_le_add hvs_le hvj_le

end IterativeConstruction

end Papers.arxiv_2601_10227
