module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Florian Ingels, Antoine Limasset, Camille
   Marchet, Mikaël Salson, "Vigemers: on the number of $k$-mers sharing the same XOR-based
   minimizer", arXiv:2602.03337 (v1), https://arxiv.org/abs/2602.03337. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_03337.AlphabetIndexing

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.Card

/-!
# Incremental Precomputed Table Construction and Cost Accounting (Appendix A.1)

This module formalizes the incremental, cost-instrumented preprocessing algorithm
`computePreprocessTablesWithCost` from Lemma 9 in Appendix A.1
(`appendix.tex`) of Florian Ingels, Antoine Limasset, Camille Marchet, and Mikaël Salson,
*Vigemers: on the number of $k$-mers sharing the same XOR-based minimizer* (`arXiv:2602.03337v1`):

1. **Incremental diagonal construction of $\mathbf{R}$ and on-the-fly bounds $i_{\max}$,
   $\beta_{\max}$**: computes each diagonal of $\mathbf{R}$ incrementally in $O(1)$ per cell and
   tracks $i_{\max}$ and $\beta_{\max}$ on the fly while populating $\mathbf{R}$.
2. **Concrete array tables without function closures (`PreprocessTables`)**: builds concrete
   arrays for $\mathbf{S}_l$, $\Sigma_i$ (boolean masks + cardinalities), $\mathbf{T}_i$
   ($(m + 1) \times |\Sigma|$ array), $\Sigma_A^{=0}(i)$, $\Sigma_A^{\neq 0}(i)$,
   $\Sigma_D^{=0}(i)$, and $\Sigma_D^{\neq 0}(i)$.
3. **Instrumented step and cell counters (`preprocessSteps`, `preprocessCells`)**: records the
   exact executed elementary steps (incorporating `zArraySteps w.toList`) and allocated array
   cells, proving exact accessor specifications and non-asymptotic bounds
   `preprocessSteps_and_cells_le`.

## Main declarations

- `Papers.arxiv_2602_03337.PreprocessTables`,
  `Papers.arxiv_2602_03337.computePreprocessTablesWithCost`,
  `Papers.arxiv_2602_03337.computePreprocessTables`: concrete precomputed table bundle and
  incremental builder.
- `Papers.arxiv_2602_03337.preprocessSteps`,
  `Papers.arxiv_2602_03337.preprocessCells`,
  `Papers.arxiv_2602_03337.preprocessSteps_and_cells_le`: instrumented preprocessing step and
  cell counters and upper bounds.

## Source correspondence

- `appendix.tex` (Appendix A.1, lines 5–10 and 28–31):
  - Lemma 9: `PreprocessTables`, `computePreprocessTablesWithCost`,
    `computePreprocessTables`, `preprocessSteps`, `preprocessCells`,
    `preprocessSteps_and_cells_le`.
-/

public section

namespace Papers.arxiv_2602_03337

open scoped BigOperators

section Tables

variable {α : Type*} {m : ℕ}

private theorem array_getD_eq_getElem {β : Type*} (arr : Array β) (i : ℕ) (d : β)
    (hi : i < arr.size) : arr.getD i d = arr[i]'hi := by
  simp [Array.getD, hi]

/-- Concrete array-backed precomputed table bundle for Lemma 9 (zero
function closures): stores the sorted alphabet `alph`, letter ranks `wIdx` of `w`, powers
`sigmaPows` of $|\Sigma|$, autocorrelation matrix $\mathbf{R}$, bounds $i_{\max}$ and
$\beta_{\max}$, Gusfield Z-array, suffix indicators $\mathbf{S}_l$, boolean masks and cardinalities
for $\Sigma_i$, concrete $(m + 1) \times |\Sigma|$ prefix-letter table $\mathbf{T}_i$, and
partitioned cardinalities and nonzero transition lists for $\Sigma_A^\star(i)$ and
$\Sigma_D^\star(i)$. -/
@[ext]
structure PreprocessTables (α : Type*) (m : ℕ) where
  /-- Sorted enumeration of $\Sigma$ (`size = Fintype.card α`). -/
  alph : Array α
  /-- Alphabet ranks `alphRank (w[t])` for `0 ≤ t < m` (`size = m`). -/
  wIdx : Array ℕ
  /-- Powers $|\Sigma|^d$ for `0 ≤ d ≤ m` (`size = m + 1`). -/
  sigmaPows : Array ℕ
  /-- Lower-triangular autocorrelation matrix $\mathbf{R}_{i,j}$ (`(m + 1) × (m + 1)`). -/
  autocorrMat : Array (Array Ordering)
  /-- Maximum nonzero antemer prefix length $i_{\max}$. -/
  imax : ℕ
  /-- Maximum nonzero postmer suffix extension $\beta_{\max}$. -/
  betamax : ℕ
  /-- Gusfield Z-array of `w.toList` (`size = m`). -/
  zArr : Array ℕ
  /-- Suffix comparison indicators $\mathbf{S}_l$ (`size = m`). -/
  suffixInds : Array ℕ
  /-- Boolean membership masks for $\Sigma_i$ (`(m + 2) × |\Sigma|`). -/
  specMasks : Array (Array Bool)
  /-- Cardinalities $|\Sigma_i|$ for `0 ≤ i ≤ m + 1` (`size = m + 2`). -/
  specCards : Array ℕ
  /-- Prefix-letter vectors $\mathbf{T}_i(a)$ indexed by `alphRank a` (`(m + 1) × |\Sigma|`). -/
  prefixVecs : Array (Array ℕ)
  /-- Cardinalities $|\Sigma_A^{=0}(i)|$ for `0 ≤ i < m` (`size = m`). -/
  antZeroCards : Array ℕ
  /-- Nonzero transition lists $[\mathbf{T}_i(a)]_{a \in \Sigma_A^{\neq 0}(i)}$ (`size = m`). -/
  antNonzeroVecs : Array (Array ℕ)
  /-- Cardinalities $|\Sigma_D^{=0}(i)|$ for `0 ≤ i < m` (`size = m`). -/
  postDisjointZeroCards : Array ℕ
  /-- Nonzero transition lists $[\mathbf{T}_i(a)]_{a \in \Sigma_D^{\neq 0}(i)}$ (`size = m`). -/
  postDisjointNonzeroVecs : Array (Array ℕ)

private def diagEntryStep [Add α] [LinearOrder α]
    (w γ : List.Vector α m) (j d : ℕ) (prev : Ordering) : Ordering :=
  if prev != Ordering.eq then prev
  else
    let i := j + d
    if _hi : i ≤ m then
      if _hj : 1 ≤ j then
        let a := w.toList[i - 1]'(by rw [vec_len w]; omega) +
          γ.toList[d]'(by rw [vec_len γ]; omega)
        let b := w.toList[d]'(by rw [vec_len w]; omega) +
          γ.toList[d]'(by rw [vec_len γ]; omega)
        if a < b then Ordering.lt else if a = b then Ordering.eq else Ordering.gt
      else Ordering.eq
    else Ordering.eq

private def buildDiagLen [Add α] [LinearOrder α]
    (w γ : List.Vector α m) (j : ℕ) : ℕ → Ordering × Array Ordering
  | 0 => (Ordering.eq, #[])
  | d + 1 =>
    let prev := buildDiagLen w γ j d
    let cur := diagEntryStep w γ j d prev.1
    (cur, prev.2.push cur)

private theorem buildDiagLen_size [Add α] [LinearOrder α]
    (w γ : List.Vector α m) (j : ℕ) :
    ∀ len : ℕ, (buildDiagLen w γ j len).2.size = len
  | 0 => rfl
  | len + 1 => by simp [buildDiagLen, buildDiagLen_size w γ j len]

private theorem buildDiagLen_fst [Add α] [LinearOrder α]
    (w γ : List.Vector α m) (j : ℕ) :
    ∀ len : ℕ, (buildDiagLen w γ j len).1 = fastAutocorrAux w γ j len
  | 0 => rfl
  | len + 1 => by
    simp only [buildDiagLen, buildDiagLen_fst w γ j len]
    rfl

private theorem buildDiagLen_getElem [Add α] [LinearOrder α]
    (w γ : List.Vector α m) (j : ℕ) :
    ∀ len d (hd : d < len),
      (buildDiagLen w γ j len).2[d]'(by rw [buildDiagLen_size]; exact hd) =
        fastAutocorrAux w γ j (d + 1)
  | 0, _, hd => False.elim (by omega)
  | len + 1, d, hd => by
    by_cases hlt : d < len
    · simp only [buildDiagLen]
      rw [Array.getElem_push_lt (by rw [buildDiagLen_size]; exact hlt)]
      exact buildDiagLen_getElem w γ j len d hlt
    · have heq : d = len := by omega
      subst heq
      simp only [buildDiagLen]
      have hget : ((buildDiagLen w γ j d).2.push
          (diagEntryStep w γ j d (buildDiagLen w γ j d).1))[d]'(by
            simp [buildDiagLen_size]) =
          ((buildDiagLen w γ j d).2.push
            (diagEntryStep w γ j d (buildDiagLen w γ j d).1))[(buildDiagLen w γ j d).2.size]'(by
              simp) := by
        congr 1
        exact (buildDiagLen_size w γ j d).symm
      rw [hget, Array.getElem_push_eq, buildDiagLen_fst]
      rfl

private def diagMatEntry (diags : Array (Array Ordering)) (m i j : ℕ) : Ordering :=
  if 1 ≤ j ∧ j ≤ i ∧ i ≤ m then (diags.getD j #[]).getD (i - j) Ordering.eq else Ordering.eq

private theorem min'_insert_comm (a b : ℕ) (S : Finset ℕ) :
    min ((insert b S).min' (Finset.insert_nonempty _ _)) a =
      (insert b (insert a S)).min' (Finset.insert_nonempty _ _) := by
  have hcongr : (insert b (insert a S)).min' (Finset.insert_nonempty _ _) =
      (insert a (insert b S)).min' (Finset.insert_nonempty _ _) := by
    congr 1; exact Finset.insert_comm b a S
  rw [hcongr, Finset.min'_insert a (insert b S) (Finset.insert_nonempty b S), min_comm]

private def buildAutocorrRowAux (diags : Array (Array Ordering)) (m i bestJInit : ℕ) :
    ℕ → Array Ordering × Bool × ℕ
  | 0 => (#[], false, bestJInit)
  | len + 1 =>
    let prev := buildAutocorrRowAux diags m i bestJInit len
    let j := len
    let entry := diagMatEntry diags m i j
    let hasLt := prev.2.1 || (decide (2 ≤ j ∧ j ≤ i) && (entry == Ordering.lt))
    let bestJ :=
      if decide (2 ≤ j ∧ j ≤ m) && (entry == Ordering.lt) then min prev.2.2 j else prev.2.2
    (prev.1.push entry, hasLt, bestJ)

private theorem buildAutocorrRowAux_size (diags : Array (Array Ordering)) (m i bestJInit : ℕ) :
    ∀ len : ℕ, (buildAutocorrRowAux diags m i bestJInit len).1.size = len
  | 0 => rfl
  | len + 1 => by simp [buildAutocorrRowAux, buildAutocorrRowAux_size diags m i bestJInit len]

private theorem buildAutocorrRowAux_getElem (diags : Array (Array Ordering)) (m i bestJInit : ℕ) :
    ∀ len j (hj : j < len),
      (buildAutocorrRowAux diags m i bestJInit len).1[j]'(by
        rw [buildAutocorrRowAux_size]; exact hj) = diagMatEntry diags m i j
  | 0, _, hj => False.elim (by omega)
  | len + 1, j, hj => by
    by_cases hlt : j < len
    · simp only [buildAutocorrRowAux]
      rw [Array.getElem_push_lt (by rw [buildAutocorrRowAux_size]; exact hlt)]
      exact buildAutocorrRowAux_getElem diags m i bestJInit len j hlt
    · obtain rfl : j = len := by omega
      have hsz := buildAutocorrRowAux_size diags m i bestJInit j
      simp [buildAutocorrRowAux, Array.getElem_push, hsz]

private theorem buildAutocorrRowAux_hasLt (diags : Array (Array Ordering)) (m i bestJInit : ℕ) :
    ∀ len : ℕ,
      (buildAutocorrRowAux diags m i bestJInit len).2.1 = true ↔
        ∃ j ∈ Finset.range len, 2 ≤ j ∧ j ≤ i ∧ diagMatEntry diags m i j = Ordering.lt
  | 0 => by simp [buildAutocorrRowAux]
  | len + 1 => by
    have ih := buildAutocorrRowAux_hasLt diags m i bestJInit len
    rw [buildAutocorrRowAux]
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, ih,
      Finset.mem_range]
    constructor
    · rintro (⟨j, hj, h2, hi, hlt⟩ | ⟨⟨h2, hi⟩, hlt⟩)
      · exact ⟨j, by omega, h2, hi, hlt⟩
      · exact ⟨len, Nat.lt_succ_self _, h2, hi, hlt⟩
    · rintro ⟨j, hj, h2, hi, hlt⟩
      by_cases hlt_len : j < len
      · exact Or.inl ⟨j, hlt_len, h2, hi, hlt⟩
      · obtain rfl : j = len := by omega
        exact Or.inr ⟨⟨h2, hi⟩, hlt⟩

private theorem buildAutocorrRowAux_bestJ (diags : Array (Array Ordering)) (m i bestJInit : ℕ) :
    ∀ len : ℕ,
      (buildAutocorrRowAux diags m i bestJInit len).2.2 =
        (insert bestJInit ((Finset.range len).filter fun j ↦
          2 ≤ j ∧ j ≤ m ∧ diagMatEntry diags m i j = Ordering.lt)).min'
          (Finset.insert_nonempty _ _)
  | 0 => by simp [buildAutocorrRowAux]
  | len + 1 => by
    have ih := buildAutocorrRowAux_bestJ diags m i bestJInit len
    have hR : Finset.range (len + 1) = insert len (Finset.range len) := by
      ext x; simp [Finset.mem_range]; omega
    rw [buildAutocorrRowAux]
    dsimp only
    rw [ih, hR, Finset.filter_insert]
    by_cases hp : 2 ≤ len ∧ len ≤ m ∧ diagMatEntry diags m i len = Ordering.lt
    · simp only [hp]
      exact min'_insert_comm len bestJInit _
    · have hcond : (decide (2 ≤ len ∧ len ≤ m) &&
          (diagMatEntry diags m i len == Ordering.lt)) = false := by
        apply Bool.eq_false_iff.mpr; intro h
        simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
        exact hp ⟨h.1.1, h.1.2, h.2⟩
      simp only [hcond, Bool.false_eq_true, ↓reduceIte, hp]

private def buildAutocorrMatAux (diags : Array (Array Ordering)) (m k : ℕ) :
    ℕ → Array (Array Ordering) × ℕ × ℕ
  | 0 => (#[], m, k - m + 2)
  | len + 1 =>
    let prev := buildAutocorrMatAux diags m k len
    let i := len
    let rowRes := buildAutocorrRowAux diags m i (k - m + 2) (m + 1)
    let imaxBest :=
      if decide (2 ≤ i ∧ i < m) && rowRes.2.1 then min prev.2.1 i else prev.2.1
    let bmaxBest := if i = m then rowRes.2.2 else prev.2.2
    (prev.1.push rowRes.1, imaxBest, bmaxBest)

private theorem buildAutocorrMatAux_size (diags : Array (Array Ordering)) (m k : ℕ) :
    ∀ len : ℕ, (buildAutocorrMatAux diags m k len).1.size = len
  | 0 => rfl
  | len + 1 => by simp [buildAutocorrMatAux, buildAutocorrMatAux_size diags m k len]

private theorem buildAutocorrMatAux_getElem (diags : Array (Array Ordering)) (m k : ℕ) :
    ∀ len i (hi : i < len),
      (buildAutocorrMatAux diags m k len).1[i]'(by
        rw [buildAutocorrMatAux_size]; exact hi) =
        (buildAutocorrRowAux diags m i (k - m + 2) (m + 1)).1
  | 0, _, hi => False.elim (by omega)
  | len + 1, i, hi => by
    by_cases hlt : i < len
    · simp only [buildAutocorrMatAux]
      rw [Array.getElem_push_lt (by rw [buildAutocorrMatAux_size]; exact hlt)]
      exact buildAutocorrMatAux_getElem diags m k len i hlt
    · obtain rfl : i = len := by omega
      have hsz := buildAutocorrMatAux_size diags m k i
      simp [buildAutocorrMatAux, Array.getElem_push, hsz]

private theorem buildAutocorrMatAux_imaxBest (diags : Array (Array Ordering)) (m k : ℕ) :
    ∀ len : ℕ,
      (buildAutocorrMatAux diags m k len).2.1 =
        (insert m ((Finset.range len).filter fun i ↦
          2 ≤ i ∧ i < m ∧ (buildAutocorrRowAux diags m i (k - m + 2) (m + 1)).2.1 = true)).min'
          (Finset.insert_nonempty _ _)
  | 0 => by simp [buildAutocorrMatAux]
  | len + 1 => by
    have ih := buildAutocorrMatAux_imaxBest diags m k len
    have hR : Finset.range (len + 1) = insert len (Finset.range len) := by
      ext x; simp [Finset.mem_range]; omega
    rw [buildAutocorrMatAux]
    dsimp only
    rw [ih, hR, Finset.filter_insert]
    by_cases hp :
        2 ≤ len ∧ len < m ∧
        (buildAutocorrRowAux diags m len (k - m + 2) (m + 1)).2.1 = true
    · simp only [hp]
      exact min'_insert_comm len m _
    · have hcond : (decide (2 ≤ len ∧ len < m) &&
          (buildAutocorrRowAux diags m len (k - m + 2) (m + 1)).2.1) = false := by
        apply Bool.eq_false_iff.mpr; intro h
        simp only [Bool.and_eq_true, decide_eq_true_eq] at h
        exact hp ⟨h.1.1, h.1.2, h.2⟩
      simp only [hcond, Bool.false_eq_true, ↓reduceIte, hp]

private theorem buildAutocorrMatAux_bmaxBest (diags : Array (Array Ordering)) (m k : ℕ) :
    ∀ len : ℕ, m < len →
      (buildAutocorrMatAux diags m k len).2.2 =
        (buildAutocorrRowAux diags m m (k - m + 2) (m + 1)).2.2
  | 0, hm => False.elim (by omega)
  | len + 1, hm => by
    rw [buildAutocorrMatAux]
    dsimp only
    by_cases heq : len = m
    · subst heq; simp
    · simp [heq, buildAutocorrMatAux_bmaxBest diags m k len (by omega)]

private def buildSigmaPowsAux (sigma : ℕ) : ℕ → Array ℕ
  | 0 => #[1]
  | d + 1 => let prev := buildSigmaPowsAux sigma d; prev.push (prev.getD d 1 * sigma)

private theorem buildSigmaPowsAux_size (sigma : ℕ) :
    ∀ d : ℕ, (buildSigmaPowsAux sigma d).size = d + 1
  | 0 => rfl
  | d + 1 => by simp [buildSigmaPowsAux, buildSigmaPowsAux_size sigma d]

private theorem buildSigmaPowsAux_getElem (sigma : ℕ) :
    ∀ d t (ht : t < d + 1),
      (buildSigmaPowsAux sigma d)[t]'(by rw [buildSigmaPowsAux_size]; exact ht) = sigma ^ t
  | 0, t, ht => by
    have : t = 0 := by omega
    subst this; simp [buildSigmaPowsAux]
  | d + 1, t, ht => by
    by_cases hlt : t < d + 1
    · simp only [buildSigmaPowsAux]
      rw [Array.getElem_push_lt (by rw [buildSigmaPowsAux_size]; exact hlt)]
      exact buildSigmaPowsAux_getElem sigma d t hlt
    · obtain rfl : t = d + 1 := by omega
      have hsz := buildSigmaPowsAux_size sigma d
      have hlast : (buildSigmaPowsAux sigma d).getD d 1 = sigma ^ d := by
        rw [array_getD_eq_getElem _ _ _ (by omega)]
        exact buildSigmaPowsAux_getElem sigma d d (by omega)
      simp [buildSigmaPowsAux, Array.getElem_push, hsz, hlast, pow_succ]

private def fillPrefixRowAux (wIdx : Array ℕ) (rRow : Array Ordering) (i : ℕ) :
    ℕ → Array ℕ → ℕ → Array ℕ × ℕ
  | 0, row, steps => (row, steps)
  | len + 1, row, steps =>
    let res := fillPrefixRowAux wIdx rRow i len row steps
    let j := len + 2
    if rRow.getD j Ordering.gt == Ordering.eq then
      let c := wIdx.getD (i + 1 - j) 0
      let old := res.1.getD c 0
      let nv := if old = 0 then j else min old j
      (res.1.setIfInBounds c nv, res.2 + 1)
    else
      (res.1, res.2 + 1)

private theorem fillPrefixRowAux_size (wIdx : Array ℕ) (rRow : Array Ordering) (i : ℕ) :
    ∀ len (row : Array ℕ) (steps : ℕ),
      (fillPrefixRowAux wIdx rRow i len row steps).1.size = row.size
  | 0, _, _ => rfl
  | len + 1, row, steps => by
    simp only [fillPrefixRowAux]
    split_ifs <;> simp [fillPrefixRowAux_size wIdx rRow i len row steps]

private theorem fillPrefixRowAux_steps (wIdx : Array ℕ) (rRow : Array Ordering) (i : ℕ) :
    ∀ len (row : Array ℕ) (steps : ℕ),
      (fillPrefixRowAux wIdx rRow i len row steps).2 = steps + len
  | 0, _, _ => by simp [fillPrefixRowAux]
  | len + 1, row, steps => by
    simp only [fillPrefixRowAux]
    split_ifs <;>
      simp [fillPrefixRowAux_steps wIdx rRow i len row steps, Nat.add_assoc]

private theorem min_insert_helper (S₀ : Finset ℕ) (j d : ℕ) (_hj : 2 ≤ j)
    (hd : d = 0 ∨ j ≤ d) (hmin : ∀ hS : S₀.Nonempty, 2 ≤ S₀.min' hS) :
    (if (if hS : S₀.Nonempty then S₀.min' hS else d) = 0 then j
     else min (if hS : S₀.Nonempty then S₀.min' hS else d) j) =
      if h : (insert j S₀).Nonempty then (insert j S₀).min' h else d := by
  have hins : (insert j S₀).Nonempty := Finset.insert_nonempty j S₀
  rw [dite_eq_left_of_eq_true (eq_true hins)]
  by_cases hS : S₀.Nonempty
  · have hne : S₀.min' hS ≠ 0 := by have := hmin hS; omega
    simp only [hS, ↓reduceDIte, hne, ↓reduceIte]
    rw [Finset.min'_insert, min_comm]
  · have hempty : S₀ = EmptyCollection.emptyCollection := Finset.not_nonempty_iff_eq_empty.mp hS
    subst hempty
    simp only [Finset.not_nonempty_empty, ↓reduceDIte, Finset.insert_empty,
      Finset.min'_singleton]
    rcases hd with rfl | hjd <;> split_ifs <;> omega

private theorem fillPrefixRowAux_getElem [Add α] [LinearOrder α] [Fintype α]
    (w γ : List.Vector α m) (wIdx : Array ℕ) (rRow : Array Ordering)
    {i : ℕ} (hi1 : 1 ≤ i) (him : i ≤ m)
    (hwIdx_sz : wIdx.size = m)
    (hwIdx : ∀ t (ht : t < m),
      wIdx[t]'(by omega) = alphRank (w.toList[t]'(by rw [vec_len w]; omega)))
    (hrRow_sz : rRow.size = m + 1)
    (hrRow : ∀ j (_hj1 : 1 ≤ j) (_hji : j ≤ i),
      rRow[j]'(by omega) = autocorr w γ i j)
    (row₀ : Array ℕ) (hrow₀_sz : row₀.size = Fintype.card α)
    (hrow₀ : ∀ idx (hidx : idx < Fintype.card α),
      row₀[idx]'(by omega) =
        if (alphArray α)[idx]'(by simp [hidx]) =
            w.toList[0]'(by rw [vec_len w]; omega) then i + 1 else 0) :
    ∀ len (_hlen : len + 1 ≤ i) (steps : ℕ) idx (hidx : idx < Fintype.card α),
      (fillPrefixRowAux wIdx rRow i len row₀ steps).1[idx]'(by
        rw [fillPrefixRowAux_size, hrow₀_sz]; exact hidx) =
        let a := (alphArray α)[idx]'(by simp [hidx])
        let S := (Finset.Icc 2 (len + 1)).filter fun j ↦
          if _hj : 2 ≤ j ∧ j ≤ i then
            autocorrEq w γ i j = 1 ∧
              w.toList[i + 1 - j]'(by rw [vec_len w]; omega) = a
          else False
        if hS : S.Nonempty then S.min' hS
        else if a = w.toList[0]'(by rw [vec_len w]; omega) then i + 1 else 0
  | 0, _, _, idx, hidx => by
    have hempty : ((Finset.Icc 2 1).filter fun j ↦
        if _hj : 2 ≤ j ∧ j ≤ i then
          autocorrEq w γ i j = 1 ∧
            w.toList[i + 1 - j]'(by rw [vec_len w]; omega) =
              (alphArray α)[idx]'(by simp [hidx])
        else False) = ∅ := by simp
    simp only [fillPrefixRowAux, zero_add, hempty, Finset.not_nonempty_empty, ↓reduceDIte]
    exact hrow₀ idx hidx
  | len + 1, hlen, steps, idx, hidx => by
    set j := len + 2
    have hj2 : 2 ≤ j := by omega
    have hji : j ≤ i := by omega
    have ih := fillPrefixRowAux_getElem w γ wIdx rRow hi1 him hwIdx_sz hwIdx hrRow_sz hrRow
      row₀ hrow₀_sz hrow₀ len (by omega) steps idx hidx
    set prev := (fillPrefixRowAux wIdx rRow i len row₀ steps).1
    have hprev_sz : prev.size = Fintype.card α := by
      rw [fillPrefixRowAux_size, hrow₀_sz]
    set a := (alphArray α)[idx]'(by simp [hidx])
    set P : ℕ → Prop := fun x ↦
      if _hx : 2 ≤ x ∧ x ≤ i then
        autocorrEq w γ i x = 1 ∧ w.toList[i + 1 - x]'(by rw [vec_len w]; omega) = a
      else False
    have hIcc : Finset.Icc 2 (len + 1 + 1) = insert j (Finset.Icc 2 (len + 1)) := by
      ext x; simp [Finset.mem_Icc, j]; omega
    have hr_get : (rRow.getD j Ordering.gt == Ordering.eq) = decide (autocorrEq w γ i j = 1) := by
      rw [array_getD_eq_getElem _ _ _ (by omega), hrRow j (by omega) hji, autocorrEq_def]
      cases autocorr w γ i j <;> rfl
    have hc_eq_idx : (wIdx.getD (i + 1 - j) 0 = idx) ↔
        w.toList[i + 1 - j]'(by rw [vec_len w]; omega) = a := by
      rw [array_getD_eq_getElem _ _ _ (by omega), hwIdx (i + 1 - j) (by omega)]
      exact ⟨fun h ↦ alphRank_inj.mp (h.trans (alphRank_alphArray_getElem idx hidx).symm),
        fun h ↦ by rw [h]; exact alphRank_alphArray_getElem idx hidx⟩
    change (fillPrefixRowAux wIdx rRow i (len + 1) row₀ steps).1[idx]'(by
        rw [fillPrefixRowAux_size, hrow₀_sz]; exact hidx) =
      if hS : ((Finset.Icc 2 (len + 1 + 1)).filter P).Nonempty then
        ((Finset.Icc 2 (len + 1 + 1)).filter P).min' hS
      else if a = w.toList[0]'(by rw [vec_len w]; omega) then i + 1 else 0
    simp_rw [hIcc, Finset.filter_insert]
    have ih' : prev[idx]'(by omega) =
        if hS : ((Finset.Icc 2 (len + 1)).filter P).Nonempty then
          ((Finset.Icc 2 (len + 1)).filter P).min' hS
        else if a = w.toList[0]'(by rw [vec_len w]; omega) then i + 1 else 0 := ih
    by_cases hreq : autocorrEq w γ i j = 1
    · have hr_true : (rRow.getD (len + 2) Ordering.gt == Ordering.eq) = true := by
        dsimp only [j] at hr_get; rw [hr_get]; exact decide_eq_true hreq
      have hstep : (fillPrefixRowAux wIdx rRow i (len + 1) row₀ steps).1 =
          prev.setIfInBounds (wIdx.getD (i + 1 - j) 0)
            (if prev.getD (wIdx.getD (i + 1 - j) 0) 0 = 0 then j
             else min (prev.getD (wIdx.getD (i + 1 - j) 0) 0) j) := by
        rw [fillPrefixRowAux]; dsimp only [j, prev]; rw [hr_true]; rfl
      have hlhs : (fillPrefixRowAux wIdx rRow i (len + 1) row₀ steps).1[idx]'(by
            rw [fillPrefixRowAux_size, hrow₀_sz]; exact hidx) =
          (prev.setIfInBounds (wIdx.getD (i + 1 - j) 0)
            (if prev.getD (wIdx.getD (i + 1 - j) 0) 0 = 0 then j
             else min (prev.getD (wIdx.getD (i + 1 - j) 0) 0) j))[idx]'(by
            simp [hprev_sz, hidx]) := by congr 1
      rw [hlhs]
      by_cases hwa : w.toList[i + 1 - j]'(by rw [vec_len w]; omega) = a
      · have hPj : P j := by simp only [P, hj2, hji, and_self, ↓reduceDIte, hreq, hwa]
        have hc_idx : wIdx.getD (i + 1 - j) 0 = idx := hc_eq_idx.mpr hwa
        simp only [hc_idx, hPj, ↓reduceIte]
        rw [Array.getElem_setIfInBounds_self, array_getD_eq_getElem _ _ _ (by omega)]
        change (if prev[idx]'(by omega) = 0 then j else min (prev[idx]'(by omega)) j) = _
        rw [ih']
        exact min_insert_helper ((Finset.Icc 2 (len + 1)).filter P) j _ hj2
          (by split_ifs <;> omega) fun hS ↦
          (Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.min'_mem _ hS)).1).1
      · have hnotPj : ¬ P j := by simp only [P, hj2, hji, and_self, ↓reduceDIte, hwa, and_false,
          not_false_eq_true]
        have hc_ne : wIdx.getD (i + 1 - j) 0 ≠ idx := mt hc_eq_idx.mp hwa
        simp only [hnotPj, ↓reduceIte]
        rw [Array.getElem_setIfInBounds (by simp [hprev_sz, hidx])]
        simp only [hc_ne, ↓reduceIte]
        exact ih'
    · have hr_false : (rRow.getD (len + 2) Ordering.gt == Ordering.eq) = false := by
        dsimp only [j] at hr_get; rw [hr_get]; exact decide_eq_false hreq
      have hstep : (fillPrefixRowAux wIdx rRow i (len + 1) row₀ steps).1 = prev := by
        rw [fillPrefixRowAux]; dsimp only [prev]; rw [hr_false]; rfl
      have hlhs : (fillPrefixRowAux wIdx rRow i (len + 1) row₀ steps).1[idx]'(by
            rw [fillPrefixRowAux_size, hrow₀_sz]; exact hidx) =
          prev[idx]'(by omega) := by congr 1
      have hnotPj : ¬ P j := by
        simp only [P, hj2, hji, and_self, ↓reduceDIte, hreq, false_and, not_false_eq_true]
      rw [hlhs]
      simp only [hnotPj, ↓reduceIte]
      exact ih'

private def intersectAntemerAux (rRow : Array Ordering) (specMasks : Array (Array Bool))
    (wIdx : Array ℕ) (i : ℕ) : ℕ → Array Bool → ℕ → Array Bool × ℕ
  | 0, mask, steps => (mask, steps)
  | len + 1, mask, steps =>
    let res := intersectAntemerAux rRow specMasks wIdx i len mask steps
    let j := len + 2
    if rRow.getD j Ordering.gt == Ordering.eq then
      (intersectMaskWithInsert res.1
        (specMasks.getD (i + 2 - j) #[]) (wIdx.getD (i + 1 - j) 0),
       res.2 + res.1.size)
    else
      (res.1, res.2 + 1)

private theorem intersectAntemerAux_size (rRow : Array Ordering)
    (specMasks : Array (Array Bool)) (wIdx : Array ℕ) (i : ℕ) :
    ∀ len (mask : Array Bool) (steps : ℕ),
      (intersectAntemerAux rRow specMasks wIdx i len mask steps).1.size = mask.size
  | 0, _, _ => rfl
  | len + 1, mask, steps => by
    simp only [intersectAntemerAux]
    split_ifs <;> simp [intersectAntemerAux_size rRow specMasks wIdx i len mask steps]

private theorem intersectAntemerAux_steps_le (rRow : Array Ordering)
    (specMasks : Array (Array Bool)) (wIdx : Array ℕ) (i : ℕ) :
    ∀ len (mask : Array Bool) (steps : ℕ), 1 ≤ mask.size →
      (intersectAntemerAux rRow specMasks wIdx i len mask steps).2 ≤ steps + len * mask.size
  | 0, _, steps, _ => by simp [intersectAntemerAux]
  | len + 1, mask, steps, hsz => by
    have ih := intersectAntemerAux_steps_le rRow specMasks wIdx i len mask steps hsz
    have hprev_sz := intersectAntemerAux_size rRow specMasks wIdx i len mask steps
    simp only [intersectAntemerAux, Nat.succ_mul]
    split_ifs
    · dsimp only; rw [hprev_sz]; omega
    · dsimp only; omega

private theorem intersectAntemerAux_getElem [AddCommGroup α] [LinearOrder α] [Fintype α]
    (w γ : List.Vector α m) (rRow : Array Ordering) (specMasks : Array (Array Bool))
    (wIdx : Array ℕ) {i : ℕ} (hi1 : 1 ≤ i) (him : i < m)
    (hwIdx_sz : wIdx.size = m)
    (hwIdx : ∀ t (ht : t < m),
      wIdx[t]'(by omega) = alphRank (w.toList[t]'(by rw [vec_len w]; omega)))
    (hrRow_sz : rRow.size = m + 1)
    (hrRow : ∀ j (_hj1 : 1 ≤ j) (_hji : j ≤ i),
      rRow[j]'(by omega) = autocorr w γ i j)
    (hspec_sz : specMasks.size = m + 2)
    (hspec_row_sz : ∀ s (_hs : s < m + 2), (specMasks[s]'(by omega)).size = Fintype.card α)
    (hspec : ∀ s (hs : s < m + 2) idx (hidx : idx < Fintype.card α),
      (specMasks[s]'(by omega))[idx]'(by rw [hspec_row_sz s hs]; exact hidx) =
        decide ((alphArray α)[idx]'(by simp [hidx]) ∈ specAlphabet w γ s))
    (mask₀ : Array Bool) (hmask₀_sz : mask₀.size = Fintype.card α) :
    ∀ len (_hlen : len + 1 ≤ i) (steps : ℕ) idx (hidx : idx < Fintype.card α),
      (intersectAntemerAux rRow specMasks wIdx i len mask₀ steps).1[idx]'(by
        rw [intersectAntemerAux_size, hmask₀_sz]; exact hidx) =
        (mask₀[idx]'(by omega) &&
          decide (∀ j ∈ Finset.Icc 2 (len + 1),
            if _hj : 2 ≤ j ∧ j ≤ i then
              autocorrEq w γ i j = 1 →
                (alphArray α)[idx]'(by simp [hidx]) ∈ insert
                  (w.toList[i + 1 - j]'(by rw [vec_len w]; omega))
                  (specAlphabet w γ (i + 2 - j))
            else True))
  | 0, _, _, idx, hidx => by simp [intersectAntemerAux]
  | len + 1, hlen, steps, idx, hidx => by
    set j := len + 2
    have hj2 : 2 ≤ j := by omega
    have hji : j ≤ i := by omega
    have ih := intersectAntemerAux_getElem w γ rRow specMasks wIdx hi1 him hwIdx_sz hwIdx
      hrRow_sz hrRow hspec_sz hspec_row_sz hspec mask₀ hmask₀_sz len (by omega) steps idx hidx
    set prev := (intersectAntemerAux rRow specMasks wIdx i len mask₀ steps).1
    have hprev_sz : prev.size = Fintype.card α := by rw [intersectAntemerAux_size, hmask₀_sz]
    have hIcc : Finset.Icc 2 (len + 1 + 1) = insert j (Finset.Icc 2 (len + 1)) := by
      ext x; simp [Finset.mem_Icc, j]; omega
    have hr_get : (rRow.getD j Ordering.gt == Ordering.eq) = decide (autocorrEq w γ i j = 1) := by
      rw [array_getD_eq_getElem _ _ _ (by omega), hrRow j (by omega) hji, autocorrEq_def]
      cases autocorr w γ i j <;> rfl
    rw [hIcc]
    by_cases hreq : autocorrEq w γ i j = 1
    · have hr_true : (rRow.getD (len + 2) Ordering.gt == Ordering.eq) = true := by
        dsimp only [j] at hr_get; rw [hr_get]; exact decide_eq_true hreq
      have hs_lt : i + 2 - j < m + 2 := by omega
      have hsm_get : specMasks.getD (i + 2 - j) #[] = specMasks[i + 2 - j]'(by omega) :=
        array_getD_eq_getElem _ _ _ (by omega)
      have hw_get : wIdx.getD (i + 1 - j) 0 =
          alphRank (w.toList[i + 1 - j]'(by rw [vec_len w]; omega)) := by
        rw [array_getD_eq_getElem _ _ _ (by omega), hwIdx (i + 1 - j) (by omega)]
      have hstep : (intersectAntemerAux rRow specMasks wIdx i (len + 1) mask₀ steps).1 =
          intersectMaskWithInsert prev (specMasks[i + 2 - j]'(by omega))
            (alphRank (w.toList[i + 1 - j]'(by rw [vec_len w]; omega))) := by
        rw [intersectAntemerAux]; dsimp only [prev]; simp only [hr_true, ↓reduceIte]
        dsimp only [j] at hsm_get hw_get ⊢; rw [hsm_get, hw_get]
      have hlhs : (intersectAntemerAux rRow specMasks wIdx i (len + 1) mask₀ steps).1[idx]'(by
            rw [intersectAntemerAux_size, hmask₀_sz]; exact hidx) =
          (intersectMaskWithInsert prev (specMasks[i + 2 - j]'(by omega))
            (alphRank (w.toList[i + 1 - j]'(by rw [vec_len w]; omega))))[idx]'(by
            simp [hprev_sz, hidx]) := by congr 1
      rw [hlhs, intersectMaskWithInsert_getElem _ _ _ (by omega)
          (by rw [hspec_row_sz _ hs_lt]; exact hidx), ih, hspec _ hs_lt idx hidx]
      have heq_s : decide (idx = alphRank (w.toList[i + 1 - j]'(by rw [vec_len w]; omega))) =
          decide ((alphArray α)[idx]'(by simp [hidx]) =
            w.toList[i + 1 - j]'(by rw [vec_len w]; omega)) := by
        apply Bool.eq_iff_iff.mpr; simp only [decide_eq_true_eq]
        exact ⟨fun h ↦ alphRank_inj.mp ((alphRank_alphArray_getElem idx hidx).trans h),
          fun h ↦ by rw [← h, alphRank_alphArray_getElem idx hidx]⟩
      rw [heq_s]
      apply Bool.eq_iff_iff.mpr
      simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq]
      rw [Finset.forall_mem_insert]
      simp only [hj2, hji, and_self, ↓reduceDIte, hreq, forall_const, Finset.mem_insert]
      tauto
    · have hr_false : (rRow.getD (len + 2) Ordering.gt == Ordering.eq) = false := by
        dsimp only [j] at hr_get; rw [hr_get]; exact decide_eq_false hreq
      have hstep : (intersectAntemerAux rRow specMasks wIdx i (len + 1) mask₀ steps).1 = prev := by
        rw [intersectAntemerAux]; dsimp only [prev]; rw [hr_false]; rfl
      have hlhs : (intersectAntemerAux rRow specMasks wIdx i (len + 1) mask₀ steps).1[idx]'(by
            rw [intersectAntemerAux_size, hmask₀_sz]; exact hidx) =
          prev[idx]'(by omega) := by congr 1
      rw [hlhs, ih]
      apply Bool.eq_iff_iff.mpr
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      rw [Finset.forall_mem_insert]
      simp only [hj2, hji, and_self, ↓reduceDIte, hreq, IsEmpty.forall_iff, true_and]

/-! ### Stage-by-Stage Incremental Builders (preventing nested-`let` zeta blowup) -/

private def buildWIdx [LinearOrder α] [Fintype α] (w : List.Vector α m) : Array ℕ :=
  (Array.range m).map fun t ↦
    if ht : t < m then alphRank (w.toList[t]'(by rw [vec_len w]; omega)) else 0

private def buildAutocorrMat [Add α] [LinearOrder α] (w γ : List.Vector α m) (k : ℕ) :
    Array (Array Ordering) × ℕ × ℕ × ℕ :=
  let diags := (Array.range (m + 1)).map fun j ↦
    if 1 ≤ j ∧ j ≤ m then (buildDiagLen w γ j (m + 1 - j)).2 else #[]
  let diagSteps := sumArrayMap (Array.range (m + 1)) fun j ↦
    if 1 ≤ j ∧ j ≤ m then m + 1 - j else 0
  let matRes := buildAutocorrMatAux diags m k (m + 1)
  (matRes.1, matRes.2.1 - 1, matRes.2.2 - 2, diagSteps + (m + 1) * (m + 1))

private def buildSpecMasks [AddCommGroup α] [LinearOrder α] (w γ : List.Vector α m)
    (alph : Array α) : Array (Array Bool) :=
  let sigma := alph.size
  (Array.range (m + 2)).map fun i ↦
    if hi : 1 ≤ i ∧ i ≤ m then
      let wi := w.toList[i - 1]'(by rw [vec_len w]; omega)
      let gi := γ.toList[i - 1]'(by rw [vec_len γ]; omega)
      (Array.range sigma).map fun idx ↦
        if hidx : idx < alph.size then decide (wi + gi < (alph[idx]'hidx) + gi) else false
    else Array.replicate sigma true

private def buildSpecCards (specMasks : Array (Array Bool)) : Array ℕ :=
  specMasks.map fun mask ↦
    sumArrayMap (Array.range mask.size) fun idx ↦ if mask.getD idx false then 1 else 0

private def buildPrefixVecsWithSteps (m sigma : ℕ) (wIdx : Array ℕ)
    (rMat : Array (Array Ordering)) : Array (Array ℕ) × ℕ :=
  let prefPairs := (Array.range (m + 1)).map fun i ↦
    if 1 ≤ i ∧ i ≤ m then
      fillPrefixRowAux wIdx (rMat.getD i #[]) i (i - 1)
        ((Array.replicate sigma 0).setIfInBounds (wIdx.getD 0 0) (i + 1)) (sigma + 1)
    else (Array.replicate sigma 0, sigma)
  (prefPairs.map Prod.fst,
   sumArrayMap (Array.range prefPairs.size) fun i ↦ (prefPairs.getD i (#[], 0)).2)

private def buildAntemerTabsWithSteps (m sigma : ℕ) (wIdx : Array ℕ)
    (rMat : Array (Array Ordering)) (specMasks : Array (Array Bool))
    (prefixVecs : Array (Array ℕ)) : Array ℕ × Array (Array ℕ) × ℕ × ℕ :=
  let antPairs := (Array.range m).map fun i ↦
    if 1 ≤ i ∧ i < m then
      let mask₀ := intersectMaskWithInsert
        (specMasks.getD (i + 1) #[]) (specMasks.getD 1 #[]) (wIdx.getD 0 0)
      let maskRes := intersectAntemerAux
        (rMat.getD i #[]) specMasks wIdx i (i - 1) mask₀ (2 * sigma)
      (partitionMaskByVec maskRes.1 (prefixVecs.getD i #[]), maskRes.2 + sigma)
    else ((0, #[]), 1)
  let zCards := antPairs.map fun p ↦ p.1.1
  let nzVecs := antPairs.map fun p ↦ p.1.2
  let st := sumArrayMap (Array.range antPairs.size) fun i ↦ (antPairs.getD i ((0, #[]), 0)).2
  let nzCells := sumArrayMap (Array.range nzVecs.size) fun i ↦ (nzVecs.getD i #[]).size
  (zCards, nzVecs, st, nzCells)

private def buildPostDisjointTabsWithSteps (m sigma : ℕ) (wIdx : Array ℕ)
    (prefixVecs : Array (Array ℕ)) : Array ℕ × Array (Array ℕ) × ℕ × ℕ :=
  let disjPairs := (Array.range m).map fun i ↦
    if 1 ≤ i ∧ i < m then
      let wiIdx := wIdx.getD i 0
      let maskD := (Array.range sigma).map fun idx ↦ decide (idx ≠ wiIdx)
      (partitionMaskByVec maskD (prefixVecs.getD i #[]), 2 * sigma)
    else ((0, #[]), 1)
  let zCards := disjPairs.map fun p ↦ p.1.1
  let nzVecs := disjPairs.map fun p ↦ p.1.2
  let st := sumArrayMap (Array.range disjPairs.size) fun i ↦ (disjPairs.getD i ((0, #[]), 0)).2
  let nzCells := sumArrayMap (Array.range nzVecs.size) fun i ↦ (nzVecs.getD i #[]).size
  (zCards, nzVecs, st, nzCells)

/-- Incremental preprocessing algorithm returning `(tables, steps, cells)`, where `steps` counts
all elementary array/comparison operations (including `zArraySteps w.toList`) and `cells` counts
all allocated table cells plus peak working mask cells. -/
def computePreprocessTablesWithCost [AddCommGroup α] [LinearOrder α] [Fintype α]
    (w γ : List.Vector α m) (k : ℕ) : PreprocessTables α m × ℕ × ℕ :=
  let alph := alphArray α
  let sigma := alph.size
  let wIdx := buildWIdx w
  let sigmaPows := buildSigmaPowsAux sigma m
  let zArr := zArray w.toList
  let zSteps := zArraySteps w.toList
  let suffixInds := (Array.range m).map fun l ↦ fastSuffixInd w γ l zArr
  let rPair := buildAutocorrMat w γ k
  let rMat := rPair.1
  let imax := rPair.2.1
  let betamax := rPair.2.2.1
  let specMasks := buildSpecMasks w γ alph
  let specCards := buildSpecCards specMasks
  let prefPair := buildPrefixVecsWithSteps m sigma wIdx rMat
  let prefixVecs := prefPair.1
  let antQuad := buildAntemerTabsWithSteps m sigma wIdx rMat specMasks prefixVecs
  let disjQuad := buildPostDisjointTabsWithSteps m sigma wIdx prefixVecs
  let tables : PreprocessTables α m :=
    { alph := alph
      wIdx := wIdx
      sigmaPows := sigmaPows
      autocorrMat := rMat
      imax := imax
      betamax := betamax
      zArr := zArr
      suffixInds := suffixInds
      specMasks := specMasks
      specCards := specCards
      prefixVecs := prefixVecs
      antZeroCards := antQuad.1
      antNonzeroVecs := antQuad.2.1
      postDisjointZeroCards := disjQuad.1
      postDisjointNonzeroVecs := disjQuad.2.1 }
  let totalSteps :=
    sigma + m + (m + 1) + zSteps + m + rPair.2.2.2 +
    2 * (m + 2) * sigma + prefPair.2 + antQuad.2.2.1 + disjQuad.2.2.1
  let totalCells :=
    alph.size + wIdx.size + sigmaPows.size + zArr.size + suffixInds.size +
    (m + 1) * (m + 1) + 2 + (m + 2) * sigma + specCards.size +
    (m + 1) * sigma + antQuad.1.size + antQuad.2.2.2 + sigma +
    disjQuad.1.size + disjQuad.2.2.2
  (tables, totalSteps, totalCells)

/-- Precomputed `PreprocessTables` extracted from `computePreprocessTablesWithCost`. -/
@[expose] def computePreprocessTables [AddCommGroup α] [LinearOrder α] [Fintype α]
    (w γ : List.Vector α m) (k : ℕ) : PreprocessTables α m :=
  (computePreprocessTablesWithCost w γ k).1

/-- Total elementary steps executed by `computePreprocessTablesWithCost w γ k`. -/
@[expose] def preprocessSteps [AddCommGroup α] [LinearOrder α] [Fintype α]
    (w γ : List.Vector α m) (k : ℕ) : ℕ :=
  (computePreprocessTablesWithCost w γ k).2.1

/-- Total memory cells allocated by `computePreprocessTablesWithCost w γ k`. -/
@[expose] def preprocessCells [AddCommGroup α] [LinearOrder α] [Fintype α]
    (w γ : List.Vector α m) (k : ℕ) : ℕ :=
  (computePreprocessTablesWithCost w γ k).2.2

section TableAccessors

variable [AddCommGroup α] [LinearOrder α] [Fintype α] (w γ : List.Vector α m) (k : ℕ)

private theorem prep_alph_eq : (computePreprocessTables w γ k).alph = alphArray α := rfl

private theorem prep_wIdx_eq : (computePreprocessTables w γ k).wIdx = buildWIdx w := rfl

private theorem prep_sigmaPows_eq :
    (computePreprocessTables w γ k).sigmaPows = buildSigmaPowsAux (alphArray α).size m := rfl

private theorem prep_zArr_eq : (computePreprocessTables w γ k).zArr = zArray w.toList := rfl

private theorem prep_suffixInds_eq :
    (computePreprocessTables w γ k).suffixInds =
      (Array.range m).map fun l ↦ fastSuffixInd w γ l (zArray w.toList) := rfl

private theorem prep_autocorrMat_eq :
    (computePreprocessTables w γ k).autocorrMat = (buildAutocorrMat w γ k).1 := rfl

private theorem prep_imax_eq :
    (computePreprocessTables w γ k).imax = (buildAutocorrMat w γ k).2.1 := rfl

private theorem prep_betamax_eq :
    (computePreprocessTables w γ k).betamax = (buildAutocorrMat w γ k).2.2.1 := rfl

private theorem prep_specMasks_eq :
    (computePreprocessTables w γ k).specMasks = buildSpecMasks w γ (alphArray α) := rfl

private theorem prep_specCards_eq :
    (computePreprocessTables w γ k).specCards =
      buildSpecCards (computePreprocessTables w γ k).specMasks := rfl

private theorem prep_prefixVecs_eq :
    (computePreprocessTables w γ k).prefixVecs =
      (buildPrefixVecsWithSteps m (alphArray α).size
        (computePreprocessTables w γ k).wIdx (computePreprocessTables w γ k).autocorrMat).1 := rfl

private theorem prep_antZeroCards_eq :
    (computePreprocessTables w γ k).antZeroCards =
      (buildAntemerTabsWithSteps m (alphArray α).size (computePreprocessTables w γ k).wIdx
        (computePreprocessTables w γ k).autocorrMat (computePreprocessTables w γ k).specMasks
        (computePreprocessTables w γ k).prefixVecs).1 := rfl

private theorem prep_antNonzeroVecs_eq :
    (computePreprocessTables w γ k).antNonzeroVecs =
      (buildAntemerTabsWithSteps m (alphArray α).size (computePreprocessTables w γ k).wIdx
        (computePreprocessTables w γ k).autocorrMat (computePreprocessTables w γ k).specMasks
        (computePreprocessTables w γ k).prefixVecs).2.1 := rfl

private theorem prep_postDisjointZeroCards_eq :
    (computePreprocessTables w γ k).postDisjointZeroCards =
      (buildPostDisjointTabsWithSteps m (alphArray α).size (computePreprocessTables w γ k).wIdx
        (computePreprocessTables w γ k).prefixVecs).1 := rfl

private theorem prep_postDisjointNonzeroVecs_eq :
    (computePreprocessTables w γ k).postDisjointNonzeroVecs =
      (buildPostDisjointTabsWithSteps m (alphArray α).size (computePreprocessTables w γ k).wIdx
        (computePreprocessTables w γ k).prefixVecs).2.1 := rfl

@[simp]
theorem computePreprocessTables_alph :
    (computePreprocessTables w γ k).alph = alphArray α := by
  exact prep_alph_eq w γ k

/-- Size of `(computePreprocessTables w γ k).alph`. -/
theorem computePreprocessTables_alph_size :
    (computePreprocessTables w γ k).alph.size = Fintype.card α := by
  rw [prep_alph_eq, alphArray_size]

@[simp]
theorem computePreprocessTables_wIdx_size :
    (computePreprocessTables w γ k).wIdx.size = m := by
  simp [prep_wIdx_eq, buildWIdx]

/-- Entrywise specification of `wIdx`. -/
theorem computePreprocessTables_wIdx_get {t : ℕ} (ht : t < m) :
    (computePreprocessTables w γ k).wIdx[t]'(by simp [ht]) =
      alphRank (w.toList[t]'(by rw [vec_len w]; omega)) := by
  simp [prep_wIdx_eq, buildWIdx, ht]

@[simp]
theorem computePreprocessTables_sigmaPows_size :
    (computePreprocessTables w γ k).sigmaPows.size = m + 1 := by
  rw [prep_sigmaPows_eq, buildSigmaPowsAux_size]

/-- Entrywise specification of `sigmaPows`: `sigmaPows[d] = (Fintype.card α) ^ d`. -/
theorem computePreprocessTables_sigmaPows_get {d : ℕ} (hd : d < m + 1) :
    (computePreprocessTables w γ k).sigmaPows[d]'(by simp [hd]) = (Fintype.card α) ^ d := by
  simpa [prep_sigmaPows_eq] using buildSigmaPowsAux_getElem (Fintype.card α) m d hd

@[simp]
theorem computePreprocessTables_zArr :
    (computePreprocessTables w γ k).zArr = zArray w.toList := by
  exact prep_zArr_eq w γ k

@[simp]
theorem computePreprocessTables_autocorrMat_size :
    (computePreprocessTables w γ k).autocorrMat.size = m + 1 := by
  simp [prep_autocorrMat_eq, buildAutocorrMat, buildAutocorrMatAux_size]

@[simp]
theorem computePreprocessTables_autocorrMat_row_size {i : ℕ} (hi : i < m + 1) :
    ((computePreprocessTables w γ k).autocorrMat[i]'(by simp [hi])).size = m + 1 := by
  simp only [prep_autocorrMat_eq, buildAutocorrMat]
  rw [buildAutocorrMatAux_getElem _ m k (m + 1) i hi, buildAutocorrRowAux_size]

omit [Fintype α] in
private theorem diags_getD_getD_eq_autocorr {i j : ℕ}
    (hj : 1 ≤ j) (hij : j ≤ i) (him : i ≤ m) :
    let diags := (Array.range (m + 1)).map fun j' ↦
      if 1 ≤ j' ∧ j' ≤ m then (buildDiagLen w γ j' (m + 1 - j')).2 else #[]
    (diags.getD j #[]).getD (i - j) Ordering.eq = autocorr w γ i j := by
  intro diags
  have hd1 : diags.getD j #[] = (buildDiagLen w γ j (m + 1 - j)).2 := by
    rw [array_getD_eq_getElem _ _ _ (by simp [diags]; omega)]
    simp [diags, show 1 ≤ j ∧ j ≤ m by omega]
  rw [hd1, array_getD_eq_getElem _ _ _ (by rw [buildDiagLen_size]; omega),
    buildDiagLen_getElem w γ j (m + 1 - j) (i - j) (by omega),
    ← fastAutocorr_eq_autocorr w γ hj hij him, fastAutocorr_def]
  congr 1; omega

private theorem array_getElem_eq_of_eq {β : Type*} {a b : Array β} {j : ℕ}
    (ha : j < a.size) (hb : j < b.size) (hab : a = b) : a[j]'ha = b[j]'hb := by
  subst hab; rfl

/-- Every lower-triangular entry of `(computePreprocessTables w γ k).autocorrMat` equals
`autocorr w γ i j`. -/
theorem computePreprocessTables_autocorrMat_get {i j : ℕ}
    (hj : 1 ≤ j) (hij : j ≤ i) (him : i ≤ m) :
    ((computePreprocessTables w γ k).autocorrMat[i]'(by simp; omega))[j]'(by
      rw [computePreprocessTables_autocorrMat_row_size w γ k (by omega)]; omega) =
      autocorr w γ i j := by
  let diags := (Array.range (m + 1)).map fun j' ↦
    if 1 ≤ j' ∧ j' ≤ m then (buildDiagLen w γ j' (m + 1 - j')).2 else #[]
  have h1 : (computePreprocessTables w γ k).autocorrMat[i]'(by simp; omega) =
      (buildAutocorrRowAux diags m i (k - m + 2) (m + 1)).1 :=
    buildAutocorrMatAux_getElem diags m k (m + 1) i (by omega)
  rw [array_getElem_eq_of_eq _ (by rw [buildAutocorrRowAux_size]; omega) h1,
    buildAutocorrRowAux_getElem diags m i (k - m + 2) (m + 1) j (by omega)]
  simp only [diagMatEntry, show 1 ≤ j ∧ j ≤ i ∧ i ≤ m from ⟨hj, hij, him⟩, and_self, ↓reduceIte]
  exact diags_getD_getD_eq_autocorr w γ hj hij him

@[simp]
theorem computePreprocessTables_imax :
    (computePreprocessTables w γ k).imax = iMax w γ := by
  rw [prep_imax_eq, buildAutocorrMat, buildAutocorrMatAux_imaxBest, iMax_def]
  apply congrArg (· - 1)
  congr 1; ext i
  simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_range, buildAutocorrRowAux_hasLt]
  refine or_congr_right ⟨?_, ?_⟩
  · rintro ⟨_, hi2, him_lt, j, hj, hj2, hji, hlt_if⟩
    simp only [diagMatEntry, show 1 ≤ j ∧ j ≤ i ∧ i ≤ m from ⟨by omega, hji, le_of_lt him_lt⟩,
      and_self, ↓reduceIte] at hlt_if
    rw [diags_getD_getD_eq_autocorr w γ (by omega) hji (le_of_lt him_lt)] at hlt_if
    exact ⟨him_lt, hi2, j, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hj2, hji⟩,
      by rw [autocorrLt_def, hlt_if]; simp⟩⟩
  · rintro ⟨him_lt, hi2, j, hj⟩
    rw [Finset.mem_filter, Finset.mem_Icc] at hj
    refine ⟨by omega, hi2, him_lt, j, by omega, hj.1.1, hj.1.2, ?_⟩
    simp only [diagMatEntry,
      show 1 ≤ j ∧ j ≤ i ∧ i ≤ m from ⟨by omega, hj.1.2, le_of_lt him_lt⟩, and_self, ↓reduceIte]
    rw [diags_getD_getD_eq_autocorr w γ (by omega) hj.1.2 (le_of_lt him_lt)]
    have hlt_eq := hj.2; rw [autocorrLt_def] at hlt_eq
    by_cases h : autocorr w γ i j = Ordering.lt <;> simp_all

@[simp]
theorem computePreprocessTables_betamax :
    (computePreprocessTables w γ k).betamax = betaMax w γ k := by
  rw [prep_betamax_eq, buildAutocorrMat,
    buildAutocorrMatAux_bmaxBest _ m k (m + 1) (Nat.lt_succ_self m),
    buildAutocorrRowAux_bestJ, betaMax_def]
  apply congrArg (· - 2)
  congr 1; ext j
  simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_range, Finset.mem_Icc]
  refine or_congr_right ⟨?_, ?_⟩
  · rintro ⟨hj_lt, hj2, hjm, hlt_if⟩
    simp only [diagMatEntry, show 1 ≤ j ∧ j ≤ m ∧ m ≤ m from ⟨by omega, hjm, le_rfl⟩,
      and_self, ↓reduceIte] at hlt_if
    rw [diags_getD_getD_eq_autocorr w γ (by omega) hjm le_rfl] at hlt_if
    exact ⟨⟨hj2, hjm⟩, by rw [autocorrLt_def, hlt_if]; simp⟩
  · rintro ⟨⟨hj2, hjm⟩, hlt_eq⟩
    refine ⟨by omega, hj2, hjm, ?_⟩
    simp only [diagMatEntry, show 1 ≤ j ∧ j ≤ m ∧ m ≤ m from ⟨by omega, hjm, le_rfl⟩,
      and_self, ↓reduceIte]
    rw [diags_getD_getD_eq_autocorr w γ (by omega) hjm le_rfl]
    rw [autocorrLt_def] at hlt_eq
    by_cases h : autocorr w γ m j = Ordering.lt <;> simp_all

@[simp]
theorem computePreprocessTables_suffixInds_size :
    (computePreprocessTables w γ k).suffixInds.size = m := by
  simp [prep_suffixInds_eq]

/-- Every entry of `(computePreprocessTables w γ k).suffixInds` equals `antemerSuffixInd w γ l`. -/
theorem computePreprocessTables_suffixInds_get {l : ℕ} (hl : l < m) :
    (computePreprocessTables w γ k).suffixInds[l]'(by simp [hl]) = antemerSuffixInd w γ l := by
  simp only [prep_suffixInds_eq, Array.getElem_map, Array.getElem_range]
  exact fastSuffixInd_eq w γ hl

@[simp]
theorem computePreprocessTables_specMasks_size :
    (computePreprocessTables w γ k).specMasks.size = m + 2 := by
  simp [prep_specMasks_eq, buildSpecMasks]

@[simp]
theorem computePreprocessTables_specMasks_row_size {i : ℕ} (hi : i < m + 2) :
    ((computePreprocessTables w γ k).specMasks[i]'(by simp [hi])).size = Fintype.card α := by
  simp only [prep_specMasks_eq, buildSpecMasks, Array.getElem_map, Array.getElem_range]
  split_ifs <;> simp

/-- Membership specification of `specMasks`. -/
theorem computePreprocessTables_specMasks_get {i : ℕ} (hi : i < m + 2)
    {idx : ℕ} (hidx : idx < Fintype.card α) :
    ((computePreprocessTables w γ k).specMasks[i]'(by simp [hi]))[idx]'(by simp [hi, hidx]) =
      decide ((alphArray α)[idx]'(by simp [hidx]) ∈ specAlphabet w γ i) := by
  simp only [prep_specMasks_eq, buildSpecMasks, Array.getElem_map, Array.getElem_range]
  by_cases him : 1 ≤ i ∧ i ≤ m
  · have hidx' : idx < (alphArray α).size := by rw [alphArray_size]; exact hidx
    simp only [him, and_self, ↓reduceDIte, Array.getElem_map, Array.getElem_range]
    rw [dite_eq_left_of_eq_true (eq_true hidx')]
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq]
    exact (mem_specAlphabet_iff w γ him.1 him.2 ((alphArray α)[idx]'hidx')).symm
  · simp only [him, ↓reduceDIte, Array.getElem_replicate]
    rw [specAlphabet_def]
    rcases not_and_or.mp him with h1 | h2
    · simp [h1]
    · by_cases hi1 : 1 ≤ i <;> simp [hi1, h2]

@[simp]
theorem computePreprocessTables_specCards_size :
    (computePreprocessTables w γ k).specCards.size = m + 2 := by
  simp [prep_specCards_eq, buildSpecCards]

/-- Every entry of `specCards` equals `(specAlphabet w γ i).card`. -/
theorem computePreprocessTables_specCards_get {i : ℕ} (hi : i < m + 2) :
    (computePreprocessTables w γ k).specCards[i]'(by simp [hi]) =
      (specAlphabet w γ i).card := by
  have hsz := computePreprocessTables_specMasks_row_size w γ k hi
  simp only [prep_specCards_eq, buildSpecCards, Array.getElem_map]
  set mask := ((computePreprocessTables w γ k).specMasks)[i]'(by simp [hi])
  have hsum : sumArrayMap (Array.range mask.size)
      (fun idx ↦ if mask.getD idx false then 1 else 0) =
      ∑ idx ∈ Finset.range (Fintype.card α),
        if mask.getD idx false then 1 else 0 := by
    have hmap : Array.range mask.size = (Array.range mask.size).map id := by simp
    rw [hmap, sumArrayMap_range_map, hsz]
    rfl
  rw [hsum, Finset.sum_boole, Nat.cast_id]
  refine Finset.card_bij (fun idx hidx ↦ (alphArray α)[idx]'(by
      rw [alphArray_size]; exact Finset.mem_range.mp (Finset.mem_filter.mp hidx).1))
    (fun idx hidx ↦ ?_) (fun i₁ hi₁ i₂ hi₂ heq ↦ ?_) (fun a ha ↦ ?_)
  · rw [Finset.mem_filter, Finset.mem_range] at hidx
    rcases hidx with ⟨hlt, hm⟩
    rw [array_getD_eq_getElem _ _ _ (by omega),
      computePreprocessTables_specMasks_get w γ k hi hlt, decide_eq_true_eq] at hm
    exact hm
  · have hlt₁ : i₁ < Fintype.card α := Finset.mem_range.mp (Finset.mem_filter.mp hi₁).1
    have hlt₂ : i₂ < Fintype.card α := Finset.mem_range.mp (Finset.mem_filter.mp hi₂).1
    have hr := congrArg alphRank heq
    rwa [alphRank_alphArray_getElem i₁ hlt₁, alphRank_alphArray_getElem i₂ hlt₂] at hr
  · refine ⟨alphRank a, ?_, alphArray_getElem_alphRank a⟩
    have hlt := alphRank_lt a
    rw [Finset.mem_filter, Finset.mem_range]
    refine ⟨hlt, ?_⟩
    rw [array_getD_eq_getElem _ _ _ (by omega),
      computePreprocessTables_specMasks_get w γ k hi hlt, alphArray_getElem_alphRank]
    exact decide_eq_true ha

@[simp]
theorem computePreprocessTables_prefixVecs_size :
    (computePreprocessTables w γ k).prefixVecs.size = m + 1 := by
  simp [prep_prefixVecs_eq, buildPrefixVecsWithSteps]

@[simp]
theorem computePreprocessTables_prefixVecs_row_size {i : ℕ} (hi : i < m + 1) :
    ((computePreprocessTables w γ k).prefixVecs[i]'(by simp [hi])).size = Fintype.card α := by
  simp only [prep_prefixVecs_eq, buildPrefixVecsWithSteps, Array.getElem_map, Array.getElem_range]
  split_ifs <;> simp [fillPrefixRowAux_size]

/-- Entrywise specification of `prefixVecs`:
`prefixVecs[i][idx] = prefixLetterVec w γ i alph[idx]`. -/
theorem computePreprocessTables_prefixVecs_get {i : ℕ} (hi : i < m + 1)
    {idx : ℕ} (hidx : idx < Fintype.card α) :
    ((computePreprocessTables w γ k).prefixVecs[i]'(by simp [hi]))[idx]'(by simp [hi, hidx]) =
      prefixLetterVec w γ i ((alphArray α)[idx]'(by simp [hidx])) := by
  simp only [prep_prefixVecs_eq, buildPrefixVecsWithSteps, Array.getElem_map, Array.getElem_range]
  set wIdx := (computePreprocessTables w γ k).wIdx
  set rMat := (computePreprocessTables w γ k).autocorrMat
  by_cases him : 1 ≤ i ∧ i ≤ m
  · simp only [him, and_self, ↓reduceIte]
    have hw0_get : wIdx.getD 0 0 =
        alphRank (w.toList[0]'(by rw [vec_len w]; omega)) := by
      rw [array_getD_eq_getElem _ _ _ (by simp [wIdx]; omega)]
      exact computePreprocessTables_wIdx_get w γ k (by omega)
    have hrRow_eq : rMat.getD i #[] = rMat[i]'(by simp [rMat]; omega) :=
      array_getD_eq_getElem _ _ _ (by simp [rMat]; omega)
    set row₀ := (Array.replicate (alphArray α).size 0).setIfInBounds (wIdx.getD 0 0) (i + 1)
    have hrow₀_sz : row₀.size = Fintype.card α := by simp [row₀]
    have hrow₀_get : ∀ c (hc : c < Fintype.card α),
        row₀[c]'(by omega) =
          if (alphArray α)[c]'(by simp [hc]) =
              w.toList[0]'(by rw [vec_len w]; omega) then i + 1 else 0 := by
      intro c hc
      dsimp only [row₀]
      by_cases hceq : wIdx.getD 0 0 = c
      · have haeq : (alphArray α)[c]'(by simp [hc]) = w.toList[0]'(by rw [vec_len w]; omega) := by
          rw [hw0_get] at hceq
          have h1 := alphRank_alphArray_getElem c hc
          exact alphRank_inj.mp (h1.trans hceq.symm)
        simp only [hceq, Array.getElem_setIfInBounds_self, haeq, ↓reduceIte]
      · have hane : (alphArray α)[c]'(by simp [hc]) ≠ w.toList[0]'(by rw [vec_len w]; omega) := by
          intro h
          apply hceq
          rw [hw0_get, ← h, alphRank_alphArray_getElem c hc]
        rw [Array.getElem_setIfInBounds (by simp [hc])]
        simp only [hceq, ↓reduceIte, Array.getElem_replicate, hane]
    have hspec := fillPrefixRowAux_getElem w γ wIdx (rMat[i]'(by simp [rMat]; omega))
      him.1 him.2
      (computePreprocessTables_wIdx_size w γ k)
      (fun t ht ↦ computePreprocessTables_wIdx_get w γ k ht)
      (computePreprocessTables_autocorrMat_row_size w γ k (by omega))
      (fun j hj1 hji ↦ computePreprocessTables_autocorrMat_get w γ k hj1 hji him.2)
      row₀ hrow₀_sz hrow₀_get (i - 1) (by omega) ((alphArray α).size + 1) idx hidx
    have hlhs : (fillPrefixRowAux wIdx (rMat.getD i #[]) i (i - 1) row₀
        ((alphArray α).size + 1)).1[idx]'(by
          rw [fillPrefixRowAux_size, hrow₀_sz]; exact hidx) =
        (fillPrefixRowAux wIdx (rMat[i]'(by simp [rMat]; omega)) i (i - 1) row₀
          ((alphArray α).size + 1)).1[idx]'(by
            rw [fillPrefixRowAux_size, hrow₀_sz]; exact hidx) := by
      congr 1; congr 1; exact congrArg (fun x ↦ fillPrefixRowAux wIdx x i (i - 1) row₀ _) hrRow_eq
    rw [hlhs, hspec]
    have hlen : i - 1 + 1 = i := by omega
    rw [prefixLetterVec_def, dite_eq_left_of_eq_true (eq_true him.1),
      dite_eq_left_of_eq_true (eq_true him.2)]
    dsimp only
    simp_rw [hlen]
  · simp only [him, ↓reduceIte, Array.getElem_replicate]
    have hi0 : i = 0 := by omega
    subst hi0
    simp

@[simp]
theorem computePreprocessTables_antZeroCards_size :
    (computePreprocessTables w γ k).antZeroCards.size = m := by
  simp [prep_antZeroCards_eq, buildAntemerTabsWithSteps]

@[simp]
theorem computePreprocessTables_antNonzeroVecs_size :
    (computePreprocessTables w γ k).antNonzeroVecs.size = m := by
  simp [prep_antNonzeroVecs_eq, buildAntemerTabsWithSteps]

/-- Exact specification of `antZeroCards[i]` and `antNonzeroVecs[i]` for `1 ≤ i < m`. -/
theorem computePreprocessTables_antemer_spec {i : ℕ} (hi1 : 1 ≤ i) (him : i < m) :
    let prep := computePreprocessTables w γ k
    prep.antZeroCards[i]'(by simp [prep, him]) = (antemerAlphabetZero w γ i).card ∧
    (prep.antNonzeroVecs[i]'(by simp [prep, him])).size = (antemerAlphabetNonzero w γ i).card ∧
    (∀ g : ℕ → ℕ, sumArrayMap (prep.antNonzeroVecs[i]'(by simp [prep, him])) g =
      ∑ a ∈ antemerAlphabetNonzero w γ i, g (prefixLetterVec w γ i a)) ∧
    (∀ pos (hpos : pos < (prep.antNonzeroVecs[i]'(by simp [prep, him])).size),
      2 ≤ (prep.antNonzeroVecs[i]'(by simp [prep, him]))[pos]'hpos ∧
      (prep.antNonzeroVecs[i]'(by simp [prep, him]))[pos]'hpos ≤ i + 1) := by
  set prep := computePreprocessTables w γ k
  have hcond : 1 ≤ i ∧ i < m := ⟨hi1, him⟩
  have hi1_lt : i + 1 < m + 2 := by omega
  have h1_lt : 1 < m + 2 := by omega
  have hsm_i1 : prep.specMasks.getD (i + 1) #[] = prep.specMasks[i + 1]'(by simp [prep, hi1_lt]) :=
    array_getD_eq_getElem _ _ _ (by simp [prep, hi1_lt])
  have hsm_1 : prep.specMasks.getD 1 #[] = prep.specMasks[1]'(by simp [prep, h1_lt]) :=
    array_getD_eq_getElem _ _ _ (by simp [prep, h1_lt])
  have hw0 : prep.wIdx.getD 0 0 = alphRank (w.toList[0]'(by rw [vec_len w]; omega)) := by
    rw [array_getD_eq_getElem _ _ _ (by simp [prep]; omega)]
    exact computePreprocessTables_wIdx_get w γ k (by omega)
  have hrRow : prep.autocorrMat.getD i #[] = prep.autocorrMat[i]'(by simp [prep]; omega) :=
    array_getD_eq_getElem _ _ _ (by simp [prep]; omega)
  have htVec : prep.prefixVecs.getD i #[] = prep.prefixVecs[i]'(by simp [prep]; omega) :=
    array_getD_eq_getElem _ _ _ (by simp [prep]; omega)
  set mask₀ := intersectMaskWithInsert
    (prep.specMasks[i + 1]'(by simp [prep, hi1_lt]))
    (prep.specMasks[1]'(by simp [prep, h1_lt]))
    (alphRank (w.toList[0]'(by rw [vec_len w]; omega)))
  have hmask₀_sz : mask₀.size = Fintype.card α := by
    rw [intersectMaskWithInsert_size]
    exact computePreprocessTables_specMasks_row_size w γ k hi1_lt
  set maskF := (intersectAntemerAux (prep.autocorrMat[i]'(by simp [prep]; omega))
    prep.specMasks prep.wIdx i (i - 1) mask₀ (2 * (alphArray α).size)).1
  have hmaskF_sz : maskF.size = Fintype.card α := by
    rw [intersectAntemerAux_size, hmask₀_sz]
  have hmaskF_get : ∀ idx (hidx : idx < Fintype.card α),
      maskF[idx]'(by omega) =
        decide ((alphArray α)[idx]'(by simp [hidx]) ∈ antemerAlphabet w γ i) := by
    intro idx hidx
    have hloop := intersectAntemerAux_getElem w γ
      (prep.autocorrMat[i]'(by simp [prep]; omega)) prep.specMasks prep.wIdx hi1 him
      (computePreprocessTables_wIdx_size w γ k)
      (fun t ht ↦ computePreprocessTables_wIdx_get w γ k ht)
      (computePreprocessTables_autocorrMat_row_size w γ k (by omega))
      (fun j hj1 hji ↦ computePreprocessTables_autocorrMat_get w γ k hj1 hji (le_of_lt him))
      (computePreprocessTables_specMasks_size w γ k)
      (fun s hs ↦ computePreprocessTables_specMasks_row_size w γ k hs)
      (fun s hs c hc ↦ computePreprocessTables_specMasks_get w γ k hs hc)
      mask₀ hmask₀_sz (i - 1) (by omega) (2 * (alphArray α).size) idx hidx
    have hidx_i1 : idx < (prep.specMasks[i + 1]'(by simp [prep, hi1_lt])).size := by
      rw [computePreprocessTables_specMasks_row_size w γ k hi1_lt]; exact hidx
    have hidx_1 : idx < (prep.specMasks[1]'(by simp [prep, h1_lt])).size := by
      rw [computePreprocessTables_specMasks_row_size w γ k h1_lt]; exact hidx
    have hm₀ := intersectMaskWithInsert_getElem
      (prep.specMasks[i + 1]'(by simp [prep, hi1_lt]))
      (prep.specMasks[1]'(by simp [prep, h1_lt]))
      (alphRank (w.toList[0]'(by rw [vec_len w]; omega))) hidx_i1 hidx_1
    change maskF[idx]'(by omega) = _
    rw [show maskF[idx]'(by omega) = (intersectAntemerAux
        (prep.autocorrMat[i]'(by simp [prep]; omega)) prep.specMasks prep.wIdx i (i - 1)
        mask₀ (2 * (alphArray α).size)).1[idx]'(by
          rw [intersectAntemerAux_size, hmask₀_sz]; exact hidx) from rfl,
      hloop, hm₀,
      computePreprocessTables_specMasks_get w γ k hi1_lt hidx,
      computePreprocessTables_specMasks_get w γ k h1_lt hidx]
    have hlen : i - 1 + 1 = i := by omega
    simp_rw [hlen]
    have hidx_eq : decide (idx = alphRank (w.toList[0]'(by rw [vec_len w]; omega))) =
        decide ((alphArray α)[idx]'(by simp [hidx]) = w.toList[0]'(by rw [vec_len w]; omega)) := by
      apply Bool.eq_iff_iff.mpr
      simp only [decide_eq_true_eq]
      constructor
      · intro h
        have h1 := alphRank_alphArray_getElem idx hidx
        exact alphRank_inj.mp (h1.trans h)
      · intro h
        rw [← h, alphRank_alphArray_getElem idx hidx]
    rw [hidx_eq]
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq,
      mem_antemerAlphabet_iff w γ hi1 him, Finset.mem_insert, Finset.mem_Icc]
    refine ⟨?_, ?_⟩
    · rintro ⟨⟨h1, h2⟩, h3⟩
      refine ⟨h1, h2.symm, fun j hj2 hji hreq ↦ ?_⟩
      have h3j := h3 j ⟨hj2, hji⟩
      simp only [hj2, hji, and_self, ↓reduceDIte] at h3j
      exact h3j hreq
    · rintro ⟨h1, h2, h3⟩
      refine ⟨⟨h1, h2.symm⟩, fun j ⟨hj2, hji⟩ ↦ ?_⟩
      simp only [hj2, hji, and_self, ↓reduceDIte]
      intro hreq
      exact h3 j hj2 hji hreq
  obtain ⟨hp1, hp2, hp3, hp4⟩ := partitionMaskByVec_spec maskF
    (prep.prefixVecs[i]'(by simp [prep]; omega)) (antemerAlphabet w γ i)
    (prefixLetterVec w γ i) hmaskF_sz
    (computePreprocessTables_prefixVecs_row_size w γ k (by omega))
    hmaskF_get
    (fun idx hidx ↦ computePreprocessTables_prefixVecs_get w γ k (by omega) hidx)
  have hpair_z : prep.antZeroCards[i]'(by simp [prep, him]) =
      (partitionMaskByVec maskF (prep.prefixVecs[i]'(by simp [prep]; omega))).1 := by
    simp only [prep, prep_antZeroCards_eq, buildAntemerTabsWithSteps, Array.getElem_map,
      Array.getElem_range, hcond, and_self, ↓reduceIte]
    rw [hsm_i1, hsm_1, hw0, hrRow, htVec]
  have hpair_nz : prep.antNonzeroVecs[i]'(by simp [prep, him]) =
      (partitionMaskByVec maskF (prep.prefixVecs[i]'(by simp [prep]; omega))).2 := by
    simp only [prep, prep_antNonzeroVecs_eq, buildAntemerTabsWithSteps, Array.getElem_map,
      Array.getElem_range, hcond, and_self, ↓reduceIte]
    rw [hsm_i1, hsm_1, hw0, hrRow, htVec]
  refine ⟨hpair_z.trans hp1, by rw [hpair_nz]; exact hp2,
    fun g ↦ by rw [hpair_nz]; exact hp3 g, fun pos hpos ↦ ?_⟩
  have hpos' : pos < (partitionMaskByVec maskF
      (prep.prefixVecs[i]'(by simp [prep]; omega))).2.size := hpair_nz ▸ hpos
  have hget : (prep.antNonzeroVecs[i]'(by simp [prep, him]))[pos]'hpos =
      (partitionMaskByVec maskF (prep.prefixVecs[i]'(by simp [prep]; omega))).2[pos]'hpos' := by
    congr 1
  rw [hget]
  obtain ⟨a, _, hne, hval⟩ := hp4 pos hpos'
  rw [hval]
  exact ⟨two_le_prefixLetterVec_of_ne_zero w γ hi1 (le_of_lt him) a hne,
    prefixLetterVec_le w γ hi1 (le_of_lt him) a⟩

@[simp]
theorem computePreprocessTables_postDisjointZeroCards_size :
    (computePreprocessTables w γ k).postDisjointZeroCards.size = m := by
  simp [prep_postDisjointZeroCards_eq, buildPostDisjointTabsWithSteps]

@[simp]
theorem computePreprocessTables_postDisjointNonzeroVecs_size :
    (computePreprocessTables w γ k).postDisjointNonzeroVecs.size = m := by
  simp [prep_postDisjointNonzeroVecs_eq, buildPostDisjointTabsWithSteps]

/-- Exact specification of `postDisjointZeroCards[i]` and `postDisjointNonzeroVecs[i]` for
`1 ≤ i < m`. -/
theorem computePreprocessTables_postDisjoint_spec {i : ℕ} (hi1 : 1 ≤ i) (him : i < m) :
    let prep := computePreprocessTables w γ k
    prep.postDisjointZeroCards[i]'(by simp [prep, him]) =
      (postmerDisjointAlphabetZero w γ i).card ∧
    (prep.postDisjointNonzeroVecs[i]'(by simp [prep, him])).size =
      (postmerDisjointAlphabetNonzero w γ i).card ∧
    (∀ g : ℕ → ℕ, sumArrayMap (prep.postDisjointNonzeroVecs[i]'(by simp [prep, him])) g =
      ∑ a ∈ postmerDisjointAlphabetNonzero w γ i, g (prefixLetterVec w γ i a)) ∧
    (∀ pos (hpos : pos < (prep.postDisjointNonzeroVecs[i]'(by simp [prep, him])).size),
      2 ≤ (prep.postDisjointNonzeroVecs[i]'(by simp [prep, him]))[pos]'hpos ∧
      (prep.postDisjointNonzeroVecs[i]'(by simp [prep, him]))[pos]'hpos ≤ i + 1) := by
  set prep := computePreprocessTables w γ k
  have hcond : 1 ≤ i ∧ i < m := ⟨hi1, him⟩
  have hwi : prep.wIdx.getD i 0 = alphRank (w.toList[i]'(by rw [vec_len w]; omega)) := by
    rw [array_getD_eq_getElem _ _ _ (by simp [prep]; omega)]
    exact computePreprocessTables_wIdx_get w γ k him
  have htVec : prep.prefixVecs.getD i #[] = prep.prefixVecs[i]'(by simp [prep]; omega) :=
    array_getD_eq_getElem _ _ _ (by simp [prep]; omega)
  set maskD := (Array.range (alphArray α).size).map fun idx ↦
    decide (idx ≠ alphRank (w.toList[i]'(by rw [vec_len w]; omega)))
  have hmaskD_sz : maskD.size = Fintype.card α := by simp [maskD]
  have hmaskD_get : ∀ idx (hidx : idx < Fintype.card α),
      maskD[idx]'(by omega) =
        decide ((alphArray α)[idx]'(by simp [hidx]) ∈ postmerDisjointAlphabet w i) := by
    intro idx hidx
    simp only [maskD, Array.getElem_map, Array.getElem_range]
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq, mem_postmerDisjointAlphabet_iff w hi1 him]
    refine not_congr ⟨?_, ?_⟩
    · intro h
      have h1 := alphRank_alphArray_getElem idx hidx
      exact alphRank_inj.mp (h1.trans h)
    · intro h
      rw [← h, alphRank_alphArray_getElem idx hidx]
  obtain ⟨hp1, hp2, hp3, hp4⟩ := partitionMaskByVec_spec maskD
    (prep.prefixVecs[i]'(by simp [prep]; omega)) (postmerDisjointAlphabet w i)
    (prefixLetterVec w γ i) hmaskD_sz
    (computePreprocessTables_prefixVecs_row_size w γ k (by omega))
    hmaskD_get
    (fun idx hidx ↦ computePreprocessTables_prefixVecs_get w γ k (by omega) hidx)
  have hpair_z : prep.postDisjointZeroCards[i]'(by simp [prep, him]) =
      (partitionMaskByVec maskD (prep.prefixVecs[i]'(by simp [prep]; omega))).1 := by
    simp only [prep, prep_postDisjointZeroCards_eq, buildPostDisjointTabsWithSteps,
      Array.getElem_map, Array.getElem_range, hcond, and_self, ↓reduceIte]
    rw [hwi, htVec]
  have hpair_nz : prep.postDisjointNonzeroVecs[i]'(by simp [prep, him]) =
      (partitionMaskByVec maskD (prep.prefixVecs[i]'(by simp [prep]; omega))).2 := by
    simp only [prep, prep_postDisjointNonzeroVecs_eq, buildPostDisjointTabsWithSteps,
      Array.getElem_map, Array.getElem_range, hcond, and_self, ↓reduceIte]
    rw [hwi, htVec]
  refine ⟨hpair_z.trans hp1, by rw [hpair_nz]; exact hp2,
    fun g ↦ by rw [hpair_nz]; exact hp3 g, fun pos hpos ↦ ?_⟩
  have hpos' : pos < (partitionMaskByVec maskD
      (prep.prefixVecs[i]'(by simp [prep]; omega))).2.size := hpair_nz ▸ hpos
  have hget : (prep.postDisjointNonzeroVecs[i]'(by simp [prep, him]))[pos]'hpos =
      (partitionMaskByVec maskD (prep.prefixVecs[i]'(by simp [prep]; omega))).2[pos]'hpos' := by
    congr 1
  rw [hget]
  obtain ⟨a, _, hne, hval⟩ := hp4 pos hpos'
  rw [hval]
  exact ⟨two_le_prefixLetterVec_of_ne_zero w γ hi1 (le_of_lt him) a hne,
    prefixLetterVec_le w γ hi1 (le_of_lt him) a⟩

private theorem preprocessSteps_eq :
    preprocessSteps w γ k =
      (alphArray α).size + m + (m + 1) + zArraySteps w.toList + m +
      (buildAutocorrMat w γ k).2.2.2 + 2 * (m + 2) * (alphArray α).size +
      (buildPrefixVecsWithSteps m (alphArray α).size
        (computePreprocessTables w γ k).wIdx (computePreprocessTables w γ k).autocorrMat).2 +
      (buildAntemerTabsWithSteps m (alphArray α).size (computePreprocessTables w γ k).wIdx
        (computePreprocessTables w γ k).autocorrMat (computePreprocessTables w γ k).specMasks
        (computePreprocessTables w γ k).prefixVecs).2.2.1 +
      (buildPostDisjointTabsWithSteps m (alphArray α).size (computePreprocessTables w γ k).wIdx
        (computePreprocessTables w γ k).prefixVecs).2.2.1 := rfl

private theorem preprocessCells_eq :
    preprocessCells w γ k =
      (computePreprocessTables w γ k).alph.size + (computePreprocessTables w γ k).wIdx.size +
      (computePreprocessTables w γ k).sigmaPows.size + (computePreprocessTables w γ k).zArr.size +
      (computePreprocessTables w γ k).suffixInds.size + (m + 1) * (m + 1) + 2 +
      (m + 2) * (alphArray α).size + (computePreprocessTables w γ k).specCards.size +
      (m + 1) * (alphArray α).size + (computePreprocessTables w γ k).antZeroCards.size +
      (buildAntemerTabsWithSteps m (alphArray α).size (computePreprocessTables w γ k).wIdx
        (computePreprocessTables w γ k).autocorrMat (computePreprocessTables w γ k).specMasks
        (computePreprocessTables w γ k).prefixVecs).2.2.2 +
      (alphArray α).size + (computePreprocessTables w γ k).postDisjointZeroCards.size +
      (buildPostDisjointTabsWithSteps m (alphArray α).size (computePreprocessTables w γ k).wIdx
        (computePreprocessTables w γ k).prefixVecs).2.2.2 := rfl

private theorem preprocess_steps_arith {m sigma : ℕ} (hm : 1 ≤ m) (hs : 1 ≤ sigma) :
    sigma + m + (m + 1) + 2 * m + m + ((m + 1) * m + (m + 1) * (m + 1)) +
      2 * (m + 2) * sigma + (m + 1) * (sigma + m) + m * ((m + 2) * sigma) +
      m * (2 * sigma) ≤ 28 * (m ^ 2 * sigma) := by
  have hm2 : 1 ≤ m ^ 2 := Nat.one_le_pow 2 m hm
  have hm_le : m ≤ m ^ 2 := by nlinarith
  have hm2s : m ^ 2 ≤ m ^ 2 * sigma := Nat.le_mul_of_pos_right _ hs
  have hms : m * sigma ≤ m ^ 2 * sigma := Nat.mul_le_mul_right sigma hm_le
  have hs_le : sigma ≤ m ^ 2 * sigma := Nat.le_mul_of_pos_left sigma hm2
  have h1_le : 1 ≤ m ^ 2 * sigma := le_trans hm2 hm2s
  have hm1 : m ≤ m ^ 2 * sigma := le_trans hm_le hm2s
  have hexp : sigma + m + (m + 1) + 2 * m + m + ((m + 1) * m + (m + 1) * (m + 1)) +
      2 * (m + 2) * sigma + (m + 1) * (sigma + m) + m * ((m + 2) * sigma) + m * (2 * sigma) =
      m ^ 2 * sigma + 7 * (m * sigma) + 6 * sigma + 3 * m ^ 2 + 9 * m + 2 := by ring
  rw [hexp]; omega

private theorem preprocess_cells_arith {m sigma : ℕ} (hm : 1 ≤ m) :
    sigma + m + (m + 1) + m + m + (m + 1) * (m + 1) + 2 + (m + 2) * sigma +
      (m + 2) + (m + 1) * sigma + m + m * sigma + sigma + m + m * sigma ≤
      18 * (m ^ 2 + m * sigma) := by
  have hms_ge : sigma ≤ m * sigma := Nat.le_mul_of_pos_left sigma hm
  nlinarith

/-- Explicit upper bounds on the executed operation count `preprocessSteps w γ k` and allocated
cell count `preprocessCells w γ k` for all `1 ≤ m`. -/
theorem preprocessSteps_and_cells_le (hm : 1 ≤ m) :
    preprocessSteps w γ k ≤ 28 * (m ^ 2 * Fintype.card α) ∧
    preprocessCells w γ k ≤ 18 * (m ^ 2 + m * Fintype.card α) := by
  have hs : 1 ≤ Fintype.card α := Fintype.card_pos_iff.mpr ⟨0⟩
  have hsigma_eq : (alphArray α).size = Fintype.card α := alphArray_size α
  have hz : zArraySteps w.toList ≤ 2 * m := by simpa [vec_len w] using zArraySteps_le w.toList
  have hrSteps : (buildAutocorrMat w γ k).2.2.2 ≤ (m + 1) * m + (m + 1) * (m + 1) := by
    simp only [buildAutocorrMat]
    refine Nat.add_le_add_right (le_trans (sumArrayMap_le_mul _ _ m fun j _ ↦ ?_) (by simp)) _
    simp only [Array.getElem_range]; split_ifs <;> omega
  have hpref : (buildPrefixVecsWithSteps m (Fintype.card α)
      (computePreprocessTables w γ k).wIdx (computePreprocessTables w γ k).autocorrMat).2 ≤
      (m + 1) * (Fintype.card α + m) := by
    simp only [buildPrefixVecsWithSteps]
    refine le_trans (sumArrayMap_le_mul _ _ (Fintype.card α + m) fun i hi ↦ ?_) (by simp)
    simp only [Array.size_map, Array.size_range] at hi
    simp only [Array.getElem_range]
    rw [array_getD_eq_getElem _ _ _ (by simp [hi])]
    simp only [Array.getElem_map, Array.getElem_range]
    split_ifs <;> [rw [fillPrefixRowAux_steps]; dsimp only] <;> omega
  have hant_st : (buildAntemerTabsWithSteps m (Fintype.card α)
      (computePreprocessTables w γ k).wIdx (computePreprocessTables w γ k).autocorrMat
      (computePreprocessTables w γ k).specMasks (computePreprocessTables w γ k).prefixVecs).2.2.1 ≤
      m * ((m + 2) * Fintype.card α) := by
    simp only [buildAntemerTabsWithSteps]
    refine le_trans (sumArrayMap_le_mul _ _ ((m + 2) * Fintype.card α) fun i hi ↦ ?_) (by simp)
    simp only [Array.size_map, Array.size_range] at hi
    simp only [Array.getElem_range]
    rw [array_getD_eq_getElem _ _ _ (by simp [hi])]
    simp only [Array.getElem_map, Array.getElem_range]
    split_ifs with him
    · dsimp only
      have hi1_lt : i + 1 < m + 2 := by omega
      have hm₀_sz : (intersectMaskWithInsert
          ((computePreprocessTables w γ k).specMasks.getD (i + 1) #[])
          ((computePreprocessTables w γ k).specMasks.getD 1 #[])
          ((computePreprocessTables w γ k).wIdx.getD 0 0)).size = Fintype.card α := by
        rw [intersectMaskWithInsert_size, array_getD_eq_getElem _ _ _ (by simp [hi1_lt]),
          computePreprocessTables_specMasks_row_size w γ k hi1_lt]
      have hst := intersectAntemerAux_steps_le
        ((computePreprocessTables w γ k).autocorrMat.getD i #[])
        (computePreprocessTables w γ k).specMasks (computePreprocessTables w γ k).wIdx i (i - 1)
        (intersectMaskWithInsert ((computePreprocessTables w γ k).specMasks.getD (i + 1) #[])
          ((computePreprocessTables w γ k).specMasks.getD 1 #[])
          ((computePreprocessTables w γ k).wIdx.getD 0 0))
        (2 * Fintype.card α) (by rw [hm₀_sz]; exact hs)
      rw [hm₀_sz] at hst
      have hi_le : (i - 1) * Fintype.card α ≤ (m - 1) * Fintype.card α :=
        Nat.mul_le_mul_right _ (by omega)
      have hadd : 2 * Fintype.card α + (m - 1) * Fintype.card α + Fintype.card α =
          (m + 2) * Fintype.card α := by
        have hsum_m : 2 + (m - 1) + 1 = m + 2 := by omega
        calc 2 * Fintype.card α + (m - 1) * Fintype.card α + Fintype.card α
            = (2 + (m - 1) + 1) * Fintype.card α := by ring
          _ = (m + 2) * Fintype.card α := by rw [hsum_m]
      omega
    · dsimp only; have : 1 ≤ (m + 2) * Fintype.card α := Nat.mul_pos (by omega) hs; omega
  have hdisj_st : (buildPostDisjointTabsWithSteps m (Fintype.card α)
      (computePreprocessTables w γ k).wIdx (computePreprocessTables w γ k).prefixVecs).2.2.1 ≤
      m * (2 * Fintype.card α) := by
    simp only [buildPostDisjointTabsWithSteps]
    refine le_trans (sumArrayMap_le_mul _ _ (2 * Fintype.card α) fun i hi ↦ ?_) (by simp)
    simp only [Array.size_map, Array.size_range] at hi; simp only [Array.getElem_range]
    rw [array_getD_eq_getElem _ _ _ (by simp [hi])]
    simp only [Array.getElem_map, Array.getElem_range]; split_ifs <;> (dsimp only; omega)
  have hant_cells : (buildAntemerTabsWithSteps m (Fintype.card α)
      (computePreprocessTables w γ k).wIdx (computePreprocessTables w γ k).autocorrMat
      (computePreprocessTables w γ k).specMasks (computePreprocessTables w γ k).prefixVecs).2.2.2 ≤
      m * Fintype.card α := by
    rw [← hsigma_eq]
    change sumArrayMap (Array.range (computePreprocessTables w γ k).antNonzeroVecs.size)
      (fun i ↦ ((computePreprocessTables w γ k).antNonzeroVecs.getD i #[]).size) ≤
      m * (alphArray α).size
    have hsz : (computePreprocessTables w γ k).antNonzeroVecs.size = m :=
      computePreprocessTables_antNonzeroVecs_size w γ k
    rw [hsigma_eq, hsz]
    refine le_trans (sumArrayMap_le_mul (Array.range m) _ (Fintype.card α) fun i hi ↦ ?_) (by simp)
    rw [Array.size_range] at hi; simp only [Array.getElem_range]
    rw [array_getD_eq_getElem _ _ _ (by rw [hsz]; exact hi)]
    by_cases hi1 : 1 ≤ i
    · rw [(computePreprocessTables_antemer_spec w γ k hi1 hi).2.1]; exact Finset.card_le_univ _
    · obtain rfl : i = 0 := by omega
      simp [prep_antNonzeroVecs_eq, buildAntemerTabsWithSteps]
  have hdisj_cells : (buildPostDisjointTabsWithSteps m (Fintype.card α)
      (computePreprocessTables w γ k).wIdx (computePreprocessTables w γ k).prefixVecs).2.2.2 ≤
      m * Fintype.card α := by
    rw [← hsigma_eq]
    change sumArrayMap (Array.range (computePreprocessTables w γ k).postDisjointNonzeroVecs.size)
      (fun i ↦ ((computePreprocessTables w γ k).postDisjointNonzeroVecs.getD i #[]).size) ≤
      m * (alphArray α).size
    have hsz : (computePreprocessTables w γ k).postDisjointNonzeroVecs.size = m :=
      computePreprocessTables_postDisjointNonzeroVecs_size w γ k
    rw [hsigma_eq, hsz]
    refine le_trans (sumArrayMap_le_mul (Array.range m) _ (Fintype.card α) fun i hi ↦ ?_) (by simp)
    rw [Array.size_range] at hi; simp only [Array.getElem_range]
    rw [array_getD_eq_getElem _ _ _ (by rw [hsz]; exact hi)]
    by_cases hi1 : 1 ≤ i
    · rw [(computePreprocessTables_postDisjoint_spec w γ k hi1 hi).2.1]; exact Finset.card_le_univ _
    · obtain rfl : i = 0 := by omega
      simp [prep_postDisjointNonzeroVecs_eq, buildPostDisjointTabsWithSteps]
  constructor
  · rw [preprocessSteps_eq, hsigma_eq]; exact le_trans (by omega) (preprocess_steps_arith hm hs)
  · rw [preprocessCells_eq, computePreprocessTables_alph_size, computePreprocessTables_wIdx_size,
      computePreprocessTables_sigmaPows_size, computePreprocessTables_zArr, zArray_size,
      vec_len w, computePreprocessTables_suffixInds_size,
      computePreprocessTables_specCards_size, computePreprocessTables_antZeroCards_size,
      computePreprocessTables_postDisjointZeroCards_size, hsigma_eq]
    exact le_trans (by omega) (preprocess_cells_arith hm)

end TableAccessors

end Tables

end Papers.arxiv_2602_03337
