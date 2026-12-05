module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gabriela Araujo-Pardo, Cristina Dalfó,
   Mónica Reyes, "On the achromatic index of Johnson graphs $J(n,2)$", arXiv:2608.05056 (v1),
   https://arxiv.org/abs/2608.05056v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.AchromaticIndex
public import PaperLib.Combinatorics.EdgeColoring.Factorization
public import Papers.arxiv_2608_05056.TokenGraphBounds

import Mathlib.Tactic.FinCases

/-!
# Odd-$n$ Box-Decomposition Lower Bound and Explicit $7$-Edge-Coloring of $J(4, 2)$

This module formalizes two explicit complete proper edge-coloring lower-bound constructions for
Johnson graphs $J(n, 2)$ from *On the achromatic index of Johnson graphs $J(n, 2)$*
(`arXiv:2608.05056v1`, `FINALOnlyJhonsonGraphs_250726_.tex`):

1. **Odd-$n$ box-decomposition construction ($n \ge 3$ odd)**:
   Using `johnsonTwoEdgeEquiv (Fin n)`, the edge set of `johnsonGraph (Fin n) 2` partitions into
   $n$ edge-disjoint complete-graph boxes $\mathcal{B}_i \cong K_{n-1}$ on `{x : Fin n // x ≠ i}`.
   Since $n - 1$ is even, each box admits a $1$-factorization with $n - 2$ factors via
   `exists_isKFactorization_top_of_even_card`. Assigning distinct color coordinates `(i, c)` across
   boxes produces a complete proper $(n(n - 2))$-edge-coloring `oddBoxColoring`, yielding
   `((n * (n - 2) : ℕ) : ℕ∞) ≤ (johnsonGraph (Fin n) 2).achromaticIndex`.
2. **Explicit $7$-edge-coloring of $J(4, 2)$**:
   Defines the explicit coloring
   `johnsonFourColoring : (johnsonGraph (Fin 4) 2).EdgeLabeling (Fin 7)`
   whose color classes $\mathcal{C}_1, \dots, \mathcal{C}_7$ are pairwise-incident matchings,
   proves completeness and properness, and deduces
   `(7 : ℕ∞) ≤ (johnsonGraph (Fin 4) 2).achromaticIndex`.

## Main declarations

- **Odd-$n$ box construction**:
  `Papers.arxiv_2608_05056.oddBoxFactorization`,
  `Papers.arxiv_2608_05056.isKFactorization_oddBoxFactorization`,
  `Papers.arxiv_2608_05056.oddBoxColoring`, `Papers.arxiv_2608_05056.oddBoxColoring_def`,
  `Papers.arxiv_2608_05056.oddBoxColoring_apply`,
  `Papers.arxiv_2608_05056.oddBoxColoring_symm_apply`,
  `Papers.arxiv_2608_05056.isProperEdgeColoring_oddBoxColoring`,
  `Papers.arxiv_2608_05056.exists_incident_oddBoxColoring`,
  `Papers.arxiv_2608_05056.isCompleteEdgeColoring_oddBoxColoring`,
  `Papers.arxiv_2608_05056.isCompletelyEdgeColorable_johnsonGraph_two_odd`,
  `Papers.arxiv_2608_05056.lowerBound_johnsonGraph_two_odd`.
- **Explicit $7$-edge-coloring of $J(4, 2)$**:
  `Papers.arxiv_2608_05056.johnsonFourColoring`,
  `Papers.arxiv_2608_05056.johnsonFourColoring_eval`,
  `Papers.arxiv_2608_05056.isProperEdgeColoring_johnsonFourColoring`,
  `Papers.arxiv_2608_05056.isCompleteEdgeColoring_johnsonFourColoring`,
  `Papers.arxiv_2608_05056.isCompletelyEdgeColorable_johnsonGraph_fin_four_two`,
  `Papers.arxiv_2608_05056.seven_le_achromaticIndex_johnsonGraph_fin_four_two`.

## Source correspondence

Corresponds to `FINALOnlyJhonsonGraphs_250726_.tex`
(`arXiv:2608.05056v1`):
- Subsection 2.1 (`\label{subsec:lowerbound}`, "The case of odd $n$", lines 479–518) and the odd-$n$
  case of `\label{lower}`:
  - Box $1$-factorization: `Papers.arxiv_2608_05056.oddBoxFactorization`,
    `Papers.arxiv_2608_05056.isKFactorization_oddBoxFactorization`.
  - Box coloring $\varphi$ and box-ownership property: `Papers.arxiv_2608_05056.oddBoxColoring`,
    `Papers.arxiv_2608_05056.exists_incident_oddBoxColoring`.
  - Properness, completeness, and $\alpha_2(J(n, 2)) \ge n(n - 2)$:
    `Papers.arxiv_2608_05056.isProperEdgeColoring_oddBoxColoring`,
    `Papers.arxiv_2608_05056.isCompleteEdgeColoring_oddBoxColoring`,
    `Papers.arxiv_2608_05056.isCompletelyEdgeColorable_johnsonGraph_two_odd`,
    `Papers.arxiv_2608_05056.lowerBound_johnsonGraph_two_odd`.
- Subsection 2.3 (`\label{subsec:theorems}`, $n = 4$ case, lines 1224–1244) and Figure
  `\label{fig:J(4,2)}` (`J427.pdf`):
  - Color classes $\mathcal{C}_1, \dots, \mathcal{C}_7$ (indexed by `0, ..., 6 : Fin 7`):
    `Papers.arxiv_2608_05056.johnsonFourColoring`,
    `Papers.arxiv_2608_05056.johnsonFourColoring_eval`.
  - Properness, completeness, and $\alpha_2(J(4, 2)) \ge 7$:
    `Papers.arxiv_2608_05056.isProperEdgeColoring_johnsonFourColoring`,
    `Papers.arxiv_2608_05056.isCompleteEdgeColoring_johnsonFourColoring`,
    `Papers.arxiv_2608_05056.isCompletelyEdgeColorable_johnsonGraph_fin_four_two`,
    `Papers.arxiv_2608_05056.seven_le_achromaticIndex_johnsonGraph_fin_four_two`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2608_05056

open Finset SimpleGraph

/-! ### 1. Odd-$n$ Box-Decomposition Lower Bound (`n ≥ 3`, `Odd n`) -/

section OddLowerBound

private lemma card_ne_fin {n : ℕ} (i : Fin n) : Fintype.card {x : Fin n // x ≠ i} = n - 1 := by
  simp [Fintype.card_subtype_compl]

private lemma even_card_ne_fin {n : ℕ} (hodd : Odd n) (i : Fin n) :
    Even (Fintype.card {x : Fin n // x ≠ i}) := by
  rw [card_ne_fin]
  obtain ⟨k, rfl⟩ := hodd
  exact ⟨k, by omega⟩

private lemma exists_ne_fin {n : ℕ} (hn : 2 ≤ n) (i : Fin n) : ∃ j : Fin n, j ≠ i := by
  have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr hn
  exact exists_ne i

/-- For odd `n ≥ 3` and `i : Fin n`, a `1`-factorization of the complete graph on
`{x : Fin n // x ≠ i}` with `n - 2` factors, representing the box of `i` in `J(n, 2)`. -/
noncomputable def oddBoxFactorization {n : ℕ} (hn : 3 ≤ n) (hodd : Odd n) (i : Fin n) :
    Fin (n - 2) → SimpleGraph {x : Fin n // x ≠ i} :=
  have heven : Even (Fintype.card {x : Fin n // x ≠ i}) := by
    simp only [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_subtype_eq]
    obtain ⟨k, rfl⟩ := hodd
    exact ⟨k, by omega⟩
  have hsub : Fintype.card {x : Fin n // x ≠ i} = (n - 2) + 1 := by
    simp only [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_subtype_eq]
    omega
  have hcard : Fintype.card {x : Fin n // x ≠ i} - 1 = n - 2 := by
    rw [hsub, Nat.add_sub_cancel]
  (exists_isKFactorization_top_of_even_card heven).choose ∘ finCongr hcard.symm

/-- For every odd `n ≥ 3` and `i : Fin n`, `oddBoxFactorization hn hodd i` is a
`1`-factorization of `⊤ : SimpleGraph {x : Fin n // x ≠ i}`. -/
theorem isKFactorization_oddBoxFactorization {n : ℕ} (hn : 3 ≤ n) (hodd : Odd n) (i : Fin n) :
    (⊤ : SimpleGraph {x : Fin n // x ≠ i}).IsKFactorization 1
      (oddBoxFactorization hn hodd i) := by
  have heven : Even (Fintype.card {x : Fin n // x ≠ i}) := even_card_ne_fin hodd i
  have hsub : Fintype.card {x : Fin n // x ≠ i} = (n - 2) + 1 := by
    rw [card_ne_fin]
    omega
  have hcard : Fintype.card {x : Fin n // x ≠ i} - 1 = n - 2 := by
    rw [hsub, Nat.add_sub_cancel]
  exact (exists_isKFactorization_top_of_even_card heven).choose_spec.comp_equiv
    (finCongr hcard.symm)

/-- Box-decomposition edge-coloring of `johnsonGraph (Fin n) 2` for odd `n ≥ 3`: each edge
mapped by `johnsonTwoEdgeEquiv (Fin n)` to `⟨i, e⟩` receives color `(i, c)`, where `c` is the
`1`-factor index of `e` in `oddBoxFactorization hn hodd i`. -/
noncomputable def oddBoxColoring {n : ℕ} (hn : 3 ≤ n) (hodd : Odd n) :
    (johnsonGraph (Fin n) 2).EdgeLabeling (Fin n × Fin (n - 2)) :=
  fun f ↦
    let p := johnsonTwoEdgeEquiv (Fin n) f
    (p.1, (isKFactorization_oddBoxFactorization hn hodd p.1).lineGraphColoring p.2)

/-- Definitional expansion of `oddBoxColoring`. -/
theorem oddBoxColoring_def {n : ℕ} (hn : 3 ≤ n) (hodd : Odd n) :
    oddBoxColoring hn hodd = fun f ↦
      let p := johnsonTwoEdgeEquiv (Fin n) f
      (p.1, (isKFactorization_oddBoxFactorization hn hodd p.1).lineGraphColoring p.2) := by
  rfl

/-- Evaluation of `oddBoxColoring` at an arbitrary edge of `johnsonGraph (Fin n) 2`. -/
theorem oddBoxColoring_apply {n : ℕ} (hn : 3 ≤ n) (hodd : Odd n)
    (f : (johnsonGraph (Fin n) 2).edgeSet) :
    oddBoxColoring hn hodd f =
      ((johnsonTwoEdgeEquiv (Fin n) f).1,
        (isKFactorization_oddBoxFactorization hn hodd
          (johnsonTwoEdgeEquiv (Fin n) f).1).lineGraphColoring
          (johnsonTwoEdgeEquiv (Fin n) f).2) := by
  rfl

/-- Evaluation of `oddBoxColoring` on an edge `(johnsonTwoEdgeEquiv (Fin n)).symm ⟨i, e⟩` inside
the `i`-th box. -/
@[simp]
theorem oddBoxColoring_symm_apply {n : ℕ} (hn : 3 ≤ n) (hodd : Odd n) (i : Fin n)
    (e : (⊤ : SimpleGraph {x : Fin n // x ≠ i}).edgeSet) :
    oddBoxColoring hn hodd ((johnsonTwoEdgeEquiv (Fin n)).symm ⟨i, e⟩) =
      (i, (isKFactorization_oddBoxFactorization hn hodd i).lineGraphColoring e) := by
  have h := (johnsonTwoEdgeEquiv (Fin n)).apply_symm_apply ⟨i, e⟩
  rcases heq : johnsonTwoEdgeEquiv (Fin n) ((johnsonTwoEdgeEquiv (Fin n)).symm ⟨i, e⟩) with
    ⟨i', e'⟩
  rw [heq] at h
  cases h
  rw [oddBoxColoring_apply, heq]

/-- `oddBoxColoring hn hodd` is a proper edge-coloring of `johnsonGraph (Fin n) 2`. -/
theorem isProperEdgeColoring_oddBoxColoring {n : ℕ} (hn : 3 ≤ n) (hodd : Odd n) :
    (johnsonGraph (Fin n) 2).IsProperEdgeColoring (oddBoxColoring hn hodd) := by
  intro f₁ f₂ hadj hcol
  rcases h₁_eq : johnsonTwoEdgeEquiv (Fin n) f₁ with ⟨i₁, e₁⟩
  rcases h₂_eq : johnsonTwoEdgeEquiv (Fin n) f₂ with ⟨i₂, e₂⟩
  have hf₁ : f₁ = (johnsonTwoEdgeEquiv (Fin n)).symm ⟨i₁, e₁⟩ :=
    (Equiv.eq_symm_apply _).mpr h₁_eq
  have hf₂ : f₂ = (johnsonTwoEdgeEquiv (Fin n)).symm ⟨i₂, e₂⟩ :=
    (Equiv.eq_symm_apply _).mpr h₂_eq
  rw [hf₁, hf₂, oddBoxColoring_symm_apply, oddBoxColoring_symm_apply] at hcol
  obtain ⟨hi, hc⟩ := Prod.ext_iff.mp hcol
  subst hi
  have hadj' := lineGraph_adj_of_johnsonTwoEdgeEquiv_fst_eq hadj h₁_eq h₂_eq
  exact (isKFactorization_oddBoxFactorization hn hodd i₁).lineGraphColoring.valid hadj' hc

/-- Box-ownership property: for every box index `i : Fin n`, every `w : {x : Fin n // x ≠ i}`,
and every color coordinate `c : Fin (n - 2)`, there is an edge of `johnsonGraph (Fin n) 2`
incident to `pairSubtype w.2.symm` receiving color `(i, c)` under `oddBoxColoring hn hodd`. -/
theorem exists_incident_oddBoxColoring {n : ℕ} (hn : 3 ≤ n) (hodd : Odd n)
    (i : Fin n) (w : {x : Fin n // x ≠ i}) (c : Fin (n - 2)) :
    ∃ f : (johnsonGraph (Fin n) 2).edgeSet,
      pairSubtype w.2.symm ∈ (f : Sym2 {s : Finset (Fin n) // s.card = 2}) ∧
      oddBoxColoring hn hodd f = (i, c) := by
  have hH := isKFactorization_oddBoxFactorization hn hodd i
  have henc := (hH.isKFactor c).encard_neighborSet w
  obtain ⟨u, hu⟩ := Set.nonempty_of_encard_ne_zero (by rw [henc]; exact one_ne_zero)
  have hadj : (⊤ : SimpleGraph {x : Fin n // x ≠ i}).Adj w u := (hH.isKFactor c).le hu
  let e : (⊤ : SimpleGraph {x : Fin n // x ≠ i}).edgeSet := ⟨s(w, u), hadj⟩
  refine ⟨(johnsonTwoEdgeEquiv (Fin n)).symm ⟨i, e⟩, ?_, ?_⟩
  · rw [mem_johnsonTwoEdgeEquiv_symm_iff]
    exact ⟨w, Sym2.mem_mk_left w u, pairSubtype_val _⟩
  · rw [oddBoxColoring_symm_apply]
    congr 1
    exact (hH.lineGraphColoring_eq_iff e c).mpr hu

/-- For odd `n ≥ 3`, `oddBoxColoring hn hodd` is a complete proper `(Fin n × Fin (n - 2))`-edge
coloring of `johnsonGraph (Fin n) 2`. -/
theorem isCompleteEdgeColoring_oddBoxColoring {n : ℕ} (hn : 3 ≤ n) (hodd : Odd n) :
    (johnsonGraph (Fin n) 2).IsCompleteEdgeColoring (oddBoxColoring hn hodd) := by
  refine ⟨isProperEdgeColoring_oddBoxColoring hn hodd, ?_, ?_⟩
  · rintro ⟨i, c⟩
    obtain ⟨j, hji⟩ := exists_ne_fin (by omega) i
    obtain ⟨f, _, hf⟩ := exists_incident_oddBoxColoring hn hodd i ⟨j, hji⟩ c
    exact ⟨f, hf⟩
  · rintro ⟨i₁, c₁⟩ ⟨i₂, c₂⟩ hne
    by_cases hi : i₁ = i₂
    · subst hi
      obtain ⟨j, hji⟩ := exists_ne_fin (by omega) i₁
      obtain ⟨f₁, hf₁_mem, hf₁_col⟩ := exists_incident_oddBoxColoring hn hodd i₁ ⟨j, hji⟩ c₁
      obtain ⟨f₂, hf₂_mem, hf₂_col⟩ := exists_incident_oddBoxColoring hn hodd i₁ ⟨j, hji⟩ c₂
      have hf_ne : f₁ ≠ f₂ := fun h ↦ hne (hf₁_col.symm.trans (congrArg _ h |>.trans hf₂_col))
      exact ⟨f₁, f₂, lineGraph_adj_iff_exists.mpr ⟨hf_ne, pairSubtype hji.symm, hf₁_mem, hf₂_mem⟩,
        hf₁_col, hf₂_col⟩
    · obtain ⟨f₁, hf₁_mem, hf₁_col⟩ :=
        exists_incident_oddBoxColoring hn hodd i₁ ⟨i₂, Ne.symm hi⟩ c₁
      obtain ⟨f₂, hf₂_mem, hf₂_col⟩ := exists_incident_oddBoxColoring hn hodd i₂ ⟨i₁, hi⟩ c₂
      have hf₂_mem' : pairSubtype hi ∈ (f₂ : Sym2 {s : Finset (Fin n) // s.card = 2}) := by
        rwa [← pairSubtype_symm hi]
      have hf_ne : f₁ ≠ f₂ := fun h ↦ hne (hf₁_col.symm.trans (congrArg _ h |>.trans hf₂_col))
      exact ⟨f₁, f₂, lineGraph_adj_iff_exists.mpr ⟨hf_ne, pairSubtype hi, hf₁_mem, hf₂_mem'⟩,
        hf₁_col, hf₂_col⟩

/-- For every odd `n ≥ 3`, `johnsonGraph (Fin n) 2` admits a complete proper
`(n * (n - 2))`-edge-coloring. -/
theorem isCompletelyEdgeColorable_johnsonGraph_two_odd {n : ℕ} (hn : 3 ≤ n) (hodd : Odd n) :
    (johnsonGraph (Fin n) 2).IsCompletelyEdgeColorable (n * (n - 2)) := by
  have hc := isCompleteEdgeColoring_oddBoxColoring hn hodd
  let e : Fin n × Fin (n - 2) ≃ Fin (n * (n - 2)) := Fintype.equivFinOfCardEq (by simp)
  refine ⟨(oddBoxColoring hn hodd).compRight e, ?_⟩
  refine ⟨hc.1.compRight_of_injective e.injective, e.surjective.comp hc.2.1, fun a b hab ↦ ?_⟩
  obtain ⟨e₁, e₂, hadj, h₁, h₂⟩ := hc.2.2 (e.symm.injective.ne hab)
  exact ⟨e₁, e₂, hadj, by rw [EdgeLabeling.compRight_apply, h₁, e.apply_symm_apply],
    by rw [EdgeLabeling.compRight_apply, h₂, e.apply_symm_apply]⟩

/-- Odd-`n` lower bound on the achromatic index of `J(n, 2)`: for every odd `n ≥ 3`,
`n * (n - 2) ≤ (johnsonGraph (Fin n) 2).achromaticIndex`. -/
theorem lowerBound_johnsonGraph_two_odd {n : ℕ} (hn : 3 ≤ n) (hodd : Odd n) :
    ((n * (n - 2) : ℕ) : ℕ∞) ≤ (johnsonGraph (Fin n) 2).achromaticIndex :=
  (isCompletelyEdgeColorable_johnsonGraph_two_odd hn hodd).le_achromaticIndex

end OddLowerBound

/-! ### 2. Explicit `7`-Edge-Coloring of `J(4, 2)` -/

section JohnsonFour

private def finFourPairIndex (s : Finset (Fin 4)) : Fin 6 :=
  if (0 : Fin 4) ∈ s then
    if (1 : Fin 4) ∈ s then 0 else if (2 : Fin 4) ∈ s then 1 else 2
  else if (1 : Fin 4) ∈ s then
    if (2 : Fin 4) ∈ s then 3 else 4
  else 5

private def finFourPairOfIndex : Fin 6 → {s : Finset (Fin 4) // s.card = 2}
  | 0 => ⟨{0, 1}, by decide⟩
  | 1 => ⟨{0, 2}, by decide⟩
  | 2 => ⟨{0, 3}, by decide⟩
  | 3 => ⟨{1, 2}, by decide⟩
  | 4 => ⟨{1, 3}, by decide⟩
  | 5 => ⟨{2, 3}, by decide⟩

private def johnsonFourColorCode (a b : Fin 6) : Fin 7 :=
  match min a.1 b.1, max a.1 b.1 with
  | 0, 1 => 3
  | 0, 2 => 6
  | 0, 3 => 0
  | 0, 4 => 4
  | 1, 2 => 2
  | 1, 3 => 5
  | 1, 5 => 1
  | 2, 4 => 5
  | 2, 5 => 0
  | 3, 4 => 1
  | 3, 5 => 6
  | 4, 5 => 2
  | _, _ => 0

private lemma finFourPair_cases (s : {s : Finset (Fin 4) // s.card = 2}) :
    s = finFourPairOfIndex 0 ∨ s = finFourPairOfIndex 1 ∨ s = finFourPairOfIndex 2 ∨
      s = finFourPairOfIndex 3 ∨ s = finFourPairOfIndex 4 ∨ s = finFourPairOfIndex 5 := by
  have hmem : s.1 ∈ (Finset.univ : Finset (Fin 4)).powersetCard 2 :=
    Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, s.2⟩
  have hpow : (Finset.univ : Finset (Fin 4)).powersetCard 2 =
      {{0, 1}, {0, 2}, {0, 3}, {1, 2}, {1, 3}, {2, 3}} := by
    decide
  rw [hpow] at hmem
  simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
  rcases hmem with h | h | h | h | h | h <;> simp [finFourPairOfIndex, Subtype.ext_iff, h]

private lemma finFourPairOfIndex_finFourPairIndex (s : {s : Finset (Fin 4) // s.card = 2}) :
    finFourPairOfIndex (finFourPairIndex s.1) = s := by
  rcases finFourPair_cases s with rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private lemma johnsonFour_adj_index_iff (a b : Fin 6) :
    (johnsonGraph (Fin 4) 2).Adj (finFourPairOfIndex a) (finFourPairOfIndex b) ↔
      a ≠ b ∧ a.1 + b.1 ≠ 5 := by
  fin_cases a <;> fin_cases b <;> decide

private lemma johnsonFourColorCode_proper :
    ∀ a b₁ b₂ : Fin 6,
      a ≠ b₁ → a.1 + b₁.1 ≠ 5 →
      a ≠ b₂ → a.1 + b₂.1 ≠ 5 →
      johnsonFourColorCode a b₁ = johnsonFourColorCode a b₂ →
      b₁ = b₂ := by
  decide

private def neighborWithColor (i : Fin 6) (c : Fin 7) : Option (Fin 6) :=
  if johnsonFourColorCode i 0 = c ∧ i ≠ 0 ∧ i.1 + 0 ≠ 5 then some 0
  else if johnsonFourColorCode i 1 = c ∧ i ≠ 1 ∧ i.1 + 1 ≠ 5 then some 1
  else if johnsonFourColorCode i 2 = c ∧ i ≠ 2 ∧ i.1 + 2 ≠ 5 then some 2
  else if johnsonFourColorCode i 3 = c ∧ i ≠ 3 ∧ i.1 + 3 ≠ 5 then some 3
  else if johnsonFourColorCode i 4 = c ∧ i ≠ 4 ∧ i.1 + 4 ≠ 5 then some 4
  else if johnsonFourColorCode i 5 = c ∧ i ≠ 5 ∧ i.1 + 5 ≠ 5 then some 5
  else none

private def findCommonVertex (a b : Fin 7) : Fin 6 :=
  if (neighborWithColor 0 a).isSome ∧ (neighborWithColor 0 b).isSome then 0
  else if (neighborWithColor 1 a).isSome ∧ (neighborWithColor 1 b).isSome then 1
  else if (neighborWithColor 2 a).isSome ∧ (neighborWithColor 2 b).isSome then 2
  else if (neighborWithColor 3 a).isSome ∧ (neighborWithColor 3 b).isSome then 3
  else if (neighborWithColor 4 a).isSome ∧ (neighborWithColor 4 b).isSome then 4
  else 5

private lemma johnsonFourColorCode_complete :
    ∀ a b : Fin 7, a ≠ b →
      let i := findCommonVertex a b
      let j₁ := (neighborWithColor i a).getD 0
      let j₂ := (neighborWithColor i b).getD 0
      i ≠ j₁ ∧ i.1 + j₁.1 ≠ 5 ∧
      i ≠ j₂ ∧ i.1 + j₂.1 ≠ 5 ∧
      johnsonFourColorCode i j₁ = a ∧
      johnsonFourColorCode i j₂ = b := by
  decide

/-- Explicit `7`-edge-coloring of `johnsonGraph (Fin 4) 2` with color classes
`C₁ = {(01,12), (23,03)}` (`0`), `C₂ = {(12,13), (02,23)}` (`1`),
`C₃ = {(13,23), (03,02)}` (`2`), `C₄ = {(01,02)}` (`3`), `C₅ = {(01,13)}` (`4`),
`C₆ = {(13,03), (12,02)}` (`5`), and `C₇ = {(01,03), (23,12)}` (`6`). -/
def johnsonFourColoring : (johnsonGraph (Fin 4) 2).EdgeLabeling (Fin 7) :=
  let idx (s : Finset (Fin 4)) : ℕ :=
    if (0 : Fin 4) ∈ s then
      if (1 : Fin 4) ∈ s then 0 else if (2 : Fin 4) ∈ s then 1 else 2
    else if (1 : Fin 4) ∈ s then
      if (2 : Fin 4) ∈ s then 3 else 4
    else 5
  let code (a b : ℕ) : Fin 7 :=
    match min a b, max a b with
    | 0, 1 => 3
    | 0, 2 => 6
    | 0, 3 => 0
    | 0, 4 => 4
    | 1, 2 => 2
    | 1, 3 => 5
    | 1, 5 => 1
    | 2, 4 => 5
    | 2, 5 => 0
    | 3, 4 => 1
    | 3, 5 => 6
    | 4, 5 => 2
    | _, _ => 0
  EdgeLabeling.mk (fun s t _ ↦ code (idx s.1) (idx t.1))
    (fun s t _ ↦ by simp only [code, min_comm, max_comm])

private lemma finFourPairIndex_finFourPairOfIndex (a : Fin 6) :
    finFourPairIndex (finFourPairOfIndex a).1 = a := by
  fin_cases a <;> decide

private lemma johnsonFourColoring_get_eq (s t : {s : Finset (Fin 4) // s.card = 2})
    (h : (johnsonGraph (Fin 4) 2).Adj s t) :
    johnsonFourColoring.get s t h =
      johnsonFourColorCode (finFourPairIndex s.1) (finFourPairIndex t.1) := by
  rw [johnsonFourColoring, EdgeLabeling.get_mk]
  dsimp only [johnsonFourColorCode, finFourPairIndex]
  split_ifs <;> rfl

private lemma johnsonFourColoring_apply (s t : {s : Finset (Fin 4) // s.card = 2})
    (h : (johnsonGraph (Fin 4) 2).Adj s t) :
    johnsonFourColoring ⟨s(s, t), h⟩ =
      johnsonFourColorCode (finFourPairIndex s.1) (finFourPairIndex t.1) :=
  johnsonFourColoring_get_eq s t h

/-- Exact evaluation of `johnsonFourColoring` on each of the `12` edges of `johnsonGraph (Fin 4) 2`,
verifying literal agreement with the seven color classes `C₁, ..., C₇` (`0, ..., 6 : Fin 7`). -/
theorem johnsonFourColoring_eval :
    (∀ h, johnsonFourColoring.get ⟨{0, 1}, by decide⟩ ⟨{1, 2}, by decide⟩ h = 0) ∧
    (∀ h, johnsonFourColoring.get ⟨{2, 3}, by decide⟩ ⟨{0, 3}, by decide⟩ h = 0) ∧
    (∀ h, johnsonFourColoring.get ⟨{1, 2}, by decide⟩ ⟨{1, 3}, by decide⟩ h = 1) ∧
    (∀ h, johnsonFourColoring.get ⟨{0, 2}, by decide⟩ ⟨{2, 3}, by decide⟩ h = 1) ∧
    (∀ h, johnsonFourColoring.get ⟨{1, 3}, by decide⟩ ⟨{2, 3}, by decide⟩ h = 2) ∧
    (∀ h, johnsonFourColoring.get ⟨{0, 3}, by decide⟩ ⟨{0, 2}, by decide⟩ h = 2) ∧
    (∀ h, johnsonFourColoring.get ⟨{0, 1}, by decide⟩ ⟨{0, 2}, by decide⟩ h = 3) ∧
    (∀ h, johnsonFourColoring.get ⟨{0, 1}, by decide⟩ ⟨{1, 3}, by decide⟩ h = 4) ∧
    (∀ h, johnsonFourColoring.get ⟨{1, 3}, by decide⟩ ⟨{0, 3}, by decide⟩ h = 5) ∧
    (∀ h, johnsonFourColoring.get ⟨{1, 2}, by decide⟩ ⟨{0, 2}, by decide⟩ h = 5) ∧
    (∀ h, johnsonFourColoring.get ⟨{0, 1}, by decide⟩ ⟨{0, 3}, by decide⟩ h = 6) ∧
    (∀ h, johnsonFourColoring.get ⟨{2, 3}, by decide⟩ ⟨{1, 2}, by decide⟩ h = 6) := by
  refine ⟨fun h ↦ by rw [johnsonFourColoring_get_eq]; decide,
    fun h ↦ by rw [johnsonFourColoring_get_eq]; decide,
    fun h ↦ by rw [johnsonFourColoring_get_eq]; decide,
    fun h ↦ by rw [johnsonFourColoring_get_eq]; decide,
    fun h ↦ by rw [johnsonFourColoring_get_eq]; decide,
    fun h ↦ by rw [johnsonFourColoring_get_eq]; decide,
    fun h ↦ by rw [johnsonFourColoring_get_eq]; decide,
    fun h ↦ by rw [johnsonFourColoring_get_eq]; decide,
    fun h ↦ by rw [johnsonFourColoring_get_eq]; decide,
    fun h ↦ by rw [johnsonFourColoring_get_eq]; decide,
    fun h ↦ by rw [johnsonFourColoring_get_eq]; decide,
    fun h ↦ by rw [johnsonFourColoring_get_eq]; decide⟩

/-- `johnsonFourColoring` is a proper `7`-edge-coloring of `johnsonGraph (Fin 4) 2`. -/
theorem isProperEdgeColoring_johnsonFourColoring :
    (johnsonGraph (Fin 4) 2).IsProperEdgeColoring johnsonFourColoring := by
  rw [isProperEdgeColoring_iff_forall_adj]
  intro v w₁ w₂ h₁ h₂ hcol
  have hv := finFourPairOfIndex_finFourPairIndex v
  have hw₁ := finFourPairOfIndex_finFourPairIndex w₁
  have hw₂ := finFourPairOfIndex_finFourPairIndex w₂
  have hadj₁ := (johnsonFour_adj_index_iff _ _).mp (hv ▸ hw₁ ▸ h₁)
  have hadj₂ := (johnsonFour_adj_index_iff _ _).mp (hv ▸ hw₂ ▸ h₂)
  rw [johnsonFourColoring_apply, johnsonFourColoring_apply] at hcol
  have hb := johnsonFourColorCode_proper _ _ _ hadj₁.1 hadj₁.2 hadj₂.1 hadj₂.2 hcol
  exact hw₁.symm.trans (congrArg finFourPairOfIndex hb |>.trans hw₂)

/-- `johnsonFourColoring` is a complete proper `7`-edge-coloring of `johnsonGraph (Fin 4) 2`. -/
theorem isCompleteEdgeColoring_johnsonFourColoring :
    (johnsonGraph (Fin 4) 2).IsCompleteEdgeColoring johnsonFourColoring := by
  rw [isCompleteEdgeColoring_iff_forall_adj]
  have hcomp : ∀ ⦃a b : Fin 7⦄, a ≠ b →
      ∃ (v w₁ w₂ : {s : Finset (Fin 4) // s.card = 2})
        (h₁ : (johnsonGraph (Fin 4) 2).Adj v w₁)
        (h₂ : (johnsonGraph (Fin 4) 2).Adj v w₂),
        johnsonFourColoring.get v w₁ h₁ = a ∧ johnsonFourColoring.get v w₂ h₂ = b := by
    intro a b hab
    obtain ⟨h₁ne, h₁sum, h₂ne, h₂sum, hc₁, hc₂⟩ := johnsonFourColorCode_complete a b hab
    let i := findCommonVertex a b
    let j₁ := (neighborWithColor i a).getD 0
    let j₂ := (neighborWithColor i b).getD 0
    have hadj₁ : (johnsonGraph (Fin 4) 2).Adj (finFourPairOfIndex i) (finFourPairOfIndex j₁) :=
      (johnsonFour_adj_index_iff i j₁).mpr ⟨h₁ne, h₁sum⟩
    have hadj₂ : (johnsonGraph (Fin 4) 2).Adj (finFourPairOfIndex i) (finFourPairOfIndex j₂) :=
      (johnsonFour_adj_index_iff i j₂).mpr ⟨h₂ne, h₂sum⟩
    refine ⟨finFourPairOfIndex i, finFourPairOfIndex j₁, finFourPairOfIndex j₂,
      hadj₁, hadj₂, ?_, ?_⟩
    · rw [johnsonFourColoring_get_eq, finFourPairIndex_finFourPairOfIndex,
        finFourPairIndex_finFourPairOfIndex]
      exact hc₁
    · rw [johnsonFourColoring_get_eq, finFourPairIndex_finFourPairOfIndex,
        finFourPairIndex_finFourPairOfIndex]
      exact hc₂
  refine ⟨isProperEdgeColoring_johnsonFourColoring, fun a ↦ ?_, hcomp⟩
  obtain ⟨b, hab⟩ := exists_ne a
  obtain ⟨v, w₁, _, h₁, _, hc₁, _⟩ := hcomp hab.symm
  exact ⟨⟨s(v, w₁), h₁⟩, hc₁⟩

/-- `johnsonGraph (Fin 4) 2` admits a complete proper `7`-edge-coloring. -/
theorem isCompletelyEdgeColorable_johnsonGraph_fin_four_two :
    (johnsonGraph (Fin 4) 2).IsCompletelyEdgeColorable 7 :=
  ⟨johnsonFourColoring, isCompleteEdgeColoring_johnsonFourColoring⟩

/-- The achromatic index of `johnsonGraph (Fin 4) 2` is at least `7`. -/
theorem seven_le_achromaticIndex_johnsonGraph_fin_four_two :
    (7 : ℕ∞) ≤ (johnsonGraph (Fin 4) 2).achromaticIndex :=
  isCompletelyEdgeColorable_johnsonGraph_fin_four_two.le_achromaticIndex

end JohnsonFour

end Papers.arxiv_2608_05056
