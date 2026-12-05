module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiamiao Zhao, Yichen Wang, Mei Lu, "A
   generalization of Erdős-Hajnal problem on paths with equal-degree endpoints",
   arXiv:2605.03825, https://arxiv.org/abs/2605.03825. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2605_03825.BetaLeN

import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 4 Case 2 Discrepancy Witness Counterexample for `arXiv:2605.03825`

This module constructs an explicit `201`-vertex simple graph witness (`n = 100`, `ℓ = 3`)
refuting the local Section 4 Case 2 bounds (`main.tex` L907–908,
`arXiv:2605.03825`), as recorded in `Papers/arxiv_2605_03825/README.md` (`## Formalization Notes`).

Under the local Case 2 hypotheses `|V| = 2n + 1`, `G.degree u = G.maxDegree = 164`,
`maxDupDegree G = 46 ≤ n`, `a = #(betaA G ℓ n u) = 135 ≥ n`, `b = #(betaB G ℓ n u) = 65 ≤ n`,
`betaC G ℓ n u = ∅`, `betaZ1 G ℓ n u = ∅`, `#(E_B) = 268 ≤ 2 * ℓ * b = 390`, and distinct
degrees on `Y₀ := (betaB1 G ℓ n u).filter (a + 1 ≤ G.degree ·.1)` (`#Y₀ = 28`), `sec4Case2Witness`
satisfies `#(E_B) < #Y₀ * (#Y₀ + 1) / 2` (`268 < 406`) and
`Real.sqrt (4 * ℓ * b) < #Y₀` (`√780 < 28`).

## Main declarations

* `Papers.arxiv_2605_03825.sec4Case2Witness`,
  `Papers.arxiv_2605_03825.sec4Case2Witness_counterexample`

## Source correspondence

Witness for `Papers/arxiv_2605_03825/README.md` (`## Formalization Notes`) corresponding to
`main.tex` (`arXiv:2605.03825`):
* L907–908 (Case 2 triangular sum and `√(4ℓb)` bound discrepancy):
  `sec4Case2Witness_counterexample`.

## Formalization notes

Documents and constructs the Section 4 Case 2 witness listed in
`Papers/arxiv_2605_03825/README.md` (`## Formalization Notes`).
-/

public section

namespace Papers.arxiv_2605_03825

open Finset

section Sec4Case2Witness

/-- Vertex type for the `201`-vertex Section 4 Case 2 witness (`n = 100`, `ℓ = 3`). -/
abbrev Sec4Case2V := Unit ⊕ (Fin 27 × Fin 5) ⊕ (Fin 28 ⊕ Fin 37)

/-- Number of `R`-neighbors needed by vertex `y : Fin 28` to achieve `G`-degree `136 + y`. -/
def yNeeds (k : ℕ) : ℕ :=
  if k < 6 then 0 else if k < 23 then k - 5 else 1

/-- Cyclic starting offset in `Fin 37` for the `R`-neighborhood of `y : Fin 28`. -/
def yOffset (k : ℕ) : ℕ :=
  if k < 6 then 0 else if k ≤ 23 then (k - 6) * (k - 5) / 2 else 153 + (k - 23)

/-- Underlying relation defining `sec4Case2Witness` on
`Unit ⊕ (Fin 27 × Fin 5) ⊕ (Fin 28 ⊕ Fin 37)`.
* `u = Sum.inl ()` (`Δ = 164`),
* `A = Fin 27 × Fin 5` (`135` vertices, `99` in `A₁` and `36` in `A₂`),
* `Y₀ = Fin 28` (`28` vertices with distinct degrees `136..163` in `G` and `0..27` in `G[V₁]`),
* `R = Fin 37` (`37` vertices, `45..46` total degree, `4..5` degree in `G[V₁]`). -/
def sec4Case2Rel : Sec4Case2V → Sec4Case2V → Prop
  | Sum.inl (), Sum.inr (Sum.inl (q, m)) => q.1 * 5 + m.1 < 99
  | Sum.inl (), Sum.inr (Sum.inr _) => True
  | Sum.inr (Sum.inl _), Sum.inr (Sum.inr (Sum.inl _)) => True
  | Sum.inr (Sum.inl (q, _)), Sum.inr (Sum.inr (Sum.inr r)) =>
      if r.1 < 27 then (q.1 + 27 - r.1) % 27 < 8
      else (q.1 + 27 - (8 * (r.1 - 27)) % 27) % 27 < 8
  | Sum.inr (Sum.inr (Sum.inl y₁)), Sum.inr (Sum.inr (Sum.inl y₂)) =>
      y₁ ≠ y₂ ∧
        ((23 ≤ y₁.1 ∧ 23 ≤ y₂.1) ∨ (y₁.1 < 5 ∧ 28 - y₁.1 ≤ y₂.1) ∨
          (y₂.1 < 5 ∧ 28 - y₂.1 ≤ y₁.1) ∨ (5 ≤ y₁.1 ∧ y₁.1 < 23 ∧ 23 ≤ y₂.1) ∨
          (5 ≤ y₂.1 ∧ y₂.1 < 23 ∧ 23 ≤ y₁.1))
  | Sum.inr (Sum.inr (Sum.inl y)), Sum.inr (Sum.inr (Sum.inr r)) =>
      (r.1 + 37 - yOffset y.1 % 37) % 37 < yNeeds y.1
  | _, _ => False

/-- Local decidable instance for `sec4Case2Rel`. -/
local instance instDecidableRelSec4Case2Rel : DecidableRel sec4Case2Rel
  | Sum.inl (), Sum.inl () => inferInstanceAs (Decidable False)
  | Sum.inl (), Sum.inr (Sum.inl (q, m)) => inferInstanceAs (Decidable (q.1 * 5 + m.1 < 99))
  | Sum.inl (), Sum.inr (Sum.inr _) => inferInstanceAs (Decidable True)
  | Sum.inr (Sum.inl _), Sum.inl () => inferInstanceAs (Decidable False)
  | Sum.inr (Sum.inl _), Sum.inr (Sum.inl _) => inferInstanceAs (Decidable False)
  | Sum.inr (Sum.inl _), Sum.inr (Sum.inr (Sum.inl _)) => inferInstanceAs (Decidable True)
  | Sum.inr (Sum.inl (q, _)), Sum.inr (Sum.inr (Sum.inr r)) =>
      inferInstanceAs (Decidable (if r.1 < 27 then (q.1 + 27 - r.1) % 27 < 8
        else (q.1 + 27 - (8 * (r.1 - 27)) % 27) % 27 < 8))
  | Sum.inr (Sum.inr (Sum.inl _)), Sum.inl () => inferInstanceAs (Decidable False)
  | Sum.inr (Sum.inr (Sum.inl _)), Sum.inr (Sum.inl _) => inferInstanceAs (Decidable False)
  | Sum.inr (Sum.inr (Sum.inl y₁)), Sum.inr (Sum.inr (Sum.inl y₂)) =>
      inferInstanceAs (Decidable (y₁ ≠ y₂ ∧
        ((23 ≤ y₁.1 ∧ 23 ≤ y₂.1) ∨ (y₁.1 < 5 ∧ 28 - y₁.1 ≤ y₂.1) ∨
          (y₂.1 < 5 ∧ 28 - y₂.1 ≤ y₁.1) ∨ (5 ≤ y₁.1 ∧ y₁.1 < 23 ∧ 23 ≤ y₂.1) ∨
          (5 ≤ y₂.1 ∧ y₂.1 < 23 ∧ 23 ≤ y₁.1))))
  | Sum.inr (Sum.inr (Sum.inl y)), Sum.inr (Sum.inr (Sum.inr r)) =>
      inferInstanceAs (Decidable ((r.1 + 37 - yOffset y.1 % 37) % 37 < yNeeds y.1))
  | Sum.inr (Sum.inr (Sum.inr _)), Sum.inl () => inferInstanceAs (Decidable False)
  | Sum.inr (Sum.inr (Sum.inr _)), Sum.inr (Sum.inl _) => inferInstanceAs (Decidable False)
  | Sum.inr (Sum.inr (Sum.inr _)), Sum.inr (Sum.inr (Sum.inl _)) =>
      inferInstanceAs (Decidable False)
  | Sum.inr (Sum.inr (Sum.inr _)), Sum.inr (Sum.inr (Sum.inr _)) =>
      inferInstanceAs (Decidable False)

/-- Explicit `201`-vertex simple graph witness (`n = 100`, `ℓ = 3`) for Section 4 Case 2. -/
def sec4Case2Witness : SimpleGraph Sec4Case2V :=
  SimpleGraph.fromRel sec4Case2Rel

/-- Local decidable adjacency instance for `sec4Case2Witness`. -/
local instance instDecidableRelSec4Case2Witness : DecidableRel sec4Case2Witness.Adj :=
  fun x y ↦ inferInstanceAs (Decidable (x ≠ y ∧ (sec4Case2Rel x y ∨ sec4Case2Rel y x)))

private lemma sec4Case2_u_adj_A (qm : Fin 27 × Fin 5) :
    sec4Case2Witness.Adj (Sum.inl ()) (Sum.inr (Sum.inl qm)) ↔ qm.1.1 * 5 + qm.2.1 < 99 := by
  simp only [sec4Case2Witness, SimpleGraph.fromRel_adj, sec4Case2Rel, ne_eq, reduceCtorEq,
    not_false_eq_true, or_false, true_and]

private lemma sec4Case2_u_adj_B (w : Fin 28 ⊕ Fin 37) :
    sec4Case2Witness.Adj (Sum.inl ()) (Sum.inr (Sum.inr w)) := by
  simp only [sec4Case2Witness, SimpleGraph.fromRel_adj, sec4Case2Rel, ne_eq, reduceCtorEq,
    not_false_eq_true, or_false, and_self]

private lemma sec4Case2_A_not_adj (a₁ a₂ : Fin 27 × Fin 5) :
    ¬ sec4Case2Witness.Adj (Sum.inr (Sum.inl a₁)) (Sum.inr (Sum.inl a₂)) := by
  simp only [sec4Case2Witness, SimpleGraph.fromRel_adj, sec4Case2Rel, or_self, and_false,
    not_false_eq_true]

private lemma sec4Case2_A_adj_Y0 (a : Fin 27 × Fin 5) (y : Fin 28) :
    sec4Case2Witness.Adj (Sum.inr (Sum.inl a)) (Sum.inr (Sum.inr (Sum.inl y))) := by
  simp only [sec4Case2Witness, SimpleGraph.fromRel_adj, sec4Case2Rel, ne_eq, Sum.inr.injEq,
    reduceCtorEq, not_false_eq_true, or_false, and_self]

private lemma sec4Case2_A_adj_R (a : Fin 27 × Fin 5) (r : Fin 37) :
    sec4Case2Witness.Adj (Sum.inr (Sum.inl a)) (Sum.inr (Sum.inr (Sum.inr r))) ↔
      if r.1 < 27 then (a.1.1 + 27 - r.1) % 27 < 8
      else (a.1.1 + 27 - (8 * (r.1 - 27)) % 27) % 27 < 8 := by
  simp only [sec4Case2Witness, SimpleGraph.fromRel_adj, sec4Case2Rel, ne_eq, Sum.inr.injEq,
    reduceCtorEq, not_false_eq_true, or_false, true_and]

private lemma sec4Case2_Y0_adj_Y0 (y₁ y₂ : Fin 28) :
    sec4Case2Witness.Adj (Sum.inr (Sum.inr (Sum.inl y₁))) (Sum.inr (Sum.inr (Sum.inl y₂))) ↔
      y₁ ≠ y₂ ∧
        ((23 ≤ y₁.1 ∧ 23 ≤ y₂.1) ∨ (y₁.1 < 5 ∧ 28 - y₁.1 ≤ y₂.1) ∨
          (y₂.1 < 5 ∧ 28 - y₂.1 ≤ y₁.1) ∨ (5 ≤ y₁.1 ∧ y₁.1 < 23 ∧ 23 ≤ y₂.1) ∨
          (5 ≤ y₂.1 ∧ y₂.1 < 23 ∧ 23 ≤ y₁.1)) := by
  simp only [sec4Case2Witness, SimpleGraph.fromRel_adj, sec4Case2Rel, ne_eq, Sum.inr.injEq,
    Sum.inl.injEq]
  constructor
  · rintro ⟨_, ⟨hne, h⟩ | ⟨hne, h⟩⟩
    · exact ⟨hne, h⟩
    · refine ⟨Ne.symm hne, ?_⟩
      tauto
  · rintro ⟨hne, h⟩
    exact ⟨hne, Or.inl ⟨hne, h⟩⟩

private lemma sec4Case2_Y0_adj_R (y : Fin 28) (r : Fin 37) :
    sec4Case2Witness.Adj (Sum.inr (Sum.inr (Sum.inl y))) (Sum.inr (Sum.inr (Sum.inr r))) ↔
      (r.1 + 37 - yOffset y.1 % 37) % 37 < yNeeds y.1 := by
  simp only [sec4Case2Witness, SimpleGraph.fromRel_adj, sec4Case2Rel, ne_eq, Sum.inr.injEq,
    reduceCtorEq, not_false_eq_true, or_false, true_and]

private lemma sec4Case2_R_not_adj (r₁ r₂ : Fin 37) :
    ¬ sec4Case2Witness.Adj (Sum.inr (Sum.inr (Sum.inr r₁))) (Sum.inr (Sum.inr (Sum.inr r₂))) := by
  simp only [sec4Case2Witness, SimpleGraph.fromRel_adj, sec4Case2Rel, or_self, and_false,
    not_false_eq_true]

private lemma card_filter_A_lt_99 :
    ((Finset.univ : Finset (Fin 27 × Fin 5)).filter fun qm ↦ qm.1.1 * 5 + qm.2.1 < 99).card =
      99 := by
  decide

private lemma card_filter_R_of_q (q : Fin 27) :
    ((Finset.univ : Finset (Fin 37)).filter fun r ↦
      if r.1 < 27 then (q.1 + 27 - r.1) % 27 < 8
      else (q.1 + 27 - (8 * (r.1 - 27)) % 27) % 27 < 8).card ∈ ({10, 11} : Finset ℕ) := by
  revert q
  decide

private lemma card_filter_A_of_r (r : Fin 37) :
    ((Finset.univ : Finset (Fin 27)).filter fun q ↦
      if r.1 < 27 then (q.1 + 27 - r.1) % 27 < 8
      else (q.1 + 27 - (8 * (r.1 - 27)) % 27) % 27 < 8).card = 8 := by
  revert r
  decide

private lemma card_filter_Y0_adj (y : Fin 28) :
    ((Finset.univ : Finset (Fin 28)).filter fun y₂ ↦
      y ≠ y₂ ∧
        ((23 ≤ y.1 ∧ 23 ≤ y₂.1) ∨ (y.1 < 5 ∧ 28 - y.1 ≤ y₂.1) ∨
          (y₂.1 < 5 ∧ 28 - y₂.1 ≤ y.1) ∨ (5 ≤ y.1 ∧ y.1 < 23 ∧ 23 ≤ y₂.1) ∨
          (5 ≤ y₂.1 ∧ y₂.1 < 23 ∧ 23 ≤ y.1))).card = y.1 - yNeeds y.1 := by
  revert y
  decide

private lemma card_filter_R_of_y (y : Fin 28) :
    ((Finset.univ : Finset (Fin 37)).filter fun r ↦
      (r.1 + 37 - yOffset y.1 % 37) % 37 < yNeeds y.1).card = yNeeds y.1 := by
  revert y
  decide

private lemma card_filter_Y0_of_r (r : Fin 37) :
    ((Finset.univ : Finset (Fin 28)).filter fun y ↦
      (r.1 + 37 - yOffset y.1 % 37) % 37 < yNeeds y.1).card ∈ ({4, 5} : Finset ℕ) := by
  revert r
  decide

private lemma yNeeds_le_val (y : Fin 28) : yNeeds y.1 ≤ y.1 := by
  revert y
  decide

private lemma sum_Y0_vals : (∑ y : Fin 28, y.1) = 378 := by
  decide

private lemma sum_Y0_deg_of_r :
    (∑ r : Fin 37, ((Finset.univ : Finset (Fin 28)).filter fun y ↦
      (r.1 + 37 - yOffset y.1 % 37) % 37 < yNeeds y.1).card) = 158 := by
  decide

private lemma card_filter_Y0_23_of_lt23 (y : Fin 28) (hy : y.1 < 23) :
    ((Finset.univ.filter fun y₂ : Fin 28 ↦ 23 ≤ y₂.1).filter fun y₂ ↦
      y ≠ y₂ ∧
        ((23 ≤ y.1 ∧ 23 ≤ y₂.1) ∨ (y.1 < 5 ∧ 28 - y.1 ≤ y₂.1) ∨
          (y₂.1 < 5 ∧ 28 - y₂.1 ≤ y.1) ∨ (5 ≤ y.1 ∧ y.1 < 23 ∧ 23 ≤ y₂.1) ∨
          (5 ≤ y₂.1 ∧ y₂.1 < 23 ∧ 23 ≤ y.1))).card ≤ 5 := by
  revert y hy
  decide

private lemma card_filter_Y0_23_of_ge23 (y : Fin 28) (hy : 23 ≤ y.1) :
    ((Finset.univ.filter fun y₂ : Fin 28 ↦ 23 ≤ y₂.1).filter fun y₂ ↦
      y ≠ y₂ ∧
        ((23 ≤ y.1 ∧ 23 ≤ y₂.1) ∨ (y.1 < 5 ∧ 28 - y.1 ≤ y₂.1) ∨
          (y₂.1 < 5 ∧ 28 - y₂.1 ≤ y.1) ∨ (5 ≤ y.1 ∧ y.1 < 23 ∧ 23 ≤ y₂.1) ∨
          (5 ≤ y₂.1 ∧ y₂.1 < 23 ∧ 23 ≤ y.1))).card = 4 := by
  revert y hy
  decide

private lemma sec4Case2_deg_u :
    sec4Case2Witness.degree (Sum.inl ()) = 164 := by
  let embA : Fin 27 × Fin 5 ↪ Sec4Case2V :=
    ⟨fun a ↦ Sum.inr (Sum.inl a), fun _ _ h ↦ Sum.inl.inj (Sum.inr.inj h)⟩
  let embB : Fin 28 ⊕ Fin 37 ↪ Sec4Case2V :=
    ⟨fun b ↦ Sum.inr (Sum.inr b), fun _ _ h ↦ Sum.inr.inj (Sum.inr.inj h)⟩
  let A1 := (Finset.univ : Finset (Fin 27 × Fin 5)).filter fun qm ↦ qm.1.1 * 5 + qm.2.1 < 99
  have hnbr : sec4Case2Witness.neighborFinset (Sum.inl ()) =
      A1.map embA ∪ (Finset.univ : Finset (Fin 28 ⊕ Fin 37)).map embB := by
    ext x
    rcases x with ⟨⟩ | (qm | w)
    · simp only [SimpleGraph.mem_neighborFinset, Finset.mem_union, Finset.mem_map, embA, embB,
        A1, Finset.mem_filter, Finset.mem_univ, true_and, reduceCtorEq, and_false, exists_false,
        or_self, iff_false]
      exact sec4Case2Witness.loopless.irrefl _
    · rw [SimpleGraph.mem_neighborFinset, sec4Case2_u_adj_A]
      simp only [Finset.mem_union, Finset.mem_map, embA, embB, A1, Finset.mem_filter,
        Finset.mem_univ, true_and]
      constructor
      · intro hqm; left; exact ⟨qm, hqm, rfl⟩
      · rintro (⟨a, ha, heq⟩ | ⟨b, heq⟩)
        · obtain rfl : a = qm := Sum.inl.inj (Sum.inr.inj heq)
          exact ha
        · change Sum.inr (Sum.inr b) = Sum.inr (Sum.inl qm) at heq
          simp at heq
    · rw [SimpleGraph.mem_neighborFinset]
      simp only [sec4Case2_u_adj_B, Finset.mem_union, Finset.mem_map, embA, embB,
        Finset.mem_univ, true_and, true_iff]
      right; exact ⟨w, rfl⟩
  have hdisj : Disjoint (A1.map embA) ((Finset.univ : Finset (Fin 28 ⊕ Fin 37)).map embB) := by
    rw [Finset.disjoint_left]
    rintro x hx1 hx2
    rcases Finset.mem_map.mp hx1 with ⟨a, _, rfl⟩
    rcases Finset.mem_map.mp hx2 with ⟨b, _, heq⟩
    have : Sum.inr (Sum.inr b) = Sum.inr (Sum.inl a) := heq
    simp at this
  rw [← SimpleGraph.card_neighborFinset_eq_degree, hnbr, Finset.card_union_of_disjoint hdisj,
    Finset.card_map, Finset.card_map, card_filter_A_lt_99, Finset.card_univ, Fintype.card_sum,
    Fintype.card_fin, Fintype.card_fin]

private lemma sec4Case2_deg_A (qm : Fin 27 × Fin 5) :
    (qm.1.1 * 5 + qm.2.1 < 99 →
      sec4Case2Witness.degree (Sum.inr (Sum.inl qm)) ∈ ({39, 40} : Finset ℕ)) ∧
    (99 ≤ qm.1.1 * 5 + qm.2.1 →
      sec4Case2Witness.degree (Sum.inr (Sum.inl qm)) ∈ ({38, 39} : Finset ℕ)) := by
  let S_R : Finset (Fin 37) := Finset.univ.filter fun r ↦
    if r.1 < 27 then (qm.1.1 + 27 - r.1) % 27 < 8
    else (qm.1.1 + 27 - (8 * (r.1 - 27)) % 27) % 27 < 8
  have hSR : #S_R ∈ ({10, 11} : Finset ℕ) := card_filter_R_of_q qm.1
  let embY : Fin 28 ↪ Sec4Case2V :=
    ⟨fun y ↦ Sum.inr (Sum.inr (Sum.inl y)),
      fun _ _ h ↦ Sum.inl.inj (Sum.inr.inj (Sum.inr.inj h))⟩
  let embR : Fin 37 ↪ Sec4Case2V :=
    ⟨fun r ↦ Sum.inr (Sum.inr (Sum.inr r)),
      fun _ _ h ↦ Sum.inr.inj (Sum.inr.inj (Sum.inr.inj h))⟩
  let base := (Finset.univ : Finset (Fin 28)).map embY ∪ S_R.map embR
  have hdisj : Disjoint ((Finset.univ : Finset (Fin 28)).map embY) (S_R.map embR) := by
    rw [Finset.disjoint_left]
    rintro x hy hr
    rcases Finset.mem_map.mp hy with ⟨y, _, rfl⟩
    rcases Finset.mem_map.mp hr with ⟨r, _, heq⟩
    have : Sum.inr (Sum.inr (Sum.inr r)) = Sum.inr (Sum.inr (Sum.inl y)) := heq
    simp at this
  have hbase_card : #base = 28 + #S_R := by
    rw [Finset.card_union_of_disjoint hdisj, Finset.card_map, Finset.card_map, Finset.card_univ,
      Fintype.card_fin]
  have hnot_u : Sum.inl () ∉ base := by simp [base, embY, embR]
  by_cases hA1 : qm.1.1 * 5 + qm.2.1 < 99
  · have hnbr : sec4Case2Witness.neighborFinset (Sum.inr (Sum.inl qm)) =
        insert (Sum.inl ()) base := by
      ext x
      rcases x with ⟨⟩ | (a | (y | r))
      · rw [SimpleGraph.mem_neighborFinset, SimpleGraph.adj_comm]
        have hua : sec4Case2Witness.Adj (Sum.inl ()) (Sum.inr (Sum.inl qm)) :=
          (sec4Case2_u_adj_A qm).mpr hA1
        simp only [hua, Finset.mem_insert, true_iff]
        left; trivial
      · rw [SimpleGraph.mem_neighborFinset]
        simp only [sec4Case2_A_not_adj, Finset.mem_insert, false_iff, not_or]
        refine ⟨by simp, ?_⟩
        simp only [base, Finset.mem_union, Finset.mem_map, embY, embR, not_or, not_exists,
          not_and]
        refine ⟨fun y _ heq ↦ ?_, fun r _ heq ↦ ?_⟩
        · have : Sum.inr (Sum.inr (Sum.inl y)) = Sum.inr (Sum.inl a) := heq
          simp at this
        · have : Sum.inr (Sum.inr (Sum.inr r)) = Sum.inr (Sum.inl a) := heq
          simp at this
      · rw [SimpleGraph.mem_neighborFinset]
        have hy : sec4Case2Witness.Adj (Sum.inr (Sum.inl qm)) (Sum.inr (Sum.inr (Sum.inl y))) :=
          sec4Case2_A_adj_Y0 qm y
        simp only [hy, Finset.mem_insert, base, Finset.mem_union, Finset.mem_map, embY, embR,
          Finset.mem_univ, true_and, true_iff]
        right; left; exact ⟨y, rfl⟩
      · rw [SimpleGraph.mem_neighborFinset, sec4Case2_A_adj_R]
        simp only [Finset.mem_insert, base, Finset.mem_union, Finset.mem_map, embY, embR, S_R,
          Finset.mem_filter, Finset.mem_univ, true_and, reduceCtorEq, false_or]
        constructor
        · intro hr; right; exact ⟨r, hr, rfl⟩
        · rintro (⟨y, heq⟩ | ⟨r', hr', heq⟩)
          · change Sum.inr (Sum.inr (Sum.inl y)) = Sum.inr (Sum.inr (Sum.inr r)) at heq
            simp at heq
          · obtain rfl : r' = r := Sum.inr.inj (Sum.inr.inj (Sum.inr.inj heq))
            exact hr'
    have hdeg : sec4Case2Witness.degree (Sum.inr (Sum.inl qm)) = 29 + #S_R := by
      rw [← SimpleGraph.card_neighborFinset_eq_degree, hnbr, Finset.card_insert_of_notMem hnot_u,
        hbase_card]
      omega
    refine ⟨fun _ ↦ ?_, fun h ↦ absurd hA1 (by omega)⟩
    rw [hdeg]
    simp only [Finset.mem_insert, Finset.mem_singleton] at hSR ⊢
    rcases hSR with h10 | h11 <;> [left; right] <;> omega
  · have hnbr : sec4Case2Witness.neighborFinset (Sum.inr (Sum.inl qm)) = base := by
      ext x
      rcases x with ⟨⟩ | (a | (y | r))
      · rw [SimpleGraph.mem_neighborFinset, SimpleGraph.adj_comm]
        have hnotu : ¬ sec4Case2Witness.Adj (Sum.inl ()) (Sum.inr (Sum.inl qm)) := by
          rw [sec4Case2_u_adj_A]; exact hA1
        simp only [hnotu, base, Finset.mem_union, Finset.mem_map, embY, embR, false_iff, not_or,
          not_exists, not_and]
        refine ⟨fun y _ heq ↦ ?_, fun r _ heq ↦ ?_⟩
        · change Sum.inr (Sum.inr (Sum.inl y)) = Sum.inl () at heq
          simp at heq
        · change Sum.inr (Sum.inr (Sum.inr r)) = Sum.inl () at heq
          simp at heq
      · rw [SimpleGraph.mem_neighborFinset]
        simp only [sec4Case2_A_not_adj, base, Finset.mem_union, Finset.mem_map, embY, embR,
          false_iff, not_or, not_exists, not_and]
        refine ⟨fun y _ heq ↦ ?_, fun r _ heq ↦ ?_⟩
        · change Sum.inr (Sum.inr (Sum.inl y)) = Sum.inr (Sum.inl a) at heq
          simp at heq
        · change Sum.inr (Sum.inr (Sum.inr r)) = Sum.inr (Sum.inl a) at heq
          simp at heq
      · rw [SimpleGraph.mem_neighborFinset]
        have hy : sec4Case2Witness.Adj (Sum.inr (Sum.inl qm)) (Sum.inr (Sum.inr (Sum.inl y))) :=
          sec4Case2_A_adj_Y0 qm y
        simp only [hy, base, Finset.mem_union, Finset.mem_map, embY, embR, Finset.mem_univ,
          true_and, true_iff]
        left; exact ⟨y, rfl⟩
      · rw [SimpleGraph.mem_neighborFinset, sec4Case2_A_adj_R]
        simp only [base, Finset.mem_union, Finset.mem_map, embY, embR, S_R, Finset.mem_filter,
          Finset.mem_univ, true_and]
        constructor
        · intro hr; right; exact ⟨r, hr, rfl⟩
        · rintro (⟨y, heq⟩ | ⟨r', hr', heq⟩)
          · change Sum.inr (Sum.inr (Sum.inl y)) = Sum.inr (Sum.inr (Sum.inr r)) at heq
            simp at heq
          · obtain rfl : r' = r := Sum.inr.inj (Sum.inr.inj (Sum.inr.inj heq))
            exact hr'
    have hdeg : sec4Case2Witness.degree (Sum.inr (Sum.inl qm)) = 28 + #S_R := by
      rw [← SimpleGraph.card_neighborFinset_eq_degree, hnbr, hbase_card]
    refine ⟨fun h ↦ absurd h hA1, fun _ ↦ ?_⟩
    rw [hdeg]
    simp only [Finset.mem_insert, Finset.mem_singleton] at hSR ⊢
    rcases hSR with h10 | h11 <;> [left; right] <;> omega

private lemma sec4Case2_deg_Y0 (y : Fin 28) :
    sec4Case2Witness.degree (Sum.inr (Sum.inr (Sum.inl y))) = 136 + y.1 := by
  let S_Y : Finset (Fin 28) := Finset.univ.filter fun y₂ ↦
    y ≠ y₂ ∧
      ((23 ≤ y.1 ∧ 23 ≤ y₂.1) ∨ (y.1 < 5 ∧ 28 - y.1 ≤ y₂.1) ∨
        (y₂.1 < 5 ∧ 28 - y₂.1 ≤ y.1) ∨ (5 ≤ y.1 ∧ y.1 < 23 ∧ 23 ≤ y₂.1) ∨
        (5 ≤ y₂.1 ∧ y₂.1 < 23 ∧ 23 ≤ y.1))
  let S_R : Finset (Fin 37) := Finset.univ.filter fun r ↦
    (r.1 + 37 - yOffset y.1 % 37) % 37 < yNeeds y.1
  let embA : Fin 27 × Fin 5 ↪ Sec4Case2V :=
    ⟨fun a ↦ Sum.inr (Sum.inl a), fun _ _ h ↦ Sum.inl.inj (Sum.inr.inj h)⟩
  let embY : Fin 28 ↪ Sec4Case2V :=
    ⟨fun y₂ ↦ Sum.inr (Sum.inr (Sum.inl y₂)),
      fun _ _ h ↦ Sum.inl.inj (Sum.inr.inj (Sum.inr.inj h))⟩
  let embR : Fin 37 ↪ Sec4Case2V :=
    ⟨fun r ↦ Sum.inr (Sum.inr (Sum.inr r)),
      fun _ _ h ↦ Sum.inr.inj (Sum.inr.inj (Sum.inr.inj h))⟩
  have hnbr : sec4Case2Witness.neighborFinset (Sum.inr (Sum.inr (Sum.inl y))) =
      insert (Sum.inl ())
        ((Finset.univ : Finset (Fin 27 × Fin 5)).map embA ∪ S_Y.map embY ∪ S_R.map embR) := by
    ext x
    rcases x with ⟨⟩ | (a | (y₂ | r))
    · rw [SimpleGraph.mem_neighborFinset, SimpleGraph.adj_comm]
      have hu := sec4Case2_u_adj_B (Sum.inl y)
      simp only [hu, Finset.mem_insert, true_iff]
      left; trivial
    · rw [SimpleGraph.mem_neighborFinset, SimpleGraph.adj_comm]
      have ha := sec4Case2_A_adj_Y0 a y
      simp only [ha, Finset.mem_insert, Finset.mem_union, Finset.mem_map, embA, embY, embR,
        Finset.mem_univ, true_and, true_iff]
      right; left; left; exact ⟨a, rfl⟩
    · rw [SimpleGraph.mem_neighborFinset, sec4Case2_Y0_adj_Y0]
      simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_map, embA, embY, embR, S_Y,
        Finset.mem_filter, Finset.mem_univ, true_and, reduceCtorEq, false_or]
      constructor
      · intro hy₂; left; right; exact ⟨y₂, hy₂, rfl⟩
      · rintro ((⟨a, heq⟩ | ⟨y', hy', heq⟩) | ⟨r, _, heq⟩)
        · change Sum.inr (Sum.inl a) = Sum.inr (Sum.inr (Sum.inl y₂)) at heq
          simp at heq
        · obtain rfl : y' = y₂ := Sum.inl.inj (Sum.inr.inj (Sum.inr.inj heq))
          exact hy'
        · change Sum.inr (Sum.inr (Sum.inr r)) = Sum.inr (Sum.inr (Sum.inl y₂)) at heq
          simp at heq
    · rw [SimpleGraph.mem_neighborFinset, sec4Case2_Y0_adj_R]
      simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_map, embA, embY, embR, S_R,
        Finset.mem_filter, Finset.mem_univ, true_and, reduceCtorEq, false_or]
      constructor
      · intro hr; right; exact ⟨r, hr, rfl⟩
      · rintro ((⟨a, heq⟩ | ⟨y', _, heq⟩) | ⟨r', hr', heq⟩)
        · change Sum.inr (Sum.inl a) = Sum.inr (Sum.inr (Sum.inr r)) at heq
          simp at heq
        · change Sum.inr (Sum.inr (Sum.inl y')) = Sum.inr (Sum.inr (Sum.inr r)) at heq
          simp at heq
        · obtain rfl : r' = r := Sum.inr.inj (Sum.inr.inj (Sum.inr.inj heq))
          exact hr'
  have hnot_u : Sum.inl () ∉
      ((Finset.univ : Finset (Fin 27 × Fin 5)).map embA ∪ S_Y.map embY ∪ S_R.map embR) := by
    simp [embA, embY, embR]
  have hdAY : Disjoint ((Finset.univ : Finset (Fin 27 × Fin 5)).map embA) (S_Y.map embY) := by
    rw [Finset.disjoint_left]; rintro x ha hy
    rcases Finset.mem_map.mp ha with ⟨a, _, rfl⟩
    rcases Finset.mem_map.mp hy with ⟨y', _, heq⟩
    have : Sum.inr (Sum.inr (Sum.inl y')) = Sum.inr (Sum.inl a) := heq; simp at this
  have hdAYR : Disjoint ((Finset.univ : Finset (Fin 27 × Fin 5)).map embA ∪ S_Y.map embY)
      (S_R.map embR) := by
    rw [Finset.disjoint_left]; rintro x hxy hr
    rcases Finset.mem_map.mp hr with ⟨r, _, rfl⟩
    rcases Finset.mem_union.mp hxy with ha | hy
    · rcases Finset.mem_map.mp ha with ⟨a, _, heq⟩
      have : Sum.inr (Sum.inl a) = Sum.inr (Sum.inr (Sum.inr r)) := heq; simp at this
    · rcases Finset.mem_map.mp hy with ⟨y', _, heq⟩
      have : Sum.inr (Sum.inr (Sum.inl y')) = Sum.inr (Sum.inr (Sum.inr r)) := heq; simp at this
  rw [← SimpleGraph.card_neighborFinset_eq_degree, hnbr, Finset.card_insert_of_notMem hnot_u,
    Finset.card_union_of_disjoint hdAYR, Finset.card_union_of_disjoint hdAY, Finset.card_map,
    Finset.card_map, Finset.card_map, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
    Fintype.card_fin, card_filter_Y0_adj y, card_filter_R_of_y y]
  have hle := yNeeds_le_val y
  omega

private lemma sec4Case2_deg_R (r : Fin 37) :
    sec4Case2Witness.degree (Sum.inr (Sum.inr (Sum.inr r))) ∈ ({45, 46} : Finset ℕ) := by
  let Q_R : Finset (Fin 27) := Finset.univ.filter fun q ↦
    if r.1 < 27 then (q.1 + 27 - r.1) % 27 < 8
    else (q.1 + 27 - (8 * (r.1 - 27)) % 27) % 27 < 8
  let S_Y : Finset (Fin 28) := Finset.univ.filter fun y ↦
    (r.1 + 37 - yOffset y.1 % 37) % 37 < yNeeds y.1
  have hQR : #Q_R = 8 := card_filter_A_of_r r
  have hSY := card_filter_Y0_of_r r
  let embA : Fin 27 × Fin 5 ↪ Sec4Case2V :=
    ⟨fun a ↦ Sum.inr (Sum.inl a), fun _ _ h ↦ Sum.inl.inj (Sum.inr.inj h)⟩
  let embY : Fin 28 ↪ Sec4Case2V :=
    ⟨fun y ↦ Sum.inr (Sum.inr (Sum.inl y)),
      fun _ _ h ↦ Sum.inl.inj (Sum.inr.inj (Sum.inr.inj h))⟩
  let S_A := Q_R ×ˢ (Finset.univ : Finset (Fin 5))
  have hSA : #S_A = 40 := by
    rw [Finset.card_product, hQR, Finset.card_univ, Fintype.card_fin]
  have hnbr : sec4Case2Witness.neighborFinset (Sum.inr (Sum.inr (Sum.inr r))) =
      insert (Sum.inl ()) (S_A.map embA ∪ S_Y.map embY) := by
    ext x
    rcases x with ⟨⟩ | (⟨q, m⟩ | (y | r₂))
    · rw [SimpleGraph.mem_neighborFinset, SimpleGraph.adj_comm]
      have hu := sec4Case2_u_adj_B (Sum.inr r)
      simp only [hu, Finset.mem_insert, true_iff]
      left; trivial
    · rw [SimpleGraph.mem_neighborFinset, SimpleGraph.adj_comm, sec4Case2_A_adj_R]
      simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_map, embA, embY, S_A, Q_R,
        Finset.mem_product, Finset.mem_filter, Finset.mem_univ, and_true, true_and]
      constructor
      · intro hq; right; left; exact ⟨(q, m), hq, rfl⟩
      · rintro (hc | ⟨⟨q', m'⟩, hq', heq⟩ | ⟨y, _, heq⟩)
        · simp at hc
        · have hqm : (q', m') = (q, m) := embA.injective heq
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj hqm
          exact hq'
        · have : Sum.inr (Sum.inr (Sum.inl y)) = Sum.inr (Sum.inl (q, m)) := heq
          simp at this
    · rw [SimpleGraph.mem_neighborFinset, SimpleGraph.adj_comm, sec4Case2_Y0_adj_R]
      simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_map, embA, embY, S_Y,
        Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro hy; right; right; exact ⟨y, hy, rfl⟩
      · rintro (hc | ⟨a, _, heq⟩ | ⟨y', hy', heq⟩)
        · simp at hc
        · have : Sum.inr (Sum.inl a) = Sum.inr (Sum.inr (Sum.inl y)) := heq
          simp at this
        · obtain rfl : y' = y := embY.injective heq
          exact hy'
    · rw [SimpleGraph.mem_neighborFinset]
      simp only [sec4Case2_R_not_adj, Finset.mem_insert, Finset.mem_union, Finset.mem_map, embA,
        embY, false_iff, not_or, not_exists, not_and]
      refine ⟨by simp, fun a _ heq ↦ ?_, fun y _ heq ↦ ?_⟩
      · have : Sum.inr (Sum.inl a) = Sum.inr (Sum.inr (Sum.inr r₂)) := heq; simp at this
      · have : Sum.inr (Sum.inr (Sum.inl y)) = Sum.inr (Sum.inr (Sum.inr r₂)) := heq; simp at this
  have hnot_u : Sum.inl () ∉ (S_A.map embA ∪ S_Y.map embY) := by simp [embA, embY]
  have hdAY : Disjoint (S_A.map embA) (S_Y.map embY) := by
    rw [Finset.disjoint_left]; rintro x ha hy
    rcases Finset.mem_map.mp ha with ⟨a, _, rfl⟩
    rcases Finset.mem_map.mp hy with ⟨y, _, heq⟩
    have : Sum.inr (Sum.inr (Sum.inl y)) = Sum.inr (Sum.inl a) := heq; simp at this
  have hdeg : sec4Case2Witness.degree (Sum.inr (Sum.inr (Sum.inr r))) = 41 + #S_Y := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree, hnbr, Finset.card_insert_of_notMem hnot_u,
      Finset.card_union_of_disjoint hdAY, Finset.card_map, Finset.card_map, hSA]
    omega
  rw [hdeg]
  simp only [Finset.mem_insert, Finset.mem_singleton] at hSY ⊢
  change #S_Y = 4 ∨ #S_Y = 5 at hSY
  rcases hSY with h4 | h5 <;> [left; right] <;> omega

/-- **Section 4 Case 2 local bound witness (`main.tex` L907–908)**: on the `201`-vertex simple
graph `G = sec4Case2Witness` (`n = 100`, `ℓ = 3`, `u = Sum.inl ()`):
* `|V| = 2n + 1`, `G.degree u = G.maxDegree = 164`, `maxDupDegree G ≤ n`;
* `a = #(betaA G ℓ n u) = 135 ≥ n`, `b = #(betaB G ℓ n u) = 65 ≤ n`;
* `betaC G ℓ n u = ∅`, `betaZ1 G ℓ n u = ∅`, `betaB1 G ℓ n u = betaV1 G ℓ n u`;
* `Y₀ := (betaB1 G ℓ n u).filter (fun v ↦ a + 1 ≤ G.degree v.1)` has `#Y₀ = 28` and pairwise
  distinct `G`-degrees (`Set.InjOn (fun v ↦ G.degree v.1) (Y₀ : Set _)`), and the induced graph
  `G₁ := G.induce (betaV1 G ℓ n u : Set _)` satisfies `#G₁.edgeFinset = 268 ≤ 2 * ℓ * b = 390`;
* yet `#G₁.edgeFinset < #Y₀ * (#Y₀ + 1) / 2` (`268 < 406`) and
  `Real.sqrt (4 * ℓ * b) < (#Y₀ : ℝ)` (`√780 < 28`). -/
theorem sec4Case2Witness_counterexample :
    let G := sec4Case2Witness
    let u : Sec4Case2V := Sum.inl ()
    let n : ℕ := 100
    let ℓ : ℕ := 3
    let a := #(betaA G ℓ n u)
    let b := #(betaB G ℓ n u)
    let G₁ := G.induce (betaV1 G ℓ n u : Set Sec4Case2V)
    let Y₀ := (betaB1 G ℓ n u).filter fun v ↦ a + 1 ≤ G.degree v.1
    Fintype.card Sec4Case2V = 2 * n + 1 ∧
      G.degree u = G.maxDegree ∧ G.maxDegree = 164 ∧
      maxDupDegree G ≤ n ∧
      a = 135 ∧ n ≤ a ∧ b = 65 ∧ b ≤ n ∧
      betaC G ℓ n u = ∅ ∧ betaZ1 G ℓ n u = ∅ ∧
      #Y₀ = 28 ∧
      Set.InjOn (fun v : betaV1 G ℓ n u ↦ G.degree v.1) (Y₀ : Set (betaV1 G ℓ n u)) ∧
      #G₁.edgeFinset = 268 ∧
      #G₁.edgeFinset ≤ 2 * ℓ * b ∧
      #G₁.edgeFinset < #Y₀ * (#Y₀ + 1) / 2 ∧
      Real.sqrt (4 * (ℓ : ℝ) * (b : ℝ)) < (#Y₀ : ℝ) := by
  intro G u n ℓ a b G₁ Y₀
  classical
  have hVcard : Fintype.card Sec4Case2V = 2 * n + 1 := by
    simp [Sec4Case2V, n]
  have hdeg_nonu_le : ∀ v : Sec4Case2V, v ≠ u → G.degree v ≤ 163 := by
    rintro (⟨⟩ | (qm | (y | r))) hv
    · exact absurd rfl hv
    · by_cases h : qm.1.1 * 5 + qm.2.1 < 99
      · have hd : G.degree (Sum.inr (Sum.inl qm)) ∈ ({39, 40} : Finset ℕ) :=
          (sec4Case2_deg_A qm).1 h
        simp only [Finset.mem_insert, Finset.mem_singleton] at hd
        rcases hd with hd | hd <;> omega
      · have hd : G.degree (Sum.inr (Sum.inl qm)) ∈ ({38, 39} : Finset ℕ) :=
          (sec4Case2_deg_A qm).2 (by omega)
        simp only [Finset.mem_insert, Finset.mem_singleton] at hd
        rcases hd with hd | hd <;> omega
    · have hd : G.degree (Sum.inr (Sum.inr (Sum.inl y))) = 136 + y.1 := sec4Case2_deg_Y0 y
      omega
    · have hd : G.degree (Sum.inr (Sum.inr (Sum.inr r))) ∈ ({45, 46} : Finset ℕ) :=
        sec4Case2_deg_R r
      simp only [Finset.mem_insert, Finset.mem_singleton] at hd
      rcases hd with hd | hd <;> omega
  have hmax : G.maxDegree = 164 := by
    refine le_antisymm ?_ ?_
    · have : Nonempty Sec4Case2V := ⟨u⟩
      obtain ⟨w, hw⟩ := G.exists_maximal_degree_vertex
      rw [hw]
      by_cases hwu : w = u
      · rw [hwu]; exact sec4Case2_deg_u.le
      · exact (hdeg_nonu_le w hwu).trans (by decide)
    · calc 164 = G.degree u := sec4Case2_deg_u.symm
        _ ≤ G.maxDegree := G.degree_le_maxDegree u
  have hdu : G.degree u = G.maxDegree := sec4Case2_deg_u.trans hmax.symm
  have hmaxDup : maxDupDegree G ≤ n := by
    have hne : (dupDegrees G).Nonempty := dupDegrees_nonempty (by omega : 1 ≤ n) hVcard
    rw [maxDupDegree_def, dite_eq_left_of_eq_true (eq_true hne)]
    refine Finset.max'_le _ _ _ fun k hk ↦ ?_
    have hk2 := (mem_dupDegrees_iff.mp hk).2
    have h1lt : 1 < (Finset.univ.filter fun v : Sec4Case2V ↦ G.degree v = k).card := by omega
    obtain ⟨v₁, hv₁, v₂, hv₂, hvne⟩ := Finset.one_lt_card.mp h1lt
    have hv1_k := (Finset.mem_filter.mp hv₁).2
    have hv2_k := (Finset.mem_filter.mp hv₂).2
    have hsmall : ∀ w : Sec4Case2V, (∀ y : Fin 28, w ≠ Sum.inr (Sum.inr (Sum.inl y))) →
        w ≠ u → G.degree w ≤ 46 := by
      rintro (⟨⟩ | (qm | (y | r))) hy huw
      · exact absurd rfl huw
      · by_cases h : qm.1.1 * 5 + qm.2.1 < 99
        · have hd : G.degree (Sum.inr (Sum.inl qm)) ∈ ({39, 40} : Finset ℕ) :=
            (sec4Case2_deg_A qm).1 h
          simp only [Finset.mem_insert, Finset.mem_singleton] at hd
          rcases hd with hd | hd <;> omega
        · have hd : G.degree (Sum.inr (Sum.inl qm)) ∈ ({38, 39} : Finset ℕ) :=
            (sec4Case2_deg_A qm).2 (by omega)
          simp only [Finset.mem_insert, Finset.mem_singleton] at hd
          rcases hd with hd | hd <;> omega
      · exact absurd rfl (hy y)
      · have hd : G.degree (Sum.inr (Sum.inr (Sum.inr r))) ∈ ({45, 46} : Finset ℕ) :=
          sec4Case2_deg_R r
        simp only [Finset.mem_insert, Finset.mem_singleton] at hd
        rcases hd with hd | hd <;> omega
    by_cases hv1_u : v₁ = u
    · have := hdeg_nonu_le v₂ (fun h ↦ hvne (hv1_u.trans h.symm))
      have : G.degree v₁ = 164 := hv1_u ▸ sec4Case2_deg_u
      omega
    · by_cases hv2_u : v₂ = u
      · have := hdeg_nonu_le v₁ hv1_u
        have : G.degree v₂ = 164 := hv2_u ▸ sec4Case2_deg_u
        omega
      · by_cases hv1_y : ∃ y₁ : Fin 28, v₁ = Sum.inr (Sum.inr (Sum.inl y₁))
        · rcases hv1_y with ⟨y₁, rfl⟩
          by_cases hv2_y : ∃ y₂ : Fin 28, v₂ = Sum.inr (Sum.inr (Sum.inl y₂))
          · rcases hv2_y with ⟨y₂, rfl⟩
            have hy12 : y₁ ≠ y₂ := fun h ↦ hvne (by rw [h])
            have d1 : G.degree (Sum.inr (Sum.inr (Sum.inl y₁))) = 136 + y₁.1 := sec4Case2_deg_Y0 y₁
            have d2 : G.degree (Sum.inr (Sum.inr (Sum.inl y₂))) = 136 + y₂.1 := sec4Case2_deg_Y0 y₂
            have : y₁.1 ≠ y₂.1 := fun h ↦ hy12 (Fin.ext h)
            omega
          · push Not at hv2_y
            have := hsmall v₂ hv2_y hv2_u
            omega
        · push Not at hv1_y
          have := hsmall v₁ hv1_y hv1_u
          omega
  let embA : Fin 27 × Fin 5 ↪ Sec4Case2V :=
    ⟨fun qm ↦ Sum.inr (Sum.inl qm), fun _ _ h ↦ Sum.inl.inj (Sum.inr.inj h)⟩
  let embB : Fin 28 ⊕ Fin 37 ↪ Sec4Case2V :=
    ⟨fun w ↦ Sum.inr (Sum.inr w), fun _ _ h ↦ Sum.inr.inj (Sum.inr.inj h)⟩
  have hA_eq : betaA G ℓ n u = Finset.univ.map embA := by
    ext v
    rcases v with ⟨⟩ | (qm | (y | r))
    · simp only [Finset.mem_map, embA, reduceCtorEq, and_false, exists_false, iff_false]
      exact u_notMem_betaA G ℓ n u
    · simp only [mem_betaA_iff, mem_betaA1_iff, mem_betaA2_iff, mem_betaS1_iff, mem_betaS2_iff,
        Finset.mem_map, embA, Finset.mem_univ, true_and]
      refine ⟨fun _ ↦ ⟨qm, rfl⟩, fun _ ↦ ?_⟩
      by_cases h : qm.1.1 * 5 + qm.2.1 < 99
      · left
        have hadj : G.Adj u (Sum.inr (Sum.inl qm)) := (sec4Case2_u_adj_A qm).mpr h
        have hd : G.degree (Sum.inr (Sum.inl qm)) ∈ ({39, 40} : Finset ℕ) :=
          (sec4Case2_deg_A qm).1 h
        simp only [Finset.mem_insert, Finset.mem_singleton] at hd
        have hle : G.degree (Sum.inr (Sum.inl qm)) ≤ 2 * n - G.maxDegree + 2 * ℓ := by
          change G.degree (Sum.inr (Sum.inl qm)) ≤ 2 * 100 - G.maxDegree + 2 * 3
          rw [hmax]
          rcases hd with hd | hd <;> omega
        exact ⟨hadj, hle⟩
      · right
        have hne : Sum.inr (Sum.inl qm) ≠ u := by simp [u]
        have hnadj : ¬ G.Adj u (Sum.inr (Sum.inl qm)) := by
          change ¬ sec4Case2Witness.Adj (Sum.inl ()) (Sum.inr (Sum.inl qm))
          rw [sec4Case2_u_adj_A]; exact h
        have hd : G.degree (Sum.inr (Sum.inl qm)) ∈ ({38, 39} : Finset ℕ) :=
          (sec4Case2_deg_A qm).2 (by omega)
        simp only [Finset.mem_insert, Finset.mem_singleton] at hd
        have hle : G.degree (Sum.inr (Sum.inl qm)) ≤ 2 * n - G.maxDegree + 2 * ℓ - 1 := by
          change G.degree (Sum.inr (Sum.inl qm)) ≤ 2 * 100 - G.maxDegree + 2 * 3 - 1
          rw [hmax]
          rcases hd with hd | hd <;> omega
        exact ⟨⟨hne, hnadj⟩, hle⟩
    · simp only [mem_betaA_iff, mem_betaA1_iff, mem_betaA2_iff, mem_betaS1_iff, mem_betaS2_iff,
        Finset.mem_map, embA, Finset.mem_univ, true_and]
      have hd : G.degree (Sum.inr (Sum.inr (Sum.inl y))) = 136 + y.1 := sec4Case2_deg_Y0 y
      have h2 : 2 * n - G.maxDegree + 2 * ℓ = 42 := by dsimp only [n, ℓ]; rw [hmax]
      constructor
      · rintro (⟨_, hle⟩ | ⟨⟨_, hnadj⟩, _⟩)
        · omega
        · exact absurd (sec4Case2_u_adj_B (Sum.inl y)) hnadj
      · rintro ⟨a', heq⟩
        have : Sum.inr (Sum.inl a') = Sum.inr (Sum.inr (Sum.inl y)) := heq
        simp at this
    · simp only [mem_betaA_iff, mem_betaA1_iff, mem_betaA2_iff, mem_betaS1_iff, mem_betaS2_iff,
        Finset.mem_map, embA, Finset.mem_univ, true_and]
      have hd : G.degree (Sum.inr (Sum.inr (Sum.inr r))) ∈ ({45, 46} : Finset ℕ) :=
        sec4Case2_deg_R r
      simp only [Finset.mem_insert, Finset.mem_singleton] at hd
      have h2 : 2 * n - G.maxDegree + 2 * ℓ = 42 := by dsimp only [n, ℓ]; rw [hmax]
      constructor
      · rintro (⟨_, hle⟩ | ⟨⟨_, hnadj⟩, _⟩)
        · rcases hd with hd | hd <;> omega
        · exact absurd (sec4Case2_u_adj_B (Sum.inr r)) hnadj
      · rintro ⟨a', heq⟩
        have : Sum.inr (Sum.inl a') = Sum.inr (Sum.inr (Sum.inr r)) := heq
        simp at this
  have ha_eq : a = 135 := by
    dsimp only [a]; rw [hA_eq, Finset.card_map, Finset.card_univ, Fintype.card_prod,
      Fintype.card_fin, Fintype.card_fin]
  have hV1_eq : betaV1 G ℓ n u = Finset.univ.map embB := by
    ext v
    rcases v with ⟨⟩ | (qm | w)
    · simp only [mem_betaV1_iff, ne_eq, not_true_eq_false, and_false, u, Finset.mem_map, embB,
        false_iff, not_exists, not_and]
      intro w _ heq; simp at heq
    · have hm : Sum.inr (Sum.inl qm) ∈ betaA G ℓ n u := by
        rw [hA_eq]; exact Finset.mem_map.mpr ⟨qm, Finset.mem_univ _, rfl⟩
      simp only [mem_betaV1_iff, hm, not_true_eq_false, false_and, Finset.mem_map, embB,
        false_iff, not_exists, not_and]
      intro w _ heq
      have : Sum.inr (Sum.inr w) = Sum.inr (Sum.inl qm) := heq; simp at this
    · have hm : Sum.inr (Sum.inr w) ∉ betaA G ℓ n u := by
        rw [hA_eq, Finset.mem_map]
        rintro ⟨qm, _, heq⟩
        have : Sum.inr (Sum.inl qm) = Sum.inr (Sum.inr w) := heq; simp at this
      simp only [mem_betaV1_iff, hm, not_false_eq_true, ne_eq, reduceCtorEq, and_self, u,
        Finset.mem_map, embB, true_iff]
      exact ⟨w, Finset.mem_univ _, rfl⟩
  let toV1 : Fin 28 ⊕ Fin 37 → betaV1 G ℓ n u := fun w ↦
    ⟨Sum.inr (Sum.inr w), by rw [hV1_eq]; exact Finset.mem_map.mpr ⟨w, Finset.mem_univ _, rfl⟩⟩
  have htoV1_inj : Function.Injective toV1 := fun w₁ w₂ h ↦
    Sum.inr.inj (Sum.inr.inj (congrArg Subtype.val h))
  have htoV1_surj : Function.Surjective toV1 := by
    rintro ⟨v, hv⟩
    rw [hV1_eq] at hv
    rcases Finset.mem_map.mp hv with ⟨w, _, rfl⟩
    exact ⟨w, rfl⟩
  have hG1_R_nbr : ∀ r : Fin 37,
      G₁.neighborFinset (toV1 (Sum.inr r)) =
        ((Finset.univ : Finset (Fin 28)).filter fun y ↦
          (r.1 + 37 - yOffset y.1 % 37) % 37 < yNeeds y.1).map
          ⟨fun y ↦ toV1 (Sum.inl y), fun _ _ h ↦ Sum.inl.inj (htoV1_inj h)⟩ := by
    intro r
    ext z
    rcases htoV1_surj z with ⟨y | r₂, rfl⟩
    · rw [SimpleGraph.mem_neighborFinset]
      change G.Adj (toV1 (Sum.inr r)).1 (toV1 (Sum.inl y)).1 ↔ _
      dsimp only [toV1]
      rw [SimpleGraph.adj_comm, sec4Case2_Y0_adj_R]
      simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro hy; exact ⟨y, hy, rfl⟩
      · rintro ⟨y', hy', heq⟩
        obtain rfl : y' = y := Sum.inl.inj (htoV1_inj heq)
        exact hy'
    · rw [SimpleGraph.mem_neighborFinset]
      change G.Adj (toV1 (Sum.inr r)).1 (toV1 (Sum.inr r₂)).1 ↔ _
      dsimp only [G, toV1]
      rw [iff_false_left (sec4Case2_R_not_adj r r₂)]
      simp only [Finset.mem_map, not_exists, not_and]
      intro y _ heq
      have : Sum.inl y = Sum.inr r₂ := htoV1_inj heq
      simp at this
  have hG1_R_deg : ∀ r : Fin 37,
      #(G₁.neighborFinset (toV1 (Sum.inr r))) ∈ ({4, 5} : Finset ℕ) := by
    intro r
    rw [hG1_R_nbr r, Finset.card_map]
    exact card_filter_Y0_of_r r
  have hG1_Y_deg : ∀ y : Fin 28, (G₁.degree (toV1 (Sum.inl y))) = y.1 := by
    intro y
    let S_Y : Finset (Fin 28) := Finset.univ.filter fun y₂ ↦
      y ≠ y₂ ∧
        ((23 ≤ y.1 ∧ 23 ≤ y₂.1) ∨ (y.1 < 5 ∧ 28 - y.1 ≤ y₂.1) ∨
          (y₂.1 < 5 ∧ 28 - y₂.1 ≤ y.1) ∨ (5 ≤ y.1 ∧ y.1 < 23 ∧ 23 ≤ y₂.1) ∨
          (5 ≤ y₂.1 ∧ y₂.1 < 23 ∧ 23 ≤ y.1))
    let S_R : Finset (Fin 37) := Finset.univ.filter fun r ↦
      (r.1 + 37 - yOffset y.1 % 37) % 37 < yNeeds y.1
    let embY : Fin 28 ↪ betaV1 G ℓ n u :=
      ⟨fun y₂ ↦ toV1 (Sum.inl y₂), fun _ _ h ↦ Sum.inl.inj (htoV1_inj h)⟩
    let embR : Fin 37 ↪ betaV1 G ℓ n u :=
      ⟨fun r ↦ toV1 (Sum.inr r), fun _ _ h ↦ Sum.inr.inj (htoV1_inj h)⟩
    have hdisj : Disjoint (S_Y.map embY) (S_R.map embR) := by
      rw [Finset.disjoint_left]; rintro x hy hr
      rcases Finset.mem_map.mp hy with ⟨y', _, rfl⟩
      rcases Finset.mem_map.mp hr with ⟨r', _, heq⟩
      have : Sum.inr r' = Sum.inl y' := htoV1_inj heq; simp at this
    have hnbr : G₁.neighborFinset (toV1 (Sum.inl y)) = S_Y.map embY ∪ S_R.map embR := by
      ext z
      rcases htoV1_surj z with ⟨y₂ | r, rfl⟩
      · rw [SimpleGraph.mem_neighborFinset]
        change G.Adj (toV1 (Sum.inl y)).1 (toV1 (Sum.inl y₂)).1 ↔ _
        dsimp only [toV1]
        rw [sec4Case2_Y0_adj_Y0]
        simp only [Finset.mem_union, Finset.mem_map, embY, embR, S_Y,
          Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · intro hy₂; left; exact ⟨y₂, hy₂, rfl⟩
        · rintro (⟨y', hy', heq⟩ | ⟨r', _, heq⟩)
          · obtain rfl : y' = y₂ := Sum.inl.inj (htoV1_inj heq)
            exact hy'
          · have : Sum.inr r' = Sum.inl y₂ := htoV1_inj heq; simp at this
      · rw [SimpleGraph.mem_neighborFinset]
        change G.Adj (toV1 (Sum.inl y)).1 (toV1 (Sum.inr r)).1 ↔ _
        dsimp only [toV1]
        rw [sec4Case2_Y0_adj_R]
        simp only [Finset.mem_union, Finset.mem_map, embY, embR, S_R,
          Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · intro hr; right; exact ⟨r, hr, rfl⟩
        · rintro (⟨y', _, heq⟩ | ⟨r', hr', heq⟩)
          · have : Sum.inl y' = Sum.inr r := htoV1_inj heq; simp at this
          · obtain rfl : r' = r := Sum.inr.inj (htoV1_inj heq)
            exact hr'
    rw [← SimpleGraph.card_neighborFinset_eq_degree, hnbr, Finset.card_union_of_disjoint hdisj,
      Finset.card_map, Finset.card_map, card_filter_Y0_adj y, card_filter_R_of_y y]
    have hle := yNeeds_le_val y
    omega
  have hcore_emp : betaCore1 G ℓ n u = ∅ := by
    rw [betaCore1_def]
    let core := G₁.kCoreVerts (2 * ℓ)
    have hnoR : ∀ r : Fin 37, toV1 (Sum.inr r) ∉ core := fun r hr ↦ by
      have hmin := G₁.le_card_filter_adj_kCoreVerts (2 * ℓ) (toV1 (Sum.inr r)) hr
      change 2 * 3 ≤ #(core.filter (G₁.Adj (toV1 (Sum.inr r)))) at hmin
      have hle_deg : #(core.filter (G₁.Adj (toV1 (Sum.inr r)))) ≤
          #(G₁.neighborFinset (toV1 (Sum.inr r))) :=
        Finset.card_le_card fun z hz ↦ (SimpleGraph.mem_neighborFinset _ _ _).mpr
          (Finset.mem_filter.mp hz).2
      have hdR := hG1_R_deg r
      simp only [Finset.mem_insert, Finset.mem_singleton] at hdR
      rcases hdR with hd4 | hd5 <;> omega
    have hcore_sub_23 : ∀ v ∈ core, ∃ y : Fin 28, 23 ≤ y.1 ∧ v = toV1 (Sum.inl y) := by
      intro v hv
      rcases htoV1_surj v with ⟨y | r, rfl⟩
      · by_cases hy : 23 ≤ y.1
        · exact ⟨y, hy, rfl⟩
        · exfalso
          have hmin := G₁.le_card_filter_adj_kCoreVerts (2 * ℓ) (toV1 (Sum.inl y)) hv
          change 2 * 3 ≤ #(core.filter (G₁.Adj (toV1 (Sum.inl y)))) at hmin
          let emb23 : Fin 28 ↪ betaV1 G ℓ n u :=
            ⟨fun y₂ ↦ toV1 (Sum.inl y₂), fun _ _ h ↦ Sum.inl.inj (htoV1_inj h)⟩
          have hsub : core.filter (G₁.Adj (toV1 (Sum.inl y))) ⊆
              ((Finset.univ.filter fun y₂ : Fin 28 ↦ 23 ≤ y₂.1).filter fun y₂ ↦
                y ≠ y₂ ∧
                  ((23 ≤ y.1 ∧ 23 ≤ y₂.1) ∨ (y.1 < 5 ∧ 28 - y.1 ≤ y₂.1) ∨
                    (y₂.1 < 5 ∧ 28 - y₂.1 ≤ y.1) ∨ (5 ≤ y.1 ∧ y.1 < 23 ∧ 23 ≤ y₂.1) ∨
                    (5 ≤ y₂.1 ∧ y₂.1 < 23 ∧ 23 ≤ y.1))).map emb23 := by
            intro z hz
            rcases Finset.mem_filter.mp hz with ⟨hz_core, hz_adj⟩
            rcases htoV1_surj z with ⟨y₂ | r₂, rfl⟩
            · have hz_adj' : G.Adj (toV1 (Sum.inl y)).1 (toV1 (Sum.inl y₂)).1 :=
                (SimpleGraph.induce_adj (s := (betaV1 G ℓ n u : Set Sec4Case2V))).mp hz_adj
              have hadj' := (sec4Case2_Y0_adj_Y0 y y₂).mp hz_adj'
              have hz_y2 : 23 ≤ y₂.1 := by
                by_contra hy₂
                omega
              exact Finset.mem_map.mpr ⟨y₂, Finset.mem_filter.mpr
                ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz_y2⟩, hadj'⟩, rfl⟩
            · exact absurd hz_core (hnoR r₂)
          have hle := (Finset.card_le_card hsub).trans (Finset.card_map _).le
          have h5 := card_filter_Y0_23_of_lt23 y (by omega)
          omega
      · exact absurd hv (hnoR r)
    refine Finset.eq_empty_iff_forall_notMem.mpr fun v hv ↦ ?_
    rcases hcore_sub_23 v hv with ⟨y, hy, rfl⟩
    have hmin := G₁.le_card_filter_adj_kCoreVerts (2 * ℓ) (toV1 (Sum.inl y)) hv
    change 2 * 3 ≤ #(core.filter (G₁.Adj (toV1 (Sum.inl y)))) at hmin
    let emb23 : Fin 28 ↪ betaV1 G ℓ n u :=
      ⟨fun y₂ ↦ toV1 (Sum.inl y₂), fun _ _ h ↦ Sum.inl.inj (htoV1_inj h)⟩
    have hsub : core.filter (G₁.Adj (toV1 (Sum.inl y))) ⊆
        ((Finset.univ.filter fun y₂ : Fin 28 ↦ 23 ≤ y₂.1).filter fun y₂ ↦
          y ≠ y₂ ∧
            ((23 ≤ y.1 ∧ 23 ≤ y₂.1) ∨ (y.1 < 5 ∧ 28 - y.1 ≤ y₂.1) ∨
              (y₂.1 < 5 ∧ 28 - y₂.1 ≤ y.1) ∨ (5 ≤ y.1 ∧ y.1 < 23 ∧ 23 ≤ y₂.1) ∨
              (5 ≤ y₂.1 ∧ y₂.1 < 23 ∧ 23 ≤ y.1))).map emb23 := by
      intro z hz
      rcases Finset.mem_filter.mp hz with ⟨hz_core, hz_adj⟩
      rcases hcore_sub_23 z hz_core with ⟨y₂, hy₂, rfl⟩
      have hz_adj' : G.Adj (toV1 (Sum.inl y)).1 (toV1 (Sum.inl y₂)).1 :=
        (SimpleGraph.induce_adj (s := (betaV1 G ℓ n u : Set Sec4Case2V))).mp hz_adj
      have hadj' := (sec4Case2_Y0_adj_Y0 y y₂).mp hz_adj'
      exact Finset.mem_map.mpr ⟨y₂, Finset.mem_filter.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy₂⟩, hadj'⟩, rfl⟩
    have hle := (Finset.card_le_card hsub).trans (Finset.card_map _).le
    have h4 := card_filter_Y0_23_of_ge23 y hy
    omega
  have hC_emp : betaC G ℓ n u = ∅ := by
    ext x
    simp [mem_betaC_iff, hcore_emp]
  have hB_eq_V1 : betaB1 G ℓ n u = Finset.univ := by
    ext v
    simp [betaB1_def, hcore_emp]
  have hb_eq : b = 65 := by
    have habc := card_betaA_add_betaB_add_betaC (G := G) (ℓ := ℓ) (n := n) (u := u) hVcard
    have hc0 : #(betaC G ℓ n u) = 0 := by rw [hC_emp, Finset.card_empty]
    change #(betaB G ℓ n u) = 65
    omega
  have hB1_card : #(betaB1 G ℓ n u) = 65 := by
    rw [hB_eq_V1, Finset.card_univ]
    exact (Fintype.card_congr
      (Equiv.ofBijective toV1 ⟨htoV1_inj, htoV1_surj⟩)).symm.trans (by simp)
  have hpow20 : ((65 : ℝ) ^ (18 / 20 : ℝ)) ^ (20 : ℕ) = (65 : ℝ) ^ (18 : ℕ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_natCast (65 : ℝ) 18, ← Real.rpow_mul (by norm_num)]
    norm_num
  have hZ1_emp : betaZ1 G ℓ n u = ∅ := by
    refine Finset.eq_empty_iff_forall_notMem.mpr fun v hv ↦ ?_
    rw [mem_betaZ1_iff] at hv
    have hv2 : (65 : ℝ) ^ (18 / 20 : ℝ) ≤ (G₁.degree v : ℝ) := by
      simpa [hB1_card] using hv.2
    rcases htoV1_surj v with ⟨y | r, rfl⟩
    · have hdeg := hG1_Y_deg y
      have hdeg_le : (G₁.degree (toV1 (Sum.inl y)) : ℝ) ≤ 27 := by
        rw [hdeg]
        exact_mod_cast (by omega : y.1 ≤ 27)
      have hpow : ((G₁.degree (toV1 (Sum.inl y)) : ℝ) ^ (20 : ℕ)) <
          ((65 : ℝ) ^ (18 / 20 : ℝ)) ^ (20 : ℕ) := by
        calc ((G₁.degree (toV1 (Sum.inl y)) : ℝ) ^ (20 : ℕ))
            ≤ (27 : ℝ) ^ (20 : ℕ) := by gcongr
          _ < (65 : ℝ) ^ (18 : ℕ) := by norm_num
          _ = ((65 : ℝ) ^ (18 / 20 : ℝ)) ^ (20 : ℕ) := hpow20.symm
      have hlt_rpow : (G₁.degree (toV1 (Sum.inl y)) : ℝ) < (65 : ℝ) ^ (18 / 20 : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_natCast] at hpow
        exact (Real.rpow_lt_rpow_iff (by positivity) (by positivity)
          (by norm_num : (0 : ℝ) < 20)).mp hpow
      linarith
    · have hdeg : G₁.degree (toV1 (Sum.inr r)) ≤ 5 := by
        rw [← SimpleGraph.card_neighborFinset_eq_degree]
        have hdR := hG1_R_deg r
        simp only [Finset.mem_insert, Finset.mem_singleton] at hdR
        rcases hdR with hd4 | hd5 <;> omega
      have hdeg_le : (G₁.degree (toV1 (Sum.inr r)) : ℝ) ≤ 5 := by exact_mod_cast hdeg
      have hpow : ((G₁.degree (toV1 (Sum.inr r)) : ℝ) ^ (20 : ℕ)) <
          ((65 : ℝ) ^ (18 / 20 : ℝ)) ^ (20 : ℕ) := by
        calc ((G₁.degree (toV1 (Sum.inr r)) : ℝ) ^ (20 : ℕ))
            ≤ (5 : ℝ) ^ (20 : ℕ) := by gcongr
          _ < (65 : ℝ) ^ (18 : ℕ) := by norm_num
          _ = ((65 : ℝ) ^ (18 / 20 : ℝ)) ^ (20 : ℕ) := hpow20.symm
      have hlt_rpow : (G₁.degree (toV1 (Sum.inr r)) : ℝ) < (65 : ℝ) ^ (18 / 20 : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_natCast] at hpow
        exact (Real.rpow_lt_rpow_iff (by positivity) (by positivity)
          (by norm_num : (0 : ℝ) < 20)).mp hpow
      linarith
  let embY0 : Fin 28 ↪ betaV1 G ℓ n u :=
    ⟨fun y ↦ toV1 (Sum.inl y), fun _ _ h ↦ Sum.inl.inj (htoV1_inj h)⟩
  have hY0_eq : Y₀ = Finset.univ.map embY0 := by
    ext v
    rcases htoV1_surj v with ⟨y | r, rfl⟩
    · have hm : toV1 (Sum.inl y) ∈ betaB1 G ℓ n u := by rw [hB_eq_V1]; exact Finset.mem_univ _
      have hd : a + 1 ≤ G.degree (toV1 (Sum.inl y)).1 := by
        dsimp only [toV1]; rw [sec4Case2_deg_Y0]; omega
      simp only [Y₀, Finset.mem_filter, hm, hd, and_self, Finset.mem_map, embY0, Finset.mem_univ,
        true_and, true_iff]
      exact ⟨y, rfl⟩
    · have hd := sec4Case2_deg_R r
      simp only [Finset.mem_insert, Finset.mem_singleton] at hd
      have hle : ¬ (a + 1 ≤ G.degree (toV1 (Sum.inr r)).1) := by
        dsimp only [G, toV1]
        have ha135 : a = 135 := ha_eq
        rcases hd with hd | hd <;> omega
      simp only [Y₀, Finset.mem_filter, hle, and_false, Finset.mem_map, embY0, false_iff,
        not_exists, not_and]
      intro y _ heq
      have : Sum.inl y = Sum.inr r := htoV1_inj heq
      simp at this
  have hY0_card : #Y₀ = 28 := by
    rw [hY0_eq, Finset.card_map, Finset.card_univ, Fintype.card_fin]
  have hY0_inj : Set.InjOn (fun v : betaV1 G ℓ n u ↦ G.degree v.1) (Y₀ : Set (betaV1 G ℓ n u)) := by
    intro v₁ hv₁ v₂ hv₂ heq
    rw [Finset.mem_coe, hY0_eq, Finset.mem_map] at hv₁ hv₂
    rcases hv₁ with ⟨y₁, _, rfl⟩
    rcases hv₂ with ⟨y₂, _, rfl⟩
    change sec4Case2Witness.degree (Sum.inr (Sum.inr (Sum.inl y₁))) =
      sec4Case2Witness.degree (Sum.inr (Sum.inr (Sum.inl y₂))) at heq
    rw [sec4Case2_deg_Y0 y₁, sec4Case2_deg_Y0 y₂] at heq
    have : y₁ = y₂ := Fin.ext (by omega)
    rw [this]
  have hE_eq : #G₁.edgeFinset = 268 := by
    have hsum_deg : ∑ v ∈ (Finset.univ : Finset (betaV1 G ℓ n u)), G₁.degree v =
        2 * #G₁.edgeFinset := G₁.sum_degrees_eq_twice_card_edges
    let embR : Fin 37 ↪ betaV1 G ℓ n u :=
      ⟨fun r ↦ toV1 (Sum.inr r), fun _ _ h ↦ Sum.inr.inj (htoV1_inj h)⟩
    have huniv : (Finset.univ : Finset (betaV1 G ℓ n u)) =
        (Finset.univ : Finset (Fin 28)).map embY0 ∪ (Finset.univ : Finset (Fin 37)).map embR := by
      ext v
      simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_map, embY0, embR, true_and,
        true_iff]
      rcases htoV1_surj v with ⟨y | r, rfl⟩
      · left; exact ⟨y, rfl⟩
      · right; exact ⟨r, rfl⟩
    have hdisj : Disjoint ((Finset.univ : Finset (Fin 28)).map embY0)
        ((Finset.univ : Finset (Fin 37)).map embR) := by
      rw [Finset.disjoint_left]; rintro x hy hr
      rcases Finset.mem_map.mp hy with ⟨y, _, rfl⟩
      rcases Finset.mem_map.mp hr with ⟨r, _, heq⟩
      have : Sum.inr r = Sum.inl y := htoV1_inj heq; simp at this
    have hsumY : ∑ v ∈ (Finset.univ : Finset (Fin 28)).map embY0, G₁.degree v = 378 := by
      rw [Finset.sum_map]
      calc ∑ y : Fin 28, G₁.degree (embY0 y)
          = ∑ y : Fin 28, y.1 := Finset.sum_congr rfl fun y _ ↦ hG1_Y_deg y
        _ = 378 := sum_Y0_vals
    have hsumR : ∑ v ∈ (Finset.univ : Finset (Fin 37)).map embR, G₁.degree v = 158 := by
      rw [Finset.sum_map]
      calc ∑ r : Fin 37, G₁.degree (embR r)
          = ∑ r : Fin 37, #(G₁.neighborFinset (toV1 (Sum.inr r))) := by
              refine Finset.sum_congr rfl fun r _ ↦
                (SimpleGraph.card_neighborFinset_eq_degree _ _).symm
        _ = ∑ r : Fin 37, ((Finset.univ : Finset (Fin 28)).filter fun y ↦
              (r.1 + 37 - yOffset y.1 % 37) % 37 < yNeeds y.1).card := by
              refine Finset.sum_congr rfl fun r _ ↦ ?_
              rw [hG1_R_nbr r, Finset.card_map]
        _ = 158 := sum_Y0_deg_of_r
    rw [huniv, Finset.sum_union hdisj, hsumY, hsumR] at hsum_deg
    omega
  refine ⟨hVcard, hdu, hmax, hmaxDup, ha_eq, by omega, hb_eq, by omega, hC_emp, hZ1_emp,
    hY0_card, hY0_inj, hE_eq, ?_, ?_, ?_⟩
  · omega
  · rw [hE_eq, hY0_card]; decide
  · rw [show b = 65 from hb_eq, show (#Y₀ : ℝ) = 28 by rw [hY0_card]; norm_num]
    rw [Real.sqrt_lt' (by positivity)]
    norm_num [ℓ]

end Sec4Case2Witness

end Papers.arxiv_2605_03825
