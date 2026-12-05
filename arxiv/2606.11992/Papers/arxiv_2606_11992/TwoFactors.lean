module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yiting Wang, "On the hitting time of
   Hamiltonicity in bipartite Dirac graphs", arXiv:2606.11992v1, https://arxiv.org/abs/2606.11992.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_11992.Defs

import Mathlib.Combinatorics.Hall.Basic
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

/-!
# Bipartite 2-Factors and the Moon–Moser Theorem

This module formalizes Section 2.5 (Proposition 2.10) and Theorem 1.1 of arXiv:2606.11992v1
(*On the hitting time of Hamiltonicity
in bipartite Dirac graphs*, Yiting Wang):

1. **Bipartite 2-factor criterion** (Proposition 2.10): A balanced
   bipartite graph `G` on `A ∪ B` contains a spanning 2-factor `H ≤ G` if and only if every
   `S ⊆ A` satisfies `|Γ^{≥ 2}(S)| + (1/2)|Γ^{=1}(S)| ≥ |S|`, equivalently if and only if every
   `T ⊆ B` satisfies `|Γ^{≥ 2}(T)| + (1/2)|Γ^{=1}(T)| ≥ |T|`. Also records the unbalanced
   counterexample `K_{2,3}` (`contain_twoFactor_unbalanced_counterexample`).
2. **Moon–Moser theorem and sharpness** (Theorem 1.1): Every balanced
   bipartite graph on `2n` vertices (`n ≥ 2`) with minimum degree `δ(G) ≥ (n + 1)/2` is
   Hamiltonian, and the threshold is best possible as witnessed by two disjoint copies of
   `K_{m, m}` on `4m` vertices (`δ = m = n/2`).

## Main declarations

* `Papers.«arxiv-2606.11992».exists_twoFactor_iff_hall_left`,
  `Papers.«arxiv-2606.11992».exists_twoFactor_iff_hall_left_real`,
  `Papers.«arxiv-2606.11992».exists_twoFactor_iff_hall_right`,
  `Papers.«arxiv-2606.11992».exists_twoFactor_iff_hall_right_real`: necessary and sufficient
  Hall-type conditions for a spanning 2-factor in a balanced bipartite graph.
* `Papers.«arxiv-2606.11992».contain_twoFactor_unbalanced_counterexample`: counterexample on
  `K_{2,3}` showing balancedness (`#A = #B`) is necessary in Proposition 2.10.
* `Papers.«arxiv-2606.11992».moon_moser_isHamiltonian`,
  `Papers.«arxiv-2606.11992».moon_moser_isHamiltonian_real`: Moon–Moser bipartite Dirac theorem.
* `Papers.«arxiv-2606.11992».moon_moser_sharpness`: sharpness example `2 K_{m, m}` on `4m` vertices.

## Source correspondence

* `arxiv__1_.tex`: Theorem 1.1 (lines 201–204) and
  Proposition 2.10 (lines 362–369).

## Formalization notes

* In Proposition 2.10 (lines 362–369), the source states only
  "Let `G` be a bipartite graph on `A ∪ B`" without `#A = #B`. Without balancedness, both
  equivalences fail on `K_{2,3}` (`contain_twoFactor_unbalanced_counterexample`), where the
  `A`-side inequality holds for all `S ⊆ A` yet no spanning 2-factor exists and `T = B` fails
  the `B`-side inequality; the repaired criterion explicitly assumes `IsBalancedBipartite G A B n`.
-/

@[expose] public section

namespace Papers.arxiv_2606_11992

open Finset SimpleGraph

section BipartiteHelpers

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Symmetry of `IsBalancedBipartite` in the two color classes. -/
theorem IsBalancedBipartite.symm {G : SimpleGraph V} {A B : Finset V} {n : ℕ}
    (h : IsBalancedBipartite G A B n) : IsBalancedBipartite G B A n :=
  ⟨h.1.symm, Finset.union_comm A B ▸ h.2.1, h.2.2.2, h.2.2.1⟩

/-- No edge of `G` has both endpoints in `A`. -/
theorem IsBalancedBipartite.not_adj_left {G : SimpleGraph V} {A B : Finset V} {n : ℕ}
    (h : IsBalancedBipartite G A B n) {u v : V} (hu : u ∈ A) (hv : v ∈ A) : ¬ G.Adj u v := by
  intro hadj
  rcases h.1.mem_of_adj hadj with ⟨_, hvB⟩ | ⟨huB, _⟩
  · exact Set.disjoint_left.mp h.1.disjoint (Finset.mem_coe.mpr hv) hvB
  · exact Set.disjoint_left.mp h.1.disjoint (Finset.mem_coe.mpr hu) huB

/-- No edge of `G` has both endpoints in `B`. -/
theorem IsBalancedBipartite.not_adj_right {G : SimpleGraph V} {A B : Finset V} {n : ℕ}
    (h : IsBalancedBipartite G A B n) {u v : V} (hu : u ∈ B) (hv : v ∈ B) : ¬ G.Adj u v :=
  h.symm.not_adj_left hu hv

/-- Any neighbor of `u ∈ A` lies in `B`. -/
theorem IsBalancedBipartite.mem_right_of_adj_left {G : SimpleGraph V} {A B : Finset V} {n : ℕ}
    (h : IsBalancedBipartite G A B n) {u v : V} (hu : u ∈ A) (hadj : G.Adj u v) : v ∈ B := by
  have hv_univ : v ∈ A ∪ B := h.2.1 ▸ Finset.mem_univ v
  rcases Finset.mem_union.mp hv_univ with hvA | hvB
  · exact (h.not_adj_left hu hvA hadj).elim
  · exact hvB

/-- Any neighbor of `v ∈ B` lies in `A`. -/
theorem IsBalancedBipartite.mem_left_of_adj_right {G : SimpleGraph V} {A B : Finset V} {n : ℕ}
    (h : IsBalancedBipartite G A B n) {u v : V} (hv : v ∈ B) (hadj : G.Adj u v) : u ∈ A :=
  h.symm.mem_right_of_adj_left hv hadj.symm

omit [Fintype V] [DecidableEq V] in
/-- Decomposition of `∑ b ∈ B, min 2 #(S.filter (G.Adj · b))` into `multiNeighborsTo` and
`singleNeighborsTo`. -/
lemma sum_min_two_adj_eq {G : SimpleGraph V} (B S : Finset V) :
    ((by classical exact ∑ b ∈ B, min 2 #(S.filter fun a ↦ G.Adj a b)) : ℕ) =
      2 * #(multiNeighborsTo G B S) + #(singleNeighborsTo G B S) := by
  classical
  have h1 : ∀ b ∈ B, min 2 #(S.filter fun a ↦ G.Adj a b) =
      (if 2 ≤ #(S.filter fun a ↦ G.Adj a b) then 2 else 0) +
      (if #(S.filter fun a ↦ G.Adj a b) = 1 then 1 else 0) := by
    intro b _
    by_cases h2 : 2 ≤ #(S.filter fun a ↦ G.Adj a b)
    · have hne1 : #(S.filter fun a ↦ G.Adj a b) ≠ 1 := by omega
      simp [h2, hne1]
    · by_cases h1eq : #(S.filter fun a ↦ G.Adj a b) = 1
      · simp [h1eq]
      · have h0 : #(S.filter fun a ↦ G.Adj a b) = 0 := by omega
        simp [h0]
  rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib]
  have hm : ∑ b ∈ B, (if 2 ≤ #(S.filter fun a ↦ G.Adj a b) then 2 else 0) =
      2 * #(multiNeighborsTo G B S) := by
    rw [← Finset.sum_filter]
    have heq : B.filter (fun b ↦ 2 ≤ #(S.filter fun a ↦ G.Adj a b)) =
        multiNeighborsTo G B S := by
      ext b; simp [mem_multiNeighborsTo_iff]
    rw [heq, Finset.sum_const, smul_eq_mul, mul_comm]
  have hs : ∑ b ∈ B, (if #(S.filter fun a ↦ G.Adj a b) = 1 then 1 else 0) =
      #(singleNeighborsTo G B S) := by
    rw [← Finset.sum_filter]
    have heq : B.filter (fun b ↦ #(S.filter fun a ↦ G.Adj a b) = 1) =
        singleNeighborsTo G B S := by
      ext b; simp [mem_singleNeighborsTo_iff]
    rw [heq, Finset.sum_const, smul_eq_mul, mul_one]
  rw [hm, hs]

end BipartiteHelpers

/-! ### 1. Proposition 2.10: Necessary and Sufficient Condition for a Bipartite 2-Factor -/

section TwoFactorCriterion

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **Proposition 2.10 (`prop:contain-2-factor`, integer form, left side)**: A balanced bipartite
graph `G` on `A ∪ B` contains a spanning 2-factor `H ≤ G` if and only if
`2 |S| ≤ 2 |Γ^{≥ 2}(S)| + |Γ^{=1}(S)|` for all `S ⊆ A`. -/
theorem exists_twoFactor_iff_hall_left {G : SimpleGraph V} {A B : Finset V} {n : ℕ}
    (hbal : IsBalancedBipartite G A B n) :
    (∃ H ≤ G, IsTwoFactor H) ↔
      ∀ S ⊆ A, 2 * #S ≤ 2 * #(multiNeighborsTo G B S) + #(singleNeighborsTo G B S) := by
  classical
  constructor
  · rintro ⟨H, hHG, hH2⟩ S hSA
    have hdeg_sum : ∑ a ∈ S, #(H.neighborFinset a) = 2 * #S := by
      have hconst : ∀ a ∈ S, #(H.neighborFinset a) = 2 := fun a _ ↦ by
        rw [card_neighborFinset_eq_degree]
        exact hH2 a
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul, mul_comm]
    have hdbl : ∑ a ∈ S, #(H.neighborFinset a) =
        ∑ b ∈ B, #(S.filter fun a ↦ H.Adj a b) := by
      have hfib : ∀ a ∈ S, #(H.neighborFinset a) =
          #(B.filter fun b ↦ H.Adj a b) := by
        intro a ha
        congr 1
        ext b
        simp only [SimpleGraph.mem_neighborFinset, Finset.mem_filter]
        exact ⟨fun hadj ↦ ⟨hbal.mem_right_of_adj_left (hSA ha) (hHG hadj), hadj⟩, fun h ↦ h.2⟩
      rw [Finset.sum_congr rfl hfib]
      simp_rw [Finset.card_filter]
      rw [Finset.sum_comm]
    have hle_b : ∀ b ∈ B, #(S.filter fun a ↦ H.Adj a b) ≤
        min 2 #(S.filter fun a ↦ G.Adj a b) := by
      intro b _
      refine le_min ?_ ?_
      · calc
          #(S.filter fun a ↦ H.Adj a b) ≤ #(H.neighborFinset b) := by
            refine Finset.card_le_card fun a ha ↦ ?_
            rw [SimpleGraph.mem_neighborFinset]
            exact (Finset.mem_filter.mp ha).2.symm
          _ = 2 := by rw [card_neighborFinset_eq_degree]; exact hH2 b
      · refine Finset.card_le_card fun a ha ↦ ?_
        rcases Finset.mem_filter.mp ha with ⟨haS, hadj⟩
        exact Finset.mem_filter.mpr ⟨haS, hHG hadj⟩
    calc
      2 * #S = ∑ b ∈ B, #(S.filter fun a ↦ H.Adj a b) := hdeg_sum.symm.trans hdbl
      _ ≤ ∑ b ∈ B, min 2 #(S.filter fun a ↦ G.Adj a b) := Finset.sum_le_sum hle_b
      _ = 2 * #(multiNeighborsTo G B S) + #(singleNeighborsTo G B S) := sum_min_two_adj_eq B S
  · intro hhall
    let A' := {a : V // a ∈ A}
    let B' := {b : V // b ∈ B}
    let E := {p : A' × B' // G.Adj p.1.1 p.2.1}
    let ι := (A' × Fin 2) ⊕ E
    let α := (B' × Fin 2) ⊕ E
    let t : ι → Finset α := fun x ↦ match x with
      | Sum.inl (a, _) => Finset.univ.filter fun y ↦ ∃ e : E, y = Sum.inr e ∧ e.1.1 = a
      | Sum.inr e => insert (Sum.inr e) ({Sum.inl (e.1.2, 0), Sum.inl (e.1.2, 1)} : Finset α)
    have hhall_t : ∀ U : Finset ι, #U ≤ #(U.biUnion t) := by
      intro U
      let UA : Finset (A' × Fin 2) := Finset.univ.filter fun x ↦ Sum.inl x ∈ U
      let UE : Finset E := Finset.univ.filter fun e ↦ Sum.inr e ∈ U
      have hU_card : #U = #UA + #UE := by
        have hbij : #U = #(UA.disjSum UE) := by
          refine Finset.card_bij (fun x _ ↦ x) (fun x hx ↦ ?_) (fun _ _ _ _ h ↦ h) (fun x hx ↦ ?_)
          · rcases x with a | e
            · exact Finset.inl_mem_disjSum.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩)
            · exact Finset.inr_mem_disjSum.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩)
          · rcases x with a | e
            · exact ⟨Sum.inl a, (Finset.mem_filter.mp (Finset.inl_mem_disjSum.mp hx)).2, rfl⟩
            · exact ⟨Sum.inr e, (Finset.mem_filter.mp (Finset.inr_mem_disjSum.mp hx)).2, rfl⟩
        rw [hbij, Finset.card_disjSum]
      let S : Finset V := UA.image fun x ↦ x.1.1
      have hSA : S ⊆ A := fun v hv ↦ by
        rcases Finset.mem_image.mp hv with ⟨x, _, rfl⟩
        exact x.1.2
      have hUA_le : #UA ≤ 2 * #S := by
        let S' : Finset A' := Finset.univ.filter fun a ↦ a.1 ∈ S
        have hS'_card : #S' = #S := by
          refine Finset.card_bij (fun a _ ↦ a.1)
            (fun a ha ↦ (Finset.mem_filter.mp ha).2)
            (fun a₁ _ a₂ _ h ↦ Subtype.ext h)
            (fun v hv ↦ ⟨⟨v, hSA hv⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩, rfl⟩)
        have hsub : UA ⊆ S' ×ˢ (Finset.univ : Finset (Fin 2)) := by
          intro x hx
          refine Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
            Finset.mem_univ _⟩
          exact Finset.mem_image.mpr ⟨x, hx, rfl⟩
        calc
          #UA ≤ #(S' ×ˢ (Finset.univ : Finset (Fin 2))) := Finset.card_le_card hsub
          _ = #S' * 2 := by simp
          _ = 2 * #S := by rw [hS'_card, mul_comm]
      let BE : Finset B' := UE.image fun e ↦ e.1.2
      let ES : Finset E := Finset.univ.filter fun e ↦ e.1.1.1 ∈ S
      let rightE : Finset α := (UE ∪ ES).image Sum.inr
      let rightB : Finset α := (BE ×ˢ (Finset.univ : Finset (Fin 2))).image Sum.inl
      have hsub_bi : rightE ∪ rightB ⊆ U.biUnion t := by
        intro y hy
        rcases Finset.mem_union.mp hy with hyE | hyB
        · rcases Finset.mem_image.mp hyE with ⟨e, he, rfl⟩
          rcases Finset.mem_union.mp he with heUE | heES
          · refine Finset.mem_biUnion.mpr ⟨Sum.inr e, (Finset.mem_filter.mp heUE).2, ?_⟩
            simp [t]
          · have haS : e.1.1.1 ∈ S := (Finset.mem_filter.mp heES).2
            rcases Finset.mem_image.mp haS with ⟨x, hxUA, hxa⟩
            have hx_eq : x.1 = e.1.1 := Subtype.ext hxa
            refine Finset.mem_biUnion.mpr ⟨Sum.inl x, (Finset.mem_filter.mp hxUA).2, ?_⟩
            simp only [t, Finset.mem_filter, Finset.mem_univ, true_and]
            exact ⟨e, rfl, hx_eq.symm⟩
        · rcases Finset.mem_image.mp hyB with ⟨⟨b, j⟩, hbj, rfl⟩
          have hbBE : b ∈ BE := (Finset.mem_product.mp hbj).1
          rcases Finset.mem_image.mp hbBE with ⟨e, heUE, rfl⟩
          refine Finset.mem_biUnion.mpr ⟨Sum.inr e, (Finset.mem_filter.mp heUE).2, ?_⟩
          fin_cases j <;> simp [t]
      have hdisj_rb : Disjoint rightE rightB := by
        rw [Finset.disjoint_left]
        intro y hyE hyB
        rcases Finset.mem_image.mp hyE with ⟨e, _, rfl⟩
        rcases Finset.mem_image.mp hyB with ⟨p, _, hp⟩
        cases hp
      have hrightE_card : #rightE = #UE + #(ES \ UE) := by
        rw [Finset.card_image_of_injective _ Sum.inr_injective,
          ← Finset.card_union_of_disjoint Finset.disjoint_sdiff, Finset.union_sdiff_self_eq_union,
          Finset.union_comm]
      have hrightB_card : #rightB = 2 * #BE := by
        rw [Finset.card_image_of_injective _ Sum.inl_injective, Finset.card_product]
        simp [mul_comm]
      have hfib_diff : ∑ b ∈ Finset.univ \ BE, #(S.filter fun a ↦ G.Adj a b.1) ≤ #(ES \ UE) := by
        have hsum_eq : ∑ b ∈ Finset.univ \ BE, #(S.filter fun a ↦ G.Adj a b.1) =
            #((ES \ UE).filter fun e ↦ e.1.2 ∈ Finset.univ \ BE) := by
          rw [Finset.card_eq_sum_ones, Finset.sum_filter]
          have hfib_b : ∀ b ∈ Finset.univ \ BE, #(S.filter fun a ↦ G.Adj a b.1) =
              ∑ e ∈ ES \ UE, if e.1.2 = b then 1 else 0 := by
            intro b hb
            have hb_not : b ∉ BE := (Finset.mem_sdiff.mp hb).2
            rw [← Finset.sum_filter, ← Finset.card_eq_sum_ones]
            refine Finset.card_bij
              (fun (a : V) ha ↦
                have ha' : a ∈ S ∧ G.Adj a b.1 := Finset.mem_filter.mp ha
                (⟨(⟨a, hSA ha'.1⟩, b), ha'.2⟩ : E))
              (fun a ha ↦ ?_)
              (fun a₁ _ a₂ _ h ↦ congrArg (fun e : E ↦ e.1.1.1) h)
              (fun e he ↦ ?_)
            · rcases Finset.mem_filter.mp ha with ⟨haS, hadj⟩
              refine Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr
                ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, haS⟩, fun heUE ↦ hb_not ?_⟩, rfl⟩
              exact Finset.mem_image.mpr ⟨_, heUE, rfl⟩
            · rcases Finset.mem_filter.mp he with ⟨heDiff, hbe⟩
              have heES := (Finset.mem_sdiff.mp heDiff).1
              refine ⟨e.1.1.1, Finset.mem_filter.mpr
                ⟨(Finset.mem_filter.mp heES).2, hbe ▸ e.2⟩, ?_⟩
              ext <;> simp [hbe]
          rw [Finset.sum_congr rfl hfib_b, Finset.sum_comm]
          refine Finset.sum_congr rfl fun e _ ↦ ?_
          by_cases hbe : e.1.2 ∈ Finset.univ \ BE
          · simp [hbe]
          · simp [hbe]
        rw [hsum_eq]
        exact Finset.card_filter_le _ _
      have hsum_B' : 2 * #S ≤ 2 * #BE + #(ES \ UE) := by
        have hB'_eq : ∑ b : B', min 2 #(S.filter fun a ↦ G.Adj a b.1) =
            ∑ b ∈ B, min 2 #(S.filter fun a ↦ G.Adj a b) := by
          refine Finset.sum_bij (fun (b : B') _ ↦ b.1) (fun (b : B') _ ↦ b.2)
            (fun b₁ _ b₂ _ h ↦ Subtype.ext h)
            (fun v hv ↦ ⟨⟨v, hv⟩, Finset.mem_univ _, rfl⟩) (fun _ _ ↦ rfl)
        have hsplit : ∑ b : B', min 2 #(S.filter fun a ↦ G.Adj a b.1) ≤
            2 * #BE + ∑ b ∈ Finset.univ \ BE, #(S.filter fun a ↦ G.Adj a b.1) := by
          rw [← Finset.sum_sdiff (Finset.subset_univ BE)]
          have h1 : ∑ b ∈ Finset.univ \ BE, min 2 #(S.filter fun a ↦ G.Adj a b.1) ≤
              ∑ b ∈ Finset.univ \ BE, #(S.filter fun a ↦ G.Adj a b.1) :=
            Finset.sum_le_sum fun _ _ ↦ min_le_right _ _
          have h2 : ∑ b ∈ BE, min 2 #(S.filter fun a ↦ G.Adj a b.1) ≤ 2 * #BE := by
            calc
              ∑ b ∈ BE, min 2 #(S.filter fun a ↦ G.Adj a b.1) ≤ ∑ _b ∈ BE, 2 :=
                Finset.sum_le_sum fun _ _ ↦ min_le_left _ _
              _ = 2 * #BE := by simp [mul_comm]
          omega
        calc
          2 * #S ≤ 2 * #(multiNeighborsTo G B S) + #(singleNeighborsTo G B S) := hhall S hSA
          _ = ∑ b ∈ B, min 2 #(S.filter fun a ↦ G.Adj a b) := (sum_min_two_adj_eq B S).symm
          _ = ∑ b : B', min 2 #(S.filter fun a ↦ G.Adj a b.1) := hB'_eq.symm
          _ ≤ 2 * #BE + ∑ b ∈ Finset.univ \ BE, #(S.filter fun a ↦ G.Adj a b.1) := hsplit
          _ ≤ 2 * #BE + #(ES \ UE) := by omega
      calc
        #U = #UA + #UE := hU_card
        _ ≤ 2 * #S + #UE := by omega
        _ ≤ #rightE + #rightB := by omega
        _ = #(rightE ∪ rightB) := (Finset.card_union_of_disjoint hdisj_rb).symm
        _ ≤ #(U.biUnion t) := Finset.card_le_card hsub_bi
    obtain ⟨f, hf_inj, hf_mem⟩ :=
      (Finset.all_card_le_biUnion_card_iff_exists_injective t).mp hhall_t
    have hcard_eq : Fintype.card ι = Fintype.card α := by
      simp only [ι, α, A', B', Fintype.card_sum, Fintype.card_prod, Fintype.card_coe,
        Fintype.card_fin, hbal.2.2.1, hbal.2.2.2]
    have hf_bij : Function.Bijective f :=
      (Fintype.bijective_iff_injective_and_card f).mpr ⟨hf_inj, hcard_eq⟩
    let chosen : Finset E :=
      Finset.univ.filter fun e ↦ ∃ i : Fin 2, f (Sum.inl (e.1.1, i)) = Sum.inr e
    let H : SimpleGraph V := SimpleGraph.fromEdgeSet {s(e.1.1.1, e.1.2.1) | e ∈ chosen}
    refine ⟨H, ?_, ?_⟩
    · intro u v hadj
      rw [fromEdgeSet_adj] at hadj
      rcases hadj.1 with ⟨e, _, he_eq⟩
      rcases Sym2.eq_iff.mp he_eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact e.2
      · exact e.2.symm
    · intro v
      rw [deg_eq_degree, ← card_neighborFinset_eq_degree]
      have huniv2 : #(Finset.univ : Finset (Fin 2)) = 2 := by simp
      have hnbr_eq : ∀ {inst : Fintype (H.neighborSet v)},
          #(@SimpleGraph.neighborFinset V H v inst) =
            #(Finset.univ.filter fun w ↦ H.Adj v w) := by
        intro inst; congr 1; ext w; simp [SimpleGraph.mem_neighborFinset]
      rw [hnbr_eq, ← huniv2]
      have hv_univ : v ∈ A ∪ B := hbal.2.1 ▸ Finset.mem_univ v
      rcases Finset.mem_union.mp hv_univ with hvA | hvB
      · let a : A' := ⟨v, hvA⟩
        obtain ⟨toFin2, htoFin2_spec⟩ : ∃ toFin2 : V → Fin 2, ∀ w : V, H.Adj v w →
            ∃ (hb : w ∈ B) (hadj : G.Adj v w),
              f (Sum.inl (a, toFin2 w)) = Sum.inr ⟨(a, ⟨w, hb⟩), hadj⟩ := by
          refine ⟨fun w ↦
            if hw : ∃ (hb : w ∈ B) (hadj : G.Adj v w), (⟨(a, ⟨w, hb⟩), hadj⟩ : E) ∈ chosen then
              Classical.choose (Finset.mem_filter.mp hw.choose_spec.choose_spec).2
            else 0, ?_⟩
          intro w hw_adj
          rw [fromEdgeSet_adj] at hw_adj
          rcases hw_adj.1 with ⟨e, hec, he_eq⟩
          have he_a : e.1.1 = a := by
            rcases Sym2.eq_iff.mp he_eq with ⟨h1, _⟩ | ⟨_, h2⟩
            · exact Subtype.ext h1
            · have hvB : v ∈ B := by rw [← h2]; exact e.1.2.2
              exact absurd (Finset.mem_coe.mpr hvB)
                (Set.disjoint_left.mp hbal.1.disjoint (Finset.mem_coe.mpr hvA))
          have he_w : e.1.2.1 = w := by
            rcases Sym2.eq_iff.mp he_eq with ⟨_, h2⟩ | ⟨_, h2⟩
            · exact h2
            · have hvB : v ∈ B := by rw [← h2]; exact e.1.2.2
              exact absurd (Finset.mem_coe.mpr hvB)
                (Set.disjoint_left.mp hbal.1.disjoint (Finset.mem_coe.mpr hvA))
          have hb : w ∈ B := he_w ▸ e.1.2.2
          have hadjG : G.Adj v w := by
            have := e.2
            have hv_eq : e.1.1.1 = v := congrArg Subtype.val he_a
            rwa [hv_eq, he_w] at this
          have he_eq' : e = ⟨(a, ⟨w, hb⟩), hadjG⟩ := by
            ext <;> simp [he_a, he_w]
          have hmem_ch : (⟨(a, ⟨w, hb⟩), hadjG⟩ : E) ∈ chosen := he_eq' ▸ hec
          have hex : ∃ (hb' : w ∈ B) (hadj' : G.Adj v w),
              (⟨(a, ⟨w, hb'⟩), hadj'⟩ : E) ∈ chosen := ⟨hb, hadjG, hmem_ch⟩
          have hto_eq : (if hw : ∃ (hb : w ∈ B) (hadj : G.Adj v w),
                (⟨(a, ⟨w, hb⟩), hadj⟩ : E) ∈ chosen then
              Classical.choose (Finset.mem_filter.mp hw.choose_spec.choose_spec).2
            else 0) =
              Classical.choose (Finset.mem_filter.mp hex.choose_spec.choose_spec).2 :=
            dite_eq_left hex
          refine ⟨hex.choose, hex.choose_spec.choose, ?_⟩
          dsimp only
          rw [hto_eq]
          exact Classical.choose_spec (Finset.mem_filter.mp hex.choose_spec.choose_spec).2
        refine Finset.card_bij (fun w _ ↦ toFin2 w) (fun _ _ ↦ Finset.mem_univ _) ?_ ?_
        · intro w₁ hw₁ w₂ hw₂ hch
          obtain ⟨hb₁, hadj₁, hf₁⟩ := htoFin2_spec w₁ (Finset.mem_filter.mp hw₁).2
          obtain ⟨hb₂, hadj₂, hf₂⟩ := htoFin2_spec w₂ (Finset.mem_filter.mp hw₂).2
          rw [hch] at hf₁
          have heq_inr := hf₁.symm.trans hf₂
          injection heq_inr with heq_e
          exact congrArg (fun e : E ↦ e.1.2.1) heq_e
        · intro i _
          have hmem_i := hf_mem (Sum.inl (a, i))
          simp only [t, Finset.mem_filter, Finset.mem_univ, true_and] at hmem_i
          rcases hmem_i with ⟨e, hfe, hea⟩
          have he_chosen : e ∈ chosen := Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, ⟨i, hea ▸ hfe⟩⟩
          have hw_adj : H.Adj v e.1.2.1 := by
            rw [fromEdgeSet_adj]
            refine ⟨⟨e, he_chosen, ?_⟩, ?_⟩
            · simp [a, hea]
            · intro hvv
              exact Set.disjoint_left.mp hbal.1.disjoint (Finset.mem_coe.mpr hvA)
                (Finset.mem_coe.mpr (hvv ▸ e.1.2.2))
          refine ⟨e.1.2.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw_adj⟩, ?_⟩
          obtain ⟨hb, hadjG, hf_to⟩ := htoFin2_spec e.1.2.1 hw_adj
          have he_eq' : (⟨(a, ⟨e.1.2.1, hb⟩), hadjG⟩ : E) = e := by
            ext <;> simp [a, hea]
          rw [he_eq', ← hfe] at hf_to
          have hinj_in := hf_inj hf_to
          injection hinj_in with hp
          exact (Prod.mk.inj hp).2
      · let b : B' := ⟨v, hvB⟩
        refine Finset.card_bij
          (fun w hw ↦ by
            have hw_adj : H.Adj v w := (Finset.mem_filter.mp hw).2
            rw [fromEdgeSet_adj] at hw_adj
            let e := Classical.choose hw_adj.1
            exact if f (Sum.inr e) = Sum.inl (e.1.2, 0) then 0 else 1)
          (fun _ _ ↦ Finset.mem_univ _) ?_ ?_
        · intro w₁ hw₁ w₂ hw₂ hif
          have hw₁_adj : H.Adj v w₁ := (Finset.mem_filter.mp hw₁).2
          have hw₂_adj : H.Adj v w₂ := (Finset.mem_filter.mp hw₂).2
          rw [fromEdgeSet_adj] at hw₁_adj hw₂_adj
          let e₁ := Classical.choose hw₁_adj.1
          let e₂ := Classical.choose hw₂_adj.1
          have he₁_sp := Classical.choose_spec hw₁_adj.1
          have he₂_sp := Classical.choose_spec hw₂_adj.1
          have he₁_b : e₁.1.2.1 = v := by
            rcases Sym2.eq_iff.mp he₁_sp.2 with ⟨h1, _⟩ | ⟨_, h2⟩
            · exfalso; exact hbal.not_adj_right (h1 ▸ hvB) e₁.1.2.2 e₁.2
            · exact h2
          have he₂_b : e₂.1.2.1 = v := by
            rcases Sym2.eq_iff.mp he₂_sp.2 with ⟨h1, _⟩ | ⟨_, h2⟩
            · exfalso; exact hbal.not_adj_right (h1 ▸ hvB) e₂.1.2.2 e₂.2
            · exact h2
          have he₁_a : e₁.1.1.1 = w₁ := by
            rcases Sym2.eq_iff.mp he₁_sp.2 with ⟨h1, _⟩ | ⟨h1, _⟩
            · exfalso; exact hbal.not_adj_right (h1 ▸ hvB) e₁.1.2.2 e₁.2
            · exact h1
          have he₂_a : e₂.1.1.1 = w₂ := by
            rcases Sym2.eq_iff.mp he₂_sp.2 with ⟨h1, _⟩ | ⟨h1, _⟩
            · exfalso; exact hbal.not_adj_right (h1 ▸ hvB) e₂.1.2.2 e₂.2
            · exact h1
          have hne₁ : f (Sum.inr e₁) ≠ Sum.inr e₁ := by
            rcases (Finset.mem_filter.mp he₁_sp.1).2 with ⟨i, hi⟩
            intro heq
            have := hf_inj (hi.trans heq.symm)
            cases this
          have hne₂ : f (Sum.inr e₂) ≠ Sum.inr e₂ := by
            rcases (Finset.mem_filter.mp he₂_sp.1).2 with ⟨i, hi⟩
            intro heq
            have := hf_inj (hi.trans heq.symm)
            cases this
          have hm₁ := hf_mem (Sum.inr e₁)
          have hm₂ := hf_mem (Sum.inr e₂)
          simp only [t, Finset.mem_insert, Finset.mem_singleton, hne₁, hne₂, false_or] at hm₁ hm₂
          have hfe₁ : f (Sum.inr e₁) = Sum.inl (b,
              if f (Sum.inr e₁) = Sum.inl (e₁.1.2, 0) then 0 else 1) := by
            have hb1 : e₁.1.2 = b := Subtype.ext he₁_b
            rcases hm₁ with h0 | h1
            · simp [h0, hb1]
            · rw [h1, hb1]
              split_ifs with h
              · injection h with hp; exact absurd (Prod.mk.inj hp).2 (by decide)
              · rfl
          have hfe₂ : f (Sum.inr e₂) = Sum.inl (b,
              if f (Sum.inr e₂) = Sum.inl (e₂.1.2, 0) then 0 else 1) := by
            have hb2 : e₂.1.2 = b := Subtype.ext he₂_b
            rcases hm₂ with h0 | h1
            · simp [h0, hb2]
            · rw [h1, hb2]
              split_ifs with h
              · injection h with hp; exact absurd (Prod.mk.inj hp).2 (by decide)
              · rfl
          rw [hif] at hfe₁
          have hinj_e := hf_inj (hfe₁.trans hfe₂.symm)
          injection hinj_e with he_eq
          rw [← he₁_a, ← he₂_a, he_eq]
        · intro j _
          obtain ⟨x, hx⟩ := hf_bij.2 (Sum.inl (b, j))
          rcases x with ⟨a, i⟩ | e
          · have hma := hf_mem (Sum.inl (a, i))
            rw [hx] at hma
            simp [t] at hma
          · have hme := hf_mem (Sum.inr e)
            rw [hx] at hme
            simp only [t, Finset.mem_insert, Finset.mem_singleton] at hme
            have heb : e.1.2 = b := by
              rcases hme with h | h | h
              · cases h
              · injection h with hp; exact (Prod.mk.inj hp).1.symm
              · injection h with hp; exact (Prod.mk.inj hp).1.symm
            have hne_inr : f (Sum.inr e) ≠ Sum.inr e := by
              rw [hx]; intro h; cases h
            obtain ⟨y, hy⟩ := hf_bij.2 (Sum.inr e)
            have he_chosen : e ∈ chosen := by
              rcases y with ⟨a', i'⟩ | e'
              · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨i', by
                  have hma' := hf_mem (Sum.inl (a', i'))
                  rw [hy] at hma'
                  simp only [t, Finset.mem_filter, Finset.mem_univ, true_and] at hma'
                  rcases hma' with ⟨e₀, he₀, ha₀⟩
                  injection he₀ with he₀'
                  subst he₀'
                  exact ha₀ ▸ hy⟩⟩
              · exfalso
                have hme' := hf_mem (Sum.inr e')
                rw [hy] at hme'
                simp only [t, Finset.mem_insert, Finset.mem_singleton] at hme'
                rcases hme' with h | h | h
                · injection h with he'
                  subst he'
                  exact hne_inr hy
                · cases h
                · cases h
            refine ⟨e.1.1.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
            · rw [fromEdgeSet_adj]
              refine ⟨⟨e, he_chosen, ?_⟩, ?_⟩
              · rw [Sym2.eq_swap]; simp [b, heb]
              · intro hvv
                exact Set.disjoint_left.mp hbal.1.disjoint
                  (Finset.mem_coe.mpr (hvv ▸ e.1.1.2)) (Finset.mem_coe.mpr hvB)
            · have hw_adj : H.Adj v e.1.1.1 := by
                rw [fromEdgeSet_adj]
                refine ⟨⟨e, he_chosen, by rw [Sym2.eq_swap]; simp [b, heb]⟩, ?_⟩
                intro hvv
                exact Set.disjoint_left.mp hbal.1.disjoint
                  (Finset.mem_coe.mpr (hvv ▸ e.1.1.2)) (Finset.mem_coe.mpr hvB)
              rw [fromEdgeSet_adj] at hw_adj
              let e₀ := Classical.choose hw_adj.1
              have he₀_sp := Classical.choose_spec hw_adj.1
              have he₀_eq : e₀ = e := by
                rcases Sym2.eq_iff.mp he₀_sp.2 with ⟨h1, _⟩ | ⟨h1, h2⟩
                · exfalso; exact hbal.not_adj_right (h1 ▸ hvB) e₀.1.2.2 e₀.2
                · ext
                  · exact h1
                  · exact h2.trans (congrArg Subtype.val heb.symm)
              change (if f (Sum.inr e₀) = Sum.inl (e₀.1.2, 0) then 0 else 1) = j
              rw [he₀_eq, hx, heb]
              fin_cases j
              · simp
              · dsimp only
                split_ifs with h
                · injection h with hp; exact absurd (Prod.mk.inj hp).2 (by decide)
                · rfl

/-- **Proposition 2.10 (`prop:contain-2-factor`, real form, left side)**: A balanced bipartite
graph `G` on `A ∪ B` contains a spanning 2-factor `H ≤ G` if and only if
`|S| ≤ |Γ^{≥ 2}(S)| + (1/2)|Γ^{=1}(S)|` for all `S ⊆ A`. -/
theorem exists_twoFactor_iff_hall_left_real {G : SimpleGraph V} {A B : Finset V} {n : ℕ}
    (hbal : IsBalancedBipartite G A B n) :
    (∃ H ≤ G, IsTwoFactor H) ↔
      ∀ S ⊆ A, (#S : ℝ) ≤
        (#(multiNeighborsTo G B S) : ℝ) + (#(singleNeighborsTo G B S) : ℝ) / 2 := by
  rw [exists_twoFactor_iff_hall_left hbal]
  refine ⟨fun h S hSA ↦ ?_, fun h S hSA ↦ ?_⟩
  · have hnat := h S hSA
    have hreal : (2 * (#S : ℝ)) ≤
        2 * (#(multiNeighborsTo G B S) : ℝ) + (#(singleNeighborsTo G B S) : ℝ) := by
      exact_mod_cast hnat
    linarith
  · have hreal := h S hSA
    have h2 : (2 * (#S : ℝ)) ≤
        2 * (#(multiNeighborsTo G B S) : ℝ) + (#(singleNeighborsTo G B S) : ℝ) := by linarith
    exact_mod_cast h2

/-- **Proposition 2.10 (`prop:contain-2-factor`, integer form, right side)**: Symmetric criterion
for subsets `T ⊆ B`. -/
theorem exists_twoFactor_iff_hall_right {G : SimpleGraph V} {A B : Finset V} {n : ℕ}
    (hbal : IsBalancedBipartite G A B n) :
    (∃ H ≤ G, IsTwoFactor H) ↔
      ∀ T ⊆ B, 2 * #T ≤ 2 * #(multiNeighborsTo G A T) + #(singleNeighborsTo G A T) :=
  exists_twoFactor_iff_hall_left hbal.symm

/-- **Proposition 2.10 (`prop:contain-2-factor`, real form, right side)**: Symmetric real criterion
for subsets `T ⊆ B`. -/
theorem exists_twoFactor_iff_hall_right_real {G : SimpleGraph V} {A B : Finset V} {n : ℕ}
    (hbal : IsBalancedBipartite G A B n) :
    (∃ H ≤ G, IsTwoFactor H) ↔
      ∀ T ⊆ B, (#T : ℝ) ≤
        (#(multiNeighborsTo G A T) : ℝ) + (#(singleNeighborsTo G A T) : ℝ) / 2 :=
  exists_twoFactor_iff_hall_left_real hbal.symm

end TwoFactorCriterion

/-! ### 2. Theorem 1.1: Moon–Moser Bipartite Dirac Theorem and Sharpness -/

section MoonMoser

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Every balanced bipartite graph on `2n` vertices (`n ≥ 2`) with `δ(G) ≥ (n + 1)/2` contains a
spanning 2-factor. -/
theorem exists_twoFactor_of_moon_moser {G : SimpleGraph V} {A B : Finset V} {n : ℕ}
    (hbal : IsBalancedBipartite G A B n) (hn : 2 ≤ n)
    (hdeg : n + 1 ≤ 2 * minDeg G) :
    ∃ H ≤ G, IsTwoFactor H := by
  classical
  rw [exists_twoFactor_iff_hall_left hbal]
  intro S hSA
  rw [← sum_min_two_adj_eq B S]
  by_cases hS0 : #S = 0
  · simp [hS0]
  have hS1 : 1 ≤ #S := Nat.one_le_iff_ne_zero.mpr hS0
  have hS_le_n : #S ≤ n := hbal.2.2.1 ▸ Finset.card_le_card hSA
  have hdeg_v : ∀ v : V, minDeg G ≤ #(G.neighborFinset v) := fun v ↦ by
    rw [card_neighborFinset_eq_degree]
    exact minDegree_le_degree G v
  have hδ_ge2 : 2 ≤ minDeg G := by omega
  by_cases hS_small : #S ≤ minDeg G
  · by_cases hS_eq1 : #S = 1
    · obtain ⟨a, haS⟩ := Finset.card_eq_one.mp hS_eq1
      have hterm : ∀ b ∈ B, min 2 #(Finset.filter (fun x ↦ G.Adj x b) {a}) =
          if G.Adj a b then 1 else 0 := by
        intro b _
        by_cases hadj : G.Adj a b <;> simp [hadj, Finset.filter_singleton]
      rw [haS, Finset.sum_congr rfl hterm, ← Finset.sum_filter]
      have hsub : G.neighborFinset a ⊆ B.filter fun b ↦ G.Adj a b := fun b hb ↦
        Finset.mem_filter.mpr
          ⟨hbal.mem_right_of_adj_left (hSA (haS ▸ Finset.mem_singleton_self a))
            ((SimpleGraph.mem_neighborFinset G a b).mp hb),
            (SimpleGraph.mem_neighborFinset G a b).mp hb⟩
      have hle := (hdeg_v a).trans (Finset.card_le_card hsub)
      simp only [Finset.card_singleton, Finset.sum_const, smul_eq_mul, mul_one] at hle ⊢
      omega
    · have hS2 : 2 ≤ #S := by omega
      let t1 := #(singleNeighborsTo G B S)
      let t2 := #(multiNeighborsTo G B S)
      have hsum_id : ∑ b ∈ B, min 2 #(S.filter fun a ↦ G.Adj a b) = 2 * t2 + t1 :=
        sum_min_two_adj_eq B S
      have ht12_le : t1 + t2 ≤ n := by
        have hdisj : Disjoint (singleNeighborsTo G B S) (multiNeighborsTo G B S) :=
          Finset.disjoint_left.mpr fun b h1 h2 ↦ by
            have := (Finset.mem_filter.mp h1).2
            have := (Finset.mem_filter.mp h2).2
            omega
        have hunion : singleNeighborsTo G B S ∪ multiNeighborsTo G B S ⊆ B :=
          Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
        calc
          t1 + t2 = #(singleNeighborsTo G B S ∪ multiNeighborsTo G B S) :=
            (Finset.card_union_of_disjoint hdisj).symm
          _ ≤ #B := Finset.card_le_card hunion
          _ = n := hbal.2.2.2
      have ht12_ge : minDeg G ≤ t1 + t2 := by
        obtain ⟨a₀, ha₀S⟩ := Finset.card_pos.mp (by omega : 0 < #S)
        have hsub : G.neighborFinset a₀ ⊆ singleNeighborsTo G B S ∪ multiNeighborsTo G B S := by
          intro b hb
          have hadj : G.Adj a₀ b := (SimpleGraph.mem_neighborFinset G a₀ b).mp hb
          have hbB : b ∈ B := hbal.mem_right_of_adj_left (hSA ha₀S) hadj
          have hpos : 1 ≤ #(S.filter fun a ↦ G.Adj a b) :=
            Finset.card_pos.mpr ⟨a₀, Finset.mem_filter.mpr ⟨ha₀S, hadj⟩⟩
          by_cases h2 : 2 ≤ #(S.filter fun a ↦ G.Adj a b)
          · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hbB, h2⟩)
          · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hbB, by omega⟩)
        have hdisj : Disjoint (singleNeighborsTo G B S) (multiNeighborsTo G B S) :=
          Finset.disjoint_left.mpr fun b h1 h2 ↦ by
            have := (Finset.mem_filter.mp h1).2
            have := (Finset.mem_filter.mp h2).2
            omega
        calc
          minDeg G ≤ #(G.neighborFinset a₀) := hdeg_v a₀
          _ ≤ #(singleNeighborsTo G B S ∪ multiNeighborsTo G B S) := Finset.card_le_card hsub
          _ = t1 + t2 := Finset.card_union_of_disjoint hdisj
      have hedg_le : #S * minDeg G ≤ t1 + #S * t2 := by
        have hlhs : #S * minDeg G ≤ ∑ b ∈ B, #(S.filter fun a ↦ G.Adj a b) := by
          have hdbl : ∑ a ∈ S, #(G.neighborFinset a) =
              ∑ b ∈ B, #(S.filter fun a ↦ G.Adj a b) := by
            have hfib : ∀ a ∈ S, #(G.neighborFinset a) = #(B.filter fun b ↦ G.Adj a b) := by
              intro a ha
              congr 1; ext b; simp only [SimpleGraph.mem_neighborFinset, Finset.mem_filter]
              exact ⟨fun hadj ↦ ⟨hbal.mem_right_of_adj_left (hSA ha) hadj, hadj⟩, fun h ↦ h.2⟩
            rw [Finset.sum_congr rfl hfib]
            simp_rw [Finset.card_filter]
            rw [Finset.sum_comm]
          rw [← hdbl]
          calc
            #S * minDeg G = ∑ _a ∈ S, minDeg G := by simp
            _ ≤ ∑ a ∈ S, #(G.neighborFinset a) := Finset.sum_le_sum fun a _ ↦ hdeg_v a
        have hrhs : ∑ b ∈ B, #(S.filter fun a ↦ G.Adj a b) ≤ t1 + #S * t2 := by
          have hterm_b : ∀ b ∈ B, #(S.filter fun a ↦ G.Adj a b) ≤
              (if b ∈ singleNeighborsTo G B S then 1 else 0) +
              (if b ∈ multiNeighborsTo G B S then #S else 0) := by
            intro b hb
            have hleS : #(S.filter fun a ↦ G.Adj a b) ≤ #S := Finset.card_filter_le _ _
            by_cases h2 : 2 ≤ #(S.filter fun a ↦ G.Adj a b)
            · have hm : b ∈ multiNeighborsTo G B S := Finset.mem_filter.mpr ⟨hb, h2⟩
              simp [hm]; omega
            · by_cases h1 : #(S.filter fun a ↦ G.Adj a b) = 1
              · have hs : b ∈ singleNeighborsTo G B S := Finset.mem_filter.mpr ⟨hb, h1⟩
                simp [hs]; omega
              · omega
          calc
            ∑ b ∈ B, #(S.filter fun a ↦ G.Adj a b)
                ≤ ∑ b ∈ B, ((if b ∈ singleNeighborsTo G B S then 1 else 0) +
                    (if b ∈ multiNeighborsTo G B S then #S else 0)) :=
                  Finset.sum_le_sum hterm_b
            _ = t1 + #S * t2 := by
                  rw [Finset.sum_add_distrib]
                  have h1 : ∑ b ∈ B, (if b ∈ singleNeighborsTo G B S then 1 else 0) = t1 := by
                    rw [← Finset.sum_filter]
                    have heq : B.filter (fun b ↦ b ∈ singleNeighborsTo G B S) =
                        singleNeighborsTo G B S :=
                      Finset.filter_mem_eq_inter.trans
                        (Finset.inter_eq_right.mpr (Finset.filter_subset _ _))
                    simp [heq, t1]
                  have h2 : ∑ b ∈ B, (if b ∈ multiNeighborsTo G B S then #S else 0) = #S * t2 := by
                    rw [← Finset.sum_filter]
                    have heq : B.filter (fun b ↦ b ∈ multiNeighborsTo G B S) =
                        multiNeighborsTo G B S :=
                      Finset.filter_mem_eq_inter.trans
                        (Finset.inter_eq_right.mpr (Finset.filter_subset _ _))
                    simp [heq, t2, mul_comm]
                  rw [h1, h2]
        exact hlhs.trans hrhs
      rw [hsum_id]
      nlinarith
  · have hall_multi : ∀ b ∈ B, 2 ≤ #(S.filter fun a ↦ G.Adj a b) := by
      intro b hb
      have hNb_sub : G.neighborFinset b ⊆ A := fun a ha ↦
        hbal.mem_left_of_adj_right hb ((SimpleGraph.mem_neighborFinset G b a).mp ha).symm
      have hunion_sub : G.neighborFinset b ∪ S ⊆ A := Finset.union_subset hNb_sub hSA
      have hinter_eq : G.neighborFinset b ∩ S = S.filter fun a ↦ G.Adj a b := by
        ext a
        simp only [Finset.mem_inter, SimpleGraph.mem_neighborFinset, Finset.mem_filter]
        exact ⟨fun ⟨hadj, haS⟩ ↦ ⟨haS, hadj.symm⟩, fun ⟨haS, hadj⟩ ↦ ⟨hadj.symm, haS⟩⟩
      have hcard_un := Finset.card_union_add_card_inter (G.neighborFinset b) S
      rw [hinter_eq] at hcard_un
      have hun_le : #(G.neighborFinset b ∪ S) ≤ n := hbal.2.2.1 ▸ Finset.card_le_card hunion_sub
      have hNb_ge : minDeg G ≤ #(G.neighborFinset b) := hdeg_v b
      omega
    calc
      2 * #S ≤ 2 * n := by omega
      _ = ∑ _b ∈ B, 2 := by simp [hbal.2.2.2, mul_comm]
      _ ≤ ∑ b ∈ B, min 2 #(S.filter fun a ↦ G.Adj a b) :=
        Finset.sum_le_sum fun b hb ↦ le_min le_rfl (hall_multi b hb)

/-- Every balanced bipartite graph on `2n` vertices (`n ≥ 2`) with `δ(G) ≥ (n + 1)/2` is
connected. -/
theorem connected_of_moon_moser {G : SimpleGraph V} {A B : Finset V} {n : ℕ}
    (hbal : IsBalancedBipartite G A B n) (hn : 2 ≤ n)
    (hdeg : n + 1 ≤ 2 * minDeg G) :
    G.Connected := by
  classical
  have hdeg_v : ∀ v : V, minDeg G ≤ #(G.neighborFinset v) := fun v ↦ by
    rw [card_neighborFinset_eq_degree]
    exact minDegree_le_degree G v
  have hδ_pos : 1 ≤ minDeg G := by omega
  have hA_card : #A = n := hbal.2.2.1
  have hA_ne : A.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨a₀, ha₀⟩ := hA_ne
  have hreach_a₀ : ∀ a ∈ A, G.Reachable a₀ a := by
    intro a ha
    have hsub₁ : G.neighborFinset a₀ ⊆ B := fun b hb ↦
      hbal.mem_right_of_adj_left ha₀ ((SimpleGraph.mem_neighborFinset G a₀ b).mp hb)
    have hsub₂ : G.neighborFinset a ⊆ B := fun b hb ↦
      hbal.mem_right_of_adj_left ha ((SimpleGraph.mem_neighborFinset G a b).mp hb)
    have hunion : G.neighborFinset a₀ ∪ G.neighborFinset a ⊆ B := Finset.union_subset hsub₁ hsub₂
    have hcard := Finset.card_union_add_card_inter (G.neighborFinset a₀) (G.neighborFinset a)
    have hun_le : #(G.neighborFinset a₀ ∪ G.neighborFinset a) ≤ n :=
      hbal.2.2.2 ▸ Finset.card_le_card hunion
    have h1 := hdeg_v a₀
    have h2 := hdeg_v a
    have hinter_ne : (G.neighborFinset a₀ ∩ G.neighborFinset a).Nonempty :=
      Finset.card_pos.mp (by omega)
    obtain ⟨b, hb⟩ := hinter_ne
    rcases Finset.mem_inter.mp hb with ⟨hb1, hb2⟩
    exact (Adj.reachable ((SimpleGraph.mem_neighborFinset G a₀ b).mp hb1)).trans
      (Adj.reachable ((SimpleGraph.mem_neighborFinset G a b).mp hb2)).symm
  have : Nonempty V := ⟨a₀⟩
  refine Connected.mk fun u v ↦ ?_
  have hreach_u : G.Reachable a₀ u := by
    rcases Finset.mem_union.mp (hbal.2.1 ▸ Finset.mem_univ u) with huA | huB
    · exact hreach_a₀ u huA
    · obtain ⟨a, ha⟩ := Finset.card_pos.mp (lt_of_lt_of_le (by omega) (hdeg_v u))
      have hadj : G.Adj u a := (SimpleGraph.mem_neighborFinset G u a).mp ha
      exact (hreach_a₀ a (hbal.mem_left_of_adj_right huB hadj.symm)).trans (Adj.reachable hadj).symm
  have hreach_v : G.Reachable a₀ v := by
    rcases Finset.mem_union.mp (hbal.2.1 ▸ Finset.mem_univ v) with hvA | hvB
    · exact hreach_a₀ v hvA
    · obtain ⟨a, ha⟩ := Finset.card_pos.mp (lt_of_lt_of_le (by omega) (hdeg_v v))
      have hadj : G.Adj v a := (SimpleGraph.mem_neighborFinset G v a).mp ha
      exact (hreach_a₀ a (hbal.mem_left_of_adj_right hvB hadj.symm)).trans (Adj.reachable hadj).symm
  exact hreach_u.symm.trans hreach_v

/-- **Theorem 1.1 (`thm:Moon-Moser`, integer degree form)**: Let `G` be a balanced bipartite graph
on `2n` vertices (`n ≥ 2`). If `δ(G) ≥ (n + 1)/2` (`n + 1 ≤ 2 * minDeg G`), then `G` is
Hamiltonian. -/
theorem moon_moser_isHamiltonian {G : SimpleGraph V} {A B : Finset V} {n : ℕ}
    (hbal : IsBalancedBipartite G A B n) (hn : 2 ≤ n)
    (hdeg : n + 1 ≤ 2 * minDeg G) :
    G.IsHamiltonian := by
  classical
  have hconn : G.Connected := connected_of_moon_moser hbal hn hdeg
  have hdeg_v : ∀ v : V, minDeg G ≤ #(G.neighborFinset v) := fun v ↦ by
    rw [card_neighborFinset_eq_degree]
    exact minDegree_le_degree G v
  have hδ_ge2 : 2 ≤ minDeg G := by omega
  have hcardV : Fintype.card V = 2 * n := hbal.card_eq
  -- Choose a path `P` of maximum length in `G`.
  let hasPathOfLen : ℕ → Prop := fun l ↦ ∃ (u v : V) (P : G.Walk u v), P.IsPath ∧ P.length = l
  have hex0 : hasPathOfLen 0 := by
    have hA_pos : 0 < #A := by rw [hbal.2.2.1]; omega
    obtain ⟨a₀, _⟩ := Finset.card_pos.mp hA_pos
    exact ⟨a₀, a₀, Walk.nil, Walk.IsPath.nil, rfl⟩
  have hbound : ∀ l, hasPathOfLen l → l ≤ Fintype.card V := by
    rintro l ⟨u, v, P, hP, rfl⟩
    have h2 : P.support.length ≤ Fintype.card V := hP.support_nodup.length_le_card
    rw [Walk.length_support] at h2
    omega
  let lMax := Nat.findGreatest hasPathOfLen (Fintype.card V)
  have hlMax_spec : hasPathOfLen lMax :=
    Nat.findGreatest_spec (Nat.zero_le _) hex0
  have hlMax_max : ∀ (u' v' : V) (Q : G.Walk u' v'), Q.IsPath → Q.length ≤ lMax := by
    intro u' v' Q hQ
    exact Nat.le_findGreatest (hbound Q.length ⟨u', v', Q, hQ, rfl⟩) ⟨u', v', Q, hQ, rfl⟩
  obtain ⟨u, v, P, hP_path, hP_len⟩ := hlMax_spec
  -- Any path `Q` of length `lMax` cannot be extended at either endpoint.
  have hno_ext_left : ∀ {u' v' : V} (Q : G.Walk u' v'), Q.IsPath → Q.length = lMax →
      ∀ z ∉ Q.support.toFinset, ¬ G.Adj u' z := by
    intro u' v' Q hQ hQl z hz hadj
    have hle := hlMax_max z v' (Walk.cons hadj.symm Q)
      (Walk.IsPath.cons hQ fun hmem ↦ hz (List.mem_toFinset.mpr hmem))
    rw [Walk.length_cons, hQl] at hle; omega
  have hno_ext_right : ∀ {u' v' : V} (Q : G.Walk u' v'), Q.IsPath → Q.length = lMax →
      ∀ z ∉ Q.support.toFinset, ¬ G.Adj v' z := fun Q hQ hQl z hz hadj ↦
    hno_ext_left Q.reverse hQ.reverse (by simpa using hQl) z (by simpa using hz) hadj
  -- Helper: alternating bipartition membership along a walk starting in `A₀`.
  have hwalk_par : ∀ {A₀ B₀ : Finset V}, IsBalancedBipartite G A₀ B₀ n →
      ∀ {u' v' : V} (Q : G.Walk u' v'), u' ∈ A₀ →
        ∀ m ≤ Q.length, (Even m → Q.getVert m ∈ A₀) ∧ (Odd m → Q.getVert m ∈ B₀) := by
    intro A₀ B₀ hbal₀ u' v' Q hu' m hm
    induction m with
    | zero => simp [hu']
    | succ m ih =>
      obtain ⟨ihE, ihO⟩ := ih (Nat.le_of_succ_le hm)
      have hadj : G.Adj (Q.getVert m) (Q.getVert (m + 1)) := Q.adj_getVert_succ hm
      refine ⟨fun hE ↦ ?_, fun hO ↦ ?_⟩
      · rw [Nat.even_add_one] at hE
        exact hbal₀.mem_left_of_adj_right (ihO (Nat.not_even_iff_odd.mp hE)) hadj.symm
      · rw [Nat.odd_add_one] at hO
        exact hbal₀.mem_right_of_adj_left (ihE (Nat.not_odd_iff_even.mp hO)) hadj
  -- Helper: `Q.support.toFinset = (Finset.Iic Q.length).image Q.getVert`.
  have hsupp_eq_img : ∀ {u' v' : V} (Q : G.Walk u' v'),
      Q.support.toFinset = (Finset.Iic Q.length).image Q.getVert := by
    intro u' v' Q; ext w
    simp only [List.mem_toFinset, Finset.mem_image, Finset.mem_Iic]
    refine ⟨fun hw ↦ ?_, fun ⟨m, _, hmw⟩ ↦ hmw ▸ Q.getVert_mem_support m⟩
    obtain ⟨m, hmw, hm⟩ := Walk.mem_support_iff_exists_getVert.mp hw; exact ⟨m, hm, hmw⟩
  have hnil_eq : ∀ {a b : V} (w : G.Walk a b), w.Nil → a = b := fun _ h ↦ h.eq
  have hgetVert_one : ∀ {a b : V} (w : G.Walk a b), ¬ w.Nil → w.getVert 1 = w.snd := by
    intro _ _ w hw; cases w with | nil => exact absurd Walk.Nil.nil hw | cons _ _ => rfl
  have hgetVert_append_add : ∀ {a b c : V} (w₁ : G.Walk a b) (w₂ : G.Walk b c) (idx : ℕ),
      (w₁.append w₂).getVert (w₁.length + idx) = w₂.getVert idx := by
    intro _ _ _ w₁ w₂ idx; induction w₁ with
    | nil => simp
    | cons _ _ ih =>
      rw [Walk.cons_append, Walk.length_cons, Nat.add_right_comm, Walk.getVert_cons_succ, ih]
  have hsupport_tail : ∀ {a b : V} (w : G.Walk a b), ¬ w.Nil → w.tail.support = w.support.tail := by
    intro _ _ w hw; cases w with | nil => exact absurd Walk.Nil.nil hw | cons _ _ => simp
  have hcast_walk : ∀ {a b c : V} (h : a = b) (w : G.Walk a c),
      (h ▸ w).IsPath = w.IsPath ∧ (h ▸ w).support = w.support ∧
      (h ▸ w).edges = w.edges ∧ (h ▸ w).length = w.length := by
    rintro a _ c rfl w; exact ⟨rfl, rfl, rfl, rfl⟩
  have hwalk_ab_parts : ∀ {A₀ B₀ : Finset V} (hbal₀ : IsBalancedBipartite G A₀ B₀ n)
      (huA₀ : u ∈ A₀) (rA rB : ℕ) (hrA : ∀ i < rA, 2 * i ≤ P.length)
      (hrB : ∀ i < rB, 2 * i + 1 ≤ P.length) (hidxA : ∀ idx ≤ P.length, Even idx → idx / 2 < rA)
      (hidxB : ∀ idx ≤ P.length, Odd idx → idx / 2 < rB),
      A₀ ∩ P.support.toFinset = (Finset.range rA).image (fun i ↦ P.getVert (2 * i)) ∧
      B₀ ∩ P.support.toFinset = (Finset.range rB).image (fun i ↦ P.getVert (2 * i + 1)) := by
    intro A₀ B₀ hbal₀ huA₀ rA rB hrA hrB hidxA hidxB
    refine ⟨?_, ?_⟩ <;> ext w <;> rw [hsupp_eq_img P] <;>
      simp only [Finset.mem_inter, Finset.mem_image, Finset.mem_Iic, Finset.mem_range]
    · refine ⟨fun ⟨hwA, idx, hidx, hidx_w⟩ ↦ ?_, fun ⟨i, hi, hiw⟩ ↦ ?_⟩
      · rcases Nat.even_or_odd idx with ⟨i, hi⟩ | ⟨i, hi⟩
        · exact ⟨i, by have := hidxA idx hidx ⟨i, hi⟩; omega,
            by rw [show 2 * i = idx by omega, hidx_w]⟩
        · have hwB := (hwalk_par hbal₀ P huA₀ idx hidx).2 ⟨i, hi⟩; rw [hidx_w] at hwB
          exact absurd hwB (Finset.disjoint_left.mp (Finset.disjoint_coe.mp hbal₀.1.disjoint) hwA)
      · exact ⟨hiw ▸ (hwalk_par hbal₀ P huA₀ (2 * i) (hrA i hi)).1 ⟨i, by omega⟩,
          2 * i, hrA i hi, hiw⟩
    · refine ⟨fun ⟨hwB, idx, hidx, hidx_w⟩ ↦ ?_, fun ⟨i, hi, hiw⟩ ↦ ?_⟩
      · rcases Nat.even_or_odd idx with ⟨i, hi⟩ | ⟨i, hi⟩
        · have hwA := (hwalk_par hbal₀ P huA₀ idx hidx).1 ⟨i, hi⟩; rw [hidx_w] at hwA
          exact absurd hwA (fun h ↦ Finset.disjoint_left.mp
            (Finset.disjoint_coe.mp hbal₀.1.disjoint) h hwB)
        · exact ⟨i, by have := hidxB idx hidx ⟨i, hi⟩; omega,
            by rw [show 2 * i + 1 = idx by omega, hidx_w]⟩
      · exact ⟨hiw ▸ (hwalk_par hbal₀ P huA₀ (2 * i + 1) (hrB i hi)).2 ⟨i, rfl⟩,
          2 * i + 1, hrB i hi, hiw⟩
  -- Rule out even `lMax`: an even-length maximum path produces `δ(G)` endpoints in `A₀ ∩ V_P`,
  -- which by pigeonhole must be adjacent to any vertex in `B₀ \ V_P`.
  have hlMax_odd : Odd lMax := by
    by_contra hnot_odd
    obtain ⟨m, hm2⟩ := Nat.not_odd_iff_even.mp hnot_odd
    suffices hcontra : ∀ (A₀ B₀ : Finset V), IsBalancedBipartite G A₀ B₀ n → u ∈ A₀ → False by
      rcases Finset.mem_union.mp (hbal.2.1 ▸ Finset.mem_univ u) with huA | huB
      · exact hcontra A B hbal huA
      · exact hcontra B A hbal.symm huB
    intro A₀ B₀ hbal₀ huA₀
    have hP_2m : P.length = 2 * m := hP_len.trans (by omega)
    have hinj_P : Set.InjOn P.getVert (Finset.Iic P.length : Set ℕ) :=
      fun i hi j hj hij ↦ hP_path.getVert_injOn (Finset.mem_Iic.mp hi) (Finset.mem_Iic.mp hj) hij
    obtain ⟨hA_part, hB_part⟩ := hwalk_ab_parts hbal₀ huA₀ (m + 1) m
      (fun i hi ↦ by omega) (fun i hi ↦ by omega)
      (fun idx hidx _ ↦ by omega) (fun idx hidx hodd ↦ by rcases hodd with ⟨r, rfl⟩; omega)
    have hcard_AP : #(A₀ ∩ P.support.toFinset) = m + 1 := by
      rw [hA_part, Finset.card_image_of_injOn (fun i hi j hj hij ↦ by
        have h1 := hinj_P (Finset.mem_Iic.mpr (by simp at hi; omega))
          (Finset.mem_Iic.mpr (by simp at hj; omega)) hij
        omega), Finset.card_range]
    have hcard_BP : #(B₀ ∩ P.support.toFinset) = m := by
      rw [hB_part, Finset.card_image_of_injOn (fun i hi j hj hij ↦ by
        have h1 := hinj_P (Finset.mem_Iic.mpr (by simp at hi; omega))
          (Finset.mem_Iic.mpr (by simp at hj; omega)) hij
        omega), Finset.card_range]
    have hm_lt_n : m < n := by
      have hle : m + 1 ≤ n := hcard_AP ▸ hbal₀.2.2.1 ▸ Finset.card_le_card inf_le_left
      omega
    have hm_ge_δ : minDeg G ≤ m := by
      have hNu : G.neighborFinset u ⊆ B₀ ∩ P.support.toFinset := by
        intro w hw
        have hadj := (SimpleGraph.mem_neighborFinset G u w).mp hw
        refine Finset.mem_inter.mpr ⟨hbal₀.mem_right_of_adj_left huA₀ hadj, ?_⟩
        by_contra hnot
        exact hno_ext_left P hP_path hP_len w hnot hadj
      calc
        minDeg G ≤ #(G.neighborFinset u) := hdeg_v u
        _ ≤ #(B₀ ∩ P.support.toFinset) := Finset.card_le_card hNu
        _ = m := hcard_BP
    obtain ⟨z, hz⟩ := Finset.card_pos.mp (by
      rw [Finset.card_sdiff_of_subset (inf_le_left : B₀ ∩ P.support.toFinset ⊆ B₀),
        hbal₀.2.2.2, hcard_BP]; omega : 0 < #(B₀ \ (B₀ ∩ P.support.toFinset)))
    have hzB₀ : z ∈ B₀ := (Finset.mem_sdiff.mp hz).1
    have hz_not_P : z ∉ P.support.toFinset := fun hzP ↦
      (Finset.mem_sdiff.mp hz).2 (Finset.mem_inter.mpr ⟨hzB₀, hzP⟩)
    -- Construct the set `EA ⊆ A₀ ∩ P.support.toFinset` of endpoints of length-`2m` paths on `V_P`.
    let nbrIdx : Finset (Fin m) :=
      Finset.univ.filter fun i : Fin m ↦ G.Adj u (P.getVert (2 * i + 1))
    have hnbrIdx_card : #nbrIdx = #(G.neighborFinset u) := by
      refine Finset.card_bij (fun (i : Fin m) _ ↦ P.getVert (2 * i + 1))
        (fun i hi ↦ (SimpleGraph.mem_neighborFinset G u _).mpr (Finset.mem_filter.mp hi).2)
        (fun i₁ _ i₂ _ hij ↦ Fin.ext (by
          have h1 := hinj_P (Finset.mem_Iic.mpr (by omega)) (Finset.mem_Iic.mpr (by omega)) hij
          omega))
        (fun w hw ↦ ?_)
      have hadj := (SimpleGraph.mem_neighborFinset G u w).mp hw
      have hwB₀ : w ∈ B₀ := hbal₀.mem_right_of_adj_left huA₀ hadj
      have hwP : w ∈ P.support.toFinset := by
        by_contra hnot
        exact hno_ext_left P hP_path hP_len w hnot hadj
      have hwBP : w ∈ B₀ ∩ P.support.toFinset := Finset.mem_inter.mpr ⟨hwB₀, hwP⟩
      rw [hB_part] at hwBP
      rcases Finset.mem_image.mp hwBP with ⟨i, hi, rfl⟩
      exact ⟨⟨i, Finset.mem_range.mp hi⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj⟩, rfl⟩
    let EA : Finset V := nbrIdx.image fun i : Fin m ↦ P.getVert (2 * i)
    have hEA_sub : EA ⊆ A₀ ∩ P.support.toFinset := by
      intro w hw
      rcases Finset.mem_image.mp hw with ⟨i, _, rfl⟩
      exact Finset.mem_inter.mpr
        ⟨(hwalk_par hbal₀ P huA₀ (2 * i) (by omega)).1 ⟨i, by omega⟩,
          List.mem_toFinset.mpr (P.getVert_mem_support _)⟩
    have hEA_card : minDeg G ≤ #EA := by
      rw [Finset.card_image_of_injOn (fun i₁ _ i₂ _ hij ↦ Fin.ext (by
        have h1 := hinj_P (Finset.mem_Iic.mpr (by omega)) (Finset.mem_Iic.mpr (by omega)) hij
        omega)), hnbrIdx_card]
      exact hdeg_v u
    -- No vertex in `EA` can be adjacent to `z ∉ V_P`.
    have hz_no_EA : ∀ w ∈ EA, ¬ G.Adj z w := by
      intro w hw hzw
      rcases Finset.mem_image.mp hw with ⟨i, hi, rfl⟩
      have hux : G.Adj u (P.getVert (2 * i + 1)) := (Finset.mem_filter.mp hi).2
      let w₀ := P.getVert (2 * i)
      let x := P.getVert (2 * i + 1)
      -- Rotate `P` using `u ~ x` to obtain a path `Q : G.Walk w₀ v` on `P.support`.
      have hw₀_supp := P.getVert_mem_support (2 * i)
      let P_head := P.takeUntil w₀ hw₀_supp
      let P_drop := P.dropUntil w₀ hw₀_supp
      have hP_spec := P.take_spec hw₀_supp
      have hP_head_path : P_head.IsPath := hP_path.takeUntil hw₀_supp
      have hP_drop_path : P_drop.IsPath := hP_path.dropUntil hw₀_supp
      have hP_drop_ne : ¬ P_drop.Nil := by
        intro hnil
        have hw₀v : w₀ = v := hnil_eq P_drop hnil
        have hvl : P.getVert P.length = v := P.getVert_length
        have h1 := hinj_P (Finset.mem_Iic.mpr (by omega)) (Finset.mem_Iic.mpr le_rfl)
          (hw₀v.trans hvl.symm)
        omega
      have hsnd_eq : P_drop.snd = x := by
        have hlen_head : P_head.length = 2 * i :=
          hinj_P (Finset.mem_Iic.mpr (P.length_takeUntil_le_length hw₀_supp))
            (Finset.mem_Iic.mpr (by omega)) (Walk.getVert_length_takeUntil hw₀_supp)
        have hget : P.getVert (P_head.length + 1) = P_drop.getVert 1 :=
          hP_spec ▸ hgetVert_append_add P_head P_drop 1
        have h1 : P.getVert (2 * i + 1) = P_drop.snd := by
          rw [← hgetVert_one P_drop hP_drop_ne]
          convert hget using 2
          omega
        exact h1.symm
      let P_tail : G.Walk x v := hsnd_eq ▸ P_drop.tail
      have hP_tail_props := hcast_walk hsnd_eq P_drop.tail
      have hP_sp : P.support = P_head.support ++ P_tail.support := by
        have := congrArg Walk.support hP_spec
        rw [Walk.support_append, ← hsupport_tail P_drop hP_drop_ne, ← hP_tail_props.2.1] at this
        exact this.symm
      let Q : G.Walk w₀ v := P_head.reverse.append (Walk.cons hux P_tail)
      have hQ_sp : Q.support = P_head.support.reverse ++ P_tail.support := by
        dsimp only [Q]
        rw [Walk.support_append, Walk.support_cons, Walk.support_reverse]
        rfl
      have hQ_supp_eq : Q.support.toFinset = P.support.toFinset := by
        ext a
        rw [hQ_sp, hP_sp]
        simp only [List.mem_toFinset, List.mem_append, List.mem_reverse]
      have hQ_nodup : Q.support.Nodup := by
        have hP_nd : (P_head.support ++ P_tail.support).Nodup := hP_sp ▸ hP_path.support_nodup
        rw [List.nodup_append] at hP_nd
        rw [hQ_sp, List.nodup_append, List.nodup_reverse]
        exact ⟨hP_nd.1, hP_nd.2.1, fun a ha b hb ↦ hP_nd.2.2 a (List.mem_reverse.mp ha) b hb⟩
      have hQ_len : Q.length = lMax := by
        have h1 : Q.length + 1 = P.length + 1 := by
          rw [← Walk.length_support, ← Walk.length_support,
            ← List.toFinset_card_of_nodup hQ_nodup,
            ← List.toFinset_card_of_nodup hP_path.support_nodup, hQ_supp_eq]
        omega
      exact hno_ext_left Q ((Walk.isPath_def Q).mpr hQ_nodup) hQ_len z
        (hQ_supp_eq ▸ hz_not_P) hzw.symm
    -- Compare `EA` and `G.neighborFinset z ∩ P.support.toFinset` inside `A₀ ∩ P.support.toFinset`.
    have hNz_sub : G.neighborFinset z ∩ P.support.toFinset ⊆ (A₀ ∩ P.support.toFinset) \ EA := by
      intro w hw
      rcases Finset.mem_inter.mp hw with ⟨hwN, hwP⟩
      have hadj := (SimpleGraph.mem_neighborFinset G z w).mp hwN
      exact Finset.mem_sdiff.mpr
        ⟨Finset.mem_inter.mpr ⟨hbal₀.mem_left_of_adj_right hzB₀ hadj.symm, hwP⟩,
          fun hwEA ↦ hz_no_EA w hwEA hadj⟩
    have hNz_out : G.neighborFinset z \ P.support.toFinset ⊆ A₀ \ (A₀ ∩ P.support.toFinset) := by
      intro w hw
      rcases Finset.mem_sdiff.mp hw with ⟨hwN, hwNotP⟩
      have hwA₀ := hbal₀.mem_left_of_adj_right hzB₀
        ((SimpleGraph.mem_neighborFinset G z w).mp hwN).symm
      exact Finset.mem_sdiff.mpr ⟨hwA₀, fun h ↦ hwNotP (Finset.mem_inter.mp h).2⟩
    have hNz_split : #(G.neighborFinset z ∩ P.support.toFinset) +
        #(G.neighborFinset z \ P.support.toFinset) = #(G.neighborFinset z) :=
      Finset.card_inter_add_card_sdiff (G.neighborFinset z) P.support.toFinset
    have h1 := Finset.card_le_card hNz_sub
    rw [Finset.card_sdiff_of_subset hEA_sub, hcard_AP] at h1
    have h2 := Finset.card_le_card hNz_out
    rw [Finset.card_sdiff_of_subset (inf_le_left : A₀ ∩ P.support.toFinset ⊆ A₀),
      hbal₀.2.2.1, hcard_AP] at h2
    have h3 := hdeg_v z
    omega
  -- Now `lMax` is odd (`lMax = 2k - 1`); close `P` into a cycle `C` and show `#V_C = 2n`.
  obtain ⟨k₀, hk₀⟩ := hlMax_odd
  let k := k₀ + 1
  have hlMax_eq : lMax = 2 * k - 1 := by omega
  suffices hgen_odd : ∀ (A₀ B₀ : Finset V), IsBalancedBipartite G A₀ B₀ n → u ∈ A₀ →
      G.IsHamiltonian by
    rcases Finset.mem_union.mp (hbal.2.1 ▸ Finset.mem_univ u) with huA | huB
    · exact hgen_odd A B hbal huA
    · exact hgen_odd B A hbal.symm huB
  intro A₀ B₀ hbal₀ huA₀
  have hP_odd : P.length = 2 * k - 1 := hP_len.trans hlMax_eq
  have hinj_P : Set.InjOn P.getVert (Finset.Iic P.length : Set ℕ) :=
    fun i hi j hj hij ↦ hP_path.getVert_injOn (Finset.mem_Iic.mp hi) (Finset.mem_Iic.mp hj) hij
  obtain ⟨hA_part, hB_part⟩ := hwalk_ab_parts hbal₀ huA₀ k k (fun i hi ↦ by omega)
    (fun i hi ↦ by omega) (fun idx hidx _ ↦ by omega)
    (fun idx hidx hodd ↦ by rcases hodd with ⟨r, rfl⟩; omega)
  have hcard_AP : #(A₀ ∩ P.support.toFinset) = k := by
    rw [hA_part, Finset.card_image_of_injOn (fun i hi j hj hij ↦ by
      have h1 := hinj_P (Finset.mem_Iic.mpr (by simp at hi; omega))
        (Finset.mem_Iic.mpr (by simp at hj; omega)) hij
      omega), Finset.card_range]
  have hk_le_n : k ≤ n := hcard_AP ▸ hbal₀.2.2.1 ▸ Finset.card_le_card inf_le_left
  have hvB₀ : v ∈ B₀ := by
    rw [← P.getVert_length]
    exact (hwalk_par hbal₀ P huA₀ P.length le_rfl).2 ⟨k₀, by omega⟩
  let Iu : Finset (Fin k) := Finset.univ.filter fun i : Fin k ↦ G.Adj u (P.getVert (2 * i + 1))
  let Iv : Finset (Fin k) := Finset.univ.filter fun i : Fin k ↦ G.Adj v (P.getVert (2 * i))
  have hIu_card : #Iu = #(G.neighborFinset u) := by
    refine Finset.card_bij (fun (i : Fin k) _ ↦ P.getVert (2 * i + 1))
      (fun i hi ↦ (SimpleGraph.mem_neighborFinset G u _).mpr (Finset.mem_filter.mp hi).2)
      (fun i₁ _ i₂ _ hij ↦ Fin.ext (by
        have h1 := hinj_P (Finset.mem_Iic.mpr (by omega)) (Finset.mem_Iic.mpr (by omega)) hij
        omega))
      (fun w hw ↦ ?_)
    have hadj := (SimpleGraph.mem_neighborFinset G u w).mp hw
    have hwBP : w ∈ B₀ ∩ P.support.toFinset := Finset.mem_inter.mpr
      ⟨hbal₀.mem_right_of_adj_left huA₀ hadj, by
        by_contra hnot; exact hno_ext_left P hP_path hP_len w hnot hadj⟩
    rw [hB_part] at hwBP
    rcases Finset.mem_image.mp hwBP with ⟨i, hi, rfl⟩
    exact ⟨⟨i, Finset.mem_range.mp hi⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj⟩, rfl⟩
  have hIv_card : #Iv = #(G.neighborFinset v) := by
    refine Finset.card_bij (fun (i : Fin k) _ ↦ P.getVert (2 * i))
      (fun i hi ↦ (SimpleGraph.mem_neighborFinset G v _).mpr (Finset.mem_filter.mp hi).2)
      (fun i₁ _ i₂ _ hij ↦ Fin.ext (by
        have h1 := hinj_P (Finset.mem_Iic.mpr (by omega)) (Finset.mem_Iic.mpr (by omega)) hij
        omega))
      (fun w hw ↦ ?_)
    have hadj := (SimpleGraph.mem_neighborFinset G v w).mp hw
    have hwAP : w ∈ A₀ ∩ P.support.toFinset := Finset.mem_inter.mpr
      ⟨hbal₀.mem_left_of_adj_right hvB₀ hadj.symm, by
        by_contra hnot; exact hno_ext_right P hP_path hP_len w hnot hadj⟩
    rw [hA_part] at hwAP
    rcases Finset.mem_image.mp hwAP with ⟨i, hi, rfl⟩
    exact ⟨⟨i, Finset.mem_range.mp hi⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj⟩, rfl⟩
  have hinter_ne : (Iu ∩ Iv).Nonempty := by
    have hun_le : #(Iu ∪ Iv) ≤ k :=
      (Finset.card_le_univ _).trans_eq (Fintype.card_fin k)
    have hcard := Finset.card_union_add_card_inter Iu Iv
    have h1 := hdeg_v u; have h2 := hdeg_v v
    exact Finset.card_pos.mp (by omega)
  obtain ⟨i, hi_inter⟩ := hinter_ne
  rcases Finset.mem_inter.mp hi_inter with ⟨hi_u, hi_v⟩
  have huy : G.Adj u (P.getVert (2 * i + 1)) := (Finset.mem_filter.mp hi_u).2
  have hvx : G.Adj v (P.getVert (2 * i)) := (Finset.mem_filter.mp hi_v).2
  let x := P.getVert (2 * i); let y := P.getVert (2 * i + 1)
  have hx_supp := P.getVert_mem_support (2 * i)
  let P₁ := P.takeUntil x hx_supp; let P_drop := P.dropUntil x hx_supp
  have hP_spec := P.take_spec hx_supp
  have hP₁_path : P₁.IsPath := hP_path.takeUntil hx_supp
  have hP_drop_path : P_drop.IsPath := hP_path.dropUntil hx_supp
  have hP_drop_ne : ¬ P_drop.Nil := by
    intro hnil
    have h1 := hinj_P (Finset.mem_Iic.mpr (by omega)) (Finset.mem_Iic.mpr le_rfl)
      ((hnil_eq P_drop hnil).trans P.getVert_length.symm)
    omega
  have hsnd_eq : P_drop.snd = y := by
    have hlen_head : P₁.length = 2 * i :=
      hinj_P (Finset.mem_Iic.mpr (P.length_takeUntil_le_length hx_supp))
        (Finset.mem_Iic.mpr (by omega)) (Walk.getVert_length_takeUntil hx_supp)
    have hget : P.getVert (P₁.length + 1) = P_drop.getVert 1 :=
      hP_spec ▸ hgetVert_append_add P₁ P_drop 1
    have h1 : P.getVert (2 * i + 1) = P_drop.snd := by
      rw [← hgetVert_one P_drop hP_drop_ne]; convert hget using 2; omega
    exact h1.symm
  let P₂ : G.Walk y v := hsnd_eq ▸ P_drop.tail
  have hP₂_props := hcast_walk hsnd_eq P_drop.tail
  have hP₂_path : P₂.IsPath := hP₂_props.1.mpr hP_drop_path.tail
  have hP_sp : P.support = P₁.support ++ P₂.support := by
    have := congrArg Walk.support hP_spec
    rw [Walk.support_append, ← hsupport_tail P_drop hP_drop_ne, ← hP₂_props.2.1] at this
    exact this.symm
  have hP_nd : (P₁.support ++ P₂.support).Nodup := hP_sp ▸ hP_path.support_nodup
  rw [List.nodup_append] at hP_nd
  -- Assemble closed walk `C : G.Walk u u` and verify `C.IsCycle`.
  let C : G.Walk u u :=
    P₁.append (Walk.cons hvx.symm (P₂.reverse.append (Walk.cons huy.symm Walk.nil)))
  have hC_supp_tail : C.support.tail = P₁.support.tail ++ P₂.reverse.support ++ [u] := by
    have hP₁_sp : P₁.support = u :: P₁.support.tail := (Walk.cons_tail_support P₁).symm
    rw [Walk.support_append, Walk.support_cons, Walk.support_append, Walk.support_cons,
      Walk.support_nil, hP₁_sp]
    simp [List.append_assoc]
  have hC_tail_nodup : C.support.tail.Nodup := by
    rw [hC_supp_tail]
    have hP₁_nd : (u :: P₁.support.tail).Nodup := (Walk.cons_tail_support P₁).symm ▸ hP_nd.1
    rw [List.nodup_cons] at hP₁_nd
    rw [List.nodup_append, List.nodup_append, Walk.support_reverse]
    refine ⟨⟨hP₁_nd.2, List.nodup_reverse.mpr hP_nd.2.1, fun a ha b hb hab ↦
      hP_nd.2.2 a (List.mem_of_mem_tail ha) b (List.mem_reverse.mp hb) hab⟩,
      List.nodup_singleton u, fun a ha b hb hab ↦ ?_⟩
    rw [List.mem_singleton] at hb; subst b; rw [List.mem_append, List.mem_reverse] at ha
    rcases ha with ha | ha
    · exact hP₁_nd.1 (hab ▸ ha)
    · exact hP_nd.2.2 u (Walk.start_mem_support P₁) a ha hab.symm
  have hC_edges_nodup : C.edges.Nodup := by
    have hwalk_ed : ∀ {a b : V} (w : G.Walk a b),
        ¬ w.Nil → w.edges = s(a, w.snd) :: w.tail.edges := by
      intro a b w hw; cases w with | nil => exact absurd Walk.Nil.nil hw | cons _ _ => simp
    have hP_edges : P.edges = P₁.edges ++ s(x, y) :: P₂.edges := by
      have hdrop_ed : P_drop.edges = s(x, y) :: P₂.edges := by
        rw [hwalk_ed P_drop hP_drop_ne, hP₂_props.2.2.1]; congr 2
      have := congrArg Walk.edges hP_spec; rw [Walk.edges_append, hdrop_ed] at this; exact this.symm
    have hP_ed_nd : (P₁.edges ++ s(x, y) :: P₂.edges).Nodup :=
      hP_edges ▸ (Walk.isTrail_def P).mp hP_path.isTrail
    rw [List.nodup_append, List.nodup_cons] at hP_ed_nd
    simp only [C, Walk.edges_append, Walk.edges_cons, Walk.edges_reverse, Walk.edges_nil]
    rw [List.nodup_append, List.nodup_cons, List.nodup_append, List.nodup_reverse, List.nodup_cons]
    refine ⟨hP_ed_nd.1, ⟨?_, ⟨hP_ed_nd.2.1.2, ⟨List.not_mem_nil, List.nodup_nil⟩, ?_⟩⟩, ?_⟩
    · simp only [List.mem_append, List.mem_reverse, List.mem_singleton, not_or]
      refine ⟨fun hmem ↦ hP_nd.2.2 x (Walk.end_mem_support P₁) x
          (Walk.fst_mem_support_of_mem_edges P₂ hmem) rfl, fun heq ↦ ?_⟩
      rcases Sym2.eq_iff.mp heq with ⟨hxy, _⟩ | ⟨hxu, hyv⟩
      · exact hP_nd.2.2 x (Walk.end_mem_support P₁) y (Walk.start_mem_support P₂) hxy
      · have hi0 : 2 * (i : ℕ) = 0 := hinj_P (Finset.mem_Iic.mpr (by omega))
          (Finset.mem_Iic.mpr (Nat.zero_le _)) (hxu.trans (Walk.getVert_zero P).symm)
        have hik : 2 * (i : ℕ) + 1 = P.length := hinj_P (Finset.mem_Iic.mpr (by omega))
          (Finset.mem_Iic.mpr le_rfl)
          ((show P.getVert (2 * (i : ℕ) + 1) = v from hyv.symm).trans P.getVert_length.symm)
        have hIu_le : #Iu ≤ k := (Finset.card_le_univ Iu).trans_eq (Fintype.card_fin k)
        have := hdeg_v u; have := hIu_card; have := i.isLt; omega
    · intro e he a ha; rw [List.mem_singleton] at ha; subst ha; rintro rfl
      exact hP_nd.2.2 u (Walk.start_mem_support P₁) u
        (Walk.snd_mem_support_of_mem_edges P₂ (List.mem_reverse.mp he)) rfl
    · intro e he₁ he₂ hmem heq; subst e
      rw [List.mem_cons, List.mem_append, List.mem_reverse, List.mem_singleton] at hmem
      rcases hmem with rfl | (he₂_mem | rfl)
      · exact hP_nd.2.2 v (Walk.snd_mem_support_of_mem_edges P₁ he₁) v
          (Walk.end_mem_support P₂) rfl
      · exact hP_ed_nd.2.2 he₂ he₁ he₂ (List.mem_cons_of_mem _ he₂_mem) rfl
      · exact hP_nd.2.2 y (Walk.fst_mem_support_of_mem_edges P₁ he₁) y
          (Walk.start_mem_support P₂) rfl
  have hC_cyc : C.IsCycle := by
    rw [Walk.isCycle_def]
    refine ⟨(Walk.isTrail_def C).mpr hC_edges_nodup, ?_, hC_tail_nodup⟩
    intro hnil
    have hlen_zero : C.length = 0 := by rw [hnil]; rfl
    simp [C, Walk.length_append, Walk.length_cons] at hlen_zero
  have hC_supp : C.support.toFinset = P.support.toFinset := by
    have hC_sp : C.support = u :: C.support.tail := (Walk.cons_tail_support C).symm
    ext w
    rw [hC_sp, hC_supp_tail, hP_sp]
    simp only [Walk.support_reverse, List.mem_toFinset, List.mem_cons, List.mem_append,
      List.mem_reverse]
    refine ⟨?_, ?_⟩
    · rintro (rfl | (h | h) | (rfl | h'))
      · exact Or.inl (Walk.start_mem_support P₁)
      · exact Or.inl (List.mem_of_mem_tail h)
      · exact Or.inr h
      · exact Or.inl (Walk.start_mem_support P₁)
      · cases h'
    · rintro (h | h)
      · rw [← Walk.cons_tail_support P₁, List.mem_cons] at h
        exact h.elim (fun heq ↦ Or.inl heq) (fun h' ↦ Or.inr (Or.inl (Or.inl h')))
      · exact Or.inr (Or.inl (Or.inr h))
  -- Show `C` spans `V`; otherwise connectedness gives an edge leaving `V_C`, extending `P`.
  have hC_span : ∀ w : V, w ∈ C.support := by
    by_contra hnot_span; push Not at hnot_span
    obtain ⟨w₀, hw₀⟩ := hnot_span; obtain ⟨q⟩ := hconn u w₀
    have hex_edge_gen : ∀ {a b : V} (w : G.Walk a b),
        a ∈ C.support.toFinset → b ∉ C.support.toFinset →
        ∃ x y : V, x ∈ C.support.toFinset ∧ y ∉ C.support.toFinset ∧ G.Adj x y := by
      intro a b w; induction w with
      | nil => intro ha hb; exact absurd ha hb
      | @cons x y z hadj r ih =>
        intro hx hz; by_cases hy : y ∈ C.support.toFinset
        · exact ih hy hz
        · exact ⟨x, y, hx, hy, hadj⟩
    obtain ⟨a, b, haC, hbC₀, hab⟩ := hex_edge_gen q
      (List.mem_toFinset.mpr (Walk.start_mem_support C)) (fun h ↦ hw₀ (List.mem_toFinset.mp h))
    have ha_supp : a ∈ C.support := List.mem_toFinset.mp haC
    let Ca := C.rotate a ha_supp; have hCa_cyc : Ca.IsCycle := hC_cyc.rotate ha_supp
    have hCa_supp : Ca.support.toFinset = C.support.toFinset := by
      ext x; exact (List.mem_toFinset.trans (Walk.mem_support_rotate_iff C a ha_supp)).trans
        List.mem_toFinset.symm
    let Q_open : G.Walk a Ca.penultimate := Ca.dropLast
    have hQ_open_path : Q_open.IsPath :=
      Walk.isPath_dropLast_iff_isPath_tail.mpr hCa_cyc.isPath_tail
    have hb_not_Q : b ∉ Q_open.support := fun hbQ ↦ by
      rw [Ca.support_dropLast hCa_cyc.not_nil] at hbQ
      exact hbC₀ (hCa_supp ▸ List.mem_toFinset.mpr (List.dropLast_subset _ hbQ))
    have hQ_ext_path : (Walk.cons hab.symm Q_open).IsPath := Walk.IsPath.cons hQ_open_path hb_not_Q
    have hQ_open_len : Q_open.length = P.length := by
      have hC_len : C.length = P.length + 1 := by
        have hP_len_eq : P.length = P₁.length + P_drop.length := by
          rw [← Walk.length_append, hP_spec]
        have hdrop_pos : 1 ≤ P_drop.length := Nat.pos_of_ne_zero fun h0 ↦
          hP_drop_ne (Walk.length_eq_zero_iff.mp h0)
        have hdrop_len_eq : P_drop.length = P₂.length + 1 := by
          rw [hP₂_props.2.2.2, Walk.length_tail]; omega
        simp only [C, Walk.length_append, Walk.length_cons, Walk.length_reverse, Walk.length_nil]
        omega
      rw [Walk.length_dropLast, Walk.length_rotate, hC_len]; omega
    have hle := hlMax_max b Ca.penultimate (Walk.cons hab.symm Q_open) hQ_ext_path
    rw [Walk.length_cons, hQ_open_len, hP_len] at hle; omega
  exact
    (C.isHamiltonianCycle_iff_isCycle_and_forall_mem_support.mpr ⟨hC_cyc, hC_span⟩).isHamiltonian

/-- **Theorem 1.1 (`thm:Moon-Moser`, real degree form)**: Balanced bipartite graph on `2n` vertices
(`n ≥ 2`) with `δ(G) ≥ (n + 1)/2` as a real inequality is Hamiltonian. -/
theorem moon_moser_isHamiltonian_real {G : SimpleGraph V} {A B : Finset V} {n : ℕ}
    (hbal : IsBalancedBipartite G A B n) (hn : 2 ≤ n)
    (hdeg : ((n + 1 : ℝ) / 2) ≤ (minDeg G : ℝ)) :
    G.IsHamiltonian := by
  refine moon_moser_isHamiltonian hbal hn ?_
  have h2 : (n + 1 : ℝ) ≤ 2 * (minDeg G : ℝ) := by linarith
  exact_mod_cast h2

/-- Under Mathlib's simple-cycle convention (`c.length ≥ 3`), `K_{1, 1}` (`2n = 2` vertices) is
not Hamiltonian, explaining `2 ≤ n` in `moon_moser_isHamiltonian`. -/
theorem not_isHamiltonian_completeBipartite_one :
    ¬ (completeBipartiteGraph (Fin 1) (Fin 1)).IsHamiltonian := fun hH ↦ by
  obtain ⟨_, c, hc⟩ := hH (by simp)
  have hlen : 3 ≤ c.length := hc.isCycle.three_le_length
  have hcard : #c.support.tail.toFinset ≤ 2 :=
    (Finset.card_le_univ _).trans_eq (by simp)
  rw [List.toFinset_card_of_nodup hc.isCycle.support_nodup] at hcard
  have hsp := Walk.length_support c
  rcases c with _ | ⟨_, p⟩
  · simp at hlen
  · rw [Walk.length_cons] at hlen
    simp at hsp hcard
    omega

/-- **Sharpness of Theorem 1.1**: For every `m ≥ 1`, two disjoint copies of `K_{m, m}` form a
balanced bipartite graph on `2n = 4m` vertices (`n = 2m`) with `δ(G) = m = n/2` that is not
connected and not Hamiltonian. -/
theorem moon_moser_sharpness (m : ℕ) (hm : 1 ≤ m) :
    ∃ (G : SimpleGraph ((Fin 2 × Fin m) ⊕ (Fin 2 × Fin m)))
      (A B : Finset ((Fin 2 × Fin m) ⊕ (Fin 2 × Fin m))),
      IsBalancedBipartite G A B (2 * m) ∧
      minDeg G = m ∧ ¬ G.Connected ∧ ¬ G.IsHamiltonian := by
  classical
  let V₀ := (Fin 2 × Fin m) ⊕ (Fin 2 × Fin m)
  let G : SimpleGraph V₀ :=
    { Adj := fun x y ↦ match x, y with
        | Sum.inl (c₁, _), Sum.inr (c₂, _) => c₁ = c₂
        | Sum.inr (c₁, _), Sum.inl (c₂, _) => c₁ = c₂
        | _, _ => False
      symm := ⟨fun x y h ↦ by
        rcases x with ⟨c₁, i₁⟩ | ⟨c₁, i₁⟩ <;> rcases y with ⟨c₂, i₂⟩ | ⟨c₂, i₂⟩ <;>
          simp only at h ⊢ <;> exact h.symm⟩
      loopless := ⟨fun x h ↦ by rcases x with ⟨c, i⟩ | ⟨c, i⟩ <;> simp at h⟩ }
  let A : Finset V₀ := Finset.univ.image Sum.inl
  let B : Finset V₀ := Finset.univ.image Sum.inr
  have hbal : IsBalancedBipartite G A B (2 * m) := by
    refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_⟩
    · rw [Set.disjoint_left]; intro x hxA hxB
      rcases Finset.mem_image.mp (Finset.mem_coe.mp hxA) with ⟨p, _, rfl⟩
      rcases Finset.mem_image.mp (Finset.mem_coe.mp hxB) with ⟨q, _, hq⟩; cases hq
    · intro x y hadj
      rcases x with ⟨c₁, i₁⟩ | ⟨c₁, i₁⟩ <;> rcases y with ⟨c₂, i₂⟩ | ⟨c₂, i₂⟩ <;>
        simp only [G] at hadj <;> subst hadj
      · exact Or.inl ⟨Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_univ _)),
          Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_univ _))⟩
      · exact Or.inr ⟨Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_univ _)),
          Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_univ _))⟩
    · ext x; rcases x with p | q <;> simp [A, B]
    · rw [Finset.card_image_of_injective _ Sum.inl_injective]; simp [mul_comm]
    · rw [Finset.card_image_of_injective _ Sum.inr_injective]; simp [mul_comm]
  have hdeg_all : ∀ v : V₀, G.degree v = m := fun v ↦ by
    rw [← card_neighborFinset_eq_degree]
    rcases v with ⟨c, i⟩ | ⟨c, i⟩
    · have heq : G.neighborFinset (Sum.inl (c, i)) =
          (Finset.univ : Finset (Fin m)).image fun j ↦ Sum.inr (c, j) := by
        ext y; simp only [mem_neighborFinset, mem_image, mem_univ, true_and]
        rcases y with ⟨c', j⟩ | ⟨c', j⟩
        · exact ⟨fun h ↦ h.elim, fun ⟨_, h⟩ ↦ by cases h⟩
        · dsimp only [G]
          exact ⟨fun h ↦ ⟨j, by subst h; rfl⟩, fun ⟨_, h⟩ ↦ by cases h; rfl⟩
      rw [heq, Finset.card_image_of_injective _ fun _ _ h ↦ by
        injection h with hp; exact (Prod.mk.inj hp).2, Finset.card_univ, Fintype.card_fin]
    · have heq : G.neighborFinset (Sum.inr (c, i)) =
          (Finset.univ : Finset (Fin m)).image fun j ↦ Sum.inl (c, j) := by
        ext y; simp only [mem_neighborFinset, mem_image, mem_univ, true_and]
        rcases y with ⟨c', j⟩ | ⟨c', j⟩
        · dsimp only [G]
          exact ⟨fun h ↦ ⟨j, by subst h; rfl⟩, fun ⟨_, h⟩ ↦ by cases h; rfl⟩
        · exact ⟨fun h ↦ h.elim, fun ⟨_, h⟩ ↦ by cases h⟩
      rw [heq, Finset.card_image_of_injective _ fun _ _ h ↦ by
        injection h with hp; exact (Prod.mk.inj hp).2, Finset.card_univ, Fintype.card_fin]
  let i₀ : Fin m := ⟨0, by omega⟩
  have hneV₀ : Nonempty V₀ := ⟨Sum.inl (0, i₀)⟩
  have hmin : minDeg G = m := by
    obtain ⟨v, _⟩ := G.exists_minimal_degree_vertex
    have hv_eq := hdeg_all v; change G.minDegree = m; omega
  have hnot_conn : ¬ G.Connected := fun hc ↦ by
    obtain ⟨p⟩ := hc (Sum.inl (0, i₀)) (Sum.inl (1, i₀))
    let side : V₀ → Fin 2 := fun x ↦ match x with | Sum.inl (c, _) => c | Sum.inr (c, _) => c
    have hinv : ∀ {u w : V₀} (q : G.Walk u w), side u = side w := fun q ↦ by
      induction q with
      | nil => rfl
      | @cons a b c hadj _ ih =>
        rcases a with ⟨ca, _⟩ | ⟨ca, _⟩ <;> rcases b with ⟨cb, _⟩ | ⟨cb, _⟩ <;>
          simp only [G] at hadj <;> simp [side, hadj, ih]
    have h01 := hinv p; simp [side] at h01
  have hnot_ham : ¬ G.IsHamiltonian := fun hH ↦ by
    have hcard4 : 4 ≤ Fintype.card V₀ := by rw [hbal.card_eq]; omega
    obtain ⟨_, c, hc⟩ := hH (by omega)
    exact hnot_conn (Connected.mk fun u v ↦
      (c.takeUntil u (hc.mem_support u)).reachable.symm.trans
        (c.takeUntil v (hc.mem_support v)).reachable)
  exact ⟨G, A, B, hbal, hmin, hnot_conn, hnot_ham⟩

/-- **Counterexample for unbalanced Proposition 2.10**: `K_{2,3}` satisfies the `A`-side Hall
2-factor inequality for all `S ⊆ A`, yet has no spanning 2-factor and fails the `B`-side
inequality on `T = B`. -/
theorem contain_twoFactor_unbalanced_counterexample :
    let G := completeBipartiteGraph (Fin 2) (Fin 3)
    let A : Finset (Fin 2 ⊕ Fin 3) := Finset.univ.image Sum.inl
    let B : Finset (Fin 2 ⊕ Fin 3) := Finset.univ.image Sum.inr
    G.IsBipartiteWith A B ∧ A ∪ B = Finset.univ ∧
      (∀ S ⊆ A, 2 * #S ≤ 2 * #(multiNeighborsTo G B S) + #(singleNeighborsTo G B S)) ∧
      (¬ ∃ H ≤ G, IsTwoFactor H) ∧
      (∃ T ⊆ B, 2 * #(multiNeighborsTo G A T) + #(singleNeighborsTo G A T) < 2 * #T) := by
  classical
  dsimp only
  let G := completeBipartiteGraph (Fin 2) (Fin 3)
  let A : Finset (Fin 2 ⊕ Fin 3) := Finset.univ.image Sum.inl
  let B : Finset (Fin 2 ⊕ Fin 3) := Finset.univ.image Sum.inr
  have hbip : G.IsBipartiteWith A B := by
    refine ⟨Set.disjoint_left.mpr fun x hxA hxB ↦ ?_, fun {x y} hxy ↦ ?_⟩
    · obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hxA)
      obtain ⟨_, _, h⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hxB); cases h
    · rcases x with _ | _ <;> rcases y with _ | _ <;>
        simp only [G, completeBipartiteGraph_adj] at hxy
      · simp at hxy
      · exact Or.inl ⟨Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_univ _)),
          Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_univ _))⟩
      · exact Or.inr ⟨Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_univ _)),
          Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_univ _))⟩
      · simp at hxy
  have huniv : A ∪ B = Finset.univ := by ext x; rcases x with _ | _ <;> simp [A, B]
  have hA : #A = 2 := by rw [Finset.card_image_of_injective _ Sum.inl_injective]; simp
  have hB : #B = 3 := by rw [Finset.card_image_of_injective _ Sum.inr_injective]; simp
  refine ⟨hbip, huniv, fun S hSA ↦ ?_, ?_, B, Subset.rfl, ?_⟩
  · have hfilt : ∀ b ∈ B, S.filter (fun a ↦ G.Adj a b) = S := fun b hb ↦ by
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hb
      exact Finset.filter_eq_self.mpr fun a ha ↦ by
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp (hSA ha); simp [G]
    rcases Nat.lt_trichotomy #S 1 with h0 | h1 | h2
    · simp [Nat.lt_one_iff.mp h0]
    · have hs : singleNeighborsTo G B S = B := by
        ext b; simp only [mem_singleNeighborsTo_iff]
        exact ⟨And.left, fun hb ↦ ⟨hb, by rw [hfilt b hb, h1]⟩⟩
      rw [hs, hB, h1]; omega
    · have hm : multiNeighborsTo G B S = B := by
        ext b; simp only [mem_multiNeighborsTo_iff]
        exact ⟨And.left, fun hb ↦ ⟨hb, by rw [hfilt b hb]; exact h2⟩⟩
      have hSn : #S ≤ 2 := (Finset.card_le_card hSA).trans_eq hA
      rw [hm, hB]; omega
  · rintro ⟨H, hHG, hH2⟩
    have hAB : ∀ a ∈ A, H.neighborFinset a = B.filter (H.Adj a ·) := fun a ha ↦ by
      ext b; simp only [SimpleGraph.mem_neighborFinset, Finset.mem_filter]
      refine ⟨fun hab ↦ ⟨?_, hab⟩, And.right⟩
      rcases hbip.mem_of_adj (hHG hab) with ⟨_, hb⟩ | ⟨ha', _⟩
      · exact hb
      · exact (Set.disjoint_left.mp hbip.disjoint (Finset.mem_coe.mpr ha) ha').elim
    have hBA : ∀ b ∈ B, H.neighborFinset b = A.filter (H.Adj · b) := fun b hb ↦ by
      ext a; simp only [SimpleGraph.mem_neighborFinset, Finset.mem_filter]
      refine ⟨fun hba ↦ ⟨?_, hba.symm⟩, fun h ↦ h.2.symm⟩
      rcases hbip.mem_of_adj (hHG hba) with ⟨hb', _⟩ | ⟨_, ha⟩
      · exact (Set.disjoint_left.mp hbip.disjoint hb' (Finset.mem_coe.mpr hb)).elim
      · exact ha
    have hsumA : ∑ a ∈ A, #(H.neighborFinset a) = 2 * #A := by
      have hc : ∀ a ∈ A, #(H.neighborFinset a) = 2 := fun a _ ↦ by
        rw [card_neighborFinset_eq_degree]; exact hH2 a
      rw [Finset.sum_congr rfl hc, Finset.sum_const, smul_eq_mul, mul_comm]
    have hsumB : ∑ b ∈ B, #(H.neighborFinset b) = 2 * #B := by
      have hc : ∀ b ∈ B, #(H.neighborFinset b) = 2 := fun b _ ↦ by
        rw [card_neighborFinset_eq_degree]; exact hH2 b
      rw [Finset.sum_congr rfl hc, Finset.sum_const, smul_eq_mul, mul_comm]
    have heq : ∑ a ∈ A, #(H.neighborFinset a) = ∑ b ∈ B, #(H.neighborFinset b) := by
      calc ∑ a ∈ A, #(H.neighborFinset a)
          = ∑ a ∈ A, ∑ b ∈ B, if H.Adj a b then 1 else 0 := Finset.sum_congr rfl fun a ha ↦ by
              rw [hAB a ha, Finset.card_filter]
        _ = ∑ b ∈ B, ∑ a ∈ A, if H.Adj a b then 1 else 0 := Finset.sum_comm
        _ = ∑ b ∈ B, #(H.neighborFinset b) := Finset.sum_congr rfl fun b hb ↦ by
              rw [hBA b hb, Finset.card_filter]
    omega
  · have hdisj : Disjoint (multiNeighborsTo G A B) (singleNeighborsTo G A B) :=
      Finset.disjoint_left.mpr fun a h1 h2 ↦ by
        rw [mem_multiNeighborsTo_iff] at h1; rw [mem_singleNeighborsTo_iff] at h2; omega
    have hsub : multiNeighborsTo G A B ∪ singleNeighborsTo G A B ⊆ A := Finset.union_subset
      (fun _ h ↦ (mem_multiNeighborsTo_iff.mp h).1) (fun _ h ↦ (mem_singleNeighborsTo_iff.mp h).1)
    have hle := (Finset.card_union_of_disjoint hdisj).symm.trans_le
      ((Finset.card_le_card hsub).trans_eq hA)
    dsimp only [G, A, B] at hB hle ⊢
    rw [hB]; omega

end MoonMoser

end Papers.arxiv_2606_11992
