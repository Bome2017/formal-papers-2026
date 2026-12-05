module
/- Source paper attribution (adapted work):
   Adapted from: Mario DeFranco, "On recurrence relations arising from NRS(2)
   applied to a cubic polynomial", arXiv:2602.12494 (v1),
   https://arxiv.org/abs/2602.12494. Copyright (c) 2026 Mario DeFranco,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without
   warranties (CC BY 4.0 Section 5). Modifications: AI-generated Lean 4
   formalization; no endorsement by the original author is implied.
-/

public import Papers.arxiv_2602_12494.RadiusValueTree
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Centered-Path Partition of Positive Radius-Value Trees and Signed Tree Sum $E(n)$

This module formalizes the inductive centered-path partition $\mathrm{Paths}_n$
(`Papers.arxiv_2602_12494.PlaneTernaryTree.rvPosPaths`) of $\mathrm{RV}_{n;2}^+$, the
fixed-point-free path-reflection involution $\iota$
(`Papers.arxiv_2602_12494.PlaneTernaryTree.iotaPos`) on $\mathrm{RV}_{n;2}^+ \setminus
\mathrm{RV}_{n;2}'$, and the signed combinatorial tree sum $E(n) \in \tilde{\mathrm{CH}}_2$
(`Papers.arxiv_2602_12494.PlaneTernaryTree.treeSumE`) from Section 5 of Mario DeFranco,
*"On recurrence relations arising from NRS(2) applied to a cubic polynomial"*
(`arXiv:2602.12494v1`).

## Main declarations

* `Papers.arxiv_2602_12494.PlaneTernaryTree.rvPosPaths`,
  `Papers.arxiv_2602_12494.PlaneTernaryTree.biUnion_rvPosPaths_vertexSet`,
  `Papers.arxiv_2602_12494.PlaneTernaryTree.pairwiseDisjoint_rvPosPaths_vertexSet`,
  `Papers.arxiv_2602_12494.PlaneTernaryTree.even_rad_of_mem_rvPosPaths`,
  `Papers.arxiv_2602_12494.PlaneTernaryTree.ind_eq_of_mem_rvPosPaths_hasVertexAt`,
  `Papers.arxiv_2602_12494.PlaneTernaryTree.rad_eq_of_mem_rvPosPaths`,
  `Papers.arxiv_2602_12494.PlaneTernaryTree.val_centralVertex_of_mem_rvPosPaths`: inductive
  centered-path partition $\mathrm{Paths}_n$ of $\mathrm{RV}_{n;2}^+$ and its parity, index,
  radius, and central-vertex invariants.
* `Papers.arxiv_2602_12494.PlaneTernaryTree.iotaPos`,
  `Papers.arxiv_2602_12494.PlaneTernaryTree.iotaPos_mem_sdiff`,
  `Papers.arxiv_2602_12494.PlaneTernaryTree.iotaPos_iotaPos`,
  `Papers.arxiv_2602_12494.PlaneTernaryTree.val_iotaPos`,
  `Papers.arxiv_2602_12494.PlaneTernaryTree.tau_val_iotaPos`,
  `Papers.arxiv_2602_12494.PlaneTernaryTree.sign_val_add_one_iotaPos`,
  `Papers.arxiv_2602_12494.PlaneTernaryTree.iotaPos_ne_self`: the fixed-point-free
  path-reflection involution $\iota$ on $\mathrm{RV}_{n;2}^+ \setminus \mathrm{RV}_{n;2}'$.
* `Papers.arxiv_2602_12494.PlaneTernaryTree.nonempty_rvTwoPosSet_sdiff_rvTwoPrimeSet_two`:
  intended-domain non-vacuity witness showing that $\mathrm{RV}_{2;2}^+ \setminus
  \mathrm{RV}_{2;2}'$
  is nonempty.
* `Papers.arxiv_2602_12494.PlaneTernaryTree.treeSumE`,
  `Papers.arxiv_2602_12494.PlaneTernaryTree.treeSumE_def`,
  `Papers.arxiv_2602_12494.PlaneTernaryTree.treeSumE_zero`: the signed combinatorial tree sum
  $E(n) = \sum_{T \in \mathrm{RV}_{n;2}} \mathrm{sgn}(T) \tilde{h}_{\mathrm{val}(T)}$.

## Source correspondence

* Section 5, signed tree sum $E(n)$ (`arXiv:2602.12494v1`, lines 624–627):
  `Papers.arxiv_2602_12494.PlaneTernaryTree.treeSumE`,
  `Papers.arxiv_2602_12494.PlaneTernaryTree.treeSumE_def`,
  `Papers.arxiv_2602_12494.PlaneTernaryTree.treeSumE_zero`.
* Section 5, Theorem 2 (`\label{t partition}`, `arXiv:2602.12494v1`, lines 755–876):
  `Papers.arxiv_2602_12494.PlaneTernaryTree.rvPosPaths`,
  `Papers.arxiv_2602_12494.PlaneTernaryTree.biUnion_rvPosPaths_vertexSet`,
  `Papers.arxiv_2602_12494.PlaneTernaryTree.pairwiseDisjoint_rvPosPaths_vertexSet`,
  `Papers.arxiv_2602_12494.PlaneTernaryTree.even_rad_of_mem_rvPosPaths`,
  `Papers.arxiv_2602_12494.PlaneTernaryTree.ind_eq_of_mem_rvPosPaths_hasVertexAt`,
  `Papers.arxiv_2602_12494.PlaneTernaryTree.rad_eq_of_mem_rvPosPaths`,
  `Papers.arxiv_2602_12494.PlaneTernaryTree.val_centralVertex_of_mem_rvPosPaths`,
  `Papers.arxiv_2602_12494.PlaneTernaryTree.iotaPos`,
  `Papers.arxiv_2602_12494.PlaneTernaryTree.val_iotaPos`,
  `Papers.arxiv_2602_12494.PlaneTernaryTree.tau_val_iotaPos`,
  `Papers.arxiv_2602_12494.PlaneTernaryTree.sign_val_add_one_iotaPos`,
  `Papers.arxiv_2602_12494.PlaneTernaryTree.iotaPos_ne_self`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2602_12494

namespace PlaneTernaryTree

section PartitionAndIota

private noncomputable def rvPosPathsStep
    (S : Finset (CenteredPath (PlaneTernaryTree ℤ)))
    (Prm : Finset (PlaneTernaryTree ℤ)) :
    Finset (CenteredPath (PlaneTernaryTree ℤ)) := by
  classical
  exact (S ×ˢ S).biUnion fun ⟨P₁, P₃⟩ ↦
    (Finset.range (min P₁.rad P₃.rad + 1)).attach.biUnion fun ⟨k, hk⟩ ↦
      let Q := P₁.prod P₃ k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))
      Prm.biUnion fun T₂ ↦
        (Finset.range (min Q.rad T₂.val.toNat + 1)).attach.image fun ⟨m, hm⟩ ↦
          (Q.prod (rangePath T₂) m
            (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm))).map (nodeEmb T₂)

/-- The finite family $\mathrm{Paths}_n$ of centered paths partitioning $\mathrm{RV}_{n;2}^+$. -/
noncomputable def rvPosPaths : ℕ → Finset (CenteredPath (PlaneTernaryTree ℤ))
  | 0 => {CenteredPath.singleton (.leaf 2)}
  | n + 1 => rvPosPathsStep (rvPosPaths n) (rvTwoPrimeSet n)

@[simp]
theorem rvPosPaths_zero : rvPosPaths 0 = {CenteredPath.singleton (.leaf 2)} := by rfl

/-- Membership characterization of the inductive path family `rvPosPaths (n + 1)` in terms of
pairs of paths in `rvPosPaths n`, range-determiner trees in `rvTwoPrimeSet n`, and iterated
centered-path products mapped along `nodeEmb`. -/
theorem mem_rvPosPaths_succ_iff {n : ℕ} {P : CenteredPath (PlaneTernaryTree ℤ)} :
    P ∈ rvPosPaths (n + 1) ↔
      ∃ P₁ ∈ rvPosPaths n, ∃ P₃ ∈ rvPosPaths n,
        ∃ (k : ℕ) (hk : k ≤ min P₁.rad P₃.rad),
        ∃ T₂ ∈ rvTwoPrimeSet n,
        ∃ (m : ℕ) (hm : m ≤ min (P₁.prod P₃ k hk).rad T₂.val.toNat),
          P = ((P₁.prod P₃ k hk).prod (rangePath T₂) m hm).map (nodeEmb T₂) := by
  classical
  change P ∈ rvPosPathsStep (rvPosPaths n) (rvTwoPrimeSet n) ↔ _
  simp only [rvPosPathsStep, Finset.mem_biUnion, Finset.mem_product, Prod.exists,
    Finset.mem_attach, true_and, Subtype.exists, Finset.mem_range, Finset.mem_image]
  constructor
  · rintro ⟨P₁, P₃, ⟨hP₁, hP₃⟩, k, hk_lt, T₂, hT₂, m, hm_lt, rfl⟩
    exact ⟨P₁, hP₁, P₃, hP₃, k, Nat.lt_succ_iff.mp hk_lt, T₂, hT₂, m,
      Nat.lt_succ_iff.mp hm_lt, rfl⟩
  · rintro ⟨P₁, hP₁, P₃, hP₃, k, hk, T₂, hT₂, m, hm, rfl⟩
    exact ⟨P₁, P₃, ⟨hP₁, hP₃⟩, k, Nat.lt_succ_of_le hk, T₂, hT₂, m, Nat.lt_succ_of_le hm, rfl⟩

/-- The vertex sets of the centered paths in $\mathrm{Paths}_n$ cover $\mathrm{RV}_{n;2}^+$. -/
theorem biUnion_rvPosPaths_vertexSet (n : ℕ) :
    (rvPosPaths n).biUnion CenteredPath.vertexSet = rvTwoPosSet n := by
  induction n with
  | zero => simp [rvPosPaths_zero, rvTwoPosSet_zero, rvTwoSet_zero]
  | succ n ih =>
    ext T
    rw [Finset.mem_biUnion]
    constructor
    · rintro ⟨P, hP, hTP⟩
      rcases mem_rvPosPaths_succ_iff.mp hP with ⟨P₁, hP₁, P₃, hP₃, k, hk, T₂, hT₂, m, hm, rfl⟩
      rw [CenteredPath.map_vertexSet, Finset.mem_map] at hTP
      rcases hTP with ⟨⟨⟨T₁, T₃⟩, j⟩, hmem_outer, rfl⟩
      have hprod_outer := CenteredPath.prod_vertexSet_subset_product
        (P₁.prod P₃ k hk) (rangePath T₂) m hm hmem_outer
      rw [Finset.mem_product, rangePath_vertexSet] at hprod_outer
      have hprod_inner := CenteredPath.prod_vertexSet_subset_product P₁ P₃ k hk hprod_outer.1
      rw [Finset.mem_product] at hprod_inner
      have hT₁ : T₁ ∈ rvTwoPosSet n := ih ▸ Finset.mem_biUnion.mpr ⟨P₁, hP₁, hprod_inner.1⟩
      have hT₃ : T₃ ∈ rvTwoPosSet n := ih ▸ Finset.mem_biUnion.mpr ⟨P₃, hP₃, hprod_inner.2⟩
      rw [nodeEmb_apply, mem_rvTwoPosSet_succ_node_iff,
        show T₁.val + T₃.val + j - T₁.val - T₃.val = j by ring]
      exact ⟨hT₁, hT₂, hT₃, hprod_outer.2⟩
    · intro hT
      cases T with
      | leaf l => simp [rvTwoPosSet_succ] at hT
      | node l T₁ T₂ T₃ =>
        rcases mem_rvTwoPosSet_succ_node_iff.mp hT with ⟨hT₁, hT₂, hT₃, hj⟩
        rw [← ih, Finset.mem_biUnion] at hT₁ hT₃
        rcases hT₁ with ⟨P₁, hP₁, hT₁P₁⟩
        rcases hT₃ with ⟨P₃, hP₃, hT₃P₃⟩
        rcases CenteredPath.exists_mem_prod_vertexSet_of_mem_product
          (Finset.mk_mem_product hT₁P₁ hT₃P₃) with ⟨k, hk, hk_mem⟩
        have houter_pair :
            ((T₁, T₃), l - T₁.val - T₃.val) ∈
              (P₁.prod P₃ k hk).vertexSet ×ˢ (rangePath T₂).vertexSet := by
          rw [Finset.mem_product, rangePath_vertexSet]; exact ⟨hk_mem, hj⟩
        rcases CenteredPath.exists_mem_prod_vertexSet_of_mem_product houter_pair with
          ⟨m, hm, hm_mem⟩
        refine ⟨((P₁.prod P₃ k hk).prod (rangePath T₂) m hm).map (nodeEmb T₂),
          mem_rvPosPaths_succ_iff.mpr ⟨P₁, hP₁, P₃, hP₃, k, hk, T₂, hT₂, m, hm, rfl⟩, ?_⟩
        rw [CenteredPath.map_vertexSet, Finset.mem_map]
        exact ⟨((T₁, T₃), l - T₁.val - T₃.val), hm_mem,
          by rw [nodeEmb_apply, show T₁.val + T₃.val + (l - T₁.val - T₃.val) = l by ring]⟩

private lemma mem_rvTwoPosSet_of_mem_rvPosPaths {n : ℕ} {P : CenteredPath (PlaneTernaryTree ℤ)}
    (hP : P ∈ rvPosPaths n) {T : PlaneTernaryTree ℤ} (hT : T ∈ P.vertexSet) :
    T ∈ rvTwoPosSet n := by
  rw [← biUnion_rvPosPaths_vertexSet n, Finset.mem_biUnion]; exact ⟨P, hP, hT⟩

/-- Distinct centered paths in $\mathrm{Paths}_n$ have pairwise disjoint vertex sets. -/
theorem pairwiseDisjoint_rvPosPaths_vertexSet (n : ℕ) :
    (rvPosPaths n : Set (CenteredPath (PlaneTernaryTree ℤ))).PairwiseDisjoint
      CenteredPath.vertexSet := by
  induction n with
  | zero => simp [rvPosPaths_zero]
  | succ n ih =>
    intro P hP P' hP' hne
    rw [Finset.mem_coe] at hP hP'
    change Disjoint P.vertexSet P'.vertexSet
    rw [Finset.disjoint_left]
    intro T hTP hTP'
    apply hne
    rcases mem_rvPosPaths_succ_iff.mp hP with ⟨P₁, hP₁, P₃, hP₃, k, hk, T₂, hT₂, m, hm, rfl⟩
    rcases mem_rvPosPaths_succ_iff.mp hP' with
      ⟨P₁', hP₁', P₃', hP₃', k', hk', T₂', hT₂', m', hm', rfl⟩
    rw [CenteredPath.map_vertexSet, Finset.mem_map] at hTP hTP'
    rcases hTP with ⟨⟨⟨T₁, T₃⟩, j⟩, hmem, rfl⟩
    rcases hTP' with ⟨⟨⟨T₁', T₃'⟩, j'⟩, hmem', heq⟩
    simp only [nodeEmb_apply, node.injEq] at heq
    rcases heq with ⟨hl_eq, rfl, rfl, rfl⟩
    have hj_eq : j' = j := by omega
    subst hj_eq
    have hp := CenteredPath.prod_vertexSet_subset_product
      (P₁.prod P₃ k hk) (rangePath T₂') m hm hmem
    have hp' := CenteredPath.prod_vertexSet_subset_product
      (P₁'.prod P₃' k' hk') (rangePath T₂') m' hm' hmem'
    rw [Finset.mem_product] at hp hp'
    have hinner := CenteredPath.prod_vertexSet_subset_product P₁ P₃ k hk hp.1
    have hinner' := CenteredPath.prod_vertexSet_subset_product P₁' P₃' k' hk' hp'.1
    rw [Finset.mem_product] at hinner hinner'
    have hP₁_eq : P₁ = P₁' := by
      by_contra hne₁
      exact Finset.disjoint_left.mp (ih hP₁ hP₁' hne₁) hinner.1 hinner'.1
    have hP₃_eq : P₃ = P₃' := by
      by_contra hne₃
      exact Finset.disjoint_left.mp (ih hP₃ hP₃' hne₃) hinner.2 hinner'.2
    subst hP₁_eq hP₃_eq
    have hk_eq : k = k' := by
      by_contra hnek
      exact Finset.disjoint_left.mp
        (CenteredPath.pairwiseDisjoint_prod_vertexSet P₁ P₃ hk hk' hnek) hp.1 hp'.1
    subst hk_eq
    have hm_eq : m = m' := by
      by_contra hnem
      exact Finset.disjoint_left.mp
        (CenteredPath.pairwiseDisjoint_prod_vertexSet (P₁.prod P₃ k hk) (rangePath T₂') hm hm'
          hnem) hmem hmem'
    subst hm_eq; rfl

/-- Every centered path in $\mathrm{Paths}_n$ has even radius. -/
theorem even_rad_of_mem_rvPosPaths {n : ℕ} {P : CenteredPath (PlaneTernaryTree ℤ)}
    (hP : P ∈ rvPosPaths n) : Even P.rad := by
  induction n generalizing P with
  | zero => rw [rvPosPaths_zero, Finset.mem_singleton] at hP; subst hP; exact Even.zero
  | succ n ih =>
    rcases mem_rvPosPaths_succ_iff.mp hP with ⟨P₁, hP₁, P₃, hP₃, k, hk, T₂, hT₂, m, hm, rfl⟩
    rw [CenteredPath.map_rad]
    have hQ : Even (P₁.prod P₃ k hk).rad := CenteredPath.prod_rad_even hk (ih hP₁) (ih hP₃)
    have hnn : 0 ≤ T₂.val := val_nonneg_of_mem_rvTwoPrimeSet hT₂
    have hrv₂ : IsRVTree n T₂ :=
      (mem_rvTwoSet_iff.mp
        (rvTwoPosSet_subset_rvTwoSet n (rvTwoPrimeSet_subset_rvTwoPosSet n hT₂))).1
    have hR : Even (rangePath T₂).rad := by
      rw [rangePath_rad, ← Int.even_natCast, Int.toNat_of_nonneg hnn]
      exact hrv₂.even_val
    exact CenteredPath.prod_rad_even hm hQ hR

/-- Along every centered path $P \in \mathrm{Paths}_n$, if $P(j) = T$ then $\mathrm{ind}(T) = j$.
-/
theorem ind_eq_of_mem_rvPosPaths_hasVertexAt {n : ℕ} {P : CenteredPath (PlaneTernaryTree ℤ)}
    (hP : P ∈ rvPosPaths n) {j : ℤ} {T : PlaneTernaryTree ℤ} (hT : P.hasVertexAt j T) :
    T.ind = j := by
  induction n generalizing P j T with
  | zero =>
    rw [rvPosPaths_zero, Finset.mem_singleton] at hP; subst hP
    rcases CenteredPath.singleton_hasVertexAt_iff.mp hT with ⟨rfl, rfl⟩
    exact ind_leaf_two
  | succ n ih =>
    have hmem_pos : T ∈ rvTwoPosSet (n + 1) :=
      mem_rvTwoPosSet_of_mem_rvPosPaths hP (CenteredPath.hasVertexAt_imp_mem_vertexSet hT)
    rcases mem_rvPosPaths_succ_iff.mp hP with
      ⟨P₁, hP₁, P₃, hP₃, k, hk, T₂, hT₂, m, hm, rfl⟩
    rw [CenteredPath.map_hasVertexAt] at hT
    rcases hT with ⟨⟨⟨T₁, T₃⟩, y⟩, houter, rfl⟩
    have hp := CenteredPath.prod_vertexSet_subset_product (P₁.prod P₃ k hk) (rangePath T₂) m hm
      (CenteredPath.hasVertexAt_imp_mem_vertexSet houter)
    rw [Finset.mem_product, rangePath_vertexSet] at hp
    rcases hp with ⟨hinner_mem, hy_idx⟩
    have hinner_sub := CenteredPath.prod_vertexSet_subset_product P₁ P₃ k hk hinner_mem
    rw [Finset.mem_product] at hinner_sub
    rcases CenteredPath.mem_vertexSet_iff_exists_hasVertexAt.mp hinner_sub.1 with ⟨x₁, hx₁⟩
    rcases CenteredPath.mem_vertexSet_iff_exists_hasVertexAt.mp hinner_sub.2 with ⟨x₃, hx₃⟩
    rcases CenteredPath.mem_vertexSet_iff_exists_hasVertexAt.mp hinner_mem with ⟨x₁₃, hx₁₃⟩
    have hx₁₃_eq : x₁₃ = x₁ + x₃ := CenteredPath.prod_hasVertexAt_eq_add hx₁ hx₃ hx₁₃
    have hj_eq : j = x₁₃ + y := CenteredPath.prod_hasVertexAt_eq_add hx₁₃
      (rangePath_hasVertexAt_iff.mpr ⟨hy_idx, rfl⟩) houter
    have hind_T : (nodeEmb T₂ ((T₁, T₃), y)).ind = (T₁.val + T₃.val + y) - 2 ^ (n + 2) := by
      rw [ind_of_mem_rvTwoSet (rvTwoPosSet_subset_rvTwoSet (n + 1) hmem_pos), nodeEmb_apply,
        val_node]
    have hind₁ : T₁.ind = T₁.val - 2 ^ (n + 1) :=
      ind_of_mem_rvTwoSet (rvTwoPosSet_subset_rvTwoSet n
        (mem_rvTwoPosSet_of_mem_rvPosPaths hP₁ hinner_sub.1))
    have hind₃ : T₃.ind = T₃.val - 2 ^ (n + 1) :=
      ind_of_mem_rvTwoSet (rvTwoPosSet_subset_rvTwoSet n
        (mem_rvTwoPosSet_of_mem_rvPosPaths hP₃ hinner_sub.2))
    rw [hind_T, hj_eq, hx₁₃_eq, ← ih hP₁ hx₁, ← ih hP₃ hx₃, hind₁, hind₃]; ring

/-- Every vertex $T \in V(P)$ of a centered path $P \in \mathrm{Paths}_n$ lies at coordinate
$\mathrm{ind}(T)$. -/
theorem hasVertexAt_ind_of_mem_rvPosPaths {n : ℕ} {P : CenteredPath (PlaneTernaryTree ℤ)}
    (hP : P ∈ rvPosPaths n) {T : PlaneTernaryTree ℤ} (hT : T ∈ P.vertexSet) :
    P.hasVertexAt T.ind T := by
  rcases CenteredPath.mem_vertexSet_iff_exists_hasVertexAt.mp hT with ⟨j, hj⟩
  rwa [ind_eq_of_mem_rvPosPaths_hasVertexAt hP hj]

/-- Every vertex $T \in V(P)$ of a centered path $P \in \mathrm{Paths}_n$ satisfies
$\mathrm{rad}(P) = \mathrm{rad}(T)$. -/
theorem rad_eq_of_mem_rvPosPaths {n : ℕ} {P : CenteredPath (PlaneTernaryTree ℤ)}
    (hP : P ∈ rvPosPaths n) {T : PlaneTernaryTree ℤ} (hT : T ∈ P.vertexSet) :
    (P.rad : ℤ) = T.rad := by
  induction n generalizing P T with
  | zero =>
    rw [rvPosPaths_zero, Finset.mem_singleton] at hP; subst hP
    rw [CenteredPath.singleton_vertexSet, Finset.mem_singleton] at hT; subst hT; rfl
  | succ n ih =>
    rcases mem_rvPosPaths_succ_iff.mp hP with
      ⟨P₁, hP₁, P₃, hP₃, k, hk, T₂, hT₂, m, hm, rfl⟩
    rw [CenteredPath.map_rad]
    rw [CenteredPath.map_vertexSet, Finset.mem_map] at hT
    rcases hT with ⟨⟨⟨T₁, T₃⟩, y⟩, houter_mem, rfl⟩
    have hp := CenteredPath.prod_vertexSet_subset_product
      (P₁.prod P₃ k hk) (rangePath T₂) m hm houter_mem
    rw [Finset.mem_product, rangePath_vertexSet] at hp
    rcases hp with ⟨hinner_mem, hy_idx⟩
    have hinner_sub := CenteredPath.prod_vertexSet_subset_product P₁ P₃ k hk hinner_mem
    rw [Finset.mem_product] at hinner_sub
    have hx₁ : P₁.hasVertexAt T₁.ind T₁ := hasVertexAt_ind_of_mem_rvPosPaths hP₁ hinner_sub.1
    have hx₃ : P₃.hasVertexAt T₃.ind T₃ := hasVertexAt_ind_of_mem_rvPosPaths hP₃ hinner_sub.2
    have hrad_inner : ((P₁.prod P₃ k hk).rad : ℤ) = radPair T₁ T₃ := by
      rw [CenteredPath.prod_rad_eq_rho hx₁ hx₃ hinner_mem, ih hP₁ hinner_sub.1,
        ih hP₃ hinner_sub.2, radPair_def]
    rcases CenteredPath.mem_vertexSet_iff_exists_hasVertexAt.mp hinner_mem with ⟨x₁₃, hx₁₃⟩
    rw [CenteredPath.prod_hasVertexAt_eq_add hx₁ hx₃ hx₁₃] at hx₁₃
    have hnn : 0 ≤ T₂.val := val_nonneg_of_mem_rvTwoPrimeSet hT₂
    have hrad_outer := CenteredPath.prod_rad_eq_rho hx₁₃
      (rangePath_hasVertexAt_iff.mpr ⟨hy_idx, rfl⟩) houter_mem
    rw [hrad_inner, rangePath_rad, Int.toNat_of_nonneg hnn, ← tau_of_nonneg hnn] at hrad_outer
    rw [hrad_outer, nodeEmb_apply, rad_node, show T₁.val + T₃.val + y - T₁.val - T₃.val = y by ring]

/-- The central vertex $P(0)$ of every centered path $P \in \mathrm{Paths}_n$ has root value
$2^{n + 1}$. -/
theorem val_centralVertex_of_mem_rvPosPaths {n : ℕ} {P : CenteredPath (PlaneTernaryTree ℤ)}
    (hP : P ∈ rvPosPaths n) :
    (P.centralVertex (even_rad_of_mem_rvPosPaths hP)).val = 2 ^ (n + 1) := by
  set C := P.centralVertex (even_rad_of_mem_rvPosPaths hP)
  have h0 : P.hasVertexAt 0 C := P.hasVertexAt_zero_centralVertex (even_rad_of_mem_rvPosPaths hP)
  have hind0 : C.ind = 0 := ind_eq_of_mem_rvPosPaths_hasVertexAt hP h0
  have hmem : C ∈ rvTwoSet n :=
    rvTwoPosSet_subset_rvTwoSet n
      (mem_rvTwoPosSet_of_mem_rvPosPaths hP (CenteredPath.hasVertexAt_imp_mem_vertexSet h0))
  rw [ind_of_mem_rvTwoSet hmem] at hind0
  omega

private lemma exists_mem_rvPosPaths_of_mem_sdiff {n : ℕ} {T : PlaneTernaryTree ℤ}
    (hT : T ∈ rvTwoPosSet n \ rvTwoPrimeSet n) :
    ∃ P ∈ rvPosPaths n, T ∈ P.vertexSet := by
  have hPos : T ∈ rvTwoPosSet n := Finset.sdiff_subset hT
  rwa [← biUnion_rvPosPaths_vertexSet n, Finset.mem_biUnion] at hPos

private lemma reflected_ind_mem_indexSet_of_mem_sdiff {n : ℕ} {T : PlaneTernaryTree ℤ}
    (hT : T ∈ rvTwoPosSet n \ rvTwoPrimeSet n) {P : CenteredPath (PlaneTernaryTree ℤ)}
    (hP : P ∈ rvPosPaths n) (hmem : T ∈ P.vertexSet) :
    -2 ^ (n + 2) - 2 - T.ind ∈ CenteredPath.indexSet P.rad := by
  rcases Finset.mem_sdiff.mp hT with ⟨hPos, hNotPrime⟩
  have hlt_max : T.val < max (T.rad - 2 ^ (n + 1)) 0 := by
    by_contra hge
    exact hNotPrime (mem_rvTwoPrimeSet_iff.mpr ⟨hPos, not_lt.mp hge⟩)
  have hIndMem : T.ind ∈ CenteredPath.indexSet P.rad :=
    CenteredPath.hasVertexAt_imp_mem_indexSet (hasVertexAt_ind_of_mem_rvPosPaths hP hmem)
  rw [CenteredPath.mem_indexSet_iff] at hIndMem ⊢
  rcases hIndMem with ⟨hlo, hhi, hEvenSum⟩
  have hrad : (P.rad : ℤ) = T.rad := rad_eq_of_mem_rvPosPaths hP hmem
  have hEvenRad : Even (P.rad : ℤ) := by
    rw [Int.even_natCast]; exact even_rad_of_mem_rvPosPaths hP
  have hind : T.ind = T.val - 2 ^ (n + 1) :=
    ind_of_mem_rvTwoSet (rvTwoPosSet_subset_rvTwoSet n hPos)
  have hpow : (2 : ℤ) ^ (n + 2) = 2 * (2 : ℤ) ^ (n + 1) := by ring
  have hpow_pos : 0 < (2 : ℤ) ^ (n + 1) := by positivity
  rcases hEvenSum with ⟨a, ha⟩
  rcases hEvenRad with ⟨b, hb⟩
  exact ⟨by omega, by omega, ⟨-(2 : ℤ) ^ (n + 1) - 1 - a + 2 * b, by omega⟩⟩

private lemma exists_reflected_vertex_of_mem_sdiff {n : ℕ} {T : PlaneTernaryTree ℤ}
    (hT : T ∈ rvTwoPosSet n \ rvTwoPrimeSet n) :
    ∃ T' : PlaneTernaryTree ℤ,
      ∃ P ∈ rvPosPaths n, T ∈ P.vertexSet ∧ P.hasVertexAt (-2 ^ (n + 2) - 2 - T.ind) T' := by
  rcases exists_mem_rvPosPaths_of_mem_sdiff hT with ⟨P, hP, hmem⟩
  rcases CenteredPath.exists_hasVertexAt_of_mem_indexSet
    (reflected_ind_mem_indexSet_of_mem_sdiff hT hP hmem) with ⟨T', hT'⟩
  exact ⟨T', P, hP, hmem, hT'⟩

/-- The path-reflection involution $\iota$ on $\mathrm{RV}_{n;2}^+ \setminus \mathrm{RV}_{n;2}'$,
sending a tree $T = P(x)$ on its unique path $P \in \mathrm{Paths}_n$ to the reflected vertex
$P(-2^{n + 2} - 2 - x)$, and acting as the identity outside
$\mathrm{RV}_{n;2}^+ \setminus \mathrm{RV}_{n;2}'$. -/
noncomputable def iotaPos (n : ℕ) (T : PlaneTernaryTree ℤ) : PlaneTernaryTree ℤ :=
  if hT : T ∈ rvTwoPosSet n \ rvTwoPrimeSet n then
    (exists_reflected_vertex_of_mem_sdiff hT).choose
  else
    T

/-- Outside $\mathrm{RV}_{n;2}^+ \setminus \mathrm{RV}_{n;2}'$, `iotaPos n` acts as the identity. -/
theorem iotaPos_of_not_mem_sdiff {n : ℕ} {T : PlaneTernaryTree ℤ}
    (hT : T ∉ rvTwoPosSet n \ rvTwoPrimeSet n) : iotaPos n T = T := by
  simp [iotaPos, hT]

/-- For $T \in \mathrm{RV}_{n;2}^+ \setminus \mathrm{RV}_{n;2}'$ lying on $P \in \mathrm{Paths}_n$,
`iotaPos n T` is the vertex of $P$ at centered index $-2^{n + 2} - 2 - \mathrm{ind}(T)$. -/
theorem hasVertexAt_iotaPos_of_mem_sdiff {n : ℕ} {T : PlaneTernaryTree ℤ}
    (hT : T ∈ rvTwoPosSet n \ rvTwoPrimeSet n) {P : CenteredPath (PlaneTernaryTree ℤ)}
    (hP : P ∈ rvPosPaths n) (hmem : T ∈ P.vertexSet) :
    P.hasVertexAt (-2 ^ (n + 2) - 2 - T.ind) (iotaPos n T) := by
  rcases (exists_reflected_vertex_of_mem_sdiff hT).choose_spec with ⟨Q, hQ, hmemQ, hVertQ⟩
  have hPQ : P = Q := by
    by_contra hne
    exact Finset.disjoint_left.mp
      (pairwiseDisjoint_rvPosPaths_vertexSet n hP hQ hne) hmem hmemQ
  subst hPQ
  simpa only [iotaPos, hT, ↓reduceDIte] using hVertQ

/-- Canonical characterization of `iotaPos n T` on
$\mathrm{RV}_{n;2}^+ \setminus \mathrm{RV}_{n;2}'$. -/
theorem iotaPos_eq_iff_of_mem_sdiff {n : ℕ} {T T' : PlaneTernaryTree ℤ}
    (hT : T ∈ rvTwoPosSet n \ rvTwoPrimeSet n) :
    iotaPos n T = T' ↔
      ∃ P ∈ rvPosPaths n, T ∈ P.vertexSet ∧ P.hasVertexAt (-2 ^ (n + 2) - 2 - T.ind) T' := by
  constructor
  · rintro rfl
    rcases exists_mem_rvPosPaths_of_mem_sdiff hT with ⟨P, hP, hmem⟩
    exact ⟨P, hP, hmem, hasVertexAt_iotaPos_of_mem_sdiff hT hP hmem⟩
  · rintro ⟨P, hP, hmem, hVert⟩
    exact CenteredPath.hasVertexAt_unique_val
      (hasVertexAt_iotaPos_of_mem_sdiff hT hP hmem) hVert

/-- Root-value reflection formula for `iotaPos`: for
$T \in \mathrm{RV}_{n;2}^+ \setminus \mathrm{RV}_{n;2}'$,
$\mathrm{val}(\iota(T)) = -\mathrm{val}(T) - 2$. -/
theorem val_iotaPos {n : ℕ} {T : PlaneTernaryTree ℤ}
    (hT : T ∈ rvTwoPosSet n \ rvTwoPrimeSet n) :
    (iotaPos n T).val = -T.val - 2 := by
  have hindT : T.ind = T.val - 2 ^ (n + 1) :=
    ind_of_mem_rvTwoSet (rvTwoPosSet_subset_rvTwoSet n (Finset.sdiff_subset hT))
  rcases exists_mem_rvPosPaths_of_mem_sdiff hT with ⟨P, hP, hmem⟩
  have hVert := hasVertexAt_iotaPos_of_mem_sdiff hT hP hmem
  have hind_iota : (iotaPos n T).ind = -2 ^ (n + 2) - 2 - T.ind :=
    ind_eq_of_mem_rvPosPaths_hasVertexAt hP hVert
  have hmem_iota : iotaPos n T ∈ rvTwoSet n :=
    rvTwoPosSet_subset_rvTwoSet n
      (mem_rvTwoPosSet_of_mem_rvPosPaths hP (CenteredPath.hasVertexAt_imp_mem_vertexSet hVert))
  rw [ind_of_mem_rvTwoSet hmem_iota, hindT] at hind_iota
  have hpow : (2 : ℤ) ^ (n + 2) = 2 * (2 : ℤ) ^ (n + 1) := by ring
  omega

/-- `iotaPos` preserves tree radius on $\mathrm{RV}_{n;2}^+ \setminus \mathrm{RV}_{n;2}'$. -/
theorem rad_iotaPos {n : ℕ} {T : PlaneTernaryTree ℤ}
    (hT : T ∈ rvTwoPosSet n \ rvTwoPrimeSet n) :
    (iotaPos n T).rad = T.rad := by
  rcases exists_mem_rvPosPaths_of_mem_sdiff hT with ⟨P, hP, hmem⟩
  have hVert := hasVertexAt_iotaPos_of_mem_sdiff hT hP hmem
  rw [← rad_eq_of_mem_rvPosPaths hP (CenteredPath.hasVertexAt_imp_mem_vertexSet hVert),
    rad_eq_of_mem_rvPosPaths hP hmem]

/-- `iotaPos` maps $\mathrm{RV}_{n;2}^+ \setminus \mathrm{RV}_{n;2}'$ into itself. -/
theorem iotaPos_mem_sdiff {n : ℕ} {T : PlaneTernaryTree ℤ}
    (hT : T ∈ rvTwoPosSet n \ rvTwoPrimeSet n) :
    iotaPos n T ∈ rvTwoPosSet n \ rvTwoPrimeSet n := by
  have hindT : T.ind = T.val - 2 ^ (n + 1) :=
    ind_of_mem_rvTwoSet (rvTwoPosSet_subset_rvTwoSet n (Finset.sdiff_subset hT))
  rcases exists_mem_rvPosPaths_of_mem_sdiff hT with ⟨P, hP, hmem⟩
  have hVert := hasVertexAt_iotaPos_of_mem_sdiff hT hP hmem
  have hPos_iota : iotaPos n T ∈ rvTwoPosSet n :=
    mem_rvTwoPosSet_of_mem_rvPosPaths hP (CenteredPath.hasVertexAt_imp_mem_vertexSet hVert)
  have hlo : -(P.rad : ℤ) ≤ T.ind :=
    (CenteredPath.mem_indexSet_iff.mp
      (CenteredPath.hasVertexAt_imp_mem_indexSet
        (hasVertexAt_ind_of_mem_rvPosPaths hP hmem))).1
  have hradP : (P.rad : ℤ) = T.rad := rad_eq_of_mem_rvPosPaths hP hmem
  rw [Finset.mem_sdiff, mem_rvTwoPrimeSet_iff, val_iotaPos hT, rad_iotaPos hT]
  exact ⟨hPos_iota, fun ⟨_, hge⟩ ↦ by omega⟩

/-- `iotaPos n` is a global involution on `PlaneTernaryTree ℤ`. -/
@[simp]
theorem iotaPos_iotaPos (n : ℕ) (T : PlaneTernaryTree ℤ) : iotaPos n (iotaPos n T) = T := by
  by_cases hT : T ∈ rvTwoPosSet n \ rvTwoPrimeSet n
  · rcases exists_mem_rvPosPaths_of_mem_sdiff hT with ⟨P, hP, hmem⟩
    have hVert₁ := hasVertexAt_iotaPos_of_mem_sdiff hT hP hmem
    have hVert₂ := hasVertexAt_iotaPos_of_mem_sdiff (iotaPos_mem_sdiff hT) hP
      (CenteredPath.hasVertexAt_imp_mem_vertexSet hVert₁)
    rw [ind_eq_of_mem_rvPosPaths_hasVertexAt hP hVert₁,
      show -2 ^ (n + 2) - 2 - (-2 ^ (n + 2) - 2 - T.ind) = T.ind by ring] at hVert₂
    exact CenteredPath.hasVertexAt_unique_val hVert₂ (hasVertexAt_ind_of_mem_rvPosPaths hP hmem)
  · rw [iotaPos_of_not_mem_sdiff hT, iotaPos_of_not_mem_sdiff hT]

/-- `iotaPos` preserves $\tau(\mathrm{val}(T))$ on
$\mathrm{RV}_{n;2}^+ \setminus \mathrm{RV}_{n;2}'$. -/
theorem tau_val_iotaPos {n : ℕ} {T : PlaneTernaryTree ℤ}
    (hT : T ∈ rvTwoPosSet n \ rvTwoPrimeSet n) :
    tau (iotaPos n T).val = tau T.val := by
  rw [val_iotaPos hT, tau_neg_sub_two]

/-- `iotaPos` negates $\mathrm{sgn}(\mathrm{val}(T) + 1)$ on
$\mathrm{RV}_{n;2}^+ \setminus \mathrm{RV}_{n;2}'$. -/
theorem sign_val_add_one_iotaPos {n : ℕ} {T : PlaneTernaryTree ℤ}
    (hT : T ∈ rvTwoPosSet n \ rvTwoPrimeSet n) :
    Int.sign ((iotaPos n T).val + 1) = -Int.sign (T.val + 1) := by
  rw [val_iotaPos hT, show -T.val - 2 + 1 = -(T.val + 1) by ring, Int.sign_neg]

/-- `iotaPos` has no fixed points on $\mathrm{RV}_{n;2}^+ \setminus \mathrm{RV}_{n;2}'$. -/
theorem iotaPos_ne_self {n : ℕ} {T : PlaneTernaryTree ℤ}
    (hT : T ∈ rvTwoPosSet n \ rvTwoPrimeSet n) :
    iotaPos n T ≠ T := by
  intro hEq
  have hv := val_iotaPos hT
  rw [hEq] at hv
  exact (mem_rvTwoSet_iff.mp (rvTwoPosSet_subset_rvTwoSet n
    (Finset.sdiff_subset hT))).1.val_ne_neg_one (by omega)

/-- Intended-domain non-vacuity check: at height `2`, the complement
$\mathrm{RV}_{2;2}^+ \setminus \mathrm{RV}_{2;2}'$ is nonempty (containing a tree of root value
`-2`). -/
theorem nonempty_rvTwoPosSet_sdiff_rvTwoPrimeSet_two :
    (rvTwoPosSet 2 \ rvTwoPrimeSet 2).Nonempty := by
  let Tmin₁ : PlaneTernaryTree ℤ := .node 2 (.leaf 2) (.leaf 2) (.leaf 2)
  have hTmin₁ : Tmin₁ ∈ rvTwoPosSet 1 := by
    rw [mem_rvTwoPosSet_succ_node_iff]
    refine ⟨by simp, mem_rvTwoPrimeSet_iff.mpr ⟨by simp, by simp⟩, by simp, ?_⟩
    rw [val_leaf, CenteredPath.mem_indexSet_iff]
    exact ⟨by omega, by omega, ⟨0, by omega⟩⟩
  have hmax₁ : maxRVTree 1 ∈ rvTwoPrimeSet 1 :=
    mem_rvTwoPrimeSet_iff.mpr ⟨maxRVTree_mem_rvTwoPosSet 1, by simp⟩
  let Tneg : PlaneTernaryTree ℤ := .node (-2) Tmin₁ (maxRVTree 1) Tmin₁
  refine ⟨Tneg, Finset.mem_sdiff.mpr ⟨?_, ?_⟩⟩
  · rw [mem_rvTwoPosSet_succ_node_iff]
    refine ⟨hTmin₁, hmax₁, hTmin₁, ?_⟩
    rw [val_maxRVTree, show (-2 : ℤ) - Tmin₁.val - Tmin₁.val = -6 by rfl,
      CenteredPath.mem_indexSet_iff]
    exact ⟨by omega, by omega, ⟨0, by omega⟩⟩
  · rw [mem_rvTwoPrimeSet_iff]
    rintro ⟨-, hge⟩
    have hv : Tneg.val = -2 := rfl
    omega

end PartitionAndIota

section TreeSumE

/-- The signed combinatorial tree sum
$E(n) = \sum_{T \in \mathrm{RV}_{n;2}} \mathrm{sgn}(T) \tilde{h}_{\mathrm{val}(T)}$ in
$\tilde{\mathrm{CH}}_2$. -/
noncomputable def treeSumE (n : ℕ) : TildeCH2 :=
  ∑ T ∈ rvTwoSet n, T.sgn • TildeCH2.tildeH T.val

/-- Definitional expansion of `PlaneTernaryTree.treeSumE`. -/
theorem treeSumE_def (n : ℕ) :
    treeSumE n = ∑ T ∈ rvTwoSet n, T.sgn • TildeCH2.tildeH T.val := by rfl

@[simp]
theorem treeSumE_zero : treeSumE 0 = TildeCH2.tildeH 2 := by
  simp [treeSumE_def]

end TreeSumE

end PlaneTernaryTree

end Papers.arxiv_2602_12494

end
