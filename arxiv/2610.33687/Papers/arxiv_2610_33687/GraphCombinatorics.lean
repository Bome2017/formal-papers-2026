module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Wangjun Yuan, "Limiting moments of sample
covariance matrices from large fold tensor vectors", arXiv:2610.33687 (v1),
https://arxiv.org/abs/2610.33687. Original paper copyright (c) 2026 Wangjun Yuan, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section
5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/
public import Papers.arxiv_2610_33687.MomentGraphReduction
public import TauCeti.Combinatorics.NoncrossingPartition.Catalan

import TauCeti.Combinatorics.Enumerative.Catalan
import TauCeti.Combinatorics.NoncrossingPartition.Narayana

/-!
# Sample Covariance Matrices from Large Fold Tensor Vectors: Non-Crossing Combinatorics

Non-crossing sequence characterization of $\mathcal{C}_{s,p}^{(1)}$, uniqueness of the
leading-order tree $i_0$, edge-imbalance dichotomy, gluing bijection from partitions of
$[p + 1 - s]$ onto balanced moment graphs, block deletion closure in $\mathcal{C}_{s,p}^{(1)}$,
and Narayana/Catalan enumerations.

## Main declarations
- `not_isLeadingTreeMomentGraph_of_isCrossingSeq`,
  `existsUnique_leadingTree_of_isNoncrossingSeq`,
  `subsingleton_leadingTree_of_mem_canonicalSeqFinset`,
  `mem_leadingCanonicalSeqFinset_iff_isNoncrossingSeq`,
  `bounds_of_mem_leadingCanonicalSeqFinset`: non-crossing characterization and
  uniqueness of leading-order tree moment graphs.
- `dichotomy_of_isNoncrossingSeq`,
  `dichotomy_of_mem_leadingCanonicalSeqFinset`: edge-imbalance dichotomy
  for canonical non-crossing sequences.
- `exists_consecutive_block_of_mem_leadingCanonicalSeqFinset`,
  `deleteBlock_mem_leadingCanonicalSeqFinset`: interior consecutive-block
  existence and deletion closure in $\mathcal{C}_{s,p}^{(1)}$.
- `uniqueLeadingTreeSeq`, `gluingPartitionEquivBalancedSeq`,
  `filter_isBalancedMomentGraph_eq_empty_of_gt`: gluing bijection for balanced
  moment graphs.
- `canonicalNoncrossingSeqEquiv`,
  `leadingCanonicalSeqEquivNoncrossingPartition`,
  `mul_card_leadingCanonicalSeqFinset_eq`,
  `card_leadingCanonicalSeqFinset_eq_real`,
  `sum_card_leadingCanonicalSeqFinset_eq_catalan`,
  `sum_card_leadingCanonicalSeqFinset_le_four_pow`: Narayana and Catalan counts
  for $\mathcal{C}_{s,p}^{(1)}$.

## Source correspondence
- `Limiting_moments_20261024_arXiv.tex` (`arXiv:2610.33687v1`):
  - Section 2.2: `\label{lem-Bai}`,
    `\label{lem-gluing-bijection}`.
  - Section 3: `\label{prop-Sn-recursion}`, part 1.

## Formalization notes
None.
-/

public section

open Finset ProbabilityTheory

namespace Papers.arxiv_2610_33687

section NoncrossingAndGluing

private lemma exists_Ico_ne_succ {c : ℕ → Bool} {a b : ℕ} (hab : a ≤ b) (hne : c a ≠ c b) :
    ∃ k ∈ Finset.Ico a b, c k ≠ c (k + 1) := by
  induction b with
  | zero => obtain rfl : a = 0 := by omega
            exact absurd rfl hne
  | succ b ih =>
    rcases eq_or_lt_of_le hab with rfl | hlt
    · exact absurd rfl hne
    · by_cases hcb : c a = c b
      · exact ⟨b, Finset.mem_Ico.mpr ⟨Nat.le_of_lt_succ hlt, Nat.lt_succ_self b⟩, hcb ▸ hne⟩
      · obtain ⟨k, hk, hkne⟩ := ih (Nat.le_of_lt_succ hlt) hcb
        exact ⟨k, Finset.mem_Ico.mpr ⟨(Finset.mem_Ico.mp hk).1,
          (Finset.mem_Ico.mp hk).2.trans (Nat.lt_succ_self b)⟩, hkne⟩

/-- A crossing sequence $\alpha$ admits no leading-order tree moment graph
$g(i, \alpha) \in \Delta_0^{(1)}(p; \alpha)$. -/
theorem not_isLeadingTreeMomentGraph_of_isCrossingSeq {p m n : ℕ} {i : Fin p → Fin n}
    {α : Fin p → Fin m} (hcr : IsCrossingSeq α) : ¬ IsLeadingTreeMomentGraph i α := by
  classical
  obtain ⟨j₁, j₂, j₃, j₄, h12, h23, h34, he13, hne12, he24⟩ := isCrossingSeq_iff.mp hcr
  have hp : 1 ≤ p := Nat.one_le_of_lt j₁.isLt
  rintro hlead
  obtain ⟨hbal, hup, hacyc⟩ := isLeadingTreeMomentGraph_iff.mp hlead
  let G := simplifiedGraph i α
  let V := ↥(Finset.univ.image α) ⊕ ↥(Finset.univ.image i)
  let inlV : Fin p → V := fun t ↦ Sum.inl ⟨α t, Finset.mem_image_of_mem α (Finset.mem_univ t)⟩
  let inrV : Fin p → V := fun t ↦ Sum.inr ⟨i t, Finset.mem_image_of_mem i (Finset.mem_univ t)⟩
  have hne_v : inlV j₁ ≠ inlV j₂ := fun h ↦ by
    injection h with h'; exact hne12 (congrArg Subtype.val h')
  have hn2 : ¬ G.IsEdgeReachable 2 (inlV j₁) (inlV j₂) :=
    SimpleGraph.isAcyclic_iff_pairwise_not_isEdgeReachable_two.mp hacyc hne_v
  rw [SimpleGraph.isEdgeReachable_two] at hn2; push Not at hn2
  obtain ⟨e, he⟩ := hn2
  let col : V → Bool := fun x ↦ decide ((G.deleteEdges {e}).Reachable (inlV j₁) x)
  have hcol_edge : ∀ {x y : V}, G.Adj x y → col x ≠ col y → s(x, y) = e := fun {x y} hxy hcol ↦ by
    by_contra hne_e
    have hadj' : (G.deleteEdges {e}).Adj x y := SimpleGraph.deleteEdges_adj.mpr ⟨hxy, hne_e⟩
    have hiff : (G.deleteEdges {e}).Reachable (inlV j₁) x ↔
        (G.deleteEdges {e}).Reachable (inlV j₁) y :=
      ⟨fun h ↦ h.trans hadj'.reachable, fun h ↦ h.trans hadj'.symm.reachable⟩
    exact hcol (by simp [col, hiff])
  let W : ℕ → V := fun k ↦
    if k % 2 = 0 then inlV ⟨(k / 2) % p, Nat.mod_lt _ hp⟩
    else inrV ⟨(k / 2) % p, Nat.mod_lt _ hp⟩
  have hW_per : ∀ k : ℕ, W (k + 2 * p) = W k := fun k ↦ by
    have hdiv : (k + 2 * p) / 2 = k / 2 + p := by omega
    have hmod2 : (k + 2 * p) % 2 = k % 2 := by omega
    simp [W, hmod2, hdiv, Nat.add_mod_right]
  have hW_rot : ∀ k : ℕ,
      (⟨(k + 1) % p, Nat.mod_lt _ hp⟩ : Fin p) = finRotate p ⟨k % p, Nat.mod_lt _ hp⟩ := by
    intro k; ext; rw [coe_finRotate_of_pos hp]; have hlt : k % p < p := Nat.mod_lt k hp; dsimp
    split_ifs with hlast
    · have hdm := Nat.div_add_mod k p
      have hdiv : p ∣ k + 1 := ⟨k / p + 1, by
        have hlast' : k % p = p - 1 := hlast
        have hmul : p * (k / p + 1) = p * (k / p) + p := by ring
        omega⟩
      exact Nat.mod_eq_zero_of_dvd hdiv
    · have hlt1 : k % p + 1 < p := by omega
      have h1m : 1 % p = 1 := Nat.mod_eq_of_lt (by omega)
      rw [Nat.add_mod k 1 p, h1m, Nat.mod_eq_of_lt hlt1]
  have hW_adj : ∀ k : ℕ, G.Adj (W k) (W (k + 1)) := fun k ↦ by
    by_cases hk2 : k % 2 = 0
    · have hk2' : (k + 1) % 2 ≠ 0 := by omega
      have hdiv : (k + 1) / 2 = k / 2 := by omega
      simp only [W, hk2, hk2', ↓reduceIte, hdiv]
      rw [simplifiedGraph_adj_inl_inr]; dsimp [inlV, inrV]
      have hpos : 0 < downEdgeMult i α (α ⟨(k / 2) % p, Nat.mod_lt _ hp⟩)
          (i ⟨(k / 2) % p, Nat.mod_lt _ hp⟩) := by
        rw [downEdgeMult_def, Finset.card_pos]
        exact ⟨⟨(k / 2) % p, Nat.mod_lt _ hp⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl, rfl⟩⟩
      omega
    · have hk2' : (k + 1) % 2 = 0 := by omega
      have hdiv : (k + 1) / 2 = k / 2 + 1 := by omega
      simp only [W, hk2, hk2', ↓reduceIte, hdiv, hW_rot (k / 2)]
      rw [simplifiedGraph_adj_inr_inl]; dsimp [inlV, inrV]
      have hpos : 0 < upEdgeMult i α (α (finRotate p ⟨(k / 2) % p, Nat.mod_lt _ hp⟩))
          (i ⟨(k / 2) % p, Nat.mod_lt _ hp⟩) := by
        rw [upEdgeMult_def, Finset.card_pos]
        exact ⟨⟨(k / 2) % p, Nat.mod_lt _ hp⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl, rfl⟩⟩
      omega
  have hW_even : ∀ t : Fin p, W (2 * (t : ℕ)) = inlV t := fun t ↦ by
    have hdiv : (2 * (t : ℕ)) / 2 = (t : ℕ) := by omega
    simp [W, hdiv, Nat.mod_eq_of_lt t.isLt]
  have hc1 : col (W (2 * (j₁ : ℕ))) = true := by rw [hW_even]; simp [col, SimpleGraph.Reachable.rfl]
  have hc2 : col (W (2 * (j₂ : ℕ))) = false := by rw [hW_even]; simp [col, he]
  have hc3 : col (W (2 * (j₃ : ℕ))) = true := by
    rw [hW_even, show inlV j₃ = inlV j₁ from congrArg Sum.inl (Subtype.ext he13.symm)]
    simp [col, SimpleGraph.Reachable.rfl]
  have hc4 : col (W (2 * (j₄ : ℕ))) = false := by
    rw [hW_even, show inlV j₄ = inlV j₂ from congrArg Sum.inl (Subtype.ext he24.symm)]
    simp [col, he]
  have hc5 : col (W (2 * (j₁ : ℕ) + 2 * p)) = true := by rw [hW_per]; exact hc1
  rw [Fin.lt_def] at h12 h23 h34
  obtain ⟨m₁, hm₁, hne₁⟩ := exists_Ico_ne_succ (c := fun k ↦ col (W k)) (a := 2 * (j₁ : ℕ))
    (b := 2 * (j₂ : ℕ)) (by omega) (by rw [hc1, hc2]; decide)
  obtain ⟨m₂, hm₂, hne₂⟩ := exists_Ico_ne_succ (c := fun k ↦ col (W k)) (a := 2 * (j₂ : ℕ))
    (b := 2 * (j₃ : ℕ)) (by omega) (by rw [hc2, hc3]; decide)
  obtain ⟨m₃, hm₃, hne₃⟩ := exists_Ico_ne_succ (c := fun k ↦ col (W k)) (a := 2 * (j₃ : ℕ))
    (b := 2 * (j₄ : ℕ)) (by omega) (by rw [hc3, hc4]; decide)
  obtain ⟨m₄, hm₄, hne₄⟩ := exists_Ico_ne_succ (c := fun k ↦ col (W k)) (a := 2 * (j₄ : ℕ))
    (b := 2 * (j₁ : ℕ) + 2 * p) (by omega) (by rw [hc4, hc5]; decide)
  rw [Finset.mem_Ico] at hm₁ hm₂ hm₃ hm₄
  have hmod_edge : ∀ k : ℕ, k < 2 * (j₁ : ℕ) + 2 * p → col (W k) ≠ col (W (k + 1)) →
      s(W (k % (2 * p)), W (k % (2 * p) + 1)) = e := by
    intro k hk hcm; have hj1_lt := j₁.isLt
    by_cases hlt : k < 2 * p
    · rw [Nat.mod_eq_of_lt hlt]; exact hcol_edge (hW_adj k) hcm
    · have hdiv : k / (2 * p) = 1 := Nat.div_eq_of_lt_le (by omega) (by omega)
      have hm_eq : k = k % (2 * p) + 2 * p := by
        have h := Nat.div_add_mod k (2 * p); rw [hdiv, mul_one] at h; omega
      have h1 : W k = W (k % (2 * p)) := by conv_lhs => rw [hm_eq, hW_per]
      have h2 : W (k + 1) = W (k % (2 * p) + 1) := by
        have hkp : k + 1 = (k % (2 * p) + 1) + 2 * p := by omega
        rw [hkp]; exact hW_per (k % (2 * p) + 1)
      rw [← h1, ← h2]; exact hcol_edge (hW_adj k) hcm
  let hits : Finset ℕ := (Finset.range (2 * p)).filter fun q ↦ s(W q, W (q + 1)) = e
  have hmem_hits : ∀ k : ℕ, k < 2 * (j₁ : ℕ) + 2 * p → col (W k) ≠ col (W (k + 1)) →
      k % (2 * p) ∈ hits := fun k hk hcm ↦
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt k (by omega)), hmod_edge k hk hcm⟩
  have h4le : 4 ≤ #hits := by
    let S4 : Finset ℕ := {m₁ % (2 * p), m₂ % (2 * p), m₃ % (2 * p), m₄ % (2 * p)}
    have hsub : S4 ⊆ hits := by
      intro x hx; simp only [S4, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact hmem_hits m₁ (by omega) hne₁
      · exact hmem_hits m₂ (by omega) hne₂
      · exact hmem_hits m₃ (by omega) hne₃
      · exact hmem_hits m₄ (by omega) hne₄
    have hmod_inj : ∀ {x y : ℕ}, 2 * (j₁ : ℕ) ≤ x → x < y → y < 2 * (j₁ : ℕ) + 2 * p →
        x % (2 * p) ≠ y % (2 * p) := by
      intro x y hx hxy hy heq; have hj1_lt := j₁.isLt
      have hdiv_lt : ∀ z, z < 4 * p → z / (2 * p) = 0 ∨ z / (2 * p) = 1 := fun z hz ↦ by
        rcases lt_or_ge z (2 * p) with h | h
        · left; exact Nat.div_eq_of_lt h
        · right; exact Nat.div_eq_of_lt_le (by omega) (by omega)
      have hx_div := Nat.div_add_mod x (2 * p); have hy_div := Nat.div_add_mod y (2 * p)
      rcases hdiv_lt x (by omega) with hqx | hqx <;> rcases hdiv_lt y (by omega) with hqy | hqy <;>
        rw [hqx] at hx_div <;> rw [hqy] at hy_div <;> omega
    have hcard4 : #S4 = 4 := by
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
        Finset.card_insert_of_notMem, Finset.card_singleton]
      · simp [hmod_inj (by omega) (by omega : m₃ < m₄) (by omega)]
      · simp [hmod_inj (by omega) (by omega : m₂ < m₃) (by omega),
          hmod_inj (by omega) (by omega : m₂ < m₄) (by omega)]
      · simp [hmod_inj (by omega) (by omega : m₁ < m₂) (by omega),
          hmod_inj (by omega) (by omega : m₁ < m₃) (by omega),
          hmod_inj (by omega) (by omega : m₁ < m₄) (by omega)]
    exact hcard4 ▸ Finset.card_le_card hsub
  have he_form : ∃ (a₀ : ↥(Finset.univ.image α)) (b₀ : ↥(Finset.univ.image i)),
      e = s(Sum.inl a₀, Sum.inr b₀) := by
    have he1 := (hcol_edge (hW_adj m₁) hne₁).symm; have hadj1 := hW_adj m₁
    rcases hW0 : W m₁ with a₀ | b₀ <;> rcases hW1 : W (m₁ + 1) with a₁ | b₁
    · rw [hW0, hW1] at hadj1; exact False.elim (simplifiedGraph_not_adj_inl_inl i α _ _ hadj1)
    · rw [hW0, hW1] at he1; exact ⟨a₀, b₁, he1⟩
    · rw [hW0, hW1] at he1; exact ⟨a₁, b₀, he1.trans Sym2.eq_swap⟩
    · rw [hW0, hW1] at hadj1; exact False.elim (simplifiedGraph_not_adj_inr_inr i α _ _ hadj1)
  obtain ⟨a₀, b₀, rfl⟩ := he_form
  have hhits_le : #hits ≤ downEdgeMult i α a₀.1 b₀.1 + upEdgeMult i α a₀.1 b₀.1 := by
    have hunion : hits = (hits.filter fun q ↦ q % 2 = 0) ∪ (hits.filter fun q ↦ q % 2 ≠ 0) :=
      (Finset.filter_union_filter_not_eq (fun q ↦ q % 2 = 0) hits).symm
    rw [hunion]; refine (Finset.card_union_le _ _).trans (Nat.add_le_add ?_ ?_)
    · rw [downEdgeMult_def]
      refine Finset.card_le_card_of_injOn (fun q ↦ (⟨(q / 2) % p, Nat.mod_lt _ hp⟩ : Fin p))
        (fun q hq ↦ ?_) (fun q₁ hq₁ q₂ hq₂ h ↦ ?_)
      · obtain ⟨hq_hit, hq2⟩ := Finset.mem_filter.mp hq
        obtain ⟨hq_lt, hsym⟩ := Finset.mem_filter.mp hq_hit
        have hq2' : (q + 1) % 2 ≠ 0 := by omega
        have hdiv : (q + 1) / 2 = q / 2 := by omega
        simp only [W, hq2, hq2', ↓reduceIte, hdiv, Sym2.eq_iff] at hsym
        rcases hsym with ⟨h1, h2⟩ | ⟨h1, _⟩
        · injection h1 with ha; injection h2 with hb
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            congrArg Subtype.val ha, congrArg Subtype.val hb⟩
        · cases h1
      · obtain ⟨hq₁_hit, _⟩ := Finset.mem_filter.mp hq₁
        obtain ⟨hq₂_hit, _⟩ := Finset.mem_filter.mp hq₂
        have hlt₁ := Finset.mem_range.mp (Finset.mem_filter.mp hq₁_hit).1
        have hlt₂ := Finset.mem_range.mp (Finset.mem_filter.mp hq₂_hit).1
        have hv := congrArg Fin.val h; dsimp at hv
        rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hv; omega
    · rw [upEdgeMult_def]
      refine Finset.card_le_card_of_injOn (fun q ↦ (⟨(q / 2) % p, Nat.mod_lt _ hp⟩ : Fin p))
        (fun q hq ↦ ?_) (fun q₁ hq₁ q₂ hq₂ h ↦ ?_)
      · obtain ⟨hq_hit, hq2⟩ := Finset.mem_filter.mp hq
        obtain ⟨hq_lt, hsym⟩ := Finset.mem_filter.mp hq_hit
        have hq2' : (q + 1) % 2 = 0 := by omega
        have hdiv : (q + 1) / 2 = q / 2 + 1 := by omega
        simp only [W, hq2, hq2', ↓reduceIte, hdiv, hW_rot (q / 2), Sym2.eq_iff] at hsym
        rcases hsym with ⟨h1, _⟩ | ⟨h1, h2⟩
        · cases h1
        · injection h1 with hb; injection h2 with ha
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            congrArg Subtype.val ha, congrArg Subtype.val hb⟩
      · obtain ⟨hq₁_hit, _⟩ := Finset.mem_filter.mp hq₁
        obtain ⟨hq₂_hit, _⟩ := Finset.mem_filter.mp hq₂
        have hlt₁ := Finset.mem_range.mp (Finset.mem_filter.mp hq₁_hit).1
        have hlt₂ := Finset.mem_range.mp (Finset.mem_filter.mp hq₂_hit).1
        have hv := congrArg Fin.val h; dsimp at hv
        rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hv; omega
  have heq_ab := (isBalancedMomentGraph_iff.mp hbal) a₀.1 b₀.1
  have hle_ab := hup a₀.1 b₀.1; omega

/-- Edge-imbalance dichotomy for canonical non-crossing sequences: either
$g(i, \alpha) \in \Delta^{(1)}(p; \alpha)$ or $|e_u(a, b) - e_d(a, b)| = 1$ for some $(a, b)$. -/
theorem dichotomy_of_isNoncrossingSeq {s r p : ℕ} (hs : 1 ≤ s) {α : Fin p → Fin s}
    (hα : α ∈ canonicalSeqFinset s p) (hnc : IsNoncrossingSeq α) (i : Fin p → Fin r) :
    IsBalancedMomentGraph i α ∨
      ∃ (a : Fin s) (b : Fin r), |(upEdgeMult i α a b : ℤ) - (downEdgeMult i α a b : ℤ)| = 1 := by
  induction s, hs using Nat.le_induction generalizing p with
  | base =>
    left; rw [isBalancedMomentGraph_iff]; intro a b; rw [upEdgeMult_def, downEdgeMult_def]
    congr 1; ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_congr_left_iff]
    intro _; exact ⟨fun _ ↦ Subsingleton.elim _ _, fun _ ↦ Subsingleton.elim _ _⟩
  | succ s hs ih =>
    obtain ⟨a, u, v, hu1, huv, hblock⟩ :=
      exists_interior_consecutive_block_of_isNoncrossingSeq (by omega) hα hnc
    let uPrev : Fin p := ⟨(u : ℕ) - 1, by omega⟩
    by_cases hiv : i v = i uPrev
    · have hcard := card_image_deleteBlockSeq_eq hα huv hblock
      have hcard' : #(Finset.univ.image (deleteBlockSeq u v α)) = s := by omega
      let α' : Fin (p - ((v : ℕ) + 1 - (u : ℕ))) → Fin s :=
        fun k ↦ Fin.cast hcard' (deleteBlockCanonicalSeq u v α k)
      have hα' : α' ∈ canonicalSeqFinset s _ :=
        mem_canonicalSeqFinset.mpr ((isCanonicalSeq_deleteBlockCanonicalSeq u v α).finCast hcard')
      have hnc' : IsNoncrossingSeq α' := by
        rw [isNoncrossingSeq_iff, isCrossingSeq_iff]
        rintro ⟨k₁, k₂, k₃, k₄, h12, h23, h34, he13, hne12, he24⟩
        exact (isNoncrossingSeq_iff.mp (hnc.deleteBlockCanonicalSeq u v)) <|
          isCrossingSeq_iff.mpr ⟨k₁, k₂, k₃, k₄, h12, h23, h34,
            (Fin.cast_injective hcard') he13, fun h ↦ hne12 (congrArg (Fin.cast hcard') h),
            (Fin.cast_injective hcard') he24⟩
      let emb : Fin s ↪ Fin (s + 1) :=
        (Fin.castOrderIso hcard'.symm).toEquiv.toEmbedding.trans
          (canonicalizeEmbedding (deleteBlockSeq u v α))
      have hemb_seq : embedSeq emb α' = deleteBlockSeq u v α := funext fun k ↦ by
        simp [embedSeq_apply, emb, α', deleteBlockCanonicalSeq_def]
      have hemb_ne : ∀ a' : Fin s, emb a' ≠ a := fun a' h ↦ by
        obtain ⟨k, rfl⟩ := (isCanonicalSeq_iff.mp (mem_canonicalSeqFinset.mp hα')).1 a'
        have hk : α (skipInterval u v k) = a :=
          (deleteBlockSeq_apply u v α k).symm.trans
            ((congrFun hemb_seq k).symm.trans ((embedSeq_apply emb α' k).trans h))
        exact skipInterval_notMem_Icc huv k (hblock ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩)
      have hmult_eq : ∀ (a' : Fin s) (b : Fin r),
          upEdgeMult (deleteBlockSeq u v i) α' a' b = upEdgeMult i α (emb a') b ∧
            downEdgeMult (deleteBlockSeq u v i) α' a' b = downEdgeMult i α (emb a') b := by
        intro a' b
        have hu_emb := upEdgeMult_embedSeq (Function.Embedding.refl (Fin r)) emb
          (deleteBlockSeq u v i) α' a' b
        have hd_emb := downEdgeMult_embedSeq (Function.Embedding.refl (Fin r)) emb
          (deleteBlockSeq u v i) α' a' b
        rw [embedSeq_refl, hemb_seq] at hu_emb hd_emb
        exact ⟨hu_emb.symm.trans (upEdgeMult_deleteBlockSeq_eq i α hu1 huv hblock (hemb_ne a')
          hiv b), hd_emb.symm.trans (downEdgeMult_deleteBlockSeq_eq i α huv hblock (hemb_ne a') b)⟩
      rcases ih hα' hnc' (deleteBlockSeq u v i) with hbal' | ⟨a', b, h1⟩
      · left; rw [isBalancedMomentGraph_iff]; intro c b
        rcases eq_or_ne c a with rfl | hca
        · have htel := upEdgeMult_sub_downEdgeMult_of_block_eq_Icc i α hu1 huv hblock b
          have hiv' : i ⟨(u : ℕ) - 1, by omega⟩ = i v := hiv.symm
          rw [hiv'] at htel; omega
        · have hc_mem : c ∈ Finset.univ.image (deleteBlockSeq u v α) := by
            rw [image_deleteBlockSeq_eq_erase hα huv hblock]
            exact Finset.mem_erase.mpr ⟨hca, Finset.mem_univ c⟩
          obtain ⟨k, hk⟩ := Finset.mem_image.mp hc_mem
          have hck : emb (α' k) = c :=
            (embedSeq_apply emb α' k).symm.trans ((congrFun hemb_seq k).trans hk.2)
          rw [← hck, ← (hmult_eq (α' k) b).1, ← (hmult_eq (α' k) b).2]
          exact (isBalancedMomentGraph_iff.mp hbal') (α' k) b
      · right; refine ⟨emb a', b, ?_⟩
        rw [← (hmult_eq a' b).1, ← (hmult_eq a' b).2]; exact h1
    · right; refine ⟨a, i uPrev, ?_⟩
      have htel := upEdgeMult_sub_downEdgeMult_of_block_eq_Icc i α hu1 huv hblock (i uPrev)
      have hne : i v ≠ i uPrev := hiv
      have h1 : (if i ⟨(u : ℕ) - 1, by omega⟩ = i uPrev then (1 : ℤ) else 0) = 1 :=
        ite_eq_left rfl
      have h2 : (if i v = i uPrev then (1 : ℤ) else 0) = 0 := ite_eq_right hne
      rw [h1, h2] at htel
      have habs : (upEdgeMult i α a (i uPrev) : ℤ) - (downEdgeMult i α a (i uPrev) : ℤ) = 1 := by
        linarith
      rw [habs]; norm_num

private theorem exists_isBalancedMomentGraph_initial_of_isNoncrossingSeq {s p : ℕ} (hs : 1 ≤ s)
    {α : Fin p → Fin s} (hα : α ∈ canonicalSeqFinset s p) (hnc : IsNoncrossingSeq α) :
    ∃ i₀ ∈ canonicalSeqFinset (p + 1 - s) p, IsBalancedMomentGraph i₀ α ∧
      ∀ {r : ℕ} (i : Fin p → Fin r), IsBalancedMomentGraph i α →
        ∀ t₁ t₂ : Fin p, i₀ t₁ = i₀ t₂ → i t₁ = i t₂ := by
  induction s, hs using Nat.le_induction generalizing p with
  | base =>
    have hp_sub : p + 1 - 1 = p := Nat.add_sub_cancel p 1
    let i₀ : Fin p → Fin (p + 1 - 1) := fun t ↦ Fin.cast hp_sub.symm t
    refine ⟨i₀, ?_, ?_, fun i _ t₁ t₂ h ↦ by rw [Fin.cast_injective hp_sub.symm h]⟩
    · refine mem_canonicalSeqFinset.mpr ((isCanonicalSeq_iff.mpr ⟨fun b ↦ ⟨Fin.cast hp_sub b, by
        simp [i₀]⟩, fun u ↦ ?_⟩))
      rcases Nat.eq_zero_or_pos (u : ℕ) with h0 | hpos
      · left; simp [i₀, h0]
      · right; refine ⟨⟨(u : ℕ) - 1, by omega⟩, Fin.lt_def.mpr (by dsimp; omega), ?_⟩
        simp only [i₀, Fin.val_cast]; omega
    · exact isBalancedMomentGraph_iff.mpr fun a b ↦ by
        rw [upEdgeMult_def, downEdgeMult_def]; congr 1; ext u
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_congr_left_iff]
        intro _; exact ⟨fun _ ↦ Subsingleton.elim _ _, fun _ ↦ Subsingleton.elim _ _⟩
  | succ s hs ih =>
    obtain ⟨a, u, v, hu1, huv, hblock⟩ :=
      exists_interior_consecutive_block_of_isNoncrossingSeq (by omega) hα hnc
    have huv_nat : (u : ℕ) ≤ (v : ℕ) := Fin.le_iff_val_le_val.mp huv
    let d : ℕ := (v : ℕ) + 1 - (u : ℕ); let q : ℕ := p - d
    have hcard := card_image_deleteBlockSeq_eq hα huv hblock
    have hcard' : #(Finset.univ.image (deleteBlockSeq u v α)) = s := by omega
    let α' : Fin q → Fin s := fun k ↦ Fin.cast hcard' (deleteBlockCanonicalSeq u v α k)
    have hα' : α' ∈ canonicalSeqFinset s q :=
      mem_canonicalSeqFinset.mpr ((isCanonicalSeq_deleteBlockCanonicalSeq u v α).finCast hcard')
    have hnc' : IsNoncrossingSeq α' := by
      rw [isNoncrossingSeq_iff, isCrossingSeq_iff]
      rintro ⟨k₁, k₂, k₃, k₄, h12, h23, h34, he13, hne12, he24⟩
      exact (isNoncrossingSeq_iff.mp (hnc.deleteBlockCanonicalSeq u v)) <|
        isCrossingSeq_iff.mpr ⟨k₁, k₂, k₃, k₄, h12, h23, h34,
          (Fin.cast_injective hcard') he13, fun h ↦ hne12 (congrArg (Fin.cast hcard') h),
          (Fin.cast_injective hcard') he24⟩
    have hsq : s ≤ q := le_of_mem_canonicalSeqFinset hα'
    let r' : ℕ := q + 1 - s
    obtain ⟨i₀', hi₀'_mem, hbal', hinit'⟩ := ih hα' hnc'
    have hq_ge_u : (u : ℕ) ≤ q := by have hq1 : 1 ≤ q := card_sub_interval_pos hu1 huv; omega
    have hr_eq : r' + (d - 1) = p + 1 - (s + 1) := by omega
    let rawSum : Fin p → Fin r' ⊕ Fin (d - 1) := fun t ↦
      if ht1 : (t : ℕ) < (u : ℕ) then Sum.inl (i₀' ⟨(t : ℕ), by omega⟩)
      else if ht2 : (t : ℕ) < (v : ℕ) then Sum.inr ⟨(t : ℕ) - (u : ℕ), by omega⟩
      else if ht3 : (t : ℕ) = (v : ℕ) then Sum.inl (i₀' ⟨(u : ℕ) - 1, by omega⟩)
      else Sum.inl (i₀' ⟨(t : ℕ) - d, by omega⟩)
    let rawFin : Fin p → Fin (r' + (d - 1)) := fun t ↦ finSumFinEquiv (rawSum t)
    have hraw_del : ∀ k : Fin q, rawSum (skipInterval u v k) = Sum.inl (i₀' k) := fun k ↦ by
      by_cases hku : (k : ℕ) < (u : ℕ)
      · have hval : (skipInterval u v k : ℕ) = (k : ℕ) := by simp [val_skipInterval, hku]
        have hfin : (⟨(skipInterval u v k : ℕ), by omega⟩ : Fin q) = k := Fin.ext hval
        have hku' : (skipInterval u v k : ℕ) < (u : ℕ) := hval ▸ hku
        dsimp [rawSum]; rw [dite_eq_left hku', hfin]
      · have hval : (skipInterval u v k : ℕ) = (k : ℕ) + d := by
          rw [val_skipInterval, ite_eq_right hku]
        have hn1 : ¬ (skipInterval u v k : ℕ) < (u : ℕ) := by omega
        have hn2 : ¬ (skipInterval u v k : ℕ) < (v : ℕ) := by omega
        have hn3 : (skipInterval u v k : ℕ) ≠ (v : ℕ) := by omega
        have hfin : (⟨(skipInterval u v k : ℕ) - d, by omega⟩ : Fin q) = k :=
          Fin.ext (by change (skipInterval u v k : ℕ) - d = (k : ℕ); omega)
        dsimp [rawSum]; rw [dite_eq_right hn1, dite_eq_right hn2, dite_eq_right hn3, hfin]
    have hraw_v : rawFin v = rawFin ⟨(u : ℕ) - 1, by omega⟩ := by
      have h1 : ¬ (v : ℕ) < (u : ℕ) := by omega
      have h2 : ¬ (v : ℕ) < (v : ℕ) := lt_irrefl _
      have h4 : (⟨(u : ℕ) - 1, by omega⟩ : Fin p).val < (u : ℕ) := Nat.sub_lt hu1 Nat.zero_lt_one
      have hL : rawSum v = Sum.inl (i₀' ⟨(u : ℕ) - 1, by omega⟩) := by
        dsimp [rawSum]; rw [dite_eq_right h1, dite_eq_right h2, dite_eq_left rfl]
      have hR : rawSum ⟨(u : ℕ) - 1, by omega⟩ = Sum.inl (i₀' ⟨(u : ℕ) - 1, by omega⟩) := by
        dsimp [rawSum]; exact dite_eq_left h4
      exact congrArg finSumFinEquiv (hL.trans hR.symm)
    have hsurj_raw : Function.Surjective rawFin := by
      intro y; rcases hsy : finSumFinEquiv.symm y with x | z
      · obtain ⟨k, rfl⟩ := (isCanonicalSeq_iff.mp (mem_canonicalSeqFinset.mp hi₀'_mem)).1 x
        refine ⟨skipInterval u v k, ?_⟩
        dsimp [rawFin]; rw [hraw_del k, ← hsy, finSumFinEquiv.apply_symm_apply]
      · let t : Fin p := ⟨(u : ℕ) + (z : ℕ), by omega⟩
        have ht1 : ¬ (t : ℕ) < (u : ℕ) := by dsimp [t]; omega
        have ht2 : (t : ℕ) < (v : ℕ) := by have := z.isLt; dsimp [t]; omega
        have hsub : (⟨(t : ℕ) - (u : ℕ), by omega⟩ : Fin (d - 1)) = z :=
          Fin.ext (by dsimp [t]; omega)
        refine ⟨t, ?_⟩; dsimp [rawFin, rawSum]
        rw [dite_eq_right ht1, dite_eq_left ht2, hsub, ← hsy, finSumFinEquiv.apply_symm_apply]
    have hcard_raw : #(Finset.univ.image rawFin) = p + 1 - (s + 1) := by
      have himg : Finset.univ.image rawFin = Finset.univ := Finset.eq_univ_of_forall fun y ↦ by
        obtain ⟨t, rfl⟩ := hsurj_raw y; exact Finset.mem_image_of_mem rawFin (Finset.mem_univ t)
      rw [himg, Finset.card_univ, Fintype.card_fin, hr_eq]
    let i₀ : Fin p → Fin (p + 1 - (s + 1)) := fun t ↦ Fin.cast hcard_raw (canonicalizeSeq rawFin t)
    have hi₀_mem : i₀ ∈ canonicalSeqFinset (p + 1 - (s + 1)) p :=
      mem_canonicalSeqFinset.mpr ((isCanonicalSeq_canonicalizeSeq rawFin).finCast hcard_raw)
    let emb : Fin s ↪ Fin (s + 1) :=
      (Fin.castOrderIso hcard'.symm).toEquiv.toEmbedding.trans
        (canonicalizeEmbedding (deleteBlockSeq u v α))
    have hemb_seq : embedSeq emb α' = deleteBlockSeq u v α := funext fun k ↦ by
      simp [embedSeq_apply, emb, α', deleteBlockCanonicalSeq_def]
    have hemb_ne : ∀ a' : Fin s, emb a' ≠ a := fun a' h ↦ by
      obtain ⟨k, rfl⟩ := (isCanonicalSeq_iff.mp (mem_canonicalSeqFinset.mp hα')).1 a'
      have hk : α (skipInterval u v k) = a :=
        (deleteBlockSeq_apply u v α k).symm.trans
          ((congrFun hemb_seq k).symm.trans ((embedSeq_apply emb α' k).trans h))
      exact skipInterval_notMem_Icc huv k (hblock ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩)
    have hbal_raw : IsBalancedMomentGraph rawFin α := by
      rw [isBalancedMomentGraph_iff]; intro c b
      rcases eq_or_ne c a with rfl | hca
      · have htel := upEdgeMult_sub_downEdgeMult_of_block_eq_Icc rawFin α hu1 huv hblock b
        rw [hraw_v] at htel; omega
      · have hc_mem : c ∈ Finset.univ.image (deleteBlockSeq u v α) := by
          rw [image_deleteBlockSeq_eq_erase hα huv hblock]
          exact Finset.mem_erase.mpr ⟨hca, Finset.mem_univ c⟩
        obtain ⟨k₀, hk₀⟩ := Finset.mem_image.mp hc_mem
        have hck₀ : emb (α' k₀) = c :=
          (embedSeq_apply emb α' k₀).symm.trans ((congrFun hemb_seq k₀).trans hk₀.2)
        rw [← upEdgeMult_deleteBlockSeq_eq rawFin α hu1 huv hblock hca hraw_v b,
          ← downEdgeMult_deleteBlockSeq_eq rawFin α huv hblock hca b, ← hck₀, ← hemb_seq]
        let ψ : Fin r' ↪ Fin (r' + (d - 1)) :=
          ⟨fun x ↦ finSumFinEquiv (Sum.inl x), fun x₁ x₂ h ↦
            Sum.inl.inj (finSumFinEquiv.injective h)⟩
        have hdel_eq : deleteBlockSeq u v rawFin = embedSeq ψ i₀' := funext fun k ↦ by
          rw [deleteBlockSeq_apply, embedSeq_apply]
          change finSumFinEquiv (rawSum (skipInterval u v k)) = finSumFinEquiv (Sum.inl (i₀' k))
          rw [hraw_del k]
        rw [hdel_eq]
        rcases hsurj_b : finSumFinEquiv.symm b with x | z
        · have hb_eq : b = ψ x := by
            change b = finSumFinEquiv (Sum.inl x)
            exact (finSumFinEquiv.apply_symm_apply b).symm.trans (congrArg finSumFinEquiv hsurj_b)
          rw [hb_eq, upEdgeMult_embedSeq, downEdgeMult_embedSeq]
          exact (isBalancedMomentGraph_iff.mp hbal') (α' k₀) x
        · have hb_not : b ∉ (Finset.univ : Finset (Fin r')).map ψ := by
            intro hmem; obtain ⟨x, -, hx⟩ := Finset.mem_map.mp hmem
            have h1 := congrArg finSumFinEquiv.symm hx
            rw [show ψ x = finSumFinEquiv (Sum.inl x) from rfl,
              finSumFinEquiv.symm_apply_apply, hsurj_b] at h1; cases h1
          rw [upEdgeMult_embedSeq_eq_zero_of_notMem ψ emb i₀' α' (Or.inr hb_not),
            downEdgeMult_embedSeq_eq_zero_of_notMem ψ emb i₀' α' (Or.inr hb_not)]
    have hbal_i₀ : IsBalancedMomentGraph i₀ α := by
      rw [isBalancedMomentGraph_iff]; intro c b'
      have hbal_can : IsBalancedMomentGraph (canonicalizeSeq rawFin) α :=
        isBalancedMomentGraph_canonicalizeSeq_iff rawFin α |>.mpr hbal_raw
      have h := (isBalancedMomentGraph_iff.mp hbal_can) c (Fin.cast hcard_raw.symm b')
      have hup_eq : upEdgeMult i₀ α c b' =
          upEdgeMult (canonicalizeSeq rawFin) α c (Fin.cast hcard_raw.symm b') := by
        simp [upEdgeMult_def, i₀, Fin.ext_iff]
      have hdn_eq : downEdgeMult i₀ α c b' =
          downEdgeMult (canonicalizeSeq rawFin) α c (Fin.cast hcard_raw.symm b') := by
        simp [downEdgeMult_def, i₀, Fin.ext_iff]
      rw [hup_eq, hdn_eq]; exact h
    refine ⟨i₀, hi₀_mem, hbal_i₀, fun {r} i hi_bal t₁ t₂ ht12 ↦ ?_⟩
    have hraw_eq : rawSum t₁ = rawSum t₂ := by
      have hcan_eq : canonicalizeSeq rawFin t₁ = canonicalizeSeq rawFin t₂ :=
        (Fin.cast_injective hcard_raw) ht12
      exact finSumFinEquiv.injective ((canonicalizeSeq_eq_iff rawFin t₁ t₂).mp hcan_eq)
    let uPrev : Fin p := ⟨(u : ℕ) - 1, by omega⟩
    have hiv : i v = i uPrev := by
      have htel := upEdgeMult_sub_downEdgeMult_of_block_eq_Icc i α hu1 huv hblock (i uPrev)
      have heq := (isBalancedMomentGraph_iff.mp hi_bal) a (i uPrev)
      by_contra hne; rw [ite_eq_left rfl, ite_eq_right hne] at htel; omega
    have hi_del_bal : IsBalancedMomentGraph (deleteBlockSeq u v i) α' := by
      rw [isBalancedMomentGraph_iff]; intro a' b
      have hu_emb : upEdgeMult (deleteBlockSeq u v i) (deleteBlockSeq u v α) (emb a') b =
          upEdgeMult (deleteBlockSeq u v i) α' a' b := by
        simpa [embedSeq_refl, hemb_seq] using upEdgeMult_embedSeq
          (Function.Embedding.refl (Fin r)) emb (deleteBlockSeq u v i) α' a' b
      have hd_emb : downEdgeMult (deleteBlockSeq u v i) (deleteBlockSeq u v α) (emb a') b =
          downEdgeMult (deleteBlockSeq u v i) α' a' b := by
        simpa [embedSeq_refl, hemb_seq] using downEdgeMult_embedSeq
          (Function.Embedding.refl (Fin r)) emb (deleteBlockSeq u v i) α' a' b
      rw [← hu_emb, ← hd_emb, upEdgeMult_deleteBlockSeq_eq i α hu1 huv hblock (hemb_ne a') hiv b,
        downEdgeMult_deleteBlockSeq_eq i α huv hblock (hemb_ne a') b]
      exact (isBalancedMomentGraph_iff.mp hi_bal) (emb a') b
    by_cases hmid₁ : (u : ℕ) ≤ (t₁ : ℕ) ∧ (t₁ : ℕ) < (v : ℕ)
    · have ht1_nl : ¬ (t₁ : ℕ) < (u : ℕ) := by omega
      have hsum₁ : rawSum t₁ = Sum.inr ⟨(t₁ : ℕ) - (u : ℕ), by omega⟩ := by
        dsimp [rawSum]; rw [dite_eq_right ht1_nl, dite_eq_left hmid₁.2]
      rw [hsum₁] at hraw_eq; dsimp [rawSum] at hraw_eq
      split_ifs at hraw_eq with ht2_u ht2_v ht2_eq
      injection hraw_eq with hz; have hvz := congrArg Fin.val hz; dsimp at hvz
      obtain rfl : t₁ = t₂ := Fin.ext (by omega); rfl
    · let rep : Fin p → Fin p := fun t ↦ if t = v then uPrev else t
      have hrep_raw : ∀ t : Fin p, rawSum (rep t) = rawSum t := fun t ↦ by
        dsimp [rep]; split_ifs with htv
        · subst htv; exact finSumFinEquiv.injective hraw_v.symm
        · rfl
      have hrep_i : ∀ t : Fin p, i (rep t) = i t := fun t ↦ by
        dsimp [rep]; split_ifs with htv
        · subst htv; exact hiv.symm
        · rfl
      have hnot_Icc₁ : rep t₁ ∉ Finset.Icc u v := by
        rw [Finset.mem_Icc, Fin.le_iff_val_le_val, Fin.le_iff_val_le_val]
        dsimp [rep]; split_ifs with htv
        · dsimp [uPrev]; omega
        · have hne : (t₁ : ℕ) ≠ (v : ℕ) := fun h ↦ htv (Fin.ext h); omega
      have hnot_mid₂ : ¬ ((u : ℕ) ≤ (t₂ : ℕ) ∧ (t₂ : ℕ) < (v : ℕ)) := by
        rintro ⟨hge, hlt⟩; have ht2_nl : ¬ (t₂ : ℕ) < (u : ℕ) := by omega
        have hsum₂ : rawSum t₂ = Sum.inr ⟨(t₂ : ℕ) - (u : ℕ), by omega⟩ := by
          dsimp [rawSum]; rw [dite_eq_right ht2_nl, dite_eq_left hlt]
        rw [hsum₂] at hraw_eq
        obtain ⟨k₁, hk₁⟩ := exists_skipInterval_eq_of_notMem_Icc huv hnot_Icc₁
        have hsum₁ : rawSum t₁ = Sum.inl (i₀' k₁) := by rw [← hrep_raw t₁, ← hk₁, hraw_del k₁]
        rw [hsum₁] at hraw_eq; cases hraw_eq
      have hnot_Icc₂ : rep t₂ ∉ Finset.Icc u v := by
        rw [Finset.mem_Icc, Fin.le_iff_val_le_val, Fin.le_iff_val_le_val]
        dsimp [rep]; split_ifs with htv
        · dsimp [uPrev]; omega
        · have hne : (t₂ : ℕ) ≠ (v : ℕ) := fun h ↦ htv (Fin.ext h); omega
      obtain ⟨k₁, hk₁⟩ := exists_skipInterval_eq_of_notMem_Icc huv hnot_Icc₁
      obtain ⟨k₂, hk₂⟩ := exists_skipInterval_eq_of_notMem_Icc huv hnot_Icc₂
      have hk_eq : i₀' k₁ = i₀' k₂ := by
        apply Sum.inl.inj
        rw [← hraw_del k₁, ← hraw_del k₂, hk₁, hk₂, hrep_raw, hrep_raw, hraw_eq]
      have hdel_i := hinit' (deleteBlockSeq u v i) hi_del_bal k₁ k₂ hk_eq
      rw [deleteBlockSeq_apply, deleteBlockSeq_apply, hk₁, hk₂, hrep_i, hrep_i] at hdel_i
      exact hdel_i

/-- Existence and uniqueness of a canonical leading-tree sequence
$i \in \mathcal{C}_{p+1-s, p}$ for any canonical non-crossing sequence
$\alpha \in \mathcal{C}_{s,p}$ with $1 \le s$. -/
theorem existsUnique_leadingTree_of_isNoncrossingSeq {s p : ℕ} (hs : 1 ≤ s)
    {α : Fin p → Fin s} (hα : α ∈ canonicalSeqFinset s p) (hnc : IsNoncrossingSeq α) :
    ∃! i : Fin p → Fin (p + 1 - s),
      i ∈ canonicalSeqFinset (p + 1 - s) p ∧ IsLeadingTreeMomentGraph i α := by
  have hsp : s ≤ p := le_of_mem_canonicalSeqFinset hα
  have hp : 1 ≤ p := hs.trans hsp
  obtain ⟨i₀, hi₀_mem, hbal₀, hinit⟩ :=
    exists_isBalancedMomentGraph_initial_of_isNoncrossingSeq hs hα hnc
  have hlead₀ : IsLeadingTreeMomentGraph i₀ α :=
    (isBalancedMomentGraph_and_vertex_sum_eq_iff_isLeadingTreeMomentGraph hp hα hi₀_mem).mp
      ⟨hbal₀, by omega⟩
  refine ⟨i₀, ⟨hi₀_mem, hlead₀⟩, fun i ⟨hi_mem, hlead⟩ ↦ ?_⟩
  have hbal : IsBalancedMomentGraph i α := (isLeadingTreeMomentGraph_iff.mp hlead).1
  have hsurj₀ : Function.Surjective i₀ :=
    (isCanonicalSeq_iff.mp (mem_canonicalSeqFinset.mp hi₀_mem)).1
  have hsurj : Function.Surjective i :=
    (isCanonicalSeq_iff.mp (mem_canonicalSeqFinset.mp hi_mem)).1
  let g : Fin (p + 1 - s) → Fin (p + 1 - s) := fun x ↦ i (hsurj₀ x).choose
  have hg_comp : ∀ t : Fin p, g (i₀ t) = i t := fun t ↦
    hinit i hbal (hsurj₀ (i₀ t)).choose t (hsurj₀ (i₀ t)).choose_spec
  have hg_surj : Function.Surjective g := fun y ↦ by
    obtain ⟨t, rfl⟩ := hsurj y; exact ⟨i₀ t, hg_comp t⟩
  have hg_bij : Function.Bijective g :=
    (Fintype.bijective_iff_surjective_and_card g).mpr ⟨hg_surj, rfl⟩
  exact (mem_canonicalSeqFinset.mp hi_mem).eq_of_eq_iff (mem_canonicalSeqFinset.mp hi₀_mem)
    fun t₁ t₂ ↦ ⟨fun h ↦ hg_bij.1 ((hg_comp t₁).trans (h.trans (hg_comp t₂).symm)),
      fun h ↦ hinit i hbal t₁ t₂ h⟩

/-- For any $1 \le s \le p$ and $\alpha \in \mathcal{C}_{s,p}$, there is at most one canonical
sequence $i \in \mathcal{C}_{p+1-s, p}$ with $g(i, \alpha) \in \Delta_0^{(1)}(p; \alpha)$. -/
theorem subsingleton_leadingTree_of_mem_canonicalSeqFinset {s p : ℕ} (hs : 1 ≤ s)
    {α : Fin p → Fin s} (hα : α ∈ canonicalSeqFinset s p) :
    ({i : Fin p → Fin (p + 1 - s) |
      i ∈ canonicalSeqFinset (p + 1 - s) p ∧ IsLeadingTreeMomentGraph i α} :
        Set _).Subsingleton := by
  by_cases hcr : IsCrossingSeq α
  · intro i hi; exact False.elim (not_isLeadingTreeMomentGraph_of_isCrossingSeq hcr hi.2)
  · obtain ⟨i₀, _, huniq⟩ :=
      existsUnique_leadingTree_of_isNoncrossingSeq hs hα (isNoncrossingSeq_iff.mpr hcr)
    exact fun i₁ hi₁ i₂ hi₂ ↦ (huniq i₁ hi₁).trans (huniq i₂ hi₂).symm

/-- Non-crossing characterization of $\mathcal{C}_{s,p}^{(1)}$ for $s \ge 1$:
$\alpha \in \mathcal{C}_{s,p}^{(1)}$ if and only if $\alpha \in \mathcal{C}_{s,p}$ and $\alpha$ is
non-crossing. -/
theorem mem_leadingCanonicalSeqFinset_iff_isNoncrossingSeq {s p : ℕ} (hs : 1 ≤ s)
    {α : Fin p → Fin s} :
    α ∈ leadingCanonicalSeqFinset s p ↔ α ∈ canonicalSeqFinset s p ∧ IsNoncrossingSeq α := by
  rw [mem_leadingCanonicalSeqFinset]
  refine ⟨fun ⟨hα, i, _, hlead⟩ ↦ ⟨hα, isNoncrossingSeq_iff.mpr fun hcr ↦
      not_isLeadingTreeMomentGraph_of_isCrossingSeq hcr hlead⟩,
    fun ⟨hα, hnc⟩ ↦ ⟨hα, let ⟨i₀, ⟨hi₀, hlead₀⟩, _⟩ :=
      existsUnique_leadingTree_of_isNoncrossingSeq hs hα hnc; ⟨i₀, hi₀, hlead₀⟩⟩⟩

/-- Membership $\alpha \in \mathcal{C}_{s,p}^{(1)}$ automatically entails $1 \le s \le p$ and
`IsNoncrossingSeq α`. -/
theorem bounds_of_mem_leadingCanonicalSeqFinset {s p : ℕ} {α : Fin p → Fin s}
    (hα : α ∈ leadingCanonicalSeqFinset s p) :
    1 ≤ s ∧ s ≤ p ∧ IsNoncrossingSeq α := by
  obtain ⟨hcan, i, hi_can, hlead⟩ := mem_leadingCanonicalSeqFinset.mp hα
  have hp : 1 ≤ p := by
    by_contra hp0; obtain rfl : p = 0 := by omega
    have hs0 : s = 0 := Nat.eq_zero_of_le_zero (le_of_mem_canonicalSeqFinset hcan)
    subst hs0; have h10 := le_of_mem_canonicalSeqFinset hi_can; omega
  have hs : 1 ≤ s := Nat.one_le_of_lt (α ⟨0, hp⟩).isLt
  exact ⟨hs, le_of_mem_canonicalSeqFinset hcan,
    ((mem_leadingCanonicalSeqFinset_iff_isNoncrossingSeq hs).mp hα).2⟩

/-- Edge-imbalance dichotomy stated directly for $\alpha \in \mathcal{C}_{s,p}^{(1)}$. -/
theorem dichotomy_of_mem_leadingCanonicalSeqFinset {s r p : ℕ} {α : Fin p → Fin s}
    (hα : α ∈ leadingCanonicalSeqFinset s p) (i : Fin p → Fin r) :
    IsBalancedMomentGraph i α ∨
      ∃ (a : Fin s) (b : Fin r),
        |(upEdgeMult i α a b : ℤ) - (downEdgeMult i α a b : ℤ)| = 1 := by
  obtain ⟨hs, _, hnc⟩ := bounds_of_mem_leadingCanonicalSeqFinset hα
  exact dichotomy_of_isNoncrossingSeq hs
    (leadingCanonicalSeqFinset_subset_canonicalSeqFinset s p hα) hnc i

/-- Existence of an interior consecutive occurrence block for $\alpha \in \mathcal{C}_{s,p}^{(1)}$
with $s \ge 2$. -/
theorem exists_consecutive_block_of_mem_leadingCanonicalSeqFinset {s p : ℕ} (hs : 2 ≤ s)
    {α : Fin p → Fin s} (hα : α ∈ leadingCanonicalSeqFinset s p) :
    ∃ (a : Fin s) (u v : Fin p),
      1 ≤ (u : ℕ) ∧ u ≤ v ∧ ({t : Fin p | α t = a} : Finset (Fin p)) = Finset.Icc u v :=
  exists_interior_consecutive_block_of_isNoncrossingSeq hs
    (leadingCanonicalSeqFinset_subset_canonicalSeqFinset s p hα)
    (bounds_of_mem_leadingCanonicalSeqFinset hα).2.2

/-- Deleting any consecutive block $\{t : \alpha_t = a\} = [u, v]$ from
$\alpha \in \mathcal{C}_{s,p}^{(1)}$ ($s \ge 2$) yields a canonical sequence in
$\mathcal{C}_{s-1, p-\deg_a(\alpha)}^{(1)}$. -/
theorem deleteBlock_mem_leadingCanonicalSeqFinset {s p : ℕ} (hs : 2 ≤ s)
    {α : Fin p → Fin s} (hα : α ∈ leadingCanonicalSeqFinset s p) {a : Fin s} {u v : Fin p}
    (huv : u ≤ v) (hblock : ({t : Fin p | α t = a} : Finset (Fin p)) = Finset.Icc u v) :
    (fun k : Fin (p - seqDeg a α) ↦
        Fin.cast (card_image_deleteBlockSeq_eq
          (leadingCanonicalSeqFinset_subset_canonicalSeqFinset s p hα) huv hblock)
          (deleteBlockCanonicalSeq u v α
            (Fin.cast (by rw [seqDeg_eq_of_filter_eq_Icc hblock]) k))) ∈
      leadingCanonicalSeqFinset (s - 1) (p - seqDeg a α) := by
  have hcan := leadingCanonicalSeqFinset_subset_canonicalSeqFinset s p hα
  have hnc := (bounds_of_mem_leadingCanonicalSeqFinset hα).2.2
  have hdeg := seqDeg_eq_of_filter_eq_Icc hblock
  rw [mem_leadingCanonicalSeqFinset_iff_isNoncrossingSeq (by omega)]
  have hcard := card_image_deleteBlockSeq_eq hcan huv hblock
  have hcan' : IsCanonicalSeq (fun k : Fin (p - seqDeg a α) ↦
      Fin.cast hcard (deleteBlockCanonicalSeq u v α (Fin.cast (by rw [hdeg]) k))) := by
    rw [isCanonicalSeq_iff]
    have hbase := isCanonicalSeq_iff.mp (isCanonicalSeq_deleteBlockCanonicalSeq u v α)
    refine ⟨fun b ↦ ?_, fun k ↦ ?_⟩
    · obtain ⟨k₀, hk₀⟩ := hbase.1 (Fin.cast hcard.symm b)
      exact ⟨Fin.cast (by rw [hdeg]) k₀, by simp [hk₀]⟩
    · rcases hbase.2 (Fin.cast (by rw [hdeg]) k) with h0 | ⟨k₀, hk₀, hle⟩
      · exact Or.inl h0
      · exact Or.inr ⟨Fin.cast (by rw [hdeg]) k₀, hk₀, hle⟩
  refine ⟨mem_canonicalSeqFinset.mpr hcan', ?_⟩
  rw [isNoncrossingSeq_iff, isCrossingSeq_iff]
  rintro ⟨k₁, k₂, k₃, k₄, h12, h23, h34, he13, hne12, he24⟩
  exact (isNoncrossingSeq_iff.mp (hnc.deleteBlockCanonicalSeq u v)) <|
    isCrossingSeq_iff.mpr ⟨Fin.cast (by rw [hdeg]) k₁, Fin.cast (by rw [hdeg]) k₂,
      Fin.cast (by rw [hdeg]) k₃, Fin.cast (by rw [hdeg]) k₄, h12, h23, h34,
      (Fin.cast_injective hcard) he13, fun h ↦ hne12 (congrArg (Fin.cast hcard) h),
      (Fin.cast_injective hcard) he24⟩

/-- The unique canonical leading-tree sequence $i_0 \in \mathcal{C}_{p+1-s, p}$ associated with
$\alpha \in \mathcal{C}_{s,p}^{(1)}$. -/
noncomputable def uniqueLeadingTreeSeq {s p : ℕ} {α : Fin p → Fin s}
    (hα : α ∈ leadingCanonicalSeqFinset s p) : Fin p → Fin (p + 1 - s) :=
  (existsUnique_leadingTree_of_isNoncrossingSeq (bounds_of_mem_leadingCanonicalSeqFinset hα).1
    (leadingCanonicalSeqFinset_subset_canonicalSeqFinset s p hα)
    (bounds_of_mem_leadingCanonicalSeqFinset hα).2.2).choose

theorem uniqueLeadingTreeSeq_mem {s p : ℕ} {α : Fin p → Fin s}
    (hα : α ∈ leadingCanonicalSeqFinset s p) :
    uniqueLeadingTreeSeq hα ∈ canonicalSeqFinset (p + 1 - s) p :=
  (existsUnique_leadingTree_of_isNoncrossingSeq (bounds_of_mem_leadingCanonicalSeqFinset hα).1
    (leadingCanonicalSeqFinset_subset_canonicalSeqFinset s p hα)
    (bounds_of_mem_leadingCanonicalSeqFinset hα).2.2).choose_spec.1.1

theorem isLeadingTreeMomentGraph_uniqueLeadingTreeSeq {s p : ℕ} {α : Fin p → Fin s}
    (hα : α ∈ leadingCanonicalSeqFinset s p) :
    IsLeadingTreeMomentGraph (uniqueLeadingTreeSeq hα) α :=
  (existsUnique_leadingTree_of_isNoncrossingSeq (bounds_of_mem_leadingCanonicalSeqFinset hα).1
    (leadingCanonicalSeqFinset_subset_canonicalSeqFinset s p hα)
    (bounds_of_mem_leadingCanonicalSeqFinset hα).2.2).choose_spec.1.2

theorem eq_uniqueLeadingTreeSeq {s p : ℕ} {α : Fin p → Fin s}
    (hα : α ∈ leadingCanonicalSeqFinset s p) {i : Fin p → Fin (p + 1 - s)}
    (hi : i ∈ canonicalSeqFinset (p + 1 - s) p) (hlead : IsLeadingTreeMomentGraph i α) :
    i = uniqueLeadingTreeSeq hα :=
  (existsUnique_leadingTree_of_isNoncrossingSeq (bounds_of_mem_leadingCanonicalSeqFinset hα).1
    (leadingCanonicalSeqFinset_subset_canonicalSeqFinset s p hα)
    (bounds_of_mem_leadingCanonicalSeqFinset hα).2.2).choose_spec.2 i ⟨hi, hlead⟩

private lemma uniqueLeadingTreeSeq_factors {s p r : ℕ} {α : Fin p → Fin s}
    (hα : α ∈ leadingCanonicalSeqFinset s p) {i : Fin p → Fin r}
    (hbal : IsBalancedMomentGraph i α) :
    ∀ t₁ t₂ : Fin p, uniqueLeadingTreeSeq hα t₁ = uniqueLeadingTreeSeq hα t₂ → i t₁ = i t₂ := by
  obtain ⟨hs, hsp, hnc⟩ := bounds_of_mem_leadingCanonicalSeqFinset hα
  have hcan := leadingCanonicalSeqFinset_subset_canonicalSeqFinset s p hα
  obtain ⟨i₁, hi₁_mem, hbal₁, hinit₁⟩ :=
    exists_isBalancedMomentGraph_initial_of_isNoncrossingSeq hs hcan hnc
  have hi₁_eq : i₁ = uniqueLeadingTreeSeq hα := eq_uniqueLeadingTreeSeq hα hi₁_mem
    ((isBalancedMomentGraph_and_vertex_sum_eq_iff_isLeadingTreeMomentGraph (hs.trans hsp) hcan
      hi₁_mem).mp ⟨hbal₁, by omega⟩)
  exact hi₁_eq ▸ hinit₁ i hbal

private lemma finpartition_univ_ext_part {ι : Type*} [Fintype ι] [DecidableEq ι]
    {π₁ π₂ : Finpartition (Finset.univ : Finset ι)}
    (h : ∀ x y : ι, π₁.part x = π₁.part y ↔ π₂.part x = π₂.part y) : π₁ = π₂ := by
  have hpart : ∀ x : ι, π₁.part x = π₂.part x := fun x ↦ by
    ext y; rw [π₁.mem_part_iff_part_eq_part (Finset.mem_univ y) (Finset.mem_univ x),
      π₂.mem_part_iff_part_eq_part (Finset.mem_univ y) (Finset.mem_univ x), h y x]
  ext B; refine ⟨fun hB ↦ ?_, fun hB ↦ ?_⟩
  · obtain ⟨x, hx⟩ := π₁.nonempty_of_mem_parts hB
    rw [← π₁.part_eq_of_mem hB hx, hpart x]; exact π₂.part_mem.mpr (Finset.mem_univ x)
  · obtain ⟨x, hx⟩ := π₂.nonempty_of_mem_parts hB
    rw [← π₂.part_eq_of_mem hB hx, ← hpart x]; exact π₁.part_mem.mpr (Finset.mem_univ x)

private def kerPartition {α β : Type*} [Fintype α] [DecidableEq α] [DecidableEq β]
    (g : α → β) : Finpartition (Finset.univ : Finset α) :=
  @Finpartition.ofSetoid α _ _ (Setoid.ker g) (fun x y ↦ decEq (g x) (g y))

private lemma mem_part_kerPartition_iff {α β : Type*} [Fintype α] [DecidableEq α] [DecidableEq β]
    (g : α → β) (x y : α) :
    (kerPartition g).part x = (kerPartition g).part y ↔ g x = g y :=
  ((kerPartition g).mem_part_iff_part_eq_part (Finset.mem_univ x) (Finset.mem_univ y)).symm.trans
    (Finpartition.mem_part_ofSetoid_iff_rel.trans Eq.comm)

private lemma card_parts_kerPartition_comp {p r s : ℕ} {g : Fin r → Fin s}
    (f : Fin p → Fin r) (hf : Function.Surjective f) (hcomp : Function.Surjective (g ∘ f)) :
    #(kerPartition g).parts = s := by
  let π := kerPartition g
  have hpart_iff : ∀ x y : Fin r, π.part x = π.part y ↔ g x = g y := mem_part_kerPartition_iff g
  rw [← card_image_part_comp_eq hf π]
  refine Finset.card_bij (fun B hB ↦ g (f (Finset.mem_image.mp hB).choose))
    (fun _ _ ↦ Finset.mem_univ _)
    (fun B₁ hB₁ B₂ hB₂ h ↦
      (Finset.mem_image.mp hB₁).choose_spec.2.symm.trans
        (((hpart_iff _ _).mpr h).trans (Finset.mem_image.mp hB₂).choose_spec.2))
    (fun b _ ↦ by
      obtain ⟨u, rfl⟩ := hcomp b
      refine ⟨π.part (f u), Finset.mem_image_of_mem (fun t ↦ π.part (f t)) (Finset.mem_univ u),
        (hpart_iff _ _).mp (Finset.mem_image.mp
          (Finset.mem_image_of_mem (fun t ↦ π.part (f t)) (Finset.mem_univ u))).choose_spec.2⟩)
  |>.trans (Fintype.card_fin s)

private noncomputable def gluingToFun {s p r : ℕ} {α : Fin p → Fin s}
    (hα : α ∈ leadingCanonicalSeqFinset s p)
    (π : {π : Finpartition (Finset.univ : Finset (Fin (p + 1 - s))) // #π.parts = r}) :
    {i : Fin p → Fin r // i ∈ canonicalSeqFinset r p ∧ IsBalancedMomentGraph i α} :=
  let i₀ := uniqueLeadingTreeSeq hα
  have hi₀_surj : Function.Surjective i₀ :=
    (isCanonicalSeq_iff.mp (mem_canonicalSeqFinset.mp (uniqueLeadingTreeSeq_mem hα))).1
  have hcard : #(Finset.univ.image (fun u ↦ π.1.part (i₀ u))) = r :=
    (card_image_part_comp_eq hi₀_surj π.1).trans π.2
  have hbal₀ : IsBalancedMomentGraph i₀ α :=
    (isLeadingTreeMomentGraph_iff.mp (isLeadingTreeMomentGraph_uniqueLeadingTreeSeq hα)).1
  ⟨fun u ↦ Fin.cast hcard (glueIVerticesByPartition i₀ π.1 u),
    mem_canonicalSeqFinset.mpr ((isCanonicalSeq_glueIVerticesByPartition i₀ π.1).finCast hcard),
    by
      have hg := hbal₀.glueIVerticesByPartition π.1
      rw [isBalancedMomentGraph_iff] at hg ⊢
      intro a b
      simpa [upEdgeMult_def, downEdgeMult_def, Fin.ext_iff] using hg a (Fin.cast hcard.symm b)⟩

private noncomputable def gluingInvFun {s p r : ℕ} {α : Fin p → Fin s}
    (hα : α ∈ leadingCanonicalSeqFinset s p)
    (i : {i : Fin p → Fin r // i ∈ canonicalSeqFinset r p ∧ IsBalancedMomentGraph i α}) :
    {π : Finpartition (Finset.univ : Finset (Fin (p + 1 - s))) // #π.parts = r} :=
  let i₀ := uniqueLeadingTreeSeq hα
  have hinit : ∀ t₁ t₂ : Fin p, i₀ t₁ = i₀ t₂ → i.1 t₁ = i.1 t₂ :=
    uniqueLeadingTreeSeq_factors hα i.2.2
  have hi₀_surj : Function.Surjective i₀ :=
    (isCanonicalSeq_iff.mp (mem_canonicalSeqFinset.mp (uniqueLeadingTreeSeq_mem hα))).1
  let g : Fin (p + 1 - s) → Fin r := fun x ↦ i.1 (hi₀_surj x).choose
  have hg_comp : g ∘ i₀ = i.1 := funext fun u ↦
    hinit (hi₀_surj (i₀ u)).choose u (hi₀_surj (i₀ u)).choose_spec
  have hi_surj : Function.Surjective (g ∘ i₀) :=
    hg_comp ▸ (isCanonicalSeq_iff.mp (mem_canonicalSeqFinset.mp i.2.1)).1
  ⟨kerPartition g, card_parts_kerPartition_comp i₀ hi₀_surj hi_surj⟩

/-- Bijection from $r$-part partitions of $[p + 1 - s]$ to balanced canonical sequences
$\{i \in \mathcal{C}_{r,p} : g(i, \alpha) \in \Delta^{(1)}(p; \alpha)\}$ via gluing the unique
leading-tree sequence $i_0$. -/
noncomputable def gluingPartitionEquivBalancedSeq {s p : ℕ} (r : ℕ) {α : Fin p → Fin s}
    (hα : α ∈ leadingCanonicalSeqFinset s p) :
    {π : Finpartition (Finset.univ : Finset (Fin (p + 1 - s))) // #π.parts = r} ≃
      {i : Fin p → Fin r // i ∈ canonicalSeqFinset r p ∧ IsBalancedMomentGraph i α} where
  toFun := gluingToFun hα
  invFun := gluingInvFun hα
  left_inv π := Subtype.ext <| finpartition_univ_ext_part fun x y ↦ by
    have hi₀_surj : Function.Surjective (uniqueLeadingTreeSeq hα) :=
      (isCanonicalSeq_iff.mp (mem_canonicalSeqFinset.mp (uniqueLeadingTreeSeq_mem hα))).1
    obtain ⟨u₁, rfl⟩ := hi₀_surj x; obtain ⟨u₂, rfl⟩ := hi₀_surj y
    let i₀ := uniqueLeadingTreeSeq hα
    let g : Fin (p + 1 - s) → Fin r := fun z ↦
      Fin.cast ((card_image_part_comp_eq hi₀_surj π.1).trans π.2)
        (glueIVerticesByPartition i₀ π.1 (hi₀_surj z).choose)
    change (kerPartition g).part (i₀ u₁) = (kerPartition g).part (i₀ u₂) ↔
      π.1.part (i₀ u₁) = π.1.part (i₀ u₂)
    rw [mem_part_kerPartition_iff g]
    dsimp [g]; rw [(Fin.cast_injective _).eq_iff]
    have h1 := (hi₀_surj (i₀ u₁)).choose_spec; have h2 := (hi₀_surj (i₀ u₂)).choose_spec
    rw [(glueIVerticesByPartition_eq_iff i₀ π.1 _ u₁).mpr (congrArg π.1.part h1),
      (glueIVerticesByPartition_eq_iff i₀ π.1 _ u₂).mpr (congrArg π.1.part h2),
      glueIVerticesByPartition_eq_iff]
  right_inv i := Subtype.ext <| by
    let i₀ := uniqueLeadingTreeSeq hα
    have hi_can : IsCanonicalSeq i.1 := mem_canonicalSeqFinset.mp i.2.1
    have hlhs_can : IsCanonicalSeq (gluingToFun hα (gluingInvFun hα i)).1 :=
      mem_canonicalSeqFinset.mp (gluingToFun hα (gluingInvFun hα i)).2.1
    refine IsCanonicalSeq.eq_of_eq_iff hlhs_can hi_can fun u₁ u₂ ↦ ?_
    have hinit := uniqueLeadingTreeSeq_factors hα i.2.2
    have hi₀_surj : Function.Surjective i₀ :=
      (isCanonicalSeq_iff.mp (mem_canonicalSeqFinset.mp (uniqueLeadingTreeSeq_mem hα))).1
    let g : Fin (p + 1 - s) → Fin r := fun x ↦ i.1 (hi₀_surj x).choose
    rw [Fin.ext_iff]
    change ((glueIVerticesByPartition i₀ (gluingInvFun hα i).1 u₁ : ℕ) =
        (glueIVerticesByPartition i₀ (gluingInvFun hα i).1 u₂ : ℕ)) ↔ i.1 u₁ = i.1 u₂
    rw [← Fin.ext_iff, glueIVerticesByPartition_eq_iff]
    change (kerPartition g).part (i₀ u₁) = (kerPartition g).part (i₀ u₂) ↔ i.1 u₁ = i.1 u₂
    rw [mem_part_kerPartition_iff g]
    change i.1 (hi₀_surj (i₀ u₁)).choose = i.1 (hi₀_surj (i₀ u₂)).choose ↔ i.1 u₁ = i.1 u₂
    rw [hinit _ u₁ (hi₀_surj (i₀ u₁)).choose_spec, hinit _ u₂ (hi₀_surj (i₀ u₂)).choose_spec]

/-- For $\alpha \in \mathcal{C}_{s,p}^{(1)}$ and $r > p + 1 - s$, no canonical $r$-sequence yields a
balanced moment graph. -/
theorem filter_isBalancedMomentGraph_eq_empty_of_gt {s r p : ℕ} {α : Fin p → Fin s}
    (hα : α ∈ leadingCanonicalSeqFinset s p) (hr : p + 1 - s < r) :
    (canonicalSeqFinset r p).filter (fun i ↦ IsBalancedMomentGraph i α) = ∅ := by
  obtain ⟨hs, hsp, -⟩ := bounds_of_mem_leadingCanonicalSeqFinset hα
  refine Finset.filter_eq_empty_iff.mpr fun i hi hbal ↦ ?_
  have hle := vertex_sum_le_succ_of_isBalancedMomentGraph (hs.trans hsp)
    (leadingCanonicalSeqFinset_subset_canonicalSeqFinset s p hα) hi hbal
  omega

private noncomputable def ncToFun (s p : ℕ)
    (α : {α : Fin p → Fin s // α ∈ canonicalSeqFinset s p ∧ IsNoncrossingSeq α}) :
    {P : TauCeti.NoncrossingPartition (Finset.univ : Finset (Fin p)) // #P.1.parts = s} :=
  let P₀ := kerPartition α.1
  have hpart_iff : ∀ u v : Fin p, P₀.part u = P₀.part v ↔ α.1 u = α.1 v :=
    mem_part_kerPartition_iff α.1
  have hnc_P₀ : P₀.IsNoncrossing := Finpartition.isNoncrossing_iff_part.mpr
    fun a _ b _ c hc d hd hab hbc hcd ↦ by
      have hc' : a ∈ P₀.part c := by
        rw [P₀.mem_part_iff_part_eq_part (Finset.mem_univ a) (Finset.mem_univ c)]
        exact ((P₀.mem_part_iff_part_eq_part (Finset.mem_univ c) (Finset.mem_univ a)).mp hc).symm
      have hd' : b ∈ P₀.part d := by
        rw [P₀.mem_part_iff_part_eq_part (Finset.mem_univ b) (Finset.mem_univ d)]
        exact ((P₀.mem_part_iff_part_eq_part (Finset.mem_univ d) (Finset.mem_univ b)).mp hd).symm
      have hac : α.1 a = α.1 c := (hpart_iff a c).mp
        ((P₀.mem_part_iff_part_eq_part (Finset.mem_univ a) (Finset.mem_univ c)).mp hc')
      have hbd : α.1 b = α.1 d := (hpart_iff b d).mp
        ((P₀.mem_part_iff_part_eq_part (Finset.mem_univ b) (Finset.mem_univ d)).mp hd')
      by_contra hne
      have hab_ne : α.1 a ≠ α.1 b := fun h ↦ hne ((hpart_iff a b).mpr h)
      exact (isNoncrossingSeq_iff.mp α.2.2)
        (isCrossingSeq_iff.mpr ⟨a, b, c, d, hab, hbc, hcd, hac, hab_ne, hbd⟩)
  have hsurj : Function.Surjective (α.1 ∘ id) :=
    (isCanonicalSeq_iff.mp (mem_canonicalSeqFinset.mp α.2.1)).1
  ⟨⟨P₀, hnc_P₀⟩, card_parts_kerPartition_comp id Function.surjective_id hsurj⟩

private noncomputable def ncInvFun (s p : ℕ)
    (P : {P : TauCeti.NoncrossingPartition (Finset.univ : Finset (Fin p)) // #P.1.parts = s}) :
    {α : Fin p → Fin s // α ∈ canonicalSeqFinset s p ∧ IsNoncrossingSeq α} :=
  let hcard : #(Finset.univ.image (fun u : Fin p ↦ P.1.1.part u)) = s :=
    (card_image_part_comp_eq Function.surjective_id P.1.1).trans P.2
  ⟨fun u ↦ Fin.cast hcard (canonicalizeSeq (fun t ↦ P.1.1.part t) u),
    mem_canonicalSeqFinset.mpr
      ((isCanonicalSeq_canonicalizeSeq (fun t ↦ P.1.1.part t)).finCast hcard),
    by
      rw [isNoncrossingSeq_iff, isCrossingSeq_iff]
      rintro ⟨j₁, j₂, j₃, j₄, h12, h23, h34, he13, hne12, he24⟩
      have hp13 : P.1.1.part j₁ = P.1.1.part j₃ :=
        (canonicalizeSeq_eq_iff _ j₁ j₃).mp ((Fin.cast_injective hcard) he13)
      have hp24 : P.1.1.part j₂ = P.1.1.part j₄ :=
        (canonicalizeSeq_eq_iff _ j₂ j₄).mp ((Fin.cast_injective hcard) he24)
      have hp12 := P.1.2.part_eq_part (Finset.mem_univ j₁) (Finset.mem_univ j₂) hp13 hp24
        h12 h23 h34
      exact hne12 (congrArg (Fin.cast hcard) ((canonicalizeSeq_eq_iff _ j₁ j₂).mpr hp12))⟩

/-- Bijection between canonical non-crossing $s$-sequences of length $p$ and non-crossing
partitions of $\mathrm{Fin}\, p$ into $s$ parts. -/
noncomputable def canonicalNoncrossingSeqEquiv (s p : ℕ) :
    {α : Fin p → Fin s // α ∈ canonicalSeqFinset s p ∧ IsNoncrossingSeq α} ≃
      {P : TauCeti.NoncrossingPartition (Finset.univ : Finset (Fin p)) // #P.1.parts = s} where
  toFun := ncToFun s p
  invFun := ncInvFun s p
  left_inv α := Subtype.ext <| IsCanonicalSeq.eq_of_eq_iff
    (mem_canonicalSeqFinset.mp (ncInvFun s p (ncToFun s p α)).2.1)
    (mem_canonicalSeqFinset.mp α.2.1) fun u v ↦ by
      rw [Fin.ext_iff]
      change ((canonicalizeSeq (fun t ↦ (ncToFun s p α).1.1.part t) u : ℕ) =
          (canonicalizeSeq (fun t ↦ (ncToFun s p α).1.1.part t) v : ℕ)) ↔ α.1 u = α.1 v
      rw [← Fin.ext_iff, canonicalizeSeq_eq_iff]
      change (kerPartition α.1).part u = (kerPartition α.1).part v ↔ α.1 u = α.1 v
      exact mem_part_kerPartition_iff α.1 u v
  right_inv P := Subtype.ext <| Subtype.ext <| finpartition_univ_ext_part fun u v ↦ by
    let hcard : #(Finset.univ.image (fun u : Fin p ↦ P.1.1.part u)) = s :=
      (card_image_part_comp_eq Function.surjective_id P.1.1).trans P.2
    let α₀ : Fin p → Fin s := fun w ↦ Fin.cast hcard (canonicalizeSeq (fun t ↦ P.1.1.part t) w)
    change (kerPartition α₀).part u = (kerPartition α₀).part v ↔ P.1.1.part u = P.1.1.part v
    rw [mem_part_kerPartition_iff α₀]
    exact (Fin.cast_injective hcard).eq_iff.trans (canonicalizeSeq_eq_iff _ u v)

/-- Bijection between $\mathcal{C}_{s,p}^{(1)}$ ($s \ge 1$) and non-crossing partitions of
$\mathrm{Fin}\, p$ with $s$ parts. -/
noncomputable def leadingCanonicalSeqEquivNoncrossingPartition {s : ℕ} (hs : 1 ≤ s) (p : ℕ) :
    {α : Fin p → Fin s // α ∈ leadingCanonicalSeqFinset s p} ≃
      {P : TauCeti.NoncrossingPartition (Finset.univ : Finset (Fin p)) // #P.1.parts = s} :=
  (Equiv.subtypeEquivRight fun _ ↦ mem_leadingCanonicalSeqFinset_iff_isNoncrossingSeq hs).trans
    (canonicalNoncrossingSeqEquiv s p)

/-- Narayana identity $p \cdot \#\mathcal{C}_{s,p}^{(1)} = \binom{p}{s-1} \binom{p}{s}$ for
$s \ge 1$. -/
theorem mul_card_leadingCanonicalSeqFinset_eq {s : ℕ} (hs : 1 ≤ s) (p : ℕ) :
    p * #(leadingCanonicalSeqFinset s p) = p.choose (s - 1) * p.choose s := by
  have hcard : #(leadingCanonicalSeqFinset s p) =
      #{P : TauCeti.NoncrossingPartition (Finset.univ : Finset (Fin p)) | #P.1.parts = s} := by
    rw [← Fintype.card_coe, Fintype.card_congr (leadingCanonicalSeqEquivNoncrossingPartition hs p),
      Fintype.card_subtype]
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_one.mpr hs
  rw [hcard, TauCeti.NoncrossingPartition.card_fin_mul_card_parts_eq p j, Nat.add_sub_cancel,
    mul_comm]

/-- Real-valued Narayana formula $\#\mathcal{C}_{s,p}^{(1)} = \frac{1}{p} \binom{p}{s-1}
\binom{p}{s}$ for $1 \le s \le p$. -/
theorem card_leadingCanonicalSeqFinset_eq_real {s p : ℕ} (hs : 1 ≤ s) (hsp : s ≤ p) :
    (#(leadingCanonicalSeqFinset s p) : ℝ) =
      (1 / (p : ℝ)) * (p.choose (s - 1) : ℝ) * (p.choose s : ℝ) := by
  have hp : 1 ≤ p := hs.trans hsp
  have hp0 : (p : ℝ) ≠ 0 := by positivity
  have hnat := congrArg (Nat.cast (R := ℝ)) (mul_card_leadingCanonicalSeqFinset_eq hs p)
  push_cast at hnat; field_simp; linarith

/-- Total count $\sum_{s=1}^p \#\mathcal{C}_{s,p}^{(1)} = C_p$ equals the $p$-th Catalan number for
$p \ge 1$. -/
theorem sum_card_leadingCanonicalSeqFinset_eq_catalan {p : ℕ} (hp : 1 ≤ p) :
    ∑ s ∈ Finset.Icc 1 p, #(leadingCanonicalSeqFinset s p) = catalan p := by
  have hcon : (∑ s ∈ Finset.Icc 1 p, #(leadingCanonicalSeqFinset s p)) =
      ∑ s ∈ Finset.Icc 1 p,
        #{P : TauCeti.NoncrossingPartition (Finset.univ : Finset (Fin p)) | #P.1.parts = s} :=
    Finset.sum_congr rfl fun s hs ↦ by
      have hs1 : 1 ≤ s := (Finset.mem_Icc.mp hs).1
      rw [← Fintype.card_coe,
        Fintype.card_congr (leadingCanonicalSeqEquivNoncrossingPartition hs1 p),
        Fintype.card_subtype]
  rw [hcon]
  have hmaps : ∀ P ∈ (Finset.univ :
      Finset (TauCeti.NoncrossingPartition (Finset.univ : Finset (Fin p)))),
      #P.1.parts ∈ Finset.Icc 1 p := fun P _ ↦ by
    have hne : (Finset.univ : Finset (Fin p)).Nonempty := ⟨⟨0, hp⟩, Finset.mem_univ _⟩
    exact Finset.mem_Icc.mpr ⟨Finset.one_le_card.mpr (P.1.parts_nonempty hne.ne_empty),
      P.1.card_parts_le_card.trans_eq (by rw [Finset.card_univ, Fintype.card_fin])⟩
  have hfib := Finset.card_eq_sum_card_fiberwise hmaps
  rw [← hfib, Finset.card_univ, TauCeti.NoncrossingPartition.card_fin_eq_catalan]

/-- Exponential bound $\sum_{s=1}^p \#\mathcal{C}_{s,p}^{(1)} \le 4^p$ on the total number of
leading canonical sequences. -/
theorem sum_card_leadingCanonicalSeqFinset_le_four_pow (p : ℕ) :
    ∑ s ∈ Finset.Icc 1 p, #(leadingCanonicalSeqFinset s p) ≤ 4 ^ p := by
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · simp
  · rw [sum_card_leadingCanonicalSeqFinset_eq_catalan hp]; exact Nat.catalan_le_four_pow p

end NoncrossingAndGluing

end Papers.arxiv_2610_33687
