module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hirotaka Yoneda, Masataka Yoneda, "Fair
   Division with Soft Conflicts", arXiv:2602.20929, https://arxiv.org/abs/2602.20929. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Real.Sqrt
public import Papers.arxiv_2602_20929.Defs
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Finset.Sym
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Basic Facts for Fair Division with Soft Conflicts

This module formalizes Section 3 (`Basic Facts`, `main.tex:130-166`) of Hirotaka Yoneda and
Masataka Yoneda, *Fair Division with Soft Conflicts* (`arXiv:2602.20929`).

## Main results

* `Papers.arxiv_2602_20929.exists_identical_every_ef1_violations_ge_div`
  (`prop:balanced1`, `main.tex:134-141`): for every `n ≥ 1`, there exists an instance with `n + 1`
  goods, a star conflict graph (`|E| = n`), and identical additive valuations for which every
  complete EF1 allocation has at least `|E| / n` violations.
* `Papers.arxiv_2602_20929.clique_components_variance_identity`: the exact algebraic variance
  identity from the proof of `prop:balanced2` (`main.tex:159-164`).
* `Papers.arxiv_2602_20929.complete_components_card_bound` (`prop:balanced2`,
  `main.tex:152-166`): when the conflict graph is a disjoint union of `k` cliques of sizes
  `c_1, ..., c_k` (`∑ c_i = m`), any complete allocation with at most `|E| / n` violations gives
  each agent between `c_i / n - √m` and `c_i / n + √m` goods from the `i`-th component.
-/

public section

namespace Papers.arxiv_2602_20929

open Cslib.GameTheory.FairDivision.Indivisible

/-! ### Proposition 1 (`prop:balanced1`, `main.tex:134-141`) -/

/-- Star conflict graph on `n + 1` goods (`Fin (n + 1)`): good `n` conflicts with each valued good
`0, ..., n - 1` (`main.tex:140`). -/
def starConflictGraph (n : ℕ) : SimpleGraph (Fin (n + 1)) where
  Adj u v := (u.val < n ∧ v.val = n) ∨ (u.val = n ∧ v.val < n)
  symm := ⟨fun _ _ h ↦ h.elim (fun ⟨hu, hv⟩ ↦ Or.inr ⟨hv, hu⟩) (fun ⟨hu, hv⟩ ↦ Or.inl ⟨hv, hu⟩)⟩
  loopless := ⟨fun _ h ↦ by omega⟩

/-- The star conflict graph on `n + 1` vertices has exactly `n` edges. -/
theorem edgeCount_starConflictGraph (n : ℕ) : edgeCount (starConflictGraph n) = n := by
  let f : Fin n → Sym2 (Fin (n + 1)) := fun i ↦ s(Fin.castSucc i, Fin.last n)
  have hf_inj : Function.Injective f := by
    intro i j hEq
    rcases Sym2.eq_iff.mp hEq with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact Fin.castSucc_injective n h1
    · have := congrArg Fin.val h1
      simp at this
      omega
  have hImg : (starConflictGraph n).edgeSet = Set.range f := by
    ext e
    induction e using Sym2.ind with
    | _ u v =>
      simp only [SimpleGraph.mem_edgeSet, starConflictGraph, Set.mem_range, f]
      constructor
      · rintro (⟨hu, hv⟩ | ⟨hu, hv⟩)
        · refine ⟨⟨u.val, hu⟩, ?_⟩
          congr 1; ext; simp [hv]
        · refine ⟨⟨v.val, hv⟩, ?_⟩
          rw [Sym2.eq_swap]
          congr 1; ext; simp [hu]
      · rintro ⟨i, hEq⟩
        rcases Sym2.eq_iff.mp hEq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact Or.inl ⟨i.isLt, rfl⟩
        · exact Or.inr ⟨rfl, i.isLt⟩
  rw [edgeCount_eq_ncard, hImg, Set.ncard_range_of_injective hf_inj, Nat.card_eq_fintype_card,
    Fintype.card_fin]

/-- Identical additive valuation on `n + 1` goods where goods `0, ..., n - 1` have value `1` and
good `n` has value `0` (`main.tex:140`). -/
def starValuation (n : ℕ) : AdditiveValuation n (n + 1) ℝ :=
  identicalValuation n (fun g : Fin (n + 1) ↦ if g.val < n then (1 : ℝ) else 0)
    fun g ↦ by split_ifs <;> norm_num

/-- **Proposition 1** (`prop:balanced1`, `main.tex:134-141`): for every `n ≥ 1`, there exists an
instance with identical additive valuations (and `|E| = n > 0`) for which every complete EF1
allocation has at least `|E| / n` conflict violations. -/
theorem exists_identical_every_ef1_violations_ge_div (n : ℕ) (hn : 0 < n) :
    ∃ (m : ℕ) (W : AdditiveValuation n m ℝ) (G : SimpleGraph (Fin m)),
      IsIdentical W ∧ edgeCount G = n ∧
        ∀ A : BundleAllocation n m,
          A.IsComplete → W.toMonotoneValuation.IsEF1 A →
            (edgeCount G : ℝ) / n ≤ (violations G A : ℝ) := by
  refine ⟨n + 1, starValuation n, starConflictGraph n,
    isIdentical_identicalValuation n _ _, edgeCount_starConflictGraph n, ?_⟩
  intro A hComp hEF1
  rw [edgeCount_starConflictGraph]
  have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hn)
  rw [div_self hnR]
  suffices h1 : 1 ≤ violations (starConflictGraph n) A by exact_mod_cast h1
  let valued : Finset (Fin (n + 1)) := Finset.univ.filter fun g : Fin (n + 1) ↦ g.val < n
  have hValCard : valued.card = n := by
    have hEq : valued = Finset.univ.map (Fin.castSuccEmb (n := n)) := by
      ext g
      simp only [valued, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
        Fin.castSuccEmb_apply]
      constructor
      · intro hlt; exact ⟨⟨g.val, hlt⟩, by ext; rfl⟩
      · rintro ⟨i, rfl⟩; exact i.isLt
    rw [hEq, Finset.card_map, Finset.card_fin]
  have hBundleVal : ∀ (i : Fin n) (S : Finset (Fin (n + 1))),
      (starValuation n).bundleVal i S = ((S ∩ valued).card : ℝ) := by
    intro i S
    unfold AdditiveValuation.bundleVal starValuation
    simp only [identicalValuation_weight]
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one]
    congr 2
    ext g
    simp [valued]
  have hSumCards : ∑ i : Fin n, (A.bundle i ∩ valued).card = n := by
    calc ∑ i : Fin n, (A.bundle i ∩ valued).card
        = (Finset.univ.biUnion fun i : Fin n ↦ A.bundle i ∩ valued).card := by
          symm
          exact Finset.card_biUnion fun i _ j _ hij ↦
            (A.pairwiseDisjoint hij).mono Finset.inter_subset_left Finset.inter_subset_left
      _ = valued.card := by
          congr 1
          ext g
          simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_inter]
          exact ⟨fun ⟨_, _, hgv⟩ ↦ hgv, fun hgv ↦ let ⟨i, hi⟩ := hComp g; ⟨i, hi, hgv⟩⟩
      _ = n := hValCard
  have hAllPos : ∀ i : Fin n, 1 ≤ (A.bundle i ∩ valued).card := by
    intro i
    by_contra hZero
    have hi0 : (A.bundle i ∩ valued).card = 0 := by omega
    have hExistsGe2 : ∃ j : Fin n, 2 ≤ (A.bundle j ∩ valued).card := by
      by_contra hAllLe1
      push Not at hAllLe1
      have hSumLe : ∑ k : Fin n, (A.bundle k ∩ valued).card ≤
          ∑ _k ∈ Finset.univ.erase i, 1 := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), hi0, zero_add]
        exact Finset.sum_le_sum fun k _ ↦ Nat.lt_succ_iff.mp (hAllLe1 k)
      rw [hSumCards, Finset.sum_const, smul_eq_mul, mul_one,
        Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin] at hSumLe
      omega
    obtain ⟨j, hj2⟩ := hExistsGe2
    rcases hEF1 i j with hle | ⟨g, _, hle⟩
    · simp only [AdditiveValuation.toMonotoneValuation_val, hBundleVal, hi0, Nat.cast_zero] at hle
      have : (2 : ℝ) ≤ (A.bundle j ∩ valued).card := by exact_mod_cast hj2
      linarith
    · simp only [AdditiveValuation.toMonotoneValuation_val, hBundleVal, hi0, Nat.cast_zero] at hle
      have hSubCard : (A.bundle j ∩ valued).card - 1 ≤ ((A.bundle j \ {g}) ∩ valued).card := by
        have hSub : (A.bundle j ∩ valued) \ {g} ⊆ (A.bundle j \ {g}) ∩ valued := by
          intro x hx
          simp only [Finset.mem_sdiff, Finset.mem_inter, Finset.mem_singleton] at hx ⊢
          exact ⟨⟨hx.1.1, hx.2⟩, hx.1.2⟩
        have h1 : (A.bundle j ∩ valued).card - 1 ≤ ((A.bundle j ∩ valued) \ {g}).card := by
          have := Finset.le_card_sdiff {g} (A.bundle j ∩ valued)
          simpa using this
        exact h1.trans (Finset.card_le_card hSub)
      have hPos : (1 : ℝ) ≤ (((A.bundle j \ {g}) ∩ valued).card : ℝ) := by
        exact_mod_cast (by omega : 1 ≤ ((A.bundle j \ {g}) ∩ valued).card)
      linarith
  obtain ⟨k, hkLast⟩ := hComp (Fin.last n)
  have hkPos : 0 < (A.bundle k ∩ valued).card := Nat.lt_of_lt_of_le Nat.zero_lt_one (hAllPos k)
  obtain ⟨g, hgMem⟩ := Finset.card_pos.mp hkPos
  have hgBundle : g ∈ A.bundle k := (Finset.mem_inter.mp hgMem).1
  have hgLt : g.val < n := (Finset.mem_filter.mp (Finset.mem_inter.mp hgMem).2).2
  have hViol : s(g, Fin.last n) ∈ violatedEdges (starConflictGraph n) A := by
    rw [mem_violatedEdges]
    refine ⟨Or.inl ⟨hgLt, rfl⟩, k, fun u hu ↦ ?_⟩
    rcases Sym2.mem_iff.mp hu with rfl | rfl
    · exact hgBundle
    · exact hkLast
  exact one_le_violations_of_mem hViol

/-! ### Proposition 2 (`prop:balanced2`, `main.tex:152-166`) -/

private theorem two_mul_ncard_edgesIn_clique {m : ℕ} (G : SimpleGraph (Fin m)) (S : Finset (Fin m))
    (hClique : ∀ u ∈ S, ∀ v ∈ S, u ≠ v → G.Adj u v) :
    2 * (edgesIn G S).ncard = S.card * (S.card - 1) := by
  classical
  let E : Finset (Sym2 (Fin m)) := S.sym2.filter fun e ↦ ¬ e.IsDiag
  have hEq : edgesIn G S = (E : Set (Sym2 (Fin m))) := by
    ext e
    induction e using Sym2.ind with
    | _ u v =>
      rw [mem_edgesIn]
      simp only [E, SimpleGraph.mem_edgeSet, Finset.mem_coe, Finset.mem_filter,
        Finset.mk_mem_sym2_iff, Sym2.mk_isDiag_iff, Sym2.mem_iff, forall_eq_or_imp, forall_eq]
      exact ⟨fun ⟨hadj, hu, hv⟩ ↦ ⟨⟨hu, hv⟩, G.ne_of_adj hadj⟩,
        fun ⟨⟨hu, hv⟩, hne⟩ ↦ ⟨hClique u hu v hv hne, hu, hv⟩⟩
  rw [hEq, Set.ncard_coe_finset]
  have hFiber : ∀ e ∈ E, (S.offDiag.filter fun p ↦ s(p.1, p.2) = e).card = 2 := by
    intro e he
    induction e using Sym2.ind with
    | _ u v =>
      have huv : u ∈ S ∧ v ∈ S := Finset.mk_mem_sym2_iff.mp (Finset.mem_filter.mp he).1
      have hne : u ≠ v := by simpa [Sym2.mk_isDiag_iff] using (Finset.mem_filter.mp he).2
      have hPair : S.offDiag.filter (fun p ↦ s(p.1, p.2) = s(u, v)) = {(u, v), (v, u)} := by
        ext ⟨a, b⟩
        simp only [Finset.mem_filter, Finset.mem_offDiag, Sym2.eq_iff, Finset.mem_insert,
          Finset.mem_singleton, Prod.mk.injEq]
        constructor
        · rintro ⟨_, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
          · exact Or.inl ⟨rfl, rfl⟩
          · exact Or.inr ⟨rfl, rfl⟩
        · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
          · exact ⟨⟨huv.1, huv.2, hne⟩, Or.inl ⟨rfl, rfl⟩⟩
          · exact ⟨⟨huv.2, huv.1, hne.symm⟩, Or.inr ⟨rfl, rfl⟩⟩
      rw [hPair, Finset.card_pair]
      intro hEqPair
      exact hne (congrArg Prod.fst hEqPair)
  have hMaps : ∀ p ∈ S.offDiag, s(p.1, p.2) ∈ E := by
    rintro ⟨u, v⟩ hp
    rcases Finset.mem_offDiag.mp hp with ⟨hu, hv, hne⟩
    exact Finset.mem_filter.mpr ⟨Finset.mk_mem_sym2_iff.mpr ⟨hu, hv⟩, by simpa using hne⟩
  have hOff := Finset.card_eq_sum_card_fiberwise hMaps
  rw [Finset.sum_congr rfl hFiber, Finset.sum_const, smul_eq_mul, mul_comm,
    Finset.offDiag_card] at hOff
  have hSq : S.card * S.card - S.card = S.card * (S.card - 1) := by
    rw [Nat.mul_sub_one]
  omega

/-- Exact count of edges inside a clique subset `S`: `|E(S)| = |S|.choose 2`. -/
theorem ncard_edgesIn_clique {m : ℕ} (G : SimpleGraph (Fin m)) (S : Finset (Fin m))
    (hClique : ∀ u ∈ S, ∀ v ∈ S, u ≠ v → G.Adj u v) :
    (edgesIn G S).ncard = S.card.choose 2 := by
  have h1 := two_mul_ncard_edgesIn_clique G S hClique
  have h2 : 2 * S.card.choose 2 = S.card * (S.card - 1) := by
    rw [Nat.choose_two_right]
    exact Nat.mul_div_cancel' (Nat.even_mul_pred_self S.card).two_dvd
  omega

/-- Algebraic variance identity from the proof of Proposition 2 (`prop:balanced2`,
`main.tex:159-164`): when `G` is a disjoint union of `k` cliques `C 0, ..., C (k-1)` partitioning
`Fin m`,
`∑ i, ∑ j, (|A_j ∩ C_i| - |C_i| / n)^2 = 2 * (violations G A - |E| / n) + ((n - 1) / n) * m`. -/
theorem clique_components_variance_identity {n m k : ℕ} (hn : 0 < n)
    (G : SimpleGraph (Fin m)) (C : Fin k → Finset (Fin m))
    (hDisj : Pairwise fun i₁ i₂ ↦ Disjoint (C i₁) (C i₂))
    (hCover : Finset.univ.biUnion C = Finset.univ)
    (hGraph : ∀ u v : Fin m, G.Adj u v ↔ u ≠ v ∧ ∃ i : Fin k, u ∈ C i ∧ v ∈ C i)
    (A : BundleAllocation n m) (hComp : A.IsComplete) :
    ∑ i : Fin k, ∑ j : Fin n, (((A.bundle j ∩ C i).card : ℝ) - ((C i).card : ℝ) / n) ^ 2 =
      2 * ((violations G A : ℝ) - (edgeCount G : ℝ) / n) + ((n : ℝ) - 1) / n * (m : ℝ) := by
  classical
  have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hn)
  have hSumC : ∑ i : Fin k, (C i).card = m := by
    rw [← Finset.card_biUnion (fun i₁ _ i₂ _ h ↦ hDisj h), hCover, Finset.card_univ,
      Fintype.card_fin]
  have hRowSum : ∀ i : Fin k, ∑ j : Fin n, (A.bundle j ∩ C i).card = (C i).card := by
    intro i
    rw [← Finset.card_biUnion]
    · congr 1
      ext g
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_inter]
      exact ⟨fun ⟨_, _, hgi⟩ ↦ hgi, fun hgi ↦ let ⟨j, hj⟩ := hComp g; ⟨j, hj, hgi⟩⟩
    · intro j₁ _ j₂ _ hj
      exact (A.pairwiseDisjoint hj).mono Finset.inter_subset_left Finset.inter_subset_left
  have hEdgeDecomp : edgeCount G = ∑ i : Fin k, (edgesIn G (C i)).ncard := by
    have hEq : G.edgeSet =
        ((Finset.univ.biUnion fun i : Fin k ↦
          G.edgeFinset.filter fun e ↦ ∀ u ∈ e, u ∈ C i : Finset (Sym2 (Fin m))) :
          Set (Sym2 (Fin m))) := by
      ext e
      induction e using Sym2.ind with
      | _ u v =>
        simp only [SimpleGraph.mem_edgeSet, Finset.mem_coe, Finset.mem_biUnion, Finset.mem_univ,
          true_and, Finset.mem_filter, SimpleGraph.mem_edgeFinset, Sym2.mem_iff,
          forall_eq_or_imp, forall_eq]
        constructor
        · intro hadj
          obtain ⟨_, i, hu, hv⟩ := (hGraph u v).mp hadj
          exact ⟨i, hadj, hu, hv⟩
        · rintro ⟨_, hadj, _, _⟩
          exact hadj
    rw [edgeCount_eq_ncard, hEq, Set.ncard_coe_finset, Finset.card_biUnion]
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hi : edgesIn G (C i) =
          ((G.edgeFinset.filter fun e ↦ ∀ u ∈ e, u ∈ C i : Finset (Sym2 (Fin m))) :
            Set (Sym2 (Fin m))) := by
        ext e; rw [mem_edgesIn]; simp [SimpleGraph.mem_edgeFinset]
      rw [hi, Set.ncard_coe_finset]
    · intro i₁ _ i₂ _ hij
      refine Finset.disjoint_left.mpr fun e he₁ he₂ ↦ ?_
      induction e using Sym2.ind with
      | _ u v =>
        have hu₁ := (Finset.mem_filter.mp he₁).2 u (Sym2.mem_mk_left u v)
        have hu₂ := (Finset.mem_filter.mp he₂).2 u (Sym2.mem_mk_left u v)
        exact Finset.disjoint_left.mp (hDisj hij) hu₁ hu₂
  have hViolDecomp : violations G A =
      ∑ i : Fin k, ∑ j : Fin n, (edgesIn G (A.bundle j ∩ C i)).ncard := by
    rw [violations_eq_sum_edgesIn, Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hEq : edgesIn G (A.bundle j) =
        ((Finset.univ.biUnion fun i : Fin k ↦
          G.edgeFinset.filter fun e ↦ ∀ u ∈ e, u ∈ A.bundle j ∩ C i : Finset (Sym2 (Fin m))) :
          Set (Sym2 (Fin m))) := by
      ext e
      induction e using Sym2.ind with
      | _ u v =>
        rw [mem_edgesIn]
        simp only [SimpleGraph.mem_edgeSet, Finset.mem_coe, Finset.mem_biUnion, Finset.mem_univ,
          true_and, Finset.mem_filter, SimpleGraph.mem_edgeFinset, Finset.mem_inter, Sym2.mem_iff,
          forall_eq_or_imp, forall_eq]
        constructor
        · rintro ⟨hadj, hu, hv⟩
          obtain ⟨_, i, hui, hvi⟩ := (hGraph u v).mp hadj
          exact ⟨i, hadj, ⟨hu, hui⟩, ⟨hv, hvi⟩⟩
        · rintro ⟨_, hadj, ⟨hu, _⟩, ⟨hv, _⟩⟩
          exact ⟨hadj, hu, hv⟩
    rw [hEq, Set.ncard_coe_finset, Finset.card_biUnion]
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hi : edgesIn G (A.bundle j ∩ C i) =
          ((G.edgeFinset.filter fun e ↦ ∀ u ∈ e, u ∈ A.bundle j ∩ C i : Finset (Sym2 (Fin m))) :
            Set (Sym2 (Fin m))) := by
        ext e; rw [mem_edgesIn]; simp [SimpleGraph.mem_edgeFinset]
      rw [hi, Set.ncard_coe_finset]
    · intro i₁ _ i₂ _ hij
      refine Finset.disjoint_left.mpr fun e he₁ he₂ ↦ ?_
      induction e using Sym2.ind with
      | _ u v =>
        have hu₁ := (Finset.mem_inter.mp ((Finset.mem_filter.mp he₁).2 u (Sym2.mem_mk_left u v))).2
        have hu₂ := (Finset.mem_inter.mp ((Finset.mem_filter.mp he₂).2 u (Sym2.mem_mk_left u v))).2
        exact Finset.disjoint_left.mp (hDisj hij) hu₁ hu₂
  have hTwoEdges : ∀ i : Fin k, 2 * ((edgesIn G (C i)).ncard : ℝ) =
      ((C i).card : ℝ) ^ 2 - ((C i).card : ℝ) := by
    intro i
    have hClique : ∀ u ∈ C i, ∀ v ∈ C i, u ≠ v → G.Adj u v :=
      fun u hu v hv hne ↦ (hGraph u v).mpr ⟨hne, i, hu, hv⟩
    have hNat := two_mul_ncard_edgesIn_clique G (C i) hClique
    have hCast : (2 : ℝ) * ((edgesIn G (C i)).ncard : ℝ) =
        ((C i).card : ℝ) * (((C i).card - 1 : ℕ) : ℝ) := by exact_mod_cast hNat
    rw [hCast]
    cases h : (C i).card with
    | zero => simp
    | succ t =>
      simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
      ring
  have hTwoViol : ∀ i : Fin k, ∀ j : Fin n, 2 * ((edgesIn G (A.bundle j ∩ C i)).ncard : ℝ) =
      ((A.bundle j ∩ C i).card : ℝ) ^ 2 - ((A.bundle j ∩ C i).card : ℝ) := by
    intro i j
    have hClique : ∀ u ∈ A.bundle j ∩ C i, ∀ v ∈ A.bundle j ∩ C i, u ≠ v → G.Adj u v :=
      fun u hu v hv hne ↦ (hGraph u v).mpr ⟨hne, i, (Finset.mem_inter.mp hu).2,
        (Finset.mem_inter.mp hv).2⟩
    have hNat := two_mul_ncard_edgesIn_clique G (A.bundle j ∩ C i) hClique
    have hCast : (2 : ℝ) * ((edgesIn G (A.bundle j ∩ C i)).ncard : ℝ) =
        ((A.bundle j ∩ C i).card : ℝ) * (((A.bundle j ∩ C i).card - 1 : ℕ) : ℝ) := by
      exact_mod_cast hNat
    rw [hCast]
    cases h : (A.bundle j ∩ C i).card with
    | zero => simp
    | succ t =>
      simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
      ring
  have hInner : ∀ i : Fin k,
      ∑ j : Fin n, (((A.bundle j ∩ C i).card : ℝ) - ((C i).card : ℝ) / n) ^ 2 =
        (∑ j : Fin n, ((A.bundle j ∩ C i).card : ℝ) ^ 2) - ((C i).card : ℝ) ^ 2 / n := by
    intro i
    have hRow : ∑ j : Fin n, ((A.bundle j ∩ C i).card : ℝ) = ((C i).card : ℝ) := by
      exact_mod_cast hRowSum i
    calc ∑ j : Fin n, (((A.bundle j ∩ C i).card : ℝ) - ((C i).card : ℝ) / n) ^ 2
        = ∑ j : Fin n, (((A.bundle j ∩ C i).card : ℝ) ^ 2 -
            2 * (((C i).card : ℝ) / n) * ((A.bundle j ∩ C i).card : ℝ) +
            (((C i).card : ℝ) / n) ^ 2) := by
          refine Finset.sum_congr rfl fun j _ ↦ by ring
      _ = (∑ j : Fin n, ((A.bundle j ∩ C i).card : ℝ) ^ 2) -
            2 * (((C i).card : ℝ) / n) * (∑ j : Fin n, ((A.bundle j ∩ C i).card : ℝ)) +
            (n : ℝ) * (((C i).card : ℝ) / n) ^ 2 := by
          rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
            Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ = (∑ j : Fin n, ((A.bundle j ∩ C i).card : ℝ) ^ 2) - ((C i).card : ℝ) ^ 2 / n := by
          rw [hRow]
          field_simp [hnR]
          ring
  have hLHS : ∑ i : Fin k, ∑ j : Fin n,
      (((A.bundle j ∩ C i).card : ℝ) - ((C i).card : ℝ) / n) ^ 2 =
      (∑ i : Fin k, ∑ j : Fin n, ((A.bundle j ∩ C i).card : ℝ) ^ 2) -
        ∑ i : Fin k, ((C i).card : ℝ) ^ 2 / n := by
    rw [Finset.sum_congr rfl fun i _ ↦ hInner i, Finset.sum_sub_distrib]
  have hViolCast : 2 * (violations G A : ℝ) =
      (∑ i : Fin k, ∑ j : Fin n, ((A.bundle j ∩ C i).card : ℝ) ^ 2) - (m : ℝ) := by
    rw [hViolDecomp]
    push_cast
    rw [Finset.mul_sum]
    have h1 : ∑ i : Fin k, 2 * ∑ j : Fin n, ((edgesIn G (A.bundle j ∩ C i)).ncard : ℝ) =
        ∑ i : Fin k, ∑ j : Fin n,
          (((A.bundle j ∩ C i).card : ℝ) ^ 2 - ((A.bundle j ∩ C i).card : ℝ)) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ hTwoViol i j
    rw [h1]
    simp only [Finset.sum_sub_distrib]
    congr 1
    have hSumM : ∑ i : Fin k, ∑ j : Fin n, (A.bundle j ∩ C i).card = m :=
      (Finset.sum_congr rfl fun i _ ↦ hRowSum i).trans hSumC
    exact_mod_cast hSumM
  have hEdgeCast : 2 * ((edgeCount G : ℝ) / n) =
      (∑ i : Fin k, ((C i).card : ℝ) ^ 2 / n) - (m : ℝ) / n := by
    rw [hEdgeDecomp]
    push_cast
    rw [Finset.sum_div, Finset.mul_sum]
    have h1 : ∑ i : Fin k, 2 * (((edgesIn G (C i)).ncard : ℝ) / n) =
        ∑ i : Fin k, (((C i).card : ℝ) ^ 2 / n - ((C i).card : ℝ) / n) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← mul_div_assoc, hTwoEdges i, sub_div]
    have hSumM : ∑ i : Fin k, ((C i).card : ℝ) / n = (m : ℝ) / n := by
      rw [← Finset.sum_div]
      congr 1
      exact_mod_cast hSumC
    rw [h1, Finset.sum_sub_distrib, hSumM]
  rw [hLHS]
  have hComb : 2 * ((violations G A : ℝ) - (edgeCount G : ℝ) / n) =
      2 * (violations G A : ℝ) - 2 * ((edgeCount G : ℝ) / n) := by ring
  rw [hComb, hViolCast, hEdgeCast]
  field_simp [hnR]
  ring

/-- **Proposition 2** (`prop:balanced2`, `main.tex:152-166`): if the conflict graph `G` consists of
`k` disjoint complete-graph components `C 0, ..., C (k-1)` covering all `m` goods, and a complete
allocation `A` has at most `|E| / n` conflict violations, then every agent `j` takes between
`|C i| / n - √m` and `|C i| / n + √m` goods from each component `C i`. -/
theorem complete_components_card_bound {n m k : ℕ} (hn : 0 < n)
    (G : SimpleGraph (Fin m)) (C : Fin k → Finset (Fin m))
    (hDisj : Pairwise fun i₁ i₂ ↦ Disjoint (C i₁) (C i₂))
    (hCover : Finset.univ.biUnion C = Finset.univ)
    (hGraph : ∀ u v : Fin m, G.Adj u v ↔ u ≠ v ∧ ∃ i : Fin k, u ∈ C i ∧ v ∈ C i)
    (A : BundleAllocation n m) (hComp : A.IsComplete)
    (hViol : (violations G A : ℝ) ≤ (edgeCount G : ℝ) / n)
    (i : Fin k) (j : Fin n) :
    ((C i).card : ℝ) / n - Real.sqrt m ≤ ((A.bundle j ∩ C i).card : ℝ) ∧
      ((A.bundle j ∩ C i).card : ℝ) ≤ ((C i).card : ℝ) / n + Real.sqrt m := by
  have hId := clique_components_variance_identity hn G C hDisj hCover hGraph A hComp
  have hnPos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hCoeffLe : ((n : ℝ) - 1) / n ≤ 1 := by
    rw [div_le_one hnPos]
    linarith
  have hSumLe : ∑ i' : Fin k, ∑ j' : Fin n,
      (((A.bundle j' ∩ C i').card : ℝ) - ((C i').card : ℝ) / n) ^ 2 ≤ (m : ℝ) := by
    rw [hId]
    have hmNonneg : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    have h1 : 2 * ((violations G A : ℝ) - (edgeCount G : ℝ) / n) ≤ 0 := by linarith
    have h2 : ((n : ℝ) - 1) / n * (m : ℝ) ≤ 1 * (m : ℝ) :=
      mul_le_mul_of_nonneg_right hCoeffLe hmNonneg
    linarith
  have hTermLe : (((A.bundle j ∩ C i).card : ℝ) - ((C i).card : ℝ) / n) ^ 2 ≤ (m : ℝ) := by
    have hInner : (((A.bundle j ∩ C i).card : ℝ) - ((C i).card : ℝ) / n) ^ 2 ≤
        ∑ j' : Fin n, (((A.bundle j' ∩ C i).card : ℝ) - ((C i).card : ℝ) / n) ^ 2 :=
      Finset.single_le_sum
        (f := fun j' : Fin n ↦ (((A.bundle j' ∩ C i).card : ℝ) - ((C i).card : ℝ) / n) ^ 2)
        (fun j' _ ↦ sq_nonneg _) (Finset.mem_univ j)
    have hOuter : ∑ j' : Fin n, (((A.bundle j' ∩ C i).card : ℝ) - ((C i).card : ℝ) / n) ^ 2 ≤
        ∑ i' : Fin k, ∑ j' : Fin n,
          (((A.bundle j' ∩ C i').card : ℝ) - ((C i').card : ℝ) / n) ^ 2 :=
      Finset.single_le_sum
        (f := fun i' : Fin k ↦ ∑ j' : Fin n,
          (((A.bundle j' ∩ C i').card : ℝ) - ((C i').card : ℝ) / n) ^ 2)
        (fun i' _ ↦ Finset.sum_nonneg fun j' _ ↦ sq_nonneg _) (Finset.mem_univ i)
    exact (hInner.trans hOuter).trans hSumLe
  have hAbs : |((A.bundle j ∩ C i).card : ℝ) - ((C i).card : ℝ) / n| ≤ Real.sqrt m := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt hTermLe
  rw [abs_le] at hAbs
  constructor <;> linarith

end Papers.arxiv_2602_20929
