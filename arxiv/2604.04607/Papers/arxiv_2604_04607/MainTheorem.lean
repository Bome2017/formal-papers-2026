module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Weichan Liu, Bjarne Schülke, Xin Zhang,
   "Bootstrap percolation of extension hypergraphs", arXiv:2604.04607 (v1),
   https://arxiv.org/abs/2604.04607v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_04607.GoodCliqueCompletion
public import Papers.arxiv_2604_04607.EssentialPairs
public import Papers.arxiv_2604_04607.ReplaceAndDigraph

import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Bootstrap Percolation of Extension Hypergraphs: Main Theorem

Proof of Theorem 1.1 (`thm:main result`): for every finite simple graph `G` and every uniformity
`k ≥ 3`, there exists a constant `C` (depending only on `G` and `k`) such that the maximum
running time `M_{F^{(k)}(G)}(n)` is at most `C` for all `n : ℕ`.

## Main declarations

* `Papers.arxiv_2604_04607.main_result`: `∃ C : ℕ, ∀ n : ℕ, maxRunningTime ... n ≤ C` for
  every finite graph `G` and `3 ≤ k` (proved under standard Lean axioms).

## Source correspondence

- `main.tex` (`arXiv:2604.04607v1`):
  - Section 1, Theorem 1.1 (`thm:main result`), and Section 3 (`sec:main proof`):
    `runningTime_le_gamma_add_eight` and `main_result`.

## Formalization Notes

None.
-/

public section

open TauCeti Finset

namespace Papers.arxiv_2604_04607

/-! ### Empty-edge case and parameter hierarchy -/

section Hierarchy

private def hierL (t k : ℕ) : ℕ := t + k

private def hierC (t k : ℕ) : ℕ := t * hierL t k + t.choose 2 * (k - 2) + k

private def hierS (t k : ℕ) : ℕ := max (t + 1) (t * hierL t k * (hierC t k ^ 2 + 1))

private def hierGamma2 (t k : ℕ) : ℕ := max 2 (3 * (3 * t) ^ hierS t k)

private def hierGamma1 (t k : ℕ) : ℕ :=
  max (hierC t k + 1) ((hierGamma2 t k - 1) * (2 * (hierS t k + hierC t k) + 1) + 1)

private def hierGamma (t k : ℕ) : ℕ :=
  max 8 (6 * (max 1 (hierGamma1 t k * t.choose 2) *
    (2 * ((t + t.choose 2 * (k - 2)) * hierC t k ^ 3) + 1) + 1) + 3)

private def hierN0 (t k : ℕ) : ℕ :=
  3 * (t + t.choose 2 * (k - 2)) + (t + t.choose 2 * (k - 2) + 1) * (k - 2) +
    3 * t * t * k + hierC t k * k

end Hierarchy

/-! ### Main dichotomy via auxiliary digraph `D` and tournament `D₁` -/

section MainDichotomy

private lemma runningTime_le_gamma_add_eight {U V : Type*} [DecidableEq U] [Fintype U]
    [Fintype V] {G : SimpleGraph U} [Fintype G.edgeSet] {k : ℕ}
    (hk : 3 ≤ k) (H : UniformHypergraph k V)
    (hn : hierN0 (Fintype.card U) k ≤ Fintype.card V) :
    runningTime (kExtension G k (Nat.le_of_succ_le hk)) H ≤
      hierGamma (Fintype.card U) k + 8 := by
  classical
  let hk2 : 2 ≤ k := Nat.le_of_succ_le hk
  set t := Fintype.card U
  let ℓ := hierL t k
  let c := hierC t k
  let s := hierS t k
  let Γ₂ := hierGamma2 t k
  let Γ₁ := hierGamma1 t k
  let Γ := hierGamma t k
  by_contra hrun_gt
  have hrun_lt : Γ + 8 < runningTime (kExtension G k hk2) H := Nat.lt_of_not_le hrun_gt
  have hrun : Γ < runningTime (kExtension G k hk2) H := by omega
  have hc1 : t * ℓ + t.choose 2 * (k - 2) < c := by
    dsimp only [c, hierC, ℓ]
    omega
  have hc2 : t + t.choose 2 * (k - 2) + (k - 3) < c := by
    have hℓ_pos : 1 ≤ hierL t k := by dsimp only [hierL]; omega
    have ht_le : t ≤ t * hierL t k := Nat.le_mul_of_pos_right t hℓ_pos
    dsimp only [c, hierC]
    omega
  have hℓ : t + k ≤ ℓ := le_rfl
  have hs : t * ℓ * (c ^ 2 + 1) ≤ s := le_max_right _ _
  have hs_gt : t < s := Nat.lt_of_lt_of_le (Nat.lt_succ_self t) (le_max_left _ _)
  have hΓ₂_ge2 : 2 ≤ Γ₂ := le_max_left _ _
  have hΓ₂_pow : 3 * (3 * t) ^ s ≤ Γ₂ := le_max_right _ _
  have hΓ₁_ge1 : 1 ≤ Γ₁ := Nat.le_trans (Nat.le_add_left 1 c) (le_max_left _ _)
  have hΓ₁_turan : (Γ₂ - 1) * (2 * (s + c) + 1) < Γ₁ :=
    Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_right _ _)
  have hΓ_lt : 6 * (max 1 (Γ₁ * t.choose 2) *
      (2 * ((t + t.choose 2 * (k - 2)) * c ^ 3) + 1) + 1) + 2 < Γ := by
    dsimp only [Γ, hierGamma, Γ₁, c]
    exact Nat.lt_of_lt_of_le (by omega) (le_max_right _ _)
  have hn_good : 3 * (t + t.choose 2 * (k - 2)) + 3 * t * t * k + c * k ≤ Fintype.card V := by
    dsimp only [hierN0, c] at hn ⊢
    omega
  have hn_third : 2 * (t + t.choose 2 * (k - 2)) + t.choose 2 * (k - 2) ≤ Fintype.card V := by
    have hch : t.choose 2 ≤ t.choose 2 * (k - 2) := Nat.le_mul_of_pos_right _ (by omega)
    have hm : t.choose 2 * (k - 2) ≤ (t + t.choose 2 * (k - 2) + 1) * (k - 2) :=
      Nat.mul_le_mul_right _ (by omega)
    dsimp only [hierN0] at hn ⊢
    omega
  have hn_twice : t + t.choose 2 * (k - 2) +
      (t + t.choose 2 * (k - 2) + 1) * (k - 2) ≤ Fintype.card V := by
    dsimp only [hierN0] at hn ⊢
    omega
  have hn_ess : t + t.choose 2 * (k - 2) + c + c * (k - 3) ≤ Fintype.card V := by
    have hck : c + c * (k - 3) ≤ c * k := by
      calc c + c * (k - 3) = c * (1 + (k - 3)) := by rw [Nat.mul_add, Nat.mul_one]
        _ ≤ c * k := Nat.mul_le_mul_left c (by omega)
    dsimp only [hierN0, c] at hn hck ⊢
    omega
  have hn_rep : 2 * t + 3 * t.choose 2 * (k - 2) ≤ Fintype.card V := by
    have hmul : 3 * t.choose 2 * (k - 2) = 3 * (t.choose 2 * (k - 2)) := Nat.mul_assoc _ _ _
    dsimp only [hierN0] at hn
    omega
  obtain ⟨J, u₀, v₀, hJ_sub, hJ_card, hadj, hJ_pair, hJ_disj⟩ :=
    lem_matchingEssential hk H hc2 hΓ₁_ge1 hΓ_lt hn_third hn_twice hn_ess hrun
  let H_Γ := bootstrapProcess (kExtension G k hk2) H Γ
  have hreal : ∀ i : ↥J, IsRealStep G hk2 H i.1 := fun i ↦ (hJ_pair i.1 i.2).choose
  have hpair_eq : ∀ i : ↥J,
      essentialPair G hk2 H i.1 (hreal i) =
        {(essentialCopy G hk2 H i.1 (hreal i)).centerVertex u₀,
         (essentialCopy G hk2 H i.1 (hreal i)).centerVertex v₀} :=
    fun i ↦ (hJ_pair i.1 i.2).choose_spec
  let F_of : ↥J → MarkedCopy G k hk2 H_Γ := fun i ↦
    (essentialCopy G hk2 H i.1 (hreal i)).mono
      (bootstrapProcess_edges_mono (kExtension G k hk2) H
        (Finset.mem_Icc.mp (hJ_sub i.2)).2)
  let a : ↥J → V := fun i ↦ (F_of i).centerVertex u₀
  let b : ↥J → V := fun i ↦ (F_of i).centerVertex v₀
  have ha_disj_sub : ∀ {i j : ↥J}, i ≠ j → a j ∉ (F_of i).sub.verts := fun {i j} hij ↦ by
    have hij' : j.1 ≠ i.1 := fun h ↦ hij (Subtype.ext h.symm)
    have hdisj := hJ_disj j.1 j.2 i.1 i.2 hij' (hreal j) (hreal i)
    have haj_pair : a j ∈ essentialPair G hk2 H j.1 (hreal j) := by
      rw [hpair_eq j]
      simp only [a, F_of, MarkedCopy.mono_centerVertex, Finset.mem_insert,
        Finset.mem_singleton, true_or]
    have hnot := Finset.disjoint_left.mp hdisj haj_pair
    simpa [F_of, MarkedCopy.mono_sub_verts] using hnot
  have hb_disj_sub : ∀ {i j : ↥J}, i ≠ j → b j ∉ (F_of i).sub.verts := fun {i j} hij ↦ by
    have hij' : j.1 ≠ i.1 := fun h ↦ hij (Subtype.ext h.symm)
    have hdisj := hJ_disj j.1 j.2 i.1 i.2 hij' (hreal j) (hreal i)
    have hbj_pair : b j ∈ essentialPair G hk2 H j.1 (hreal j) := by
      rw [hpair_eq j]
      simp only [b, F_of, MarkedCopy.mono_centerVertex, Finset.mem_insert,
        Finset.mem_singleton, or_true]
    have hnot := Finset.disjoint_left.mp hdisj hbj_pair
    simpa [F_of, MarkedCopy.mono_sub_verts] using hnot
  have ha_disj_center : ∀ {i j : ↥J}, i ≠ j → a j ∉ (F_of i).centerGraph.verts :=
    fun hij h ↦ ha_disj_sub hij ((F_of _).centerGraph_verts_subset_sub_verts h)
  have ha_inj : Function.Injective a := fun i j heq ↦ by
    by_contra hne
    exact ha_disj_sub hne (heq ▸ (F_of i).centerVertex_mem_verts u₀)
  have hb_inj : Function.Injective b := fun i j heq ↦ by
    by_contra hne
    exact hb_disj_sub hne (heq ▸ (F_of i).centerVertex_mem_verts v₀)
  let S : ↥J → Finset V := fun i ↦ (F_of i).centerGraph.verts
  let N : ↥J → Finset V := fun i ↦ (F_of i).centerGraph.neighbors (a i)
  let R_set : ↥J → ↥J → Prop := fun i j ↦ (N i ∩ (S j \ N j)).Nonempty
  let D : Digraph ↥J :=
    { Adj := fun j i ↦ j ≠ i ∧
        ((R_set j i ∧ ¬ R_set i j) ∨ (R_set j i ∧ R_set i j ∧ j.1 < i.1)) }
  let Dstar : SimpleGraph ↥J :=
    { Adj := fun i j ↦ D.Adj i j ∨ D.Adj j i
      symm := ⟨fun _ _ h ↦ h.symm⟩
      loopless := ⟨fun i h ↦ h.elim (fun h1 ↦ h1.1 rfl) (fun h1 ↦ h1.1 rfl)⟩ }
  have hD_antisym : ∀ {i j : ↥J}, D.Adj i j → ¬ D.Adj j i := fun {i j} hij hji ↦ by
    rcases hij with ⟨_, ⟨h1, h2⟩ | ⟨h1, h2, hlt⟩⟩ <;>
      rcases hji with ⟨_, ⟨h3, h4⟩ | ⟨h3, h4, hlt'⟩⟩
    · exact h4 h1
    · exact h2 h3
    · exact h4 h1
    · omega
  have hDstar_iff : ∀ {i j : ↥J}, Dstar.Adj i j ↔ i ≠ j ∧ (R_set i j ∨ R_set j i) := by
    intro i j
    constructor
    · rintro (⟨hne, ⟨h1, _⟩ | ⟨h1, _, _⟩⟩ | ⟨hne, ⟨h1, _⟩ | ⟨h1, _, _⟩⟩)
      · exact ⟨hne, Or.inl h1⟩
      · exact ⟨hne, Or.inl h1⟩
      · exact ⟨hne.symm, Or.inr h1⟩
      · exact ⟨hne.symm, Or.inr h1⟩
    · rintro ⟨hne, hR⟩
      by_cases hij : R_set i j <;> by_cases hji : R_set j i
      · have hval : i.1 ≠ j.1 := fun h ↦ hne (Subtype.ext h)
        rcases lt_or_gt_of_ne hval with hlt | hlt
        · exact Or.inl ⟨hne, Or.inr ⟨hij, hji, hlt⟩⟩
        · exact Or.inr ⟨hne.symm, Or.inr ⟨hji, hij, hlt⟩⟩
      · exact Or.inl ⟨hne, Or.inl ⟨hij, hji⟩⟩
      · exact Or.inr ⟨hne.symm, Or.inl ⟨hji, hij⟩⟩
      · exact (hR.elim hij hji).elim
  have hreplace_of_not_adj : ∀ {i j : ↥J} (hij : j ≠ i), ¬ Dstar.Adj i j →
      ∀ hnot : a j ∉ (F_of i).centerGraph.verts,
        replaceCenter (F_of i).centerGraph (a i) (a j) hnot ∈
          centerFamily G k hk2 (bootstrapProcess (kExtension G k hk2) H (Γ + 2)) := by
    intro i j hij hnot_adj hnot
    by_contra hnot_mem
    have hcr := lem_cannotreplace hk H hn_rep (F_of i) (F_of j) (u₀ := u₀)
      (ha_disj_sub hij.symm) hnot_mem
    exact hnot_adj (hDstar_iff.mpr ⟨hij.symm, hcr⟩)
  let NonAdj : ↥J → Finset ↥J := fun i ↦
    Finset.univ.filter fun j : ↥J ↦ j ≠ i ∧ ¬ Dstar.Adj i j
  let GoodIdx : Finset ↥J := Finset.univ.filter fun i : ↥J ↦ c ≤ #(NonAdj i)
  by_cases hs_good : s ≤ #GoodIdx
  · have hb_good : ∀ i ∈ GoodIdx,
        b i ∈ goodVertices G k hk2 c
          (bootstrapProcess (kExtension G k hk2) H (Γ + 2)) := fun i hi ↦ by
      rw [mem_goodVertices_iff]
      have hcard_i : c ≤ #(NonAdj i) := (Finset.mem_filter.mp hi).2
      have hxy : (F_of i).centerGraph.adj (a i) (b i) :=
        (F_of i).centerGraph_adj_centerVertex.mpr hadj
      have ha_not : ∀ j ∈ NonAdj i, a j ∉ (F_of i).centerGraph.verts := fun j hj ↦
        ha_disj_center (Finset.mem_filter.mp hj).2.1.symm
      refine obs_manyAlternatives_good hk2 H hxy a (ha_inj.injOn) ha_not hcard_i ?_
      intro j hj
      rcases Finset.mem_filter.mp hj with ⟨_, hne, hna⟩
      exact hreplace_of_not_adj hne hna (ha_not j hj)
    have hVgood_ge : s ≤ #(goodVertices G k hk2 c
        (bootstrapProcess (kExtension G k hk2) H (Γ + 2))) := by
      calc s ≤ #GoodIdx := hs_good
        _ = #(GoodIdx.image b) := (Finset.card_image_of_injOn hb_inj.injOn).symm
        _ ≤ #(goodVertices G k hk2 c
              (bootstrapProcess (kExtension G k hk2) H (Γ + 2))) :=
            Finset.card_le_card fun v hv ↦ by
              rcases Finset.mem_image.mp hv with ⟨i, hi, rfl⟩
              exact hb_good i hi
    have hrun_le := lem_good_add_six hk H hc1 hc2 hℓ hs hn_good hVgood_ge
    omega
  · have hs_lt : #GoodIdx < s := Nat.lt_of_not_le hs_good
    have hr1 : 1 ≤ Γ₂ - 1 := by omega
    have hJ_card_coe : Fintype.card ↥J = Γ₁ := by simp [hJ_card]
    have hN_gt : (Γ₂ - 1) * (2 * (s + c) + 1) < Fintype.card ↥J := by
      rw [hJ_card_coe]; exact hΓ₁_turan
    let K_top := (⊤ : SimpleGraph ↥J)
    let Miss : Finset (↥J × ↥J) := Finset.univ.filter fun p : ↥J × ↥J ↦
      p.1 ≠ p.2 ∧ ¬ Dstar.Adj p.1 p.2
    have hMiss_card : #Miss ≤ Fintype.card ↥J * (s + c) := by
      have hcov : Miss ⊆ (Finset.univ : Finset ↥J).biUnion fun i ↦
          (NonAdj i).map ⟨fun j ↦ (i, j), fun _ _ h ↦ (Prod.ext_iff.mp h).2⟩ := by
        intro p hp
        rcases Finset.mem_filter.mp hp with ⟨_, hne, hna⟩
        exact Finset.mem_biUnion.mpr ⟨p.1, Finset.mem_univ _,
          Finset.mem_map.mpr ⟨p.2, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne.symm, hna⟩,
            rfl⟩⟩
      have hsum_good : ∑ i ∈ GoodIdx, #(NonAdj i) ≤ #GoodIdx * Fintype.card ↥J := by
        calc ∑ i ∈ GoodIdx, #(NonAdj i)
            ≤ ∑ _i ∈ GoodIdx, Fintype.card ↥J :=
              Finset.sum_le_sum fun i _ ↦ Finset.card_le_univ _
          _ = #GoodIdx * Fintype.card ↥J := by rw [Finset.sum_const, smul_eq_mul]
      have hsum_bad : ∑ i ∈ Finset.univ \ GoodIdx, #(NonAdj i) ≤
          #(Finset.univ \ GoodIdx) * c := by
        calc ∑ i ∈ Finset.univ \ GoodIdx, #(NonAdj i)
            ≤ ∑ _i ∈ Finset.univ \ GoodIdx, c := Finset.sum_le_sum fun i hi ↦ by
              have hnot : ¬ c ≤ #(NonAdj i) := fun h ↦
                (Finset.mem_sdiff.mp hi).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
              omega
          _ = #(Finset.univ \ GoodIdx) * c := by rw [Finset.sum_const, smul_eq_mul]
      have hpart : ∑ i : ↥J, #(NonAdj i) =
          ∑ i ∈ GoodIdx, #(NonAdj i) + ∑ i ∈ Finset.univ \ GoodIdx, #(NonAdj i) := by
        rw [← Finset.sum_sdiff (Finset.subset_univ GoodIdx), Nat.add_comm]
      calc #Miss ≤ #((Finset.univ : Finset ↥J).biUnion fun i ↦
            (NonAdj i).map ⟨fun j ↦ (i, j), fun _ _ h ↦ (Prod.ext_iff.mp h).2⟩) :=
            Finset.card_le_card hcov
        _ ≤ ∑ i : ↥J, #((NonAdj i).map
              ⟨fun j ↦ (i, j), fun _ _ h ↦ (Prod.ext_iff.mp h).2⟩) := Finset.card_biUnion_le
        _ = ∑ i : ↥J, #(NonAdj i) := by simp only [Finset.card_map]
        _ ≤ #GoodIdx * Fintype.card ↥J + #(Finset.univ \ GoodIdx) * c := by omega
        _ ≤ s * Fintype.card ↥J + Fintype.card ↥J * c := by
            have hs_mul : #GoodIdx * Fintype.card ↥J ≤ s * Fintype.card ↥J :=
              Nat.mul_le_mul_right _ (Nat.le_of_lt hs_lt)
            have hc_mul : #(Finset.univ \ GoodIdx) * c ≤ Fintype.card ↥J * c :=
              Nat.mul_le_mul_right _ (Finset.card_le_univ _)
            omega
        _ = Fintype.card ↥J * (s + c) := by rw [Nat.mul_add, Nat.mul_comm s _]
    have hE_turan : (Fintype.card ↥J).choose 2 ≤ #Dstar.edgeFinset + Fintype.card ↥J * (s + c) := by
      have hsub_miss : K_top.edgeFinset \ Dstar.edgeFinset ⊆
          Miss.image fun p : ↥J × ↥J ↦ s(p.1, p.2) := by
        intro e he
        rcases Finset.mem_sdiff.mp he with ⟨heK, heD⟩
        induction e using Sym2.ind with | _ i j
        have hij : i ≠ j := K_top.not_isDiag_of_mem_edgeSet (K_top.mem_edgeFinset.mp heK)
        have hnot : ¬ Dstar.Adj i j := fun h ↦ heD (Dstar.mem_edgeFinset.mpr h)
        exact Finset.mem_image.mpr
          ⟨(i, j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij, hnot⟩, rfl⟩
      have hmiss_le : #(K_top.edgeFinset \ Dstar.edgeFinset) ≤ Fintype.card ↥J * (s + c) :=
        (Finset.card_le_card hsub_miss).trans (Finset.card_image_le.trans hMiss_card)
      have hsub_top : Dstar.edgeFinset ⊆ K_top.edgeFinset := fun e he ↦ by
        induction e using Sym2.ind with | _ i j
        exact K_top.mem_edgeFinset.mpr
          (Dstar.not_isDiag_of_mem_edgeSet (Dstar.mem_edgeFinset.mp he))
      have hsdiff := Finset.card_sdiff_of_subset hsub_top
      have hK_card : #K_top.edgeFinset = (Fintype.card ↥J).choose 2 :=
        SimpleGraph.card_edgeFinset_top_eq_card_choose_two
      omega
    obtain ⟨K, hK_card, hK_clique⟩ :=
      exists_finset_isClique_of_edgeFinset_gt Dstar hr1 hN_gt hE_turan
    have hT_K : (D.induce (K : Set ↥J)).IsTournament := by
      rw [Digraph.isTournament_iff_isLoopless_and_forall_ne]
      refine ⟨fun u hu ↦ ?_, fun u v huv ↦ ?_⟩
      · rw [Digraph.induce_adj] at hu
        exact hu.1 rfl
      · have huv' : u.1 ≠ v.1 := fun h ↦ huv (Subtype.ext h)
        have hadj_star : Dstar.Adj u.1 v.1 := hK_clique u.2 v.2 huv'
        rw [Digraph.induce_adj, Digraph.induce_adj]
        constructor
        · intro h1 h2
          exact hD_antisym h1 h2
        · intro hnot
          exact hadj_star.elim id fun h ↦ (hnot h).elim
    have hNS : ∀ v ∈ K, N v ⊆ S v := fun v _ ↦ (F_of v).centerGraph.neighbors_subset_verts (a v)
    have ht : ∀ v ∈ K, #(S v) ≤ t := fun v _ ↦ by
      rw [show S v = (F_of v).centerGraph.verts from rfl, (F_of v).card_centerGraph_verts]
    have harc : ∀ ⦃j i : ↥J⦄, j ∈ K → i ∈ K → D.Adj j i → (N j ∩ (S i \ N i)).Nonempty :=
      fun j i _ _ hji ↦ by
        rcases hji with ⟨_, ⟨h1, _⟩ | ⟨h1, _, _⟩⟩
        · exact h1
        · exact h1
    have hK_size : 3 * (3 * t) ^ s ≤ #K := by
      rw [hK_card]; omega
    have hK2 : 2 ≤ #K := by
      rw [hK_card]; omega
    exact digraph_tournament_chain_contradiction D K hT_K S N hNS t ht harc hs_gt hK_size hK2

end MainDichotomy

/-! ### Main Theorem (Theorem 1.1) -/

section MainTheorem

/-- For every finite simple graph `G` and every integer `k ≥ 3`, there exists a constant `C`
(depending only on `G` and `k`) such that `maxRunningTime (kExtension G k _) n ≤ C` for every
`n : ℕ`. -/
theorem main_result {U : Type*} [DecidableEq U] [Finite U]
    (G : SimpleGraph U) [Fintype G.edgeSet] {k : ℕ} (hk : 3 ≤ k) :
    ∃ C : ℕ, ∀ n : ℕ, maxRunningTime (kExtension G k (Nat.le_of_succ_le hk)) n ≤ C := by
  classical
  let _instF : Fintype U := Fintype.ofFinite U
  let hk2 : 2 ≤ k := Nat.le_of_succ_le hk
  by_cases hG_ne : G.edgeFinset.Nonempty
  · let t := Fintype.card U
    let n₀ := hierN0 t k
    let C := max (hierGamma t k + 8)
      ((Finset.range n₀).sup (maxRunningTime (kExtension G k hk2)))
    refine ⟨C, fun n ↦ ?_⟩
    by_cases hn : n₀ ≤ n
    · refine le_trans (maxRunningTime_le_of_forall _ fun H ↦ ?_) (le_max_left _ _)
      exact runningTime_le_gamma_add_eight hk H (by simpa [Fintype.card_fin] using hn)
    · have hn_lt : n < n₀ := Nat.lt_of_not_le hn
      exact le_trans (Finset.le_sup (Finset.mem_range.mpr hn_lt)) (le_max_right _ _)
  · rw [Finset.not_nonempty_iff_eq_empty] at hG_ne
    refine ⟨0, fun n ↦ maxRunningTime_le_of_forall _ fun H ↦ ?_⟩
    exact (runningTime_eq_zero_of_edgeFinset_empty hk2 hG_ne H).le

end MainTheorem

end Papers.arxiv_2604_04607
