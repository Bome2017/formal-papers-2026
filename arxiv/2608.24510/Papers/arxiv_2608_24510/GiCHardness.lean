module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Leon Kullmann, Phuoc Lucky Trinh, Leon
   Kellerhals, Mitja Krebs, André Nichterlein, Stefan Schmid, "Designing Caterpillars for
   Graphs: Approximation and Hardness", arXiv:2608.24510, https://arxiv.org/abs/2608.24510.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Complexity.Problems.MaxCut.Simple
public import Papers.arxiv_2608_24510.GiCHardnessClaim2

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeListPrimitives
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeNatFrontends
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Int.NatAbs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Section 2.2: NP-Hardness of Graph in Caterpillar (`GiC`)

This module completes **Theorem `thm:gec-NP-hardness`** (`main.tex:728-1002`):

1. **Claim 3 & Backward Direction** (`gic_backward_core`): extracting a cut of size `≥ k` from
   any degree-`Δ` caterpillar of cost `≤ opt(K_{n+r}) - k * ℓ` on `(embedG G r)ᶜ`.
2. **Polynomial-time reduction** `toGiCFixed Δ` and `toGiC` from `SimpleMaxCut`, proving
   `gicFixed_npHard` (for every fixed `Δ ≥ 2`) and `gic_npHard` (`thm:gec-NP-hardness`).
-/

namespace Papers.arxiv_2608_24510

open SimpleGraph Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

public section

/-! ### Claim 3 and Backward Direction of `thm:gec-NP-hardness` -/

/-- **Backward direction of Theorem `thm:gec-NP-hardness`** (`main.tex:841-1002`):
if `(embedG G r)ᶜ` (`r = gicR Δ n`) admits a degree-`Δ` caterpillar `C₀` with
`graphCost (embedG G r)ᶜ C₀ + k * gicEll n ≤ fullCliqueCost Δ (n + r)`, then `G` has a cut of
size at least `k`. -/
theorem gic_backward_core {V : Type*} [Fintype V] [DecidableEq V] {Δ k : ℕ} (hΔ : 2 ≤ Δ)
    (G : SimpleGraph V) [DecidableRel G.Adj] (hn : 1 ≤ Fintype.card V)
    {C₀ : SimpleGraph (V ⊕ Fin (gicR Δ (Fintype.card V)))}
    (hC₀ : IsDegreeCaterpillar Δ C₀)
    (hW : graphCost (embedG G (gicR Δ (Fintype.card V)))ᶜ C₀ + k * gicEll (Fintype.card V) ≤
      fullCliqueCost Δ (Fintype.card V + gicR Δ (Fintype.card V))) :
    ∃ S : Finset V, k ≤ (G.interedges S Sᶜ).card := by
  classical
  let n := Fintype.card V
  let ℓ := gicEll n
  let r := gicR Δ n
  have hℓ_pos : 0 < ℓ := gicEll_pos n
  have : Nonempty (V ⊕ Fin r) :=
    ⟨Sum.inl (Classical.choice (Fintype.card_pos_iff.mp (by omega)))⟩
  -- Step 1 (Claim 1): obtain layout L₁ with numCliqueSegs L₁ ≤ ℓ + n + 3 and same/better G'-cost
  obtain ⟨L₁, hL₁_max, hL₁_cost, hL₁_cl⟩ :=
    claim1_le_clique_segments hΔ G hC₀ (le_refl _)
  have hL₁_degCat : IsDegreeCaterpillar Δ L₁.toSimpleGraph :=
    L₁.toSimpleGraph_isDegreeCaterpillar hL₁_max (Or.inl (by omega))
  have htop_ge : fullCliqueCost Δ (n + r) ≤
      graphCost (⊤ : SimpleGraph (V ⊕ Fin r)) L₁.toSimpleGraph := by
    have hcard : Fintype.card (V ⊕ Fin r) = n + r := by simp [n]
    rw [← hcard, ← optCost_top_eq_fullCliqueCost (V := V ⊕ Fin r) hΔ]
    obtain ⟨Hopt, hHopt⟩ := exists_isOptimalFor (ℋ := degreeCaterpillars (V := V ⊕ Fin r) Δ)
      ⟨L₁.toSimpleGraph, mem_degreeCaterpillars.mpr hL₁_degCat⟩ (⊤ : SimpleGraph (V ⊕ Fin r))
    rw [← (isOptimalFor_iff_optCost.mp hHopt).2]
    exact (isOptimalFor_iff.mp hHopt).2 L₁.toSimpleGraph (mem_degreeCaterpillars.mpr hL₁_degCat)
  have hadd := graphCost_compl_embedG_add G r L₁.toSimpleGraph
  have hL₁_G_ge : k * ℓ ≤ graphCost (embedG G r) L₁.toSimpleGraph := by
    change graphCost (embedG G r)ᶜ L₁.toSimpleGraph ≤ graphCost (embedG G r)ᶜ C₀ at hL₁_cost
    change graphCost (embedG G r)ᶜ C₀ + k * ℓ ≤ fullCliqueCost Δ (n + r) at hW
    omega
  -- Step 2 (Claim 2): eliminate all original vertices strictly between clique segments
  obtain ⟨L, hL_max, hL_cl, hL_G_ge', hL_mid⟩ := claim2_zero_middle hΔ G L₁ hL₁_max hL₁_cl
  have hL_G_ge : k * ℓ ≤ graphCost (embedG G r) L.toSimpleGraph := le_trans hL₁_G_ge hL_G_ge'
  -- Step 3 (Claim 3): show at least one clique segment c₀ exists
  have hex_cl : ∃ c₀ : Fin L.spine.length, IsCliqueSeg L c₀ := by
    by_contra hall
    push Not at hall
    have hcl0 : numCliqueSegs L = 0 := by
      rw [numCliqueSegs_eq]
      have hempty : Finset.univ.filter (fun j : Fin L.spine.length ↦ IsCliqueSeg L j) = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro j hj; exact hall j (Finset.mem_filter.mp hj).2
      rw [hempty, Finset.card_empty]
    have hsp_le : L.spine.length ≤ n := by
      have := spine_length_le_numCliqueSegs_add_card L; omega
    have htot_le : n + r ≤ n * Δ + 1 := by
      have hsum : Fintype.card (V ⊕ Fin r) =
          (∑ j : Fin L.spine.length, (L.legs j).card) + L.spine.length :=
        L.sum_card_legs_add_spine_eq_card.symm
      have hcard_eq : Fintype.card (V ⊕ Fin r) = n + r := by simp [n]
      rw [hcard_eq] at hsum
      by_cases hlen1 : L.spine.length = 1
      · have hle0 : (L.legs ⟨0, by omega⟩).card ≤ Δ := by
          have := (L.hasMaxDegree_iff Δ).mp hL_max ⟨0, by omega⟩; omega
        have hsum1 : ∑ j : Fin L.spine.length, (L.legs j).card =
            (L.legs ⟨0, by omega⟩).card := by
          rw [Finset.sum_eq_single ⟨0, by omega⟩]
          · intro b _ hne; exact absurd (Fin.ext (by have := b.isLt; omega)) hne
          · intro h; exact absurd (Finset.mem_univ _) h
        have h1 : Δ ≤ n * Δ := by
          simpa only [one_mul] using Nat.mul_le_mul_right Δ hn
        omega
      · have hle_all : ∀ j : Fin L.spine.length, (L.legs j).card + 1 ≤ Δ := by
          intro j
          have hmax_j := (L.hasMaxDegree_iff Δ).mp hL_max j
          have hpos : 1 ≤ (if 0 < j.val then 1 else 0) +
              (if j.val + 1 < L.spine.length then 1 else 0) := by
            have := j.isLt; split_ifs <;> omega
          omega
        have hsum_le : (∑ j : Fin L.spine.length, (L.legs j).card) + L.spine.length ≤
            L.spine.length * Δ := by
          have h1 : (∑ j : Fin L.spine.length, (L.legs j).card) + L.spine.length =
              ∑ j : Fin L.spine.length, ((L.legs j).card + 1) := by
            rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
              smul_eq_mul, mul_one]
          rw [h1]
          calc
            ∑ j : Fin L.spine.length, ((L.legs j).card + 1)
              ≤ ∑ _j : Fin L.spine.length, Δ := Finset.sum_le_sum fun j _ ↦ hle_all j
            _ = L.spine.length * Δ := by simp
        have hmul : L.spine.length * Δ ≤ n * Δ := Nat.mul_le_mul_right Δ hsp_le
        omega
    have hℓ_ge_n : n ≤ ℓ := by
      change n ≤ gicEll n; rw [gicEll_eq]
      have hn1 : 1 ≤ n := hn
      by_cases h1 : n = 1
      · simp [h1]
      · have h2 : 2 ≤ n := by omega
        have hprod : 2 ≤ n * (n - 1) := by
          cases hne : n with
          | zero => omega
          | succ m =>
            have : 1 ≤ m := by omega
            simp only [Nat.add_sub_cancel]; nlinarith
        have hdiv : 1 ≤ n * (n - 1) / 2 := by omega
        have hmul : 1 * (4 * n + 7) ≤ (n * (n - 1) / 2) * (4 * n + 7) :=
          Nat.mul_le_mul_right _ hdiv
        omega
    have hr_ge : n * (Δ - 1) + 2 ≤ r := by
      have hr_def : r = ℓ * (Δ - 1) + 2 := gicR_eq Δ n
      have hmul : n * (Δ - 1) ≤ ℓ * (Δ - 1) := Nat.mul_le_mul_right (Δ - 1) hℓ_ge_n
      omega
    have hmul_eq : n + n * (Δ - 1) = n * Δ := by
      cases hD : Δ with
      | zero => omega
      | succ d => simp only [Nat.add_sub_cancel]; ring
    omega
  obtain ⟨c₀, hc₀_cl⟩ := hex_cl
  let S : Finset V := Finset.univ.filter fun v : V ↦ (L.segIdx (Sum.inl v)).val < c₀.val
  refine ⟨S, ?_⟩
  have hsp_le : L.spine.length ≤ ℓ + 2 * n + 3 := by
    have := spine_length_le_numCliqueSegs_add_card L
    have hcl : numCliqueSegs L ≤ ℓ + n + 3 := hL_cl
    omega
  -- Distance bound for non-crossing edges: dist ≤ n + 2
  have hdist_same : ∀ u v : V, (u ∈ S ∧ v ∈ S) ∨ (u ∈ Sᶜ ∧ v ∈ Sᶜ) →
      L.toSimpleGraph.dist (Sum.inl u) (Sum.inl v) ≤ n + 2 := by
    intro u v hsame
    by_cases huv : u = v
    · subst huv; simp [SimpleGraph.dist_self]
    · rw [L.dist_toSimpleGraph (fun h ↦ huv (Sum.inl.inj h))]
      have hleg1 : (if L.IsLeg (Sum.inl u) then 1 else 0) ≤ 1 := by split_ifs <;> omega
      have hleg2 : (if L.IsLeg (Sum.inl v) then 1 else 0) ≤ 1 := by split_ifs <;> omega
      set iu := (L.segIdx (Sum.inl u)).val
      set iv := (L.segIdx (Sum.inl v)).val
      have hgap_nc : ∀ j : Fin L.spine.length,
          min iu iv < j.val → j.val < max iu iv → ¬IsCliqueSeg L j := by
        intro j hj1 hj2 hj_cl
        rcases hsame with ⟨huS, hvS⟩ | ⟨huS, hvS⟩
        · simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at huS hvS
          have hmem : (if iu ≤ iv then v else u) ∈ midSet L := by
            split_ifs with hle
            · exact mem_midSet_iff.mpr ⟨⟨j, hj_cl, by omega⟩, ⟨c₀, hc₀_cl, hvS⟩⟩
            · exact mem_midSet_iff.mpr ⟨⟨j, hj_cl, by omega⟩, ⟨c₀, hc₀_cl, huS⟩⟩
          rw [hL_mid] at hmem; exact (Finset.notMem_empty _) hmem
        · simp only [Finset.mem_compl, S, Finset.mem_filter, Finset.mem_univ, true_and] at huS hvS
          have hu_gt : c₀.val < iu := by
            have hne : L.segIdx (Sum.inl u) ≠ c₀ := fun h ↦ by
              have := isCliqueSeg_iff.mp hc₀_cl (Sum.inl u) h; simp at this
            have : iu ≠ c₀.val := fun h ↦ hne (Fin.ext h); omega
          have hv_gt : c₀.val < iv := by
            have hne : L.segIdx (Sum.inl v) ≠ c₀ := fun h ↦ by
              have := isCliqueSeg_iff.mp hc₀_cl (Sum.inl v) h; simp at this
            have : iv ≠ c₀.val := fun h ↦ hne (Fin.ext h); omega
          have hmem : (if iu ≤ iv then u else v) ∈ midSet L := by
            split_ifs with hle
            · exact mem_midSet_iff.mpr ⟨⟨c₀, hc₀_cl, hu_gt⟩, ⟨j, hj_cl, by omega⟩⟩
            · exact mem_midSet_iff.mpr ⟨⟨c₀, hc₀_cl, hv_gt⟩, ⟨j, hj_cl, by omega⟩⟩
          rw [hL_mid] at hmem; exact (Finset.notMem_empty _) hmem
      let midRange := Finset.univ.filter fun j : Fin L.spine.length ↦
        min iu iv < j.val ∧ j.val < max iu iv
      have hsub_nc : midRange ⊆ Finset.univ.filter fun j : Fin L.spine.length ↦
          ¬IsCliqueSeg L j := by
        intro j hj
        simp only [midRange, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
        exact hgap_nc j hj.1 hj.2
      have hnc_le_n : (Finset.univ.filter fun j : Fin L.spine.length ↦ ¬IsCliqueSeg L j).card ≤
          n := by
        let cl := Finset.univ.filter fun j : Fin L.spine.length ↦ IsCliqueSeg L j
        let nc := Finset.univ.filter fun j : Fin L.spine.length ↦ ¬IsCliqueSeg L j
        have hu : cl ∪ nc = Finset.univ := by
          ext j; simp only [cl, nc, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨fun _ ↦ trivial, fun _ ↦ em _⟩
        have hd : Disjoint cl nc := by
          rw [Finset.disjoint_left]; intro j h1 h2
          simp only [cl, nc, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
          exact h2 h1
        have hpart : cl.card + nc.card = L.spine.length := by
          rw [← Finset.card_union_of_disjoint hd, hu, Finset.card_univ, Fintype.card_fin]
        have hcl_eq : cl.card = numCliqueSegs L := (numCliqueSegs_eq L).symm
        have hsp_ub := spine_length_le_numCliqueSegs_add_card L
        change nc.card ≤ n
        omega
      have hmid_card : max iu iv - min iu iv - 1 ≤ midRange.card := by
        by_cases hlt : min iu iv + 1 < max iu iv
        · have hbij : midRange.card = max iu iv - (min iu iv + 1) := by
            refine (Finset.card_bij (fun (j : Fin L.spine.length) _ ↦ j.val) ?_
              (fun _ _ _ _ h ↦ Fin.ext h) ?_).trans (Nat.card_Ico (min iu iv + 1) (max iu iv))
            · intro j hj
              simp only [midRange, Finset.mem_filter, Finset.mem_univ, true_and] at hj
              exact Finset.mem_Ico.mpr ⟨by omega, hj.2⟩
            · intro b hb
              rw [Finset.mem_Ico] at hb
              have hmax_lt : max iu iv < L.spine.length := by
                have := (L.segIdx (Sum.inl u)).isLt; have := (L.segIdx (Sum.inl v)).isLt; omega
              refine ⟨⟨b, by omega⟩, ?_, rfl⟩
              simp only [midRange, Finset.mem_filter, Finset.mem_univ, true_and]; omega
          omega
        · omega
      -- Also seg(u) and seg(v) are non-clique! If iu ≠ iv, midRange ∪ {seg(u), seg(v)} ⊆ nc
      have hmid_le : midRange.card ≤ n := Finset.card_le_card hsub_nc |>.trans hnc_le_n
      by_cases hsame_seg : iu = iv
      · have : Int.natAbs ((iu : ℤ) - (iv : ℤ)) = 0 := by rw [hsame_seg]; simp
        omega
      · have hsub_ext : insert (L.segIdx (Sum.inl u)) (insert (L.segIdx (Sum.inl v)) midRange) ⊆
            Finset.univ.filter fun j : Fin L.spine.length ↦ ¬IsCliqueSeg L j := by
          intro j hj
          simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
          rcases hj with rfl | rfl | hm
          · intro hcl; have := isCliqueSeg_iff.mp hcl (Sum.inl u) rfl; simp at this
          · intro hcl; have := isCliqueSeg_iff.mp hcl (Sum.inl v) rfl; simp at this
          · exact hgap_nc j (Finset.mem_filter.mp hm).2.1 (Finset.mem_filter.mp hm).2.2
        have hu_not : L.segIdx (Sum.inl u) ∉ insert (L.segIdx (Sum.inl v)) midRange := by
          simp only [Finset.mem_insert, midRange, Finset.mem_filter, Finset.mem_univ, true_and]
          rintro (heq | ⟨h1, h2⟩)
          · exact hsame_seg (congrArg Fin.val heq)
          · omega
        have hv_not : L.segIdx (Sum.inl v) ∉ midRange := by
          simp only [midRange, Finset.mem_filter, Finset.mem_univ, true_and]; omega
        have hcard_ext := Finset.card_le_card hsub_ext
        rw [Finset.card_insert_of_notMem hu_not, Finset.card_insert_of_notMem hv_not] at hcard_ext
        omega
  have hdist_any : ∀ u v : V, L.toSimpleGraph.dist (Sum.inl u) (Sum.inl v) ≤ ℓ + 2 * n + 4 := by
    intro u v
    by_cases huv : u = v
    · subst huv; simp [SimpleGraph.dist_self]
    · rw [L.dist_toSimpleGraph (fun h ↦ huv (Sum.inl.inj h))]
      have h1 := (L.segIdx (Sum.inl u)).isLt
      have h2 := (L.segIdx (Sum.inl v)).isLt
      have h3 : (if L.IsLeg (Sum.inl u) then 1 else 0) ≤ 1 := by split_ifs <;> omega
      have h4 : (if L.IsLeg (Sum.inl v) then 1 else 0) ≤ 1 := by split_ifs <;> omega
      omega
  have h2 := two_mul_graphCost (embedG G r) L.toSimpleGraph
  have hupper :
      (∑ x : V ⊕ Fin r, ∑ y : V ⊕ Fin r,
        if (embedG G r).Adj x y then L.toSimpleGraph.dist x y else 0) ≤
      2 * ((G.interedges S Sᶜ).card * ℓ) + n * (n - 1) * (2 * n + 4) := by
    have hdrop :
        (∑ x : V ⊕ Fin r, ∑ y : V ⊕ Fin r,
          if (embedG G r).Adj x y then L.toSimpleGraph.dist x y else 0) =
        ∑ u : V, ∑ v : V,
          if G.Adj u v then L.toSimpleGraph.dist (Sum.inl u) (Sum.inl v) else 0 := by
      rw [Fintype.sum_sum_type]
      have hr0 : (∑ u : Fin r, ∑ y : V ⊕ Fin r,
          if (embedG G r).Adj (Sum.inr u) y then L.toSimpleGraph.dist (Sum.inr u) y else 0) = 0 :=
        Finset.sum_eq_zero fun u _ ↦ Finset.sum_eq_zero fun y _ ↦ by
          have : ¬(embedG G r).Adj (Sum.inr u) y := by simp [embedG_adj]
          simp [this]
      rw [hr0, add_zero]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      rw [Fintype.sum_sum_type]
      have hr2 : (∑ v : Fin r,
          if (embedG G r).Adj (Sum.inl u) (Sum.inr v) then
            L.toSimpleGraph.dist (Sum.inl u) (Sum.inr v) else 0) = 0 :=
        Finset.sum_eq_zero fun v _ ↦ by
          have : ¬(embedG G r).Adj (Sum.inl u) (Sum.inr v) := by simp [embedG_adj]
          simp [this]
      rw [hr2, add_zero]
      refine Finset.sum_congr rfl fun v _ ↦ by simp [embedG_adj]
    rw [hdrop]
    have hpt : ∀ u v : V,
        (if G.Adj u v then L.toSimpleGraph.dist (Sum.inl u) (Sum.inl v) else 0) ≤
        (if (u, v) ∈ G.interedges S Sᶜ then ℓ else 0) +
        (if (v, u) ∈ G.interedges S Sᶜ then ℓ else 0) +
        (if u ≠ v then 2 * n + 4 else 0) := by
      intro u v
      by_cases huv : G.Adj u v
      · have hne : u ≠ v := G.ne_of_adj huv
        simp only [huv, hne, ne_eq, not_false_eq_true, ↓reduceIte]
        by_cases huS : u ∈ S <;> by_cases hvS : v ∈ S
        · have h := hdist_same u v (Or.inl ⟨huS, hvS⟩); omega
        · have hmem : (u, v) ∈ G.interedges S Sᶜ := by
            rw [SimpleGraph.interedges_def, Finset.mem_filter, Finset.mem_product]
            exact ⟨⟨huS, Finset.mem_compl.mpr hvS⟩, huv⟩
          have h := hdist_any u v
          simp only [hmem, ↓reduceIte]; omega
        · have hmem : (v, u) ∈ G.interedges S Sᶜ := by
            rw [SimpleGraph.interedges_def, Finset.mem_filter, Finset.mem_product]
            exact ⟨⟨hvS, Finset.mem_compl.mpr huS⟩, huv.symm⟩
          have h := hdist_any u v
          simp only [hmem, ↓reduceIte]; omega
        · have h := hdist_same u v (Or.inr ⟨Finset.mem_compl.mpr huS, Finset.mem_compl.mpr hvS⟩)
          omega
      · simp only [huv, ↓reduceIte]; exact Nat.zero_le _
    have hsum_le := Finset.sum_le_sum fun u (_ : u ∈ Finset.univ) ↦
      Finset.sum_le_sum fun v (_ : v ∈ Finset.univ) ↦ hpt u v
    simp_rw [Finset.sum_add_distrib] at hsum_le
    have hcut1 : (∑ u : V, ∑ v : V, if (u, v) ∈ G.interedges S Sᶜ then ℓ else 0) =
        (G.interedges S Sᶜ).card * ℓ := by
      have hp : (∑ u : V, ∑ v : V, if (u, v) ∈ G.interedges S Sᶜ then ℓ else 0) =
          ∑ p : V × V, if p ∈ G.interedges S Sᶜ then ℓ else 0 :=
        (Fintype.sum_prod_type (fun p : V × V ↦ if p ∈ G.interedges S Sᶜ then ℓ else 0)).symm
      rw [hp, ← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
      congr 1; congr 1; ext p; simp
    have hcut2 : (∑ u : V, ∑ v : V, if (v, u) ∈ G.interedges S Sᶜ then ℓ else 0) =
        (G.interedges S Sᶜ).card * ℓ := by
      rw [Finset.sum_comm]; exact hcut1
    have hdiag : (∑ u : V, ∑ v : V, if u ≠ v then 2 * n + 4 else 0) =
        n * (n - 1) * (2 * n + 4) := by
      have hinner : ∀ u : V, (∑ v : V, if u ≠ v then 2 * n + 4 else 0) =
          (n - 1) * (2 * n + 4) := by
        intro u
        rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
        congr 1
        have hset : Finset.univ.filter (fun v : V ↦ u ≠ v) = Finset.univ.erase u := by
          ext v; simp [ne_comm]
        rw [hset, Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ]
      simp_rw [hinner, Finset.sum_const, Finset.card_univ, smul_eq_mul]
      ring
    rw [hcut1, hcut2, hdiag] at hsum_le
    omega
  have hslack : n * (n - 1) * (2 * n + 4) < 2 * ℓ := by
    have heven : 2 ∣ n * (n - 1) := by
      rcases Nat.even_or_odd n with ⟨m, hm⟩ | ⟨m, hm⟩
      · exact ⟨m * (n - 1), by rw [hm]; ring⟩
      · exact ⟨n * m, by
          have : n - 1 = 2 * m := by omega
          rw [this]; ring⟩
    rcases heven with ⟨q, hq⟩
    have hdiv : n * (n - 1) / 2 = q := by rw [hq]; omega
    change n * (n - 1) * (2 * n + 4) < 2 * gicEll n
    rw [gicEll_eq, hdiv, hq]
    nlinarith
  have hlt : k * ℓ < ((G.interedges S Sᶜ).card + 1) * ℓ := by
    have : ((G.interedges S Sᶜ).card + 1) * ℓ = (G.interedges S Sᶜ).card * ℓ + ℓ := by ring
    omega
  have hk_lt : k < (G.interedges S Sᶜ).card + 1 := Nat.lt_of_mul_lt_mul_right hlt
  omega

/-! ### Executable polynomial-time reduction & Theorem `thm:gec-NP-hardness` -/

/-- Executable polynomial-time reduction from `SimpleMaxCut` to `GiCFixed Δ` (`main.tex:738-754`).
Guards empty-graph and underflow instances to fixed constant YES/NO instances. -/
def toGiCFixed (Δ : ℕ) (x : SimpleMaxCutInstance) : GiCFixedInstance :=
  let Vlist := x.graph.distinctVertices
  let n := Vlist.length
  let ℓ := gicEll n
  let r := gicR Δ n
  let costK := fullCliqueCost Δ (n + r)
  if decide (n = 0) then
    if decide (0 < x.bound) then ⟨⟨[0, 1], [(0, 1)]⟩, 0⟩
    else ⟨⟨[0], []⟩, 0⟩
  else if decide (costK < x.bound * ℓ) then
    ⟨⟨[0, 1], [(0, 1)]⟩, 0⟩
  else
    let base := Vlist.sum + 1
    let Ulist := (List.range r).map (base + ·)
    let allV := Vlist ++ Ulist
    let edges' := (allV.flatMap fun u ↦ allV.map fun v ↦ (u, v)).filter fun p ↦
      if decide (p.1 < p.2) then
        if decide (p.1 < base) then
          if decide (p.2 < base) then
            if x.graph.adjBool p.1 p.2 then false else true
          else true
        else true
      else false
    ⟨⟨allV, edges'⟩, costK - x.bound * ℓ⟩

/-- Executable polynomial-time reduction from `SimpleMaxCut` to `GiC` (fixing `Δ = 2`). -/
def toGiC (x : SimpleMaxCutInstance) : GiCInstance :=
  let y := toGiCFixed 2 x
  ⟨y.graph, 2, y.bound⟩

private theorem fixedNo_not_mem_GiCFixed {Δ : ℕ} :
    (⟨⟨[0, 1], [(0, 1)]⟩, 0⟩ : GiCFixedInstance) ∉ GiCFixed Δ := by
  classical
  rw [mem_GiCFixed]
  dsimp only
  rintro ⟨C, hcat, hcost⟩
  have h0 : (0 : ℕ) ∈ ([0, 1] : List ℕ) := by simp
  have h1 : (1 : ℕ) ∈ ([0, 1] : List ℕ) := by simp
  let u0 : {v // v ∈ ([0, 1] : List ℕ)} := ⟨0, h0⟩
  let u1 : {v // v ∈ ([0, 1] : List ℕ)} := ⟨1, h1⟩
  have hne : u0 ≠ u1 := by
    intro h; have := congrArg Subtype.val h; dsimp only [u0, u1] at this; omega
  have hadj : (⟨[0, 1], [(0, 1)]⟩ : Graph).induced.Adj u0 u1 := by
    rw [Graph.induced_adj, Graph.toSimpleGraph_adj]
    exact ⟨by dsimp only [u0, u1]; omega, Or.inl (by simp [u0, u1])⟩
  have hconn : C.Connected :=
    ((isCaterpillar_iff).mp ((isDegreeCaterpillar_iff).mp hcat).1).1.connected
  have hdist_pos : 1 ≤ C.dist u0 u1 := hconn.pos_dist_of_ne hne
  have h2 := two_mul_graphCost (⟨[0, 1], [(0, 1)]⟩ : Graph).induced C
  let f : {v // v ∈ ([0, 1] : List ℕ)} → ℕ := fun x ↦
    ∑ y : {v // v ∈ ([0, 1] : List ℕ)},
      if (⟨[0, 1], [(0, 1)]⟩ : Graph).induced.Adj x y then C.dist x y else 0
  have h1' : (if (⟨[0, 1], [(0, 1)]⟩ : Graph).induced.Adj u0 u1 then C.dist u0 u1 else 0) ≤ f u0 :=
    Finset.single_le_sum (f := fun y ↦
        if (⟨[0, 1], [(0, 1)]⟩ : Graph).induced.Adj u0 y then C.dist u0 y else 0)
      (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ u1)
  have h2' : f u0 ≤ ∑ x : {v // v ∈ ([0, 1] : List ℕ)}, f x :=
    Finset.single_le_sum (f := f) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ u0)
  simp only [hadj, ↓reduceIte] at h1'
  change 2 * graphCost (⟨[0, 1], [(0, 1)]⟩ : Graph).induced C = ∑ x, f x at h2
  omega

private theorem fixedYes_mem_GiCFixed {Δ : ℕ} :
    (⟨⟨[0], []⟩, 0⟩ : GiCFixedInstance) ∈ GiCFixed Δ := by
  classical
  rw [mem_GiCFixed]
  dsimp only
  let u0 : {v // v ∈ ([0] : List ℕ)} := ⟨0, by simp⟩
  let L : CaterpillarLayout {v // v ∈ ([0] : List ℕ)} :=
    { spine := [u0]
      segIdx := fun _ ↦ ⟨0, by simp⟩
      spine_ne_nil := by simp
      spine_nodup := by simp
      segIdx_spine := fun i ↦
        Fin.ext (by have := i.isLt; simp only [List.length_singleton] at this; dsimp only; omega) }
  have hmax : L.HasMaxDegree Δ := by
    rw [CaterpillarLayout.hasMaxDegree_iff]
    intro i
    have hi0 : i.val = 0 := by
      have := i.isLt; simp only [L, List.length_singleton] at this; omega
    have hlegs0 : L.legs i = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro x hx
      rw [CaterpillarLayout.mem_legs] at hx
      apply hx.2
      apply Subtype.ext
      have hx0 := List.mem_singleton.mp x.2
      have hsp : (L.spineVert i).1 = 0 := by
        have := List.mem_singleton.mp (L.spineVert i).2; exact this
      omega
    rw [hlegs0, Finset.card_empty]
    simp [L]
  have hcat : IsDegreeCaterpillar Δ L.toSimpleGraph := by
    refine L.toSimpleGraph_isDegreeCaterpillar hmax (Or.inr ?_)
    exact Fintype.card_eq_one_iff.mpr ⟨u0, fun v ↦ Subtype.ext (List.mem_singleton.mp v.2)⟩
  refine ⟨L.toSimpleGraph, hcat, ?_⟩
  have h2 := two_mul_graphCost (⟨[0], []⟩ : Graph).induced L.toSimpleGraph
  have hzero : (∑ x : {v // v ∈ ([0] : List ℕ)}, ∑ y : {v // v ∈ ([0] : List ℕ)},
      if (⟨[0], []⟩ : Graph).induced.Adj x y then L.toSimpleGraph.dist x y else 0) = 0 :=
    Finset.sum_eq_zero fun x _ ↦ Finset.sum_eq_zero fun y _ ↦ by
      have hna : ¬(⟨[0], []⟩ : Graph).induced.Adj x y := fun h ↦ by
        rw [Graph.induced_adj, Graph.toSimpleGraph_adj] at h; simp at h
      simp only [hna, ↓reduceIte]
  rw [hzero] at h2
  omega

/-- Correctness of the `SimpleMaxCut → GiCFixed Δ` reduction for every `Δ ≥ 2`. -/
theorem toGiCFixed_mem_iff {Δ : ℕ} (hΔ : 2 ≤ Δ) (x : SimpleMaxCutInstance) :
    toGiCFixed Δ x ∈ GiCFixed Δ ↔ x ∈ SimpleMaxCut := by
  classical
  unfold toGiCFixed
  dsimp only
  set Vlist := x.graph.distinctVertices
  set n := Vlist.length
  set ℓ := gicEll n
  set r := gicR Δ n
  set costK := fullCliqueCost Δ (n + r)
  have hcardV : Fintype.card {v // v ∈ x.graph.vertices} = n := by
    rw [Graph.card_vertexSubtype, ← Graph.length_distinctVertices]
  by_cases hn0 : n = 0
  · simp only [hn0, decide_true, ↓reduceIte]
    have hempty : IsEmpty {v // v ∈ x.graph.vertices} :=
      Fintype.card_eq_zero_iff.mp (hcardV.trans hn0)
    by_cases hkb : 0 < x.bound
    · simp only [hkb, decide_true, ↓reduceIte]
      refine ⟨fun h ↦ absurd h fixedNo_not_mem_GiCFixed, fun hx ↦ False.elim ?_⟩
      rcases hx with ⟨S, hS⟩
      have h0 : (x.graph.induced.interedges S Sᶜ).card = 0 := by
        rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
        intro p _; exact IsEmpty.false p.1
      omega
    · simp only [hkb, decide_false, Bool.false_eq_true, ↓reduceIte]
      refine ⟨fun _ ↦ ⟨∅, by omega⟩, fun _ ↦ fixedYes_mem_GiCFixed⟩
  · have hn_pos : 1 ≤ Fintype.card {v // v ∈ x.graph.vertices} := by omega
    simp only [hn0, decide_false, Bool.false_eq_true, ↓reduceIte]
    by_cases hunder : costK < x.bound * ℓ
    · simp only [hunder, decide_true, ↓reduceIte]
      refine ⟨fun h ↦ absurd h fixedNo_not_mem_GiCFixed, fun hx ↦ False.elim ?_⟩
      rcases hx with ⟨S, hS⟩
      obtain ⟨C, _, hC⟩ := gic_forward_core hΔ x.graph.induced hn_pos S hS
      have hℓ_eq : gicEll (Fintype.card {v // v ∈ x.graph.vertices}) = ℓ := by rw [hcardV]
      have hcostK_eq : fullCliqueCost Δ (Fintype.card {v // v ∈ x.graph.vertices} +
          gicR Δ (Fintype.card {v // v ∈ x.graph.vertices})) = costK := by rw [hcardV]
      rw [hℓ_eq, hcostK_eq] at hC
      omega
    · simp only [hunder, decide_false, Bool.false_eq_true, ↓reduceIte]
      set base := Vlist.sum + 1
      set Ulist := (List.range r).map (base + ·)
      set allV := Vlist ++ Ulist
      set edges' := (allV.flatMap fun u ↦ allV.map fun v ↦ (u, v)).filter fun p ↦
        if decide (p.1 < p.2) then
          if decide (p.1 < base) then
            if decide (p.2 < base) then
              if x.graph.adjBool p.1 p.2 then false else true
            else true
          else true
        else false
      let G' : Graph := ⟨allV, edges'⟩
      let r' := gicR Δ (Fintype.card {v // v ∈ x.graph.vertices})
      have hr'_eq : r' = r := by dsimp only [r']; rw [hcardV]
      have hlt_base : ∀ v ∈ Vlist, v < base := fun v hv ↦ by
        have := List.le_sum_of_mem hv; omega
      let φ_fun : ({v // v ∈ x.graph.vertices} ⊕ Fin r') → {w // w ∈ allV}
        | Sum.inl v => ⟨v.1, List.mem_append_left _ (Graph.mem_distinctVertices.mpr v.2)⟩
        | Sum.inr i => ⟨base + i.val, List.mem_append_right _
            (List.mem_map.mpr ⟨i.val, List.mem_range.mpr (hr'_eq ▸ i.isLt), rfl⟩)⟩
      have hφ_inj : Function.Injective φ_fun := by
        intro a b hab
        cases a with
        | inl v₁ =>
          cases b with
          | inl v₂ =>
            have hval : v₁.1 = v₂.1 := congrArg (fun x : {w // w ∈ allV} ↦ x.1) hab
            exact congrArg Sum.inl (Subtype.ext hval)
          | inr i₂ =>
            have h1 := hlt_base v₁.1 (Graph.mem_distinctVertices.mpr v₁.2)
            have h2 : v₁.1 = base + i₂.val := congrArg Subtype.val hab
            omega
        | inr i₁ =>
          cases b with
          | inl v₂ =>
            have h1 := hlt_base v₂.1 (Graph.mem_distinctVertices.mpr v₂.2)
            have h2 : base + i₁.val = v₂.1 := congrArg Subtype.val hab
            omega
          | inr i₂ =>
            have h2 : base + i₁.val = base + i₂.val := congrArg Subtype.val hab
            exact congrArg Sum.inr (Fin.ext (by omega))
      have hφ_surj : Function.Surjective φ_fun := by
        rintro ⟨w, hw⟩
        rcases List.mem_append.mp hw with hwV | hwU
        · exact ⟨Sum.inl ⟨w, Graph.mem_distinctVertices.mp hwV⟩, rfl⟩
        · rcases List.mem_map.mp hwU with ⟨i, hi, rfl⟩
          exact ⟨Sum.inr ⟨i, hr'_eq.symm ▸ List.mem_range.mp hi⟩, rfl⟩
      let φ_eq : ({v // v ∈ x.graph.vertices} ⊕ Fin r') ≃ {w // w ∈ allV} :=
        Equiv.ofBijective φ_fun ⟨hφ_inj, hφ_surj⟩
      have hφ_iso : (embedG x.graph.induced r')ᶜ ≃g G'.induced :=
        { toEquiv := φ_eq
          map_rel_iff' := by
            intro a b
            change G'.induced.Adj (φ_fun a) (φ_fun b) ↔ (embedG x.graph.induced r')ᶜ.Adj a b
            rw [Graph.induced_adj, Graph.toSimpleGraph_adj, SimpleGraph.compl_adj]
            have hmem_e : ∀ u v : ℕ, u ∈ allV → v ∈ allV →
                ((u, v) ∈ edges' ↔
                  u < v ∧ ¬(u < base ∧ v < base ∧ x.graph.toSimpleGraph.Adj u v)) := by
              intro u v hu hv
              simp only [edges', List.mem_filter, List.mem_flatMap, List.mem_map, Prod.mk.injEq]
              constructor
              · rintro ⟨_, hcond⟩
                by_cases hlt : u < v
                · simp only [hlt, decide_true, ↓reduceIte] at hcond
                  refine ⟨hlt, ?_⟩
                  rintro ⟨hu1, hv1, hadj⟩
                  have hbt := (x.graph.adjBool_eq_true_iff u v).mpr hadj
                  simp only [hu1, hv1, hbt, decide_true, ↓reduceIte, Bool.false_eq_true] at hcond
                · simp only [hlt, decide_false, Bool.false_eq_true, ↓reduceIte] at hcond
              · rintro ⟨hlt, hnot⟩
                refine ⟨⟨u, hu, v, hv, rfl, rfl⟩, ?_⟩
                simp only [hlt, decide_true, ↓reduceIte]
                by_cases hu1 : u < base
                · simp only [hu1, decide_true, ↓reduceIte]
                  by_cases hv1 : v < base
                  · simp only [hv1, decide_true, ↓reduceIte]
                    have hbf : x.graph.adjBool u v = false :=
                      (x.graph.adjBool_eq_false_iff u v).mpr (fun hadj ↦ hnot ⟨hu1, hv1, hadj⟩)
                    simp [hbf]
                  · simp [hv1]
                · simp [hu1]
            have hne_iff : (φ_fun a).1 ≠ (φ_fun b).1 ↔ a ≠ b :=
              ⟨fun h hab ↦ h (by rw [hab]), fun h heq ↦ h (hφ_inj (Subtype.ext heq))⟩
            rw [hmem_e _ _ (φ_fun a).2 (φ_fun b).2, hmem_e _ _ (φ_fun b).2 (φ_fun a).2, hne_iff]
            have hsym_adj : x.graph.toSimpleGraph.Adj (φ_fun b).1 (φ_fun a).1 ↔
                x.graph.toSimpleGraph.Adj (φ_fun a).1 (φ_fun b).1 :=
              ⟨fun h ↦ h.symm, fun h ↦ h.symm⟩
            have hG_iff : ((φ_fun a).1 < base ∧ (φ_fun b).1 < base ∧
                x.graph.toSimpleGraph.Adj (φ_fun a).1 (φ_fun b).1) ↔
                (embedG x.graph.induced r').Adj a b := by
              cases a with
              | inl u =>
                cases b with
                | inl v =>
                  have hu1 := hlt_base u.1 (Graph.mem_distinctVertices.mpr u.2)
                  have hv1 := hlt_base v.1 (Graph.mem_distinctVertices.mpr v.2)
                  simp only [φ_fun, hu1, hv1, true_and, embedG_adj]
                  exact ⟨fun h ↦ ⟨u, v, rfl, rfl, h⟩,
                    by rintro ⟨u', v', hu', hv', h⟩
                       cases hu'; cases hv'; exact h⟩
                | inr j =>
                  simp only [φ_fun, embedG_adj]
                  refine ⟨fun h ↦ by omega, by rintro ⟨_, _, _, h, _⟩; cases h⟩
              | inr i =>
                simp only [φ_fun, embedG_adj]
                refine ⟨fun h ↦ by omega, by rintro ⟨_, _, h, _, _⟩; cases h⟩
            constructor
            · rintro ⟨hne, (⟨_, hna⟩ | ⟨_, hnb⟩)⟩
              · exact ⟨hne, fun h ↦ hna (hG_iff.mpr h)⟩
              · exact ⟨hne, fun h ↦ hnb (by
                  have := hG_iff.mpr h; exact ⟨this.2.1, this.1, hsym_adj.mpr this.2.2⟩)⟩
            · rintro ⟨hne, hna⟩
              refine ⟨hne, ?_⟩
              have hne_nat : (φ_fun a).1 ≠ (φ_fun b).1 := hne_iff.mpr hne
              rcases lt_or_gt_of_ne hne_nat with hlt | hgt
              · exact Or.inl ⟨hlt, fun h ↦ hna (hG_iff.mp h)⟩
              · exact Or.inr ⟨hgt, fun h ↦ hna (hG_iff.mp ⟨h.2.1, h.1, hsym_adj.mp h.2.2⟩)⟩ }
      have hℓ_eq : gicEll (Fintype.card {v // v ∈ x.graph.vertices}) = ℓ := by rw [hcardV]
      have hcostK_eq :
          fullCliqueCost Δ (Fintype.card {v // v ∈ x.graph.vertices} + r') = costK := by
        dsimp only [r']; rw [hcardV]
      rw [mem_GiCFixed]
      dsimp only
      constructor
      · rintro ⟨C', hC'_cat, hC'_cost⟩
        let C : SimpleGraph ({v // v ∈ x.graph.vertices} ⊕ Fin r') := C'.comap hφ_iso.toEquiv
        let eC : C ≃g C' :=
          { toEquiv := hφ_iso.toEquiv
            map_rel_iff' := Iff.rfl }
        have hC_cat : IsDegreeCaterpillar Δ C := (isDegreeCaterpillar_iso eC).mpr hC'_cat
        have hC_cost : graphCost (embedG x.graph.induced r')ᶜ C = graphCost G'.induced C' := by
          have h2a := two_mul_graphCost (embedG x.graph.induced r')ᶜ C
          have h2b := two_mul_graphCost G'.induced C'
          have hsum :
              (∑ a : {v // v ∈ x.graph.vertices} ⊕ Fin r',
                ∑ b : {v // v ∈ x.graph.vertices} ⊕ Fin r',
                if (embedG x.graph.induced r')ᶜ.Adj a b then C.dist a b else 0) =
              ∑ u : {w // w ∈ allV}, ∑ v : {w // w ∈ allV},
                if G'.induced.Adj u v then C'.dist u v else 0 := by
            symm
            rw [← Equiv.sum_comp hφ_iso.toEquiv]
            refine Finset.sum_congr rfl fun a _ ↦ ?_
            rw [← Equiv.sum_comp hφ_iso.toEquiv]
            refine Finset.sum_congr rfl fun b _ ↦ ?_
            have hadj : G'.induced.Adj (hφ_iso.toEquiv a) (hφ_iso.toEquiv b) ↔
                (embedG x.graph.induced r')ᶜ.Adj a b := hφ_iso.map_rel_iff
            have hdist : C'.dist (hφ_iso.toEquiv a) (hφ_iso.toEquiv b) = C.dist a b :=
              eC.dist_eq a b
            simp only [hadj]
            split_ifs
            · exact hdist
            · rfl
          rw [← hsum] at h2b
          omega
        have hW : graphCost (embedG x.graph.induced r')ᶜ C +
            x.bound * gicEll (Fintype.card {v // v ∈ x.graph.vertices}) ≤
            fullCliqueCost Δ (Fintype.card {v // v ∈ x.graph.vertices} + r') := by
          have hC'_le : graphCost G'.induced C' ≤ costK - x.bound * ℓ := hC'_cost
          rw [hC_cost, hℓ_eq, hcostK_eq]
          omega
        obtain ⟨S, hS⟩ := gic_backward_core hΔ x.graph.induced hn_pos hC_cat hW
        exact ⟨S, hS⟩
      · rintro ⟨S, hS⟩
        obtain ⟨C, hC_cat, hC_cost⟩ := gic_forward_core hΔ x.graph.induced hn_pos S hS
        let C' : SimpleGraph {w // w ∈ allV} := C.comap hφ_iso.toEquiv.symm
        let eC : C ≃g C' :=
          { toEquiv := hφ_iso.toEquiv
            map_rel_iff' := by
              intro a b
              change C.Adj (hφ_iso.toEquiv.symm (hφ_iso.toEquiv a))
                (hφ_iso.toEquiv.symm (hφ_iso.toEquiv b)) ↔ C.Adj a b
              rw [hφ_iso.toEquiv.symm_apply_apply, hφ_iso.toEquiv.symm_apply_apply] }
        have hC'_cat : IsDegreeCaterpillar Δ C' := (isDegreeCaterpillar_iso eC).mp hC_cat
        have hC'_cost : graphCost G'.induced C' = graphCost (embedG x.graph.induced r')ᶜ C := by
          have h2a := two_mul_graphCost (embedG x.graph.induced r')ᶜ C
          have h2b := two_mul_graphCost G'.induced C'
          have hsum :
              (∑ u : {w // w ∈ allV}, ∑ v : {w // w ∈ allV},
                if G'.induced.Adj u v then C'.dist u v else 0) =
              ∑ a : {v // v ∈ x.graph.vertices} ⊕ Fin r',
                ∑ b : {v // v ∈ x.graph.vertices} ⊕ Fin r',
                if (embedG x.graph.induced r')ᶜ.Adj a b then C.dist a b else 0 := by
            rw [← Equiv.sum_comp hφ_iso.toEquiv]
            refine Finset.sum_congr rfl fun a _ ↦ ?_
            rw [← Equiv.sum_comp hφ_iso.toEquiv]
            refine Finset.sum_congr rfl fun b _ ↦ ?_
            have hadj : G'.induced.Adj (hφ_iso.toEquiv a) (hφ_iso.toEquiv b) ↔
                (embedG x.graph.induced r')ᶜ.Adj a b := hφ_iso.map_rel_iff
            have hdist : C'.dist (hφ_iso.toEquiv a) (hφ_iso.toEquiv b) = C.dist a b :=
              eC.dist_eq a b
            simp only [hadj]
            split_ifs
            · exact hdist
            · rfl
          rw [hsum] at h2b
          omega
        refine ⟨C', hC'_cat, ?_⟩
        change graphCost G'.induced C' ≤ costK - x.bound * ℓ
        rw [hC'_cost]
        have hC_cost' : graphCost (embedG x.graph.induced r')ᶜ C + x.bound * ℓ ≤ costK := by
          simpa only [r', hℓ_eq, hcostK_eq] using hC_cost
        omega

/-- Polynomial-time computability of the reduction `toGiCFixed Δ` for every fixed `Δ : ℕ`. -/
theorem computableInPolyTime_toGiCFixed (Δ : ℕ) :
    ComputableInPolyTime (toGiCFixed Δ) encSimpleMaxCut encGiCFixed := by
  have hmulB : ∀ {α : Type} {enc : α ↪ List Bool} {f g : α → ℕ},
      ComputableInPolyTime f enc encNat → ComputableInPolyTime g enc encNat →
      ComputableInPolyTime (fun a ↦ f a * g a) enc encNat := fun hf hg ↦
    binary_mul.comp (hf.prod hg)
  have hG : ComputableInPolyTime (fun x : SimpleMaxCutInstance ↦ x.graph)
      encSimpleMaxCut encGraph := encSimpleMaxCut_graph_polyTime id'
  have hk : ComputableInPolyTime (fun x : SimpleMaxCutInstance ↦ x.bound)
      encSimpleMaxCut encNat := encSimpleMaxCut_bound_polyTime id'
  have hVlist : ComputableInPolyTime (fun x : SimpleMaxCutInstance ↦ x.graph.distinctVertices)
      encSimpleMaxCut (encList encNat) := Graph.computableInPolyTime_distinctVertices.comp hG
  have hn_u : ComputableInPolyTime
      (fun x : SimpleMaxCutInstance ↦ x.graph.distinctVertices.length)
      encSimpleMaxCut encUnary := (length_list encNat).comp hVlist
  have hn_b : ComputableInPolyTime
      (fun x : SimpleMaxCutInstance ↦ x.graph.distinctVertices.length)
      encSimpleMaxCut encNat := unary_to_binary.comp hn_u
  have hℓ_u : ComputableInPolyTime
      (fun x : SimpleMaxCutInstance ↦ gicEll x.graph.distinctVertices.length)
      encSimpleMaxCut encUnary := by
    have hfun : (fun x : SimpleMaxCutInstance ↦ gicEll x.graph.distinctVertices.length) =
        fun x ↦ (x.graph.distinctVertices.length * (x.graph.distinctVertices.length - 1) / 2) *
          (4 * x.graph.distinctVertices.length + 7) + 1 := by
      funext x; exact gicEll_eq _
    rw [hfun]
    exact unary_add'
      (unary_mul'
        (unary_div' (unary_mul' hn_u (unary_sub' hn_u (const 1))) (const 2))
        (unary_add' (unary_mul' (const 4) hn_u) (const 7)))
      (const 1)
  have hℓ_b : ComputableInPolyTime
      (fun x : SimpleMaxCutInstance ↦ gicEll x.graph.distinctVertices.length)
      encSimpleMaxCut encNat := unary_to_binary.comp hℓ_u
  have hr_u : ComputableInPolyTime
      (fun x : SimpleMaxCutInstance ↦ gicR Δ x.graph.distinctVertices.length)
      encSimpleMaxCut encUnary := by
    have hfun : (fun x : SimpleMaxCutInstance ↦ gicR Δ x.graph.distinctVertices.length) =
        fun x ↦ gicEll x.graph.distinctVertices.length * (Δ - 1) + 2 := by
      funext x; exact gicR_eq Δ _
    rw [hfun]
    exact unary_add' (unary_mul' hℓ_u (const (Δ - 1))) (const 2)
  have hr_b : ComputableInPolyTime
      (fun x : SimpleMaxCutInstance ↦ gicR Δ x.graph.distinctVertices.length)
      encSimpleMaxCut encNat := unary_to_binary.comp hr_u
  have hcostK : ComputableInPolyTime
      (fun x : SimpleMaxCutInstance ↦
        fullCliqueCost Δ (x.graph.distinctVertices.length +
          gicR Δ x.graph.distinctVertices.length))
      encSimpleMaxCut encNat :=
    (computableInPolyTime_fullCliqueCost Δ).comp (binary_add' hn_b hr_b)
  have hbase : ComputableInPolyTime
      (fun x : SimpleMaxCutInstance ↦ x.graph.distinctVertices.sum + 1)
      encSimpleMaxCut encNat :=
    binary_add' (binary_sum.comp hVlist) (const 1)
  have hrange : ComputableInPolyTime
      (fun x : SimpleMaxCutInstance ↦ List.range (gicR Δ x.graph.distinctVertices.length))
      encSimpleMaxCut (encList encUnary) := unary_range' hr_u
  have hUlist : ComputableInPolyTime
      (fun x : SimpleMaxCutInstance ↦
        (List.range (gicR Δ x.graph.distinctVertices.length)).map
          ((x.graph.distinctVertices.sum + 1) + ·))
      encSimpleMaxCut (encList encNat) :=
    mapWith
      (binary_add' (fst encNat encUnary) (unary_to_binary.comp (snd encNat encUnary)))
      hbase hrange
  have hallV : ComputableInPolyTime
      (fun x : SimpleMaxCutInstance ↦
        x.graph.distinctVertices ++
          (List.range (gicR Δ x.graph.distinctVertices.length)).map
            ((x.graph.distinctVertices.sum + 1) + ·))
      encSimpleMaxCut (encList encNat) :=
    (listAppend encNat).comp (hVlist.prod hUlist)
  have hallPairs : ComputableInPolyTime
      (fun x : SimpleMaxCutInstance ↦
        let allV := x.graph.distinctVertices ++
          (List.range (gicR Δ x.graph.distinctVertices.length)).map
            ((x.graph.distinctVertices.sum + 1) + ·)
        allV.flatMap fun u ↦ allV.map fun v ↦ (u, v))
      encSimpleMaxCut (encList (encPair encNat encNat)) :=
    flatMapWith
      (mapWith
        (f := fun p : ℕ × ℕ ↦ (p.1, p.2))
        id' (snd (encList encNat) encNat) (fst (encList encNat) encNat))
      hallV hallV
  have hpred : ComputableInPolyTime
      (fun q : (SimpleMaxCutInstance × ℕ) × (ℕ × ℕ) ↦
        if decide (q.2.1 < q.2.2) then
          if decide (q.2.1 < q.1.2) then
            if decide (q.2.2 < q.1.2) then
              if q.1.1.graph.adjBool q.2.1 q.2.2 then false else true
            else true
          else true
        else false)
      (encPair (encPair encSimpleMaxCut encNat) (encPair encNat encNat)) encBool := by
    let encQ := encPair (encPair encSimpleMaxCut encNat) (encPair encNat encNat)
    have hq1 : ComputableInPolyTime
        (fun q : (SimpleMaxCutInstance × ℕ) × (ℕ × ℕ) ↦ q.1)
        encQ (encPair encSimpleMaxCut encNat) :=
      fst (encPair encSimpleMaxCut encNat) (encPair encNat encNat)
    have hq2 : ComputableInPolyTime
        (fun q : (SimpleMaxCutInstance × ℕ) × (ℕ × ℕ) ↦ q.2)
        encQ (encPair encNat encNat) :=
      snd (encPair encSimpleMaxCut encNat) (encPair encNat encNat)
    have hqG : ComputableInPolyTime
        (fun q : (SimpleMaxCutInstance × ℕ) × (ℕ × ℕ) ↦ q.1.1.graph)
        encQ encGraph := hG.comp ((fst encSimpleMaxCut encNat).comp hq1)
    have hqB : ComputableInPolyTime
        (fun q : (SimpleMaxCutInstance × ℕ) × (ℕ × ℕ) ↦ q.1.2)
        encQ encNat := (snd encSimpleMaxCut encNat).comp hq1
    have hp1 : ComputableInPolyTime
        (fun q : (SimpleMaxCutInstance × ℕ) × (ℕ × ℕ) ↦ q.2.1)
        encQ encNat := (fst encNat encNat).comp hq2
    have hp2 : ComputableInPolyTime
        (fun q : (SimpleMaxCutInstance × ℕ) × (ℕ × ℕ) ↦ q.2.2)
        encQ encNat := (snd encNat encNat).comp hq2
    have hadj := Graph.computableInPolyTime_adjBool_comp hqG hp1 hp2
    exact ite' (binary_lt' hp1 hp2)
      (ite' (binary_lt' hp1 hqB)
        (ite' (binary_lt' hp2 hqB)
          (ite' hadj (const false) (const true))
          (const true))
        (const true))
      (const false)
  have hedges' : ComputableInPolyTime
      (fun x : SimpleMaxCutInstance ↦
        let base := x.graph.distinctVertices.sum + 1
        let allV := x.graph.distinctVertices ++
          (List.range (gicR Δ x.graph.distinctVertices.length)).map (base + ·)
        (allV.flatMap fun u ↦ allV.map fun v ↦ (u, v)).filter fun p ↦
          if decide (p.1 < p.2) then
            if decide (p.1 < base) then
              if decide (p.2 < base) then
                if x.graph.adjBool p.1 p.2 then false else true
              else true
            else true
          else false)
      encSimpleMaxCut (encList (encPair encNat encNat)) :=
    filterWith hpred (id'.prod hbase) hallPairs
  have hmain : ComputableInPolyTime
      (fun x : SimpleMaxCutInstance ↦
        let Vlist := x.graph.distinctVertices
        let n := Vlist.length
        let ℓ := gicEll n
        let r := gicR Δ n
        let costK := fullCliqueCost Δ (n + r)
        let base := Vlist.sum + 1
        let Ulist := (List.range r).map (base + ·)
        let allV := Vlist ++ Ulist
        let edges' := (allV.flatMap fun u ↦ allV.map fun v ↦ (u, v)).filter fun p ↦
          if decide (p.1 < p.2) then
            if decide (p.1 < base) then
              if decide (p.2 < base) then
                if x.graph.adjBool p.1 p.2 then false else true
              else true
            else true
          else false
        (⟨⟨allV, edges'⟩, costK - x.bound * ℓ⟩ : GiCFixedInstance))
      encSimpleMaxCut encGiCFixed :=
    encGiCFixed_mk_polyTime
      (encGraph_mk_polyTime hallV hedges')
      (binary_sub' hcostK (hmulB hk hℓ_b))
  have hb_n0 : ComputableInPolyTime
      (fun x : SimpleMaxCutInstance ↦ decide (x.graph.distinctVertices.length = 0))
      encSimpleMaxCut encBool := by
    have hfun : (fun x : SimpleMaxCutInstance ↦ decide (x.graph.distinctVertices.length = 0)) =
        fun x ↦ decide (x.graph.distinctVertices.length < 1) := by
      funext x; simp only [Nat.lt_one_iff]
    rw [hfun]
    exact binary_lt' hn_b (const 1)
  have hb_kpos : ComputableInPolyTime
      (fun x : SimpleMaxCutInstance ↦ decide (0 < x.bound))
      encSimpleMaxCut encBool := binary_lt' (const 0) hk
  have hb_under : ComputableInPolyTime
      (fun x : SimpleMaxCutInstance ↦
        decide (fullCliqueCost Δ (x.graph.distinctVertices.length +
          gicR Δ x.graph.distinctVertices.length) <
          x.bound * gicEll x.graph.distinctVertices.length))
      encSimpleMaxCut encBool := binary_lt' hcostK (hmulB hk hℓ_b)
  exact ite' hb_n0
    (ite' hb_kpos (const (⟨⟨[0, 1], [(0, 1)]⟩, 0⟩ : GiCFixedInstance))
      (const (⟨⟨[0], []⟩, 0⟩ : GiCFixedInstance)))
    (ite' hb_under (const (⟨⟨[0, 1], [(0, 1)]⟩, 0⟩ : GiCFixedInstance)) hmain)

/-- **Theorem `thm:gec-NP-hardness`** (`main.tex:728-732`, fixed-degree form):
for every fixed `Δ ≥ 2`, `GiCFixed Δ` is NP-hard via a polynomial-time reduction from
`SimpleMaxCut`. -/
theorem gicFixed_npHard (Δ : ℕ) (hΔ : 2 ≤ Δ) : NPHard encGiCFixed (GiCFixed Δ) :=
  SimpleMaxCut_npHard.trans ⟨toGiCFixed Δ, computableInPolyTime_toGiCFixed Δ,
    fun x ↦ (toGiCFixed_mem_iff hΔ x).symm⟩

/-- **Theorem `thm:gec-NP-hardness`** (`main.tex:728-732`, general `GiC` form):
`GiC` is NP-hard via a polynomial-time reduction from `SimpleMaxCut`. -/
theorem gic_npHard : NPHard encGiC GiC := by
  refine (gicFixed_npHard 2 le_rfl).trans ⟨fun y ↦ ⟨y.graph, 2, y.bound⟩, ?_, ?_⟩
  · exact encGiC_mk_polyTime (encGiCFixed_graph_polyTime id') (const 2)
      (encGiCFixed_bound_polyTime id')
  · intro y
    simp only [mem_GiC, mem_GiCFixed, le_refl, true_and]

end

end Papers.arxiv_2608_24510
