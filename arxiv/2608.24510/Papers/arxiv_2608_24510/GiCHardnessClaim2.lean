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

public import Papers.arxiv_2608_24510.GiCHardnessClaim1

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Int.NatAbs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Claim 2 for `GiC` NP-Hardness: Eliminating Middle Vertices

This module proves **Claim 2** of **Theorem `thm:gec-NP-hardness`** (`main.tex:903-956`):
given a layout `L₀` on `V ⊕ Fin r` (`r = gicR Δ n`) with `L₀.HasMaxDegree Δ` and
`numCliqueSegs L₀ ≤ gicEll n + n + 3`, there exists a layout `L` with `L.HasMaxDegree Δ`,
`numCliqueSegs L ≤ gicEll n + n + 3`, `graphCost (embedG G r) L₀ ≤ graphCost (embedG G r) L`,
and `midSet L = ∅`.
-/

namespace Papers.arxiv_2608_24510

open SimpleGraph

public section

/-- The spine length of any layout on `V ⊕ Fin r` is at most `numCliqueSegs L + |V|`. -/
theorem spine_length_le_numCliqueSegs_add_card {V : Type*} [Fintype V] {r : ℕ}
    (L : CaterpillarLayout (V ⊕ Fin r)) :
    L.spine.length ≤ numCliqueSegs L + Fintype.card V := by
  classical
  let cl := Finset.univ.filter fun j : Fin L.spine.length ↦ IsCliqueSeg L j
  let nonCl := Finset.univ.filter fun j : Fin L.spine.length ↦ ¬IsCliqueSeg L j
  have hcl : cl.card = numCliqueSegs L := (numCliqueSegs_eq L).symm
  have hpart : cl.card + nonCl.card = L.spine.length := by
    have hu : cl ∪ nonCl = Finset.univ := by
      ext j; simp only [cl, nonCl, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun _ ↦ trivial, fun _ ↦ em _⟩
    have hd : Disjoint cl nonCl := by
      rw [Finset.disjoint_left]
      intro j h1 h2
      simp only [cl, nonCl, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
      exact h2 h1
    rw [← Finset.card_union_of_disjoint hd, hu, Finset.card_univ, Fintype.card_fin]
  have hnonCl_le : nonCl.card ≤ Fintype.card V := by
    by_cases hneV : Nonempty V
    · obtain ⟨v0⟩ := hneV
      have hex_V : ∀ j ∈ nonCl, ∃ v : V, L.segIdx (Sum.inl v) = j := by
        intro j hj
        simp only [nonCl, Finset.mem_filter, Finset.mem_univ, true_and, isCliqueSeg_iff] at hj
        push Not at hj
        rcases hj with ⟨x, hseg, hnotr⟩
        cases x with
        | inl v => exact ⟨v, hseg⟩
        | inr _ => simp at hnotr
      choose f hf using hex_V
      calc
        nonCl.card ≤ (Finset.univ : Finset V).card :=
          Finset.card_le_card_of_injOn (fun j ↦ if h : j ∈ nonCl then f j h else v0)
            (fun _ _ ↦ Finset.mem_univ _)
            (fun j₁ h₁ j₂ h₂ heq ↦ by
              have h₁' : j₁ ∈ nonCl := h₁
              have h₂' : j₂ ∈ nonCl := h₂
              simp only [h₁', h₂', ↓reduceDIte] at heq
              rw [← hf j₁ h₁', ← hf j₂ h₂', heq])
        _ = Fintype.card V := Finset.card_univ
    · have hempty : nonCl = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro j hj
        simp only [nonCl, Finset.mem_filter, Finset.mem_univ, true_and] at hj
        apply hj
        rw [isCliqueSeg_iff]
        intro x _
        cases x with
        | inl v => exact absurd ⟨v⟩ hneV
        | inr _ => rfl
      rw [hempty, Finset.card_empty]; exact Nat.zero_le _
  omega

/-- Moving a clique leg (`u.isRight = true`) does not change `graphCost (embedG G r) _`. -/
private theorem graphCost_embedG_moveLeg_isRight {V : Type*} [Fintype V] (G : SimpleGraph V)
    (r : ℕ) (L : CaterpillarLayout (V ⊕ Fin r)) {u : V ⊕ Fin r} (hu : L.IsLeg u)
    (hu_cl : u.isRight = true) (j : Fin L.spine.length) :
    graphCost (embedG G r) (L.moveLeg u hu j).toSimpleGraph =
      graphCost (embedG G r) L.toSimpleGraph := by
  classical
  have h1 := two_mul_graphCost (embedG G r) (L.moveLeg u hu j).toSimpleGraph
  have h2 := two_mul_graphCost (embedG G r) L.toSimpleGraph
  have hsum :
      (∑ x : V ⊕ Fin r, ∑ y : V ⊕ Fin r,
        if (embedG G r).Adj x y then (L.moveLeg u hu j).toSimpleGraph.dist x y else 0) =
      ∑ x : V ⊕ Fin r, ∑ y : V ⊕ Fin r,
        if (embedG G r).Adj x y then L.toSimpleGraph.dist x y else 0 := by
    refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
    by_cases hadj : (embedG G r).Adj x y
    · simp only [hadj, ↓reduceIte]
      rcases embedG_adj.mp hadj with ⟨a, b, rfl, rfl, hab⟩
      have hne : (Sum.inl a : V ⊕ Fin r) ≠ Sum.inl b := fun h ↦
        G.loopless.irrefl a (Sum.inl.inj h ▸ hab)
      have hxu : (Sum.inl a : V ⊕ Fin r) ≠ u := fun h ↦ by subst h; simp at hu_cl
      have hyu : (Sum.inl b : V ⊕ Fin r) ≠ u := fun h ↦ by subst h; simp at hu_cl
      rw [(L.moveLeg u hu j).dist_toSimpleGraph hne, L.dist_toSimpleGraph hne]
      simp only [L.moveLeg_segIdx_of_ne hu j hxu, L.moveLeg_segIdx_of_ne hu j hyu,
        L.moveLeg_isLeg hu j]
    · simp only [hadj, ↓reduceIte]
  omega

/-- Swap an interior non-clique segment `p` with a clique segment `q` (`p ≠ q`), rebalancing one
clique leg back to `q` if `q` was outermost with `Δ - 1` legs. -/
private theorem swap_and_rebalance_clique_leg {V : Type*} [Fintype V] {Δ : ℕ} (hΔ : 2 ≤ Δ)
    (G : SimpleGraph V) (r : ℕ) (L : CaterpillarLayout (V ⊕ Fin r)) (hmax : L.HasMaxDegree Δ)
    {p q : Fin L.spine.length} (hpq : p ≠ q)
    (hp_int : 0 < p.val ∧ p.val + 1 < L.spine.length)
    (hp_nc : ¬IsCliqueSeg L p) (hq_cl : IsCliqueSeg L q) :
    ∃ L' : CaterpillarLayout (V ⊕ Fin r),
      ∃ hlen : L'.spine.length = L.spine.length,
      L'.HasMaxDegree Δ ∧
      numCliqueSegs L' = numCliqueSegs L ∧
      graphCost (embedG G r) L'.toSimpleGraph =
        graphCost (embedG G r) (swapSegs L p q).toSimpleGraph ∧
      (∀ v : V, (L'.segIdx (Sum.inl v)).val = (Equiv.swap p q (L.segIdx (Sum.inl v))).val) ∧
      (∀ t : Fin L'.spine.length,
        IsCliqueSeg L' t ↔ IsCliqueSeg L (Equiv.swap p q (finCongr hlen t))) := by
  classical
  set L₁ := swapSegs L p q
  have hlen1 : L₁.spine.length = L.spine.length := swapSegs_spine_length L p q
  have hmax_all := (L.hasMaxDegree_iff Δ).mp hmax
  have hp_legs : (L.legs p).card ≤ Δ - 2 := by
    have hp := hmax_all p
    have h1 : (if 0 < p.val then 1 else 0) = 1 := by simp [hp_int.1]
    have h2 : (if p.val + 1 < L.spine.length then 1 else 0) = 1 := by simp [hp_int.2]
    omega
  by_cases hq_le : (L.legs q).card ≤ Δ - 2
  · have hL₁_max : L₁.HasMaxDegree Δ := by
      rw [CaterpillarLayout.hasMaxDegree_iff]
      intro t
      rw [swapSegs_legs_card]
      set t0 := finCongr hlen1 t
      have ht0_val : t0.val = t.val := rfl
      by_cases htp : t0 = p
      · rw [htp, Equiv.swap_apply_left]
        have h1 : (if 0 < t.val then 1 else 0) ≤ 1 := by split_ifs <;> omega
        have h2 : (if t.val + 1 < L₁.spine.length then 1 else 0) ≤ 1 := by split_ifs <;> omega
        omega
      · by_cases htq : t0 = q
        · rw [htq, Equiv.swap_apply_right]
          have h1 : (if 0 < t.val then 1 else 0) ≤ 1 := by split_ifs <;> omega
          have h2 : (if t.val + 1 < L₁.spine.length then 1 else 0) ≤ 1 := by split_ifs <;> omega
          omega
        · rw [Equiv.swap_apply_of_ne_of_ne htp htq]
          have ht0 := hmax_all t0
          rw [ht0_val] at ht0
          have hif : (if t.val + 1 < L₁.spine.length then 1 else 0) =
              if t.val + 1 < L.spine.length then 1 else 0 := by split_ifs <;> omega
          omega
    refine ⟨L₁, hlen1, hL₁_max, swapSegs_numCliqueSegs L p q, rfl, ?_, ?_⟩
    · intro v; exact swapSegs_segIdx_val L p q (Sum.inl v)
    · intro t
      rw [isCliqueSeg_iff, isCliqueSeg_iff]
      constructor
      · intro h x hx
        have hmem : x ∈ L₁.segVerts t := by
          rw [swapSegs_segVerts, L.mem_segVerts]; exact hx
        exact h x ((L₁.mem_segVerts t x).mp hmem)
      · intro h x hx
        have hmem : x ∈ L.segVerts (Equiv.swap p q (finCongr hlen1 t)) := by
          rw [← swapSegs_segVerts]; exact (L₁.mem_segVerts t x).mpr hx
        exact h x ((L.mem_segVerts _ x).mp hmem)
  · have hq_card : (L.legs q).card = Δ - 1 := by
      have hq := hmax_all q
      have hne_both : 1 ≤ (if 0 < q.val then 1 else 0) +
          (if q.val + 1 < L.spine.length then 1 else 0) := by
        have := q.isLt; split_ifs <;> omega
      omega
    have hq_end : (if 0 < q.val then 1 else 0) +
        (if q.val + 1 < L.spine.length then 1 else 0) = 1 := by
      have hq := hmax_all q
      have hne_both : 1 ≤ (if 0 < q.val then 1 else 0) +
          (if q.val + 1 < L.spine.length then 1 else 0) := by
        have := hp_int.1; have := hp_int.2; have := q.isLt
        split_ifs <;> omega
      omega
    let p₁ : Fin L₁.spine.length := (finCongr hlen1).symm p
    let q₁ : Fin L₁.spine.length := (finCongr hlen1).symm q
    have hp₁_legs : (L₁.legs p₁).card = Δ - 1 := by
      rw [swapSegs_legs_card]
      have heq : finCongr hlen1 p₁ = p := (finCongr hlen1).apply_symm_apply p
      rw [heq, Equiv.swap_apply_left, hq_card]
    obtain ⟨u, hu_mem⟩ := Finset.card_pos.mp (by omega : 0 < (L₁.legs p₁).card)
    have hu_seg1 : L₁.segIdx u = p₁ := ((L₁.mem_legs p₁ u).mp hu_mem).1
    have hu_isLeg1 : L₁.IsLeg u := (L₁.isLeg_iff_not_isSpine u).mpr fun hsp ↦
      ((L₁.mem_legs p₁ u).mp hu_mem).2 (by rw [← hu_seg1, (L₁.isSpine_iff u).mp hsp])
    have hu_cl : u.isRight = true := by
      have hmem1 : u ∈ L₁.segVerts p₁ := (L₁.mem_segVerts p₁ u).mpr hu_seg1
      rw [swapSegs_segVerts] at hmem1
      have heq : finCongr hlen1 p₁ = p := (finCongr hlen1).apply_symm_apply p
      rw [heq, Equiv.swap_apply_left] at hmem1
      exact isCliqueSeg_iff.mp hq_cl u ((L.mem_segVerts q u).mp hmem1)
    set L' := L₁.moveLeg u hu_isLeg1 q₁
    have hlen' : L'.spine.length = L.spine.length := hlen1
    have hL'_max : L'.HasMaxDegree Δ := by
      rw [CaterpillarLayout.hasMaxDegree_iff]
      intro t
      have ht_val : t.val < L₁.spine.length := t.isLt
      let t₁ : Fin L₁.spine.length := ⟨t.val, ht_val⟩
      let t0 : Fin L.spine.length := finCongr hlen1 t₁
      have hsp_v : L'.spineVert t = L₁.spineVert t₁ := rfl
      by_cases htq : t₁ = q₁
      · have hsub : L'.legs t ⊆ insert u (L₁.legs q₁) := by
          intro x hx
          rw [Finset.mem_insert]
          by_cases hxu : x = u
          · exact Or.inl hxu
          · right
            rw [CaterpillarLayout.mem_legs] at hx ⊢
            refine ⟨Fin.ext ?_, by rw [← htq, ← hsp_v]; exact hx.2⟩
            have h1 : (L'.segIdx x).val = t.val := congrArg Fin.val hx.1
            have h2 : (L'.segIdx x).val = (L₁.segIdx x).val :=
              congrArg Fin.val (L₁.moveLeg_segIdx_of_ne hu_isLeg1 q₁ hxu)
            have h3 : t.val = q₁.val := congrArg Fin.val htq
            omega
        have hcard := (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)
        rw [swapSegs_legs_card] at hcard
        have heq : finCongr hlen1 q₁ = q := (finCongr hlen1).apply_symm_apply q
        rw [heq, Equiv.swap_apply_right] at hcard
        have htq_val : t.val = q.val := by
          have := congrArg Fin.val htq; dsimp only [t₁, q₁] at this; exact this
        rw [htq_val, hlen']
        omega
      · by_cases htp : t₁ = p₁
        · have hsub : L'.legs t ⊆ (L₁.legs p₁).erase u := by
            intro x hx
            rw [Finset.mem_erase]
            rw [CaterpillarLayout.mem_legs] at hx
            have hxu : x ≠ u := fun heq ↦ by
              have h1 : (L'.segIdx u).val = t.val := by
                rw [← heq]; exact congrArg Fin.val hx.1
              have h2 : (L'.segIdx u).val = q₁.val :=
                congrArg Fin.val (L₁.moveLeg_segIdx_self hu_isLeg1 q₁)
              have h3 : t.val = p.val := by
                have := congrArg Fin.val htp; dsimp only [t₁, p₁] at this; exact this
              have h4 : q₁.val = q.val := rfl
              exact hpq (Fin.ext (by omega))
            refine ⟨hxu, (L₁.mem_legs p₁ x).mpr ⟨Fin.ext ?_, by rw [← htp, ← hsp_v]; exact hx.2⟩⟩
            have h1 : (L'.segIdx x).val = t.val := congrArg Fin.val hx.1
            have h2 : (L'.segIdx x).val = (L₁.segIdx x).val :=
              congrArg Fin.val (L₁.moveLeg_segIdx_of_ne hu_isLeg1 q₁ hxu)
            have h3 : t.val = p₁.val := congrArg Fin.val htp
            omega
          have hcard := Finset.card_le_card hsub
          rw [Finset.card_erase_of_mem hu_mem, hp₁_legs] at hcard
          have h1 : (if 0 < t.val then 1 else 0) ≤ 1 := by split_ifs <;> omega
          have h2 : (if t.val + 1 < L'.spine.length then 1 else 0) ≤ 1 := by split_ifs <;> omega
          omega
        · have hsub : L'.legs t ⊆ L₁.legs t₁ := by
            intro x hx
            rw [CaterpillarLayout.mem_legs] at hx ⊢
            have hxu : x ≠ u := fun heq ↦ by
              have h1 : (L'.segIdx u).val = t.val := by
                rw [← heq]; exact congrArg Fin.val hx.1
              have h2 : (L'.segIdx u).val = q₁.val :=
                congrArg Fin.val (L₁.moveLeg_segIdx_self hu_isLeg1 q₁)
              exact htq (Fin.ext (by dsimp only [t₁] at h1 ⊢; omega))
            refine ⟨Fin.ext ?_, by rw [← hsp_v]; exact hx.2⟩
            have h1 : (L'.segIdx x).val = t.val := congrArg Fin.val hx.1
            have h2 : (L'.segIdx x).val = (L₁.segIdx x).val :=
              congrArg Fin.val (L₁.moveLeg_segIdx_of_ne hu_isLeg1 q₁ hxu)
            exact h2.symm.trans h1
          have hcard := Finset.card_le_card hsub
          rw [swapSegs_legs_card] at hcard
          have ht0_nep : t0 ≠ p := fun h ↦ htp ((finCongr hlen1).injective (by
            simpa [t0, p₁] using h))
          have ht0_neq : t0 ≠ q := fun h ↦ htq ((finCongr hlen1).injective (by
            simpa [t0, q₁] using h))
          rw [Equiv.swap_apply_of_ne_of_ne ht0_nep ht0_neq] at hcard
          have hle := hmax_all t0
          have ht0_val : t0.val = t.val := rfl
          rw [ht0_val] at hle
          have hif : (if t.val + 1 < L'.spine.length then 1 else 0) =
              if t.val + 1 < L.spine.length then 1 else 0 := by split_ifs <;> omega
          omega
    have hcl_iff : ∀ t : Fin L'.spine.length,
        IsCliqueSeg L' t ↔ IsCliqueSeg L (Equiv.swap p q (finCongr hlen' t)) := by
      intro t
      let t₁ : Fin L₁.spine.length := ⟨t.val, t.isLt⟩
      have hfg : finCongr hlen' t = finCongr hlen1 t₁ := Fin.ext rfl
      rw [hfg]
      by_cases htq : t₁ = q₁
      · have heq : Equiv.swap p q (finCongr hlen1 t₁) = p := by
          rw [htq]; change Equiv.swap p q (finCongr hlen1 ((finCongr hlen1).symm q)) = p
          rw [(finCongr hlen1).apply_symm_apply, Equiv.swap_apply_right]
        rw [heq]
        refine ⟨fun h ↦ False.elim (hp_nc ?_), fun h ↦ False.elim (hp_nc h)⟩
        rw [isCliqueSeg_iff]
        intro x hx
        have hx_neu : x ≠ u := fun hxu ↦ by
          have h1 : (L₁.segIdx x).val = p.val := by rw [hxu]; exact congrArg Fin.val hu_seg1
          rw [swapSegs_segIdx_val, hx, Equiv.swap_apply_left] at h1
          exact hpq (Fin.ext h1.symm)
        have hseg' : L'.segIdx x = t := by
          apply Fin.ext
          have h1 : (L'.segIdx x).val = (L₁.segIdx x).val :=
            congrArg Fin.val (L₁.moveLeg_segIdx_of_ne hu_isLeg1 q₁ hx_neu)
          have h2 : (L₁.segIdx x).val = q.val := by
            rw [swapSegs_segIdx_val, hx, Equiv.swap_apply_left]
          have h3 : t.val = q.val := by
            have := congrArg Fin.val htq; dsimp only [t₁, q₁] at this; exact this
          omega
        exact isCliqueSeg_iff.mp h x hseg'
      · rw [isCliqueSeg_iff, isCliqueSeg_iff]
        constructor
        · intro h x hx
          by_cases hxu : x = u
          · subst hxu; exact hu_cl
          · have hseg1 : L₁.segIdx x = t₁ := by
              apply Fin.ext
              rw [swapSegs_segIdx_val, hx, Equiv.swap_apply_self]; rfl
            have hseg' : L'.segIdx x = t := by
              apply Fin.ext
              have h1 : (L'.segIdx x).val = (L₁.segIdx x).val :=
                congrArg Fin.val (L₁.moveLeg_segIdx_of_ne hu_isLeg1 q₁ hxu)
              have h2 := congrArg Fin.val hseg1
              exact h1.trans h2
            exact h x hseg'
        · intro h x hx
          have hxu : x ≠ u := fun hxu ↦ by
            have h1 : (L'.segIdx u).val = t.val := by rw [← hxu]; exact congrArg Fin.val hx
            have h2 : (L'.segIdx u).val = q₁.val :=
              congrArg Fin.val (L₁.moveLeg_segIdx_self hu_isLeg1 q₁)
            exact htq (Fin.ext (by dsimp only [t₁] at h1 ⊢; omega))
          have hseg1 : L₁.segIdx x = t₁ := by
            apply Fin.ext
            have h1 : (L'.segIdx x).val = (L₁.segIdx x).val :=
              congrArg Fin.val (L₁.moveLeg_segIdx_of_ne hu_isLeg1 q₁ hxu)
            have h2 : (L'.segIdx x).val = t.val := congrArg Fin.val hx
            exact h1.symm.trans h2
          have hmem : x ∈ L.segVerts (Equiv.swap p q (finCongr hlen1 t₁)) := by
            rw [← swapSegs_segVerts]; exact (L₁.mem_segVerts t₁ x).mpr hseg1
          exact h x ((L.mem_segVerts _ x).mp hmem)
    have hnum_eq : numCliqueSegs L' = numCliqueSegs L := by
      rw [numCliqueSegs_eq, numCliqueSegs_eq]
      let e : Fin L'.spine.length ≃ Fin L.spine.length := (finCongr hlen').trans (Equiv.swap p q)
      refine Finset.card_bij (fun t _ ↦ e t) ?_ (fun _ _ _ _ h ↦ e.injective h) ?_
      · intro t ht
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
        exact (hcl_iff t).mp ht
      · intro b hb
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb
        refine ⟨e.symm b, ?_, e.apply_symm_apply b⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rw [hcl_iff]
        change IsCliqueSeg L (e (e.symm b))
        rwa [e.apply_symm_apply]
    refine ⟨L', hlen', hL'_max, hnum_eq,
      graphCost_embedG_moveLeg_isRight G r L₁ hu_isLeg1 hu_cl q₁, ?_, hcl_iff⟩
    intro v
    have hne : (Sum.inl v : V ⊕ Fin r) ≠ u := fun h ↦ by subst h; simp at hu_cl
    have h1 : (L'.segIdx (Sum.inl v)).val = (L₁.segIdx (Sum.inl v)).val :=
      congrArg Fin.val (L₁.moveLeg_segIdx_of_ne hu_isLeg1 q₁ hne)
    rw [h1, swapSegs_segIdx_val]

/-- Count of `embedG G r` edges from segment `i` to segments strictly left of `i`. -/
private noncomputable def leftEdgeCount {V : Type*} [Fintype V] (G : SimpleGraph V) (r : ℕ)
    (L : CaterpillarLayout (V ⊕ Fin r)) (i : Fin L.spine.length) : ℕ := by
  classical
  exact ∑ x ∈ L.segVerts i,
    ∑ y ∈ Finset.univ.filter (fun z : V ⊕ Fin r ↦ (L.segIdx z).val < i.val),
      if (embedG G r).Adj x y then 1 else 0

/-- Count of `embedG G r` edges from segment `i` to segments strictly right of `i`. -/
private noncomputable def rightEdgeCount {V : Type*} [Fintype V] (G : SimpleGraph V) (r : ℕ)
    (L : CaterpillarLayout (V ⊕ Fin r)) (i : Fin L.spine.length) : ℕ := by
  classical
  exact ∑ x ∈ L.segVerts i,
    ∑ y ∈ Finset.univ.filter (fun z : V ⊕ Fin r ↦ i.val < (L.segIdx z).val),
      if (embedG G r).Adj x y then 1 else 0

private theorem leftEdgeCount_eq_zero_of_isCliqueSeg {V : Type*} [Fintype V] (G : SimpleGraph V)
    (r : ℕ) {L : CaterpillarLayout (V ⊕ Fin r)} {i : Fin L.spine.length} (hi : IsCliqueSeg L i) :
    leftEdgeCount G r L i = 0 := by
  classical
  unfold leftEdgeCount
  refine Finset.sum_eq_zero fun x hx ↦ Finset.sum_eq_zero fun y _ ↦ ?_
  have hxr := isCliqueSeg_iff.mp hi x ((L.mem_segVerts i x).mp hx)
  have hna : ¬(embedG G r).Adj x y := fun h ↦ by
    rcases embedG_adj.mp h with ⟨_, _, rfl, _, _⟩; simp at hxr
  simp [hna]

private theorem rightEdgeCount_eq_zero_of_isCliqueSeg {V : Type*} [Fintype V] (G : SimpleGraph V)
    (r : ℕ) {L : CaterpillarLayout (V ⊕ Fin r)} {i : Fin L.spine.length} (hi : IsCliqueSeg L i) :
    rightEdgeCount G r L i = 0 := by
  classical
  unfold rightEdgeCount
  refine Finset.sum_eq_zero fun x hx ↦ Finset.sum_eq_zero fun y _ ↦ ?_
  have hxr := isCliqueSeg_iff.mp hi x ((L.mem_segVerts i x).mp hx)
  have hna : ¬(embedG G r).Adj x y := fun h ↦ by
    rcases embedG_adj.mp h with ⟨_, _, rfl, _, _⟩; simp at hxr
  simp [hna]

private theorem sum_indicator_seg_lt {V : Type*} [Fintype V] (G : SimpleGraph V) (r : ℕ)
    [DecidableRel (embedG G r).Adj]
    (L : CaterpillarLayout (V ⊕ Fin r)) (i : Fin L.spine.length) (c : ℕ) :
    (∑ x : V ⊕ Fin r, ∑ y : V ⊕ Fin r,
      if (embedG G r).Adj x y ∧ L.segIdx x = i ∧ (L.segIdx y).val < i.val then c else 0) =
      c * leftEdgeCount G r L i := by
  classical
  unfold leftEdgeCount
  rw [← Finset.sum_subset (Finset.subset_univ (L.segVerts i))]
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    have hxi : L.segIdx x = i := (L.mem_segVerts i x).mp hx
    rw [← Finset.sum_subset (Finset.subset_univ _)]
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun y hy ↦ ?_
      have hlt : (L.segIdx y).val < i.val := (Finset.mem_filter.mp hy).2
      by_cases hA : (embedG G r).Adj x y <;> simp [hA, hxi, hlt]
    · intro y _ hy
      have hnot : ¬(L.segIdx y).val < i.val := by
        simpa only [Finset.mem_filter, Finset.mem_univ, true_and] using hy
      simp [hnot]
  · intro x _ hx
    refine Finset.sum_eq_zero fun y _ ↦ ?_
    have hne : L.segIdx x ≠ i := fun h ↦ hx ((L.mem_segVerts i x).mpr h)
    simp [hne]

private theorem sum_indicator_seg_gt {V : Type*} [Fintype V] (G : SimpleGraph V) (r : ℕ)
    [DecidableRel (embedG G r).Adj]
    (L : CaterpillarLayout (V ⊕ Fin r)) (i : Fin L.spine.length) (c : ℕ) :
    (∑ x : V ⊕ Fin r, ∑ y : V ⊕ Fin r,
      if (embedG G r).Adj x y ∧ L.segIdx x = i ∧ i.val < (L.segIdx y).val then c else 0) =
      c * rightEdgeCount G r L i := by
  classical
  unfold rightEdgeCount
  rw [← Finset.sum_subset (Finset.subset_univ (L.segVerts i))]
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    have hxi : L.segIdx x = i := (L.mem_segVerts i x).mp hx
    rw [← Finset.sum_subset (Finset.subset_univ _)]
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun y hy ↦ ?_
      have hgt : i.val < (L.segIdx y).val := (Finset.mem_filter.mp hy).2
      by_cases hA : (embedG G r).Adj x y <;> simp [hA, hxi, hgt]
    · intro y _ hy
      have hnot : ¬i.val < (L.segIdx y).val := by
        simpa only [Finset.mem_filter, Finset.mem_univ, true_and] using hy
      simp [hnot]
  · intro x _ hx
    refine Finset.sum_eq_zero fun y _ ↦ ?_
    have hne : L.segIdx x ≠ i := fun h ↦ hx ((L.mem_segVerts i x).mpr h)
    simp [hne]

/-- Exact `embedG G r` cost identity for swapping `i₀ < j₀` when no `Sum.inl v` lies in `(i₀, j₀]`.
-/
private theorem graphCost_embedG_swapSegs_gap {V : Type*} [Fintype V] (G : SimpleGraph V) (r : ℕ)
    (L : CaterpillarLayout (V ⊕ Fin r)) {i₀ j₀ : Fin L.spine.length} (hij : i₀.val < j₀.val)
    (hgap : ∀ v : V,
      ¬(i₀.val < (L.segIdx (Sum.inl v)).val ∧ (L.segIdx (Sum.inl v)).val ≤ j₀.val)) :
    graphCost (embedG G r) (swapSegs L i₀ j₀).toSimpleGraph +
        (j₀.val - i₀.val) * rightEdgeCount G r L i₀ =
      graphCost (embedG G r) L.toSimpleGraph +
        (j₀.val - i₀.val) * leftEdgeCount G r L i₀ := by
  classical
  set L₁ := swapSegs L i₀ j₀
  have h1 := two_mul_graphCost (embedG G r) L₁.toSimpleGraph
  have h2 := two_mul_graphCost (embedG G r) L.toSimpleGraph
  let cR1 : V ⊕ Fin r → V ⊕ Fin r → ℕ := fun x y ↦
    if (embedG G r).Adj x y ∧ L.segIdx x = i₀ ∧ i₀.val < (L.segIdx y).val then
      j₀.val - i₀.val else 0
  let cR2 : V ⊕ Fin r → V ⊕ Fin r → ℕ := fun x y ↦
    if (embedG G r).Adj x y ∧ L.segIdx y = i₀ ∧ i₀.val < (L.segIdx x).val then
      j₀.val - i₀.val else 0
  let cL1 : V ⊕ Fin r → V ⊕ Fin r → ℕ := fun x y ↦
    if (embedG G r).Adj x y ∧ L.segIdx x = i₀ ∧ (L.segIdx y).val < i₀.val then
      j₀.val - i₀.val else 0
  let cL2 : V ⊕ Fin r → V ⊕ Fin r → ℕ := fun x y ↦
    if (embedG G r).Adj x y ∧ L.segIdx y = i₀ ∧ (L.segIdx x).val < i₀.val then
      j₀.val - i₀.val else 0
  have hpt : ∀ x y : V ⊕ Fin r,
      (if (embedG G r).Adj x y then L₁.toSimpleGraph.dist x y else 0) + cR1 x y + cR2 x y =
      (if (embedG G r).Adj x y then L.toSimpleGraph.dist x y else 0) + cL1 x y + cL2 x y := by
    intro x y
    by_cases hadj : (embedG G r).Adj x y
    · rcases embedG_adj.mp hadj with ⟨a, b, rfl, rfl, hab⟩
      have hne : (Sum.inl a : V ⊕ Fin r) ≠ Sum.inl b := fun h ↦
        G.loopless.irrefl a (Sum.inl.inj h ▸ hab)
      have ha_gap := hgap a
      have hb_gap := hgap b
      have ha_nej : L.segIdx (Sum.inl a) ≠ j₀ := fun h ↦ ha_gap ⟨by rw [h]; exact hij, by rw [h]⟩
      have hb_nej : L.segIdx (Sum.inl b) ≠ j₀ := fun h ↦ hb_gap ⟨by rw [h]; exact hij, by rw [h]⟩
      simp only [hadj, ↓reduceIte, cR1, cR2, cL1, cL2, true_and]
      rw [L₁.dist_toSimpleGraph hne, L.dist_toSimpleGraph hne]
      simp only [L₁, swapSegs_segIdx_val, swapSegs_isLeg_iff]
      by_cases hai : L.segIdx (Sum.inl a) = i₀ <;> by_cases hbi : L.segIdx (Sum.inl b) = i₀
      · simp only [hai, hbi, Equiv.swap_apply_left, lt_self_iff_false, and_false, ↓reduceIte,
          sub_self, Int.natAbs_zero]
      · simp only [hai, hbi, Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hbi hb_nej,
          false_and, true_and, ↓reduceIte]
        have hne_val : (L.segIdx (Sum.inl b)).val ≠ i₀.val := fun h ↦ hbi (Fin.ext h)
        by_cases hlt : (L.segIdx (Sum.inl b)).val < i₀.val
        · have hng : ¬i₀.val < (L.segIdx (Sum.inl b)).val := by omega
          simp only [hlt, hng, ↓reduceIte]; omega
        · have hgt : i₀.val < (L.segIdx (Sum.inl b)).val := by omega
          simp only [hlt, hgt, ↓reduceIte]; omega
      · simp only [hai, hbi, Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hai ha_nej,
          false_and, true_and, ↓reduceIte]
        have hne_val : (L.segIdx (Sum.inl a)).val ≠ i₀.val := fun h ↦ hai (Fin.ext h)
        by_cases hlt : (L.segIdx (Sum.inl a)).val < i₀.val
        · have hng : ¬i₀.val < (L.segIdx (Sum.inl a)).val := by omega
          simp only [hlt, hng, ↓reduceIte]; omega
        · have hgt : i₀.val < (L.segIdx (Sum.inl a)).val := by omega
          simp only [hlt, hgt, ↓reduceIte]; omega
      · simp only [hai, hbi, Equiv.swap_apply_of_ne_of_ne hai ha_nej,
          Equiv.swap_apply_of_ne_of_ne hbi hb_nej, false_and, ↓reduceIte]
    · simp only [hadj, false_and, ↓reduceIte, cR1, cR2, cL1, cL2]
  have hsum_eq := Finset.sum_congr rfl fun x (_ : x ∈ Finset.univ) ↦
    Finset.sum_congr rfl fun y (_ : y ∈ Finset.univ) ↦ hpt x y
  simp_rw [Finset.sum_add_distrib] at hsum_eq
  have hR1 : ∑ x : V ⊕ Fin r, ∑ y : V ⊕ Fin r, cR1 x y =
      (j₀.val - i₀.val) * rightEdgeCount G r L i₀ :=
    sum_indicator_seg_gt G r L i₀ (j₀.val - i₀.val)
  have hR2 : ∑ x : V ⊕ Fin r, ∑ y : V ⊕ Fin r, cR2 x y =
      (j₀.val - i₀.val) * rightEdgeCount G r L i₀ := by
    rw [Finset.sum_comm]
    have hsym : ∀ x y : V ⊕ Fin r, cR2 y x = cR1 x y := fun x y ↦ by
      dsimp only [cR1, cR2]
      have h : (embedG G r).Adj y x ↔ (embedG G r).Adj x y := ⟨fun h ↦ h.symm, fun h ↦ h.symm⟩
      simp only [h]
    simp_rw [hsym]; exact hR1
  have hL1 : ∑ x : V ⊕ Fin r, ∑ y : V ⊕ Fin r, cL1 x y =
      (j₀.val - i₀.val) * leftEdgeCount G r L i₀ :=
    sum_indicator_seg_lt G r L i₀ (j₀.val - i₀.val)
  have hL2 : ∑ x : V ⊕ Fin r, ∑ y : V ⊕ Fin r, cL2 x y =
      (j₀.val - i₀.val) * leftEdgeCount G r L i₀ := by
    rw [Finset.sum_comm]
    have hsym : ∀ x y : V ⊕ Fin r, cL2 y x = cL1 x y := fun x y ↦ by
      dsimp only [cL1, cL2]
      have h : (embedG G r).Adj y x ↔ (embedG G r).Adj x y := ⟨fun h ↦ h.symm, fun h ↦ h.symm⟩
      simp only [h]
    simp_rw [hsym]; exact hL1
  rw [hR1, hR2, hL1, hL2] at hsum_eq
  omega

/-- Pure arithmetic lemma for adjacent segment swap `t ↔ t + 1`. -/
private theorem natAbs_adj_swap_le (a b t : ℕ) :
    let σ : ℕ → ℕ := fun z ↦ if z = t then t + 1 else if z = t + 1 then t else z
    Int.natAbs ((a : ℤ) - (b : ℤ)) +
      (if a = t ∧ b < t then 1 else 0) + (if b = t ∧ a < t then 1 else 0) +
      (if a = t + 1 ∧ t + 1 < b then 1 else 0) + (if b = t + 1 ∧ t + 1 < a then 1 else 0) ≤
    Int.natAbs ((σ a : ℤ) - (σ b : ℤ)) +
      (if a = t ∧ t < b then 1 else 0) + (if b = t ∧ t < a then 1 else 0) +
      (if a = t + 1 ∧ b < t + 1 then 1 else 0) + (if b = t + 1 ∧ a < t + 1 then 1 else 0) := by
  dsimp only
  by_cases ha1 : a = t
  · subst ha1
    by_cases hb1 : b = a
    · subst hb1; simp
    · by_cases hb2 : b = a + 1
      · subst hb2; simp
      · have hne : a ≠ a + 1 := by omega
        by_cases hlt : b < a
        · have hng : ¬a < b := by omega
          simp only [↓reduceIte, hb1, hb2, hne, hlt, hng, false_and, true_and]; omega
        · have hgt : a < b := by omega
          simp only [↓reduceIte, hb1, hb2, hne, hlt, hgt, false_and, true_and]; omega
  · by_cases ha2 : a = t + 1
    · subst ha2
      by_cases hb1 : b = t
      · subst hb1; simp
      · by_cases hb2 : b = t + 1
        · subst hb2; simp
        · by_cases hlt : b < t + 1
          · have hng : ¬t + 1 < b := by omega
            simp only [↓reduceIte, ha1, hb1, hb2, hlt, hng, false_and, true_and]; omega
          · have hgt : t + 1 < b := by omega
            simp only [↓reduceIte, ha1, hb1, hb2, hlt, hgt, false_and, true_and]; omega
    · by_cases hb1 : b = t
      · subst hb1
        have hne : b ≠ b + 1 := by omega
        by_cases hlt : a < b
        · have hng : ¬b < a := by omega
          simp only [↓reduceIte, ha1, ha2, hne, hlt, hng, false_and, true_and]; omega
        · have hgt : b < a := by omega
          simp only [↓reduceIte, ha1, ha2, hne, hlt, hgt, false_and, true_and]; omega
      · by_cases hb2 : b = t + 1
        · subst hb2
          by_cases hlt : a < t + 1
          · have hng : ¬t + 1 < a := by omega
            simp only [↓reduceIte, ha1, ha2, hb1, hlt, hng, false_and, true_and]; omega
          · have hgt : t + 1 < a := by omega
            simp only [↓reduceIte, ha1, ha2, hb1, hlt, hgt, false_and, true_and]; omega
        · simp only [ha1, ha2, hb1, hb2, ↓reduceIte, false_and, add_zero, le_rfl]

/-- Lower bound on `graphCost (embedG G r) (swapSegs L t t₁)` for adjacent segments
`t₁.val = t.val + 1`. -/
private theorem graphCost_embedG_swapSegs_adj_ge {V : Type*} [Fintype V] (G : SimpleGraph V)
    (r : ℕ) (L : CaterpillarLayout (V ⊕ Fin r)) {t t₁ : Fin L.spine.length}
    (ht : t₁.val = t.val + 1) :
    graphCost (embedG G r) L.toSimpleGraph + leftEdgeCount G r L t + rightEdgeCount G r L t₁ ≤
      graphCost (embedG G r) (swapSegs L t t₁).toSimpleGraph +
        rightEdgeCount G r L t + leftEdgeCount G r L t₁ := by
  classical
  set L₁ := swapSegs L t t₁
  have h1 := two_mul_graphCost (embedG G r) L₁.toSimpleGraph
  have h2 := two_mul_graphCost (embedG G r) L.toSimpleGraph
  let ind : (V ⊕ Fin r → V ⊕ Fin r → Prop) → V ⊕ Fin r → V ⊕ Fin r → ℕ :=
    fun P x y ↦ if (embedG G r).Adj x y ∧ P x y then 1 else 0
  have hpt : ∀ x y : V ⊕ Fin r,
      (if (embedG G r).Adj x y then L.toSimpleGraph.dist x y else 0) +
      ind (fun x y ↦ L.segIdx x = t ∧ (L.segIdx y).val < t.val) x y +
      ind (fun x y ↦ L.segIdx y = t ∧ (L.segIdx x).val < t.val) x y +
      ind (fun x y ↦ L.segIdx x = t₁ ∧ t₁.val < (L.segIdx y).val) x y +
      ind (fun x y ↦ L.segIdx y = t₁ ∧ t₁.val < (L.segIdx x).val) x y ≤
      (if (embedG G r).Adj x y then L₁.toSimpleGraph.dist x y else 0) +
      ind (fun x y ↦ L.segIdx x = t ∧ t.val < (L.segIdx y).val) x y +
      ind (fun x y ↦ L.segIdx y = t ∧ t.val < (L.segIdx x).val) x y +
      ind (fun x y ↦ L.segIdx x = t₁ ∧ (L.segIdx y).val < t₁.val) x y +
      ind (fun x y ↦ L.segIdx y = t₁ ∧ (L.segIdx x).val < t₁.val) x y := by
    intro x y
    by_cases hadj : (embedG G r).Adj x y
    · have hne : x ≠ y := fun h ↦ (embedG G r).loopless.irrefl x (h ▸ hadj)
      simp only [ind, hadj, true_and, ↓reduceIte]
      rw [L₁.dist_toSimpleGraph hne, L.dist_toSimpleGraph hne]
      simp only [L₁, swapSegs_segIdx_val, swapSegs_isLeg_iff]
      have hsw : ∀ z : V ⊕ Fin r, (Equiv.swap t t₁ (L.segIdx z)).val =
          if (L.segIdx z).val = t.val then t.val + 1
          else if (L.segIdx z).val = t.val + 1 then t.val else (L.segIdx z).val := by
        intro z
        by_cases hzt : L.segIdx z = t
        · rw [hzt, Equiv.swap_apply_left]; simp [ht]
        · by_cases hzt1 : L.segIdx z = t₁
          · rw [hzt1, Equiv.swap_apply_right]
            simp [ht]
          · rw [Equiv.swap_apply_of_ne_of_ne hzt hzt1]
            have hne1 : (L.segIdx z).val ≠ t.val := fun h ↦ hzt (Fin.ext h)
            have hne2 : (L.segIdx z).val ≠ t.val + 1 := fun h ↦ hzt1 (Fin.ext (by omega))
            simp [hne1, hne2]
      have hfin_eq : ∀ z : V ⊕ Fin r, (L.segIdx z = t ↔ (L.segIdx z).val = t.val) ∧
          (L.segIdx z = t₁ ↔ (L.segIdx z).val = t.val + 1) := fun z ↦
        ⟨⟨congrArg Fin.val, Fin.ext⟩, ⟨fun h ↦ by rw [h, ht], fun h ↦ Fin.ext (by omega)⟩⟩
      rw [hsw x, hsw y]
      simp only [(hfin_eq x).1, (hfin_eq x).2, (hfin_eq y).1, (hfin_eq y).2, ht]
      have harith := natAbs_adj_swap_le (L.segIdx x).val (L.segIdx y).val t.val
      dsimp only at harith
      omega
    · simp only [ind, hadj, false_and, ↓reduceIte, add_zero, le_rfl]
  have hsum_le := Finset.sum_le_sum fun x (_ : x ∈ Finset.univ) ↦
    Finset.sum_le_sum fun y (_ : y ∈ Finset.univ) ↦ hpt x y
  simp_rw [Finset.sum_add_distrib] at hsum_le
  have hL_sum : ∀ i : Fin L.spine.length,
      (∑ x : V ⊕ Fin r, ∑ y : V ⊕ Fin r,
        ind (fun x y ↦ L.segIdx x = i ∧ (L.segIdx y).val < i.val) x y) =
      leftEdgeCount G r L i := fun i ↦ by
    rw [← one_mul (leftEdgeCount G r L i), ← sum_indicator_seg_lt G r L i 1]
    refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
    by_cases h : (embedG G r).Adj x y ∧ L.segIdx x = i ∧ (L.segIdx y).val < i.val <;>
      simp only [ind, h, ↓reduceIte]
  have hR_sum : ∀ i : Fin L.spine.length,
      (∑ x : V ⊕ Fin r, ∑ y : V ⊕ Fin r,
        ind (fun x y ↦ L.segIdx x = i ∧ i.val < (L.segIdx y).val) x y) =
      rightEdgeCount G r L i := fun i ↦ by
    rw [← one_mul (rightEdgeCount G r L i), ← sum_indicator_seg_gt G r L i 1]
    refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
    by_cases h : (embedG G r).Adj x y ∧ L.segIdx x = i ∧ i.val < (L.segIdx y).val <;>
      simp only [ind, h, ↓reduceIte]
  have hL_sym : ∀ i : Fin L.spine.length,
      (∑ x : V ⊕ Fin r, ∑ y : V ⊕ Fin r,
        ind (fun x y ↦ L.segIdx y = i ∧ (L.segIdx x).val < i.val) x y) =
      leftEdgeCount G r L i := by
    intro i
    rw [Finset.sum_comm]
    have hsym : ∀ x y : V ⊕ Fin r, ind (fun x y ↦ L.segIdx y = i ∧ (L.segIdx x).val < i.val) y x =
        ind (fun x y ↦ L.segIdx x = i ∧ (L.segIdx y).val < i.val) x y := fun x y ↦ by
      dsimp only [ind]
      have h : (embedG G r).Adj y x ↔ (embedG G r).Adj x y := ⟨fun h ↦ h.symm, fun h ↦ h.symm⟩
      by_cases hA : (embedG G r).Adj x y <;> simp [h, hA]
    simp_rw [hsym]; exact hL_sum i
  have hR_sym : ∀ i : Fin L.spine.length,
      (∑ x : V ⊕ Fin r, ∑ y : V ⊕ Fin r,
        ind (fun x y ↦ L.segIdx y = i ∧ i.val < (L.segIdx x).val) x y) =
      rightEdgeCount G r L i := by
    intro i
    rw [Finset.sum_comm]
    have hsym : ∀ x y : V ⊕ Fin r, ind (fun x y ↦ L.segIdx y = i ∧ i.val < (L.segIdx x).val) y x =
        ind (fun x y ↦ L.segIdx x = i ∧ i.val < (L.segIdx y).val) x y := fun x y ↦ by
      dsimp only [ind]
      have h : (embedG G r).Adj y x ↔ (embedG G r).Adj x y := ⟨fun h ↦ h.symm, fun h ↦ h.symm⟩
      by_cases hA : (embedG G r).Adj x y <;> simp [h, hA]
    simp_rw [hsym]; exact hR_sum i
  rw [hL_sum t, hL_sym t, hR_sum t₁, hR_sym t₁, hR_sum t, hR_sym t, hL_sum t₁, hL_sym t₁] at hsum_le
  omega

/-- Swapping `i` and `j` is symmetric in `graphCost (embedG G r) _`. -/
private theorem graphCost_embedG_swapSegs_comm {V : Type*} [Fintype V] (G : SimpleGraph V) (r : ℕ)
    (L : CaterpillarLayout (V ⊕ Fin r)) (i j : Fin L.spine.length) :
    graphCost (embedG G r) (swapSegs L i j).toSimpleGraph =
      graphCost (embedG G r) (swapSegs L j i).toSimpleGraph := by
  classical
  have h1 := two_mul_graphCost (embedG G r) (swapSegs L i j).toSimpleGraph
  have h2 := two_mul_graphCost (embedG G r) (swapSegs L j i).toSimpleGraph
  have hsum :
      (∑ x : V ⊕ Fin r, ∑ y : V ⊕ Fin r,
        if (embedG G r).Adj x y then (swapSegs L i j).toSimpleGraph.dist x y else 0) =
      ∑ x : V ⊕ Fin r, ∑ y : V ⊕ Fin r,
        if (embedG G r).Adj x y then (swapSegs L j i).toSimpleGraph.dist x y else 0 := by
    refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
    by_cases hadj : (embedG G r).Adj x y
    · have hne : x ≠ y := fun h ↦ (embedG G r).loopless.irrefl x (h ▸ hadj)
      simp only [hadj, ↓reduceIte]
      rw [(swapSegs L i j).dist_toSimpleGraph hne, (swapSegs L j i).dist_toSimpleGraph hne]
      simp only [swapSegs_segIdx_val, swapSegs_isLeg_iff, Equiv.swap_comm i j]
    · simp only [hadj, ↓reduceIte]
  omega

/-! ### Claim 2: Eliminating original vertices between clique segments (`main.tex:903-956`) -/

/-- **Claim 2 of Theorem `thm:gec-NP-hardness`** (`main.tex:903-956`):
given a layout `L₀` on `V ⊕ Fin r` (`r = gicR Δ n`) with `L₀.HasMaxDegree Δ` and
`numCliqueSegs L₀ ≤ gicEll n + n + 3`, there exists a layout `L` with `L.HasMaxDegree Δ`,
`numCliqueSegs L ≤ gicEll n + n + 3`, `graphCost (embedG G r) L₀ ≤ graphCost (embedG G r) L`,
and `midSet L = ∅`. -/
theorem claim2_zero_middle {V : Type*} [Fintype V] {Δ : ℕ} (hΔ : 2 ≤ Δ)
    (G : SimpleGraph V) (L₀ : CaterpillarLayout (V ⊕ Fin (gicR Δ (Fintype.card V))))
    (hL₀_max : L₀.HasMaxDegree Δ)
    (hL₀_cl : numCliqueSegs L₀ ≤ gicEll (Fintype.card V) + Fintype.card V + 3) :
    ∃ L : CaterpillarLayout (V ⊕ Fin (gicR Δ (Fintype.card V))),
      L.HasMaxDegree Δ ∧
      numCliqueSegs L ≤ gicEll (Fintype.card V) + Fintype.card V + 3 ∧
      graphCost (embedG G (gicR Δ (Fintype.card V))) L₀.toSimpleGraph ≤
        graphCost (embedG G (gicR Δ (Fintype.card V))) L.toSimpleGraph ∧
      midSet L = ∅ := by
  classical
  let n := Fintype.card V
  let ℓ := gicEll n
  let r := gicR Δ n
  let Adm : CaterpillarLayout (V ⊕ Fin r) → Prop :=
    fun L ↦ L.HasMaxDegree Δ ∧ numCliqueSegs L ≤ ℓ + n + 3
  let obj : CaterpillarLayout (V ⊕ Fin r) → ℕ :=
    fun L ↦ graphCost (embedG G r) L.toSimpleGraph * (n + 1) + (n - (midSet L).card)
  let B_max := n * n * (ℓ + 2 * n + 5) * (n + 1) + n
  have hobj_le : ∀ L : CaterpillarLayout (V ⊕ Fin r), Adm L → obj L ≤ B_max := by
    intro L hAdm
    have hsp_le : L.spine.length ≤ ℓ + 2 * n + 3 := by
      have := spine_length_le_numCliqueSegs_add_card L
      have := hAdm.2; omega
    have hcost_le : graphCost (embedG G r) L.toSimpleGraph ≤ n * n * (ℓ + 2 * n + 5) := by
      have h2 := two_mul_graphCost (embedG G r) L.toSimpleGraph
      have hsum :
          (∑ x : V ⊕ Fin r, ∑ y : V ⊕ Fin r,
            if (embedG G r).Adj x y then L.toSimpleGraph.dist x y else 0) ≤
          ∑ _u : V, ∑ _v : V, (ℓ + 2 * n + 5) := by
        have hdrop :
            (∑ x : V ⊕ Fin r, ∑ y : V ⊕ Fin r,
              if (embedG G r).Adj x y then L.toSimpleGraph.dist x y else 0) =
            ∑ u : V, ∑ v : V,
              if G.Adj u v then L.toSimpleGraph.dist (Sum.inl u) (Sum.inl v) else 0 := by
          rw [Fintype.sum_sum_type]
          have hright : (∑ u : Fin r, ∑ y : V ⊕ Fin r,
              if (embedG G r).Adj (Sum.inr u) y then L.toSimpleGraph.dist (Sum.inr u) y else 0) =
              0 :=
            Finset.sum_eq_zero fun u _ ↦ Finset.sum_eq_zero fun y _ ↦ by
              have : ¬(embedG G r).Adj (Sum.inr u) y := by simp [embedG_adj]
              simp [this]
          rw [hright, add_zero]
          refine Finset.sum_congr rfl fun u _ ↦ ?_
          rw [Fintype.sum_sum_type]
          have hright2 : (∑ v : Fin r,
              if (embedG G r).Adj (Sum.inl u) (Sum.inr v) then
                L.toSimpleGraph.dist (Sum.inl u) (Sum.inr v) else 0) = 0 :=
            Finset.sum_eq_zero fun v _ ↦ by
              have : ¬(embedG G r).Adj (Sum.inl u) (Sum.inr v) := by simp [embedG_adj]
              simp [this]
          rw [hright2, add_zero]
          refine Finset.sum_congr rfl fun v _ ↦ by simp [embedG_adj]
        rw [hdrop]
        refine Finset.sum_le_sum fun u _ ↦ Finset.sum_le_sum fun v _ ↦ ?_
        by_cases huv : G.Adj u v
        · simp only [huv, ↓reduceIte]
          have hne : (Sum.inl u : V ⊕ Fin r) ≠ Sum.inl v := fun h ↦
            G.loopless.irrefl u (Sum.inl.inj h ▸ huv)
          rw [L.dist_toSimpleGraph hne]
          have h1 := (L.segIdx (Sum.inl u)).isLt
          have h2 := (L.segIdx (Sum.inl v)).isLt
          have h3 : (if L.IsLeg (Sum.inl u) then 1 else 0) ≤ 1 := by split_ifs <;> omega
          have h4 : (if L.IsLeg (Sum.inl v) then 1 else 0) ≤ 1 := by split_ifs <;> omega
          omega
        · simp only [huv, ↓reduceIte]; exact Nat.zero_le _
      have hconst : (∑ _u : V, ∑ _v : V, (ℓ + 2 * n + 5)) = n * n * (ℓ + 2 * n + 5) := by
        simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul, n]; ring
      omega
    have hmul : graphCost (embedG G r) L.toSimpleGraph * (n + 1) ≤
        n * n * (ℓ + 2 * n + 5) * (n + 1) := Nat.mul_le_mul_right _ hcost_le
    dsimp only [obj, B_max]
    omega
  let vals := (Finset.range (B_max + 1)).filter fun m ↦ ∃ L : CaterpillarLayout (V ⊕ Fin r),
    Adm L ∧ obj L = m
  have hL₀_adm : Adm L₀ := ⟨hL₀_max, hL₀_cl⟩
  have hvals_ne : vals.Nonempty := ⟨obj L₀, Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (by have := hobj_le L₀ hL₀_adm; omega), ⟨L₀, hL₀_adm, rfl⟩⟩⟩
  obtain ⟨L, hL_adm, hL_obj⟩ := (Finset.mem_filter.mp (Finset.max'_mem vals hvals_ne)).2
  have hL_max_obj : ∀ L' : CaterpillarLayout (V ⊕ Fin r), Adm L' → obj L' ≤ obj L := by
    intro L' hL'
    rw [hL_obj]
    exact Finset.le_max' vals (obj L') (Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (by have := hobj_le L' hL'; omega), ⟨L', hL', rfl⟩⟩)
  have hL_ge_L₀ : graphCost (embedG G r) L₀.toSimpleGraph ≤
      graphCost (embedG G r) L.toSimpleGraph := by
    have hle := hL_max_obj L₀ hL₀_adm
    dsimp only [obj] at hle
    have hb1 : n - (midSet L₀).card ≤ n := Nat.sub_le _ _
    have hb2 : n - (midSet L).card ≤ n := Nat.sub_le _ _
    by_contra hlt
    have h1 : graphCost (embedG G r) L.toSimpleGraph + 1 ≤
        graphCost (embedG G r) L₀.toSimpleGraph := by omega
    nlinarith
  refine ⟨L, hL_adm.1, hL_adm.2, hL_ge_L₀, ?_⟩
  by_contra hmid_ne
  have hmid_nonempty : (midSet L).Nonempty := Finset.nonempty_iff_ne_empty.mpr hmid_ne
  let midSegs := (midSet L).image fun v : V ↦ L.segIdx (Sum.inl v)
  have hmidSegs_ne : midSegs.Nonempty := hmid_nonempty.image _
  let i₀ := midSegs.max' hmidSegs_ne
  have hi₀_mem : i₀ ∈ midSegs := Finset.max'_mem midSegs hmidSegs_ne
  rcases Finset.mem_image.mp hi₀_mem with ⟨v₀, hv₀_mid, hv₀_seg⟩
  rcases mem_midSet_iff.mp hv₀_mid with ⟨⟨a, ha_cl, ha_lt⟩, ⟨b, hb_cl, hb_gt⟩⟩
  rw [hv₀_seg] at ha_lt hb_gt
  have hi₀_nc : ¬IsCliqueSeg L i₀ := fun h ↦ by
    have := isCliqueSeg_iff.mp h (Sum.inl v₀) hv₀_seg; simp at this
  have hi₀_int : 0 < i₀.val ∧ i₀.val + 1 < L.spine.length := by
    have := b.isLt; omega
  let clSegs := Finset.univ.filter fun j : Fin L.spine.length ↦ IsCliqueSeg L j
  have hcl_ne : clSegs.Nonempty := ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb_cl⟩⟩
  let j₀ := clSegs.max' hcl_ne
  have hj₀_cl : IsCliqueSeg L j₀ := (Finset.mem_filter.mp (Finset.max'_mem clSegs hcl_ne)).2
  have hb_le_j₀ : b.val ≤ j₀.val := Finset.le_max' clSegs b
    (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb_cl⟩)
  have hi₀_lt_j₀ : i₀.val < j₀.val := by omega
  have hgap : ∀ v : V,
      ¬(i₀.val < (L.segIdx (Sum.inl v)).val ∧ (L.segIdx (Sum.inl v)).val ≤ j₀.val) := by
    intro v ⟨h1, h2⟩
    have hv_nej₀ : (L.segIdx (Sum.inl v)).val ≠ j₀.val := fun heq ↦ by
      have := isCliqueSeg_iff.mp hj₀_cl (Sum.inl v) (Fin.ext heq); simp at this
    have hv_mid : v ∈ midSet L := mem_midSet_iff.mpr
      ⟨⟨a, ha_cl, by omega⟩, ⟨j₀, hj₀_cl, by omega⟩⟩
    have hv_le : L.segIdx (Sum.inl v) ≤ i₀ :=
      Finset.le_max' midSegs _ (Finset.mem_image.mpr ⟨v, hv_mid, rfl⟩)
    have : (L.segIdx (Sum.inl v)).val ≤ i₀.val := hv_le
    omega
  by_cases hcase1 : rightEdgeCount G r L i₀ ≤ leftEdgeCount G r L i₀
  · -- Case 1: swap i₀ and j₀ (with clique-leg rebalance if j₀ is outermost with Δ - 1 legs)
    obtain ⟨L', hlen', hL'_max, hL'_num, hL'_cost, hL'_segV, hL'_cl⟩ :=
      swap_and_rebalance_clique_leg hΔ G r L hL_adm.1 (fun h ↦ by
        have := congrArg Fin.val h; omega) hi₀_int hi₀_nc hj₀_cl
    have hcost_ge : graphCost (embedG G r) L.toSimpleGraph ≤
        graphCost (embedG G r) L'.toSimpleGraph := by
      rw [hL'_cost]
      have hgap_eq := graphCost_embedG_swapSegs_gap G r L hi₀_lt_j₀ hgap
      have hmul : (j₀.val - i₀.val) * rightEdgeCount G r L i₀ ≤
          (j₀.val - i₀.val) * leftEdgeCount G r L i₀ := Nat.mul_le_mul_left _ hcase1
      omega
    have hmid_sub : midSet L' ⊆ (midSet L).erase v₀ := by
      intro v hv
      rcases mem_midSet_iff.mp hv with ⟨⟨c₁, hc₁_cl, hc₁_lt⟩, ⟨c₂, hc₂_cl, hc₂_gt⟩⟩
      have hc₂_le_j₀ : c₂.val ≤ j₀.val := by
        have hc₂_L : IsCliqueSeg L (Equiv.swap i₀ j₀ (finCongr hlen' c₂)) := (hL'_cl c₂).mp hc₂_cl
        have hle : (Equiv.swap i₀ j₀ (finCongr hlen' c₂)).val ≤ j₀.val :=
          Finset.le_max' clSegs _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc₂_L⟩)
        by_cases h1 : finCongr hlen' c₂ = i₀
        · have : c₂.val = i₀.val := congrArg Fin.val h1; omega
        · by_cases h2 : finCongr hlen' c₂ = j₀
          · have : c₂.val = j₀.val := congrArg Fin.val h2; omega
          · rw [Equiv.swap_apply_of_ne_of_ne h1 h2] at hle; exact hle
      have hv_seg' := hL'_segV v
      have hv_nei₀ : L.segIdx (Sum.inl v) ≠ i₀ := fun heq ↦ by
        rw [heq, Equiv.swap_apply_left] at hv_seg'; omega
      have hv_nej₀ : L.segIdx (Sum.inl v) ≠ j₀ := fun heq ↦ by
        have := isCliqueSeg_iff.mp hj₀_cl (Sum.inl v) heq; simp at this
      have hv_same : (L'.segIdx (Sum.inl v)).val = (L.segIdx (Sum.inl v)).val := by
        rw [hv_seg', Equiv.swap_apply_of_ne_of_ne hv_nei₀ hv_nej₀]
      have hv_nev₀ : v ≠ v₀ := fun heq ↦ hv_nei₀ (by rw [heq, hv₀_seg])
      refine Finset.mem_erase.mpr ⟨hv_nev₀, mem_midSet_iff.mpr ⟨?_, ⟨j₀, hj₀_cl, by omega⟩⟩⟩
      have hc₁_L : IsCliqueSeg L (Equiv.swap i₀ j₀ (finCongr hlen' c₁)) := (hL'_cl c₁).mp hc₁_cl
      by_cases h1 : finCongr hlen' c₁ = i₀
      · exfalso
        have hc₁_val : c₁.val = i₀.val := congrArg Fin.val h1
        exact hgap v ⟨by omega, by omega⟩
      · by_cases h2 : finCongr hlen' c₁ = j₀
        · exfalso
          have hc₁_val : c₁.val = j₀.val := congrArg Fin.val h2; omega
        · refine ⟨finCongr hlen' c₁, ?_, by change c₁.val < _; omega⟩
          rwa [Equiv.swap_apply_of_ne_of_ne h1 h2] at hc₁_L
    have hmid_lt : (midSet L').card < (midSet L).card := by
      have hle := Finset.card_le_card hmid_sub
      rw [Finset.card_erase_of_mem hv₀_mid] at hle
      have hpos : 1 ≤ (midSet L).card := Finset.card_pos.mpr hmid_nonempty
      omega
    have hmid_le_n : (midSet L).card ≤ n := Finset.card_le_univ _
    have hobj_lt : obj L < obj L' := by
      dsimp only [obj]
      have hmul : graphCost (embedG G r) L.toSimpleGraph * (n + 1) ≤
          graphCost (embedG G r) L'.toSimpleGraph * (n + 1) :=
        Nat.mul_le_mul_right _ hcost_ge
      omega
    have hmax_le := hL_max_obj L' ⟨hL'_max, by have := hL_adm.2; omega⟩
    omega
  · -- Case 2: L_cnt i₀ < R_cnt i₀ → let t = max {i < i₀ | R_cnt i ≤ L_cnt i}, swap t and t + 1!
    have hi₀_gt : leftEdgeCount G r L i₀ < rightEdgeCount G r L i₀ := by omega
    let goodL := Finset.univ.filter fun i : Fin L.spine.length ↦
      i.val < i₀.val ∧ rightEdgeCount G r L i ≤ leftEdgeCount G r L i
    have ha_good : a ∈ goodL := by
      simp only [goodL, Finset.mem_filter, Finset.mem_univ, true_and]
      rw [leftEdgeCount_eq_zero_of_isCliqueSeg G r ha_cl,
        rightEdgeCount_eq_zero_of_isCliqueSeg G r ha_cl]
      exact ⟨ha_lt, le_rfl⟩
    set t := goodL.max' ⟨a, ha_good⟩
    have ht_good := Finset.mem_filter.mp (Finset.max'_mem goodL ⟨a, ha_good⟩)
    have ha_le_t : a.val ≤ t.val := Finset.le_max' goodL a ha_good
    have ht_lt_i₀ : t.val < i₀.val := ht_good.2.1
    have ht_le : rightEdgeCount G r L t ≤ leftEdgeCount G r L t := ht_good.2.2
    let t₁ : Fin L.spine.length := ⟨t.val + 1, by have := i₀.isLt; omega⟩
    have ht₁_val : t₁.val = t.val + 1 := rfl
    have ht₁_gt : leftEdgeCount G r L t₁ < rightEdgeCount G r L t₁ := by
      by_cases heq : t₁.val = i₀.val
      · have : t₁ = i₀ := Fin.ext heq; rw [this]; exact hi₀_gt
      · by_contra hle
        have ht₁_in : t₁ ∈ goodL := Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, by omega, by omega⟩
        have hle_t : t₁.val ≤ t.val := Finset.le_max' goodL t₁ ht₁_in
        omega
    have ht₁_int : 0 < t₁.val ∧ t₁.val + 1 < L.spine.length := by omega
    have hcost_strict : graphCost (embedG G r) L.toSimpleGraph <
        graphCost (embedG G r) (swapSegs L t t₁).toSimpleGraph := by
      have hge := graphCost_embedG_swapSegs_adj_ge G r L ht₁_val
      omega
    have hex_L' : ∃ L' : CaterpillarLayout (V ⊕ Fin r),
        Adm L' ∧ graphCost (embedG G r) L.toSimpleGraph <
          graphCost (embedG G r) L'.toSimpleGraph := by
      by_cases ht_pos : 0 < t.val
      · have hmax_all := (L.hasMaxDegree_iff Δ).mp hL_adm.1
        have hL₁_max : (swapSegs L t t₁).HasMaxDegree Δ := by
          rw [CaterpillarLayout.hasMaxDegree_iff]
          intro j
          rw [swapSegs_legs_card]
          have hlen1 := swapSegs_spine_length L t t₁
          set j0 : Fin L.spine.length := finCongr hlen1 j
          by_cases hjt : j0 = t
          · rw [hjt, Equiv.swap_apply_left]
            have hle := hmax_all t₁
            have h1 : (if 0 < t₁.val then 1 else 0) = 1 := by simp [ht₁_int.1]
            have h2 : (if t₁.val + 1 < L.spine.length then 1 else 0) = 1 := by simp [ht₁_int.2]
            have h3 : (if 0 < j.val then 1 else 0) ≤ 1 := by split_ifs <;> omega
            have h4 : (if j.val + 1 < (swapSegs L t t₁).spine.length then 1 else 0) ≤ 1 := by
              split_ifs <;> omega
            omega
          · by_cases hjt1 : j0 = t₁
            · rw [hjt1, Equiv.swap_apply_right]
              have hle := hmax_all t
              have h1 : (if 0 < t.val then 1 else 0) = 1 := by simp [ht_pos]
              have h2 : (if t.val + 1 < L.spine.length then 1 else 0) = 1 := by
                have : t.val + 1 < L.spine.length := by omega
                simp [this]
              have h3 : (if 0 < j.val then 1 else 0) ≤ 1 := by split_ifs <;> omega
              have h4 : (if j.val + 1 < (swapSegs L t t₁).spine.length then 1 else 0) ≤ 1 := by
                split_ifs <;> omega
              omega
            · rw [Equiv.swap_apply_of_ne_of_ne hjt hjt1]
              have hle := hmax_all j0
              have hj0_val : j0.val = j.val := rfl
              rw [hj0_val] at hle
              have hif : (if j.val + 1 < (swapSegs L t t₁).spine.length then 1 else 0) =
                  if j.val + 1 < L.spine.length then 1 else 0 := by split_ifs <;> omega
              omega
        exact ⟨swapSegs L t t₁, ⟨hL₁_max, by rw [swapSegs_numCliqueSegs]; exact hL_adm.2⟩,
          hcost_strict⟩
      · have ht_eq_a : t = a := Fin.ext (by omega)
        have ht_cl : IsCliqueSeg L t := ht_eq_a ▸ ha_cl
        have ht₁_nc : ¬IsCliqueSeg L t₁ := fun h ↦ by
          have := rightEdgeCount_eq_zero_of_isCliqueSeg G r h; omega
        obtain ⟨L', _, hL'_max, hL'_num, hL'_cost, _, _⟩ :=
          swap_and_rebalance_clique_leg hΔ G r L hL_adm.1 (fun h ↦ by
            have := congrArg Fin.val h; omega) ht₁_int ht₁_nc ht_cl
        rw [graphCost_embedG_swapSegs_comm G r L t₁ t] at hL'_cost
        exact ⟨L', ⟨hL'_max, by have := hL_adm.2; omega⟩, by omega⟩
    obtain ⟨L', hL'_adm, hL'_gt⟩ := hex_L'
    have hobj_lt : obj L < obj L' := by
      dsimp only [obj]
      have hb1 : n - (midSet L).card ≤ n := Nat.sub_le _ _
      have hb2 : n - (midSet L').card ≤ n := Nat.sub_le _ _
      have h1 : graphCost (embedG G r) L.toSimpleGraph + 1 ≤
          graphCost (embedG G r) L'.toSimpleGraph := by omega
      nlinarith
    have hmax_le := hL_max_obj L' hL'_adm
    omega

end

end Papers.arxiv_2608_24510
