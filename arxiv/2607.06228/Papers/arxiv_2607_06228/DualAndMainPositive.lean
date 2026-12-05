module

/- Source paper attribution (adapted work):
   Creators: Bill Jackson, Shin-ichi Tanigawa
   Title: Symmetric Powers of Matroids
   Source: arXiv:2607.06228 (https://arxiv.org/abs/2607.06228), arXiv math.CO (2026)
   Copyright: Copyright © 2026 Bill Jackson, Shin-ichi Tanigawa
   License: CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
   legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
   Disclaimer: Distributed without warranties of any kind (CC BY 4.0 Section 5).
   Modifications: This Lean 4 file is an AI-generated formalization adapted from the source.
   Non-endorsement: Neither the authors nor licensors endorse this adaptation. -/

public import Papers.arxiv_2607_06228.CanonicalImplications

/-!
# Positive Main Results and Their Dual Formulations

This module formalizes Section 6 and the positive parts of Section 2.3
and Section 2.4 (`\label{subsec:results}` and `\label{subsec:dual}`) of Bill Jackson and
Shin-ichi Tanigawa, *Symmetric Powers of Matroids* (`arXiv:2607.06228`):

1. **General `k ≥ 2` dual and primal theorems**: `thm_dual_k_weak`,
   `thm_dual_k`, `thm_k_weak`, and `thm_k_part_a`
   (`\label{thm:k}`(a)).
2. **Complete `k = 2` equivalences**: `mason_k_eq_two_spanning`,
   `thm_dual_2_weak`, `thm_dual_2`,
   `thm_2_weak_part_a` (`\label{thm:2_weak}`(a)), and `thm_2`.
3. **Uniform `k = 3` positive results**: `cycP_three_spanning`,
   `thm_abstract_rigidity_k_3`,
   `thm_dual_mason_k_3`, and `thm_mason_k_3_part_a`
   (`\label{thm:mason_k_3}`(a)).

## Main declarations

- Dual main theorems: `thm_dual_k_weak`, `thm_dual_k`, `mason_k_eq_two_spanning`,
  `thm_dual_2_weak`, `thm_dual_2`, `cycP_three_spanning`, `thm_abstract_rigidity_k_3`,
  `thm_dual_mason_k_3`.
- Primal positive theorems: `thm_2`, `thm_2_weak_part_a`, `thm_k_part_a`, `thm_k_weak`,
  `thm_mason_k_3_part_a`.

## Source correspondence

In Bill Jackson and Shin-ichi Tanigawa, *Symmetric Powers of Matroids* (`arXiv:2607.06228`):

- `\label{thm:2}`: `thm_2` (full 5-way equivalence for second symmetric powers).
- `\label{thm:2_weak}`(a): `thm_2_weak_part_a`.
- `\label{thm:k}`(a): `thm_k_part_a`.
- `\label{thm:k_weak}`: `thm_k_weak`.
- `\label{thm:mason_k_3}`(a): `thm_mason_k_3_part_a`.
- `\label{thm:dual_2}`: `thm_dual_2`.
- `\label{thm:dual_2_weak}`: `thm_dual_2_weak`.
- `\label{thm:dual_k}`: `thm_dual_k`.
- `\label{thm:dual_k_weak}`: `thm_dual_k_weak`.
- `\label{thm:dual_mason_k_3}`: `thm_dual_mason_k_3`.
- `\label{lem:Mason_k=2}`: `mason_k_eq_two_spanning`.
- `\label{lem:CycP3}`: `cycP_three_spanning`.
- `\label{thm:abstract_rigidity_k_3}`: `thm_abstract_rigidity_k_3`.

## Formalization Notes

None.
-/

@[expose] public section

open Set Function Matroid

namespace Papers.arxiv_2607_06228

section GeneralK

variable {V : Type*}

private lemma strongRRP_rrp {k : ℕ} {N : Matroid (Sym V k)} {M : Matroid V}
    (hME : M.E = Set.univ) (hNE : N.E = Set.univ) (hS : StrongRRP N M) : RRP N M := by
  have h := hS Set.univ
  rwa [symOn_univ, ← hNE, rk_ground, Set.ncard_univ, ← hME, rk_ground] at h

private lemma coningP_wConingP {k : ℕ} (hk : 1 ≤ k) {N : Matroid (Sym V k)} {M : Matroid V}
    (hME : M.E = Set.univ) (hNE : N.E = Set.univ) (hCon : ConingP N M hk) :
    WConingP N M hk := by
  intro v hv τ
  have hv_col : v ∈ M.E \ M.closure (M.E \ {v}) :=
    ⟨M.coloops_subset_ground hv,
      (isColoop_iff_notMem_closure_compl (M.coloops_subset_ground hv)).mp hv⟩
  have hins : insert v (M.E \ {v}) = Set.univ := by rw [hME]; ext x; simp
  have hemem : symPrepend hk τ v ∈ symMul (Nat.add_sub_cancel' hk) (symOne {v})
      (symOn (insert v (M.E \ {v})) (k - 1)) := by
    rw [hins, symOn_univ, symLift_singleton_eq_symMul hk v Set.univ]
    exact ⟨τ, trivial, rfl⟩
  have hcol := hCon (M.E \ {v}) v hv_col (symPrepend hk τ v) hemem
  have hrest : N ↾ symOn (insert v (M.E \ {v})) k = N := by
    rw [hins, symOn_univ, ← hNE, restrict_ground_eq_self]
  rwa [hrest] at hcol

/-- Dual weak characterization for general `2 ≤ k`: equivalence
between `(StrongRRP, ZeroExtP)`, `(RRP, ConingP, ZeroExtP)`, and `CBP`, together with `CycP`
as a consequence. -/
theorem thm_dual_k_weak [Finite V] {k : ℕ} (hk : 2 ≤ k) {N : Matroid (Sym V k)} {M : Matroid V}
    (hME : M.E = Set.univ) (hNE : N.E = Set.univ) :
    List.TFAE
      [ StrongRRP N M ∧ ZeroExtP N M (by omega),
        RRP N M ∧ ConingP N M (by omega) ∧ ZeroExtP N M (by omega),
        CBP N M ] ∧
    (StrongRRP N M ∧ ZeroExtP N M (by omega) → CycP N M) := by
  have hk1 : 1 ≤ k := by omega
  have htfae : List.TFAE
      [ StrongRRP N M ∧ ZeroExtP N M hk1,
        RRP N M ∧ ConingP N M hk1 ∧ ZeroExtP N M hk1,
        CBP N M ] := by
    tfae_have 3 → 1 := fun hCBP ↦
      ⟨hCBP.wcbp.strongRRP hk1 hME, hCBP.zeroExtP hk1 hME hNE⟩
    tfae_have 1 → 2 := fun ⟨hSRRP, hZero⟩ ↦
      ⟨strongRRP_rrp hME hNE hSRRP, hSRRP.coningP hk1 hNE, hZero⟩
    tfae_have 2 → 3 := fun ⟨hRRP, hCon, hZero⟩ ↦
      CBP.of_rrp_zeroExtP_coningP hk1 hME hNE hRRP hZero hCon
    tfae_finish
  refine ⟨htfae, fun h ↦ ?_⟩
  exact CBP.wcbp ((htfae.out 1 3).mp h) |>.cycP hk1 hNE

/-- Dual strong characterization for general `2 ≤ k`: `RRP` and `ExtP`
together imply `DualMultilinearity`, `CycP`, `StrongRRP`, and `ConingP`. -/
theorem thm_dual_k [Finite V] {k : ℕ} (hk : 2 ≤ k) {N : Matroid (Sym V k)} {M : Matroid V}
    (hME : M.E = Set.univ) (hNE : N.E = Set.univ)
    (hRRP : RRP N M) (hExt : ExtP N M (by omega)) :
    DualMultilinearity N M (by omega) ∧ CycP N M ∧ StrongRRP N M ∧ ConingP N M (by omega) := by
  have hk1 : 1 ≤ k := by omega
  have hDM := hExt.dualMultilinearity_of_rrp hk1 hME hNE hRRP
  have hZero := hExt.zeroExtP hME hNE
  have hCon := hExt.coningP hk1 hNE
  have hCBP := CBP.of_rrp_zeroExtP_coningP hk1 hME hNE hRRP hZero hCon
  exact ⟨hDM, hCBP.wcbp.cycP hk1 hNE, hCBP.wcbp.strongRRP hk1 hME, hCon⟩

end GeneralK

section CaseKEqTwo

variable {V : Type*}

private lemma symPair_mem_symMul_symOne_right {v u : V} {Y : Set V} (hu : u ∈ Y) :
    symPair v u ∈
      symMul (Nat.add_sub_cancel' (by omega : 1 ≤ 2)) (symOne {v}) (symOne Y) := by
  refine ⟨symSingleton v, ⟨v, rfl, rfl⟩, symSingleton u, ⟨u, hu, rfl⟩, Sym.ext ?_⟩
  simp [coe_symConcat, coe_symSingleton, coe_symPair, Multiset.singleton_add]

private lemma isCyclic_mem_closure_sdiff {α : Type*} {N : Matroid α} {K : Set α}
    (hK : N.IsCyclic K) {e : α} (he : e ∈ K) : e ∈ N.closure (K \ {e}) := by
  obtain ⟨D, hD, hDK, heD⟩ := mem_cyclicCore_iff.mp (hK.cyclicCore_eq ▸ he)
  have hsub : D \ {e} ⊆ K \ {e} := Set.sdiff_subset_sdiff_left hDK
  exact (N.closure_mono hsub) (IsCircuit.mem_closure_sdiff_singleton_of_mem hD heD)

private lemma exists_circuit_sdiff_singleton_of_isBase_not_isColoop [Finite V] {M : Matroid V}
    {X Y : Set V} (hX : X ⊆ M.E) (hY : (M ↾ X).IsBase Y) {v : V} (hvX : v ∈ X)
    (hcol : ¬ (M ↾ X).IsColoop v) :
    ∃ C : Set V, ∃ vi ∈ X, M.IsCircuit C ∧ v ∈ C ∧ vi ∈ C ∧ vi ∉ Y ∧ C ⊆ insert vi Y := by
  classical
  by_cases hvY : v ∈ Y
  · have hex_init : ∃ C : Set V, (M ↾ X).IsCircuit C ∧ v ∈ C := by
      by_contra hnone
      push Not at hnone
      exact hcol ((isColoop_iff_forall_notMem_isCircuit (by simpa using hvX)).mpr
        fun C hC ↦ hnone C hC)
    let P : ℕ → Prop := fun n ↦
      ∃ C : Set V, (M ↾ X).IsCircuit C ∧ v ∈ C ∧ (C \ Y).ncard = n
    have hP_ex : ∃ n, P n := let ⟨C, hC, hvC⟩ := hex_init; ⟨(C \ Y).ncard, C, hC, hvC, rfl⟩
    let n₀ := Nat.find hP_ex
    obtain ⟨C, hCr, hvC, hCcard⟩ := Nat.find_spec hP_ex
    have hCY_ne : (C \ Y).Nonempty := by
      by_contra hempty
      rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at hempty
      exact hCr.not_indep (hY.indep.subset hempty)
    have hn₀_le : n₀ ≤ 1 := by
      by_contra hgt
      have hn₀_ge : 2 ≤ n₀ := by omega
      obtain ⟨u, huCY⟩ := hCY_ne
      have huC : u ∈ C := huCY.1
      have huY : u ∉ Y := huCY.2
      have huX : u ∈ (M ↾ X).E := by simpa using hCr.subset_ground huC
      let D := (M ↾ X).fundCircuit u Y
      have hDr : (M ↾ X).IsCircuit D := hY.fundCircuit_isCircuit huX huY
      have huD : u ∈ D := (M ↾ X).mem_fundCircuit u Y
      have hDsub : D ⊆ insert u Y := (M ↾ X).fundCircuit_subset_insert u Y
      have hDY_sub : D \ Y ⊆ {u} := fun z ⟨hzD, hzY⟩ ↦
        (mem_insert_iff.mp (hDsub hzD)).resolve_right hzY
      by_cases hvD : v ∈ D
      · have hlt : (D \ Y).ncard < n₀ := by
          have hle := Set.ncard_le_ncard hDY_sub (Set.finite_singleton u)
          rw [Set.ncard_singleton] at hle
          omega
        exact Nat.find_min hP_ex hlt ⟨D, hDr, hvD, rfl⟩
      · obtain ⟨C', hC'sub, hC'r, hvC'⟩ :=
          hCr.strong_elimination hDr huC huD hvC hvD
        have hC'Y_sub : C' \ Y ⊆ (C \ Y) \ {u} := by
          intro z ⟨hzC', hzY⟩
          obtain ⟨hzCD, hzu⟩ := hC'sub hzC'
          refine ⟨⟨hzCD.elim id fun hzD ↦ ?_, hzY⟩, hzu⟩
          exact (hzu (mem_singleton_iff.mp (hDY_sub ⟨hzD, hzY⟩))).elim
        have hlt_card : (C' \ Y).ncard < (C \ Y).ncard := by
          have hfin : (C \ Y).Finite := Set.toFinite _
          have hstep := Set.ncard_sdiff_singleton_add_one huCY hfin
          have hle := Set.ncard_le_ncard hC'Y_sub hfin.sdiff
          omega
        exact Nat.find_min hP_ex (hCcard ▸ hlt_card) ⟨C', hC'r, hvC', rfl⟩
    obtain ⟨vi, hviCY⟩ := hCY_ne
    have hCY_sub : C \ Y ⊆ {vi} := by
      have h1 : (C \ Y).ncard = 1 := by
        have hpos : 0 < (C \ Y).ncard := (Set.ncard_pos (Set.toFinite _)).mpr ⟨vi, hviCY⟩
        omega
      obtain ⟨w, hw⟩ := Set.ncard_eq_one.mp h1
      have hvw : vi = w := mem_singleton_iff.mp (hw ▸ hviCY)
      rw [hw, hvw]
    obtain ⟨hC, hCX⟩ := (restrict_isCircuit_iff hX).mp hCr
    refine ⟨C, vi, hCX hviCY.1, hC, hvC, hviCY.1, hviCY.2, fun z hzC ↦ ?_⟩
    by_cases hzY : z ∈ Y
    · exact mem_insert_of_mem vi hzY
    · rw [mem_singleton_iff.mp (hCY_sub ⟨hzC, hzY⟩)]
      exact mem_insert vi Y
  · have hCr : (M ↾ X).IsCircuit ((M ↾ X).fundCircuit v Y) :=
      hY.fundCircuit_isCircuit (by simpa using hvX) hvY
    obtain ⟨hC, _⟩ := (restrict_isCircuit_iff hX).mp hCr
    exact ⟨(M ↾ X).fundCircuit v Y, v, hvX, hC, (M ↾ X).mem_fundCircuit v Y,
      (M ↾ X).mem_fundCircuit v Y, hvY, (M ↾ X).fundCircuit_subset_insert v Y⟩

private lemma mason_k_eq_two_tree [Finite V] {N : Matroid (Sym V 2)} {M : Matroid V}
    (hME : M.E = Set.univ) (hNE : N.E = Set.univ) (hCyc : CycP N M) :
    ∀ {X : Set V} (T : ConstructionTree M 2 X), symOn X 2 ⊆ N.closure T.toSet
  | _, .leafIndep _ _ => by
      rw [ConstructionTree.toSet_leafIndep]
      exact N.subset_closure _ (hNE ▸ subset_univ _)
  | X, .node hk hXdep v hv hcol l r => by
      have hleft :
          symOn (X \ {v}) 2 ⊆ N.closure (ConstructionTree.node hk hXdep v hv hcol l r).toSet :=
        (mason_k_eq_two_tree hME hNE hCyc l).trans
          (N.closure_mono (by rw [ConstructionTree.toSet_node]; exact subset_union_left))
      have hr_base : ∃ Y : Set V, (M ↾ X).IsBase Y ∧ r.toSet = symOne Y := by
        cases r with
        | leafOne hY => exact ⟨_, hY, rfl⟩
        | leafIndep _ hXind => exact (hXdep.not_indep hXind).elim
        | node hk _ _ _ _ _ _ => omega
      obtain ⟨Y, hY, hr_eq⟩ := hr_base
      have hright : ∀ u ∈ Y, symPair v u ∈
          N.closure (ConstructionTree.node hk hXdep v hv hcol l r).toSet := by
        intro u hu
        refine N.subset_closure _ (hNE ▸ subset_univ _) ?_
        rw [ConstructionTree.toSet_node, hr_eq]
        exact Or.inr (symPair_mem_symMul_symOne_right hu)
      obtain ⟨C, vi, hviX, hC, hvC, hviC, hviY, hCsub⟩ :=
        exists_circuit_sdiff_singleton_of_isBase_not_isColoop (hME ▸ subset_univ X) hY hv hcol
      have hCX : C ⊆ X := fun z hz ↦ (hCsub hz).elim (· ▸ hviX) (hY.subset_ground ·)
      have hNC_cyc : N.IsCyclic (symOn C 2) := hCyc C hC.isCyclic
      have hvi_pair_sub : symOn C 2 \ {symPair v vi} ⊆
          N.closure (ConstructionTree.node hk hXdep v hv hcol l r).toSet := by
        intro e ⟨heC, he_ne⟩
        by_cases hve : v ∈ e
        · obtain ⟨t, ht⟩ := Sym.exists_cons_of_mem hve
          obtain ⟨u, z, rfl⟩ := Sym.exists_eq_cons_of_succ t
          rw [Sym.eq_nil_of_card_zero z] at ht
          have he_eq : e = symPair v u := ht
          have huC : u ∈ C := heC u (he_eq ▸ (mem_symPair.mpr (Or.inr rfl)))
          have hu_ne : u ≠ vi := fun h ↦ he_ne (he_eq.trans (h ▸ rfl))
          have huY : u ∈ Y := (mem_insert_iff.mp (hCsub huC)).resolve_left hu_ne
          rw [he_eq]
          exact hright u huY
        · exact hleft fun w hw ↦ ⟨hCX (heC w hw), fun h ↦ hve (h ▸ hw)⟩
      have hvi_mem : symPair v vi ∈ symOn C 2 := fun w hw ↦
        (mem_symPair.mp hw).elim (· ▸ hvC) (· ▸ hviC)
      have hvi_cl : symPair v vi ∈
          N.closure (ConstructionTree.node hk hXdep v hv hcol l r).toSet :=
        N.closure_subset_closure_of_subset_closure hvi_pair_sub
          (isCyclic_mem_closure_sdiff hNC_cyc hvi_mem)
      have hall_v : ∀ w ∈ X, symPair v w ∈
          N.closure (ConstructionTree.node hk hXdep v hv hcol l r).toSet := by
        intro w hwX
        by_cases hwY : w ∈ Y
        · exact hright w hwY
        · by_cases hwvi : w = vi
          · exact hwvi ▸ hvi_cl
          · let Cw := (M ↾ X).fundCircuit w Y
            have hCwr : (M ↾ X).IsCircuit Cw := hY.fundCircuit_isCircuit (by simpa using hwX) hwY
            obtain ⟨hCw, hCwX⟩ := (restrict_isCircuit_iff (hME ▸ subset_univ X)).mp hCwr
            have hCw_sub : Cw ⊆ insert w Y := (M ↾ X).fundCircuit_subset_insert w Y
            have hwCw : w ∈ Cw := (M ↾ X).mem_fundCircuit w Y
            have hU_cyc : M.IsCyclic (Cw ∪ C) := hCw.isCyclic.union hC.isCyclic
            have hNU_cyc : N.IsCyclic (symOn (Cw ∪ C) 2) := hCyc (Cw ∪ C) hU_cyc
            have hw_mem : symPair v w ∈ symOn (Cw ∪ C) 2 := fun z hz ↦
              (mem_symPair.mp hz).elim (fun h ↦ Or.inr (h ▸ hvC)) (fun h ↦ Or.inl (h ▸ hwCw))
            have hw_diff_sub : symOn (Cw ∪ C) 2 \ {symPair v w} ⊆
                N.closure (ConstructionTree.node hk hXdep v hv hcol l r).toSet := by
              intro e ⟨heU, he_ne⟩
              by_cases hve : v ∈ e
              · obtain ⟨t, ht⟩ := Sym.exists_cons_of_mem hve
                obtain ⟨u, z, rfl⟩ := Sym.exists_eq_cons_of_succ t
                rw [Sym.eq_nil_of_card_zero z] at ht
                have he_eq : e = symPair v u := ht
                have huU : u ∈ Cw ∪ C := heU u (he_eq ▸ (mem_symPair.mpr (Or.inr rfl)))
                have hu_ne : u ≠ w := fun h ↦ he_ne (he_eq.trans (h ▸ rfl))
                rw [he_eq]
                rcases huU with huCw | huC
                · have huY : u ∈ Y := (mem_insert_iff.mp (hCw_sub huCw)).resolve_left hu_ne
                  exact hright u huY
                · rcases mem_insert_iff.mp (hCsub huC) with rfl | huY
                  · exact hvi_cl
                  · exact hright u huY
              · exact hleft fun z hz ↦
                  ⟨(union_subset hCwX hCX) (heU z hz), fun h ↦ hve (h ▸ hz)⟩
            exact N.closure_subset_closure_of_subset_closure hw_diff_sub
              (isCyclic_mem_closure_sdiff hNU_cyc hw_mem)
      intro e heX
      by_cases hve : v ∈ e
      · obtain ⟨t, ht⟩ := Sym.exists_cons_of_mem hve
        obtain ⟨w, z, rfl⟩ := Sym.exists_eq_cons_of_succ t
        rw [Sym.eq_nil_of_card_zero z] at ht
        have he_eq : e = symPair v w := ht
        rw [he_eq]
        exact hall_v w (heX w (he_eq ▸ mem_symPair.mpr (Or.inr rfl)))
      · exact hleft fun z hz ↦ ⟨heX z hz, fun h ↦ hve (h ▸ hz)⟩

/-- If `k = 2` and `N` satisfies `CycP` with respect to `M`, then every canonical subset `S` of
`Sym_2(X)` is a spanning set of `N ↾ Sym_2(X)`. -/
theorem mason_k_eq_two_spanning [Finite V] {N : Matroid (Sym V 2)} {M : Matroid V}
    (hME : M.E = Set.univ) (hNE : N.E = Set.univ) (hCyc : CycP N M)
    {X : Set V} {S : Set (Sym V 2)} (hS : IsCanonicalSubset M 2 X S) :
    (N ↾ symOn X 2).Spanning S := by
  obtain ⟨T, rfl⟩ := hS.exists_constructionTree
  rw [spanning_iff_closure_eq (by rw [restrict_ground_eq]; exact hS.subset_symOn)]
  rw [restrict_closure_eq _ hS.subset_symOn, restrict_ground_eq]
  exact Set.Subset.antisymm inter_subset_right
    (Set.subset_inter (mason_k_eq_two_tree hME hNE hCyc T) Subset.rfl)

private lemma spanning_isBase_of_ncard_le_rank {α : Type*} {N : Matroid α} [N.Finite]
    {S : Set α} (hSpan : N.Spanning S) (hCard : S.ncard ≤ N.rank) : N.IsBase S := by
  obtain ⟨B, hB, hBS⟩ := hSpan.exists_isBase_subset
  have hEq : B = S := Set.eq_of_subset_of_ncard_le hBS
    (by rw [hB.ncard_eq_rank]; exact hCard) (N.set_finite S hSpan.subset_ground)
  exact hEq ▸ hB

/-- Dual weak characterization for `k = 2`: equivalence between
`(RRP, CycP)`, `(CycP, ZeroExtP)`, `(StrongRRP, ZeroExtP)`, and `(RRP, ConingP, ZeroExtP)`. -/
theorem thm_dual_2_weak [Finite V] {N : Matroid (Sym V 2)} {M : Matroid V}
    (hME : M.E = Set.univ) (hNE : N.E = Set.univ) :
    List.TFAE
      [ RRP N M ∧ CycP N M,
        CycP N M ∧ ZeroExtP N M (by omega),
        StrongRRP N M ∧ ZeroExtP N M (by omega),
        RRP N M ∧ ConingP N M (by omega) ∧ ZeroExtP N M (by omega) ] := by
  have _ : N.Finite := ⟨hNE ▸ Set.finite_univ⟩
  have hk_weak := thm_dual_k_weak (by omega : 2 ≤ 2) hME hNE
  have h3_wcbp : StrongRRP N M ∧ ZeroExtP N M (by omega) ↔ WCBP N M :=
    (hk_weak.1.out 1 3).trans ⟨CBP.wcbp, WCBP.cbp_two⟩
  tfae_have 3 ↔ 4 := hk_weak.1.out 1 2
  tfae_have 3 → 2 := fun h ↦ ⟨hk_weak.2 h, h.2⟩
  tfae_have 3 → 1 := fun h ↦ ⟨strongRRP_rrp hME hNE h.1, hk_weak.2 h⟩
  tfae_have 2 → 3 := fun ⟨hCyc, hZero⟩ ↦ h3_wcbp.mpr fun X S hS ↦ by
    have hInd : (N ↾ symOn X 2).Indep S := restrict_indep_iff.mpr
      ⟨(hS.zeroExtReachable (by omega) (Set.toFinite X)).indep hZero N.empty_indep,
        hS.subset_symOn⟩
    exact (mason_k_eq_two_spanning hME hNE hCyc hS).isBase_of_indep hInd
  tfae_have 1 → 3 := fun ⟨hRRP, hCyc⟩ ↦ by
    have hV_base : ∀ S : Set (Sym V 2), IsCanonicalSubset M 2 Set.univ S → N.IsBase S :=
      fun S hS ↦ by
        have hSpan := mason_k_eq_two_spanning hME hNE hCyc hS
        rw [symOn_univ, ← hNE, restrict_ground_eq_self] at hSpan
        have hCard : S.ncard ≤ N.rank := by
          rw [hS.ncard_eq Set.finite_univ, Set.ncard_univ, ← hME, rk_ground, hRRP]
        exact spanning_isBase_of_ncard_le_rank hSpan hCard
    have hSRRP : StrongRRP N M := fun X ↦ by
      obtain ⟨BX, hBX⟩ := (M ↾ X).exists_isBase
      obtain ⟨BV, hBV, hBX_sub⟩ := (restrict_indep_iff.mp hBX.indep).1.exists_isBase_superset
      have hBV_r : (M ↾ Set.univ).IsBase BV := by rwa [← hME, restrict_ground_eq_self]
      let SX := symMul (Nat.add_sub_cancel' (by omega : 1 ≤ 2)) (symOne BX) (symOn X 1)
      let SV := symMul (Nat.add_sub_cancel' (by omega : 1 ≤ 2)) (symOne BV) (symOn Set.univ 1)
      have hSX_can : IsCanonicalSubset M 2 X SX :=
        isCanonicalSubset_mul_base (by omega : 1 ≤ 2) (Set.toFinite X) (hME ▸ subset_univ _) hBX
      have hSV_can : IsCanonicalSubset M 2 Set.univ SV :=
        isCanonicalSubset_mul_base (by omega : 1 ≤ 2) Set.finite_univ (by rw [hME]) hBV_r
      have hSX_SV : SX ⊆ SV :=
        symMul_mono (image_mono hBX_sub) (symOn_mono (subset_univ X) 1)
      have hSX_ind : (N ↾ symOn X 2).Indep SX := restrict_indep_iff.mpr
        ⟨(hV_base SV hSV_can).indep.subset hSX_SV, hSX_can.subset_symOn⟩
      have hSX_base : (N ↾ symOn X 2).IsBase SX :=
        (mason_k_eq_two_spanning hME hNE hCyc hSX_can).isBase_of_indep hSX_ind
      have hrk : (N ↾ symOn X 2).rank = N.rk (symOn X 2) := by
        rw [← rk_ground, restrict_ground_eq, restrict_rk_eq N Subset.rfl]
      rw [← hrk, ← hSX_base.ncard_eq_rank, hSX_can.ncard_eq (Set.toFinite X)]
    refine h3_wcbp.mpr fun X S hS ↦ ?_
    have hSpan := mason_k_eq_two_spanning hME hNE hCyc hS
    have hrk : (N ↾ symOn X 2).rank = N.rk (symOn X 2) := by
      rw [← rk_ground, restrict_ground_eq, restrict_rk_eq N Subset.rfl]
    have hCard : S.ncard ≤ (N ↾ symOn X 2).rank := by
      rw [hrk, hSRRP X, hS.ncard_eq (Set.toFinite X)]
    have _ : (N ↾ symOn X 2).Finite := ⟨Set.toFinite _⟩
    exact spanning_isBase_of_ncard_le_rank hSpan hCard
  tfae_finish

/-- Dual strong characterization for `k = 2`: equivalence between
`IsSymPower N✶ M✶`, `(RRP, DualMultilinearity)`, `(RRP, CoCP)`, `(RRP, ExtP)`, and
`(CycP, ExtP)`. -/
theorem thm_dual_2 [Finite V] {N : Matroid (Sym V 2)} {M : Matroid V}
    (hME : M.E = Set.univ) (hNE : N.E = Set.univ) :
    List.TFAE
      [ IsSymPower N✶ M✶ (by omega),
        RRP N M ∧ DualMultilinearity N M (by omega),
        RRP N M ∧ CoCP N M (by omega),
        RRP N M ∧ ExtP N M (by omega),
        CycP N M ∧ ExtP N M (by omega) ] := by
  have hk2 : 1 ≤ 2 := by omega
  have h12 : IsSymPower N✶ M✶ hk2 ↔ RRP N M ∧ DualMultilinearity N M hk2 := by
    rw [isSymPower_def, rrp_iff_dual_spRankProp hME hNE, dualMultilinearity_iff_dual hNE hk2,
      and_comm (a := SymQPower N✶ M✶ hk2)]
    exact and_congr_right fun _ ↦ ⟨SymQPower.multilinearity, multilinearity_symQPower_two⟩
  tfae_have 1 ↔ 2 := h12
  tfae_have 2 → 3 := fun ⟨hRRP, hDM⟩ ↦ ⟨hRRP, hDM.coCP hNE⟩
  tfae_have 3 → 4 := fun ⟨hRRP, hCoC⟩ ↦ ⟨hRRP, hCoC.extP hME hNE⟩
  tfae_have 4 → 5 := fun ⟨hRRP, hExt⟩ ↦
    ⟨(thm_dual_k (by omega : 2 ≤ 2) hME hNE hRRP hExt).2.1, hExt⟩
  tfae_have 5 → 2 := fun ⟨hCyc, hExt⟩ ↦ by
    have hZero := hExt.zeroExtP hME hNE
    have hW := (thm_dual_2_weak hME hNE).out 2 1
    have hRRP := (hW.mp ⟨hCyc, hZero⟩).1
    exact ⟨hRRP, (thm_dual_k (by omega : 2 ≤ 2) hME hNE hRRP hExt).1⟩
  tfae_finish

end CaseKEqTwo

section UniformKThree

variable {V : Type*}

private lemma unifOn_dep_iff_ncard_gt [Finite V] {r : ℕ} {X : Set V} :
    (unifOn (Set.univ : Set V) r).Dep X ↔ r < X.ncard := by
  rw [dep_iff, unifOn_ground, unifOn_indep_iff, and_iff_right (subset_univ X),
    and_iff_left (subset_univ X), ← (Set.toFinite X).cast_ncard_eq, Nat.cast_le, not_le]

private lemma unifOn_isCircuit_iff_ncard_eq [Finite V] {r : ℕ} {C : Set V} :
    (unifOn (Set.univ : Set V) r).IsCircuit C ↔ C.ncard = r + 1 := by
  rw [unifOn_isCircuit_iff, and_iff_right (subset_univ C), ← (Set.toFinite C).cast_ncard_eq]
  norm_cast

private lemma unifOn_isBase_restrict [Finite V] {r : ℕ} {X B : Set V}
    (hBX : B ⊆ X) (hBcard : B.ncard = r) :
    ((unifOn (Set.univ : Set V) r) ↾ X).IsBase B := by
  rw [isBase_iff_maximal_indep, maximal_subset_iff]
  refine ⟨restrict_indep_iff.mpr
    ⟨unifOn_indep_iff.mpr ⟨subset_univ _, by rw [← (Set.toFinite B).cast_ncard_eq, hBcard]⟩, hBX⟩,
    fun I hIr hBI ↦ ?_⟩
  obtain ⟨hI, _⟩ := restrict_indep_iff.mp hIr
  have hIle : I.ncard ≤ r :=
    Nat.cast_le.mp ((Set.toFinite I).cast_ncard_eq.symm ▸ (unifOn_indep_iff.mp hI).2)
  exact Set.eq_of_subset_of_ncard_le hBI (hBcard ▸ hIle) (Set.toFinite I)

private lemma symMul_one_symOn_eq_v_mul_B_mul_X {v : V} {B X : Set V} :
    symMul (Nat.add_sub_cancel' (by omega : 1 ≤ 3)) (symOne {v})
      (symMul (Nat.add_sub_cancel' (by omega : 1 ≤ 2)) (symOne B) (symOn X 1)) =
      { e : Sym V 3 | ∃ b ∈ B, ∃ u ∈ X, e = v ::ₛ b ::ₛ u ::ₛ Sym.nil } := by
  ext e
  simp only [mem_symMul, mem_symOne, mem_singleton_iff, mem_symOn, mem_ofPred_eq]
  constructor
  · rintro ⟨_, ⟨v', hv', rfl⟩, _, ⟨_, ⟨b, hbB, rfl⟩, β, hβ, rfl⟩, rfl⟩
    have hv_eq : v' = v := hv'
    subst hv_eq
    obtain ⟨u, z, rfl⟩ := Sym.exists_eq_cons_of_succ β
    rw [Sym.eq_nil_of_card_zero z] at hβ ⊢
    refine ⟨b, hbB, u, hβ u (Sym.mem_cons_self _ _), Sym.ext ?_⟩
    simp only [coe_symConcat, coe_symSingleton, Sym.coe_cons, Sym.coe_nil,
      Multiset.singleton_add, Multiset.cons_zero]
  · rintro ⟨b, hbB, u, huX, rfl⟩
    refine ⟨symSingleton v, ⟨v, rfl, rfl⟩,
      symConcat (Nat.add_sub_cancel' (by omega : 1 ≤ 2)) (symSingleton b) (symSingleton u),
      ⟨symSingleton b, ⟨b, hbB, rfl⟩, symSingleton u, fun w hw ↦ by
        rw [mem_symSingleton] at hw; exact hw ▸ huX, rfl⟩, Sym.ext ?_⟩
    simp only [coe_symConcat, coe_symSingleton, Sym.coe_cons, Sym.coe_nil,
      Multiset.singleton_add, Multiset.cons_zero]

private lemma cycP_three_closure [Finite V] {N : Matroid (Sym V 3)} (hNE : N.E = Set.univ)
    {r : ℕ} (hr : 1 ≤ r) (hCyc : CycP N (unifOn Set.univ r)) :
    ∀ n : ℕ, ∀ X : Set V, X.ncard = n →
      ∃ S : Set (Sym V 3), IsCanonicalSubset (unifOn Set.univ r) 3 X S ∧
        symOn X 3 ⊆ N.closure S := by
  classical
  let M := unifOn (Set.univ : Set V) r
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro X hXcard
    by_cases hXind : M.Indep X
    · exact ⟨symOn X 3, IsCanonicalSubset.indep (by omega) hXind,
        N.subset_closure _ (hNE ▸ subset_univ _)⟩
    · have hXdep : M.Dep X := ⟨hXind, by simp [M]⟩
      have hr_lt : r < X.ncard := unifOn_dep_iff_ncard_gt.mp hXdep
      have hX_ge2 : 2 ≤ X.ncard := by omega
      obtain ⟨v, hvX⟩ := (Set.ncard_pos (Set.toFinite X)).mp (by omega)
      have hdiff_lt : (X \ {v}).ncard < n := by
        have hstep := Set.ncard_sdiff_singleton_add_one hvX (Set.toFinite X)
        omega
      obtain ⟨S', hS'_can, hS'_cl⟩ := ih _ hdiff_lt (X \ {v}) rfl
      have hv_ind : (M ↾ X).Indep {v} := by
        rw [restrict_indep_iff, unifOn_indep_iff, encard_singleton]
        exact ⟨⟨subset_univ _, by exact_mod_cast hr⟩, singleton_subset_iff.mpr hvX⟩
      obtain ⟨BX, hBX, hvBX⟩ := hv_ind.exists_isBase_superset
      have hvBX' : v ∈ BX := hvBX (mem_singleton v)
      have hBX_sub : BX ⊆ X := hBX.subset_ground
      have hBX_card : BX.ncard = r := by
        have hrk : (M ↾ X).rank = r := by
          rw [← rk_ground, restrict_ground_eq, restrict_rk_eq M Subset.rfl,
            rk_def, unifOn_eRk_eq, inter_univ, ← (Set.toFinite X).cast_ncard_eq,
            min_eq_right (Nat.cast_le.mpr hr_lt.le)]
          rfl
        rw [hBX.ncard_eq_rank, hrk]
      have hv_notcol : ¬ (M ↾ X).IsColoop v := by
        have hXdiff_ge : r ≤ (X \ {v}).ncard := by
          have hstep := Set.ncard_sdiff_singleton_add_one hvX (Set.toFinite X)
          omega
        obtain ⟨B', hB'sub, hB'card⟩ := Set.exists_subset_encard_eq (k := (r : ℕ∞)) (by
          rw [← (Set.toFinite (X \ {v})).cast_ncard_eq]; exact Nat.cast_le.mpr hXdiff_ge)
        have hB'fin : B'.Finite := Set.finite_of_encard_eq_coe hB'card
        have hB'ncard : B'.ncard = r := by
          rw [← Nat.cast_inj (R := ℕ∞), hB'fin.cast_ncard_eq, hB'card]
        have hB'_base := unifOn_isBase_restrict (hB'sub.trans sdiff_subset) hB'ncard
        intro hcol
        exact (hB'sub (hcol.mem_of_isBase hB'_base)).2 rfl
      let R0 := symMul (Nat.add_sub_cancel' (by omega : 1 ≤ 2)) (symOne BX) (symOn X 1)
      have hR0_can : IsCanonicalSubset M 2 X R0 :=
        isCanonicalSubset_mul_base (by omega : 1 ≤ 2) (Set.toFinite X) (by simp [M]) hBX
      let SX := S' ∪ symMul (Nat.add_sub_cancel' (by omega : 1 ≤ 3)) (symOne {v}) R0
      have hSX_can : IsCanonicalSubset M 3 X SX :=
        IsCanonicalSubset.step_union (by omega : 2 ≤ 3) hXdep hvX hv_notcol hS'_can hR0_can
      have hleft_cl : symOn (X \ {v}) 3 ⊆ N.closure SX :=
        hS'_cl.trans (N.closure_mono subset_union_left)
      have hprod_cl : ∀ b ∈ BX, ∀ u ∈ X, v ::ₛ b ::ₛ u ::ₛ Sym.nil ∈ N.closure SX := by
        intro b hb u hu
        refine N.subset_closure _ (hNE ▸ subset_univ _) (Or.inr ?_)
        rw [symMul_one_symOn_eq_v_mul_B_mul_X]
        exact ⟨b, hb, u, hu, rfl⟩
      have hvu_cl : ∀ u ∈ X \ BX, v ::ₛ u ::ₛ u ::ₛ Sym.nil ∈ N.closure SX := by
        intro u ⟨huX, huBX⟩
        let Cu := insert u BX
        have hCu_card : Cu.ncard = r + 1 := by
          rw [Set.ncard_insert_of_notMem huBX (Set.toFinite BX), hBX_card]
        have hCu_cyc : N.IsCyclic (symOn Cu 3) :=
          hCyc Cu (unifOn_isCircuit_iff_ncard_eq.mpr hCu_card).isCyclic
        have hCu_diff : symOn Cu 3 \ {v ::ₛ u ::ₛ u ::ₛ Sym.nil} ⊆ N.closure SX := by
          intro e ⟨heCu, he_ne⟩
          by_cases hve : v ∈ e
          · obtain ⟨t, ht⟩ := Sym.exists_cons_of_mem hve
            obtain ⟨x, r1, hr1⟩ := Sym.exists_eq_cons_of_succ t
            obtain ⟨y, z, rfl⟩ := Sym.exists_eq_cons_of_succ r1
            subst hr1
            rw [Sym.eq_nil_of_card_zero z] at ht
            have he_eq : e = v ::ₛ x ::ₛ y ::ₛ Sym.nil := ht
            have hxCu : x ∈ Cu := heCu x (he_eq ▸ by simp)
            have hyCu : y ∈ Cu := heCu y (he_eq ▸ by simp)
            rw [he_eq]
            by_cases hxB : x ∈ BX
            · exact hprod_cl x hxB y (insert_subset huX hBX_sub hyCu)
            · by_cases hyB : y ∈ BX
              · rw [show x ::ₛ y ::ₛ Sym.nil = y ::ₛ x ::ₛ Sym.nil from Sym.cons_swap x y Sym.nil]
                exact hprod_cl y hyB x (insert_subset huX hBX_sub hxCu)
              · have hxu : x = u := (mem_insert_iff.mp hxCu).resolve_right hxB
                have hyu : y = u := (mem_insert_iff.mp hyCu).resolve_right hyB
                rw [hxu, hyu] at he_eq
                exact (he_ne he_eq).elim
          · exact hleft_cl fun w hw ↦
              ⟨insert_subset huX hBX_sub (heCu w hw), fun h ↦ hve (h ▸ hw)⟩
        have hvu_mem : v ::ₛ u ::ₛ u ::ₛ Sym.nil ∈ symOn Cu 3 := fun w hw ↦ by
          simp only [Sym.mem_cons, Sym.notMem_nil, or_false] at hw
          rcases hw with hw | hw | hw <;> rw [hw]
          · exact mem_insert_of_mem u hvBX'
          · exact mem_insert u BX
          · exact mem_insert u BX
        exact N.closure_subset_closure_of_subset_closure hCu_diff
          (isCyclic_mem_closure_sdiff hCu_cyc hvu_mem)
      have hvuu_cl : ∀ u₁ ∈ X \ BX, ∀ u₂ ∈ X \ BX, u₁ ≠ u₂ →
          v ::ₛ u₁ ::ₛ u₂ ::ₛ Sym.nil ∈ N.closure SX := by
        intro u₁ ⟨hu₁X, hu₁BX⟩ u₂ ⟨hu₂X, hu₂BX⟩ hne
        let D := insert u₁ (insert u₂ BX)
        have hC₁ : M.IsCircuit (insert u₁ BX) := unifOn_isCircuit_iff_ncard_eq.mpr
          (by rw [Set.ncard_insert_of_notMem hu₁BX (Set.toFinite BX), hBX_card])
        have hC₂ : M.IsCircuit (insert u₂ BX) := unifOn_isCircuit_iff_ncard_eq.mpr
          (by rw [Set.ncard_insert_of_notMem hu₂BX (Set.toFinite BX), hBX_card])
        have hDeq : insert u₁ BX ∪ insert u₂ BX = D := by
          ext w; simp [D, or_left_comm]
        have hD_cyc : N.IsCyclic (symOn D 3) :=
          hCyc D (hDeq ▸ hC₁.isCyclic.union hC₂.isCyclic)
        have hD_diff : symOn D 3 \ {v ::ₛ u₁ ::ₛ u₂ ::ₛ Sym.nil} ⊆ N.closure SX := by
          intro e ⟨heD, he_ne⟩
          by_cases hve : v ∈ e
          · obtain ⟨t, ht⟩ := Sym.exists_cons_of_mem hve
            obtain ⟨x, r1, hr1⟩ := Sym.exists_eq_cons_of_succ t
            obtain ⟨y, z, rfl⟩ := Sym.exists_eq_cons_of_succ r1
            subst hr1
            rw [Sym.eq_nil_of_card_zero z] at ht
            have he_eq : e = v ::ₛ x ::ₛ y ::ₛ Sym.nil := ht
            have hxD : x ∈ D := heD x (he_eq ▸ by simp)
            have hyD : y ∈ D := heD y (he_eq ▸ by simp)
            have hDX : D ⊆ X := insert_subset hu₁X (insert_subset hu₂X hBX_sub)
            rw [he_eq]
            by_cases hxB : x ∈ BX
            · exact hprod_cl x hxB y (hDX hyD)
            · by_cases hyB : y ∈ BX
              · rw [show x ::ₛ y ::ₛ Sym.nil = y ::ₛ x ::ₛ Sym.nil from Sym.cons_swap x y Sym.nil]
                exact hprod_cl y hyB x (hDX hxD)
              · have hx12 : x = u₁ ∨ x = u₂ := by
                  rcases mem_insert_iff.mp hxD with rfl | h
                  · exact Or.inl rfl
                  · exact Or.inr ((mem_insert_iff.mp h).resolve_right hxB)
                have hy12 : y = u₁ ∨ y = u₂ := by
                  rcases mem_insert_iff.mp hyD with rfl | h
                  · exact Or.inl rfl
                  · exact Or.inr ((mem_insert_iff.mp h).resolve_right hyB)
                rcases hx12 with hxu | hxu <;> rcases hy12 with hyu | hyu <;>
                    rw [hxu, hyu] at he_eq ⊢
                · exact hvu_cl _ ⟨hu₁X, hu₁BX⟩
                · exact (he_ne he_eq).elim
                · exact (he_ne (he_eq.trans
                    (congrArg (v ::ₛ ·) (Sym.cons_swap u₂ u₁ Sym.nil)))).elim
                · exact hvu_cl _ ⟨hu₂X, hu₂BX⟩
          · exact hleft_cl fun w hw ↦
              ⟨(insert_subset hu₁X (insert_subset hu₂X hBX_sub)) (heD w hw), fun h ↦ hve (h ▸ hw)⟩
        have hvu₁₂_mem : v ::ₛ u₁ ::ₛ u₂ ::ₛ Sym.nil ∈ symOn D 3 := fun w hw ↦ by
          simp only [Sym.mem_cons, Sym.notMem_nil, or_false] at hw
          rcases hw with hw | hw | hw <;> rw [hw]
          · exact mem_insert_of_mem u₁ (mem_insert_of_mem u₂ hvBX')
          · exact mem_insert u₁ _
          · exact mem_insert_of_mem u₁ (mem_insert u₂ BX)
        exact N.closure_subset_closure_of_subset_closure hD_diff
          (isCyclic_mem_closure_sdiff hD_cyc hvu₁₂_mem)
      refine ⟨SX, hSX_can, fun e heX ↦ ?_⟩
      by_cases hve : v ∈ e
      · obtain ⟨t, ht⟩ := Sym.exists_cons_of_mem hve
        obtain ⟨x, r1, hr1⟩ := Sym.exists_eq_cons_of_succ t
        obtain ⟨y, z, rfl⟩ := Sym.exists_eq_cons_of_succ r1
        subst hr1
        rw [Sym.eq_nil_of_card_zero z] at ht
        have he_eq : e = v ::ₛ x ::ₛ y ::ₛ Sym.nil := ht
        have hxX : x ∈ X := heX x (he_eq ▸ by simp)
        have hyX : y ∈ X := heX y (he_eq ▸ by simp)
        rw [he_eq]
        by_cases hxB : x ∈ BX
        · exact hprod_cl x hxB y hyX
        · by_cases hyB : y ∈ BX
          · rw [show x ::ₛ y ::ₛ Sym.nil = y ::ₛ x ::ₛ Sym.nil from Sym.cons_swap x y Sym.nil]
            exact hprod_cl y hyB x hxX
          · rcases eq_or_ne x y with rfl | hxy
            · exact hvu_cl x ⟨hxX, hxB⟩
            · exact hvuu_cl x ⟨hxX, hxB⟩ y ⟨hyX, hyB⟩ hxy
      · exact hleft_cl fun w hw ↦ ⟨heX w hw, fun h ↦ hve (h ▸ hw)⟩

/-- If `M` is a uniform matroid on `V` of rank at least `1` (`r ≥ 1`) and `N` satisfies `CycP`
with respect to `M`, then every `X ⊆ V` has a canonical subset of `Sym_3(X)` spanning
`N ↾ Sym_3(X)`. -/
theorem cycP_three_spanning [Finite V] {N : Matroid (Sym V 3)} (hNE : N.E = Set.univ)
    {r : ℕ} (hr : 1 ≤ r) (hCyc : CycP N (unifOn Set.univ r)) (X : Set V) :
    ∃ S : Set (Sym V 3), IsCanonicalSubset (unifOn Set.univ r) 3 X S ∧
      (N ↾ symOn X 3).Spanning S := by
  obtain ⟨S, hScan, hScl⟩ := cycP_three_closure hNE hr hCyc X.ncard X rfl
  refine ⟨S, hScan, ?_⟩
  rw [spanning_iff_closure_eq (by rw [restrict_ground_eq]; exact hScan.subset_symOn),
    restrict_closure_eq _ hScan.subset_symOn, restrict_ground_eq]
  exact Set.Subset.antisymm inter_subset_right (Set.subset_inter hScl Subset.rfl)

/-- For `k = 3` and a uniform matroid `M` of rank at least `1`, any combination of one property
from `{RRP, CycP}` and one from `{ExtP, CoCP, DualMultilinearity}` implies all five. -/
theorem thm_abstract_rigidity_k_3 [Finite V] {N : Matroid (Sym V 3)} (hNE : N.E = Set.univ)
    {r : ℕ} (hr : 1 ≤ r)
    (h1 : RRP N (unifOn Set.univ r) ∨ CycP N (unifOn Set.univ r))
    (h2 : ExtP N (unifOn Set.univ r) (by omega) ∨ CoCP N (unifOn Set.univ r) (by omega) ∨
      DualMultilinearity N (unifOn Set.univ r) (by omega)) :
    RRP N (unifOn Set.univ r) ∧ CycP N (unifOn Set.univ r) ∧
      ExtP N (unifOn Set.univ r) (by omega) ∧ CoCP N (unifOn Set.univ r) (by omega) ∧
      DualMultilinearity N (unifOn Set.univ r) (by omega) := by
  have _ : N.Finite := ⟨hNE ▸ Set.finite_univ⟩
  let M := unifOn (Set.univ : Set V) r
  have hME : M.E = Set.univ := unifOn_ground Set.univ r
  have hExt : ExtP N M (by omega) := by
    rcases h2 with hExt | hCoC | hDM
    · exact hExt
    · exact hCoC.extP hME hNE
    · exact (hDM.coCP hNE).extP hME hNE
  have hRRP : RRP N M := by
    rcases h1 with hRRP | hCyc
    · exact hRRP
    · have hZero : ZeroExtP N M (by omega) := hExt.zeroExtP hME hNE
      obtain ⟨S, hScan, hSspan⟩ := cycP_three_spanning hNE hr hCyc Set.univ
      have hSind : N.Indep S :=
        (hScan.zeroExtReachable (by omega) Set.finite_univ).indep hZero N.empty_indep
      rw [symOn_univ, ← hNE, restrict_ground_eq_self] at hSspan
      have hSbase : N.IsBase S := hSspan.isBase_of_indep hSind
      have hMrk : M.rk Set.univ = M.rank := by rw [← hME, rk_ground]
      change N.rank = binomDiff (Nat.card V) 3 M.rank
      rw [← hSbase.ncard_eq_rank, hScan.ncard_eq Set.finite_univ, Set.ncard_univ, hMrk]
  obtain ⟨hDM, hCyc, _, _⟩ := thm_dual_k (by omega : 2 ≤ 3) hME hNE hRRP hExt
  exact ⟨hRRP, hCyc, hExt, hDM.coCP hNE, hDM⟩

/-- Dual of Theorem `thm:mason_k_3`(a): for a uniform matroid `M`
on `V` of rank at least `1`, `CycP` and `DualMultilinearity` for `N` on `Sym_3(V)` imply
`RRP`. -/
theorem thm_dual_mason_k_3 [Finite V] {N : Matroid (Sym V 3)} (hNE : N.E = Set.univ)
    {r : ℕ} (hr : 1 ≤ r) (hCyc : CycP N (unifOn Set.univ r))
    (hDM : DualMultilinearity N (unifOn Set.univ r) (by omega)) :
    RRP N (unifOn Set.univ r) :=
  (thm_abstract_rigidity_k_3 hNE hr (Or.inr hCyc) (Or.inr (Or.inr hDM))).1

end UniformKThree

section PrimalPositive

variable {V : Type*}

private lemma matroid_dual_dual_ground {α : Type*} {M : Matroid α} (hME : M.E = Set.univ) :
    M✶.E = Set.univ :=
  dual_ground.trans hME

/-- Complete characterization of second symmetric powers. -/
theorem thm_2 [Finite V] {N : Matroid (Sym V 2)} {M : Matroid V}
    (hME : M.E = Set.univ) (hNE : N.E = Set.univ) :
    List.TFAE
      [ IsSymPower N M (by omega),
        SPRankProp N M ∧ Multilinearity N M (by omega),
        SPRankProp N M ∧ CircuitMultilinearity N M (by omega),
        SPRankProp N M ∧ StrongOrderMultilinearity N M (by omega),
        FlatProp N M (by omega) ∧ StrongOrderMultilinearity N M (by omega) ] := by
  have hk2 : 1 ≤ 2 := by omega
  have hdual := thm_dual_2 (M := M✶) (N := N✶)
    (matroid_dual_dual_ground hME) (matroid_dual_dual_ground hNE)
  rw [dual_dual, dual_dual] at hdual
  have hrp : SPRankProp N M ↔ RRP N✶ M✶ := by
    have h := rrp_iff_dual_spRankProp (N := N✶) (M := M✶)
      (matroid_dual_dual_ground hME) (matroid_dual_dual_ground hNE)
    rw [dual_dual, dual_dual] at h
    exact h.symm
  have hdm : Multilinearity N M hk2 ↔ DualMultilinearity N✶ M✶ hk2 := by
    have h := dualMultilinearity_iff_dual (N := N✶) (M := M✶) (matroid_dual_dual_ground hNE) hk2
    rw [dual_dual, dual_dual] at h
    exact h.symm
  have hcoc : CircuitMultilinearity N M hk2 ↔ CoCP N✶ M✶ hk2 := by
    have h := coCP_iff_dual_circuitMultilinearity (N := N✶) (M := M✶) hk2
    rw [dual_dual, dual_dual] at h
    exact h.symm
  have hext : StrongOrderMultilinearity N M hk2 ↔ ExtP N✶ M✶ hk2 := by
    have h := extP_iff_dual_strongOrderMultilinearity (N := N✶) (M := M✶)
      (matroid_dual_dual_ground hME) (matroid_dual_dual_ground hNE) hk2
    rw [dual_dual, dual_dual] at h
    exact h.symm
  have hfl : FlatProp N M hk2 ↔ CycP N✶ M✶ := by
    have h := cycP_iff_dual_flatProp (N := N✶) (M := M✶)
      (matroid_dual_dual_ground hME) (matroid_dual_dual_ground hNE) hk2
    rw [dual_dual, dual_dual] at h
    exact h.symm
  tfae_have 1 ↔ 2 := by
    have h01 := hdual.out 1 2
    rw [← hrp, ← hdm] at h01
    exact h01
  tfae_have 2 ↔ 3 := by
    have h12 := hdual.out 2 3
    rw [← hrp, ← hdm, ← hcoc] at h12
    exact h12
  tfae_have 3 ↔ 4 := by
    have h23 := hdual.out 3 4
    rw [← hrp, ← hcoc, ← hext] at h23
    exact h23
  tfae_have 4 ↔ 5 := by
    have h34 := hdual.out 4 5
    rw [← hrp, ← hfl, ← hext] at h34
    exact h34
  tfae_finish

/-- Equivalence of Lovász-type weak properties for `k = 2` (`\label{thm:2_weak}`(a)). -/
theorem thm_2_weak_part_a [Finite V] {N : Matroid (Sym V 2)} {M : Matroid V}
    (hME : M.E = Set.univ) (hNE : N.E = Set.univ) :
    List.TFAE
      [ SPRankProp N M ∧ FlatProp N M (by omega),
        FlatProp N M (by omega) ∧ WeakOrderMultilinearity N M (by omega),
        StrongSPRankProp N M (by omega) ∧ WeakOrderMultilinearity N M (by omega),
        SPRankProp N M ∧ ClosureProp N M (by omega) ∧ WeakOrderMultilinearity N M (by omega) ] := by
  have hk2 : 1 ≤ 2 := by omega
  have hME' := matroid_dual_dual_ground hME
  have hNE' := matroid_dual_dual_ground hNE
  have hdual := thm_dual_2_weak hME' hNE'
  have hrp : SPRankProp N M ↔ RRP N✶ M✶ := by
    have h := rrp_iff_dual_spRankProp hME' hNE'
    rw [dual_dual, dual_dual] at h
    exact h.symm
  have hfl : FlatProp N M hk2 ↔ CycP N✶ M✶ := by
    have h := cycP_iff_dual_flatProp hME' hNE' hk2
    rw [dual_dual, dual_dual] at h
    exact h.symm
  have hsr : StrongSPRankProp N M hk2 ↔ StrongRRP N✶ M✶ := by
    have h := strongRRP_iff_dual_strongSPRankProp hME' hNE' hk2
    rw [dual_dual, dual_dual] at h
    exact h.symm
  have hcl : ClosureProp N M hk2 ↔ ConingP N✶ M✶ hk2 := by
    have h := coningP_iff_dual_closureProp hME' hNE' hk2
    rw [dual_dual, dual_dual] at h
    exact h.symm
  have hwom : WeakOrderMultilinearity N M hk2 ↔ ZeroExtP N✶ M✶ hk2 ∧ WConingP N✶ M✶ hk2 := by
    have h := zeroExtP_and_wConingP_iff_dual_weakOrderMultilinearity hME' hNE' hk2
    rw [dual_dual, dual_dual] at h
    exact h.symm
  tfae_have 1 → 2 := fun ⟨h1, h2⟩ ↦ by
    have hRRPCyc : RRP N✶ M✶ ∧ CycP N✶ M✶ := ⟨hrp.mp h1, hfl.mp h2⟩
    have h14 := hdual.out 1 4
    have h4 := h14.mp hRRPCyc
    exact ⟨h2, hwom.mpr ⟨h4.2.2, coningP_wConingP hk2 hME' hNE' h4.2.1⟩⟩
  tfae_have 2 → 3 := fun ⟨h1, h2⟩ ↦ by
    have ⟨hZero, hWCon⟩ := hwom.mp h2
    have h23 := hdual.out 2 3
    have hSRRP := (h23.mp ⟨hfl.mp h1, hZero⟩).1
    exact ⟨hsr.mpr hSRRP, hwom.mpr ⟨hZero, hWCon⟩⟩
  tfae_have 3 → 4 := fun ⟨h1, h2⟩ ↦ by
    have ⟨hZero, hWCon⟩ := hwom.mp h2
    have h34 := hdual.out 3 4
    have h4 := h34.mp ⟨hsr.mp h1, hZero⟩
    exact ⟨hrp.mpr h4.1, hcl.mpr h4.2.1, hwom.mpr ⟨h4.2.2, hWCon⟩⟩
  tfae_have 4 → 1 := fun ⟨h1, h2, h3⟩ ↦ by
    have ⟨hZero, _⟩ := hwom.mp h3
    have h41 := hdual.out 4 1
    have hcyc := (h41.mp ⟨hrp.mp h1, hcl.mp h2, hZero⟩).2
    exact ⟨h1, hfl.mpr hcyc⟩
  tfae_finish

/-- For general `2 ≤ k`, `SPRankProp` and `StrongOrderMultilinearity` imply `Multilinearity`,
`FlatProp`, `StrongSPRankProp`, and `ClosureProp` (`\label{thm:k}`(a)). -/
theorem thm_k_part_a [Finite V] {k : ℕ} (hk : 2 ≤ k) {N : Matroid (Sym V k)} {M : Matroid V}
    (hME : M.E = Set.univ) (hNE : N.E = Set.univ)
    (hSP : SPRankProp N M) (hSOM : StrongOrderMultilinearity N M (by omega)) :
    Multilinearity N M (by omega) ∧ FlatProp N M (by omega) ∧
      StrongSPRankProp N M (by omega) ∧ ClosureProp N M (by omega) := by
  have hk1 : 1 ≤ k := by omega
  have hME' := matroid_dual_dual_ground hME
  have hNE' := matroid_dual_dual_ground hNE
  have hRRP : RRP N✶ M✶ := by
    have h := rrp_iff_dual_spRankProp hME' hNE'
    rw [dual_dual, dual_dual] at h
    exact h.mpr hSP
  have hExt : ExtP N✶ M✶ hk1 := by
    have h := extP_iff_dual_strongOrderMultilinearity hME' hNE' hk1
    rw [dual_dual, dual_dual] at h
    exact h.mpr hSOM
  obtain ⟨hDM, hCyc, hSRRP, hCon⟩ := thm_dual_k hk hME' hNE' hRRP hExt
  have hMult : Multilinearity N M hk1 := by
    have h := dualMultilinearity_iff_dual (N := N✶) (M := M✶) hNE' hk1
    rw [dual_dual, dual_dual] at h
    exact h.mp hDM
  have hFlat : FlatProp N M hk1 := by
    have h := cycP_iff_dual_flatProp hME' hNE' hk1
    rw [dual_dual, dual_dual] at h
    exact h.mp hCyc
  have hStrongSP : StrongSPRankProp N M hk1 := by
    have h := strongRRP_iff_dual_strongSPRankProp hME' hNE' hk1
    rw [dual_dual, dual_dual] at h
    exact h.mp hSRRP
  have hCl : ClosureProp N M hk1 := by
    have h := coningP_iff_dual_closureProp hME' hNE' hk1
    rw [dual_dual, dual_dual] at h
    exact h.mp hCon
  exact ⟨hMult, hFlat, hStrongSP, hCl⟩

/-- Equivalence of weak-order properties for general `2 ≤ k`, plus
implication of the `FlatProp`. -/
theorem thm_k_weak [Finite V] {k : ℕ} (hk : 2 ≤ k) {N : Matroid (Sym V k)} {M : Matroid V}
    (hME : M.E = Set.univ) (hNE : N.E = Set.univ) :
    List.TFAE
      [ StrongSPRankProp N M (by omega) ∧ WeakOrderMultilinearity N M (by omega),
        SPRankProp N M ∧ ClosureProp N M (by omega) ∧ WeakOrderMultilinearity N M (by omega) ] ∧
    (StrongSPRankProp N M (by omega) ∧ WeakOrderMultilinearity N M (by omega) →
      FlatProp N M (by omega)) := by
  have hk1 : 1 ≤ k := by omega
  have hME' := matroid_dual_dual_ground hME
  have hNE' := matroid_dual_dual_ground hNE
  have hdual := thm_dual_k_weak hk hME' hNE'
  have hrp : SPRankProp N M ↔ RRP N✶ M✶ := by
    have h := rrp_iff_dual_spRankProp hME' hNE'
    rw [dual_dual, dual_dual] at h
    exact h.symm
  have hsr : StrongSPRankProp N M hk1 ↔ StrongRRP N✶ M✶ := by
    have h := strongRRP_iff_dual_strongSPRankProp hME' hNE' hk1
    rw [dual_dual, dual_dual] at h
    exact h.symm
  have hcl : ClosureProp N M hk1 ↔ ConingP N✶ M✶ hk1 := by
    have h := coningP_iff_dual_closureProp hME' hNE' hk1
    rw [dual_dual, dual_dual] at h
    exact h.symm
  have hfl : FlatProp N M hk1 ↔ CycP N✶ M✶ := by
    have h := cycP_iff_dual_flatProp hME' hNE' hk1
    rw [dual_dual, dual_dual] at h
    exact h.symm
  have hwom : WeakOrderMultilinearity N M hk1 ↔ ZeroExtP N✶ M✶ hk1 ∧ WConingP N✶ M✶ hk1 := by
    have h := zeroExtP_and_wConingP_iff_dual_weakOrderMultilinearity hME' hNE' hk1
    rw [dual_dual, dual_dual] at h
    exact h.symm
  have htfae : List.TFAE
      [ StrongSPRankProp N M hk1 ∧ WeakOrderMultilinearity N M hk1,
        SPRankProp N M ∧ ClosureProp N M hk1 ∧ WeakOrderMultilinearity N M hk1 ] := by
    tfae_have 1 → 2 := fun ⟨h1, h2⟩ ↦ by
      have ⟨hZero, hWCon⟩ := hwom.mp h2
      have h12 := hdual.1.out 1 2
      have hd := h12.mp ⟨hsr.mp h1, hZero⟩
      exact ⟨hrp.mpr hd.1, hcl.mpr hd.2.1, hwom.mpr ⟨hd.2.2, hWCon⟩⟩
    tfae_have 2 → 1 := fun ⟨h1, h2, h3⟩ ↦ by
      have ⟨hZero, hWCon⟩ := hwom.mp h3
      have h21 := hdual.1.out 2 1
      have hd := h21.mp ⟨hrp.mp h1, hcl.mp h2, hZero⟩
      exact ⟨hsr.mpr hd.1, hwom.mpr ⟨hd.2, hWCon⟩⟩
    tfae_finish
  refine ⟨htfae, fun ⟨h1, h2⟩ ↦ ?_⟩
  have ⟨hZero, _⟩ := hwom.mp h2
  exact hfl.mpr (hdual.2 ⟨hsr.mp h1, hZero⟩)

/-- Mason's rank conjecture holds for `k = 3` and any uniform matroid distinct from the free
matroid (`\label{thm:mason_k_3}`(a)). -/
theorem thm_mason_k_3_part_a [Finite V] {M : Matroid V}
    (hUnif : ∃ r, M = unifOn Set.univ r) (hNeFree : M ≠ freeOn Set.univ)
    {N : Matroid (Sym V 3)} (hNE : N.E = Set.univ)
    (hFlat : FlatProp N M (by omega)) (hMult : Multilinearity N M (by omega)) :
    SPRankProp N M := by
  obtain ⟨r, rfl⟩ := hUnif
  have hr_lt : r < Nat.card V := by
    by_contra hge
    apply hNeFree
    apply unifOn_eq_freeOn
    rw [← Set.finite_univ.cast_ncard_eq, Set.ncard_univ]
    exact Nat.cast_le.mpr (by omega)
  have hMdual : (unifOn (Set.univ : Set V) r)✶ = unifOn Set.univ (Nat.card V - r) := by
    simpa [Set.ncard_univ] using unifOn_dual_eq (E := (Set.univ : Set V)) Set.finite_univ
      (by rw [Set.ncard_univ]; exact hr_lt.le)
  have hk3 : 1 ≤ 3 := by omega
  have hME' : (unifOn (Set.univ : Set V) r)✶.E = Set.univ := dual_ground.trans (unifOn_ground _ _)
  have hNE' : N✶.E = Set.univ := dual_ground.trans hNE
  have hCyc : CycP N✶ (unifOn Set.univ (Nat.card V - r)) := by
    rw [← hMdual]
    have h := cycP_iff_dual_flatProp hME' hNE' hk3
    rw [dual_dual, dual_dual] at h
    exact h.mpr hFlat
  have hDM : DualMultilinearity N✶ (unifOn Set.univ (Nat.card V - r)) hk3 := by
    rw [← hMdual]
    have h := dualMultilinearity_iff_dual (N := N✶) (M := (unifOn (Set.univ : Set V) r)✶) hNE' hk3
    rw [dual_dual, dual_dual] at h
    exact h.mpr hMult
  have hRRP := thm_dual_mason_k_3 hNE' (by omega : 1 ≤ Nat.card V - r) hCyc hDM
  rw [← hMdual] at hRRP
  have h := rrp_iff_dual_spRankProp hME' hNE'
  rw [dual_dual, dual_dual] at h
  exact h.mp hRRP

end PrimalPositive

end Papers.arxiv_2607_06228
