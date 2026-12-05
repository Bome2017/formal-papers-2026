module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Xiaxia Guan, Xian'an Jin,
"Connectivity for slice-projections of connected polymatroids", arXiv:2606.22819,
https://arxiv.org/abs/2606.22819v1.
Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import PaperLib.Combinatorics.Polymatroid.Hypergraphical
public import Papers.arxiv_2606_22819.MainTheorems

/-!
# Matroid Duality Reduction and Hypergraphical Slice-Projections (arXiv:2606.22819)

Formalization of Section 3 (`Discussions`, lines 402–443) of Xiaxia Guan and Xian'an Jin,
*"Connectivity for slice-projections of connected polymatroids"* (`arXiv:2606.22819`, compiled
source strictly before `\end{document}`): reduction of polymatroid deletion/contraction
connectivity duality to finite matroids and non-preservation of hypergraphicality under
intermediate slice-projections.

## Main declarations

- `Papers.arxiv_2606_22819.matroid_contract_connected_iff_dual_delete`,
  `Papers.arxiv_2606_22819.matroid_delete_connected_iff_dual_contract`,
  `Papers.arxiv_2606_22819.matroid_dual_minor_connected_equiv`: for any finite matroid `M` and
  `e ∈ M.E`, `M ／ {e}` and `M✶ ＼ {e}` are equally connected, and `M ＼ {e}` and `M✶ ／ {e}`
  are equally connected, proved via the three-case polymatroid reduction (loopless, loop outside
  `e`, and unique loop at `e`).
- `Papers.arxiv_2606_22819.exists_matroid_two_elem_loop_minors_connected`,
  `Papers.arxiv_2606_22819.exists_matroid_dual_minor_connected_witnesses`: concrete witnesses on
  `Fin 2` and `Fin 3` covering all three proof cases and the `|E| = 2` boundary case.
- `Papers.arxiv_2606_22819.IsHypergraphical.sliceProj_sliceAlpha`,
  `Papers.arxiv_2606_22819.IsHypergraphical.sliceProj_sliceBeta`: endpoint hypergraphicality
  preservation for bottom and top slice-projections.
- `Papers.arxiv_2606_22819.guanJinHypergraph`, `Papers.arxiv_2606_22819.guanJinPolymatroid`,
  `Papers.arxiv_2606_22819.guanJinPolymatroid_isHypergraphical`,
  `Papers.arxiv_2606_22819.guanJinPolymatroid_connected`,
  `Papers.arxiv_2606_22819.guanJinPolymatroid_sliceAlpha`,
  `Papers.arxiv_2606_22819.guanJinPolymatroid_sliceBeta`,
  `Papers.arxiv_2606_22819.guanJinPolymatroid_one_mem_sliceRange`,
  `Papers.arxiv_2606_22819.guanJinPolymatroid_sliceProj_one_rk_values`,
  `Papers.arxiv_2606_22819.guanJinPolymatroid_sliceProj_one_not_isHypergraphical`,
  `Papers.arxiv_2606_22819.exists_hypergraphical_intermediate_sliceProj_not_isHypergraphical`: the
  `6`-vertex, `4`-hyperedge connected hypergraphical polymatroid whose intermediate
  slice-projection at `j = 1` is not hypergraphical.

## Source correspondence

In `Connectivity_for_slice-projections_of_connected_polymatroids.tex`
(in `arXiv:2606.22819`):
- Theorem 3.1 (`\label{dual-equal1}`, lines 404–440):
  `Papers.arxiv_2606_22819.matroid_contract_connected_iff_dual_delete`,
  `Papers.arxiv_2606_22819.matroid_delete_connected_iff_dual_contract`,
  `Papers.arxiv_2606_22819.matroid_dual_minor_connected_equiv`,
  `Papers.arxiv_2606_22819.exists_matroid_two_elem_loop_minors_connected`,
  `Papers.arxiv_2606_22819.exists_matroid_dual_minor_connected_witnesses`.
- Section 3 hypergraphical discussion (lines 442–443):
  `Papers.arxiv_2606_22819.IsHypergraphical.sliceProj_sliceAlpha`,
  `Papers.arxiv_2606_22819.IsHypergraphical.sliceProj_sliceBeta`,
  `Papers.arxiv_2606_22819.guanJinHypergraph`, `Papers.arxiv_2606_22819.guanJinPolymatroid`,
  `Papers.arxiv_2606_22819.guanJinPolymatroid_isHypergraphical`,
  `Papers.arxiv_2606_22819.guanJinPolymatroid_connected`,
  `Papers.arxiv_2606_22819.guanJinPolymatroid_sliceAlpha`,
  `Papers.arxiv_2606_22819.guanJinPolymatroid_sliceBeta`,
  `Papers.arxiv_2606_22819.guanJinPolymatroid_one_mem_sliceRange`,
  `Papers.arxiv_2606_22819.guanJinPolymatroid_sliceProj_one_rk_values`,
  `Papers.arxiv_2606_22819.guanJinPolymatroid_sliceProj_one_not_isHypergraphical`,
  `Papers.arxiv_2606_22819.exists_hypergraphical_intermediate_sliceProj_not_isHypergraphical`.
-/

@[expose] public section

open Set
open scoped Finset Matroid

namespace Papers.arxiv_2606_22819

open _root_.Polymatroid

/-! ### 1. Matroid Duality Reduction -/

section MatroidReduction

variable {α : Type*}

private lemma minors_not_connected_of_loop_outside {M : Matroid α} {e e' : α}
    (hcard : 2 ≤ (M.E \ {e}).ncard) (he' : e' ∈ M.E \ {e}) (hloop : M.IsLoop e') :
    ¬ (M ／ {e}).Connected ∧ ¬ (M✶ ＼ {e}).Connected ∧
      ¬ (M ＼ {e}).Connected ∧ ¬ (M✶ ／ {e}).Connected := by
  have he'ne : e' ∉ ({e} : Set α) := he'.2
  have hloop_del : (M ＼ {e}).IsLoop e' := Matroid.delete_isLoop_iff.mpr ⟨hloop, he'ne⟩
  have hloop_con : (M ／ {e}).IsLoop e' :=
    Matroid.contract_isLoop_iff_mem_closure.mpr ⟨hloop.mem_closure {e}, he'ne⟩
  have hcoloop_d_del : (M✶ ＼ {e}).IsColoop e' := by
    rw [← Matroid.dual_contract]
    exact hloop_con.dual_isColoop
  have hcoloop_d_con : (M✶ ／ {e}).IsColoop e' := by
    rw [← Matroid.dual_delete]
    exact hloop_del.dual_isColoop
  have hnot_loop : ∀ {K : Matroid α}, K.E = M.E \ {e} → K.IsLoop e' → ¬ K.Connected :=
    fun {K} hKE hL hK ↦ by
      have hEq := @Matroid.IsLoop.eq_singleton_of_connected _ K e' hK hL
      have hnc := congr_arg Set.ncard (hKE.symm.trans hEq)
      rw [Set.ncard_singleton] at hnc
      omega
  have hnot_coloop : ∀ {K : Matroid α}, K.E = M.E \ {e} → K.IsColoop e' → ¬ K.Connected :=
    fun {K} hKE hC hK ↦ by
      have hEq := @Matroid.IsColoop.eq_singleton_of_connected _ K e' hK hC
      have hnc := congr_arg Set.ncard (hKE.symm.trans hEq)
      rw [Set.ncard_singleton] at hnc
      omega
  exact ⟨hnot_loop (Matroid.contract_ground M {e}) hloop_con,
    hnot_coloop (by rw [Matroid.delete_ground, Matroid.dual_ground]) hcoloop_d_del,
    hnot_loop (Matroid.delete_ground M {e}) hloop_del,
    hnot_coloop (by rw [Matroid.contract_ground, Matroid.dual_ground]) hcoloop_d_con⟩

private lemma matroid_dual_minor_connected_equiv_of_loop_outside (M : Matroid α) [M.Finite]
    {e e' : α} (he' : e' ∈ M.E \ {e}) (hloop : M.IsLoop e') :
    ((M ／ {e}).Connected ↔ (M✶ ＼ {e}).Connected) ∧
      ((M ＼ {e}).Connected ↔ (M✶ ／ {e}).Connected) := by
  by_cases hcard : (M.E \ {e}).ncard ≤ 1
  · have hss : (M.E \ {e}).Subsingleton := fun _ hx _ hy ↦
      (Set.ncard_le_one_iff M.ground_finite.sdiff).mp hcard hx hy
    have hc1 : (M ／ {e}).Connected :=
      Matroid.connected_of_subsingleton_ground (by rw [Matroid.contract_ground]; exact hss)
    have hc2 : (M✶ ＼ {e}).Connected :=
      Matroid.connected_of_subsingleton_ground
        (by rw [Matroid.delete_ground, Matroid.dual_ground]; exact hss)
    have hc3 : (M ＼ {e}).Connected :=
      Matroid.connected_of_subsingleton_ground (by rw [Matroid.delete_ground]; exact hss)
    have hc4 : (M✶ ／ {e}).Connected :=
      Matroid.connected_of_subsingleton_ground
        (by rw [Matroid.contract_ground, Matroid.dual_ground]; exact hss)
    exact ⟨iff_of_true hc1 hc2, iff_of_true hc3 hc4⟩
  · obtain ⟨h1, h2, h3, h4⟩ :=
      minors_not_connected_of_loop_outside (by omega) he' hloop
    exact ⟨iff_of_false h1 h2, iff_of_false h3 h4⟩

/-- Connectedness duality for single-element minors of a finite matroid: for any `e ∈ M.E`,
`M ／ {e}` is connected if and only if `M✶ ＼ {e}` is connected, and `M ＼ {e}` is connected if
and only if `M✶ ／ {e}` is connected. -/
theorem matroid_dual_minor_connected_equiv (M : Matroid α) [M.Finite] {e : α} (he : e ∈ M.E) :
    ((M ／ {e}).Connected ↔ (M✶ ＼ {e}).Connected) ∧
      ((M ＼ {e}).Connected ↔ (M✶ ／ {e}).Connected) := by
  by_cases hloop_out : ∃ e' ∈ M.E \ {e}, M.IsLoop e'
  · obtain ⟨e', he', hloop⟩ := hloop_out
    exact matroid_dual_minor_connected_equiv_of_loop_outside M he' hloop
  · push Not at hloop_out
    by_cases he_loop : M.IsLoop e
    · constructor
      · rw [← ofMatroid_connected_iff (M ／ {e}), ← ofMatroid_contract,
          contract_connected_iff_dual_delete (ofMatroid M) (by simpa using he),
          dual_ofMatroid_delete_of_unique_loop M he_loop hloop_out, ofMatroid_connected_iff]
      · rw [← ofMatroid_connected_iff (M ＼ {e}), ← ofMatroid_delete,
          delete_connected_iff_dual_contract (ofMatroid M) (by simpa using he),
          dual_ofMatroid_contract_of_unique_loop M he_loop hloop_out, ofMatroid_connected_iff]
    · have hLoopless : M.Loopless := Matroid.loopless_iff_forall_not_isLoop.mpr fun x hx ↦ by
        by_cases hxe : x = e
        · exact hxe ▸ he_loop
        · exact hloop_out x ⟨hx, hxe⟩
      have hdual : (ofMatroid M).dual = ofMatroid M✶ := @dual_ofMatroid_of_loopless _ M _ hLoopless
      constructor
      · rw [← ofMatroid_connected_iff (M ／ {e}), ← ofMatroid_contract,
          contract_connected_iff_dual_delete (ofMatroid M) (by simpa using he),
          hdual, ofMatroid_delete, ofMatroid_connected_iff]
      · rw [← ofMatroid_connected_iff (M ＼ {e}), ← ofMatroid_delete,
          delete_connected_iff_dual_contract (ofMatroid M) (by simpa using he),
          hdual, ofMatroid_contract, ofMatroid_connected_iff]

/-- For any finite matroid `M` and `e ∈ M.E`, `M ／ {e}` and `M✶ ＼ {e}` are equally
connected. -/
theorem matroid_contract_connected_iff_dual_delete (M : Matroid α) [M.Finite] {e : α}
    (he : e ∈ M.E) : (M ／ {e}).Connected ↔ (M✶ ＼ {e}).Connected :=
  (matroid_dual_minor_connected_equiv M he).1

/-- For any finite matroid `M` and `e ∈ M.E`, `M ＼ {e}` and `M✶ ／ {e}` are equally
connected. -/
theorem matroid_delete_connected_iff_dual_contract (M : Matroid α) [M.Finite] {e : α}
    (he : e ∈ M.E) : (M ＼ {e}).Connected ↔ (M✶ ／ {e}).Connected :=
  (matroid_dual_minor_connected_equiv M he).2

private lemma disjointSum_loopyOn_isLoop {M : Matroid α} {e : α}
    (hdisj : Disjoint M.E (Matroid.loopyOn {e}).E) :
    (M.disjointSum (Matroid.loopyOn {e}) hdisj).IsLoop e := by
  have heE : e ∈ (M.disjointSum (Matroid.loopyOn {e}) hdisj).E := by
    rw [Matroid.disjointSum_ground_eq, Matroid.loopyOn_ground]
    exact Or.inr rfl
  rw [← Matroid.singleton_not_indep heE, Matroid.disjointSum_indep_iff,
    Matroid.loopyOn_ground]
  rintro ⟨_, h0, _⟩
  rw [Set.inter_self, Matroid.loopyOn_indep_iff] at h0
  exact Set.singleton_ne_empty e h0

private lemma disjointSum_loopyOn_not_isLoop {M : Matroid α} {e x : α}
    (hdisj : Disjoint M.E (Matroid.loopyOn {e}).E) (hx : M.Indep {x}) :
    ¬ (M.disjointSum (Matroid.loopyOn {e}) hdisj).IsLoop x := by
  have hxE : x ∈ M.E := hx.subset_ground rfl
  have hxNE : x ∈ (M.disjointSum (Matroid.loopyOn {e}) hdisj).E := by
    rw [Matroid.disjointSum_ground_eq]
    exact Or.inl hxE
  rw [← Matroid.singleton_not_indep hxNE]
  push Not
  rw [Matroid.disjointSum_indep_iff, Matroid.loopyOn_ground]
  have hxe : ({x} : Set α) ∩ {e} = ∅ := by
    rw [Set.inter_singleton_eq_empty]
    have hd := hdisj
    rw [Matroid.loopyOn_ground] at hd
    exact fun h ↦ Set.disjoint_singleton_right.mp hd (h ▸ hxE)
  refine ⟨hx.subset Set.inter_subset_left, ?_, Set.singleton_subset_iff.mpr (Or.inl hxE)⟩
  rw [hxe, Matroid.loopyOn_indep_iff]

private lemma disjointSum_loopyOn_delete_eq (M : Matroid α) {e : α}
    (hdisj : Disjoint M.E (Matroid.loopyOn {e}).E) :
    (M.disjointSum (Matroid.loopyOn {e}) hdisj) ＼ {e} = M := by
  have hE : (M.disjointSum (Matroid.loopyOn {e}) hdisj).E \ {e} = M.E := by
    rw [Matroid.disjointSum_ground_eq, Matroid.loopyOn_ground, Set.union_sdiff_right]
    rw [Matroid.loopyOn_ground] at hdisj
    exact hdisj.sdiff_eq_left
  rw [Matroid.delete_eq_restrict, hE, Matroid.disjointSum_restrict_left]

private lemma dual_ofMatroid_ne_of_unique_loop {M : Matroid α} [M.Finite] {e : α}
    (he : M.IsLoop e) (hne : ∀ e' ∈ M.E \ {e}, ¬ M.IsLoop e') :
    (ofMatroid M).dual ≠ ofMatroid M✶ := by
  intro heq
  have h1 := dual_ofMatroid_rk_of_unique_loop M he hne
    (Set.singleton_subset_iff.mpr he.mem_ground)
  have heSing : e ∈ ({e} : Set α) := Set.mem_singleton e
  simp only [heSing, ↓reduceIte] at h1
  have hrke : M✶.rk {e} = 1 := by
    rw [Matroid.rk_def, he.dual_isColoop.isNonloop.eRk_eq]
    rfl
  have hrk := congr_arg (fun P : Polymatroid α ↦ P.rk {e}) heq
  rw [ofMatroid_rk, h1, hrke] at hrk
  omega

/-- Witness for the `|E| = 2` boundary case in the loop-outside-`e` reduction: on `Fin 2`, there
exists a matroid `M` with `M.E.ncard = 2`, `0 ∈ M.E`, and a loop `1 ∈ M.E \ {0}` for which all
four matroid minors `M ／ {0}`, `M✶ ＼ {0}`, `M ＼ {0}`, and `M✶ ／ {0}` (as well as the
corresponding four polymatroid minors of `ofMatroid M`) are connected. -/
theorem exists_matroid_two_elem_loop_minors_connected :
    ∃ M : Matroid (Fin 2),
      M.E = Set.univ ∧ M.E.ncard = 2 ∧ (0 : Fin 2) ∈ M.E ∧ (1 : Fin 2) ∈ M.E \ {0} ∧
        M.IsLoop 1 ∧ (M ／ {0}).Connected ∧ (M✶ ＼ {0}).Connected ∧
        (M ＼ {0}).Connected ∧ (M✶ ／ {0}).Connected ∧
        ((ofMatroid M).contract {0}).Connected ∧ ((ofMatroid M).dual.delete {0}).Connected ∧
        ((ofMatroid M).delete {0}).Connected ∧ ((ofMatroid M).dual.contract {0}).Connected := by
  have hdisj : Disjoint (Matroid.freeOn ({0} : Set (Fin 2))).E
      (Matroid.loopyOn ({1} : Set (Fin 2))).E := by
    rw [Matroid.freeOn_ground, Matroid.loopyOn_ground, Set.disjoint_singleton]
    decide
  let M : Matroid (Fin 2) := (Matroid.freeOn {0}).disjointSum (Matroid.loopyOn {1}) hdisj
  have hE : M.E = Set.univ := by
    rw [Matroid.disjointSum_ground_eq, Matroid.freeOn_ground, Matroid.loopyOn_ground]
    ext x
    fin_cases x <;> simp
  have hcard : M.E.ncard = 2 := by rw [hE, Set.ncard_univ, Nat.card_fin]
  have h0E : (0 : Fin 2) ∈ M.E := hE ▸ Set.mem_univ 0
  have h1mem : (1 : Fin 2) ∈ M.E \ {0} := ⟨hE ▸ Set.mem_univ 1, by decide⟩
  have h1loop : M.IsLoop 1 := disjointSum_loopyOn_isLoop hdisj
  have hss : (M.E \ {0}).Subsingleton := by
    rw [hE]
    intro x hx y hy
    fin_cases x <;> fin_cases y <;> simp_all
  have hc1 : (M ／ {0}).Connected :=
    Matroid.connected_of_subsingleton_ground (by rw [Matroid.contract_ground]; exact hss)
  have hc2 : (M✶ ＼ {0}).Connected :=
    Matroid.connected_of_subsingleton_ground
      (by rw [Matroid.delete_ground, Matroid.dual_ground]; exact hss)
  have hc3 : (M ＼ {0}).Connected :=
    Matroid.connected_of_subsingleton_ground (by rw [Matroid.delete_ground]; exact hss)
  have hc4 : (M✶ ／ {0}).Connected :=
    Matroid.connected_of_subsingleton_ground
      (by rw [Matroid.contract_ground, Matroid.dual_ground]; exact hss)
  have hPcard : (M.E \ {0}).ncard ≤ 1 :=
    (Set.ncard_le_one_iff M.ground_finite.sdiff).mpr fun {_ _} hx hy ↦ hss hx hy
  refine ⟨M, hE, hcard, h0E, h1mem, h1loop, hc1, hc2, hc3, hc4, ?_, ?_, ?_, ?_⟩
  · exact connected_of_ncard_le_one (by simpa [contract_ground] using hPcard)
  · exact connected_of_ncard_le_one (by simpa [delete_ground, dual_ground] using hPcard)
  · exact connected_of_ncard_le_one (by simpa [delete_ground] using hPcard)
  · exact connected_of_ncard_le_one (by simpa [contract_ground, dual_ground] using hPcard)

/-- Intended-domain witnesses for the three cases of matroid minor connectivity duality:
1. Loopless case (`Matroid.unif 2 3` on `Fin 3`, `e = 0`): `M ／ {0}` and `M✶ ＼ {0}` are
   connected while `M ＼ {0}` and `M✶ ／ {0}` are disconnected.
2. Loop outside `e` on `Fin 3` (`e = 0`, loop at `2`): all four minors `M ／ {0}`, `M✶ ＼ {0}`,
   `M ＼ {0}`, and `M✶ ／ {0}` are disconnected.
3. Unique loop at `e` (`e = 0`) on `Fin 3` and `Fin 2`: `(ofMatroid M).dual ≠ ofMatroid M✶`,
   yet both `(M ／ {0}).Connected ↔ (M✶ ＼ {0}).Connected` and
   `(M ＼ {0}).Connected ↔ (M✶ ／ {0}).Connected` hold with all four minors connected. -/
theorem exists_matroid_dual_minor_connected_witnesses :
    ((Matroid.unif 2 3).Loopless ∧ (0 : Fin 3) ∈ (Matroid.unif 2 3).E ∧
        (Matroid.unif 2 3 ／ {0}).Connected ∧ ((Matroid.unif 2 3)✶ ＼ {0}).Connected ∧
        ¬ (Matroid.unif 2 3 ＼ {0}).Connected ∧ ¬ ((Matroid.unif 2 3)✶ ／ {0}).Connected) ∧
      (∃ M₂ : Matroid (Fin 3),
        M₂.E = Set.univ ∧ (0 : Fin 3) ∈ M₂.E ∧ (2 : Fin 3) ∈ M₂.E \ {0} ∧ M₂.IsLoop 2 ∧
          ¬ (M₂ ／ {0}).Connected ∧ ¬ (M₂✶ ＼ {0}).Connected ∧
          ¬ (M₂ ＼ {0}).Connected ∧ ¬ (M₂✶ ／ {0}).Connected) ∧
      (∃ M₃ : Matroid (Fin 3),
        M₃.E = Set.univ ∧ (0 : Fin 3) ∈ M₃.E ∧ M₃.IsLoop 0 ∧
          (∀ x ∈ M₃.E \ {0}, ¬ M₃.IsLoop x) ∧ (ofMatroid M₃).dual ≠ ofMatroid M₃✶ ∧
          (M₃ ／ {0}).Connected ∧ (M₃✶ ＼ {0}).Connected ∧
          (M₃ ＼ {0}).Connected ∧ (M₃✶ ／ {0}).Connected) ∧
      (∃ M₄ : Matroid (Fin 2),
        M₄.E = Set.univ ∧ (0 : Fin 2) ∈ M₄.E ∧ M₄.IsLoop 0 ∧
          (∀ x ∈ M₄.E \ {0}, ¬ M₄.IsLoop x) ∧ (ofMatroid M₄).dual ≠ ofMatroid M₄✶ ∧
          (M₄ ／ {0}).Connected ∧ (M₄✶ ＼ {0}).Connected ∧
          (M₄ ＼ {0}).Connected ∧ (M₄✶ ／ {0}).Connected) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hll : (Matroid.unif 2 3).Loopless :=
      Matroid.loopless_iff_forall_not_isLoop.mpr fun x _ ↦ by
        rw [← Matroid.singleton_not_indep (Set.mem_univ x)]
        push Not
        rw [Matroid.unif_indep_iff, Set.encard_singleton]
        decide
    have h0E : (0 : Fin 3) ∈ (Matroid.unif 2 3).E := Set.mem_univ 0
    obtain ⟨_, hnot_del, hcon, _, _, _⟩ := exists_tutte_matroid_witness
    have hdual_del : ((Matroid.unif 2 3)✶ ＼ {0}).Connected :=
      (matroid_contract_connected_iff_dual_delete (Matroid.unif 2 3) h0E).mp hcon
    have hdual_con : ¬ ((Matroid.unif 2 3)✶ ／ {0}).Connected := fun hc ↦
      hnot_del ((matroid_delete_connected_iff_dual_contract (Matroid.unif 2 3) h0E).mpr hc)
    exact ⟨hll, h0E, hcon, hdual_del, hnot_del, hdual_con⟩
  · have hdisj : Disjoint (Matroid.freeOn ({0, 1} : Set (Fin 3))).E
        (Matroid.loopyOn ({2} : Set (Fin 3))).E := by
      rw [Matroid.freeOn_ground, Matroid.loopyOn_ground]
      rw [Set.disjoint_singleton_right]
      decide
    let M₂ : Matroid (Fin 3) := (Matroid.freeOn {0, 1}).disjointSum (Matroid.loopyOn {2}) hdisj
    have hE : M₂.E = Set.univ := by
      rw [Matroid.disjointSum_ground_eq, Matroid.freeOn_ground, Matroid.loopyOn_ground]
      ext x
      fin_cases x <;> simp
    have h0E : (0 : Fin 3) ∈ M₂.E := hE ▸ Set.mem_univ 0
    have h2mem : (2 : Fin 3) ∈ M₂.E \ {0} := ⟨hE ▸ Set.mem_univ 2, by decide⟩
    have h2loop : M₂.IsLoop 2 := disjointSum_loopyOn_isLoop hdisj
    have hcard : 2 ≤ (M₂.E \ {0}).ncard := by
      have hs : M₂.E \ {0} = {1, 2} := by
        rw [hE]
        ext x
        fin_cases x <;> simp
      rw [hs, Set.ncard_pair (by decide : (1 : Fin 3) ≠ 2)]
    obtain ⟨hc1, hc2, hc3, hc4⟩ := minors_not_connected_of_loop_outside hcard h2mem h2loop
    exact ⟨M₂, hE, h0E, h2mem, h2loop, hc1, hc2, hc3, hc4⟩
  · have hdisj : Disjoint (Matroid.unifOn ({1, 2} : Set (Fin 3)) 1).E
        (Matroid.loopyOn ({0} : Set (Fin 3))).E := by
      rw [Matroid.unifOn_ground, Matroid.loopyOn_ground, Set.disjoint_singleton_right]
      decide
    let M₃ : Matroid (Fin 3) :=
      (Matroid.unifOn {1, 2} 1).disjointSum (Matroid.loopyOn {0}) hdisj
    have hE : M₃.E = Set.univ := by
      rw [Matroid.disjointSum_ground_eq, Matroid.unifOn_ground, Matroid.loopyOn_ground]
      ext x
      fin_cases x <;> simp
    have h0E : (0 : Fin 3) ∈ M₃.E := hE ▸ Set.mem_univ 0
    have h0loop : M₃.IsLoop 0 := disjointSum_loopyOn_isLoop hdisj
    have hno_other : ∀ x ∈ M₃.E \ {0}, ¬ M₃.IsLoop x := fun x hx ↦ by
      have hx12 : x ∈ ({1, 2} : Set (Fin 3)) := by
        rw [hE] at hx
        fin_cases x <;> simp_all
      have hind : (Matroid.unifOn ({1, 2} : Set (Fin 3)) 1).Indep {x} := by
        rw [Matroid.unifOn_indep_iff, Set.encard_singleton]
        exact ⟨Set.singleton_subset_iff.mpr hx12, le_rfl⟩
      exact disjointSum_loopyOn_not_isLoop hdisj hind
    have hne_dual : (ofMatroid M₃).dual ≠ ofMatroid M₃✶ :=
      dual_ofMatroid_ne_of_unique_loop h0loop hno_other
    have hdel : M₃ ＼ {0} = Matroid.unifOn {1, 2} 1 :=
      disjointSum_loopyOn_delete_eq _ hdisj
    have hcon : M₃ ／ {0} = Matroid.unifOn {1, 2} 1 := by
      rw [← h0loop.isSeparator_singleton.delete_eq_contract, hdel]
    have hc_u : (Matroid.unifOn ({1, 2} : Set (Fin 3)) 1).Connected :=
      Matroid.unifOn_connected_of_pos le_rfl
        (by rw [Set.encard_pair (by decide : (1 : Fin 3) ≠ 2)]; rfl)
    have hc_con : (M₃ ／ {0}).Connected := hcon ▸ hc_u
    have hc_del : (M₃ ＼ {0}).Connected := hdel ▸ hc_u
    have hc_d_del : (M₃✶ ＼ {0}).Connected :=
      (matroid_contract_connected_iff_dual_delete M₃ h0E).mp hc_con
    have hc_d_con : (M₃✶ ／ {0}).Connected :=
      (matroid_delete_connected_iff_dual_contract M₃ h0E).mp hc_del
    exact ⟨M₃, hE, h0E, h0loop, hno_other, hne_dual, hc_con, hc_d_del, hc_del, hc_d_con⟩
  · have hdisj : Disjoint (Matroid.freeOn ({1} : Set (Fin 2))).E
        (Matroid.loopyOn ({0} : Set (Fin 2))).E := by
      rw [Matroid.freeOn_ground, Matroid.loopyOn_ground, Set.disjoint_singleton]
      decide
    let M₄ : Matroid (Fin 2) := (Matroid.freeOn {1}).disjointSum (Matroid.loopyOn {0}) hdisj
    have hE : M₄.E = Set.univ := by
      rw [Matroid.disjointSum_ground_eq, Matroid.freeOn_ground, Matroid.loopyOn_ground]
      ext x
      fin_cases x <;> simp
    have h0E : (0 : Fin 2) ∈ M₄.E := hE ▸ Set.mem_univ 0
    have h0loop : M₄.IsLoop 0 := disjointSum_loopyOn_isLoop hdisj
    have hno_other : ∀ x ∈ M₄.E \ {0}, ¬ M₄.IsLoop x := fun x hx ↦ by
      have hx1 : x = 1 := by
        rw [hE] at hx
        fin_cases x <;> simp_all
      subst hx1
      have hind : (Matroid.freeOn ({1} : Set (Fin 2))).Indep {1} :=
        Matroid.freeOn_indep_iff.mpr Set.Subset.rfl
      exact disjointSum_loopyOn_not_isLoop hdisj hind
    have hne_dual : (ofMatroid M₄).dual ≠ ofMatroid M₄✶ :=
      dual_ofMatroid_ne_of_unique_loop h0loop hno_other
    have hdel : M₄ ＼ {0} = Matroid.freeOn {1} :=
      disjointSum_loopyOn_delete_eq _ hdisj
    have hcon : M₄ ／ {0} = Matroid.freeOn {1} := by
      rw [← h0loop.isSeparator_singleton.delete_eq_contract, hdel]
    have hc_f : (Matroid.freeOn ({1} : Set (Fin 2))).Connected :=
      Matroid.freeOn_singleton_connected 1
    have hc_con : (M₄ ／ {0}).Connected := hcon ▸ hc_f
    have hc_del : (M₄ ＼ {0}).Connected := hdel ▸ hc_f
    have hc_d_del : (M₄✶ ＼ {0}).Connected :=
      (matroid_contract_connected_iff_dual_delete M₄ h0E).mp hc_con
    have hc_d_con : (M₄✶ ／ {0}).Connected :=
      (matroid_delete_connected_iff_dual_contract M₄ h0E).mp hc_del
    exact ⟨M₄, hE, h0E, h0loop, hno_other, hne_dual, hc_con, hc_d_del, hc_del, hc_d_con⟩

end MatroidReduction

/-! ### 2. Hypergraphical Polymatroids and Intermediate Slice-Projections -/

section HypergraphicalSliceProj

variable {α : Type*}

/-- The bottom slice-projection `sliceProj P e (sliceAlpha P e)` of a hypergraphical polymatroid
is hypergraphical. -/
theorem IsHypergraphical.sliceProj_sliceAlpha {P : Polymatroid α} (hP : P.IsHypergraphical)
    (e : α) : (sliceProj P e (sliceAlpha P e)).IsHypergraphical := by
  rw [_root_.Papers.arxiv_2606_22819.sliceProj_sliceAlpha P e]
  exact hP.delete {e}

/-- The top slice-projection `sliceProj P e (sliceBeta P e)` of a hypergraphical polymatroid is
hypergraphical. -/
theorem IsHypergraphical.sliceProj_sliceBeta {P : Polymatroid α} (hP : P.IsHypergraphical)
    (e : α) : (sliceProj P e (sliceBeta P e)).IsHypergraphical := by
  rw [_root_.Papers.arxiv_2606_22819.sliceProj_sliceBeta P e]
  exact hP.contract {e}

/-- The `6`-vertex, `4`-hyperedge multi-hypergraph on `(Fin 6, Fin 4)` whose hyperedges are
`e = {0, 1, 2}` (`0`), `a = {0, 3, 4}` (`1`), `b = {1, 3, 5}` (`2`), and `c = {2, 4, 5}` (`3`). -/
def guanJinHypergraph : MultiHypergraph (Fin 6) (Fin 4) where
  verts := Finset.univ
  edges := Finset.univ
  inc
    | ⟨0, _⟩ => {0, 1, 2}
    | ⟨1, _⟩ => {0, 3, 4}
    | ⟨2, _⟩ => {1, 3, 5}
    | ⟨3, _⟩ => {2, 4, 5}
  inc_subset_verts _ _ _ _ := Finset.mem_univ _
  inc_eq_empty_of_notMem e he := (he (Finset.mem_univ e)).elim

/-- Unfolded specification of `guanJinHypergraph`. -/
lemma guanJinHypergraph_def :
    guanJinHypergraph.verts = Finset.univ ∧
      guanJinHypergraph.edges = Finset.univ ∧
      guanJinHypergraph.inc 0 = {0, 1, 2} ∧
      guanJinHypergraph.inc 1 = {0, 3, 4} ∧
      guanJinHypergraph.inc 2 = {1, 3, 5} ∧
      guanJinHypergraph.inc 3 = {2, 4, 5} :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- The vertex finset of `guanJinHypergraph` is `Finset.univ`. -/
@[simp, grind =] lemma guanJinHypergraph_verts : guanJinHypergraph.verts = Finset.univ := rfl

/-- The edge finset of `guanJinHypergraph` is `Finset.univ`. -/
@[simp, grind =] lemma guanJinHypergraph_edges : guanJinHypergraph.edges = Finset.univ := rfl

/-- The hypergraphical polymatroid `guanJinHypergraph.toPolymatroid` on `Fin 4`. -/
noncomputable def guanJinPolymatroid : Polymatroid (Fin 4) :=
  guanJinHypergraph.toPolymatroid

/-- Unfolded definition of `guanJinPolymatroid`. -/
lemma guanJinPolymatroid_def : guanJinPolymatroid = guanJinHypergraph.toPolymatroid := rfl

/-- The ground set of `guanJinPolymatroid` is `Set.univ`. -/
@[simp, grind =] lemma guanJinPolymatroid_ground : guanJinPolymatroid.E = Set.univ := by
  rw [guanJinPolymatroid_def, MultiHypergraph.toPolymatroid_ground, guanJinHypergraph_edges,
    Finset.coe_univ]

/-- `guanJinPolymatroid` is hypergraphical. -/
theorem guanJinPolymatroid_isHypergraphical : guanJinPolymatroid.IsHypergraphical :=
  isHypergraphical_toPolymatroid guanJinHypergraph

private def pairHub : Fin 4 → Fin 4 → Fin 6
  | ⟨0, _⟩, ⟨1, _⟩ | ⟨1, _⟩, ⟨0, _⟩ => 0
  | ⟨0, _⟩, ⟨2, _⟩ | ⟨2, _⟩, ⟨0, _⟩ => 1
  | ⟨0, _⟩, ⟨3, _⟩ | ⟨3, _⟩, ⟨0, _⟩ => 2
  | ⟨1, _⟩, ⟨2, _⟩ | ⟨2, _⟩, ⟨1, _⟩ => 3
  | ⟨1, _⟩, ⟨3, _⟩ | ⟨3, _⟩, ⟨1, _⟩ => 4
  | _, _ => 5

private def pairIso (x y : Fin 4) : Fin 6 :=
  ⟨5 - (pairHub x y).1, by omega⟩

private lemma guanJinHypergraph_inc_card (x : Fin 4) :
    #(guanJinHypergraph.inc x) = 3 := by
  fin_cases x <;> decide

private lemma pairHub_mem {x y : Fin 4} (hxy : x ≠ y) :
    pairHub x y ∈ guanJinHypergraph.inc x ∧ pairHub x y ∈ guanJinHypergraph.inc y := by
  fin_cases x <;> fin_cases y <;> first | exact (hxy rfl).elim | decide

private lemma pairIso_notMem {x y : Fin 4} (hxy : x ≠ y) :
    pairIso x y ∉ guanJinHypergraph.inc x ∧ pairIso x y ∉ guanJinHypergraph.inc y := by
  fin_cases x <;> fin_cases y <;> first | exact (hxy rfl).elim | decide

private lemma pair_cover {x y : Fin 4} (hxy : x ≠ y) (u : Fin 6) :
    u = pairIso x y ∨ u ∈ guanJinHypergraph.inc x ∨ u ∈ guanJinHypergraph.inc y := by
  fin_cases x <;> fin_cases y
  all_goals first | exact (hxy rfl).elim | (fin_cases u <;> decide)

private lemma pairIso_mem_third {x y z : Fin 4} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    pairIso x y ∈ guanJinHypergraph.inc z := by
  fin_cases x <;> fin_cases y <;> fin_cases z
  all_goals first | exact (hxy rfl).elim | exact (hxz rfl).elim | exact (hyz rfl).elim | decide

private lemma edgeSub_vertReachable_of_mem {S : Set (Fin 4)} {e : Fin 4} (he : e ∈ S)
    {u v : Fin 6} (hu : u ∈ guanJinHypergraph.inc e) (hv : v ∈ guanJinHypergraph.inc e) :
    (guanJinHypergraph.edgeSub S).VertReachable u v := by
  have heE : (guanJinHypergraph.inc e : Set (Fin 6)) ∈ (guanJinHypergraph.edgeSub S).edgeSet := by
    rw [MultiHypergraph.edgeSub_edgeSet]
    exact ⟨e, ⟨he, Finset.mem_univ e⟩, rfl⟩
  exact Hypergraph.VertReachable.of_mem_edgeSet heE hu hv

private lemma guanJinHypergraph_edgeCompCount_pair {x y : Fin 4} (hxy : x ≠ y) :
    guanJinHypergraph.edgeCompCount {x, y} = 2 := by
  let G := guanJinHypergraph.edgeSub {x, y}
  let v₀ := pairIso x y
  let w₀ := pairHub x y
  have ⟨hwx, hwy⟩ := pairHub_mem hxy
  have ⟨hvx, hvy⟩ := pairIso_notMem hxy
  have hne_vw : w₀ ≠ v₀ := fun h ↦ hvx (show v₀ ∈ guanJinHypergraph.inc x from h ▸ hwx)
  have hv_mem : ∀ v : Fin 6, v ∈ G.vertexSet := fun v ↦ by
    rw [MultiHypergraph.edgeSub_vertexSet, guanJinHypergraph_verts, Finset.coe_univ]
    exact Set.mem_univ v
  have hiso : ∀ {a b : Fin 6}, Relation.ReflTransGen G.Adj a b → a = v₀ → b = v₀ := by
    intro a b hrel ha
    induction hrel with
    | refl => exact ha
    | @tail c d _ hadj ih =>
      subst ih
      obtain ⟨A, hA, hcA, _⟩ := hadj
      rw [MultiHypergraph.edgeSub_edgeSet] at hA
      obtain ⟨e, ⟨he, _⟩, rfl⟩ := hA
      rcases he with rfl | rfl
      · exact (hvx hcA).elim
      · exact (hvy hcA).elim
  have hnot : ¬ G.VertReachable w₀ v₀ := fun ⟨_, _, hrel⟩ ↦ by
    have hrel' : Relation.ReflTransGen G.Adj v₀ w₀ :=
      (Hypergraph.VertReachable.symm ⟨hv_mem w₀, hv_mem v₀, hrel⟩).2.2
    exact hne_vw (hiso hrel' rfl)
  have hreach : ∀ u : Fin 6, u ≠ v₀ → G.VertReachable w₀ u := fun u hu ↦ by
    rcases pair_cover hxy u with rfl | hux | huy
    · exact (hu rfl).elim
    · exact edgeSub_vertReachable_of_mem (Or.inl rfl) hwx hux
    · exact edgeSub_vertReachable_of_mem (Or.inr rfl) hwy huy
  have hcomp : G.components = {G.componentOf v₀, G.componentOf w₀} := by
    ext C
    simp only [Hypergraph.mem_components_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨u, _, rfl⟩
      by_cases huv : u = v₀
      · left; rw [huv]
      · right
        exact (G.componentOf_eq_componentOf_iff (hv_mem u)).mpr (hreach u huv).symm
    · rintro (rfl | rfl)
      · exact ⟨v₀, hv_mem v₀, rfl⟩
      · exact ⟨w₀, hv_mem w₀, rfl⟩
  have hne_comp : G.componentOf v₀ ≠ G.componentOf w₀ := fun h ↦ by
    have hvr := (G.componentOf_eq_componentOf_iff (hv_mem v₀)).mp h
    exact hnot hvr.symm
  rw [MultiHypergraph.edgeCompCount_def]
  change G.componentCount = 2
  rw [Hypergraph.componentCount_def, hcomp, Set.ncard_pair hne_comp]

private lemma guanJinHypergraph_edgeCompCount_of_three_le_ncard {S : Set (Fin 4)}
    (hS : 3 ≤ S.ncard) : guanJinHypergraph.edgeCompCount S = 1 := by
  have h1lt : 1 < S.ncard := by omega
  obtain ⟨x, hx, y, hy, hxy⟩ := (Set.one_lt_ncard (S.toFinite)).mp h1lt
  have hne2 : (S \ {x, y}).Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at hemp
    have hle : S.ncard ≤ ({x, y} : Set (Fin 4)).ncard := Set.ncard_le_ncard hemp (Set.toFinite _)
    have h2 : ({x, y} : Set (Fin 4)).ncard = 2 := Set.ncard_pair hxy
    omega
  obtain ⟨z, hz, hzxy⟩ := hne2
  have hxz : x ≠ z := fun h ↦ hzxy (Or.inl h.symm)
  have hyz : y ≠ z := fun h ↦ hzxy (Or.inr h.symm)
  let v₀ := pairIso x y
  let w₀ := pairHub x y
  have ⟨hwx, hwy⟩ := pairHub_mem hxy
  have hvz := pairIso_mem_third hxy hxz hyz
  have hcardz : 2 ≤ (guanJinHypergraph.inc z).card := by
    rw [guanJinHypergraph_inc_card]; decide
  have hwz_ex : ((guanJinHypergraph.inc z).erase v₀).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    have hcard_le : (guanJinHypergraph.inc z).card ≤ 1 := by
      have hsub : guanJinHypergraph.inc z ⊆ {v₀} := fun a ha ↦ by
        by_contra hne
        have ha' : a ∈ (guanJinHypergraph.inc z).erase v₀ :=
          Finset.mem_erase.mpr ⟨by simpa using hne, ha⟩
        rw [hemp] at ha'; exact Finset.notMem_empty _ ha'
      exact (Finset.card_le_card hsub).trans (Finset.card_singleton v₀).le
    omega
  obtain ⟨w₁, hw₁⟩ := hwz_ex
  rw [Finset.mem_erase] at hw₁
  let G := guanJinHypergraph.edgeSub S
  have hreach_ne : ∀ u : Fin 6, u ≠ v₀ → G.VertReachable w₀ u := fun u hu ↦ by
    rcases pair_cover hxy u with rfl | hux | huy
    · exact (hu rfl).elim
    · exact edgeSub_vertReachable_of_mem hx hwx hux
    · exact edgeSub_vertReachable_of_mem hy hwy huy
  have hreach_v0 : G.VertReachable w₀ v₀ :=
    (hreach_ne w₁ hw₁.1).trans (edgeSub_vertReachable_of_mem hz hw₁.2 hvz)
  have hreach : ∀ u : Fin 6, G.VertReachable w₀ u := fun u ↦
    if hu : u = v₀ then hu ▸ hreach_v0 else hreach_ne u hu
  rw [MultiHypergraph.edgeCompCount_def, ← Hypergraph.isConnected_iff_componentCount_eq_one]
  refine ⟨⟨0, ?_⟩, fun u _ v _ ↦ (hreach u).symm.trans (hreach v)⟩
  rw [MultiHypergraph.edgeSub_vertexSet, guanJinHypergraph_verts, Finset.coe_univ]
  exact Set.mem_univ 0

private lemma guanJinPolymatroid_rk_singleton (x : Fin 4) :
    guanJinPolymatroid.rk {x} = 2 := by
  rw [guanJinPolymatroid_def,
    guanJinHypergraph.toPolymatroid_rk_singleton_of_mem (Finset.mem_univ x),
    guanJinHypergraph_inc_card x]

private lemma guanJinPolymatroid_rk_pair {x y : Fin 4} (hxy : x ≠ y) :
    guanJinPolymatroid.rk {x, y} = 4 := by
  rw [guanJinPolymatroid_def, MultiHypergraph.toPolymatroid_rk,
    guanJinHypergraph_edgeCompCount_pair hxy, guanJinHypergraph_verts, Finset.card_univ,
    Fintype.card_fin]

private lemma guanJinPolymatroid_rk_of_three_le_ncard {S : Set (Fin 4)} (hS : 3 ≤ S.ncard) :
    guanJinPolymatroid.rk S = 5 := by
  rw [guanJinPolymatroid_def, MultiHypergraph.toPolymatroid_rk,
    guanJinHypergraph_edgeCompCount_of_three_le_ncard hS, guanJinHypergraph_verts,
    Finset.card_univ, Fintype.card_fin]

private lemma guanJinPolymatroid_r : guanJinPolymatroid.r = 5 := by
  rw [r_def, guanJinPolymatroid_ground]
  exact guanJinPolymatroid_rk_of_three_le_ncard (by rw [Set.ncard_univ, Nat.card_fin]; decide)

/-- `guanJinPolymatroid` is connected. -/
theorem guanJinPolymatroid_connected : guanJinPolymatroid.Connected := by
  rw [connected_iff_forall_r_lt_rk_add_rk_compl]
  intro X _ hXne hXtop
  rw [guanJinPolymatroid_ground] at hXtop ⊢
  rw [guanJinPolymatroid_r]
  have hXpos : 1 ≤ X.ncard := (Set.ncard_pos (Set.toFinite X)).mpr hXne
  have hCne : (Set.univ \ X).Nonempty := Set.sdiff_nonempty.mpr fun hsub ↦
    hXtop (Set.Subset.antisymm (Set.subset_univ X) hsub)
  have hCpos : 1 ≤ (Set.univ \ X).ncard := (Set.ncard_pos (Set.toFinite _)).mpr hCne
  have hsum : X.ncard + (Set.univ \ X).ncard = 4 := by
    rw [Set.ncard_sdiff (Set.subset_univ X), Set.ncard_univ, Nat.card_fin]
    have hle : X.ncard ≤ 4 := by
      have := Set.ncard_le_ncard (Set.subset_univ X) (Set.finite_univ)
      rwa [Set.ncard_univ, Nat.card_fin] at this
    omega
  rcases (by omega : X.ncard = 1 ∨ X.ncard = 2 ∨ X.ncard = 3) with h1 | h2 | h3
  · obtain ⟨x, rfl⟩ := Set.ncard_eq_one.mp h1
    rw [guanJinPolymatroid_rk_singleton x, guanJinPolymatroid_rk_of_three_le_ncard (by omega)]
    omega
  · obtain ⟨x, y, hxy, rfl⟩ := Set.ncard_eq_two.mp h2
    obtain ⟨z, w, hzw, hCeq⟩ := Set.ncard_eq_two.mp (by omega : (Set.univ \ {x, y}).ncard = 2)
    rw [hCeq, guanJinPolymatroid_rk_pair hxy, guanJinPolymatroid_rk_pair hzw]
    omega
  · obtain ⟨z, hz⟩ := Set.ncard_eq_one.mp (by omega : (Set.univ \ X).ncard = 1)
    rw [hz, guanJinPolymatroid_rk_of_three_le_ncard (by omega), guanJinPolymatroid_rk_singleton z]
    omega

/-- The lower slice endpoint of `guanJinPolymatroid` at `0` is `0`. -/
theorem guanJinPolymatroid_sliceAlpha : sliceAlpha guanJinPolymatroid 0 = 0 := by
  rw [sliceAlpha_def, guanJinPolymatroid_r, guanJinPolymatroid_ground]
  have h3 : (Set.univ \ ({0} : Set (Fin 4))).ncard = 3 := by
    rw [Set.ncard_sdiff (Set.singleton_subset_iff.mpr (Set.mem_univ 0)), Set.ncard_univ,
      Nat.card_fin, Set.ncard_singleton]
  rw [guanJinPolymatroid_rk_of_three_le_ncard (by omega)]

/-- The upper slice endpoint of `guanJinPolymatroid` at `0` is `2`. -/
theorem guanJinPolymatroid_sliceBeta : sliceBeta guanJinPolymatroid 0 = 2 := by
  rw [sliceBeta_def, guanJinPolymatroid_rk_singleton 0]

/-- `1` is a proper intermediate slice index of `guanJinPolymatroid` at `0`. -/
theorem guanJinPolymatroid_one_mem_sliceRange :
    1 ∈ sliceRange guanJinPolymatroid 0 ∧
      1 ≠ sliceAlpha guanJinPolymatroid 0 ∧ 1 ≠ sliceBeta guanJinPolymatroid 0 := by
  rw [mem_sliceRange_iff, guanJinPolymatroid_sliceAlpha, guanJinPolymatroid_sliceBeta]
  omega

private lemma guanJinPolymatroid_sliceProj_one_rk_singleton {x : Fin 4} (hx : x ≠ 0) :
    (sliceProj guanJinPolymatroid 0 1).rk {x} = 2 := by
  have hj := guanJinPolymatroid_one_mem_sliceRange.1
  have hsub : ({x} : Set (Fin 4)) ⊆ guanJinPolymatroid.E \ {0} := by
    rw [guanJinPolymatroid_ground]
    exact Set.singleton_subset_iff.mpr ⟨Set.mem_univ x, hx⟩
  rw [sliceProj_rk_of_mem_sliceRange guanJinPolymatroid hj hsub,
    guanJinPolymatroid_rk_singleton x, guanJinPolymatroid_rk_pair hx.symm]
  rfl

private lemma guanJinPolymatroid_sliceProj_one_rk_pair {x y : Fin 4} (hx : x ≠ 0) (hy : y ≠ 0)
    (hxy : x ≠ y) : (sliceProj guanJinPolymatroid 0 1).rk {x, y} = 4 := by
  have hj := guanJinPolymatroid_one_mem_sliceRange.1
  have hsub : ({x, y} : Set (Fin 4)) ⊆ guanJinPolymatroid.E \ {0} := by
    rw [guanJinPolymatroid_ground]
    exact Set.pair_subset ⟨Set.mem_univ x, hx⟩ ⟨Set.mem_univ y, hy⟩
  have h0x : (0 : Fin 4) ∉ ({x, y} : Set (Fin 4)) := by simp [hx.symm, hy.symm]
  have hnc3 : (insert (0 : Fin 4) ({x, y} : Set (Fin 4))).ncard = 3 := by
    rw [Set.ncard_insert_of_notMem h0x (Set.toFinite _), Set.ncard_pair hxy]
  rw [sliceProj_rk_of_mem_sliceRange guanJinPolymatroid hj hsub,
    guanJinPolymatroid_rk_pair hxy, guanJinPolymatroid_rk_of_three_le_ncard (by omega)]
  rfl

/-- Exact rank values of `sliceProj guanJinPolymatroid 0 1` on all nonempty subsets of
`{1, 2, 3}`: singletons have rank `2`, while pairs and `{1, 2, 3}` have rank `4`. -/
theorem guanJinPolymatroid_sliceProj_one_rk_values :
    (sliceProj guanJinPolymatroid 0 1).rk {1} = 2 ∧
      (sliceProj guanJinPolymatroid 0 1).rk {2} = 2 ∧
      (sliceProj guanJinPolymatroid 0 1).rk {3} = 2 ∧
      (sliceProj guanJinPolymatroid 0 1).rk {1, 2} = 4 ∧
      (sliceProj guanJinPolymatroid 0 1).rk {1, 3} = 4 ∧
      (sliceProj guanJinPolymatroid 0 1).rk {2, 3} = 4 ∧
      (sliceProj guanJinPolymatroid 0 1).rk {1, 2, 3} = 4 := by
  have hj := guanJinPolymatroid_one_mem_sliceRange.1
  have h123 : ({1, 2, 3} : Set (Fin 4)) ⊆ guanJinPolymatroid.E \ {0} := by
    rw [guanJinPolymatroid_ground]
    intro z hz
    rcases hz with rfl | rfl | rfl <;> exact ⟨Set.mem_univ _, by decide⟩
  have h0123 : insert (0 : Fin 4) {1, 2, 3} = Set.univ := by
    ext z
    fin_cases z <;> simp
  have hnc123 : ({1, 2, 3} : Set (Fin 4)).ncard = 3 := by
    rw [Set.ncard_insert_of_notMem (by simp) (Set.toFinite _),
      Set.ncard_pair (by decide : (2 : Fin 4) ≠ 3)]
  have hnc0123 : (insert (0 : Fin 4) ({1, 2, 3} : Set (Fin 4))).ncard = 4 := by
    rw [h0123, Set.ncard_univ, Nat.card_fin]
  have hrk123 : (sliceProj guanJinPolymatroid 0 1).rk {1, 2, 3} = 4 := by
    rw [sliceProj_rk_of_mem_sliceRange guanJinPolymatroid hj h123,
      guanJinPolymatroid_rk_of_three_le_ncard (by omega),
      guanJinPolymatroid_rk_of_three_le_ncard (by omega)]
    rfl
  exact ⟨guanJinPolymatroid_sliceProj_one_rk_singleton (by decide),
    guanJinPolymatroid_sliceProj_one_rk_singleton (by decide),
    guanJinPolymatroid_sliceProj_one_rk_singleton (by decide),
    guanJinPolymatroid_sliceProj_one_rk_pair (by decide) (by decide) (by decide),
    guanJinPolymatroid_sliceProj_one_rk_pair (by decide) (by decide) (by decide),
    guanJinPolymatroid_sliceProj_one_rk_pair (by decide) (by decide) (by decide),
    hrk123⟩

/-- The intermediate slice-projection `sliceProj guanJinPolymatroid 0 1` is not hypergraphical. -/
theorem guanJinPolymatroid_sliceProj_one_not_isHypergraphical :
    ¬ (sliceProj guanJinPolymatroid 0 1).IsHypergraphical := by
  obtain ⟨hr1, hr2, hr3, hr12, hr13, hr23, hr123⟩ :=
    guanJinPolymatroid_sliceProj_one_rk_values
  have hE : ∀ x : Fin 4, x ≠ 0 → x ∈ (sliceProj guanJinPolymatroid 0 1).E := fun x hx ↦ by
    rw [sliceProj_ground, guanJinPolymatroid_ground]
    exact ⟨Set.mem_univ x, hx⟩
  exact not_isHypergraphical_of_three_lines (hE 1 (by decide)) (hE 2 (by decide))
    (hE 3 (by decide)) hr1 hr2 hr3 hr12 hr13 hr23 hr123

/-- There exists a connected hypergraphical polymatroid `P` on `Fin 4` and an element `e ∈ P.E`
with a proper intermediate slice index `j ∈ sliceRange P e` distinct from `sliceAlpha P e` and
`sliceBeta P e` such that both endpoint slice-projections are hypergraphical while
`sliceProj P e j` is not hypergraphical. -/
theorem exists_hypergraphical_intermediate_sliceProj_not_isHypergraphical :
    ∃ (P : Polymatroid (Fin 4)) (e : Fin 4) (j : ℕ),
      P.IsHypergraphical ∧ P.Connected ∧ e ∈ P.E ∧
        j ∈ sliceRange P e ∧ j ≠ sliceAlpha P e ∧ j ≠ sliceBeta P e ∧
        (sliceProj P e (sliceAlpha P e)).IsHypergraphical ∧
        (sliceProj P e (sliceBeta P e)).IsHypergraphical ∧
        ¬ (sliceProj P e j).IsHypergraphical := by
  obtain ⟨hj, hja, hjb⟩ := guanJinPolymatroid_one_mem_sliceRange
  exact ⟨guanJinPolymatroid, 0, 1, guanJinPolymatroid_isHypergraphical,
    guanJinPolymatroid_connected, guanJinPolymatroid_ground ▸ Set.mem_univ 0, hj, hja, hjb,
    IsHypergraphical.sliceProj_sliceAlpha guanJinPolymatroid_isHypergraphical 0,
    IsHypergraphical.sliceProj_sliceBeta guanJinPolymatroid_isHypergraphical 0,
    guanJinPolymatroid_sliceProj_one_not_isHypergraphical⟩

end HypergraphicalSliceProj

end Papers.arxiv_2606_22819
