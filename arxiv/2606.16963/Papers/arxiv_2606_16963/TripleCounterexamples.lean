module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marc Hellmuth, Anna Lindeberg, Vincent
   Moulton, "Encoding Phylogenetic Networks with Least Common Ancestor Constraints",
   arXiv:2606.16963 (v1), https://arxiv.org/abs/2606.16963v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2606_16963.Counterexamples

/-!
# Counterexamples for Triple-Like LCA Encodings (Figures 5, 6, and 7)

This module formalizes the triple-encoding counterexamples from Section 7 (Figures 5, 6, and 7) of
Marc Hellmuth, Anna Lindeberg, and Vincent Moulton, *Encoding Phylogenetic Networks with Least
Common Ancestor Constraints* (`arXiv:2606.16963v1`):

1. **Figure 5 — Encoding by $\trianglelefteq$ vs. $\trianglelefteq^3$ without the 2-lca-property**:
   - DAG pair `fig5DAG1`, `fig5DAG2` (`fig5_encodedByRel_not_rel3`);
   - network pair `fig5Net1`, `fig5Net2` matching `encoding-figs/rel3.pdf`
     (`fig5_networks_encodedByRel_not_rel3`).
2. **Figure 6 — Binary and strong-phylogenetic normal networks without the 2-lca-property**:
   `fig6N` and `fig6N'` (`fig6_binNormal_not_twoLCAProperty`).
3. **Figure 7 — Regular networks encoded by $\trianglelefteq^3$ vs. strict $\blacktriangleleft^3$**:
   `fig7StarNet` and `fig7CrownNet` (`fig7_encodedByRel3_not_strictRel3`), including the exact
   6-element description of $\trianglelefteq_N^3$.

Figure 2 (`\label{fig:class-inclusions}` — all 12 classes, all 15 solid inclusion arrows and their
strictness, and all box representative networks) and joint intended-domain non-vacuity witnesses
(`intended_domain_nonvacuity`) are proved in `Papers.arxiv_2606_16963.FigureTwo`.

## Source correspondence

- `main_Encoding.tex` (`arXiv:2606.16963v1`):
  `\label{fig:rel3}`,
  `\label{tab:lca-encoding-summary}`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2606_16963
open Finset Relation

section TripleCounterexamples

/-! ### 1. Figure 5: Encoded by $\trianglelefteq$ vs. $\trianglelefteq^3$ -/

/-- A 2-level star-like DAG on `ℕ` with top root `0` connected to a subset `C ⊆ X` of leaves `X`
(where `0 ∉ X`). -/
def topStarDAG (C X : Finset ℕ) (hCX : C ⊆ X) (h0 : 0 ∉ X) : DAG ℕ where
  V := insert 0 X
  E := C.image (fun c ↦ (0, c))
  v_nonempty := insert_nonempty 0 X
  edges_valid := fun e he ↦
    let ⟨c, hc, hEq⟩ := mem_image.mp he
    hEq ▸ ⟨mem_insert_self 0 X, mem_insert_of_mem (hCX hc)⟩
  acyclic := by
    intro v _ htr
    rcases TransGen.head'_iff.mp htr with ⟨w, hvw, hwv⟩
    rcases mem_image.mp hvw with ⟨c, hc, hEq⟩
    rcases Prod.mk.injEq _ _ _ _ |>.mp hEq with ⟨rfl, rfl⟩
    rcases reflTransGen_iff_eq_or_transGen.mp hwv with rfl | htr2
    · exact h0 (hCX hc)
    · rcases TransGen.head'_iff.mp htr2 with ⟨u, hcu, _⟩
      rcases mem_image.mp hcu with ⟨d, _, hEq2⟩
      exact h0 ((Prod.mk.injEq _ _ _ _ |>.mp hEq2).1 ▸ hCX hc)

@[simp]
theorem mem_topStarDAG_E {C X : Finset ℕ} {hCX : C ⊆ X} {h0 : 0 ∉ X} {u v : ℕ} :
    (u, v) ∈ (topStarDAG C X hCX h0).E ↔ u = 0 ∧ v ∈ C := by
  change (u, v) ∈ C.image (fun c ↦ (0, c)) ↔ _; simp [eq_comm, and_comm]

theorem topStarDAG_leaves {C X : Finset ℕ} (hCX : C ⊆ X) (h0 : 0 ∉ X) (hC : C.Nonempty) :
    (topStarDAG C X hCX h0).leaves = X := by
  ext v
  simp only [DAG.mem_leaves, DAG.isLeaf_iff, mem_topStarDAG_E]
  change (v ∈ insert 0 X ∧ ∀ u, ¬ (v = 0 ∧ u ∈ C)) ↔ v ∈ X
  rcases hC with ⟨c₀, hc₀⟩
  refine ⟨fun ⟨hv, hno⟩ ↦ ?_, fun hvX ↦ ⟨mem_insert_of_mem hvX, fun u ⟨hv0, _⟩ ↦ h0 (hv0 ▸ hvX)⟩⟩
  rcases mem_insert.mp hv with rfl | hvX
  · exact (hno c₀ ⟨rfl, hc₀⟩).elim
  · exact hvX

theorem topStarDAG_strictAnc_iff {C X : Finset ℕ} {hCX : C ⊆ X} {h0 : 0 ∉ X} {v u : ℕ} :
    (topStarDAG C X hCX h0).StrictAnc v u ↔ u = 0 ∧ v ∈ C := by
  rw [DAG.strictAnc_iff_transGen]
  refine ⟨fun ⟨_, _, htr⟩ ↦ ?_, fun ⟨hu, hvC⟩ ↦ hu ▸ ⟨mem_insert_of_mem (hCX hvC),
    mem_insert_self 0 X, TransGen.single (mem_topStarDAG_E.mpr ⟨rfl, hvC⟩)⟩⟩
  rcases TransGen.head'_iff.mp htr with ⟨w, huw, hwv⟩
  rcases mem_topStarDAG_E.mp huw with ⟨rfl, hwC⟩
  rcases reflTransGen_iff_eq_or_transGen.mp hwv with rfl | htr2
  · exact ⟨rfl, hwC⟩
  · rcases TransGen.head'_iff.mp htr2 with ⟨z, hwz, _⟩
    exact (h0 ((mem_topStarDAG_E.mp hwz).1 ▸ hCX hwC)).elim

theorem topStarDAG_anc_iff {C X : Finset ℕ} {hCX : C ⊆ X} {h0 : 0 ∉ X} {v u : ℕ} :
    (topStarDAG C X hCX h0).Anc v u ↔
      (v ∈ insert 0 X ∧ u = v) ∨ (u = 0 ∧ v ∈ C) := by
  by_cases huv : v = u
  · subst huv
    by_cases hv : v ∈ insert 0 X
    · exact ⟨fun _ ↦ Or.inl ⟨hv, rfl⟩, fun _ ↦ (topStarDAG C X hCX h0).anc_refl hv⟩
    · refine ⟨fun h ↦ (hv h.1).elim, ?_⟩
      rintro (⟨h, _⟩ | ⟨rfl, hvC⟩)
      · exact (hv h).elim
      · exact (h0 (hCX hvC)).elim
  · have hstr : (topStarDAG C X hCX h0).Anc v u ↔ (topStarDAG C X hCX h0).StrictAnc v u :=
      ⟨fun h ↦ ⟨h, huv⟩, fun h ↦ h.1⟩
    rw [hstr, topStarDAG_strictAnc_iff]
    exact ⟨Or.inr, fun h ↦ h.elim (fun ⟨_, h2⟩ ↦ (huv h2.symm).elim) id⟩

theorem topStarDAG_isUniqueLCA_zero {C X : Finset ℕ} {hCX : C ⊆ X} {h0 : 0 ∉ X}
    {x y : ℕ} (hx : x ∈ C) (hy : y ∈ C) (hxy : x ≠ y) :
    (topStarDAG C X hCX h0).IsUniqueLCA x y 0 := by
  rw [DAG.isUniqueLCA_iff_least]
  refine ⟨⟨topStarDAG_anc_iff.mpr (Or.inr ⟨rfl, hx⟩),
    topStarDAG_anc_iff.mpr (Or.inr ⟨rfl, hy⟩)⟩, fun w ⟨hxw, hyw⟩ ↦ ?_⟩
  rcases topStarDAG_anc_iff.mp hxw with ⟨_, rfl⟩ | ⟨rfl, _⟩
  · rcases topStarDAG_anc_iff.mp hyw with ⟨_, hyx⟩ | ⟨hx0', _⟩
    · exact (hxy hyx).elim
    · exact (h0 (hx0' ▸ hCX hx)).elim
  · exact (topStarDAG C X hCX h0).anc_refl (mem_insert_self 0 X)

/-- The DAG $G$ from Figure 5 (`\label{fig:rel3}`, `encoding-figs/rel3.pdf`) on $X = \{1, 2, 3\}$
with root $0$ above $\{1, 2\}$ and isolated leaf $3$. -/
def fig5DAG1 : DAG ℕ := topStarDAG {1, 2} {1, 2, 3} (by decide) (by decide)

/-- The edgeless DAG $G'$ from Figure 5 (`\label{fig:rel3}`, `encoding-figs/rel3.pdf`) on
$X = \{1, 2, 3\}$. -/
def fig5DAG2 : DAG ℕ := edgelessDAG {1, 2, 3} (insert_nonempty 1 {2, 3})

/-- Figure 5 DAG counterexample: $G$ (`fig5DAG1`) and $G'$ (`fig5DAG2`) are
non-isomorphic 2-lca-relevant DAGs on $\{1, 2, 3\}$ without the 2-lca-property such that
$(11, 12) \in \trianglelefteq_G \setminus \trianglelefteq_{G'}$, $\{G, G'\}$ is encoded by
$\trianglelefteq$, and $\trianglelefteq_G^3 = \emptyset = \trianglelefteq_{G'}^3$ so $\{G, G'\}$
is not encoded by $\trianglelefteq^3$. -/
theorem fig5_encodedByRel_not_rel3 :
    fig5DAG1.IsOn {1, 2, 3} ∧ fig5DAG2.IsOn {1, 2, 3} ∧
      fig5DAG1.IsTwoLCARelevant ∧ fig5DAG2.IsTwoLCARelevant ∧
      ¬ fig5DAG1.HasTwoLCAProperty ∧ ¬ fig5DAG2.HasTwoLCAProperty ∧
      (pairSet 1 1, pairSet 1 2) ∈ fig5DAG1.lcaRel ∧
      (pairSet 1 1, pairSet 1 2) ∉ fig5DAG2.lcaRel ∧
      IsEncodedByRel ({fig5DAG1, fig5DAG2} : Set (DAG ℕ)) ∧
      fig5DAG1.lcaRel3 = ∅ ∧ fig5DAG2.lcaRel3 = ∅ ∧
      ¬ IsEncodedByRel3 ({fig5DAG1, fig5DAG2} : Set (DAG ℕ)) := by
  have hL1 : fig5DAG1.leaves = {1, 2, 3} := topStarDAG_leaves _ _ (insert_nonempty 1 {2})
  have hL2 : fig5DAG2.leaves = {1, 2, 3} := edgelessDAG_leaves _ _
  have h1L1 : (1 : ℕ) ∈ fig5DAG1.leaves := by rw [hL1]; decide
  have h2L1 : (2 : ℕ) ∈ fig5DAG1.leaves := by rw [hL1]; decide
  have h3L1 : (3 : ℕ) ∈ fig5DAG1.leaves := by rw [hL1]; decide
  have h12_lca : fig5DAG1.IsUniqueLCA 1 2 0 :=
    topStarDAG_isUniqueLCA_zero (by decide) (by decide) (by decide)
  have h2rel1 : fig5DAG1.IsTwoLCARelevant := fun v hv ↦ by
    rcases mem_insert.mp hv with rfl | hvX
    · exact ⟨1, h1L1, 2, h2L1, h12_lca⟩
    · have hvL : v ∈ fig5DAG1.leaves := hL1.symm ▸ hvX
      exact ⟨v, hvL, v, hvL, fig5DAG1.isUniqueLCA_self hv⟩
  have h2rel2 : fig5DAG2.IsTwoLCARelevant := edgelessDAG_isTwoLCARelevant _ _
  have hno_CA_3 : ∀ a ∈ ({1, 2, 3} : Finset ℕ), a ≠ 3 → ∀ w, ¬ fig5DAG1.IsCommonAnc a 3 w := by
    intro a _ ha3 w ⟨haw, h3w⟩
    rcases topStarDAG_anc_iff.mp h3w with ⟨_, rfl⟩ | ⟨_, h3C⟩
    · rcases topStarDAG_anc_iff.mp haw with ⟨_, h3a⟩ | ⟨h30, _⟩
      · exact ha3 h3a.symm
      · revert h30; decide
    · revert h3C; decide
  have hnot2_1 : ¬ fig5DAG1.HasTwoLCAProperty := fun h2 ↦
    let ⟨w, hw⟩ := h2 1 h1L1 3 h3L1
    hno_CA_3 1 (by decide) (by decide) w hw.1.1
  have h1L2 : (1 : ℕ) ∈ fig5DAG2.leaves := by rw [hL2]; decide
  have h2L2 : (2 : ℕ) ∈ fig5DAG2.leaves := by rw [hL2]; decide
  have hnot2_2 : ¬ fig5DAG2.HasTwoLCAProperty := fun h2 ↦ by
    rcases h2 1 h1L2 2 h2L2 with ⟨w, hw⟩
    rcases edgelessDAG_isCommonAnc_iff.mp hw.1.1 with ⟨_, rfl, h21⟩
    revert h21; decide
  have hmem1 : (pairSet 1 1, pairSet 1 2) ∈ fig5DAG1.lcaRel :=
    (DAG.pairSet_mem_lcaRel h1L1 h1L1 h1L1 h2L1).mpr
      ⟨1, 0, fig5DAG1.isUniqueLCA_self (fig5DAG1.leaves_subset_V h1L1), h12_lca, h12_lca.1.1.1⟩
  have hnotmem2 : (pairSet 1 1, pairSet 1 2) ∉ fig5DAG2.lcaRel := by
    rw [DAG.pairSet_mem_lcaRel h1L2 h1L2 h1L2 h2L2]
    rintro ⟨_, v, _, hv, _⟩
    rcases edgelessDAG_isCommonAnc_iff.mp hv.1.1 with ⟨_, rfl, h21⟩
    revert h21; decide
  have hrel_ne : fig5DAG1.lcaRel ≠ fig5DAG2.lcaRel := fun h ↦ hnotmem2 (h ▸ hmem1)
  have hniso : ¬ fig5DAG1.Iso fig5DAG2 := fun h ↦ hrel_ne h.lcaRel_eq
  have hrel3_1 : fig5DAG1.lcaRel3 = ∅ := by
    refine eq_empty_iff_forall_notMem.mpr fun ⟨p, q⟩ h ↦ ?_
    rcases DAG.mem_lcaRel3.mp h with ⟨hrel, a, ha, b, hb, c, hc, hab, hac, _, rfl, rfl⟩
    rcases (DAG.pairSet_mem_lcaRel ha hb ha hc).mp hrel with ⟨u, v, hu, hv, _⟩
    rw [hL1] at ha hb hc
    by_cases ha3 : a = 3
    · subst ha3; exact hno_CA_3 b hb (Ne.symm hab) u ⟨hu.1.1.2, hu.1.1.1⟩
    · by_cases hb3 : b = 3
      · subst hb3; exact hno_CA_3 a ha ha3 u hu.1.1
      · have hc3 : c = 3 := by simp only [mem_insert, mem_singleton] at ha hb hc; omega
        subst hc3; exact hno_CA_3 a ha ha3 v hv.1.1
  have hrel3_2 : fig5DAG2.lcaRel3 = ∅ := edgelessDAG_lcaRel3 _ _
  exact ⟨hL1, hL2, h2rel1, h2rel2, hnot2_1, hnot2_2, hmem1, hnotmem2,
    isEncodedByRel_pair hrel_ne, hrel3_1, hrel3_2,
    fun hEnc3 ↦ hniso ((hEnc3 fig5DAG1 (Or.inl rfl) fig5DAG2 (Or.inr rfl)).mpr
      (hrel3_1.trans hrel3_2.symm))⟩

/-- Network $N$ from Figure 5 (`\label{fig:rel3}`, `encoding-figs/rel3.pdf`) on $X = \{4, 5, 6\}$
(`4=x, 5=y, 6=z`): `0 → 1, 2; 1 → 3, 6; 2 → 3, 6; 3 → 4, 5`, so $\mathrm{lca}_N(4, 5) = 3$ is
well-defined while $\mathrm{lca}_N(4, 6)$ and $\mathrm{lca}_N(5, 6)$ are undefined. -/
def fig5Net1 : DAG ℕ :=
  mkListDAG [0, 1, 2, 3, 4, 5, 6]
    [(0, 1), (0, 2), (1, 3), (2, 3), (3, 4), (3, 5), (1, 6), (2, 6)] (by decide) (by decide)

/-- Network $N'$ from Figure 5 (`\label{fig:rel3}`, `encoding-figs/rel3.pdf`) on $X = \{4, 5, 6\}$:
`0 → 1, 2; 1 → 4, 5, 6; 2 → 4, 5, 6`, so no distinct leaf pair has a unique LCA. -/
def fig5Net2 : DAG ℕ :=
  mkListDAG [0, 1, 2, 4, 5, 6]
    [(0, 1), (0, 2), (1, 4), (1, 5), (1, 6), (2, 4), (2, 5), (2, 6)] (by decide) (by decide)

private lemma fig5Net2_lcaRel3_eq_empty (hL2 : fig5Net2.leaves = [4, 5, 6].toFinset) :
    fig5Net2.lcaRel3 = ∅ := by
  have hCheck : ∀ a ∈ [4, 5, 6], ∀ b ∈ [4, 5, 6], ∀ c ∈ [4, 5, 6],
      a ≠ b → a ≠ c → b ≠ c →
      listPairLcaRel [0, 1, 2, 4, 5, 6]
        [(0, 1), (0, 2), (1, 4), (1, 5), (1, 6), (2, 4), (2, 5), (2, 6)] 7 a b a c = false := by
    decide
  refine eq_empty_iff_forall_notMem.mpr fun ⟨p, q⟩ h ↦ ?_
  rcases DAG.mem_lcaRel3.mp h with ⟨hrel, a, ha, b, hb, c, hc, hab, hac, hbc, rfl, rfl⟩
  have ha' : a ∈ [4, 5, 6] := List.mem_toFinset.mp (hL2 ▸ ha)
  have hb' : b ∈ [4, 5, 6] := List.mem_toFinset.mp (hL2 ▸ hb)
  have hc' : c ∈ [4, 5, 6] := List.mem_toFinset.mp (hL2 ▸ hc)
  rw [fig5Net2, mkListDAG_pairSet_mem_lcaRel_iff 7 (by decide) hL2 ha' hb' ha' hc',
    hCheck a ha' b hb' c hc' hab hac hbc] at hrel
  cases hrel

/-- Figure 5 network counterexample (`\label{fig:rel3}`, `encoding-figs/rel3.pdf`): $N$
(`fig5Net1`) and $N'$ (`fig5Net2`) are non-isomorphic networks on $\{4, 5, 6\}$ where
$\mathrm{lca}_N(4, 5)$ is well-defined while $\mathrm{lca}_{N'}(4, 5)$ is not, so $\{N, N'\}$ is
encoded by $\trianglelefteq$, whereas $\trianglelefteq_N^3 = \emptyset = \trianglelefteq_{N'}^3$ so
$\{N, N'\}$ is not encoded by $\trianglelefteq^3$, and neither network is 2-lca-relevant or has the
2-lca-property. -/
theorem fig5_networks_encodedByRel_not_rel3 :
    fig5Net1.IsOn {4, 5, 6} ∧ fig5Net2.IsOn {4, 5, 6} ∧
      fig5Net1.IsNetwork ∧ fig5Net2.IsNetwork ∧
      fig5Net1.IsUniqueLCA 4 5 3 ∧ (¬ ∃ u, fig5Net2.IsUniqueLCA 4 5 u) ∧
      IsEncodedByRel ({fig5Net1, fig5Net2} : Set (DAG ℕ)) ∧
      fig5Net1.lcaRel3 = ∅ ∧ fig5Net2.lcaRel3 = ∅ ∧
      ¬ IsEncodedByRel3 ({fig5Net1, fig5Net2} : Set (DAG ℕ)) ∧
      ¬ fig5Net1.IsTwoLCARelevant ∧ ¬ fig5Net2.IsTwoLCARelevant ∧
      ¬ fig5Net1.HasTwoLCAProperty ∧ ¬ fig5Net2.HasTwoLCAProperty := by
  have hSetEq : ([4, 5, 6] : List ℕ).toFinset = {4, 5, 6} := by decide
  have hL1 : fig5Net1.leaves = [4, 5, 6].toFinset := by rw [fig5Net1, mkListDAG_leaves_eq]; decide
  have hL2 : fig5Net2.leaves = [4, 5, 6].toFinset := by rw [fig5Net2, mkListDAG_leaves_eq]; decide
  have hNet1 : fig5Net1.IsNetwork := by rw [fig5Net1, mkListDAG_isNetwork_iff]; decide
  have hNet2 : fig5Net2.IsNetwork := by rw [fig5Net2, mkListDAG_isNetwork_iff]; decide
  have h45_1 : fig5Net1.IsUniqueLCA 4 5 3 := by
    rw [fig5Net1, mkListDAG_isUniqueLCA_iff 7 (by decide) (by decide) (by decide)]; decide
  have hno45_2 : ¬ ∃ u, fig5Net2.IsUniqueLCA 4 5 u := by
    have hCheck : ∀ u ∈ [0, 1, 2, 4, 5, 6],
        listIsUniqueLCA [0, 1, 2, 4, 5, 6]
          [(0, 1), (0, 2), (1, 4), (1, 5), (1, 6), (2, 4), (2, 5), (2, 6)] 7 4 5 u = false := by
      decide
    rintro ⟨u, hu⟩
    have huV : u ∈ [0, 1, 2, 4, 5, 6] := List.mem_toFinset.mp hu.1.1.1.2.1
    rw [fig5Net2, mkListDAG_isUniqueLCA_iff 7 (by decide) (by decide) (by decide),
      hCheck u huV] at hu
    cases hu
  have hmem1 : (pairSet 4 4, pairSet 4 5) ∈ fig5Net1.lcaRel := by
    rw [fig5Net1, mkListDAG_pairSet_mem_lcaRel_iff 7 (by decide) hL1
      (by decide) (by decide) (by decide) (by decide)]
    decide
  have hnotmem2 : (pairSet 4 4, pairSet 4 5) ∉ fig5Net2.lcaRel := by
    rw [fig5Net2, mkListDAG_pairSet_mem_lcaRel_iff 7 (by decide) hL2
      (by decide) (by decide) (by decide) (by decide)]
    decide
  have hrel_ne : fig5Net1.lcaRel ≠ fig5Net2.lcaRel := fun h ↦ hnotmem2 (h ▸ hmem1)
  have hniso : ¬ fig5Net1.Iso fig5Net2 := fun h ↦ hrel_ne h.lcaRel_eq
  have hrel3_1 : fig5Net1.lcaRel3 = ∅ := by
    have hCheck : ∀ a ∈ [4, 5, 6], ∀ b ∈ [4, 5, 6], ∀ c ∈ [4, 5, 6],
        a ≠ b → a ≠ c → b ≠ c →
        listPairLcaRel [0, 1, 2, 3, 4, 5, 6]
          [(0, 1), (0, 2), (1, 3), (2, 3), (3, 4), (3, 5), (1, 6), (2, 6)] 7 a b a c = false := by
      decide
    refine eq_empty_iff_forall_notMem.mpr fun ⟨p, q⟩ h ↦ ?_
    rcases DAG.mem_lcaRel3.mp h with ⟨hrel, a, ha, b, hb, c, hc, hab, hac, hbc, rfl, rfl⟩
    have ha' : a ∈ [4, 5, 6] := List.mem_toFinset.mp (hL1 ▸ ha)
    have hb' : b ∈ [4, 5, 6] := List.mem_toFinset.mp (hL1 ▸ hb)
    have hc' : c ∈ [4, 5, 6] := List.mem_toFinset.mp (hL1 ▸ hc)
    rw [fig5Net1, mkListDAG_pairSet_mem_lcaRel_iff 7 (by decide) hL1 ha' hb' ha' hc',
      hCheck a ha' b hb' c hc' hab hac hbc] at hrel
    cases hrel
  have hrel3_2 : fig5Net2.lcaRel3 = ∅ := fig5Net2_lcaRel3_eq_empty hL2
  have hnot2rel1 : ¬ fig5Net1.IsTwoLCARelevant := by
    rw [fig5Net1, mkListDAG_isTwoLCARelevant_iff 7 (by decide) hL1]; decide
  have hnot2rel2 : ¬ fig5Net2.IsTwoLCARelevant := by
    rw [fig5Net2, mkListDAG_isTwoLCARelevant_iff 7 (by decide) hL2]; decide
  have hnot2_1 : ¬ fig5Net1.HasTwoLCAProperty := by
    rw [fig5Net1, mkListDAG_hasTwoLCAProperty_iff 7 (by decide) hL1]; decide
  have hnot2_2 : ¬ fig5Net2.HasTwoLCAProperty := by
    rw [fig5Net2, mkListDAG_hasTwoLCAProperty_iff 7 (by decide) hL2]; decide
  exact ⟨hL1.trans hSetEq, hL2.trans hSetEq, hNet1, hNet2, h45_1, hno45_2,
    isEncodedByRel_pair hrel_ne, hrel3_1, hrel3_2,
    fun hEnc3 ↦ hniso ((hEnc3 fig5Net1 (Or.inl rfl) fig5Net2 (Or.inr rfl)).mpr
      (hrel3_1.trans hrel3_2.symm)),
    hnot2rel1, hnot2rel2, hnot2_1, hnot2_2⟩

/-! ### 2. Figure 6: Binary and Strong-Phylogenetic Normal Networks Without the 2-LCA Property -/

/-- Network $N$ from Figure 6 (`\label{fig:binNormal}`, `encoding-figs/bin-strong-normal.pdf`):
binary (hence separated and phylogenetic) normal network on $X = \{7, 8, 9, 10\}$
(`7=a, 8=x, 9=y, 10=b, 5=h_x, 6=h_y`). -/
def fig6N : DAG ℕ :=
  mkListDAG [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]
    [(0, 1), (0, 2), (1, 3), (1, 6), (2, 5), (2, 4),
     (3, 7), (3, 5), (4, 6), (4, 10), (5, 8), (6, 9)] (by decide) (by decide)

/-- Network $N'$ from Figure 6 (`\label{fig:binNormal}`, `encoding-figs/bin-strong-normal.pdf`):
strong-phylogenetic normal network on $X = \{7, 8, 9, 10\}$ obtained by contracting $5$ and $6$. -/
def fig6N' : DAG ℕ :=
  mkListDAG [0, 1, 2, 3, 4, 7, 8, 9, 10]
    [(0, 1), (0, 2), (1, 3), (1, 9), (2, 8), (2, 4), (3, 7), (3, 8), (4, 9), (4, 10)]
    (by decide) (by decide)

/-- Figure 6 counterexample: $N$ is a binary (separated, phylogenetic)
normal network and $N'$ is a strong-phylogenetic normal network on $\{7, 8, 9, 10\}$, neither has
a unique LCA for $\{8, 9\}$ (so neither has the 2-lca-property), and $N'$ is 2-lca-relevant while
$N$ is not ($5 = h_x \notin \mathfrak{lca}_2(N)$). -/
theorem fig6_binNormal_not_twoLCAProperty :
    fig6N.IsOn {7, 8, 9, 10} ∧ fig6N'.IsOn {7, 8, 9, 10} ∧
      fig6N.IsNetwork ∧ fig6N.IsBinary ∧ fig6N.IsSeparated ∧
        fig6N.IsPhylogenetic ∧ fig6N.IsNormal ∧
      ¬ fig6N.HasUniqueLCA 8 9 ∧ ¬ fig6N.HasTwoLCAProperty ∧
      5 ∉ fig6N.lca2Verts ∧ ¬ fig6N.IsTwoLCARelevant ∧
      fig6N'.IsNetwork ∧ fig6N'.IsStrongPhylogenetic ∧ fig6N'.IsNormal ∧
      ¬ fig6N'.HasUniqueLCA 8 9 ∧ ¬ fig6N'.HasTwoLCAProperty ∧ fig6N'.IsTwoLCARelevant := by
  have hSetEq : ([7, 8, 9, 10] : List ℕ).toFinset = {7, 8, 9, 10} := by decide
  have hNL : fig6N.leaves = [7, 8, 9, 10].toFinset := by rw [fig6N, mkListDAG_leaves_eq]; decide
  have hN'L : fig6N'.leaves = [7, 8, 9, 10].toFinset := by rw [fig6N', mkListDAG_leaves_eq]; decide
  have hNNet : fig6N.IsNetwork := by rw [fig6N, mkListDAG_isNetwork_iff]; decide
  have hNBin : fig6N.IsBinary := by rw [fig6N, mkListDAG_isBinary_iff]; decide
  have hNNorm : fig6N.IsNormal :=
    ⟨by rw [fig6N, mkListDAG_isTreeChild_iff]; decide,
     by rw [fig6N, mkListDAG_isShortcutFree_iff 11 (by decide)]; decide⟩
  have hNNo89 : ¬ fig6N.HasUniqueLCA 8 9 := by
    have hCheck : ∀ u ∈ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10],
        listIsUniqueLCA [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]
          [(0, 1), (0, 2), (1, 3), (1, 6), (2, 5), (2, 4),
           (3, 7), (3, 5), (4, 6), (4, 10), (5, 8), (6, 9)] 11 8 9 u = false := by decide
    rintro ⟨u, hu⟩
    have huV : u ∈ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10] := List.mem_toFinset.mp hu.1.1.1.2.1
    rw [fig6N, mkListDAG_isUniqueLCA_iff 11 (by decide) (by decide) (by decide),
      hCheck u huV] at hu
    cases hu
  have hNNot2 : ¬ fig6N.HasTwoLCAProperty := by
    rw [fig6N, mkListDAG_hasTwoLCAProperty_iff 11 (by decide) hNL]; decide
  have h5NotLca : 5 ∉ fig6N.lca2Verts := by
    have hEq := mkListDAG_lca2Verts_eq 11 (by decide) hNL
      (ul := [0, 1, 2, 3, 4, 7, 8, 9, 10]) (by decide) (by decide)
    rw [fig6N, hEq]; decide
  have hNNot2Rel : ¬ fig6N.IsTwoLCARelevant := by
    rw [fig6N, mkListDAG_isTwoLCARelevant_iff 11 (by decide) hNL]; decide
  have hN'Net : fig6N'.IsNetwork := by rw [fig6N', mkListDAG_isNetwork_iff]; decide
  have hN'SP : fig6N'.IsStrongPhylogenetic := by
    rw [fig6N', mkListDAG_isStrongPhylogenetic_iff]; decide
  have hN'Norm : fig6N'.IsNormal :=
    ⟨by rw [fig6N', mkListDAG_isTreeChild_iff]; decide,
     by rw [fig6N', mkListDAG_isShortcutFree_iff 11 (by decide)]; decide⟩
  have hN'No89 : ¬ fig6N'.HasUniqueLCA 8 9 := by
    have hCheck : ∀ u ∈ [0, 1, 2, 3, 4, 7, 8, 9, 10],
        listIsUniqueLCA [0, 1, 2, 3, 4, 7, 8, 9, 10]
          [(0, 1), (0, 2), (1, 3), (1, 9), (2, 8), (2, 4),
           (3, 7), (3, 8), (4, 9), (4, 10)] 11 8 9 u = false := by decide
    rintro ⟨u, hu⟩
    have huV : u ∈ [0, 1, 2, 3, 4, 7, 8, 9, 10] := List.mem_toFinset.mp hu.1.1.1.2.1
    rw [fig6N', mkListDAG_isUniqueLCA_iff 11 (by decide) (by decide) (by decide),
      hCheck u huV] at hu
    cases hu
  have hN'Not2 : ¬ fig6N'.HasTwoLCAProperty := by
    rw [fig6N', mkListDAG_hasTwoLCAProperty_iff 11 (by decide) hN'L]; decide
  have hN'2Rel : fig6N'.IsTwoLCARelevant := by
    rw [fig6N', mkListDAG_isTwoLCARelevant_iff 11 (by decide) hN'L]; decide
  exact ⟨hNL.trans hSetEq, hN'L.trans hSetEq, hNNet, hNBin, hNBin.isSeparated,
    hNBin.isPhylogenetic, hNNorm, hNNo89, hNNot2, h5NotLca, hNNot2Rel,
    hN'Net, hN'SP, hN'Norm, hN'No89, hN'Not2, hN'2Rel⟩

/-! ### 3. Figure 7: Regular Networks Encoded by $\trianglelefteq^3$ vs. Strict
$\blacktriangleleft^3$ -/

/-- The 3-leaf star regular network $N$ from Figure 7 (`\label{fig:srel-3}`,
`encoding-figs/srel-3.pdf`) on $X = \{4, 5, 6\}$ (`4=a, 5=b, 6=c`) with root $0$. -/
def fig7StarNet : DAG ℕ :=
  mkListDAG [0, 4, 5, 6] [(0, 4), (0, 5), (0, 6)] (by decide) (by decide)

/-- The crown regular network $N'$ from Figure 7 (`\label{fig:srel-3}`,
`encoding-figs/srel-3.pdf`) on $X = \{4, 5, 6\}$ realizing the Hasse diagram of all non-empty
subsets of $\{4, 5, 6\}$. -/
def fig7CrownNet : DAG ℕ :=
  mkListDAG [0, 1, 2, 3, 4, 5, 6]
    [(0, 1), (0, 2), (0, 3), (1, 4), (1, 5), (2, 4), (2, 6), (3, 5), (3, 6)]
    (by decide) (by decide)

private def crownClusterMap : ℕ → Finset ℕ
  | 0 => {4, 5, 6}
  | 1 => {4, 5}
  | 2 => {4, 6}
  | 3 => {5, 6}
  | 4 => {4}
  | 5 => {5}
  | 6 => {6}
  | _ => ∅

private lemma fig7CrownNet_cluster_eq (hL : fig7CrownNet.leaves = [4, 5, 6].toFinset)
    {u : ℕ} (hu : u ∈ [0, 1, 2, 3, 4, 5, 6]) :
    fig7CrownNet.cluster u = crownClusterMap u := by
  have hSub : ∀ w ∈ [0, 1, 2, 3, 4, 5, 6], crownClusterMap w ⊆ [4, 5, 6].toFinset := by decide
  have hIff : ∀ w ∈ [0, 1, 2, 3, 4, 5, 6], ∀ x ∈ [4, 5, 6],
      ((x ∈ [4, 5, 6] ∧ x ∈ [0, 1, 2, 3, 4, 5, 6] ∧ w ∈ [0, 1, 2, 3, 4, 5, 6] ∧
          listReach [(0, 1), (0, 2), (0, 3), (1, 4), (1, 5), (2, 4), (2, 6), (3, 5), (3, 6)]
            7 w x = true) ↔
        x ∈ crownClusterMap w) := by decide
  ext x
  rw [DAG.mem_cluster, hL, List.mem_toFinset, fig7CrownNet,
    mkListDAG_anc_iff_listReach 7 (by decide)]
  by_cases hx : x ∈ [4, 5, 6]
  · exact hIff u hu x hx
  · exact ⟨fun h ↦ (hx h.1).elim, fun h ↦ (hx (List.mem_toFinset.mp (hSub u hu h))).elim⟩

private lemma fig7CrownNet_isRegular (hL : fig7CrownNet.leaves = [4, 5, 6].toFinset) :
    fig7CrownNet.IsRegular := by
  have hInj : ∀ u ∈ [0, 1, 2, 3, 4, 5, 6], ∀ v ∈ [0, 1, 2, 3, 4, 5, 6],
      crownClusterMap u = crownClusterMap v → u = v := by decide
  have hHasse : ∀ u ∈ [0, 1, 2, 3, 4, 5, 6], ∀ v ∈ [0, 1, 2, 3, 4, 5, 6],
      ((u, v) ∈ [(0, 1), (0, 2), (0, 3), (1, 4), (1, 5), (2, 4), (2, 6), (3, 5), (3, 6)] ↔
        crownClusterMap v ⊂ crownClusterMap u ∧
          ∀ w ∈ [0, 1, 2, 3, 4, 5, 6],
            crownClusterMap v ⊆ crownClusterMap w →
            crownClusterMap w ⊆ crownClusterMap u →
            crownClusterMap w = crownClusterMap u ∨ crownClusterMap w = crownClusterMap v) := by
    decide
  have hClSet : fig7CrownNet.clusters =
      ([0, 1, 2, 3, 4, 5, 6].map crownClusterMap).toFinset := by
    ext C
    simp only [DAG.mem_clusters, fig7CrownNet, mkListDAG_V, List.mem_toFinset, List.mem_map]
    exact ⟨fun ⟨u, hu, hCu⟩ ↦ ⟨u, hu, (fig7CrownNet_cluster_eq hL hu).symm.trans hCu⟩,
      fun ⟨u, hu, hCu⟩ ↦ ⟨u, hu, (fig7CrownNet_cluster_eq hL hu).trans hCu⟩⟩
  rw [DAG.isRegular_iff]
  refine ⟨fun u hu v hv hEq ↦ ?_, fun u hu v hv ↦ ?_⟩
  · have hu' : u ∈ [0, 1, 2, 3, 4, 5, 6] := List.mem_toFinset.mp hu
    have hv' : v ∈ [0, 1, 2, 3, 4, 5, 6] := List.mem_toFinset.mp hv
    rw [fig7CrownNet_cluster_eq hL hu', fig7CrownNet_cluster_eq hL hv'] at hEq
    exact hInj u hu' v hv' hEq
  · have hu' : u ∈ [0, 1, 2, 3, 4, 5, 6] := List.mem_toFinset.mp hu
    have hv' : v ∈ [0, 1, 2, 3, 4, 5, 6] := List.mem_toFinset.mp hv
    have huC : crownClusterMap u ∈ ([0, 1, 2, 3, 4, 5, 6].map crownClusterMap).toFinset :=
      List.mem_toFinset.mpr (List.mem_map_of_mem hu')
    have hvC : crownClusterMap v ∈ ([0, 1, 2, 3, 4, 5, 6].map crownClusterMap).toFinset :=
      List.mem_toFinset.mpr (List.mem_map_of_mem hv')
    rw [fig7CrownNet_cluster_eq hL hu', fig7CrownNet_cluster_eq hL hv', hClSet,
      mem_subsetHasseArcs, and_iff_right huC, and_iff_right hvC]
    simp only [fig7CrownNet, mkListDAG_E, List.mem_toFinset, List.mem_map, forall_exists_index,
      and_imp, forall_apply_eq_imp_iff₂]
    exact hHasse u hu' v hv'

/-- Figure 7 counterexample: $N$ (`fig7StarNet`) and $N'$ (`fig7CrownNet`)
are non-isomorphic regular networks on $X = \{4, 5, 6\}$ that both have the 2-lca-property, with
$\trianglelefteq_N^3 = \{(45, 46), (45, 56), (46, 45), (46, 56), (56, 45), (56, 46)\} \neq
\emptyset = \trianglelefteq_{N'}^3$, so $\{N, N'\}$ is encoded by $\trianglelefteq^3$, whereas
$\blacktriangleleft_N^3 = \emptyset = \blacktriangleleft_{N'}^3$ so $\{N, N'\}$ is not encoded by
$\blacktriangleleft^3$. -/
theorem fig7_encodedByRel3_not_strictRel3 :
    fig7StarNet.IsOn {4, 5, 6} ∧ fig7CrownNet.IsOn {4, 5, 6} ∧
      fig7StarNet.IsNetwork ∧ fig7StarNet.IsRegular ∧
      fig7CrownNet.IsNetwork ∧ fig7CrownNet.IsRegular ∧
      fig7StarNet.HasTwoLCAProperty ∧ fig7CrownNet.HasTwoLCAProperty ∧
      fig7StarNet.lcaRel3 =
        {(pairSet 4 5, pairSet 4 6), (pairSet 4 5, pairSet 5 6),
         (pairSet 4 6, pairSet 4 5), (pairSet 4 6, pairSet 5 6),
         (pairSet 5 6, pairSet 4 5), (pairSet 5 6, pairSet 4 6)} ∧
      fig7CrownNet.lcaRel3 = ∅ ∧
      IsEncodedByRel3 ({fig7StarNet, fig7CrownNet} : Set (DAG ℕ)) ∧
      fig7StarNet.strictLcaRel3 = ∅ ∧ fig7CrownNet.strictLcaRel3 = ∅ ∧
      ¬ IsEncodedByStrictRel3 ({fig7StarNet, fig7CrownNet} : Set (DAG ℕ)) := by
  have hSetEq : ([4, 5, 6] : List ℕ).toFinset = {4, 5, 6} := by decide
  have hL1 : fig7StarNet.leaves = [4, 5, 6].toFinset := by
    rw [fig7StarNet, mkListDAG_leaves_eq]; decide
  have hL2 : fig7CrownNet.leaves = [4, 5, 6].toFinset := by
    rw [fig7CrownNet, mkListDAG_leaves_eq]; decide
  have hNet1 : fig7StarNet.IsNetwork := by rw [fig7StarNet, mkListDAG_isNetwork_iff]; decide
  have hSF1 : fig7StarNet.IsShortcutFree := by
    rw [fig7StarNet, mkListDAG_isShortcutFree_iff 7 (by decide)]; decide
  have h2Rel1 : fig7StarNet.IsTwoLCARelevant := by
    rw [fig7StarNet, mkListDAG_isTwoLCARelevant_iff 7 (by decide) hL1]; decide
  have hReg1 : fig7StarNet.IsRegular :=
    fig7StarNet.isRegular_of_isShortcutFree_of_isTwoLCARelevant hSF1 h2Rel1
  have hNet2 : fig7CrownNet.IsNetwork := by rw [fig7CrownNet, mkListDAG_isNetwork_iff]; decide
  have hReg2 : fig7CrownNet.IsRegular := fig7CrownNet_isRegular hL2
  have h2_1 : fig7StarNet.HasTwoLCAProperty := by
    rw [fig7StarNet, mkListDAG_hasTwoLCAProperty_iff 7 (by decide) hL1]; decide
  have h2_2 : fig7CrownNet.HasTwoLCAProperty := by
    rw [fig7CrownNet, mkListDAG_hasTwoLCAProperty_iff 7 (by decide) hL2]; decide
  have hStarRel3 : fig7StarNet.lcaRel3 =
      {(pairSet 4 5, pairSet 4 6), (pairSet 4 5, pairSet 5 6),
       (pairSet 4 6, pairSet 4 5), (pairSet 4 6, pairSet 5 6),
       (pairSet 5 6, pairSet 4 5), (pairSet 5 6, pairSet 4 6)} := by
    have hAllRel : ∀ a ∈ [4, 5, 6], ∀ b ∈ [4, 5, 6], ∀ c ∈ [4, 5, 6],
        a ≠ b → a ≠ c → b ≠ c →
        listPairLcaRel [0, 4, 5, 6] [(0, 4), (0, 5), (0, 6)] 7 a b a c = true := by decide
    have hSix : ∀ a ∈ [4, 5, 6], ∀ b ∈ [4, 5, 6], ∀ c ∈ [4, 5, 6],
        a ≠ b → a ≠ c → b ≠ c →
        (({a, b} : Finset ℕ), ({a, c} : Finset ℕ)) ∈
          ({({4, 5}, {4, 6}), ({4, 5}, {5, 6}),
            ({4, 6}, {4, 5}), ({4, 6}, {5, 6}),
            ({5, 6}, {4, 5}), ({5, 6}, {4, 6})} :
            Finset (Finset ℕ × Finset ℕ)) := by decide
    have hRev : ∀ pq ∈
        ({({4, 5}, {4, 6}), ({4, 5}, {5, 6}),
          ({4, 6}, {4, 5}), ({4, 6}, {5, 6}),
          ({5, 6}, {4, 5}), ({5, 6}, {4, 6})} :
          Finset (Finset ℕ × Finset ℕ)),
        ∃ a ∈ [4, 5, 6], ∃ b ∈ [4, 5, 6], ∃ c ∈ [4, 5, 6],
          a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ pq = (({a, b} : Finset ℕ), ({a, c} : Finset ℕ)) := by decide
    ext pq
    simp only [pairSet_def]
    constructor
    · intro h
      rcases DAG.mem_lcaRel3.mp h with ⟨_, a, ha, b, hb, c, hc, hab, hac, hbc, hp, hq⟩
      have ha' : a ∈ [4, 5, 6] := List.mem_toFinset.mp (hL1 ▸ ha)
      have hb' : b ∈ [4, 5, 6] := List.mem_toFinset.mp (hL1 ▸ hb)
      have hc' : c ∈ [4, 5, 6] := List.mem_toFinset.mp (hL1 ▸ hc)
      rcases pq with ⟨p, q⟩
      subst hp; subst hq
      simpa only [pairSet_def] using hSix a ha' b hb' c hc' hab hac hbc
    · intro hpq
      rcases hRev pq hpq with ⟨a, ha, b, hb, c, hc, hab, hac, hbc, rfl⟩
      have hrel : (pairSet a b, pairSet a c) ∈ fig7StarNet.lcaRel :=
        (mkListDAG_pairSet_mem_lcaRel_iff 7 (by decide) hL1 ha hb ha hc).mpr
          (hAllRel a ha b hb c hc hab hac hbc)
      simpa only [pairSet_def] using
        DAG.mem_lcaRel3.mpr ⟨hrel, a, hL1.symm ▸ List.mem_toFinset.mpr ha,
          b, hL1.symm ▸ List.mem_toFinset.mpr hb, c, hL1.symm ▸ List.mem_toFinset.mpr hc,
          hab, hac, hbc, rfl, rfl⟩
  have hmem3 : (pairSet 4 5, pairSet 4 6) ∈ fig7StarNet.lcaRel3 := by
    rw [hStarRel3]; simp only [pairSet_def]; decide
  have hrel3_2 : fig7CrownNet.lcaRel3 = ∅ := by
    have hCheck : ∀ a ∈ [4, 5, 6], ∀ b ∈ [4, 5, 6], ∀ c ∈ [4, 5, 6],
        a ≠ b → a ≠ c → b ≠ c →
        listPairLcaRel [0, 1, 2, 3, 4, 5, 6]
          [(0, 1), (0, 2), (0, 3), (1, 4), (1, 5), (2, 4), (2, 6), (3, 5), (3, 6)]
          7 a b a c = false := by decide
    refine eq_empty_iff_forall_notMem.mpr fun ⟨p, q⟩ h ↦ ?_
    rcases DAG.mem_lcaRel3.mp h with ⟨hrel, a, ha, b, hb, c, hc, hab, hac, hbc, rfl, rfl⟩
    have ha' : a ∈ [4, 5, 6] := List.mem_toFinset.mp (hL2 ▸ ha)
    have hb' : b ∈ [4, 5, 6] := List.mem_toFinset.mp (hL2 ▸ hb)
    have hc' : c ∈ [4, 5, 6] := List.mem_toFinset.mp (hL2 ▸ hc)
    rw [fig7CrownNet, mkListDAG_pairSet_mem_lcaRel_iff 7 (by decide) hL2 ha' hb' ha' hc',
      hCheck a ha' b hb' c hc' hab hac hbc] at hrel
    cases hrel
  have hs3_1 : fig7StarNet.strictLcaRel3 = ∅ := by
    have hCheck : ∀ a ∈ [4, 5, 6], ∀ b ∈ [4, 5, 6], ∀ c ∈ [4, 5, 6],
        ∀ u ∈ [0, 4, 5, 6], ∀ v ∈ [0, 4, 5, 6],
        a ≠ b → a ≠ c → u ≠ v →
        !(listIsUniqueLCA [0, 4, 5, 6] [(0, 4), (0, 5), (0, 6)] 7 a b u &&
          listIsUniqueLCA [0, 4, 5, 6] [(0, 4), (0, 5), (0, 6)] 7 a c v) = true := by decide
    refine eq_empty_iff_forall_notMem.mpr fun ⟨p, q⟩ h ↦ ?_
    rcases DAG.mem_strictLcaRel3.mp h with ⟨hstr, a, ha, b, hb, c, hc, hab, hac, _, rfl, rfl⟩
    rcases DAG.mem_strictLcaRel.mp hstr with ⟨_, _, u, v, hu, hv, huv⟩
    rw [DAG.isSetUniqueLCA_pairSet_iff] at hu hv
    have ha' : a ∈ [0, 4, 5, 6] := List.mem_toFinset.mp (fig7StarNet.leaves_subset_V ha)
    have hb' : b ∈ [0, 4, 5, 6] := List.mem_toFinset.mp (fig7StarNet.leaves_subset_V hb)
    have hc' : c ∈ [0, 4, 5, 6] := List.mem_toFinset.mp (fig7StarNet.leaves_subset_V hc)
    have haL' : a ∈ [4, 5, 6] := List.mem_toFinset.mp (hL1 ▸ ha)
    have hbL' : b ∈ [4, 5, 6] := List.mem_toFinset.mp (hL1 ▸ hb)
    have hcL' : c ∈ [4, 5, 6] := List.mem_toFinset.mp (hL1 ▸ hc)
    have hu' := (mkListDAG_isUniqueLCA_iff 7 (by decide) ha' hb').mp hu
    have hv' := (mkListDAG_isUniqueLCA_iff 7 (by decide) ha' hc').mp hv
    have huV : u ∈ [0, 4, 5, 6] := List.mem_toFinset.mp huv.1.1
    have hvV : v ∈ [0, 4, 5, 6] := List.mem_toFinset.mp huv.1.2.1
    have hfalse := hCheck a haL' b hbL' c hcL' u huV v hvV hab hac huv.2
    rw [hu', hv'] at hfalse
    cases hfalse
  have hs3_2 : fig7CrownNet.strictLcaRel3 = ∅ := by
    refine eq_empty_iff_forall_notMem.mpr fun ⟨p, q⟩ h ↦ ?_
    rcases DAG.mem_strictLcaRel3.mp h with ⟨hstr, a, ha, b, hb, c, hc, hab, hac, hbc, rfl, rfl⟩
    have hrel3 : (pairSet a b, pairSet a c) ∈ fig7CrownNet.lcaRel3 :=
      DAG.mem_lcaRel3.mpr ⟨(DAG.mem_strictLcaRel_iff_mem_lcaRel_not_symm.mp hstr).1,
        a, ha, b, hb, c, hc, hab, hac, hbc, rfl, rfl⟩
    exact notMem_empty _ (hrel3_2 ▸ hrel3)
  have hrel3_ne : fig7StarNet.lcaRel3 ≠ fig7CrownNet.lcaRel3 :=
    fun h ↦ notMem_empty _ (hrel3_2 ▸ h ▸ hmem3)
  have hniso : ¬ fig7StarNet.Iso fig7CrownNet := fun h ↦ hrel3_ne h.lcaRel3_eq
  exact ⟨hL1.trans hSetEq, hL2.trans hSetEq, hNet1, hReg1, hNet2, hReg2, h2_1, h2_2,
    hStarRel3, hrel3_2, isEncodedByRel3_pair hrel3_ne, hs3_1, hs3_2, fun hEncS3 ↦
      hniso ((hEncS3 fig7StarNet (Or.inl rfl) fig7CrownNet (Or.inr rfl)).mpr
        (hs3_1.trans hs3_2.symm))⟩

end TripleCounterexamples

end Papers.arxiv_2606_16963
