module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wankai He, Chengjie Yu, "Faber-Krahn
   inequalities for first Dirichlet eigenvalues of combinatorial $p$-Laplacian on graphs with
   boundary", arXiv:2603.20814, https://arxiv.org/abs/2603.20814. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SpectralGraph.DirichletPLaplacian
public import PaperLib.Combinatorics.SpectralGraph.DirichletPSpectrum
public import Papers.arxiv_2603_20814.Tadpole
public import Papers.arxiv_2603_20814.TadpoleSpectrum

import PaperLib.Combinatorics.SimpleGraph.GallaiTree
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.SimpleGraph.Walk.Maps
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Combinatorics.SimpleGraph.PathGraph

/-!
# Faber-Krahn Inequalities for First Combinatorial Dirichlet $p$-Eigenvalues

This module formalizes the `p > 1` and normalized-Laplacian Faber-Krahn inequalities of He and Yu
(`arXiv:2603.20814`) on finite connected graphs with nonempty boundary (the `p = 1` sharp Cheeger
theorems and `C_n` counterexample are formalized in `Papers.arxiv_2603_20814.OneLaplacian`):

1. `thm_FK_V` (`Theorem \ref{thm-FK-V}`): vertex-count Faber-Krahn inequality (`|V(G)| = n ≥ 4`,
   `p > 1`), with rigidity `G ≃g tadpoleGraph n 3`.
2. `thm_FK_E` (`Theorem \ref{thm-FK-E}`): edge-count Faber-Krahn inequality (`|E(G)| = n ≥ 4`,
   `p > 1`), with rigidity `G ≃g tadpoleGraph n 3`.
3. `thm_KU` (`Theorem \ref{thm-KU}`): Katsuda-Urakawa normalized Laplacian Faber-Krahn inequality
   (`|E(G)| = n ≥ 4`), proved via the same graph-surgery framework.
4. `nonvacuity_tadpoleGraph_four_three`: unconditional non-degenerate joint-hypothesis witness on
   `tadpoleGraph 4 3`.
-/

public section

namespace Papers.arxiv_2603_20814

open SimpleGraph

/-! ### 1. Structural Graph, Degree, and Shortest-Walk Helpers -/

section StructuralHelpers

private lemma abs_rpow_le_of_nonneg' {x y p : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (hp : 0 ≤ p) :
    |x| ^ p ≤ |y| ^ p := by
  rw [abs_of_nonneg hx, abs_of_nonneg (hx.trans hxy)]
  exact Real.rpow_le_rpow hx hxy hp

private lemma abs_rpow_mul_pos_iff' (p x : ℝ) : 0 < |x| ^ (p - 2) * x ↔ 0 < x := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · have hneg : |x| ^ (p - 2) * x < 0 :=
      mul_neg_of_pos_of_neg (Real.rpow_pos_of_pos (abs_pos.mpr hx.ne) (p - 2)) hx
    exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  · simp
  · exact ⟨fun _ ↦ hx, fun _ ↦
      mul_pos (Real.rpow_pos_of_pos (abs_pos.mpr hx.ne') (p - 2)) hx⟩

private lemma nonneg_of_dirichletSpace_of_interior_pos' {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {f : V → ℝ}
    (hf_mem : f ∈ G.dirichletSpace) (hf_pos : ∀ x ∈ G.dirichletInterior, 0 < f x) (x : V) :
    0 ≤ f x := by
  by_cases hxB : x ∈ G.dirichletBoundary
  · rw [hf_mem x hxB]
  · exact (hf_pos x (by rw [mem_dirichletInterior_iff]; rwa [mem_dirichletBoundary_iff] at hxB)).le

private lemma first_lt_of_pEdgeEnergy {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]
    {μ₁ : V₁ → ℝ} {μ₂ : V₂ → ℝ} (hμ₁_nn : ∀ x, 0 ≤ μ₁ x)
    (hμ₂ : ∀ x ∈ G₂.dirichletInterior, 0 < μ₂ x) {p : ℝ} (hp_pos : 0 < p) {f₂ : V₂ → ℝ}
    {f' : V₁ → ℝ} (heig₂ : G₂.IsDirichletPEigenpair μ₂ p (G₂.firstDirichletPEigenvalue μ₂ p) f₂)
    (hf'_mem : f' ∈ G₁.dirichletSpace) (hf'_ne : f' ≠ 0)
    (hN_le : pVertexNormPow μ₂ p f₂ ≤ pVertexNormPow μ₁ p f')
    (hE : G₁.pEdgeEnergy p f' < G₂.pEdgeEnergy p f₂ ∨
      (G₁.pEdgeEnergy p f' ≤ G₂.pEdgeEnergy p f₂ ∧
        G₁.pRayleigh μ₁ p f' ≠ G₁.firstDirichletPEigenvalue μ₁ p)) :
    G₁.firstDirichletPEigenvalue μ₁ p < G₂.firstDirichletPEigenvalue μ₂ p := by
  have hN₂_pos : 0 < pVertexNormPow μ₂ p f₂ :=
    pVertexNormPow_pos_of_mem_dirichletSpace hμ₂ hp_pos.ne' heig₂.1 heig₂.2.1
  have hfirst_le := G₁.firstDirichletPEigenvalue_le_pRayleigh hμ₁_nn p hf'_mem hf'_ne
  have hR1 : G₁.pEdgeEnergy p f' / pVertexNormPow μ₁ p f' ≤
      G₁.pEdgeEnergy p f' / pVertexNormPow μ₂ p f₂ :=
    div_le_div_of_nonneg_left (G₁.pEdgeEnergy_nonneg p f') hN₂_pos hN_le
  rw [← heig₂.pRayleigh_eq hp_pos hμ₂, pRayleigh_def]
  rcases hE with hlt | ⟨hle, hne⟩
  · exact hfirst_le.trans_lt (hR1.trans_lt (div_lt_div_of_pos_right hlt hN₂_pos))
  · exact (lt_of_le_of_ne hfirst_le hne.symm).trans_le
      (hR1.trans (div_le_div_of_nonneg_right hle hN₂_pos.le))

private lemma connected_card_le_card_edgeFinset_add_one {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hConn : G.Connected) :
    Fintype.card V ≤ G.edgeFinset.card + 1 := by
  classical
  obtain ⟨T, hTG, hT⟩ := hConn.exists_isTree_le
  have hsub : T.edgeFinset ⊆ G.edgeFinset := fun e he ↦ by
    induction e using Sym2.ind with | _ x y => exact mem_edgeFinset.mpr (hTG (mem_edgeFinset.mp he))
  have hle : T.edgeFinset.card + 1 ≤ G.edgeFinset.card + 1 :=
    Nat.add_le_add_right (Finset.card_le_card hsub) 1
  exact hT.card_edgeFinset.symm.trans_le hle

private lemma four_le_card_of_four_le_edgeFinset {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hB : (G.dirichletBoundary).Nonempty) (hE : 4 ≤ G.edgeFinset.card) :
    4 ≤ Fintype.card V := by
  classical
  obtain ⟨b, hb⟩ := hB
  have hbdeg : G.degree b = 1 := isPendant_iff.mp (mem_dirichletBoundary_iff.mp hb)
  have hsum := G.sum_degrees_eq_twice_card_edges
  have hsplit : ∑ v : V, G.degree v = G.degree b + ∑ v ∈ Finset.univ.erase b, G.degree v := by
    rw [add_comm, Finset.sum_erase_add _ _ (Finset.mem_univ b)]
  have hle : ∑ v ∈ Finset.univ.erase b, G.degree v ≤
      ∑ _v ∈ Finset.univ.erase b, (Fintype.card V - 1) :=
    Finset.sum_le_sum fun v _ ↦ by have := G.degree_lt_card_verts v; omega
  rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ b), Finset.card_univ,
    smul_eq_mul] at hle
  by_contra hlt
  have hmul : (Fintype.card V - 1) * (Fintype.card V - 1) ≤ 2 * 2 :=
    Nat.mul_le_mul (by omega) (by omega)
  omega

private lemma dirichletInterior_nonempty_of_four_le_card {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hConn : G.Connected)
    (hcard : 4 ≤ Fintype.card V) : (G.dirichletInterior).Nonempty := by
  by_contra h
  rw [Finset.not_nonempty_iff_eq_empty] at h
  have hpart := G.card_dirichletBoundary_add_card_dirichletInterior
  rw [h, Finset.card_empty, add_zero] at hpart
  have hdegB : ∑ x ∈ G.dirichletBoundary, G.degree x = G.dirichletBoundary.card := by
    calc ∑ x ∈ G.dirichletBoundary, G.degree x
        = ∑ _x ∈ G.dirichletBoundary, 1 :=
          Finset.sum_congr rfl fun x hx ↦ isPendant_iff.mp (mem_dirichletBoundary_iff.mp hx)
      _ = G.dirichletBoundary.card := by simp
  have hsum := G.sum_degrees_eq_twice_card_edges
  rw [← Finset.eq_univ_of_card G.dirichletBoundary hpart, hdegB, hpart] at hsum
  have hle := connected_card_le_card_edgeFinset_add_one hConn
  omega

private lemma card_dirichletInterior_le_sub_one_of_card {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hB : (G.dirichletBoundary).Nonempty)
    {n : ℕ} (hcard : Fintype.card V = n) : G.dirichletInterior.card ≤ n - 1 := by
  have := G.card_dirichletBoundary_add_card_dirichletInterior; have := hB.card_pos; omega

private lemma shortest_walk_getVert_inj {V : Type*} {G : SimpleGraph V} {u v : V}
    {w : G.Walk u v} (hw : w.length = G.dist u v) {r s : ℕ}
    (hr : r ≤ w.length) (hs : s ≤ w.length) (heq : w.getVert r = w.getVert s) : r = s := by
  have hle : ∀ a b : ℕ, a ≤ w.length → b ≤ w.length → w.getVert a = w.getVert b → a ≤ b := by
    intro a b ha hb hab
    have hdist := G.dist_le (((w.take b).copy rfl hab.symm).append (w.drop a))
    rw [Walk.length_append, Walk.length_copy, Walk.take_length, Walk.drop_length,
      min_eq_left hb, ← hw] at hdist
    omega
  exact le_antisymm (hle r s hr hs heq) (hle s r hs hr heq.symm)

private lemma shortest_walk_adj_iff {V : Type*} {G : SimpleGraph V} {u v : V}
    {w : G.Walk u v} (hw : w.length = G.dist u v) {r s : ℕ}
    (hr : r ≤ w.length) (hs : s ≤ w.length) :
    G.Adj (w.getVert r) (w.getVert s) ↔ r + 1 = s ∨ s + 1 = r := by
  have haux : ∀ a b : ℕ, a ≤ w.length → b ≤ w.length → a ≤ b →
      G.Adj (w.getVert a) (w.getVert b) → a + 1 = b := fun a b ha hb hab hadj ↦ by
    have hne : a ≠ b := fun h ↦ by subst h; exact G.loopless.irrefl _ hadj
    have hdist := G.dist_le ((w.take a).append ((Walk.cons hadj .nil).append (w.drop b)))
    simp only [Walk.length_append, Walk.length_cons, Walk.length_nil,
      Walk.take_length, Walk.drop_length, min_eq_left ha, ← hw] at hdist
    omega
  constructor
  · intro hadj
    rcases le_total r s with hrs | hsr
    · exact Or.inl (haux r s hr hs hrs hadj)
    · exact Or.inr (haux s r hs hr hsr hadj.symm)
  · rintro (rfl | rfl)
    · exact w.adj_getVert_succ (by omega)
    · exact (w.adj_getVert_succ (by omega)).symm

private lemma shortest_walk_getVert_mem_dirichletInterior {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {b m : V} {w : G.Walk b m}
    (hw : w.length = G.dist b m) (hmI : m ∈ G.dirichletInterior) {r : ℕ}
    (hr1 : 1 ≤ r) (hrw : r ≤ w.length) : w.getVert r ∈ G.dirichletInterior := by
  classical
  rcases eq_or_lt_of_le hrw with rfl | hlt
  · simpa [Walk.getVert_length] using hmI
  · rw [mem_dirichletInterior_iff, isPendant_iff]
    intro hdeg1
    have hne : w.getVert (r - 1) ≠ w.getVert (r + 1) := fun h ↦ by
      have := shortest_walk_getVert_inj hw (by omega) (by omega) h; omega
    have hsub : ({w.getVert (r - 1), w.getVert (r + 1)} : Finset V) ⊆
        G.neighborFinset (w.getVert r) := fun y hy ↦ by
      rcases Finset.mem_insert.mp hy with rfl | hy'
      · exact (mem_neighborFinset G _ _).mpr
          ((shortest_walk_adj_iff hw (by omega) hrw).mpr (Or.inl (by omega))).symm
      · rw [Finset.mem_singleton.mp hy', mem_neighborFinset]
        exact (shortest_walk_adj_iff hw hrw (by omega)).mpr (Or.inl rfl)
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_pair hne, card_neighborFinset_eq_degree, hdeg1] at hcard; omega

private lemma exists_not_mem_support_adj_end_of_two_le_degree {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {b m : V} {w : G.Walk b m}
    (hw : w.length = G.dist b m) (hw1 : 1 ≤ w.length) (hdeg : 2 ≤ G.degree m) :
    ∃ v₁ : V, v₁ ∉ w.support ∧ G.Adj m v₁ := by
  classical
  have hne : ((G.neighborFinset m).erase (w.getVert (w.length - 1))).Nonempty := by
    rw [← Finset.card_pos]
    have hle := Finset.pred_card_le_card_erase (s := G.neighborFinset m)
      (a := w.getVert (w.length - 1))
    rw [card_neighborFinset_eq_degree] at hle; omega
  obtain ⟨v₁, hv₁⟩ := hne
  rw [Finset.mem_erase, mem_neighborFinset] at hv₁
  refine ⟨v₁, fun hmem ↦ ?_, hv₁.2⟩
  obtain ⟨r, hr_eq, hr_le⟩ := Walk.mem_support_iff_exists_getVert.mp hmem
  have hadj : G.Adj (w.getVert w.length) (w.getVert r) := by
    simpa [Walk.getVert_length, hr_eq] using hv₁.2
  have hstep := (shortest_walk_adj_iff hw le_rfl hr_le).mp hadj
  exact hv₁.1 (by rw [show w.length - 1 = r from by omega]; exact hr_eq.symm)

private lemma two_mul_card_dirichletInterior_add_one_le {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hConn : G.Connected) (hV : 2 ≤ Fintype.card V)
    {u₀ : V} (hu₀ : 3 ≤ G.degree u₀) :
    2 * G.dirichletInterior.card + 1 ≤ ∑ x ∈ G.dirichletInterior, G.degree x := by
  classical
  have hu₀I : u₀ ∈ G.dirichletInterior := by
    rw [mem_dirichletInterior_iff, isPendant_iff]; omega
  have hsplit := Finset.add_sum_erase G.dirichletInterior (fun x ↦ G.degree x) hu₀I
  have hrest : 2 * (G.dirichletInterior.card - 1) ≤
      ∑ x ∈ G.dirichletInterior.erase u₀, G.degree x := by
    calc 2 * (G.dirichletInterior.card - 1)
        = ∑ _x ∈ G.dirichletInterior.erase u₀, 2 := by
          rw [Finset.sum_const, Finset.card_erase_of_mem hu₀I, smul_eq_mul, mul_comm]
      _ ≤ ∑ x ∈ G.dirichletInterior.erase u₀, G.degree x :=
          Finset.sum_le_sum fun x hx ↦
            two_le_degree_of_mem_dirichletInterior hConn hV (Finset.mem_of_mem_erase hx)
  have hcard1 : 1 ≤ G.dirichletInterior.card := Finset.card_pos.mpr ⟨u₀, hu₀I⟩
  omega

private lemma nonempty_iso_pathGraph_of_edgeFinset_of_degree_le_two {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hConn : G.Connected)
    (hB : (G.dirichletBoundary).Nonempty) {n : ℕ} (hn : 4 ≤ n)
    (hcardE : G.edgeFinset.card = n) (hdeg : ∀ x : V, G.degree x ≤ 2) :
    Nonempty (G ≃g pathGraph (n + 1)) := by
  have hV4 := four_le_card_of_four_le_edgeFinset hB (by omega : 4 ≤ G.edgeFinset.card)
  have hV_le := connected_card_le_card_edgeFinset_add_one hConn
  have hdeg_int : ∑ x ∈ G.dirichletInterior, G.degree x = 2 * G.dirichletInterior.card := by
    calc ∑ x ∈ G.dirichletInterior, G.degree x
        = ∑ _x ∈ G.dirichletInterior, 2 := Finset.sum_congr rfl fun x hx ↦ le_antisymm
          (hdeg x) (two_le_degree_of_mem_dirichletInterior hConn (by omega) hx)
      _ = 2 * G.dirichletInterior.card := by simp [mul_comm]
  have hsub := G.two_mul_card_edgeFinset_sub_boundary
  have hpart := G.card_dirichletBoundary_add_card_dirichletInterior
  have hBeven : 2 ∣ G.dirichletBoundary.card := ⟨n - G.dirichletInterior.card, by omega⟩
  have hB1 := hB.card_pos
  have hB2 : 2 ≤ G.dirichletBoundary.card := by rcases hBeven with ⟨k, hk⟩; omega
  have hV_eq : Fintype.card V = n + 1 := by omega
  have htree : G.IsTree := by
    rw [isTree_iff_connected_and_card, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
      ← G.edgeFinset_card, hcardE, hV_eq]
    exact ⟨hConn, rfl⟩
  exact hV_eq ▸ htree.nonempty_iso_pathGraph_of_degree_le_two hdeg

private lemma card_dirichletInterior_le_of_exists_three_le_degree {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hConn : G.Connected)
    (hB : (G.dirichletBoundary).Nonempty) {n : ℕ} (hn : 4 ≤ n)
    (hcardE : G.edgeFinset.card = n) (h3 : ∃ u₀ : V, 3 ≤ G.degree u₀) :
    G.dirichletInterior.card ≤ n - 1 ∧
      (2 ≤ G.dirichletBoundary.card → G.dirichletInterior.card ≤ n - 2) := by
  classical
  have hV4 := four_le_card_of_four_le_edgeFinset hB (by omega : 4 ≤ G.edgeFinset.card)
  obtain ⟨u₀, hu₀⟩ := h3
  have hdeg_ge := two_mul_card_dirichletInterior_add_one_le hConn (by omega) hu₀
  have hsub := G.two_mul_card_edgeFinset_sub_boundary
  have hB1 := hB.card_pos
  exact ⟨by omega, fun hB2 ↦ by omega⟩

private lemma shortest_walk_length_le_sub_two_of_edgeFinset {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hConn : G.Connected)
    (hB : (G.dirichletBoundary).Nonempty) {n : ℕ} (hn : 4 ≤ n)
    (hcardE : G.edgeFinset.card = n) (h3 : ∃ u₀ : V, 3 ≤ G.degree u₀)
    {b m v₁ : V} (hb : b ∈ G.dirichletBoundary) (hmI : m ∈ G.dirichletInterior)
    {w : G.Walk b m} (hw : w.length = G.dist b m) (hv₁_not : v₁ ∉ w.support)
    (_hm_adj : G.Adj m v₁) : w.length ≤ n - 2 := by
  classical
  obtain ⟨hInt1, hInt2⟩ :=
    card_dirichletInterior_le_of_exists_three_le_degree hConn hB hn hcardE h3
  by_cases hw0 : w.length = 0
  · omega
  let S : Finset V := Finset.univ.image fun r : Fin w.length ↦ w.getVert (r.1 + 1)
  have hS_sub : S ⊆ G.dirichletInterior := fun x hx ↦ by
    obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hx
    exact shortest_walk_getVert_mem_dirichletInterior hw hmI (by omega) (by omega)
  have hS_card : S.card = w.length := by
    rw [Finset.card_image_of_injective _ (fun r s h ↦
        Fin.ext (by have := shortest_walk_getVert_inj hw (by omega) (by omega) h; omega)),
      Finset.card_univ, Fintype.card_fin]
  by_cases hv₁I : v₁ ∈ G.dirichletInterior
  · have hv₁_not_S : v₁ ∉ S := fun h ↦ by
      obtain ⟨r, _, hr⟩ := Finset.mem_image.mp h; exact hv₁_not (hr ▸ w.getVert_mem_support _)
    have hle := Finset.card_le_card (Finset.insert_subset_iff.mpr ⟨hv₁I, hS_sub⟩)
    rw [Finset.card_insert_of_notMem hv₁_not_S, hS_card] at hle; omega
  · have hv₁B : v₁ ∈ G.dirichletBoundary := by
      rw [mem_dirichletBoundary_iff]; rwa [mem_dirichletInterior_iff, not_not] at hv₁I
    have hbv₁ : b ≠ v₁ := fun h ↦ hv₁_not (h ▸ Walk.start_mem_support w)
    have hBsub : ({b, v₁} : Finset V) ⊆ G.dirichletBoundary :=
      Finset.insert_subset_iff.mpr ⟨hb, Finset.singleton_subset_iff.mpr hv₁B⟩
    have hB2 : 2 ≤ G.dirichletBoundary.card := by
      simpa [Finset.card_pair hbv₁] using Finset.card_le_card hBsub
    exact (hS_card ▸ Finset.card_le_card hS_sub).trans (hInt2 hB2)

private lemma sum_fin_split_head' (n k m : ℕ) (hkm : k + m = n) (φ : Fin n → ℝ) :
    (∑ i : Fin n, φ i) =
      (∑ i : Fin k, φ ⟨i.1, by omega⟩) + ∑ i : Fin m, φ ⟨k + i.1, by omega⟩ := by
  subst hkm
  rw [Fin.sum_univ_add]
  exact congrArg₂ (· + ·) (Finset.sum_congr rfl fun i _ ↦ congrArg φ (Fin.ext (by simp)))
    (Finset.sum_congr rfl fun i _ ↦ congrArg φ (Fin.ext (by simp)))

end StructuralHelpers

/-! ### 2. Unified `d ≤ n - 3` (`i ≥ 3`) Surgery Reduction to `T_{n,3}` -/

section WalkLeSubThree

private lemma pEdgeEnergy_shortest_walk_le {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {b m : V} (w : G.Walk b m) (hw : w.length = G.dist b m)
    {n : ℕ} (hn : 4 ≤ n) (hw1 : 1 ≤ w.length) (hw3 : w.length ≤ n - 3)
    {p : ℝ} (hp : 0 < p) (f : V → ℝ) :
    (tadpoleGraph n 3).pEdgeEnergy p
        (fun k : Fin n ↦ if k.1 < n - w.length - 1 then f m else f (w.getVert (n - 1 - k.1))) ≤
      G.pEdgeEnergy p f := by
  classical
  let d : ℕ := w.length
  let i : ℕ := n - d
  have hi3 : 3 ≤ i := by omega
  let f' : Fin n → ℝ := fun k ↦ if k.1 < i - 1 then f m else f (w.getVert (n - 1 - k.1))
  have hf'_le (k : Fin n) (hk : k.1 ≤ i - 1) : f' k = f m := by
    dsimp only [f']; split_ifs with h
    · rfl
    · rw [show n - 1 - k.1 = d from by omega, Walk.getVert_length]
  have hf'_ge {k : Fin n} (hk : i - 1 ≤ k.1) : f' k = f (w.getVert (n - 1 - k.1)) :=
    ite_eq_right (by omega)
  rw [pEdgeEnergy_def, sum_edgeFinset_tadpoleGraph (by omega : 3 ≤ 3) (by omega : 3 < n)
    (fun x y ↦ |f' x - f' y| ^ p) fun x y ↦ by rw [abs_sub_comm]]
  have hneck0 : |f' ⟨0, by omega⟩ - f' ⟨3 - 1, by omega⟩| ^ p = 0 := by
    rw [hf'_le ⟨0, by omega⟩ (by dsimp only; omega),
      hf'_le ⟨3 - 1, by omega⟩ (by dsimp only; omega), sub_self, abs_zero, Real.zero_rpow hp.ne']
  rw [hneck0, add_zero, sum_fin_split_head' (n - 1) (i - 1) d (by omega)]
  have hhead0 : ∑ k : Fin (i - 1),
      |f' ⟨k.1, by omega⟩ - f' ⟨k.1 + 1, by omega⟩| ^ p = 0 :=
    Finset.sum_eq_zero fun k _ ↦ by
      rw [hf'_le _ (by dsimp only; omega), hf'_le _ (by dsimp only; omega),
        sub_self, abs_zero, Real.zero_rpow hp.ne']
  rw [hhead0, zero_add]
  let g : Sym2 V → ℝ :=
    Sym2.lift ⟨fun x y ↦ |f x - f y| ^ p, fun x y ↦ by dsimp only; rw [abs_sub_comm]⟩
  have heq_walk : ∑ k : Fin d,
      |f' ⟨i - 1 + k.1, by omega⟩ - f' ⟨i - 1 + k.1 + 1, by omega⟩| ^ p =
      ∑ r : Fin d, g s(w.getVert r.1, w.getVert (r.1 + 1)) :=
    Fintype.sum_equiv Fin.revPerm _ _ fun k ↦ by
      have hk_rev : (Fin.revPerm k).1 = d - 1 - k.1 := by simp [Fin.val_rev]; omega
      rw [hf'_ge (by dsimp only; omega), hf'_ge (by dsimp only; omega),
        show n - 1 - (i - 1 + k.1) = (d - 1 - k.1) + 1 from by omega,
        show n - 1 - (i - 1 + k.1 + 1) = d - 1 - k.1 from by omega, hk_rev]
      simp only [g, Sym2.lift_mk, abs_sub_comm]
  rw [heq_walk, pEdgeEnergy_def]
  change ∑ r : Fin d, g s(w.getVert r.1, w.getVert (r.1 + 1)) ≤ ∑ e ∈ G.edgeFinset, g e
  have hinj : ∀ r₁ ∈ (Finset.univ : Finset (Fin d)), ∀ r₂ ∈ Finset.univ,
      s(w.getVert r₁.1, w.getVert (r₁.1 + 1)) = s(w.getVert r₂.1, w.getVert (r₂.1 + 1)) →
        r₁ = r₂ := fun r₁ _ r₂ _ h ↦ by
    rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, h2⟩
    · exact Fin.ext (shortest_walk_getVert_inj hw (by omega) (by omega) h1)
    · have ha := shortest_walk_getVert_inj hw (by omega) (by omega) h1
      have hb := shortest_walk_getVert_inj hw (by omega) (by omega) h2; omega
  rw [← Finset.sum_image (g := fun r : Fin d ↦ s(w.getVert r.1, w.getVert (r.1 + 1))) hinj]
  refine Finset.sum_le_sum_of_subset_of_nonneg (fun e he ↦ ?_) fun e _ _ ↦ ?_
  · obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp he; exact mem_edgeFinset.mpr (w.adj_getVert_succ r.2)
  · induction e using Sym2.ind with | _ x y => exact Real.rpow_nonneg (abs_nonneg _) p

private lemma firstDirichletPEigenvalue_tadpole_three_lt_of_walk_le_sub_three {V : Type*}
    [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] {n : ℕ} (hn : 4 ≤ n)
    {μ : V → ℝ} {μ_T : Fin n → ℝ}
    (hμ : ∀ x ∈ G.dirichletInterior, 0 < μ x)
    (hμT_nn : ∀ k, 0 ≤ μ_T k)
    (hμT : ∀ k ∈ (tadpoleGraph n 3).dirichletInterior, 0 < μ_T k)
    {p : ℝ} (hp : 1 < p) {f : V → ℝ}
    (heig : G.IsDirichletPEigenpair μ p (G.firstDirichletPEigenvalue μ p) f)
    (hf_pos : ∀ x ∈ G.dirichletInterior, 0 < f x) {b m : V}
    (hm_max : ∀ x : V, f x ≤ f m) (w : G.Walk b m) (hw : w.length = G.dist b m)
    (hw1 : 1 ≤ w.length) (hw3 : w.length ≤ n - 3)
    (hmI : m ∈ G.dirichletInterior) (fb0 : f b = 0) (c : ℝ)
    (hc_le : ∀ r : ℕ, 1 ≤ r → r < w.length → c ≤ μ (w.getVert r))
    (hμT_tail : ∀ k : Fin n, n - w.length ≤ k.1 → k.1 < n - 1 → μ_T k = c)
    (hsum_le : (∑ x ∈ G.dirichletInterior, μ x) - c * ((w.length - 1 : ℕ) : ℝ) ≤
      ∑ k : Fin (n - w.length), μ_T ⟨k.1, by omega⟩) :
    (tadpoleGraph n 3).firstDirichletPEigenvalue μ_T p <
      G.firstDirichletPEigenvalue μ p := by
  classical
  have hp_pos : 0 < p := zero_lt_one.trans hp
  let d : ℕ := w.length
  let i : ℕ := n - d
  have hi3 : 3 ≤ i := by omega
  let f' : Fin n → ℝ := fun k ↦ if k.1 < i - 1 then f m else f (w.getVert (n - 1 - k.1))
  have hf'_le (k : Fin n) (hk : k.1 ≤ i - 1) : f' k = f m := by
    dsimp only [f']; split_ifs with h
    · rfl
    · rw [show n - 1 - k.1 = d from by omega, Walk.getVert_length]
  have hf'_ge {k : Fin n} (hk : i - 1 ≤ k.1) : f' k = f (w.getVert (n - 1 - k.1)) :=
    ite_eq_right (by omega)
  have hf'_mem : f' ∈ (tadpoleGraph n 3).dirichletSpace := fun k hk ↦ by
    rw [dirichletBoundary_tadpoleGraph (by omega) (by omega), Finset.mem_singleton] at hk
    have hkv : k.1 = n - 1 := congrArg Fin.val hk
    rw [hf'_ge (by omega), show n - 1 - k.1 = 0 from by omega, Walk.getVert_zero, fb0]
  have hf'_pos : ∀ k ∈ (tadpoleGraph n 3).dirichletInterior, 0 < f' k := fun k hk ↦ by
    rw [mem_dirichletInterior_tadpoleGraph_iff (by omega) (by omega)] at hk
    by_cases hk_lt : k.1 < i - 1
    · rw [hf'_le k hk_lt.le]; exact hf_pos m hmI
    · rw [hf'_ge (by omega)]
      exact hf_pos _ (shortest_walk_getVert_mem_dirichletInterior hw hmI (by omega) (by omega))
  have hf'_ne : f' ≠ 0 := fun h0 ↦ by
    have h := congrFun h0 ⟨0, by omega⟩
    rw [hf'_le ⟨0, by omega⟩ (by dsimp only; omega), Pi.zero_apply] at h; linarith [hf_pos m hmI]
  have hE_le := pEdgeEnergy_shortest_walk_le w hw hn hw1 hw3 hp_pos f
  have hf_nn := nonneg_of_dirichletSpace_of_interior_pos' heig.1 hf_pos
  have hN_le : pVertexNormPow μ p f ≤ pVertexNormPow μ_T p f' := by
    rw [pVertexNormPow_eq_sum_dirichletInterior μ hp_pos.ne' heig.1,
      pVertexNormPow_eq_sum_dirichletInterior μ_T hp_pos.ne' hf'_mem]
    let T_int : Finset V := Finset.univ.image fun r : Fin (d - 1) ↦ w.getVert (r.1 + 1)
    have hT_sub : T_int ⊆ G.dirichletInterior := fun x hx ↦ by
      obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hx
      exact shortest_walk_getVert_mem_dirichletInterior hw hmI (by omega) (by omega)
    have hT_inj : Function.Injective (fun r : Fin (d - 1) ↦ w.getVert (r.1 + 1)) := fun r s h ↦
      Fin.ext (by have := shortest_walk_getVert_inj hw (by omega) (by omega) h; omega)
    have hT_card : T_int.card = d - 1 := by
      rw [Finset.card_image_of_injective _ hT_inj, Finset.card_univ, Fintype.card_fin]
    have hG_split : ∑ x ∈ G.dirichletInterior, μ x * |f x| ^ p =
        (∑ x ∈ T_int, μ x * |f x| ^ p) + ∑ x ∈ G.dirichletInterior \ T_int, μ x * |f x| ^ p :=
      (Finset.sum_sdiff hT_sub).symm.trans (add_comm _ _)
    have hG_deg_split : ∑ x ∈ G.dirichletInterior, μ x =
        (∑ x ∈ T_int, μ x) + ∑ x ∈ G.dirichletInterior \ T_int, μ x :=
      (Finset.sum_sdiff hT_sub).symm.trans (add_comm _ _)
    have hT_bound : ∑ x ∈ T_int, μ x * |f x| ^ p ≤
        c * (∑ x ∈ T_int, |f x| ^ p) + (∑ x ∈ T_int, (μ x - c)) * |f m| ^ p := by
      rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun x hx ↦ ?_
      obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hx
      have hcr := hc_le (r.1 + 1) (by omega) (by omega)
      have hfm := abs_rpow_le_of_nonneg' (hf_nn (w.getVert (r.1 + 1)))
        (hm_max (w.getVert (r.1 + 1))) hp_pos.le
      nlinarith
    have hA_bound : ∑ x ∈ G.dirichletInterior \ T_int, μ x * |f x| ^ p ≤
        (∑ x ∈ G.dirichletInterior \ T_int, μ x) * |f m| ^ p := by
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun x hx ↦ mul_le_mul_of_nonneg_left
        (abs_rpow_le_of_nonneg' (hf_nn x) (hm_max x) hp_pos.le)
        (hμ x (Finset.mem_sdiff.mp hx).1).le
    have hT_sub_sum : ∑ x ∈ T_int, (μ x - c) = (∑ x ∈ T_int, μ x) - c * ((d - 1 : ℕ) : ℝ) := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, hT_card, mul_comm]
    have hcoeff_le : (∑ x ∈ T_int, (μ x - c)) + ∑ x ∈ G.dirichletInterior \ T_int, μ x ≤
        ∑ k : Fin i, μ_T ⟨k.1, by omega⟩ := by rw [hT_sub_sum]; linarith [hG_deg_split, hsum_le]
    have hT_rhs : c * (∑ x ∈ T_int, |f x| ^ p) =
        ∑ k : Fin (d - 1), μ_T ⟨i + k.1, by omega⟩ * |f' ⟨i + k.1, by omega⟩| ^ p := by
      rw [Finset.sum_image (g := fun r : Fin (d - 1) ↦ w.getVert (r.1 + 1))
        (fun _ _ _ _ h ↦ hT_inj h), Finset.mul_sum]
      refine Fintype.sum_equiv Fin.revPerm _ _ fun k ↦ ?_
      have hk := k.2
      have hk_rev : (Fin.revPerm k).1 = (d - 1) - 1 - k.1 := by simp [Fin.val_rev]; omega
      rw [hμT_tail ⟨i + (Fin.revPerm k).1, by omega⟩ (by dsimp only; omega)
        (by dsimp only; omega), hf'_ge (by dsimp only; omega),
        show n - 1 - (i + (Fin.revPerm k).1) = k.1 + 1 from by omega]
    have hhead_rhs : (∑ k : Fin i, μ_T ⟨k.1, by omega⟩) * |f m| ^ p =
        ∑ k : Fin i, μ_T ⟨k.1, by omega⟩ * |f' ⟨k.1, by omega⟩| ^ p := by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun k _ ↦ by rw [hf'_le ⟨k.1, by omega⟩ (by dsimp only; omega)]
    have hT_sum_eq : ∑ v ∈ (tadpoleGraph n 3).dirichletInterior, μ_T v * |f' v| ^ p =
        (∑ k : Fin i, μ_T ⟨k.1, by omega⟩ * |f' ⟨k.1, by omega⟩| ^ p) +
          ∑ k : Fin (d - 1), μ_T ⟨i + k.1, by omega⟩ * |f' ⟨i + k.1, by omega⟩| ^ p := by
      rw [dirichletInterior_tadpoleGraph (by omega) (by omega)]
      have hbij : ∑ v ∈ Finset.univ.filter (fun v : Fin n ↦ v.1 < n - 1), μ_T v * |f' v| ^ p =
          ∑ k : Fin (n - 1), μ_T ⟨k.1, by omega⟩ * |f' ⟨k.1, by omega⟩| ^ p :=
        Finset.sum_bij (fun v hv ↦ ⟨v.1, (Finset.mem_filter.mp hv).2⟩)
          (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h))
          (fun k _ ↦ ⟨⟨k.1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, k.2⟩, rfl⟩)
          (fun _ _ ↦ rfl)
      rw [hbij, sum_fin_split_head' (n - 1) i (d - 1) (by omega)]
    have hcoeff_mul :
        ((∑ x ∈ T_int, (μ x - c)) + ∑ x ∈ G.dirichletInterior \ T_int, μ x) * |f m| ^ p ≤
          (∑ k : Fin i, μ_T ⟨k.1, by omega⟩) * |f m| ^ p :=
      mul_le_mul_of_nonneg_right hcoeff_le (Real.rpow_nonneg (abs_nonneg (f m)) p)
    linarith
  refine first_lt_of_pEdgeEnergy hμT_nn hμ hp_pos heig hf'_mem hf'_ne hN_le
    (Or.inr ⟨hE_le, fun heq ↦ ?_⟩)
  have heig' := (tadpoleGraph n 3).isDirichletPEigenpair_of_pRayleigh_eq_first hμT hp
    hf'_mem hf'_ne heq
  obtain ⟨k, hk⟩ := exists_lt_of_le_tail_tadpole (by omega) (by omega) hμT hp heig' hf'_pos
    (j := ⟨i - 1, by omega⟩) (by dsimp only; omega)
  have hle_max : f' k ≤ f' ⟨i - 1, by omega⟩ := by
    rw [hf'_le ⟨i - 1, by omega⟩ (by dsimp only; omega)]
    by_cases hk_lt : k.1 < i - 1
    · rw [hf'_le k hk_lt.le]
    · rw [hf'_ge (by omega)]; exact hm_max _
  linarith

end WalkLeSubThree

/-! ### 3. Case `d = n - 2` and Main Theorems for `p > 1` and Normalized Laplacian -/

section MainPGeOne

private lemma fk_iff_of_lt_or_iso {a b : ℝ} {P : Prop}
    (hiso : P → b = a) (h : a < b ∨ P) : a ≤ b ∧ (b = a ↔ P) := by
  rcases h with hlt | hp
  · exact ⟨hlt.le, ⟨fun heq ↦ False.elim (hlt.ne heq.symm),
      fun hp ↦ False.elim (hlt.ne (hiso hp).symm)⟩⟩
  · exact ⟨(hiso hp).ge, ⟨fun _ ↦ hp, fun _ ↦ hiso hp⟩⟩

private lemma exists_boundary_max_shortest_walk {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hConn : G.Connected) (hB : (G.dirichletBoundary).Nonempty)
    (hInt : (G.dirichletInterior).Nonempty) {f : V → ℝ} (hf_mem : f ∈ G.dirichletSpace)
    (hf_pos : ∀ x ∈ G.dirichletInterior, 0 < f x) :
    ∃ (b m : V) (w : G.Walk b m), b ∈ G.dirichletBoundary ∧ m ∈ G.dirichletInterior ∧
      (∀ x : V, f x ≤ f m) ∧ w.length = G.dist b m ∧ 1 ≤ w.length := by
  obtain ⟨b, hb⟩ := hB
  obtain ⟨m, _, hm⟩ :=
    Finset.exists_max_image Finset.univ f (Finset.univ_nonempty_iff.mpr hConn.nonempty)
  have hm_all : ∀ x : V, f x ≤ f m := fun x ↦ hm x (Finset.mem_univ x)
  obtain ⟨y₀, hy₀⟩ := hInt
  have hmI : m ∈ G.dirichletInterior := by
    rw [mem_dirichletInterior_iff]; intro hmB
    linarith [hm_all y₀, hf_pos y₀ hy₀, hf_mem m (mem_dirichletBoundary_iff.mpr hmB)]
  have hbm : b ≠ m := fun h ↦
    (Finset.disjoint_left.mp (disjoint_dirichletBoundary_dirichletInterior G) hb) (h ▸ hmI)
  obtain ⟨w, hw⟩ := hConn.exists_walk_length_eq_dist b m
  have hw1 : 1 ≤ w.length := by
    have : G.dist b m ≠ 0 := fun h0 ↦ hbm ((hConn.dist_eq_zero_iff).mp h0); omega
  exact ⟨b, m, w, hb, hmI, hm_all, hw, hw1⟩

private lemma walk_emb_inj {V : Type*} {G : SimpleGraph V} {b m v₁ : V} {w : G.Walk b m}
    (hw : w.length = G.dist b m) (hv₁_not : v₁ ∉ w.support) {k : ℕ} (hk : k ≤ w.length + 2) :
    Function.Injective fun r : Fin k ↦ if r.1 = 0 then v₁ else w.getVert (k - 1 - r.1) := by
  intro a c hac
  dsimp only at hac
  split_ifs at hac with ha hc
  · exact Fin.ext (by omega)
  · exact False.elim (hv₁_not (hac ▸ w.getVert_mem_support _))
  · exact False.elim (hv₁_not (hac.symm ▸ w.getVert_mem_support _))
  · have := shortest_walk_getVert_inj hw (by omega) (by omega) hac; exact Fin.ext (by omega)

private lemma walk_add_two_le_card {V : Type*} [Fintype V] {G : SimpleGraph V}
    {b m v₁ : V} {w : G.Walk b m} (hw : w.length = G.dist b m) (hv₁_not : v₁ ∉ w.support) :
    w.length + 2 ≤ Fintype.card V := by
  simpa [Fintype.card_fin] using Fintype.card_le_of_injective _ (walk_emb_inj hw hv₁_not le_rfl)

private lemma walk_sub_two_emb_props {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {n : ℕ} (hn : 4 ≤ n) {b m v₁ : V}
    (hb : b ∈ G.dirichletBoundary) {w : G.Walk b m} (hw : w.length = G.dist b m)
    (hw2 : w.length = n - 2) (hv₁_not : v₁ ∉ w.support) (hm_adj : G.Adj m v₁) :
    let ι : Fin n → V := fun k ↦ if k.1 = 0 then v₁ else w.getVert (n - 1 - k.1)
    Function.Injective ι ∧ ι ⟨1, by omega⟩ = m ∧ ι ⟨n - 1, by omega⟩ = b ∧
      G.Adj (ι ⟨0, by omega⟩) (ι ⟨1, by omega⟩) ∧
      (∀ a c : Fin n, 1 ≤ a.1 → 1 ≤ c.1 →
        (G.Adj (ι a) (ι c) ↔ a.1 + 1 = c.1 ∨ c.1 + 1 = a.1)) ∧
      (∀ k : Fin n, 4 ≤ k.1 → ¬ G.Adj (ι ⟨0, by omega⟩) (ι k)) ∧
      (n = 4 → ¬ G.Adj (ι ⟨0, by omega⟩) (ι ⟨3, by omega⟩)) := by
  classical
  intro ι
  have h1 : ι ⟨1, by omega⟩ = m := by
    dsimp only [ι]
    rw [ite_eq_right (by omega), show n - 1 - 1 = w.length from by omega, Walk.getVert_length]
  have hlast : ι ⟨n - 1, by omega⟩ = b := by
    dsimp only [ι]
    rw [ite_eq_right (by omega), show n - 1 - (n - 1) = 0 from by omega, Walk.getVert_zero]
  refine ⟨walk_emb_inj hw hv₁_not (by omega), h1, hlast, ?_, ?_, ?_, ?_⟩
  · change G.Adj v₁ (ι ⟨1, by omega⟩); rw [h1]; exact hm_adj.symm
  · intro a c ha hc; dsimp only [ι]
    rw [ite_eq_right (by omega), ite_eq_right (by omega),
      shortest_walk_adj_iff hw (by omega) (by omega)]
    omega
  · intro k hk hadj; dsimp only [ι] at hadj
    rw [ite_eq_left rfl, ite_eq_right (by omega)] at hadj
    have hdist := G.dist_le
      ((w.take (n - 1 - k.1)).append (Walk.cons hadj.symm (Walk.cons hm_adj.symm .nil)))
    rw [Walk.length_append, Walk.length_cons, Walk.length_cons, Walk.length_nil,
      Walk.take_length, min_eq_left (by omega : n - 1 - k.1 ≤ w.length), ← hw] at hdist
    omega
  · intro hn4 hadj; dsimp only [ι] at hadj
    rw [ite_eq_left rfl, ite_eq_right (by omega),
      show n - 1 - 3 = 0 from by omega, Walk.getVert_zero] at hadj
    have hne : v₁ ≠ w.getVert 1 := fun h ↦ hv₁_not (h ▸ w.getVert_mem_support 1)
    have hsub : ({v₁, w.getVert 1} : Finset V) ⊆ G.neighborFinset b := fun y hy ↦ by
      rcases Finset.mem_insert.mp hy with rfl | hy'
      · exact (mem_neighborFinset G _ _).mpr hadj.symm
      · rw [Finset.mem_singleton.mp hy', mem_neighborFinset]
        simpa [Walk.getVert_zero] using w.adj_getVert_succ (i := 0) (by omega)
    have hc := Finset.card_le_card hsub
    rw [Finset.card_pair hne, card_neighborFinset_eq_degree,
      isPendant_iff.mp (mem_dirichletBoundary_iff.mp hb)] at hc; omega

private lemma walk_sub_two_adj_iff_eq {n : ℕ} (hn : 4 ≤ n) (H : SimpleGraph (Fin n))
    (h01 : H.Adj ⟨0, by omega⟩ ⟨1, by omega⟩)
    (hge1 : ∀ a b : Fin n, 1 ≤ a.1 → 1 ≤ b.1 →
      (H.Adj a b ↔ a.1 + 1 = b.1 ∨ b.1 + 1 = a.1))
    (hge4 : ∀ k : Fin n, 4 ≤ k.1 → ¬ H.Adj ⟨0, by omega⟩ k) (x y : Fin n) :
    H.Adj x y ↔ (pathGraph n).Adj x y ∨
      (H.Adj ⟨0, by omega⟩ ⟨2, by omega⟩ ∧ (x.1 = 0 ∧ y.1 = 2 ∨ y.1 = 0 ∧ x.1 = 2)) ∨
      (H.Adj ⟨0, by omega⟩ ⟨3, by omega⟩ ∧ (x.1 = 0 ∧ y.1 = 3 ∨ y.1 = 0 ∧ x.1 = 3)) := by
  have hzero : ∀ z : Fin n, H.Adj ⟨0, by omega⟩ z ↔ z.1 = 1 ∨
      (H.Adj ⟨0, by omega⟩ ⟨2, by omega⟩ ∧ z.1 = 2) ∨
      (H.Adj ⟨0, by omega⟩ ⟨3, by omega⟩ ∧ z.1 = 3) := fun z ↦ by
    constructor
    · intro hz
      have hz0 : z.1 ≠ 0 := fun h ↦
        H.loopless.irrefl _ (by rwa [(Fin.ext h : z = ⟨0, by omega⟩)] at hz)
      by_cases hz1 : z.1 = 1
      · exact Or.inl hz1
      · by_cases hz2 : z.1 = 2
        · exact Or.inr (Or.inl ⟨by rwa [(Fin.ext hz2 : z = ⟨2, by omega⟩)] at hz, hz2⟩)
        · by_cases hz3 : z.1 = 3
          · exact Or.inr (Or.inr ⟨by rwa [(Fin.ext hz3 : z = ⟨3, by omega⟩)] at hz, hz3⟩)
          · exact False.elim (hge4 z (by omega) hz)
    · rintro (h | ⟨h2, h⟩ | ⟨h3, h⟩) <;> rwa [show z = ⟨_, by omega⟩ from Fin.ext h]
  by_cases h02 : H.Adj ⟨0, by omega⟩ ⟨2, by omega⟩ <;>
    by_cases h03 : H.Adj ⟨0, by omega⟩ ⟨3, by omega⟩ <;>
  · by_cases hx0 : x.1 = 0
    · rw [show x = ⟨0, by omega⟩ from Fin.ext hx0, hzero y, pathGraph_adj]
      simp [h02, h03]; omega
    · by_cases hy0 : y.1 = 0
      · rw [adj_comm, show y = ⟨0, by omega⟩ from Fin.ext hy0, hzero x, pathGraph_adj]
        simp [h02, h03]; omega
      · rw [hge1 x y (by omega) (by omega), pathGraph_adj]; simp [hx0, hy0]

private lemma walk_sub_two_graph_cases {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {n : ℕ} (hn : 4 ≤ n) (hcard : Fintype.card V = n) {b m v₁ : V}
    (hb : b ∈ G.dirichletBoundary) {w : G.Walk b m} (hw : w.length = G.dist b m)
    (hw2 : w.length = n - 2) (hv₁_not : v₁ ∉ w.support) (hm_adj : G.Adj m v₁) :
    Nonempty (G ≃g pathGraph n) ∨
      (5 ≤ n ∧ Nonempty (G ≃g tadpoleGraph n 4)) ∨
      Nonempty (G ≃g tadpoleGraph n 3) ∨
      (5 ≤ n ∧ ∃ (H : SimpleGraph (Fin n)) (e : H ≃g G),
        e ⟨1, by omega⟩ = m ∧ e ⟨n - 1, by omega⟩ = b ∧
        tadpoleGraph n 3 ≤ H ∧ tadpoleGraph n 4 ≤ H ∧
        H.Adj ⟨0, by omega⟩ ⟨1, by omega⟩ ∧ H.Adj ⟨0, by omega⟩ ⟨2, by omega⟩ ∧
        H.Adj ⟨0, by omega⟩ ⟨3, by omega⟩ ∧
        (∀ x : Fin n, H.Adj ⟨0, by omega⟩ x ↔ x.1 = 1 ∨ x.1 = 2 ∨ x.1 = 3)) := by
  classical
  obtain ⟨hinj, h1, hlast, hadj01, hadj_ge1, hadj_ge4, hn4⟩ :=
    walk_sub_two_emb_props hn hb hw hw2 hv₁_not hm_adj
  let ι : Fin n → V := fun k ↦ if k.1 = 0 then v₁ else w.getVert (n - 1 - k.1)
  let σ : Fin n ≃ V :=
    Equiv.ofBijective ι ((Fintype.bijective_iff_injective_and_card _).mpr ⟨hinj, by simp [hcard]⟩)
  let H : SimpleGraph (Fin n) := G.comap σ
  let e : H ≃g G := { toEquiv := σ, map_rel_iff' := Iff.rfl }
  have hadj_iff := walk_sub_two_adj_iff_eq hn H hadj01 hadj_ge1 hadj_ge4
  by_cases h02 : H.Adj ⟨0, by omega⟩ ⟨2, by omega⟩ <;>
    by_cases h03 : H.Adj ⟨0, by omega⟩ ⟨3, by omega⟩
  · have hn5 : 5 ≤ n := by by_contra hlt; exact hn4 (by omega) h03
    refine Or.inr (Or.inr (Or.inr ⟨hn5, H, e, h1, hlast, ?_, ?_, hadj01, h02, h03, ?_⟩))
    · intro x y hxy; rw [hadj_iff, pathGraph_adj]; rw [tadpoleGraph_adj] at hxy
      rcases hxy with hxy | ⟨_, _, hxy⟩ <;> [exact Or.inl hxy; exact Or.inr (Or.inl ⟨h02, hxy⟩)]
    · intro x y hxy; rw [hadj_iff, pathGraph_adj]; rw [tadpoleGraph_adj] at hxy
      rcases hxy with hxy | ⟨_, _, hxy⟩ <;> [exact Or.inl hxy; exact Or.inr (Or.inr ⟨h03, hxy⟩)]
    · intro x; rw [hadj_iff ⟨0, by omega⟩ x, pathGraph_adj]
      dsimp only; simp only [h02, h03, true_and]; omega
  · refine Or.inr (Or.inr (Or.inl ⟨e.symm.trans ⟨Equiv.refl _, fun {x y} ↦ ?_⟩⟩))
    rw [hadj_iff, tadpoleGraph_adj, pathGraph_adj]
    simp only [Equiv.refl_apply, h02, h03, true_and, false_and, or_false]; omega
  · have hn5 : 5 ≤ n := by by_contra hlt; exact hn4 (by omega) h03
    refine Or.inr (Or.inl ⟨hn5, ⟨e.symm.trans ⟨Equiv.refl _, fun {x y} ↦ ?_⟩⟩⟩)
    rw [hadj_iff, tadpoleGraph_adj, pathGraph_adj]
    simp only [Equiv.refl_apply, h02, h03, true_and, false_and, false_or]; omega
  · refine Or.inl ⟨e.symm.trans ⟨Equiv.refl _, fun {x y} ↦ ?_⟩⟩
    rw [hadj_iff]; simp [h02, h03]

private lemma dirichletPEigenvalue_tadpole_three_lt_of_walk_le_sub_three {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {n : ℕ} (hn : 4 ≤ n) {p : ℝ} (hp : 1 < p)
    {f : V → ℝ} (heig : G.IsDirichletPEigenpair (fun _ ↦ 1) p
      (G.firstDirichletPEigenvalue (fun _ ↦ 1) p) f)
    (hf_pos : ∀ x ∈ G.dirichletInterior, 0 < f x) {b m : V} (hm_max : ∀ x : V, f x ≤ f m)
    (w : G.Walk b m) (hw : w.length = G.dist b m) (hw1 : 1 ≤ w.length) (hw3 : w.length ≤ n - 3)
    (hmI : m ∈ G.dirichletInterior) (hb : b ∈ G.dirichletBoundary)
    (hInt1 : G.dirichletInterior.card ≤ n - 1) :
    (tadpoleGraph n 3).dirichletPEigenvalue p < G.dirichletPEigenvalue p := by
  rw [dirichletPEigenvalue_def, dirichletPEigenvalue_def]
  refine firstDirichletPEigenvalue_tadpole_three_lt_of_walk_le_sub_three hn
    (fun _ _ ↦ zero_lt_one) (fun _ ↦ zero_le_one) (fun _ _ ↦ zero_lt_one) hp heig hf_pos
    hm_max w hw hw1 hw3 hmI (heig.1 b hb) 1 (fun _ _ _ ↦ le_rfl) (fun _ _ _ ↦ rfl) ?_
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_univ, Fintype.card_fin]
  have h1 : (G.dirichletInterior.card : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := by exact_mod_cast hInt1
  rw [Nat.cast_sub (by omega), Nat.cast_one] at h1
  rw [Nat.cast_sub hw1, Nat.cast_one, Nat.cast_sub (by omega)]
  linarith

private lemma pathGraph_comp_mem_ne {V : Type*} {n : ℕ} (hn : 4 ≤ n)
    {ι : Fin n → V} {m : V} {f : V → ℝ} (h0B : f (ι ⟨0, by omega⟩) = 0)
    (hlastB : f (ι ⟨n - 1, by omega⟩) = 0) (h1m : ι ⟨1, by omega⟩ = m) (hm_pos : 0 < f m) :
    (f ∘ ι) ∈ (pathGraph n).dirichletSpace ∧ (f ∘ ι) ≠ 0 := by
  refine ⟨fun k hk ↦ ?_, fun h0 ↦ ?_⟩
  · rw [dirichletBoundary_pathGraph (by omega : 3 ≤ n), Finset.mem_insert,
      Finset.mem_singleton] at hk
    rcases hk with rfl | hkn
    · exact h0B
    · rw [hkn]; exact hlastB
  · have h10 : (f ∘ ι) ⟨1, by omega⟩ = 0 := congrFun h0 ⟨1, by omega⟩
    simp only [Function.comp_apply, h1m] at h10; linarith

/-- **Theorem `thm-FK-V`**: for any connected graph `G` with nonempty boundary on `n ≥ 4` vertices
and `p > 1`, `λ_{1,p}(T_{n,3}) ≤ λ_{1,p}(G)` with equality iff `G ≃g T_{n,3}`. -/
theorem thm_FK_V {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hConn : G.Connected) (hB : (G.dirichletBoundary).Nonempty) {n : ℕ} (hn : 4 ≤ n)
    (hcard : Fintype.card V = n) {p : ℝ} (hp : 1 < p) :
    (tadpoleGraph n 3).dirichletPEigenvalue p ≤ G.dirichletPEigenvalue p ∧
      (G.dirichletPEigenvalue p = (tadpoleGraph n 3).dirichletPEigenvalue p ↔
        Nonempty (G ≃g tadpoleGraph n 3)) := by
  classical
  refine fk_iff_of_lt_or_iso (fun ⟨e⟩ ↦ e.dirichletPEigenvalue_eq p) ?_
  have hp_pos : 0 < p := zero_lt_one.trans hp
  have hInt := dirichletInterior_nonempty_of_four_le_card hConn (by omega)
  obtain ⟨f, heig, hf_pos⟩ :=
    G.exists_pos_firstDirichletPEigenfunction hConn hInt (fun _ _ ↦ zero_lt_one) hp
  obtain ⟨b, m, w, hb, hmI, hm_max, hw, hw1⟩ :=
    exists_boundary_max_shortest_walk hConn hB hInt heig.1 hf_pos
  obtain ⟨v₁, hv₁_not, hm_adj⟩ := exists_not_mem_support_adj_end_of_two_le_degree hw hw1
    (two_le_degree_of_mem_dirichletInterior hConn (by omega) hmI)
  have hw_le : w.length ≤ n - 2 := by have := walk_add_two_le_card hw hv₁_not; omega
  rcases lt_or_eq_of_le hw_le with hw3 | hw2
  · exact Or.inl (dirichletPEigenvalue_tadpole_three_lt_of_walk_le_sub_three hn hp heig hf_pos
      hm_max w hw hw1 (by omega) hmI hb (card_dirichletInterior_le_sub_one_of_card hB hcard))
  · rcases walk_sub_two_graph_cases hn hcard hb hw hw2 hv₁_not hm_adj with
      he | ⟨hn5, ⟨e⟩⟩ | he3 | ⟨hn5, H, e, h1, hlast, hT3, hT4, hadj01, hadj02, hadj03, hnb0⟩
    · obtain ⟨e⟩ := he
      left; rw [e.dirichletPEigenvalue_eq p]
      exact (dirichletPEigenvalue_tadpoleGraph_three_lt_pathGraph_succ hn hp).trans
        (dirichletPEigenvalue_pathGraph_succ_lt hn hp)
    · left; rw [e.dirichletPEigenvalue_eq p]
      exact dirichletPEigenvalue_tadpoleGraph_three_lt_four hn5 hp
    · exact Or.inr he3
    · left; rw [dirichletPEigenvalue_def, dirichletPEigenvalue_def]
      let f' : Fin n → ℝ := fun k ↦ f (e k)
      have heigH := (IsDirichletPEigenpair.iso e (fun _ ↦ 1) p _ f).mpr heig
      have h0I : (⟨0, by omega⟩ : Fin n) ∈ H.dirichletInterior := by
        rw [mem_dirichletInterior_iff, isPendant_iff, ← card_neighborFinset_eq_degree]
        have hsub : ({⟨1, by omega⟩, ⟨2, by omega⟩} : Finset (Fin n)) ⊆
            H.neighborFinset ⟨0, by omega⟩ := fun y hy ↦ by
          rcases Finset.mem_insert.mp hy with rfl | hy'
          · exact (mem_neighborFinset H _ _).mpr hadj01
          · rw [Finset.mem_singleton.mp hy']; exact (mem_neighborFinset H _ _).mpr hadj02
        have hne : (⟨1, by omega⟩ : Fin n) ≠ ⟨2, by omega⟩ := fun h ↦ by
          have := congrArg Fin.val h; dsimp only at this; omega
        have := Finset.card_le_card hsub; rw [Finset.card_pair hne] at this; omega
      have hmemT : ∀ {i : ℕ}, 3 ≤ i → i < n → f' ∈ (tadpoleGraph n i).dirichletSpace := by
        intro i hi3 hin x hx
        rw [dirichletBoundary_tadpoleGraph hi3 hin, Finset.mem_singleton] at hx
        rw [hx]; dsimp only [f']; rw [hlast]; exact heig.1 b hb
      have hf'_ne : f' ≠ 0 := fun h0 ↦ by
        have h10 := congrFun h0 ⟨1, by omega⟩
        dsimp only [f'] at h10; rw [h1, Pi.zero_apply] at h10; linarith [hf_pos m hmI]
      have hcomb := heigH.2.2 ⟨0, by omega⟩ h0I
      have hnb0_set : H.neighborFinset ⟨0, by omega⟩ =
          {⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩} := by
        ext y; simp only [mem_neighborFinset, hnb0, Finset.mem_insert, Finset.mem_singleton,
          Fin.ext_iff]
      rw [combPLaplacian_def, hnb0_set, Finset.sum_insert (by
          simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]; omega),
        Finset.sum_pair (fun h ↦ by have := congrArg Fin.val h; dsimp only at this; omega)] at hcomb
      have hterm01 : |f' ⟨0, by omega⟩ - f' ⟨1, by omega⟩| ^ (p - 2) *
          (f' ⟨0, by omega⟩ - f' ⟨1, by omega⟩) ≤ 0 := by
        have hsub : f' ⟨0, by omega⟩ - f' ⟨1, by omega⟩ ≤ 0 := by
          dsimp only [f']; rw [h1]; linarith [hm_max (e ⟨0, by omega⟩)]
        exact mul_nonpos_of_nonneg_of_nonpos (Real.rpow_nonneg (abs_nonneg _) _) hsub
      have hrhs_pos : 0 < G.firstDirichletPEigenvalue (fun _ ↦ 1) p * 1 *
          (|f' ⟨0, by omega⟩| ^ (p - 2) * f' ⟨0, by omega⟩) :=
        mul_pos (mul_pos (firstDirichletPEigenvalue_pos hConn hB hInt (fun _ _ ↦ zero_lt_one)
          hp_pos) zero_lt_one) ((abs_rpow_mul_pos_iff' p _).mpr
            (hf_pos _ ((e.mem_dirichletInterior_iff ⟨0, by omega⟩).mpr h0I)))
      have hcomb' :
          |f' ⟨0, by omega⟩ - f' ⟨1, by omega⟩| ^ (p - 2) *
              (f' ⟨0, by omega⟩ - f' ⟨1, by omega⟩) +
            (|f' ⟨0, by omega⟩ - f' ⟨2, by omega⟩| ^ (p - 2) *
              (f' ⟨0, by omega⟩ - f' ⟨2, by omega⟩) +
              |f' ⟨0, by omega⟩ - f' ⟨3, by omega⟩| ^ (p - 2) *
                (f' ⟨0, by omega⟩ - f' ⟨3, by omega⟩)) =
            G.firstDirichletPEigenvalue (fun _ ↦ 1) p * 1 *
              (|f' ⟨0, by omega⟩| ^ (p - 2) * f' ⟨0, by omega⟩) := by
        simpa [f'] using hcomb
      have hsum23 : 0 < |f' ⟨0, by omega⟩ - f' ⟨2, by omega⟩| ^ (p - 2) *
          (f' ⟨0, by omega⟩ - f' ⟨2, by omega⟩) +
          |f' ⟨0, by omega⟩ - f' ⟨3, by omega⟩| ^ (p - 2) *
            (f' ⟨0, by omega⟩ - f' ⟨3, by omega⟩) := by linarith [hterm01, hrhs_pos, hcomb']
      have hN_eq := (Iso.pVertexNormPow_comp e.toEquiv (fun _ ↦ 1) p f).symm
      by_cases h03_ne : f' ⟨0, by omega⟩ ≠ f' ⟨3, by omega⟩
      · have hE_lt : (tadpoleGraph n 3).pEdgeEnergy p f' < G.pEdgeEnergy p f := by
          rw [← e.pEdgeEnergy_comp p f]
          exact pEdgeEnergy_lt_of_le_of_adj_ne hT3 p hadj03 (by simp [tadpoleGraph_adj]) h03_ne
        exact first_lt_of_pEdgeEnergy (fun _ ↦ zero_le_one) (fun _ _ ↦ zero_lt_one) hp_pos heig
          (hmemT (by omega) (by omega)) hf'_ne hN_eq.le (Or.inl hE_lt)
      · have h02_ne : f' ⟨0, by omega⟩ ≠ f' ⟨2, by omega⟩ := fun h02_eq ↦ by
          rw [← h02_eq, ← not_not.mp h03_ne, sub_self, mul_zero, add_zero] at hsum23; linarith
        have hE_lt : (tadpoleGraph n 4).pEdgeEnergy p f' < G.pEdgeEnergy p f := by
          rw [← e.pEdgeEnergy_comp p f]
          exact pEdgeEnergy_lt_of_le_of_adj_ne hT4 p hadj02 (by simp [tadpoleGraph_adj]) h02_ne
        have h34 := firstDirichletPEigenvalue_tadpoleGraph_three_lt_four hn5
          (fun _ _ ↦ zero_lt_one) (fun _ _ ↦ zero_lt_one) rfl (fun _ _ _ ↦ le_rfl) le_rfl le_rfl hp
        exact h34.trans (first_lt_of_pEdgeEnergy (fun _ ↦ zero_le_one) (fun _ _ ↦ zero_lt_one)
          hp_pos heig (hmemT (by omega) (by omega)) hf'_ne hN_eq.le (Or.inl hE_lt))

private lemma walk_sub_two_card_add_one {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hConn : G.Connected) {n : ℕ} (hn : 4 ≤ n)
    (hcardV : Fintype.card V = n + 1) (hcardE : G.edgeFinset.card = n)
    (h3 : ∃ u₀ : V, 3 ≤ G.degree u₀) {b m v₁ : V} (hb : b ∈ G.dirichletBoundary)
    {w : G.Walk b m} (hw : w.length = G.dist b m) (hw2 : w.length = n - 2)
    (hv₁_not : v₁ ∉ w.support) (hm_adj : G.Adj m v₁) :
    ∃ (ι : Fin n → V) (v₀ : V) (j : Fin n),
      1 ≤ j.1 ∧ j.1 < n - 1 ∧ v₀ ∈ G.dirichletBoundary ∧
      ι ⟨0, by omega⟩ ∈ G.dirichletBoundary ∧ ι ⟨n - 1, by omega⟩ ∈ G.dirichletBoundary ∧
      ι ⟨1, by omega⟩ = m ∧ ι j ∈ G.dirichletInterior ∧
      (∀ f : V → ℝ, f v₀ = 0 → ∀ p : ℝ, 0 < p →
        G.pEdgeEnergy p f = (pathGraph n).pEdgeEnergy p (f ∘ ι) + |f (ι j)| ^ p) ∧
      (∀ f : V → ℝ, f v₀ = 0 → ∀ p : ℝ, 0 < p →
        pVertexNormPow (fun _ ↦ 1) p f = pVertexNormPow (fun _ ↦ 1) p (f ∘ ι)) ∧
      (∀ f : V → ℝ, f v₀ = 0 →
        pVertexNormPow (fun x ↦ (G.degree x : ℝ)) 2 f =
          pVertexNormPow (fun k ↦ ((pathGraph n).degree k : ℝ)) 2 (f ∘ ι) + |f (ι j)| ^ 2) := by
  classical
  obtain ⟨hinj, h1, _, hadj01, _, _, _⟩ := walk_sub_two_emb_props hn hb hw hw2 hv₁_not hm_adj
  let ι : Fin n → V := fun k ↦ if k.1 = 0 then v₁ else w.getVert (n - 1 - k.1)
  let S : Finset V := Finset.univ.image ι
  have hS_card : S.card = n := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
  have hsdiff_card : (Finset.univ \ S).card = 1 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ S), Finset.card_univ, hcardV, hS_card]
    omega
  obtain ⟨v₀, hv₀_eq⟩ := Finset.card_eq_one.mp hsdiff_card
  have hv₀_not_S : v₀ ∉ S := (Finset.mem_sdiff.mp (hv₀_eq ▸ Finset.mem_singleton_self v₀)).2
  have hv₀_ne_ι : ∀ k : Fin n, v₀ ≠ ι k := fun k h ↦
    hv₀_not_S (Finset.mem_image.mpr ⟨k, Finset.mem_univ k, h.symm⟩)
  have hmem_S_of_ne : ∀ x : V, x ≠ v₀ → ∃ k : Fin n, ι k = x := fun x hx ↦ by
    have hxS : x ∈ S := by
      by_contra h
      have hmem : x ∈ Finset.univ \ S := Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, h⟩
      rw [hv₀_eq, Finset.mem_singleton] at hmem; exact hx hmem
    obtain ⟨k, _, hk⟩ := Finset.mem_image.mp hxS; exact ⟨k, hk⟩
  obtain ⟨z, hz⟩ : ∃ z : V, G.Adj v₀ z := by
    obtain ⟨q⟩ := hConn v₀ (ι ⟨0, by omega⟩)
    cases q with
    | nil => exact False.elim (hv₀_ne_ι ⟨0, by omega⟩ rfl)
    | @cons _ z _ hadj _ => exact ⟨z, hadj⟩
  obtain ⟨j, rfl⟩ := hmem_S_of_ne z (G.ne_of_adj hz).symm
  let edgeMap : Fin (n - 1) → Sym2 V :=
    fun k ↦ s(ι ⟨k.1, by omega⟩, ι ⟨k.1 + 1, by omega⟩)
  let E₀ : Finset (Sym2 V) := Finset.univ.image edgeMap
  have hedgeMap_inj : Function.Injective edgeMap := fun a c h ↦ by
    rcases Sym2.eq_iff.mp h with ⟨h1', _⟩ | ⟨h1', h2'⟩
    · exact Fin.ext (Fin.mk.inj (hinj h1'))
    · have := Fin.mk.inj (hinj h1'); have := Fin.mk.inj (hinj h2'); omega
  have hE₀_sub : E₀ ⊆ G.edgeFinset := fun e he ↦ by
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp he
    rw [mem_edgeFinset, mem_edgeSet]
    change G.Adj (ι ⟨k.1, by omega⟩) (ι ⟨k.1 + 1, by omega⟩)
    by_cases hk0 : k.1 = 0
    · rw [show (⟨k.1, by omega⟩ : Fin n) = ⟨0, by omega⟩ from Fin.ext hk0,
        show (⟨k.1 + 1, by omega⟩ : Fin n) = ⟨1, by omega⟩ from Fin.ext (by dsimp only; omega)]
      exact hadj01
    · dsimp only [ι]; rw [ite_eq_right hk0, ite_eq_right (by omega)]
      have hs := w.adj_getVert_succ (i := n - 1 - (k.1 + 1)) (by omega)
      rw [show n - 1 - (k.1 + 1) + 1 = n - 1 - k.1 from by omega] at hs; exact hs.symm
  have hv₀_not_E₀ : ∀ y : V, s(v₀, y) ∉ E₀ := fun y hmem ↦ by
    obtain ⟨k, _, hk⟩ := Finset.mem_image.mp hmem
    rcases Sym2.mem_iff.mp (hk ▸ Sym2.mem_mk_left v₀ y) with h | h <;> exact hv₀_ne_ι _ h
  have hs_not : s(v₀, ι j) ∉ E₀ := hv₀_not_E₀ (ι j)
  have hE_eq : G.edgeFinset = insert s(v₀, ι j) E₀ := by
    symm; refine Finset.eq_of_subset_of_card_le
      (Finset.insert_subset (mem_edgeFinset.mpr hz) hE₀_sub) ?_
    rw [Finset.card_insert_of_notMem hs_not, Finset.card_image_of_injective _ hedgeMap_inj,
      Finset.card_univ, Fintype.card_fin, hcardE]; omega
  have hadj_v₀ : ∀ y : V, G.Adj v₀ y ↔ y = ι j := fun y ↦ by
    rw [← mem_edgeSet, ← mem_edgeFinset, hE_eq, Finset.mem_insert, Sym2.eq_iff]
    refine ⟨?_, fun h ↦ h ▸ Or.inl (Or.inl ⟨rfl, rfl⟩)⟩
    rintro ((⟨_, rfl⟩ | ⟨hvy, _⟩) | hyE₀)
    · rfl
    · exact False.elim ((G.ne_of_adj hz) hvy)
    · exact False.elim (hv₀_not_E₀ y hyE₀)
  have hadj_ι : ∀ a c : Fin n, G.Adj (ι a) (ι c) ↔ (pathGraph n).Adj a c := fun a c ↦ by
    rw [← mem_edgeSet, ← mem_edgeFinset, hE_eq, Finset.mem_insert, Sym2.eq_iff, pathGraph_adj]
    constructor
    · rintro ((⟨h1', _⟩ | ⟨_, h2'⟩) | hac)
      · exact False.elim (hv₀_ne_ι a h1'.symm)
      · exact False.elim (hv₀_ne_ι c h2'.symm)
      · obtain ⟨k, _, hk⟩ := Finset.mem_image.mp hac
        rcases Sym2.eq_iff.mp hk with ⟨h1', h2'⟩ | ⟨h1', h2'⟩ <;>
          [left; right] <;> have := Fin.mk.inj (hinj h1') <;>
          have := Fin.mk.inj (hinj h2') <;> omega
    · rintro (hac | hac)
      · right; refine Finset.mem_image.mpr ⟨⟨a.1, by omega⟩, Finset.mem_univ _, ?_⟩
        dsimp only [edgeMap]; rw [Sym2.eq_iff]
        exact Or.inl ⟨congrArg ι (Fin.ext rfl), congrArg ι (Fin.ext (by dsimp only; exact hac))⟩
      · right; refine Finset.mem_image.mpr ⟨⟨c.1, by omega⟩, Finset.mem_univ _, ?_⟩
        dsimp only [edgeMap]; rw [Sym2.eq_iff]
        exact Or.inr ⟨congrArg ι (Fin.ext rfl), congrArg ι (Fin.ext (by dsimp only; exact hac))⟩
  have hdeg_v₀ : G.degree v₀ = 1 := by
    have hnb : G.neighborFinset v₀ = {ι j} := by
      ext y; rw [mem_neighborFinset, Finset.mem_singleton, hadj_v₀]
    rw [← card_neighborFinset_eq_degree, hnb, Finset.card_singleton]
  have hdeg_ι : ∀ a : Fin n,
      G.degree (ι a) = (pathGraph n).degree a + if a = j then 1 else 0 := fun a ↦ by
    rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree]
    have herase : ((G.neighborFinset (ι a)).erase v₀).card =
        ((pathGraph n).neighborFinset a).card := by
      refine (Finset.card_bij (fun c _ ↦ ι c) (fun c hc ↦ Finset.mem_erase.mpr
          ⟨(hv₀_ne_ι c).symm, (mem_neighborFinset G _ _).mpr
            ((hadj_ι a c).mpr ((mem_neighborFinset _ _ _).mp hc))⟩)
        (fun _ _ _ _ h ↦ hinj h) fun y hy ↦ ?_).symm
      obtain ⟨c, rfl⟩ := hmem_S_of_ne y (Finset.ne_of_mem_erase hy)
      exact ⟨c, (mem_neighborFinset _ _ _).mpr
        ((hadj_ι a c).mp ((mem_neighborFinset G _ _).mp (Finset.mem_of_mem_erase hy))), rfl⟩
    by_cases haj : a = j
    · subst haj
      rw [ite_eq_left rfl, ← Finset.card_erase_add_one ((mem_neighborFinset G _ _).mpr hz.symm),
        herase]
    · have hv₀_not : v₀ ∉ G.neighborFinset (ι a) := fun h ↦ by
        rw [mem_neighborFinset, adj_comm, hadj_v₀] at h; exact haj (hinj h)
      rw [ite_eq_right haj, add_zero, ← herase, Finset.erase_eq_of_notMem hv₀_not]
  have hj_bounds : 1 ≤ j.1 ∧ j.1 < n - 1 := by
    by_contra hj_bad
    have hj_end : j.1 = 0 ∨ j.1 = n - 1 := by omega
    have hdeg_all : ∀ x : V, G.degree x ≤ 2 := fun x ↦ by
      by_cases hx : x = v₀
      · rw [hx, hdeg_v₀]; omega
      · obtain ⟨a, rfl⟩ := hmem_S_of_ne x hx
        rw [hdeg_ι a, degree_pathGraph (by omega : 2 ≤ n) a]
        rcases hj_end with h0 | hn1 <;> by_cases ha : a = j
        · rw [ha, ite_eq_left (Or.inl h0), ite_eq_left rfl]
        · rw [ite_eq_right ha]; split_ifs <;> omega
        · rw [ha, ite_eq_left (Or.inr hn1), ite_eq_left rfl]
        · rw [ite_eq_right ha]; split_ifs <;> omega
    obtain ⟨u₀, hu₀⟩ := h3; linarith [hdeg_all u₀]
  have hj0 : (⟨0, by omega⟩ : Fin n) ≠ j := fun h ↦ by
    have := congrArg Fin.val h; dsimp only at this; omega
  have hjlast : (⟨n - 1, by omega⟩ : Fin n) ≠ j := fun h ↦ by
    have := congrArg Fin.val h; dsimp only at this; omega
  have hsum_V : ∀ g : V → ℝ, g v₀ = 0 → (∑ x : V, g x) = ∑ k : Fin n, g (ι k) := fun g hg0 ↦ by
    have hV : (Finset.univ : Finset V) = insert v₀ S := by
      ext x; simp only [Finset.mem_univ, Finset.mem_insert, true_iff]
      by_cases hx : x = v₀
      · exact Or.inl hx
      · obtain ⟨k, rfl⟩ := hmem_S_of_ne x hx
        exact Or.inr (Finset.mem_image_of_mem _ (Finset.mem_univ k))
    rw [hV, Finset.sum_insert hv₀_not_S, hg0, zero_add,
      Finset.sum_image (fun _ _ _ _ h ↦ hinj h)]
  refine ⟨ι, v₀, j, hj_bounds.1, hj_bounds.2, ?_, ?_, ?_, h1, ?_, ?_, ?_, ?_⟩
  · rw [mem_dirichletBoundary_iff, isPendant_iff]; exact hdeg_v₀
  · rw [mem_dirichletBoundary_iff, isPendant_iff, hdeg_ι,
      degree_pathGraph (by omega : 2 ≤ n) ⟨0, by omega⟩, ite_eq_left (Or.inl rfl), ite_eq_right hj0]
  · rw [mem_dirichletBoundary_iff, isPendant_iff, hdeg_ι,
      degree_pathGraph (by omega : 2 ≤ n) ⟨n - 1, by omega⟩, ite_eq_left (Or.inr rfl),
      ite_eq_right hjlast]
  · rw [mem_dirichletInterior_iff, isPendant_iff, hdeg_ι,
      degree_pathGraph (by omega : 2 ≤ n) j, ite_eq_right (by omega), ite_eq_left rfl]; omega
  · intro f hf0 p hp
    rw [pEdgeEnergy_def, hE_eq, Finset.sum_insert hs_not, pEdgeEnergy_def,
      sum_edgeFinset_pathGraph (fun x y ↦ |(f ∘ ι) x - (f ∘ ι) y| ^ p)
        (fun x y ↦ by rw [abs_sub_comm])]
    simp only [Sym2.lift_mk, hf0, zero_sub, abs_neg]
    rw [add_comm, Finset.sum_image (g := edgeMap) (fun _ _ _ _ h ↦ hedgeMap_inj h)]; rfl
  · intro f hf0 p hp
    rw [pVertexNormPow_def, pVertexNormPow_def,
      hsum_V _ (by rw [hf0, abs_zero, Real.zero_rpow hp.ne', mul_zero])]
    rfl
  · intro f hf0
    rw [pVertexNormPow_def, pVertexNormPow_def,
      hsum_V (fun x ↦ (G.degree x : ℝ) * |f x| ^ (2 : ℝ))
        (by rw [hf0, abs_zero, Real.zero_rpow two_ne_zero, mul_zero])]
    have hcalc : (∑ k : Fin n, (G.degree (ι k) : ℝ) * |f (ι k)| ^ (2 : ℝ)) =
        (∑ k : Fin n, ((pathGraph n).degree k : ℝ) * |(f ∘ ι) k| ^ (2 : ℝ)) +
          ∑ k : Fin n,
            (if k = j then (1 : ℝ) else 0) * |(f ∘ ι) k| ^ (2 : ℝ) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [hdeg_ι k]; push_cast; split_ifs <;> simp [Function.comp_apply]; ring
    rw [hcalc]; congr 1
    rw [Finset.sum_eq_single j (fun k _ hkj ↦ by simp [hkj]) (by simp)]
    simp [Function.comp_apply]

/-- **Theorem `thm-FK-E`**: for any connected graph `G` with nonempty boundary with `n ≥ 4`
edges and `p > 1`, `λ_{1,p}(T_{n,3}) ≤ λ_{1,p}(G)` with equality iff `G ≃g T_{n,3}`. -/
theorem thm_FK_E {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hConn : G.Connected) (hB : (G.dirichletBoundary).Nonempty) {n : ℕ} (hn : 4 ≤ n)
    (hcard : G.edgeFinset.card = n) {p : ℝ} (hp : 1 < p) :
    (tadpoleGraph n 3).dirichletPEigenvalue p ≤ G.dirichletPEigenvalue p ∧
      (G.dirichletPEigenvalue p = (tadpoleGraph n 3).dirichletPEigenvalue p ↔
        Nonempty (G ≃g tadpoleGraph n 3)) := by
  classical
  by_cases hdeg : ∀ x : V, G.degree x ≤ 2
  · obtain ⟨e⟩ := nonempty_iso_pathGraph_of_edgeFinset_of_degree_le_two hConn hB hn hcard hdeg
    refine fk_iff_of_lt_or_iso (fun ⟨e'⟩ ↦ e'.dirichletPEigenvalue_eq p) (Or.inl ?_)
    rw [e.dirichletPEigenvalue_eq p]
    exact dirichletPEigenvalue_tadpoleGraph_three_lt_pathGraph_succ hn hp
  · push Not at hdeg
    obtain ⟨u₀, hu₀⟩ := hdeg
    have h3 : ∃ u₀ : V, 3 ≤ G.degree u₀ := ⟨u₀, by omega⟩
    have hV4 := four_le_card_of_four_le_edgeFinset hB (by omega : 4 ≤ G.edgeFinset.card)
    have hInt := dirichletInterior_nonempty_of_four_le_card hConn hV4
    obtain ⟨hInt1, _⟩ := card_dirichletInterior_le_of_exists_three_le_degree hConn hB hn hcard h3
    have hp_pos : 0 < p := zero_lt_one.trans hp
    obtain ⟨f, heig, hf_pos⟩ :=
      G.exists_pos_firstDirichletPEigenfunction hConn hInt (fun _ _ ↦ zero_lt_one) hp
    obtain ⟨b, m, w, hb, hmI, hm_max, hw, hw1⟩ :=
      exists_boundary_max_shortest_walk hConn hB hInt heig.1 hf_pos
    obtain ⟨v₁, hv₁_not, hm_adj⟩ := exists_not_mem_support_adj_end_of_two_le_degree hw hw1
      (two_le_degree_of_mem_dirichletInterior hConn (by omega) hmI)
    have hw_le := shortest_walk_length_le_sub_two_of_edgeFinset hConn hB hn hcard h3 hb hmI hw
      hv₁_not hm_adj
    rcases lt_or_eq_of_le hw_le with hw3 | hw2
    · exact fk_iff_of_lt_or_iso (fun ⟨e'⟩ ↦ e'.dirichletPEigenvalue_eq p) (Or.inl
        (dirichletPEigenvalue_tadpole_three_lt_of_walk_le_sub_three hn hp heig hf_pos hm_max
          w hw hw1 (by omega) hmI hb hInt1))
    · have hV_ge : n ≤ Fintype.card V := by have := walk_add_two_le_card hw hv₁_not; omega
      have hV_le : Fintype.card V ≤ n + 1 := by
        have := connected_card_le_card_edgeFinset_add_one hConn; omega
      rcases eq_or_lt_of_le hV_ge with hVn | hVn1
      · exact thm_FK_V hConn hB hn hVn.symm hp
      · obtain ⟨ι, v₀, j, _, _, hv₀B, hι0B, hιlastB, h1m, hιjI, hE_eq, hN_eq, _⟩ :=
          walk_sub_two_card_add_one hConn hn (by omega) hcard h3 hb hw hw2 hv₁_not hm_adj
        obtain ⟨hf'_mem, hf'_ne⟩ := pathGraph_comp_mem_ne hn
          (heig.1 _ hι0B) (heig.1 _ hιlastB) h1m (hf_pos m hmI)
        have hE_lt : (pathGraph n).pEdgeEnergy p (f ∘ ι) < G.pEdgeEnergy p f := by
          rw [hE_eq f (heig.1 v₀ hv₀B) p hp_pos]
          linarith [Real.rpow_pos_of_pos (abs_pos.mpr (hf_pos _ hιjI).ne') p]
        have hP_lt_G : (pathGraph n).dirichletPEigenvalue p < G.dirichletPEigenvalue p := by
          rw [dirichletPEigenvalue_def, dirichletPEigenvalue_def]
          exact first_lt_of_pEdgeEnergy (fun _ ↦ zero_le_one) (fun _ _ ↦ zero_lt_one) hp_pos heig
            hf'_mem hf'_ne (hN_eq f (heig.1 v₀ hv₀B) p hp_pos).le (Or.inl hE_lt)
        exact fk_iff_of_lt_or_iso (fun ⟨e'⟩ ↦ e'.dirichletPEigenvalue_eq p) (Or.inl
          ((dirichletPEigenvalue_tadpoleGraph_three_lt_pathGraph_succ hn hp).trans
            ((dirichletPEigenvalue_pathGraph_succ_lt hn hp).trans hP_lt_G)))

private lemma normDirichletEigenvalue_lt_one_of_adj_interior {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hConn : G.Connected) (h2 : 2 ≤ Fintype.card V)
    {u v : V} (hadj : G.Adj u v) (hu : u ∈ G.dirichletInterior) (hv : v ∈ G.dirichletInterior) :
    G.normDirichletEigenvalue < 1 := by
  classical
  let U : Finset V := {u, v}
  let g : V → ℝ := fun x ↦ if x ∈ U then 1 else 0
  have hg_mem : g ∈ G.dirichletSpace := G.ite_mem_dirichletSpace_of_subset fun x hx ↦ by
    rcases Finset.mem_insert.mp hx with rfl | hx'
    · exact hu
    · rwa [Finset.mem_singleton.mp hx']
  have hg_ne : g ≠ 0 := fun h0 ↦ by have h := congrFun h0 u; simp [g, U] at h
  have hne : u ≠ v := G.ne_of_adj hadj
  have hcut_lt : G.edgeCutCount U < G.degree u + G.degree v := by
    rw [G.edgeCutCount_eq_card_filter]
    let S := (({u} : Finset V) ×ˢ (G.neighborFinset u).erase v) ∪
      (({v} : Finset V) ×ˢ (G.neighborFinset v).erase u)
    have hsub : Finset.univ.filter (fun p : V × V ↦ p.1 ∈ U ∧ p.2 ∉ U ∧ G.Adj p.1 p.2) ⊆ S := by
      rintro ⟨a, b⟩ h
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, U, Finset.mem_insert,
        Finset.mem_singleton, not_or] at h
      rcases h with ⟨rfl | rfl, ⟨hbu, hbv⟩, hab⟩
      · exact Finset.mem_union_left _ (Finset.mem_product.mpr ⟨Finset.mem_singleton_self _,
          Finset.mem_erase.mpr ⟨hbv, (mem_neighborFinset G _ _).mpr hab⟩⟩)
      · exact Finset.mem_union_right _ (Finset.mem_product.mpr ⟨Finset.mem_singleton_self _,
          Finset.mem_erase.mpr ⟨hbu, (mem_neighborFinset G _ _).mpr hab⟩⟩)
    have hcard_le := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    simp only [Finset.card_product, Finset.card_singleton, one_mul,
      Finset.card_erase_of_mem ((mem_neighborFinset G u v).mpr hadj),
      Finset.card_erase_of_mem ((mem_neighborFinset G v u).mpr hadj.symm),
      card_neighborFinset_eq_degree] at hcard_le
    have := two_le_degree_of_mem_dirichletInterior hConn h2 hu; omega
  have hN :
      pVertexNormPow (fun x ↦ (G.degree x : ℝ)) 2 g = (G.degree u : ℝ) + (G.degree v : ℝ) := by
    rw [pVertexNormPow_indicator _ two_pos U, Finset.sum_pair hne]
  have hN_pos : 0 < (G.degree u : ℝ) + (G.degree v : ℝ) := by
    have := two_le_degree_of_mem_dirichletInterior hConn h2 hu; positivity
  rw [normDirichletEigenvalue_def]
  refine (G.firstDirichletPEigenvalue_le_pRayleigh (fun _ ↦ Nat.cast_nonneg _) 2
    hg_mem hg_ne).trans_lt ?_
  rw [pRayleigh_def, G.pEdgeEnergy_indicator_eq_edgeCutCount two_pos U, hN, div_lt_one hN_pos]
  exact_mod_cast hcut_lt

/-- **Theorem `thm-KU`**: for any connected graph `G` with nonempty boundary and `n ≥ 4` edges,
`λ̃₁(T_{n,3}) ≤ λ̃₁(G)` with equality iff `G ≃g T_{n,3}`. -/
theorem thm_KU {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hConn : G.Connected) (hB : (G.dirichletBoundary).Nonempty) {n : ℕ} (hn : 4 ≤ n)
    (hcard : G.edgeFinset.card = n) :
    (tadpoleGraph n 3).normDirichletEigenvalue ≤ G.normDirichletEigenvalue ∧
      (G.normDirichletEigenvalue = (tadpoleGraph n 3).normDirichletEigenvalue ↔
        Nonempty (G ≃g tadpoleGraph n 3)) := by
  classical
  refine fk_iff_of_lt_or_iso (fun ⟨e'⟩ ↦ e'.normDirichletEigenvalue_eq) ?_
  by_cases hdeg : ∀ x : V, G.degree x ≤ 2
  · obtain ⟨e⟩ := nonempty_iso_pathGraph_of_edgeFinset_of_degree_le_two hConn hB hn hcard hdeg
    left; rw [e.normDirichletEigenvalue_eq]
    exact normDirichletEigenvalue_tadpoleGraph_three_lt_pathGraph_succ hn
  · push Not at hdeg
    obtain ⟨u₀, hu₀⟩ := hdeg
    have h3 : ∃ u₀ : V, 3 ≤ G.degree u₀ := ⟨u₀, by omega⟩
    have hV4 := four_le_card_of_four_le_edgeFinset hB (by omega : 4 ≤ G.edgeFinset.card)
    have hInt := dirichletInterior_nonempty_of_four_le_card hConn hV4
    let μ : V → ℝ := fun x ↦ (G.degree x : ℝ)
    let μ_T : Fin n → ℝ := fun k ↦ ((tadpoleGraph n 3).degree k : ℝ)
    have hμ : ∀ x ∈ G.dirichletInterior, 0 < μ x := fun x hx ↦ Nat.cast_pos.mpr
      (by have := two_le_degree_of_mem_dirichletInterior hConn (by omega) hx; omega)
    have hμT : ∀ k ∈ (tadpoleGraph n 3).dirichletInterior, 0 < μ_T k := fun k _ ↦
      Nat.cast_pos.mpr (tadpoleGraph_degree_pos (by omega) (by omega) k)
    obtain ⟨f, heig, hf_pos⟩ := G.exists_pos_firstDirichletPEigenfunction hConn hInt hμ one_lt_two
    obtain ⟨b, m, w, hb, hmI, hm_max, hw, hw1⟩ :=
      exists_boundary_max_shortest_walk hConn hB hInt heig.1 hf_pos
    obtain ⟨v₁, hv₁_not, hm_adj⟩ := exists_not_mem_support_adj_end_of_two_le_degree hw hw1
      (two_le_degree_of_mem_dirichletInterior hConn (by omega) hmI)
    have hw_le := shortest_walk_length_le_sub_two_of_edgeFinset hConn hB hn hcard h3 hb hmI hw
      hv₁_not hm_adj
    rcases lt_or_eq_of_le hw_le with hw3 | hw2
    · left; rw [normDirichletEigenvalue_def, normDirichletEigenvalue_def]
      refine firstDirichletPEigenvalue_tadpole_three_lt_of_walk_le_sub_three hn hμ
        (fun _ ↦ Nat.cast_nonneg _) hμT one_lt_two heig hf_pos hm_max w hw hw1 (by omega) hmI
        (heig.1 b hb) 2 (fun r hr1 hrw ↦ by
          have hrI := shortest_walk_getVert_mem_dirichletInterior hw hmI hr1 (by omega)
          dsimp only [μ]
          exact_mod_cast two_le_degree_of_mem_dirichletInterior hConn (by omega) hrI)
        (fun k hki hkn ↦ by
          rw [degree_tadpoleGraph (by omega) (by omega) k,
            ite_eq_right (by omega), ite_eq_right (by omega)]; norm_num) ?_
      have hsub := G.two_mul_card_edgeFinset_sub_boundary
      have hB1 := hB.card_pos
      have hG_deg_le : ∑ x ∈ G.dirichletInterior, μ x ≤ 2 * (n : ℝ) - 1 := by
        have h1 : (∑ x ∈ G.dirichletInterior, (G.degree x : ℝ)) ≤ ((2 * n - 1 : ℕ) : ℝ) := by
          exact_mod_cast (by omega : ∑ x ∈ G.dirichletInterior, G.degree x ≤ 2 * n - 1)
        rwa [Nat.cast_sub (by omega), Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] at h1
      let i : ℕ := n - w.length
      have hi_gt : 3 ≤ i := by omega
      have hi_lt : i < n := by omega
      have hT_sum : ∑ k : Fin i, μ_T ⟨k.1, by omega⟩ = 2 * (i : ℝ) + 1 := by
        have hpt : ∀ k : Fin i,
            μ_T ⟨k.1, by omega⟩ = (2 : ℝ) + if k = ⟨2, by omega⟩ then 1 else 0 := fun k ↦ by
          have hk := k.2
          change ((tadpoleGraph n 3).degree ⟨k.1, by omega⟩ : ℝ) = _
          rw [degree_tadpoleGraph (by omega) (by omega)]
          by_cases hk2 : k.1 = 2
          · rw [ite_eq_right (show k.1 ≠ n - 1 by omega), ite_eq_left hk2,
              ite_eq_left (Fin.ext hk2 : k = ⟨2, by omega⟩)]
            norm_num
          · rw [ite_eq_right (show k.1 ≠ n - 1 by omega), ite_eq_right hk2,
              ite_eq_right (fun h ↦ hk2 (congrArg Fin.val h))]; norm_num
        simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]; ring
      rw [hT_sum, Nat.cast_sub hw1, Nat.cast_one, show (i : ℝ) = (n : ℝ) - (w.length : ℝ) from by
        dsimp only [i]; rw [Nat.cast_sub (by omega)]]
      linarith
    · have hV_ge : n ≤ Fintype.card V := by have := walk_add_two_le_card hw hv₁_not; omega
      have hV_le : Fintype.card V ≤ n + 1 := by
        have := connected_card_le_card_edgeFinset_add_one hConn; omega
      rcases eq_or_lt_of_le hV_ge with hVn | hVn1
      · rcases walk_sub_two_graph_cases hn hVn.symm hb hw hw2 hv₁_not hm_adj with
          he | ⟨hn5, ⟨e⟩⟩ | he3 | ⟨_, H, e, _, _, hT3, _, _, _, hadj03, _⟩
        · obtain ⟨e⟩ := he
          exfalso; have hE := e.card_edgeFinset_eq
          rw [hcard, card_edgeFinset_pathGraph (by omega)] at hE; omega
        · left; rw [e.normDirichletEigenvalue_eq]
          exact normDirichletEigenvalue_tadpoleGraph_three_lt_four hn5
        · exact Or.inr he3
        · exfalso
          have hsub : (tadpoleGraph n 3).edgeFinset ⊆ H.edgeFinset := fun ed hed ↦ by
            induction ed using Sym2.ind with
            | _ x y => exact mem_edgeFinset.mpr (hT3 (mem_edgeFinset.mp hed))
          have hs03_H : s((⟨0, by omega⟩ : Fin n), ⟨3, by omega⟩) ∈ H.edgeFinset :=
            mem_edgeFinset.mpr hadj03
          have hs03_not : s((⟨0, by omega⟩ : Fin n), ⟨3, by omega⟩) ∉
              (tadpoleGraph n 3).edgeFinset := by
            rw [mem_edgeFinset, mem_edgeSet, tadpoleGraph_adj]; dsimp only; omega
          have hcard_lt := Finset.card_lt_card
            (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, fun heq ↦ hs03_not (heq ▸ hs03_H)⟩)
          rw [e.card_edgeFinset_eq, hcard, card_edgeFinset_tadpoleGraph (by omega) (by omega)]
            at hcard_lt; omega
      · left
        obtain ⟨ι, v₀, j, _, _, hv₀B, hι0B, hιlastB, h1m, hιjI, hE_eq, _, hN_eq⟩ :=
          walk_sub_two_card_add_one hConn hn (by omega) hcard h3 hb hw hw2 hv₁_not hm_adj
        obtain ⟨hf'_mem, hf'_ne⟩ := pathGraph_comp_mem_ne hn
          (heig.1 _ hι0B) (heig.1 _ hιlastB) h1m (hf_pos m hmI)
        have hG_lt_one := normDirichletEigenvalue_lt_one_of_adj_interior hConn (by omega)
          (w.adj_getVert_succ (by omega))
          (shortest_walk_getVert_mem_dirichletInterior hw hmI le_rfl (by omega))
          (shortest_walk_getVert_mem_dirichletInterior hw hmI (by omega) (by omega))
        let A : ℝ := (pathGraph n).pEdgeEnergy 2 (f ∘ ι)
        let B : ℝ := pVertexNormPow (fun k ↦ ((pathGraph n).degree k : ℝ)) 2 (f ∘ ι)
        let c : ℝ := |f (ι j)| ^ 2
        have hG_eq : G.normDirichletEigenvalue = (A + c) / (B + c) := by
          rw [normDirichletEigenvalue_def, ← heig.pRayleigh_eq two_pos hμ, pRayleigh_def,
            hE_eq f (heig.1 v₀ hv₀B) 2 two_pos, hN_eq f (heig.1 v₀ hv₀B)]
          simp only [Real.rpow_two]; rfl
        have hB_pos : 0 < B := pVertexNormPow_pos_of_mem_dirichletSpace (fun k hk ↦ by
            rw [degree_pathGraph_of_mem_dirichletInterior (by omega : 3 ≤ n) hk]; norm_num)
          two_ne_zero hf'_mem hf'_ne
        have hc_pos : 0 < c := sq_pos_of_pos (abs_pos.mpr (hf_pos _ hιjI).ne')
        have hAB : A < B := by
          have h1 : (A + c) / (B + c) < 1 := hG_eq ▸ hG_lt_one
          rw [div_lt_one (by linarith)] at h1; linarith
        have hfrac_lt : A / B < G.normDirichletEigenvalue := by
          rw [hG_eq, div_lt_div_iff₀ hB_pos (by linarith)]; nlinarith
        have hP_le : (pathGraph n).normDirichletEigenvalue ≤ A / B := by
          rw [normDirichletEigenvalue_def]
          exact (pathGraph n).firstDirichletPEigenvalue_le_pRayleigh
            (fun _ ↦ Nat.cast_nonneg _) 2 hf'_mem hf'_ne
        exact (normDirichletEigenvalue_tadpoleGraph_three_lt_pathGraph_succ hn).trans
          ((normDirichletEigenvalue_pathGraph_succ_lt hn).trans (hP_le.trans_lt hfrac_lt))

/-- Unconditional non-degenerate joint-hypothesis witness: `tadpoleGraph 4 3` is a connected
graph on `4` vertices and `4` edges with nonempty Dirichlet boundary (`{3}`) and nonempty
Dirichlet interior (`{0, 1, 2}`). -/
theorem nonvacuity_tadpoleGraph_four_three :
    (tadpoleGraph 4 3).Connected ∧ (tadpoleGraph 4 3).dirichletBoundary.Nonempty ∧
      (tadpoleGraph 4 3).dirichletInterior.Nonempty ∧ Fintype.card (Fin 4) = 4 ∧
      (tadpoleGraph 4 3).edgeFinset.card = 4 :=
  ⟨tadpoleGraph_connected (by omega) (by omega),
    dirichletBoundary_tadpoleGraph_nonempty (by omega) (by omega),
    dirichletInterior_tadpoleGraph_nonempty (by omega) (by omega),
    Fintype.card_fin 4, card_edgeFinset_tadpoleGraph (by omega) (by omega)⟩

end MainPGeOne

end Papers.arxiv_2603_20814

