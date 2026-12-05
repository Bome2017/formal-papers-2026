module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Zhe Wei, Zhenzhen Lou, Changxiang He, "Signless Laplacian spectral conditions: Forbidden 4-cycle
and star embeddings", arXiv:2601.17726 (v1), https://arxiv.org/abs/2601.17726. Original paper
copyright (c) 2026 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2601_17726/README.md. -/

public import Papers.arxiv_2601_17726.EdgeSwapClaims
public import Papers.arxiv_2601_17726.ZhaiXueLou

/-!
# Adjacency-Spectral Helpers and Section 1 Star/Cycle Spectral Bounds

Formalizes the shared adjacency-spectral reduction lemmas and the Section 1 star-embedding and
star-or-$C_4$ theorems of Wang–Guo (2024) and Wang (2024) inside `Papers.arxiv_2601_17726`:

1. **Adjacency-spectral helpers**: component reduction
   (`exists_connectedComponent_adjSpectralRadius_eq`), reduction to the non-isolated induced
   subgraph (`adjSpectralRadius_le_nonIsolatedSubgraph`), and two-walk degree forcing in
   $C_4$-free connected graphs (`exists_degree_ge_of_free_cycleGraph_four`).
2. **Wang–Guo (2024) signless Laplacian star-embedding theorem** (`thm_wang_guo_of_le`,
   `thm_wang_guo`): for `m ≥ max (k ^ 2 / 2 + 6 * k + 3, 7 * k + 25)` and `q(G) ≥ m - k + 1`,
   `G` contains `starGraph (0 : Fin (m - k + 1))`.
3. **Wang (2024) adjacency spectral star-or-$C_4$ theorem** (`thm_wang_11_of_le`, `thm_wang_11`):
   for `m ≥ max ((k ^ 2 + 2 * k + 2) ^ 2 + k + 1, (2 * k + 3) ^ 2 + k + 1)` and `√(m - k) ≤ ρ(G)`,
   `G` contains `starGraph (0 : Fin (m - k + 1))` or `cycleGraph 4`.

## Main declarations

- `Papers.arxiv_2601_17726.exists_connectedComponent_adjSpectralRadius_eq`,
  `Papers.arxiv_2601_17726.adjSpectralRadius_le_nonIsolatedSubgraph`,
  `Papers.arxiv_2601_17726.exists_degree_ge_of_free_cycleGraph_four`.
- `Papers.arxiv_2601_17726.thm_wang_guo_of_le`, `Papers.arxiv_2601_17726.thm_wang_guo`.
- `Papers.arxiv_2601_17726.thm_wang_11_of_le`, `Papers.arxiv_2601_17726.thm_wang_11`.

## Source correspondence

Corresponds to Section 1 (`\label{se-1}`, `\label{thm:wang-guo}` lines 120–123 and `\label{Wang-11}`
lines 104–106) of
`The_Q-spectral_existation_of_C4-submittied-5.tex`
(`arXiv:2601.17726v1`).

## Formalization Notes

None (in `\label{thm:wang-guo}` and `\label{Wang-11}`, the second threshold branch of the `max`
already suffices for the proof, recorded explicitly via `thm_wang_guo_of_le` and
`thm_wang_11_of_le`).
-/

public section

namespace Papers.arxiv_2601_17726

open SimpleGraph
open scoped Finset Matrix

/-! ### 1. Adjacency-Spectral Helpers -/

section AdjacencyHelpers

private lemma adjMatrix_induce_mulVec_of_neighborSet_subset {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {S : Set V} [Fintype S]
    [DecidableRel (G.induce S).Adj] (hsub : ∀ u : S, G.neighborSet u.1 ⊆ S) {x : V → ℝ} {r : ℝ}
    (heig : G.adjMatrix ℝ *ᵥ x = r • x) :
    (G.induce S).adjMatrix ℝ *ᵥ (fun u : S ↦ x u.1) = r • (fun u : S ↦ x u.1) := by
  classical
  ext u
  have hmap : ((G.induce S).neighborFinset u).map ⟨Subtype.val, Subtype.val_injective⟩ =
      G.neighborFinset u.1 := by
    ext w'; simp only [Finset.mem_map, Function.Embedding.coeFn_mk, mem_neighborFinset,
      Subtype.exists]
    exact ⟨fun ⟨_, _, hw, rfl⟩ ↦ hw, fun hw ↦ ⟨w', hsub u hw, hw, rfl⟩⟩
  have hnbr : ∑ w ∈ (G.induce S).neighborFinset u, x w.1 = ∑ w' ∈ G.neighborFinset u.1, x w' := by
    rw [← hmap, Finset.sum_map]; rfl
  have hrow := congrFun heig u.1
  rw [adjMatrix_mulVec_apply, Pi.smul_apply, smul_eq_mul] at hrow
  rw [adjMatrix_mulVec_apply, Pi.smul_apply, smul_eq_mul, hnbr]; exact hrow

/-- Any nonempty finite simple graph has a connected component attaining the full adjacency
spectral radius `G.adjSpectralRadius`. -/
theorem exists_connectedComponent_adjSpectralRadius_eq {V : Type*} [Fintype V]
    [DecidableEq V] [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    ∃ C : G.ConnectedComponent, (G.induce C.supp).Connected ∧
      (G.induce C.supp).adjSpectralRadius = G.adjSpectralRadius := by
  obtain ⟨x, hx_nn, hx1, heig⟩ := G.exists_unit_nonneg_eigenvector_adjSpectralRadius
  obtain ⟨v₀, hv₀⟩ := Function.ne_iff.mp (fun h0 ↦ by simp [h0] at hx1 : x ≠ 0)
  let C : G.ConnectedComponent := G.connectedComponentMk v₀
  have hC_conn : (G.induce C.supp).Connected := C.connected_toSimpleGraph
  refine ⟨C, hC_conn, (hC_conn.eq_adjSpectralRadius_of_nonneg_mulVec_eq_smul (fun u ↦ hx_nn u.1)
    (fun h0 ↦ hv₀ (congrFun h0 ⟨v₀, ConnectedComponent.connectedComponentMk_mem⟩))
    (adjMatrix_induce_mulVec_of_neighborSet_subset
      (S := C.supp) (fun u _ hw ↦ C.mem_supp_of_adj_mem_supp u.2 hw) heig)).symm⟩

/-- Deleting isolated vertices from a graph with positive adjacency spectral radius does not
decrease `adjSpectralRadius`. -/
theorem adjSpectralRadius_le_nonIsolatedSubgraph {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hρ : 0 < G.adjSpectralRadius) :
    G.adjSpectralRadius ≤ (nonIsolatedSubgraph G).adjSpectralRadius := by
  classical
  have : Nonempty V := by by_contra! hempty; linarith [G.adjSpectralRadius_isEmpty]
  obtain ⟨x, -, hx1, heig⟩ := G.exists_unit_nonneg_eigenvector_adjSpectralRadius
  have hzero : ∀ v : V, G.degree v = 0 → x v = 0 := fun v hv ↦ by
    have hrow := congrFun heig v
    have hN : G.neighborFinset v = ∅ :=
      Finset.card_eq_zero.mp (by rw [card_neighborFinset_eq_degree, hv])
    rw [adjMatrix_mulVec_apply, Pi.smul_apply, smul_eq_mul, hN, Finset.sum_empty] at hrow
    exact (mul_eq_zero.mp hrow.symm).resolve_left hρ.ne'
  let y : {v : V | 0 < G.degree v} → ℝ := fun v ↦ x v.1
  have hy1 : y ⬝ᵥ y = 1 := by
    have hsub : ∑ v ∈ Finset.univ.filter (fun v : V ↦ 0 < G.degree v), x v * x v =
        ∑ v : {v : V | 0 < G.degree v}, y v * y v :=
      Finset.sum_subtype _ (fun _ ↦ by simp) (fun v ↦ x v * x v)
    have hsplit := Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun v : V ↦ 0 < G.degree v) (fun v ↦ x v * x v)
    have hzero_sum : ∑ v ∈ Finset.univ.filter (fun v : V ↦ ¬ 0 < G.degree v), x v * x v = 0 :=
      Finset.sum_eq_zero fun v hv ↦ by
        rw [hzero v (Nat.eq_zero_of_not_pos (Finset.mem_filter.mp hv).2), mul_zero]
    rw [dotProduct, ← hsub]; linarith only [hsplit, hzero_sum, show ∑ v : V, x v * x v = 1 from hx1]
  have hy_ne : y ≠ 0 := fun h0 ↦ by rw [h0, zero_dotProduct] at hy1; norm_num at hy1
  have hy_eig := adjMatrix_induce_mulVec_of_neighborSet_subset (S := {v : V | 0 < G.degree v})
    (fun u w hw ↦ (G.degree_pos_iff_mem_support w).mpr ((G.mem_support).mpr ⟨u.1, hw.symm⟩)) heig
  refine (nonIsolatedSubgraph G).le_adjSpectralRadius_of_dotProduct_mulVec hy_ne ?_
  rw [hy_eig, dotProduct_smul, smul_eq_mul]

private lemma sum_neighborFinset_inter_comm {W : Type*} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj] (S T : Finset W) (f : W → ℝ) :
    ∑ u ∈ S, ∑ v ∈ H.neighborFinset u ∩ T, f v =
      ∑ v ∈ T, ((H.neighborFinset v ∩ S).card : ℝ) * f v := by
  calc ∑ u ∈ S, ∑ v ∈ H.neighborFinset u ∩ T, f v
      = ∑ u ∈ S, ∑ v ∈ T, if H.Adj u v then f v else 0 := by
        refine Finset.sum_congr rfl fun u _ ↦ ?_; rw [← Finset.sum_filter]
        exact Finset.sum_congr (Finset.ext fun v ↦ by simp [mem_neighborFinset, and_comm])
          fun _ _ ↦ rfl
    _ = ∑ v ∈ T, ∑ u ∈ S, if H.Adj v u then f v else 0 := by
        rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun v _ ↦ Finset.sum_congr rfl fun u _ ↦
          if_congr (H.adj_comm u v) rfl rfl
    _ = ∑ v ∈ T, ((H.neighborFinset v ∩ S).card : ℝ) * f v := by
        refine Finset.sum_congr rfl fun v _ ↦ ?_
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
        exact congrArg (fun s : Finset W ↦ (s.card : ℝ) * f v)
          (Finset.ext fun u ↦ by simp [mem_neighborFinset, and_comm])

private lemma adjSpectralRadius_sq_le_two_walk_bound_of_free_cycleGraph_four {W : Type*}
    [Fintype W] {H : SimpleGraph W} [DecidableRel H.Adj]
    (hconn : H.Connected) (hfree : (cycleGraph 4).Free H) (hρ1 : 1 < H.adjSpectralRadius) :
    ∃ uStar : W, H.adjSpectralRadius ^ 2 ≤ (H.degree uStar : ℝ) +
      2 * ((H.edgeFinset.card : ℝ) - (H.degree uStar : ℝ)) / (H.adjSpectralRadius - 1) := by
  classical
  have : Nonempty W := hconn.nonempty
  obtain ⟨x, hx_pos, -, heig⟩ := hconn.exists_pos_unit_eigenvector_adjSpectralRadius
  obtain ⟨uStar, -, huStar⟩ := Finset.exists_max_image Finset.univ x Finset.univ_nonempty
  have hxmax : ∀ u : W, x u ≤ x uStar := fun u ↦ huStar u (Finset.mem_univ u)
  set ρ := H.adjSpectralRadius; set A := H.neighborFinset uStar
  set B := Finset.univ \ insert uStar A
  have ⟨huStar_notA, hdisjAB, huniv_split⟩ := partition_insert_neighborFinset H uStar
  have hrow : ∀ u : W, ρ * x u = ∑ v ∈ H.neighborFinset u, x v := fun u ↦ by
    have hu := congrFun heig u; rw [adjMatrix_mulVec_apply, Pi.smul_apply, smul_eq_mul] at hu
    exact hu.symm
  have hnbrA : ∀ u ∈ A, H.neighborFinset u =
      insert uStar ((H.neighborFinset u ∩ A) ∪ (H.neighborFinset u ∩ B)) := fun u hu ↦ by
    ext v; simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_inter, mem_neighborFinset, B,
      Finset.mem_sdiff, Finset.mem_univ, true_and]; refine ⟨fun huv ↦ ?_, ?_⟩
    · by_cases hv : v = uStar
      · exact Or.inl hv
      · by_cases hvA : v ∈ A <;> [exact Or.inr (Or.inl ⟨huv, hvA⟩);
          exact Or.inr (Or.inr ⟨huv, fun h ↦ h.elim hv hvA⟩)]
    · rintro (hvu | ⟨huv, _⟩ | ⟨huv, _⟩)
      · rw [hvu]; exact ((H.mem_neighborFinset uStar u).mp hu).symm
      · exact huv
      · exact huv
  have hdisj_int : ∀ u : W, Disjoint (H.neighborFinset u ∩ A) (H.neighborFinset u ∩ B) :=
    fun u ↦ Finset.disjoint_left.mpr fun z hz1 hz2 ↦
      Finset.disjoint_left.mp hdisjAB (Finset.mem_inter.mp hz1).2 (Finset.mem_inter.mp hz2).2
  have hnot_uStar : ∀ u : W, uStar ∉ (H.neighborFinset u ∩ A) ∪ (H.neighborFinset u ∩ B) :=
    fun u h ↦ by
      simp only [Finset.mem_union, Finset.mem_inter, B, Finset.mem_sdiff, Finset.mem_insert] at h
      rcases h with ⟨_, hA⟩ | ⟨_, _, hB⟩ <;> [exact huStar_notA hA; exact hB (Or.inl trivial)]
  have hdegA_split : ∀ u ∈ A,
      H.degree u = 1 + (H.neighborFinset u ∩ A).card + (H.neighborFinset u ∩ B).card :=
    fun u hu ↦ by
      rw [← H.card_neighborFinset_eq_degree u]; nth_rw 1 [hnbrA u hu]
      rw [Finset.card_insert_of_notMem (hnot_uStar u),
        Finset.card_union_of_disjoint (hdisj_int u)]; omega
  have hsumA_split : ∀ u ∈ A, ∑ v ∈ H.neighborFinset u, x v =
      x uStar + ∑ v ∈ H.neighborFinset u ∩ A, x v + ∑ w ∈ H.neighborFinset u ∩ B, x w :=
    fun u hu ↦ by
      nth_rw 1 [hnbrA u hu]
      rw [Finset.sum_insert (hnot_uStar u), Finset.sum_union (hdisj_int u)]; ring
  let dA : W → ℕ := fun u ↦ (H.neighborFinset u ∩ A).card
  have hdA_le_one : ∀ u : W, u ≠ uStar → dA u ≤ 1 := fun u hu ↦
    card_inter_neighborFinset_le_one_of_free_cycleGraph_four hfree hu
  let SA : ℝ := ∑ u ∈ A, (dA u : ℝ) * x u; let SB : ℝ := ∑ w ∈ B, (dA w : ℝ) * x w
  have hquad : ρ ^ 2 * x uStar = (A.card : ℝ) * x uStar + SA + SB := by
    calc ρ ^ 2 * x uStar = ρ * ∑ u ∈ A, x u := by rw [← hrow uStar]; ring
      _ = ∑ u ∈ A, (x uStar + ∑ v ∈ H.neighborFinset u ∩ A, x v +
            ∑ w ∈ H.neighborFinset u ∩ B, x w) := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun u hu ↦ by
            rw [hrow u, hsumA_split u hu]
      _ = (A.card : ℝ) * x uStar + SA + SB := by
          simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
            sum_neighborFinset_inter_comm]; rfl
  have hSA_diag : ∑ u ∈ A, (dA u : ℝ) * ∑ v ∈ H.neighborFinset u ∩ A, x v = SA := by
    have hstep1 : ∑ u ∈ A, (dA u : ℝ) * ∑ v ∈ H.neighborFinset u ∩ A, x v =
        ∑ u ∈ A, ∑ v ∈ H.neighborFinset u ∩ A, (dA v : ℝ) * x v := by
      refine Finset.sum_congr rfl fun u hu ↦ ?_; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun v hv ↦ ?_
      have hvA := (Finset.mem_inter.mp hv).2
      have hadj : H.Adj u v := (H.mem_neighborFinset u v).mp (Finset.mem_inter.mp hv).1
      rw [le_antisymm (hdA_le_one u fun h ↦ by rw [h] at hu; exact huStar_notA hu)
          (Finset.card_pos.mpr ⟨v, hv⟩),
        le_antisymm (hdA_le_one v fun h ↦ by rw [h] at hvA; exact huStar_notA hvA)
          (Finset.card_pos.mpr
            ⟨u, Finset.mem_inter.mpr ⟨(H.mem_neighborFinset v u).mpr hadj.symm, hu⟩⟩)]
    rw [hstep1, sum_neighborFinset_inter_comm]; refine Finset.sum_congr rfl fun v hv ↦ ?_
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp
      (hdA_le_one v fun h ↦ by rw [h] at hv; exact huStar_notA hv) with h0 | h1
    · change (dA v : ℝ) * ((dA v : ℝ) * x v) = (dA v : ℝ) * x v; simp [h0]
    · change (dA v : ℝ) * ((dA v : ℝ) * x v) = (dA v : ℝ) * x v; simp [h1]
  have hSA_bound : (ρ - 1) * SA ≤ (∑ u ∈ A, ((H.degree u - 1 : ℕ) : ℝ)) * x uStar := by
    have hρSA : ρ * SA = (∑ u ∈ A, (dA u : ℝ)) * x uStar + SA +
        ∑ u ∈ A, (dA u : ℝ) * ∑ w ∈ H.neighborFinset u ∩ B, x w := by
      calc ρ * SA = ∑ u ∈ A, (dA u : ℝ) * (ρ * x u) := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
        _ = ∑ u ∈ A, (dA u : ℝ) *
              (x uStar + ∑ v ∈ H.neighborFinset u ∩ A, x v + ∑ w ∈ H.neighborFinset u ∩ B, x w) :=
            Finset.sum_congr rfl fun u hu ↦ by rw [hrow u, hsumA_split u hu]
        _ = _ := by simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hSA_diag]
    have hAB_le : ∑ u ∈ A, (dA u : ℝ) * ∑ w ∈ H.neighborFinset u ∩ B, x w ≤
        (∑ u ∈ A, ((H.neighborFinset u ∩ B).card : ℝ)) * x uStar := by
      rw [Finset.sum_mul]; refine Finset.sum_le_sum fun u hu ↦ ?_
      have hd1 : (dA u : ℝ) ≤ 1 :=
        (Nat.cast_le.mpr (hdA_le_one u fun h ↦ by rw [h] at hu; exact huStar_notA hu)).trans_eq
          Nat.cast_one
      have hsum_w : ∑ w ∈ H.neighborFinset u ∩ B, x w ≤
          ((H.neighborFinset u ∩ B).card : ℝ) * x uStar :=
        (Finset.sum_le_sum fun w _ ↦ hxmax w).trans_eq (by simp [Finset.sum_const, nsmul_eq_mul])
      exact (mul_le_mul_of_nonneg_right hd1
        (Finset.sum_nonneg fun w _ ↦ (hx_pos w).le)).trans (by simpa using hsum_w)
    have hdeg_sum : (∑ u ∈ A, (dA u : ℝ)) + ∑ u ∈ A, ((H.neighborFinset u ∩ B).card : ℝ) =
        ∑ u ∈ A, ((H.degree u - 1 : ℕ) : ℝ) := by
      rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun u hu ↦ ?_
      have := hdegA_split u hu; dsimp only [dA]
      exact_mod_cast (by omega :
        (H.neighborFinset u ∩ A).card + (H.neighborFinset u ∩ B).card = H.degree u - 1)
    have hid : (∑ u ∈ A, ((H.degree u - 1 : ℕ) : ℝ)) * x uStar = (∑ u ∈ A, (dA u : ℝ)) * x uStar +
        (∑ u ∈ A, ((H.neighborFinset u ∩ B).card : ℝ)) * x uStar := by rw [← hdeg_sum, add_mul]
    linarith only [hρSA, hAB_le, hid, show (ρ - 1) * SA = ρ * SA - SA by ring]
  have hSB_bound : (ρ - 1) * SB ≤ (∑ w ∈ B, (H.degree w : ℝ)) * x uStar := by
    have hSB_nn : 0 ≤ SB := Finset.sum_nonneg fun w _ ↦ mul_nonneg (Nat.cast_nonneg _) (hx_pos w).le
    refine (mul_le_mul_of_nonneg_right (show ρ - 1 ≤ ρ by linarith only) hSB_nn).trans ?_
    rw [Finset.mul_sum, Finset.sum_mul]; refine Finset.sum_le_sum fun w hw ↦ ?_
    have hd1 : (dA w : ℝ) ≤ 1 :=
      (Nat.cast_le.mpr (hdA_le_one w fun h ↦ by simp [B, h] at hw)).trans_eq Nat.cast_one
    have hmul : (dA w : ℝ) * (ρ * x w) ≤ 1 * (∑ v ∈ H.neighborFinset w, x uStar) := by
      rw [hrow w]; exact mul_le_mul hd1 (Finset.sum_le_sum fun v _ ↦ hxmax v)
        (Finset.sum_nonneg fun v _ ↦ (hx_pos v).le) zero_le_one
    simpa only [one_mul, Finset.sum_const, H.card_neighborFinset_eq_degree, nsmul_eq_mul,
      mul_assoc, mul_left_comm] using hmul
  have hhand_split : (∑ u ∈ A, ((H.degree u - 1 : ℕ) : ℝ)) + ∑ w ∈ B, (H.degree w : ℝ) =
      2 * ((H.edgeFinset.card : ℝ) - (A.card : ℝ)) := by
    have hdeg_all : A.card + (∑ u ∈ A, H.degree u) + (∑ w ∈ B, H.degree w) =
        2 * H.edgeFinset.card := by
      rw [H.card_neighborFinset_eq_degree uStar, ← H.sum_degrees_eq_twice_card_edges,
        ← huniv_split, Finset.sum_insert (by simp [huStar_notA]), Finset.sum_union hdisjAB]; ring
    have hA_one : ∑ u ∈ A, (H.degree u - 1) + A.card = ∑ u ∈ A, H.degree u := by
      calc ∑ u ∈ A, (H.degree u - 1) + A.card = ∑ u ∈ A, (H.degree u - 1 + 1) := by
            rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one]
        _ = ∑ u ∈ A, H.degree u := Finset.sum_congr rfl fun u hu ↦
            Nat.sub_add_cancel (by have := hdegA_split u hu; omega)
    have hcast : ((∑ u ∈ A, (H.degree u - 1) + ∑ w ∈ B, H.degree w + 2 * A.card : ℕ) : ℝ) =
        ((2 * H.edgeFinset.card : ℕ) : ℝ) := by
      exact_mod_cast (by omega :
        ∑ u ∈ A, (H.degree u - 1) + ∑ w ∈ B, H.degree w + 2 * A.card = 2 * H.edgeFinset.card)
    push_cast at hcast; linarith only [hcast]
  have hSA_SB : (ρ - 1) * (SA + SB) ≤ 2 * ((H.edgeFinset.card : ℝ) - (A.card : ℝ)) * x uStar := by
    have hadd := add_le_add hSA_bound hSB_bound; rwa [← mul_add, ← add_mul, hhand_split] at hadd
  have hdiv : (SA + SB) / x uStar ≤ 2 * ((H.edgeFinset.card : ℝ) - (A.card : ℝ)) / (ρ - 1) := by
    rw [le_div_iff₀ (by linarith only [hρ1] : 0 < ρ - 1), div_mul_eq_mul_div,
      div_le_iff₀ (hx_pos uStar)]; linarith only [hSA_SB]
  have hρ_sq : ρ ^ 2 = (A.card : ℝ) + (SA + SB) / x uStar := by
    field_simp [(hx_pos uStar).ne']; linarith only [hquad]
  refine ⟨uStar, ?_⟩; rw [H.card_neighborFinset_eq_degree uStar] at hdiv hρ_sq
  linarith only [hdiv, hρ_sq]

/-- In a connected $C_4$-free graph `H` of size at most `m` with `m - k ≤ ρ(H) ^ 2` and
`2 * k + 3 < ρ(H)`, there exists a vertex `uStar` of degree at least `m - k`. -/
theorem exists_degree_ge_of_free_cycleGraph_four {W : Type*} [Fintype W]
    {H : SimpleGraph W} [DecidableRel H.Adj] (hconn : H.Connected) (hfree : (cycleGraph 4).Free H)
    {m k : ℕ} (hk : k ≤ m) (hm₁ : H.edgeFinset.card ≤ m)
    (hsq : (m : ℝ) - (k : ℝ) ≤ H.adjSpectralRadius ^ 2)
    (hρ_gt : 2 * (k : ℝ) + 3 < H.adjSpectralRadius) : ∃ uStar : W, m - k ≤ H.degree uStar := by
  set ρ := H.adjSpectralRadius; have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  obtain ⟨uStar, hbound⟩ := adjSpectralRadius_sq_le_two_walk_bound_of_free_cycleGraph_four
    hconn hfree (by linarith only [hρ_gt, hk_nn])
  refine ⟨uStar, ?_⟩; by_contra! hlt
  set d : ℝ := (H.degree uStar : ℝ); set r : ℝ := (m : ℝ) - (k : ℝ) - d
  have hr_ge : 1 ≤ r := by
    have hcast : d ≤ ((m - k - 1 : ℕ) : ℝ) := Nat.cast_le.mpr (by omega)
    rw [Nat.cast_sub (by omega), Nat.cast_sub hk, Nat.cast_one] at hcast
    dsimp only [r]; linarith only [hcast]
  have hρ1_pos : 0 < ρ - 1 := by linarith only [hρ_gt, hk_nn]
  have hm₁_R : (H.edgeFinset.card : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hm₁
  have h2_le : (m : ℝ) - (k : ℝ) ≤ d + 2 * ((m : ℝ) - d) / (ρ - 1) := by
    have hmul : 2 * ((H.edgeFinset.card : ℝ) - d) / (ρ - 1) ≤ 2 * ((m : ℝ) - d) / (ρ - 1) :=
      div_le_div_of_nonneg_right (by linarith only [hm₁_R]) hρ1_pos.le
    linarith only [hsq, hbound, hmul]
  have hid : (m : ℝ) - d = (k : ℝ) + r := by dsimp only [r]; ring
  have hr_div : r ≤ 2 * ((k : ℝ) + r) / (ρ - 1) := by
    rw [hid] at h2_le; dsimp only [r]; linarith only [h2_le]
  have hr_mul : r * (ρ - 1) ≤ 2 * ((k : ℝ) + r) := (le_div_iff₀ hρ1_pos).mp hr_div
  nlinarith only [hr_ge, show r * (ρ - 3) ≤ 2 * (k : ℝ) by linarith only [hr_mul], hρ_gt, hk_nn]

end AdjacencyHelpers

/-! ### 2. Wang–Guo (2024) Signless Laplacian Star-Embedding Theorem -/

section WangGuo

private lemma signlessLap_row_eq {W : Type*} [Fintype W] [DecidableEq W]
    {H : SimpleGraph W} [DecidableRel H.Adj] {x : W → ℝ} {q : ℝ}
    (heig : H.signlessLapMatrix ℝ *ᵥ x = q • x) (w : W) :
    (q - (H.degree w : ℝ)) * x w = ∑ v ∈ H.neighborFinset w, x v := by
  have hw := congrFun heig w
  rw [signlessLapMatrix_mulVec_apply, Pi.smul_apply, smul_eq_mul] at hw
  change (H.degree w : ℝ) * x w + ∑ v ∈ H.neighborFinset w, x v = q * x w at hw; linarith only [hw]

private lemma signlessLap_max_entry_gt_half_singleton {W : Type*} [Fintype W] [DecidableEq W]
    {H : SimpleGraph W} [DecidableRel H.Adj] {m k : ℕ} (hm2 : 7 * k + 25 ≤ m)
    (hm₁_le : H.edgeFinset.card ≤ m) (hH_deg_le : ∀ u : W, H.degree u ≤ m - k - 1)
    {x : W → ℝ} (hx_pos : ∀ u, 0 < x u)
    (heig : H.signlessLapMatrix ℝ *ᵥ x = H.signlessLapSpectralRadius • x)
    (hq_ge : (m : ℝ) - (k : ℝ) + 1 ≤ H.signlessLapSpectralRadius)
    {uStar : W} (hxmax : ∀ u : W, x u ≤ x uStar) (u : W) (hu : u ≠ uStar) :
    x u < x uStar / 2 := by
  set q : ℝ := H.signlessLapSpectralRadius; have hrow := signlessLap_row_eq heig
  have hqd_pos : ∀ w : W, 0 < q - (H.degree w : ℝ) := fun w ↦ by
    have hcast : (H.degree w : ℝ) ≤ ((m - k - 1 : ℕ) : ℝ) := Nat.cast_le.mpr (hH_deg_le w)
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_one] at hcast
    linarith only [hcast, hq_ge]
  let W_big : Finset W := Finset.univ.filter fun w ↦ x uStar / 2 ≤ x w
  have huStar_W : uStar ∈ W_big :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ uStar, by linarith only [hx_pos uStar]⟩
  have hW_deg : ∀ w ∈ W_big, q ≤ 3 * (H.degree w : ℝ) := fun w hw ↦ by
    have h1 : (q - (H.degree w : ℝ)) * (x uStar / 2) ≤ (q - (H.degree w : ℝ)) * x w :=
      mul_le_mul_of_nonneg_left (Finset.mem_filter.mp hw).2 (hqd_pos w).le
    have h2 : ∑ v ∈ H.neighborFinset w, x v ≤ (H.degree w : ℝ) * x uStar :=
      (Finset.sum_le_sum fun v _ ↦ hxmax v).trans_eq
        (by rw [Finset.sum_const, H.card_neighborFinset_eq_degree, nsmul_eq_mul])
    have h3 : (q - (H.degree w : ℝ)) / 2 * x uStar ≤ (H.degree w : ℝ) * x uStar := by
      linarith only [h1, h2, hrow w]
    linarith only [le_of_mul_le_mul_right h3 (hx_pos uStar)]
  have hm2_R : 7 * (k : ℝ) + 25 ≤ (m : ℝ) := by exact_mod_cast hm2
  have hW_card_le : W_big.card ≤ 6 := by
    have hsum_deg : (W_big.card : ℝ) * q ≤ 6 * (m : ℝ) := by
      have h1 : (W_big.card : ℝ) * q ≤ ∑ w ∈ W_big, 3 * (H.degree w : ℝ) := by
        rw [← nsmul_eq_mul, ← Finset.sum_const]; exact Finset.sum_le_sum fun w hw ↦ hW_deg w hw
      have h2 : ∑ w ∈ W_big, (H.degree w : ℝ) ≤ 2 * (m : ℝ) := by
        have hle := Finset.sum_le_sum_of_subset (f := fun w ↦ H.degree w) (Finset.subset_univ W_big)
        rw [H.sum_degrees_eq_twice_card_edges] at hle
        exact_mod_cast hle.trans (Nat.mul_le_mul_left 2 hm₁_le)
      rw [← Finset.mul_sum] at h1; linarith only [h1, h2]
    by_contra! hgt
    have h7 : (7 : ℝ) ≤ (W_big.card : ℝ) := by exact_mod_cast hgt
    nlinarith only [hsum_deg, h7, hq_ge, hm2_R,
      show 0 ≤ q by linarith only [hq_ge, hm2_R, show (0 : ℝ) ≤ (k : ℝ) from Nat.cast_nonneg k]]
  have hW_sub_le : ∀ w ∈ W_big,
      ∑ v ∈ H.neighborFinset w, x v ≤ ((H.degree w : ℝ) + 5) / 2 * x uStar := fun w hw ↦ by
    have hsplit : ∑ v ∈ H.neighborFinset w, x v =
        (∑ v ∈ H.neighborFinset w ∩ W_big, x v) + (∑ v ∈ H.neighborFinset w \ W_big, x v) :=
      (Finset.sum_inter_add_sum_sdiff (H.neighborFinset w) W_big x).symm
    have h1 : ∑ v ∈ H.neighborFinset w ∩ W_big, x v ≤
        ((H.neighborFinset w ∩ W_big).card : ℝ) * x uStar :=
      (Finset.sum_le_sum fun v _ ↦ hxmax v).trans_eq (by simp [Finset.sum_const, nsmul_eq_mul])
    have h2 : ∑ v ∈ H.neighborFinset w \ W_big, x v ≤
        ((H.neighborFinset w \ W_big).card : ℝ) * (x uStar / 2) :=
      (Finset.sum_le_sum fun v hv ↦ by
        have hnotW := (Finset.mem_sdiff.mp hv).2
        simp only [W_big, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hnotW
        exact hnotW.le).trans_eq (by simp [Finset.sum_const, nsmul_eq_mul])
    have ha_le : (H.neighborFinset w ∩ W_big).card ≤ 5 := by
      have hsub : H.neighborFinset w ∩ W_big ⊆ W_big.erase w := fun v hv ↦ by
        rw [Finset.mem_inter] at hv
        exact Finset.mem_erase.mpr ⟨fun hvw ↦ H.notMem_neighborFinset_self w (hvw ▸ hv.1), hv.2⟩
      exact (Finset.card_le_card hsub).trans (by rw [Finset.card_erase_of_mem hw]; omega)
    have hcard_R : ((H.neighborFinset w ∩ W_big).card : ℝ) +
        ((H.neighborFinset w \ W_big).card : ℝ) = (H.degree w : ℝ) := by
      exact_mod_cast (Finset.card_inter_add_card_sdiff (H.neighborFinset w) W_big).trans
        (H.card_neighborFinset_eq_degree w)
    have ha_R : ((H.neighborFinset w ∩ W_big).card : ℝ) ≤ 5 := by exact_mod_cast ha_le
    nlinarith only [hsplit, h1, h2, hcard_R, ha_R, hx_pos uStar]
  by_contra! hge; have huW : u ∈ W_big := Finset.mem_filter.mpr ⟨Finset.mem_univ u, hge⟩
  have hduStar : 2 * q ≤ 3 * (H.degree uStar : ℝ) + 5 := by
    have h1 : (q - (H.degree uStar : ℝ)) * x uStar ≤ ((H.degree uStar : ℝ) + 5) / 2 * x uStar := by
      linarith only [hrow uStar, hW_sub_le uStar huStar_W]
    linarith only [le_of_mul_le_mul_right h1 (hx_pos uStar)]
  have hdu : q ≤ 2 * (H.degree u : ℝ) + 5 := by
    have h1 : (q - (H.degree u : ℝ)) * (x uStar / 2) ≤ (q - (H.degree u : ℝ)) * x u :=
      mul_le_mul_of_nonneg_left hge (hqd_pos u).le
    have h2 := h1.trans ((hrow u).trans_le (hW_sub_le u huW))
    linarith only [le_of_mul_le_mul_right (by linarith only [h2] :
      (q - (H.degree u : ℝ)) / 2 * x uStar ≤ ((H.degree u : ℝ) + 5) / 2 * x uStar) (hx_pos uStar)]
  have hdeg_sum : (H.degree uStar : ℝ) + (H.degree u : ℝ) ≤ (m : ℝ) + 1 := by
    exact_mod_cast (degree_add_degree_le_card_edgeFinset_add_one hu.symm).trans
      (Nat.add_le_add_right hm₁_le 1)
  linarith only [hduStar, hdu, hdeg_sum, hm2_R, hq_ge]

/-- Stronger form of Wang–Guo (2024): `7 * k + 25 ≤ m` already suffices for a finite simple graph
`G` of size `m` with `q(G) ≥ m - k + 1` to contain `starGraph (0 : Fin (m - k + 1))`. -/
theorem thm_wang_guo_of_le {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {m k : ℕ} (hm : 7 * k + 25 ≤ m) (hcard : G.edgeFinset.card = m)
    (hq : (m : ℝ) - k + 1 ≤ G.signlessLapSpectralRadius) :
    ¬ (starGraph (0 : Fin (m - k + 1))).Free G := by
  classical
  intro hfree
  have hdeg_all : ∀ v : V, G.degree v ≤ m - k - 1 := fun v ↦ by
    have hlt := (free_starGraph_iff_forall_degree_lt (G := G) (r := m - k + 1) (by omega)).mp
      (show (starGraph (⟨0, by omega⟩ : Fin (m - k + 1))).Free G from hfree) v; omega
  have : Nonempty V := nonempty_of_card_edgeFinset_pos (by rw [hcard]; omega)
  obtain ⟨C, hC_conn, hC_q⟩ := G.exists_connectedComponent_signlessLapSpectralRadius_eq
  let H := G.induce C.supp; set q : ℝ := H.signlessLapSpectralRadius
  have hq_ge : (m : ℝ) - (k : ℝ) + 1 ≤ q := by simpa [q, hC_q] using hq
  have hm₁_le : H.edgeFinset.card ≤ m := hcard ▸ card_edgeFinset_induce_le G C.supp
  have hH_deg_le : ∀ u : C.supp, H.degree u ≤ m - k - 1 := fun u ↦
    (degree_induce_connectedComponent C u).symm ▸ hdeg_all u.1
  obtain ⟨x, hx_pos, -, heig⟩ := hC_conn.exists_pos_unit_eigenvector_signlessLapSpectralRadius
  have : Nonempty C.supp := hC_conn.nonempty
  obtain ⟨uStar, -, huStar⟩ := Finset.exists_max_image Finset.univ x Finset.univ_nonempty
  have hxmax : ∀ u : C.supp, x u ≤ x uStar := fun u ↦ huStar u (Finset.mem_univ u)
  have hW_singleton : ∀ u : C.supp, u ≠ uStar → x u < x uStar / 2 :=
    signlessLap_max_entry_gt_half_singleton hm hm₁_le hH_deg_le hx_pos heig hq_ge hxmax
  have hrow := signlessLap_row_eq heig
  set A := H.neighborFinset uStar; set B := Finset.univ \ insert uStar A
  have ⟨huStar_notA, hdisjAB, huniv_split⟩ := partition_insert_neighborFinset H uStar
  have hq_uStar : (q - (A.card : ℝ)) * x uStar = ∑ u ∈ A, x u := by
    have h := hrow uStar; rw [H.card_neighborFinset_eq_degree uStar]; exact h
  have hq_sumA :
      ∑ u ∈ A, q * x u ≤ (∑ u ∈ A, (H.degree u : ℝ) + (A.card : ℝ) / 2) * x uStar := by
    have hterm : ∀ u ∈ A, q * x u ≤ ((H.degree u : ℝ) + 1 / 2) * x uStar := fun u hu ↦ by
      have hxu : x u ≤ x uStar / 2 :=
        (hW_singleton u fun h ↦ by rw [h] at hu; exact huStar_notA hu).le
      have hnot_u : uStar ∈ H.neighborFinset u :=
        (H.mem_neighborFinset u uStar).mpr ((H.mem_neighborFinset uStar u).mp hu).symm
      have hsum_nbr : ∑ v ∈ H.neighborFinset u, x v ≤
          x uStar + (((H.degree u : ℝ) - 1) * (x uStar / 2)) := by
        rw [← Finset.insert_erase hnot_u, Finset.sum_insert (Finset.notMem_erase uStar _)]
        have her : ∑ v ∈ (H.neighborFinset u).erase uStar, x v ≤
            (((H.neighborFinset u).erase uStar).card : ℝ) * (x uStar / 2) :=
          (Finset.sum_le_sum fun v hv ↦
            (hW_singleton v (Finset.ne_of_mem_erase hv)).le).trans_eq
            (by simp [Finset.sum_const, nsmul_eq_mul])
        have h1 : 1 ≤ H.degree u := by
          rw [← H.card_neighborFinset_eq_degree u]; exact Finset.card_pos.mpr ⟨uStar, hnot_u⟩
        have hcard_er : (((H.neighborFinset u).erase uStar).card : ℝ) = (H.degree u : ℝ) - 1 := by
          rw [Finset.card_erase_of_mem hnot_u, H.card_neighborFinset_eq_degree u,
            Nat.cast_sub h1, Nat.cast_one]
        rw [hcard_er] at her; linarith only [her]
      have hqu : q * x u = (H.degree u : ℝ) * x u + ∑ v ∈ H.neighborFinset u, x v := by
        linarith only [hrow u]
      have hd_nn : (0 : ℝ) ≤ (H.degree u : ℝ) := Nat.cast_nonneg _
      nlinarith only [hqu, hsum_nbr, hxu, hd_nn]
    calc ∑ u ∈ A, q * x u ≤ ∑ u ∈ A, ((H.degree u : ℝ) + 1 / 2) * x uStar :=
          Finset.sum_le_sum hterm
      _ = (∑ u ∈ A, (H.degree u : ℝ) + (A.card : ℝ) / 2) * x uStar := by
          rw [← Finset.sum_mul, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]; ring
  have hsumA_deg : ∑ u ∈ A, (H.degree u : ℝ) + (A.card : ℝ) ≤ 2 * (m : ℝ) := by
    have hhand : A.card + ∑ u ∈ A, H.degree u + ∑ w ∈ B, H.degree w = 2 * H.edgeFinset.card := by
      rw [H.card_neighborFinset_eq_degree uStar, ← H.sum_degrees_eq_twice_card_edges,
        ← huniv_split, Finset.sum_insert (by simp [huStar_notA]), Finset.sum_union hdisjAB]; ring
    exact_mod_cast (by omega : ∑ u ∈ A, H.degree u + A.card ≤ 2 * m)
  have hprod_le :
      q * (q - (A.card : ℝ)) * x uStar ≤ (2 * (m : ℝ) - (A.card : ℝ) / 2) * x uStar := by
    have heq : q * (q - (A.card : ℝ)) * x uStar = ∑ u ∈ A, q * x u := by
      calc q * (q - (A.card : ℝ)) * x uStar = q * ((q - (A.card : ℝ)) * x uStar) := by ring
        _ = q * ∑ u ∈ A, x u := by rw [hq_uStar]
        _ = ∑ u ∈ A, q * x u := Finset.mul_sum _ _ _
    exact heq ▸ hq_sumA.trans (mul_le_mul_of_nonneg_right
      (by linarith only [hsumA_deg]) (hx_pos uStar).le)
  have hprod : q * (q - (A.card : ℝ)) ≤ 2 * (m : ℝ) - (A.card : ℝ) / 2 :=
    le_of_mul_le_mul_right hprod_le (hx_pos uStar)
  have hA_le : (A.card : ℝ) ≤ (m : ℝ) - (k : ℝ) - 1 := by
    have hcast : (A.card : ℝ) ≤ ((m - k - 1 : ℕ) : ℝ) :=
      Nat.cast_le.mpr (by rw [H.card_neighborFinset_eq_degree uStar]; exact hH_deg_le uStar)
    rwa [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_one] at hcast
  have hm_R : 7 * (k : ℝ) + 25 ≤ (m : ℝ) := by exact_mod_cast hm
  have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  have hmk_le : ((m : ℝ) - (k : ℝ) + 1) * ((m : ℝ) - (k : ℝ) + 1 - (A.card : ℝ)) ≤
      q * (q - (A.card : ℝ)) := by nlinarith only [hq_ge, hA_le, hm_R, hk_nn]
  nlinarith only [hmk_le, hprod, hA_le, hm_R, hk_nn]

/-- **Wang–Guo (2024) signless Laplacian star-embedding theorem**: if
`m ≥ max (k^2 / 2 + 6k + 3, 7k + 25)` and a finite simple graph `G` of size `m` satisfies
`q(G) ≥ m - k + 1`, then `G` contains `starGraph (0 : Fin (m - k + 1))`. -/
theorem thm_wang_guo {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] {m k : ℕ}
    (hm : max ((k : ℝ) ^ 2 / 2 + 6 * (k : ℝ) + 3) (7 * (k : ℝ) + 25) ≤ (m : ℝ))
    (hcard : G.edgeFinset.card = m) (hq : (m : ℝ) - k + 1 ≤ G.signlessLapSpectralRadius) :
    ¬ (starGraph (0 : Fin (m - k + 1))).Free G := by
  have hm2 : 7 * k + 25 ≤ m := by exact_mod_cast (le_max_right _ (7 * (k : ℝ) + 25)).trans hm
  exact thm_wang_guo_of_le hm2 hcard hq

end WangGuo

/-! ### 3. Wang (2024) Adjacency Spectral Star-or-$C_4$ Theorem -/

section Wang11

/-- Stronger form of Wang (2024): `(2 * k + 3) ^ 2 + k + 1 ≤ m` already suffices for a finite
simple graph `G` of size `m` with `√(m - k) ≤ ρ(G)` to contain `starGraph (0 : Fin (m - k + 1))`
or `cycleGraph 4`. -/
theorem thm_wang_11_of_le {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {m k : ℕ} (hm : (2 * k + 3) ^ 2 + k + 1 ≤ m) (hcard : G.edgeFinset.card = m)
    (hρ : Real.sqrt ((m : ℝ) - k) ≤ G.adjSpectralRadius) :
    ¬ (starGraph (0 : Fin (m - k + 1))).Free G ∨ ¬ (cycleGraph 4).Free G := by
  classical
  rcases Classical.em ((starGraph (0 : Fin (m - k + 1))).Free G) with hstar_free | hstar_not
  · rcases Classical.em ((cycleGraph 4).Free G) with hc4_free | hc4_not
    · exfalso
      have hm_R : (2 * (k : ℝ) + 3) ^ 2 + (k : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast hm
      have hdeg_all : ∀ v : V, G.degree v ≤ m - k - 1 := fun v ↦ by
        have hlt := (free_starGraph_iff_forall_degree_lt (G := G) (r := m - k + 1) (by omega)).mp
          (show (starGraph (⟨0, by omega⟩ : Fin (m - k + 1))).Free G from hstar_free) v
        omega
      have : Nonempty V := nonempty_of_card_edgeFinset_pos (by rw [hcard]; omega)
      obtain ⟨C, hC_conn, hC_ρ⟩ := exists_connectedComponent_adjSpectralRadius_eq G
      let H := G.induce C.supp; have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      have hmk_le_sq : (m : ℝ) - (k : ℝ) ≤ H.adjSpectralRadius ^ 2 := by
        rw [hC_ρ, ← Real.sq_sqrt (by nlinarith only [hm_R, hk_nn] : (0 : ℝ) ≤ (m : ℝ) - (k : ℝ))]
        exact sq_le_sq' (by linarith only [Real.sqrt_nonneg ((m : ℝ) - k), hρ]) hρ
      have h2k3_lt_ρ : 2 * (k : ℝ) + 3 < H.adjSpectralRadius := by
        have hlt_ρ2 : (2 * (k : ℝ) + 3) ^ 2 < H.adjSpectralRadius ^ 2 := by
          linarith only [hm_R, hmk_le_sq]
        nlinarith only [hlt_ρ2, show (0 : ℝ) ≤ 2 * (k : ℝ) + 3 by linarith only [hk_nn],
          H.adjSpectralRadius_nonneg]
      obtain ⟨uStar, huStar⟩ :=
        exists_degree_ge_of_free_cycleGraph_four hC_conn (free_induce hc4_free C.supp)
          (by omega) (hcard ▸ card_edgeFinset_induce_le G C.supp) hmk_le_sq h2k3_lt_ρ
      have hle := degree_induce_connectedComponent C uStar ▸ hdeg_all uStar.1; omega
    · exact Or.inr hc4_not
  · exact Or.inl hstar_not

/-- **Wang (2024) adjacency spectral star-or-$C_4$ theorem**: if
`m ≥ max ((k^2 + 2k + 2)^2 + k + 1, (2k + 3)^2 + k + 1)` and a finite simple graph `G` of size `m`
satisfies `√(m - k) ≤ ρ(G)`, then `G` contains `starGraph (0 : Fin (m - k + 1))` or
`cycleGraph 4`. -/
theorem thm_wang_11 {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] {m k : ℕ}
    (hm : max ((k ^ 2 + 2 * k + 2) ^ 2 + k + 1) ((2 * k + 3) ^ 2 + k + 1) ≤ m)
    (hcard : G.edgeFinset.card = m) (hρ : Real.sqrt ((m : ℝ) - k) ≤ G.adjSpectralRadius) :
    ¬ (starGraph (0 : Fin (m - k + 1))).Free G ∨ ¬ (cycleGraph 4).Free G :=
  thm_wang_11_of_le ((le_max_right _ _).trans hm) hcard hρ

end Wang11

end Papers.arxiv_2601_17726
