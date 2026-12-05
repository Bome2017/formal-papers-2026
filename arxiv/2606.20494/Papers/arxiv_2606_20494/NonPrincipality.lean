module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Levente Bodnár, Jun Gao, Oleg Pikhurko,
   Mingyuan Rong, Shumin Sun, "Strong non-principality of positive codegree Turán density",
   arXiv:2606.20494, https://arxiv.org/abs/2606.20494. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Papers.arxiv_2606_20494.Constructions

import Mathlib.Combinatorics.SimpleGraph.Extremal.Turan

/-!
# Strong Non-Principality of Positive Codegree Turán Density (`arXiv:2606.20494`)

This module formalizes the link-graph analysis, independent-set extraction, joint upper and lower
bounds for `{Q_2^k, D_{k+1}^k}`, and the main strong non-principality theorem from Section 2 of
Bodnár–Gao–Pikhurko–Rong–Sun, *"Strong non-principality of positive codegree Turán density"*
(`arXiv:2606.20494`):

1. `linkGraph` and `claim_k_sub_two_degree` (`Claim cl:k-2degree`): in a `D_{k+1}^k`-free
   `k`-graph `G` with `δ^+_{k-1}(G) ≥ (1 / 2 - α)|V(G)|` (`α = 1 / (10(k - 1))`), the
   `(k - 1)`-shadow satisfies `δ^+_{k-2}(∂_{k-1}(G)) ≥ (1 / 2 + 3α)|V(G)|`.
2. `claim_indep_y` (`Claim cl:IndepY`): for sufficiently large `G` that is `{Q_2^k, D_{k+1}^k}`-free
   with `δ^+_{k-1}(G) ≥ (1 / 2 - α)|V(G)|`, there exists `Y ⊆ V(G)` of size at least
   `(1 / 2 - 2α)|V(G)|` meeting every edge of `G` in at most one vertex.
3. `main_lemma` (`Lemma lem:main`):
   `1 / k ≤ γ^+(Q_2^k, D_{k+1}^k) ≤ 1 / 2 - 1 / (10(k - 1))` for all `k ≥ 3`.
4. `strong_non_principal_pos_codegree` (`Theorem thm:non-principal`):
   for every `k ≥ 3`, there exist `k`-graphs `F_1, F_2` with
   `0 < γ^+(F_1, F_2) < min {γ^+(F_1), γ^+(F_2)}`.

## Main declarations

- `Papers.arxiv_2606_20494.linkGraph`
- `Papers.arxiv_2606_20494.claim_k_sub_two_degree` (`cl:k-2degree`)
- `Papers.arxiv_2606_20494.claim_indep_y` (`cl:IndepY`)
- `Papers.arxiv_2606_20494.main_lemma` (`lem:main`)
- `Papers.arxiv_2606_20494.strong_non_principal_pos_codegree` (`thm:non-principal`)
-/

public section

open Finset Filter TauCeti TauCeti.UniformHypergraph

namespace Papers.arxiv_2606_20494

/-! ### Link graph and shadow codegree boost (`Claim cl:k-2degree`) -/

/-- The `2`-uniform **link graph** `R` of a `(k - 2)`-subset `S` in a `k`-graph `G`, defined on the
vertex set `V(R) = N_{∂_{k-1}(G)}(S) = {v ∉ S : insert v S ∈ ∂_{k-1}(G)}` with adjacency
`u ≠ v ∧ insert u (insert v S) ∈ G.edges`. -/
def linkGraph {k : ℕ} {V : Type*} [DecidableEq V] (G : UniformHypergraph k V) (S : Finset V) :
    SimpleGraph ↥(G.shadowHypergraph.neighborhood S) where
  Adj u v := u ≠ v ∧ insert u.1 (insert v.1 S) ∈ G.edges
  symm := ⟨fun u v h ↦ ⟨h.1.symm, by
    have heq : insert v.1 (insert u.1 S) = insert u.1 (insert v.1 S) := insert_comm _ _ _
    rw [heq]; exact h.2⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Adjacency characterization in `linkGraph G S`. -/
@[simp] lemma linkGraph_adj {k : ℕ} {V : Type*} [DecidableEq V] {G : UniformHypergraph k V}
    {S : Finset V} {u v : ↥(G.shadowHypergraph.neighborhood S)} :
    (linkGraph G S).Adj u v ↔ u ≠ v ∧ insert u.1 (insert v.1 S) ∈ G.edges := Iff.rfl

private lemma linkGraph_cliqueFree {k : ℕ} (hk : 3 ≤ k) {V : Type*} [DecidableEq V]
    {G : UniformHypergraph k V} {S : Finset V} (hS : #S = k - 2)
    (hDfree : ¬ (dGraph (k + 1) k hk).Embeds G) :
    (linkGraph G S).CliqueFree (k + 1) := by
  intro K ⟨hclique, hKcard⟩
  let σS := (S.equivFinOfCardEq hS).symm
  let σK := (K.equivFinOfCardEq hKcard).symm
  let f : Fin (k - 2) ⊕ Fin (k + 1) → V :=
    Sum.elim (fun a ↦ (σS a).1) (fun i ↦ ((σK i).1 : ↥(G.shadowHypergraph.neighborhood S)).1)
  have hdisj := G.shadowHypergraph.disjoint_neighborhood S
  have hfinj : Function.Injective f := by
    rintro (a₁ | i₁) (a₂ | i₂) hEq
    · exact congrArg Sum.inl (σS.injective (Subtype.ext hEq))
    · dsimp only [f, Sum.elim_inl, Sum.elim_inr] at hEq
      exact False.elim (disjoint_left.mp hdisj ((σK i₂).1).2 (hEq ▸ (σS a₁).2))
    · dsimp only [f, Sum.elim_inl, Sum.elim_inr] at hEq
      exact False.elim (disjoint_left.mp hdisj ((σK i₁).1).2 (hEq.symm ▸ (σS a₂).2))
    · exact congrArg Sum.inr (σK.injective (Subtype.ext (Subtype.ext hEq)))
  refine hDfree (embeds_iff.mpr ⟨f, isEmbed_iff.mpr ⟨hfinj, isHom_iff.mpr fun e he ↦ ?_⟩⟩)
  rcases (mem_edges_dGraph_iff hk).mp he with ⟨W, hW, rfl⟩
  rcases card_eq_two.mp hW with ⟨i, j, hij, rfl⟩
  let u := (σK i).1
  let v := (σK j).1
  have huv : u ≠ v := fun hEq ↦ hij (σK.injective (Subtype.ext hEq))
  have hadj : (linkGraph G S).Adj u v := hclique (σK i).2 (σK j).2 huv
  have himgS : ((univ : Finset (Fin (k - 2))).image Sum.inl).image f = S := by
    ext x
    simp only [mem_image, mem_univ, true_and, f]
    refine ⟨?_, fun hx ↦ ⟨_, ⟨σS.symm ⟨x, hx⟩, rfl⟩, by simp⟩⟩
    rintro ⟨_, ⟨a, rfl⟩, rfl⟩
    exact (σS a).2
  have himgW : (({i, j} : Finset (Fin (k + 1))).image Sum.inr).image f = {u.1, v.1} := by
    ext x; simp [f, u, v]
  have himg : (((univ : Finset (Fin (k - 2))).image Sum.inl) ∪
      (({i, j} : Finset (Fin (k + 1))).image Sum.inr)).image f =
      insert u.1 (insert v.1 S) := by
    rw [image_union, himgS, himgW]
    ext x; simp [or_comm, or_left_comm]
  rw [himg]
  exact hadj.2

private lemma minPosCodegree_le_linkGraph_degree {k : ℕ} (hk : 3 ≤ k) {V : Type*} [DecidableEq V]
    (G : UniformHypergraph k V) {S : Finset V} (hS : #S = k - 2)
    (v : ↥(G.shadowHypergraph.neighborhood S))
    [Fintype ((linkGraph G S).neighborSet v)] :
    G.minPosCodegree ≤ (linkGraph G S).degree v := by
  have hv_mem :=
    (G.shadowHypergraph.mem_neighborhood_iff_insert (by omega : 1 ≤ k - 1)
      (by omega : #S = (k - 1) - 1)).mp v.2
  have hvS : v.1 ∉ S := hv_mem.1
  let T : Finset V := insert v.1 S
  have hT_card : #T = k - 1 := by rw [card_insert_of_notMem hvS, hS]; omega
  have hT_pos : 1 ≤ G.codegree T := by
    rcases (mem_shadowHypergraph_edges_iff (by omega : 1 ≤ k)).mp hv_mem.2 with ⟨_, e, heG, hTe⟩
    rw [codegree_def]
    exact card_pos.mpr ⟨e, mem_filter.mpr ⟨heG, hTe⟩⟩
  have hmin : G.minPosCodegree ≤ #(G.neighborhood T) := by
    rw [G.card_neighborhood_eq_codegree (by omega) hT_card]
    exact G.minPosCodegree_le_codegree hT_card hT_pos
  refine hmin.trans ?_
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  have hu_in_VR : ∀ u ∈ G.neighborhood T, u ∈ G.shadowHypergraph.neighborhood S := fun u hu ↦ by
    rcases (G.mem_neighborhood_iff_insert (by omega) hT_card).mp hu with ⟨huT, he_u⟩
    have huS : u ∉ S := fun h ↦ huT (mem_insert_of_mem h)
    refine (G.shadowHypergraph.mem_neighborhood_iff_insert (by omega : 1 ≤ k - 1)
      (by omega : #S = (k - 1) - 1)).mpr ⟨huS, ?_⟩
    refine (mem_shadowHypergraph_edges_iff (by omega : 1 ≤ k)).mpr
      ⟨by rw [card_insert_of_notMem huS, hS]; omega, insert u T, he_u, ?_⟩
    intro x hx
    rcases mem_insert.mp hx with rfl | hxS
    · exact mem_insert_self x T
    · exact mem_insert_of_mem (mem_insert_of_mem hxS)
  refine card_le_card_of_injOn
    (fun u ↦ if h : u ∈ G.shadowHypergraph.neighborhood S then ⟨u, h⟩ else v) ?_ ?_
  · intro u hu
    have huT_mem := mem_coe.mp hu
    have huVR := hu_in_VR u huT_mem
    rcases (G.mem_neighborhood_iff_insert (by omega) hT_card).mp huT_mem with ⟨huT, he_u⟩
    simp only [huVR, ↓reduceDIte, Finset.mem_coe, SimpleGraph.mem_neighborFinset, linkGraph_adj]
    refine ⟨fun hEq ↦ ?_, ?_⟩
    · have huv : v.1 = u := congrArg Subtype.val hEq
      exact huT (huv ▸ mem_insert_self v.1 S)
    · have heq : insert v.1 (insert u S) = insert u T := insert_comm v.1 u S
      rwa [heq]
  · intro u₁ hu₁ u₂ hu₂ hEq
    have h1 := hu_in_VR u₁ (mem_coe.mp hu₁)
    have h2 := hu_in_VR u₂ (mem_coe.mp hu₂)
    simp only [h1, h2, ↓reduceDIte] at hEq
    exact congrArg Subtype.val hEq

private lemma alpha_bounds {k : ℕ} (hk : 3 ≤ k) :
    (0 : ℝ) < (k : ℝ) - 1 ∧
      0 < 1 / (10 * ((k : ℝ) - 1)) ∧
      1 / (10 * ((k : ℝ) - 1)) ≤ 1 / 20 := by
  have hk_real : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hkm1_pos : (0 : ℝ) < (k : ℝ) - 1 := by linarith
  refine ⟨hkm1_pos, by positivity, ?_⟩
  rw [div_le_div_iff₀ (by positivity) (by norm_num)]
  linarith

/-- **Shadow positive-codegree boost (`Claim cl:k-2degree`)**: for any `k ≥ 3` and any
`D_{k+1}^k`-free `k`-graph `G` on `V` satisfying `δ^+_{k-1}(G) ≥ (1 / 2 - α)|V|` where
`α = 1 / (10(k - 1))`, we have `δ^+_{k-2}(∂_{k-1}(G)) ≥ (1 / 2 + 3α)|V|`. -/
lemma claim_k_sub_two_degree {k : ℕ} (hk : 3 ≤ k) {V : Type*} [Fintype V] [DecidableEq V]
    (G : UniformHypergraph k V) (hDfree : ¬ (dGraph (k + 1) k hk).Embeds G)
    (hGmin : (1 / 2 - 1 / (10 * ((k : ℝ) - 1))) * (Fintype.card V : ℝ) ≤
      (G.minPosCodegree : ℝ)) :
    (1 / 2 + 3 * (1 / (10 * ((k : ℝ) - 1)))) * (Fintype.card V : ℝ) ≤
      (G.shadowHypergraph.minPosCodegree : ℝ) := by
  let α : ℝ := 1 / (10 * ((k : ℝ) - 1))
  have hk_real : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  rcases alpha_bounds hk with ⟨hkm1_pos, hα_pos, hα_le⟩
  rcases Nat.eq_zero_or_pos (Fintype.card V) with hcard0 | hcard_pos
  · simp [hcard0]
  · have hN_pos : (0 : ℝ) < (Fintype.card V : ℝ) := by exact_mod_cast hcard_pos
    have hGpos : 0 < G.minPosCodegree := by
      have : 0 < (1 / 2 - α) * (Fintype.card V : ℝ) := mul_pos (by linarith) hN_pos
      exact_mod_cast this.trans_le hGmin
    obtain ⟨e₀, he₀⟩ := minPosCodegree_pos_iff.mp hGpos
    rcases card_pos.mp (by rw [G.edge_card e₀ he₀]; omega) with ⟨x₀, hx₀⟩
    have hsh_ne : G.shadowHypergraph.edges.Nonempty := by
      rw [edges_shadowHypergraph]
      exact ⟨e₀.erase x₀, UniformHypergraph.erase_mem_shadow he₀ hx₀⟩
    have hnat : Nat.ceil ((1 / 2 + 3 * α) * (Fintype.card V : ℝ)) ≤
        G.shadowHypergraph.minPosCodegree := by
      refine (le_minPosCodegree_iff_of_nonempty hsh_ne).mpr fun S hS hSpos ↦ ?_
      have hScard : #S = k - 2 := by omega
      classical
      let R := linkGraph G S
      let m := Fintype.card ↥(G.shadowHypergraph.neighborhood S)
      have hm_eq : m = G.shadowHypergraph.codegree S := by
        dsimp only [m]
        rw [Fintype.card_coe, G.shadowHypergraph.card_neighborhood_eq_codegree (by omega) hS]
      have hm_pos : 0 < m := by omega
      have hTuran := (linkGraph_cliqueFree hk hScard hDfree).card_edgeFinset_le
      have hTuran2 := SimpleGraph.mul_turanNumber_le (n := m) (r := k)
      have hdeg_sum : m * G.minPosCodegree ≤ 2 * #R.edgeFinset := by
        rw [← R.sum_degrees_eq_twice_card_edges]
        calc m * G.minPosCodegree =
              ∑ _v : ↥(G.shadowHypergraph.neighborhood S), G.minPosCodegree := by
                rw [sum_const, card_univ, smul_eq_mul]
          _ ≤ ∑ v : ↥(G.shadowHypergraph.neighborhood S), R.degree v :=
              sum_le_sum fun v _ ↦ minPosCodegree_le_linkGraph_degree hk G hScard v
      have hmul_nat : k * m * G.minPosCodegree ≤ (k - 1) * m * m := by
        calc k * m * G.minPosCodegree ≤ k * (2 * #R.edgeFinset) := by nlinarith
          _ = 2 * k * #R.edgeFinset := by ring
          _ ≤ 2 * k * SimpleGraph.turanNumber m k := Nat.mul_le_mul_left _ hTuran
          _ ≤ (k - 1) * m ^ 2 := hTuran2
          _ = (k - 1) * m * m := by ring
      have hbound : k * G.minPosCodegree ≤ (k - 1) * m :=
        Nat.le_of_mul_le_mul_left
          (by linarith : m * (k * G.minPosCodegree) ≤ m * ((k - 1) * m)) hm_pos
      have hbound_real : (k : ℝ) * (G.minPosCodegree : ℝ) ≤ ((k : ℝ) - 1) * (m : ℝ) := by
        have h1 : (k : ℝ) * (G.minPosCodegree : ℝ) ≤ ((k - 1 : ℕ) : ℝ) * (m : ℝ) := by
          exact_mod_cast hbound
        rwa [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one] at h1
      have hm_ge : ((k : ℝ) / ((k : ℝ) - 1)) * (1 / 2 - α) * (Fintype.card V : ℝ) ≤ (m : ℝ) := by
        rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_iff₀ hkm1_pos]
        have h2 : (k : ℝ) * ((1 / 2 - α) * (Fintype.card V : ℝ)) ≤
            (k : ℝ) * (G.minPosCodegree : ℝ) :=
          mul_le_mul_of_nonneg_left hGmin (by positivity)
        linarith
      have hcoeff : 1 / 2 + 3 * α ≤ ((k : ℝ) / ((k : ℝ) - 1)) * (1 / 2 - α) := by
        rw [← sub_nonneg]
        have hid : ((k : ℝ) / ((k : ℝ) - 1)) * (1 / 2 - α) - (1 / 2 + 3 * α) =
            ((k : ℝ) - 2) / (10 * ((k : ℝ) - 1) ^ 2) := by
          dsimp only [α]
          field_simp [hkm1_pos.ne']
          ring
        rw [hid]
        exact div_nonneg (by linarith) (by positivity)
      rw [← hm_eq]
      exact Nat.ceil_le.mpr
        ((mul_le_mul_of_nonneg_right hcoeff hN_pos.le).trans hm_ge)
    change (1 / 2 + 3 * α) * (Fintype.card V : ℝ) ≤ (G.shadowHypergraph.minPosCodegree : ℝ)
    exact (Nat.le_ceil _).trans (Nat.cast_le.mpr hnat)

/-! ### Independent-like vertex subset extraction (`Claim cl:IndepY`) -/

private lemma exists_disjoint_edge_two_inter {k : ℕ} (hk : 3 ≤ k) {V : Type*}
    [DecidableEq V] {G : UniformHypergraph k V} {B A : Finset V} (hBA : Disjoint B A)
    (hex : ∃ e ∈ G.edges, 2 ≤ #(e ∩ B)) (hA_lt : #A < G.minPosCodegree) :
    ∃ e ∈ G.edges, 2 ≤ #(e ∩ B) ∧ Disjoint e A := by
  let ℰ := G.edges.filter fun e ↦ 2 ≤ #(e ∩ B)
  have hℰ_ne : ℰ.Nonempty := by
    rcases hex with ⟨e, heG, heB⟩
    exact ⟨e, mem_filter.mpr ⟨heG, heB⟩⟩
  rcases Finset.exists_mem_eq_sup' hℰ_ne (fun e ↦ #(e \ A)) with ⟨e₀, he₀ℰ, he₀sup⟩
  have he₀max : ∀ e ∈ ℰ, #(e \ A) ≤ #(e₀ \ A) := fun e he ↦
    he₀sup ▸ Finset.le_sup' (fun e ↦ #(e \ A)) he
  rcases mem_filter.mp he₀ℰ with ⟨he₀G, he₀B⟩
  refine ⟨e₀, he₀G, he₀B, ?_⟩
  by_contra hnot_disj
  rw [Finset.not_disjoint_iff] at hnot_disj
  rcases hnot_disj with ⟨a, hae₀, haA⟩
  have haB : a ∉ B := disjoint_right.mp hBA haA
  let T := e₀.erase a
  have hT_card : #T = k - 1 := by rw [card_erase_of_mem hae₀, G.edge_card e₀ he₀G]
  have hT_pos : 1 ≤ G.codegree T := by
    rw [codegree_def]
    exact card_pos.mpr ⟨e₀, mem_filter.mpr ⟨he₀G, erase_subset a e₀⟩⟩
  have hNT_gt : #A < #(G.neighborhood T) := by
    rw [G.card_neighborhood_eq_codegree (by omega) hT_card]
    exact hA_lt.trans_le (G.minPosCodegree_le_codegree hT_card hT_pos)
  have hnot_sub : ¬ G.neighborhood T ⊆ A := fun hsub ↦
    Nat.not_lt.mpr (card_le_card hsub) hNT_gt
  rcases Finset.not_subset.mp hnot_sub with ⟨v, hvN, hvA⟩
  rcases (G.mem_neighborhood_iff_insert (by omega) hT_card).mp hvN with ⟨hvT, hv_edge⟩
  have hTB : T ∩ B = e₀ ∩ B := by
    ext x
    simp only [T, mem_inter, mem_erase]
    exact ⟨fun ⟨hx, hxB⟩ ↦ ⟨hx.2, hxB⟩,
      fun ⟨hx, hxB⟩ ↦ ⟨⟨fun hEq ↦ haB (hEq ▸ hxB), hx⟩, hxB⟩⟩
  have hv_in_ℰ : insert v T ∈ ℰ := by
    refine mem_filter.mpr ⟨hv_edge, ?_⟩
    have hsub : T ∩ B ⊆ (insert v T) ∩ B := fun x hx ↦
      mem_inter.mpr ⟨mem_insert_of_mem (mem_inter.mp hx).1, (mem_inter.mp hx).2⟩
    exact (hTB.symm ▸ he₀B).trans (card_le_card hsub)
  have hTA_sdiff : T \ A = e₀ \ A := by
    ext x
    simp only [T, Finset.mem_sdiff, mem_erase]
    exact ⟨fun ⟨hx, hxA⟩ ↦ ⟨hx.2, hxA⟩,
      fun ⟨hx, hxA⟩ ↦ ⟨⟨fun hEq ↦ hxA (hEq ▸ haA), hx⟩, hxA⟩⟩
  have hv_not_sdiff : v ∉ e₀ \ A := fun hv_in ↦
    hvT (Finset.mem_sdiff.mp (hTA_sdiff.symm ▸ hv_in)).1
  have hsdiff_eq : (insert v T) \ A = insert v (T \ A) := by
    ext x
    simp only [Finset.mem_sdiff, mem_insert]
    exact ⟨fun ⟨hx, hxA⟩ ↦ hx.elim Or.inl fun hxT ↦ Or.inr ⟨hxT, hxA⟩,
      fun h ↦ h.elim (fun hxv ↦ ⟨Or.inl hxv, hxv ▸ hvA⟩) fun ⟨hxT, hxA⟩ ↦ ⟨Or.inr hxT, hxA⟩⟩
  have hgt : #(e₀ \ A) < #((insert v T) \ A) := by
    rw [hsdiff_eq, hTA_sdiff, card_insert_of_notMem hv_not_sdiff]
    omega
  have hle := he₀max (insert v T) hv_in_ℰ
  omega

/-- **Large `1`-intersecting set claim (`Claim cl:IndepY`)**: for every `k ≥ 3`, there exists `n₀`
such that every `{Q_2^k, D_{k+1}^k}`-free `k`-graph `G` on `V` (`|V| ≥ n₀`) with
`δ^+_{k-1}(G) ≥ (1 / 2 - α)|V|` (`α = 1 / (10(k - 1))`) admits a vertex subset `Y ⊆ V` of size at
least `(1 / 2 - 2α)|V|` meeting every edge of `G` in at most one vertex. -/
lemma claim_indep_y {k : ℕ} (hk : 3 ≤ k) :
    ∃ n₀ : ℕ, ∀ {V : Type*} [Fintype V] [DecidableEq V] (G : UniformHypergraph k V),
      n₀ ≤ Fintype.card V →
      ¬ (q2Graph k hk).Embeds G →
      ¬ (dGraph (k + 1) k hk).Embeds G →
      (1 / 2 - 1 / (10 * ((k : ℝ) - 1))) * (Fintype.card V : ℝ) ≤ (G.minPosCodegree : ℝ) →
      ∃ Y : Finset V,
        (1 / 2 - 2 * (1 / (10 * ((k : ℝ) - 1)))) * (Fintype.card V : ℝ) ≤ (#Y : ℝ) ∧
        ∀ e ∈ G.edges, #(e ∩ Y) ≤ 1 := by
  let α : ℝ := 1 / (10 * ((k : ℝ) - 1))
  rcases alpha_bounds hk with ⟨_, hα_pos, hα_le⟩
  obtain ⟨n₁, hn₁⟩ := eventually_embeds_of_minPosCodegree_ge (hGraph 2 (k - 1)).2
    (by positivity : 0 < 3 * α)
  let M : ℕ := (hGraph 2 (k - 1)).1 + #(hGraph 2 (k - 1)).2.edges * k
  let n₂ : ℕ := Nat.ceil ((M : ℝ) / α) + 1
  refine ⟨max (max 1 n₁) n₂, fun {V} _ _ G hnV hQfree hDfree hGmin ↦ ?_⟩
  by_contra hnot_Y
  push Not at hnot_Y
  have hN_pos : (0 : ℝ) < (Fintype.card V : ℝ) := by
    exact_mod_cast (le_trans (le_trans (le_max_left 1 n₁) (le_max_left _ _)) hnV)
  have hM_lt : (M : ℝ) < α * (Fintype.card V : ℝ) := by
    have hn₂_le : (n₂ : ℝ) ≤ (Fintype.card V : ℝ) := by
      exact_mod_cast (le_max_right _ _).trans hnV
    have hceil : (M : ℝ) / α < (n₂ : ℝ) := by
      dsimp only [n₂]
      exact lt_of_le_of_lt (Nat.le_ceil _) (by exact_mod_cast Nat.lt_succ_self _)
    exact ((div_lt_iff₀ hα_pos).mp (hceil.trans_le hn₂_le)).trans_eq (mul_comm _ _)
  have hsh_min := claim_k_sub_two_degree hk G hDfree hGmin
  have hH2_dens : singleMinPosCodegreeTuranDensity (hGraph 2 (k - 1)).2 = 1 / 2 := by
    have h := (hGraph_gammaPlus_and_not_isColorable (r := 2) (k := k - 1) (by omega) (by omega)).2
    norm_num at h
    exact h
  rw [hH2_dens] at hn₁
  have hn₁_le : n₁ ≤ Fintype.card V :=
    le_trans (le_max_right 1 n₁) (le_trans (le_max_left _ _) hnV)
  obtain ⟨φ, hφ⟩ := embeds_iff.mp (hn₁ G.shadowHypergraph hn₁_le hsh_min)
  rcases isEmbed_iff.mp hφ with ⟨hφ_inj, hφ_hom⟩
  have hbuild : ∀ s : Finset ↥(hGraph 2 (k - 1)).2.edges,
      ∃ ψ : ∀ S ∈ s, Fin k → V,
        (∀ (S : ↥(hGraph 2 (k - 1)).2.edges) (hS : S ∈ s),
          Function.Injective (ψ S hS) ∧
          (univ : Finset (Fin k)).image (ψ S hS) ∈ G.edges ∧
          ψ S hS ⟨0, by omega⟩ ∈ G.neighborhood (S.1.image φ) ∧
          ψ S hS ⟨1, by omega⟩ ∈ G.neighborhood (S.1.image φ)) ∧
        (∀ (S : ↥(hGraph 2 (k - 1)).2.edges) (hS : S ∈ s) (w : Fin k)
          (u : Fin (hGraph 2 (k - 1)).1), ψ S hS w ≠ φ u) ∧
        (∀ (S₁ : ↥(hGraph 2 (k - 1)).2.edges) (hS₁ : S₁ ∈ s)
          (S₂ : ↥(hGraph 2 (k - 1)).2.edges) (hS₂ : S₂ ∈ s) (w₁ w₂ : Fin k),
          ψ S₁ hS₁ w₁ = ψ S₂ hS₂ w₂ → S₁ = S₂ ∧ w₁ = w₂) := by
    intro s
    induction s using Finset.induction with
    | empty =>
        refine ⟨fun _ h ↦ False.elim (notMem_empty _ h),
          fun _ h ↦ False.elim (notMem_empty _ h),
          fun _ h ↦ False.elim (notMem_empty _ h),
          fun _ h ↦ False.elim (notMem_empty _ h)⟩
    | @insert S s hS_not ih =>
        rcases ih with ⟨ψ, hψ_edge, hψ_U, hψ_disj⟩
        let A : Finset V :=
          (univ : Finset (Fin (hGraph 2 (k - 1)).1)).image φ ∪
            s.attach.biUnion fun T ↦ (univ : Finset (Fin k)).image (ψ T.1 T.2)
        have hA_card : #A ≤ M := by
          calc #A
              ≤ #((univ : Finset (Fin (hGraph 2 (k - 1)).1)).image φ) +
                  #(s.attach.biUnion fun T ↦ (univ : Finset (Fin k)).image (ψ T.1 T.2)) :=
                  card_union_le _ _
            _ ≤ (hGraph 2 (k - 1)).1 + ∑ _T ∈ s.attach, k := Nat.add_le_add
                  ((card_image_le).trans_eq (by rw [card_univ, Fintype.card_fin]))
                  (card_biUnion_le.trans (sum_le_sum fun _ _ ↦
                    (card_image_le).trans_eq (by rw [card_univ, Fintype.card_fin])))
            _ = (hGraph 2 (k - 1)).1 + #s * k := by rw [sum_const, card_attach, smul_eq_mul]
            _ ≤ M := by
                  refine Nat.add_le_add_left (Nat.mul_le_mul_right k ?_) _
                  simpa using card_le_univ s
        have hA_real_lt : (#A : ℝ) < α * (Fintype.card V : ℝ) :=
          (by exact_mod_cast hA_card : (#A : ℝ) ≤ (M : ℝ)).trans_lt hM_lt
        have hS_card : #(S.1.image φ) = k - 1 := by
          rw [card_image_of_injective _ hφ_inj, (hGraph 2 (k - 1)).2.edge_card S.1 S.2]
        have hS_pos : 1 ≤ G.codegree (S.1.image φ) := by
          have hsh : S.1.image φ ∈ G.shadowHypergraph.edges := (isHom_iff.mp hφ_hom) S.1 S.2
          rcases (mem_shadowHypergraph_edges_iff (by omega : 1 ≤ k)).mp hsh with ⟨_, e, heG, hSe⟩
          rw [codegree_def]
          exact card_pos.mpr ⟨e, mem_filter.mpr ⟨heG, hSe⟩⟩
        let B : Finset V := G.neighborhood (S.1.image φ) \ A
        have hB_ge : (1 / 2 - 2 * α) * (Fintype.card V : ℝ) ≤ (#B : ℝ) := by
          have hNS_ge : (1 / 2 - α) * (Fintype.card V : ℝ) ≤
              (#(G.neighborhood (S.1.image φ)) : ℝ) := by
            rw [G.card_neighborhood_eq_codegree (by omega) hS_card]
            exact hGmin.trans (by exact_mod_cast G.minPosCodegree_le_codegree hS_card hS_pos)
          have hsub : G.neighborhood (S.1.image φ) ⊆ B ∪ A := by
            dsimp only [B]
            rw [sdiff_union_self_eq_union]
            exact subset_union_left
          have hle : #(G.neighborhood (S.1.image φ)) ≤ #B + #A :=
            (card_le_card hsub).trans (card_union_le _ _)
          have hle_real : (#(G.neighborhood (S.1.image φ)) : ℝ) ≤ (#B : ℝ) + (#A : ℝ) := by
            exact_mod_cast hle
          linarith
        obtain ⟨e_wit, he_wit_G, he_wit_gt⟩ := hnot_Y B hB_ge
        have hA_lt_min : #A < G.minPosCodegree := by
          have : (#A : ℝ) < (G.minPosCodegree : ℝ) := by
            have : α * (Fintype.card V : ℝ) < (1 / 2 - α) * (Fintype.card V : ℝ) :=
              mul_lt_mul_of_pos_right (by linarith) hN_pos
            linarith
          exact_mod_cast this
        obtain ⟨F_S, hF_SG, hF_SB, hF_SA⟩ := exists_disjoint_edge_two_inter hk
          disjoint_sdiff_self_left ⟨e_wit, he_wit_G, he_wit_gt⟩ hA_lt_min
        obtain ⟨P, hPB, hP2⟩ := exists_subset_card_eq hF_SB
        rcases card_eq_two.mp hP2 with ⟨x₁, x₂, hx₁₂, rfl⟩
        have hx₁_mem : x₁ ∈ F_S ∩ B := hPB (mem_insert_self x₁ {x₂})
        have hx₂_mem : x₂ ∈ F_S ∩ B := hPB (mem_insert_of_mem (mem_singleton_self x₂))
        let R_S : Finset V := F_S \ {x₁, x₂}
        have hpair_sub : {x₁, x₂} ⊆ F_S := fun z hz ↦ (mem_inter.mp (hPB hz)).1
        have hR_card : #R_S = k - 2 := by
          rw [card_sdiff_of_subset hpair_sub, G.edge_card F_S hF_SG, card_pair hx₁₂]
        let σ := (R_S.equivFinOfCardEq hR_card).symm
        let g : Fin k → V := fun w ↦
          if w.val = 0 then x₁
          else if w.val = 1 then x₂
          else (σ ⟨w.val - 2, by omega⟩).1
        have hg_mem_F : ∀ w : Fin k, g w ∈ F_S := fun w ↦ by
          dsimp only [g]
          split_ifs with h0 h1
          · exact (mem_inter.mp hx₁_mem).1
          · exact (mem_inter.mp hx₂_mem).1
          · exact (Finset.mem_sdiff.mp (σ ⟨w.val - 2, by omega⟩).2).1
        have hg_inj : Function.Injective g := by
          intro w₁ w₂ hEq
          dsimp only [g] at hEq
          split_ifs at hEq with h10 h11 h20 h21 h20 h21 h20 h21
          · exact Fin.ext (by omega)
          · exact absurd hEq hx₁₂
          · have hmem := (Finset.mem_sdiff.mp (σ ⟨w₂.val - 2, by omega⟩).2).2
            exact absurd (hEq ▸ mem_insert_self x₁ {x₂}) hmem
          · exact absurd hEq.symm hx₁₂
          · exact Fin.ext (by omega)
          · have hmem := (Finset.mem_sdiff.mp (σ ⟨w₂.val - 2, by omega⟩).2).2
            exact absurd (hEq ▸ mem_insert_of_mem (mem_singleton_self x₂)) hmem
          · have hmem := (Finset.mem_sdiff.mp (σ ⟨w₁.val - 2, by omega⟩).2).2
            exact absurd (hEq.symm ▸ mem_insert_self x₁ {x₂}) hmem
          · have hmem := (Finset.mem_sdiff.mp (σ ⟨w₁.val - 2, by omega⟩).2).2
            exact absurd (hEq.symm ▸ mem_insert_of_mem (mem_singleton_self x₂)) hmem
          · have hsub_eq := σ.injective (Subtype.ext hEq)
            have hval_eq : w₁.val - 2 = w₂.val - 2 := congrArg Fin.val hsub_eq
            exact Fin.ext (by omega)
        have hg_img : (univ : Finset (Fin k)).image g = F_S := by
          refine eq_of_subset_of_card_le (fun v hv ↦ by
            rcases mem_image.mp hv with ⟨w, _, rfl⟩; exact hg_mem_F w) ?_
          rw [card_image_of_injective _ hg_inj, card_univ, Fintype.card_fin,
            G.edge_card F_S hF_SG]
        have hg_not_A : ∀ w : Fin k, g w ∉ A := fun w hwA ↦
          disjoint_left.mp hF_SA (hg_mem_F w) hwA
        let ψ' : ∀ T ∈ insert S s, Fin k → V := fun T hT ↦
          if hEq : T = S then g else ψ T ((mem_insert.mp hT).resolve_left hEq)
        refine ⟨ψ', fun T hT ↦ ?_, fun T hT w u ↦ ?_, fun T₁ hT₁ T₂ hT₂ w₁ w₂ hEq ↦ ?_⟩
        · by_cases hTS : T = S
          · subst hTS; simp only [ψ', ↓reduceDIte]
            refine ⟨hg_inj, hg_img.symm ▸ hF_SG, ?_, ?_⟩
            ·simpa [g] using (Finset.mem_sdiff.mp (mem_inter.mp hx₁_mem).2).1
            ·simpa [g] using (Finset.mem_sdiff.mp (mem_inter.mp hx₂_mem).2).1
          · have hTs := (mem_insert.mp hT).resolve_left hTS
            simpa only [ψ', hTS, ↓reduceDIte] using hψ_edge T hTs
        · by_cases hTS : T = S
          · subst hTS; simp only [ψ', ↓reduceDIte]
            intro hcontr
            exact hg_not_A w (mem_union_left _ (mem_image.mpr ⟨u, mem_univ u, hcontr.symm⟩))
          · have hTs := (mem_insert.mp hT).resolve_left hTS
            simpa only [ψ', hTS, ↓reduceDIte] using hψ_U T hTs w u
        · by_cases h1 : T₁ = S <;> by_cases h2 : T₂ = S
          · subst h1; subst h2; simp only [ψ', ↓reduceDIte] at hEq
            exact ⟨rfl, hg_inj hEq⟩
          · subst h1
            have hT₂s := (mem_insert.mp hT₂).resolve_left h2
            simp only [ψ', h2, ↓reduceDIte] at hEq
            exact False.elim (hg_not_A w₁ (mem_union_right _
              (mem_biUnion.mpr ⟨⟨T₂, hT₂s⟩, mem_attach _ _,
                mem_image.mpr ⟨w₂, mem_univ w₂, hEq.symm⟩⟩)))
          · subst h2
            have hT₁s := (mem_insert.mp hT₁).resolve_left h1
            simp only [ψ', h1, ↓reduceDIte] at hEq
            exact False.elim (hg_not_A w₂ (mem_union_right _
              (mem_biUnion.mpr ⟨⟨T₁, hT₁s⟩, mem_attach _ _,
                mem_image.mpr ⟨w₁, mem_univ w₁, hEq⟩⟩)))
          · have hT₁s := (mem_insert.mp hT₁).resolve_left h1
            have hT₂s := (mem_insert.mp hT₂).resolve_left h2
            simp only [ψ', h1, h2, ↓reduceDIte] at hEq
            exact hψ_disj T₁ hT₁s T₂ hT₂s w₁ w₂ hEq
  rcases hbuild univ with ⟨ψ, hψ_edge, hψ_U, hψ_disj⟩
  let f : Fin (hGraph 2 (k - 1)).1 ⊕ (↥(hGraph 2 (k - 1)).2.edges × Fin k) → V :=
    Sum.elim φ fun p ↦ ψ p.1 (mem_univ p.1) p.2
  refine hQfree (embeds_iff.mpr ⟨f, isEmbed_iff.mpr ⟨?_, isHom_iff.mpr fun e he ↦ ?_⟩⟩)
  · rintro (u₁ | ⟨S₁, w₁⟩) (u₂ | ⟨S₂, w₂⟩) hEq
    · exact congrArg Sum.inl (hφ_inj hEq)
    · exact False.elim (hψ_U S₂ (mem_univ S₂) w₂ u₁ hEq.symm)
    · exact False.elim (hψ_U S₁ (mem_univ S₁) w₁ u₂ hEq)
    · rcases hψ_disj S₁ (mem_univ S₁) S₂ (mem_univ S₂) w₁ w₂ hEq with ⟨rfl, rfl⟩
      rfl
  · rcases (mem_edges_q2Graph_iff hk).mp he with ⟨S, rfl⟩ | ⟨S, rfl⟩ | ⟨S, rfl⟩
    · have himg : (insert (Sum.inr (S, (⟨0, by omega⟩ : Fin k)))
          (S.1.image Sum.inl)).image f =
          insert (ψ S (mem_univ S) ⟨0, by omega⟩) (S.1.image φ) := by
        ext v; simp [f]
      rw [himg]
      have hScard : #(S.1.image φ) = k - 1 := by
        rw [card_image_of_injective _ hφ_inj, (hGraph 2 (k - 1)).2.edge_card S.1 S.2]
      exact ((G.mem_neighborhood_iff_insert (by omega) hScard).mp
        (hψ_edge S (mem_univ S)).2.2.1).2
    · have himg : (insert (Sum.inr (S, (⟨1, by omega⟩ : Fin k)))
          (S.1.image Sum.inl)).image f =
          insert (ψ S (mem_univ S) ⟨1, by omega⟩) (S.1.image φ) := by
        ext v; simp [f]
      rw [himg]
      have hScard : #(S.1.image φ) = k - 1 := by
        rw [card_image_of_injective _ hφ_inj, (hGraph 2 (k - 1)).2.edge_card S.1 S.2]
      exact ((G.mem_neighborhood_iff_insert (by omega) hScard).mp
        (hψ_edge S (mem_univ S)).2.2.2).2
    · have himg : ((univ : Finset (Fin k)).image fun w ↦ Sum.inr (S, w)).image f =
          (univ : Finset (Fin k)).image (ψ S (mem_univ S)) := by
        ext v; simp [f]
      rw [himg]
      exact (hψ_edge S (mem_univ S)).2.1

/-! ### Main Lemma (`Lemma lem:main`) and Strong Non-Principality (`Theorem thm:non-principal`) -/

private lemma not_q2Graph_embeds_rainbowPartite_self {k n : ℕ} (hk : 3 ≤ k) :
    ¬ (q2Graph k hk).Embeds (rainbowPartite k k n) := by
  intro hemb
  rcases embeds_iff.mp hemb with ⟨f, hf⟩
  rcases isEmbed_iff.mp hf with ⟨hfinj, hfhom⟩
  have hnot_col :=
    (hGraph_gammaPlus_and_not_isColorable (r := 2) (k := k - 1) (by omega) (by omega)).1
  have hY_ne : (hGraph 2 (k - 1)).2.edges.Nonempty := by
    by_contra hemp
    have h0 := Finset.not_nonempty_iff_eq_empty.mp hemp
    exact hnot_col (isColorable_iff.mpr ⟨fun _ ↦ 0, fun _ he ↦ absurd (h0 ▸ he) (notMem_empty _)⟩)
  rcases hY_ne with ⟨S, hSY⟩
  let S_sub : ↥(hGraph 2 (k - 1)).2.edges := ⟨S, hSY⟩
  let u₀ : Fin n := f (Sum.inr (S_sub, ⟨0, by omega⟩))
  let u₁ : Fin n := f (Sum.inr (S_sub, ⟨1, by omega⟩))
  have hu₀₁ : u₀ ≠ u₁ := fun hEq ↦ by
    have h01 : (⟨0, by omega⟩ : Fin k) = ⟨1, by omega⟩ :=
      (Prod.ext_iff.mp (Sum.inr.inj (hfinj hEq))).2
    have hval : (0 : ℕ) = 1 := congrArg Fin.val h01
    omega
  have hedge0 : (insert (Sum.inr (S_sub, ⟨0, by omega⟩)) (S.image Sum.inl)).image f ∈
      (rainbowPartite k k n).edges :=
    (isHom_iff.mp hfhom) _ ((mem_edges_q2Graph_iff hk).mpr (Or.inl ⟨S_sub, rfl⟩))
  have hedge1 : (insert (Sum.inr (S_sub, ⟨1, by omega⟩)) (S.image Sum.inl)).image f ∈
      (rainbowPartite k k n).edges :=
    (isHom_iff.mp hfhom) _ ((mem_edges_q2Graph_iff hk).mpr (Or.inr (Or.inl ⟨S_sub, rfl⟩)))
  have hedgec : ((univ : Finset (Fin k)).image fun w ↦ Sum.inr (S_sub, w)).image f ∈
      (rainbowPartite k k n).edges :=
    (isHom_iff.mp hfhom) _ ((mem_edges_q2Graph_iff hk).mpr (Or.inr (Or.inr ⟨S_sub, rfl⟩)))
  let modk : Fin n → Fin k := fun v ↦ ⟨v.val % k, Nat.mod_lt _ (by omega)⟩
  let T : Finset (Fin k) := S.image fun z ↦ modk (f (Sum.inl z))
  have hS_injOn : Set.InjOn (fun z ↦ modk (f (Sum.inl z))) S := by
    intro z₁ hz₁ z₂ hz₂ hEq
    by_contra hne
    have hz₁_mem : f (Sum.inl z₁) ∈
        (insert (Sum.inr (S_sub, ⟨0, by omega⟩)) (S.image Sum.inl)).image f :=
      mem_image_of_mem f (mem_insert_of_mem (mem_image_of_mem _ hz₁))
    have hz₂_mem : f (Sum.inl z₂) ∈
        (insert (Sum.inr (S_sub, ⟨0, by omega⟩)) (S.image Sum.inl)).image f :=
      mem_image_of_mem f (mem_insert_of_mem (mem_image_of_mem _ hz₂))
    exact (mem_edges_rainbowPartite_iff.mp hedge0).2 (f (Sum.inl z₁)) hz₁_mem
      (f (Sum.inl z₂)) hz₂_mem (fun h ↦ hne (Sum.inl.inj (hfinj h))) (congrArg Fin.val hEq)
  have hT_card : #T = k - 1 := by
    rw [card_image_of_injOn hS_injOn, (hGraph 2 (k - 1)).2.edge_card S hSY]
  have hu₀_not_T : modk u₀ ∉ T := by
    intro hmem
    rcases mem_image.mp hmem with ⟨z, hz, hEq⟩
    have hu₀_mem : u₀ ∈
        (insert (Sum.inr (S_sub, ⟨0, by omega⟩)) (S.image Sum.inl)).image f :=
      mem_image_of_mem f (mem_insert_self _ _)
    have hz_mem : f (Sum.inl z) ∈
        (insert (Sum.inr (S_sub, ⟨0, by omega⟩)) (S.image Sum.inl)).image f :=
      mem_image_of_mem f (mem_insert_of_mem (mem_image_of_mem _ hz))
    exact (mem_edges_rainbowPartite_iff.mp hedge0).2 u₀ hu₀_mem (f (Sum.inl z)) hz_mem
      (fun h ↦ Sum.inl_ne_inr (hfinj h.symm)) (congrArg Fin.val hEq.symm)
  have hu₁_not_T : modk u₁ ∉ T := by
    intro hmem
    rcases mem_image.mp hmem with ⟨z, hz, hEq⟩
    have hu₁_mem : u₁ ∈
        (insert (Sum.inr (S_sub, ⟨1, by omega⟩)) (S.image Sum.inl)).image f :=
      mem_image_of_mem f (mem_insert_self _ _)
    have hz_mem : f (Sum.inl z) ∈
        (insert (Sum.inr (S_sub, ⟨1, by omega⟩)) (S.image Sum.inl)).image f :=
      mem_image_of_mem f (mem_insert_of_mem (mem_image_of_mem _ hz))
    exact (mem_edges_rainbowPartite_iff.mp hedge1).2 u₁ hu₁_mem (f (Sum.inl z)) hz_mem
      (fun h ↦ Sum.inl_ne_inr (hfinj h.symm)) (congrArg Fin.val hEq.symm)
  have hsdiff_card : #(univ \ T : Finset (Fin k)) = 1 := by
    rw [card_sdiff_of_subset (subset_univ T), card_univ, Fintype.card_fin, hT_card]
    omega
  rcases card_eq_one.mp hsdiff_card with ⟨c₀, hc₀⟩
  have hu₀_eq : modk u₀ = c₀ :=
    mem_singleton.mp (hc₀ ▸ Finset.mem_sdiff.mpr ⟨mem_univ _, hu₀_not_T⟩)
  have hu₁_eq : modk u₁ = c₀ :=
    mem_singleton.mp (hc₀ ▸ Finset.mem_sdiff.mpr ⟨mem_univ _, hu₁_not_T⟩)
  have hu₀_mem_c : u₀ ∈ ((univ : Finset (Fin k)).image fun w ↦ Sum.inr (S_sub, w)).image f :=
    mem_image_of_mem f (mem_image_of_mem _ (mem_univ (⟨0, by omega⟩ : Fin k)))
  have hu₁_mem_c : u₁ ∈ ((univ : Finset (Fin k)).image fun w ↦ Sum.inr (S_sub, w)).image f :=
    mem_image_of_mem f (mem_image_of_mem _ (mem_univ (⟨1, by omega⟩ : Fin k)))
  exact (mem_edges_rainbowPartite_iff.mp hedgec).2 u₀ hu₀_mem_c u₁ hu₁_mem_c hu₀₁
    (congrArg Fin.val (hu₀_eq.trans hu₁_eq.symm))

/-- **Main Lemma (`Lemma lem:main`)**: for every integer `k ≥ 3`,
`1 / k ≤ γ^+(Q_2^k, D_{k+1}^k) ≤ 1 / 2 - 1 / (10(k - 1))`. -/
theorem main_lemma {k : ℕ} (hk : 3 ≤ k) :
    1 / (k : ℝ) ≤ minPosCodegreeTuranDensity k {q2GraphFin k hk, dGraphFin (k + 1) k hk} ∧
      minPosCodegreeTuranDensity k {q2GraphFin k hk, dGraphFin (k + 1) k hk} ≤
        1 / 2 - 1 / (10 * ((k : ℝ) - 1)) := by
  let α : ℝ := 1 / (10 * ((k : ℝ) - 1))
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  rcases alpha_bounds hk with ⟨_, _, hα_le⟩
  refine ⟨?_, ?_⟩
  · refine le_minPosCodegreeTuranDensity_of_seq fun ε hε ↦ ?_
    let n₀ : ℕ := max k (Nat.ceil (1 / ε))
    have hn₀ : 1 ≤ (n₀ : ℝ) * ε := (div_le_iff₀ hε).mp
      ((Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right k _)))
    refine (eventually_atTop.mpr ⟨n₀, fun n hn ↦ ?_⟩).frequently
    have hkn : k ≤ n := (le_max_left k _).trans hn
    refine ⟨rainbowPartite k k n, isFree_pair_iff.mpr ⟨?_, ?_⟩, ?_⟩
    · intro hemb
      exact not_q2Graph_embeds_rainbowPartite_self hk
        (isIso_comp_embeds (q2Graph_isIso_q2GraphFin k hk) hemb)
    · intro hemb
      exact not_dGraph_embeds_rainbowPartite (r := k + 1) (m := k) (n := n)
        (by omega) hk (by omega) (by omega)
        (isIso_comp_embeds (dGraph_isIso_dGraphFin (k + 1) k hk) hemb)
    · have hmin_ge := (rainbowPartite_minPosCodegree_ge (by omega : 1 ≤ k) le_rfl hkn).2
      have hsub1 : k - (k - 1) = 1 := by omega
      rw [hsub1, one_mul] at hmin_ge
      have hdiv_gt : (n : ℝ) / (k : ℝ) - 1 < ((n / k : ℕ) : ℝ) := by
        have hlt : n < (n / k + 1) * k := by
          rw [mul_comm]; exact Nat.lt_mul_div_succ n (by omega : 0 < k)
        have hlt_real : (n : ℝ) < (((n / k : ℕ) : ℝ) + 1) * (k : ℝ) := by exact_mod_cast hlt
        rw [sub_lt_iff_lt_add, div_lt_iff₀ hk_pos]
        exact hlt_real
      have hn_ge : 1 ≤ (n : ℝ) * ε :=
        hn₀.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hn) hε.le)
      have hmin_real : ((n / k : ℕ) : ℝ) ≤ ((rainbowPartite k k n).minPosCodegree : ℝ) := by
        exact_mod_cast hmin_ge
      have hdiv_eq : (1 / (k : ℝ)) * (n : ℝ) = (n : ℝ) / (k : ℝ) :=
        one_div_mul_eq_div (k : ℝ) (n : ℝ)
      linarith
  · refine minPosCodegreeTuranDensity_le_of_threshold (by linarith) fun ε hε ↦ ?_
    obtain ⟨n₀, hn₀⟩ := claim_indep_y hk
    filter_upwards [eventually_ge_atTop (max 1 n₀)] with n hn G hGfree
    rcases isFree_pair_iff.mp hGfree with ⟨hQfin, hDfin⟩
    have hQ : ¬ (q2Graph k hk).Embeds G := fun h ↦
      hQfin (isIso_comp_embeds (q2Graph_isIso_q2GraphFin k hk).symm h)
    have hD : ¬ (dGraph (k + 1) k hk).Embeds G := fun h ↦
      hDfin (isIso_comp_embeds (dGraph_isIso_dGraphFin (k + 1) k hk).symm h)
    by_contra hnot_lt
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (le_max_left 1 n₀).trans hn
    have hGmin_eps : (1 / 2 - α + ε) * (Fintype.card (Fin n) : ℝ) ≤ (G.minPosCodegree : ℝ) := by
      rw [Fintype.card_fin]
      exact not_lt.mp hnot_lt
    have hGmin : (1 / 2 - α) * (Fintype.card (Fin n) : ℝ) ≤ (G.minPosCodegree : ℝ) :=
      (mul_le_mul_of_nonneg_right (by linarith) (by positivity)).trans hGmin_eps
    have hsh_min := claim_k_sub_two_degree hk G hD hGmin
    have hn₀_le : n₀ ≤ Fintype.card (Fin n) := by
      rw [Fintype.card_fin]; exact (le_max_right 1 n₀).trans hn
    obtain ⟨Y, hY_card, hY_inter⟩ := hn₀ G hn₀_le hQ hD hGmin
    have hGpos : 0 < G.minPosCodegree := by
      have : 0 < (1 / 2 - α) * (Fintype.card (Fin n) : ℝ) :=
        mul_pos (by linarith) (by simpa [Fintype.card_fin] using hn_pos)
      exact_mod_cast this.trans_le hGmin
    have hGne : G.edges.Nonempty := minPosCodegree_pos_iff.mp hGpos
    have hex_S : ∃ S : Finset (Fin n), #S = k - 2 ∧ 1 ≤ G.shadowHypergraph.codegree S ∧
        G.shadowHypergraph.neighborhood S ⊆ univ \ Y := by
      by_cases hex_e : ∃ e ∈ G.edges, (e ∩ Y).Nonempty
      · rcases hex_e with ⟨e, heG, y, hy⟩
        rcases mem_inter.mp hy with ⟨hye, hyY⟩
        have he_erase_card : k - 3 ≤ #(e.erase y) := by
          rw [card_erase_of_mem hye, G.edge_card e heG]; omega
        obtain ⟨S₀, hS₀_sub, hS₀_card⟩ := exists_subset_card_eq he_erase_card
        have hy_not_S₀ : y ∉ S₀ := fun h ↦ notMem_erase y e (hS₀_sub h)
        let S : Finset (Fin n) := insert y S₀
        have hS_card : #S = k - 2 := by rw [card_insert_of_notMem hy_not_S₀, hS₀_card]; omega
        have hSe : S ⊆ e := insert_subset hye (hS₀_sub.trans (erase_subset y e))
        have hdiff_pos : 0 < #(e \ S) := by
          rw [card_sdiff_of_subset hSe, G.edge_card e heG, hS_card]; omega
        rcases card_pos.mp hdiff_pos with ⟨z, hz⟩
        rcases Finset.mem_sdiff.mp hz with ⟨hze, hzS⟩
        have hins_sh : insert z S ∈ G.shadowHypergraph.edges :=
          (mem_shadowHypergraph_edges_iff (by omega : 1 ≤ k)).mpr
            ⟨by rw [card_insert_of_notMem hzS, hS_card]; omega, e, heG, insert_subset hze hSe⟩
        have hS_pos : 1 ≤ G.shadowHypergraph.codegree S := by
          rw [codegree_def]
          exact card_pos.mpr ⟨insert z S, mem_filter.mpr ⟨hins_sh, subset_insert z S⟩⟩
        refine ⟨S, hS_card, hS_pos, fun v hv ↦ Finset.mem_sdiff.mpr ⟨mem_univ v, fun hvY ↦ ?_⟩⟩
        rcases (G.shadowHypergraph.mem_neighborhood_iff_insert (by omega : 1 ≤ k - 1)
          (by omega : #S = (k - 1) - 1)).mp hv with ⟨hvS, hv_sh⟩
        rcases (mem_shadowHypergraph_edges_iff (by omega : 1 ≤ k)).mp hv_sh with
          ⟨_, f_e, hfG, hf_sub⟩
        have hvy : v ≠ y := fun hEq ↦ hvS (hEq ▸ mem_insert_self y S₀)
        have hpair_sub : {v, y} ⊆ f_e ∩ Y := by
          intro x hx
          rcases mem_insert.mp hx with rfl | hx'
          · exact mem_inter.mpr ⟨hf_sub (mem_insert_self x S), hvY⟩
          · rw [mem_singleton.mp hx']
            exact mem_inter.mpr ⟨hf_sub (mem_insert_of_mem (mem_insert_self y S₀)), hyY⟩
        have h2 : 2 ≤ #(f_e ∩ Y) := (card_pair hvy).symm.trans_le (card_le_card hpair_sub)
        have h1 := hY_inter f_e hfG
        omega
      · push Not at hex_e
        rcases hGne with ⟨e, heG⟩
        have hk2_le : k - 2 ≤ #e := by rw [G.edge_card e heG]; omega
        obtain ⟨S, hSe, hS_card⟩ := exists_subset_card_eq hk2_le
        have hdiff_pos : 0 < #(e \ S) := by
          rw [card_sdiff_of_subset hSe, G.edge_card e heG, hS_card]; omega
        rcases card_pos.mp hdiff_pos with ⟨z, hz⟩
        rcases Finset.mem_sdiff.mp hz with ⟨hze, hzS⟩
        have hins_sh : insert z S ∈ G.shadowHypergraph.edges :=
          (mem_shadowHypergraph_edges_iff (by omega : 1 ≤ k)).mpr
            ⟨by rw [card_insert_of_notMem hzS, hS_card]; omega, e, heG, insert_subset hze hSe⟩
        have hS_pos : 1 ≤ G.shadowHypergraph.codegree S := by
          rw [codegree_def]
          exact card_pos.mpr ⟨insert z S, mem_filter.mpr ⟨hins_sh, subset_insert z S⟩⟩
        refine ⟨S, hS_card, hS_pos, fun v hv ↦ Finset.mem_sdiff.mpr ⟨mem_univ v, fun hvY ↦ ?_⟩⟩
        rcases (G.shadowHypergraph.mem_neighborhood_iff_insert (by omega : 1 ≤ k - 1)
          (by omega : #S = (k - 1) - 1)).mp hv with ⟨_, hv_sh⟩
        rcases (mem_shadowHypergraph_edges_iff (by omega : 1 ≤ k)).mp hv_sh with
          ⟨_, f_e, hfG, hf_sub⟩
        have hemp := hex_e f_e hfG
        exact (eq_empty_iff_forall_notMem.mp hemp v)
          (mem_inter.mpr ⟨hf_sub (mem_insert_self v S), hvY⟩)
    rcases hex_S with ⟨S, hS_card, hS_pos, hS_sub⟩
    have hcodeg_le : G.shadowHypergraph.codegree S ≤ Fintype.card (Fin n) - #Y := by
      rw [← G.shadowHypergraph.card_neighborhood_eq_codegree (by omega : 1 ≤ k - 1)
        (by omega : #S = (k - 1) - 1)]
      exact (card_le_card hS_sub).trans_eq (by rw [card_sdiff_of_subset (subset_univ Y), card_univ])
    have hmin_le : G.shadowHypergraph.minPosCodegree ≤ Fintype.card (Fin n) - #Y :=
      (G.shadowHypergraph.minPosCodegree_le_codegree (by omega : #S = (k - 1) - 1) hS_pos).trans
        hcodeg_le
    have hY_le_n : #Y ≤ Fintype.card (Fin n) := card_le_univ Y
    have hmin_le_real : (G.shadowHypergraph.minPosCodegree : ℝ) ≤
        (Fintype.card (Fin n) : ℝ) - (#Y : ℝ) := by
      have := (by exact_mod_cast hmin_le :
        (G.shadowHypergraph.minPosCodegree : ℝ) ≤ ((Fintype.card (Fin n) - #Y : ℕ) : ℝ))
      rwa [Nat.cast_sub hY_le_n] at this
    have hN_pos : (0 : ℝ) < (Fintype.card (Fin n) : ℝ) := by simpa [Fintype.card_fin] using hn_pos
    nlinarith

/-- **Strong non-principality of positive codegree Turán density (`Theorem thm:non-principal`)**:
for every integer `k ≥ 3`, there exist two finite `k`-uniform hypergraphs `F₁` and `F₂` such that
`0 < γ^+(F₁, F₂) < min {γ^+(F₁), γ^+(F₂)}`. -/
theorem strong_non_principal_pos_codegree {k : ℕ} (hk : 3 ≤ k) :
    ∃ (F₁ F₂ : Σ m : ℕ, UniformHypergraph k (Fin m)),
      0 < minPosCodegreeTuranDensity k {F₁, F₂} ∧
      minPosCodegreeTuranDensity k {F₁, F₂} <
        min (singleMinPosCodegreeTuranDensity F₁.2) (singleMinPosCodegreeTuranDensity F₂.2) := by
  let F₁ := q2GraphFin k hk
  let F₂ := dGraphFin (k + 1) k hk
  refine ⟨F₁, F₂, ?_, ?_⟩
  · have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
    exact (div_pos one_pos hk_pos).trans_le (main_lemma hk).1
  · have hF₁ : 1 / 2 ≤ singleMinPosCodegreeTuranDensity F₁.2 := by
      rw [← singleMinPosCodegreeTuranDensity_congr (q2Graph_isIso_q2GraphFin k hk)]
      exact half_le_gammaPlus_q2Graph hk
    have hF₂ : 1 / 2 ≤ singleMinPosCodegreeTuranDensity F₂.2 := by
      rw [← singleMinPosCodegreeTuranDensity_congr (dGraph_isIso_dGraphFin (k + 1) k hk)]
      have hD := le_gammaPlus_dGraph (r := k + 1) (k := k) (by omega) hk
      have hfrac : ((↑(k + 1) : ℝ) - 2) / ((k : ℝ) + (↑(k + 1) : ℝ) - 3) = 1 / 2 := by
        have hk_real : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
        have hden : (k : ℝ) + (↑(k + 1) : ℝ) - 3 ≠ 0 := by push_cast; linarith
        rw [div_eq_iff hden]
        push_cast
        ring
      rwa [hfrac] at hD
    have hmin_ge : 1 / 2 ≤
        min (singleMinPosCodegreeTuranDensity F₁.2) (singleMinPosCodegreeTuranDensity F₂.2) :=
      le_min hF₁ hF₂
    have hk_real : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have hkm1_pos : (0 : ℝ) < (k : ℝ) - 1 := by linarith
    have hα_pos : 0 < 1 / (10 * ((k : ℝ) - 1)) := by positivity
    have hlt_half : minPosCodegreeTuranDensity k {F₁, F₂} < 1 / 2 :=
      (main_lemma hk).2.trans_lt (by linarith)
    exact hlt_half.trans_le hmin_ge

end Papers.arxiv_2606_20494

