/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhiwei Guo, Nanxi Pan, Li Li, Yangyang
   Chen, "Signless Laplacian spectral conditions for rainbow matchings in a collection of
   bipartite graphs", arXiv:2608.26712, https://arxiv.org/abs/2608.26712. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_26712.Defs
public import Papers.arxiv_2608_26712.Preliminaries
public import Papers.arxiv_2608_26712.SpectralCalculations
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Main Results for arXiv:2608.26712

This module proves the Section 4 case analysis, shift-rigidity and extremal characterization,
headline theorems (Theorem 2.1, Remark 2.1, and Corollary 2.1), and non-vacuity / extremal
witnesses for Guo, Pan, Li, and Chen, *Signless Laplacian spectral conditions for rainbow matchings
in a collection of bipartite graphs* (`arXiv:2608.26712`, v2), using standard Lean axioms:

- Section 4 Claim 1 (`claim1_middle_edges_mem`).
- Section 4 case analysis (`case1_1_rainbowMatching`, `case1_2_contradiction`,
  `case2_1_eq_graphH1`, `case2_2_eq_graphHk`).
- Backward shift-rigidity for extremal graphs (`IsExtremalLeft`, `IsExtremalRight`,
  `isExtremalLeft_backward_of_bipartiteShiftStep`,
  `isExtremalRight_backward_of_bipartiteShiftStep`,
  `eq_of_isExtremalLeft_no_rainbowMatching`, `eq_of_isExtremalRight_no_rainbowMatching`).
- Extremal matching number and existence (`matchingNumber_extremalBipartiteGraph`,
  `exists_mem_extremalBipartiteSet`).
- Headline results on arbitrary finite bipartite graphs (`theorem_2_1`, `remark_2_1`,
  `corollary_2_1`).
- Non-vacuity and extremal tightness witnesses (`theorem_2_1_nonvacuous`,
  `theorem_2_1_extremal_witness`, `corollary_2_1_nonvacuous_one`, `corollary_2_1_nonvacuous_two`).
-/

namespace Papers.arxiv_2608_26712

open SimpleGraph Matrix

public section

/-! ### Auxiliary graph-isomorphism and spectral helpers -/

private theorem signlessLapSpectralRadius_congr_eq {V : Type*} [Fintype V]
    {G₁ G₂ : SimpleGraph V} [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] (h : G₁ = G₂) :
    G₁.signlessLapSpectralRadius = G₂.signlessLapSpectralRadius := by
  subst h; exact SimpleGraph.signlessLapSpectralRadius_congr _ _

private theorem signlessLapSpectralRadius_bot {V : Type*} [Fintype V]
    [DecidableRel (⊥ : SimpleGraph V).Adj] :
    (⊥ : SimpleGraph V).signlessLapSpectralRadius = 0 := by
  classical
  have hle : (⊥ : SimpleGraph V).signlessLapSpectralRadius ≤ 0 := by
    rcases isEmpty_or_nonempty V with hE | hNE
    · rw [SimpleGraph.signlessLapSpectralRadius_isEmpty]
    · obtain ⟨v, _, hv_norm, hv_eig⟩ :=
        SimpleGraph.exists_unit_nonneg_eigenvector_signlessLapSpectralRadius (⊥ : SimpleGraph V)
      have hquad : v ⬝ᵥ ((⊥ : SimpleGraph V).signlessLapMatrix ℝ *ᵥ v) = 0 := by
        rw [SimpleGraph.dotProduct_signlessLapMatrix_mulVec]; simp
      have heq : (⊥ : SimpleGraph V).signlessLapSpectralRadius = 0 := by
        calc (⊥ : SimpleGraph V).signlessLapSpectralRadius
            = (⊥ : SimpleGraph V).signlessLapSpectralRadius * (v ⬝ᵥ v) := by rw [hv_norm, mul_one]
          _ = v ⬝ᵥ ((⊥ : SimpleGraph V).signlessLapMatrix ℝ *ᵥ v) := by
              rw [hv_eig, dotProduct_smul, smul_eq_mul, mul_comm]
          _ = 0 := hquad
      exact heq.le
  exact le_antisymm hle (SimpleGraph.signlessLapSpectralRadius_nonneg _)

private def mapEquivIso {V W : Type*} (G : SimpleGraph V) (φ : V ≃ W) :
    G ≃g G.map φ.toEmbedding where
  toEquiv := φ
  map_rel_iff' := fun {u v} ↦ by
    simp only [SimpleGraph.map_adj, Equiv.toEmbedding_apply, EmbeddingLike.apply_eq_iff_eq]
    exact ⟨fun ⟨_, _, hadj, h1, h2⟩ ↦ h1 ▸ h2 ▸ hadj, fun hadj ↦ ⟨u, v, hadj, rfl, rfl⟩⟩

private theorem map_equiv_adj {V W : Type*} (G : SimpleGraph V) (φ : V ≃ W) (u v : V) :
    (G.map φ.toEmbedding).Adj (φ u) (φ v) ↔ G.Adj u v := (mapEquivIso G φ).map_rel_iff

private theorem map_equiv_injective {V W : Type*} (φ : V ≃ W) :
    Function.Injective (fun G : SimpleGraph V ↦ G.map φ.toEmbedding) := fun G₁ G₂ hEq ↦ by
  ext u v
  have h := congrArg (fun H : SimpleGraph W ↦ H.Adj (φ u) (φ v)) hEq
  rw [map_equiv_adj, map_equiv_adj] at h; exact h.to_iff

private theorem map_kelmans_equiv {V W : Type*} (G : SimpleGraph V) (φ : V ≃ W) (u v : V) :
    (G.kelmans u v).map φ.toEmbedding = (G.map φ.toEmbedding).kelmans (φ u) (φ v) := by
  ext x y
  obtain ⟨a, rfl⟩ := φ.surjective x; obtain ⟨b, rfl⟩ := φ.surjective y
  rw [map_equiv_adj, SimpleGraph.kelmans_adj, SimpleGraph.kelmans_adj]
  simp only [map_equiv_adj, ne_eq, EmbeddingLike.apply_eq_iff_eq]

private theorem connected_completeBipartiteGraph {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    (completeBipartiteGraph (Fin m) (Fin n)).Connected := by
  let u₀ : Fin m := ⟨0, by omega⟩; let v₀ : Fin n := ⟨0, by omega⟩
  have : Nonempty (Fin m ⊕ Fin n) := ⟨.inl u₀⟩
  have hL : ∀ u : Fin m, (completeBipartiteGraph (Fin m) (Fin n)).Reachable (.inl u) (.inr v₀) :=
    fun _ ↦ SimpleGraph.Adj.reachable (Or.inl ⟨rfl, rfl⟩)
  have hR : ∀ v : Fin n, (completeBipartiteGraph (Fin m) (Fin n)).Reachable (.inr v) (.inl u₀) :=
    fun _ ↦ SimpleGraph.Adj.reachable (Or.inr ⟨rfl, rfl⟩)
  have huv : (completeBipartiteGraph (Fin m) (Fin n)).Adj (.inl u₀) (.inr v₀) := Or.inl ⟨rfl, rfl⟩
  refine ⟨fun x y ↦ ?_⟩
  rcases x with u | v <;> rcases y with u' | v'
  · exact (hL u).trans (hL u').symm
  · exact (hL u).trans (huv.symm.reachable.trans (hR v').symm)
  · exact (hR v).trans (huv.reachable.trans (hL u').symm)
  · exact (hR v).trans (hR v').symm

private theorem signlessLapSpectralRadius_lt_extremalBipartiteGraph_of_lt {k a b : ℕ}
    (hk : 2 ≤ k) (hb : 1 ≤ b)
    {G : SimpleGraph ((Fin (k - 1) ⊕ Fin b) ⊕ Fin (a - k + 1))} [DecidableRel G.Adj]
    (hlt : G < extremalBipartiteGraph k a b) :
    G.signlessLapSpectralRadius < sharpThreshold k b := by
  classical
  have hle : G ≤ extremalBipartiteGraph k a b := hlt.le
  let G₀ : SimpleGraph (Fin (k - 1) ⊕ Fin b) := G.comap Sum.inl
  have hG_eq : G = G₀ ⊕g (⊥ : SimpleGraph (Fin (a - k + 1))) := by
    ext x y
    rcases x with x₁ | x₂ <;> rcases y with y₁ | y₂
    · simp [G₀]
    · simp only [SimpleGraph.sum_adj, iff_false]
      exact fun hadj ↦ by have h := hle hadj; rw [extremalBipartiteGraph_def] at h; simp at h
    · simp only [SimpleGraph.sum_adj, iff_false]
      exact fun hadj ↦ by have h := hle hadj; rw [extremalBipartiteGraph_def] at h; simp at h
    · simp only [SimpleGraph.sum_adj_inr, SimpleGraph.bot_adj, iff_false]
      exact fun hadj ↦ by have h := hle hadj; rw [extremalBipartiteGraph_def] at h; simp at h
  have hG₀_le : G₀ ≤ completeBipartiteGraph (Fin (k - 1)) (Fin b) := fun _ _ huv ↦ by
    have h := hle huv
    rwa [extremalBipartiteGraph_def, SimpleGraph.sum_adj_inl] at h
  have hG₀_lt : G₀ < completeBipartiteGraph (Fin (k - 1)) (Fin b) :=
    lt_of_le_of_ne hG₀_le fun hEq ↦ hlt.ne (by rw [hG_eq, hEq, extremalBipartiteGraph_def])
  have hspec_lt :=
    (connected_completeBipartiteGraph (by omega) hb).signlessLapSpectralRadius_lt_of_lt_right hG₀_lt
  have hG_spec : G.signlessLapSpectralRadius = G₀.signlessLapSpectralRadius := by
    rw [signlessLapSpectralRadius_congr_eq hG_eq, signlessLapSpectralRadius_sum_bot]
  have hK_spec : (completeBipartiteGraph (Fin (k - 1)) (Fin b)).signlessLapSpectralRadius =
      sharpThreshold k b := by
    rw [← signlessLapSpectralRadius_extremalBipartiteGraph hk hb,
      signlessLapSpectralRadius_congr_eq (extremalBipartiteGraph_def k a b),
      signlessLapSpectralRadius_sum_bot]
  linarith

private theorem signlessLapSpectralRadius_lt_of_iso_extremal {V : Type*} [Fintype V] {k a b : ℕ}
    (hk : 2 ≤ k) (hb : 1 ≤ b) {G H : SimpleGraph V} [DecidableRel G.Adj]
    (e : H ≃g extremalBipartiteGraph k a b) (hlt : G < H) :
    G.signlessLapSpectralRadius < sharpThreshold k b := by
  classical
  let G' := G.map e.toEquiv.toEmbedding
  have hle' : G' ≤ extremalBipartiteGraph k a b := fun x y hxy ↦ by
    rw [SimpleGraph.map_adj] at hxy
    obtain ⟨u, v, huv, rfl, rfl⟩ := hxy
    exact e.map_rel_iff.mpr (hlt.le huv)
  have hne' : G' ≠ extremalBipartiteGraph k a b := fun hEq ↦ hlt.ne <| by
    ext u v
    have h := congrArg (fun K : SimpleGraph _ ↦ K.Adj (e.toEquiv u) (e.toEquiv v)) hEq
    dsimp only [G'] at h
    rw [map_equiv_adj] at h
    exact h.to_iff.trans e.map_rel_iff
  rw [(mapEquivIso G e.toEquiv).signlessLapSpectralRadius_eq]
  exact signlessLapSpectralRadius_lt_extremalBipartiteGraph_of_lt hk hb (lt_of_le_of_ne hle' hne')

private theorem le_graphHr_of_not_mem_matchingEdge {k a b : ℕ}
    (hka : k ≤ a) (hkb : k ≤ b) {G : SimpleGraph (Fin a ⊕ Fin b)}
    (hshift : IsBipartiteShifted G) {j : Fin k}
    (hnot : matchingEdge hka hkb j ∉ G.edgeSet) :
    G ≤ graphHr k a b (j.val + 1) := by
  obtain ⟨hbip, _, _⟩ := (isBipartiteShifted_def G).mp hshift
  rintro (u | v) (u' | v') hadj
  · exact absurd (hbip hadj) (by simp)
  · rw [graphHr_adj_inl_inr]
    by_contra hnotlt
    push Not at hnotlt
    have hu : (⟨j.val, Nat.lt_of_lt_of_le j.isLt hka⟩ : Fin a) ≤ u := by
      change j.val ≤ u.val; omega
    have hv : (⟨k - 1 - j.val, by omega⟩ : Fin b) ≤ v' := by
      change k - 1 - j.val ≤ v'.val; omega
    exact hnot (by rw [matchingEdge_def]; exact isBipartiteShifted_adj_of_le hshift hadj hu hv)
  · rw [graphHr_adj_inr_inl]
    by_contra hnotlt
    push Not at hnotlt
    have hu : (⟨j.val, Nat.lt_of_lt_of_le j.isLt hka⟩ : Fin a) ≤ u' := by
      change j.val ≤ u'.val; omega
    have hv : (⟨k - 1 - j.val, by omega⟩ : Fin b) ≤ v := by
      change k - 1 - j.val ≤ v.val; omega
    exact hnot (by rw [matchingEdge_def]; exact isBipartiteShifted_adj_of_le hshift hadj.symm hu hv)
  · exact absurd (hbip hadj) (by simp)

/-! ### Section 4 Claim 1 -/

/-- Section 4 Claim 1 (`claim1a`, `Main.tex:292-322`): in any bipartite-shifted family with
`q(S_i) ≥ b + k - 1`, every middle matching edge `e_j` (`1 ≤ j ≤ k - 2`) belongs to every `S_i`. -/
theorem claim1_middle_edges_mem {k a b : ℕ} (hk : 2 ≤ k) (hka : k ≤ a) (hab : a ≤ b)
    (S : Fin k → SimpleGraph (Fin a ⊕ Fin b)) [∀ i, DecidableRel (S i).Adj]
    (hshift : ∀ i, IsBipartiteShifted (S i))
    (hq : ∀ i, sharpThreshold k b ≤ (S i).signlessLapSpectralRadius) :
    ∀ i : Fin k, ∀ j : Fin k, 1 ≤ j.val → j.val ≤ k - 2 →
      matchingEdge hka (le_trans hka hab) j ∈ (S i).edgeSet := by
  intro i j hj1 hj2
  by_contra hnot
  have hmono : (S i).signlessLapSpectralRadius ≤
      (graphHr k a b (j.val + 1)).signlessLapSpectralRadius :=
    SimpleGraph.signlessLapSpectralRadius_mono
      (le_graphHr_of_not_mem_matchingEdge hka (le_trans hka hab) (hshift i) hnot)
  have hlt := signlessLapSpectralRadius_graphHr_lt_sharpThreshold (k := k) (a := a) (b := b)
    (r := j.val + 1) hab hka (by omega) (by omega)
  linarith [hq i]

/-! ### Section 4 Case Analysis -/

private def swapTwoFin {k : ℕ} (z₀ z₁ w w' : Fin k) : Fin k ≃ Fin k :=
  (Equiv.swap z₁ (Equiv.swap z₀ w w')).trans (Equiv.swap z₀ w)

private theorem swapTwoFin_apply_left {k : ℕ} {z₀ z₁ w w' : Fin k}
    (hz : z₀ ≠ z₁) (hw : w ≠ w') : swapTwoFin z₀ z₁ w w' z₀ = w := by
  dsimp [swapTwoFin]
  have hne : z₀ ≠ Equiv.swap z₀ w w' := fun hEq ↦ by
    have := congrArg (Equiv.swap z₀ w) hEq
    rw [Equiv.swap_apply_left, Equiv.swap_apply_self] at this
    exact hw this
  rw [Equiv.swap_apply_of_ne_of_ne hz hne, Equiv.swap_apply_left]

private theorem swapTwoFin_apply_right {k : ℕ} (z₀ z₁ w w' : Fin k) :
    swapTwoFin z₀ z₁ w w' z₁ = w' := by
  dsimp [swapTwoFin]; rw [Equiv.swap_apply_left, Equiv.swap_apply_self]

/-- Section 4 Case 1.1 (`Main.tex:326-330`): if all middle matching edges belong to every `S_i`
and the two extreme matching edges `e_0` and `e_{k-1}` appear in distinct graphs `S_w` and
`S_{w'}`, then `S` admits a rainbow matching of size `k`. -/
theorem case1_1_rainbowMatching {k a b : ℕ} (hk : 2 ≤ k) (hka : k ≤ a) (hkb : k ≤ b)
    (S : Fin k → SimpleGraph (Fin a ⊕ Fin b))
    (hmid : ∀ i : Fin k, ∀ j : Fin k, 1 ≤ j.val → j.val ≤ k - 2 →
      matchingEdge hka hkb j ∈ (S i).edgeSet)
    (hend : ∃ w w' : Fin k, w ≠ w' ∧
      matchingEdge hka hkb ⟨0, by omega⟩ ∈ (S w).edgeSet ∧
      matchingEdge hka hkb ⟨k - 1, by omega⟩ ∈ (S w').edgeSet) :
    HasRainbowMatching S k := by
  obtain ⟨w, w', hww', hw, hw'⟩ := hend
  let z₀ : Fin k := ⟨0, by omega⟩
  let z₁ : Fin k := ⟨k - 1, by omega⟩
  have hz : z₀ ≠ z₁ := fun hEq ↦ by have := congrArg Fin.val hEq; dsimp [z₀, z₁] at this; omega
  let σ : Fin k ≃ Fin k := swapTwoFin z₀ z₁ w w'
  have hσ0 : σ z₀ = w := swapTwoFin_apply_left hz hww'
  have hσ1 : σ z₁ = w' := swapTwoFin_apply_right z₀ z₁ w w'
  rw [hasRainbowMatching_fin_iff]
  refine ⟨fun i ↦ matchingEdge hka hkb (σ.symm i), fun i ↦ ?_,
    fun i j hij ↦ pairwise_disjoint_matchingEdge hka hkb fun h ↦ hij (σ.symm.injective h)⟩
  dsimp only
  by_cases h0 : σ.symm i = z₀
  · rw [h0, show i = w by rw [← hσ0, ← h0, Equiv.apply_symm_apply]]; exact hw
  · by_cases h1 : σ.symm i = z₁
    · rw [h1, show i = w' by rw [← hσ1, ← h1, Equiv.apply_symm_apply]]; exact hw'
    · have hv0 : (σ.symm i).val ≠ 0 := fun h ↦ h0 (Fin.ext h)
      have hv1 : (σ.symm i).val ≠ k - 1 := fun h ↦ h1 (Fin.ext h)
      have hlt := (σ.symm i).isLt
      exact hmid i (σ.symm i) (by omega) (by omega)

/-- Section 4 Case 1.2 (`Main.tex:330-332`): it is impossible that all graphs except at most
one omit both `e_0` and `e_{k-1}` when every `S_i` is bipartite-shifted with
`q(S_i) ≥ b + k - 1`. -/
theorem case1_2_contradiction {k a b : ℕ} (hk : 2 ≤ k) (hka : k ≤ a) (hab : a ≤ b)
    (S : Fin k → SimpleGraph (Fin a ⊕ Fin b)) [∀ i, DecidableRel (S i).Adj]
    (hshift : ∀ i, IsBipartiteShifted (S i))
    (hq : ∀ i, sharpThreshold k b ≤ (S i).signlessLapSpectralRadius)
    (honly : ∃ w : Fin k, ∀ i : Fin k, i ≠ w →
      matchingEdge hka (le_trans hka hab) ⟨0, by omega⟩ ∉ (S i).edgeSet ∧
      matchingEdge hka (le_trans hka hab) ⟨k - 1, by omega⟩ ∉ (S i).edgeSet) :
    False := by
  obtain ⟨w, hw⟩ := honly
  obtain ⟨i, hi⟩ : ∃ i : Fin k, i ≠ w := by
    by_cases h0 : w = ⟨0, by omega⟩
    · exact ⟨⟨1, by omega⟩, fun hEq ↦ by
        have := congrArg Fin.val (hEq.trans h0); dsimp at this; omega⟩
    · exact ⟨⟨0, by omega⟩, Ne.symm h0⟩
  obtain ⟨hnot0, hnotk⟩ := hw i hi
  have hle : S i ≤ graphHr k a b k := by
    have h := le_graphHr_of_not_mem_matchingEdge hka (le_trans hka hab) (hshift i) hnotk
    rwa [show (k - 1) + 1 = k by omega] at h
  have hne : S i ≠ graphHr k a b k := fun hEq ↦ hnot0 <| by
    rw [hEq, matchingEdge_def]
    change (graphHr k a b k).Adj (.inl ⟨0, _⟩) (.inr ⟨k - 1 - 0, _⟩)
    rw [graphHr_adj_inl_inr]; exact Or.inl (by dsimp; omega)
  have hspec := signlessLapSpectralRadius_lt_of_iso_extremal hk (by omega)
    (graphHkIsoExtremal (b := b) (by omega) hka) (lt_of_le_of_ne hle hne)
  linarith [hq i]

/-- Section 4 Case 2.1 (`Main.tex:339-342`): if `e_0` belongs to no `S_i` in a
bipartite-shifted family with `q(S_i) ≥ b + k - 1`, then `a = b` and `S_i = H_1` for all `i`. -/
theorem case2_1_eq_graphH1 {k a b : ℕ} (hk : 2 ≤ k) (hka : k ≤ a) (hab : a ≤ b)
    (S : Fin k → SimpleGraph (Fin a ⊕ Fin b)) [∀ i, DecidableRel (S i).Adj]
    (hshift : ∀ i, IsBipartiteShifted (S i))
    (hq : ∀ i, sharpThreshold k b ≤ (S i).signlessLapSpectralRadius)
    (hno0 : ∀ i, matchingEdge hka (le_trans hka hab) ⟨0, by omega⟩ ∉ (S i).edgeSet) :
    a = b ∧ ∀ i, S i = graphHr k a b 1 := by
  have hle : ∀ i, S i ≤ graphHr k a b 1 := fun i ↦
    le_graphHr_of_not_mem_matchingEdge hka (le_trans hka hab) (hshift i) (hno0 i)
  have hab_eq : a = b := by
    let i₀ : Fin k := ⟨0, by omega⟩
    have h1 := hq i₀
    have h2 := SimpleGraph.signlessLapSpectralRadius_mono (hle i₀)
    have h3 := signlessLapSpectralRadius_graphH1 (a := a) (b := b) hk (by omega) (le_trans hka hab)
    rw [sharpThreshold_def] at h1; rw [sharpThreshold_def] at h3
    have hba : b ≤ a := by exact_mod_cast (show (b : ℝ) ≤ (a : ℝ) by linarith)
    omega
  refine ⟨hab_eq, fun i ↦ by_contra fun hne ↦ ?_⟩
  have hspec := signlessLapSpectralRadius_lt_of_iso_extremal hk (by omega)
    (graphH1IsoExtremal (a := a) (by omega) (le_trans hka hab)) (lt_of_le_of_ne (hle i) hne)
  have hst : sharpThreshold k a = sharpThreshold k b := by rw [hab_eq]
  linarith [hq i]

/-- Section 4 Case 2.2 (`Main.tex:344-348`): if `e_{k-1}` belongs to no `S_i` in a
bipartite-shifted family with `q(S_i) ≥ b + k - 1`, then `S_i = H_k` for all `i`. -/
theorem case2_2_eq_graphHk {k a b : ℕ} (hk : 2 ≤ k) (hka : k ≤ a) (hab : a ≤ b)
    (S : Fin k → SimpleGraph (Fin a ⊕ Fin b)) [∀ i, DecidableRel (S i).Adj]
    (hshift : ∀ i, IsBipartiteShifted (S i))
    (hq : ∀ i, sharpThreshold k b ≤ (S i).signlessLapSpectralRadius)
    (hnok : ∀ i, matchingEdge hka (le_trans hka hab) ⟨k - 1, by omega⟩ ∉ (S i).edgeSet) :
    ∀ i, S i = graphHr k a b k := fun i ↦ by
  have hle : S i ≤ graphHr k a b k := by
    have h := le_graphHr_of_not_mem_matchingEdge hka (le_trans hka hab) (hshift i) (hnok i)
    rwa [show (k - 1) + 1 = k by omega] at h
  by_contra hne
  have hspec := signlessLapSpectralRadius_lt_of_iso_extremal hk (by omega)
    (graphHkIsoExtremal (b := b) (by omega) hka) (lt_of_le_of_ne hle hne)
  linarith [hq i]

/-! ### Shift-rigidity and extremal characterization -/

/-- A bipartite graph on `Fin a ⊕ Fin b` is left-extremal for parameter `k` if there is a subset
`A ⊆ Fin a` of size `k - 1` whose vertices are adjacent to all of `Fin b`, with no other edges. -/
def IsExtremalLeft {a b : ℕ} (k : ℕ) (G : SimpleGraph (Fin a ⊕ Fin b)) : Prop :=
  ∃ A : Finset (Fin a), A.card = k - 1 ∧
    ∀ u v, G.Adj u v ↔
      ∃ x ∈ A, ∃ y : Fin b, (u = .inl x ∧ v = .inr y) ∨ (u = .inr y ∧ v = .inl x)

theorem isExtremalLeft_def {a b : ℕ} (k : ℕ) (G : SimpleGraph (Fin a ⊕ Fin b)) :
    IsExtremalLeft k G ↔
      ∃ A : Finset (Fin a), A.card = k - 1 ∧
        ∀ u v, G.Adj u v ↔
          ∃ x ∈ A, ∃ y : Fin b, (u = .inl x ∧ v = .inr y) ∨ (u = .inr y ∧ v = .inl x) := by
  rfl

/-- A bipartite graph on `Fin a ⊕ Fin b` is right-extremal for parameter `k` if there is a subset
`B ⊆ Fin b` of size `k - 1` whose vertices are adjacent to all of `Fin a`, with no other edges. -/
def IsExtremalRight {a b : ℕ} (k : ℕ) (G : SimpleGraph (Fin a ⊕ Fin b)) : Prop :=
  ∃ B : Finset (Fin b), B.card = k - 1 ∧
    ∀ u v, G.Adj u v ↔
      ∃ x : Fin a, ∃ y ∈ B, (u = .inl x ∧ v = .inr y) ∨ (u = .inr y ∧ v = .inl x)

theorem isExtremalRight_def {a b : ℕ} (k : ℕ) (G : SimpleGraph (Fin a ⊕ Fin b)) :
    IsExtremalRight k G ↔
      ∃ B : Finset (Fin b), B.card = k - 1 ∧
        ∀ u v, G.Adj u v ↔
          ∃ x : Fin a, ∃ y ∈ B, (u = .inl x ∧ v = .inr y) ∨ (u = .inr y ∧ v = .inl x) := by
  rfl

private theorem card_filter_lt_fin {n m : ℕ} (hm : m ≤ n) :
    (Finset.univ.filter fun u : Fin n ↦ u.val < m).card = m := by
  let f : Fin m ↪ Fin n :=
    ⟨fun i ↦ ⟨i.val, Nat.lt_of_lt_of_le i.isLt hm⟩, fun _ _ h ↦ Fin.ext (by simpa using h)⟩
  have hset : (Finset.univ.filter fun u : Fin n ↦ u.val < m) = Finset.univ.map f := by
    ext u
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, f]
    exact ⟨fun hu ↦ ⟨⟨u.val, hu⟩, rfl⟩, fun ⟨i, hi⟩ ↦ hi ▸ i.isLt⟩
  rw [hset, Finset.card_map, Finset.card_univ, Fintype.card_fin]

private theorem isExtremalLeft_graphHk {k a b : ℕ} (hk : 1 ≤ k) (hka : k ≤ a) :
    IsExtremalLeft k (graphHr k a b k) := by
  refine ⟨Finset.univ.filter fun u : Fin a ↦ u.val < k - 1, card_filter_lt_fin (by omega), ?_⟩
  rintro (x | y) (x' | y') <;> simp

private theorem isExtremalRight_graphH1 {k a b : ℕ} (hk : 1 ≤ k) (hkb : k ≤ b) :
    IsExtremalRight k (graphHr k a b 1) := by
  refine ⟨Finset.univ.filter fun v : Fin b ↦ v.val < k - 1, card_filter_lt_fin (by omega), ?_⟩
  rintro (x | y) (x' | y') <;> simp

private theorem iso_extremalBipartiteGraph_of_isExtremalLeft {k a b : ℕ}
    (hk : 1 ≤ k) (hka : k ≤ a) {G : SimpleGraph (Fin a ⊕ Fin b)}
    (hext : IsExtremalLeft k G) :
    Nonempty (G ≃g extremalBipartiteGraph k a b) := by
  classical
  obtain ⟨A, hAcard, hAadj⟩ := (isExtremalLeft_def k G).mp hext
  have hcard1 : Fintype.card {x : Fin a // x ∈ A} = k - 1 := by rw [Fintype.card_coe, hAcard]
  have hcard2 : Fintype.card {x : Fin a // x ∉ A} = a - k + 1 := by
    have h1 := Fintype.card_subtype_compl (fun x : Fin a ↦ x ∈ A)
    rw [Fintype.card_fin, hcard1] at h1
    omega
  let e₁ : {x : Fin a // x ∈ A} ≃ Fin (k - 1) := Fintype.equivFinOfCardEq hcard1
  let e₂ : {x : Fin a // x ∉ A} ≃ Fin (a - k + 1) := Fintype.equivFinOfCardEq hcard2
  let φ : Fin a ⊕ Fin b ≃ (Fin (k - 1) ⊕ Fin b) ⊕ Fin (a - k + 1) :=
    (((Equiv.sumCompl (fun x : Fin a ↦ x ∈ A)).symm.trans (e₁.sumCongr e₂)).sumCongr
      (Equiv.refl (Fin b))).trans
      ((Equiv.sumAssoc _ _ _).trans
        (((Equiv.refl _).sumCongr (Equiv.sumComm _ _)).trans (Equiv.sumAssoc _ _ _).symm))
  have hpos : ∀ (x : Fin a) (hx : x ∈ A), φ (.inl x) = .inl (.inl (e₁ ⟨x, hx⟩)) := fun x hx ↦ by
    simp [φ, Equiv.sumCompl_symm_apply_of_pos hx]
  have hneg : ∀ (x : Fin a) (hx : x ∉ A), φ (.inl x) = .inr (e₂ ⟨x, hx⟩) := fun x hx ↦ by
    simp [φ, Equiv.sumCompl_symm_apply_of_neg hx]
  have hinr : ∀ y : Fin b, φ (.inr y) = .inl (.inr y) := fun y ↦ by simp [φ]
  refine ⟨⟨φ, ?_⟩⟩
  rintro (x | y) (x' | y') <;> rw [hAadj]
  · by_cases hx : x ∈ A <;> by_cases hx' : x' ∈ A <;>
      simp [hpos, hneg, hx, hx', extremalBipartiteGraph_def]
  · by_cases hx : x ∈ A <;> simp [hpos, hneg, hinr, hx, extremalBipartiteGraph_def]
  · by_cases hx' : x' ∈ A <;> simp [hpos, hneg, hinr, hx', extremalBipartiteGraph_def]
  · simp [hinr, extremalBipartiteGraph_def]

private theorem kelmans_eq_self_of_neighborSet_eq {V : Type*} {G : SimpleGraph V} {p q : V}
    (hnadj : ¬ G.Adj p q)
    (heq : (G.kelmans p q).neighborSet p = (G.kelmans p q).neighborSet q) :
    G.kelmans p q = G := by
  rw [G.kelmans_eq_self_iff]
  intro z hz
  have hmem : z ∈ (G.kelmans p q).neighborSet p := by
    rw [G.kelmans_neighborSet_u]
    exact Or.inr ⟨hz, fun hzp ↦ hnadj (hzp ▸ hz).symm⟩
  rw [heq, G.kelmans_neighborSet_v] at hmem
  exact hmem.2

private theorem signlessLapSpectralRadius_induce_eq_of_isolated {V : Type*} [Fintype V]
    (H : SimpleGraph V) [DecidableRel H.Adj]
    (W : Set V) [Fintype W] [DecidableRel (H.induce W).Adj]
    (hiso : ∀ z, z ∉ W → ∀ w, ¬ H.Adj z w) :
    (H.induce W).signlessLapSpectralRadius = H.signlessLapSpectralRadius := by
  classical
  let e : (H.induce W) ⊕g (⊥ : SimpleGraph {z : V // z ∉ W}) ≃g H :=
    { toEquiv := Equiv.sumCompl (· ∈ W)
      map_rel_iff' := by
        rintro (⟨a, ha⟩ | ⟨a, ha⟩) (⟨b, hb⟩ | ⟨b, hb⟩)
        · simp
        · simp only [Equiv.sumCompl_apply_inl, Equiv.sumCompl_apply_inr, SimpleGraph.sum_adj,
            iff_false]
          exact fun h ↦ hiso b hb a h.symm
        · simp only [Equiv.sumCompl_apply_inr, Equiv.sumCompl_apply_inl, SimpleGraph.sum_adj,
            iff_false]
          exact fun h ↦ hiso a ha b h
        · simp only [Equiv.sumCompl_apply_inr, SimpleGraph.sum_adj_inr, SimpleGraph.bot_adj,
            iff_false]
          exact fun h ↦ hiso a ha b h }
  rw [← e.signlessLapSpectralRadius_eq, signlessLapSpectralRadius_sum_bot]

private theorem connected_of_iso {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (hG : G.Connected) : H.Connected := by
  have : Nonempty W := ⟨e hG.nonempty.some⟩
  exact ⟨fun x y ↦ by simpa using (hG.preconnected (e.symm x) (e.symm y)).map e.toHom⟩

/-- Backward shift-rigidity for left-extremal graphs: if a single `BipartiteShiftStep` produces a
left-extremal graph `G'` from a bipartite graph `G` with `q(G) ≥ b + k - 1`, then `G` itself is
already left-extremal. -/
theorem isExtremalLeft_backward_of_bipartiteShiftStep {k a b : ℕ}
    (hk : 2 ≤ k) (hka : k ≤ a) (hab : a ≤ b)
    {G G' : SimpleGraph (Fin a ⊕ Fin b)} [DecidableRel G.Adj]
    (hbip : G ≤ completeBipartiteGraph (Fin a) (Fin b))
    (hstep : BipartiteShiftStep G G')
    (hext : IsExtremalLeft k G')
    (hq : sharpThreshold k b ≤ G.signlessLapSpectralRadius) :
    IsExtremalLeft k G := by
  classical
  obtain ⟨A, hAcard, hAadj⟩ := (isExtremalLeft_def k G').mp hext
  have hG'_LR : ∀ (x : Fin a) (y : Fin b), G'.Adj (.inl x) (.inr y) ↔ x ∈ A := fun x y ↦ by
    rw [hAadj]; simp
  have hG'_RL : ∀ (y : Fin b) (x : Fin a), G'.Adj (.inr y) (.inl x) ↔ x ∈ A := fun y x ↦ by
    rw [G'.adj_comm, hG'_LR]
  have hG'_LL : ∀ x₁ x₂ : Fin a, ¬ G'.Adj (.inl x₁) (.inl x₂) := fun _ _ ↦ by rw [hAadj]; simp
  have hG'_RR : ∀ y₁ y₂ : Fin b, ¬ G'.Adj (.inr y₁) (.inr y₂) := fun _ _ ↦ by rw [hAadj]; simp
  cases hstep with
  | right hlt_y =>
    rename_i y₁ y₂
    have hEq := kelmans_eq_self_of_neighborSet_eq (G := G) (p := .inr y₁) (q := .inr y₂)
      (fun h ↦ by simpa using hbip h) (by
        ext z; rcases z with x | y
        · rw [SimpleGraph.mem_neighborSet, SimpleGraph.mem_neighborSet, hG'_RL, hG'_RL]
        · rw [SimpleGraph.mem_neighborSet, SimpleGraph.mem_neighborSet]
          exact ⟨fun h ↦ (hG'_RR _ _ h).elim, fun h ↦ (hG'_RR _ _ h).elim⟩)
    rwa [← hEq]
  | left hlt_x =>
    rename_i x₁ x₂
    have hx12 : x₁ ≠ x₂ := ne_of_lt hlt_x
    have hnadj : ¬ G.Adj (.inl x₁) (.inl x₂) := fun h ↦ by simpa using hbip h
    by_cases hsame : x₁ ∈ A ↔ x₂ ∈ A
    · have hEq := kelmans_eq_self_of_neighborSet_eq hnadj (by
        ext z; rcases z with x | y
        · rw [SimpleGraph.mem_neighborSet, SimpleGraph.mem_neighborSet]
          exact ⟨fun h ↦ (hG'_LL _ _ h).elim, fun h ↦ (hG'_LL _ _ h).elim⟩
        · rw [SimpleGraph.mem_neighborSet, SimpleGraph.mem_neighborSet, hG'_LR, hG'_LR]
          exact hsame)
      rwa [← hEq]
    · by_cases hx1 : x₁ ∈ A
      · have hx2 : x₂ ∉ A := fun h ↦ hsame ⟨fun _ ↦ h, fun _ ↦ hx1⟩
        have hunion : ∀ y : Fin b, G.Adj (.inl x₁) (.inr y) ∨ G.Adj (.inl x₂) (.inr y) := fun y ↦ by
          have hm : Sum.inr y ∈ (G.kelmans (.inl x₁) (.inl x₂)).neighborSet (.inl x₁) :=
            (hG'_LR x₁ y).mpr hx1
          rw [G.kelmans_neighborSet_u] at hm
          exact hm.elim Or.inl (fun h ↦ Or.inr h.1)
        have hdisj : ∀ y : Fin b, ¬ (G.Adj (.inl x₁) (.inr y) ∧ G.Adj (.inl x₂) (.inr y)) := by
          intro y ⟨h1, h2⟩
          have hm : Sum.inr y ∈ (G.kelmans (.inl x₁) (.inl x₂)).neighborSet (.inl x₂) := by
            rw [G.kelmans_neighborSet_v]; exact ⟨h2, Set.mem_insert_of_mem _ h1⟩
          exact hx2 ((hG'_LR x₂ y).mp hm)
        let S : Finset (Fin b) := Finset.univ.filter fun y : Fin b ↦ G.Adj (.inl x₁) (.inr y)
        have hG_x1 : ∀ y : Fin b, G.Adj (.inl x₁) (.inr y) ↔ y ∈ S := fun y ↦ by simp [S]
        have hG_x2 : ∀ y : Fin b, G.Adj (.inl x₂) (.inr y) ↔ y ∉ S := fun y ↦ by
          rw [← hG_x1 y]
          exact ⟨fun h2 h1 ↦ hdisj y ⟨h1, h2⟩, fun h1 ↦ (hunion y).resolve_left h1⟩
        have hG_other : ∀ (x : Fin a) (y : Fin b), x ≠ x₁ → x ≠ x₂ →
            (G.Adj (.inl x) (.inr y) ↔ x ∈ A) := fun x y h1 h2 ↦
          (G.kelmans_adj_of_ne (u := .inl x₁) (v := .inl x₂) (x := .inl x) (y := .inr y)
            (fun h ↦ h1 (Sum.inl.inj h)) (fun h ↦ h2 (Sum.inl.inj h))
            Sum.inr_ne_inl Sum.inr_ne_inl).symm.trans (hG'_LR x y)
        have hG_LL : ∀ u₁ u₂ : Fin a, ¬ G.Adj (.inl u₁) (.inl u₂) := fun _ _ h ↦ by
          simpa using hbip h
        have hG_RR : ∀ v₁ v₂ : Fin b, ¬ G.Adj (.inr v₁) (.inr v₂) := fun _ _ h ↦ by
          simpa using hbip h
        by_cases hS_empty : S = ∅
        · let A' : Finset (Fin a) := insert x₂ (A.erase x₁)
          have hA'_card : A'.card = k - 1 := by
            rw [Finset.card_insert_of_notMem (fun h ↦ hx2 (Finset.mem_of_mem_erase h)),
              Finset.card_erase_of_mem hx1, hAcard]; omega
          have hG_A' : ∀ (x : Fin a) (y : Fin b), G.Adj (.inl x) (.inr y) ↔ x ∈ A' := fun x y ↦ by
            by_cases h1 : x = x₁
            · subst h1; simp [hG_x1, hS_empty, A', hx12]
            · by_cases h2 : x = x₂
              · subst h2; simp [hG_x2, hS_empty, A']
              · rw [hG_other x y h1 h2]; simp [A', h1, h2]
          refine ⟨A', hA'_card, fun u v ↦ ?_⟩
          rcases u with x | y <;> rcases v with x' | y'
          · simp [hG_LL]
          · simp [hG_A']
          · rw [G.adj_comm]; simp [hG_A']
          · simp [hG_RR]
        · by_cases hS_univ : S = Finset.univ
          · have hEq : G.kelmans (.inl x₁) (.inl x₂) = G := by
              rw [G.kelmans_eq_self_iff]
              rintro (u | v) hz
              · exact (hG_LL x₂ u hz).elim
              · exact ((hG_x2 v).mp hz (by rw [hS_univ]; exact Finset.mem_univ v)).elim
            rwa [← hEq]
          · have hS_pos : 1 ≤ S.card :=
              Finset.one_le_card.mpr (Finset.nonempty_iff_ne_empty.mpr hS_empty)
            have hS_lt : S.card < b :=
              lt_of_le_of_ne (by simpa using Finset.card_le_univ S) fun hEq ↦ hS_univ
                (Finset.eq_univ_of_card S (by rw [Fintype.card_fin]; exact hEq))
            by_cases hk2 : k = 2
            · subst hk2
              have hA_eq : A = {x₁} := by
                obtain ⟨x, hxA⟩ := Finset.card_eq_one.mp (by omega : A.card = 1)
                have hxx : x₁ = x := by simpa [hxA] using hx1
                rw [hxA, ← hxx]
              have htwo : ∃ (x y : Fin a) (T : Finset (Fin b)), x ≠ y ∧ T.card = S.card ∧
                  ∀ u v, G.Adj u v ↔
                    (u = .inl x ∧ ∃ w ∈ T, v = .inr w) ∨ (v = .inl x ∧ ∃ w ∈ T, u = .inr w) ∨
                    (u = .inl y ∧ ∃ w ∉ T, v = .inr w) ∨ (v = .inl y ∧ ∃ w ∉ T, u = .inr w) := by
                have hLR : ∀ (x : Fin a) (y : Fin b),
                    G.Adj (.inl x) (.inr y) ↔ (x = x₁ ∧ y ∈ S) ∨ (x = x₂ ∧ y ∉ S) := fun x y ↦ by
                  by_cases h1 : x = x₁
                  · subst h1; simp [hG_x1, hx12]
                  · by_cases h2 : x = x₂
                    · subst h2; simp [hG_x2, Ne.symm hx12]
                    · rw [hG_other x y h1 h2, hA_eq]; simp [h1, h2]
                refine ⟨x₁, x₂, S, hx12, rfl, fun u v ↦ ?_⟩
                rcases u with x | y <;> rcases v with x' | y'
                · simp [hG_LL]
                · simp [hLR]
                · rw [G.adj_comm]; simp [hLR]
                · simp [hG_RR]
              linarith [signlessLapSpectralRadius_two_stars_lt hS_pos hS_lt G htwo]
            · let W : Set (Fin a ⊕ Fin b) := {z |
                match z with | .inl u => u ∈ A ∨ u = x₂ | .inr _ => True}
              have hisoG : ∀ z, z ∉ W → ∀ w, ¬ G.Adj z w := by
                rintro (u | v) hz (u' | v') hadj
                · exact hG_LL u u' hadj
                · have hu : u ∉ A ∧ u ≠ x₂ := by simpa [W] using hz
                  exact hu.1 ((hG_other u v' (fun h ↦ hu.1 (h ▸ hx1)) hu.2).mp hadj)
                · exact hz (by simp [W])
                · exact hz (by simp [W])
              have hisoG' : ∀ z, z ∉ W → ∀ w, ¬ (G.kelmans (.inl x₁) (.inl x₂)).Adj z w := by
                rintro (u | v) hz (u' | v') hadj
                · exact hG'_LL u u' hadj
                · have hu : u ∉ A ∧ u ≠ x₂ := by simpa [W] using hz
                  exact hu.1 ((hG'_LR u v').mp hadj)
                · exact hz (by simp [W])
                · exact hz (by simp [W])
              let p : W := ⟨.inl x₁, by simp [W, hx1]⟩
              let q : W := ⟨.inl x₂, by simp [W]⟩
              have hkel_ind :
                  (G.induce W).kelmans p q = (G.kelmans (.inl x₁) (.inl x₂)).induce W := by
                ext ⟨u, hu⟩ ⟨v, hv⟩
                simp only [SimpleGraph.kelmans_adj, SimpleGraph.induce_adj, ne_eq,
                  Subtype.mk.injEq, p, q]
              have hconn_GW : (G.induce W).Connected := by
                obtain ⟨x₃, hx₃A, hx₃_ne1⟩ := Finset.exists_mem_ne (by omega : 1 < A.card) x₁
                have hx₃_ne2 : x₃ ≠ x₂ := fun h ↦ hx2 (h ▸ hx₃A)
                obtain ⟨y₁, hy₁S⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
                obtain ⟨y₂, hy₂_notS⟩ : ∃ y₂ : Fin b, y₂ ∉ S := by
                  by_contra hall; push Not at hall
                  exact hS_univ (Finset.eq_univ_iff_forall.mpr hall)
                let y₀ : Fin b := ⟨0, by omega⟩
                let r : W := ⟨.inl x₃, by simp [W, hx₃A]⟩
                have : Nonempty W := ⟨r⟩
                have hadj_r : ∀ y : Fin b, (G.induce W).Adj ⟨.inr y, by simp [W]⟩ r := fun y ↦ by
                  change G.Adj (.inr y) (.inl x₃); rw [G.adj_comm]
                  exact (hG_other x₃ y hx₃_ne1 hx₃_ne2).mpr hx₃A
                have hreach_r : ∀ z : W, (G.induce W).Reachable z r := by
                  rintro ⟨u | v, hz⟩
                  · have hu : u ∈ A ∨ u = x₂ := by simpa [W] using hz
                    by_cases h1 : u = x₁
                    · subst u
                      have ha1 : (G.induce W).Adj ⟨.inl x₁, hz⟩ ⟨.inr y₁, by simp [W]⟩ :=
                        (hG_x1 y₁).mpr hy₁S
                      exact ha1.reachable.trans (hadj_r y₁).reachable
                    · by_cases h2 : u = x₂
                      · subst u
                        have ha1 : (G.induce W).Adj ⟨.inl x₂, hz⟩ ⟨.inr y₂, by simp [W]⟩ :=
                          (hG_x2 y₂).mpr hy₂_notS
                        exact ha1.reachable.trans (hadj_r y₂).reachable
                      · have ha1 : (G.induce W).Adj ⟨.inl u, hz⟩ ⟨.inr y₀, by simp [W]⟩ :=
                          (hG_other u y₀ h1 h2).mpr (hu.resolve_right h2)
                        exact ha1.reachable.trans (hadj_r y₀).reachable
                  · exact (hadj_r v).reachable
                exact ⟨fun z₁ z₂ ↦ (hreach_r z₁).trans (hreach_r z₂).symm⟩
              have hnot_iso : ¬ Nonempty ((G.induce W) ≃g (G.induce W).kelmans p q) := by
                rintro ⟨e⟩
                have hconn' := connected_of_iso e hconn_GW
                rw [hkel_ind] at hconn'
                have hno_walk : ∀ t : W, ((G.kelmans (.inl x₁) (.inl x₂)).induce W).Walk q t →
                    q ≠ t → False := by
                  intro t walk hne
                  cases walk with
                  | nil => exact hne rfl
                  | @cons _ w _ hadj _ =>
                    rcases w with ⟨u | v, _⟩
                    · exact hG'_LL x₂ u hadj
                    · exact hx2 ((hG'_LR x₂ v).mp hadj)
                let s : W := ⟨.inr ⟨0, by omega⟩, by simp [W]⟩
                obtain ⟨walk⟩ := hconn'.preconnected q s
                exact hno_walk s walk (fun h ↦ Sum.inl_ne_inr (congrArg Subtype.val h))
              have hlt_spec := signlessLapSpectralRadius_lt_kelmans_of_not_iso hconn_GW hnot_iso
              have hG'_spec : (G.kelmans (.inl x₁) (.inl x₂)).signlessLapSpectralRadius =
                  sharpThreshold k b := by
                obtain ⟨e⟩ := iso_extremalBipartiteGraph_of_isExtremalLeft (by omega) hka hext
                rw [e.signlessLapSpectralRadius_eq,
                  signlessLapSpectralRadius_extremalBipartiteGraph hk (by omega)]
              rw [signlessLapSpectralRadius_induce_eq_of_isolated G W hisoG,
                signlessLapSpectralRadius_congr_eq hkel_ind,
                signlessLapSpectralRadius_induce_eq_of_isolated _ W hisoG', hG'_spec] at hlt_spec
              linarith
      · exfalso
        have hx2 : x₂ ∈ A := by
          by_contra h2; exact hsame ⟨fun h ↦ (hx1 h).elim, fun h ↦ (h2 h).elim⟩
        let y₀ : Fin b := ⟨0, by omega⟩
        have hm2 : Sum.inr y₀ ∈ (G.kelmans (.inl x₁) (.inl x₂)).neighborSet (.inl x₂) :=
          (hG'_LR x₂ y₀).mpr hx2
        rw [G.kelmans_neighborSet_v] at hm2
        have hm1 : Sum.inr y₀ ∈ (G.kelmans (.inl x₁) (.inl x₂)).neighborSet (.inl x₁) := by
          rw [G.kelmans_neighborSet_u]; exact Or.inr ⟨hm2.1, Sum.inr_ne_inl⟩
        exact hx1 ((hG'_LR x₁ y₀).mp hm1)

private theorem isExtremalRight_iff_map_sumComm {k a b : ℕ}
    (G : SimpleGraph (Fin a ⊕ Fin b)) :
    IsExtremalRight k G ↔
      IsExtremalLeft k (G.map (Equiv.sumComm (Fin a) (Fin b)).toEmbedding) := by
  rw [isExtremalRight_def, isExtremalLeft_def]
  constructor <;> rintro ⟨B, hBcard, hBadj⟩ <;> refine ⟨B, hBcard, fun u v ↦ ?_⟩
  · obtain ⟨u', rfl⟩ := (Equiv.sumComm (Fin a) (Fin b)).surjective u
    obtain ⟨v', rfl⟩ := (Equiv.sumComm (Fin a) (Fin b)).surjective v
    rw [map_equiv_adj, hBadj]
    rcases u' with x | y <;> rcases v' with x' | y' <;> simp
  · rw [← map_equiv_adj G (Equiv.sumComm (Fin a) (Fin b)), hBadj]
    rcases u with x | y <;> rcases v with x' | y' <;> simp

private theorem bipartiteShiftStep_map_sumComm {a b : ℕ}
    {G G' : SimpleGraph (Fin a ⊕ Fin b)} (h : BipartiteShiftStep G G') :
    BipartiteShiftStep (G.map (Equiv.sumComm (Fin a) (Fin b)).toEmbedding)
      (G'.map (Equiv.sumComm (Fin a) (Fin b)).toEmbedding) := by
  cases h with
  | left hlt => rw [map_kelmans_equiv]; exact BipartiteShiftStep.right _ hlt
  | right hlt => rw [map_kelmans_equiv]; exact BipartiteShiftStep.left _ hlt

private theorem map_sumComm_le_completeBipartiteGraph {a b : ℕ}
    {G : SimpleGraph (Fin a ⊕ Fin b)} (hbip : G ≤ completeBipartiteGraph (Fin a) (Fin b)) :
    G.map (Equiv.sumComm (Fin a) (Fin b)).toEmbedding ≤ completeBipartiteGraph (Fin b) (Fin a) := by
  intro u v huv; rw [SimpleGraph.map_adj] at huv
  obtain ⟨u', v', hadj, rfl, rfl⟩ := huv
  rcases hbip hadj with ⟨hu, hv⟩ | ⟨hu, hv⟩ <;> rcases u' with x | y <;> rcases v' with x' | y' <;>
    simp_all

/-- Backward shift-rigidity for right-extremal graphs (by left-right symmetry). -/
theorem isExtremalRight_backward_of_bipartiteShiftStep {k a b : ℕ}
    (hk : 2 ≤ k) (hkb : k ≤ b) (hba : b ≤ a)
    {G G' : SimpleGraph (Fin a ⊕ Fin b)} [DecidableRel G.Adj]
    (hbip : G ≤ completeBipartiteGraph (Fin a) (Fin b))
    (hstep : BipartiteShiftStep G G')
    (hext : IsExtremalRight k G')
    (hq : sharpThreshold k a ≤ G.signlessLapSpectralRadius) :
    IsExtremalRight k G := by
  classical
  rw [isExtremalRight_iff_map_sumComm] at hext ⊢
  have hspec := ((mapEquivIso G (Equiv.sumComm (Fin a) (Fin b))).signlessLapSpectralRadius_eq).symm
  exact isExtremalLeft_backward_of_bipartiteShiftStep hk hkb hba
    (map_sumComm_le_completeBipartiteGraph hbip)
    (bipartiteShiftStep_map_sumComm hstep) hext (by linarith)

private theorem isExtremalLeft_backward_of_reflTransGen {k a b : ℕ}
    (hk : 2 ≤ k) (hka : k ≤ a) (hab : a ≤ b) {G S : SimpleGraph (Fin a ⊕ Fin b)}
    (hsteps : Relation.ReflTransGen BipartiteShiftStep G S) :
    ∀ [DecidableRel G.Adj], G ≤ completeBipartiteGraph (Fin a) (Fin b) →
      sharpThreshold k b ≤ G.signlessLapSpectralRadius →
      IsExtremalLeft k S → IsExtremalLeft k G := by
  classical
  induction hsteps using Relation.ReflTransGen.head_induction_on with
  | refl => exact fun _ _ hS ↦ hS
  | @head H H' hstep _ ih =>
    exact fun hbip hq hS ↦ isExtremalLeft_backward_of_bipartiteShiftStep hk hka hab hbip hstep
      (ih (bipartiteShiftStep_le_completeBipartiteGraph hbip hstep)
        (hq.trans (bipartiteShiftStep_signlessLapSpectralRadius_le hstep)) hS) hq

private theorem isExtremalRight_backward_of_reflTransGen {k a b : ℕ}
    (hk : 2 ≤ k) (hkb : k ≤ b) (hba : b ≤ a) {G S : SimpleGraph (Fin a ⊕ Fin b)}
    (hsteps : Relation.ReflTransGen BipartiteShiftStep G S) :
    ∀ [DecidableRel G.Adj], G ≤ completeBipartiteGraph (Fin a) (Fin b) →
      sharpThreshold k a ≤ G.signlessLapSpectralRadius →
      IsExtremalRight k S → IsExtremalRight k G := by
  classical
  induction hsteps using Relation.ReflTransGen.head_induction_on with
  | refl => exact fun _ _ hS ↦ hS
  | @head H H' hstep _ ih =>
    exact fun hbip hq hS ↦ isExtremalRight_backward_of_bipartiteShiftStep hk hkb hba hbip hstep
      (ih (bipartiteShiftStep_le_completeBipartiteGraph hbip hstep)
        (hq.trans (bipartiteShiftStep_signlessLapSpectralRadius_le hstep)) hS) hq

/-- If every graph in `G : Fin k → SimpleGraph (Fin a ⊕ Fin b)` is left-extremal and `G` admits
no rainbow matching of size `k`, then all `G i` are identical and isomorphic to
`extremalBipartiteGraph k a b`. -/
theorem eq_of_isExtremalLeft_no_rainbowMatching {k a b : ℕ}
    (hk : 2 ≤ k) (hka : k ≤ a) (hkb : k ≤ b)
    (G : Fin k → SimpleGraph (Fin a ⊕ Fin b))
    (hext : ∀ i, IsExtremalLeft k (G i))
    (hno : ¬ HasRainbowMatching G k) :
    (∀ i j, G i = G j) ∧ Nonempty (G ⟨0, by omega⟩ ≃g extremalBipartiteGraph k a b) := by
  classical
  choose A hAcard hAadj using fun i ↦ (isExtremalLeft_def k (G i)).mp (hext i)
  have hA_eq : ∀ i j : Fin k, A i = A j := by
    intro i₀ i₁
    by_contra hne
    have hnot_sub : ¬ A i₀ ⊆ A i₁ := fun hsub ↦
      hne (Finset.eq_of_subset_of_card_le hsub (by rw [hAcard i₀, hAcard i₁]))
    obtain ⟨x₀, hx₀0, hx₀1⟩ := Finset.not_subset.mp hnot_sub
    have hi01 : i₀ ≠ i₁ := fun hEq ↦ hne (congrArg A hEq)
    let z₀ : Fin k := ⟨0, by omega⟩
    let z₁ : Fin k := ⟨k - 1, by omega⟩
    have hz : z₀ ≠ z₁ := fun hEq ↦ by have := congrArg Fin.val hEq; dsimp [z₀, z₁] at this; omega
    let π : Fin k ≃ Fin k := swapTwoFin z₀ z₁ i₀ i₁
    have hπ0 : π z₀ = i₀ := swapTwoFin_apply_left hz hi01
    have hπ1 : π z₁ = i₁ := swapTwoFin_apply_right z₀ z₁ i₀ i₁
    have hbuild : ∀ (m : ℕ) (hm : m ≤ k), ∃ g : Fin m → Fin a, Function.Injective g ∧
        (∀ t : Fin m, g t ∈ A (π ⟨t.val, Nat.lt_of_lt_of_le t.isLt hm⟩)) ∧
        (∀ h0 : 0 < m, g ⟨0, h0⟩ = x₀) := by
      intro m
      induction m with
      | zero =>
        exact fun _ ↦ ⟨Fin.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0, fun h0 ↦ absurd h0 (by omega)⟩
      | succ m ih =>
        intro hmk
        rcases eq_or_lt_of_le (Nat.zero_le m) with rfl | hm_pos
        · refine ⟨fun _ ↦ x₀, fun i j _ ↦ Fin.ext (by omega), fun t ↦ ?_, fun _ ↦ rfl⟩
          rw [show (⟨t.val, Nat.lt_of_lt_of_le t.isLt hmk⟩ : Fin k) = z₀ from
            Fin.ext (by dsimp [z₀]; omega), hπ0]
          exact hx₀0
        · obtain ⟨g, hginj, hgmem, hg0⟩ := ih (by omega)
          let used : Finset (Fin a) := Finset.univ.image g
          have hused_card : used.card = m := by
            rw [Finset.card_image_of_injective _ hginj, Finset.card_univ, Fintype.card_fin]
          let idx : Fin k := ⟨m, by omega⟩
          have hex_y : ∃ y ∈ A (π idx), y ∉ used := by
            by_cases hm_last : m = k - 1
            · rw [show idx = z₁ from Fin.ext hm_last, hπ1]
              have hx₀_used : x₀ ∈ used :=
                Finset.mem_image.mpr ⟨⟨0, hm_pos⟩, Finset.mem_univ _, hg0 hm_pos⟩
              have hsub : A i₁ ∩ used ⊆ used.erase x₀ := fun y hy ↦
                Finset.mem_erase.mpr
                  ⟨fun hEq ↦ hx₀1 (hEq ▸ (Finset.mem_inter.mp hy).1), (Finset.mem_inter.mp hy).2⟩
              have hcard_lt : (A i₁ ∩ used).card < (A i₁).card := by
                have h1 := Finset.card_le_card hsub
                rw [Finset.card_erase_of_mem hx₀_used, hused_card] at h1
                rw [hAcard i₁]; omega
              by_contra hnone; push Not at hnone
              rw [Finset.inter_eq_left.mpr fun y hy ↦ hnone y hy] at hcard_lt
              exact lt_irrefl _ hcard_lt
            · exact Finset.exists_mem_notMem_of_card_lt_card
                (by rw [hused_card, hAcard (π idx)]; omega)
          obtain ⟨y, hyA, hy_not⟩ := hex_y
          let g' : Fin (m + 1) → Fin a := fun t ↦ if h : t.val < m then g ⟨t.val, h⟩ else y
          refine ⟨g', ?_, ?_, fun _ ↦ by simp only [g', hm_pos, ↓reduceDIte]; exact hg0 hm_pos⟩
          · intro t₁ t₂ hEq
            dsimp [g'] at hEq
            by_cases h1 : t₁.val < m <;> by_cases h2 : t₂.val < m <;>
              simp only [h1, h2, ↓reduceDIte] at hEq
            · exact Fin.ext (congrArg Fin.val (hginj hEq) : (⟨t₁.val, h1⟩ : Fin m).val = _)
            · exact (hy_not (Finset.mem_image.mpr ⟨⟨t₁.val, h1⟩, Finset.mem_univ _, hEq⟩)).elim
            · exact (hy_not (Finset.mem_image.mpr ⟨⟨t₂.val, h2⟩, Finset.mem_univ _, hEq.symm⟩)).elim
            · exact Fin.ext (by omega)
          · intro t
            dsimp [g']
            by_cases ht : t.val < m <;> simp only [ht, ↓reduceDIte]
            · exact hgmem ⟨t.val, ht⟩
            · rw [show (⟨t.val, Nat.lt_of_lt_of_le t.isLt hmk⟩ : Fin k) = idx from
                Fin.ext (by dsimp [idx]; omega)]
              exact hyA
    obtain ⟨g, hginj, hgmem, _⟩ := hbuild k le_rfl
    let f : Fin k → Fin a := fun i ↦ g (π.symm i)
    have hfinj : Function.Injective f := hginj.comp π.symm.injective
    apply hno
    rw [hasRainbowMatching_fin_iff]
    refine ⟨fun i ↦ s(Sum.inl (f i), Sum.inr ⟨i.val, Nat.lt_of_lt_of_le i.isLt hkb⟩),
      fun i ↦ ?_, fun i j hij v hvi hvj ↦ ?_⟩
    · change (G i).Adj (.inl (f i)) (.inr ⟨i.val, _⟩)
      rw [hAadj i]
      exact ⟨f i, by simpa [f] using hgmem (π.symm i), ⟨i.val, _⟩, Or.inl ⟨rfl, rfl⟩⟩
    · rw [Sym2.mem_iff] at hvi hvj
      rcases hvi with rfl | rfl <;> rcases hvj with h | h
      · exact hij (hfinj (Sum.inl.inj h))
      · exact Sum.inl_ne_inr h
      · exact Sum.inr_ne_inl h
      · exact hij (Fin.ext (by simpa using congrArg Fin.val (Sum.inr.inj h)))
  refine ⟨fun i j ↦ ?_, iso_extremalBipartiteGraph_of_isExtremalLeft (by omega) hka (hext _)⟩
  ext u v; rw [hAadj i, hAadj j, hA_eq i j]

/-- Right-extremal counterpart of `eq_of_isExtremalLeft_no_rainbowMatching`. -/
theorem eq_of_isExtremalRight_no_rainbowMatching {k a b : ℕ}
    (hk : 2 ≤ k) (hka : k ≤ a) (hkb : k ≤ b)
    (G : Fin k → SimpleGraph (Fin a ⊕ Fin b))
    (hext : ∀ i, IsExtremalRight k (G i))
    (hno : ¬ HasRainbowMatching G k) :
    (∀ i j, G i = G j) ∧ Nonempty (G ⟨0, by omega⟩ ≃g extremalBipartiteGraph k b a) := by
  let φ := Equiv.sumComm (Fin a) (Fin b)
  let G' : Fin k → SimpleGraph (Fin b ⊕ Fin a) := fun i ↦ (G i).map φ.toEmbedding
  obtain ⟨hEq', ⟨e'⟩⟩ := eq_of_isExtremalLeft_no_rainbowMatching hk hkb hka G'
    (fun i ↦ (isExtremalRight_iff_map_sumComm (G i)).mp (hext i))
    (fun h ↦ hno ((hasRainbowMatching_congr_equiv φ G k).mp h))
  exact ⟨fun i j ↦ map_equiv_injective φ (hEq' i j),
    ⟨(mapEquivIso (G ⟨0, by omega⟩) φ).trans e'⟩⟩

/-! ### Extremal matching number and existence in `ExtremalBipartiteSet` -/

/-- The matching number of $K_{k-1, b} \cup \overline{K_{a-k+1}}$ equals `k - 1` when
`1 ≤ k` and `k ≤ b`. -/
theorem matchingNumber_extremalBipartiteGraph {k a b : ℕ}
    (hk : 1 ≤ k) (hkb : k ≤ b) :
    matchingNumber (extremalBipartiteGraph k a b) = k - 1 := by
  classical
  apply le_antisymm
  · obtain ⟨e, he, hdisj⟩ :=
      le_matchingNumber_iff.mp (le_refl (matchingNumber (extremalBipartiteGraph k a b)))
    have hex : ∀ i : Fin (matchingNumber (extremalBipartiteGraph k a b)),
        ∃ x : Fin (k - 1), Sum.inl (Sum.inl x) ∈ e i := by
      intro i
      have hi := he i
      induction h : e i using Sym2.ind with
      | _ u v =>
        rw [h] at hi
        change (extremalBipartiteGraph k a b).Adj u v at hi
        rw [extremalBipartiteGraph_def] at hi
        rcases u with (x | y) | z <;> rcases v with (x' | y') | z'
        · simp at hi
        · exact ⟨x, by simp⟩
        · simp at hi
        · exact ⟨x', by simp⟩
        · simp at hi
        · simp at hi
        · simp at hi
        · simp at hi
        · simp at hi
    choose f hf using hex
    have hfinj : Function.Injective f := by
      intro i j hij
      by_contra hne
      exact hdisj hne (Sum.inl (Sum.inl (f i))) (hf i) (hij ▸ hf j)
    simpa using Fintype.card_le_of_injective f hfinj
  · rw [le_matchingNumber_iff]
    refine ⟨fun j ↦ s(Sum.inl (Sum.inl j), Sum.inl (Sum.inr ⟨j.val, by omega⟩)),
      fun j ↦ ?_, fun i j hij v hvi hvj ↦ ?_⟩
    · change (extremalBipartiteGraph k a b).Adj (.inl (.inl j)) (.inl (.inr ⟨j.val, _⟩))
      rw [extremalBipartiteGraph_def, SimpleGraph.sum_adj_inl, completeBipartiteGraph_adj]
      exact Or.inl ⟨rfl, rfl⟩
    · rw [Sym2.mem_iff] at hvi hvj
      rcases hvi with rfl | rfl <;> rcases hvj with h | h
      · exact hij (Sum.inl.inj (Sum.inl.inj h))
      · exact Sum.inl_ne_inr (Sum.inl.inj h)
      · exact Sum.inr_ne_inl (Sum.inl.inj h)
      · exact hij (Fin.ext (congrArg (fun x : Fin b ↦ x.val) (Sum.inr.inj (Sum.inl.inj h))))

/-! ### Headline Theorems on Arbitrary Finite Bipartite Graphs -/

private theorem theorem_2_1_fin {k a b : ℕ}
    (hk : 2 ≤ k) (hka : k ≤ a) (hab : a ≤ b)
    (G : Fin k → SimpleGraph (Fin a ⊕ Fin b)) [∀ i, DecidableRel (G i).Adj]
    (hbip : ∀ i, G i ≤ completeBipartiteGraph (Fin a) (Fin b))
    (hq : ∀ i, sharpThreshold k b ≤ (G i).signlessLapSpectralRadius) :
    HasRainbowMatching G k ∨
      ((∀ i j, G i = G j) ∧ Nonempty (G ⟨0, by omega⟩ ≃g extremalBipartiteGraph k a b)) := by
  classical
  obtain ⟨S, hshift, hsteps, hspec, hrm⟩ := exists_bipartiteShifted_family G hbip
  have hqS : ∀ i, sharpThreshold k b ≤ (S i).signlessLapSpectralRadius := fun i ↦
    (hq i).trans (hspec i)
  have hkb : k ≤ b := le_trans hka hab
  have hmid := claim1_middle_edges_mem hk hka hab S hshift hqS
  by_cases hno0 : ∀ i, matchingEdge hka hkb ⟨0, by omega⟩ ∉ (S i).edgeSet
  · obtain ⟨hab_eq, hS_eq⟩ := case2_1_eq_graphH1 hk hka hab S hshift hqS hno0
    subst hab_eq
    have hextG : ∀ i, IsExtremalRight k (G i) := fun i ↦
      isExtremalRight_backward_of_reflTransGen hk hka le_rfl (hsteps i) (hbip i) (hq i)
        (hS_eq i ▸ isExtremalRight_graphH1 (by omega) hka)
    by_cases hrmG : HasRainbowMatching G k
    · exact Or.inl hrmG
    · exact Or.inr (eq_of_isExtremalRight_no_rainbowMatching hk hka hka G hextG hrmG)
  · by_cases hnok : ∀ i, matchingEdge hka hkb ⟨k - 1, by omega⟩ ∉ (S i).edgeSet
    · have hS_eq := case2_2_eq_graphHk hk hka hab S hshift hqS hnok
      have hextG : ∀ i, IsExtremalLeft k (G i) := fun i ↦
        isExtremalLeft_backward_of_reflTransGen hk hka hab (hsteps i) (hbip i) (hq i)
          (hS_eq i ▸ isExtremalLeft_graphHk (by omega) hka)
      by_cases hrmG : HasRainbowMatching G k
      · exact Or.inl hrmG
      · exact Or.inr (eq_of_isExtremalLeft_no_rainbowMatching hk hka hkb G hextG hrmG)
    · push Not at hno0 hnok
      obtain ⟨w₀, hw₀⟩ := hno0
      obtain ⟨w₁, hw₁⟩ := hnok
      by_cases hdiff : ∃ w w' : Fin k, w ≠ w' ∧
          matchingEdge hka hkb ⟨0, by omega⟩ ∈ (S w).edgeSet ∧
          matchingEdge hka hkb ⟨k - 1, by omega⟩ ∈ (S w').edgeSet
      · exact Or.inl (hrm k (case1_1_rainbowMatching hk hka hkb S hmid hdiff))
      · exfalso
        have hw01 : w₀ = w₁ := by
          by_contra hne
          exact hdiff ⟨w₀, w₁, hne, hw₀, hw₁⟩
        subst hw01
        exact case1_2_contradiction hk hka hab S hshift hqS
          ⟨w₀, fun i hi ↦ ⟨fun hi0 ↦ hdiff ⟨i, w₀, hi, hi0, hw₁⟩,
            fun hik ↦ hdiff ⟨w₀, i, hi.symm, hw₀, hik⟩⟩⟩

private noncomputable def bipartitionEquiv {V : Type*} [Fintype V] [DecidableEq V] {a b : ℕ}
    (X Y : Finset V) (hXY : Disjoint X Y) (hcover : X ∪ Y = Finset.univ)
    (hX : X.card = a) (hY : Y.card = b) :
    V ≃ Fin a ⊕ Fin b := by
  have hmem_compl : ∀ v : V, v ∉ X ↔ v ∈ Y := fun v ↦
    ⟨fun hvX ↦ (Finset.mem_union.mp (hcover.symm ▸ Finset.mem_univ v)).resolve_left hvX,
     fun hvY hvX ↦ Finset.disjoint_left.mp hXY hvX hvY⟩
  let eX : {v : V // v ∈ X} ≃ Fin a := Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hX])
  let eY : {v : V // v ∈ Y} ≃ Fin b := Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hY])
  exact (Equiv.sumCompl (fun v : V ↦ v ∈ X)).symm.trans
    (eX.sumCongr ((Equiv.subtypeEquivRight hmem_compl).trans eY))

private theorem bipartitionEquiv_inl_of_mem {V : Type*} [Fintype V] [DecidableEq V] {a b : ℕ}
    (X Y : Finset V) (hXY : Disjoint X Y) (hcover : X ∪ Y = Finset.univ)
    (hX : X.card = a) (hY : Y.card = b) {v : V} (hv : v ∈ X) :
    ∃ u : Fin a, bipartitionEquiv X Y hXY hcover hX hY v = .inl u := by
  simp [bipartitionEquiv, Equiv.sumCompl_symm_apply_of_pos hv]

private theorem bipartitionEquiv_inr_of_mem {V : Type*} [Fintype V] [DecidableEq V] {a b : ℕ}
    (X Y : Finset V) (hXY : Disjoint X Y) (hcover : X ∪ Y = Finset.univ)
    (hX : X.card = a) (hY : Y.card = b) {v : V} (hv : v ∈ Y) :
    ∃ w : Fin b, bipartitionEquiv X Y hXY hcover hX hY v = .inr w := by
  have hvX : v ∉ X := fun h ↦ Finset.disjoint_left.mp hXY h hv
  simp [bipartitionEquiv, Equiv.sumCompl_symm_apply_of_neg hvX]

private theorem bipartitionEquiv_map_le_completeBipartiteGraph {V : Type*} [Fintype V]
    [DecidableEq V] {a b : ℕ}
    (X Y : Finset V) (hXY : Disjoint X Y) (hcover : X ∪ Y = Finset.univ)
    (hX : X.card = a) (hY : Y.card = b)
    {G : SimpleGraph V} (hbip : G.IsBipartiteWith (X : Set V) (Y : Set V)) :
    G.map (bipartitionEquiv X Y hXY hcover hX hY).toEmbedding ≤
      completeBipartiteGraph (Fin a) (Fin b) := by
  intro p q hpq
  rw [SimpleGraph.map_adj] at hpq
  obtain ⟨u, v, hadj, rfl, rfl⟩ := hpq
  rcases hbip.mem_of_adj hadj with ⟨huX, hvY⟩ | ⟨huY, hvX⟩
  · obtain ⟨u', hu'⟩ := bipartitionEquiv_inl_of_mem X Y hXY hcover hX hY huX
    obtain ⟨v', hv'⟩ := bipartitionEquiv_inr_of_mem X Y hXY hcover hX hY hvY
    simp only [Equiv.toEmbedding_apply, hu', hv']
    exact Or.inl ⟨rfl, rfl⟩
  · obtain ⟨u', hu'⟩ := bipartitionEquiv_inr_of_mem X Y hXY hcover hX hY huY
    obtain ⟨v', hv'⟩ := bipartitionEquiv_inl_of_mem X Y hXY hcover hX hY hvX
    simp only [Equiv.toEmbedding_apply, hu', hv']
    exact Or.inr ⟨rfl, rfl⟩

/-- For any bipartition `(X, Y)` of `V` with `|X| = a`, `|Y| = b` and any `1 ≤ k ≤ a`, there
exists a graph `H ∈ ExtremalBipartiteSet X Y k a b` isomorphic to
`K_{k-1, b} ∪ K̄_{a-k+1}`. -/
theorem exists_mem_extremalBipartiteSet {V : Type*} [Fintype V] [DecidableEq V] {k a b : ℕ}
    (hk : 1 ≤ k) (hka : k ≤ a)
    (X Y : Finset V) (hXY : Disjoint X Y) (hcover : X ∪ Y = Finset.univ)
    (hX : X.card = a) (hY : Y.card = b) :
    ∃ H : SimpleGraph V, H ∈ ExtremalBipartiteSet X Y k a b := by
  let φ := bipartitionEquiv X Y hXY hcover hX hY
  let H : SimpleGraph V := (graphHr k a b k).map φ.symm.toEmbedding
  have h_inl : ∀ i : Fin a, φ.symm (.inl i) ∈ X := fun i ↦ by
    have hmem : φ.symm (.inl i) ∈ X ∪ Y := by rw [hcover]; exact Finset.mem_univ _
    rcases Finset.mem_union.mp hmem with hXmem | hYmem
    · exact hXmem
    · obtain ⟨j, hj⟩ := bipartitionEquiv_inr_of_mem X Y hXY hcover hX hY hYmem
      change φ (φ.symm (.inl i)) = .inr j at hj
      rw [φ.apply_symm_apply] at hj
      exact absurd hj Sum.inl_ne_inr
  have h_inr : ∀ j : Fin b, φ.symm (.inr j) ∈ Y := fun j ↦ by
    have hmem : φ.symm (.inr j) ∈ X ∪ Y := by rw [hcover]; exact Finset.mem_univ _
    rcases Finset.mem_union.mp hmem with hXmem | hYmem
    · obtain ⟨i, hi⟩ := bipartitionEquiv_inl_of_mem X Y hXY hcover hX hY hXmem
      change φ (φ.symm (.inr j)) = .inl i at hi
      rw [φ.apply_symm_apply] at hi
      exact absurd hi Sum.inr_ne_inl
    · exact hYmem
  refine ⟨H, ?_, ⟨(mapEquivIso (graphHr k a b k) φ.symm).symm.trans (graphHkIsoExtremal hk hka)⟩⟩
  refine ⟨Finset.disjoint_coe.mpr hXY, fun u v huv ↦ ?_⟩
  rw [SimpleGraph.map_adj] at huv
  obtain ⟨x, y, hxy, rfl, rfl⟩ := huv
  rcases x with i | j <;> rcases y with i' | j'
  · exact (graphHr_adj_inl_inl k a b k i i' hxy).elim
  · exact Or.inl ⟨h_inl i, h_inr j'⟩
  · exact Or.inr ⟨h_inr j, h_inl i'⟩
  · exact (graphHr_adj_inr_inr k a b k j j' hxy).elim

/-- Theorem 2.1 (`Thm1b`, `Main.tex:111-114`): for `2 ≤ k ≤ |X| ≤ |Y|`, a family of `k`
bipartite graphs on `(X, Y)` with `q(G_i) ≥ |Y| + k - 1` either admits a rainbow matching of
size `k` or consists of `k` identical copies of `K_{k-1, b} ∪ K̄_{a-k+1}`. -/
theorem theorem_2_1 {V : Type*} [Fintype V] [DecidableEq V] {k a b : ℕ}
    (hk : 2 ≤ k) (hka : k ≤ a) (hab : a ≤ b)
    (X Y : Finset V) (hXY : Disjoint X Y) (hcover : X ∪ Y = Finset.univ)
    (hX : X.card = a) (hY : Y.card = b)
    (G : Fin k → SimpleGraph V) [∀ i, DecidableRel (G i).Adj]
    (hbip : ∀ i, (G i).IsBipartiteWith (X : Set V) (Y : Set V))
    (hq : ∀ i, sharpThreshold k b ≤ (G i).signlessLapSpectralRadius) :
    HasRainbowMatching G k ∨
      ((∀ i j, G i = G j) ∧ Nonempty (G ⟨0, by omega⟩ ≃g extremalBipartiteGraph k a b)) := by
  classical
  let φ := bipartitionEquiv X Y hXY hcover hX hY
  let G' : Fin k → SimpleGraph (Fin a ⊕ Fin b) := fun i ↦ (G i).map φ.toEmbedding
  have hbip' : ∀ i, G' i ≤ completeBipartiteGraph (Fin a) (Fin b) := fun i ↦
    bipartitionEquiv_map_le_completeBipartiteGraph X Y hXY hcover hX hY (hbip i)
  have hq' : ∀ i, sharpThreshold k b ≤ (G' i).signlessLapSpectralRadius := fun i ↦ by
    rw [← (mapEquivIso (G i) φ).signlessLapSpectralRadius_eq]
    exact hq i
  rcases theorem_2_1_fin hk hka hab G' hbip' hq' with hrm | ⟨hEq, ⟨e⟩⟩
  · exact Or.inl ((hasRainbowMatching_congr_equiv φ G k).mp hrm)
  · exact Or.inr ⟨fun i j ↦ map_equiv_injective φ (hEq i j),
      ⟨(mapEquivIso (G ⟨0, by omega⟩) φ).trans e⟩⟩

/-- Remark 2.1 (`Main.tex:116-118`): for `2 ≤ k ≤ a ≤ b` and any bipartition `(X, Y)` of `V`
with `|X| = a` and `|Y| = b`, `ExtremalBipartiteSet X Y k a b` is nonempty, and for every
`H ∈ ExtremalBipartiteSet X Y k a b`, the constant collection `G := fun _ ↦ H` has
`q(G_i) = b + k - 1`, admits no rainbow matching of size `k`, and satisfies `ν(H) = k - 1`. -/
theorem remark_2_1 {V : Type*} [Fintype V] [DecidableEq V] {k a b : ℕ}
    (hk : 2 ≤ k) (hka : k ≤ a) (hab : a ≤ b)
    (X Y : Finset V) (hXY : Disjoint X Y) (hcover : X ∪ Y = Finset.univ)
    (hX : X.card = a) (hY : Y.card = b) :
    (∃ H : SimpleGraph V, H ∈ ExtremalBipartiteSet X Y k a b) ∧
      ∀ H ∈ ExtremalBipartiteSet X Y k a b,
        let G : Fin k → SimpleGraph V := fun _ ↦ H
        (∀ i, ∀ [DecidableRel (G i).Adj],
          (G i).signlessLapSpectralRadius = sharpThreshold k b) ∧
        ¬ HasRainbowMatching G k ∧
        matchingNumber H = k - 1 := by
  refine ⟨exists_mem_extremalBipartiteSet (by omega) hka X Y hXY hcover hX hY, ?_⟩
  rintro H ⟨_, ⟨e⟩⟩
  intro G
  have hnu : matchingNumber H = k - 1 :=
    (Iso.matchingNumber_eq e).trans
      (matchingNumber_extremalBipartiteGraph (by omega) (le_trans hka hab))
  refine ⟨fun i _ ↦ ?_, fun hrm ↦ ?_, hnu⟩
  · dsimp only [G]
    rw [e.signlessLapSpectralRadius_eq,
      signlessLapSpectralRadius_extremalBipartiteGraph hk (by omega)]
  · have hm : HasMatching H k := hrm.hasMatching_of_forall_le (fun _ ↦ le_rfl)
    have hle : k ≤ matchingNumber H := le_matchingNumber_iff.mpr hm
    omega

/-- Corollary 2.1 (`cor1b`, `Main.tex:155-158`): if `1 ≤ n` and every `G_i` on a balanced
bipartition `(X, Y)` of size `(n, n)` satisfies `q(G_i) ≥ 2n - 1`, then `G` admits a rainbow
perfect matching unless all `G_i` are identical copies of `K_{n-1, n} ∪ K̄_1`. -/
theorem corollary_2_1 {V : Type*} [Fintype V] [DecidableEq V] {n : ℕ} (hn : 1 ≤ n)
    (X Y : Finset V) (hXY : Disjoint X Y) (hcover : X ∪ Y = Finset.univ)
    (hX : X.card = n) (hY : Y.card = n)
    (G : Fin n → SimpleGraph V) [∀ i, DecidableRel (G i).Adj]
    (hbip : ∀ i, (G i).IsBipartiteWith (X : Set V) (Y : Set V))
    (hq : ∀ i, (2 * (n : ℝ) - 1) ≤ (G i).signlessLapSpectralRadius) :
    HasRainbowPerfectMatching G ∨
      ((∀ i j, G i = G j) ∧ Nonempty (G ⟨0, by omega⟩ ≃g extremalBipartiteGraph n n n)) := by
  classical
  have hcardV : Fintype.card V = 2 * n := by
    rw [← Finset.card_univ, ← hcover, Finset.card_union_of_disjoint hXY, hX, hY]
    omega
  by_cases hn1 : n = 1
  · subst hn1
    obtain ⟨x, hx⟩ := Finset.card_eq_one.mp hX
    obtain ⟨y, hy⟩ := Finset.card_eq_one.mp hY
    by_cases hadj : (G 0).Adj x y
    · left
      rw [hasRainbowPerfectMatching_def]
      refine ⟨1, Function.Embedding.refl _, fun _ ↦ s(x, y), fun j ↦ by fin_cases j; exact hadj,
        fun i j hij ↦ (hij (Subsingleton.elim i j)).elim, fun v ↦ ?_⟩
      have hv : v ∈ X ∪ Y := by rw [hcover]; exact Finset.mem_univ v
      rw [hx, hy, Finset.mem_union, Finset.mem_singleton, Finset.mem_singleton] at hv
      exact ⟨0, Sym2.mem_iff.mpr hv⟩
    · exfalso
      have hbot : G 0 = ⊥ := by
        ext u v
        simp only [SimpleGraph.bot_adj, iff_false]
        intro huv
        rcases (hbip 0).mem_of_adj huv with ⟨huX, hvY⟩ | ⟨huY, hvX⟩ <;>
          simp only [Finset.mem_coe, hx, hy, Finset.mem_singleton] at *
        · exact hadj (huX ▸ hvY ▸ huv)
        · exact hadj (hvX ▸ huY ▸ huv.symm)
      have hq0 : (G 0).signlessLapSpectralRadius = 0 := by
        rw [signlessLapSpectralRadius_congr_eq hbot, signlessLapSpectralRadius_bot]
      have h1 := hq 0; norm_num at h1; linarith
  · have hq_sharp : ∀ i, sharpThreshold n n ≤ (G i).signlessLapSpectralRadius := fun i ↦ by
      rw [sharpThreshold_def]; linarith [hq i]
    rcases theorem_2_1 (by omega) le_rfl le_rfl X Y hXY hcover hX hY G hbip hq_sharp with
      hrm | hext
    · exact Or.inl ((hasRainbowPerfectMatching_iff_hasRainbowMatching hcardV G).mpr hrm)
    · exact Or.inr hext

/-! ### Non-vacuity and extremal tightness witnesses -/

private theorem isBipartiteWith_sum_parts {a b : ℕ} {G : SimpleGraph (Fin a ⊕ Fin b)}
    (hG : G ≤ completeBipartiteGraph (Fin a) (Fin b)) :
    let X : Finset (Fin a ⊕ Fin b) := Finset.univ.map ⟨Sum.inl, Sum.inl_injective⟩
    let Y : Finset (Fin a ⊕ Fin b) := Finset.univ.map ⟨Sum.inr, Sum.inr_injective⟩
    Disjoint X Y ∧ X ∪ Y = Finset.univ ∧ X.card = a ∧ Y.card = b ∧
      G.IsBipartiteWith (X : Set (Fin a ⊕ Fin b)) (Y : Set (Fin a ⊕ Fin b)) := by
  intro X Y
  have hXY : Disjoint X Y := by
    rw [Finset.disjoint_left]
    intro z hzX hzY
    simp only [X, Y, Finset.mem_map, Finset.mem_univ, Function.Embedding.coeFn_mk,
      true_and] at hzX hzY
    obtain ⟨u, rfl⟩ := hzX
    obtain ⟨v, hv⟩ := hzY
    exact Sum.inr_ne_inl hv
  have hcov : X ∪ Y = Finset.univ := by
    ext z; rcases z with u | v <;> simp [X, Y]
  refine ⟨hXY, hcov, by simp [X], by simp [Y], ⟨Finset.disjoint_coe.mpr hXY, fun u v hadj ↦ ?_⟩⟩
  rcases hG hadj with ⟨hu, hv⟩ | ⟨hu, hv⟩ <;> rcases u with x | y <;> rcases v with x' | y'
  all_goals simp_all [X, Y]

/-- Non-vacuity witness for `theorem_2_1`: at `k = 2, a = 2, b = 3`, two copies of `K_{2, 3}`
satisfy all hypotheses of `theorem_2_1` (`q(K_{2, 3}) = 5 ≥ 4 = sharpThreshold 2 3`) and admit a
rainbow matching of size `2`. -/
theorem theorem_2_1_nonvacuous :
    ∃ (X Y : Finset (Fin 2 ⊕ Fin 3))
      (G : Fin 2 → SimpleGraph (Fin 2 ⊕ Fin 3)),
      Disjoint X Y ∧ X ∪ Y = Finset.univ ∧ X.card = 2 ∧ Y.card = 3 ∧
      (∀ i, (G i).IsBipartiteWith (X : Set (Fin 2 ⊕ Fin 3)) (Y : Set (Fin 2 ⊕ Fin 3))) ∧
      (∀ i, ∀ [DecidableRel (G i).Adj],
        sharpThreshold 2 3 ≤ (G i).signlessLapSpectralRadius) ∧
      HasRainbowMatching G 2 := by
  obtain ⟨hXY, hcov, hXc, hYc, hbip⟩ := isBipartiteWith_sum_parts
    (le_rfl : completeBipartiteGraph (Fin 2) (Fin 3) ≤ completeBipartiteGraph (Fin 2) (Fin 3))
  refine ⟨_, _, fun _ ↦ completeBipartiteGraph (Fin 2) (Fin 3), hXY, hcov, hXc, hYc,
    fun _ ↦ hbip, fun _ _ ↦ ?_, ?_⟩
  · rw [signlessLapSpectralRadius_completeBipartiteGraph (by omega) (by omega), sharpThreshold_def]
    norm_num
  · rw [hasRainbowMatching_fin_iff]
    refine ⟨fun j ↦ s(Sum.inl j, Sum.inr ⟨j.val, by omega⟩), fun j ↦ ?_,
      fun i j hij v hvi hvj ↦ ?_⟩
    · change (completeBipartiteGraph (Fin 2) (Fin 3)).Adj (.inl j) (.inr ⟨j.val, _⟩)
      rw [completeBipartiteGraph_adj]
      exact Or.inl ⟨rfl, rfl⟩
    · rw [Sym2.mem_iff] at hvi hvj
      rcases hvi with rfl | rfl <;> rcases hvj with h | h
      · exact hij (Sum.inl.inj h)
      · exact Sum.inl_ne_inr h
      · exact Sum.inr_ne_inl h
      · exact hij (Fin.ext (by simpa using congrArg (fun x ↦ x.val) (Sum.inr.inj h)))

/-- Extremal tightness witness for `theorem_2_1`: at `k = 2, a = 3, b = 4`, two copies of
`H_2 = K_{1, 4} ∪ K̄_2` achieve `q = 5 = sharpThreshold 2 4`, have no rainbow matching of size `2`,
and realize the extremal equality branch. -/
theorem theorem_2_1_extremal_witness :
    ∃ (X Y : Finset (Fin 3 ⊕ Fin 4))
      (G : Fin 2 → SimpleGraph (Fin 3 ⊕ Fin 4)),
      Disjoint X Y ∧ X ∪ Y = Finset.univ ∧ X.card = 3 ∧ Y.card = 4 ∧
      (∀ i, (G i).IsBipartiteWith (X : Set (Fin 3 ⊕ Fin 4)) (Y : Set (Fin 3 ⊕ Fin 4))) ∧
      (∀ i, ∀ [DecidableRel (G i).Adj],
        sharpThreshold 2 4 ≤ (G i).signlessLapSpectralRadius) ∧
      ¬ HasRainbowMatching G 2 ∧
      (∀ i j, G i = G j) ∧
      Nonempty (G ⟨0, by omega⟩ ≃g extremalBipartiteGraph 2 3 4) := by
  obtain ⟨hXY, hcov, hXc, hYc, hbip⟩ :=
    isBipartiteWith_sum_parts (graphHr_le_completeBipartiteGraph 2 3 4 2)
  refine ⟨_, _, fun _ ↦ graphHr 2 3 4 2, hXY, hcov, hXc, hYc, fun _ ↦ hbip, fun _ d ↦ ?_, ?_,
    fun _ _ ↦ rfl, ⟨graphHkIsoExtremal (by omega) (by omega)⟩⟩
  · dsimp only at d ⊢
    have hspec := signlessLapSpectralRadius_graphHk (k := 2) (a := 3) (b := 4)
      (by omega) (by omega) (by omega)
    have hcongr := SimpleGraph.signlessLapSpectralRadius_congr (G := graphHr 2 3 4 2)
      d (decidableRel_graphHr 2 3 4 2)
    linarith
  · rw [hasRainbowMatching_fin_iff]
    rintro ⟨e, he, hdisj⟩
    have hmem0 : ∀ j : Fin 2, Sum.inl (0 : Fin 3) ∈ e j := fun j ↦ by
      have hj := he j
      induction hj_e : e j using Sym2.ind with
      | _ u v =>
        rw [hj_e] at hj
        change (graphHr 2 3 4 2).Adj u v at hj
        rcases u with x | y <;> rcases v with x' | y'
        · exact (graphHr_adj_inl_inl 2 3 4 2 x x' hj).elim
        · have hx : x.val < 1 := by simpa using (graphHr_adj_inl_inr 2 3 4 2 x y').mp hj
          exact Sym2.mem_iff.mpr (Or.inl (by rw [show x = 0 from Fin.ext (by omega)]))
        · have hx' : x'.val < 1 := by simpa using (graphHr_adj_inr_inl 2 3 4 2 y x').mp hj
          exact Sym2.mem_iff.mpr (Or.inr (by rw [show x' = 0 from Fin.ext (by omega)]))
        · exact (graphHr_adj_inr_inr 2 3 4 2 y y' hj).elim
    exact hdisj (by decide : (0 : Fin 2) ≠ 1) (Sum.inl 0) (hmem0 0) (hmem0 1)

/-- Non-vacuity witness for `corollary_2_1` at `n = 1`: `K_{1, 1}` satisfies all hypotheses with
`q(K_{1, 1}) = 2 ≥ 1` and admits a rainbow perfect matching. -/
theorem corollary_2_1_nonvacuous_one :
    ∃ (X Y : Finset (Fin 1 ⊕ Fin 1))
      (G : Fin 1 → SimpleGraph (Fin 1 ⊕ Fin 1)),
      Disjoint X Y ∧ X ∪ Y = Finset.univ ∧ X.card = 1 ∧ Y.card = 1 ∧
      (∀ i, (G i).IsBipartiteWith (X : Set (Fin 1 ⊕ Fin 1)) (Y : Set (Fin 1 ⊕ Fin 1))) ∧
      (∀ i, ∀ [DecidableRel (G i).Adj],
        (2 * (1 : ℝ) - 1) ≤ (G i).signlessLapSpectralRadius) ∧
      HasRainbowPerfectMatching G := by
  obtain ⟨hXY, hcov, hXc, hYc, hbip⟩ := isBipartiteWith_sum_parts
    (le_rfl : completeBipartiteGraph (Fin 1) (Fin 1) ≤ completeBipartiteGraph (Fin 1) (Fin 1))
  refine ⟨_, _, fun _ ↦ completeBipartiteGraph (Fin 1) (Fin 1), hXY, hcov, hXc, hYc,
    fun _ ↦ hbip, fun _ _ ↦ ?_, ?_⟩
  · rw [signlessLapSpectralRadius_completeBipartiteGraph (by omega) (by omega)]
    norm_num
  · rw [hasRainbowPerfectMatching_def]
    refine ⟨1, Function.Embedding.refl _, fun _ ↦ s(Sum.inl 0, Sum.inr 0), fun _ ↦ ?_,
      fun i j hij ↦ (hij (Subsingleton.elim i j)).elim, fun v ↦ ⟨0, ?_⟩⟩
    · change (completeBipartiteGraph (Fin 1) (Fin 1)).Adj (.inl 0) (.inr 0)
      rw [completeBipartiteGraph_adj]
      exact Or.inl ⟨rfl, rfl⟩
    · rcases v with x | y
      · simp [Fin.eq_zero x]
      · simp [Fin.eq_zero y]

/-- Non-vacuity witness for `corollary_2_1` at `n = 2`: two copies of `K_{2, 2}` satisfy all
hypotheses with `q(K_{2, 2}) = 4 ≥ 3` and admit a rainbow perfect matching. -/
theorem corollary_2_1_nonvacuous_two :
    ∃ (X Y : Finset (Fin 2 ⊕ Fin 2))
      (G : Fin 2 → SimpleGraph (Fin 2 ⊕ Fin 2)),
      Disjoint X Y ∧ X ∪ Y = Finset.univ ∧ X.card = 2 ∧ Y.card = 2 ∧
      (∀ i, (G i).IsBipartiteWith (X : Set (Fin 2 ⊕ Fin 2)) (Y : Set (Fin 2 ⊕ Fin 2))) ∧
      (∀ i, ∀ [DecidableRel (G i).Adj],
        (2 * (2 : ℝ) - 1) ≤ (G i).signlessLapSpectralRadius) ∧
      HasRainbowPerfectMatching G := by
  obtain ⟨hXY, hcov, hXc, hYc, hbip⟩ := isBipartiteWith_sum_parts
    (le_rfl : completeBipartiteGraph (Fin 2) (Fin 2) ≤ completeBipartiteGraph (Fin 2) (Fin 2))
  refine ⟨_, _, fun _ ↦ completeBipartiteGraph (Fin 2) (Fin 2), hXY, hcov, hXc, hYc,
    fun _ ↦ hbip, fun _ _ ↦ ?_, ?_⟩
  · rw [signlessLapSpectralRadius_completeBipartiteGraph (by omega) (by omega)]
    norm_num
  · rw [hasRainbowPerfectMatching_def]
    refine ⟨2, Function.Embedding.refl _, fun j ↦ s(Sum.inl j, Sum.inr j), fun j ↦ ?_,
      fun i j hij v hvi hvj ↦ ?_, fun v ↦ ?_⟩
    · change (completeBipartiteGraph (Fin 2) (Fin 2)).Adj (.inl j) (.inr j)
      rw [completeBipartiteGraph_adj]
      exact Or.inl ⟨rfl, rfl⟩
    · rw [Sym2.mem_iff] at hvi hvj
      rcases hvi with rfl | rfl <;> rcases hvj with h | h
      · exact hij (Sum.inl.inj h)
      · exact Sum.inl_ne_inr h
      · exact Sum.inr_ne_inl h
      · exact hij (Sum.inr.inj h)
    · rcases v with x | y
      · exact ⟨x, by simp⟩
      · exact ⟨y, by simp⟩

end

end Papers.arxiv_2608_26712
