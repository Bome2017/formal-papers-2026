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

public import PaperLib.Combinatorics.SpectralGraph.SignlessLaplacianPerron
public import Papers.arxiv_2608_26712.Defs
public import Papers.arxiv_2608_26712.CharPolyHr
public import Papers.arxiv_2608_26712.CharPolyMatrixHr
public import Papers.arxiv_2608_26712.GraphHrDegrees
public import Papers.arxiv_2608_26712.GraphHrPartition
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Spectral Calculations for arXiv:2608.26712

This module proves the signless Laplacian spectral radius formulas and bounds used in the
formalization of Guo, Pan, Li, and Chen, *Signless Laplacian spectral conditions for rainbow
matchings in a collection of bipartite graphs* (`arXiv:2608.26712`, v2; Section 3 Lemma 3.8
(`lemma7b`) and Section 4 spectral calculations, `Main.tex:262-322`), using standard Lean axioms:

- Exact signless Laplacian spectral radius of $K_{a, b}$, disjoint unions $G \cup \overline{K_W}$,
  the extremal bipartite graph $K_{k-1, b} \cup \overline{K_{a-k+1}}$, and the boundary comparison
  graphs $H_k$ and $H_1$.
- Section 3 Lemma 3.8 (`lemma7b`, `Main.tex:262-264`): exact spectral radius
  $q(K_{s, t} \cup \overline{K_r}) = s + t$ and strict monotonicity $q(F) < s + t$ for every
  proper spanning subgraph $F < K_{s, t} \cup \overline{K_r}$.
- Strict spectral bound $q(H_r) < b + k - 1$ for $2 \le r \le k - 1$ via `GraphHrPartition` and
  `CharPolyHr` (`Main.tex:310-322`).
- The two-star spectral bound needed for shift-rigidity in the $k = 2$ case.
-/

namespace Papers.arxiv_2608_26712

open SimpleGraph Matrix
open scoped Papers.arxiv_2608_26712

public section

/-! ### Complete bipartite graphs and disjoint unions with isolated vertices -/

private theorem signlessLapSpectralRadius_congr_eq {V : Type*} [Fintype V]
    {G₁ G₂ : SimpleGraph V} [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] (h : G₁ = G₂) :
    G₁.signlessLapSpectralRadius = G₂.signlessLapSpectralRadius := by
  subst h
  exact SimpleGraph.signlessLapSpectralRadius_congr _ _

private theorem degree_inl_completeBipartite {a b : ℕ}
    [DecidableRel (completeBipartiteGraph (Fin a) (Fin b)).Adj] (u : Fin a) :
    (completeBipartiteGraph (Fin a) (Fin b)).degree (.inl u) = b := by
  have h : (completeBipartiteGraph (Fin a) (Fin b)).neighborFinset (.inl u) =
      Finset.univ.map ⟨Sum.inr, Sum.inr_injective⟩ := by
    ext x
    rcases x with u' | v <;> simp [completeBipartiteGraph_adj]
  rw [← SimpleGraph.card_neighborFinset_eq_degree, h, Finset.card_map, Finset.card_univ,
    Fintype.card_fin]

private theorem degree_inr_completeBipartite {a b : ℕ}
    [DecidableRel (completeBipartiteGraph (Fin a) (Fin b)).Adj] (v : Fin b) :
    (completeBipartiteGraph (Fin a) (Fin b)).degree (.inr v) = a := by
  have h : (completeBipartiteGraph (Fin a) (Fin b)).neighborFinset (.inr v) =
      Finset.univ.map ⟨Sum.inl, Sum.inl_injective⟩ := by
    ext x
    rcases x with u | v' <;> simp [completeBipartiteGraph_adj]
  rw [← SimpleGraph.card_neighborFinset_eq_degree, h, Finset.card_map, Finset.card_univ,
    Fintype.card_fin]

/-- The signless Laplacian spectral radius of the complete bipartite graph $K_{a, b}$
(`a, b ≥ 1`) equals `a + b`. -/
theorem signlessLapSpectralRadius_completeBipartiteGraph {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b)
    [DecidableRel (completeBipartiteGraph (Fin a) (Fin b)).Adj] :
    (completeBipartiteGraph (Fin a) (Fin b)).signlessLapSpectralRadius = (a : ℝ) + (b : ℝ) := by
  have : Nonempty (Fin a ⊕ Fin b) := ⟨Sum.inl ⟨0, by omega⟩⟩
  rw [SimpleGraph.signlessLapSpectralRadius_def]
  let v : Fin a ⊕ Fin b → ℝ := Sum.elim (fun _ ↦ (b : ℝ)) (fun _ ↦ (a : ℝ))
  have hv_pos : ∀ i, 0 < v i := by
    rintro (u | w) <;> dsimp [v] <;> positivity
  have heig : (completeBipartiteGraph (Fin a) (Fin b)).signlessLapMatrix ℝ *ᵥ v =
      ((a : ℝ) + (b : ℝ)) • v := by
    ext x
    rw [SimpleGraph.signlessLapMatrix_mulVec_apply, Pi.smul_apply, smul_eq_mul]
    rcases x with u | w
    · have hnb : (completeBipartiteGraph (Fin a) (Fin b)).neighborFinset (.inl u) =
          Finset.univ.map ⟨Sum.inr, Sum.inr_injective⟩ := by
        ext z
        rcases z with u' | w' <;> simp [completeBipartiteGraph_adj]
      rw [degree_inl_completeBipartite, hnb, Finset.sum_map]
      simp [v]
      ring
    · have hnb : (completeBipartiteGraph (Fin a) (Fin b)).neighborFinset (.inr w) =
          Finset.univ.map ⟨Sum.inl, Sum.inl_injective⟩ := by
        ext z
        rcases z with u' | w' <;> simp [completeBipartiteGraph_adj]
      rw [degree_inr_completeBipartite, hnb, Finset.sum_map]
      simp [v]
      ring
  exact Matrix.realSpectralRadius_eq_of_mulVec_eq_smul
    (SimpleGraph.signlessLapMatrix_nonneg _) hv_pos heig

/-- Adding isolated vertices does not change the signless Laplacian spectral radius. -/
theorem signlessLapSpectralRadius_sum_bot {V W : Type*} [Fintype V] [Fintype W]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    [DecidableRel (G ⊕g (⊥ : SimpleGraph W)).Adj] :
    (G ⊕g (⊥ : SimpleGraph W)).signlessLapSpectralRadius = G.signlessLapSpectralRadius := by
  classical
  have hge :
      G.signlessLapSpectralRadius ≤ (G ⊕g (⊥ : SimpleGraph W)).signlessLapSpectralRadius := by
    let f : G →g G ⊕g (⊥ : SimpleGraph W) :=
      { toFun := Sum.inl
        map_rel' := fun h ↦ by simpa [SimpleGraph.sum_adj_inl] using h }
    exact SimpleGraph.Hom.signlessLapSpectralRadius_le_of_injective f Sum.inl_injective
  have hle :
      (G ⊕g (⊥ : SimpleGraph W)).signlessLapSpectralRadius ≤ G.signlessLapSpectralRadius := by
    rcases isEmpty_or_nonempty (V ⊕ W) with hE | hNE
    · rw [SimpleGraph.signlessLapSpectralRadius_isEmpty]
      exact SimpleGraph.signlessLapSpectralRadius_nonneg G
    · obtain ⟨v, _, hv_norm, hv_eig⟩ :=
        SimpleGraph.exists_unit_nonneg_eigenvector_signlessLapSpectralRadius
          (G ⊕g (⊥ : SimpleGraph W))
      let v₁ : V → ℝ := fun x ↦ v (.inl x)
      have hquad : v ⬝ᵥ ((G ⊕g (⊥ : SimpleGraph W)).signlessLapMatrix ℝ *ᵥ v) =
          v₁ ⬝ᵥ (G.signlessLapMatrix ℝ *ᵥ v₁) := by
        rw [SimpleGraph.dotProduct_signlessLapMatrix_mulVec,
          SimpleGraph.dotProduct_signlessLapMatrix_mulVec]
        congr 1
        simp only [Fintype.sum_sum_type, SimpleGraph.sum_adj, SimpleGraph.bot_adj,
          ite_false, Finset.sum_const_zero, add_zero, v₁]
        refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ ?_
        split_ifs <;> rfl
      have hnorm : v₁ ⬝ᵥ v₁ ≤ 1 := by
        rw [← hv_norm]
        simp only [dotProduct, Fintype.sum_sum_type, v₁]
        have hnn : 0 ≤ ∑ w : W, v (.inr w) * v (.inr w) :=
          Finset.sum_nonneg fun w _ ↦ mul_self_nonneg (v (.inr w))
        linarith
      calc (G ⊕g (⊥ : SimpleGraph W)).signlessLapSpectralRadius
          = (G ⊕g (⊥ : SimpleGraph W)).signlessLapSpectralRadius * (v ⬝ᵥ v) := by
            rw [hv_norm, mul_one]
        _ = v ⬝ᵥ ((G ⊕g (⊥ : SimpleGraph W)).signlessLapMatrix ℝ *ᵥ v) := by
            rw [hv_eig, dotProduct_smul, smul_eq_mul, mul_comm]
        _ = v₁ ⬝ᵥ (G.signlessLapMatrix ℝ *ᵥ v₁) := hquad
        _ ≤ G.signlessLapSpectralRadius * (v₁ ⬝ᵥ v₁) :=
            SimpleGraph.signlessLapSpectralRadius_dotProduct_mulVec_le G v₁
        _ ≤ G.signlessLapSpectralRadius * 1 :=
            mul_le_mul_of_nonneg_left hnorm (SimpleGraph.signlessLapSpectralRadius_nonneg G)
        _ = G.signlessLapSpectralRadius := mul_one _
  exact le_antisymm hle hge

/-- The signless Laplacian spectral radius of the extremal bipartite graph
$K_{k-1, b} \cup \overline{K_{a-k+1}}$ equals `sharpThreshold k b = b + k - 1`. -/
theorem signlessLapSpectralRadius_extremalBipartiteGraph {k a b : ℕ}
    (hk : 2 ≤ k) (hb : 1 ≤ b) :
    (extremalBipartiteGraph k a b).signlessLapSpectralRadius = sharpThreshold k b := by
  classical
  have h1 : (extremalBipartiteGraph k a b).signlessLapSpectralRadius =
      ((completeBipartiteGraph (Fin (k - 1)) (Fin b)) ⊕g
        (⊥ : SimpleGraph (Fin (a - k + 1)))).signlessLapSpectralRadius :=
    signlessLapSpectralRadius_congr_eq (extremalBipartiteGraph_def k a b)
  rw [h1, signlessLapSpectralRadius_sum_bot,
    signlessLapSpectralRadius_completeBipartiteGraph (by omega) hb, sharpThreshold_def]
  have hk1 : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
  rw [hk1]
  ring

/-- The signless Laplacian spectral radius of $H_k$ equals `sharpThreshold k b = b + k - 1`. -/
theorem signlessLapSpectralRadius_graphHk {k a b : ℕ} (hk : 2 ≤ k) (hka : k ≤ a) (hb : 1 ≤ b) :
    (graphHr k a b k).signlessLapSpectralRadius = sharpThreshold k b := by
  rw [(graphHkIsoExtremal (by omega) hka).signlessLapSpectralRadius_eq,
    signlessLapSpectralRadius_extremalBipartiteGraph hk hb]

/-- The signless Laplacian spectral radius of $H_1$ equals `sharpThreshold k a = a + k - 1`. -/
theorem signlessLapSpectralRadius_graphH1 {k a b : ℕ} (hk : 2 ≤ k) (ha : 1 ≤ a) (hkb : k ≤ b) :
    (graphHr k a b 1).signlessLapSpectralRadius = sharpThreshold k a := by
  rw [(graphH1IsoExtremal (by omega) hkb).signlessLapSpectralRadius_eq,
    signlessLapSpectralRadius_extremalBipartiteGraph hk ha]

/-! ### Lemma 3.8 (`lemma7b`, `Main.tex:262-277`) -/

private theorem connected_completeBipartiteGraph {s t : ℕ} (hs : 1 ≤ s) (ht : 1 ≤ t) :
    (completeBipartiteGraph (Fin s) (Fin t)).Connected := by
  let u₀ : Fin s := ⟨0, by omega⟩
  let v₀ : Fin t := ⟨0, by omega⟩
  have : Nonempty (Fin s ⊕ Fin t) := ⟨.inl u₀⟩
  have huv : (completeBipartiteGraph (Fin s) (Fin t)).Adj (.inl u₀) (.inr v₀) :=
    Or.inl ⟨rfl, rfl⟩
  have hreach_inl : ∀ u : Fin s,
      (completeBipartiteGraph (Fin s) (Fin t)).Reachable (.inl u) (.inr v₀) := fun _ ↦
    SimpleGraph.Adj.reachable (Or.inl ⟨rfl, rfl⟩)
  have hreach_inr : ∀ v : Fin t,
      (completeBipartiteGraph (Fin s) (Fin t)).Reachable (.inr v) (.inl u₀) := fun _ ↦
    SimpleGraph.Adj.reachable (Or.inr ⟨rfl, rfl⟩)
  refine ⟨fun x y ↦ ?_⟩
  rcases x with u | v <;> rcases y with u' | v'
  · exact (hreach_inl u).trans (hreach_inl u').symm
  · exact (hreach_inl u).trans (huv.symm.reachable.trans (hreach_inr v').symm)
  · exact (hreach_inr v).trans (huv.reachable.trans (hreach_inl u').symm)
  · exact (hreach_inr v).trans (hreach_inr v').symm

/-- Lemma 3.8 (`lemma7b`, `Main.tex`, lines 262–264): for `s, t ≥ 1` and any `r : ℕ`,
`H = K_{s, t} ∪ K̄_r` satisfies `q(H) = s + t` (first assertion). -/
theorem signlessLapSpectralRadius_completeBipartite_sum_bot {r s t : ℕ}
    (hs : 1 ≤ s) (ht : 1 ≤ t)
    [DecidableRel (((completeBipartiteGraph (Fin s) (Fin t)) ⊕g
      (⊥ : SimpleGraph (Fin r))).Adj)] :
    ((completeBipartiteGraph (Fin s) (Fin t)) ⊕g
      (⊥ : SimpleGraph (Fin r))).signlessLapSpectralRadius = (s : ℝ) + (t : ℝ) := by
  classical
  rw [signlessLapSpectralRadius_sum_bot,
    signlessLapSpectralRadius_completeBipartiteGraph hs ht]

/-- Lemma 3.8 (`lemma7b`, `Main.tex`, lines 262–264): for `s, t ≥ 1` and any `r : ℕ`,
`H = K_{s, t} ∪ K̄_r` satisfies `q(F) < s + t` for every proper spanning subgraph `F < H`
(second assertion). -/
theorem signlessLapSpectralRadius_lt_of_lt_completeBipartite_sum_bot {r s t : ℕ}
    (hs : 1 ≤ s) (ht : 1 ≤ t)
    {F : SimpleGraph ((Fin s ⊕ Fin t) ⊕ Fin r)} [DecidableRel F.Adj]
    (hlt : F < (completeBipartiteGraph (Fin s) (Fin t)) ⊕g (⊥ : SimpleGraph (Fin r))) :
    F.signlessLapSpectralRadius < (s : ℝ) + (t : ℝ) := by
  classical
  let H₀ : SimpleGraph (Fin s ⊕ Fin t) := completeBipartiteGraph (Fin s) (Fin t)
  let F₀ : SimpleGraph (Fin s ⊕ Fin t) := F.comap Sum.inl
  have hle : F ≤ H₀ ⊕g (⊥ : SimpleGraph (Fin r)) := hlt.le
  have hF_eq : F = F₀ ⊕g (⊥ : SimpleGraph (Fin r)) := by
    ext x y
    rcases x with u | w <;> rcases y with u' | w'
    · simp [F₀]
    · exact ⟨fun hadj ↦ by simpa using hle hadj, fun h ↦ by simp at h⟩
    · exact ⟨fun hadj ↦ by simpa using hle hadj, fun h ↦ by simp at h⟩
    · exact ⟨fun hadj ↦ by simpa using hle hadj, fun h ↦ by simp at h⟩
  have hF₀_le : F₀ ≤ H₀ := fun u v huv ↦ by
    have hH := hle huv
    simpa [H₀] using hH
  have hF₀_ne : F₀ ≠ H₀ := by
    intro heq
    apply hlt.ne
    rw [hF_eq, heq]
  have hF₀_lt : F₀ < H₀ := lt_of_le_of_ne hF₀_le hF₀_ne
  have hrad : F.signlessLapSpectralRadius = F₀.signlessLapSpectralRadius := by
    rw [signlessLapSpectralRadius_congr_eq hF_eq, signlessLapSpectralRadius_sum_bot]
  rw [hrad, ← signlessLapSpectralRadius_completeBipartiteGraph hs ht]
  exact (connected_completeBipartiteGraph hs ht).signlessLapSpectralRadius_lt_of_lt_right hF₀_lt

/-- Lemma 3.8 (`lemma7b`, `Main.tex`, lines 262–264): for `s, t ≥ 1` and any `r : ℕ`,
`H = K_{s, t} ∪ K̄_r` satisfies `q(H) = s + t` and `q(F) < s + t` for every proper spanning
subgraph `F < H`. -/
theorem lemma_3_8 {r s t : ℕ} (hs : 1 ≤ s) (ht : 1 ≤ t)
    [DecidableRel (((completeBipartiteGraph (Fin s) (Fin t)) ⊕g
      (⊥ : SimpleGraph (Fin r))).Adj)] :
    ((completeBipartiteGraph (Fin s) (Fin t)) ⊕g
      (⊥ : SimpleGraph (Fin r))).signlessLapSpectralRadius = (s : ℝ) + (t : ℝ) ∧
    ∀ (F : SimpleGraph ((Fin s ⊕ Fin t) ⊕ Fin r)) [DecidableRel F.Adj],
      F < (completeBipartiteGraph (Fin s) (Fin t)) ⊕g (⊥ : SimpleGraph (Fin r)) →
      F.signlessLapSpectralRadius < (s : ℝ) + (t : ℝ) :=
  ⟨signlessLapSpectralRadius_completeBipartite_sum_bot hs ht,
    fun _ _ hlt ↦ signlessLapSpectralRadius_lt_of_lt_completeBipartite_sum_bot hs ht hlt⟩

/-! ### Section 4: Spectral bound for $H_r$ (`Main.tex:299-322`) -/

/-- For `2 ≤ r ≤ k - 1` and `k ≤ a ≤ b`, the signless Laplacian spectral radius of $H_r$ is
strictly less than `sharpThreshold k b = b + k - 1`. -/
theorem signlessLapSpectralRadius_graphHr_lt_sharpThreshold {k a b r : ℕ}
    (hab : a ≤ b) (hka : k ≤ a) (hr1 : 2 ≤ r) (hr2 : r ≤ k - 1) :
    (graphHr k a b r).signlessLapSpectralRadius < sharpThreshold k b := by
  have hkb : k ≤ b := le_trans hka hab
  have : Nonempty (Fin a ⊕ Fin b) := ⟨Sum.inl ⟨0, by omega⟩⟩
  have hEq := isEquitablePartition_graphHr hka hkb hr2
  have hSurj := partitionHr_surjective hka hkb hr1 hr2
  have hGreat := hEq.isGreatest_isRoot_charpoly_maxEigenvalue hSurj
    (SimpleGraph.isHermitian_signlessLapMatrix (graphHr k a b r) ℝ)
    (SimpleGraph.signlessLapMatrix_nonneg (graphHr k a b r))
  have hroot : (charPolyHr k a b r).IsRoot (graphHr k a b r).signlessLapSpectralRadius := by
    rw [← charpoly_quotientMatrixHr hka hkb hr2,
      SimpleGraph.signlessLapSpectralRadius_eq_maxEigenvalue]
    exact hGreat.1
  by_contra hge
  push Not at hge
  exact charPolyHr_no_root_ge_sharpThreshold hab hka hr1 hr2 _ hge hroot

/-! ### Two-star spectral bound for the $k = 2$ shift-rigidity case -/

private theorem sq_add_le_star_bound {t : ℝ} (ht : 0 < t) (p q : ℝ) :
    (p + q) ^ 2 ≤ (t + 1) * (p ^ 2 / t + q ^ 2) := by
  have h : 0 ≤ (p - t * q) ^ 2 / t := div_nonneg (sq_nonneg _) ht.le
  have hid : (t + 1) * (p ^ 2 / t + q ^ 2) - (p + q) ^ 2 = (p - t * q) ^ 2 / t := by
    field_simp
    ring
  linarith

/-- The signless Laplacian spectral radius of a disjoint union of two nontrivial stars
`K_{1, s} ∪ K_{1, b - s}` (plus isolated vertices) with `1 ≤ s < b` is strictly less than
`sharpThreshold 2 b = b + 1`. -/
theorem signlessLapSpectralRadius_two_stars_lt {a b s : ℕ} (hs1 : 1 ≤ s) (hs2 : s < b)
    (G : SimpleGraph (Fin a ⊕ Fin b)) [DecidableRel G.Adj]
    (hG : ∃ (x y : Fin a) (S : Finset (Fin b)), x ≠ y ∧ S.card = s ∧
      ∀ u v, G.Adj u v ↔
        (u = .inl x ∧ ∃ w ∈ S, v = .inr w) ∨ (v = .inl x ∧ ∃ w ∈ S, u = .inr w) ∨
        (u = .inl y ∧ ∃ w ∉ S, v = .inr w) ∨ (v = .inl y ∧ ∃ w ∉ S, u = .inr w)) :
    G.signlessLapSpectralRadius < sharpThreshold 2 b := by
  classical
  obtain ⟨x, y, S, hxy, hScard, hadj⟩ := hG
  have : Nonempty (Fin a ⊕ Fin b) := ⟨Sum.inl x⟩
  obtain ⟨v, _, hv_norm, hv_eig⟩ :=
    SimpleGraph.exists_unit_nonneg_eigenvector_signlessLapSpectralRadius G
  have hq_eq : G.signlessLapSpectralRadius = v ⬝ᵥ (G.signlessLapMatrix ℝ *ᵥ v) := by
    calc G.signlessLapSpectralRadius
        = G.signlessLapSpectralRadius * (v ⬝ᵥ v) := by rw [hv_norm, mul_one]
      _ = v ⬝ᵥ (G.signlessLapMatrix ℝ *ᵥ v) := by
          rw [hv_eig, dotProduct_smul, smul_eq_mul, mul_comm]
  have h_inl_inl : ∀ u₁ u₂ : Fin a, ¬ G.Adj (.inl u₁) (.inl u₂) := fun u₁ u₂ ↦ by
    rw [hadj]
    simp
  have h_inr_inr : ∀ w₁ w₂ : Fin b, ¬ G.Adj (.inr w₁) (.inr w₂) := fun w₁ w₂ ↦ by
    rw [hadj]
    simp
  have h_inl_inr : ∀ (u : Fin a) (w : Fin b),
      G.Adj (.inl u) (.inr w) ↔ (u = x ∧ w ∈ S) ∨ (u = y ∧ w ∉ S) := fun u w ↦ by
    rw [hadj]
    simp
  have hquad_part : ∑ u : Fin a, ∑ w : Fin b,
      (if G.Adj (.inl u) (.inr w) then (v (.inl u) + v (.inr w)) ^ 2 else 0) =
      (∑ w ∈ S, (v (.inl x) + v (.inr w)) ^ 2) +
        (∑ w ∈ Sᶜ, (v (.inl y) + v (.inr w)) ^ 2) := by
    rw [Finset.sum_comm]
    have hinner : ∀ w : Fin b, ∑ u : Fin a,
        (if G.Adj (.inl u) (.inr w) then (v (.inl u) + v (.inr w)) ^ 2 else 0) =
        if w ∈ S then (v (.inl x) + v (.inr w)) ^ 2 else (v (.inl y) + v (.inr w)) ^ 2 := by
      intro w
      by_cases hw : w ∈ S
      · rw [ite_eq_left_iff.mpr (fun h ↦ (h hw).elim), Finset.sum_eq_single x]
        · exact ite_eq_left_iff.mpr fun h ↦ (h ((h_inl_inr x w).mpr (Or.inl ⟨rfl, hw⟩))).elim
        · intro u _ hux
          exact ite_eq_right_iff.mpr fun h ↦ by
            have := (h_inl_inr u w).mp h
            simp [hux, hw] at this
        · intro hx; exact (hx (Finset.mem_univ x)).elim
      · rw [ite_eq_right_iff.mpr (fun h ↦ (hw h).elim), Finset.sum_eq_single y]
        · exact ite_eq_left_iff.mpr fun h ↦ (h ((h_inl_inr y w).mpr (Or.inr ⟨rfl, hw⟩))).elim
        · intro u _ huy
          exact ite_eq_right_iff.mpr fun h ↦ by
            have := (h_inl_inr u w).mp h
            simp [huy, hw] at this
        · intro hy; exact (hy (Finset.mem_univ y)).elim
    simp_rw [hinner]
    rw [Finset.sum_ite, Finset.filter_mem_eq_inter, Finset.univ_inter]
    congr 1
    refine Finset.sum_congr ?_ (fun _ _ ↦ rfl)
    ext w
    simp
  have hquad : v ⬝ᵥ (G.signlessLapMatrix ℝ *ᵥ v) =
      (∑ w ∈ S, (v (.inl x) + v (.inr w)) ^ 2) +
        (∑ w ∈ Sᶜ, (v (.inl y) + v (.inr w)) ^ 2) := by
    rw [SimpleGraph.dotProduct_signlessLapMatrix_mulVec]
    simp only [Fintype.sum_sum_type, h_inl_inl, h_inr_inr, ite_false, Finset.sum_const_zero,
      zero_add, add_zero]
    have hsym : ∑ w : Fin b, ∑ u : Fin a,
        (if G.Adj (.inr w) (.inl u) then (v (.inr w) + v (.inl u)) ^ 2 else 0) =
        ∑ u : Fin a, ∑ w : Fin b,
        (if G.Adj (.inl u) (.inr w) then (v (.inl u) + v (.inr w)) ^ 2 else 0) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun w _ ↦ ?_
      simp only [G.adj_comm, add_comm (v (.inr w))]
    rw [hsym, hquad_part]
    ring
  have hs_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast (show 0 < s by omega)
  have hsc_card : Sᶜ.card = b - s := by
    rw [Finset.card_compl, Fintype.card_fin, hScard]
  have hsc_pos : (0 : ℝ) < ((b - s : ℕ) : ℝ) := by exact_mod_cast (show 0 < b - s by omega)
  have hS_bound : ∑ w ∈ S, (v (.inl x) + v (.inr w)) ^ 2 ≤
      (b : ℝ) * (v (.inl x) ^ 2 + ∑ w ∈ S, v (.inr w) ^ 2) := by
    have h1 : ∑ w ∈ S, (v (.inl x) + v (.inr w)) ^ 2 ≤
        ∑ w ∈ S, ((s : ℝ) + 1) * (v (.inl x) ^ 2 / (s : ℝ) + v (.inr w) ^ 2) :=
      Finset.sum_le_sum fun w _ ↦ sq_add_le_star_bound hs_pos (v (.inl x)) (v (.inr w))
    rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, hScard, nsmul_eq_mul,
      mul_div_cancel₀ _ hs_pos.ne'] at h1
    have hsb : (s : ℝ) + 1 ≤ (b : ℝ) := by exact_mod_cast (show s + 1 ≤ b by omega)
    have hnn : 0 ≤ v (.inl x) ^ 2 + ∑ w ∈ S, v (.inr w) ^ 2 :=
      add_nonneg (sq_nonneg _) (Finset.sum_nonneg fun w _ ↦ sq_nonneg _)
    exact h1.trans (mul_le_mul_of_nonneg_right hsb hnn)
  have hSc_bound : ∑ w ∈ Sᶜ, (v (.inl y) + v (.inr w)) ^ 2 ≤
      (b : ℝ) * (v (.inl y) ^ 2 + ∑ w ∈ Sᶜ, v (.inr w) ^ 2) := by
    have h1 : ∑ w ∈ Sᶜ, (v (.inl y) + v (.inr w)) ^ 2 ≤
        ∑ w ∈ Sᶜ, (((b - s : ℕ) : ℝ) + 1) *
          (v (.inl y) ^ 2 / ((b - s : ℕ) : ℝ) + v (.inr w) ^ 2) :=
      Finset.sum_le_sum fun w _ ↦ sq_add_le_star_bound hsc_pos (v (.inl y)) (v (.inr w))
    rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, hsc_card, nsmul_eq_mul,
      mul_div_cancel₀ _ hsc_pos.ne'] at h1
    have hsb : ((b - s : ℕ) : ℝ) + 1 ≤ (b : ℝ) := by exact_mod_cast (show (b - s) + 1 ≤ b by omega)
    have hnn : 0 ≤ v (.inl y) ^ 2 + ∑ w ∈ Sᶜ, v (.inr w) ^ 2 :=
      add_nonneg (sq_nonneg _) (Finset.sum_nonneg fun w _ ↦ sq_nonneg _)
    exact h1.trans (mul_le_mul_of_nonneg_right hsb hnn)
  have hxy_le : v (.inl x) ^ 2 + v (.inl y) ^ 2 ≤ ∑ u : Fin a, v (.inl u) ^ 2 := by
    have hsub : ({x, y} : Finset (Fin a)) ⊆ Finset.univ := Finset.subset_univ _
    calc v (.inl x) ^ 2 + v (.inl y) ^ 2
        = ∑ u ∈ ({x, y} : Finset (Fin a)), v (.inl u) ^ 2 := by
          rw [Finset.sum_pair hxy]
      _ ≤ ∑ u ∈ (Finset.univ : Finset (Fin a)), v (.inl u) ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun u _ _ ↦ sq_nonneg _
  have hS_add_Sc : (∑ w ∈ S, v (.inr w) ^ 2) + (∑ w ∈ Sᶜ, v (.inr w) ^ 2) =
      ∑ w : Fin b, v (.inr w) ^ 2 :=
    Finset.sum_add_sum_compl S (fun w ↦ v (.inr w) ^ 2)
  have htot_le : v (.inl x) ^ 2 + v (.inl y) ^ 2 +
      ((∑ w ∈ S, v (.inr w) ^ 2) + (∑ w ∈ Sᶜ, v (.inr w) ^ 2)) ≤ 1 := by
    rw [hS_add_Sc, ← hv_norm]
    simp only [dotProduct, Fintype.sum_sum_type, ← sq]
    linarith
  have hq_le_b : G.signlessLapSpectralRadius ≤ (b : ℝ) := by
    rw [hq_eq, hquad]
    calc (∑ w ∈ S, (v (.inl x) + v (.inr w)) ^ 2) +
          (∑ w ∈ Sᶜ, (v (.inl y) + v (.inr w)) ^ 2)
        ≤ (b : ℝ) * (v (.inl x) ^ 2 + ∑ w ∈ S, v (.inr w) ^ 2) +
          (b : ℝ) * (v (.inl y) ^ 2 + ∑ w ∈ Sᶜ, v (.inr w) ^ 2) :=
          add_le_add hS_bound hSc_bound
      _ = (b : ℝ) * (v (.inl x) ^ 2 + v (.inl y) ^ 2 +
          ((∑ w ∈ S, v (.inr w) ^ 2) + (∑ w ∈ Sᶜ, v (.inr w) ^ 2))) := by ring
      _ ≤ (b : ℝ) * 1 := mul_le_mul_of_nonneg_left htot_le (Nat.cast_nonneg b)
      _ = (b : ℝ) := mul_one _
  rw [sharpThreshold_def]
  norm_num
  linarith

end

end Papers.arxiv_2608_26712
