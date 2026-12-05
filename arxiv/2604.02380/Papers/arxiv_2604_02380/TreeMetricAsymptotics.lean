module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elodie Maignant, Tim Conrad, Christoph von
   Tycowicz, "VeloTree: Inferring single-cell trajectories from RNA velocity fields with
   varifold distances", arXiv:2604.02380 (v1), https://arxiv.org/abs/2604.02380. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Basic.NNReal.Basic
public import Papers.arxiv_2604_02380.AsymptoticOrthogonality

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.FinCases

/-!
# Shortest-Path Distance Equivalence and Asymptotic Tree Metric Properties

This module proves the main theoretical results of Maignant, Conrad, and von Tycowicz
(`arXiv:2604.02380v1`, Section 4.2):

1. **Proposition 1** (, Eq. 8): along the unique shortest
   path $i = i_1, \dots, i_N = j$ in the embedded rooted tree $T$,
   $\Delta_{ij} \sim \sum_{k=1}^{N-1} \Delta_{i_k i_{k+1}}$ as $\sigma_x, \sigma_t \to 0$ with
   $\sigma_x \asymp \sigma_t$.
2. **Asymptotic triangle inequality** (Eq. 11):
   $\Delta_{ik} \le \Delta_{ij} + \Delta_{jk} + o(\sup_{e \in E} \Delta(e))$.
3. **Asymptotic four-points condition** (Eq. 12):
   $\Delta_{ik} + \Delta_{jl} \le \max(\Delta_{ij} + \Delta_{kl}, \Delta_{jk} + \Delta_{li})
   + o(\sup_{e \in E} \Delta_e)$.
4. **Intended-domain non-vacuity**: explicit $\mathbb{R}^2$ embedded rooted tree witnesses
   inhabit the geometric regularity hypotheses (`SatisfiesAssumption1`, `SatisfiesAssumption2`,
   `SatisfiesAssumption3`) with non-degenerate branching and consecutive edges.

## Main declarations

- `Papers.arxiv_2604_02380.EmbeddedRootedTree.prop1_shortest_path_distance`: Proposition 1.
- `Papers.arxiv_2604_02380.EmbeddedRootedTree.edgeSupDissimilarity`: $\sup_{e \in E} \Delta(e)$.
- `Papers.arxiv_2604_02380.EmbeddedRootedTree.asymptotic_triangle_inequality`: Eq. 11.
- `Papers.arxiv_2604_02380.EmbeddedRootedTree.asymptotic_four_points_condition`: Eq. 12.
- `Papers.arxiv_2604_02380.bifurcatingTreeWitness`,
  `Papers.arxiv_2604_02380.collinearPathWitness`: concrete $\mathbb{R}^2$ witnesses.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2604.02380v1`, Section 4.2,
lines 351--397).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2604_02380

open Asymptotics Filter MeasureTheory Real Set SimpleGraph
open scoped NNReal Topology

section WalkWeightHelpers

private lemma walk_weight_eq_sum {V : Type*} {G : SimpleGraph V} (w : V → V → ℝ) :
    ∀ {u v : V} (p : G.Walk u v),
      p.weight w = ∑ k : Fin p.length, w (p.getVert k) (p.getVert (k + 1))
  | _, _, .nil => by
      rw [Walk.weight_nil, Walk.length_nil]
      exact (Finset.sum_eq_zero fun k _ ↦ Fin.elim0 k).symm
  | u, _, .cons (v := x) _ q => by
      rw [Walk.weight_cons, Walk.length_cons, Fin.sum_univ_succ]
      simp only [Walk.getVert_zero, Fin.val_zero, zero_add, Walk.getVert_cons_succ, Fin.val_succ]
      rw [walk_weight_eq_sum w q]

end WalkWeightHelpers

namespace EmbeddedRootedTree

section MainTheorems

/-- **Proposition 1** (, Eq. 8): for any two nodes $i, j$
of an embedded rooted tree $T$ satisfying Assumptions 1--3, the pairwise varifold dissimilarity
$\Delta_{ij}$ is asymptotically equivalent to the sum $\sum_{k=1}^{N-1} \Delta_{i_k i_{k+1}}$
along the unique shortest path $i = i_1, \dots, i_N = j$ as $\sigma_x, \sigma_t \to 0$ with
$\sigma_x \asymp \sigma_t$ ($k_1 \sigma_x \le \sigma_t \le k_2 \sigma_x$). -/
theorem prop1_shortest_path_distance {V : Type*} {d : ℕ} (ETree : EmbeddedRootedTree V d)
    (hA1 : ETree.SatisfiesAssumption1)
    (hA2 : ETree.SatisfiesAssumption2)
    (hA3 : ETree.SatisfiesAssumption3)
    (i j : V) {k₁ k₂ : ℝ} (hk₁ : 0 < k₁) (hk₁₂ : k₁ ≤ k₂) :
    (fun p : ℝ × ℝ ↦ ETree.dissimilarity p.1 p.2 i j)
      ~[varifoldScaleFilter k₁ k₂]
    (fun p : ℝ × ℝ ↦
      ∑ k : Fin (ETree.hT.uniquePath i j).length,
        ETree.dissimilarity p.1 p.2
          ((ETree.hT.uniquePath i j).getVert k)
          ((ETree.hT.uniquePath i j).getVert (k + 1))) := by
  let path := ETree.hT.uniquePath i j
  let diag : ℝ × ℝ → ℝ := fun p ↦
    ∑ k : Fin path.length,
      ETree.dissimilarity p.1 p.2 (path.getVert k) (path.getVert (k + 1))
  let offDiag : ℝ × ℝ → ℝ := fun p ↦
    ∑ k : Fin path.length,
      ∑ l ∈ Finset.univ.filter (fun l : Fin path.length ↦ k < l),
        ETree.pathEdgeSign i j k * ETree.pathEdgeSign i j l *
          varifoldInner p.1 p.2 (ETree.pathEdgeCurve i j k) (ETree.pathEdgeCurve i j l)
  have hdiag_nonneg : ∀ (p : ℝ × ℝ) (k : Fin path.length),
      0 ≤ ETree.dissimilarity p.1 p.2 (path.getVert k) (path.getVert (k + 1)) := fun p k ↦
    ETree.dissimilarity_nonneg_adj p.1 p.2 (path.adj_getVert_succ k.2)
  have hpair_o : ∀ (k l : Fin path.length), k < l →
      (fun p : ℝ × ℝ ↦
        ETree.pathEdgeSign i j k * ETree.pathEdgeSign i j l *
          varifoldInner p.1 p.2 (ETree.pathEdgeCurve i j k) (ETree.pathEdgeCurve i j l))
      =o[varifoldScaleFilter k₁ k₂] diag := by
    intro k l hkl
    have hinner_pair : (fun p : ℝ × ℝ ↦
        varifoldInner p.1 p.2 (ETree.pathEdgeCurve i j k) (ETree.pathEdgeCurve i j l))
        =o[varifoldScaleFilter k₁ k₂]
        (fun p : ℝ × ℝ ↦
          ETree.dissimilarity p.1 p.2 (path.getVert k) (path.getVert (k + 1)) +
          ETree.dissimilarity p.1 p.2 (path.getVert l) (path.getVert (l + 1))) := by
      have hdiag_k : ∀ p : ℝ × ℝ,
          ETree.dissimilarity p.1 p.2 (path.getVert k) (path.getVert (k + 1)) =
            varifoldInner p.1 p.2 (ETree.pathEdgeCurve i j k) (ETree.pathEdgeCurve i j k) :=
        fun p ↦ ETree.dissimilarity_adj p.1 p.2 (path.adj_getVert_succ k.2)
      have hdiag_l : ∀ p : ℝ × ℝ,
          ETree.dissimilarity p.1 p.2 (path.getVert l) (path.getVert (l + 1)) =
            varifoldInner p.1 p.2 (ETree.pathEdgeCurve i j l) (ETree.pathEdgeCurve i j l) :=
        fun p ↦ ETree.dissimilarity_adj p.1 p.2 (path.adj_getVert_succ l.2)
      rcases ETree.uniquePath_edge_pair_cases i j k l hkl with
        ⟨_, h₁, h₂, hk_eq, hl_eq⟩ | ⟨_, h₁, h₂, hk_eq, hl_eq⟩ |
        ⟨_, hne, h₁, h₂, hk_eq, hl_eq⟩ | ⟨_, hdisj⟩
      · have ho := lemma1_consecutive_edges ETree hA1 h₁ h₂ hk₁ hk₁₂
        refine ho.congr' ?_ ?_
        · filter_upwards with p
          rw [← hk_eq, ← hl_eq, varifoldInner_symm]
        · filter_upwards with p
          rw [hdiag_k p, hdiag_l p, ← hk_eq, ← hl_eq, add_comm]
      · have ho := lemma1_consecutive_edges ETree hA1 h₁ h₂ hk₁ hk₁₂
        refine ho.congr' ?_ ?_
        · filter_upwards with p
          rw [← hk_eq, ← hl_eq]
        · filter_upwards with p
          rw [hdiag_k p, hdiag_l p, ← hk_eq, ← hl_eq]
      · have ho := lemma2_branching_edges ETree hA2 hA3 h₁ h₂ hne hk₁ hk₁₂
        refine ho.congr' ?_ ?_
        · filter_upwards with p
          rw [← hk_eq, ← hl_eq]
        · filter_upwards with p
          rw [hdiag_k p, hdiag_l p, ← hk_eq, ← hl_eq]
      · have ho := varifoldInner_disjoint_isLittleO
          (ETree.undirectedEdgeCurve_unitSpeed _)
          (ETree.undirectedEdgeCurve_unitSpeed _) hdisj hk₁ hk₁₂
        refine ho.congr' ?_ ?_
        · filter_upwards with p; rfl
        · filter_upwards with p; rw [hdiag_k p, hdiag_l p]; rfl
    have hpair_le_diag : (fun p : ℝ × ℝ ↦
        ETree.dissimilarity p.1 p.2 (path.getVert k) (path.getVert (k + 1)) +
        ETree.dissimilarity p.1 p.2 (path.getVert l) (path.getVert (l + 1)))
        =O[varifoldScaleFilter k₁ k₂] diag := by
      refine IsBigO.of_bound 1 ?_
      filter_upwards with p
      have hnonneg_pair : 0 ≤
          ETree.dissimilarity p.1 p.2 (path.getVert k) (path.getVert (k + 1)) +
          ETree.dissimilarity p.1 p.2 (path.getVert l) (path.getVert (l + 1)) :=
        add_nonneg (hdiag_nonneg p k) (hdiag_nonneg p l)
      have hnonneg_diag : 0 ≤ diag p :=
        Finset.sum_nonneg fun m _ ↦ hdiag_nonneg p m
      rw [Real.norm_of_nonneg hnonneg_pair, Real.norm_of_nonneg hnonneg_diag, one_mul]
      have hsub : ({k, l} : Finset (Fin path.length)) ⊆ Finset.univ := Finset.subset_univ _
      have hsum2 := Finset.sum_le_sum_of_subset_of_nonneg hsub fun m _ _ ↦ hdiag_nonneg p m
      rwa [Finset.sum_pair hkl.ne] at hsum2
    have hinner_diag := hinner_pair.trans_isBigO hpair_le_diag
    refine IsLittleO.of_norm_left ?_
    refine hinner_diag.congr' ?_ ?_
    · filter_upwards with p
      rw [Real.norm_eq_abs, abs_mul, abs_mul, ETree.abs_pathEdgeSign,
        ETree.abs_pathEdgeSign, one_mul, one_mul, ← Real.norm_eq_abs]
      exact (Real.norm_of_nonneg (varifoldInner_nonneg _ _ _ _)).symm
    · filter_upwards with p; rfl
  have hoff_o : offDiag =o[varifoldScaleFilter k₁ k₂] diag := by
    have hsum_fn :
        (∑ k ∈ (Finset.univ : Finset (Fin path.length)),
          ∑ l ∈ Finset.univ.filter (fun l : Fin path.length ↦ k < l),
            fun p : ℝ × ℝ ↦
              ETree.pathEdgeSign i j k * ETree.pathEdgeSign i j l *
                varifoldInner p.1 p.2 (ETree.pathEdgeCurve i j k) (ETree.pathEdgeCurve i j l))
        =o[varifoldScaleFilter k₁ k₂] diag :=
      IsLittleO.sum fun k _ ↦ IsLittleO.sum fun l hl ↦
        hpair_o k l (Finset.mem_filter.mp hl).2
    refine hsum_fn.congr' ?_ ?_
    · filter_upwards with p
      simp only [Finset.sum_apply, offDiag]
    · filter_upwards with p; rfl
  have hdiff_o : (fun p : ℝ × ℝ ↦ ETree.dissimilarity p.1 p.2 i j - diag p)
      =o[varifoldScaleFilter k₁ k₂] diag := by
    have h2 := hoff_o.const_mul_left 2
    refine h2.congr' ?_ ?_
    · filter_upwards with p
      dsimp only [diag, offDiag, path]
      rw [ETree.dissimilarity_eq_diag_add_offDiag]
      ring
    · filter_upwards with p; rfl
  exact hdiff_o

/-- Maximum edge dissimilarity $\sup_{e \in E} \Delta(e)$ over all edges $e$ of the finite tree
$T$ (Section 4.2, Eqs. 11--12). -/
noncomputable def edgeSupDissimilarity {V : Type*} {d : ℕ} (ETree : EmbeddedRootedTree V d)
    [Fintype V] (σ_x σ_t : ℝ) : ℝ := by
  classical
  exact (((Finset.univ.filter fun e : V × V ↦ ETree.T.Adj e.1 e.2).sup
    (fun e ↦ (⟨max 0 (ETree.dissimilarity σ_x σ_t e.1 e.2), le_max_left _ _⟩ : ℝ≥0)) : ℝ≥0) : ℝ)

lemma edgeSupDissimilarity_nonneg {V : Type*} {d : ℕ} (ETree : EmbeddedRootedTree V d)
    [Fintype V] (σ_x σ_t : ℝ) :
    0 ≤ ETree.edgeSupDissimilarity σ_x σ_t := by
  classical
  unfold edgeSupDissimilarity
  exact NNReal.coe_nonneg _

lemma dissimilarity_le_edgeSupDissimilarity {V : Type*} {d : ℕ} (ETree : EmbeddedRootedTree V d)
    [Fintype V] (σ_x σ_t : ℝ) {u v : V} (hadj : ETree.T.Adj u v) :
    ETree.dissimilarity σ_x σ_t u v ≤ ETree.edgeSupDissimilarity σ_x σ_t := by
  classical
  have hmem : (u, v) ∈ Finset.univ.filter (fun e : V × V ↦ ETree.T.Adj e.1 e.2) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj⟩
  have hmax : max 0 (ETree.dissimilarity σ_x σ_t u v) = ETree.dissimilarity σ_x σ_t u v :=
    max_eq_right (ETree.dissimilarity_nonneg_adj σ_x σ_t hadj)
  have hle : (⟨max 0 (ETree.dissimilarity σ_x σ_t u v), le_max_left _ _⟩ : ℝ≥0) ≤
      (Finset.univ.filter fun e : V × V ↦ ETree.T.Adj e.1 e.2).sup
        (fun e ↦ (⟨max 0 (ETree.dissimilarity σ_x σ_t e.1 e.2), le_max_left _ _⟩ : ℝ≥0)) :=
    Finset.le_sup (f := fun e : V × V ↦
      (⟨max 0 (ETree.dissimilarity σ_x σ_t e.1 e.2), le_max_left _ _⟩ : ℝ≥0)) hmem
  have hcoe := NNReal.coe_le_coe.mpr hle
  change max 0 (ETree.dissimilarity σ_x σ_t u v) ≤ ETree.edgeSupDissimilarity σ_x σ_t at hcoe
  rw [hmax] at hcoe
  exact hcoe

/-- Shortest-path tree distance induced by the edge weights $(u, v) \mapsto \Delta_{uv}$
matches the unique-path dissimilarity sum, and differs from $\Delta_{uv}$ by
$o(\sup_{e \in E} \Delta(e))$. -/
theorem dissimilarity_sub_weightedDist_isLittleO {V : Type*} {d : ℕ}
    (ETree : EmbeddedRootedTree V d) [Fintype V]
    (hA1 : ETree.SatisfiesAssumption1)
    (hA2 : ETree.SatisfiesAssumption2)
    (hA3 : ETree.SatisfiesAssumption3)
    (u v : V) {k₁ k₂ : ℝ} (hk₁ : 0 < k₁) (hk₁₂ : k₁ ≤ k₂) :
    (fun p : ℝ × ℝ ↦
      ETree.dissimilarity p.1 p.2 u v -
        ETree.T.weightedDist (ETree.dissimilarity p.1 p.2) u v)
      =o[varifoldScaleFilter k₁ k₂]
    (fun p : ℝ × ℝ ↦ ETree.edgeSupDissimilarity p.1 p.2) := by
  have hprop := ETree.prop1_shortest_path_distance hA1 hA2 hA3 u v hk₁ hk₁₂
  rw [IsEquivalent] at hprop
  have hw_eq : ∀ p : ℝ × ℝ,
      ETree.T.weightedDist (ETree.dissimilarity p.1 p.2) u v =
        ∑ k : Fin (ETree.hT.uniquePath u v).length,
          ETree.dissimilarity p.1 p.2
            ((ETree.hT.uniquePath u v).getVert k)
            ((ETree.hT.uniquePath u v).getVert (k + 1)) := fun p ↦ by
    rw [ETree.hT.weightedDist_eq_weight_uniquePath
      (fun _ _ hadj ↦ ETree.dissimilarity_nonneg_adj p.1 p.2 hadj),
      walk_weight_eq_sum]
  have hbigO : (fun p : ℝ × ℝ ↦
      ∑ k : Fin (ETree.hT.uniquePath u v).length,
        ETree.dissimilarity p.1 p.2
          ((ETree.hT.uniquePath u v).getVert k)
          ((ETree.hT.uniquePath u v).getVert (k + 1)))
      =O[varifoldScaleFilter k₁ k₂]
      (fun p : ℝ × ℝ ↦ ETree.edgeSupDissimilarity p.1 p.2) := by
    refine IsBigO.of_bound ((ETree.hT.uniquePath u v).length : ℝ) ?_
    filter_upwards with p
    have hnonneg_s : 0 ≤ ∑ k : Fin (ETree.hT.uniquePath u v).length,
        ETree.dissimilarity p.1 p.2
          ((ETree.hT.uniquePath u v).getVert k)
          ((ETree.hT.uniquePath u v).getVert (k + 1)) :=
      Finset.sum_nonneg fun k _ ↦
        ETree.dissimilarity_nonneg_adj p.1 p.2 ((ETree.hT.uniquePath u v).adj_getVert_succ k.2)
    rw [Real.norm_of_nonneg hnonneg_s,
      Real.norm_of_nonneg (ETree.edgeSupDissimilarity_nonneg p.1 p.2)]
    calc
      (∑ k : Fin (ETree.hT.uniquePath u v).length,
          ETree.dissimilarity p.1 p.2
            ((ETree.hT.uniquePath u v).getVert k)
            ((ETree.hT.uniquePath u v).getVert (k + 1)))
        ≤ ∑ _ : Fin (ETree.hT.uniquePath u v).length, ETree.edgeSupDissimilarity p.1 p.2 :=
          Finset.sum_le_sum fun k _ ↦ ETree.dissimilarity_le_edgeSupDissimilarity p.1 p.2
            ((ETree.hT.uniquePath u v).adj_getVert_succ k.2)
      _ = ((ETree.hT.uniquePath u v).length : ℝ) * ETree.edgeSupDissimilarity p.1 p.2 := by
          simp
  refine (hprop.trans_isBigO hbigO).congr' ?_ ?_
  · filter_upwards with p; simp only [Pi.sub_apply, hw_eq p]
  · filter_upwards with p; rfl

/-- **Asymptotic triangle inequality** (Section 4.2, Eq. 11):
$\Delta_{ik} \le \Delta_{ij} + \Delta_{jk} + o(\sup_{e \in E} \Delta(e))$
as $\sigma_x, \sigma_t \to 0$ with $\sigma_x \asymp \sigma_t$. -/
theorem asymptotic_triangle_inequality {V : Type*} {d : ℕ}
    (ETree : EmbeddedRootedTree V d) [Fintype V]
    (hA1 : ETree.SatisfiesAssumption1)
    (hA2 : ETree.SatisfiesAssumption2)
    (hA3 : ETree.SatisfiesAssumption3)
    (i j k : V) {k₁ k₂ : ℝ} (hk₁ : 0 < k₁) (hk₁₂ : k₁ ≤ k₂) :
    ∃ r : ℝ × ℝ → ℝ,
      r =o[varifoldScaleFilter k₁ k₂] (fun p : ℝ × ℝ ↦ ETree.edgeSupDissimilarity p.1 p.2) ∧
      ∀ p : ℝ × ℝ,
        ETree.dissimilarity p.1 p.2 i k ≤
          ETree.dissimilarity p.1 p.2 i j + ETree.dissimilarity p.1 p.2 j k + r p := by
  let r : ℝ × ℝ → ℝ := fun p ↦
    max 0 (ETree.dissimilarity p.1 p.2 i k -
      (ETree.dissimilarity p.1 p.2 i j + ETree.dissimilarity p.1 p.2 j k))
  refine ⟨r, ?_, fun p ↦ by
    have hle : ETree.dissimilarity p.1 p.2 i k -
        (ETree.dissimilarity p.1 p.2 i j + ETree.dissimilarity p.1 p.2 j k) ≤ r p :=
      le_max_right _ _
    linarith⟩
  have hik := ETree.dissimilarity_sub_weightedDist_isLittleO hA1 hA2 hA3 i k hk₁ hk₁₂
  have hij := ETree.dissimilarity_sub_weightedDist_isLittleO hA1 hA2 hA3 i j hk₁ hk₁₂
  have hjk := ETree.dissimilarity_sub_weightedDist_isLittleO hA1 hA2 hA3 j k hk₁ hk₁₂
  have hsum : (fun p : ℝ × ℝ ↦
      ‖ETree.dissimilarity p.1 p.2 i k - ETree.T.weightedDist (ETree.dissimilarity p.1 p.2) i k‖ +
      ‖ETree.dissimilarity p.1 p.2 i j - ETree.T.weightedDist (ETree.dissimilarity p.1 p.2) i j‖ +
      ‖ETree.dissimilarity p.1 p.2 j k - ETree.T.weightedDist (ETree.dissimilarity p.1 p.2) j k‖)
      =o[varifoldScaleFilter k₁ k₂]
      (fun p : ℝ × ℝ ↦ ETree.edgeSupDissimilarity p.1 p.2) :=
    (hik.norm_left.add hij.norm_left).add hjk.norm_left
  rw [isLittleO_iff]
  intro c hc
  have hδ : ∀ᶠ p : ℝ × ℝ in varifoldScaleFilter k₁ k₂,
      ‖‖ETree.dissimilarity p.1 p.2 i k -
          ETree.T.weightedDist (ETree.dissimilarity p.1 p.2) i k‖ +
        ‖ETree.dissimilarity p.1 p.2 i j -
          ETree.T.weightedDist (ETree.dissimilarity p.1 p.2) i j‖ +
        ‖ETree.dissimilarity p.1 p.2 j k -
          ETree.T.weightedDist (ETree.dissimilarity p.1 p.2) j k‖‖ ≤
        c * ‖ETree.edgeSupDissimilarity p.1 p.2‖ :=
    (isLittleO_iff.mp hsum) hc
  filter_upwards [hδ] with p hp
  have hr_nonneg : 0 ≤ r p := le_max_left _ _
  rw [Real.norm_of_nonneg hr_nonneg]
  have htri := weightedDist_triangle ETree.hT.connected
    (fun _ _ hadj ↦ ETree.dissimilarity_nonneg_adj p.1 p.2 hadj) i j k
  have hbound : r p ≤
      ‖ETree.dissimilarity p.1 p.2 i k -
        ETree.T.weightedDist (ETree.dissimilarity p.1 p.2) i k‖ +
      ‖ETree.dissimilarity p.1 p.2 i j -
        ETree.T.weightedDist (ETree.dissimilarity p.1 p.2) i j‖ +
      ‖ETree.dissimilarity p.1 p.2 j k -
        ETree.T.weightedDist (ETree.dissimilarity p.1 p.2) j k‖ := by
    dsimp only [r]
    rw [max_le_iff]
    refine ⟨by positivity, ?_⟩
    have h1 := le_abs_self
      (ETree.dissimilarity p.1 p.2 i k - ETree.T.weightedDist (ETree.dissimilarity p.1 p.2) i k)
    have h2 := neg_le_abs
      (ETree.dissimilarity p.1 p.2 i j - ETree.T.weightedDist (ETree.dissimilarity p.1 p.2) i j)
    have h3 := neg_le_abs
      (ETree.dissimilarity p.1 p.2 j k - ETree.T.weightedDist (ETree.dissimilarity p.1 p.2) j k)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs]
    linarith
  have hnorm_sum : ‖‖ETree.dissimilarity p.1 p.2 i k -
        ETree.T.weightedDist (ETree.dissimilarity p.1 p.2) i k‖ +
      ‖ETree.dissimilarity p.1 p.2 i j -
        ETree.T.weightedDist (ETree.dissimilarity p.1 p.2) i j‖ +
      ‖ETree.dissimilarity p.1 p.2 j k -
        ETree.T.weightedDist (ETree.dissimilarity p.1 p.2) j k‖‖ =
      ‖ETree.dissimilarity p.1 p.2 i k - ETree.T.weightedDist (ETree.dissimilarity p.1 p.2) i k‖ +
      ‖ETree.dissimilarity p.1 p.2 i j - ETree.T.weightedDist (ETree.dissimilarity p.1 p.2) i j‖ +
      ‖ETree.dissimilarity p.1 p.2 j k - ETree.T.weightedDist (ETree.dissimilarity p.1 p.2) j k‖ :=
    Real.norm_of_nonneg (by positivity)
  rw [hnorm_sum] at hp
  exact hbound.trans hp

/-- **Asymptotic four-points condition** (Section 4.2, Eq. 12):
$\Delta_{ik} + \Delta_{jl} \le \max(\Delta_{ij} + \Delta_{kl}, \Delta_{jk} + \Delta_{li})
+ o(\sup_{e \in E} \Delta_e)$
as $\sigma_x, \sigma_t \to 0$ with $\sigma_x \asymp \sigma_t$. -/
theorem asymptotic_four_points_condition {V : Type*} {d : ℕ}
    (ETree : EmbeddedRootedTree V d) [Fintype V]
    (hA1 : ETree.SatisfiesAssumption1)
    (hA2 : ETree.SatisfiesAssumption2)
    (hA3 : ETree.SatisfiesAssumption3)
    (i j k l : V) {k₁ k₂ : ℝ} (hk₁ : 0 < k₁) (hk₁₂ : k₁ ≤ k₂) :
    ∃ r : ℝ × ℝ → ℝ,
      r =o[varifoldScaleFilter k₁ k₂] (fun p : ℝ × ℝ ↦ ETree.edgeSupDissimilarity p.1 p.2) ∧
      ∀ p : ℝ × ℝ,
        ETree.dissimilarity p.1 p.2 i k + ETree.dissimilarity p.1 p.2 j l ≤
          max (ETree.dissimilarity p.1 p.2 i j + ETree.dissimilarity p.1 p.2 k l)
              (ETree.dissimilarity p.1 p.2 j k + ETree.dissimilarity p.1 p.2 l i) + r p := by
  classical
  let r : ℝ × ℝ → ℝ := fun p ↦
    max 0 ((ETree.dissimilarity p.1 p.2 i k + ETree.dissimilarity p.1 p.2 j l) -
      max (ETree.dissimilarity p.1 p.2 i j + ETree.dissimilarity p.1 p.2 k l)
          (ETree.dissimilarity p.1 p.2 j k + ETree.dissimilarity p.1 p.2 l i))
  refine ⟨r, ?_, fun p ↦ by
    have hle : (ETree.dissimilarity p.1 p.2 i k + ETree.dissimilarity p.1 p.2 j l) -
        max (ETree.dissimilarity p.1 p.2 i j + ETree.dissimilarity p.1 p.2 k l)
            (ETree.dissimilarity p.1 p.2 j k + ETree.dissimilarity p.1 p.2 l i) ≤ r p :=
      le_max_right _ _
    linarith⟩
  have hik := ETree.dissimilarity_sub_weightedDist_isLittleO hA1 hA2 hA3 i k hk₁ hk₁₂
  have hjl := ETree.dissimilarity_sub_weightedDist_isLittleO hA1 hA2 hA3 j l hk₁ hk₁₂
  have hij := ETree.dissimilarity_sub_weightedDist_isLittleO hA1 hA2 hA3 i j hk₁ hk₁₂
  have hkl := ETree.dissimilarity_sub_weightedDist_isLittleO hA1 hA2 hA3 k l hk₁ hk₁₂
  have hjk := ETree.dissimilarity_sub_weightedDist_isLittleO hA1 hA2 hA3 j k hk₁ hk₁₂
  have hli := ETree.dissimilarity_sub_weightedDist_isLittleO hA1 hA2 hA3 l i hk₁ hk₁₂
  let errSum : ℝ × ℝ → ℝ := fun p ↦
    ‖ETree.dissimilarity p.1 p.2 i k - ETree.T.weightedDist (ETree.dissimilarity p.1 p.2) i k‖ +
    ‖ETree.dissimilarity p.1 p.2 j l - ETree.T.weightedDist (ETree.dissimilarity p.1 p.2) j l‖ +
    ‖ETree.dissimilarity p.1 p.2 i j - ETree.T.weightedDist (ETree.dissimilarity p.1 p.2) i j‖ +
    ‖ETree.dissimilarity p.1 p.2 k l - ETree.T.weightedDist (ETree.dissimilarity p.1 p.2) k l‖ +
    ‖ETree.dissimilarity p.1 p.2 j k - ETree.T.weightedDist (ETree.dissimilarity p.1 p.2) j k‖ +
    ‖ETree.dissimilarity p.1 p.2 l i - ETree.T.weightedDist (ETree.dissimilarity p.1 p.2) l i‖
  have hsum : errSum =o[varifoldScaleFilter k₁ k₂]
      (fun p : ℝ × ℝ ↦ ETree.edgeSupDissimilarity p.1 p.2) :=
    ((((hik.norm_left.add hjl.norm_left).add hij.norm_left).add hkl.norm_left).add
      hjk.norm_left).add hli.norm_left
  rw [isLittleO_iff]
  intro c hc
  have hδ : ∀ᶠ p : ℝ × ℝ in varifoldScaleFilter k₁ k₂,
      ‖errSum p‖ ≤ c * ‖ETree.edgeSupDissimilarity p.1 p.2‖ :=
    (isLittleO_iff.mp hsum) hc
  filter_upwards [hδ] with p hp
  have hr_nonneg : 0 ≤ r p := le_max_left _ _
  rw [Real.norm_of_nonneg hr_nonneg]
  let wAdj : V → V → ℝ := fun a b ↦
    if ETree.T.Adj a b then ETree.dissimilarity p.1 p.2 a b else 0
  have hwAdj_nn : ∀ ⦃a b : V⦄, ETree.T.Adj a b → 0 ≤ wAdj a b := fun a b hadj ↦ by
    simp [wAdj, hadj, ETree.dissimilarity_nonneg_adj p.1 p.2 hadj]
  have hwAdj_symm : ∀ a b : V, wAdj a b = wAdj b a := fun a b ↦ by
    by_cases hadj : ETree.T.Adj a b
    · have hadj' : ETree.T.Adj b a := hadj.symm
      simp only [wAdj, hadj, hadj', ↓reduceIte, ETree.dissimilarity_adj p.1 p.2 hadj,
        ETree.dissimilarity_adj p.1 p.2 hadj']
      rw [ETree.undirectedEdgeCurve_symm]
    · have hadj' : ¬ ETree.T.Adj b a := fun h ↦ hadj h.symm
      simp only [wAdj, hadj, hadj', ↓reduceIte]
  have hwalk_eq : ∀ {a b : V} (q : ETree.T.Walk a b),
      q.weight wAdj = q.weight (ETree.dissimilarity p.1 p.2) := by
    intro a b q
    induction q with
    | nil => rfl
    | cons hadj q ih =>
        simp [Walk.weight_cons, wAdj, hadj, ih]
  have hw_dist_eq : ∀ a b : V,
      ETree.T.weightedDist wAdj a b = ETree.T.weightedDist (ETree.dissimilarity p.1 p.2) a b :=
    fun a b ↦ by
      rw [ETree.hT.weightedDist_eq_weight_uniquePath hwAdj_nn,
        ETree.hT.weightedDist_eq_weight_uniquePath
          (fun _ _ hadj ↦ ETree.dissimilarity_nonneg_adj p.1 p.2 hadj),
        hwalk_eq]
  have hfour := ETree.hT.weightedDist_four_point hwAdj_nn hwAdj_symm i k j l
  rw [ETree.T.weightedDist_symm hwAdj_symm i l,
    ETree.T.weightedDist_symm hwAdj_symm k j,
    hw_dist_eq i k, hw_dist_eq j l, hw_dist_eq i j, hw_dist_eq k l,
    hw_dist_eq j k, hw_dist_eq l i] at hfour
  have hbound : r p ≤ errSum p := by
    dsimp only [r, errSum]
    rw [max_le_iff]
    refine ⟨by positivity, ?_⟩
    have h1 := le_abs_self
      (ETree.dissimilarity p.1 p.2 i k - ETree.T.weightedDist (ETree.dissimilarity p.1 p.2) i k)
    have h2 := le_abs_self
      (ETree.dissimilarity p.1 p.2 j l - ETree.T.weightedDist (ETree.dissimilarity p.1 p.2) j l)
    have h3 := neg_le_abs
      (ETree.dissimilarity p.1 p.2 i j - ETree.T.weightedDist (ETree.dissimilarity p.1 p.2) i j)
    have h4 := neg_le_abs
      (ETree.dissimilarity p.1 p.2 k l - ETree.T.weightedDist (ETree.dissimilarity p.1 p.2) k l)
    have h5 := neg_le_abs
      (ETree.dissimilarity p.1 p.2 j k - ETree.T.weightedDist (ETree.dissimilarity p.1 p.2) j k)
    have h6 := neg_le_abs
      (ETree.dissimilarity p.1 p.2 l i - ETree.T.weightedDist (ETree.dissimilarity p.1 p.2) l i)
    simp only [Real.norm_eq_abs]
    rcases le_max_iff.mp hfour with hleft | hright
    · have hmax_l :
          ETree.dissimilarity p.1 p.2 i j + ETree.dissimilarity p.1 p.2 k l ≤
            max (ETree.dissimilarity p.1 p.2 i j + ETree.dissimilarity p.1 p.2 k l)
                (ETree.dissimilarity p.1 p.2 j k + ETree.dissimilarity p.1 p.2 l i) :=
        le_max_left _ _
      linarith [abs_nonneg
        (ETree.dissimilarity p.1 p.2 j k - ETree.T.weightedDist (ETree.dissimilarity p.1 p.2) j k),
        abs_nonneg
        (ETree.dissimilarity p.1 p.2 l i - ETree.T.weightedDist (ETree.dissimilarity p.1 p.2) l i)]
    · have hmax_r :
          ETree.dissimilarity p.1 p.2 j k + ETree.dissimilarity p.1 p.2 l i ≤
            max (ETree.dissimilarity p.1 p.2 i j + ETree.dissimilarity p.1 p.2 k l)
                (ETree.dissimilarity p.1 p.2 j k + ETree.dissimilarity p.1 p.2 l i) :=
        le_max_right _ _
      linarith [abs_nonneg
        (ETree.dissimilarity p.1 p.2 i j - ETree.T.weightedDist (ETree.dissimilarity p.1 p.2) i j),
        abs_nonneg
        (ETree.dissimilarity p.1 p.2 k l - ETree.T.weightedDist (ETree.dissimilarity p.1 p.2) k l)]
  have hnorm_err : ‖errSum p‖ = errSum p := Real.norm_of_nonneg (by dsimp [errSum]; positivity)
  rw [hnorm_err] at hp
  exact hbound.trans hp

end MainTheorems

end EmbeddedRootedTree

section IntendedDomainWitnesses

/-- Helper constructor for points in the Euclidean plane $\mathbb{R}^2$. -/
noncomputable def planePt (x y : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 ↦ ℝ)).symm ![x, y]

private lemma planePt_apply_zero (x y : ℝ) : planePt x y 0 = x := rfl

private lemma planePt_apply_one (x y : ℝ) : planePt x y 1 = y := rfl

private lemma planePt_sub (x₁ y₁ x₂ y₂ : ℝ) :
    planePt x₁ y₁ - planePt x₂ y₂ = planePt (x₁ - x₂) (y₁ - y₂) := by
  ext i
  fin_cases i <;> rfl

private lemma norm_planePt_sq (x y : ℝ) : ‖planePt x y‖ ^ 2 = x ^ 2 + y ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity), Fin.sum_univ_two]
  simp [planePt_apply_zero, planePt_apply_one]

private lemma norm_planePt (x y : ℝ) : ‖planePt x y‖ = √(x ^ 2 + y ^ 2) := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
  simp [planePt_apply_zero, planePt_apply_one]

private lemma hasDerivAt_planePt {x y dx dy : ℝ → ℝ} {t : ℝ}
    (hx : HasDerivAt x (dx t) t) (hy : HasDerivAt y (dy t) t) :
    HasDerivAt (fun s ↦ planePt (x s) (y s)) (planePt (dx t) (dy t)) t := by
  have hpi : HasDerivAt (fun s ↦ (![x s, y s] : Fin 2 → ℝ)) ![dx t, dy t] t := by
    rw [hasDerivAt_pi]
    intro i
    fin_cases i
    · exact hx
    · exact hy
  exact (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 ↦ ℝ)).symm.hasFDerivAt.comp_hasDerivAt t hpi

/-- Construct a unit-speed regular plane curve $t \mapsto (x(t), y(t))$ on $[0, b]$ ($b > 0$)
from $C^2$ coordinate functions with $x'(t)^2 + y'(t)^2 = 1$. -/
noncomputable def mkUnitPlaneCurve (b : ℝ) (hb : 0 < b) (x y dx dy : ℝ → ℝ)
    (hxC2 : ContDiff ℝ 2 x) (hyC2 : ContDiff ℝ 2 y)
    (hx : ∀ t, HasDerivAt x (dx t) t) (hy : ∀ t, HasDerivAt y (dy t) t)
    (hunit : ∀ t, dx t ^ 2 + dy t ^ 2 = 1) :
    RegularCurve (EuclideanSpace ℝ (Fin 2)) where
  a := 0
  b := b
  hab := hb
  toFun := fun t ↦ planePt (x t) (y t)
  contDiffOn := by
    have hpi : ContDiff ℝ 2 (fun t ↦ (![x t, y t] : Fin 2 → ℝ)) := by
      rw [contDiff_pi]
      intro i
      fin_cases i
      · exact hxC2
      · exact hyC2
    exact ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 ↦ ℝ)).symm.contDiff.comp hpi).contDiffOn
  regular := by
    intro t ht hzero
    have hd : derivWithin (fun s ↦ planePt (x s) (y s)) (Icc 0 b) t = planePt (dx t) (dy t) :=
      (hasDerivAt_planePt (hx t) (hy t)).hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc hb t ht)
    rw [hd] at hzero
    have hnorm : ‖planePt (dx t) (dy t)‖ ^ 2 = 0 := by rw [hzero]; simp
    rw [norm_planePt_sq, hunit t] at hnorm
    norm_num at hnorm

private lemma mkUnitPlaneCurve_unitSpeed {b : ℝ} {hb : 0 < b} {x y dx dy : ℝ → ℝ}
    {hxC2 : ContDiff ℝ 2 x} {hyC2 : ContDiff ℝ 2 y}
    {hx : ∀ t, HasDerivAt x (dx t) t} {hy : ∀ t, HasDerivAt y (dy t) t}
    {hunit : ∀ t, dx t ^ 2 + dy t ^ 2 = 1} :
    (mkUnitPlaneCurve b hb x y dx dy hxC2 hyC2 hx hy hunit).IsUnitSpeed := by
  refine ⟨rfl, fun t ht ↦ ?_⟩
  have hd : (mkUnitPlaneCurve b hb x y dx dy hxC2 hyC2 hx hy hunit).velocity t =
      planePt (dx t) (dy t) :=
    (hasDerivAt_planePt (hx t) (hy t)).hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc hb t ht)
  rw [RegularCurve.speed_def, hd, norm_planePt, hunit t, Real.sqrt_one]

private lemma mkUnitPlaneCurve_unitTangent {b : ℝ} {hb : 0 < b} {x y dx dy : ℝ → ℝ}
    {hxC2 : ContDiff ℝ 2 x} {hyC2 : ContDiff ℝ 2 y}
    {hx : ∀ t, HasDerivAt x (dx t) t} {hy : ∀ t, HasDerivAt y (dy t) t}
    {hunit : ∀ t, dx t ^ 2 + dy t ^ 2 = 1} {t : ℝ} (ht : t ∈ Icc 0 b) :
    (mkUnitPlaneCurve b hb x y dx dy hxC2 hyC2 hx hy hunit).unitTangent t =
      planePt (dx t) (dy t) := by
  have hu : (mkUnitPlaneCurve b hb x y dx dy hxC2 hyC2 hx hy hunit).IsUnitSpeed :=
    mkUnitPlaneCurve_unitSpeed
  rw [hu.unitTangent_eq_velocity ht]
  exact (hasDerivAt_planePt (hx t) (hy t)).hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc hb t ht)

/-- Upper circular-arc branch $\gamma_1(s) = (\sin s, 1 - \cos s)$ on $[0, \pi / 4]$. -/
noncomputable def upperBranchCurve : RegularCurve (EuclideanSpace ℝ (Fin 2)) :=
  mkUnitPlaneCurve (π / 4) (by positivity)
    (fun s ↦ Real.sin s) (fun s ↦ 1 - Real.cos s)
    (fun s ↦ Real.cos s) (fun s ↦ Real.sin s)
    Real.contDiff_sin ((contDiff_const : ContDiff ℝ 2 (fun _ : ℝ ↦ (1 : ℝ))).sub Real.contDiff_cos)
    Real.hasDerivAt_sin
    (fun s ↦ by
      have hd : HasDerivAt (fun t : ℝ ↦ (1 : ℝ) - Real.cos t) (0 - -Real.sin s) s :=
        (hasDerivAt_const s (1 : ℝ)).sub (Real.hasDerivAt_cos s)
      simpa using hd)
    (fun s ↦ Real.cos_sq_add_sin_sq s)

/-- Lower circular-arc branch $\gamma_2(u) = (\sin u, -(1 - \cos u))$ on $[0, \pi / 4]$. -/
noncomputable def lowerBranchCurve : RegularCurve (EuclideanSpace ℝ (Fin 2)) :=
  mkUnitPlaneCurve (π / 4) (by positivity)
    (fun u ↦ Real.sin u) (fun u ↦ -(1 - Real.cos u))
    (fun u ↦ Real.cos u) (fun u ↦ -Real.sin u)
    Real.contDiff_sin
    ((contDiff_const : ContDiff ℝ 2 (fun _ : ℝ ↦ (1 : ℝ))).sub Real.contDiff_cos).neg
    Real.hasDerivAt_sin
    (fun u ↦ by
      have hd : HasDerivAt (fun t : ℝ ↦ -((1 : ℝ) - Real.cos t)) (-(0 - -Real.sin u)) u :=
        ((hasDerivAt_const u (1 : ℝ)).sub (Real.hasDerivAt_cos u)).neg
      simpa using hd)
    (fun u ↦ by rw [neg_sq]; exact Real.cos_sq_add_sin_sq u)

/-- Rooted tree graph on `Fin 3` with root `0` and two child branches `0 — 1` and `0 — 2`. -/
def bifurcatingGraph : SimpleGraph (Fin 3) where
  Adj u v := (u = 0 ∧ (v = 1 ∨ v = 2)) ∨ ((u = 1 ∨ u = 2) ∧ v = 0)
  symm := ⟨fun _ _ h ↦ by tauto⟩
  loopless := ⟨fun u h ↦ by fin_cases u <;> simp at h⟩

instance instDecidableRelBifurcatingGraph : DecidableRel bifurcatingGraph.Adj := fun u v ↦ by
  unfold bifurcatingGraph; infer_instance

/-- `bifurcatingGraph` is a tree. -/
theorem bifurcatingGraph_isTree : bifurcatingGraph.IsTree := by
  rw [isTree_iff]
  refine ⟨?_, ?_⟩
  · rw [connected_iff_exists_forall_reachable]
    refine ⟨0, fun v ↦ ?_⟩
    fin_cases v
    · exact Reachable.refl 0
    · exact Adj.reachable (by decide)
    · exact Adj.reachable (by decide)
  · intro u p hp
    have h1 : 3 ≤ p.length := hp.three_le_length
    have h2 : p.edges.length ≤ bifurcatingGraph.edgeFinset.card := by
      rw [← List.toFinset_card_of_nodup hp.edges_nodup]
      exact Finset.card_le_card fun e he ↦
        SimpleGraph.mem_edgeFinset.mpr (Walk.edges_subset_edgeSet p (List.mem_toFinset.mp he))
    rw [Walk.length_edges] at h2
    have h3 : bifurcatingGraph.edgeFinset.card = 2 := by decide
    omega

private lemma bifurcatingGraph_isChild_iff {u v : Fin 3} :
    bifurcatingGraph_isTree.IsChild 0 u v ↔ u = 0 ∧ (v = 1 ∨ v = 2) := by
  constructor
  · intro h
    have hv0 : v ≠ 0 := h.ne_root
    have hadj : bifurcatingGraph.Adj u v := h.adj
    fin_cases u <;> fin_cases v <;> simp_all [bifurcatingGraph]
  · rintro ⟨rfl, hv⟩
    rw [IsTree.isChild_def]
    refine ⟨by rcases hv with rfl | rfl <;> decide, ?_⟩
    rw [IsTree.isAncestor_def]
    exact Walk.start_mem_support _

/-- A concrete bifurcating rooted tree on $V = \mathrm{Fin}\,3$ in $\mathbb{R}^2$ (root $0$ with
two symmetric circular-arc branches $0 \to 1$ and $0 \to 2$) satisfying both Assumption 2 and
Assumption 3 (`SatisfiesAssumption2`, `SatisfiesAssumption3`). -/
noncomputable def bifurcatingTreeWitness : EmbeddedRootedTree (Fin 3) 2 where
  T := bifurcatingGraph
  hT := bifurcatingGraph_isTree
  r := 0
  vertexPos v := match v with
    | 0 => planePt 0 0
    | 1 => planePt (Real.sin (π / 4)) (1 - Real.cos (π / 4))
    | 2 => planePt (Real.sin (π / 4)) (-(1 - Real.cos (π / 4)))
  vertexInj := by
    have hsqrt2_sq : (√2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hsqrt2_pos : 0 < √2 := Real.sqrt_pos.mpr (by norm_num)
    intro u v huv
    fin_cases u <;> fin_cases v
    · rfl
    · have h1 := congrArg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 1) huv
      simp [planePt_apply_one] at h1; nlinarith
    · have h1 := congrArg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 1) huv
      simp [planePt_apply_one] at h1; nlinarith
    · have h1 := congrArg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 1) huv
      simp [planePt_apply_one] at h1; nlinarith
    · rfl
    · have h1 := congrArg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 1) huv
      simp [planePt_apply_one] at h1; nlinarith
    · have h1 := congrArg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 1) huv
      simp [planePt_apply_one] at h1; nlinarith
    · have h1 := congrArg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 1) huv
      simp [planePt_apply_one] at h1; nlinarith
    · rfl
  edgeCurve {_ v} _ := if v = 1 then upperBranchCurve else lowerBranchCurve
  edgeUnitSpeed {_ v} _ := by
    by_cases hv : v = 1
    · simp only [hv, ↓reduceIte]
      exact mkUnitPlaneCurve_unitSpeed
    · simp only [hv, ↓reduceIte]
      exact mkUnitPlaneCurve_unitSpeed
  edgeStart {u v} h := by
    obtain ⟨rfl, hv⟩ := bifurcatingGraph_isChild_iff.mp h
    rw [RegularCurve.startPt_def]
    rcases hv with rfl | rfl <;>
      simp [upperBranchCurve, lowerBranchCurve, mkUnitPlaneCurve]
  edgeEnd {u v} h := by
    obtain ⟨rfl, hv⟩ := bifurcatingGraph_isChild_iff.mp h
    rw [RegularCurve.endPt_def]
    rcases hv with rfl | rfl <;>
      simp [upperBranchCurve, lowerBranchCurve, mkUnitPlaneCurve]
  edgeDisjointOfNotAdj := by
    intro u₁ v₁ u₂ v₂ h₁ h₂ h11 _ _ _
    obtain ⟨rfl, _⟩ := bifurcatingGraph_isChild_iff.mp h₁
    obtain ⟨rfl, _⟩ := bifurcatingGraph_isChild_iff.mp h₂
    exact absurd rfl h11

/-- `bifurcatingTreeWitness` satisfies **Assumption 2** (`SatisfiesAssumption2`). -/
theorem bifurcatingTreeWitness_assumption2 : bifurcatingTreeWitness.SatisfiesAssumption2 := by
  intro i j k h₁ h₂ hjk s hs s' hs' u hu u' hu' hle
  obtain ⟨rfl, hj⟩ := bifurcatingGraph_isChild_iff.mp h₁
  obtain ⟨_, hk⟩ := bifurcatingGraph_isChild_iff.mp h₂
  have hnorm_symm : ∀ a b : ℝ, a ∈ Icc (0 : ℝ) (π / 4) → b ∈ Icc (0 : ℝ) (π / 4) →
      ‖upperBranchCurve.unitTangent a - lowerBranchCurve.unitTangent b‖ =
        2 * Real.sin ((a + b) / 2) := by
    intro a b ha hb
    have htan1 : upperBranchCurve.unitTangent a = planePt (Real.cos a) (Real.sin a) := by
      rw [upperBranchCurve]; exact mkUnitPlaneCurve_unitTangent ha
    have htan2 : lowerBranchCurve.unitTangent b = planePt (Real.cos b) (-Real.sin b) := by
      rw [lowerBranchCurve]; exact mkUnitPlaneCurve_unitTangent hb
    rw [htan1, htan2, planePt_sub, norm_planePt]
    have htrig : (Real.cos a - Real.cos b) ^ 2 + (Real.sin a - -Real.sin b) ^ 2 =
        (2 * Real.sin ((a + b) / 2)) ^ 2 := by
      have hcos_add : Real.cos (a + b) = Real.cos a * Real.cos b - Real.sin a * Real.sin b :=
        Real.cos_add a b
      have hcos_half : Real.cos (a + b) = 1 - 2 * Real.sin ((a + b) / 2) ^ 2 := by
        have h2 := Real.cos_two_mul ((a + b) / 2)
        have hsin2 := Real.sin_sq_add_cos_sq ((a + b) / 2)
        have harg : 2 * ((a + b) / 2) = a + b := by ring
        rw [harg] at h2
        linarith
      nlinarith [Real.sin_sq_add_cos_sq a, Real.sin_sq_add_cos_sq b]
    rw [htrig, Real.sqrt_sq (by
      have hsin_nn : 0 ≤ Real.sin ((a + b) / 2) :=
        Real.sin_nonneg_of_nonneg_of_le_pi (x := (a + b) / 2) (by linarith [ha.1, hb.1])
          (by linarith [ha.2, hb.2, Real.pi_pos])
      positivity)]
  rcases hj with rfl | rfl <;> rcases hk with rfl | rfl
  · exact absurd rfl hjk
  · have hb1 : (bifurcatingTreeWitness.edgeCurve h₁).b = π / 4 := rfl
    have hb2 : (bifurcatingTreeWitness.edgeCurve h₂).b = π / 4 := rfl
    rw [hb1] at hs hs'; rw [hb2] at hu hu'
    change ‖upperBranchCurve.unitTangent s - lowerBranchCurve.unitTangent u‖ ≤
      ‖upperBranchCurve.unitTangent s' - lowerBranchCurve.unitTangent u'‖
    rw [hnorm_symm s u hs hu, hnorm_symm s' u' hs' hu']
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    exact Real.sin_le_sin_of_le_of_le_pi_div_two
      (by linarith [hs.1, hu.1, Real.pi_pos])
      (by linarith [hs'.2, hu'.2, Real.pi_pos]) (by linarith)
  · have hb1 : (bifurcatingTreeWitness.edgeCurve h₁).b = π / 4 := rfl
    have hb2 : (bifurcatingTreeWitness.edgeCurve h₂).b = π / 4 := rfl
    rw [hb1] at hs hs'; rw [hb2] at hu hu'
    change ‖lowerBranchCurve.unitTangent s - upperBranchCurve.unitTangent u‖ ≤
      ‖lowerBranchCurve.unitTangent s' - upperBranchCurve.unitTangent u'‖
    rw [norm_sub_rev (lowerBranchCurve.unitTangent s),
      norm_sub_rev (lowerBranchCurve.unitTangent s'),
      hnorm_symm u s hu hs, hnorm_symm u' s' hu' hs']
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    exact Real.sin_le_sin_of_le_of_le_pi_div_two
      (by linarith [hs.1, hu.1, Real.pi_pos])
      (by linarith [hs'.2, hu'.2, Real.pi_pos]) (by linarith)
  · exact absurd rfl hjk

/-- `bifurcatingTreeWitness` satisfies **Assumption 3** (`SatisfiesAssumption3`) with exponent
$a = 3 / 2 \in (0, 2)$. -/
theorem bifurcatingTreeWitness_assumption3 : bifurcatingTreeWitness.SatisfiesAssumption3 := by
  intro i j k h₁ h₂ hjk
  obtain ⟨rfl, hj⟩ := bifurcatingGraph_isChild_iff.mp h₁
  obtain ⟨_, hk⟩ := bifurcatingGraph_isChild_iff.mp h₂
  have hsingle : ∀ a : ℝ, a ∈ Icc (0 : ℝ) (π / 4) →
      planePt (Real.sin a) (1 - Real.cos a) ∈ Metric.ball (planePt 0 0) (1 / 8) →
      a ^ (3 / 2 : ℝ) ≤ 2 * Real.sin (a / 2) := by
    intro a ha hball
    rw [Metric.mem_ball, dist_eq_norm, planePt_sub, sub_zero, sub_zero, norm_planePt] at hball
    have hchord : Real.sin a ^ 2 + (1 - Real.cos a) ^ 2 = (2 * Real.sin (a / 2)) ^ 2 := by
      have hcos_half : Real.cos a = 1 - 2 * Real.sin (a / 2) ^ 2 := by
        have h2 := Real.cos_two_mul (a / 2)
        have hsin2 := Real.sin_sq_add_cos_sq (a / 2)
        have harg : 2 * (a / 2) = a := by ring
        rw [harg] at h2
        linarith
      nlinarith [Real.sin_sq_add_cos_sq a]
    have hsin_nn : 0 ≤ Real.sin (a / 2) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (x := a / 2) (by linarith [ha.1])
        (by linarith [ha.2, Real.pi_pos])
    rw [hchord, Real.sqrt_sq (by positivity)] at hball
    have hjordan : 2 / π * (a / 2) ≤ Real.sin (a / 2) :=
      Real.mul_le_sin (x := a / 2) (by linarith [ha.1]) (by linarith [ha.2, Real.pi_pos])
    have ha_small : a < 1 / 4 := by
      have hpi_lt : π < 4 := Real.pi_lt_four
      have hpi_pos : 0 < π := Real.pi_pos
      have h1 : a / π < 1 / 16 := by
        have heq : a / π = 2 / π * (a / 2) := by ring
        linarith
      have h2 : a < 1 / 16 * π := (div_lt_iff₀ hpi_pos).mp h1
      linarith
    have ha_sqrt : a ^ (1 / 2 : ℝ) ≤ 2 / π := by
      have hpi_lt : π < 4 := Real.pi_lt_four
      have hpi_pos : 0 < π := Real.pi_pos
      have h1 : a ^ (1 / 2 : ℝ) ≤ (1 / 4 : ℝ) ^ (1 / 2 : ℝ) :=
        Real.rpow_le_rpow ha.1 ha_small.le (by norm_num)
      have h2 : (1 / 4 : ℝ) ^ (1 / 2 : ℝ) = 1 / 2 := by
        rw [← Real.sqrt_eq_rpow]
        have h4 : (1 / 4 : ℝ) = (1 / 2 : ℝ) ^ 2 := by norm_num
        rw [h4, Real.sqrt_sq (by norm_num)]
      have h3 : (1 / 2 : ℝ) ≤ 2 / π := by
        rw [div_le_div_iff₀ (by norm_num) hpi_pos]
        linarith
      linarith
    have ha_pow : a ^ (3 / 2 : ℝ) = a * a ^ (1 / 2 : ℝ) := by
      conv_lhs => rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num]
      rw [Real.rpow_add_of_nonneg ha.1 (by norm_num) (by norm_num), Real.rpow_one]
    calc
      a ^ (3 / 2 : ℝ) = a * a ^ (1 / 2 : ℝ) := ha_pow
      _ ≤ a * (2 / π) := mul_le_mul_of_nonneg_left ha_sqrt ha.1
      _ = 2 * (2 / π * (a / 2)) := by ring
      _ ≤ 2 * Real.sin (a / 2) := mul_le_mul_of_nonneg_left hjordan (by norm_num)
  have htan_up : ∀ s ∈ Icc (0 : ℝ) (π / 4),
      ‖upperBranchCurve.unitTangent s - upperBranchCurve.unitTangent 0‖ =
        2 * Real.sin (s / 2) := by
    intro s hs
    have htan_s : upperBranchCurve.unitTangent s = planePt (Real.cos s) (Real.sin s) := by
      rw [upperBranchCurve]; exact mkUnitPlaneCurve_unitTangent hs
    have htan_0 : upperBranchCurve.unitTangent 0 = planePt (Real.cos 0) (Real.sin 0) := by
      rw [upperBranchCurve]
      exact mkUnitPlaneCurve_unitTangent ⟨le_rfl, by positivity⟩
    rw [htan_s, htan_0, Real.cos_zero, Real.sin_zero, planePt_sub, sub_zero, norm_planePt]
    have htrig : (Real.cos s - 1) ^ 2 + Real.sin s ^ 2 = (2 * Real.sin (s / 2)) ^ 2 := by
      have hcos_half : Real.cos s = 1 - 2 * Real.sin (s / 2) ^ 2 := by
        have h2 := Real.cos_two_mul (s / 2)
        have hsin2 := Real.sin_sq_add_cos_sq (s / 2)
        have harg : 2 * (s / 2) = s := by ring
        rw [harg] at h2
        linarith
      nlinarith [Real.sin_sq_add_cos_sq s]
    have hsin_nn : 0 ≤ Real.sin (s / 2) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (x := s / 2) (by linarith [hs.1])
        (by linarith [hs.2, Real.pi_pos])
    rw [htrig, Real.sqrt_sq (by positivity)]
  have htan_lo : ∀ u ∈ Icc (0 : ℝ) (π / 4),
      ‖lowerBranchCurve.unitTangent u - lowerBranchCurve.unitTangent 0‖ =
        2 * Real.sin (u / 2) := by
    intro u hu
    have htan_u : lowerBranchCurve.unitTangent u = planePt (Real.cos u) (-Real.sin u) := by
      rw [lowerBranchCurve]; exact mkUnitPlaneCurve_unitTangent hu
    have htan_0 : lowerBranchCurve.unitTangent 0 = planePt (Real.cos 0) (-Real.sin 0) := by
      rw [lowerBranchCurve]
      exact mkUnitPlaneCurve_unitTangent ⟨le_rfl, by positivity⟩
    rw [htan_u, htan_0, Real.cos_zero, Real.sin_zero, neg_zero, planePt_sub, sub_zero,
      norm_planePt]
    have htrig : (Real.cos u - 1) ^ 2 + (-Real.sin u) ^ 2 = (2 * Real.sin (u / 2)) ^ 2 := by
      have hcos_half : Real.cos u = 1 - 2 * Real.sin (u / 2) ^ 2 := by
        have h2 := Real.cos_two_mul (u / 2)
        have hsin2 := Real.sin_sq_add_cos_sq (u / 2)
        have harg : 2 * (u / 2) = u := by ring
        rw [harg] at h2
        linarith
      nlinarith [Real.sin_sq_add_cos_sq u]
    have hsin_nn : 0 ≤ Real.sin (u / 2) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (x := u / 2) (by linarith [hu.1])
        (by linarith [hu.2, Real.pi_pos])
    rw [htrig, Real.sqrt_sq (by positivity)]
  have hball_symm : ∀ u : ℝ,
      planePt (Real.sin u) (-(1 - Real.cos u)) ∈ Metric.ball (planePt 0 0) (1 / 8) →
      planePt (Real.sin u) (1 - Real.cos u) ∈ Metric.ball (planePt 0 0) (1 / 8) := by
    intro u hu
    rw [Metric.mem_ball, dist_eq_norm, planePt_sub, sub_zero, sub_zero, norm_planePt] at hu ⊢
    have hsq : Real.sin u ^ 2 + (1 - Real.cos u) ^ 2 =
        Real.sin u ^ 2 + (-(1 - Real.cos u)) ^ 2 := by
      ring
    rwa [hsq]
  rcases hj with rfl | rfl <;> rcases hk with rfl | rfl
  · exact absurd rfl hjk
  · refine ⟨Metric.ball (planePt 0 0) (1 / 8), Metric.ball_mem_nhds _ (by norm_num),
      3 / 2, by norm_num, by norm_num, ?_, ?_⟩
    · intro s hs hmem
      change s ^ (3 / 2 : ℝ) ≤ ‖upperBranchCurve.unitTangent s - upperBranchCurve.unitTangent 0‖
      rw [htan_up s hs]
      exact hsingle s hs hmem
    · intro u hu hmem
      change u ^ (3 / 2 : ℝ) ≤ ‖lowerBranchCurve.unitTangent u - lowerBranchCurve.unitTangent 0‖
      rw [htan_lo u hu]
      exact hsingle u hu (hball_symm u hmem)
  · refine ⟨Metric.ball (planePt 0 0) (1 / 8), Metric.ball_mem_nhds _ (by norm_num),
      3 / 2, by norm_num, by norm_num, ?_, ?_⟩
    · intro s hs hmem
      change s ^ (3 / 2 : ℝ) ≤ ‖lowerBranchCurve.unitTangent s - lowerBranchCurve.unitTangent 0‖
      rw [htan_lo s hs]
      exact hsingle s hs (hball_symm s hmem)
    · intro u hu hmem
      change u ^ (3 / 2 : ℝ) ≤ ‖upperBranchCurve.unitTangent u - upperBranchCurve.unitTangent 0‖
      rw [htan_up u hu]
      exact hsingle u hu hmem
  · exact absurd rfl hjk

/-- First collinear segment $s \mapsto (s, 0)$ on $[0, 1]$. -/
noncomputable def collinearSegOne : RegularCurve (EuclideanSpace ℝ (Fin 2)) :=
  mkUnitPlaneCurve 1 zero_lt_one (fun s ↦ s) (fun _ ↦ 0) (fun _ ↦ 1) (fun _ ↦ 0)
    contDiff_id contDiff_const (fun s ↦ hasDerivAt_id s) (fun u ↦ hasDerivAt_const u (0 : ℝ))
    (fun _ ↦ by norm_num)

/-- Second collinear segment $u \mapsto (1 + u, 0)$ on $[0, 1]$. -/
noncomputable def collinearSegTwo : RegularCurve (EuclideanSpace ℝ (Fin 2)) :=
  mkUnitPlaneCurve 1 zero_lt_one (fun u ↦ 1 + u) (fun _ ↦ 0) (fun _ ↦ 1) (fun _ ↦ 0)
    ((contDiff_const : ContDiff ℝ 2 (fun _ : ℝ ↦ (1 : ℝ))).add contDiff_id) contDiff_const
    (fun u ↦ by
      have hd : HasDerivAt (fun t : ℝ ↦ (1 : ℝ) + t) (0 + 1) u :=
        (hasDerivAt_const u (1 : ℝ)).add (hasDerivAt_id u)
      simpa using hd)
    (fun u ↦ hasDerivAt_const u (0 : ℝ))
    (fun _ ↦ by norm_num)

/-- Path tree graph $0 - 1 - 2$ on `Fin 3` with root `0`. -/
def collinearGraph : SimpleGraph (Fin 3) where
  Adj u v := (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1)
  symm := ⟨fun _ _ h ↦ by tauto⟩
  loopless := ⟨fun u h ↦ by fin_cases u <;> simp at h⟩

instance instDecidableRelCollinearGraph : DecidableRel collinearGraph.Adj := fun u v ↦ by
  unfold collinearGraph; infer_instance

/-- `collinearGraph` is a tree. -/
theorem collinearGraph_isTree : collinearGraph.IsTree := by
  rw [isTree_iff]
  refine ⟨?_, ?_⟩
  · rw [connected_iff_exists_forall_reachable]
    refine ⟨0, fun v ↦ ?_⟩
    fin_cases v
    · exact Reachable.refl 0
    · exact Adj.reachable (by decide)
    · exact (Adj.reachable (by decide : collinearGraph.Adj 0 1)).trans
        (Adj.reachable (by decide))
  · intro u p hp
    have h1 : 3 ≤ p.length := hp.three_le_length
    have h2 : p.edges.length ≤ collinearGraph.edgeFinset.card := by
      rw [← List.toFinset_card_of_nodup hp.edges_nodup]
      exact Finset.card_le_card fun e he ↦
        SimpleGraph.mem_edgeFinset.mpr (Walk.edges_subset_edgeSet p (List.mem_toFinset.mp he))
    rw [Walk.length_edges] at h2
    have h3 : collinearGraph.edgeFinset.card = 2 := by decide
    omega

private lemma collinearGraph_isChild_iff {u v : Fin 3} :
    collinearGraph_isTree.IsChild 0 u v ↔ (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 2) := by
  have hpath01 : collinearGraph_isTree.uniquePath 0 1 =
      Adj.toWalk (by decide : collinearGraph.Adj 0 1) := by
    symm
    apply IsTree.uniquePath_eq_of_isPath
    exact Walk.IsPath.cons Walk.IsPath.nil (by simp)
  have hpath02 : collinearGraph_isTree.uniquePath 0 2 =
      Walk.cons (by decide : collinearGraph.Adj 0 1)
        (Adj.toWalk (by decide : collinearGraph.Adj 1 2)) := by
    symm
    apply IsTree.uniquePath_eq_of_isPath
    exact Walk.IsPath.cons (Walk.IsPath.cons Walk.IsPath.nil (by simp)) (by simp)
  constructor
  · intro h
    rw [IsTree.isChild_def, IsTree.isAncestor_def] at h
    rcases h with ⟨hadj, hanc⟩
    fin_cases u <;> fin_cases v
    all_goals first
      | exact absurd hadj (by decide)
      | (left; exact ⟨rfl, rfl⟩)
      | (right; exact ⟨rfl, rfl⟩)
      | (simp [hpath01] at hanc)
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · rw [IsTree.isChild_def]
      refine ⟨by decide, ?_⟩
      rw [IsTree.isAncestor_def, hpath01]
      exact Walk.start_mem_support _
    · rw [IsTree.isChild_def]
      refine ⟨by decide, ?_⟩
      rw [IsTree.isAncestor_def, hpath02, Walk.support_cons]
      exact List.mem_cons_of_mem _ (Walk.start_mem_support _)

/-- A concrete path tree $0 \to 1 \to 2$ embedded along the $x$-axis in $\mathbb{R}^2$
satisfying **Assumption 1** (`SatisfiesAssumption1`). -/
noncomputable def collinearPathWitness : EmbeddedRootedTree (Fin 3) 2 where
  T := collinearGraph
  hT := collinearGraph_isTree
  r := 0
  vertexPos v := match v with
    | 0 => planePt 0 0
    | 1 => planePt 1 0
    | 2 => planePt 2 0
  vertexInj := by
    intro u v huv
    fin_cases u <;> fin_cases v
    · rfl
    · have h0 := congrArg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 0) huv
      simp [planePt_apply_zero] at h0
    · have h0 := congrArg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 0) huv
      simp [planePt_apply_zero] at h0
    · have h0 := congrArg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 0) huv
      simp [planePt_apply_zero] at h0
    · rfl
    · have h0 := congrArg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 0) huv
      simp [planePt_apply_zero] at h0
    · have h0 := congrArg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 0) huv
      simp [planePt_apply_zero] at h0
    · have h0 := congrArg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 0) huv
      simp [planePt_apply_zero] at h0
    · rfl
  edgeCurve {u _} _ := if u = 0 then collinearSegOne else collinearSegTwo
  edgeUnitSpeed {u _} _ := by
    by_cases hu : u = 0
    · simp only [hu, ↓reduceIte]
      exact mkUnitPlaneCurve_unitSpeed
    · simp only [hu, ↓reduceIte]
      exact mkUnitPlaneCurve_unitSpeed
  edgeStart {u v} h := by
    rw [RegularCurve.startPt_def]
    rcases collinearGraph_isChild_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      simp [collinearSegOne, collinearSegTwo, mkUnitPlaneCurve]
  edgeEnd {u v} h := by
    rw [RegularCurve.endPt_def]
    rcases collinearGraph_isChild_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      simp [collinearSegOne, collinearSegTwo, mkUnitPlaneCurve]
    norm_num
  edgeDisjointOfNotAdj := by
    intro u₁ v₁ u₂ v₂ h₁ h₂ h11 h12 h21 h22
    rcases collinearGraph_isChild_iff.mp h₁ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    rcases collinearGraph_isChild_iff.mp h₂ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact absurd rfl h11
    · exact absurd rfl h21
    · exact absurd rfl h12
    · exact absurd rfl h11

/-- `collinearPathWitness` satisfies **Assumption 1** (`SatisfiesAssumption1`). -/
theorem collinearPathWitness_assumption1 : collinearPathWitness.SatisfiesAssumption1 := by
  intro i j k h₁ h₂ s hs s' hs' u hu u' hu' hle
  have hdist_eq : ∀ a b : ℝ, a ∈ Icc (0 : ℝ) 1 → b ∈ Icc (0 : ℝ) 1 →
      ‖collinearSegOne a - collinearSegTwo b‖ = (1 - a) + b := by
    intro a b ha hb
    simp only [collinearSegOne, collinearSegTwo, mkUnitPlaneCurve]
    rw [planePt_sub, sub_zero, norm_planePt]
    have hsq : (a - (1 + b)) ^ 2 + 0 ^ 2 = ((1 - a) + b) ^ 2 := by ring
    rw [hsq, Real.sqrt_sq (by linarith [ha.2, hb.1])]
  obtain h1 | h1 := collinearGraph_isChild_iff.mp h₁
  · obtain h2 | h2 := collinearGraph_isChild_iff.mp h₂
    · exfalso; rw [h1.2] at h2; exact absurd h2.1 (by decide)
    · obtain ⟨rfl, rfl⟩ := h1
      obtain ⟨_, rfl⟩ := h2
      have hb1 : (collinearPathWitness.edgeCurve h₁).b = 1 := rfl
      have hb2 : (collinearPathWitness.edgeCurve h₂).b = 1 := rfl
      rw [hb1] at hs hs'; rw [hb2] at hu hu'
      change ‖collinearSegOne s - collinearSegTwo u‖ ≤ ‖collinearSegOne s' - collinearSegTwo u'‖
      rw [hdist_eq s u hs hu, hdist_eq s' u' hs' hu']
      exact hle
  · obtain h2 | h2 := collinearGraph_isChild_iff.mp h₂
    · exfalso; rw [h1.2] at h2; exact absurd h2.1 (by decide)
    · exfalso; rw [h1.2] at h2; exact absurd h2.1 (by decide)

end IntendedDomainWitnesses

end Papers.arxiv_2604_02380
