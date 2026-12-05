module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiaxin Guo, Tao Hu, Quanyu Tang, "The
   number of Laplacian eigenvalues of trees less than one", arXiv:2610.06899,
   https://arxiv.org/abs/2610.06899v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_06899.Defs
import PaperLib.Combinatorics.SimpleGraph.RootedTree
import PaperLib.Combinatorics.SpectralGraph.LaplacianZero

/-!
# Spectral and Domination Preliminaries for `arXiv:2610.06899v1`

This module formalizes unconditional preliminary results and explicit eigenvalue-`1` constructions
from Sections 1–3 of Jiaxin Guo, Tao Hu, and Quanyu Tang, *"The number of Laplacian eigenvalues of
trees less than one"* (`arXiv:2610.06899v1`), under standard Lean axioms:

1. **Positivity, isomorphism invariance, and small-path counts**: `one_le_lapCountLtOne`
   ($m_G[0,1) \ge 1$ for every nonempty graph $G$), `Iso.lapCountIn_eq`, `Iso.lapCountLtOne_eq`,
   `Iso.lapMultOne_eq`, `Iso.lapCountGtOne_eq`, `Iso.diam_eq`, `Iso.isExtremalLapTree_iff`,
   `lapCountLtOne_bot`, `lapCountLtOne_pathGraph_one`, `lapCountLtOne_pathGraph_two`,
   `dominationNumber_pathGraph_eq_ceilDivThree`, `isTree_treeT6`, and `diam_treeT6`.
2. **Periodic eigenvalue-`1` eigenvectors on paths $P_{3k}$ (Lemma 3.2, second part, and
   Lemma 2.7)**: `pathEigenvalueOneVec`, `lapMatrix_mulVec_pathEigenvalueOneVec`,
   `isNonzeroEigenvalueOneVertex_pathGraph_three_zero`,
   `isNonzeroEigenvalueOneVertex_pathGraph_three_two`,
   `isNonzeroEigenvalueOneVertex_pathGraph_three_mul_zero`, and
   `isNonzeroEigenvalueOneVertex_pathGraph_three_mul_last`.
3. **Admissible dominating sets $V_s$ for $d = 3k + 1$ (Section 3.1)**:
   `isDominatingSet_admissibleSetD1`, `card_admissibleSetD1`, and
   `isMinDominatingSet_admissibleSetD1`.
-/

public section

namespace Papers.arxiv_2610_06899

open SimpleGraph Matrix Finset

variable {V W : Type*} [Fintype V] [Fintype W]

/-! ### 1. Basic Spectral Count Properties, Isomorphism Invariance, and Small Graphs -/

/-- Graph diameter is invariant under graph isomorphism. -/
theorem Iso.diam_eq {U₁ U₂ : Type*} {G : SimpleGraph U₁} {H : SimpleGraph U₂} (e : G ≃g H) :
    H.diam = G.diam := by
  rw [SimpleGraph.diam_def, SimpleGraph.diam_def]
  have hsup : (⨆ p : U₂ × U₂, H.edist p.1 p.2) = ⨆ q : U₁ × U₁, G.edist q.1 q.2 := by
    refine le_antisymm ?_ ?_
    · refine iSup_le fun ⟨u, v⟩ ↦ ?_
      have heq : H.edist u v = G.edist (e.symm u) (e.symm v) := by
        simp [← e.edist_eq (e.symm u) (e.symm v), e.apply_symm_apply]
      rw [heq]
      exact le_iSup (fun q : U₁ × U₁ ↦ G.edist q.1 q.2) (e.symm u, e.symm v)
    · refine iSup_le fun ⟨u, v⟩ ↦ ?_
      rw [← e.edist_eq u v]
      exact le_iSup (fun p : U₂ × U₂ ↦ H.edist p.1 p.2) (e u, e v)
  rw [hsup]

/-- `lapCountIn` is invariant under graph isomorphism. -/
theorem Iso.lapCountIn_eq {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (I : Set ℝ) :
    lapCountIn G I = lapCountIn H I := by
  classical
  rw [lapCountIn_def, lapCountIn_def]
  have hcard : Fintype.card V = Fintype.card W := Fintype.card_congr e.toEquiv
  let φ : Fin (Fintype.card V) ≃ Fin (Fintype.card W) := finCongr hcard
  refine Finset.card_bij (fun i _ ↦ φ i) (fun i hi ↦ ?_)
    (fun _ _ _ _ h ↦ φ.injective h) (fun j hj ↦ ?_)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    have hre := ascLapEigenvalue_reindex e (φ i)
    have hcast : Fin.cast hcard.symm (φ i) = i := by
      ext; rfl
    rwa [hre, hcast]
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    refine ⟨φ.symm j, ?_, φ.apply_symm_apply j⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    have hre := ascLapEigenvalue_reindex e j
    have hcast : Fin.cast hcard.symm j = φ.symm j := by
      ext; rfl
    rwa [← hcast, ← hre]

/-- `lapCountLtOne` is invariant under graph isomorphism. -/
theorem Iso.lapCountLtOne_eq {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    lapCountLtOne G = lapCountLtOne H := by
  rw [← lapCountIn_Ico_zero_one, ← lapCountIn_Ico_zero_one]
  exact Iso.lapCountIn_eq e _

/-- `lapMultOne` is invariant under graph isomorphism. -/
theorem Iso.lapMultOne_eq {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    lapMultOne G = lapMultOne H := by
  rw [← lapCountIn_singleton_one, ← lapCountIn_singleton_one]
  exact Iso.lapCountIn_eq e _

/-- `lapCountGtOne` is invariant under graph isomorphism. -/
theorem Iso.lapCountGtOne_eq {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    lapCountGtOne G = lapCountGtOne H := by
  have hG := lapCountLtOne_add_lapMultOne_add_lapCountGtOne G
  have hH := lapCountLtOne_add_lapMultOne_add_lapCountGtOne H
  have hc : Fintype.card V = Fintype.card W := Fintype.card_congr e.toEquiv
  rw [Iso.lapCountLtOne_eq e, Iso.lapMultOne_eq e, hc] at hG
  omega

/-- `IsExtremalLapTree` is invariant under graph isomorphism. -/
theorem Iso.isExtremalLapTree_iff {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    IsExtremalLapTree G ↔ IsExtremalLapTree H := by
  rw [_root_.Papers.arxiv_2610_06899.isExtremalLapTree_iff,
    _root_.Papers.arxiv_2610_06899.isExtremalLapTree_iff,
    e.isTree_iff, Iso.lapCountLtOne_eq e, Iso.diam_eq e]

/-- Every nonempty finite simple graph `G` has at least one Laplacian eigenvalue strictly less than
`1`, namely $\mu_1(G) = 0 < 1$. -/
theorem one_le_lapCountLtOne [Nonempty V] (G : SimpleGraph V) :
    1 ≤ lapCountLtOne G := by
  classical
  rw [lapCountLtOne_eq_filter]
  have h0 : (⟨0, Fintype.card_pos⟩ : Fin (Fintype.card V)) ∈
      Finset.univ.filter (fun i : Fin (Fintype.card V) ↦ ascLapEigenvalue G i < 1) := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [ascLapEigenvalue_zero G]
    norm_num
  exact Finset.card_pos.mpr ⟨⟨0, Fintype.card_pos⟩, h0⟩

/-- For the empty graph `⊥` on `V`, every Laplacian eigenvalue is `0 < 1`, so
$m_{\bot}[0,1) = |V|$. -/
theorem lapCountLtOne_bot :
    lapCountLtOne (⊥ : SimpleGraph V) = Fintype.card V := by
  classical
  rw [lapCountLtOne_eq_filter]
  have huniv :
      Finset.univ.filter (fun i : Fin (Fintype.card V) ↦
        ascLapEigenvalue (⊥ : SimpleGraph V) i < 1) = Finset.univ := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    rw [ascLapEigenvalue_bot]
    norm_num
  rw [huniv, Finset.card_univ, Fintype.card_fin]

/-- For $P_1$ (`pathGraph 1`), $m_{P_1}[0,1) = 1 = \lceil 1/3 \rceil$ (Lemma 3.2 at $n = 1$). -/
theorem lapCountLtOne_pathGraph_one :
    lapCountLtOne (pathGraph 1) = 1 := by
  have hbot : pathGraph 1 = (⊥ : SimpleGraph (Fin 1)) := by
    ext u v
    fin_cases u
    fin_cases v
    simp
  rw [hbot, lapCountLtOne_bot, Fintype.card_fin]

/-- For $P_2$ (`pathGraph 2`), $m_{P_2}[0,1) = 1 = \lceil 2/3 \rceil$ (Lemma 3.2 at $n = 2$). -/
theorem lapCountLtOne_pathGraph_two :
    lapCountLtOne (pathGraph 2) = 1 := by
  classical
  rw [pathGraph_two_eq_top, lapCountLtOne_eq_filter]
  have h0 : ascLapEigenvalue (⊤ : SimpleGraph (Fin 2)) ⟨0, by decide⟩ < 1 := by
    rw [ascLapEigenvalue_top_fin_two_zero]
    norm_num
  have h1 : ¬ (ascLapEigenvalue (⊤ : SimpleGraph (Fin 2)) ⟨1, by decide⟩ < 1) := by
    rw [ascLapEigenvalue_top_fin_two_one]
    norm_num
  have hset :
      Finset.univ.filter (fun i : Fin (Fintype.card (Fin 2)) ↦
        ascLapEigenvalue (⊤ : SimpleGraph (Fin 2)) i < 1) = {⟨0, by decide⟩} := by
    ext ⟨i, hi⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Fin.ext_iff]
    have hi2 : i = 0 ∨ i = 1 := by
      have : i < 2 := by simpa using hi
      omega
    rcases hi2 with rfl | rfl
    · simpa using h0
    · simpa using h1
  rw [hset, Finset.card_singleton]

/-- For every $d \in \mathbb{N}$, the domination number of $P_{d+1}$ equals
$\lceil(d+1)/3\rceil$ (`ceilDivThree d`). -/
theorem dominationNumber_pathGraph_eq_ceilDivThree (d : ℕ) :
    (pathGraph (d + 1)).dominationNumber = ceilDivThree d := by
  rw [dominationNumber_pathGraph, ceilDivThree_def]

/-- Canonical graph isomorphism between `treeT6` and `(pathGraph 5).adjoinLeaf 2`. -/
def treeT6IsoPathFiveAdjoinLeaf : treeT6 ≃g (pathGraph 5).adjoinLeaf (2 : Fin 5) where
  toEquiv :=
    { toFun := fun x ↦ if hx : x.val < 5 then some ⟨x.val, hx⟩ else none
      invFun := fun
        | none => 5
        | some i => ⟨i.val, by omega⟩
      left_inv := fun x ↦ by
        fin_cases x <;> rfl
      right_inv := fun
        | none => rfl
        | some i => by
          fin_cases i <;> rfl }
  map_rel_iff' {u v} := by
    fin_cases u <;> fin_cases v <;> decide

/-- The six-vertex graph $T_6$ (`treeT6`, Figure 4, line 473) is a tree. -/
theorem isTree_treeT6 : treeT6.IsTree :=
  treeT6IsoPathFiveAdjoinLeaf.isTree_iff.mpr
    (isTree_attachLeaf (isTree_pathGraph.mpr (by decide)) 2)

private lemma treeT6_adj_01 : treeT6.Adj 0 1 := by decide
private lemma treeT6_adj_12 : treeT6.Adj 1 2 := by decide
private lemma treeT6_adj_23 : treeT6.Adj 2 3 := by decide
private lemma treeT6_adj_34 : treeT6.Adj 3 4 := by decide
private lemma treeT6_adj_25 : treeT6.Adj 2 5 := by decide

private lemma treeT6_dist_le_two_of_ne_5 {u : Fin 6} (hu : u ≠ 5) : treeT6.dist u 2 ≤ 2 := by
  fin_cases u
  · refine (dist_le (Walk.cons treeT6_adj_01 (Walk.cons treeT6_adj_12 .nil))).trans_eq ?_
    rfl
  · refine (dist_le (Walk.cons treeT6_adj_12 .nil)).trans ?_
    simp
  · simp
  · refine (dist_le (Walk.cons treeT6_adj_23.symm .nil)).trans ?_
    simp
  · refine (dist_le (Walk.cons treeT6_adj_34.symm (Walk.cons treeT6_adj_23.symm .nil))).trans_eq ?_
    rfl
  · contradiction

private lemma treeT6_dist_two_le (v : Fin 6) : treeT6.dist v 2 ≤ 2 := by
  by_cases hv : v = 5
  · subst hv
    refine (dist_le (Walk.cons treeT6_adj_25.symm .nil)).trans ?_
    simp
  · exact treeT6_dist_le_two_of_ne_5 hv

/-- The six-vertex tree $T_6$ (`treeT6`) has diameter `4`. -/
theorem diam_treeT6 : treeT6.diam = 4 := by
  have hconn : treeT6.Connected := isTree_treeT6.connected
  have hed : treeT6.ediam ≠ ⊤ := SimpleGraph.connected_iff_ediam_ne_top.mp hconn
  apply le_antisymm
  · rw [SimpleGraph.diam_def]
    have hed4 : treeT6.ediam ≤ (4 : ℕ) := by
      rw [SimpleGraph.ediam_le_iff]
      intro u v
      have hu := treeT6_dist_two_le u
      have hv := treeT6_dist_two_le v
      have htri := treeT6.edist_triangle (u := u) (v := 2) (w := v)
      have h1 : (treeT6.dist u 2 : ℕ∞) = treeT6.edist u 2 := (hconn u 2).coe_dist_eq_edist
      have h2 : (treeT6.dist v 2 : ℕ∞) = treeT6.edist v 2 := (hconn v 2).coe_dist_eq_edist
      rw [treeT6.edist_comm (u := v) (v := 2)] at h2
      calc
        treeT6.edist u v ≤ treeT6.edist u 2 + treeT6.edist 2 v := htri
        _ = (treeT6.dist u 2 + treeT6.dist v 2 : ℕ) := by rw [← h1, ← h2, Nat.cast_add]
        _ ≤ ((4 : ℕ) : ℕ∞) := by
          exact_mod_cast (by omega : treeT6.dist u 2 + treeT6.dist v 2 ≤ 4)
    have hto := ENat.toNat_le_of_le_natCast hed4
    simpa [SimpleGraph.ediam_def] using hto
  · let w04 : treeT6.Walk 0 4 :=
      Walk.cons treeT6_adj_01 (Walk.cons treeT6_adj_12
        (Walk.cons treeT6_adj_23 (Walk.cons treeT6_adj_34 .nil)))
    have hp : w04.IsPath := by
      rw [Walk.isPath_def]
      change ([0, 1, 2, 3, 4] : List (Fin 6)).Nodup
      decide
    have hdist : treeT6.dist 0 4 = 4 := by
      rw [← isTree_treeT6.uniquePath_length_eq_dist, ← isTree_treeT6.uniquePath_eq_of_isPath hp]
      rfl
    exact hdist ▸ dist_le_diam hed

/-! ### 2. Periodic Eigenvalue-`1` Vectors on Paths $P_{3k}$ (Lemma 3.2 & Lemma 2.7) -/

/-- The 6-periodic sequence $1, 0, -1, -1, 0, 1$ used in the proof of Lemma 3.2 (line 411) and
Lemma 3.4 (line 442) to construct an eigenvalue-`1` eigenvector of $L(P_{3k})$. -/
def pathEigenvalueOneVec (n : ℕ) (v : Fin n) : ℝ :=
  if v.val % 6 = 0 then 1
  else if v.val % 6 = 1 then 0
  else if v.val % 6 = 2 then -1
  else if v.val % 6 = 3 then -1
  else if v.val % 6 = 4 then 0
  else 1

/-- Definitional unfolding of `pathEigenvalueOneVec`. -/
theorem pathEigenvalueOneVec_def (n : ℕ) (v : Fin n) :
    pathEigenvalueOneVec n v =
      if v.val % 6 = 0 then 1
      else if v.val % 6 = 1 then 0
      else if v.val % 6 = 2 then -1
      else if v.val % 6 = 3 then -1
      else if v.val % 6 = 4 then 0
      else 1 := by
  rfl

/-- At `v = 0`, `pathEigenvalueOneVec` evaluates to `1 ≠ 0`. -/
@[simp]
theorem pathEigenvalueOneVec_zero {n : ℕ} (hn : 0 < n) :
    pathEigenvalueOneVec n ⟨0, hn⟩ = 1 := by
  simp [pathEigenvalueOneVec]

/-- On $P_3$ (`pathGraph 3`), `pathEigenvalueOneVec 3 = (1, 0, -1)` is an eigenvector of
`lapMatrix ℝ` for eigenvalue `1` (Lemma 2.7 proof, lines 350–353). -/
theorem lapMatrix_mulVec_pathEigenvalueOneVec_three :
    (pathGraph 3).lapMatrix ℝ *ᵥ pathEigenvalueOneVec 3 = pathEigenvalueOneVec 3 := by
  ext i
  rw [← neg_inj, neg_lapMatrix_mulVec_apply]
  fin_cases i
  · rw [show (pathGraph 3).neighborFinset ⟨0, by decide⟩ = {1} from by decide, Finset.sum_singleton]
    dsimp [pathEigenvalueOneVec]; norm_num
  · rw [show (pathGraph 3).neighborFinset ⟨1, by decide⟩ = {0, 2} from by decide,
      Finset.sum_pair (by decide)]
    dsimp [pathEigenvalueOneVec]; norm_num
  · rw [show (pathGraph 3).neighborFinset ⟨2, by decide⟩ = {1} from by decide, Finset.sum_singleton]
    dsimp [pathEigenvalueOneVec]; norm_num

/-- In $P_3$ (`pathGraph 3`), the end vertex `0` is a nonzero vertex for the eigenvalue `1`
(Lemma 2.7 proof, line 353, and Lemma 3.2 at $n = 3$). -/
theorem isNonzeroEigenvalueOneVertex_pathGraph_three_zero :
    IsNonzeroEigenvalueOneVertex (pathGraph 3) 0 := by
  rw [isNonzeroEigenvalueOneVertex_iff]
  exact ⟨pathEigenvalueOneVec 3, lapMatrix_mulVec_pathEigenvalueOneVec_three, by
    dsimp [pathEigenvalueOneVec]; norm_num⟩

/-- In $P_3$ (`pathGraph 3`), the opposite end vertex `2` is also a nonzero vertex for the
eigenvalue `1` (Lemma 3.2 at $n = 3$). -/
theorem isNonzeroEigenvalueOneVertex_pathGraph_three_two :
    IsNonzeroEigenvalueOneVertex (pathGraph 3) 2 := by
  rw [isNonzeroEigenvalueOneVertex_iff]
  exact ⟨pathEigenvalueOneVec 3, lapMatrix_mulVec_pathEigenvalueOneVec_three, by
    dsimp [pathEigenvalueOneVec]; norm_num⟩

private lemma pathEigenvalueOneSeq_rec (m : ℕ) :
    let f : ℕ → ℝ := fun k ↦
      if k % 6 = 0 then 1
      else if k % 6 = 1 then 0
      else if k % 6 = 2 then -1
      else if k % 6 = 3 then -1
      else if k % 6 = 4 then 0
      else 1
    f (m + 2) = f (m + 1) - f m := by
  intro f
  have hmod : m % 6 = 0 ∨ m % 6 = 1 ∨ m % 6 = 2 ∨ m % 6 = 3 ∨ m % 6 = 4 ∨ m % 6 = 5 := by omega
  rcases hmod with h | h | h | h | h | h
  · have h1 : (m + 1) % 6 = 1 := by omega
    have h2 : (m + 2) % 6 = 2 := by omega
    dsimp [f]; rw [h, h1, h2]; norm_num
  · have h1 : (m + 1) % 6 = 2 := by omega
    have h2 : (m + 2) % 6 = 3 := by omega
    dsimp [f]; rw [h, h1, h2]; norm_num
  · have h1 : (m + 1) % 6 = 3 := by omega
    have h2 : (m + 2) % 6 = 4 := by omega
    dsimp [f]; rw [h, h1, h2]; norm_num
  · have h1 : (m + 1) % 6 = 4 := by omega
    have h2 : (m + 2) % 6 = 5 := by omega
    dsimp [f]; rw [h, h1, h2]; norm_num
  · have h1 : (m + 1) % 6 = 5 := by omega
    have h2 : (m + 2) % 6 = 0 := by omega
    dsimp [f]; rw [h, h1, h2]; norm_num
  · have h1 : (m + 1) % 6 = 0 := by omega
    have h2 : (m + 2) % 6 = 1 := by omega
    dsimp [f]; rw [h, h1, h2]; norm_num

/-- Whenever $n = 3k$ with $k \ge 1$, `pathEigenvalueOneVec (3 * k)` satisfies
$L(P_{3k}) z = z$ (Lemma 3.2 proof, lines 409–414). -/
theorem lapMatrix_mulVec_pathEigenvalueOneVec {k : ℕ} (hk : 1 ≤ k) :
    (pathGraph (3 * k)).lapMatrix ℝ *ᵥ pathEigenvalueOneVec (3 * k) =
      pathEigenvalueOneVec (3 * k) := by
  ext ⟨i, hi⟩
  rw [← neg_inj, neg_lapMatrix_mulVec_apply]
  by_cases hi0 : i = 0
  · subst hi0
    have hnb : (pathGraph (3 * k)).neighborFinset ⟨0, hi⟩ = {⟨1, by omega⟩} := by
      ext ⟨j, hj⟩
      simp only [mem_neighborFinset, pathGraph_adj, Finset.mem_singleton, Fin.ext_iff]
      omega
    rw [hnb, Finset.sum_singleton]
    dsimp [pathEigenvalueOneVec]
    norm_num
  · by_cases hilast : i = 3 * k - 1
    · have hnb : (pathGraph (3 * k)).neighborFinset ⟨i, hi⟩ = {⟨i - 1, by omega⟩} := by
        ext ⟨j, hj⟩
        simp only [mem_neighborFinset, pathGraph_adj, Finset.mem_singleton, Fin.ext_iff]
        omega
      rw [hnb, Finset.sum_singleton]
      have hmod : i % 6 = 2 ∨ i % 6 = 5 := by omega
      rcases hmod with hm | hm
      · have hm1 : (i - 1) % 6 = 1 := by omega
        dsimp [pathEigenvalueOneVec]
        rw [hm, hm1]
        norm_num
      · have hm1 : (i - 1) % 6 = 4 := by omega
        dsimp [pathEigenvalueOneVec]
        rw [hm, hm1]
        norm_num
    · have hnb :
          (pathGraph (3 * k)).neighborFinset ⟨i, hi⟩ =
            {⟨i - 1, by omega⟩, ⟨i + 1, by omega⟩} := by
        ext ⟨j, hj⟩
        simp only [mem_neighborFinset, pathGraph_adj, Finset.mem_insert, Finset.mem_singleton,
          Fin.ext_iff]
        omega
      have hne : (⟨i - 1, by omega⟩ : Fin (3 * k)) ≠ ⟨i + 1, by omega⟩ := by
        intro h
        have hval := congrArg Fin.val h
        dsimp only at hval
        omega
      rw [hnb, Finset.sum_pair hne]
      have hrec := pathEigenvalueOneSeq_rec (i - 1)
      have hi1 : i - 1 + 1 = i := by omega
      have hi2 : i - 1 + 2 = i + 1 := by omega
      dsimp only at hrec
      rw [hi1, hi2] at hrec
      dsimp [pathEigenvalueOneVec]
      linarith

/-- If $n = 3k$ with $k \ge 1$ ($n \equiv 0 \pmod 3$), the end vertex `0` of $P_{3k}$ is a nonzero
vertex for the eigenvalue `1` (Lemma 3.2, line 402). -/
theorem isNonzeroEigenvalueOneVertex_pathGraph_three_mul_zero {k : ℕ} (hk : 1 ≤ k) :
    IsNonzeroEigenvalueOneVertex (pathGraph (3 * k)) ⟨0, by omega⟩ := by
  rw [isNonzeroEigenvalueOneVertex_iff]
  exact ⟨pathEigenvalueOneVec (3 * k), lapMatrix_mulVec_pathEigenvalueOneVec hk, by
    rw [pathEigenvalueOneVec_zero]
    norm_num⟩

/-- If $n = 3k$ with $k \ge 1$ ($n \equiv 0 \pmod 3$), the opposite end vertex `3 * k - 1` of
$P_{3k}$ is also a nonzero vertex for the eigenvalue `1` (Lemma 3.2, line 402). -/
theorem isNonzeroEigenvalueOneVertex_pathGraph_three_mul_last {k : ℕ} (hk : 1 ≤ k) :
    IsNonzeroEigenvalueOneVertex (pathGraph (3 * k)) ⟨3 * k - 1, by omega⟩ := by
  rw [isNonzeroEigenvalueOneVertex_iff]
  refine ⟨pathEigenvalueOneVec (3 * k), lapMatrix_mulVec_pathEigenvalueOneVec hk, ?_⟩
  have hmod : (3 * k - 1) % 6 = 2 ∨ (3 * k - 1) % 6 = 5 := by omega
  dsimp [pathEigenvalueOneVec]
  rcases hmod with hm | hm <;> rw [hm] <;> norm_num

/-! ### 3. Admissible Dominating Sets $V_s$ for $d = 3k + 1$ (Section 3.1) -/

/-- For every $k \ge 1$ and $1 \le s \le k$, the admissible set $V_s$ (`admissibleSetD1 k s`)
dominates the path $P_{3k+2}$ (`pathGraph (3 * k + 2)`, Section 3.1, line 487). -/
theorem isDominatingSet_admissibleSetD1 {k s : ℕ} (hs1 : 1 ≤ s) (hsk : s ≤ k) :
    (pathGraph (3 * k + 2)).IsDominatingSet (admissibleSetD1 k s : Set (Fin (3 * k + 2))) := by
  rw [isDominatingSet_iff]
  intro ⟨u, hu⟩ hunot
  simp only [Finset.mem_coe, mem_admissibleSetD1] at hunot
  by_cases hlt : u < 3 * s - 1
  · by_cases hmod1 : u % 3 = 1
    · exfalso
      apply hunot
      left
      exact ⟨by omega, by omega, hmod1⟩
    · by_cases hmod0 : u % 3 = 0
      · refine ⟨⟨u + 1, by omega⟩, ?_, ?_⟩
        · simp only [Finset.mem_coe, mem_admissibleSetD1]
          left
          exact ⟨by omega, by omega, by omega⟩
        · rw [pathGraph_adj]
          left
          rfl
      · refine ⟨⟨u - 1, by omega⟩, ?_, ?_⟩
        · simp only [Finset.mem_coe, mem_admissibleSetD1]
          left
          exact ⟨by omega, by omega, by omega⟩
        · rw [pathGraph_adj]
          right
          dsimp only
          omega
  · by_cases heq : u = 3 * s - 1
    · refine ⟨⟨3 * s, by omega⟩, ?_, ?_⟩
      · simp only [Finset.mem_coe, mem_admissibleSetD1]
        right
        exact ⟨by omega, by omega, by omega⟩
      · rw [pathGraph_adj]
        left
        dsimp only
        omega
    · by_cases hmod0 : u % 3 = 0
      · exfalso
        apply hunot
        right
        exact ⟨by omega, by omega, hmod0⟩
      · by_cases hmod1 : u % 3 = 1
        · refine ⟨⟨u - 1, by omega⟩, ?_, ?_⟩
          · simp only [Finset.mem_coe, mem_admissibleSetD1]
            right
            exact ⟨by omega, by omega, by omega⟩
          · rw [pathGraph_adj]
            right
            dsimp only
            omega
        · refine ⟨⟨u + 1, by omega⟩, ?_, ?_⟩
          · simp only [Finset.mem_coe, mem_admissibleSetD1]
            right
            exact ⟨by omega, by omega, by omega⟩
          · rw [pathGraph_adj]
            left
            rfl

/-- For every $1 \le s \le k$, the admissible set $V_s$ (`admissibleSetD1 k s`) has exact
cardinality $k + 1$ (Section 3.1, line 487). -/
theorem card_admissibleSetD1 {k s : ℕ} (hs1 : 1 ≤ s) (hsk : s ≤ k) :
    (admissibleSetD1 k s).card = k + 1 := by
  refine Finset.card_bij (fun (a : Fin (3 * k + 2)) _ ↦
      if ha : a.val < 3 * s then ⟨(a.val - 1) / 3, by omega⟩ else ⟨a.val / 3, by omega⟩)
    (fun a ha ↦ Finset.mem_univ _) ?_ ?_ |>.trans (Finset.card_fin (k + 1))
  · intro a ha b hb heq
    simp only [mem_admissibleSetD1] at ha hb
    by_cases hsa : a.val < 3 * s <;> by_cases hsb : b.val < 3 * s
    · simp only [hsa, ↓reduceDIte, hsb, Fin.ext_iff] at heq ⊢
      omega
    · simp only [hsa, ↓reduceDIte, hsb, Fin.ext_iff] at heq
      omega
    · simp only [hsa, ↓reduceDIte, hsb, Fin.ext_iff] at heq
      omega
    · simp only [hsa, ↓reduceDIte, hsb, Fin.ext_iff] at heq ⊢
      omega
  · intro ⟨j, hj_lt⟩ _
    by_cases hj : j < s
    · refine ⟨⟨3 * j + 1, by omega⟩, ?_, ?_⟩
      · rw [mem_admissibleSetD1]
        left
        dsimp only
        omega
      · have hlt : (⟨3 * j + 1, by omega⟩ : Fin (3 * k + 2)).val < 3 * s := by
          dsimp only; omega
        simp only [hlt, ↓reduceDIte]
        ext; dsimp only; omega
    · refine ⟨⟨3 * j, by omega⟩, ?_, ?_⟩
      · rw [mem_admissibleSetD1]
        right
        dsimp only
        omega
      · have hlt : ¬ (⟨3 * j, by omega⟩ : Fin (3 * k + 2)).val < 3 * s := by
          dsimp only; omega
        simp only [hlt, ↓reduceDIte]
        ext; dsimp only; omega

/-- For every $1 \le s \le k$, the admissible set $V_s$ (`admissibleSetD1 k s`) is a minimum
dominating set of $P_{3k+2}$ (Section 3.1, line 487). -/
theorem isMinDominatingSet_admissibleSetD1 {k s : ℕ} (hs1 : 1 ≤ s) (hsk : s ≤ k) :
    (pathGraph (3 * k + 2)).IsMinDominatingSet (admissibleSetD1 k s) := by
  rw [isMinDominatingSet_iff]
  refine ⟨isDominatingSet_admissibleSetD1 hs1 hsk, ?_⟩
  rw [card_admissibleSetD1 hs1 hsk, dominationNumber_pathGraph]
  omega

end Papers.arxiv_2610_06899
