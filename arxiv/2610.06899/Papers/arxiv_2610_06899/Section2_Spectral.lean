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

public import PaperLib.Combinatorics.SimpleGraph.TreeContraction
public import Papers.arxiv_2610_06899.Defs
public import Papers.arxiv_2610_06899.Preliminaries
import TauCeti.Analysis.Matrix.Eigenvalues.Basic

/-!
# Section 2 Spectral Preliminaries and Distance-Two Bound for `arXiv:2610.06899v1`

This module formalizes Theorem 1.1 and Section 2 of Jiaxin Guo, Tao Hu, and Quanyu Tang, *"The
number of Laplacian eigenvalues of trees less than one"* (`arXiv:2610.06899v1`), under standard
Lean axioms:

1. **Domination bounds (Theorem 1.1 and Lemma 2.1)**: `lapCountLtOne_le_dominationNumber`
   ($m_G[0,1) \le \gamma(G)$) and `ceilDivThree_diam_le_dominationNumber`
   ($\lceil(d+1)/3\rceil \le \gamma(T)$).
2. **Contraction monotonicity (Lemma 2.2 and Corollary 2.3)**: `ascLapEigenvalue_le_contractCompl`,
   `lapCountLtOne_contractCompl_le`, `lapCountLtOne_le_of_tree_hom_injective`,
   `isTree_contractEdge`, `card_contractEdge`, `ascLapEigenvalue_le_contractEdge`,
   `quotientByPartition`, `isTree_quotientByPartition`, `ascLapEigenvalue_le_quotientByPartition`,
   and `lapCountLtOne_quotientByPartition_le`.
3. **Path spectrum and spectral diameter lower bound (Lemma 2.4 and Lemma 3.2 part 1)**:
   `ascLapEigenvalue_pathGraph`, `lapCountLtOne_pathGraph`, `lapCountLtOne_pathGraph_succ`, and
   `ceilDivThree_diam_le_lapCountLtOne`.
4. **Disjoint-union spectrum, bridge joining, and cut additivity (Lemmas 2.5 and 2.6)**:
   `lapCountIn_sum`, `lapCountLtOne_sum`, `lapMultOne_sum`, `lapCountGtOne_sum`,
   `lapMultOne_eq_finrank_ker`, `lapMultOne_bridgeJoin_of_isNonzero`,
   `lapMultOne_bridgeJoin_of_not_isNonzero`, and `lapCountLtOne_bridgeJoin_of_isNonzero`.
5. **Depth-three penalty and distance-two corollary (Lemma 2.7, Remark, and Corollary 2.8)**:
   `lapCountLtOne_bridgeJoin_pathGraph_three`,
   `ceilDivThree_diam_add_one_le_lapCountLtOne_of_exists_dist_ge_three`,
   `hasMaxDistFromPathTwo_of_isExtremalLapTree`, and
   `exists_diametralPath_hasMaxDistFromPathTwo_of_isExtremalLapTree`.
-/

public section

namespace Papers.arxiv_2610_06899

open SimpleGraph Matrix Finset

variable {V W : Type*} [Fintype V] [Fintype W]

/-! ### Private Laplacian, Walk, and Spectral Helpers -/

private lemma dotProduct_lapMatrix_mulVec_eq_half_sum [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (x : V → ℝ) :
    x ⬝ᵥ (G.lapMatrix ℝ *ᵥ x) =
      (1 / 2 : ℝ) * ∑ u : V, ∑ v : V, if G.Adj u v then (x u - x v) ^ 2 else 0 := by
  have h1 : x ⬝ᵥ (G.lapMatrix ℝ *ᵥ x) =
      ∑ u : V, ∑ v : V, if G.Adj u v then x u * (x u - x v) else 0 := by
    simp only [dotProduct, SimpleGraph.lapMatrix_mulVec_apply', Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [← Finset.sum_filter]
    exact Finset.sum_congr (by ext v; simp [SimpleGraph.mem_neighborFinset]) fun _ _ ↦ rfl
  have h2 : x ⬝ᵥ (G.lapMatrix ℝ *ᵥ x) =
      ∑ u : V, ∑ v : V, if G.Adj u v then x v * (x v - x u) else 0 := by
    rw [h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
    by_cases hadj : G.Adj u v
    · simp [hadj, hadj.symm]
    · have hadj' : ¬ G.Adj v u := fun h ↦ hadj h.symm
      simp [hadj, hadj']
  have hadd : (2 : ℝ) * (x ⬝ᵥ (G.lapMatrix ℝ *ᵥ x)) =
      ∑ u : V, ∑ v : V, if G.Adj u v then (x u - x v) ^ 2 else 0 := by
    calc (2 : ℝ) * (x ⬝ᵥ (G.lapMatrix ℝ *ᵥ x))
        = x ⬝ᵥ (G.lapMatrix ℝ *ᵥ x) + x ⬝ᵥ (G.lapMatrix ℝ *ᵥ x) := two_mul _
      _ = (∑ u : V, ∑ v : V, if G.Adj u v then x u * (x u - x v) else 0) +
          (∑ u : V, ∑ v : V, if G.Adj u v then x v * (x v - x u) else 0) :=
            congrArg₂ (· + ·) h1 h2
      _ = ∑ u : V, ∑ v : V, if G.Adj u v then (x u - x v) ^ 2 else 0 := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun u _ ↦ ?_
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun v _ ↦ by split_ifs <;> ring
  linarith

private lemma dotProduct_lapMatrix_mulVec_nonneg [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (x : V → ℝ) :
    0 ≤ x ⬝ᵥ (G.lapMatrix ℝ *ᵥ x) := by
  rw [dotProduct_lapMatrix_mulVec_eq_half_sum]
  exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
    by split_ifs; exacts [sq_nonneg _, le_rfl])

private lemma lapCountLtOne_le_of_ascLapEigenvalue_le {G : SimpleGraph V} {H : SimpleGraph W}
    (hcard : Fintype.card W ≤ Fintype.card V)
    (hle : ∀ i : Fin (Fintype.card W),
      ascLapEigenvalue G (Fin.castLE hcard i) ≤ ascLapEigenvalue H i) :
    lapCountLtOne H ≤ lapCountLtOne G := by
  classical
  rw [lapCountLtOne_def, lapCountLtOne_def]
  refine Finset.card_le_card_of_injOn (Fin.castLE hcard) (fun i hi ↦ ?_)
    (fun _ _ _ _ h ↦ Fin.castLE_injective hcard h)
  simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
  exact lt_of_le_of_lt (hle i) hi

private lemma walk_dist_getVert_le {U : Type*} {G : SimpleGraph U} {u v : U}
    (p : G.Walk u v) (i : ℕ) :
    G.dist u (p.getVert i) ≤ i ∧ G.dist (p.getVert i) v ≤ p.length - i := by
  classical
  induction p generalizing i with
  | nil => simp
  | @cons a b c hab q ih =>
    cases i with
    | zero => exact ⟨by simp, by simpa using SimpleGraph.dist_le (SimpleGraph.Walk.cons hab q)⟩
    | succ i =>
      obtain ⟨h1, h2⟩ := ih i
      refine ⟨?_, by simpa [Nat.succ_sub_succ] using h2⟩
      have hconn : G.Reachable a b := hab.reachable
      have hreach : G.Reachable b (q.getVert i) :=
        (q.takeUntil (q.getVert i) (q.getVert_mem_support i)).reachable
      have htri : G.edist a (q.getVert i) ≤ G.edist a b + G.edist b (q.getVert i) :=
        G.edist_triangle
      rw [← hconn.coe_dist_eq_edist, ← hreach.coe_dist_eq_edist,
        ← (hconn.trans hreach).coe_dist_eq_edist, ← Nat.cast_add] at htri
      have hnat : G.dist a (q.getVert i) ≤ G.dist a b + G.dist b (q.getVert i) :=
        Nat.cast_le.mp htri
      have hab1 : G.dist a b ≤ 1 := by
        simpa using SimpleGraph.dist_le (SimpleGraph.Walk.cons hab .nil)
      change G.dist a (q.getVert i) ≤ i + 1
      omega

private lemma exists_diam_endpoints {U : Type*} [Finite U] [Nonempty U] {G : SimpleGraph U}
    (hG : G.Connected) :
    ∃ u v : U, G.dist u v = G.diam := by
  classical
  have := Fintype.ofFinite U
  have hed : G.ediam ≠ ⊤ := SimpleGraph.connected_iff_ediam_ne_top.mp hG
  obtain ⟨⟨u, v⟩, _, hmax⟩ := Finset.exists_max_image (Finset.univ : Finset (U × U))
    (fun p : U × U ↦ G.dist p.1 p.2) Finset.univ_nonempty
  refine ⟨u, v, le_antisymm (SimpleGraph.dist_le_diam hed) ?_⟩
  rw [SimpleGraph.diam_def]
  have hle : G.ediam ≤ (G.dist u v : ℕ∞) := by
    rw [SimpleGraph.ediam_le_iff]
    intro a b
    rw [← (hG a b).coe_dist_eq_edist]
    exact_mod_cast hmax (a, b) (Finset.mem_univ _)
  simpa [SimpleGraph.ediam_def] using ENat.toNat_le_of_le_natCast hle

/-- Every finite tree admits a diametral path. -/
theorem exists_diametralPath {U : Type*} [Finite U] {T : SimpleGraph U} (hT : T.IsTree) :
    ∃ (u v : U) (P : T.Walk u v), IsDiametralPath T P := by
  have : Nonempty U := hT.connected.nonempty
  obtain ⟨u, v, huv⟩ := exists_diam_endpoints hT.connected
  refine ⟨u, v, hT.uniquePath u v, ?_⟩
  rw [isDiametralPath_iff]
  exact ⟨hT.uniquePath_isPath u v, by rw [hT.uniquePath_length_eq_dist, huv], huv⟩

private lemma vecMulVec_mulVec_self {ι : Type*} [Fintype ι] (b z : ι → ℝ) :
    Matrix.vecMulVec b b *ᵥ z = (b ⬝ᵥ z) • b := by
  ext u
  simp only [Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, Pi.smul_apply, smul_eq_mul,
    Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

private lemma sum_single_mul {ι : Type*} [Fintype ι] [DecidableEq ι] (a : ι) (z : ι → ℝ) :
    ∑ x : ι, (Pi.single a (1 : ℝ) : ι → ℝ) x * z x = z a := by
  rw [Finset.sum_eq_single a]
  · simp
  · intro x _ hxa; simp [Pi.single_eq_of_ne hxa]
  · intro ha; exact absurd (Finset.mem_univ a) ha

private lemma card_filter_ascLapEigenvalue_eq_countP {U : Type*} [Fintype U]
    (G : SimpleGraph U) (I : Set ℝ) [DecidablePred (· ∈ I)]
    [DecidablePred fun i : Fin (Fintype.card U) ↦ ascLapEigenvalue G i ∈ I] :
    #{i : Fin (Fintype.card U) | ascLapEigenvalue G i ∈ I} =
      (Multiset.map (ascLapEigenvalue G) Finset.univ.val).countP (· ∈ I) := by
  rw [Multiset.countP_eq_card_filter, Multiset.filter_map, Multiset.card_map, Finset.card_def,
    Finset.filter_val]
  congr 2

/-! ### 1. Theorem 1.1 (`thm:HJT`) and Lemma 2.1 (`lem:dom-lower`) -/

/-- **Theorem 1.1 (`thm:HJT`, Hedetniemi–Jacobs–Trevisan)**: For every finite simple graph `G`,
the number of Laplacian eigenvalues of `G` strictly less than `1` is at most its domination number:
$m_G[0,1) \le \gamma(G)$. -/
theorem lapCountLtOne_le_dominationNumber (G : SimpleGraph V) :
    lapCountLtOne G ≤ G.dominationNumber := by
  classical
  obtain ⟨D, hDdom, hDcard⟩ := G.exists_isDominatingSet_card_eq_dominationNumber
  rw [← hDcard]
  by_cases hle : Fintype.card V ≤ D.card
  · have hsum := lapCountLtOne_add_lapMultOne_add_lapCountGtOne G; omega
  push Not at hle
  let B : Submodule ℝ (V → ℝ) :=
    { carrier := {x | ∀ v ∈ D, x v = 0}
      add_mem' := fun hx hy v hv ↦ by simp [hx v hv, hy v hv]
      zero_mem' := fun _ _ ↦ rfl
      smul_mem' := fun _ _ hx v hv ↦ by simp [hx v hv] }
  let eB : B ≃ₗ[ℝ] ({v : V // v ∉ D} → ℝ) :=
    { toFun := fun x u ↦ x.1 u.1, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl
      invFun := fun y ↦ ⟨fun v ↦ if hv : v ∈ D then 0 else y ⟨v, hv⟩, fun v hv ↦ by simp [hv]⟩
      left_inv := fun ⟨x, hx⟩ ↦ by
        ext v; by_cases hv : v ∈ D; · simp [hv, hx v hv]
        · simp [hv]
      right_inv := fun y ↦ by ext ⟨v, hv⟩; simp [hv] }
  have hfinrankB : Module.finrank ℝ B = Fintype.card V - D.card := by
    rw [LinearEquiv.finrank_eq eB, Module.finrank_pi_fintype]
    simp only [Module.finrank_self, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one,
      Fintype.card_subtype_compl, Fintype.card_coe]
  have hquad : ∀ x ∈ B, x ⬝ᵥ x ≤ x ⬝ᵥ (G.lapMatrix ℝ *ᵥ x) := by
    intro x hx
    choose f hfD hfadj using fun u (hu : u ∉ D) ↦
      (SimpleGraph.isDominatingSet_iff G (D : Set V)).mp hDdom u hu
    have h1 : x ⬝ᵥ x ≤ ∑ u ∈ Dᶜ, ∑ v ∈ D, if G.Adj u v then (x u - x v) ^ 2 else 0 := by
      have hdot : x ⬝ᵥ x = ∑ u ∈ Dᶜ, x u ^ 2 := by
        rw [dotProduct, ← Finset.sum_add_sum_compl D,
          Finset.sum_eq_zero fun u hu ↦ by simp [hx u hu], zero_add]
        exact Finset.sum_congr rfl fun u _ ↦ by ring
      rw [hdot]; refine Finset.sum_le_sum fun u hu ↦ ?_
      have hu' : u ∉ D := Finset.mem_compl.mp hu
      rw [show x u ^ 2 = if G.Adj u (f u hu') then (x u - x (f u hu')) ^ 2 else 0 by
        simp [hfadj u hu', hx (f u hu') (hfD u hu')]]
      exact Finset.single_le_sum (f := fun v ↦ if G.Adj u v then (x u - x v) ^ 2 else 0)
        (fun v _ ↦ by split_ifs <;> positivity) (hfD u hu')
    have h2 : x ⬝ᵥ x ≤ ∑ u ∈ D, ∑ v ∈ Dᶜ, if G.Adj u v then (x u - x v) ^ 2 else 0 := by
      rw [Finset.sum_comm]
      refine h1.trans_eq (Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_)
      by_cases hadj : G.Adj u v
      · simp [hadj, hadj.symm]; ring
      · have hadj' : ¬ G.Adj v u := fun h ↦ hadj h.symm; simp [hadj, hadj']
    have htot :
        (∑ u ∈ Dᶜ, ∑ v ∈ D, if G.Adj u v then (x u - x v) ^ 2 else 0) +
        (∑ u ∈ D, ∑ v ∈ Dᶜ, if G.Adj u v then (x u - x v) ^ 2 else 0) ≤
        ∑ u : V, ∑ v : V, if G.Adj u v then (x u - x v) ^ 2 else 0 := by
      conv_rhs => rw [← Finset.sum_add_sum_compl D, add_comm]
      exact add_le_add
        (Finset.sum_le_sum fun u _ ↦ Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.subset_univ D) (fun v _ _ ↦ by split_ifs <;> positivity))
        (Finset.sum_le_sum fun u _ ↦ Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.subset_univ Dᶜ) (fun v _ _ ↦ by split_ifs <;> positivity))
    rw [dotProduct_lapMatrix_mulVec_eq_half_sum]; linarith
  have h1_le_eig : (1 : ℝ) ≤ ascLapEigenvalue G ⟨D.card, hle⟩ := by
    rw [ascLapEigenvalue_eq_eigenvaluesInc,
      Matrix.IsHermitian.eigenvaluesInc_eq_maxMinFunctional (G.isHermitian_lapMatrix ℝ)]
    have hBne : ∃ x ∈ B, x ≠ (0 : V → ℝ) := by
      have : Nontrivial B := Module.nontrivial_of_finrank_pos (show 0 < Module.finrank ℝ B by omega)
      obtain ⟨⟨x, hx⟩, hne⟩ := exists_ne (0 : B)
      exact ⟨x, hx, fun h0 ↦ hne (Subtype.ext h0)⟩
    have hinf_ge : (1 : ℝ) ≤ Matrix.subspaceInfNonZero (Matrix.rayleighQuotient (G.lapMatrix ℝ))
        B := by
      rw [Matrix.subspaceInfNonZero_def]
      refine le_csInf (by obtain ⟨x, hx, hne⟩ := hBne; exact ⟨_, x, hx, hne, rfl⟩) ?_
      rintro r ⟨x, hx, hne, rfl⟩
      rw [Matrix.le_rayleighQuotient_iff hne, one_mul]; exact hquad x hx
    have hbdd : BddAbove
        {r : ℝ | ∃ F : Submodule ℝ (V → ℝ), Module.finrank ℝ F = Fintype.card V - D.card ∧
          Matrix.subspaceInfNonZero (Matrix.rayleighQuotient (G.lapMatrix ℝ)) F = r} := by
      obtain ⟨M, hM⟩ := (G.isHermitian_lapMatrix ℝ).bddAbove_rayleighQuotient ⊤
      refine ⟨M, ?_⟩
      rintro r ⟨F, hF, rfl⟩
      have : Nontrivial F := Module.nontrivial_of_finrank_pos (show 0 < Module.finrank ℝ F by omega)
      obtain ⟨⟨x, hx⟩, hne⟩ := exists_ne (0 : F)
      have hxne : x ≠ 0 := fun h0 ↦ hne (Subtype.ext h0)
      rw [Matrix.subspaceInfNonZero_def]
      exact (csInf_le ((G.isHermitian_lapMatrix ℝ).bddBelow_rayleighQuotient F)
        ⟨x, hx, hxne, rfl⟩).trans (hM ⟨x, Submodule.mem_top, hxne, rfl⟩)
    rw [Matrix.maxMinFunctional_def]
    exact hinf_ge.trans (le_csSup hbdd ⟨B, hfinrankB, rfl⟩)
  rw [lapCountLtOne_def]
  have hsub : (Finset.univ.filter fun i : Fin (Fintype.card V) ↦ ascLapEigenvalue G i < 1) ⊆
      Finset.univ.filter fun i : Fin (Fintype.card V) ↦ i.val < D.card := by
    intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    by_contra hge; push Not at hge
    linarith [ascLapEigenvalue_mono G (Fin.mk_le_mk.mpr hge : ⟨D.card, hle⟩ ≤ i)]
  exact (Finset.card_le_card hsub).trans ((Finset.card_le_card_of_injOn
    (fun i : Fin (Fintype.card V) ↦ i.val)
    (fun i hi ↦ Finset.mem_coe.mpr (Finset.mem_range.mpr (by simpa using hi)))
    (fun _ _ _ _ h ↦ Fin.ext h)).trans_eq (Finset.card_range D.card))

/-- **Lemma 2.1 (`lem:dom-lower`)**: For every finite tree `T` of diameter $d$,
$\gamma(T) \ge \lceil(d+1)/3\rceil$. -/
theorem ceilDivThree_diam_le_dominationNumber {T : SimpleGraph V} (hT : T.IsTree) :
    ceilDivThree T.diam ≤ T.dominationNumber := by
  classical
  obtain ⟨u, v, P, hP⟩ := exists_diametralPath hT
  rcases (isDiametralPath_iff T P).mp hP with ⟨_, hPlen, hPdist⟩
  obtain ⟨D, hDdom, hDcard⟩ := T.exists_isDominatingSet_card_eq_dominationNumber
  have hdist_getVert : ∀ i : Fin (T.diam + 1), T.dist u (P.getVert i.val) = i.val := fun i ↦ by
    obtain ⟨h1, h2⟩ := walk_dist_getVert_le P i.val
    have htri := hT.connected.dist_triangle (u := u) (v := P.getVert i.val) (w := v); omega
  let S : V → Finset (Fin (T.diam + 1)) := fun x ↦
    Finset.univ.filter fun i ↦ P.getVert i.val ∈ T.closedNeighborSet x
  have hScard : ∀ x : V, (S x).card ≤ 3 := fun x ↦ by
    by_cases hne : (S x).Nonempty
    · let m := (S x).min' hne
      have hm_le : ∀ i ∈ S x, m.val ≤ i.val := fun i hi ↦ Finset.min'_le (S x) i hi
      have hdist_le_one : ∀ i ∈ S x, T.dist x (P.getVert i.val) ≤ 1 := fun i hi ↦ by
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and,
          SimpleGraph.mem_closedNeighborSet] at hi
        rcases hi with heq | hadj
        · rw [heq, SimpleGraph.dist_self]; omega
        · simpa using SimpleGraph.dist_le (SimpleGraph.Walk.cons hadj .nil)
      have hle_m_add_two : ∀ i ∈ S x, i.val ≤ m.val + 2 := fun i hi ↦ by
        have h1 := hdist_le_one m (Finset.min'_mem (S x) hne)
        have h2 := hdist_le_one i hi; rw [SimpleGraph.dist_comm] at h1
        have htri1 : T.dist (P.getVert m.val) (P.getVert i.val) ≤ 2 :=
          (hT.connected.dist_triangle (v := x)).trans (by omega)
        have htri2 := hT.connected.dist_triangle (u := u) (v := P.getVert m.val)
          (w := P.getVert i.val)
        rw [hdist_getVert i, hdist_getVert m] at htri2; omega
      exact (Finset.card_le_card_of_injOn (fun i : Fin (T.diam + 1) ↦ i.val - m.val)
        (fun i hi ↦ Finset.mem_coe.mpr (Finset.mem_range.mpr
          (by have := hm_le i hi; have := hle_m_add_two i hi; dsimp only; omega)))
        (fun a ha b hb hab ↦ Fin.ext
          (by have := hm_le a ha; have := hm_le b hb; dsimp only at hab; omega))).trans_eq
        (Finset.card_range 3)
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne]; simp
  have hcover : (Finset.univ : Finset (Fin (T.diam + 1))) ⊆ D.biUnion S := by
    intro i _
    by_cases hmem : P.getVert i.val ∈ (D : Set V)
    · exact Finset.mem_biUnion.mpr ⟨P.getVert i.val, hmem, by simp [S]⟩
    · obtain ⟨x, hxD, hadj⟩ := (SimpleGraph.isDominatingSet_iff T (D : Set V)).mp hDdom _ hmem
      exact Finset.mem_biUnion.mpr ⟨x, hxD,
        by simp [S, SimpleGraph.mem_closedNeighborSet, hadj.symm]⟩
  have hcard_le : T.diam + 1 ≤ 3 * D.card := by
    calc T.diam + 1 = (Finset.univ : Finset (Fin (T.diam + 1))).card := by simp
      _ ≤ (D.biUnion S).card := Finset.card_le_card hcover
      _ ≤ ∑ x ∈ D, (S x).card := Finset.card_biUnion_le
      _ ≤ ∑ _x ∈ D, 3 := Finset.sum_le_sum fun x _ ↦ hScard x
      _ = 3 * D.card := by simp [mul_comm]
  rw [ceilDivThree_def, ← hDcard]; omega

/-! ### 2. Lemma 2.2 (`lem:contraction`, GMS) and Corollary 2.3 (`cor:contraction`) -/

private lemma ascLapEigenvalue_le_of_surj_pullback [DecidableEq V] [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (π : V → W) (hπ : Function.Surjective π)
    (hquad : ∀ y : W → ℝ, (y ∘ π) ⬝ᵥ (G.lapMatrix ℝ *ᵥ (y ∘ π)) = y ⬝ᵥ (H.lapMatrix ℝ *ᵥ y))
    (i : Fin (Fintype.card W)) :
    ascLapEigenvalue G (Fin.castLE (Fintype.card_le_of_surjective π hπ) i) ≤
      ascLapEigenvalue H i := by
  let ι : (W → ℝ) →ₗ[ℝ] (V → ℝ) :=
    { toFun := fun y ↦ y ∘ π, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  have hι_inj : Function.Injective ι := fun y₁ y₂ h ↦ by
    ext w; obtain ⟨v, rfl⟩ := hπ w; exact congrFun h v
  have hdot_le : ∀ y : W → ℝ, y ⬝ᵥ y ≤ (ι y) ⬝ᵥ (ι y) := by
    intro y
    change ∑ w : W, y w * y w ≤ ∑ v : V, y (π v) * y (π v)
    rw [← Finset.sum_fiberwise_of_maps_to (g := π) (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _)]
    refine Finset.sum_le_sum fun w _ ↦ ?_
    obtain ⟨v₀, hv₀⟩ := hπ w
    rw [show y w * y w = y (π v₀) * y (π v₀) from by rw [hv₀]]
    exact Finset.single_le_sum (f := fun v : V ↦ y (π v) * y (π v))
      (fun _ _ ↦ mul_self_nonneg _) (by simp [hv₀])
  have hrayleigh : ∀ y : W → ℝ, y ≠ 0 →
      Matrix.rayleighQuotient (G.lapMatrix ℝ) (ι y) ≤
        Matrix.rayleighQuotient (H.lapMatrix ℝ) y := by
    intro y hy
    obtain ⟨w, hw⟩ := Function.ne_iff.mp hy
    have hpos : 0 < y ⬝ᵥ y := lt_of_lt_of_le (mul_self_pos.mpr hw)
      (Finset.single_le_sum (f := fun u : W ↦ y u * y u)
        (fun _ _ ↦ mul_self_nonneg _) (Finset.mem_univ w))
    rw [Matrix.rayleighQuotient_def, Matrix.rayleighQuotient_def]
    have hq : ι y ⬝ᵥ (G.lapMatrix ℝ *ᵥ ι y) = y ⬝ᵥ (H.lapMatrix ℝ *ᵥ y) := hquad y
    rw [hq]
    exact div_le_div_of_nonneg_left (dotProduct_lapMatrix_mulVec_nonneg H y) hpos (hdot_le y)
  have hfinrank_range : Module.finrank ℝ (LinearMap.range ι) = Fintype.card W := by
    rw [LinearMap.finrank_range_of_inj hι_inj, Module.finrank_pi_fintype]; simp
  have hloG : BddBelow {r : ℝ | ∃ x : V → ℝ, x ≠ 0 ∧
      Matrix.rayleighQuotient (G.lapMatrix ℝ) x = r} := by
    simpa [Submodule.mem_top] using (G.isHermitian_lapMatrix ℝ).bddBelow_rayleighQuotient ⊤
  have hloComp : BddBelow {r : ℝ | ∃ y ∈ (⊤ : Submodule ℝ (W → ℝ)), y ≠ 0 ∧
      (Matrix.rayleighQuotient (G.lapMatrix ℝ) ∘ ι) y = r} := by
    obtain ⟨m, hm⟩ := hloG
    exact ⟨m, by
      rintro r ⟨y, _, hy, rfl⟩
      exact hm ⟨ι y, fun h0 ↦ hy (hι_inj (by simpa using h0)), rfl⟩⟩
  have hhiH := (H.isHermitian_lapMatrix ℝ).bddAbove_rayleighQuotient ⊤
  have hfinrank_top : Module.finrank ℝ (⊤ : Submodule ℝ (W → ℝ)) = Fintype.card W := by
    rw [finrank_top, Module.finrank_pi_fintype]; simp
  rw [ascLapEigenvalue_eq_eigenvaluesInc, ascLapEigenvalue_eq_eigenvaluesInc,
    Matrix.IsHermitian.eigenvaluesInc_eq_minMaxFunctional (G.isHermitian_lapMatrix ℝ),
    Matrix.IsHermitian.eigenvaluesInc_eq_minMaxFunctional (H.isHermitian_lapMatrix ℝ)]
  simp only [Fin.val_castLE]
  calc Matrix.minMaxFunctional (Matrix.rayleighQuotient (G.lapMatrix ℝ)) (i.val + 1)
      ≤ Matrix.minMaxSubspaceFunctional (Matrix.rayleighQuotient (G.lapMatrix ℝ))
          (LinearMap.range ι) (i.val + 1) :=
        Matrix.minMaxFunctional_le_minMaxSubspaceFunctional (LinearMap.range ι)
          (Nat.succ_pos _) (by rw [hfinrank_range]; exact i.isLt) hloG
    _ = Matrix.minMaxFunctional (Matrix.rayleighQuotient (G.lapMatrix ℝ) ∘ ι) (i.val + 1) :=
        Matrix.minMaxSubspaceFunctional_range _ hι_inj (i.val + 1)
    _ = Matrix.minMaxSubspaceFunctional (Matrix.rayleighQuotient (G.lapMatrix ℝ) ∘ ι)
        ⊤ (i.val + 1) := (Matrix.minMaxSubspaceFunctional_top _ _).symm
    _ ≤ Matrix.minMaxSubspaceFunctional (Matrix.rayleighQuotient (H.lapMatrix ℝ))
        ⊤ (i.val + 1) :=
        Matrix.minMaxSubspaceFunctional_mono ⊤ (Nat.succ_pos _)
          (by rw [hfinrank_top]; exact i.isLt) (fun y _ hy ↦ hrayleigh y hy) hloComp hhiH
    _ = Matrix.minMaxFunctional (Matrix.rayleighQuotient (H.lapMatrix ℝ)) (i.val + 1) :=
        Matrix.minMaxSubspaceFunctional_top _ _

private lemma dotProduct_lapMatrix_contractCompl [DecidableEq V] {T : SimpleGraph V}
    [DecidableRel T.Adj] (hT : T.IsTree) (E₀ : Finset (Sym2 V))
    [DecidableEq (T.deleteEdges (E₀ : Set (Sym2 V))).ConnectedComponent]
    (y : (T.deleteEdges (E₀ : Set (Sym2 V))).ConnectedComponent → ℝ) :
    let q := (T.deleteEdges (E₀ : Set (Sym2 V))).connectedComponentMk
    (y ∘ q) ⬝ᵥ (T.lapMatrix ℝ *ᵥ (y ∘ q)) = y ⬝ᵥ ((T.contractCompl E₀).lapMatrix ℝ *ᵥ y) := by
  intro q
  rw [dotProduct_lapMatrix_mulVec_eq_half_sum, dotProduct_lapMatrix_mulVec_eq_half_sum]
  congr 1
  rw [← Finset.sum_product', ← Finset.sum_product', Finset.univ_product_univ,
    Finset.univ_product_univ]
  dsimp only [Function.comp_apply]
  let S₁ : Finset (V × V) := Finset.univ.filter fun p ↦ T.Adj p.1 p.2 ∧ q p.1 ≠ q p.2
  let S₂ : Finset ((T.deleteEdges (E₀ : Set (Sym2 V))).ConnectedComponent ×
      (T.deleteEdges (E₀ : Set (Sym2 V))).ConnectedComponent) :=
    Finset.univ.filter fun c ↦ (T.contractCompl E₀).Adj c.1 c.2
  have hL : (∑ p : V × V, if T.Adj p.1 p.2 then (y (q p.1) - y (q p.2)) ^ 2 else 0) =
      ∑ p ∈ S₁, (y (q p.1) - y (q p.2)) ^ 2 := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    by_cases hadj : T.Adj p.1 p.2
    · by_cases hq : q p.1 = q p.2 <;> simp [hadj, hq]
    · simp [hadj]
  have hR : (∑ c : (T.deleteEdges (E₀ : Set (Sym2 V))).ConnectedComponent ×
      (T.deleteEdges (E₀ : Set (Sym2 V))).ConnectedComponent,
      if (T.contractCompl E₀).Adj c.1 c.2 then (y c.1 - y c.2) ^ 2 else 0) =
      ∑ c ∈ S₂, (y c.1 - y c.2) ^ 2 := by rw [Finset.sum_filter]
  rw [hL, hR]
  refine Finset.sum_bij (fun p _ ↦ (q p.1, q p.2)) (fun p hp ↦ ?_) (fun p₁ hp₁ p₂ hp₂ heq ↦ ?_)
    (fun c hc ↦ ?_) (fun _ _ ↦ rfl)
  · simp only [S₁, S₂, Finset.mem_filter, Finset.mem_univ, true_and,
      SimpleGraph.contractCompl_adj] at hp ⊢
    exact ⟨hp.2, p.1, p.2, rfl, rfl, hp.1, by
      by_contra hnot
      exact hp.2 (ConnectedComponent.sound (SimpleGraph.deleteEdges_adj.mpr ⟨hp.1,
        hnot⟩).reachable)⟩
  · simp only [S₁, Finset.mem_filter, Finset.mem_univ, true_and] at hp₁ hp₂
    have hmemE : s(p₁.1, p₁.2) ∈ E₀ := by
      by_contra hnot
      exact hp₁.2 (ConnectedComponent.sound
        (SimpleGraph.deleteEdges_adj.mpr ⟨hp₁.1, hnot⟩).reachable)
    have hend := hT.eq_endpoints_of_connectedComponentMk_deleteEdges_eq E₀ hp₁.1 hmemE hp₂.1
      (Prod.ext_iff.mp heq).1.symm (Prod.ext_iff.mp heq).2.symm
    exact Prod.ext hend.1.symm hend.2.symm
  · simp only [S₂, Finset.mem_filter, Finset.mem_univ, true_and,
    SimpleGraph.contractCompl_adj] at hc
    obtain ⟨hne, u, v, hu, hv, hadj, _⟩ := hc
    exact ⟨(u, v), by
      simp only [S₁, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨hadj, by dsimp only [q]; rw [hu, hv]; exact hne⟩, Prod.ext hu hv⟩

/-- **Generalized contraction monotonicity (`T.contractCompl`)**: for any tree `T` and any edge
subset `E₀`, contracting the complementary edges preserves or increases every ascending Laplacian
eigenvalue. -/
theorem ascLapEigenvalue_le_contractCompl [DecidableEq V] {T : SimpleGraph V}
    [DecidableRel T.Adj] (hT : T.IsTree) (E₀ : Finset (Sym2 V))
    (i : Fin (Fintype.card (T.deleteEdges (E₀ : Set (Sym2 V))).ConnectedComponent)) :
    ascLapEigenvalue T
      (Fin.castLE (Fintype.card_le_of_surjective
        (T.deleteEdges (E₀ : Set (Sym2 V))).connectedComponentMk
        (fun c ↦ Quot.exists_rep c)) i) ≤
      ascLapEigenvalue (T.contractCompl E₀) i := by
  classical
  exact ascLapEigenvalue_le_of_surj_pullback
    (T.deleteEdges (E₀ : Set (Sym2 V))).connectedComponentMk
    (fun c ↦ Quot.exists_rep c) (dotProduct_lapMatrix_contractCompl hT E₀) i

/-- **Spectral count monotonicity under `T.contractCompl`**: contracting complementary edges of a
tree `T` cannot increase $m_T[0,1)$. -/
theorem lapCountLtOne_contractCompl_le [DecidableEq V] {T : SimpleGraph V}
    [DecidableRel T.Adj] (hT : T.IsTree) (E₀ : Finset (Sym2 V)) :
    lapCountLtOne (T.contractCompl E₀) ≤ lapCountLtOne T :=
  lapCountLtOne_le_of_ascLapEigenvalue_le
    (Fintype.card_le_of_surjective _ (fun c ↦ Quot.exists_rep c))
    (ascLapEigenvalue_le_contractCompl hT E₀)

/-- Subtree monotonicity: if `H₀` and `T` are finite trees and `φ : H₀ →g T` is an injective
graph homomorphism, then contracting all edges outside `φ(E(H₀))` produces a tree isomorphic to
`H₀`, so $m_{H_0}[0,1) \le m_T[0,1)$. -/
theorem lapCountLtOne_le_of_tree_hom_injective {H₀ : SimpleGraph W} {T : SimpleGraph V}
    (hH₀ : H₀.IsTree) (hT : T.IsTree) (φ : H₀ →g T) (hφ : Function.Injective φ) :
    lapCountLtOne H₀ ≤ lapCountLtOne T := by
  classical
  let E₀ : Finset (Sym2 V) := H₀.edgeFinset.image (Sym2.map φ)
  let H := T.deleteEdges (E₀ : Set (Sym2 V))
  let q := H.connectedComponentMk
  have hE_sub : E₀ ⊆ T.edgeFinset := fun e he ↦ by
    obtain ⟨e', he', rfl⟩ := Finset.mem_image.mp he
    induction e' using Sym2.ind with
    | _ x y => exact SimpleGraph.mem_edgeFinset.mpr (φ.map_rel (SimpleGraph.mem_edgeFinset.mp he'))
  have hE_card : E₀.card = H₀.edgeFinset.card :=
    Finset.card_image_of_injective _ (Sym2.map.injective hφ)
  let g : W → H.ConnectedComponent := fun w ↦ q (φ w)
  have hg_inj : Function.Injective g := fun x y hxy ↦ by
    by_contra hne
    let P₀ := hH₀.uniquePath x y
    let P : T.Walk (φ x) (φ y) := P₀.map φ
    have hP_path : P.IsPath := by
      rw [SimpleGraph.Walk.isPath_def, SimpleGraph.Walk.support_map]
      exact (hH₀.uniquePath_isPath x y).support_nodup.map hφ
    have hP_len : 0 < P.length := by
      rw [SimpleGraph.Walk.length_map]; by_contra h0
      have hlen0 : P₀.length = 0 := by omega
      exact hne (SimpleGraph.Walk.eq_of_length_eq_zero hlen0)
    obtain ⟨Wwalk⟩ := ConnectedComponent.exact hxy
    let Wpath : T.Path (φ x) (φ y) :=
      (Wwalk.map (SimpleGraph.Hom.ofLE (T.deleteEdges_le _))).toPath
    have hPeq : P = Wpath.1 :=
      (hT.uniquePath_eq_of_isPath hP_path).trans (hT.uniquePath_eq_of_isPath Wpath.2).symm
    obtain ⟨e, es, hes⟩ := List.exists_cons_of_ne_nil (show P.edges ≠ [] by
      intro hemp; have := congrArg List.length hemp; rw [P.length_edges, List.length_nil] at this
      omega)
    have heP : e ∈ P.edges := by rw [hes]; simp
    have heE₀ : e ∈ E₀ := by
      rw [SimpleGraph.Walk.edges_map, List.mem_map] at heP
      obtain ⟨e', he', rfl⟩ := heP
      exact Finset.mem_image.mpr ⟨e', SimpleGraph.mem_edgeFinset.mpr (P₀.edges_subset_edgeSet he'),
        rfl⟩
    have hmem := SimpleGraph.Walk.edges_toPath_subset_edges
      (Wwalk.map (SimpleGraph.Hom.ofLE (T.deleteEdges_le _))) (hPeq ▸ heP)
    rw [SimpleGraph.Walk.edges_map, List.mem_map] at hmem
    obtain ⟨e', he', rfl⟩ := hmem
    have hHedge := Wwalk.edges_subset_edgeSet he'
    rw [SimpleGraph.edgeSet_deleteEdges] at hHedge
    have hmap_id : Sym2.map (SimpleGraph.Hom.ofLE (T.deleteEdges_le (E₀ : Set (Sym2 V)))) e' =
        e' := by simp
    rw [hmap_id] at heE₀; exact hHedge.2 heE₀
  have hcard_eq : Fintype.card H.ConnectedComponent = Fintype.card W := by
    rw [hT.card_contractCompl hE_sub, hE_card, hH₀.card_edgeFinset]
  let e : W ≃ H.ConnectedComponent :=
    Equiv.ofBijective g ((Fintype.bijective_iff_injective_and_card g).mpr ⟨hg_inj, hcard_eq.symm⟩)
  have hiso : H₀ ≃g T.contractCompl E₀ := by
    refine ⟨e, ?_⟩
    intro x y
    simp only [e, Equiv.ofBijective_apply]
    refine ⟨fun hadj ↦ ?_, fun hadj ↦ hT.contractCompl_adj_mk E₀ (φ.map_rel hadj)
      (Finset.mem_image.mpr ⟨s(x, y), SimpleGraph.mem_edgeFinset.mpr hadj, rfl⟩)⟩
    rw [SimpleGraph.contractCompl_adj] at hadj
    obtain ⟨_, a, b, ha, hb, _, hab_E⟩ := hadj
    obtain ⟨e', he', heq⟩ := Finset.mem_image.mp hab_E
    induction e' using Sym2.ind with
    | _ x' y' =>
      have hadj' : H₀.Adj x' y' := SimpleGraph.mem_edgeFinset.mp he'
      rcases Sym2.eq_iff.mp (heq : s(φ x', φ y') = s(a, b)) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rw [hg_inj ha.symm, hg_inj hb.symm]; exact hadj'
      · rw [hg_inj ha.symm, hg_inj hb.symm]; exact hadj'.symm
  rw [Iso.lapCountLtOne_eq hiso]
  exact lapCountLtOne_contractCompl_le hT E₀

/-- Contracting a single edge `e ∈ T.edgeFinset` of a tree `T` produces a tree. -/
theorem isTree_contractEdge [DecidableEq V] {T : SimpleGraph V} [DecidableRel T.Adj]
    (hT : T.IsTree) (e : Sym2 V) :
    (T.contractCompl (T.edgeFinset.erase e)).IsTree :=
  hT.isTree_contractCompl (T.edgeFinset.erase e)

/-- Contracting a single edge `e ∈ T.edgeFinset` of an $n$-vertex tree `T` yields an
$(n - 1)$-vertex tree (Lemma 2.2, first conclusion). -/
theorem card_contractEdge [DecidableEq V] {T : SimpleGraph V} [DecidableRel T.Adj]
    (hT : T.IsTree) {e : Sym2 V} (he : e ∈ T.edgeFinset) :
    Fintype.card (T.deleteEdges ((T.edgeFinset.erase e) : Set (Sym2 V))).ConnectedComponent =
      Fintype.card V - 1 := by
  rw [hT.card_contractCompl (Finset.erase_subset e T.edgeFinset), Finset.card_erase_of_mem he]
  have := hT.card_edgeFinset; have := Finset.card_pos.mpr ⟨e, he⟩; omega

/-- **Lemma 2.2 (`lem:contraction`, Grone–Merris–Sunder)**: If `T` is a tree on $n$ vertices and
$T' = T / e$ is obtained by contracting an edge $e \in E(T)$, then
$\mu_i(T) \le \mu_i(T')$ for all $1 \le i \le n - 1$. -/
theorem ascLapEigenvalue_le_contractEdge [DecidableEq V] {T : SimpleGraph V} [DecidableRel T.Adj]
    (hT : T.IsTree) {e : Sym2 V} (he : e ∈ T.edgeFinset)
    (i : Fin (Fintype.card (T.deleteEdges
      ((T.edgeFinset.erase e) : Set (Sym2 V))).ConnectedComponent)) :
    ascLapEigenvalue T
      (Fin.castLE (by rw [card_contractEdge hT he]; exact Nat.sub_le _ _) i) ≤
      ascLapEigenvalue (T.contractCompl (T.edgeFinset.erase e)) i := by
  have hstep := ascLapEigenvalue_le_contractCompl hT (T.edgeFinset.erase e) i
  have hidx : Fin.castLE (by rw [card_contractEdge hT he]; exact Nat.sub_le _ _) i =
      Fin.castLE (Fintype.card_le_of_surjective
        (T.deleteEdges ((T.edgeFinset.erase e) : Set (Sym2 V))).connectedComponentMk
        (fun c ↦ Quot.exists_rep c)) i := by ext; rfl
  rwa [hidx]

/-- Quotient graph obtained from `G` by contracting the fibers of a partition map `π : U₁ → U₂` to
single vertices (Corollary 2.3, line 265). -/
def quotientByPartition {U₁ U₂ : Type*} (G : SimpleGraph U₁) (π : U₁ → U₂) : SimpleGraph U₂ where
  Adj w₁ w₂ := w₁ ≠ w₂ ∧ ∃ u v : U₁, π u = w₁ ∧ π v = w₂ ∧ G.Adj u v
  symm := ⟨fun _ _ ⟨hne, u, v, hu, hv, hadj⟩ ↦ ⟨hne.symm, v, u, hv, hu, hadj.symm⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Definitional adjacency characterization of `quotientByPartition`. -/
@[simp]
theorem quotientByPartition_adj {U₁ U₂ : Type*} (G : SimpleGraph U₁) (π : U₁ → U₂) (w₁ w₂ : U₂) :
    (quotientByPartition G π).Adj w₁ w₂ ↔
      w₁ ≠ w₂ ∧ ∃ u v : U₁, π u = w₁ ∧ π v = w₂ ∧ G.Adj u v :=
  Iff.rfl

private noncomputable def contractComplIsoQuotientByPartition [DecidableEq W]
    {T : SimpleGraph V} [DecidableRel T.Adj] (π : V → W) (hπ : Function.Surjective π)
    (hconn : ∀ w : W, (T.induce (π ⁻¹' {w})).Connected) :
    let E₀ : Finset (Sym2 V) :=
      @Finset.filter _ (fun e : Sym2 V ↦ e.lift ⟨fun u v ↦ π u ≠ π v, fun _ _ ↦ propext ne_comm⟩)
        (Classical.decPred _) T.edgeFinset
    T.contractCompl E₀ ≃g quotientByPartition T π := by
  classical
  let P : Sym2 V → Prop := fun e ↦ e.lift ⟨fun u v ↦ π u ≠ π v, fun _ _ ↦ propext ne_comm⟩
  let E₀ : Finset (Sym2 V) := @Finset.filter _ P (Classical.decPred _) T.edgeFinset
  let H := T.deleteEdges (E₀ : Set (Sym2 V))
  have hmemE₀ : ∀ u v : V, s(u, v) ∈ E₀ ↔ T.Adj u v ∧ π u ≠ π v := fun u v ↦ by
    simp [E₀, P, SimpleGraph.mem_edgeFinset]
  have hsame : ∀ u v : V, H.Reachable u v ↔ π u = π v := by
    intro u v
    constructor
    · rintro ⟨w⟩
      induction w with
      | nil => rfl
      | @cons a b c hab _ ih =>
        rw [SimpleGraph.deleteEdges_adj] at hab
        have hpi : π a = π b := by
          by_contra hne; exact hab.2 ((hmemE₀ a b).mpr ⟨hab.1, hne⟩)
        exact hpi.trans ih
    · intro hpi
      obtain ⟨w⟩ := hconn (π u) ⟨u, rfl⟩ ⟨v, hpi.symm⟩
      have hmap : ∀ {x y : π ⁻¹' {π u}}, (T.induce (π ⁻¹' {π u})).Adj x y → H.Adj x.1 y.1 := by
        intro x y hxy
        rw [SimpleGraph.deleteEdges_adj]
        exact ⟨hxy, fun hmem ↦ ((hmemE₀ x.1 y.1).mp hmem).2 (x.2.trans y.2.symm)⟩
      exact ⟨w.map ⟨Subtype.val, fun {_ _} hxy ↦ hmap hxy⟩⟩
  let toFun : H.ConnectedComponent → W := Quot.lift π fun a b hab ↦ (hsame a b).mp hab
  have htoFun_bij : Function.Bijective toFun := by
    refine ⟨fun c₁ c₂ h ↦ ?_, fun w ↦ ?_⟩
    · obtain ⟨u, rfl⟩ := Quot.exists_rep c₁
      obtain ⟨v, rfl⟩ := Quot.exists_rep c₂
      exact ConnectedComponent.sound ((hsame u v).mpr h)
    · obtain ⟨v, rfl⟩ := hπ w
      exact ⟨H.connectedComponentMk v, rfl⟩
  refine ⟨Equiv.ofBijective toFun htoFun_bij, ?_⟩
  intro c₁ c₂
  obtain ⟨u₁, rfl⟩ := Quot.exists_rep c₁
  obtain ⟨u₂, rfl⟩ := Quot.exists_rep c₂
  change (quotientByPartition T π).Adj (π u₁) (π u₂) ↔
    (T.contractCompl E₀).Adj (H.connectedComponentMk u₁) (H.connectedComponentMk u₂)
  rw [quotientByPartition_adj, SimpleGraph.contractCompl_adj]
  constructor
  · rintro ⟨hne, a, b, ha, hb, hadj⟩
    refine ⟨fun h ↦ hne ((hsame u₁ u₂).mp (ConnectedComponent.exact h)), a, b,
      ConnectedComponent.sound ((hsame a u₁).mpr ha),
      ConnectedComponent.sound ((hsame b u₂).mpr hb),
      hadj, (hmemE₀ a b).mpr ⟨hadj, by rw [ha, hb]; exact hne⟩⟩
  · rintro ⟨hne, a, b, ha, hb, hadj, _⟩
    refine ⟨fun h ↦ hne (ConnectedComponent.sound ((hsame u₁ u₂).mpr h)), a, b,
      (hsame a u₁).mp (ConnectedComponent.exact ha),
      (hsame b u₂).mp (ConnectedComponent.exact hb), hadj⟩

/-- **Corollary 2.3 (`cor:contraction`), part 1**: Contracting each block of a partition of a tree
`T` into nonempty connected subsets yields a tree. -/
theorem isTree_quotientByPartition {U₁ U₂ : Type*} [Finite U₁] [Finite U₂] {T : SimpleGraph U₁}
    (hT : T.IsTree) (π : U₁ → U₂) (hπ : Function.Surjective π)
    (hconn : ∀ w : U₂, (T.induce (π ⁻¹' {w})).Connected) :
    (quotientByPartition T π).IsTree := by
  classical
  have := Fintype.ofFinite U₁
  have := Fintype.ofFinite U₂
  exact (contractComplIsoQuotientByPartition π hπ hconn).isTree_iff.mp (hT.isTree_contractCompl _)

/-- Ascending Laplacian eigenvalue monotonicity under contracting connected partition blocks of a
tree `T`. -/
theorem ascLapEigenvalue_le_quotientByPartition {T : SimpleGraph V} (hT : T.IsTree) (π : V → W)
    (hπ : Function.Surjective π) (hconn : ∀ w : W, (T.induce (π ⁻¹' {w})).Connected)
    (i : Fin (Fintype.card W)) :
    ascLapEigenvalue T (Fin.castLE (Fintype.card_le_of_surjective π hπ) i) ≤
      ascLapEigenvalue (quotientByPartition T π) i := by
  classical
  let E₀ : Finset (Sym2 V) :=
    @Finset.filter _ (fun e : Sym2 V ↦ e.lift ⟨fun u v ↦ π u ≠ π v, fun _ _ ↦ propext ne_comm⟩)
      (Classical.decPred _) T.edgeFinset
  let iso := contractComplIsoQuotientByPartition π hπ hconn
  rw [ascLapEigenvalue_reindex iso i]
  have hstep := ascLapEigenvalue_le_contractCompl hT E₀
    (Fin.cast (Fintype.card_congr iso.toEquiv.symm) i)
  have hidx : Fin.castLE (Fintype.card_le_of_surjective π hπ) i =
      Fin.castLE (Fintype.card_le_of_surjective
        (T.deleteEdges (E₀ : Set (Sym2 V))).connectedComponentMk (fun c ↦ Quot.exists_rep c))
        (Fin.cast (Fintype.card_congr iso.toEquiv.symm) i) := by
    ext; rfl
  rwa [hidx]

/-- **Corollary 2.3 (`cor:contraction`), part 2**: If $V(T)$ is partitioned into nonempty connected
subsets via `π : V → W` and $T_0 = \mathrm{quotientByPartition}\,T\,\pi$, then
$m_{T_0}[0,1) \le m_T[0,1)$. -/
theorem lapCountLtOne_quotientByPartition_le {T : SimpleGraph V} (hT : T.IsTree) (π : V → W)
    (hπ : Function.Surjective π) (hconn : ∀ w : W, (T.induce (π ⁻¹' {w})).Connected) :
    lapCountLtOne (quotientByPartition T π) ≤ lapCountLtOne T :=
  lapCountLtOne_le_of_ascLapEigenvalue_le
    (Fintype.card_le_of_surjective π hπ)
    (ascLapEigenvalue_le_quotientByPartition hT π hπ hconn)

/-! ### 3. Path Laplacian Spectrum and Lemma 2.4 (`lem:spectral-lower`) -/

private noncomputable def pathCosVec (n : ℕ) (j : Fin n) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun x : Fin n ↦
    Real.cos (Real.pi * (j.val : ℝ) * (2 * (x.val : ℝ) + 1) / (2 * (n : ℝ)))

private lemma pathCosVec_eig (n : ℕ) (j : Fin n) :
    (pathGraph n).lapMatrix ℝ *ᵥ (pathCosVec n j).ofLp =
      (2 - 2 * Real.cos (Real.pi * (j.val : ℝ) / (n : ℝ))) • (pathCosVec n j).ofLp := by
  have hn : 0 < n := Nat.pos_of_ne_zero (by rintro rfl; exact Fin.elim0 j)
  ext x; rw [SimpleGraph.lapMatrix_mulVec_apply']
  set θ : ℝ := Real.pi * (j.val : ℝ) / (n : ℝ)
  have hcos_id : ∀ α : ℝ,
      Real.cos (α - θ) + Real.cos (α + θ) = 2 * Real.cos α * Real.cos θ := fun α ↦ by
    rw [Real.cos_sub, Real.cos_add]; ring
  have hv_apply : ∀ y : Fin n, (pathCosVec n j).ofLp y = Real.cos (((y.val : ℝ) + 1 / 2) * θ) :=
    fun y ↦ by
      change Real.cos (Real.pi * (j.val : ℝ) * (2 * (y.val : ℝ) + 1) / (2 * (n : ℝ))) = _
      congr 1; simp only [θ]; field_simp
  simp only [Pi.smul_apply, smul_eq_mul, hv_apply x]
  by_cases hn1 : n = 1
  · subst hn1
    have hnb : (pathGraph 1).neighborFinset x = ∅ := by
      ext y; simp only [SimpleGraph.mem_neighborFinset, SimpleGraph.pathGraph_adj,
        Finset.notMem_empty, iff_false]; omega
    have hj0 : j.val = 0 := Nat.lt_one_iff.mp j.isLt
    rw [hnb, Finset.sum_empty]; simp [θ]
  · by_cases hx0 : x.val = 0
    · have hnb : (pathGraph n).neighborFinset x = {⟨1, by omega⟩} := by
        ext y; simp only [SimpleGraph.mem_neighborFinset, SimpleGraph.pathGraph_adj,
          Finset.mem_singleton, Fin.ext_iff]; omega
      rw [hnb, Finset.sum_singleton, hv_apply ⟨1, by omega⟩]
      have h1 := hcos_id (θ / 2)
      rw [show θ / 2 - θ = -(θ / 2) by ring, Real.cos_neg,
        show θ / 2 + θ = ((1 : ℝ) + 1 / 2) * θ by ring] at h1
      rw [show ((x.val : ℝ) + 1 / 2) * θ = θ / 2 by rw [hx0]; simp; ring]
      simp only [Nat.cast_one]; linarith
    · by_cases hxlast : x.val = n - 1
      · have hnb : (pathGraph n).neighborFinset x = {⟨n - 2, by omega⟩} := by
          ext y; simp only [SimpleGraph.mem_neighborFinset, SimpleGraph.pathGraph_adj,
            Finset.mem_singleton, Fin.ext_iff]; omega
        rw [hnb, Finset.sum_singleton, hv_apply ⟨n - 2, by omega⟩]
        have h1 := hcos_id (((n : ℝ) - 1 / 2) * θ)
        have hx' : ((x.val : ℝ) + 1 / 2) * θ = ((n : ℝ) - 1 / 2) * θ := by
          rw [show (x.val : ℝ) = (n : ℝ) - 1 by rw [hxlast, Nat.cast_sub (by omega : 1 ≤ n)]; simp]
          ring
        have hm1' : (((n - 2 : ℕ) : ℝ) + 1 / 2) * θ = ((n : ℝ) - 1 / 2) * θ - θ := by
          rw [Nat.cast_sub (by omega : 2 ≤ n)]; push_cast; ring
        have hplus : Real.cos (((n : ℝ) - 1 / 2) * θ + θ) =
            Real.cos (((n : ℝ) - 1 / 2) * θ) := by
          have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
          have ha : ((n : ℝ) - 1 / 2) * θ + θ = (j.val : ℝ) * Real.pi + θ / 2 := by
            simp only [θ]; field_simp; ring
          have hb : ((n : ℝ) - 1 / 2) * θ = (j.val : ℝ) * Real.pi - θ / 2 := by
            simp only [θ]; field_simp
          rw [ha, hb, Real.cos_add, Real.cos_sub, Real.sin_nat_mul_pi]; ring
        rw [hx', hm1']; linarith
      · have hnb : (pathGraph n).neighborFinset x =
            {⟨x.val - 1, by omega⟩, ⟨x.val + 1, by omega⟩} := by
          ext y; simp only [SimpleGraph.mem_neighborFinset, SimpleGraph.pathGraph_adj,
            Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]; omega
        have hne : (⟨x.val - 1, by omega⟩ : Fin n) ≠ ⟨x.val + 1, by omega⟩ :=
          fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega
        rw [hnb, Finset.sum_pair hne, hv_apply ⟨x.val - 1, by omega⟩,
          hv_apply ⟨x.val + 1, by omega⟩]
        have h1 := hcos_id (((x.val : ℝ) + 1 / 2) * θ)
        have hsub : (((x.val - 1 : ℕ) : ℝ) + 1 / 2) * θ = ((x.val : ℝ) + 1 / 2) * θ - θ := by
          rw [Nat.cast_sub (by omega : 1 ≤ x.val)]; push_cast; ring
        have hadd : (((x.val + 1 : ℕ) : ℝ) + 1 / 2) * θ = ((x.val : ℝ) + 1 / 2) * θ + θ := by
          push_cast; ring
        rw [hsub, hadd]; linarith

private lemma pathCosVec_ne_zero (n : ℕ) (j : Fin n) : pathCosVec n j ≠ 0 := by
  have hn : 0 < n := Nat.pos_of_ne_zero (by rintro rfl; exact Fin.elim0 j)
  intro h0
  have hval : Real.cos (Real.pi * (j.val : ℝ) / (2 * (n : ℝ))) = 0 := by
    simpa [pathCosVec] using congrFun (congrArg WithLp.ofLp h0) ⟨0, hn⟩
  have hpos : 0 < Real.cos (Real.pi * (j.val : ℝ) / (2 * (n : ℝ))) :=
    Real.cos_pos_of_mem_Ioo ⟨by
      have : (0 : ℝ) ≤ Real.pi * (j.val : ℝ) / (2 * (n : ℝ)) := by positivity
      linarith [Real.pi_pos], by
      have hjn : (j.val : ℝ) < (n : ℝ) := by exact_mod_cast j.isLt
      rw [div_lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * n) (by norm_num : (0 : ℝ) < 2)]
      nlinarith [Real.pi_pos]⟩
  linarith

private lemma pathLapEig_strictMono (n : ℕ) :
    StrictMono (fun j : Fin n ↦ 2 - 2 * Real.cos (Real.pi * (j.val : ℝ) / (n : ℝ))) := by
  intro a b hab
  have hn : 0 < n := Nat.pos_of_ne_zero (by rintro rfl; exact Fin.elim0 a)
  have hmem : ∀ x : Fin n, Real.pi * (x.val : ℝ) / (n : ℝ) ∈ Set.Icc 0 Real.pi := fun x ↦
    ⟨by positivity, by
      have hx : (x.val : ℝ) ≤ (n : ℝ) := by exact_mod_cast x.isLt.le
      rw [div_le_iff₀ (by exact_mod_cast hn : (0 : ℝ) < n)]; nlinarith [Real.pi_pos]⟩
  have hlt : Real.pi * (a.val : ℝ) / (n : ℝ) < Real.pi * (b.val : ℝ) / (n : ℝ) :=
    div_lt_div_of_pos_right (by
      have hab' : (a.val : ℝ) < (b.val : ℝ) := by exact_mod_cast hab
      nlinarith [Real.pi_pos]) (by exact_mod_cast hn : (0 : ℝ) < n)
  linarith [Real.strictAntiOn_cos (hmem a) (hmem b) hlt]

private lemma pathCosVec_orthonormal (n : ℕ) :
    Orthonormal ℝ (fun j : Fin n ↦ (‖pathCosVec n j‖)⁻¹ • pathCosVec n j) := by
  rw [orthonormal_iff_ite]; intro i j
  by_cases hij : i = j
  · subst hij
    have hnorm : ‖pathCosVec n i‖ ≠ 0 := norm_ne_zero_iff.mpr (pathCosVec_ne_zero n i)
    simp only [↓reduceIte, inner_smul_left, inner_smul_right, conj_trivial,
      real_inner_self_eq_norm_sq]; field_simp
  · simp only [hij, ↓reduceIte, inner_smul_left, inner_smul_right, conj_trivial]
    let d : Fin n → ℝ := fun r ↦ 2 - 2 * Real.cos (Real.pi * (r.val : ℝ) / (n : ℝ))
    have hsymm : ((pathGraph n).lapMatrix ℝ).IsSymm := (pathGraph n).isHermitian_lapMatrix ℝ
    have hdot : (pathCosVec n i).ofLp ⬝ᵥ (pathCosVec n j).ofLp = 0 := by
      have h1 : d i * ((pathCosVec n i).ofLp ⬝ᵥ (pathCosVec n j).ofLp) =
          d j * ((pathCosVec n i).ofLp ⬝ᵥ (pathCosVec n j).ofLp) := by
        calc d i * ((pathCosVec n i).ofLp ⬝ᵥ (pathCosVec n j).ofLp)
            = (d i • (pathCosVec n i).ofLp) ⬝ᵥ (pathCosVec n j).ofLp := by
              rw [smul_dotProduct, smul_eq_mul]
          _ = ((pathGraph n).lapMatrix ℝ *ᵥ (pathCosVec n i).ofLp) ⬝ᵥ (pathCosVec n j).ofLp := by
              rw [pathCosVec_eig n i]
          _ = (pathCosVec n i).ofLp ⬝ᵥ ((pathGraph n).lapMatrix ℝ *ᵥ (pathCosVec n j).ofLp) := by
              rw [dotProduct_mulVec, ← Matrix.mulVec_transpose, hsymm]
          _ = d j * ((pathCosVec n i).ofLp ⬝ᵥ (pathCosVec n j).ofLp) := by
              rw [pathCosVec_eig n j, dotProduct_smul, smul_eq_mul]
      exact (mul_eq_zero.mp (by linarith : (d i - d j) * _ = 0)).resolve_left
        (sub_ne_zero.mpr fun h ↦ hij ((pathLapEig_strictMono n).injective h))
    have hinner0 : inner ℝ (pathCosVec n i) (pathCosVec n j) = 0 := by
      rw [EuclideanSpace.inner_eq_star_dotProduct]; simpa [dotProduct, mul_comm] using hdot
    rw [hinner0, mul_zero, mul_zero]

/-- Exact ascending Laplacian eigenvalues of the path graph $P_n$:
$\mu_{k+1}(P_n) = 2 - 2\cos(k\pi / n)$ for $0 \le k < n$. -/
theorem ascLapEigenvalue_pathGraph (n : ℕ) (k : Fin (Fintype.card (Fin n))) :
    ascLapEigenvalue (pathGraph n) k = 2 - 2 * Real.cos (Real.pi * (k.val : ℝ) / (n : ℝ)) := by
  let d : Fin n → ℝ := fun j ↦ 2 - 2 * Real.cos (Real.pi * (j.val : ℝ) / (n : ℝ))
  let bvec : Fin n → EuclideanSpace ℝ (Fin n) := fun j ↦ (‖pathCosVec n j‖)⁻¹ • pathCosVec n j
  let U : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j ↦ (bvec j).ofLp i
  have hU : Uᴴ * U = 1 := by
    ext i j
    have hinner : inner ℝ (bvec j) (bvec i) = if j = i then (1 : ℝ) else 0 :=
      (orthonormal_iff_ite.mp (pathCosVec_orthonormal n)) j i
    rw [EuclideanSpace.inner_eq_star_dotProduct] at hinner
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, star_trivial, U, Matrix.of_apply,
      Matrix.one_apply]
    rw [show ∑ x : Fin n, (bvec i).ofLp x * (bvec j).ofLp x = if j = i then 1 else 0 by
      simpa [dotProduct, mul_comm] using hinner]
    by_cases h : i = j <;> simp [h, eq_comm]
  have hdiag : Uᴴ * (pathGraph n).lapMatrix ℝ * U = Matrix.diagonal d := by
    have hLU : (pathGraph n).lapMatrix ℝ * U = U * Matrix.diagonal d := by
      ext i j
      have heig : (pathGraph n).lapMatrix ℝ *ᵥ (bvec j).ofLp = d j • (bvec j).ofLp := by
        change (pathGraph n).lapMatrix ℝ *ᵥ ((‖pathCosVec n j‖)⁻¹ • (pathCosVec n j).ofLp) = _
        rw [Matrix.mulVec_smul, pathCosVec_eig n j, smul_comm]; rfl
      rw [Matrix.mul_diagonal]; simp only [Matrix.mul_apply, U, Matrix.of_apply]
      simpa [Matrix.mulVec, dotProduct, mul_comm] using congrFun heig i
    rw [Matrix.mul_assoc, hLU, ← Matrix.mul_assoc, hU, Matrix.one_mul]
  have hL := (pathGraph n).isHermitian_lapMatrix ℝ
  have hD : (Matrix.diagonal d).IsHermitian :=
    Matrix.isHermitian_diagonal_of_self_adjoint d (by ext; simp)
  rw [ascLapEigenvalue_eq_eigenvaluesInc]
  calc hL.eigenvaluesInc k
      = (Matrix.isHermitian_conjTranspose_mul_mul U hL).eigenvaluesInc k :=
        (hL.eigenvaluesInc_conjTranspose_mul_mul_of_unitary hU k).symm
    _ = hD.eigenvaluesInc k := congrFun (Matrix.IsHermitian.eigenvaluesInc_congr hdiag _ hD) k
    _ = d (Fin.cast (Fintype.card_fin n) k) :=
        hD.eigenvaluesInc_diagonal (pathLapEig_strictMono n).monotone k
    _ = 2 - 2 * Real.cos (Real.pi * (k.val : ℝ) / (n : ℝ)) := rfl

/-- **Path spectral count (Lemma 3.2, first part)**: for every $n \in \mathbb{N}$,
$m_{P_n}[0,1) = \lfloor(n+2)/3\rfloor$ (which equals $\lceil n/3 \rceil$ for all $n \ge 1$). -/
theorem lapCountLtOne_pathGraph (n : ℕ) :
    lapCountLtOne (pathGraph n) = (n + 2) / 3 := by
  classical
  rw [lapCountLtOne_def]
  have hiff : ∀ k : Fin (Fintype.card (Fin n)),
      ascLapEigenvalue (pathGraph n) k < 1 ↔ 3 * k.val < n := by
    intro k
    have hklt : k.val < n := by simpa using k.isLt
    have hn : 0 < n := by omega
    rw [ascLapEigenvalue_pathGraph]
    have hcos_eq : (2 : ℝ) - 2 * Real.cos (Real.pi * (k.val : ℝ) / (n : ℝ)) < 1 ↔
        Real.cos (Real.pi / 3) < Real.cos (Real.pi * (k.val : ℝ) / (n : ℝ)) := by
      rw [Real.cos_pi_div_three]; constructor <;> intro h <;> linarith
    rw [hcos_eq]
    have hmem1 : Real.pi / 3 ∈ Set.Icc 0 Real.pi :=
      ⟨by positivity, by linarith [Real.pi_pos]⟩
    have hmem2 : Real.pi * (k.val : ℝ) / (n : ℝ) ∈ Set.Icc 0 Real.pi := by
      refine ⟨by positivity, ?_⟩
      have hkn : (k.val : ℝ) ≤ (n : ℝ) := by exact_mod_cast hklt.le
      rw [div_le_iff₀ (by exact_mod_cast hn : (0 : ℝ) < n)]
      nlinarith [Real.pi_pos]
    rw [Real.strictAntiOn_cos.lt_iff_gt hmem1 hmem2]
    have hdiv : Real.pi * (k.val : ℝ) / (n : ℝ) < Real.pi / 3 ↔ 3 * (k.val : ℝ) < (n : ℝ) := by
      rw [div_lt_div_iff₀ (by exact_mod_cast hn : (0 : ℝ) < n) (by norm_num : (0 : ℝ) < 3)]
      constructor <;> intro h <;> nlinarith [Real.pi_pos]
    rw [hdiv]; exact_mod_cast Iff.rfl
  have hfilter :
      (Finset.univ.filter fun k : Fin (Fintype.card (Fin n)) ↦
        ascLapEigenvalue (pathGraph n) k < 1) =
      Finset.univ.filter fun k : Fin (Fintype.card (Fin n)) ↦ k.val < (n + 2) / 3 := by
    ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, hiff k]; omega
  rw [hfilter]
  exact (Finset.card_bij (fun (k : Fin (Fintype.card (Fin n))) _ ↦ k.val)
    (fun k hk ↦ Finset.mem_range.mpr (by simpa using hk)) (fun _ _ _ _ h ↦ Fin.ext h)
    (fun m hm ↦ ⟨⟨m, by rw [Finset.mem_range] at hm; simp; omega⟩,
      by rw [Finset.mem_range] at hm; simpa using hm, rfl⟩)).trans (Finset.card_range _)

/-- For every $d \in \mathbb{N}$, $m_{P_{d+1}}[0,1) = \lceil(d+1)/3\rceil$. -/
theorem lapCountLtOne_pathGraph_succ (d : ℕ) :
    lapCountLtOne (pathGraph (d + 1)) = ceilDivThree d := by
  rw [lapCountLtOne_pathGraph, ceilDivThree_def]

/-- **Lemma 2.4 (`lem:spectral-lower`, Guo–Xue–Liu)**: If `T` is a tree of diameter $d$, then
$m_T[0,1) \ge \lceil(d+1)/3\rceil$. -/
theorem ceilDivThree_diam_le_lapCountLtOne {T : SimpleGraph V} (hT : T.IsTree) :
    ceilDivThree T.diam ≤ lapCountLtOne T := by
  obtain ⟨u, v, P, hP⟩ := exists_diametralPath hT
  rw [isDiametralPath_iff] at hP
  rcases hP with ⟨hPpath, hPlen, _⟩
  let φ : pathGraph (P.length + 1) →g T :=
    { toFun := fun i ↦ P.getVert i.val
      map_rel' := by
        intro i j hij
        rw [SimpleGraph.pathGraph_adj] at hij
        rcases hij with h | h
        · rw [show P.getVert j.val = P.getVert (i.val + 1) by rw [← h]]
          exact P.adj_getVert_succ (by omega)
        · rw [show P.getVert i.val = P.getVert (j.val + 1) by rw [← h]]
          exact (P.adj_getVert_succ (by omega)).symm }
  have hφ : Function.Injective φ := fun i j hij ↦
    Fin.ext (hPpath.getVert_injOn (Nat.le_of_lt_succ i.isLt) (Nat.le_of_lt_succ j.isLt) hij)
  rw [← hPlen, ← lapCountLtOne_pathGraph_succ]
  exact lapCountLtOne_le_of_tree_hom_injective (isTree_pathGraph.mpr (Nat.succ_ne_zero _)) hT φ hφ

/-! ### 4. Disjoint Union Spectrum, Lemma 2.5 (`lem:joining-eigenvalue-one`), and Lemma 2.6 -/

private lemma degree_sum_inl {U₁ U₂ : Type*} (G₁ : SimpleGraph U₁) (G₂ : SimpleGraph U₂) (u : U₁)
    [Fintype ((G₁ ⊕g G₂).neighborSet (.inl u))] [Fintype (G₁.neighborSet u)] :
    (G₁ ⊕g G₂).degree (.inl u) = G₁.degree u := by
  rw [SimpleGraph.degree, SimpleGraph.degree, SimpleGraph.neighborFinset,
    SimpleGraph.neighborFinset, Set.toFinset_card, Set.toFinset_card,
    Fintype.card_eq_nat_card, Fintype.card_eq_nat_card]
  exact Nat.card_congr
    { toFun := fun ⟨x, hx⟩ ↦ match x, hx with | .inl v, hv => ⟨v, hv⟩
      invFun := fun ⟨v, hv⟩ ↦ ⟨.inl v, hv⟩
      left_inv := fun ⟨x, hx⟩ ↦ by cases x with | inl v => rfl | inr w => cases hx
      right_inv := fun ⟨_, _⟩ ↦ rfl }

private lemma degree_sum_inr {U₁ U₂ : Type*} (G₁ : SimpleGraph U₁) (G₂ : SimpleGraph U₂) (w : U₂)
    [Fintype ((G₁ ⊕g G₂).neighborSet (.inr w))] [Fintype (G₂.neighborSet w)] :
    (G₁ ⊕g G₂).degree (.inr w) = G₂.degree w := by
  rw [SimpleGraph.degree, SimpleGraph.degree, SimpleGraph.neighborFinset,
    SimpleGraph.neighborFinset, Set.toFinset_card, Set.toFinset_card,
    Fintype.card_eq_nat_card, Fintype.card_eq_nat_card]
  exact Nat.card_congr
    { toFun := fun ⟨x, hx⟩ ↦ match x, hx with | .inr z, hz => ⟨z, hz⟩
      invFun := fun ⟨z, hz⟩ ↦ ⟨.inr z, hz⟩
      left_inv := fun ⟨x, hx⟩ ↦ by cases x with | inl u => cases hx | inr z => rfl
      right_inv := fun ⟨_, _⟩ ↦ rfl }

private lemma lapMatrix_sum_eq_fromBlocks [DecidableEq V] [DecidableEq W]
    (G₁ : SimpleGraph V) (G₂ : SimpleGraph W) [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] :
    (G₁ ⊕g G₂).lapMatrix ℝ = Matrix.fromBlocks (G₁.lapMatrix ℝ) 0 0 (G₂.lapMatrix ℝ) := by
  ext a b
  cases a with
  | inl u =>
    cases b with
    | inl v =>
      simp [SimpleGraph.lapMatrix, SimpleGraph.degMatrix, SimpleGraph.adjMatrix,
        Matrix.diagonal_apply, degree_sum_inl]
    | inr w => simp [SimpleGraph.lapMatrix, SimpleGraph.degMatrix, SimpleGraph.adjMatrix]
  | inr w =>
    cases b with
    | inl u => simp [SimpleGraph.lapMatrix, SimpleGraph.degMatrix, SimpleGraph.adjMatrix]
    | inr z =>
      simp [SimpleGraph.lapMatrix, SimpleGraph.degMatrix, SimpleGraph.adjMatrix,
        Matrix.diagonal_apply, degree_sum_inr]

private lemma multiset_map_ascLapEigenvalue_eq_roots_charpoly [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    Multiset.map (ascLapEigenvalue G) Finset.univ.val = ((G.lapMatrix ℝ).charpoly).roots := by
  have hL := G.isHermitian_lapMatrix ℝ
  have hroots : ((G.lapMatrix ℝ).charpoly).roots = Multiset.map hL.eigenvalues Finset.univ.val := by
    have hcp : (G.lapMatrix ℝ).charpoly =
        ∏ i : V, (Polynomial.X - Polynomial.C (hL.eigenvalues i)) := by
      simpa only [RCLike.ofReal_real_eq_id, id_eq] using hL.charpoly_eq
    rw [hcp, Polynomial.roots_prod _ _ (Finset.prod_ne_zero_iff.mpr fun i _ ↦
      Polynomial.X_sub_C_ne_zero _)]
    simp [Polynomial.roots_X_sub_C]
  rw [hroots]
  let e : Fin (Fintype.card V) ≃ V :=
    Fin.revPerm.trans (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V)))
  have hbij : Multiset.map e Finset.univ.val = (Finset.univ : Finset V).val := by
    have h1 := congrArg Finset.val (Finset.map_univ_equiv e)
    simpa only [Finset.map_val, Equiv.coe_toEmbedding] using h1
  rw [← hbij, Multiset.map_map]
  refine Multiset.map_congr rfl fun i _ ↦ ?_
  simp only [Function.comp_apply, e, Equiv.trans_apply, Fin.revPerm_apply,
    hL.eigenvalues_apply_equivOfCardEq, ascLapEigenvalue_eq_eigenvaluesInc,
    Matrix.IsHermitian.eigenvaluesInc_def]

/-- For any set `I ⊆ ℝ`, $m_{G_1 \cup G_2} I = m_{G_1} I + m_{G_2} I$. -/
theorem lapCountIn_sum (G₁ : SimpleGraph V) (G₂ : SimpleGraph W) (I : Set ℝ) :
    lapCountIn (G₁ ⊕g G₂) I = lapCountIn G₁ I + lapCountIn G₂ I := by
  classical
  rw [lapCountIn_def, lapCountIn_def, lapCountIn_def,
    card_filter_ascLapEigenvalue_eq_countP, card_filter_ascLapEigenvalue_eq_countP,
    card_filter_ascLapEigenvalue_eq_countP]
  have hchar : ((G₁ ⊕g G₂).lapMatrix ℝ).charpoly =
      (G₁.lapMatrix ℝ).charpoly * (G₂.lapMatrix ℝ).charpoly := by
    rw [lapMatrix_sum_eq_fromBlocks, Matrix.charpoly_fromBlocks_zero₁₂]
  have hms : Multiset.map (ascLapEigenvalue (G₁ ⊕g G₂)) Finset.univ.val =
      Multiset.map (ascLapEigenvalue G₁) Finset.univ.val +
        Multiset.map (ascLapEigenvalue G₂) Finset.univ.val := by
    rw [multiset_map_ascLapEigenvalue_eq_roots_charpoly,
      multiset_map_ascLapEigenvalue_eq_roots_charpoly,
      multiset_map_ascLapEigenvalue_eq_roots_charpoly, hchar,
      Polynomial.roots_mul (mul_ne_zero (Matrix.charpoly_monic _).ne_zero
        (Matrix.charpoly_monic _).ne_zero)]
  rw [hms, Multiset.countP_add]

/-- $m_{G_1 \cup G_2}[0,1) = m_{G_1}[0,1) + m_{G_2}[0,1)$. -/
theorem lapCountLtOne_sum (G₁ : SimpleGraph V) (G₂ : SimpleGraph W) :
    lapCountLtOne (G₁ ⊕g G₂) = lapCountLtOne G₁ + lapCountLtOne G₂ := by
  rw [← lapCountIn_Ico_zero_one, ← lapCountIn_Ico_zero_one, ← lapCountIn_Ico_zero_one]
  exact lapCountIn_sum G₁ G₂ (Set.Ico 0 1)

/-- $m_{G_1 \cup G_2}(1) = m_{G_1}(1) + m_{G_2}(1)$. -/
theorem lapMultOne_sum (G₁ : SimpleGraph V) (G₂ : SimpleGraph W) :
    lapMultOne (G₁ ⊕g G₂) = lapMultOne G₁ + lapMultOne G₂ := by
  rw [← lapCountIn_singleton_one, ← lapCountIn_singleton_one, ← lapCountIn_singleton_one]
  exact lapCountIn_sum G₁ G₂ {1}

/-- $m_{G_1 \cup G_2}(1,\infty) = m_{G_1}(1,\infty) + m_{G_2}(1,\infty)$. -/
theorem lapCountGtOne_sum (G₁ : SimpleGraph V) (G₂ : SimpleGraph W) :
    lapCountGtOne (G₁ ⊕g G₂) = lapCountGtOne G₁ + lapCountGtOne G₂ := by
  have hS := lapCountLtOne_add_lapMultOne_add_lapCountGtOne (G₁ ⊕g G₂)
  have h1 := lapCountLtOne_add_lapMultOne_add_lapCountGtOne G₁
  have h2 := lapCountLtOne_add_lapMultOne_add_lapCountGtOne G₂
  rw [lapCountLtOne_sum, lapMultOne_sum, Fintype.card_sum] at hS; omega

/-- The multiplicity $m_G(1)$ equals the dimension of $\ker(L(G) - I)$. -/
theorem lapMultOne_eq_finrank_ker [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    lapMultOne G = Module.finrank ℝ (LinearMap.ker (G.lapMatrix ℝ - 1).mulVecLin) := by
  classical
  let A : Matrix V V ℝ := G.lapMatrix ℝ - 1
  have hL := G.isHermitian_lapMatrix ℝ
  have hA : A.IsHermitian := hL.sub Matrix.isHermitian_one
  have heig : ∀ k : Fin (Fintype.card V), hA.eigenvaluesInc k = ascLapEigenvalue G k - 1 := by
    intro k
    rw [eigenvaluesInc_sub_one hL hA k, ← ascLapEigenvalue_eq_eigenvaluesInc]
  have hrank : A.rank = #{i : Fin (Fintype.card V) | ascLapEigenvalue G i ≠ 1} := by
    rw [hA.rank_eq_card_non_zero_eigenvalues₀, Fintype.card_subtype]
    refine Finset.card_bij (fun i _ ↦ i.rev) (fun i hi ↦ ?_)
      (fun _ _ _ _ h ↦ Fin.rev_injective h) (fun j hj ↦ ⟨j.rev, ?_, Fin.rev_rev j⟩)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      have h1 := heig i.rev
      rw [Matrix.IsHermitian.eigenvaluesInc_rev_eq_eigenvalues₀] at h1
      intro heq; apply hi; linarith
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      have h1 := heig j
      rw [Matrix.IsHermitian.eigenvaluesInc_def] at h1
      intro heq; apply hj; linarith
  have hnull : A.rank + Module.finrank ℝ (LinearMap.ker A.mulVecLin) = Fintype.card V := by
    have h := LinearMap.finrank_range_add_finrank_ker A.mulVecLin
    rw [Module.finrank_pi_fintype] at h
    simpa [Matrix.rank, Finset.sum_const, smul_eq_mul] using h
  have hpart : #{i : Fin (Fintype.card V) | ascLapEigenvalue G i ≠ 1} +
      #{i : Fin (Fintype.card V) | ascLapEigenvalue G i = 1} = Fintype.card V := by
    rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr fun _ _ hne heq ↦ hne heq)]
    have huniv :
        (Finset.univ.filter fun i : Fin (Fintype.card V) ↦ ascLapEigenvalue G i ≠ 1) ∪
          (Finset.univ.filter fun i : Fin (Fintype.card V) ↦ ascLapEigenvalue G i = 1) =
          Finset.univ := by ext i; simp [em']
    rw [huniv, Finset.card_univ, Fintype.card_fin]
  rw [lapMultOne_eq_filter]
  change #{i : Fin (Fintype.card V) | ascLapEigenvalue G i = 1} =
    Module.finrank ℝ (LinearMap.ker A.mulVecLin)
  omega

private lemma lapMatrix_bridgeJoin_eq_add_vecMulVec [DecidableEq V] [DecidableEq W]
    (G₁ : SimpleGraph V) (G₂ : SimpleGraph W) [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]
    (v₁ : V) (v₂ : W) :
    let b : V ⊕ W → ℝ := Pi.single (.inl v₁) 1 - Pi.single (.inr v₂) 1
    (bridgeJoin G₁ G₂ v₁ v₂).lapMatrix ℝ = (G₁ ⊕g G₂).lapMatrix ℝ + Matrix.vecMulVec b b := by
  intro b
  have hdegBL : ∀ (u : V) [Fintype ((bridgeJoin G₁ G₂ v₁ v₂).neighborSet (.inl u))],
      (bridgeJoin G₁ G₂ v₁ v₂).degree (.inl u) =
        if u = v₁ then G₁.degree u + 1 else G₁.degree u := fun u _ ↦ by
    convert degree_bridgeJoin_inl (G := G₁) (H := G₂) v₁ v₂ u
  have hdegBR : ∀ (w : W) [Fintype ((bridgeJoin G₁ G₂ v₁ v₂).neighborSet (.inr w))],
      (bridgeJoin G₁ G₂ v₁ v₂).degree (.inr w) =
        if w = v₂ then G₂.degree w + 1 else G₂.degree w := fun w _ ↦ by
    convert degree_bridgeJoin_inr (G := G₁) (H := G₂) v₁ v₂ w
  ext x y
  cases x with
  | inl u =>
    cases y with
    | inl v =>
      simp only [SimpleGraph.lapMatrix, SimpleGraph.degMatrix, SimpleGraph.adjMatrix,
        Matrix.add_apply, Matrix.sub_apply, Matrix.diagonal_apply, Matrix.of_apply,
        Matrix.vecMulVec_apply, Sum.inl.injEq, hdegBL u, degree_sum_inl,
        bridgeJoin_adj_inl_inl, b, Pi.sub_apply, Pi.single_apply, reduceCtorEq,
        ↓reduceIte, sub_zero]
      have hadj : (G₁ ⊕g G₂).Adj (.inl u) (.inl v) ↔ G₁.Adj u v := by simp
      simp only [hadj]
      rcases eq_or_ne u v with rfl | huv
      · by_cases hu : u = v₁ <;> simp [hu]
      · by_cases hu : u = v₁
        · subst hu; simp [huv, Ne.symm huv]
        · simp [huv, hu]
    | inr w =>
      simp only [SimpleGraph.lapMatrix, SimpleGraph.degMatrix, SimpleGraph.adjMatrix,
        Matrix.add_apply, Matrix.sub_apply, Matrix.diagonal_apply, Matrix.of_apply,
        Matrix.vecMulVec_apply, reduceCtorEq, ↓reduceIte, bridgeJoin_adj_inl_inr,
        b, Pi.sub_apply, Pi.single_apply, Sum.inl.injEq, Sum.inr.injEq, zero_sub, sub_zero]
      have h0 : ¬ (G₁ ⊕g G₂).Adj (.inl u) (.inr w) := by simp
      simp only [h0, ↓reduceIte]
      by_cases hu : u = v₁ <;> by_cases hw : w = v₂ <;> simp [hu, hw]
  | inr w =>
    cases y with
    | inl u =>
      simp only [SimpleGraph.lapMatrix, SimpleGraph.degMatrix, SimpleGraph.adjMatrix,
        Matrix.add_apply, Matrix.sub_apply, Matrix.diagonal_apply, Matrix.of_apply,
        Matrix.vecMulVec_apply, reduceCtorEq, ↓reduceIte, bridgeJoin_adj_inr_inl,
        b, Pi.sub_apply, Pi.single_apply, Sum.inl.injEq, Sum.inr.injEq, zero_sub, sub_zero]
      have h0 : ¬ (G₁ ⊕g G₂).Adj (.inr w) (.inl u) := by simp
      simp only [h0, ↓reduceIte]
      by_cases hu : u = v₁ <;> by_cases hw : w = v₂ <;> simp [hu, hw]
    | inr z =>
      simp only [SimpleGraph.lapMatrix, SimpleGraph.degMatrix, SimpleGraph.adjMatrix,
        Matrix.add_apply, Matrix.sub_apply, Matrix.diagonal_apply, Matrix.of_apply,
        Matrix.vecMulVec_apply, Sum.inr.injEq, hdegBR w, degree_sum_inr,
        bridgeJoin_adj_inr_inr, b, Pi.sub_apply, Pi.single_apply, reduceCtorEq,
        ↓reduceIte, zero_sub]
      have hadj : (G₁ ⊕g G₂).Adj (.inr w) (.inr z) ↔ G₂.Adj w z := by simp
      simp only [hadj]
      rcases eq_or_ne w z with rfl | hwz
      · by_cases hw : w = v₂ <;> simp [hw]
      · by_cases hw : w = v₂
        · subst hw; simp [hwz, Ne.symm hwz]
        · simp [hwz, hw]

/-- **Lemma 2.5 (`lem:joining-eigenvalue-one`), part (1) (Barik–Lal–Pati)**: Joining two graphs
$G_1, G_2$ by an edge $v_1 v_2$ where $v_1$ is a nonzero vertex of $G_1$ for eigenvalue `1` lowers
the multiplicity of `1` by exactly one: $m_G(1) = m_{G_1}(1) + m_{G_2}(1) - 1$. -/
theorem lapMultOne_bridgeJoin_of_isNonzero [DecidableEq V]
    (G₁ : SimpleGraph V) (G₂ : SimpleGraph W) [DecidableRel G₁.Adj]
    (v₁ : V) (v₂ : W) (hv₁ : IsNonzeroEigenvalueOneVertex G₁ v₁) :
    lapMultOne (bridgeJoin G₁ G₂ v₁ v₂) = lapMultOne G₁ + lapMultOne G₂ - 1 := by
  classical
  obtain ⟨z₁, hz₁_eig, hz₁_ne⟩ := (isNonzeroEigenvalueOneVertex_iff G₁ v₁).mp hv₁
  let A : Matrix (V ⊕ W) (V ⊕ W) ℝ := (G₁ ⊕g G₂).lapMatrix ℝ - 1
  let b : V ⊕ W → ℝ := Pi.single (.inl v₁) 1 - Pi.single (.inr v₂) 1
  have hB : (bridgeJoin G₁ G₂ v₁ v₂).lapMatrix ℝ - 1 = A + Matrix.vecMulVec b b := by
    rw [lapMatrix_bridgeJoin_eq_add_vecMulVec]; simp only [A]; abel
  have hA_symm : Aᵀ = A := by
    simp only [A, Matrix.transpose_sub, Matrix.transpose_one]
    congr 1; exact (G₁ ⊕g G₂).isHermitian_lapMatrix ℝ
  let z₀ : V ⊕ W → ℝ := Sum.elim z₁ 0
  have hz₀_ker : z₀ ∈ LinearMap.ker A.mulVecLin := by
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.sub_mulVec, Matrix.one_mulVec,
      sub_eq_zero]
    have hsum := sum_lapMatrix_mulVec_elim G₁ G₂ z₁ 0
    rw [hz₁_eig, Matrix.mulVec_zero] at hsum; exact hsum
  have hbz₀ : b ⬝ᵥ z₀ ≠ 0 := by
    rwa [show b ⬝ᵥ z₀ = z₁ v₁ by
      simp only [b, dotProduct, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib, sum_single_mul, z₀]
      simp]
  let φ : LinearMap.ker A.mulVecLin →ₗ[ℝ] ℝ :=
    { toFun := fun z ↦ b ⬝ᵥ z.1, map_add' := fun _ _ ↦ dotProduct_add _ _ _
      map_smul' := fun _ _ ↦ by simp [dotProduct_smul] }
  have hrange : LinearMap.range φ = ⊤ := Submodule.eq_top_iff'.mpr fun r ↦
    ⟨(r * (b ⬝ᵥ z₀)⁻¹) • ⟨z₀, hz₀_ker⟩, by
      simp only [map_smul, smul_eq_mul, φ, LinearMap.coe_mk, AddHom.coe_mk]; field_simp [hbz₀]⟩
  have hker_eq : ∀ z : V ⊕ W → ℝ,
      z ∈ LinearMap.ker (A + Matrix.vecMulVec b b).mulVecLin ↔
        z ∈ LinearMap.ker A.mulVecLin ∧ b ⬝ᵥ z = 0 := fun z ↦ by
    simp only [LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.add_mulVec, vecMulVec_mulVec_self]
    refine ⟨fun h0 ↦ ?_, fun ⟨hAz, hbz⟩ ↦ by rw [hAz, hbz, zero_smul, add_zero]⟩
    have hdot : z₀ ⬝ᵥ (A *ᵥ z + (b ⬝ᵥ z) • b) = 0 := by rw [h0, dotProduct_zero]
    rw [dotProduct_add, dotProduct_smul, smul_eq_mul, dotProduct_mulVec,
      ← Matrix.mulVec_transpose, hA_symm] at hdot
    have hz₀A : A *ᵥ z₀ = 0 := by simpa [LinearMap.mem_ker, Matrix.mulVecLin_apply] using hz₀_ker
    rw [hz₀A, zero_dotProduct, zero_add, dotProduct_comm z₀ b] at hdot
    have hbz : b ⬝ᵥ z = 0 := (mul_eq_zero.mp hdot).resolve_right hbz₀
    rw [hbz, zero_smul, add_zero] at h0; exact ⟨h0, hbz⟩
  let eker : LinearMap.ker φ ≃ₗ[ℝ] LinearMap.ker (A + Matrix.vecMulVec b b).mulVecLin :=
    { toFun := fun z ↦ ⟨z.1.1, (hker_eq z.1.1).mpr ⟨z.1.2, z.2⟩⟩
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl
      invFun := fun z ↦ ⟨⟨z.1, ((hker_eq z.1).mp z.2).1⟩, ((hker_eq z.1).mp z.2).2⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  have hrn := LinearMap.finrank_range_add_finrank_ker φ
  rw [hrange, finrank_top, Module.finrank_self, LinearEquiv.finrank_eq eker] at hrn
  rw [lapMultOne_eq_finrank_ker, hB, ← lapMultOne_sum, lapMultOne_eq_finrank_ker]
  change Module.finrank ℝ (LinearMap.ker (A + Matrix.vecMulVec b b).mulVecLin) =
    Module.finrank ℝ (LinearMap.ker A.mulVecLin) - 1; omega

/-- **Lemma 2.5 (`lem:joining-eigenvalue-one`), part (2) (Barik–Lal–Pati)**: If neither $v_1$ in
$G_1$ nor $v_2$ in $G_2$ is a nonzero vertex for eigenvalue `1`, then joining $v_1$ and $v_2$ by an
edge satisfies $m_{G_1}(1) + m_{G_2}(1) \le m_G(1) \le m_{G_1}(1) + m_{G_2}(1) + 1$. -/
theorem lapMultOne_bridgeJoin_of_not_isNonzero [DecidableEq V] [DecidableEq W]
    (G₁ : SimpleGraph V) (G₂ : SimpleGraph W) [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]
    (v₁ : V) (v₂ : W) (hv₁ : ¬ IsNonzeroEigenvalueOneVertex G₁ v₁)
    (hv₂ : ¬ IsNonzeroEigenvalueOneVertex G₂ v₂) :
    lapMultOne G₁ + lapMultOne G₂ ≤ lapMultOne (bridgeJoin G₁ G₂ v₁ v₂) ∧
      lapMultOne (bridgeJoin G₁ G₂ v₁ v₂) ≤ lapMultOne G₁ + lapMultOne G₂ + 1 := by
  classical
  let A : Matrix (V ⊕ W) (V ⊕ W) ℝ := (G₁ ⊕g G₂).lapMatrix ℝ - 1
  let b : V ⊕ W → ℝ := Pi.single (.inl v₁) 1 - Pi.single (.inr v₂) 1
  have hB : (bridgeJoin G₁ G₂ v₁ v₂).lapMatrix ℝ - 1 = A + Matrix.vecMulVec b b := by
    rw [lapMatrix_bridgeJoin_eq_add_vecMulVec]; simp only [A]; abel
  have hker_orth : ∀ z ∈ LinearMap.ker A.mulVecLin, b ⬝ᵥ z = 0 := fun z hz ↦ by
    have hz' : (G₁ ⊕g G₂).lapMatrix ℝ *ᵥ z = z := by
      simpa [A, LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.sub_mulVec, sub_eq_zero] using hz
    have hsum : (G₁ ⊕g G₂).lapMatrix ℝ *ᵥ z =
        Sum.elim (G₁.lapMatrix ℝ *ᵥ (z ∘ Sum.inl)) (G₂.lapMatrix ℝ *ᵥ (z ∘ Sum.inr)) := by
      rw [lapMatrix_sum_eq_fromBlocks]
      conv_lhs => rw [← show Sum.elim (z ∘ Sum.inl) (z ∘ Sum.inr) = z by ext u; cases u <;> rfl]
      rw [Matrix.fromBlocks_mulVec]; simp
    rw [hz'] at hsum
    have h1 : G₁.lapMatrix ℝ *ᵥ (z ∘ Sum.inl) = z ∘ Sum.inl := by
      ext u; simpa using (congrFun hsum (.inl u)).symm
    have h2 : G₂.lapMatrix ℝ *ᵥ (z ∘ Sum.inr) = z ∘ Sum.inr := by
      ext u; simpa using (congrFun hsum (.inr u)).symm
    have hz1 : z (.inl v₁) = 0 := by
      by_contra hne; exact hv₁ ((isNonzeroEigenvalueOneVertex_iff G₁ v₁).mpr ⟨z ∘ Sum.inl, h1, hne⟩)
    have hz2 : z (.inr v₂) = 0 := by
      by_contra hne; exact hv₂ ((isNonzeroEigenvalueOneVertex_iff G₂ v₂).mpr ⟨z ∘ Sum.inr, h2, hne⟩)
    rw [show b ⬝ᵥ z = z (.inl v₁) - z (.inr v₂) by
      simp only [b, dotProduct, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib, sum_single_mul],
      hz1, hz2, sub_self]
  let ψ : LinearMap.ker (A + Matrix.vecMulVec b b).mulVecLin →ₗ[ℝ] ℝ :=
    { toFun := fun z ↦ b ⬝ᵥ z.1, map_add' := fun _ _ ↦ dotProduct_add _ _ _
      map_smul' := fun _ _ ↦ by simp [dotProduct_smul] }
  let eker : LinearMap.ker ψ ≃ₗ[ℝ] LinearMap.ker A.mulVecLin :=
    { toFun := fun z ↦ ⟨z.1.1, by
        have h0 : A *ᵥ z.1.1 + (b ⬝ᵥ z.1.1) • b = 0 := by
          simpa [LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.add_mulVec,
            vecMulVec_mulVec_self] using z.1.2
        have hbz : b ⬝ᵥ z.1.1 = 0 := z.2
        rw [hbz, zero_smul, add_zero] at h0
        simpa [LinearMap.mem_ker, Matrix.mulVecLin_apply] using h0⟩
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl
      invFun := fun z ↦ ⟨⟨z.1, by
        have hAz : A *ᵥ z.1 = 0 := by
          have hz2 := z.2; rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hz2; exact hz2
        have hbz := hker_orth z.1 z.2
        rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.add_mulVec, vecMulVec_mulVec_self,
          hAz, hbz, zero_smul, add_zero]⟩, hker_orth z.1 z.2⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  have hrn := LinearMap.finrank_range_add_finrank_ker ψ
  rw [LinearEquiv.finrank_eq eker] at hrn
  have hrange_le : Module.finrank ℝ (LinearMap.range ψ) ≤ 1 := by
    simpa [Module.finrank_self] using Submodule.finrank_le (LinearMap.range ψ)
  rw [← lapMultOne_sum, lapMultOne_eq_finrank_ker (G₁ ⊕g G₂),
    lapMultOne_eq_finrank_ker (bridgeJoin G₁ G₂ v₁ v₂), hB]
  change Module.finrank ℝ (LinearMap.ker A.mulVecLin) ≤
      Module.finrank ℝ (LinearMap.ker (A + Matrix.vecMulVec b b).mulVecLin) ∧
    Module.finrank ℝ (LinearMap.ker (A + Matrix.vecMulVec b b).mulVecLin) ≤
      Module.finrank ℝ (LinearMap.ker A.mulVecLin) + 1; omega

/-- **Lemma 2.6 (`lem:cut-additivity`)**: Joining two graphs $G_1, G_2$ by an edge $v_1 v_2$ where
$v_1$ is a nonzero vertex of $G_1$ for eigenvalue `1` preserves the count of Laplacian eigenvalues
strictly less than `1`: $m_G[0,1) = m_{G_1}[0,1) + m_{G_2}[0,1)$. -/
theorem lapCountLtOne_bridgeJoin_of_isNonzero [DecidableEq V]
    (G₁ : SimpleGraph V) (G₂ : SimpleGraph W) [DecidableRel G₁.Adj]
    (v₁ : V) (v₂ : W) (hv₁ : IsNonzeroEigenvalueOneVertex G₁ v₁) :
    lapCountLtOne (bridgeJoin G₁ G₂ v₁ v₂) = lapCountLtOne G₁ + lapCountLtOne G₂ := by
  classical
  let G := bridgeJoin G₁ G₂ v₁ v₂
  let Gstar := G₁ ⊕g G₂
  have hle_graph : Gstar ≤ G := by
    dsimp only [G, Gstar]; rw [bridgeJoin_def]; exact le_sup_left
  have hlt_le : lapCountLtOne G ≤ lapCountLtOne Gstar :=
    lapCountLtOne_le_of_ascLapEigenvalue_le le_rfl
      (ascLapEigenvalue_mono_of_le hle_graph)
  let b : V ⊕ W → ℝ := Pi.single (.inl v₁) 1 - Pi.single (.inr v₂) 1
  have hdiff : G.lapMatrix ℝ - Gstar.lapMatrix ℝ = Matrix.vecMulVec b b := by
    change (bridgeJoin G₁ G₂ v₁ v₂).lapMatrix ℝ - (G₁ ⊕g G₂).lapMatrix ℝ = _
    rw [lapMatrix_bridgeJoin_eq_add_vecMulVec]; simp [b]
  have hrank : (G.lapMatrix ℝ - Gstar.lapMatrix ℝ).rank ≤ 1 := by
    rw [hdiff]
    have hsub : LinearMap.range (Matrix.vecMulVec b b).mulVecLin ≤ Submodule.span ℝ {b} := by
      rintro _ ⟨z, rfl⟩
      rw [Matrix.mulVecLin_apply, vecMulVec_mulVec_self]
      exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton b))
    exact (Submodule.finrank_mono hsub).trans
      ((finrank_span_le_card ({b} : Set (V ⊕ W → ℝ))).trans (by simp))
  have hinter : ∀ j : Fin (Fintype.card (V ⊕ W)), ∀ hj : j.val + 1 < Fintype.card (V ⊕ W),
      ascLapEigenvalue G j ≤ ascLapEigenvalue Gstar ⟨j.val + 1, hj⟩ := fun j hj ↦ by
    rw [ascLapEigenvalue_eq_eigenvaluesInc, ascLapEigenvalue_eq_eigenvaluesInc,
      Matrix.IsHermitian.eigenvaluesInc_def, Matrix.IsHermitian.eigenvaluesInc_def]
    exact Matrix.IsHermitian.eigenvalues₀_le_of_rank_sub_le
      (G.isHermitian_lapMatrix ℝ) (Gstar.isHermitian_lapMatrix ℝ) hrank
      (i := (⟨j.val + 1, hj⟩ : Fin (Fintype.card (V ⊕ W))).rev) (k := j.rev)
      (by simp only [Fin.val_rev]; omega)
  have hgt_le : lapCountGtOne G ≤ lapCountGtOne Gstar + 1 := by
    rw [lapCountGtOne_def, lapCountGtOne_def]
    let S := Finset.univ.filter fun i : Fin (Fintype.card (V ⊕ W)) ↦ 1 < ascLapEigenvalue G i
    let S₁ := S.filter fun i ↦ i.val + 1 < Fintype.card (V ⊕ W)
    let S₂ := S.filter fun i ↦ ¬ (i.val + 1 < Fintype.card (V ⊕ W))
    have hS_split : S.card = S₁.card + S₂.card := by
      rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ h2 h1)]
      congr 1; ext i; simp only [Finset.mem_union, Finset.mem_filter]; tauto
    have hS₁_le : S₁.card ≤
        #{i : Fin (Fintype.card (V ⊕ W)) | 1 < ascLapEigenvalue Gstar i} := by
      refine Finset.card_le_card_of_injOn
        (fun i : Fin (Fintype.card (V ⊕ W)) ↦
          if h : i.val + 1 < Fintype.card (V ⊕ W) then ⟨i.val + 1, h⟩ else i)
        (fun i hi ↦ ?_) (fun a ha b hb hab ↦ ?_)
      · simp only [S₁, S, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
        simp only [hi.2, ↓reduceDIte]; exact lt_of_lt_of_le hi.1 (hinter i hi.2)
      · simp only [S₁, Finset.mem_coe, Finset.mem_filter] at ha hb
        simp only [ha.2, hb.2, ↓reduceDIte, Fin.ext_iff] at hab
        exact Fin.ext (by omega)
    have hS₂_le : S₂.card ≤ 1 := Finset.card_le_one.mpr fun a ha b hb ↦ by
      simp only [S₂, Finset.mem_filter] at ha hb
      have := a.isLt; have := b.isLt; have := ha.2; have := hb.2; exact Fin.ext (by omega)
    change S.card ≤ _ + 1; omega
  have hmult1_pos : 1 ≤ lapMultOne G₁ := by
    rw [lapMultOne_eq_finrank_ker]
    obtain ⟨z₁, hz₁, hne⟩ := (isNonzeroEigenvalueOneVertex_iff G₁ v₁).mp hv₁
    have hz_mem : z₁ ∈ LinearMap.ker (G₁.lapMatrix ℝ - 1).mulVecLin := by
      rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.sub_mulVec, Matrix.one_mulVec, hz₁,
        sub_self]
    have : Nontrivial (LinearMap.ker (G₁.lapMatrix ℝ - 1).mulVecLin) :=
      ⟨⟨⟨z₁, hz_mem⟩, 0, fun h ↦ hne (congrFun (congrArg Subtype.val h) v₁)⟩⟩
    exact Module.finrank_pos
  have hmult_eq : lapMultOne G = lapMultOne Gstar - 1 := by
    change lapMultOne (bridgeJoin G₁ G₂ v₁ v₂) = lapMultOne (G₁ ⊕g G₂) - 1
    rw [lapMultOne_sum]; exact lapMultOne_bridgeJoin_of_isNonzero G₁ G₂ v₁ v₂ hv₁
  have hpartG := lapCountLtOne_add_lapMultOne_add_lapCountGtOne G
  have hpartS := lapCountLtOne_add_lapMultOne_add_lapCountGtOne Gstar
  have hmultS_pos : 1 ≤ lapMultOne Gstar := by
    change 1 ≤ lapMultOne (G₁ ⊕g G₂); rw [lapMultOne_sum]; omega
  rw [← lapCountLtOne_sum]
  change lapCountLtOne G = lapCountLtOne Gstar; omega

/-! ### 5. Remark ($T \cup P_3$), Lemma 2.7 (`lem:depth-three`), and Corollary 2.8 -/

/-- **Remark (Section 2, lines 365–369)**: Attaching a disjoint path $P_3$ to any finite graph `G`
by joining vertex `v` to the endpoint `0` of $P_3$ increases $m_G[0,1)$ by exactly `1`. -/
theorem lapCountLtOne_bridgeJoin_pathGraph_three (G : SimpleGraph V) (v : V) :
    lapCountLtOne (bridgeJoin G (pathGraph 3) v 0) = lapCountLtOne G + 1 := by
  have hiso := bridgeJoinSymmIso G (pathGraph 3) v (0 : Fin 3)
  rw [Iso.lapCountLtOne_eq hiso, lapCountLtOne_bridgeJoin_of_isNonzero (pathGraph 3) G 0 v
    isNonzeroEigenvalueOneVertex_pathGraph_three_zero, lapCountLtOne_pathGraph 3]
  omega

/-- **Lemma 2.7 (`lem:depth-three`)**: Let `T` be a tree of diameter $d$ and `P` a diametral path
of `T`. If some vertex of `T` has distance at least `3` from `P`, then
$m_T[0,1) \ge \lceil(d+1)/3\rceil + 1$. -/
theorem ceilDivThree_diam_add_one_le_lapCountLtOne_of_exists_dist_ge_three
    {T : SimpleGraph V} (hT : T.IsTree) {u₀ v₀ : V} {P : T.Walk u₀ v₀}
    (hP : IsDiametralPath T P)
    (hdepth : ∃ t : V, 3 ≤ distToSet T {x | x ∈ P.support} t) :
    ceilDivThree T.diam + 1 ≤ lapCountLtOne T := by
  classical
  rcases (isDiametralPath_iff T P).mp hP with ⟨hPpath, hPlen, _⟩
  obtain ⟨t, ht⟩ := hdepth
  obtain ⟨j, _, hjmin⟩ := Finset.exists_min_image (Finset.univ : Finset (Fin (P.length + 1)))
    (fun i : Fin (P.length + 1) ↦ T.dist t (P.getVert i.val)) ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  have hdist_ge3 : 3 ≤ T.dist t (P.getVert j.val) :=
    (le_distToSet_iff T ⟨u₀, P.start_mem_support⟩ t 3).mp ht _ (P.getVert_mem_support _)
  let Q := hT.uniquePath (P.getVert j.val) t
  have hQpath : Q.IsPath := hT.uniquePath_isPath (P.getVert j.val) t
  have hQlen : 3 ≤ Q.length := by
    rw [hT.uniquePath_length_eq_dist, SimpleGraph.dist_comm]; exact hdist_ge3
  have hQ0 : Q.getVert 0 = P.getVert j.val := SimpleGraph.Walk.getVert_zero Q
  have hQdisj : ∀ r : ℕ, 1 ≤ r → r ≤ 3 → Q.getVert r ∉ P.support := by
    intro r hr1 hr3 hmem
    obtain ⟨m, hmeq, hm⟩ := SimpleGraph.Walk.mem_support_iff_exists_getVert.mp hmem
    have hmin : T.dist (P.getVert j.val) t ≤ T.dist (P.getVert m) t := by
      have h := hjmin ⟨m, by omega⟩ (Finset.mem_univ _)
      dsimp only at h
      rwa [SimpleGraph.dist_comm (u := t) (v := P.getVert j.val),
        SimpleGraph.dist_comm (u := t) (v := P.getVert m)] at h
    have hdist_r : T.dist (Q.getVert r) t ≤ Q.length - r := (walk_dist_getVert_le Q r).2
    have hqlen_eq : Q.length = T.dist (P.getVert j.val) t := hT.uniquePath_length_eq_dist _ _
    rw [← hmeq] at hdist_r; omega
  let φ : bridgeJoin (pathGraph (P.length + 1)) (pathGraph 3) j 0 →g T :=
    { toFun := Sum.elim (fun i ↦ P.getVert i.val) (fun r ↦ Q.getVert (r.val + 1))
      map_rel' := by
        intro x y hxy
        cases x with
        | inl i =>
          cases y with
          | inl i' =>
            rw [bridgeJoin_adj_inl_inl, SimpleGraph.pathGraph_adj] at hxy
            change T.Adj (P.getVert i.val) (P.getVert i'.val)
            rcases hxy with h | h
            · rw [show P.getVert i'.val = P.getVert (i.val + 1) by rw [← h]]
              exact P.adj_getVert_succ (by omega)
            · rw [show P.getVert i.val = P.getVert (i'.val + 1) by rw [← h]]
              exact (P.adj_getVert_succ (by omega)).symm
          | inr r =>
            rw [bridgeJoin_adj_inl_inr] at hxy; rcases hxy with ⟨hi, hr⟩
            change T.Adj (P.getVert i.val) (Q.getVert (r.val + 1))
            rw [hi, hr]
            have hq := Q.adj_getVert_succ (show 0 < Q.length by omega)
            rwa [hQ0] at hq
        | inr r =>
          cases y with
          | inl i =>
            rw [bridgeJoin_adj_inr_inl] at hxy; rcases hxy with ⟨hi, hr⟩
            change T.Adj (Q.getVert (r.val + 1)) (P.getVert i.val)
            rw [hi, hr]
            have hq := (Q.adj_getVert_succ (show 0 < Q.length by omega)).symm
            rwa [hQ0] at hq
          | inr r' =>
            rw [bridgeJoin_adj_inr_inr, SimpleGraph.pathGraph_adj] at hxy
            change T.Adj (Q.getVert (r.val + 1)) (Q.getVert (r'.val + 1))
            rcases hxy with h | h
            · rw [show r'.val + 1 = r.val + 1 + 1 by omega]; exact Q.adj_getVert_succ (by omega)
            · rw [show r.val + 1 = r'.val + 1 + 1 by omega]
              exact (Q.adj_getVert_succ (by omega)).symm }
  have hφ : Function.Injective φ := by
    intro x y hxy
    cases x with
    | inl i =>
      cases y with
      | inl i' =>
        exact congrArg Sum.inl (Fin.ext (hPpath.getVert_injOn (Nat.le_of_lt_succ i.isLt)
          (Nat.le_of_lt_succ i'.isLt) hxy))
      | inr r =>
        have hxy' : P.getVert i.val = Q.getVert (r.val + 1) := hxy
        exact absurd (hxy' ▸ P.getVert_mem_support i.val) (hQdisj (r.val + 1) (by omega) (by omega))
    | inr r =>
      cases y with
      | inl i =>
        have hxy' : P.getVert i.val = Q.getVert (r.val + 1) := hxy.symm
        exact absurd (hxy' ▸ P.getVert_mem_support i.val)
          (hQdisj (r.val + 1) (by omega) (by omega))
      | inr r' =>
        have hxy' : Q.getVert (r.val + 1) = Q.getVert (r'.val + 1) := hxy
        have h := hQpath.getVert_injOn (show r.val + 1 ≤ Q.length by omega)
          (show r'.val + 1 ≤ Q.length by omega) hxy'
        exact congrArg Sum.inr (Fin.ext (by omega))
  have htree : (bridgeJoin (pathGraph (P.length + 1)) (pathGraph 3) j 0).IsTree :=
    bridgeJoin_isTree (isTree_pathGraph.mpr (Nat.succ_ne_zero _))
      (isTree_pathGraph.mpr (by decide)) j 0
  have hle := lapCountLtOne_le_of_tree_hom_injective htree hT φ hφ
  rwa [lapCountLtOne_bridgeJoin_pathGraph_three, lapCountLtOne_pathGraph_succ, hPlen] at hle

/-- Stronger universal form of **Corollary 2.8 (`cor:distance-two`)**: in an extremal Laplacian
tree $T$ ($m_T[0,1) = \lceil(d(T)+1)/3\rceil$), every vertex has distance at most `2` from *any*
diametral path `P`. -/
theorem hasMaxDistFromPathTwo_of_isExtremalLapTree {T : SimpleGraph V}
    (hT : IsExtremalLapTree T) {u v : V} {P : T.Walk u v} (hP : IsDiametralPath T P) :
    HasMaxDistFromPathTwo T P := by
  rw [isExtremalLapTree_iff] at hT
  rw [hasMaxDistFromPathTwo_iff]
  intro w
  by_contra hnot; push Not at hnot
  have hge3 : 3 ≤ distToSet T {x | x ∈ P.support} w :=
    (le_distToSet_iff T ⟨u, P.start_mem_support⟩ w 3).mpr fun x hx ↦ hnot x hx
  have hbound := ceilDivThree_diam_add_one_le_lapCountLtOne_of_exists_dist_ge_three
    hT.1 hP ⟨w, hge3⟩
  omega

/-- **Corollary 2.8 (`cor:distance-two`)**: If `T` is a tree of diameter $d$ satisfying
$m_T[0,1) = \lceil(d+1)/3\rceil$, then `T` has a diametral path `P` such that every vertex of `T`
has distance at most `2` from `P`. -/
theorem exists_diametralPath_hasMaxDistFromPathTwo_of_isExtremalLapTree {T : SimpleGraph V}
    (hT : IsExtremalLapTree T) :
    ∃ (u v : V) (P : T.Walk u v), IsDiametralPath T P ∧ HasMaxDistFromPathTwo T P := by
  obtain ⟨u, v, P, hP⟩ := exists_diametralPath ((isExtremalLapTree_iff T).mp hT).1
  exact ⟨u, v, P, hP, hasMaxDistFromPathTwo_of_isExtremalLapTree hT hP⟩

end Papers.arxiv_2610_06899
