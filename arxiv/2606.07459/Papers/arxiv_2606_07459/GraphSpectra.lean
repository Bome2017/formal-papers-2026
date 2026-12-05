module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joshua Steier, "Adjacency Spectral Radius
   Under Laplacian Sparsification: Deterministic and Probabilistic Bounds",
   arXiv:2606.07459 (v1), https://arxiv.org/abs/2606.07459. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.DistanceSpectrum.Barbell
public import PaperLib.Combinatorics.SpectralGraph.SpectralExpander
public import Mathlib.Combinatorics.SimpleGraph.Star
public import Papers.arxiv_2606_07459.MatrixConcentration
public import Papers.arxiv_2606_07459.SparsifierDefs

/-!
# Spectra of Trees, Star Graphs, Barbell Graphs, and the Rook's Graph Counterexample

Spectral invariants, effective resistances, Perron eigenvectors, eigenvector-degree parameters, and
resolvent-condition thresholds for concrete graph families in Joshua Steier, *Adjacency Spectral
Radius Under Laplacian Sparsification: Deterministic and Probabilistic Bounds*
(`arXiv:2606.07459v1`), formalized in Lean under standard Lean axioms.

## Main declarations
- **Trees and weighted/unweighted stars**: `effectiveResistance_of_isTree`,
  `networkAdjMatrix_of_starGraph_support`, `networkAdjSpectralRadius_of_starGraph_support`,
  `adjSpectralRadius_starGraph`, `maxDegreeNat_starGraph`, `perronVec_starGraph_center`,
  `perronVec_starGraph_of_ne`, `eigenvectorDegreeAlpha_starGraph`,
  `eigenvectorDegreeGamma_starGraph`, `eigenvectorDegreeGamma_starGraph_bounds`,
  `secondAdjEigenvalue_starGraph`, `adjSpectralGap_starGraph`, `effectiveResistance_starGraph`,
  `ssEdgeProb_starGraph`, `resolventThreshold_starGraph`.
- **Barbell graph $K_m\text{--}K_m$ (`SimpleGraph.barbellGraph m 0 m`)**: `connected_barbellGraph`,
  `maxDegreeNat_barbellGraph`, `adjSpectralRadius_barbellGraph`, `secondAdjEigenvalue_barbellGraph`,
  `adjSpectralGap_barbellGraph_bounds`, `resolventThreshold_barbellGraph_bounds`.
- **Rook's graph $K_8 \square K_4$ and Ramanujan resolvent thresholds**:
  `rooksGraphEightFour`, `rooksGraphEightFour_def`, `rooksGraphEightFour_adj`,
  `instDecidableRelRooksGraphEightFourAdj`, `connected_rooksGraphEightFour`,
  `isRegularOfDegree_rooksGraphEightFour`, `maxDegreeNat_rooksGraphEightFour`,
  `adjSpectralRadius_rooksGraphEightFour`, `isSpectralExpander_rooksGraphEightFour`,
  `secondAdjEigenvalue_rooksGraphEightFour`, `adjSpectralGap_rooksGraphEightFour`,
  `rooksGraphEightFour_ramanujan_counterexample`, `adjSpectralGap_ge_of_isSpectralExpander`,
  `adjSpectralGap_ramanujan_of_ten_le`, `adjSpectralGap_ramanujan_of_fifteen_le`.

## Source correspondence
- `\label{prop:star-gamma}`: `perronVec_starGraph_center`, `perronVec_starGraph_of_ne`,
  `eigenvectorDegreeAlpha_starGraph`, `eigenvectorDegreeGamma_starGraph`,
  `eigenvectorDegreeGamma_starGraph_bounds`.
- `\label{prop:resolvent-families}`: `secondAdjEigenvalue_starGraph`, `adjSpectralGap_starGraph`,
  `resolventThreshold_starGraph`, `connected_barbellGraph`, `maxDegreeNat_barbellGraph`,
  `adjSpectralRadius_barbellGraph`, `secondAdjEigenvalue_barbellGraph`,
  `adjSpectralGap_barbellGraph_bounds`, `resolventThreshold_barbellGraph_bounds`,
  `adjSpectralGap_ge_of_isSpectralExpander`, `adjSpectralGap_ramanujan_of_ten_le`,
  `adjSpectralGap_ramanujan_of_fifteen_le`, `rooksGraphEightFour_ramanujan_counterexample`.
- `\label{prop:star-tight}` & `\label{prop:star-ss}`: `effectiveResistance_of_isTree`,
  `networkAdjMatrix_of_starGraph_support`, `networkAdjSpectralRadius_of_starGraph_support`,
  `adjSpectralRadius_starGraph`, `maxDegreeNat_starGraph`, `effectiveResistance_starGraph`,
  `ssEdgeProb_starGraph`.

## Formalization Notes
In the proof of `\label{prop:resolvent-families}` (`arXiv:2606.07459v1`), the text states for
$d$-regular Ramanujan graphs ($\lambda_2 \le 2\sqrt{d - 1}$) that
*"For $d \ge 10$: $\delta_{\mathrm{gap}} \ge d/2$, giving $\varepsilon \le 1/8$."* At $d = 10$,
however, $d - 2\sqrt{d - 1} = 10 - 2\sqrt{9} = 4 < 5 = d/2$. This is witnessed on a genuine
connected $10$-regular Ramanujan graph by the $32$-vertex Rook's graph $K_8 \square K_4$
(`rooksGraphEightFour_ramanujan_counterexample`), which satisfies $\lambda_1 = 10$,
$\lambda_2 = 6 = 2\sqrt{10 - 1}$, $|\lambda_i| \le 6$ for all $i \ge 1$,
$\delta_{\mathrm{gap}} = 4 < 10 / 2$, and $\delta_{\mathrm{gap}} / (4\Delta) = 1 / 10 < 1 / 8$.
For $d \ge 10$ the sharp uniform lower bounds are $\delta_{\mathrm{gap}} \ge \frac{2}{5} d$ and
$\delta_{\mathrm{gap}} / (4\Delta) \ge 1 / 10$ (`adjSpectralGap_ramanujan_of_ten_le`), while the
sharp degree threshold for $\delta_{\mathrm{gap}} \ge d / 2$ and
$\delta_{\mathrm{gap}} / (4\Delta) \ge 1 / 8$ is $d \ge 15$
(`adjSpectralGap_ramanujan_of_fifteen_le`).
-/

public section

open ElectricalNetwork Finset
open scoped BigOperators InnerProductSpace Matrix

namespace Papers.arxiv_2606_07459

/-! ### Shared Spectral Helper Lemmas -/

private lemma secondAdjEigenvalue_eq_one {V : Type*} [Fintype V] [DecidableEq V] [Nontrivial V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    secondAdjEigenvalue G = G.adjEigenvalues ⟨1, Fintype.one_lt_card⟩ := by
  rw [secondAdjEigenvalue_def]; split_ifs with h2
  · rfl
  · exact absurd Fintype.one_lt_card h2

private lemma exists_unit_orth_eigenvector_adjEigenvalues {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.Connected)
    {k : Fin (Fintype.card V)} (hk : 0 < (k : ℕ)) :
    ∃ w : V → ℝ, w ⬝ᵥ w = 1 ∧ perronVec G ⬝ᵥ w = 0 ∧
      adjMatrixReal G *ᵥ w = G.adjEigenvalues k • w := by
  have : Nonempty V := hG.nonempty
  have hA := G.isHermitian_adjMatrix_real
  have hT := Matrix.isSymmetric_toEuclideanLin_iff.mpr hA
  set b := hT.eigenvectorBasis finrank_euclideanSpace
  set i₀ : Fin (Fintype.card V) := ⟨0, Fintype.card_pos⟩
  have hb0_unit : (b i₀).ofLp ⬝ᵥ (b i₀).ofLp = 1 := by
    have hsq : ‖b i₀‖ ^ 2 = 1 := by rw [b.orthonormal.1 i₀, one_pow]
    rwa [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct, star_trivial] at hsq
  have hb0_eig : adjMatrixReal G *ᵥ (b i₀).ofLp = G.adjSpectralRadius • (b i₀).ofLp := by
    rw [adjMatrixReal_eq, G.adjSpectralRadius_eq_adjEigenvalues_zero,
      SimpleGraph.adjEigenvalues_def, Matrix.IsHermitian.eigenvalues₀]
    exact congrArg WithLp.ofLp (hT.apply_eigenvectorBasis finrank_euclideanSpace i₀)
  set w : V → ℝ := (b k).ofLp
  have hw_unit : w ⬝ᵥ w = 1 := by
    have hsq : ‖b k‖ ^ 2 = 1 := by rw [b.orthonormal.1 k, one_pow]
    rwa [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct, star_trivial] at hsq
  have hk_ne : i₀ ≠ k := fun heq ↦ by have h0 := congrArg Fin.val heq; simp [i₀] at h0; omega
  have hb_orth : (b i₀).ofLp ⬝ᵥ w = 0 := by
    have h0 : ⟪b i₀, b k⟫_ℝ = 0 := b.orthonormal.2 hk_ne
    rwa [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm] at h0
  have h_orth : perronVec G ⬝ᵥ w = 0 := by
    rcases eq_or_eq_neg_perronVec_of_unit_eigenvector hG hb0_unit hb0_eig with hpos | hneg
    · rwa [← hpos]
    · rw [← neg_eq_iff_eq_neg.mpr hneg, neg_dotProduct, hb_orth, neg_zero]
  have hw_eig : adjMatrixReal G *ᵥ w = G.adjEigenvalues k • w := by
    rw [adjMatrixReal_eq, SimpleGraph.adjEigenvalues_def, Matrix.IsHermitian.eigenvalues₀]
    exact congrArg WithLp.ofLp (hT.apply_eigenvectorBasis finrank_euclideanSpace k)
  exact ⟨w, hw_unit, h_orth, hw_eig⟩

private lemma secondAdjEigenvalue_le_of_forall_orth {V : Type*} [Fintype V] [Nontrivial V]
    {G : SimpleGraph V} (hG : G.Connected) {μ : ℝ}
    (h : ∀ w : V → ℝ, perronVec G ⬝ᵥ w = 0 → w ⬝ᵥ adjMatrixReal G *ᵥ w ≤ μ * (w ⬝ᵥ w)) :
    secondAdjEigenvalue G ≤ μ := by
  classical
  obtain ⟨w, hw_unit, h_orth, hw_eig⟩ := exists_unit_orth_eigenvector_adjEigenvalues hG
    (k := ⟨1, Fintype.one_lt_card⟩) (by simp)
  have hbound := h w h_orth
  rw [← secondAdjEigenvalue_eq_one G] at hw_eig
  rw [hw_eig, dotProduct_smul, smul_eq_mul, hw_unit, mul_one, mul_one] at hbound
  exact hbound

private lemma le_secondAdjEigenvalue_of_orth {V : Type*} [Fintype V] [Nontrivial V]
    {G : SimpleGraph V} (hG : G.Connected) {w : V → ℝ} (hw_ne : w ≠ 0)
    (horth : perronVec G ⬝ᵥ w = 0) {μ : ℝ}
    (hq : μ * (w ⬝ᵥ w) ≤ w ⬝ᵥ adjMatrixReal G *ᵥ w) :
    μ ≤ secondAdjEigenvalue G := by
  have hw_pos : 0 < w ⬝ᵥ w := by
    simpa only [star_trivial] using (Matrix.dotProduct_self_star_pos_iff (v := w)).mpr hw_ne
  exact le_of_mul_le_mul_right
    (hq.trans (dotProduct_adjMatrixReal_mulVec_le_secondAdjEigenvalue_of_orth hG horth)) hw_pos

private lemma maxDegreeNat_of_isRegularOfDegree {V : Type*} [Fintype V] [Nonempty V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ} (hreg : G.IsRegularOfDegree d) :
    maxDegreeNat G = d := by
  rw [maxDegreeNat_eq]
  refine le_antisymm ?_ ?_
  · obtain ⟨v, hv⟩ := G.exists_maximal_degree_vertex
    rw [hv, hreg.degree_eq v]
  · obtain ⟨v₀⟩ := ‹Nonempty V›
    calc d = G.degree v₀ := (hreg.degree_eq v₀).symm
      _ ≤ G.maxDegree := G.degree_le_maxDegree v₀

private lemma sq_finset_sum_le_card_mul_sum_sq {α : Type*} (s : Finset α) (f : α → ℝ) :
    (∑ i ∈ s, f i) ^ 2 ≤ (s.card : ℝ) * ∑ i ∈ s, (f i) ^ 2 := by
  have hnn : 0 ≤ ∑ i ∈ s, ∑ j ∈ s, (f i - f j) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hexp : (∑ i ∈ s, ∑ j ∈ s, (f i - f j) ^ 2) =
      2 * ((s.card : ℝ) * (∑ i ∈ s, (f i) ^ 2) - (∑ i ∈ s, f i) ^ 2) := by
    have hinner : ∀ i : α, (∑ j ∈ s, (f i - f j) ^ 2) =
        (s.card : ℝ) * (f i) ^ 2 - 2 * (f i * ∑ j ∈ s, f j) + ∑ j ∈ s, (f j) ^ 2 := fun i ↦ by
      have hpt : ∀ j : α, (f i - f j) ^ 2 = (f i) ^ 2 - 2 * (f i * f j) + (f j) ^ 2 :=
        fun _ ↦ by ring
      simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
        nsmul_eq_mul, ← Finset.mul_sum]
    simp_rw [hinner, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
      nsmul_eq_mul, ← Finset.mul_sum, ← Finset.sum_mul]
    ring
  linarith

/-! ### 1. Trees and the Star Graph $K_{1, n-1}$ (`SimpleGraph.starGraph r`) -/

/-- Every edge of a finite tree has unit effective resistance $R_e = 1$. -/
theorem effectiveResistance_of_isTree {V : Type*} [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) {u v : V} (hadj : T.Adj u v) :
    T.effectiveResistance 1 u v = 1 := by
  classical
  have : Nonempty V := hT.connected.nonempty
  have hle : ∀ e ∈ edgeFinsetClassical T,
      (T.resistorNetwork 1).mpEffectiveResistanceSym2 e ≤ 1 := fun e he ↦ by
    induction e using Sym2.ind with
    | _ a b =>
      rw [mpEffectiveResistanceSym2_mk_eq_effectiveResistance hT.connected]
      exact effectiveResistance_le_one hT.connected (mem_edgeFinsetClassical.mp he)
  have hcard : ((edgeFinsetClassical T).card : ℝ) = (Fintype.card V : ℝ) - 1 := by
    rw [edgeFinsetClassical_eq]
    have h1 : T.edgeFinset.card + 1 = Fintype.card V := by
      have hnc := hT.ncard_edgeSet_add_one
      rwa [← SimpleGraph.coe_edgeFinset T, Set.ncard_coe_finset,
        Nat.card_eq_fintype_card] at hnc
    have hsub : T.edgeFinset.card = Fintype.card V - 1 := by omega
    rw [hsub, Nat.cast_sub Fintype.card_pos, Nat.cast_one]
  have hsum0 : ∑ e ∈ edgeFinsetClassical T,
      (1 - (T.resistorNetwork 1).mpEffectiveResistanceSym2 e) = 0 := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one, hcard,
      sum_mpEffectiveResistanceSym2_eq_card_sub_one hT.connected, sub_self]
  have hterm0 : 1 - (T.resistorNetwork 1).mpEffectiveResistanceSym2 s(u, v) = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg (fun e he ↦ sub_nonneg.mpr (hle e he))).mp hsum0
      s(u, v) (mem_edgeFinsetClassical.mpr hadj)
  rw [← mpEffectiveResistanceSym2_mk_eq_effectiveResistance hT.connected u v]
  linarith

/-- Any resistor network `H` supported on the edges of `SimpleGraph.starGraph r` has adjacency
matrix equal to the symmetric rank-two row-column matrix
`symmRowColMatrix r (H.conductance r)`. -/
theorem networkAdjMatrix_of_starGraph_support {V : Type*} [DecidableEq V] (r : V)
    {H : ResistorNetwork V}
    (hsupp : ∀ u v, ¬ (SimpleGraph.starGraph r).Adj u v → H.conductance u v = 0) :
    networkAdjMatrix H = symmRowColMatrix r (fun v ↦ H.conductance r v) := by
  ext i j
  rw [networkAdjMatrix_apply, symmRowColMatrix_apply]
  by_cases hij : i = j
  · subst hij
    by_cases hir : i = r
    · subst hir; simp [H.conductance_self]
    · simp [Pi.single_eq_of_ne hir, H.conductance_self]
  · by_cases hir : i = r
    · subst hir; simp [Pi.single_eq_same, Pi.single_eq_of_ne (Ne.symm hij)]
    · by_cases hjr : j = r
      · subst hjr; simp [Pi.single_eq_same, Pi.single_eq_of_ne hir, H.conductance_symm j i]
      · have hnadj : ¬ (SimpleGraph.starGraph r).Adj i j := by
          simp [SimpleGraph.starGraph_adj, hir, hjr]
        simp [Pi.single_eq_of_ne hir, Pi.single_eq_of_ne hjr, hsupp i j hnadj]

/-- For any resistor network `H` supported on the edges of `SimpleGraph.starGraph r`, the
adjacency spectral radius equals $\sqrt{\sum_{v \in V} c_H(r, v)^2}$. -/
theorem networkAdjSpectralRadius_of_starGraph_support {V : Type*} [Fintype V] (r : V)
    {H : ResistorNetwork V}
    (hsupp : ∀ u v, ¬ (SimpleGraph.starGraph r).Adj u v → H.conductance u v = 0) :
    networkAdjSpectralRadius H = Real.sqrt (∑ v : V, (H.conductance r v) ^ 2) := by
  classical
  have : Nonempty V := ⟨r⟩
  have hmat := networkAdjMatrix_of_starGraph_support r hsupp
  rw [networkAdjSpectralRadius_eq_hermitian_maxEigenvalue H,
    isHermitian_maxEigenvalue_eq_lambdaMax, hmat,
    lambdaMax_symmRowColMatrix (H.conductance_self r),
    ← Real.sqrt_sq (norm_nonneg (WithLp.toLp 2 (fun v ↦ H.conductance r v))),
    EuclideanSpace.norm_sq_eq]
  congr 1
  exact Finset.sum_congr rfl fun v _ ↦ by simp [Real.norm_eq_abs, sq_abs]

private lemma adjMatrixReal_starGraph_eq {V : Type*} [DecidableEq V] (r : V) :
    adjMatrixReal (SimpleGraph.starGraph r) =
      symmRowColMatrix r (fun v ↦ if v = r then 0 else 1) := by
  rw [← resistorNetwork_one_networkAdjMatrix,
    networkAdjMatrix_of_starGraph_support r
      (fun _ _ hnadj ↦ resistorNetwork_one_conductance_of_not_adj hnadj)]
  congr 1; ext v
  by_cases hvr : v = r
  · subst hvr; simp [ResistorNetwork.conductance_self]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hvr,
      resistorNetwork_one_conductance_of_adj (SimpleGraph.starGraph_center_adj (Ne.symm hvr))]

/-- The adjacency spectral radius of `SimpleGraph.starGraph r` on a finite vertex type `V` is
$\sqrt{|V| - 1}$. -/
theorem adjSpectralRadius_starGraph {V : Type*} [Fintype V] (r : V)
    [DecidableRel (SimpleGraph.starGraph r).Adj] :
    (SimpleGraph.starGraph r).adjSpectralRadius = Real.sqrt ((Fintype.card V : ℝ) - 1) := by
  have : Nonempty V := ⟨r⟩
  rw [← resistorNetwork_one_networkAdjSpectralRadius (SimpleGraph.starGraph r),
    networkAdjSpectralRadius_of_starGraph_support r
      (fun _ _ hnadj ↦ resistorNetwork_one_conductance_of_not_adj hnadj)]
  classical
  congr 1
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ r)]
  have hself : (((SimpleGraph.starGraph r).resistorNetwork 1).conductance r r) ^ 2 = 0 := by
    simp [ResistorNetwork.conductance_self]
  have hleaf : ∀ v ∈ Finset.univ.erase r,
      (((SimpleGraph.starGraph r).resistorNetwork 1).conductance r v) ^ 2 = 1 :=
    fun v hv ↦ by
      have hvr : r ≠ v := (Finset.mem_erase.mp hv).1.symm
      rw [resistorNetwork_one_conductance_of_adj (SimpleGraph.starGraph_center_adj hvr), one_pow]
  rw [hself, zero_add, Finset.sum_congr rfl hleaf, Finset.sum_const, nsmul_eq_mul, mul_one,
    Finset.card_erase_of_mem (Finset.mem_univ r), Finset.card_univ,
    Nat.cast_sub Fintype.card_pos, Nat.cast_one]

/-- The maximum degree of `SimpleGraph.starGraph r` on a finite vertex type `V` is $|V| - 1$. -/
@[simp, grind =]
theorem maxDegreeNat_starGraph {V : Type*} [Fintype V] (r : V) :
    maxDegreeNat (SimpleGraph.starGraph r) = Fintype.card V - 1 := by
  classical
  have : Nonempty V := ⟨r⟩
  rw [maxDegreeNat_eq]
  refine le_antisymm ?_ ?_
  · obtain ⟨v, hv⟩ := (SimpleGraph.starGraph r).exists_maximal_degree_vertex
    have hlt := (SimpleGraph.starGraph r).degree_lt_card_verts v
    omega
  · rw [← SimpleGraph.degree_starGraph_center (r := r)]
    exact (SimpleGraph.starGraph r).degree_le_maxDegree r

private lemma perronVec_starGraph_eq {V : Type*} [Fintype V] [Nontrivial V] [DecidableEq V]
    (r : V) :
    perronVec (SimpleGraph.starGraph r) =
      fun v ↦ if v = r then 1 / Real.sqrt 2
        else 1 / Real.sqrt (2 * ((Fintype.card V : ℝ) - 1)) := by
  have hn2 : (2 : ℝ) ≤ (Fintype.card V : ℝ) := Nat.ofNat_le_cast.mpr Fintype.one_lt_card
  have hn1_pos : 0 < (Fintype.card V : ℝ) - 1 := by linarith
  have h2n1_pos : 0 < 2 * ((Fintype.card V : ℝ) - 1) := by positivity
  have hcard_erase : ((Finset.univ.erase r).card : ℝ) = (Fintype.card V : ℝ) - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ r), Finset.card_univ,
      Nat.cast_sub Fintype.card_pos, Nat.cast_one]
  let u : V → ℝ :=
    fun v ↦ if v = r then 1 / Real.sqrt 2 else 1 / Real.sqrt (2 * ((Fintype.card V : ℝ) - 1))
  have hu1 : u ⬝ᵥ u = 1 := by
    simp only [dotProduct]
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ r)]
    have hcenter : u r * u r = 1 / 2 := by
      simp only [u, ↓reduceIte, one_div, ← mul_inv, Real.mul_self_sqrt zero_le_two]
    have hleaves : ∑ v ∈ Finset.univ.erase r, u v * u v = 1 / 2 := by
      have hterm : ∀ v ∈ Finset.univ.erase r,
          u v * u v = 1 / (2 * ((Fintype.card V : ℝ) - 1)) := fun v hv ↦ by
        have hne : v ≠ r := (Finset.mem_erase.mp hv).1
        simp only [u, hne, ↓reduceIte, one_div, ← mul_inv, Real.mul_self_sqrt h2n1_pos.le]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, hcard_erase]
      field_simp [hn1_pos.ne']
    linarith
  have heig : adjMatrixReal (SimpleGraph.starGraph r) *ᵥ u =
      (SimpleGraph.starGraph r).adjSpectralRadius • u := by
    rw [adjSpectralRadius_starGraph r, adjMatrixReal_starGraph_eq r]
    ext w
    rw [symmRowColMatrix_mulVec, Pi.add_apply, Pi.smul_apply, Pi.smul_apply, Pi.smul_apply,
      smul_eq_mul, smul_eq_mul, smul_eq_mul]
    have hdot : (fun v ↦ if v = r then (0 : ℝ) else 1) ⬝ᵥ u =
        ((Fintype.card V : ℝ) - 1) / Real.sqrt (2 * ((Fintype.card V : ℝ) - 1)) := by
      simp only [dotProduct]
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ r)]
      simp only [↓reduceIte, zero_mul, zero_add]
      have hterm : ∀ v ∈ Finset.univ.erase r,
          (if v = r then (0 : ℝ) else 1) * u v =
            1 / Real.sqrt (2 * ((Fintype.card V : ℝ) - 1)) := fun v hv ↦ by
        simp [u, (Finset.mem_erase.mp hv).1]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, hcard_erase, mul_one_div]
    rw [hdot]
    have hsqrt_mul : Real.sqrt (2 * ((Fintype.card V : ℝ) - 1)) =
        Real.sqrt 2 * Real.sqrt ((Fintype.card V : ℝ) - 1) := Real.sqrt_mul zero_le_two _
    have hsqrt2_ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr zero_lt_two).ne'
    have hsqrtn1_ne : Real.sqrt ((Fintype.card V : ℝ) - 1) ≠ 0 :=
      (Real.sqrt_pos.mpr hn1_pos).ne'
    by_cases hwr : w = r
    · subst hwr
      simp only [Pi.single_eq_same, mul_one, ↓reduceIte, mul_zero, add_zero, u, hsqrt_mul]
      rw [div_eq_iff (mul_ne_zero hsqrt2_ne hsqrtn1_ne)]
      calc (Fintype.card V : ℝ) - 1
          = Real.sqrt ((Fintype.card V : ℝ) - 1) * Real.sqrt ((Fintype.card V : ℝ) - 1) :=
            (Real.mul_self_sqrt hn1_pos.le).symm
        _ = Real.sqrt ((Fintype.card V : ℝ) - 1) * (1 / Real.sqrt 2) *
              (Real.sqrt 2 * Real.sqrt ((Fintype.card V : ℝ) - 1)) := by
            field_simp [hsqrt2_ne]
    · simp only [Pi.single_eq_of_ne hwr, mul_zero, zero_add, hwr, ↓reduceIte, u, hsqrt_mul]
      field_simp [hsqrt2_ne, hsqrtn1_ne]
  have hconn := SimpleGraph.connected_starGraph r
  rcases eq_or_eq_neg_perronVec_of_unit_eigenvector hconn hu1 heig with hpos | hneg
  · exact hpos.symm
  · exfalso
    have hr := congrFun hneg r
    simp only [u, ↓reduceIte, Pi.neg_apply] at hr
    linarith [perronVec_pos hconn r, div_pos zero_lt_one (Real.sqrt_pos.mpr zero_lt_two)]

/-- At the hub vertex `r` of a nontrivial finite star graph `SimpleGraph.starGraph r`, the unit
Perron eigenvector equals $1 / \sqrt{2}$. -/
theorem perronVec_starGraph_center {V : Type*} [Fintype V] [Nontrivial V] (r : V) :
    perronVec (SimpleGraph.starGraph r) r = 1 / Real.sqrt 2 := by
  classical rw [perronVec_starGraph_eq r]; simp

/-- At every leaf vertex `v ≠ r` of `SimpleGraph.starGraph r`, the unit Perron eigenvector equals
$1 / \sqrt{2(|V| - 1)}$. -/
theorem perronVec_starGraph_of_ne {V : Type*} [Fintype V] (r : V) {v : V} (hv : v ≠ r) :
    perronVec (SimpleGraph.starGraph r) v =
      1 / Real.sqrt (2 * ((Fintype.card V : ℝ) - 1)) := by
  classical
  have : Nontrivial V := ⟨⟨v, r, hv⟩⟩
  rw [perronVec_starGraph_eq r]; simp [hv]

/-- For a nontrivial finite star graph `SimpleGraph.starGraph r`, the Perron-weighted average
degree is $\alpha(K_{1, n-1}) = |V| / 2$. -/
theorem eigenvectorDegreeAlpha_starGraph {V : Type*} [Fintype V] [Nontrivial V] (r : V) :
    eigenvectorDegreeAlpha (SimpleGraph.starGraph r) = (Fintype.card V : ℝ) / 2 := by
  classical
  have hn2 : (2 : ℝ) ≤ (Fintype.card V : ℝ) := Nat.ofNat_le_cast.mpr Fintype.one_lt_card
  have hn1_pos : 0 < (Fintype.card V : ℝ) - 1 := by linarith
  have h2n1_pos : 0 < 2 * ((Fintype.card V : ℝ) - 1) := by positivity
  rw [eigenvectorDegreeAlpha_eq_sum, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ r)]
  have hdeg_r : (degreeNat (SimpleGraph.starGraph r) r : ℝ) = (Fintype.card V : ℝ) - 1 := by
    rw [degreeNat_eq, SimpleGraph.degree_starGraph_center, Nat.cast_sub Fintype.card_pos,
      Nat.cast_one]
  have hpv_r : (perronVec (SimpleGraph.starGraph r) r) ^ 2 = 1 / 2 := by
    rw [perronVec_starGraph_center, div_pow, one_pow, Real.sq_sqrt zero_le_two]
  have hleaves : ∑ v ∈ Finset.univ.erase r,
      (degreeNat (SimpleGraph.starGraph r) v : ℝ) * (perronVec (SimpleGraph.starGraph r) v) ^ 2 =
        1 / 2 := by
    have hterm : ∀ v ∈ Finset.univ.erase r,
        (degreeNat (SimpleGraph.starGraph r) v : ℝ) *
          (perronVec (SimpleGraph.starGraph r) v) ^ 2 =
            1 / (2 * ((Fintype.card V : ℝ) - 1)) := fun v hv ↦ by
      have hne : v ≠ r := (Finset.mem_erase.mp hv).1
      rw [degreeNat_eq, SimpleGraph.degree_starGraph_of_ne_center hne, Nat.cast_one, one_mul,
        perronVec_starGraph_of_ne r hne, div_pow, one_pow, Real.sq_sqrt h2n1_pos.le]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul,
      Finset.card_erase_of_mem (Finset.mem_univ r), Finset.card_univ,
      Nat.cast_sub Fintype.card_pos, Nat.cast_one]
    field_simp [hn1_pos.ne']
  rw [hdeg_r, hpv_r, hleaves]; ring

/-- Exact eigenvector-degree parameter $\gamma(K_{1, n-1}) = |V| / \sqrt{|V| - 1} - 1$ of a
nontrivial finite star graph. -/
theorem eigenvectorDegreeGamma_starGraph {V : Type*} [Fintype V] [Nontrivial V] (r : V) :
    eigenvectorDegreeGamma (SimpleGraph.starGraph r) =
      (Fintype.card V : ℝ) / Real.sqrt ((Fintype.card V : ℝ) - 1) - 1 := by
  classical
  rw [eigenvectorDegreeGamma_def, eigenvectorDegreeAlpha_starGraph, adjSpectralRadius_starGraph]
  ring

/-- Two-sided $\Theta(\sqrt{\Delta})$ bounds for $\gamma(K_{1, n-1})$:
$\sqrt{\Delta} - 1 \le \gamma(K_{1, n-1})$, and for $|V| \ge 3$,
$\gamma(K_{1, n-1}) \le 2 \sqrt{\Delta}$. -/
theorem eigenvectorDegreeGamma_starGraph_bounds {V : Type*} [Fintype V] [Nontrivial V] (r : V) :
    Real.sqrt (maxDegreeNat (SimpleGraph.starGraph r) : ℝ) - 1 ≤
        eigenvectorDegreeGamma (SimpleGraph.starGraph r) ∧
      (3 ≤ Fintype.card V →
        eigenvectorDegreeGamma (SimpleGraph.starGraph r) ≤
          2 * Real.sqrt (maxDegreeNat (SimpleGraph.starGraph r) : ℝ)) := by
  have hn2 : (2 : ℝ) ≤ (Fintype.card V : ℝ) := Nat.ofNat_le_cast.mpr Fintype.one_lt_card
  have hn1_pos : 0 < (Fintype.card V : ℝ) - 1 := by linarith
  have hsqrt_pos : 0 < Real.sqrt ((Fintype.card V : ℝ) - 1) := Real.sqrt_pos.mpr hn1_pos
  have hmax : (maxDegreeNat (SimpleGraph.starGraph r) : ℝ) = (Fintype.card V : ℝ) - 1 := by
    rw [maxDegreeNat_starGraph, Nat.cast_sub Fintype.card_pos, Nat.cast_one]
  rw [eigenvectorDegreeGamma_starGraph, hmax]
  refine ⟨?_, fun h3 ↦ ?_⟩
  · have hle : Real.sqrt ((Fintype.card V : ℝ) - 1) ≤
        (Fintype.card V : ℝ) / Real.sqrt ((Fintype.card V : ℝ) - 1) := by
      rw [le_div_iff₀ hsqrt_pos, Real.mul_self_sqrt hn1_pos.le]; linarith
    linarith
  · have hn3 : (3 : ℝ) ≤ (Fintype.card V : ℝ) := Nat.ofNat_le_cast.mpr h3
    have hmul : (Fintype.card V : ℝ) - Real.sqrt ((Fintype.card V : ℝ) - 1) ≤
        2 * ((Fintype.card V : ℝ) - 1) := by linarith
    have hdiv := (div_le_iff₀ hsqrt_pos).mpr
      (show (Fintype.card V : ℝ) - Real.sqrt ((Fintype.card V : ℝ) - 1) ≤
          2 * Real.sqrt ((Fintype.card V : ℝ) - 1) * Real.sqrt ((Fintype.card V : ℝ) - 1) by
        rwa [mul_assoc, Real.mul_self_sqrt hn1_pos.le])
    rwa [sub_div, div_self hsqrt_pos.ne'] at hdiv

/-- On at least $3$ vertices, the second largest adjacency eigenvalue of `SimpleGraph.starGraph r`
is $0$. -/
theorem secondAdjEigenvalue_starGraph {V : Type*} [Fintype V] (r : V)
    (hcard : 3 ≤ Fintype.card V) :
    secondAdjEigenvalue (SimpleGraph.starGraph r) = 0 := by
  classical
  have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  have hconn := SimpleGraph.connected_starGraph r
  have hn3 : (3 : ℝ) ≤ (Fintype.card V : ℝ) := Nat.ofNat_le_cast.mpr hcard
  have hn1_pos : 0 < (Fintype.card V : ℝ) - 1 := by linarith
  have hmat := adjMatrixReal_starGraph_eq r
  refine le_antisymm ?_ ?_
  · refine secondAdjEigenvalue_le_of_forall_orth hconn fun w horth ↦ ?_
    set c : V → ℝ := fun v ↦ if v = r then 0 else 1
    set S : ℝ := ∑ v ∈ Finset.univ.erase r, w v
    have hcw : c ⬝ᵥ w = S := by
      simp only [dotProduct, c]
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ r)]
      simp only [↓reduceIte, zero_mul, zero_add]
      exact Finset.sum_congr rfl fun v hv ↦ by simp [(Finset.mem_erase.mp hv).1]
    have horth_exp : (1 / Real.sqrt 2) * w r +
        (1 / Real.sqrt (2 * ((Fintype.card V : ℝ) - 1))) * S = 0 := by
      rw [← horth, dotProduct, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ r),
        perronVec_starGraph_center]
      congr 1; rw [Finset.mul_sum]
      exact (Finset.sum_congr rfl fun v hv ↦ by
        rw [perronVec_starGraph_of_ne r (Finset.mem_erase.mp hv).1]).symm
    have hS : S = -Real.sqrt ((Fintype.card V : ℝ) - 1) * w r := by
      have hmul := congrArg (fun t ↦ Real.sqrt (2 * ((Fintype.card V : ℝ) - 1)) * t) horth_exp
      have hsqrt_mul : Real.sqrt (2 * ((Fintype.card V : ℝ) - 1)) =
          Real.sqrt 2 * Real.sqrt ((Fintype.card V : ℝ) - 1) := Real.sqrt_mul zero_le_two _
      have hsqrt2_ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr zero_lt_two).ne'
      have h2n1_ne : Real.sqrt (2 * ((Fintype.card V : ℝ) - 1)) ≠ 0 :=
        (Real.sqrt_pos.mpr (by positivity)).ne'
      have h1 : Real.sqrt (2 * ((Fintype.card V : ℝ) - 1)) * ((1 / Real.sqrt 2) * w r) =
          Real.sqrt ((Fintype.card V : ℝ) - 1) * w r := by rw [hsqrt_mul]; field_simp [hsqrt2_ne]
      have h2 : Real.sqrt (2 * ((Fintype.card V : ℝ) - 1)) *
          ((1 / Real.sqrt (2 * ((Fintype.card V : ℝ) - 1))) * S) = S := by field_simp [h2n1_ne]
      simp only [mul_add, mul_zero] at hmul; linarith
    have hquad : w ⬝ᵥ adjMatrixReal (SimpleGraph.starGraph r) *ᵥ w = 2 * w r * S := by
      rw [hmat, symmRowColMatrix_mulVec, dotProduct_add, dotProduct_smul, dotProduct_smul,
        dotProduct_single, mul_one, smul_eq_mul, smul_eq_mul, hcw, dotProduct_comm w c, hcw]
      ring
    rw [hquad, hS, zero_mul]
    linarith [mul_nonneg (mul_nonneg zero_le_two (Real.sqrt_nonneg ((Fintype.card V : ℝ) - 1)))
      (sq_nonneg (w r))]
  · have herase_card : 1 < (Finset.univ.erase r).card := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ r), Finset.card_univ]; omega
    obtain ⟨u, hu_mem, v, hv_mem, huv⟩ := Finset.one_lt_card.mp herase_card
    have hur : u ≠ r := (Finset.mem_erase.mp hu_mem).1
    have hvr : v ≠ r := (Finset.mem_erase.mp hv_mem).1
    let z : V → ℝ := (Pi.single u 1 : V → ℝ) - (Pi.single v 1 : V → ℝ)
    have hz_ne : z ≠ 0 := fun h0 ↦ by have h1 := congrFun h0 u; simp [z, huv] at h1
    have horth_z : perronVec (SimpleGraph.starGraph r) ⬝ᵥ z = 0 := by
      simp [z, dotProduct_sub, perronVec_starGraph_of_ne r hur, perronVec_starGraph_of_ne r hvr]
    have hAz : adjMatrixReal (SimpleGraph.starGraph r) *ᵥ z = 0 := by
      rw [hmat, symmRowColMatrix_mulVec]
      have hcz : (fun x ↦ if x = r then (0 : ℝ) else 1) ⬝ᵥ z = 0 := by
        simp [z, dotProduct_sub, hur, hvr]
      have hzr : z r = 0 := by simp [z, hur.symm, hvr.symm]
      rw [hcz, hzr, zero_smul, zero_smul, add_zero]
    refine le_secondAdjEigenvalue_of_orth hconn hz_ne horth_z ?_
    rw [hAz, dotProduct_zero, zero_mul]

/-- On at least $3$ vertices, the adjacency spectral gap of `SimpleGraph.starGraph r` equals
$\sqrt{|V| - 1}$. -/
theorem adjSpectralGap_starGraph {V : Type*} [Fintype V] (r : V)
    (hcard : 3 ≤ Fintype.card V) :
    adjSpectralGap (SimpleGraph.starGraph r) = Real.sqrt ((Fintype.card V : ℝ) - 1) := by
  classical
  rw [adjSpectralGap_def, adjSpectralRadius_starGraph r, secondAdjEigenvalue_starGraph r hcard,
    sub_zero]

/-- On at least $3$ vertices, the resolvent threshold $\delta_{\mathrm{gap}} / (4\Delta)$ of
`SimpleGraph.starGraph r` equals $1 / (4 \sqrt{|V| - 1})$. -/
theorem resolventThreshold_starGraph {V : Type*} [Fintype V] (r : V)
    (hcard : 3 ≤ Fintype.card V) :
    adjSpectralGap (SimpleGraph.starGraph r) /
        (4 * (maxDegreeNat (SimpleGraph.starGraph r) : ℝ)) =
      1 / (4 * Real.sqrt ((Fintype.card V : ℝ) - 1)) := by
  have : Nonempty V := ⟨r⟩
  have hn3 : (3 : ℝ) ≤ (Fintype.card V : ℝ) := Nat.ofNat_le_cast.mpr hcard
  have hn1_pos : 0 < (Fintype.card V : ℝ) - 1 := by linarith
  have hsqrt_pos : 0 < Real.sqrt ((Fintype.card V : ℝ) - 1) := Real.sqrt_pos.mpr hn1_pos
  rw [adjSpectralGap_starGraph r hcard, maxDegreeNat_starGraph r,
    Nat.cast_sub Fintype.card_pos, Nat.cast_one,
    div_eq_div_iff (by positivity) (by positivity), one_mul]
  calc Real.sqrt ((Fintype.card V : ℝ) - 1) * (4 * Real.sqrt ((Fintype.card V : ℝ) - 1))
      = 4 * (Real.sqrt ((Fintype.card V : ℝ) - 1) * Real.sqrt ((Fintype.card V : ℝ) - 1)) := by
        ring
    _ = 4 * ((Fintype.card V : ℝ) - 1) := by rw [Real.mul_self_sqrt hn1_pos.le]

/-- Every edge $\{r, v\}$ (`v ≠ r`) of `SimpleGraph.starGraph r` has effective resistance $1$. -/
theorem effectiveResistance_starGraph {V : Type*} [Fintype V] (r : V) {v : V} (hv : v ≠ r) :
    (SimpleGraph.starGraph r).effectiveResistance 1 r v = 1 :=
  effectiveResistance_of_isTree (SimpleGraph.isTree_starGraph r)
    (SimpleGraph.starGraph_center_adj hv.symm)

/-- Every edge $\{r, v\}$ (`v ≠ r`) of `SimpleGraph.starGraph r` has Spielman–Srivastava sampling
probability $1 / (|V| - 1)$. -/
theorem ssEdgeProb_starGraph {V : Type*} [Fintype V] (r : V) {v : V} (hv : v ≠ r) :
    ssEdgeProb (SimpleGraph.starGraph r) s(r, v) = 1 / ((Fintype.card V : ℝ) - 1) := by
  rw [ssEdgeProb_mk_of_connected (SimpleGraph.connected_starGraph r),
    effectiveResistance_starGraph r hv]

/-! ### 2. Barbell Graph $K_m\text{--}K_m$ (`SimpleGraph.barbellGraph m 0 m`) -/

section BarbellGraph

private lemma maxDegreeNat_eq_of_iso {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    maxDegreeNat G = maxDegreeNat H := by
  classical
  rw [maxDegreeNat_eq, maxDegreeNat_eq]
  rcases isEmpty_or_nonempty V with hV | hV
  · have : IsEmpty W := e.toEquiv.symm.isEmpty
    simp [SimpleGraph.maxDegree]
  · have : Nonempty W := hV.map e
    refine le_antisymm ?_ ?_
    · obtain ⟨v, hv⟩ := G.exists_maximal_degree_vertex
      rw [hv, ← e.degree_eq v]
      exact H.degree_le_maxDegree (e v)
    · obtain ⟨w, hw⟩ := H.exists_maximal_degree_vertex
      rw [hw, ← e.symm.degree_eq w]
      exact G.degree_le_maxDegree (e.symm w)

private lemma secondAdjEigenvalue_eq_of_iso {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    secondAdjEigenvalue G = secondAdjEigenvalue H := by
  classical
  have hcard : Fintype.card V = Fintype.card W := Fintype.card_congr e.toEquiv
  rw [secondAdjEigenvalue_def, secondAdjEigenvalue_def]
  split_ifs with hV hW hW
  · have h := congrFun e.adjEigenvalues_eq ⟨1, hV⟩; simpa [Fin.cast_mk] using h
  · omega
  · omega
  · rfl

private def barbellBoolGraph (m : ℕ) : SimpleGraph (Bool × Fin m) where
  Adj x y := (x.1 = y.1 ∧ x.2 ≠ y.2) ∨ (x.1 ≠ y.1 ∧ x.2.val = 0 ∧ y.2.val = 0)
  symm.symm _ _ := by simp [eq_comm, and_comm]
  loopless.irrefl _ := by simp

private lemma barbellBoolGraph_adj {m : ℕ} {x y : Bool × Fin m} :
    (barbellBoolGraph m).Adj x y ↔
      (x.1 = y.1 ∧ x.2 ≠ y.2) ∨ (x.1 ≠ y.1 ∧ x.2.val = 0 ∧ y.2.val = 0) :=
  Iff.rfl

private def barbellBoolEquiv (m : ℕ) : (Bool × Fin m) ≃ (Fin m ⊕ Fin 0 ⊕ Fin m) where
  toFun
    | (false, a) => .inl a
    | (true, b) => .inr (.inr b)
  invFun
    | .inl a => (false, a)
    | .inr (.inl i) => Fin.elim0 i
    | .inr (.inr b) => (true, b)
  left_inv x := by rcases x with ⟨b, a⟩; cases b <;> rfl
  right_inv y := by
    rcases y with a | (i | b)
    · rfl
    · exact Fin.elim0 i
    · rfl

private def barbellBoolIso (m : ℕ) : barbellBoolGraph m ≃g SimpleGraph.barbellGraph m 0 m where
  toEquiv := barbellBoolEquiv m
  map_rel_iff' {x y} := by
    rcases x with ⟨b₁, i₁⟩; rcases y with ⟨b₂, i₂⟩
    cases b₁ <;> cases b₂ <;> simp [barbellBoolEquiv, barbellBoolGraph_adj, eq_comm, and_comm]

private local instance instDecidableRelBarbellBoolGraphAdj (m : ℕ) :
    DecidableRel (barbellBoolGraph m).Adj :=
  fun x y ↦ inferInstanceAs
    (Decidable ((x.1 = y.1 ∧ x.2 ≠ y.2) ∨ (x.1 ≠ y.1 ∧ x.2.val = 0 ∧ y.2.val = 0)))

private lemma connected_barbellBoolGraph {m : ℕ} (hm : 1 ≤ m) :
    (barbellBoolGraph m).Connected := by
  let i₀ : Fin m := ⟨0, hm⟩
  have : Nonempty (Bool × Fin m) := ⟨(false, i₀)⟩
  have hreach_base : ∀ x : Bool × Fin m, (barbellBoolGraph m).Reachable x (false, i₀) := by
    rintro ⟨b, i⟩
    have hbi : (barbellBoolGraph m).Reachable (b, i) (b, i₀) := by
      by_cases hi : i = i₀
      · subst hi; exact SimpleGraph.Reachable.refl _
      · exact ((barbellBoolGraph_adj (x := (b, i)) (y := (b, i₀))).mpr
          (Or.inl ⟨rfl, hi⟩)).reachable
    cases b
    · exact hbi
    · have hbr : (barbellBoolGraph m).Adj (true, i₀) (false, i₀) :=
        (barbellBoolGraph_adj (x := (true, i₀)) (y := (false, i₀))).mpr
          (Or.inr ⟨Bool.noConfusion, rfl, rfl⟩)
      exact hbi.trans hbr.reachable
  exact ⟨fun x y ↦ (hreach_base x).trans (hreach_base y).symm⟩

private lemma barbellBoolGraph_adjMatrix_mulVec {m : ℕ} (hm : 1 ≤ m) (w : Bool × Fin m → ℝ)
    (b : Bool) (i : Fin m) :
    ((barbellBoolGraph m).adjMatrix ℝ *ᵥ w) (b, i) =
      (∑ j ∈ Finset.univ.erase i, w (b, j)) +
        if i.val = 0 then w (!b, ⟨0, hm⟩) else 0 := by
  let i₀ : Fin m := ⟨0, hm⟩
  have hbool : ∀ f : Bool → ℝ, (∑ b' : Bool, f b') = f b + f (!b) := fun f ↦ by
    cases b <;> simp [add_comm]
  simp only [Matrix.mulVec, dotProduct, SimpleGraph.adjMatrix_apply, boole_mul,
    Fintype.sum_prod_type]
  rw [hbool]
  have hsame :
      (∑ j : Fin m, if (barbellBoolGraph m).Adj (b, i) (b, j) then w (b, j) else 0) =
        ∑ j ∈ Finset.univ.erase i, w (b, j) := by
    have hadj : ∀ j : Fin m,
        (if (barbellBoolGraph m).Adj (b, i) (b, j) then w (b, j) else 0) =
          if j ≠ i then w (b, j) else 0 := fun j ↦ by simp [barbellBoolGraph_adj, ne_comm]
    simp_rw [hadj]; rw [← Finset.sum_filter]; congr 1; ext j; simp
  have hopp :
      (∑ j : Fin m, if (barbellBoolGraph m).Adj (b, i) (!b, j) then w (!b, j) else 0) =
        if i.val = 0 then w (!b, i₀) else 0 := by
    have hb_ne : b ≠ !b := by cases b <;> decide
    have hadj : ∀ j : Fin m,
        (if (barbellBoolGraph m).Adj (b, i) (!b, j) then w (!b, j) else 0) =
          if i.val = 0 ∧ j = i₀ then w (!b, j) else 0 := fun j ↦ by
      by_cases hi0 : i.val = 0 <;> by_cases hj0 : j = i₀
      · subst hj0; simp [barbellBoolGraph_adj, hb_ne, hi0, i₀]
      · have hjv : j.val ≠ 0 := fun h0 ↦ hj0 (Fin.ext h0)
        simp [barbellBoolGraph_adj, hb_ne, hi0, hj0, hjv]
      · simp [barbellBoolGraph_adj, hb_ne, hi0]
      · simp [barbellBoolGraph_adj, hb_ne, hi0]
    simp_rw [hadj]
    by_cases hi0 : i.val = 0 <;> simp [hi0]
  rw [hsame, hopp]

private lemma degree_barbellBoolGraph_eq {m : ℕ} (hm : 1 ≤ m) (b : Bool) (i : Fin m) :
    (barbellBoolGraph m).degree (b, i) = (m - 1) + if i.val = 0 then 1 else 0 := by
  have h1 := barbellBoolGraph_adjMatrix_mulVec hm (Function.const _ (1 : ℝ)) b i
  rw [SimpleGraph.adjMatrix_mulVec_const_apply, mul_one] at h1
  simp only [Function.const_apply, Finset.sum_const, nsmul_eq_mul, mul_one,
    Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin] at h1
  have hrhs : ((m - 1 : ℕ) : ℝ) + (if i.val = 0 then (1 : ℝ) else 0) =
      (((m - 1) + if i.val = 0 then 1 else 0 : ℕ) : ℝ) := by split_ifs <;> simp
  exact Nat.cast_injective (h1.trans hrhs)

private lemma maxDegreeNat_barbellBoolGraph {m : ℕ} (hm : 1 ≤ m) :
    maxDegreeNat (barbellBoolGraph m) = m := by
  have : Nonempty (Bool × Fin m) := ⟨(false, ⟨0, hm⟩)⟩
  rw [maxDegreeNat_eq]
  refine le_antisymm ?_ ?_
  · obtain ⟨⟨b, i⟩, hx⟩ := (barbellBoolGraph m).exists_maximal_degree_vertex
    rw [hx, degree_barbellBoolGraph_eq hm b i]; split_ifs <;> omega
  · have hdeg := degree_barbellBoolGraph_eq hm false ⟨0, hm⟩
    simp only [↓reduceIte] at hdeg
    calc m = m - 1 + 1 := by omega
      _ = (barbellBoolGraph m).degree (false, ⟨0, hm⟩) := hdeg.symm
      _ ≤ (barbellBoolGraph m).maxDegree :=
        (barbellBoolGraph m).degree_le_maxDegree (false, ⟨0, hm⟩)

private lemma sum_erase_ite_zero_eq {m : ℕ} (hm : 2 ≤ m) (c : ℝ) (i : Fin m) :
    (∑ j ∈ Finset.univ.erase i, (if j.val = 0 then c else 1)) =
      if i.val = 0 then (m : ℝ) - 1 else c + ((m : ℝ) - 2) := by
  have hm1 : 1 ≤ m := by omega
  let i₀ : Fin m := ⟨0, hm1⟩
  by_cases hi0 : i.val = 0
  · have hi : i = i₀ := Fin.ext hi0; subst hi
    have hterm : ∀ j ∈ Finset.univ.erase i₀, (if j.val = 0 then c else 1) = 1 := fun j hj ↦ by
      have hne : j.val ≠ 0 := fun h0 ↦ (Finset.mem_erase.mp hj).1 (Fin.ext h0)
      simp [hne]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, mul_one,
      Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_univ, Fintype.card_fin,
      Nat.cast_sub hm1, Nat.cast_one]
    simp [i₀]
  · have hi_ne : i ≠ i₀ := fun h ↦ hi0 (congrArg Fin.val h)
    have hi0_mem : i₀ ∈ Finset.univ.erase i :=
      Finset.mem_erase.mpr ⟨hi_ne.symm, Finset.mem_univ _⟩
    rw [← Finset.add_sum_erase _ _ hi0_mem]
    have hterm : ∀ j ∈ (Finset.univ.erase i).erase i₀, (if j.val = 0 then c else 1) = 1 :=
      fun j hj ↦ by
        have hval0 : j.val ≠ 0 := fun h0 ↦ (Finset.mem_erase.mp hj).1 (Fin.ext h0)
        simp [hval0]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, mul_one,
      Finset.card_erase_of_mem hi0_mem, Finset.card_erase_of_mem (Finset.mem_univ i),
      Finset.card_univ, Fintype.card_fin, show m - 1 - 1 = m - 2 by omega,
      Nat.cast_sub hm, Nat.cast_ofNat]
    simp [hi0, i₀]

private lemma barbellGraph_mu_props {m : ℕ} (hm : 2 ≤ m) :
    let μ : ℝ := ((m : ℝ) - 1 + Real.sqrt (((m : ℝ) - 1) ^ 2 + 4)) / 2
    1 < μ - ((m : ℝ) - 2) ∧ μ ^ 2 = ((m : ℝ) - 1) * μ + 1 := by
  intro μ
  have hmr : (2 : ℝ) ≤ (m : ℝ) := Nat.ofNat_le_cast.mpr hm
  have hlt : (m : ℝ) - 1 < Real.sqrt (((m : ℝ) - 1) ^ 2 + 4) := by
    rw [Real.lt_sqrt (by linarith)]; linarith
  have h2 : (2 * μ - ((m : ℝ) - 1)) ^ 2 = ((m : ℝ) - 1) ^ 2 + 4 := by
    rw [show 2 * μ - ((m : ℝ) - 1) = Real.sqrt (((m : ℝ) - 1) ^ 2 + 4) by dsimp [μ]; ring,
      Real.sq_sqrt (by positivity)]
  exact ⟨by dsimp [μ]; linarith, by linarith⟩

private lemma barbellGraph_nu_props {m : ℕ} (hm : 2 ≤ m) :
    let ν : ℝ := ((m : ℝ) - 3 + Real.sqrt (((m : ℝ) + 1) ^ 2 - 4)) / 2
    0 < ν ∧ ν ^ 2 = ((m : ℝ) - 3) * ν + 2 * (m : ℝ) - 3 := by
  intro ν
  have hmr : (2 : ℝ) ≤ (m : ℝ) := Nat.ofNat_le_cast.mpr hm
  have hdisc_pos : 0 < ((m : ℝ) + 1) ^ 2 - 4 := by nlinarith
  have hlt : (m : ℝ) - 1 < Real.sqrt (((m : ℝ) + 1) ^ 2 - 4) := by
    rw [Real.lt_sqrt (by linarith)]; nlinarith
  have h2 : (2 * ν - ((m : ℝ) - 3)) ^ 2 = ((m : ℝ) + 1) ^ 2 - 4 := by
    rw [show 2 * ν - ((m : ℝ) - 3) = Real.sqrt (((m : ℝ) + 1) ^ 2 - 4) by dsimp [ν]; ring,
      Real.sq_sqrt hdisc_pos.le]
  exact ⟨by dsimp [ν]; linarith, by linarith⟩

private lemma barbellBoolGraph_pos_eigenvector {m : ℕ} (hm : 2 ≤ m) :
    let μ : ℝ := ((m : ℝ) - 1 + Real.sqrt (((m : ℝ) - 1) ^ 2 + 4)) / 2
    let u : Bool × Fin m → ℝ := fun x ↦ if x.2.val = 0 then μ - ((m : ℝ) - 2) else 1
    (∀ x, 0 < u x) ∧ (barbellBoolGraph m).adjMatrix ℝ *ᵥ u = μ • u := by
  intro μ u
  have hm1 : 1 ≤ m := by omega
  obtain ⟨hc_gt_one, hμ_sq⟩ := barbellGraph_mu_props hm
  change 1 < μ - ((m : ℝ) - 2) at hc_gt_one
  change μ ^ 2 = ((m : ℝ) - 1) * μ + 1 at hμ_sq
  refine ⟨fun x ↦ by dsimp [u]; split_ifs <;> linarith, ?_⟩
  ext ⟨b, i⟩
  rw [barbellBoolGraph_adjMatrix_mulVec hm1 u b i, Pi.smul_apply, smul_eq_mul]
  change (∑ j ∈ Finset.univ.erase i, (if j.val = 0 then μ - ((m : ℝ) - 2) else 1)) + _ = _
  rw [sum_erase_ite_zero_eq hm]
  by_cases hi0 : i.val = 0 <;> simp [hi0, u]; nlinarith [hμ_sq]

private lemma adjSpectralRadius_barbellBoolGraph {m : ℕ} (hm : 2 ≤ m) :
    (barbellBoolGraph m).adjSpectralRadius =
      ((m : ℝ) - 1 + Real.sqrt (((m : ℝ) - 1) ^ 2 + 4)) / 2 := by
  have hm1 : 1 ≤ m := by omega
  have : Nonempty (Bool × Fin m) := ⟨(false, ⟨0, hm1⟩)⟩
  obtain ⟨hu_pos, heig⟩ := barbellBoolGraph_pos_eigenvector hm
  have hnn : ∀ x y, 0 ≤ (barbellBoolGraph m).adjMatrix ℝ x y := fun x y ↦ by
    rw [← adjMatrixReal_eq]; exact adjMatrixReal_nonneg _ x y
  rw [SimpleGraph.adjSpectralRadius_def]
  exact Matrix.realSpectralRadius_eq_of_mulVec_eq_smul hnn hu_pos heig

private lemma barbellBoolGraph_quad_form {m : ℕ} (hm : 1 ≤ m) (p : Fin m → ℝ) (s : Bool → ℝ)
    (hs_sq : ∀ b : Bool, (s b) ^ 2 = 1) :
    let w : Bool × Fin m → ℝ := fun x ↦ s x.1 * p x.2
    let i₀ : Fin m := ⟨0, hm⟩
    let S : ℝ := ∑ j ∈ Finset.univ.erase i₀, p j
    let Q : ℝ := ∑ j ∈ Finset.univ.erase i₀, (p j) ^ 2
    w ⬝ᵥ w = 2 * ((p i₀) ^ 2 + Q) ∧
      w ⬝ᵥ ((barbellBoolGraph m).adjMatrix ℝ *ᵥ w) =
        2 * (s false * s true * (p i₀) ^ 2 + 2 * p i₀ * S + S ^ 2 - Q) := by
  intro w i₀ S Q
  have hsum_bool : ∀ f : Bool → ℝ, (∑ b : Bool, f b) = f false + f true := fun f ↦ by
    rw [Fintype.sum_bool, add_comm]
  have hww : w ⬝ᵥ w = 2 * ((p i₀) ^ 2 + Q) := by
    simp only [dotProduct, Fintype.sum_prod_type]; rw [hsum_bool]
    have hb_eq : ∀ b : Bool, (∑ i : Fin m, w (b, i) * w (b, i)) = (p i₀) ^ 2 + Q := fun b ↦ by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀)]
      have hterm : ∀ i : Fin m, w (b, i) * w (b, i) = (p i) ^ 2 := fun i ↦ by
        nlinarith [hs_sq b]
      rw [hterm i₀, Finset.sum_congr rfl fun j _ ↦ hterm j]
    rw [hb_eq false, hb_eq true]; ring
  refine ⟨hww, ?_⟩
  have hclique_sum : (∑ i : Fin m, p i * (∑ j ∈ Finset.univ.erase i, p j)) =
      2 * p i₀ * S + S ^ 2 - Q := by
    have htot : ∀ i : Fin m, ∑ j ∈ Finset.univ.erase i, p j = (p i₀ + S) - p i := fun i ↦ by
      linarith [(Finset.add_sum_erase Finset.univ p (Finset.mem_univ i₀)).symm,
        (Finset.add_sum_erase Finset.univ p (Finset.mem_univ i)).symm]
    simp_rw [htot, mul_sub]
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul,
      ← Finset.add_sum_erase Finset.univ p (Finset.mem_univ i₀)]
    have hall_sq : ∑ i : Fin m, p i * p i = (p i₀) ^ 2 + Q := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀)]; simp only [sq, Q]
    rw [hall_sq]; dsimp [S]; ring
  simp only [dotProduct, Fintype.sum_prod_type]; rw [hsum_bool]
  have hb_quad : ∀ b : Bool,
      (∑ i : Fin m, w (b, i) * ((barbellBoolGraph m).adjMatrix ℝ *ᵥ w) (b, i)) =
        (2 * p i₀ * S + S ^ 2 - Q) + s b * s (!b) * (p i₀) ^ 2 := fun b ↦ by
    have hterm : ∀ i : Fin m,
        w (b, i) * ((barbellBoolGraph m).adjMatrix ℝ *ᵥ w) (b, i) =
          p i * (∑ j ∈ Finset.univ.erase i, p j) +
            if i = i₀ then s b * s (!b) * (p i₀) ^ 2 else 0 := fun i ↦ by
      rw [barbellBoolGraph_adjMatrix_mulVec hm w b i]
      have hsb : ∑ j ∈ Finset.univ.erase i, w (b, j) = s b * ∑ j ∈ Finset.univ.erase i, p j := by
        dsimp [w]; rw [Finset.mul_sum]
      rw [hsb]
      by_cases hi : i = i₀
      · subst hi; simp only [↓reduceIte, w, i₀]
        linear_combination (p ⟨0, hm⟩ * ∑ j ∈ Finset.univ.erase ⟨0, hm⟩, p j) * hs_sq b
      · have h0 : i.val ≠ 0 := fun hval ↦ hi (Fin.ext hval)
        simp only [h0, ↓reduceIte, hi, add_zero, w]
        linear_combination (p i * ∑ j ∈ Finset.univ.erase i, p j) * hs_sq b
    simp_rw [hterm]
    rw [Finset.sum_add_distrib, hclique_sum, Finset.sum_ite_eq' Finset.univ i₀]; simp
  rw [hb_quad false, hb_quad true]; simp only [Bool.not_false, Bool.not_true]; ring

private lemma sq_sum_erase_le {m : ℕ} (hm1 : 1 ≤ m) (f : Fin m → ℝ) :
    (∑ j ∈ Finset.univ.erase ⟨0, hm1⟩, f j) ^ 2 ≤
      ((m : ℝ) - 1) * ∑ j ∈ Finset.univ.erase ⟨0, hm1⟩, (f j) ^ 2 := by
  have hcard_er : ((Finset.univ.erase (⟨0, hm1⟩ : Fin m)).card : ℝ) = (m : ℝ) - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin,
      Nat.cast_sub hm1, Nat.cast_one]
  rw [← hcard_er]; exact sq_finset_sum_le_card_mul_sum_sq _ f

private lemma barbellBoolGraph_sym_quad_nonpos {m : ℕ} (hm : 2 ≤ m) (p : Fin m → ℝ)
    (horth_p :
      (((m : ℝ) - 1 + Real.sqrt (((m : ℝ) - 1) ^ 2 + 4)) / 2 - ((m : ℝ) - 2)) * p ⟨0, by omega⟩ +
        ∑ j ∈ Finset.univ.erase ⟨0, by omega⟩, p j = 0) :
    let w_sym : Bool × Fin m → ℝ := fun x ↦ (1 : ℝ) * p x.2
    w_sym ⬝ᵥ ((barbellBoolGraph m).adjMatrix ℝ *ᵥ w_sym) ≤ 0 := by
  intro w_sym
  have hm1 : 1 ≤ m := by omega
  have hmr : (2 : ℝ) ≤ (m : ℝ) := Nat.ofNat_le_cast.mpr hm
  let i₀ : Fin m := ⟨0, hm1⟩
  set μ : ℝ := ((m : ℝ) - 1 + Real.sqrt (((m : ℝ) - 1) ^ 2 + 4)) / 2
  set c_pos : ℝ := μ - ((m : ℝ) - 2)
  obtain ⟨hc_gt_one, hμ_sq⟩ := barbellGraph_mu_props hm
  change 1 < c_pos at hc_gt_one
  change μ ^ 2 = ((m : ℝ) - 1) * μ + 1 at hμ_sq
  obtain ⟨_, hq_s⟩ := barbellBoolGraph_quad_form hm1 p (fun _ ↦ 1) (fun _ ↦ one_pow 2)
  change w_sym ⬝ᵥ ((barbellBoolGraph m).adjMatrix ℝ *ᵥ w_sym) = _ at hq_s
  set S : ℝ := ∑ j ∈ Finset.univ.erase i₀, p j
  set Q : ℝ := ∑ j ∈ Finset.univ.erase i₀, (p j) ^ 2
  have hS_eq : S = -c_pos * p i₀ := by change c_pos * p i₀ + S = 0 at horth_p; linarith
  have hcs_p : S ^ 2 ≤ ((m : ℝ) - 1) * Q := sq_sum_erase_le hm1 p
  set d : ℝ := c_pos - 1
  have hd_pos : 0 < d := by dsimp [d]; linarith
  have hd_eq : ((m : ℝ) - 1) * d = 1 - d ^ 2 := by
    rw [show d = μ - ((m : ℝ) - 1) by dsimp [d, c_pos]; ring]; nlinarith [hμ_sq]
  rw [hq_s]; simp only [one_mul]
  have hmul_nonpos : ((m : ℝ) - 1) * ((p i₀) ^ 2 + 2 * p i₀ * S + S ^ 2 - Q) ≤ 0 := by
    have hid : ((m : ℝ) - 1) * ((p i₀) ^ 2 + 2 * p i₀ * S + S ^ 2 - Q) =
        (-d ^ 3 - d ^ 2 - d - 1) * (p i₀) ^ 2 - (((m : ℝ) - 1) * Q - S ^ 2) := by
      rw [hS_eq, show c_pos = d + 1 by dsimp [d]; ring]
      linear_combination d * (p i₀) ^ 2 * hd_eq
    rw [hid]
    linarith [mul_nonpos_of_nonpos_of_nonneg (by nlinarith [pow_pos hd_pos 3, sq_nonneg d] :
      -d ^ 3 - d ^ 2 - d - 1 ≤ 0) (sq_nonneg (p i₀))]
  linarith [nonpos_of_mul_nonpos_right hmul_nonpos (by linarith : 0 < (m : ℝ) - 1)]

private lemma barbellBoolGraph_anti_quad_le {m : ℕ} (hm : 2 ≤ m) (q : Fin m → ℝ) :
    let ν : ℝ := ((m : ℝ) - 3 + Real.sqrt (((m : ℝ) + 1) ^ 2 - 4)) / 2
    let w_anti : Bool × Fin m → ℝ := fun x ↦ (if x.1 then (1 : ℝ) else -1) * q x.2
    w_anti ⬝ᵥ ((barbellBoolGraph m).adjMatrix ℝ *ᵥ w_anti) ≤ ν * (w_anti ⬝ᵥ w_anti) := by
  intro ν w_anti
  have hm1 : 1 ≤ m := by omega
  let i₀ : Fin m := ⟨0, hm1⟩
  obtain ⟨hν_pos, hν_sq⟩ := barbellGraph_nu_props hm
  change 0 < ν at hν_pos
  change ν ^ 2 = ((m : ℝ) - 3) * ν + 2 * (m : ℝ) - 3 at hν_sq
  obtain ⟨hww_a, hq_a⟩ := barbellBoolGraph_quad_form hm1 q (fun b ↦ if b then 1 else -1)
    (fun b ↦ by cases b <;> norm_num)
  change w_anti ⬝ᵥ w_anti = _ at hww_a
  change w_anti ⬝ᵥ ((barbellBoolGraph m).adjMatrix ℝ *ᵥ w_anti) = _ at hq_a
  set T : ℝ := ∑ j ∈ Finset.univ.erase i₀, q j
  set R : ℝ := ∑ j ∈ Finset.univ.erase i₀, (q j) ^ 2
  have hcs_q : T ^ 2 ≤ ((m : ℝ) - 1) * R := sq_sum_erase_le hm1 q
  rw [hww_a, hq_a]; simp only [Bool.false_eq_true, ↓reduceIte, neg_one_mul, mul_one]
  have hν1_sq : (ν + 1) ^ 2 = ((m : ℝ) - 1) * (ν + 2) := by nlinarith [hν_sq]
  have hprod_nn : 0 ≤ ((ν + 1) * (q i₀) ^ 2 - 2 * q i₀ * T + (ν + 1) * R - T ^ 2) * (ν + 1) := by
    have hid : ((ν + 1) * (q i₀) ^ 2 - 2 * q i₀ * T + (ν + 1) * R - T ^ 2) * (ν + 1) =
        ((ν + 1) * q i₀ - T) ^ 2 + (ν + 2) * (((m : ℝ) - 1) * R - T ^ 2) := by
      linear_combination R * hν1_sq
    rw [hid]; exact add_nonneg (sq_nonneg _) (mul_nonneg (by linarith) (by linarith))
  linarith [nonneg_of_mul_nonneg_left hprod_nn (by linarith : 0 < ν + 1)]

private lemma barbellBoolGraph_antisym_eigenvector {m : ℕ} (hm : 2 ≤ m) :
    let ν : ℝ := ((m : ℝ) - 3 + Real.sqrt (((m : ℝ) + 1) ^ 2 - 4)) / 2
    let u_neg : Bool × Fin m → ℝ :=
      fun x ↦ (if x.1 then 1 else -1) * (if x.2.val = 0 then ν - ((m : ℝ) - 2) else 1)
    u_neg ≠ 0 ∧ (barbellBoolGraph m).adjMatrix ℝ *ᵥ u_neg = ν • u_neg := by
  intro ν u_neg
  have hm1 : 1 ≤ m := by omega
  obtain ⟨_, hν_sq⟩ := barbellGraph_nu_props hm
  change ν ^ 2 = ((m : ℝ) - 3) * ν + 2 * (m : ℝ) - 3 at hν_sq
  have hu_ne : u_neg ≠ 0 := fun h0 ↦ by have h1 := congrFun h0 (true, ⟨1, hm⟩); simp [u_neg] at h1
  refine ⟨hu_ne, ?_⟩
  ext ⟨b, i⟩
  rw [barbellBoolGraph_adjMatrix_mulVec hm1 u_neg b i, Pi.smul_apply, smul_eq_mul]
  have hpull : (∑ j ∈ Finset.univ.erase i, u_neg (b, j)) =
      (if b then 1 else -1) *
        ∑ j ∈ Finset.univ.erase i, (if j.val = 0 then ν - ((m : ℝ) - 2) else 1) := by
    dsimp [u_neg]; rw [Finset.mul_sum]
  rw [hpull, sum_erase_ite_zero_eq hm]
  by_cases hi0 : i.val = 0 <;> cases b <;> simp [hi0, u_neg] <;> nlinarith [hν_sq]

private lemma secondAdjEigenvalue_barbellBoolGraph {m : ℕ} (hm : 2 ≤ m) :
    secondAdjEigenvalue (barbellBoolGraph m) =
      ((m : ℝ) - 3 + Real.sqrt (((m : ℝ) + 1) ^ 2 - 4)) / 2 := by
  have hm1 : 1 ≤ m := by omega
  let i₀ : Fin m := ⟨0, hm1⟩
  have : Nontrivial (Bool × Fin m) := ⟨⟨(false, i₀), (true, i₀), fun h ↦ by cases h⟩⟩
  have hconn := connected_barbellBoolGraph hm1
  set μ : ℝ := ((m : ℝ) - 1 + Real.sqrt (((m : ℝ) - 1) ^ 2 + 4)) / 2
  set c_pos : ℝ := μ - ((m : ℝ) - 2)
  set ν : ℝ := ((m : ℝ) - 3 + Real.sqrt (((m : ℝ) + 1) ^ 2 - 4)) / 2
  obtain ⟨hν_pos, _⟩ := barbellGraph_nu_props hm
  change 0 < ν at hν_pos
  let u_pos : Bool × Fin m → ℝ := fun x ↦ if x.2.val = 0 then c_pos else 1
  obtain ⟨hu_pos_pos, hu_pos_eig0⟩ := barbellBoolGraph_pos_eigenvector hm
  change (∀ x, 0 < u_pos x) at hu_pos_pos
  have hu_pos_eig : (barbellBoolGraph m).adjMatrix ℝ *ᵥ u_pos =
      (barbellBoolGraph m).adjSpectralRadius • u_pos := by
    rw [adjSpectralRadius_barbellBoolGraph hm]; exact hu_pos_eig0
  have horth_iff : ∀ w : Bool × Fin m → ℝ,
      perronVec (barbellBoolGraph m) ⬝ᵥ w = 0 ↔ u_pos ⬝ᵥ w = 0 := by
    have hnorm_pos : 0 < u_pos ⬝ᵥ u_pos :=
      Finset.sum_pos (fun x _ ↦ mul_pos (hu_pos_pos x) (hu_pos_pos x)) Finset.univ_nonempty
    set α : ℝ := (Real.sqrt (u_pos ⬝ᵥ u_pos))⁻¹
    have hα_pos : 0 < α := inv_pos.mpr (Real.sqrt_pos.mpr hnorm_pos)
    have hsq : α * α = (u_pos ⬝ᵥ u_pos)⁻¹ := by
      simp only [α, ← mul_inv, Real.mul_self_sqrt hnorm_pos.le]
    have hunit : (α • u_pos) ⬝ᵥ (α • u_pos) = 1 := by
      rw [dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul, ← mul_assoc, hsq,
        inv_mul_cancel₀ hnorm_pos.ne']
    have heig_unit : adjMatrixReal (barbellBoolGraph m) *ᵥ (α • u_pos) =
        (barbellBoolGraph m).adjSpectralRadius • (α • u_pos) := by
      rw [adjMatrixReal_eq, Matrix.mulVec_smul, hu_pos_eig, smul_comm]
    have hpv_eq : perronVec (barbellBoolGraph m) = α • u_pos := by
      rcases eq_or_eq_neg_perronVec_of_unit_eigenvector hconn hunit heig_unit with h1 | h2
      · exact h1.symm
      · exfalso
        have hx := congrFun h2 (false, i₀)
        simp only [Pi.smul_apply, smul_eq_mul, Pi.neg_apply] at hx
        linarith [perronVec_pos hconn (false, i₀), mul_pos hα_pos (hu_pos_pos (false, i₀))]
    intro w; rw [hpv_eq, smul_dotProduct, smul_eq_mul, mul_eq_zero]
    exact ⟨fun h ↦ h.resolve_left hα_pos.ne', fun h ↦ Or.inr h⟩
  refine le_antisymm ?_ ?_
  · refine secondAdjEigenvalue_le_of_forall_orth hconn fun w horth ↦ ?_
    rw [adjMatrixReal_eq]; rw [horth_iff] at horth
    let p : Fin m → ℝ := fun i ↦ (w (false, i) + w (true, i)) / 2
    let q : Fin m → ℝ := fun i ↦ (w (true, i) - w (false, i)) / 2
    let w_sym : Bool × Fin m → ℝ := fun x ↦ (1 : ℝ) * p x.2
    let w_anti : Bool × Fin m → ℝ := fun x ↦ (if x.1 then (1 : ℝ) else -1) * q x.2
    have hw_split : w = w_sym + w_anti := by
      ext ⟨b, i⟩; cases b <;> simp [w_sym, w_anti, p, q] <;> ring
    have hsym_anti_orth : w_sym ⬝ᵥ w_anti = 0 := by
      simp only [dotProduct, Fintype.sum_prod_type, Fintype.sum_bool, ← Finset.sum_add_distrib]
      exact Finset.sum_eq_zero fun i _ ↦ by simp [w_sym, w_anti]
    have hsym_A_anti : w_sym ⬝ᵥ ((barbellBoolGraph m).adjMatrix ℝ *ᵥ w_anti) = 0 := by
      simp only [dotProduct, Fintype.sum_prod_type, Fintype.sum_bool, ← Finset.sum_add_distrib]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      rw [barbellBoolGraph_adjMatrix_mulVec hm1 w_anti false i,
        barbellBoolGraph_adjMatrix_mulVec hm1 w_anti true i]
      have hs_f : ∑ j ∈ Finset.univ.erase i, w_anti (false, j) =
          -(∑ j ∈ Finset.univ.erase i, q j) := by simp [w_anti, Finset.sum_neg_distrib]
      have hs_t : ∑ j ∈ Finset.univ.erase i, w_anti (true, j) =
          ∑ j ∈ Finset.univ.erase i, q j := by simp [w_anti]
      rw [hs_f, hs_t]
      by_cases hi0 : i.val = 0 <;> simp [hi0, w_sym, w_anti] <;> ring
    have hww_add : w ⬝ᵥ w = w_sym ⬝ᵥ w_sym + w_anti ⬝ᵥ w_anti := by
      rw [hw_split, add_dotProduct, dotProduct_add, dotProduct_add, dotProduct_comm w_anti w_sym,
        hsym_anti_orth]; ring
    have hquad_add : w ⬝ᵥ ((barbellBoolGraph m).adjMatrix ℝ *ᵥ w) =
        w_sym ⬝ᵥ ((barbellBoolGraph m).adjMatrix ℝ *ᵥ w_sym) +
          w_anti ⬝ᵥ ((barbellBoolGraph m).adjMatrix ℝ *ᵥ w_anti) := by
      have hcomm : w_anti ⬝ᵥ ((barbellBoolGraph m).adjMatrix ℝ *ᵥ w_sym) =
          w_sym ⬝ᵥ ((barbellBoolGraph m).adjMatrix ℝ *ᵥ w_anti) := by
        rw [dotProduct_comm,
          ((barbellBoolGraph m).isSymm_adjMatrix (α := ℝ)).dotProduct_mulVec_comm,
          dotProduct_comm]
      rw [hw_split, Matrix.mulVec_add, add_dotProduct, dotProduct_add, dotProduct_add, hcomm,
        hsym_A_anti]; ring
    have horth_p : c_pos * p i₀ + ∑ j ∈ Finset.univ.erase i₀, p j = 0 := by
      have hup : u_pos ⬝ᵥ w = 2 * (c_pos * p i₀ + ∑ j ∈ Finset.univ.erase i₀, p j) := by
        simp only [dotProduct, Fintype.sum_prod_type, Fintype.sum_bool]
        have h1 : ∀ b : Bool, (∑ i : Fin m, u_pos (b, i) * w (b, i)) =
            c_pos * w (b, i₀) + ∑ j ∈ Finset.univ.erase i₀, w (b, j) := fun b ↦ by
          rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀)]
          have hrest : ∀ j ∈ Finset.univ.erase i₀, u_pos (b, j) * w (b, j) = w (b, j) :=
            fun j hj ↦ by
              simp [u_pos, show j.val ≠ 0 from fun h0 ↦ (Finset.mem_erase.mp hj).1 (Fin.ext h0)]
          rw [show u_pos (b, i₀) = c_pos by simp [u_pos, i₀], Finset.sum_congr rfl hrest]
        rw [h1 true, h1 false]
        have hS_sum : (∑ j ∈ Finset.univ.erase i₀, w (true, j)) +
            (∑ j ∈ Finset.univ.erase i₀, w (false, j)) =
              2 * ∑ j ∈ Finset.univ.erase i₀, p j := by
          rw [← Finset.sum_add_distrib, Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ ↦ by dsimp [p]; ring
        linarith [show c_pos * w (true, i₀) + c_pos * w (false, i₀) = 2 * (c_pos * p i₀) by
          dsimp [p]; ring]
      linarith
    have hsym_le : w_sym ⬝ᵥ ((barbellBoolGraph m).adjMatrix ℝ *ᵥ w_sym) ≤
        ν * (w_sym ⬝ᵥ w_sym) :=
      (barbellBoolGraph_sym_quad_nonpos hm p horth_p).trans
        (mul_nonneg hν_pos.le (Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _))
    rw [hquad_add, hww_add, mul_add]
    exact add_le_add hsym_le (barbellBoolGraph_anti_quad_le hm q)
  · obtain ⟨hu_neg_ne, heig_neg0⟩ := barbellBoolGraph_antisym_eigenvector hm
    set u_neg : Bool × Fin m → ℝ :=
      fun x ↦ (if x.1 then 1 else -1) * (if x.2.val = 0 then ν - ((m : ℝ) - 2) else 1)
    have horth_neg : perronVec (barbellBoolGraph m) ⬝ᵥ u_neg = 0 := by
      rw [horth_iff]
      simp only [dotProduct, Fintype.sum_prod_type, Fintype.sum_bool, ← Finset.sum_add_distrib]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      by_cases hi0 : i.val = 0 <;> simp [u_pos, u_neg, hi0]; ring
    refine le_secondAdjEigenvalue_of_orth hconn hu_neg_ne horth_neg ?_
    rw [adjMatrixReal_eq, heig_neg0, dotProduct_smul, smul_eq_mul]

/-- For $m \ge 1$, the barbell graph `SimpleGraph.barbellGraph m 0 m` ($K_m\text{--}K_m$) is
connected. -/
theorem connected_barbellGraph {m : ℕ} (hm : 1 ≤ m) :
    (SimpleGraph.barbellGraph m 0 m).Connected :=
  SimpleGraph.connected_barbellGraph hm hm

/-- For $m \ge 1$, the maximum degree of `SimpleGraph.barbellGraph m 0 m` is $m$. -/
@[grind =]
theorem maxDegreeNat_barbellGraph {m : ℕ} (hm : 1 ≤ m) :
    maxDegreeNat (SimpleGraph.barbellGraph m 0 m) = m := by
  rw [← maxDegreeNat_eq_of_iso (barbellBoolIso m)]
  exact maxDegreeNat_barbellBoolGraph hm

/-- For $m \ge 2$, the adjacency spectral radius of `SimpleGraph.barbellGraph m 0 m` is
$\frac{(m - 1) + \sqrt{(m - 1)^2 + 4}}{2}$. -/
theorem adjSpectralRadius_barbellGraph {m : ℕ} (hm : 2 ≤ m) :
    (SimpleGraph.barbellGraph m 0 m).adjSpectralRadius =
      ((m : ℝ) - 1 + Real.sqrt (((m : ℝ) - 1) ^ 2 + 4)) / 2 := by
  rw [← (barbellBoolIso m).adjSpectralRadius_eq]
  exact adjSpectralRadius_barbellBoolGraph hm

/-- For $m \ge 2$, the second largest adjacency eigenvalue of `SimpleGraph.barbellGraph m 0 m` is
$\frac{(m - 3) + \sqrt{(m + 1)^2 - 4}}{2}$. -/
theorem secondAdjEigenvalue_barbellGraph {m : ℕ} (hm : 2 ≤ m) :
    secondAdjEigenvalue (SimpleGraph.barbellGraph m 0 m) =
      ((m : ℝ) - 3 + Real.sqrt (((m : ℝ) + 1) ^ 2 - 4)) / 2 := by
  rw [← secondAdjEigenvalue_eq_of_iso (barbellBoolIso m)]
  exact secondAdjEigenvalue_barbellBoolGraph hm

end BarbellGraph

/-- Sharp $\Theta(1 / m)$ bounds on the adjacency spectral gap of `SimpleGraph.barbellGraph m 0 m`
for $m \ge 2$:
$1 / m \le \delta_{\mathrm{gap}}(\mathrm{barbellGraph}\,m\,0\,m) \le 3 / m$. -/
theorem adjSpectralGap_barbellGraph_bounds {m : ℕ} (hm : 2 ≤ m) :
    1 / (m : ℝ) ≤ adjSpectralGap (SimpleGraph.barbellGraph m 0 m) ∧
      adjSpectralGap (SimpleGraph.barbellGraph m 0 m) ≤ 3 / (m : ℝ) := by
  have hmr : (2 : ℝ) ≤ (m : ℝ) := Nat.ofNat_le_cast.mpr hm
  have hm_pos : 0 < (m : ℝ) := by linarith
  have hm1_pos : 0 < (m : ℝ) + 1 := by linarith
  set inv_m : ℝ := 1 / (m : ℝ)
  set inv_m1 : ℝ := 1 / ((m : ℝ) + 1)
  have hinv_m_nn : 0 ≤ inv_m := by positivity
  have hinv_m1_nn : 0 ≤ inv_m1 := by positivity
  set A : ℝ := Real.sqrt (((m : ℝ) - 1) ^ 2 + 4)
  set B : ℝ := Real.sqrt (((m : ℝ) + 1) ^ 2 - 4)
  have hgap : adjSpectralGap (SimpleGraph.barbellGraph m 0 m) = 1 + (A - B) / 2 := by
    rw [adjSpectralGap_def, adjSpectralRadius_barbellGraph hm,
      secondAdjEigenvalue_barbellGraph hm]
    dsimp [A, B]; ring
  have hA_lo : ((m : ℝ) - 1) + 2 * inv_m ≤ A := by
    refine Real.le_sqrt_of_sq_le ?_
    have hdiff : (((m : ℝ) - 1) ^ 2 + 4) - (((m : ℝ) - 1) + 2 * inv_m) ^ 2 =
        4 * ((m : ℝ) - 1) / (m : ℝ) ^ 2 := by dsimp [inv_m]; field_simp [hm_pos.ne']; ring
    linarith [div_nonneg (by linarith : 0 ≤ 4 * ((m : ℝ) - 1)) (sq_nonneg (m : ℝ))]
  have hB_hi : B ≤ ((m : ℝ) + 1) - 2 * inv_m1 := by
    rw [Real.sqrt_le_iff]; refine ⟨?_, ?_⟩
    · have hle : 2 * inv_m1 ≤ 1 := by dsimp [inv_m1]; rw [mul_one_div, div_le_one hm1_pos]; linarith
      linarith
    · have hdiff : (((m : ℝ) + 1) - 2 * inv_m1) ^ 2 - (((m : ℝ) + 1) ^ 2 - 4) =
          4 / ((m : ℝ) + 1) ^ 2 := by dsimp [inv_m1]; field_simp [hm1_pos.ne']; ring
      linarith [div_nonneg (by norm_num : (0 : ℝ) ≤ 4) (sq_nonneg ((m : ℝ) + 1))]
  have hA_hi : A ≤ ((m : ℝ) - 1) + 3 * inv_m := by
    rw [Real.sqrt_le_iff]; refine ⟨by linarith, ?_⟩
    have hdiff : (((m : ℝ) - 1) + 3 * inv_m) ^ 2 - (((m : ℝ) - 1) ^ 2 + 4) =
        (((m : ℝ) - 3) ^ 2 + (m : ℝ) ^ 2) / (m : ℝ) ^ 2 := by
      dsimp [inv_m]; field_simp [hm_pos.ne']; ring
    linarith [div_nonneg (add_nonneg (sq_nonneg ((m : ℝ) - 3)) (sq_nonneg (m : ℝ)))
      (sq_nonneg (m : ℝ))]
  have hB_lo : ((m : ℝ) + 1) - 3 * inv_m ≤ B := by
    refine Real.le_sqrt_of_sq_le ?_
    have hdiff : (((m : ℝ) + 1) ^ 2 - 4) - (((m : ℝ) + 1) - 3 * inv_m) ^ 2 =
        (2 * ((m : ℝ) - 2) ^ 2 + 14 * ((m : ℝ) - 2) + 11) / (m : ℝ) ^ 2 := by
      dsimp [inv_m]; field_simp [hm_pos.ne']; ring
    linarith [div_nonneg (by nlinarith [sq_nonneg ((m : ℝ) - 2)] :
      0 ≤ 2 * ((m : ℝ) - 2) ^ 2 + 14 * ((m : ℝ) - 2) + 11) (sq_nonneg (m : ℝ))]
  have h3inv : 3 / (m : ℝ) = 3 * inv_m := by dsimp [inv_m]; ring
  rw [hgap, h3inv]
  exact ⟨by linarith, by linarith⟩

/-- Sharp $\Theta(1 / m^2)$ bounds on the resolvent threshold $\delta_{\mathrm{gap}} / (4\Delta)$ of
`SimpleGraph.barbellGraph m 0 m` for $m \ge 2$:
$1 / (4 m^2) \le \delta_{\mathrm{gap}} / (4 \Delta) \le 3 / (4 m^2)$. -/
theorem resolventThreshold_barbellGraph_bounds {m : ℕ} (hm : 2 ≤ m) :
    1 / (4 * (m : ℝ) ^ 2) ≤
        adjSpectralGap (SimpleGraph.barbellGraph m 0 m) /
          (4 * (maxDegreeNat (SimpleGraph.barbellGraph m 0 m) : ℝ)) ∧
      adjSpectralGap (SimpleGraph.barbellGraph m 0 m) /
          (4 * (maxDegreeNat (SimpleGraph.barbellGraph m 0 m) : ℝ)) ≤
        3 / (4 * (m : ℝ) ^ 2) := by
  have hm1 : 1 ≤ m := by omega
  obtain ⟨hlo, hhi⟩ := adjSpectralGap_barbellGraph_bounds hm
  rw [maxDegreeNat_barbellGraph hm1]
  have hm_pos : 0 < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have h4m_pos : 0 < 4 * (m : ℝ) := by positivity
  refine ⟨?_, ?_⟩
  · calc 1 / (4 * (m : ℝ) ^ 2) = (1 / (m : ℝ)) / (4 * (m : ℝ)) := by field_simp [hm_pos.ne']
      _ ≤ adjSpectralGap (SimpleGraph.barbellGraph m 0 m) / (4 * (m : ℝ)) :=
          div_le_div_of_nonneg_right hlo h4m_pos.le
  · calc adjSpectralGap (SimpleGraph.barbellGraph m 0 m) / (4 * (m : ℝ))
        ≤ (3 / (m : ℝ)) / (4 * (m : ℝ)) := div_le_div_of_nonneg_right hhi h4m_pos.le
      _ = 3 / (4 * (m : ℝ) ^ 2) := by field_simp [hm_pos.ne']

/-! ### 3. Rook's Graph $K_8 \square K_4$ Counterexample and Ramanujan Resolvent Thresholds -/

/-- The $32$-vertex Rook's graph $K_8 \square K_4$ on `Fin 8 × Fin 4`, defined as the Cartesian
(box) product of `⊤ : SimpleGraph (Fin 8)` and `⊤ : SimpleGraph (Fin 4)`. -/
def rooksGraphEightFour : SimpleGraph (Fin 8 × Fin 4) :=
  SimpleGraph.boxProd (⊤ : SimpleGraph (Fin 8)) (⊤ : SimpleGraph (Fin 4))

/-- Definitional expansion of `rooksGraphEightFour`. -/
theorem rooksGraphEightFour_def :
    rooksGraphEightFour =
      SimpleGraph.boxProd (⊤ : SimpleGraph (Fin 8)) (⊤ : SimpleGraph (Fin 4)) := by
  rfl

@[simp, grind =]
theorem rooksGraphEightFour_adj (x y : Fin 8 × Fin 4) :
    rooksGraphEightFour.Adj x y ↔
      (x.1 ≠ y.1 ∧ x.2 = y.2) ∨ (x.2 ≠ y.2 ∧ x.1 = y.1) := by
  simp [rooksGraphEightFour]

/-- Decidability of adjacency in `rooksGraphEightFour`. -/
instance instDecidableRelRooksGraphEightFourAdj : DecidableRel rooksGraphEightFour.Adj :=
  inferInstanceAs (DecidableRel
    (SimpleGraph.boxProd (⊤ : SimpleGraph (Fin 8)) (⊤ : SimpleGraph (Fin 4))).Adj)

/-- `rooksGraphEightFour` ($K_8 \square K_4$) is connected. -/
theorem connected_rooksGraphEightFour : rooksGraphEightFour.Connected :=
  SimpleGraph.Connected.boxProd SimpleGraph.connected_top SimpleGraph.connected_top

private lemma rooksGraphEightFour_adjMatrix_mulVec (w : Fin 8 × Fin 4 → ℝ) (i : Fin 8) (j : Fin 4) :
    (rooksGraphEightFour.adjMatrix ℝ *ᵥ w) (i, j) =
      (∑ j' : Fin 4, w (i, j')) + (∑ i' : Fin 8, w (i', j)) - 2 * w (i, j) := by
  simp only [Matrix.mulVec, dotProduct, SimpleGraph.adjMatrix_apply, boole_mul,
    Fintype.sum_prod_type]
  have hpt : ∀ (i' : Fin 8) (j' : Fin 4),
      (if rooksGraphEightFour.Adj (i, j) (i', j') then w (i', j') else 0) =
        (if i' = i then w (i', j') else 0) + (if j' = j then w (i', j') else 0) -
          (if i' = i ∧ j' = j then 2 * w (i', j') else 0) := fun i' j' ↦ by
    by_cases hi : i' = i
    · subst hi
      by_cases hj : j' = j
      · subst hj; simp; ring
      · simp [rooksGraphEightFour_adj, Ne.symm hj, hj]
    · by_cases hj : j' = j
      · subst hj; simp [rooksGraphEightFour_adj, Ne.symm hi, hi]
      · simp [rooksGraphEightFour_adj, Ne.symm hi, Ne.symm hj, hi, hj]
  simp_rw [hpt, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  have hs1 : (∑ i' : Fin 8, ∑ j' : Fin 4, if i' = i then w (i', j') else 0) =
      ∑ j' : Fin 4, w (i, j') := by
    have h1 : ∀ i' : Fin 8, (∑ j' : Fin 4, if i' = i then w (i', j') else 0) =
        if i' = i then ∑ j' : Fin 4, w (i', j') else 0 := fun i' ↦ by split_ifs <;> simp
    simp_rw [h1]; simp
  have hs2 : (∑ i' : Fin 8, ∑ j' : Fin 4, if j' = j then w (i', j') else 0) =
      ∑ i' : Fin 8, w (i', j) := by simp
  have hs3 : (∑ i' : Fin 8, ∑ j' : Fin 4, if i' = i ∧ j' = j then 2 * w (i', j') else 0) =
      2 * w (i, j) := by
    have h1 : ∀ i' : Fin 8, (∑ j' : Fin 4, if i' = i ∧ j' = j then 2 * w (i', j') else 0) =
        if i' = i then 2 * w (i', j) else 0 := fun i' ↦ by by_cases hi : i' = i <;> simp [hi]
    simp_rw [h1]; simp
  rw [hs1, hs2, hs3]

/-- `rooksGraphEightFour` ($K_8 \square K_4$) is $10$-regular (`(8 - 1) + (4 - 1) = 10`). -/
theorem isRegularOfDegree_rooksGraphEightFour : rooksGraphEightFour.IsRegularOfDegree 10 := by
  intro ⟨i, j⟩
  have h1 := rooksGraphEightFour_adjMatrix_mulVec (Function.const _ (1 : ℝ)) i j
  rw [SimpleGraph.adjMatrix_mulVec_const_apply, mul_one] at h1
  simp only [Function.const_apply, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one] at h1
  exact Nat.cast_injective (R := ℝ) (by norm_num at h1 ⊢; exact h1)

/-- The maximum degree of `rooksGraphEightFour` is $10$. -/
@[grind =]
theorem maxDegreeNat_rooksGraphEightFour : maxDegreeNat rooksGraphEightFour = 10 :=
  maxDegreeNat_of_isRegularOfDegree isRegularOfDegree_rooksGraphEightFour

/-- The adjacency spectral radius of `rooksGraphEightFour` is $10$. -/
theorem adjSpectralRadius_rooksGraphEightFour : rooksGraphEightFour.adjSpectralRadius = 10 := by
  have h := (eigenvectorDegreeGamma_of_isRegularOfDegree connected_rooksGraphEightFour
    isRegularOfDegree_rooksGraphEightFour).2.2.1
  exact_mod_cast h

private lemma rooksGraphEightFour_quad_bounds {w : Fin 8 × Fin 4 → ℝ}
    (hsum : ∑ x : Fin 8 × Fin 4, w x = 0) :
    -2 * (w ⬝ᵥ w) ≤ w ⬝ᵥ (rooksGraphEightFour.adjMatrix ℝ *ᵥ w) ∧
      w ⬝ᵥ (rooksGraphEightFour.adjMatrix ℝ *ᵥ w) ≤ 6 * (w ⬝ᵥ w) := by
  let R : Fin 8 → ℝ := fun i ↦ ∑ j : Fin 4, w (i, j)
  let C : Fin 4 → ℝ := fun j ↦ ∑ i : Fin 8, w (i, j)
  have hsumR : ∑ i : Fin 8, R i = 0 := by simpa only [Fintype.sum_prod_type, R] using hsum
  have hww : w ⬝ᵥ w = ∑ i : Fin 8, ∑ j : Fin 4, (w (i, j)) ^ 2 := by
    simp only [dotProduct, Fintype.sum_prod_type, sq]
  have hcol : (∑ i : Fin 8, ∑ j : Fin 4, w (i, j) * C j) = ∑ j : Fin 4, (C j) ^ 2 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← Finset.sum_mul]; dsimp [C]; ring
  have hquad : w ⬝ᵥ (rooksGraphEightFour.adjMatrix ℝ *ᵥ w) =
      (∑ i : Fin 8, (R i) ^ 2) + (∑ j : Fin 4, (C j) ^ 2) - 2 * (w ⬝ᵥ w) := by
    conv_lhs => simp only [dotProduct, Fintype.sum_prod_type]
    have hrow : ∀ i : Fin 8,
        (∑ j : Fin 4, w (i, j) * (rooksGraphEightFour.adjMatrix ℝ *ᵥ w) (i, j)) =
          (R i) ^ 2 + (∑ j : Fin 4, w (i, j) * C j) - 2 * ∑ j : Fin 4, (w (i, j)) ^ 2 := fun i ↦ by
      have hterm : ∀ j : Fin 4,
          w (i, j) * (rooksGraphEightFour.adjMatrix ℝ *ᵥ w) (i, j) =
            w (i, j) * R i + w (i, j) * C j - 2 * (w (i, j)) ^ 2 := fun j ↦ by
        rw [rooksGraphEightFour_adjMatrix_mulVec]; dsimp [R, C]; ring
      simp_rw [hterm]
      rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
      dsimp [R]; ring
    simp_rw [hrow]
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← hww, hcol]
  have hR_nn : 0 ≤ ∑ i : Fin 8, (R i) ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hC_nn : 0 ≤ ∑ j : Fin 4, (C j) ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  refine ⟨by rw [hquad]; linarith, ?_⟩
  have hsq_nn : 0 ≤ ∑ i : Fin 8, ∑ j : Fin 4, (8 * w (i, j) - 2 * R i - C j) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hexp : (∑ i : Fin 8, ∑ j : Fin 4, (8 * w (i, j) - 2 * R i - C j) ^ 2) =
      64 * (w ⬝ᵥ w) - 16 * (∑ i : Fin 8, (R i) ^ 2) - 8 * (∑ j : Fin 4, (C j) ^ 2) := by
    have hinner : ∀ i : Fin 8,
        (∑ j : Fin 4, (8 * w (i, j) - 2 * R i - C j) ^ 2) =
          64 * (∑ j : Fin 4, (w (i, j)) ^ 2) - 16 * (R i) ^ 2 +
            (∑ j : Fin 4, (C j) ^ 2) - 16 * (∑ j : Fin 4, w (i, j) * C j) +
            4 * R i * (∑ j : Fin 4, C j) := fun i ↦ by
      have hpt : ∀ j : Fin 4, (8 * w (i, j) - 2 * R i - C j) ^ 2 =
          64 * (w (i, j)) ^ 2 + 4 * (R i) ^ 2 + (C j) ^ 2 - 32 * (w (i, j) * R i) -
            16 * (w (i, j) * C j) + 4 * R i * C j := fun _ ↦ by ring
      simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_add_distrib]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        ← Finset.mul_sum, ← Finset.sum_mul]
      change (64 : ℝ) * (∑ j : Fin 4, (w (i, j)) ^ 2) + ↑4 * (4 * (R i) ^ 2) +
          (∑ j : Fin 4, (C j) ^ 2) - 32 * (R i * R i) -
          16 * (∑ j : Fin 4, w (i, j) * C j) + 4 * R i * (∑ j : Fin 4, C j) = _
      norm_num; ring
    simp_rw [hinner]
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_add_distrib,
      Finset.sum_sub_distrib]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      ← Finset.mul_sum, ← Finset.sum_mul, ← hww, hcol, hsumR]
    norm_num; ring
  rw [hquad]; linarith

/-- `rooksGraphEightFour` ($K_8 \square K_4$) is a $(10, 6)$-spectral expander (all nontrivial
adjacency eigenvalues lie in $[-2, 6] \subseteq [-6, 6]$). -/
theorem isSpectralExpander_rooksGraphEightFour :
    rooksGraphEightFour.IsSpectralExpander 10 6 := by
  rw [SimpleGraph.isSpectralExpander_iff]
  refine ⟨by norm_num, isRegularOfDegree_rooksGraphEightFour, connected_rooksGraphEightFour,
    fun k hk ↦ ?_⟩
  obtain ⟨w, hw_unit, hpv_orth, hw_eig⟩ :=
    exists_unit_orth_eigenvector_adjEigenvalues connected_rooksGraphEightFour hk
  have hpv_const := (eigenvectorDegreeGamma_of_isRegularOfDegree connected_rooksGraphEightFour
    isRegularOfDegree_rooksGraphEightFour).1
  have hsum_w : ∑ x : Fin 8 × Fin 4, w x = 0 := by
    have hc_ne : (1 : ℝ) / Real.sqrt (Fintype.card (Fin 8 × Fin 4) : ℝ) ≠ 0 :=
      div_ne_zero one_ne_zero (Real.sqrt_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)).ne'
    have hdot : perronVec rooksGraphEightFour ⬝ᵥ w =
        (1 / Real.sqrt (Fintype.card (Fin 8 × Fin 4) : ℝ)) * ∑ x : Fin 8 × Fin 4, w x := by
      simp only [dotProduct, hpv_const, Finset.mul_sum]
    rw [hpv_orth] at hdot
    exact (mul_eq_zero.mp hdot.symm).resolve_left hc_ne
  rw [adjMatrixReal_eq] at hw_eig
  have hqw : w ⬝ᵥ (rooksGraphEightFour.adjMatrix ℝ *ᵥ w) =
      rooksGraphEightFour.adjEigenvalues k := by
    rw [hw_eig, dotProduct_smul, smul_eq_mul, hw_unit, mul_one]
  obtain ⟨hlo, hhi⟩ := rooksGraphEightFour_quad_bounds hsum_w
  rw [hqw, hw_unit] at hlo hhi
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- The second largest adjacency eigenvalue of `rooksGraphEightFour` ($K_8 \square K_4$) is $6$. -/
theorem secondAdjEigenvalue_rooksGraphEightFour : secondAdjEigenvalue rooksGraphEightFour = 6 := by
  refine le_antisymm ?_ ?_
  · rw [secondAdjEigenvalue_eq_one]
    exact (le_abs_self _).trans
      (isSpectralExpander_rooksGraphEightFour.abs_adjEigenvalues_le (by simp))
  · let w : Fin 8 × Fin 4 → ℝ := fun x ↦ if x.2 = 0 then 1 else if x.2 = 1 then -1 else 0
    have hw_ne : w ≠ 0 := fun h0 ↦ by have h1 := congrFun h0 (0, 0); simp [w] at h1
    have hpv_const := (eigenvectorDegreeGamma_of_isRegularOfDegree connected_rooksGraphEightFour
      isRegularOfDegree_rooksGraphEightFour).1
    have horth : perronVec rooksGraphEightFour ⬝ᵥ w = 0 := by
      simp only [dotProduct, hpv_const, ← Finset.mul_sum, Fintype.sum_prod_type]
      have hrow : ∀ i : Fin 8, ∑ j : Fin 4, w (i, j) = 0 := fun i ↦ by simp [w, Fin.sum_univ_four]
      simp [hrow]
    have heig : adjMatrixReal rooksGraphEightFour *ᵥ w = (6 : ℝ) • w := by
      rw [adjMatrixReal_eq]; ext ⟨i, j⟩
      rw [rooksGraphEightFour_adjMatrix_mulVec, Pi.smul_apply, smul_eq_mul]
      have hrow : ∑ j' : Fin 4, w (i, j') = 0 := by simp [w, Fin.sum_univ_four]
      have hcol : ∑ i' : Fin 8, w (i', j) = 8 * w (i, j) := by
        have hc : ∀ i' : Fin 8, w (i', j) = w (i, j) := fun _ ↦ rfl
        simp_rw [hc]; simp
      rw [hrow, hcol]; ring
    refine le_secondAdjEigenvalue_of_orth connected_rooksGraphEightFour hw_ne horth ?_
    rw [heig, dotProduct_smul, smul_eq_mul]

/-- The adjacency spectral gap of `rooksGraphEightFour` ($K_8 \square K_4$) is $4$. -/
theorem adjSpectralGap_rooksGraphEightFour : adjSpectralGap rooksGraphEightFour = 4 := by
  rw [adjSpectralGap_def, adjSpectralRadius_rooksGraphEightFour,
    secondAdjEigenvalue_rooksGraphEightFour]
  norm_num

/-- **Rook's graph $K_8 \square K_4$ Ramanujan counterexample at $d = 10$**:
`rooksGraphEightFour` is a connected $10$-regular Ramanujan graph
($\lambda_2 = 6 = 2\sqrt{10 - 1}$ and $|\lambda_i| \le 2\sqrt{10 - 1}$ for all $i \ge 1$), yet its
spectral gap is $\delta_{\mathrm{gap}} = 4 < 10 / 2$ and its resolvent threshold is
$\delta_{\mathrm{gap}} / (4 \Delta) = 1 / 10 < 1 / 8$. -/
theorem rooksGraphEightFour_ramanujan_counterexample :
    rooksGraphEightFour.Connected ∧
      (rooksGraphEightFour.IsRegularOfDegree 10 ∧ maxDegreeNat rooksGraphEightFour = 10) ∧
      (rooksGraphEightFour.IsSpectralExpander 10 (2 * Real.sqrt ((10 : ℝ) - 1)) ∧
        secondAdjEigenvalue rooksGraphEightFour = 6 ∧
        secondAdjEigenvalue rooksGraphEightFour ≤ 2 * Real.sqrt ((10 : ℝ) - 1)) ∧
      (adjSpectralGap rooksGraphEightFour = 4 ∧
        adjSpectralGap rooksGraphEightFour < (10 : ℝ) / 2) ∧
      (adjSpectralGap rooksGraphEightFour / (4 * (maxDegreeNat rooksGraphEightFour : ℝ)) = 1 / 10 ∧
        adjSpectralGap rooksGraphEightFour / (4 * (maxDegreeNat rooksGraphEightFour : ℝ)) <
          1 / 8) := by
  have hsqrt9 : 2 * Real.sqrt ((10 : ℝ) - 1) = 6 := by
    rw [show ((10 : ℝ) - 1) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]; norm_num
  refine ⟨connected_rooksGraphEightFour,
    ⟨isRegularOfDegree_rooksGraphEightFour, maxDegreeNat_rooksGraphEightFour⟩,
    ⟨hsqrt9 ▸ isSpectralExpander_rooksGraphEightFour, secondAdjEigenvalue_rooksGraphEightFour,
      by rw [secondAdjEigenvalue_rooksGraphEightFour, hsqrt9]⟩,
    ⟨adjSpectralGap_rooksGraphEightFour, by rw [adjSpectralGap_rooksGraphEightFour]; norm_num⟩,
    ⟨?_, ?_⟩⟩ <;>
  · rw [adjSpectralGap_rooksGraphEightFour, maxDegreeNat_rooksGraphEightFour]; norm_num

/-- Every nontrivial $(d, \mu)$-spectral expander has adjacency spectral gap at least $d - \mu$. -/
theorem adjSpectralGap_ge_of_isSpectralExpander {V : Type*} [Fintype V] [Nontrivial V]
    {G : SimpleGraph V} {d : ℕ} {μ : ℝ} (hG : G.IsSpectralExpander d μ) :
    (d : ℝ) - μ ≤ adjSpectralGap G := by
  classical
  have hrad := (eigenvectorDegreeGamma_of_isRegularOfDegree hG.connected hG.isRegularOfDegree).2.2.1
  have hsec : secondAdjEigenvalue G ≤ μ := by
    rw [secondAdjEigenvalue_eq_one]
    exact (le_abs_self _).trans (hG.abs_adjEigenvalues_le (by simp))
  rw [adjSpectralGap_def, hrad]; linarith

/-- **Sharp repaired Ramanujan resolvent bound for $d \ge 10$**: every nontrivial $d$-regular
Ramanujan graph (`G.IsSpectralExpander d (2 * Real.sqrt (d - 1))`) with $d \ge 10$ satisfies
$\delta_{\mathrm{gap}}(G) \ge \frac{2}{5} d$ and
$\delta_{\mathrm{gap}}(G) / (4 \Delta(G)) \ge 1 / 10$ (attained with equality by
`rooksGraphEightFour` at $d = 10$). -/
theorem adjSpectralGap_ramanujan_of_ten_le {V : Type*} [Fintype V] [Nontrivial V]
    {G : SimpleGraph V} {d : ℕ} (hd : 10 ≤ d)
    (hG : G.IsSpectralExpander d (2 * Real.sqrt ((d : ℝ) - 1))) :
    (2 / 5 : ℝ) * (d : ℝ) ≤ adjSpectralGap G ∧
      (1 / 10 : ℝ) ≤ adjSpectralGap G / (4 * (maxDegreeNat G : ℝ)) := by
  classical
  have : Nonempty V := hG.nonempty
  have hdr : (10 : ℝ) ≤ (d : ℝ) := Nat.ofNat_le_cast.mpr hd
  have hsqrt_le : 2 * Real.sqrt ((d : ℝ) - 1) ≤ (3 / 5 : ℝ) * (d : ℝ) := by
    have hsq : (2 * Real.sqrt ((d : ℝ) - 1)) ^ 2 ≤ ((3 / 5 : ℝ) * (d : ℝ)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by linarith)]
      have hident : ((3 / 5 : ℝ) * (d : ℝ)) ^ 2 - 4 * ((d : ℝ) - 1) =
          ((d : ℝ) - 10) * (9 * (d : ℝ) - 10) / 25 := by ring
      linarith [div_nonneg (mul_nonneg (by linarith : 0 ≤ (d : ℝ) - 10)
        (by linarith : 0 ≤ 9 * (d : ℝ) - 10)) (by norm_num : (0 : ℝ) ≤ 25)]
    exact (sq_le_sq₀ (by positivity) (by positivity)).mp hsq
  have hgap_ge := adjSpectralGap_ge_of_isSpectralExpander hG
  have hgap : (2 / 5 : ℝ) * (d : ℝ) ≤ adjSpectralGap G := by linarith
  refine ⟨hgap, ?_⟩
  rw [maxDegreeNat_of_isRegularOfDegree hG.isRegularOfDegree]
  have h4d_pos : 0 < 4 * (d : ℝ) := by positivity
  calc (1 / 10 : ℝ)
      = ((2 / 5 : ℝ) * (d : ℝ)) / (4 * (d : ℝ)) := by
        field_simp [show (d : ℝ) ≠ 0 by linarith]; norm_num
    _ ≤ adjSpectralGap G / (4 * (d : ℝ)) := div_le_div_of_nonneg_right hgap h4d_pos.le

/-- **Sharp repaired degree threshold $d \ge 15$ for $\delta_{\mathrm{gap}} \ge d / 2$**: every
nontrivial $d$-regular Ramanujan graph (`G.IsSpectralExpander d (2 * Real.sqrt (d - 1))`) with
$d \ge 15$ satisfies $\delta_{\mathrm{gap}}(G) \ge d / 2$ and
$\delta_{\mathrm{gap}}(G) / (4 \Delta(G)) \ge 1 / 8$. -/
theorem adjSpectralGap_ramanujan_of_fifteen_le {V : Type*} [Fintype V] [Nontrivial V]
    {G : SimpleGraph V} {d : ℕ} (hd : 15 ≤ d)
    (hG : G.IsSpectralExpander d (2 * Real.sqrt ((d : ℝ) - 1))) :
    (d : ℝ) / 2 ≤ adjSpectralGap G ∧
      (1 / 8 : ℝ) ≤ adjSpectralGap G / (4 * (maxDegreeNat G : ℝ)) := by
  classical
  have : Nonempty V := hG.nonempty
  have hdr : (15 : ℝ) ≤ (d : ℝ) := Nat.ofNat_le_cast.mpr hd
  have hsqrt_le : 2 * Real.sqrt ((d : ℝ) - 1) ≤ (d : ℝ) / 2 := by
    have hsq : (2 * Real.sqrt ((d : ℝ) - 1)) ^ 2 ≤ ((d : ℝ) / 2) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by linarith)]
      have hident : ((d : ℝ) / 2) ^ 2 - 4 * ((d : ℝ) - 1) =
          (((d : ℝ) - 15) * ((d : ℝ) - 1) + 1) / 4 := by ring
      linarith [div_nonneg (by nlinarith : 0 ≤ ((d : ℝ) - 15) * ((d : ℝ) - 1) + 1)
        (by norm_num : (0 : ℝ) ≤ 4)]
    exact (sq_le_sq₀ (by positivity) (by positivity)).mp hsq
  have hgap_ge := adjSpectralGap_ge_of_isSpectralExpander hG
  have hgap : (d : ℝ) / 2 ≤ adjSpectralGap G := by linarith
  refine ⟨hgap, ?_⟩
  rw [maxDegreeNat_of_isRegularOfDegree hG.isRegularOfDegree]
  have h4d_pos : 0 < 4 * (d : ℝ) := by positivity
  calc (1 / 8 : ℝ)
      = ((d : ℝ) / 2) / (4 * (d : ℝ)) := by
        field_simp [show (d : ℝ) ≠ 0 by linarith]; norm_num
    _ ≤ adjSpectralGap G / (4 * (d : ℝ)) := div_le_div_of_nonneg_right hgap h4d_pos.le

end Papers.arxiv_2606_07459
