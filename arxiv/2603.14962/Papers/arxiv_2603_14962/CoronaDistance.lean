module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ferdi, Edy Tri Baskoro, Aditya Purwa
   Santika, "Further Results on the Quadratic Embedding Constants of Corona Graphs",
   arXiv:2603.14962, https://arxiv.org/abs/2603.14962. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.DistanceSpectrum.QuadraticEmbedding
public import PaperLib.Combinatorics.FailedZeroForcing.Products
public import TauCeti.Analysis.Matrix.Eigenvalues.Basic
public import TauCeti.LinearAlgebra.Matrix.PerronFrobenius.Irreducible

import TauCeti.Analysis.InnerProductSpace.CourantFischer

/-!
# Distance Eigenvalue Bounds, Corona Graph Distances, and Reduced QEC Lagrange Equations

This module develops the spectral and metric foundations for the quadratic embedding constant of
Frucht--Harary corona graphs `G.corona H` (`G ⊙ H`) under standard Lean axioms.

In the first part, we define the decreasingly sorted eigenvalues `distEigenvalues` of the all-pairs
distance matrix `G.distanceMatrix ℝ`, together with the largest and second-largest distance
eigenvalues `firstDistEigenvalue` (`δ₁(D_G)`) and `secondDistEigenvalue` (`δ₂(D_G)`). Using
Courant--Fischer subspace intersection and Perron--Frobenius irreducibility of `G.distanceMatrix ℝ`
for nontrivial connected graphs, we prove the fundamental variational bounds
`secondDistEigenvalue G ≤ G.qec < firstDistEigenvalue G`, establish the sharp zero-sum eigenvector
characterization `G.qec = secondDistEigenvalue G ↔ ∃ f ∈ qecSphere V, D_G f = G.qec • f` (together
with `exists_qecSphere_eigenvector_of_qec_eq_secondDistEigenvalue`), and prove the
eigenvalue-attainment criterion `qec_eq_secondDistEigenvalue_of_exists_mulVec_eq_qec_smul`.

In the second part, we establish exact shortest-path distance formulas on `G.corona H` in terms of
the base distance `G.dist` and the cone distance `coronaJoinDist H` (`K₁ + H`), decompose the real
distance matrix `(G.corona H).distanceMatrix ℝ` as the structured three-term block sum
`coronaBlockDistMatrix G H`, and prove the equivalence between the ambient QEC Lagrange stationary
system `(G.corona H).IsQECLagrangeSolution` (as well as its `μ = 0` distance-eigenvector
specialization on `SimpleGraph.qecSphere`) and the reduced coordinate system
`IsCoronaReducedLagrange G H` on `(ξ₀, ξ)`.

## Main declarations

- **Sorted distance eigenvalues & variational bounds**:
  `distEigenvalues`, `distEigenvalues_def`, `distEigenvalues_antitone`, `distEigenvalues_iso`,
  `exists_unit_eigenvector_distEigenvalues`, `exists_index_distEigenvalues_of_mulVec_eq_smul`,
  `firstDistEigenvalue`, `firstDistEigenvalue_def`, `firstDistEigenvalue_iso`,
  `secondDistEigenvalue`, `secondDistEigenvalue_def`, `secondDistEigenvalue_iso`,
  `secondDistEigenvalue_le_qec`, `isIrreducible_distanceMatrix`,
  `secondDistEigenvalue_lt_firstDistEigenvalue`, `qec_lt_firstDistEigenvalue`,
  `secondDistEigenvalue_le_qec_and_lt_firstDistEigenvalue`,
  `qec_eq_secondDistEigenvalue_of_exists_mulVec_eq_smul`,
  `qec_eq_secondDistEigenvalue_of_exists_mulVec_eq_qec_smul`,
  `exists_qecSphere_eigenvector_of_qec_eq_secondDistEigenvalue`,
  `qec_eq_secondDistEigenvalue_iff_exists_qecSphere_eigenvector`.
- **Corona graph shortest-path distances & block distance matrix**:
  `coronaJoinDist`, `coronaJoinDist_def`, `coronaJoinDist_some_some`,
  `coronaBaseVertex`, `coronaJoinCoord`,
  `dist_corona_inl_inl`, `dist_corona_inl_inr`, `dist_corona_inr_inl`,
  `dist_corona_inr_inr_of_ne`, `dist_corona_inr_inr_same`, `dist_corona_inr_inr_same_ite`,
  `dist_corona_eq`, `coronaDistTerm1`, `coronaDistTerm2`, `coronaDistTerm3`,
  `coronaBlockDistMatrix`, `distanceMatrix_corona_eq_coronaBlockDistMatrix`.
- **Coordinate decomposition & reduced QEC Lagrange system**:
  `coronaVec`, `coronaBase`, `coronaFiber`, `coronaEquiv`,
  `sum_coronaVec`, `sum_sq_coronaVec`, `mem_qecSphere_coronaVec_iff`,
  `distanceMatrix_corona_mulVec_inl`, `distanceMatrix_corona_mulVec_inr`,
  `corona_lagrange_main_eq_iff`, `IsCoronaReducedLagrange`, `isCoronaReducedLagrange_def`,
  `isCoronaReducedLagrange_eq12_iff_adjMatrix`,
  `isQECLagrangeSolution_coronaVec_iff`, `mem_qecLagrangeSpectrum_corona_iff`,
  `corona_distanceMatrix_eigenvector_qecSphere_iff`.

## Source correspondence

Corresponds to `FBS-Mathematical_Sciences.tex`:
- Section 1 (lines 169--188, equation (174)): `distEigenvalues`, `firstDistEigenvalue`,
  `secondDistEigenvalue`, `secondDistEigenvalue_le_qec`,
  `secondDistEigenvalue_lt_firstDistEigenvalue`, `qec_lt_firstDistEigenvalue`,
  `secondDistEigenvalue_le_qec_and_lt_firstDistEigenvalue`,
  `qec_eq_secondDistEigenvalue_of_exists_mulVec_eq_qec_smul`,
  `exists_qecSphere_eigenvector_of_qec_eq_secondDistEigenvalue`,
  `qec_eq_secondDistEigenvalue_iff_exists_qecSphere_eigenvector`.
- Section 2 (lines 211--249, `\label{eq:vertex-corona}`, `\label{eq:distance-corona}`):
  `coronaJoinDist`, `dist_corona_inl_inl`, `dist_corona_inl_inr`, `dist_corona_inr_inl`,
  `dist_corona_inr_inr_of_ne`, `dist_corona_inr_inr_same`, `dist_corona_eq`,
  `coronaBlockDistMatrix`, `distanceMatrix_corona_eq_coronaBlockDistMatrix`.
- Section 2 (lines 270--349, `\label{02eqn:expansion of f in C(V)}`,
  `\label{03eqn:main equation (01)}`--`\label{02eqn:basic equation (14)}`) and Section 5
  (lines 1396--1427, `\label{05eqn:basic equation (11)}`--`\label{05eqn:basic equation (14)}`):
  `coronaVec`, `coronaBase`, `coronaFiber`, `IsCoronaReducedLagrange`,
  `isQECLagrangeSolution_coronaVec_iff`, `mem_qecLagrangeSpectrum_corona_iff`,
  `corona_distanceMatrix_eigenvector_qecSphere_iff`.
-/

@[expose] public section

open scoped Matrix RealInnerProductSpace

namespace Papers.arxiv_2603_14962

/-! ### 1. Sorted Distance Eigenvalues, Min-Max Bounds, and Attainment Criteria -/

section DistanceEigenvalues

/-- The decreasingly sorted real eigenvalues `δ₁(D_G) ≥ δ₂(D_G) ≥ ⋯ ≥ δ_n(D_G)` of the all-pairs
distance matrix `G.distanceMatrix ℝ` of a finite simple graph `G`, indexed by
`Fin (Fintype.card V)`. -/
noncomputable def distEigenvalues {V : Type*} (G : SimpleGraph V) [Fintype V] :
    Fin (Fintype.card V) → ℝ := by
  classical
  exact (G.isHermitian_distanceMatrix ℝ).eigenvalues₀

/-- Definitional unfolding of `distEigenvalues` when `[DecidableEq V]` is in scope. -/
theorem distEigenvalues_def {V : Type*} (G : SimpleGraph V) [Fintype V] [DecidableEq V] :
    distEigenvalues G = (G.isHermitian_distanceMatrix ℝ).eigenvalues₀ := by
  unfold distEigenvalues
  have hd : ∀ d₁ d₂ : DecidableEq V,
      @Matrix.IsHermitian.eigenvalues₀ _ _ _ _ (G.distanceMatrix ℝ) d₁
        (G.isHermitian_distanceMatrix ℝ) =
      @Matrix.IsHermitian.eigenvalues₀ _ _ _ _ (G.distanceMatrix ℝ) d₂
        (G.isHermitian_distanceMatrix ℝ) := fun d₁ d₂ ↦ by
    cases Subsingleton.elim d₁ d₂; rfl
  exact hd _ _

/-- The sorted distance eigenvalue tuple `distEigenvalues G` is antitone (nonincreasing). -/
theorem distEigenvalues_antitone {V : Type*} (G : SimpleGraph V) [Fintype V] :
    Antitone (distEigenvalues G) := by
  classical
  rw [distEigenvalues_def]
  exact (G.isHermitian_distanceMatrix ℝ).eigenvalues₀_antitone

/-- Graph isomorphisms preserve the sorted distance eigenvalues up to `finCongr` along the vertex
cardinality equivalence. -/
theorem distEigenvalues_iso {V W : Type*} [Fintype V] [Fintype W] {G : SimpleGraph V}
    {H : SimpleGraph W} (e : G ≃g H) :
    distEigenvalues G = distEigenvalues H ∘ finCongr (Fintype.card_congr e.toEquiv) := by
  classical
  have hchar : (G.distanceMatrix ℝ).charpoly = (H.distanceMatrix ℝ).charpoly := by
    rw [← e.reindex_distanceMatrix ℝ, Matrix.charpoly_reindex]
  have hlist : List.ofFn (distEigenvalues G) = List.ofFn (distEigenvalues H) := by
    rw [distEigenvalues_def, distEigenvalues_def,
      ← (G.isHermitian_distanceMatrix ℝ).sort_roots_charpoly_eq_eigenvalues₀,
      ← (H.isHermitian_distanceMatrix ℝ).sort_roots_charpoly_eq_eigenvalues₀, hchar]
  funext i
  have hget := congrArg (fun l : List ℝ ↦ l[i.val]?) hlist
  have hiW : i.val < Fintype.card W := Fintype.card_congr e.toEquiv ▸ i.isLt
  simp only [List.getElem?_ofFn, i.isLt, hiW, ↓reduceDIte, Option.some.injEq] at hget
  exact hget.trans (congrArg (distEigenvalues H) (Fin.ext rfl))

/-- Every entry `distEigenvalues G k` admits a unit eigenvector `v : V → ℝ` (`v ⬝ᵥ v = 1`) for
`G.distanceMatrix ℝ`. -/
theorem exists_unit_eigenvector_distEigenvalues {V : Type*} (G : SimpleGraph V) [Fintype V]
    (k : Fin (Fintype.card V)) :
    ∃ v : V → ℝ, v ⬝ᵥ v = 1 ∧ (G.distanceMatrix ℝ) *ᵥ v = distEigenvalues G k • v := by
  classical
  let hS := Matrix.isSymmetric_toEuclideanLin_iff.mpr (G.isHermitian_distanceMatrix ℝ)
  let b := hS.eigenvectorBasis finrank_euclideanSpace
  refine ⟨(b k).ofLp, ?_, ?_⟩
  · have hn : ‖b k‖ ^ 2 = 1 := by rw [b.orthonormal.1 k, one_pow]
    rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply] at hn
    simpa only [dotProduct, RCLike.inner_apply, conj_trivial] using hn
  · rw [distEigenvalues_def]
    have happ := congrArg WithLp.ofLp (hS.apply_eigenvectorBasis finrank_euclideanSpace k)
    rw [Matrix.toLpLin_apply, WithLp.ofLp_smul] at happ
    exact happ

/-- Conversely, any real eigenvalue `μ` of `G.distanceMatrix ℝ` with a nonzero real eigenvector
occurs in `distEigenvalues G`. -/
theorem exists_index_distEigenvalues_of_mulVec_eq_smul {V : Type*} {G : SimpleGraph V} [Fintype V]
    {μ : ℝ} {v : V → ℝ} (hv : v ≠ 0) (heig : (G.distanceMatrix ℝ) *ᵥ v = μ • v) :
    ∃ k : Fin (Fintype.card V), distEigenvalues G k = μ := by
  classical
  have hmem : μ ∈ spectrum ℝ (G.distanceMatrix ℝ) :=
    Matrix.mem_spectrum_iff_exists_mulVec_eq_smul.mpr ⟨v, hv, heig⟩
  rw [(G.isHermitian_distanceMatrix ℝ).spectrum_real_eq_range_eigenvalues] at hmem
  obtain ⟨u, rfl⟩ := hmem
  refine ⟨(Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V))).symm u, ?_⟩
  rw [distEigenvalues_def]
  rfl

/-- The largest eigenvalue `δ₁(D_G)` of `G.distanceMatrix ℝ` on a nonempty finite graph `G`. -/
noncomputable def firstDistEigenvalue {V : Type*} (G : SimpleGraph V) [Fintype V] [Nonempty V] :
    ℝ :=
  distEigenvalues G ⟨0, Fintype.card_pos⟩

/-- Definitional unfolding of `firstDistEigenvalue`. -/
theorem firstDistEigenvalue_def {V : Type*} (G : SimpleGraph V) [Fintype V] [Nonempty V] :
    firstDistEigenvalue G = distEigenvalues G ⟨0, Fintype.card_pos⟩ := rfl

/-- Graph isomorphisms preserve `firstDistEigenvalue`. -/
theorem firstDistEigenvalue_iso {V W : Type*} [Fintype V] [Fintype W] [Nonempty V] [Nonempty W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    firstDistEigenvalue G = firstDistEigenvalue H := by
  rw [firstDistEigenvalue_def, firstDistEigenvalue_def, distEigenvalues_iso e]
  rfl

/-- Every eigenvalue of `G.distanceMatrix ℝ` with a nonzero real eigenvector is bounded above by
`firstDistEigenvalue G`. -/
theorem le_firstDistEigenvalue_of_mulVec_eq_smul {V : Type*} {G : SimpleGraph V} [Fintype V]
    [Nonempty V] {μ : ℝ} {v : V → ℝ} (hv : v ≠ 0) (heig : (G.distanceMatrix ℝ) *ᵥ v = μ • v) :
    μ ≤ firstDistEigenvalue G := by
  obtain ⟨k, rfl⟩ := exists_index_distEigenvalues_of_mulVec_eq_smul hv heig
  exact distEigenvalues_antitone G (Fin.zero_le k)

/-- The second-largest eigenvalue `δ₂(D_G)` of `G.distanceMatrix ℝ` on a nontrivial finite graph
`G`. -/
noncomputable def secondDistEigenvalue {V : Type*} (G : SimpleGraph V) [Fintype V] [Nontrivial V] :
    ℝ :=
  distEigenvalues G ⟨1, Fintype.one_lt_card⟩

/-- Definitional unfolding of `secondDistEigenvalue`. -/
theorem secondDistEigenvalue_def {V : Type*} (G : SimpleGraph V) [Fintype V] [Nontrivial V] :
    secondDistEigenvalue G = distEigenvalues G ⟨1, Fintype.one_lt_card⟩ := rfl

/-- Graph isomorphisms preserve `secondDistEigenvalue`. -/
theorem secondDistEigenvalue_iso {V W : Type*} [Fintype V] [Fintype W] [Nontrivial V] [Nontrivial W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    secondDistEigenvalue G = secondDistEigenvalue H := by
  rw [secondDistEigenvalue_def, secondDistEigenvalue_def, distEigenvalues_iso e]
  rfl

private lemma euclidean_norm_eq_one_iff {V : Type*} [Fintype V] (x : EuclideanSpace ℝ V) :
    ‖x‖ = 1 ↔ ∑ v : V, x.ofLp v ^ 2 = 1 := by
  have hsq : ‖x‖ ^ 2 = ∑ v : V, x.ofLp v ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply]
    exact Finset.sum_congr rfl fun v _ ↦ by simp [sq]
  refine ⟨fun h ↦ by rw [← hsq, h, one_pow], fun h ↦ ?_⟩
  have h1 : ‖x‖ ^ 2 = 1 := hsq.trans h
  nlinarith [norm_nonneg x]

private lemma euclidean_inner_distanceMatrix_eq_dotProduct {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (x : EuclideanSpace ℝ V) :
    ⟪Matrix.toEuclideanLin (G.distanceMatrix ℝ) x, x⟫ =
      dotProduct x.ofLp ((G.distanceMatrix ℝ) *ᵥ x.ofLp) := by
  rw [PiLp.inner_apply, Matrix.toLpLin_apply, dotProduct]
  exact Finset.sum_congr rfl fun v _ ↦ by rw [RCLike.inner_apply, conj_trivial, mul_comm]

/-- **Courant--Fischer min-max lower bound** (`δ₂(D_G) ≤ QEC(G)`): for every finite simple graph
`G` on at least two vertices, the second-largest distance eigenvalue `secondDistEigenvalue G` is at
most the quadratic embedding constant `G.qec`. -/
theorem secondDistEigenvalue_le_qec {V : Type*} (G : SimpleGraph V) [Fintype V] [Nontrivial V] :
    secondDistEigenvalue G ≤ G.qec := by
  classical
  let hS := Matrix.isSymmetric_toEuclideanLin_iff.mpr (G.isHermitian_distanceMatrix ℝ)
  let k : Fin (Fintype.card V) := ⟨1, Fintype.one_lt_card⟩
  obtain ⟨U, hUdim, hUlow⟩ :=
    hS.exists_submodule_forall_unit_eigenvalue_le_re_inner finrank_euclideanSpace k
  let W := SimpleGraph.qecZeroSumSubspace V
  have hinf : U ⊓ W ≠ ⊥ := by
    apply Submodule.inf_ne_bot_of_finrank_lt
    rw [hUdim, SimpleGraph.finrank_qecZeroSumSubspace, finrank_euclideanSpace]
    have hcard : 1 < Fintype.card V := Fintype.one_lt_card
    change (1 + 1) + (Fintype.card V - 1) > Fintype.card V
    omega
  obtain ⟨z, hz, hz0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hinf
  obtain ⟨hzU, hzW⟩ := Submodule.mem_inf.mp hz
  have hznorm : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr hz0
  let x : EuclideanSpace ℝ V := ‖z‖⁻¹ • z
  have hxnorm : ‖x‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg z)), inv_mul_cancel₀ hznorm]
  have hxU : x ∈ U := U.smul_mem _ hzU
  have hxW : x ∈ W := W.smul_mem _ hzW
  have hmem : x.ofLp ∈ SimpleGraph.qecSphere V :=
    SimpleGraph.mem_qecSphere_iff.mpr
      ⟨(euclidean_norm_eq_one_iff x).mp hxnorm, SimpleGraph.mem_qecZeroSumSubspace_iff.mp hxW⟩
  have hlow := hUlow x hxU hxnorm
  rw [RCLike.re_to_real, euclidean_inner_distanceMatrix_eq_dotProduct] at hlow
  rw [secondDistEigenvalue_def, distEigenvalues_def]
  exact hlow.trans (G.le_qec_of_mem_qecSphere hmem)

/-- For any connected simple graph `G` on a nontrivial vertex type, the real distance matrix
`G.distanceMatrix ℝ` is an irreducible nonnegative matrix (in fact strictly positive off the
diagonal). -/
theorem isIrreducible_distanceMatrix {V : Type*} {G : SimpleGraph V} [Nontrivial V]
    (hG : G.Connected) :
    (G.distanceMatrix ℝ).IsIrreducible := by
  let _ : Quiver V := (G.distanceMatrix ℝ).toQuiver
  refine ⟨fun u v ↦ G.distanceMatrix_nonneg u v, fun u v ↦ ?_⟩
  by_cases huv : u = v
  · subst huv
    obtain ⟨w, hwu⟩ := exists_ne u
    have h1 : (0 : ℝ) < G.distanceMatrix ℝ u w :=
      Nat.cast_pos.mpr (hG.pos_dist_of_ne hwu.symm)
    have h2 : (0 : ℝ) < G.distanceMatrix ℝ w u :=
      Nat.cast_pos.mpr (hG.pos_dist_of_ne hwu)
    let p : @Quiver.Path V (G.distanceMatrix ℝ).toQuiver u u :=
      (@Quiver.Hom.toPath V (G.distanceMatrix ℝ).toQuiver u w (PLift.up h1)).comp
        (@Quiver.Hom.toPath V (G.distanceMatrix ℝ).toQuiver w u (PLift.up h2))
    refine ⟨p, ?_⟩
    rw [@Quiver.Path.length_comp V (G.distanceMatrix ℝ).toQuiver,
      @Quiver.Path.length_toPath V (G.distanceMatrix ℝ).toQuiver,
      @Quiver.Path.length_toPath V (G.distanceMatrix ℝ).toQuiver]
    omega
  · have hpos : (0 : ℝ) < G.distanceMatrix ℝ u v :=
      Nat.cast_pos.mpr (hG.pos_dist_of_ne huv)
    let p : @Quiver.Path V (G.distanceMatrix ℝ).toQuiver u v :=
      @Quiver.Hom.toPath V (G.distanceMatrix ℝ).toQuiver u v (PLift.up hpos)
    refine ⟨p, ?_⟩
    rw [@Quiver.Path.length_toPath V (G.distanceMatrix ℝ).toQuiver]
    omega

/-- Perron--Frobenius existence and 1D eigenspace characterization for `firstDistEigenvalue G`:
for a nontrivial finite connected graph `G`, `firstDistEigenvalue G > 0` admits a strictly positive
eigenvector `v` (`∀ x, 0 < v x`), and every eigenvector of `G.distanceMatrix ℝ` for
`firstDistEigenvalue G` is a scalar multiple of `v`. -/
theorem exists_pos_eigenvector_firstDistEigenvalue {V : Type*} {G : SimpleGraph V} [Fintype V]
    [Nontrivial V] (hG : G.Connected) :
    0 < firstDistEigenvalue G ∧
      ∃ v : V → ℝ, (∀ u, 0 < v u) ∧ (G.distanceMatrix ℝ) *ᵥ v = firstDistEigenvalue G • v ∧
        ∀ w : V → ℝ, (G.distanceMatrix ℝ) *ᵥ w = firstDistEigenvalue G • w →
          ∃ c : ℝ, w = c • v := by
  have hirr := isIrreducible_distanceMatrix hG
  obtain ⟨r, hr_pos, v, hv_pos, hDv⟩ := hirr.exists_mulVec_eq_smul
  obtain ⟨u₀⟩ := hG.nonempty
  have hv_ne : v ≠ 0 := fun h0 ↦ (hv_pos u₀).ne' (congrFun h0 u₀)
  obtain ⟨w₁, hw₁_unit, hDw₁⟩ :=
    exists_unit_eigenvector_distEigenvalues G ⟨0, Fintype.card_pos⟩
  have hw₁_ne : w₁ ≠ 0 := fun h0 ↦ by simp [h0] at hw₁_unit
  have hr_eq : r = firstDistEigenvalue G := by
    refine le_antisymm (le_firstDistEigenvalue_of_mulVec_eq_smul hv_ne hDv) ?_
    have hnorm : ‖(firstDistEigenvalue G : ℂ)‖ ≤ r := by
      let z : V → ℂ := fun u ↦ (w₁ u : ℂ)
      have hz : z ≠ 0 := fun h0 ↦ hw₁_ne (funext fun u ↦ by simpa [z] using congrFun h0 u)
      have hDz : ((G.distanceMatrix ℝ).map (↑) : Matrix V V ℂ) *ᵥ z =
          (firstDistEigenvalue G : ℂ) • z := by
        rw [firstDistEigenvalue_def]
        ext u
        simpa [z, Matrix.mulVec, dotProduct] using
          congrArg Complex.ofReal (congrFun hDw₁ u)
      exact Matrix.norm_le_of_mulVec_le_smul (fun i j ↦ G.distanceMatrix_nonneg i j) hv_pos
        hDv.le hz hDz
    rw [Complex.norm_real, Real.norm_eq_abs] at hnorm
    exact (le_abs_self _).trans hnorm
  subst hr_eq
  exact ⟨hr_pos, v, hv_pos, hDv, fun w hw ↦ hirr.exists_eq_smul_of_mulVec_eq_smul hv_pos hDv hw⟩

/-- For a nontrivial finite connected graph `G`, `secondDistEigenvalue G < firstDistEigenvalue G`
because the Perron root `firstDistEigenvalue G` of the irreducible matrix `G.distanceMatrix ℝ` is
simple. -/
theorem secondDistEigenvalue_lt_firstDistEigenvalue {V : Type*} {G : SimpleGraph V} [Fintype V]
    [Nontrivial V] (hG : G.Connected) :
    secondDistEigenvalue G < firstDistEigenvalue G := by
  classical
  let i₀ : Fin (Fintype.card V) := ⟨0, Fintype.card_pos⟩
  let i₁ : Fin (Fintype.card V) := ⟨1, Fintype.one_lt_card⟩
  have hi01_le : i₀ ≤ i₁ := Fin.zero_le i₁
  have hi01_ne : i₀ ≠ i₁ := fun h ↦ Nat.zero_ne_one (congrArg Fin.val h)
  have hle : secondDistEigenvalue G ≤ firstDistEigenvalue G :=
    distEigenvalues_antitone G hi01_le
  refine lt_of_le_of_ne hle fun heq ↦ ?_
  obtain ⟨-, v, hv_pos, -, hspan⟩ := exists_pos_eigenvector_firstDistEigenvalue hG
  let hS := Matrix.isSymmetric_toEuclideanLin_iff.mpr (G.isHermitian_distanceMatrix ℝ)
  let b := hS.eigenvectorBasis finrank_euclideanSpace
  have hb0 : (G.distanceMatrix ℝ) *ᵥ (b i₀).ofLp = firstDistEigenvalue G • (b i₀).ofLp := by
    rw [firstDistEigenvalue_def, distEigenvalues_def]
    have happ := congrArg WithLp.ofLp (hS.apply_eigenvectorBasis finrank_euclideanSpace i₀)
    rw [Matrix.toLpLin_apply, WithLp.ofLp_smul] at happ
    exact happ
  have hb1 : (G.distanceMatrix ℝ) *ᵥ (b i₁).ofLp = firstDistEigenvalue G • (b i₁).ofLp := by
    rw [← heq, secondDistEigenvalue_def, distEigenvalues_def]
    have happ := congrArg WithLp.ofLp (hS.apply_eigenvectorBasis finrank_euclideanSpace i₁)
    rw [Matrix.toLpLin_apply, WithLp.ofLp_smul] at happ
    exact happ
  obtain ⟨c₀, hc₀⟩ := hspan (b i₀).ofLp hb0
  obtain ⟨c₁, hc₁⟩ := hspan (b i₁).ofLp hb1
  have horth : ⟪b i₀, b i₁⟫ = 0 := b.orthonormal.2 hi01_ne
  rw [PiLp.inner_apply] at horth
  have hsum : ∑ u : V, (c₀ * c₁) * (v u) ^ 2 = 0 := by
    convert horth using 1
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [RCLike.inner_apply, conj_trivial, hc₀, hc₁, Pi.smul_apply, Pi.smul_apply, smul_eq_mul,
      smul_eq_mul]
    ring
  rw [← Finset.mul_sum] at hsum
  have hv_sq_pos : 0 < ∑ u : V, (v u) ^ 2 :=
    Finset.sum_pos (fun u _ ↦ sq_pos_of_pos (hv_pos u)) Finset.univ_nonempty
  rcases mul_eq_zero.mp hsum with hc | hv0
  · rcases mul_eq_zero.mp hc with rfl | rfl
    · have hnorm := b.orthonormal.1 i₀
      have hb0_zero : b i₀ = 0 := by ext u; simp [hc₀]
      rw [hb0_zero, norm_zero] at hnorm
      exact zero_ne_one hnorm
    · have hnorm := b.orthonormal.1 i₁
      have hb1_zero : b i₁ = 0 := by ext u; simp [hc₁]
      rw [hb1_zero, norm_zero] at hnorm
      exact zero_ne_one hnorm
  · exact hv_sq_pos.ne' hv0

/-- **Strict Perron--Frobenius upper bound on `qec`** (`QEC(G) < δ₁(D_G)`): for any nontrivial
finite connected graph `G`, `G.qec < firstDistEigenvalue G` because no zero-sum unit vector can
attain the simple Perron root of `G.distanceMatrix ℝ`. -/
theorem qec_lt_firstDistEigenvalue {V : Type*} {G : SimpleGraph V} [Fintype V] [Nontrivial V]
    (hG : G.Connected) :
    G.qec < firstDistEigenvalue G := by
  obtain ⟨f, hf_mem, hf_qec⟩ := G.exists_mem_qecSphere_eq_qec
  obtain ⟨hf_sq, hf_sum⟩ := SimpleGraph.mem_qecSphere_iff.mp hf_mem
  have hSymm := G.isSymm_distanceMatrix ℝ
  have hmax : hSymm.maxEigenvalue = firstDistEigenvalue G := by
    classical
    rw [hSymm.maxEigenvalue_eq_eigenvalues₀_zero, firstDistEigenvalue_def, distEigenvalues_def]
  have hff : f ⬝ᵥ f = 1 := by simpa only [dotProduct, sq] using hf_sq
  have hle : G.qec ≤ firstDistEigenvalue G := by
    have hray := hSymm.dotProduct_mulVec_le_maxEigenvalue_mul f
    rw [hf_qec, hmax, hff, mul_one] at hray
    exact hray
  refine lt_of_le_of_ne hle fun heq ↦ ?_
  have heig : (G.distanceMatrix ℝ) *ᵥ f = firstDistEigenvalue G • f := by
    have hray_eq : f ⬝ᵥ ((G.distanceMatrix ℝ) *ᵥ f) = hSymm.maxEigenvalue * (f ⬝ᵥ f) := by
      rw [hf_qec, hmax, hff, mul_one, heq]
    rw [← hmax]
    exact hSymm.mulVec_eq_maxEigenvalue_smul_of_dotProduct hray_eq
  obtain ⟨-, v, hv_pos, -, hspan⟩ := exists_pos_eigenvector_firstDistEigenvalue hG
  obtain ⟨c, rfl⟩ := hspan f heig
  have hv_sum_pos : 0 < ∑ u : V, v u :=
    Finset.sum_pos (fun u _ ↦ hv_pos u) Finset.univ_nonempty
  simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum] at hf_sum
  rcases mul_eq_zero.mp hf_sum with rfl | hv0
  · simp at hf_sq
  · exact hv_sum_pos.ne' hv0

/-- Combined min-max and Perron--Frobenius inequality (`δ₂(D_G) ≤ QEC(G) < δ₁(D_G)`) for a
nontrivial finite connected graph `G`. -/
theorem secondDistEigenvalue_le_qec_and_lt_firstDistEigenvalue {V : Type*} {G : SimpleGraph V}
    [Fintype V] [Nontrivial V] (hG : G.Connected) :
    secondDistEigenvalue G ≤ G.qec ∧ G.qec < firstDistEigenvalue G :=
  ⟨secondDistEigenvalue_le_qec G, qec_lt_firstDistEigenvalue hG⟩

/-- If `μ` is an eigenvalue of `G.distanceMatrix ℝ` satisfying `G.qec ≤ μ < firstDistEigenvalue G`,
then `G.qec = secondDistEigenvalue G` (and `μ = G.qec`). -/
theorem qec_eq_secondDistEigenvalue_of_exists_mulVec_eq_smul {V : Type*} {G : SimpleGraph V}
    [Fintype V] [Nontrivial V] {μ : ℝ} (hqec : G.qec ≤ μ) (hlt : μ < firstDistEigenvalue G)
    (heig : ∃ v : V → ℝ, v ≠ 0 ∧ (G.distanceMatrix ℝ) *ᵥ v = μ • v) :
    G.qec = secondDistEigenvalue G := by
  obtain ⟨v, hv_ne, hDv⟩ := heig
  obtain ⟨k, hk⟩ := exists_index_distEigenvalues_of_mulVec_eq_smul hv_ne hDv
  have hk_ne : k.val ≠ 0 := by
    intro hk0
    have hk_eq : k = ⟨0, Fintype.card_pos⟩ := Fin.ext hk0
    rw [hk_eq, ← firstDistEigenvalue_def] at hk
    exact hlt.ne hk.symm
  have hk_ge : (⟨1, Fintype.one_lt_card⟩ : Fin (Fintype.card V)) ≤ k :=
    Fin.le_def.mpr (Nat.one_le_iff_ne_zero.mpr hk_ne)
  have hμ_le : μ ≤ secondDistEigenvalue G := by
    rw [← hk, secondDistEigenvalue_def]
    exact distEigenvalues_antitone G hk_ge
  exact le_antisymm (hqec.trans hμ_le) (secondDistEigenvalue_le_qec G)

/-- **Eigenvalue-attainment criterion**: for a nontrivial finite connected graph `G`, if `G.qec`
itself is an eigenvalue of `G.distanceMatrix ℝ`, then `G.qec = secondDistEigenvalue G`. -/
theorem qec_eq_secondDistEigenvalue_of_exists_mulVec_eq_qec_smul {V : Type*} {G : SimpleGraph V}
    [Fintype V] [Nontrivial V] (hG : G.Connected)
    (heig : ∃ v : V → ℝ, v ≠ 0 ∧ (G.distanceMatrix ℝ) *ᵥ v = G.qec • v) :
    G.qec = secondDistEigenvalue G :=
  qec_eq_secondDistEigenvalue_of_exists_mulVec_eq_smul le_rfl (qec_lt_firstDistEigenvalue hG) heig

/-- For a nontrivial finite connected graph `G`, if `G.qec = secondDistEigenvalue G`, then
`G.distanceMatrix ℝ` admits an eigenvector for `secondDistEigenvalue G` (equivalently `G.qec`)
lying in `SimpleGraph.qecSphere V`. -/
theorem exists_qecSphere_eigenvector_of_qec_eq_secondDistEigenvalue {V : Type*}
    {G : SimpleGraph V} [Fintype V] [Nontrivial V] (hG : G.Connected)
    (hqec : G.qec = secondDistEigenvalue G) :
    ∃ f ∈ SimpleGraph.qecSphere V, (G.distanceMatrix ℝ) *ᵥ f = secondDistEigenvalue G • f := by
  classical
  let hS := Matrix.isSymmetric_toEuclideanLin_iff.mpr (G.isHermitian_distanceMatrix ℝ)
  let b := hS.eigenvectorBasis finrank_euclideanSpace
  let i₀ : Fin (Fintype.card V) := ⟨0, Fintype.card_pos⟩
  let i₁ : Fin (Fintype.card V) := ⟨1, Fintype.one_lt_card⟩
  have hi01_ne : i₀ ≠ i₁ := fun h ↦ Nat.zero_ne_one (congrArg Fin.val h)
  let S : Finset (Fin (Fintype.card V)) := {i₀, i₁}
  let U := b.spanIndices (S : Set (Fin (Fintype.card V)))
  have hUdim : Module.finrank ℝ U = 2 := by
    dsimp only [U]
    rw [b.finrank_spanIndices, Finset.card_pair hi01_ne]
  let W := SimpleGraph.qecZeroSumSubspace V
  have hinf : U ⊓ W ≠ ⊥ := by
    apply Submodule.inf_ne_bot_of_finrank_lt
    rw [hUdim, SimpleGraph.finrank_qecZeroSumSubspace, finrank_euclideanSpace]
    have hcard : 1 < Fintype.card V := Fintype.one_lt_card
    omega
  obtain ⟨z, hz, hz0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hinf
  obtain ⟨hzU, hzW⟩ := Submodule.mem_inf.mp hz
  have hznorm : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr hz0
  let y : EuclideanSpace ℝ V := ‖z‖⁻¹ • z
  have hynorm : ‖y‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg z)), inv_mul_cancel₀ hznorm]
  have hyU : y ∈ U := U.smul_mem _ hzU
  have hyW : y ∈ W := W.smul_mem _ hzW
  have hy_sphere : y.ofLp ∈ SimpleGraph.qecSphere V :=
    SimpleGraph.mem_qecSphere_iff.mpr
      ⟨(euclidean_norm_eq_one_iff y).mp hynorm, SimpleGraph.mem_qecZeroSumSubspace_iff.mp hyW⟩
  have hrepr_off : ∀ j : Fin (Fintype.card V), j ≠ i₀ → j ≠ i₁ → b.repr y j = 0 :=
    fun j hj0 hj1 ↦ b.repr_eq_zero_of_mem_spanIndices hyU (by simp [S, hj0, hj1])
  have hnorm_sum : (b.repr y i₀) ^ 2 + (b.repr y i₁) ^ 2 = 1 := by
    have hparseval : ∑ j : Fin (Fintype.card V), ‖b.repr y j‖ ^ 2 = ‖y‖ ^ 2 := by
      simp_rw [b.repr_apply_apply]; exact b.sum_sq_norm_inner_right y
    rw [hynorm, one_pow] at hparseval
    have hsub : (∑ j : Fin (Fintype.card V), ‖b.repr y j‖ ^ 2) =
        ∑ j ∈ S, ‖b.repr y j‖ ^ 2 := by
      symm
      refine Finset.sum_subset (Finset.subset_univ S) fun j _ hj ↦ ?_
      simp only [S, Finset.mem_insert, Finset.mem_singleton, not_or] at hj
      simp [hrepr_off j hj.1 hj.2]
    rw [hsub, Finset.sum_pair hi01_ne] at hparseval
    simpa only [Real.norm_eq_abs, sq_abs] using hparseval
  have hquad_sum : ⟪Matrix.toEuclideanLin (G.distanceMatrix ℝ) y, y⟫ =
      firstDistEigenvalue G * (b.repr y i₀) ^ 2 +
        secondDistEigenvalue G * (b.repr y i₁) ^ 2 := by
    have hdiag := hS.re_inner_apply_self_eq_sum_eigenvalues_mul_sq finrank_euclideanSpace y
    rw [RCLike.re_to_real] at hdiag
    have hsub : (∑ j : Fin (Fintype.card V),
          hS.eigenvalues finrank_euclideanSpace j * ‖b.repr y j‖ ^ 2) =
        ∑ j ∈ S, hS.eigenvalues finrank_euclideanSpace j * ‖b.repr y j‖ ^ 2 := by
      symm
      refine Finset.sum_subset (Finset.subset_univ S) fun j _ hj ↦ ?_
      simp only [S, Finset.mem_insert, Finset.mem_singleton, not_or] at hj
      simp [hrepr_off j hj.1 hj.2]
    change ⟪Matrix.toEuclideanLin (G.distanceMatrix ℝ) y, y⟫ =
      ∑ j : Fin (Fintype.card V),
        hS.eigenvalues finrank_euclideanSpace j * ‖b.repr y j‖ ^ 2 at hdiag
    have hev0 : hS.eigenvalues finrank_euclideanSpace i₀ = firstDistEigenvalue G := by
      rw [firstDistEigenvalue_def, distEigenvalues_def]
      rfl
    have hev1 : hS.eigenvalues finrank_euclideanSpace i₁ = secondDistEigenvalue G := by
      rw [secondDistEigenvalue_def, distEigenvalues_def]
      rfl
    rw [hdiag, hsub, Finset.sum_pair hi01_ne, hev0, hev1]
    simp only [Real.norm_eq_abs, sq_abs]
  have hle_qec : ⟪Matrix.toEuclideanLin (G.distanceMatrix ℝ) y, y⟫ ≤ secondDistEigenvalue G := by
    rw [euclidean_inner_distanceMatrix_eq_dotProduct, ← hqec]
    exact G.le_qec_of_mem_qecSphere hy_sphere
  have hlt : secondDistEigenvalue G < firstDistEigenvalue G :=
    secondDistEigenvalue_lt_firstDistEigenvalue hG
  have hc0_sq : (b.repr y i₀) ^ 2 = 0 := by
    have heq_diff : (firstDistEigenvalue G - secondDistEigenvalue G) * (b.repr y i₀) ^ 2 =
        ⟪Matrix.toEuclideanLin (G.distanceMatrix ℝ) y, y⟫ -
          secondDistEigenvalue G * ((b.repr y i₀) ^ 2 + (b.repr y i₁) ^ 2) := by
      rw [hquad_sum]; ring
    rw [hnorm_sum, mul_one] at heq_diff
    have h1 : (firstDistEigenvalue G - secondDistEigenvalue G) * (b.repr y i₀) ^ 2 ≤ 0 := by
      linarith
    have h2 : 0 ≤ (firstDistEigenvalue G - secondDistEigenvalue G) * (b.repr y i₀) ^ 2 :=
      mul_nonneg (by linarith) (sq_nonneg _)
    have hprod : (firstDistEigenvalue G - secondDistEigenvalue G) * (b.repr y i₀) ^ 2 = 0 :=
      le_antisymm h1 h2
    exact (mul_eq_zero.mp hprod).resolve_left (by linarith)
  have hc0 : b.repr y i₀ = 0 := sq_eq_zero_iff.mp hc0_sq
  have hy_eq : y = (b.repr y i₁) • b i₁ := by
    conv_lhs => rw [← b.sum_repr y]
    exact Finset.sum_eq_single_of_mem i₁ (Finset.mem_univ i₁) fun j _ hj1 ↦ by
      by_cases hj0 : j = i₀
      · subst hj0; rw [hc0, zero_smul]
      · rw [hrepr_off j hj0 hj1, zero_smul]
  refine ⟨y.ofLp, hy_sphere, ?_⟩
  have happ : Matrix.toEuclideanLin (G.distanceMatrix ℝ) y = secondDistEigenvalue G • y := by
    rw [hy_eq, map_smul, hS.apply_eigenvectorBasis finrank_euclideanSpace i₁]
    change (b.repr y).ofLp i₁ • (hS.eigenvalues finrank_euclideanSpace i₁ • b i₁) =
      secondDistEigenvalue G • ((b.repr y).ofLp i₁ • b i₁)
    rw [smul_comm, secondDistEigenvalue_def, distEigenvalues_def]
    rfl
  simpa only [Matrix.toLpLin_apply, WithLp.ofLp_smul] using congrArg WithLp.ofLp happ

/-- **Zero-sum eigenvector characterization of `QEC(G) = δ₂(D_G)`**: for a nontrivial finite
connected graph `G`, `G.qec = secondDistEigenvalue G` if and only if `G.distanceMatrix ℝ` admits an
eigenvector for `G.qec` lying in `SimpleGraph.qecSphere V` (`(D_G - QEC(G)) f = 0`, `⟨1, f⟩ = 0`,
`⟨f, f⟩ = 1`). -/
theorem qec_eq_secondDistEigenvalue_iff_exists_qecSphere_eigenvector {V : Type*}
    {G : SimpleGraph V} [Fintype V] [Nontrivial V] (hG : G.Connected) :
    G.qec = secondDistEigenvalue G ↔
      ∃ f ∈ SimpleGraph.qecSphere V, (G.distanceMatrix ℝ) *ᵥ f = G.qec • f := by
  refine ⟨fun hqec ↦ ?_, fun ⟨f, hf_mem, hDf⟩ ↦ ?_⟩
  · obtain ⟨f, hf_mem, hDf⟩ := exists_qecSphere_eigenvector_of_qec_eq_secondDistEigenvalue hG hqec
    exact ⟨f, hf_mem, hqec.symm ▸ hDf⟩
  · obtain ⟨hf_sq, -⟩ := SimpleGraph.mem_qecSphere_iff.mp hf_mem
    have hf_ne : f ≠ 0 := fun h0 ↦ by simp [h0] at hf_sq
    exact qec_eq_secondDistEigenvalue_of_exists_mulVec_eq_qec_smul hG ⟨f, hf_ne, hDf⟩

end DistanceEigenvalues

/-! ### 2. Corona Graph Shortest-Path Distances and Block Distance Matrix -/

section CoronaDistances

/-- Shortest-path distance function `d_{\tilde{H}}` on the cone `K₁ + H` modeled on `Option V₂`,
where `none` represents the apex `o` and `some i` represents vertex `i ∈ V₂`. -/
noncomputable def coronaJoinDist {V₂ : Type*} (H : SimpleGraph V₂) :
    Option V₂ → Option V₂ → ℕ := by
  classical
  exact fun a b ↦ match a, b with
    | none, none => 0
    | none, some _ => 1
    | some _, none => 1
    | some i, some j => if i = j then 0 else if H.Adj i j then 1 else 2

/-- Definitional unfolding of `coronaJoinDist` with explicit decidability instances. -/
theorem coronaJoinDist_def {V₂ : Type*} [DecidableEq V₂] (H : SimpleGraph V₂)
    [DecidableRel H.Adj] (a b : Option V₂) :
    coronaJoinDist H a b = match a, b with
      | none, none => 0
      | none, some _ => 1
      | some _, none => 1
      | some i, some j => if i = j then 0 else if H.Adj i j then 1 else 2 := by
  unfold coronaJoinDist
  cases a <;> cases b <;> simp only
  rename_i i j
  by_cases hij : i = j
  · subst hij; simp
  · by_cases hadj : H.Adj i j <;> simp [hij, hadj]

@[simp, grind =]
theorem coronaJoinDist_self {V₂ : Type*} (H : SimpleGraph V₂) (a : Option V₂) :
    coronaJoinDist H a a = 0 := by
  classical
  rw [coronaJoinDist_def]
  cases a <;> simp

@[simp, grind =]
theorem coronaJoinDist_none_some {V₂ : Type*} (H : SimpleGraph V₂) (i : V₂) :
    coronaJoinDist H none (some i) = 1 := by
  classical
  simp [coronaJoinDist_def]

@[simp, grind =]
theorem coronaJoinDist_some_none {V₂ : Type*} (H : SimpleGraph V₂) (i : V₂) :
    coronaJoinDist H (some i) none = 1 := by
  classical
  simp [coronaJoinDist_def]

/-- Explicit `if`-formula for `coronaJoinDist H (some i) (some j)`. -/
theorem coronaJoinDist_some_some {V₂ : Type*} [DecidableEq V₂] (H : SimpleGraph V₂)
    [DecidableRel H.Adj] (i j : V₂) :
    coronaJoinDist H (some i) (some j) = if i = j then 0 else if H.Adj i j then 1 else 2 := by
  rw [coronaJoinDist_def]

/-- Base vertex projection `V₁ ⊕ (V₁ × V₂) → V₁` sending `Sum.inl x` and `Sum.inr (x, i)` to `x`. -/
def coronaBaseVertex {V₁ V₂ : Type*} : V₁ ⊕ (V₁ × V₂) → V₁
  | .inl x => x
  | .inr p => p.1

@[simp, grind =]
theorem coronaBaseVertex_inl {V₁ V₂ : Type*} (x : V₁) :
    coronaBaseVertex (Sum.inl x : V₁ ⊕ (V₁ × V₂)) = x := rfl

@[simp, grind =]
theorem coronaBaseVertex_inr {V₁ V₂ : Type*} (p : V₁ × V₂) :
    coronaBaseVertex (Sum.inr p : V₁ ⊕ (V₁ × V₂)) = p.1 := rfl

/-- Cone fiber coordinate `V₁ ⊕ (V₁ × V₂) → Option V₂` sending `Sum.inl x` to `none` (`o`) and
`Sum.inr (x, i)` to `some i`. -/
def coronaJoinCoord {V₁ V₂ : Type*} : V₁ ⊕ (V₁ × V₂) → Option V₂
  | .inl _ => none
  | .inr p => some p.2

@[simp, grind =]
theorem coronaJoinCoord_inl {V₁ V₂ : Type*} (x : V₁) :
    coronaJoinCoord (Sum.inl x : V₁ ⊕ (V₁ × V₂)) = none := rfl

@[simp, grind =]
theorem coronaJoinCoord_inr {V₁ V₂ : Type*} (p : V₁ × V₂) :
    coronaJoinCoord (Sum.inr p : V₁ ⊕ (V₁ × V₂)) = some p.2 := rfl

private def coronaFiberPenalty {V₁ V₂ : Type*} : V₁ ⊕ (V₁ × V₂) → ℕ
  | .inl _ => 0
  | .inr _ => 1

private lemma corona_walk_base_bound {V₁ V₂ : Type*} {G : SimpleGraph V₁} {H : SimpleGraph V₂} :
    ∀ {u v : V₁ ⊕ (V₁ × V₂)} (p : (G.corona H).Walk u v),
      ∃ q : G.Walk (coronaBaseVertex u) (coronaBaseVertex v),
        (coronaBaseVertex u ≠ coronaBaseVertex v →
          q.length + coronaFiberPenalty u + coronaFiberPenalty v ≤ p.length) ∧
        q.length + (if coronaFiberPenalty u = coronaFiberPenalty v then 0 else 1) ≤ p.length := by
  intro u v p
  induction p with
  | nil =>
    exact ⟨.nil, fun hne ↦ (hne rfl).elim, by simp⟩
  | @cons u w v hadj rest ih =>
    obtain ⟨q, hne_bound, hlen_bound⟩ := ih
    have hrest_len : (SimpleGraph.Walk.cons hadj rest).length = rest.length + 1 :=
      SimpleGraph.Walk.length_cons hadj rest
    rcases u with x | ⟨x, i⟩ <;> rcases w with y | ⟨y, j⟩ <;> rcases v with z | ⟨z, k⟩ <;>
      dsimp only [coronaBaseVertex, coronaFiberPenalty] at q hne_bound hlen_bound ⊢ <;>
      simp only [↓reduceIte, Nat.reduceEqDiff] at hlen_bound ⊢
    · have hadjG : G.Adj x y := SimpleGraph.corona_adj_inl_inl.mp hadj
      refine ⟨.cons hadjG q, fun hxz ↦ ?_, by
        rw [SimpleGraph.Walk.length_cons, hrest_len]; omega⟩
      rw [SimpleGraph.Walk.length_cons, hrest_len]
      by_cases hyz : y = z
      · subst hyz; omega
      · have h := hne_bound hyz; omega
    · have hadjG : G.Adj x y := SimpleGraph.corona_adj_inl_inl.mp hadj
      refine ⟨.cons hadjG q, fun hxz ↦ ?_, by
        rw [SimpleGraph.Walk.length_cons, hrest_len]
        by_cases hyz : y = z
        · omega
        · have h := hne_bound hyz; omega⟩
      rw [SimpleGraph.Walk.length_cons, hrest_len]
      by_cases hyz : y = z
      · omega
      · have h := hne_bound hyz; omega
    · have hxy : x = y := SimpleGraph.corona_adj_inl_inr.mp hadj
      subst hxy
      exact ⟨q, fun hxz ↦ by have h := hne_bound hxz; rw [hrest_len]; omega,
        by rw [hrest_len]; omega⟩
    · have hxy : x = y := SimpleGraph.corona_adj_inl_inr.mp hadj
      subst hxy
      exact ⟨q, fun hxz ↦ by have h := hne_bound hxz; rw [hrest_len]; omega,
        by rw [hrest_len]; omega⟩
    · have hxy : x = y := SimpleGraph.corona_adj_inr_inl.mp hadj
      subst hxy
      exact ⟨q, fun hxz ↦ by have h := hne_bound hxz; rw [hrest_len]; omega,
        by rw [hrest_len]; omega⟩
    · have hxy : x = y := SimpleGraph.corona_adj_inr_inl.mp hadj
      subst hxy
      exact ⟨q, fun hxz ↦ by have h := hne_bound hxz; rw [hrest_len]; omega,
        by rw [hrest_len]; omega⟩
    · have hxy : x = y := (SimpleGraph.corona_adj_inr_inr.mp hadj).1
      subst hxy
      exact ⟨q, fun hxz ↦ by have h := hne_bound hxz; rw [hrest_len]; omega,
        by rw [hrest_len]; omega⟩
    · have hxy : x = y := (SimpleGraph.corona_adj_inr_inr.mp hadj).1
      subst hxy
      exact ⟨q, fun hxz ↦ by have h := hne_bound hxz; rw [hrest_len]; omega,
        by rw [hrest_len]; omega⟩

/-- For any connected graph `G`, the shortest-path distance in `G.corona H` between two base
vertices `Sum.inl x` and `Sum.inl y` coincides with `G.dist x y`. -/
theorem dist_corona_inl_inl {V₁ V₂ : Type*} {G : SimpleGraph V₁} (H : SimpleGraph V₂)
    (hG : G.Connected) (x y : V₁) :
    (G.corona H).dist (.inl x) (.inl y) = G.dist x y := by
  refine le_antisymm ((SimpleGraph.Embedding.coronaInl G H).toHom.dist_le (hG x y)) ?_
  obtain ⟨p, hp⟩ := (hG.corona H).exists_walk_length_eq_dist (.inl x) (.inl y)
  obtain ⟨q, -, hq⟩ := corona_walk_base_bound p
  simp only [coronaFiberPenalty, ↓reduceIte, add_zero] at hq
  exact (G.dist_le q).trans (hq.trans_eq hp)

/-- For any connected graph `G`, the shortest-path distance in `G.corona H` from a base vertex
`Sum.inl x` to a fiber vertex `Sum.inr (y, j)` equals `G.dist x y + 1`. -/
theorem dist_corona_inl_inr {V₁ V₂ : Type*} {G : SimpleGraph V₁} (H : SimpleGraph V₂)
    (hG : G.Connected) (x y : V₁) (j : V₂) :
    (G.corona H).dist (.inl x) (.inr (y, j)) = G.dist x y + 1 := by
  have hadj : (G.corona H).Adj (.inl y) (.inr (y, j)) := SimpleGraph.corona_adj_inl_inr.mpr rfl
  refine le_antisymm ?_ ?_
  · calc
      (G.corona H).dist (.inl x) (.inr (y, j)) ≤
          (G.corona H).dist (.inl x) (.inl y) + (G.corona H).dist (.inl y) (.inr (y, j)) :=
        (hG.corona H).dist_triangle
      _ = G.dist x y + 1 := by
        rw [dist_corona_inl_inl H hG, SimpleGraph.dist_eq_one_iff_adj.mpr hadj]
  · by_cases hxy : x = y
    · subst hxy
      simp [SimpleGraph.dist_eq_one_iff_adj.mpr hadj]
    · obtain ⟨p, hp⟩ := (hG.corona H).exists_walk_length_eq_dist (.inl x) (.inr (y, j))
      obtain ⟨q, hbound, -⟩ := corona_walk_base_bound p
      have hle := hbound hxy
      simp only [coronaFiberPenalty] at hle
      have hd : G.dist x y ≤ q.length := G.dist_le q
      omega

/-- For any connected graph `G`, the shortest-path distance in `G.corona H` from a fiber vertex
`Sum.inr (x, i)` to a base vertex `Sum.inl y` equals `1 + G.dist x y`. -/
theorem dist_corona_inr_inl {V₁ V₂ : Type*} {G : SimpleGraph V₁} (H : SimpleGraph V₂)
    (hG : G.Connected) (x y : V₁) (i : V₂) :
    (G.corona H).dist (.inr (x, i)) (.inl y) = 1 + G.dist x y := by
  rw [(G.corona H).dist_comm, dist_corona_inl_inr H hG y x i, G.dist_comm, Nat.add_comm]

/-- For any connected graph `G` and distinct base vertices `x ≠ y`, the shortest-path distance in
`G.corona H` between `Sum.inr (x, i)` and `Sum.inr (y, j)` equals `G.dist x y + 2`. -/
theorem dist_corona_inr_inr_of_ne {V₁ V₂ : Type*} {G : SimpleGraph V₁} (H : SimpleGraph V₂)
    (hG : G.Connected) {x y : V₁} (hxy : x ≠ y) (i j : V₂) :
    (G.corona H).dist (.inr (x, i)) (.inr (y, j)) = G.dist x y + 2 := by
  have hadj₁ : (G.corona H).Adj (.inr (x, i)) (.inl x) := SimpleGraph.corona_adj_inr_inl.mpr rfl
  refine le_antisymm ?_ ?_
  · calc
      (G.corona H).dist (.inr (x, i)) (.inr (y, j)) ≤
          (G.corona H).dist (.inr (x, i)) (.inl x) + (G.corona H).dist (.inl x) (.inr (y, j)) :=
        (hG.corona H).dist_triangle
      _ = 1 + (G.dist x y + 1) := by
        rw [SimpleGraph.dist_eq_one_iff_adj.mpr hadj₁, dist_corona_inl_inr H hG x y j]
      _ = G.dist x y + 2 := by omega
  · obtain ⟨p, hp⟩ := (hG.corona H).exists_walk_length_eq_dist (.inr (x, i)) (.inr (y, j))
    obtain ⟨q, hbound, -⟩ := corona_walk_base_bound p
    have hle := hbound hxy
    simp only [coronaFiberPenalty] at hle
    have hd : G.dist x y ≤ q.length := G.dist_le q
    omega

/-- Within a single fiber `{x} × V₂` of `G.corona H` (without requiring `G` to be connected), the
shortest-path distance between `Sum.inr (x, i)` and `Sum.inr (x, j)` equals
`coronaJoinDist H (some i) (some j)`. -/
theorem dist_corona_inr_inr_same {V₁ V₂ : Type*} (G : SimpleGraph V₁) (H : SimpleGraph V₂)
    (x : V₁) (i j : V₂) :
    (G.corona H).dist (.inr (x, i)) (.inr (x, j)) = coronaJoinDist H (some i) (some j) := by
  classical
  rw [coronaJoinDist_some_some]
  by_cases hij : i = j
  · subst hij; simp
  · simp only [hij, ↓reduceIte]
    by_cases hadj : H.Adj i j
    · simp only [hadj, ↓reduceIte]
      exact SimpleGraph.dist_eq_one_iff_adj.mpr (SimpleGraph.corona_adj_inr_inr.mpr ⟨rfl, hadj⟩)
    · simp only [hadj, ↓reduceIte]
      have hne : (Sum.inr (x, i) : V₁ ⊕ (V₁ × V₂)) ≠ Sum.inr (x, j) := by simp [hij]
      have hnadj : ¬ (G.corona H).Adj (.inr (x, i)) (.inr (x, j)) := by simp [hadj]
      have hcomm : ((G.corona H).commonNeighbors (.inr (x, i)) (.inr (x, j))).Nonempty :=
        ⟨.inl x, by simp [SimpleGraph.mem_commonNeighbors]⟩
      rw [SimpleGraph.dist, SimpleGraph.edist_eq_two_iff.mpr ⟨hne, hnadj, hcomm⟩]
      rfl

/-- Explicit `if`-formula for the intra-fiber distance in `G.corona H`. -/
theorem dist_corona_inr_inr_same_ite {V₁ V₂ : Type*} [DecidableEq V₂]
    (G : SimpleGraph V₁) (H : SimpleGraph V₂) [DecidableRel H.Adj] (x : V₁) (i j : V₂) :
    (G.corona H).dist (.inr (x, i)) (.inr (x, j)) =
      if i = j then 0 else if H.Adj i j then 1 else 2 := by
  rw [dist_corona_inr_inr_same, coronaJoinDist_some_some]

/-- Unified shortest-path distance formula on `G.corona H` for a connected base graph `G`,
expressing `(G.corona H).dist u v` in terms of `G.dist` and `coronaJoinDist H` (`K₁ + H`). -/
theorem dist_corona_eq {V₁ V₂ : Type*} [DecidableEq V₁] {G : SimpleGraph V₁} (H : SimpleGraph V₂)
    (hG : G.Connected) (u v : V₁ ⊕ (V₁ × V₂)) :
    (G.corona H).dist u v =
      if coronaBaseVertex u = coronaBaseVertex v then
        coronaJoinDist H (coronaJoinCoord u) (coronaJoinCoord v)
      else
        coronaJoinDist H (coronaJoinCoord u) none +
          G.dist (coronaBaseVertex u) (coronaBaseVertex v) +
          coronaJoinDist H none (coronaJoinCoord v) := by
  rcases u with x | ⟨x, i⟩ <;> rcases v with y | ⟨y, j⟩
  · rw [dist_corona_inl_inl H hG]
    by_cases hxy : x = y
    · subst hxy; simp
    · simp [hxy]
  · rw [dist_corona_inl_inr H hG]
    by_cases hxy : x = y
    · subst hxy; simp
    · simp [hxy]
  · rw [dist_corona_inr_inl H hG]
    by_cases hxy : x = y
    · subst hxy; simp
    · simp [hxy]
  · by_cases hxy : x = y
    · subst hxy
      simp [dist_corona_inr_inr_same]
    · simp only [coronaBaseVertex_inr, coronaJoinCoord_inr, hxy, ↓reduceIte,
        coronaJoinDist_some_none, coronaJoinDist_none_some]
      rw [dist_corona_inr_inr_of_ne H hG hxy]
      omega

/-- First structured block term `D_G ⊗ [[J, J], [J, J]]` in the corona distance matrix
decomposition on `V₁ ⊕ (V₁ × V₂)`. -/
noncomputable def coronaDistTerm1 {V₁ : Type*} (V₂ : Type*) (G : SimpleGraph V₁) :
    Matrix (V₁ ⊕ (V₁ × V₂)) (V₁ ⊕ (V₁ × V₂)) ℝ :=
  Matrix.of fun u v ↦ G.distanceMatrix ℝ (coronaBaseVertex u) (coronaBaseVertex v)

/-- Second structured block term `I_G ⊗ [[0, 0], [0, -2I - A_H]]` in the corona distance matrix
decomposition on `V₁ ⊕ (V₁ × V₂)`. -/
def coronaDistTerm2 (V₁ : Type*) {V₂ : Type*} [DecidableEq V₁] [DecidableEq V₂]
    (H : SimpleGraph V₂) [DecidableRel H.Adj] :
    Matrix (V₁ ⊕ (V₁ × V₂)) (V₁ ⊕ (V₁ × V₂)) ℝ :=
  Matrix.of fun u v ↦ match u, v with
    | .inr (x, i), .inr (y, j) =>
      if x = y then (-2 • (1 : Matrix V₂ V₂ ℝ) - H.adjMatrix ℝ) i j else 0
    | _, _ => 0

/-- Third structured block term `J_G ⊗ [[0, J], [J, 2J]]` in the corona distance matrix
decomposition on `V₁ ⊕ (V₁ × V₂)`. -/
def coronaDistTerm3 (V₁ V₂ : Type*) : Matrix (V₁ ⊕ (V₁ × V₂)) (V₁ ⊕ (V₁ × V₂)) ℝ :=
  Matrix.of fun u v ↦ match u, v with
    | .inl _, .inl _ => 0
    | .inl _, .inr _ => 1
    | .inr _, .inl _ => 1
    | .inr _, .inr _ => 2

/-- Three-term block sum `D_G ⊗ J + I_G ⊗ diag(0, -2I - A_H) + J_G ⊗ [[0, J], [J, 2J]]`
representing `(G.corona H).distanceMatrix ℝ` when `G` is connected. -/
noncomputable def coronaBlockDistMatrix {V₁ V₂ : Type*} [DecidableEq V₁] [DecidableEq V₂]
    (G : SimpleGraph V₁) (H : SimpleGraph V₂) [DecidableRel H.Adj] :
    Matrix (V₁ ⊕ (V₁ × V₂)) (V₁ ⊕ (V₁ × V₂)) ℝ :=
  coronaDistTerm1 V₂ G + coronaDistTerm2 V₁ H + coronaDistTerm3 V₁ V₂

/-- **Block decomposition of the corona distance matrix**: for any connected simple graph `G` and
simple graph `H`, `(G.corona H).distanceMatrix ℝ` equals the three-term structured block sum
`coronaBlockDistMatrix G H`. -/
theorem distanceMatrix_corona_eq_coronaBlockDistMatrix {V₁ V₂ : Type*} [DecidableEq V₁]
    [DecidableEq V₂] {G : SimpleGraph V₁} (H : SimpleGraph V₂) [DecidableRel H.Adj]
    (hG : G.Connected) :
    (G.corona H).distanceMatrix ℝ = coronaBlockDistMatrix G H := by
  ext u v
  simp only [SimpleGraph.distanceMatrix_apply, coronaBlockDistMatrix, Matrix.add_apply,
    coronaDistTerm1, coronaDistTerm2, coronaDistTerm3, Matrix.of_apply]
  rcases u with x | ⟨x, i⟩ <;> rcases v with y | ⟨y, j⟩
  · simp [dist_corona_inl_inl H hG]
  · simp [dist_corona_inl_inr H hG]
  · simp [dist_corona_inr_inl H hG, add_comm]
  · simp only [coronaBaseVertex_inr]
    by_cases hxy : x = y
    · subst hxy
      rw [dist_corona_inr_inr_same_ite G H x i j]
      simp only [SimpleGraph.dist_self, Nat.cast_zero, ↓reduceIte, zero_add, Matrix.sub_apply,
        Matrix.smul_apply, Matrix.one_apply, SimpleGraph.adjMatrix_apply]
      by_cases hij : i = j
      · subst hij; simp
      · by_cases hadj : H.Adj i j
        · simp [hij, hadj]; norm_num
        · simp [hij, hadj]
    · simp only [hxy, ↓reduceIte, add_zero, dist_corona_inr_inr_of_ne H hG hxy, Nat.cast_add,
        Nat.cast_ofNat]

end CoronaDistances

/-! ### 3. Coordinate Decomposition and Reduced QEC Lagrange System -/

section CoronaLagrangeSystem

/-- Reassembly of a base component `ξ₀ : V₁ → ℝ` and fiber family `ξ : V₂ → V₁ → ℝ` into a
function `coronaVec ξ₀ ξ : V₁ ⊕ (V₁ × V₂) → ℝ` on the vertex set of `G.corona H`, corresponding to
`f = ξ_o ⊗ [1, 0]ᵀ + ∑_{i ∈ V₂} ξ_i ⊗ [0, e_i]ᵀ`. -/
def coronaVec {V₁ V₂ : Type*} (ξ₀ : V₁ → ℝ) (ξ : V₂ → V₁ → ℝ) : V₁ ⊕ (V₁ × V₂) → ℝ :=
  Sum.elim ξ₀ (fun p ↦ ξ p.2 p.1)

@[simp, grind =]
theorem coronaVec_inl {V₁ V₂ : Type*} (ξ₀ : V₁ → ℝ) (ξ : V₂ → V₁ → ℝ) (x : V₁) :
    coronaVec ξ₀ ξ (.inl x) = ξ₀ x := rfl

@[simp, grind =]
theorem coronaVec_inr {V₁ V₂ : Type*} (ξ₀ : V₁ → ℝ) (ξ : V₂ → V₁ → ℝ) (x : V₁) (i : V₂) :
    coronaVec ξ₀ ξ (.inr (x, i)) = ξ i x := rfl

/-- Base coordinate projection `ξ_o : V₁ → ℝ` of `f : V₁ ⊕ (V₁ × V₂) → ℝ`. -/
def coronaBase {V₁ V₂ : Type*} (f : V₁ ⊕ (V₁ × V₂) → ℝ) : V₁ → ℝ :=
  fun x ↦ f (.inl x)

/-- Fiber coordinate family `ξ : V₂ → V₁ → ℝ` (`i ↦ x ↦ f (.inr (x, i))`) of
`f : V₁ ⊕ (V₁ × V₂) → ℝ`. -/
def coronaFiber {V₁ V₂ : Type*} (f : V₁ ⊕ (V₁ × V₂) → ℝ) : V₂ → V₁ → ℝ :=
  fun i x ↦ f (.inr (x, i))

@[simp, grind =]
theorem coronaBase_coronaVec {V₁ V₂ : Type*} (ξ₀ : V₁ → ℝ) (ξ : V₂ → V₁ → ℝ) :
    coronaBase (coronaVec ξ₀ ξ) = ξ₀ := rfl

@[simp, grind =]
theorem coronaFiber_coronaVec {V₁ V₂ : Type*} (ξ₀ : V₁ → ℝ) (ξ : V₂ → V₁ → ℝ) :
    coronaFiber (coronaVec ξ₀ ξ) = ξ := rfl

@[simp, grind =]
theorem coronaVec_coronaBase_coronaFiber {V₁ V₂ : Type*} (f : V₁ ⊕ (V₁ × V₂) → ℝ) :
    coronaVec (coronaBase f) (coronaFiber f) = f := by
  ext (x | ⟨x, i⟩) <;> rfl

/-- Canonical equivalence between `(V₁ → ℝ) × (V₂ → V₁ → ℝ)` and `V₁ ⊕ (V₁ × V₂) → ℝ` via
`coronaVec`, `coronaBase`, and `coronaFiber`. -/
def coronaEquiv (V₁ V₂ : Type*) : ((V₁ → ℝ) × (V₂ → V₁ → ℝ)) ≃ (V₁ ⊕ (V₁ × V₂) → ℝ) where
  toFun p := coronaVec p.1 p.2
  invFun f := (coronaBase f, coronaFiber f)
  left_inv _ := rfl
  right_inv := coronaVec_coronaBase_coronaFiber

/-- Coordinate sum formula for `coronaVec ξ₀ ξ` (`⟨1, f⟩ = ⟨1, ξ_o⟩ + ∑_{i ∈ V₂} ⟨1, ξ_i⟩`). -/
theorem sum_coronaVec {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂] (ξ₀ : V₁ → ℝ)
    (ξ : V₂ → V₁ → ℝ) :
    (∑ u : V₁ ⊕ (V₁ × V₂), coronaVec ξ₀ ξ u) =
      (∑ x : V₁, ξ₀ x) + ∑ i : V₂, ∑ x : V₁, ξ i x := by
  rw [Fintype.sum_sum_type, Fintype.sum_prod_type_right]
  rfl

/-- Squared `ℓ²`-norm formula for `coronaVec ξ₀ ξ`
(`⟨f, f⟩ = ⟨ξ_o, ξ_o⟩ + ∑_{i ∈ V₂} ⟨ξ_i, ξ_i⟩`). -/
theorem sum_sq_coronaVec {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂] (ξ₀ : V₁ → ℝ)
    (ξ : V₂ → V₁ → ℝ) :
    (∑ u : V₁ ⊕ (V₁ × V₂), (coronaVec ξ₀ ξ u) ^ 2) =
      (∑ x : V₁, ξ₀ x ^ 2) + ∑ i : V₂, ∑ x : V₁, (ξ i x) ^ 2 := by
  rw [Fintype.sum_sum_type, Fintype.sum_prod_type_right]
  rfl

/-- Membership characterization of `coronaVec ξ₀ ξ` in `SimpleGraph.qecSphere`. -/
theorem mem_qecSphere_coronaVec_iff {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂] (ξ₀ : V₁ → ℝ)
    (ξ : V₂ → V₁ → ℝ) :
    coronaVec ξ₀ ξ ∈ SimpleGraph.qecSphere (V₁ ⊕ (V₁ × V₂)) ↔
      (∑ x : V₁, ξ₀ x ^ 2) + (∑ i : V₂, ∑ x : V₁, (ξ i x) ^ 2) = 1 ∧
        (∑ x : V₁, ξ₀ x) + (∑ i : V₂, ∑ x : V₁, ξ i x) = 0 := by
  rw [SimpleGraph.mem_qecSphere_iff, sum_sq_coronaVec, sum_coronaVec]

/-- Base-coordinate action of `(G.corona H).distanceMatrix ℝ` on `coronaVec ξ₀ ξ`: for `G`
connected, `(D (coronaVec ξ₀ ξ)) (.inl x) = (D_G ξ₀) x + ∑_{i ∈ V₂} ((D_G ξ_i) x + ∑_y ξ_i y)`. -/
theorem distanceMatrix_corona_mulVec_inl {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    {G : SimpleGraph V₁} (H : SimpleGraph V₂) (hG : G.Connected) (ξ₀ : V₁ → ℝ)
    (ξ : V₂ → V₁ → ℝ) (x : V₁) :
    (((G.corona H).distanceMatrix ℝ) *ᵥ coronaVec ξ₀ ξ) (.inl x) =
      ((G.distanceMatrix ℝ) *ᵥ ξ₀) x +
        ∑ i : V₂, (((G.distanceMatrix ℝ) *ᵥ (ξ i)) x + ∑ y : V₁, ξ i y) := by
  rw [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fintype.sum_prod_type_right]
  simp only [SimpleGraph.distanceMatrix_apply, coronaVec_inl, coronaVec_inr,
    dist_corona_inl_inl H hG, dist_corona_inl_inr H hG, Nat.cast_add, Nat.cast_one]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Matrix.mulVec, dotProduct, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun y _ ↦ by simp [add_mul]

/-- Fiber-coordinate action of `(G.corona H).distanceMatrix ℝ` on `coronaVec ξ₀ ξ`: for `G`
connected, `(D (coronaVec ξ₀ ξ)) (.inr (x, i))` expands as `(D_G ξ₀) x + ∑_y ξ₀ y +
∑_j (D_G ξ_j) x + ∑_j 2 (∑_y ξ_j y) - 2 ξ_i x - ∑_j [H.Adj i j] ξ_j x`. -/
theorem distanceMatrix_corona_mulVec_inr {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    {G : SimpleGraph V₁} (H : SimpleGraph V₂) (hG : G.Connected) (ξ₀ : V₁ → ℝ)
    (ξ : V₂ → V₁ → ℝ) (x : V₁) (i : V₂) :
    (((G.corona H).distanceMatrix ℝ) *ᵥ coronaVec ξ₀ ξ) (.inr (x, i)) = by
      classical
      exact ((G.distanceMatrix ℝ) *ᵥ ξ₀) x + (∑ y : V₁, ξ₀ y) +
        (∑ j : V₂, ((G.distanceMatrix ℝ) *ᵥ (ξ j)) x) +
        (∑ j : V₂, 2 * ∑ y : V₁, ξ j y) -
        (2 * ξ i x + ∑ j : V₂, (if H.Adj i j then (1 : ℝ) else 0) * ξ j x) := by
  classical
  rw [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fintype.sum_prod_type_right]
  have hbase : (∑ y : V₁, (G.corona H).distanceMatrix ℝ (.inr (x, i)) (.inl y) * ξ₀ y) =
      ((G.distanceMatrix ℝ) *ᵥ ξ₀) x + ∑ y : V₁, ξ₀ y := by
    rw [Matrix.mulVec, dotProduct, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    simp only [SimpleGraph.distanceMatrix_apply, dist_corona_inr_inl H hG, Nat.cast_add,
      Nat.cast_one]
    ring
  have hfib : ∀ j : V₂,
      (∑ y : V₁, (G.corona H).distanceMatrix ℝ (.inr (x, i)) (.inr (y, j)) * ξ j y) =
        ((G.distanceMatrix ℝ) *ᵥ (ξ j)) x + 2 * (∑ y : V₁, ξ j y) -
          (if i = j then 2 * ξ j x else if H.Adj i j then ξ j x else 0) := fun j ↦ by
    have hterm : ∀ y : V₁,
        (G.corona H).distanceMatrix ℝ (.inr (x, i)) (.inr (y, j)) * ξ j y =
          ((G.dist x y : ℝ) * ξ j y + 2 * ξ j y) -
            if y = x then (if i = j then 2 * ξ j y else if H.Adj i j then ξ j y else 0) else 0 := by
      intro y
      by_cases hyx : y = x
      · subst hyx
        rw [SimpleGraph.distanceMatrix_apply, dist_corona_inr_inr_same_ite G H y i j]
        simp only [SimpleGraph.dist_self, Nat.cast_zero, zero_mul, zero_add, ↓reduceIte]
        by_cases hij : i = j
        · simp [hij]
        · by_cases hadj : H.Adj i j
          · simp [hij, hadj]; ring
          · simp [hij, hadj]
      · simp only [SimpleGraph.distanceMatrix_apply, dist_corona_inr_inr_of_ne H hG (Ne.symm hyx),
          hyx, ↓reduceIte, sub_zero, Nat.cast_add, Nat.cast_ofNat]
        ring
    simp_rw [hterm]
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
      Finset.sum_ite_eq' Finset.univ x]
    simp [Matrix.mulVec, dotProduct]
  simp only [coronaVec_inl, coronaVec_inr]
  rw [hbase]
  simp_rw [hfib]
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib]
  have hdiag : (∑ j : V₂, if i = j then 2 * ξ j x else if H.Adj i j then ξ j x else 0) =
      2 * ξ i x + ∑ j : V₂, (if H.Adj i j then (1 : ℝ) else 0) * ξ j x := by
    have hsplit : ∀ j : V₂,
        (if i = j then 2 * ξ j x else if H.Adj i j then ξ j x else 0) =
          (if i = j then 2 * ξ j x else 0) +
            (if H.Adj i j then (1 : ℝ) else 0) * ξ j x := fun j ↦ by
      by_cases hij : i = j
      · subst hij; simp
      · by_cases hadj : H.Adj i j <;> simp [hij, hadj]
    simp_rw [hsplit]
    rw [Finset.sum_add_distrib, Finset.sum_ite_eq Finset.univ i]
    simp
  rw [hdiag]
  ring

/-- Equivalence between `(D - λ) f = (μ / 2) 1` on `f = coronaVec ξ₀ ξ` and the pair of unreduced
base and fiber coordinate equations. -/
theorem corona_lagrange_main_eq_iff {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    {G : SimpleGraph V₁} (H : SimpleGraph V₂) (hG : G.Connected) (ξ₀ : V₁ → ℝ)
    (ξ : V₂ → V₁ → ℝ) (lam mu : ℝ) :
    ((G.corona H).distanceMatrix ℝ *ᵥ coronaVec ξ₀ ξ - lam • coronaVec ξ₀ ξ = (mu / 2) • 1) ↔
      by
        classical
        exact ((G.distanceMatrix ℝ) *ᵥ ξ₀ - lam • ξ₀ +
            ∑ i : V₂, ((G.distanceMatrix ℝ) *ᵥ (ξ i) + (∑ y : V₁, ξ i y) • (1 : V₁ → ℝ)) =
            (mu / 2) • 1) ∧
          ∀ i : V₂,
            (G.distanceMatrix ℝ) *ᵥ ξ₀ + (∑ y : V₁, ξ₀ y) • (1 : V₁ → ℝ) +
              (∑ j : V₂, (G.distanceMatrix ℝ) *ᵥ (ξ j)) +
              (∑ j : V₂, (2 * ∑ y : V₁, ξ j y) • (1 : V₁ → ℝ)) -
              ((2 + lam) • ξ i + ∑ j : V₂, (if H.Adj i j then (1 : ℝ) else 0) • ξ j) =
              (mu / 2) • 1 := by
  classical
  refine ⟨fun h ↦ ⟨?_, fun i ↦ ?_⟩, fun ⟨h1, h2⟩ ↦ ?_⟩
  · ext x
    have hx := congrFun h (.inl x)
    simp only [Pi.sub_apply, Pi.smul_apply, Pi.one_apply, coronaVec_inl, smul_eq_mul, mul_one,
      distanceMatrix_corona_mulVec_inl H hG] at hx
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.one_apply, Finset.sum_apply,
      smul_eq_mul, mul_one]
    linarith
  · ext x
    have hx := congrFun h (.inr (x, i))
    simp only [Pi.sub_apply, Pi.smul_apply, Pi.one_apply, coronaVec_inr, smul_eq_mul, mul_one,
      distanceMatrix_corona_mulVec_inr H hG] at hx
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.one_apply, Finset.sum_apply,
      smul_eq_mul, mul_one]
    linarith
  · ext (x | ⟨x, i⟩)
    · have hx := congrFun h1 x
      simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.one_apply, Finset.sum_apply,
        smul_eq_mul, mul_one] at hx
      simp only [Pi.sub_apply, Pi.smul_apply, Pi.one_apply, coronaVec_inl, smul_eq_mul, mul_one,
        distanceMatrix_corona_mulVec_inl H hG]
      linarith
    · have hx := congrFun (h2 i) x
      simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.one_apply, Finset.sum_apply,
        smul_eq_mul, mul_one] at hx
      simp only [Pi.sub_apply, Pi.smul_apply, Pi.one_apply, coronaVec_inr, smul_eq_mul, mul_one,
        distanceMatrix_corona_mulVec_inr H hG]
      linarith

/-- The **reduced QEC Lagrange system** for `G.corona H` in coordinates `(ξ₀, ξ, lam, mu)`:
- Base equation: `(D_G - J_G - λ) ξ₀ + ∑_{i ∈ V₂} D_G ξ_i = (μ / 2) 1`
- Fiber equation: `∀ i ∈ V₂, λ ξ₀ = (2 + λ) ξ_i + ∑_{j ∈ V₂} [H.Adj i j] ξ_j`
- Zero-sum constraint: `(∑_x ξ₀ x) + ∑_{i ∈ V₂} ∑_x ξ_i x = 0`
- Unit-norm constraint: `(∑_x ξ₀ x ^ 2) + ∑_{i ∈ V₂} ∑_x (ξ_i x) ^ 2 = 1`. -/
def IsCoronaReducedLagrange {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂] (G : SimpleGraph V₁)
    (H : SimpleGraph V₂) (ξ₀ : V₁ → ℝ) (ξ : V₂ → V₁ → ℝ) (lam mu : ℝ) : Prop := by
  classical
  exact
    ((G.distanceMatrix ℝ) *ᵥ ξ₀ - (∑ x : V₁, ξ₀ x) • (1 : V₁ → ℝ) - lam • ξ₀ +
        ∑ i : V₂, (G.distanceMatrix ℝ) *ᵥ (ξ i) = (mu / 2) • 1) ∧
    (∀ i : V₂, lam • ξ₀ =
        (2 + lam) • ξ i + ∑ j : V₂, (if H.Adj i j then (1 : ℝ) else 0) • ξ j) ∧
    ((∑ x : V₁, ξ₀ x) + ∑ i : V₂, ∑ x : V₁, ξ i x = 0) ∧
    ((∑ x : V₁, ξ₀ x ^ 2) + ∑ i : V₂, ∑ x : V₁, (ξ i x) ^ 2 = 1)

/-- Definitional unfolding of `IsCoronaReducedLagrange` with `[DecidableRel H.Adj]`. -/
theorem isCoronaReducedLagrange_def {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    (G : SimpleGraph V₁) (H : SimpleGraph V₂) [DecidableRel H.Adj]
    (ξ₀ : V₁ → ℝ) (ξ : V₂ → V₁ → ℝ) (lam mu : ℝ) :
    IsCoronaReducedLagrange G H ξ₀ ξ lam mu =
      (((G.distanceMatrix ℝ) *ᵥ ξ₀ - (∑ x : V₁, ξ₀ x) • (1 : V₁ → ℝ) - lam • ξ₀ +
          ∑ i : V₂, (G.distanceMatrix ℝ) *ᵥ (ξ i) = (mu / 2) • 1) ∧
      (∀ i : V₂, lam • ξ₀ =
          (2 + lam) • ξ i + ∑ j : V₂, (if H.Adj i j then (1 : ℝ) else 0) • ξ j) ∧
      ((∑ x : V₁, ξ₀ x) + ∑ i : V₂, ∑ x : V₁, ξ i x = 0) ∧
      ((∑ x : V₁, ξ₀ x ^ 2) + ∑ i : V₂, ∑ x : V₁, (ξ i x) ^ 2 = 1)) := by
  unfold IsCoronaReducedLagrange
  apply propext
  refine and_congr_right' (and_congr_left' (forall_congr' fun i ↦ ?_))
  have hsum : (∑ j : V₂, (@ite ℝ (H.Adj i j) (Classical.propDecidable _) 1 0) • ξ j) =
      ∑ j : V₂, (@ite ℝ (H.Adj i j) inferInstance 1 0) • ξ j := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hij : H.Adj i j <;> simp [hij]
  rw [hsum]

@[simp, grind =]
theorem isCoronaReducedLagrange_iff {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    {G : SimpleGraph V₁} {H : SimpleGraph V₂} [DecidableRel H.Adj]
    {ξ₀ : V₁ → ℝ} {ξ : V₂ → V₁ → ℝ} {lam mu : ℝ} :
    IsCoronaReducedLagrange G H ξ₀ ξ lam mu ↔
      ((G.distanceMatrix ℝ) *ᵥ ξ₀ - (∑ x : V₁, ξ₀ x) • (1 : V₁ → ℝ) - lam • ξ₀ +
          ∑ i : V₂, (G.distanceMatrix ℝ) *ᵥ (ξ i) = (mu / 2) • 1) ∧
      (∀ i : V₂, lam • ξ₀ =
          (2 + lam) • ξ i + ∑ j : V₂, (if H.Adj i j then (1 : ℝ) else 0) • ξ j) ∧
      ((∑ x : V₁, ξ₀ x) + ∑ i : V₂, ∑ x : V₁, ξ i x = 0) ∧
      ((∑ x : V₁, ξ₀ x ^ 2) + ∑ i : V₂, ∑ x : V₁, (ξ i x) ^ 2 = 1) := by
  rw [isCoronaReducedLagrange_def]

/-- Matrix reformulation of the reduced fiber equation using `H.adjMatrix ℝ + (2 + lam) • 1`: for
each base vertex `x : V₁`,
`((H.adjMatrix ℝ + (2 + lam) • 1) *ᵥ (fun j ↦ ξ j x)) = (lam * ξ₀ x) • 1`. -/
theorem isCoronaReducedLagrange_eq12_iff_adjMatrix {V₁ V₂ : Type*} [Fintype V₂] [DecidableEq V₂]
    (H : SimpleGraph V₂) [DecidableRel H.Adj] (ξ₀ : V₁ → ℝ) (ξ : V₂ → V₁ → ℝ) (lam : ℝ) :
    (∀ i : V₂, lam • ξ₀ =
        (2 + lam) • ξ i + ∑ j : V₂, (if H.Adj i j then (1 : ℝ) else 0) • ξ j) ↔
      ∀ x : V₁, (H.adjMatrix ℝ + (2 + lam) • (1 : Matrix V₂ V₂ ℝ)) *ᵥ (fun j ↦ ξ j x) =
        (lam * ξ₀ x) • (1 : V₂ → ℝ) := by
  refine ⟨fun h x ↦ ?_, fun h i ↦ ?_⟩
  · ext i
    have hi := congrFun (h i) x
    simp only [Pi.add_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul] at hi
    rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
    simp only [Pi.add_apply, Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one, Matrix.mulVec,
      dotProduct, SimpleGraph.adjMatrix_apply]
    linarith
  · ext x
    have hx := congrFun (h x) i
    rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec] at hx
    simp only [Pi.add_apply, Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one, Matrix.mulVec,
      dotProduct, SimpleGraph.adjMatrix_apply] at hx
    simp only [Pi.add_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
    linarith

/-- **Equivalence between ambient and reduced QEC Lagrange systems**: for any connected finite
graph `G` and finite graph `H`, `(coronaVec ξ₀ ξ, lam, mu)` is a QEC Lagrange stationary solution
for `G.corona H` if and only if `IsCoronaReducedLagrange G H ξ₀ ξ lam mu` holds. -/
theorem isQECLagrangeSolution_coronaVec_iff {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    {G : SimpleGraph V₁} (H : SimpleGraph V₂) (hG : G.Connected) (ξ₀ : V₁ → ℝ)
    (ξ : V₂ → V₁ → ℝ) (lam mu : ℝ) :
    (G.corona H).IsQECLagrangeSolution (coronaVec ξ₀ ξ) lam mu ↔
      IsCoronaReducedLagrange G H ξ₀ ξ lam mu := by
  classical
  rw [SimpleGraph.isQECLagrangeSolution_iff_mulVec, corona_lagrange_main_eq_iff H hG,
    sum_coronaVec, sum_sq_coronaVec, isCoronaReducedLagrange_iff]
  have hsum_eq : ∀ h13 : (∑ x : V₁, ξ₀ x) + (∑ i : V₂, ∑ x : V₁, ξ i x) = 0,
      (∑ i : V₂, ∑ y : V₁, ξ i y) = -∑ x : V₁, ξ₀ x := fun h13 ↦ by linarith
  refine ⟨fun ⟨⟨h01, h02⟩, h13, h14⟩ ↦ ⟨?_, fun i ↦ ?_, h13, h14⟩,
    fun ⟨h11, h12, h13, h14⟩ ↦ ⟨⟨?_, fun i ↦ ?_⟩, h13, h14⟩⟩
  · ext x
    have hx := congrFun h01 x
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.one_apply, Finset.sum_apply,
      smul_eq_mul, mul_one, Finset.sum_add_distrib, hsum_eq h13] at hx ⊢
    linarith
  · ext x
    have hx1 := congrFun h01 x
    have hx2 := congrFun (h02 i) x
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.one_apply, Finset.sum_apply,
      smul_eq_mul, mul_one, Finset.sum_add_distrib, ← Finset.mul_sum, hsum_eq h13] at hx1 hx2 ⊢
    linarith
  · ext x
    have hx11 := congrFun h11 x
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.one_apply, Finset.sum_apply,
      smul_eq_mul, mul_one, Finset.sum_add_distrib, hsum_eq h13] at hx11 ⊢
    linarith
  · ext x
    have hx11 := congrFun h11 x
    have hx12 := congrFun (h12 i) x
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.one_apply, Finset.sum_apply,
      smul_eq_mul, mul_one, ← Finset.mul_sum, hsum_eq h13] at hx11 hx12 ⊢
    linarith

/-- Characterization of the QEC Lagrange multiplier spectrum `(G.corona H).qecLagrangeSpectrum`
via the reduced coordinate system `IsCoronaReducedLagrange G H`. -/
theorem mem_qecLagrangeSpectrum_corona_iff {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    {G : SimpleGraph V₁} (H : SimpleGraph V₂) (hG : G.Connected) {lam : ℝ} :
    lam ∈ (G.corona H).qecLagrangeSpectrum ↔
      ∃ (ξ₀ : V₁ → ℝ) (ξ : V₂ → V₁ → ℝ) (mu : ℝ), IsCoronaReducedLagrange G H ξ₀ ξ lam mu := by
  rw [SimpleGraph.mem_qecLagrangeSpectrum_iff]
  refine ⟨?_, fun ⟨ξ₀, ξ, mu, hred⟩ ↦
    ⟨coronaVec ξ₀ ξ, mu, (isQECLagrangeSolution_coronaVec_iff H hG ξ₀ ξ lam mu).mpr hred⟩⟩
  rintro ⟨f, mu, hsol⟩
  refine ⟨coronaBase f, coronaFiber f, mu, ?_⟩
  rw [← isQECLagrangeSolution_coronaVec_iff H hG, coronaVec_coronaBase_coronaFiber]
  exact hsol

/-- **`μ = 0` distance-eigenvector specialization**: for a connected finite graph `G`, `coronaVec
ξ₀ ξ` is an eigenvector of `(G.corona H).distanceMatrix ℝ` with eigenvalue `lam` lying in
`SimpleGraph.qecSphere (V₁ ⊕ (V₁ × V₂))` if and only if `IsCoronaReducedLagrange G H ξ₀ ξ lam 0`
holds. -/
theorem corona_distanceMatrix_eigenvector_qecSphere_iff {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    {G : SimpleGraph V₁} (H : SimpleGraph V₂) (hG : G.Connected) (ξ₀ : V₁ → ℝ)
    (ξ : V₂ → V₁ → ℝ) (lam : ℝ) :
    ((G.corona H).distanceMatrix ℝ *ᵥ coronaVec ξ₀ ξ = lam • coronaVec ξ₀ ξ ∧
        coronaVec ξ₀ ξ ∈ SimpleGraph.qecSphere (V₁ ⊕ (V₁ × V₂))) ↔
      IsCoronaReducedLagrange G H ξ₀ ξ lam 0 := by
  rw [← isQECLagrangeSolution_coronaVec_iff H hG ξ₀ ξ lam 0,
    SimpleGraph.isQECLagrangeSolution_iff_mulVec, SimpleGraph.mem_qecSphere_iff]
  simp only [zero_div, zero_smul, sub_eq_zero]
  tauto

end CoronaLagrangeSystem

end Papers.arxiv_2603_14962
