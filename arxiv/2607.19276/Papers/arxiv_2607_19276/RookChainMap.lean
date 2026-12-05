module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hehui Wu, Ningyuan Yang, "A Chain-Level
   Borsuk--Ulam Obstruction Proof of Norine's Antipodal-Coloring Conjecture", arXiv:2607.19276v1
   (arXiv:2607.19276, https://arxiv.org/abs/2607.19276). Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.CubicalComplex.Freudenthal.Triangulation
public import Papers.arxiv_2607_19276.RadialChains

/-!
# The Rook Polyhedral Chain Map

This module formalizes Section 5.4 (together with the dimension and source-complex setup from
Sections 4 and 5) of `arXiv:2607.19276v1` under standard Lean axioms, constructing the
equivariant, augmentation-preserving chain map from the cellular chain complex of the cubical
boundary $\partial_{\mathrm{top}} I^K$ to the subdivision-invariant spherical polyhedral chain
complex of the root sphere $S(W_K)$ induced by a diagonal rook labeling $q : V(Q_K) \to \Omega_K$:

1. **Dimension and top-degree vanishing on $W_K$** (`finrank_zeroSumHyperplane`,
   `isEmpty_sphericalPolytope_zeroSumHyperplane`,
   `subsingleton_sphericalPolyChain_zeroSumHyperplane`): $\dim_{\mathbb{R}} W_K = K - 1$ for
   $K \ge 1$, so $C_j^{\mathrm{poly}}(S(W_K); \mathbb{F}_2) = 0$ for all $j > K - 2$ when
   $K \ge 2$.
2. **Cubical boundary source complex $\partial_{\mathrm{top}} I^K$** (`cubeBoundaryTop`,
   `cubeBoundaryAugComplex`, `range_aug_cubeBoundaryAugComplex`,
   `ker_aug_cubeBoundaryAugComplex`, `ker_d_cubeBoundaryAugComplex`,
   `nontrivial_cubicalChain_cubeBoundaryTop_of_lt`,
   `subsingleton_cubicalChain_cubeBoundaryTop_of_le`): bundled augmented $\mathbb{F}_2$-chain
   complex with antipodal involution, vanishing in degrees $j \ge K$, nontriviality in degrees
   $j < K$, and acyclicity below the top degree $K - 1$.
3. **Canonical simplex vertex enumeration, rook simplicial map $\rho_j$, and composite
   $\Theta_j = \rho_j \circ \mathfrak{F}_j$** (`simplexVertex`, `rookSimplexRoots`,
   `rookSimplexEval`, `rookSimplicialMap`, `rookPolyMap`): strict monotonicity, vertex deletion
   and antipodal compatibility of `simplexVertex`, permutation invariance of `rookSimplexEval`,
   and the linear chain maps $\rho_j$ and $\Theta_j$.
4. **Boundary identities on maximal Freudenthal simplices and cubical faces**
   (`polyBoundary_rookSimplexEval`, `polyBoundary_rookSimplexEval_of_dimCell`,
   `polyBoundary_rookPolyMap_single`, `polyBoundary_comp_rookPolyMap`): proof that
   $\partial_j^{\mathrm{poly}} \rho_j(\sigma) = \rho_{j-1}(\partial_j^{\mathrm{simp}} \sigma)$ on
   every maximal Freudenthal simplex $\sigma$ of a cubical face via the rook-gallery rank bound,
   and deduction of $\partial_j^{\mathrm{poly}} \Theta_j = \Theta_{j-1} \partial_j^{\mathrm{cell}}$.
5. **Bundled equivariant augmentation-preserving chain map** (`polyAug_comp_rookPolyMap`,
   `rookPolyMap_comp_antipodeChainMap`, `rookAugComplexHom`): preservation of the augmentation,
   intertwining of the cubical and spherical antipodal involutions, and assembly into
   `AlgebraicTopology.ZModTwoAugComplexHom`.

## Main declarations

* `Papers.arxiv_2607_19276.finrank_zeroSumHyperplane`,
  `Papers.arxiv_2607_19276.isEmpty_sphericalPolytope_zeroSumHyperplane`,
  `Papers.arxiv_2607_19276.subsingleton_sphericalPolyChain_zeroSumHyperplane`
* `Papers.arxiv_2607_19276.cubeBoundaryTop`,
  `Papers.arxiv_2607_19276.cubeBoundaryAugComplex`,
  `Papers.arxiv_2607_19276.range_aug_cubeBoundaryAugComplex`,
  `Papers.arxiv_2607_19276.ker_aug_cubeBoundaryAugComplex`,
  `Papers.arxiv_2607_19276.ker_d_cubeBoundaryAugComplex`,
  `Papers.arxiv_2607_19276.nontrivial_cubicalChain_cubeBoundaryTop_of_lt`,
  `Papers.arxiv_2607_19276.subsingleton_cubicalChain_cubeBoundaryTop_of_le`
* `Papers.arxiv_2607_19276.simplexVertex`,
  `Papers.arxiv_2607_19276.simplexVertex_eraseVertex`,
  `Papers.arxiv_2607_19276.simplexVertex_orderComplexAntipodeSimplex`,
  `Papers.arxiv_2607_19276.rookSimplexRoots`,
  `Papers.arxiv_2607_19276.rookSimplexEval`,
  `Papers.arxiv_2607_19276.rookSimplicialMap`,
  `Papers.arxiv_2607_19276.rookPolyMap`
* `Papers.arxiv_2607_19276.polyBoundary_rookSimplexEval`,
  `Papers.arxiv_2607_19276.polyBoundary_rookPolyMap_single`,
  `Papers.arxiv_2607_19276.polyBoundary_comp_rookPolyMap`
* `Papers.arxiv_2607_19276.polyAug_comp_rookSimplicialMap`,
  `Papers.arxiv_2607_19276.polyAug_comp_rookPolyMap`,
  `Papers.arxiv_2607_19276.rookSimplicialMap_comp_orderComplexAntipodeMap`,
  `Papers.arxiv_2607_19276.rookPolyMap_comp_antipodeChainMap`,
  `Papers.arxiv_2607_19276.rookAugComplexHom`

## Source correspondence

* `hypercube_coloring_topological.tex` (`arXiv:2607.19276v1`),
  Sections 4 & 5.4:
  * Target sphere $S(W_K)$ dimension and vanishing above $d = K - 2$ (Section 4, L465–476;
    Section 5.4, L1560–1564): `Papers.arxiv_2607_19276.finrank_zeroSumHyperplane`,
    `Papers.arxiv_2607_19276.subsingleton_sphericalPolyChain_zeroSumHyperplane`.
  * Source cubical boundary complex $\partial_{\mathrm{top}} I^K$ and exactness below degree
    $K - 1$ (Section 3, L461; Section 5.4, L1605–1621):
    `Papers.arxiv_2607_19276.cubeBoundaryTop`,
    `Papers.arxiv_2607_19276.cubeBoundaryAugComplex`,
    `Papers.arxiv_2607_19276.range_aug_cubeBoundaryAugComplex`,
    `Papers.arxiv_2607_19276.ker_aug_cubeBoundaryAugComplex`,
    `Papers.arxiv_2607_19276.ker_d_cubeBoundaryAugComplex`.
  * :
    `Papers.arxiv_2607_19276.rookSimplexRoots`,
    `Papers.arxiv_2607_19276.rookSimplexEval`,
    `Papers.arxiv_2607_19276.rookSimplicialMap`,
    `Papers.arxiv_2607_19276.rookPolyMap`.
  * , , :
    `Papers.arxiv_2607_19276.polyBoundary_rookSimplexEval`,
    `Papers.arxiv_2607_19276.polyBoundary_rookSimplexEval_of_dimCell`,
    `Papers.arxiv_2607_19276.polyBoundary_rookPolyMap_single`,
    `Papers.arxiv_2607_19276.polyBoundary_comp_rookPolyMap`.
  * :
    `Papers.arxiv_2607_19276.polyAug_comp_rookSimplicialMap`,
    `Papers.arxiv_2607_19276.polyAug_comp_rookPolyMap`,
    `Papers.arxiv_2607_19276.rookSimplicialMap_comp_orderComplexAntipodeMap`,
    `Papers.arxiv_2607_19276.rookPolyMap_comp_antipodeChainMap`,
    `Papers.arxiv_2607_19276.rookAugComplexHom`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2607_19276

open SimpleGraph EuclideanSpace Convex CubicalComplex PreAbstractSimplicialComplex
  AlgebraicTopology

/-! ### 1. Target Sphere Dimension and Top-Degree Vanishing -/

section ZeroSumHyperplaneDim

private def coordSumLinearMap (K : ℕ) : EuclideanSpace ℝ (Fin K) →ₗ[ℝ] ℝ where
  toFun z := ∑ i : Fin K, z i
  map_add' x y := by simp [Finset.sum_add_distrib]
  map_smul' c x := by simp [Finset.mul_sum]

private lemma zeroSumHyperplane_eq_ker_coordSumLinearMap (K : ℕ) :
    zeroSumHyperplane K = LinearMap.ker (coordSumLinearMap K) := by
  ext z; rw [mem_zeroSumHyperplane_iff, LinearMap.mem_ker]; rfl

/-- For `1 ≤ K`, the zero-sum hyperplane `EuclideanSpace.zeroSumHyperplane K` in
`EuclideanSpace ℝ (Fin K)` has real dimension `K - 1`. -/
theorem finrank_zeroSumHyperplane {K : ℕ} (hK : 1 ≤ K) :
    Module.finrank ℝ (zeroSumHyperplane K) = K - 1 := by
  have hne : coordSumLinearMap K ≠ 0 := fun h0 ↦ by
    have h1 := LinearMap.congr_fun h0 (EuclideanSpace.single ⟨0, hK⟩ (1 : ℝ))
    simp [coordSumLinearMap, EuclideanSpace.single, PiLp.single_apply] at h1
  have hrk := Module.Dual.finrank_ker_add_one_of_ne_zero hne
  rw [← zeroSumHyperplane_eq_ker_coordSumLinearMap K, finrank_euclideanSpace_fin] at hrk
  omega

/-- For `2 ≤ K` and `K - 2 < j`, there are no spherical `j`-polytopes in
`EuclideanSpace.zeroSumHyperplane K`. -/
theorem isEmpty_sphericalPolytope_zeroSumHyperplane {K j : ℕ} (hK : 2 ≤ K) (hj : K - 2 < j) :
    IsEmpty (SphericalPolytope (zeroSumHyperplane K) j) := by
  apply isEmpty_sphericalPolytope_of_finrank_le
  rw [finrank_zeroSumHyperplane (by omega)]; omega

/-- For `2 ≤ K` and `K - 2 < j`, the spherical polyhedral chain module
`SphericalPolyChain (zeroSumHyperplane K) j` is trivial. -/
theorem subsingleton_sphericalPolyChain_zeroSumHyperplane {K j : ℕ} (hK : 2 ≤ K)
    (hj : K - 2 < j) : Subsingleton (SphericalPolyChain (zeroSumHyperplane K) j) := by
  apply subsingleton_sphericalPolyChain_of_finrank_le
  rw [finrank_zeroSumHyperplane (by omega)]; omega

end ZeroSumHyperplaneDim

/-! ### 2. Cubical Boundary Complex of the $K$-Cube -/

section CubeBoundaryComplex

/-- The combinatorial cubical boundary complex $\partial_{\mathrm{top}} I^K$ consisting of all
proper faces of the top subcube `⊤ : Subcube (Fin K)`. -/
def cubeBoundaryTop (K : ℕ) : CubicalComplex (Fin K) :=
  CubicalComplex.cubeBoundary (⊤ : Subcube (Fin K)) (Subcube.isFiniteDim_of_finite _)

/-- Definitional unfolding of `cubeBoundaryTop`. -/
theorem cubeBoundaryTop_def (K : ℕ) :
    cubeBoundaryTop K =
      CubicalComplex.cubeBoundary (⊤ : Subcube (Fin K)) (Subcube.isFiniteDim_of_finite _) := by rfl

/-- A subcube belongs to `cubeBoundaryTop K` if and only if it is strictly below `⊤`. -/
@[simp, grind =]
theorem mem_cubeBoundaryTop_iff {K : ℕ} {c : Subcube (Fin K)} :
    c ∈ cubeBoundaryTop K ↔ c < ⊤ := by
  rw [cubeBoundaryTop_def, CubicalComplex.mem_cubeBoundary_iff]

/-- `cubeBoundaryTop K` is closed under `Subcube.antipode`. -/
theorem cubeBoundaryTop_antipode_mem (K : ℕ) :
    ∀ c ∈ cubeBoundaryTop K, c.antipode ∈ cubeBoundaryTop K := by
  rw [cubeBoundaryTop_def]
  exact CubicalComplex.cubeBoundary_top_antipode_mem (Subcube.isFiniteDim_of_finite _)

/-- `cubeBoundaryTop K` has no `j`-dimensional cells for `K ≤ j`. -/
theorem isEmpty_dimCell_cubeBoundaryTop_of_le {K j : ℕ} (hj : K ≤ j) :
    IsEmpty ((cubeBoundaryTop K).DimCell j) := by
  refine ⟨fun c ↦ ?_⟩
  have hdim_lt : c.subcube.dim < (⊤ : Subcube (Fin K)).dim :=
    (Subcube.isFiniteDim_of_finite (⊤ : Subcube (Fin K))).dim_lt_of_lt
      (mem_cubeBoundaryTop_iff.mp c.mem)
  rw [c.dim_eq, Subcube.dim_top, Fintype.card_fin] at hdim_lt; omega

/-- The `j`-th cellular chain module of `cubeBoundaryTop K` over any semiring `R` vanishes
whenever `K ≤ j`. -/
theorem subsingleton_cubicalChain_cubeBoundaryTop_of_le {K j : ℕ} (R : Type*) [Semiring R]
    (hj : K ≤ j) : Subsingleton ((cubeBoundaryTop K).CubicalChain R j) := by
  have : IsEmpty ((cubeBoundaryTop K).DimCell j) := isEmpty_dimCell_cubeBoundaryTop_of_le hj
  infer_instance

/-- For every `j < K`, `cubeBoundaryTop K` possesses at least one `j`-cell. -/
theorem nonempty_dimCell_cubeBoundaryTop_of_lt {K j : ℕ} (hj : j < K) :
    Nonempty ((cubeBoundaryTop K).DimCell j) := by
  let S : Finset (Fin K) := Finset.univ.image (Fin.castLE hj.le)
  have hS_card : S.card = j := by
    rw [Finset.card_image_of_injective _ (Fin.castLE_injective hj.le), Finset.card_univ,
      Fintype.card_fin]
  let c : Subcube (Fin K) := Subcube.ofVertexFinset (fun _ ↦ false) S
  have hc_dim : c.dim = j := (Subcube.dim_ofVertexFinset _ S).trans hS_card
  have hc_lt : c < ⊤ := lt_of_le_of_ne le_top fun htop ↦ by
    have hdim := congrArg Subcube.dim htop
    rw [hc_dim, Subcube.dim_top, Fintype.card_fin] at hdim; omega
  exact ⟨⟨c, mem_cubeBoundaryTop_iff.mpr hc_lt, hc_dim⟩⟩

/-- For every `j < K`, the `j`-th mod-`2` cellular chain module of `cubeBoundaryTop K` is
nontrivial. -/
theorem nontrivial_cubicalChain_cubeBoundaryTop_of_lt {K j : ℕ} (hj : j < K) :
    Nontrivial ((cubeBoundaryTop K).CubicalChain (ZMod 2) j) := by
  obtain ⟨c⟩ := nonempty_dimCell_cubeBoundaryTop_of_lt hj
  refine ⟨0, Finsupp.single c 1, fun h ↦ ?_⟩
  have h1 := DFunLike.congr_fun h c; simp at h1

/-- The cellular chain complex of `cubeBoundaryTop K` over `ZMod 2`, equipped with its standard
augmentation and antipodal chain involution, bundled as an
`AlgebraicTopology.ZModTwoAugComplex`. -/
noncomputable def cubeBoundaryAugComplex (K : ℕ) :
    ZModTwoAugComplex ((cubeBoundaryTop K).CubicalChain (ZMod 2)) where
  d i := (cubeBoundaryTop K).cubicalBoundary (ZMod 2) i
  aug := (cubeBoundaryTop K).augmentation (ZMod 2)
  inv i := CubicalComplex.antipodeChainMap (cubeBoundaryTop K) (cubeBoundaryTop_antipode_mem K) i
  d_comp_d i := (cubeBoundaryTop K).cubicalBoundary_comp_cubicalBoundary (ZMod 2) i
  aug_comp_d := (cubeBoundaryTop K).augmentation_comp_cubicalBoundary (ZMod 2)
  d_comp_inv i :=
    CubicalComplex.cubicalBoundary_comp_antipodeChainMap (cubeBoundaryTop K)
      (cubeBoundaryTop_antipode_mem K) i
  inv_comp_inv i :=
    CubicalComplex.antipodeChainMap_comp_self (cubeBoundaryTop K)
      (cubeBoundaryTop_antipode_mem K) i
  aug_comp_inv :=
    CubicalComplex.augmentation_comp_antipodeChainMap (cubeBoundaryTop K)
      (cubeBoundaryTop_antipode_mem K)

/-- Differential of `cubeBoundaryAugComplex K` in degree `i`. -/
@[simp]
theorem cubeBoundaryAugComplex_d (K i : ℕ) :
    (cubeBoundaryAugComplex K).d i = (cubeBoundaryTop K).cubicalBoundary (ZMod 2) i := by rfl

/-- Augmentation of `cubeBoundaryAugComplex K`. -/
@[simp]
theorem cubeBoundaryAugComplex_aug (K : ℕ) :
    (cubeBoundaryAugComplex K).aug = (cubeBoundaryTop K).augmentation (ZMod 2) := by rfl

/-- Antipodal chain involution of `cubeBoundaryAugComplex K` in degree `i`. -/
@[simp]
theorem cubeBoundaryAugComplex_inv (K i : ℕ) :
    (cubeBoundaryAugComplex K).inv i =
      CubicalComplex.antipodeChainMap (cubeBoundaryTop K) (cubeBoundaryTop_antipode_mem K) i := by
  rfl

/-- For `1 ≤ K`, the augmentation of `cubeBoundaryAugComplex K` is surjective onto `ZMod 2`. -/
theorem range_aug_cubeBoundaryAugComplex {K : ℕ} (hK : 1 ≤ K) :
    LinearMap.range (cubeBoundaryAugComplex K).aug = ⊤ := by
  rw [cubeBoundaryAugComplex_aug, cubeBoundaryTop_def]
  exact CubicalComplex.range_augmentation_cubeBoundary_top_eq_top (ZMod 2)
    (Subcube.isFiniteDim_of_finite _) (by rw [Fintype.card_fin]; omega)

/-- For `2 ≤ K`, `cubeBoundaryAugComplex K` is exact at degree `0`: `ker aug = range (d 0)`. -/
theorem ker_aug_cubeBoundaryAugComplex {K : ℕ} (hK : 2 ≤ K) :
    LinearMap.ker (cubeBoundaryAugComplex K).aug =
      LinearMap.range ((cubeBoundaryAugComplex K).d 0) := by
  rw [cubeBoundaryAugComplex_aug, cubeBoundaryAugComplex_d, cubeBoundaryTop_def]
  exact (CubicalComplex.range_cubicalBoundary_zero_cubeBoundary_top_eq_ker_augmentation (ZMod 2)
    (Subcube.isFiniteDim_of_finite _) (by rw [Fintype.card_fin]; omega)).symm

/-- For `2 ≤ K` and `k + 1 ≤ K - 2`, `cubeBoundaryAugComplex K` is exact in positive degree
`k + 1`: `ker (d k) = range (d (k + 1))`. -/
theorem ker_d_cubeBoundaryAugComplex {K k : ℕ} (hK : 2 ≤ K) (hk : k + 1 ≤ K - 2) :
    LinearMap.ker ((cubeBoundaryAugComplex K).d k) =
      LinearMap.range ((cubeBoundaryAugComplex K).d (k + 1)) := by
  rw [cubeBoundaryAugComplex_d, cubeBoundaryAugComplex_d, cubeBoundaryTop_def]
  exact CubicalComplex.ker_cubicalBoundary_cubeBoundary_top_eq_range (ZMod 2)
    (Subcube.isFiniteDim_of_finite _) (by rw [Fintype.card_fin]; omega)

end CubeBoundaryComplex

/-! ### 3. Simplex Vertex Enumeration, Rook Simplicial Map, and Rook Polyhedral Map -/

section RookMaps

private lemma strictMono_fin_lower {m : ℕ} {φ : Fin m → Fin m} (hφ : StrictMono φ) :
    ∀ n : ℕ, (hn : n < m) → n ≤ (φ ⟨n, hn⟩).val
  | 0, _ => Nat.zero_le _
  | n + 1, hn => by
    have ih := strictMono_fin_lower hφ n (by omega)
    have hlt : (φ ⟨n, by omega⟩).val < (φ ⟨n + 1, hn⟩).val := hφ (by simp [Fin.lt_def])
    omega

private lemma strictMono_fin_upper {m : ℕ} {φ : Fin m → Fin m} (hφ : StrictMono φ) :
    ∀ d r : ℕ, (hr : r + d < m) → (φ ⟨r, by omega⟩).val + d ≤ (φ ⟨r + d, hr⟩).val
  | 0, _, _ => by simp
  | d + 1, r, hr => by
    have ih := strictMono_fin_upper hφ d r (by omega)
    have hlt : (φ ⟨r + d, by omega⟩).val < (φ ⟨r + (d + 1), hr⟩).val := hφ (by simp [Fin.lt_def])
    omega

private lemma eq_of_strictMono_of_range_subset {m : ℕ} {β : Type*} [PartialOrder β]
    {f g : Fin m → β} (hf : StrictMono f) (hg : StrictMono g)
    (hsub : Set.range f ⊆ Set.range g) : f = g := by
  choose φ hφ using fun i : Fin m ↦ hsub (Set.mem_range_self i)
  have hφ_mono : StrictMono φ := fun i₁ i₂ hi ↦ by
    have hfg : g (φ i₁) < g (φ i₂) := by rw [hφ i₁, hφ i₂]; exact hf hi
    exact by_contra fun hnot ↦ not_le_of_gt hfg (hg.monotone (not_lt.mp hnot))
  have hφ_id : ∀ i : Fin m, φ i = i := fun i ↦ Fin.ext <| by
    have hl : i.val ≤ (φ i).val := by
      simpa only [Fin.eta] using strictMono_fin_lower hφ_mono i.val i.isLt
    have hu : (φ i).val + (m - 1 - i.val) ≤ (φ ⟨i.val + (m - 1 - i.val), by omega⟩).val := by
      simpa only [Fin.eta] using strictMono_fin_upper hφ_mono (m - 1 - i.val) i.val (by omega)
    have htop : (φ ⟨i.val + (m - 1 - i.val), by omega⟩).val < m := (φ _).isLt
    omega
  funext i; rw [← hφ i, hφ_id i]

/-- The `i`-th vertex in the canonical strictly increasing vertex chain `simplexChain σ` of an
order-complex `j`-simplex `σ : (cubeOrderComplex (Fin K)).Simplex j`. -/
noncomputable def simplexVertex {K j : ℕ} (σ : (cubeOrderComplex (Fin K)).Simplex j)
    (i : Fin (j + 1)) : Fin K → Bool :=
  (simplexChain σ)[i.val]'(by rw [length_simplexChain]; exact i.isLt)

/-- Definitional unfolding of `simplexVertex`. -/
theorem simplexVertex_def {K j : ℕ} (σ : (cubeOrderComplex (Fin K)).Simplex j)
    (i : Fin (j + 1)) :
    simplexVertex σ i = (simplexChain σ)[i.val]'(by rw [length_simplexChain]; exact i.isLt) := by
  rfl

/-- `simplexVertex σ` is strictly increasing with respect to the coordinatewise order on
`Fin K → Bool`. -/
theorem strictMono_simplexVertex {K j : ℕ} (σ : (cubeOrderComplex (Fin K)).Simplex j) :
    StrictMono (simplexVertex σ) := fun a b hab ↦ by
  rw [simplexVertex_def, simplexVertex_def]
  exact List.pairwise_iff_getElem.mp (pairwise_lt_simplexChain σ) a.val b.val _ _ hab

/-- `simplexVertex σ` is injective. -/
theorem simplexVertex_injective {K j : ℕ} (σ : (cubeOrderComplex (Fin K)).Simplex j) :
    Function.Injective (simplexVertex σ) := (strictMono_simplexVertex σ).injective

/-- Every indexed vertex `simplexVertex σ i` belongs to the underlying finite set `σ.1`. -/
theorem simplexVertex_mem {K j : ℕ} (σ : (cubeOrderComplex (Fin K)).Simplex j)
    (i : Fin (j + 1)) : simplexVertex σ i ∈ σ.1 := by
  rw [simplexVertex_def, ← mem_simplexChain_iff]; exact List.getElem_mem _

/-- The range of `simplexVertex σ` equals the vertex set `(σ.1 : Set (Fin K → Bool))`. -/
theorem range_simplexVertex {K j : ℕ} (σ : (cubeOrderComplex (Fin K)).Simplex j) :
    Set.range (simplexVertex σ) = (σ.1 : Set (Fin K → Bool)) := by
  ext x; simp only [Set.mem_range, Finset.mem_coe]
  refine ⟨by rintro ⟨i, rfl⟩; exact simplexVertex_mem σ i, fun hx ↦ ?_⟩
  obtain ⟨n, hn, rfl⟩ := List.mem_iff_getElem.mp (mem_simplexChain_iff.mpr hx)
  exact ⟨⟨n, by rwa [length_simplexChain] at hn⟩, rfl⟩

/-- Canonical bijection `Fin (j + 1) ≃ σ.1` induced by `simplexVertex σ`. -/
noncomputable def simplexVertexEquiv {K j : ℕ} (σ : (cubeOrderComplex (Fin K)).Simplex j) :
    Fin (j + 1) ≃ σ.1 :=
  Equiv.ofBijective (fun i ↦ ⟨simplexVertex σ i, simplexVertex_mem σ i⟩)
    ⟨fun _ _ h ↦ simplexVertex_injective σ (congrArg Subtype.val h), fun ⟨x, hx⟩ ↦ by
      obtain ⟨i, rfl⟩ : x ∈ Set.range (simplexVertex σ) := by rwa [range_simplexVertex]
      exact ⟨i, rfl⟩⟩

/-- Underlying vertex of `simplexVertexEquiv σ i`. -/
@[simp]
theorem coe_simplexVertexEquiv {K j : ℕ} (σ : (cubeOrderComplex (Fin K)).Simplex j)
    (i : Fin (j + 1)) : ((simplexVertexEquiv σ i) : Fin K → Bool) = simplexVertex σ i := by rfl

/-- Erasing the `idx`-th vertex of `σ` shifts `simplexVertex` along `idx.succAbove`. -/
theorem simplexVertex_eraseVertex {K j : ℕ}
    (σ : (cubeOrderComplex (Fin K)).Simplex (j + 1)) (idx : Fin (j + 2)) :
    simplexVertex (Simplex.eraseVertex σ (simplexVertex_mem σ idx)) =
      simplexVertex σ ∘ idx.succAbove := by
  symm
  refine eq_of_strictMono_of_range_subset
    ((strictMono_simplexVertex σ).comp idx.strictMono_succAbove) (strictMono_simplexVertex _) ?_
  rintro _ ⟨k, rfl⟩
  rw [range_simplexVertex, Finset.mem_coe, Simplex.coe_eraseVertex, Finset.mem_erase]
  exact ⟨fun heq ↦ Fin.succAbove_ne idx k (simplexVertex_injective σ heq),
    simplexVertex_mem σ (idx.succAbove k)⟩

/-- Erasing a vertex `v = simplexVertex σ idx` from `σ` shifts `simplexVertex` along
`idx.succAbove`. -/
theorem simplexVertex_eraseVertex_of_eq {K j : ℕ}
    (σ : (cubeOrderComplex (Fin K)).Simplex (j + 1)) {v : Fin K → Bool} (hv : v ∈ σ.1)
    {idx : Fin (j + 2)} (hidx : simplexVertex σ idx = v) :
    simplexVertex (Simplex.eraseVertex σ hv) = simplexVertex σ ∘ idx.succAbove := by
  subst hidx; exact simplexVertex_eraseVertex σ idx

/-- Applying `orderComplexAntipodeSimplex` reverses the vertex order and applies `cubeAntipode` to
each vertex: `simplexVertex (orderComplexAntipodeSimplex σ) = cubeAntipode ∘ simplexVertex σ ∘
Fin.revPerm`. -/
theorem simplexVertex_orderComplexAntipodeSimplex {K j : ℕ}
    (σ : (cubeOrderComplex (Fin K)).Simplex j) :
    simplexVertex (orderComplexAntipodeSimplex σ) =
      cubeAntipode ∘ simplexVertex σ ∘ Fin.revPerm := by
  symm
  have hmono : StrictMono (cubeAntipode ∘ simplexVertex σ ∘ Fin.revPerm) := fun a b hab ↦ by
    dsimp only [Function.comp_apply, Fin.revPerm_apply]
    have hlt := strictMono_simplexVertex σ (Fin.rev_lt_rev.mpr hab)
    refine lt_of_le_of_ne (cubeAntipode_antitone hlt.le) fun heq ↦ hlt.ne ?_
    simpa using congrArg cubeAntipode heq.symm
  refine eq_of_strictMono_of_range_subset hmono (strictMono_simplexVertex _) ?_
  rintro _ ⟨k, rfl⟩
  rw [range_simplexVertex, Finset.mem_coe, coe_orderComplexAntipodeSimplex_fin]
  exact Finset.mem_image_of_mem cubeAntipode (simplexVertex_mem σ _)

/-- Root tuple `i ↦ omegaRoot (q (simplexVertex σ i))` in `EuclideanSpace.zeroSumHyperplane K`
assigned by a rook labeling `q : RookLabeling K K` to an order-complex `j`-simplex `σ`. -/
noncomputable def rookSimplexRoots {K : ℕ} (q : RookLabeling K K) {j : ℕ}
    (σ : (cubeOrderComplex (Fin K)).Simplex j) : Fin (j + 1) → zeroSumHyperplane K :=
  fun i ↦ omegaRoot (q (simplexVertex σ i))

/-- Definitional unfolding of `rookSimplexRoots`. -/
theorem rookSimplexRoots_def {K : ℕ} (q : RookLabeling K K) {j : ℕ}
    (σ : (cubeOrderComplex (Fin K)).Simplex j) :
    rookSimplexRoots q σ = fun i ↦ omegaRoot (q (simplexVertex σ i)) := by rfl

/-- Pointwise evaluation of `rookSimplexRoots`. -/
@[simp]
theorem rookSimplexRoots_apply {K : ℕ} (q : RookLabeling K K) {j : ℕ}
    (σ : (cubeOrderComplex (Fin K)).Simplex j) (i : Fin (j + 1)) :
    rookSimplexRoots q σ i = omegaRoot (q (simplexVertex σ i)) := by rfl

/-- Every root vector in `rookSimplexRoots q σ` is nonzero. -/
theorem rookSimplexRoots_ne_zero {K : ℕ} (q : RookLabeling K K) {j : ℕ}
    (σ : (cubeOrderComplex (Fin K)).Simplex j) (i : Fin (j + 1)) :
    rookSimplexRoots q σ i ≠ 0 := omegaRoot_ne_zero _

/-- Evaluation $\rho_j(\sigma) \in C_j^{\mathrm{poly}}(S(W_K); \mathbb{F}_2)$ of the rook
simplicial map on a single `j`-simplex `σ`, equal to `radialChain (rookSimplexRoots q σ)`. -/
noncomputable def rookSimplexEval {K : ℕ} (q : RookLabeling K K) {j : ℕ}
    (σ : (cubeOrderComplex (Fin K)).Simplex j) :
    SphericalPolyChain (zeroSumHyperplane K) j :=
  radialChain (rookSimplexRoots q σ)

/-- Definitional unfolding of `rookSimplexEval`. -/
theorem rookSimplexEval_def {K : ℕ} (q : RookLabeling K K) {j : ℕ}
    (σ : (cubeOrderComplex (Fin K)).Simplex j) :
    rookSimplexEval q σ = radialChain (rookSimplexRoots q σ) := by rfl

/-- When `0 ∉ convexHull ℝ (Set.range (rookSimplexRoots q σ))`, `rookSimplexEval q σ` equals
`radialChain (rookSimplexRoots q σ)`. -/
theorem rookSimplexEval_of_zero_notMem_convexHull {K : ℕ} (q : RookLabeling K K) {j : ℕ}
    (σ : (cubeOrderComplex (Fin K)).Simplex j)
    (_ : (0 : zeroSumHyperplane K) ∉ convexHull ℝ (Set.range (rookSimplexRoots q σ))) :
    rookSimplexEval q σ = radialChain (rookSimplexRoots q σ) := by rfl

/-- Vanishing branch: when `0 ∈ convexHull ℝ (Set.range (rookSimplexRoots q σ))`,
`rookSimplexEval q σ = 0`. -/
theorem rookSimplexEval_of_zero_mem_convexHull {K : ℕ} (q : RookLabeling K K) {j : ℕ}
    (σ : (cubeOrderComplex (Fin K)).Simplex j)
    (h0 : (0 : zeroSumHyperplane K) ∈ convexHull ℝ (Set.range (rookSimplexRoots q σ))) :
    rookSimplexEval q σ = 0 :=
  radialChain_of_zero_mem_convexHull h0

/-- Piecewise characterization of `rookSimplexEval` by origin avoidance of the root convex hull. -/
theorem rookSimplexEval_eq_ite {K : ℕ} (q : RookLabeling K K) {j : ℕ}
    (σ : (cubeOrderComplex (Fin K)).Simplex j) :
    rookSimplexEval q σ =
      @ite _ ((0 : zeroSumHyperplane K) ∉ convexHull ℝ (Set.range (rookSimplexRoots q σ)))
        (Classical.propDecidable _) (radialChain (rookSimplexRoots q σ)) 0 := by
  split_ifs with h0
  · exact rookSimplexEval_of_zero_mem_convexHull q σ h0
  · exact rookSimplexEval_def q σ

/-- Vertex-enumeration invariance: any bijection `e : Fin (j + 1) ≃ σ.1` produces the same radial
chain `rookSimplexEval q σ`. -/
theorem rookSimplexEval_eq_radialChain_of_equiv {K : ℕ} (q : RookLabeling K K) {j : ℕ}
    (σ : (cubeOrderComplex (Fin K)).Simplex j) (e : Fin (j + 1) ≃ σ.1) :
    radialChain (fun i ↦ omegaRoot (q (e i).1)) = rookSimplexEval q σ := by
  let π : Fin (j + 1) ≃ Fin (j + 1) := e.trans (simplexVertexEquiv σ).symm
  have hcomp : (fun i : Fin (j + 1) ↦ omegaRoot (q (e i).1)) = rookSimplexRoots q σ ∘ π := by
    funext i
    have hev : simplexVertexEquiv σ (π i) = e i := (simplexVertexEquiv σ).apply_symm_apply (e i)
    have hval : simplexVertex σ (π i) = (e i).1 := by
      simpa only [coe_simplexVertexEquiv] using congrArg Subtype.val hev
    simp [Function.comp_apply, hval]
  rw [hcomp, radialChain_comp_equiv, rookSimplexEval_def]

/-- The $\mathbb{F}_2$-linear rook simplicial map
$\rho_j : C_j^{\mathrm{simp}}(\mathcal{T}_K; \mathbb{F}_2) \to
C_j^{\mathrm{poly}}(S(W_K); \mathbb{F}_2)$ induced by `rookSimplexEval q`. -/
noncomputable def rookSimplicialMap {K : ℕ} (q : RookLabeling K K) (j : ℕ) :
    (cubeOrderComplex (Fin K)).ZModTwoChain j →ₗ[ZMod 2]
      SphericalPolyChain (zeroSumHyperplane K) j :=
  Finsupp.linearCombination (ZMod 2) (rookSimplexEval q)

/-- Definitional unfolding of `rookSimplicialMap`. -/
theorem rookSimplicialMap_def {K : ℕ} (q : RookLabeling K K) (j : ℕ) :
    rookSimplicialMap q j = Finsupp.linearCombination (ZMod 2) (rookSimplexEval q) := by rfl

/-- Evaluation of `rookSimplicialMap` on a single basis simplex `Finsupp.single σ a`. -/
@[simp]
theorem rookSimplicialMap_single {K : ℕ} (q : RookLabeling K K) {j : ℕ}
    (σ : (cubeOrderComplex (Fin K)).Simplex j) (a : ZMod 2) :
    rookSimplicialMap q j (Finsupp.single σ a) = a • rookSimplexEval q σ := by
  rw [rookSimplicialMap_def, Finsupp.linearCombination_single]

/-- The composite rook polyhedral map $\Theta_j = \rho_j \circ \mathfrak{F}_j :
C_j^{\mathrm{cell}}(\partial_{\mathrm{top}} I^K; \mathbb{F}_2) \to
C_j^{\mathrm{poly}}(S(W_K); \mathbb{F}_2)$. -/
noncomputable def rookPolyMap {K : ℕ} (q : RookLabeling K K) (j : ℕ) :
    (cubeBoundaryTop K).CubicalChain (ZMod 2) j →ₗ[ZMod 2]
      SphericalPolyChain (zeroSumHyperplane K) j :=
  (rookSimplicialMap q j).comp ((cubeBoundaryTop K).freudenthalMap j)

/-- Definitional unfolding of `rookPolyMap`. -/
theorem rookPolyMap_def {K : ℕ} (q : RookLabeling K K) (j : ℕ) :
    rookPolyMap q j = (rookSimplicialMap q j).comp ((cubeBoundaryTop K).freudenthalMap j) := by rfl

/-- Pointwise evaluation of `rookPolyMap` as the composite of `freudenthalMap` and
`rookSimplicialMap`. -/
@[simp]
theorem rookPolyMap_apply {K : ℕ} (q : RookLabeling K K) (j : ℕ)
    (z : (cubeBoundaryTop K).CubicalChain (ZMod 2) j) :
    rookPolyMap q j z = rookSimplicialMap q j ((cubeBoundaryTop K).freudenthalMap j z) := by rfl

/-- Evaluation of `rookPolyMap` on a cubical `j`-face `F : (cubeBoundaryTop K).DimCell j` as the
sum of `rookSimplexEval q σ` over the maximal Freudenthal simplices of `F`. -/
theorem rookPolyMap_single {K : ℕ} (q : RookLabeling K K) {j : ℕ}
    (F : (cubeBoundaryTop K).DimCell j) (a : ZMod 2) :
    rookPolyMap q j (Finsupp.single F a) =
      a • ∑ σ ∈ freudenthalSimplices F.subcube j, rookSimplexEval q σ := by
  rw [rookPolyMap_apply, freudenthalMap_single, map_smul, freudenthalCell_def, map_sum]
  simp only [rookSimplicialMap_single, one_smul]

/-- Outside the source dimensions (`K ≤ j`), `rookPolyMap q j` vanishes identically. -/
theorem rookPolyMap_eq_zero_of_le {K : ℕ} (q : RookLabeling K K) {j : ℕ} (hj : K ≤ j) :
    rookPolyMap q j = 0 := by
  have : Subsingleton ((cubeBoundaryTop K).CubicalChain (ZMod 2) j) :=
    subsingleton_cubicalChain_cubeBoundaryTop_of_le (ZMod 2) hj
  exact LinearMap.ext fun z ↦ by rw [Subsingleton.elim z 0, map_zero, LinearMap.zero_apply]

/-- Above the target sphere dimension `d = K - 2` (for `2 ≤ K`), `rookPolyMap q j` vanishes
identically, including at the top source degree `j = K - 1`. -/
theorem rookPolyMap_eq_zero_of_gt_sub_two {K : ℕ} (hK : 2 ≤ K) (q : RookLabeling K K) {j : ℕ}
    (hj : K - 2 < j) : rookPolyMap q j = 0 := by
  have : Subsingleton (SphericalPolyChain (zeroSumHyperplane K) j) :=
    subsingleton_sphericalPolyChain_zeroSumHyperplane hK hj
  exact LinearMap.ext fun _ ↦ Subsingleton.elim _ _

end RookMaps

/-! ### 4. Boundary Identity on Maximal Freudenthal Simplices and Cubical Faces -/

section BoundaryIdentity

private lemma rookSimplicialMap_zmodTwoBoundary_single {K j : ℕ} (q : RookLabeling K K)
    (σ : (cubeOrderComplex (Fin K)).Simplex (j + 1)) :
    rookSimplicialMap q j ((cubeOrderComplex (Fin K)).zmodTwoBoundary j (Finsupp.single σ 1)) =
      ∑ i : Fin (j + 2), radialChain (rookSimplexRoots q σ ∘ i.succAbove) := by
  classical
  rw [zmodTwoBoundary_single, one_smul, zmodTwoBoundaryCell_def, map_sum]
  have hsum_attach :
      (∑ v ∈ σ.1.attach, rookSimplicialMap q j (Finsupp.single (Simplex.eraseVertex σ v.2) 1)) =
        ∑ v : σ.1, rookSimplicialMap q j (Finsupp.single (Simplex.eraseVertex σ v.2) 1) := rfl
  rw [hsum_attach, ← Equiv.sum_comp (simplexVertexEquiv σ)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [rookSimplicialMap_single, one_smul, rookSimplexEval_def]
  have heq : Simplex.eraseVertex σ (simplexVertexEquiv σ i).2 =
      Simplex.eraseVertex σ (simplexVertex_mem σ i) :=
    Subtype.ext (by simp [Simplex.coe_eraseVertex])
  have hroots : rookSimplexRoots q (Simplex.eraseVertex σ (simplexVertex_mem σ i)) =
      rookSimplexRoots q σ ∘ i.succAbove := by
    funext k; simp only [rookSimplexRoots_apply, Function.comp_apply]
    rw [simplexVertex_eraseVertex σ i]; rfl
  rw [heq, hroots]

/-- Simplicial boundary identity for `rookSimplexEval` on any maximal Freudenthal `(j + 1)`-simplex
`σ ∈ freudenthalSimplices c (j + 1)` of a `(j + 1)`-dimensional subcube `c`. -/
theorem polyBoundary_rookSimplexEval {K j : ℕ} (q : RookLabeling K K) {c : Subcube (Fin K)}
    (hc : c.dim = j + 1) {σ : (cubeOrderComplex (Fin K)).Simplex (j + 1)}
    (hσ : σ ∈ freudenthalSimplices c (j + 1)) :
    polyBoundary (zeroSumHyperplane K) j (rookSimplexEval q σ) =
      rookSimplicialMap q j
        ((cubeOrderComplex (Fin K)).zmodTwoBoundary j (Finsupp.single σ 1)) := by
  rw [rookSimplicialMap_zmodTwoBoundary_single]
  have hadj : ∀ r : ℕ, (hr : r + 1 < j + 2) →
      (hypercubeGraph K).Adj (simplexVertex σ ⟨r, by omega⟩) (simplexVertex σ ⟨r + 1, hr⟩) := by
    intro r hr; rw [hypercubeGraph_eq_indexedHypercubeGraph]
    exact adj_simplexChain_of_mem_freudenthalSimplices hc hσ r
      (by rw [length_simplexChain]; exact hr)
  have hgal : IsRookGallery (fun i ↦ q (simplexVertex σ i)) := q.isRookGallery_of_adj hadj
  by_cases h0 : (0 : zeroSumHyperplane K) ∈ convexHull ℝ (Set.range (rookSimplexRoots q σ))
  · rw [rookSimplexEval_of_zero_mem_convexHull q σ h0, map_zero]; symm
    refine Finset.sum_eq_zero fun i _ ↦ radialChain_of_not_linearIndependent fun hind ↦ ?_
    have hrk : Module.finrank ℝ (Submodule.span ℝ (Set.range (rookSimplexRoots q σ))) + 2 ≤
        j + 2 := finrank_span_rookGallery_le (by omega) hgal h0
    have hsub : Submodule.span ℝ (Set.range (rookSimplexRoots q σ ∘ i.succAbove)) ≤
        Submodule.span ℝ (Set.range (rookSimplexRoots q σ)) :=
      Submodule.span_mono (Set.range_comp_subset_range i.succAbove (rookSimplexRoots q σ))
    have hmono := Submodule.finrank_mono hsub
    rw [finrank_span_eq_card hind, Fintype.card_fin] at hmono; omega
  · rw [rookSimplexEval_def, polyBoundary_radialChain (rookSimplexRoots_ne_zero q σ) h0]

/-- Specialization of `polyBoundary_rookSimplexEval` to a maximal Freudenthal simplex of a cubical
`(j + 1)`-face `F : (cubeBoundaryTop K).DimCell (j + 1)`. -/
theorem polyBoundary_rookSimplexEval_of_dimCell {K j : ℕ} (q : RookLabeling K K)
    (F : (cubeBoundaryTop K).DimCell (j + 1))
    {σ : (cubeOrderComplex (Fin K)).Simplex (j + 1)}
    (hσ : σ ∈ freudenthalSimplices F.subcube (j + 1)) :
    polyBoundary (zeroSumHyperplane K) j (rookSimplexEval q σ) =
      rookSimplicialMap q j
        ((cubeOrderComplex (Fin K)).zmodTwoBoundary j (Finsupp.single σ 1)) :=
  polyBoundary_rookSimplexEval q F.dim_eq hσ

/-- Cubical-face boundary identity for `rookPolyMap`: for every `(j + 1)`-cell `F` of
`cubeBoundaryTop K`, `polyBoundary` of `rookPolyMap q (j + 1) (Finsupp.single F 1)` equals
`rookPolyMap q j` applied to the cubical boundary of `F`. -/
theorem polyBoundary_rookPolyMap_single {K : ℕ} (q : RookLabeling K K) {j : ℕ}
    (F : (cubeBoundaryTop K).DimCell (j + 1)) :
    polyBoundary (zeroSumHyperplane K) j (rookPolyMap q (j + 1) (Finsupp.single F 1)) =
      rookPolyMap q j ((cubeBoundaryTop K).cubicalBoundary (ZMod 2) j (Finsupp.single F 1)) := by
  rw [rookPolyMap_single, one_smul, map_sum]
  have hsum :
      (∑ σ ∈ freudenthalSimplices F.subcube (j + 1),
          polyBoundary (zeroSumHyperplane K) j (rookSimplexEval q σ)) =
        ∑ σ ∈ freudenthalSimplices F.subcube (j + 1),
          rookSimplicialMap q j
            ((cubeOrderComplex (Fin K)).zmodTwoBoundary j (Finsupp.single σ 1)) :=
    Finset.sum_congr rfl fun σ hσ ↦ polyBoundary_rookSimplexEval_of_dimCell q F hσ
  rw [hsum, ← map_sum (rookSimplicialMap q j),
    ← map_sum ((cubeOrderComplex (Fin K)).zmodTwoBoundary j)]
  have hcell :
      (∑ x ∈ freudenthalSimplices F.subcube (j + 1), Finsupp.single x (1 : ZMod 2)) =
        (cubeBoundaryTop K).freudenthalMap (j + 1) (Finsupp.single F 1) := by
    rw [freudenthalMap_single, one_smul, freudenthalCell_def]
  have hcomm :=
    DFunLike.congr_fun (zmodTwoBoundary_comp_freudenthalMap (cubeBoundaryTop K) j)
      (Finsupp.single F 1)
  simp only [LinearMap.comp_apply] at hcomm
  rw [hcell, hcomm, rookPolyMap_apply]

/-- Linear chain-map identity for `rookPolyMap` in every degree `j : ℕ`:
`(polyBoundary (zeroSumHyperplane K) j).comp (rookPolyMap q (j + 1)) =
(rookPolyMap q j).comp ((cubeBoundaryTop K).cubicalBoundary (ZMod 2) j)`. -/
theorem polyBoundary_comp_rookPolyMap {K : ℕ} (q : RookLabeling K K) (j : ℕ) :
    (polyBoundary (zeroSumHyperplane K) j).comp (rookPolyMap q (j + 1)) =
      (rookPolyMap q j).comp ((cubeBoundaryTop K).cubicalBoundary (ZMod 2) j) := by
  refine Finsupp.lhom_ext' fun F ↦ LinearMap.ext_ring ?_
  simpa only [LinearMap.comp_apply, Finsupp.lsingle_apply] using polyBoundary_rookPolyMap_single q F

end BoundaryIdentity

/-! ### 5. Augmentation Preservation, Equivariance, and Bundled Chain Map -/

section EquivariantAugHom

/-- On every `0`-simplex `σ`, `polyAug` evaluates `rookSimplexEval q σ` to `1 : ZMod 2`. -/
theorem polyAug_rookSimplexEval {K : ℕ} (q : RookLabeling K K)
    (σ : (cubeOrderComplex (Fin K)).Simplex 0) :
    polyAug (zeroSumHyperplane K) (rookSimplexEval q σ) = 1 := by
  let v : Fin 1 → zeroSumHyperplane K := rookSimplexRoots q σ
  have hv0 : v 0 ≠ 0 := rookSimplexRoots_ne_zero q σ 0
  have h0_not : (0 : zeroSumHyperplane K) ∉ convexHull ℝ (Set.range v) := by
    have hrange : Set.range v = {v 0} := by
      ext z; simp only [Set.mem_range, Fin.exists_fin_one, Set.mem_singleton_iff]; exact eq_comm
    rw [hrange, convexHull_singleton, Set.mem_singleton_iff]; exact hv0.symm
  have hv_ind : LinearIndependent ℝ v := Fintype.linearIndependent_iff.mpr fun c hc i ↦ by
    rw [Fin.sum_univ_one] at hc; fin_cases i; exact (smul_eq_zero.mp hc).resolve_right hv0
  rw [rookSimplexEval_def, radialChain_of_linearIndependent h0_not hv_ind, polyAug_polyClass]

/-- `rookSimplicialMap q 0` intertwines `zmodTwoAugmentation` and `polyAug`. -/
theorem polyAug_comp_rookSimplicialMap {K : ℕ} (q : RookLabeling K K) :
    (polyAug (zeroSumHyperplane K)).comp (rookSimplicialMap q 0) =
      (cubeOrderComplex (Fin K)).zmodTwoAugmentation := by
  refine Finsupp.lhom_ext' fun σ ↦ LinearMap.ext_ring ?_
  simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, rookSimplicialMap_single, one_smul,
    zmodTwoAugmentation_single, polyAug_rookSimplexEval]

/-- `rookPolyMap q 0` preserves the augmentation:
`(polyAug (zeroSumHyperplane K)).comp (rookPolyMap q 0) =
(cubeBoundaryTop K).augmentation (ZMod 2)`. -/
theorem polyAug_comp_rookPolyMap {K : ℕ} (q : RookLabeling K K) :
    (polyAug (zeroSumHyperplane K)).comp (rookPolyMap q 0) =
      (cubeBoundaryTop K).augmentation (ZMod 2) := by
  rw [rookPolyMap_def, ← LinearMap.comp_assoc, polyAug_comp_rookSimplicialMap,
    zmodTwoAugmentation_comp_freudenthalMap]

/-- `rookSimplexEval q` intertwines `orderComplexAntipodeSimplex` with `polyAntipodalMap`. -/
theorem rookSimplexEval_orderComplexAntipodeSimplex {K j : ℕ} (q : RookLabeling K K)
    (σ : (cubeOrderComplex (Fin K)).Simplex j) :
    rookSimplexEval q (orderComplexAntipodeSimplex σ) =
      polyAntipodalMap (zeroSumHyperplane K) j (rookSimplexEval q σ) := by
  have hroots :
      rookSimplexRoots q (orderComplexAntipodeSimplex σ) =
        (-rookSimplexRoots q σ) ∘ Fin.revPerm := by
    funext i; rw [rookSimplexRoots_apply, simplexVertex_orderComplexAntipodeSimplex]
    simp only [Function.comp_apply, RookLabeling.antipode, omegaRoot_swap, Pi.neg_apply,
      rookSimplexRoots_apply]
  rw [rookSimplexEval_def, hroots, radialChain_comp_equiv (-rookSimplexRoots q σ) Fin.revPerm,
    ← polyAntipodalMap_radialChain, rookSimplexEval_def]

/-- `rookSimplicialMap q j` intertwines `orderComplexAntipodeMap j` and `polyAntipodalMap`. -/
theorem rookSimplicialMap_comp_orderComplexAntipodeMap {K : ℕ} (q : RookLabeling K K) (j : ℕ) :
    (rookSimplicialMap q j).comp (orderComplexAntipodeMap j) =
      (polyAntipodalMap (zeroSumHyperplane K) j).comp (rookSimplicialMap q j) := by
  refine Finsupp.lhom_ext' fun σ ↦ LinearMap.ext_ring ?_
  simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, orderComplexAntipodeMap_single,
    rookSimplicialMap_single, one_smul, rookSimplexEval_orderComplexAntipodeSimplex]

/-- `rookPolyMap q j` intertwines `CubicalComplex.antipodeChainMap` on `cubeBoundaryTop K` with
`polyAntipodalMap` on `zeroSumHyperplane K`. -/
theorem rookPolyMap_comp_antipodeChainMap {K : ℕ} (q : RookLabeling K K) (j : ℕ) :
    (rookPolyMap q j).comp
        (CubicalComplex.antipodeChainMap (cubeBoundaryTop K) (cubeBoundaryTop_antipode_mem K) j) =
      (polyAntipodalMap (zeroSumHyperplane K) j).comp (rookPolyMap q j) := by
  rw [rookPolyMap_def, LinearMap.comp_assoc, freudenthalMap_comp_antipodeChainMap,
    ← LinearMap.comp_assoc, rookSimplicialMap_comp_orderComplexAntipodeMap, LinearMap.comp_assoc]

/-- The equivariant, augmentation-preserving chain map
$\Theta_* : C_*^{\mathrm{cell}}(\partial_{\mathrm{top}} I^K; \mathbb{F}_2) \to
C_*^{\mathrm{poly}}(S(W_K); \mathbb{F}_2)$ bundled as an `AlgebraicTopology.ZModTwoAugComplexHom`.
-/
noncomputable def rookAugComplexHom {K : ℕ} (q : RookLabeling K K) :
    ZModTwoAugComplexHom (cubeBoundaryAugComplex K)
      (sphericalPolyComplex (zeroSumHyperplane K)) where
  f := rookPolyMap q
  comm_d j := by
    rw [sphericalPolyComplex_d, cubeBoundaryAugComplex_d]
    exact polyBoundary_comp_rookPolyMap q j
  comm_aug := by
    rw [sphericalPolyComplex_aug, cubeBoundaryAugComplex_aug]
    exact polyAug_comp_rookPolyMap q
  comm_inv j := by
    rw [sphericalPolyComplex_inv, cubeBoundaryAugComplex_inv]
    exact (rookPolyMap_comp_antipodeChainMap q j).symm

/-- Degree-`j` component of `rookAugComplexHom q`. -/
@[simp]
theorem rookAugComplexHom_f {K : ℕ} (q : RookLabeling K K) (j : ℕ) :
    (rookAugComplexHom q).f j = rookPolyMap q j := by rfl

end EquivariantAugHom

end Papers.arxiv_2607_19276
