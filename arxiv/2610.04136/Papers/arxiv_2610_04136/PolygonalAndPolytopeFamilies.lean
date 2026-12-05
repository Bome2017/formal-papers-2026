module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pawel Nurowski, "Continuous Families of
   Central Configurations for Even-Power Homogeneous Potentials", arXiv:2610.04136 (v1),
   https://arxiv.org/abs/2610.04136v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_04136.PolygonalFamiliesBase
public import Papers.arxiv_2610_04136.DesignModuliDimension

/-!
# Regular Simplex, Cross-Polytope, and Polygonal Design Families

Moduli covering-dimension and local covering-dimension theorems for the regular-simplex,
cross-polytope, and polygonal multiparameter and relative-rotation families (Subsection 4.3,
Corollary 1.7, and Corollary 1.8), combining `PolygonalFamiliesBase` with
`DesignModuliDimension` for `arXiv:2610.04136v1` (*Continuous Families of Central Configurations
for Even-Power Homogeneous Potentials* by Paweł Nurowski):

1. **Regular $d$-simplex $2$-designs and quartic families**
   (`simplexQuarticFamily_central`, `twoTetrahedraQuarticFamily_central`): two independently rotated
   regular $d$-simplices on $S^1(V)$ ($d \ge 2$) yield central configurations for $\sigma = 4$ with
   $\lambda = -4(d + 1)^2 / d$ ($-64 / 3$ for $d = 3$) and moduli covering dimension and local
   covering dimension $d(d - 1)/2$.
2. **Cross-polytope sextic families**
   (`crossPolytopeSexticFamily_central`, `twoOctahedraSexticFamily_central`): two independently
   rotated cross-polytopes $C_d \subset S^1(V)$ ($d \ge 2$) yield central configurations for
   $\sigma = 6$ with $\lambda = -16(d + 3)$ ($-96$ for $d = 3$) and moduli covering dimension and
   local covering dimension $d(d - 1)/2$.
3. **Polygonal relative-rotation and multiparameter families**
   (`multiparameterPolygonalFamily_central`, `polygonalRelativeRotationFamily_central`):
   Corollaries 1.7(i) and 1.8(i) with open, dense generic relative orientations, finite similarity
   fibers, and moduli covering dimension and local covering dimension $s - 1$ (for $d = 2$).

## Main declarations

* `Papers.arxiv_2610_04136.simplexQuarticFamily_central`,
  `Papers.arxiv_2610_04136.twoTetrahedraQuarticFamily_central`.
* `Papers.arxiv_2610_04136.crossPolytopeSexticFamily_central`,
  `Papers.arxiv_2610_04136.twoOctahedraSexticFamily_central`.
* `Papers.arxiv_2610_04136.multiparameterPolygonalFamily_central`,
  `Papers.arxiv_2610_04136.polygonalRelativeRotationFamily_central`.

## Source correspondence

* `even_power_central_configurations_v024.tex`:
  `\label{cor:polygonal-platonic-relative-rotation-families}`,
  `\label{subsec:polygonal-platonic-higher-dimensional}`.

## References

* Paweł Nurowski, *Continuous Families of Central Configurations for Even-Power Homogeneous
  Potentials*, `arXiv:2610.04136v1` (2026), https://arxiv.org/abs/2610.04136v1.
-/

public section

noncomputable section

namespace Papers.arxiv_2610_04136

open MeasureTheory Metric MvPolynomial Polynomial Set Finset TauCeti TauCeti.Probability
open _root_.Dynamics
open Papers.arxiv_2610_04136.Dynamics Papers.arxiv_2610_04136.Quadrature
open scoped RealInnerProductSpace Topology

/-! ### 1. Regular $d$-simplex $2$-design and quartic families (Subsection 4.3) -/

section SimplexQuarticFamily

/-- Quartic family from two regular $d$-simplices:
for $d = \dim V \ge 2$, $R = 1$, unit masses, and $Q_1, Q_2 \in SO(V)$, every collision-free union
$Q_1 \Delta_d \cup Q_2 \Delta_d$ is central for $\sigma = 4$ with $\lambda = -4(d + 1)^2 / d$,
open dense generic relative orientations with finite similarity fibers, and moduli covering and
local covering dimension $d(d - 1)/2$. -/
theorem simplexQuarticFamily_central {d : ℕ} {V : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V]
    (hd : 2 ≤ Module.finrank ℝ V) (hdim : Module.finrank ℝ V = d)
    {q : Fin (d + 1) → V}
    (hq : ∀ i : Fin (d + 1), ‖q i‖ = 1)
    (hinner : ∀ i j : Fin (d + 1), i ≠ j → ⟪q i, q j⟫ = -1 / (d : ℝ))
    (Q₁ Q₂ : TauCeti.specialOrthogonalGroup V)
    (hcf : IsCollisionFree
      (blockUnionConfig (fun a x ↦ soToLinearIsometryEquiv (![Q₁, Q₂] a) x)
        (fun _ : Fin 2 ↦ q))) :
    let qBlocks : Fin 2 → Fin (d + 1) → V := fun _ ↦ q
    let mBlocks : Fin 2 → Fin (d + 1) → ℝ := fun _ _ ↦ 1
    let cBlocks : Fin 2 → ℝ := fun _ ↦ 1
    let hc : ∀ a : Fin 2, 0 < cBlocks a := fun _ ↦ zero_lt_one
    let hdes := twoSimplexBlocks_design hd hdim hq hinner
    IsHomogeneousCentralConfigWith 4
      (blockUnionMass cBlocks mBlocks)
      (blockUnionConfig (fun a x ↦ soToLinearIsometryEquiv (![Q₁, Q₂] a) x) qBlocks)
      (-4 * ((d : ℝ) + 1) ^ 2 / (d : ℝ)) ∧
    IsOpen (genericRelativeRotationSet (by omega : 2 ≤ 2) qBlocks) ∧
    Dense (genericRelativeRotationSet (by omega : 2 ≤ 2) qBlocks) ∧
    (∀ G₀ ∈ genericRelativeRotationSet (by omega : 2 ≤ 2) qBlocks,
      {G ∈ genericRelativeRotationSet (by omega : 2 ≤ 2) qBlocks |
        IsWeightedSimilar (blockUnionMass cBlocks mBlocks)
          (relativeRotationConfig (by omega : 2 ≤ 2) qBlocks G)
          (relativeRotationConfig (by omega : 2 ≤ 2) qBlocks G₀)}.Finite) ∧
    coveringDim (relativeRotationModuliImage (by omega : 2 ≤ 2) (by omega : 2 ≤ 2) hc hdes) =
      (((d * (d - 1) / 2 : ℕ) : WithBot ℕ∞)) ∧
    localCoveringDim
        (relativeRotationModuliImage (by omega : 2 ≤ 2) (by omega : 2 ≤ 2) hc hdes) =
      (((d * (d - 1) / 2 : ℕ) : WithBot ℕ∞)) := by
  intro qBlocks mBlocks cBlocks hc hdes
  obtain ⟨h1, h2, h3, h4⟩ := simplexQuarticFamily_core hd hdim hq hinner Q₁ Q₂ hcf
  refine ⟨h1, h2, h3, fun G₀ hG₀ ↦ by simp_rw [relativeRotationConfig_def]; exact h4 G₀ hG₀,
    ?_, ?_⟩
  · simpa using coveringDim_relativeRotationModuliImage_of_finrank_eq hd hdim
      (by omega : 2 ≤ 2) (by omega : 2 ≤ 2) hc hdes
  · simpa using localCoveringDim_relativeRotationModuliImage_of_finrank_eq hd hdim
      (by omega : 2 ≤ 2) (by omega : 2 ≤ 2) hc hdes

/-- Three-dimensional specialization of `simplexQuarticFamily_central`: two independently
rotated regular tetrahedra on
$S^1(V)$ ($\dim V = 3$) with unit masses have $8$ particles, central multiplier
$\lambda = -64 / 3$, and moduli covering and local covering dimension $3$. -/
theorem twoTetrahedraQuarticFamily_central {V : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V]
    (hdim : Module.finrank ℝ V = 3)
    {q : Fin 4 → V}
    (hq : ∀ i : Fin 4, ‖q i‖ = 1)
    (hinner : ∀ i j : Fin 4, i ≠ j → ⟪q i, q j⟫ = -1 / 3)
    (Q₁ Q₂ : TauCeti.specialOrthogonalGroup V)
    (hcf : IsCollisionFree
      (blockUnionConfig (fun a x ↦ soToLinearIsometryEquiv (![Q₁, Q₂] a) x)
        (fun _ : Fin 2 ↦ q))) :
    let qBlocks : Fin 2 → Fin 4 → V := fun _ ↦ q
    let hc : ∀ a : Fin 2, (0 : ℝ) < (fun _ : Fin 2 ↦ (1 : ℝ)) a := fun _ ↦ zero_lt_one
    let hdes := twoSimplexBlocks_design (by omega) hdim hq (by simpa using hinner)
    IsHomogeneousCentralConfigWith 4
      (blockUnionMass (fun _ : Fin 2 ↦ (1 : ℝ)) (fun _ : Fin 2 ↦ fun _ : Fin 4 ↦ (1 : ℝ)))
      (blockUnionConfig (fun a x ↦ soToLinearIsometryEquiv (![Q₁, Q₂] a) x) qBlocks)
      (-64 / 3) ∧
    IsOpen (genericRelativeRotationSet (by omega : 2 ≤ 2) qBlocks) ∧
    Dense (genericRelativeRotationSet (by omega : 2 ≤ 2) qBlocks) ∧
    (∀ G₀ ∈ genericRelativeRotationSet (by omega : 2 ≤ 2) qBlocks,
      {G ∈ genericRelativeRotationSet (by omega : 2 ≤ 2) qBlocks |
        IsWeightedSimilar
          (blockUnionMass (fun _ : Fin 2 ↦ (1 : ℝ)) (fun _ : Fin 2 ↦ fun _ : Fin 4 ↦ (1 : ℝ)))
          (relativeRotationConfig (by omega : 2 ≤ 2) qBlocks G)
          (relativeRotationConfig (by omega : 2 ≤ 2) qBlocks G₀)}.Finite) ∧
    coveringDim (relativeRotationModuliImage (by omega : 2 ≤ 2) (by omega : 2 ≤ 2) hc hdes) =
      ((3 : ℕ) : WithBot ℕ∞) ∧
    localCoveringDim
        (relativeRotationModuliImage (by omega : 2 ≤ 2) (by omega : 2 ≤ 2) hc hdes) =
      ((3 : ℕ) : WithBot ℕ∞) := by
  intro qBlocks hc hdes
  obtain ⟨h1, h2, h3, h4⟩ := twoTetrahedraQuarticFamily_core hdim hq hinner Q₁ Q₂ hcf
  refine ⟨h1, h2, h3, fun G₀ hG₀ ↦ by simp_rw [relativeRotationConfig_def]; exact h4 G₀ hG₀,
    ?_, ?_⟩
  · simpa using coveringDim_relativeRotationModuliImage_of_finrank_eq (by omega) hdim
      (by omega : 2 ≤ 2) (by omega : 2 ≤ 2) hc hdes
  · simpa using localCoveringDim_relativeRotationModuliImage_of_finrank_eq (by omega) hdim
      (by omega : 2 ≤ 2) (by omega : 2 ≤ 2) hc hdes

end SimplexQuarticFamily

/-! ### 2. Cross-polytope sextic families (Subsection 4.3) -/

section CrossPolytopeSexticFamily

/-- Sextic family from two cross-polytopes:
for $d = \dim V \ge 2$, $R = 1$, unit masses, and $Q_1, Q_2 \in SO(V)$, every collision-free union
$Q_1 C_d \cup Q_2 C_d$ is central for $\sigma = 6$ with $\lambda = -16(d + 3)$, open dense
generic relative orientations with finite similarity fibers, and moduli covering and local covering
dimension $d(d - 1)/2$. -/
theorem crossPolytopeSexticFamily_central {d : ℕ} {V : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V]
    (hd : 2 ≤ Module.finrank ℝ V) (hdim : Module.finrank ℝ V = d)
    (b : OrthonormalBasis (Fin d) ℝ V)
    (Q₁ Q₂ : TauCeti.specialOrthogonalGroup V)
    (hcf : IsCollisionFree
      (blockUnionConfig (fun a x ↦ soToLinearIsometryEquiv (![Q₁, Q₂] a) x)
        (fun _ : Fin 2 ↦ crossPolytopeVertices b 1))) :
    let qBlocks : Fin 2 → Fin (d + d) → V := fun _ ↦ crossPolytopeVertices b 1
    let mBlocks : Fin 2 → Fin (d + d) → ℝ := fun _ _ ↦ 1
    let cBlocks : Fin 2 → ℝ := fun _ ↦ 1
    let hc : ∀ a : Fin 2, 0 < cBlocks a := fun _ ↦ zero_lt_one
    let hdes := twoCrossPolytopeBlocks_design (hdim ▸ hd) b
    IsHomogeneousCentralConfigWith 6
      (blockUnionMass cBlocks mBlocks)
      (blockUnionConfig (fun a x ↦ soToLinearIsometryEquiv (![Q₁, Q₂] a) x) qBlocks)
      (-16 * ((d : ℝ) + 3)) ∧
    IsOpen (genericRelativeRotationSet (by omega : 2 ≤ 2) qBlocks) ∧
    Dense (genericRelativeRotationSet (by omega : 2 ≤ 2) qBlocks) ∧
    (∀ G₀ ∈ genericRelativeRotationSet (by omega : 2 ≤ 2) qBlocks,
      {G ∈ genericRelativeRotationSet (by omega : 2 ≤ 2) qBlocks |
        IsWeightedSimilar (blockUnionMass cBlocks mBlocks)
          (relativeRotationConfig (by omega : 2 ≤ 2) qBlocks G)
          (relativeRotationConfig (by omega : 2 ≤ 2) qBlocks G₀)}.Finite) ∧
    coveringDim (relativeRotationModuliImage (by omega : 2 ≤ 2) (by omega : 2 ≤ 3) hc hdes) =
      (((d * (d - 1) / 2 : ℕ) : WithBot ℕ∞)) ∧
    localCoveringDim
        (relativeRotationModuliImage (by omega : 2 ≤ 2) (by omega : 2 ≤ 3) hc hdes) =
      (((d * (d - 1) / 2 : ℕ) : WithBot ℕ∞)) := by
  intro qBlocks mBlocks cBlocks hc hdes
  obtain ⟨h1, h2, h3, h4⟩ := crossPolytopeSexticFamily_core hd hdim b Q₁ Q₂ hcf
  refine ⟨h1, h2, h3, fun G₀ hG₀ ↦ by simp_rw [relativeRotationConfig_def]; exact h4 G₀ hG₀,
    ?_, ?_⟩
  · simpa using coveringDim_relativeRotationModuliImage_of_finrank_eq hd hdim
      (by omega : 2 ≤ 2) (by omega : 2 ≤ 3) hc hdes
  · simpa using localCoveringDim_relativeRotationModuliImage_of_finrank_eq hd hdim
      (by omega : 2 ≤ 2) (by omega : 2 ≤ 3) hc hdes

/-- Three-dimensional specialization of `crossPolytopeSexticFamily_central`: two independently
rotated regular octahedra on
$S^1(V)$ ($\dim V = 3$) with unit masses have $12$ particles, central multiplier $\lambda = -96$,
and moduli covering and local covering dimension $3$. -/
theorem twoOctahedraSexticFamily_central {V : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V]
    (hdim : Module.finrank ℝ V = 3)
    (b : OrthonormalBasis (Fin 3) ℝ V)
    (Q₁ Q₂ : TauCeti.specialOrthogonalGroup V)
    (hcf : IsCollisionFree
      (blockUnionConfig (fun a x ↦ soToLinearIsometryEquiv (![Q₁, Q₂] a) x)
        (fun _ : Fin 2 ↦ crossPolytopeVertices b 1))) :
    let qBlocks : Fin 2 → Fin 6 → V := fun _ ↦ crossPolytopeVertices b 1
    let hc : ∀ a : Fin 2, (0 : ℝ) < (fun _ : Fin 2 ↦ (1 : ℝ)) a := fun _ ↦ zero_lt_one
    let hdes := twoCrossPolytopeBlocks_design (by omega : 2 ≤ 3) b
    IsHomogeneousCentralConfigWith 6
      (blockUnionMass (fun _ : Fin 2 ↦ (1 : ℝ)) (fun _ : Fin 2 ↦ fun _ : Fin 6 ↦ (1 : ℝ)))
      (blockUnionConfig (fun a x ↦ soToLinearIsometryEquiv (![Q₁, Q₂] a) x) qBlocks)
      (-96) ∧
    IsOpen (genericRelativeRotationSet (by omega : 2 ≤ 2) qBlocks) ∧
    Dense (genericRelativeRotationSet (by omega : 2 ≤ 2) qBlocks) ∧
    (∀ G₀ ∈ genericRelativeRotationSet (by omega : 2 ≤ 2) qBlocks,
      {G ∈ genericRelativeRotationSet (by omega : 2 ≤ 2) qBlocks |
        IsWeightedSimilar
          (blockUnionMass (fun _ : Fin 2 ↦ (1 : ℝ)) (fun _ : Fin 2 ↦ fun _ : Fin 6 ↦ (1 : ℝ)))
          (relativeRotationConfig (by omega : 2 ≤ 2) qBlocks G)
          (relativeRotationConfig (by omega : 2 ≤ 2) qBlocks G₀)}.Finite) ∧
    coveringDim (relativeRotationModuliImage (by omega : 2 ≤ 2) (by omega : 2 ≤ 3) hc hdes) =
      ((3 : ℕ) : WithBot ℕ∞) ∧
    localCoveringDim
        (relativeRotationModuliImage (by omega : 2 ≤ 2) (by omega : 2 ≤ 3) hc hdes) =
      ((3 : ℕ) : WithBot ℕ∞) := by
  intro qBlocks hc hdes
  obtain ⟨h1, h2, h3, h4⟩ := twoOctahedraSexticFamily_core hdim b Q₁ Q₂ hcf
  refine ⟨h1, h2, h3, fun G₀ hG₀ ↦ by simp_rw [relativeRotationConfig_def]; exact h4 G₀ hG₀,
    ?_, ?_⟩
  · simpa using coveringDim_relativeRotationModuliImage_of_finrank_eq (by omega) hdim
      (by omega : 2 ≤ 2) (by omega : 2 ≤ 3) hc hdes
  · simpa using localCoveringDim_relativeRotationModuliImage_of_finrank_eq (by omega) hdim
      (by omega : 2 ≤ 2) (by omega : 2 ≤ 3) hc hdes

end CrossPolytopeSexticFamily

/-! ### 3. Polygonal relative-rotation and multiparameter families (Corollaries 1.7--1.8) -/

section PolygonalAndPolytopeFamilies

/-- **Corollary 1.8(i)**: for $s \ge 2$,
$k \ge 2$, regular polygons $P_{n_a}$ with $n_a \ge k + 1$, common block masses $\mu_a > 0$,
and radius $R > 0$:
1. for arbitrary angles $\phi_1, \dots, \phi_s$, every collision-free union
   $\bigcup_{a=1}^s e^{i\phi_a} (R \cdot P_{n_a})$ is a central configuration for $\sigma = 2k$;
2. the generic relative-orientation set $\mathcal{U}_{\mathrm{rel}} \subset SO(\mathbb{C})^{s-1}$
   is open and dense with finite similarity fibers;
3. the moduli image `relativeRotationModuliImage` has `coveringDim` and `localCoveringDim` equal
   to $s - 1$. -/
theorem multiparameterPolygonalFamily_central {s k : ℕ} (hs : 2 ≤ s) (hk : 2 ≤ k)
    {n : Fin s → ℕ} (hn : ∀ a : Fin s, k + 1 ≤ n a)
    {μ : Fin s → ℝ} (hμ : ∀ a : Fin s, 0 < μ a)
    {R : ℝ} (hR : 0 < R) :
    let qBlocks : ∀ a : Fin s, Fin (n a) → ℂ := fun a j ↦ R • regularPolygon (n a) j
    let mBlocks : ∀ a : Fin s, Fin (n a) → ℝ := fun _ _ ↦ 1
    let hdes := polygonalBlocks_design hk hn hR
    (∀ (φ : Fin s → ℝ),
      IsCollisionFree
        (blockUnionConfig (fun a z ↦ Complex.exp ((φ a : ℂ) * Complex.I) * z) qBlocks) →
      IsHomogeneousCentralConfigWith (2 * k) (blockUnionMass μ mBlocks)
        (blockUnionConfig (fun a z ↦ Complex.exp ((φ a : ℂ) * Complex.I) * z) qBlocks)
        (evenDesignMultiplier 2 k (totalMass (blockUnionMass μ mBlocks)) R)) ∧
    IsOpen (genericRelativeRotationSet hs qBlocks) ∧
    Dense (genericRelativeRotationSet hs qBlocks) ∧
    (∀ G₀ ∈ genericRelativeRotationSet hs qBlocks,
      {G ∈ genericRelativeRotationSet hs qBlocks |
        IsWeightedSimilar (blockUnionMass μ mBlocks)
          (relativeRotationConfig hs qBlocks G)
          (relativeRotationConfig hs qBlocks G₀)}.Finite) ∧
    coveringDim (relativeRotationModuliImage hs hk hμ hdes) = (((s - 1 : ℕ) : WithBot ℕ∞)) ∧
    localCoveringDim (relativeRotationModuliImage hs hk hμ hdes) =
      (((s - 1 : ℕ) : WithBot ℕ∞)) := by
  intro qBlocks mBlocks hdes
  have hdim : Module.finrank ℝ ℂ = 2 := Complex.finrank_real_complex
  obtain ⟨h1, h2, h3, h4⟩ := multiparameterPolygonalFamily_core hs hk hn hμ hR
  refine ⟨h1, h2, h3, fun G₀ hG₀ ↦ by simp_rw [relativeRotationConfig_def]; exact h4 G₀ hG₀,
    ?_, ?_⟩
  · simpa using coveringDim_relativeRotationModuliImage_of_finrank_eq (by omega) hdim hs hk hμ hdes
  · simpa using
      localCoveringDim_relativeRotationModuliImage_of_finrank_eq (by omega) hdim hs hk hμ hdes

/-- **Corollary 1.7(i)**:
for $k \ge 2$, regular polygons $P_m$ and $P_n$ with $m \ge k + 1$ and $n \ge k + 1$, common
vertex masses $\mu_m, \mu_n > 0$, and radius $R > 0$:
1. for every relative angle $\phi \in \mathbb{R}$, every collision-free union
   $(R \cdot P_m) \cup e^{i\phi}(R \cdot P_n)$ is a central configuration for $\sigma = 2k$;
2. the generic relative-orientation set in $SO(\mathbb{C})^1$ is open and dense with finite
   similarity fibers, and the moduli image `relativeRotationModuliImage` has `coveringDim` and
   `localCoveringDim` equal to $1$. -/
theorem polygonalRelativeRotationFamily_central {k m n : ℕ} (hk : 2 ≤ k)
    (hm : k + 1 ≤ m) (hn : k + 1 ≤ n)
    {μm μn R : ℝ} (hμm : 0 < μm) (hμn : 0 < μn) (hR : 0 < R) :
    let qBlocks : ∀ a : Fin 2, Fin (![m, n] a) → ℂ := fun a j ↦ R • regularPolygon (![m, n] a) j
    let mBlocks : ∀ a : Fin 2, Fin (![m, n] a) → ℝ := fun _ _ ↦ 1
    let hc := fin2_vec_pos hμm hμn
    let hdes := polygonalBlocks_design hk (fin2_vec_le hm hn) hR
    (∀ (φ : ℝ),
      IsCollisionFree
        (blockUnionConfig (fun a z ↦ Complex.exp ((![0, φ] a : ℂ) * Complex.I) * z) qBlocks) →
      IsHomogeneousCentralConfigWith (2 * k) (blockUnionMass ![μm, μn] mBlocks)
        (blockUnionConfig (fun a z ↦ Complex.exp ((![0, φ] a : ℂ) * Complex.I) * z) qBlocks)
        (evenDesignMultiplier 2 k ((m : ℝ) * μm + (n : ℝ) * μn) R)) ∧
    IsOpen (genericRelativeRotationSet (by omega : 2 ≤ 2) qBlocks) ∧
    Dense (genericRelativeRotationSet (by omega : 2 ≤ 2) qBlocks) ∧
    (∀ G₀ ∈ genericRelativeRotationSet (by omega : 2 ≤ 2) qBlocks,
      {G ∈ genericRelativeRotationSet (by omega : 2 ≤ 2) qBlocks |
        IsWeightedSimilar (blockUnionMass ![μm, μn] mBlocks)
          (relativeRotationConfig (by omega : 2 ≤ 2) qBlocks G)
          (relativeRotationConfig (by omega : 2 ≤ 2) qBlocks G₀)}.Finite) ∧
    coveringDim (relativeRotationModuliImage (by omega : 2 ≤ 2) hk hc hdes) =
      ((1 : ℕ) : WithBot ℕ∞) ∧
    localCoveringDim (relativeRotationModuliImage (by omega : 2 ≤ 2) hk hc hdes) =
      ((1 : ℕ) : WithBot ℕ∞) := by
  intro qBlocks mBlocks hc hdes
  have hdim : Module.finrank ℝ ℂ = 2 := Complex.finrank_real_complex
  obtain ⟨h1, h2, h3, h4⟩ := polygonalRelativeRotationFamily_core hk hm hn hμm hμn hR
  refine ⟨h1, h2, h3, fun G₀ hG₀ ↦ by simp_rw [relativeRotationConfig_def]; exact h4 G₀ hG₀,
    ?_, ?_⟩
  · simpa using coveringDim_relativeRotationModuliImage_of_finrank_eq (by omega) hdim
      (by omega : 2 ≤ 2) hk hc hdes
  · simpa using localCoveringDim_relativeRotationModuliImage_of_finrank_eq (by omega) hdim
      (by omega : 2 ≤ 2) hk hc hdes

end PolygonalAndPolytopeFamilies

end Papers.arxiv_2610_04136
