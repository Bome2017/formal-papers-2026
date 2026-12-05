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

public import Papers.arxiv_2610_04136.ConcreteDesignFamilies
public import Papers.arxiv_2610_04136.PlanarPolygons
public import Papers.arxiv_2610_04136.PlatonicSimplexDesign
public import Papers.arxiv_2610_04136.RotatedDesignModuli

import Papers.arxiv_2610_04136.EvenPowerDesign
import Mathlib.Analysis.Complex.Isometry

/-!
# Core Regular Simplex, Cross-Polytope, and Polygonal Design Families

Core centrality, open/dense generic relative orientations, finite similarity fibers, and
general-$d$ non-vacuity witnesses for the regular-simplex, cross-polytope, and polygonal
multiparameter and relative-rotation families (Subsection 4.3, Corollary 1.7, and Corollary 1.8)
of `arXiv:2610.04136v1` (*Continuous Families
of Central Configurations for Even-Power Homogeneous Potentials* by Paweł Nurowski), without the
moduli covering-dimension theorems (see `PolygonalAndPolytopeFamilies` for the full statements
including `coveringDim` and `localCoveringDim`):

1. **Block design helpers and closed-form even multipliers**
   (`fin2_vec_pos`, `fin2_vec_le`, `twoSimplexBlocks_design`, `twoCrossPolytopeBlocks_design`,
   `polygonalBlocks_design`, `evenDesignMultiplier_at_two`, `evenDesignMultiplier_at_three`).
2. **Regular $d$-simplex quartic families**
   (`simplexQuarticFamily_core`, `twoTetrahedraQuarticFamily_core`): two independently rotated
   regular $d$-simplices on $S^1(V)$ ($d \ge 2$) yield central configurations for $\sigma = 4$ with
   $\lambda = -4(d + 1)^2 / d$ ($-64 / 3$ for $d = 3$), open dense generic relative orientations,
   and finite similarity fibers.
3. **Cross-polytope sextic families**
   (`crossPolytopeSexticFamily_core`, `twoOctahedraSexticFamily_core`): two independently rotated
   cross-polytopes $C_d \subset S^1(V)$ ($d \ge 2$) yield central configurations for $\sigma = 6$
   with $\lambda = -16(d + 3)$ ($-96$ for $d = 3$), open dense generic relative orientations, and
   finite similarity fibers.
4. **Polygonal relative-rotation and multiparameter families**
   (`complexRotationSO`, `soToLinearIsometryEquiv_complexRotationSO`,
   `multiparameterPolygonalFamily_core`, `polygonalRelativeRotationFamily_core`):
   Corollaries 1.7(i) and 1.8(i) with open, dense generic relative orientations and finite
   similarity fibers (for $d = 2$).
5. **General-$d$ and $3$-dimensional non-vacuity witnesses**
   (`exists_simplexQuartic_centralConfig`, `exists_twoTetrahedraQuartic_centralConfig`,
   `exists_crossPolytopeSextic_centralConfig`, `exists_twoOctahedraSextic_centralConfig`):
   collision-free rotated simplex and cross-polytope configurations inhabiting the quartic and
   sextic families in every dimension $d \ge 2$ and in $d = 3$.

## Main declarations

* `Papers.arxiv_2610_04136.fin2_vec_pos`,
  `Papers.arxiv_2610_04136.fin2_vec_le`,
  `Papers.arxiv_2610_04136.twoSimplexBlocks_design`,
  `Papers.arxiv_2610_04136.twoCrossPolytopeBlocks_design`,
  `Papers.arxiv_2610_04136.polygonalBlocks_design`.
* `Papers.arxiv_2610_04136.evenDesignMultiplier_at_two`,
  `Papers.arxiv_2610_04136.simplexQuarticFamily_core`,
  `Papers.arxiv_2610_04136.twoTetrahedraQuarticFamily_core`.
* `Papers.arxiv_2610_04136.evenDesignMultiplier_at_three`,
  `Papers.arxiv_2610_04136.crossPolytopeSexticFamily_core`,
  `Papers.arxiv_2610_04136.twoOctahedraSexticFamily_core`.
* `Papers.arxiv_2610_04136.complexRotationSO`,
  `Papers.arxiv_2610_04136.soToLinearIsometryEquiv_complexRotationSO`,
  `Papers.arxiv_2610_04136.multiparameterPolygonalFamily_core`,
  `Papers.arxiv_2610_04136.polygonalRelativeRotationFamily_core`.
* `Papers.arxiv_2610_04136.exists_simplexQuartic_centralConfig`,
  `Papers.arxiv_2610_04136.exists_twoTetrahedraQuartic_centralConfig`,
  `Papers.arxiv_2610_04136.exists_crossPolytopeSextic_centralConfig`,
  `Papers.arxiv_2610_04136.exists_twoOctahedraSextic_centralConfig`.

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

/-! ### 0. Reusable design-block witnesses for moduli statements -/

section BlockDesignHelpers

theorem fin2_vec_pos {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (i : Fin 2) : 0 < ![a, b] i := by
  fin_cases i <;> simpa

theorem fin2_vec_le {k a b : ℕ} (ha : k ≤ a) (hb : k ≤ b) (i : Fin 2) : k ≤ ![a, b] i := by
  fin_cases i <;> simpa

theorem twoSimplexBlocks_design {d : ℕ} {V : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V]
    (hd : 2 ≤ Module.finrank ℝ V) (hdim : Module.finrank ℝ V = d)
    {q : Fin (d + 1) → V} (hq : ∀ i : Fin (d + 1), ‖q i‖ = 1)
    (hinner : ∀ i j : Fin (d + 1), i ≠ j → ⟪q i, q j⟫ = -1 / (d : ℝ))
    (a : Fin 2) :
    IsWeightedSphericalDesign 1 2 (fun _ : Fin (d + 1) ↦ (1 : ℝ)) ((fun _ : Fin 2 ↦ q) a) :=
  isWeightedSphericalDesign_of_simplexInner hd hdim zero_lt_one hq fun i j hij ↦ by
    rw [one_pow]; exact hinner i j hij

theorem twoCrossPolytopeBlocks_design {d : ℕ} {V : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V] (hd : 2 ≤ d)
    (b : OrthonormalBasis (Fin d) ℝ V) (a : Fin 2) :
    IsWeightedSphericalDesign 1 3 (fun _ : Fin (d + d) ↦ (1 : ℝ))
      ((fun _ : Fin 2 ↦ crossPolytopeVertices b 1) a) :=
  isWeightedSphericalDesign_crossPolytope (by omega : 1 ≤ d) b zero_lt_one

theorem polygonalBlocks_design {s k : ℕ} (hk : 2 ≤ k) {n : Fin s → ℕ}
    (hn : ∀ a : Fin s, k + 1 ≤ n a) {R : ℝ} (hR : 0 < R) (a : Fin s) :
    IsWeightedSphericalDesign R k (fun _ : Fin (n a) ↦ (1 : ℝ))
      (fun j ↦ R • regularPolygon (n a) j) := by
  have hna := hn a
  exact isWeightedSphericalDesign_smul_radius
    (IsWeightedSphericalDesign.of_le
      (isWeightedSphericalDesign_regularPolygon (by omega : 1 ≤ n a)) (by omega)) hR

end BlockDesignHelpers

/-! ### 1. Regular $d$-simplex $2$-design and quartic families (Subsection 4.3) -/

section SimplexQuarticFamily

/-- Closed-form even design multiplier at $k = 2$ ($\sigma = 4$):
$\lambda_{d,2}(M, R) = -2 M R^2 \frac{d + 1}{d}$ for $d \ge 2$. -/
theorem evenDesignMultiplier_at_two {d : ℕ} (hd : 2 ≤ d) (M R : ℝ) :
    evenDesignMultiplier d 2 M R = -2 * M * R ^ 2 * (((d : ℝ) + 1) / (d : ℝ)) := by
  rw [evenDesignMultiplier_def]
  have hd_ne : (d : ℝ) ≠ 0 := by positivity
  have hd1_ne : (d : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ (d : ℝ) := Nat.cast_le.mpr hd; linarith
  have hnum : (ascPochhammer ℝ 2).eval (((d : ℝ) - 1) / 2) =
      (((d : ℝ) - 1) / 2) * (((d : ℝ) - 1) / 2 + 1) := by
    rw [ascPochhammer_succ_eval, ascPochhammer_one, Polynomial.eval_X]; push_cast; ring
  have hden : (ascPochhammer ℝ 2).eval ((d : ℝ) - 1) = ((d : ℝ) - 1) * ((d : ℝ) - 1 + 1) := by
    rw [ascPochhammer_succ_eval, ascPochhammer_one, Polynomial.eval_X]; push_cast; ring
  rw [hnum, hden]; norm_num; field_simp [hd_ne, hd1_ne]; ring

/-- Core quartic family from two regular $d$-simplices:
for $d = \dim V \ge 2$, $R = 1$, unit masses, and $Q_1, Q_2 \in SO(V)$, every collision-free union
$Q_1 \Delta_d \cup Q_2 \Delta_d$ is central for $\sigma = 4$ with $\lambda = -4(d + 1)^2 / d$,
and generic relative orientations are open and dense with finite similarity fibers. -/
theorem simplexQuarticFamily_core {d : ℕ} {V : Type*}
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
    IsHomogeneousCentralConfigWith 4
      (blockUnionMass cBlocks mBlocks)
      (blockUnionConfig (fun a x ↦ soToLinearIsometryEquiv (![Q₁, Q₂] a) x) qBlocks)
      (-4 * ((d : ℝ) + 1) ^ 2 / (d : ℝ)) ∧
    IsOpen (genericRelativeRotationSet (by omega : 2 ≤ 2) qBlocks) ∧
    Dense (genericRelativeRotationSet (by omega : 2 ≤ 2) qBlocks) ∧
    (∀ G₀ ∈ genericRelativeRotationSet (by omega : 2 ≤ 2) qBlocks,
      {G ∈ genericRelativeRotationSet (by omega : 2 ≤ 2) qBlocks |
        IsWeightedSimilar (blockUnionMass cBlocks mBlocks)
          (blockUnionConfig (fun a x ↦ soToLinearIsometryEquiv
            (liftRelativeRotations (by omega : 2 ≤ 2) G a) x) qBlocks)
          (blockUnionConfig (fun a x ↦ soToLinearIsometryEquiv
            (liftRelativeRotations (by omega : 2 ≤ 2) G₀ a) x) qBlocks)}.Finite) := by
  intro qBlocks mBlocks cBlocks
  let hc : ∀ a : Fin 2, 0 < cBlocks a := fun _ ↦ zero_lt_one
  let hdes := twoSimplexBlocks_design hd hdim hq hinner
  have hcc := relativeRotations_isHomogeneousCentralConfig hd (by omega : 1 ≤ 2) (by omega : 1 ≤ 2)
    hc hdes (Q := fun a ↦ soToLinearIsometryEquiv (![Q₁, Q₂] a)) hcf
  have hM : totalMass (blockUnionMass cBlocks mBlocks) = 2 * ((d : ℝ) + 1) := by
    rw [totalMass_def, ← (finBlockEquiv (fun _ : Fin 2 ↦ d + 1)).sum_comp, Fintype.sum_sigma]
    simp [cBlocks, mBlocks]; ring
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlam : evenDesignMultiplier (Module.finrank ℝ V) 2
      (totalMass (blockUnionMass cBlocks mBlocks)) 1 = -4 * ((d : ℝ) + 1) ^ 2 / (d : ℝ) := by
    rw [hdim, hM, evenDesignMultiplier_at_two (by omega : 2 ≤ d)]; field_simp [hd_pos.ne']; ring
  have h4 : (2 * (2 : ℕ) : ℝ) = 4 := by norm_num
  rw [h4, hlam] at hcc
  have hq_norm : ∀ (a : Fin 2) (i : Fin (d + 1)), ‖qBlocks a i‖ = 1 := fun _ i ↦ hq i
  exact ⟨hcc,
    isOpen_genericRelativeRotationSet (by omega : 2 ≤ 2) qBlocks,
    dense_genericRelativeRotationSet hd (by omega : 2 ≤ 2) zero_lt_one hq_norm,
    fun G₀ hG₀ ↦
      finite_relativeRotation_fiber (by omega : 2 ≤ 2) (by omega : 2 ≤ 2) hc hdes hG₀⟩

/-- Three-dimensional specialization of `simplexQuarticFamily_core`: two independently rotated
regular tetrahedra on
$S^1(V)$ ($\dim V = 3$) with unit masses have $8$ particles, central multiplier
$\lambda = -64 / 3$, and open dense generic relative orientations with finite similarity fibers. -/
theorem twoTetrahedraQuarticFamily_core {V : Type*}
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
          (blockUnionConfig (fun a x ↦ soToLinearIsometryEquiv
            (liftRelativeRotations (by omega : 2 ≤ 2) G a) x) qBlocks)
          (blockUnionConfig (fun a x ↦ soToLinearIsometryEquiv
            (liftRelativeRotations (by omega : 2 ≤ 2) G₀ a) x) qBlocks)}.Finite) := by
  obtain ⟨hcc, hopen, hdense, hfib⟩ :=
    simplexQuarticFamily_core (by omega) hdim hq (by simpa using hinner) Q₁ Q₂ hcf
  have hval : (-4 * (((3 : ℕ) : ℝ) + 1) ^ 2 / ((3 : ℕ) : ℝ)) = -64 / 3 := by norm_num
  rw [hval] at hcc
  exact ⟨hcc, hopen, hdense, hfib⟩

end SimplexQuarticFamily

/-! ### 2. Cross-polytope sextic families (Subsection 4.3) -/

section CrossPolytopeSexticFamily

/-- Closed-form even design multiplier at $k = 3$ ($\sigma = 6$):
$\lambda_{d,3}(M, R) = -4 M R^4 \frac{d + 3}{d}$ for $d \ge 2$. -/
theorem evenDesignMultiplier_at_three {d : ℕ} (hd : 2 ≤ d) (M R : ℝ) :
    evenDesignMultiplier d 3 M R = -4 * M * R ^ 4 * (((d : ℝ) + 3) / (d : ℝ)) := by
  rw [evenDesignMultiplier_def]
  have hd_ne : (d : ℝ) ≠ 0 := by positivity
  have hd1_ne : (d : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ (d : ℝ) := Nat.cast_le.mpr hd; linarith
  have hd2_ne : (d : ℝ) + 1 ≠ 0 := by positivity
  have hnum : (ascPochhammer ℝ 3).eval (((d : ℝ) - 1) / 2) =
      (((d : ℝ) - 1) / 2) * (((d : ℝ) + 1) / 2) * (((d : ℝ) + 3) / 2) := by
    rw [ascPochhammer_succ_eval, ascPochhammer_succ_eval, ascPochhammer_one, Polynomial.eval_X]
    push_cast; ring
  have hden : (ascPochhammer ℝ 3).eval ((d : ℝ) - 1) =
      ((d : ℝ) - 1) * (d : ℝ) * ((d : ℝ) + 1) := by
    rw [ascPochhammer_succ_eval, ascPochhammer_succ_eval, ascPochhammer_one, Polynomial.eval_X]
    push_cast; ring
  rw [hnum, hden]; field_simp [hd_ne, hd1_ne, hd2_ne]; ring

/-- Core sextic family from two cross-polytopes:
for $d = \dim V \ge 2$, $R = 1$, unit masses, and $Q_1, Q_2 \in SO(V)$, every collision-free union
$Q_1 C_d \cup Q_2 C_d$ is central for $\sigma = 6$ with $\lambda = -16(d + 3)$, and generic
relative orientations are open and dense with finite similarity fibers. -/
theorem crossPolytopeSexticFamily_core {d : ℕ} {V : Type*}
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
    IsHomogeneousCentralConfigWith 6
      (blockUnionMass cBlocks mBlocks)
      (blockUnionConfig (fun a x ↦ soToLinearIsometryEquiv (![Q₁, Q₂] a) x) qBlocks)
      (-16 * ((d : ℝ) + 3)) ∧
    IsOpen (genericRelativeRotationSet (by omega : 2 ≤ 2) qBlocks) ∧
    Dense (genericRelativeRotationSet (by omega : 2 ≤ 2) qBlocks) ∧
    (∀ G₀ ∈ genericRelativeRotationSet (by omega : 2 ≤ 2) qBlocks,
      {G ∈ genericRelativeRotationSet (by omega : 2 ≤ 2) qBlocks |
        IsWeightedSimilar (blockUnionMass cBlocks mBlocks)
          (blockUnionConfig (fun a x ↦ soToLinearIsometryEquiv
            (liftRelativeRotations (by omega : 2 ≤ 2) G a) x) qBlocks)
          (blockUnionConfig (fun a x ↦ soToLinearIsometryEquiv
            (liftRelativeRotations (by omega : 2 ≤ 2) G₀ a) x) qBlocks)}.Finite) := by
  intro qBlocks mBlocks cBlocks
  let hc : ∀ a : Fin 2, 0 < cBlocks a := fun _ ↦ zero_lt_one
  let hdes := twoCrossPolytopeBlocks_design (hdim ▸ hd) b
  have hcc := relativeRotations_isHomogeneousCentralConfig hd (by omega : 1 ≤ 2) (by omega : 1 ≤ 3)
    hc hdes (Q := fun a ↦ soToLinearIsometryEquiv (![Q₁, Q₂] a)) hcf
  have hM : totalMass (blockUnionMass cBlocks mBlocks) = 4 * (d : ℝ) := by
    rw [totalMass_def, ← (finBlockEquiv (fun _ : Fin 2 ↦ d + d)).sum_comp, Fintype.sum_sigma]
    simp [cBlocks, mBlocks]; ring
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlam : evenDesignMultiplier (Module.finrank ℝ V) 3
      (totalMass (blockUnionMass cBlocks mBlocks)) 1 = -16 * ((d : ℝ) + 3) := by
    rw [hdim, hM, evenDesignMultiplier_at_three (by omega : 2 ≤ d)]; field_simp [hd_pos.ne']; ring
  have h6 : (2 * (3 : ℕ) : ℝ) = 6 := by norm_num
  rw [h6, hlam] at hcc
  have hq_norm : ∀ (a : Fin 2) (i : Fin (d + d)), ‖qBlocks a i‖ = 1 :=
    fun _ ↦ norm_crossPolytopeVertices b zero_lt_one
  exact ⟨hcc,
    isOpen_genericRelativeRotationSet (by omega : 2 ≤ 2) qBlocks,
    dense_genericRelativeRotationSet hd (by omega : 2 ≤ 2) zero_lt_one hq_norm,
    fun G₀ hG₀ ↦
      finite_relativeRotation_fiber (by omega : 2 ≤ 2) (by omega : 2 ≤ 3) hc hdes hG₀⟩

/-- Three-dimensional specialization of `crossPolytopeSexticFamily_core`: two independently
rotated regular octahedra on
$S^1(V)$ ($\dim V = 3$) with unit masses have $12$ particles, central multiplier $\lambda = -96$,
and open dense generic relative orientations with finite similarity fibers. -/
theorem twoOctahedraSexticFamily_core {V : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V]
    (hdim : Module.finrank ℝ V = 3)
    (b : OrthonormalBasis (Fin 3) ℝ V)
    (Q₁ Q₂ : TauCeti.specialOrthogonalGroup V)
    (hcf : IsCollisionFree
      (blockUnionConfig (fun a x ↦ soToLinearIsometryEquiv (![Q₁, Q₂] a) x)
        (fun _ : Fin 2 ↦ crossPolytopeVertices b 1))) :
    let qBlocks : Fin 2 → Fin 6 → V := fun _ ↦ crossPolytopeVertices b 1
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
          (blockUnionConfig (fun a x ↦ soToLinearIsometryEquiv
            (liftRelativeRotations (by omega : 2 ≤ 2) G a) x) qBlocks)
          (blockUnionConfig (fun a x ↦ soToLinearIsometryEquiv
            (liftRelativeRotations (by omega : 2 ≤ 2) G₀ a) x) qBlocks)}.Finite) := by
  obtain ⟨hcc, hopen, hdense, hfib⟩ :=
    crossPolytopeSexticFamily_core (by omega) hdim b Q₁ Q₂ hcf
  have hval : (-16 * (((3 : ℕ) : ℝ) + 3)) = -96 := by norm_num
  rw [hval] at hcc
  exact ⟨hcc, hopen, hdense, hfib⟩

end CrossPolytopeSexticFamily

/-! ### 3. Polygonal relative-rotation and multiparameter families (Corollaries 1.7--1.8) and
non-vacuity witnesses -/

section PolygonalAndPolytopeFamilies

/-- Rotation by angle $\phi \in \mathbb{R}$ as an element of `TauCeti.specialOrthogonalGroup ℂ`. -/
def complexRotationSO (φ : ℝ) : TauCeti.specialOrthogonalGroup ℂ :=
  let u : Circle :=
    ⟨Complex.exp ((φ : ℂ) * Complex.I),
      mem_sphere_zero_iff_norm.mpr (Complex.norm_exp_ofReal_mul_I φ)⟩
  linearIsometryEquivToSO (rotation u) (by
    let b := Complex.orthonormalBasisOneI.toBasis
    have hb0 : b 0 = (1 : ℂ) := Complex.orthonormalBasisOneI.repr.injective (by
      ext i; fin_cases i <;> simp [b, Complex.orthonormalBasisOneI_repr_apply])
    have hb1 : b 1 = Complex.I := Complex.orthonormalBasisOneI.repr.injective (by
      ext i; fin_cases i <;> simp [b, Complex.orthonormalBasisOneI_repr_apply])
    have hr0 (z : ℂ) : b.repr z 0 = z.re := by simp [b]
    have hr1 (z : ℂ) : b.repr z 1 = z.im := by simp [b]
    have hrot (z : ℂ) : ((rotation u).toLinearEquiv : ℂ →ₗ[ℝ] ℂ) z = (u : ℂ) * z := rfl
    rw [← LinearMap.det_toMatrix b, Matrix.det_fin_two]
    simp only [LinearMap.toMatrix_apply, hrot, hb0, hb1, hr0, hr1, u, mul_one,
      Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, Complex.mul_re, Complex.mul_im,
      Complex.I_re, Complex.I_im, mul_zero]
    have htrig := Real.cos_sq_add_sin_sq φ
    linear_combination htrig)

@[simp]
theorem soToLinearIsometryEquiv_complexRotationSO (φ : ℝ) (z : ℂ) :
    soToLinearIsometryEquiv (complexRotationSO φ) z =
      Complex.exp ((φ : ℂ) * Complex.I) * z := by
  dsimp only [complexRotationSO]
  rw [soToLinearIsometryEquiv_linearIsometryEquivToSO]
  rfl

/-- **Core Corollary 1.8(i)**: for $s \ge 2$,
$k \ge 2$, regular polygons $P_{n_a}$ with $n_a \ge k + 1$, common block masses $\mu_a > 0$,
and radius $R > 0$:
1. for arbitrary angles $\phi_1, \dots, \phi_s$, every collision-free union
   $\bigcup_{a=1}^s e^{i\phi_a} (R \cdot P_{n_a})$ is a central configuration for $\sigma = 2k$;
2. the generic relative-orientation set $\mathcal{U}_{\mathrm{rel}} \subset SO(\mathbb{C})^{s-1}$
   is open and dense with finite similarity fibers. -/
theorem multiparameterPolygonalFamily_core {s k : ℕ} (hs : 2 ≤ s) (hk : 2 ≤ k)
    {n : Fin s → ℕ} (hn : ∀ a : Fin s, k + 1 ≤ n a)
    {μ : Fin s → ℝ} (hμ : ∀ a : Fin s, 0 < μ a)
    {R : ℝ} (hR : 0 < R) :
    let qBlocks : ∀ a : Fin s, Fin (n a) → ℂ := fun a j ↦ R • regularPolygon (n a) j
    let mBlocks : ∀ a : Fin s, Fin (n a) → ℝ := fun _ _ ↦ 1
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
          (blockUnionConfig
            (fun a x ↦ soToLinearIsometryEquiv (liftRelativeRotations hs G a) x) qBlocks)
          (blockUnionConfig
            (fun a x ↦ soToLinearIsometryEquiv (liftRelativeRotations hs G₀ a) x)
            qBlocks)}.Finite) := by
  intro qBlocks mBlocks
  let hdes := polygonalBlocks_design hk hn hR
  have hdim : Module.finrank ℝ ℂ = 2 := Complex.finrank_real_complex
  have hq_norm : ∀ a i, ‖qBlocks a i‖ = R := fun a i ↦ by
    dsimp only [qBlocks]; rw [norm_smul, Real.norm_of_nonneg hR.le, norm_regularPolygon, mul_one]
  refine ⟨fun φ hcf ↦ ?_,
    isOpen_genericRelativeRotationSet hs qBlocks,
    dense_genericRelativeRotationSet (by omega) hs hR hq_norm,
    fun G₀ hG₀ ↦ finite_relativeRotation_fiber hs hk hμ hdes hG₀⟩
  have hQ_eq :
      blockUnionConfig (fun a z ↦ Complex.exp ((φ a : ℂ) * Complex.I) * z) qBlocks =
        blockUnionConfig (fun a x ↦ soToLinearIsometryEquiv (complexRotationSO (φ a)) x)
          qBlocks := by
    ext p; obtain ⟨⟨a, j⟩, rfl⟩ := (finBlockEquiv n).surjective p
    simp [blockUnionConfig_finBlockEquiv]
  have hcc := relativeRotations_isHomogeneousCentralConfig (by omega) (by omega : 1 ≤ s)
    (by omega : 1 ≤ k) hμ hdes
    (Q := fun a ↦ soToLinearIsometryEquiv (complexRotationSO (φ a))) (hQ_eq ▸ hcf)
  rw [hdim, ← hQ_eq] at hcc; exact hcc

/-- **Core Corollary 1.7(i)**:
for $k \ge 2$, regular polygons $P_m$ and $P_n$ with $m \ge k + 1$ and $n \ge k + 1$, common
vertex masses $\mu_m, \mu_n > 0$, and radius $R > 0$:
1. for every relative angle $\phi \in \mathbb{R}$, every collision-free union
   $(R \cdot P_m) \cup e^{i\phi}(R \cdot P_n)$ is a central configuration for $\sigma = 2k$;
2. the generic relative-orientation set in $SO(\mathbb{C})^1$ is open and dense with finite
   similarity fibers. -/
theorem polygonalRelativeRotationFamily_core {k m n : ℕ} (hk : 2 ≤ k)
    (hm : k + 1 ≤ m) (hn : k + 1 ≤ n)
    {μm μn R : ℝ} (hμm : 0 < μm) (hμn : 0 < μn) (hR : 0 < R) :
    let qBlocks : ∀ a : Fin 2, Fin (![m, n] a) → ℂ := fun a j ↦ R • regularPolygon (![m, n] a) j
    let mBlocks : ∀ a : Fin 2, Fin (![m, n] a) → ℝ := fun _ _ ↦ 1
    (∀ (φ : ℝ),
      IsCollisionFree
        (blockUnionConfig
          (fun a z ↦ Complex.exp ((![0, φ] a : ℂ) * Complex.I) * z) qBlocks) →
      IsHomogeneousCentralConfigWith (2 * k) (blockUnionMass ![μm, μn] mBlocks)
        (blockUnionConfig (fun a z ↦ Complex.exp ((![0, φ] a : ℂ) * Complex.I) * z) qBlocks)
        (evenDesignMultiplier 2 k ((m : ℝ) * μm + (n : ℝ) * μn) R)) ∧
    IsOpen (genericRelativeRotationSet (by omega : 2 ≤ 2) qBlocks) ∧
    Dense (genericRelativeRotationSet (by omega : 2 ≤ 2) qBlocks) ∧
    (∀ G₀ ∈ genericRelativeRotationSet (by omega : 2 ≤ 2) qBlocks,
      {G ∈ genericRelativeRotationSet (by omega : 2 ≤ 2) qBlocks |
        IsWeightedSimilar (blockUnionMass ![μm, μn] mBlocks)
          (blockUnionConfig (fun a x ↦ soToLinearIsometryEquiv
            (liftRelativeRotations (by omega : 2 ≤ 2) G a) x) qBlocks)
          (blockUnionConfig (fun a x ↦ soToLinearIsometryEquiv
            (liftRelativeRotations (by omega : 2 ≤ 2) G₀ a) x) qBlocks)}.Finite) := by
  obtain ⟨hcent, hopen, hdense, hfib⟩ := multiparameterPolygonalFamily_core
    (by omega : 2 ≤ 2) hk (n := ![m, n]) (fin2_vec_le hm hn) (μ := ![μm, μn])
    (fin2_vec_pos hμm hμn) hR
  have hM :
      totalMass (blockUnionMass ![μm, μn] (fun (a : Fin 2) (_ : Fin (![m, n] a)) ↦ (1 : ℝ))) =
        (m : ℝ) * μm + (n : ℝ) * μn := by
    rw [totalMass_def, ← (finBlockEquiv ![m, n]).sum_comp, Fintype.sum_sigma]
    simp_rw [blockUnionMass_finBlockEquiv, mul_one, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    rw [Fin.sum_univ_two]; simp
  refine ⟨fun φ hcf ↦ ?_, hopen, hdense, hfib⟩
  have h1 := hcent ![0, φ] hcf; rw [hM] at h1; exact h1

/-- General-$d$ non-vacuity witness for `simplexQuarticFamily_core`: every Euclidean space $V$
of dimension $d \ge 2$ admits a regular $d$-simplex $q$ on $S^1(V)$ and rotations
$Q_1, Q_2 \in SO(V)$ yielding a collision-free quartic central configuration with
$\lambda = -4(d + 1)^2 / d$. -/
theorem exists_simplexQuartic_centralConfig {d : ℕ} (hd : 2 ≤ d) {V : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V] (hdim : Module.finrank ℝ V = d) :
    ∃ (q : Fin (d + 1) → V) (Q₁ Q₂ : TauCeti.specialOrthogonalGroup V),
      IsCollisionFree
        (blockUnionConfig (fun a x ↦ soToLinearIsometryEquiv (![Q₁, Q₂] a) x)
          (fun _ : Fin 2 ↦ q)) ∧
      IsHomogeneousCentralConfigWith 4
        (blockUnionMass (fun _ : Fin 2 ↦ (1 : ℝ)) (fun _ : Fin 2 ↦ fun _ : Fin (d + 1) ↦ (1 : ℝ)))
        (blockUnionConfig (fun a x ↦ soToLinearIsometryEquiv (![Q₁, Q₂] a) x) (fun _ : Fin 2 ↦ q))
        (-4 * ((d : ℝ) + 1) ^ 2 / (d : ℝ)) := by
  obtain ⟨q, hq, hinner⟩ := exists_regularSimplex_on_sphere hd hdim
  have hcf_q : IsCollisionFree q := isCollisionFree_iff.mpr fun i j hij heq ↦ by
    have h0 := congrArg (fun v ↦ ⟪q i, v⟫) heq
    rw [real_inner_self_eq_norm_sq, hq i, hinner i j hij] at h0
    have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
    have hmul := congrArg ((d : ℝ) * ·) h0
    field_simp [hd_pos.ne'] at hmul
    linarith
  obtain ⟨Q, _, hQgen⟩ := dense_iff_inter_open.mp
    (dense_genericRotationSet (V := V) (by omega) zero_lt_one (q := fun _ : Fin 2 ↦ q)
      fun _ ↦ hq) Set.univ isOpen_univ ⟨fun _ ↦ 1, trivial⟩
  have hcf := isCollisionFree_of_mem_genericRotationSet (fun _ : Fin 2 ↦ hcf_q) hQgen
  have hQ_eq : (![Q 0, Q 1] : Fin 2 → TauCeti.specialOrthogonalGroup V) = Q :=
    funext fun a ↦ by fin_cases a <;> rfl
  rw [← hQ_eq] at hcf
  exact ⟨q, Q 0, Q 1, hcf,
    (simplexQuarticFamily_core (by omega) hdim hq hinner (Q 0) (Q 1) hcf).1⟩

/-- Non-vacuity witness for `twoTetrahedraQuarticFamily_core`: every $3$-dimensional inner
product space admits a regular tetrahedron $q$ on $S^1(V)$ and rotations $Q_1, Q_2 \in SO(V)$
yielding a collision-free quartic central configuration with $\lambda = -64 / 3$. -/
theorem exists_twoTetrahedraQuartic_centralConfig {V : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V] (hdim : Module.finrank ℝ V = 3) :
    ∃ (q : Fin 4 → V) (Q₁ Q₂ : TauCeti.specialOrthogonalGroup V),
      IsCollisionFree
        (blockUnionConfig (fun a x ↦ soToLinearIsometryEquiv (![Q₁, Q₂] a) x) (fun _ : Fin 2 ↦ q)) ∧
      IsHomogeneousCentralConfigWith 4
        (blockUnionMass (fun _ : Fin 2 ↦ (1 : ℝ)) (fun _ : Fin 2 ↦ fun _ : Fin 4 ↦ (1 : ℝ)))
        (blockUnionConfig (fun a x ↦ soToLinearIsometryEquiv (![Q₁, Q₂] a) x) (fun _ : Fin 2 ↦ q))
        (-64 / 3) := by
  obtain ⟨q, Q₁, Q₂, hcf, hcc⟩ := exists_simplexQuartic_centralConfig (by omega : 2 ≤ 3) hdim
  have hval : (-4 * (((3 : ℕ) : ℝ) + 1) ^ 2 / ((3 : ℕ) : ℝ)) = -64 / 3 := by norm_num
  rw [hval] at hcc
  exact ⟨q, Q₁, Q₂, hcf, hcc⟩

/-- General-$d$ non-vacuity witness for `crossPolytopeSexticFamily_core`: every $d$-dimensional
($d \ge 2$) inner product space with an orthonormal basis admits rotations $Q_1, Q_2 \in SO(V)$
yielding a collision-free sextic central configuration of two cross-polytopes with
$\lambda = -16(d + 3)$. -/
theorem exists_crossPolytopeSextic_centralConfig {d : ℕ} (hd : 2 ≤ d) {V : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V] (hdim : Module.finrank ℝ V = d)
    (b : OrthonormalBasis (Fin d) ℝ V) :
    ∃ Q₁ Q₂ : TauCeti.specialOrthogonalGroup V,
      IsCollisionFree
        (blockUnionConfig (fun a x ↦ soToLinearIsometryEquiv (![Q₁, Q₂] a) x)
          (fun _ : Fin 2 ↦ crossPolytopeVertices b 1)) ∧
      IsHomogeneousCentralConfigWith 6
        (blockUnionMass (fun _ : Fin 2 ↦ (1 : ℝ)) (fun _ : Fin 2 ↦ fun _ : Fin (d + d) ↦ (1 : ℝ)))
        (blockUnionConfig (fun a x ↦ soToLinearIsometryEquiv (![Q₁, Q₂] a) x)
          (fun _ : Fin 2 ↦ crossPolytopeVertices b 1))
        (-16 * ((d : ℝ) + 3)) := by
  let q := crossPolytopeVertices b 1
  have hq : ∀ (a : Fin 2) (i : Fin (d + d)), ‖q i‖ = 1 :=
    fun _ ↦ norm_crossPolytopeVertices b zero_lt_one
  obtain ⟨Q, _, hQgen⟩ := dense_iff_inter_open.mp
    (dense_genericRotationSet (V := V) (by omega) zero_lt_one (q := fun _ : Fin 2 ↦ q) hq)
    Set.univ isOpen_univ ⟨fun _ ↦ 1, trivial⟩
  have hcf := isCollisionFree_of_mem_genericRotationSet
    (fun _ : Fin 2 ↦ isCollisionFree_crossPolytopeVertices b zero_lt_one) hQgen
  have hQ_eq : (![Q 0, Q 1] : Fin 2 → TauCeti.specialOrthogonalGroup V) = Q :=
    funext fun a ↦ by fin_cases a <;> rfl
  rw [← hQ_eq] at hcf
  exact ⟨Q 0, Q 1, hcf,
    (crossPolytopeSexticFamily_core (by omega) hdim b (Q 0) (Q 1) hcf).1⟩

/-- Non-vacuity witness for `twoOctahedraSexticFamily_core`: every $3$-dimensional inner product
space with an orthonormal basis admits rotations $Q_1, Q_2 \in SO(V)$ yielding a collision-free
sextic central configuration of two regular octahedra with $\lambda = -96$. -/
theorem exists_twoOctahedraSextic_centralConfig {V : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V] (hdim : Module.finrank ℝ V = 3)
    (b : OrthonormalBasis (Fin 3) ℝ V) :
    ∃ Q₁ Q₂ : TauCeti.specialOrthogonalGroup V,
      IsCollisionFree
        (blockUnionConfig (fun a x ↦ soToLinearIsometryEquiv (![Q₁, Q₂] a) x)
          (fun _ : Fin 2 ↦ crossPolytopeVertices b 1)) ∧
      IsHomogeneousCentralConfigWith 6
        (blockUnionMass (fun _ : Fin 2 ↦ (1 : ℝ)) (fun _ : Fin 2 ↦ fun _ : Fin 6 ↦ (1 : ℝ)))
        (blockUnionConfig (fun a x ↦ soToLinearIsometryEquiv (![Q₁, Q₂] a) x)
          (fun _ : Fin 2 ↦ crossPolytopeVertices b 1))
        (-96) := by
  obtain ⟨Q₁, Q₂, hcf, hcc⟩ := exists_crossPolytopeSextic_centralConfig (by omega : 2 ≤ 3) hdim b
  have hval : (-16 * (((3 : ℕ) : ℝ) + 3)) = -96 := by norm_num
  rw [hval] at hcc
  exact ⟨Q₁, Q₂, hcf, hcc⟩

end PolygonalAndPolytopeFamilies

end Papers.arxiv_2610_04136
