module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhaowei Liu, Long Jin, Andrew McBride,
   Weicheng Huang, Tiantang Yu, Peiliang Bian, Paul Steinmann, "Unveiling the Multiphysics
   Complexity: An Isogeometric Framework for Inducing Bifurcation and Tracing Post-Buckling
   Paths in Electroelastic Thin Shells", arXiv:2606.30674 (arXiv:2606.30674v1),
   https://arxiv.org/abs/2606.30674v1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.ContinuumStrain
public import PaperLib.Analysis.PDE.ConvectiveCurl
public import PaperLib.Analysis.PDE.PiolaNullLagrangian
public import PaperLib.Geometry.Euclidean.SignedDistance.Differential
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.FDeriv.Comp
import TauCeti.Analysis.Calculus.FDeriv.ContinuousLinearMap
import TauCeti.Analysis.Calculus.FDeriv.Matrix

/-!
# Three-Dimensional Electroelasticity, Referential Pull-Backs, and Invariant Electric Energy

This module formalizes the three-dimensional continuum electroelasticity foundation and the
Cayley–Hamilton invariant electric energy derivation from `arXiv:2606.30674v1` using canonical
`PaperLib` spatial differential operators (`TauCeti.PDE.spatialGrad`, `TauCeti.PDE.spatialDiv`,
`TauCeti.PDE.spatialCurl`) and Euclidean outer/matrix products (`EuclideanGeometry.outerProd`,
`EuclideanGeometry.matVecMul`). All results in this module are proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2606_30674.layerDiff`, `Papers.arxiv_2606_30674.newtonIncrementUpdate`,
  `Papers.arxiv_2606_30674.surroundingFreeSpace`.
- `Papers.arxiv_2606_30674.electricFieldFromPotential`,
  `Papers.arxiv_2606_30674.SatisfiesFaradayLaw`, `Papers.arxiv_2606_30674.SatisfiesGaussLaw`,
  `Papers.arxiv_2606_30674.spatialDisplacement`,
  `Papers.arxiv_2606_30674.spatialCurl_electricFieldFromPotential_eq_zero`.
- `Papers.arxiv_2606_30674.rightCauchyGreen`, `Papers.arxiv_2606_30674.pullbackDisplacement`,
  `Papers.arxiv_2606_30674.pullbackElectricField`,
  `Papers.arxiv_2606_30674.pullbackPolarization`, `Papers.arxiv_2606_30674.pullbackPotential`,
  `Papers.arxiv_2606_30674.electricFieldFromPotential_pullbackPotential`,
  `Papers.arxiv_2606_30674.spatialCurl_pullbackElectricField_eq_zero`,
  `Papers.arxiv_2606_30674.spatialDiv_pullbackDisplacement_eq_det_mul_spatialDiv`,
  `Papers.arxiv_2606_30674.referential_constitutive_eq`,
  `Papers.arxiv_2606_30674.freeSpace_referential_constitutive_eq`.
- `Papers.arxiv_2606_30674.mechInvariant1`–`Papers.arxiv_2606_30674.elecInvariant6`,
  `Papers.arxiv_2606_30674.totalEnergyDensity`,
  `Papers.arxiv_2606_30674.electricEnergyDensity`,
  `Papers.arxiv_2606_30674.electricEnergyDensity_rightCauchyGreen_pullbackElectricField`,
  `Papers.arxiv_2606_30674.cayley_hamilton_fin3`,
  `Papers.arxiv_2606_30674.inv_eq_of_mechInvariant3_eq_one`,
  `Papers.arxiv_2606_30674.frobInner_outerProd_inv_eq_invariants`,
  `Papers.arxiv_2606_30674.electricEnergyDensity_eq_invariants`.

## Source correspondence

Corresponds to `dielectric_shells.tex`:
- Notations (`\label{sec:notations}`, lines 276–296) and Section 1.1 (`\label{sec:dielectricity}`,
  lines 309–322): `layerDiff`, `newtonIncrementUpdate`, `surroundingFreeSpace`.
- Sections 1.2–1.3 (Eqs. 1–4, lines 329–351): `TauCeti.PDE.spatialGrad`,
  `TauCeti.PDE.spatialDiv`, `TauCeti.PDE.spatialCurl`, `electricFieldFromPotential`,
  `SatisfiesFaradayLaw`, `SatisfiesGaussLaw`, `spatialDisplacement`.
- Section 1.4 (Eqs. 5–10, lines 352–384): `rightCauchyGreen`, `pullbackDisplacement`,
  `pullbackElectricField`, `pullbackPolarization`, `pullbackPotential`, referential Faraday and
  Gauss laws, and referential dielectric and free-space constitutive equations.
- Section 1.5 & Appendix A (`\label{sec:strain_energy}`, Eqs. 11–16, lines 385–444;
  `\label{app:elec_energy_invariants}`, Eqs. A.1–A.6, lines 1562–1596): six invariants
  $I_1,\dots,I_6$, orthogonal isotropy, $3 \times 3$ Cayley–Hamilton theorem, incompressible
  tensor inverse, and invariant electric energy density.

## Formalization Notes

None in Section 1 or Appendix A.
-/

public section

namespace Papers.arxiv_2606_30674

open scoped Matrix Topology
open Filter

/-! ### Notations, surrounding free-space domain, and Euclidean vector–tensor operations -/

/-- Physical potential difference $\Delta\Phi = \Phi_{\mathrm{top}} - \Phi_{\mathrm{bot}}$
between the upper and lower surfaces of a thin dielectric shell. -/
def layerDiff (Φtop Φbot : ℝ) : ℝ := Φtop - Φbot
theorem layerDiff_def : layerDiff = fun Φtop Φbot ↦ Φtop - Φbot := by rfl
@[simp] theorem layerDiff_apply (Φtop Φbot : ℝ) : layerDiff Φtop Φbot = Φtop - Φbot := by rfl
theorem layerDiff_swap (Φtop Φbot : ℝ) : layerDiff Φbot Φtop = -layerDiff Φtop Φbot := by
  simp [neg_sub]

/-- Single Newton–Raphson increment accumulation update
$\widetilde{\Delta} u + \widetilde{\delta} u$. -/
def newtonIncrementUpdate {E : Type*} [Add E] (Δu δu : E) : E := Δu + δu
theorem newtonIncrementUpdate_def {E : Type*} [Add E] :
    newtonIncrementUpdate (E := E) = fun Δu δu ↦ Δu + δu := by rfl
@[simp] theorem newtonIncrementUpdate_apply {E : Type*} [Add E] (Δu δu : E) :
    newtonIncrementUpdate Δu δu = Δu + δu := by rfl

theorem newtonAccumulatedIncrement_eq_sum {E : Type*} [AddCommMonoid E] (δu : ℕ → E) :
    ∀ k : ℕ, Nat.rec (0 : E) (fun n acc ↦ newtonIncrementUpdate acc (δu n)) k =
      ∑ j ∈ Finset.range k, δu j
  | 0 => by simp
  | k + 1 => by
    change newtonIncrementUpdate (Nat.rec (0 : E) _ k) (δu k) = _
    rw [newtonIncrementUpdate_apply, newtonAccumulatedIncrement_eq_sum δu k, Finset.sum_range_succ]

/-- Surrounding free-space region $\Omega' = (\mathcal{V} \setminus \Omega) \cup \partial\Omega$
for an elastomer domain $\Omega$ inside an ambient region $\mathcal{V}$. -/
def surroundingFreeSpace (V Ω : Set (EuclideanSpace ℝ (Fin 3))) :
    Set (EuclideanSpace ℝ (Fin 3)) := (V \ Ω) ∪ frontier Ω
theorem surroundingFreeSpace_def (V Ω : Set (EuclideanSpace ℝ (Fin 3))) :
    surroundingFreeSpace V Ω = (V \ Ω) ∪ frontier Ω := by rfl
@[simp] theorem mem_surroundingFreeSpace_iff
    {V Ω : Set (EuclideanSpace ℝ (Fin 3))} {x : EuclideanSpace ℝ (Fin 3)} :
    x ∈ surroundingFreeSpace V Ω ↔ x ∈ V \ Ω ∨ x ∈ frontier Ω := by rfl
theorem sdiff_subset_surroundingFreeSpace (V Ω : Set (EuclideanSpace ℝ (Fin 3))) :
    V \ Ω ⊆ surroundingFreeSpace V Ω := by
  rw [surroundingFreeSpace_def]; exact Set.subset_union_left
theorem frontier_subset_surroundingFreeSpace (V Ω : Set (EuclideanSpace ℝ (Fin 3))) :
    frontier Ω ⊆ surroundingFreeSpace V Ω := by
  rw [surroundingFreeSpace_def]; exact Set.subset_union_right
theorem sdiff_closure_subset_surroundingFreeSpace (V Ω : Set (EuclideanSpace ℝ (Fin 3))) :
    V \ closure Ω ⊆ surroundingFreeSpace V Ω := by
  rw [surroundingFreeSpace_def]
  exact (Set.sdiff_subset_sdiff_right subset_closure).trans Set.subset_union_left

theorem surroundingFreeSpace_disjoint_interior (V Ω : Set (EuclideanSpace ℝ (Fin 3))) :
    Disjoint (surroundingFreeSpace V Ω) (interior Ω) := by
  rw [surroundingFreeSpace_def, Set.disjoint_iff]
  rintro x ⟨hx | hx, hint⟩
  · exact hx.2 (interior_subset hint)
  · exact hx.2 hint

theorem surroundingFreeSpace_subset_of_isClosed {V Ω : Set (EuclideanSpace ℝ (Fin 3))}
    (hΩV : Ω ⊆ V) (hV : IsClosed V) : surroundingFreeSpace V Ω ⊆ V := by
  rw [surroundingFreeSpace_def]
  exact Set.union_subset Set.sdiff_subset fun _ hx ↦ hV.closure_subset (closure_mono hΩV hx.1)

theorem frobInner_outerProd_left (u v : EuclideanSpace ℝ (Fin 3))
    (M : Matrix (Fin 3) (Fin 3) ℝ) :
    Matrix.frobInner (EuclideanGeometry.outerProd u v) M =
      inner ℝ u (EuclideanGeometry.matVecMul M v) := by
  rw [Matrix.frobInner_eq_sum, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [EuclideanGeometry.outerProd_apply, RCLike.inner_apply, conj_trivial,
    EuclideanGeometry.matVecMul_apply, Finset.sum_mul]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

theorem frobInner_outerProd_right (M : Matrix (Fin 3) (Fin 3) ℝ)
    (u v : EuclideanSpace ℝ (Fin 3)) :
    Matrix.frobInner M (EuclideanGeometry.outerProd u v) =
      inner ℝ u (EuclideanGeometry.matVecMul M v) := by
  rw [Matrix.frobInner_comm, frobInner_outerProd_left]

/-! ### Spatial electrostatic governing equations and dielectric constitutive law -/

private lemma euclidean3_eq_sum_single (v : EuclideanSpace ℝ (Fin 3)) :
    v = ∑ i : Fin 3, v i • EuclideanSpace.single i (1 : ℝ) := by ext j; simp [Pi.single_apply]

private lemma clm_apply_eq_sum_single {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (L : EuclideanSpace ℝ (Fin 3) →L[ℝ] G) (v : EuclideanSpace ℝ (Fin 3)) :
    L v = ∑ i : Fin 3, v i • L (EuclideanSpace.single i (1 : ℝ)) := by
  conv_lhs => rw [euclidean3_eq_sum_single v]
  simp [map_sum, map_smul]

private lemma spatialCurl_eq_zero_of_symm
    {E : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} {x : EuclideanSpace ℝ (Fin 3)}
    (h : ∀ j k : Fin 3, PaperLib.Analysis.PDE.partialDeriv j (fun y ↦ E y k) x =
      PaperLib.Analysis.PDE.partialDeriv k (fun y ↦ E y j) x) :
    TauCeti.PDE.spatialCurl E x = 0 := by
  ext i; fin_cases i
  · simp [TauCeti.PDE.spatialCurl_apply_zero, h 1 2]
  · simp [TauCeti.PDE.spatialCurl_apply_one, h 2 0]
  · simp [TauCeti.PDE.spatialCurl_apply_two, h 0 1]

theorem inner_spatialGrad_left (Φ : EuclideanSpace ℝ (Fin 3) → ℝ)
    (x v : EuclideanSpace ℝ (Fin 3)) :
    inner ℝ (PaperLib.Analysis.PDE.spatialGrad Φ x) v = fderiv ℝ Φ x v := by
  rw [clm_apply_eq_sum_single (fderiv ℝ Φ x) v, PiLp.inner_apply]
  exact Finset.sum_congr rfl fun i _ ↦ by
    simp [RCLike.inner_apply, smul_eq_mul, PaperLib.Analysis.PDE.spatialGrad_apply,
      PaperLib.Analysis.PDE.partialDeriv_apply]

theorem inner_spatialGrad_right (Φ : EuclideanSpace ℝ (Fin 3) → ℝ)
    (x v : EuclideanSpace ℝ (Fin 3)) :
    inner ℝ v (PaperLib.Analysis.PDE.spatialGrad Φ x) = fderiv ℝ Φ x v := by
  rw [real_inner_comm, inner_spatialGrad_left]

/-- Electric field $\mathbf{E}(x) = -\nabla\Phi(x)$ generated by a scalar potential $\Phi$. -/
noncomputable def electricFieldFromPotential (Φ : EuclideanSpace ℝ (Fin 3) → ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  -PaperLib.Analysis.PDE.spatialGrad Φ x
theorem electricFieldFromPotential_def (Φ : EuclideanSpace ℝ (Fin 3) → ℝ) :
    electricFieldFromPotential Φ = fun x ↦ -PaperLib.Analysis.PDE.spatialGrad Φ x := by rfl
theorem electricFieldFromPotential_eq (Φ : EuclideanSpace ℝ (Fin 3) → ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) :
    electricFieldFromPotential Φ x = -PaperLib.Analysis.PDE.spatialGrad Φ x := by rfl
@[simp] theorem electricFieldFromPotential_apply (Φ : EuclideanSpace ℝ (Fin 3) → ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) (i : Fin 3) :
    electricFieldFromPotential Φ x i = -fderiv ℝ Φ x (EuclideanSpace.single i 1) := by
  rfl

/-- Electrostatic Faraday law $\nabla \times \mathbf{E} = \mathbf{0}$ on a spatial domain $V$. -/
def SatisfiesFaradayLaw (E : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (V : Set (EuclideanSpace ℝ (Fin 3))) : Prop := ∀ x ∈ V, TauCeti.PDE.spatialCurl E x = 0
theorem satisfiesFaradayLaw_def :
    SatisfiesFaradayLaw = fun E V ↦ ∀ x ∈ V, TauCeti.PDE.spatialCurl E x = 0 := by rfl
@[simp] theorem satisfiesFaradayLaw_iff
    {E : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {V : Set (EuclideanSpace ℝ (Fin 3))} :
    SatisfiesFaradayLaw E V ↔ ∀ x ∈ V, TauCeti.PDE.spatialCurl E x = 0 := by rfl

/-- Charge-free electrostatic Gauss law $\nabla \cdot \mathbf{D} = 0$ on a domain $V$. -/
def SatisfiesGaussLaw (D : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (V : Set (EuclideanSpace ℝ (Fin 3))) : Prop :=
  ∀ x ∈ V, PaperLib.Analysis.PDE.spatialDiv D x = 0
theorem satisfiesGaussLaw_def :
    SatisfiesGaussLaw = fun D V ↦ ∀ x ∈ V, PaperLib.Analysis.PDE.spatialDiv D x = 0 := by rfl
@[simp] theorem satisfiesGaussLaw_iff
    {D : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {V : Set (EuclideanSpace ℝ (Fin 3))} :
    SatisfiesGaussLaw D V ↔ ∀ x ∈ V, PaperLib.Analysis.PDE.spatialDiv D x = 0 := by rfl

/-- Irrotationality of a scalar-potential electric field under symmetric second derivatives. -/
theorem spatialCurl_electricFieldFromPotential_eq_zero_of_isSymmSndFDerivAt
    {Φ : EuclideanSpace ℝ (Fin 3) → ℝ} {x : EuclideanSpace ℝ (Fin 3)}
    (hdΦ : DifferentiableAt ℝ (fderiv ℝ Φ) x) (hsymm : IsSymmSndFDerivAt ℝ Φ x) :
    TauCeti.PDE.spatialCurl (electricFieldFromPotential Φ) x = 0 := by
  refine spatialCurl_eq_zero_of_symm fun j k ↦ ?_
  have hpart (a b : Fin 3) :
      PaperLib.Analysis.PDE.partialDeriv a (fun y ↦ electricFieldFromPotential Φ y b) x =
        -fderiv ℝ (fderiv ℝ Φ) x (EuclideanSpace.single a 1) (EuclideanSpace.single b 1) := by
    rw [PaperLib.Analysis.PDE.partialDeriv_apply]
    simp only [electricFieldFromPotential_apply]
    have hg := hdΦ.clm_apply (differentiableAt_const (EuclideanSpace.single b 1))
    rw [hg.hasFDerivAt.fun_neg.fderiv, neg_apply, TauCeti.fderiv_clm_apply_const_apply hdΦ]
  rw [hpart j k, hpart k j, hsymm (EuclideanSpace.single j 1) (EuclideanSpace.single k 1)]

/-- Irrotationality $\nabla \times (-\nabla\Phi)(x) = \mathbf{0}$ for any $C^2$ potential. -/
theorem spatialCurl_electricFieldFromPotential_eq_zero
    {Φ : EuclideanSpace ℝ (Fin 3) → ℝ} {x : EuclideanSpace ℝ (Fin 3)} (hΦ : ContDiffAt ℝ 2 Φ x) :
    TauCeti.PDE.spatialCurl (electricFieldFromPotential Φ) x = 0 :=
  spatialCurl_electricFieldFromPotential_eq_zero_of_isSymmSndFDerivAt
    ((hΦ.fderiv_right (by norm_num)).differentiableAt one_ne_zero)
    (hΦ.isSymmSndFDerivAt (by norm_num))

theorem satisfiesFaradayLaw_electricFieldFromPotential
    {Φ : EuclideanSpace ℝ (Fin 3) → ℝ} {V : Set (EuclideanSpace ℝ (Fin 3))}
    (hΦ : ∀ x ∈ V, ContDiffAt ℝ 2 Φ x) :
    SatisfiesFaradayLaw (electricFieldFromPotential Φ) V :=
  fun x hx ↦ spatialCurl_electricFieldFromPotential_eq_zero (hΦ x hx)

/-- Spatial dielectric constitutive relation $\mathbf{D} = \varepsilon \mathbf{E} + \mathbf{P}$. -/
noncomputable def spatialDisplacement (ε : ℝ)
    (E P : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) := ε • E + P
theorem spatialDisplacement_def : spatialDisplacement = fun ε E P ↦ ε • E + P := by rfl
theorem spatialDisplacement_eq (ε : ℝ) (E P : EuclideanSpace ℝ (Fin 3)) :
    spatialDisplacement ε E P = ε • E + P := by rfl
@[simp] theorem spatialDisplacement_apply (ε : ℝ)
    (E P : EuclideanSpace ℝ (Fin 3)) (i : Fin 3) :
    spatialDisplacement ε E P i = ε * E i + P i := by rfl
@[simp] theorem spatialDisplacement_zero_polarization (ε : ℝ) (E : EuclideanSpace ℝ (Fin 3)) :
    spatialDisplacement ε E 0 = ε • E := by simp [spatialDisplacement_eq]

/-! ### Finite-deformation pull-back transformations and referential electrostatics -/

/-- Right Cauchy–Green deformation tensor $\mathbf{C} = \mathbf{F}^{\mathsf{T}}\mathbf{F}$,
canonically specializing `Matrix.rightCauchyGreen` to three dimensions. -/
abbrev rightCauchyGreen (F : Matrix (Fin 3) (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.rightCauchyGreen F
theorem rightCauchyGreen_def (F : Matrix (Fin 3) (Fin 3) ℝ) : rightCauchyGreen F = Fᵀ * F :=
  Matrix.rightCauchyGreen_def F
theorem isSymm_rightCauchyGreen (F : Matrix (Fin 3) (Fin 3) ℝ) :
    (rightCauchyGreen F).IsSymm := Matrix.isSymm_rightCauchyGreen F
theorem transpose_rightCauchyGreen (F : Matrix (Fin 3) (Fin 3) ℝ) :
    (rightCauchyGreen F)ᵀ = rightCauchyGreen F := Matrix.isSymm_rightCauchyGreen F
theorem det_rightCauchyGreen (F : Matrix (Fin 3) (Fin 3) ℝ) :
    (rightCauchyGreen F).det = F.det ^ 2 := by
  rw [rightCauchyGreen_def, Matrix.det_mul, Matrix.det_transpose, sq]
theorem posDef_rightCauchyGreen {F : Matrix (Fin 3) (Fin 3) ℝ} (hF : F.det ≠ 0) :
    (rightCauchyGreen F).PosDef := Matrix.posDef_rightCauchyGreen_iff_det_ne_zero.mpr hF
theorem inv_rightCauchyGreen (F : Matrix (Fin 3) (Fin 3) ℝ) :
    (rightCauchyGreen F)⁻¹ = F⁻¹ * (Fᵀ)⁻¹ := by rw [rightCauchyGreen_def, Matrix.mul_inv_rev]

/-- Piola flux pull-back $\bar{\mathbf{D}} = \mathcal{J}\mathbf{F}^{-1}\mathbf{D}$ of the spatial
electric displacement vector. -/
noncomputable def pullbackDisplacement (F : Matrix (Fin 3) (Fin 3) ℝ)
    (D : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  F.det • EuclideanGeometry.matVecMul F⁻¹ D
theorem pullbackDisplacement_def (F : Matrix (Fin 3) (Fin 3) ℝ) (D : EuclideanSpace ℝ (Fin 3)) :
    pullbackDisplacement F D = F.det • EuclideanGeometry.matVecMul F⁻¹ D := by rfl
@[simp] theorem pullbackDisplacement_apply (F : Matrix (Fin 3) (Fin 3) ℝ)
    (D : EuclideanSpace ℝ (Fin 3)) (α : Fin 3) :
    pullbackDisplacement F D α = F.det * ∑ i : Fin 3, F⁻¹ α i * D i := by
  simp [pullbackDisplacement_def]

theorem pullbackDisplacement_eq_matVecMul_cofactor3_transpose
    {F : Matrix (Fin 3) (Fin 3) ℝ} (hF : F.det ≠ 0) (D : EuclideanSpace ℝ (Fin 3)) :
    pullbackDisplacement F D = EuclideanGeometry.matVecMul (Matrix.cofactor3 F)ᵀ D := by
  have hinv : F.det • F⁻¹ = (Matrix.cofactor3 F)ᵀ := by
    rw [Matrix.inv_def, smul_smul, Ring.inverse_eq_inv', mul_inv_cancel₀ hF, one_smul,
      Matrix.cofactor3_def, Matrix.transpose_transpose]
  rw [pullbackDisplacement_def, ← EuclideanGeometry.smul_matVecMul, hinv]

/-- Covariant pull-back $\bar{\mathbf{E}} = \mathbf{F}^{\mathsf{T}}\mathbf{E}$ of the spatial
electric field vector. -/
noncomputable def pullbackElectricField (F : Matrix (Fin 3) (Fin 3) ℝ)
    (E : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  EuclideanGeometry.matVecMul Fᵀ E
theorem pullbackElectricField_def (F : Matrix (Fin 3) (Fin 3) ℝ) (E : EuclideanSpace ℝ (Fin 3)) :
    pullbackElectricField F E = EuclideanGeometry.matVecMul Fᵀ E := by rfl
@[simp] theorem pullbackElectricField_apply (F : Matrix (Fin 3) (Fin 3) ℝ)
    (E : EuclideanSpace ℝ (Fin 3)) (α : Fin 3) :
    pullbackElectricField F E α = ∑ i : Fin 3, F i α * E i := by simp [pullbackElectricField_def]
@[simp] theorem pullbackElectricField_zero (F : Matrix (Fin 3) (Fin 3) ℝ) :
    pullbackElectricField F 0 = 0 := by simp [pullbackElectricField_def]
@[simp] theorem pullbackElectricField_add (F : Matrix (Fin 3) (Fin 3) ℝ)
    (E₁ E₂ : EuclideanSpace ℝ (Fin 3)) :
    pullbackElectricField F (E₁ + E₂) =
      pullbackElectricField F E₁ + pullbackElectricField F E₂ := by simp [pullbackElectricField_def]
@[simp] theorem pullbackElectricField_smul (F : Matrix (Fin 3) (Fin 3) ℝ)
    (c : ℝ) (E : EuclideanSpace ℝ (Fin 3)) :
    pullbackElectricField F (c • E) = c • pullbackElectricField F E := by
  simp [pullbackElectricField_def]

/-- Covariant pull-back $\bar{\mathbf{P}} = \mathbf{F}^{\mathsf{T}}\mathbf{P}$ of the spatial
polarization vector. -/
noncomputable def pullbackPolarization (F : Matrix (Fin 3) (Fin 3) ℝ)
    (P : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) := pullbackElectricField F P
theorem pullbackPolarization_def (F : Matrix (Fin 3) (Fin 3) ℝ) (P : EuclideanSpace ℝ (Fin 3)) :
    pullbackPolarization F P = EuclideanGeometry.matVecMul Fᵀ P := by rfl
theorem pullbackPolarization_eq_pullbackElectricField (F : Matrix (Fin 3) (Fin 3) ℝ)
    (P : EuclideanSpace ℝ (Fin 3)) : pullbackPolarization F P = pullbackElectricField F P := by
  rfl
@[simp] theorem pullbackPolarization_apply (F : Matrix (Fin 3) (Fin 3) ℝ)
    (P : EuclideanSpace ℝ (Fin 3)) (α : Fin 3) :
    pullbackPolarization F P α = ∑ i : Fin 3, F i α * P i := by simp [pullbackPolarization_def]
@[simp] theorem pullbackPolarization_zero (F : Matrix (Fin 3) (Fin 3) ℝ) :
    pullbackPolarization F 0 = 0 := by simp [pullbackPolarization_def]

/-- Referential electrostatic potential
$\bar{\Phi}(\bar{\mathbf{r}}) = \Phi(\boldsymbol{\chi}(\bar{\mathbf{r}}))$ pulled back along a
deformation map $\boldsymbol{\chi}$. -/
def pullbackPotential (χ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (Φ : EuclideanSpace ℝ (Fin 3) → ℝ) (xbar : EuclideanSpace ℝ (Fin 3)) : ℝ := Φ (χ xbar)
theorem pullbackPotential_def (χ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (Φ : EuclideanSpace ℝ (Fin 3) → ℝ) : pullbackPotential χ Φ = fun xbar ↦ Φ (χ xbar) := by rfl
@[simp] theorem pullbackPotential_apply
    (χ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (Φ : EuclideanSpace ℝ (Fin 3) → ℝ) (xbar : EuclideanSpace ℝ (Fin 3)) :
    pullbackPotential χ Φ xbar = Φ (χ xbar) := by rfl

private noncomputable def coordCLM3 (i : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ :=
  EuclideanSpace.proj i

private lemma differentiableAt_deformationGrad3_apply
    {χ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {xbar : EuclideanSpace ℝ (Fin 3)} (hχ : ContDiffAt ℝ 2 χ xbar) (i α : Fin 3) :
    DifferentiableAt ℝ (fun y ↦ Matrix.deformationGrad3 χ y i α) xbar := by
  have hχi : ContDiffAt ℝ 2 (fun z ↦ χ z i) xbar :=
    (coordCLM3 i).contDiff.contDiffAt.fun_comp xbar hχ
  have hDi : ContDiffAt ℝ 1 (fderiv ℝ fun z ↦ χ z i) xbar := hχi.fderiv_right (by norm_num)
  exact (hDi.clm_apply contDiffAt_const).differentiableAt one_ne_zero

private lemma deformationGrad3_apply_of_differentiableAt
    {χ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {xbar : EuclideanSpace ℝ (Fin 3)} (hχ : DifferentiableAt ℝ χ xbar) (i α : Fin 3) :
    Matrix.deformationGrad3 χ xbar i α =
      (fderiv ℝ χ xbar (EuclideanSpace.single α 1)) i := by
  have hcomp : HasFDerivAt (fun z ↦ (coordCLM3 i) (χ z))
      ((coordCLM3 i).comp (fderiv ℝ χ xbar)) xbar :=
    (coordCLM3 i).hasFDerivAt.comp xbar hχ.hasFDerivAt
  exact congrArg (fun L : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ ↦ L (EuclideanSpace.single α 1))
    hcomp.fderiv

private lemma fderiv_comp_coord_deformationGrad3
    {χ G : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {xbar : EuclideanSpace ℝ (Fin 3)}
    (hχ : DifferentiableAt ℝ χ xbar) (hG : DifferentiableAt ℝ G (χ xbar)) (m β : Fin 3) :
    fderiv ℝ (fun y ↦ G (χ y) m) xbar (EuclideanSpace.single β 1) =
      ∑ n : Fin 3, fderiv ℝ (fun z ↦ G z m) (χ xbar) (EuclideanSpace.single n 1) *
        Matrix.deformationGrad3 χ xbar n β := by
  have hGm : DifferentiableAt ℝ (fun z ↦ G z m) (χ xbar) :=
    ((coordCLM3 m).hasFDerivAt.comp (χ xbar) hG.hasFDerivAt).differentiableAt
  have hchain : fderiv ℝ (fun y ↦ G (χ y) m) xbar (EuclideanSpace.single β 1) =
      fderiv ℝ (fun z ↦ G z m) (χ xbar) (fderiv ℝ χ xbar (EuclideanSpace.single β 1)) := by
    change fderiv ℝ ((fun z ↦ G z m) ∘ χ) xbar (EuclideanSpace.single β 1) = _
    rw [fderiv_comp xbar hGm hχ, ContinuousLinearMap.comp_apply]
  rw [hchain, clm_apply_eq_sum_single (fderiv ℝ (fun z ↦ G z m) (χ xbar))]
  exact Finset.sum_congr rfl fun n _ ↦ by
    rw [← deformationGrad3_apply_of_differentiableAt hχ n β, smul_eq_mul, mul_comm]

theorem spatialGrad_pullbackPotential
    {χ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {Φ : EuclideanSpace ℝ (Fin 3) → ℝ} {xbar : EuclideanSpace ℝ (Fin 3)}
    (hχ : DifferentiableAt ℝ χ xbar) (hΦ : DifferentiableAt ℝ Φ (χ xbar)) :
    PaperLib.Analysis.PDE.spatialGrad (pullbackPotential χ Φ) xbar =
      EuclideanGeometry.matVecMul (Matrix.deformationGrad3 χ xbar)ᵀ
        (PaperLib.Analysis.PDE.spatialGrad Φ (χ xbar)) := by
  ext α
  simp only [PaperLib.Analysis.PDE.spatialGrad_apply, PaperLib.Analysis.PDE.partialDeriv_apply,
    EuclideanGeometry.matVecMul_apply, Matrix.transpose_apply]
  have hchain : fderiv ℝ (pullbackPotential χ Φ) xbar (EuclideanSpace.single α 1) =
      fderiv ℝ Φ (χ xbar) (fderiv ℝ χ xbar (EuclideanSpace.single α 1)) := by
    change fderiv ℝ (Φ ∘ χ) xbar (EuclideanSpace.single α 1) = _
    rw [fderiv_comp xbar hΦ hχ, ContinuousLinearMap.comp_apply]
  rw [hchain, clm_apply_eq_sum_single (fderiv ℝ Φ (χ xbar))]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [← deformationGrad3_apply_of_differentiableAt hχ i α, smul_eq_mul]

/-- Referential potential-field compatibility $-\bar{\nabla}\bar{\Phi}(\bar{\mathbf{r}}) =
\mathbf{F}(\bar{\mathbf{r}})^{\mathsf{T}}(-\nabla\Phi(\boldsymbol{\chi}(\bar{\mathbf{r}})))$. -/
theorem electricFieldFromPotential_pullbackPotential
    {χ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {Φ : EuclideanSpace ℝ (Fin 3) → ℝ} {xbar : EuclideanSpace ℝ (Fin 3)}
    (hχ : DifferentiableAt ℝ χ xbar) (hΦ : DifferentiableAt ℝ Φ (χ xbar)) :
    electricFieldFromPotential (pullbackPotential χ Φ) xbar =
      pullbackElectricField (Matrix.deformationGrad3 χ xbar)
        (electricFieldFromPotential Φ (χ xbar)) := by
  rw [electricFieldFromPotential_eq, electricFieldFromPotential_eq, pullbackElectricField_def,
    spatialGrad_pullbackPotential hχ hΦ, EuclideanGeometry.matVecMul_neg]

private lemma fderiv_coord_symm_of_spatialCurl_eq_zero
    {E : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {x : EuclideanSpace ℝ (Fin 3)} (hcurl : TauCeti.PDE.spatialCurl E x = 0) (n m : Fin 3) :
    fderiv ℝ (fun z ↦ E z m) x (EuclideanSpace.single n 1) =
      fderiv ℝ (fun z ↦ E z n) x (EuclideanSpace.single m 1) := by
  have h0 : TauCeti.PDE.spatialCurl E x 0 = 0 := by rw [hcurl]; rfl
  have h1 : TauCeti.PDE.spatialCurl E x 1 = 0 := by rw [hcurl]; rfl
  have h2 : TauCeti.PDE.spatialCurl E x 2 = 0 := by rw [hcurl]; rfl
  rw [TauCeti.PDE.spatialCurl_apply_zero, PaperLib.Analysis.PDE.partialDeriv_apply,
    PaperLib.Analysis.PDE.partialDeriv_apply, sub_eq_zero] at h0
  rw [TauCeti.PDE.spatialCurl_apply_one, PaperLib.Analysis.PDE.partialDeriv_apply,
    PaperLib.Analysis.PDE.partialDeriv_apply, sub_eq_zero] at h1
  rw [TauCeti.PDE.spatialCurl_apply_two, PaperLib.Analysis.PDE.partialDeriv_apply,
    PaperLib.Analysis.PDE.partialDeriv_apply, sub_eq_zero] at h2
  fin_cases n <;> fin_cases m
  · rfl
  · exact h2
  · exact h1.symm
  · exact h2.symm
  · rfl
  · exact h0
  · exact h1
  · exact h0.symm
  · rfl

/-- Referential Faraday law $\bar{\nabla} \times \bar{\mathbf{E}}(\bar{\mathbf{r}}) = \mathbf{0}$
for the covariant pull-back of any differentiable curl-free spatial field along a $C^2$
deformation. -/
theorem spatialCurl_pullbackElectricField_eq_zero
    {χ E : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {xbar : EuclideanSpace ℝ (Fin 3)}
    (hχ : ContDiffAt ℝ 2 χ xbar) (hE : DifferentiableAt ℝ E (χ xbar))
    (hcurl : TauCeti.PDE.spatialCurl E (χ xbar) = 0) :
    TauCeti.PDE.spatialCurl
        (fun y ↦ pullbackElectricField (Matrix.deformationGrad3 χ y) (E (χ y))) xbar =
      0 := by
  have hχd : DifferentiableAt ℝ χ xbar := hχ.differentiableAt (by norm_num)
  have hFsymm (m β γ : Fin 3) :
      fderiv ℝ (fun y ↦ Matrix.deformationGrad3 χ y m γ) xbar (EuclideanSpace.single β 1) =
        fderiv ℝ (fun y ↦ Matrix.deformationGrad3 χ y m β) xbar (EuclideanSpace.single γ 1) := by
    have hχm : ContDiffAt ℝ 2 (fun z ↦ χ z m) xbar :=
      (coordCLM3 m).contDiff.contDiffAt.fun_comp xbar hχ
    have hDm : DifferentiableAt ℝ (fderiv ℝ fun z ↦ χ z m) xbar :=
      (hχm.fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).differentiableAt one_ne_zero
    simp only [Matrix.deformationGrad3_apply]
    rw [TauCeti.fderiv_clm_apply_const_apply hDm, TauCeti.fderiv_clm_apply_const_apply hDm]
    exact hχm.isSymmSndFDerivAt (by norm_num) _ _
  have hEcomp (m : Fin 3) : DifferentiableAt ℝ (fun y ↦ E (χ y) m) xbar :=
    (((coordCLM3 m).hasFDerivAt.comp (χ xbar) hE.hasFDerivAt).comp xbar
      hχd.hasFDerivAt).differentiableAt
  have hpart (β γ : Fin 3) :
      PaperLib.Analysis.PDE.partialDeriv β
          (fun y ↦ pullbackElectricField (Matrix.deformationGrad3 χ y) (E (χ y)) γ) xbar =
        ∑ m : Fin 3,
          (fderiv ℝ (fun y ↦ Matrix.deformationGrad3 χ y m γ) xbar
              (EuclideanSpace.single β 1) * E (χ xbar) m +
            Matrix.deformationGrad3 χ xbar m γ *
              ∑ n : Fin 3, fderiv ℝ (fun z ↦ E z m) (χ xbar) (EuclideanSpace.single n 1) *
                Matrix.deformationGrad3 χ xbar n β) := by
    rw [PaperLib.Analysis.PDE.partialDeriv_apply]
    have hfun : (fun y ↦ pullbackElectricField (Matrix.deformationGrad3 χ y) (E (χ y)) γ) =
        fun y ↦ ∑ m : Fin 3, Matrix.deformationGrad3 χ y m γ * E (χ y) m := by
      ext y; simp [pullbackElectricField_apply]
    have hd := HasFDerivAt.fun_sum (u := Finset.univ) fun m _ ↦
      (differentiableAt_deformationGrad3_apply hχ m γ).hasFDerivAt.fun_mul (hEcomp m).hasFDerivAt
    rw [hfun, hd.fderiv]; simp only [sum_apply, add_apply, smul_apply, smul_eq_mul]
    exact Finset.sum_congr rfl fun m _ ↦ by
      rw [fderiv_comp_coord_deformationGrad3 hχd hE m β]; ring
  refine spatialCurl_eq_zero_of_symm fun β γ ↦ ?_
  rw [hpart β γ, hpart γ β, Finset.sum_add_distrib, Finset.sum_add_distrib]
  congr 1
  · exact Finset.sum_congr rfl fun m _ ↦ by rw [hFsymm m β γ]
  · simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun n _ ↦ Finset.sum_congr rfl fun m _ ↦ ?_
    rw [fderiv_coord_symm_of_spatialCurl_eq_zero hcurl n m]; ring

theorem spatialCurl_pullbackElectricField_electricFieldFromPotential_eq_zero
    {χ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {Φ : EuclideanSpace ℝ (Fin 3) → ℝ} {xbar : EuclideanSpace ℝ (Fin 3)}
    (hχ : ContDiffAt ℝ 2 χ xbar) (hΦ : ContDiffAt ℝ 2 Φ (χ xbar)) :
    TauCeti.PDE.spatialCurl
        (fun y ↦ pullbackElectricField (Matrix.deformationGrad3 χ y)
          (electricFieldFromPotential Φ (χ y))) xbar = 0 := by
  have hdΦ : ContDiffAt ℝ 1 (fderiv ℝ Φ) (χ xbar) := hΦ.fderiv_right (by norm_num)
  have hEdiff : DifferentiableAt ℝ (electricFieldFromPotential Φ) (χ xbar) := by
    have hfun : electricFieldFromPotential Φ = fun z ↦
        ∑ i : Fin 3, (-fderiv ℝ Φ z (EuclideanSpace.single i 1)) •
          EuclideanSpace.single i (1 : ℝ) := funext fun z ↦ by
      simpa [electricFieldFromPotential_apply] using
        euclidean3_eq_sum_single (electricFieldFromPotential Φ z)
    rw [hfun]
    exact DifferentiableAt.fun_sum fun i _ ↦
      (((hdΦ.clm_apply contDiffAt_const).differentiableAt one_ne_zero).neg).smul_const _
  exact spatialCurl_pullbackElectricField_eq_zero hχ hEdiff
    (spatialCurl_electricFieldFromPotential_eq_zero hΦ)

/-- Three-dimensional Piola divergence identity
$\bar{\nabla} \cdot [(\mathrm{cof}\,\mathbf{F})^{\mathsf{T}}(\mathbf{D} \circ \boldsymbol{\chi})]
= (\det \mathbf{F}) (\nabla \cdot \mathbf{D}) \circ \boldsymbol{\chi}$ for $C^2$ deformations. -/
theorem spatialDiv_cofactor3_deformationGrad3_comp
    {χ D : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {xbar : EuclideanSpace ℝ (Fin 3)}
    (hχ : ContDiffAt ℝ 2 χ xbar) (hD : DifferentiableAt ℝ D (χ xbar)) :
    PaperLib.Analysis.PDE.spatialDiv
        (fun y ↦ EuclideanGeometry.matVecMul
          (Matrix.cofactor3 (Matrix.deformationGrad3 χ y))ᵀ (D (χ y))) xbar =
      (Matrix.deformationGrad3 χ xbar).det * PaperLib.Analysis.PDE.spatialDiv D (χ xbar) := by
  have hχd : DifferentiableAt ℝ χ xbar := hχ.differentiableAt (by norm_num)
  have hAdjDiff (α j : Fin 3) :
      DifferentiableAt ℝ
        (fun y ↦ (Matrix.cofactor3 (Matrix.deformationGrad3 χ y))ᵀ α j) xbar :=
    Matrix.differentiableAt_adjugate_apply (Matrix.deformationGrad3 χ) xbar
      (differentiableAt_deformationGrad3_apply hχ) α j
  have hDcomp (j : Fin 3) : DifferentiableAt ℝ (fun y ↦ D (χ y) j) xbar :=
    (((coordCLM3 j).hasFDerivAt.comp (χ xbar) hD.hasFDerivAt).comp xbar
      hχd.hasFDerivAt).differentiableAt
  have hpiola := Matrix.sum_fderiv_mulVec_eq_trace_of_sum_fderiv_eq_zero
    (fun y ↦ (Matrix.cofactor3 (Matrix.deformationGrad3 χ y))ᵀ)
    (fun y j ↦ D (χ y) j) (fun α ↦ EuclideanSpace.single α 1) xbar hAdjDiff hDcomp
    (fun j ↦ Matrix.sum_fderiv_cofactor3_deformationGrad3_eq_zero hχ j)
  rw [PaperLib.Analysis.PDE.spatialDiv_apply]
  have hlhs : (∑ α : Fin 3, PaperLib.Analysis.PDE.partialDeriv α
      (fun y ↦ EuclideanGeometry.matVecMul
        (Matrix.cofactor3 (Matrix.deformationGrad3 χ y))ᵀ (D (χ y)) α) xbar) =
      ∑ α : Fin 3, fderiv ℝ
        (fun y ↦ ((Matrix.cofactor3 (Matrix.deformationGrad3 χ y))ᵀ *ᵥ fun j ↦ D (χ y) j) α)
        xbar (EuclideanSpace.single α 1) := by
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    rw [PaperLib.Analysis.PDE.partialDeriv_apply]
    have hfun : (fun y ↦ EuclideanGeometry.matVecMul
        (Matrix.cofactor3 (Matrix.deformationGrad3 χ y))ᵀ (D (χ y)) α) =
        fun y ↦ ((Matrix.cofactor3 (Matrix.deformationGrad3 χ y))ᵀ *ᵥ fun j ↦ D (χ y) j) α := by
      ext y; simp [EuclideanGeometry.matVecMul_apply, Matrix.mulVec, dotProduct]
    rw [hfun]
  rw [hlhs, hpiola]
  have hJ : Matrix.of (fun j α ↦ fderiv ℝ (fun y ↦ D (χ y) j) xbar (EuclideanSpace.single α 1)) =
      Matrix.deformationGrad3 D (χ xbar) * Matrix.deformationGrad3 χ xbar := by
    ext j α; simp only [Matrix.of_apply, Matrix.mul_apply, Matrix.deformationGrad3_apply]
    exact fderiv_comp_coord_deformationGrad3 hχd hD j α
  rw [hJ, ← Matrix.mul_assoc, Matrix.trace_mul_comm, ← Matrix.mul_assoc,
    Matrix.mul_cofactor3_transpose, Matrix.smul_mul, Matrix.one_mul, Matrix.trace_smul,
    smul_eq_mul, PaperLib.Analysis.PDE.spatialDiv_apply]
  simp only [PaperLib.Analysis.PDE.partialDeriv_apply]; rfl

/-- Referential Gauss divergence transformation
$\bar{\nabla} \cdot \bar{\mathbf{D}}(\bar{\mathbf{r}}) =
\mathcal{J}(\bar{\mathbf{r}}) \, (\nabla \cdot \mathbf{D})(\boldsymbol{\chi}(\bar{\mathbf{r}}))$
for a $C^2$ deformation with $\det \mathbf{F}(\bar{\mathbf{r}}) \neq 0$. -/
theorem spatialDiv_pullbackDisplacement_eq_det_mul_spatialDiv
    {χ D : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {xbar : EuclideanSpace ℝ (Fin 3)}
    (hχ : ContDiffAt ℝ 2 χ xbar) (hD : DifferentiableAt ℝ D (χ xbar))
    (hdet : (Matrix.deformationGrad3 χ xbar).det ≠ 0) :
    PaperLib.Analysis.PDE.spatialDiv
        (fun y ↦ pullbackDisplacement (Matrix.deformationGrad3 χ y) (D (χ y))) xbar =
      (Matrix.deformationGrad3 χ xbar).det * PaperLib.Analysis.PDE.spatialDiv D (χ xbar) := by
  have hFdiff := differentiableAt_deformationGrad3_apply hχ
  have hdetCont : ContinuousAt (fun y ↦ (Matrix.deformationGrad3 χ y).det) xbar := by
    have hfun : (fun y ↦ (Matrix.deformationGrad3 χ y).det) = fun y ↦
        ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3,
          Matrix.leviCivita3 i j k * Matrix.deformationGrad3 χ y 0 i *
            Matrix.deformationGrad3 χ y 1 j * Matrix.deformationGrad3 χ y 2 k :=
      funext fun y ↦ Matrix.det_fin_three_eq_leviCivita3 _
    rw [hfun]
    exact (DifferentiableAt.fun_sum fun i _ ↦ DifferentiableAt.fun_sum fun j _ ↦
      DifferentiableAt.fun_sum fun k _ ↦
        ((((differentiableAt_const _).mul (hFdiff 0 i)).mul (hFdiff 1 j)).mul
          (hFdiff 2 k))).continuousAt
  rw [PaperLib.Analysis.PDE.spatialDiv_apply, ← spatialDiv_cofactor3_deformationGrad3_comp hχ hD,
    PaperLib.Analysis.PDE.spatialDiv_apply]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  have hevEq : (fun y ↦ pullbackDisplacement (Matrix.deformationGrad3 χ y) (D (χ y)) α) =ᶠ[𝓝 xbar]
      fun y ↦ EuclideanGeometry.matVecMul
        (Matrix.cofactor3 (Matrix.deformationGrad3 χ y))ᵀ (D (χ y)) α := by
    filter_upwards [hdetCont.eventually_ne hdet] with y hy
    rw [pullbackDisplacement_eq_matVecMul_cofactor3_transpose hy]
  simp only [PaperLib.Analysis.PDE.partialDeriv_apply, hevEq.fderiv_eq]

theorem spatialDiv_pullbackDisplacement_eq_zero_iff
    {χ D : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {xbar : EuclideanSpace ℝ (Fin 3)}
    (hχ : ContDiffAt ℝ 2 χ xbar) (hD : DifferentiableAt ℝ D (χ xbar))
    (hdet : (Matrix.deformationGrad3 χ xbar).det ≠ 0) :
    PaperLib.Analysis.PDE.spatialDiv
        (fun y ↦ pullbackDisplacement (Matrix.deformationGrad3 χ y) (D (χ y))) xbar = 0 ↔
      PaperLib.Analysis.PDE.spatialDiv D (χ xbar) = 0 := by
  rw [spatialDiv_pullbackDisplacement_eq_det_mul_spatialDiv hχ hD hdet, mul_eq_zero]; simp [hdet]

/-- Referential dielectric constitutive equation
$\mathcal{J}^{-1}\mathbf{C}\bar{\mathbf{D}} = \varepsilon\bar{\mathbf{E}} + \bar{\mathbf{P}}$. -/
theorem referential_constitutive_eq (F : Matrix (Fin 3) (Fin 3) ℝ) (ε : ℝ)
    (E P : EuclideanSpace ℝ (Fin 3)) (hF : F.det ≠ 0) :
    F.det⁻¹ • EuclideanGeometry.matVecMul (rightCauchyGreen F)
        (pullbackDisplacement F (spatialDisplacement ε E P)) =
      ε • pullbackElectricField F E + pullbackPolarization F P := by
  have hFu : IsUnit F.det := isUnit_iff_ne_zero.mpr hF
  rw [pullbackDisplacement_def, EuclideanGeometry.matVecMul_smul, smul_smul,
    inv_mul_cancel₀ hF, one_smul, rightCauchyGreen_def,
    ← EuclideanGeometry.matVecMul_mul (Fᵀ * F) F⁻¹, Matrix.mul_assoc,
    Matrix.mul_nonsing_inv F hFu, Matrix.mul_one, spatialDisplacement_eq,
    EuclideanGeometry.matVecMul_add, EuclideanGeometry.matVecMul_smul,
    pullbackElectricField_def, pullbackPolarization_def]

/-- Free-space referential constitutive equation
$\bar{\mathbf{D}} = \varepsilon \mathcal{J} \mathbf{C}^{-1}\bar{\mathbf{E}}$ for
$\mathbf{P} = \mathbf{0}$. -/
theorem freeSpace_referential_constitutive_eq (F : Matrix (Fin 3) (Fin 3) ℝ) (ε : ℝ)
    (E : EuclideanSpace ℝ (Fin 3)) (hF : F.det ≠ 0) :
    pullbackDisplacement F (spatialDisplacement ε E 0) =
      (ε * F.det) • EuclideanGeometry.matVecMul (rightCauchyGreen F)⁻¹
        (pullbackElectricField F E) := by
  have hFu : IsUnit F.det := isUnit_iff_ne_zero.mpr hF
  have hFTu : IsUnit Fᵀ.det := by simpa using hFu
  rw [inv_rightCauchyGreen F, pullbackElectricField_def,
    ← EuclideanGeometry.matVecMul_mul (F⁻¹ * (Fᵀ)⁻¹) Fᵀ, Matrix.mul_assoc,
    Matrix.nonsing_inv_mul Fᵀ hFTu, Matrix.mul_one, spatialDisplacement_zero_polarization,
    pullbackDisplacement_def, EuclideanGeometry.matVecMul_smul, smul_smul, mul_comm F.det ε]

/-! ### Electroelastic invariants, material isotropy, and Cayley–Hamilton electric energy -/

/-- First principal mechanical invariant $I_1(\mathbf{C}) = \mathrm{tr}(\mathbf{C})$. -/
def mechInvariant1 (C : Matrix (Fin 3) (Fin 3) ℝ) : ℝ := C.trace
theorem mechInvariant1_def (C : Matrix (Fin 3) (Fin 3) ℝ) : mechInvariant1 C = C.trace := by rfl
@[simp] theorem mechInvariant1_zero : mechInvariant1 0 = 0 := by simp [mechInvariant1_def]
@[simp] theorem mechInvariant1_one : mechInvariant1 1 = 3 := by simp [mechInvariant1_def]

/-- Second principal mechanical invariant
$I_2(\mathbf{C}) = \frac{1}{2}\bigl[(\mathrm{tr}\,\mathbf{C})^2 -
\mathrm{tr}(\mathbf{C}^2)\bigr]$. -/
noncomputable def mechInvariant2 (C : Matrix (Fin 3) (Fin 3) ℝ) : ℝ :=
  (1 / 2 : ℝ) * (C.trace ^ 2 - (C * C).trace)
theorem mechInvariant2_def (C : Matrix (Fin 3) (Fin 3) ℝ) :
    mechInvariant2 C = (1 / 2 : ℝ) * (C.trace ^ 2 - (C * C).trace) := by rfl
@[simp] theorem mechInvariant2_zero : mechInvariant2 0 = 0 := by simp [mechInvariant2_def]
@[simp] theorem mechInvariant2_one : mechInvariant2 1 = 3 := by simp [mechInvariant2_def]; norm_num

/-- Third principal mechanical invariant $I_3(\mathbf{C}) = \det(\mathbf{C})$. -/
noncomputable def mechInvariant3 (C : Matrix (Fin 3) (Fin 3) ℝ) : ℝ := C.det
theorem mechInvariant3_def (C : Matrix (Fin 3) (Fin 3) ℝ) : mechInvariant3 C = C.det := by rfl
@[simp] theorem mechInvariant3_zero : mechInvariant3 0 = 0 := by simp [mechInvariant3_def]
@[simp] theorem mechInvariant3_one : mechInvariant3 1 = 1 := by simp [mechInvariant3_def]
@[simp] theorem mechInvariant3_rightCauchyGreen (F : Matrix (Fin 3) (Fin 3) ℝ) :
    mechInvariant3 (rightCauchyGreen F) = F.det ^ 2 := by
  rw [mechInvariant3_def, det_rightCauchyGreen]
theorem mechInvariant3_rightCauchyGreen_eq_one_of_det_eq_one
    {F : Matrix (Fin 3) (Fin 3) ℝ} (hJ : F.det = 1) :
    mechInvariant3 (rightCauchyGreen F) = 1 := by simp [hJ]

/-- Purely electrical fourth invariant
$I_4(\bar{\mathbf{E}}) = \bar{\mathbf{E}} \cdot \bar{\mathbf{E}}$. -/
noncomputable def elecInvariant4 (Ebar : EuclideanSpace ℝ (Fin 3)) : ℝ := inner ℝ Ebar Ebar
theorem elecInvariant4_def (Ebar : EuclideanSpace ℝ (Fin 3)) :
    elecInvariant4 Ebar = inner ℝ Ebar Ebar := by rfl
@[simp] theorem elecInvariant4_zero : elecInvariant4 0 = 0 := by simp [elecInvariant4_def]
theorem elecInvariant4_nonneg (Ebar : EuclideanSpace ℝ (Fin 3)) : 0 ≤ elecInvariant4 Ebar := by
  rw [elecInvariant4_def]; exact real_inner_self_nonneg

/-- Coupled electromechanical fifth invariant
$I_5(\mathbf{C}, \bar{\mathbf{E}}) = \bar{\mathbf{E}} \cdot (\mathbf{C}\bar{\mathbf{E}})$. -/
noncomputable def elecInvariant5 (C : Matrix (Fin 3) (Fin 3) ℝ)
    (Ebar : EuclideanSpace ℝ (Fin 3)) : ℝ := inner ℝ Ebar (EuclideanGeometry.matVecMul C Ebar)
theorem elecInvariant5_def (C : Matrix (Fin 3) (Fin 3) ℝ) (Ebar : EuclideanSpace ℝ (Fin 3)) :
    elecInvariant5 C Ebar = inner ℝ Ebar (EuclideanGeometry.matVecMul C Ebar) := by rfl
@[simp] theorem elecInvariant5_zero_right (C : Matrix (Fin 3) (Fin 3) ℝ) :
    elecInvariant5 C 0 = 0 := by simp [elecInvariant5_def]
@[simp] theorem elecInvariant5_one (Ebar : EuclideanSpace ℝ (Fin 3)) :
    elecInvariant5 1 Ebar = elecInvariant4 Ebar := by simp [elecInvariant5_def, elecInvariant4_def]

/-- Coupled electromechanical sixth invariant
$I_6(\mathbf{C}, \bar{\mathbf{E}}) = \bar{\mathbf{E}} \cdot (\mathbf{C}^2\bar{\mathbf{E}})$. -/
noncomputable def elecInvariant6 (C : Matrix (Fin 3) (Fin 3) ℝ)
    (Ebar : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  inner ℝ Ebar (EuclideanGeometry.matVecMul (C * C) Ebar)
theorem elecInvariant6_def (C : Matrix (Fin 3) (Fin 3) ℝ) (Ebar : EuclideanSpace ℝ (Fin 3)) :
    elecInvariant6 C Ebar = inner ℝ Ebar (EuclideanGeometry.matVecMul (C * C) Ebar) := by rfl
@[simp] theorem elecInvariant6_zero_right (C : Matrix (Fin 3) (Fin 3) ℝ) :
    elecInvariant6 C 0 = 0 := by simp [elecInvariant6_def]
@[simp] theorem elecInvariant6_one (Ebar : EuclideanSpace ℝ (Fin 3)) :
    elecInvariant6 1 Ebar = elecInvariant4 Ebar := by simp [elecInvariant6_def, elecInvariant4_def]

theorem mechInvariant1_orthog_conj {Q : Matrix (Fin 3) (Fin 3) ℝ}
    (hQ : Qᵀ * Q = 1) (C : Matrix (Fin 3) (Fin 3) ℝ) :
    mechInvariant1 (Qᵀ * C * Q) = mechInvariant1 C := by
  have hQ' : Q * Qᵀ = 1 := mul_eq_one_comm.mp hQ
  rw [mechInvariant1_def, mechInvariant1_def, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hQ',
    Matrix.one_mul]

theorem mechInvariant2_orthog_conj {Q : Matrix (Fin 3) (Fin 3) ℝ}
    (hQ : Qᵀ * Q = 1) (C : Matrix (Fin 3) (Fin 3) ℝ) :
    mechInvariant2 (Qᵀ * C * Q) = mechInvariant2 C := by
  have hQ' : Q * Qᵀ = 1 := mul_eq_one_comm.mp hQ
  have htr1 : (Qᵀ * C * Q).trace = C.trace := by
    simpa [mechInvariant1_def] using mechInvariant1_orthog_conj hQ C
  have hsq : (Qᵀ * C * Q) * (Qᵀ * C * Q) = Qᵀ * (C * C) * Q := by
    calc (Qᵀ * C * Q) * (Qᵀ * C * Q) = Qᵀ * C * (Q * Qᵀ) * C * Q := by simp only [Matrix.mul_assoc]
      _ = Qᵀ * (C * C) * Q := by rw [hQ', Matrix.mul_one, Matrix.mul_assoc Qᵀ C C]
  have htr2 : ((Qᵀ * C * Q) * (Qᵀ * C * Q)).trace = (C * C).trace := by
    rw [hsq]; simpa [mechInvariant1_def] using mechInvariant1_orthog_conj hQ (C * C)
  rw [mechInvariant2_def, mechInvariant2_def, htr1, htr2]

theorem mechInvariant3_orthog_conj {Q : Matrix (Fin 3) (Fin 3) ℝ}
    (hQ : Qᵀ * Q = 1) (C : Matrix (Fin 3) (Fin 3) ℝ) :
    mechInvariant3 (Qᵀ * C * Q) = mechInvariant3 C := by
  have hdetQ : Qᵀ.det * Q.det = 1 := by rw [← Matrix.det_mul, hQ, Matrix.det_one]
  rw [mechInvariant3_def, mechInvariant3_def, Matrix.det_mul, Matrix.det_mul]
  calc Qᵀ.det * C.det * Q.det = (Qᵀ.det * Q.det) * C.det := by ring
    _ = C.det := by rw [hdetQ, one_mul]

theorem elecInvariant4_orthog {Q : Matrix (Fin 3) (Fin 3) ℝ}
    (hQ : Qᵀ * Q = 1) (Ebar : EuclideanSpace ℝ (Fin 3)) :
    elecInvariant4 (EuclideanGeometry.matVecMul Qᵀ Ebar) = elecInvariant4 Ebar := by
  have hQ' : Q * Qᵀ = 1 := mul_eq_one_comm.mp hQ
  rw [elecInvariant4_def, elecInvariant4_def, EuclideanGeometry.inner_matVecMul_left,
    Matrix.transpose_transpose, ← EuclideanGeometry.matVecMul_mul, hQ',
    EuclideanGeometry.matVecMul_one]

theorem elecInvariant5_orthog_conj {Q : Matrix (Fin 3) (Fin 3) ℝ}
    (hQ : Qᵀ * Q = 1) (C : Matrix (Fin 3) (Fin 3) ℝ) (Ebar : EuclideanSpace ℝ (Fin 3)) :
    elecInvariant5 (Qᵀ * C * Q) (EuclideanGeometry.matVecMul Qᵀ Ebar) = elecInvariant5 C Ebar := by
  have hQ' : Q * Qᵀ = 1 := mul_eq_one_comm.mp hQ
  rw [elecInvariant5_def, elecInvariant5_def, ← EuclideanGeometry.matVecMul_mul,
    Matrix.mul_assoc (Qᵀ * C) Q Qᵀ, hQ', Matrix.mul_one, EuclideanGeometry.matVecMul_mul,
    EuclideanGeometry.inner_matVecMul_left, Matrix.transpose_transpose,
    ← EuclideanGeometry.matVecMul_mul, hQ', EuclideanGeometry.matVecMul_one]

theorem elecInvariant6_orthog_conj {Q : Matrix (Fin 3) (Fin 3) ℝ}
    (hQ : Qᵀ * Q = 1) (C : Matrix (Fin 3) (Fin 3) ℝ) (Ebar : EuclideanSpace ℝ (Fin 3)) :
    elecInvariant6 (Qᵀ * C * Q) (EuclideanGeometry.matVecMul Qᵀ Ebar) = elecInvariant6 C Ebar := by
  have hQ' : Q * Qᵀ = 1 := mul_eq_one_comm.mp hQ
  have hsq : (Qᵀ * C * Q) * (Qᵀ * C * Q) = Qᵀ * (C * C) * Q := by
    calc (Qᵀ * C * Q) * (Qᵀ * C * Q) = Qᵀ * C * (Q * Qᵀ) * C * Q := by simp only [Matrix.mul_assoc]
      _ = Qᵀ * (C * C) * Q := by rw [hQ', Matrix.mul_one, Matrix.mul_assoc Qᵀ C C]
  rw [elecInvariant6_def, hsq, ← elecInvariant5_def, elecInvariant5_orthog_conj hQ (C * C) Ebar,
    elecInvariant5_def, elecInvariant6_def]

/-- Additive strain-energy decomposition
$\widetilde{W}(\mathbf{C}, \bar{\mathbf{E}}) = \widetilde{W}_{\mathrm{mech}}(\mathbf{C}) +
\widetilde{W}_{\mathrm{elec}}(\mathbf{C}, \bar{\mathbf{E}})$. -/
def totalEnergyDensity (Wmech : Matrix (Fin 3) (Fin 3) ℝ → ℝ)
    (Welec : Matrix (Fin 3) (Fin 3) ℝ → EuclideanSpace ℝ (Fin 3) → ℝ)
    (C : Matrix (Fin 3) (Fin 3) ℝ) (Ebar : EuclideanSpace ℝ (Fin 3)) : ℝ := Wmech C + Welec C Ebar
theorem totalEnergyDensity_def (Wmech : Matrix (Fin 3) (Fin 3) ℝ → ℝ)
    (Welec : Matrix (Fin 3) (Fin 3) ℝ → EuclideanSpace ℝ (Fin 3) → ℝ) :
    totalEnergyDensity Wmech Welec = fun C Ebar ↦ Wmech C + Welec C Ebar := by rfl
@[simp] theorem totalEnergyDensity_apply (Wmech : Matrix (Fin 3) (Fin 3) ℝ → ℝ)
    (Welec : Matrix (Fin 3) (Fin 3) ℝ → EuclideanSpace ℝ (Fin 3) → ℝ)
    (C : Matrix (Fin 3) (Fin 3) ℝ) (Ebar : EuclideanSpace ℝ (Fin 3)) :
    totalEnergyDensity Wmech Welec C Ebar = Wmech C + Welec C Ebar := by rfl

/-- Voltage-controlled referential electric energy density
$\widetilde{W}_{\mathrm{elec}}(\mathbf{C}, \bar{\mathbf{E}}) =
-\frac{1}{2}\varepsilon (\bar{\mathbf{E}} \otimes \bar{\mathbf{E}}) : \mathbf{C}^{-1}$. -/
noncomputable def electricEnergyDensity (ε : ℝ) (C : Matrix (Fin 3) (Fin 3) ℝ)
    (Ebar : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  -(1 / 2 : ℝ) * ε * Matrix.frobInner (EuclideanGeometry.outerProd Ebar Ebar) C⁻¹
theorem electricEnergyDensity_def (ε : ℝ) (C : Matrix (Fin 3) (Fin 3) ℝ)
    (Ebar : EuclideanSpace ℝ (Fin 3)) :
    electricEnergyDensity ε C Ebar =
      -(1 / 2 : ℝ) * ε * Matrix.frobInner (EuclideanGeometry.outerProd Ebar Ebar) C⁻¹ := by rfl
@[simp] theorem electricEnergyDensity_zero_right (ε : ℝ) (C : Matrix (Fin 3) (Fin 3) ℝ) :
    electricEnergyDensity ε C 0 = 0 := by simp [electricEnergyDensity_def]

/-- Equivalence between spatial and referential voltage-controlled electric energy densities. -/
theorem electricEnergyDensity_rightCauchyGreen_pullbackElectricField
    (ε : ℝ) (F : Matrix (Fin 3) (Fin 3) ℝ) (E : EuclideanSpace ℝ (Fin 3)) (hF : F.det ≠ 0) :
    -(1 / 2 : ℝ) * ε * inner ℝ E E =
      electricEnergyDensity ε (rightCauchyGreen F) (pullbackElectricField F E) := by
  have hFu : IsUnit F.det := isUnit_iff_ne_zero.mpr hF
  have hFTu : IsUnit Fᵀ.det := by simpa using hFu
  rw [electricEnergyDensity_def, frobInner_outerProd_left, inv_rightCauchyGreen F,
    pullbackElectricField_def, ← EuclideanGeometry.matVecMul_mul (F⁻¹ * (Fᵀ)⁻¹) Fᵀ,
    Matrix.mul_assoc, Matrix.nonsing_inv_mul Fᵀ hFTu, Matrix.mul_one,
    EuclideanGeometry.inner_matVecMul_left, Matrix.transpose_transpose,
    ← EuclideanGeometry.matVecMul_mul, Matrix.mul_nonsing_inv F hFu,
    EuclideanGeometry.matVecMul_one]

/-- Three-dimensional Cayley–Hamilton identity
$\mathbf{C}^3 - I_1(\mathbf{C})\mathbf{C}^2 + I_2(\mathbf{C})\mathbf{C} -
I_3(\mathbf{C})\mathbf{I} = \mathbf{0}$. -/
theorem cayley_hamilton_fin3 (C : Matrix (Fin 3) (Fin 3) ℝ) :
    C ^ 3 - mechInvariant1 C • C ^ 2 + mechInvariant2 C • C -
        mechInvariant3 C • (1 : Matrix (Fin 3) (Fin 3) ℝ) = 0 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [pow_succ, pow_zero, Matrix.mul_apply, Fin.sum_univ_three, Matrix.det_fin_three,
      Matrix.trace, Matrix.diag_apply, mechInvariant1_def, mechInvariant2_def,
      mechInvariant3_def] <;> ring

/-- Polynomial representation $\mathbf{C}^{-1} = \mathbf{C}^2 - I_1(\mathbf{C})\mathbf{C} +
I_2(\mathbf{C})\mathbf{I}$ under incompressibility $I_3(\mathbf{C}) = 1$. -/
theorem inv_eq_of_mechInvariant3_eq_one {C : Matrix (Fin 3) (Fin 3) ℝ}
    (hC : mechInvariant3 C = 1) :
    C⁻¹ = C ^ 2 - mechInvariant1 C • C + mechInvariant2 C • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
  have hdet : IsUnit C.det := by rw [← mechInvariant3_def, hC]; exact isUnit_one
  have hch := cayley_hamilton_fin3 C
  rw [hC, one_smul, sub_eq_zero] at hch
  have hmul : C * (C ^ 2 - mechInvariant1 C • C +
      mechInvariant2 C • (1 : Matrix (Fin 3) (Fin 3) ℝ)) = 1 := by
    calc C * (C ^ 2 - mechInvariant1 C • C +
        mechInvariant2 C • (1 : Matrix (Fin 3) (Fin 3) ℝ))
        = C * C ^ 2 - mechInvariant1 C • (C * C) + mechInvariant2 C • C := by
          simp [mul_add, mul_sub]
      _ = C ^ 3 - mechInvariant1 C • C ^ 2 + mechInvariant2 C • C := by
          rw [← pow_succ' C 2, ← sq C]
      _ = 1 := hch
  calc C⁻¹ = C⁻¹ * (C * (C ^ 2 - mechInvariant1 C • C +
          mechInvariant2 C • (1 : Matrix (Fin 3) (Fin 3) ℝ))) := by rw [hmul, Matrix.mul_one]
    _ = C ^ 2 - mechInvariant1 C • C + mechInvariant2 C • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
        rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul C hdet, Matrix.one_mul]

/-- Double-contraction identity $(\bar{\mathbf{E}} \otimes \bar{\mathbf{E}}) : \mathbf{C}^{-1} =
I_6 - I_1 I_5 + I_2 I_4$ under $I_3(\mathbf{C}) = 1$. -/
theorem frobInner_outerProd_inv_eq_invariants {C : Matrix (Fin 3) (Fin 3) ℝ}
    (hC : mechInvariant3 C = 1) (Ebar : EuclideanSpace ℝ (Fin 3)) :
    Matrix.frobInner (EuclideanGeometry.outerProd Ebar Ebar) C⁻¹ =
      elecInvariant6 C Ebar - mechInvariant1 C * elecInvariant5 C Ebar +
        mechInvariant2 C * elecInvariant4 Ebar := by
  rw [inv_eq_of_mechInvariant3_eq_one hC, Matrix.frobInner_add_right, Matrix.frobInner_sub_right,
    Matrix.frobInner_smul_right, Matrix.frobInner_smul_right, sq C, frobInner_outerProd_left,
    frobInner_outerProd_left, frobInner_outerProd_left, EuclideanGeometry.matVecMul_one,
    ← elecInvariant6_def, ← elecInvariant5_def, ← elecInvariant4_def]

/-- Invariant representation $\widetilde{W}_{\mathrm{elec}} = -\frac{1}{2}\varepsilon
(I_6 - I_1 I_5 + I_2 I_4)$ under $I_3(\mathbf{C}) = 1$. -/
theorem electricEnergyDensity_eq_invariants (ε : ℝ) {C : Matrix (Fin 3) (Fin 3) ℝ}
    (hC : mechInvariant3 C = 1) (Ebar : EuclideanSpace ℝ (Fin 3)) :
    electricEnergyDensity ε C Ebar =
      -(1 / 2 : ℝ) * ε * (elecInvariant6 C Ebar - mechInvariant1 C * elecInvariant5 C Ebar +
        mechInvariant2 C * elecInvariant4 Ebar) := by
  rw [electricEnergyDensity_def, frobInner_outerProd_inv_eq_invariants hC Ebar]

/-- Non-degenerate intended-domain witness: a genuine non-identity isochoric equibiaxial
electroelastic state ($\lambda = 2$, $\mathbf{C} = \mathrm{diag}(4, 4, 1/16) \neq \mathbf{I}$)
jointly satisfying $I_3(\mathbf{C}) = 1$, positive definiteness of $\mathbf{C}$, and strictly
negative voltage-controlled electric energy density. -/
theorem exists_nontrivial_incompressible_electroelastic_state :
    ∃ (F : Matrix (Fin 3) (Fin 3) ℝ) (E : EuclideanSpace ℝ (Fin 3)),
      rightCauchyGreen F ≠ 1 ∧ F.det = 1 ∧ mechInvariant3 (rightCauchyGreen F) = 1 ∧
      (rightCauchyGreen F).PosDef ∧
      electricEnergyDensity 1 (rightCauchyGreen F) (pullbackElectricField F E) < 0 := by
  refine ⟨Matrix.diagonal ![2, 2, (1 / 4 : ℝ)], EuclideanSpace.single 2 1, ?_, ?_, ?_, ?_, ?_⟩
  · intro hC; have h00 := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ ↦ M 0 0) hC
    simp [Matrix.diagonal] at h00; norm_num at h00
  · simp [Matrix.det_diagonal, Fin.prod_univ_three]; norm_num
  · rw [mechInvariant3_rightCauchyGreen]; simp [Matrix.det_diagonal, Fin.prod_univ_three]; norm_num
  · apply posDef_rightCauchyGreen; simp [Matrix.det_diagonal, Fin.prod_univ_three]
  · rw [← electricEnergyDensity_rightCauchyGreen_pullbackElectricField 1 _ _ (by
      simp [Matrix.det_diagonal, Fin.prod_univ_three])]
    rw [PiLp.inner_apply, Fin.sum_univ_three]; simp

end Papers.arxiv_2606_30674

end
