module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hridoyananda Saikia, "Choquet-Type
   Relations and a State Space Level Amendment of Arveson's Hyperrigidity Conjecture",
   arXiv:2608.17868, https://arxiv.org/abs/2608.17868. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.OperatorSpace.CompletelyPositive
public import PaperLib.Analysis.OperatorSpace.OperatorSystem
public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Papers.arxiv_2608_17868.DilationOrder
public import Papers.arxiv_2608_17868.IntegralSubdivision
public import Papers.arxiv_2608_17868.StrongDilation
public import TauCeti.Analysis.CStarAlgebra.State.Space

import PaperLib.Analysis.CStarAlgebra.Stinespring
import PaperLib.Analysis.VonNeumannAlgebra.ProjectionGeneration
import PaperLib.Probability.Martingale.PartitionDisintegration
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Papers.arxiv_2608_17868.RigidityAmendment
import TauCeti.Analysis.CStarAlgebra.CStarMatrix
import TauCeti.Analysis.InnerProductSpace.WeakOperatorTopology.Compact
import TauCeti.Analysis.VonNeumannAlgebra.Basic

/-!
# Equivalence of Strong Dilation and Integral Subdivision in the Multiplicity-Free Case

This module formalizes Section 5.1 of Hridoyananda Saikia,
"Choquet-Type Relations and a State Space Level Amendment of Arveson's Hyperrigidity Conjecture"
(`arXiv:2608.17868`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2608_17868.IsMultiplicityFree`,
  `Papers.arxiv_2608_17868.isMultiplicityFree_def`,
  `Papers.arxiv_2608_17868.isMultiplicityFree_iff`,
  `Papers.arxiv_2608_17868.isMultiplicityFree_of_commCStarAlgebra_of_denseRange`,
  `Papers.arxiv_2608_17868.isMultiplicityFree_gnsRep_of_commCStarAlgebra`:
  multiplicity-free unital $\star$-representations (those whose commutant is commutative) and the
  multiplicity-freeness of cyclic representations of commutative $C^*$-algebras.
- `Papers.arxiv_2608_17868.exists_ucp_commutant_of_integralSubdivisionLe`:
  given `IntegralSubdivisionLe S φ ψ` and a finite set `ℱ` of pairwise commuting $*$-projections in
  the commutant of `gnsRep φ.1 φ.2`, existence of a UCP map `Φ` agreeing with `gnsRep φ.1 φ.2` on
  `S`, inducing `ψ` at `gnsVec φ.1 φ.2`, and commuting with every projection in `ℱ`.
- `Papers.arxiv_2608_17868.strongDilationLe_iff_integralSubdivisionLe_of_isMultiplicityFree`:
  equivalence `StrongDilationLe S φ ψ ↔ IntegralSubdivisionLe S φ ψ` when `A` is separable and
  `gnsRep φ.1 φ.2` is multiplicity-free.
- Maximality equivalence in the multiplicity-free and commutative settings (Corollaries 5.3–5.4)
  and commutative $C^*$-algebra equivalence
  (`strongDilationLe_iff_integralSubdivisionLe_of_commCStarAlgebra`).
- `Papers.arxiv_2608_17868.exists_prodComplex_multiplicityFree_witness`:
  concrete non-vacuity witness on a non-pure mixed state of the commutative $C^*$-algebra
  $\mathbb{C} \times \mathbb{C}$.

## Source correspondence

- `main.tex`:
  - Multiplicity-free representation definition: `IsMultiplicityFree`, `isMultiplicityFree_def`,
    `isMultiplicityFree_iff`, `isMultiplicityFree_of_commCStarAlgebra_of_denseRange`,
    `isMultiplicityFree_gnsRep_of_commCStarAlgebra`.
  - Lemma 5.1: `exists_ucp_commutant_of_integralSubdivisionLe`.
  - Theorem 5.2:
    `strongDilationLe_iff_integralSubdivisionLe_of_isMultiplicityFree`.
  - Corollary 5.3: maximality equivalence in the multiplicity-free case.
  - Corollary 5.4: equivalence of strong dilation, integral subdivision, and their maximal states
    for separable commutative $C^*$-algebras.

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory MeasurableSpace Set TopologicalSpace
open scoped CStarAlgebra ComplexOrder InnerProductSpace Topology

namespace Papers.arxiv_2608_17868

/-! ### Multiplicity-Free Representations -/

section MultiplicityFreeDefs

/-- A unital $\star$-representation `π : A →⋆ₐ[ℂ] (H →L[ℂ] H)` is **multiplicity-free** if its
commutant `π.toNonUnitalStarAlgHom.commutant` is commutative. -/
@[expose]
def IsMultiplicityFree {A H : Type*} [CStarAlgebra A]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (π : A →⋆ₐ[ℂ] (H →L[ℂ] H)) : Prop :=
  ∀ S T : H →L[ℂ] H,
    S ∈ π.toNonUnitalStarAlgHom.commutant →
    T ∈ π.toNonUnitalStarAlgHom.commutant →
    Commute S T

/-- Definitional unfolding of `IsMultiplicityFree`. -/
theorem isMultiplicityFree_def {A H : Type*} [CStarAlgebra A]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (π : A →⋆ₐ[ℂ] (H →L[ℂ] H)) :
    IsMultiplicityFree π =
      (∀ S T : H →L[ℂ] H,
        S ∈ π.toNonUnitalStarAlgHom.commutant →
        T ∈ π.toNonUnitalStarAlgHom.commutant →
        Commute S T) :=
  rfl

/-- Equivalence characterization of `IsMultiplicityFree`. -/
@[simp, grind =]
theorem isMultiplicityFree_iff {A H : Type*} [CStarAlgebra A]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {π : A →⋆ₐ[ℂ] (H →L[ℂ] H)} :
    IsMultiplicityFree π ↔
      ∀ S T : H →L[ℂ] H,
        S ∈ π.toNonUnitalStarAlgHom.commutant →
        T ∈ π.toNonUnitalStarAlgHom.commutant →
        Commute S T :=
  Iff.rfl

/-- Every cyclic unital $\star$-representation of a commutative $C^*$-algebra is
multiplicity-free. -/
theorem isMultiplicityFree_of_commCStarAlgebra_of_denseRange {A H : Type*} [CommCStarAlgebra A]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (π : A →⋆ₐ[ℂ] (H →L[ℂ] H)) (ξ : H) (hcyc : DenseRange (fun a : A ↦ π a ξ)) :
    IsMultiplicityFree π :=
  fun _ _ hS hT ↦ VonNeumannAlgebra.comm_of_commCStarAlgebra_of_denseRange π ξ hcyc hS hT

/-- The GNS representation of any state on a commutative $C^*$-algebra is multiplicity-free. -/
theorem isMultiplicityFree_gnsRep_of_commCStarAlgebra
    {A : Type*} [CommCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    (φ : WeakDual ℂ A) (hφ : φ ∈ TauCeti.stateSpace A) :
    IsMultiplicityFree (gnsRep φ hφ) :=
  isMultiplicityFree_of_commCStarAlgebra_of_denseRange
    (gnsRep φ hφ) (gnsVec φ hφ) (denseRange_gnsRep_gnsVec φ hφ)

end MultiplicityFreeDefs

/-! ### Private Operator, Compression, and Measure Helpers -/

section PrivateHelpers

private lemma clm_mul_apply {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (T₁ T₂ : E →L[ℂ] E) (x : E) : (T₁ * T₂) x = T₁ (T₂ x) := rfl

private lemma clm_eq_of_forall_inner_eq {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {T₁ T₂ : H →L[ℂ] H} (h : ∀ x y : H, ⟪y, T₁ x⟫_ℂ = ⟪y, T₂ x⟫_ℂ) :
    T₁ = T₂ := by
  ext x
  have h0 : ⟪T₁ x - T₂ x, T₁ x - T₂ x⟫_ℂ = 0 := by
    rw [inner_sub_right, h x (T₁ x - T₂ x), sub_self]
  exact sub_eq_zero.mp (inner_self_eq_zero.mp h0)

private lemma clm_nonneg_of_forall_inner_nonneg {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {T : H →L[ℂ] H} (h : ∀ x : H, 0 ≤ ⟪x, T x⟫_ℂ) :
    0 ≤ T := by
  rw [ContinuousLinearMap.nonneg_iff_isPositive, ContinuousLinearMap.isPositive_iff_complex]
  intro x
  have hx := Complex.nonneg_iff.mp (h x)
  have hconj : ⟪T x, x⟫_ℂ = ⟪x, T x⟫_ℂ := by
    rw [← inner_conj_symm]
    exact Complex.ext (Complex.conj_re _) (by rw [Complex.conj_im, ← hx.2]; ring)
  rw [hconj]
  exact ⟨Complex.ext rfl (by simp [← hx.2]), hx.1⟩

private lemma sum_linearMap_cp_apply {A B ι : Type*}
    [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B]
    [PartialOrder A] [PartialOrder B] [StarOrderedRing A] [StarOrderedRing B] [Fintype ι]
    (Ψ : ι → A →CP B) (a : A) :
    (∑ j : ι, (Ψ j).toLinearMap) a = ∑ j : ι, Ψ j a := by
  rw [LinearMap.sum_apply]
  rfl

private noncomputable def cpSum {A B ι : Type*}
    [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B]
    [PartialOrder A] [PartialOrder B] [StarOrderedRing A] [StarOrderedRing B] [Fintype ι]
    (Ψ : ι → A →CP B) : A →CP B where
  toLinearMap := ∑ j : ι, (Ψ j).toLinearMap
  map_cstarMatrix_nonneg' k M hM := by
    have h : M.map ⇑(∑ j : ι, (Ψ j).toLinearMap) = ∑ j : ι, M.map ⇑(Ψ j) := by
      ext r s
      simp only [CStarMatrix.map_apply, CStarMatrix.sum_apply]
      exact sum_linearMap_cp_apply Ψ (M r s)
    change 0 ≤ M.map ⇑(∑ j : ι, (Ψ j).toLinearMap)
    rw [h]
    exact Finset.sum_nonneg fun j _ ↦ (Ψ j).map_cstarMatrix_nonneg' k M hM

@[simp]
private lemma cpSum_apply {A B ι : Type*}
    [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B]
    [PartialOrder A] [PartialOrder B] [StarOrderedRing A] [StarOrderedRing B] [Fintype ι]
    (Ψ : ι → A →CP B) (a : A) :
    cpSum Ψ a = ∑ j : ι, Ψ j a :=
  sum_linearMap_cp_apply Ψ a

private noncomputable def compressCP {A H K : Type*} [CStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (Φ : A →CP (K →L[ℂ] K)) (V : H →L[ℂ] K) : A →CP (H →L[ℂ] H) :=
  CStarAlgebra.compressionCP Φ.stinespringRep.toNonUnitalStarAlgHom (Φ.stinespringOp.comp V)

@[simp]
private lemma compressCP_apply {A H K : Type*} [CStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (Φ : A →CP (K →L[ℂ] K)) (V : H →L[ℂ] K) (a : A) :
    compressCP Φ V a = V.adjoint.comp ((Φ a).comp V) := by
  rw [compressCP, CStarAlgebra.compressionCP_apply, ContinuousLinearMap.adjoint_comp]
  change V.adjoint.comp ((Φ.stinespringOp.adjoint.comp ((Φ.stinespringRep a).comp
    Φ.stinespringOp)).comp V) = V.adjoint.comp ((Φ a).comp V)
  rw [Φ.stinespringOp_adjoint_comp_stinespringRep_comp_stinespringOp a]

private noncomputable def projRange {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (P : H →L[ℂ] H) : Submodule ℂ H :=
  LinearMap.range (P : H →ₗ[ℂ] H)

private lemma isClosed_projRange {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {P : H →L[ℂ] H} (hP : IsStarProjection P) :
    IsClosed (projRange P : Set H) := by
  have heq : (projRange P : Set H) = {x : H | (1 - P) x = 0} := by
    ext x
    simp only [projRange, SetLike.mem_coe, LinearMap.mem_range, ContinuousLinearMap.coe_coe,
      Set.mem_ofPred_eq, sub_apply, one_apply_eq_self, sub_eq_zero]
    refine ⟨?_, fun hx ↦ ⟨x, hx.symm⟩⟩
    rintro ⟨y, rfl⟩
    exact (DFunLike.congr_fun hP.isIdempotentElem y).symm
  rw [heq]
  exact (isClosed_singleton (x := (0 : H))).preimage (1 - P).continuous

private lemma projRange_subtypeL_comp_orth {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {P : H →L[ℂ] H} (hP : IsStarProjection P) [CompleteSpace (projRange P)] (x : H) :
    (projRange P).subtypeL ((projRange P).orthogonalProjectionOnto x) = P x := by
  obtain ⟨_, hP_eq⟩ := isStarProjection_iff_eq_starProjection_range.mp hP
  exact DFunLike.congr_fun hP_eq.symm x

private lemma projRange_subtypeL_adjoint {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (P : H →L[ℂ] H) [CompleteSpace (projRange P)] :
    (projRange P).subtypeL.adjoint = (projRange P).orthogonalProjectionOnto := by
  rw [eq_comm, ContinuousLinearMap.eq_adjoint_iff]
  intro v u
  exact Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right u v

private noncomputable def restrictRepOp {A H : Type*} [CStarAlgebra A]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (π : A →⋆ₐ[ℂ] (H →L[ℂ] H)) (K : Submodule ℂ H)
    (hK : ∀ (a : A) {v : H}, v ∈ K → π a v ∈ K) (a : A) : K →L[ℂ] K :=
  LinearMap.mkContinuous
    { toFun := fun v ↦ ⟨π a v.1, hK a v.2⟩
      map_add' := fun v₁ v₂ ↦ Subtype.ext (map_add (π a) v₁.1 v₂.1)
      map_smul' := fun c v ↦ Subtype.ext (map_smul (π a) c v.1) }
    ‖π a‖ fun v ↦ (π a).le_opNorm v.1

private lemma restrictRepOp_apply {A H : Type*} [CStarAlgebra A]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (π : A →⋆ₐ[ℂ] (H →L[ℂ] H)) (K : Submodule ℂ H)
    (hK : ∀ (a : A) {v : H}, v ∈ K → π a v ∈ K) (a : A) (v : K) :
    ((restrictRepOp π K hK a v : K) : H) = π a v.1 := rfl

private noncomputable def restrictRep {A H : Type*} [CStarAlgebra A]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (π : A →⋆ₐ[ℂ] (H →L[ℂ] H)) (K : Submodule ℂ H) [CompleteSpace K]
    (hK : ∀ (a : A) {v : H}, v ∈ K → π a v ∈ K) :
    A →⋆ₐ[ℂ] (K →L[ℂ] K) where
  toFun := restrictRepOp π K hK
  map_one' := ContinuousLinearMap.ext fun v ↦ Subtype.ext (by simp [restrictRepOp_apply])
  map_mul' a b := ContinuousLinearMap.ext fun v ↦ Subtype.ext (by simp [restrictRepOp_apply])
  map_zero' := ContinuousLinearMap.ext fun v ↦ Subtype.ext (by simp [restrictRepOp_apply])
  map_add' a b := ContinuousLinearMap.ext fun v ↦ Subtype.ext (by simp [restrictRepOp_apply])
  commutes' c := ContinuousLinearMap.ext fun v ↦ Subtype.ext (by
    simp [restrictRepOp_apply, Algebra.algebraMap_eq_smul_one])
  map_star' a := by
    rw [ContinuousLinearMap.star_eq_adjoint]
    refine (ContinuousLinearMap.eq_adjoint_iff _ _).mpr fun v₁ v₂ ↦ ?_
    change ⟪π (star a) v₁.1, v₂.1⟫_ℂ = ⟪v₁.1, π a v₂.1⟫_ℂ
    rw [map_star, ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left]

@[simp]
private lemma restrictRep_apply {A H : Type*} [CStarAlgebra A]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (π : A →⋆ₐ[ℂ] (H →L[ℂ] H)) (K : Submodule ℂ H) [CompleteSpace K]
    (hK : ∀ (a : A) {v : H}, v ∈ K → π a v ∈ K) (a : A) (v : K) :
    ((restrictRep π K hK a v : K) : H) = π a v.1 := rfl

private lemma finset_sum_measure_apply {X : Type*} [MeasurableSpace X]
    {ι : Type*} (s : Finset ι) (ν : ι → Measure X) (E : Set X) :
    (∑ j ∈ s, ν j) E = ∑ j ∈ s, ν j E := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, add_apply, ih]

private lemma integrable_finset_dirac_sum {X : Type*} [MeasurableSpace X]
    [MeasurableSingletonClass X] {ι : Type*} (s : Finset ι) (w : ι → ℝ) (x : ι → X)
    (f : X → ℂ) :
    Integrable f (∑ j ∈ s, ENNReal.ofReal (w j) • Measure.dirac (x j)) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact ((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top).add_measure ih

private lemma integral_finset_dirac_sum {X : Type*} [MeasurableSpace X]
    [MeasurableSingletonClass X] {ι : Type*} (s : Finset ι) (w : ι → ℝ)
    (hw : ∀ j ∈ s, 0 ≤ w j) (x : ι → X) (f : X → ℂ) :
    ∫ z, f z ∂(∑ j ∈ s, ENNReal.ofReal (w j) • Measure.dirac (x j)) =
      ∑ j ∈ s, (w j : ℂ) * f (x j) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    have hwi : 0 ≤ w i := hw i (Finset.mem_insert_self i s)
    have hws : ∀ j ∈ s, 0 ≤ w j := fun j hj ↦ hw j (Finset.mem_insert_of_mem hj)
    have hint₁ : Integrable f (ENNReal.ofReal (w i) • Measure.dirac (x i)) :=
      (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
    rw [integral_add_measure hint₁ (integrable_finset_dirac_sum s w x f),
      integral_smul_measure, ENNReal.toReal_ofReal hwi, integral_dirac,
      Complex.real_smul, ih hws]

private lemma integral_completion_finset_dirac_sum
    {X : Type*} [TopologicalSpace X] [T1Space X] [MeasurableSpace X] [BorelSpace X]
    {ι : Type*} [Fintype ι] (w : ι → ℝ) (hw : ∀ j, 0 ≤ w j) (x : ι → X)
    (f : X → ℂ) :
    let μ : Measure X := ∑ j : ι, ENNReal.ofReal (w j) • Measure.dirac (x j)
    ∫ z : NullMeasurableSpace X μ, f z ∂μ.completion = ∑ j : ι, (w j : ℂ) * f (x j) := by
  classical
  have _ : MeasurableSingletonClass X := ⟨fun y ↦ isClosed_singleton.measurableSet⟩
  intro μ
  let S_img : Finset X := Finset.univ.image x
  have hS_meas : MeasurableSet (S_img : Set X) := Finset.measurableSet S_img
  have hμ_compl : μ ((S_img : Set X)ᶜ) = 0 := by
    dsimp [μ]
    rw [finset_sum_measure_apply]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [smul_apply, smul_eq_mul, Measure.dirac_apply' _ hS_meas.compl]
    have hj : x j ∈ (S_img : Set X) :=
      Finset.mem_coe.mpr (Finset.mem_image_of_mem x (Finset.mem_univ j))
    simp [Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hj)]
  have hμc_compl : μ.completion ((S_img : Set X)ᶜ : Set (NullMeasurableSpace X μ)) = 0 :=
    (Measure.completion_apply μ ((S_img : Set X)ᶜ)).trans hμ_compl
  have hae : ∀ᵐ z : NullMeasurableSpace X μ ∂μ.completion, z ∈ (S_img : Set X) := by
    rw [ae_iff]
    exact hμc_compl
  let g : X → ℂ := fun z ↦ ∑ y ∈ S_img, Set.indicator {y} (fun _ ↦ f y) z
  have hae_fg :
      (fun z : NullMeasurableSpace X μ ↦ f z) =ᵐ[μ.completion]
        fun z : NullMeasurableSpace X μ ↦ g z := by
    filter_upwards [hae] with z hz
    let z' : X := z
    change f z' = ∑ y ∈ S_img, Set.indicator {y} (fun _ ↦ f y) z'
    rw [Finset.sum_eq_single z']
    · simp
    · intro y _ hyz
      simp [Set.indicator_of_notMem (Set.mem_singleton_iff.not.mpr hyz.symm)]
    · intro hz'
      exact False.elim (hz' (Finset.mem_coe.mp hz))
  have hg_meas : StronglyMeasurable g := by
    have hsum : StronglyMeasurable (∑ y ∈ S_img, Set.indicator {y} (fun _ ↦ f y)) :=
      Finset.stronglyMeasurable_sum S_img fun y _ ↦
        stronglyMeasurable_const.indicator (measurableSet_singleton y)
    convert hsum using 1
    ext z
    simp [g]
  have hrew :
      ∫ z : NullMeasurableSpace X μ, g z ∂μ.completion =
        ∫ z : NullMeasurableSpace X μ, (g : X → ℂ) z ∂μ.completion := rfl
  rw [integral_congr_ae hae_fg, hrew,
    ProbabilityTheory.integral_completion_eq_of_aestronglyMeasurable μ hg_meas.aestronglyMeasurable,
    integral_finset_dirac_sum Finset.univ w (fun j _ ↦ hw j) x g]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  congr 1
  dsimp [g]
  rw [Finset.sum_eq_single (x j)]
  · simp
  · intro y _ hy
    simp [Set.indicator_of_notMem (Set.mem_singleton_iff.not.mpr hy.symm)]
  · intro hj
    exact False.elim (hj (Finset.mem_image_of_mem x (Finset.mem_univ j)))

private lemma tendsto_finset_sum_filter {α β ι : Type*} [AddCommMonoid β] [TopologicalSpace β]
    [ContinuousAdd β] (s : Finset ι) {f : ι → α → β} {g : ι → β} {l : Filter α}
    (h : ∀ i ∈ s, Tendsto (f i) l (𝓝 (g i))) :
    Tendsto (fun a ↦ ∑ i ∈ s, f i a) l (𝓝 (∑ i ∈ s, g i)) := by
  classical
  induction s using Finset.induction with
  | empty =>
    simpa using (tendsto_const_nhds (x := (0 : β)) (f := l))
  | @insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ h j (Finset.mem_insert_of_mem hj))

end PrivateHelpers

/-! ### Lemma 5.1: Finite Commuting Projections Lemma -/

section CommutingProjections

private noncomputable def blockState {A H : Type*} [CStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (π : A →⋆ₐ[ℂ] (H →L[ℂ] H)) (K : Submodule ℂ H) [CompleteSpace K]
    (hK : ∀ (a : A) {v : H}, v ∈ K → π a v ∈ K) (η : K) (hη : ‖η‖ = 1) :
    TauCeti.stateSpace A :=
  let ω : A →ₚ[ℂ] ℂ :=
    PositiveLinearMap.mk₀
      { toFun := fun a ↦ ⟪η, restrictRep π K hK a η⟫_ℂ
        map_add' := fun a b ↦ by simp
        map_smul' := fun c a ↦ by simp }
      fun a ha ↦
        (ContinuousLinearMap.nonneg_iff_isPositive.mp
          (map_nonneg (restrictRep π K hK) ha)).inner_nonneg_right η
  ⟨ω.toWeakDual, by
    rw [TauCeti.mem_stateSpace_iff_map_one]
    refine ⟨fun a ha ↦ ω.map_nonneg ha, ?_⟩
    change ⟪η, restrictRep π K hK 1 η⟫_ℂ = 1
    simp [inner_self_eq_norm_sq_to_K, hη]⟩

private lemma blockState_apply {A H : Type*} [CStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (π : A →⋆ₐ[ℂ] (H →L[ℂ] H)) (K : Submodule ℂ H) [CompleteSpace K]
    (hK : ∀ (a : A) {v : H}, v ∈ K → π a v ∈ K) (η : K) (hη : ‖η‖ = 1) (a : A) :
    (blockState π K hK η hη).1 a = ⟪(η : H), π a (η : H)⟫_ℂ := rfl

private lemma exists_block_ucp.{u} {A H : Type u} [CStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (S : OperatorSubsystem A) (π : A →⋆ₐ[ℂ] (H →L[ℂ] H))
    (K : Submodule ℂ H) [CompleteSpace K]
    (hK : ∀ (a : A) {v : H}, v ∈ K → π a v ∈ K)
    (η : K) (hη : ‖η‖ = 1) (ψ : TauCeti.stateSpace A)
    (hdil : DilationLe S (blockState π K hK η hη) ψ) :
    ∃ Φ_K : A →CP (K →L[ℂ] K),
      Φ_K 1 = 1 ∧
      (∀ s ∈ S, Φ_K s = restrictRep π K hK s) ∧
      ∀ a : A, ⟪η, Φ_K a η⟫_ℂ = ψ.1 a :=
  (dilationLe_iff_forall_isStateRep.{u, u} S (blockState π K hK η hη) ψ).mp hdil
    (restrictRep π K hK) η ⟨hη, fun _ ↦ rfl⟩

private lemma exists_ucp_commutant_of_cyclic_rep.{u}
    {A H : Type u} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {S : OperatorSubsystem A} {φ ψ : TauCeti.stateSpace A}
    (π : A →⋆ₐ[ℂ] (H →L[ℂ] H)) (ξ : H)
    (hcyc : DenseRange (fun a : A ↦ π a ξ))
    (hrep : IsStateRep φ.1 π ξ)
    (hφψ : IntegralSubdivisionLe S φ ψ)
    (ℱ : Finset (H →L[ℂ] H))
    (hℱ_comm : ∀ P ∈ ℱ, P ∈ π.toNonUnitalStarAlgHom.commutant)
    (hℱ_proj : ∀ P ∈ ℱ, IsStarProjection P)
    (hℱ_pair : ∀ P₁ ∈ ℱ, ∀ P₂ ∈ ℱ, Commute P₁ P₂) :
    ∃ Φ : A →CP (H →L[ℂ] H),
      Φ 1 = 1 ∧
      (∀ s ∈ S, Φ s = π s) ∧
      (∀ a : A, ⟪ξ, Φ a ξ⟫_ℂ = ψ.1 a) ∧
      ∀ a : A, ∀ P ∈ ℱ, Commute (Φ a) P := by
  classical
  let _ : MeasurableSpace (TauCeti.stateSpace A) := stateSpaceBorel A
  have _ : BorelSpace (TauCeti.stateSpace A) := borelSpace_stateSpaceBorel A
  have _ : MeasurableSingletonClass (TauCeti.stateSpace A) :=
    ⟨fun α ↦ isClosed_singleton.measurableSet⟩
  obtain ⟨m, Q, hQ_prop, hQ_orth, hQ_sum, hQ_span⟩ :=
    VonNeumannAlgebra.exists_orthogonal_projection_partition_finset
      (M := π.toNonUnitalStarAlgHom.commutant) ℱ hℱ_comm hℱ_proj hℱ_pair
  have hQ_comm : ∀ (j : Fin m) (a : A), Q j * π a = π a * Q j := fun j a ↦
    NonUnitalStarAlgHom.mem_commutant_iff.mp (hQ_prop j).1 a
  have hQ_idem : ∀ j : Fin m, Q j * Q j = Q j := fun j ↦ (hQ_prop j).2.1.isIdempotentElem
  have hQ_adj : ∀ j : Fin m, (Q j).adjoint = Q j := fun j ↦ by
    rw [← ContinuousLinearMap.star_eq_adjoint]
    exact (hQ_prop j).2.1.isSelfAdjoint.star_eq
  have hQξ_ne : ∀ j : Fin m, Q j ξ ≠ 0 := by
    intro j h0
    apply (hQ_prop j).2.2
    ext x
    have hsub : Set.range (fun a : A ↦ π a ξ) ⊆ {y : H | Q j y = 0} := by
      rintro _ ⟨a, rfl⟩
      calc Q j (π a ξ) = (Q j * π a) ξ := rfl
        _ = (π a * Q j) ξ := by rw [hQ_comm j a]
        _ = π a (Q j ξ) := rfl
        _ = 0 := by rw [h0, map_zero]
    have hcl : closure (Set.range fun a : A ↦ π a ξ) ⊆ {y : H | Q j y = 0} :=
      closure_minimal hsub ((isClosed_singleton (x := (0 : H))).preimage (Q j).continuous)
    exact hcl (hcyc x)
  let t : Fin m → ℝ := fun j ↦ ‖Q j ξ‖ ^ 2
  have ht_pos : ∀ j : Fin m, 0 < t j := fun j ↦ sq_pos_of_pos (norm_pos_iff.mpr (hQξ_ne j))
  have ht_nonneg : ∀ j : Fin m, 0 ≤ t j := fun j ↦ (ht_pos j).le
  have ht_coe : ∀ j : Fin m, (t j : ℂ) = ⟪ξ, Q j ξ⟫_ℂ := fun j ↦ by
    have hsq : ((‖Q j ξ‖ : ℂ)) ^ 2 = ⟪Q j ξ, Q j ξ⟫_ℂ := by simp [inner_self_eq_norm_sq_to_K]
    dsimp [t]
    rw [Complex.ofReal_pow, hsq, ← ContinuousLinearMap.adjoint_inner_right, hQ_adj j]
    exact congrArg (inner ℂ ξ) (DFunLike.congr_fun (hQ_idem j) ξ)
  have ht_sum_complex : ∑ j : Fin m, (t j : ℂ) = 1 := by
    simp_rw [ht_coe]
    rw [← inner_sum, ← sum_apply, hQ_sum, one_apply_eq_self,
      inner_self_eq_norm_sq_to_K, hrep.1]
    simp
  have ht_sum : ∑ j : Fin m, t j = 1 := by
    have hre := congrArg Complex.re ht_sum_complex
    simpa using hre
  have hK_complete : ∀ j : Fin m, CompleteSpace (projRange (Q j)) := fun j ↦
    (isClosed_projRange (hQ_prop j).2.1).completeSpace_coe
  have hQ_range_self : ∀ (j : Fin m) {v : H}, v ∈ projRange (Q j) → Q j v = v := by
    intro j v hv
    rcases hv with ⟨y, rfl⟩
    exact DFunLike.congr_fun (hQ_idem j) y
  have hK_inv : ∀ (j : Fin m) (a : A) {v : H}, v ∈ projRange (Q j) → π a v ∈ projRange (Q j) := by
    intro j a v hv
    refine ⟨π a v, ?_⟩
    calc Q j (π a v) = (Q j * π a) v := rfl
      _ = (π a * Q j) v := by rw [hQ_comm j a]
      _ = π a (Q j v) := rfl
      _ = π a v := by rw [hQ_range_self j hv]
  let ξ_sub : ∀ j : Fin m, projRange (Q j) := fun j ↦
    ((Real.sqrt (t j))⁻¹ : ℂ) • (projRange (Q j)).orthogonalProjectionOnto ξ
  have hξ_sub_coe :
      ∀ j : Fin m, ((ξ_sub j : projRange (Q j)) : H) = ((Real.sqrt (t j))⁻¹ : ℂ) • Q j ξ := by
    intro j
    change ((Real.sqrt (t j))⁻¹ : ℂ) •
      ((projRange (Q j)).subtypeL ((projRange (Q j)).orthogonalProjectionOnto ξ)) = _
    rw [projRange_subtypeL_comp_orth (hQ_prop j).2.1 ξ]
  have hξ_sub_norm : ∀ j : Fin m, ‖ξ_sub j‖ = 1 := by
    intro j
    change ‖((ξ_sub j : projRange (Q j)) : H)‖ = 1
    rw [hξ_sub_coe j, norm_smul, norm_inv, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sqrt_sq (norm_nonneg _),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr (hQξ_ne j))]
  let φs : Fin m → TauCeti.stateSpace A := fun j ↦
    blockState π (projRange (Q j)) (hK_inv j) (ξ_sub j) (hξ_sub_norm j)
  have hφs_decomp : ∀ a : A, ∑ j : Fin m, (t j : ℂ) * (φs j).1 a = φ.1 a := by
    intro a
    have hterm : ∀ j : Fin m, (t j : ℂ) * (φs j).1 a = ⟪ξ, Q j (π a ξ)⟫_ℂ := by
      intro j
      rw [blockState_apply, hξ_sub_coe j, map_smul, inner_smul_left, inner_smul_right,
        map_inv₀, Complex.conj_ofReal]
      have hsqrt_sq : ((Real.sqrt (t j))⁻¹ : ℂ) * ((Real.sqrt (t j))⁻¹ : ℂ) = ((t j : ℂ))⁻¹ := by
        norm_cast
        rw [← mul_inv, Real.mul_self_sqrt (ht_nonneg j)]
      rw [← mul_assoc ((Real.sqrt (t j))⁻¹ : ℂ), hsqrt_sq, ← mul_assoc (t j : ℂ),
        mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr (ht_pos j).ne'), one_mul,
        ← ContinuousLinearMap.adjoint_inner_right, hQ_adj j]
      have hQπ : Q j (π a (Q j ξ)) = Q j (π a ξ) := by
        calc Q j (π a (Q j ξ)) = (Q j * (π a * Q j)) ξ := rfl
          _ = (Q j * (Q j * π a)) ξ := by rw [hQ_comm j a]
          _ = ((Q j * Q j) * π a) ξ := by rw [mul_assoc]
          _ = (Q j * π a) ξ := by rw [hQ_idem j]
          _ = Q j (π a ξ) := rfl
      rw [hQπ]
    simp_rw [hterm]
    rw [← inner_sum, ← sum_apply, hQ_sum, one_apply_eq_self, hrep.2 a]
  let μ : Measure (TauCeti.stateSpace A) :=
    ∑ j : Fin m, ENNReal.ofReal (t j) • Measure.dirac (φs j)
  have hμ_prob : IsProbabilityMeasure μ := by
    refine ⟨?_⟩
    dsimp [μ]
    rw [finset_sum_measure_apply]
    simp only [smul_apply, smul_eq_mul, Measure.dirac_apply' _ MeasurableSet.univ,
      Set.indicator_univ, Pi.one_apply, mul_one]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun j _ ↦ ht_nonneg j), ht_sum, ENNReal.ofReal_one]
  have hbary : stateBarycenter μ = φ.1 := by
    refine DFunLike.ext _ _ fun a ↦ ?_
    rw [stateBarycenter_apply, integral_finset_dirac_sum Finset.univ t (fun j _ ↦ ht_nonneg j)
      φs (fun α ↦ α.1 a)]
    exact hφs_decomp a
  obtain ⟨ψf, -, hae_dil, hint_ψ⟩ := hφψ μ hbary
  have hdil_j : ∀ j : Fin m, DilationLe S (φs j) (ψf (φs j)) := by
    intro j
    by_contra hnot
    have hsub : ({φs j} : Set (TauCeti.stateSpace A)) ⊆
        {α : TauCeti.stateSpace A | ¬ DilationLe S α (ψf α)} :=
      Set.singleton_subset_iff.mpr hnot
    have hle : μ {φs j} ≤ 0 := by
      calc μ {φs j} = μ.completion {φs j} := (Measure.completion_apply μ {φs j}).symm
        _ ≤ μ.completion {α : TauCeti.stateSpace A | ¬ DilationLe S α (ψf α)} :=
            measure_mono hsub
        _ = 0 := ae_iff.mp hae_dil
    have hpos : (0 : ENNReal) < μ {φs j} := by
      have hterm : ENNReal.ofReal (t j) ≤ μ {φs j} := by
        have h1 : (ENNReal.ofReal (t j) • Measure.dirac (φs j)) {φs j} ≤
            ∑ k : Fin m, (ENNReal.ofReal (t k) • Measure.dirac (φs k)) {φs j} :=
          Finset.single_le_sum
            (f := fun k : Fin m ↦ (ENNReal.ofReal (t k) • Measure.dirac (φs k)) {φs j})
            (fun _ _ ↦ by positivity) (Finset.mem_univ j)
        simpa [μ, finset_sum_measure_apply] using h1
      exact lt_of_lt_of_le (ENNReal.ofReal_pos.mpr (ht_pos j)) hterm
    exact not_lt_of_ge hle hpos
  have hΦj_ex : ∀ j : Fin m, ∃ Φ_j : A →CP (projRange (Q j) →L[ℂ] projRange (Q j)),
      Φ_j 1 = 1 ∧ (∀ s ∈ S, Φ_j s = restrictRep π (projRange (Q j)) (hK_inv j) s) ∧
      ∀ a : A, ⟪ξ_sub j, Φ_j a (ξ_sub j)⟫_ℂ = (ψf (φs j)).1 a := fun j ↦
    exists_block_ucp S π (projRange (Q j)) (hK_inv j) (ξ_sub j) (hξ_sub_norm j)
      (ψf (φs j)) (hdil_j j)
  choose Φ_j hΦj1 hΦjS hΦjvec using hΦj_ex
  let Φ_ℱ : A →CP (H →L[ℂ] H) :=
    cpSum fun j : Fin m ↦ compressCP (Φ_j j) (projRange (Q j)).orthogonalProjectionOnto
  have hΦ_apply : ∀ (a : A) (x : H),
      Φ_ℱ a x = ∑ j : Fin m,
        (projRange (Q j)).subtypeL (Φ_j j a ((projRange (Q j)).orthogonalProjectionOnto x)) := by
    intro a x
    rw [cpSum_apply, sum_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [compressCP_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      ← projRange_subtypeL_adjoint (Q j), ContinuousLinearMap.adjoint_adjoint]
  refine ⟨Φ_ℱ, ?_, ?_, ?_, ?_⟩
  · ext x
    rw [hΦ_apply 1 x, one_apply_eq_self]
    simp_rw [hΦj1, one_apply_eq_self, projRange_subtypeL_comp_orth (hQ_prop _).2.1]
    rw [← sum_apply, hQ_sum, one_apply_eq_self]
  · intro s hs
    ext x
    rw [hΦ_apply s x]
    have hterm : ∀ j : Fin m,
        (projRange (Q j)).subtypeL (Φ_j j s ((projRange (Q j)).orthogonalProjectionOnto x)) =
          π s (Q j x) := fun j ↦ by
      rw [hΦjS j s hs]
      exact congrArg (π s) (projRange_subtypeL_comp_orth (hQ_prop j).2.1 x)
    simp_rw [hterm]
    rw [← map_sum, ← sum_apply, hQ_sum, one_apply_eq_self]
  · intro a
    rw [hΦ_apply a ξ, inner_sum]
    have hterm : ∀ j : Fin m,
        ⟪ξ, (projRange (Q j)).subtypeL
          (Φ_j j a ((projRange (Q j)).orthogonalProjectionOnto ξ))⟫_ℂ =
          (t j : ℂ) * (ψf (φs j)).1 a := by
      intro j
      rw [← ContinuousLinearMap.adjoint_inner_left, projRange_subtypeL_adjoint (Q j)]
      have horth_eq :
          (projRange (Q j)).orthogonalProjectionOnto ξ = (Real.sqrt (t j) : ℂ) • ξ_sub j := by
        dsimp [ξ_sub]
        rw [← smul_assoc, Complex.real_smul, mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr
          (Real.sqrt_ne_zero'.mpr (ht_pos j))), one_smul]
      rw [horth_eq, map_smul, inner_smul_left, inner_smul_right, Complex.conj_ofReal, hΦjvec j a]
      have hsqrt_mul : (Real.sqrt (t j) : ℂ) * (Real.sqrt (t j) : ℂ) = (t j : ℂ) := by
        norm_cast
        exact Real.mul_self_sqrt (ht_nonneg j)
      rw [← mul_assoc, hsqrt_mul]
    simp_rw [hterm]
    exact (integral_completion_finset_dirac_sum t ht_nonneg φs
      (fun α ↦ (ψf α).1 a)).symm.trans (hint_ψ a)
  · have hcomm_Q : ∀ (a : A) (k : Fin m), Commute (Φ_ℱ a) (Q k) := by
      intro a k
      ext x
      change Φ_ℱ a (Q k x) = Q k (Φ_ℱ a x)
      rw [hΦ_apply a (Q k x), hΦ_apply a x, map_sum]
      have hterm : ∀ j : Fin m,
          (projRange (Q j)).subtypeL
            (Φ_j j a ((projRange (Q j)).orthogonalProjectionOnto (Q k x))) =
          Q k ((projRange (Q j)).subtypeL
            (Φ_j j a ((projRange (Q j)).orthogonalProjectionOnto x))) := by
        intro j
        by_cases hjk : j = k
        · subst hjk
          have hproj_idem : (projRange (Q j)).orthogonalProjectionOnto (Q j x) =
              (projRange (Q j)).orthogonalProjectionOnto x := by
            apply Subtype.ext
            change (projRange (Q j)).subtypeL ((projRange (Q j)).orthogonalProjectionOnto (Q j x)) =
              (projRange (Q j)).subtypeL ((projRange (Q j)).orthogonalProjectionOnto x)
            rw [projRange_subtypeL_comp_orth (hQ_prop j).2.1 (Q j x),
              projRange_subtypeL_comp_orth (hQ_prop j).2.1 x]
            exact DFunLike.congr_fun (hQ_idem j) x
          rw [hproj_idem]
          symm
          exact hQ_range_self j (Φ_j j a ((projRange (Q j)).orthogonalProjectionOnto x)).2
        · have horth_zero : (projRange (Q j)).orthogonalProjectionOnto (Q k x) = 0 := by
            apply Subtype.ext
            change (projRange (Q j)).subtypeL
              ((projRange (Q j)).orthogonalProjectionOnto (Q k x)) = 0
            rw [projRange_subtypeL_comp_orth (hQ_prop j).2.1 (Q k x)]
            exact DFunLike.congr_fun (hQ_orth j k hjk) x
          have hQ_zero : Q k ((projRange (Q j)).subtypeL
              (Φ_j j a ((projRange (Q j)).orthogonalProjectionOnto x))) = 0 := by
            let v := Φ_j j a ((projRange (Q j)).orthogonalProjectionOnto x)
            change Q k v.1 = 0
            rw [← hQ_range_self j v.2]
            exact DFunLike.congr_fun (hQ_orth k j (Ne.symm hjk)) v.1
          rw [horth_zero, map_zero, map_zero, hQ_zero]
      exact Finset.sum_congr rfl fun j _ ↦ hterm j
    intro a P hP
    obtain ⟨s, rfl⟩ := hQ_span P hP
    exact Commute.sum_right _ _ _ fun k _ ↦ hcomm_Q a k

/-- **Finite commuting projections lemma**: if `IntegralSubdivisionLe S φ ψ` holds and `ℱ` is a
finite set of pairwise commuting $*$-projections in the commutant of `gnsRep φ.1 φ.2`, then
there exists a unital completely positive map
`Φ : A →CP (gnsSpace φ.1 φ.2 →L[ℂ] gnsSpace φ.1 φ.2)` agreeing with `gnsRep φ.1 φ.2` on `S`,
inducing `ψ` at `gnsVec φ.1 φ.2`, and commuting with every projection in `ℱ`. -/
theorem exists_ucp_commutant_of_integralSubdivisionLe
    {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    {S : OperatorSubsystem A} {φ ψ : TauCeti.stateSpace A}
    (hφψ : IntegralSubdivisionLe S φ ψ)
    (ℱ : Finset (gnsSpace φ.1 φ.2 →L[ℂ] gnsSpace φ.1 φ.2))
    (hℱ_comm : ∀ P ∈ ℱ, P ∈ (gnsRep φ.1 φ.2).toNonUnitalStarAlgHom.commutant)
    (hℱ_proj : ∀ P ∈ ℱ, IsStarProjection P)
    (hℱ_pair : ∀ P₁ ∈ ℱ, ∀ P₂ ∈ ℱ, Commute P₁ P₂) :
    ∃ Φ : A →CP (gnsSpace φ.1 φ.2 →L[ℂ] gnsSpace φ.1 φ.2),
      Φ 1 = 1 ∧
      (∀ s ∈ S, Φ s = gnsRep φ.1 φ.2 s) ∧
      (∀ a : A, ⟪gnsVec φ.1 φ.2, Φ a (gnsVec φ.1 φ.2)⟫_ℂ = ψ.1 a) ∧
      ∀ a : A, ∀ P ∈ ℱ, Commute (Φ a) P :=
  exists_ucp_commutant_of_cyclic_rep (gnsRep φ.1 φ.2) (gnsVec φ.1 φ.2)
    (denseRange_gnsRep_gnsVec φ.1 φ.2) (isStateRep_gns φ.1 φ.2) hφψ ℱ hℱ_comm hℱ_proj hℱ_pair

end CommutingProjections

/-! ### Theorem 5.2 and Corollaries 5.3–5.4 -/

section MainEquivalence

private noncomputable def wotLimitCP {A H : Type*} [CStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {α : Type*} (𝒰 : Ultrafilter α) (Φ_net : α → A →CP (H →L[ℂ] H))
    (Φ_op : A → H →L[ℂ] H)
    (hlim : ∀ (a : A) (x y : H), Tendsto (fun i ↦ ⟪y, Φ_net i a x⟫_ℂ) 𝒰 (𝓝 ⟪y, Φ_op a x⟫_ℂ)) :
    A →CP (H →L[ℂ] H) where
  toLinearMap :=
    { toFun := Φ_op
      map_add' := fun a b ↦ clm_eq_of_forall_inner_eq fun x y ↦ by
        have h1 : Tendsto (fun i ↦ ⟪y, Φ_net i (a + b) x⟫_ℂ) 𝒰
            (𝓝 (⟪y, Φ_op a x⟫_ℂ + ⟪y, Φ_op b x⟫_ℂ)) := by
          have hadd := (hlim a x y).add (hlim b x y)
          simpa [map_add, add_apply, inner_add_right] using hadd
        rw [← inner_add_right] at h1
        exact tendsto_nhds_unique (hlim (a + b) x y) h1
      map_smul' := fun c a ↦ clm_eq_of_forall_inner_eq fun x y ↦ by
        have h1 : Tendsto (fun i ↦ ⟪y, Φ_net i (c • a) x⟫_ℂ) 𝒰 (𝓝 (c * ⟪y, Φ_op a x⟫_ℂ)) := by
          have hsmul := (hlim a x y).const_mul c
          simpa [map_smul, smul_apply, inner_smul_right] using hsmul
        rw [← inner_smul_right] at h1
        exact tendsto_nhds_unique (hlim (c • a) x y) h1 }
  map_cstarMatrix_nonneg' k Z hZ := by
    rw [CStarMatrix.nonneg_iff_forall_sum_nonneg]
    intro X
    refine clm_nonneg_of_forall_inner_nonneg fun v ↦ ?_
    have hnet_nonneg : ∀ i : α,
        0 ≤ ⟪v, (∑ r : Fin k, ∑ s : Fin k, star (X r) * Φ_net i (Z r s) * X s) v⟫_ℂ := by
      intro i
      have hmat : 0 ≤ ∑ r : Fin k, ∑ s : Fin k, star (X r) * Φ_net i (Z r s) * X s :=
        CStarMatrix.nonneg_iff_forall_sum_nonneg.mp ((Φ_net i).map_cstarMatrix_nonneg Z hZ) X
      exact (ContinuousLinearMap.nonneg_iff_isPositive.mp hmat).inner_nonneg_right v
    have hrewrite : ∀ (T : Fin k → Fin k → H →L[ℂ] H),
        ⟪v, (∑ r : Fin k, ∑ s : Fin k, star (X r) * T r s * X s) v⟫_ℂ =
          ∑ r : Fin k, ∑ s : Fin k, ⟪X r v, T r s (X s v)⟫_ℂ := fun T ↦ by
      simp_rw [sum_apply, inner_sum, clm_mul_apply,
        ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right]
    have hsum_lim :
        Tendsto
          (fun i ↦ ⟪v, (∑ r : Fin k, ∑ s : Fin k, star (X r) * Φ_net i (Z r s) * X s) v⟫_ℂ)
          𝒰
          (𝓝 ⟪v, (∑ r : Fin k, ∑ s : Fin k, star (X r) * Φ_op (Z r s) * X s) v⟫_ℂ) := by
      rw [hrewrite]
      simp_rw [hrewrite]
      exact tendsto_finset_sum_filter Finset.univ fun r _ ↦
        tendsto_finset_sum_filter Finset.univ fun s _ ↦ hlim (Z r s) (X s v) (X r v)
    have hre_nonneg :
        0 ≤ (⟪v, (∑ r : Fin k, ∑ s : Fin k, star (X r) * Φ_op (Z r s) * X s) v⟫_ℂ).re :=
      isClosed_Ici.mem_of_tendsto (Complex.continuous_re.continuousAt.tendsto.comp hsum_lim)
        (Eventually.of_forall fun i ↦ (Complex.nonneg_iff.mp (hnet_nonneg i)).1)
    have him_zero :
        (⟪v, (∑ r : Fin k, ∑ s : Fin k, star (X r) * Φ_op (Z r s) * X s) v⟫_ℂ).im = 0 :=
      isClosed_singleton.mem_of_tendsto (Complex.continuous_im.continuousAt.tendsto.comp hsum_lim)
        (Eventually.of_forall fun i ↦ (Complex.nonneg_iff.mp (hnet_nonneg i)).2.symm)
    exact Complex.nonneg_iff.mpr ⟨hre_nonneg, him_zero.symm⟩

private lemma exists_vn_ucp_of_integralSubdivisionLe.{u}
    {A H : Type u} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {S : OperatorSubsystem A} {φ ψ : TauCeti.stateSpace A}
    (π : A →⋆ₐ[ℂ] (H →L[ℂ] H)) (ξ : H)
    (hcyc : DenseRange (fun a : A ↦ π a ξ))
    (hrep : IsStateRep φ.1 π ξ)
    (hmf : IsMultiplicityFree π)
    (hφψ : IntegralSubdivisionLe S φ ψ) :
    ∃ Φ : A →CP (H →L[ℂ] H),
      Φ 1 = 1 ∧
      (∀ a : A, Φ a ∈ π.toNonUnitalStarAlgHom.vonNeumannAlgebra) ∧
      (∀ s ∈ S, Φ s = π s) ∧
      ∀ a : A, ⟪ξ, Φ a ξ⟫_ℂ = ψ.1 a := by
  classical
  let ProjSet := {P : H →L[ℂ] H // P ∈ π.toNonUnitalStarAlgHom.commutant ∧ IsStarProjection P}
  have hnet_ex : ∀ ℱ : Finset ProjSet, ∃ Φ_ℱ : A →CP (H →L[ℂ] H),
      Φ_ℱ 1 = 1 ∧
      (∀ s ∈ S, Φ_ℱ s = π s) ∧
      (∀ a : A, ⟪ξ, Φ_ℱ a ξ⟫_ℂ = ψ.1 a) ∧
      ∀ a : A, ∀ P ∈ ℱ, Commute (Φ_ℱ a) P.1 := by
    intro ℱ
    obtain ⟨Φ_ℱ, h1, hS, hvec, hcomm⟩ :=
      exists_ucp_commutant_of_cyclic_rep π ξ hcyc hrep hφψ (ℱ.image Subtype.val)
        (fun P hP ↦ by
          rcases Finset.mem_image.mp hP with ⟨p, _, rfl⟩
          exact p.2.1)
        (fun P hP ↦ by
          rcases Finset.mem_image.mp hP with ⟨p, _, rfl⟩
          exact p.2.2)
        (fun P₁ hP₁ P₂ hP₂ ↦ by
          rcases Finset.mem_image.mp hP₁ with ⟨p₁, _, rfl⟩
          rcases Finset.mem_image.mp hP₂ with ⟨p₂, _, rfl⟩
          exact hmf p₁.1 p₂.1 p₁.2.1 p₂.2.1)
    exact ⟨Φ_ℱ, h1, hS, hvec, fun a p hp ↦ hcomm a p.1 (Finset.mem_image_of_mem Subtype.val hp)⟩
  choose Φ_net hΦ1 hΦS hΦvec hΦcomm using hnet_ex
  let 𝒰 : Ultrafilter (Finset ProjSet) := Ultrafilter.of (atTop : Filter (Finset ProjSet))
  have h𝒰_le : (𝒰 : Filter (Finset ProjSet)) ≤ atTop := Ultrafilter.of_le atTop
  have hnorm_bound : ∀ (a : A) (ℱ : Finset ProjSet), ‖Φ_net ℱ a‖ ≤ ‖a‖ := by
    intro a ℱ
    calc ‖Φ_net ℱ a‖ ≤ ‖Φ_net ℱ 1‖ * ‖a‖ := (Φ_net ℱ).norm_apply_le a
      _ = ‖(1 : H →L[ℂ] H)‖ * ‖a‖ := by rw [hΦ1 ℱ]
      _ ≤ 1 * ‖a‖ := by
          gcongr
          rw [ContinuousLinearMap.one_def]
          exact ContinuousLinearMap.norm_id_le
      _ = ‖a‖ := one_mul ‖a‖
  have hlim_ex : ∀ a : A, ∃ T : H →L[ℂ] H,
      ‖T‖ ≤ ‖a‖ ∧
      Tendsto (fun ℱ ↦ ContinuousLinearMapWOT.ofCLM (Φ_net ℱ a)) 𝒰
        (𝓝 (ContinuousLinearMapWOT.ofCLM T)) := by
    intro a
    refine ContinuousLinearMapWOT.exists_norm_le_tendsto_of_tendsto_inner
      (Eventually.of_forall fun ℱ ↦ hnorm_bound a ℱ) fun x y ↦ ?_
    let f_xy : Finset ProjSet → ℂ := fun ℱ ↦ ⟪y, Φ_net ℱ a x⟫_ℂ
    have hmem : Metric.closedBall (0 : ℂ) (‖y‖ * ‖a‖ * ‖x‖) ∈ 𝒰.map f_xy := by
      refine Ultrafilter.mem_map.mpr (Eventually.of_forall fun ℱ ↦ ?_)
      rw [Metric.mem_closedBall, dist_zero_right]
      calc ‖⟪y, Φ_net ℱ a x⟫_ℂ‖ ≤ ‖y‖ * ‖Φ_net ℱ a x‖ := norm_inner_le_norm _ _
        _ ≤ ‖y‖ * (‖a‖ * ‖x‖) := by
            gcongr
            exact (Φ_net ℱ a).le_of_opNorm_le (hnorm_bound a ℱ) x
        _ = ‖y‖ * ‖a‖ * ‖x‖ := by ring
    obtain ⟨c, -, hc⟩ := (isCompact_closedBall (0 : ℂ) _).ultrafilter_le_nhds _
      (le_principal_iff.mpr hmem)
    exact ⟨c, by rwa [Ultrafilter.coe_map] at hc⟩
  choose Φ_op _ hΦ_op_wot using hlim_ex
  have hlim : ∀ (a : A) (x y : H), Tendsto (fun ℱ ↦ ⟪y, Φ_net ℱ a x⟫_ℂ) 𝒰 (𝓝 ⟪y, Φ_op a x⟫_ℂ) :=
    fun a x y ↦
      (ContinuousLinearMapWOT.tendsto_iff_forall_inner_apply_tendsto.mp (hΦ_op_wot a)) x y
  let Φ : A →CP (H →L[ℂ] H) := wotLimitCP 𝒰 Φ_net Φ_op hlim
  refine ⟨Φ, ?_, ?_, ?_, ?_⟩
  · refine clm_eq_of_forall_inner_eq fun x y ↦ ?_
    have hconst : Tendsto (fun _ : Finset ProjSet ↦ ⟪y, (1 : H →L[ℂ] H) x⟫_ℂ) 𝒰
        (𝓝 ⟪y, (1 : H →L[ℂ] H) x⟫_ℂ) := tendsto_const_nhds
    have h1 := hlim 1 x y
    simp_rw [hΦ1] at h1
    exact tendsto_nhds_unique h1 hconst
  · intro a
    rw [VonNeumannAlgebra.mem_iff_forall_commutant_isStarProjection]
    intro P hPM hPproj
    let p : ProjSet := ⟨P, hPM, hPproj⟩
    have hev : ∀ᶠ ℱ : Finset ProjSet in 𝒰, p ∈ ℱ :=
      Filter.mem_of_superset (h𝒰_le (Filter.mem_atTop {p})) fun ℱ hℱ ↦
        hℱ (Finset.mem_singleton_self p)
    refine clm_eq_of_forall_inner_eq fun x y ↦ ?_
    have h1 : Tendsto (fun ℱ ↦ ⟪y, Φ_net ℱ a (P x)⟫_ℂ) 𝒰 (𝓝 ⟪y, Φ a (P x)⟫_ℂ) :=
      hlim a (P x) y
    have h2 : Tendsto (fun ℱ ↦ ⟪P.adjoint y, Φ_net ℱ a x⟫_ℂ) 𝒰 (𝓝 ⟪P.adjoint y, Φ a x⟫_ℂ) :=
      hlim a x (P.adjoint y)
    have heq_ev : (fun ℱ ↦ ⟪y, Φ_net ℱ a (P x)⟫_ℂ) =ᶠ[𝒰]
        fun ℱ ↦ ⟪P.adjoint y, Φ_net ℱ a x⟫_ℂ := by
      filter_upwards [hev] with ℱ hpℱ
      have hcomm := DFunLike.congr_fun (hΦcomm ℱ a p hpℱ) x
      change Φ_net ℱ a (P x) = P (Φ_net ℱ a x) at hcomm
      rw [hcomm, ContinuousLinearMap.adjoint_inner_left]
    have hlim_eq := tendsto_nhds_unique (h1.congr' heq_ev) h2
    rw [ContinuousLinearMap.adjoint_inner_left] at hlim_eq
    exact hlim_eq
  · intro s hs
    refine clm_eq_of_forall_inner_eq fun x y ↦ ?_
    have hconst : Tendsto (fun _ : Finset ProjSet ↦ ⟪y, π s x⟫_ℂ) 𝒰 (𝓝 ⟪y, π s x⟫_ℂ) :=
      tendsto_const_nhds
    have hs_lim := hlim s x y
    simp_rw [hΦS _ s hs] at hs_lim
    exact tendsto_nhds_unique hs_lim hconst
  · intro a
    have hconst : Tendsto (fun _ : Finset ProjSet ↦ ψ.1 a) 𝒰 (𝓝 (ψ.1 a)) := tendsto_const_nhds
    have hvec_lim := hlim a ξ ξ
    simp_rw [hΦvec] at hvec_lim
    exact tendsto_nhds_unique hvec_lim hconst

/-- **Backward implication from integral subdivision to strong dilation**: when
`gnsRep φ.1 φ.2` is multiplicity-free, `IntegralSubdivisionLe S φ ψ` implies
`StrongDilationLe S φ ψ`. -/
theorem integralSubdivisionLe_imp_strongDilationLe_of_isMultiplicityFree
    {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    {S : OperatorSubsystem A} {φ ψ : TauCeti.stateSpace A}
    (hmf : IsMultiplicityFree (gnsRep φ.1 φ.2))
    (hφψ : IntegralSubdivisionLe S φ ψ) :
    StrongDilationLe S φ ψ :=
  exists_vn_ucp_of_integralSubdivisionLe (gnsRep φ.1 φ.2) (gnsVec φ.1 φ.2)
    (denseRange_gnsRep_gnsVec φ.1 φ.2) (isStateRep_gns φ.1 φ.2) hmf hφψ

/-- **Equivalence of strong dilation and integral subdivision in the multiplicity-free case**:
when `A` is separable and the GNS representation of `φ` is multiplicity-free,
`StrongDilationLe S φ ψ` holds if and only if `IntegralSubdivisionLe S φ ψ` holds. -/
theorem strongDilationLe_iff_integralSubdivisionLe_of_isMultiplicityFree
    {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A] [SeparableSpace A]
    {S : OperatorSubsystem A} {φ ψ : TauCeti.stateSpace A}
    (hmf : IsMultiplicityFree (gnsRep φ.1 φ.2)) :
    StrongDilationLe S φ ψ ↔ IntegralSubdivisionLe S φ ψ :=
  ⟨strongDilationLe_imp_integralSubdivisionLe,
    integralSubdivisionLe_imp_strongDilationLe_of_isMultiplicityFree hmf⟩

/-- **Maximality equivalence in the multiplicity-free case**: when `A` is separable and the GNS
representation of `φ` is multiplicity-free, `φ` is maximal in `StrongDilationLe S` if and only if
`φ` is maximal in `IntegralSubdivisionLe S`. -/
theorem isMaximal_strongDilationLe_iff_isMaximal_integralSubdivisionLe_of_isMultiplicityFree
    {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A] [SeparableSpace A]
    {S : OperatorSubsystem A} {φ : TauCeti.stateSpace A}
    (hmf : IsMultiplicityFree (gnsRep φ.1 φ.2)) :
    IsMaximal (StrongDilationLe S) φ ↔ IsMaximal (IntegralSubdivisionLe S) φ :=
  ⟨fun hmaxSD ψ hISD ↦ hmaxSD ψ
      ((strongDilationLe_iff_integralSubdivisionLe_of_isMultiplicityFree hmf).mpr hISD),
    fun hmaxISD ↦ isMaximal_integralSubdivisionLe_imp_isMaximal_strongDilationLe hmaxISD⟩

/-- **Equivalence of strong dilation and integral subdivision for commutative $C^*$-algebras**:
when `A` is a separable commutative $C^*$-algebra, `StrongDilationLe S φ ψ` holds if and only if
`IntegralSubdivisionLe S φ ψ` holds for all states `φ, ψ`. -/
theorem strongDilationLe_iff_integralSubdivisionLe_of_commCStarAlgebra
    {A : Type*} [CommCStarAlgebra A] [PartialOrder A] [StarOrderedRing A] [SeparableSpace A]
    (S : OperatorSubsystem A) (φ ψ : TauCeti.stateSpace A) :
    StrongDilationLe S φ ψ ↔ IntegralSubdivisionLe S φ ψ :=
  strongDilationLe_iff_integralSubdivisionLe_of_isMultiplicityFree
    (isMultiplicityFree_gnsRep_of_commCStarAlgebra φ.1 φ.2)

/-- **Maximality equivalence for commutative $C^*$-algebras**: when `A` is a separable
commutative $C^*$-algebra, a state `φ` is maximal in `StrongDilationLe S` if and only if `φ` is
maximal in `IntegralSubdivisionLe S`. -/
theorem isMaximal_strongDilationLe_iff_isMaximal_integralSubdivisionLe_of_commCStarAlgebra
    {A : Type*} [CommCStarAlgebra A] [PartialOrder A] [StarOrderedRing A] [SeparableSpace A]
    (S : OperatorSubsystem A) (φ : TauCeti.stateSpace A) :
    IsMaximal (StrongDilationLe S) φ ↔ IsMaximal (IntegralSubdivisionLe S) φ :=
  isMaximal_strongDilationLe_iff_isMaximal_integralSubdivisionLe_of_isMultiplicityFree
    (isMultiplicityFree_gnsRep_of_commCStarAlgebra φ.1 φ.2)

end MainEquivalence

/-! ### Concrete Non-Vacuity Witness -/

section NonVacuityWitness

/-- Concrete non-vacuity witness on the commutative $C^*$-algebra $\mathbb{C} \times \mathbb{C}$:
the uniform mixed state `φ₀ (z₁, z₂) = (1 / 2 : ℂ) * z₁ + (1 / 2 : ℂ) * z₂` is a non-pure state
whose GNS representation is multiplicity-free, and on `S = ⊤`, `StrongDilationLe S` and
`IntegralSubdivisionLe S` coincide and have the same maximal states. -/
theorem exists_prodComplex_multiplicityFree_witness :
    ∃ (φ₀ : WeakDual ℂ (ℂ × ℂ)) (hφ₀ : φ₀ ∈ TauCeti.stateSpace (ℂ × ℂ)),
      (∀ z : ℂ × ℂ, φ₀ z = (1 / 2 : ℂ) * z.1 + (1 / 2 : ℂ) * z.2) ∧
      φ₀ ∉ Set.extremePoints ℝ (TauCeti.stateSpace (ℂ × ℂ)) ∧
      IsMultiplicityFree (gnsRep φ₀ hφ₀) ∧
      (StrongDilationLe (⊤ : OperatorSubsystem (ℂ × ℂ)) ⟨φ₀, hφ₀⟩ ⟨φ₀, hφ₀⟩ ↔
        IntegralSubdivisionLe (⊤ : OperatorSubsystem (ℂ × ℂ)) ⟨φ₀, hφ₀⟩ ⟨φ₀, hφ₀⟩) ∧
      IsMaximal (StrongDilationLe (⊤ : OperatorSubsystem (ℂ × ℂ))) ⟨φ₀, hφ₀⟩ ∧
      IsMaximal (IntegralSubdivisionLe (⊤ : OperatorSubsystem (ℂ × ℂ))) ⟨φ₀, hφ₀⟩ := by
  let φ₁ : WeakDual ℂ (ℂ × ℂ) := StrongDual.toWeakDual (ContinuousLinearMap.fst ℂ ℂ ℂ)
  let φ₂ : WeakDual ℂ (ℂ × ℂ) := StrongDual.toWeakDual (ContinuousLinearMap.snd ℂ ℂ ℂ)
  let φ₀ : WeakDual ℂ (ℂ × ℂ) :=
    StrongDual.toWeakDual
      ((1 / 2 : ℂ) • ContinuousLinearMap.fst ℂ ℂ ℂ +
        (1 / 2 : ℂ) • ContinuousLinearMap.snd ℂ ℂ ℂ)
  have hφ₁ : φ₁ ∈ TauCeti.stateSpace (ℂ × ℂ) := by
    rw [TauCeti.mem_stateSpace_iff_map_one]
    exact ⟨fun z hz ↦ hz.1, rfl⟩
  have hφ₂ : φ₂ ∈ TauCeti.stateSpace (ℂ × ℂ) := by
    rw [TauCeti.mem_stateSpace_iff_map_one]
    exact ⟨fun z hz ↦ hz.2, rfl⟩
  have hφ₀_eval : ∀ z : ℂ × ℂ, φ₀ z = (1 / 2 : ℂ) * z.1 + (1 / 2 : ℂ) * z.2 := fun _ ↦ rfl
  have hφ₀ : φ₀ ∈ TauCeti.stateSpace (ℂ × ℂ) := by
    rw [TauCeti.mem_stateSpace_iff_map_one]
    refine ⟨fun z hz ↦ ?_, ?_⟩
    · rw [hφ₀_eval]
      have hhalf : (0 : ℂ) ≤ (1 / 2 : ℂ) := Complex.nonneg_iff.mpr ⟨by norm_num, by norm_num⟩
      exact add_nonneg (mul_nonneg hhalf hz.1) (mul_nonneg hhalf hz.2)
    · rw [hφ₀_eval]
      norm_num
  have hnot_pure : φ₀ ∉ Set.extremePoints ℝ (TauCeti.stateSpace (ℂ × ℂ)) := by
    intro hext
    have hcomb : (1 / 2 : ℝ) • φ₁ + (1 / 2 : ℝ) • φ₂ = φ₀ := by
      refine DFunLike.ext _ _ fun z ↦ ?_
      change ((1 / 2 : ℝ) : ℂ) * z.1 + ((1 / 2 : ℝ) : ℂ) * z.2 =
        (1 / 2 : ℂ) * z.1 + (1 / 2 : ℂ) * z.2
      norm_num
    have heq := hext.2 hφ₁ hφ₂
      ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, hcomb⟩
    have h10 := DFunLike.congr_fun heq ((1 : ℂ), (0 : ℂ))
    change (1 : ℂ) = (1 / 2 : ℂ) * 1 + (1 / 2 : ℂ) * 0 at h10
    norm_num at h10
  have hmax_sd : IsMaximal (StrongDilationLe (⊤ : OperatorSubsystem (ℂ × ℂ))) ⟨φ₀, hφ₀⟩ := by
    intro ψ hSD
    obtain ⟨Φ, -, -, hΦS, hΦvec⟩ := hSD
    refine Subtype.ext (DFunLike.ext _ _ fun a ↦ ?_)
    calc ψ.1 a = ⟪gnsVec φ₀ hφ₀, Φ a (gnsVec φ₀ hφ₀)⟫_ℂ := (hΦvec a).symm
      _ = ⟪gnsVec φ₀ hφ₀, gnsRep φ₀ hφ₀ a (gnsVec φ₀ hφ₀)⟫_ℂ := by
          rw [hΦS a (OperatorSubsystem.mem_top a)]
      _ = φ₀ a := inner_gnsVec_gnsRep φ₀ hφ₀ a
  have hmax_isd : IsMaximal (IntegralSubdivisionLe (⊤ : OperatorSubsystem (ℂ × ℂ))) ⟨φ₀, hφ₀⟩ := by
    intro ψ hISD
    exact hmax_sd ψ (integralSubdivisionLe_imp_strongDilationLe_of_isMultiplicityFree
      (isMultiplicityFree_gnsRep_of_commCStarAlgebra φ₀ hφ₀) hISD)
  exact ⟨φ₀, hφ₀, hφ₀_eval, hnot_pure, isMultiplicityFree_gnsRep_of_commCStarAlgebra φ₀ hφ₀,
    ⟨fun _ ↦ integralSubdivisionLe_refl _ _,
      fun h ↦ (hmax_isd _ h) ▸ strongDilationLe_refl _ _⟩,
    hmax_sd, hmax_isd⟩

end NonVacuityWitness

end Papers.arxiv_2608_17868
