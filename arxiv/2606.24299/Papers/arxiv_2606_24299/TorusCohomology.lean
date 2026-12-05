module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elia Saini, "On the Euler-Poincaré
   characteristic of parallel toric arrangements", arXiv:2606.24299 (v5),
   https://arxiv.org/abs/2606.24299. Original paper copyright (c) 2026 Elia Saini, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Geometry.Manifold.Diffeomorph
public import Mathlib.Geometry.Manifold.Instances.Sphere
public import Papers.arxiv_2606_24299.DeRhamEuler
public import Papers.arxiv_2606_24299.Defs
import PaperLib.Geometry.IndexTheory.BoxPoincare
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Geometry.Manifold.Algebra.SMul
import Mathlib.Geometry.Manifold.Instances.Icc
import TauCeti.Geometry.Manifold.ContMDiff.Subtype
import TauCeti.Geometry.Manifold.DeRham.NormedSpace
import TauCeti.Geometry.Manifold.Instances.Cylinder
import TauCeti.Geometry.Manifold.Instances.Sphere
import TauCeti.Geometry.Manifold.LocalDiffeomorph.OpenSubset
import TauCeti.LinearAlgebra.Exact

/-!
# De Rham Cohomology of Tori and Künneth Dimension Recursion

This module formalizes under standard Lean axioms the de Rham cohomology, Betti numbers, and
Euler–Poincaré characteristic of real and complex tori underlying Elia Saini, *"On the
Euler-Poincaré characteristic of parallel toric arrangements"*, `arXiv:2606.24299v5`:

1. The compact `n`-torus `CircleTorus n = (S¹)^n` and the smooth deformation retraction of
   `ComplexTorus n = (ℂˣ)^n` onto `CircleTorus n`, yielding isomorphic de Rham cohomology,
   equal Betti numbers, and equal Euler–Poincaré characteristics.
2. Mayer–Vietoris Künneth dimension recursion for `Circle × M` on any `C^∞` Hausdorff `σ`-compact
   manifold `M` modelled on a finite-dimensional real normed space, showing `b₀(S¹ × M) = b₀(M)`,
   `b_{k+1}(S¹ × M) = b_k(M) + b_{k+1}(M)`, and `χ_dR(S¹ × M) = 0`, together with the polar
   diffeomorphism `ℂˣ ≃ₘ S¹ × ℝ` and homotopy transfer to `χ_dR(ℂˣ × M) = 0`.
3. Inductive computation of `H^k_dR((S¹)^n) ≃ ℝ^{C(n,k)}`, Betti numbers `C(n, k)`, and vanishing
   Euler–Poincaré characteristic `χ_dR((S¹)^n) = χ_dR((ℂˣ)^n) = 0` for `1 ≤ n`.

## Main declarations

- `Papers.«arxiv-2606.24299».CircleTorus`, `Papers.«arxiv-2606.24299».circleTorusModel`
- `Papers.«arxiv-2606.24299».deRhamCohomology_complexTorus_equiv_circleTorus`,
  `Papers.«arxiv-2606.24299».deRhamBetti_complexTorus_eq_circleTorus`,
  `Papers.«arxiv-2606.24299».deRhamEulerChar_complexTorus_eq_circleTorus`
- `Papers.«arxiv-2606.24299».finiteDimensional_deRhamCohomology_circle_prod`,
  `Papers.«arxiv-2606.24299».deRhamBetti_circle_prod_zero`,
  `Papers.«arxiv-2606.24299».deRhamBetti_circle_prod_succ`,
  `Papers.«arxiv-2606.24299».deRhamEulerChar_circle_prod_eq_zero`
- `Papers.«arxiv-2606.24299».unitsComplexDiffeomorphCircleProdReal`,
  `Papers.«arxiv-2606.24299».finiteDimensional_deRhamCohomology_unitsComplex_prod`,
  `Papers.«arxiv-2606.24299».deRhamEulerChar_unitsComplex_prod_eq_zero`
- `Papers.«arxiv-2606.24299».circleTorusZeroDiffeomorph`,
  `Papers.«arxiv-2606.24299».circleTorusSuccDiffeomorph`
- `Papers.«arxiv-2606.24299».finiteDimensional_deRhamCohomology_circleTorus`,
  `Papers.«arxiv-2606.24299».deRhamBetti_circleTorus`,
  `Papers.«arxiv-2606.24299».nonempty_linearEquiv_deRhamCohomology_circleTorus`,
  `Papers.«arxiv-2606.24299».deRhamEulerChar_circleTorus_eq_zero`
- `Papers.«arxiv-2606.24299».finiteDimensional_deRhamCohomology_complexTorus`,
  `Papers.«arxiv-2606.24299».deRhamBetti_complexTorus`,
  `Papers.«arxiv-2606.24299».deRhamEulerChar_complexTorus_eq_zero`

## Source correspondence

- `Parallel_Toric_Arrangements.tex`:
  homotopy invariance `\chi_{(\mathbb{C}^{\ast})^n} = \chi_{(S^1)^n}`, Künneth formula
  `H^k((S^1)^n) = \mathbb{R}^{\binom{n}{k}}`, and alternating-sum vanishing
  `\chi_{(S^1)^n} = 0` in Section 2 (`\label{Section2}`, `\label{main}`, `arXiv:2606.24299v5`).
-/

public section
noncomputable section

open Set TopologicalSpace Metric Module
open scoped ContDiff Manifold

namespace Papers.arxiv_2606_24299

/-! ### 1. Compact Torus `(S¹)^n` and Smooth Deformation Retraction from `(ℂˣ)^n` -/

section CircleTorusHomotopy

/-- The `n`-dimensional real compact torus `(S¹)^n`, represented as `Fin n → Circle`. -/
abbrev CircleTorus (n : ℕ) : Type := Fin n → Circle

/-- The boundaryless real model with corners for `CircleTorus n`, given as the `Fin n`-indexed
product of `𝓡 1` with model vector space `Fin n → EuclideanSpace ℝ (Fin 1)`. -/
abbrev circleTorusModel (n : ℕ) :
    ModelWithCorners ℝ (Fin n → EuclideanSpace ℝ (Fin 1))
      (ModelPi fun _ : Fin n ↦ EuclideanSpace ℝ (Fin 1)) :=
  ModelWithCorners.pi fun _ : Fin n ↦ 𝓡 1

/-- Scoped smooth manifold instance on `CircleTorus n`. -/
scoped instance instIsManifoldCircleTorus (n : ℕ) :
    IsManifold (circleTorusModel n) ∞ (CircleTorus n) :=
  inferInstance

/-- Scoped Hausdorff instance on `CircleTorus n`. -/
scoped instance instT2SpaceCircleTorus (n : ℕ) : T2Space (CircleTorus n) := inferInstance

/-- Scoped compactness instance on `CircleTorus n`. -/
scoped instance instCompactSpaceCircleTorus (n : ℕ) : CompactSpace (CircleTorus n) :=
  inferInstance

/-- Scoped σ-compactness instance on `CircleTorus n`. -/
scoped instance instSigmaCompactSpaceCircleTorus (n : ℕ) : SigmaCompactSpace (CircleTorus n) :=
  inferInstance

/-- Scoped connectedness instance on `CircleTorus n`. -/
scoped instance instConnectedSpaceCircleTorus (n : ℕ) : ConnectedSpace (CircleTorus n) :=
  inferInstance

private def complexTorusToCircleTorus (n : ℕ) (z : ComplexTorus n) : CircleTorus n :=
  fun i ↦
    ⟨‖(z i : ℂ)‖⁻¹ • (z i : ℂ), mem_sphere_zero_iff_norm.2 (norm_smul_inv_norm (z i).ne_zero)⟩

private def circleTorusToComplexTorus (n : ℕ) (c : CircleTorus n) : ComplexTorus n :=
  fun i ↦ Units.mk0 (c i : ℂ) (Circle.coe_ne_zero (c i))

private def complexTorusHomotopy (n : ℕ) (p : ComplexTorus n × Icc (0 : ℝ) 1) :
    ComplexTorus n :=
  fun i ↦ Units.mk0
    (Real.exp (((p.2 : ℝ) - 1) * Real.log ‖(p.1 i : ℂ)‖) • (p.1 i : ℂ))
    (smul_ne_zero (Real.exp_ne_zero _) (p.1 i).ne_zero)

private theorem contMDiff_complexTorus_coord (n : ℕ) (i : Fin n) :
    ContMDiff (torusModel n) 𝓘(ℝ, ℂ) ∞ (fun z : ComplexTorus n ↦ (z i : ℂ)) :=
  Units.contMDiff_val.comp (contMDiff_apply (Ii := fun _ : Fin n ↦ 𝓘(ℝ, ℂ)) (i := i))

private theorem contMDiff_complexTorusToCircleTorus (n : ℕ) :
    ContMDiff (torusModel n) (circleTorusModel n) ∞ (complexTorusToCircleTorus n) := by
  have : Fact (finrank ℝ ℂ = 1 + 1) := finrank_real_complex_fact'
  refine contMDiff_pi_iff.2 fun i ↦ ?_
  refine ContMDiff.codRestrict_sphere (f := fun z : ComplexTorus n ↦ ‖(z i : ℂ)‖⁻¹ • (z i : ℂ))
    (fun z ↦ ?_) _
  have hz : (z i : ℂ) ≠ 0 := (z i).ne_zero
  have hnorm : ContDiffAt ℝ ∞ (fun w : ℂ ↦ ‖w‖⁻¹ • w) (z i : ℂ) :=
    ((contDiffAt_norm ℝ hz).inv (norm_ne_zero_iff.2 hz)).smul contDiffAt_id
  exact hnorm.contMDiffAt.comp z (contMDiff_complexTorus_coord n i).contMDiffAt

private theorem contMDiff_circleTorusToComplexTorus (n : ℕ) :
    ContMDiff (circleTorusModel n) (torusModel n) ∞ (circleTorusToComplexTorus n) := by
  have : Fact (finrank ℝ ℂ = 1 + 1) := finrank_real_complex_fact'
  refine contMDiff_pi_iff.2 fun i ↦ ?_
  apply ContMDiff.of_comp_isOpenEmbedding Units.isOpenEmbedding_val
  exact contMDiff_coe_sphere.comp contMDiff_apply

private theorem contMDiff_complexTorusHomotopy (n : ℕ) :
    ContMDiff ((torusModel n).prod (𝓡∂ 1)) (torusModel n) ∞ (complexTorusHomotopy n) := by
  refine contMDiff_pi_iff.2 fun i ↦ ?_
  apply ContMDiff.of_comp_isOpenEmbedding Units.isOpenEmbedding_val
  have hcoord : ContMDiff ((torusModel n).prod (𝓡∂ 1)) 𝓘(ℝ, ℂ) ∞
      (fun p : ComplexTorus n × Icc (0 : ℝ) 1 ↦ (p.1 i : ℂ)) :=
    (contMDiff_complexTorus_coord n i).comp contMDiff_fst
  have hlog : ContMDiff ((torusModel n).prod (𝓡∂ 1)) 𝓘(ℝ) ∞
      (fun p : ComplexTorus n × Icc (0 : ℝ) 1 ↦ Real.log ‖(p.1 i : ℂ)‖) := fun p ↦
    ((contDiffAt_norm ℝ (p.1 i).ne_zero).log
      (norm_ne_zero_iff.2 (p.1 i).ne_zero)).contMDiffAt.comp p hcoord.contMDiffAt
  have hs : ContMDiff ((torusModel n).prod (𝓡∂ 1)) 𝓘(ℝ) ∞
      (fun p : ComplexTorus n × Icc (0 : ℝ) 1 ↦ (p.2 : ℝ)) :=
    contMDiff_subtypeVal_Icc.comp contMDiff_snd
  exact (Real.contDiff_exp.contMDiff.comp ((hs.sub contMDiff_const).mul hlog)).smul hcoord

private theorem complexTorusHomotopy_zero (n : ℕ) (z : ComplexTorus n) :
    complexTorusHomotopy n (z, 0) =
      circleTorusToComplexTorus n (complexTorusToCircleTorus n z) := by
  ext i; simp [complexTorusHomotopy, circleTorusToComplexTorus, complexTorusToCircleTorus,
    Real.exp_neg, Real.exp_log (norm_pos_iff.2 (z i).ne_zero)]

private theorem complexTorusHomotopy_one (n : ℕ) (z : ComplexTorus n) :
    complexTorusHomotopy n (z, 1) = z := by ext i; simp [complexTorusHomotopy]

private theorem complexTorusToCircleTorus_comp_symm (n : ℕ) (c : CircleTorus n) :
    complexTorusToCircleTorus n (circleTorusToComplexTorus n c) = c := by
  ext i; simp [complexTorusToCircleTorus, circleTorusToComplexTorus]

/-- The radial deformation retraction induces a linear equivalence between the de Rham
cohomology of `CircleTorus n` and that of `ComplexTorus n` in every degree. -/
def deRhamCohomology_complexTorus_equiv_circleTorus (n k : ℕ) :
    TauCeti.deRhamCohomology (circleTorusModel n) (CircleTorus n) k ≃ₗ[ℝ]
      TauCeti.deRhamCohomology (torusModel n) (ComplexTorus n) k :=
  TauCeti.deRhamCohomology.equivOfHomotopy (contMDiff_complexTorusToCircleTorus n)
    (contMDiff_circleTorusToComplexTorus n) (contMDiff_complexTorusHomotopy n)
    (complexTorusHomotopy_zero n) (complexTorusHomotopy_one n) contMDiff_fst
    (fun c ↦ (complexTorusToCircleTorus_comp_symm n c).symm) (fun _ ↦ rfl) k

/-- The de Rham Betti numbers of `ComplexTorus n` agree with those of `CircleTorus n` in
every degree. -/
theorem deRhamBetti_complexTorus_eq_circleTorus (n k : ℕ) :
    TauCeti.deRhamBetti (torusModel n) (ComplexTorus n) k =
      TauCeti.deRhamBetti (circleTorusModel n) (CircleTorus n) k := by
  rw [TauCeti.deRhamBetti_def, TauCeti.deRhamBetti_def,
    (deRhamCohomology_complexTorus_equiv_circleTorus n k).symm.finrank_eq]

/-- The de Rham Euler characteristic of `ComplexTorus n` equals that of `CircleTorus n`. -/
theorem deRhamEulerChar_complexTorus_eq_circleTorus (n : ℕ) :
    TauCeti.deRhamEulerChar (torusModel n) (ComplexTorus n) =
      TauCeti.deRhamEulerChar (circleTorusModel n) (CircleTorus n) :=
  deRhamEulerChar_eq_of_homotopy (contMDiff_complexTorusToCircleTorus n)
    (contMDiff_circleTorusToComplexTorus n) (contMDiff_complexTorusHomotopy n)
    (complexTorusHomotopy_zero n) (complexTorusHomotopy_one n) contMDiff_fst
    (fun c ↦ (complexTorusToCircleTorus_comp_symm n c).symm) (fun _ ↦ rfl)

end CircleTorusHomotopy

/-! ### 2. Mayer–Vietoris Künneth Dimension Recursion for `Circle × M` and `ℂˣ × M` -/

section CircleProdKunneth

private abbrev punctEuclidean : Opens (EuclideanSpace ℝ (Fin 1)) :=
  ⟨{0}ᶜ, isOpen_compl_singleton⟩

private theorem sigmaCompactSpace_puncturedEuclidean : SigmaCompactSpace punctEuclidean := by
  have : LocallyCompactSpace punctEuclidean := IsOpen.locallyCompactSpace punctEuclidean.isOpen
  exact inferInstance

private theorem subsingleton_deRhamCohomology_of_isEmpty_local
    {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    (I : ModelWithCorners ℝ E H) (X : Type*) [TopologicalSpace X] [ChartedSpace H X]
    [IsManifold I 2 X] [IsEmpty X] (k : ℕ) : Subsingleton (TauCeti.deRhamCohomology I X k) :=
  ⟨fun x y ↦ by
    obtain ⟨α, rfl⟩ := TauCeti.deRhamCohomology.mk_surjective (I := I) k x
    obtain ⟨β, rfl⟩ := TauCeti.deRhamCohomology.mk_surjective (I := I) k y
    exact congrArg _ (Subtype.ext (Subtype.ext (funext fun p ↦ isEmptyElim p)))⟩

private def circleProdSliceCompl (v : Circle) (M : Type*) [TopologicalSpace M] :
    Opens (Circle × M) :=
  ⟨{p : Circle × M | p.1 ≠ v}, isOpen_compl_singleton.preimage continuous_fst⟩

private abbrev slicePos (M : Type*) [TopologicalSpace M] : Opens (Circle × M) :=
  circleProdSliceCompl 1 M

private abbrev sliceNeg (M : Type*) [TopologicalSpace M] : Opens (Circle × M) :=
  circleProdSliceCompl (-1) M

private theorem sup_circleProdSliceCompl_one_neg_one (M : Type*) [TopologicalSpace M] :
    slicePos M ⊔ sliceNeg M = ⊤ :=
  Opens.ext (Set.ext fun ⟨z, _⟩ ↦ iff_true_intro <|
    (ne_or_eq z 1).imp id fun (hz : z = 1) ↦ hz ▸ (Circle.neg_ne_self (1 : Circle)).symm)

private def punctHalfOpen (s : ℝ) (M : Type*) [TopologicalSpace M] :
    Opens (punctEuclidean × M) :=
  ⟨{q | 0 < s * (q.1 : EuclideanSpace ℝ (Fin 1)) 0},
    isOpen_lt continuous_const (continuous_const.mul
      ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).continuous.comp
        (continuous_subtype_val.comp continuous_fst)))⟩

private theorem sup_punctHalfOpen_one_neg_one (M : Type*) [TopologicalSpace M] :
    punctHalfOpen 1 M ⊔ punctHalfOpen (-1) M = ⊤ := by
  refine Opens.ext (Set.ext fun ⟨y, m⟩ ↦ ?_)
  have hy : (y : EuclideanSpace ℝ (Fin 1)) 0 ≠ 0 := fun h0 ↦ y.2 <| by
    ext i; rw [Subsingleton.elim i 0]; exact h0
  simpa [punctHalfOpen] using (lt_or_gt_of_ne hy).symm

private theorem inf_punctHalfOpen_one_neg_one (M : Type*) [TopologicalSpace M] :
    punctHalfOpen 1 M ⊓ punctHalfOpen (-1) M = ⊥ := by
  refine Opens.ext (Set.ext fun ⟨y, m⟩ ↦ ?_)
  simp only [Opens.coe_inf, Set.mem_inter_iff, SetLike.mem_coe, punctHalfOpen,
    Opens.mem_mk, Set.mem_ofPred_eq, Opens.coe_bot, Set.mem_empty_iff_false, iff_false, not_and,
    one_mul, neg_mul, Left.neg_pos_iff]
  exact lt_asymm

private lemma pos_convex_combo {a b s : ℝ} (ha : 0 < a) (hb : 0 < b) (hs₀ : 0 ≤ s)
    (hs₁ : s ≤ 1) : 0 < (1 - s) * a + s * b := by
  rcases eq_or_lt_of_le hs₀ with rfl | hs
  · linarith
  · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.2 hs₁) ha.le) (mul_pos hs hb)

private def punctBasisVec : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (1 : ℝ)

private lemma punctBasisVec_apply_zero : punctBasisVec 0 = 1 := by simp [punctBasisVec]

private def mvResPairLocal {E₀ H₀ M₀ : Type*} [NormedAddCommGroup E₀] [NormedSpace ℝ E₀]
    [TopologicalSpace H₀] (I₀ : ModelWithCorners ℝ E₀ H₀) [TopologicalSpace M₀]
    [ChartedSpace H₀ M₀] [IsManifold I₀ ∞ M₀] (U V : Opens M₀) (k : ℕ) :
    TauCeti.deRhamCohomology I₀ (U ⊔ V : Opens M₀) k →ₗ[ℝ]
      TauCeti.deRhamCohomology I₀ U k × TauCeti.deRhamCohomology I₀ V k :=
  (TauCeti.deRhamCohomology.map (Opens.inclusion (le_sup_left : U ≤ U ⊔ V))
      (contMDiff_inclusion _) k).prod
    (TauCeti.deRhamCohomology.map (Opens.inclusion (le_sup_right : V ≤ U ⊔ V))
      (contMDiff_inclusion _) k)

private def mvDiffLocal {E₀ H₀ M₀ : Type*} [NormedAddCommGroup E₀] [NormedSpace ℝ E₀]
    [TopologicalSpace H₀] (I₀ : ModelWithCorners ℝ E₀ H₀) [TopologicalSpace M₀]
    [ChartedSpace H₀ M₀] [IsManifold I₀ ∞ M₀] (U V : Opens M₀) (k : ℕ) :
    TauCeti.deRhamCohomology I₀ U k × TauCeti.deRhamCohomology I₀ V k →ₗ[ℝ]
      TauCeti.deRhamCohomology I₀ (U ⊓ V : Opens M₀) k :=
  (TauCeti.deRhamCohomology.map (Opens.inclusion (inf_le_left : U ⊓ V ≤ U))
      (contMDiff_inclusion _) k).coprod
    (-TauCeti.deRhamCohomology.map (Opens.inclusion (inf_le_right : U ⊓ V ≤ V))
      (contMDiff_inclusion _) k)

private theorem exact_mayerVietoris_local {E₀ H₀ M₀ : Type*} [NormedAddCommGroup E₀]
    [NormedSpace ℝ E₀] [FiniteDimensional ℝ E₀] [TopologicalSpace H₀]
    (I₀ : ModelWithCorners ℝ E₀ H₀) [TopologicalSpace M₀] [ChartedSpace H₀ M₀]
    [IsManifold I₀ ∞ M₀] [T2Space M₀] [SigmaCompactSpace M₀] (U V : Opens M₀) (k : ℕ) :
    Function.Exact (TauCeti.deRhamCohomology.mayerVietorisδ I₀ U V k)
        (mvResPairLocal I₀ U V (k + 1)) ∧
      Function.Exact (mvResPairLocal I₀ U V k) (mvDiffLocal I₀ U V k) ∧
      Function.Exact (mvDiffLocal I₀ U V k) (TauCeti.deRhamCohomology.mayerVietorisδ I₀ U V k) ∧
      Function.Injective (mvResPairLocal I₀ U V 0) :=
  TauCeti.exact_mayerVietoris_cohomology (I := I₀) U V k

section CircleProdHelpers

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) (M : Type*) [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

private abbrev punctProdI {E₀ H₀ : Type*} [NormedAddCommGroup E₀] [NormedSpace ℝ E₀]
    [TopologicalSpace H₀] (I₀ : ModelWithCorners ℝ E₀ H₀) :=
  𝓘(ℝ, EuclideanSpace ℝ (Fin 1)).prod I₀

private def prodOpensLeftFactor (U : Opens Circle) (V : Opens (Circle × M))
    (hV : ∀ p : Circle × M, p ∈ V ↔ p.1 ∈ U) :
    V ≃ₘ⟮(𝓡 1).prod I, (𝓡 1).prod I⟯ (U × M) where
  toFun p := (⟨p.1.1, (hV p.1).1 p.2⟩, p.1.2)
  invFun q := ⟨(q.1.1, q.2), (hV (q.1.1, q.2)).2 q.1.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  contMDiff_toFun := ((TauCeti.ContMDiff.subtypeVal_comp_iff _ _).mp
    (contMDiff_fst.comp contMDiff_subtype_val)).prodMk (contMDiff_snd.comp contMDiff_subtype_val)
  contMDiff_invFun := (TauCeti.ContMDiff.subtypeVal_comp_iff _ _).mp
    ((contMDiff_subtype_val.comp contMDiff_fst).prodMk contMDiff_snd)

private def circleProdSliceComplDiffeomorph (v : Circle) :
    circleProdSliceCompl v M ≃ₘ⟮(𝓡 1).prod I, (𝓡 1).prod I⟯
      (EuclideanSpace ℝ (Fin 1) × M) :=
  have : Fact (finrank ℝ ℂ = 1 + 1) := finrank_real_complex_fact'
  (prodOpensLeftFactor I M ⟨{v}ᶜ, isOpen_compl_singleton⟩ (circleProdSliceCompl v M)
      (fun _ ↦ Iff.rfl)).trans
    ((TauCeti.stereographicDiffeomorph v).prodCongr (Diffeomorph.refl I M ∞))

private def equivEuclideanProd (k : ℕ) :
    TauCeti.deRhamCohomology I M k ≃ₗ[ℝ]
      TauCeti.deRhamCohomology ((𝓡 1).prod I) (EuclideanSpace ℝ (Fin 1) × M) k :=
  TauCeti.deRhamCohomology.equivOfHomotopy
    (f := fun q : EuclideanSpace ℝ (Fin 1) × M ↦ q.2) contMDiff_snd
    (g := fun m : M ↦ ((0 : EuclideanSpace ℝ (Fin 1)), m)) (contMDiff_const.prodMk contMDiff_id)
    (F := fun p : (EuclideanSpace ℝ (Fin 1) × M) × Icc (0 : ℝ) 1 ↦ ((p.2 : ℝ) • p.1.1, p.1.2))
    (((contMDiff_subtypeVal_Icc.comp contMDiff_snd).smul
      (contMDiff_fst.comp contMDiff_fst)).prodMk (contMDiff_snd.comp contMDiff_fst))
    (fun _ ↦ Prod.ext (zero_smul ℝ _) rfl) (fun _ ↦ Prod.ext (one_smul ℝ _) rfl)
    contMDiff_fst (fun _ ↦ rfl) (fun _ ↦ rfl) k

private def equivSliceCompl (v : Circle) (k : ℕ) :
    TauCeti.deRhamCohomology I M k ≃ₗ[ℝ]
      TauCeti.deRhamCohomology ((𝓡 1).prod I) (circleProdSliceCompl v M) k :=
  (equivEuclideanProd I M k).trans
    (TauCeti.deRhamCohomology.equivOfDiffeomorph (circleProdSliceComplDiffeomorph I M v) k)

private theorem equivSliceCompl_apply (v : Circle) (k : ℕ) (c : TauCeti.deRhamCohomology I M k) :
    equivSliceCompl I M v k c =
      TauCeti.deRhamCohomology.map (fun p : circleProdSliceCompl v M ↦ p.1.2)
        (contMDiff_snd.comp contMDiff_subtype_val) k c := by
  simp only [equivSliceCompl, LinearEquiv.trans_apply, equivEuclideanProd,
    TauCeti.deRhamCohomology.equivOfDiffeomorph_apply,
    TauCeti.deRhamCohomology.equivOfHomotopy_apply]
  rw [← LinearMap.comp_apply, ← TauCeti.deRhamCohomology.map_comp]; rfl

private def circleProdInterDiffeomorph :
    (slicePos M ⊓ sliceNeg M : Opens (Circle × M)) ≃ₘ⟮(𝓡 1).prod I, punctProdI I⟯
      (punctEuclidean × M) :=
  have : Fact (finrank ℝ ℂ = 1 + 1) := finrank_real_complex_fact'
  (prodOpensLeftFactor I M ⟨{1}ᶜ ∩ {-1}ᶜ, isOpen_compl_singleton.inter isOpen_compl_singleton⟩
      _ (fun _ ↦ Iff.rfl)).trans
    ((TauCeti.stereographicPuncturedDiffeomorph (1 : Circle)).prodCongr (Diffeomorph.refl I M ∞))

private def equivPunctHalf (s : ℝ) (hs : s ≠ 0) (k : ℕ) :
    TauCeti.deRhamCohomology I M k ≃ₗ[ℝ]
      TauCeti.deRhamCohomology (punctProdI I) (punctHalfOpen s M) k :=
  have he0_pos : 0 < s * (s • punctBasisVec) 0 := by
    simp [punctBasisVec_apply_zero, mul_self_pos.2 hs]
  have he0_ne : s • punctBasisVec ≠ 0 := fun h ↦ by
    have := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) h
    simp [punctBasisVec_apply_zero, hs] at this
  TauCeti.deRhamCohomology.equivOfHomotopy
    (f := fun q : punctHalfOpen s M ↦ q.1.2) (contMDiff_snd.comp contMDiff_subtype_val)
    (g := fun m : M ↦ ⟨(⟨s • punctBasisVec, he0_ne⟩, m), he0_pos⟩)
    ((TauCeti.ContMDiff.subtypeVal_comp_iff _ _).mp (contMDiff_const.prodMk contMDiff_id))
    (F := fun p : punctHalfOpen s M × Icc (0 : ℝ) 1 ↦
      have hcoord : 0 < s * ((1 - (p.2 : ℝ)) • (s • punctBasisVec) +
          (p.2 : ℝ) • (p.1.1.1 : EuclideanSpace ℝ (Fin 1))) 0 := by
        simpa [punctBasisVec_apply_zero, mul_add, mul_left_comm] using
          pos_convex_combo (mul_self_pos.2 hs) p.1.2 p.2.2.1 p.2.2.2
      have hne : (1 - (p.2 : ℝ)) • (s • punctBasisVec) +
          (p.2 : ℝ) • (p.1.1.1 : EuclideanSpace ℝ (Fin 1)) ≠ 0 := fun h ↦ by
        have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) h
        simp only [PiLp.zero_apply] at h0; rw [h0, mul_zero] at hcoord; exact lt_irrefl 0 hcoord
      ⟨(⟨_, hne⟩, p.1.1.2), hcoord⟩)
    (by
      rw [← TauCeti.ContMDiff.subtypeVal_comp_iff]
      refine ContMDiff.prodMk ?_ (contMDiff_snd.comp (contMDiff_subtype_val.comp contMDiff_fst))
      rw [← TauCeti.ContMDiff.subtypeVal_comp_iff]
      have ht : ContMDiff ((punctProdI I).prod (𝓡∂ 1)) 𝓘(ℝ) ∞
          (fun p : punctHalfOpen s M × Icc (0 : ℝ) 1 ↦ (p.2 : ℝ)) :=
        contMDiff_subtypeVal_Icc.comp contMDiff_snd
      have hy : ContMDiff ((punctProdI I).prod (𝓡∂ 1)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 1)) ∞
          (fun p : punctHalfOpen s M × Icc (0 : ℝ) 1 ↦ (p.1.1.1 : EuclideanSpace ℝ (Fin 1))) :=
        contMDiff_subtype_val.comp (contMDiff_fst.comp (contMDiff_subtype_val.comp contMDiff_fst))
      exact ((contMDiff_const.sub ht).smul contMDiff_const).add (ht.smul hy))
    (fun _ ↦ Subtype.ext (Prod.ext (Subtype.ext (by simp)) rfl))
    (fun _ ↦ Subtype.ext (Prod.ext (Subtype.ext (by simp)) rfl))
    contMDiff_fst (fun _ ↦ rfl) (fun _ ↦ rfl) k

private theorem equivPunctHalf_apply (s : ℝ) (hs : s ≠ 0) (k : ℕ)
    (c : TauCeti.deRhamCohomology I M k) :
    equivPunctHalf I M s hs k c =
      TauCeti.deRhamCohomology.map (fun q : punctHalfOpen s M ↦ q.1.2)
        (contMDiff_snd.comp contMDiff_subtype_val) k c := by simp [equivPunctHalf]

variable [FiniteDimensional ℝ E] [T2Space M] [SigmaCompactSpace M]

private theorem bijective_mvResPair_punct (k : ℕ) :
    Function.Bijective
      (mvResPairLocal (punctProdI I) (punctHalfOpen 1 M) (punctHalfOpen (-1) M) k) := by
  let _ : SigmaCompactSpace (punctEuclidean × M) :=
    have := sigmaCompactSpace_puncturedEuclidean; inferInstance
  have hInfEmpty : IsEmpty ((punctHalfOpen 1 M ⊓ punctHalfOpen (-1) M :
      Opens (punctEuclidean × M))) := by rw [inf_punctHalfOpen_one_neg_one]; exact ⟨fun p ↦ p.2⟩
  have hSub (j : ℕ) : Subsingleton (TauCeti.deRhamCohomology (punctProdI I)
      ((punctHalfOpen 1 M ⊓ punctHalfOpen (-1) M : Opens (punctEuclidean × M))) j) :=
    subsingleton_deRhamCohomology_of_isEmpty_local _ _ j
  have hex :=
    exact_mayerVietoris_local (punctProdI I) (punctHalfOpen 1 M) (punctHalfOpen (-1) M) k
  refine ⟨?_, fun y ↦ (hex.2.1 y).1 ((hSub k).elim _ _)⟩
  cases k with
  | zero => exact hex.2.2.2
  | succ k =>
    have hex' :=
      exact_mayerVietoris_local (punctProdI I) (punctHalfOpen 1 M) (punctHalfOpen (-1) M) k
    rw [← LinearMap.ker_eq_bot, hex'.1.linearMap_ker_eq, Submodule.eq_bot_iff]
    let _ := hSub k
    rintro x ⟨y, hy⟩; rw [Subsingleton.elim y 0, map_zero] at hy; exact hy.symm

private def equivPunctEProd (k : ℕ) :
    (TauCeti.deRhamCohomology I M k × TauCeti.deRhamCohomology I M k) ≃ₗ[ℝ]
      TauCeti.deRhamCohomology (punctProdI I) (punctEuclidean × M) k :=
  ((equivPunctHalf I M 1 one_ne_zero k).prodCongr
      (equivPunctHalf I M (-1) (neg_ne_zero.2 one_ne_zero) k)).trans
    ((LinearEquiv.ofBijective _ (bijective_mvResPair_punct I M k)).symm.trans
      (TauCeti.deRhamCohomology.equivOfDiffeomorph
        (Diffeomorph.ofTop (I := punctProdI I) _ (sup_punctHalfOpen_one_neg_one M)) k).symm)

private def equivCircleProdInter (k : ℕ) :
    (TauCeti.deRhamCohomology I M k × TauCeti.deRhamCohomology I M k) ≃ₗ[ℝ]
      TauCeti.deRhamCohomology ((𝓡 1).prod I) (slicePos M ⊓ sliceNeg M : Opens (Circle × M)) k :=
  (equivPunctEProd I M k).trans
    (TauCeti.deRhamCohomology.equivOfDiffeomorph (circleProdInterDiffeomorph I M) k)

private theorem equivCircleProdInter_symm_map_snd (k : ℕ) (v : Circle)
    (h : slicePos M ⊓ sliceNeg M ≤ circleProdSliceCompl v M)
    (c : TauCeti.deRhamCohomology I M k) :
    (equivCircleProdInter I M k).symm
        (TauCeti.deRhamCohomology.map (I := (𝓡 1).prod I) (Opens.inclusion h)
          (contMDiff_inclusion h) k
          (TauCeti.deRhamCohomology.map (I := (𝓡 1).prod I)
            (fun p : circleProdSliceCompl v M ↦ p.1.2)
            (contMDiff_snd.comp contMDiff_subtype_val) k c)) = (c, c) := by
  simp only [equivCircleProdInter, equivPunctEProd, LinearEquiv.trans_symm,
    LinearEquiv.trans_apply, TauCeti.deRhamCohomology.equivOfDiffeomorph_symm_apply,
    LinearEquiv.symm_symm, TauCeti.deRhamCohomology.equivOfDiffeomorph_apply]
  have h123 : TauCeti.deRhamCohomology.map
        (Diffeomorph.ofTop (I := punctProdI I) _ (sup_punctHalfOpen_one_neg_one M))
        (Diffeomorph.ofTop _ _).contMDiff k
        (TauCeti.deRhamCohomology.map (circleProdInterDiffeomorph I M).symm
          (circleProdInterDiffeomorph I M).symm.contMDiff k
          (TauCeti.deRhamCohomology.map (I := (𝓡 1).prod I) (Opens.inclusion h)
            (contMDiff_inclusion h) k (TauCeti.deRhamCohomology.map (I := (𝓡 1).prod I)
              (fun p : circleProdSliceCompl v M ↦ p.1.2)
              (contMDiff_snd.comp contMDiff_subtype_val) k c))) =
      TauCeti.deRhamCohomology.map (I := punctProdI I)
        (fun q : (punctHalfOpen 1 M ⊔ punctHalfOpen (-1) M : Opens (punctEuclidean × M)) ↦
          q.1.2) (contMDiff_snd.comp contMDiff_subtype_val) k c := by
    rw [← LinearMap.comp_apply, ← TauCeti.deRhamCohomology.map_comp,
      ← LinearMap.comp_apply, ← TauCeti.deRhamCohomology.map_comp,
      ← LinearMap.comp_apply, ← TauCeti.deRhamCohomology.map_comp]
    simp_rw [Diffeomorph.coe_ofTop]; rfl
  have hhalf (s : ℝ) (hs : s ≠ 0)
      (hle : punctHalfOpen s M ≤ punctHalfOpen 1 M ⊔ punctHalfOpen (-1) M) :
      TauCeti.deRhamCohomology.map (I := punctProdI I) (Opens.inclusion hle)
          (contMDiff_inclusion _) k (TauCeti.deRhamCohomology.map (I := punctProdI I)
            (fun q : (punctHalfOpen 1 M ⊔ punctHalfOpen (-1) M : Opens (punctEuclidean × M)) ↦
              q.1.2) (contMDiff_snd.comp contMDiff_subtype_val) k c) =
        equivPunctHalf I M s hs k c := by
    rw [equivPunctHalf_apply, ← LinearMap.comp_apply, ← TauCeti.deRhamCohomology.map_comp]; rfl
  rw [h123, LinearEquiv.ofBijective_apply]
  change ((equivPunctHalf I M 1 one_ne_zero k).symm.prodCongr
      (equivPunctHalf I M (-1) (neg_ne_zero.2 one_ne_zero) k).symm)
    (mvResPairLocal _ _ _ k _) = (c, c)
  rw [mvResPairLocal, LinearMap.prod_apply, Function.prod_apply,
    hhalf 1 one_ne_zero le_sup_left, hhalf (-1) (neg_ne_zero.2 one_ne_zero) le_sup_right]; simp

private theorem equivCircleProdInter_symm_mvDiff (k : ℕ) (α β : TauCeti.deRhamCohomology I M k) :
    (equivCircleProdInter I M k).symm
        (mvDiffLocal ((𝓡 1).prod I) (slicePos M) (sliceNeg M) k
          (equivSliceCompl I M 1 k α, equivSliceCompl I M (-1) k β)) = (α - β, α - β) := by
  rw [mvDiffLocal, LinearMap.coprod_apply, LinearMap.neg_apply, map_add, map_neg,
    equivSliceCompl_apply, equivSliceCompl_apply,
    equivCircleProdInter_symm_map_snd I M k 1 inf_le_left α,
    equivCircleProdInter_symm_map_snd I M k (-1) inf_le_right β]
  ext <;> simp [sub_eq_add_neg]

private def circleProdLift (k : ℕ) :
    TauCeti.deRhamCohomology I M k →ₗ[ℝ]
      TauCeti.deRhamCohomology ((𝓡 1).prod I) (slicePos M ⊔ sliceNeg M : Opens (Circle × M))
        (k + 1) :=
  (TauCeti.deRhamCohomology.mayerVietorisδ ((𝓡 1).prod I) (slicePos M) (sliceNeg M) k).comp
    ((equivCircleProdInter I M k).toLinearMap.comp (LinearMap.inl ℝ _ _))

private def circleProdProj (k : ℕ) :
    TauCeti.deRhamCohomology ((𝓡 1).prod I) (slicePos M ⊔ sliceNeg M : Opens (Circle × M)) k →ₗ[ℝ]
      TauCeti.deRhamCohomology I M k :=
  (equivSliceCompl I M 1 k).symm.toLinearMap.comp
    ((LinearMap.fst ℝ _ _).comp (mvResPairLocal ((𝓡 1).prod I) (slicePos M) (sliceNeg M) k))

private theorem mvResPair_eq_zero_of_circleProdProj_eq_zero (k : ℕ)
    (z : TauCeti.deRhamCohomology ((𝓡 1).prod I)
      (slicePos M ⊔ sliceNeg M : Opens (Circle × M)) k)
    (hz : circleProdProj I M k z = 0) :
    mvResPairLocal ((𝓡 1).prod I) (slicePos M) (sliceNeg M) k z = 0 := by
  have hex := exact_mayerVietoris_local ((𝓡 1).prod I) (slicePos M) (sliceNeg M) k
  set r := mvResPairLocal ((𝓡 1).prod I) (slicePos M) (sliceNeg M) k z
  set α := (equivSliceCompl I M 1 k).symm r.1
  set β := (equivSliceCompl I M (-1) k).symm r.2
  have hdiff : mvDiffLocal ((𝓡 1).prod I) (slicePos M) (sliceNeg M) k
      (equivSliceCompl I M 1 k α, equivSliceCompl I M (-1) k β) = 0 := by
    simpa [r, α, β] using (hex.2.1 _).2 ⟨z, rfl⟩
  have hαβ : (α - β, α - β) = (0, 0) :=
    (equivCircleProdInter_symm_mvDiff I M k α β).symm.trans (by rw [hdiff, map_zero]; rfl)
  have hβ0 : β = 0 := by
    have := congrArg Prod.fst hαβ; dsimp at this
    rwa [show α = 0 from hz, zero_sub, neg_eq_zero] at this
  ext
  · simpa [α, show α = 0 from hz] using ((equivSliceCompl I M 1 k).apply_symm_apply r.1).symm
  · simpa [β, hβ0] using ((equivSliceCompl I M (-1) k).apply_symm_apply r.2).symm

private theorem surjective_circleProdProj (k : ℕ) :
    Function.Surjective (circleProdProj I M k) := by
  have hex := exact_mayerVietoris_local ((𝓡 1).prod I) (slicePos M) (sliceNeg M) k
  intro α
  have hker : mvDiffLocal ((𝓡 1).prod I) (slicePos M) (sliceNeg M) k
      (equivSliceCompl I M 1 k α, equivSliceCompl I M (-1) k α) = 0 :=
    (equivCircleProdInter I M k).symm.injective <| by
      rw [equivCircleProdInter_symm_mvDiff, map_zero, sub_self]; rfl
  obtain ⟨x, hx⟩ := (hex.2.1 _).1 hker
  exact ⟨x, by simp [circleProdProj, hx]⟩

private theorem bijective_circleProdProj_zero : Function.Bijective (circleProdProj I M 0) := by
  have hex := exact_mayerVietoris_local ((𝓡 1).prod I) (slicePos M) (sliceNeg M) 0
  refine ⟨(injective_iff_map_eq_zero _).mpr fun z hz ↦ ?_, surjective_circleProdProj I M 0⟩
  exact hex.2.2.2
    ((mvResPair_eq_zero_of_circleProdProj_eq_zero I M 0 z hz).trans (map_zero _).symm)

private theorem injective_circleProdLift (k : ℕ) : Function.Injective (circleProdLift I M k) := by
  have hex := exact_mayerVietoris_local ((𝓡 1).prod I) (slicePos M) (sliceNeg M) k
  refine (injective_iff_map_eq_zero _).mpr fun α hα ↦ ?_
  obtain ⟨⟨u, v⟩, huv⟩ := (hex.2.2.1 _).1 hα
  set α' := (equivSliceCompl I M 1 k).symm u
  set β' := (equivSliceCompl I M (-1) k).symm v
  have h1 : (equivCircleProdInter I M k).symm
      (mvDiffLocal ((𝓡 1).prod I) (slicePos M) (sliceNeg M) k
        (equivSliceCompl I M 1 k α', equivSliceCompl I M (-1) k β')) = (α, 0) := by
    have : (equivSliceCompl I M 1 k α', equivSliceCompl I M (-1) k β') = (u, v) := by
      simp [α', β']
    rw [this, huv]; exact (equivCircleProdInter I M k).symm_apply_apply (α, 0)
  rw [equivCircleProdInter_symm_mvDiff] at h1
  exact (congrArg Prod.fst h1).symm.trans (congrArg Prod.snd h1)

private theorem exact_circleProdLift_circleProdProj (k : ℕ) :
    Function.Exact (circleProdLift I M k) (circleProdProj I M (k + 1)) := by
  have hex := exact_mayerVietoris_local ((𝓡 1).prod I) (slicePos M) (sliceNeg M) k
  intro x
  refine ⟨fun hx ↦ ?_, ?_⟩
  · obtain ⟨w, hw⟩ := (hex.1 x).1 (mvResPair_eq_zero_of_circleProdProj_eq_zero I M (k + 1) x hx)
    set d := (equivCircleProdInter I M k).symm w
    have hsub : w - equivCircleProdInter I M k (d.1 - d.2, 0) =
        mvDiffLocal ((𝓡 1).prod I) (slicePos M) (sliceNeg M) k
          (equivSliceCompl I M 1 k d.2, 0) :=
      (equivCircleProdInter I M k).symm.injective <| by
        rw [map_sub, LinearEquiv.symm_apply_apply,
          show (equivSliceCompl I M 1 k d.2, (0 : _)) =
            (equivSliceCompl I M 1 k d.2, equivSliceCompl I M (-1) k 0) by simp,
          equivCircleProdInter_symm_mvDiff, sub_zero]
        ext <;> simp [d]
    have hδ0 : TauCeti.deRhamCohomology.mayerVietorisδ ((𝓡 1).prod I) (slicePos M) (sliceNeg M) k
        (w - equivCircleProdInter I M k (d.1 - d.2, 0)) = 0 := by
      rw [hsub]; exact (hex.2.2.1 _).2 ⟨_, rfl⟩
    refine ⟨d.1 - d.2, ?_⟩
    rw [circleProdLift, LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
      LinearMap.inl_apply, ← sub_eq_zero, ← hw, ← map_sub, ← neg_eq_zero, ← map_neg, neg_sub]
    exact hδ0
  · rintro ⟨α, rfl⟩
    have hx : mvResPairLocal ((𝓡 1).prod I) (slicePos M) (sliceNeg M) (k + 1)
        (circleProdLift I M k α) = 0 := (hex.1 _).2 ⟨_, rfl⟩
    simp [circleProdProj, hx]

private def circleProdTopEquiv (k : ℕ) :
    TauCeti.deRhamCohomology ((𝓡 1).prod I) (Circle × M) k ≃ₗ[ℝ]
      TauCeti.deRhamCohomology ((𝓡 1).prod I) (slicePos M ⊔ sliceNeg M : Opens (Circle × M)) k :=
  TauCeti.deRhamCohomology.equivOfDiffeomorph
    (Diffeomorph.ofTop (I := (𝓡 1).prod I) _ (sup_circleProdSliceCompl_one_neg_one M)) k

end CircleProdHelpers

section CircleProdTheorems

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]

/-- If `M` has finite-dimensional de Rham cohomology in every degree, then so does
`Circle × M`. -/
theorem finiteDimensional_deRhamCohomology_circle_prod
    (hM : ∀ k, FiniteDimensional ℝ (TauCeti.deRhamCohomology I M k)) (k : ℕ) :
    FiniteDimensional ℝ (TauCeti.deRhamCohomology ((𝓡 1).prod I) (Circle × M) k) := by
  cases k with
  | zero =>
    let _ := hM 0
    exact Module.Finite.equiv ((circleProdTopEquiv I M 0).trans
      (LinearEquiv.ofBijective _ (bijective_circleProdProj_zero I M))).symm
  | succ k =>
    let _ := hM k; let _ := hM (k + 1)
    have : FiniteDimensional ℝ (TauCeti.deRhamCohomology ((𝓡 1).prod I)
        (slicePos M ⊔ sliceNeg M : Opens (Circle × M)) (k + 1)) :=
      TauCeti.finiteDimensional_of_exact (exact_circleProdLift_circleProdProj I M k)
    exact Module.Finite.equiv (circleProdTopEquiv I M (k + 1)).symm

/-- The zeroth de Rham Betti number of `Circle × M` equals that of `M`. -/
theorem deRhamBetti_circle_prod_zero :
    TauCeti.deRhamBetti ((𝓡 1).prod I) (Circle × M) 0 = TauCeti.deRhamBetti I M 0 := by
  rw [TauCeti.deRhamBetti_def, TauCeti.deRhamBetti_def, ((circleProdTopEquiv I M 0).trans
    (LinearEquiv.ofBijective _ (bijective_circleProdProj_zero I M))).finrank_eq]

/-- Künneth dimension recursion for `Circle × M`: `b_{k+1}(Circle × M) = b_k(M) + b_{k+1}(M)`. -/
theorem deRhamBetti_circle_prod_succ
    (hM : ∀ k, FiniteDimensional ℝ (TauCeti.deRhamCohomology I M k)) (k : ℕ) :
    TauCeti.deRhamBetti ((𝓡 1).prod I) (Circle × M) (k + 1) =
      TauCeti.deRhamBetti I M k + TauCeti.deRhamBetti I M (k + 1) := by
  let _ := finiteDimensional_deRhamCohomology_circle_prod hM (k + 1)
  have : FiniteDimensional ℝ (TauCeti.deRhamCohomology ((𝓡 1).prod I)
      (slicePos M ⊔ sliceNeg M : Opens (Circle × M)) (k + 1)) :=
    Module.Finite.equiv (circleProdTopEquiv I M (k + 1))
  rw [TauCeti.deRhamBetti_def, TauCeti.deRhamBetti_def, TauCeti.deRhamBetti_def,
    (circleProdTopEquiv I M (k + 1)).finrank_eq]
  exact (exact_circleProdLift_circleProdProj I M k).finrank_eq_add
    (injective_circleProdLift I M k) (surjective_circleProdProj I M (k + 1))

private lemma sum_neg_one_pow_add_succ (b : ℕ → ℤ) (N : ℕ) :
    b 0 + ∑ j ∈ Finset.range (N + 1), (-1 : ℤ) ^ (j + 1) * (b j + b (j + 1)) =
      (-1 : ℤ) ^ (N + 1) * b (N + 1) := by
  induction N with
  | zero => simp
  | succ N ih => rw [Finset.sum_range_succ, ← add_assoc, ih]; ring

/-- The de Rham Euler characteristic of `Circle × M` vanishes. -/
theorem deRhamEulerChar_circle_prod_eq_zero
    (hM : ∀ k, FiniteDimensional ℝ (TauCeti.deRhamCohomology I M k)) :
    TauCeti.deRhamEulerChar ((𝓡 1).prod I) (Circle × M) = 0 := by
  rw [TauCeti.deRhamEulerChar_def,
    show finrank ℝ (EuclideanSpace ℝ (Fin 1) × E) = finrank ℝ E + 1 by
      rw [Module.finrank_prod, finrank_euclideanSpace_fin, add_comm], Finset.sum_range_succ']
  simp only [pow_zero, one_mul, deRhamBetti_circle_prod_zero (I := I) (M := M)]
  have hsum : ∑ j ∈ Finset.range (finrank ℝ E + 1), (-1 : ℤ) ^ (j + 1) *
        (TauCeti.deRhamBetti ((𝓡 1).prod I) (Circle × M) (j + 1) : ℤ) =
      ∑ j ∈ Finset.range (finrank ℝ E + 1), (-1 : ℤ) ^ (j + 1) *
        ((TauCeti.deRhamBetti I M j : ℤ) + TauCeti.deRhamBetti I M (j + 1)) :=
    Finset.sum_congr rfl fun j _ ↦ by rw [deRhamBetti_circle_prod_succ hM j, Nat.cast_add]
  rw [add_comm, hsum, sum_neg_one_pow_add_succ (fun j ↦ (TauCeti.deRhamBetti I M j : ℤ)),
    TauCeti.deRhamBetti_eq_zero_of_lt I M (k := finrank ℝ E + 1) (Nat.lt_succ_self _),
    Nat.cast_zero, mul_zero]

end CircleProdTheorems

section UnitsComplexProd

attribute [local instance] finrank_real_complex_fact' in
private def circleDiffeomorphSphere : Circle ≃ₘ⟮𝓡 1, 𝓡 1⟯ Metric.sphere (0 : ℂ) 1 where
  toFun z := ⟨z.1, z.2⟩
  invFun z := ⟨z.1, z.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  contMDiff_toFun := contMDiff_coe_sphere.codRestrict_sphere _
  contMDiff_invFun := contMDiff_coe_sphere.codRestrict_sphere _

private def unitsComplexDiffeomorphPunctured :
    ℂˣ ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ TauCeti.puncturedSpace ℂ where
  toFun u := ⟨(u : ℂ), TauCeti.mem_puncturedSpace.2 u.ne_zero⟩
  invFun z := Units.mk0 (z : ℂ) (TauCeti.mem_puncturedSpace.1 z.2)
  left_inv _ := Units.ext rfl
  right_inv _ := Subtype.ext rfl
  contMDiff_toFun := (TauCeti.ContMDiff.subtypeVal_comp_iff _ _).mp Units.contMDiff_val
  contMDiff_invFun :=
    ContMDiff.of_comp_isOpenEmbedding Units.isOpenEmbedding_val contMDiff_subtype_val

attribute [local instance] finrank_real_complex_fact' in
/-- Polar-coordinates smooth diffeomorphism `ℂˣ ≃ₘ Circle × ℝ`. -/
def unitsComplexDiffeomorphCircleProdReal :
    ℂˣ ≃ₘ⟮𝓘(ℝ, ℂ), (𝓡 1).prod 𝓘(ℝ)⟯ (Circle × ℝ) :=
  (unitsComplexDiffeomorphPunctured.trans
    (TauCeti.sphereProdRealDiffeomorph (V := ℂ) (n := 1)).symm).trans
    (circleDiffeomorphSphere.symm.prodCongr (Diffeomorph.refl 𝓘(ℝ) ℝ ∞))

private def unitsProdToCircleProd {M : Type*} (p : ℂˣ × M) : Circle × M :=
  ((unitsComplexDiffeomorphCircleProdReal p.1).1, p.2)

private def circleProdToUnitsProd {M : Type*} (q : Circle × M) : ℂˣ × M :=
  (unitsComplexDiffeomorphCircleProdReal.symm (q.1, 0), q.2)

private def unitsProdHomotopy {M : Type*} (p : (ℂˣ × M) × Icc (0 : ℝ) 1) : ℂˣ × M :=
  (unitsComplexDiffeomorphCircleProdReal.symm
    ((unitsComplexDiffeomorphCircleProdReal p.1.1).1,
      (p.2 : ℝ) * (unitsComplexDiffeomorphCircleProdReal p.1.1).2), p.1.2)

section UnitsProdMaps
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) [TopologicalSpace M] [ChartedSpace H M]

private theorem contMDiff_unitsProdToCircleProd :
    ContMDiff (𝓘(ℝ, ℂ).prod I) ((𝓡 1).prod I) ∞ (unitsProdToCircleProd (M := M)) :=
  (contMDiff_fst.comp (unitsComplexDiffeomorphCircleProdReal.contMDiff.comp contMDiff_fst)).prodMk
    contMDiff_snd

private theorem contMDiff_circleProdToUnitsProd :
    ContMDiff ((𝓡 1).prod I) (𝓘(ℝ, ℂ).prod I) ∞ (circleProdToUnitsProd (M := M)) :=
  (unitsComplexDiffeomorphCircleProdReal.symm.contMDiff.comp
    (contMDiff_fst.prodMk contMDiff_const)).prodMk contMDiff_snd

private theorem contMDiff_unitsProdHomotopy :
    ContMDiff ((𝓘(ℝ, ℂ).prod I).prod (𝓡∂ 1)) (𝓘(ℝ, ℂ).prod I) ∞
      (unitsProdHomotopy (M := M)) :=
  (unitsComplexDiffeomorphCircleProdReal.symm.contMDiff.comp
    ((contMDiff_fst.comp (unitsComplexDiffeomorphCircleProdReal.contMDiff.comp
        (contMDiff_fst.comp contMDiff_fst))).prodMk
      ((contMDiff_subtypeVal_Icc.comp contMDiff_snd).mul
        (contMDiff_snd.comp (unitsComplexDiffeomorphCircleProdReal.contMDiff.comp
          (contMDiff_fst.comp contMDiff_fst)))))).prodMk
    (contMDiff_snd.comp contMDiff_fst)
end UnitsProdMaps

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]

/-- If `M` has finite-dimensional de Rham cohomology in every degree, then so does `ℂˣ × M`. -/
theorem finiteDimensional_deRhamCohomology_unitsComplex_prod
    (hM : ∀ k, FiniteDimensional ℝ (TauCeti.deRhamCohomology I M k)) (k : ℕ) :
    FiniteDimensional ℝ (TauCeti.deRhamCohomology (𝓘(ℝ, ℂ).prod I) (ℂˣ × M) k) := by
  let _ := finiteDimensional_deRhamCohomology_circle_prod hM k
  exact Module.Finite.equiv
    (TauCeti.deRhamCohomology.equivOfHomotopy (contMDiff_unitsProdToCircleProd I)
      (contMDiff_circleProdToUnitsProd I) (contMDiff_unitsProdHomotopy I)
      (fun _ ↦ by simp [unitsProdHomotopy, circleProdToUnitsProd, unitsProdToCircleProd])
      (fun _ ↦ by simp [unitsProdHomotopy]) contMDiff_fst
      (fun _ ↦ by simp [unitsProdToCircleProd, circleProdToUnitsProd]) (fun _ ↦ rfl) k)

/-- The de Rham Euler characteristic of `ℂˣ × M` vanishes. -/
theorem deRhamEulerChar_unitsComplex_prod_eq_zero
    (hM : ∀ k, FiniteDimensional ℝ (TauCeti.deRhamCohomology I M k)) :
    TauCeti.deRhamEulerChar (𝓘(ℝ, ℂ).prod I) (ℂˣ × M) = 0 := by
  rw [deRhamEulerChar_eq_of_homotopy (contMDiff_unitsProdToCircleProd I)
    (contMDiff_circleProdToUnitsProd I) (contMDiff_unitsProdHomotopy I)
    (fun _ ↦ by simp [unitsProdHomotopy, circleProdToUnitsProd, unitsProdToCircleProd])
    (fun _ ↦ by simp [unitsProdHomotopy]) contMDiff_fst
    (fun _ ↦ by simp [unitsProdToCircleProd, circleProdToUnitsProd]) (fun _ ↦ rfl)]
  exact deRhamEulerChar_circle_prod_eq_zero hM

end UnitsComplexProd

end CircleProdKunneth

/-! ### 3. Cohomology, Betti Numbers, and Euler Characteristic of `(S¹)^n` and `(ℂˣ)^n` -/

section TorusCohomologyComputation

/-- Smooth diffeomorphism identifying the zero-dimensional torus `CircleTorus 0` with the
zero-dimensional Euclidean space `EuclideanSpace ℝ (Fin 0)`. -/
def circleTorusZeroDiffeomorph :
    CircleTorus 0 ≃ₘ⟮circleTorusModel 0, 𝓡 0⟯ EuclideanSpace ℝ (Fin 0) where
  toFun _ := 0
  invFun _ := Fin.elim0
  left_inv _ := Subsingleton.elim _ _
  right_inv _ := Subsingleton.elim _ _
  contMDiff_toFun := contMDiff_const
  contMDiff_invFun := contMDiff_pi_iff.2 fun i ↦ Fin.elim0 i

/-- Smooth product-splitting diffeomorphism `CircleTorus (n + 1) ≃ₘ Circle × CircleTorus n`. -/
def circleTorusSuccDiffeomorph (n : ℕ) :
    CircleTorus (n + 1) ≃ₘ⟮circleTorusModel (n + 1), (𝓡 1).prod (circleTorusModel n)⟯
      (Circle × CircleTorus n) where
  toFun x := (x 0, fun i : Fin n ↦ x i.succ)
  invFun p := Fin.cons p.1 p.2
  left_inv x := Fin.cons_self_tail x
  right_inv p := Prod.ext rfl (funext fun i ↦ by simp)
  contMDiff_toFun := contMDiff_apply.prodMk (contMDiff_pi_iff.2 fun _ ↦ contMDiff_apply)
  contMDiff_invFun := contMDiff_pi_iff.2
    (Fin.cases contMDiff_fst fun _ ↦ contMDiff_apply.comp contMDiff_snd)

/-- Evaluation of `circleTorusSuccDiffeomorph`. -/
@[simp]
theorem circleTorusSuccDiffeomorph_apply (n : ℕ) (x : CircleTorus (n + 1)) :
    circleTorusSuccDiffeomorph n x = (x 0, fun i : Fin n ↦ x i.succ) := by rfl

/-- Evaluation of `(circleTorusSuccDiffeomorph n).symm`. -/
@[simp]
theorem circleTorusSuccDiffeomorph_symm_apply (n : ℕ) (p : Circle × CircleTorus n) :
    (circleTorusSuccDiffeomorph n).symm p = Fin.cons p.1 p.2 := by rfl

/-- Every de Rham cohomology group of `CircleTorus n` is finite-dimensional over `ℝ`. -/
theorem finiteDimensional_deRhamCohomology_circleTorus (n k : ℕ) :
    FiniteDimensional ℝ (TauCeti.deRhamCohomology (circleTorusModel n) (CircleTorus n) k) := by
  induction n generalizing k with
  | zero =>
    have e := TauCeti.deRhamCohomology.equivOfDiffeomorph circleTorusZeroDiffeomorph k
    cases k with
    | zero =>
      let _ : FiniteDimensional ℝ (TauCeti.deRhamCohomology (𝓡 0) (EuclideanSpace ℝ (Fin 0)) 0) :=
        Module.finite_of_finrank_eq_succ (TauCeti.finrank_deRhamCohomology_zero (𝓡 0) _)
      exact Module.Finite.equiv e
    | succ j =>
      let _ := TauCeti.subsingleton_deRhamCohomology_normedSpace (EuclideanSpace ℝ (Fin 0)) j
      exact Module.Finite.equiv e
  | succ n ih =>
    let _ := finiteDimensional_deRhamCohomology_circle_prod (I := circleTorusModel n)
      (M := CircleTorus n) ih k
    exact Module.Finite.equiv (TauCeti.deRhamCohomology.equivOfDiffeomorph
      (circleTorusSuccDiffeomorph n) k)

/-- The `k`-th de Rham Betti number of `CircleTorus n` equals `n.choose k`. -/
theorem deRhamBetti_circleTorus (n k : ℕ) :
    TauCeti.deRhamBetti (circleTorusModel n) (CircleTorus n) k = n.choose k := by
  induction n generalizing k with
  | zero =>
    rw [TauCeti.deRhamBetti_def,
      ← (TauCeti.deRhamCohomology.equivOfDiffeomorph circleTorusZeroDiffeomorph k).finrank_eq]
    cases k with
    | zero => simpa using TauCeti.finrank_deRhamCohomology_zero (𝓡 0) (EuclideanSpace ℝ (Fin 0))
    | succ j =>
      let _ := TauCeti.subsingleton_deRhamCohomology_normedSpace (EuclideanSpace ℝ (Fin 0)) j
      simp [finrank_zero_of_subsingleton]
  | succ n ih =>
    rw [TauCeti.deRhamBetti_def,
      ← (TauCeti.deRhamCohomology.equivOfDiffeomorph (circleTorusSuccDiffeomorph n) k).finrank_eq,
      ← TauCeti.deRhamBetti_def]
    cases k with
    | zero => rw [deRhamBetti_circle_prod_zero, ih 0]; simp
    | succ j =>
      rw [deRhamBetti_circle_prod_succ (finiteDimensional_deRhamCohomology_circleTorus n),
        ih j, ih (j + 1), Nat.choose_succ_succ']

/-- The `k`-th de Rham cohomology of `CircleTorus n` is linearly isomorphic to
`Fin (n.choose k) → ℝ`. -/
theorem nonempty_linearEquiv_deRhamCohomology_circleTorus (n k : ℕ) :
    Nonempty (TauCeti.deRhamCohomology (circleTorusModel n) (CircleTorus n) k ≃ₗ[ℝ]
      (Fin (n.choose k) → ℝ)) := by
  let _ := finiteDimensional_deRhamCohomology_circleTorus n k
  exact ⟨LinearEquiv.ofFinrankEq _ _ (by
    rw [← TauCeti.deRhamBetti_def, deRhamBetti_circleTorus, Module.finrank_fin_fun])⟩

/-- For `1 ≤ n`, the de Rham Euler characteristic of `CircleTorus n` vanishes. -/
theorem deRhamEulerChar_circleTorus_eq_zero {n : ℕ} (hn : 1 ≤ n) :
    TauCeti.deRhamEulerChar (circleTorusModel n) (CircleTorus n) = 0 := by
  have hsum : ∑ k ∈ Finset.range (n + 1), (-1 : ℤ) ^ k * (n.choose k : ℤ) = 0 := by
    simpa [zero_pow (by omega : n ≠ 0)] using (add_pow (-1 : ℤ) 1 n).symm
  rw [TauCeti.deRhamEulerChar_def, show finrank ℝ (Fin n → EuclideanSpace ℝ (Fin 1)) = n by
    rw [Module.finrank_pi_fintype]; simp]
  simpa [deRhamBetti_circleTorus] using hsum

/-- Every de Rham cohomology group of `ComplexTorus n` is finite-dimensional over `ℝ`. -/
theorem finiteDimensional_deRhamCohomology_complexTorus (n k : ℕ) :
    FiniteDimensional ℝ (TauCeti.deRhamCohomology (torusModel n) (ComplexTorus n) k) := by
  let _ := finiteDimensional_deRhamCohomology_circleTorus n k
  exact Module.Finite.equiv (deRhamCohomology_complexTorus_equiv_circleTorus n k)

/-- The `k`-th de Rham Betti number of `ComplexTorus n` equals `n.choose k`. -/
theorem deRhamBetti_complexTorus (n k : ℕ) :
    TauCeti.deRhamBetti (torusModel n) (ComplexTorus n) k = n.choose k :=
  (deRhamBetti_complexTorus_eq_circleTorus n k).trans (deRhamBetti_circleTorus n k)

/-- For `1 ≤ n`, the de Rham Euler characteristic of `ComplexTorus n` vanishes. -/
theorem deRhamEulerChar_complexTorus_eq_zero {n : ℕ} (hn : 1 ≤ n) :
    TauCeti.deRhamEulerChar (torusModel n) (ComplexTorus n) = 0 :=
  (deRhamEulerChar_complexTorus_eq_circleTorus n).trans (deRhamEulerChar_circleTorus_eq_zero hn)

end TorusCohomologyComputation

end Papers.arxiv_2606_24299
