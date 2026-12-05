module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qi Xin, Yan Xie, Shihua Gong, "A
   Geometry-Robust Ne\v{c}as-Type Inequality for Stokes Preconditioning", arXiv:2611.11442 (v2),
   https://arxiv.org/abs/2611.11442v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2611_11442.Defs
public import TauCeti.Analysis.Sobolev.W1p.Extension
public import TauCeti.MeasureTheory.Function.Lp.ExtendByZero
public import TauCeti.MeasureTheory.Function.Lp.Restriction

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import TauCeti.MeasureTheory.Function.L2Space
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Negative-Norm Localization via Zero Extension

Formalizes Lemma `lem:dual_localization` (Section 3.2, `main.tex`)
from Xin--Xie--Gong (`arXiv:2611.11442v2`):

* `sobolevH10VecExtendByZeroL`: zero extension `H¹₀(U; ℝ^d) →L[ℝ] H¹₀(Ω; ℝ^d)` for
  `U ≤ Ω`.
* `sobolevDivH10L_extendByZeroL`: weak divergence commutes with zero extension.
* `norm_sobolevGradL_extendByZeroL`: zero extension preserves the `L²` norm of the weak gradient.
* `lpRestrict`: restriction `L²(Ω) →L[ℝ] L²(U)` for `U ≤ Ω`.
* `lem_dual_localization`: for a countable family `(U_i)_{i ∈ ι}` of open subsets of `Ω`
  with a.e. overlap multiplicity at most `M`,
  `∑' i, ‖∇q‖_{-1, U_i}² ≤ M ‖∇q‖_{-1, Ω}²`.
-/

public section

noncomputable section

namespace Papers.arxiv_2611_11442

open Filter MeasureTheory Set TauCeti TauCeti.PDE TopologicalSpace
open scoped ENNReal InnerProductSpace

attribute [local instance] W1p0.instNormedAddCommGroup W1p0.instInnerProductSpace

section ExtendByZero

variable {d : ℕ}

private def piLpMapL {X Y : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]
    [SeminormedAddCommGroup Y] [NormedSpace ℝ Y] (T : X →L[ℝ] Y) :
    PiLp 2 (fun _ : Fin d ↦ X) →L[ℝ] PiLp 2 (fun _ : Fin d ↦ Y) :=
  LinearMap.mkContinuous
    { toFun := fun u ↦ WithLp.toLp 2 (fun i ↦ T (u i))
      map_add' := fun u v ↦ PiLp.ext fun i ↦ map_add T (u i) (v i)
      map_smul' := fun c u ↦ PiLp.ext fun i ↦ map_smul T c (u i) }
    ‖T‖ fun u ↦ le_of_sq_le_sq (by
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      rw [PiLp.norm_sq_eq_of_L2, mul_pow, PiLp.norm_sq_eq_of_L2, Finset.mul_sum]
      exact Finset.sum_le_sum fun i _ ↦
        (pow_le_pow_left₀ (norm_nonneg _) (T.le_opNorm (u i)) 2).trans_eq (mul_pow _ _ 2))
      (mul_nonneg (norm_nonneg T) (norm_nonneg u))

private lemma lp_finset_sum_ae {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {ι : Type*} (s : Finset ι) (f : ι → Lp ℝ 2 μ) :
    ((∑ i ∈ s, f i : Lp ℝ 2 μ) : α → ℝ) =ᵐ[μ]
      fun x ↦ ∑ i ∈ s, (f i : α → ℝ) x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    filter_upwards [Lp.coeFn_zero ℝ 2 μ] with x hx
    rw [Finset.sum_empty, hx, Pi.zero_apply, Finset.sum_empty]
  | insert a s ha ih =>
    filter_upwards [Lp.coeFn_add (f a) (∑ i ∈ s, f i), ih] with x hx1 hx2
    rw [Finset.sum_insert ha, hx1, Pi.add_apply, hx2, Finset.sum_insert ha]

/-- Componentwise extension by zero `H¹₀(U; ℝ^d) →L[ℝ] H¹₀(Ω; ℝ^d)` for
`U ≤ Ω`. -/
def sobolevH10VecExtendByZeroL {U Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hsub : U ≤ Ω) :
    SobolevH10Vec U →L[ℝ] SobolevH10Vec Ω :=
  piLpMapL (W1p0.extendByZeroL hsub)

/-- Coordinate evaluation of `sobolevH10VecExtendByZeroL`. -/
@[simp]
theorem sobolevH10VecExtendByZeroL_apply {U Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hsub : U ≤ Ω) (u : SobolevH10Vec U) (i : Fin d) :
    sobolevH10VecExtendByZeroL hsub u i = W1p0.extendByZeroL hsub (u i) := by
  unfold sobolevH10VecExtendByZeroL piLpMapL
  rfl

/-- Unfolding identity for `sobolevH10VecExtendByZeroL`. -/
theorem sobolevH10VecExtendByZeroL_def {U Ω : Opens (EuclideanSpace ℝ (Fin d))} (hsub : U ≤ Ω)
    (u : SobolevH10Vec U) :
    sobolevH10VecExtendByZeroL hsub u =
      WithLp.toLp 2 (fun i : Fin d ↦ W1p0.extendByZeroL hsub (u i)) := by
  unfold sobolevH10VecExtendByZeroL piLpMapL
  rfl

/-- Extending by zero from `U` to `U` is the identity. -/
@[simp]
theorem sobolevH10VecExtendByZeroL_self {U : Opens (EuclideanSpace ℝ (Fin d))}
    (u : SobolevH10Vec U) :
    sobolevH10VecExtendByZeroL le_rfl u = u :=
  PiLp.ext fun i ↦ by simp

/-- Extending by zero twice equals extending by zero once. -/
@[simp]
theorem sobolevH10VecExtendByZeroL_extendByZeroL
    {U V Ω : Opens (EuclideanSpace ℝ (Fin d))} (hUV : U ≤ V) (hVΩ : V ≤ Ω)
    (u : SobolevH10Vec U) :
    sobolevH10VecExtendByZeroL hVΩ (sobolevH10VecExtendByZeroL hUV u) =
      sobolevH10VecExtendByZeroL (hUV.trans hVΩ) u :=
  PiLp.ext fun i ↦ by simp

/-- `sobolevH10VecExtendByZeroL` is an isometry. -/
theorem norm_sobolevH10VecExtendByZeroL {U Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hsub : U ≤ Ω) (u : SobolevH10Vec U) :
    ‖sobolevH10VecExtendByZeroL hsub u‖ = ‖u‖ := by
  have hsq : ‖sobolevH10VecExtendByZeroL hsub u‖ ^ 2 = ‖u‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [sobolevH10VecExtendByZeroL_apply, W1p0.norm_extendByZeroL]
  exact le_antisymm (le_of_sq_le_sq hsq.le (norm_nonneg u))
    (le_of_sq_le_sq hsq.ge (norm_nonneg _))

private lemma w1pPartialDerivL_extendByZeroL {U Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hsub : U ≤ Ω) (j : Fin d) (w : W1p0 volume U 2) :
    w1pPartialDerivL j (W1p0.extendByZeroL hsub w : W1p volume Ω 2) =
      extendByZeroLpₗᵢ ℝ volume U.isOpen.measurableSet.nullMeasurableSet
        (SetLike.coe_subset_coe.mpr hsub) (w1pPartialDerivL j (w : W1p volume U 2)) := by
  apply Lp.ext
  have hL := w1pPartialDerivL_apply_ae j (W1p0.extendByZeroL hsub w : W1p volume Ω 2)
  have hgrad := W1p0.gradient_extendByZeroL hsub w
  have hgrad_coe := coeFn_extendByZeroLpₗᵢ ℝ U.isOpen.measurableSet.nullMeasurableSet
    (SetLike.coe_subset_coe.mpr hsub) (W1p.gradient (w : W1p volume U 2))
  have hR_coe := coeFn_extendByZeroLpₗᵢ ℝ U.isOpen.measurableSet.nullMeasurableSet
    (SetLike.coe_subset_coe.mpr hsub) (w1pPartialDerivL j (w : W1p volume U 2))
  have hpt : ∀ᵐ x ∂(volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))).restrict
      (U : Set (EuclideanSpace ℝ (Fin d))),
      w1pPartialDerivL j (w : W1p volume U 2) x =
        ⟪W1p.gradient (w : W1p volume U 2) x, EuclideanSpace.single j (1 : ℝ)⟫_ℝ := by
    rw [Measure.restrict_restrict U.isOpen.measurableSet,
      Set.inter_eq_left.mpr (SetLike.coe_subset_coe.mpr hsub)]
    exact w1pPartialDerivL_apply_ae j (w : W1p volume U 2)
  have hR_in := (ae_restrict_iff' U.isOpen.measurableSet).mp hpt
  filter_upwards [hL, hgrad_coe, hR_coe, hR_in] with x hxL hxg hxR hxRin
  rw [hxL, hgrad, hxg, hxR]
  by_cases hxU : x ∈ (U : Set (EuclideanSpace ℝ (Fin d)))
  · rw [Set.indicator_of_mem hxU, Set.indicator_of_mem hxU, hxRin hxU]
  · rw [Set.indicator_of_notMem hxU, Set.indicator_of_notMem hxU, inner_zero_left]

/-- Weak divergence commutes with zero extension on `H¹₀`. -/
theorem sobolevDivH10L_extendByZeroL {U Ω : Opens (EuclideanSpace ℝ (Fin d))} (hsub : U ≤ Ω)
    (u : SobolevH10Vec U) :
    sobolevDivH10L (sobolevH10VecExtendByZeroL hsub u) =
      extendByZeroLpₗᵢ ℝ volume U.isOpen.measurableSet.nullMeasurableSet
        (SetLike.coe_subset_coe.mpr hsub) (sobolevDivH10L u) := by
  let E : Lp ℝ 2 (volume.restrict (U : Set (EuclideanSpace ℝ (Fin d)))) →ₗᵢ[ℝ]
      Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
    extendByZeroLpₗᵢ ℝ volume U.isOpen.measurableSet.nullMeasurableSet
      (SetLike.coe_subset_coe.mpr hsub)
  have h1 : sobolevDivH10L (sobolevH10VecExtendByZeroL hsub u) =
      ∑ i : Fin d, w1pPartialDerivL i (W1p0.extendByZeroL hsub (u i) : W1p volume Ω 2) := by
    simp only [sobolevDivH10L_apply, sobolevDivL_apply, sobolevH10VecInclL_apply,
      sobolevH10VecExtendByZeroL_apply]
  have h2 : sobolevDivH10L u = ∑ i : Fin d, w1pPartialDerivL i (u i : W1p volume U 2) := by
    simp only [sobolevDivH10L_apply, sobolevDivL_apply, sobolevH10VecInclL_apply]
  have hsum : E (∑ i : Fin d, w1pPartialDerivL i (u i : W1p volume U 2)) =
      ∑ i : Fin d, E (w1pPartialDerivL i (u i : W1p volume U 2)) :=
    map_sum E.toLinearMap _ _
  rw [h1, h2]
  exact (Finset.sum_congr rfl fun i _ ↦
    w1pPartialDerivL_extendByZeroL hsub i (u i)).trans hsum.symm

/-- Each coordinate of the weak gradient commutes with zero extension on `H¹₀`. -/
theorem sobolevGradL_extendByZeroL_apply {U Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hsub : U ≤ Ω) (u : SobolevH10Vec U) (j k : Fin d) :
    ((sobolevGradL (sobolevH10VecInclL (sobolevH10VecExtendByZeroL hsub u))).ofLp j).ofLp k =
      extendByZeroLpₗᵢ ℝ volume U.isOpen.measurableSet.nullMeasurableSet
        (SetLike.coe_subset_coe.mpr hsub)
        (((sobolevGradL (sobolevH10VecInclL u)).ofLp j).ofLp k) := by
  simp only [sobolevGradL_apply, sobolevH10VecInclL_apply, sobolevH10VecExtendByZeroL_apply]
  exact w1pPartialDerivL_extendByZeroL hsub k (u.ofLp j)

private lemma norm_sobolevGradL_sq_eq_sum {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (v : SobolevH1Vec Ω) :
    ‖sobolevGradL v‖ ^ 2 =
      ∑ j : Fin d, ∑ k : Fin d, ‖((sobolevGradL v).ofLp j).ofLp k‖ ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [PiLp.norm_sq_eq_of_L2]

private lemma norm_extendByZeroLp_sq {U Ω : Opens (EuclideanSpace ℝ (Fin d))} (hsub : U ≤ Ω)
    (g : Lp ℝ 2 (volume.restrict (U : Set (EuclideanSpace ℝ (Fin d))))) :
    ‖extendByZeroLpₗᵢ ℝ volume U.isOpen.measurableSet.nullMeasurableSet
        (SetLike.coe_subset_coe.mpr hsub) g‖ ^ 2 = ‖g‖ ^ 2 :=
  congrArg (· ^ 2) ((extendByZeroLpₗᵢ ℝ volume U.isOpen.measurableSet.nullMeasurableSet
    (SetLike.coe_subset_coe.mpr hsub)).norm_map g)

/-- Zero extension preserves the `L²` norm of the weak Jacobian gradient. -/
theorem norm_sobolevGradL_extendByZeroL {U Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hsub : U ≤ Ω) (u : SobolevH10Vec U) :
    ‖sobolevGradL (sobolevH10VecInclL (sobolevH10VecExtendByZeroL hsub u))‖ =
      ‖sobolevGradL (sobolevH10VecInclL u)‖ := by
  have h1 := norm_sobolevGradL_sq_eq_sum (sobolevH10VecInclL (sobolevH10VecExtendByZeroL hsub u))
  have h2 := norm_sobolevGradL_sq_eq_sum (sobolevH10VecInclL u)
  have hmid :
      (∑ j : Fin d, ∑ k : Fin d,
        ‖((sobolevGradL (sobolevH10VecInclL (sobolevH10VecExtendByZeroL hsub u))).ofLp j).ofLp
          k‖ ^ 2) =
      ∑ j : Fin d, ∑ k : Fin d,
        ‖((sobolevGradL (sobolevH10VecInclL u)).ofLp j).ofLp k‖ ^ 2 := by
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
    exact (congrArg (fun x : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) ↦
      ‖x‖ ^ 2) (sobolevGradL_extendByZeroL_apply hsub u j k)).trans
        (norm_extendByZeroLp_sq hsub (((sobolevGradL (sobolevH10VecInclL u)).ofLp j).ofLp k))
  have hsq :
      ‖sobolevGradL (sobolevH10VecInclL (sobolevH10VecExtendByZeroL hsub u))‖ ^ 2 =
        ‖sobolevGradL (sobolevH10VecInclL u)‖ ^ 2 :=
    h1.trans (hmid.trans h2.symm)
  exact le_antisymm (le_of_sq_le_sq hsq.le (norm_nonneg _))
    (le_of_sq_le_sq hsq.ge (norm_nonneg _))

private lemma lp_finset_sum_smul_extendByZero_ae {ι : Type*}
    {U : ι → Opens (EuclideanSpace ℝ (Fin d))} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hsub : ∀ i, U i ≤ Ω) (s : Finset ι) (a : ι → ℝ)
    (g : ∀ i, Lp ℝ 2 (volume.restrict (U i : Set (EuclideanSpace ℝ (Fin d))))) :
    ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))),
      ((∑ i ∈ s, a i • extendByZeroLpₗᵢ ℝ volume (U i).isOpen.measurableSet.nullMeasurableSet
        (SetLike.coe_subset_coe.mpr (hsub i)) (g i) :
          Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) :
        EuclideanSpace ℝ (Fin d) → ℝ) x =
      ∑ i ∈ s, a i * (U i : Set (EuclideanSpace ℝ (Fin d))).indicator
        (fun y ↦ (g i : EuclideanSpace ℝ (Fin d) → ℝ) y) x := by
  classical
  let extGrad (i : ι) : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
    extendByZeroLpₗᵢ ℝ volume (U i).isOpen.measurableSet.nullMeasurableSet
      (SetLike.coe_subset_coe.mpr (hsub i)) (g i)
  have hsum_ae := lp_finset_sum_ae s (fun i ↦ a i • extGrad i)
  have hterm_ae : ∀ i ∈ s, ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))),
      ((a i • extGrad i :
        Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) :
          EuclideanSpace ℝ (Fin d) → ℝ) x =
      a i * (U i : Set (EuclideanSpace ℝ (Fin d))).indicator
        (fun y ↦ (g i : EuclideanSpace ℝ (Fin d) → ℝ) y) x := by
    intro i _
    have hsm := Lp.coeFn_smul (a i) (extGrad i)
    have hext := coeFn_extendByZeroLpₗᵢ ℝ (U i).isOpen.measurableSet.nullMeasurableSet
      (SetLike.coe_subset_coe.mpr (hsub i)) (g i)
    filter_upwards [hsm, hext] with x hx1 hx2
    rw [hx1, Pi.smul_apply, smul_eq_mul, hx2]
  have hall_ae : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))),
      ∀ i ∈ s, ((a i • extGrad i :
        Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) :
          EuclideanSpace ℝ (Fin d) → ℝ) x =
      a i * (U i : Set (EuclideanSpace ℝ (Fin d))).indicator
        (fun y ↦ (g i : EuclideanSpace ℝ (Fin d) → ℝ) y) x :=
    (ae_ball_iff (Finset.countable_toSet s)).mpr hterm_ae
  filter_upwards [hsum_ae, hall_ae] with x h1 h2
  rw [h1]
  exact Finset.sum_congr rfl fun i hi ↦ h2 i hi

private lemma w1p0_coe_sum_smul {ι : Type*} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (s : Finset ι) (a : ι → ℝ) (g : ι → W1p0 volume Ω 2) :
    ((∑ i ∈ s, a i • g i : W1p0 volume Ω 2) : W1p volume Ω 2) =
      ∑ i ∈ s, a i • (g i : W1p volume Ω 2) := by
  classical
  let ιL : W1p0 volume Ω 2 →L[ℝ] W1p volume Ω 2 := (w1p0Submodule volume Ω 2).subtypeL
  change ιL (∑ i ∈ s, a i • g i) = ∑ i ∈ s, a i • ιL (g i)
  rw [map_sum]
  exact Finset.sum_congr rfl fun i _ ↦ map_smul ιL (a i) (g i)

private lemma w1pPartialDerivL_sum_smul {ι : Type*} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (s : Finset ι) (a : ι → ℝ) (g : ι → W1p0 volume Ω 2) (k : Fin d) :
    w1pPartialDerivL k ((∑ i ∈ s, a i • g i : W1p0 volume Ω 2) : W1p volume Ω 2) =
      ∑ i ∈ s, a i • w1pPartialDerivL k (g i : W1p volume Ω 2) := by
  rw [w1p0_coe_sum_smul, map_sum]
  exact Finset.sum_congr rfl fun i _ ↦
    map_smul (w1pPartialDerivL k) (a i) (g i : W1p volume Ω 2)

private lemma sobolevGradL_incl_sum_smul {ι : Type*} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (s : Finset ι) (a : ι → ℝ) (f : ι → SobolevH10Vec Ω) (j k : Fin d) :
    ((sobolevGradL (sobolevH10VecInclL (∑ i ∈ s, a i • f i))).ofLp j).ofLp k =
      ∑ i ∈ s, a i • ((sobolevGradL (sobolevH10VecInclL (f i))).ofLp j).ofLp k := by
  simp only [sobolevGradL_apply, sobolevH10VecInclL_apply, WithLp.ofLp_sum,
    Finset.sum_apply, WithLp.ofLp_smul]
  exact w1pPartialDerivL_sum_smul s a (fun i ↦ (f i).ofLp j) k

private lemma sobolevGradL_sum_smul_extendByZeroL_ae {ι : Type*}
    {U : ι → Opens (EuclideanSpace ℝ (Fin d))} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hsub : ∀ i, U i ≤ Ω) (s : Finset ι) (a : ι → ℝ) (v : ∀ i, SobolevH10Vec (U i))
    (j k : Fin d) :
    ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))),
      ((((sobolevGradL (sobolevH10VecInclL
        (∑ i ∈ s, a i • sobolevH10VecExtendByZeroL (hsub i) (v i)))).ofLp j).ofLp k :
          EuclideanSpace ℝ (Fin d) → ℝ) x) =
      ∑ i ∈ s, a i * (U i : Set (EuclideanSpace ℝ (Fin d))).indicator
        (fun y ↦ (((sobolevGradL (sobolevH10VecInclL (v i))).ofLp j).ofLp k :
          EuclideanSpace ℝ (Fin d) → ℝ) y) x := by
  classical
  have hlin :
      (((sobolevGradL (sobolevH10VecInclL
        (∑ i ∈ s, a i • sobolevH10VecExtendByZeroL (hsub i) (v i)))).ofLp j).ofLp k) =
      ∑ i ∈ s, a i • extendByZeroLpₗᵢ ℝ volume (U i).isOpen.measurableSet.nullMeasurableSet
        (SetLike.coe_subset_coe.mpr (hsub i))
        (((sobolevGradL (sobolevH10VecInclL (v i))).ofLp j).ofLp k) :=
    (sobolevGradL_incl_sum_smul s a (fun i ↦ sobolevH10VecExtendByZeroL (hsub i) (v i)) j k).trans
      (Finset.sum_congr rfl fun i _ ↦
        congrArg (a i • ·) (sobolevGradL_extendByZeroL_apply (hsub i) (v i) j k))
  rw [hlin]
  exact lp_finset_sum_smul_extendByZero_ae hsub s a
    (fun i ↦ ((sobolevGradL (sobolevH10VecInclL (v i))).ofLp j).ofLp k)

end ExtendByZero

section LpRestriction

variable {d : ℕ}

/-- Restriction of an `L²(Ω)` function to `L²(U)` for `U ≤ Ω`. -/
def lpRestrict {U Ω : Opens (EuclideanSpace ℝ (Fin d))} (hsub : U ≤ Ω) :
    Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) →L[ℝ]
      Lp ℝ 2 (volume.restrict (U : Set (EuclideanSpace ℝ (Fin d)))) :=
  Lp.LpToLpOfMeasureLeSMul (c := 1) (by simp) (by
    simpa only [one_smul] using
      Measure.restrict_mono_set volume (SetLike.coe_subset_coe.mpr hsub))

/-- Unfolding identity for `lpRestrict`. -/
theorem lpRestrict_def {U Ω : Opens (EuclideanSpace ℝ (Fin d))} (hsub : U ≤ Ω) :
    lpRestrict hsub = Lp.LpToLpOfMeasureLeSMul (c := 1) (by simp) (by
      simpa only [one_smul] using
        Measure.restrict_mono_set volume (SetLike.coe_subset_coe.mpr hsub)) := by
  unfold lpRestrict
  rfl

/-- Restricting an `L²(Ω)` function preserves its values a.e. on `U`. -/
theorem lpRestrict_ae {U Ω : Opens (EuclideanSpace ℝ (Fin d))} (hsub : U ≤ Ω)
    (q : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) :
    (lpRestrict hsub q : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[
      volume.restrict (U : Set (EuclideanSpace ℝ (Fin d)))]
      (q : EuclideanSpace ℝ (Fin d) → ℝ) :=
  Lp.coeFn_LpToLpOfMeasureLeSMul (by simp) (by
    simpa only [one_smul] using
      Measure.restrict_mono_set volume (SetLike.coe_subset_coe.mpr hsub)) q

/-- Restricting to a subset does not increase the `L²` norm. -/
theorem norm_lpRestrict_le {U Ω : Opens (EuclideanSpace ℝ (Fin d))} (hsub : U ≤ Ω)
    (q : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) :
    ‖lpRestrict hsub q‖ ≤ ‖q‖ := by
  have hop : ‖(lpRestrict hsub :
      Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) →L[ℝ]
        Lp ℝ 2 (volume.restrict (U : Set (EuclideanSpace ℝ (Fin d)))))‖ ≤ 1 := by
    simpa only [lpRestrict, ENNReal.toReal_one, Real.one_rpow] using
      Lp.norm_LpToLpOfMeasureLeSMul_le (E := ℝ) (p := 2)
        (μ := volume.restrict (U : Set (EuclideanSpace ℝ (Fin d))))
        (ν := volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) (c := 1) (by simp)
        (by simpa only [one_smul] using
          Measure.restrict_mono_set volume (SetLike.coe_subset_coe.mpr hsub))
  simpa only [one_mul] using (lpRestrict hsub).le_of_opNorm_le hop q

/-- Restricting from `Ω` to `Ω` is the identity. -/
@[simp]
theorem lpRestrict_self {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (q : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) :
    lpRestrict le_rfl q = q :=
  Lp.ext (lpRestrict_ae le_rfl q)

/-- Transitivity of `L²` restriction across `V ≤ U ≤ Ω`. -/
@[simp]
theorem lpRestrict_lpRestrict {V U Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hVU : V ≤ U) (hUΩ : U ≤ Ω)
    (q : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) :
    lpRestrict hVU (lpRestrict hUΩ q) = lpRestrict (hVU.trans hUΩ) q := by
  apply Lp.ext
  have h1 := lpRestrict_ae hVU (lpRestrict hUΩ q)
  have h2 := lpRestrict_ae hUΩ q
  have h2V : (lpRestrict hUΩ q : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[
      volume.restrict (V : Set (EuclideanSpace ℝ (Fin d)))]
      (q : EuclideanSpace ℝ (Fin d) → ℝ) :=
    h2.filter_mono (ae_mono (Measure.restrict_mono_set volume
      (SetLike.coe_subset_coe.mpr hVU)))
  exact h1.trans (h2V.trans (lpRestrict_ae (hVU.trans hUΩ) q).symm)

/-- Duality between `L²` restriction to `U` and zero extension from `U` to `Ω`. -/
theorem inner_lpRestrict_eq {U Ω : Opens (EuclideanSpace ℝ (Fin d))} (hsub : U ≤ Ω)
    (q : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (f : Lp ℝ 2 (volume.restrict (U : Set (EuclideanSpace ℝ (Fin d))))) :
    ⟪lpRestrict hsub q, f⟫_ℝ =
      ⟪q, extendByZeroLpₗᵢ ℝ volume U.isOpen.measurableSet.nullMeasurableSet
        (SetLike.coe_subset_coe.mpr hsub) f⟫_ℝ := by
  rw [L2.inner_def, L2.inner_def]
  have hL : ∫ x in (U : Set (EuclideanSpace ℝ (Fin d))),
      ⟪(lpRestrict hsub q : EuclideanSpace ℝ (Fin d) → ℝ) x,
        (f : EuclideanSpace ℝ (Fin d) → ℝ) x⟫_ℝ =
      ∫ x in (U : Set (EuclideanSpace ℝ (Fin d))),
        (q : EuclideanSpace ℝ (Fin d) → ℝ) x *
          (f : EuclideanSpace ℝ (Fin d) → ℝ) x := by
    refine integral_congr_ae ?_
    filter_upwards [lpRestrict_ae hsub q] with x hx
    rw [hx, RCLike.inner_apply, conj_trivial, mul_comm]
  have hR : ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
      ⟪(q : EuclideanSpace ℝ (Fin d) → ℝ) x,
        (extendByZeroLpₗᵢ ℝ volume U.isOpen.measurableSet.nullMeasurableSet
          (SetLike.coe_subset_coe.mpr hsub) f : EuclideanSpace ℝ (Fin d) → ℝ) x⟫_ℝ =
      ∫ x in (U : Set (EuclideanSpace ℝ (Fin d))),
        (q : EuclideanSpace ℝ (Fin d) → ℝ) x *
          (f : EuclideanSpace ℝ (Fin d) → ℝ) x := by
    have hext := coeFn_extendByZeroLpₗᵢ ℝ U.isOpen.measurableSet.nullMeasurableSet
      (SetLike.coe_subset_coe.mpr hsub) f
    have h1 : ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
        ⟪(q : EuclideanSpace ℝ (Fin d) → ℝ) x,
          (extendByZeroLpₗᵢ ℝ volume U.isOpen.measurableSet.nullMeasurableSet
            (SetLike.coe_subset_coe.mpr hsub) f : EuclideanSpace ℝ (Fin d) → ℝ) x⟫_ℝ =
        ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
          (U : Set (EuclideanSpace ℝ (Fin d))).indicator
            (fun y ↦ (q : EuclideanSpace ℝ (Fin d) → ℝ) y *
              (f : EuclideanSpace ℝ (Fin d) → ℝ) y) x := by
      refine integral_congr_ae ?_
      filter_upwards [hext] with x hx
      rw [hx, RCLike.inner_apply, conj_trivial, mul_comm]
      by_cases hxU : x ∈ (U : Set (EuclideanSpace ℝ (Fin d)))
      · simp [hxU]
      · simp [hxU]
    rw [h1, setIntegral_indicator U.isOpen.measurableSet,
      Set.inter_eq_right.mpr (SetLike.coe_subset_coe.mpr hsub)]
  exact hL.trans hR.symm

end LpRestriction

section DualLocalization

variable {d : ℕ}

private def gradH10 {Ω : Opens (EuclideanSpace ℝ (Fin d))} (v : SobolevH10Vec Ω) :
    PiLp 2 (fun _ : Fin d ↦ PiLp 2 (fun _ : Fin d ↦
      Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))) :=
  sobolevGradL.toFun (sobolevH10VecInclL.toFun v)

private def divH10 {Ω : Opens (EuclideanSpace ℝ (Fin d))} (v : SobolevH10Vec Ω) :
    Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
  sobolevDivH10L.toFun v

private lemma gradH10_smul {Ω : Opens (EuclideanSpace ℝ (Fin d))} (c : ℝ)
    (v : SobolevH10Vec Ω) :
    gradH10 (c • v) = c • gradH10 v := by
  change sobolevGradL (sobolevH10VecInclL (c • v)) = c • sobolevGradL (sobolevH10VecInclL v)
  rw [map_smul, map_smul]

private lemma divH10_smul {Ω : Opens (EuclideanSpace ℝ (Fin d))} (c : ℝ)
    (v : SobolevH10Vec Ω) :
    divH10 (c • v) = c • divH10 v := by
  change sobolevDivH10L (c • v) = c • sobolevDivH10L v
  rw [map_smul]

private lemma divH10_extendByZeroL {U Ω : Opens (EuclideanSpace ℝ (Fin d))} (hsub : U ≤ Ω)
    (v : SobolevH10Vec U) :
    divH10 (sobolevH10VecExtendByZeroL hsub v) =
      extendByZeroLpₗᵢ ℝ volume U.isOpen.measurableSet.nullMeasurableSet
        (SetLike.coe_subset_coe.mpr hsub) (divH10 v) :=
  sobolevDivH10L_extendByZeroL hsub v

private lemma norm_divH10_le_gradH10 {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (v : SobolevH10Vec Ω) :
    ‖divH10 v‖ ≤ ‖gradH10 v‖ :=
  norm_sobolevDivH10L_le_sobolevGradL v

private lemma exists_unit_grad_of_lt_gradNegNorm
    {U : Opens (EuclideanSpace ℝ (Fin d))}
    (q : Lp ℝ 2 (volume.restrict (U : Set (EuclideanSpace ℝ (Fin d)))))
    {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1) (hq : 0 < gradNegNorm U q) :
    ∃ v : SobolevH10Vec U,
      ‖gradH10 v‖ = 1 ∧ (1 - η) * gradNegNorm U q ≤ ⟪q, divH10 v⟫_ℝ := by
  have hnot : ¬ ∀ w : SobolevH10Vec U,
      |⟪q, divH10 w⟫_ℝ| ≤ ((1 - η) * gradNegNorm U q) * ‖gradH10 w‖ := by
    intro hle
    have hbound := gradNegNorm_le_of_bound U q (mul_nonneg (sub_nonneg.mpr hη1.le) hq.le) hle
    have hpos : 0 < η * gradNegNorm U q := mul_pos hη0 hq
    linarith [hbound, hpos]
  push Not at hnot
  obtain ⟨w, hw⟩ := hnot
  let gw := gradH10 w
  let dw := divH10 w
  have hgw_ne : gw ≠ 0 := by
    intro h0
    have hdiv : dw = 0 := by
      rw [← norm_le_zero_iff]
      exact (norm_divH10_le_gradH10 w).trans (by change ‖gw‖ ≤ 0; rw [h0, norm_zero])
    have hw' : ((1 - η) * gradNegNorm U q) * ‖gw‖ < |⟪q, dw⟫_ℝ| := hw
    rw [h0, hdiv, norm_zero, mul_zero, inner_zero_right, abs_zero] at hw'
    exact lt_irrefl _ hw'
  have hgw_pos : 0 < ‖gw‖ := norm_pos_iff.mpr hgw_ne
  let sgn : ℝ := if 0 ≤ ⟪q, dw⟫_ℝ then 1 else -1
  let c : ℝ := sgn * ‖gw‖⁻¹
  refine ⟨c • w, ?_, ?_⟩
  · rw [gradH10_smul, norm_smul, Real.norm_eq_abs, abs_mul, abs_inv, abs_of_pos hgw_pos]
    have hsgn : |sgn| = 1 := by dsimp [sgn]; split_ifs <;> norm_num
    rw [hsgn, one_mul, inv_mul_cancel₀ hgw_pos.ne']
  · rw [divH10_smul, real_inner_smul_right]
    have hsgn_mul : sgn * ⟪q, dw⟫_ℝ = |⟪q, dw⟫_ℝ| := by
      dsimp [sgn]
      split_ifs with h
      · rw [one_mul, abs_of_nonneg h]
      · rw [neg_one_mul, abs_of_neg (lt_of_not_ge h)]
    have hmul : c * ⟪q, dw⟫_ℝ = |⟪q, dw⟫_ℝ| * ‖gw‖⁻¹ := by
      dsimp [c]
      rw [mul_assoc, mul_comm (‖gw‖⁻¹), ← mul_assoc, hsgn_mul]
    rw [hmul]
    exact (le_mul_inv_iff₀ hgw_pos).mpr hw.le

private lemma integral_sq_le_of_eq_sum_indicator {ι : Type*}
    {U : ι → Opens (EuclideanSpace ℝ (Fin d))} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hsub : ∀ i, U i ≤ Ω) {M : ℝ} (s s_pos : Finset ι) (hs_sub : s_pos ⊆ s)
    (hM : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))),
      (∑ i ∈ s,
        (U i : Set (EuclideanSpace ℝ (Fin d))).indicator (fun _ ↦ (1 : ℝ)) x) ≤ M)
    (a : ι → ℝ)
    (G : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (g : ∀ i, Lp ℝ 2 (volume.restrict (U i : Set (EuclideanSpace ℝ (Fin d)))))
    (hpt : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))),
      (G : EuclideanSpace ℝ (Fin d) → ℝ) x =
      ∑ i ∈ s_pos, a i * (U i : Set (EuclideanSpace ℝ (Fin d))).indicator
        (fun y ↦ (g i : EuclideanSpace ℝ (Fin d) → ℝ) y) x) :
    ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
        (G : EuclideanSpace ℝ (Fin d) → ℝ) x ^ 2 ≤
      M * ∑ i ∈ s_pos, a i ^ 2 * ‖g i‖ ^ 2 := by
  classical
  let extG (i : ι) : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
    extendByZeroLpₗᵢ ℝ volume (U i).isOpen.measurableSet.nullMeasurableSet
      (SetLike.coe_subset_coe.mpr (hsub i)) (g i)
  have hext_ae : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))),
      ∀ i ∈ s_pos, (extG i : EuclideanSpace ℝ (Fin d) → ℝ) x =
        (U i : Set (EuclideanSpace ℝ (Fin d))).indicator
          (fun y ↦ (g i : EuclideanSpace ℝ (Fin d) → ℝ) y) x :=
    (ae_ball_iff (Finset.countable_toSet s_pos)).mpr fun i _ ↦
      coeFn_extendByZeroLpₗᵢ ℝ (U i).isOpen.measurableSet.nullMeasurableSet
        (SetLike.coe_subset_coe.mpr (hsub i)) (g i)
  have hpt_ae : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))),
      (G : EuclideanSpace ℝ (Fin d) → ℝ) x ^ 2 ≤
      M * ∑ i ∈ s_pos, a i ^ 2 * (extG i : EuclideanSpace ℝ (Fin d) → ℝ) x ^ 2 := by
    filter_upwards [hpt, hext_ae, hM] with x hx1 hx2 hxM
    rw [hx1]
    have hrewrite :
        (∑ i ∈ s_pos, a i * (U i : Set (EuclideanSpace ℝ (Fin d))).indicator
          (fun y ↦ (g i : EuclideanSpace ℝ (Fin d) → ℝ) y) x) =
        ∑ i ∈ s_pos,
          (U i : Set (EuclideanSpace ℝ (Fin d))).indicator (fun _ ↦ (1 : ℝ)) x *
            (a i * (extG i : EuclideanSpace ℝ (Fin d) → ℝ) x) := by
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [hx2 i hi]
      by_cases hxU : x ∈ (U i : Set (EuclideanSpace ℝ (Fin d))) <;> simp [hxU]
    rw [hrewrite]
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq s_pos
      (fun i ↦ (U i : Set (EuclideanSpace ℝ (Fin d))).indicator (fun _ ↦ (1 : ℝ)) x)
      (fun i ↦ a i * (extG i : EuclideanSpace ℝ (Fin d) → ℝ) x)
    refine hcs.trans ?_
    have hmult : (∑ i ∈ s_pos,
        ((U i : Set (EuclideanSpace ℝ (Fin d))).indicator
          (fun _ ↦ (1 : ℝ)) x) ^ 2) ≤ M := by
      have hsq1 : (∑ i ∈ s_pos,
          ((U i : Set (EuclideanSpace ℝ (Fin d))).indicator (fun _ ↦ (1 : ℝ)) x) ^ 2) =
          ∑ i ∈ s_pos,
            (U i : Set (EuclideanSpace ℝ (Fin d))).indicator (fun _ ↦ (1 : ℝ)) x :=
        Finset.sum_congr rfl fun i _ ↦ by
          by_cases hxU : x ∈ (U i : Set (EuclideanSpace ℝ (Fin d))) <;> simp [hxU]
      rw [hsq1]
      have hsub_sum : (∑ i ∈ s_pos,
          (U i : Set (EuclideanSpace ℝ (Fin d))).indicator (fun _ ↦ (1 : ℝ)) x) ≤
          ∑ i ∈ s, (U i : Set (EuclideanSpace ℝ (Fin d))).indicator (fun _ ↦ (1 : ℝ)) x :=
        Finset.sum_le_sum_of_subset_of_nonneg hs_sub fun i _ _ ↦
          Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _
      exact hsub_sum.trans hxM
    have hsum_nn :
        0 ≤ ∑ i ∈ s_pos, (a i * (extG i : EuclideanSpace ℝ (Fin d) → ℝ) x) ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    calc (∑ i ∈ s_pos,
            ((U i : Set (EuclideanSpace ℝ (Fin d))).indicator (fun _ ↦ (1 : ℝ)) x) ^ 2) *
          (∑ i ∈ s_pos, (a i * (extG i : EuclideanSpace ℝ (Fin d) → ℝ) x) ^ 2)
        ≤ M * ∑ i ∈ s_pos, (a i * (extG i : EuclideanSpace ℝ (Fin d) → ℝ) x) ^ 2 :=
          mul_le_mul_of_nonneg_right hmult hsum_nn
      _ = M * ∑ i ∈ s_pos, a i ^ 2 * (extG i : EuclideanSpace ℝ (Fin d) → ℝ) x ^ 2 := by
          congr 1; exact Finset.sum_congr rfl fun _ _ ↦ mul_pow _ _ 2
  have hint_L : Integrable (fun x ↦ (G : EuclideanSpace ℝ (Fin d) → ℝ) x ^ 2)
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
    ((Lp.memLp G).norm.integrable_sq).congr
      (Eventually.of_forall fun _ ↦ by simp [Real.norm_eq_abs])
  have hint_term : ∀ i ∈ s_pos, Integrable (fun x ↦
      a i ^ 2 * (extG i : EuclideanSpace ℝ (Fin d) → ℝ) x ^ 2)
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) := fun i _ ↦
    (((Lp.memLp (extG i)).norm.integrable_sq).congr
      (Eventually.of_forall fun _ ↦ by simp [Real.norm_eq_abs])).const_mul _
  have hint_R : Integrable (fun x ↦
      M * ∑ i ∈ s_pos, a i ^ 2 * (extG i : EuclideanSpace ℝ (Fin d) → ℝ) x ^ 2)
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
    (integrable_finsetSum s_pos hint_term).const_mul M
  refine (integral_mono_ae hint_L hint_R hpt_ae).trans_eq ?_
  rw [integral_const_mul, integral_finsetSum s_pos hint_term]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [integral_const_mul]
  congr 1
  have hnorm : ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
      (extG i : EuclideanSpace ℝ (Fin d) → ℝ) x ^ 2 = ‖extG i‖ ^ 2 := by
    rw [← Lp.integral_norm_sq_eq_norm_sq (extG i)]
    exact integral_congr_ae (Eventually.of_forall fun _ ↦ by simp [Real.norm_eq_abs])
  rw [hnorm, LinearIsometry.norm_map]

private lemma norm_gradH10_sq_eq_sum_integral {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (u : SobolevH10Vec Ω) :
    ‖gradH10 u‖ ^ 2 =
      ∑ j : Fin d, ∑ k : Fin d,
        ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
          (((gradH10 u).ofLp j).ofLp k : EuclideanSpace ℝ (Fin d) → ℝ) x ^ 2 := by
  have hsq := norm_sobolevGradL_sq_eq (sobolevH10VecInclL u)
  change ‖sobolevGradL (sobolevH10VecInclL u)‖ ^ 2 = _
  rw [hsq]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← sum_norm_sq_w1pPartialDerivL_eq]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hk : w1pPartialDerivL k ((sobolevH10VecInclL u).ofLp j) =
      ((gradH10 u).ofLp j).ofLp k :=
    (sobolevGradL_apply (sobolevH10VecInclL u) j k).symm
  rw [hk, ← Lp.integral_norm_sq_eq_norm_sq]
  exact integral_congr_ae (Eventually.of_forall fun x ↦ by
    dsimp only; rw [Real.norm_eq_abs, sq_abs])

private lemma dual_localization_finset {ι : Type*}
    {U : ι → Opens (EuclideanSpace ℝ (Fin d))} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hsub : ∀ i, U i ≤ Ω) {M : ℝ} (hM0 : 0 ≤ M)
    (s : Finset ι)
    (hM : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))),
      (∑ i ∈ s,
        (U i : Set (EuclideanSpace ℝ (Fin d))).indicator (fun _ ↦ (1 : ℝ)) x) ≤ M)
    (q : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) :
    ∑ i ∈ s, gradNegNorm (U i) (lpRestrict (hsub i) q) ^ 2 ≤ M * gradNegNorm Ω q ^ 2 := by
  classical
  let a (i : ι) : ℝ := gradNegNorm (U i) (lpRestrict (hsub i) q)
  change ∑ i ∈ s, a i ^ 2 ≤ M * gradNegNorm Ω q ^ 2
  let S : ℝ := ∑ i ∈ s, a i ^ 2
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  rcases eq_or_lt_of_le hS0 with hSeq0 | hSpos
  · change S ≤ M * gradNegNorm Ω q ^ 2
    rw [← hSeq0]
    exact mul_nonneg hM0 (sq_nonneg _)
  let s_pos : Finset ι := s.filter (fun i ↦ 0 < a i)
  have hS_pos : S = ∑ i ∈ s_pos, a i ^ 2 := by
    have hadd := Finset.sum_filter_add_sum_filter_not s (fun i ↦ 0 < a i) (fun i ↦ a i ^ 2)
    have hzero : ∑ i ∈ s.filter (fun i ↦ ¬ 0 < a i), a i ^ 2 = 0 := by
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      have hle0 : a i ≤ 0 := le_of_not_gt (Finset.mem_filter.mp hi).2
      have ha0 : a i = 0 := le_antisymm hle0 (gradNegNorm_nonneg _ _)
      rw [ha0, zero_pow two_ne_zero]
    dsimp [S]
    rw [← hadd, hzero, add_zero]
  have happrox : ∀ {η : ℝ}, 0 < η → η < 1 →
      (1 - η) ^ 2 * S ≤ M * gradNegNorm Ω q ^ 2 := by
    intro η hη0 hη1
    have hv_ex : ∀ i : ι, ∃ v : SobolevH10Vec (U i),
        (0 < a i → ‖gradH10 v‖ = 1 ∧
          (1 - η) * a i ≤ ⟪lpRestrict (hsub i) q, divH10 v⟫_ℝ) := by
      intro i
      by_cases hi : 0 < a i
      · obtain ⟨v, hv1, hv2⟩ := exists_unit_grad_of_lt_gradNegNorm (lpRestrict (hsub i) q)
          hη0 hη1 hi
        exact ⟨v, fun _ ↦ ⟨hv1, hv2⟩⟩
      · exact ⟨0, fun h ↦ absurd h hi⟩
    choose v hv using hv_ex
    let vTot : SobolevH10Vec Ω :=
      ∑ i ∈ s_pos, a i • sobolevH10VecExtendByZeroL (hsub i) (v i)
    have hdiv_ge : (1 - η) * S ≤ ⟪q, divH10 vTot⟫_ℝ := by
      have hlin : divH10 vTot =
          ∑ i ∈ s_pos, a i • divH10 (sobolevH10VecExtendByZeroL (hsub i) (v i)) := by
        change sobolevDivH10L (∑ i ∈ s_pos, a i • sobolevH10VecExtendByZeroL (hsub i) (v i)) =
          ∑ i ∈ s_pos, a i • sobolevDivH10L (sobolevH10VecExtendByZeroL (hsub i) (v i))
        rw [map_sum]
        exact Finset.sum_congr rfl fun i _ ↦ map_smul _ _ _
      rw [hlin, inner_sum]
      calc (1 - η) * S
          = ∑ i ∈ s_pos, a i * ((1 - η) * a i) := by
              rw [hS_pos, Finset.mul_sum]
              exact Finset.sum_congr rfl fun i _ ↦ by ring
        _ ≤ ∑ i ∈ s_pos,
              a i * ⟪lpRestrict (hsub i) q, divH10 (v i)⟫_ℝ := by
              refine Finset.sum_le_sum fun i hi ↦ ?_
              have hpos : 0 < a i := (Finset.mem_filter.mp hi).2
              exact mul_le_mul_of_nonneg_left (hv i hpos).2 hpos.le
        _ = ∑ i ∈ s_pos,
              ⟪q, a i • divH10 (sobolevH10VecExtendByZeroL (hsub i) (v i))⟫_ℝ := by
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [real_inner_smul_right, divH10_extendByZeroL, ← inner_lpRestrict_eq]
    have hgrad_le : ‖gradH10 vTot‖ ^ 2 ≤ M * S := by
      rw [norm_gradH10_sq_eq_sum_integral vTot]
      have hcoord : ∀ j k : Fin d,
          ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
            (((gradH10 vTot).ofLp j).ofLp k : EuclideanSpace ℝ (Fin d) → ℝ) x ^ 2 ≤
          M * ∑ i ∈ s_pos, a i ^ 2 * ‖((gradH10 (v i)).ofLp j).ofLp k‖ ^ 2 := fun j k ↦
        integral_sq_le_of_eq_sum_indicator hsub s s_pos (Finset.filter_subset _ _) hM a
          (((gradH10 vTot).ofLp j).ofLp k) (fun i ↦ ((gradH10 (v i)).ofLp j).ofLp k)
          (sobolevGradL_sum_smul_extendByZeroL_ae hsub s_pos a v j k)
      calc ∑ j : Fin d, ∑ k : Fin d,
              ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
                (((gradH10 vTot).ofLp j).ofLp k : EuclideanSpace ℝ (Fin d) → ℝ) x ^ 2
          ≤ ∑ j : Fin d, ∑ k : Fin d,
              M * ∑ i ∈ s_pos, a i ^ 2 * ‖((gradH10 (v i)).ofLp j).ofLp k‖ ^ 2 :=
            Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum fun k _ ↦ hcoord j k
        _ = M * ∑ i ∈ s_pos, a i ^ 2 *
              ∑ j : Fin d, ∑ k : Fin d, ‖((gradH10 (v i)).ofLp j).ofLp k‖ ^ 2 := by
            simp_rw [← Finset.mul_sum]
            congr 1
            rw [Finset.sum_comm]
            simp_rw [Finset.sum_comm (s := Finset.univ) (t := s_pos)]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)]
            simp_rw [← Finset.mul_sum]
        _ = M * ∑ i ∈ s_pos, a i ^ 2 * ‖gradH10 (v i)‖ ^ 2 := by
            congr 1
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            congr 1
            symm
            rw [PiLp.norm_sq_eq_of_L2]
            exact Finset.sum_congr rfl fun j _ ↦ by rw [PiLp.norm_sq_eq_of_L2]
        _ = M * S := by
            congr 1
            rw [hS_pos]
            refine Finset.sum_congr rfl fun i hi ↦ ?_
            have hpos : 0 < a i := (Finset.mem_filter.mp hi).2
            rw [(hv i hpos).1, one_pow, mul_one]
    have hdual : (1 - η) * S ≤ gradNegNorm Ω q * ‖gradH10 vTot‖ :=
      hdiv_ge.trans ((le_abs_self _).trans (abs_inner_sobolevDivH10L_le Ω q vTot))
    have hsq : ((1 - η) * S) ^ 2 ≤ (gradNegNorm Ω q * ‖gradH10 vTot‖) ^ 2 :=
      pow_le_pow_left₀ (mul_nonneg (sub_nonneg.mpr hη1.le) hS0) hdual 2
    have hsq2 : (1 - η) ^ 2 * S ^ 2 ≤ gradNegNorm Ω q ^ 2 * (M * S) := by
      calc (1 - η) ^ 2 * S ^ 2
          = ((1 - η) * S) ^ 2 := by ring
        _ ≤ (gradNegNorm Ω q * ‖gradH10 vTot‖) ^ 2 := hsq
        _ = gradNegNorm Ω q ^ 2 * ‖gradH10 vTot‖ ^ 2 := by ring
        _ ≤ gradNegNorm Ω q ^ 2 * (M * S) :=
            mul_le_mul_of_nonneg_left hgrad_le (sq_nonneg _)
    have hdivS : ((1 - η) ^ 2 * S) * S ≤ (M * gradNegNorm Ω q ^ 2) * S := by
      linarith [hsq2]
    exact le_of_mul_le_mul_right hdivS hSpos
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  let η : ℝ := min (1 / 2) (ε / (4 * S))
  have hη0 : 0 < η := lt_min (by norm_num) (div_pos hε (mul_pos (by norm_num) hSpos))
  have hη1 : η < 1 := (min_le_left _ _).trans_lt (by norm_num)
  have hη_le : η ≤ ε / (4 * S) := min_le_right _ _
  have h2ηS : 2 * η * S ≤ ε := by
    calc 2 * η * S ≤ 2 * (ε / (4 * S)) * S := by
          gcongr
      _ = ε / 2 := by field_simp [hSpos.ne']; norm_num
      _ ≤ ε := half_le_self hε.le
  have h1m : S - 2 * η * S ≤ (1 - η) ^ 2 * S := by
    nlinarith [sq_nonneg η, hS0]
  linarith [happrox hη0 hη1]

/-- **Negative-norm localization** (`lem:dual_localization`): for a family `(U_i)_{i ∈ ι}` of
open subsets of `Ω` with a.e. finite-subsum overlap multiplicity at most `M`,
`∑' i, ‖∇q‖_{-1, U_i}² ≤ M ‖∇q‖_{-1, Ω}²`. -/
theorem lem_dual_localization {ι : Type*} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (U : ι → Opens (EuclideanSpace ℝ (Fin d))) (hsub : ∀ i, U i ≤ Ω)
    {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ s : Finset ι, ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))),
      (∑ i ∈ s,
        (U i : Set (EuclideanSpace ℝ (Fin d))).indicator (fun _ ↦ (1 : ℝ)) x) ≤ M)
    (q : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) :
    Summable (fun i ↦ gradNegNorm (U i) (lpRestrict (hsub i) q) ^ 2) ∧
      ∑' i, gradNegNorm (U i) (lpRestrict (hsub i) q) ^ 2 ≤ M * gradNegNorm Ω q ^ 2 := by
  have hfin : ∀ s : Finset ι,
      ∑ i ∈ s, gradNegNorm (U i) (lpRestrict (hsub i) q) ^ 2 ≤ M * gradNegNorm Ω q ^ 2 :=
    fun s ↦ dual_localization_finset hsub hM0 s (hM s) q
  have hsum : Summable (fun i ↦ gradNegNorm (U i) (lpRestrict (hsub i) q) ^ 2) :=
    summable_of_sum_le (fun _ ↦ sq_nonneg _) hfin
  exact ⟨hsum, hsum.tsum_le_of_sum_le hfin⟩

end DualLocalization

end Papers.arxiv_2611_11442
