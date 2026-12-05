module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Cao Labora, Marc Jornet,
   "Characterizations of fractional operators via integral transforms", arXiv:2604.00714,
   https://arxiv.org/abs/2604.00714. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Fin.VecNotation
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Mathlib.MeasureTheory.Function.AEEqFun
public import Papers.arxiv_2604_00714.MultidimBoxKernel

import PaperLib.Analysis.LaplaceTransform.Quadrant.Monomial
import Mathlib.Analysis.Convolution
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.LinearIndependent.Basic
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Multidimensional Laplace Transform Characterizations of the Riemann–Liouville Integral

Formalization of Section 5 (up to Theorem 5.4) of *Characterizations of fractional operators via
integral transforms* (`arXiv:2604.00714v2`) by Daniel Cao Labora and Marc Jornet, proved in Lean
with standard axioms.

## Main declarations

* `Papers.arxiv_2604_00714.IsLaplaceTransformable`, `Papers.arxiv_2604_00714.LaplaceSpace`,
  `Papers.arxiv_2604_00714.laplaceSpaceTransform`,
  `Papers.arxiv_2604_00714.eq_of_laplaceSpaceTransform_eq`: $\mathcal{L}((0, \infty)^n)$ modulo
  a.e. equality on $(0, \infty)^n$, orthant Laplace transform, and Lerch uniqueness.
* `Papers.arxiv_2604_00714.rlKernelElem`, `Papers.arxiv_2604_00714.laplaceConstOne`,
  `Papers.arxiv_2604_00714.laplaceSpaceConv`, `Papers.arxiv_2604_00714.coordOrthantRL`,
  `Papers.arxiv_2604_00714.orthantRLOp`, `Papers.arxiv_2604_00714.laplaceL1Seminorm`,
  `Papers.arxiv_2604_00714.IsLocallyL1Continuous`: kernels, causal box convolution, unital
  Riemann–Liouville operators on `[0, ∞)^n`, and local $\mathrm{L}^1$-continuity.
* `Papers.arxiv_2604_00714.orthant_convolution_rl_characterization_v1`,
  `Papers.arxiv_2604_00714.orthant_exists_continuousWithinAt_kernel_iff`,
  `Papers.arxiv_2604_00714.orthant_convolution_rl_characterization_v2`,
  `Papers.arxiv_2604_00714.orthant_general_rl_characterization`,
  `Papers.arxiv_2604_00714.orthantRLOp_satisfies_hypotheses_two`: convolution and general
  characterizations of the multidimensional Riemann–Liouville integral, plus a 2D witness.

## Source correspondence

* Section 5 preamble (`formato_plano_sin_color.tex` lines 433–443): `LaplaceSpace`, `orthantRLOp`.
* Theorem 5.1, `\label{thn}` (`formato_plano_sin_color.tex` lines 445–456):
  `orthant_convolution_rl_characterization_v1`, `orthant_exists_continuousWithinAt_kernel_iff`.
* Theorem 5.2, `\label{thn22}` (`formato_plano_sin_color.tex` lines 459–470):
  `orthant_convolution_rl_characterization_v2`.
* Theorem 5.4, `\label{thn_g}` (`formato_plano_sin_color.tex` lines 478–493):
  `IsLocallyL1Continuous`, `orthant_general_rl_characterization`,
  `orthantRLOp_satisfies_hypotheses_two`.
-/

public section

namespace Papers.arxiv_2604_00714

open Filter MeasureTheory Set
open scoped Convolution ENNReal Topology

/-! ### 1. Multivariate Orthant Laplace Space $\mathcal{L}((0, \infty)^n)$ -/

/-- Multivariate Laplace transformability on `(0, ∞)^n`. -/
@[expose] def IsLaplaceTransformable {n : ℕ} (f : (Fin n → ℝ) → ℝ) : Prop :=
  ∀ x ∈ posOrthant n, OrthantLaplaceIntegrableAt f x

/-- Definitional expansion of `IsLaplaceTransformable`. -/
theorem isLaplaceTransformable_def {n : ℕ} (f : (Fin n → ℝ) → ℝ) :
    IsLaplaceTransformable f = ∀ x ∈ posOrthant n, OrthantLaplaceIntegrableAt f x := rfl

/-- Characterization of `IsLaplaceTransformable` via `OrthantLaplaceIntegrableAt`. -/
@[simp, grind =] theorem isLaplaceTransformable_iff {n : ℕ} {f : (Fin n → ℝ) → ℝ} :
    IsLaplaceTransformable f ↔ ∀ x ∈ posOrthant n, OrthantLaplaceIntegrableAt f x := Iff.rfl

/-- The zero function is Laplace-transformable on `(0, ∞)^n`. -/
theorem isLaplaceTransformable_zero {n : ℕ} :
    IsLaplaceTransformable (0 : (Fin n → ℝ) → ℝ) := fun _ _ ↦ by
  rw [orthantLaplaceIntegrableAt_iff]; simp

/-- `IsLaplaceTransformable` is closed under addition. -/
theorem IsLaplaceTransformable.add {n : ℕ} {f g : (Fin n → ℝ) → ℝ}
    (hf : IsLaplaceTransformable f) (hg : IsLaplaceTransformable g) :
    IsLaplaceTransformable (f + g) := fun x hx ↦
  (IntegrableOn.add (hf x hx) (hg x hx)).congr_fun (fun _ _ ↦ by simp [mul_add])
    (measurableSet_posOrthant n)

/-- `IsLaplaceTransformable` is closed under real scalar multiplication. -/
theorem IsLaplaceTransformable.smul {n : ℕ} (c : ℝ) {f : (Fin n → ℝ) → ℝ}
    (hf : IsLaplaceTransformable f) : IsLaplaceTransformable (c • f) := fun x hx ↦
  ((hf x hx).const_mul c).congr (Eventually.of_forall fun _ ↦ by simp [mul_left_comm])

/-- `IsLaplaceTransformable` is invariant under a.e. equality on `posOrthant n`. -/
theorem IsLaplaceTransformable.congr_ae {n : ℕ} {f g : (Fin n → ℝ) → ℝ}
    (hf : IsLaplaceTransformable f) (hfg : f =ᵐ[volume.restrict (posOrthant n)] g) :
    IsLaplaceTransformable g := fun x hx ↦ (hf x hx).congr_ae hfg

/-- Every Laplace-transformable function is a.e. strongly measurable on `posOrthant n`. -/
theorem IsLaplaceTransformable.aestronglyMeasurable {n : ℕ} {f : (Fin n → ℝ) → ℝ}
    (hf : IsLaplaceTransformable f) : AEStronglyMeasurable f (volume.restrict (posOrthant n)) := by
  have hint := hf (onesVec n) (mem_posOrthant_iff.mpr fun _ ↦ zero_lt_one)
  rw [show f = fun s : Fin n → ℝ ↦ Real.exp (∑ i, onesVec n i * s i) *
    (Real.exp (- ∑ i, onesVec n i * s i) * f s) by
      ext s; rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]]
  exact (Continuous.aestronglyMeasurable (by fun_prop)).mul hint.aestronglyMeasurable

/-- The open box `(0, T)` is contained in `posOrthant n`. -/
theorem openBox_zero_subset_posOrthant {n : ℕ} (T : Fin n → ℝ) :
    openBox 0 T ⊆ posOrthant n :=
  fun _ hs ↦ mem_posOrthant_iff.mpr fun i ↦ (mem_openBox_iff.mp hs i).1

/-- Every function in $\mathcal{L}((0, \infty)^n)$ is Bochner integrable on `(0, T)`. -/
theorem IsLaplaceTransformable.integrableOn_openBox {n : ℕ} {f : (Fin n → ℝ) → ℝ}
    (hf : IsLaplaceTransformable f) {T : Fin n → ℝ} (hT : T ∈ posOrthant n) :
    IntegrableOn f (openBox 0 T) volume := by
  have hint := (hf (onesVec n) (mem_posOrthant_iff.mpr fun _ ↦ zero_lt_one)).mono_set
    (openBox_zero_subset_posOrthant T)
  have hT_nn : 0 ≤ ∑ i : Fin n, T i := Finset.sum_nonneg fun i _ ↦ (mem_posOrthant_iff.mp hT i).le
  refine (hint.norm.const_mul (Real.exp (∑ i, T i))).mono'
    (hf.aestronglyMeasurable.mono_set (openBox_zero_subset_posOrthant T)) ?_
  filter_upwards [ae_restrict_mem (measurableSet_openBox 0 T)] with s hs
  have hle : ∑ i : Fin n, s i ≤ ∑ i : Fin n, T i :=
    Finset.sum_le_sum fun i _ ↦ (mem_openBox_iff.mp hs i).2.le
  have hexp : 1 ≤ Real.exp (∑ i, T i) * Real.exp (- ∑ i, onesVec n i * s i) := by
    rw [← Real.exp_add, Real.one_le_exp_iff]
    have hsum : (∑ i : Fin n, onesVec n i * s i) = ∑ i : Fin n, s i := by simp
    linarith
  rw [Real.norm_eq_abs, norm_mul, Real.norm_eq_abs (Real.exp _), abs_of_pos (Real.exp_pos _),
    Real.norm_eq_abs, ← mul_assoc]
  exact le_mul_of_one_le_left (abs_nonneg (f s)) hexp

/-- The real vector space $\mathcal{L}((0, \infty)^n)$ modulo a.e. equality on `posOrthant n`. -/
def LaplaceSpace (n : ℕ) :
    Submodule ℝ ((Fin n → ℝ) →ₘ[MeasureTheory.volume.restrict (posOrthant n)] ℝ) where
  carrier := {u | IsLaplaceTransformable u}
  zero_mem' := isLaplaceTransformable_zero.congr_ae AEEqFun.coeFn_zero.symm
  add_mem' {u v} hu hv := (IsLaplaceTransformable.add hu hv).congr_ae (AEEqFun.coeFn_add u v).symm
  smul_mem' c {u} hu := (IsLaplaceTransformable.smul c hu).congr_ae (AEEqFun.coeFn_smul c u).symm

/-- Membership in `LaplaceSpace n` is characterized by `IsLaplaceTransformable`. -/
@[simp, grind =] theorem mem_laplaceSpace_iff {n : ℕ}
    {u : (Fin n → ℝ) →ₘ[volume.restrict (posOrthant n)] ℝ} :
    u ∈ LaplaceSpace n ↔ IsLaplaceTransformable u := Iff.rfl

/-- Constructor lifting a Laplace-transformable function to `LaplaceSpace n`. -/
noncomputable def mkLaplaceSpace {n : ℕ} (f : (Fin n → ℝ) → ℝ)
    (hf : IsLaplaceTransformable f) : LaplaceSpace n :=
  ⟨AEEqFun.mk f hf.aestronglyMeasurable,
    hf.congr_ae (AEEqFun.coeFn_mk f hf.aestronglyMeasurable).symm⟩

/-- Almost-everywhere representative of `mkLaplaceSpace f hf` on `posOrthant n`. -/
theorem coeFn_mkLaplaceSpace {n : ℕ} (f : (Fin n → ℝ) → ℝ) (hf : IsLaplaceTransformable f) :
    ((mkLaplaceSpace f hf : LaplaceSpace n) : (Fin n → ℝ) → ℝ) =ᵐ[volume.restrict (posOrthant n)]
      f := AEEqFun.coeFn_mk f hf.aestronglyMeasurable

/-- Extensionality on `LaplaceSpace n` via a.e. equality on `posOrthant n`. -/
theorem laplaceSpace_ext_iff {n : ℕ} {u v : LaplaceSpace n} :
    u = v ↔ (u : (Fin n → ℝ) → ℝ) =ᵐ[volume.restrict (posOrthant n)] (v : (Fin n → ℝ) → ℝ) :=
  Subtype.ext_iff.trans AEEqFun.ext_iff

/-- Multivariate orthant Laplace transform on `LaplaceSpace n`. -/
@[expose] noncomputable def laplaceSpaceTransform {n : ℕ} (u : LaplaceSpace n)
    (x : Fin n → ℝ) : ℝ := orthantLaplace (u : (Fin n → ℝ) → ℝ) x

/-- Definitional expansion of `laplaceSpaceTransform`. -/
theorem laplaceSpaceTransform_def {n : ℕ} (u : LaplaceSpace n) :
    laplaceSpaceTransform u = orthantLaplace (u : (Fin n → ℝ) → ℝ) := rfl

/-- Pointwise evaluation of `laplaceSpaceTransform`. -/
@[simp, grind =] theorem laplaceSpaceTransform_apply {n : ℕ} (u : LaplaceSpace n)
    (x : Fin n → ℝ) : laplaceSpaceTransform u x = orthantLaplace (u : (Fin n → ℝ) → ℝ) x := rfl

/-- Evaluation of `laplaceSpaceTransform` on `mkLaplaceSpace`. -/
theorem laplaceSpaceTransform_mkLaplaceSpace {n : ℕ} (f : (Fin n → ℝ) → ℝ)
    (hf : IsLaplaceTransformable f) (x : Fin n → ℝ) :
    laplaceSpaceTransform (mkLaplaceSpace f hf) x = orthantLaplace f x :=
  orthantLaplace_congr_ae (coeFn_mkLaplaceSpace f hf)

/-- The orthant Laplace transform of `0 : LaplaceSpace n` vanishes identically. -/
theorem laplaceSpaceTransform_zero {n : ℕ} (x : Fin n → ℝ) :
    laplaceSpaceTransform (0 : LaplaceSpace n) x = 0 := by
  have hae : ((0 : LaplaceSpace n) : (Fin n → ℝ) → ℝ) =ᵐ[volume.restrict (posOrthant n)] 0 :=
    AEEqFun.coeFn_zero
  rw [laplaceSpaceTransform_apply, orthantLaplace_congr_ae hae]; simp [orthantLaplace_apply]

/-- Additivity of `laplaceSpaceTransform` at `x ∈ posOrthant n`. -/
theorem laplaceSpaceTransform_add {n : ℕ} (u v : LaplaceSpace n) {x : Fin n → ℝ}
    (hx : x ∈ posOrthant n) :
    laplaceSpaceTransform (u + v) x = laplaceSpaceTransform u x + laplaceSpaceTransform v x := by
  have hae : (((u + v : LaplaceSpace n) : (Fin n → ℝ) → ℝ)) =ᵐ[volume.restrict (posOrthant n)]
      ((u : (Fin n → ℝ) → ℝ) + (v : (Fin n → ℝ) → ℝ)) := AEEqFun.coeFn_add u.1 v.1
  rw [laplaceSpaceTransform_apply, orthantLaplace_congr_ae hae, orthantLaplace_apply,
    laplaceSpaceTransform_apply, laplaceSpaceTransform_apply, orthantLaplace_apply,
    orthantLaplace_apply, ← integral_add (u.2 x hx) (v.2 x hx)]
  exact setIntegral_congr_fun (measurableSet_posOrthant n) fun _ _ ↦ by simp [mul_add]

/-- Scalar homogeneity of `laplaceSpaceTransform`. -/
theorem laplaceSpaceTransform_smul {n : ℕ} (c : ℝ) (u : LaplaceSpace n) (x : Fin n → ℝ) :
    laplaceSpaceTransform (c • u) x = c * laplaceSpaceTransform u x := by
  have hae : (((c • u : LaplaceSpace n) : (Fin n → ℝ) → ℝ)) =ᵐ[volume.restrict (posOrthant n)]
      c • (u : (Fin n → ℝ) → ℝ) := AEEqFun.coeFn_smul c u.1
  rw [laplaceSpaceTransform_apply, orthantLaplace_congr_ae hae, orthantLaplace_apply,
    laplaceSpaceTransform_apply, orthantLaplace_apply, ← integral_const_mul]
  exact setIntegral_congr_fun (measurableSet_posOrthant n) fun _ _ ↦ by
    simp [Pi.smul_apply, smul_eq_mul, mul_left_comm]

/-- Orthant Laplace uniqueness on `LaplaceSpace n`. -/
theorem eq_of_laplaceSpaceTransform_eq {n : ℕ} {u v : LaplaceSpace n}
    (h : ∀ x ∈ posOrthant n, laplaceSpaceTransform u x = laplaceSpaceTransform v x) : u = v := by
  let x₀ : Fin n → ℝ := fun _ ↦ (1 / 2 : ℝ)
  have hx₀ : x₀ ∈ posOrthant n := mem_posOrthant_iff.mpr fun _ ↦ by norm_num [x₀]
  exact Subtype.ext (AEEqFun.ext (ae_eq_of_orthantLaplace_eq (u.2 x₀ hx₀) (v.2 x₀ hx₀)
    fun x hx ↦ h x (mem_posOrthant_iff.mpr fun i ↦ lt_trans (by norm_num [x₀]) (hx i))))

/-! ### 2. Canonical Elements and Bilinear Causal Convolution on `LaplaceSpace n` -/

/-- Separable multivariate Riemann–Liouville kernel element $g_\alpha \in \mathcal{L}$. -/
noncomputable def rlKernelElem {n : ℕ} (α : Fin n → ℝ) (hα : α ∈ posOrthant n) : LaplaceSpace n :=
  mkLaplaceSpace (multidimRLKernel α) (isLaplaceTransformable_iff.mpr fun _ hx ↦
    orthantLaplaceIntegrableAt_multidimRLKernel (mem_posOrthant_iff.mp hα)
      (mem_posOrthant_iff.mp hx))

/-- Almost-everywhere representative of `rlKernelElem α hα` on `posOrthant n`. -/
theorem coeFn_rlKernelElem {n : ℕ} (α : Fin n → ℝ) (hα : α ∈ posOrthant n) :
    ((rlKernelElem α hα : LaplaceSpace n) : (Fin n → ℝ) → ℝ) =ᵐ[volume.restrict (posOrthant n)]
      multidimRLKernel α := by rw [rlKernelElem]; exact coeFn_mkLaplaceSpace _ _

/-- Exact orthant Laplace transform of `rlKernelElem α hα` at `x ∈ posOrthant n`. -/
theorem laplaceSpaceTransform_rlKernelElem {n : ℕ} {α : Fin n → ℝ} (hα : α ∈ posOrthant n)
    {x : Fin n → ℝ} (hx : x ∈ posOrthant n) :
    laplaceSpaceTransform (rlKernelElem α hα) x = ∏ i : Fin n, (x i) ^ (-α i) := by
  dsimp only [rlKernelElem]
  rw [laplaceSpaceTransform_mkLaplaceSpace,
    orthantLaplace_multidimRLKernel (mem_posOrthant_iff.mp hα) (mem_posOrthant_iff.mp hx)]

/-- The constant function $1$ as an element of `LaplaceSpace n`. -/
noncomputable def laplaceConstOne (n : ℕ) : LaplaceSpace n :=
  mkLaplaceSpace (fun _ ↦ 1) (isLaplaceTransformable_iff.mpr fun _ hx ↦
    (orthantLaplaceIntegrableAt_multidimRLKernel (α := onesVec n) (fun _ ↦ zero_lt_one)
      (mem_posOrthant_iff.mp hx)).congr_ae
      (Eventually.of_forall fun t ↦ multidimRLKernel_onesVec t))

/-- Almost-everywhere representative of `laplaceConstOne n` on `posOrthant n`. -/
theorem coeFn_laplaceConstOne (n : ℕ) :
    ((laplaceConstOne n : LaplaceSpace n) : (Fin n → ℝ) → ℝ) =ᵐ[volume.restrict (posOrthant n)]
      fun _ ↦ (1 : ℝ) := by rw [laplaceConstOne]; exact coeFn_mkLaplaceSpace _ _

/-- `laplaceConstOne n` coincides with `rlKernelElem (onesVec n)`. -/
theorem laplaceConstOne_eq_rlKernelElem_onesVec (n : ℕ) :
    laplaceConstOne n = rlKernelElem (onesVec n) (mem_posOrthant_iff.mpr fun _ ↦ zero_lt_one) := by
  have heq : (fun _ : Fin n → ℝ ↦ (1 : ℝ)) =ᵐ[volume.restrict (posOrthant n)]
      multidimRLKernel (onesVec n) := Eventually.of_forall fun t ↦ (multidimRLKernel_onesVec t).symm
  exact Subtype.ext (AEEqFun.ext
    ((coeFn_laplaceConstOne n).trans (heq.trans (coeFn_rlKernelElem _ _).symm)))

/-- Exact orthant Laplace transform of `laplaceConstOne n` at `x ∈ posOrthant n`. -/
theorem laplaceSpaceTransform_laplaceConstOne {n : ℕ} {x : Fin n → ℝ}
    (hx : x ∈ posOrthant n) : laplaceSpaceTransform (laplaceConstOne n) x = ∏ i : Fin n, (x i)⁻¹ :=
  by rw [laplaceConstOne_eq_rlKernelElem_onesVec, laplaceSpaceTransform_rlKernelElem _ hx]
     exact Finset.prod_congr rfl fun _ _ ↦ by simp [Real.rpow_neg_one]

private lemma laplaceSpaceTransform_laplaceConstOne_ne_zero {n : ℕ} {x : Fin n → ℝ}
    (hx : x ∈ posOrthant n) : laplaceSpaceTransform (laplaceConstOne n) x ≠ 0 := by
  rw [laplaceSpaceTransform_laplaceConstOne hx]
  exact Finset.prod_ne_zero_iff.mpr fun i _ ↦ inv_ne_zero (mem_posOrthant_iff.mp hx i).ne'
private noncomputable def rawLaplaceConv {n : ℕ} (u v : LaplaceSpace n) : LaplaceSpace n :=
  mkLaplaceSpace (boxConv 0 (u : (Fin n → ℝ) → ℝ) (v : (Fin n → ℝ) → ℝ))
    (isLaplaceTransformable_iff.mpr fun x hx ↦
      orthantLaplaceIntegrableAt_boxConv_zero (u.2 x hx) (v.2 x hx))
private lemma laplaceSpaceTransform_rawLaplaceConv {n : ℕ} (u v : LaplaceSpace n)
    {x : Fin n → ℝ} (hx : x ∈ posOrthant n) :
    laplaceSpaceTransform (rawLaplaceConv u v) x =
      laplaceSpaceTransform u x * laplaceSpaceTransform v x := by
  dsimp only [rawLaplaceConv]
  rw [laplaceSpaceTransform_mkLaplaceSpace, orthantLaplace_boxConv_zero (u.2 x hx) (v.2 x hx)]; rfl

/-- Bilinear causal box convolution $(u, v) \mapsto u *_0 v$ on `LaplaceSpace n`. -/
noncomputable def laplaceSpaceConv {n : ℕ} :
    LaplaceSpace n →ₗ[ℝ] LaplaceSpace n →ₗ[ℝ] LaplaceSpace n where
  toFun u :=
    { toFun := fun v ↦ rawLaplaceConv u v
      map_add' := fun v₁ v₂ ↦ eq_of_laplaceSpaceTransform_eq fun x hx ↦ by
        rw [laplaceSpaceTransform_rawLaplaceConv u (v₁ + v₂) hx,
          laplaceSpaceTransform_add (rawLaplaceConv u v₁) (rawLaplaceConv u v₂) hx,
          laplaceSpaceTransform_add v₁ v₂ hx, laplaceSpaceTransform_rawLaplaceConv u v₁ hx,
          laplaceSpaceTransform_rawLaplaceConv u v₂ hx, mul_add]
      map_smul' := fun c v ↦ eq_of_laplaceSpaceTransform_eq fun x hx ↦ by
        rw [laplaceSpaceTransform_rawLaplaceConv u (c • v) hx, RingHom.id_apply,
          laplaceSpaceTransform_smul, laplaceSpaceTransform_smul,
          laplaceSpaceTransform_rawLaplaceConv u v hx, mul_left_comm] }
  map_add' u₁ u₂ := LinearMap.ext fun v ↦ eq_of_laplaceSpaceTransform_eq fun x hx ↦ by
    change laplaceSpaceTransform (rawLaplaceConv (u₁ + u₂) v) x =
      laplaceSpaceTransform (rawLaplaceConv u₁ v + rawLaplaceConv u₂ v) x
    rw [laplaceSpaceTransform_rawLaplaceConv (u₁ + u₂) v hx,
      laplaceSpaceTransform_add (rawLaplaceConv u₁ v) (rawLaplaceConv u₂ v) hx,
      laplaceSpaceTransform_add u₁ u₂ hx, laplaceSpaceTransform_rawLaplaceConv u₁ v hx,
      laplaceSpaceTransform_rawLaplaceConv u₂ v hx, add_mul]
  map_smul' c u := LinearMap.ext fun v ↦ eq_of_laplaceSpaceTransform_eq fun x hx ↦ by
    change laplaceSpaceTransform (rawLaplaceConv (c • u) v) x =
      laplaceSpaceTransform (c • rawLaplaceConv u v) x
    rw [laplaceSpaceTransform_rawLaplaceConv (c • u) v hx, laplaceSpaceTransform_smul,
      laplaceSpaceTransform_smul, laplaceSpaceTransform_rawLaplaceConv u v hx, mul_assoc]

/-- Almost-everywhere representative of `laplaceSpaceConv u v` on `posOrthant n`. -/
theorem coeFn_laplaceSpaceConv {n : ℕ} (u v : LaplaceSpace n) :
    ((laplaceSpaceConv u v : LaplaceSpace n) : (Fin n → ℝ) → ℝ) =ᵐ[volume.restrict (posOrthant n)]
      boxConv 0 (u : (Fin n → ℝ) → ℝ) (v : (Fin n → ℝ) → ℝ) := by
  change ((rawLaplaceConv u v : LaplaceSpace n) : (Fin n → ℝ) → ℝ) =ᵐ[_] _
  dsimp only [rawLaplaceConv]; exact coeFn_mkLaplaceSpace _ _

/-- Orthant Laplace convolution theorem on `LaplaceSpace n` for `x ∈ posOrthant n`. -/
theorem laplaceSpaceTransform_laplaceSpaceConv {n : ℕ} (u v : LaplaceSpace n)
    {x : Fin n → ℝ} (hx : x ∈ posOrthant n) : laplaceSpaceTransform (laplaceSpaceConv u v) x =
      laplaceSpaceTransform u x * laplaceSpaceTransform v x :=
  laplaceSpaceTransform_rawLaplaceConv u v hx

/-- Commutativity of causal convolution on `LaplaceSpace n`. -/
theorem laplaceSpaceConv_comm {n : ℕ} (u v : LaplaceSpace n) :
    laplaceSpaceConv u v = laplaceSpaceConv v u :=
  eq_of_laplaceSpaceTransform_eq fun x hx ↦ by
    rw [laplaceSpaceTransform_laplaceSpaceConv u v hx,
      laplaceSpaceTransform_laplaceSpaceConv v u hx, mul_comm]

/-- Associativity of causal convolution on `LaplaceSpace n`. -/
theorem laplaceSpaceConv_assoc {n : ℕ} (u v w : LaplaceSpace n) :
    laplaceSpaceConv (laplaceSpaceConv u v) w = laplaceSpaceConv u (laplaceSpaceConv v w) :=
  eq_of_laplaceSpaceTransform_eq fun x hx ↦ by
    rw [laplaceSpaceTransform_laplaceSpaceConv _ _ hx,
      laplaceSpaceTransform_laplaceSpaceConv _ _ hx, laplaceSpaceTransform_laplaceSpaceConv _ _ hx,
      laplaceSpaceTransform_laplaceSpaceConv _ _ hx, mul_assoc]

/-! ### 3. Multidimensional Unital Riemann–Liouville Operator on `LaplaceSpace n` -/

private noncomputable def posCoordRLFun {n : ℕ} (i : Fin n) (β : ℝ)
    (f : (Fin n → ℝ) → ℝ) (t : Fin n → ℝ) : ℝ :=
  ∫ u in Set.Ioo (0 : ℝ) (t i), (u ^ (β - 1) / Real.Gamma β) * f (Function.update t i (t i - u))
private def coordEmbed {n : ℕ} (i : Fin n) (u : ℝ) : Fin n → ℝ := Function.update 0 i u
private lemma measurableEmbedding_coordEmbed {n : ℕ} (i : Fin n) :
    MeasurableEmbedding (coordEmbed i) := by
  have hli : Function.LeftInverse (fun s : Fin n → ℝ ↦ s i) (coordEmbed i) :=
    fun _ ↦ by simp [coordEmbed]
  have hcont : Continuous (coordEmbed i) := continuous_pi fun j ↦ by
    by_cases hj : j = i
    · subst hj; simpa [coordEmbed] using continuous_id'
    · simpa [coordEmbed, hj] using continuous_const
  exact (hli.isClosedEmbedding (continuous_apply i) hcont).measurableEmbedding
private lemma sFinite_map_of_sFinite {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) [SFinite μ] {f : α → β} (hf : Measurable f) : SFinite (Measure.map f μ) :=
  ⟨fun k ↦ Measure.map f (sfiniteSeq μ k), fun _ ↦ inferInstance,
    by rw [← Measure.map_sum hf.aemeasurable, sum_sfiniteSeq]⟩
private lemma sub_coordEmbed_eq_update {n : ℕ} (t : Fin n → ℝ) (i : Fin n) (u : ℝ) :
    t - coordEmbed i u = Function.update t i (t i - u) := by
  ext j; by_cases hj : j = i <;> simp [coordEmbed, hj]
private lemma update_sub_mem_posOrthant_iff {n : ℕ} {t : Fin n → ℝ} (i : Fin n) {u : ℝ}
    (hu : 0 < u) :
    Function.update t i (t i - u) ∈ posOrthant n ↔ t ∈ posOrthant n ∧ u ∈ Ioo 0 (t i) := by
  simp only [mem_posOrthant_iff, mem_Ioo]
  refine ⟨fun h ↦ ⟨fun j ↦ ?_, hu, ?_⟩, fun ⟨ht, _, hut⟩ j ↦ ?_⟩
  · by_cases hj : j = i
    · subst hj; have hi := h j; simp only [Function.update_self] at hi; linarith
    · simpa [hj] using h j
  · have hi := h i; simp only [Function.update_self] at hi; linarith
  · by_cases hj : j = i
    · subst hj; simp [sub_pos.mpr hut]
    · simp [hj, ht j]
private lemma posCoordRLFun_laplace_integrand_eq {n : ℕ} (i : Fin n) (β : ℝ)
    (f : (Fin n → ℝ) → ℝ) (x t : Fin n → ℝ) :
    ((posOrthant n).indicator fun s ↦ Real.exp (- ∑ j, x j * s j) * posCoordRLFun i β f s) t =
      (((fun s : Fin n → ℝ ↦ Real.exp (-(x i * s i)) * ((s i) ^ (β - 1) / Real.Gamma β))
        ⋆[ContinuousLinearMap.mul ℝ ℝ, Measure.map (coordEmbed i) (volume.restrict (Ioi (0 : ℝ)))]
        ((posOrthant n).indicator fun s ↦ Real.exp (- ∑ j, x j * s j) * f s)) t) := by
  rw [convolution_def, (measurableEmbedding_coordEmbed i).integral_map]
  by_cases ht : t ∈ posOrthant n
  · rw [indicator_of_mem ht, posCoordRLFun, ← integral_const_mul,
      ← integral_indicator measurableSet_Ioo, ← integral_indicator measurableSet_Ioi]
    congr 1 with u; by_cases hu_pos : u ∈ Ioi (0 : ℝ)
    · rw [indicator_of_mem hu_pos, sub_coordEmbed_eq_update]
      by_cases hu : u ∈ Ioo 0 (t i)
      · rw [indicator_of_mem hu, indicator_of_mem ((update_sub_mem_posOrthant_iff i hu_pos).mpr
          ⟨ht, hu⟩)]
        simp only [ContinuousLinearMap.mul_apply', coordEmbed, Function.update_self]
        have hsum_eq : (∑ j ∈ Finset.univ.erase i, x j * t j) =
            ∑ j ∈ Finset.univ.erase i, x j * Function.update t i (t i - u) j :=
          Finset.sum_congr rfl fun j hj ↦ by rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
        have hexp : Real.exp (- ∑ j, x j * t j) = Real.exp (-(x i * u)) *
            Real.exp (- ∑ j, x j * Function.update t i (t i - u) j) := by
          rw [← Real.exp_add, ← neg_add]; congr 2
          rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i),
            ← Finset.sum_erase_add _ _ (Finset.mem_univ i), hsum_eq, Function.update_self]; ring
        rw [hexp]; ring
      · rw [indicator_of_notMem hu, indicator_of_notMem fun hm ↦
          hu ((update_sub_mem_posOrthant_iff i hu_pos).mp hm).2, ContinuousLinearMap.mul_apply',
          mul_zero]
    · have hnot : u ∉ Ioo 0 (t i) := fun h ↦ hu_pos h.1
      rw [indicator_of_notMem hnot, indicator_of_notMem hu_pos]
  · rw [indicator_of_notMem ht]; symm; refine integral_eq_zero_of_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    rw [sub_coordEmbed_eq_update, indicator_of_notMem fun hm ↦
      ht ((update_sub_mem_posOrthant_iff i hu).mp hm).1, ContinuousLinearMap.mul_apply', mul_zero]
    rfl
private lemma orthantLaplace_posCoordRLFun {n : ℕ} (i : Fin n) {β : ℝ} (hβ : 0 < β)
    {f : (Fin n → ℝ) → ℝ} {x : Fin n → ℝ} (hx : x ∈ posOrthant n)
    (hf : OrthantLaplaceIntegrableAt f x) :
    OrthantLaplaceIntegrableAt (posCoordRLFun i β f) x ∧
      orthantLaplace (posCoordRLFun i β f) x = (x i) ^ (-β) * orthantLaplace f x := by
  let ν : Measure (Fin n → ℝ) := Measure.map (coordEmbed i) (volume.restrict (Ioi (0 : ℝ)))
  have he := measurableEmbedding_coordEmbed i
  have _ : SFinite ν := sFinite_map_of_sFinite (volume.restrict (Ioi (0 : ℝ))) he.measurable
  let FK : (Fin n → ℝ) → ℝ := fun s ↦ Real.exp (-(x i * s i)) * ((s i) ^ (β - 1) / Real.Gamma β)
  let Ff : (Fin n → ℝ) → ℝ := (posOrthant n).indicator fun s ↦ Real.exp (- ∑ j, x j * s j) * f s
  have hxi : 0 < x i := mem_posOrthant_iff.mp hx i
  have hFK : Integrable FK ν := by
    rw [he.integrable_map_iff]
    exact ((integrableOn_exp_neg_mul_rpow_Ioi (by linarith : -1 < β - 1) hxi).div_const
      (Real.Gamma β)).congr (Eventually.of_forall fun u ↦ by simp [FK, coordEmbed]; ring)
  have hFf : Integrable Ff volume := (integrable_indicator_iff (measurableSet_posOrthant n)).mpr hf
  have hconv_int : Integrable (FK ⋆[ContinuousLinearMap.mul ℝ ℝ, ν] Ff) volume :=
    (hFK.convolution_integrand (ContinuousLinearMap.mul ℝ ℝ) hFf).integral_prod_left
  have hind_eq : ((posOrthant n).indicator fun s ↦ Real.exp (- ∑ j, x j * s j) *
      posCoordRLFun i β f s) = (FK ⋆[ContinuousLinearMap.mul ℝ ℝ, ν] Ff) :=
    funext fun t ↦ posCoordRLFun_laplace_integrand_eq i β f x t
  refine ⟨by rwa [orthantLaplaceIntegrableAt_iff,
    ← integrable_indicator_iff (measurableSet_posOrthant n), hind_eq], ?_⟩
  have hint_FK : ∫ s, FK s ∂ν = (x i) ^ (-β) := by
    rw [he.integral_map, setIntegral_congr_fun measurableSet_Ioi fun u _ ↦
      show FK (coordEmbed i u) = (Real.exp (-(x i * u)) * u ^ (β - 1)) / Real.Gamma β by
        simp only [FK, coordEmbed, Function.update_self]; ring,
      integral_div, integral_exp_neg_mul_rpow_Ioi (by linarith) hxi, sub_add_cancel,
      Real.rpow_neg hxi.le]
    field_simp [(Real.Gamma_pos_of_pos hβ).ne', (Real.rpow_pos_of_pos hxi β).ne']
  calc orthantLaplace (posCoordRLFun i β f) x
      = ∫ t, (FK ⋆[ContinuousLinearMap.mul ℝ ℝ, ν] Ff) t := by
        rw [← hind_eq, integral_indicator (measurableSet_posOrthant n), orthantLaplace_apply]
    _ = (∫ s, FK s ∂ν) * (∫ s, Ff s) := by
        simpa using integral_convolution (ContinuousLinearMap.mul ℝ ℝ) hFK hFf
    _ = (x i) ^ (-β) * orthantLaplace f x := by
        rw [hint_FK, integral_indicator (measurableSet_posOrthant n), orthantLaplace_apply]
private noncomputable def rawPosCoordRL {n : ℕ} (i : Fin n) {β : ℝ} (hβ : 0 < β)
    (u : LaplaceSpace n) : LaplaceSpace n :=
  mkLaplaceSpace (posCoordRLFun i β (u : (Fin n → ℝ) → ℝ))
    (isLaplaceTransformable_iff.mpr fun _ hx ↦ (orthantLaplace_posCoordRLFun i hβ hx (u.2 _ hx)).1)
private lemma laplaceSpaceTransform_rawPosCoordRL {n : ℕ} (i : Fin n) {β : ℝ} (hβ : 0 < β)
    (u : LaplaceSpace n) {x : Fin n → ℝ} (hx : x ∈ posOrthant n) :
    laplaceSpaceTransform (rawPosCoordRL i hβ u) x = (x i) ^ (-β) * laplaceSpaceTransform u x := by
  dsimp only [rawPosCoordRL]
  rw [laplaceSpaceTransform_mkLaplaceSpace, (orthantLaplace_posCoordRLFun i hβ hx (u.2 x hx)).2]
  rfl
private noncomputable def posCoordOrthantRL {n : ℕ} (i : Fin n) {β : ℝ} (hβ : 0 < β) :
    LaplaceSpace n →ₗ[ℝ] LaplaceSpace n where
  toFun := rawPosCoordRL i hβ
  map_add' u v := eq_of_laplaceSpaceTransform_eq fun x hx ↦ by
    rw [laplaceSpaceTransform_rawPosCoordRL i hβ (u + v) hx,
      laplaceSpaceTransform_add (rawPosCoordRL i hβ u) (rawPosCoordRL i hβ v) hx,
      laplaceSpaceTransform_add u v hx, laplaceSpaceTransform_rawPosCoordRL i hβ u hx,
      laplaceSpaceTransform_rawPosCoordRL i hβ v hx, mul_add]
  map_smul' c u := eq_of_laplaceSpaceTransform_eq fun x hx ↦ by
    rw [laplaceSpaceTransform_rawPosCoordRL i hβ (c • u) hx, RingHom.id_apply,
      laplaceSpaceTransform_smul, laplaceSpaceTransform_smul,
      laplaceSpaceTransform_rawPosCoordRL i hβ u hx, mul_left_comm]

/-- Single-coordinate Riemann–Liouville fractional integral operator along coordinate `i`. -/
noncomputable def coordOrthantRL {n : ℕ} (i : Fin n) (β : ℝ) :
    LaplaceSpace n →ₗ[ℝ] LaplaceSpace n := by
  classical exact if hβ : 0 < β then posCoordOrthantRL i hβ else if β = 0 then LinearMap.id else 0

/-- Orthant Laplace multiplier formula for `coordOrthantRL i β` when `0 ≤ β`. -/
theorem laplaceSpaceTransform_coordOrthantRL {n : ℕ} (i : Fin n) {β : ℝ} (hβ : 0 ≤ β)
    (u : LaplaceSpace n) {x : Fin n → ℝ} (hx : x ∈ posOrthant n) :
    laplaceSpaceTransform (coordOrthantRL i β u) x = (x i) ^ (-β) * laplaceSpaceTransform u x := by
  rcases eq_or_lt_of_le hβ with rfl | hβ_pos
  · simp [coordOrthantRL]
  · simp only [coordOrthantRL, hβ_pos, ↓reduceDIte]
    exact laplaceSpaceTransform_rawPosCoordRL i hβ_pos u hx

/-- At order `0`, `coordOrthantRL i 0` is the identity linear map on `LaplaceSpace n`. -/
@[simp] theorem coordOrthantRL_zero {n : ℕ} (i : Fin n) : coordOrthantRL i 0 = LinearMap.id := by
  simp [coordOrthantRL]

/-- Multidimensional unital Riemann–Liouville fractional integral operator $I^\alpha$. -/
noncomputable def orthantRLOp {n : ℕ} (α : Fin n → ℝ) : LaplaceSpace n →ₗ[ℝ] LaplaceSpace n :=
  ((List.finRange n).map fun i ↦ coordOrthantRL i (α i)).foldr LinearMap.comp LinearMap.id

private lemma laplaceSpaceTransform_foldr_coordOrthantRL {n : ℕ} {α : Fin n → ℝ}
    (hα : α ∈ nonnegOrthant n) (l : List (Fin n)) (u : LaplaceSpace n)
    {x : Fin n → ℝ} (hx : x ∈ posOrthant n) :
    laplaceSpaceTransform
        (((l.map fun i ↦ coordOrthantRL i (α i)).foldr LinearMap.comp LinearMap.id) u) x =
      (l.map fun i ↦ (x i) ^ (-α i)).prod * laplaceSpaceTransform u x := by
  induction l with
  | nil => simp
  | cons i _ ih =>
    simp only [List.map_cons, List.foldr_cons, LinearMap.comp_apply, List.prod_cons]
    rw [laplaceSpaceTransform_coordOrthantRL i (mem_nonnegOrthant_iff.mp hα i) _ hx, ih, mul_assoc]

/-- Orthant Laplace multiplier formula for `orthantRLOp α` (`α ∈ nonnegOrthant n`). -/
theorem laplaceSpaceTransform_orthantRLOp {n : ℕ} {α : Fin n → ℝ}
    (hα : α ∈ nonnegOrthant n) (u : LaplaceSpace n) {x : Fin n → ℝ} (hx : x ∈ posOrthant n) :
    laplaceSpaceTransform (orthantRLOp α u) x =
      (∏ i : Fin n, (x i) ^ (-α i)) * laplaceSpaceTransform u x := by
  rw [orthantRLOp, laplaceSpaceTransform_foldr_coordOrthantRL hα (List.finRange n) u hx,
    Fin.prod_univ_def]

/-- At the zero multi-order, `orthantRLOp 0` is the identity operator on `LaplaceSpace n`. -/
@[simp] theorem orthantRLOp_zero {n : ℕ} : orthantRLOp (0 : Fin n → ℝ) = LinearMap.id :=
  LinearMap.ext fun u ↦ eq_of_laplaceSpaceTransform_eq fun x hx ↦ by
    have h0 : (0 : Fin n → ℝ) ∈ nonnegOrthant n := mem_nonnegOrthant_iff.mpr fun _ ↦ le_rfl
    rw [laplaceSpaceTransform_orthantRLOp h0 u hx]; simp

/-- Multi-order semigroup law for `orthantRLOp` on `nonnegOrthant n`. -/
theorem orthantRLOp_add {n : ℕ} {α β : Fin n → ℝ}
    (hα : α ∈ nonnegOrthant n) (hβ : β ∈ nonnegOrthant n) :
    orthantRLOp (α + β) = (orthantRLOp α).comp (orthantRLOp β) := by
  have hαβ : α + β ∈ nonnegOrthant n := mem_nonnegOrthant_iff.mpr fun i ↦
    add_nonneg (mem_nonnegOrthant_iff.mp hα i) (mem_nonnegOrthant_iff.mp hβ i)
  refine LinearMap.ext fun u ↦ eq_of_laplaceSpaceTransform_eq fun x hx ↦ ?_
  rw [LinearMap.comp_apply, laplaceSpaceTransform_orthantRLOp hαβ u hx,
    laplaceSpaceTransform_orthantRLOp hα _ hx, laplaceSpaceTransform_orthantRLOp hβ u hx,
    ← mul_assoc, ← Finset.prod_mul_distrib]
  refine congrArg (· * _) (Finset.prod_congr rfl fun i _ ↦ ?_)
  simp only [Pi.add_apply, neg_add_rev]; rw [Real.rpow_add (mem_posOrthant_iff.mp hx i), mul_comm]

/-- For `α ∈ posOrthant n`, `orthantRLOp α` coincides with convolution with `rlKernelElem α hα`. -/
theorem orthantRLOp_eq_conv_of_mem_posOrthant {n : ℕ} {α : Fin n → ℝ} (hα : α ∈ posOrthant n) :
    orthantRLOp α = laplaceSpaceConv (rlKernelElem α hα) := by
  have hα_nn : α ∈ nonnegOrthant n :=
    mem_nonnegOrthant_iff.mpr fun i ↦ (mem_posOrthant_iff.mp hα i).le
  refine LinearMap.ext fun u ↦ eq_of_laplaceSpaceTransform_eq fun x hx ↦ ?_
  rw [laplaceSpaceTransform_orthantRLOp hα_nn u hx,
    laplaceSpaceTransform_laplaceSpaceConv _ u hx, laplaceSpaceTransform_rlKernelElem hα hx]

/-- `orthantRLOp (onesVec n) u` equals causal convolution with `laplaceConstOne n`. -/
theorem orthantRLOp_onesVec_eq_conv_one {n : ℕ} (u : LaplaceSpace n) :
    orthantRLOp (onesVec n) u = laplaceSpaceConv u (laplaceConstOne n) := by
  have h1 : onesVec n ∈ posOrthant n := mem_posOrthant_iff.mpr fun _ ↦ zero_lt_one
  rw [orthantRLOp_eq_conv_of_mem_posOrthant h1, laplaceSpaceConv_comm,
    laplaceConstOne_eq_rlKernelElem_onesVec]

/-- Injectivity of the multidimensional indefinite integral `orthantRLOp (onesVec n)`. -/
theorem orthantRLOp_onesVec_injective {n : ℕ} :
    Function.Injective (orthantRLOp (onesVec n) : LaplaceSpace n →ₗ[ℝ] LaplaceSpace n) := by
  intro u v huv; apply eq_of_laplaceSpaceTransform_eq fun x hx ↦ ?_
  have h1_nn : onesVec n ∈ nonnegOrthant n := mem_nonnegOrthant_iff.mpr fun _ ↦ zero_le_one
  have hlap := congrArg (fun w ↦ laplaceSpaceTransform w x) huv
  rw [laplaceSpaceTransform_orthantRLOp h1_nn u hx,
    laplaceSpaceTransform_orthantRLOp h1_nn v hx] at hlap
  exact mul_left_cancel₀ (Finset.prod_ne_zero_iff.mpr fun i _ ↦
    (Real.rpow_pos_of_pos (mem_posOrthant_iff.mp hx i) _).ne') hlap

/-- Characterization of when `laplaceSpaceConv K₀` coincides with `orthantRLOp α`. -/
@[simp] theorem laplaceSpaceConv_eq_orthantRLOp_iff {n : ℕ} {K₀ : LaplaceSpace n} {α : Fin n → ℝ}
    (hα : α ∈ posOrthant n) : laplaceSpaceConv K₀ = orthantRLOp α ↔ K₀ = rlKernelElem α hα := by
  refine ⟨fun h ↦ eq_of_laplaceSpaceTransform_eq fun x hx ↦ ?_, fun h ↦ ?_⟩
  · have h1 := congrArg (fun L : LaplaceSpace n →ₗ[ℝ] LaplaceSpace n ↦
      laplaceSpaceTransform (L (laplaceConstOne n)) x) h
    rw [orthantRLOp_eq_conv_of_mem_posOrthant hα, laplaceSpaceTransform_laplaceSpaceConv _ _ hx,
      laplaceSpaceTransform_laplaceSpaceConv _ _ hx] at h1
    exact mul_right_cancel₀ (laplaceSpaceTransform_laplaceConstOne_ne_zero hx) h1
  · rw [h, orthantRLOp_eq_conv_of_mem_posOrthant hα]

/-! ### 4. Local $\mathrm{L}^1((0, T))$ Seminorms and Local $\mathrm{L}^1$-Continuity -/

/-- Local $\mathrm{L}^1((0, T))$ seminorm $\int_{(0, T)} |u(s)|\,\mathrm{d}s$. -/
@[expose] noncomputable def laplaceL1Seminorm {n : ℕ} (T : Fin n → ℝ) (u : LaplaceSpace n) : ℝ :=
  ∫ s in openBox 0 T, |(u : (Fin n → ℝ) → ℝ) s|

/-- Definitional expansion of `laplaceL1Seminorm`. -/
theorem laplaceL1Seminorm_def {n : ℕ} (T : Fin n → ℝ) (u : LaplaceSpace n) :
    laplaceL1Seminorm T u = ∫ s in openBox 0 T, |(u : (Fin n → ℝ) → ℝ) s| := rfl

/-- Pointwise evaluation of `laplaceL1Seminorm`. -/
@[simp, grind =] theorem laplaceL1Seminorm_apply {n : ℕ} (T : Fin n → ℝ) (u : LaplaceSpace n) :
    laplaceL1Seminorm T u = ∫ s in openBox 0 T, |(u : (Fin n → ℝ) → ℝ) s| := rfl

/-- Nonnegativity of `laplaceL1Seminorm`. -/
theorem laplaceL1Seminorm_nonneg {n : ℕ} (T : Fin n → ℝ) (u : LaplaceSpace n) :
    0 ≤ laplaceL1Seminorm T u := integral_nonneg fun _ ↦ abs_nonneg _

/-- `laplaceL1Seminorm T 0` equals `0`. -/
theorem laplaceL1Seminorm_zero {n : ℕ} (T : Fin n → ℝ) :
    laplaceL1Seminorm T (0 : LaplaceSpace n) = 0 := by
  have hae : ((0 : LaplaceSpace n) : (Fin n → ℝ) → ℝ) =ᵐ[volume.restrict (openBox 0 T)] 0 :=
    ae_restrict_of_ae_restrict_of_subset (openBox_zero_subset_posOrthant T) AEEqFun.coeFn_zero
  exact integral_eq_zero_of_ae (hae.mono fun _ hs ↦ by dsimp only; rw [hs, Pi.zero_apply, abs_zero])

/-- Scalar homogeneity of `laplaceL1Seminorm`. -/
theorem laplaceL1Seminorm_smul {n : ℕ} (T : Fin n → ℝ) (c : ℝ) (u : LaplaceSpace n) :
    laplaceL1Seminorm T (c • u) = |c| * laplaceL1Seminorm T u := by
  rw [laplaceL1Seminorm_apply, laplaceL1Seminorm_apply, ← integral_const_mul]
  have hae : (((c • u : LaplaceSpace n) : (Fin n → ℝ) → ℝ)) =ᵐ[volume.restrict (openBox 0 T)]
      c • (u : (Fin n → ℝ) → ℝ) :=
    ae_restrict_of_ae_restrict_of_subset (openBox_zero_subset_posOrthant T)
      (AEEqFun.coeFn_smul c u.1)
  exact integral_congr_ae (hae.mono fun _ hs ↦ by
    dsimp only; rw [hs, Pi.smul_apply, smul_eq_mul, abs_mul])

/-- Symmetry `laplaceL1Seminorm T (-u) = laplaceL1Seminorm T u`. -/
theorem laplaceL1Seminorm_neg {n : ℕ} (T : Fin n → ℝ) (u : LaplaceSpace n) :
    laplaceL1Seminorm T (-u) = laplaceL1Seminorm T u := by
  rw [show -u = (-1 : ℝ) • u by simp, laplaceL1Seminorm_smul]; simp

/-- Triangle inequality for `laplaceL1Seminorm` when `T ∈ posOrthant n`. -/
theorem laplaceL1Seminorm_add_le {n : ℕ} {T : Fin n → ℝ} (hT : T ∈ posOrthant n)
    (u v : LaplaceSpace n) :
    laplaceL1Seminorm T (u + v) ≤ laplaceL1Seminorm T u + laplaceL1Seminorm T v := by
  rw [laplaceL1Seminorm_apply, laplaceL1Seminorm_apply, laplaceL1Seminorm_apply,
    ← integral_add (u.2.integrableOn_openBox hT).abs (v.2.integrableOn_openBox hT).abs]
  have hae : (((u + v : LaplaceSpace n) : (Fin n → ℝ) → ℝ)) =ᵐ[volume.restrict (openBox 0 T)]
      ((u : (Fin n → ℝ) → ℝ) + (v : (Fin n → ℝ) → ℝ)) :=
    ae_restrict_of_ae_restrict_of_subset (openBox_zero_subset_posOrthant T)
      (AEEqFun.coeFn_add u.1 v.1)
  refine integral_mono_ae ((u + v).2.integrableOn_openBox hT).abs
    ((u.2.integrableOn_openBox hT).abs.add (v.2.integrableOn_openBox hT).abs) ?_
  filter_upwards [hae] with s hs; rw [hs, Pi.add_apply]; exact abs_add_le _ _

/-- Young's $\mathrm{L}^1$ inequality for `laplaceSpaceConv` on `openBox 0 T`. -/
theorem laplaceL1Seminorm_laplaceSpaceConv_le {n : ℕ} {T : Fin n → ℝ} (hT : T ∈ posOrthant n)
    (u v : LaplaceSpace n) :
    laplaceL1Seminorm T (laplaceSpaceConv u v) ≤
      laplaceL1Seminorm T u * laplaceL1Seminorm T v := by
  rw [laplaceL1Seminorm_apply, laplaceL1Seminorm_apply, laplaceL1Seminorm_apply]
  have hae : ((laplaceSpaceConv u v : LaplaceSpace n) : (Fin n → ℝ) → ℝ) =ᵐ[
      volume.restrict (openBox 0 T)] boxConv 0 (u : (Fin n → ℝ) → ℝ) (v : (Fin n → ℝ) → ℝ) :=
    ae_restrict_of_ae_restrict_of_subset (openBox_zero_subset_posOrthant T)
      (coeFn_laplaceSpaceConv u v)
  rw [integral_congr_ae (hae.mono fun _ hs ↦ congrArg abs hs)]
  exact integral_abs_boxConv_zero_le (u.2.integrableOn_openBox hT) (v.2.integrableOn_openBox hT)

private lemma eq_zero_of_forall_laplaceL1Seminorm_eq_zero {n : ℕ} {w : LaplaceSpace n}
    (hw : ∀ T ∈ posOrthant n, laplaceL1Seminorm T w = 0) : w = 0 := by
  let B : ℕ → Set (Fin n → ℝ) := fun k ↦ openBox 0 (fun _ ↦ (k : ℝ) + 1)
  let fw : (Fin n → ℝ) → ℝ := (w : (Fin n → ℝ) → ℝ)
  have hcov : posOrthant n = ⋃ k : ℕ, B k := by
    ext s; simp only [mem_posOrthant_iff, mem_iUnion, B, mem_openBox_iff, Pi.zero_apply]
    refine ⟨fun hs ↦ ?_, fun ⟨_, hk⟩ i ↦ (hk i).1⟩
    obtain ⟨k, hk⟩ := exists_nat_gt (∑ i : Fin n, s i)
    refine ⟨k, fun i ↦ ⟨hs i, ?_⟩⟩
    have hle : s i ≤ ∑ j : Fin n, s j :=
      Finset.single_le_sum (fun j _ ↦ (hs j).le) (Finset.mem_univ i)
    linarith
  have hae_B : ∀ k : ℕ, fw =ᵐ[volume.restrict (B k)] 0 := fun k ↦ by
    have hTk : (fun _ : Fin n ↦ (k : ℝ) + 1) ∈ posOrthant n :=
      mem_posOrthant_iff.mpr fun _ ↦ by positivity
    exact ((integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall fun _ ↦ abs_nonneg _)
      (w.2.integrableOn_openBox hTk).abs).mp (hw _ hTk)).mono fun _ hs ↦ abs_eq_zero.mp hs
  have hae_union : fw =ᵐ[volume.restrict (⋃ k : ℕ, B k)] 0 := by
    change ∀ᵐ s ∂(volume.restrict (⋃ k : ℕ, B k)), fw s = 0
    rw [ae_restrict_iUnion_iff]; exact hae_B
  have hae : fw =ᵐ[volume.restrict (posOrthant n)] 0 := hcov ▸ hae_union
  exact Subtype.ext (AEEqFun.ext (hae.trans AEEqFun.coeFn_zero.symm))

/-- Local $\mathrm{L}^1$-continuity of a linear operator $L : \mathcal{L} \to \mathcal{L}$ on
every bounded box `(0, T)` (`T ∈ posOrthant n`). -/
@[expose] def IsLocallyL1Continuous {n : ℕ} (L : LaplaceSpace n →ₗ[ℝ] LaplaceSpace n) : Prop :=
  ∀ T ∈ posOrthant n, ∀ ε > 0, ∃ δ > 0, ∀ f₁ f₂ : LaplaceSpace n,
    laplaceL1Seminorm T (f₁ - f₂) < δ → laplaceL1Seminorm T (L f₁ - L f₂) < ε

/-- Definitional expansion of `IsLocallyL1Continuous`. -/
theorem isLocallyL1Continuous_def {n : ℕ} (L : LaplaceSpace n →ₗ[ℝ] LaplaceSpace n) :
    IsLocallyL1Continuous L = ∀ T ∈ posOrthant n, ∀ ε > 0, ∃ δ > 0, ∀ f₁ f₂ : LaplaceSpace n,
      laplaceL1Seminorm T (f₁ - f₂) < δ → laplaceL1Seminorm T (L f₁ - L f₂) < ε := rfl

/-- Unfolding characterization of `IsLocallyL1Continuous`. -/
@[simp, grind =] theorem isLocallyL1Continuous_iff {n : ℕ}
    {L : LaplaceSpace n →ₗ[ℝ] LaplaceSpace n} :
    IsLocallyL1Continuous L ↔ ∀ T ∈ posOrthant n, ∀ ε > 0, ∃ δ > 0, ∀ f₁ f₂ : LaplaceSpace n,
      laplaceL1Seminorm T (f₁ - f₂) < δ → laplaceL1Seminorm T (L f₁ - L f₂) < ε := Iff.rfl

/-- Equivalence between `IsLocallyL1Continuous L` and existence of a seminorm bound on `(0, T)`. -/
theorem isLocallyL1Continuous_iff_exists_bound {n : ℕ} {L : LaplaceSpace n →ₗ[ℝ] LaplaceSpace n} :
    IsLocallyL1Continuous L ↔ ∀ T ∈ posOrthant n, ∃ C ≥ 0, ∀ f : LaplaceSpace n,
      laplaceL1Seminorm T (L f) ≤ C * laplaceL1Seminorm T f := by
  refine ⟨fun hL T hT ↦ ?_, fun hbound T hT ε hε ↦ ?_⟩
  · obtain ⟨δ, hδ_pos, hδ⟩ := hL T hT 1 zero_lt_one
    refine ⟨2 / δ, by positivity, fun f ↦ ?_⟩
    rcases eq_or_lt_of_le (laplaceL1Seminorm_nonneg T f) with hNf | hNf
    · rw [← hNf, mul_zero]; by_contra hpos
      have hLf_pos : 0 < laplaceL1Seminorm T (L f) := not_le.mp hpos
      let c : ℝ := 2 / laplaceL1Seminorm T (L f)
      have hc_pos : 0 < c := div_pos zero_lt_two hLf_pos
      have hlt := hδ (c • f) 0 (by rw [sub_zero, laplaceL1Seminorm_smul, ← hNf, mul_zero]; linarith)
      rw [map_zero, sub_zero, LinearMap.map_smul, laplaceL1Seminorm_smul, abs_of_pos hc_pos,
        div_mul_cancel₀ 2 hLf_pos.ne'] at hlt; linarith
    · let c : ℝ := (δ / 2) / laplaceL1Seminorm T f
      have hc_pos : 0 < c := div_pos (half_pos hδ_pos) hNf
      have hlt := hδ (c • f) 0 (by
        rw [sub_zero, laplaceL1Seminorm_smul, abs_of_pos hc_pos, div_mul_cancel₀ _ hNf.ne']
        linarith)
      rw [map_zero, sub_zero, LinearMap.map_smul, laplaceL1Seminorm_smul, abs_of_pos hc_pos] at hlt
      have hmul := mul_le_mul_of_nonneg_left hlt.le (inv_pos.mpr hc_pos).le
      rw [inv_mul_cancel_left₀ hc_pos.ne', mul_one] at hmul
      exact hmul.trans_eq (by dsimp only [c]; field_simp [hδ_pos.ne', hNf.ne'])
  · obtain ⟨C, hC_nn, hC⟩ := hbound T hT
    have hC1 : 0 < C + 1 := by linarith
    refine ⟨ε / (C + 1), div_pos hε hC1, fun f₁ f₂ hsub ↦ ?_⟩; rw [← map_sub]
    exact ((hC (f₁ - f₂)).trans (mul_le_mul_of_nonneg_right (by linarith)
      (laplaceL1Seminorm_nonneg T _))).trans_lt
        ((mul_lt_mul_of_pos_left hsub hC1).trans_eq (mul_div_cancel₀ ε hC1.ne'))

private lemma isLocallyL1Continuous_id {n : ℕ} :
    IsLocallyL1Continuous (LinearMap.id : LaplaceSpace n →ₗ[ℝ] LaplaceSpace n) :=
  isLocallyL1Continuous_iff_exists_bound.mpr fun _ _ ↦ ⟨1, zero_le_one, fun _ ↦ by simp⟩
private lemma IsLocallyL1Continuous.comp {n : ℕ} {L₁ L₂ : LaplaceSpace n →ₗ[ℝ] LaplaceSpace n}
    (h₁ : IsLocallyL1Continuous L₁) (h₂ : IsLocallyL1Continuous L₂) :
    IsLocallyL1Continuous (L₁.comp L₂) := by
  rw [isLocallyL1Continuous_iff_exists_bound] at h₁ h₂ ⊢
  intro T hT; obtain ⟨C₁, hC₁_nn, hC₁⟩ := h₁ T hT; obtain ⟨C₂, hC₂_nn, hC₂⟩ := h₂ T hT
  exact ⟨C₁ * C₂, mul_nonneg hC₁_nn hC₂_nn, fun f ↦ by
    rw [LinearMap.comp_apply, mul_assoc]
    exact (hC₁ (L₂ f)).trans (mul_le_mul_of_nonneg_left (hC₂ f) hC₁_nn)⟩
private lemma isLocallyL1Continuous_coordOrthantRL {n : ℕ} (i : Fin n) {β : ℝ} (hβ : 0 ≤ β) :
    IsLocallyL1Continuous (coordOrthantRL i β) := by
  rcases eq_or_lt_of_le hβ with rfl | hβ_pos
  · rw [coordOrthantRL_zero]; exact isLocallyL1Continuous_id
  · rw [isLocallyL1Continuous_iff_exists_bound]; intro T hT
    have hTi : 0 < T i := mem_posOrthant_iff.mp hT i
    have he := measurableEmbedding_coordEmbed i
    let νT : Measure (Fin n → ℝ) := Measure.map (coordEmbed i) (volume.restrict (Ioo 0 (T i)))
    let FKT : (Fin n → ℝ) → ℝ := fun s ↦ |(s i) ^ (β - 1) / Real.Gamma β|
    have hFKT : Integrable FKT νT := by
      rw [he.integrable_map_iff]
      have h0 : IntervalIntegrable (fun u : ℝ ↦ u ^ (β - 1)) volume 0 (T i) :=
        intervalIntegral.intervalIntegrable_rpow' (by linarith)
      exact (((intervalIntegrable_iff_integrableOn_Ioo_of_le hTi.le).mp h0).div_const
        (Real.Gamma β)).abs.congr (Eventually.of_forall fun u ↦ by simp [FKT, coordEmbed])
    refine ⟨∫ s, FKT s ∂νT, integral_nonneg fun _ ↦ abs_nonneg _, fun u ↦ ?_⟩
    let FfT : (Fin n → ℝ) → ℝ := (openBox 0 T).indicator fun s ↦ |(u : (Fin n → ℝ) → ℝ) s|
    have hFfT : Integrable FfT volume :=
      (integrable_indicator_iff (measurableSet_openBox 0 T)).mpr (u.2.integrableOn_openBox hT).abs
    have hconv : Integrable (FKT ⋆[ContinuousLinearMap.mul ℝ ℝ, νT] FfT) volume :=
      (hFKT.convolution_integrand (ContinuousLinearMap.mul ℝ ℝ) hFfT).integral_prod_left
    have hconv_nn : ∀ t, 0 ≤ (FKT ⋆[ContinuousLinearMap.mul ℝ ℝ, νT] FfT) t := fun t ↦ by
      rw [convolution_def]
      exact integral_nonneg fun _ ↦
        mul_nonneg (abs_nonneg _) (indicator_nonneg (fun _ _ ↦ abs_nonneg _) _)
    have hcoord_eq : coordOrthantRL i β u = rawPosCoordRL i hβ_pos u := by
      simp only [coordOrthantRL, hβ_pos, ↓reduceDIte]; rfl
    have hae : ((coordOrthantRL i β u : LaplaceSpace n) : (Fin n → ℝ) → ℝ) =ᵐ[
        volume.restrict (openBox 0 T)] posCoordRLFun i β (u : (Fin n → ℝ) → ℝ) := by
      rw [hcoord_eq]
      exact ae_restrict_of_ae_restrict_of_subset (openBox_zero_subset_posOrthant T)
        (coeFn_mkLaplaceSpace _ _)
    have hpt : ∀ t ∈ openBox 0 T, |posCoordRLFun i β (u : (Fin n → ℝ) → ℝ) t| ≤
        (FKT ⋆[ContinuousLinearMap.mul ℝ ℝ, νT] FfT) t := fun t ht ↦ by
      rw [posCoordRLFun, ← Real.norm_eq_abs, convolution_def, he.integral_map]
      refine (norm_integral_le_integral_norm _).trans_eq ?_
      rw [← integral_indicator measurableSet_Ioo, ← integral_indicator measurableSet_Ioo]
      congr 1 with w; by_cases hw : w ∈ Ioo 0 (t i)
      · have hwT : w ∈ Ioo 0 (T i) := ⟨hw.1, hw.2.trans (mem_openBox_iff.mp ht i).2⟩
        have hupdT : Function.update t i (t i - w) ∈ openBox 0 T := mem_openBox_iff.mpr fun j ↦ by
          by_cases hj : j = i
          · subst hj; simp only [Pi.zero_apply, Function.update_self]
            exact ⟨sub_pos.mpr hw.2, (sub_lt_self (t j) hw.1).trans (mem_openBox_iff.mp ht j).2⟩
          · simpa [hj] using mem_openBox_iff.mp ht j
        rw [indicator_of_mem hw, indicator_of_mem hwT, sub_coordEmbed_eq_update]
        simp [FKT, FfT, coordEmbed, indicator_of_mem hupdT, abs_div]
      · rw [indicator_of_notMem hw]; by_cases hwT : w ∈ Ioo 0 (T i)
        · rw [indicator_of_mem hwT, sub_coordEmbed_eq_update]
          have hnot : Function.update t i (t i - w) ∉ openBox 0 T := fun hm ↦ by
            have hle : t i ≤ w := not_lt.mp fun hlt ↦ hw ⟨hwT.1, hlt⟩
            have hi := (mem_openBox_iff.mp hm i).1
            simp only [Pi.zero_apply, Function.update_self] at hi; linarith
          simp [FfT, indicator_of_notMem hnot]
        · simp [indicator_of_notMem hwT]
    have hint_lhs : IntegrableOn
        (fun t ↦ |posCoordRLFun i β (u : (Fin n → ℝ) → ℝ) t|) (openBox 0 T) volume :=
      ((coordOrthantRL i β u).2.integrableOn_openBox hT).abs.congr
        (hae.mono fun _ hs ↦ congrArg abs hs)
    calc laplaceL1Seminorm T (coordOrthantRL i β u)
        = ∫ t in openBox 0 T, |posCoordRLFun i β (u : (Fin n → ℝ) → ℝ) t| :=
          integral_congr_ae (hae.mono fun _ hs ↦ congrArg abs hs)
      _ ≤ ∫ t in openBox 0 T, (FKT ⋆[ContinuousLinearMap.mul ℝ ℝ, νT] FfT) t :=
          setIntegral_mono_on hint_lhs hconv.integrableOn (measurableSet_openBox 0 T) hpt
      _ ≤ ∫ t, (FKT ⋆[ContinuousLinearMap.mul ℝ ℝ, νT] FfT) t :=
          setIntegral_le_integral hconv (Eventually.of_forall hconv_nn)
      _ = (∫ s, FKT s ∂νT) * (∫ s, FfT s) := by
          simpa using integral_convolution (ContinuousLinearMap.mul ℝ ℝ) hFKT hFfT
      _ = (∫ s, FKT s ∂νT) * laplaceL1Seminorm T u := by
          rw [integral_indicator (measurableSet_openBox 0 T), laplaceL1Seminorm_apply]

/-- `orthantRLOp α` is locally $\mathrm{L}^1$-continuous for every $\alpha \in [0, \infty)^n$. -/
theorem isLocallyL1Continuous_orthantRLOp {n : ℕ} {α : Fin n → ℝ} (hα : α ∈ nonnegOrthant n) :
    IsLocallyL1Continuous (orthantRLOp α) := by
  rw [orthantRLOp]
  have hlist : ∀ l : List (Fin n), IsLocallyL1Continuous
      ((l.map fun i ↦ coordOrthantRL i (α i)).foldr LinearMap.comp LinearMap.id) := fun l ↦ by
    induction l with
    | nil => exact isLocallyL1Continuous_id
    | cons i _ ih =>
      exact (isLocallyL1Continuous_coordOrthantRL i (mem_nonnegOrthant_iff.mp hα i)).comp ih
  exact hlist (List.finRange n)

/-! ### 5. Characterization of Convolution Operators on $\mathcal{L}((0, \infty)^n)$ -/

/-- Equivalence between single-point continuity of $\alpha \mapsto \widehat{K_\alpha}(x)$ and of
$\alpha \mapsto \widehat{(K_\alpha *_0 f)}(x)$ for all $f \in \mathcal{L}$ and $x > 0$. -/
theorem orthant_exists_continuousWithinAt_kernel_iff {n : ℕ} (K : (Fin n → ℝ) → LaplaceSpace n) :
    (∀ x ∈ posOrthant n, ∃ α₀ ∈ posOrthant n,
      ContinuousWithinAt (fun α ↦ laplaceSpaceTransform (K α) x) (posOrthant n) α₀) ↔
    (∀ f : LaplaceSpace n, ∀ x ∈ posOrthant n, ∃ α₀ ∈ posOrthant n,
      ContinuousWithinAt (fun α ↦ laplaceSpaceTransform (laplaceSpaceConv (K α) f) x)
        (posOrthant n) α₀) := by
  refine ⟨fun hK f x hx ↦ ?_, fun hJ x hx ↦ ?_⟩
  · obtain ⟨α₀, hα₀, hcont⟩ := hK x hx
    exact ⟨α₀, hα₀, (hcont.mul continuousWithinAt_const).congr
      (fun α _ ↦ laplaceSpaceTransform_laplaceSpaceConv (K α) f hx)
      (laplaceSpaceTransform_laplaceSpaceConv (K α₀) f hx)⟩
  · obtain ⟨α₀, hα₀, hcont⟩ := hJ (laplaceConstOne n) x hx
    have hc_ne := laplaceSpaceTransform_laplaceConstOne_ne_zero hx
    have hsimp : ∀ α, laplaceSpaceTransform (K α) x =
        laplaceSpaceTransform (laplaceSpaceConv (K α) (laplaceConstOne n)) x *
          (laplaceSpaceTransform (laplaceConstOne n) x)⁻¹ := fun α ↦ by
      rw [laplaceSpaceTransform_laplaceSpaceConv _ _ hx, mul_inv_cancel_right₀ hc_ne]
    exact ⟨α₀, hα₀, (hcont.mul continuousWithinAt_const).congr (fun α _ ↦ hsimp α) (hsimp α₀)⟩

private lemma nhdsWithin_stdBasisVec_slice_neBot {n : ℕ} (i : Fin n) :
    (𝓝[{α ∈ posOrthant n | α i = 1}] (stdBasisVec i)).NeBot := by
  let seq : ℕ → Fin n → ℝ := fun k ↦ Function.update (fun _ ↦ 1 / ((k : ℝ) + 1)) i 1
  have hmem : ∀ k : ℕ, seq k ∈ {α ∈ posOrthant n | α i = 1} := fun k ↦ by
    refine ⟨mem_posOrthant_iff.mpr fun j ↦ ?_, by simp [seq]⟩; by_cases hj : j = i
    · subst hj; simp [seq]
    · simp only [seq, Function.update_of_ne hj]; positivity
  have htend_nhds : Tendsto seq atTop (𝓝 (stdBasisVec i)) := by
    rw [tendsto_pi_nhds]; intro j; by_cases hj : j = i
    · subst hj; simp [seq]
    · simp only [seq, Function.update_of_ne hj, stdBasisVec_apply, hj, ↓reduceIte]
      exact tendsto_one_div_add_atTop_nhds_zero_nat
  exact (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within seq htend_nhds
    (Eventually.of_forall hmem)).neBot
private lemma multiplicative_cauchy_posOrthant {n : ℕ} {R : (Fin n → ℝ) → ℝ}
    (hne : ∃ γ ∈ posOrthant n, R γ ≠ 0)
    (hmul : ∀ α ∈ posOrthant n, ∀ β ∈ posOrthant n, R (α + β) = R α * R β)
    (hcont : ∃ α₀ ∈ posOrthant n, ContinuousWithinAt R (posOrthant n) α₀) :
    ∃ d : Fin n → ℝ, ∀ α ∈ posOrthant n, R α = Real.exp (∑ j, d j * α j) := by
  obtain ⟨γ, hγ_pos, hRγ_ne⟩ := hne
  have h_nat_pow : ∀ {u : Fin n → ℝ}, u ∈ posOrthant n → ∀ m : ℕ, 1 ≤ m →
      R ((m : ℝ) • u) = (R u) ^ m := fun {u} hu m hm ↦ by
    induction m, hm using Nat.le_induction with
    | base => simp
    | succ k _ ih =>
      have hk_pos : (k : ℝ) • u ∈ posOrthant n := mem_posOrthant_iff.mpr fun j ↦
        mul_pos (Nat.cast_pos.mpr (by omega)) (mem_posOrthant_iff.mp hu j)
      rw [show ((k + 1 : ℕ) : ℝ) • u = (k : ℝ) • u + u by
        rw [Nat.cast_add, Nat.cast_one, add_smul, one_smul], hmul _ hk_pos _ hu, ih, pow_succ]
  have hR_ne : ∀ α ∈ posOrthant n, R α ≠ 0 := fun α hα hRα0 ↦ by
    obtain ⟨k₀, hk₀⟩ := exists_nat_gt (∑ j : Fin n, α j / γ j)
    let m : ℕ := k₀ + 1
    have hm_pos : (0 : ℝ) < m := by positivity
    let u : Fin n → ℝ := (1 / (m : ℝ)) • α
    have hu_pos : u ∈ posOrthant n := mem_posOrthant_iff.mpr fun j ↦
      mul_pos (one_div_pos.mpr hm_pos) (mem_posOrthant_iff.mp hα j)
    have hRu0 : R u = 0 := eq_zero_of_pow_eq_zero (by
      rw [← h_nat_pow hu_pos m (by omega),
        show (m : ℝ) • u = α by ext j; dsimp [u]; field_simp [hm_pos.ne'], hRα0])
    have hdiff_pos : γ - u ∈ posOrthant n := mem_posOrthant_iff.mpr fun j ↦ sub_pos.mpr <| by
      have hγj : 0 < γ j := mem_posOrthant_iff.mp hγ_pos j
      have hsum_ge : α j / γ j ≤ ∑ l : Fin n, α l / γ l :=
        Finset.single_le_sum (f := fun l ↦ α l / γ l)
          (fun l _ ↦ div_nonneg (mem_posOrthant_iff.mp hα l).le
            (mem_posOrthant_iff.mp hγ_pos l).le) (Finset.mem_univ j)
      have hmul_lt : α j < (m : ℝ) * γ j := (div_lt_iff₀ hγj).mp
        ((hsum_ge.trans_lt hk₀).trans (by exact_mod_cast Nat.lt_succ_self k₀))
      dsimp only [u, Pi.smul_apply, smul_eq_mul]; rw [one_div_mul_eq_div, div_lt_iff₀ hm_pos]
      linarith
    exact hRγ_ne (by rw [← add_sub_cancel u γ, hmul _ hu_pos _ hdiff_pos, hRu0, zero_mul])
  have hR_pos : ∀ α ∈ posOrthant n, 0 < R α := fun α hα ↦ by
    let u : Fin n → ℝ := (1 / (2 : ℝ)) • α
    have hu_pos : u ∈ posOrthant n := mem_posOrthant_iff.mpr fun j ↦ by
      dsimp [u]; linarith [mem_posOrthant_iff.mp hα j]
    rw [← show u + u = α by ext j; dsimp [u]; ring, hmul _ hu_pos _ hu_pos, ← sq]
    exact sq_pos_of_ne_zero (hR_ne u hu_pos)
  obtain ⟨α₀, hα₀, hcont₀⟩ := hcont
  let h : (Fin n → ℝ) → ℝ := fun α ↦ Real.log (R α)
  have hh_add : ∀ α ∈ posOrthant n, ∀ β ∈ posOrthant n, h (α + β) = h α + h β := fun α hα β hβ ↦ by
    dsimp only [h]; rw [hmul α hα β hβ, Real.log_mul (hR_pos α hα).ne' (hR_pos β hβ).ne']
  obtain ⟨d, hd⟩ := exists_eq_sum_mul_of_cauchy_posOrthant hh_add
    ⟨α₀, hα₀, (Real.continuousAt_log (hR_pos α₀ hα₀).ne').comp_continuousWithinAt hcont₀⟩
  exact ⟨d, fun α hα ↦ by rw [← Real.exp_log (hR_pos α hα)]; exact congrArg Real.exp (hd α hα)⟩
private lemma exp_sum_neg_log_mul_eq_prod_rpow {n : ℕ} {x : Fin n → ℝ} (hx : x ∈ posOrthant n)
    (α : Fin n → ℝ) :
    Real.exp (∑ j : Fin n, (-Real.log (x j)) * α j) = ∏ j : Fin n, (x j) ^ (-α j) := by
  rw [Real.exp_sum]; refine Finset.prod_congr rfl fun j _ ↦ ?_
  rw [Real.rpow_def_of_pos (mem_posOrthant_iff.mp hx j)]; congr 1; ring
private lemma kernel_transform_mul_of_index_law {n : ℕ} (K : (Fin n → ℝ) → LaplaceSpace n)
    (hidx : ∀ α ∈ posOrthant n, ∀ β ∈ posOrthant n,
      laplaceSpaceConv (K (α + β)) = (laplaceSpaceConv (K α)).comp (laplaceSpaceConv (K β)))
    {x : Fin n → ℝ} (hx : x ∈ posOrthant n) {α β : Fin n → ℝ}
    (hα : α ∈ posOrthant n) (hβ : β ∈ posOrthant n) :
    laplaceSpaceTransform (K (α + β)) x =
      laplaceSpaceTransform (K α) x * laplaceSpaceTransform (K β) x := by
  have h1 := congrArg (fun L : LaplaceSpace n →ₗ[ℝ] LaplaceSpace n ↦
    laplaceSpaceTransform (L (laplaceConstOne n)) x) (hidx α hα β hβ)
  rw [LinearMap.comp_apply, laplaceSpaceTransform_laplaceSpaceConv _ _ hx,
    laplaceSpaceTransform_laplaceSpaceConv _ _ hx,
    laplaceSpaceTransform_laplaceSpaceConv _ _ hx, ← mul_assoc] at h1
  exact mul_right_cancel₀ (laplaceSpaceTransform_laplaceConstOne_ne_zero hx) h1
private lemma conv_and_ker_of_laplace_eq {n : ℕ} {K : (Fin n → ℝ) → LaplaceSpace n}
    (htransf : ∀ x ∈ posOrthant n, ∀ α ∈ posOrthant n,
      laplaceSpaceTransform (K α) x = ∏ j : Fin n, (x j) ^ (-α j)) :
    (∀ α ∈ posOrthant n, laplaceSpaceConv (K α) = orthantRLOp α) ∧
      ∀ α (hα : α ∈ posOrthant n), K α = rlKernelElem α hα := by
  have hker : ∀ α (hα : α ∈ posOrthant n), K α = rlKernelElem α hα := fun α hα ↦
    eq_of_laplaceSpaceTransform_eq fun x hx ↦ by
      rw [htransf x hx α hα, laplaceSpaceTransform_rlKernelElem hα hx]
  exact ⟨fun α hα ↦ (laplaceSpaceConv_eq_orthantRLOp_iff hα).mpr (hker α hα), hker⟩

/-- **Theorem 5.1**: characterization of the multidimensional Riemann–Liouville
integral among causal convolution operators on `LaplaceSpace n` via coordinate-slice Laplace
limits (`1 ≤ n`). -/
theorem orthant_convolution_rl_characterization_v1 {n : ℕ} (hn : 1 ≤ n)
    (K : (Fin n → ℝ) → LaplaceSpace n)
    (hid : ∀ i : Fin n, ∀ x ∈ posOrthant n,
      Tendsto (fun α ↦ laplaceSpaceTransform (K α) x)
        (𝓝[{α ∈ posOrthant n | α i = 1}] (stdBasisVec i)) (𝓝 (1 / x i)))
    (hidx : ∀ α ∈ posOrthant n, ∀ β ∈ posOrthant n,
      laplaceSpaceConv (K (α + β)) = (laplaceSpaceConv (K α)).comp (laplaceSpaceConv (K β)))
    (hcont : ∀ x ∈ posOrthant n, ∃ α₀ ∈ posOrthant n,
      ContinuousWithinAt (fun α ↦ laplaceSpaceTransform (K α) x) (posOrthant n) α₀) :
    (∀ α ∈ posOrthant n, laplaceSpaceConv (K α) = orthantRLOp α) ∧
      ∀ α (hα : α ∈ posOrthant n), K α = rlKernelElem α hα := by
  refine conv_and_ker_of_laplace_eq fun x hx ↦ ?_
  let R : (Fin n → ℝ) → ℝ := fun α ↦ laplaceSpaceTransform (K α) x
  let i₀ : Fin n := ⟨0, by omega⟩
  have hneBot₀ := nhdsWithin_stdBasisVec_slice_neBot i₀
  have hev_pos : ∀ᶠ α in 𝓝[{α ∈ posOrthant n | α i₀ = 1}] (stdBasisVec i₀),
      α ∈ posOrthant n ∧ 0 < R α := by
    filter_upwards [self_mem_nhdsWithin,
      (hid i₀ x hx).eventually (Ioi_mem_nhds (one_div_pos.mpr (mem_posOrthant_iff.mp hx i₀)))]
      with α hα hR using ⟨hα.1, hR⟩
  obtain ⟨γ, hγ_pos, hRγ_pos⟩ := hev_pos.exists
  obtain ⟨d, hd⟩ := multiplicative_cauchy_posOrthant ⟨γ, hγ_pos, hRγ_pos.ne'⟩
    (fun α hα β hβ ↦ kernel_transform_mul_of_index_law K hidx hx hα hβ) (hcont x hx)
  have hd_val : ∀ i : Fin n, d i = -Real.log (x i) := fun i ↦ by
    have hneBot := nhdsWithin_stdBasisVec_slice_neBot i
    have hcont_exp : Continuous (fun α : Fin n → ℝ ↦ Real.exp (∑ j, d j * α j)) := by fun_prop
    have htend_exp : Tendsto (fun α : Fin n → ℝ ↦ Real.exp (∑ j, d j * α j))
        (𝓝[{α ∈ posOrthant n | α i = 1}] (stdBasisVec i)) (𝓝 (Real.exp (d i))) := by
      have hval : Real.exp (∑ j : Fin n, d j * stdBasisVec i j) = Real.exp (d i) := by
        simp [stdBasisVec_apply]
      exact hval ▸ hcont_exp.continuousAt.continuousWithinAt.tendsto
    have hev_eq : (fun α ↦ Real.exp (∑ j, d j * α j)) =ᶠ[
        𝓝[{α ∈ posOrthant n | α i = 1}] (stdBasisVec i)] R := by
      filter_upwards [self_mem_nhdsWithin] with α hα using (hd α hα.1).symm
    have hlog := congrArg Real.log (tendsto_nhds_unique (htend_exp.congr' hev_eq) (hid i x hx))
    rwa [Real.log_exp, one_div, Real.log_inv] at hlog
  intro α hα; change R α = _
  rw [hd α hα, show (∑ j : Fin n, d j * α j) = ∑ j : Fin n, (-Real.log (x j)) * α j from
    Finset.sum_congr rfl fun j _ ↦ by rw [hd_val j], exp_sum_neg_log_mul_eq_prod_rpow hx α]

/-- **Theorem 5.2**: characterization of the multidimensional Riemann–Liouville
integral among causal convolution operators on `LaplaceSpace n` via agreement at `n` linearly
independent positive multi-orders. -/
theorem orthant_convolution_rl_characterization_v2 {n : ℕ} (hn : 1 ≤ n)
    (K : (Fin n → ℝ) → LaplaceSpace n) {v : Fin n → Fin n → ℝ} (hli : LinearIndependent ℝ v)
    (hv_pos : ∀ j : Fin n, v j ∈ posOrthant n)
    (hid : ∀ j : Fin n, K (v j) = rlKernelElem (v j) (hv_pos j))
    (hidx : ∀ α ∈ posOrthant n, ∀ β ∈ posOrthant n,
      laplaceSpaceConv (K (α + β)) = (laplaceSpaceConv (K α)).comp (laplaceSpaceConv (K β)))
    (hcont : ∀ x ∈ posOrthant n, ∃ α₀ ∈ posOrthant n,
      ContinuousWithinAt (fun α ↦ laplaceSpaceTransform (K α) x) (posOrthant n) α₀) :
    (∀ α ∈ posOrthant n, laplaceSpaceConv (K α) = orthantRLOp α) ∧
      ∀ α (hα : α ∈ posOrthant n), K α = rlKernelElem α hα := by
  refine conv_and_ker_of_laplace_eq fun x hx ↦ ?_
  have _ : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have hspan_top : Submodule.span ℝ (Set.range v) = ⊤ :=
    hli.span_eq_top_of_card_eq_finrank (by simp)
  let R : (Fin n → ℝ) → ℝ := fun α ↦ laplaceSpaceTransform (K α) x
  let j₀ : Fin n := ⟨0, by omega⟩
  have hRv₀ : R (v j₀) ≠ 0 := by
    dsimp only [R]; rw [hid j₀, laplaceSpaceTransform_rlKernelElem (hv_pos j₀) hx]
    exact Finset.prod_ne_zero_iff.mpr fun k _ ↦
      (Real.rpow_pos_of_pos (mem_posOrthant_iff.mp hx k) _).ne'
  obtain ⟨d, hd⟩ := multiplicative_cauchy_posOrthant ⟨v j₀, hv_pos j₀, hRv₀⟩
    (fun α hα β hβ ↦ kernel_transform_mul_of_index_law K hidx hx hα hβ) (hcont x hx)
  let φ : (Fin n → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun w ↦ ∑ k : Fin n, (d k - (-Real.log (x k))) * w k
      map_add' := fun _ _ ↦ by
        rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by simp [mul_add]
      map_smul' := fun _ _ ↦ by
        simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring }
  have hφ_v : ∀ j : Fin n, φ (v j) = 0 := fun j ↦ by
    have h1 : Real.exp (∑ k : Fin n, d k * v j k) =
        Real.exp (∑ k : Fin n, (-Real.log (x k)) * v j k) := by
      rw [← hd (v j) (hv_pos j), exp_sum_neg_log_mul_eq_prod_rpow hx (v j)]
      dsimp only [R]; rw [hid j, laplaceSpaceTransform_rlKernelElem (hv_pos j) hx]
    have hlin := Real.exp_injective h1
    change (∑ k : Fin n, (d k - (-Real.log (x k))) * v j k) = 0
    rw [show (∑ k : Fin n, (d k - (-Real.log (x k))) * v j k) =
      (∑ k : Fin n, d k * v j k) - ∑ k : Fin n, (-Real.log (x k)) * v j k by
        rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring, hlin, sub_self]
  have hker_top : LinearMap.ker φ = ⊤ := by
    rw [eq_top_iff, ← hspan_top, Submodule.span_le]; rintro _ ⟨j, rfl⟩
    exact LinearMap.mem_ker.mpr (hφ_v j)
  intro α hα
  have hφ_α : φ α = 0 := LinearMap.mem_ker.mp (hker_top ▸ Submodule.mem_top)
  have hsum_eq : (∑ k : Fin n, d k * α k) = ∑ k : Fin n, (-Real.log (x k)) * α k := by
    have hsub : φ α = (∑ k : Fin n, d k * α k) - ∑ k : Fin n, (-Real.log (x k)) * α k := by
      dsimp only [φ, LinearMap.coe_mk, AddHom.coe_mk]
      rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    linarith
  change R α = _; rw [hd α hα, hsum_eq, exp_sum_neg_log_mul_eq_prod_rpow hx α]

/-! ### 6. General Non-Convolution Characterization on $\mathcal{L}((0, \infty)^n)$ -/

private lemma operator_eq_orthantRLOp_nat_add_one {n : ℕ} (hn : 1 ≤ n)
    {J : (Fin n → ℝ) → LaplaceSpace n →ₗ[ℝ] LaplaceSpace n}
    (hid : ∀ i : Fin n, J (stdBasisVec i) = orthantRLOp (stdBasisVec i))
    (hidx : ∀ α ∈ nonnegOrthant n, ∀ β ∈ nonnegOrthant n, J (α + β) = (J α).comp (J β))
    (m : Fin n → ℕ) : J (fun i ↦ (m i : ℝ) + 1) = orthantRLOp (fun i ↦ (m i : ℝ) + 1) := by
  have he_nn : ∀ i : Fin n, stdBasisVec i ∈ nonnegOrthant n := fun i j ↦ by
    by_cases hj : j = i <;> simp [hj]
  have hsingle : ∀ (i : Fin n) (k : ℕ), 1 ≤ k →
      J ((k : ℝ) • stdBasisVec i) = orthantRLOp ((k : ℝ) • stdBasisVec i) := fun i k hk ↦ by
    induction k, hk using Nat.le_induction with
    | base => simpa using hid i
    | succ r _ ih =>
      have hr_nn : (r : ℝ) • stdBasisVec i ∈ nonnegOrthant n := mem_nonnegOrthant_iff.mpr fun j ↦
        mul_nonneg (Nat.cast_nonneg r) (mem_nonnegOrthant_iff.mp (he_nn i) j)
      rw [show ((r + 1 : ℕ) : ℝ) • stdBasisVec i = (r : ℝ) • stdBasisVec i + stdBasisVec i by
        rw [Nat.cast_add, Nat.cast_one, add_smul, one_smul],
        hidx _ hr_nn _ (he_nn i), ih, hid i, orthantRLOp_add hr_nn (he_nn i)]
  have hfinset : ∀ (s : Finset (Fin n)), s.Nonempty →
      J (∑ i ∈ s, ((m i + 1 : ℕ) : ℝ) • stdBasisVec i) =
        orthantRLOp (∑ i ∈ s, ((m i + 1 : ℕ) : ℝ) • stdBasisVec i) := fun s hs ↦ by
    induction hs using Finset.Nonempty.cons_induction with
    | singleton i => simpa using hsingle i (m i + 1) (by omega)
    | cons i s _ _ ih =>
      have h1_nn : ((m i + 1 : ℕ) : ℝ) • stdBasisVec i ∈ nonnegOrthant n :=
        mem_nonnegOrthant_iff.mpr fun j ↦
          mul_nonneg (Nat.cast_nonneg _) (mem_nonnegOrthant_iff.mp (he_nn i) j)
      have hs_nn : (∑ l ∈ s, ((m l + 1 : ℕ) : ℝ) • stdBasisVec l) ∈ nonnegOrthant n :=
        mem_nonnegOrthant_iff.mpr fun j ↦ by
          rw [Finset.sum_apply]; exact Finset.sum_nonneg fun l _ ↦
            mul_nonneg (Nat.cast_nonneg _) (mem_nonnegOrthant_iff.mp (he_nn l) j)
      rw [Finset.sum_cons, hidx _ h1_nn _ hs_nn, hsingle i (m i + 1) (by omega), ih,
        orthantRLOp_add h1_nn hs_nn]
  have hsum_eq : (∑ i : Fin n, ((m i + 1 : ℕ) : ℝ) • stdBasisVec i) = fun i ↦ (m i : ℝ) + 1 := by
    ext j; simp [Finset.sum_apply, stdBasisVec_apply]
  exact hsum_eq ▸ hfinset Finset.univ ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
private lemma exists_commuting_poly_approx {n : ℕ} (hn : 1 ≤ n)
    {J : (Fin n → ℝ) → LaplaceSpace n →ₗ[ℝ] LaplaceSpace n}
    (hid : ∀ i : Fin n, J (stdBasisVec i) = orthantRLOp (stdBasisVec i))
    (hidx : ∀ α ∈ nonnegOrthant n, ∀ β ∈ nonnegOrthant n, J (α + β) = (J α).comp (J β))
    {α : Fin n → ℝ} (hα : α ∈ nonnegOrthant n)
    (h : LaplaceSpace n) {T : Fin n → ℝ} (hT : T ∈ posOrthant n) {δ : ℝ} (hδ : 0 < δ) :
    ∃ p : LaplaceSpace n,
      (∀ f : LaplaceSpace n, J α (laplaceSpaceConv p f) = laplaceSpaceConv p (J α f)) ∧
        laplaceL1Seminorm T (h - p) < δ := by
  let H : (Fin n → ℝ) → ℝ := (openBox 0 T).indicator (h : (Fin n → ℝ) → ℝ)
  have hH_int : Integrable H volume :=
    (integrable_indicator_iff (measurableSet_openBox 0 T)).mpr (h.2.integrableOn_openBox hT)
  obtain ⟨g, _, hg_dist, hg_cont, hg_int⟩ :=
    hH_int.exists_hasCompactSupport_integral_sub_le (half_pos hδ)
  have hg_box : ∫ s in openBox 0 T, |(h : (Fin n → ℝ) → ℝ) s - g s| ≤ δ / 2 := by
    rw [setIntegral_congr_fun (measurableSet_openBox 0 T) (g := fun s ↦ ‖H s - g s‖)
      fun s hs ↦ by simp [H, indicator_of_mem hs, Real.norm_eq_abs]]
    exact (setIntegral_le_integral (hH_int.sub hg_int).norm
      (Eventually.of_forall fun _ ↦ norm_nonneg _)).trans hg_dist
  let gCont : C(closedBox 0 T, ℝ) := ⟨fun x ↦ g x.1, hg_cont.comp continuous_subtype_val⟩
  let V : ℝ := volume.real (openBox 0 T)
  have hV1_pos : 0 < V + 1 := by linarith [measureReal_nonneg (μ := volume) (s := openBox 0 T)]
  let η : ℝ := (δ / 2) / (V + 1)
  have hη_pos : 0 < η := div_pos (half_pos hδ) hV1_pos
  have hspan_rel : ∀ q ∈ Submodule.span ℝ (Set.range (multidimMonomialCont T)),
      ∃ p : LaplaceSpace n,
        (∀ f : LaplaceSpace n, J α (laplaceSpaceConv p f) = laplaceSpaceConv p (J α f)) ∧
          ∀ᵐ s ∂(volume.restrict (openBox 0 T)),
            ∀ hs : s ∈ closedBox 0 T, (p : (Fin n → ℝ) → ℝ) s = q ⟨s, hs⟩ := fun q hq ↦ by
    induction hq using Submodule.span_induction with
    | mem _ hx =>
      obtain ⟨m, rfl⟩ := hx
      let μm : Fin n → ℝ := fun i ↦ (m i : ℝ) + 1
      have hμm_pos : μm ∈ posOrthant n := mem_posOrthant_iff.mpr fun _ ↦ by dsimp [μm]; positivity
      have hμm_nn : μm ∈ nonnegOrthant n :=
        mem_nonnegOrthant_iff.mpr fun i ↦ (mem_posOrthant_iff.mp hμm_pos i).le
      refine ⟨rlKernelElem μm hμm_pos, fun f ↦ ?_, ?_⟩
      · rw [← orthantRLOp_eq_conv_of_mem_posOrthant hμm_pos,
          ← operator_eq_orthantRLOp_nat_add_one hn hid hidx m, ← LinearMap.comp_apply,
          ← hidx α hα μm hμm_nn, add_comm α μm, hidx μm hμm_nn α hα, LinearMap.comp_apply]
      · filter_upwards [ae_restrict_of_ae_restrict_of_subset
          (openBox_zero_subset_posOrthant T) (coeFn_rlKernelElem μm hμm_pos)] with s hs hcl
        rw [hs, multidimMonomialCont_apply]
    | zero =>
      refine ⟨(0 : LaplaceSpace n), fun _ ↦ by simp, ?_⟩
      have hae0 : ((0 : LaplaceSpace n) : (Fin n → ℝ) → ℝ) =ᵐ[volume.restrict (openBox 0 T)] 0 :=
        ae_restrict_of_ae_restrict_of_subset (openBox_zero_subset_posOrthant T) AEEqFun.coeFn_zero
      filter_upwards [hae0] with s hs _
      change ((0 : LaplaceSpace n) : (Fin n → ℝ) → ℝ) s = 0; rw [hs, Pi.zero_apply]
    | add _ _ _ _ ihx ihy =>
      obtain ⟨px, hpx_comm, hpx_ae⟩ := ihx; obtain ⟨py, hpy_comm, hpy_ae⟩ := ihy
      refine ⟨px + py, fun f ↦ by
        rw [map_add, LinearMap.add_apply, map_add, hpx_comm f, hpy_comm f, LinearMap.add_apply],
        ?_⟩
      filter_upwards [ae_restrict_of_ae_restrict_of_subset
        (openBox_zero_subset_posOrthant T) (AEEqFun.coeFn_add px.1 py.1), hpx_ae, hpy_ae]
        with s hs hx_s hy_s hcl
      change ((px.1 + py.1 : (Fin n → ℝ) →ₘ[volume.restrict (posOrthant n)] ℝ) :
        (Fin n → ℝ) → ℝ) s = _
      rw [hs, Pi.add_apply, hx_s hcl, hy_s hcl, ContinuousMap.add_apply]
    | smul c _ _ ihx =>
      obtain ⟨px, hpx_comm, hpx_ae⟩ := ihx
      refine ⟨c • px, fun f ↦ by
        rw [map_smul, LinearMap.smul_apply, map_smul, hpx_comm f, LinearMap.smul_apply], ?_⟩
      filter_upwards [ae_restrict_of_ae_restrict_of_subset
        (openBox_zero_subset_posOrthant T) (AEEqFun.coeFn_smul c px.1), hpx_ae]
        with s hs hx_s hcl
      change ((c • px.1 : (Fin n → ℝ) →ₘ[volume.restrict (posOrthant n)] ℝ) :
        (Fin n → ℝ) → ℝ) s = _
      rw [hs, Pi.smul_apply, hx_s hcl, ContinuousMap.smul_apply]
  have hmem_top : gCont ∈
      (Submodule.span ℝ (Set.range (multidimMonomialCont T))).topologicalClosure := by
    rw [multidimMonomialCont_span_topologicalClosure T]; exact Submodule.mem_top
  rw [← SetLike.mem_coe, Submodule.topologicalClosure_coe, Metric.mem_closure_iff] at hmem_top
  obtain ⟨q, hq_span, hq_dist⟩ := hmem_top η hη_pos
  obtain ⟨p, hp_comm, hp_ae⟩ := hspan_rel q hq_span
  refine ⟨p, hp_comm, ?_⟩
  have hbox_lt : volume (openBox 0 T) < ∞ :=
    (measure_mono (openBox_subset_closedBox 0 T)).trans_lt (isCompact_closedBox 0 T).measure_lt_top
  have hgp_box : ∫ s in openBox 0 T, |g s - (p : (Fin n → ℝ) → ℝ) s| < δ / 2 := by
    have hpt : ∀ᵐ s ∂(volume.restrict (openBox 0 T)), |g s - (p : (Fin n → ℝ) → ℝ) s| ≤ η := by
      filter_upwards [ae_restrict_mem (measurableSet_openBox 0 T), hp_ae] with s hs hp_s
      have hcl : s ∈ closedBox 0 T := openBox_subset_closedBox 0 T hs
      rw [hp_s hcl]; have hle := ContinuousMap.norm_coe_le_norm (gCont - q) ⟨s, hcl⟩
      rw [ContinuousMap.sub_apply, Real.norm_eq_abs, ← dist_eq_norm] at hle
      exact hle.trans hq_dist.le
    calc ∫ s in openBox 0 T, |g s - (p : (Fin n → ℝ) → ℝ) s|
        ≤ ∫ _ in openBox 0 T, η :=
          integral_mono_ae (hg_int.integrableOn.sub (p.2.integrableOn_openBox hT)).abs
            (integrableOn_const (hs := hbox_lt.ne)) hpt
      _ = V * η := by simp [V]
      _ < (V + 1) * η := mul_lt_mul_of_pos_right (lt_add_one V) hη_pos
      _ = δ / 2 := mul_div_cancel₀ (δ / 2) hV1_pos.ne'
  have hsub_ae : (((h - p : LaplaceSpace n) : (Fin n → ℝ) → ℝ)) =ᵐ[
      volume.restrict (openBox 0 T)] ((h : (Fin n → ℝ) → ℝ) - (p : (Fin n → ℝ) → ℝ)) :=
    ae_restrict_of_ae_restrict_of_subset (openBox_zero_subset_posOrthant T)
      (AEEqFun.coeFn_sub h.1 p.1)
  have hint1 : IntegrableOn (fun s ↦ |(h : (Fin n → ℝ) → ℝ) s - g s|) (openBox 0 T) volume :=
    ((h.2.integrableOn_openBox hT).sub hg_int.integrableOn).abs
  have hint2 : IntegrableOn (fun s ↦ |g s - (p : (Fin n → ℝ) → ℝ) s|) (openBox 0 T) volume :=
    (hg_int.integrableOn.sub (p.2.integrableOn_openBox hT)).abs
  have htri : laplaceL1Seminorm T (h - p) ≤
      (∫ s in openBox 0 T, |(h : (Fin n → ℝ) → ℝ) s - g s|) +
        ∫ s in openBox 0 T, |g s - (p : (Fin n → ℝ) → ℝ) s| := by
    rw [laplaceL1Seminorm_apply, ← integral_add hint1 hint2]
    refine integral_mono_ae ((h - p).2.integrableOn_openBox hT).abs (hint1.add hint2) ?_
    filter_upwards [hsub_ae] with s hs; rw [hs, Pi.sub_apply]
    exact (congrArg abs (by ring : (h : (Fin n → ℝ) → ℝ) s - (p : (Fin n → ℝ) → ℝ) s =
      ((h : (Fin n → ℝ) → ℝ) s - g s) + (g s - (p : (Fin n → ℝ) → ℝ) s))).trans_le
      (abs_add_le _ _)
  linarith
private lemma operator_commutes_with_laplaceSpaceConv {n : ℕ} (hn : 1 ≤ n)
    {J : (Fin n → ℝ) → LaplaceSpace n →ₗ[ℝ] LaplaceSpace n}
    (hL1 : ∀ α ∈ nonnegOrthant n, IsLocallyL1Continuous (J α))
    (hid : ∀ i : Fin n, J (stdBasisVec i) = orthantRLOp (stdBasisVec i))
    (hidx : ∀ α ∈ nonnegOrthant n, ∀ β ∈ nonnegOrthant n, J (α + β) = (J α).comp (J β))
    {α : Fin n → ℝ} (hα : α ∈ nonnegOrthant n) (h f : LaplaceSpace n) :
    J α (laplaceSpaceConv h f) = laplaceSpaceConv h (J α f) := by
  suffices hzero : J α (laplaceSpaceConv h f) - laplaceSpaceConv h (J α f) = 0 from
    sub_eq_zero.mp hzero
  refine eq_zero_of_forall_laplaceL1Seminorm_eq_zero fun T hT ↦
    le_antisymm (le_of_forall_pos_lt_add fun ε hε ↦ ?_) (laplaceL1Seminorm_nonneg T _)
  rw [zero_add]; obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := hL1 α hα T hT (ε / 2) (half_pos hε)
  let M₁ : ℝ := laplaceL1Seminorm T f + 1
  let M₂ : ℝ := laplaceL1Seminorm T (J α f) + 1
  have hM₁_pos : 0 < M₁ := by linarith [laplaceL1Seminorm_nonneg T f]
  have hM₂_pos : 0 < M₂ := by linarith [laplaceL1Seminorm_nonneg T (J α f)]
  obtain ⟨p, hp_comm, hp_dist⟩ := exists_commuting_poly_approx hn hid hidx hα h hT
    (lt_min (div_pos hδ₁_pos hM₁_pos) (div_pos (half_pos hε) hM₂_pos))
  have hconv1 : laplaceL1Seminorm T (laplaceSpaceConv h f - laplaceSpaceConv p f) < δ₁ := by
    rw [show laplaceSpaceConv h f - laplaceSpaceConv p f = laplaceSpaceConv (h - p) f by
      rw [map_sub, LinearMap.sub_apply]]
    exact ((laplaceL1Seminorm_laplaceSpaceConv_le hT (h - p) f).trans
      (mul_le_mul_of_nonneg_left (by linarith) (laplaceL1Seminorm_nonneg T (h - p)))).trans_lt
      (((mul_lt_mul_of_pos_right hp_dist hM₁_pos).trans_le
        (mul_le_mul_of_nonneg_right (min_le_left _ _) hM₁_pos.le)).trans_eq
        (div_mul_cancel₀ δ₁ hM₁_pos.ne'))
  have hterm2 : laplaceL1Seminorm T (laplaceSpaceConv p (J α f) - laplaceSpaceConv h (J α f)) <
      ε / 2 := by
    rw [show laplaceSpaceConv p (J α f) - laplaceSpaceConv h (J α f) =
      laplaceSpaceConv (p - h) (J α f) by rw [map_sub, LinearMap.sub_apply]]
    have hph : laplaceL1Seminorm T (p - h) = laplaceL1Seminorm T (h - p) := by
      rw [← laplaceL1Seminorm_neg, neg_sub]
    refine ((laplaceL1Seminorm_laplaceSpaceConv_le hT (p - h) (J α f)).trans ?_).trans_lt
      (((mul_lt_mul_of_pos_right hp_dist hM₂_pos).trans_le
        (mul_le_mul_of_nonneg_right (min_le_right _ _) hM₂_pos.le)).trans_eq
        (div_mul_cancel₀ (ε / 2) hM₂_pos.ne'))
    rw [hph]; exact mul_le_mul_of_nonneg_left (by linarith) (laplaceL1Seminorm_nonneg T (h - p))
  rw [show J α (laplaceSpaceConv h f) - laplaceSpaceConv h (J α f) =
      (J α (laplaceSpaceConv h f) - J α (laplaceSpaceConv p f)) +
        (laplaceSpaceConv p (J α f) - laplaceSpaceConv h (J α f)) by
    rw [hp_comm f, sub_add_sub_cancel]]
  exact (laplaceL1Seminorm_add_le hT _ _).trans_lt
    ((add_lt_add (hδ₁ _ _ hconv1) hterm2).trans_eq (add_halves ε))

/-- **Theorem 5.4**: general non-convolution characterization of the
multidimensional Riemann–Liouville integral on `LaplaceSpace n` (`1 ≤ n`). -/
theorem orthant_general_rl_characterization {n : ℕ} (hn : 1 ≤ n)
    (J : (Fin n → ℝ) → LaplaceSpace n →ₗ[ℝ] LaplaceSpace n)
    (hL1 : ∀ α ∈ nonnegOrthant n, IsLocallyL1Continuous (J α))
    (hid : ∀ i : Fin n, J (stdBasisVec i) = orthantRLOp (stdBasisVec i))
    (hidx : ∀ α ∈ nonnegOrthant n, ∀ β ∈ nonnegOrthant n, J (α + β) = (J α).comp (J β))
    (hcont : ∀ x ∈ posOrthant n, ∃ α₀ ∈ posOrthant n,
      ContinuousWithinAt (fun α ↦ laplaceSpaceTransform (J α (laplaceConstOne n)) x)
        (posOrthant n) α₀) :
    ∀ α ∈ nonnegOrthant n, J α = orthantRLOp α := by
  have hJ_ones : J (onesVec n) = orthantRLOp (onesVec n) := by
    simpa [onesVec_def] using operator_eq_orthantRLOp_nat_add_one hn hid hidx 0
  have h1_nn : onesVec n ∈ nonnegOrthant n := mem_nonnegOrthant_iff.mpr fun _ ↦ zero_le_one
  have h0_nn : (0 : Fin n → ℝ) ∈ nonnegOrthant n := mem_nonnegOrthant_iff.mpr fun _ ↦ le_rfl
  let Λ : (Fin n → ℝ) → LaplaceSpace n →ₗ[ℝ] LaplaceSpace n :=
    fun α ↦ (orthantRLOp (onesVec n)).comp (J α)
  let K : (Fin n → ℝ) → LaplaceSpace n := fun α ↦ J α (laplaceConstOne n)
  have hK0 : K 0 = laplaceConstOne n := by
    apply orthantRLOp_onesVec_injective
    have hcomp := congrArg (fun L : LaplaceSpace n →ₗ[ℝ] LaplaceSpace n ↦ L (laplaceConstOne n))
      (hidx (onesVec n) h1_nn 0 h0_nn)
    simpa [K, hJ_ones] using hcomp.symm
  have hΛ_eq_conv : ∀ α ∈ nonnegOrthant n, ∀ f : LaplaceSpace n,
      Λ α f = laplaceSpaceConv (K α) f := fun α hα f ↦ by
    dsimp only [Λ, K]
    rw [LinearMap.comp_apply, ← hJ_ones, ← LinearMap.comp_apply, ← hidx (onesVec n) h1_nn α hα,
      add_comm (onesVec n) α, hidx α hα (onesVec n) h1_nn, LinearMap.comp_apply, hJ_ones,
      orthantRLOp_onesVec_eq_conv_one,
      operator_commutes_with_laplaceSpaceConv hn hL1 hid hidx hα f (laplaceConstOne n),
      laplaceSpaceConv_comm]
  have hK_fe : ∀ α ∈ nonnegOrthant n, ∀ β ∈ nonnegOrthant n,
      K (α + β + onesVec n) = laplaceSpaceConv (K α) (K β) := fun α hα β hβ ↦ by
    have hβ1_nn : β + onesVec n ∈ nonnegOrthant n := mem_nonnegOrthant_iff.mpr fun j ↦
      add_nonneg (mem_nonnegOrthant_iff.mp hβ j) zero_le_one
    dsimp only [K]
    rw [add_assoc, hidx α hα (β + onesVec n) hβ1_nn, LinearMap.comp_apply,
      add_comm β (onesVec n), hidx (onesVec n) h1_nn β hβ, LinearMap.comp_apply, hJ_ones]
    have hΛβ := hΛ_eq_conv β hβ (laplaceConstOne n)
    dsimp only [Λ, K] at hΛβ; rw [LinearMap.comp_apply] at hΛβ
    rw [hΛβ, operator_commutes_with_laplaceSpaceConv hn hL1 hid hidx hα
      (J β (laplaceConstOne n)) (laplaceConstOne n), laplaceSpaceConv_comm]
  have hK_lap : ∀ x ∈ posOrthant n, ∀ α ∈ nonnegOrthant n,
      laplaceSpaceTransform (K α) x = ∏ j : Fin n, (x j) ^ (-(α j + 1)) := by
    intro x hx
    let R : (Fin n → ℝ) → ℝ := fun γ ↦ laplaceSpaceTransform (K γ) x
    let Q : (Fin n → ℝ) → ℝ := fun A ↦ R (A - onesVec n)
    have hsub_nn : ∀ {A : Fin n → ℝ}, A ∈ closedCone (onesVec n) →
        A - onesVec n ∈ nonnegOrthant n := fun hA ↦
      mem_nonnegOrthant_iff.mpr fun j ↦ sub_nonneg.mpr (mem_closedCone_iff.mp hA j)
    have hQ_mul : ∀ A ∈ closedCone (onesVec n), ∀ B ∈ closedCone (onesVec n),
        Q (A + B) = Q A * Q B := fun A hA B hB ↦ by
      dsimp only [Q, R]
      rw [show A + B - onesVec n = (A - onesVec n) + (B - onesVec n) + onesVec n by
        ext j; simp; ring, hK_fe _ (hsub_nn hA) _ (hsub_nn hB),
        laplaceSpaceTransform_laplaceSpaceConv _ _ hx]
    have h1_cone : onesVec n ∈ closedCone (onesVec n) := mem_closedCone_iff.mpr fun _ ↦ le_rfl
    have hQ1 : Q (onesVec n) = laplaceSpaceTransform (laplaceConstOne n) x := by
      dsimp only [Q, R]; rw [sub_self, hK0]
    have hQ1_pos : 0 < Q (onesVec n) := by
      rw [hQ1, laplaceSpaceTransform_laplaceConstOne hx]
      exact Finset.prod_pos fun j _ ↦ inv_pos.mpr (mem_posOrthant_iff.mp hx j)
    have hQ_pow : ∀ k : ℕ, (((k + 1 : ℕ) : ℝ) • onesVec n) ∈ closedCone (onesVec n) ∧
        0 < Q (((k + 1 : ℕ) : ℝ) • onesVec n) := fun k ↦ by
      induction k with
      | zero => exact ⟨by simp, by simpa using hQ1_pos⟩
      | succ m ih =>
        have hsp : ((m + 1 + 1 : ℕ) : ℝ) • onesVec n = ((m + 1 : ℕ) : ℝ) • onesVec n + onesVec n :=
          by rw [Nat.cast_add, Nat.cast_one, add_smul, one_smul]
        refine ⟨mem_closedCone_iff.mpr fun j ↦ ?_,
          by rw [hsp, hQ_mul _ ih.1 _ h1_cone]; exact mul_pos ih.2 hQ1_pos⟩
        have hm := mem_closedCone_iff.mp ih.1 j
        rw [hsp]; simp only [Pi.add_apply, onesVec_apply] at hm ⊢; linarith
    have hQ_ne : ∀ A ∈ closedCone (onesVec n), Q A ≠ 0 := fun A hA hQA0 ↦ by
      obtain ⟨k, hk⟩ := exists_nat_gt (∑ j : Fin n, A j)
      have hdiff : (((k + 1 : ℕ) : ℝ) • onesVec n) - A ∈ closedCone (onesVec n) :=
        mem_closedCone_iff.mpr fun j ↦ by
          have hs := Finset.single_le_sum (fun l _ ↦ zero_le_one.trans (mem_closedCone_iff.mp hA l))
            (Finset.mem_univ j)
          simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, onesVec_apply, mul_one,
            Nat.cast_add, Nat.cast_one]; linarith
      have hpos := (hQ_pow k).2
      rw [← add_sub_cancel A (((k + 1 : ℕ) : ℝ) • onesVec n), hQ_mul _ hA _ hdiff,
        hQA0, zero_mul] at hpos
      exact lt_irrefl 0 hpos
    have hQ_pos : ∀ A ∈ closedCone (onesVec n), 0 < Q A := fun A hA ↦ by
      let C : Fin n → ℝ := (1 / (2 : ℝ)) • (A + onesVec n)
      have hC_mem : C ∈ closedCone (onesVec n) := mem_closedCone_iff.mpr fun j ↦ by
        have hAj : 1 ≤ A j := by simpa using mem_closedCone_iff.mp hA j
        simp only [C, Pi.smul_apply, Pi.add_apply, smul_eq_mul, onesVec_apply]; linarith
      have hsq : 0 < Q A * Q (onesVec n) := by
        rw [← hQ_mul _ hA _ h1_cone, ← show C + C = A + onesVec n by ext j; dsimp [C]; ring,
          hQ_mul _ hC_mem _ hC_mem, ← sq]
        exact sq_pos_of_ne_zero (hQ_ne C hC_mem)
      exact pos_of_mul_pos_left hsq hQ1_pos.le
    obtain ⟨α₀, hα₀, hcont₀⟩ := hcont x hx
    let A₀ : Fin n → ℝ := α₀ + onesVec n
    have hA₀_mem : A₀ ∈ closedCone (onesVec n) := mem_closedCone_iff.mpr fun j ↦ by
      simp only [A₀, Pi.add_apply, onesVec_apply]; linarith [mem_posOrthant_iff.mp hα₀ j]
    have hQ_contAt : ContinuousAt Q A₀ :=
      ContinuousAt.comp (f := fun A : Fin n → ℝ ↦ A - onesVec n) (g := R)
        (by rw [show A₀ - onesVec n = α₀ from add_sub_cancel_right α₀ _]
            exact hcont₀.continuousAt ((isOpen_posOrthant n).mem_nhds hα₀))
        (continuousAt_id.sub continuousAt_const)
    let L : (Fin n → ℝ) → ℝ := fun A ↦ Real.log (Q A)
    have hL_add : ∀ A ∈ closedCone (onesVec n), ∀ B ∈ closedCone (onesVec n),
        L (A + B) = L A + L B := fun A hA B hB ↦ by
      dsimp only [L]; rw [hQ_mul A hA B hB, Real.log_mul (hQ_pos A hA).ne' (hQ_pos B hB).ne']
    obtain ⟨d, hd⟩ := exists_eq_sum_mul_of_cauchy_closedCone (a := onesVec n) (fun _ ↦ zero_le_one)
      hL_add ⟨A₀, hA₀_mem, ((Real.continuousAt_log (hQ_pos A₀ hA₀_mem).ne').comp
        hQ_contAt).continuousWithinAt⟩
    have hd_ones : ∑ j : Fin n, d j = Real.log (Q (onesVec n)) := by
      simpa [L] using (hd (onesVec n) h1_cone).symm
    have hd_val : ∀ i : Fin n, d i = -Real.log (x i) := fun i ↦ by
      have hi_mem : onesVec n + stdBasisVec i ∈ closedCone (onesVec n) :=
        mem_closedCone_iff.mpr fun j ↦ by by_cases hj : j = i <;> simp [hj]
      have he_nn : stdBasisVec i ∈ nonnegOrthant n := mem_nonnegOrthant_iff.mpr fun j ↦ by
        by_cases hj : j = i <;> simp [hj]
      have hQi : Q (onesVec n + stdBasisVec i) = (x i)⁻¹ * Q (onesVec n) := by
        dsimp only [Q, R, K]
        rw [add_sub_cancel_left, hid i, laplaceSpaceTransform_orthantRLOp he_nn _ hx, ← hQ1]
        congr 1; rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
          Finset.prod_eq_one fun j hj ↦ by simp [Finset.ne_of_mem_erase hj], mul_one]
        simp [stdBasisVec_apply, Real.rpow_neg_one]
      have hdi := hd (onesVec n + stdBasisVec i) hi_mem
      dsimp only [L] at hdi
      rw [hQi, Real.log_mul (inv_ne_zero (mem_posOrthant_iff.mp hx i).ne') hQ1_pos.ne',
        Real.log_inv] at hdi
      have hsum_split : (∑ j : Fin n, d j * (onesVec n + stdBasisVec i) j) =
          (∑ j : Fin n, d j) + d i := by
        rw [show (∑ j : Fin n, d j * (onesVec n + stdBasisVec i) j) =
          ∑ j : Fin n, (d j + d j * stdBasisVec i j) from Finset.sum_congr rfl fun j _ ↦ by
            simp [mul_add], Finset.sum_add_distrib]
        simp [stdBasisVec_apply]
      linarith
    intro α hα
    let A : Fin n → ℝ := α + onesVec n
    have hA_mem : A ∈ closedCone (onesVec n) := mem_closedCone_iff.mpr fun j ↦ by
      simp only [A, Pi.add_apply, onesVec_apply]; linarith [mem_nonnegOrthant_iff.mp hα j]
    have hdA : Real.log (Q A) = ∑ j : Fin n, d j * A j := hd A hA_mem
    change R α = _
    rw [show R α = Q A by dsimp [Q, A]; rw [add_sub_cancel_right],
      ← Real.exp_log (hQ_pos A hA_mem), hdA,
      show (∑ j : Fin n, d j * A j) = ∑ j : Fin n, (-Real.log (x j)) * (α j + 1) from
        Finset.sum_congr rfl fun j _ ↦ by simp [A, hd_val j],
      exp_sum_neg_log_mul_eq_prod_rpow hx (fun j ↦ α j + 1)]
  intro α hα; refine LinearMap.ext fun f ↦ orthantRLOp_onesVec_injective ?_
  have h1α_nn : onesVec n + α ∈ nonnegOrthant n := mem_nonnegOrthant_iff.mpr fun j ↦
    add_nonneg zero_le_one (mem_nonnegOrthant_iff.mp hα j)
  change Λ α f = ((orthantRLOp (onesVec n)).comp (orthantRLOp α)) f
  rw [← orthantRLOp_add h1_nn hα]; refine eq_of_laplaceSpaceTransform_eq fun x hx ↦ ?_
  rw [hΛ_eq_conv α hα f, laplaceSpaceTransform_laplaceSpaceConv _ _ hx, hK_lap x hx α hα,
    laplaceSpaceTransform_orthantRLOp h1α_nn f hx]
  exact congrArg (· * _) (Finset.prod_congr rfl fun _ _ ↦ by simp [add_comm])

/-! ### 7. Two-Dimensional Joint Non-Vacuity Witness -/

/-- Joint non-vacuity witness in dimension `n = 2`: `orthantRLOp`, its kernel family on
`posOrthant 2`, and `v = ![![2, 1], ![1, 2]]` satisfy all hypotheses of the three main theorems. -/
theorem orthantRLOp_satisfies_hypotheses_two :
    let v : Fin 2 → Fin 2 → ℝ := ![![2, 1], ![1, 2]]
    (1 ≤ (2 : ℕ)) ∧
    (∃ K : (Fin 2 → ℝ) → LaplaceSpace 2,
      (∀ α ∈ posOrthant 2, laplaceSpaceConv (K α) = orthantRLOp α) ∧
      (∀ i : Fin 2, ∀ x ∈ posOrthant 2,
        Tendsto (fun α ↦ laplaceSpaceTransform (K α) x)
          (𝓝[{α ∈ posOrthant 2 | α i = 1}] (stdBasisVec i)) (𝓝 (1 / x i))) ∧
      (∀ α ∈ posOrthant 2, ∀ β ∈ posOrthant 2,
        laplaceSpaceConv (K (α + β)) = (laplaceSpaceConv (K α)).comp (laplaceSpaceConv (K β))) ∧
      (∀ x ∈ posOrthant 2, ∃ α₀ ∈ posOrthant 2,
        ContinuousWithinAt (fun α ↦ laplaceSpaceTransform (K α) x) (posOrthant 2) α₀) ∧
      LinearIndependent ℝ v ∧
      ∃ hv_pos : ∀ j : Fin 2, v j ∈ posOrthant 2,
        ∀ j : Fin 2, K (v j) = rlKernelElem (v j) (hv_pos j)) ∧
    (∀ α ∈ nonnegOrthant 2, IsLocallyL1Continuous (orthantRLOp (n := 2) α)) ∧
    (∀ i : Fin 2, orthantRLOp (n := 2) (stdBasisVec i) = orthantRLOp (stdBasisVec i)) ∧
    (∀ α ∈ nonnegOrthant 2, ∀ β ∈ nonnegOrthant 2,
      orthantRLOp (n := 2) (α + β) = (orthantRLOp α).comp (orthantRLOp β)) ∧
    (∀ x ∈ posOrthant 2, ∃ α₀ ∈ posOrthant 2,
      ContinuousWithinAt
        (fun α ↦ laplaceSpaceTransform (orthantRLOp (n := 2) α (laplaceConstOne 2)) x)
        (posOrthant 2) α₀) := by
  classical
  dsimp only
  let K : (Fin 2 → ℝ) → LaplaceSpace 2 :=
    fun α ↦ if hα : α ∈ posOrthant 2 then rlKernelElem α hα else 0
  let v : Fin 2 → Fin 2 → ℝ := ![![2, 1], ![1, 2]]
  have hK_pos : ∀ α (hα : α ∈ posOrthant 2), K α = rlKernelElem α hα := fun α hα ↦ by
    dsimp only [K]; split_ifs; rfl
  have hK_conv : ∀ α ∈ posOrthant 2, laplaceSpaceConv (K α) = orthantRLOp α := fun α hα ↦ by
    rw [hK_pos α hα, orthantRLOp_eq_conv_of_mem_posOrthant hα]
  have hprod_cont : ∀ {x : Fin 2 → ℝ}, x ∈ posOrthant 2 →
      Continuous (fun α : Fin 2 → ℝ ↦ ∏ j : Fin 2, (x j) ^ (-α j)) := fun {x} hx ↦ by
    rw [show (fun α : Fin 2 → ℝ ↦ ∏ j : Fin 2, (x j) ^ (-α j)) =
      fun α ↦ (x 0) ^ (-α 0) * (x 1) ^ (-α 1) from funext fun _ ↦ Fin.prod_univ_two _]
    exact (Continuous.rpow continuous_const (continuous_apply 0).neg
      fun _ ↦ Or.inl (mem_posOrthant_iff.mp hx 0).ne').mul
      (Continuous.rpow continuous_const (continuous_apply 1).neg
        fun _ ↦ Or.inl (mem_posOrthant_iff.mp hx 1).ne')
  refine ⟨by omega, ⟨K, hK_conv, ?_, ?_, ?_, ?_, ?_⟩,
    fun _ hα ↦ isLocallyL1Continuous_orthantRLOp hα, fun _ ↦ rfl,
    fun _ hα _ hβ ↦ orthantRLOp_add hα hβ, ?_⟩
  · intro i x hx
    have hval : (∏ j : Fin 2, (x j) ^ (-stdBasisVec i j)) = 1 / x i := by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
        Finset.prod_eq_one fun j hj ↦ by simp [Finset.ne_of_mem_erase hj], mul_one]
      simp [stdBasisVec_apply, Real.rpow_neg_one, one_div]
    have htend0 : Tendsto (fun α : Fin 2 → ℝ ↦ ∏ j : Fin 2, (x j) ^ (-α j))
        (𝓝[{α ∈ posOrthant 2 | α i = 1}] (stdBasisVec i)) (𝓝 (1 / x i)) :=
      hval ▸ (hprod_cont hx).continuousAt.continuousWithinAt.tendsto
    have hev : (fun α : Fin 2 → ℝ ↦ ∏ j : Fin 2, (x j) ^ (-α j)) =ᶠ[
        𝓝[{α ∈ posOrthant 2 | α i = 1}] (stdBasisVec i)]
        fun α ↦ laplaceSpaceTransform (K α) x := by
      filter_upwards [self_mem_nhdsWithin] with α hα
      rw [hK_pos α hα.1, laplaceSpaceTransform_rlKernelElem hα.1 hx]
    exact htend0.congr' hev
  · intro α hα β hβ
    have hαβ : α + β ∈ posOrthant 2 := mem_posOrthant_iff.mpr fun j ↦
      add_pos (mem_posOrthant_iff.mp hα j) (mem_posOrthant_iff.mp hβ j)
    rw [hK_conv (α + β) hαβ, hK_conv α hα, hK_conv β hβ]
    exact orthantRLOp_add (mem_nonnegOrthant_iff.mpr fun j ↦ (mem_posOrthant_iff.mp hα j).le)
      (mem_nonnegOrthant_iff.mpr fun j ↦ (mem_posOrthant_iff.mp hβ j).le)
  · intro x hx
    have h1 : onesVec 2 ∈ posOrthant 2 := mem_posOrthant_iff.mpr fun _ ↦ zero_lt_one
    exact ⟨onesVec 2, h1, (hprod_cont hx).continuousAt.continuousWithinAt.congr
      (fun α hα ↦ by rw [hK_pos α hα, laplaceSpaceTransform_rlKernelElem hα hx])
      (by rw [hK_pos _ h1, laplaceSpaceTransform_rlKernelElem h1 hx])⟩
  · rw [LinearIndependent.pair_iff]; intro c d hcd
    have h0 := congrFun hcd 0; have h1 := congrFun hcd 1
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
    exact ⟨by linarith, by linarith⟩
  · have hv_pos : ∀ j : Fin 2, v j ∈ posOrthant 2 := by
      rw [Fin.forall_fin_two]
      refine ⟨mem_posOrthant_iff.mpr ?_, mem_posOrthant_iff.mpr ?_⟩ <;>
        (rw [Fin.forall_fin_two]; simp [v])
    exact ⟨hv_pos, fun j ↦ hK_pos (v j) (hv_pos j)⟩
  · intro x hx
    have h1 : onesVec 2 ∈ posOrthant 2 := mem_posOrthant_iff.mpr fun _ ↦ zero_lt_one
    exact ⟨onesVec 2, h1,
      (((hprod_cont hx).mul continuous_const).continuousAt.continuousWithinAt).congr
        (fun α hα ↦ laplaceSpaceTransform_orthantRLOp
          (mem_nonnegOrthant_iff.mpr fun j ↦ (mem_posOrthant_iff.mp hα j).le) _ hx)
        (laplaceSpaceTransform_orthantRLOp (mem_nonnegOrthant_iff.mpr fun _ ↦ zero_le_one) _ hx)⟩

end Papers.arxiv_2604_00714
