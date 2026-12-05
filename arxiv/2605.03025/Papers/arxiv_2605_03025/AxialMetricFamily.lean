module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shauvik Biswas, "Can wormholes have
   vanishing Love numbers?", arXiv:2605.03025 (v2), https://arxiv.org/abs/2605.03025v2, DOI:
   https://doi.org/10.1103/z8hm-fvx3. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_03025.SpacetimeGeometry
public import TauCeti.Geometry.Manifold.VectorBundle.NondegenerateMetric.Family
public import TauCeti.Geometry.Manifold.VectorBundle.NondegenerateMetric.Variation

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.Field
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Nondegenerate.Variation
import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Basic
import TauCeti.LinearAlgebra.Matrix.BilinearForm

/-!
# Axial Metric Perturbation Tensor and Smooth Metric Family

Constructs the `m = 0` axisymmetric Regge–Wheeler axial metric perturbation `h_{μν}`
(`h_{tθ} = h_{rθ} = 0` after the axisymmetric `S_{θφ} = 0` / `m = 0` specialization,
`h_{θφ} = 0`, `main.tex:113–134`) and the smooth nondegenerate metric family
`axialMetricFamily : ContMDiffNondegenerateMetricFamily I4 U 𝓘(ℝ) ℝ` around `wormholeMetric`,
along with the intrinsic Koszul first-variation identity `axialMetricFamily_first_variation_cov`.

## Main declarations

- `axialBilin`, `axialTensor`, `axialMat`, `det_wormhole_add_axial`: coordinate bilinear form,
  tangent-bundle tensor field, matrix representation, and perturbed determinant.
- `bumpParam`, `axialFamilyAmbientBilin`, `axialMetricFamily`: smooth global nondegenerate family
  `g_ε = g^{(0)} + (ε / (1 + ε²/δ²)) h` with `metric 0 = wormholeMetric` and
  `variation 0 1 = axialTensor`.
- `exists_axialMetricFamily_nhds`: open neighborhood existence of `δ > 0` around any regular
  point `x₀ ∈ U`.
- `axialMetricFamily_first_variation_cov`: first variation of the Levi-Civita connection.

## Source correspondence

`main.tex` (`arXiv:2605.03025v2`), Section 3 (`\label{sec-3}`,
`main.tex:112–134`): linearized axial metric perturbation `g^{(0)} + h`.
-/

public section

noncomputable section

namespace Papers.arxiv_2605_03025

open Bundle CovariantDerivative Filter Module Set TopologicalSpace TauCeti.Manifold
open scoped ContDiff Manifold Matrix Topology

/-! ### 1. Axial Perturbation Tensor and Smooth Metric Family -/

/-- Coordinate bilinear form `h_{tφ} (dt ⊗ dφ + dφ ⊗ dt) + h_{rφ} (dr ⊗ dφ + dφ ⊗ dr)` of an
`m = 0` axisymmetric axial metric perturbation in Regge–Wheeler gauge (`h_{tθ} = h_{rθ} = 0` for
`m = 0` in `\label{components-h-mu-nu}` and `h_{θφ} = 0` in `\label{pert_grav_ax}`,
`main.tex:118–134`). -/
@[expose] def axialBilin (u v : E4 → ℝ) (x : E4) : E4 →L[ℝ] E4 →L[ℝ] ℝ :=
  u x • (coordBilin 0 3 + coordBilin 3 0) + v x • (coordBilin 1 3 + coordBilin 3 1)

theorem axialBilin_def (u v : E4 → ℝ) (x : E4) :
    axialBilin u v x =
      u x • (coordBilin 0 3 + coordBilin 3 0) + v x • (coordBilin 1 3 + coordBilin 3 1) := rfl

@[simp]
theorem axialBilin_apply (u v : E4 → ℝ) (x a b : E4) :
    axialBilin u v x a b = u x * (a 0 * b 3 + a 3 * b 0) + v x * (a 1 * b 3 + a 3 * b 1) := by
  simp only [axialBilin_def, add_apply, smul_apply, smul_eq_mul, coordBilin_apply]

theorem isSymm_axialBilin (u v : E4 → ℝ) (x : E4) : (axialBilin u v x).toBilinForm.IsSymm := by
  constructor
  intro a b
  simp only [ContinuousLinearMap.toBilinForm_apply, axialBilin_apply]
  ring

theorem contDiffAt_axialBilin {u v : E4 → ℝ} {x : E4}
    (hu : ContDiffAt ℝ ∞ u x) (hv : ContDiffAt ℝ ∞ v x) :
    ContDiffAt ℝ ∞ (axialBilin u v) x := by
  refine contDiffAt_add2_smul_const (coordBilin 0 3 + coordBilin 3 0)
    (coordBilin 1 3 + coordBilin 3 1) (fun z ↦ ?_) hu hv
  simp only [axialBilin_def]

/-- Axial perturbation bilinear tensor field `h_{μν}` on the tangent bundle of `U : Opens E4`. -/
@[expose] def axialTensor (U : Opens E4) (u v : E4 → ℝ) (x : U) :
    TangentSpace I4 x →L[ℝ] TangentSpace I4 x →L[ℝ] ℝ :=
  restrictOpenTangentSpaceBilinear (e4TangentBilin (axialBilin u v)) U x

theorem axialTensor_def (U : Opens E4) (u v : E4 → ℝ) (x : U) :
    axialTensor U u v x =
      restrictOpenTangentSpaceBilinear (e4TangentBilin (axialBilin u v)) U x := rfl

@[simp]
theorem axialTensor_apply (U : Opens E4) (u v : E4 → ℝ) (x : U) (a b : TangentSpace I4 x) :
    axialTensor U u v x a b =
      axialBilin u v x.1 (tangentSpaceOpenEquiv (I := I4) x a)
        (tangentSpaceOpenEquiv (I := I4) x b) := by
  change restrictOpenTangentSpaceBilinear (e4TangentBilin (axialBilin u v)) U x a b = _
  rw [restrictOpenTangentSpaceBilinear_apply, e4TangentBilin_apply]

/-- Explicit `4 × 4` matrix of `axialBilin` in the coordinate basis `e4Basis`. -/
@[expose] def axialMat (u0 v0 : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of ![![0, 0, 0, u0], ![0, 0, 0, v0], ![0, 0, 0, 0], ![u0, v0, 0, 0]]

@[simp]
theorem axialMat_apply (u0 v0 : ℝ) (i j : Fin 4) :
    axialMat u0 v0 i j =
      if (i = 0 ∧ j = 3) ∨ (i = 3 ∧ j = 0) then u0
      else if (i = 1 ∧ j = 3) ∨ (i = 3 ∧ j = 1) then v0
      else 0 := by
  fin_cases i <;> fin_cases j <;> rfl

theorem axialBilin_toMatrix (u v : E4 → ℝ) (x : E4) :
    LinearMap.toMatrix₂ e4Basis e4Basis (axialBilin u v x).toBilinForm =
      axialMat (u x) (v x) := by
  ext i j
  rw [LinearMap.toMatrix₂_apply]
  fin_cases i <;> fin_cases j <;> simp [axialMat_apply]

/-- Exact determinant of the axially perturbed metric matrix `M₀ + η • axialMat u0 v0`. -/
theorem det_wormhole_add_axial (f0 g0 r θ u0 v0 η : ℝ) (hg0 : g0 ≠ 0) :
    (Matrix.diagonal ![-f0, g0⁻¹, r ^ 2, r ^ 2 * Real.sin θ ^ 2] + η • axialMat u0 v0).det =
      -(f0 * r ^ 4 * Real.sin θ ^ 2 / g0) + η ^ 2 * r ^ 2 * (f0 * v0 ^ 2 - u0 ^ 2 / g0) := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
  simp only [Matrix.submatrix_apply, Fin.succ_zero_eq_one, Matrix.det_fin_three,
    Matrix.add_apply, Matrix.smul_apply, Matrix.diagonal_apply, smul_eq_mul, axialMat,
    Matrix.of_apply, Fin.succAbove, Fin.lt_def, Fin.val_zero, Fin.val_one, Fin.val_two,
    Fin.castSucc_zero, Fin.castSucc_one, Fin.isValue,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three]
  norm_num
  field_simp [hg0]
  ring

/-- Smooth bounded reparametrization `ε ↦ ε / (1 + ε² / δ²)` satisfying `bumpParam δ 0 = 0`,
derivative `1` at `0`, and global bound `|bumpParam δ ε| ≤ δ / 2`. -/
@[expose] def bumpParam (δ ε : ℝ) : ℝ := ε / (1 + ε ^ 2 / δ ^ 2)

theorem bumpParam_def (δ ε : ℝ) : bumpParam δ ε = ε / (1 + ε ^ 2 / δ ^ 2) := rfl

@[simp]
theorem bumpParam_zero (δ : ℝ) : bumpParam δ 0 = 0 := by simp [bumpParam_def]

theorem hasDerivAt_bumpParam_zero (δ : ℝ) : HasDerivAt (bumpParam δ) 1 0 := by
  have hden : HasDerivAt (fun ε : ℝ ↦ 1 + ε ^ 2 / δ ^ 2) 0 0 := by
    have hsq := ((hasDerivAt_pow 2 (0 : ℝ)).div_const (δ ^ 2)).const_add 1
    simpa using hsq
  have hq := (hasDerivAt_id' (0 : ℝ)).fun_div hden (by norm_num)
  have hfun : bumpParam δ = fun ε : ℝ ↦ ε / (1 + ε ^ 2 / δ ^ 2) := funext (bumpParam_def δ)
  rw [hfun]
  refine hq.congr_deriv ?_
  norm_num

theorem contDiff_bumpParam (δ : ℝ) : ContDiff ℝ ∞ (bumpParam δ) := by
  have hfn : bumpParam δ = fun ε ↦ ε / (1 + ε ^ 2 / δ ^ 2) := rfl
  rw [hfn]
  refine contDiff_id.div (contDiff_const.add ((contDiff_id.pow 2).div_const (δ ^ 2))) fun ε ↦ ?_
  positivity

theorem abs_bumpParam_le {δ : ℝ} (hδ : 0 < δ) (ε : ℝ) : |bumpParam δ ε| ≤ δ / 2 := by
  have hpos : 0 < 1 + ε ^ 2 / δ ^ 2 := by positivity
  rw [bumpParam_def, abs_div, abs_of_pos hpos, div_le_iff₀ hpos]
  have hsq : 0 ≤ (δ - |ε|) ^ 2 := sq_nonneg _
  have he2 : |ε| ^ 2 = ε ^ 2 := sq_abs ε
  have hmul : 2 * |ε| * δ ^ 2 ≤ δ * (δ ^ 2 + ε ^ 2) := by nlinarith [hsq, he2]
  rw [show δ / 2 * (1 + ε ^ 2 / δ ^ 2) = δ * (δ ^ 2 + ε ^ 2) / (2 * δ ^ 2) by
    field_simp [hδ.ne']]
  exact (le_div_iff₀ (by positivity)).mpr (by linarith [hmul])

private lemma opens_e4_tangentBilin_trivializationAt {U : Opens E4} (x : U) :
    ∀ᶠ y in 𝓝 x, ∀ (b : E4 → E4 →L[ℝ] E4 →L[ℝ] ℝ),
      ((trivializationAt (E4 →L[ℝ] E4 →L[ℝ] ℝ)
        (fun z : U ↦ TangentSpace I4 z →L[ℝ] TangentSpace I4 z →L[ℝ] ℝ) x)
          ⟨y, restrictOpenTangentSpaceBilinear (e4TangentBilin b) U y⟩).2 = b y.1 := by
  filter_upwards [
    (trivializationAt E4 (TangentSpace I4 : U → Type _) x).open_baseSet.mem_nhds
      (mem_baseSet_trivializationAt E4 _ x),
    eventually_tangentSpaceOpenEquiv_symmL_trivializationAt_eq (I := I4) x] with y hyU hsymm
  intro b
  have hyU' : y ∈ (chartAt E4 x).source := by simpa using hyU
  have hyUhom : y ∈ (trivializationAt (E4 →L[ℝ] ℝ)
      (fun z : U ↦ TangentSpace I4 z →L[ℝ] ℝ) x).baseSet := by simp [hyU']
  ext v w
  simp only [hom_trivializationAt_apply, ContinuousLinearMap.inCoordinates,
    Trivialization.continuousLinearMapAt_apply, Trivialization.symmL_apply,
    Trivialization.linearMapAt_apply, hyU, hyUhom, ContinuousLinearMap.coe_comp,
    Function.comp_apply, ite_true]
  rw [restrictOpenTangentSpaceBilinear_apply, e4TangentBilin_apply]
  simp only [Trivial.fiberBundle_trivializationAt', Trivial.trivialization_baseSet,
    Set.mem_univ, ite_true, Trivial.trivialization_apply]
  have hsymm' (z : E4) :
      tangentSpaceOpenEquiv (I := I4) y
          ((trivializationAt E4 (TangentSpace I4 : U → Type _) x).symm y z) =
        (trivializationAt E4 (TangentSpace I4 : E4 → Type _) (x : E4)).symmL ℝ (y : E4) z := by
    simpa only [Trivialization.symmL_apply _ hyU] using hsymm z
  rw [hsymm' v, hsymm' w, TangentBundle.symmL_model_space]
  rfl

private lemma contMDiff_family_restrictOpenBilin {U : Opens E4}
    (B : ℝ → E4 → E4 →L[ℝ] E4 →L[ℝ] ℝ)
    (hB : ∀ (t : ℝ) (x : U), ContDiffAt ℝ ∞ (Function.uncurry B) (t, x.1)) :
    ContMDiff (𝓘(ℝ).prod I4) (I4.prod 𝓘(ℝ, E4 →L[ℝ] E4 →L[ℝ] ℝ)) ∞
      (fun q : ℝ × U ↦ TotalSpace.mk' (E4 →L[ℝ] E4 →L[ℝ] ℝ)
        (E := fun z : U ↦ TangentSpace I4 z →L[ℝ] TangentSpace I4 z →L[ℝ] ℝ)
        q.2 (restrictOpenTangentSpaceBilinear (e4TangentBilin (B q.1)) U q.2)) := by
  intro ⟨t, x⟩
  rw [Bundle.contMDiffAt_totalSpace_iff]
  dsimp only
  refine ⟨contMDiffAt_snd, ?_⟩
  have h_ev : (fun q : ℝ × U ↦ ((trivializationAt (E4 →L[ℝ] E4 →L[ℝ] ℝ)
      (fun z : U ↦ TangentSpace I4 z →L[ℝ] TangentSpace I4 z →L[ℝ] ℝ) x)
        ⟨q.2, restrictOpenTangentSpaceBilinear (e4TangentBilin (B q.1)) U q.2⟩).2) =ᶠ[𝓝 (t, x)]
      fun q : ℝ × U ↦ Function.uncurry B (q.1, q.2.1) := by
    filter_upwards [continuousAt_snd.eventually (opens_e4_tangentBilin_trivializationAt x)] with
      q hq
    exact hq (B q.1)
  have hB' : ContMDiffAt (𝓘(ℝ).prod I4) 𝓘(ℝ, E4 →L[ℝ] E4 →L[ℝ] ℝ) ∞
      (Function.uncurry B) (t, x.1) := by
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod, contMDiffAt_iff_contDiffAt]
    exact hB t x
  have hmap : ContMDiffAt (𝓘(ℝ).prod I4) (𝓘(ℝ).prod I4) ∞
      (fun q : ℝ × U ↦ (q.1, q.2.1)) (t, x) :=
    contMDiffAt_fst.prodMk ((contMDiff_subtype_val.contMDiffAt).comp (t, x) contMDiffAt_snd)
  have hcomp : ContMDiffAt (𝓘(ℝ).prod I4) 𝓘(ℝ, E4 →L[ℝ] E4 →L[ℝ] ℝ) ∞
      (fun q : ℝ × U ↦ Function.uncurry B (q.1, q.2.1)) (t, x) := hB'.comp (t, x) hmap
  exact hcomp.congr_of_eventuallyEq h_ev

/-- Ambient bilinear family `wormholeBilin f g z + bumpParam δ ε • axialBilin u v z`. -/
@[expose] def axialFamilyAmbientBilin (f g : ℝ → ℝ) (u v : E4 → ℝ) (δ : ℝ) (ε : ℝ) (z : E4) :
    E4 →L[ℝ] E4 →L[ℝ] ℝ :=
  wormholeBilin f g z + bumpParam δ ε • axialBilin u v z

theorem axialFamilyAmbientBilin_def (f g : ℝ → ℝ) (u v : E4 → ℝ) (δ ε : ℝ) (z : E4) :
    axialFamilyAmbientBilin f g u v δ ε z =
      wormholeBilin f g z + bumpParam δ ε • axialBilin u v z := rfl

private lemma contDiffAt_axialFamilyAmbientBilin {f g : ℝ → ℝ} {u v : E4 → ℝ} {δ : ℝ}
    {U : Opens E4}
    (hf : ∀ x ∈ U, ContDiffAt ℝ ∞ f (x 1)) (hg : ∀ x ∈ U, ContDiffAt ℝ ∞ g (x 1))
    (hu : ∀ x ∈ U, ContDiffAt ℝ ∞ u x) (hv : ∀ x ∈ U, ContDiffAt ℝ ∞ v x)
    (hreg : IsRegularMetricDomain f g U) (t : ℝ) (x : U) :
    ContDiffAt ℝ ∞ (Function.uncurry (axialFamilyAmbientBilin f g u v δ)) (t, x.1) := by
  have hr := (isRegularMetricDomain_iff f g U).mp hreg x.1 x.2
  have hw := (contDiffAt_wormholeBilin (hf x.1 x.2) (hg x.1 x.2) hr.2.2.2).comp (t, x.1)
    contDiffAt_snd
  have hb := (contDiff_bumpParam δ).contDiffAt.comp (t, x.1) contDiffAt_fst
  have hu' := (hu x.1 x.2).comp (t, x.1) contDiffAt_snd
  have hv' := (hv x.1 x.2).comp (t, x.1) contDiffAt_snd
  refine contDiffAt_add_add2_smul_const
    (coordBilin 0 3 + coordBilin 3 0) (coordBilin 1 3 + coordBilin 3 1)
    (fun q ↦ ?_) hw (hb.mul hu') (hb.mul hv')
  ext a b
  simp only [Function.uncurry, axialFamilyAmbientBilin_def, axialBilin_def,
    Function.comp_apply, add_apply, smul_apply, smul_eq_mul, mul_add, mul_assoc]

/-- Global smooth family of nondegenerate Lorentzian metrics `g_ε = g^{(0)} + bumpParam δ ε • h`
on `U : Opens E4` parametrized by `ε : ℝ`. -/
def axialMetricFamily (U : Opens E4) (f g : ℝ → ℝ) (u v : E4 → ℝ) (δ : ℝ) (hδ : 0 < δ)
    (hf : ∀ x ∈ U, ContDiffAt ℝ ∞ f (x 1)) (hg : ∀ x ∈ U, ContDiffAt ℝ ∞ g (x 1))
    (hu : ∀ x ∈ U, ContDiffAt ℝ ∞ u x) (hv : ∀ x ∈ U, ContDiffAt ℝ ∞ v x)
    (hreg : IsRegularMetricDomain f g U)
    (hnd : ∀ x ∈ U, ∀ η, |η| ≤ δ / 2 →
      -(f (x 1) * (x 1) ^ 4 * Real.sin (x 2) ^ 2 / g (x 1)) +
        η ^ 2 * (x 1) ^ 2 * (f (x 1) * v x ^ 2 - u x ^ 2 / g (x 1)) ≠ 0) :
    ContMDiffNondegenerateMetricFamily I4 U 𝓘(ℝ) ℝ :=
  ContMDiffNondegenerateMetricFamily.ofContMDiff
    (fun q : ℝ × U ↦ restrictOpenTangentSpaceBilinear
      (e4TangentBilin (axialFamilyAmbientBilin f g u v δ q.1)) U q.2)
    (contMDiff_family_restrictOpenBilin (axialFamilyAmbientBilin f g u v δ)
      (contDiffAt_axialFamilyAmbientBilin hf hg hu hv hreg))
    (fun q ↦ by
      have hsymm_q : (restrictOpenTangentSpaceBilinear
          (e4TangentBilin (axialFamilyAmbientBilin f g u v δ q.1)) U q.2).toBilinForm.IsSymm := by
        constructor; intro a b
        rw [ContinuousLinearMap.toBilinForm_apply, ContinuousLinearMap.toBilinForm_apply,
          restrictOpenTangentSpaceBilinear_apply, restrictOpenTangentSpaceBilinear_apply,
          e4TangentBilin_apply, e4TangentBilin_apply, axialFamilyAmbientBilin_def]
        let va : E4 := tangentSpaceOpenEquiv (I := I4) q.2 a
        let vb : E4 := tangentSpaceOpenEquiv (I := I4) q.2 b
        change (wormholeBilin f g q.2.1 + bumpParam δ q.1 • axialBilin u v q.2.1) va vb =
          (wormholeBilin f g q.2.1 + bumpParam δ q.1 • axialBilin u v q.2.1) vb va
        simp only [add_apply, smul_apply, smul_eq_mul, wormholeBilin_apply, axialBilin_apply]
        ring
      exact hsymm_q)
    (fun q ↦ by
      have hnd_q : (restrictOpenTangentSpaceBilinear
          (e4TangentBilin (axialFamilyAmbientBilin f g u v δ q.1)) U
          q.2).toBilinForm.Nondegenerate := by
        have hr := (isRegularMetricDomain_iff f g U).mp hreg q.2.1 q.2.2
        have hdet_mat : (LinearMap.toMatrix₂ e4Basis e4Basis
            (axialFamilyAmbientBilin f g u v δ q.1 q.2.1).toBilinForm).det ≠ 0 := by
          have hm : LinearMap.toMatrix₂ e4Basis e4Basis
              (axialFamilyAmbientBilin f g u v δ q.1 q.2.1).toBilinForm =
              Matrix.diagonal ![-f (q.2.1 1), (g (q.2.1 1))⁻¹, (q.2.1 1) ^ 2,
                (q.2.1 1) ^ 2 * Real.sin (q.2.1 2) ^ 2] +
                bumpParam δ q.1 • axialMat (u q.2.1) (v q.2.1) := by
            ext i j
            rw [LinearMap.toMatrix₂_apply, ContinuousLinearMap.toBilinForm_apply,
              axialFamilyAmbientBilin_def]
            simp only [add_apply, smul_apply, smul_eq_mul,
              Matrix.add_apply, Matrix.smul_apply]
            rw [← ContinuousLinearMap.toBilinForm_apply, ← LinearMap.toMatrix₂_apply,
              wormholeBilin_toMatrix, ← ContinuousLinearMap.toBilinForm_apply,
              ← LinearMap.toMatrix₂_apply, axialBilin_toMatrix]
          rw [hm, det_wormhole_add_axial _ _ _ _ _ _ _ hr.2.2.2]
          exact hnd q.2.1 q.2.2 (bumpParam δ q.1) (abs_bumpParam_le hδ q.1)
        have hnd_amb : (axialFamilyAmbientBilin f g u v δ q.1 q.2.1).toBilinForm.Nondegenerate :=
          (LinearMap.BilinForm.nondegenerate_iff_det_ne_zero e4Basis).mpr hdet_mat
        refine ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
        · have ha' : ∀ w : E4,
              (axialFamilyAmbientBilin f g u v δ q.1 q.2.1).toBilinForm
                (tangentSpaceOpenEquiv (I := I4) q.2 a) w = 0 := by
            intro w
            let w' : TangentSpace I4 q.2.1 := w
            have hw := ha ((tangentSpaceOpenEquiv (I := I4) q.2).symm w')
            change restrictOpenTangentSpaceBilinear
              (e4TangentBilin (axialFamilyAmbientBilin f g u v δ q.1)) U q.2 a
              ((tangentSpaceOpenEquiv (I := I4) q.2).symm w') = 0 at hw
            rw [restrictOpenTangentSpaceBilinear_apply, ContinuousLinearEquiv.apply_symm_apply,
              e4TangentBilin_apply] at hw
            exact hw
          have h0 : (tangentSpaceOpenEquiv (I := I4) q.2 a : E4) = 0 :=
            hnd_amb.1 (tangentSpaceOpenEquiv (I := I4) q.2 a) ha'
          exact (tangentSpaceOpenEquiv (I := I4) q.2).injective
            (h0.trans (map_zero (tangentSpaceOpenEquiv (I := I4) q.2)).symm)
        · have hb' : ∀ w : E4,
              (axialFamilyAmbientBilin f g u v δ q.1 q.2.1).toBilinForm
                w (tangentSpaceOpenEquiv (I := I4) q.2 b) = 0 := by
            intro w
            let w' : TangentSpace I4 q.2.1 := w
            have hw := hb ((tangentSpaceOpenEquiv (I := I4) q.2).symm w')
            change restrictOpenTangentSpaceBilinear
              (e4TangentBilin (axialFamilyAmbientBilin f g u v δ q.1)) U q.2
              ((tangentSpaceOpenEquiv (I := I4) q.2).symm w') b = 0 at hw
            rw [restrictOpenTangentSpaceBilinear_apply, ContinuousLinearEquiv.apply_symm_apply,
              e4TangentBilin_apply] at hw
            exact hw
          have h0 : (tangentSpaceOpenEquiv (I := I4) q.2 b : E4) = 0 :=
            hnd_amb.2 (tangentSpaceOpenEquiv (I := I4) q.2 b) hb'
          exact (tangentSpaceOpenEquiv (I := I4) q.2).injective
            (h0.trans (map_zero (tangentSpaceOpenEquiv (I := I4) q.2)).symm)
      exact hnd_q)

/-- Component evaluation of `axialMetricFamily` on `TangentSpace I4 x`. -/
theorem axialMetricFamily_apply (U : Opens E4) (f g : ℝ → ℝ) (u v : E4 → ℝ) (δ : ℝ) (hδ : 0 < δ)
    (hf : ∀ x ∈ U, ContDiffAt ℝ ∞ f (x 1)) (hg : ∀ x ∈ U, ContDiffAt ℝ ∞ g (x 1))
    (hu : ∀ x ∈ U, ContDiffAt ℝ ∞ u x) (hv : ∀ x ∈ U, ContDiffAt ℝ ∞ v x)
    (hreg : IsRegularMetricDomain f g U)
    (hnd : ∀ x ∈ U, ∀ η, |η| ≤ δ / 2 →
      -(f (x 1) * (x 1) ^ 4 * Real.sin (x 2) ^ 2 / g (x 1)) +
        η ^ 2 * (x 1) ^ 2 * (f (x 1) * v x ^ 2 - u x ^ 2 / g (x 1)) ≠ 0)
    (s : ℝ) (x : U) (a b : TangentSpace I4 x) :
    (axialMetricFamily U f g u v δ hδ hf hg hu hv hreg hnd).metric s x a b =
      axialFamilyAmbientBilin f g u v δ s x.1 (tangentSpaceOpenEquiv (I := I4) x a)
        (tangentSpaceOpenEquiv (I := I4) x b) := by
  rw [ContMDiffNondegenerateMetricFamily.metric_apply]
  dsimp only [axialMetricFamily]
  rw [ContMDiffNondegenerateMetricFamily.ofContMDiff_apply, restrictOpenTangentSpaceBilinear_apply,
    e4TangentBilin_apply]

/-- At `ε = 0`, `axialMetricFamily` coincides with the static background `wormholeMetric`. -/
theorem axialMetricFamily_metric_zero (U : Opens E4) (f g : ℝ → ℝ) (u v : E4 → ℝ) (δ : ℝ)
    (hδ : 0 < δ) (hf : ∀ x ∈ U, ContDiffAt ℝ ∞ f (x 1)) (hg : ∀ x ∈ U, ContDiffAt ℝ ∞ g (x 1))
    (hu : ∀ x ∈ U, ContDiffAt ℝ ∞ u x) (hv : ∀ x ∈ U, ContDiffAt ℝ ∞ v x)
    (hreg : IsRegularMetricDomain f g U)
    (hnd : ∀ x ∈ U, ∀ η, |η| ≤ δ / 2 →
      -(f (x 1) * (x 1) ^ 4 * Real.sin (x 2) ^ 2 / g (x 1)) +
        η ^ 2 * (x 1) ^ 2 * (f (x 1) * v x ^ 2 - u x ^ 2 / g (x 1)) ≠ 0) :
    (axialMetricFamily U f g u v δ hδ hf hg hu hv hreg hnd).metric 0 =
      wormholeMetric U f g hf hg hreg := by
  ext x a b
  rw [axialMetricFamily_apply, wormholeMetric_apply]
  have hfam0 : axialFamilyAmbientBilin f g u v δ 0 x.1 = wormholeBilin f g x.1 := by
    ext a b
    rw [axialFamilyAmbientBilin_def, add_apply, add_apply, smul_apply, smul_apply,
      bumpParam_zero, zero_smul, add_zero]
  let va : E4 := tangentSpaceOpenEquiv (I := I4) x a
  let vb : E4 := tangentSpaceOpenEquiv (I := I4) x b
  change axialFamilyAmbientBilin f g u v δ 0 x.1 va vb = wormholeBilin f g x.1 va vb
  rw [hfam0]

/-- The first variation of `axialMetricFamily` at `ε = 0` in the unit direction `1` equals
`axialTensor U u v`. -/
theorem axialMetricFamily_variation_zero (U : Opens E4) (f g : ℝ → ℝ) (u v : E4 → ℝ) (δ : ℝ)
    (hδ : 0 < δ) (hf : ∀ x ∈ U, ContDiffAt ℝ ∞ f (x 1)) (hg : ∀ x ∈ U, ContDiffAt ℝ ∞ g (x 1))
    (hu : ∀ x ∈ U, ContDiffAt ℝ ∞ u x) (hv : ∀ x ∈ U, ContDiffAt ℝ ∞ v x)
    (hreg : IsRegularMetricDomain f g U)
    (hnd : ∀ x ∈ U, ∀ η, |η| ≤ δ / 2 →
      -(f (x 1) * (x 1) ^ 4 * Real.sin (x 2) ^ 2 / g (x 1)) +
        η ^ 2 * (x 1) ^ 2 * (f (x 1) * v x ^ 2 - u x ^ 2 / g (x 1)) ≠ 0)
    (x : U) (a b : TangentSpace I4 x) :
    (axialMetricFamily U f g u v δ hδ hf hg hu hv hreg hnd).variation 0 (1 : ℝ) x a b =
      axialTensor U u v x a b := by
  set fam := axialMetricFamily U f g u v δ hδ hf hg hu hv hreg hnd
  have hid : MDifferentiableAt 𝓘(ℝ) 𝓘(ℝ) (id : ℝ → ℝ) 0 := mdifferentiableAt_id
  have h1 := fam.hasDerivAt_apply_apply_comp hid x a b
  rw [mfderiv_id] at h1
  simp only [ContinuousLinearMap.id_apply, id_eq] at h1
  have h2 : HasDerivAt (fun s : ℝ ↦ wormholeBilin f g x.1 (tangentSpaceOpenEquiv x a)
      (tangentSpaceOpenEquiv x b) + bumpParam δ s * axialBilin u v x.1 (tangentSpaceOpenEquiv x a)
        (tangentSpaceOpenEquiv x b))
      (axialBilin u v x.1 (tangentSpaceOpenEquiv x a) (tangentSpaceOpenEquiv x b)) 0 := by
    have hm := (hasDerivAt_bumpParam_zero δ).mul_const
      (axialBilin u v x.1 (tangentSpaceOpenEquiv x a) (tangentSpaceOpenEquiv x b))
    simpa using (hasDerivAt_const (0 : ℝ)
      (wormholeBilin f g x.1 (tangentSpaceOpenEquiv x a) (tangentSpaceOpenEquiv x b))).fun_add hm
  have heq : (fun s : ℝ ↦ fam (s, x) a b) = fun s ↦
      wormholeBilin f g x.1 (tangentSpaceOpenEquiv x a) (tangentSpaceOpenEquiv x b) +
        bumpParam δ s * axialBilin u v x.1 (tangentSpaceOpenEquiv x a)
          (tangentSpaceOpenEquiv x b) := by
    funext s
    rw [← ContMDiffNondegenerateMetricFamily.metric_apply, axialMetricFamily_apply,
      axialFamilyAmbientBilin_def]
    let va : E4 := tangentSpaceOpenEquiv (I := I4) x a
    let vb : E4 := tangentSpaceOpenEquiv (I := I4) x b
    change (wormholeBilin f g x.1 + bumpParam δ s • axialBilin u v x.1) va vb =
      wormholeBilin f g x.1 va vb + bumpParam δ s * axialBilin u v x.1 va vb
    simp only [add_apply, smul_apply, smul_eq_mul]
  rw [heq] at h1
  exact (h1.unique h2).trans (axialTensor_apply U u v x a b).symm

/-- Around any point `x₀ ∈ U` on a regular domain `(f, g)`, any smooth `(u, v)` admits an open
neighborhood `V ≤ U` (`x₀ ∈ V`) and `δ > 0` satisfying the uniform nondegeneracy hypothesis of
`axialMetricFamily`. -/
theorem exists_axialMetricFamily_nhds (U : Opens E4) (f g : ℝ → ℝ) (u v : E4 → ℝ)
    (hf : ∀ x ∈ U, ContDiffAt ℝ ∞ f (x 1)) (hg : ∀ x ∈ U, ContDiffAt ℝ ∞ g (x 1))
    (hu : ∀ x ∈ U, ContDiffAt ℝ ∞ u x) (hv : ∀ x ∈ U, ContDiffAt ℝ ∞ v x)
    (hreg : IsRegularMetricDomain f g U) (x₀ : U) :
    ∃ (V : Opens E4) (_ : V ≤ U) (_ : x₀.1 ∈ V) (δ : ℝ) (_ : 0 < δ),
      ∀ x ∈ V, ∀ η, |η| ≤ δ / 2 →
        -(f (x 1) * (x 1) ^ 4 * Real.sin (x 2) ^ 2 / g (x 1)) +
          η ^ 2 * (x 1) ^ 2 * (f (x 1) * v x ^ 2 - u x ^ 2 / g (x 1)) ≠ 0 := by
  have hr₀ := (isRegularMetricDomain_iff f g U).mp hreg x₀.1 x₀.2
  set d₀ : E4 → ℝ := fun z ↦ -(f (z 1) * (z 1) ^ 4 * Real.sin (z 2) ^ 2 / g (z 1))
  set k₀ : E4 → ℝ := fun z ↦ (z 1) ^ 2 * (f (z 1) * v z ^ 2 - u z ^ 2 / g (z 1))
  have h1c : (fun z : E4 ↦ z 1) = coordCLM 1 := funext fun z ↦ (coordCLM_apply 1 z).symm
  have h2c : (fun z : E4 ↦ z 2) = coordCLM 2 := funext fun z ↦ (coordCLM_apply 2 z).symm
  have h1 : ContinuousAt (fun z : E4 ↦ z 1) x₀.1 := by
    rw [h1c]; exact (coordCLM 1).continuous.continuousAt
  have h2 : ContinuousAt (fun z : E4 ↦ z 2) x₀.1 := by
    rw [h2c]; exact (coordCLM 2).continuous.continuousAt
  have hfc : ContinuousAt (fun z : E4 ↦ f (z 1)) x₀.1 :=
    (hf x₀.1 x₀.2).continuousAt.comp (f := fun z : E4 ↦ z 1) h1
  have hgc : ContinuousAt (fun z : E4 ↦ g (z 1)) x₀.1 :=
    (hg x₀.1 x₀.2).continuousAt.comp (f := fun z : E4 ↦ z 1) h1
  have huc : ContinuousAt u x₀.1 := (hu x₀.1 x₀.2).continuousAt
  have hvc : ContinuousAt v x₀.1 := (hv x₀.1 x₀.2).continuousAt
  have hd_cont : ContinuousAt d₀ x₀.1 :=
    (((hfc.mul (h1.pow 4)).mul
      ((Real.continuous_sin.continuousAt.comp (f := fun z : E4 ↦ z 2) h2).pow 2)).div
        hgc hr₀.2.2.2).neg
  have hk_cont : ContinuousAt k₀ x₀.1 :=
    (h1.pow 2).mul ((hfc.mul (hvc.pow 2)).sub ((huc.pow 2).div hgc hr₀.2.2.2))
  have hd_ne : d₀ x₀.1 ≠ 0 := by
    dsimp [d₀]
    exact neg_ne_zero.mpr (div_ne_zero (mul_ne_zero (mul_ne_zero hr₀.2.2.1 (pow_ne_zero 4 hr₀.1))
      (pow_ne_zero 2 hr₀.2.1)) hr₀.2.2.2)
  set c : ℝ := |d₀ x₀.1| / 2
  have hc_pos : 0 < c := half_pos (abs_pos.mpr hd_ne)
  set M : ℝ := |k₀ x₀.1| + 1
  have hM_pos : 0 < M := by positivity
  have hS1 : {z : E4 | c < |d₀ z|} ∈ 𝓝 x₀.1 :=
    (hd_cont.abs.eventually (lt_mem_nhds (by dsimp [c]; linarith [abs_pos.mpr hd_ne])))
  have hS2 : {z : E4 | |k₀ z| < M} ∈ 𝓝 x₀.1 :=
    hk_cont.abs.eventually (gt_mem_nhds (by dsimp [M]; linarith))
  have hmem : (U : Set E4) ∩ ({z : E4 | c < |d₀ z|} ∩ {z : E4 | |k₀ z| < M}) ∈ 𝓝 x₀.1 :=
    Filter.inter_mem (U.isOpen.mem_nhds x₀.2) (Filter.inter_mem hS1 hS2)
  rcases mem_nhds_iff.mp hmem with ⟨W, hW_sub, hW_open, hx₀_W⟩
  refine ⟨⟨W, hW_open⟩, fun _ hz ↦ (hW_sub hz).1, hx₀_W, Real.sqrt (2 * c / M),
    Real.sqrt_pos.mpr (div_pos (by linarith) hM_pos), fun z hz η hη ↦ ?_⟩
  have hzd : c < |d₀ z| := (hW_sub hz).2.1
  have hzk : |k₀ z| < M := (hW_sub hz).2.2
  have hη2 : η ^ 2 ≤ c / (2 * M) := by
    have h1 : η ^ 2 ≤ (Real.sqrt (2 * c / M) / 2) ^ 2 := by
      simpa [sq_abs] using sq_le_sq' (abs_le.mp hη).1 (abs_le.mp hη).2
    rw [div_pow, Real.sq_sqrt (div_nonneg (by linarith) hM_pos.le)] at h1
    have h1' : 2 * c / M / 2 ^ 2 = c / (2 * M) := by field_simp [hM_pos.ne']
    rw [h1'] at h1
    exact h1
  have hkη : |η ^ 2 * k₀ z| ≤ c / 2 := by
    rw [abs_mul, abs_pow, sq_abs]
    calc η ^ 2 * |k₀ z| ≤ (c / (2 * M)) * M :=
          mul_le_mul hη2 hzk.le (abs_nonneg _) (div_nonneg hc_pos.le (by positivity))
      _ = c / 2 := by field_simp [hM_pos.ne']
  intro heq
  have heq' : d₀ z + η ^ 2 * k₀ z = 0 := by
    dsimp [d₀, k₀]
    linear_combination heq
  have hle : |d₀ z| = |η ^ 2 * k₀ z| := by
    have : d₀ z = -(η ^ 2 * k₀ z) := eq_neg_of_add_eq_zero_left heq'
    rw [this, abs_neg]
  linarith

/-- Intrinsic Koszul first-variation identity for the Levi-Civita connection of `axialMetricFamily`:
`2 g^{(0)}((∂_ε ∇)_v Y, w) = (∇_v h)(Y, w) + (∇_Y h)(v, w) - (∇_w h)(v, Y)` where `h = axialTensor`.
-/
theorem axialMetricFamily_first_variation_cov (U : Opens E4) (f g : ℝ → ℝ) (u v : E4 → ℝ)
    (δ : ℝ) (hδ : 0 < δ)
    (hf : ∀ x ∈ U, ContDiffAt ℝ ∞ f (x 1)) (hg : ∀ x ∈ U, ContDiffAt ℝ ∞ g (x 1))
    (hu : ∀ x ∈ U, ContDiffAt ℝ ∞ u x) (hv : ∀ x ∈ U, ContDiffAt ℝ ∞ v x)
    (hreg : IsRegularMetricDomain f g U)
    (hnd : ∀ x ∈ U, ∀ η, |η| ≤ δ / 2 →
      -(f (x 1) * (x 1) ^ 4 * Real.sin (x 2) ^ 2 / g (x 1)) +
        η ^ 2 * (x 1) ^ 2 * (f (x 1) * v x ^ 2 - u x ^ 2 / g (x 1)) ≠ 0)
    (x : U) {Y : Π y : U, TangentSpace I4 y}
    (hY : MDifferentiableAt I4 I4.tangent (fun y : U ↦ TotalSpace.mk' E4 y (Y y)) x)
    (a b : TangentSpace I4 x) :
    let fam := axialMetricFamily U f g u v δ hδ hf hg hu hv hreg hnd
    let cov := fun s ↦ (fam.metric s).leviCivitaConnection
    let G0 := wormholeMetric U f g hf hg hreg
    2 * G0 x (deriv (fun s ↦ cov s Y x a) 0) b =
      G0.leviCivitaConnection.derivBilinearTensor (axialTensor U u v) x (Y x) b a +
        G0.leviCivitaConnection.derivBilinearTensor (axialTensor U u v) x a b (Y x) -
        G0.leviCivitaConnection.derivBilinearTensor (axialTensor U u v) x a (Y x) b := by
  intro fam cov G0
  have hc : ContMDiffAt 𝓘(ℝ) 𝓘(ℝ) 2 (id : ℝ → ℝ) 0 := contMDiffAt_id
  have h := fam.two_mul_apply_deriv_eq_derivBilinearTensor_of_isLeviCivitaConnection (x := x)
    (cov := cov) hc (fun s ↦ (fam.metric s).isLeviCivitaConnection_leviCivitaConnection) hY a b
  rw [mfderiv_id] at h
  simp only [ContinuousLinearMap.id_apply, id_eq] at h
  have hg0 : fam (0, x) = G0 x := by
    rw [← ContMDiffNondegenerateMetricFamily.metric_apply, axialMetricFamily_metric_zero]
  have hcov0 : cov 0 = G0.leviCivitaConnection := by
    dsimp [cov]
    rw [axialMetricFamily_metric_zero]
  have hvar : fam.variation 0 (1 : TangentSpace 𝓘(ℝ) (0 : ℝ)) = axialTensor U u v := by
    funext y
    ext p q
    exact axialMetricFamily_variation_zero U f g u v δ hδ hf hg hu hv hreg hnd y p q
  rw [hg0, hcov0, hvar] at h
  exact h

end Papers.arxiv_2605_03025
