module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Francesco Boarotto, "Strong Legendre
   regularity and short-time analysis of abnormal curves", arXiv:2610.10813,
   https://arxiv.org/abs/2610.10813. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_10813.Algebra
public import Papers.arxiv_2610_10813.Defs
public import Papers.arxiv_2610_10813.Endpoint
public import Papers.arxiv_2610_10813.QuantitativeIFT
public import Papers.arxiv_2610_10813.Regularity
public import TauCeti.Geometry.Manifold.VectorBundle.Cotangent.Basic

import PaperLib.Analysis.ODE.NonautonomousFlow
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Geometry.Manifold.ContMDiff.ChartCutoff
import TauCeti.Geometry.Manifold.ExtChartAt
import TauCeti.Geometry.Manifold.MFDeriv.Chart.Basic
import TauCeti.Geometry.Manifold.VectorBundle.LocalFrame
import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Basic
import TauCeti.Geometry.Manifold.VectorField.Regularity

/-!
# Smoothness of Strong-Legendre Abnormal Controls and Theorem A (`arXiv:2610.10813`)

Formalization of the augmented implicit map `\Psi`, its bordered Jacobian, local smooth branches
on `T^*M`, the
state-costate ODE bootstrap for `C^∞` regularity of the control,
Theorem A (`theoremA_regularity`), and a `C^∞` unit-speed local extension around `t = 0`, using
standard Lean axioms.

## Main declarations

* `psiBundleMap`, `psiMap`, `psiBundleMap_snd_eq_zero`, `psiBundleMap_eq_zero_iff`,
  `contDiffOn_psiMap`: augmented Legendre map and its `C^∞` regularity in cotangent charts.
* `hasFDerivAt_snd_psiBundleMap`, `hasFDerivAt_snd_psiMap`, `fderiv_snd_psiMap_eq`,
  `isInvertible_fderiv_snd_psiMap_of_mem_essentialGraph`: bordered Jacobian computation along
  the essential graph.
* `local_smooth_branch_chart`, `local_smooth_branch_manifold`: smooth local control branches on
  cotangent charts and `T^*M`.
* `contDiffWithinAt_continuousControl_of_mem`, `contDiffOn_continuousControl`,
  `contMDiffOn_adjointLift_of_strongLegendre`, `contMDiffOn_controlledCurve_of_strongLegendre`:
  inductive ODE bootstrap and `C^∞` regularity.
* `gohMap_continuousControl_eq_zero`, `legendreFormAt_continuousControl_ge`,
  `eq_continuousControl_of_gohMap_eq_zero_of_pos`, `theoremA_regularity`,
  `exists_smooth_unit_ext_near_zero`: Theorem A and smooth unit-speed extension near `t = 0`.
-/

noncomputable section

namespace Papers.arxiv_2610_10813

open Bundle Filter Matrix MeasureTheory Metric Set
open scoped ContDiff InnerProductSpace Manifold Topology

public section

/-! ### 1. Augmented implicit map `\Psi` on `T^*M` and in cotangent charts -/

section PsiMap

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]

/-- Augmented nonlinear map `\Psi(z, w, \mu) = (R(z, w) w + \mu w, \frac{1}{2}(|w|^2 - 1))`
used to extract the control as a smooth function of `z = (q, \lambda) \in T^*M`. -/
def psiBundleMap {d : ℕ} (X : Fin d → (x : M) → TangentSpace I x)
    (z : TauCeti.CotangentBundle I M) (w : EuclideanSpace ℝ (Fin d)) (μ : ℝ) :
    EuclideanSpace ℝ (Fin d) × ℝ :=
  (WithLp.toLp 2 ((legendreMatrix X z w) *ᵥ w.ofLp) + μ • w, (1 / 2 : ℝ) * (‖w‖ ^ 2 - 1))

lemma psiBundleMap_def {d : ℕ} (X : Fin d → (x : M) → TangentSpace I x)
    (z : TauCeti.CotangentBundle I M) (w : EuclideanSpace ℝ (Fin d)) (μ : ℝ) :
    psiBundleMap X z w μ =
      (WithLp.toLp 2 ((legendreMatrix X z w) *ᵥ w.ofLp) + μ • w, (1 / 2 : ℝ) * (‖w‖ ^ 2 - 1)) := by
  rfl

@[simp]
lemma psiBundleMap_apply {d : ℕ} (X : Fin d → (x : M) → TangentSpace I x)
    (z : TauCeti.CotangentBundle I M) (w : EuclideanSpace ℝ (Fin d)) (μ : ℝ) :
    psiBundleMap X z w μ =
      (WithLp.toLp 2 ((legendreMatrix X z w) *ᵥ w.ofLp) + μ • w, (1 / 2 : ℝ) * (‖w‖ ^ 2 - 1)) := by
  rfl

/-- Local chart expression of `psiBundleMap` in the preferred cotangent chart centered at `z₀`. -/
def psiMap [IsManifold I 1 M] {d : ℕ} (X : Fin d → (x : M) → TangentSpace I x)
    (z₀ : TauCeti.CotangentBundle I M) :
    (E × (E →L[ℝ] ℝ)) × (EuclideanSpace ℝ (Fin d) × ℝ) → EuclideanSpace ℝ (Fin d) × ℝ :=
  fun p ↦ psiBundleMap X ((extChartAt (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) z₀).symm p.1) p.2.1 p.2.2

lemma psiMap_def [IsManifold I 1 M] {d : ℕ} (X : Fin d → (x : M) → TangentSpace I x)
    (z₀ : TauCeti.CotangentBundle I M) :
    psiMap X z₀ = fun p ↦
      psiBundleMap X ((extChartAt (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) z₀).symm p.1) p.2.1 p.2.2 := by
  rfl

@[simp]
lemma psiMap_apply [IsManifold I 1 M] {d : ℕ} (X : Fin d → (x : M) → TangentSpace I x)
    (z₀ : TauCeti.CotangentBundle I M)
    (p : (E × (E →L[ℝ] ℝ)) × (EuclideanSpace ℝ (Fin d) × ℝ)) :
    psiMap X z₀ p =
      psiBundleMap X ((extChartAt (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) z₀).symm p.1) p.2.1 p.2.2 := by
  rfl

/-- Vanishing of `\Psi(z, w, \mu)` forces `|w| = 1` and `\mu = 0` via `R(z, w)^T w = 0`. -/
theorem psiBundleMap_snd_eq_zero [CompleteSpace E] [IsManifold I ∞ M] {d : ℕ}
    {X : Fin d → (x : M) → TangentSpace I x} (hX : ∀ i, ContMDiff I I.tangent ∞ (T% (X i)))
    {z : TauCeti.CotangentBundle I M} {w : EuclideanSpace ℝ (Fin d)} {μ : ℝ}
    (h : psiBundleMap X z w μ = 0) : ‖w‖ = 1 ∧ μ = 0 := by
  have h1 : WithLp.toLp 2 ((legendreMatrix X z w) *ᵥ w.ofLp) + μ • w = 0 := congrArg Prod.fst h
  have h2 : (1 / 2 : ℝ) * (‖w‖ ^ 2 - 1) = 0 := congrArg Prod.snd h
  have hsq : ‖w‖ ^ 2 = 1 := by linarith
  have hnorm : ‖w‖ = 1 := by nlinarith [norm_nonneg w]
  have hinner := congrArg (fun v ↦ ⟪w, v⟫_ℝ) h1
  rw [inner_add_right, inner_legendreMatrix_mulVec hX, bracketTrilinear_self_left, zero_add,
    real_inner_smul_right, real_inner_self_eq_norm_sq, hsq, mul_one, inner_zero_right] at hinner
  exact ⟨hnorm, hinner⟩

/-- Characterization of zeros of `psiBundleMap`. -/
theorem psiBundleMap_eq_zero_iff [CompleteSpace E] [IsManifold I ∞ M] {d : ℕ}
    {X : Fin d → (x : M) → TangentSpace I x} (hX : ∀ i, ContMDiff I I.tangent ∞ (T% (X i)))
    (z : TauCeti.CotangentBundle I M) (w : EuclideanSpace ℝ (Fin d)) (μ : ℝ) :
    psiBundleMap X z w μ = 0 ↔
      (legendreMatrix X z w) *ᵥ w.ofLp = 0 ∧ ‖w‖ = 1 ∧ μ = 0 := by
  constructor
  · intro h
    obtain ⟨hnorm, rfl⟩ := psiBundleMap_snd_eq_zero hX h
    have h1 : WithLp.toLp 2 ((legendreMatrix X z w) *ᵥ w.ofLp) + (0 : ℝ) • w = 0 :=
      congrArg Prod.fst h
    rw [zero_smul, add_zero] at h1
    exact ⟨congrArg WithLp.ofLp h1, hnorm, rfl⟩
  · rintro ⟨hR, hnorm, rfl⟩
    exact Prod.ext (by simp [psiBundleMap_apply, hR]) (by simp [psiBundleMap_apply, hnorm])

private lemma contDiffOn_chartField_smooth [I.Boundaryless] [IsManifold I ∞ M]
    {V : (x : M) → TangentSpace I x} (hV : ContMDiff I I.tangent ∞ (T% V)) (x₀ : M) :
    ContDiffOn ℝ ∞ (chartField I x₀ V) (extChartAt I x₀).target := by
  rw [chartField_def]
  exact ((hV.contMDiffOn (s := univ)).contDiffOn_mpullback_extChartAt_symm (x := x₀)
    (n := ∞) (m := ∞) le_rfl).congr_mono (fun _ _ ↦ rfl)
    (by rw [preimage_univ, inter_univ, (isOpen_extChartAt_target x₀).interior_eq])

private lemma cotangent_extChartAt_symm_eval_vf [I.Boundaryless] [IsManifold I 1 M]
    (z₀ : TauCeti.CotangentBundle I M) (Y : (x : M) → TangentSpace I x)
    {q_e : E} (hq : q_e ∈ (extChartAt I z₀.proj).target) (lam_e : E →L[ℝ] ℝ) :
    let z := (extChartAt (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) z₀).symm (q_e, lam_e)
    z.2 (Y z.proj) = lam_e (chartField I z₀.proj Y q_e) := by
  dsimp only
  rw [TauCeti.CotangentBundle.extChartAt_symm_apply z₀ lam_e hq]
  set x := (extChartAt I z₀.proj).symm q_e
  have hx_src : x ∈ (extChartAt I z₀.proj).source := (extChartAt I z₀.proj).map_target hq
  have hx_base : x ∈ (trivializationAt E (TangentSpace I) z₀.proj).baseSet :=
    TangentBundle.extChartAt_symm_mem_trivializationAt_baseSet hq
  change lam_e ((trivializationAt E (TangentSpace I) z₀.proj).continuousLinearMapAt ℝ x (Y x)) =
    lam_e (chartField I z₀.proj Y q_e)
  congr 1
  rw [Trivialization.continuousLinearMapAt_apply_of_mem ℝ _ hx_base]
  have hpb := VectorField.mpullbackWithin_extChartAt_symm_apply Y hx_src
  rw [(extChartAt I z₀.proj).right_inv hq, I.range_eq_univ,
    VectorField.mpullbackWithin_univ, ← chartField_apply] at hpb
  exact hpb.symm

private lemma psiMap_eq_explicit [I.Boundaryless] [CompleteSpace E] [IsManifold I ∞ M] {d : ℕ}
    {X : Fin d → (x : M) → TangentSpace I x} (hX : ∀ i, ContMDiff I I.tangent ∞ (T% (X i)))
    (z₀ : TauCeti.CotangentBundle I M)
    {p : (E × (E →L[ℝ] ℝ)) × (EuclideanSpace ℝ (Fin d) × ℝ)}
    (hp : p.1.1 ∈ (extChartAt I z₀.proj).target) :
    psiMap X z₀ p =
      (WithLp.toLp 2 (fun i : Fin d ↦ ∑ k : Fin d, ∑ j : Fin d,
          p.2.1 k * p.2.1 j * p.1.2 (chartField I z₀.proj
            (VectorField.mlieBracket I (VectorField.mlieBracket I (X k) (X i)) (X j)) p.1.1)) +
        p.2.2 • p.2.1,
      (1 / 2 : ℝ) * (‖p.2.1‖ ^ 2 - 1)) := by
  rw [psiMap_apply, psiBundleMap_apply]
  refine Prod.ext (congrArg (· + p.2.2 • p.2.1) ?_) rfl
  apply WithLp.ofLp_injective 2
  ext i
  rw [WithLp.ofLp_toLp, WithLp.ofLp_toLp, Matrix.mulVec, dotProduct]
  have hdec : p.2.1 = ∑ k : Fin d, p.2.1 k • EuclideanSpace.single k (1 : ℝ) := by
    ext m; simp [EuclideanSpace.single, Pi.single_apply]
  have hterm : ∀ j : Fin d,
      legendreMatrix X ((extChartAt (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) z₀).symm p.1) p.2.1 i j *
        p.2.1 j =
      ∑ k : Fin d, p.2.1 k * p.2.1 j * p.1.2 (chartField I z₀.proj
        (VectorField.mlieBracket I (VectorField.mlieBracket I (X k) (X i)) (X j)) p.1.1) := by
    intro j
    rw [legendreMatrix_apply]
    nth_rw 1 [hdec]
    rw [bracketTrilinear_sum_left hX, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [bracketTrilinear_smul_left hX, bracketTrilinear_def,
      show controlField X (EuclideanSpace.single k (1 : ℝ)) = X k from
        funext (controlField_single X k),
      show controlField X (EuclideanSpace.single i (1 : ℝ)) = X i from
        funext (controlField_single X i),
      show controlField X (EuclideanSpace.single j (1 : ℝ)) = X j from
        funext (controlField_single X j),
      cotangent_extChartAt_symm_eval_vf z₀ _ hp p.1.2]
    ring
  simp_rw [hterm]
  exact Finset.sum_comm

/-- The coordinate map `psiMap X z₀` is `C^∞` on `((extChartAt I z₀.proj).target ×ˢ univ) ×ˢ
univ`. -/
theorem contDiffOn_psiMap [I.Boundaryless] [CompleteSpace E] [IsManifold I ∞ M] {d : ℕ}
    {X : Fin d → (x : M) → TangentSpace I x} (hX : ∀ i, ContMDiff I I.tangent ∞ (T% (X i)))
    (z₀ : TauCeti.CotangentBundle I M) :
    ContDiffOn ℝ ∞ (psiMap X z₀) (((extChartAt I z₀.proj).target ×ˢ univ) ×ˢ univ) := by
  let U : Set ((E × (E →L[ℝ] ℝ)) × (EuclideanSpace ℝ (Fin d) × ℝ)) :=
    ((extChartAt I z₀.proj).target ×ˢ univ) ×ˢ univ
  let F_exp : (E × (E →L[ℝ] ℝ)) × (EuclideanSpace ℝ (Fin d) × ℝ) →
      EuclideanSpace ℝ (Fin d) × ℝ := fun p ↦
    (WithLp.toLp 2 (fun i : Fin d ↦ ∑ k : Fin d, ∑ j : Fin d,
        p.2.1 k * p.2.1 j * p.1.2 (chartField I z₀.proj
          (VectorField.mlieBracket I (VectorField.mlieBracket I (X k) (X i)) (X j)) p.1.1)) +
      p.2.2 • p.2.1,
    (1 / 2 : ℝ) * (‖p.2.1‖ ^ 2 - 1))
  have hF_cd : ContDiffOn ℝ ∞ F_exp U := by
    have hcoord : ∀ k i j : Fin d, ContDiffOn ℝ ∞ (fun p :
        (E × (E →L[ℝ] ℝ)) × (EuclideanSpace ℝ (Fin d) × ℝ) ↦
          p.1.2 (chartField I z₀.proj
            (VectorField.mlieBracket I (VectorField.mlieBracket I (X k) (X i)) (X j))
            p.1.1)) U := fun k i j ↦ by
      have hvf := VectorField.contMDiff_mlieBracket
        (VectorField.contMDiff_mlieBracket (hX k) (hX i)) (hX j)
      have hfst1 : ContDiffOn ℝ ∞
          (fun p : (E × (E →L[ℝ] ℝ)) × (EuclideanSpace ℝ (Fin d) × ℝ) ↦ p.1.1) U :=
        (contDiff_fst.comp contDiff_fst).contDiffOn
      exact (contDiffOn_snd.comp contDiffOn_fst (mapsTo_univ _ _)).clm_apply
        ((contDiffOn_chartField_smooth hvf z₀.proj).comp hfst1 (fun _ hp ↦ hp.1.1))
    have hsum_cd : ContDiffOn ℝ ∞ (fun p :
        (E × (E →L[ℝ] ℝ)) × (EuclideanSpace ℝ (Fin d) × ℝ) ↦
          fun i : Fin d ↦ ∑ k : Fin d, ∑ j : Fin d, p.2.1 k * p.2.1 j *
            p.1.2 (chartField I z₀.proj
              (VectorField.mlieBracket I (VectorField.mlieBracket I (X k) (X i)) (X j))
              p.1.1)) U := by
      refine contDiffOn_pi.mpr fun i ↦ ContDiffOn.sum fun k _ ↦ ContDiffOn.sum fun j _ ↦ ?_
      have hpr : ∀ m : Fin d, ContDiffOn ℝ ∞ (fun p :
          (E × (E →L[ℝ] ℝ)) × (EuclideanSpace ℝ (Fin d) × ℝ) ↦ p.2.1 m) U := fun m ↦
        ((EuclideanSpace.proj m : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ).contDiff.comp
          (contDiff_fst.comp contDiff_snd)).contDiffOn
      exact ((hpr k).mul (hpr j)).mul (hcoord k i j)
    have htoLp : ContDiff ℝ ∞
        (fun f : Fin d → ℝ ↦ (WithLp.toLp 2 f : EuclideanSpace ℝ (Fin d))) :=
      (EuclideanSpace.equiv (Fin d) ℝ).symm.toContinuousLinearEquiv.contDiff
    have hfst : ContDiffOn ℝ ∞ (fun p ↦ (F_exp p).1) U :=
      (htoLp.comp_contDiffOn hsum_cd).add
        ((contDiff_snd.comp contDiff_snd).smul (contDiff_fst.comp contDiff_snd)).contDiffOn
    have hsnd : ContDiffOn ℝ ∞ (fun p ↦ (F_exp p).2) U :=
      (contDiff_const.mul
        (((contDiff_fst.comp contDiff_snd).norm_sq ℝ).sub contDiff_const)).contDiffOn
    exact hfst.prodMk hsnd
  exact hF_cd.congr fun p hp ↦ psiMap_eq_explicit hX z₀ hp.1.1

end PsiMap

/-! ### 2. Bordered Jacobian of `\Psi` in `(w, \mu)` -/

section JacobianPsi

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]

/-- Differentiation of `y ↦ psiBundleMap X z y.1 y.2` at `(w, 0)` when `gohMap X z w = 0`
yields `borderedProdMap X z w`. -/
theorem hasFDerivAt_snd_psiBundleMap [CompleteSpace E] [IsManifold I ∞ M] {d : ℕ}
    {X : Fin d → (x : M) → TangentSpace I x} (hX : ∀ i, ContMDiff I I.tangent ∞ (T% (X i)))
    {z : TauCeti.CotangentBundle I M} {w : EuclideanSpace ℝ (Fin d)}
    (hgoh : gohMap X z w = 0) :
    HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) × ℝ ↦ psiBundleMap X z y.1 y.2)
      (borderedProdMap X z w) (w, 0) := by
  let Rlin : EuclideanSpace ℝ (Fin d) →ₗ[ℝ]
      EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
    { toFun := fun a ↦ LinearMap.toContinuousLinearMap
        { toFun := fun b ↦ WithLp.toLp 2 ((legendreMatrix X z a) *ᵥ b.ofLp)
          map_add' := fun b₁ b₂ ↦ by
            apply WithLp.ofLp_injective 2
            ext i; simp [legendreMatrix_mulVec_apply hX, bracketTrilinear_add_right hX]
          map_smul' := fun r b ↦ by
            apply WithLp.ofLp_injective 2
            ext i; simp [legendreMatrix_mulVec_apply hX, bracketTrilinear_smul_right hX] }
      map_add' := fun a₁ a₂ ↦ by
        ext b i; simp [legendreMatrix_mulVec_apply hX, bracketTrilinear_add_left hX]
      map_smul' := fun r a ↦ by
        ext b i; simp [legendreMatrix_mulVec_apply hX, bracketTrilinear_smul_left hX] }
  let Rclm := LinearMap.toContinuousLinearMap Rlin
  have hR_eval : ∀ a b, Rclm a b = WithLp.toLp 2 ((legendreMatrix X z a) *ᵥ b.ofLp) :=
    fun _ _ ↦ rfl
  have hR_vanish : ∀ m : EuclideanSpace ℝ (Fin d), Rclm m w = 0 := fun m ↦ by
    apply WithLp.ofLp_injective 2; ext i
    rw [hR_eval, WithLp.ofLp_toLp, legendreMatrix_mulVec_apply hX, WithLp.ofLp_zero, Pi.zero_apply]
    have hswap : bracketTrilinear X z m (EuclideanSpace.single i (1 : ℝ)) w =
        -z.2 (VectorField.mlieBracket I (controlField X w)
          (VectorField.mlieBracket I (controlField X m)
            (controlField X (EuclideanSpace.single i (1 : ℝ)))) z.proj) := by
      rw [bracketTrilinear_def,
        VectorField.mlieBracket_swap (V := VectorField.mlieBracket I (controlField X m) _),
        Pi.neg_apply, map_neg]
    rw [hswap, bracketTrilinear_jacobi hX, (gohMap_eq_zero_iff hX z w).mp hgoh, sub_self, neg_zero]
  have hquad : HasFDerivAt (fun w' : EuclideanSpace ℝ (Fin d) ↦ Rclm w' w') (Rclm w) w :=
    ((Rclm.hasFDerivAt.comp w (hasFDerivAt_id w)).clm_apply (hasFDerivAt_id w)).congr_fderiv
      (by ext m; simp [hR_vanish m])
  let fstL := ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin d)) ℝ
  let sndL := ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin d)) ℝ
  have hfst : HasFDerivAt
      (fun y : EuclideanSpace ℝ (Fin d) × ℝ ↦
        WithLp.toLp 2 ((legendreMatrix X z y.1) *ᵥ y.1.ofLp) + y.2 • y.1)
      ((Rclm w).comp fstL + sndL.smulRight w) (w, 0) := by
    have hq' : HasFDerivAt
        (fun y : EuclideanSpace ℝ (Fin d) × ℝ ↦
          WithLp.toLp 2 ((legendreMatrix X z y.1) *ᵥ y.1.ofLp))
        ((Rclm w).comp fstL) (w, (0 : ℝ)) :=
      hquad.comp (w, (0 : ℝ)) (hasFDerivAt_fst : HasFDerivAt Prod.fst fstL (w, (0 : ℝ)))
    have hs : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) × ℝ ↦ y.2 • y.1)
        (sndL.smulRight w) (w, (0 : ℝ)) := by
      have hs0 := (hasFDerivAt_snd : HasFDerivAt Prod.snd sndL (w, (0 : ℝ))).smul
        (hasFDerivAt_fst : HasFDerivAt Prod.fst fstL (w, (0 : ℝ)))
      convert hs0 using 1
      simp [sndL]
    exact hq'.add hs
  have hsnd : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) × ℝ ↦ (1 / 2 : ℝ) * (‖y.1‖ ^ 2 - 1))
      ((innerSL ℝ w).comp fstL) (w, 0) := by
    have hnsq : HasFDerivAt (fun w' : EuclideanSpace ℝ (Fin d) ↦ ‖w'‖ ^ 2)
        ((2 : ℝ) • innerSL ℝ w) w :=
      (((hasFDerivAt_id w).inner ℝ (hasFDerivAt_id w)).congr_of_eventuallyEq
        (Eventually.of_forall fun w' ↦ by
          simp only [id_eq, real_inner_self_eq_norm_sq])).congr_fderiv
        (by ext m; simp [two_smul, real_inner_comm])
    have hsub : HasFDerivAt (fun w' : EuclideanSpace ℝ (Fin d) ↦ (1 / 2 : ℝ) * (‖w'‖ ^ 2 - 1))
        (innerSL ℝ w) w := ((hnsq.sub_const 1).const_mul (1 / 2 : ℝ)).congr_fderiv (by ext m; simp)
    exact hsub.comp (w, (0 : ℝ)) fstL.hasFDerivAt
  have hprod_deriv : ((Rclm w).comp fstL + sndL.smulRight w).prod ((innerSL ℝ w).comp fstL) =
      borderedProdMap X z w := by
    apply ContinuousLinearMap.ext
    rintro ⟨m, α⟩
    simp [borderedProdMap_apply, hR_eval, fstL, sndL]
  exact (hfst.prodMk hsnd).congr_fderiv hprod_deriv

/-- Chart Jacobian of `y ↦ psiMap X z₀ ((q_e, lam_e), y)` at `(w, 0)` when `gohMap X z w = 0`. -/
theorem hasFDerivAt_snd_psiMap [CompleteSpace E] [IsManifold I ∞ M] {d : ℕ}
    {X : Fin d → (x : M) → TangentSpace I x} (hX : ∀ i, ContMDiff I I.tangent ∞ (T% (X i)))
    (z₀ : TauCeti.CotangentBundle I M) (q_e : E) (lam_e : E →L[ℝ] ℝ)
    {w : EuclideanSpace ℝ (Fin d)}
    (hgoh : gohMap X ((extChartAt (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) z₀).symm (q_e, lam_e)) w = 0) :
    HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) × ℝ ↦ psiMap X z₀ ((q_e, lam_e), y))
      (borderedProdMap X ((extChartAt (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) z₀).symm (q_e, lam_e)) w)
      (w, 0) :=
  hasFDerivAt_snd_psiBundleMap hX hgoh

/-- Formula for `fderiv` in `(w, μ)` of `psiMap X z₀` at `(w, 0)` when `gohMap X z w = 0`. -/
theorem fderiv_snd_psiMap_eq [CompleteSpace E] [IsManifold I ∞ M] {d : ℕ}
    {X : Fin d → (x : M) → TangentSpace I x} (hX : ∀ i, ContMDiff I I.tangent ∞ (T% (X i)))
    (z₀ : TauCeti.CotangentBundle I M) (q_e : E) (lam_e : E →L[ℝ] ℝ)
    {w : EuclideanSpace ℝ (Fin d)}
    (hgoh : gohMap X ((extChartAt (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) z₀).symm (q_e, lam_e)) w = 0) :
    fderiv ℝ (fun y : EuclideanSpace ℝ (Fin d) × ℝ ↦ psiMap X z₀ ((q_e, lam_e), y)) (w, 0) =
      borderedProdMap X ((extChartAt (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) z₀).symm (q_e, lam_e)) w :=
  (hasFDerivAt_snd_psiMap hX z₀ q_e lam_e hgoh).fderiv

/-- Along `essentialGraph`, the partial Jacobian `D_{(w, μ)} psiMap` at `(w, 0)` is invertible. -/
theorem isInvertible_fderiv_snd_psiMap_of_mem_essentialGraph [CompleteSpace E] [IsManifold I ∞ M]
    {d : ℕ} {X : Fin d → (x : M) → TangentSpace I x}
    (hX : ∀ i, ContMDiff I I.tangent ∞ (T% (X i)))
    {u : ℝ → EuclideanSpace ℝ (Fin d)} {lam : ℝ → TauCeti.CotangentBundle I M}
    {c : ℝ} (hc : 0 < c) {ζ : TauCeti.CotangentBundle I M × EuclideanSpace ℝ (Fin d)}
    (hζ : ζ ∈ essentialGraph X u lam c) (z₀ : TauCeti.CotangentBundle I M)
    (hz_src : ζ.1 ∈ (extChartAt (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) z₀).source) :
    (fderiv ℝ (fun y : EuclideanSpace ℝ (Fin d) × ℝ ↦
      psiMap X z₀ (extChartAt (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) z₀ ζ.1, y)) (ζ.2, 0)).IsInvertible := by
  have hgoh : gohMap X ζ.1 ζ.2 = 0 := (mem_essentialGraph_properties hX hζ).2.1
  have hleft := (extChartAt (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) z₀).left_inv hz_src
  set p := extChartAt (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) z₀ ζ.1
  have hgoh' : gohMap X ((extChartAt (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) z₀).symm (p.1, p.2)) ζ.2 = 0 := by
    simpa only [Prod.mk.eta, hleft] using hgoh
  have hfd := fderiv_snd_psiMap_eq hX z₀ p.1 p.2 hgoh'
  simp only [Prod.mk.eta, hleft] at hfd
  rw [hfd]
  exact isInvertible_borderedProdMap_of_mem_essentialGraph hX hc hζ

end JacobianPsi

/-! ### 3. Local smooth control branches via Quantitative IFT -/

section LocalSmoothBranch

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]

/-- Around each `t₀ ∈ [0, 1]`, the quantitative IFT yields a `C^∞` local branch `g` in cotangent
coordinates matching `continuousControl` on a neighborhood of `t₀` in `[0, 1]`. -/
theorem local_smooth_branch_chart {d : ℕ} (hd : 2 ≤ d)
    {X : Fin d → (x : M) → TangentSpace I x} (hX : ∀ i, ContMDiff I I.tangent ∞ (T% (X i)))
    {q : ℝ → M} {u : ℝ → EuclideanSpace ℝ (Fin d)} {lam : ℝ → TauCeti.CotangentBundle I M}
    (hu : IsUnitSpeedOn u 0 1) (hlam : IsAdjointLift X q u 0 1 lam)
    (hgoh : SatisfiesGoh X q lam) {c : ℝ} (hLeg : SatisfiesStrongLegendre X u lam c)
    {t₀ : ℝ} (ht₀ : t₀ ∈ Icc (0 : ℝ) 1) :
    let z₀ := lam t₀
    let p₀ := extChartAt (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) z₀ z₀
    let w₀ := continuousControl X u lam c t₀
    ∃ r > 0, ∃ ρ > 0, ∃ g : E × (E →L[ℝ] ℝ) → EuclideanSpace ℝ (Fin d) × ℝ, ∃ δ > 0,
      g p₀ = (w₀, 0) ∧
      Metric.ball p₀ r ⊆ (extChartAt I z₀.proj).target ×ˢ univ ∧
      (∀ p ∈ Metric.ball p₀ r, g p ∈ Metric.ball (w₀, 0) ρ ∧ psiMap X z₀ (p, g p) = 0 ∧
        (g p).2 = 0 ∧ ‖(g p).1‖ = 1) ∧
      (∀ p ∈ Metric.ball p₀ r, ∃! y ∈ Metric.closedBall (w₀, 0) ρ, psiMap X z₀ (p, y) = 0) ∧
      ContDiffOn ℝ ∞ g (Metric.ball p₀ r) ∧
      ∀ t ∈ Icc (0 : ℝ) 1 ∩ Ioo (t₀ - δ) (t₀ + δ),
        lam t ∈ (extChartAt (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) z₀).source ∧
        extChartAt (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) z₀ (lam t) ∈ Metric.ball p₀ r ∧
        continuousControl X u lam c t =
          (g (extChartAt (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) z₀ (lam t))).1 := by
  intro z₀ p₀ w₀
  have hc : 0 < c := by rw [satisfiesStrongLegendre_def] at hLeg; exact hLeg.1
  have hlam_cont : ContinuousOn lam (Icc (0 : ℝ) 1) := by
    rw [isAdjointLift_def] at hlam; exact hlam.2.2.2.1
  have hmem₀ : (z₀, w₀) ∈ essentialGraph X u lam c :=
    continuousControl_mem_essentialGraph hd hX hu hlam hgoh hLeg ht₀
  have hprop₀ := mem_essentialGraph_properties hX hmem₀
  let U : Set ((E × (E →L[ℝ] ℝ)) × (EuclideanSpace ℝ (Fin d) × ℝ)) :=
    ((extChartAt I z₀.proj).target ×ˢ univ) ×ˢ univ
  have hU : IsOpen U := ((isOpen_extChartAt_target z₀.proj).prod isOpen_univ).prod isOpen_univ
  have hp₀_fst : p₀.1 ∈ (extChartAt I z₀.proj).target := by
    simp only [p₀, TauCeti.CotangentBundle.extChartAt_apply]
    exact mem_extChartAt_target z₀.proj
  have hp₀_U : (p₀, (w₀, 0)) ∈ U := Set.mk_mem_prod (Set.mk_mem_prod hp₀_fst (mem_univ _))
    (mem_univ _)
  have hK₀ : ∀ ζ ∈ ({(p₀, (w₀, 0))} : Set _), psiMap X z₀ ζ = 0 := by
    rintro ζ rfl
    rw [psiMap_apply, (extChartAt (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) z₀).left_inv (mem_extChartAt_source _),
      psiBundleMap_eq_zero_iff hX]
    exact ⟨hprop₀.2.2, hprop₀.1, rfl⟩
  have hinv : ∀ ζ ∈ ({(p₀, (w₀, 0))} : Set _),
      (fderiv ℝ (fun y ↦ psiMap X z₀ (ζ.1, y)) ζ.2).IsInvertible := by
    rintro ζ rfl
    exact isInvertible_fderiv_snd_psiMap_of_mem_essentialGraph hX hc hmem₀ z₀
      (mem_extChartAt_source _)
  obtain ⟨r₁, hr₁, ρ, hρ, hift⟩ := quantitative_implicit_function_compact_finiteDimensional
    (P := E × (E →L[ℝ] ℝ)) (Y := EuclideanSpace ℝ (Fin d) × ℝ)
    (Z := EuclideanSpace ℝ (Fin d) × ℝ) (m := ∞) (by simp) hU
    (contDiffOn_psiMap hX z₀) isCompact_singleton (singleton_subset_iff.mpr hp₀_U) hK₀ hinv
  obtain ⟨_, huniq, g, hg₀, hgs, hgcd⟩ := hift (p₀, (w₀, 0)) (mem_singleton _)
  obtain ⟨r₀, hr₀, hr₀_sub⟩ := Metric.isOpen_iff.mp
    ((isOpen_extChartAt_target z₀.proj).prod isOpen_univ) p₀ (Set.mk_mem_prod hp₀_fst (mem_univ _))
  let r : ℝ := min r₁ r₀
  have hr : 0 < r := lt_min hr₁ hr₀
  have hball_sub : Metric.ball p₀ r ⊆ Metric.ball p₀ r₁ :=
    Metric.ball_subset_ball (min_le_left _ _)
  have hball_tar : Metric.ball p₀ r ⊆ (extChartAt I z₀.proj).target ×ˢ univ :=
    (Metric.ball_subset_ball (min_le_right _ _)).trans hr₀_sub
  let V : Set (TauCeti.CotangentBundle I M) :=
    (extChartAt (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) z₀).source ∩
      (extChartAt (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) z₀) ⁻¹' Metric.ball p₀ r
  have hV_open : IsOpen V :=
    (continuousOn_extChartAt z₀).isOpen_inter_preimage (isOpen_extChartAt_source z₀) isOpen_ball
  have hz₀_V : z₀ ∈ V := ⟨mem_extChartAt_source z₀, Metric.mem_ball_self hr⟩
  obtain ⟨δ₁, hδ₁, hδ₁_V⟩ := Metric.mem_nhdsWithin_iff.mp
    ((hlam_cont t₀ ht₀).preimage_mem_nhdsWithin (hV_open.mem_nhds hz₀_V))
  have hu_cont := continuousOn_continuousControl hd hX hu hlam hgoh hLeg
  obtain ⟨δ₂, hδ₂, hδ₂_ball⟩ := Metric.mem_nhdsWithin_iff.mp
    ((hu_cont t₀ ht₀).preimage_mem_nhdsWithin (Metric.ball_mem_nhds w₀ hρ))
  let δ : ℝ := min δ₁ δ₂
  refine ⟨r, hr, ρ, hρ, g, δ, lt_min hδ₁ hδ₂, hg₀, hball_tar, ?_,
    fun p hp ↦ huniq p (hball_sub hp), hgcd.mono hball_sub, fun t ht ↦ ?_⟩
  · intro p hp
    obtain ⟨hg_ball, hpsi⟩ := hgs p (hball_sub hp)
    have hpsi_b : psiBundleMap X ((extChartAt (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) z₀).symm p)
        (g p).1 (g p).2 = 0 := hpsi
    obtain ⟨hnorm, hmu⟩ := psiBundleMap_snd_eq_zero hX hpsi_b
    exact ⟨hg_ball, hpsi, hmu, hnorm⟩
  · have ht_Icc : t ∈ Icc (0 : ℝ) 1 := ht.1
    have hdt : dist t t₀ < δ := Metric.mem_ball.mpr (abs_lt.mpr (by
      have h := ht.2; exact ⟨by linarith [h.1], by linarith [h.2]⟩))
    have hlam_V : lam t ∈ V := hδ₁_V ⟨hdt.trans_le (min_le_left _ _), ht_Icc⟩
    have hu_ball : continuousControl X u lam c t ∈ Metric.ball w₀ ρ :=
      hδ₂_ball ⟨hdt.trans_le (min_le_right _ _), ht_Icc⟩
    have hmem_t := continuousControl_mem_essentialGraph hd hX hu hlam hgoh hLeg ht_Icc
    have hprop_t := mem_essentialGraph_properties hX hmem_t
    have hpsi_t : psiMap X z₀ (extChartAt (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) z₀ (lam t),
        (continuousControl X u lam c t, 0)) = 0 := by
      rw [psiMap_apply, (extChartAt (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) z₀).left_inv hlam_V.1,
        psiBundleMap_eq_zero_iff hX]
      exact ⟨hprop_t.2.2, hprop_t.1, rfl⟩
    have hcb : (continuousControl X u lam c t, (0 : ℝ)) ∈ Metric.closedBall (w₀, 0) ρ := by
      rw [Metric.mem_closedBall, Prod.dist_eq]
      exact max_le (Metric.mem_ball.mp hu_ball).le (by simp [hρ.le])
    have heq : (continuousControl X u lam c t, (0 : ℝ)) =
        g (extChartAt (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) z₀ (lam t)) :=
      (huniq _ (hball_sub hlam_V.2)).unique ⟨hcb, hpsi_t⟩
        ⟨Metric.ball_subset_closedBall (hgs _ (hball_sub hlam_V.2)).1,
          (hgs _ (hball_sub hlam_V.2)).2⟩
    exact ⟨hlam_V.1, hlam_V.2, congrArg Prod.fst heq⟩

/-- Smooth dependence of the control on the state-costate pair `z ∈ T^*M` near `lam t₀`. -/
theorem local_smooth_branch_manifold {d : ℕ} (hd : 2 ≤ d)
    {X : Fin d → (x : M) → TangentSpace I x} (hX : ∀ i, ContMDiff I I.tangent ∞ (T% (X i)))
    {q : ℝ → M} {u : ℝ → EuclideanSpace ℝ (Fin d)} {lam : ℝ → TauCeti.CotangentBundle I M}
    (hu : IsUnitSpeedOn u 0 1) (hlam : IsAdjointLift X q u 0 1 lam)
    (hgoh : SatisfiesGoh X q lam) {c : ℝ} (hLeg : SatisfiesStrongLegendre X u lam c)
    {t₀ : ℝ} (ht₀ : t₀ ∈ Icc (0 : ℝ) 1) :
    ∃ V : Set (TauCeti.CotangentBundle I M),
      IsOpen V ∧ lam t₀ ∈ V ∧
      ∃ W : TauCeti.CotangentBundle I M → EuclideanSpace ℝ (Fin d),
        ContMDiffOn (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) ∞ W V ∧
        (∀ z ∈ V, ‖W z‖ = 1 ∧ (legendreMatrix X z (W z)) *ᵥ (W z).ofLp = 0) ∧
        ∃ δ > 0, ∀ t ∈ Icc (0 : ℝ) 1 ∩ Ioo (t₀ - δ) (t₀ + δ),
          continuousControl X u lam c t = W (lam t) := by
  obtain ⟨r, hr, _, _, g, δ, hδ, _, _, hg_prop, _, hgcd, hmatch⟩ :=
    local_smooth_branch_chart hd hX hu hlam hgoh hLeg ht₀
  set z₀ := lam t₀
  set p₀ := extChartAt (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) z₀ z₀
  let V : Set (TauCeti.CotangentBundle I M) :=
    (extChartAt (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) z₀).source ∩
      (extChartAt (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) z₀) ⁻¹' Metric.ball p₀ r
  have hV_open : IsOpen V :=
    (continuousOn_extChartAt z₀).isOpen_inter_preimage (isOpen_extChartAt_source z₀) isOpen_ball
  have hz₀_V : z₀ ∈ V := ⟨mem_extChartAt_source z₀, Metric.mem_ball_self hr⟩
  let W : TauCeti.CotangentBundle I M → EuclideanSpace ℝ (Fin d) :=
    fun z ↦ (g (extChartAt (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) z₀ z)).1
  have hW_cd : ContMDiffOn (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) ∞ W V := by
    have hchart : ContMDiffOn (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) 𝓘(ℝ, E × (E →L[ℝ] ℝ)) ∞
        (extChartAt (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) z₀) V :=
      (contMDiffOn_extChartAt (I := I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) (x := z₀)).mono
        (fun z hz ↦ by simpa only [extChartAt_source] using hz.1)
    have hg1 : ContMDiffOn 𝓘(ℝ, E × (E →L[ℝ] ℝ)) 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) ∞
        (fun p ↦ (g p).1) (Metric.ball p₀ r) :=
      (contDiffOn_fst.comp hgcd (mapsTo_univ _ _)).contMDiffOn
    exact hg1.comp hchart (fun z hz ↦ hz.2)
  refine ⟨V, hV_open, hz₀_V, W, hW_cd, fun z hz ↦ ?_, δ, hδ, fun t ht ↦ (hmatch t ht).2.2⟩
  obtain ⟨_, hpsi, _, hnorm⟩ := hg_prop _ hz.2
  rw [psiMap_apply, (extChartAt (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) z₀).left_inv hz.1,
    psiBundleMap_eq_zero_iff hX] at hpsi
  exact ⟨hnorm, hpsi.1⟩

end LocalSmoothBranch

/-! ### 4. State-costate ODE and inductive smoothness bootstrap -/

section SmoothnessHelpers

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]

private lemma continuousOn_finset_sum_univ' {ι F : Type*} [Fintype ι] [NormedAddCommGroup F]
    {s : Set ℝ} {g : ι → ℝ → F} (hg : ∀ i, ContinuousOn (g i) s) :
    ContinuousOn (fun τ ↦ ∑ i : ι, g i τ) s := by
  classical
  have hsum : ∀ t : Finset ι, ContinuousOn (fun τ ↦ ∑ i ∈ t, g i τ) s := fun t ↦ by
    induction t using Finset.induction_on with
    | empty => simpa only [Finset.sum_empty] using continuousOn_const
    | insert a t ha ih =>
      have : (fun τ ↦ ∑ i ∈ insert a t, g i τ) = fun τ ↦ g a τ + ∑ i ∈ t, g i τ :=
        funext fun τ ↦ Finset.sum_insert ha
      exact this ▸ (hg a).add ih
  exact hsum Finset.univ

private lemma intervalIntegral_finset_sum_univ' {ι F : Type*} [Fintype ι] [NormedAddCommGroup F]
    [NormedSpace ℝ F] {g : ι → ℝ → F} {a b : ℝ}
    (hg : ∀ i, IntervalIntegrable (g i) volume a b) :
    ∫ τ in a..b, ∑ i : ι, g i τ = ∑ i : ι, ∫ τ in a..b, g i τ := by
  classical
  have hsum : ∀ t : Finset ι,
      ∫ τ in a..b, ∑ i ∈ t, g i τ = ∑ i ∈ t, ∫ τ in a..b, g i τ := fun t ↦ by
    induction t using Finset.induction_on with
    | empty => simp only [Finset.sum_empty, intervalIntegral.integral_zero]
    | insert i t hi ih =>
      simp only [Finset.sum_insert hi]
      have ht : IntervalIntegrable (fun τ ↦ ∑ j ∈ t, g j τ) volume a b := by
        clear ih hi; induction t using Finset.induction_on with
        | empty => simp
        | insert j t' hj iht =>
          have : (fun τ ↦ ∑ l ∈ insert j t', g l τ) = fun τ ↦ g j τ + ∑ l ∈ t', g l τ :=
            funext fun τ ↦ Finset.sum_insert hj
          exact this ▸ (hg j).add iht
      rw [intervalIntegral.integral_add (hg i) ht, ih]
  exact hsum Finset.univ

private lemma integrableOn_sum_u_smul_cont {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {d : ℕ} {u : ℝ → EuclideanSpace ℝ (Fin d)} {V : Fin d → ℝ → F} {a b : ℝ}
    (hu : IntegrableOn u (Icc a b)) (hV : ∀ i, ContinuousOn (V i) (Icc a b)) :
    IntegrableOn (fun τ ↦ ∑ i : Fin d, u τ i • V i τ) (Icc a b) := by
  refine integrable_finsetSum Finset.univ fun i _ ↦ ?_
  have hui : IntegrableOn (fun τ ↦ u τ i) (Icc a b) :=
    (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ).integrable_comp hu
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn (hV i)
  refine (hui.norm.mul_const (max B 0)).mono'
    (hui.aestronglyMeasurable.smul ((hV i).aestronglyMeasurable measurableSet_Icc)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with τ hτ
  rw [norm_smul]
  exact mul_le_mul_of_nonneg_left ((hB τ hτ).trans (le_max_left B 0)) (norm_nonneg _)

private lemma continuousOn_cotangent_apply_vf' [IsManifold I 1 M]
    {lam : ℝ → TauCeti.CotangentBundle I M} {q : ℝ → M} {a b : ℝ}
    (hcont : ContinuousOn lam (Icc a b)) (hproj : ∀ t ∈ Icc a b, (lam t).proj = q t)
    {Z : (x : M) → TangentSpace I x} (hZ : Continuous (T% Z)) :
    ContinuousOn (fun τ ↦ (lam τ).2 (Z (q τ))) (Icc a b) := by
  have hphi : ContinuousOn (fun τ ↦ (lam τ).2 (Z (lam τ).proj)) (Icc a b) := fun τ hτ ↦ by
    have hZ_c : ContinuousWithinAt (fun s ↦ (T% Z) (lam s).proj) (Icc a b) τ :=
      (hZ.comp (FiberBundle.continuous_proj _ _)).continuousAt.continuousWithinAt.comp
        (hcont τ hτ) (mapsTo_univ _ _)
    exact (continuous_snd.comp
      (Bundle.Trivial.homeomorphProd M ℝ).continuous).continuousAt.comp_continuousWithinAt
      ((hcont τ hτ).clm_bundle_apply (E₂ := Bundle.Trivial M ℝ) hZ_c)
  exact hphi.congr fun τ hτ ↦ by rw [← hproj τ hτ]

private lemma intervalIntegral_congr_ae_Icc {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f g : ℝ → F} {a b c s : ℝ} (hac : a ≤ c) (hcs : c ≤ s) (hsb : s ≤ b)
    (hae : f =ᵐ[volume.restrict (Icc a b)] g) :
    ∫ τ in c..s, f τ = ∫ τ in c..s, g τ := by
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp hae] with τ hτ hτs
  rw [uIoc_of_le hcs] at hτs
  exact hτ ⟨hac.trans hτs.1.le, hτs.2.trans hsb⟩

private lemma hasDerivWithinAt_of_eq_add_integral_Icc {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [CompleteSpace F] {z g : ℝ → F} {a b : ℝ} (hab : a ≤ b)
    (hg : ContinuousOn g (Icc a b))
    (heq : ∀ s ∈ Icc a b, z s = z a + ∫ τ in a..s, g τ) :
    ∀ s ∈ Icc a b, HasDerivWithinAt z (g s) (Icc a b) s := by
  let g_clamped : ℝ → F := fun τ ↦ g (Set.projIcc a b hab τ)
  have hg_cl : Continuous g_clamped :=
    hg.comp_continuous (continuous_subtype_val.comp (continuous_projIcc (h := hab)))
      fun τ ↦ (Set.projIcc a b hab τ).2
  intro s hs
  have hprim : HasDerivAt (fun r ↦ z a + ∫ τ in a..r, g_clamped τ) (g s) s := by
    simpa only [g_clamped, Set.projIcc_of_mem hab hs] using
      (hg_cl.integral_hasStrictDerivAt a s).hasDerivAt.const_add (z a)
  refine hprim.hasDerivWithinAt.congr (fun r hr ↦ ?_) ?_
  · rw [heq r hr]; congr 1
    exact intervalIntegral.integral_congr fun τ hτ ↦ by
      simp only [g_clamped, Set.projIcc_of_mem hab (uIcc_subset_Icc (left_mem_Icc.mpr hab) hr hτ)]
  · rw [heq s hs]; congr 1
    exact intervalIntegral.integral_congr fun τ hτ ↦ by
      simp only [g_clamped, Set.projIcc_of_mem hab (uIcc_subset_Icc (left_mem_Icc.mpr hab) hs hτ)]

private lemma mlieBracket_controlField_left' [CompleteSpace E] [IsManifold I ∞ M] {d : ℕ}
    {X : Fin d → (x : M) → TangentSpace I x} (hX : ∀ i, ContMDiff I I.tangent ∞ (T% (X i)))
    (w : EuclideanSpace ℝ (Fin d)) (Y : (x : M) → TangentSpace I x) (x : M) :
    VectorField.mlieBracket I (controlField X w) Y x =
      ∑ k : Fin d, w k • VectorField.mlieBracket I (X k) Y x := by
  classical
  have hcf : controlField X w = ∑ i : Fin d, (w i • X i) := by
    ext y; rw [controlField_apply, Finset.sum_apply]; rfl
  rw [hcf]
  suffices ∀ s : Finset (Fin d), VectorField.mlieBracket I (∑ i ∈ s, (w i • X i)) Y x =
      ∑ i ∈ s, w i • VectorField.mlieBracket I (X i) Y x from this Finset.univ
  intro s; induction s using Finset.induction_on with
  | empty => simp [VectorField.mlieBracket_zero_left]
  | insert a s ha ih =>
    have hs_d : MDiffAt (T% (∑ i ∈ s, (w i • X i))) x := by
      rw [show (T% (∑ i ∈ s, (w i • X i))) = fun y ↦ ⟨y, ∑ i ∈ s, (w i • X i) y⟩ from
        funext fun y ↦ congrArg (TotalSpace.mk' E y) (Finset.sum_apply y s _)]
      exact (ContMDiffAt.sum_section (V := TangentSpace I) fun i _ ↦
        (hX i).const_smul_section x).mdifferentiableAt (by simp)
    rw [Finset.sum_insert ha, VectorField.mlieBracket_add_left
        (((hX a).const_smul_section x).mdifferentiableAt (by simp)) hs_d,
      VectorField.mlieBracket_const_smul_left ((hX a x).mdifferentiableAt (by simp)),
      Finset.sum_insert ha, ih]

private lemma cotangent_mlieBracket_controlField' [CompleteSpace E] [IsManifold I ∞ M] {d : ℕ}
    {X : Fin d → (x : M) → TangentSpace I x} (hX : ∀ i, ContMDiff I I.tangent ∞ (T% (X i)))
    (z : TauCeti.CotangentBundle I M) (w : EuclideanSpace ℝ (Fin d))
    (Y : (x : M) → TangentSpace I x) {x : M} (hx : z.proj = x) :
    z.2 (VectorField.mlieBracket I (controlField X w) Y x) =
      ∑ k : Fin d, w k * z.2 (VectorField.mlieBracket I (X k) Y x) := by
  rcases z with ⟨p, φ⟩; dsimp only at hx; subst hx
  rw [mlieBracket_controlField_left' hX, map_sum]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [ContinuousLinearMap.map_smul, smul_eq_mul]

private lemma cotangent_comp_symmL_eq [IsManifold I 1 M] (z : TauCeti.CotangentBundle I M)
    (x₀ : M) {x : M} (hx : z.proj = x) {v : E} {w : TangentSpace I x}
    (h : (trivializationAt E (TangentSpace I) x₀).symmL ℝ x v = w) :
    (z.2 ∘L (trivializationAt E (TangentSpace I) x₀).symmL ℝ z.proj) v = z.2 w := by
  rcases z with ⟨p, φ⟩; dsimp only at hx; subst hx; exact congrArg φ h

private def stateCostateRhs (I : ModelWithCorners ℝ E H) [FiniteDimensional ℝ E]
    {d : ℕ} (X : Fin d → (x : M) → TangentSpace I x) (x₀ : M)
    (b_E : Module.Basis (Fin (Module.finrank ℝ E)) ℝ E)
    (Y : Fin (Module.finrank ℝ E) → (x : M) → TangentSpace I x) :
    EuclideanSpace ℝ (Fin d) × (E × (E →L[ℝ] ℝ)) → E × (E →L[ℝ] ℝ) := fun p ↦
  (∑ i : Fin d, p.1 i • chartField I x₀ (X i) p.2.1,
   ∑ k : Fin (Module.finrank ℝ E),
     (∑ i : Fin d, p.1 i * p.2.2
       (chartField I x₀ (VectorField.mlieBracket I (X i) (Y k)) p.2.1)) •
       LinearMap.toContinuousLinearMap (b_E.coord k))

end SmoothnessHelpers

section SmoothnessBootstrap

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]

omit [T2Space M] in
private lemma contDiffOn_stateCostateRhs {d : ℕ}
    {X : Fin d → (x : M) → TangentSpace I x} (hX : ∀ i, ContMDiff I I.tangent ∞ (T% (X i)))
    (x₀ : M) (b_E : Module.Basis (Fin (Module.finrank ℝ E)) ℝ E)
    (Y : Fin (Module.finrank ℝ E) → (x : M) → TangentSpace I x)
    (hY : ∀ k, ContMDiff I I.tangent ∞ (T% (Y k))) :
    ContDiffOn ℝ ∞ (stateCostateRhs I X x₀ b_E Y)
      (univ ×ˢ ((extChartAt I x₀).target ×ˢ univ)) := by
  let U : Set (EuclideanSpace ℝ (Fin d) × (E × (E →L[ℝ] ℝ))) :=
    univ ×ˢ ((extChartAt I x₀).target ×ˢ univ)
  have hw : ∀ i : Fin d,
      ContDiffOn ℝ ∞ (fun p : EuclideanSpace ℝ (Fin d) × (E × (E →L[ℝ] ℝ)) ↦ p.1 i) U := fun i ↦
    ((EuclideanSpace.proj i : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ).contDiff.comp
      contDiff_fst).contDiffOn
  have hfst : ContDiffOn ℝ ∞ (fun p ↦ (stateCostateRhs I X x₀ b_E Y p).1) U := by
    dsimp only [stateCostateRhs]
    refine ContDiffOn.sum fun i _ ↦ (hw i).smul <|
      (contDiffOn_chartField_smooth (hX i) x₀).comp
        (contDiffOn_fst.comp contDiffOn_snd (mapsTo_univ _ _)) (fun _ hp ↦ hp.2.1)
  have hsnd : ContDiffOn ℝ ∞ (fun p ↦ (stateCostateRhs I X x₀ b_E Y p).2) U := by
    dsimp only [stateCostateRhs]
    refine ContDiffOn.sum fun k _ ↦ ?_
    exact (ContDiffOn.sum fun i _ ↦ (hw i).mul <|
      (contDiffOn_snd.comp contDiffOn_snd (mapsTo_univ _ _)).clm_apply <|
        (contDiffOn_chartField_smooth (VectorField.contMDiff_mlieBracket (hX i) (hY k)) x₀).comp
          (contDiffOn_fst.comp contDiffOn_snd (mapsTo_univ _ _)) (fun _ hp ↦ hp.2.1)).smul
      contDiffOn_const
  exact hfst.prodMk hsnd

private lemma local_stateCostate_chart_ode {d : ℕ} (hd : 2 ≤ d)
    {X : Fin d → (x : M) → TangentSpace I x} (hX : ∀ i, ContMDiff I I.tangent ∞ (T% (X i)))
    {q₀ : M} {q : ℝ → M} {u : ℝ → EuclideanSpace ℝ (Fin d)} {lam : ℝ → TauCeti.CotangentBundle I M}
    (hq : IsControlledCurve X q₀ u 0 1 q) (hu : IsUnitSpeedOn u 0 1)
    (hlam : IsAdjointLift X q u 0 1 lam) (hgoh : SatisfiesGoh X q lam)
    {c : ℝ} (hLeg : SatisfiesStrongLegendre X u lam c)
    {t₀ : ℝ} (ht₀ : t₀ ∈ Icc (0 : ℝ) 1) :
    let x₀ := q t₀
    let z₀ := lam t₀
    let b_E := Module.finBasis ℝ E
    ∃ Y : Fin (Module.finrank ℝ E) → (x : M) → TangentSpace I x,
      (∀ k, ContMDiff I I.tangent ∞ (T% (Y k))) ∧
      ∃ a' b', a' < b' ∧ Icc a' b' ⊆ Icc (0 : ℝ) 1 ∧ t₀ ∈ Icc a' b' ∧
        Icc a' b' ∈ 𝓝[Icc (0 : ℝ) 1] t₀ ∧
      ∃ g : E × (E →L[ℝ] ℝ) → EuclideanSpace ℝ (Fin d) × ℝ, ∃ r > 0,
        Metric.ball (extChartAt (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) z₀ z₀) r ⊆
          (extChartAt I x₀).target ×ˢ univ ∧
        ContDiffOn ℝ ∞ g (Metric.ball (extChartAt (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) z₀ z₀) r) ∧
        (∀ p ∈ Metric.ball (extChartAt (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) z₀ z₀) r, ‖(g p).1‖ = 1) ∧
        (∀ s ∈ Icc a' b',
          q s ∈ (extChartAt I x₀).source ∧
          lam s ∈ (extChartAt (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) z₀).source ∧
          extChartAt (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) z₀ (lam s) ∈
            Metric.ball (extChartAt (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) z₀ z₀) r ∧
          continuousControl X u lam c s =
            (g (extChartAt (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) z₀ (lam s))).1) ∧
        ContinuousOn (fun s ↦ extChartAt (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) z₀ (lam s)) (Icc a' b') ∧
        ∀ s ∈ Icc a' b', HasDerivWithinAt
          (fun τ ↦ extChartAt (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) z₀ (lam τ))
          (stateCostateRhs I X x₀ b_E Y (continuousControl X u lam c s,
            extChartAt (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) z₀ (lam s))) (Icc a' b') s := by
  intro x₀ z₀ b_E
  have hx₀_proj : z₀.proj = x₀ := (isAdjointLift_def X q u 0 1 lam).mp hlam |>.2.2.1 t₀ ht₀
  set e := trivializationAt E (TangentSpace I) x₀
  obtain ⟨Y, hY, hY_ev⟩ := e.exists_contMDiff_eventuallyEq_localFrame (I := I) b_E
    (FiberBundle.mem_baseSet_trivializationAt' x₀)
  obtain ⟨W, hW_sub, hW_open, hx₀_W⟩ := mem_nhds_iff.mp <| Filter.inter_mem
    (e.open_baseSet.mem_nhds (FiberBundle.mem_baseSet_trivializationAt' x₀))
    (Filter.eventually_all.mpr hY_ev)
  obtain ⟨r, hr, _, _, g, δ₁, hδ₁, _, hball_tar, hg_prop, _, hgcd, hmatch⟩ :=
    local_smooth_branch_chart hd hX hu hlam hgoh hLeg ht₀
  have hq_cont : ContinuousOn q (Icc (0 : ℝ) 1) :=
    (isControlledCurve_iff X q₀ u 0 1 q).mp hq |>.2.2.2.1
  obtain ⟨δ₂, hδ₂, hq_W⟩ := Metric.mem_nhdsWithin_iff.mp
    ((hq_cont t₀ ht₀).preimage_mem_nhdsWithin (hW_open.mem_nhds hx₀_W))
  let δ : ℝ := min δ₁ δ₂
  have hδ : 0 < δ := lt_min hδ₁ hδ₂
  let a' : ℝ := max (0 : ℝ) (t₀ - δ / 2)
  let b' : ℝ := min (1 : ℝ) (t₀ + δ / 2)
  have ha'b' : a' < b' :=
    max_lt (lt_min zero_lt_one (by linarith [ht₀.1])) (lt_min (by linarith [ht₀.2]) (by linarith))
  have hsub_Icc : Icc a' b' ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc (le_max_left _ _) (min_le_left _ _)
  have ht₀_mem : t₀ ∈ Icc a' b' := ⟨max_le ht₀.1 (by linarith), le_min ht₀.2 (by linarith)⟩
  have hnhds_mem : Icc a' b' ∈ 𝓝[Icc (0 : ℝ) 1] t₀ :=
    mem_nhdsWithin.mpr ⟨Ioo (t₀ - δ / 2) (t₀ + δ / 2), isOpen_Ioo,
      ⟨by linarith, by linarith⟩, fun _ hτ ↦ ⟨max_le hτ.2.1 hτ.1.1.le, le_min hτ.2.2 hτ.1.2.le⟩⟩
  have hdist_lt : ∀ τ ∈ Icc a' b', dist τ t₀ < δ := fun τ hτ ↦ by
    rw [Real.dist_eq, abs_lt]
    exact ⟨by linarith [hτ.1, le_max_right (0 : ℝ) (t₀ - δ / 2)],
      by linarith [hτ.2, min_le_right (1 : ℝ) (t₀ + δ / 2)]⟩
  have hI_δ₁ : ∀ τ ∈ Icc a' b', τ ∈ Icc (0 : ℝ) 1 ∩ Ioo (t₀ - δ₁) (t₀ + δ₁) := fun τ hτ ↦ by
    have hd1 := (hdist_lt τ hτ).trans_le (min_le_left _ _)
    rw [Real.dist_eq, abs_lt] at hd1
    exact ⟨hsub_Icc hτ, ⟨by linarith [hd1.1], by linarith [hd1.2]⟩⟩
  have hq_mem_W : ∀ τ ∈ Icc a' b', q τ ∈ W := fun τ hτ ↦
    hq_W ⟨(hdist_lt τ hτ).trans_le (min_le_right _ _), hsub_Icc hτ⟩
  have hq_src : ∀ τ ∈ Icc a' b', q τ ∈ (extChartAt I x₀).source := fun τ hτ ↦ by
    rw [extChartAt_source, ← TangentBundle.trivializationAt_baseSet (I := I)]
    exact (hW_sub (hq_mem_W τ hτ)).1
  have hu_ae : u =ᵐ[volume.restrict (Icc (0 : ℝ) 1)] continuousControl X u lam c :=
    (continuousControl_ae_eq hd hX hu hlam hgoh hLeg).symm
  have hq_ubar : IsControlledCurve X q₀ (continuousControl X u lam c) 0 1 q := hq.congr_ae hu_ae
  rcases (isAdjointLift_def X q u 0 1 lam).mp hlam with ⟨_, hu_lp, hlam_proj, hlam_cont, hlam_int⟩
  have hu_int : IntegrableOn u (Icc (0 : ℝ) 1) := hu_lp.integrable one_le_two
  have hu_bar_cont := continuousOn_continuousControl hd hX hu hlam hgoh hLeg
  let z_coord : ℝ → E × (E →L[ℝ] ℝ) := fun τ ↦ extChartAt (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) z₀ (lam τ)
  have hzc_cont : ContinuousOn z_coord (Icc a' b') :=
    (continuousOn_extChartAt z₀).comp (hlam_cont.mono hsub_Icc) fun τ hτ ↦ by
      simpa only [extChartAt_source] using (hmatch τ (hI_δ₁ τ hτ)).1
  have hzc_fst : ∀ τ ∈ Icc a' b', (z_coord τ).1 = extChartAt I x₀ (q τ) := fun τ hτ ↦ by
    simp only [z_coord, TauCeti.CotangentBundle.extChartAt_apply, hx₀_proj,
      hlam_proj τ (hsub_Icc hτ)]
  have hzc_snd : ∀ τ ∈ Icc a' b',
      (z_coord τ).2 = (lam τ).2 ∘L e.symmL ℝ (lam τ).proj := fun τ _ ↦ by
    simp only [z_coord, TauCeti.CotangentBundle.extChartAt_apply, hx₀_proj, e]
  let phi : Fin (Module.finrank ℝ E) → (E →L[ℝ] ℝ) := fun k ↦
    LinearMap.toContinuousLinearMap (b_E.coord k)
  let F_q : ℝ → E := fun τ ↦ ∑ i : Fin d, continuousControl X u lam c τ i •
    chartField I x₀ (X i) (z_coord τ).1
  let F_pk : Fin (Module.finrank ℝ E) → ℝ → ℝ := fun k τ ↦
    ∑ i : Fin d, continuousControl X u lam c τ i *
      (z_coord τ).2 (chartField I x₀ (VectorField.mlieBracket I (X i) (Y k)) (z_coord τ).1)
  let F_p : ℝ → (E →L[ℝ] ℝ) := fun τ ↦ ∑ k, F_pk k τ • phi k
  have hzc1_cont : ContinuousOn (fun τ ↦ (z_coord τ).1) (Icc a' b') :=
    continuousOn_fst.comp hzc_cont (mapsTo_univ _ _)
  have hzc1_maps : MapsTo (fun τ ↦ (z_coord τ).1) (Icc a' b') (extChartAt I x₀).target :=
    fun τ hτ ↦ by dsimp only; rw [hzc_fst τ hτ]; exact (extChartAt I x₀).map_source (hq_src τ hτ)
  have hu_comp_cont : ∀ i : Fin d, ContinuousOn (fun τ ↦ continuousControl X u lam c τ i)
      (Icc a' b') := fun i ↦
    (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ).continuous.comp_continuousOn
      (hu_bar_cont.mono hsub_Icc)
  have hF_q_cont : ContinuousOn F_q (Icc a' b') := continuousOn_finset_sum_univ' fun i ↦
    (hu_comp_cont i).smul ((contDiffOn_chartField_smooth (hX i) x₀).continuousOn.comp
      hzc1_cont hzc1_maps)
  have hF_pk_cont : ∀ k, ContinuousOn (F_pk k) (Icc a' b') := fun k ↦
    continuousOn_finset_sum_univ' fun i ↦ (hu_comp_cont i).mul
      ((continuousOn_snd.comp hzc_cont (mapsTo_univ _ _)).clm_apply
        ((contDiffOn_chartField_smooth (VectorField.contMDiff_mlieBracket (hX i) (hY k))
          x₀).continuousOn.comp hzc1_cont hzc1_maps))
  have hF_p_cont : ContinuousOn F_p (Icc a' b') :=
    continuousOn_finset_sum_univ' fun k ↦ (hF_pk_cont k).smul continuousOn_const
  refine ⟨Y, hY, a', b', ha'b', hsub_Icc, ht₀_mem, hnhds_mem, g, r, hr,
    by rw [← hx₀_proj]; exact hball_tar, hgcd, fun p hp ↦ (hg_prop p hp).2.2.2,
    fun s hs ↦ ⟨hq_src s hs, (hmatch s (hI_δ₁ s hs)).1, (hmatch s (hI_δ₁ s hs)).2.1,
      (hmatch s (hI_δ₁ s hs)).2.2⟩, hzc_cont, ?_⟩
  refine hasDerivWithinAt_of_eq_add_integral_Icc ha'b'.le (hF_q_cont.prodMk hF_p_cont)
    fun s hs ↦ ?_
  have hq_eq := extChartAt_controlledCurve_eq_add_integral hX x₀ hq_ubar
    (hsub_Icc (left_mem_Icc.mpr ha'b'.le)).1 hs.1 (hsub_Icc hs).2
    (fun τ hτ ↦ hq_src τ ⟨hτ.1, hτ.2.trans hs.2⟩) s ⟨hs.1, le_rfl⟩
  have hF_p_iv : IntervalIntegrable F_p volume a' s :=
    (hF_p_cont.mono (Icc_subset_Icc_right hs.2)).intervalIntegrable_of_Icc hs.1
  have hF_pair_iv : IntervalIntegrable (fun τ ↦ (F_q τ, F_p τ)) volume a' s :=
    ((hF_q_cont.prodMk hF_p_cont).mono (Icc_subset_Icc_right hs.2)).intervalIntegrable_of_Icc hs.1
  dsimp only [stateCostateRhs]
  rw [show ∫ τ in a'..s, (F_q τ, F_p τ) = (∫ τ in a'..s, F_q τ, ∫ τ in a'..s, F_p τ) from
    Prod.ext ((ContinuousLinearMap.fst ℝ E (E →L[ℝ] ℝ)).intervalIntegral_comp_comm hF_pair_iv).symm
      ((ContinuousLinearMap.snd ℝ E (E →L[ℝ] ℝ)).intervalIntegral_comp_comm hF_pair_iv).symm]
  refine Prod.ext ?_ ?_
  · rw [Prod.fst_add, hzc_fst s hs, hzc_fst a' (left_mem_Icc.mpr ha'b'.le)]
    exact hq_eq.trans (congrArg _ (intervalIntegral.integral_congr fun τ hτ ↦
      Finset.sum_congr rfl fun i _ ↦ by
        rw [hzc_fst τ (uIcc_subset_Icc (left_mem_Icc.mpr ha'b'.le) hs hτ)]))
  · rw [Prod.snd_add]; ext v
    dsimp only
    rw [add_apply, hzc_snd s hs, hzc_snd a' (left_mem_Icc.mpr ha'b'.le)]
    rw [show (∫ τ in a'..s, F_p τ) v = ∫ τ in a'..s, F_p τ v from
      ((ContinuousLinearMap.apply ℝ ℝ v : (E →L[ℝ] ℝ) →L[ℝ] ℝ).intervalIntegral_comp_comm
        hF_p_iv).symm]
    have hbasis_sum : ∀ f : E →L[ℝ] ℝ, f v = ∑ k, b_E.repr v k * f (b_E k) := fun f ↦ by
      conv_lhs => rw [← b_E.sum_repr v]
      rw [map_sum]; exact Finset.sum_congr rfl fun k _ ↦ by rw [map_smul, smul_eq_mul]
    have hFp_eval : ∀ τ, F_p τ v = ∑ k, b_E.repr v k * F_pk k τ := fun τ ↦ by
      simp only [F_p, sum_apply, smul_apply, smul_eq_mul, phi,
        LinearMap.coe_toContinuousLinearMap', b_E.coord_apply]
      exact Finset.sum_congr rfl fun k _ ↦ mul_comm _ _
    have hF_pk_iv : ∀ k, IntervalIntegrable (F_pk k) volume a' s := fun k ↦
      (hF_pk_cont k).mono (Icc_subset_Icc_right hs.2) |>.intervalIntegrable_of_Icc hs.1
    rw [hbasis_sum ((lam s).2 ∘L e.symmL ℝ (lam s).proj),
      hbasis_sum ((lam a').2 ∘L e.symmL ℝ (lam a').proj),
      show (∫ τ in a'..s, F_p τ v) = ∑ k, b_E.repr v k * ∫ τ in a'..s, F_pk k τ by
        simp_rw [hFp_eval]
        rw [intervalIntegral_finset_sum_univ' fun k ↦ (hF_pk_iv k).const_mul _]
        exact Finset.sum_congr rfl fun k _ ↦ intervalIntegral.integral_const_mul _ _,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← mul_add]; congr 1
    have hY_at : ∀ τ ∈ Icc a' b',
        ((lam τ).2 ∘L e.symmL ℝ (lam τ).proj) (b_E k) = (lam τ).2 (Y k (q τ)) := fun τ hτ ↦
      cotangent_comp_symmL_eq (lam τ) x₀ (hlam_proj τ (hsub_Icc hτ)) <| by
        rw [TauCeti.Manifold.symmL_basis_eq_localFrame b_E (hW_sub (hq_mem_W τ hτ)).1 k]
        exact ((hW_sub (hq_mem_W τ hτ)).2 k).symm
    rw [hY_at s hs, hY_at a' (left_mem_Icc.mpr ha'b'.le)]
    have hint_u : IntegrableOn
        (fun τ ↦ (lam τ).2 (VectorField.mlieBracket I (controlField X (u τ)) (Y k) (q τ)))
        (Icc (0 : ℝ) 1) :=
      (integrableOn_sum_u_smul_cont hu_int fun i ↦ continuousOn_cotangent_apply_vf' hlam_cont
        hlam_proj (VectorField.contMDiff_mlieBracket (hX i) (hY k)).continuous).congr
        ((ae_restrict_iff' measurableSet_Icc).mpr (Eventually.of_forall fun τ hτ ↦
          (cotangent_mlieBracket_controlField' hX (lam τ) (u τ) (Y k)
            (hlam_proj τ hτ)).symm))
    have ha'_Icc := hsub_Icc (left_mem_Icc.mpr ha'b'.le)
    have hadj := intervalIntegral.integral_add_adjacent_intervals
      ((intervalIntegrable_iff_integrableOn_Icc_of_le ha'_Icc.1).mpr
        (hint_u.mono_set (Icc_subset_Icc_right ha'_Icc.2)))
      ((intervalIntegrable_iff_integrableOn_Icc_of_le hs.1).mpr
        (hint_u.mono_set (Icc_subset_Icc ha'_Icc.1 (hsub_Icc hs).2)))
    have hs_int := hlam_int (Y k) (hY k) s (hsub_Icc hs)
    have ha_int := hlam_int (Y k) (hY k) a' ha'_Icc
    have heq_u : ∫ τ in a'..s,
        (lam τ).2 (VectorField.mlieBracket I (controlField X (u τ)) (Y k) (q τ)) =
        ∫ τ in a'..s, F_pk k τ := by
      refine intervalIntegral_congr_ae_Icc le_rfl hs.1 hs.2 ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc,
        ae_restrict_of_ae_restrict_of_subset hsub_Icc hu_ae] with τ hτ huτ
      rw [cotangent_mlieBracket_controlField' hX (lam τ) (u τ) (Y k)
        (hlam_proj τ (hsub_Icc hτ)), huτ]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [hzc_snd τ hτ, hzc_fst τ hτ]; congr 1
      have hpb := VectorField.mpullbackWithin_extChartAt_symm_apply
        (VectorField.mlieBracket I (X i) (Y k)) (hq_src τ hτ)
      rw [I.range_eq_univ, VectorField.mpullbackWithin_univ, ← chartField_apply] at hpb
      have hclm := congrArg (e.symmL ℝ (q τ)) hpb
      rw [← Trivialization.continuousLinearMapAt_apply_of_mem ℝ e (hW_sub (hq_mem_W τ hτ)).1,
        e.symmL_continuousLinearMapAt (hW_sub (hq_mem_W τ hτ)).1] at hclm
      exact (cotangent_comp_symmL_eq (lam τ) x₀ (hlam_proj τ (hsub_Icc hτ)) hclm).symm
    linarith

private lemma local_smooth_chart_boot {d : ℕ} (hd : 2 ≤ d)
    {X : Fin d → (x : M) → TangentSpace I x} (hX : ∀ i, ContMDiff I I.tangent ∞ (T% (X i)))
    {q₀ : M} {q : ℝ → M} {u : ℝ → EuclideanSpace ℝ (Fin d)} {lam : ℝ → TauCeti.CotangentBundle I M}
    (hq : IsControlledCurve X q₀ u 0 1 q) (hu : IsUnitSpeedOn u 0 1)
    (hlam : IsAdjointLift X q u 0 1 lam) (hgoh : SatisfiesGoh X q lam)
    {c : ℝ} (hLeg : SatisfiesStrongLegendre X u lam c)
    {t₀ : ℝ} (ht₀ : t₀ ∈ Icc (0 : ℝ) 1) :
    ∃ a' b', Icc a' b' ⊆ Icc (0 : ℝ) 1 ∧ t₀ ∈ Icc a' b' ∧ Icc a' b' ∈ 𝓝[Icc (0 : ℝ) 1] t₀ ∧
      (∀ s ∈ Icc a' b', lam s ∈ (extChartAt (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) (lam t₀)).source) ∧
      ContDiffOn ℝ ∞ (continuousControl X u lam c) (Icc a' b') ∧
      ContDiffOn ℝ ∞ (fun τ ↦ extChartAt (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) (lam t₀) (lam τ))
        (Icc a' b') := by
  obtain ⟨Y, hY, a', b', ha'b', hsub_Icc, ht₀_mem, hnhds_mem, g, _, _, hball_tar, hgcd, _,
    hmatch, hzc_cont, hzc_deriv⟩ :=
    local_stateCostate_chart_ode hd hX hq hu hlam hgoh hLeg ht₀
  let z_coord : ℝ → E × (E →L[ℝ] ℝ) := fun τ ↦
    extChartAt (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) (lam t₀) (lam τ)
  have hu_bar_cont := continuousOn_continuousControl hd hX hu hlam hgoh hLeg
  have hboot : ∀ n : ℕ, ContDiffOn ℝ n (continuousControl X u lam c) (Icc a' b') ∧
      ContDiffOn ℝ n z_coord (Icc a' b') := fun n ↦ by
    induction n with
    | zero => exact ⟨contDiffOn_zero.mpr (hu_bar_cont.mono hsub_Icc), contDiffOn_zero.mpr hzc_cont⟩
    | succ n ih =>
      have hz_diff : DifferentiableOn ℝ z_coord (Icc a' b') := fun s hs ↦
        (hzc_deriv s hs).differentiableWithinAt
      have hderiv_n : ContDiffOn ℝ n (derivWithin z_coord (Icc a' b')) (Icc a' b') :=
        (((contDiffOn_stateCostateRhs hX (q t₀) (Module.finBasis ℝ E) Y hY).of_le
          (by simp : (n : ℕ∞ω) ≤ ∞)).comp (ih.1.prodMk ih.2) fun s hs ↦
            ⟨mem_univ _, hball_tar (hmatch s hs).2.2.1⟩).congr fun s hs ↦
          (hzc_deriv s hs).derivWithin (uniqueDiffOn_Icc ha'b' s hs)
      have hz_n1 : ContDiffOn ℝ ((n : ℕ∞ω) + 1) z_coord (Icc a' b') :=
        (contDiffOn_succ_iff_derivWithin (uniqueDiffOn_Icc ha'b')).mpr
          ⟨hz_diff, fun h ↦ by simp at h, hderiv_n⟩
      have hu_n1 : ContDiffOn ℝ ((n : ℕ∞ω) + 1) (continuousControl X u lam c) (Icc a' b') :=
        (((contDiffOn_fst.comp hgcd (mapsTo_univ _ _)).of_le
          (by simp : ((n : ℕ∞ω) + 1) ≤ ∞)).comp hz_n1 fun s hs ↦ (hmatch s hs).2.2.1).congr
          fun s hs ↦ (hmatch s hs).2.2.2
      exact ⟨by simpa only [Nat.cast_add, Nat.cast_one] using hu_n1,
        by simpa only [Nat.cast_add, Nat.cast_one] using hz_n1⟩
  exact ⟨a', b', hsub_Icc, ht₀_mem, hnhds_mem, fun s hs ↦ (hmatch s hs).2.1,
    contDiffOn_infty.mpr fun n ↦ (hboot n).1, contDiffOn_infty.mpr fun n ↦ (hboot n).2⟩

/-- Pointwise `C^k` regularity of `continuousControl` on `[0, 1]` for every `k : ℕ`. -/
theorem contDiffWithinAt_continuousControl_of_mem {d : ℕ} (hd : 2 ≤ d)
    {X : Fin d → (x : M) → TangentSpace I x} (hX : ∀ i, ContMDiff I I.tangent ∞ (T% (X i)))
    {q₀ : M} {q : ℝ → M} {u : ℝ → EuclideanSpace ℝ (Fin d)} {lam : ℝ → TauCeti.CotangentBundle I M}
    (hq : IsControlledCurve X q₀ u 0 1 q) (hu : IsUnitSpeedOn u 0 1)
    (hlam : IsAdjointLift X q u 0 1 lam) (hgoh : SatisfiesGoh X q lam)
    {c : ℝ} (hLeg : SatisfiesStrongLegendre X u lam c)
    {t₀ : ℝ} (ht₀ : t₀ ∈ Icc (0 : ℝ) 1) (k : ℕ) :
    ContDiffWithinAt ℝ k (continuousControl X u lam c) (Icc (0 : ℝ) 1) t₀ := by
  obtain ⟨_, _, _, ht₀_mem, hnhds_mem, _, hu_infty, _⟩ :=
    local_smooth_chart_boot hd hX hq hu hlam hgoh hLeg ht₀
  exact ((hu_infty.of_le (by simp : (k : ℕ∞ω) ≤ ∞)) t₀ ht₀_mem).mono_of_mem_nhdsWithin hnhds_mem

/-- **Smoothness of strong-Legendre abnormal controls**:
`continuousControl X u lam c` is `C^∞` on `[0, 1]`. -/
theorem contDiffOn_continuousControl {d : ℕ} (hd : 2 ≤ d)
    {X : Fin d → (x : M) → TangentSpace I x} (hX : ∀ i, ContMDiff I I.tangent ∞ (T% (X i)))
    {q₀ : M} {q : ℝ → M} {u : ℝ → EuclideanSpace ℝ (Fin d)} {lam : ℝ → TauCeti.CotangentBundle I M}
    (hq : IsControlledCurve X q₀ u 0 1 q) (hu : IsUnitSpeedOn u 0 1)
    (hlam : IsAdjointLift X q u 0 1 lam) (hgoh : SatisfiesGoh X q lam)
    {c : ℝ} (hLeg : SatisfiesStrongLegendre X u lam c) :
    ContDiffOn ℝ ∞ (continuousControl X u lam c) (Icc (0 : ℝ) 1) :=
  contDiffOn_infty.mpr fun k _ ht₀ ↦
    contDiffWithinAt_continuousControl_of_mem hd hX hq hu hlam hgoh hLeg ht₀ k

/-- Smoothness of the abnormal adjoint lift `lam : [0, 1] → T^*M`. -/
theorem contMDiffOn_adjointLift_of_strongLegendre {d : ℕ} (hd : 2 ≤ d)
    {X : Fin d → (x : M) → TangentSpace I x} (hX : ∀ i, ContMDiff I I.tangent ∞ (T% (X i)))
    {q₀ : M} {q : ℝ → M} {u : ℝ → EuclideanSpace ℝ (Fin d)} {lam : ℝ → TauCeti.CotangentBundle I M}
    (hq : IsControlledCurve X q₀ u 0 1 q) (hu : IsUnitSpeedOn u 0 1)
    (hlam : IsAdjointLift X q u 0 1 lam) (hgoh : SatisfiesGoh X q lam)
    {c : ℝ} (hLeg : SatisfiesStrongLegendre X u lam c) :
    ContMDiffOn 𝓘(ℝ) (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞ lam (Icc (0 : ℝ) 1) := by
  intro t₀ ht₀
  obtain ⟨_, _, _, ht₀_mem, hnhds_mem, hlam_src, _, hzc_infty⟩ :=
    local_smooth_chart_boot hd hX hq hu hlam hgoh hLeg ht₀
  have hsymm := contMDiffOn_extChartAt_symm (I := I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) (n := ∞) (lam t₀)
  have hcomp := (hsymm.comp hzc_infty.contMDiffOn fun s hs ↦
    (extChartAt (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) (lam t₀)).map_source (hlam_src s hs)).congr
    fun s hs ↦ ((extChartAt (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) (lam t₀)).left_inv (hlam_src s hs)).symm
  exact (hcomp t₀ ht₀_mem).mono_of_mem_nhdsWithin hnhds_mem

/-- Smoothness of the controlled trajectory `q : [0, 1] → M`. -/
theorem contMDiffOn_controlledCurve_of_strongLegendre {d : ℕ} (hd : 2 ≤ d)
    {X : Fin d → (x : M) → TangentSpace I x} (hX : ∀ i, ContMDiff I I.tangent ∞ (T% (X i)))
    {q₀ : M} {q : ℝ → M} {u : ℝ → EuclideanSpace ℝ (Fin d)} {lam : ℝ → TauCeti.CotangentBundle I M}
    (hq : IsControlledCurve X q₀ u 0 1 q) (hu : IsUnitSpeedOn u 0 1)
    (hlam : IsAdjointLift X q u 0 1 lam) (hgoh : SatisfiesGoh X q lam)
    {c : ℝ} (hLeg : SatisfiesStrongLegendre X u lam c) :
    ContMDiffOn 𝓘(ℝ) I ∞ q (Icc (0 : ℝ) 1) := by
  have hlam_proj : ∀ t ∈ Icc (0 : ℝ) 1, (lam t).proj = q t :=
    (isAdjointLift_def X q u 0 1 lam).mp hlam |>.2.2.1
  have hlam_cd := contMDiffOn_adjointLift_of_strongLegendre hd hX hq hu hlam hgoh hLeg
  exact ((Bundle.contMDiff_proj _).comp_contMDiffOn hlam_cd).congr fun t ht ↦ (hlam_proj t ht).symm

end SmoothnessBootstrap

/-! ### 5. Theorem A (`theoremA_regularity`) and smooth unit-speed extension near `t = 0` -/

section TheoremA

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]

omit [I.Boundaryless] in
/-- At every `t ∈ [0, 1]`, `continuousControl X u lam c t` lies in `ker B(lam t)`. -/
theorem gohMap_continuousControl_eq_zero {d : ℕ} (hd : 2 ≤ d)
    {X : Fin d → (x : M) → TangentSpace I x} (hX : ∀ i, ContMDiff I I.tangent ∞ (T% (X i)))
    {q : ℝ → M} {u : ℝ → EuclideanSpace ℝ (Fin d)} {lam : ℝ → TauCeti.CotangentBundle I M}
    (hu : IsUnitSpeedOn u 0 1) (hlam : IsAdjointLift X q u 0 1 lam)
    (hgoh : SatisfiesGoh X q lam) {c : ℝ} (hLeg : SatisfiesStrongLegendre X u lam c)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    gohMap X (lam t) (continuousControl X u lam c t) = 0 :=
  (mem_essentialGraph_properties hX
    (continuousControl_mem_essentialGraph hd hX hu hlam hgoh hLeg ht)).2.1

omit [I.Boundaryless] in
/-- At every `t ∈ [0, 1]`, the Legendre form of `continuousControl X u lam c t` is `c`-coercive
on `ū(t)⊥`. -/
theorem legendreFormAt_continuousControl_ge {d : ℕ} (hd : 2 ≤ d)
    {X : Fin d → (x : M) → TangentSpace I x} (hX : ∀ i, ContMDiff I I.tangent ∞ (T% (X i)))
    {q : ℝ → M} {u : ℝ → EuclideanSpace ℝ (Fin d)} {lam : ℝ → TauCeti.CotangentBundle I M}
    (hu : IsUnitSpeedOn u 0 1) (hlam : IsAdjointLift X q u 0 1 lam)
    (hgoh : SatisfiesGoh X q lam) {c : ℝ} (hLeg : SatisfiesStrongLegendre X u lam c)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) {y : EuclideanSpace ℝ (Fin d)}
    (hy : ⟪y, continuousControl X u lam c t⟫_ℝ = 0) :
    c * ‖y‖ ^ 2 ≤ legendreFormAt X (lam t) (continuousControl X u lam c t) y :=
  legendreFormAt_ge_of_mem_essentialGraph hX
    (continuousControl_mem_essentialGraph hd hX hu hlam hgoh hLeg ht) hy

omit [I.Boundaryless] in
/-- Pointwise characterization in Theorem A: `continuousControl X u lam c t` is the unique unit
vector in `ker B(lam t)` whose Legendre form is strictly positive on `w⊥ \ {0}`. -/
theorem eq_continuousControl_of_gohMap_eq_zero_of_pos {d : ℕ} (hd : 2 ≤ d)
    {X : Fin d → (x : M) → TangentSpace I x} (hX : ∀ i, ContMDiff I I.tangent ∞ (T% (X i)))
    {q : ℝ → M} {u : ℝ → EuclideanSpace ℝ (Fin d)} {lam : ℝ → TauCeti.CotangentBundle I M}
    (hu : IsUnitSpeedOn u 0 1) (hlam : IsAdjointLift X q u 0 1 lam)
    (hgoh : SatisfiesGoh X q lam) {c : ℝ} (hLeg : SatisfiesStrongLegendre X u lam c)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) {w : EuclideanSpace ℝ (Fin d)} (hw : ‖w‖ = 1)
    (hBw : gohMap X (lam t) w = 0)
    (hpos : ∀ y : EuclideanSpace ℝ (Fin d), y ≠ 0 → ⟪y, w⟫_ℝ = 0 →
      0 < legendreFormAt X (lam t) w y) :
    w = continuousControl X u lam c t := by
  have hc : 0 < c := (satisfiesStrongLegendre_def X u lam c).mp hLeg |>.1
  exact unique_unit_gohMap_of_pos hd hX (norm_continuousControl hd X u lam c t)
    (gohMap_continuousControl_eq_zero hd hX hu hlam hgoh hLeg ht) hc
    (fun y hy ↦ legendreFormAt_continuousControl_ge hd hX hu hlam hgoh hLeg ht hy) hw hBw hpos

/-- **Theorem A (Regularity)**: under `2 ≤ d`, the Goh condition, and the strong Legendre
condition, `u` admits a `C^∞` unit-speed representative `ū := continuousControl X u lam c` on
`[0, 1]`; at every `t ∈ [0, 1]`, `ū(t)` is the unique unit vector in `ker B(lam t)` with
positive Legendre form on `w⊥ \ {0}`, and `ū(t)` depends smoothly on `z(t) ∈ T^*M`. -/
theorem theoremA_regularity {d : ℕ} (hd : 2 ≤ d)
    {X : Fin d → (x : M) → TangentSpace I x} (hX : ∀ i, ContMDiff I I.tangent ∞ (T% (X i)))
    {q₀ : M} {q : ℝ → M} {u : ℝ → EuclideanSpace ℝ (Fin d)} {lam : ℝ → TauCeti.CotangentBundle I M}
    (hq : IsControlledCurve X q₀ u 0 1 q) (hu : IsUnitSpeedOn u 0 1)
    (hlam : IsAdjointLift X q u 0 1 lam) (hgoh : SatisfiesGoh X q lam)
    {c : ℝ} (hLeg : SatisfiesStrongLegendre X u lam c) :
    continuousControl X u lam c =ᵐ[volume.restrict (Icc (0 : ℝ) 1)] u ∧
    ContDiffOn ℝ ∞ (continuousControl X u lam c) (Icc (0 : ℝ) 1) ∧
    (∀ t ∈ Icc (0 : ℝ) 1, ‖continuousControl X u lam c t‖ = 1) ∧
    (∀ t ∈ Icc (0 : ℝ) 1, gohMap X (lam t) (continuousControl X u lam c t) = 0) ∧
    (∀ t ∈ Icc (0 : ℝ) 1, ∀ w : EuclideanSpace ℝ (Fin d),
      ‖w‖ = 1 → gohMap X (lam t) w = 0 →
      (∀ y : EuclideanSpace ℝ (Fin d), y ≠ 0 → ⟪y, w⟫_ℝ = 0 →
        0 < legendreFormAt X (lam t) w y) →
      w = continuousControl X u lam c t) ∧
    (∀ t₀ ∈ Icc (0 : ℝ) 1, ∃ V : Set (TauCeti.CotangentBundle I M),
      IsOpen V ∧ lam t₀ ∈ V ∧
      ∃ W : TauCeti.CotangentBundle I M → EuclideanSpace ℝ (Fin d),
        ContMDiffOn (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) ∞ W V ∧
        (∀ z ∈ V, ‖W z‖ = 1 ∧ (legendreMatrix X z (W z)) *ᵥ (W z).ofLp = 0) ∧
        ∃ δ > 0, ∀ t ∈ Icc (0 : ℝ) 1 ∩ Ioo (t₀ - δ) (t₀ + δ),
          continuousControl X u lam c t = W (lam t)) :=
  ⟨continuousControl_ae_eq hd hX hu hlam hgoh hLeg,
   contDiffOn_continuousControl hd hX hq hu hlam hgoh hLeg,
   fun _ _ ↦ norm_continuousControl hd X u lam c _,
   fun _ ht ↦ gohMap_continuousControl_eq_zero hd hX hu hlam hgoh hLeg ht,
   fun _ ht _ hw hBw hpos ↦
     eq_continuousControl_of_gohMap_eq_zero_of_pos hd hX hu hlam hgoh hLeg ht hw hBw hpos,
   fun _ ht₀ ↦ local_smooth_branch_manifold hd hX hu hlam hgoh hLeg ht₀⟩

/-- Local `C^∞` unit-speed extension of `continuousControl X u lam c` past `t = 0`: there exist
`δ ∈ (0, 1]` and a globally `C^∞` unit-speed control `u_ext : ℝ → EuclideanSpace ℝ (Fin d)`
coinciding with `continuousControl X u lam c` on `[0, δ)`. -/
theorem exists_smooth_unit_ext_near_zero {d : ℕ} (hd : 2 ≤ d)
    {X : Fin d → (x : M) → TangentSpace I x} (hX : ∀ i, ContMDiff I I.tangent ∞ (T% (X i)))
    {q₀ : M} {q : ℝ → M} {u : ℝ → EuclideanSpace ℝ (Fin d)} {lam : ℝ → TauCeti.CotangentBundle I M}
    (hq : IsControlledCurve X q₀ u 0 1 q) (hu : IsUnitSpeedOn u 0 1)
    (hlam : IsAdjointLift X q u 0 1 lam) (hgoh : SatisfiesGoh X q lam)
    {c : ℝ} (hLeg : SatisfiesStrongLegendre X u lam c) :
    ∃ δ > 0, δ ≤ 1 ∧ ∃ u_ext : ℝ → EuclideanSpace ℝ (Fin d),
      ContDiff ℝ ∞ u_ext ∧
      (∀ s : ℝ, ‖u_ext s‖ = 1) ∧
      EqOn u_ext (continuousControl X u lam c) (Ico 0 δ) := by
  classical
  obtain ⟨Y, hY, a', b', ha'b', hsub_Icc, ht₀_mem, _, g, r, hr, hball_tar, hgcd, hg_norm,
    hmatch, hzc_cont, hzc_deriv⟩ :=
    local_stateCostate_chart_ode hd hX hq hu hlam hgoh hLeg ⟨le_rfl, zero_le_one⟩
  have ha'_eq : a' = 0 := le_antisymm ht₀_mem.1 (hsub_Icc (left_mem_Icc.mpr ha'b'.le)).1
  subst ha'_eq
  have hb'_pos : 0 < b' := ha'b'
  let x₀ := q 0; let z₀ := lam 0
  let p₀ := extChartAt (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) z₀ z₀
  let b_E := Module.finBasis ℝ E
  let rhs := stateCostateRhs I X x₀ b_E Y
  have hF_ode_cd : ContDiffOn ℝ ∞ (fun p ↦ rhs ((g p).1, p)) (Metric.ball p₀ r) :=
    (contDiffOn_stateCostateRhs hX x₀ b_E Y hY).comp
      ((contDiffOn_fst.comp hgcd (mapsTo_univ _ _)).prodMk contDiffOn_id)
      fun p hp ↦ ⟨mem_univ _, hball_tar hp⟩
  let ρ_bump : ContDiffBump p₀ := ⟨r / 4, r / 2, by positivity, by linarith⟩
  let F_glob : E × (E →L[ℝ] ℝ) → E × (E →L[ℝ] ℝ) := fun p ↦
    if p ∈ Metric.ball p₀ r then ρ_bump p • rhs ((g p).1, p) else 0
  have hF_glob_eq : ∀ p ∈ Metric.ball p₀ r, F_glob p = ρ_bump p • rhs ((g p).1, p) := fun p hp ↦
    ite_eq_left_iff.mpr fun h ↦ absurd hp h
  have hF_glob_zero : ∀ p ∉ Metric.closedBall p₀ (r / 2), F_glob p = 0 := fun p hp ↦ by
    dsimp only [F_glob]; split_ifs with h
    · rw [ρ_bump.zero_of_le_dist (le_of_not_ge (by simpa [ρ_bump] using hp)), zero_smul]
    · rfl
  have hF_glob_cd : ContDiff ℝ ∞ F_glob := by
    rw [contDiff_iff_contDiffAt]; intro p
    by_cases hp : p ∈ Metric.closedBall p₀ (r / 2)
    · exact ((ρ_bump.contDiff.contDiffOn.smul hF_ode_cd).congr hF_glob_eq).contDiffAt
        (Metric.isOpen_ball.mem_nhds (Metric.closedBall_subset_ball (by linarith) hp))
    · exact ((contDiffOn_const (c := (0 : E × (E →L[ℝ] ℝ)))).congr
        (fun q hq ↦ hF_glob_zero q hq)).contDiffAt
        (Metric.isClosed_closedBall.isOpen_compl.mem_nhds hp)
  obtain ⟨K₀, hK₀⟩ := (isCompact_closedBall p₀ (r / 2)).exists_bound_of_continuousOn
    (hF_glob_cd.continuous_fderiv (by simp)).norm.continuousOn
  let K : ℝ := max K₀ 0
  have hF_lip : ∀ x y : E × (E →L[ℝ] ℝ), ‖F_glob x - F_glob y‖ ≤ K * ‖x - y‖ := fun x y ↦ by
    refine convex_univ.norm_image_sub_le_of_norm_fderiv_le
      (fun z _ ↦ hF_glob_cd.differentiable (by simp) z) (fun z _ ↦ ?_) (mem_univ y) (mem_univ x)
    by_cases hz : z ∈ Metric.closedBall p₀ (r / 2)
    · simpa only [Real.norm_of_nonneg (norm_nonneg _)] using (hK₀ z hz).trans (le_max_left K₀ 0)
    · have h0 : F_glob =ᶠ[𝓝 z] fun _ ↦ (0 : E × (E →L[ℝ] ℝ)) :=
        Eventually.mono (Metric.isClosed_closedBall.isOpen_compl.mem_nhds hz) hF_glob_zero
      rw [h0.fderiv_eq, fderiv_const_apply, norm_zero]; exact le_max_right K₀ 0
  have hF_un : Continuous (Function.uncurry fun (_ : ℝ) ↦ F_glob) :=
    hF_glob_cd.continuous.comp continuous_snd
  let z_ext : ℝ → E × (E →L[ℝ] ℝ) := fun s ↦ ODE.nonautFlow (fun _ ↦ F_glob) (-1) 1 0 p₀ s
  have hz_ext_cont : ContinuousOn z_ext (Icc (-1 : ℝ) 1) :=
    ODE.continuousOn_nonautFlow (by norm_num) hF_un.continuousOn (fun _ _ ↦ hF_lip) p₀
  have hz_ext_init : z_ext 0 = p₀ := ODE.nonautFlow_init _ (by norm_num) p₀
  have hz_ext_deriv : ∀ s ∈ Ioo (-1 : ℝ) 1, HasDerivAt z_ext (F_glob (z_ext s)) s := fun s hs ↦
    ODE.hasDerivAt_nonautFlow (by norm_num) hF_un.continuousOn (fun _ _ ↦ hF_lip) p₀ hs
  have hz_ext_cd : ContDiffOn ℝ ∞ z_ext (Ioo (-1 : ℝ) 1) := by
    refine contDiffOn_infty.mpr fun n ↦ ?_
    induction n with
    | zero => exact contDiffOn_zero.mpr (hz_ext_cont.mono Ioo_subset_Icc_self)
    | succ n ih =>
      rw [Nat.cast_add, Nat.cast_one]
      refine (contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioo).mpr ⟨fun s hs ↦
        (hz_ext_deriv s hs).differentiableAt.differentiableWithinAt, fun h ↦ by simp at h, ?_⟩
      exact ((hF_glob_cd.of_le (by simp : (n : ℕ∞ω) ≤ ∞)).comp_contDiffOn ih).congr
        fun s hs ↦ (hz_ext_deriv s hs).deriv
  let z_coord : ℝ → E × (E →L[ℝ] ℝ) := fun τ ↦ extChartAt (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) z₀ (lam τ)
  obtain ⟨δ₁, hδ₁, hδ₁_ball⟩ := Metric.continuousWithinAt_iff.mp
    (hz_ext_cont 0 (by norm_num)) (r / 4) (by positivity)
  obtain ⟨δ₂, hδ₂, hδ₂_ball⟩ := Metric.continuousWithinAt_iff.mp
    (hzc_cont 0 (left_mem_Icc.mpr hb'_pos.le)) (r / 4) (by positivity)
  let δ₀ : ℝ := min (min (δ₁ / 2) (δ₂ / 2)) (min b' (1 / 2 : ℝ))
  have hδ₀ : 0 < δ₀ := lt_min (lt_min (half_pos hδ₁) (half_pos hδ₂)) (lt_min hb'_pos (by norm_num))
  have hδ₀_le_b' : δ₀ ≤ b' := (min_le_right _ _).trans (min_le_left _ _)
  have hδ₀_le_half : δ₀ ≤ 1 / 2 := (min_le_right _ _).trans (min_le_right _ _)
  have hz_ext_ball : ∀ s ∈ Metric.ball (0 : ℝ) δ₀, z_ext s ∈ Metric.ball p₀ (r / 4) := fun s hs ↦ by
    have hs' : |s| < δ₀ := by simpa [Real.dist_eq] using Metric.mem_ball.mp hs
    have h := abs_lt.mp (hs'.trans_le hδ₀_le_half)
    have h1 : dist s 0 < δ₁ := by
      rw [Real.dist_eq, sub_zero]
      exact hs'.trans_le (((min_le_left _ _).trans (min_le_left _ _)).trans (by linarith))
    rw [← hz_ext_init, Metric.mem_ball]; exact hδ₁_ball ⟨by linarith, by linarith⟩ h1
  have hz_coord_ball : ∀ s ∈ Icc (0 : ℝ) δ₀, z_coord s ∈ Metric.ball p₀ (r / 4) := fun s hs ↦ by
    rw [show p₀ = z_coord 0 from rfl, Metric.mem_ball]
    refine hδ₂_ball ⟨hs.1, hs.2.trans hδ₀_le_b'⟩ ?_
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hs.1]
    exact hs.2.trans_lt (((min_le_left _ _).trans (min_le_right _ _)).trans_lt (by linarith))
  have hF_eq_ode : ∀ p ∈ Metric.ball p₀ (r / 4), F_glob p = rhs ((g p).1, p) := fun p hp ↦ by
    rw [hF_glob_eq p (Metric.ball_subset_ball (by linarith) hp),
      ρ_bump.one_of_mem_closedBall (Metric.ball_subset_closedBall hp), one_smul]
  have hz_ext_eq : EqOn z_ext z_coord (Icc (0 : ℝ) δ₀) := by
    have hflow1 : EqOn z_ext (ODE.nonautFlow (fun _ ↦ F_glob) 0 δ₀ 0 p₀) (Icc (0 : ℝ) δ₀) :=
      ODE.eq_nonautFlow_of_hasDerivWithinAt ⟨le_rfl, hδ₀.le⟩ hF_un.continuousOn
        (fun _ _ ↦ hF_lip) (hz_ext_cont.mono (Icc_subset_Icc (by linarith) (by linarith)))
        hz_ext_init fun s hs ↦ (hz_ext_deriv s ⟨by linarith [hs.1],
          by linarith [hs.2, hδ₀_le_half]⟩).hasDerivWithinAt
    have hflow2 : EqOn z_coord (ODE.nonautFlow (fun _ ↦ F_glob) 0 δ₀ 0 p₀) (Icc (0 : ℝ) δ₀) :=
      ODE.eq_nonautFlow_of_hasDerivWithinAt ⟨le_rfl, hδ₀.le⟩ hF_un.continuousOn
        (fun _ _ ↦ hF_lip) (hzc_cont.mono (Icc_subset_Icc_right hδ₀_le_b')) rfl fun s hs ↦ by
          have hs_b' : s ∈ Icc (0 : ℝ) b' := ⟨hs.1, hs.2.trans hδ₀_le_b'⟩
          have hd_s := (hzc_deriv s hs_b').mono (Icc_subset_Icc_right hδ₀_le_b')
          have heq_f : rhs (continuousControl X u lam c s, z_coord s) = F_glob (z_coord s) := by
            rw [hF_eq_ode _ (hz_coord_ball s hs), (hmatch s hs_b').2.2.2]
          exact heq_f ▸ hd_s
    exact hflow1.trans hflow2.symm
  let ψ : ContDiffBump (0 : ℝ) := ⟨δ₀ / 2, 3 * δ₀ / 4, by positivity, by linarith⟩
  let φ : ℝ → ℝ := fun s ↦ ∫ τ in (0 : ℝ)..s, (ψ τ : ℝ)
  have hφ_cd : ContDiff ℝ ∞ φ := by
    refine contDiff_infty_iff_deriv.mpr ⟨fun s ↦
      (ψ.continuous.integral_hasStrictDerivAt 0 s).hasDerivAt.differentiableAt, ?_⟩
    rw [show deriv φ = fun s : ℝ ↦ (ψ s : ℝ) from
      funext fun s ↦ (ψ.continuous.integral_hasStrictDerivAt 0 s).hasDerivAt.deriv]
    exact ψ.contDiff
  have hφ_ball : ∀ s : ℝ, φ s ∈ Metric.ball (0 : ℝ) δ₀ := fun s ↦ by
    let s' : ℝ := max (-(3 * δ₀ / 4)) (min s (3 * δ₀ / 4))
    have hs'_abs : |s'| ≤ 3 * δ₀ / 4 := abs_le.mpr ⟨le_max_left _ _,
      max_le (by linarith) (min_le_right _ _)⟩
    have hzero : ∫ τ in s'..s, (ψ τ : ℝ) = 0 := by
      rcases eq_or_ne s' s with hss | hne
      · simp [hss]
      · refine (intervalIntegral.integral_congr fun τ hτ ↦ ψ.zero_of_le_dist ?_).trans
          intervalIntegral.integral_zero
        rw [Real.dist_eq, sub_zero]
        rcases lt_or_gt_of_ne hne with hlt | hlt
        · have hs'_eq : s' = 3 * δ₀ / 4 := by
            dsimp only [s'] at hlt ⊢; simp only [min_def, max_def] at hlt ⊢
            split_ifs at hlt ⊢ <;> linarith
          have h1 : s' ≤ τ := (uIcc_of_le hlt.le ▸ hτ).1
          change 3 * δ₀ / 4 ≤ |τ|
          rw [abs_of_nonneg (by linarith)]; linarith
        · have hs'_eq : s' = -(3 * δ₀ / 4) := by
            dsimp only [s'] at hlt ⊢; simp only [min_def, max_def] at hlt ⊢
            split_ifs at hlt ⊢ <;> linarith
          have h2 : τ ≤ s' := by
            rw [uIcc_comm, uIcc_of_le hlt.le] at hτ; exact hτ.2
          change 3 * δ₀ / 4 ≤ |τ|
          rw [abs_of_nonpos (by linarith)]; linarith
    have hφ_eq_s' : φ s = ∫ τ in (0 : ℝ)..s', (ψ τ : ℝ) := by
      have hadj := intervalIntegral.integral_add_adjacent_intervals
        (ψ.continuous.intervalIntegrable (μ := volume) 0 s')
        (ψ.continuous.intervalIntegrable (μ := volume) s' s)
      dsimp only [φ]; linarith
    have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := s')
      (C := (1 : ℝ)) (f := fun τ ↦ (ψ τ : ℝ)) fun τ _ ↦ by
        rw [Real.norm_of_nonneg ψ.nonneg]; exact ψ.le_one
    rw [← hφ_eq_s', Real.norm_eq_abs, one_mul, sub_zero] at hnorm
    rw [Metric.mem_ball, Real.dist_eq, sub_zero]; linarith
  have hφ_eq : ∀ s ∈ Ico (0 : ℝ) (δ₀ / 2), φ s = s := fun s hs ↦ by
    have hcongr : ∫ τ in (0 : ℝ)..s, (ψ τ : ℝ) = ∫ _ in (0 : ℝ)..s, (1 : ℝ) :=
      intervalIntegral.integral_congr fun τ hτ ↦ ψ.one_of_mem_closedBall (by
        rw [uIcc_of_le hs.1] at hτ
        rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, abs_of_nonneg hτ.1]
        exact hτ.2.trans hs.2.le)
    simp [φ, hcongr]
  let u_ext : ℝ → EuclideanSpace ℝ (Fin d) := fun s ↦ (g (z_ext (φ s))).1
  refine ⟨δ₀ / 2, half_pos hδ₀, by linarith [hδ₀_le_half], u_ext, ?_, ?_, ?_⟩
  · rw [contDiff_iff_contDiffAt]; intro s
    have hφs : φ s ∈ Ioo (-1 : ℝ) 1 := by
      have h := abs_lt.mp ((Metric.mem_ball.mp (hφ_ball s)).trans_le (by
        simpa [Real.dist_eq] using hδ₀_le_half))
      exact ⟨by linarith, by linarith⟩
    have hz_at : ContDiffAt ℝ ∞ z_ext (φ s) := hz_ext_cd.contDiffAt (isOpen_Ioo.mem_nhds hφs)
    have hzp : z_ext (φ s) ∈ Metric.ball p₀ r :=
      Metric.ball_subset_ball (by linarith) (hz_ext_ball (φ s) (hφ_ball s))
    have hg_at : ContDiffAt ℝ ∞ g (z_ext (φ s)) :=
      hgcd.contDiffAt (Metric.isOpen_ball.mem_nhds hzp)
    exact contDiffAt_fst.comp s (hg_at.comp s (hz_at.comp s hφ_cd.contDiffAt))
  · intro s
    exact hg_norm _ (Metric.ball_subset_ball (by linarith) (hz_ext_ball (φ s) (hφ_ball s)))
  · intro s hs
    have hs_Icc : s ∈ Icc (0 : ℝ) δ₀ := ⟨hs.1, by linarith [hs.2]⟩
    have hs_b' : s ∈ Icc (0 : ℝ) b' := ⟨hs.1, hs_Icc.2.trans hδ₀_le_b'⟩
    dsimp only [u_ext]
    rw [hφ_eq s hs, hz_ext_eq hs_Icc, (hmatch s hs_b').2.2.2]

end TheoremA

end

end Papers.arxiv_2610_10813
