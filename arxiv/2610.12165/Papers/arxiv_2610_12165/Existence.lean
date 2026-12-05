module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Xin Nie, "(In)finiteness of slopes for Monge-Ampère equations at flat boundary pieces",
arXiv:2610.12165, https://arxiv.org/abs/2610.12165. Original paper copyright (c) 2026 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original author is
implied. See README.md. -/

public import PaperLib.Analysis.PDE.AlexandrovDirichlet.Solutions
public import Papers.arxiv_2610_12165.Barriers
public import Papers.arxiv_2610_12165.Defs

import PaperLib.Analysis.Convex.RockafellarConvergence
import PaperLib.Analysis.PDE.AlexandrovDirichlet.ConvexData
import PaperLib.Analysis.PDE.AlexandrovDirichlet.VagueContinuity
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Convex.Function.Topology
import TauCeti.Analysis.Convex.MongeAmpere.Affine
import TauCeti.Analysis.Convex.MongeAmpere.Comparison
import TauCeti.Analysis.Convex.MongeAmpere.Section
import TauCeti.Analysis.InnerProductSpace.Adjoint

/-!
# Cone Barriers and Existence for Singular Monge–Ampère Dirichlet Problems (Section 5.3)

Formalization of Section 5.3 of Xin Nie, *(In)finiteness of slopes for
Monge-Ampère equations at flat boundary pieces* (arXiv:2610.12165):

1. **Cone barrier**: for any affine convex cone `Γ ⊆ ℝⁿ` with
   `d`-dimensional ridge `L` (`0 ≤ d < n`), base point `x₀ ∈ L`, `α > 2d - 2n`, and `M, R > 0`,
   constructing a convex nonpositive function `v` continuous on `Γ ∩ B_R(x₀)`, smooth on
   `Γ ∩ B_R(x₀) \ L`, vanishing on `L ∩ B_R(x₀)`, and satisfying both the pointwise and
   Aleksandrov Monge–Ampère lower bounds `det D²v ≥ M dist(·, L)^α`.
2. **Existence and uniqueness (`\label{thm_B}` part `\label{item_thmB2}`)**: for any bounded convex
   domain `Ω ⊆ Γ` and nonnegative measurable `g ≤ M dist(·, L)^α` on `Ω` with `α > 2d - 2n`,
   proving existence and uniqueness of the Alexandrov Dirichlet solution `u ∈ C(closure Ω)` to
   `det D²u = g` in `Ω`, `u|_{∂Ω} = 0`, via truncation exhaustion `min(g, k + 1)`, comparison
   against the cone barrier `v`, Rockafellar local uniform convergence, weak continuity of
   Monge–Ampère measures, and the Aleksandrov maximum principle on sublevel sets `{u_k < -ε}`.

## Main declarations

* `Papers.arxiv_2610_12165.exists_cone_barrier`: Lemma 5.4.
* `Papers.arxiv_2610_12165.theorem_B_part2`: Theorem B part (2).

## Source correspondence

* `Infiniteness_of_slopes.tex`, Section 1 (lines 389–398) and
  Section 5.3 (`\label{subsec_existence}`, lines 1405–1506).

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2610_12165

open MeasureTheory Measure Set Filter Metric Module Bornology TauCeti InnerProductSpace
open scoped Topology ENNReal Gradient CompactlySupported Pointwise

/-! ### 1. Cone Barrier -/

section ConeBarrier

private abbrev ProdEuclid (d m : ℕ) :=
  WithLp 2 (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin m))

private def prodLinearEquivSnd {d m : ℕ}
    (T : EuclideanSpace ℝ (Fin m) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin m)) :
    ProdEuclid d m ≃ₗ[ℝ] ProdEuclid d m :=
  (WithLp.linearEquiv 2 ℝ _).trans
    (((LinearEquiv.refl ℝ (EuclideanSpace ℝ (Fin d))).prodCongr T).trans
      (WithLp.linearEquiv 2 ℝ _).symm)

private lemma det_prodLinearEquivSnd {d m : ℕ}
    (T : EuclideanSpace ℝ (Fin m) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin m)) :
    LinearMap.det (prodLinearEquivSnd (d := d) T : ProdEuclid d m →ₗ[ℝ] ProdEuclid d m) =
      LinearMap.det (T : EuclideanSpace ℝ (Fin m) →ₗ[ℝ] EuclideanSpace ℝ (Fin m)) := by
  let e := (WithLp.linearEquiv 2 ℝ (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin m))).symm
  have hconj : (prodLinearEquivSnd (d := d) T : ProdEuclid d m →ₗ[ℝ] ProdEuclid d m) =
      (e : _ →ₗ[ℝ] _) ∘ₗ
        LinearMap.prodMap (LinearMap.id : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] _) T.toLinearMap ∘ₗ
        (e.symm : _ →ₗ[ℝ] _) := by
    ext p; rfl
  rw [hconj, LinearMap.det_conj, LinearMap.det_prodMap, LinearMap.det_id, one_mul]

private lemma continuous_barrierTwo_of_nonneg {d m : ℕ} (Λ : ℝ) {γ : ℝ} (hγ : 0 ≤ γ) :
    Continuous (barrierTwo d m Λ γ) := by
  rw [barrierTwo_def]
  let hfst : ProdEuclid d m →L[ℝ] EuclideanSpace ℝ (Fin d) :=
    WithLp.fstL 2 ℝ (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin m))
  let hsndL : ProdEuclid d m →L[ℝ] EuclideanSpace ℝ (Fin m) :=
    WithLp.sndL 2 ℝ (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin m))
  exact ((hfst.continuous.norm.pow 2).sub continuous_const).mul
    ((Real.continuous_rpow_const hγ).comp
      (contDiff_prod (𝕜 := ℝ) (n := 1) fun i _ ↦
        ((EuclideanSpace.proj i).comp hsndL).contDiff).continuous)

private lemma det_fderiv_gradient_comp_affine {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    (e : E ≃ᵃⁱ[ℝ] F) (A : F ≃ₗ[ℝ] F) (hAdet : |LinearMap.det (A : F →ₗ[ℝ] F)| = 1)
    {f : F → ℝ} {x : E} (hf : ContDiffAt ℝ 2 f (A (e x))) :
    DifferentiableAt ℝ (∇ (fun y ↦ f (A (e y)))) x ∧
      (fderiv ℝ (∇ (fun y ↦ f (A (e y)))) x).det = (fderiv ℝ (∇ f) (A (e x))).det := by
  let L_e : E →L[ℝ] F := e.linearIsometryEquiv.toContinuousLinearMap
  let L_A : F →L[ℝ] F := A.toLinearMap.toContinuousLinearMap
  let L : E →L[ℝ] F := L_A ∘L L_e
  let Φ : E → F := fun y ↦ A (e y)
  have he_eq (y : E) : e y = L_e y + e 0 := by
    change e y = e.linearIsometryEquiv y + e 0
    simpa only [vadd_eq_add, add_zero] using e.map_vadd (0 : E) y
  have hΦ_fderiv (y : E) : HasFDerivAt Φ L y := by
    have he_fd : HasFDerivAt (fun z ↦ e z) L_e y :=
      (L_e.hasFDerivAt.add_const (e 0)).congr_of_eventuallyEq (Eventually.of_forall he_eq)
    exact L_A.hasFDerivAt.comp y he_fd
  have hΦ_cont : Continuous Φ :=
    continuous_iff_continuousAt.2 fun y ↦ (hΦ_fderiv y).differentiableAt.continuousAt
  have hf_ev : ∀ᶠ z in 𝓝 (Φ x), DifferentiableAt ℝ f z :=
    (hf.eventually (by simp)).mono fun _ hz ↦ hz.differentiableAt two_ne_zero
  have hgrad_diff : DifferentiableAt ℝ (∇ f) (Φ x) :=
    (hf.gradient_right (m := 1) le_rfl).differentiableAt one_ne_zero
  have hgrad_ev : ∇ (fun y ↦ f (Φ y)) =ᶠ[𝓝 x] fun y ↦ L.adjoint (∇ f (Φ y)) := by
    filter_upwards [hΦ_cont.continuousAt.preimage_mem_nhds hf_ev] with y hy
    have hfg : HasFDerivAt (fun z ↦ f (Φ z)) ((toDual ℝ F (∇ f (Φ y))).comp L) y :=
      (hasGradientAt_iff_hasFDerivAt.1 hy.hasGradientAt).comp y (hΦ_fderiv y)
    have hgr : HasGradientAt (fun z ↦ f (Φ z)) (L.adjoint (∇ f (Φ y))) y := by
      rw [hasGradientAt_iff_hasFDerivAt]
      refine hfg.congr_fderiv ?_
      ext u
      simp [toDual_apply_apply, ContinuousLinearMap.adjoint_inner_left]
    exact hgr.gradient
  have hH : HasFDerivAt (∇ (fun y ↦ f (Φ y)))
      (L.adjoint ∘L fderiv ℝ (∇ f) (Φ x) ∘L L) x :=
    (L.adjoint.hasFDerivAt.comp x
      (hgrad_diff.hasFDerivAt.comp x (hΦ_fderiv x))).congr_of_eventuallyEq hgrad_ev
  refine ⟨hH.differentiableAt, ?_⟩
  rw [hH.fderiv]
  have hLe_adj : L_e.adjoint = e.linearIsometryEquiv.symm.toContinuousLinearMap := by
    ext u
    refine ext_inner_right ℝ fun v ↦ ?_
    rw [ContinuousLinearMap.adjoint_inner_left]
    simpa [L_e] using (e.linearIsometryEquiv.symm.inner_map_map u (e.linearIsometryEquiv v)).symm
  have hL_adj : L.adjoint = e.linearIsometryEquiv.symm.toContinuousLinearMap ∘L L_A.adjoint := by
    dsimp only [L]; rw [ContinuousLinearMap.adjoint_comp, hLe_adj]
  let e' : F ≃ₗ[ℝ] E := e.linearIsometryEquiv.toLinearEquiv.symm
  have hconj : ((L.adjoint ∘L fderiv ℝ (∇ f) (Φ x) ∘L L : E →L[ℝ] E) : E →ₗ[ℝ] E) =
      (e' : F →ₗ[ℝ] E) ∘ₗ
        (((L_A.adjoint : F →ₗ[ℝ] F) ∘ₗ (fderiv ℝ (∇ f) (Φ x) : F →ₗ[ℝ] F) ∘ₗ (L_A : F →ₗ[ℝ] F))) ∘ₗ
        (e'.symm : E →ₗ[ℝ] F) := by
    ext v; simp [hL_adj, L, L_e, L_A, e']
  have hLA_adj : (L_A.adjoint : F →ₗ[ℝ] F) = LinearMap.adjoint (A : F →ₗ[ℝ] F) := by
    ext u
    refine ext_inner_right ℝ fun v ↦ ?_
    rw [ContinuousLinearMap.coe_coe, ContinuousLinearMap.adjoint_inner_left,
      LinearMap.adjoint_inner_left]
    rfl
  rw [ContinuousLinearMap.det, hconj, LinearMap.det_conj _ e',
    LinearMap.det_comp, LinearMap.det_comp, hLA_adj, LinearMap.det_adjoint, star_trivial]
  have hLA_coe : (L_A : F →ₗ[ℝ] F) = (A : F →ₗ[ℝ] F) := by ext v; rfl
  rw [hLA_coe, ContinuousLinearMap.det]
  have hsq : LinearMap.det (A : F →ₗ[ℝ] F) * LinearMap.det (A : F →ₗ[ℝ] F) = 1 := by
    rw [← sq, ← sq_abs, hAdet, one_pow]
  calc LinearMap.det (A : F →ₗ[ℝ] F) *
        ((fderiv ℝ (∇ f) (Φ x) : F →ₗ[ℝ] F).det * LinearMap.det (A : F →ₗ[ℝ] F))
      = (LinearMap.det (A : F →ₗ[ℝ] F) * LinearMap.det (A : F →ₗ[ℝ] F)) *
          (fderiv ℝ (∇ f) (Φ x) : F →ₗ[ℝ] F).det := by ring
    _ = (fderiv ℝ (∇ f) (Φ x) : F →ₗ[ℝ] F).det := by rw [hsq, one_mul]

private lemma infDist_rpow_le_prod_rpow {m : ℕ} (hm : 0 < m)
    {M R c₂ α α₀ : ℝ} (hM : 0 < M) (hR : 0 < R) (hc₂ : 0 < c₂)
    (hα₀_neg : α₀ < 0) (hα₀_lt : α₀ < α)
    {z w : EuclideanSpace ℝ (Fin m)} (hz_pos : 0 < ‖z‖) (hz_lt : ‖z‖ < R)
    (hw_le : ‖w‖ ≤ c₂ * ‖z‖) (hw_pos : ∀ i : Fin m, 0 < w i) :
    M * ‖z‖ ^ α ≤
      (M * c₂ ^ (-α₀) * R ^ (α - α₀)) * (∏ i : Fin m, w i) ^ (α₀ / m) := by
  have hm_real : (0 : ℝ) < m := Nat.cast_pos.2 hm
  have hprod_pos : 0 < ∏ i : Fin m, w i := Finset.prod_pos fun i _ ↦ hw_pos i
  have hprod_le : ∏ i : Fin m, w i ≤ (c₂ * ‖z‖) ^ m := by
    calc ∏ i : Fin m, w i ≤ ∏ _ : Fin m, (c₂ * ‖z‖) := by
          refine Finset.prod_le_prod₀ (fun i _ ↦ (hw_pos i).le) fun i _ ↦ ?_
          exact ((le_abs_self (w i)).trans
            ((Real.norm_eq_abs _).symm.trans_le (PiLp.norm_apply_le w i))).trans hw_le
      _ = (c₂ * ‖z‖) ^ m := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hrpow_le : ((c₂ * ‖z‖) ^ m) ^ (α₀ / m) ≤ (∏ i : Fin m, w i) ^ (α₀ / m) :=
    Real.rpow_le_rpow_of_nonpos hprod_pos hprod_le (div_nonpos_of_nonpos_of_nonneg hα₀_neg.le
      hm_real.le)
  have hsimp_pow : ((c₂ * ‖z‖) ^ m) ^ (α₀ / m) = c₂ ^ α₀ * ‖z‖ ^ α₀ := by
    rw [← Real.rpow_natCast (c₂ * ‖z‖) m, ← Real.rpow_mul (by positivity),
      mul_div_cancel₀ _ hm_real.ne', Real.mul_rpow hc₂.le hz_pos.le]
  have hM₀_pos : 0 < M * c₂ ^ (-α₀) * R ^ (α - α₀) := by positivity
  have hcancel : c₂ ^ (-α₀) * c₂ ^ α₀ = 1 := by
    rw [← Real.rpow_add hc₂, neg_add_cancel, Real.rpow_zero]
  have hR_le : ‖z‖ ^ (α - α₀) ≤ R ^ (α - α₀) :=
    Real.rpow_le_rpow hz_pos.le hz_lt.le (by linarith)
  calc M * ‖z‖ ^ α
      = M * (‖z‖ ^ (α - α₀) * ‖z‖ ^ α₀) := by
          rw [← Real.rpow_add hz_pos, sub_add_cancel]
    _ ≤ M * (R ^ (α - α₀) * ‖z‖ ^ α₀) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hR_le (Real.rpow_nonneg hz_pos.le _)) hM.le
    _ = (M * c₂ ^ (-α₀) * R ^ (α - α₀)) * (c₂ ^ α₀ * ‖z‖ ^ α₀) := by
          calc M * (R ^ (α - α₀) * ‖z‖ ^ α₀)
              = M * 1 * R ^ (α - α₀) * ‖z‖ ^ α₀ := by ring
            _ = M * (c₂ ^ (-α₀) * c₂ ^ α₀) * R ^ (α - α₀) * ‖z‖ ^ α₀ := by rw [hcancel]
            _ = (M * c₂ ^ (-α₀) * R ^ (α - α₀)) * (c₂ ^ α₀ * ‖z‖ ^ α₀) := by ring
    _ = (M * c₂ ^ (-α₀) * R ^ (α - α₀)) * ((c₂ * ‖z‖) ^ m) ^ (α₀ / m) := by rw [hsimp_pow]
    _ ≤ (M * c₂ ^ (-α₀) * R ^ (α - α₀)) * (∏ i : Fin m, w i) ^ (α₀ / m) :=
          mul_le_mul_of_nonneg_left hrpow_le hM₀_pos.le

/-- **Cone barrier (Lemma 5.4).** Let `Γ ⊆ ℝⁿ` be an affine convex cone
with `d`-dimensional ridge `L` (`0 ≤ d < n`) and `x₀ ∈ L`. Given `α > 2d - 2n` and `M, R > 0`,
there exists a nonpositive convex function `v` continuous on `Γ ∩ B_R(x₀)`, smooth on
`Γ ∩ B_R(x₀) \ L`, vanishing on `L ∩ B_R(x₀)`, and satisfying both the classical and Aleksandrov
Monge–Ampère lower bounds `det D²v ≥ M dist(·, L)^α`. -/
theorem exists_cone_barrier {n d : ℕ} (hd : d < n)
    {Γ : Set (EuclideanSpace ℝ (Fin n))}
    {L : AffineSubspace ℝ (EuclideanSpace ℝ (Fin n))}
    (hΓ : IsAffineConvexCone Γ L d)
    {x₀ : EuclideanSpace ℝ (Fin n)} (hx₀ : x₀ ∈ L)
    {α M R : ℝ} (hα : 2 * (d : ℝ) - 2 * (n : ℝ) < α) (hM : 0 < M) (hR : 0 < R) :
    ∃ v : EuclideanSpace ℝ (Fin n) → ℝ,
      ConvexOn ℝ (Γ ∩ Metric.ball x₀ R) v ∧
      ContinuousOn v (Γ ∩ Metric.ball x₀ R) ∧
      (∀ x ∈ (Γ ∩ Metric.ball x₀ R) \ (L : Set (EuclideanSpace ℝ (Fin n))),
        ContDiffAt ℝ (⊤ : ℕ∞) v x ∧
          M * Metric.infDist x (L : Set (EuclideanSpace ℝ (Fin n))) ^ α ≤
            (fderiv ℝ (∇ v) x).det) ∧
      (∀ x ∈ (L : Set (EuclideanSpace ℝ (Fin n))) ∩ Metric.ball x₀ R, v x = 0) ∧
      (∀ x ∈ Γ ∩ Metric.ball x₀ R, v x ≤ 0) ∧
      ∀ (U : Set (EuclideanSpace ℝ (Fin n))) [DecidablePred (· ∈ U)],
        IsOpen U → Convex ℝ U →
        U ⊆ (Γ ∩ Metric.ball x₀ R) \ (L : Set (EuclideanSpace ℝ (Fin n))) →
        (volume.restrict U).withDensity
            (fun x ↦ ENNReal.ofReal
              (M * Metric.infDist x (L : Set (EuclideanSpace ℝ (Fin n))) ^ α)) ≤
          TauCeti.mongeAmpereMeasure volume
            (fun x ↦ if x ∈ U then (v x : EReal) else ⊤) := by
  set m : ℕ := n - d
  have hm : 0 < m := Nat.sub_pos_of_lt hd
  have hdm : (d : ℝ) + (m : ℝ) = (n : ℝ) := by
    dsimp only [m]; rw [Nat.cast_sub hd.le]; ring
  have hdim : Module.finrank ℝ L.direction = d := (isAffineConvexCone_iff.1 hΓ).2.1
  let e := splitAffineIsometryEquiv hd.le L hdim x₀
  obtain ⟨Γ₀, hΓ₀, heΓ⟩ := hΓ.split_eq_prod hd.le hx₀
  obtain ⟨T, hT_det, hT_pos⟩ := hΓ₀.exists_det_abs_one_linearEquiv_posOrthant hm
  let A : ProdEuclid d m ≃ₗ[ℝ] ProdEuclid d m := prodLinearEquivSnd T
  have hA_det : |LinearMap.det (A : ProdEuclid d m →ₗ[ℝ] ProdEuclid d m)| = 1 := by
    rw [det_prodLinearEquivSnd, hT_det]
  let c₂ : ℝ := ‖T.toLinearMap.toContinuousLinearMap‖ + 1
  have hc₂_pos : 0 < c₂ := by positivity
  have hT_norm (z : EuclideanSpace ℝ (Fin m)) : ‖T z‖ ≤ c₂ * ‖z‖ := by
    have h1 := T.toLinearMap.toContinuousLinearMap.le_opNorm z
    exact h1.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (norm_nonneg z))
  let α₀ : ℝ := (2 * (d : ℝ) - 2 * (n : ℝ) + min 0 (min (2 * (d : ℝ) - (n : ℝ)) α)) / 2
  have hmin_gt : 2 * (d : ℝ) - 2 * (n : ℝ) < min 0 (min (2 * (d : ℝ) - (n : ℝ)) α) := by
    have hdn : (d : ℝ) < (n : ℝ) := Nat.cast_lt.2 hd
    have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) d]
    exact lt_min (by linarith) (lt_min (by linarith) hα)
  have hα₀_lo : (2 : ℝ) * d - 2 * (d + m) < α₀ := by dsimp only [α₀]; linarith
  have hα₀_hi : α₀ < (2 : ℝ) * d - (d + m) := by
    have hle : min 0 (min (2 * (d : ℝ) - (n : ℝ)) α) ≤ 2 * (d : ℝ) - (n : ℝ) :=
      (min_le_right _ _).trans (min_le_left _ _)
    dsimp only [α₀]; linarith
  have hα₀_neg : α₀ < 0 := by
    have hle : min 0 (min (2 * (d : ℝ) - (n : ℝ)) α) ≤ 0 := min_le_left _ _
    dsimp only [α₀]; linarith
  have hα₀_lt : α₀ < α := by
    have hle : min 0 (min (2 * (d : ℝ) - (n : ℝ)) α) ≤ α :=
      (min_le_right _ _).trans (min_le_right _ _)
    dsimp only [α₀]; linarith
  let M₀ : ℝ := M * c₂ ^ (-α₀) * R ^ (α - α₀)
  have hM₀_pos : 0 < M₀ := by positivity
  obtain ⟨Λ, hΛR2, hpt, hconv_f, _⟩ := exists_barrierTwo hm hα₀_lo hα₀_hi hM₀_pos hR
  set β : ℝ := (α₀ + 2 * m) / (d + m)
  set γ : ℝ := β / m
  have hγ_pos : 0 < γ := by
    have hdm_pos : (0 : ℝ) < d + m := by positivity
    have hβ_pos : 0 < β := div_pos (by linarith) hdm_pos
    exact div_pos hβ_pos (Nat.cast_pos.2 hm)
  let f : ProdEuclid d m → ℝ := barrierTwo d m Λ γ
  let Φ : EuclideanSpace ℝ (Fin n) ≃ᵃ[ℝ] ProdEuclid d m := e.toAffineEquiv.trans A.toAffineEquiv
  let v : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ f (Φ x)
  have hΦ_apply (x : EuclideanSpace ℝ (Fin n)) : Φ x = A (e x) := rfl
  have hΦ_fst (x : EuclideanSpace ℝ (Fin n)) : (Φ x).fst = (e x).fst := rfl
  have hΦ_snd (x : EuclideanSpace ℝ (Fin n)) : (Φ x).snd = T (e x).snd := rfl
  have hnorm_fst_le (x : EuclideanSpace ℝ (Fin n)) (hx : x ∈ Metric.ball x₀ R) :
      ‖(e x).fst‖ < R := by
    have hdist : ‖e x‖ < R := by
      have hx' : dist x x₀ < R := Metric.mem_ball.1 hx
      rw [← e.isometry.dist_eq, splitAffineIsometryEquiv_apply_base, dist_zero_right] at hx'
      exact hx'
    calc ‖(e x).fst‖ ≤ ‖e x‖ := by
          have hsq : ‖(e x).fst‖ ^ 2 ≤ ‖e x‖ ^ 2 := by
            rw [WithLp.prod_norm_sq_eq_of_L2]; linarith [sq_nonneg ‖(e x).snd‖]
          nlinarith [norm_nonneg (e x).fst, norm_nonneg (e x)]
      _ < R := hdist
  have hnorm_snd_lt (x : EuclideanSpace ℝ (Fin n)) (hx : x ∈ Metric.ball x₀ R) :
      ‖(e x).snd‖ < R := by
    have hdist : ‖e x‖ < R := by
      have hx' : dist x x₀ < R := Metric.mem_ball.1 hx
      rw [← e.isometry.dist_eq, splitAffineIsometryEquiv_apply_base, dist_zero_right] at hx'
      exact hx'
    calc ‖(e x).snd‖ ≤ ‖e x‖ := by
          have hsq : ‖(e x).snd‖ ^ 2 ≤ ‖e x‖ ^ 2 := by
            rw [WithLp.prod_norm_sq_eq_of_L2]; linarith [sq_nonneg ‖(e x).fst‖]
          nlinarith [norm_nonneg (e x).snd, norm_nonneg (e x)]
      _ < R := hdist
  have hmem_Γ₀ (x : EuclideanSpace ℝ (Fin n)) (hx : x ∈ Γ) : (e x).snd ∈ Γ₀ := by
    have hmem : e x ∈ e '' Γ := ⟨x, hx, rfl⟩
    rw [heΓ] at hmem; exact hmem
  have hΦ_snd_nonneg (x : EuclideanSpace ℝ (Fin n)) (hx : x ∈ Γ) (i : Fin m) :
      0 ≤ (Φ x).snd i := by
    rw [hΦ_snd]
    by_cases hz : (e x).snd = 0
    · simp [hz]
    · exact (hT_pos _ (hmem_Γ₀ x hx) hz i).le
  have hΦ_snd_pos (x : EuclideanSpace ℝ (Fin n)) (hxΓ : x ∈ Γ) (hxL : x ∉ L) (i : Fin m) :
      0 < (Φ x).snd i := by
    rw [hΦ_snd]
    have hz : (e x).snd ≠ 0 :=
      mt (splitAffineIsometryEquiv_mem_subspace_iff hd.le L hdim hx₀ x).2 hxL
    exact hT_pos _ (hmem_Γ₀ x hxΓ) hz i
  have hΓ_conv : Convex ℝ Γ := by
    obtain ⟨_, _, x₁, _, hcone₁, _⟩ := isAffineConvexCone_iff.1 hΓ
    have hsub : Γ = x₁ +ᵥ ((-x₁) +ᵥ Γ) := by ext x; simp
    rw [hsub]; exact (isConvexCone_iff.1 hcone₁).2.1.vadd x₁
  have hv_conv : ConvexOn ℝ (Γ ∩ Metric.ball x₀ R) v := by
    refine ⟨hΓ_conv.inter (convex_ball x₀ R), fun x hx y hy a b ha hb hab ↦ ?_⟩
    have hmap : ∀ z ∈ Γ ∩ Metric.ball x₀ R,
        Φ z ∈ {q : ProdEuclid d m | ‖q.fst‖ ≤ R ∧ ∀ i : Fin m, 0 ≤ q.snd i} := fun z hz ↦
      ⟨(hnorm_fst_le z hz.2).le, hΦ_snd_nonneg z hz.1⟩
    have hcomb : Φ (a • x + b • y) = a • Φ x + b • Φ y := by
      have he (z : EuclideanSpace ℝ (Fin n)) : e z = e.linearIsometryEquiv z + e 0 := by
        simpa only [vadd_eq_add, add_zero] using e.map_vadd (0 : EuclideanSpace ℝ (Fin n)) z
      have hec : e (a • x + b • y) = a • e x + b • e y := by
        rw [he (a • x + b • y), he x, he y, map_add, map_smul, map_smul, smul_add, smul_add]
        calc a • e.linearIsometryEquiv x + b • e.linearIsometryEquiv y + e 0
            = a • e.linearIsometryEquiv x + b • e.linearIsometryEquiv y + (a + b) • e 0 := by
              rw [hab, one_smul]
          _ = a • e.linearIsometryEquiv x + a • e 0 + (b • e.linearIsometryEquiv y + b • e 0) := by
              rw [add_smul]; abel
      simp [hΦ_apply, hec]
    simpa only [v, hcomb] using hconv_f.2 (hmap x hx) (hmap y hy) ha hb hab
  have hΦ_smooth : ContDiff ℝ (⊤ : ℕ∞) Φ := by
    have he_eq (y : EuclideanSpace ℝ (Fin n)) :
        Φ y = (A.toLinearMap.toContinuousLinearMap ∘L
          e.linearIsometryEquiv.toContinuousLinearMap) y + A (e 0) := by
      have he' : e y = e.linearIsometryEquiv y + e 0 := by
        simpa only [vadd_eq_add, add_zero] using e.map_vadd (0 : EuclideanSpace ℝ (Fin n)) y
      simp [hΦ_apply, he', map_add]
    exact (show Φ = fun y ↦ (A.toLinearMap.toContinuousLinearMap ∘L
        e.linearIsometryEquiv.toContinuousLinearMap) y + A (e 0) from funext he_eq) ▸
      (A.toLinearMap.toContinuousLinearMap ∘L
        e.linearIsometryEquiv.toContinuousLinearMap).contDiff.add contDiff_const
  have hv_cont : ContinuousOn v (Γ ∩ Metric.ball x₀ R) :=
    ((continuous_barrierTwo_of_nonneg Λ hγ_pos.le).comp hΦ_smooth.continuous).continuousOn
  have hv_smooth_det :
      ∀ x ∈ (Γ ∩ Metric.ball x₀ R) \ (L : Set (EuclideanSpace ℝ (Fin n))),
        ContDiffAt ℝ (⊤ : ℕ∞) v x ∧
        DifferentiableAt ℝ (∇ v) x ∧
        M * Metric.infDist x (L : Set (EuclideanSpace ℝ (Fin n))) ^ α ≤
          (fderiv ℝ (∇ v) x).det := by
    rintro x ⟨⟨hxΓ, hxB⟩, hxL⟩
    have hpos : ∀ i : Fin m, 0 < (Φ x).snd i := hΦ_snd_pos x hxΓ hxL
    have hf_top : ContDiffAt ℝ (⊤ : ℕ∞) f (Φ x) := contDiffAt_top_barrierTwo Λ γ hpos
    have hv_top : ContDiffAt ℝ (⊤ : ℕ∞) v x := hf_top.comp x hΦ_smooth.contDiffAt
    obtain ⟨hdiff_g, hdet_eq⟩ := det_fderiv_gradient_comp_affine e A hA_det
      (hf_top.of_le (by simp : (2 : WithTop ℕ∞) ≤ (⊤ : ℕ∞)))
    have hdet_f : M₀ * (∏ i : Fin m, (Φ x).snd i) ^ (α₀ / m) ≤ (fderiv ℝ (∇ f) (Φ x)).det :=
      (hpt (Φ x) (hnorm_fst_le x hxB) hpos).2.2.2
    have hz_ne : (e x).snd ≠ 0 :=
      mt (splitAffineIsometryEquiv_mem_subspace_iff hd.le L hdim hx₀ x).2 hxL
    have hdist_eq : Metric.infDist x (L : Set (EuclideanSpace ℝ (Fin n))) = ‖(e x).snd‖ :=
      infDist_subspace_eq_norm_snd hd.le L hdim hx₀ x
    have hpow_le : M * ‖(e x).snd‖ ^ α ≤ M₀ * (∏ i : Fin m, (Φ x).snd i) ^ (α₀ / m) :=
      infDist_rpow_le_prod_rpow hm hM hR hc₂_pos hα₀_neg hα₀_lt (norm_pos_iff.2 hz_ne)
        (hnorm_snd_lt x hxB) (hT_norm (e x).snd) (by simpa only [hΦ_snd] using hpos)
    refine ⟨hv_top, hdiff_g, ?_⟩
    have hv_eq : v = fun y ↦ f (A (e y)) := rfl
    rw [hdist_eq, hv_eq, hdet_eq]
    exact hpow_le.trans hdet_f
  refine ⟨v, hv_conv, hv_cont,
    fun x hx ↦ ⟨(hv_smooth_det x hx).1, (hv_smooth_det x hx).2.2⟩,
    fun x ⟨hxL, _⟩ ↦ ?_,
    fun x ⟨hxΓ, hxB⟩ ↦ ?_,
    fun U _ hUo hUc hUsub ↦ ?_⟩
  · have hsnd0 : (e x).snd = 0 :=
      (splitAffineIsometryEquiv_mem_subspace_iff hd.le L hdim hx₀ x).1 hxL
    have hprod0 : (∏ i : Fin m, (Φ x).snd i) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ ⟨0, hm⟩) (by simp [hΦ_snd, hsnd0])
    simp [v, f, barrierTwo_apply, hprod0, Real.zero_rpow hγ_pos.ne']
  · have hfst_sq : ‖(Φ x).fst‖ ^ 2 < Λ := by
      have h1 : ‖(Φ x).fst‖ < R := hnorm_fst_le x hxB
      have h2 : ‖(Φ x).fst‖ ^ 2 < R ^ 2 :=
        (sq_lt_sq₀ (norm_nonneg _) hR.le).2 h1
      linarith
    have hprod_nn : 0 ≤ (∏ i : Fin m, (Φ x).snd i) ^ γ :=
      Real.rpow_nonneg (Finset.prod_nonneg fun i _ ↦ hΦ_snd_nonneg x hxΓ i) γ
    dsimp only [v, f]; rw [barrierTwo_apply]
    exact mul_nonpos_of_nonpos_of_nonneg (by linarith) hprod_nn
  · rw [TauCeti.mongeAmpereMeasure_ite_eq_withDensity_det volume hUo
      (hv_conv.subset (hUsub.trans sdiff_subset) hUc)
      (fun x hx ↦
        ((hv_smooth_det x (hUsub hx)).1.differentiableAt (by simp)).differentiableWithinAt)
      (fun x hx ↦ (hv_smooth_det x (hUsub hx)).2.1.differentiableWithinAt)]
    refine withDensity_mono (ae_restrict_of_forall_mem hUo.measurableSet fun x hx ↦ ?_)
    exact ENNReal.ofReal_le_ofReal (hv_smooth_det x (hUsub hx)).2.2

end ConeBarrier

/-! ### 2. Existence and Uniqueness for Theorem B(2) -/

section TheoremBPart2

private lemma isClosed_of_isAffineConvexCone {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {Γ : Set E} {L : AffineSubspace ℝ E} {d : ℕ} (hΓ : IsAffineConvexCone Γ L d) :
    IsClosed Γ := by
  obtain ⟨_, _, x₁, _, hcone, _⟩ := isAffineConvexCone_iff.1 hΓ
  have hpre : Γ = (Homeomorph.addLeft (-x₁)) ⁻¹' ((-x₁) +ᵥ Γ) := by
    ext x; simp [Set.mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add]
  rw [hpre]
  exact (isConvexCone_iff.1 hcone).1.preimage (Homeomorph.addLeft (-x₁)).continuous

private lemma exists_bound_infDist_rpow_of_isCompact_disjoint {n : ℕ}
    {L : AffineSubspace ℝ (EuclideanSpace ℝ (Fin n))}
    (hLne : (L : Set (EuclideanSpace ℝ (Fin n))).Nonempty)
    {K : Set (EuclideanSpace ℝ (Fin n))} (hKc : IsCompact K)
    (hKL : Disjoint K (L : Set (EuclideanSpace ℝ (Fin n)))) (α M : ℝ) (hM : 0 < M) :
    ∃ B ≥ 0, ∀ x ∈ K, M * Metric.infDist x (L : Set (EuclideanSpace ℝ (Fin n))) ^ α ≤ B := by
  rcases K.eq_empty_or_nonempty with rfl | hKne
  · exact ⟨0, le_rfl, fun _ hx ↦ hx.elim⟩
  have hcont : Continuous (fun x : EuclideanSpace ℝ (Fin n) ↦
      Metric.infDist x (L : Set (EuclideanSpace ℝ (Fin n)))) :=
    Metric.continuous_infDist_pt (L : Set (EuclideanSpace ℝ (Fin n)))
  obtain ⟨x₁, hx₁, hmin⟩ := hKc.exists_isMinOn hKne hcont.continuousOn
  obtain ⟨x₂, _, hmax⟩ := hKc.exists_isMaxOn hKne hcont.continuousOn
  set δ : ℝ := Metric.infDist x₁ (L : Set (EuclideanSpace ℝ (Fin n)))
  set D : ℝ := Metric.infDist x₂ (L : Set (EuclideanSpace ℝ (Fin n)))
  have hδ : 0 < δ :=
    (L.isClosed_of_finiteDimensional.notMem_iff_infDist_pos hLne).1 (Set.disjoint_left.1 hKL hx₁)
  have hD : 0 < D := hδ.trans_le (isMaxOn_iff.1 hmax x₁ hx₁)
  refine ⟨M * max (D ^ α) (δ ^ α),
    mul_nonneg hM.le (le_max_of_le_left (Real.rpow_nonneg hD.le α)), fun x hx ↦ ?_⟩
  have hlo : δ ≤ Metric.infDist x (L : Set (EuclideanSpace ℝ (Fin n))) := isMinOn_iff.1 hmin x hx
  have hhi : Metric.infDist x (L : Set (EuclideanSpace ℝ (Fin n))) ≤ D := isMaxOn_iff.1 hmax x hx
  refine mul_le_mul_of_nonneg_left ?_ hM.le
  rcases le_or_gt 0 α with hα | hα
  · exact (Real.rpow_le_rpow (hδ.le.trans hlo) hhi hα).trans (le_max_left _ _)
  · exact (Real.rpow_le_rpow_of_nonpos hδ hlo hα.le).trans (le_max_right _ _)

private lemma lower_bound_of_mongeAmpere_sublevel {n : ℕ} (hn : 0 < n)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} [DecidablePred (· ∈ Ω)]
    (hΩo : IsOpen Ω) (hΩc : Convex ℝ Ω) (hΩb : Bornology.IsBounded Ω)
    {v : EuclideanSpace ℝ (Fin n) → ℝ} {ε Cε : ℝ} (hε : 0 < ε)
    {gk : ℕ → EuclideanSpace ℝ (Fin n) → ℝ}
    {uk : ℕ → EuclideanSpace ℝ (Fin n) → ℝ}
    (huk : ∀ k, TauCeti.IsAlexandrovDirichletSolution Ω
      ((volume.restrict Ω).withDensity (fun x ↦ ENNReal.ofReal (gk k x))) 0 (uk k))
    (hv_le : ∀ k, ∀ x ∈ Ω, v x ≤ uk k x)
    (hgk_le : ∀ k, ∀ x ∈ Ω, v x ≤ -ε → gk k x ≤ Cε) :
    ∃ C ≥ 0, ∀ k, ∀ x ∈ Ω,
      -ε - C * Metric.infDist x Ωᶜ ^ ((n : ℝ)⁻¹) ≤ uk k x := by
  have _ : Nontrivial (EuclideanSpace ℝ (Fin n)) :=
    ⟨⟨EuclideanSpace.single ⟨0, hn⟩ 1, 0, fun h ↦ by
      have := congrArg (fun z : EuclideanSpace ℝ (Fin n) ↦ z ⟨0, hn⟩) h; simp at this⟩⟩
  have hΩc_ne : Ωᶜ.Nonempty :=
    nonempty_compl.2 fun h ↦ NormedSpace.unbounded_univ ℝ (EuclideanSpace ℝ (Fin n)) (h ▸ hΩb)
  set Mε : ℝ≥0∞ := ENNReal.ofReal Cε * volume Ω
  have hMε_ne : Mε ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top hΩb.measure_lt_top.ne
  have hvol_pos : 0 < (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1)).toReal :=
    ENNReal.toReal_pos (measure_ball_pos volume (0 : EuclideanSpace ℝ (Fin n)) zero_lt_one).ne'
      measure_ball_ne_top
  set A : ℝ := 2 ^ (n + 1) * Metric.diam Ω ^ (n - 1) * Mε.toReal /
    (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1)).toReal
  have hA_nn : 0 ≤ A := by positivity
  set C : ℝ := A ^ ((n : ℝ)⁻¹)
  refine ⟨C, Real.rpow_nonneg hA_nn _, fun k x hxΩ ↦ ?_⟩
  by_cases hlt : uk k x < -ε
  · let G : Set (EuclideanSpace ℝ (Fin n)) := {y ∈ Ω | uk k y < -ε}
    let _ : DecidablePred (· ∈ G) := Classical.decPred _
    have hG_sub : G ⊆ Ω := fun _ hy ↦ hy.1
    have hG_open : IsOpen G := by
      have hG_eq : G = Ω ∩ (uk k) ⁻¹' Set.Iio (-ε) := rfl
      rw [hG_eq]
      exact (((isAlexandrovDirichletSolution_iff.1 (huk k)).2.1).mono
        subset_closure).isOpen_inter_preimage hΩo isOpen_Iio
    have hG_conv : Convex ℝ G :=
      (((isAlexandrovDirichletSolution_iff.1 (huk k)).1).subset subset_closure hΩc).convex_lt (-ε)
    have hG_bdd : Bornology.IsBounded G := hΩb.subset hG_sub
    have hk_sol := isAlexandrovDirichletSolution_iff.1 (huk k)
    let w : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦ uk k y + ε
    have hw_conv : ConvexOn ℝ G w :=
      (hk_sol.1.subset (hG_sub.trans subset_closure) hG_conv).add_const ε
    have hw_cont : ContinuousOn w (closure G) :=
      (hk_sol.2.1.mono (closure_mono hG_sub)).add continuousOn_const
    have hw_fr : ∀ y ∈ frontier G, 0 ≤ w y := fun y hy ↦ by
      dsimp only [w]
      by_cases hyΩ : y ∈ Ω
      · have hyG : y ∉ G := (hG_open.frontier_eq ▸ hy).2
        have : ¬ (uk k y < -ε) := fun h ↦ hyG ⟨hyΩ, h⟩
        linarith
      · have hyfr : y ∈ frontier Ω :=
          hΩo.frontier_eq.symm ▸ ⟨closure_mono hG_sub hy.1, hyΩ⟩
        have h0 : uk k y = 0 := hk_sol.2.2.1 hyfr
        linarith
    have hMA_w : TauCeti.mongeAmpereMeasure volume
        (fun y ↦ if y ∈ G then (w y : EReal) else ⊤) G ≤ Mε := by
      have hshift := TauCeti.mongeAmpereMeasure_ite_add_linearMap (volume : Measure _)
        (U := G) (uk k) 0 ε
      simp only [LinearMap.zero_apply, add_zero] at hshift
      have hrest := TauCeti.mongeAmpereMeasure_ite_eq_restrict (μ := (volume : Measure _))
        hG_open hG_conv hG_sub (hk_sol.1.subset subset_closure hΩc)
      rw [hshift, hrest, hk_sol.2.2.2, Measure.restrict_restrict_of_subset hG_sub,
        Measure.restrict_apply hG_open.measurableSet, inter_self,
        withDensity_apply _ hG_open.measurableSet]
      calc ∫⁻ y in G, ENNReal.ofReal (gk k y) ∂(volume.restrict Ω)
          ≤ ∫⁻ _ in G, ENNReal.ofReal Cε ∂(volume.restrict Ω) :=
            setLIntegral_mono' hG_open.measurableSet fun y hy ↦
              ENNReal.ofReal_le_ofReal (hgk_le k y hy.1 ((hv_le k y hy.1).trans hy.2.le))
        _ = ENNReal.ofReal Cε * (volume.restrict Ω) G := setLIntegral_const _ _
        _ ≤ Mε := by
            rw [Measure.restrict_apply hG_open.measurableSet, inter_eq_left.2 hG_sub]
            exact mul_le_mul_of_nonneg_left (measure_mono hG_sub) zero_le
    have hAMP := (TauCeti.ofReal_neg_pow_mul_addHaar_ball_le_mul_mongeAmpereMeasure
      (volume : Measure _) hG_open hG_bdd hw_conv hw_cont hw_fr ⟨hxΩ, hlt⟩).trans
      (mul_le_mul_of_nonneg_left hMA_w zero_le)
    rw [finrank_euclideanSpace_fin] at hAMP
    have hinf_le : Metric.infDist x Gᶜ ≤ Metric.infDist x Ωᶜ :=
      Metric.infDist_le_infDist_of_subset (compl_subset_compl.2 hG_sub) hΩc_ne
    have hdiam_le : Metric.diam G ≤ Metric.diam Ω := Metric.diam_mono hG_sub hΩb
    have hRHS_ne : (2 : ℝ≥0∞) ^ (n + 1) *
        ENNReal.ofReal (Metric.diam G ^ (n - 1) * Metric.infDist x Gᶜ) * Mε ≠ ⊤ :=
      ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofNat_ne_top)
        ENNReal.ofReal_ne_top) hMε_ne
    have hreal := ENNReal.toReal_mono hRHS_ne hAMP
    have hneg_pos : 0 < -w x := by dsimp only [w]; linarith
    rw [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal hneg_pos.le,
      ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofNat,
      ENNReal.toReal_ofReal (mul_nonneg (pow_nonneg diam_nonneg _) infDist_nonneg),
      ← le_div_iff₀ hvol_pos] at hreal
    have hpow_le : (-w x) ^ n ≤ A * Metric.infDist x Ωᶜ := by
      have h1 : (-w x) ^ n ≤
          (2 ^ (n + 1) * Metric.diam G ^ (n - 1) * Mε.toReal /
            (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1)).toReal) *
          Metric.infDist x Gᶜ := by convert hreal using 1; ring
      have h2 : 2 ^ (n + 1) * Metric.diam G ^ (n - 1) * Mε.toReal /
            (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1)).toReal ≤ A := by
        dsimp only [A]; gcongr
      exact h1.trans (mul_le_mul h2 hinf_le infDist_nonneg hA_nn)
    have hrpow : -w x ≤ C * Metric.infDist x Ωᶜ ^ ((n : ℝ)⁻¹) := by
      calc -w x = ((-w x) ^ n) ^ ((n : ℝ)⁻¹) :=
            (Real.pow_rpow_inv_natCast hneg_pos.le hn.ne').symm
        _ ≤ (A * Metric.infDist x Ωᶜ) ^ ((n : ℝ)⁻¹) :=
            Real.rpow_le_rpow (pow_nonneg hneg_pos.le n) hpow_le (by positivity)
        _ = C * Metric.infDist x Ωᶜ ^ ((n : ℝ)⁻¹) := Real.mul_rpow hA_nn infDist_nonneg
    dsimp only [w] at hrpow; linarith
  · have hnonneg : 0 ≤ C * Metric.infDist x Ωᶜ ^ ((n : ℝ)⁻¹) :=
      mul_nonneg (Real.rpow_nonneg hA_nn _) (Real.rpow_nonneg infDist_nonneg _)
    linarith

private lemma continuousOn_closure_of_boundary_lower_bound {n : ℕ} (hn : 0 < n)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩo : IsOpen Ω)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu_conv : ConvexOn ℝ Ω u)
    (hu_nonpos : ∀ x ∈ Ω, u x ≤ 0) (hu_fr : EqOn u 0 (frontier Ω))
    (hlow : ∀ ε > 0, ∃ C ≥ 0, ∀ x ∈ Ω,
      -ε - C * Metric.infDist x Ωᶜ ^ ((n : ℝ)⁻¹) ≤ u x) :
    ContinuousOn u (closure Ω) := by
  have hu_int : ContinuousOn u Ω := hu_conv.continuousOn hΩo
  intro x₀ hx₀
  by_cases hx₀Ω : x₀ ∈ Ω
  · exact (hu_int.continuousAt (hΩo.mem_nhds hx₀Ω)).continuousWithinAt
  · have hx₀fr : x₀ ∈ frontier Ω := hΩo.frontier_eq.symm ▸ ⟨hx₀, hx₀Ω⟩
    rw [Metric.continuousWithinAt_iff]
    intro η hη
    obtain ⟨C, hC, hC_le⟩ := hlow (η / 2) (half_pos hη)
    set δ : ℝ := (η / (2 * (C + 1))) ^ n
    have hδ : 0 < δ := pow_pos (by positivity) n
    refine ⟨δ, hδ, fun y hy hdist ↦ ?_⟩
    rw [Real.dist_eq, hu_fr hx₀fr, Pi.zero_apply, sub_zero]
    by_cases hyΩ : y ∈ Ω
    · have hinf_le : Metric.infDist y Ωᶜ ≤ dist y x₀ :=
        Metric.infDist_le_dist_of_mem hx₀Ω
      have hpow_le : Metric.infDist y Ωᶜ ^ ((n : ℝ)⁻¹) ≤ η / (2 * (C + 1)) := by
        calc Metric.infDist y Ωᶜ ^ ((n : ℝ)⁻¹)
            ≤ δ ^ ((n : ℝ)⁻¹) :=
              Real.rpow_le_rpow infDist_nonneg (hinf_le.trans hdist.le) (by positivity)
          _ = η / (2 * (C + 1)) :=
              Real.pow_rpow_inv_natCast (by positivity) hn.ne'
      have hCmul : C * Metric.infDist y Ωᶜ ^ ((n : ℝ)⁻¹) < η / 2 := by
        calc C * Metric.infDist y Ωᶜ ^ ((n : ℝ)⁻¹)
            ≤ C * (η / (2 * (C + 1))) := mul_le_mul_of_nonneg_left hpow_le hC
          _ < (C + 1) * (η / (2 * (C + 1))) :=
              mul_lt_mul_of_pos_right (lt_add_one C) (by positivity)
          _ = η / 2 := by field_simp [show C + 1 ≠ 0 by positivity]
      have huy_lo := hC_le y hyΩ
      have huy_hi := hu_nonpos y hyΩ
      rw [abs_lt]; exact ⟨by linarith, by linarith⟩
    · have hyfr : y ∈ frontier Ω := hΩo.frontier_eq.symm ▸ ⟨hy, hyΩ⟩
      rw [hu_fr hyfr, Pi.zero_apply, abs_zero]; exact hη

private lemma theorem_B_part2_measurable {n d : ℕ} (hd : d < n)
    {Ω Γ : Set (EuclideanSpace ℝ (Fin n))} [DecidablePred (· ∈ Ω)]
    {L : AffineSubspace ℝ (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsBoundedConvexDomain Ω) (hΓ : IsAffineConvexCone Γ L d) (hΩΓ : Ω ⊆ Γ)
    {α M : ℝ} (hα : 2 * (d : ℝ) - 2 * (n : ℝ) < α) (hM : 0 < M)
    {g : EuclideanSpace ℝ (Fin n) → ℝ} (hg_meas : Measurable g)
    (hg_nonneg : ∀ x ∈ Ω, 0 ≤ g x)
    (hg_le : ∀ x ∈ Ω, g x ≤ M * Metric.infDist x (L : Set (EuclideanSpace ℝ (Fin n))) ^ α) :
    ∃ u : EuclideanSpace ℝ (Fin n) → ℝ,
      TauCeti.IsAlexandrovDirichletSolution Ω
        ((volume.restrict Ω).withDensity (fun x ↦ ENNReal.ofReal (g x))) 0 u ∧
      ∀ u', TauCeti.IsAlexandrovDirichletSolution Ω
          ((volume.restrict Ω).withDensity (fun x ↦ ENNReal.ofReal (g x))) 0 u' →
        Set.EqOn u' u (closure Ω) := by
  have hn : 0 < n := Nat.zero_lt_of_lt hd
  have _ : Nontrivial (EuclideanSpace ℝ (Fin n)) :=
    ⟨⟨EuclideanSpace.single ⟨0, hn⟩ 1, 0, fun h ↦ by
      have := congrArg (fun z : EuclideanSpace ℝ (Fin n) ↦ z ⟨0, hn⟩) h; simp at this⟩⟩
  obtain ⟨hΩdom, hΩb⟩ := isBoundedConvexDomain_iff.1 hΩ
  obtain ⟨hΩo, hΩc, hΩne⟩ := isConvexDomain_iff.1 hΩdom
  obtain ⟨x₀, hx₀⟩ := (isAffineConvexCone_iff.1 hΓ).1
  have hLne : (L : Set (EuclideanSpace ℝ (Fin n))).Nonempty := ⟨x₀, hx₀⟩
  obtain ⟨R₀, hR₀⟩ := hΩb.closure.subset_ball x₀
  set R : ℝ := max R₀ 1
  have hR : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_right R₀ 1)
  have hΩcl_ball : closure Ω ⊆ Metric.ball x₀ R :=
    hR₀.trans (Metric.ball_subset_ball (le_max_left R₀ 1))
  have hΩcl_Γ : closure Ω ⊆ Γ := closure_minimal hΩΓ (isClosed_of_isAffineConvexCone hΓ)
  have hΩcl_sub : closure Ω ⊆ Γ ∩ Metric.ball x₀ R := subset_inter hΩcl_Γ hΩcl_ball
  have hΩ_disj_L : Disjoint Ω (L : Set (EuclideanSpace ℝ (Fin n))) :=
    (hΓ.disjoint_interior_of_lt_finrank (by rwa [finrank_euclideanSpace_fin])).symm.mono_left
      (interior_maximal hΩΓ hΩo)
  have hΩ_sub : Ω ⊆ (Γ ∩ Metric.ball x₀ R) \ (L : Set (EuclideanSpace ℝ (Fin n))) :=
    fun x hx ↦ ⟨hΩcl_sub (subset_closure hx), Set.disjoint_left.1 hΩ_disj_L hx⟩
  -- Step 1: Obtain the cone barrier `v` on `Γ ∩ B_R(x₀)`.
  obtain ⟨v, hv_conv, hv_cont, _, hv_L, hv_nonpos, hv_MA⟩ :=
    exists_cone_barrier hd hΓ hx₀ hα hM hR
  have hv_MA_Ω := hv_MA Ω hΩo hΩc hΩ_sub
  -- Step 2: Solve the truncated Dirichlet problems with `g_k = min(g, k + 1)`.
  let gk : ℕ → EuclideanSpace ℝ (Fin n) → ℝ := fun k x ↦ min (g x) ((k : ℝ) + 1)
  let νk : ℕ → Measure (EuclideanSpace ℝ (Fin n)) := fun k ↦
    (volume.restrict Ω).withDensity (fun x ↦ ENNReal.ofReal (gk k x))
  let ν : Measure (EuclideanSpace ℝ (Fin n)) :=
    (volume.restrict Ω).withDensity (fun x ↦ ENNReal.ofReal (g x))
  have hν_rest (f : EuclideanSpace ℝ (Fin n) → ℝ≥0∞) :
      ((volume.restrict Ω).withDensity f).restrict Ω = (volume.restrict Ω).withDensity f := by
    rw [restrict_withDensity hΩo.measurableSet, Measure.restrict_restrict_of_subset Subset.rfl]
  have hνk_fin : ∀ k, νk k Ω < ⊤ := fun k ↦ by
    rw [withDensity_apply _ hΩo.measurableSet]
    calc ∫⁻ x in Ω, ENNReal.ofReal (gk k x) ∂(volume.restrict Ω)
        ≤ ∫⁻ _ in Ω, ENNReal.ofReal ((k : ℝ) + 1) ∂(volume.restrict Ω) :=
          setLIntegral_mono' hΩo.measurableSet fun x _ ↦
            ENNReal.ofReal_le_ofReal (min_le_right _ _)
      _ = ENNReal.ofReal ((k : ℝ) + 1) * (volume.restrict Ω) Ω := setLIntegral_const _ _
      _ < ⊤ := by
          rw [Measure.restrict_apply hΩo.measurableSet, inter_self]
          exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hΩb.measure_lt_top
  choose uk huk using fun k ↦
    AlexandrovDirichlet.exists_isAlexandrovDirichletSolution_of_convexOn hΩo hΩc hΩb hΩne
      (hνk_fin k) (convexOn_const 0 hΩc.closure) continuousOn_const (fun _ _ ↦ rfl)
  -- Step 3: Comparison `v ≤ u_{k+1} ≤ u_k ≤ 0` on `Ω`.
  have hνk_le_ν (k : ℕ) : νk k ≤ ν :=
    withDensity_mono (Eventually.of_forall fun x ↦ ENNReal.ofReal_le_ofReal (min_le_left _ _))
  have hν_le_MAv : ν ≤ TauCeti.mongeAmpereMeasure volume
      (fun x ↦ if x ∈ Ω then (v x : EReal) else ⊤) :=
    (withDensity_mono (ae_restrict_of_forall_mem hΩo.measurableSet fun x hx ↦
      ENNReal.ofReal_le_ofReal (hg_le x hx))).trans hv_MA_Ω
  have hv_le_uk (k : ℕ) : ∀ x ∈ Ω, v x ≤ uk k x := fun x hx ↦ by
    have hk := isAlexandrovDirichletSolution_iff.1 (huk k)
    exact TauCeti.le_of_mongeAmpereMeasure_le_of_le_frontier volume hΩo hΩb
      (hk.1.subset subset_closure hΩc) (hv_conv.subset (subset_closure.trans hΩcl_sub) hΩc)
      hk.2.1 (hv_cont.mono hΩcl_sub)
      (by rw [hk.2.2.2, hν_rest]; exact (hνk_le_ν k).trans hν_le_MAv)
      (fun z hz ↦ by
        rw [hk.2.2.1 hz]; exact hv_nonpos z (hΩcl_sub (frontier_subset_closure hz))) hx
  have huk_succ_le (k : ℕ) : ∀ x ∈ Ω, uk (k + 1) x ≤ uk k x := fun x hx ↦ by
    have hk := isAlexandrovDirichletSolution_iff.1 (huk k)
    have hk1 := isAlexandrovDirichletSolution_iff.1 (huk (k + 1))
    have hmono : νk k ≤ νk (k + 1) := withDensity_mono (Eventually.of_forall fun z ↦
      ENNReal.ofReal_le_ofReal (min_le_min_left (g z) (by push_cast; linarith)))
    exact TauCeti.le_of_mongeAmpereMeasure_le_of_le_frontier volume hΩo hΩb
      (hk.1.subset subset_closure hΩc) (hk1.1.subset subset_closure hΩc) hk.2.1 hk1.2.1
      (by rw [hk.2.2.2, hk1.2.2.2, hν_rest, hν_rest]; exact hmono)
      (fun z hz ↦ by rw [hk.2.2.1 hz, hk1.2.2.1 hz]) hx
  have huk_nonpos (k : ℕ) : ∀ x ∈ Ω, uk k x ≤ 0 := fun x hx ↦ by
    have hk := isAlexandrovDirichletSolution_iff.1 (huk k)
    exact TauCeti.le_of_mongeAmpereMeasure_le_of_le_frontier volume hΩo hΩb
      (convexOn_const (0 : ℝ) hΩc) (hk.1.subset subset_closure hΩc) continuousOn_const hk.2.1
      (by rw [TauCeti.mongeAmpereMeasure_ite_const volume 0]; exact Measure.zero_le _)
      (fun z hz ↦ (hk.2.2.1 hz).le) hx
  -- Step 4: Pointwise limit `u`, convexity on `Ω`, and Rockafellar local uniform convergence.
  let u : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ if x ∈ Ω then ⨅ k : ℕ, uk k x else 0
  have hu_fr : EqOn u 0 (frontier Ω) := fun x hx ↦ by
    simp [u, (hΩo.frontier_eq ▸ hx).2]
  have hpt : ∀ x ∈ Ω, Tendsto (fun k ↦ uk k x) atTop (𝓝 (u x)) := fun x hx ↦ by
    simp only [u, hx, ↓reduceIte]
    exact tendsto_atTop_ciInf (antitone_nat_of_succ_le fun k ↦ huk_succ_le k x hx)
      ⟨v x, by rintro _ ⟨k, rfl⟩; exact hv_le_uk k x hx⟩
  have hu_nonpos : ∀ x ∈ Ω, u x ≤ 0 := fun x hx ↦
    le_of_tendsto (hpt x hx) (Eventually.of_forall fun k ↦ huk_nonpos k x hx)
  have hu_conv_Ω : ConvexOn ℝ Ω u :=
    TauCeti.convexOn_of_tendsto
      (Eventually.of_forall fun k ↦ (isAlexandrovDirichletSolution_iff.1 (huk k)).1.subset
        subset_closure hΩc) hpt
  have hloc : TendstoLocallyUniformlyOn uk u atTop Ω :=
    Convex.tendstoLocallyUniformlyOn_of_tendsto hΩo
      (Eventually.of_forall fun k ↦ (isAlexandrovDirichletSolution_iff.1 (huk k)).1.subset
        subset_closure hΩc) hpt
  -- Step 5: Weak convergence of Monge–Ampère measures identifies `MA_u = ν.restrict Ω`.
  have hν_fin_compact : ∀ K, IsCompact K → K ⊆ Ω → (ν.restrict Ω) K < ⊤ := fun K hKc hKΩ ↦ by
    obtain ⟨B, _, hB⟩ := exists_bound_infDist_rpow_of_isCompact_disjoint hLne hKc
      (hΩ_disj_L.mono_left hKΩ) α M hM
    rw [hν_rest, withDensity_apply _ hKc.measurableSet]
    calc ∫⁻ x in K, ENNReal.ofReal (g x) ∂(volume.restrict Ω)
        ≤ ∫⁻ _ in K, ENNReal.ofReal B ∂(volume.restrict Ω) :=
          setLIntegral_mono' hKc.measurableSet fun x hx ↦
            ENNReal.ofReal_le_ofReal ((hg_le x (hKΩ hx)).trans (hB x hx))
      _ = ENNReal.ofReal B * (volume.restrict Ω) K := setLIntegral_const _ _
      _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top
          ((Measure.restrict_apply_le _ _).trans_lt hKc.measure_lt_top)
  have hMA_u : TauCeti.mongeAmpereMeasure volume
      (fun x ↦ if x ∈ Ω then (u x : EReal) else ⊤) = ν.restrict Ω := by
    refine TauCeti.measure_eq_of_forall_integral_eq_on hΩo
      (fun K hKc hKΩ ↦ TauCeti.mongeAmpereMeasure_lt_top volume
        (convexOn_iff_convex_epigraph_ite.1 hu_conv_Ω) ite_ne_bot Measure.AbsolutelyContinuous.rfl
        hKc (by rwa [setOf_ite_ne_top, hΩo.interior_eq]))
      hν_fin_compact
      (by
        simpa [setOf_ite_ne_top, hΩo.interior_eq] using
          TauCeti.mongeAmpereMeasure_compl_interior (volume : Measure _)
            (f := fun x ↦ if x ∈ Ω then (u x : EReal) else ⊤))
      (by rw [Measure.restrict_apply hΩo.measurableSet.compl, compl_inter_self, measure_empty])
      fun φ hφΩ ↦ ?_
    have hlim := TauCeti.tendsto_integral_mongeAmpereMeasure_of_tendstoLocallyUniformlyOn hΩo
      (fun k ↦ (isAlexandrovDirichletSolution_iff.1 (huk k)).1.subset subset_closure hΩc)
      hloc φ hφΩ
    obtain ⟨B, _, hB⟩ := exists_bound_infDist_rpow_of_isCompact_disjoint hLne φ.hasCompactSupport
      (hΩ_disj_L.mono_left hφΩ) α M hM
    obtain ⟨N, hN⟩ := exists_nat_ge B
    have hev : ∀ᶠ k in atTop,
        ∫ x, φ x ∂TauCeti.mongeAmpereMeasure volume
          (fun z ↦ if z ∈ Ω then (uk k z : EReal) else ⊤) =
        ∫ x, φ x ∂ν.restrict Ω := by
      refine eventually_atTop.2 ⟨N, fun k hk ↦ ?_⟩
      rw [(isAlexandrovDirichletSolution_iff.1 (huk k)).2.2.2, hν_rest, hν_rest]
      rw [integral_withDensity_eq_integral_toReal_smul
            ((hg_meas.min measurable_const).ennreal_ofReal)
            (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top),
          integral_withDensity_eq_integral_toReal_smul hg_meas.ennreal_ofReal
            (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
      refine integral_congr_ae (ae_restrict_of_forall_mem hΩo.measurableSet fun x hxΩ ↦ ?_)
      by_cases hxφ : x ∈ tsupport φ
      · have hgx : g x ≤ (k : ℝ) + 1 := by
          have hkN : (N : ℝ) ≤ (k : ℝ) := Nat.cast_le.2 hk
          linarith [(hg_le x hxΩ).trans (hB x hxφ)]
        dsimp only
        rw [ENNReal.toReal_ofReal (le_min (hg_nonneg x hxΩ) (by positivity)),
          ENNReal.toReal_ofReal (hg_nonneg x hxΩ), min_eq_left hgx]
      · have hφ0 : φ x = 0 := by
          by_contra hne; exact hxφ (subset_tsupport φ hne)
        simp [hφ0]
    exact tendsto_nhds_unique hlim (tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm))
  -- Step 6: Boundary continuity via the Alexandrov maximum principle on `{u_k < -ε}`.
  have hu_cont : ContinuousOn u (closure Ω) :=
    continuousOn_closure_of_boundary_lower_bound hn hΩo hu_conv_Ω hu_nonpos hu_fr fun ε hε ↦ by
      let Kε : Set (EuclideanSpace ℝ (Fin n)) := {x ∈ closure Ω | v x ≤ -ε}
      have hKε_closed : IsClosed Kε :=
        (hv_cont.mono hΩcl_sub).preimage_isClosed_of_isClosed isClosed_closure isClosed_Iic
      have hKε_comp : IsCompact Kε := hΩb.isCompact_closure.of_isClosed_subset hKε_closed
        fun _ hx ↦ hx.1
      have hKε_disj : Disjoint Kε (L : Set (EuclideanSpace ℝ (Fin n))) :=
        Set.disjoint_left.2 fun x hxK hxL ↦ by
          have hv0 : v x = 0 := hv_L x ⟨hxL, hΩcl_ball hxK.1⟩
          have hvle : v x ≤ -ε := hxK.2
          linarith
      obtain ⟨Cε, _, hCε_le⟩ := exists_bound_infDist_rpow_of_isCompact_disjoint hLne hKε_comp
        hKε_disj α M hM
      obtain ⟨C, hC, hC_uk⟩ := lower_bound_of_mongeAmpere_sublevel hn hΩo hΩc hΩb hε huk
        hv_le_uk fun k x hxΩ hvx ↦ (min_le_left _ _).trans
          ((hg_le x hxΩ).trans (hCε_le x ⟨subset_closure hxΩ, hvx⟩))
      exact ⟨C, hC, fun x hxΩ ↦
        ge_of_tendsto (hpt x hxΩ) (Eventually.of_forall fun k ↦ hC_uk k x hxΩ)⟩
  -- Step 7: Assemble the solution and conclude uniqueness by comparison.
  have hu_sol : TauCeti.IsAlexandrovDirichletSolution Ω ν 0 u :=
    isAlexandrovDirichletSolution_iff.2
      ⟨hu_conv_Ω.closure_of_continuousOn hu_cont, hu_cont, hu_fr, hMA_u⟩
  exact ⟨u, hu_sol, fun u' hu' ↦
    TauCeti.eqOn_of_isAlexandrovDirichletSolution hΩo hΩc hΩb hu' hu_sol⟩

/-- **Existence and uniqueness for singular Monge–Ampère Dirichlet problems (Theorem B(2),
`\label{thm_B}` part `\label{item_thmB2}`).** Let `Γ ⊆ ℝⁿ` be an affine convex cone whose
ridge `L` has dimension `d < n`, let `Ω ⊆ Γ` be a bounded convex domain, let `α > 2d - 2n` and
`M > 0`, and let `g : ℝⁿ → ℝ` satisfy domain measurability `Measurable (Ω.domRestrict g)` on
`Ω` with `0 ≤ g(x) ≤ M dist(x, L)^α` on `Ω`. Then there exists a unique unweighted Alexandrov
Dirichlet solution `u ∈ C(closure Ω)` to `det D²u = g` in `Ω`, `u|_{∂Ω} = 0`. -/
theorem theorem_B_part2 {n d : ℕ} (hd : d < n)
    {Ω Γ : Set (EuclideanSpace ℝ (Fin n))} [DecidablePred (· ∈ Ω)]
    {L : AffineSubspace ℝ (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsBoundedConvexDomain Ω) (hΓ : IsAffineConvexCone Γ L d) (hΩΓ : Ω ⊆ Γ)
    {α M : ℝ} (hα : 2 * (d : ℝ) - 2 * (n : ℝ) < α) (hM : 0 < M)
    {g : EuclideanSpace ℝ (Fin n) → ℝ} (hg_meas : Measurable (Ω.domRestrict g))
    (hg_nonneg : ∀ x ∈ Ω, 0 ≤ g x)
    (hg_le : ∀ x ∈ Ω, g x ≤ M * Metric.infDist x (L : Set (EuclideanSpace ℝ (Fin n))) ^ α) :
    ∃ u : EuclideanSpace ℝ (Fin n) → ℝ,
      TauCeti.IsAlexandrovDirichletSolution Ω
        ((volume.restrict Ω).withDensity (fun x ↦ ENNReal.ofReal (g x))) 0 u ∧
      ∀ u', TauCeti.IsAlexandrovDirichletSolution Ω
          ((volume.restrict Ω).withDensity (fun x ↦ ENNReal.ofReal (g x))) 0 u' →
        Set.EqOn u' u (closure Ω) := by
  have hΩo : IsOpen Ω := (isConvexDomain_iff.1 (isBoundedConvexDomain_iff.1 hΩ).1).1
  let g' : EuclideanSpace ℝ (Fin n) → ℝ := Ω.indicator g
  have hg'_meas : Measurable g' := by
    refine measurable_of_restrict_of_restrict_compl hΩo.measurableSet ?_ ?_
    · have heq : Ω.domRestrict g' = Ω.domRestrict g :=
        funext fun ⟨x, hx⟩ ↦ by
          dsimp only [g']
          rw [Set.domRestrict_apply, Set.domRestrict_apply, Set.indicator_of_mem hx]
      rwa [heq]
    · have heq : Ωᶜ.domRestrict g' = fun _ ↦ (0 : ℝ) :=
        funext fun ⟨x, hx⟩ ↦ by
          rw [Set.domRestrict_apply]
          exact Set.indicator_of_notMem hx g
      rw [heq]
      exact measurable_const
  have hν_eq :
      (volume.restrict Ω).withDensity (fun x ↦ ENNReal.ofReal (g' x)) =
        (volume.restrict Ω).withDensity (fun x ↦ ENNReal.ofReal (g x)) :=
    withDensity_congr_ae (ae_restrict_of_forall_mem hΩo.measurableSet fun x hx ↦
      congrArg ENNReal.ofReal (Set.indicator_of_mem hx g))
  obtain ⟨u, hsol, huniq⟩ := theorem_B_part2_measurable hd hΩ hΓ hΩΓ hα hM hg'_meas
    (fun x hx ↦ by
      dsimp only [g']
      rw [Set.indicator_of_mem hx]
      exact hg_nonneg x hx)
    (fun x hx ↦ by
      dsimp only [g']
      rw [Set.indicator_of_mem hx]
      exact hg_le x hx)
  rw [hν_eq] at hsol
  exact ⟨u, hsol, fun u' hu' ↦ huniq u' (hν_eq ▸ hu')⟩

end TheoremBPart2

end Papers.arxiv_2610_12165
end
