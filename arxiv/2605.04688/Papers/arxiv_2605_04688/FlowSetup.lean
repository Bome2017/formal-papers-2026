module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ziqian Li, Enrique Zuazua, "Hamiltonian
   Interface Dynamics for Reduced-Order Optimization of Incompressible Mixing",
   arXiv:2605.04688, https://arxiv.org/abs/2605.04688. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.Caratheodory
public import Papers.arxiv_2605_04688.ControlSpace

import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Smooth Cutoff Extension and Global Carathéodory Hamiltonian Flow

$L^1$/$L^2$ Cauchy--Schwarz bounds on `ControlSpace N T`, compactly supported $C^\infty$ cutoff
extensions of the stream-function basis $\{h_k\}_{k=1}^N$ from an open neighborhood $W \supseteq
\overline{\Omega}$ to all of $\mathbb{R}^2$, and the global forward and inverse Carathéodory
Hamiltonian flow maps $\Phi_\psi(t; \cdot)$ and $\Phi_\psi(t; \cdot)^{-1}$.

## Main declarations

* `Papers.arxiv_2605_04688.integrableOn_norm_control`,
  `Papers.arxiv_2605_04688.integral_norm_control_le_sub`,
  `Papers.arxiv_2605_04688.integral_norm_control_le`: $L^1$ integrability and Cauchy--Schwarz
  estimates on `ControlSpace N T`.
* `Papers.arxiv_2605_04688.exists_smooth_cutoff`, `Papers.arxiv_2605_04688.extBasis`:
  globally $C^\infty$ compactly supported cutoff extension of $\{h_k\}$ agreeing with $\{h_k\}$ on
  an open neighborhood of $\overline{\Omega}$.
* `Papers.arxiv_2605_04688.extVelocityField`,
  `Papers.arxiv_2605_04688.isCaratheodoryLipschitzOn_extVelocityField`: global
  $L^1$-Carathéodory-Lipschitz extended Hamiltonian velocity field.
* `Papers.arxiv_2605_04688.hamiltonianFlow`, `Papers.arxiv_2605_04688.hamiltonianFlowInv`,
  `Papers.arxiv_2605_04688.hamiltonianFlowInv_hamiltonianFlow`,
  `Papers.arxiv_2605_04688.hamiltonianFlow_hamiltonianFlowInv`: forward and inverse Carathéodory
  Hamiltonian flows.

## Source correspondence

* `arXiv:2605.04688`, `main.tex`:
  - Section 2 and Section 3.1 (Theorem 3.3 (`prop:H3`)(i),
    Steps 1--3): Carathéodory construction of the Hamiltonian flow $\Phi_\psi$.

## Formalization Notes

None in the results formalized in this module.
-/

public section

open Filter MeasureTheory Set
open scoped ContDiff ENNReal NNReal InnerProductSpace Topology

namespace Papers.arxiv_2605_04688

/-! ### $L^1$ integrability and Cauchy--Schwarz bounds on `ControlSpace N T` -/

section ControlL1

/-- Every control $u \in L^2(0, T; \mathbb{R}^N)$ has norm integrable on $[0, T]$. -/
theorem integrableOn_norm_control {N : ℕ} {T : ℝ} (u : ControlSpace N T) :
    IntegrableOn (fun t ↦ ‖u t‖) (Icc 0 T) :=
  ((Lp.memLp u).integrable one_le_two).norm

/-- Every control $u \in L^2(0, T; \mathbb{R}^N)$ is integrable on $[0, T]$. -/
theorem integrableOn_control {N : ℕ} {T : ℝ} (u : ControlSpace N T) :
    IntegrableOn (fun t ↦ u t) (Icc 0 T) :=
  (Lp.memLp u).integrable one_le_two

/-- Cauchy--Schwarz bound on a subinterval $[a, b] \subseteq [0, T]$:
$\int_a^b |u(\tau)|\,d\tau \le \sqrt{b - a}\,\|u\|_{L^2(0, T; \mathbb{R}^N)}$. -/
theorem integral_norm_control_le_sub {N : ℕ} {T a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ T)
    (u : ControlSpace N T) :
    ∫ t in a..b, ‖u t‖ ≤ Real.sqrt (b - a) * ‖u‖ := by
  have hsub : Icc a b ⊆ Icc 0 T := Icc_subset_Icc ha hb
  let μ : Measure ℝ := volume.restrict (Icc a b)
  have hu_mem : MemLp (fun t ↦ ‖u t‖) (ENNReal.ofReal 2) μ := by
    simpa only [ENNReal.ofReal_ofNat] using
      ((Lp.memLp u).norm).mono_measure (Measure.restrict_mono hsub le_rfl)
  have h1_mem : MemLp (fun _ : ℝ ↦ (1 : ℝ)) (ENNReal.ofReal 2) μ := memLp_const 1
  have hconj : Real.HolderConjugate 2 2 := by
    rw [Real.holderConjugate_iff]; norm_num
  have hcs := MeasureTheory.integral_mul_norm_le_Lp_mul_Lq hconj h1_mem hu_mem
  have hlhs : ∫ t in a..b, ‖u t‖ = ∫ t, ‖(1 : ℝ) * ‖u t‖‖ ∂μ := by
    rw [intervalIntegral.integral_of_le hab, ← integral_Icc_eq_integral_Ioc]
    refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
    simp
  have h1_lp : (∫ t, ‖(1 : ℝ)‖ ^ (2 : ℝ) ∂μ) ^ (1 / (2 : ℝ)) = Real.sqrt (b - a) := by
    have hmeas : (μ univ).toReal = b - a := by
      simp [μ, Real.volume_Icc, ENNReal.toReal_ofReal (sub_nonneg.mpr hab)]
    rw [Real.sqrt_eq_rpow]
    simp [integral_const, smul_eq_mul, Measure.real, hmeas]
  have hu_lp : (∫ t, ‖‖u t‖‖ ^ (2 : ℝ) ∂μ) ^ (1 / (2 : ℝ)) ≤ ‖u‖ := by
    have hnorm_sq : ∫ t in Icc 0 T, ‖u t‖ ^ 2 = ‖u‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
      exact (real_inner_self_eq_norm_sq (u t)).symm
    have hle_sq : ∫ t in Icc a b, ‖u t‖ ^ 2 ≤ ‖u‖ ^ 2 := by
      rw [← hnorm_sq]
      exact setIntegral_mono_set (Lp.memLp u).norm.integrable_sq
        (Eventually.of_forall fun t ↦ sq_nonneg _) (Eventually.of_forall hsub)
    have hrpow_eq : (∫ t, ‖‖u t‖‖ ^ (2 : ℝ) ∂μ) ^ (1 / (2 : ℝ)) =
        Real.sqrt (∫ t in Icc a b, ‖u t‖ ^ 2) := by
      rw [Real.sqrt_eq_rpow]
      congr 1
      refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
      simp
    rw [hrpow_eq]
    exact Real.sqrt_le_iff.mpr ⟨norm_nonneg u, hle_sq⟩
  rw [hlhs]
  calc ∫ t, ‖(1 : ℝ) * ‖u t‖‖ ∂μ
    _ ≤ (∫ t, ‖(1 : ℝ)‖ ^ (2 : ℝ) ∂μ) ^ (1 / (2 : ℝ)) *
          (∫ t, ‖‖u t‖‖ ^ (2 : ℝ) ∂μ) ^ (1 / (2 : ℝ)) := by
        simpa only [norm_mul, norm_one, one_mul, norm_norm] using hcs
    _ = Real.sqrt (b - a) * (∫ t, ‖‖u t‖‖ ^ (2 : ℝ) ∂μ) ^ (1 / (2 : ℝ)) := by rw [h1_lp]
    _ ≤ Real.sqrt (b - a) * ‖u‖ :=
        mul_le_mul_of_nonneg_left hu_lp (Real.sqrt_nonneg _)

/-- Cauchy--Schwarz bound
$\int_0^T |u(\tau)|\,d\tau \le \sqrt{T}\,\|u\|_{L^2(0, T; \mathbb{R}^N)}$. -/
theorem integral_norm_control_le {N : ℕ} {T : ℝ} (hT : 0 ≤ T) (u : ControlSpace N T) :
    ∫ t in (0 : ℝ)..T, ‖u t‖ ≤ Real.sqrt T * ‖u‖ := by
  simpa only [sub_zero] using integral_norm_control_le_sub le_rfl hT le_rfl u

/-- Restricting an $L^1$-Carathéodory-Lipschitz vector field to a closed subinterval. -/
theorem isCaratheodoryLipschitzOn_mono_Icc {E : Type*} [NormedAddCommGroup E]
    {f : ℝ → E → E} {a b a' b' : ℝ} {k : ℝ → ℝ}
    (hf : ODE.IsCaratheodoryLipschitzOn f a b k)
    (ha : a ≤ a') (hab' : a' ≤ b') (hb : b' ≤ b) :
    ODE.IsCaratheodoryLipschitzOn f a' b' k := by
  have hsub : Icc a' b' ⊆ Icc a b := Icc_subset_Icc ha hb
  exact ⟨hab', hf.integrableOn_bound.mono_set hsub,
    ae_restrict_of_ae_restrict_of_subset hsub hf.ae_nonneg,
    fun x ↦ (hf.aestronglyMeasurable x).mono_measure (Measure.restrict_mono hsub le_rfl),
    hf.integrableOn_zero.mono_set hsub,
    ae_restrict_of_ae_restrict_of_subset hsub hf.ae_lipschitz⟩

end ControlL1

/-! ### Smooth compactly-supported cutoff extension of the stream-function basis -/

section CutoffExtension

/-- Existence of a compactly supported $C^\infty$ cutoff function $\chi : \mathbb{R}^2 \to
\mathbb{R}$ supported inside an open set $W$ and equal to $1$ on an open neighborhood of a compact
subset $K \subseteq W$. -/
theorem exists_smooth_cutoff {K W : Set (EuclideanSpace ℝ (Fin 2))}
    (hK : IsCompact K) (hW : IsOpen W) (hKW : K ⊆ W) :
    ∃ χ : EuclideanSpace ℝ (Fin 2) → ℝ,
      ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧ tsupport χ ⊆ W ∧
        ∃ U : Set (EuclideanSpace ℝ (Fin 2)), IsOpen U ∧ K ⊆ U ∧ ∀ x ∈ U, χ x = 1 := by
  have hball : ∀ x ∈ K, ∃ r : ℝ, 0 < r ∧ Metric.closedBall x r ⊆ W := fun x hx ↦
    Metric.nhds_basis_closedBall.mem_iff.mp (hW.mem_nhds (hKW hx))
  choose r hr_pos hr_sub using fun x : K ↦ hball x.1 x.2
  have hcov : K ⊆ ⋃ x : K, Metric.ball x.1 (r x / 2) := fun y hy ↦
    mem_iUnion.mpr ⟨⟨y, hy⟩, Metric.mem_ball_self (half_pos (hr_pos ⟨y, hy⟩))⟩
  obtain ⟨s, hs⟩ := hK.elim_finite_subcover (fun x : K ↦ Metric.ball x.1 (r x / 2))
    (fun _ ↦ Metric.isOpen_ball) hcov
  let b : K → ContDiffBump (E := EuclideanSpace ℝ (Fin 2)) (0 : EuclideanSpace ℝ (Fin 2)) :=
    fun x ↦ ⟨r x / 2, r x, half_pos (hr_pos x), half_lt_self (hr_pos x)⟩
  let bump : K → EuclideanSpace ℝ (Fin 2) → ℝ := fun x y ↦ b x (y - x.1)
  let χ : EuclideanSpace ℝ (Fin 2) → ℝ := fun y ↦ 1 - ∏ x ∈ s, (1 - bump x y)
  have hprod_smooth : ContDiff ℝ ∞ (fun y ↦ ∏ x ∈ s, (1 - bump x y)) := by
    classical
    refine Finset.induction_on s (by simpa using contDiff_const) fun a s' _ ih ↦ ?_
    have hstep : (fun y ↦ ∏ x ∈ insert a s', (1 - bump x y)) =
        fun y ↦ (1 - bump a y) * ∏ x ∈ s', (1 - bump x y) := by
      ext y; exact Finset.prod_insert (by assumption)
    rw [hstep]
    exact (contDiff_const.sub ((b a).contDiff.comp (contDiff_id.sub contDiff_const))).mul ih
  have hχ_smooth : ContDiff ℝ ∞ χ := contDiff_const.sub hprod_smooth
  let C : Set (EuclideanSpace ℝ (Fin 2)) := ⋃ x ∈ s, Metric.closedBall x.1 (r x)
  have hC_compact : IsCompact C :=
    s.isCompact_biUnion fun x _ ↦ isCompact_closedBall x.1 (r x)
  have hC_sub : C ⊆ W := iUnion₂_subset fun x _ ↦ hr_sub x
  have hsupp_sub : Function.support χ ⊆ C := by
    intro y hy
    by_contra hyC
    have hzero : ∀ x ∈ s, bump x y = 0 := fun x hx ↦ by
      have hnot : y ∉ Metric.closedBall x.1 (r x) := fun hm ↦ hyC (mem_biUnion hx hm)
      have hgt : r x < ‖y - x.1‖ := by
        simpa [Metric.mem_closedBall, dist_eq_norm] using hnot
      exact (b x).zero_of_le_dist (by simpa [b, dist_eq_norm] using hgt.le)
    have hprod_one : ∏ x ∈ s, (1 - bump x y) = 1 :=
      Finset.prod_eq_one fun x hx ↦ by rw [hzero x hx, sub_zero]
    have hχy : χ y = 0 := by simp [χ, hprod_one]
    exact hy hχy
  have htsupp : tsupport χ ⊆ C :=
    hC_compact.isClosed.closure_subset_iff.mpr hsupp_sub
  refine ⟨χ, hχ_smooth, hC_compact.of_isClosed_subset isClosed_closure htsupp, htsupp.trans hC_sub,
    ⋃ x ∈ s, Metric.ball x.1 (r x / 2), isOpen_biUnion fun _ _ ↦ Metric.isOpen_ball, hs, ?_⟩
  intro y hy
  obtain ⟨x, hx_mem, hy_ball⟩ := mem_iUnion₂.mp hy
  have hbx : bump x y = 1 :=
    (b x).one_of_mem_closedBall (by
      simpa [b, Metric.mem_closedBall, dist_eq_norm] using
        (Metric.mem_ball.mp hy_ball).le)
  have hprod : ∏ z ∈ s, (1 - bump z y) = 0 :=
    Finset.prod_eq_zero hx_mem (by simp [hbx])
  simp [χ, hprod]

/-- Compactly supported smooth cutoff chosen for a bounded $C^2$ domain $\Omega$ and an open
neighborhood $W \supseteq \overline{\Omega}$. -/
@[nolint defsWithUnderscore]
noncomputable def basisCutoff {Ω W : Set (EuclideanSpace ℝ (Fin 2))} {N : ℕ}
    {h : Fin N → EuclideanSpace ℝ (Fin 2) → ℝ}
    (hΩ : TauCeti.IsC2BoundedDomain Ω) (hb : IsStreamBasis Ω W h) :
    EuclideanSpace ℝ (Fin 2) → ℝ :=
  (exists_smooth_cutoff hΩ.isBounded.isCompact_closure
    (isStreamBasis_def Ω W h ▸ hb).1 (isStreamBasis_def Ω W h ▸ hb).2.1).choose

private lemma basisCutoff_spec {Ω W : Set (EuclideanSpace ℝ (Fin 2))} {N : ℕ}
    {h : Fin N → EuclideanSpace ℝ (Fin 2) → ℝ}
    (hΩ : TauCeti.IsC2BoundedDomain Ω) (hb : IsStreamBasis Ω W h) :
    ContDiff ℝ ∞ (basisCutoff hΩ hb) ∧ HasCompactSupport (basisCutoff hΩ hb) ∧
      tsupport (basisCutoff hΩ hb) ⊆ W ∧
      ∃ U, IsOpen U ∧ closure Ω ⊆ U ∧ ∀ x ∈ U, basisCutoff hΩ hb x = 1 :=
  (exists_smooth_cutoff hΩ.isBounded.isCompact_closure
    (isStreamBasis_def Ω W h ▸ hb).1 (isStreamBasis_def Ω W h ▸ hb).2.1).choose_spec

/-- Globally $C^\infty$ compactly supported extension of the basis $\{h_k\}_{k=1}^N$ to
$\mathbb{R}^2$, agreeing with $\{h_k\}$ on an open neighborhood of $\overline{\Omega}$. -/
@[nolint defsWithUnderscore]
noncomputable def extBasis {Ω W : Set (EuclideanSpace ℝ (Fin 2))} {N : ℕ}
    {h : Fin N → EuclideanSpace ℝ (Fin 2) → ℝ}
    (hΩ : TauCeti.IsC2BoundedDomain Ω) (hb : IsStreamBasis Ω W h) (k : Fin N)
    (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  basisCutoff hΩ hb x * h k x

/-- Definitional unfolding of `extBasis`. -/
lemma extBasis_def {Ω W : Set (EuclideanSpace ℝ (Fin 2))} {N : ℕ}
    {h : Fin N → EuclideanSpace ℝ (Fin 2) → ℝ}
    (hΩ : TauCeti.IsC2BoundedDomain Ω) (hb : IsStreamBasis Ω W h) (k : Fin N)
    (x : EuclideanSpace ℝ (Fin 2)) :
    extBasis hΩ hb k x = basisCutoff hΩ hb x * h k x := by
  rw [extBasis]

/-- Each extended basis function `extBasis hΩ hb k` is globally $C^\infty$ on $\mathbb{R}^2$. -/
theorem contDiff_extBasis {Ω W : Set (EuclideanSpace ℝ (Fin 2))} {N : ℕ}
    {h : Fin N → EuclideanSpace ℝ (Fin 2) → ℝ}
    (hΩ : TauCeti.IsC2BoundedDomain Ω) (hb : IsStreamBasis Ω W h) (k : Fin N) :
    ContDiff ℝ ∞ (extBasis hΩ hb k) := by
  have hb' := isStreamBasis_def Ω W h ▸ hb
  have hspec := basisCutoff_spec hΩ hb
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : x ∈ W
  · have heq : extBasis hΩ hb k = fun y ↦ basisCutoff hΩ hb y * h k y := by
      ext y; exact extBasis_def hΩ hb k y
    rw [heq]
    exact hspec.1.contDiffAt.mul ((hb'.2.2.1 k).contDiffAt (hb'.1.mem_nhds hx))
  · have hnhds : (tsupport (basisCutoff hΩ hb))ᶜ ∈ 𝓝 x :=
      (isClosed_tsupport _).isOpen_compl.mem_nhds fun hm ↦ hx (hspec.2.2.1 hm)
    refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [hnhds] with y hy
    rw [extBasis_def, image_eq_zero_of_notMem_tsupport hy, zero_mul]

/-- Each extended basis function has compact support in $\mathbb{R}^2$. -/
theorem hasCompactSupport_extBasis {Ω W : Set (EuclideanSpace ℝ (Fin 2))} {N : ℕ}
    {h : Fin N → EuclideanSpace ℝ (Fin 2) → ℝ}
    (hΩ : TauCeti.IsC2BoundedDomain Ω) (hb : IsStreamBasis Ω W h) (k : Fin N) :
    HasCompactSupport (extBasis hΩ hb k) := by
  have heq : extBasis hΩ hb k = fun y ↦ basisCutoff hΩ hb y * h k y := by
    ext y; exact extBasis_def hΩ hb k y
  rw [heq]
  exact (basisCutoff_spec hΩ hb).2.1.mul_right

/-- The extended basis agrees with the original basis $\{h_k\}$ on an open neighborhood of
$\overline{\Omega}$. -/
theorem extBasis_eqOn_nhds_closure {Ω W : Set (EuclideanSpace ℝ (Fin 2))} {N : ℕ}
    {h : Fin N → EuclideanSpace ℝ (Fin 2) → ℝ}
    (hΩ : TauCeti.IsC2BoundedDomain Ω) (hb : IsStreamBasis Ω W h) :
    ∃ U : Set (EuclideanSpace ℝ (Fin 2)),
      IsOpen U ∧ closure Ω ⊆ U ∧ ∀ k : Fin N, EqOn (extBasis hΩ hb k) (h k) U := by
  obtain ⟨U, hU_open, hU_sub, hU_one⟩ := (basisCutoff_spec hΩ hb).2.2.2
  exact ⟨U, hU_open, hU_sub, fun k x hx ↦ by simp [extBasis_def, hU_one x hx]⟩

/-- On $\overline{\Omega}$, the extended stream velocity $J\nabla \tilde h_k$ coincides with
$J\nabla h_k$. -/
theorem streamVelocity_extBasis_eq_on_closure {Ω W : Set (EuclideanSpace ℝ (Fin 2))} {N : ℕ}
    {h : Fin N → EuclideanSpace ℝ (Fin 2) → ℝ}
    (hΩ : TauCeti.IsC2BoundedDomain Ω) (hb : IsStreamBasis Ω W h) (k : Fin N)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ closure Ω) :
    streamVelocity (extBasis hΩ hb k) x = streamVelocity (h k) x := by
  obtain ⟨U, hU_open, hU_sub, hU_eq⟩ := extBasis_eqOn_nhds_closure hΩ hb
  have hev : extBasis hΩ hb k =ᶠ[𝓝 x] h k :=
    Filter.eventuallyEq_of_mem (hU_open.mem_nhds (hU_sub hx)) (hU_eq k)
  simp only [streamVelocity_def, gradient, hev.fderiv_eq]

/-- On $\overline{\Omega}$, the spatial Jacobian $D(J\nabla \tilde h_k)$ coincides with
$D(J\nabla h_k)$. -/
theorem fderiv_streamVelocity_extBasis_eq_on_closure {Ω W : Set (EuclideanSpace ℝ (Fin 2))} {N : ℕ}
    {h : Fin N → EuclideanSpace ℝ (Fin 2) → ℝ}
    (hΩ : TauCeti.IsC2BoundedDomain Ω) (hb : IsStreamBasis Ω W h) (k : Fin N)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ closure Ω) :
    fderiv ℝ (streamVelocity (extBasis hΩ hb k)) x = fderiv ℝ (streamVelocity (h k)) x := by
  obtain ⟨U, hU_open, hU_sub, hU_eq⟩ := extBasis_eqOn_nhds_closure hΩ hb
  have hev : streamVelocity (extBasis hΩ hb k) =ᶠ[𝓝 x] streamVelocity (h k) := by
    filter_upwards [hU_open.mem_nhds (hU_sub hx)] with y hy
    have hev_y : extBasis hΩ hb k =ᶠ[𝓝 y] h k :=
      Filter.eventuallyEq_of_mem (hU_open.mem_nhds hy) (hU_eq k)
    simp only [streamVelocity_def, gradient, hev_y.fderiv_eq]
  exact hev.fderiv_eq

/-- Compactly supported $C^2$ scalar functions induce globally bounded, globally Lipschitz
Hamiltonian velocity fields on $\mathbb{R}^2$. -/
theorem exists_lipschitz_streamVelocity_of_contDiff_compact {g : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hg_smooth : ContDiff ℝ 2 g) (hg_supp : HasCompactSupport g) :
    ∃ (M L : ℝ), 0 ≤ M ∧ 0 ≤ L ∧
      (∀ x, ‖streamVelocity g x‖ ≤ M) ∧
      (∀ x y, ‖streamVelocity g x - streamVelocity g y‖ ≤ L * ‖x - y‖) := by
  have hgrad_smooth : ContDiff ℝ 1 (gradient g) :=
    ((InnerProductSpace.toDual ℝ _).symm.toContinuousLinearMap.contDiff).comp
      (hg_smooth.fderiv_right (m := 1) (by norm_num))
  have hv_eq : streamVelocity g = fun x ↦ symplecticJ (gradient g x) :=
    funext fun x ↦ streamVelocity_def g x
  have hv_smooth : ContDiff ℝ 1 (streamVelocity g) := by
    rw [hv_eq]
    exact symplecticJ.contDiff.comp hgrad_smooth
  have hv_supp : HasCompactSupport (streamVelocity g) := by
    refine hg_supp.of_isClosed_subset isClosed_closure ?_
    refine (isClosed_tsupport g).closure_subset_iff.mpr fun x hx ↦ ?_
    by_contra hx_not
    have hev : g =ᶠ[𝓝 x] 0 :=
      Filter.eventuallyEq_of_mem ((isClosed_tsupport g).isOpen_compl.mem_nhds hx_not)
        fun y hy ↦ image_eq_zero_of_notMem_tsupport hy
    have h0 : streamVelocity g x = 0 := by
      rw [streamVelocity_def]; simp [gradient, hev.fderiv_eq]
    exact hx h0
  have hfd_supp : HasCompactSupport (fderiv ℝ (streamVelocity g)) := hv_supp.fderiv ℝ
  obtain ⟨M₀, hM₀⟩ := hv_smooth.continuous.norm.bddAbove_range_of_hasCompactSupport
    (hv_supp.comp_left norm_zero)
  obtain ⟨L₀, hL₀⟩ :=
    (hv_smooth.continuous_fderiv one_ne_zero).norm.bddAbove_range_of_hasCompactSupport
      (hfd_supp.comp_left norm_zero)
  let M := max M₀ 0
  let L := max L₀ 0
  refine ⟨M, L, le_max_right _ _, le_max_right _ _,
    fun x ↦ (hM₀ (mem_range_self x)).trans (le_max_left _ _), fun x y ↦ ?_⟩
  have hlip := lipschitzWith_of_nnNorm_fderiv_le (hv_smooth.differentiable one_ne_zero)
    (C := Real.toNNReal L) fun z ↦ by
      rw [← NNReal.coe_le_coe, coe_nnNorm, Real.coe_toNNReal L (le_max_right _ _)]
      exact (hL₀ (mem_range_self z)).trans (le_max_left _ _)
  simpa only [dist_eq_norm, Real.coe_toNNReal L (le_max_right _ _)] using hlip.dist_le_mul x y

end CutoffExtension

/-! ### Global Carathéodory Hamiltonian flow and inverse flow -/

section HamiltonianFlow

/-- Globally defined extended velocity field
$\tilde{\mathbf{v}}(t, x) = \sum_{k=1}^N u_k(t)\,J\nabla \tilde h_k(x)$ on $\mathbb{R}^2$. -/
@[nolint defsWithUnderscore]
noncomputable def extVelocityField {Ω W : Set (EuclideanSpace ℝ (Fin 2))} {N : ℕ} {T : ℝ}
    {h : Fin N → EuclideanSpace ℝ (Fin 2) → ℝ}
    (hΩ : TauCeti.IsC2BoundedDomain Ω) (hb : IsStreamBasis Ω W h)
    (u : ControlSpace N T) (t : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  ∑ k : Fin N, u t k • streamVelocity (extBasis hΩ hb k) x

/-- Definitional unfolding of `extVelocityField`. -/
lemma extVelocityField_def {Ω W : Set (EuclideanSpace ℝ (Fin 2))} {N : ℕ} {T : ℝ}
    {h : Fin N → EuclideanSpace ℝ (Fin 2) → ℝ}
    (hΩ : TauCeti.IsC2BoundedDomain Ω) (hb : IsStreamBasis Ω W h)
    (u : ControlSpace N T) (t : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    extVelocityField hΩ hb u t x =
      ∑ k : Fin N, u t k • streamVelocity (extBasis hΩ hb k) x := by
  rw [extVelocityField]

/-- On $\overline{\Omega}$, `extVelocityField` equals the exact velocity field
$\sum_k u_k(t)\,J\nabla h_k(x)$. -/
theorem extVelocityField_eq_on_closure {Ω W : Set (EuclideanSpace ℝ (Fin 2))} {N : ℕ} {T : ℝ}
    {h : Fin N → EuclideanSpace ℝ (Fin 2) → ℝ}
    (hΩ : TauCeti.IsC2BoundedDomain Ω) (hb : IsStreamBasis Ω W h)
    (u : ControlSpace N T) (t : ℝ) {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ closure Ω) :
    extVelocityField hΩ hb u t x = ∑ k : Fin N, u t k • streamVelocity (h k) x := by
  rw [extVelocityField_def]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [streamVelocity_extBasis_eq_on_closure hΩ hb k hx]

/-- The extended velocity field is globally $L^1$-Carathéodory-Lipschitz on $[0, T]$ with weight
proportional to $|u(t)|$. -/
theorem isCaratheodoryLipschitzOn_extVelocityField {Ω W : Set (EuclideanSpace ℝ (Fin 2))}
    {N : ℕ} {T : ℝ} {h : Fin N → EuclideanSpace ℝ (Fin 2) → ℝ}
    (hΩ : TauCeti.IsC2BoundedDomain Ω) (hb : IsStreamBasis Ω W h) (hT : 0 ≤ T)
    (u : ControlSpace N T) :
    ∃ C : ℝ, 0 ≤ C ∧
      ODE.IsCaratheodoryLipschitzOn (extVelocityField hΩ hb u) 0 T (fun t ↦ C * ‖u t‖) := by
  have hbound : ∀ k : Fin N, ∃ (M L : ℝ), 0 ≤ M ∧ 0 ≤ L ∧
      (∀ x, ‖streamVelocity (extBasis hΩ hb k) x‖ ≤ M) ∧
      (∀ x y, ‖streamVelocity (extBasis hΩ hb k) x - streamVelocity (extBasis hΩ hb k) y‖ ≤
        L * ‖x - y‖) := fun k ↦
    exists_lipschitz_streamVelocity_of_contDiff_compact
      ((contDiff_extBasis hΩ hb k).of_le (by simp)) (hasCompactSupport_extBasis hΩ hb k)
  choose M L hM_nn hL_nn hM_le hL_le using hbound
  let C : ℝ := ∑ k : Fin N, L k
  have hC_nn : 0 ≤ C := Finset.sum_nonneg fun k _ ↦ hL_nn k
  refine ⟨C, hC_nn, hT, (integrableOn_norm_control u).const_mul C,
    Eventually.of_forall fun t ↦ mul_nonneg hC_nn (norm_nonneg _), ?_, ?_, ?_⟩
  · intro x
    have hfun : (fun t ↦ extVelocityField hΩ hb u t x) =
        fun t ↦ ∑ k : Fin N, u t k • streamVelocity (extBasis hΩ hb k) x :=
      funext fun t ↦ extVelocityField_def hΩ hb u t x
    rw [hfun]
    refine Finset.aestronglyMeasurable_fun_sum Finset.univ fun k _ ↦ ?_
    exact ((EuclideanSpace.proj k).continuous.comp_aestronglyMeasurable
      (Lp.aestronglyMeasurable u)).smul aestronglyMeasurable_const
  · refine Integrable.mono' ((integrableOn_norm_control u).const_mul (∑ k : Fin N, M k)) ?_ ?_
    · have hfun : (fun t ↦ extVelocityField hΩ hb u t 0) =
          fun t ↦ ∑ k : Fin N, u t k • streamVelocity (extBasis hΩ hb k) 0 :=
        funext fun t ↦ extVelocityField_def hΩ hb u t 0
      rw [hfun]
      refine Finset.aestronglyMeasurable_fun_sum Finset.univ fun k _ ↦ ?_
      exact ((EuclideanSpace.proj k).continuous.comp_aestronglyMeasurable
        (Lp.aestronglyMeasurable u)).smul aestronglyMeasurable_const
    · refine Eventually.of_forall fun t ↦ ?_
      rw [extVelocityField_def]
      calc ‖∑ k : Fin N, u t k • streamVelocity (extBasis hΩ hb k) 0‖
        _ ≤ ∑ k : Fin N, ‖u t k • streamVelocity (extBasis hΩ hb k) 0‖ := norm_sum_le _ _
        _ ≤ ∑ k : Fin N, ‖u t‖ * M k := by
            refine Finset.sum_le_sum fun k _ ↦ ?_
            rw [norm_smul, Real.norm_eq_abs]
            exact mul_le_mul (PiLp.norm_apply_le (u t) k) (hM_le k 0) (norm_nonneg _)
              (norm_nonneg _)
        _ = (∑ k : Fin N, M k) * ‖u t‖ := by rw [← Finset.mul_sum, mul_comm]
  · refine Eventually.of_forall fun t x y ↦ ?_
    rw [extVelocityField_def, extVelocityField_def, ← Finset.sum_sub_distrib]
    calc ‖∑ k : Fin N, (u t k • streamVelocity (extBasis hΩ hb k) x -
            u t k • streamVelocity (extBasis hΩ hb k) y)‖
      _ ≤ ∑ k : Fin N, ‖u t k • (streamVelocity (extBasis hΩ hb k) x -
            streamVelocity (extBasis hΩ hb k) y)‖ := by
          simpa only [smul_sub] using norm_sum_le _ _
      _ ≤ ∑ k : Fin N, ‖u t‖ * (L k * ‖x - y‖) := by
          refine Finset.sum_le_sum fun k _ ↦ ?_
          rw [norm_smul, Real.norm_eq_abs]
          exact mul_le_mul (PiLp.norm_apply_le (u t) k) (hL_le k x y) (norm_nonneg _)
            (norm_nonneg _)
      _ = C * ‖u t‖ * ‖x - y‖ := by
          simp only [C, Finset.sum_mul]
          refine Finset.sum_congr rfl fun k _ ↦ by ring

/-- The Carathéodory Hamiltonian flow map $\Phi_\psi(t; x_0)$ solving
$\partial_t \Phi_\psi(t; x_0) = J\nabla_x \psi(t, \Phi_\psi(t; x_0))$ with
$\Phi_\psi(0; x_0) = x_0$. -/
@[nolint defsWithUnderscore]
noncomputable def hamiltonianFlow {Ω W : Set (EuclideanSpace ℝ (Fin 2))} {N : ℕ} {T : ℝ}
    {h : Fin N → EuclideanSpace ℝ (Fin 2) → ℝ}
    (hΩ : TauCeti.IsC2BoundedDomain Ω) (hb : IsStreamBasis Ω W h) (hT : 0 ≤ T)
    (u : ControlSpace N T) (t : ℝ) (x₀ : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  (isCaratheodoryLipschitzOn_extVelocityField hΩ hb hT u).choose_spec.2.forwardSol x₀ t

/-- The inverse Hamiltonian flow map $\Phi_\psi(t; \cdot)^{-1}(x)$ obtained by solving the
Hamiltonian ODE backward from time $t$ to time $0$. -/
@[nolint defsWithUnderscore]
noncomputable def hamiltonianFlowInv {Ω W : Set (EuclideanSpace ℝ (Fin 2))} {N : ℕ} {T : ℝ}
    {h : Fin N → EuclideanSpace ℝ (Fin 2) → ℝ}
    (hΩ : TauCeti.IsC2BoundedDomain Ω) (hb : IsStreamBasis Ω W h) (hT : 0 ≤ T)
    (u : ControlSpace N T) {t : ℝ} (ht : t ∈ Icc 0 T) (x : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  (isCaratheodoryLipschitzOn_mono_Icc
    (isCaratheodoryLipschitzOn_extVelocityField hΩ hb hT u).choose_spec.2
    le_rfl ht.1 ht.2).backwardSol x 0

/-- Initial condition $\Phi_\psi(0; x_0) = x_0$. -/
@[simp]
theorem hamiltonianFlow_zero {Ω W : Set (EuclideanSpace ℝ (Fin 2))} {N : ℕ} {T : ℝ}
    {h : Fin N → EuclideanSpace ℝ (Fin 2) → ℝ}
    (hΩ : TauCeti.IsC2BoundedDomain Ω) (hb : IsStreamBasis Ω W h) (hT : 0 ≤ T)
    (u : ControlSpace N T) (x₀ : EuclideanSpace ℝ (Fin 2)) :
    hamiltonianFlow hΩ hb hT u 0 x₀ = x₀ :=
  (isCaratheodoryLipschitzOn_extVelocityField hΩ hb hT u).choose_spec.2.forwardSol_initial x₀

/-- Time continuity of $t \mapsto \Phi_\psi(t; x_0)$ on $[0, T]$. -/
theorem continuousOn_hamiltonianFlow {Ω W : Set (EuclideanSpace ℝ (Fin 2))} {N : ℕ} {T : ℝ}
    {h : Fin N → EuclideanSpace ℝ (Fin 2) → ℝ}
    (hΩ : TauCeti.IsC2BoundedDomain Ω) (hb : IsStreamBasis Ω W h) (hT : 0 ≤ T)
    (u : ControlSpace N T) (x₀ : EuclideanSpace ℝ (Fin 2)) :
    ContinuousOn (fun t ↦ hamiltonianFlow hΩ hb hT u t x₀) (Icc 0 T) :=
  (isCaratheodoryLipschitzOn_extVelocityField hΩ hb hT u).choose_spec.2.continuousOn_forwardSol x₀

/-- Absolute continuity of $t \mapsto \Phi_\psi(t; x_0)$ on $[0, T]$. -/
theorem absolutelyContinuousOnInterval_hamiltonianFlow {Ω W : Set (EuclideanSpace ℝ (Fin 2))}
    {N : ℕ} {T : ℝ} {h : Fin N → EuclideanSpace ℝ (Fin 2) → ℝ}
    (hΩ : TauCeti.IsC2BoundedDomain Ω) (hb : IsStreamBasis Ω W h) (hT : 0 ≤ T)
    (u : ControlSpace N T) (x₀ : EuclideanSpace ℝ (Fin 2)) :
    AbsolutelyContinuousOnInterval (fun t ↦ hamiltonianFlow hΩ hb hT u t x₀) 0 T :=
  (isCaratheodoryLipschitzOn_extVelocityField hΩ hb hT
    u).choose_spec.2.absolutelyContinuousOnInterval_forwardSol x₀

/-- Extended integral equation satisfied by `hamiltonianFlow` on $[0, T]$. -/
theorem hamiltonianFlow_eq_add_intervalIntegral_ext {Ω W : Set (EuclideanSpace ℝ (Fin 2))} {N : ℕ}
    {T : ℝ} {h : Fin N → EuclideanSpace ℝ (Fin 2) → ℝ}
    (hΩ : TauCeti.IsC2BoundedDomain Ω) (hb : IsStreamBasis Ω W h) (hT : 0 ≤ T)
    (u : ControlSpace N T) (x₀ : EuclideanSpace ℝ (Fin 2)) {t : ℝ} (ht : t ∈ Icc 0 T) :
    hamiltonianFlow hΩ hb hT u t x₀ =
      x₀ + ∫ τ in (0 : ℝ)..t, extVelocityField hΩ hb u τ (hamiltonianFlow hΩ hb hT u τ x₀) :=
  (isCaratheodoryLipschitzOn_extVelocityField hΩ hb hT
    u).choose_spec.2.forwardSol_eq_add_intervalIntegral x₀ t ht

/-- Extended almost-everywhere derivative of `hamiltonianFlow` on $[0, T]$. -/
theorem ae_hasDerivAt_hamiltonianFlow_ext {Ω W : Set (EuclideanSpace ℝ (Fin 2))} {N : ℕ}
    {T : ℝ} {h : Fin N → EuclideanSpace ℝ (Fin 2) → ℝ}
    (hΩ : TauCeti.IsC2BoundedDomain Ω) (hb : IsStreamBasis Ω W h) (hT : 0 ≤ T)
    (u : ControlSpace N T) (x₀ : EuclideanSpace ℝ (Fin 2)) :
    ∀ᵐ t ∂volume.restrict (Icc 0 T),
      HasDerivAt (fun τ ↦ hamiltonianFlow hΩ hb hT u τ x₀)
        (extVelocityField hΩ hb u t (hamiltonianFlow hΩ hb hT u t x₀)) t :=
  (isCaratheodoryLipschitzOn_extVelocityField hΩ hb hT u).choose_spec.2.ae_hasDerivAt_forwardSol x₀

/-- Left-inverse property $\Phi_\psi(t; \cdot)^{-1}(\Phi_\psi(t; x_0)) = x_0$ on $\mathbb{R}^2$. -/
theorem hamiltonianFlowInv_hamiltonianFlow {Ω W : Set (EuclideanSpace ℝ (Fin 2))} {N : ℕ} {T : ℝ}
    {h : Fin N → EuclideanSpace ℝ (Fin 2) → ℝ}
    (hΩ : TauCeti.IsC2BoundedDomain Ω) (hb : IsStreamBasis Ω W h) (hT : 0 ≤ T)
    (u : ControlSpace N T) {t : ℝ} (ht : t ∈ Icc 0 T) (x₀ : EuclideanSpace ℝ (Fin 2)) :
    hamiltonianFlowInv hΩ hb hT u ht (hamiltonianFlow hΩ hb hT u t x₀) = x₀ := by
  have hf := (isCaratheodoryLipschitzOn_extVelocityField hΩ hb hT u).choose_spec.2
  have hf_sub := isCaratheodoryLipschitzOn_mono_Icc hf le_rfl ht.1 ht.2
  have hsub : Icc 0 t ⊆ Icc 0 T := Icc_subset_Icc_right ht.2
  have hint_all := hf.integrableOn_comp (hf.continuousOn_forwardSol x₀)
  have hback : ∀ r ∈ Icc 0 t,
      hf.forwardSol x₀ r = hf.forwardSol x₀ t -
        ∫ s in r..t, extVelocityField hΩ hb u s (hf.forwardSol x₀ s) := by
    intro r hr
    have hsplit : (∫ s in (0 : ℝ)..r, extVelocityField hΩ hb u s (hf.forwardSol x₀ s)) +
        (∫ s in r..t, extVelocityField hΩ hb u s (hf.forwardSol x₀ s)) =
        ∫ s in (0 : ℝ)..t, extVelocityField hΩ hb u s (hf.forwardSol x₀ s) :=
      intervalIntegral.integral_add_adjacent_intervals
        ((intervalIntegrable_iff_integrableOn_Icc_of_le hr.1).mpr
          (hint_all.mono_set (Icc_subset_Icc_right (hr.2.trans ht.2))))
        ((intervalIntegrable_iff_integrableOn_Icc_of_le hr.2).mpr
          (hint_all.mono_set (Icc_subset_Icc hr.1 ht.2)))
    rw [hf.forwardSol_eq_add_intervalIntegral x₀ t ht,
      hf.forwardSol_eq_add_intervalIntegral x₀ r (hsub hr), ← hsplit]
    abel
  have heq := hf_sub.eqOn_backwardSol_of_eq_sub_intervalIntegral
    ((hf.continuousOn_forwardSol x₀).mono hsub) hback (left_mem_Icc.mpr ht.1)
  simpa only [hamiltonianFlow, hamiltonianFlowInv, hf.forwardSol_initial] using heq.symm

/-- Right-inverse property $\Phi_\psi(t; \Phi_\psi(t; \cdot)^{-1}(x)) = x$ on $\mathbb{R}^2$. -/
theorem hamiltonianFlow_hamiltonianFlowInv {Ω W : Set (EuclideanSpace ℝ (Fin 2))} {N : ℕ} {T : ℝ}
    {h : Fin N → EuclideanSpace ℝ (Fin 2) → ℝ}
    (hΩ : TauCeti.IsC2BoundedDomain Ω) (hb : IsStreamBasis Ω W h) (hT : 0 ≤ T)
    (u : ControlSpace N T) {t : ℝ} (ht : t ∈ Icc 0 T) (x : EuclideanSpace ℝ (Fin 2)) :
    hamiltonianFlow hΩ hb hT u t (hamiltonianFlowInv hΩ hb hT u ht x) = x := by
  have hf := (isCaratheodoryLipschitzOn_extVelocityField hΩ hb hT u).choose_spec.2
  have hf_sub := isCaratheodoryLipschitzOn_mono_Icc hf le_rfl ht.1 ht.2
  let y := hf_sub.backwardSol x
  have hint_y := hf_sub.integrableOn_comp (hf_sub.continuousOn_backwardSol x)
  have hfwd_y : ∀ r ∈ Icc 0 t,
      y r = y 0 + ∫ s in (0 : ℝ)..r, extVelocityField hΩ hb u s (y s) := by
    intro r hr
    have hsplit : (∫ s in (0 : ℝ)..r, extVelocityField hΩ hb u s (y s)) +
        (∫ s in r..t, extVelocityField hΩ hb u s (y s)) =
        ∫ s in (0 : ℝ)..t, extVelocityField hΩ hb u s (y s) :=
      intervalIntegral.integral_add_adjacent_intervals
        ((intervalIntegrable_iff_integrableOn_Icc_of_le hr.1).mpr
          (hint_y.mono_set (Icc_subset_Icc_right hr.2)))
        ((intervalIntegrable_iff_integrableOn_Icc_of_le hr.2).mpr
          (hint_y.mono_set (Icc_subset_Icc_left hr.1)))
    dsimp only [y]
    rw [hf_sub.backwardSol_eq_sub_intervalIntegral x 0 (left_mem_Icc.mpr ht.1),
      hf_sub.backwardSol_eq_sub_intervalIntegral x r hr, ← hsplit]
    abel
  have hsub : Icc 0 t ⊆ Icc 0 T := Icc_subset_Icc_right ht.2
  have heq_y := hf_sub.eqOn_forwardSol_of_eq_add_intervalIntegral
    (hf_sub.continuousOn_backwardSol x) hfwd_y
  have heq_f := hf_sub.eqOn_forwardSol_of_eq_add_intervalIntegral
    ((hf.continuousOn_forwardSol (y 0)).mono hsub)
    (fun r hr ↦ hf.forwardSol_eq_add_intervalIntegral (y 0) r (hsub hr))
  have ht_mem : t ∈ Icc 0 t := right_mem_Icc.mpr ht.1
  have h_eq : hf.forwardSol (y 0) t = y t := (heq_f ht_mem).trans (heq_y ht_mem).symm
  simpa only [hamiltonianFlow, hamiltonianFlowInv, y, hf_sub.backwardSol_terminal] using h_eq

end HamiltonianFlow

end Papers.arxiv_2605_04688
