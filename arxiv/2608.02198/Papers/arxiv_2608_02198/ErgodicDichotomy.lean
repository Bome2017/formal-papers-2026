/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Isabeau Birindelli, Giulio Galise, Hitoshi
   Ishii, "Balance between degenerate elliptic operators and coercive Hamiltonians",
   arXiv:2608.02198, https://arxiv.org/abs/2608.02198. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2608_02198.BlowUpBehavior
public import Papers.arxiv_2608_02198.BlowUpRate
public import Papers.arxiv_2608_02198.Defs
public import Papers.arxiv_2608_02198.LipschitzSolutions
public import Papers.arxiv_2608_02198.Regularity
public import Papers.arxiv_2608_02198.TopEigenvalueDirichlet
public import Papers.arxiv_2608_02198.TopEigenvalueRadial

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli

/-!
# Ergodic Dichotomy and the Ergodic Constant (`arXiv:2608.02198`)

Formalization of the ergodic dichotomy, existence and uniqueness of the ergodic constant, its
variational characterization $\mu_N^*(\Omega, f)$, and explicit ball bounds from Section 5.2 of
Isabeau Birindelli, Giulio Galise, and Hitoshi Ishii, *Balance between degenerate elliptic
operators and coercive Hamiltonians* (`arXiv:2608.02198`), under standard Lean axioms.

## Main declarations

* `ergodic_dichotomy_of_bounded_subseq`, `ergodic_dichotomy_bounded`: bounded-regime dichotomy
  giving uniform $L^\infty$ bounds and uniform subsequential convergence of damped Dirichlet
  solutions $u_\gamma$ to a $\gamma = 0$ Dirichlet solution.
* `ergodic_dichotomy_unbounded`: unbounded-regime dichotomy showing $\|u_\gamma^-\|_\infty \to
  +\infty$, $\gamma_n u_{\gamma_n} \to -C$ locally uniformly, and $u_{\gamma_n} +
  \|u_{\gamma_n}^-\|_\infty \to v$ locally uniformly to a boundary blow-up solution with
  $\min_\Omega v = 0$.
* `ergodicThreshold_bddBelow_and_nonempty`, `ergodicThreshold_le_of_contDiffOn`,
  `ergodicThreshold_ge_of_ball_subset`: finiteness and explicit upper and lower bounds for the
  ergodic threshold $\mu_N^*(\Omega, f)$.
* `exists_ergodic_pair`, `unique_ergodic_const`, `ergodic_const_eq_ergodicThreshold`,
  `ergodicThreshold_bounds_of_balls`: existence of an ergodic blow-up pair $(v, C)$, uniqueness of
  the ergodic constant, equality $C = \mu_N^*(\Omega, f)$, and inner/outer ball bounds.

## Source correspondence

Corresponds to `BirGalIsh2026v14.tex` (`arXiv:2608.02198`),
Section 5.2 (*Ergodic pairs*):
* Theorem 5.2: `ergodic_dichotomy_bounded`,
  `ergodic_dichotomy_of_bounded_subseq`.
* Theorem 5.4: `ergodic_dichotomy_unbounded`.
* Remark 5.6: `ergodicThreshold_bddBelow_and_nonempty`,
  `ergodicThreshold_le_of_contDiffOn`, `ergodicThreshold_ge_of_ball_subset`.
* Theorem 5.7: `exists_ergodic_pair`, `unique_ergodic_const`,
  `ergodic_const_eq_ergodicThreshold`, `ergodicThreshold_bounds_of_balls`.

## Formalization Notes

In the proof of Theorem 5.2, the quadratic barrier
$v(x) = \frac{\|f^+\|_\infty}{2}(R^2 - |x|^2)$ has Hessian $D^2 v = -\|f^+\|_\infty I_N$ (the
minus sign is omitted in the text); the formalization uses the exact identity
$-\lambda_N(D^2 v) = \|f^+\|_\infty$. In Theorems 5.4 and 5.7, the standing PDE assumption that
$\Omega$ is a domain is recorded explicitly as `IsConnected Ω`.
-/

public section

noncomputable section

namespace Papers.arxiv_2608_02198

open Filter InnerProductSpace MeasureTheory Metric Set Topology
open scoped BoundedContinuousFunction Gradient InnerProductSpace NNReal

private abbrev Euc (N : ℕ) := EuclideanSpace ℝ (Fin N)

/-! ### Private Structural, Barrier, and Compactness Helpers -/

section Helpers

private lemma nontrivial_euc {N : ℕ} (hN : 0 < N) : Nontrivial (Euc N) :=
  ⟨⟨EuclideanSpace.single ⟨0, hN⟩ (1 : ℝ), 0, fun h ↦ by
    have := congrArg (fun z : Euc N ↦ z ⟨0, hN⟩) h; simp at this⟩⟩

private lemma continuousOn_of_locallyLipschitz {N : ℕ} {Ω : Set (Euc N)} (hΩ : IsOpen Ω)
    {f : Euc N → ℝ} (hf : ∀ K ⊆ Ω, IsCompact K → ∃ L : ℝ≥0, LipschitzOnWith L f K) :
    ContinuousOn f Ω := fun x hx ↦ by
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hΩ x hx
  have hcb : closedBall x (r / 2) ⊆ Ω := (closedBall_subset_ball (half_lt_self hr)).trans hball
  obtain ⟨L, hL⟩ := hf (closedBall x (r / 2)) hcb (isCompact_closedBall x (r / 2))
  exact ((hL.continuousOn.continuousWithinAt (mem_closedBall_self (half_pos hr).le)).continuousAt
    (closedBall_mem_nhds x (half_pos hr))).continuousWithinAt

private lemma frontier_boundaryCollar_subset {N : ℕ} {Ω : Set (Euc N)} (hΩ : IsOpen Ω) (ε : ℝ) :
    frontier (EllipticPDE.boundaryCollar Ω ε) ⊆
      frontier Ω ∪ (frontier (EllipticPDE.boundaryCollar Ω ε) ∩ Ω) := fun x hx ↦ by
  by_cases hxΩ : x ∈ Ω
  · exact Or.inr ⟨hx, hxΩ⟩
  · exact Or.inl ⟨closure_mono (EllipticPDE.boundaryCollar_subset Ω ε) hx.1,
      by rwa [hΩ.interior_eq]⟩

private lemma mem_closure_collar_of_infDist_lt {N : ℕ} {Ω : Set (Euc N)} (hΩ : IsOpen Ω)
    {ε : ℝ} (hε : 0 < ε) {x : Euc N} (hx : x ∈ closure Ω)
    (hd : Metric.infDist x (frontier Ω) < ε) :
    x ∈ closure (EllipticPDE.boundaryCollar Ω ε) := by
  by_cases hxΩ : x ∈ Ω
  · exact subset_closure (EllipticPDE.mem_boundaryCollar_iff.mpr ⟨hxΩ, hd⟩)
  · have hxfr : x ∈ frontier Ω := ⟨hx, by rwa [hΩ.interior_eq]⟩
    rw [Metric.mem_closure_iff]
    intro r hr
    obtain ⟨y, hyΩ, hyr⟩ := Metric.mem_closure_iff.mp hx (min r ε) (lt_min hr hε)
    refine ⟨y, EllipticPDE.mem_boundaryCollar_iff.mpr ⟨hyΩ, ?_⟩, hyr.trans_le (min_le_left r ε)⟩
    calc Metric.infDist y (frontier Ω) ≤ dist y x := Metric.infDist_le_dist_of_mem hxfr
      _ = dist x y := dist_comm y x
      _ < ε := hyr.trans_le (min_le_right r ε)

private lemma continuousOn_paste_collar_max {N : ℕ} {Ω : Set (Euc N)} (hΩ : IsOpen Ω) {ε₀ M : ℝ}
    (hε₀ : 0 < ε₀) {u_lo : Euc N → ℝ}
    (hu_cont : ContinuousOn u_lo (closure (EllipticPDE.boundaryCollar Ω ε₀)))
    (hu_inner : ∀ x ∈ frontier (EllipticPDE.boundaryCollar Ω ε₀) ∩ Ω, u_lo x ≤ -M) :
    ContinuousOn
      (fun x : Euc N ↦ if Metric.infDist x (frontier Ω) < ε₀ then max (u_lo x) (-M) else -M)
      (closure Ω) := by
  let d : Euc N → ℝ := fun x ↦ Metric.infDist x (frontier Ω)
  let U : Euc N → ℝ := fun x ↦ if d x < ε₀ then max (u_lo x) (-M) else -M
  intro x hx; change ContinuousWithinAt U (closure Ω) x
  rcases lt_trichotomy (d x) ε₀ with hlt | heq | hgt
  · rw [Metric.continuousWithinAt_iff]; intro ε hε
    obtain ⟨δ₁, hδ₁, hdu⟩ := Metric.continuousWithinAt_iff.mp
      ((hu_cont x (mem_closure_collar_of_infDist_lt hΩ hε₀ hx hlt)).max
        continuousWithinAt_const) ε hε
    obtain ⟨δ₂, hδ₂, hdd⟩ := Metric.continuousAt_iff.mp
      (EllipticPDE.continuous_infDist_frontier Ω).continuousAt (ε₀ - d x) (sub_pos.mpr hlt)
    refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun y hy hdist ↦ ?_⟩
    have hdy : d y < ε₀ := by
      have h1 := hdd (hdist.trans_le (min_le_right δ₁ δ₂))
      rw [Real.dist_eq, abs_lt] at h1; dsimp [d] at *; linarith
    simp only [U, hlt, hdy, ↓reduceIte]
    exact hdu (mem_closure_collar_of_infDist_lt hΩ hε₀ hy hdy) (hdist.trans_le (min_le_left δ₁ δ₂))
  · by_cases hxcl : x ∈ closure (EllipticPDE.boundaryCollar Ω ε₀)
    · have hxΩ : x ∈ Ω := by
        by_contra hnot
        linarith [EllipticPDE.infDist_frontier_eq_zero_of_mem_frontier
          (⟨hx, by rwa [hΩ.interior_eq]⟩ : x ∈ frontier Ω)]
      have hux_le : u_lo x ≤ -M := hu_inner x ⟨⟨hxcl, by
        rw [(EllipticPDE.isOpen_boundaryCollar hΩ ε₀).interior_eq,
          EllipticPDE.mem_boundaryCollar_iff]
        intro h; linarith [h.2]⟩, hxΩ⟩
      rw [Metric.continuousWithinAt_iff]; intro ε hε
      obtain ⟨δ, hδ, hδ_u⟩ := Metric.continuousWithinAt_iff.mp (hu_cont x hxcl) ε hε
      refine ⟨δ, hδ, fun y hy hdist ↦ ?_⟩
      rw [show U x = -M by simp [U, heq], Real.dist_eq]
      by_cases hdy : d y < ε₀
      · have hdu := hδ_u (mem_closure_collar_of_infDist_lt hΩ hε₀ hy hdy) hdist
        rw [Real.dist_eq, abs_lt] at hdu; simp only [U, hdy, ↓reduceIte, abs_lt]
        exact ⟨by linarith [le_max_right (u_lo y) (-M)],
          by linarith [max_lt (by linarith : u_lo y < -M + ε) (by linarith : -M < -M + ε)]⟩
      · simp [U, hdy, hε]
    · refine (continuousWithinAt_const (b := -M)).congr_of_eventuallyEq ?_ (by simp [U, heq])
      filter_upwards [nhdsWithin_le_nhds (isClosed_closure.isOpen_compl.mem_nhds hxcl),
        self_mem_nhdsWithin] with y hyc hy
      simp [U, show ¬ d y < ε₀ from fun hlt ↦ hyc (mem_closure_collar_of_infDist_lt hΩ hε₀ hy hlt)]
  · refine (continuousWithinAt_const (b := -M)).congr_of_eventuallyEq ?_
      (by simp [U, not_lt.mpr hgt.le])
    filter_upwards [nhdsWithin_le_nhds
      ((isOpen_lt continuous_const (EllipticPDE.continuous_infDist_frontier Ω)).mem_nhds hgt)]
      with y hy
    simp [U, d, not_lt.mpr hy.le]

private lemma continuousOn_paste_collar_min {N : ℕ} {Ω : Set (Euc N)} (hΩ : IsOpen Ω) {ε₀ M : ℝ}
    (hε₀ : 0 < ε₀) {u_hi : Euc N → ℝ}
    (hu_cont : ContinuousOn u_hi (closure (EllipticPDE.boundaryCollar Ω ε₀)))
    (hu_inner : ∀ x ∈ frontier (EllipticPDE.boundaryCollar Ω ε₀) ∩ Ω, M ≤ u_hi x) :
    ContinuousOn
      (fun x : Euc N ↦ if Metric.infDist x (frontier Ω) < ε₀ then min (u_hi x) M else M)
      (closure Ω) := by
  refine ((continuousOn_paste_collar_max hΩ hε₀ hu_cont.neg
    (fun x hx ↦ neg_le_neg (hu_inner x hx))).neg).congr fun x _ ↦ ?_
  simp only [Pi.neg_apply]; split_ifs <;> simp [max_neg_neg]

private lemma isSubsolutionOn_const_eigOp {N : ℕ} {Ω : Set (Euc N)} (hΩ : IsOpen Ω) (i : Fin N)
    {p γ c : ℝ} (hp : 0 < p) {f : Euc N → ℝ} (hfc : ∀ x ∈ Ω, γ * c ≤ f x) :
    Viscosity.IsSubsolutionOn Ω (eigOp i p γ f) (fun _ ↦ c) := by
  rw [Viscosity.isSubsolutionOn_iff_classical hΩ contDiffOn_const
    (isDegenerateElliptic_eigOp i p γ f)]
  intro x hx
  have hg : ∇ (fun _ : Euc N ↦ c) = fun _ ↦ (0 : Euc N) := funext fun _ ↦ by simp [gradient]
  have hh : TauCeti.hessianOperator (fun _ : Euc N ↦ c) x = 0 := by
    rw [← TauCeti.fderiv_gradient, hg]; simp
  rw [eigOp_apply, congrFun hg x, hh, eigVal_def, Viscosity.orderedEig_zero, norm_zero,
    Real.zero_rpow hp.ne']
  linarith [hfc x hx]

private lemma isSubsolutionOn_add_const_damped {N : ℕ} {Ω : Set (Euc N)} (i : Fin N)
    {p γ : ℝ} {f u : Euc N → ℝ} (c : ℝ)
    (hsub : Viscosity.IsSubsolutionOn Ω (eigOp i p γ f) u) :
    Viscosity.IsSubsolutionOn Ω (eigOp i p γ (fun x ↦ f x + γ * c)) (fun x ↦ u x + c) :=
  fun x hx φ hφ ht ↦ by
    obtain ⟨ht1, ht2, ht3⟩ := TauCeti.PDE.touchesFromAboveOn_iff.mp ht
    have hgrad : ∇ (fun y ↦ φ y - c) = ∇ φ := funext fun _ ↦ by
      simp only [gradient, fderiv_sub_const]
    have hres := hsub x hx (fun y ↦ φ y - c) (hφ.sub contDiffAt_const)
      (TauCeti.PDE.touchesFromAboveOn_iff.mpr ⟨ht1, by linarith, by
        filter_upwards [ht3] with y hy; linarith⟩)
    have hh : TauCeti.hessianOperator (fun y ↦ φ y - c) x = TauCeti.hessianOperator φ x := by
      rw [← TauCeti.fderiv_gradient, ← TauCeti.fderiv_gradient, hgrad]
    simp only [eigOp_apply] at hres ⊢
    rw [congrFun hgrad x, hh] at hres; linarith

private lemma isSubsolutionOn_add_const_zero {N : ℕ} {Ω : Set (Euc N)} (i : Fin N)
    {p : ℝ} {f u : Euc N → ℝ} (c : ℝ)
    (hsub : Viscosity.IsSubsolutionOn Ω (eigOp i p 0 f) u) :
    Viscosity.IsSubsolutionOn Ω (eigOp i p 0 f) (fun x ↦ u x + c) :=
  (isSubsolutionOn_add_const_damped i c hsub).congr (fun _ _ _ _ _ ↦ by simp [eigOp_apply])
    fun _ _ ↦ rfl

private lemma isSolutionOn_add_const_damped {N : ℕ} {Ω : Set (Euc N)} (i : Fin N)
    {p γ : ℝ} {f u : Euc N → ℝ} (c : ℝ)
    (hsol : Viscosity.IsSolutionOn Ω (eigOp i p γ f) u) :
    Viscosity.IsSolutionOn Ω (eigOp i p γ (fun x ↦ f x + γ * c)) (fun x ↦ u x + c) :=
  ⟨isSubsolutionOn_add_const_damped i c hsol.1, fun x hx φ hφ ht ↦ by
    obtain ⟨ht1, ht2, ht3⟩ := TauCeti.PDE.touchesFromBelowOn_iff.mp ht
    have hgrad : ∇ (fun y ↦ φ y - c) = ∇ φ := funext fun _ ↦ by
      simp only [gradient, fderiv_sub_const]
    have hres := hsol.2 x hx (fun y ↦ φ y - c) (hφ.sub contDiffAt_const)
      (TauCeti.PDE.touchesFromBelowOn_iff.mpr ⟨ht1, by linarith, by
        filter_upwards [ht3] with y hy; linarith⟩)
    have hh : TauCeti.hessianOperator (fun y ↦ φ y - c) x = TauCeti.hessianOperator φ x := by
      rw [← TauCeti.fderiv_gradient, ← TauCeti.fderiv_gradient, hgrad]
    simp only [eigOp_apply] at hres ⊢
    rw [congrFun hgrad x, hh] at hres; linarith⟩

/-- Uniform upper bound on damped Dirichlet solutions via the quadratic barrier
$v(x) = \frac{\max(B_f, 0)}{2}(R^2 - \|x\|^2)$. -/
private lemma dirichlet_uniform_upper_bound {N : ℕ} {Ω : Set (Euc N)}
    (hΩ_open : IsOpen Ω) (hΩ_bdd : Bornology.IsBounded Ω) (i : Fin N)
    {p : ℝ} (hp : 0 < p) {f : Euc N → ℝ} (hf_cont : ContinuousOn f Ω)
    (hf_bdd : ∃ Bf : ℝ, ∀ x ∈ Ω, |f x| ≤ Bf) :
    ∃ B_hi : ℝ, 0 ≤ B_hi ∧ ∀ {γ : ℝ} {u : Euc N → ℝ}, 0 < γ →
      IsDirichletSolution Ω i p γ f u → ∀ x ∈ closure Ω, u x ≤ B_hi := by
  obtain ⟨Bf, hBf⟩ := hf_bdd
  obtain ⟨R₀, hR₀⟩ := hΩ_bdd.subset_closedBall (0 : Euc N)
  set R : ℝ := max R₀ 1
  have hΩ_sub : closure Ω ⊆ closedBall (0 : Euc N) R :=
    closure_minimal (hR₀.trans (closedBall_subset_closedBall (le_max_left R₀ 1)))
      isClosed_closedBall
  set c : ℝ := max Bf 0 / 2
  have hc_nn : 0 ≤ c := by positivity
  let v : Euc N → ℝ := fun x ↦ c * (R ^ 2 - ‖x‖ ^ 2)
  have hv_cd : ContDiff ℝ 2 v := contDiff_const.mul (contDiff_const.sub
    (by simpa [real_inner_self_eq_norm_sq] using
      (contDiff_id.inner ℝ contDiff_id : ContDiff ℝ 2 fun x : Euc N ↦ ⟪x, x⟫_ℝ)))
  have hv_grad : ∇ v = fun x : Euc N ↦ (-2 * c) • x := funext fun x ↦ by
    have h2 : HasFDerivAt (fun y : Euc N ↦ ‖y‖ ^ 2) (2 • innerSL ℝ x) x := by
      simpa [real_inner_self_eq_norm_sq] using
        ((hasFDerivAt_id x).inner ℝ (hasFDerivAt_id x)).congr_fderiv
          (by ext y; simp [fderivInnerCLM_apply, real_inner_comm y x]; ring)
    have h3 : HasFDerivAt v ((-2 * c) • innerSL ℝ x) x :=
      (((hasFDerivAt_const (R ^ 2) x).sub h2).const_mul c).congr_fderiv (by ext y; simp; ring)
    rw [gradient, h3.fderiv, map_smul]; congr 1
    apply (InnerProductSpace.toDual ℝ (Euc N)).injective
    ext y; simp [InnerProductSpace.toDual_apply_apply]
  have hv_hess : ∀ x : Euc N,
      TauCeti.hessianOperator v x = (-2 * c) • ContinuousLinearMap.id ℝ (Euc N) := fun x ↦ by
    rw [← TauCeti.fderiv_gradient, hv_grad]
    exact ((hasFDerivAt_id x).const_smul (-2 * c)).fderiv
  have hv_nn : ∀ x ∈ closure Ω, 0 ≤ v x := fun x hx ↦ mul_nonneg hc_nn (sub_nonneg.mpr (by
    have hnorm : ‖x‖ ≤ R := by simpa [mem_closedBall_zero_iff] using hΩ_sub hx
    nlinarith [norm_nonneg x]))
  refine ⟨c * R ^ 2, by positivity, fun {γ u} hγ hu ↦ ?_⟩
  obtain ⟨hu_cont, hu_sol, hu_fr⟩ := isDirichletSolution_iff.mp hu
  have hv_sup : Viscosity.IsSupersolutionOn Ω (eigOp i p γ f) v := by
    rw [Viscosity.isSupersolutionOn_iff_classical hΩ_open hv_cd.contDiffOn
      (isDegenerateElliptic_eigOp i p γ f)]
    intro x hx
    rw [eigOp_apply, hv_hess x, eigVal_def, Viscosity.orderedEig_smul_id]
    have hpow : 0 ≤ ‖∇ v x‖ ^ p := Real.rpow_nonneg (norm_nonneg _) p
    have hγv : 0 ≤ γ * v x := mul_nonneg hγ.le (hv_nn x (subset_closure hx))
    have hfx : f x ≤ max Bf 0 := (le_abs_self _).trans ((hBf x hx).trans (le_max_left Bf 0))
    dsimp [c] at *; linarith
  have hcmp := comparison_eigOp_proper hΩ_open hΩ_bdd i hp hγ hf_cont
    hu_cont.upperSemicontinuousOn hv_cd.continuous.continuousOn.lowerSemicontinuousOn
    hu_sol.1 hv_sup (fun x hx ↦ by rw [hu_fr x hx]; exact hv_nn x (frontier_subset_closure hx))
  exact fun x hx ↦
    (hcmp x hx).trans (mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg ‖x‖]) hc_nn)

private lemma exists_collar_small_of_zero_on_frontier {N : ℕ} (hN : 0 < N)
    {Ω : Set (Euc N)} (hΩ_open : IsOpen Ω) (hΩ_bdd : Bornology.IsBounded Ω)
    {ε η : ℝ} (hε : 0 < ε) (hη : 0 < η) {w : Euc N → ℝ}
    (hw_cont : ContinuousOn w (closure (EllipticPDE.boundaryCollar Ω ε)))
    (hw_fr : ∀ x ∈ frontier Ω, w x = 0) :
    ∃ δ > 0, δ < ε ∧ ∀ x ∈ EllipticPDE.boundaryCollar Ω δ, |w x| < η := by
  have : Nontrivial (Euc N) := nontrivial_euc hN
  by_contra hnot; push Not at hnot
  choose y hy_mem hy_ge using fun k : ℕ ↦
    hnot (min (ε / 2) (1 / (k + 1 : ℝ))) (lt_min (half_pos hε) (by positivity))
      ((min_le_left _ _).trans_lt (half_lt_self hε))
  have hy_in : ∀ k, y k ∈ closure (EllipticPDE.boundaryCollar Ω ε) := fun k ↦
    subset_closure (EllipticPDE.boundaryCollar_mono
      ((min_le_left _ _).trans (half_lt_self hε).le) (hy_mem k))
  obtain ⟨z, hz_cl, φ, hφ, hz_lim⟩ :=
    ((hΩ_bdd.subset (EllipticPDE.boundaryCollar_subset Ω ε)).isCompact_closure).tendsto_subseq hy_in
  have hd_zero : Metric.infDist z (frontier Ω) = 0 := le_antisymm
    (le_of_tendsto_of_tendsto
      ((EllipticPDE.continuous_infDist_frontier Ω).continuousAt.tendsto.comp hz_lim)
      ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp hφ.tendsto_atTop)
      (Eventually.of_forall fun k ↦
        (EllipticPDE.mem_boundaryCollar_iff.mp (hy_mem (φ k))).2.le.trans (min_le_right _ _)))
    Metric.infDist_nonneg
  have hz_fr : z ∈ frontier Ω := (isClosed_frontier.mem_iff_infDist_zero
    (EllipticPDE.frontier_nonempty_of_isOpen_isBounded hΩ_open hΩ_bdd
      ⟨y 0, (EllipticPDE.mem_boundaryCollar_iff.mp (hy_mem 0)).1⟩)).mpr hd_zero
  have hge : η ≤ |w z| := ge_of_tendsto
    (continuous_abs.continuousAt.tendsto.comp ((hw_cont z hz_cl).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hz_lim
        (Eventually.of_forall fun k ↦ hy_in (φ k)))))
    (Eventually.of_forall fun k ↦ hy_ge (φ k))
  rw [hw_fr z hz_fr, abs_zero] at hge; linarith

private lemma mem_domain_of_mem_closure_of_infDist_pos {N : ℕ} {Ω : Set (Euc N)}
    (hΩ : IsOpen Ω) {x : Euc N} (hx : x ∈ closure Ω) (hd : 0 < Metric.infDist x (frontier Ω)) :
    x ∈ Ω := by
  by_contra hnot
  linarith [EllipticPDE.infDist_frontier_eq_zero_of_mem_frontier
    (⟨hx, by rwa [hΩ.interior_eq]⟩ : x ∈ frontier Ω)]

private lemma interior_sublevel_props {N : ℕ} (hN : 0 < N) {Ω : Set (Euc N)}
    (hΩ_open : IsOpen Ω) (hΩ_bdd : Bornology.IsBounded Ω)
    {x₀ : Euc N} (hx₀ : x₀ ∈ Ω) {δ : ℝ} (hδ : 0 < δ) :
    ∃ Ω' : Set (Euc N), IsOpen Ω' ∧ Bornology.IsBounded Ω' ∧ Ω' ⊆ Ω ∧ closure Ω' ⊆ Ω ∧
      x₀ ∈ closure Ω' ∧ ∀ x ∈ frontier Ω', x ∈ Ω ∧ Metric.infDist x (frontier Ω) < δ := by
  have : Nontrivial (Euc N) := nontrivial_euc hN
  have hdx₀ : 0 < Metric.infDist x₀ (frontier Ω) :=
    EllipticPDE.infDist_frontier_pos_of_mem_isOpen_isBounded hΩ_open hΩ_bdd hx₀
  set δ' : ℝ := min (δ / 2) (Metric.infDist x₀ (frontier Ω) / 2)
  have hδ'_pos : 0 < δ' := lt_min (half_pos hδ) (half_pos hdx₀)
  set Ω' : Set (Euc N) := {x ∈ Ω | δ' < Metric.infDist x (frontier Ω)}
  have hΩ'_open : IsOpen Ω' :=
    hΩ_open.inter (isOpen_lt continuous_const (EllipticPDE.continuous_infDist_frontier Ω))
  have hcl_sub : closure Ω' ⊆ Ω := fun x hx ↦ by
    have hcl := closure_minimal (s := Ω')
      (t := closure Ω ∩ {y | δ' ≤ Metric.infDist y (frontier Ω)})
      (fun y hy ↦ ⟨subset_closure hy.1, hy.2.le⟩)
      (isClosed_closure.inter (isClosed_le continuous_const
        (EllipticPDE.continuous_infDist_frontier Ω))) hx
    exact mem_domain_of_mem_closure_of_infDist_pos hΩ_open hcl.1 (hδ'_pos.trans_le hcl.2)
  refine ⟨Ω', hΩ'_open, hΩ_bdd.subset fun _ h ↦ h.1, fun _ h ↦ h.1, hcl_sub,
    subset_closure ⟨hx₀, (min_le_right _ _).trans_lt (half_lt_self hdx₀)⟩, fun x hx ↦ ?_⟩
  have hxΩ : x ∈ Ω := hcl_sub hx.1
  have hnot : ¬ (δ' < Metric.infDist x (frontier Ω)) := fun hlt ↦
    hx.2 (by rw [hΩ'_open.interior_eq]; exact ⟨hxΩ, hlt⟩)
  exact ⟨hxΩ, (not_lt.mp hnot).trans_lt ((min_le_left _ _).trans_lt (half_lt_self hδ))⟩

private def compactExhaustion {N : ℕ} (Ω : Set (Euc N)) (k : ℕ) : Set (Euc N) :=
  {x ∈ closure Ω | (1 / (k + 1 : ℝ)) ≤ Metric.infDist x (frontier Ω)}

private lemma compactExhaustion_subset {N : ℕ} {Ω : Set (Euc N)} (hΩ : IsOpen Ω) (k : ℕ) :
    compactExhaustion Ω k ⊆ Ω := fun _ hx ↦
  mem_domain_of_mem_closure_of_infDist_pos hΩ hx.1 (lt_of_lt_of_le (by positivity) hx.2)

private lemma isCompact_compactExhaustion {N : ℕ} {Ω : Set (Euc N)}
    (hΩ_bdd : Bornology.IsBounded Ω) (k : ℕ) :
    IsCompact (compactExhaustion Ω k) :=
  hΩ_bdd.isCompact_closure.of_isClosed_subset
    (isClosed_closure.inter (isClosed_le continuous_const
      (EllipticPDE.continuous_infDist_frontier Ω))) (fun _ hx ↦ hx.1)

/-- Diagonal Arzelà–Ascoli extraction on the compact exhaustion of a bounded open set $\Omega$. -/
private lemma exists_subseq_tendstoLocallyUniformlyOn {N : ℕ} (hN : 0 < N) {Ω : Set (Euc N)}
    (hΩ_open : IsOpen Ω) (hΩ_bdd : Bornology.IsBounded Ω)
    {w : ℕ → Euc N → ℝ} (hw_cont : ∀ n, ContinuousOn (w n) Ω)
    (hw_bdd : ∀ k : ℕ, ∃ B : ℝ, 0 ≤ B ∧ ∀ n, ∀ x ∈ compactExhaustion Ω k, |w n x| ≤ B)
    (hw_equi : ∀ x₀ ∈ Ω, ∀ η > 0, ∃ δ > 0, ∀ n, ∀ x ∈ Ω, dist x x₀ < δ → |w n x - w n x₀| < η) :
    ∃ (φ : ℕ → ℕ) (v : Euc N → ℝ),
      StrictMono φ ∧ TendstoLocallyUniformlyOn (fun k ↦ w (φ k)) v atTop Ω := by
  have : Nontrivial (Euc N) := nontrivial_euc hN
  have hstep : ∀ (k : ℕ) (σ : ℕ → ℕ),
      ∃ (τ : ℕ → ℕ) (g : compactExhaustion Ω k → ℝ),
        StrictMono τ ∧
        ∀ ε > 0, ∃ M, ∀ j ≥ M, ∀ x : compactExhaustion Ω k, |w (σ (τ j)) x.1 - g x| < ε := by
    intro k σ
    have : CompactSpace (compactExhaustion Ω k) :=
      isCompact_iff_compactSpace.mp (isCompact_compactExhaustion hΩ_bdd k)
    obtain ⟨B, _, hB⟩ := hw_bdd k
    let F : ℕ → (compactExhaustion Ω k →ᵇ ℝ) := fun j ↦
      BoundedContinuousFunction.mkOfCompact
        ⟨fun x ↦ w (σ j) x.1,
          ((hw_cont (σ j)).mono (compactExhaustion_subset hΩ_open k)).comp_continuous
            continuous_subtype_val fun x ↦ x.2⟩
    have hA_comp : IsCompact (closure (Set.range F)) :=
      BoundedContinuousFunction.arzela_ascoli (Icc (-B) B) isCompact_Icc (Set.range F)
        (by rintro _ ⟨x, hx⟩ ⟨j, rfl⟩; exact abs_le.mp (hB (σ j) x hx)) fun x₀ ↦ by
          rw [Metric.equicontinuousAt_iff]; intro η hη
          obtain ⟨δ, hδ, hδ_w⟩ := hw_equi x₀.1 (compactExhaustion_subset hΩ_open k x₀.2) η hη
          refine ⟨δ, hδ, fun x hx ⟨_, ⟨j, rfl⟩⟩ ↦ ?_⟩
          change dist (w (σ j) x₀.1) (w (σ j) x.1) < η
          rw [Real.dist_eq, abs_sub_comm]
          exact hδ_w (σ j) x.1 (compactExhaustion_subset hΩ_open k x.2) hx
    obtain ⟨g, _, τ, hτ, hlim⟩ := hA_comp.tendsto_subseq (fun j ↦ subset_closure ⟨j, rfl⟩)
    refine ⟨τ, fun x ↦ g x, hτ, fun ε hε ↦ ?_⟩
    obtain ⟨M, hM⟩ := Metric.tendsto_atTop.mp hlim ε hε
    exact ⟨M, fun j hj x ↦ by
      rw [← Real.dist_eq]; exact (BoundedContinuousFunction.dist_coe_le_dist x).trans_lt (hM j hj)⟩
  let tower : ℕ → {p : (ℕ → ℕ) × (ℕ → ℕ) // StrictMono p.1} :=
    Nat.rec ⟨(Classical.choose (hstep 0 id), Classical.choose (hstep 0 id)),
        (Classical.choose_spec (hstep 0 id)).choose_spec.1⟩
      (fun k prev ↦ let h := hstep (k + 1) prev.1.1
        ⟨(prev.1.1 ∘ Classical.choose h, Classical.choose h),
          prev.2.comp (Classical.choose_spec h).choose_spec.1⟩)
  let σ : ℕ → ℕ → ℕ := fun k ↦ (tower k).1.1
  let τstep : ℕ → ℕ → ℕ := fun k ↦ (tower (k + 1)).1.2
  have hτ_mono : ∀ k, StrictMono (τstep k) := fun k ↦
    (Classical.choose_spec (hstep (k + 1) (σ k))).choose_spec.1
  have hσ_conv : ∀ k, ∃ g : compactExhaustion Ω k → ℝ,
      ∀ ε > 0, ∃ M, ∀ j ≥ M, ∀ x : compactExhaustion Ω k, |w (σ k j) x.1 - g x| < ε := fun k ↦ by
    cases k with
    | zero => exact ⟨_, (Classical.choose_spec (hstep 0 id)).choose_spec.2⟩
    | succ k => exact ⟨_, (Classical.choose_spec (hstep (k + 1) (σ k))).choose_spec.2⟩
  have hfactor : ∀ k m, ∃ ρ : ℕ → ℕ, StrictMono ρ ∧ σ (k + m) = σ k ∘ ρ := fun k m ↦ by
    induction m with
    | zero => exact ⟨id, strictMono_id, rfl⟩
    | succ m ih =>
      obtain ⟨ρ, hρ, heq⟩ := ih
      exact ⟨ρ ∘ τstep (k + m), hρ.comp (hτ_mono (k + m)),
        by change σ (k + m) ∘ τstep (k + m) = _; rw [heq, Function.comp_assoc]⟩
  let φ : ℕ → ℕ := fun n ↦ σ n n
  have hφ_mono : StrictMono φ := strictMono_nat_of_lt_succ fun n ↦
    (tower n).2 (lt_of_lt_of_le (Nat.lt_succ_self n) ((hτ_mono n).id_le (n + 1)))
  let v : Euc N → ℝ := fun x ↦ limUnder atTop (fun n ↦ w (φ n) x)
  have hunif_K : ∀ k, TendstoUniformlyOn (fun n ↦ w (φ n)) v atTop (compactExhaustion Ω k) := by
    intro k; obtain ⟨g, hg⟩ := hσ_conv k
    have hdiag : ∀ ε > 0, ∃ M, ∀ n ≥ M, ∀ x : compactExhaustion Ω k, |w (φ n) x.1 - g x| < ε := by
      intro ε hε; obtain ⟨M, hM⟩ := hg ε hε
      refine ⟨max k M, fun n hn x ↦ ?_⟩
      obtain ⟨ρ, hρ, heq⟩ := hfactor k (n - k)
      have hsub : k + (n - k) = n := Nat.add_sub_cancel' ((le_max_left k M).trans hn)
      have hφn : φ n = σ k (ρ n) := by
        change σ n n = σ k (ρ n); rw [← hsub, heq, Function.comp_apply, hsub]
      rw [hφn]; exact hM (ρ n) (((le_max_right k M).trans hn).trans (hρ.id_le n)) x
    have hv_eq : ∀ x : compactExhaustion Ω k, v x.1 = g x := fun x ↦
      (Metric.tendsto_atTop.mpr fun ε hε ↦ by
        obtain ⟨M, hM⟩ := hdiag ε hε
        exact ⟨M, fun n hn ↦ by rw [Real.dist_eq]; exact hM n hn x⟩).limUnder_eq
    rw [Metric.tendstoUniformlyOn_iff]; intro ε hε; obtain ⟨M, hM⟩ := hdiag ε hε
    exact eventually_atTop.mpr ⟨M, fun n hn x hx ↦ by
      rw [hv_eq ⟨x, hx⟩, dist_comm, Real.dist_eq]; exact hM n hn ⟨x, hx⟩⟩
  refine ⟨φ, v, hφ_mono, (tendstoLocallyUniformlyOn_iff_forall_isCompact hΩ_open).mpr
    fun K hK_sub hK_comp ↦ ?_⟩
  by_cases hK_ne : K.Nonempty
  · obtain ⟨x₀, hx₀, hmin⟩ := hK_comp.exists_isMinOn hK_ne
      (EllipticPDE.continuous_infDist_frontier Ω).continuousOn
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt
      (EllipticPDE.infDist_frontier_pos_of_mem_isOpen_isBounded hΩ_open hΩ_bdd (hK_sub hx₀))
    exact (hunif_K k).mono fun x hx ↦ ⟨subset_closure (hK_sub hx), hk.le.trans (hmin hx)⟩
  · rw [Set.not_nonempty_iff_eq_empty.mp hK_ne]; exact tendstoUniformlyOn_empty

private lemma ergodicThreshold_mem_ge_of_ball_subset {N : ℕ} (hN : 0 < N)
    {Ω : Set (Euc N)} {p r Mf μ : ℝ}
    (hp : p ∈ Set.Ioc 1 2) (hr : 0 < r) {x_r : Euc N} (hball : ball x_r r ⊆ Ω)
    {f φ : Euc N → ℝ} (hf_ub : ∀ x ∈ ball x_r r, f x ≤ Mf)
    (hφ_cont : ContinuousOn φ (closure Ω))
    (hφ_sub : Viscosity.IsSubsolutionOn Ω
      (eigOp ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩ p 0 (fun x ↦ f x + μ)) φ) :
    -Mf - topBallErgodicConst p r ≤ μ := by
  set iN : Fin N := ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩
  obtain ⟨u, _, hu_cd2, hu_cl, hu_blow⟩ :=
    exists_radial_blowUp_lambdaN_ball_center hN x_r hp hr
  have hcb_cl : closedBall x_r r ⊆ closure Ω := by
    rw [← closure_ball x_r hr.ne']; exact closure_mono hball
  obtain ⟨Bφ, hBφ⟩ :=
    (isCompact_closedBall x_r r).exists_bound_of_continuousOn (hφ_cont.mono hcb_cl)
  set m₀ : ℝ := φ x_r - u x_r
  obtain ⟨δ, hδ_pos, hδ_u⟩ :=
    (tendsToInfinityOnBoundary_iff.mp (isBlowUpSolution_iff.mp hu_blow).2.2) (Bφ - m₀ + 1)
  set δ' : ℝ := min (δ / 2) (r / 2)
  have hδ'_lt_δ : δ' < δ := (min_le_left _ _).trans_lt (half_lt_self hδ_pos)
  have hr_sub_pos : 0 < r - δ' := by linarith [min_le_right (δ / 2) (r / 2)]
  have hK_sub : closedBall x_r (r - δ') ⊆ ball x_r r :=
    closedBall_subset_ball (by linarith [lt_min (half_pos hδ_pos) (half_pos hr)])
  obtain ⟨xBar, hxBar_K, hxBar_max⟩ := (isCompact_closedBall x_r (r - δ')).exists_isMaxOn
    ⟨x_r, mem_closedBall_self hr_sub_pos.le⟩
    ((hφ_cont.mono (hK_sub.trans (hball.trans subset_closure))).sub
      (hu_cd2.continuousOn.mono hK_sub))
  have hxBar_ball : xBar ∈ ball x_r r := hK_sub hxBar_K
  have hfr_ball : frontier (ball x_r r) = sphere x_r r := by
    rw [frontier, closure_ball x_r hr.ne', isOpen_ball.interior_eq, closedBall_sdiff_ball]
  have hmax_ball : ∀ x ∈ ball x_r r, φ x - u x ≤ φ xBar - u xBar := fun x hx ↦ by
    by_cases hxK : x ∈ closedBall x_r (r - δ')
    · exact hxBar_max hxK
    · rw [mem_closedBall, not_le] at hxK
      have hnorm_pos : 0 < ‖x - x_r‖ := by rw [← dist_eq_norm]; linarith
      have hnorm_lt : ‖x - x_r‖ < r := by simpa [mem_ball, dist_eq_norm] using hx
      let y : Euc N := x_r + (r / ‖x - x_r‖) • (x - x_r)
      have hy_sph : y ∈ sphere x_r r := by
        rw [mem_sphere, dist_eq_norm, show y - x_r = (r / ‖x - x_r‖) • (x - x_r) by dsimp [y]; abel,
          norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos hr hnorm_pos),
          div_mul_cancel₀ _ hnorm_pos.ne']
      have hdist_xy : dist x y = r - ‖x - x_r‖ := by
        rw [dist_eq_norm, show x - y = (1 - r / ‖x - x_r‖) • (x - x_r) by
          dsimp [y]; rw [sub_smul, one_smul]; abel, norm_smul, Real.norm_eq_abs,
          abs_of_neg (sub_neg.mpr ((one_lt_div hnorm_pos).mpr hnorm_lt))]
        field_simp [hnorm_pos.ne']; ring
      have hinf_lt : Metric.infDist x (frontier (ball x_r r)) < δ := by
        rw [hfr_ball]
        calc Metric.infDist x (sphere x_r r) ≤ dist x y := Metric.infDist_le_dist_of_mem hy_sph
          _ = r - ‖x - x_r‖ := hdist_xy
          _ < δ' := by rw [← dist_eq_norm]; linarith
          _ < δ := hδ'_lt_δ
      have hφ_le : φ x ≤ Bφ := (le_abs_self _).trans
        (by simpa [Real.norm_eq_abs] using hBφ x (ball_subset_closedBall hx))
      have hm₀_le : φ x_r - u x_r ≤ φ xBar - u xBar :=
        hxBar_max (mem_closedBall_self hr_sub_pos.le)
      have hu_ge : Bφ - (φ x_r - u x_r) + 1 ≤ u x := hδ_u x hx hinf_lt
      linarith
  let ψ : Euc N → ℝ := fun x ↦ u x + (φ xBar - u xBar)
  have hψ_touch : TauCeti.PDE.TouchesFromAboveOn Ω φ ψ xBar :=
    TauCeti.PDE.touchesFromAboveOn_iff.mpr ⟨hball hxBar_ball, by dsimp [ψ]; ring, by
      filter_upwards [nhdsWithin_le_nhds (isOpen_ball.mem_nhds hxBar_ball)] with x hx
      dsimp [ψ]; linarith [hmax_ball x hx]⟩
  have hgrad : ∇ ψ = ∇ u := funext fun y ↦ by simp only [gradient, ψ, fderiv_add_const]
  have hhess : TauCeti.hessianOperator ψ xBar = TauCeti.hessianOperator u xBar := by
    rw [← TauCeti.fderiv_gradient, ← TauCeti.fderiv_gradient, hgrad]
  have hsub_at := hφ_sub xBar (hball hxBar_ball) ψ
    ((hu_cd2.contDiffAt (isOpen_ball.mem_nhds hxBar_ball)).add contDiffAt_const) hψ_touch
  have hcl_at := hu_cl xBar hxBar_ball
  simp only [eigOp_apply, zero_mul, add_zero, sub_neg_eq_add] at hsub_at hcl_at
  rw [congrFun hgrad xBar, hhess] at hsub_at
  linarith [hf_ub xBar hxBar_ball]

end Helpers

/-! ### Section 1: Theorem 5.2 — Bounded Regime of the Ergodic Dichotomy -/

section BoundedRegime

/-- On a bounded $C^2$ domain $\Omega \subseteq \mathbb{R}^N$ ($N \ge 1$), for $p \in (1, 2]$ and
$f \in C(\Omega) \cap L^\infty(\Omega)$, if a sequence $u_n$ of Dirichlet solutions for
$\gamma_n \to 0^+$ is uniformly bounded from below on $\overline\Omega$, then $u_n$ has a
subsequence converging uniformly on $\overline\Omega$ to a continuous viscosity solution $u_0$ of
$-\lambda_N(D^2 u_0) + |Du_0|^p = f$ in $\Omega$, $u_0 = 0$ on $\partial\Omega$. -/
theorem ergodic_dichotomy_of_bounded_subseq {N : ℕ} (hN : 0 < N)
    {Ω : Set (EuclideanSpace ℝ (Fin N))} (hΩ : EllipticPDE.IsC2Domain hN Ω)
    {p : ℝ} (hp : p ∈ Set.Ioc 1 2) {f : EuclideanSpace ℝ (Fin N) → ℝ}
    (hf_cont : ContinuousOn f Ω) (hf_bdd : ∃ Bf : ℝ, ∀ x ∈ Ω, |f x| ≤ Bf)
    {γ : ℕ → ℝ} (hγ_pos : ∀ n, 0 < γ n) (hγ_lim : Tendsto γ atTop (𝓝 0))
    {u : ℕ → EuclideanSpace ℝ (Fin N) → ℝ}
    (hu : ∀ n, IsDirichletSolution Ω ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩ p (γ n) f (u n))
    (hlo : ∃ B_lo : ℝ, ∀ n, ∀ x ∈ closure Ω, B_lo ≤ u n x) :
    ∃ (φ : ℕ → ℕ) (u₀ : EuclideanSpace ℝ (Fin N) → ℝ),
      StrictMono φ ∧
      TendstoUniformlyOn (fun k ↦ u (φ k)) u₀ atTop (closure Ω) ∧
      IsDirichletSolution Ω ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩ p 0 f u₀ := by
  set iN : Fin N := ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩
  have hp0 : 0 < p := zero_lt_one.trans hp.1
  obtain ⟨Bf, hBf⟩ := hf_bdd; obtain ⟨B_lo, hB_lo⟩ := hlo
  obtain ⟨B_hi, _, hB_hi⟩ := dirichlet_uniform_upper_bound hΩ.isOpen hΩ.isBounded iN hp0
    hf_cont ⟨Bf, hBf⟩
  set B : ℝ := max (max (-B_lo) B_hi) 0
  have hu_bdd : ∀ n, ∀ x ∈ closure Ω, |u n x| ≤ B := fun n x hx ↦ abs_le.mpr
    ⟨by linarith [hB_lo n x hx, le_max_left (-B_lo) B_hi, le_max_left (max (-B_lo) B_hi) 0],
      (hB_hi (hγ_pos n) (hu n) x hx).trans ((le_max_right (-B_lo) B_hi).trans (le_max_left _ _))⟩
  set M : ℝ := max (max Bf B) 1
  have hM_pos : 0 < M := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hBf_le_M : Bf ≤ M := (le_max_left Bf B).trans (le_max_left _ _)
  have hB_le_M : B ≤ M := (le_max_right Bf B).trans (le_max_left _ _)
  obtain ⟨ε₀, hε₀, u_lo, u_hi, _, hlo_cont, _, hlo_sub, hlo_neg, hlo_in, hlo_fr,
    _, hhi_cont, _, hhi_sup, hhi_pos, hhi_in, hhi_fr⟩ :=
    exists_lambdaN_boundary_barriers hN hΩ hp hM_pos
  have hcol_open := EllipticPDE.isOpen_boundaryCollar hΩ.isOpen ε₀
  have hcol_sub := EllipticPDE.boundaryCollar_subset Ω ε₀
  have hcol_sand : ∀ n, ∀ x ∈ closure (EllipticPDE.boundaryCollar Ω ε₀),
      u_lo x ≤ u n x ∧ u n x ≤ u_hi x := fun n ↦ by
    obtain ⟨hun_cont, hun_sol, hun_fr⟩ := isDirichletSolution_iff.mp (hu n)
    refine fun x hx ↦ ⟨comparison_eigOp_proper hcol_open (hΩ.isBounded.subset hcol_sub) iN hp0
      (hγ_pos n) (hf_cont.mono hcol_sub) hlo_cont.upperSemicontinuousOn
      (hun_cont.mono (closure_mono hcol_sub)).lowerSemicontinuousOn
      (fun z hz φ hφ ht ↦ by
        have hres := hlo_sub z hz φ hφ ht
        simp only [eigOp_apply, zero_mul, add_zero, sub_neg_eq_add] at hres ⊢
        have := mul_nonpos_of_nonneg_of_nonpos (hγ_pos n).le (hlo_neg z hz).le
        linarith [(abs_le.mp (hBf z (hcol_sub hz))).1])
      (hun_sol.2.mono hcol_open hcol_sub) (fun y hy ↦ by
        rcases frontier_boundaryCollar_subset hΩ.isOpen ε₀ hy with hyfr | hyin
        · rw [hlo_fr y hyfr, hun_fr y hyfr]
        · linarith [hlo_in y hyin, (abs_le.mp (hu_bdd n y (subset_closure hyin.2))).1]) x hx,
      comparison_eigOp_proper hcol_open (hΩ.isBounded.subset hcol_sub) iN hp0 (hγ_pos n)
      (hf_cont.mono hcol_sub) (hun_cont.mono (closure_mono hcol_sub)).upperSemicontinuousOn
      hhi_cont.lowerSemicontinuousOn (hun_sol.1.mono hcol_open hcol_sub)
      (fun z hz φ hφ ht ↦ by
        have hres := hhi_sup z hz φ hφ ht
        simp only [eigOp_apply, zero_mul, add_zero] at hres ⊢
        have := mul_nonneg (hγ_pos n).le (hhi_pos z hz).le
        linarith [(abs_le.mp (hBf z (hcol_sub hz))).2])
      (fun y hy ↦ by
        rcases frontier_boundaryCollar_subset hΩ.isOpen ε₀ hy with hyfr | hyin
        · rw [hhi_fr y hyfr, hun_fr y hyfr]
        · linarith [hhi_in y hyin, (abs_le.mp (hu_bdd n y (subset_closure hyin.2))).2]) x hx⟩
  obtain ⟨φ, u₀, hφ, hunif, hsol, _⟩ :=
    exists_subseq_tendsto_dirichlet_of_barriers hN hΩ.isOpen hΩ.isBounded hp.1 hf_cont ⟨Bf, hBf⟩
      (fun n ↦ (hγ_pos n).le) hγ_lim hu
      (continuousOn_paste_collar_max hΩ.isOpen hε₀ hlo_cont hlo_in)
      (continuousOn_paste_collar_min hΩ.isOpen hε₀ hhi_cont hhi_in)
      (fun x hx ↦ by
        simp only [EllipticPDE.infDist_frontier_eq_zero_of_mem_frontier hx, hε₀, ↓reduceIte,
          hlo_fr x hx]; exact max_eq_left (by linarith))
      (fun x hx ↦ by
        simp only [EllipticPDE.infDist_frontier_eq_zero_of_mem_frontier hx, hε₀, ↓reduceIte,
          hhi_fr x hx]; exact min_eq_left (by linarith))
      (fun n x hx ↦ by
        have ⟨hl, hr⟩ := abs_le.mp (hu_bdd n x hx)
        split_ifs with hlt
        · have hxcl := mem_closure_collar_of_infDist_lt hΩ.isOpen hε₀ hx hlt
          exact ⟨max_le (hcol_sand n x hxcl).1 (by linarith),
            le_min (hcol_sand n x hxcl).2 (by linarith)⟩
        · exact ⟨by linarith, by linarith⟩)
  exact ⟨φ, u₀, hφ, hunif, hsol⟩

/-- Bounded-regime ergodic dichotomy: on a bounded $C^2$ domain $\Omega \subseteq \mathbb{R}^N$
($N \ge 1$), for $p \in (1, 2]$ and $f \in C(\Omega) \cap L^\infty(\Omega)$, if there exists a
bounded upper semicontinuous viscosity subsolution $w \in \mathrm{USC}(\overline\Omega)$ to
$-\lambda_N(D^2 w) + |Dw|^p \le f$ in $\Omega$ with $w \le 0$ on $\partial\Omega$, then for any
family of damped Dirichlet solutions $(u_\gamma)_{\gamma > 0}$:
(a) $(u_\gamma)_{\gamma > 0}$ is uniformly bounded on $\overline\Omega$; and
(b) there exist a sequence $\gamma_n \to 0^+$ and a Dirichlet solution $u_0$ for $\gamma = 0$
such that $u_{\gamma_n} \to u_0$ uniformly on $\overline\Omega$. -/
theorem ergodic_dichotomy_bounded {N : ℕ} (hN : 0 < N)
    {Ω : Set (EuclideanSpace ℝ (Fin N))} (hΩ : EllipticPDE.IsC2Domain hN Ω)
    {p : ℝ} (hp : p ∈ Set.Ioc 1 2) {f : EuclideanSpace ℝ (Fin N) → ℝ}
    (hf_cont : ContinuousOn f Ω) (hf_bdd : ∃ Bf : ℝ, ∀ x ∈ Ω, |f x| ≤ Bf)
    {w : EuclideanSpace ℝ (Fin N) → ℝ}
    (hw_bdd : ∃ Bw : ℝ, ∀ x ∈ closure Ω, |w x| ≤ Bw)
    (hw_usc : UpperSemicontinuousOn w (closure Ω))
    (hw_sub : Viscosity.IsSubsolutionOn Ω
      (eigOp ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩ p 0 f) w)
    (hw_bdry : ∀ x ∈ frontier Ω, w x ≤ 0)
    {u : ℝ → EuclideanSpace ℝ (Fin N) → ℝ}
    (hu : ∀ γ > 0, IsDirichletSolution Ω ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩ p γ f (u γ)) :
    (∃ M > 0, ∀ γ > 0, ∀ x ∈ closure Ω, |u γ x| ≤ M) ∧
    ∃ (γ : ℕ → ℝ) (u₀ : EuclideanSpace ℝ (Fin N) → ℝ),
      (∀ n, 0 < γ n) ∧
      Tendsto γ atTop (𝓝 0) ∧
      IsDirichletSolution Ω ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩ p 0 f u₀ ∧
      TendstoUniformlyOn (fun n ↦ u (γ n)) u₀ atTop (closure Ω) := by
  set iN : Fin N := ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩
  have hp0 : 0 < p := zero_lt_one.trans hp.1
  obtain ⟨B_hi, _, hB_hi⟩ := dirichlet_uniform_upper_bound hΩ.isOpen hΩ.isBounded iN hp0
    hf_cont hf_bdd
  obtain ⟨Bw, hBw⟩ := hw_bdd
  set Bw' : ℝ := max Bw 0
  let wShift : Euc N → ℝ := fun x ↦ w x - Bw'
  have hwS_nonpos : ∀ x ∈ closure Ω, wShift x ≤ 0 := fun x hx ↦ by
    dsimp [wShift]; linarith [(abs_le.mp (hBw x hx)).2, le_max_left Bw 0]
  have hwS_usc : UpperSemicontinuousOn wShift (closure Ω) := by
    simpa only [wShift, sub_eq_add_neg] using
      hw_usc.add (continuousOn_const (c := -Bw')).upperSemicontinuousOn
  have hwS_sub0 : Viscosity.IsSubsolutionOn Ω (eigOp iN p 0 f) wShift :=
    (isSubsolutionOn_add_const_zero iN (-Bw') hw_sub).congr (fun _ _ _ _ _ ↦ rfl)
      fun x _ ↦ by simp [wShift, sub_eq_add_neg]
  have hlo_all : ∀ γ > 0, ∀ x ∈ closure Ω, -(2 * Bw') ≤ u γ x := fun γ hγ ↦ by
    obtain ⟨hu_cont, hu_sol, hu_fr⟩ := isDirichletSolution_iff.mp (hu γ hγ)
    have hwS_subγ : Viscosity.IsSubsolutionOn Ω (eigOp iN p γ f) wShift := fun x hx φ hφ ht ↦ by
      have hres := hwS_sub0 x hx φ hφ ht
      simp only [eigOp_apply, zero_mul, add_zero] at hres ⊢
      have := mul_nonpos_of_nonneg_of_nonpos hγ.le (hwS_nonpos x (subset_closure hx))
      linarith
    have hcmp := comparison_eigOp_proper hΩ.isOpen hΩ.isBounded iN hp0 hγ hf_cont
      hwS_usc hu_cont.lowerSemicontinuousOn hwS_subγ hu_sol.2 fun x hx ↦ by
        rw [hu_fr x hx]; dsimp [wShift]; linarith [hw_bdry x hx, le_max_right Bw 0]
    exact fun x hx ↦ by linarith [hcmp x hx, (abs_le.mp (hBw x hx)).1, le_max_left Bw 0]
  set M : ℝ := max (max (2 * Bw') B_hi) 1
  have hbdd : ∀ γ > 0, ∀ x ∈ closure Ω, |u γ x| ≤ M := fun γ hγ x hx ↦ abs_le.mpr
    ⟨by linarith [hlo_all γ hγ x hx, le_max_left (2 * Bw') B_hi,
        le_max_left (max (2 * Bw') B_hi) 1],
      (hB_hi hγ (hu γ hγ) x hx).trans ((le_max_right (2 * Bw') B_hi).trans (le_max_left _ _))⟩
  let γ₀ : ℕ → ℝ := fun n ↦ 1 / (n + 1 : ℝ)
  have hγ₀_pos : ∀ n, 0 < γ₀ n := fun n ↦ by dsimp [γ₀]; positivity
  obtain ⟨φ, u₀, hφ, hunif, hsol⟩ :=
    ergodic_dichotomy_of_bounded_subseq hN hΩ hp hf_cont hf_bdd hγ₀_pos
      tendsto_one_div_add_atTop_nhds_zero_nat (fun n ↦ hu (γ₀ n) (hγ₀_pos n))
      ⟨-(2 * Bw'), fun n x hx ↦ hlo_all (γ₀ n) (hγ₀_pos n) x hx⟩
  exact ⟨⟨M, lt_of_lt_of_le one_pos (le_max_right _ _), hbdd⟩,
    fun n ↦ γ₀ (φ n), u₀, fun n ↦ hγ₀_pos (φ n),
    tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop, hsol, hunif⟩

end BoundedRegime

/-! ### Section 2: Unbounded Regime and Construction of an Ergodic Pair -/

section UnboundedRegime

/-- Unbounded-regime ergodic dichotomy: on a bounded connected $C^2$ domain
$\Omega \subseteq \mathbb{R}^N$ ($N \ge 1$), for $p \in (1, 2]$ and
$f \in \mathrm{Lip}_{\mathrm{loc}}(\Omega) \cap L^\infty(\Omega)$, suppose the $\gamma = 0$
Dirichlet problem $-\lambda_N(D^2 u) + |Du|^p = f$ in $\Omega$, $u = 0$ on $\partial\Omega$ has
no continuous viscosity solution. Then for any family $(u_\gamma)_{\gamma > 0}$ of damped
Dirichlet solutions:
(a) $\|u_\gamma^-\|_\infty \to +\infty$ as $\gamma \to 0^+$;
(b) there exist a sequence $\gamma_n \to 0^+$ and a constant $C \ge 0$ such that
$\gamma_n u_{\gamma_n} \to -C$ locally uniformly on $\Omega$; and
(c) $v_{\gamma_n} = u_{\gamma_n} + \|u_{\gamma_n}^-\|_\infty$ converges locally uniformly on
$\Omega$ to a boundary blow-up solution $v$ of $-\lambda_N(D^2 v) + |Dv|^p = f + C$ in $\Omega$
satisfying $v \ge 0$ in $\Omega$ and $\min_\Omega v = 0$. -/
theorem ergodic_dichotomy_unbounded {N : ℕ} (hN : 0 < N)
    {Ω : Set (EuclideanSpace ℝ (Fin N))} (hΩ : EllipticPDE.IsC2Domain hN Ω)
    (hΩ_conn : IsConnected Ω)
    {p : ℝ} (hp : p ∈ Set.Ioc 1 2) {f : EuclideanSpace ℝ (Fin N) → ℝ}
    (hf_locLip : ∀ K ⊆ Ω, IsCompact K → ∃ L : ℝ≥0, LipschitzOnWith L f K)
    (hf_bdd : ∃ Bf : ℝ, ∀ x ∈ Ω, |f x| ≤ Bf)
    (hno : ¬ ∃ u₀, IsDirichletSolution Ω ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩ p 0 f u₀)
    {u : ℝ → EuclideanSpace ℝ (Fin N) → ℝ}
    (hu : ∀ γ > 0, IsDirichletSolution Ω ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩ p γ f (u γ)) :
    Tendsto (fun γ ↦ sSup ((fun x ↦ max (-u γ x) 0) '' closure Ω)) (𝓝[>] 0) atTop ∧
    ∃ (γ : ℕ → ℝ) (C : ℝ) (v : EuclideanSpace ℝ (Fin N) → ℝ),
      (∀ n, 0 < γ n) ∧
      Tendsto γ atTop (𝓝 0) ∧
      0 ≤ C ∧
      TendstoLocallyUniformlyOn (fun n x ↦ γ n * u (γ n) x) (fun _ ↦ -C) atTop Ω ∧
      TendstoLocallyUniformlyOn
        (fun n x ↦ u (γ n) x + sSup ((fun y ↦ max (-u (γ n) y) 0) '' closure Ω)) v atTop Ω ∧
      IsBlowUpSolution Ω ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩ p 0 (fun x ↦ f x + C) v ∧
      (∀ x ∈ Ω, 0 ≤ v x) ∧
      ∃ x₀ ∈ Ω, v x₀ = 0 := by
  set iN : Fin N := ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩
  have hp0 : 0 < p := zero_lt_one.trans hp.1
  have hf_cont : ContinuousOn f Ω := continuousOn_of_locallyLipschitz hΩ.isOpen hf_locLip
  obtain ⟨Bf, hBf⟩ := hf_bdd
  set Bf' : ℝ := max Bf 0
  have hBf'_nn : 0 ≤ Bf' := le_max_right Bf 0
  have hBf' : ∀ x ∈ Ω, |f x| ≤ Bf' := fun x hx ↦ (hBf x hx).trans (le_max_left Bf 0)
  have hcl_comp : IsCompact (closure Ω) := hΩ.isCompact_closure
  have hcl_ne : (closure Ω).Nonempty := hΩ.nonempty.closure
  let m : ℝ → ℝ := fun γ ↦ sSup ((fun x ↦ max (-u γ x) 0) '' closure Ω)
  have hm_props : ∀ γ > 0, 0 ≤ m γ ∧ (∀ x ∈ closure Ω, max (-u γ x) 0 ≤ m γ) ∧
      ∃ x ∈ closure Ω, max (-u γ x) 0 = m γ := fun γ hγ ↦ by
    obtain ⟨x_m, hx_m, hmax⟩ := hcl_comp.exists_isMaxOn hcl_ne
      (fun x hx ↦ ((isDirichletSolution_iff.mp (hu γ hγ)).1.neg x hx).max continuousWithinAt_const)
    have hm_eq : m γ = max (-u γ x_m) 0 := le_antisymm
      (csSup_le (hcl_ne.image _) (by rintro _ ⟨y, hy, rfl⟩; exact hmax hy))
      (le_csSup ⟨max (-u γ x_m) 0, by rintro _ ⟨y, hy, rfl⟩; exact hmax hy⟩
        (mem_image_of_mem _ hx_m))
    exact ⟨hm_eq.symm ▸ le_max_right _ _, fun x hx ↦ hm_eq.symm ▸ hmax hx,
      ⟨x_m, hx_m, hm_eq.symm⟩⟩
  -- Part (a): `m γ → +∞` as `γ → 0⁺`.
  have hpart_a : Tendsto m (𝓝[>] 0) atTop := by
    rw [Filter.tendsto_atTop]; intro M; by_contra hnot
    have hseq : ∀ n : ℕ, ∃ γ ∈ Set.Ioo (0 : ℝ) (1 / (n + 1 : ℝ)), m γ < M := fun n ↦ by
      by_contra hall; push Not at hall
      exact hnot (Filter.mem_of_superset (Ioo_mem_nhdsGT (by positivity : (0 : ℝ) < 1 / (n + 1)))
        fun γ hγ ↦ hall γ hγ)
    choose γs hγs_mem hγs_lt using hseq
    have hγs_pos : ∀ n, 0 < γs n := fun n ↦ (hγs_mem n).1
    obtain ⟨_, u₀, _, _, hu₀⟩ := ergodic_dichotomy_of_bounded_subseq hN hΩ hp hf_cont ⟨Bf, hBf⟩
      hγs_pos (squeeze_zero (fun n ↦ (hγs_pos n).le) (fun n ↦ (hγs_mem n).2.le)
        tendsto_one_div_add_atTop_nhds_zero_nat)
      (fun n ↦ hu (γs n) (hγs_pos n))
      ⟨-M, fun n x hx ↦ by linarith [le_max_left (-u (γs n) x) 0,
        (hm_props (γs n) (hγs_pos n)).2.1 x hx, hγs_lt n]⟩
    exact hno ⟨u₀, hu₀⟩
  -- Lower bound `-Bf' / γ ≤ u γ`, hence `0 ≤ γ * m γ ≤ Bf'`.
  have hu_ge_neg : ∀ γ > 0, ∀ x ∈ closure Ω, -(Bf' / γ) ≤ u γ x := fun γ hγ ↦ by
    obtain ⟨hu_cont, hu_sol, hu_fr⟩ := isDirichletSolution_iff.mp (hu γ hγ)
    exact comparison_eigOp_proper hΩ.isOpen hΩ.isBounded iN hp0 hγ hf_cont
      continuousOn_const.upperSemicontinuousOn hu_cont.lowerSemicontinuousOn
      (isSubsolutionOn_const_eigOp hΩ.isOpen iN hp0 fun x hx ↦ by
        rw [mul_neg, mul_div_cancel₀ _ hγ.ne']; exact (abs_le.mp (hBf' x hx)).1)
      hu_sol.2 fun x hx ↦ by rw [hu_fr x hx]; exact neg_nonpos.mpr (div_nonneg hBf'_nn hγ.le)
  have hγm_le : ∀ γ > 0, γ * m γ ≤ Bf' := fun γ hγ ↦ by
    obtain ⟨x_m, hx_m, hx_eq⟩ := (hm_props γ hγ).2.2
    exact (le_div_iff₀' hγ).mp (hx_eq ▸ max_le (by linarith [hu_ge_neg γ hγ x_m hx_m])
      (div_nonneg hBf'_nn hγ.le))
  obtain ⟨B_hi, hB_hi_nn, hB_hi⟩ := dirichlet_uniform_upper_bound hΩ.isOpen hΩ.isBounded iN hp0
    hf_cont ⟨Bf, hBf⟩
  -- Subsequence `γ₂ n → 0⁺` with `γ₂ n * m (γ₂ n) → C ∈ [0, Bf']` and `x₂ n → x₀ ∈ closure Ω`.
  let γ₀ : ℕ → ℝ := fun n ↦ 1 / (n + 1 : ℝ)
  have hγ₀_pos : ∀ n, 0 < γ₀ n := fun n ↦ by dsimp [γ₀]; positivity
  have hγ₀_le1 : ∀ n, γ₀ n ≤ 1 := fun n ↦ by dsimp [γ₀]; rw [div_le_one (by positivity)]; linarith
  have hγ₀_nhdsGT : Tendsto γ₀ atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      tendsto_one_div_add_atTop_nhds_zero_nat (Eventually.of_forall hγ₀_pos)
  obtain ⟨C, hC_mem, φ₁, hφ₁, hC_lim⟩ :=
    isCompact_Icc.tendsto_subseq (x := fun n ↦ γ₀ n * m (γ₀ n)) fun n ↦
      ⟨mul_nonneg (hγ₀_pos n).le (hm_props (γ₀ n) (hγ₀_pos n)).1, hγm_le (γ₀ n) (hγ₀_pos n)⟩
  choose x₁ hx₁_cl hx₁_max using fun n ↦ (hm_props (γ₀ (φ₁ n)) (hγ₀_pos (φ₁ n))).2.2
  obtain ⟨x₀, hx₀_cl, φ₂, hφ₂, hx₀_lim⟩ := hcl_comp.tendsto_subseq hx₁_cl
  let γ₂ : ℕ → ℝ := fun n ↦ γ₀ (φ₁ (φ₂ n))
  let m₂ : ℕ → ℝ := fun n ↦ m (γ₂ n)
  let x₂ : ℕ → Euc N := fun n ↦ x₁ (φ₂ n)
  let v₂ : ℕ → Euc N → ℝ := fun n x ↦ u (γ₂ n) x + m₂ n
  have hγ₂_pos : ∀ n, 0 < γ₂ n := fun n ↦ hγ₀_pos (φ₁ (φ₂ n))
  have hγ₂_le1 : ∀ n, γ₂ n ≤ 1 := fun n ↦ hγ₀_le1 (φ₁ (φ₂ n))
  have hγ₂_lim : Tendsto γ₂ atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.comp (hφ₁.comp hφ₂).tendsto_atTop
  have hm₂_atTop : Tendsto m₂ atTop atTop :=
    hpart_a.comp (hγ₀_nhdsGT.comp (hφ₁.comp hφ₂).tendsto_atTop)
  have hγm₂_lim : Tendsto (fun n ↦ γ₂ n * m₂ n) atTop (𝓝 C) := hC_lim.comp hφ₂.tendsto_atTop
  have hv₂_nn : ∀ n, ∀ x ∈ closure Ω, 0 ≤ v₂ n x := fun n x hx ↦ by
    dsimp [v₂, m₂]; linarith [le_max_left (-u (γ₂ n) x) 0, (hm_props (γ₂ n) (hγ₂_pos n)).2.1 x hx]
  have hv₂_cont : ∀ n, ContinuousOn (v₂ n) (closure Ω) := fun n ↦
    (isDirichletSolution_iff.mp (hu (γ₂ n) (hγ₂_pos n))).1.add continuousOn_const
  have hv₂_sol : ∀ n, Viscosity.IsSolutionOn Ω
      (eigOp iN p (γ₂ n) (fun x ↦ f x + γ₂ n * m₂ n)) (v₂ n) := fun n ↦
    isSolutionOn_add_const_damped iN (m₂ n) (isDirichletSolution_iff.mp (hu (γ₂ n) (hγ₂_pos n))).2.1
  -- Collar lower bound for any `M ≥ M₀ := Bf' + B_hi + 1`.
  set M₀ : ℝ := Bf' + B_hi + 1
  have hM₀_pos : 0 < M₀ := by linarith
  have hcollar_lb : ∀ M : ℝ, M₀ ≤ M →
      ∃ ε > 0, ∃ u_lo : Euc N → ℝ,
        ContinuousOn u_lo (closure (EllipticPDE.boundaryCollar Ω ε)) ∧
        (∀ x ∈ frontier Ω, u_lo x = 0) ∧
        ∃ N_M : ℕ, ∀ n ≥ N_M, ∀ x ∈ closure (EllipticPDE.boundaryCollar Ω ε),
          u_lo x + M ≤ v₂ n x := fun M hM_ge ↦ by
    obtain ⟨ε, hε, u_lo, _, _, hlo_cont, _, hlo_sub, _, hlo_in, hlo_fr, _, _, _, _, _, _, _⟩ :=
      exists_lambdaN_boundary_barriers hN hΩ hp (hM₀_pos.trans_le hM_ge)
    obtain ⟨N_M, hN_M⟩ := Filter.eventually_atTop.mp (hm₂_atTop.eventually_ge_atTop M)
    refine ⟨ε, hε, u_lo, hlo_cont, hlo_fr, N_M, fun n hn ↦ ?_⟩
    have hcol_open := EllipticPDE.isOpen_boundaryCollar hΩ.isOpen ε
    have hcol_sub := EllipticPDE.boundaryCollar_subset Ω ε
    have hw_sub : Viscosity.IsSubsolutionOn (EllipticPDE.boundaryCollar Ω ε)
        (eigOp iN p 0 (fun _ ↦ (-M + 1) - 1)) (fun x ↦ u_lo x + M) :=
      (isSubsolutionOn_add_const_zero iN M hlo_sub).congr
        (fun _ _ _ _ _ ↦ by simp only [eigOp_apply]; ring) fun _ _ ↦ rfl
    have hv_sup : Viscosity.IsSupersolutionOn (EllipticPDE.boundaryCollar Ω ε)
        (eigOp iN p 0 (fun _ ↦ -M + 1)) (v₂ n) := fun x hx φ hφ ht ↦ by
      have hres := ((hv₂_sol n).2.mono hcol_open hcol_sub) x hx φ hφ ht
      simp only [eigOp_apply, zero_mul, add_zero] at hres ⊢
      have hγu : γ₂ n * u (γ₂ n) x ≤ B_hi := by
        have := hB_hi (hγ₂_pos n) (hu (γ₂ n) (hγ₂_pos n)) x (subset_closure (hcol_sub hx))
        nlinarith [hγ₂_pos n, hγ₂_le1 n]
      dsimp [v₂] at hres; linarith [(abs_le.mp (hBf' x (hcol_sub hx))).1]
    exact comparison_eigOp_strict hcol_open (hΩ.isBounded.subset hcol_sub) iN hp0 one_pos
      continuousOn_const (hlo_cont.add continuousOn_const).upperSemicontinuousOn
      ((hv₂_cont n).mono (closure_mono hcol_sub)).lowerSemicontinuousOn hw_sub hv_sup fun x hx ↦ by
        rcases frontier_boundaryCollar_subset hΩ.isOpen ε hx with hxfr | hxin
        · rw [hlo_fr x hxfr]; dsimp [v₂]
          rw [(isDirichletSolution_iff.mp (hu (γ₂ n) (hγ₂_pos n))).2.2 x hxfr, zero_add]
          linarith [hN_M n hn]
        · linarith [hlo_in x hxin, hv₂_nn n x (subset_closure hxin.2)]
  -- Show `x₀ ∈ Ω` and `v₂ n (x₂ n) = 0` for large `n`.
  obtain ⟨ε₁, hε₁, u_lo₁, hlo₁_cont, hlo₁_fr, N₁, hN₁⟩ := hcollar_lb M₀ le_rfl
  obtain ⟨ε₀, hε₀_pos, hε₀_lt, hlo₁_small⟩ :=
    exists_collar_small_of_zero_on_frontier hN hΩ.isOpen hΩ.isBounded hε₁ (half_pos hM₀_pos)
      hlo₁_cont hlo₁_fr
  obtain ⟨N₂, hN₂⟩ := Filter.eventually_atTop.mp (hm₂_atTop.eventually_gt_atTop (0 : ℝ))
  have hv₂_x₂_zero : ∀ n ≥ N₂, v₂ n (x₂ n) = 0 := fun n hn ↦ by
    have hpos : 0 < m₂ n := hN₂ n hn
    have hmax : max (-u (γ₂ n) (x₂ n)) 0 = m₂ n := hx₁_max (φ₂ n)
    rcases max_cases (-u (γ₂ n) (x₂ n)) 0 with ⟨heq, _⟩ | ⟨heq, _⟩ <;> dsimp [v₂] <;> linarith
  have hx₂_dist_ge : ∀ n ≥ max N₁ N₂, ε₀ ≤ Metric.infDist (x₂ n) (frontier Ω) := fun n hn ↦ by
    have hv0 : v₂ n (x₂ n) = 0 := hv₂_x₂_zero n ((le_max_right N₁ N₂).trans hn)
    by_contra! hlt
    by_cases hxΩ : x₂ n ∈ Ω
    · have hcol : x₂ n ∈ EllipticPDE.boundaryCollar Ω ε₀ :=
        EllipticPDE.mem_boundaryCollar_iff.mpr ⟨hxΩ, hlt⟩
      have hlb := hN₁ n ((le_max_left N₁ N₂).trans hn) (x₂ n)
        (subset_closure (EllipticPDE.boundaryCollar_mono hε₀_lt.le hcol))
      linarith [(abs_lt.mp (hlo₁_small (x₂ n) hcol)).1]
    · have hxfr : x₂ n ∈ frontier Ω := ⟨hx₁_cl (φ₂ n), by rwa [hΩ.isOpen.interior_eq]⟩
      dsimp [v₂] at hv0
      rw [(isDirichletSolution_iff.mp (hu (γ₂ n) (hγ₂_pos n))).2.2 (x₂ n) hxfr, zero_add] at hv0
      linarith [hN₂ n ((le_max_right N₁ N₂).trans hn)]
  have hx₀_mem : x₀ ∈ Ω := mem_domain_of_mem_closure_of_infDist_pos hΩ.isOpen hx₀_cl
    (hε₀_pos.trans_le (ge_of_tendsto
      ((EllipticPDE.continuous_infDist_frontier Ω).continuousAt.tendsto.comp hx₀_lim)
      (eventually_atTop.mpr ⟨max N₁ N₂, hx₂_dist_ge⟩)))
  -- Local equi-Lipschitz estimate on small balls inside `Ω`.
  have hloc_lip : ∀ y ∈ Ω, ∃ r > 0, ∃ L ≥ 0, ball y r ⊆ Ω ∧
      ∀ n, ∀ a ∈ ball y r, ∀ b ∈ ball y r, |v₂ n a - v₂ n b| ≤ L * ‖a - b‖ := fun y hy ↦ by
    obtain ⟨ρ, hρ, hBρ⟩ := Metric.isOpen_iff.mp hΩ.isOpen y hy
    set r : ℝ := ρ / 4
    have hr_pos : 0 < r := by positivity
    have hcb : closedBall y (2 * r) ⊆ Ω :=
      (closedBall_subset_ball (by dsimp [r]; linarith)).trans hBρ
    obtain ⟨Lf, hLf⟩ := hf_locLip (closedBall y (2 * r)) hcb (isCompact_closedBall y (2 * r))
    refine ⟨r / 2, half_pos hr_pos, localLipschitzEstConst r (B_hi + Bf') p (2 * Bf') (Lf : ℝ),
      (localLipschitzEstConst_pos hr_pos _ p _ Lf).le,
      (ball_subset_closedBall.trans (closedBall_subset_closedBall (by linarith))).trans hcb,
      fun n ↦ solution_local_equiLipschitz_ball iN hr_pos hp.1 (hγ₂_pos n).le
        (by positivity) Lf.coe_nonneg (by positivity)
        (fun x hx ↦ (abs_add_le _ _).trans (by
          rw [abs_of_nonneg (mul_nonneg (hγ₂_pos n).le (hm_props (γ₂ n) (hγ₂_pos n)).1)]
          linarith [hBf' x (hcb hx), hγm_le (γ₂ n) (hγ₂_pos n)]))
        (fun a ha b hb ↦ by
          rw [add_sub_add_right_eq_sub, ← Real.dist_eq, ← dist_eq_norm]
          exact hLf.dist_le_mul a ha b hb)
        ((hv₂_cont n).mono (hcb.trans subset_closure))
        (fun x hx ↦ by
          have hxcl : x ∈ closure Ω := subset_closure (hcb hx)
          rw [abs_of_nonneg (hv₂_nn n x hxcl)]
          have h1 : γ₂ n * u (γ₂ n) x ≤ B_hi := by
            have := hB_hi (hγ₂_pos n) (hu (γ₂ n) (hγ₂_pos n)) x hxcl
            nlinarith [hγ₂_pos n, hγ₂_le1 n]
          dsimp [v₂]; linarith [hγm_le (γ₂ n) (hγ₂_pos n)])
        ((hv₂_sol n).mono isOpen_ball (ball_subset_closedBall.trans hcb))⟩
  -- Pointwise boundedness on `Ω` via connectedness of `Ω` and `v₂ n (x₂ n) = 0`.
  let S : Set (Euc N) := {x ∈ Ω | ∃ B : ℝ, ∀ n, |v₂ n x| ≤ B}
  have hx₀_S : x₀ ∈ S := ⟨hx₀_mem, by
    obtain ⟨r₀, hr₀, L₀, hL₀_nn, _, hlip₀⟩ := hloc_lip x₀ hx₀_mem
    obtain ⟨N₃, hN₃⟩ := Metric.tendsto_atTop.mp hx₀_lim r₀ hr₀
    refine ⟨max (∑ k ∈ Finset.range (max N₂ N₃), |v₂ k x₀|) (L₀ * r₀), fun n ↦ ?_⟩
    by_cases hn : n < max N₂ N₃
    · exact (Finset.single_le_sum (f := fun k ↦ |v₂ k x₀|) (fun _ _ ↦ abs_nonneg _)
        (Finset.mem_range.mpr hn)).trans (le_max_left _ _)
    · push Not at hn
      have hx_in : x₂ n ∈ ball x₀ r₀ := hN₃ n ((le_max_right N₂ N₃).trans hn)
      have hlip := hlip₀ n x₀ (mem_ball_self hr₀) (x₂ n) hx_in
      rw [hv₂_x₂_zero n ((le_max_left N₂ N₃).trans hn), sub_zero] at hlip
      have hnorm : ‖x₀ - x₂ n‖ ≤ r₀ := by
        rw [← dist_eq_norm, dist_comm]; exact (mem_ball.mp hx_in).le
      exact (hlip.trans (mul_le_mul_of_nonneg_left hnorm hL₀_nn)).trans (le_max_right _ _)⟩
  have hlip_bd : ∀ {y a b : Euc N} {ry Ly B : ℝ}, 0 ≤ Ly →
      a ∈ ball y ry → b ∈ ball y ry →
      (∀ n, |v₂ n a - v₂ n b| ≤ Ly * ‖a - b‖) → (∀ n, |v₂ n b| ≤ B) →
      ∀ n, |v₂ n a| ≤ B + Ly * (2 * ry) := fun {y a b ry Ly B} hLy ha hb hlip hB n ↦ by
    have h1 := hlip n
    have h2 : ‖a - b‖ ≤ 2 * ry := by
      rw [← dist_eq_norm]
      have := dist_triangle a y b; rw [dist_comm y b] at this
      linarith [mem_ball.mp ha, mem_ball.mp hb]
    have h3 : |v₂ n a| ≤ |v₂ n b| + |v₂ n a - v₂ n b| := by
      simpa [add_sub_cancel] using abs_add_le (v₂ n b) (v₂ n a - v₂ n b)
    nlinarith [hB n]
  have hS_open : IsOpen S := Metric.isOpen_iff.mpr fun y ⟨hyΩ, By, hBy⟩ ↦ by
    obtain ⟨ry, hry, Ly, hLy_nn, hBsub, hlip⟩ := hloc_lip y hyΩ
    exact ⟨ry, hry, fun z hz ↦ ⟨hBsub hz, By + Ly * (2 * ry),
      hlip_bd hLy_nn hz (mem_ball_self hry) (fun n ↦ hlip n z hz y (mem_ball_self hry)) hBy⟩⟩
  have hSc_open : IsOpen (Ω \ S) := Metric.isOpen_iff.mpr fun y ⟨hyΩ, hyS⟩ ↦ by
    obtain ⟨ry, hry, Ly, hLy_nn, hBsub, hlip⟩ := hloc_lip y hyΩ
    exact ⟨ry, hry, fun z hz ↦ ⟨hBsub hz, fun ⟨_, Bz, hBz⟩ ↦ hyS ⟨hyΩ, Bz + Ly * (2 * ry),
      hlip_bd hLy_nn (mem_ball_self hry) hz (fun n ↦ hlip n y (mem_ball_self hry) z hz) hBz⟩⟩⟩
  have hΩ_sub_S : Ω ⊆ S := fun y hy ↦ by
    by_contra hyS
    obtain ⟨_, _, hzS, _, hznot⟩ := hΩ_conn.isPreconnected S (Ω \ S) hS_open hSc_open
      (fun x hx ↦ (em (x ∈ S)).imp_right fun h ↦ ⟨hx, h⟩)
      ⟨x₀, hx₀_mem, hx₀_S⟩ ⟨y, hy, hy, hyS⟩
    exact hznot hzS
  have hv₂_bdd_K : ∀ k : ℕ, ∃ B : ℝ, 0 ≤ B ∧ ∀ n, ∀ x ∈ compactExhaustion Ω k, |v₂ n x| ≤ B :=
    fun k ↦ by
    have hK_sub := compactExhaustion_subset hΩ.isOpen k
    have hball_bdd : ∀ y : compactExhaustion Ω k,
        ∃ r > 0, ∃ B : ℝ, 0 ≤ B ∧ ∀ n, ∀ z ∈ ball y.1 r, |v₂ n z| ≤ B := fun y ↦ by
      obtain ⟨_, By, hBy⟩ := hΩ_sub_S (hK_sub y.2)
      obtain ⟨ry, hry, Ly, hLy_nn, _, hlip⟩ := hloc_lip y.1 (hK_sub y.2)
      exact ⟨ry, hry, max (By + Ly * (2 * ry)) 0, le_max_right _ _, fun n z hz ↦
        (hlip_bd hLy_nn hz (mem_ball_self hry) (fun k ↦ hlip k z hz y.1 (mem_ball_self hry))
          hBy n).trans (le_max_left _ _)⟩
    choose r_y hr_y B_y hB_y_nn hB_y using hball_bdd
    obtain ⟨t, ht⟩ := (isCompact_compactExhaustion hΩ.isBounded k).elim_finite_subcover
      (fun y : compactExhaustion Ω k ↦ ball y.1 (r_y y)) (fun _ ↦ isOpen_ball)
      (fun x hx ↦ mem_iUnion.mpr ⟨⟨x, hx⟩, mem_ball_self (hr_y ⟨x, hx⟩)⟩)
    refine ⟨∑ y ∈ t, B_y y, Finset.sum_nonneg fun y _ ↦ hB_y_nn y, fun n x hx ↦ ?_⟩
    obtain ⟨y, hyt, hxy⟩ := mem_iUnion₂.mp (ht hx)
    exact (hB_y y n x hxy).trans (Finset.single_le_sum (fun z _ ↦ hB_y_nn z) hyt)
  have hv₂_equi : ∀ y ∈ Ω, ∀ η > 0, ∃ δ > 0,
      ∀ n, ∀ x ∈ Ω, dist x y < δ → |v₂ n x - v₂ n y| < η := fun y hy η hη ↦ by
    obtain ⟨ry, hry, Ly, hLy_nn, _, hlip⟩ := hloc_lip y hy
    refine ⟨min ry (η / (Ly + 1)), lt_min hry (div_pos hη (by linarith)), fun n x _ hdist ↦ ?_⟩
    have h1 := hlip n x (hdist.trans_le (min_le_left _ _)) y (mem_ball_self hry)
    have h2 : ‖x - y‖ < η / (Ly + 1) := by
      rw [← dist_eq_norm]; exact hdist.trans_le (min_le_right _ _)
    have h3 : (Ly + 1) * (η / (Ly + 1)) = η := mul_div_cancel₀ _ (by linarith)
    nlinarith [norm_nonneg (x - y), mul_lt_mul_of_pos_left h2 (by linarith : 0 < Ly + 1)]
  -- Diagonal subsequence `φ` with `v₂ (φ k) → v` locally uniformly on `Ω`.
  obtain ⟨φ, v, hφ, hv_loc⟩ := exists_subseq_tendstoLocallyUniformlyOn hN hΩ.isOpen hΩ.isBounded
    (fun n ↦ (hv₂_cont n).mono subset_closure) hv₂_bdd_K hv₂_equi
  let γ' : ℕ → ℝ := fun k ↦ γ₂ (φ k)
  let m' : ℕ → ℝ := fun k ↦ m₂ (φ k)
  let v' : ℕ → Euc N → ℝ := fun k ↦ v₂ (φ k)
  have hγ'_pos : ∀ k, 0 < γ' k := fun k ↦ hγ₂_pos (φ k)
  have hγ'_lim : Tendsto γ' atTop (𝓝 0) := hγ₂_lim.comp hφ.tendsto_atTop
  have hγm'_lim : Tendsto (fun k ↦ γ' k * m' k) atTop (𝓝 C) := hγm₂_lim.comp hφ.tendsto_atTop
  have hv_cont : ContinuousOn v Ω :=
    hv_loc.continuousOn (Frequently.of_forall fun k ↦ (hv₂_cont (φ k)).mono subset_closure)
  have hγu_loc : TendstoLocallyUniformlyOn (fun k x ↦ γ' k * u (γ' k) x) (fun _ ↦ -C) atTop Ω := by
    rw [tendstoLocallyUniformlyOn_iff_forall_isCompact hΩ.isOpen]; intro K hK_sub hK_comp
    obtain ⟨Bv, hBv⟩ := hK_comp.exists_bound_of_continuousOn (hv_cont.mono hK_sub)
    set Bv' : ℝ := max Bv 0 + 1
    have hBv'_pos : 0 < Bv' := by dsimp [Bv']; linarith [le_max_right Bv 0]
    obtain ⟨K₁, hK₁⟩ := eventually_atTop.mp (Metric.tendstoUniformlyOn_iff.mp
      ((tendstoLocallyUniformlyOn_iff_forall_isCompact hΩ.isOpen).mp hv_loc K hK_sub hK_comp)
      1 one_pos)
    rw [Metric.tendstoUniformlyOn_iff]; intro ε hε
    obtain ⟨K₂, hK₂⟩ := Metric.tendsto_atTop.mp hγ'_lim (ε / (2 * Bv')) (by positivity)
    obtain ⟨K₃, hK₃⟩ := Metric.tendsto_atTop.mp hγm'_lim (ε / 2) (half_pos hε)
    refine eventually_atTop.mpr ⟨max K₁ (max K₂ K₃), fun k hk x hx ↦ ?_⟩
    have hv'_le : |v' k x| ≤ Bv' := by
      have h1 := hK₁ k ((le_max_left _ _).trans hk) x hx; rw [Real.dist_eq] at h1
      have h2 : |v x| ≤ max Bv 0 :=
        (by simpa [Real.norm_eq_abs] using hBv x hx : |v x| ≤ Bv).trans (le_max_left _ _)
      have h3 := abs_sub (v x) (v x - v' k x); rw [sub_sub_cancel] at h3; dsimp [Bv']; linarith
    have hγ_lt : γ' k < ε / (2 * Bv') := by
      have h := hK₂ k ((le_max_left _ _).trans ((le_max_right _ _).trans hk))
      rwa [Real.dist_eq, sub_zero, abs_of_pos (hγ'_pos k)] at h
    have hγm_lt : |γ' k * m' k - C| < ε / 2 := by
      simpa [Real.dist_eq] using hK₃ k ((le_max_right _ _).trans ((le_max_right _ _).trans hk))
    rw [Real.dist_eq, show -C - γ' k * u (γ' k) x = -(γ' k * v' k x) + (γ' k * m' k - C) by
      dsimp [v', v₂, γ', m']; ring]
    have htri : |-(γ' k * v' k x) + (γ' k * m' k - C)| ≤ γ' k * |v' k x| + |γ' k * m' k - C| := by
      simpa [abs_neg, abs_mul, abs_of_pos (hγ'_pos k)] using
        abs_add_le (-(γ' k * v' k x)) (γ' k * m' k - C)
    have hmul : γ' k * |v' k x| ≤ γ' k * Bv' := by gcongr
    have hdiv : (ε / (2 * Bv')) * Bv' = ε / 2 := by field_simp [hBv'_pos.ne']
    linarith [mul_lt_mul_of_pos_right hγ_lt hBv'_pos]
  have hf_unif :
      TendstoUniformlyOn (fun k x ↦ f x + γ' k * m' k) (fun x ↦ f x + C) atTop Ω :=
    Metric.tendstoUniformlyOn_iff.mpr fun ε hε ↦ by
      obtain ⟨K, hK⟩ := Metric.tendsto_atTop.mp hγm'_lim ε hε
      refine eventually_atTop.mpr ⟨K, fun k hk x _ ↦ ?_⟩
      rw [Real.dist_eq, add_sub_add_left_eq_sub, abs_sub_comm]
      simpa [Real.dist_eq] using hK k hk
  have hv_pde : Viscosity.IsSolutionOn Ω (eigOp iN p 0 (fun x ↦ f x + C)) v :=
    (Viscosity.isSolutionOn_of_tendstoLocallyUniformlyOn_proper hΩ.isOpen
      (G := fun q X ↦ -eigVal iN X + ‖q‖ ^ p) (continuous_eigPrincipal iN hp0) hγ'_lim
      (hf_cont.add continuousOn_const) hf_unif.tendstoLocallyUniformlyOn
      (fun k ↦ (hv₂_cont (φ k)).mono subset_closure) hv_loc
      (fun k ↦ (hv₂_sol (φ k)).congr (fun _ _ _ _ _ ↦ by dsimp [γ', m']; simp [eigOp_apply])
        fun _ _ ↦ rfl)).congr (fun _ _ _ _ _ ↦ by simp [eigOp_apply]) fun _ _ ↦ rfl
  have hv_blow : TendsToInfinityOnBoundary Ω v := tendsToInfinityOnBoundary_iff.mpr fun M ↦ by
    obtain ⟨ε, hε, u_lo, hlo_cont, hlo_fr, N_M, hN_M⟩ :=
      hcollar_lb (max M M₀ + 1) (by linarith [le_max_right M M₀])
    obtain ⟨δ, hδ_pos, hδ_lt, hlo_small⟩ :=
      exists_collar_small_of_zero_on_frontier hN hΩ.isOpen hΩ.isBounded hε one_pos hlo_cont hlo_fr
    refine ⟨δ, hδ_pos, fun x hxΩ hdx ↦ ?_⟩
    have hx_col : x ∈ EllipticPDE.boundaryCollar Ω δ :=
      EllipticPDE.mem_boundaryCollar_iff.mpr ⟨hxΩ, hdx⟩
    have hv_ge : u_lo x + (max M M₀ + 1) ≤ v x := ge_of_tendsto (hv_loc.tendsto_at hxΩ)
      (eventually_atTop.mpr ⟨N_M, fun k hk ↦ hN_M (φ k) (hk.trans (hφ.id_le k)) x
        (subset_closure (EllipticPDE.boundaryCollar_mono hδ_lt.le hx_col))⟩)
    linarith [(abs_lt.mp (hlo_small x hx_col)).1, le_max_left M M₀]
  have hv_x₀ : v x₀ = 0 := by
    obtain ⟨r₀, hr₀, hB₀⟩ := Metric.isOpen_iff.mp hΩ.isOpen x₀ hx₀_mem
    have hcb : closedBall x₀ (r₀ / 2) ⊆ Ω := (closedBall_subset_ball (half_lt_self hr₀)).trans hB₀
    have hunif0 := (tendstoLocallyUniformlyOn_iff_forall_isCompact hΩ.isOpen).mp hv_loc _ hcb
      (isCompact_closedBall x₀ (r₀ / 2))
    refine tendsto_nhds_unique (Metric.tendsto_atTop.mpr fun ε hε ↦ ?_)
      (tendsto_const_nhds.congr' (eventually_atTop.mpr
        ⟨N₂, fun k hk ↦ (hv₂_x₂_zero (φ k) (hk.trans (hφ.id_le k))).symm⟩))
    obtain ⟨K₁, hK₁⟩ :=
      eventually_atTop.mp (Metric.tendstoUniformlyOn_iff.mp hunif0 (ε / 2) (half_pos hε))
    obtain ⟨δc, hδc, hc⟩ :=
      Metric.continuousWithinAt_iff.mp (hv_cont x₀ hx₀_mem) (ε / 2) (half_pos hε)
    obtain ⟨K₂, hK₂⟩ := Metric.tendsto_atTop.mp (hx₀_lim.comp hφ.tendsto_atTop)
      (min (r₀ / 2) δc) (lt_min (half_pos hr₀) hδc)
    refine ⟨max K₁ K₂, fun k hk ↦ ?_⟩
    have hdist := hK₂ k ((le_max_right _ _).trans hk)
    have hmem : x₂ (φ k) ∈ closedBall x₀ (r₀ / 2) :=
      mem_closedBall.mpr (hdist.le.trans (min_le_left _ _))
    have h1 := hK₁ k ((le_max_left _ _).trans hk) _ hmem
    have h2 := hc (hcb hmem) (hdist.trans_le (min_le_right _ _))
    have htri := dist_triangle (v₂ (φ k) (x₂ (φ k))) (v (x₂ (φ k))) (v x₀)
    rw [dist_comm (v₂ (φ k) (x₂ (φ k))) (v (x₂ (φ k)))] at htri; linarith
  exact ⟨hpart_a, γ', C, v, hγ'_pos, hγ'_lim, hC_mem.1, hγu_loc, hv_loc,
    isBlowUpSolution_iff.mpr ⟨hv_cont, hv_pde, hv_blow⟩,
    fun x hx ↦ ge_of_tendsto (hv_loc.tendsto_at hx)
      (Eventually.of_forall fun k ↦ hv₂_nn (φ k) x (subset_closure hx)),
    ⟨x₀, hx₀_mem, hv_x₀⟩⟩

end UnboundedRegime

/-! ### Section 3: Finiteness and Basic Bounds for $\mu_N^*(\Omega, f)$ -/

section ErgodicThresholdBounds

/-- Finiteness of the ergodic threshold: on a nonempty open set $\Omega \subseteq \mathbb{R}^N$
($N \ge 1$), for $p \in (1, 2]$ and bounded $f$ on $\Omega$, the admissible set defining
`ergodicThreshold iN p Ω f` is nonempty and bounded below, so $\mu_N^*(\Omega, f)$ is a true
finite infimum. -/
theorem ergodicThreshold_bddBelow_and_nonempty {N : ℕ} (hN : 0 < N)
    {Ω : Set (EuclideanSpace ℝ (Fin N))} (hΩ_open : IsOpen Ω) (hΩ_ne : Ω.Nonempty)
    {p : ℝ} (hp : p ∈ Set.Ioc 1 2) {f : EuclideanSpace ℝ (Fin N) → ℝ}
    (hf_bdd : ∃ Bf : ℝ, ∀ x ∈ Ω, |f x| ≤ Bf) :
    {μ : ℝ | ∃ φ : EuclideanSpace ℝ (Fin N) → ℝ,
      ContinuousOn φ (closure Ω) ∧
        Viscosity.IsSubsolutionOn Ω
          (eigOp ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩ p 0 (fun x ↦ f x + μ)) φ}.Nonempty ∧
    BddBelow {μ : ℝ | ∃ φ : EuclideanSpace ℝ (Fin N) → ℝ,
      ContinuousOn φ (closure Ω) ∧
        Viscosity.IsSubsolutionOn Ω
          (eigOp ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩ p 0 (fun x ↦ f x + μ)) φ} := by
  set iN : Fin N := ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩
  obtain ⟨Bf, hBf⟩ := hf_bdd
  refine ⟨⟨Bf, fun _ ↦ 0, continuousOn_const,
    isSubsolutionOn_const_eigOp hΩ_open iN (zero_lt_one.trans hp.1) fun x hx ↦ by
      rw [zero_mul]; linarith [(abs_le.mp (hBf x hx)).1]⟩, ?_⟩
  obtain ⟨x_r, hxr⟩ := hΩ_ne
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hΩ_open x_r hxr
  exact ⟨-Bf - topBallErgodicConst p r, fun μ ⟨φ, hφ_cont, hφ_sub⟩ ↦
    ergodicThreshold_mem_ge_of_ball_subset hN hp hr hball
      (fun x hx ↦ (abs_le.mp (hBf x (hball hx))).2) hφ_cont hφ_sub⟩

/-- Classical upper bound for the ergodic threshold: for any $\psi \in C^2(\Omega) \cap
C(\overline\Omega)$ such that $-\lambda_N(D^2 \psi) + |D\psi|^p - f$ is bounded above on $\Omega$,
$\mu_N^*(\Omega, f) \le \sup_{x \in \Omega} (-\lambda_N(D^2 \psi(x)) + |D\psi(x)|^p - f(x))$. -/
theorem ergodicThreshold_le_of_contDiffOn {N : ℕ} (hN : 0 < N)
    {Ω : Set (EuclideanSpace ℝ (Fin N))} (hΩ_open : IsOpen Ω) (hΩ_ne : Ω.Nonempty)
    {p : ℝ} (hp : p ∈ Set.Ioc 1 2) {f ψ : EuclideanSpace ℝ (Fin N) → ℝ}
    (hf_bdd : ∃ Bf : ℝ, ∀ x ∈ Ω, |f x| ≤ Bf)
    (hψ_cd2 : ContDiffOn ℝ 2 ψ Ω) (hψ_cont : ContinuousOn ψ (closure Ω))
    (hψ_bdd : BddAbove
      ((fun x ↦ -eigVal ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩ (TauCeti.hessianOperator ψ x) +
        ‖∇ ψ x‖ ^ p - f x) '' Ω)) :
    ergodicThreshold ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩ p Ω f ≤
      sSup ((fun x ↦ -eigVal ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩ (TauCeti.hessianOperator ψ x) +
        ‖∇ ψ x‖ ^ p - f x) '' Ω) := by
  set iN : Fin N := ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩
  set M : ℝ := sSup ((fun x ↦ -eigVal iN (TauCeti.hessianOperator ψ x) + ‖∇ ψ x‖ ^ p - f x) '' Ω)
  have hsub : Viscosity.IsSubsolutionOn Ω (eigOp iN p 0 (fun x ↦ f x + M)) ψ :=
    (Viscosity.isSubsolutionOn_iff_classical hΩ_open hψ_cd2
      (isDegenerateElliptic_eigOp iN p 0 _)).mpr fun x hx ↦ by
        simp only [eigOp_apply, zero_mul, add_zero]
        linarith [le_csSup hψ_bdd (mem_image_of_mem _ hx)]
  rw [ergodicThreshold_def]
  exact csInf_le (ergodicThreshold_bddBelow_and_nonempty hN hΩ_open hΩ_ne hp hf_bdd).2
    ⟨ψ, hψ_cont, hsub⟩

/-- Inner-ball lower bound for the ergodic threshold: if $B_r(x_r) \subseteq \Omega$ ($r > 0$) and
$f \le M_f$ on $B_r(x_r)$ with $f$ bounded on $\Omega$, then
$-M_f - \left(\frac{1}{r}\int_0^\infty \frac{dt}{1 + t^p}\right)^{p/(p-1)} \le \mu_N^*(\Omega, f)$.
-/
theorem ergodicThreshold_ge_of_ball_subset {N : ℕ} (hN : 0 < N)
    {Ω : Set (EuclideanSpace ℝ (Fin N))} (hΩ_open : IsOpen Ω)
    {p r Mf : ℝ} (hp : p ∈ Set.Ioc 1 2) (hr : 0 < r)
    {x_r : EuclideanSpace ℝ (Fin N)} (hball : ball x_r r ⊆ Ω)
    {f : EuclideanSpace ℝ (Fin N) → ℝ} (hf_bdd : ∃ Bf : ℝ, ∀ x ∈ Ω, |f x| ≤ Bf)
    (hf_ub : ∀ x ∈ ball x_r r, f x ≤ Mf) :
    -Mf - topBallErgodicConst p r ≤
      ergodicThreshold ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩ p Ω f := by
  rw [ergodicThreshold_def]
  exact le_csInf (ergodicThreshold_bddBelow_and_nonempty hN hΩ_open
    ⟨x_r, hball (mem_ball_self hr)⟩ hp hf_bdd).1 fun _ ⟨_, hφ_cont, hφ_sub⟩ ↦
      ergodicThreshold_mem_ge_of_ball_subset hN hp hr hball hf_ub hφ_cont hφ_sub

end ErgodicThresholdBounds

/-! ### Section 4: Existence, Uniqueness, Characterization, and Ball Bounds -/

section ErgodicConstant

private lemma exists_nonneg_ergodic_pair_of_lt_threshold {N : ℕ} (hN : 0 < N)
    {Ω : Set (Euc N)} (hΩ : EllipticPDE.IsC2Domain hN Ω) (hΩ_conn : IsConnected Ω)
    {p μ : ℝ} (hp : p ∈ Set.Ioc 1 2) {f : Euc N → ℝ}
    (hf_locLip : ∀ K ⊆ Ω, IsCompact K → ∃ L : ℝ≥0, LipschitzOnWith L f K)
    (hf_bdd : ∃ Bf : ℝ, ∀ x ∈ Ω, |f x| ≤ Bf)
    (hμ : μ < ergodicThreshold ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩ p Ω f) :
    ∃ (C' : ℝ) (v : Euc N → ℝ), 0 ≤ C' ∧
      IsBlowUpSolution Ω ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩ p 0 (fun x ↦ f x + (μ + C')) v := by
  set iN : Fin N := ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩
  have hno : ¬ ∃ u₀, IsDirichletSolution Ω iN p 0 (fun x ↦ f x + μ) u₀ := by
    rintro ⟨u₀, hu₀⟩
    obtain ⟨hu₀_cont, hu₀_sol, _⟩ := isDirichletSolution_iff.mp hu₀
    have hle : ergodicThreshold iN p Ω f ≤ μ := by
      rw [ergodicThreshold_def]
      exact csInf_le (ergodicThreshold_bddBelow_and_nonempty hN hΩ.isOpen hΩ.nonempty hp hf_bdd).2
        ⟨u₀, hu₀_cont, hu₀_sol.1⟩
    linarith
  have hfμ_locLip : ∀ K ⊆ Ω, IsCompact K → ∃ L : ℝ≥0, LipschitzOnWith L (fun x ↦ f x + μ) K :=
    fun K hK_sub hK_comp ↦ by
      obtain ⟨L, hL⟩ := hf_locLip K hK_sub hK_comp
      exact ⟨L, fun x hx y hy ↦ by simpa [edist_dist, Real.dist_eq] using hL hx hy⟩
  obtain ⟨Bf, hBf⟩ := hf_bdd
  have hfμ_bdd : ∃ Bfμ : ℝ, ∀ x ∈ Ω, |f x + μ| ≤ Bfμ :=
    ⟨Bf + |μ|, fun x hx ↦ (abs_add_le (f x) μ).trans (by linarith [hBf x hx])⟩
  have hfμ_cont := continuousOn_of_locallyLipschitz hΩ.isOpen hfμ_locLip
  have hex : ∀ γ : ℝ, 0 < γ → ∃ u : Euc N → ℝ,
      IsDirichletSolution Ω iN p γ (fun x ↦ f x + μ) u := fun γ hγ ↦
    let ⟨u, hu, _⟩ := existsUnique_dirichlet_lambdaN_damped hN hΩ hp hγ hfμ_cont hfμ_bdd; ⟨u, hu⟩
  let u : ℝ → Euc N → ℝ := fun γ ↦ if hγ : 0 < γ then Classical.choose (hex γ hγ) else fun _ ↦ 0
  have hu : ∀ γ > 0, IsDirichletSolution Ω iN p γ (fun x ↦ f x + μ) (u γ) := fun γ hγ ↦ by
    simp only [u, hγ, ↓reduceDIte]; exact Classical.choose_spec (hex γ hγ)
  obtain ⟨_, _, C', v, _, _, hC'_nn, _, _, hv_blow, _, _⟩ :=
    ergodic_dichotomy_unbounded hN hΩ hΩ_conn hp hfμ_locLip hfμ_bdd hno hu
  exact ⟨C', v, hC'_nn, by
    rwa [show (fun x ↦ f x + μ + C') = (fun x ↦ f x + (μ + C')) from funext fun _ ↦ add_assoc ..]
      at hv_blow⟩

/-- Existence of an ergodic blow-up pair: on a bounded connected $C^2$ domain
$\Omega \subseteq \mathbb{R}^N$ ($N \ge 1$), for $p \in (1, 2]$ and
$f \in \mathrm{Lip}_{\mathrm{loc}}(\Omega) \cap L^\infty(\Omega)$, there exists a pair $(C, v)$
solving $-\lambda_N(D^2 v) + |Dv|^p = f(x) + C$ in $\Omega$, $v = +\infty$ on $\partial\Omega$. -/
theorem exists_ergodic_pair {N : ℕ} (hN : 0 < N)
    {Ω : Set (EuclideanSpace ℝ (Fin N))} (hΩ : EllipticPDE.IsC2Domain hN Ω)
    (hΩ_conn : IsConnected Ω)
    {p : ℝ} (hp : p ∈ Set.Ioc 1 2) {f : EuclideanSpace ℝ (Fin N) → ℝ}
    (hf_locLip : ∀ K ⊆ Ω, IsCompact K → ∃ L : ℝ≥0, LipschitzOnWith L f K)
    (hf_bdd : ∃ Bf : ℝ, ∀ x ∈ Ω, |f x| ≤ Bf) :
    ∃ (C : ℝ) (v : EuclideanSpace ℝ (Fin N) → ℝ),
      IsBlowUpSolution Ω ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩ p 0 (fun x ↦ f x + C) v := by
  set iN : Fin N := ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩
  obtain ⟨C', v, _, hv⟩ := exists_nonneg_ergodic_pair_of_lt_threshold hN hΩ hΩ_conn hp hf_locLip
    hf_bdd (sub_one_lt (ergodicThreshold iN p Ω f))
  exact ⟨ergodicThreshold iN p Ω f - 1 + C', v, hv⟩

/-- Uniqueness of the ergodic constant: on a bounded $C^2$ domain $\Omega \subseteq \mathbb{R}^N$
($N \ge 1$), for $p \in (1, 2]$ and $f \in C(\Omega) \cap L^\infty(\Omega)$, the ergodic constant
$C$ admitting a boundary blow-up solution to $-\lambda_N(D^2 u) + |Du|^p = f(x) + C$ in $\Omega$,
$u = +\infty$ on $\partial\Omega$ is unique. -/
theorem unique_ergodic_const {N : ℕ} (hN : 0 < N)
    {Ω : Set (EuclideanSpace ℝ (Fin N))} (hΩ : EllipticPDE.IsC2Domain hN Ω)
    {p C₁ C₂ : ℝ} (hp : p ∈ Set.Ioc 1 2) {f u₁ u₂ : EuclideanSpace ℝ (Fin N) → ℝ}
    (hf_cont : ContinuousOn f Ω) (hf_bdd : ∃ Bf : ℝ, ∀ x ∈ Ω, |f x| ≤ Bf)
    (hu₁ : IsBlowUpSolution Ω ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩ p 0 (fun x ↦ f x + C₁) u₁)
    (hu₂ : IsBlowUpSolution Ω ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩ p 0 (fun x ↦ f x + C₂) u₂) :
    C₁ = C₂ := by
  set iN : Fin N := ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩
  have hp0 : 0 < p := zero_lt_one.trans hp.1
  obtain ⟨Bf, hBf⟩ := hf_bdd; set Bf' : ℝ := max Bf 0
  have hle_aux : ∀ {A₁ A₂ : ℝ} {w₁ w₂ : Euc N → ℝ},
      IsBlowUpSolution Ω iN p 0 (fun x ↦ f x + A₁) w₁ →
      IsBlowUpSolution Ω iN p 0 (fun x ↦ f x + A₂) w₂ → A₁ ≤ A₂ := fun {A₁ A₂ w₁ w₂} hw₁ hw₂ ↦ by
    by_contra! hlt
    have hgb : ∀ A : ℝ, Bornology.IsBounded ((fun x ↦ f x + A) '' Ω) := fun A ↦
      (Metric.isBounded_iff_subset_closedBall (0 : ℝ)).mpr ⟨Bf' + |A|, by
        rintro _ ⟨x, hx, rfl⟩; rw [mem_closedBall_zero_iff, Real.norm_eq_abs]
        exact (abs_add_le (f x) A).trans (by linarith [(hBf x hx).trans (le_max_left Bf 0)])⟩
    have hratio := blowUp_solutions_tendsto_ratio_one_of_bounded hN hΩ hp.1 hp.2 le_rfl le_rfl
      (hgb A₂) (hgb A₁) hw₂ hw₁
    have hw₁_atTop : Tendsto w₁ (boundaryFilter Ω) atTop :=
      (tendsToInfinityOnBoundary_iff_tendsto_boundaryFilter (hN := hN) hΩ.isOpen hΩ.isBounded).mp
        (isBlowUpSolution_iff.mp hw₁).2.2
    set D : ℝ := max (Bf' - A₂) 0 + 1
    have hD_pos : 0 < D := by dsimp [D]; linarith [le_max_right (Bf' - A₂) 0]
    set δθ : ℝ := min (1 / 2) ((A₁ - A₂) / (2 * D))
    have hδθ_pos : 0 < δθ := lt_min (by norm_num) (div_pos (sub_pos.mpr hlt) (by positivity))
    set θ : ℝ := 1 - δθ
    have hθ_pos : 0 < θ := by dsimp [θ]; linarith [min_le_left (1 / 2) ((A₁ - A₂) / (2 * D))]
    have hθ_lt1 : θ < 1 := by dsimp [θ]; linarith
    have hθ_ineq : (1 - θ) * Bf' + θ * A₂ - A₁ ≤ -(A₁ - A₂) / 2 := by
      have h1 : 1 - θ = δθ := by dsimp [θ]; ring
      have h2 : δθ * D ≤ (A₁ - A₂) / 2 := by
        have hm := mul_le_mul_of_nonneg_right (min_le_right (1 / 2) ((A₁ - A₂) / (2 * D))) hD_pos.le
        have heq : (A₁ - A₂) / (2 * D) * D = (A₁ - A₂) / 2 := by field_simp [hD_pos.ne']
        linarith
      have h3 : δθ * (Bf' - A₂) ≤ δθ * D :=
        mul_le_mul_of_nonneg_left ((le_max_left _ _).trans (by dsimp [D]; linarith)) hδθ_pos.le
      nlinarith
    obtain ⟨x₀, hx₀⟩ := hΩ.nonempty
    set K : ℝ := w₁ x₀ - θ * w₂ x₀ + 1
    let v : Euc N → ℝ := fun x ↦ θ * w₂ x + K
    set η : ℝ := (A₁ - A₂) / 2
    have hv_sub : Viscosity.IsSubsolutionOn Ω (eigOp iN p 0 (fun x ↦ (f x + A₁) - η)) v := by
      have hmul := (Viscosity.isSubsolutionOn_const_mul hθ_pos).mpr
        (isBlowUpSolution_iff.mp hw₂).2.1.1
      refine isSubsolutionOn_add_const_zero iN K fun x hx φ hφ ht ↦ ?_
      have hres := hmul x hx φ hφ ht
      simp only [eigOp_apply, zero_mul, add_zero] at hres ⊢
      rw [eigVal_def, Viscosity.orderedEig_smul_nonneg _ iN (inv_nonneg.mpr hθ_pos.le),
        ← eigVal_def, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hθ_pos),
        Real.mul_rpow (inv_nonneg.mpr hθ_pos.le) (norm_nonneg _)] at hres
      have hres_mul := mul_nonpos_of_nonneg_of_nonpos hθ_pos.le hres
      have hθ_inv_mul : θ * (θ⁻¹ * eigVal iN (TauCeti.hessianOperator φ x)) =
          eigVal iN (TauCeti.hessianOperator φ x) := by
        rw [← mul_assoc, mul_inv_cancel₀ hθ_pos.ne', one_mul]
      have hθ_pow_ge : 1 ≤ θ * θ⁻¹ ^ p := by
        rw [Real.inv_rpow hθ_pos.le, ← Real.rpow_neg hθ_pos.le,
          show θ * θ ^ (-p) = θ ^ (1 - p) by
            rw [sub_eq_add_neg, Real.rpow_add hθ_pos, Real.rpow_one]]
        exact Real.one_le_rpow_of_pos_of_le_one_of_nonpos hθ_pos hθ_lt1.le (by linarith [hp.1])
      have hgrad_le : ‖∇ φ x‖ ^ p ≤ θ * (θ⁻¹ ^ p * ‖∇ φ x‖ ^ p) := by
        rw [← mul_assoc]; exact le_mul_of_one_le_left (Real.rpow_nonneg (norm_nonneg _) p) hθ_pow_ge
      have hfx_ge : -Bf' ≤ f x := (abs_le.mp ((hBf x hx).trans (le_max_left Bf 0))).1
      have hfx_mul : -(1 - θ) * f x ≤ (1 - θ) * Bf' := by nlinarith [hθ_lt1, hfx_ge]
      dsimp [η]; linarith [hres_mul, hθ_inv_mul]
    have hev_le : ∀ᶠ x in boundaryFilter Ω, v x ≤ w₁ x := by
      have hgt1 : 1 < (1 + θ) / (2 * θ) := by rw [one_lt_div (by positivity)]; linarith
      filter_upwards [hratio.eventually (Iio_mem_nhds hgt1),
        hw₁_atTop.eventually_gt_atTop (max 1 (2 * |K| / (1 - θ)))] with x hrat hw1
      have hw1_pos : 0 < w₁ x := lt_of_lt_of_le one_pos ((le_max_left _ _).trans hw1.le)
      have hθw2 : θ * w₂ x ≤ (1 + θ) / 2 * w₁ x := by
        have := mul_lt_mul_of_pos_left ((div_lt_iff₀ hw1_pos).mp hrat) hθ_pos
        have heq : θ * ((1 + θ) / (2 * θ) * w₁ x) = (1 + θ) / 2 * w₁ x := by
          field_simp [hθ_pos.ne']
        linarith
      have hK_le : K ≤ (1 - θ) / 2 * w₁ x := by
        have := (div_lt_iff₀ (by linarith : 0 < 1 - θ)).mp (lt_of_le_of_lt (le_max_right _ _) hw1)
        linarith [le_abs_self K]
      dsimp [v]; linarith
    obtain ⟨δ, hδ_pos, hδ_le⟩ :=
      (eventually_boundaryFilter_iff (hN := hN) hΩ.isOpen hΩ.isBounded).mp hev_le
    obtain ⟨Ω', hΩ'_open, hΩ'_bdd, hΩ'_sub, hΩ'_cl_sub, hx₀_cl', hfr'⟩ :=
      interior_sublevel_props hN hΩ.isOpen hΩ.isBounded hx₀ hδ_pos
    have hcmp := comparison_eigOp_strict hΩ'_open hΩ'_bdd iN hp0 (half_pos (sub_pos.mpr hlt))
      ((hf_cont.add continuousOn_const).mono hΩ'_sub)
      ((continuousOn_const.mul ((isBlowUpSolution_iff.mp hw₂).1.mono hΩ'_cl_sub)).add
        continuousOn_const).upperSemicontinuousOn
      ((isBlowUpSolution_iff.mp hw₁).1.mono hΩ'_cl_sub).lowerSemicontinuousOn
      (hv_sub.mono hΩ'_open hΩ'_sub) ((isBlowUpSolution_iff.mp hw₁).2.1.2.mono hΩ'_open hΩ'_sub)
      fun x hx ↦ hδ_le x (hfr' x hx).1 (hfr' x hx).2
    have hcontra := hcmp x₀ hx₀_cl'; dsimp [v, K] at hcontra; linarith
  exact le_antisymm (hle_aux hu₁ hu₂) (hle_aux hu₂ hu₁)

/-- Variational characterization of the ergodic constant: on a bounded connected $C^2$ domain
$\Omega \subseteq \mathbb{R}^N$ ($N \ge 1$), for $p \in (1, 2]$ and
$f \in \mathrm{Lip}_{\mathrm{loc}}(\Omega) \cap L^\infty(\Omega)$, any ergodic constant $C$
admitting a boundary blow-up solution to $-\lambda_N(D^2 u) + |Du|^p = f(x) + C$ in $\Omega$,
$u = +\infty$ on $\partial\Omega$ equals the variational threshold $\mu_N^*(\Omega, f)$. -/
theorem ergodic_const_eq_ergodicThreshold {N : ℕ} (hN : 0 < N)
    {Ω : Set (EuclideanSpace ℝ (Fin N))} (hΩ : EllipticPDE.IsC2Domain hN Ω)
    (hΩ_conn : IsConnected Ω)
    {p C : ℝ} (hp : p ∈ Set.Ioc 1 2) {f u : EuclideanSpace ℝ (Fin N) → ℝ}
    (hf_locLip : ∀ K ⊆ Ω, IsCompact K → ∃ L : ℝ≥0, LipschitzOnWith L f K)
    (hf_bdd : ∃ Bf : ℝ, ∀ x ∈ Ω, |f x| ≤ Bf)
    (hu : IsBlowUpSolution Ω ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩ p 0 (fun x ↦ f x + C) u) :
    C = ergodicThreshold ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩ p Ω f := by
  set iN : Fin N := ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩
  have hf_cont : ContinuousOn f Ω := continuousOn_of_locallyLipschitz hΩ.isOpen hf_locLip
  have hle : C ≤ ergodicThreshold iN p Ω f := by
    rw [ergodicThreshold_def]
    refine le_csInf (ergodicThreshold_bddBelow_and_nonempty hN hΩ.isOpen hΩ.nonempty hp hf_bdd).1 ?_
    rintro μ ⟨φ, hφ_cont, hφ_sub⟩
    by_contra! hlt
    obtain ⟨Bφ, hBφ⟩ := hΩ.isCompact_closure.exists_bound_of_continuousOn hφ_cont
    obtain ⟨x₀, hx₀⟩ := hΩ.nonempty
    obtain ⟨δ, hδ_pos, hδ_u⟩ :=
      (tendsToInfinityOnBoundary_iff.mp (isBlowUpSolution_iff.mp hu).2.2) (Bφ - (φ x₀ - u x₀) + 1)
    obtain ⟨Ω', hΩ'_open, hΩ'_bdd, hΩ'_sub, hΩ'_cl_sub, hx₀_cl', hfr'⟩ :=
      interior_sublevel_props hN hΩ.isOpen hΩ.isBounded hx₀ hδ_pos
    set shift : ℝ := -(φ x₀ - u x₀ - 1)
    let φShift : Euc N → ℝ := fun x ↦ φ x + shift
    have hφS_sub : Viscosity.IsSubsolutionOn Ω' (eigOp iN p 0 (fun x ↦ (f x + C) - (C - μ)))
        φShift := (isSubsolutionOn_add_const_zero iN shift (hφ_sub.mono hΩ'_open hΩ'_sub)).congr
          (fun _ _ _ _ _ ↦ by simp only [eigOp_apply]; ring) fun _ _ ↦ rfl
    have hcmp := comparison_eigOp_strict hΩ'_open hΩ'_bdd iN (zero_lt_one.trans hp.1)
      (sub_pos.mpr hlt) ((hf_cont.add continuousOn_const).mono hΩ'_sub)
      (((hφ_cont.mono (hΩ'_cl_sub.trans subset_closure)).add
        continuousOn_const).upperSemicontinuousOn)
      ((isBlowUpSolution_iff.mp hu).1.mono hΩ'_cl_sub).lowerSemicontinuousOn
      hφS_sub ((isBlowUpSolution_iff.mp hu).2.1.2.mono hΩ'_open hΩ'_sub) fun x hx ↦ by
        have hφ_le : φ x ≤ Bφ := (le_abs_self _).trans
          (by simpa [Real.norm_eq_abs] using hBφ x (subset_closure (hfr' x hx).1))
        dsimp [φShift, shift]; linarith [hδ_u x (hfr' x hx).1 (hfr' x hx).2]
    have hcontra := hcmp x₀ hx₀_cl'; dsimp [φShift, shift] at hcontra; linarith
  have hge : ergodicThreshold iN p Ω f ≤ C := by
    by_contra! hlt
    obtain ⟨C', v, hC'_nn, hv_blow⟩ := exists_nonneg_ergodic_pair_of_lt_threshold hN hΩ hΩ_conn hp
      hf_locLip hf_bdd (show (C + ergodicThreshold iN p Ω f) / 2 < ergodicThreshold iN p Ω f by
        linarith)
    have := unique_ergodic_const hN hΩ hp hf_cont hf_bdd hu hv_blow; linarith
  exact le_antisymm hle hge

/-- Inner and outer ball bounds for the ergodic threshold: if
$B_r(x_r) \subseteq \Omega \subseteq B_R(x_R)$ for $r, R > 0$ and $f$ is bounded on $\Omega$, then
$-\sup_{B_r(x_r)} f - C_r \le \mu_N^*(\Omega, f) \le -\inf_\Omega f - C_R$, where
$C_\rho = \left(\frac{1}{\rho}\int_0^\infty \frac{dt}{1 + t^p}\right)^{p/(p-1)}$. -/
theorem ergodicThreshold_bounds_of_balls {N : ℕ} (hN : 0 < N)
    {Ω : Set (EuclideanSpace ℝ (Fin N))} (hΩ_open : IsOpen Ω)
    {p r R : ℝ} (hp : p ∈ Set.Ioc 1 2) (hr : 0 < r) (hR : 0 < R)
    {x_r x_R : EuclideanSpace ℝ (Fin N)}
    (hball_in : ball x_r r ⊆ Ω) (hball_out : Ω ⊆ ball x_R R)
    {f : EuclideanSpace ℝ (Fin N) → ℝ} (hf_bdd : ∃ Bf : ℝ, ∀ x ∈ Ω, |f x| ≤ Bf) :
    -sSup (f '' ball x_r r) - topBallErgodicConst p r ≤
      ergodicThreshold ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩ p Ω f ∧
    ergodicThreshold ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩ p Ω f ≤
      -sInf (f '' Ω) - topBallErgodicConst p R := by
  set iN : Fin N := ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩
  obtain ⟨Bf, hBf⟩ := hf_bdd
  have hΩ_ne : Ω.Nonempty := ⟨x_r, hball_in (mem_ball_self hr)⟩
  refine ⟨ergodicThreshold_ge_of_ball_subset hN hΩ_open hp hr hball_in ⟨Bf, hBf⟩ fun x hx ↦
      le_csSup ⟨Bf, by rintro _ ⟨y, hy, rfl⟩; exact (abs_le.mp (hBf y (hball_in hy))).2⟩
        (mem_image_of_mem f hx), ?_⟩
  obtain ⟨u_R, _, _, _, hu_R⟩ := exists_radial_blowUp_lambdaN_ball_center hN x_R hp hR
  have hball_eq : -topBallErgodicConst p R = ergodicThreshold iN p (ball x_R R) (fun _ ↦ 0) :=
    ergodic_const_eq_ergodicThreshold hN (EllipticPDE.isC2Domain_ball hN x_R hR)
      ((convex_ball x_R R).isConnected (nonempty_ball.mpr hR)) hp
      (fun K _ _ ↦ ⟨0, fun _ _ _ _ ↦ by simp⟩) ⟨0, fun _ _ ↦ by simp⟩
      (by simpa only [zero_add] using hu_R)
  have hS_ball_ne := (ergodicThreshold_bddBelow_and_nonempty
    (Ω := ball x_R R) (f := fun _ : Euc N ↦ (0 : ℝ)) hN
    isOpen_ball (nonempty_ball.mpr hR) hp ⟨0, fun _ _ ↦ by simp⟩).1
  have hS_Ω_bdd := (ergodicThreshold_bddBelow_and_nonempty hN hΩ_open hΩ_ne hp ⟨Bf, hBf⟩).2
  have hf_bdd_below : BddBelow (f '' Ω) :=
    ⟨-Bf, by rintro _ ⟨x, hx, rfl⟩; exact (abs_le.mp (hBf x hx)).1⟩
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  have hlt : ergodicThreshold iN p (ball x_R R) (fun _ ↦ 0) < -topBallErgodicConst p R + ε := by
    linarith
  rw [ergodicThreshold_def] at hlt
  obtain ⟨μ', ⟨φ, hφ_cont, hφ_sub⟩, hμ'_lt⟩ := exists_lt_of_csInf_lt hS_ball_ne hlt
  have hφ_sub_Ω : Viscosity.IsSubsolutionOn Ω
      (eigOp iN p 0 (fun x ↦ f x + (-sInf (f '' Ω) + (-topBallErgodicConst p R + ε)))) φ :=
    (hφ_sub.mono hΩ_open hball_out).mono_op fun x hx _ _ _ ↦ by
      simp only [eigOp_apply, zero_mul, add_zero]
      linarith [csInf_le hf_bdd_below (mem_image_of_mem f hx)]
  have hle := csInf_le hS_Ω_bdd ⟨φ, hφ_cont.mono (closure_mono hball_out), hφ_sub_Ω⟩
  rw [← ergodicThreshold_def] at hle; linarith

end ErgodicConstant

end Papers.arxiv_2608_02198
