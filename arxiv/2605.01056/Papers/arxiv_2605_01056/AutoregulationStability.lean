module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ismail Belgacem, "Numerical Reliability of
   Logistic Gene Regulatory Network Models: Preventing Expression Shutdown and Robust
   Integration of Boolean-Derived ODE Systems", arXiv:2605.01056 (v2),
   https://arxiv.org/abs/2605.01056. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2605_01056.Autoregulation
public import TauCeti.Dynamics.Flow.OfLipschitz
public import TauCeti.Dynamics.Flow.Stable

import PaperLib.Analysis.ODE.Bendixson
import PaperLib.Analysis.ODE.LyapunovComparison
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.ODE.LyapunovPerron.VectorField
import TauCeti.Topology.OmegaLimit

/-!
# Positive Autoregulation: Stability Classification, Cusp Repair, and Global Phase Portrait

Formalizes Corollary 3.2 (`cor:autoreg_stability`) of `arXiv:2605.01056v2` in `ℝ²` under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):
- (i) forward invariance of `B_auto = [0, k_m / k_dm] × [0, α]`, finite-time entry on `ℝ²`,
  negative divergence `-(k_dm + k_dp) < 0`, and Bendixson non-existence of periodic orbits;
- (ii) Jacobian linearization, Hurwitz stability (`α f'(x*) < 1`), saddle iff
  (`cor_autoreg_stability_saddle_iff`), cusp counterexample, saddle-node, and sharp local iff;
- (iii) globally Lipschitz flow (`autoregLogisticFlow`), 1D mechanical energy (`autoregEnergy`),
  equilibrium convergence, nested invariant boxes, monostable GAS, and the bistable phase
  portrait on `ℝ²_{≥ 0}` with 1D `C^∞` local stable manifold `W^s_{loc}(p_mid)`.

## Source correspondence

- `paper2.tex`: `cor:autoreg_stability` (lines 800–873).

## Formalization Notes

- **Corollary 3.2(ii) (`paper2.tex`, line 817)**: The preprint states that `(m*, x*)` is locally
  asymptotically stable *iff* `α f'(x*) < 1`. At the degenerate cusp `λ * θ = 2, α = 2 * θ`,
  `(k_m / (2 k_dm), θ)` has `α f'(θ) = 1` yet is locally and globally asymptotically stable
  (`cor_autoreg_stability_cusp_counterexample` at `k_m = 2, k_dm = k_p = k_dp = θ = 1, λ = 2`). For
  `λ * θ > 2`, the tangent equilibrium at `α_lower` or `α_upper` has `α f'(x*) = 1` and is
  unstable (`autoregLogistic_saddleNode_not_isLyapunovStable`). The sharp equivalence adds
  `∨ (λ * θ = 2 ∧ α = 2 * θ)` (`cor_autoreg_stability_local_iff`).
-/

public section

namespace Papers.arxiv_2605_01056

open Filter Function Matrix Metric Set Topology
open scoped NNReal Topology

/-! ### 1. Finite-Time Entry into `B_auto`, Planar Divergence, and Absence of Closed Orbits -/

private lemma scalar_global_bounds_of_deriv {μ Mlo Mhi : ℝ} {x g : ℝ → ℝ} (hμ : 0 < μ)
    (hx_cont : ContinuousOn x (Ici 0))
    (hx_deriv : ∀ s ∈ Ici (0 : ℝ), HasDerivWithinAt x (g s - μ * x s) (Ici s) s)
    (hg : ∀ s ∈ Ici (0 : ℝ), Mlo ≤ g s ∧ g s ≤ Mhi) :
    ∀ t ≥ (0 : ℝ), min (Mlo / μ) (x 0) ≤ x t ∧ x t ≤ max (Mhi / μ) (x 0) := fun t ht ↦ by
  have hup := ODE.le_affine_exp_of_hasDerivWithinAt_le_nonneg (c := Mhi) hμ hx_cont hx_deriv
    (fun s hs ↦ by linarith [(hg s hs).2]) ht
  have hlo := ODE.le_affine_exp_of_hasDerivWithinAt_le_nonneg
    (V' := fun s ↦ -(g s - μ * x s)) (c := -Mlo) hμ
    (show ContinuousOn (fun r ↦ -x r) (Ici 0) from hx_cont.neg)
    (fun s hs ↦ (hx_deriv s hs).neg)
    (fun s hs ↦ by linarith [(hg s hs).1]) ht
  have hE_pos : 0 < Real.exp (-μ * t) := Real.exp_pos _
  have hE_le : Real.exp (-μ * t) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  rw [neg_div] at hlo
  exact ⟨by nlinarith [min_le_left (Mlo / μ) (x 0), min_le_right (Mlo / μ) (x 0)],
    by nlinarith [le_max_left (Mhi / μ) (x 0), le_max_right (Mhi / μ) (x 0)]⟩

private lemma eventually_affine_exp_lt {μ c B : ℝ} (hμ : 0 < μ) {x g : ℝ → ℝ}
    (hx_cont : ContinuousOn x (Ici 0))
    (hx_deriv : ∀ s ∈ Ici (0 : ℝ), HasDerivWithinAt x (g s - μ * x s) (Ici s) s)
    (hg : ∀ s ∈ Ici (0 : ℝ), g s ≤ c) (hc : c / μ < B) :
    ∃ T ≥ (0 : ℝ), ∀ t ≥ T, x t ≤ B := by
  have hlim : Tendsto (fun t : ℝ ↦ |x 0 - c / μ| * Real.exp (-μ * t)) atTop (𝓝 0) := by
    have h := (Real.tendsto_exp_atBot.comp
      (tendsto_id.const_mul_atTop_of_neg (neg_neg_of_pos hμ))).const_mul |x 0 - c / μ|
    rw [mul_zero] at h; exact h
  obtain ⟨T, hT⟩ := eventually_atTop.mp
    ((eventually_ge_atTop (0 : ℝ)).and (hlim.eventually (gt_mem_nhds (sub_pos.mpr hc))))
  refine ⟨T, (hT T le_rfl).1, fun t ht ↦ ?_⟩
  have hup := ODE.le_affine_exp_of_hasDerivWithinAt_le_nonneg (c := c) hμ hx_cont hx_deriv
    (fun s hs ↦ by linarith [hg s hs]) (hT t ht).1
  have habs := mul_le_mul_of_nonneg_right (le_abs_self (x 0 - c / μ)) (Real.exp_pos (-μ * t)).le
  linarith [(hT t ht).2]

private lemma eventually_affine_exp_gt {μ c A : ℝ} (hμ : 0 < μ) {x g : ℝ → ℝ}
    (hx_cont : ContinuousOn x (Ici 0))
    (hx_deriv : ∀ s ∈ Ici (0 : ℝ), HasDerivWithinAt x (g s - μ * x s) (Ici s) s)
    (hg : ∀ s ∈ Ici (0 : ℝ), c ≤ g s) (hc : A < c / μ) :
    ∃ T ≥ (0 : ℝ), ∀ t ≥ T, A ≤ x t := by
  obtain ⟨T, hT0, hT⟩ := eventually_affine_exp_lt hμ
    (g := fun s ↦ -g s) (show ContinuousOn (fun r ↦ -x r) (Ici 0) from hx_cont.neg)
    (fun s hs ↦ ((hx_deriv s hs).neg).congr_deriv (by ring))
    (c := -c) (B := -A) (fun s hs ↦ by linarith [hg s hs]) (by rw [neg_div]; exact neg_lt_neg hc)
  exact ⟨T, hT0, fun t ht ↦ by linarith [hT t ht]⟩

/-- **Finite-time entry into `B_auto`** (`cor:autoreg_stability(i)`): every global forward
trajectory `p` of `autoregLogisticField` on `ℝ²` enters `[0, k_m / k_dm] × [0, α]` in finite time
and remains inside forever thereafter. -/
theorem autoregLogisticField_finite_time_entry_box {km kdm kp kdp lam theta : ℝ}
    (hkm : 0 < km) (hkdm : 0 < kdm) (hkp : 0 < kp) (hkdp : 0 < kdp)
    (hlam : 0 < lam) {p₀ : ℝ × ℝ} {p : ℝ → ℝ × ℝ}
    (hp : ODE.IsGlobalForwardODESol (autoregLogisticField km kdm kp kdp lam theta) univ p₀ p) :
    ∃ T ≥ (0 : ℝ), ∀ t ≥ T,
      p t ∈ Icc 0 (km / kdm) ×ˢ Icc 0 (autoregGain km kdm kp kdp) := by
  have hp' : ODE.IsGlobalForwardODESol
      (autoregLogisticField km kdm kp kdp lam theta) univ (p 0) p := hp.apply_zero.symm ▸ hp
  have hmc : ContinuousOn (fun r ↦ (p r).1) (Ici 0) :=
    continuous_fst.comp_continuousOn hp'.continuousOn
  have hxc : ContinuousOn (fun r ↦ (p r).2) (Ici 0) :=
    continuous_snd.comp_continuousOn hp'.continuousOn
  have hm_bd := scalar_global_bounds_of_deriv hkdm hmc (fun _ hs ↦ autoregLogistic_fst_deriv hp' hs)
    (fun _ _ ↦ ⟨mul_nonneg hkm.le (logisticPos_nonneg _ _ _),
      mul_le_of_le_one_right hkm.le (logisticPos_le_one _ _ _)⟩)
  have hx_bd := scalar_global_bounds_of_deriv hkdp hxc (fun _ hs ↦ autoregLogistic_snd_deriv hp' hs)
    (fun s hs ↦ ⟨mul_le_mul_of_nonneg_left (hm_bd s hs).1 hkp.le,
      mul_le_mul_of_nonneg_left (hm_bd s hs).2 hkp.le⟩)
  set Xlo := min (kp * min (0 / kdm) (p 0).1 / kdp) (p 0).2
  set Xhi := max (kp * max (km / kdm) (p 0).1 / kdp) (p 0).2
  set δ_lo := logisticPos theta lam Xlo; set δ_hi := 1 - logisticPos theta lam Xhi
  have hδ_lo : 0 < δ_lo := logisticPos_pos theta lam Xlo
  have hδ_hi : 0 < δ_hi := sub_pos.mpr (logisticPos_lt_one theta lam Xhi)
  obtain ⟨T₁_lo, hT₁_lo0, hT₁_lo⟩ := eventually_affine_exp_gt hkdm hmc
    (fun _ hs ↦ autoregLogistic_fst_deriv hp' hs)
    (fun s hs ↦ mul_le_mul_of_nonneg_left ((logisticPos_strictMono hlam).monotone (hx_bd s hs).1)
      hkm.le)
    (show (km * δ_lo) / (2 * kdm) < (km * δ_lo) / kdm by
      have : 0 < km * δ_lo / kdm := div_pos (mul_pos hkm hδ_lo) hkdm
      linarith [show (km * δ_lo) / (2 * kdm) = (km * δ_lo / kdm) / 2 by ring])
  obtain ⟨T₁_hi, hT₁_hi0, hT₁_hi⟩ := eventually_affine_exp_lt hkdm hmc
    (fun _ hs ↦ autoregLogistic_fst_deriv hp' hs)
    (fun s hs ↦ mul_le_mul_of_nonneg_left (by
      simpa [δ_hi] using (logisticPos_strictMono hlam).monotone (hx_bd s hs).2) hkm.le)
    (show (km * (1 - δ_hi)) / kdm < (km / kdm) * (1 - δ_hi / 2) by
      have : 0 < km * δ_hi / kdm := div_pos (mul_pos hkm hδ_hi) hkdm
      linarith [show (km * (1 - δ_hi)) / kdm = km / kdm - km * δ_hi / kdm by ring,
        show (km / kdm) * (1 - δ_hi / 2) = km / kdm - (km * δ_hi / kdm) / 2 by ring])
  set T₁ := max T₁_lo T₁_hi
  have hT₁0 : 0 ≤ T₁ := le_trans hT₁_lo0 (le_max_left _ _)
  have hm_T₁ : ∀ s ≥ (0 : ℝ), (km * δ_lo) / (2 * kdm) ≤ (p (s + T₁)).1 ∧
      (p (s + T₁)).1 ≤ (km / kdm) * (1 - δ_hi / 2) := fun s hs ↦
    ⟨hT₁_lo _ (le_trans (le_max_left _ _) (by linarith)),
      hT₁_hi _ (le_trans (le_max_right _ _) (by linarith))⟩
  have hshift : ODE.IsGlobalForwardODESol (autoregLogisticField km kdm kp kdp lam theta) univ
      ((fun s ↦ p (s + T₁)) 0) (fun s ↦ p (s + T₁)) := by
    dsimp only; rw [zero_add]; exact hp'.shift hT₁0
  have hxc' : ContinuousOn (fun s ↦ (p (s + T₁)).2) (Ici 0) :=
    continuous_snd.comp_continuousOn hshift.continuousOn
  obtain ⟨S_lo, hS_lo0, hS_lo⟩ := eventually_affine_exp_gt hkdp hxc'
    (fun _ hs ↦ autoregLogistic_snd_deriv hshift hs)
    (fun s hs ↦ mul_le_mul_of_nonneg_left (hm_T₁ s hs).1 hkp.le)
    (div_pos (mul_pos hkp (div_pos (mul_pos hkm hδ_lo) (by positivity))) hkdp)
  have hgain : autoregGain km kdm kp kdp = kp * (km / kdm) / kdp := by
    rw [autoregGain_eq_mul_div]; ring
  obtain ⟨S_hi, hS_hi0, hS_hi⟩ := eventually_affine_exp_lt hkdp hxc'
    (fun _ hs ↦ autoregLogistic_snd_deriv hshift hs)
    (fun s hs ↦ mul_le_mul_of_nonneg_left (hm_T₁ s hs).2 hkp.le)
    (show kp * ((km / kdm) * (1 - δ_hi / 2)) / kdp < autoregGain km kdm kp kdp by
      rw [hgain]; have hpos : 0 < kp * (km / kdm) / kdp :=
        div_pos (mul_pos hkp (div_pos hkm hkdm)) hkdp
      linarith [show kp * ((km / kdm) * (1 - δ_hi / 2)) / kdp =
        (kp * (km / kdm) / kdp) * (1 - δ_hi / 2) by ring, mul_pos hpos (half_pos hδ_hi)])
  refine ⟨T₁ + max S_lo S_hi, add_nonneg hT₁0 (le_trans hS_lo0 (le_max_left _ _)), fun t ht ↦ ?_⟩
  set s := t - T₁
  have hs0 : 0 ≤ s := hS_lo0.trans (by linarith [le_max_left S_lo S_hi])
  rw [show p t = p (s + T₁) by congr 1; ring]
  exact ⟨⟨le_trans (by positivity) (hm_T₁ s hs0).1, (hm_T₁ s hs0).2.trans
      (mul_le_of_le_one_right (div_pos hkm hkdm).le (by linarith [half_pos hδ_hi]))⟩,
    hS_lo s (by linarith [le_max_left S_lo S_hi]), hS_hi s (by linarith [le_max_right S_lo S_hi])⟩

/-- Constant negative planar divergence `-(k_dm + k_dp)` of `autoregLogisticField`. -/
theorem autoregLogistic_planarDivergence (km kdm kp kdp lam theta x₁ x₂ : ℝ) :
    ODE.planarDivergence (fun u v ↦ (autoregLogisticField km kdm kp kdp lam theta (u, v)).1)
      (fun u v ↦ (autoregLogisticField km kdm kp kdp lam theta (u, v)).2) x₁ x₂ =
      -(kdm + kdp) := by
  have hx : HasDerivAt (fun u ↦ (autoregLogisticField km kdm kp kdp lam theta (u, x₂)).1)
      (-kdm) x₁ := by
    simpa only [autoregLogisticField_apply] using
      ((hasDerivAt_const x₁ (km * logisticPos theta lam x₂)).fun_sub
        ((hasDerivAt_id' x₁).const_mul kdm)).congr_deriv (by ring)
  have hy : HasDerivAt (fun v ↦ (autoregLogisticField km kdm kp kdp lam theta (x₁, v)).2)
      (-kdp) x₂ := by
    simpa only [autoregLogisticField_apply] using
      ((hasDerivAt_const x₂ (kp * x₁)).fun_sub
        ((hasDerivAt_id' x₂).const_mul kdp)).congr_deriv (by ring)
  rw [ODE.planarDivergence_eq_add hx hy]; ring

/-- **Bendixson non-existence of periodic orbits** (`cor:autoreg_stability(i)`). -/
theorem not_simpleClosed_orbit_autoregLogisticField {km kdm kp kdp : ℝ} (lam theta : ℝ)
    (hk : 0 < kdm + kdp) {p : ℝ → ℝ × ℝ} {a b : ℝ} (hab : a < b)
    (hclosed : p a = p b) (hinj : InjOn p (Ico a b)) :
    ¬ (∀ t ∈ Icc a b,
      HasDerivAt p (autoregLogisticField km kdm kp kdp lam theta (p t)) t) := by
  intro hp
  let X : ℂ → ℝ := fun w ↦ (autoregLogisticField km kdm kp kdp lam theta (w.re, w.im)).1
  let Y : ℂ → ℝ := fun w ↦ (autoregLogisticField km kdm kp kdp lam theta (w.re, w.im)).2
  have hX_eq : X = fun w ↦ km * logisticPos theta lam w.im - kdm * w.re := by
    ext w; simp [X, autoregLogisticField_apply]
  have hY_eq : Y = fun w ↦ kp * w.re - kdp * w.im := by
    ext w; simp [Y, autoregLogisticField_apply]
  have hX_cd : ContDiffOn ℝ 1 X univ := hX_eq ▸ ((contDiff_const.mul ((contDiff_logisticPos theta
    lam).comp Complex.imCLM.contDiff)).sub (contDiff_const.mul Complex.reCLM.contDiff)).contDiffOn
  have hY_cd : ContDiffOn ℝ 1 Y univ := hY_eq ▸ ((contDiff_const.mul Complex.reCLM.contDiff).sub
    (contDiff_const.mul Complex.imCLM.contDiff)).contDiffOn
  have hdiv : ∀ w ∈ (univ : Set ℂ), fderiv ℝ X w 1 + fderiv ℝ Y w Complex.I < 0 := fun w _ ↦ by
    have hX_d : HasFDerivAt X ((km * (lam * logisticPos theta lam w.im *
        (1 - logisticPos theta lam w.im))) • Complex.imCLM - kdm • Complex.reCLM) w :=
      hX_eq ▸ ((((hasDerivAt_logisticPos theta lam w.im).hasFDerivAt.comp w
        Complex.imCLM.hasFDerivAt).const_mul km).sub
        (Complex.reCLM.hasFDerivAt.const_mul kdm)).congr_fderiv
        (ContinuousLinearMap.ext fun z ↦ by simp; ring)
    have hY_d : HasFDerivAt Y (kp • Complex.reCLM - kdp • Complex.imCLM) w :=
      hY_eq ▸ (Complex.reCLM.hasFDerivAt.const_mul kp).sub (Complex.imCLM.hasFDerivAt.const_mul kdp)
    rw [hX_d.fderiv, hY_d.fderiv]
    simp only [sub_apply, smul_apply, smul_eq_mul, Complex.imCLM_apply, Complex.one_im, mul_zero,
      Complex.reCLM_apply, Complex.one_re, mul_one, zero_sub, Complex.I_re, Complex.I_im]
    linarith
  have hderiv_comp : ∀ t ∈ Icc a b, HasDerivAt (fun s ↦ (p s).1) (X ⟨(p t).1, (p t).2⟩) t ∧
      HasDerivAt (fun s ↦ (p s).2) (Y ⟨(p t).1, (p t).2⟩) t := fun t ht ↦
    ⟨(ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t (hp t ht),
     (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t (hp t ht)⟩
  have hp_cont : ContinuousOn p (Icc a b) := fun t ht ↦ (hp t ht).continuousAt.continuousWithinAt
  have hpc_cont : ContinuousOn (fun t ↦ (⟨(p t).1, (p t).2⟩ : ℂ)) (Icc a b) :=
    ContinuousOn.congr (f := fun t ↦ ((p t).1 : ℂ) + ((p t).2 : ℂ) * Complex.I)
      ((Complex.continuous_ofReal.comp_continuousOn (continuous_fst.comp_continuousOn hp_cont)).add
        ((Complex.continuous_ofReal.comp_continuousOn
          (continuous_snd.comp_continuousOn hp_cont)).mul continuousOn_const))
      (fun _ _ ↦ Complex.ext (by simp) (by simp))
  have hγ := ODE.absolutelyContinuousOnInterval_mk_complex_of_hasDerivAt hab.le hderiv_comp
    (hX_cd.continuousOn.comp hpc_cont fun _ _ ↦ mem_univ _)
    (hY_cd.continuousOn.comp hpc_cont fun _ _ ↦ mem_univ _)
  refine ODE.not_simpleClosed_tangent_of_div_neg isOpen_univ hX_cd hY_cd hdiv hab hγ
    (Complex.ext (congrArg Prod.fst hclosed) (congrArg Prod.snd hclosed))
    (fun s hs t ht heq ↦
      hinj hs ht (Prod.ext (congrArg Complex.re heq) (congrArg Complex.im heq)))
    (subset_univ _) ?_
  rw [MeasureTheory.ae_restrict_iff' measurableSet_Ioo]
  refine Filter.Eventually.of_forall fun t ht ↦ ?_
  obtain ⟨hz, hm⟩ := hderiv_comp t (Ioo_subset_Icc_self ht)
  have hmk : HasDerivAt (fun s ↦ (⟨(p s).1, (p s).2⟩ : ℂ))
      ⟨X ⟨(p t).1, (p t).2⟩, Y ⟨(p t).1, (p t).2⟩⟩ t := by
    convert (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t hz).fun_add
      ((Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t hm).mul_const Complex.I) using 1 <;>
      first | (funext s; apply Complex.ext <;> simp) | (apply Complex.ext <;> simp)
  rw [hmk.deriv]; ring

/-! ### 2. Jacobian Linearization and Hyperbolic Local Stability / Instability -/

/-- Jacobian matrix of `autoregLogisticField` at `p`. -/
noncomputable def autoregLogisticJacobian (km kdm kp kdp lam theta : ℝ) (p : ℝ × ℝ) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![-kdm, km * deriv (logisticPos theta lam) p.2], ![kp, -kdp]]

theorem autoregLogisticJacobian_def (km kdm kp kdp lam theta : ℝ) :
    autoregLogisticJacobian km kdm kp kdp lam theta = fun p ↦
      Matrix.of ![![-kdm, km * deriv (logisticPos theta lam) p.2], ![kp, -kdp]] := by rfl

@[simp]
theorem autoregLogisticJacobian_apply (km kdm kp kdp lam theta : ℝ) (p : ℝ × ℝ) :
    autoregLogisticJacobian km kdm kp kdp lam theta p =
      Matrix.of ![![-kdm, km * deriv (logisticPos theta lam) p.2], ![kp, -kdp]] := by rfl

theorem autoregLogisticJacobian_trace (km kdm kp kdp lam theta : ℝ) (p : ℝ × ℝ) :
    (autoregLogisticJacobian km kdm kp kdp lam theta p).trace = -(kdm + kdp) := by
  simp [Matrix.trace_fin_two]; ring

theorem autoregLogisticJacobian_det_eq (km kdm kp kdp lam theta : ℝ) (p : ℝ × ℝ) :
    (autoregLogisticJacobian km kdm kp kdp lam theta p).det =
      kdm * kdp - km * kp * deriv (logisticPos theta lam) p.2 := by
  simp [Matrix.det_fin_two]; ring

theorem autoregLogisticJacobian_det {km kdm kp kdp : ℝ} (lam theta : ℝ) (p : ℝ × ℝ)
    (hkdm : kdm ≠ 0) (hkdp : kdp ≠ 0) :
    (autoregLogisticJacobian km kdm kp kdp lam theta p).det =
      kdm * kdp * (1 - autoregGain km kdm kp kdp * deriv (logisticPos theta lam) p.2) := by
  rw [autoregLogisticJacobian_det_eq, autoregGain_def]; field_simp [hkdm, hkdp]

/-- `autoregLogisticField` has Fréchet derivative `prodMatrixCLM (autoregLogisticJacobian p)`. -/
theorem hasFDerivAt_autoregLogisticField (km kdm kp kdp lam theta : ℝ) (p : ℝ × ℝ) :
    HasFDerivAt (autoregLogisticField km kdm kp kdp lam theta)
      (prodMatrixCLM (autoregLogisticJacobian km kdm kp kdp lam theta p)) p := by
  have h1 := ((hasDerivAt_logisticPos theta lam p.2).hasFDerivAt.comp p
    (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt |>.const_mul km).sub
    (((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt (x := p)).const_mul kdm)
  have h2 := (((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt (x := p)).const_mul kp).sub
    (((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt (x := p)).const_mul kdp)
  rw [autoregLogisticField_def]; refine (h1.prodMk h2).congr_fderiv ?_
  refine ContinuousLinearMap.ext fun v ↦ Prod.ext ?_ ?_ <;> simp [deriv_logisticPos] <;> ring

/-- **Hyperbolic local asymptotic stability (`α f'(x*) < 1`)**. -/
theorem autoregLogistic_isLocallyAsymptoticallyStable_of_deriv_lt
    {km kdm kp kdp lam theta : ℝ} (hkdm : 0 < kdm) (hkdp : 0 < kdp) {pStar : ℝ × ℝ}
    (hpStar : autoregLogisticField km kdm kp kdp lam theta pStar = 0)
    (hderiv : autoregGain km kdm kp kdp * deriv (logisticPos theta lam) pStar.2 < 1) :
    ODE.IsAsympStableOn (autoregLogisticField km kdm kp kdp lam theta) univ pStar := by
  have htr : (autoregLogisticJacobian km kdm kp kdp lam theta pStar).trace < 0 := by
    rw [autoregLogisticJacobian_trace]; linarith
  have hdet : 0 < (autoregLogisticJacobian km kdm kp kdp lam theta pStar).det := by
    rw [autoregLogisticJacobian_det lam theta pStar hkdm.ne' hkdp.ne']
    exact mul_pos (mul_pos hkdm hkdp) (sub_pos.mpr hderiv)
  exact isAsympStableOn_of_hasFDerivAt_hurwitz hpStar
    (hasFDerivAt_autoregLogisticField km kdm kp kdp lam theta pStar) htr hdet

/-- **Hyperbolic saddle instability (`α f'(x*) > 1`)**. -/
theorem autoregLogistic_not_isLyapunovStable_of_deriv_gt
    {km kdm kp kdp lam theta : ℝ} (hkdm : 0 < kdm) (hkdp : 0 < kdp) {pStar : ℝ × ℝ}
    (hpStar : autoregLogisticField km kdm kp kdp lam theta pStar = 0)
    (hderiv : 1 < autoregGain km kdm kp kdp * deriv (logisticPos theta lam) pStar.2) :
    (autoregLogisticJacobian km kdm kp kdp lam theta pStar).det < 0 ∧
      ¬ ODE.IsLyapunovStableOn (autoregLogisticField km kdm kp kdp lam theta) univ pStar := by
  have hdet : (autoregLogisticJacobian km kdm kp kdp lam theta pStar).det < 0 := by
    rw [autoregLogisticJacobian_det lam theta pStar hkdm.ne' hkdp.ne']
    exact mul_neg_of_pos_of_neg (mul_pos hkdm hkdp) (sub_neg.mpr hderiv)
  refine ⟨hdet, not_isLyapunovStableOn_of_hasFDerivAt_det_neg hpStar
    (hasFDerivAt_autoregLogisticField km kdm kp kdp lam theta pStar) hdet
    ⟨1, one_pos, fun y _ ↦ ?_⟩⟩
  exact (existsUnique_globalForwardODESol_autoregLogisticField km kdm kp kdp lam theta y).imp
    fun _ h ↦ h.1

/-- **Saddle equivalence (`cor:autoreg_stability(ii)`)** (`α f'(x*) > 1`). -/
theorem cor_autoreg_stability_saddle_iff {km kdm kp kdp lam theta : ℝ}
    (hkdm : 0 < kdm) (hkdp : 0 < kdp) {pStar : ℝ × ℝ}
    (hpStar : autoregLogisticField km kdm kp kdp lam theta pStar = 0) :
    ((autoregLogisticJacobian km kdm kp kdp lam theta pStar).det < 0 ∧ (∃ μ₁ μ₂ : ℝ, μ₁ < 0 ∧
      0 < μ₂ ∧ ((autoregLogisticJacobian km kdm kp kdp lam theta pStar).map Complex.ofReal
        ).charpoly.eval (μ₁ : ℂ) = 0 ∧ ((autoregLogisticJacobian km kdm kp kdp lam theta pStar
        ).map Complex.ofReal).charpoly.eval (μ₂ : ℂ) = 0) ∧
      ¬ ODE.IsLyapunovStableOn (autoregLogisticField km kdm kp kdp lam theta) univ pStar) ↔
    1 < autoregGain km kdm kp kdp * deriv (logisticPos theta lam) pStar.2 := by
  refine ⟨fun ⟨h, _⟩ ↦ ?_, fun hd ↦ ?_⟩
  · rw [autoregLogisticJacobian_det _ _ _ hkdm.ne' hkdp.ne'] at h; nlinarith [mul_pos hkdm hkdp]
  · obtain ⟨hd', hu⟩ := autoregLogistic_not_isLyapunovStable_of_deriv_gt hkdm hkdp hpStar hd
    have h2 := hd'; rw [Matrix.det_fin_two] at h2
    obtain ⟨μ₁, h₁, r₁⟩ := ODE.exists_neg_of_isPlanarCharRoot_of_det_neg h2
    obtain ⟨μ₂, h₂, r₂⟩ := ODE.exists_pos_of_isPlanarCharRoot_of_det_neg h2
    exact ⟨hd', ⟨μ₁, μ₂, h₁, h₂, (ODE.isPlanarCharRoot_iff_charpoly _ _).mpr r₁,
      (ODE.isPlanarCharRoot_iff_charpoly _ _).mpr r₂⟩, hu⟩

/-! ### 3. Global Flow, Mechanical Energy, Equilibrium Convergence, and Nested Boxes -/

/-- Global flow generated by the globally Lipschitz vector field `autoregLogisticField`. -/
noncomputable def autoregLogisticFlow (km kdm kp kdp lam theta : ℝ) : Flow ℝ (ℝ × ℝ) :=
  TauCeti.flowOfLipschitz (autoregLogisticField km kdm kp kdp lam theta)
    (lipschitzWith_autoregLogisticField km kdm kp kdp lam theta)

theorem autoregLogisticFlow_def (km kdm kp kdp lam theta : ℝ) :
    autoregLogisticFlow km kdm kp kdp lam theta =
      TauCeti.flowOfLipschitz (autoregLogisticField km kdm kp kdp lam theta)
        (lipschitzWith_autoregLogisticField km kdm kp kdp lam theta) := by rfl

theorem hasDerivAt_autoregLogisticFlow (km kdm kp kdp lam theta : ℝ) (y : ℝ × ℝ) (t : ℝ) :
    HasDerivAt (fun s ↦ autoregLogisticFlow km kdm kp kdp lam theta s y)
      (autoregLogisticField km kdm kp kdp lam theta
        (autoregLogisticFlow km kdm kp kdp lam theta t y)) t :=
  TauCeti.hasDerivAt_flowOfLipschitz
    (lipschitzWith_autoregLogisticField km kdm kp kdp lam theta) y t

theorem isGlobalForwardODESol_autoregLogisticFlow (km kdm kp kdp lam theta : ℝ) (y : ℝ × ℝ) :
    ODE.IsGlobalForwardODESol (autoregLogisticField km kdm kp kdp lam theta) univ y
      (fun t ↦ autoregLogisticFlow km kdm kp kdp lam theta t y) :=
  ⟨by simp [autoregLogisticFlow_def], fun _ _ ↦ mem_univ _,
    fun t _ ↦ (hasDerivAt_autoregLogisticFlow km kdm kp kdp lam theta y t).hasDerivWithinAt⟩

theorem eq_autoregLogisticFlow_of_isGlobalForwardODESol {km kdm kp kdp lam theta : ℝ}
    {p₀ : ℝ × ℝ} {p : ℝ → ℝ × ℝ}
    (hp : ODE.IsGlobalForwardODESol (autoregLogisticField km kdm kp kdp lam theta) univ p₀ p)
    {t : ℝ} (ht : 0 ≤ t) : p t = autoregLogisticFlow km kdm kp kdp lam theta t p₀ := by
  have heq := TauCeti.eq_flowOfLipschitz_of_isIntegralCurveOn
    (lipschitzWith_autoregLogisticField km kdm kp kdp lam theta) (fun s hs ↦ hp.hasDerivWithinAt hs)
    (show uIcc 0 t ⊆ Ici 0 by rw [uIcc_of_le ht]; exact Icc_subset_Ici_self)
  simpa only [autoregLogisticFlow_def, hp.apply_zero] using heq

/-- 1D mechanical energy Lyapunov function for `autoregLogisticField`. -/
noncomputable def autoregEnergy (km kdm kp kdp lam theta : ℝ) (p : ℝ × ℝ) : ℝ :=
  (1 / 2) * (kp * p.1 - kdp * p.2) ^ 2 +
    kdm * kdp * ∫ s in (0 : ℝ)..p.2, (s - autoregGain km kdm kp kdp * logisticPos theta lam s)

theorem autoregEnergy_def (km kdm kp kdp lam theta : ℝ) (p : ℝ × ℝ) :
    autoregEnergy km kdm kp kdp lam theta p = (1 / 2) * (kp * p.1 - kdp * p.2) ^ 2 +
      kdm * kdp * ∫ s in (0 : ℝ)..p.2,
        (s - autoregGain km kdm kp kdp * logisticPos theta lam s) := by rfl

private lemma continuous_autoregEnergy {km kdm kp kdp lam theta : ℝ} :
    Continuous (autoregEnergy km kdm kp kdp lam theta) := by
  rw [show autoregEnergy km kdm kp kdp lam theta = fun p ↦ (1 / 2) * (kp * p.1 - kdp * p.2) ^ 2 +
    kdm * kdp * ∫ s in (0 : ℝ)..p.2, (s - autoregGain km kdm kp kdp * logisticPos theta lam s)
    from funext (autoregEnergy_def km kdm kp kdp lam theta)]
  let g : ℝ → ℝ := fun s ↦ s - autoregGain km kdm kp kdp * logisticPos theta lam s
  have hg_cont : Continuous g :=
    continuous_id.sub (continuous_const.mul (differentiable_logisticPos theta lam).continuous)
  have hint_cont : Continuous (fun x : ℝ ↦ ∫ s in (0 : ℝ)..x, g s) :=
    continuous_iff_continuousAt.mpr fun x ↦ (intervalIntegral.integral_hasDerivAt_right
      (hg_cont.intervalIntegrable 0 x)
      (hg_cont.stronglyMeasurableAtFilter MeasureTheory.volume (𝓝 x))
      hg_cont.continuousAt).continuousAt
  exact (continuous_const.mul
    (((continuous_const.mul continuous_fst).sub (continuous_const.mul continuous_snd)).pow 2)).add
    (continuous_const.mul (hint_cont.comp continuous_snd))

private lemma hasDerivAt_autoregEnergy_flow {km kdm kp kdp lam theta : ℝ}
    (hkdm : kdm ≠ 0) (hkdp : kdp ≠ 0) (y : ℝ × ℝ) (t : ℝ) :
    HasDerivAt (fun s ↦ autoregEnergy km kdm kp kdp lam theta
        (autoregLogisticFlow km kdm kp kdp lam theta s y))
      (-(kdm + kdp) * (kp * (autoregLogisticFlow km kdm kp kdp lam theta t y).1 -
        kdp * (autoregLogisticFlow km kdm kp kdp lam theta t y).2) ^ 2) t := by
  let φ := autoregLogisticFlow km kdm kp kdp lam theta
  let g : ℝ → ℝ := fun s ↦ s - autoregGain km kdm kp kdp * logisticPos theta lam s
  rw [show (fun s ↦ autoregEnergy km kdm kp kdp lam theta (φ s y)) = fun s ↦
    (1 / 2) * (kp * (φ s y).1 - kdp * (φ s y).2) ^ 2 + kdm * kdp * ∫ u in (0 : ℝ)..(φ s y).2, g u
    from funext fun s ↦ autoregEnergy_def _ _ _ _ _ _ _]
  have hg_cont : Continuous g :=
    continuous_id.sub (continuous_const.mul (differentiable_logisticPos theta lam).continuous)
  have hφ := hasDerivAt_autoregLogisticFlow km kdm kp kdp lam theta y t
  have hm := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t hφ
  have hx := (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t hφ
  have hsq := (((hm.const_mul kp).fun_sub (hx.const_mul kdp)).pow 2).const_mul (1 / 2 : ℝ)
  have hint : HasDerivAt (fun x ↦ ∫ s in (0 : ℝ)..x, g s) (g (φ t y).2) (φ t y).2 :=
    intervalIntegral.integral_hasDerivAt_right (hg_cont.intervalIntegrable 0 (φ t y).2)
      (hg_cont.stronglyMeasurableAtFilter MeasureTheory.volume (𝓝 (φ t y).2)) hg_cont.continuousAt
  refine (hsq.add ((hint.comp t hx).const_mul (kdm * kdp))).congr_deriv ?_
  simp only [φ, g, Function.comp_def, autoregLogisticField_apply, ContinuousLinearMap.coe_fst',
    ContinuousLinearMap.coe_snd', autoregGain_def, Nat.reduceSub, pow_one, Nat.cast_ofNat]
  field_simp [hkdm, hkdp]; ring

private lemma autoregEnergy_bddBelow {km kdm kp kdp : ℝ} (lam theta : ℝ)
    (hkm : 0 < km) (hkdm : 0 < kdm) (hkp : 0 < kp) (hkdp : 0 < kdp) (p : ℝ × ℝ) :
    -(kdm * kdp * autoregGain km kdm kp kdp ^ 2) ≤
      autoregEnergy km kdm kp kdp lam theta p := by
  set α := autoregGain km kdm kp kdp
  have hα : 0 < α := by
    rw [show α = autoregGain km kdm kp kdp from rfl, autoregGain_def]; positivity
  let g : ℝ → ℝ := fun s ↦ s - α * logisticPos theta lam s
  have hg_cont : Continuous g :=
    continuous_id.sub (continuous_const.mul (differentiable_logisticPos theta lam).continuous)
  have hint_lb : -(α ^ 2) ≤ ∫ s in (0 : ℝ)..p.2, g s := by
    have h0α : -(α ^ 2) ≤ ∫ s in (0 : ℝ)..min (max p.2 0) α, g s := by
      have hmono : (∫ _ in (0 : ℝ)..min (max p.2 0) α, -α) ≤
          ∫ s in (0 : ℝ)..min (max p.2 0) α, g s :=
        intervalIntegral.integral_mono_on (le_min (le_max_right _ _) hα.le)
          (continuous_const.intervalIntegrable (0 : ℝ) (min (max p.2 0) α))
          (hg_cont.intervalIntegrable _ _) fun s hs ↦ by
            dsimp only [g]
            linarith [hs.1, mul_le_of_le_one_right hα.le (logisticPos_le_one theta lam s)]
      rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hmono
      nlinarith [min_le_right (max p.2 0) α]
    rcases le_total p.2 0 with hx0 | hx0
    · rw [intervalIntegral.integral_symm p.2 0, ← intervalIntegral.integral_neg]
      have hn : 0 ≤ ∫ s in p.2..0, -g s := intervalIntegral.integral_nonneg hx0 fun s hs ↦ by
        dsimp only [g]; linarith [hs.2, mul_nonneg hα.le (logisticPos_nonneg theta lam s)]
      linarith [sq_nonneg α]
    · rcases le_total p.2 α with hxα | hxα
      · rwa [show min (max p.2 0) α = p.2 by rw [max_eq_left hx0, min_eq_left hxα]] at h0α
      · have hsplit : ∫ s in (0 : ℝ)..p.2, g s =
            (∫ s in (0 : ℝ)..α, g s) + ∫ s in α..p.2, g s :=
          (intervalIntegral.integral_add_adjacent_intervals
            (hg_cont.intervalIntegrable 0 α) (hg_cont.intervalIntegrable α p.2)).symm
        rw [show min (max p.2 0) α = α by rw [max_eq_left hx0, min_eq_right hxα]] at h0α
        have htail : 0 ≤ ∫ s in α..p.2, g s := intervalIntegral.integral_nonneg hxα fun s hs ↦ by
          dsimp only [g]; linarith [hs.1,
            mul_le_of_le_one_right hα.le (logisticPos_le_one theta lam s)]
        linarith
  have hsq : 0 ≤ (1 / 2 : ℝ) * (kp * p.1 - kdp * p.2) ^ 2 := by positivity
  have hmul := mul_le_mul_of_nonneg_left hint_lb (mul_pos hkdm hkdp).le
  rw [autoregEnergy_def]; linarith

private noncomputable def logisticRatioAux (theta lam x : ℝ) : ℝ :=
  x * (1 + Real.exp (-(lam * (x - theta))))

private lemma logisticRatioAux_eq_iff (theta lam alpha x : ℝ) :
    x = alpha * logisticPos theta lam x ↔ logisticRatioAux theta lam x = alpha := by
  rw [logisticPos_eq_inv, logisticRatioAux, ← eq_mul_inv_iff_mul_eq₀ (by positivity), eq_comm]

private lemma continuous_logisticRatioAux (theta lam : ℝ) :
    Continuous (logisticRatioAux theta lam) :=
  continuous_id.mul (continuous_const.add
    (Real.continuous_exp.comp (continuous_const.mul (continuous_id.sub continuous_const)).neg))

private lemma hasDerivAt_logisticRatioAux (theta lam x : ℝ) :
    HasDerivAt (logisticRatioAux theta lam) (Real.exp (-(lam * (x - theta))) *
      (1 + Real.exp (lam * (x - theta)) - lam * (x - theta) - lam * theta)) x := by
  have hd : HasDerivAt (fun t ↦ -(lam * (t - theta))) (-lam) x := by
    simpa only [mul_one] using (((hasDerivAt_id' x).sub_const theta).const_mul lam).fun_neg
  refine ((hasDerivAt_id' x).mul ((hd.exp).const_add 1)).congr_deriv ?_
  rw [Real.exp_neg]; field_simp [(Real.exp_pos (lam * (x - theta))).ne']; ring

private lemma logisticRatioAux_three_branches {theta lam z₁ z₂ : ℝ} (htheta : 0 < theta)
    (hlam : 0 < lam) (hz₁ : z₁ < 0) (hz₁_eq : 1 + Real.exp z₁ - z₁ = lam * theta)
    (hz₂ : 0 < z₂) (hz₂_eq : 1 + Real.exp z₂ - z₂ = lam * theta) :
    let x₁ := theta + z₁ / lam; let x₂ := theta + z₂ / lam
    0 < x₁ ∧ x₁ < x₂ ∧
      StrictMonoOn (logisticRatioAux theta lam) (Iic x₁) ∧
      StrictAntiOn (logisticRatioAux theta lam) (Icc x₁ x₂) ∧
      StrictMonoOn (logisticRatioAux theta lam) (Ici x₂) ∧
      logisticRatioAux theta lam x₁ = logisticCritAlpha theta z₁ ∧
      logisticRatioAux theta lam x₂ = logisticCritAlpha theta z₂ := by
  intro x₁ x₂
  have hr_cont := continuous_logisticRatioAux theta lam
  have hg_anti : StrictAntiOn (fun z : ℝ ↦ 1 + Real.exp z - z) (Iic 0) :=
    strictAntiOn_of_deriv_neg (convex_Iic 0)
      ((continuous_const.add Real.continuous_exp).sub continuous_id).continuousOn fun z hz ↦ by
        simp only [interior_Iic, mem_Iio] at hz
        rw [(((hasDerivAt_const z (1 : ℝ)).fun_add (Real.hasDerivAt_exp z)).fun_sub
          (hasDerivAt_id' z)).deriv]; linarith [Real.exp_lt_one_iff.mpr hz]
  have hg_mono : StrictMonoOn (fun z : ℝ ↦ 1 + Real.exp z - z) (Ici 0) :=
    strictMonoOn_of_deriv_pos (convex_Ici 0)
      ((continuous_const.add Real.continuous_exp).sub continuous_id).continuousOn fun z hz ↦ by
        simp only [interior_Ici, mem_Ioi] at hz
        rw [(((hasDerivAt_const z (1 : ℝ)).fun_add (Real.hasDerivAt_exp z)).fun_sub
          (hasDerivAt_id' z)).deriv]; linarith [Real.one_lt_exp_iff.mpr hz]
  have hx₁_pos : 0 < x₁ := by
    have : lam * x₁ = lam * theta + z₁ := by dsimp [x₁]; field_simp [hlam.ne']
    nlinarith [Real.exp_pos z₁]
  have hx₁₂ : x₁ < x₂ := by dsimp [x₁, x₂]; linarith [div_lt_div_of_pos_right (hz₁.trans hz₂) hlam]
  have hz_lt1 : ∀ x < x₁, lam * (x - theta) < z₁ := fun x hx ↦ by
    calc lam * (x - theta) < lam * (z₁ / lam) :=
        mul_lt_mul_of_pos_left (by dsimp [x₁] at hx; linarith) hlam
      _ = z₁ := mul_div_cancel₀ _ hlam.ne'
  have hz_gt2 : ∀ x > x₂, z₂ < lam * (x - theta) := fun x hx ↦ by
    calc z₂ = lam * (z₂ / lam) := (mul_div_cancel₀ _ hlam.ne').symm
      _ < lam * (x - theta) := mul_lt_mul_of_pos_left (by dsimp [x₂] at hx; linarith) hlam
  have h1 : StrictMonoOn (logisticRatioAux theta lam) (Iic x₁) :=
    strictMonoOn_of_deriv_pos (convex_Iic x₁) hr_cont.continuousOn fun x hx ↦ by
      simp only [interior_Iic, mem_Iio] at hx
      rw [(hasDerivAt_logisticRatioAux theta lam x).deriv]
      have hz := hz_lt1 x hx
      exact mul_pos (Real.exp_pos _) (by linarith [hg_anti (hz.le.trans hz₁.le) hz₁.le hz, hz₁_eq])
  have h2 : StrictAntiOn (logisticRatioAux theta lam) (Icc x₁ x₂) :=
    strictAntiOn_of_deriv_neg (convex_Icc x₁ x₂) hr_cont.continuousOn fun x hx ↦ by
      rw [(hasDerivAt_logisticRatioAux theta lam x).deriv]
      simp only [interior_Icc, mem_Ioo] at hx
      have h1' : z₁ < lam * (x - theta) := by
        calc z₁ = lam * (z₁ / lam) := (mul_div_cancel₀ _ hlam.ne').symm
          _ < lam * (x - theta) :=
            mul_lt_mul_of_pos_left (by dsimp [x₁] at hx; linarith [hx.1]) hlam
      have h2' : lam * (x - theta) < z₂ := by
        calc lam * (x - theta) < lam * (z₂ / lam) :=
            mul_lt_mul_of_pos_left (by dsimp [x₂] at hx; linarith [hx.2]) hlam
          _ = z₂ := mul_div_cancel₀ _ hlam.ne'
      have hg_lt : 1 + Real.exp (lam * (x - theta)) - lam * (x - theta) < lam * theta :=
        (le_or_gt (lam * (x - theta)) 0).elim
          (fun h ↦ hz₁_eq ▸ hg_anti hz₁.le h h1') (fun h ↦ hz₂_eq ▸ hg_mono h.le hz₂.le h2')
      exact mul_neg_of_pos_of_neg (Real.exp_pos _) (by linarith)
  have h3 : StrictMonoOn (logisticRatioAux theta lam) (Ici x₂) :=
    strictMonoOn_of_deriv_pos (convex_Ici x₂) hr_cont.continuousOn fun x hx ↦ by
      simp only [interior_Ici, mem_Ioi] at hx
      rw [(hasDerivAt_logisticRatioAux theta lam x).deriv]
      have hz := hz_gt2 x hx
      exact mul_pos (Real.exp_pos _) (by linarith [hg_mono hz₂.le (hz₂.le.trans hz.le) hz, hz₂_eq])
  have hr_at : ∀ z, 1 + Real.exp z - z = lam * theta →
      logisticRatioAux theta lam (theta + z / lam) = logisticCritAlpha theta z := fun z hz ↦ by
    dsimp only [logisticRatioAux]
    rw [show lam * (theta + z / lam - theta) =
      z by rw [add_sub_cancel_left, mul_div_cancel₀ _ hlam.ne'],
      show theta + z / lam = (1 + Real.exp z) / lam from eq_div_of_mul_eq hlam.ne' (by
        have : (theta + z / lam) * lam = lam * theta + z := by field_simp [hlam.ne']
        linarith), logisticCritAlpha_def, logisticCritRatio_def, hz, Real.exp_neg]
    field_simp [htheta.ne', hlam.ne', (Real.exp_pos z).ne']; ring
  exact ⟨hx₁_pos, hx₁₂, h1, h2, h3, hr_at z₁ hz₁_eq, hr_at z₂ hz₂_eq⟩

private lemma finite_equilibria_autoregLogisticField {km kdm kp kdp lam theta : ℝ}
    (hkm : 0 < km) (hkdm : 0 < kdm) (hkp : 0 < kp) (hkdp : 0 < kdp)
    (hlam : 0 < lam) (htheta : 0 < theta) :
    {q : ℝ × ℝ | autoregLogisticField km kdm kp kdp lam theta q = 0}.Finite := by
  set α := autoregGain km kdm kp kdp
  have hα : 0 < α := by
    rw [show α = autoregGain km kdm kp kdp from rfl, autoregGain_def]; positivity
  set C := {q : ℝ × ℝ | autoregLogisticField km kdm kp kdp lam theta q = 0}
  have hinj : InjOn Prod.snd C := fun q₁ hq₁ q₂ hq₂ hEq ↦ by
    have h1 := (autoregLogisticField_eq_zero_iff lam theta hkdm.ne' hkdp.ne' q₁).mp hq₁
    have h2 := (autoregLogisticField_eq_zero_iff lam theta hkdm.ne' hkdp.ne' q₂).mp hq₂
    exact Prod.ext (by rw [h1.1, h2.1, hEq]) hEq
  suffices hroots : {x : ℝ | x = α * logisticPos theta lam x}.Finite by
    refine (hroots.subset fun x hx ↦ ?_).of_finite_image (f := Prod.snd) hinj
    obtain ⟨q, hq, rfl⟩ := hx
    exact ((autoregLogisticField_eq_zero_iff lam theta hkdm.ne' hkdp.ne' q).mp hq).2.2
  by_cases hlt : lam * theta ≤ 2
  · obtain ⟨x₀, _, hx₀⟩ := logistic_unique_eq_of_lam_theta_le_two (theta := theta) hlam hlt hα
    exact Set.Subsingleton.finite fun a ha b hb ↦ (hx₀ a ha).trans (hx₀ b hb).symm
  · obtain ⟨z₁, z₂, hz₁, hz₂, hz₁_eq, hz₂_eq, _⟩ := existsUnique_logisticCritRoots (not_le.mp hlt)
    obtain ⟨_, _, h1, h2, h3, _, _⟩ :=
      logisticRatioAux_three_branches htheta hlam hz₁ hz₁_eq hz₂ hz₂_eq
    let x₁ := theta + z₁ / lam; let x₂ := theta + z₂ / lam
    refine ((Set.Subsingleton.finite (s := {x ∈ Iic x₁ | logisticRatioAux theta lam x = α})
        fun a ha b hb ↦ h1.injOn ha.1 hb.1 (ha.2.trans hb.2.symm)).union
      ((Set.Subsingleton.finite (s := {x ∈ Icc x₁ x₂ | logisticRatioAux theta lam x = α})
        fun a ha b hb ↦ h2.injOn ha.1 hb.1 (ha.2.trans hb.2.symm)).union
      (Set.Subsingleton.finite (s := {x ∈ Ici x₂ | logisticRatioAux theta lam x = α})
        fun a ha b hb ↦ h3.injOn ha.1 hb.1 (ha.2.trans hb.2.symm)))).subset fun x hx ↦ ?_
    rcases le_or_gt x x₁ with hle₁ | hgt₁
    · exact Or.inl ⟨hle₁, (logisticRatioAux_eq_iff theta lam α x).mp hx⟩
    · rcases le_or_gt x x₂ with hle₂ | hgt₂
      · exact Or.inr (Or.inl ⟨⟨hgt₁.le, hle₂⟩, (logisticRatioAux_eq_iff theta lam α x).mp hx⟩)
      · exact Or.inr (Or.inr ⟨hgt₂.le, (logisticRatioAux_eq_iff theta lam α x).mp hx⟩)

/-- **Global equilibrium convergence on `ℝ²`** (`cor:autoreg_stability(iii)`). -/
theorem forall_tendsto_equilibrium_autoregLogisticField {km kdm kp kdp lam theta : ℝ}
    (hkm : 0 < km) (hkdm : 0 < kdm) (hkp : 0 < kp) (hkdp : 0 < kdp)
    (hlam : 0 < lam) (htheta : 0 < theta) {p₀ : ℝ × ℝ} {p : ℝ → ℝ × ℝ}
    (hp : ODE.IsGlobalForwardODESol (autoregLogisticField km kdm kp kdp lam theta) univ p₀ p) :
    ∃ pStar : ℝ × ℝ, autoregLogisticField km kdm kp kdp lam theta pStar = 0 ∧
      Tendsto p atTop (𝓝 pStar) := by
  let φ := autoregLogisticFlow km kdm kp kdp lam theta
  let E := autoregEnergy km kdm kp kdp lam theta
  let γ : ℝ → ℝ × ℝ := fun t ↦ φ t p₀
  have hE_anti : Antitone fun t ↦ E (γ t) := antitone_of_deriv_nonpos
    (fun t ↦ (@hasDerivAt_autoregEnergy_flow km kdm kp kdp lam theta hkdm.ne' hkdp.ne' p₀
      t).differentiableAt)
    fun t ↦ by
      rw [(@hasDerivAt_autoregEnergy_flow km kdm kp kdp lam theta hkdm.ne' hkdp.ne' p₀ t).deriv]
      exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg _)
  have hE_lim : Tendsto (fun t ↦ E (γ t)) atTop (𝓝 (⨅ t, E (γ t))) :=
    tendsto_atTop_ciInf hE_anti ⟨-(kdm * kdp * autoregGain km kdm kp kdp ^ 2),
      by rintro _ ⟨t, rfl⟩; exact autoregEnergy_bddBelow lam theta hkm hkdm hkp hkdp (γ t)⟩
  set c := ⨅ t, E (γ t)
  have hval : ∀ z, MapClusterPt z atTop γ → E z = c := fun z hz ↦
    eq_of_nhds_neBot (NeBot.mono (hz.continuousAt_comp continuous_autoregEnergy.continuousAt)
      (inf_le_inf_left _ hE_lim))
  let C := {q : ℝ × ℝ | autoregLogisticField km kdm kp kdp lam theta q = 0}
  have hsub : {z | MapClusterPt z atTop γ} ⊆ C := fun z hz ↦ by
    have hconst : ∀ t : ℝ, E (φ t z) = E z := fun t ↦
      (hval (φ t z) (Flow.mapClusterPt_atTop_flow hz t)).trans (hval z hz).symm
    have hzero : ∀ t : ℝ, kp * (φ t z).1 - kdp * (φ t z).2 = 0 := fun t ↦ by
      have hd1 := @hasDerivAt_autoregEnergy_flow km kdm kp kdp lam theta hkdm.ne' hkdp.ne' z t
      have hd2 : HasDerivAt (fun s ↦ E (φ s z)) 0 t :=
        (hasDerivAt_const t (E z)).congr_of_eventuallyEq (.of_forall hconst)
      exact sq_eq_zero_iff.mp ((mul_eq_zero.mp (hd1.unique hd2)).resolve_left (by linarith))
    have hx_const : ∀ t : ℝ, (φ t z).2 = z.2 := fun t ↦ by
      have hx_deriv : ∀ s : ℝ, HasDerivAt (fun r ↦ (φ r z).2) 0 s := fun s ↦ by
        have hs := (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt s
          (hasDerivAt_autoregLogisticFlow km kdm kp kdp lam theta z s)
        dsimp only [Function.comp_def] at hs
        rw [ContinuousLinearMap.coe_snd', autoregLogisticField_apply, hzero s] at hs
        exact hs
      simpa only [φ, Flow.map_zero_apply] using is_const_of_deriv_eq_zero
        (fun s ↦ (hx_deriv s).differentiableAt) (fun s ↦ (hx_deriv s).deriv) t 0
    have hφ_const : ∀ t : ℝ, φ t z = z := fun t ↦ Prod.ext (mul_left_cancel₀ hkp.ne' (by
      have h1 := sub_eq_zero.mp (hzero t); have h2 := sub_eq_zero.mp (hzero 0)
      simp only [φ, Flow.map_zero_apply] at h2; rw [h1, hx_const t, h2])) (hx_const t)
    exact (TauCeti.forall_flowOfLipschitz_eq_self_iff
      (lipschitzWith_autoregLogisticField km kdm kp kdp lam theta) z).mp hφ_const
  obtain ⟨T, _, hT⟩ := autoregLogisticField_finite_time_entry_box hkm hkdm hkp hkdp hlam
    (isGlobalForwardODESol_autoregLogisticFlow km kdm kp kdp lam theta p₀)
  obtain ⟨pStar, hpStar_mem, hpStar_lim⟩ :=
    TauCeti.exists_tendsto_atTop_of_setOf_mapClusterPt_subset (a := T)
      (isCompact_Icc.prod isCompact_Icc) (φ.continuous continuous_id continuous_const).continuousOn
      (fun t ht ↦ hT t ht) (finite_equilibria_autoregLogisticField hkm hkdm hkp hkdp hlam htheta)
      hsub
  exact ⟨pStar, hpStar_mem, hpStar_lim.congr' ((eventually_ge_atTop (0 : ℝ)).mono fun t ht ↦
    (eq_autoregLogisticFlow_of_isGlobalForwardODESol hp ht).symm)⟩

private lemma hasDerivAt_sq_max_zero (r : ℝ) :
    HasDerivAt (fun x : ℝ ↦ (max 0 x) ^ 2) (2 * max 0 r) r := by
  rcases lt_trichotomy r 0 with hr | rfl | hr
  · rw [max_eq_left hr.le, mul_zero]
    exact (hasDerivAt_const r (0 : ℝ)).congr_of_eventuallyEq (Filter.eventually_of_mem
      (Iio_mem_nhds hr) fun x hx ↦ by simp [max_eq_left (mem_Iio.mp hx).le])
  · rw [max_eq_left le_rfl, mul_zero, hasDerivAt_iff_tendsto]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (show Tendsto (fun x : ℝ ↦ |x|) (𝓝 0) (𝓝 0) by simpa using continuous_abs.tendsto (0 : ℝ))
      (.of_forall fun _ ↦ by positivity) (.of_forall fun x ↦ ?_)
    simp only [sub_zero, max_eq_left le_rfl, zero_pow two_ne_zero, smul_zero,
      Real.norm_eq_abs, abs_pow, abs_of_nonneg (le_max_left 0 x)]
    by_cases hx : x = 0
    · simp [hx]
    · calc |x|⁻¹ * (max 0 x) ^ 2 ≤ |x|⁻¹ * |x| ^ 2 := by
            gcongr; exact max_le (abs_nonneg x) (le_abs_self x)
        _ = |x| := by rw [sq, ← mul_assoc, inv_mul_cancel₀ (abs_ne_zero.mpr hx), one_mul]
  · rw [max_eq_right hr.le]
    have hsq : HasDerivAt (fun x : ℝ ↦ x ^ 2) (2 * r) r := by simpa using hasDerivAt_pow 2 r
    exact hsq.congr_of_eventuallyEq (Filter.eventually_of_mem (Ioi_mem_nhds hr) fun x hx ↦ by
      dsimp only; rw [max_eq_right (mem_Ioi.mp hx).le])

private lemma coupled_nonpos_of_deriv_le {u u' v v' : ℝ → ℝ} {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hu_cont : ContinuousOn u (Ici 0)) (hv_cont : ContinuousOn v (Ici 0))
    (hu_deriv : ∀ s ∈ Ici (0 : ℝ), HasDerivWithinAt u (u' s) (Ici s) s)
    (hv_deriv : ∀ s ∈ Ici (0 : ℝ), HasDerivWithinAt v (v' s) (Ici s) s)
    (hu_le : ∀ s ∈ Ici (0 : ℝ), 0 ≤ u s → u' s ≤ a * max 0 (v s))
    (hv_le : ∀ s ∈ Ici (0 : ℝ), 0 ≤ v s → v' s ≤ b * max 0 (u s))
    (hu0 : u 0 ≤ 0) (hv0 : v 0 ≤ 0) : ∀ t ≥ (0 : ℝ), u t ≤ 0 ∧ v t ≤ 0 := fun t ht ↦ by
  let V : ℝ → ℝ := fun s ↦ (max 0 (u s)) ^ 2 + (max 0 (v s)) ^ 2
  let C : ℝ := a + b
  have hV_cont : ContinuousOn V (Ici 0) :=
    ((continuous_max.comp_continuousOn (continuousOn_const.prodMk hu_cont)).pow 2).add
      ((continuous_max.comp_continuousOn (continuousOn_const.prodMk hv_cont)).pow 2)
  have hVd : ∀ s ∈ Ici (0 : ℝ), HasDerivWithinAt V
      (2 * max 0 (u s) * u' s + 2 * max 0 (v s) * v' s) (Ici s) s := fun s hs ↦
    (((hasDerivAt_sq_max_zero (u s)).comp_hasDerivWithinAt s (hu_deriv s hs)).congr_deriv
      (by ring)).add
      (((hasDerivAt_sq_max_zero (v s)).comp_hasDerivWithinAt s (hv_deriv s hs)).congr_deriv
        (by ring))
  have hle : ∀ s ∈ Ici (0 : ℝ),
      2 * max 0 (u s) * u' s + 2 * max 0 (v s) * v' s ≤ -(-C) * V s := fun s hs ↦ by
    set pu := max 0 (u s); set pv := max 0 (v s)
    have hpu : 0 ≤ pu := le_max_left _ _; have hpv : 0 ≤ pv := le_max_left _ _
    have h1 : pu * u' s ≤ a * (pu * pv) := (le_or_gt (u s) 0).elim
      (fun h ↦ by rw [show pu = 0 from max_eq_left h, zero_mul]; positivity)
      (fun h ↦ by
        have hm := mul_le_mul_of_nonneg_left (hu_le s hs h.le) hpu
        rw [show max 0 (v s) = pv from rfl] at hm; linarith)
    have h2 : pv * v' s ≤ b * (pu * pv) := (le_or_gt (v s) 0).elim
      (fun h ↦ by rw [show pv = 0 from max_eq_left h, zero_mul]; positivity)
      (fun h ↦ by
        have hm := mul_le_mul_of_nonneg_left (hv_le s hs h.le) hpv
        rw [show max 0 (u s) = pu from rfl] at hm; nlinarith)
    have h2uv : 2 * (pu * pv) ≤ pu ^ 2 + pv ^ 2 := by nlinarith [sq_nonneg (pu - pv)]
    dsimp only [C, V]; nlinarith
  have hV0 : V 0 = 0 := by simp only [V, max_eq_left hu0, max_eq_left hv0]; norm_num
  have hVt := ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul (lam := -C) hV_cont hVd hle ht
  rw [hV0, zero_mul] at hVt
  have hu_sq : (max 0 (u t)) ^ 2 = 0 :=
    le_antisymm (by linarith [sq_nonneg (max 0 (v t))]) (sq_nonneg _)
  have hv_sq : (max 0 (v t)) ^ 2 = 0 :=
    le_antisymm (by linarith [sq_nonneg (max 0 (u t))]) (sq_nonneg _)
  exact ⟨sub_nonpos.mp (by simpa using (max_le_iff.mp (sq_eq_zero_iff.mp hu_sq).le).2),
    sub_nonpos.mp (by simpa using (max_le_iff.mp (sq_eq_zero_iff.mp hv_sq).le).2)⟩

private lemma logisticPos_sub_le_max (lam theta x y : ℝ) (hlam : 0 < lam) :
    logisticPos theta lam x - logisticPos theta lam y ≤ (lam / 4) * max 0 (x - y) := by
  rcases le_total x y with hxy | hxy
  · linarith [(logisticPos_strictMono (θ := theta) hlam).monotone hxy,
      mul_nonneg (div_nonneg hlam.le (by norm_num : (0 : ℝ) ≤ 4)) (le_max_left 0 (x - y))]
  · have hdist := (lipschitzWith_logisticPos theta lam).dist_le_mul x y
    rw [Real.dist_eq, Real.dist_eq, NNReal.coe_div, coe_nnNorm, Real.norm_eq_abs,
      NNReal.coe_ofNat, abs_of_pos hlam, abs_of_nonneg (sub_nonneg.mpr hxy)] at hdist
    rw [max_eq_right (sub_nonneg.mpr hxy)]; exact (le_abs_self _).trans hdist

/-- **Forward-invariant nested boxes**: whenever `c ≤ α f⁺(c)` and `α f⁺(d) ≤ d`, the nested
rectangle `[(k_m/k_dm) f⁺(c), (k_m/k_dm) f⁺(d)] × [c, d]` is forward invariant. -/
theorem autoregLogistic_invariant_nested_box {km kdm kp kdp lam theta c d : ℝ}
    (hkm : 0 < km) (hkdm : 0 < kdm) (hkp : 0 < kp) (hkdp : 0 < kdp) (hlam : 0 < lam)
    (hc : c ≤ autoregGain km kdm kp kdp * logisticPos theta lam c)
    (hd : autoregGain km kdm kp kdp * logisticPos theta lam d ≤ d) :
    ODE.IsForwardInvariant (autoregLogisticField km kdm kp kdp lam theta)
      (Icc ((km / kdm) * logisticPos theta lam c) ((km / kdm) * logisticPos theta lam d) ×ˢ
        Icc c d) := fun _ hp0 p hp t ht ↦ by
  have hp' : ODE.IsGlobalForwardODESol
      (autoregLogisticField km kdm kp kdp lam theta) univ (p 0) p := hp.apply_zero.symm ▸ hp
  have hp0' := hp.apply_zero.symm ▸ hp0
  set a := (km / kdm) * logisticPos theta lam c; set b := (km / kdm) * logisticPos theta lam d
  have ha_eq : km * logisticPos theta lam c = kdm * a := by dsimp [a]; field_simp [hkdm.ne']
  have hb_eq : km * logisticPos theta lam d = kdm * b := by dsimp [b]; field_simp [hkdm.ne']
  have hga : kp * a = kdp * (autoregGain km kdm kp kdp * logisticPos theta lam c) := by
    dsimp [a]; rw [autoregGain_eq_mul_div]; field_simp [hkdp.ne']
  have hgb : kp * b = kdp * (autoregGain km kdm kp kdp * logisticPos theta lam d) := by
    dsimp [b]; rw [autoregGain_eq_mul_div]; field_simp [hkdp.ne']
  have hlo := coupled_nonpos_of_deriv_le (by positivity : 0 ≤ km * (lam / 4)) hkp.le
    (continuousOn_const.fun_sub (continuous_fst.comp_continuousOn hp'.continuousOn))
    (continuousOn_const.fun_sub (continuous_snd.comp_continuousOn hp'.continuousOn))
    (u' := fun s ↦
      km * (logisticPos theta lam c - logisticPos theta lam (p s).2) - kdm * (a - (p s).1))
    (v' := fun s ↦ kp * (a - (p s).1) + (kdp * c - kp * a) - kdp * (c - (p s).2))
    (fun s hs ↦ ((autoregLogistic_fst_deriv hp' hs).const_sub a).congr_deriv (by linarith [ha_eq]))
    (fun s hs ↦ ((autoregLogistic_snd_deriv hp' hs).const_sub c).congr_deriv (by ring))
    (fun s _ hus ↦ by
      dsimp only [Function.comp_apply] at hus ⊢
      have hm := mul_le_mul_of_nonneg_left (logisticPos_sub_le_max lam theta c (p s).2 hlam) hkm.le
      linarith [mul_nonneg hkdm.le hus])
    (fun s _ hvs ↦ by
      dsimp only [Function.comp_apply] at hvs ⊢
      have hm := mul_le_mul_of_nonneg_left (le_max_right 0 (a - (p s).1)) hkp.le
      have hkd : kdp * c - kp * a ≤ 0 := by rw [hga]; nlinarith [hkdp.le, hc]
      linarith [mul_nonneg hkdp.le hvs])
    (sub_nonpos.mpr hp0'.1.1) (sub_nonpos.mpr hp0'.2.1) t ht
  have hhi := coupled_nonpos_of_deriv_le (by positivity : 0 ≤ km * (lam / 4)) hkp.le
    ((continuous_fst.comp_continuousOn hp'.continuousOn).fun_sub continuousOn_const)
    ((continuous_snd.comp_continuousOn hp'.continuousOn).fun_sub continuousOn_const)
    (u' := fun s ↦
      km * (logisticPos theta lam (p s).2 - logisticPos theta lam d) - kdm * ((p s).1 - b))
    (v' := fun s ↦ kp * ((p s).1 - b) + (kp * b - kdp * d) - kdp * ((p s).2 - d))
    (fun s hs ↦ ((autoregLogistic_fst_deriv hp' hs).sub_const b).congr_deriv (by linarith [hb_eq]))
    (fun s hs ↦ ((autoregLogistic_snd_deriv hp' hs).sub_const d).congr_deriv (by ring))
    (fun s _ hus ↦ by
      dsimp only [Function.comp_apply] at hus ⊢
      have hm := mul_le_mul_of_nonneg_left (logisticPos_sub_le_max lam theta (p s).2 d hlam) hkm.le
      linarith [mul_nonneg hkdm.le hus])
    (fun s _ hvs ↦ by
      dsimp only [Function.comp_apply] at hvs ⊢
      have hm := mul_le_mul_of_nonneg_left (le_max_right 0 ((p s).1 - b)) hkp.le
      have hkd : kp * b - kdp * d ≤ 0 := by rw [hgb]; nlinarith [hkdp.le, hd]
      linarith [mul_nonneg hkdp.le hvs])
    (sub_nonpos.mpr hp0'.1.2) (sub_nonpos.mpr hp0'.2.2) t ht
  exact ⟨⟨sub_nonpos.mp hlo.1, sub_nonpos.mp hhi.1⟩, ⟨sub_nonpos.mp hlo.2, sub_nonpos.mp hhi.2⟩⟩

/-! ### 4. Cusp Asymptotic Stability, Saddle-Node Instability, and Sharp Local Iff -/

private lemma isLyapunovStableOn_of_nested_signs {km kdm kp kdp lam theta xStar : ℝ}
    (hkm : 0 < km) (hkdm : 0 < kdm) (hkp : 0 < kp) (hkdp : 0 < kdp) (hlam : 0 < lam)
    (hlo : ∀ x < xStar, x < autoregGain km kdm kp kdp * logisticPos theta lam x)
    (hhi : ∀ x > xStar, autoregGain km kdm kp kdp * logisticPos theta lam x < x) :
    ODE.IsLyapunovStableOn (autoregLogisticField km kdm kp kdp lam theta) univ
      ((km / kdm) * logisticPos theta lam xStar, xStar) := by
  intro ε hε
  set pStar : ℝ × ℝ := ((km / kdm) * logisticPos theta lam xStar, xStar)
  have hf_cont : Continuous (fun x ↦ (km / kdm) * logisticPos theta lam x) :=
    continuous_const.mul (differentiable_logisticPos theta lam).continuous
  obtain ⟨η₁, hη₁, hball⟩ := Metric.continuousAt_iff.mp (hf_cont.continuousAt (x := xStar))
    (ε / 2) (half_pos hε)
  set η := min (η₁ / 2) (ε / 2)
  have hη : 0 < η := lt_min (half_pos hη₁) (half_pos hε)
  set c := xStar - η; set d := xStar + η
  have hcx : c < xStar := by dsimp [c]; linarith
  have hxd : xStar < d := by dsimp [d]; linarith
  set a := (km / kdm) * logisticPos theta lam c; set b := (km / kdm) * logisticPos theta lam d
  have ha_lt : a < pStar.1 :=
    mul_lt_mul_of_pos_left (logisticPos_strictMono hlam hcx) (div_pos hkm hkdm)
  have hb_gt : pStar.1 < b :=
    mul_lt_mul_of_pos_left (logisticPos_strictMono hlam hxd) (div_pos hkm hkdm)
  have ha_dist : dist a pStar.1 < ε / 2 := hball (by
    rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hcx)]
    dsimp [c, η]; linarith [min_le_left (η₁ / 2) (ε / 2)])
  have hb_dist : dist b pStar.1 < ε / 2 := hball (by
    rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hxd)]
    dsimp [d, η]; linarith [min_le_left (η₁ / 2) (ε / 2)])
  have hinv := autoregLogistic_invariant_nested_box (c := c) (d := d) hkm hkdm hkp hkdp hlam
    (hlo c hcx).le (hhi d hxd).le
  set δ := min (min (pStar.1 - a) (b - pStar.1)) η
  refine ⟨δ, lt_min (lt_min (sub_pos.mpr ha_lt) (sub_pos.mpr hb_gt)) hη,
    fun y _ hy p hp t ht ↦ ?_⟩
  rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq, abs_lt, abs_lt] at hy
  have hy_box : y ∈ Icc a b ×ˢ Icc c d := by
    have hδ₁ : δ ≤ pStar.1 - a := (min_le_left _ _).trans (min_le_left _ _)
    have hδ₂ : δ ≤ b - pStar.1 := (min_le_left _ _).trans (min_le_right _ _)
    have hδ₃ : δ ≤ η := min_le_right _ _
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  have hpt := hinv y hy_box p hp t ht
  rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq, abs_lt, abs_lt]
  rw [Real.dist_eq, abs_of_neg (sub_neg.mpr ha_lt)] at ha_dist
  rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hb_gt)] at hb_dist
  have hη_le : η ≤ ε / 2 := min_le_right _ _
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> linarith [hpt.1.1, hpt.1.2, hpt.2.1, hpt.2.2]

/-- **Cusp local asymptotic stability (`λ θ = 2, α = 2 θ`)**: `(k_m / (2 k_dm), θ)` has
`α f'(θ) = 1` yet IS locally asymptotically stable. -/
theorem autoregLogistic_cusp_isLocallyAsymptoticallyStable
    {km kdm kp kdp lam theta : ℝ} (hkm : 0 < km) (hkdm : 0 < kdm) (hkp : 0 < kp)
    (hkdp : 0 < kdp) (hlam : 0 < lam) (htheta : 0 < theta) (hcusp : lam * theta = 2)
    (hgain : autoregGain km kdm kp kdp = 2 * theta) :
    autoregLogisticField km kdm kp kdp lam theta (km / (2 * kdm), theta) = 0 ∧
      autoregGain km kdm kp kdp * deriv (logisticPos theta lam) theta = 1 ∧
      ODE.IsAsympStableOn (autoregLogisticField km kdm kp kdp lam theta) univ
        (km / (2 * kdm), theta) := by
  have hα : 0 < autoregGain km kdm kp kdp := by rw [autoregGain_def]; positivity
  obtain ⟨xStar, _, _, hx_eq, hx_uniq, hlo, hhi, _⟩ :=
    logistic_monostable_unique_and_signs htheta hlam hα (Or.inl hcusp.le)
  have hx_theta : xStar = theta :=
    (hx_uniq theta (by rw [logisticPos_at_threshold, hgain]; ring)).symm
  subst xStar
  have hpStar_eq : ((km / kdm) * logisticPos theta lam theta, theta) = (km / (2 * kdm), theta) :=
    Prod.ext (by rw [logisticPos_at_threshold]; ring) rfl
  have hpStar0 : autoregLogisticField km kdm kp kdp lam theta (km / (2 * kdm), theta) = 0 :=
    (autoregLogisticField_eq_zero_iff lam theta hkdm.ne' hkdp.ne' _).mpr
      ⟨by rw [logisticPos_at_threshold]; ring,
        by rw [show kp / kdp * (km / (2 * kdm)) = autoregGain km kdm kp kdp / 2 by
          rw [autoregGain_eq_mul_div]; ring, hgain]; ring, hx_eq⟩
  have hderiv1 : autoregGain km kdm kp kdp * deriv (logisticPos theta lam) theta = 1 := by
    rw [deriv_logisticPos_at_threshold, hgain]
    calc (2 * theta) * (lam / 4) = (lam * theta) / 2 := by ring
      _ = 1 := by rw [hcusp]; norm_num
  have hlyap : ODE.IsLyapunovStableOn (autoregLogisticField km kdm kp kdp lam theta) univ
      (km / (2 * kdm), theta) :=
    hpStar_eq ▸ isLyapunovStableOn_of_nested_signs hkm hkdm hkp hkdp hlam hlo hhi
  refine ⟨hpStar0, hderiv1, hlyap, 1, one_pos, fun y _ _ p hp ↦ ?_⟩
  obtain ⟨q, hq0, hlim⟩ := forall_tendsto_equilibrium_autoregLogisticField
    hkm hkdm hkp hkdp hlam htheta (hp.apply_zero.symm ▸ hp)
  have hq_eq : q = (km / (2 * kdm), theta) := by
    have hq_null := (autoregLogisticField_eq_zero_iff lam theta hkdm.ne' hkdp.ne' q).mp hq0
    have hq2 := hx_uniq q.2 hq_null.2.2
    exact Prod.ext (by rw [hq_null.1, hq2, logisticPos_at_threshold]; ring) hq2
  exact hq_eq ▸ hlim

private lemma logistic_saddleNode_two_equilibria_and_signs {theta lam alpha z₁ z₂ : ℝ}
    (htheta : 0 < theta) (hlam : 0 < lam) (hz₁ : z₁ < 0)
    (hz₁_eq : 1 + Real.exp z₁ - z₁ = lam * theta) (hz₂ : 0 < z₂)
    (hz₂_eq : 1 + Real.exp z₂ - z₂ = lam * theta) :
    (alpha = logisticCritAlpha theta z₂ → let x_tan := theta + z₂ / lam
      ∃ x_low : ℝ, 0 < x_low ∧ x_low < x_tan ∧
        x_low = alpha * logisticPos theta lam x_low ∧
        (∀ x, x = alpha * logisticPos theta lam x → x = x_low ∨ x = x_tan) ∧
        (∀ x ∈ Ioo x_low x_tan, alpha * logisticPos theta lam x < x)) ∧
    (alpha = logisticCritAlpha theta z₁ → let x_tan := theta + z₁ / lam
      ∃ x_high : ℝ, x_tan < x_high ∧
        x_high = alpha * logisticPos theta lam x_high ∧
        (∀ x, x = alpha * logisticPos theta lam x → x = x_tan ∨ x = x_high) ∧
        (∀ x ∈ Ioo x_tan x_high, x < alpha * logisticPos theta lam x)) := by
  obtain ⟨hx₁_pos, hx₁₂, h1, h2, h3, hr₁, hr₂⟩ :=
    logisticRatioAux_three_branches htheta hlam hz₁ hz₁_eq hz₂ hz₂_eq
  let x₁ := theta + z₁ / lam; let x₂ := theta + z₂ / lam
  have hr_cont := continuous_logisticRatioAux theta lam
  have hr0 : logisticRatioAux theta lam 0 = 0 := by dsimp [logisticRatioAux]; ring
  have hcrit_lt : logisticCritAlpha theta z₂ < logisticCritAlpha theta z₁ := by
    rw [← hr₂, ← hr₁]; exact h2 ⟨le_rfl, hx₁₂.le⟩ ⟨hx₁₂.le, le_rfl⟩ hx₁₂
  constructor
  · intro hα; subst hα
    have hα_pos : 0 < logisticCritAlpha theta z₂ := logisticCritAlpha_pos htheta z₂
    obtain ⟨x_low, hxl_mem, hxl_r⟩ := intermediate_value_Icc hx₁_pos.le hr_cont.continuousOn
      (⟨by linarith [hr0], by linarith [hr₁]⟩ :
        logisticCritAlpha theta z₂ ∈ Icc (logisticRatioAux theta lam 0)
          (logisticRatioAux theta lam x₁))
    have hxl_pos : 0 < x_low := lt_of_le_of_ne hxl_mem.1 fun h ↦ by rw [← h, hr0] at hxl_r; linarith
    have hxl_lt1 : x_low < x₁ := lt_of_le_of_ne hxl_mem.2 fun h ↦ by rw [h, hr₁] at hxl_r; linarith
    refine ⟨x_low, hxl_pos, hxl_lt1.trans hx₁₂, (logisticRatioAux_eq_iff _ _ _ _).mpr hxl_r,
      fun x hx ↦ ?_, fun x hx ↦ ?_⟩
    · have hrx := (logisticRatioAux_eq_iff theta lam _ x).mp hx
      rcases le_or_gt x x₁ with hle₁ | hgt₁
      · exact Or.inl (h1.injOn hle₁ hxl_lt1.le (hrx.trans hxl_r.symm))
      · rcases le_or_gt x x₂ with hle₂ | hgt₂
        · exact Or.inr (h2.injOn ⟨hgt₁.le, hle₂⟩ ⟨hx₁₂.le, le_rfl⟩ (hrx.trans hr₂.symm))
        · exact Or.inr (h3.injOn hgt₂.le le_rfl (hrx.trans hr₂.symm))
    · have hgt : logisticCritAlpha theta z₂ < logisticRatioAux theta lam x :=
        (le_or_gt x x₁).elim (fun hle₁ ↦ hxl_r ▸ h1 hxl_lt1.le hle₁ hx.1)
          (fun hgt₁ ↦ hr₂ ▸ h2 ⟨hgt₁.le, hx.2.le⟩ ⟨hx₁₂.le, le_rfl⟩ hx.2)
      have := (logisticRatioAux_eq_iff theta lam (logisticRatioAux theta lam x) x).mpr rfl
      linarith [mul_lt_mul_of_pos_right hgt (logisticPos_pos theta lam x)]
  · intro hα; subst hα
    let M := max x₂ (logisticCritAlpha theta z₁ + 1)
    have hRM : logisticCritAlpha theta z₁ ≤ logisticRatioAux theta lam M := by
      dsimp only [logisticRatioAux]
      have hpos : 0 ≤ M := le_trans (hx₁_pos.le.trans hx₁₂.le) (le_max_left _ _)
      have he : 1 ≤ 1 + Real.exp (-(lam * (M - theta))) := by
        linarith [Real.exp_pos (-(lam * (M - theta)))]
      calc logisticCritAlpha theta z₁ ≤ M := by
            linarith [le_max_right x₂ (logisticCritAlpha theta z₁ + 1)]
        _ ≤ M * (1 + Real.exp (-(lam * (M - theta)))) := le_mul_of_one_le_right hpos he
    obtain ⟨x_high, hxh_mem, hxh_r⟩ := intermediate_value_Icc (le_max_left x₂ _)
      hr_cont.continuousOn (⟨by linarith [hr₂], hRM⟩ :
        logisticCritAlpha theta z₁ ∈ Icc (logisticRatioAux theta lam x₂)
          (logisticRatioAux theta lam M))
    have hxh_gt2 : x₂ < x_high :=
      lt_of_le_of_ne hxh_mem.1 fun h ↦ by rw [← h, hr₂] at hxh_r; linarith
    refine ⟨x_high, hx₁₂.trans hxh_gt2, (logisticRatioAux_eq_iff _ _ _ _).mpr hxh_r,
      fun x hx ↦ ?_, fun x hx ↦ ?_⟩
    · have hrx := (logisticRatioAux_eq_iff theta lam _ x).mp hx
      rcases le_or_gt x x₁ with hle₁ | hgt₁
      · exact Or.inl (h1.injOn hle₁ le_rfl (hrx.trans hr₁.symm))
      · rcases le_or_gt x x₂ with hle₂ | hgt₂
        · exact Or.inl (h2.injOn ⟨hgt₁.le, hle₂⟩ ⟨le_rfl, hx₁₂.le⟩ (hrx.trans hr₁.symm))
        · exact Or.inr (h3.injOn hgt₂.le hxh_gt2.le (hrx.trans hxh_r.symm))
    · have hlt' : logisticRatioAux theta lam x < logisticCritAlpha theta z₁ :=
        (le_or_gt x x₂).elim (fun hle₂ ↦ hr₁ ▸ h2 ⟨le_rfl, hx₁₂.le⟩ ⟨hx.1.le, hle₂⟩ hx.1)
          (fun hgt₂ ↦ hxh_r ▸ h3 hgt₂.le hxh_gt2.le hx.2)
      have := (logisticRatioAux_eq_iff theta lam (logisticRatioAux theta lam x) x).mpr rfl
      linarith [mul_lt_mul_of_pos_right hlt' (logisticPos_pos theta lam x)]

private lemma not_isLyapunovStableOn_of_oneSided_unstable {km kdm kp kdp lam theta x_other : ℝ}
    (hkm : 0 < km) (hkdm : 0 < kdm) (hkp : 0 < kp) (hkdp : 0 < kdp)
    (hlam : 0 < lam) (htheta : 0 < theta) {pStar : ℝ × ℝ}
    (hp1 : pStar.1 = (km / kdm) * logisticPos theta lam pStar.2)
    (hx_other : x_other = autoregGain km kdm kp kdp * logisticPos theta lam x_other)
    (hne : x_other ≠ pStar.2)
    (huniq : ∀ x, x = autoregGain km kdm kp kdp * logisticPos theta lam x →
      x = x_other ∨ x = pStar.2)
    (hside : (x_other < pStar.2 ∧ ∀ x ∈ Ioo x_other pStar.2,
        autoregGain km kdm kp kdp * logisticPos theta lam x < x) ∨
      (pStar.2 < x_other ∧ ∀ x ∈ Ioo pStar.2 x_other,
        x < autoregGain km kdm kp kdp * logisticPos theta lam x)) :
    ¬ ODE.IsLyapunovStableOn (autoregLogisticField km kdm kp kdp lam theta) univ pStar := by
  intro hstab
  obtain ⟨δ₀, hδ₀, hstay⟩ := hstab (|x_other - pStar.2| / 2) (half_pos (abs_sub_pos.mpr hne))
  have hf_cont : Continuous (fun x ↦ (km / kdm) * logisticPos theta lam x) :=
    continuous_const.mul (differentiable_logisticPos theta lam).continuous
  obtain ⟨η₁, hη₁, hball⟩ := Metric.continuousAt_iff.mp (hf_cont.continuousAt (x := pStar.2)) δ₀ hδ₀
  set δ := min (min (η₁ / 2) (δ₀ / 2)) (|x_other - pStar.2| / 2)
  have hδ : 0 < δ := lt_min (lt_min (half_pos hη₁) (half_pos hδ₀)) (half_pos (abs_sub_pos.mpr hne))
  set w := if x_other < pStar.2 then pStar.2 - δ else pStar.2 + δ
  set c := min x_other w; set d := max x_other w
  have hw_dist : |w - pStar.2| = δ := by
    by_cases hlt : x_other < pStar.2 <;> simp [w, hlt, abs_of_pos hδ]
  have hy_dist : dist ((km / kdm) * logisticPos theta lam w, w) pStar < δ₀ := by
    rw [Prod.dist_eq, max_lt_iff]
    refine ⟨hp1 ▸ hball ?_, ?_⟩
    · rw [Real.dist_eq, hw_dist]
      exact ((min_le_left _ _).trans (min_le_left _ _)).trans_lt (half_lt_self hη₁)
    · rw [Real.dist_eq, hw_dist]
      exact ((min_le_left _ _).trans (min_le_right _ _)).trans_lt (half_lt_self hδ₀)
  have hbox : c ≤ autoregGain km kdm kp kdp * logisticPos theta lam c ∧
      autoregGain km kdm kp kdp * logisticPos theta lam d ≤ d ∧
      pStar.2 ∉ Icc c d ∧
      ((km / kdm) * logisticPos theta lam w, w) ∈
        Icc ((km / kdm) * logisticPos theta lam c)
          ((km / kdm) * logisticPos theta lam d) ×ˢ Icc c d := by
    rcases hside with ⟨hlt, hs⟩ | ⟨hlt, hs⟩
    · have hw_eq : w = pStar.2 - δ := by dsimp [w]; simp [hlt]
      have hxw : x_other < w := by
        rw [hw_eq]; linarith [min_le_right (min (η₁ / 2) (δ₀ / 2)) (|x_other - pStar.2| / 2),
          abs_of_neg (sub_neg.mpr hlt)]
      have hc_eq : c = x_other := min_eq_left hxw.le
      have hd_eq : d = w := max_eq_right hxw.le
      refine ⟨hc_eq ▸ hx_other.le, hd_eq ▸ (hs w ⟨hxw, by rw [hw_eq]; linarith⟩).le,
        fun h ↦ by linarith [h.2, hd_eq, hw_eq], ⟨⟨mul_le_mul_of_nonneg_left
          ((logisticPos_strictMono hlam).monotone (hc_eq ▸ hxw.le)) (div_pos hkm hkdm).le,
          hd_eq ▸ le_rfl⟩, ⟨hc_eq ▸ hxw.le, hd_eq ▸ le_rfl⟩⟩⟩
    · have hw_eq : w = pStar.2 + δ := by dsimp [w]; simp [not_lt.mpr hlt.le]
      have hwx : w < x_other := by
        rw [hw_eq]; linarith [min_le_right (min (η₁ / 2) (δ₀ / 2)) (|x_other - pStar.2| / 2),
          abs_of_pos (sub_pos.mpr hlt)]
      have hc_eq : c = w := min_eq_right hwx.le
      have hd_eq : d = x_other := max_eq_left hwx.le
      refine ⟨hc_eq ▸ (hs w ⟨by rw [hw_eq]; linarith, hwx⟩).le, hd_eq ▸ hx_other.symm.le,
        fun h ↦ by linarith [h.1, hc_eq, hw_eq], ⟨⟨hc_eq ▸ le_rfl, mul_le_mul_of_nonneg_left
          ((logisticPos_strictMono hlam).monotone (hd_eq ▸ hwx.le)) (div_pos hkm hkdm).le⟩,
          ⟨hc_eq ▸ le_rfl, hd_eq ▸ hwx.le⟩⟩⟩
  have hinv := autoregLogistic_invariant_nested_box (c := c) (d := d) hkm hkdm hkp hkdp hlam
    hbox.1 hbox.2.1
  set y : ℝ × ℝ := ((km / kdm) * logisticPos theta lam w, w)
  obtain ⟨p, hp, _⟩ :=
    existsUnique_globalForwardODESol_autoregLogisticField km kdm kp kdp lam theta y
  obtain ⟨q, hq0, hlim⟩ := forall_tendsto_equilibrium_autoregLogisticField
    hkm hkdm hkp hkdp hlam htheta (hp.apply_zero.symm ▸ hp)
  have hq_box : q ∈ Icc ((km / kdm) * logisticPos theta lam c)
      ((km / kdm) * logisticPos theta lam d) ×ˢ Icc c d :=
    (isClosed_Icc.prod isClosed_Icc).mem_of_tendsto hlim
      ((eventually_ge_atTop (0 : ℝ)).mono fun t ht ↦ hinv y hbox.2.2.2 p hp t ht)
  have hq2 : q.2 = x_other := by
    have hq_null := (autoregLogisticField_eq_zero_iff lam theta hkdm.ne' hkdp.ne' q).mp hq0
    exact (huniq q.2 hq_null.2.2).elim id fun h ↦ absurd (h ▸ hq_box.2) hbox.2.2.1
  obtain ⟨T₀, hT₀⟩ := Metric.tendsto_atTop.mp hlim (|x_other - pStar.2| / 2)
    (half_pos (abs_sub_pos.mpr hne))
  set T := max T₀ 0
  have h1 := hstay y (mem_univ y) hy_dist p hp T (le_max_right _ _)
  have h2 := hT₀ T (le_max_left _ _)
  have hdist_qp : |x_other - pStar.2| ≤ dist pStar q := by
    rw [← hq2, abs_sub_comm, ← Real.dist_eq, Prod.dist_eq]; exact le_max_right _ _
  linarith [dist_triangle pStar (p T) q, dist_comm (p T) pStar]

/-- **Saddle-node instability (`λ θ > 2`)**: every tangent equilibrium (`α f'(x*) = 1`) is NOT
Lyapunov stable. -/
theorem autoregLogistic_saddleNode_not_isLyapunovStable
    {km kdm kp kdp lam theta : ℝ} (hkm : 0 < km) (hkdm : 0 < kdm) (hkp : 0 < kp)
    (hkdp : 0 < kdp) (hlam : 0 < lam) (htheta : 0 < theta) (hlt : 2 < lam * theta)
    {pStar : ℝ × ℝ} (hpStar : autoregLogisticField km kdm kp kdp lam theta pStar = 0)
    (htan : autoregGain km kdm kp kdp * deriv (logisticPos theta lam) pStar.2 = 1) :
    ¬ ODE.IsLyapunovStableOn (autoregLogisticField km kdm kp kdp lam theta) univ pStar := by
  set α := autoregGain km kdm kp kdp
  have hp_null := (autoregLogisticField_eq_zero_iff lam theta hkdm.ne' hkdp.ne' pStar).mp hpStar
  obtain ⟨z₁, z₂, hz₁, hz₂, hz₁_eq, hz₂_eq, hz₁_uniq, hz₂_uniq, _, hrat_lt⟩ :=
    existsUnique_logisticCritRoots hlt
  have hα_lt : logisticCritAlpha theta z₂ < logisticCritAlpha theta z₁ := by
    rw [logisticCritAlpha_def, logisticCritAlpha_def]; exact mul_lt_mul_of_pos_left hrat_lt htheta
  have htan_iff := (logistic_tangency_iff htheta hlam).mp ⟨hp_null.2.2, htan.symm⟩
  dsimp only at htan_iff
  set z := lam * (pStar.2 - theta)
  have hmem : α = logisticCritAlpha theta z₂ ∨ α = logisticCritAlpha theta z₁ := by
    rcases lt_trichotomy z 0 with hz_neg | hz0 | hz_pos
    · right; have h := hz₁_uniq z hz_neg (by linarith [htan_iff.1])
      rw [h] at htan_iff; exact htan_iff.2.1
    · rw [hz0, Real.exp_zero] at htan_iff; linarith
    · left; have h := hz₂_uniq z hz_pos (by linarith [htan_iff.1])
      rw [h] at htan_iff; exact htan_iff.2.1
  have htwo := logistic_saddleNode_two_equilibria_and_signs
    (alpha := α) htheta hlam hz₁ hz₁_eq hz₂ hz₂_eq
  rcases hmem with hα₂ | hα₁
  · obtain ⟨x_low, _, hxl_tan, hxl_eq, huniq, hsign⟩ := htwo.1 hα₂
    have hz_eq : z = z₂ := hz₂_uniq z (by
      by_contra hle; rcases (not_lt.mp hle).eq_or_lt with h0 | hz_neg
      · rw [h0, Real.exp_zero] at htan_iff; linarith
      · have h1 := hz₁_uniq z hz_neg (by linarith [htan_iff.1])
        rw [h1] at htan_iff; linarith [htan_iff.2.1, hα_lt]) (by linarith [htan_iff.1])
    have hp2_eq : pStar.2 = theta + z₂ / lam := by
      have : lam * (pStar.2 - theta) = z₂ := hz_eq; field_simp [hlam.ne'] at this ⊢; linarith
    exact not_isLyapunovStableOn_of_oneSided_unstable hkm hkdm hkp hkdp hlam htheta hp_null.1
      hxl_eq (hp2_eq ▸ hxl_tan.ne) (fun x hx ↦ hp2_eq ▸ huniq x hx)
      (Or.inl ⟨hp2_eq ▸ hxl_tan, fun x hx ↦ hsign x ⟨hx.1, hp2_eq ▸ hx.2⟩⟩)
  · obtain ⟨x_high, hxt_hi, hxh_eq, huniq, hsign⟩ := htwo.2 hα₁
    have hz_eq : z = z₁ := hz₁_uniq z (by
      by_contra hle; rcases (not_lt.mp hle).eq_or_lt with h0 | hz_pos
      · rw [← h0, Real.exp_zero] at htan_iff; linarith
      · have h2 := hz₂_uniq z hz_pos (by linarith [htan_iff.1])
        rw [h2] at htan_iff; linarith [htan_iff.2.1, hα_lt]) (by linarith [htan_iff.1])
    have hp2_eq : pStar.2 = theta + z₁ / lam := by
      have : lam * (pStar.2 - theta) = z₁ := hz_eq; field_simp [hlam.ne'] at this ⊢; linarith
    exact not_isLyapunovStableOn_of_oneSided_unstable hkm hkdm hkp hkdp hlam htheta hp_null.1
      hxh_eq (hp2_eq ▸ hxt_hi.ne')
        (fun x hx ↦ (huniq x hx).elim (fun h ↦ Or.inr (hp2_eq ▸ h)) Or.inl)
      (Or.inr ⟨hp2_eq ▸ hxt_hi, fun x hx ↦ hsign x ⟨hp2_eq ▸ hx.1, hx.2⟩⟩)

private lemma tangency_at_crit_root {km kdm kp kdp lam theta z : ℝ}
    (hkdm : 0 < kdm) (hkdp : 0 < kdp) (hlam : 0 < lam) (htheta : 0 < theta)
    (hz_eq : 1 + Real.exp z - z = lam * theta)
    (hα : autoregGain km kdm kp kdp = logisticCritAlpha theta z) :
    let pStar : ℝ × ℝ := ((km / kdm) * logisticPos theta lam (theta + z / lam), theta + z / lam)
    autoregLogisticField km kdm kp kdp lam theta pStar = 0 ∧
      autoregGain km kdm kp kdp * deriv (logisticPos theta lam) pStar.2 = 1 := by
  intro pStar
  have hz_tan : lam * (pStar.2 - theta) = z := by
    dsimp [pStar]; rw [add_sub_cancel_left, mul_div_cancel₀ _ hlam.ne']
  have hprod : (1 + Real.exp z) * (1 + Real.exp (-z)) = 2 + Real.exp z + Real.exp (-z) := by
    rw [Real.exp_neg]; field_simp [(Real.exp_pos z).ne']; ring
  have hα_sum : autoregGain km kdm kp kdp = (2 + Real.exp z + Real.exp (-z)) / lam := by
    rw [hα, logisticCritAlpha_def, logisticCritRatio_def, hz_eq]; field_simp [htheta.ne', hlam.ne']
  have hcan := (logistic_tangency_canonical_iff (alpha := autoregGain km kdm kp kdp)
    (x := pStar.2) htheta hlam).mpr ⟨by rw [hz_tan]; linarith [hz_eq],
      by rw [hz_tan, hprod, hα_sum], by rw [hz_tan, hα_sum]⟩
  exact ⟨(autoregLogisticField_eq_zero_iff lam theta hkdm.ne' hkdp.ne' pStar).mpr
    ⟨rfl, by dsimp [pStar]; rw [← mul_assoc, mul_comm (kp / kdp), ← autoregGain_eq_mul_div,
      ← hcan.1], hcan.1⟩, hcan.2.symm⟩

/-- **Existence of the unstable saddle-node equilibrium (`λ θ > 2`)**. -/
theorem autoregLogistic_exists_saddleNode_not_isLyapunovStable
    {km kdm kp kdp lam theta z₁ z₂ : ℝ} (hkm : 0 < km) (hkdm : 0 < kdm) (hkp : 0 < kp)
    (hkdp : 0 < kdp) (hlam : 0 < lam) (htheta : 0 < theta) (hlt : 2 < lam * theta)
    (hz₁_eq : 1 + Real.exp z₁ - z₁ = lam * theta)
    (hz₂_eq : 1 + Real.exp z₂ - z₂ = lam * theta)
    (hα : autoregGain km kdm kp kdp = logisticCritAlpha theta z₂ ∨
      autoregGain km kdm kp kdp = logisticCritAlpha theta z₁) :
    ∃ pStar : ℝ × ℝ,
      autoregLogisticField km kdm kp kdp lam theta pStar = 0 ∧
      autoregGain km kdm kp kdp * deriv (logisticPos theta lam) pStar.2 = 1 ∧
      ¬ ODE.IsLyapunovStableOn (autoregLogisticField km kdm kp kdp lam theta) univ pStar := by
  rcases hα with hα₂ | hα₁
  · obtain ⟨hpStar, htan⟩ := tangency_at_crit_root hkdm hkdp hlam htheta hz₂_eq hα₂
    exact ⟨_, hpStar, htan, autoregLogistic_saddleNode_not_isLyapunovStable
      hkm hkdm hkp hkdp hlam htheta hlt hpStar htan⟩
  · obtain ⟨hpStar, htan⟩ := tangency_at_crit_root hkdm hkdp hlam htheta hz₁_eq hα₁
    exact ⟨_, hpStar, htan, autoregLogistic_saddleNode_not_isLyapunovStable
      hkm hkdm hkp hkdp hlam htheta hlt hpStar htan⟩

/-- **Case-1 counterexample to `cor:autoreg_stability(ii)` (`paper2.tex`, line 817)**. -/
theorem cor_autoreg_stability_cusp_counterexample :
    autoregLogisticField 2 1 1 1 2 1 (1, 1) = 0 ∧
      autoregGain 2 1 1 1 * deriv (logisticPos 1 2) 1 = 1 ∧
      ¬ (autoregGain 2 1 1 1 * deriv (logisticPos 1 2) 1 < 1) ∧
      ODE.IsAsympStableOn (autoregLogisticField 2 1 1 1 2 1) univ (1, 1) := by
  have hgain : autoregGain 2 1 1 1 = 2 * 1 := by rw [autoregGain_def]; norm_num
  have hcusp := autoregLogistic_cusp_isLocallyAsymptoticallyStable
    (km := 2) (kdm := 1) (kp := 1) (kdp := 1) (lam := 2) (theta := 1)
    (by norm_num) one_pos one_pos one_pos (by norm_num) one_pos (by norm_num) hgain
  rw [show (2 : ℝ) / (2 * 1) = 1 by norm_num] at hcusp
  exact ⟨hcusp.1, hcusp.2.1, by linarith [hcusp.2.1], hcusp.2.2⟩

/-- **Sharp repaired local stability equivalence (`cor:autoreg_stability(ii)`)**. -/
theorem cor_autoreg_stability_local_iff {km kdm kp kdp lam theta : ℝ}
    (hkm : 0 < km) (hkdm : 0 < kdm) (hkp : 0 < kp) (hkdp : 0 < kdp)
    (hlam : 0 < lam) (htheta : 0 < theta) {pStar : ℝ × ℝ}
    (hpStar : autoregLogisticField km kdm kp kdp lam theta pStar = 0) :
    ODE.IsAsympStableOn (autoregLogisticField km kdm kp kdp lam theta) univ pStar ↔
      autoregGain km kdm kp kdp * deriv (logisticPos theta lam) pStar.2 < 1 ∨
        (lam * theta = 2 ∧ autoregGain km kdm kp kdp = 2 * theta) := by
  set α := autoregGain km kdm kp kdp
  have hp_null := (autoregLogisticField_eq_zero_iff lam theta hkdm.ne' hkdp.ne' pStar).mp hpStar
  constructor
  · intro hstab
    rcases lt_trichotomy (α * deriv (logisticPos theta lam) pStar.2) 1 with hlt | heq | hgt
    · exact Or.inl hlt
    · right
      have hcan := (logistic_tangency_canonical_iff htheta hlam).mp ⟨hp_null.2.2, heq.symm⟩
      dsimp only at hcan; have htri := logistic_saddleNode_root_trichotomy htheta hlam
      rcases lt_trichotomy (lam * theta) 2 with hlt2 | heq2 | hgt2
      · exact absurd hcan.1 (htri.1 hlt2 _)
      · have hz0 : lam * (pStar.2 - theta) = 0 := (htri.2.1 heq2).1 _ |>.mp hcan.1
        refine ⟨heq2, ?_⟩
        calc α = (2 + Real.exp (lam * (pStar.2 - theta)) +
              Real.exp (-(lam * (pStar.2 - theta)))) / lam := hcan.2.2
          _ = (2 + Real.exp 0 + Real.exp (-0)) / lam := by rw [hz0]
          _ = 2 * theta := (htri.2.1 heq2).2.2.2.2
      · exact absurd hstab.1 (autoregLogistic_saddleNode_not_isLyapunovStable
          hkm hkdm hkp hkdp hlam htheta hgt2 hpStar heq)
    · exact absurd hstab.1 (autoregLogistic_not_isLyapunovStable_of_deriv_gt hkdm hkdp hpStar hgt).2
  · rintro (hlt | ⟨hcusp, hgain⟩)
    · exact autoregLogistic_isLocallyAsymptoticallyStable_of_deriv_lt hkdm hkdp hpStar hlt
    · have hα : 0 < α := by
        rw [show α = autoregGain km kdm kp kdp from rfl, autoregGain_def]; positivity
      obtain ⟨xStar, _, _, _, hx_uniq, _⟩ :=
        logistic_monostable_unique_and_signs htheta hlam hα (Or.inl hcusp.le)
      have hp2 : pStar.2 = theta := (hx_uniq pStar.2 hp_null.2.2).trans
        (hx_uniq theta (by rw [logisticPos_at_threshold, hgain]; ring)).symm
      rw [show pStar = (km / (2 * kdm), theta) from
        Prod.ext (by rw [hp_null.1, hp2, logisticPos_at_threshold]; ring) hp2]
      exact (autoregLogistic_cusp_isLocallyAsymptoticallyStable
        hkm hkdm hkp hkdp hlam htheta hcusp hgain).2.2

/-! ### 5. Global Monostable Stability and Bistable Phase-Portrait Separation -/

/-- **Global asymptotic stability in the monostable regimes** (`cor:autoreg_stability(iii)`). -/
theorem cor_autoreg_stability_monostable_gas {km kdm kp kdp lam theta : ℝ}
    (hkm : 0 < km) (hkdm : 0 < kdm) (hkp : 0 < kp) (hkdp : 0 < kdp)
    (hlam : 0 < lam) (htheta : 0 < theta)
    (hreg : lam * theta ≤ 2 ∨
      (∃ z₁ z₂ : ℝ, z₁ < 0 ∧ 0 < z₂ ∧
        1 + Real.exp z₁ - z₁ = lam * theta ∧ 1 + Real.exp z₂ - z₂ = lam * theta ∧
        (autoregGain km kdm kp kdp < logisticCritAlpha theta z₂ ∨
          logisticCritAlpha theta z₁ < autoregGain km kdm kp kdp))) :
    ∃ pStar : ℝ × ℝ, autoregLogisticField km kdm kp kdp lam theta pStar = 0 ∧
      (∀ q : ℝ × ℝ, autoregLogisticField km kdm kp kdp lam theta q = 0 → q = pStar) ∧
      IsGloballyAsymptoticallyStableIn
        (autoregLogisticField km kdm kp kdp lam theta) univ pStar := by
  have hα : 0 < autoregGain km kdm kp kdp := by rw [autoregGain_def]; positivity
  obtain ⟨xStar, _, _, hx_eq, hx_uniq, hlo, hhi, _⟩ :=
    logistic_monostable_unique_and_signs htheta hlam hα hreg
  set pStar : ℝ × ℝ := ((km / kdm) * logisticPos theta lam xStar, xStar)
  have hpStar0 : autoregLogisticField km kdm kp kdp lam theta pStar = 0 :=
    (autoregLogisticField_eq_zero_iff lam theta hkdm.ne' hkdp.ne' pStar).mpr
      ⟨rfl, by dsimp [pStar]; rw [← mul_assoc, mul_comm (kp / kdp), ← autoregGain_eq_mul_div,
        ← hx_eq], hx_eq⟩
  have huniq : ∀ q : ℝ × ℝ, autoregLogisticField km kdm kp kdp lam theta q = 0 → q = pStar :=
    fun q hq ↦ let h := (autoregLogisticField_eq_zero_iff _ _ hkdm.ne' hkdp.ne' q).mp hq;
      Prod.ext (by rw [h.1, hx_uniq q.2 h.2.2]) (hx_uniq q.2 h.2.2)
  refine ⟨pStar, hpStar0, huniq, mem_univ pStar,
    isLyapunovStable_of_isLyapunovStableOn_of_lipschitzWith
      (lipschitzWith_autoregLogisticField km kdm kp kdp lam theta) hpStar0
      (isLyapunovStableOn_of_nested_signs hkm hkdm hkp hkdp hlam hlo hhi)
      (fun y ↦ ⟨_, isGlobalForwardODESol_autoregLogisticFlow km kdm kp kdp lam theta y⟩), ?_⟩
  rintro p hp -; obtain ⟨q, hq0, hlim⟩ := forall_tendsto_equilibrium_autoregLogisticField
    hkm hkdm hkp hkdp hlam htheta hp; exact (huniq q hq0) ▸ hlim

private lemma isOpen_stableSet_of_isAsympStableOn {km kdm kp kdp lam theta : ℝ} {x₀ : ℝ × ℝ}
    (hstab : ODE.IsAsympStableOn (autoregLogisticField km kdm kp kdp lam theta) univ x₀) :
    IsOpen (Flow.stableSet (autoregLogisticFlow km kdm kp kdp lam theta) x₀) := by
  let φ := autoregLogisticFlow km kdm kp kdp lam theta
  obtain ⟨δ₀, hδ₀, hattr⟩ := (ODE.isAsympStableOn_iff.mp hstab).2
  have hball_sub : Metric.ball x₀ δ₀ ⊆ Flow.stableSet φ x₀ := fun z hz ↦
    Flow.mem_stableSet.mpr (hattr z (mem_univ z) hz _
      (isGlobalForwardODESol_autoregLogisticFlow km kdm kp kdp lam theta z))
  rw [isOpen_iff_mem_nhds]
  intro y hy
  obtain ⟨T, hT⟩ := eventually_atTop.mp ((Flow.mem_stableSet.mp hy).eventually
    (Metric.ball_mem_nhds x₀ hδ₀))
  exact mem_of_superset (IsOpen.mem_nhds
    (Metric.isOpen_ball.preimage (φ.continuous_toFun T)) (by simpa using hT T le_rfl))
    fun z hz ↦ (Flow.apply_mem_stableSet_iff φ T).mp (hball_sub hz)

private lemma bistable_saddle_stableManifold_and_pos_pt {km kdm kp kdp lam theta : ℝ}
    (p_mid : ℝ × ℝ) (hp1_pos : 0 < p_mid.1) (hp2_pos : 0 < p_mid.2)
    (hp_mid0 : autoregLogisticField km kdm kp kdp lam theta p_mid = 0)
    (hA_det : let A := prodMatrixCLM (autoregLogisticJacobian km kdm kp kdp lam theta p_mid)
      (A (1, 0)).1 * (A (0, 1)).2 - (A (0, 1)).1 * (A (1, 0)).2 < 0) :
    let f := autoregLogisticField km kdm kp kdp lam theta
    let φ := autoregLogisticFlow km kdm kp kdp lam theta
    (∃ P : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ), IsIdempotentElem P ∧
      Commute (prodMatrixCLM (autoregLogisticJacobian km kdm kp kdp lam theta p_mid)) P ∧
      Module.finrank ℝ (LinearMap.range (P : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ))) = 1 ∧
      (∀ n : ℕ, 1 ≤ n → ∃ r > (0 : ℝ), ∃ ρ > (0 : ℝ), ∃ g : (ℝ × ℝ) → (ℝ × ℝ), ∃ C : ℝ≥0,
        LipschitzWith C g ∧ g 0 = 0 ∧ HasFDerivAt g (0 : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) 0 ∧
        (∀ z ∈ closedBall (0 : ℝ × ℝ) ρ, ContDiffAt ℝ n g z) ∧
        (∀ z, P (g z) = 0) ∧ (∀ z, g (P z) = g z) ∧
        {z : ℝ × ℝ | (∃ y : ℝ → ℝ × ℝ,
          IsIntegralCurveOn y (fun _ w ↦ f (p_mid + w)) (Ici 0) ∧
          y 0 = z ∧ MapsTo y (Ici 0) (closedBall 0 r)) ∧ ‖P z‖ ≤ ρ} =
          (fun z ↦ z + g z) '' (Set.range P ∩ closedBall 0 ρ) ∧
        ((fun z ↦ p_mid + (z + g z)) '' (Set.range P ∩ closedBall 0 ρ) ⊆
          Flow.stableSet φ p_mid))) ∧
    (∃ p ∈ Flow.stableSet φ p_mid, p ≠ p_mid ∧ 0 < p.1 ∧ 0 < p.2) := by
  intro f φ
  set A := prodMatrixCLM (autoregLogisticJacobian km kdm kp kdp lam theta p_mid)
  obtain ⟨P, hP, hAP, hP_ne, hQ_ne, ⟨K, α_d, _, hα_d, hs, hu⟩, _⟩ :=
    ODE.exists_planar_saddle_localManifolds_of_det_neg (n := 1) le_rfl
      (contDiff_autoregLogisticField km kdm kp kdp lam theta).contDiffAt
      hp_mid0 (hasFDerivAt_autoregLogisticField km kdm kp kdp lam theta p_mid) hA_det
  have hfinrank : Module.finrank ℝ (LinearMap.range (P : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ))) = 1 := by
    let L : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ) := (P : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ))
    have h1 : 0 < Module.finrank ℝ (LinearMap.range L) := Nat.pos_of_ne_zero fun h0 ↦
      hP_ne (ContinuousLinearMap.ext fun v ↦ by
        have hv : L v ∈ (⊥ : Submodule ℝ (ℝ × ℝ)) :=
          (Submodule.finrank_eq_zero.mp h0) ▸ LinearMap.mem_range_self L v
        change P v = 0; simpa [L] using hv)
    have h2 : 0 < Module.finrank ℝ (LinearMap.ker L) := Nat.pos_of_ne_zero fun h0 ↦ by
      obtain ⟨w, hw⟩ : ∃ w : ℝ × ℝ, w - P w ≠ 0 := by
        by_contra h; push Not at h; exact hQ_ne (ContinuousLinearMap.ext fun w ↦ by simp [h w])
      have hmem : w - P w ∈ LinearMap.ker L := by
        rw [LinearMap.mem_ker]; change P (w - P w) = 0
        rw [map_sub, show P (P w) = (P * P) w from rfl, hP.eq, sub_self]
      rw [Submodule.finrank_eq_zero.mp h0] at hmem; exact hw (by simpa using hmem)
    have hsum : Module.finrank ℝ (LinearMap.range L) + Module.finrank ℝ (LinearMap.ker L) = 2 := by
      simpa [Module.finrank_prod] using LinearMap.finrank_range_add_finrank_ker L
    change Module.finrank ℝ (LinearMap.range L) = 1; omega
  have hgraph : ∀ n : ℕ, 1 ≤ n → ∃ r > (0 : ℝ), ∃ ρ > (0 : ℝ),
      ∃ g : (ℝ × ℝ) → (ℝ × ℝ), ∃ C : ℝ≥0,
        LipschitzWith C g ∧ g 0 = 0 ∧ HasFDerivAt g (0 : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) 0 ∧
        (∀ z ∈ closedBall (0 : ℝ × ℝ) ρ, ContDiffAt ℝ n g z) ∧
        (∀ z, P (g z) = 0) ∧ (∀ z, g (P z) = g z) ∧
        {z : ℝ × ℝ | (∃ y : ℝ → ℝ × ℝ, IsIntegralCurveOn y (fun _ w ↦ f (p_mid + w)) (Ici 0) ∧
            y 0 = z ∧ MapsTo y (Ici 0) (closedBall 0 r)) ∧ ‖P z‖ ≤ ρ} =
          (fun z ↦ z + g z) '' (Set.range P ∩ closedBall 0 ρ) ∧
        ((fun z ↦ p_mid + (z + g z)) '' (Set.range P ∩ closedBall 0 ρ) ⊆
          Flow.stableSet φ p_mid) := fun n hn ↦ by
    obtain ⟨r, hr, ρ, hρ, g, C, hlip, hg0, hgf, hgcd, hPg, hgP, hset, htend⟩ :=
      ContinuousLinearMap.exists_localStableGraph_of_contDiffAt A P hs hu hα_d hP hAP hn
        (contDiff_autoregLogisticField km kdm kp kdp lam theta (m := (n : WithTop ℕ∞))).contDiffAt
        hp_mid0 (hasFDerivAt_autoregLogisticField km kdm kp kdp lam theta p_mid)
    refine ⟨r, hr, ρ, hρ, g, C, hlip, hg0, hgf, hgcd, hPg, hgP, hset, ?_⟩
    rintro _ ⟨u, hu_mem, rfl⟩
    obtain ⟨⟨y, hy_curve, hy0, hy_maps⟩, _⟩ : u + g u ∈ {z : ℝ × ℝ | (∃ y : ℝ → ℝ × ℝ,
        IsIntegralCurveOn y (fun _ w ↦ f (p_mid + w)) (Ici 0) ∧
        y 0 = z ∧ MapsTo y (Ici 0) (closedBall 0 r)) ∧ ‖P z‖ ≤ ρ} := by
      rw [hset]; exact ⟨u, hu_mem, rfl⟩
    have hγ_curve : IsIntegralCurveOn (fun t ↦ p_mid + y t) (fun _ w ↦ f w) (Ici 0) :=
      fun t ht ↦ by simpa only [add_comm] using (hy_curve t ht).const_add p_mid
    have hγ_flow : ∀ t ≥ (0 : ℝ), p_mid + y t = φ t (p_mid + (u + g u)) := fun t ht ↦ by
      have heq := TauCeti.eq_flowOfLipschitz_of_isIntegralCurveOn
        (lipschitzWith_autoregLogisticField km kdm kp kdp lam theta) hγ_curve
        (show uIcc 0 t ⊆ Ici 0 by rw [uIcc_of_le ht]; exact Icc_subset_Ici_self)
      dsimp only [φ]; rw [autoregLogisticFlow_def, hy0] at *; exact heq
    have hlim : Tendsto (fun t ↦ p_mid + y t) atTop (𝓝 p_mid) := by
      simpa using tendsto_const_nhds.add (htend y hy_curve hy_maps)
    exact Flow.mem_stableSet.mpr (hlim.congr' ((eventually_ge_atTop (0 : ℝ)).mono fun t ht ↦
      hγ_flow t ht))
  refine ⟨⟨P, hP, hAP, hfinrank, hgraph⟩, ?_⟩
  obtain ⟨_, _, ρ, hρ, g, C, hlip, hg0, _, _, hPg, _, _, hsub⟩ := hgraph 1 le_rfl
  obtain ⟨v₀, hv₀⟩ : ∃ v₀ : ℝ × ℝ, P v₀ ≠ 0 := by
    by_contra h; push Not at h; exact hP_ne (ContinuousLinearMap.ext fun v ↦ by simpa using h v)
  set w₀ := P v₀; have hw₀_pos : 0 < ‖w₀‖ := norm_pos_iff.mpr hv₀
  set m₀ := min p_mid.1 p_mid.2; have hm₀ : 0 < m₀ := lt_min hp1_pos hp2_pos
  set s := min (ρ / ‖w₀‖) (m₀ / (2 * (1 + (C : ℝ)) * ‖w₀‖))
  have hs_pos : 0 < s := lt_min (div_pos hρ hw₀_pos) (div_pos hm₀ (by positivity))
  set u := s • w₀
  have hu_range : u ∈ Set.range P := ⟨s • v₀, by simp [u, w₀]⟩
  have hu_norm : ‖u‖ = s * ‖w₀‖ := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos hs_pos]
  have hu_ball : u ∈ closedBall (0 : ℝ × ℝ) ρ := by
    rw [mem_closedBall, dist_zero_right, hu_norm]
    exact (mul_le_mul_of_nonneg_right (min_le_left _ _) hw₀_pos.le).trans_eq
      (div_mul_cancel₀ _ hw₀_pos.ne')
  have hgu_norm : ‖g u‖ ≤ (C : ℝ) * ‖u‖ := by
    simpa only [hg0, dist_zero_right] using hlip.dist_le_mul u 0
  have hzug_norm : ‖u + g u‖ < m₀ := by
    have h1 : ‖u + g u‖ ≤ (1 + (C : ℝ)) * ‖u‖ := by linarith [norm_add_le u (g u)]
    have h2 : (1 + (C : ℝ)) * ‖u‖ ≤ m₀ / 2 := by
      rw [hu_norm, show (1 + (C : ℝ)) * (s * ‖w₀‖) = s * ((1 + (C : ℝ)) * ‖w₀‖) by ring]
      calc s * ((1 + (C : ℝ)) * ‖w₀‖)
          ≤ (m₀ / (2 * (1 + (C : ℝ)) * ‖w₀‖)) * ((1 + (C : ℝ)) * ‖w₀‖) :=
            mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)
        _ = m₀ / 2 := by field_simp [show (1 + (C : ℝ)) ≠ 0 by positivity, hw₀_pos.ne']
    linarith
  have hzu_ne : u + g u ≠ 0 := fun h0 ↦ by
    have hPu : P u = u := by
      obtain ⟨v, hv⟩ := hu_range; rw [← hv]; change (P * P) v = P v; rw [hP.eq]
    have hP0 : P (u + g u) = 0 := by rw [h0, map_zero]
    rw [map_add, hPu, hPg u, add_zero] at hP0; exact (smul_ne_zero hs_pos.ne' hv₀) hP0
  refine ⟨p_mid + (u + g u), hsub ⟨u, ⟨hu_range, hu_ball⟩, rfl⟩,
    fun heq ↦ hzu_ne (add_left_cancel (heq.trans (add_zero p_mid).symm)), ?_, ?_⟩
  · have hle1 := (Real.norm_eq_abs _ ▸ norm_fst_le (u + g u)).trans_lt
      (hzug_norm.trans_le (min_le_left _ _))
    rw [Prod.fst_add]; linarith [(abs_lt.mp hle1).1]
  · have hle2 := (Real.norm_eq_abs _ ▸ norm_snd_le (u + g u)).trans_lt
      (hzug_norm.trans_le (min_le_right _ _))
    rw [Prod.snd_add]; linarith [(abs_lt.mp hle2).1]

/-- **Global bistable phase portrait and 1D stable-manifold separatrix**
(`cor:autoreg_stability(iii)`). -/
theorem cor_autoreg_stability_bistable {km kdm kp kdp lam theta z₁ z₂ : ℝ}
    (hkm : 0 < km) (hkdm : 0 < kdm) (hkp : 0 < kp) (hkdp : 0 < kdp)
    (hlam : 0 < lam) (htheta : 0 < theta) (hlt : 2 < lam * theta)
    (hz₁ : z₁ < 0) (hz₁_eq : 1 + Real.exp z₁ - z₁ = lam * theta)
    (hz₂ : 0 < z₂) (hz₂_eq : 1 + Real.exp z₂ - z₂ = lam * theta)
    (hα : autoregGain km kdm kp kdp ∈
      Ioo (logisticCritAlpha theta z₂) (logisticCritAlpha theta z₁)) :
    let f := autoregLogisticField km kdm kp kdp lam theta
    let φ := autoregLogisticFlow km kdm kp kdp lam theta
    let Q : Set (ℝ × ℝ) := {p : ℝ × ℝ | 0 ≤ p.1 ∧ 0 ≤ p.2}
    ∃ p_low p_mid p_high : ℝ × ℝ,
      0 < p_low.1 ∧ 0 < p_low.2 ∧
      p_low.1 < p_mid.1 ∧ p_mid.1 < p_high.1 ∧ p_high.1 < km / kdm ∧
      p_low.2 < p_mid.2 ∧ p_mid.2 < p_high.2 ∧ p_high.2 < autoregGain km kdm kp kdp ∧
      f p_low = 0 ∧ f p_mid = 0 ∧ f p_high = 0 ∧
      (∀ q : ℝ × ℝ, f q = 0 → q = p_low ∨ q = p_mid ∨ q = p_high) ∧
      ODE.IsAsympStableOn f univ p_low ∧ ODE.IsAsympStableOn f univ p_high ∧
      ((autoregLogisticJacobian km kdm kp kdp lam theta p_mid).det < 0 ∧
        ¬ ODE.IsLyapunovStableOn f univ p_mid) ∧
      (∃ P : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ), IsIdempotentElem P ∧
        Commute (prodMatrixCLM (autoregLogisticJacobian km kdm kp kdp lam theta p_mid)) P ∧
        Module.finrank ℝ (LinearMap.range (P : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ))) = 1 ∧
        (∀ n : ℕ, 1 ≤ n → ∃ r > (0 : ℝ), ∃ ρ > (0 : ℝ), ∃ g : (ℝ × ℝ) → (ℝ × ℝ), ∃ C : ℝ≥0,
          LipschitzWith C g ∧ g 0 = 0 ∧ HasFDerivAt g (0 : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) 0 ∧
          (∀ z ∈ closedBall (0 : ℝ × ℝ) ρ, ContDiffAt ℝ n g z) ∧
          (∀ z, P (g z) = 0) ∧ (∀ z, g (P z) = g z) ∧
          {z : ℝ × ℝ | (∃ y : ℝ → ℝ × ℝ,
            IsIntegralCurveOn y (fun _ w ↦ f (p_mid + w)) (Ici 0) ∧
            y 0 = z ∧ MapsTo y (Ici 0) (closedBall 0 r)) ∧ ‖P z‖ ≤ ρ} =
            (fun z ↦ z + g z) '' (Set.range P ∩ closedBall 0 ρ) ∧
          ((fun z ↦ p_mid + (z + g z)) '' (Set.range P ∩ closedBall 0 ρ) ⊆
            Flow.stableSet φ p_mid))) ∧
      (∃ p ∈ Flow.stableSet φ p_mid, p ≠ p_mid ∧ 0 < p.1 ∧ 0 < p.2) ∧
      (let B_low := Flow.stableSet φ p_low ∩ Q; let B_mid := Flow.stableSet φ p_mid ∩ Q
       let B_high := Flow.stableSet φ p_high ∩ Q
       B_low ∪ B_mid ∪ B_high = Q ∧
       Disjoint B_low B_mid ∧ Disjoint B_low B_high ∧ Disjoint B_mid B_high ∧
       p_low ∈ B_low ∧ p_mid ∈ B_mid ∧ p_high ∈ B_high ∧
       IsOpen (Flow.stableSet φ p_low) ∧ IsOpen (Flow.stableSet φ p_high) ∧
       IsOpen ((Subtype.val : Q → ℝ × ℝ) ⁻¹' B_low) ∧
       IsOpen ((Subtype.val : Q → ℝ × ℝ) ⁻¹' B_high) ∧
       closure B_low ∩ B_high = ∅ ∧ closure B_high ∩ B_low = ∅ ∧
       ∀ S ⊆ Q, IsPreconnected S → (S ∩ B_low).Nonempty → (S ∩ B_high).Nonempty →
         (S ∩ B_mid).Nonempty) := by
  intro f φ Q
  obtain ⟨x_low, x_mid, x_high, hxl0, hxlm, hxmh, hxh_lt, hxl_eq, hxm_eq, hxh_eq, huniq,
    hsl_lo, hsl_mid, hsl_hi, _⟩ :=
    logistic_bistable_three_equilibria_slopes htheta hlam hlt hz₁ hz₁_eq hz₂ hz₂_eq hα
  set p_low : ℝ × ℝ := ((km / kdm) * logisticPos theta lam x_low, x_low)
  set p_mid : ℝ × ℝ := ((km / kdm) * logisticPos theta lam x_mid, x_mid)
  set p_high : ℝ × ℝ := ((km / kdm) * logisticPos theta lam x_high, x_high)
  have hmk_eq : ∀ {x : ℝ}, x = autoregGain km kdm kp kdp * logisticPos theta lam x →
      f ((km / kdm) * logisticPos theta lam x, x) = 0 := fun {x} hx ↦
    (autoregLogisticField_eq_zero_iff lam theta hkdm.ne' hkdp.ne' _).mpr
      ⟨rfl, by rw [← mul_assoc, mul_comm (kp / kdp), ← autoregGain_eq_mul_div, ← hx], hx⟩
  have hp_low0 := hmk_eq hxl_eq; have hp_mid0 := hmk_eq hxm_eq; have hp_high0 := hmk_eq hxh_eq
  have hp1_low : 0 < p_low.1 := mul_pos (div_pos hkm hkdm) (logisticPos_pos _ _ _)
  have hp1_lm : p_low.1 < p_mid.1 :=
    mul_lt_mul_of_pos_left (logisticPos_strictMono hlam hxlm) (div_pos hkm hkdm)
  have hp1_mh : p_mid.1 < p_high.1 :=
    mul_lt_mul_of_pos_left (logisticPos_strictMono hlam hxmh) (div_pos hkm hkdm)
  have hp1_hi : p_high.1 < km / kdm := by
    simpa only [mul_one] using
      mul_lt_mul_of_pos_left (logisticPos_lt_one theta lam x_high) (div_pos hkm hkdm)
  have hp_uniq : ∀ q : ℝ × ℝ, f q = 0 → q = p_low ∨ q = p_mid ∨ q = p_high := fun q hq ↦ by
    have hq_null := (autoregLogisticField_eq_zero_iff lam theta hkdm.ne' hkdp.ne' q).mp hq
    rcases huniq q.2 hq_null.2.2 with h | h | h
    · exact Or.inl (Prod.ext (by rw [hq_null.1, h]) h)
    · exact Or.inr (Or.inl (Prod.ext (by rw [hq_null.1, h]) h))
    · exact Or.inr (Or.inr (Prod.ext (by rw [hq_null.1, h]) h))
  have hstab_low :=
    autoregLogistic_isLocallyAsymptoticallyStable_of_deriv_lt hkdm hkdp hp_low0 hsl_lo
  have hstab_high :=
    autoregLogistic_isLocallyAsymptoticallyStable_of_deriv_lt hkdm hkdp hp_high0 hsl_hi
  have hsad_mid := autoregLogistic_not_isLyapunovStable_of_deriv_gt hkdm hkdp hp_mid0 hsl_mid
  have hA_det : let A := prodMatrixCLM (autoregLogisticJacobian km kdm kp kdp lam theta p_mid)
      (A (1, 0)).1 * (A (0, 1)).2 - (A (0, 1)).1 * (A (1, 0)).2 < 0 := by
    have heq : (prodMatrixCLM (autoregLogisticJacobian km kdm kp kdp lam theta p_mid) (1, 0)).1 *
        (prodMatrixCLM (autoregLogisticJacobian km kdm kp kdp lam theta p_mid) (0, 1)).2 -
        (prodMatrixCLM (autoregLogisticJacobian km kdm kp kdp lam theta p_mid) (0, 1)).1 *
        (prodMatrixCLM (autoregLogisticJacobian km kdm kp kdp lam theta p_mid) (1, 0)).2 =
        (autoregLogisticJacobian km kdm kp kdp lam theta p_mid).det := by
      simp [autoregLogisticJacobian_apply, Matrix.det_fin_two]
    dsimp only; rw [heq]; exact hsad_mid.1
  obtain ⟨hmani, hp_pos_pt⟩ := bistable_saddle_stableManifold_and_pos_pt p_mid
    (hp1_low.trans hp1_lm) (hxl0.trans hxlm) hp_mid0 hA_det
  let B_low := Flow.stableSet φ p_low ∩ Q; let B_mid := Flow.stableSet φ p_mid ∩ Q
  let B_high := Flow.stableSet φ p_high ∩ Q
  have hp_lm_ne : p_low ≠ p_mid := fun h ↦ by linarith [congrArg Prod.snd h]
  have hp_lh_ne : p_low ≠ p_high := fun h ↦ by linarith [congrArg Prod.snd h]
  have hp_mh_ne : p_mid ≠ p_high := fun h ↦ by linarith [congrArg Prod.snd h]
  have hcov : B_low ∪ B_mid ∪ B_high = Q := by
    ext y; refine ⟨fun hy ↦ ?_, fun hy ↦ ?_⟩
    · rcases hy with (⟨_, hyQ⟩ | ⟨_, hyQ⟩) | ⟨_, hyQ⟩ <;> exact hyQ
    · obtain ⟨q, hq0, hlim⟩ := forall_tendsto_equilibrium_autoregLogisticField
        hkm hkdm hkp hkdp hlam htheta
        (isGlobalForwardODESol_autoregLogisticFlow km kdm kp kdp lam theta y)
      rcases hp_uniq q hq0 with rfl | rfl | rfl
      · exact Or.inl (Or.inl ⟨Flow.mem_stableSet.mpr hlim, hy⟩)
      · exact Or.inl (Or.inr ⟨Flow.mem_stableSet.mpr hlim, hy⟩)
      · exact Or.inr ⟨Flow.mem_stableSet.mpr hlim, hy⟩
  have hself : ∀ {q : ℝ × ℝ}, f q = 0 → q ∈ Flow.stableSet φ q := fun {q} hq ↦
    Flow.self_mem_stableSet_iff.mpr ((TauCeti.forall_flowOfLipschitz_eq_self_iff
      (lipschitzWith_autoregLogisticField km kdm kp kdp lam theta) q).mpr hq)
  have hOpen_low := isOpen_stableSet_of_isAsympStableOn hstab_low
  have hOpen_high := isOpen_stableSet_of_isAsympStableOn hstab_high
  refine ⟨p_low, p_mid, p_high, hp1_low, hxl0, hp1_lm, hp1_mh, hp1_hi, hxlm, hxmh, hxh_lt,
    hp_low0, hp_mid0, hp_high0, hp_uniq, hstab_low, hstab_high, hsad_mid, hmani, hp_pos_pt, hcov,
    (Flow.disjoint_stableSet hp_lm_ne).mono inter_subset_left inter_subset_left,
    (Flow.disjoint_stableSet hp_lh_ne).mono inter_subset_left inter_subset_left,
    (Flow.disjoint_stableSet hp_mh_ne).mono inter_subset_left inter_subset_left,
    ⟨hself hp_low0, hp1_low.le, hxl0.le⟩,
    ⟨hself hp_mid0, (hp1_low.trans hp1_lm).le, (hxl0.trans hxlm).le⟩,
    ⟨hself hp_high0, (hp1_low.trans (hp1_lm.trans hp1_mh)).le, (hxl0.trans (hxlm.trans hxmh)).le⟩,
    hOpen_low, hOpen_high,
    by rw [show (Subtype.val : Q → ℝ × ℝ) ⁻¹' B_low =
        (Subtype.val : Q → ℝ × ℝ) ⁻¹' Flow.stableSet φ p_low from
        Set.ext fun ⟨_, hx⟩ ↦ and_iff_left hx]
       exact hOpen_low.preimage continuous_subtype_val,
    by rw [show (Subtype.val : Q → ℝ × ℝ) ⁻¹' B_high =
        (Subtype.val : Q → ℝ × ℝ) ⁻¹' Flow.stableSet φ p_high from
        Set.ext fun ⟨_, hx⟩ ↦ and_iff_left hx]
       exact hOpen_high.preimage continuous_subtype_val,
    ((Flow.disjoint_stableSet hp_lh_ne).mono_left inter_subset_left |>.closure_left
      hOpen_high |>.mono_right inter_subset_left).inter_eq,
    ((Flow.disjoint_stableSet hp_lh_ne.symm).mono_left inter_subset_left |>.closure_left
      hOpen_low |>.mono_right inter_subset_left).inter_eq,
    fun S hSQ hS_conn hS_lo hS_hi ↦ ?_⟩
  by_contra hno
  have hS_sub : S ⊆ Flow.stableSet φ p_low ∪ Flow.stableSet φ p_high := fun x hxS ↦ by
    rcases hcov.symm ▸ hSQ hxS with (hx1 | hx2) | hx3
    · exact Or.inl hx1.1
    · exact absurd ⟨x, hxS, hx2⟩ hno
    · exact Or.inr hx3.1
  obtain ⟨w_lo, hw_loS, hw_loB⟩ := hS_lo; obtain ⟨w_hi, hw_hiS, hw_hiB⟩ := hS_hi
  have hS_in_lo := hS_conn.subset_left_of_subset_union hOpen_low hOpen_high
    (Flow.disjoint_stableSet hp_lh_ne) hS_sub ⟨w_lo, hw_loS, hw_loB.1⟩
  exact (Flow.disjoint_stableSet hp_lh_ne).notMem_of_mem_left (hS_in_lo hw_hiS) hw_hiB.1

end Papers.arxiv_2605_01056
