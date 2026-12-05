module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pansheng Li, Dongling Wang, "Pointwise
   Monotonicity of the Allen--Cahn Flow and Dynamical Limitations of Energy-Stable Schemes",
   arXiv:2609.19023 (v1), https://arxiv.org/abs/2609.19023. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2609_19023.Defs
public import Papers.arxiv_2609_19023.MaximumPrinciples
public import Papers.arxiv_2609_19023.ExactFlow
public import Papers.arxiv_2609_19023.HomogeneousODE

import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Continuous Dependence of the Exact Allen--Cahn Flow on Spatial Perturbations

Perturbation admissibility, uniform convergence helpers, and $O(|\delta|)$ continuous dependence
estimates for classical solutions of the Allen--Cahn equation starting from spatially perturbed
homogeneous states $u^0_\delta = \overline{u}_0 + \delta \psi$ (Section 4.5, Equations
(4.46)–(4.47) of Pansheng Li and Dongling Wang, *Pointwise Monotonicity of the Allen--Cahn Flow
and Dynamical Limitations of Energy-Stable Schemes*, `arXiv:2609.19023v1`).

## Main declarations

* `perturbedInitial`: spatially perturbed initial datum
  $u^0_\delta(x) = \overline{u}_0 + \delta \psi(x)$.
* `common_perturbation_admissible`: admissibility $u^0_\delta \in \mathcal{A}_\varepsilon^+$ and
  nonvanishing Laplacian $\Delta u^0_\delta \not\equiv 0$ for small $\delta \ne 0$ (Equations
  (4.46)–(4.47)).
* `eventually_punctured_of_tendstoUniformlyOn_const`, `tendstoUniformlyOn_const_of_punctured`,
  `persist_strict_lt_of_tendstoUniformlyOn`: punctured-neighborhood uniform convergence utilities.
* `exact_allenCahn_continuous_dependence`: uniform $O(|\delta|)$ stability of
  $u_\delta(\cdot, \tau)$ around $\overline{u}(\tau)$ and uniform $O(|\delta|)$ convergence
  $\Delta u_\delta(\cdot, \tau) \to 0$ on $\overline{\Omega}$ as $\delta \to 0$, $\delta \ne 0$.
-/

namespace Papers.arxiv_2609_19023

open Filter Topology
open scoped InnerProductSpace

/-! ### Private boundary-extension and quantitative stability helpers -/

private theorem sol_contDiff_space {d : ℕ} {ε T : ℝ} {B : DomainSetting d}
    {u₀ : EuclidSpace d → ℝ} {u : ℝ → EuclidSpace d → ℝ}
    (hu : IsExactAllenCahnSol ε B u₀ u T) {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    ContDiff ℝ 2 (u t) :=
  (hu.compat t ht).contDiff

private theorem sol_vel_contDiff_space {d : ℕ} {ε T : ℝ} {B : DomainSetting d}
    {u₀ : EuclidSpace d → ℝ} {u : ℝ → EuclidSpace d → ℝ}
    (hu : IsExactAllenCahnSol ε B u₀ u T) {t : ℝ} (ht : t ∈ Set.Ioo 0 T) :
    ContDiff ℝ 2 (fun x ↦ deriv (fun s ↦ u s x) t) :=
  (hu.vel_compat t ht).contDiff

private theorem sol_deriv_eq_residual_closed {d : ℕ} {ε T : ℝ}
    {B : DomainSetting d} {u₀ : EuclidSpace d → ℝ} {u : ℝ → EuclidSpace d → ℝ}
    (hu : IsExactAllenCahnSol ε B u₀ u T) {t : ℝ} (ht : t ∈ Set.Ioc 0 T)
    {x : EuclidSpace d} (hx : x ∈ B.closedDomain) :
    deriv (fun s ↦ u s x) t = allenCahnResidual ε (u t) x := by
  have hcd := sol_contDiff_space hu (Set.Ioc_subset_Icc_self ht)
  have hcont_lhs : ContinuousOn (fun y ↦ deriv (fun s ↦ u s y) t) B.closedDomain :=
    hu.vel_cont.comp (continuous_const.prodMk continuous_id).continuousOn
      fun y hy ↦ Set.mk_mem_prod (Set.Ioc_subset_Icc_self ht) hy
  have hcont_rhs : ContinuousOn (allenCahnResidual ε (u t)) B.closedDomain :=
    (hcd.continuous_laplacian.add (continuous_const.mul
      (hcd.continuous.sub (hcd.continuous.pow 3)))).continuousOn
  have heq_open : Set.EqOn (fun y ↦ deriv (fun s ↦ u s y) t)
      (allenCahnResidual ε (u t)) B.openDomain :=
    fun y hy ↦ (hu.pde t ht y hy).deriv
  have hsub : B.openDomain ⊆ B.closedDomain := openDomain_subset_closedDomain B
  have hcl : B.closedDomain ⊆ closure B.openDomain := by
    rw [closure_openDomain_eq]
  exact heq_open.of_subset_closure hcont_lhs hcont_rhs hsub hcl hx

private theorem sol_hasDerivAt_closed {d : ℕ} {ε T : ℝ} {B : DomainSetting d}
    {u₀ : EuclidSpace d → ℝ} {u : ℝ → EuclidSpace d → ℝ}
    (hu : IsExactAllenCahnSol ε B u₀ u T) {t : ℝ} (ht : t ∈ Set.Ioo 0 T)
    {x : EuclidSpace d} (hx : x ∈ B.closedDomain) :
    HasDerivAt (fun s ↦ u s x) (allenCahnResidual ε (u t) x) t := by
  have hd := hasDerivAt_of_openDomain_of_continuousOn
    (g := u) (g' := fun s y ↦ deriv (fun r ↦ u r y) s) hu.cont hu.vel_cont
    (fun s hs y hy ↦ by
      have hp := hu.pde s (Set.Ioo_subset_Ioc_self hs) y hy
      rwa [← hp.deriv] at hp) ht hx
  rwa [sol_deriv_eq_residual_closed hu (Set.Ioo_subset_Ioc_self ht) hx] at hd

private theorem sol_vel_hasDerivAt_closed {d : ℕ} {ε T : ℝ}
    {B : DomainSetting d} {u₀ : EuclidSpace d → ℝ} {u : ℝ → EuclidSpace d → ℝ}
    (hu : IsExactAllenCahnSol ε B u₀ u T) {t : ℝ} (ht : t ∈ Set.Ioo 0 T)
    {x : EuclidSpace d} (hx : x ∈ B.closedDomain) :
    HasDerivAt (fun r ↦ deriv (fun s ↦ u s x) r)
      (laplacianE (fun y ↦ deriv (fun s ↦ u s y) t) x +
        (1 / ε ^ 2) * (1 - 3 * (u t x) ^ 2) * deriv (fun s ↦ u s x) t) t := by
  let a : ℝ := t / 2
  let b : ℝ := (t + T) / 2
  have ha : 0 < a := half_pos ht.1
  have hb : b < T := by dsimp [b]; linarith [ht.2]
  have hat : a < t := half_lt_self ht.1
  have htb : t < b := by dsimp [b]; linarith [ht.2]
  let v_sh : ℝ → EuclidSpace d → ℝ := fun τ y ↦ deriv (fun s ↦ u s y) (a + τ)
  let vt_sh : ℝ → EuclidSpace d → ℝ := fun τ y ↦
    deriv (fun r ↦ deriv (fun s ↦ u s y) r) (a + τ)
  have hsub_Ioo : ∀ τ ∈ Set.Icc 0 (b - a), a + τ ∈ Set.Ioo 0 T :=
    fun τ hτ ↦ ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
  have hv_cont_sh : ContinuousOn (Function.uncurry v_sh)
      (Set.Icc 0 (b - a) ×ˢ B.closedDomain) :=
    hu.vel_cont.comp ((continuous_const.add continuous_fst).prodMk continuous_snd).continuousOn
      fun p hp ↦ Set.mk_mem_prod (Set.Ioo_subset_Icc_self (hsub_Ioo p.1 hp.1)) hp.2
  have hvt_cont_sh : ContinuousOn (Function.uncurry vt_sh)
      (Set.Icc 0 (b - a) ×ˢ B.closedDomain) :=
    hu.vel_dt_cont.comp ((continuous_const.add continuous_fst).prodMk continuous_snd).continuousOn
      fun p hp ↦ Set.mk_mem_prod (hsub_Ioo p.1 hp.1) hp.2
  have hτ₀ : t - a ∈ Set.Ioo 0 (b - a) := ⟨by linarith, by linarith⟩
  have hd_sh : HasDerivAt (fun τ ↦ v_sh τ x) (vt_sh (t - a) x) (t - a) := by
    refine hasDerivAt_of_openDomain_of_continuousOn hv_cont_sh hvt_cont_sh ?_ hτ₀ hx
    intro τ hτ y hy
    have hτ_Ioo : a + τ ∈ Set.Ioo 0 T := hsub_Ioo τ (Set.Ioo_subset_Icc_self hτ)
    have hshift : HasDerivAt (fun s ↦ a + s) 1 τ := by
      simpa using (hasDerivAt_id τ).const_add a
    have hd := (hu.vel_diff (a + τ) hτ_Ioo y hy).hasDerivAt.scomp τ hshift
    convert hd using 1
    · rfl
    · simp [vt_sh]
  have hback : HasDerivAt (fun r ↦ r - a) 1 t := by
    simpa using (hasDerivAt_id t).sub_const a
  have hd_t : HasDerivAt (fun r ↦ deriv (fun s ↦ u s x) r)
      (deriv (fun r ↦ deriv (fun s ↦ u s x) r) t) t := by
    have h1 := hd_sh.comp t hback
    have heq_fn : ((fun τ ↦ v_sh τ x) ∘ fun r ↦ r - a) =
        fun r ↦ deriv (fun s ↦ u s x) r := by
      ext r
      simp [v_sh, add_sub_cancel]
    have heq_val : vt_sh (t - a) x * 1 = deriv (fun r ↦ deriv (fun s ↦ u s x) r) t := by
      simp [vt_sh, add_sub_cancel]
    rw [heq_fn, heq_val] at h1
    exact h1
  have hcd_u := sol_contDiff_space hu (Set.Ioo_subset_Icc_self ht)
  have hcd_v := sol_vel_contDiff_space hu ht
  have hcont_lhs : ContinuousOn (fun y ↦ deriv (fun r ↦ deriv (fun s ↦ u s y) r) t)
      B.closedDomain :=
    hu.vel_dt_cont.comp (continuous_const.prodMk continuous_id).continuousOn
      fun y hy ↦ Set.mk_mem_prod ht hy
  have hcont_rhs : ContinuousOn (fun y ↦
      laplacianE (fun z ↦ deriv (fun s ↦ u s z) t) y +
        (1 / ε ^ 2) * (1 - 3 * (u t y) ^ 2) * deriv (fun s ↦ u s y) t) B.closedDomain :=
    (hcd_v.continuous_laplacian.add
      ((continuous_const.mul (continuous_const.sub
        (continuous_const.mul (hcd_u.continuous.pow 2)))).mul hcd_v.continuous)).continuousOn
  have heq_open : Set.EqOn
      (fun y ↦ deriv (fun r ↦ deriv (fun s ↦ u s y) r) t)
      (fun y ↦ laplacianE (fun z ↦ deriv (fun s ↦ u s z) t) y +
        (1 / ε ^ 2) * (1 - 3 * (u t y) ^ 2) * deriv (fun s ↦ u s y) t)
      B.openDomain :=
    fun y hy ↦ hu.vel_pde t ht y hy
  have hsub : B.openDomain ⊆ B.closedDomain := openDomain_subset_closedDomain B
  have hcl : B.closedDomain ⊆ closure B.openDomain := by
    rw [closure_openDomain_eq]
  have hpde_x := heq_open.of_subset_closure hcont_lhs hcont_rhs hsub hcl hx
  dsimp only at hpde_x
  rwa [hpde_x] at hd_t

public section

/-! ### 1. Common Nonhomogeneous Perturbation Admissibility (Equations (4.46)–(4.47)) -/

/-- Spatially perturbed initial datum $u^0_\delta(x) = \overline{u}_0 + \delta \psi(x)$
(Section 4.5). -/
@[expose] def perturbedInitial {d : ℕ} (ubar₀ : ℝ) (ψ : EuclidSpace d → ℝ) (δ : ℝ) :
    EuclidSpace d → ℝ :=
  fun x ↦ ubar₀ + δ * ψ x

@[simp]
theorem perturbedInitial_apply {d : ℕ} (ubar₀ : ℝ) (ψ : EuclidSpace d → ℝ) (δ : ℝ)
    (x : EuclidSpace d) :
    perturbedInitial ubar₀ ψ δ x = ubar₀ + δ * ψ x :=
  rfl

theorem perturbedInitial_def {d : ℕ} (ubar₀ : ℝ) (ψ : EuclidSpace d → ℝ) (δ : ℝ) :
    perturbedInitial ubar₀ ψ δ = fun x ↦ ubar₀ + δ * ψ x :=
  rfl

theorem perturbedInitial_isBoundaryCompatible {d : ℕ} {B : DomainSetting d} (ubar₀ : ℝ)
    {ψ : EuclidSpace d → ℝ} (hψ : IsBoundaryCompatible B ψ) (δ : ℝ) :
    IsBoundaryCompatible B (perturbedInitial ubar₀ ψ δ) := by
  have heq : perturbedInitial ubar₀ ψ δ = (fun _ ↦ ubar₀) + δ • ψ := by
    ext x; simp [smul_eq_mul]
  rw [heq]
  exact isBoundaryCompatible_add (isBoundaryCompatible_const B ubar₀)
    (isBoundaryCompatible_smul δ hψ)

theorem laplacianE_perturbedInitial {d : ℕ} {B : DomainSetting d} (ubar₀ : ℝ)
    {ψ : EuclidSpace d → ℝ} (hψ : IsBoundaryCompatible B ψ) (δ : ℝ) (x : EuclidSpace d) :
    laplacianE (perturbedInitial ubar₀ ψ δ) x = δ * laplacianE ψ x := by
  have heq : perturbedInitial ubar₀ ψ δ = (fun _ ↦ ubar₀) + δ • ψ := by
    ext y; simp [smul_eq_mul]
  rw [heq, laplacianE_add, laplacianE_const, zero_add, laplacianE_smul]
  · exact hψ.contDiff.contDiffAt
  · exact contDiff_const.contDiffAt
  · exact (hψ.contDiff.const_smul δ).contDiffAt

private theorem perturbedInitial_residual_sub_bound {d : ℕ} {ε ubar₀ M₀ M₂ δ : ℝ}
    {B : DomainSetting d} {ψ : EuclidSpace d → ℝ}
    (hε : 0 < ε) (hubar₀ : ubar₀ ∈ Set.Ioo (0 : ℝ) 1)
    (hψ_compat : IsBoundaryCompatible B ψ)
    (hM₀ : ∀ x ∈ B.closedDomain, |ψ x| ≤ M₀)
    (hM₂ : ∀ x ∈ B.closedDomain, |laplacianE ψ x| ≤ M₂)
    (hδ1 : |δ| ≤ 1) {x : EuclidSpace d} (hx : x ∈ B.closedDomain) :
    |allenCahnResidual ε (perturbedInitial ubar₀ ψ δ) x -
      (1 / ε ^ 2) * (ubar₀ - ubar₀ ^ 3)| ≤
      (M₂ + (1 / ε ^ 2) * M₀ * (1 + 3 * ubar₀ ^ 2 + 3 * ubar₀ * M₀ + M₀ ^ 2) + 1) * |δ| := by
  have hM₀_nn : 0 ≤ M₀ := (abs_nonneg _).trans (hM₀ x hx)
  have hM₂_nn : 0 ≤ M₂ := (abs_nonneg _).trans (hM₂ x hx)
  have hubar₀_pos : 0 < ubar₀ := hubar₀.1
  let C_res : ℝ := M₂ + (1 / ε ^ 2) * M₀ * (1 + 3 * ubar₀ ^ 2 + 3 * ubar₀ * M₀ + M₀ ^ 2) + 1
  have hid : allenCahnResidual ε (perturbedInitial ubar₀ ψ δ) x -
      (1 / ε ^ 2) * (ubar₀ - ubar₀ ^ 3) =
      δ * laplacianE ψ x + (1 / ε ^ 2) * (δ * ψ x) *
        (1 - 3 * ubar₀ ^ 2 - 3 * ubar₀ * (δ * ψ x) - (δ * ψ x) ^ 2) := by
    rw [allenCahnResidual_apply, laplacianE_perturbedInitial ubar₀ hψ_compat δ x,
      perturbedInitial_apply]; ring
  rw [hid]
  have hδψ : |δ * ψ x| ≤ M₀ := by
    rw [abs_mul]; nlinarith [hM₀ x hx, abs_nonneg δ, abs_nonneg (ψ x)]
  have hpoly : |1 - 3 * ubar₀ ^ 2 - 3 * ubar₀ * (δ * ψ x) - (δ * ψ x) ^ 2| ≤
      1 + 3 * ubar₀ ^ 2 + 3 * ubar₀ * M₀ + M₀ ^ 2 := by
    have ha : |3 * ubar₀ ^ 2| = 3 * ubar₀ ^ 2 := abs_of_nonneg (by positivity)
    have hb : |3 * ubar₀ * (δ * ψ x)| ≤ 3 * ubar₀ * M₀ := by
      rw [abs_mul, abs_of_nonneg (by linarith [hubar₀.1])]; nlinarith [hubar₀.1]
    have hc : |(δ * ψ x) ^ 2| ≤ M₀ ^ 2 := by
      rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) hδψ 2
    linarith [abs_sub (1 - 3 * ubar₀ ^ 2 - 3 * ubar₀ * (δ * ψ x)) ((δ * ψ x) ^ 2),
      abs_sub (1 - 3 * ubar₀ ^ 2) (3 * ubar₀ * (δ * ψ x)), abs_sub (1 : ℝ) (3 * ubar₀ ^ 2),
      (abs_one : |(1 : ℝ)| = 1)]
  have h1 : |δ * laplacianE ψ x| ≤ |δ| * M₂ := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hM₂ x hx) (abs_nonneg δ)
  have h2 : |(1 / ε ^ 2) * (δ * ψ x) *
      (1 - 3 * ubar₀ ^ 2 - 3 * ubar₀ * (δ * ψ x) - (δ * ψ x) ^ 2)| ≤
      |δ| * ((1 / ε ^ 2) * M₀ * (1 + 3 * ubar₀ ^ 2 + 3 * ubar₀ * M₀ + M₀ ^ 2)) := by
    rw [abs_mul, abs_mul, abs_of_pos (one_div_pos.mpr (sq_pos_of_pos hε))]
    have h3 : |δ * ψ x| ≤ |δ| * M₀ := by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hM₀ x hx) (abs_nonneg δ)
    calc (1 / ε ^ 2) * |δ * ψ x| *
          |1 - 3 * ubar₀ ^ 2 - 3 * ubar₀ * (δ * ψ x) - (δ * ψ x) ^ 2|
        ≤ (1 / ε ^ 2) * (|δ| * M₀) *
            (1 + 3 * ubar₀ ^ 2 + 3 * ubar₀ * M₀ + M₀ ^ 2) :=
          mul_le_mul (mul_le_mul_of_nonneg_left h3 (by positivity)) hpoly (abs_nonneg _)
            (by positivity)
      _ = |δ| * ((1 / ε ^ 2) * M₀ * (1 + 3 * ubar₀ ^ 2 + 3 * ubar₀ * M₀ + M₀ ^ 2)) := by ring
  have := abs_add_le (δ * laplacianE ψ x)
    ((1 / ε ^ 2) * (δ * ψ x) * (1 - 3 * ubar₀ ^ 2 - 3 * ubar₀ * (δ * ψ x) - (δ * ψ x) ^ 2))
  nlinarith [abs_nonneg δ]

/-- **Equations (4.46)–(4.47) (`common_perturbation_admissible`)**: For any $\varepsilon > 0$,
$\overline{u}_0 \in (0, 1)$, and boundary-compatible $\psi \in C^2(\overline{\Omega})$ with
$\Delta \psi \not\equiv 0$ on $\overline{\Omega}$, $u^0_\delta = \overline{u}_0 + \delta\psi$
converges uniformly to $\overline{u}_0$, $\mathcal{R}_\varepsilon(u^0_\delta)$ converges
uniformly to $\varepsilon^{-2}\overline{u}_0(1 - \overline{u}_0^2) > 0$, and there exists
$\delta_{\mathrm{adm}} > 0$ such that $u^0_\delta \in \mathcal{A}_\varepsilon^+$ with
$\Delta u^0_\delta \not\equiv 0$ whenever $0 < |\delta| < \delta_{\mathrm{adm}}$. -/
theorem common_perturbation_admissible {d : ℕ} {ε ubar₀ : ℝ} {B : DomainSetting d}
    {ψ : EuclidSpace d → ℝ} (hε : 0 < ε) (hubar₀ : ubar₀ ∈ Set.Ioo (0 : ℝ) 1)
    (hψ_compat : IsBoundaryCompatible B ψ)
    (hψ_lap : ∃ x₀ ∈ B.closedDomain, laplacianE ψ x₀ ≠ 0) :
    TendstoUniformlyOn (perturbedInitial ubar₀ ψ) (fun _ ↦ ubar₀) (𝓝 0) B.closedDomain ∧
    TendstoUniformlyOn (fun δ ↦ allenCahnResidual ε (perturbedInitial ubar₀ ψ δ))
      (fun _ ↦ (1 / ε ^ 2) * (ubar₀ - ubar₀ ^ 3)) (𝓝 0) B.closedDomain ∧
    ∃ δ_adm > 0, ∀ δ : ℝ, 0 < |δ| → |δ| < δ_adm →
      AdmissiblePos ε B (perturbedInitial ubar₀ ψ δ) ∧
      ∃ x₀ ∈ B.closedDomain, laplacianE (perturbedInitial ubar₀ ψ δ) x₀ ≠ 0 := by
  have hψ_cd : ContDiff ℝ 2 ψ := hψ_compat.contDiff
  have hK := isCompact_closedDomain B
  have hne := nonempty_closedDomain B
  obtain ⟨M₀, hM₀⟩ := hK.exists_bound_of_continuousOn hψ_cd.continuous.continuousOn
  simp only [Real.norm_eq_abs] at hM₀
  have hM₀_nn : 0 ≤ M₀ := (abs_nonneg _).trans (hM₀ _ hne.some_mem)
  obtain ⟨M₂, hM₂⟩ := hK.exists_bound_of_continuousOn hψ_cd.continuous_laplacian.continuousOn
  simp only [Real.norm_eq_abs] at hM₂
  have hM₂_nn : 0 ≤ M₂ := (abs_nonneg _).trans (hM₂ _ hne.some_mem)
  have hubar₀_pos : 0 < ubar₀ := hubar₀.1
  let C_u : ℝ := M₀ + 1
  let C_res : ℝ := M₂ + (1 / ε ^ 2) * M₀ * (1 + 3 * ubar₀ ^ 2 + 3 * ubar₀ * M₀ + M₀ ^ 2) + 1
  have hCu_pos : 0 < C_u := by dsimp only [C_u]; positivity
  have hCres_pos : 0 < C_res := by dsimp only [C_res]; positivity
  have hres_lip : ∀ δ : ℝ, |δ| ≤ 1 → ∀ x ∈ B.closedDomain,
      |allenCahnResidual ε (perturbedInitial ubar₀ ψ δ) x -
        (1 / ε ^ 2) * (ubar₀ - ubar₀ ^ 3)| ≤ C_res * |δ| :=
    fun δ hδ1 x hx ↦ perturbedInitial_residual_sub_bound hε hubar₀ hψ_compat hM₀ hM₂ hδ1 hx
  refine ⟨?_, ?_, ?_⟩
  · rw [Metric.tendstoUniformlyOn_iff]; intro η hη
    rw [Metric.eventually_nhds_iff]
    refine ⟨η / C_u, div_pos hη hCu_pos, fun {δ} hdist x hx ↦ ?_⟩
    have hδ : |δ| < η / C_u := by simpa [Real.dist_eq] using hdist
    have h2 : |δ| * C_u < η := (lt_div_iff₀ hCu_pos).mp hδ
    rw [Real.dist_eq, abs_sub_comm, perturbedInitial_apply, add_sub_cancel_left, abs_mul]
    have := mul_le_mul_of_nonneg_left (hM₀ x hx) (abs_nonneg δ)
    dsimp only [C_u] at h2; nlinarith [abs_nonneg δ]
  · rw [Metric.tendstoUniformlyOn_iff]; intro η hη
    rw [Metric.eventually_nhds_iff]
    refine ⟨min 1 (η / C_res), lt_min zero_lt_one (div_pos hη hCres_pos),
      fun {δ} hdist x hx ↦ ?_⟩
    have hδ : |δ| < min 1 (η / C_res) := by simpa [Real.dist_eq] using hdist
    have h2 : C_res * |δ| < η := by
      have := (lt_div_iff₀ hCres_pos).mp (lt_min_iff.mp hδ).2; linarith
    rw [Real.dist_eq, abs_sub_comm]
    exact (hres_lip δ (lt_min_iff.mp hδ).1.le x hx).trans_lt h2
  · let r₀ : ℝ := (1 / ε ^ 2) * (ubar₀ - ubar₀ ^ 3)
    have hr₀_pos : 0 < r₀ := by
      dsimp only [r₀]; rw [show ubar₀ - ubar₀ ^ 3 = ubar₀ * (1 - ubar₀) * (1 + ubar₀) by ring]
      have ha := hubar₀.1; have hb := sub_pos.mpr hubar₀.2; have hc : 0 < 1 + ubar₀ := by linarith
      positivity
    let m₀ : ℝ := min ubar₀ (1 - ubar₀)
    have hm₀_pos : 0 < m₀ := lt_min hubar₀.1 (sub_pos.mpr hubar₀.2)
    refine ⟨min 1 (min (m₀ / C_u) (r₀ / C_res)),
      lt_min zero_lt_one (lt_min (div_pos hm₀_pos hCu_pos) (div_pos hr₀_pos hCres_pos)),
      fun δ hδp hδl ↦ ?_⟩
    have hδ1 : |δ| ≤ 1 := (lt_min_iff.mp hδl).1.le
    have hδ_u : |δ| < m₀ / C_u := (lt_min_iff.mp (lt_min_iff.mp hδl).2).1
    have hδ_r : |δ| < r₀ / C_res := (lt_min_iff.mp (lt_min_iff.mp hδl).2).2
    refine ⟨⟨perturbedInitial_isBoundaryCompatible ubar₀ hψ_compat δ, fun x hx ↦ ?_,
      fun x hx ↦ ?_⟩, ?_⟩
    · have h1 : |δ * ψ x| < m₀ := by
        rw [abs_mul]; have := (lt_div_iff₀ hCu_pos).mp hδ_u
        dsimp only [C_u] at this; nlinarith [hM₀ x hx, abs_nonneg δ]
      have habs := abs_lt.mp h1
      rw [perturbedInitial_apply]
      exact ⟨by linarith [min_le_left ubar₀ (1 - ubar₀)],
        by linarith [min_le_right ubar₀ (1 - ubar₀)]⟩
    · have h1 := (abs_le.mp (hres_lip δ hδ1 x hx)).1
      have h2 : C_res * |δ| < r₀ := by
        have := (lt_div_iff₀ hCres_pos).mp hδ_r; linarith
      dsimp only [r₀] at h2; linarith
    · obtain ⟨x₀, hx₀, hlap₀⟩ := hψ_lap
      have hδ_ne : δ ≠ 0 := by intro h0; simp [h0] at hδp
      have hne0 : laplacianE (perturbedInitial ubar₀ ψ δ) x₀ ≠ 0 := by
        rw [laplacianE_perturbedInitial ubar₀ hψ_compat δ x₀]
        exact mul_ne_zero hδ_ne hlap₀
      exact ⟨x₀, hx₀, hne0⟩

/-- Extract a punctured $\delta$-neighborhood bound from uniform convergence to a constant as
$\delta \to 0$, $\delta \ne 0$. -/
theorem eventually_punctured_of_tendstoUniformlyOn_const {d : ℕ}
    {f : ℝ → EuclidSpace d → ℝ} {c : ℝ} {s : Set (EuclidSpace d)}
    (hf : TendstoUniformlyOn f (fun _ ↦ c) (𝓝[≠] 0) s) {η : ℝ} (hη : 0 < η) :
    ∃ δ₀ > 0, ∀ δ, 0 < |δ| → |δ| < δ₀ → ∀ x ∈ s, |f δ x - c| < η := by
  rw [Metric.tendstoUniformlyOn_iff] at hf
  have h1 := hf η hη
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at h1
  obtain ⟨δ₀, hδ₀, hsub⟩ := h1
  refine ⟨δ₀, hδ₀, fun δ hδp hδl x hx ↦ ?_⟩
  have hmem : δ ∈ ({0} : Set ℝ)ᶜ := by simp [abs_pos.mp hδp]
  simpa [Real.dist_eq, abs_sub_comm] using hsub (by simpa [Real.dist_eq] using hδl) hmem x hx

/-- Construct uniform convergence to a constant as $\delta \to 0$, $\delta \ne 0$, from punctured
$\delta$-neighborhood estimates. -/
theorem tendstoUniformlyOn_const_of_punctured {d : ℕ}
    {f : ℝ → EuclidSpace d → ℝ} {c : ℝ} {s : Set (EuclidSpace d)}
    (hf : ∀ η > 0, ∃ δ₀ > 0, ∀ δ, 0 < |δ| → |δ| < δ₀ → ∀ x ∈ s, |f δ x - c| < η) :
    TendstoUniformlyOn f (fun _ ↦ c) (𝓝[≠] 0) s := by
  rw [Metric.tendstoUniformlyOn_iff]; intro η hη
  obtain ⟨δ₀, hδ₀, hsub⟩ := hf η hη
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff]
  refine ⟨δ₀, hδ₀, fun {δ} hdist hmem x hx ↦ ?_⟩
  have hδ_ne : δ ≠ 0 := by simpa using hmem
  simpa [Real.dist_eq, abs_sub_comm] using
    hsub δ (abs_pos.mpr hδ_ne) (by simpa [Real.dist_eq] using hdist) x hx

/-- Persistence of a strict constant inequality $\overline{u}_{\mathrm{lo}} <
\overline{u}_{\mathrm{hi}}$ to uniformly convergent families on a set $s$. -/
theorem persist_strict_lt_of_tendstoUniformlyOn {d : ℕ}
    {u_lo u_hi : ℝ → EuclidSpace d → ℝ} {ubar_lo ubar_hi : ℝ} {s : Set (EuclidSpace d)}
    (h_lo : TendstoUniformlyOn u_lo (fun _ ↦ ubar_lo) (𝓝[≠] 0) s)
    (h_hi : TendstoUniformlyOn u_hi (fun _ ↦ ubar_hi) (𝓝[≠] 0) s)
    (hlt : ubar_lo < ubar_hi) :
    ∃ δ₀ > 0, ∀ δ, 0 < |δ| → |δ| < δ₀ → ∀ x ∈ s, u_lo δ x < u_hi δ x := by
  obtain ⟨δ₁, hδ₁, h1⟩ :=
    eventually_punctured_of_tendstoUniformlyOn_const h_lo
      (div_pos (sub_pos.mpr hlt) (by norm_num : (0 : ℝ) < 2))
  obtain ⟨δ₂, hδ₂, h2⟩ :=
    eventually_punctured_of_tendstoUniformlyOn_const h_hi
      (div_pos (sub_pos.mpr hlt) (by norm_num : (0 : ℝ) < 2))
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun δ hδp hδl x hx ↦ ?_⟩
  have hb1 := abs_lt.mp (h1 δ hδp (hδl.trans_le (min_le_left _ _)) x hx)
  have hb2 := abs_lt.mp (h2 δ hδp (hδl.trans_le (min_le_right _ _)) x hx)
  linarith

/-! ### 2. Continuous Dependence of the Exact Allen--Cahn Flow -/

private theorem sol_sub_homogeneous_bound {d : ℕ} {ε τ ubar₀ M₀ δ : ℝ}
    {B : DomainSetting d} {ψ : EuclidSpace d → ℝ} {u : ℝ → EuclidSpace d → ℝ}
    (hε : 0 < ε) (hτ : 0 < τ) (hubar₀ : ubar₀ ∈ Set.Ioo (0 : ℝ) 1)
    (hu : IsExactAllenCahnSol ε B (perturbedInitial ubar₀ ψ δ) u τ)
    (hu_range : ∀ t ∈ Set.Icc 0 τ, ∀ x ∈ B.closedDomain, 0 ≤ u t x ∧ u t x ≤ 1)
    (hM₀ : ∀ x ∈ B.closedDomain, |ψ x| ≤ M₀) (hM₀_nn : 0 ≤ M₀) :
    ∀ t ∈ Set.Icc 0 τ, ∀ x ∈ B.closedDomain,
      |u t x - exactHomogeneousSol ε ubar₀ t| ≤
        (Real.exp ((1 / ε ^ 2 + 1) * τ) * M₀) * |δ| := by
  let ubar : ℝ → ℝ := exactHomogeneousSol ε ubar₀
  let K : ℝ := 1 / ε ^ 2 + 1
  have hK : 0 < K := by dsimp only [K]; positivity
  let Bu : ℝ → ℝ := fun t ↦ Real.exp (K * t) * (|δ| * M₀)
  have hBu_nonneg : ∀ t : ℝ, 0 ≤ Bu t := fun t ↦
    mul_nonneg (Real.exp_pos _).le (mul_nonneg (abs_nonneg δ) hM₀_nn)
  have hBu_deriv : ∀ t : ℝ, HasDerivAt Bu (K * Bu t) t := by
    intro t
    have hlin : HasDerivAt (fun s : ℝ ↦ K * s) K t := by
      simpa using (hasDerivAt_id t).const_mul K
    have hexp : HasDerivAt (fun s : ℝ ↦ Real.exp (K * s)) (Real.exp (K * t) * K) t :=
      (Real.hasDerivAt_exp (K * t)).comp t hlin
    convert hexp.mul_const (|δ| * M₀) using 1
    dsimp only [Bu]
    ring
  have hubar_deriv : ∀ t : ℝ, HasDerivAt ubar
      (-(1 / ε ^ 2) * allenCahnReaction (ubar t)) t :=
    exactHomogeneousSol_hasDerivAt hε hubar₀.1 hubar₀.2
  have hubar_cont : Continuous ubar :=
    continuous_iff_continuousAt.mpr fun s ↦ (hubar_deriv s).continuousAt
  have hubar_zero : ubar 0 = ubar₀ := exactHomogeneousSol_zero ε ubar₀
  have hubar_range : ∀ t ∈ Set.Icc 0 τ, 0 ≤ ubar t ∧ ubar t ≤ 1 := by
    intro t ht
    rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
    · rw [hubar_zero]
      exact ⟨hubar₀.1.le, hubar₀.2.le⟩
    · obtain ⟨hlo, hhi⟩ := exactHomogeneousSol_mem_Ioo hε hubar₀.1 hubar₀.2 ht_pos
      exact ⟨hubar₀.1.le.trans hlo.le, hhi.le⟩
  let c₀ : ℝ → EuclidSpace d → ℝ := fun t x ↦
    (1 / ε ^ 2) * (1 - ((u t x) ^ 2 + u t x * ubar t + (ubar t) ^ 2))
  have hc₀_bound : ∀ t ∈ Set.Ioo 0 τ, ∀ x ∈ B.closedDomain, c₀ t x ≤ 1 / ε ^ 2 := by
    intro t ht x hx
    obtain ⟨hu0, _⟩ := hu_range t (Set.Ioo_subset_Icc_self ht) x hx
    obtain ⟨hb0, _⟩ := hubar_range t (Set.Ioo_subset_Icc_self ht)
    have hsum : 0 ≤ (u t x) ^ 2 + u t x * ubar t + (ubar t) ^ 2 := by
      nlinarith [sq_nonneg (u t x), sq_nonneg (ubar t), mul_nonneg hu0 hb0]
    have hle1 : 1 - ((u t x) ^ 2 + u t x * ubar t + (ubar t) ^ 2) ≤ 1 := by linarith
    have hε2 : 0 ≤ 1 / ε ^ 2 := by positivity
    dsimp only [c₀]
    nlinarith
  have hdiff_id : ∀ t x,
      allenCahnResidual ε (u t) x - (-(1 / ε ^ 2) * allenCahnReaction (ubar t)) =
        laplacianE (u t) x + c₀ t x * (u t x - ubar t) := by
    intro t x
    rw [allenCahnResidual_apply, allenCahnReaction_apply]
    dsimp only [c₀]
    ring
  have hubar_zero : ubar 0 = ubar₀ := exactHomogeneousSol_zero ε ubar₀
  have hinit_abs : ∀ x ∈ B.closedDomain, |u 0 x - ubar 0| ≤ Bu 0 := by
    intro x hx
    rw [hu.init x hx, perturbedInitial_apply, hubar_zero]
    have hsub : ubar₀ + δ * ψ x - ubar₀ = δ * ψ x := by ring
    rw [hsub, abs_mul]
    have hmul := mul_le_mul_of_nonneg_left (hM₀ x hx) (abs_nonneg δ)
    simpa [Bu] using hmul
  have hplus : ∀ t ∈ Set.Icc 0 τ, ∀ x ∈ B.closedDomain, 0 ≤ Bu t - (u t x - ubar t) := by
    refine parabolic_exp_damping_nonneg
      (f := fun t x ↦ Bu t - (u t x - ubar t))
      (g := fun t x ↦ K * Bu t -
        (allenCahnResidual ε (u t) x - (-(1 / ε ^ 2) * allenCahnReaction (ubar t))))
      (c₀ := c₀) (M := 1 / ε ^ 2) hτ
      (((Real.continuous_exp.comp (continuous_const.mul continuous_fst)).mul
        continuous_const).continuousOn.sub
          (hu.cont.sub (hubar_cont.comp continuous_fst).continuousOn))
      (fun t ht ↦ by
        have heq : (fun x : EuclidSpace d ↦ Bu t - (u t x - ubar t)) =
            (fun _ ↦ Bu t + ubar t) - u t := by
          ext x; simp only [Pi.sub_apply]; ring
        rw [heq]
        exact isBoundaryCompatible_sub (isBoundaryCompatible_const B _)
          (hu.compat t (Set.Ioo_subset_Icc_self ht)))
      (fun t ht ↦ by
        have heq : (fun x : EuclidSpace d ↦ Bu t - (u t x - ubar t)) =
            (fun _ ↦ Bu t + ubar t) - u t := by
          ext x; simp only [Pi.sub_apply]; ring
        rw [heq]
        exact contDiff_const.sub (sol_contDiff_space hu (Set.Ioo_subset_Icc_self ht)))
      (fun t ht x hx ↦
        (hBu_deriv t).sub ((sol_hasDerivAt_closed hu ht hx).sub (hubar_deriv t)))
      (fun x hx ↦ by
        have := (abs_le.mp (hinit_abs x hx)).2
        linarith)
      hc₀_bound
      (fun t ht x hx ↦ ?_)
    have hcd := sol_contDiff_space hu (Set.Ioo_subset_Icc_self ht)
    have hlap : laplacianE (fun y ↦ Bu t - (u t y - ubar t)) x = -laplacianE (u t) x := by
      have heq : (fun y : EuclidSpace d ↦ Bu t - (u t y - ubar t)) =
          (fun _ ↦ Bu t + ubar t) - u t := by
        ext y; simp only [Pi.sub_apply]; ring
      rw [heq, laplacianE_sub contDiff_const.contDiffAt hcd.contDiffAt, laplacianE_const, zero_sub]
    rw [hlap, hdiff_id t x]
    have hid : K * Bu t - (laplacianE (u t) x + c₀ t x * (u t x - ubar t)) -
        -laplacianE (u t) x - c₀ t x * (Bu t - (u t x - ubar t)) =
        (K - c₀ t x) * Bu t := by ring
    rw [hid]
    have hc_le := hc₀_bound t ht x hx
    exact mul_nonneg (by dsimp only [K]; linarith) (hBu_nonneg t)
  have hminus : ∀ t ∈ Set.Icc 0 τ, ∀ x ∈ B.closedDomain, 0 ≤ Bu t + (u t x - ubar t) := by
    refine parabolic_exp_damping_nonneg
      (f := fun t x ↦ Bu t + (u t x - ubar t))
      (g := fun t x ↦ K * Bu t +
        (allenCahnResidual ε (u t) x - (-(1 / ε ^ 2) * allenCahnReaction (ubar t))))
      (c₀ := c₀) (M := 1 / ε ^ 2) hτ
      (((Real.continuous_exp.comp (continuous_const.mul continuous_fst)).mul
        continuous_const).continuousOn.add
          (hu.cont.sub (hubar_cont.comp continuous_fst).continuousOn))
      (fun t ht ↦ by
        have heq : (fun x : EuclidSpace d ↦ Bu t + (u t x - ubar t)) =
            (fun _ ↦ Bu t - ubar t) + u t := by
          ext x; simp only [Pi.add_apply]; ring
        rw [heq]
        exact isBoundaryCompatible_add (isBoundaryCompatible_const B _)
          (hu.compat t (Set.Ioo_subset_Icc_self ht)))
      (fun t ht ↦ by
        have heq : (fun x : EuclidSpace d ↦ Bu t + (u t x - ubar t)) =
            (fun _ ↦ Bu t - ubar t) + u t := by
          ext x; simp only [Pi.add_apply]; ring
        rw [heq]
        exact contDiff_const.add (sol_contDiff_space hu (Set.Ioo_subset_Icc_self ht)))
      (fun t ht x hx ↦
        (hBu_deriv t).add ((sol_hasDerivAt_closed hu ht hx).sub (hubar_deriv t)))
      (fun x hx ↦ by
        have := (abs_le.mp (hinit_abs x hx)).1
        linarith)
      hc₀_bound
      (fun t ht x hx ↦ ?_)
    have hcd := sol_contDiff_space hu (Set.Ioo_subset_Icc_self ht)
    have hlap : laplacianE (fun y ↦ Bu t + (u t y - ubar t)) x = laplacianE (u t) x := by
      have heq : (fun y : EuclidSpace d ↦ Bu t + (u t y - ubar t)) =
          (fun _ ↦ Bu t - ubar t) + u t := by
        ext y; simp only [Pi.add_apply]; ring
      rw [heq, laplacianE_add contDiff_const.contDiffAt hcd.contDiffAt, laplacianE_const, zero_add]
    rw [hlap, hdiff_id t x]
    have hid : K * Bu t + (laplacianE (u t) x + c₀ t x * (u t x - ubar t)) -
        laplacianE (u t) x - c₀ t x * (Bu t + (u t x - ubar t)) =
        (K - c₀ t x) * Bu t := by ring
    rw [hid]
    have hc_le := hc₀_bound t ht x hx
    exact mul_nonneg (by dsimp only [K]; linarith) (hBu_nonneg t)
  intro t ht x hx
  have habs : |u t x - ubar t| ≤ Bu t :=
    abs_le.mpr ⟨by linarith [hminus t ht x hx], by linarith [hplus t ht x hx]⟩
  have hexp_le : Real.exp (K * t) ≤ Real.exp (K * τ) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2 hK.le)
  have hBu_le : Bu t ≤ (Real.exp (K * τ) * M₀) * |δ| := by
    dsimp only [Bu]
    calc Real.exp (K * t) * (|δ| * M₀)
        ≤ Real.exp (K * τ) * (|δ| * M₀) :=
          mul_le_mul_of_nonneg_right hexp_le (mul_nonneg (abs_nonneg δ) hM₀_nn)
      _ = (Real.exp (K * τ) * M₀) * |δ| := by ring
  exact habs.trans hBu_le

private theorem vel_sub_homogeneous_bound {d : ℕ} {ε τ ubar₀ C_u_bound C_res δ : ℝ}
    {B : DomainSetting d} {ψ : EuclidSpace d → ℝ} {u : ℝ → EuclidSpace d → ℝ}
    (hε : 0 < ε) (hτ : 0 < τ) (hubar₀ : ubar₀ ∈ Set.Ioo (0 : ℝ) 1)
    (hu : IsExactAllenCahnSol ε B (perturbedInitial ubar₀ ψ δ) u τ)
    (hu_range : ∀ t ∈ Set.Icc 0 τ, ∀ x ∈ B.closedDomain, 0 ≤ u t x ∧ u t x ≤ 1)
    (hCu_nn : 0 ≤ C_u_bound) (hCres_nn : 0 ≤ C_res)
    (hu_err : ∀ t ∈ Set.Icc 0 τ, ∀ x ∈ B.closedDomain,
      |u t x - exactHomogeneousSol ε ubar₀ t| ≤ C_u_bound * |δ|)
    (hinit_vel : ∀ x ∈ B.closedDomain,
      |allenCahnResidual ε (perturbedInitial ubar₀ ψ δ) x -
        (1 / ε ^ 2) * (ubar₀ - ubar₀ ^ 3)| ≤ C_res * |δ|) :
    ∀ t ∈ Set.Icc 0 τ, ∀ x ∈ B.closedDomain,
      |deriv (fun s ↦ u s x) t - deriv (exactHomogeneousSol ε ubar₀) t| ≤
        (Real.exp ((1 / ε ^ 2 + 1) * τ) * (C_res + (6 / ε ^ 4) * C_u_bound * τ)) * |δ| := by
  let ubar : ℝ → ℝ := exactHomogeneousSol ε ubar₀
  let vbar : ℝ → ℝ := deriv ubar
  let K : ℝ := 1 / ε ^ 2 + 1
  let C_rhs : ℝ := (6 / ε ^ 4) * C_u_bound
  have hK : 0 < K := by dsimp only [K]; positivity
  have hCrhs_nn : 0 ≤ C_rhs := by dsimp only [C_rhs]; positivity
  have hubar_deriv : ∀ t : ℝ, HasDerivAt ubar
      (-(1 / ε ^ 2) * allenCahnReaction (ubar t)) t :=
    exactHomogeneousSol_hasDerivAt hε hubar₀.1 hubar₀.2
  have hubar_cont : Continuous ubar :=
    continuous_iff_continuousAt.mpr fun s ↦ (hubar_deriv s).continuousAt
  have hvbar_eq : vbar = fun t ↦ -(1 / ε ^ 2) * allenCahnReaction (ubar t) := by
    ext t
    exact (hubar_deriv t).deriv
  have hvbar_cont : Continuous vbar := by
    rw [hvbar_eq]
    exact continuous_const.mul ((hubar_cont.pow 3).sub hubar_cont)
  have hvbar_deriv : ∀ t : ℝ, HasDerivAt vbar
      ((1 / ε ^ 2) * (1 - 3 * (ubar t) ^ 2) * vbar t) t := by
    intro t
    rw [hvbar_eq]
    have h1 := ((hasDerivAt_allenCahnReaction (ubar t)).comp t (hubar_deriv t)).const_mul
      (-(1 / ε ^ 2))
    exact h1.congr_deriv (by dsimp only [ubar]; ring)
  have hubar_zero : ubar 0 = ubar₀ := exactHomogeneousSol_zero ε ubar₀
  have hubar_range : ∀ t ∈ Set.Icc 0 τ, 0 ≤ ubar t ∧ ubar t ≤ 1 := by
    intro t ht
    rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
    · rw [hubar_zero]
      exact ⟨hubar₀.1.le, hubar₀.2.le⟩
    · obtain ⟨hlo, hhi⟩ := exactHomogeneousSol_mem_Ioo hε hubar₀.1 hubar₀.2 ht_pos
      exact ⟨hubar₀.1.le.trans hlo.le, hhi.le⟩
  have hvbar_bound : ∀ t ∈ Set.Icc 0 τ, |vbar t| ≤ 1 / ε ^ 2 := by
    intro t ht
    obtain ⟨hb0, hb1⟩ := hubar_range t ht
    have hcube0 : 0 ≤ (ubar t) ^ 3 := pow_nonneg hb0 3
    have hcube1 : (ubar t) ^ 3 ≤ 1 := pow_le_one₀ hb0 hb1
    have hreact : |allenCahnReaction (ubar t)| ≤ 1 := by
      rw [allenCahnReaction_apply, abs_le]
      exact ⟨by linarith, by linarith⟩
    rw [hvbar_eq, abs_mul, abs_neg, abs_of_pos (one_div_pos.mpr (sq_pos_of_pos hε))]
    exact mul_le_of_le_one_right (by positivity) hreact
  let Bv : ℝ → ℝ := fun t ↦ Real.exp (K * t) * (C_res * |δ| + (C_rhs * |δ|) * t)
  have hBv_nonneg : ∀ t : ℝ, 0 ≤ t → 0 ≤ Bv t := fun t ht ↦
    mul_nonneg (Real.exp_pos _).le
      (add_nonneg (mul_nonneg hCres_nn (abs_nonneg δ))
        (mul_nonneg (mul_nonneg hCrhs_nn (abs_nonneg δ)) ht))
  have hBv_deriv : ∀ t : ℝ,
      HasDerivAt Bv (K * Bv t + Real.exp (K * t) * (C_rhs * |δ|)) t := by
    intro t
    have hlin : HasDerivAt (fun s : ℝ ↦ K * s) K t := by
      simpa using (hasDerivAt_id t).const_mul K
    have hexp : HasDerivAt (fun s : ℝ ↦ Real.exp (K * s)) (Real.exp (K * t) * K) t :=
      (Real.hasDerivAt_exp (K * t)).comp t hlin
    have haff : HasDerivAt (fun s : ℝ ↦ C_res * |δ| + (C_rhs * |δ|) * s) (C_rhs * |δ|) t := by
      simpa using ((hasDerivAt_id t).const_mul (C_rhs * |δ|)).const_add (C_res * |δ|)
    convert hexp.mul haff using 1
    dsimp only [Bv]
    ring
  let c₁ : ℝ → EuclidSpace d → ℝ := fun t x ↦ (1 / ε ^ 2) * (1 - 3 * (u t x) ^ 2)
  let rem : ℝ → EuclidSpace d → ℝ := fun t x ↦
    (1 / ε ^ 2) * ((1 - 3 * (u t x) ^ 2) - (1 - 3 * (ubar t) ^ 2)) * vbar t
  have hc₁_bound : ∀ t ∈ Set.Ioo 0 τ, ∀ x ∈ B.closedDomain, c₁ t x ≤ 1 / ε ^ 2 := by
    intro t _ x _
    have hle : 1 - 3 * (u t x) ^ 2 ≤ 1 := by linarith [sq_nonneg (u t x)]
    have hε2 : 0 ≤ 1 / ε ^ 2 := by positivity
    dsimp only [c₁]
    nlinarith
  have hrem_bound : ∀ t ∈ Set.Ioo 0 τ, ∀ x ∈ B.closedDomain, |rem t x| ≤ C_rhs * |δ| := by
    intro t ht x hx
    obtain ⟨hu0, hu1⟩ := hu_range t (Set.Ioo_subset_Icc_self ht) x hx
    obtain ⟨hb0, hb1⟩ := hubar_range t (Set.Ioo_subset_Icc_self ht)
    have hsum : |u t x + ubar t| ≤ 2 := by
      rw [abs_of_nonneg (add_nonneg hu0 hb0)]
      linarith
    have hdiff := hu_err t (Set.Ioo_subset_Icc_self ht) x hx
    have hfac : (1 - 3 * (u t x) ^ 2) - (1 - 3 * (ubar t) ^ 2) =
        -3 * (u t x + ubar t) * (u t x - ubar t) := by ring
    have hcoeff : |(1 - 3 * (u t x) ^ 2) - (1 - 3 * (ubar t) ^ 2)| ≤
        6 * (C_u_bound * |δ|) := by
      rw [hfac, abs_mul, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
      calc 3 * |u t x + ubar t| * |u t x - ubar t|
          ≤ 3 * 2 * (C_u_bound * |δ|) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hsum (by positivity)) hdiff
              (abs_nonneg _) (by positivity)
        _ = 6 * (C_u_bound * |δ|) := by ring
    have hv := hvbar_bound t (Set.Ioo_subset_Icc_self ht)
    dsimp only [rem]
    rw [abs_mul, abs_mul, abs_of_pos (one_div_pos.mpr (sq_pos_of_pos hε))]
    calc (1 / ε ^ 2) * |(1 - 3 * (u t x) ^ 2) - (1 - 3 * (ubar t) ^ 2)| * |vbar t|
        ≤ (1 / ε ^ 2) * (6 * (C_u_bound * |δ|)) * (1 / ε ^ 2) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hcoeff (by positivity)) hv
            (abs_nonneg _) (by positivity)
      _ = C_rhs * |δ| := by
          dsimp only [C_rhs]
          field_simp [hε.ne']
  have hvel_diff_id : ∀ t x,
      (laplacianE (fun y ↦ deriv (fun s ↦ u s y) t) x +
        (1 / ε ^ 2) * (1 - 3 * (u t x) ^ 2) * deriv (fun s ↦ u s x) t) -
        (1 / ε ^ 2) * (1 - 3 * (ubar t) ^ 2) * vbar t =
      laplacianE (fun y ↦ deriv (fun s ↦ u s y) t) x +
        c₁ t x * (deriv (fun s ↦ u s x) t - vbar t) + rem t x := by
    intro t x
    dsimp only [c₁, rem]
    ring
  have hubar_zero : ubar 0 = ubar₀ := exactHomogeneousSol_zero ε ubar₀
  have hinit_abs : ∀ x ∈ B.closedDomain,
      |deriv (fun s ↦ u s x) 0 - vbar 0| ≤ Bv 0 := by
    intro x hx
    rw [hu.init_vel x hx, hvbar_eq]
    change |allenCahnResidual ε (perturbedInitial ubar₀ ψ δ) x -
      (-(1 / ε ^ 2) * allenCahnReaction (ubar 0))| ≤ Bv 0
    have h0 : -(1 / ε ^ 2) * allenCahnReaction (ubar 0) =
        (1 / ε ^ 2) * (ubar₀ - ubar₀ ^ 3) := by
      rw [allenCahnReaction_apply, hubar_zero]
      ring
    rw [h0]
    simpa [Bv] using hinit_vel x hx
  have hplus : ∀ t ∈ Set.Icc 0 τ, ∀ x ∈ B.closedDomain,
      0 ≤ Bv t - (deriv (fun s ↦ u s x) t - vbar t) := by
    refine parabolic_exp_damping_nonneg
      (f := fun t x ↦ Bv t - (deriv (fun s ↦ u s x) t - vbar t))
      (g := fun t x ↦ (K * Bv t + Real.exp (K * t) * (C_rhs * |δ|)) -
        ((laplacianE (fun y ↦ deriv (fun s ↦ u s y) t) x +
          (1 / ε ^ 2) * (1 - 3 * (u t x) ^ 2) * deriv (fun s ↦ u s x) t) -
          (1 / ε ^ 2) * (1 - 3 * (ubar t) ^ 2) * vbar t))
      (c₀ := c₁) (M := 1 / ε ^ 2) hτ
      (((Real.continuous_exp.comp (continuous_const.mul continuous_fst)).mul
        (continuous_const.add (continuous_const.mul continuous_fst))).continuousOn.sub
          (hu.vel_cont.sub (hvbar_cont.comp continuous_fst).continuousOn))
      (fun t ht ↦ by
        have heq : (fun x : EuclidSpace d ↦ Bv t - (deriv (fun s ↦ u s x) t - vbar t)) =
            (fun _ ↦ Bv t + vbar t) - (fun x ↦ deriv (fun s ↦ u s x) t) := by
          ext x; simp only [Pi.sub_apply]; ring
        rw [heq]
        exact isBoundaryCompatible_sub (isBoundaryCompatible_const B _) (hu.vel_compat t ht))
      (fun t ht ↦ by
        have heq : (fun x : EuclidSpace d ↦ Bv t - (deriv (fun s ↦ u s x) t - vbar t)) =
            (fun _ ↦ Bv t + vbar t) - (fun x ↦ deriv (fun s ↦ u s x) t) := by
          ext x; simp only [Pi.sub_apply]; ring
        rw [heq]
        exact contDiff_const.sub (sol_vel_contDiff_space hu ht))
      (fun t ht x hx ↦
        (hBv_deriv t).sub ((sol_vel_hasDerivAt_closed hu ht hx).sub (hvbar_deriv t)))
      (fun x hx ↦ by
        have := (abs_le.mp (hinit_abs x hx)).2
        linarith)
      hc₁_bound
      (fun t ht x hx ↦ ?_)
    have hcd := sol_vel_contDiff_space hu ht
    have hlap : laplacianE (fun y ↦ Bv t - (deriv (fun s ↦ u s y) t - vbar t)) x =
        -laplacianE (fun y ↦ deriv (fun s ↦ u s y) t) x := by
      have heq : (fun y : EuclidSpace d ↦ Bv t - (deriv (fun s ↦ u s y) t - vbar t)) =
          (fun _ ↦ Bv t + vbar t) - (fun y ↦ deriv (fun s ↦ u s y) t) := by
        ext y; simp only [Pi.sub_apply]; ring
      rw [heq, laplacianE_sub contDiff_const.contDiffAt hcd.contDiffAt, laplacianE_const, zero_sub]
    rw [hlap, hvel_diff_id t x]
    have hid : (K * Bv t + Real.exp (K * t) * (C_rhs * |δ|)) -
        (laplacianE (fun y ↦ deriv (fun s ↦ u s y) t) x +
          c₁ t x * (deriv (fun s ↦ u s x) t - vbar t) + rem t x) -
        -laplacianE (fun y ↦ deriv (fun s ↦ u s y) t) x -
        c₁ t x * (Bv t - (deriv (fun s ↦ u s x) t - vbar t)) =
        (Real.exp (K * t) * (C_rhs * |δ|) - rem t x) + (K - c₁ t x) * Bv t := by ring
    rw [hid]
    have hexp_ge : 1 ≤ Real.exp (K * t) :=
      Real.one_le_exp (mul_nonneg hK.le ht.1.le)
    have hrem_le : rem t x ≤ C_rhs * |δ| := (abs_le.mp (hrem_bound t ht x hx)).2
    have h1 : 0 ≤ Real.exp (K * t) * (C_rhs * |δ|) - rem t x := by
      nlinarith [mul_nonneg hCrhs_nn (abs_nonneg δ)]
    have hc_le := hc₁_bound t ht x hx
    have h2 : 0 ≤ (K - c₁ t x) * Bv t :=
      mul_nonneg (by dsimp only [K]; linarith) (hBv_nonneg t ht.1.le)
    linarith
  have hminus : ∀ t ∈ Set.Icc 0 τ, ∀ x ∈ B.closedDomain,
      0 ≤ Bv t + (deriv (fun s ↦ u s x) t - vbar t) := by
    refine parabolic_exp_damping_nonneg
      (f := fun t x ↦ Bv t + (deriv (fun s ↦ u s x) t - vbar t))
      (g := fun t x ↦ (K * Bv t + Real.exp (K * t) * (C_rhs * |δ|)) +
        ((laplacianE (fun y ↦ deriv (fun s ↦ u s y) t) x +
          (1 / ε ^ 2) * (1 - 3 * (u t x) ^ 2) * deriv (fun s ↦ u s x) t) -
          (1 / ε ^ 2) * (1 - 3 * (ubar t) ^ 2) * vbar t))
      (c₀ := c₁) (M := 1 / ε ^ 2) hτ
      (((Real.continuous_exp.comp (continuous_const.mul continuous_fst)).mul
        (continuous_const.add (continuous_const.mul continuous_fst))).continuousOn.add
          (hu.vel_cont.sub (hvbar_cont.comp continuous_fst).continuousOn))
      (fun t ht ↦ by
        have heq : (fun x : EuclidSpace d ↦ Bv t + (deriv (fun s ↦ u s x) t - vbar t)) =
            (fun _ ↦ Bv t - vbar t) + (fun x ↦ deriv (fun s ↦ u s x) t) := by
          ext x; simp only [Pi.add_apply]; ring
        rw [heq]
        exact isBoundaryCompatible_add (isBoundaryCompatible_const B _) (hu.vel_compat t ht))
      (fun t ht ↦ by
        have heq : (fun x : EuclidSpace d ↦ Bv t + (deriv (fun s ↦ u s x) t - vbar t)) =
            (fun _ ↦ Bv t - vbar t) + (fun x ↦ deriv (fun s ↦ u s x) t) := by
          ext x; simp only [Pi.add_apply]; ring
        rw [heq]
        exact contDiff_const.add (sol_vel_contDiff_space hu ht))
      (fun t ht x hx ↦
        (hBv_deriv t).add ((sol_vel_hasDerivAt_closed hu ht hx).sub (hvbar_deriv t)))
      (fun x hx ↦ by
        have := (abs_le.mp (hinit_abs x hx)).1
        linarith)
      hc₁_bound
      (fun t ht x hx ↦ ?_)
    have hcd := sol_vel_contDiff_space hu ht
    have hlap : laplacianE (fun y ↦ Bv t + (deriv (fun s ↦ u s y) t - vbar t)) x =
        laplacianE (fun y ↦ deriv (fun s ↦ u s y) t) x := by
      have heq : (fun y : EuclidSpace d ↦ Bv t + (deriv (fun s ↦ u s y) t - vbar t)) =
          (fun _ ↦ Bv t - vbar t) + (fun y ↦ deriv (fun s ↦ u s y) t) := by
        ext y; simp only [Pi.add_apply]; ring
      rw [heq, laplacianE_add contDiff_const.contDiffAt hcd.contDiffAt, laplacianE_const, zero_add]
    rw [hlap, hvel_diff_id t x]
    have hid : (K * Bv t + Real.exp (K * t) * (C_rhs * |δ|)) +
        (laplacianE (fun y ↦ deriv (fun s ↦ u s y) t) x +
          c₁ t x * (deriv (fun s ↦ u s x) t - vbar t) + rem t x) -
        laplacianE (fun y ↦ deriv (fun s ↦ u s y) t) x -
        c₁ t x * (Bv t + (deriv (fun s ↦ u s x) t - vbar t)) =
        (Real.exp (K * t) * (C_rhs * |δ|) + rem t x) + (K - c₁ t x) * Bv t := by ring
    rw [hid]
    have hexp_ge : 1 ≤ Real.exp (K * t) :=
      Real.one_le_exp (mul_nonneg hK.le ht.1.le)
    have hrem_ge : -(C_rhs * |δ|) ≤ rem t x := (abs_le.mp (hrem_bound t ht x hx)).1
    have h1 : 0 ≤ Real.exp (K * t) * (C_rhs * |δ|) + rem t x := by
      nlinarith [mul_nonneg hCrhs_nn (abs_nonneg δ)]
    have hc_le := hc₁_bound t ht x hx
    have h2 : 0 ≤ (K - c₁ t x) * Bv t :=
      mul_nonneg (by dsimp only [K]; linarith) (hBv_nonneg t ht.1.le)
    linarith
  intro t ht x hx
  have habs : |deriv (fun s ↦ u s x) t - vbar t| ≤ Bv t :=
    abs_le.mpr ⟨by linarith [hminus t ht x hx], by linarith [hplus t ht x hx]⟩
  have hexp_le : Real.exp (K * t) ≤ Real.exp (K * τ) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2 hK.le)
  have hlin_le : C_res * |δ| + (C_rhs * |δ|) * t ≤ (C_res + C_rhs * τ) * |δ| := by
    have ht_mul : (C_rhs * |δ|) * t ≤ (C_rhs * |δ|) * τ :=
      mul_le_mul_of_nonneg_left ht.2 (mul_nonneg hCrhs_nn (abs_nonneg δ))
    linarith [show C_res * |δ| + (C_rhs * |δ|) * τ = (C_res + C_rhs * τ) * |δ| by ring]
  have hBv_le : Bv t ≤ (Real.exp (K * τ) * (C_res + C_rhs * τ)) * |δ| := by
    dsimp only [Bv]
    calc Real.exp (K * t) * (C_res * |δ| + (C_rhs * |δ|) * t)
        ≤ Real.exp (K * τ) * ((C_res + C_rhs * τ) * |δ|) :=
          mul_le_mul hexp_le hlin_le
            (add_nonneg (mul_nonneg hCres_nn (abs_nonneg δ))
              (mul_nonneg (mul_nonneg hCrhs_nn (abs_nonneg δ)) ht.1))
            (Real.exp_pos _).le
      _ = (Real.exp (K * τ) * (C_res + C_rhs * τ)) * |δ| := by ring
  exact habs.trans hBv_le

/-- **Continuous dependence of the exact Allen--Cahn flow on small spatial perturbations**:
for any $\varepsilon > 0$, $\tau > 0$, $\overline{u}_0 \in (0, 1)$, and boundary-compatible
$\psi \in C^2(\overline{\Omega})$ with $\Delta\psi \not\equiv 0$, the exact Allen--Cahn
solutions $u_\delta$ starting from $u^0_\delta = \overline{u}_0 + \delta\psi$ satisfy
$u_\delta(\cdot, \tau) \to \overline{u}(\tau)$ uniformly on $\overline{\Omega}$ and
$\Delta u_\delta(\cdot, \tau) \to 0$ uniformly on $\overline{\Omega}$ as $\delta \to 0$,
$\delta \ne 0$, while for all sufficiently small $\delta \ne 0$,
$u^0_\delta \in \mathcal{A}_\varepsilon^+$, $\Delta u^0_\delta \not\equiv 0$, and
$u^0_\delta \le u_\delta(\cdot, \tau)$ pointwise on $\overline{\Omega}$. -/
theorem exact_allenCahn_continuous_dependence {d : ℕ} {ε τ ubar₀ δ_data : ℝ}
    {B : DomainSetting d} {ψ : EuclidSpace d → ℝ}
    {u_sol : ℝ → ℝ → EuclidSpace d → ℝ}
    (hε : 0 < ε) (hτ : 0 < τ) (hubar₀ : ubar₀ ∈ Set.Ioo (0 : ℝ) 1)
    (hψ_compat : IsBoundaryCompatible B ψ)
    (hψ_lap : ∃ x₀ ∈ B.closedDomain, laplacianE ψ x₀ ≠ 0)
    (hδ_data : 0 < δ_data)
    (hu_sol : ∀ δ, 0 < |δ| → |δ| < δ_data →
      IsExactAllenCahnSol ε B (perturbedInitial ubar₀ ψ δ) (u_sol δ) τ) :
    TendstoUniformlyOn (fun δ ↦ u_sol δ τ)
      (fun _ ↦ exactHomogeneousSol ε ubar₀ τ) (𝓝[≠] 0) B.closedDomain ∧
    TendstoUniformlyOn (fun δ ↦ laplacianE (u_sol δ τ))
      (fun _ ↦ 0) (𝓝[≠] 0) B.closedDomain ∧
    ∃ δ_adm > 0, ∀ δ, 0 < |δ| → |δ| < δ_adm →
      AdmissiblePos ε B (perturbedInitial ubar₀ ψ δ) ∧
      (∃ x₀ ∈ B.closedDomain, laplacianE (perturbedInitial ubar₀ ψ δ) x₀ ≠ 0) ∧
      ∀ x ∈ B.closedDomain, perturbedInitial ubar₀ ψ δ x ≤ u_sol δ τ x := by
  obtain ⟨_, _, δ_adm₀, hδ_adm₀_pos, hadm_all⟩ :=
    common_perturbation_admissible hε hubar₀ hψ_compat hψ_lap
  let δ₀ : ℝ := min (min δ_data δ_adm₀) 1
  have hδ₀_pos : 0 < δ₀ := lt_min (lt_min hδ_data hδ_adm₀_pos) zero_lt_one
  have hψ_cd : ContDiff ℝ 2 ψ := hψ_compat.contDiff
  have hK := isCompact_closedDomain B
  have hne := nonempty_closedDomain B
  obtain ⟨M₀, hM₀⟩ := hK.exists_bound_of_continuousOn hψ_cd.continuous.continuousOn
  simp only [Real.norm_eq_abs] at hM₀
  have hM₀_nn : 0 ≤ M₀ := (abs_nonneg _).trans (hM₀ _ hne.some_mem)
  obtain ⟨M₂, hM₂⟩ := hK.exists_bound_of_continuousOn hψ_cd.continuous_laplacian.continuousOn
  simp only [Real.norm_eq_abs] at hM₂
  have hM₂_nn : 0 ≤ M₂ := (abs_nonneg _).trans (hM₂ _ hne.some_mem)
  let K : ℝ := 1 / ε ^ 2 + 1
  let C_u_bound : ℝ := Real.exp (K * τ) * M₀
  let C_res : ℝ := M₂ + (1 / ε ^ 2) * M₀ * (1 + 3 * ubar₀ ^ 2 + 3 * ubar₀ * M₀ + M₀ ^ 2) + 1
  let C_v_bound : ℝ := Real.exp (K * τ) * (C_res + (6 / ε ^ 4) * C_u_bound * τ)
  let C_lap_bound : ℝ := C_v_bound + (4 / ε ^ 2) * C_u_bound + 1
  have hCu_nn : 0 ≤ C_u_bound := mul_nonneg (Real.exp_pos _).le hM₀_nn
  have hCres_nn : 0 ≤ C_res := by
    dsimp only [C_res]
    have h1 : 0 ≤ (1 / ε ^ 2) * M₀ * (1 + 3 * ubar₀ ^ 2 + 3 * ubar₀ * M₀ + M₀ ^ 2) :=
      mul_nonneg (mul_nonneg (by positivity) hM₀_nn) (by nlinarith [hubar₀.1])
    linarith
  have hCv_nn : 0 ≤ C_v_bound := by
    dsimp only [C_v_bound]
    exact mul_nonneg (Real.exp_pos _).le
      (add_nonneg hCres_nn (mul_nonneg (mul_nonneg (by positivity) hCu_nn) hτ.le))
  have hClap_pos : 0 < C_lap_bound := by
    dsimp only [C_lap_bound]
    have h1 : 0 ≤ (4 / ε ^ 2) * C_u_bound := mul_nonneg (by positivity) hCu_nn
    linarith
  have hubar_range_τ : 0 ≤ exactHomogeneousSol ε ubar₀ τ ∧ exactHomogeneousSol ε ubar₀ τ ≤ 1 := by
    obtain ⟨hlo, hhi⟩ := exactHomogeneousSol_mem_Ioo hε hubar₀.1 hubar₀.2 hτ
    exact ⟨hubar₀.1.le.trans hlo.le, hhi.le⟩
  have hsmall_props : ∀ δ : ℝ, 0 < |δ| → |δ| < δ₀ →
      AdmissiblePos ε B (perturbedInitial ubar₀ ψ δ) ∧
      (∃ x₀ ∈ B.closedDomain, laplacianE (perturbedInitial ubar₀ ψ δ) x₀ ≠ 0) ∧
      (∀ x ∈ B.closedDomain, perturbedInitial ubar₀ ψ δ x ≤ u_sol δ τ x) ∧
      (∀ x ∈ B.closedDomain,
        |u_sol δ τ x - exactHomogeneousSol ε ubar₀ τ| ≤ C_u_bound * |δ|) ∧
      (∀ x ∈ B.closedDomain, |laplacianE (u_sol δ τ) x| ≤ C_lap_bound * |δ|) := by
    intro δ hδ_pos hδ_lt
    have hδ_lt_data : |δ| < δ_data :=
      hδ_lt.trans_le ((min_le_left _ _).trans (min_le_left _ _))
    have hδ_lt_adm : |δ| < δ_adm₀ :=
      hδ_lt.trans_le ((min_le_left _ _).trans (min_le_right _ _))
    have hδ_le_one : |δ| ≤ 1 := (hδ_lt.trans_le (min_le_right _ _)).le
    have hsol : IsExactAllenCahnSol ε B (perturbedInitial ubar₀ ψ δ) (u_sol δ) τ :=
      hu_sol δ hδ_pos hδ_lt_data
    obtain ⟨hadm, hlap_ne⟩ := hadm_all δ hδ_pos hδ_lt_adm
    have hu_range := exact_solution_mem_Icc_zero_one hε hτ hsol
      fun x hx ↦ ⟨(hadm.2.1 x hx).1.le, (hadm.2.1 x hx).2⟩
    have hmono : ∀ x ∈ B.closedDomain, perturbedInitial ubar₀ ψ δ x ≤ u_sol δ τ x := by
      intro x hx
      rw [← hsol.init x hx]
      exact exact_monotone_nondecreasing hε hτ hadm hsol le_rfl hτ.le le_rfl hx
    have hu_err_all := sol_sub_homogeneous_bound hε hτ hubar₀ hsol hu_range hM₀ hM₀_nn
    have hinit_vel : ∀ x ∈ B.closedDomain,
        |allenCahnResidual ε (perturbedInitial ubar₀ ψ δ) x -
          (1 / ε ^ 2) * (ubar₀ - ubar₀ ^ 3)| ≤ C_res * |δ| :=
      fun x hx ↦ perturbedInitial_residual_sub_bound hε hubar₀ hψ_compat hM₀ hM₂ hδ_le_one hx
    have hv_err_all := vel_sub_homogeneous_bound hε hτ hubar₀ hsol hu_range hCu_nn hCres_nn
      hu_err_all hinit_vel
    have hlap_err : ∀ x ∈ B.closedDomain, |laplacianE (u_sol δ τ) x| ≤ C_lap_bound * |δ| := by
      intro x hx
      have hτ_mem : τ ∈ Set.Ioc 0 τ := Set.right_mem_Ioc.mpr hτ
      have hτ_icc : τ ∈ Set.Icc 0 τ := Set.right_mem_Icc.mpr hτ.le
      have hres_τ := sol_deriv_eq_residual_closed hsol hτ_mem hx
      rw [allenCahnResidual_eq_sub_reaction] at hres_τ
      have hvbar_τ : deriv (exactHomogeneousSol ε ubar₀) τ =
          -(1 / ε ^ 2) * allenCahnReaction (exactHomogeneousSol ε ubar₀ τ) :=
        (exactHomogeneousSol_hasDerivAt hε hubar₀.1 hubar₀.2 τ).deriv
      have hlap_id : laplacianE (u_sol δ τ) x =
          (deriv (fun s ↦ u_sol δ s x) τ - deriv (exactHomogeneousSol ε ubar₀) τ) +
            (1 / ε ^ 2) *
              (allenCahnReaction (u_sol δ τ x) -
                allenCahnReaction (exactHomogeneousSol ε ubar₀ τ)) := by
        rw [hres_τ, hvbar_τ]
        ring
      obtain ⟨hu0, hu1⟩ := hu_range τ hτ_icc x hx
      have hu_abs1 : |u_sol δ τ x| ≤ 1 := abs_le.mpr ⟨by linarith, hu1⟩
      have hubar_abs1 : |exactHomogeneousSol ε ubar₀ τ| ≤ 1 :=
        abs_le.mpr ⟨by linarith [hubar_range_τ.1], hubar_range_τ.2⟩
      have hreact_diff : |allenCahnReaction (u_sol δ τ x) -
          allenCahnReaction (exactHomogeneousSol ε ubar₀ τ)| ≤ 4 * (C_u_bound * |δ|) := by
        calc |allenCahnReaction (u_sol δ τ x) -
              allenCahnReaction (exactHomogeneousSol ε ubar₀ τ)|
            ≤ (3 * (1 : ℝ) ^ 2 + 1) * |u_sol δ τ x - exactHomogeneousSol ε ubar₀ τ| :=
              allenCahnReaction_sub_le hu_abs1 hubar_abs1
          _ = 4 * |u_sol δ τ x - exactHomogeneousSol ε ubar₀ τ| := by ring
          _ ≤ 4 * (C_u_bound * |δ|) :=
              mul_le_mul_of_nonneg_left (hu_err_all τ hτ_icc x hx) (by positivity)
      have hv_τ := hv_err_all τ hτ_icc x hx
      rw [hlap_id]
      calc |(deriv (fun s ↦ u_sol δ s x) τ - deriv (exactHomogeneousSol ε ubar₀) τ) +
            (1 / ε ^ 2) * (allenCahnReaction (u_sol δ τ x) -
              allenCahnReaction (exactHomogeneousSol ε ubar₀ τ))|
          ≤ |deriv (fun s ↦ u_sol δ s x) τ - deriv (exactHomogeneousSol ε ubar₀) τ| +
            |(1 / ε ^ 2) * (allenCahnReaction (u_sol δ τ x) -
              allenCahnReaction (exactHomogeneousSol ε ubar₀ τ))| :=
            abs_add_le _ _
        _ ≤ C_v_bound * |δ| + (1 / ε ^ 2) * (4 * (C_u_bound * |δ|)) := by
            rw [abs_mul, abs_of_pos (one_div_pos.mpr (sq_pos_of_pos hε))]
            exact add_le_add hv_τ (mul_le_mul_of_nonneg_left hreact_diff (by positivity))
        _ ≤ C_lap_bound * |δ| := by
            dsimp only [C_lap_bound]
            have h1 : C_v_bound * |δ| + (1 / ε ^ 2) * (4 * (C_u_bound * |δ|)) =
                (C_v_bound + (4 / ε ^ 2) * C_u_bound) * |δ| := by ring
            rw [h1]
            nlinarith [abs_nonneg δ]
    exact ⟨hadm, hlap_ne, hmono, hu_err_all τ (Set.right_mem_Icc.mpr hτ.le), hlap_err⟩
  refine ⟨?_, ?_, δ₀, hδ₀_pos, fun δ hδ_pos hδ_lt ↦ ?_⟩
  · refine tendstoUniformlyOn_const_of_punctured fun η hη ↦ ?_
    let C₁ : ℝ := C_u_bound + 1
    have hC₁ : 0 < C₁ := by dsimp only [C₁]; positivity
    refine ⟨min δ₀ (η / C₁), lt_min hδ₀_pos (div_pos hη hC₁), fun δ hδ_pos hδ_lt x hx ↦ ?_⟩
    have hu_err := (hsmall_props δ hδ_pos (hδ_lt.trans_le (min_le_left _ _))).2.2.2.1 x hx
    have hδ_eta : |δ| < η / C₁ := hδ_lt.trans_le (min_le_right _ _)
    have hmul : |δ| * C₁ < η := (lt_div_iff₀ hC₁).mp hδ_eta
    dsimp only [C₁] at hmul
    nlinarith [abs_nonneg δ]
  · refine tendstoUniformlyOn_const_of_punctured fun η hη ↦ ?_
    refine ⟨min δ₀ (η / C_lap_bound), lt_min hδ₀_pos (div_pos hη hClap_pos),
      fun δ hδ_pos hδ_lt x hx ↦ ?_⟩
    have hlap_err := (hsmall_props δ hδ_pos (hδ_lt.trans_le (min_le_left _ _))).2.2.2.2 x hx
    have hδ_eta : |δ| < η / C_lap_bound := hδ_lt.trans_le (min_le_right _ _)
    have hmul : C_lap_bound * |δ| < η := by
      have := (lt_div_iff₀ hClap_pos).mp hδ_eta
      linarith
    rw [sub_zero]
    exact hlap_err.trans_lt hmul
  · obtain ⟨hadm, hlap_ne, hmono, _, _⟩ := hsmall_props δ hδ_pos hδ_lt
    exact ⟨hadm, hlap_ne, hmono⟩

end

end Papers.arxiv_2609_19023
