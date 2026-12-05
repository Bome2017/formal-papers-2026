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
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Pointwise Monotonicity of the Exact Allen--Cahn Flow

Formalization of the Section 2 pointwise monotonicity theory in Pansheng Li and Dongling Wang,
*Pointwise Monotonicity of the Allen--Cahn Flow and Dynamical Limitations of Energy-Stable Schemes*
(`arXiv:2609.19023v1`).

## Main declarations

* `exact_solution_mem_Icc_zero_one`: invariant-range preservation $0 \le u(x, t) \le 1$.
* `exact_monotone_growth`, `exact_monotone_nondecreasing`: pointwise monotone growth for initial
  data in $\mathcal{A}_\varepsilon^+$ (Theorem 2.1).
* `exact_monotone_decay`, `exact_monotone_nonincreasing`: pointwise monotone decay for initial
  data in $\mathcal{A}_\varepsilon^-$ (Corollary 2.2).
* `checkable_sufficient_condition`: $L^\infty$-Laplacian sufficient condition for admissibility in
  $\mathcal{A}_\varepsilon^+$ (Corollary 2.4).
* `example_constant_admissible`, `example_shifted_cosine_admissible`,
  `example_periodic_perturbation_admissible`: explicit admissible initial data (Examples 2.5--2.7).
-/

namespace Papers.arxiv_2609_19023

open scoped InnerProductSpace Laplacian
open TauCeti

/-! ### Private boundary-extension helpers for classical Allen--Cahn solutions -/

private theorem IsExactAllenCahnSol.contDiff_space {d : ℕ} {ε T : ℝ} {B : DomainSetting d}
    {u₀ : EuclidSpace d → ℝ} {u : ℝ → EuclidSpace d → ℝ}
    (hu : IsExactAllenCahnSol ε B u₀ u T) {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    ContDiff ℝ 2 (u t) :=
  (hu.compat t ht).contDiff

private theorem IsExactAllenCahnSol.vel_contDiff_space {d : ℕ} {ε T : ℝ} {B : DomainSetting d}
    {u₀ : EuclidSpace d → ℝ} {u : ℝ → EuclidSpace d → ℝ}
    (hu : IsExactAllenCahnSol ε B u₀ u T) {t : ℝ} (ht : t ∈ Set.Ioo 0 T) :
    ContDiff ℝ 2 (fun x ↦ deriv (fun s ↦ u s x) t) :=
  (hu.vel_compat t ht).contDiff

private theorem IsExactAllenCahnSol.deriv_eq_residual_closed {d : ℕ} {ε T : ℝ}
    {B : DomainSetting d} {u₀ : EuclidSpace d → ℝ} {u : ℝ → EuclidSpace d → ℝ}
    (hu : IsExactAllenCahnSol ε B u₀ u T) {t : ℝ} (ht : t ∈ Set.Ioo 0 T)
    {x : EuclidSpace d} (hx : x ∈ B.closedDomain) :
    deriv (fun s ↦ u s x) t = allenCahnResidual ε (u t) x := by
  have hcd := hu.contDiff_space (Set.Ioo_subset_Icc_self ht)
  have hcont_lhs : ContinuousOn (fun y ↦ deriv (fun s ↦ u s y) t) B.closedDomain :=
    hu.vel_cont.comp (continuous_const.prodMk continuous_id).continuousOn
      fun y hy ↦ Set.mk_mem_prod (Set.Ioo_subset_Icc_self ht) hy
  have hcont_rhs : ContinuousOn (allenCahnResidual ε (u t)) B.closedDomain :=
    (hcd.continuous_laplacian.add (continuous_const.mul
      (hcd.continuous.sub (hcd.continuous.pow 3)))).continuousOn
  have heq_open : Set.EqOn (fun y ↦ deriv (fun s ↦ u s y) t)
      (allenCahnResidual ε (u t)) B.openDomain :=
    fun y hy ↦ (hu.pde t (Set.Ioo_subset_Ioc_self ht) y hy).deriv
  have hcl : B.closedDomain ⊆ closure B.openDomain := by
    rw [closure_openDomain_eq]
  exact heq_open.of_subset_closure hcont_lhs hcont_rhs (openDomain_subset_closedDomain B) hcl hx

private theorem IsExactAllenCahnSol.hasDerivAt_closed {d : ℕ} {ε T : ℝ} {B : DomainSetting d}
    {u₀ : EuclidSpace d → ℝ} {u : ℝ → EuclidSpace d → ℝ}
    (hu : IsExactAllenCahnSol ε B u₀ u T) {t : ℝ} (ht : t ∈ Set.Ioo 0 T)
    {x : EuclidSpace d} (hx : x ∈ B.closedDomain) :
    HasDerivAt (fun s ↦ u s x) (allenCahnResidual ε (u t) x) t := by
  have hd := hasDerivAt_of_openDomain_of_continuousOn
    (g := u) (g' := fun s y ↦ deriv (fun r ↦ u r y) s) hu.cont hu.vel_cont
    (fun s hs y hy ↦ by
      have hp := hu.pde s (Set.Ioo_subset_Ioc_self hs) y hy
      rwa [← hp.deriv] at hp) ht hx
  rwa [hu.deriv_eq_residual_closed ht hx] at hd

private theorem IsExactAllenCahnSol.vel_hasDerivAt_closed {d : ℕ} {ε T : ℝ}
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
  have hcd_u := hu.contDiff_space (Set.Ioo_subset_Icc_self ht)
  have hcd_v := hu.vel_contDiff_space ht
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
  have hcl : B.closedDomain ⊆ closure B.openDomain := by
    rw [closure_openDomain_eq]
  have hpde_x := heq_open.of_subset_closure hcont_lhs hcont_rhs
    (openDomain_subset_closedDomain B) hcl hx
  dsimp only at hpde_x
  rwa [hpde_x] at hd_t

/-! ### Pointwise monotonicity and admissibility criteria (Section 2) -/

public section

/-- Invariant-range preservation for classical Allen--Cahn solutions: if $0 \le u_0 \le 1$ on
$\overline{\Omega}$, then $0 \le u(x, t) \le 1$ for all $(t, x) \in [0, T] \times \overline{\Omega}$
(Section 2, proof of Theorem 2.1). -/
theorem exact_solution_mem_Icc_zero_one {d : ℕ} {ε T : ℝ} {B : DomainSetting d}
    {u₀ : EuclidSpace d → ℝ} {u : ℝ → EuclidSpace d → ℝ}
    (hε : 0 < ε) (hT : 0 < T) (hu : IsExactAllenCahnSol ε B u₀ u T)
    (hu₀ : ∀ x ∈ B.closedDomain, 0 ≤ u₀ x ∧ u₀ x ≤ 1) :
    ∀ t ∈ Set.Icc 0 T, ∀ x ∈ B.closedDomain, 0 ≤ u t x ∧ u t x ≤ 1 := by
  have hK_dom : IsCompact (Set.Icc 0 T ×ˢ B.closedDomain) :=
    isCompact_Icc.prod (isCompact_closedDomain B)
  have hne_dom : (Set.Icc 0 T ×ˢ B.closedDomain).Nonempty :=
    ⟨(0, (nonempty_closedDomain B).some),
      Set.mk_mem_prod (Set.left_mem_Icc.mpr hT.le) (nonempty_closedDomain B).some_mem⟩
  obtain ⟨M_u, hMu⟩ := hK_dom.exists_bound_of_continuousOn hu.cont
  have hMu_nonneg : 0 ≤ M_u := (abs_nonneg _).trans (hMu _ hne_dom.some_mem)
  have hε_sq : 0 < 1 / ε ^ 2 := by positivity
  have hnonneg : ∀ t ∈ Set.Icc 0 T, ∀ x ∈ B.closedDomain, 0 ≤ u t x := by
    refine parabolic_exp_damping_nonneg (M := 1 / ε ^ 2) hT hu.cont
      (fun t ht ↦ hu.compat t (Set.Ioo_subset_Icc_self ht))
      (fun t ht ↦ hu.contDiff_space (Set.Ioo_subset_Icc_self ht))
      (fun t ht x hx ↦ hu.hasDerivAt_closed ht hx)
      (fun x hx ↦ by rw [hu.init x hx]; exact (hu₀ x hx).1)
      (fun t ht x hx ↦ by
        have hle : 1 - (u t x) ^ 2 ≤ 1 := by nlinarith [sq_nonneg (u t x)]
        simpa using mul_le_mul_of_nonneg_left hle hε_sq.le)
      (fun t ht x hx ↦ ?_)
    rw [allenCahnResidual_apply]
    have hid : laplacianE (u t) x + (1 / ε ^ 2) * (u t x - (u t x) ^ 3) -
        laplacianE (u t) x - ((1 / ε ^ 2) * (1 - (u t x) ^ 2)) * u t x = 0 := by ring
    rw [← one_div] at *
    linarith
  have hle_one : ∀ t ∈ Set.Icc 0 T, ∀ x ∈ B.closedDomain, u t x ≤ 1 := by
    have h1_nonneg := parabolic_exp_damping_nonneg
      (f := fun t x ↦ 1 - u t x)
      (g := fun t x ↦ -allenCahnResidual ε (u t) x)
      (c₀ := fun t x ↦ -(1 / ε ^ 2) * (u t x * (u t x + 1)))
      (M := (1 / ε ^ 2) * (M_u * (M_u + 1))) hT
      (continuousOn_const.sub hu.cont)
      (fun t ht ↦ isBoundaryCompatible_sub (isBoundaryCompatible_const B 1)
        (hu.compat t (Set.Ioo_subset_Icc_self ht)))
      (fun t ht ↦ contDiff_const.sub (hu.contDiff_space (Set.Ioo_subset_Icc_self ht)))
      (fun t ht x hx ↦ by
        convert (hasDerivAt_const t (1 : ℝ)).sub (hu.hasDerivAt_closed ht hx) using 1
        ring)
      (fun x hx ↦ by rw [hu.init x hx]; linarith [(hu₀ x hx).2])
      (fun t ht x hx ↦ by
        have hb : -M_u ≤ u t x ∧ u t x ≤ M_u :=
          abs_le.mp (hMu (t, x) (Set.mk_mem_prod (Set.Ioo_subset_Icc_self ht) hx))
        have hprod : -(u t x * (u t x + 1)) ≤ M_u * (M_u + 1) := by nlinarith
        nlinarith)
      (fun t ht x hx ↦ by
        have hcd := hu.contDiff_space (Set.Ioo_subset_Icc_self ht)
        have hlap : laplacianE (fun y ↦ 1 - u t y) x = -laplacianE (u t) x := by
          have heq : (fun y : EuclidSpace d ↦ 1 - u t y) = (fun _ ↦ 1) - u t := rfl
          rw [heq, laplacianE_sub contDiff_const.contDiffAt hcd.contDiffAt, laplacianE_const]
          ring
        rw [hlap, allenCahnResidual_apply]
        have hid : -(laplacianE (u t) x + (1 / ε ^ 2) * (u t x - (u t x) ^ 3)) -
            -laplacianE (u t) x -
            (-(1 / ε ^ 2) * (u t x * (u t x + 1))) * (1 - u t x) = 0 := by ring
        linarith)
    intro t ht x hx
    linarith [h1_nonneg t ht x hx]
  intro t ht x hx
  exact ⟨hnonneg t ht x hx, hle_one t ht x hx⟩

/-- Theorem 2.1 (`thm:exact-monotone-growth`, differential form): if
$u_0 \in \mathcal{A}_\varepsilon^+$, then the classical Allen--Cahn solution satisfies
$\partial_t u(x, t) \ge 0$ for all $(t, x) \in [0, T] \times \overline{\Omega}$. -/
theorem exact_monotone_growth {d : ℕ} {ε T : ℝ} {B : DomainSetting d}
    {u₀ : EuclidSpace d → ℝ} {u : ℝ → EuclidSpace d → ℝ}
    (hε : 0 < ε) (hT : 0 < T) (hadm : AdmissiblePos ε B u₀)
    (hu : IsExactAllenCahnSol ε B u₀ u T) :
    ∀ t ∈ Set.Icc 0 T, ∀ x ∈ B.closedDomain, 0 ≤ deriv (fun s ↦ u s x) t := by
  have hε_sq : 0 < 1 / ε ^ 2 := by positivity
  refine parabolic_exp_damping_nonneg
    (f := fun t x ↦ deriv (fun s ↦ u s x) t)
    (g := fun t x ↦ laplacianE (fun y ↦ deriv (fun s ↦ u s y) t) x +
      (1 / ε ^ 2) * (1 - 3 * (u t x) ^ 2) * deriv (fun s ↦ u s x) t)
    (c₀ := fun t x ↦ (1 / ε ^ 2) * (1 - 3 * (u t x) ^ 2))
    (M := 1 / ε ^ 2) hT hu.vel_cont
    (fun t ht ↦ hu.vel_compat t ht)
    (fun t ht ↦ hu.vel_contDiff_space ht)
    (fun t ht x hx ↦ hu.vel_hasDerivAt_closed ht hx)
    (fun x hx ↦ by rw [hu.init_vel x hx]; exact hadm.2.2 x hx)
    (fun t ht x hx ↦ by
      have hle : 1 - 3 * (u t x) ^ 2 ≤ 1 := by linarith [sq_nonneg (u t x)]
      simpa using mul_le_mul_of_nonneg_left hle hε_sq.le)
    (fun t ht x hx ↦ by ring_nf; exact le_rfl)

/-- Theorem 2.1 (`thm:exact-monotone-growth`, integrated form): if
$u_0 \in \mathcal{A}_\varepsilon^+$, then for every fixed $x \in \overline{\Omega}$, the
trajectory $t \mapsto u(x, t)$ is nondecreasing on $[0, T]$. -/
theorem exact_monotone_nondecreasing {d : ℕ} {ε T : ℝ} {B : DomainSetting d}
    {u₀ : EuclidSpace d → ℝ} {u : ℝ → EuclidSpace d → ℝ}
    (hε : 0 < ε) (hT : 0 < T) (hadm : AdmissiblePos ε B u₀)
    (hu : IsExactAllenCahnSol ε B u₀ u T)
    {t₁ t₂ : ℝ} (ht₁ : 0 ≤ t₁) (ht₁₂ : t₁ ≤ t₂) (ht₂ : t₂ ≤ T)
    {x : EuclidSpace d} (hx : x ∈ B.closedDomain) :
    u t₁ x ≤ u t₂ x := by
  have hgrow := exact_monotone_growth hε hT hadm hu
  have hcont : ContinuousOn (fun s ↦ u s x) (Set.Icc t₁ t₂) :=
    hu.cont.comp (continuous_id.prodMk continuous_const).continuousOn
      fun s hs ↦ Set.mk_mem_prod ⟨ht₁.trans hs.1, hs.2.trans ht₂⟩ hx
  have hderiv : ∀ s ∈ interior (Set.Icc t₁ t₂), 0 ≤ deriv (fun r ↦ u r x) s := by
    intro s hs
    rw [interior_Icc] at hs
    exact hgrow s ⟨ht₁.trans hs.1.le, hs.2.le.trans ht₂⟩ x hx
  exact monotoneOn_of_deriv_nonneg (convex_Icc t₁ t₂) hcont
    (fun s hs ↦ by
      rw [interior_Icc] at hs
      have hd := hu.hasDerivAt_closed ⟨ht₁.trans_lt hs.1, hs.2.trans_le ht₂⟩ hx
      exact hd.differentiableAt.differentiableWithinAt)
    hderiv ⟨le_rfl, ht₁₂⟩ ⟨ht₁₂, le_rfl⟩ ht₁₂

/-- Corollary 2.2 (differential form): if $u_0 \in \mathcal{A}_\varepsilon^-$, then the classical
Allen--Cahn solution satisfies $\partial_t u(x, t) \le 0$ for all
$(t, x) \in [0, T] \times \overline{\Omega}$. -/
theorem exact_monotone_decay {d : ℕ} {ε T : ℝ} {B : DomainSetting d}
    {u₀ : EuclidSpace d → ℝ} {u : ℝ → EuclidSpace d → ℝ}
    (hε : 0 < ε) (hT : 0 < T) (hadm : AdmissibleNeg ε B u₀)
    (hu : IsExactAllenCahnSol ε B u₀ u T) :
    ∀ t ∈ Set.Icc 0 T, ∀ x ∈ B.closedDomain, deriv (fun s ↦ u s x) t ≤ 0 := by
  have hadm' : AdmissiblePos ε B (-u₀) := (admissibleNeg_iff_neg_admissiblePos ε B u₀).mp hadm
  have hgrow := exact_monotone_growth hε hT hadm' hu.neg
  intro t ht x hx
  have h1 := hgrow t ht x hx
  have heq : deriv (fun s ↦ (-u) s x) t = -deriv (fun s ↦ u s x) t := deriv.neg
  rw [heq] at h1
  linarith

/-- Corollary 2.2 (integrated form): if $u_0 \in \mathcal{A}_\varepsilon^-$, then for every fixed
$x \in \overline{\Omega}$, the trajectory $t \mapsto u(x, t)$ is nonincreasing on $[0, T]$. -/
theorem exact_monotone_nonincreasing {d : ℕ} {ε T : ℝ} {B : DomainSetting d}
    {u₀ : EuclidSpace d → ℝ} {u : ℝ → EuclidSpace d → ℝ}
    (hε : 0 < ε) (hT : 0 < T) (hadm : AdmissibleNeg ε B u₀)
    (hu : IsExactAllenCahnSol ε B u₀ u T)
    {t₁ t₂ : ℝ} (ht₁ : 0 ≤ t₁) (ht₁₂ : t₁ ≤ t₂) (ht₂ : t₂ ≤ T)
    {x : EuclidSpace d} (hx : x ∈ B.closedDomain) :
    u t₂ x ≤ u t₁ x := by
  have hadm' : AdmissiblePos ε B (-u₀) := (admissibleNeg_iff_neg_admissiblePos ε B u₀).mp hadm
  have hnondec := exact_monotone_nondecreasing hε hT hadm' hu.neg ht₁ ht₁₂ ht₂ hx
  simp only [Pi.neg_apply] at hnondec
  linarith

/-- Corollary 2.4 (`cor:checkable-condition`): if $u_0 \in C^2(\overline{\Omega})$ is boundary
compatible, satisfies $0 < m \le u_0(x) \le M < 1$ and $|\Delta u_0(x)| \le L$ on
$\overline{\Omega}$, and $\varepsilon^2 L \le m(1 - M^2)$, then
$u_0 \in \mathcal{A}_\varepsilon^+$. -/
theorem checkable_sufficient_condition {d : ℕ} {ε : ℝ} {B : DomainSetting d}
    {u₀ : EuclidSpace d → ℝ} {m M L : ℝ}
    (hε : 0 < ε) (hcompat : IsBoundaryCompatible B u₀)
    (hm : 0 < m) (hM : M < 1)
    (hbounds : ∀ x ∈ B.closedDomain, m ≤ u₀ x ∧ u₀ x ≤ M)
    (hlap : ∀ x ∈ B.closedDomain, |laplacianE u₀ x| ≤ L)
    (hsuff : ε ^ 2 * L ≤ m * (1 - M ^ 2)) :
    AdmissiblePos ε B u₀ := by
  refine ⟨hcompat, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · obtain ⟨hlo, hhi⟩ := hbounds x hx
    exact ⟨lt_of_lt_of_le hm hlo, le_trans hhi hM.le⟩
  · obtain ⟨hlo, hhi⟩ := hbounds x hx
    have hu_pos : 0 < u₀ x := lt_of_lt_of_le hm hlo
    have hM_pos : 0 < M := lt_of_lt_of_le hm (le_trans hlo hhi)
    have hsq : (u₀ x) ^ 2 ≤ M ^ 2 := by nlinarith
    have h1M : 0 < 1 - M ^ 2 := by nlinarith
    have h1u : 1 - M ^ 2 ≤ 1 - (u₀ x) ^ 2 := by linarith
    have hreact : m * (1 - M ^ 2) ≤ u₀ x - (u₀ x) ^ 3 := by
      have hprod : m * (1 - M ^ 2) ≤ u₀ x * (1 - (u₀ x) ^ 2) := by nlinarith
      linarith [show u₀ x * (1 - (u₀ x) ^ 2) = u₀ x - (u₀ x) ^ 3 by ring]
    have hlap_lo : -L ≤ laplacianE u₀ x := neg_le_of_abs_le (hlap x hx)
    have hε_sq : 0 < ε ^ 2 := sq_pos_of_pos hε
    have hL_le : L ≤ (1 / ε ^ 2) * (m * (1 - M ^ 2)) := by
      rw [one_div, inv_mul_eq_div, le_div_iff₀ hε_sq]
      linarith
    have hreact_le : (1 / ε ^ 2) * (m * (1 - M ^ 2)) ≤ (1 / ε ^ 2) * (u₀ x - (u₀ x) ^ 3) :=
      mul_le_mul_of_nonneg_left hreact (by positivity)
    rw [allenCahnResidual_apply]
    linarith

/-! ### Explicit admissible initial data (Examples 2.5--2.7) -/

/-- Example 2.5 (Constant initial data): for any constant $c \in (0, 1)$ and any $\varepsilon > 0$,
$u_0 \equiv c$ belongs to $\mathcal{A}_\varepsilon^+$. -/
theorem example_constant_admissible {d : ℕ} {ε c : ℝ} (B : DomainSetting d)
    (hε : 0 < ε) (hc0 : 0 < c) (hc1 : c < 1) :
    AdmissiblePos ε B (fun _ : EuclidSpace d ↦ c) := by
  refine ⟨isBoundaryCompatible_const B c, fun _ _ ↦ ⟨hc0, hc1.le⟩, fun x _ ↦ ?_⟩
  rw [allenCahnResidual_apply, laplacianE_const, zero_add]
  have h1c : 0 < 1 - c ^ 2 := by nlinarith
  have hprod : 0 < c * (1 - c ^ 2) := mul_pos hc0 h1c
  have hε_sq : 0 < 1 / ε ^ 2 := by positivity
  have hres : 0 < (1 / ε ^ 2) * (c * (1 - c ^ 2)) := mul_pos hε_sq hprod
  linarith [show c * (1 - c ^ 2) = c - c ^ 3 by ring]

/-- Example 2.6 (Shifted cosine initial value): on a $2\pi$-periodic 1D cell,
$u_0(x) = c + a \cos(k x)$ ($k \in \mathbb{N}$) belongs to $\mathcal{A}_\varepsilon^+$
whenever $0 < c - |a|$, $c + |a| < 1$, and
$\varepsilon^2 |a| k^2 \le (c - |a|)(1 - (c + |a|)^2)$. -/
theorem example_shifted_cosine_admissible (P : PeriodicCell 1) (hP : P.period 0 = 2 * Real.pi)
    {ε c a : ℝ} (k : ℕ)
    (hε : 0 < ε) (hlo : 0 < c - |a|) (hhi : c + |a| < 1)
    (hsuff : ε ^ 2 * (|a| * (k : ℝ) ^ 2) ≤ (c - |a|) * (1 - (c + |a|) ^ 2)) :
    AdmissiblePos ε (.periodic P)
      (fun x : EuclidSpace 1 ↦ c + a * Real.cos ((k : ℝ) * x.ofLp 0)) := by
  let g : ℝ → ℝ := fun t ↦ c + a * Real.cos ((k : ℝ) * t)
  let u₀ : EuclidSpace 1 → ℝ := fun x ↦ g (x.ofLp 0)
  have hcoord_cd : ContDiff ℝ 2 (fun x : EuclidSpace 1 ↦ x.ofLp 0) :=
    ((ContinuousLinearMap.proj (R := ℝ) (ι := Fin 1) (φ := fun _ ↦ ℝ) 0).comp
      (EuclideanSpace.equiv (Fin 1) ℝ).toContinuousLinearMap).contDiff
  have hg_cd : ContDiff ℝ 2 g :=
    contDiff_const.add
      (contDiff_const.mul (Real.contDiff_cos.comp (contDiff_const.mul contDiff_id)))
  have hu₀_cd : ContDiff ℝ 2 u₀ := hg_cd.comp hcoord_cd
  have hu₀_per : P.IsPeriodic u₀ := by
    intro i x
    fin_cases i
    change u₀ (x + P.period 0 • EuclideanSpace.single 0 (1 : ℝ)) = u₀ x
    rw [hP]
    have hshift :
        (x + (2 * Real.pi) • EuclideanSpace.single 0 (1 : ℝ)).ofLp 0 =
          x.ofLp 0 + 2 * Real.pi := by
      rw [PiLp.add_apply, PiLp.smul_apply, PiLp.single_apply]
      simp
    dsimp only [u₀, g]
    rw [hshift]
    have harg : (k : ℝ) * (x.ofLp 0 + 2 * Real.pi) =
        (k : ℝ) * x.ofLp 0 + (k : ℕ) * (2 * Real.pi) := by ring
    rw [harg, Real.cos_add_nat_mul_two_pi]
  have hderiv1 : deriv g = fun t ↦ -a * (k : ℝ) * Real.sin ((k : ℝ) * t) := by
    ext t
    have hd1 : HasDerivAt (fun s : ℝ ↦ (k : ℝ) * s) (k : ℝ) t := by
      simpa using (hasDerivAt_id t).const_mul (k : ℝ)
    have hd2 : HasDerivAt g (0 + a * (-Real.sin ((k : ℝ) * t) * (k : ℝ))) t :=
      (hasDerivAt_const t c).add ((Real.hasDerivAt_cos ((k : ℝ) * t)).comp t hd1 |>.const_mul a)
    convert hd2.deriv using 1
    ring
  have hderiv2 : deriv (deriv g) = fun t ↦ -a * (k : ℝ) ^ 2 * Real.cos ((k : ℝ) * t) := by
    ext t
    rw [hderiv1]
    have hd1 : HasDerivAt (fun s : ℝ ↦ (k : ℝ) * s) (k : ℝ) t := by
      simpa using (hasDerivAt_id t).const_mul (k : ℝ)
    have hd2 : HasDerivAt (fun s : ℝ ↦ -a * (k : ℝ) * Real.sin ((k : ℝ) * s))
        ((-a * (k : ℝ)) * (Real.cos ((k : ℝ) * t) * (k : ℝ))) t :=
      ((Real.hasDerivAt_sin ((k : ℝ) * t)).comp t hd1).const_mul (-a * (k : ℝ))
    convert hd2.deriv using 1
    ring
  refine checkable_sufficient_condition hε ⟨hu₀_cd, hu₀_per⟩ hlo hhi (fun x _ ↦ ?_) (fun x _ ↦ ?_)
    hsuff
  · have hcos := Real.abs_cos_le_one ((k : ℝ) * x.ofLp 0)
    have hmul : |a * Real.cos ((k : ℝ) * x.ofLp 0)| ≤ |a| := by
      rw [abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg a) hcos
    have habs := abs_le.mp hmul
    dsimp only [u₀, g]
    exact ⟨by linarith, by linarith⟩
  · change |laplacianE u₀ x| ≤ |a| * (k : ℝ) ^ 2
    dsimp only [u₀]
    rw [laplacianE_of_real_fn g x, hderiv2]
    have hcos := Real.abs_cos_le_one ((k : ℝ) * x.ofLp 0)
    rw [abs_mul, abs_mul, abs_neg, abs_of_nonneg (sq_nonneg (k : ℝ))]
    exact mul_le_of_le_one_right (mul_nonneg (abs_nonneg a) (sq_nonneg (k : ℝ))) hcos

/-- Example 2.7 (Small periodic perturbation): for $u_0(x) = c + \eta \phi(x)$ on a periodic cell
with $\phi \in C^2_{\mathrm{per}}$, $|\phi| \le 1$, $|\Delta \phi| \le L$, $\eta \ge 0$,
$0 < c - \eta$, $c + \eta < 1$, and $\varepsilon^2 \eta L \le (c - \eta)(1 - (c + \eta)^2)$,
we have $u_0 \in \mathcal{A}_\varepsilon^+$. -/
theorem example_periodic_perturbation_admissible {d : ℕ} {P : PeriodicCell d}
    {ε c η L : ℝ} {φ : EuclidSpace d → ℝ}
    (hε : 0 < ε) (hη : 0 ≤ η) (hφ_compat : IsBoundaryCompatible (.periodic P) φ)
    (hφ_bound : ∀ x ∈ P.closedBox, |φ x| ≤ 1)
    (hφ_lap : ∀ x ∈ P.closedBox, |laplacianE φ x| ≤ L)
    (hlo : 0 < c - η) (hhi : c + η < 1)
    (hsuff : ε ^ 2 * (η * L) ≤ (c - η) * (1 - (c + η) ^ 2)) :
    AdmissiblePos ε (.periodic P) (fun x : EuclidSpace d ↦ c + η * φ x) := by
  have hu₀_eq : (fun x : EuclidSpace d ↦ c + η * φ x) = (fun _ ↦ c) + η • φ := by
    ext x
    simp [smul_eq_mul]
  have hcompat : IsBoundaryCompatible (.periodic P) (fun x : EuclidSpace d ↦ c + η * φ x) := by
    rw [hu₀_eq]
    exact isBoundaryCompatible_add (isBoundaryCompatible_const (.periodic P) c)
      (isBoundaryCompatible_smul η hφ_compat)
  refine checkable_sufficient_condition hε hcompat hlo hhi (fun x hx ↦ ?_) (fun x hx ↦ ?_) hsuff
  · have h1 := abs_le.mp (hφ_bound x hx)
    exact ⟨by nlinarith, by nlinarith⟩
  · have hlap_sum :
        laplacianE ((fun _ : EuclidSpace d ↦ c) + η • φ) x =
          laplacianE (fun _ : EuclidSpace d ↦ c) x + laplacianE (η • φ) x :=
      laplacianE_add contDiff_const.contDiffAt (hφ_compat.1.const_smul η).contDiffAt
    rw [hu₀_eq, hlap_sum, laplacianE_const, zero_add, laplacianE_smul η hφ_compat.1.contDiffAt,
      abs_mul, abs_of_nonneg hη]
    exact mul_le_mul_of_nonneg_left (hφ_lap x hx) hη

end

end Papers.arxiv_2609_19023
