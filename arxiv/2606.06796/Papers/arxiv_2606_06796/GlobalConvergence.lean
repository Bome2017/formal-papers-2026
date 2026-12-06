module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yu Ichida, Kyoichi Kakuno, Daisuke Yamane,
   "Dynamics and structure of pull-in and touchdown behavior in parallel-plate electrostatic
   MEMS actuators via geometric approaches", arXiv:2606.06796, https://arxiv.org/abs/2606.06796.
   Public domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Papers.arxiv_2606_06796.Equilibria
public import Papers.arxiv_2606_06796.Model

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.Compact
import Papers.arxiv_2606_06796.Touchdown
import TauCeti.Analysis.ODE.ScalarComparison

/-!
# Global Convergence, Invariant Wedge, and Sub-Dynamic Pull-In

This module formalizes equilibrium displacement localization, the maximal forward continuation
dichotomy, the positively invariant wedge and its $O(t^{-1})$ degenerate critical rate, and
sub-dynamic energy-barrier global convergence for arbitrary positive damping from Sections 2,
4.5, 5.3, and 6 of `arXiv:2606.06796` under standard Lean axioms.

## Main declarations

* `linearCriticalX_eq`, `hardCriticalX_bounds`, `softCriticalX_bounds`,
  `linearStableX_bounds`, `hardStableX_bounds`, `softStableX_bounds`:
  displacement localization of critical and stable equilibria in $x = g - \phi$.
* `exists_global_or_isTouchdown`:
  maximal forward continuation dichotomy into global forward solutions or finite-time touchdown.
* `invariant_wedge_phase`, `invariant_wedge`, `global_convergence_of_wedge`,
  `asymptotic_inv_of_wedge`:
  positively invariant wedge $0 \le v(t) < \frac{c}{2m}(x_{\mathrm{eq}} - x(t))$, global
  monotone convergence to $x_{\mathrm{eq}}$, and the $O(t^{-1})$ convergence rate at critical
  pull-in.
* `memsSolution_lt_of_energy_barrier`, `global_convergence_of_subdynamic_energy`:
  sub-dynamic energy barrier trapping and global convergence to $g - \phi_2$ for arbitrary
  $c > 0$ via energy dissipation and uniform continuity.

## Source correspondence

* Section 2: equilibrium displacement localization bounds.
* Sections 4.5, 5.3, and 6 (orbit convergence and critical $O(t^{-1})$ rate):
  `invariant_wedge`, `global_convergence_of_wedge`, `asymptotic_inv_of_wedge`, and
  `global_convergence_of_subdynamic_energy`.
-/

namespace Papers.arxiv_2606_06796

public section

open Filter Set
open scoped NNReal Topology intervalIntegral

/-! ### 1. Equilibrium localization in displacement coordinates -/

/-- The critical displacement for a linear spring ($b = 0$) satisfies $g - 2g/3 = g/3$. -/
theorem linearCriticalX_eq (g : ℝ) : g - 2 * g / 3 = g / 3 := by ring

/-- Localization bounds for the hard-spring ($b > 0$) critical displacement $x^* = g - \phi^*$:
$g/3 < x^* < 17g/27$. -/
theorem hardCriticalX_bounds {b k g : ℝ} (hb : 0 < b) (hk : 0 < k) (hg : 0 < g) :
    g / 3 < g - hardCriticalPhi b k g ∧ g - hardCriticalPhi b k g < 17 * g / 27 := by
  have h := hardCriticalPhi_bounds hb hk hg
  exact ⟨by linarith [h.2.2.2.2.1], by linarith [h.2.2.1, h.2.2.2.1]⟩

/-- Localization bounds for the soft-spring ($b = -\beta < 0$) critical displacement
$x_* = g - \phi_*$: $0 < x_* < g/3$. -/
theorem softCriticalX_bounds {β k g : ℝ} (hβ : 0 < β) (hk : 0 < k) (hg : 0 < g) :
    0 < g - softCriticalPhi β k g ∧ g - softCriticalPhi β k g < g / 3 := by
  have h := softCriticalPhi_bounds hβ hk hg
  exact ⟨by linarith [h.2], by linarith [h.1]⟩

/-- Localization bounds for the linear-spring stable equilibrium displacement $M = g - \phi_2$:
$0 < M < g/3$. -/
theorem linearStableX_bounds {g φ₂ : ℝ} (hφ₂ : φ₂ ∈ Ioo (2 * g / 3) g) :
    0 < g - φ₂ ∧ g - φ₂ < g / 3 :=
  ⟨by linarith [hφ₂.2], by linarith [hφ₂.1]⟩

/-- Repaired localization bounds for the hard-spring ($b > 0$) stable equilibrium displacement
$M = g - \phi_2$: $0 < M < x^* < 17g/27$. -/
theorem hardStableX_bounds {b k g φ₂ : ℝ} (hb : 0 < b) (hk : 0 < k) (hg : 0 < g)
    (hφ₂ : φ₂ ∈ Ioo (hardCriticalPhi b k g) g) :
    0 < g - φ₂ ∧ g - φ₂ < g - hardCriticalPhi b k g ∧ g - hardCriticalPhi b k g < 17 * g / 27 :=
  ⟨by linarith [hφ₂.2], by linarith [hφ₂.1], (hardCriticalX_bounds hb hk hg).2⟩

/-- Localization bounds for the soft-spring ($b = -\beta < 0$) stable equilibrium displacement
$M = g - \tilde{\phi}_2$: $0 < M < x_* < g/3$. -/
theorem softStableX_bounds {β k g φ₂ : ℝ} (hβ : 0 < β) (hk : 0 < k) (hg : 0 < g)
    (hφ₂ : φ₂ ∈ Ioo (softCriticalPhi β k g) g) :
    0 < g - φ₂ ∧ g - φ₂ < g - softCriticalPhi β k g ∧ g - softCriticalPhi β k g < g / 3 :=
  ⟨by linarith [hφ₂.2], by linarith [hφ₂.1], (softCriticalX_bounds hβ hk hg).2⟩

/-! ### 2. Global-or-touchdown dichotomy -/

/-- Maximal forward continuation dichotomy upgraded to `IsGlobalMemsSolution` or
`IsTouchdownSolution`. -/
theorem exists_global_or_isTouchdown {m c k b g ε₀ S V : ℝ}
    (hm : 0 < m) (hc : 0 ≤ c) (hg : 0 < g) (hε₀ : 0 < ε₀) (hS : 0 < S) (hV : 0 < V) :
    ∃ x : ℝ → ℝ,
      IsGlobalMemsSolution m c k b g ε₀ S V x ∨ IsTouchdownSolution m c k b g ε₀ S V x := by
  obtain ⟨x, hx | ⟨tPlus, _, hsol, hlim⟩⟩ :=
    exists_global_or_touchdownApproach (k := k) (b := b) hm hc hg hε₀ hS hV
  · exact ⟨x, Or.inl hx⟩
  · exact ⟨x, Or.inr (hsol.tendsto_deriv_atTop_of_tendsto_gap hm hc hg hε₀ hS hV hlim).2⟩

/-! ### 3. Invariant wedge, global monotone convergence, and critical $O(t^{-1})$ rate -/

/-- Algebraic restoring-force identity away from `x = g`:
`pullbackPolyF(g - x) / (g - x)^2 = -k*x - b*x^3 + (1/2)*ε₀*S*V^2 / (g - x)^2`. -/
private lemma pullbackPolyF_div_sq_eq (b k g ε₀ S V : ℝ) {x : ℝ} (hx : x ≠ g) :
    pullbackPolyF b k g ε₀ S V (g - x) / (g - x) ^ 2 =
      -k * x - b * x ^ 3 + (1 / 2) * ε₀ * S * V ^ 2 / (g - x) ^ 2 := by
  have hgx : g - x ≠ 0 := sub_ne_zero.mpr hx.symm
  rw [pullbackPolyF_def]
  field_simp [hgx]
  ring

/-- Upper bound on `memsAccel + (c / m) * v` for `0 ≤ x ≤ x_eq = g - φ_eq` when
`pullbackPolyF(φ_eq) = 0`. -/
theorem memsAccel_add_damping_le_of_root {m c k b g ε₀ S V φ_eq x v : ℝ}
    (hm : 0 < m) (hε₀ : 0 ≤ ε₀) (hS : 0 ≤ S)
    (hφ_mem : φ_eq ∈ Ioo 0 g) (hF_eq : pullbackPolyF b k g ε₀ S V φ_eq = 0)
    (hx0 : 0 ≤ x) (hx_le : x ≤ g - φ_eq) :
    memsAccel m c k b g ε₀ S V x v + (c / m) * v ≤
      (k + 3 * max 0 b * (g - φ_eq) ^ 2) / m * ((g - φ_eq) - x) := by
  let x_eq : ℝ := g - φ_eq
  have hxg : x < g := by linarith [hφ_mem.1]
  have hxeq_g : x_eq < g := by dsimp [x_eq]; linarith [hφ_mem.1]
  have hgx_pos : 0 < g - x := sub_pos.mpr hxg
  have h1 : memsAccel m c k b g ε₀ S V x v + (c / m) * v =
      pullbackPolyF b k g ε₀ S V (g - x) / (g - x) ^ 2 / m := by
    have hid := memsAccel_eq_sub_div hm.ne' hxg.ne c k b ε₀ S V v
    rw [← pullbackPolyF_def b k g ε₀ S V (g - x)] at hid
    rw [← hid]; field_simp [hm.ne']
  have heq0 : -k * x_eq - b * x_eq ^ 3 + (1 / 2) * ε₀ * S * V ^ 2 / φ_eq ^ 2 = 0 := by
    have h := pullbackPolyF_div_sq_eq b k g ε₀ S V hxeq_g.ne
    have hsub : g - x_eq = φ_eq := by dsimp [x_eq]; ring
    rw [hsub, hF_eq, zero_div] at h
    exact h.symm
  have h2 : pullbackPolyF b k g ε₀ S V (g - x) / (g - x) ^ 2 =
      k * (x_eq - x) + b * (x_eq ^ 3 - x ^ 3) +
        (1 / 2) * ε₀ * S * V ^ 2 * (1 / (g - x) ^ 2 - 1 / φ_eq ^ 2) := by
    rw [pullbackPolyF_div_sq_eq b k g ε₀ S V hxg.ne]
    have halg : -k * x - b * x ^ 3 + (1 / 2) * ε₀ * S * V ^ 2 / (g - x) ^ 2 =
        k * (x_eq - x) + b * (x_eq ^ 3 - x ^ 3) +
          (1 / 2) * ε₀ * S * V ^ 2 * (1 / (g - x) ^ 2 - 1 / φ_eq ^ 2) +
          (-k * x_eq - b * x_eq ^ 3 + (1 / 2) * ε₀ * S * V ^ 2 / φ_eq ^ 2) := by ring
    rw [halg, heq0, add_zero]
  have hdiff_nonneg : 0 ≤ x_eq - x := sub_nonneg.mpr hx_le
  have hele_le : (1 / 2) * ε₀ * S * V ^ 2 * (1 / (g - x) ^ 2 - 1 / φ_eq ^ 2) ≤ 0 := by
    have hsq_le : φ_eq ^ 2 ≤ (g - x) ^ 2 := by
      have : φ_eq ≤ g - x := by linarith
      nlinarith [hφ_mem.1]
    have hinv_le : 1 / (g - x) ^ 2 - 1 / φ_eq ^ 2 ≤ 0 := by
      rw [sub_nonpos, one_div, one_div]; exact inv_anti₀ (sq_pos_of_pos hφ_mem.1) hsq_le
    exact mul_nonpos_of_nonneg_of_nonpos (by positivity) hinv_le
  have hb_le : b * (x_eq ^ 3 - x ^ 3) ≤ 3 * max 0 b * x_eq ^ 2 * (x_eq - x) := by
    have hx_eq_nn : 0 ≤ x_eq := hx0.trans hx_le
    have hb_max : b * (x_eq ^ 2 + x_eq * x + x ^ 2) ≤ max 0 b * (3 * x_eq ^ 2) :=
      (mul_le_mul_of_nonneg_right (le_max_right 0 b) (by nlinarith)).trans
        (mul_le_mul_of_nonneg_left (by nlinarith) (le_max_left 0 b))
    rw [show b * (x_eq ^ 3 - x ^ 3) = b * (x_eq ^ 2 + x_eq * x + x ^ 2) * (x_eq - x) by ring]
    linarith [mul_le_mul_of_nonneg_right hb_max hdiff_nonneg]
  have hnum : pullbackPolyF b k g ε₀ S V (g - x) / (g - x) ^ 2 ≤
      (k + 3 * max 0 b * x_eq ^ 2) * (x_eq - x) := by rw [h2]; linarith
  rw [h1]
  refine (div_le_div_of_nonneg_right hnum hm.le).trans_eq (by dsimp only [x_eq]; ring)

/-- Helper: strict monotonicity of `e^((c/m)t) v(t)` on `[0, T)` when `m v' + c v > 0`. -/
private theorem vel_strictMono_exp_mul_of_pos_global {m c k b g ε₀ S V T : ℝ} {x v : ℝ → ℝ}
    (h : IsMemsPhaseSolution m c k b g ε₀ S V T x v) (hm : 0 < m)
    (hpos : ∀ t ∈ Ico 0 T, 0 < m * memsAccel m c k b g ε₀ S V (x t) (v t) + c * v t) :
    StrictMonoOn (fun t ↦ Real.exp ((c / m) * t) * v t) (Ico 0 T) := by
  let y : ℝ → ℝ := fun t ↦ Real.exp ((c / m) * t) * v t
  let y' : ℝ → ℝ := fun t ↦
    Real.exp ((c / m) * t) / m * (m * memsAccel m c k b g ε₀ S V (x t) (v t) + c * v t)
  have hy_deriv : ∀ t ∈ Ico 0 T, HasDerivWithinAt y (y' t) (Ico 0 T) t := fun t ht ↦ by
    have hexp : HasDerivAt (fun s ↦ Real.exp ((c / m) * s))
        (Real.exp ((c / m) * t) * (c / m)) t := by
      have hid := (hasDerivAt_id' t).const_mul (c / m)
      simpa only [mul_one] using hid.exp
    have hv := (h.hasDerivWithinAt_vel ht).mono (show Ico 0 T ⊆ Ici 0 from fun _ hu ↦ hu.1)
    refine (hexp.hasDerivWithinAt.mul hv).congr_deriv ?_
    dsimp only [y']
    field_simp [hm.ne']
    ring
  refine strictMonoOn_of_hasDerivWithinAt_pos (convex_Ico 0 T)
    (fun t ht ↦ (hy_deriv t ht).continuousWithinAt)
    (fun t ht ↦ (hy_deriv t (interior_subset ht)).mono interior_subset)
    fun t ht ↦ ?_
  dsimp only [y']
  exact mul_pos (div_pos (Real.exp_pos _) hm) (hpos t (interior_subset ht))

/-- Positively invariant wedge along any `IsMemsPhaseSolution`: when
`4m(k + 3 max(0, b) x_eq^2) ≤ c^2`, every solution satisfies `0 ≤ x(t) < x_eq`,
`0 ≤ v(t) < (c / (2m)) (x_eq - x(t))` on `[0, T)`, and `0 < v(t)` on `(0, T)`. -/
theorem invariant_wedge_phase {m c k b g ε₀ S V T φ_eq : ℝ} {x v : ℝ → ℝ}
    (hm : 0 < m) (hc : 0 < c) (hg : 0 < g) (hε₀ : 0 < ε₀) (hS : 0 < S) (hV : 0 < V)
    (hφ_mem : φ_eq ∈ Ioo 0 g) (hF_eq : pullbackPolyF b k g ε₀ S V φ_eq = 0)
    (hF_pos : ∀ φ ∈ Ioc φ_eq g, 0 < pullbackPolyF b k g ε₀ S V φ)
    (hdamp : 4 * m * (k + 3 * max 0 b * (g - φ_eq) ^ 2) ≤ c ^ 2)
    (hsol : IsMemsPhaseSolution m c k b g ε₀ S V T x v) :
    (∀ t ∈ Ico 0 T, 0 ≤ x t ∧ x t < g - φ_eq) ∧
      (∀ t ∈ Ico 0 T, 0 ≤ v t ∧ v t < (c / (2 * m)) * ((g - φ_eq) - x t)) ∧
      (∀ t ∈ Ioo 0 T, 0 < v t) := by
  let x_eq : ℝ := g - φ_eq
  have hx_eq_pos : 0 < x_eq := sub_pos.mpr hφ_mem.2
  let α : ℝ := c / (2 * m)
  have hα_pos : 0 < α := div_pos hc (mul_pos two_pos hm)
  have hα_sq : (k + 3 * max 0 b * x_eq ^ 2) / m ≤ α ^ 2 := by
    have hm2 : 0 < 4 * m ^ 2 := by positivity
    have hdiv := div_le_div_of_nonneg_right hdamp hm2.le
    refine le_trans (le_of_eq ?_) (hdiv.trans_eq ?_)
    · field_simp [hm.ne']; ring
    · dsimp only [α]; field_simp [hm.ne']; ring
  let w : ℝ → ℝ := fun t ↦ α * (x_eq - x t) - v t
  have hw_pos_of_le : ∀ t₁ ∈ Ico 0 T, (∀ s ∈ Ico 0 t₁, x s ≤ x_eq) →
      ∀ s ∈ Icc 0 t₁, 0 < w s := by
    intro t₁ ht₁ hx_le s hs
    have hsub : Icc 0 s ⊆ Ico 0 T := fun u hu ↦ ⟨hu.1, hu.2.trans_lt (hs.2.trans_lt ht₁.2)⟩
    have hw_cont : ContinuousOn w (Icc 0 s) :=
      ((continuousOn_const.fun_sub (hsol.continuousOn_pos.mono hsub)).const_mul α).fun_sub
        (hsol.continuousOn_vel.mono hsub)
    have hw_deriv : ∀ u ∈ Ioo 0 s,
        HasDerivAt w (-α * v u - memsAccel m c k b g ε₀ S V (x u) (v u)) u := fun u hu ↦
      ((((hasDerivAt_const u x_eq).fun_sub (hsol.hasDerivAt_pos
        ⟨hu.1, lt_trans hu.2 (lt_of_le_of_lt hs.2 ht₁.2)⟩)).const_mul α).fun_sub
        (hsol.hasDerivAt_vel ⟨hu.1, lt_trans hu.2 (lt_of_le_of_lt hs.2 ht₁.2)⟩)).congr_deriv
        (by ring)
    have hw_ineq : ∀ u ∈ Ioo 0 s,
        0 ≤ (-α * v u - memsAccel m c k b g ε₀ S V (x u) (v u)) + α * w u := fun u hu ↦ by
      have hu_Ico1 : u ∈ Ico 0 t₁ := ⟨hu.1.le, lt_of_lt_of_le hu.2 hs.2⟩
      have hx0 := hsol.nonneg hm hc.le hg hε₀ hS hV ⟨hu_Ico1.1, hu_Ico1.2.trans ht₁.2⟩
      have hacc := memsAccel_add_damping_le_of_root (c := c) (v := v u)
        hm hε₀.le hS.le hφ_mem hF_eq hx0 (hx_le u hu_Ico1)
      have hid : (-α * v u - memsAccel m c k b g ε₀ S V (x u) (v u)) + α * w u =
          α ^ 2 * (x_eq - x u) - (memsAccel m c k b g ε₀ S V (x u) (v u) + (c / m) * v u) := by
        dsimp only [w, α]; field_simp [hm.ne']; ring
      rw [hid]
      have hsq_mul := mul_le_mul_of_nonneg_right hα_sq (sub_nonneg.mpr (hx_le u hu_Ico1))
      linarith
    have hcomp := TauCeti.mul_exp_neg_integral_le_of_deriv_add_mul_nonneg hs.1
      hw_cont continuousOn_const intervalIntegrable_const hw_deriv hw_ineq
    rw [show w 0 = α * x_eq by simp [w, hsol.zero_fst, hsol.zero_snd]] at hcomp
    exact (mul_pos (mul_pos hα_pos hx_eq_pos) (Real.exp_pos _)).trans_le hcomp
  have hx_lt_all : ∀ t ∈ Ico 0 T, x t < x_eq := by
    intro t ht
    by_contra hge; push Not at hge
    let Scross : Set ℝ := Icc 0 t ∩ x ⁻¹' Ici x_eq
    have hS_ne : Scross.Nonempty := ⟨t, ⟨ht.1, le_rfl⟩, hge⟩
    have hS_bdd : BddBelow Scross := ⟨0, fun _ hs ↦ hs.1.1⟩
    let t₁ : ℝ := sInf Scross
    have ht₁_ge : 0 ≤ t₁ := le_csInf hS_ne fun _ hs ↦ hs.1.1
    have ht₁_le : t₁ ≤ t := csInf_le hS_bdd ⟨⟨ht.1, le_rfl⟩, hge⟩
    have hcont : ContinuousOn x (Icc 0 t) :=
      hsol.continuousOn_pos.mono fun s hs ↦ ⟨hs.1, hs.2.trans_lt ht.2⟩
    have hS_closed : IsClosed Scross :=
      hcont.preimage_isClosed_of_isClosed isClosed_Icc (isClosed_Ici (a := x_eq))
    have ht₁_mem : t₁ ∈ Scross := hS_closed.closure_eq ▸ csInf_mem_closure hS_ne hS_bdd
    have hx_le_t₁ : ∀ s ∈ Ico 0 t₁, x s ≤ x_eq := fun s hs ↦ by
      by_contra hsgt; push Not at hsgt
      linarith [hs.2, csInf_le hS_bdd (⟨⟨hs.1, hs.2.le.trans ht₁_le⟩, hsgt.le⟩ : s ∈ Scross)]
    have hw_nonneg : ∀ s ∈ Icc 0 t₁, 0 ≤ w s := fun s hs ↦
      (hw_pos_of_le t₁ ⟨ht₁_ge, ht₁_le.trans_lt ht.2⟩ hx_le_t₁ s hs).le
    let u : ℝ → ℝ := fun s ↦ x_eq - x s
    have hcomp := TauCeti.mul_exp_neg_integral_le_of_deriv_add_mul_nonneg (q := fun _ ↦ α)
      (f' := fun s ↦ -v s) ht₁_ge
      (continuousOn_const.fun_sub (hcont.mono (Icc_subset_Icc_right ht₁_le)))
      continuousOn_const intervalIntegrable_const
      (fun s hs ↦ ((hasDerivAt_const s x_eq).fun_sub (hsol.hasDerivAt_pos
        ⟨hs.1, lt_trans hs.2 (lt_of_le_of_lt ht₁_le ht.2)⟩)).congr_deriv (by ring))
      fun s hs ↦ by
        have hws := hw_nonneg s (Ioo_subset_Icc_self hs)
        dsimp only [w, u] at *; linarith
    rw [hsol.zero_fst, sub_zero] at hcomp
    have hut₁ : 0 < x_eq - x t₁ :=
      (mul_pos hx_eq_pos (Real.exp_pos _)).trans_le hcomp
    have hxt₁_ge : x_eq ≤ x t₁ := mem_Ici.mp ht₁_mem.2
    linarith
  have hw_pos_all : ∀ t ∈ Ico 0 T, 0 < w t := fun t ht ↦
    hw_pos_of_le t ht (fun s hs ↦ (hx_lt_all s ⟨hs.1, hs.2.trans ht.2⟩).le) t
      (right_mem_Icc.mpr ht.1)
  have hpos_acc : ∀ t ∈ Ico 0 T,
      0 < m * memsAccel m c k b g ε₀ S V (x t) (v t) + c * v t := fun t ht ↦ by
    rw [hsol.mul_accel_add_damping_eq hm.ne' ht]
    have hx0 := hsol.nonneg hm hc.le hg hε₀ hS hV ht
    have hxlt := hx_lt_all t ht
    exact div_pos (hF_pos (g - x t) ⟨by dsimp [x_eq] at hxlt; linarith, by linarith⟩)
      (sq_pos_of_pos (sub_pos.mpr (hsol.lt_gap ht)))
  have hy_mono := vel_strictMono_exp_mul_of_pos_global hsol hm hpos_acc
  have hv_pos : ∀ t ∈ Ioo 0 T, 0 < v t := fun t ht ↦ by
    have hlt := hy_mono ⟨le_rfl, hsol.pos⟩ ⟨ht.1.le, ht.2⟩ ht.1
    dsimp only at hlt
    rw [show Real.exp ((c / m) * 0) * v 0 = 0 by simp [hsol.zero_snd]] at hlt
    exact pos_of_mul_pos_right hlt (Real.exp_pos _).le
  have hv_nonneg : ∀ t ∈ Ico 0 T, 0 ≤ v t := fun t ht ↦ by
    rcases eq_or_lt_of_le ht.1 with rfl | ht0
    · simp [hsol.zero_snd]
    · exact (hv_pos t ⟨ht0, ht.2⟩).le
  exact ⟨fun t ht ↦ ⟨hsol.nonneg hm hc.le hg hε₀ hS hV ht, hx_lt_all t ht⟩,
    fun t ht ↦ ⟨hv_nonneg t ht, by have hwt := hw_pos_all t ht; dsimp only [w, α] at hwt; linarith⟩,
    hv_pos⟩

/-- Invariant wedge for scalar `IsMemsSolution` under `4m(k + 3 max(0, b) x_eq^2) ≤ c^2`. -/
theorem invariant_wedge {m c k b g ε₀ S V T φ_eq : ℝ} {x : ℝ → ℝ}
    (hm : 0 < m) (hc : 0 < c) (hg : 0 < g) (hε₀ : 0 < ε₀) (hS : 0 < S) (hV : 0 < V)
    (hφ_mem : φ_eq ∈ Ioo 0 g) (hF_eq : pullbackPolyF b k g ε₀ S V φ_eq = 0)
    (hF_pos : ∀ φ ∈ Ioc φ_eq g, 0 < pullbackPolyF b k g ε₀ S V φ)
    (hdamp : 4 * m * (k + 3 * max 0 b * (g - φ_eq) ^ 2) ≤ c ^ 2)
    (hsol : IsMemsSolution m c k b g ε₀ S V T x) :
    (∀ t ∈ Ico 0 T, 0 ≤ x t ∧ x t < g - φ_eq) ∧
      (∀ t ∈ Ico 0 T,
        0 ≤ derivWithin x (Ici 0) t ∧
          derivWithin x (Ici 0) t < (c / (2 * m)) * ((g - φ_eq) - x t)) ∧
      (∀ t ∈ Ioo 0 T, 0 < deriv x t ∧ deriv x t < (c / (2 * m)) * ((g - φ_eq) - x t)) := by
  have hp := (isMemsSolution_def m c k b g ε₀ S V T x).mp hsol
  obtain ⟨hx_bd, hv_bd, hv_pos⟩ :=
    invariant_wedge_phase hm hc hg hε₀ hS hV hφ_mem hF_eq hF_pos hdamp hp
  refine ⟨hx_bd, hv_bd, fun t ht ↦ ?_⟩
  rw [← hsol.derivWithin_eq_deriv ht]
  exact ⟨hv_pos t ht, (hv_bd t ⟨ht.1.le, ht.2⟩).2⟩

/-- Global existence and monotone convergence `x(t) → x_eq = g - φ_eq`, `x'(t) → 0` under the
invariant-wedge damping condition. -/
private lemma globSol {m c k b g ε₀ S V : ℝ} {x : ℝ → ℝ}
    (hglob : IsGlobalMemsSolution m c k b g ε₀ S V x) {T : ℝ} (hT : 0 < T) :
    IsMemsSolution m c k b g ε₀ S V T x :=
  (isGlobalMemsSolution_def m c k b g ε₀ S V x).mp hglob T hT

private lemma globPhase {m c k b g ε₀ S V : ℝ} {x : ℝ → ℝ}
    (hglob : IsGlobalMemsSolution m c k b g ε₀ S V x) {T : ℝ} (hT : 0 < T) :
    IsMemsPhaseSolution m c k b g ε₀ S V T x (derivWithin x (Ici 0)) :=
  (isMemsSolution_def m c k b g ε₀ S V T x).mp (globSol hglob hT)

theorem global_convergence_of_wedge {m c k b g ε₀ S V φ_eq : ℝ}
    (hm : 0 < m) (hc : 0 < c) (hg : 0 < g) (hε₀ : 0 < ε₀) (hS : 0 < S) (hV : 0 < V)
    (hφ_mem : φ_eq ∈ Ioo 0 g) (hF_eq : pullbackPolyF b k g ε₀ S V φ_eq = 0)
    (hF_pos : ∀ φ ∈ Ioc φ_eq g, 0 < pullbackPolyF b k g ε₀ S V φ)
    (hdamp : 4 * m * (k + 3 * max 0 b * (g - φ_eq) ^ 2) ≤ c ^ 2) :
    (∃ x : ℝ → ℝ, IsGlobalMemsSolution m c k b g ε₀ S V x) ∧
      ∀ x : ℝ → ℝ, IsGlobalMemsSolution m c k b g ε₀ S V x →
        (∀ t ≥ 0, 0 ≤ x t ∧ x t < g - φ_eq ∧
          0 ≤ derivWithin x (Ici 0) t ∧
          derivWithin x (Ici 0) t < (c / (2 * m)) * ((g - φ_eq) - x t)) ∧
        (∀ t > 0, 0 < deriv x t ∧ deriv x t < (c / (2 * m)) * ((g - φ_eq) - x t)) ∧
        StrictMonoOn x (Ici 0) ∧
        Tendsto x atTop (𝓝 (g - φ_eq)) ∧
        Tendsto (deriv x) atTop (𝓝 0) := by
  let x_eq : ℝ := g - φ_eq
  have hx_eq_lt : x_eq < g := by dsimp [x_eq]; linarith [hφ_mem.1]
  have hex : ∃ x : ℝ → ℝ, IsGlobalMemsSolution m c k b g ε₀ S V x :=
    IsGlobalMemsSolution.of_upper_bound hm hc.le hg hε₀ hS hV hx_eq_lt
      fun T _ x hsol t ht ↦
        ((invariant_wedge hm hc hg hε₀ hS hV hφ_mem hF_eq hF_pos hdamp hsol).1 t ht).2.le
  refine ⟨hex, fun x hglob ↦ ?_⟩
  have hIci_bounds : ∀ t ≥ 0, 0 ≤ x t ∧ x t < x_eq ∧
      0 ≤ derivWithin x (Ici 0) t ∧
      derivWithin x (Ici 0) t < (c / (2 * m)) * (x_eq - x t) := fun t ht ↦ by
    have hsol := globSol hglob (by linarith : 0 < t + 1)
    have hw := invariant_wedge hm hc hg hε₀ hS hV hφ_mem hF_eq hF_pos hdamp hsol
    exact ⟨(hw.1 t ⟨ht, by linarith⟩).1, (hw.1 t ⟨ht, by linarith⟩).2,
      (hw.2.1 t ⟨ht, by linarith⟩).1, (hw.2.1 t ⟨ht, by linarith⟩).2⟩
  have hIoi_bounds : ∀ t > 0, 0 < deriv x t ∧ deriv x t < (c / (2 * m)) * (x_eq - x t) :=
    fun t ht ↦
      (invariant_wedge hm hc hg hε₀ hS hV hφ_mem hF_eq hF_pos hdamp
        (globSol hglob (by linarith : 0 < t + 1))).2.2 t ⟨ht, by linarith⟩
  have hx_strict : StrictMonoOn x (Ici 0) :=
    strictMonoOn_of_hasDerivWithinAt_pos (f' := deriv x) (convex_Ici 0)
      (fun t ht ↦ ((globPhase hglob (by linarith [mem_Ici.mp ht] : 0 < t + 1)).hasDerivWithinAt_pos
        ⟨mem_Ici.mp ht, lt_add_one t⟩).continuousWithinAt)
      (fun t ht ↦ (hglob.secondOrderODE (by rwa [interior_Ici] at ht)).1.hasDerivWithinAt.mono
        interior_subset)
      fun t ht ↦ (hIoi_bounds t (by rwa [interior_Ici] at ht)).1
  have hS_ne : (x '' Ici 0).Nonempty := ⟨x 0, 0, mem_Ici.mpr le_rfl, rfl⟩
  have hS_bdd : BddAbove (x '' Ici 0) :=
    ⟨x_eq, by rintro _ ⟨t, ht, rfl⟩; exact (hIci_bounds t ht).2.1.le⟩
  let L : ℝ := sSup (x '' Ici 0)
  have hL_ge0 : 0 ≤ L := by
    have h0 := le_csSup hS_bdd ⟨0, mem_Ici.mpr le_rfl, rfl⟩
    rwa [(globSol hglob zero_lt_one).zero] at h0
  have hL_le : L ≤ x_eq := csSup_le hS_ne
    (by rintro _ ⟨t, ht, rfl⟩; exact (hIci_bounds t ht).2.1.le)
  have hx_tendsto_L : Tendsto x atTop (𝓝 L) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨_, ⟨t₀, ht₀, rfl⟩, hy⟩ := exists_lt_of_lt_csSup hS_ne (by linarith : L - ε < L)
    refine ⟨t₀, fun t ht ↦ ?_⟩
    have hxt_ge : x t₀ ≤ x t := hx_strict.monotoneOn ht₀ (ht₀.trans ht) ht
    have hxt_le : x t ≤ L := le_csSup hS_bdd ⟨t, ht₀.trans ht, rfl⟩
    rw [Real.dist_eq, abs_lt]
    exact ⟨by linarith, by linarith⟩
  have hL_eq : L = x_eq := by
    by_contra hne
    have hL_lt : L < x_eq := lt_of_le_of_ne hL_le hne
    have hcontF : ContinuousOn (fun u ↦ pullbackPolyF b k g ε₀ S V (g - u)) (Icc 0 L) :=
      (continuous_pullbackPolyF b k g ε₀ S V).comp_continuousOn
        (continuousOn_const.fun_sub continuousOn_id)
    obtain ⟨u₀, hu₀_mem, hu₀_min⟩ := isCompact_Icc.exists_isMinOn ⟨0, left_mem_Icc.mpr hL_ge0⟩
      hcontF
    let δ : ℝ := pullbackPolyF b k g ε₀ S V (g - u₀)
    have hδ_pos : 0 < δ := hF_pos (g - u₀)
      ⟨by dsimp [x_eq] at hL_lt; linarith [hu₀_mem.2], by linarith [hu₀_mem.1]⟩
    let v : ℝ → ℝ := derivWithin x (Ici 0)
    let M₁ : ℝ := m * ((c / (2 * m)) * x_eq) + c * L
    let t₁ : ℝ := max 1 ((M₁ + 1) * g ^ 2 / δ)
    have ht₁_pos : 0 < t₁ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    have hsol := globPhase hglob (by linarith : 0 < t₁ + 1)
    have hmom : (δ / g ^ 2) * t₁ ≤ m * v t₁ + c * x t₁ := by
      let q : ℝ → ℝ := fun s ↦ m * v s + c * x s - (δ / g ^ 2) * s
      have hsub : Icc 0 t₁ ⊆ Ico 0 (t₁ + 1) := fun s hs ↦ ⟨hs.1, by linarith [hs.2]⟩
      have hq_deriv : ∀ s ∈ Icc 0 t₁, HasDerivWithinAt q
          (m * memsAccel m c k b g ε₀ S V (x s) (v s) + c * v s - δ / g ^ 2) (Icc 0 t₁) s :=
        fun s hs ↦ by
          have hx_d := (hsol.hasDerivWithinAt_pos (hsub hs)).mono (fun _ hu ↦ (hsub hu).1)
          have hv_d := (hsol.hasDerivWithinAt_vel (hsub hs)).mono (fun _ hu ↦ (hsub hu).1)
          have ht_d := ((hasDerivAt_id' s).const_mul (δ / g ^ 2)).hasDerivWithinAt (s := Icc 0 t₁)
          exact (((hv_d.const_mul m).fun_add (hx_d.const_mul c)).fun_sub ht_d).congr_deriv
            (by simp [v])
      have hq_mono : MonotoneOn q (Icc 0 t₁) := monotoneOn_of_hasDerivWithinAt_nonneg
        (convex_Icc 0 t₁) (fun s hs ↦ (hq_deriv s hs).continuousWithinAt)
        (fun s hs ↦ (hq_deriv s (interior_subset hs)).mono interior_subset) fun s hs ↦ by
          have hs_mem := interior_subset hs
          have hs_Ico : s ∈ Ico 0 (t₁ + 1) := hsub hs_mem
          rw [hsol.mul_accel_add_damping_eq hm.ne' hs_Ico]
          have hF_ge : δ ≤ pullbackPolyF b k g ε₀ S V (g - x s) :=
            hu₀_min ⟨(hIci_bounds s hs_mem.1).1, le_csSup hS_bdd ⟨s, hs_mem.1, rfl⟩⟩
          have hgx_sq_pos : 0 < (g - x s) ^ 2 := sq_pos_of_pos (sub_pos.mpr (hsol.lt_gap hs_Ico))
          have hgx_sq_le : (g - x s) ^ 2 ≤ g ^ 2 := by
            have := (hIci_bounds s hs_mem.1).1; have := hsol.lt_gap hs_Ico; nlinarith
          have hdiv1 := div_le_div_of_nonneg_left hδ_pos.le hgx_sq_pos hgx_sq_le
          have hdiv2 := div_le_div_of_nonneg_right hF_ge hgx_sq_pos.le
          linarith
      have hq0 : q 0 = 0 := by simp [q, hsol.zero_fst, v, hsol.zero_snd]
      have hle := hq_mono (left_mem_Icc.mpr ht₁_pos.le) (right_mem_Icc.mpr ht₁_pos.le) ht₁_pos.le
      rw [hq0] at hle; dsimp only [q] at hle; linarith
    have hxt₁_le : x t₁ ≤ L := le_csSup hS_bdd ⟨t₁, ht₁_pos.le, rfl⟩
    have hvt₁_le : v t₁ ≤ (c / (2 * m)) * x_eq := by
      have := (hIci_bounds t₁ ht₁_pos.le).2.2.2; have := (hIci_bounds t₁ ht₁_pos.le).1
      have : 0 ≤ c / (2 * m) := by positivity
      nlinarith
    have hmom_upper : m * v t₁ + c * x t₁ ≤ M₁ := by dsimp only [M₁]; nlinarith
    have hmom_lower : M₁ + 1 ≤ (δ / g ^ 2) * t₁ := by
      have hg2 : 0 < g ^ 2 := sq_pos_of_pos hg
      have h1 : M₁ + 1 = (δ / g ^ 2) * ((M₁ + 1) * g ^ 2 / δ) := by
        field_simp [hδ_pos.ne', hg2.ne']
      rw [h1]
      exact mul_le_mul_of_nonneg_left (le_max_right _ _) (by positivity)
    linarith
  rw [hL_eq] at hx_tendsto_L
  have hv_tendsto : Tendsto (deriv x) atTop (𝓝 0) := by
    have hupper : Tendsto (fun t ↦ (c / (2 * m)) * (x_eq - x t)) atTop (𝓝 0) := by
      simpa using ((tendsto_const_nhds (x := x_eq)).sub hx_tendsto_L).const_mul (c / (2 * m))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper ?_ ?_
    · filter_upwards [eventually_gt_atTop 0] with t ht
      exact (hIoi_bounds t ht).1.le
    · filter_upwards [eventually_gt_atTop 0] with t ht
      exact (hIoi_bounds t ht).2.le
  exact ⟨hIci_bounds, hIoi_bounds, hx_strict, hx_tendsto_L, hv_tendsto⟩

/-- Second-order Taylor expansion of `pullbackPolyF` around `φ`. -/
private lemma pullbackPolyF_taylor_deg2 (b k g ε₀ S V φ u : ℝ) :
    pullbackPolyF b k g ε₀ S V (φ + u) =
      pullbackPolyF b k g ε₀ S V φ + u * (φ * pullbackPolyG b k g φ) +
        u ^ 2 * (pullbackPolyH b k g φ +
          (10 * b * φ ^ 2 - 12 * b * g * φ + k + 3 * b * g ^ 2) * u +
          (5 * b * φ - 3 * b * g) * u ^ 2 + b * u ^ 3) := by
  rw [pullbackPolyF_def, pullbackPolyF_def, pullbackPolyG_def, pullbackPolyH_def]
  ring

/-- `HasDerivAt` for `x` and `derivWithin x (Ici 0)` at any `t > 0` along a global solution. -/
private lemma globalMems_derivWithin_hasDerivAt {m c k b g ε₀ S V : ℝ} {x : ℝ → ℝ}
    (hglob : IsGlobalMemsSolution m c k b g ε₀ S V x) {t : ℝ} (ht : 0 < t) :
    HasDerivAt x (derivWithin x (Ici 0) t) t ∧
      HasDerivAt (derivWithin x (Ici 0))
        (memsAccel m c k b g ε₀ S V (x t) (derivWithin x (Ici 0) t)) t := by
  have hode := hglob.secondOrderODE ht
  have hv_eq : derivWithin x (Ici 0) =ᶠ[𝓝 t] deriv x := by
    refine Filter.eventuallyEq_of_mem (Ioo_mem_nhds ht (lt_add_one t)) fun s hs ↦ ?_
    exact (globSol hglob (by linarith : 0 < t + 2)).derivWithin_eq_deriv ⟨hs.1, by linarith [hs.2]⟩
  have hv_at : derivWithin x (Ici 0) t = deriv x t := hv_eq.eq_of_nhds
  exact ⟨by simpa only [hv_at] using hode.1,
    by simpa only [hv_at] using hode.2.congr_of_eventuallyEq hv_eq⟩

/-- Quantitative $O(t^{-1})$ convergence rate in the critical degenerate regime
($G(\varphi_{\mathrm{eq}}) = 0$ and $H(\varphi_{\mathrm{eq}}) > 0$) under the invariant-wedge
damping condition. -/
theorem asymptotic_inv_of_wedge {m c k b g ε₀ S V φ_eq : ℝ} {x : ℝ → ℝ}
    (hm : 0 < m) (hc : 0 < c) (hg : 0 < g) (hε₀ : 0 < ε₀) (hS : 0 < S) (hV : 0 < V)
    (hφ_mem : φ_eq ∈ Ioo 0 g) (hF_eq : pullbackPolyF b k g ε₀ S V φ_eq = 0)
    (hG_eq : pullbackPolyG b k g φ_eq = 0) (hH_pos : 0 < pullbackPolyH b k g φ_eq)
    (hF_pos : ∀ φ ∈ Ioc φ_eq g, 0 < pullbackPolyF b k g ε₀ S V φ)
    (hdamp : 4 * m * (k + 3 * max 0 b * (g - φ_eq) ^ 2) ≤ c ^ 2)
    (hglob : IsGlobalMemsSolution m c k b g ε₀ S V x) :
    (∃ C > 0, ∀ t > 0, 0 < (g - φ_eq) - x t ∧ (g - φ_eq) - x t ≤ C * t⁻¹) ∧
      (fun t ↦ x t - (g - φ_eq)) =O[atTop] (fun t ↦ t⁻¹) := by
  let x_eq : ℝ := g - φ_eq
  have hx_eq_pos : 0 < x_eq := sub_pos.mpr hφ_mem.2
  obtain ⟨hIci, hIoi, _, _, _⟩ :=
    (global_convergence_of_wedge hm hc hg hε₀ hS hV hφ_mem hF_eq hF_pos hdamp).2 x hglob
  let Q : ℝ → ℝ := fun u ↦ pullbackPolyH b k g φ_eq +
    (10 * b * φ_eq ^ 2 - 12 * b * g * φ_eq + k + 3 * b * g ^ 2) * u +
    (5 * b * φ_eq - 3 * b * g) * u ^ 2 + b * u ^ 3
  have hQ_cont : Continuous Q := by continuity
  have hQ_pos : ∀ u ∈ Icc 0 x_eq, 0 < Q u := fun u hu ↦ by
    rcases eq_or_lt_of_le hu.1 with rfl | hu_pos
    · simpa [Q] using hH_pos
    · have hF_u : 0 < pullbackPolyF b k g ε₀ S V (φ_eq + u) :=
        hF_pos (φ_eq + u) ⟨by linarith, by dsimp [x_eq] at hu; linarith [hu.2]⟩
      have hfac := pullbackPolyF_taylor_deg2 b k g ε₀ S V φ_eq u
      rw [hF_eq, hG_eq, mul_zero, mul_zero, zero_add, zero_add] at hfac
      change pullbackPolyF b k g ε₀ S V (φ_eq + u) = u ^ 2 * Q u at hfac
      rw [hfac] at hF_u; exact pos_of_mul_pos_right hF_u (sq_nonneg u)
  obtain ⟨u₀, hu₀_mem, hu₀_min⟩ := isCompact_Icc.exists_isMinOn ⟨0, left_mem_Icc.mpr hx_eq_pos.le⟩
    hQ_cont.continuousOn
  let mQ : ℝ := Q u₀
  have hmQ_pos : 0 < mQ := hQ_pos u₀ hu₀_mem
  let v : ℝ → ℝ := derivWithin x (Ici 0)
  let y : ℝ → ℝ := fun t ↦ (x_eq - x t) - (m / c) * v t
  have hy_bounds : ∀ t ≥ 0, (1 / 2) * (x_eq - x t) ≤ y t ∧ y t ≤ x_eq - x t := fun t ht ↦ by
    have hbd := hIci t ht
    have hv_lo : 0 ≤ (m / c) * v t := mul_nonneg (div_pos hm hc).le hbd.2.2.1
    have hv_hi : (m / c) * v t ≤ (1 / 2) * (x_eq - x t) :=
      (mul_le_mul_of_nonneg_left hbd.2.2.2.le (div_pos hm hc).le).trans_eq
        (by field_simp [hm.ne', hc.ne']; ring)
    dsimp only [y]; constructor <;> linarith
  have hy_pos : ∀ t ≥ 0, 0 < y t := fun t ht ↦ by
    have := (hIci t ht).2.1; linarith [(hy_bounds t ht).1]
  have hy_cont : ∀ T > 0, ContinuousOn y (Icc 0 T) := fun T hT ↦ by
    have hsol := globPhase hglob (by linarith : 0 < T + 1)
    have hsub : Icc 0 T ⊆ Ico 0 (T + 1) := fun s hs ↦ ⟨hs.1, by linarith [hs.2]⟩
    exact (continuousOn_const.fun_sub (hsol.continuousOn_pos.mono hsub)).fun_sub
      ((hsol.continuousOn_vel.mono hsub).const_mul (m / c))
  have hy_deriv : ∀ t > 0,
      HasDerivAt y (-pullbackPolyF b k g ε₀ S V (g - x t) / (c * (g - x t) ^ 2)) t := by
    intro t ht
    obtain ⟨hxd, hvd⟩ := globalMems_derivWithin_hasDerivAt hglob ht
    refine (((hasDerivAt_const t x_eq).fun_sub hxd).fun_sub (hvd.const_mul (m / c))).congr_deriv ?_
    have hxg_lt : x t < g :=
      (globPhase hglob (by linarith : 0 < t + 1)).lt_gap ⟨ht.le, by linarith⟩
    have hid := memsAccel_eq_sub_div hm.ne' hxg_lt.ne c k b ε₀ S V (v t)
    rw [← pullbackPolyF_def b k g ε₀ S V (g - x t)] at hid
    have hgx_ne : g - x t ≠ 0 := (sub_pos.mpr hxg_lt).ne'
    have hmul : (m * memsAccel m c k b g ε₀ S V (x t) (v t) + c * v t) * (g - x t) ^ 2 =
        pullbackPolyF b k g ε₀ S V (g - x t) :=
      (eq_div_iff (pow_ne_zero 2 hgx_ne)).mp hid
    dsimp only [v] at hmul
    field_simp [hc.ne', hgx_ne]
    linarith
  let κ₀ : ℝ := mQ / (c * g ^ 2)
  have hκ₀_pos : 0 < κ₀ := div_pos hmQ_pos (mul_pos hc (sq_pos_of_pos hg))
  have hz_bound : ∀ t ≥ 0, κ₀ * t < (y t)⁻¹ := by
    intro t ht
    let z : ℝ → ℝ := fun s ↦ (y s)⁻¹
    have hsub_cc : Icc 0 t ⊆ Icc 0 (t + 1) := fun s hs ↦ ⟨hs.1, by linarith [hs.2]⟩
    have hz_cont : ContinuousOn (fun s ↦ z s - κ₀ * s) (Icc 0 t) :=
      ContinuousOn.fun_sub
        (((hy_cont (t + 1) (by linarith)).mono hsub_cc).inv₀
          fun s (hs : s ∈ Icc 0 t) ↦ (hy_pos s hs.1).ne')
        (continuousOn_id.const_mul κ₀)
    have hz_mono : MonotoneOn (fun s ↦ z s - κ₀ * s) (Icc 0 t) := by
      have hsd : ∀ s ∈ interior (Icc 0 t), HasDerivAt (fun u ↦ z u - κ₀ * u)
          (-(-pullbackPolyF b k g ε₀ S V (g - x s) / (c * (g - x s) ^ 2)) / y s ^ 2 - κ₀ * 1)
          s := fun s hs ↦ by
        rw [interior_Icc] at hs
        exact ((hy_deriv s hs.1).inv (hy_pos s hs.1.le).ne').fun_sub
          ((hasDerivAt_id' s).const_mul κ₀)
      refine monotoneOn_of_deriv_nonneg (convex_Icc 0 t) hz_cont
        (fun s hs ↦ (hsd s hs).differentiableAt.differentiableWithinAt) fun s hs ↦ ?_
      rw [(hsd s hs).deriv]; rw [interior_Icc] at hs
      have hs0 : 0 ≤ s := hs.1.le
      have hxs_bd := hIci s hs0
      have hF_low : mQ * (x_eq - x s) ^ 2 ≤ pullbackPolyF b k g ε₀ S V (g - x s) := by
        have hfac := pullbackPolyF_taylor_deg2 b k g ε₀ S V φ_eq (x_eq - x s)
        rw [hF_eq, hG_eq, mul_zero, mul_zero, zero_add, zero_add,
          show φ_eq + (x_eq - x s) = g - x s by dsimp [x_eq]; ring] at hfac
        change pullbackPolyF b k g ε₀ S V (g - x s) = (x_eq - x s) ^ 2 * Q (x_eq - x s) at hfac
        rw [hfac, mul_comm mQ]
        exact mul_le_mul_of_nonneg_left
          (hu₀_min ⟨by linarith [hxs_bd.2.1], by linarith [hxs_bd.1]⟩) (sq_nonneg _)
      have hy_sq_le : y s ^ 2 ≤ (x_eq - x s) ^ 2 := by
        have := hy_bounds s hs0; have := (hy_pos s hs0).le; nlinarith
      have hgx_pos : 0 < g - x s := by linarith [hxs_bd.2.1, hφ_mem.1]
      have hden_pos : 0 < c * (g - x s) ^ 2 * y s ^ 2 :=
        mul_pos (mul_pos hc (sq_pos_of_pos hgx_pos)) (sq_pos_of_pos (hy_pos s hs0))
      have hden_le : c * (g - x s) ^ 2 * y s ^ 2 ≤ c * g ^ 2 * (x_eq - x s) ^ 2 :=
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (by nlinarith [hxs_bd.1]) hc.le) (sq_nonneg _)).trans
          (mul_le_mul_of_nonneg_left hy_sq_le (by positivity))
      have hκ_le : κ₀ ≤ pullbackPolyF b k g ε₀ S V (g - x s) / (c * (g - x s) ^ 2 * y s ^ 2) := by
        rw [le_div_iff₀ hden_pos]
        have h1 := mul_le_mul_of_nonneg_left hden_le hκ₀_pos.le
        have h2 : κ₀ * (c * g ^ 2 * (x_eq - x s) ^ 2) = mQ * (x_eq - x s) ^ 2 := by
          dsimp only [κ₀]; field_simp [hc.ne', hg.ne']
        linarith
      have heq_deriv : -(-pullbackPolyF b k g ε₀ S V (g - x s) / (c * (g - x s) ^ 2)) / y s ^ 2 -
          κ₀ * 1 = pullbackPolyF b k g ε₀ S V (g - x s) / (c * (g - x s) ^ 2 * y s ^ 2) - κ₀ := by
        field_simp [hc.ne', hgx_pos.ne', (hy_pos s hs0).ne']
      rw [heq_deriv]; exact sub_nonneg.mpr hκ_le
    have hle := hz_mono (left_mem_Icc.mpr ht) (right_mem_Icc.mpr ht) ht
    have hz0 : 0 < z 0 := inv_pos.mpr (hy_pos 0 le_rfl)
    simp only [mul_zero, sub_zero] at hle; dsimp only [z] at hz0 hle; linarith
  have hbound_t : ∀ t > 0, 0 < x_eq - x t ∧ x_eq - x t ≤ (2 / κ₀) * t⁻¹ := fun t ht ↦ by
    have hxt_pos : 0 < x_eq - x t := sub_pos.mpr (hIci t ht.le).2.1
    have hy_pos_t : 0 < y t := hy_pos t ht.le
    have hy_mul : (κ₀ * t) * y t < 1 := by
      have h := mul_lt_mul_of_pos_right (hz_bound t ht.le) hy_pos_t
      rwa [inv_mul_cancel₀ hy_pos_t.ne'] at h
    have hy_le : y t ≤ κ₀⁻¹ * t⁻¹ := by
      have h := (le_div_iff₀' (mul_pos hκ₀_pos ht)).mpr hy_mul.le; rwa [one_div, mul_inv] at h
    refine ⟨hxt_pos, (by linarith [(hy_bounds t ht.le).1] : x_eq - x t ≤ 2 * y t).trans ?_⟩
    rw [show (2 / κ₀) * t⁻¹ = 2 * (κ₀⁻¹ * t⁻¹) by ring]
    exact mul_le_mul_of_nonneg_left hy_le zero_le_two
  refine ⟨⟨2 / κ₀, by positivity, fun t ht ↦ by simpa only [x_eq] using hbound_t t ht⟩, ?_⟩
  rw [Asymptotics.isBigO_iff]
  refine ⟨2 / κ₀, eventually_atTop.mpr ⟨1, fun t ht ↦ ?_⟩⟩
  have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one ht
  have hb := hbound_t t ht_pos
  rw [Real.norm_eq_abs, Real.norm_eq_abs, show x t - (g - φ_eq) = -(x_eq - x t) by
    dsimp [x_eq]; ring, abs_neg, abs_of_pos hb.1, abs_of_pos (inv_pos.mpr ht_pos)]
  exact hb.2

/-! ### 4. Sub-dynamic pull-in global convergence for arbitrary positive damping -/

/-- Energy-barrier trapping for `IsMemsPhaseSolution`: if `x_bar ∈ (0, g)` satisfies
`memsEnergy(0, 0) < memsPotential(x_bar)`, then `0 ≤ x(t) < x_bar` on `[0, T)`. -/
theorem memsPhaseSolution_lt_of_energy_barrier {m c k b g ε₀ S V T x_bar : ℝ}
    {x v : ℝ → ℝ}
    (hm : 0 < m) (hc : 0 ≤ c) (hg : 0 < g) (hε₀ : 0 < ε₀) (hS : 0 < S) (hV : 0 < V)
    (hxbar : x_bar ∈ Ioo 0 g)
    (hbarrier : memsEnergy m k b g ε₀ S V 0 0 < memsPotential k b g ε₀ S V x_bar)
    (hsol : IsMemsPhaseSolution m c k b g ε₀ S V T x v) :
    ∀ t ∈ Ico 0 T, 0 ≤ x t ∧ x t < x_bar := by
  intro t ht
  refine ⟨hsol.nonneg hm hc hg hε₀ hS hV ht, ?_⟩
  by_contra hge
  push Not at hge
  have hcont : ContinuousOn x (Icc 0 t) :=
    hsol.continuousOn_pos.mono fun s hs ↦ ⟨hs.1, hs.2.trans_lt ht.2⟩
  have hmem_iv : x_bar ∈ Icc (x 0) (x t) := ⟨by rw [hsol.zero_fst]; exact hxbar.1.le, hge⟩
  obtain ⟨s, hs_mem, hs_eq⟩ := intermediate_value_Icc ht.1 hcont hmem_iv
  have hs_Ico : s ∈ Ico 0 T := ⟨hs_mem.1, hs_mem.2.trans_lt ht.2⟩
  have hE := hsol.energy_le_zero hm hc hs_Ico
  rw [memsEnergy_def, hs_eq] at hE
  have hkin : 0 ≤ (1 / 2) * m * v s ^ 2 := by positivity
  linarith

/-- Energy-barrier trapping for scalar `IsMemsSolution`. -/
theorem memsSolution_lt_of_energy_barrier {m c k b g ε₀ S V T x_bar : ℝ} {x : ℝ → ℝ}
    (hm : 0 < m) (hc : 0 ≤ c) (hg : 0 < g) (hε₀ : 0 < ε₀) (hS : 0 < S) (hV : 0 < V)
    (hxbar : x_bar ∈ Ioo 0 g)
    (hbarrier : memsEnergy m k b g ε₀ S V 0 0 < memsPotential k b g ε₀ S V x_bar)
    (hsol : IsMemsSolution m c k b g ε₀ S V T x) :
    ∀ t ∈ Ico 0 T, 0 ≤ x t ∧ x t < x_bar :=
  memsPhaseSolution_lt_of_energy_barrier hm hc hg hε₀ hS hV hxbar hbarrier
    ((isMemsSolution_def m c k b g ε₀ S V T x).mp hsol)

/-- Elementary Barbalat lemma: a nonnegative, uniformly Lipschitz, continuous function on `[0, ∞)`
with uniformly bounded definite integrals `∫ t in 0..T, f t ≤ B` tends to `0` at `atTop`. -/
private lemma tendsto_zero_of_nonneg_lipschitz_integral_bdd {f : ℝ → ℝ}
    (hf_cont : ∀ T > 0, ContinuousOn f (Icc 0 T))
    (hf_nonneg : ∀ t ≥ 0, 0 ≤ f t)
    (hf_lip : ∃ L ≥ 0, ∀ t ≥ 0, ∀ s ≥ 0, |f t - f s| ≤ L * |t - s|)
    (hf_int : ∃ B : ℝ, ∀ T ≥ 0, ∫ t in (0 : ℝ)..T, f t ≤ B) :
    Tendsto f atTop (𝓝 0) := by
  classical
  obtain ⟨L, hL_nn, hL⟩ := hf_lip
  obtain ⟨B, hB⟩ := hf_int
  rw [Metric.tendsto_atTop]
  intro ε hε
  by_contra hnot
  push Not at hnot
  have hfreq : ∀ N : ℝ, ∃ t ≥ N, ε ≤ f t := fun N ↦ by
    obtain ⟨t, htN, htd⟩ := hnot (max N 0)
    have ht0 : 0 ≤ t := (le_max_right N 0).trans htN
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (hf_nonneg t ht0)] at htd
    exact ⟨t, (le_max_left N 0).trans htN, htd⟩
  let δ : ℝ := ε / (2 * (L + 1))
  have hδ_pos : 0 < δ := div_pos hε (by positivity)
  have hint_sub : ∀ {a b : ℝ}, 0 ≤ a → a ≤ b →
      IntervalIntegrable f MeasureTheory.volume a b := fun {a b} ha hab ↦
    ((hf_cont (b + 1) (by linarith)).mono
      (show Icc a b ⊆ Icc 0 (b + 1) from fun s hs ↦ ⟨ha.trans hs.1, by linarith [hs.2]⟩)
    ).intervalIntegrable_of_Icc hab
  have hstep_int : ∀ t ≥ 0, ε ≤ f t →
      (ε / 2) * δ ≤ ∫ s in t..(t + δ), f s := fun t ht hft ↦ by
    have hle_on : ∀ s ∈ Icc t (t + δ), ε / 2 ≤ f s := fun s hs ↦ by
      have hdiff := hL s (ht.trans hs.1) t ht
      have hst_abs : |s - t| ≤ δ := by
        rw [abs_of_nonneg (sub_nonneg.mpr hs.1)]; linarith [hs.2]
      have hLδ : L * δ < ε / 2 := by
        have h1 : L * δ = (L / (L + 1)) * (ε / 2) := by dsimp [δ]; field_simp
        have h2 : L / (L + 1) < 1 := (div_lt_one (by positivity)).mpr (lt_add_one L)
        rw [h1]; nlinarith [mul_lt_mul_of_pos_right h2 (half_pos hε)]
      linarith [(abs_le.mp (hdiff.trans (mul_le_mul_of_nonneg_left hst_abs hL_nn))).1]
    have hmono := intervalIntegral.integral_mono_on (by linarith : t ≤ t + δ)
      intervalIntegrable_const (hint_sub ht (by linarith)) hle_on
    have hconst : ∫ _ in t..(t + δ), (ε / 2) = (ε / 2) * δ := by
      simp [intervalIntegral.integral_const]; ring
    linarith
  let seq : ℕ → ℝ := Nat.rec ((hfreq 0).choose) fun _ prev ↦ (hfreq (prev + δ)).choose
  have hseq_prop : ∀ n : ℕ, 0 ≤ seq n ∧ ε ≤ f (seq n) ∧
      ((n : ℝ) + 1) * ((ε / 2) * δ) ≤ ∫ s in (0 : ℝ)..(seq n + δ), f s := by
    intro n
    induction n with
    | zero =>
      have h0 : 0 ≤ seq 0 ∧ ε ≤ f (seq 0) := (hfreq 0).choose_spec
      refine ⟨h0.1, h0.2, ?_⟩
      have hadd : (∫ s in (0 : ℝ)..(seq 0), f s) + (∫ s in (seq 0)..(seq 0 + δ), f s) =
          ∫ s in (0 : ℝ)..(seq 0 + δ), f s :=
        intervalIntegral.integral_add_adjacent_intervals
          (hint_sub le_rfl h0.1) (hint_sub h0.1 (by linarith))
      have hnn : 0 ≤ ∫ s in (0 : ℝ)..(seq 0), f s :=
        intervalIntegral.integral_nonneg h0.1 fun s hs ↦ hf_nonneg s hs.1
      have hseg := hstep_int (seq 0) h0.1 h0.2
      simp only [Nat.cast_zero, zero_add, one_mul]
      linarith
    | succ n ih =>
      have hspec : seq n + δ ≤ seq (n + 1) ∧ ε ≤ f (seq (n + 1)) :=
        (hfreq (seq n + δ)).choose_spec
      have hn1_nn : 0 ≤ seq (n + 1) := by linarith [ih.1, hspec.1]
      refine ⟨hn1_nn, hspec.2, ?_⟩
      have hint_a := hint_sub le_rfl (by linarith [ih.1] : (0 : ℝ) ≤ seq n + δ)
      have hint_b := hint_sub (by linarith [ih.1] : (0 : ℝ) ≤ seq n + δ) hspec.1
      have hint_c := hint_sub hn1_nn (by linarith : seq (n + 1) ≤ seq (n + 1) + δ)
      have hadd1 := intervalIntegral.integral_add_adjacent_intervals hint_a hint_b
      have hadd2 := intervalIntegral.integral_add_adjacent_intervals (hint_a.trans hint_b) hint_c
      have hnn : 0 ≤ ∫ s in (seq n + δ)..(seq (n + 1)), f s :=
        intervalIntegral.integral_nonneg hspec.1 fun s hs ↦
          hf_nonneg s (by linarith [ih.1, hs.1])
      have hseg := hstep_int (seq (n + 1)) hn1_nn hspec.2
      have hcast : (((n + 1 : ℕ) : ℝ) + 1) * ((ε / 2) * δ) =
          ((n : ℝ) + 1) * ((ε / 2) * δ) + (ε / 2) * δ := by push_cast; ring
      rw [hcast]
      linarith [ih.2.2]
  obtain ⟨N, hN⟩ := exists_nat_gt (B / ((ε / 2) * δ))
  have hpos_unit : 0 < (ε / 2) * δ := mul_pos (half_pos hε) hδ_pos
  have hgt : B < ((N : ℝ) + 1) * ((ε / 2) * δ) := by
    have hmul := (div_lt_iff₀ hpos_unit).mp hN
    linarith
  have hprop := hseq_prop N
  have hle := hB (seq N + δ) (by linarith [hprop.1])
  linarith

/-- Global convergence for **arbitrary** positive damping `c > 0` under a sub-dynamic energy
barrier `memsEnergy(0, 0) < memsPotential(x_bar)` when `φ₂` is the unique root of
`pullbackPolyF` in `[g - x_bar, g]`. -/
theorem global_convergence_of_subdynamic_energy {m c k b g ε₀ S V x_bar φ₂ : ℝ}
    (hm : 0 < m) (hc : 0 < c) (hg : 0 < g) (hε₀ : 0 < ε₀) (hS : 0 < S) (hV : 0 < V)
    (hxbar : x_bar ∈ Ioo 0 g)
    (hbarrier : memsEnergy m k b g ε₀ S V 0 0 < memsPotential k b g ε₀ S V x_bar)
    (hφ₂_uniq : ∀ φ ∈ Icc (g - x_bar) g, pullbackPolyF b k g ε₀ S V φ = 0 ↔ φ = φ₂) :
    (∃ x : ℝ → ℝ, IsGlobalMemsSolution m c k b g ε₀ S V x) ∧
      ∀ x : ℝ → ℝ, IsGlobalMemsSolution m c k b g ε₀ S V x →
        (∀ t ≥ 0, 0 ≤ x t ∧ x t < x_bar) ∧
        Tendsto (deriv x) atTop (𝓝 0) ∧
        Tendsto (fun t ↦ pullbackPolyF b k g ε₀ S V (g - x t)) atTop (𝓝 0) ∧
        Tendsto x atTop (𝓝 (g - φ₂)) := by
  have hex : ∃ x : ℝ → ℝ, IsGlobalMemsSolution m c k b g ε₀ S V x :=
    IsGlobalMemsSolution.of_upper_bound hm hc.le hg hε₀ hS hV hxbar.2
      fun T _ x hsol t ht ↦
        (memsSolution_lt_of_energy_barrier hm hc.le hg hε₀ hS hV hxbar hbarrier hsol t ht).2.le
  refine ⟨hex, fun x hglob ↦ ?_⟩
  have hxb_all : ∀ t ≥ 0, 0 ≤ x t ∧ x t < x_bar := fun t ht ↦
    memsSolution_lt_of_energy_barrier hm hc.le hg hε₀ hS hV hxbar hbarrier
      (globSol hglob (by linarith : 0 < t + 1)) t ⟨ht, lt_add_one t⟩
  have hgxbar_pos : 0 < g - x_bar := sub_pos.mpr hxbar.2
  let v : ℝ → ℝ := derivWithin x (Ici 0)
  let Mv : ℝ := Real.sqrt (2 * (memsEnergy m k b g ε₀ S V 0 0 -
    (min 0 (1 / 2 * k) * x_bar ^ 2 + min 0 (1 / 4 * b) * x_bar ^ 4 -
      (1 / 2) * ε₀ * S * V ^ 2 / (g - x_bar))) / m)
  have hMv_nn : 0 ≤ Mv := Real.sqrt_nonneg _
  have hv_bd : ∀ t ≥ 0, |v t| ≤ Mv := fun t ht ↦
    (globPhase hglob (by linarith : 0 < t + 1)).norm_vel_le_of_le hm hc.le hg hε₀ hS hV
      ⟨ht, lt_add_one t⟩ hxbar.2 (hxb_all t ht).2.le
  have hxbar_pos : 0 < x_bar := hxbar.1
  let Ma : ℝ := (|c| * Mv + |k| * x_bar + |b| * x_bar ^ 3 +
    (1 / 2) * ε₀ * S * V ^ 2 / (g - x_bar) ^ 2) / m
  have hMa_nn : 0 ≤ Ma := by positivity
  let a : ℝ → ℝ := fun t ↦ memsAccel m c k b g ε₀ S V (x t) (v t)
  have ha_bd : ∀ t ≥ 0, |a t| ≤ Ma := fun t ht ↦
    IsMemsPhaseSolution.accel_abs_le_of_le hm hε₀.le hS.le hxbar.2
      (hxb_all t ht).1 (hxb_all t ht).2.le (hv_bd t ht)
  have hv_lip : ∀ t ≥ 0, ∀ s ≥ 0, |v t - v s| ≤ Ma * |t - s| := fun t ht s hs ↦ by
    wlog hst : s ≤ t generalizing t s
    · rw [abs_sub_comm (v t), abs_sub_comm t]; exact this s hs t ht (le_of_not_ge hst)
    have hsol := globPhase hglob (by linarith : 0 < t + 1)
    have hsub : Icc s t ⊆ Ico 0 (t + 1) := fun u hu ↦ ⟨hs.trans hu.1, by linarith [hu.2]⟩
    have hmvt := norm_image_sub_le_of_norm_deriv_le_segment'
      (fun u hu ↦ (hsol.hasDerivWithinAt_vel (hsub hu)).mono (fun _ hmem ↦ (hsub hmem).1))
      (fun u hu ↦ (Real.norm_eq_abs _).trans_le (ha_bd u (hs.trans hu.1)))
      t (right_mem_Icc.mpr hst)
    rw [Real.norm_eq_abs] at hmvt; rw [abs_of_nonneg (sub_nonneg.mpr hst)]; exact hmvt
  have hv_sq_lip : ∀ t ≥ 0, ∀ s ≥ 0, |c * v t ^ 2 - c * v s ^ 2| ≤
      (2 * c * Mv * Ma) * |t - s| := fun t ht s hs ↦ by
    rw [show c * v t ^ 2 - c * v s ^ 2 = c * (v t + v s) * (v t - v s) by ring,
      abs_mul, abs_mul, abs_of_pos hc]
    have hsum : |v t + v s| ≤ 2 * Mv :=
      (abs_add_le (v t) (v s)).trans (by linarith [hv_bd t ht, hv_bd s hs])
    calc c * |v t + v s| * |v t - v s| ≤ c * (2 * Mv) * (Ma * |t - s|) := by
          gcongr; exact hv_lip t ht s hs
      _ = (2 * c * Mv * Ma) * |t - s| := by ring
  let Umin : ℝ := min 0 (1 / 2 * k) * x_bar ^ 2 + min 0 (1 / 4 * b) * x_bar ^ 4 -
    (1 / 2) * ε₀ * S * V ^ 2 / (g - x_bar)
  have hE_int : ∀ T ≥ 0, ∫ t in (0 : ℝ)..T, c * v t ^ 2 ≤
      memsEnergy m k b g ε₀ S V 0 0 - Umin := fun T hT ↦ by
    let E : ℝ → ℝ := fun t ↦ memsEnergy m k b g ε₀ S V (x t) (v t)
    have hsol := globPhase hglob (by linarith : 0 < T + 1)
    have hsub : Icc 0 T ⊆ Ico 0 (T + 1) := fun t ht ↦ ⟨ht.1, by linarith [ht.2]⟩
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hT
      (fun t ht ↦ ((hsol.hasDerivWithinAt_energy hm.ne' (hsub ht)).mono
        (fun _ hmem ↦ (hsub hmem).1)).continuousWithinAt)
      (fun t ht ↦ (hsol.hasDerivWithinAt_energy hm.ne'
        ⟨ht.1.le, by linarith [ht.2]⟩).hasDerivAt (Ici_mem_nhds ht.1))
      ((((hsol.continuousOn_vel.mono hsub).pow 2).const_mul (-c)).intervalIntegrable_of_Icc hT)
    have hneg_eq : (fun t ↦ -c * v t ^ 2) = fun t ↦ -(c * v t ^ 2) := funext fun t ↦ by ring
    rw [hneg_eq, intervalIntegral.integral_neg] at hftc
    have hE0 : E 0 = memsEnergy m k b g ε₀ S V 0 0 := by
      simp [E, hsol.zero_fst, v, hsol.zero_snd]
    have hET : Umin ≤ E T := by
      have hpot := memsPotential_ge_of_nonneg_le (k := k) (b := b) (V := V) hε₀.le hS.le
        hxbar.2 (hxb_all T hT).1 (hxb_all T hT).2.le
      have hkin : 0 ≤ (1 / 2) * m * v T ^ 2 := by positivity
      dsimp only [E, Umin]; rw [memsEnergy_def]; linarith
    linarith
  have hv_sq_cont : ∀ T > 0, ContinuousOn (fun t ↦ c * v t ^ 2) (Icc 0 T) := fun T hT ↦ by
    have hsub : Icc 0 T ⊆ Ico 0 (T + 1) := fun t ht ↦ ⟨ht.1, by linarith [ht.2]⟩
    exact (((globPhase hglob (by linarith : 0 < T + 1)).continuousOn_vel.mono hsub).pow 2).const_mul
      c
  have hcv2_lim : Tendsto (fun t ↦ c * v t ^ 2) atTop (𝓝 0) :=
    tendsto_zero_of_nonneg_lipschitz_integral_bdd hv_sq_cont
      (fun t _ ↦ by positivity) ⟨2 * c * Mv * Ma, by positivity, hv_sq_lip⟩
      ⟨memsEnergy m k b g ε₀ S V 0 0 - Umin, hE_int⟩
  have hv_lim : Tendsto v atTop (𝓝 0) := by
    have hv2_lim : Tendsto (fun t ↦ v t ^ 2) atTop (𝓝 0) := by
      simpa [hc.ne'] using hcv2_lim.div_const c
    have habs_lim : Tendsto (fun t ↦ |v t|) atTop (𝓝 0) := by
      have hs := Real.continuous_sqrt.continuousAt.tendsto.comp hv2_lim
      rw [Real.sqrt_zero] at hs
      exact hs.congr fun t ↦ Real.sqrt_sq_eq_abs (v t)
    rw [tendsto_zero_iff_abs_tendsto_zero]
    exact habs_lim
  have hderiv_lim : Tendsto (deriv x) atTop (𝓝 0) := by
    refine hv_lim.congr' (eventually_atTop.mpr ⟨1, fun t ht ↦ ?_⟩)
    exact (globSol hglob (by linarith : 0 < t + 1)).derivWithin_eq_deriv
      ⟨lt_of_lt_of_le zero_lt_one ht, lt_add_one t⟩
  let Ma' : ℝ := (c * Ma + |k| * Mv + 3 * |b| * x_bar ^ 2 * Mv +
    ε₀ * S * V ^ 2 * Mv / (g - x_bar) ^ 3) / m
  have hMa'_nn : 0 ≤ Ma' := by positivity
  have ha_cont : ∀ T > 0, ContinuousOn a (Icc 0 T) := fun T hT ↦ by
    have hsol := globPhase hglob (by linarith : 0 < T + 1)
    have hsub : Icc 0 T ⊆ Ico 0 (T + 1) := fun t ht ↦ ⟨ht.1, by linarith [ht.2]⟩
    have hx_c := hsol.continuousOn_pos.mono hsub
    have hv_c := hsol.continuousOn_vel.mono hsub
    have hden_ne : ∀ t ∈ Icc 0 T, (g - x t) ^ 2 ≠ 0 := fun t ht ↦
      pow_ne_zero 2 (sub_pos.mpr ((hxb_all t ht.1).2.trans hxbar.2)).ne'
    have hinv_c : ContinuousOn (fun t ↦ ((g - x t) ^ 2)⁻¹) (Icc 0 T) :=
      ((continuousOn_const.fun_sub hx_c).pow 2).inv₀ hden_ne
    have hnum_c : ContinuousOn (fun t ↦ -c * v t - k * x t - b * x t ^ 3 +
        ((1 / 2) * ε₀ * S * V ^ 2) * ((g - x t) ^ 2)⁻¹) (Icc 0 T) :=
      (((hv_c.const_mul (-c)).fun_sub (hx_c.const_mul k)).fun_sub
        ((hx_c.pow 3).const_mul b)).fun_add (hinv_c.const_mul _)
    have ha_eq : a = fun t ↦ (-c * v t - k * x t - b * x t ^ 3 +
        ((1 / 2) * ε₀ * S * V ^ 2) * ((g - x t) ^ 2)⁻¹) / m := by
      ext t; simp [a, memsAccel_def, div_eq_mul_inv]
    rw [ha_eq]
    exact hnum_c.div_const m
  have ha_deriv_bound : ∀ t > 0, ∃ a' : ℝ, HasDerivAt a a' t ∧ |a'| ≤ Ma' := fun t ht ↦ by
    obtain ⟨hxd, hvd⟩ := globalMems_derivWithin_hasDerivAt hglob ht
    have hgx_pos : 0 < g - x t := sub_pos.mpr ((hxb_all t ht.le).2.trans hxbar.2)
    have hgx_ge : g - x_bar ≤ g - x t := by linarith [(hxb_all t ht.le).2]
    have hdiv_d : HasDerivAt (fun s ↦ (1 / 2) * ε₀ * S * V ^ 2 / (g - x s) ^ 2)
        (ε₀ * S * V ^ 2 * v t / (g - x t) ^ 3) t := by
      have hmul_d := (((((hasDerivAt_const t g).fun_sub hxd).pow 2).inv
        (pow_ne_zero 2 hgx_pos.ne')).const_mul ((1 / 2) * ε₀ * S * V ^ 2))
      refine hmul_d.congr_deriv ?_
      dsimp only [Pi.pow_apply]; field_simp [hgx_pos.ne']; ring
    let a' : ℝ := (-c * a t - k * v t - 3 * b * x t ^ 2 * v t +
      ε₀ * S * V ^ 2 * v t / (g - x t) ^ 3) / m
    have ha_d : HasDerivAt a a' t := by
      have ha_eq : a = fun s ↦ (-c * v s - k * x s - b * x s ^ 3 +
          ((1 / 2) * ε₀ * S * V ^ 2) / (g - x s) ^ 2) / m := by ext s; simp [a, memsAccel_def]
      rw [ha_eq]
      refine (((((hvd.const_mul (-c)).fun_sub (hxd.const_mul k)).fun_sub
        (((hxd.pow 3).const_mul b))).fun_add hdiv_d).div_const m).congr_deriv
        (by dsimp only [a']; ring)
    refine ⟨a', ha_d, ?_⟩
    dsimp only [a']
    rw [abs_div, abs_of_pos hm]
    have hvt_bd : |v t| ≤ Mv := hv_bd t ht.le
    have h1 : |-c * a t| ≤ c * Ma := by
      rw [abs_mul, abs_neg, abs_of_pos hc]; exact mul_le_mul_of_nonneg_left (ha_bd t ht.le) hc.le
    have h2 : |k * v t| ≤ |k| * Mv := by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left hvt_bd (abs_nonneg k)
    have h3 : |3 * b * x t ^ 2 * v t| ≤ 3 * |b| * x_bar ^ 2 * Mv := by
      have hx2 : x t ^ 2 ≤ x_bar ^ 2 := by nlinarith [(hxb_all t ht.le).1, (hxb_all t ht.le).2]
      rw [show 3 * b * x t ^ 2 * v t = (3 : ℝ) * b * (x t ^ 2) * v t by ring, abs_mul, abs_mul,
        abs_mul, show |(3 : ℝ)| = 3 by norm_num, abs_of_nonneg (sq_nonneg (x t))]
      gcongr
    have h4 : |ε₀ * S * V ^ 2 * v t / (g - x t) ^ 3| ≤
        ε₀ * S * V ^ 2 * Mv / (g - x_bar) ^ 3 := by
      rw [abs_div, abs_mul, abs_of_nonneg (by positivity : 0 ≤ ε₀ * S * V ^ 2),
        abs_of_pos (pow_pos hgx_pos 3)]
      have hpow : (g - x_bar) ^ 3 ≤ (g - x t) ^ 3 := pow_le_pow_left₀ hgxbar_pos.le hgx_ge 3
      exact (div_le_div_of_nonneg_right (by gcongr) (pow_pos hgx_pos 3).le).trans
        (div_le_div_of_nonneg_left (by positivity) (pow_pos hgxbar_pos 3) hpow)
    have htri : |-c * a t - k * v t - 3 * b * x t ^ 2 * v t +
        ε₀ * S * V ^ 2 * v t / (g - x t) ^ 3| ≤
        c * Ma + |k| * Mv + 3 * |b| * x_bar ^ 2 * Mv +
        ε₀ * S * V ^ 2 * Mv / (g - x_bar) ^ 3 := by
      have := abs_sub (-c * a t) (k * v t)
      have := abs_sub (-c * a t - k * v t) (3 * b * x t ^ 2 * v t)
      have := abs_add_le (-c * a t - k * v t - 3 * b * x t ^ 2 * v t)
        (ε₀ * S * V ^ 2 * v t / (g - x t) ^ 3)
      linarith
    exact div_le_div_of_nonneg_right htri hm.le
  have ha_lip : ∀ t ≥ 0, ∀ s ≥ 0, |a t - a s| ≤ Ma' * |t - s| := fun t ht s hs ↦ by
    wlog hst : s ≤ t generalizing t s
    · rw [abs_sub_comm (a t), abs_sub_comm t]; exact this s hs t ht (le_of_not_ge hst)
    have hsub : Icc s t ⊆ Icc 0 (t + 1) := fun u hu ↦ ⟨hs.trans hu.1, by linarith [hu.2]⟩
    have hcont_seg : ContinuousOn a (Icc s t) := (ha_cont (t + 1) (by linarith)).mono hsub
    have hdiff_seg : DifferentiableOn ℝ a (interior (Icc s t)) := fun u hu ↦ by
      rw [interior_Icc] at hu
      exact (ha_deriv_bound u (lt_of_le_of_lt hs hu.1)).choose_spec.1.differentiableAt
        |>.differentiableWithinAt
    have hd_bd : ∀ u ∈ interior (Icc s t), |deriv a u| ≤ Ma' := fun u hu ↦ by
      rw [interior_Icc] at hu
      obtain ⟨a', ha', hbd⟩ := ha_deriv_bound u (lt_of_le_of_lt hs hu.1)
      rwa [ha'.deriv]
    have hup := (convex_Icc s t).image_sub_le_mul_sub_of_deriv_le hcont_seg hdiff_seg
      (fun u hu ↦ (abs_le.mp (hd_bd u hu)).2) s (left_mem_Icc.mpr hst)
      t (right_mem_Icc.mpr hst) hst
    have hlo := (convex_Icc s t).mul_sub_le_image_sub_of_le_deriv hcont_seg hdiff_seg
      (fun u hu ↦ (abs_le.mp (hd_bd u hu)).1) s (left_mem_Icc.mpr hst)
      t (right_mem_Icc.mpr hst) hst
    rw [abs_of_nonneg (sub_nonneg.mpr hst)]
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have ha_lim : Tendsto a atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    by_contra hnot
    push Not at hnot
    let δ : ℝ := ε / (2 * (Ma' + 1))
    have hδ_pos : 0 < δ := div_pos hε (by positivity)
    obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp hv_lim (ε * δ / 4) (by positivity)
    obtain ⟨t, htN, htd⟩ := hnot (max N₀ 1)
    have ht1 : 1 ≤ t := (le_max_right N₀ 1).trans htN
    have ht0 : 0 ≤ t := by linarith
    have htN₀ : N₀ ≤ t := (le_max_left N₀ 1).trans htN
    rw [Real.dist_eq, sub_zero] at htd
    have hsub_seg : Icc t (t + δ) ⊆ Icc 0 (t + δ + 1) :=
      fun s hs ↦ ⟨ht0.trans hs.1, by linarith [hs.2]⟩
    have hint_a : IntervalIntegrable a MeasureTheory.volume t (t + δ) :=
      ((ha_cont (t + δ + 1) (by linarith)).mono hsub_seg).intervalIntegrable_of_Icc
        (by linarith)
    have hint_eq : ∫ s in t..(t + δ), a s = v (t + δ) - v t :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun s hs ↦ (globalMems_derivWithin_hasDerivAt hglob (by
          rw [uIcc_of_le (by linarith : t ≤ t + δ)] at hs; linarith [hs.1])).2) hint_a
    have hv_small : |∫ s in t..(t + δ), a s| < ε * δ / 2 := by
      rw [hint_eq]
      have h1 : |v (t + δ)| < ε * δ / 4 := by
        simpa [Real.dist_eq] using hN₀ (t + δ) (by linarith)
      have h2 : |v t| < ε * δ / 4 := by
        simpa [Real.dist_eq] using hN₀ t htN₀
      exact (abs_sub (v (t + δ)) (v t)).trans_lt (by linarith)
    have hMaδ : Ma' * δ < ε / 2 := by
      have h1 : Ma' * δ = (Ma' / (Ma' + 1)) * (ε / 2) := by dsimp [δ]; field_simp
      have h2 : Ma' / (Ma' + 1) < 1 := (div_lt_one (by positivity)).mpr (lt_add_one Ma')
      rw [h1]; nlinarith [mul_lt_mul_of_pos_right h2 (half_pos hε)]
    rcases le_abs.mp htd with hpos_a | hneg_a
    · have hmono := intervalIntegral.integral_mono_on (f := fun _ ↦ ε / 2) (g := a)
        (by linarith : t ≤ t + δ) intervalIntegrable_const hint_a fun s hs ↦ by
          have hdiff := ha_lip s (ht0.trans hs.1) t ht0
          have hst : |s - t| ≤ δ := by
            rw [abs_of_nonneg (sub_nonneg.mpr hs.1)]; linarith [hs.2]
          linarith [(abs_le.mp (hdiff.trans (mul_le_mul_of_nonneg_left hst hMa'_nn))).1]
      have hconst : ∫ _ in t..(t + δ), (ε / 2) = ε * δ / 2 := by
        simp [intervalIntegral.integral_const]; ring
      linarith [(abs_lt.mp hv_small).2]
    · have hmono := intervalIntegral.integral_mono_on (f := a) (g := fun _ ↦ -(ε / 2))
        (by linarith : t ≤ t + δ) hint_a intervalIntegrable_const fun s hs ↦ by
          have hdiff := ha_lip s (ht0.trans hs.1) t ht0
          have hst : |s - t| ≤ δ := by
            rw [abs_of_nonneg (sub_nonneg.mpr hs.1)]; linarith [hs.2]
          linarith [(abs_le.mp (hdiff.trans (mul_le_mul_of_nonneg_left hst hMa'_nn))).2]
      have hconst : ∫ _ in t..(t + δ), -(ε / 2) = -(ε * δ / 2) := by
        simp [intervalIntegral.integral_const]; ring
      linarith [(abs_lt.mp hv_small).1]
  have hF_lim : Tendsto (fun t ↦ pullbackPolyF b k g ε₀ S V (g - x t)) atTop (𝓝 0) := by
    have hmul_lim : Tendsto (fun t ↦ m * a t + c * v t) atTop (𝓝 0) := by
      simpa using (ha_lim.const_mul m).add (hv_lim.const_mul c)
    rw [Metric.tendsto_atTop] at hmul_lim ⊢
    intro ε hε
    have hg2_pos : 0 < g ^ 2 := sq_pos_of_pos hg
    obtain ⟨N, hN⟩ := hmul_lim (ε / g ^ 2) (div_pos hε hg2_pos)
    refine ⟨max N 0, fun t ht ↦ ?_⟩
    have ht0 : 0 ≤ t := (le_max_right N 0).trans ht
    have hbd := hN t ((le_max_left N 0).trans ht)
    rw [Real.dist_eq, sub_zero] at hbd ⊢
    have hsol := globPhase hglob (by linarith : 0 < t + 1)
    have hgx_pos : 0 < g - x t := sub_pos.mpr (hsol.lt_gap ⟨ht0, lt_add_one t⟩)
    have hid := hsol.mul_accel_add_damping_eq hm.ne' ⟨ht0, lt_add_one t⟩
    have hF_eq : pullbackPolyF b k g ε₀ S V (g - x t) = (m * a t + c * v t) * (g - x t) ^ 2 := by
      have hid' : m * a t + c * v t = pullbackPolyF b k g ε₀ S V (g - x t) / (g - x t) ^ 2 := hid
      rw [hid']; field_simp [hgx_pos.ne']
    have hgx_sq : (g - x t) ^ 2 ≤ g ^ 2 := by nlinarith [(hxb_all t ht0).1]
    rw [hF_eq, abs_mul, abs_of_nonneg (sq_nonneg (g - x t))]
    calc |m * a t + c * v t| * (g - x t) ^ 2
        ≤ |m * a t + c * v t| * g ^ 2 := mul_le_mul_of_nonneg_left hgx_sq (abs_nonneg _)
      _ < (ε / g ^ 2) * g ^ 2 := mul_lt_mul_of_pos_right hbd hg2_pos
      _ = ε := div_mul_cancel₀ ε hg2_pos.ne'
  have hx_lim : Tendsto x atTop (𝓝 (g - φ₂)) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    let K : Set ℝ := Icc (g - x_bar) g ∩ {φ : ℝ | ε ≤ |φ - φ₂|}
    suffices h_avoid : ∃ N ≥ 0, ∀ t ≥ N, g - x t ∉ K by
      obtain ⟨N, hN0, hN⟩ := h_avoid
      refine ⟨N, fun t ht ↦ ?_⟩
      have hgx_mem : g - x t ∈ Icc (g - x_bar) g :=
        ⟨by linarith [(hxb_all t (hN0.trans ht)).2], by linarith [(hxb_all t (hN0.trans ht)).1]⟩
      have hlt_eps : |g - x t - φ₂| < ε := by
        by_contra hge; push Not at hge
        exact hN t ht ⟨hgx_mem, hge⟩
      rwa [Real.dist_eq, show x t - (g - φ₂) = -(g - x t - φ₂) by ring, abs_neg]
    by_cases hK : K.Nonempty
    · have hK_cpt : IsCompact K := isCompact_Icc.inter_right
        (isClosed_le continuous_const (continuous_abs.comp (continuous_id.sub continuous_const)))
      obtain ⟨φ₀, hφ₀_mem, hφ₀_min⟩ := hK_cpt.exists_isMinOn hK
        (continuous_abs.comp (continuous_pullbackPolyF b k g ε₀ S V)).continuousOn
      have hδ_pos : 0 < |pullbackPolyF b k g ε₀ S V φ₀| := abs_pos.mpr fun hz ↦ by
        have heq : φ₀ = φ₂ := (hφ₂_uniq φ₀ hφ₀_mem.1).mp hz
        have hge : ε ≤ |φ₀ - φ₂| := hφ₀_mem.2
        rw [heq, sub_self, abs_zero] at hge; linarith
      obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hF_lim) |pullbackPolyF b k g ε₀ S V φ₀| hδ_pos
      refine ⟨max N 0, le_max_right _ _, fun t ht hmem ↦ ?_⟩
      have hsmall := hN t ((le_max_left N 0).trans ht)
      rw [Real.dist_eq, sub_zero] at hsmall
      have hmin : |pullbackPolyF b k g ε₀ S V φ₀| ≤ |pullbackPolyF b k g ε₀ S V (g - x t)| :=
        hφ₀_min hmem
      linarith
    · rw [Set.not_nonempty_iff_eq_empty] at hK
      exact ⟨0, le_rfl, fun t _ ↦ by rw [hK]; exact notMem_empty _⟩
  exact ⟨hxb_all, hderiv_lim, hF_lim, hx_lim⟩

end

end Papers.arxiv_2606_06796
