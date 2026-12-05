module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Rezounenko, "On the
   non-uniqueness of continuous solutions to differential equations with a discrete
   state-dependent delay", arXiv:2604.10265, https://arxiv.org/abs/2604.10265. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Topology.EMetricSpace.Lipschitz
public import Papers.arxiv_2604_10265.Defs

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Topology.Algebra.MetricSpace.Lipschitz

/-!
# Red Solutions for State-Dependent Delay Differential Equations

Formalization of Section 2.5 (Red solutions) of `arXiv:2604.10265v1` under standard Lean axioms.

## Main declarations

All declarations reside in `Papers.arxiv_2604_10265`:

* Lemma RS (general normed space `E` and scalar `ℝ`):
  * `IsSimpleSDDSolOn.eq_add_smul_of_isRedDelayOn` (affine profile along $[0, \varepsilon]$),
  * `IsSimpleSDDSolOn.rhs_ne_zero_of_isRedDelayOn` (nonvanishing velocity $f(\varphi(s^0)) \ne 0$),
  * `IsSimpleSDDSolOn.delay_ray_eq_of_isRedDelayOn` (directional linearity of $g$ along the ray),
  * `IsSimpleSDDSolOn.delay_eqOn_uIcc_of_isRedDelayOn`,
    `IsSimpleSDDSolOn.delay_eqOn_Icc_right_of_isRedDelayOn`,
    `IsSimpleSDDSolOn.delay_eqOn_Icc_left_of_isRedDelayOn` (scalar half-neighborhood linearity).
* Nonexistence of red solutions for locally nonlinear delays:
  * `IsSimpleSDDSolOn.not_isRedDelayOn_of_not_eqOn_uIcc`,
  * `IsSimpleSDDSolOn.not_isRedDelayOn_of_not_affineOn_halfNhds`,
  * `not_isRedDelayOn_of_not_affineOn`.
* Corollaries RS:
  * `IsSimpleSDDSolOn.red_nonconstant` (non-constancy and injectivity),
  * `eqOn_of_isSimpleSDDSolOn_isRedDelayOn` (uniqueness of red solutions for simplified SDDs).
* Linear initial-function remark:
  * `linIC`, `linRedSol`, `linRedSol_isSimpleSDDSolIci`, `linRedSol_unique`.
* Multi-delay systems:
  * `IsMultiDelaySDDSolOn`, `multiDelay_red_profile_and_linear`,
    `multiDelay_red_oneDim_rhs_ne_zero`, `multiDelay_red_oneDim_delay_eqOn_uIcc`.
* Uniqueness of red solutions for general SDD systems $\dot{x} = F(x(t), x(t - g(x(t))))$:
  * `eqOn_of_isSDDSolOn_isRedDelayOn_of_locallyLipschitzOn`,
  * `eqOn_Ici_of_isSDDSolIci_isRedDelayOn_of_locallyLipschitzOn`.
-/

@[expose] public section

open Filter Metric Set
open scoped NNReal Topology

namespace Papers.arxiv_2604_10265

section LemmaRS

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Lemma RS, part (c)**: If a continuous solution $x$ on $[-h, \varepsilon]$
($\varepsilon \ge 0$) of the simplified SDD problem $\dot{x}(t) = f(x(t - g(x(t))))$ has constant
delayed argument $s(t) \equiv s^0 = -g(\varphi(0))$ on $[0, \varepsilon]$ with
$g(\varphi(0)) \ge 0$, then $x(t) = \varphi(0) + t \cdot f(\varphi(-g(\varphi(0))))$ for every
$t \in [0, \varepsilon]$. -/
theorem IsSimpleSDDSolOn.eq_add_smul_of_isRedDelayOn
    {D : Set E} {f : E → E} {g : E → ℝ} {h : ℝ} {φ : ℝ → E} {ε : ℝ} {x : ℝ → E}
    (hx : IsSimpleSDDSolOn D f g h φ ε x) (hred : IsRedDelayOn g x (Icc 0 ε))
    (hh : 0 ≤ h) (hε : 0 ≤ ε) (hg0 : 0 ≤ g (φ 0)) :
    ∀ t ∈ Icc 0 ε, x t = φ 0 + t • f (φ (-g (φ 0))) := by
  let v : E := f (φ (-g (φ 0)))
  have hdel0 : sddDelayedArg g x 0 ∈ Icc (-h) ε := hx.delayedArg_zero_mem_Icc hε
  rw [hx.delayedArg_zero hh] at hdel0
  have hs0_mem : -g (φ 0) ∈ Icc (-h) 0 := ⟨hdel0.1, neg_nonpos.mpr hg0⟩
  have hxs0 : x (-g (φ 0)) = φ (-g (φ 0)) := hx.eqOn_history hs0_mem
  intro t ht
  let w : ℝ → E := fun u ↦ x u - u • v
  have hw_cont : ContinuousOn w (Icc 0 t) :=
    (hx.continuousOn.mono (Icc_subset_Icc (neg_nonpos.mpr hh) ht.2)).sub
      (continuousOn_id.smul continuousOn_const)
  have hw_deriv : ∀ u ∈ Ico 0 t, HasDerivWithinAt w 0 (Ici u) u := by
    intro u hu
    have huε : u ∈ Ico 0 ε := ⟨hu.1, hu.2.trans_le ht.2⟩
    have hdel_u : sddDelayedArg g x u = -g (φ 0) := by
      rw [hred.eq_neg_apply_zero ⟨le_rfl, hε⟩ (Ico_subset_Icc_self huε), hx.apply_zero hh]
    have hdx := hx.hasDerivWithinAt_Ici u huε
    rw [hdel_u, hxs0] at hdx
    have hdu : HasDerivWithinAt (fun z : ℝ ↦ z • v) v (Ici u) u := by
      simpa only [one_smul] using ((hasDerivAt_id' u).smul_const v).hasDerivWithinAt
    have hdw : HasDerivWithinAt w 0 (Ici u) u := by
      convert hdx.fun_sub hdu using 1
      simp only [v, sub_self]
    exact hdw
  have hmvt := norm_image_sub_le_of_norm_deriv_right_le_segment hw_cont hw_deriv
    (fun _ _ ↦ le_rfl) t ⟨ht.1, le_rfl⟩
  rw [norm_zero, zero_mul, norm_le_zero_iff, sub_eq_zero] at hmvt
  have hwt : x t - t • v = φ 0 := by
    simpa only [w, zero_smul, sub_zero, hx.apply_zero hh] using hmvt
  exact eq_add_of_sub_eq hwt

/-- **Lemma RS, part (a)**: Under the hypotheses of Lemma RS with $\varepsilon > 0$, the constant
velocity vector $f(\varphi(-g(\varphi(0))))$ is nonzero. -/
theorem IsSimpleSDDSolOn.rhs_ne_zero_of_isRedDelayOn
    {D : Set E} {f : E → E} {g : E → ℝ} {h : ℝ} {φ : ℝ → E} {ε : ℝ} {x : ℝ → E}
    (hx : IsSimpleSDDSolOn D f g h φ ε x) (hred : IsRedDelayOn g x (Icc 0 ε))
    (hh : 0 ≤ h) (hε : 0 < ε) (hg0 : 0 ≤ g (φ 0)) :
    f (φ (-g (φ 0))) ≠ 0 := by
  intro hf0
  have hprof := hx.eq_add_smul_of_isRedDelayOn hred hh hε.le hg0
  have hx0 : x 0 = φ 0 := hx.apply_zero hh
  have hxε : x ε = φ 0 := by
    have h1 := hprof ε ⟨hε.le, le_rfl⟩
    simpa [hf0] using h1
  have hdel := hred.eq_of_mem ⟨hε.le, le_rfl⟩ ⟨le_rfl, hε.le⟩
  simp only [sddDelayedArg_apply, hxε, hx0] at hdel
  linarith [hε]

/-- **Lemma RS, directional part (b)**: Along the velocity ray $\varphi(0) + t \cdot v$ with
$v = f(\varphi(-g(\varphi(0))))$, the delay functional $g$ satisfies
$g(\varphi(0) + t \cdot v) = t + g(\varphi(0))$ for all $t \in [0, \varepsilon]$. -/
theorem IsSimpleSDDSolOn.delay_ray_eq_of_isRedDelayOn
    {D : Set E} {f : E → E} {g : E → ℝ} {h : ℝ} {φ : ℝ → E} {ε : ℝ} {x : ℝ → E}
    (hx : IsSimpleSDDSolOn D f g h φ ε x) (hred : IsRedDelayOn g x (Icc 0 ε))
    (hh : 0 ≤ h) (hε : 0 ≤ ε) (hg0 : 0 ≤ g (φ 0)) :
    ∀ t ∈ Icc 0 ε, g (φ 0 + t • f (φ (-g (φ 0)))) = t + g (φ 0) := by
  intro t ht
  rw [← hx.eq_add_smul_of_isRedDelayOn hred hh hε hg0 t ht]
  have hdel := hred.eq_neg_apply_zero ⟨le_rfl, hε⟩ ht
  rw [sddDelayedArg_apply, hx.apply_zero hh] at hdel
  linarith

/-- **Lemma RS, scalar part (b)**: In the scalar case $E = \mathbb{R}$ with $\varepsilon > 0$,
$g(S) = (S - \varphi(0)) \cdot [f(\varphi(-g(\varphi(0))))]^{-1} + g(\varphi(0))$ for every $S$ in
the half-neighborhood `uIcc (φ 0) (φ 0 + ε * f (φ (-g (φ 0))))`. -/
theorem IsSimpleSDDSolOn.delay_eqOn_uIcc_of_isRedDelayOn
    {D : Set ℝ} {f g : ℝ → ℝ} {h : ℝ} {φ : ℝ → ℝ} {ε : ℝ} {x : ℝ → ℝ}
    (hx : IsSimpleSDDSolOn D f g h φ ε x) (hred : IsRedDelayOn g x (Icc 0 ε))
    (hh : 0 ≤ h) (hε : 0 < ε) (hg0 : 0 ≤ g (φ 0)) :
    EqOn g (fun S ↦ (S - φ 0) * (f (φ (-g (φ 0))))⁻¹ + g (φ 0))
      (uIcc (φ 0) (φ 0 + ε * f (φ (-g (φ 0))))) := by
  set v : ℝ := f (φ (-g (φ 0)))
  have hv : v ≠ 0 := hx.rhs_ne_zero_of_isRedDelayOn hred hh hε hg0
  intro S hS
  let t : ℝ := (S - φ 0) * v⁻¹
  have ht : t ∈ Icc 0 ε := by
    rcases lt_or_gt_of_ne hv with hv_neg | hv_pos
    · rw [uIcc_of_ge (add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos hε.le hv_neg.le))]
        at hS
      refine ⟨mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hS.2) (inv_nonpos.mpr hv_neg.le), ?_⟩
      have h1 : ε * v ≤ S - φ 0 := le_sub_iff_add_le'.mpr hS.1
      calc
        (S - φ 0) * v⁻¹ ≤ (ε * v) * v⁻¹ :=
          mul_le_mul_of_nonpos_right h1 (inv_nonpos.mpr hv_neg.le)
        _ = ε := mul_inv_cancel_right₀ hv ε
    · rw [uIcc_of_le (le_add_of_nonneg_right (mul_nonneg hε.le hv_pos.le))] at hS
      refine ⟨mul_nonneg (sub_nonneg.mpr hS.1) (inv_nonneg.mpr hv_pos.le), ?_⟩
      have h1 : S - φ 0 ≤ ε * v := sub_le_iff_le_add'.mpr hS.2
      calc
        (S - φ 0) * v⁻¹ ≤ (ε * v) * v⁻¹ :=
          mul_le_mul_of_nonneg_right h1 (inv_nonneg.mpr hv_pos.le)
        _ = ε := mul_inv_cancel_right₀ hv ε
  have hS_eq : φ 0 + t • v = S := by
    simp only [t, smul_eq_mul, mul_assoc, inv_mul_cancel₀ hv, mul_one]
    ring
  have hgS := hx.delay_ray_eq_of_isRedDelayOn hred hh hε.le hg0 t ht
  rw [hS_eq] at hgS
  exact hgS

/-- **Signed right half-neighborhood form of Lemma RS (b)**: When $f(\varphi(-g(\varphi(0)))) > 0$,
$g$ agrees with the affine formula on the right half-neighborhood
$[\varphi(0), \varphi(0) + \varepsilon f(\varphi(-g(\varphi(0))))]$. -/
theorem IsSimpleSDDSolOn.delay_eqOn_Icc_right_of_isRedDelayOn
    {D : Set ℝ} {f g : ℝ → ℝ} {h : ℝ} {φ : ℝ → ℝ} {ε : ℝ} {x : ℝ → ℝ}
    (hx : IsSimpleSDDSolOn D f g h φ ε x) (hred : IsRedDelayOn g x (Icc 0 ε))
    (hh : 0 ≤ h) (hε : 0 < ε) (hg0 : 0 ≤ g (φ 0)) (hf_pos : 0 < f (φ (-g (φ 0)))) :
    EqOn g (fun S ↦ (S - φ 0) * (f (φ (-g (φ 0))))⁻¹ + g (φ 0))
      (Icc (φ 0) (φ 0 + ε * f (φ (-g (φ 0))))) := by
  rw [← uIcc_of_le (le_add_of_nonneg_right (mul_nonneg hε.le hf_pos.le))]
  exact hx.delay_eqOn_uIcc_of_isRedDelayOn hred hh hε hg0

/-- **Signed left half-neighborhood form of Lemma RS (b)**: When $f(\varphi(-g(\varphi(0)))) < 0$,
$g$ agrees with the affine formula on the left half-neighborhood
$[\varphi(0) + \varepsilon f(\varphi(-g(\varphi(0)))), \varphi(0)]$. -/
theorem IsSimpleSDDSolOn.delay_eqOn_Icc_left_of_isRedDelayOn
    {D : Set ℝ} {f g : ℝ → ℝ} {h : ℝ} {φ : ℝ → ℝ} {ε : ℝ} {x : ℝ → ℝ}
    (hx : IsSimpleSDDSolOn D f g h φ ε x) (hred : IsRedDelayOn g x (Icc 0 ε))
    (hh : 0 ≤ h) (hε : 0 < ε) (hg0 : 0 ≤ g (φ 0)) (hf_neg : f (φ (-g (φ 0))) < 0) :
    EqOn g (fun S ↦ (S - φ 0) * (f (φ (-g (φ 0))))⁻¹ + g (φ 0))
      (Icc (φ 0 + ε * f (φ (-g (φ 0)))) (φ 0)) := by
  rw [← uIcc_of_ge (add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos hε.le hf_neg.le))]
  exact hx.delay_eqOn_uIcc_of_isRedDelayOn hred hh hε hg0

end LemmaRS

section NonlinearNoRed

/-- If the delay functional $g$ fails to satisfy the affine Lemma RS (b) formula on the
half-neighborhood `uIcc (φ 0) (φ 0 + ε * f (φ (-g (φ 0))))`, then $x$ cannot be a red solution on
$[0, \varepsilon]$. -/
theorem IsSimpleSDDSolOn.not_isRedDelayOn_of_not_eqOn_uIcc
    {D : Set ℝ} {f g : ℝ → ℝ} {h : ℝ} {φ : ℝ → ℝ} {ε : ℝ} {x : ℝ → ℝ}
    (hx : IsSimpleSDDSolOn D f g h φ ε x) (hh : 0 ≤ h) (hε : 0 < ε) (hg0 : 0 ≤ g (φ 0))
    (hnot : ¬ EqOn g (fun S ↦ (S - φ 0) * (f (φ (-g (φ 0))))⁻¹ + g (φ 0))
      (uIcc (φ 0) (φ 0 + ε * f (φ (-g (φ 0)))))) :
    ¬ IsRedDelayOn g x (Icc 0 ε) :=
  fun hred ↦ hnot (hx.delay_eqOn_uIcc_of_isRedDelayOn hred hh hε hg0)

/-- If $g$ is not affine on the half-neighborhood `uIcc (φ 0) (φ 0 + ε * f (φ (-g (φ 0))))`, then
$x$ cannot be a red solution on $[0, \varepsilon]$. -/
theorem IsSimpleSDDSolOn.not_isRedDelayOn_of_not_affineOn_halfNhds
    {D : Set ℝ} {f g : ℝ → ℝ} {h : ℝ} {φ : ℝ → ℝ} {ε : ℝ} {x : ℝ → ℝ}
    (hx : IsSimpleSDDSolOn D f g h φ ε x) (hh : 0 ≤ h) (hε : 0 < ε) (hg0 : 0 ≤ g (φ 0))
    (hnot : ¬ ∃ a b : ℝ, EqOn g (fun S ↦ a * S + b)
      (uIcc (φ 0) (φ 0 + ε * f (φ (-g (φ 0)))))) :
    ¬ IsRedDelayOn g x (Icc 0 ε) := by
  intro hred
  refine hnot ⟨(f (φ (-g (φ 0))))⁻¹, g (φ 0) - φ 0 * (f (φ (-g (φ 0))))⁻¹, ?_⟩
  intro S hS
  rw [hx.delay_eqOn_uIcc_of_isRedDelayOn hred hh hε hg0 hS]
  ring

/-- **Nonlinear SDDs admit no red solutions**: If $g \colon \mathbb{R} \to \mathbb{R}$ is not equal
to any affine function $S \mapsto a S + b$ on any right half-neighborhood
$[\varphi(0), \varphi(0) + \delta]$ ($\delta > 0$) or any left half-neighborhood
$[\varphi(0) - \delta, \varphi(0)]$ ($\delta > 0$), then no solution of the simplified scalar SDD
problem can be red on $[0, \varepsilon]$ for any $\varepsilon > 0$. -/
theorem not_isRedDelayOn_of_not_affineOn
    {D : Set ℝ} {f g : ℝ → ℝ} {h : ℝ} {φ : ℝ → ℝ}
    (hh : 0 ≤ h) (hg0 : 0 ≤ g (φ 0))
    (hright : ∀ δ > 0, ¬ ∃ a b : ℝ, EqOn g (fun S ↦ a * S + b) (Icc (φ 0) (φ 0 + δ)))
    (hleft : ∀ δ > 0, ¬ ∃ a b : ℝ, EqOn g (fun S ↦ a * S + b) (Icc (φ 0 - δ) (φ 0))) :
    ∀ ⦃ε : ℝ⦄, 0 < ε → ∀ ⦃x : ℝ → ℝ⦄,
      IsSimpleSDDSolOn D f g h φ ε x → ¬ IsRedDelayOn g x (Icc 0 ε) := by
  intro ε hε x hx hred
  set v : ℝ := f (φ (-g (φ 0)))
  have hv : v ≠ 0 := hx.rhs_ne_zero_of_isRedDelayOn hred hh hε hg0
  rcases lt_or_gt_of_ne hv with hv_neg | hv_pos
  · have hδ : 0 < ε * (-v) := mul_pos hε (neg_pos.mpr hv_neg)
    refine hleft (ε * (-v)) hδ ⟨v⁻¹, g (φ 0) - φ 0 * v⁻¹, fun S hS ↦ ?_⟩
    have hS' : S ∈ Icc (φ 0 + ε * v) (φ 0) := ⟨by linarith [hS.1], hS.2⟩
    rw [hx.delay_eqOn_Icc_left_of_isRedDelayOn hred hh hε hg0 hv_neg hS']
    ring
  · have hδ : 0 < ε * v := mul_pos hε hv_pos
    refine hright (ε * v) hδ ⟨v⁻¹, g (φ 0) - φ 0 * v⁻¹, fun S hS ↦ ?_⟩
    rw [hx.delay_eqOn_Icc_right_of_isRedDelayOn hred hh hε hg0 hv_pos hS]
    ring

end NonlinearNoRed

section CorollariesRS

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Corollary RS (1)**: A red solution $x$ on $[-h, \varepsilon]$ ($\varepsilon > 0$) of the
simplified SDD problem is affine on $[0, \varepsilon]$, takes values distinct from $\varphi(0)$ at
every $t \in (0, \varepsilon]$, and is injective on $[0, \varepsilon]$. -/
theorem IsSimpleSDDSolOn.red_nonconstant
    {D : Set E} {f : E → E} {g : E → ℝ} {h : ℝ} {φ : ℝ → E} {ε : ℝ} {x : ℝ → E}
    (hx : IsSimpleSDDSolOn D f g h φ ε x) (hred : IsRedDelayOn g x (Icc 0 ε))
    (hh : 0 ≤ h) (hε : 0 < ε) (hg0 : 0 ≤ g (φ 0)) :
    (∀ t ∈ Icc 0 ε, x t = φ 0 + t • f (φ (-g (φ 0)))) ∧
      (∀ t ∈ Ioc 0 ε, x t ≠ φ 0) ∧
      InjOn x (Icc 0 ε) := by
  have hprof := hx.eq_add_smul_of_isRedDelayOn hred hh hε.le hg0
  have hv := hx.rhs_ne_zero_of_isRedDelayOn hred hh hε hg0
  refine ⟨hprof, fun t ht hxt ↦ ?_, fun t₁ ht₁ t₂ ht₂ hteq ↦ ?_⟩
  · rw [hprof t (Ioc_subset_Icc_self ht), add_eq_left, smul_eq_zero] at hxt
    rcases hxt with rfl | hv0
    · exact ht.1.ne' rfl
    · exact hv hv0
  · rw [hprof t₁ ht₁, hprof t₂ ht₂, add_left_cancel_iff] at hteq
    have hsub : (t₁ - t₂) • f (φ (-g (φ 0))) = 0 := by
      rw [sub_smul, hteq, sub_self]
    rcases smul_eq_zero.mp hsub with ht0 | hv0
    · exact sub_eq_zero.mp ht0
    · exact False.elim (hv hv0)

/-- **Corollary RS (2)**: Any two red solutions $x_1, x_2$ of the same simplified SDD Cauchy
problem on $[-h, \varepsilon]$ coincide on $[-h, \varepsilon]$. -/
theorem eqOn_of_isSimpleSDDSolOn_isRedDelayOn
    {D : Set E} {f : E → E} {g : E → ℝ} {h : ℝ} {φ : ℝ → E} {ε : ℝ} {x₁ x₂ : ℝ → E}
    (hx₁ : IsSimpleSDDSolOn D f g h φ ε x₁) (hx₂ : IsSimpleSDDSolOn D f g h φ ε x₂)
    (hred₁ : IsRedDelayOn g x₁ (Icc 0 ε)) (hred₂ : IsRedDelayOn g x₂ (Icc 0 ε))
    (hh : 0 ≤ h) (hε : 0 ≤ ε) (hg0 : 0 ≤ g (φ 0)) :
    EqOn x₁ x₂ (Icc (-h) ε) := by
  intro t ht
  rcases le_total t 0 with ht0 | ht0
  · exact (hx₁.eqOn_history ⟨ht.1, ht0⟩).trans (hx₂.eqOn_history ⟨ht.1, ht0⟩).symm
  · rw [hx₁.eq_add_smul_of_isRedDelayOn hred₁ hh hε hg0 t ⟨ht0, ht.2⟩,
      hx₂.eq_add_smul_of_isRedDelayOn hred₂ hh hε hg0 t ⟨ht0, ht.2⟩]

end CorollariesRS

section LinICRemark

/-- Linear initial history $\widetilde{\varphi}(\theta) = 2\theta + 1$ for the equation
$\dot{x}(t) = -x(t - |x(t)|)$ with $h = 2$. -/
def linIC (θ : ℝ) : ℝ := 2 * θ + 1

/-- Definitional unfolding of `linIC`. -/
lemma linIC_def : linIC = fun θ ↦ 2 * θ + 1 := rfl

/-- Pointwise evaluation of `linIC`. -/
@[simp, grind =]
lemma linIC_apply (θ : ℝ) : linIC θ = 2 * θ + 1 := rfl

/-- The explicit global red solution $x^r(t) = t + 1$ ($t \ge 0$) extended by $\widetilde{\varphi}$
for $t < 0$. -/
noncomputable def linRedSol (t : ℝ) : ℝ := if 0 ≤ t then t + 1 else linIC t

/-- Definitional unfolding of `linRedSol`. -/
lemma linRedSol_def : linRedSol = fun t ↦ if 0 ≤ t then t + 1 else linIC t := rfl

/-- Pointwise evaluation of `linRedSol`. -/
@[simp, grind =]
lemma linRedSol_apply (t : ℝ) : linRedSol t = if 0 ≤ t then t + 1 else linIC t := rfl

/-- For $t \ge 0$, `linRedSol t = t + 1`. -/
lemma linRedSol_of_nonneg {t : ℝ} (ht : 0 ≤ t) : linRedSol t = t + 1 :=
  ite_eq_left_iff.mpr fun h ↦ absurd ht h

/-- For $t \le 0$, `linRedSol t = linIC t`. -/
lemma linRedSol_of_nonpos {t : ℝ} (ht : t ≤ 0) : linRedSol t = linIC t := by
  rcases lt_or_eq_of_le ht with hlt | rfl
  · exact ite_eq_right_iff.mpr fun h ↦ absurd h hlt.not_ge
  · norm_num [linRedSol, linIC]

private lemma continuous_linRedSol : Continuous linRedSol := by
  refine Continuous.if_le continuous_add_right ?_ continuous_const continuous_id fun t ht ↦ ?_
  · exact (continuous_const.mul continuous_id).add continuous_const
  · simp [← ht, linIC_apply]
  where
    continuous_add_right : Continuous (fun t : ℝ ↦ t + 1) := continuous_id.add continuous_const

/-- The trajectory `linRedSol` is a global forward red solution on $[-2, +\infty)$ of
$\dot{x}(t) = -x(t - |x(t)|)$ with initial function `linIC`. -/
theorem linRedSol_isSimpleSDDSolIci :
    IsSimpleSDDSolIci univ (fun y ↦ -y) abs 2 linIC linRedSol ∧
      IsRedDelayOn abs linRedSol (Ici 0) := by
  have hdel : ∀ t ∈ Ici (0 : ℝ), sddDelayedArg abs linRedSol t = -1 := by
    intro t ht
    have hpos : 0 ≤ t + 1 := by linarith [mem_Ici.mp ht]
    simp only [sddDelayedArg_apply, linRedSol_of_nonneg (mem_Ici.mp ht), abs_of_nonneg hpos]
    ring
  refine ⟨?_, -1, hdel⟩
  rw [isSimpleSDDSolIci_iff, isSDDSolIci_iff]
  refine ⟨fun t ht ↦ linRedSol_of_nonpos ht.2, continuous_linRedSol.continuousOn,
    fun _ _ ↦ trivial, fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · rw [hdel t ht]
    norm_num
  · rw [hdel t ht, linRedSol_of_nonpos (by norm_num), linIC_apply]
    have hd : HasDerivWithinAt (fun u : ℝ ↦ u + 1) 1 (Ici t) t := by
      simpa using ((hasDerivAt_id' t).add_const (1 : ℝ)).hasDerivWithinAt
    convert hd.congr (fun u hu ↦ linRedSol_of_nonneg (ht.trans hu)) (linRedSol_of_nonneg ht) using 1
    norm_num

/-- **Uniqueness for the linear initial-history problem**: For every $T \ge 0$,
every continuous solution $x$ on $[-2, T]$ of $\dot{x}(t) = -x(t - |x(t)|)$ with initial data
`linIC` coincides with `linRedSol` on $[-2, T]$ (so the red solution is the unique solution). -/
theorem linRedSol_unique {T : ℝ} {x : ℝ → ℝ} (hT : 0 ≤ T)
    (hx : IsSimpleSDDSolOn univ (fun y ↦ -y) abs 2 linIC T x) :
    EqOn x linRedSol (Icc (-2) T) := by
  have hhist : EqOn x linRedSol (Icc (-2) 0) := fun t ht ↦ by
    rw [hx.eqOn_history ht, linRedSol_of_nonpos ht.2]
  suffices hfwd : EqOn x linRedSol (Icc 0 T) by
    intro t ht
    rcases le_total t 0 with ht0 | ht0
    · exact hhist ⟨ht.1, ht0⟩
    · exact hfwd ⟨ht0, ht.2⟩
  let B : Set ℝ := {t ∈ Icc 0 T | EqOn x linRedSol (Icc 0 t)}
  have h0_mem : (0 : ℝ) ∈ B := ⟨⟨le_rfl, hT⟩, fun u hu ↦ by
    have hu0 : u = 0 := le_antisymm hu.2 hu.1
    subst hu0
    rw [hx.apply_zero (by norm_num), linRedSol_of_nonneg le_rfl]
    norm_num [linIC]⟩
  have hB_ne : B.Nonempty := ⟨0, h0_mem⟩
  have hB_bdd : BddAbove B := ⟨T, fun _ ht ↦ ht.1.2⟩
  let tstar : ℝ := sSup B
  have htstar_mem : tstar ∈ Icc 0 T := ⟨le_csSup hB_bdd h0_mem, csSup_le hB_ne fun _ ht ↦ ht.1.2⟩
  have hEq_ico : EqOn x linRedSol (Ico 0 tstar) := by
    intro u hu
    obtain ⟨b, hbB, hub⟩ := (lt_csSup_iff hB_bdd hB_ne).mp hu.2
    exact hbB.2 ⟨hu.1, hub.le⟩
  have hEq_tstar : EqOn x linRedSol (Icc 0 tstar) := by
    intro u hu
    rcases eq_or_lt_of_le hu.2 with rfl | hut
    · rcases eq_or_lt_of_le hu.1 with hu0 | hu_pos
      · rw [← hu0, hx.apply_zero (by norm_num), linRedSol_of_nonneg le_rfl]
        norm_num [linIC]
      · have hne0 : (0 : ℝ) ≠ tstar := hu_pos.ne
        have hne : (𝓝[Ico 0 tstar] tstar).NeBot :=
          mem_closure_iff_nhdsWithin_neBot.mp
            (by rw [closure_Ico hne0]; exact ⟨hu_pos.le, le_rfl⟩)
        have hx_cwa : ContinuousWithinAt x (Ico 0 tstar) tstar :=
          (hx.continuousOn tstar ⟨by linarith [htstar_mem.1], htstar_mem.2⟩).mono
            (Ico_subset_Icc_self.trans (Icc_subset_Icc (by norm_num) htstar_mem.2))
        have hr_cwa : ContinuousWithinAt linRedSol (Ico 0 tstar) tstar :=
          continuous_linRedSol.continuousAt.continuousWithinAt
        exact tendsto_nhds_unique_of_eventuallyEq hx_cwa.tendsto hr_cwa.tendsto
          (eventuallyEq_nhdsWithin_of_eqOn hEq_ico)
    · exact hEq_ico ⟨hu.1, hut⟩
  by_contra hnot
  have htstar_lt : tstar < T := by
    refine lt_of_le_of_ne htstar_mem.2 fun hEqT ↦ hnot ?_
    simpa only [hEqT] using hEq_tstar
  have hx_tstar : x tstar = tstar + 1 := by
    rw [hEq_tstar ⟨htstar_mem.1, le_rfl⟩, linRedSol_of_nonneg htstar_mem.1]
  have hx_pos : 0 < x tstar := by linarith [htstar_mem.1]
  have hs_tstar : sddDelayedArg abs x tstar = -1 := by
    simp only [sddDelayedArg_apply, hx_tstar,
      abs_of_pos (by linarith [htstar_mem.1] : 0 < tstar + 1)]
    ring
  have hx_cwa : ContinuousWithinAt x (Icc 0 T) tstar :=
    (hx.continuousOn tstar ⟨by linarith [htstar_mem.1], htstar_mem.2⟩).mono
      (Icc_subset_Icc_left (by norm_num))
  have hs_cwa : ContinuousWithinAt (sddDelayedArg abs x) (Icc 0 T) tstar :=
    (continuousOn_sddDelayedArg (hx.continuousOn.mono (Icc_subset_Icc_left (by norm_num)))
      continuous_abs.continuousOn (mapsTo_univ x (Icc 0 T))) tstar htstar_mem
  have hev_pos : ∀ᶠ t in 𝓝[Icc 0 T] tstar, 0 < x t := hx_cwa.eventually (Ioi_mem_nhds hx_pos)
  have hev_del : ∀ᶠ t in 𝓝[Icc 0 T] tstar, sddDelayedArg abs x t ∈ Ioo (-2 : ℝ) 0 :=
    hs_cwa.eventually (Ioo_mem_nhds (by linarith [hs_tstar]) (by linarith [hs_tstar]))
  obtain ⟨δ, hδ, hδ_prop⟩ := Metric.mem_nhdsWithin_iff.mp (hev_pos.and hev_del)
  let b : ℝ := min T (tstar + δ / 2)
  have htstar_lt_b : tstar < b := lt_min htstar_lt (by linarith)
  have hb_le_T : b ≤ T := min_le_left T _
  let v : ℝ → ℝ → ℝ := fun t z ↦ 2 * z - 2 * t - 1
  have hv_lip : ∀ t ∈ Ico tstar b, LipschitzOnWith 2 (v t) univ := by
    intro t _
    rw [lipschitzOnWith_univ, lipschitzWith_iff_dist_le_mul]
    intro z₁ z₂
    simp only [v, Real.dist_eq, NNReal.coe_ofNat]
    have heq : 2 * z₁ - 2 * t - 1 - (2 * z₂ - 2 * t - 1) = 2 * (z₁ - z₂) := by ring
    rw [heq, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hx_cont_b : ContinuousOn x (Icc tstar b) :=
    hx.continuousOn.mono (Icc_subset_Icc (by linarith [htstar_mem.1]) hb_le_T)
  have hx_deriv_b : ∀ t ∈ Ico tstar b, HasDerivWithinAt x (v t (x t)) (Ici t) t := by
    intro t ht
    have ht_0T : t ∈ Icc 0 T := ⟨htstar_mem.1.trans ht.1, ht.2.le.trans hb_le_T⟩
    have ht_ball : t ∈ ball tstar δ := by
      rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr ht.1)]
      have htb : t ≤ tstar + δ / 2 := ht.2.le.trans (min_le_right T _)
      linarith
    obtain ⟨ht_pos, ht_del⟩ := hδ_prop ⟨ht_ball, ht_0T⟩
    have hdel_eq : sddDelayedArg abs x t = t - x t := by
      simp only [sddDelayedArg_apply, abs_of_pos ht_pos]
    have hxs_eq : x (sddDelayedArg abs x t) = 2 * (t - x t) + 1 := by
      rw [hdel_eq, hx.eqOn_history ⟨(hdel_eq ▸ ht_del.1).le, (hdel_eq ▸ ht_del.2).le⟩, linIC_apply]
    have hdx := hx.hasDerivWithinAt_Ici t ⟨ht_0T.1, ht.2.trans_le hb_le_T⟩
    rw [hxs_eq] at hdx
    dsimp only at hdx
    have hrhs : -(2 * (t - x t) + 1) = v t (x t) := by
      simp only [v]
      ring
    rwa [hrhs] at hdx
  have hr_deriv_b : ∀ t ∈ Ico tstar b,
      HasDerivWithinAt linRedSol (v t (linRedSol t)) (Ici t) t := by
    intro t ht
    have ht0 : 0 ≤ t := htstar_mem.1.trans ht.1
    have hrhs : v t (linRedSol t) = 1 := by
      simp only [v, linRedSol_of_nonneg ht0]
      ring
    rw [hrhs]
    have hd : HasDerivWithinAt (fun u : ℝ ↦ u + 1) 1 (Ici t) t := by
      simpa using ((hasDerivAt_id' t).add_const (1 : ℝ)).hasDerivWithinAt
    exact hd.congr (fun u hu ↦ linRedSol_of_nonneg (ht0.trans hu)) (linRedSol_of_nonneg ht0)
  have huniq := ODE_solution_unique_of_mem_Icc_right hv_lip hx_cont_b hx_deriv_b
    (fun _ _ ↦ trivial) continuous_linRedSol.continuousOn hr_deriv_b (fun _ _ ↦ trivial)
    (hEq_tstar ⟨htstar_mem.1, le_rfl⟩)
  have hb_mem : b ∈ B := by
    refine ⟨⟨htstar_mem.1.trans htstar_lt_b.le, hb_le_T⟩, fun u hu ↦ ?_⟩
    rcases le_total u tstar with hut | hut
    · exact hEq_tstar ⟨hu.1, hut⟩
    · exact huniq ⟨hut, hu.2⟩
  exact absurd (le_csSup hB_bdd hb_mem) htstar_lt_b.not_ge

end LinICRemark

section MultiDelay

/-- Continuous solution on $[-h, \varepsilon]$ of the multi-delay autonomous system
$\dot{x}(t) = \widehat{f}(x^1(t - g^1(x(t))), \dots, x^k(t - g^k(x(t))))$ with state space
$D \subseteq \mathbb{R}^k$ and initial history $\varphi$ on $[-h, 0]$. -/
def IsMultiDelaySDDSolOn {k : ℕ} (D : Set (Fin k → ℝ))
    (fHat : (Fin k → ℝ) → (Fin k → ℝ)) (g : Fin k → (Fin k → ℝ) → ℝ)
    (h : ℝ) (φ : ℝ → Fin k → ℝ) (ε : ℝ) (x : ℝ → Fin k → ℝ) : Prop :=
  EqOn x φ (Icc (-h) 0) ∧
    ContinuousOn x (Icc (-h) ε) ∧
    MapsTo x (Icc (-h) ε) D ∧
    (∀ i : Fin k, MapsTo (sddDelayedArg (g i) x) (Icc 0 ε) (Icc (-h) ε)) ∧
    ∀ t ∈ Ico 0 ε, HasDerivWithinAt x (fHat (fun i ↦ x (sddDelayedArg (g i) x t) i)) (Ici t) t

/-- Definitional unfolding of `IsMultiDelaySDDSolOn`. -/
lemma isMultiDelaySDDSolOn_def {k : ℕ} (D : Set (Fin k → ℝ))
    (fHat : (Fin k → ℝ) → (Fin k → ℝ)) (g : Fin k → (Fin k → ℝ) → ℝ)
    (h : ℝ) (φ : ℝ → Fin k → ℝ) (ε : ℝ) (x : ℝ → Fin k → ℝ) :
    IsMultiDelaySDDSolOn D fHat g h φ ε x =
      (EqOn x φ (Icc (-h) 0) ∧
        ContinuousOn x (Icc (-h) ε) ∧
        MapsTo x (Icc (-h) ε) D ∧
        (∀ i : Fin k, MapsTo (sddDelayedArg (g i) x) (Icc 0 ε) (Icc (-h) ε)) ∧
        ∀ t ∈ Ico 0 ε,
          HasDerivWithinAt x (fHat (fun i ↦ x (sddDelayedArg (g i) x t) i)) (Ici t) t) := rfl

/-- Logical characterization of `IsMultiDelaySDDSolOn`. -/
@[simp, grind =]
lemma isMultiDelaySDDSolOn_iff {k : ℕ} (D : Set (Fin k → ℝ))
    (fHat : (Fin k → ℝ) → (Fin k → ℝ)) (g : Fin k → (Fin k → ℝ) → ℝ)
    (h : ℝ) (φ : ℝ → Fin k → ℝ) (ε : ℝ) (x : ℝ → Fin k → ℝ) :
    IsMultiDelaySDDSolOn D fHat g h φ ε x ↔
      EqOn x φ (Icc (-h) 0) ∧
        ContinuousOn x (Icc (-h) ε) ∧
        MapsTo x (Icc (-h) ε) D ∧
        (∀ i : Fin k, MapsTo (sddDelayedArg (g i) x) (Icc 0 ε) (Icc (-h) ε)) ∧
        ∀ t ∈ Ico 0 ε,
          HasDerivWithinAt x (fHat (fun i ↦ x (sddDelayedArg (g i) x t) i)) (Ici t) t := Iff.rfl

/-- **Multi-delay red-solution profile and linearity (Remark L601–608)**: If every delayed
argument $s^i(t) = t - g^i(x(t))$ is constant on $[0, \varepsilon]$ with $g^i(\varphi(0)) \ge 0$,
then $x(t) = \varphi(0) + t \cdot v$ for all $t \in [0, \varepsilon]$ where
$v = \widehat{f}((\varphi(-g^i(\varphi(0)))_i)_{i})$, and each $g^i$ is affine along the velocity
segment: $g^i(\varphi(0) + t \cdot v) = t + g^i(\varphi(0))$ for all $t \in [0, \varepsilon]$. -/
theorem multiDelay_red_profile_and_linear {k : ℕ} {D : Set (Fin k → ℝ)}
    {fHat : (Fin k → ℝ) → (Fin k → ℝ)} {g : Fin k → (Fin k → ℝ) → ℝ}
    {h : ℝ} {φ : ℝ → Fin k → ℝ} {ε : ℝ} {x : ℝ → Fin k → ℝ}
    (hx : IsMultiDelaySDDSolOn D fHat g h φ ε x)
    (hred : ∀ i : Fin k, IsRedDelayOn (g i) x (Icc 0 ε))
    (hh : 0 ≤ h) (hε : 0 ≤ ε) (hg0 : ∀ i : Fin k, 0 ≤ g i (φ 0)) :
    (∀ t ∈ Icc 0 ε, x t = φ 0 + t • fHat (fun i ↦ φ (-g i (φ 0)) i)) ∧
      (∀ i : Fin k, ∀ t ∈ Icc 0 ε,
        g i (φ 0 + t • fHat (fun j ↦ φ (-g j (φ 0)) j)) = t + g i (φ 0)) := by
  let v : Fin k → ℝ := fHat (fun i ↦ φ (-g i (φ 0)) i)
  have hx0 : x 0 = φ 0 := hx.1 ⟨neg_nonpos.mpr hh, le_rfl⟩
  have hxs0 : ∀ i : Fin k, x (-g i (φ 0)) = φ (-g i (φ 0)) := fun i ↦ by
    have hdel0 := hx.2.2.2.1 i ⟨le_rfl, hε⟩
    simp only [sddDelayedArg_apply, hx0] at hdel0
    exact hx.1 ⟨by linarith [hdel0.1], neg_nonpos.mpr (hg0 i)⟩
  have hprof : ∀ t ∈ Icc 0 ε, x t = φ 0 + t • v := by
    intro t ht
    let w : ℝ → Fin k → ℝ := fun u ↦ x u - u • v
    have hw_cont : ContinuousOn w (Icc 0 t) :=
      (hx.2.1.mono (Icc_subset_Icc (neg_nonpos.mpr hh) ht.2)).sub
        (continuousOn_id.smul continuousOn_const)
    have hw_deriv : ∀ u ∈ Ico 0 t, HasDerivWithinAt w 0 (Ici u) u := by
      intro u hu
      have huε : u ∈ Ico 0 ε := ⟨hu.1, hu.2.trans_le ht.2⟩
      have harg : (fun i ↦ x (sddDelayedArg (g i) x u) i) = fun i ↦ φ (-g i (φ 0)) i := by
        ext i
        have hdel_u : sddDelayedArg (g i) x u = -g i (φ 0) := by
          rw [(hred i).eq_neg_apply_zero ⟨le_rfl, hε⟩ (Ico_subset_Icc_self huε), hx0]
        rw [hdel_u, hxs0 i]
      have hdx := hx.2.2.2.2 u huε
      rw [harg] at hdx
      have hdu : HasDerivWithinAt (fun z : ℝ ↦ z • v) v (Ici u) u := by
        simpa only [one_smul] using ((hasDerivAt_id' u).smul_const v).hasDerivWithinAt
      have hdw : HasDerivWithinAt w 0 (Ici u) u := by
        convert hdx.fun_sub hdu using 1
        simp only [v, sub_self]
      exact hdw
    have hmvt := norm_image_sub_le_of_norm_deriv_right_le_segment hw_cont hw_deriv
      (fun _ _ ↦ le_rfl) t ⟨ht.1, le_rfl⟩
    rw [norm_zero, zero_mul, norm_le_zero_iff, sub_eq_zero] at hmvt
    have hwt : x t - t • v = φ 0 := by
      simpa only [w, zero_smul, sub_zero, hx0] using hmvt
    exact eq_add_of_sub_eq hwt
  refine ⟨hprof, fun i t ht ↦ ?_⟩
  rw [← hprof t ht]
  have hdel := (hred i).eq_neg_apply_zero ⟨le_rfl, hε⟩ ht
  rw [sddDelayedArg_apply, hx0] at hdel
  linarith

/-- In the $1$-dimensional multi-delay case $k = 1$ with $\varepsilon > 0$, the velocity coordinate
$v_0 = \widehat{f}(i \mapsto \varphi(-g^i(\varphi(0)))\, i)_0$ is nonzero. -/
theorem multiDelay_red_oneDim_rhs_ne_zero {D : Set (Fin 1 → ℝ)}
    {fHat : (Fin 1 → ℝ) → (Fin 1 → ℝ)} {g : Fin 1 → (Fin 1 → ℝ) → ℝ}
    {h : ℝ} {φ : ℝ → Fin 1 → ℝ} {ε : ℝ} {x : ℝ → Fin 1 → ℝ}
    (hx : IsMultiDelaySDDSolOn D fHat g h φ ε x)
    (hred : ∀ i : Fin 1, IsRedDelayOn (g i) x (Icc 0 ε))
    (hh : 0 ≤ h) (hε : 0 < ε) (hg0 : ∀ i : Fin 1, 0 ≤ g i (φ 0)) :
    fHat (fun i ↦ φ (-g i (φ 0)) i) 0 ≠ 0 := by
  intro hv0
  have hv_all : fHat (fun i ↦ φ (-g i (φ 0)) i) = 0 := by
    ext i
    rw [Fin.eq_zero i]
    exact hv0
  have hprof := (multiDelay_red_profile_and_linear hx hred hh hε.le hg0).1
  have hx0 : x 0 = φ 0 := hx.1 ⟨neg_nonpos.mpr hh, le_rfl⟩
  have hxε : x ε = φ 0 := by
    have h1 := hprof ε ⟨hε.le, le_rfl⟩
    simpa [hv_all] using h1
  have hdel := (hred 0).eq_of_mem ⟨hε.le, le_rfl⟩ ⟨le_rfl, hε.le⟩
  simp only [sddDelayedArg_apply, hxε, hx0] at hdel
  linarith [hε]

/-- In the $1$-dimensional case $k = 1$ with $\varepsilon > 0$, $g^0$ equals the explicit affine
function $S \mapsto (S - \varphi(0)_0) v_0^{-1} + g^0(\varphi(0))$ on the half-neighborhood
`uIcc (φ 0 0) (φ 0 0 + ε * v₀)`. -/
theorem multiDelay_red_oneDim_delay_eqOn_uIcc {D : Set (Fin 1 → ℝ)}
    {fHat : (Fin 1 → ℝ) → (Fin 1 → ℝ)} {g : Fin 1 → (Fin 1 → ℝ) → ℝ}
    {h : ℝ} {φ : ℝ → Fin 1 → ℝ} {ε : ℝ} {x : ℝ → Fin 1 → ℝ}
    (hx : IsMultiDelaySDDSolOn D fHat g h φ ε x)
    (hred : ∀ i : Fin 1, IsRedDelayOn (g i) x (Icc 0 ε))
    (hh : 0 ≤ h) (hε : 0 < ε) (hg0 : ∀ i : Fin 1, 0 ≤ g i (φ 0)) :
    let v0 : ℝ := fHat (fun i ↦ φ (-g i (φ 0)) i) 0
    EqOn (fun S ↦ g 0 (fun _ ↦ S)) (fun S ↦ (S - φ 0 0) * v0⁻¹ + g 0 (φ 0))
      (uIcc (φ 0 0) (φ 0 0 + ε * v0)) := by
  dsimp only
  set v : Fin 1 → ℝ := fHat (fun i ↦ φ (-g i (φ 0)) i)
  have hv0 : v 0 ≠ 0 := multiDelay_red_oneDim_rhs_ne_zero hx hred hh hε hg0
  have hlin := (multiDelay_red_profile_and_linear hx hred hh hε.le hg0).2 0
  intro S hS
  let t : ℝ := (S - φ 0 0) * (v 0)⁻¹
  have ht : t ∈ Icc 0 ε := by
    rcases lt_or_gt_of_ne hv0 with hv_neg | hv_pos
    · rw [uIcc_of_ge (add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos hε.le hv_neg.le))]
        at hS
      refine ⟨mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hS.2) (inv_nonpos.mpr hv_neg.le), ?_⟩
      have h1 : ε * v 0 ≤ S - φ 0 0 := le_sub_iff_add_le'.mpr hS.1
      calc
        (S - φ 0 0) * (v 0)⁻¹ ≤ (ε * v 0) * (v 0)⁻¹ :=
          mul_le_mul_of_nonpos_right h1 (inv_nonpos.mpr hv_neg.le)
        _ = ε := mul_inv_cancel_right₀ hv0 ε
    · rw [uIcc_of_le (le_add_of_nonneg_right (mul_nonneg hε.le hv_pos.le))] at hS
      refine ⟨mul_nonneg (sub_nonneg.mpr hS.1) (inv_nonneg.mpr hv_pos.le), ?_⟩
      have h1 : S - φ 0 0 ≤ ε * v 0 := sub_le_iff_le_add'.mpr hS.2
      calc
        (S - φ 0 0) * (v 0)⁻¹ ≤ (ε * v 0) * (v 0)⁻¹ :=
          mul_le_mul_of_nonneg_right h1 (inv_nonneg.mpr hv_pos.le)
        _ = ε := mul_inv_cancel_right₀ hv0 ε
  have hvec : φ 0 + t • v = fun _ ↦ S := by
    ext i
    rw [Fin.eq_zero i]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, t, mul_assoc, inv_mul_cancel₀ hv0, mul_one]
    ring
  have hgt := hlin t ht
  rw [hvec] at hgt
  exact hgt

end MultiDelay

section GeneralUniqueness

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **General red-solution uniqueness (Lemma L614–615)**: For the general system
$\dot{x}(t) = F(x(t), x(t - g(x(t))))$ where $F$ is locally Lipschitz in its first argument on $D$,
any two red solutions $x_1, x_2$ on $[-h, T]$ ($h \ge 0, T \ge 0$) sharing the same initial
history $\varphi$ with $g(\varphi(0)) \ge 0$ coincide on $[-h, T]$. -/
theorem eqOn_of_isSDDSolOn_isRedDelayOn_of_locallyLipschitzOn
    {D : Set E} {F : E → E → E} {g : E → ℝ} {h T : ℝ} {φ : ℝ → E} {x₁ x₂ : ℝ → E}
    (hx₁ : IsSDDSolOn D F g h φ T x₁) (hx₂ : IsSDDSolOn D F g h φ T x₂)
    (hred₁ : IsRedDelayOn g x₁ (Icc 0 T)) (hred₂ : IsRedDelayOn g x₂ (Icc 0 T))
    (hh : 0 ≤ h) (hT : 0 ≤ T) (hg0 : 0 ≤ g (φ 0))
    (hF_lip : ∀ y ∈ D, LocallyLipschitzOn D (fun x ↦ F x y)) :
    EqOn x₁ x₂ (Icc (-h) T) := by
  let s₀ : ℝ := -g (φ 0)
  have hdel0 : sddDelayedArg g x₁ 0 ∈ Icc (-h) T := hx₁.delayedArg_zero_mem_Icc hT
  rw [hx₁.delayedArg_zero hh] at hdel0
  have hs₀_hist : s₀ ∈ Icc (-h) 0 := ⟨hdel0.1, neg_nonpos.mpr hg0⟩
  have hs₀_mem : s₀ ∈ Icc (-h) T := ⟨hs₀_hist.1, hs₀_hist.2.trans hT⟩
  have hx₁_s₀ : x₁ s₀ = φ s₀ := hx₁.eqOn_history hs₀_hist
  have hx₂_s₀ : x₂ s₀ = φ s₀ := hx₂.eqOn_history hs₀_hist
  have hφ_mem : φ s₀ ∈ D := by
    rw [← hx₁_s₀]
    exact hx₁.mapsTo_domain hs₀_mem
  let v : E → E := fun z ↦ F z (φ s₀)
  let K : Set E := (x₁ '' Icc 0 T) ∪ (x₂ '' Icc 0 T)
  have h0T_sub : Icc 0 T ⊆ Icc (-h) T := Icc_subset_Icc_left (neg_nonpos.mpr hh)
  have hK_comp : IsCompact K :=
    (isCompact_Icc.image_of_continuousOn (hx₁.continuousOn.mono h0T_sub)).union
      (isCompact_Icc.image_of_continuousOn (hx₂.continuousOn.mono h0T_sub))
  have hK_sub : K ⊆ D := union_subset
    (by rintro _ ⟨_, ht, rfl⟩; exact hx₁.mapsTo_domain (h0T_sub ht))
    (by rintro _ ⟨_, ht, rfl⟩; exact hx₂.mapsTo_domain (h0T_sub ht))
  obtain ⟨L, hL⟩ := ((hF_lip (φ s₀) hφ_mem).mono hK_sub).exists_lipschitzOnWith_of_compact hK_comp
  have hderiv₁ : ∀ t ∈ Ico 0 T, HasDerivWithinAt x₁ (v (x₁ t)) (Ici t) t := by
    intro t ht
    have hdel : sddDelayedArg g x₁ t = s₀ := by
      rw [hred₁.eq_neg_apply_zero ⟨le_rfl, hT⟩ (Ico_subset_Icc_self ht), hx₁.apply_zero hh]
    have hdx := hx₁.hasDerivWithinAt_Ici t ht
    rwa [hdel, hx₁_s₀] at hdx
  have hderiv₂ : ∀ t ∈ Ico 0 T, HasDerivWithinAt x₂ (v (x₂ t)) (Ici t) t := by
    intro t ht
    have hdel : sddDelayedArg g x₂ t = s₀ := by
      rw [hred₂.eq_neg_apply_zero ⟨le_rfl, hT⟩ (Ico_subset_Icc_self ht), hx₂.apply_zero hh]
    have hdx := hx₂.hasDerivWithinAt_Ici t ht
    rwa [hdel, hx₂_s₀] at hdx
  have hfwd : EqOn x₁ x₂ (Icc 0 T) := ODE_solution_unique_of_mem_Icc_right (fun _ _ ↦ hL)
    (hx₁.continuousOn.mono h0T_sub) hderiv₁ (fun t ht ↦ Or.inl ⟨t, Ico_subset_Icc_self ht, rfl⟩)
    (hx₂.continuousOn.mono h0T_sub) hderiv₂ (fun t ht ↦ Or.inr ⟨t, Ico_subset_Icc_self ht, rfl⟩)
    ((hx₁.apply_zero hh).trans (hx₂.apply_zero hh).symm)
  intro t ht
  rcases le_total t 0 with ht0 | ht0
  · exact (hx₁.eqOn_history ⟨ht.1, ht0⟩).trans (hx₂.eqOn_history ⟨ht.1, ht0⟩).symm
  · exact hfwd ⟨ht0, ht.2⟩

/-- Global forward version of general red-solution uniqueness on $[-h, +\infty)$. -/
theorem eqOn_Ici_of_isSDDSolIci_isRedDelayOn_of_locallyLipschitzOn
    {D : Set E} {F : E → E → E} {g : E → ℝ} {h : ℝ} {φ : ℝ → E} {x₁ x₂ : ℝ → E}
    (hx₁ : IsSDDSolIci D F g h φ x₁) (hx₂ : IsSDDSolIci D F g h φ x₂)
    (hred₁ : IsRedDelayOn g x₁ (Ici 0)) (hred₂ : IsRedDelayOn g x₂ (Ici 0))
    (hh : 0 ≤ h) (hg0 : 0 ≤ g (φ 0))
    (hF_lip : ∀ y ∈ D, LocallyLipschitzOn D (fun x ↦ F x y)) :
    EqOn x₁ x₂ (Ici (-h)) := by
  have to_solOn : ∀ {x : ℝ → E}, IsSDDSolIci D F g h φ x → IsRedDelayOn g x (Ici 0) →
      ∀ {T : ℝ}, 0 ≤ T → IsSDDSolOn D F g h φ T x := by
    intro x hx hred T hT
    refine ⟨hx.eqOn_history, hx.continuousOn.mono Icc_subset_Ici_self,
      hx.mapsTo_domain.mono Icc_subset_Ici_self Subset.rfl, fun t ht ↦ ?_,
      fun t ht ↦ hx.hasDerivWithinAt_Ici t ht.1⟩
    have hx0 : x 0 = φ 0 := hx.eqOn_history ⟨neg_nonpos.mpr hh, le_rfl⟩
    have hdel : sddDelayedArg g x t = -g (φ 0) := by
      rw [hred.eq_neg_apply_zero le_rfl ht.1, hx0]
    refine ⟨hx.mapsTo_delayedArg ht.1, ?_⟩
    rw [hdel]
    exact (neg_nonpos.mpr hg0).trans hT
  intro t ht
  let T : ℝ := max 0 t
  exact eqOn_of_isSDDSolOn_isRedDelayOn_of_locallyLipschitzOn
    (to_solOn hx₁ hred₁ (le_max_left 0 t)) (to_solOn hx₂ hred₂ (le_max_left 0 t))
    (hred₁.mono Icc_subset_Ici_self) (hred₂.mono Icc_subset_Ici_self) hh (le_max_left 0 t)
    hg0 hF_lip ⟨ht, le_max_right 0 t⟩

end GeneralUniqueness

end Papers.arxiv_2604_10265
