module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Edward A. Turner, Francisco Crespo, Joan
   Gimeno, Ernest Fontich, Santiago F. Elena, Josep Sardanyés, "Lag-Induced Critical Transitions
   to Extinction in Replicating Systems", arXiv:2603.02036 (v1),
   https://arxiv.org/abs/2603.02036v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_02036.Models
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Lag-Induced Extinction (`τ`-Tipping) in the Quasispecies–RdRp DDE Model

Analytical formalization of lag-time-induced extinction (`τ`-tipping) for the three-variable
quasispecies–RdRp delay differential equation (DDE) system `\eqref{eq:DIviruses}` in Turner,
Crespo, Gimeno, Fontich, Elena, and Sardanyés (`arXiv:2603.02036v1`), proved under standard
Lean axioms:

1. `quasispeciesDDE_method_of_steps_on_initial_delay`: Method-of-steps bounds on `[0, τ]` when
   initial functional RdRp vanishes (`p|_{[-τ, 0]} = 0`), giving `x₀(t) = x₀(0) e^{-ε₀ t}`,
   `x₁(t) = x₁(0) e^{-ε₁ t}`, and `p(t) ≤ k x₀(0) t e^{-min(ε₀, εp) t}`.
2. `quasispeciesDDE_subthreshold_exponential_extinction`: Subthreshold trapping box and asymptotic
   collapse `(x₀(t), x₁(t), p(t)) → (0, 0, 0)` as `t → ∞`.
3. `quasispecies_tau_tipping_extinction`: Existence of a critical lag `τCrit > 0` such that for
   all `τ ≥ τCrit`, every simplex-bounded trajectory starting with `p|_{[-τ, 0]} = 0` goes
   extinct asymptotically at fixed mutation rate and fitness landscape.

## Source correspondence

- `Sardanyes_et_al_PRE.tex`:
  - Fig. 1(c) (lines 134–139), `\eqref{eq:DIviruses}` (lines 157–173), and *Lag-induced dynamical
    transition* (lines 176–179): all declarations in this module.
-/

namespace Papers.arxiv_2603_02036

public section

open Filter Set Topology

private lemma qs_eq_const_on_Icc {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : ∀ t ∈ Icc a b, HasDerivAt f 0 t) {t : ℝ} (ht : t ∈ Icc a b) :
    f t = f a := by
  have hcont : ContinuousOn f (Icc a b) := fun s hs ↦ (hf s hs).continuousAt.continuousWithinAt
  have hdiff : DifferentiableOn ℝ f (interior (Icc a b)) := fun s hs ↦
    (hf s (interior_subset hs)).differentiableAt.differentiableWithinAt
  have hmono := monotoneOn_of_deriv_nonneg (convex_Icc a b) hcont hdiff fun s hs ↦ by
    rw [(hf s (interior_subset hs)).deriv]
  have hanti := antitoneOn_of_deriv_nonpos (convex_Icc a b) hcont hdiff fun s hs ↦ by
    rw [(hf s (interior_subset hs)).deriv]
  exact le_antisymm (hanti ⟨le_rfl, hab⟩ ht ht.1) (hmono ⟨le_rfl, hab⟩ ht ht.1)

private lemma qs_antitoneOn_Icc {f f' : ℝ → ℝ} {a b : ℝ}
    (hf : ∀ t ∈ Icc a b, HasDerivAt f (f' t) t)
    (hf'_nonpos : ∀ t ∈ Ioo a b, f' t ≤ 0) :
    AntitoneOn f (Icc a b) := by
  refine antitoneOn_of_deriv_nonpos (convex_Icc a b)
    (fun s hs ↦ (hf s hs).continuousAt.continuousWithinAt)
    (fun s hs ↦ (hf s (interior_subset hs)).differentiableAt.differentiableWithinAt) fun s hs ↦ ?_
  rw [interior_Icc] at hs
  rw [(hf s (Ioo_subset_Icc_self hs)).deriv]
  exact hf'_nonpos s hs

private lemma qs_tendsto_const_mul_exp_neg_sub_atTop (C r t₀ : ℝ) (hr : 0 < r) :
    Tendsto (fun t ↦ C * Real.exp (-r * (t - t₀))) atTop (𝓝 0) := by
  have hlin : Tendsto (fun t ↦ r * (t - t₀)) atTop atTop :=
    (tendsto_id.atTop_add tendsto_const_nhds).const_mul_atTop hr
  have hmul := (Real.tendsto_exp_neg_atTop_nhds_zero.comp hlin).const_mul C
  simp only [mul_zero] at hmul
  exact hmul.congr fun t ↦ by simp only [Function.comp_apply]; congr 2; ring

private lemma qs_linear_gronwall_le {f f' : ℝ → ℝ} {r c t₁ t₂ : ℝ}
    (hr : 0 < r) (ht₁₂ : t₁ ≤ t₂)
    (hf : ∀ s ∈ Icc t₁ t₂, HasDerivAt f (f' s) s)
    (hineq : ∀ s ∈ Ioo t₁ t₂, f' s ≤ c - r * f s) :
    (f t₂ - c / r) * Real.exp (r * (t₂ - t₁)) ≤ f t₁ - c / r := by
  have hr0 : r ≠ 0 := hr.ne'
  set g : ℝ → ℝ := fun s ↦ (f s - c / r) * Real.exp (r * (s - t₁))
  have hg_deriv : ∀ s ∈ Icc t₁ t₂,
      HasDerivAt g ((f' s + r * f s - c) * Real.exp (r * (s - t₁))) s := by
    intro s hs
    have hd1 := (hf s hs).sub_const (c / r)
    have hexp : HasDerivAt (fun u ↦ Real.exp (r * (u - t₁))) (r * Real.exp (r * (s - t₁))) s := by
      simpa [mul_comm] using (((hasDerivAt_id s).sub_const t₁).const_mul r).exp
    have hval : (f' s + r * f s - c) * Real.exp (r * (s - t₁)) =
        f' s * Real.exp (r * (s - t₁)) + (f s - c / r) * (r * Real.exp (r * (s - t₁))) := by
      field_simp [hr0]; ring
    rw [hval]; exact hd1.mul hexp
  have hg_anti : AntitoneOn g (Icc t₁ t₂) := by
    refine qs_antitoneOn_Icc hg_deriv fun s hs ↦ ?_
    exact mul_nonpos_of_nonpos_of_nonneg (by linarith [hineq s hs]) (Real.exp_pos _).le
  simpa [g] using hg_anti ⟨le_rfl, ht₁₂⟩ ⟨ht₁₂, le_rfl⟩ ht₁₂

/-- **Method of steps on `[0, τ]` for the quasispecies–RdRp DDE**: when functional RdRp history
vanishes (`p(ξ) = 0` for `ξ ∈ [-τ, 0]`), any non-negative solution `(x₀, x₁, p)` of
`\eqref{eq:DIviruses}` satisfies `x₀(t) = x₀(0) e^{-ε₀ t}`, `x₁(t) = x₁(0) e^{-ε₁ t}`, and
`p(t) ≤ k x₀(0) t e^{-min(ε₀, εp) t}` for all `t ∈ [0, τ]`. -/
theorem quasispeciesDDE_method_of_steps_on_initial_delay
    {r₀ r₁ μ γ k ε₀ ε₁ εp τ : ℝ} {x₀ x₁ p : ℝ → ℝ}
    (hk : 0 ≤ k) (_hε₀ : 0 < ε₀) (_hεp : 0 < εp) (hτ : 0 ≤ τ)
    (hdde : IsQuasispeciesDDE r₀ r₁ μ γ k ε₀ ε₁ εp τ x₀ x₁ p)
    (hx0_nn : 0 ≤ x₀ 0)
    (hp_hist : ∀ ξ ∈ Icc (-τ) 0, p ξ = 0)
    (hp_nn : ∀ t ∈ Icc 0 τ, 0 ≤ p t) :
    ∀ t ∈ Icc 0 τ,
      x₀ t = x₀ 0 * Real.exp (-ε₀ * t) ∧
      x₁ t = x₁ 0 * Real.exp (-ε₁ * t) ∧
      p t ≤ k * x₀ 0 * t * Real.exp (-min ε₀ εp * t) := by
  rw [isQuasispeciesDDE_iff] at hdde
  have hexp0 : ∀ s : ℝ, HasDerivAt (fun u ↦ Real.exp (ε₀ * u)) (ε₀ * Real.exp (ε₀ * s)) s :=
    fun s ↦ by simpa [mul_comm] using ((hasDerivAt_id s).const_mul ε₀).exp
  have hexp1 : ∀ s : ℝ, HasDerivAt (fun u ↦ Real.exp (ε₁ * u)) (ε₁ * Real.exp (ε₁ * s)) s :=
    fun s ↦ by simpa [mul_comm] using ((hasDerivAt_id s).const_mul ε₁).exp
  set g₀ : ℝ → ℝ := fun s ↦ x₀ s * Real.exp (ε₀ * s)
  have hg₀_deriv : ∀ s ∈ Icc 0 τ, HasDerivAt g₀ 0 s := by
    intro s hs
    have hd := (hdde s hs.1).1
    rw [quasispeciesVecField_def] at hd; dsimp only at hd
    rw [hp_hist (s - τ) ⟨by linarith [hs.1], by linarith [hs.2]⟩] at hd
    convert hd.mul (hexp0 s) using 1; ring
  have hx₀_eq : ∀ s ∈ Icc 0 τ, x₀ s = x₀ 0 * Real.exp (-ε₀ * s) := by
    intro s hs
    have hgs := qs_eq_const_on_Icc hτ hg₀_deriv hs
    simp only [g₀, mul_zero, Real.exp_zero, mul_one] at hgs
    calc
      x₀ s = x₀ s * Real.exp (ε₀ * s) * Real.exp (-ε₀ * s) := by
        rw [mul_assoc, ← Real.exp_add]; simp
      _ = x₀ 0 * Real.exp (-ε₀ * s) := by rw [hgs]
  set g₁ : ℝ → ℝ := fun s ↦ x₁ s * Real.exp (ε₁ * s)
  have hg₁_deriv : ∀ s ∈ Icc 0 τ, HasDerivAt g₁ 0 s := by
    intro s hs
    have hd := (hdde s hs.1).2.1
    rw [quasispeciesVecField_def] at hd; dsimp only at hd
    rw [hp_hist (s - τ) ⟨by linarith [hs.1], by linarith [hs.2]⟩] at hd
    convert hd.mul (hexp1 s) using 1; ring
  have hx₁_eq : ∀ s ∈ Icc 0 τ, x₁ s = x₁ 0 * Real.exp (-ε₁ * s) := by
    intro s hs
    have hgs := qs_eq_const_on_Icc hτ hg₁_deriv hs
    simp only [g₁, mul_zero, Real.exp_zero, mul_one] at hgs
    calc
      x₁ s = x₁ s * Real.exp (ε₁ * s) * Real.exp (-ε₁ * s) := by
        rw [mul_assoc, ← Real.exp_add]; simp
      _ = x₁ 0 * Real.exp (-ε₁ * s) := by rw [hgs]
  set εm := min ε₀ εp
  have hexpm : ∀ s : ℝ, HasDerivAt (fun u ↦ Real.exp (εm * u)) (εm * Real.exp (εm * s)) s :=
    fun s ↦ by simpa [mul_comm] using ((hasDerivAt_id s).const_mul εm).exp
  set hp_aux : ℝ → ℝ := fun s ↦ p s * Real.exp (εm * s) - k * x₀ 0 * s
  have hpa_deriv : ∀ s ∈ Icc 0 τ,
      HasDerivAt hp_aux
        ((k * x₀ s * (1 - p s) + (εm - εp) * p s) * Real.exp (εm * s) - k * x₀ 0) s := by
    intro s hs
    have hpd := (hdde s hs.1).2.2
    rw [quasispeciesVecField_def] at hpd; dsimp only at hpd
    have h1 := (hpd.mul (hexpm s)).sub ((hasDerivAt_id s).const_mul (k * x₀ 0))
    have hval : (k * x₀ s * (1 - p s) + (εm - εp) * p s) * Real.exp (εm * s) - k * x₀ 0 =
        (k * x₀ s * (1 - p s) - εp * p s) * Real.exp (εm * s) +
          p s * (εm * Real.exp (εm * s)) - k * x₀ 0 * 1 := by ring
    rw [show hp_aux = fun u ↦ p u * Real.exp (εm * u) - k * x₀ 0 * u from rfl, hval]
    exact h1
  have hpa_anti : AntitoneOn hp_aux (Icc 0 τ) := by
    refine qs_antitoneOn_Icc hpa_deriv fun s hs ↦ ?_
    have hs_cc := Ioo_subset_Icc_self hs
    have hps_nn := hp_nn s hs_cc
    have hxs_eq := hx₀_eq s hs_cc
    have hxs_nn : 0 ≤ x₀ s := by rw [hxs_eq]; exact mul_nonneg hx0_nn (Real.exp_pos _).le
    have hterm1 : k * x₀ s * (1 - p s) ≤ k * x₀ s := by
      have h1 : 1 - p s ≤ 1 := by linarith
      calc
        k * x₀ s * (1 - p s) ≤ k * x₀ s * 1 :=
          mul_le_mul_of_nonneg_left h1 (mul_nonneg hk hxs_nn)
        _ = k * x₀ s := mul_one _
    have hterm2 : (εm - εp) * p s ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (min_le_right _ _)) hps_nn
    have hexp_le : Real.exp (-ε₀ * s) ≤ Real.exp (-εm * s) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
        (neg_le_neg (min_le_left _ _)) (le_of_lt hs.1))
    have hxs_exp : x₀ s * Real.exp (εm * s) ≤ x₀ 0 := by
      rw [hxs_eq]
      calc
        x₀ 0 * Real.exp (-ε₀ * s) * Real.exp (εm * s)
            ≤ x₀ 0 * Real.exp (-εm * s) * Real.exp (εm * s) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hexp_le hx0_nn) (Real.exp_pos _).le
        _ = x₀ 0 := by rw [mul_assoc, ← Real.exp_add]; simp
    have hmul_le : (k * x₀ s * (1 - p s) + (εm - εp) * p s) * Real.exp (εm * s) ≤
        k * (x₀ s * Real.exp (εm * s)) := by
      have : k * x₀ s * (1 - p s) + (εm - εp) * p s ≤ k * x₀ s := by linarith
      calc
        (k * x₀ s * (1 - p s) + (εm - εp) * p s) * Real.exp (εm * s)
            ≤ (k * x₀ s) * Real.exp (εm * s) :=
          mul_le_mul_of_nonneg_right this (Real.exp_pos _).le
        _ = k * (x₀ s * Real.exp (εm * s)) := by ring
    linarith [mul_le_mul_of_nonneg_left hxs_exp hk]
  intro t ht
  refine ⟨hx₀_eq t ht, hx₁_eq t ht, ?_⟩
  have hht : hp_aux t ≤ hp_aux 0 := hpa_anti ⟨le_rfl, hτ⟩ ht ht.1
  simp only [hp_aux, hp_hist 0 ⟨by linarith, le_rfl⟩, zero_mul, mul_zero, sub_zero] at hht
  calc
    p t = p t * Real.exp (εm * t) * Real.exp (-εm * t) := by
      rw [mul_assoc, ← Real.exp_add]; simp
    _ ≤ (k * x₀ 0 * t) * Real.exp (-εm * t) :=
      mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le

private lemma qs_x0_step_bound
    {r₀ r₁ μ γ k ε₀ ε₁ εp τ c₀ t₁ t₂ : ℝ} {x₀ x₁ p : ℝ → ℝ}
    (hr₀ : 0 ≤ r₀) (hμ1 : μ ≤ 1) (hγ0 : 0 ≤ γ)
    (hdde : IsQuasispeciesDDE r₀ r₁ μ γ k ε₀ ε₁ εp τ x₀ x₁ p)
    (ht₁ : 0 ≤ t₁) (ht₁₂ : t₁ ≤ t₂) (hc₀ : 0 ≤ c₀)
    (hp_del : ∀ s ∈ Ioo t₁ t₂, p (s - τ) ≤ c₀)
    (hbounds : ∀ t ≥ t₁, 0 ≤ x₀ t ∧ 0 ≤ x₁ t ∧ x₀ t + x₁ t ≤ 1 ∧ 0 ≤ p t) :
    ∀ t ∈ Icc t₁ t₂,
      x₀ t ≤ x₀ t₁ * Real.exp (((1 - μ) * γ * r₀ * c₀ - ε₀) * (t - t₁)) := by
  have hdde_iff := (isQuasispeciesDDE_iff r₀ r₁ μ γ k ε₀ ε₁ εp τ x₀ x₁ p).mp hdde
  set α := (1 - μ) * γ * r₀ * c₀
  set fx : ℝ → ℝ := fun s ↦ x₀ s * Real.exp ((ε₀ - α) * (s - t₁))
  have hfx_deriv : ∀ s ∈ Icc t₁ t₂,
      HasDerivAt fx
        (x₀ s * ((1 - μ) * γ * r₀ * p (s - τ) * carryingCapacity (x₀ s) (x₁ s) - α) *
          Real.exp ((ε₀ - α) * (s - t₁))) s := by
    intro s hs
    have hxd := (hdde_iff s (by change 0 ≤ s; linarith [hs.1])).1
    rw [quasispeciesVecField_def, ← carryingCapacity_def] at hxd; dsimp only at hxd
    have hexp : HasDerivAt (fun u ↦ Real.exp ((ε₀ - α) * (u - t₁)))
        ((ε₀ - α) * Real.exp ((ε₀ - α) * (s - t₁))) s := by
      simpa [mul_comm] using (((hasDerivAt_id s).sub_const t₁).const_mul (ε₀ - α)).exp
    have hval :
        x₀ s * ((1 - μ) * γ * r₀ * p (s - τ) * carryingCapacity (x₀ s) (x₁ s) - α) *
          Real.exp ((ε₀ - α) * (s - t₁)) =
        ((1 - μ) * γ * x₀ s * r₀ * p (s - τ) * carryingCapacity (x₀ s) (x₁ s) - ε₀ * x₀ s) *
          Real.exp ((ε₀ - α) * (s - t₁)) +
        x₀ s * ((ε₀ - α) * Real.exp ((ε₀ - α) * (s - t₁))) := by ring
    rw [hval]; exact hxd.mul hexp
  have hfx_anti : AntitoneOn fx (Icc t₁ t₂) := by
    refine qs_antitoneOn_Icc hfx_deriv fun s hs ↦ ?_
    obtain ⟨hx0_nn, hx1_nn, hsum_le1, _⟩ := hbounds s (Ioo_subset_Icc_self hs).1
    have hΦ_nn : 0 ≤ carryingCapacity (x₀ s) (x₁ s) := by rw [carryingCapacity_def]; linarith
    have hΦ_le1 : carryingCapacity (x₀ s) (x₁ s) ≤ 1 := by rw [carryingCapacity_def]; linarith
    have hcoef_nn : 0 ≤ (1 - μ) * γ * r₀ := mul_nonneg (mul_nonneg (by linarith) hγ0) hr₀
    have hprod_le : (1 - μ) * γ * r₀ * p (s - τ) * carryingCapacity (x₀ s) (x₁ s) ≤ α := by
      calc
        (1 - μ) * γ * r₀ * p (s - τ) * carryingCapacity (x₀ s) (x₁ s)
            ≤ (1 - μ) * γ * r₀ * c₀ * 1 :=
          mul_le_mul (mul_le_mul_of_nonneg_left (hp_del s hs) hcoef_nn)
            hΦ_le1 hΦ_nn (mul_nonneg hcoef_nn hc₀)
        _ = α := mul_one α
    exact mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos hx0_nn (by linarith)) (Real.exp_pos _).le
  intro t ht
  have hle : fx t ≤ fx t₁ := hfx_anti ⟨le_rfl, ht₁₂⟩ ht ht.1
  simp only [fx, sub_self, mul_zero, Real.exp_zero, mul_one] at hle
  calc
    x₀ t = x₀ t * Real.exp ((ε₀ - α) * (t - t₁)) * Real.exp ((α - ε₀) * (t - t₁)) := by
      rw [mul_assoc, ← Real.exp_add,
        show (ε₀ - α) * (t - t₁) + (α - ε₀) * (t - t₁) = 0 by ring, Real.exp_zero, mul_one]
    _ ≤ x₀ t₁ * Real.exp ((α - ε₀) * (t - t₁)) :=
      mul_le_mul_of_nonneg_right hle (Real.exp_pos _).le

private lemma qs_interval_box_decay
    {r₀ r₁ μ γ k ε₀ ε₁ εp τ x₀Bar pBar t₁ t₂ : ℝ} {x₀ x₁ p : ℝ → ℝ}
    (hr₀ : 0 ≤ r₀) (hμ1 : μ ≤ 1) (hγ0 : 0 ≤ γ)
    (hk : 0 ≤ k) (hεp : 0 < εp)
    (hdde : IsQuasispeciesDDE r₀ r₁ μ γ k ε₀ ε₁ εp τ x₀ x₁ p)
    (hpBar_lt : (1 - μ) * γ * r₀ * pBar < ε₀)
    (hx₀Bar_lt : k * x₀Bar < εp * pBar)
    (ht₁ : 0 ≤ t₁) (ht₁₂ : t₁ ≤ t₂)
    (hx₀_init : x₀ t₁ ≤ x₀Bar) (hp_init : p t₁ ≤ pBar)
    (hp_del_le : ∀ s ∈ Ioo t₁ t₂, p (s - τ) ≤ pBar)
    (hbounds : ∀ t ≥ t₁, 0 ≤ x₀ t ∧ 0 ≤ x₁ t ∧ x₀ t + x₁ t ≤ 1 ∧ 0 ≤ p t) :
    ∀ t ∈ Icc t₁ t₂,
      x₀ t ≤ x₀ t₁ * Real.exp (-(ε₀ - (1 - μ) * γ * r₀ * pBar) * (t - t₁)) ∧
      x₀ t ≤ x₀Bar ∧ p t ≤ pBar := by
  have hpBar_nn : 0 ≤ pBar := by
    have := (hbounds t₁ le_rfl).1; nlinarith [mul_nonneg hk this]
  have hx₀_dec := qs_x0_step_bound hr₀ hμ1 hγ0 hdde ht₁ ht₁₂ hpBar_nn hp_del_le hbounds
  have hx₀_bar : ∀ s ∈ Icc t₁ t₂, x₀ s ≤ x₀Bar := by
    intro s hs
    have hexp_le1 : Real.exp (((1 - μ) * γ * r₀ * pBar - ε₀) * (s - t₁)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith [hs.1]))
    calc
      x₀ s ≤ x₀ t₁ * Real.exp (((1 - μ) * γ * r₀ * pBar - ε₀) * (s - t₁)) := hx₀_dec s hs
      _ ≤ x₀ t₁ * 1 := mul_le_mul_of_nonneg_left hexp_le1 (hbounds t₁ le_rfl).1
      _ ≤ x₀Bar := by linarith
  have hdde_iff := (isQuasispeciesDDE_iff r₀ r₁ μ γ k ε₀ ε₁ εp τ x₀ x₁ p).mp hdde
  intro t ht
  have hneg : ((1 - μ) * γ * r₀ * pBar - ε₀) * (t - t₁) =
      -(ε₀ - (1 - μ) * γ * r₀ * pBar) * (t - t₁) := by ring
  refine ⟨by rw [← hneg]; exact hx₀_dec t ht, hx₀_bar t ht, ?_⟩
  have hpstep := qs_linear_gronwall_le (c := εp * pBar) hεp ht.1
    (fun s hs ↦ (hdde_iff s (by change 0 ≤ s; linarith [hs.1])).2.2)
    (fun s hs ↦ by
      have hs_cc := Ioo_subset_Icc_self hs
      obtain ⟨hx0_nn, _, _, hps_nn⟩ := hbounds s hs_cc.1
      have hk_x0_le : k * x₀ s ≤ εp * pBar :=
        (mul_le_mul_of_nonneg_left (hx₀_bar s ⟨hs_cc.1, hs_cc.2.trans ht.2⟩) hk).trans
          hx₀Bar_lt.le
      have h1p : k * x₀ s * (1 - p s) ≤ k * x₀ s := by
        have h1 : 1 - p s ≤ 1 := by linarith
        calc
          k * x₀ s * (1 - p s) ≤ k * x₀ s * 1 :=
            mul_le_mul_of_nonneg_left h1 (mul_nonneg hk hx0_nn)
          _ = k * x₀ s := mul_one _
      rw [quasispeciesVecField_def]; dsimp only; linarith)
  rw [mul_div_cancel_left₀ pBar hεp.ne'] at hpstep
  by_contra hgt; push Not at hgt
  linarith [mul_pos (by linarith : 0 < p t - pBar) (Real.exp_pos (εp * (t - t₁)))]

/-- **Subthreshold trapping and exponential extinction for the quasispecies–RdRp DDE**:
if on `[t₀ - τ, t₀]` a simplex-bounded solution `(x₀, x₁, p)` enters a subthreshold box
`x₀ ≤ x̄₀`, `p ≤ p̄` with `(1 - μ) γ r₀ p̄ < ε₀`, `(1 - γ) r₁ p̄ < ε₁`, and `k x̄₀ < εp p̄`, then
`(x₀(t), x₁(t), p(t)) → (0, 0, 0)` as `t → ∞`. -/
theorem quasispeciesDDE_subthreshold_exponential_extinction
    {r₀ r₁ μ γ k ε₀ ε₁ εp τ x₀Bar pBar t₀ : ℝ} {x₀ x₁ p : ℝ → ℝ}
    (hr₀ : 0 ≤ r₀) (hr₁ : 0 ≤ r₁) (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1) (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (hk : 0 ≤ k) (_hε₀ : 0 < ε₀) (_hε₁ : 0 < ε₁) (hεp : 0 < εp)
    (hτ : 0 < τ) (hdde : IsQuasispeciesDDE r₀ r₁ μ γ k ε₀ ε₁ εp τ x₀ x₁ p) (ht₀ : 0 ≤ t₀)
    (hpBar_lt0 : (1 - μ) * γ * r₀ * pBar < ε₀)
    (hpBar_lt1 : (1 - γ) * r₁ * pBar < ε₁)
    (hx₀Bar_lt : k * x₀Bar < εp * pBar)
    (hbox : ∀ t ∈ Icc (t₀ - τ) t₀, 0 ≤ x₀ t ∧ x₀ t ≤ x₀Bar ∧ 0 ≤ p t ∧ p t ≤ pBar)
    (hbounds : ∀ t ≥ t₀, 0 ≤ x₀ t ∧ 0 ≤ x₁ t ∧ x₀ t + x₁ t ≤ 1 ∧ 0 ≤ p t) :
    Tendsto x₀ atTop (𝓝 0) ∧ Tendsto x₁ atTop (𝓝 0) ∧ Tendsto p atTop (𝓝 0) := by
  have hpBar_nn : 0 ≤ pBar :=
    (hbox t₀ ⟨by linarith, le_rfl⟩).2.2.1.trans (hbox t₀ ⟨by linarith, le_rfl⟩).2.2.2
  have hstep_ind : ∀ n : ℕ, ∀ t ∈ Icc (t₀ + ((n : ℝ) - 1) * τ) (t₀ + (n : ℝ) * τ),
      p t ≤ pBar ∧ (t ≥ t₀ →
        x₀ t ≤ x₀ t₀ * Real.exp (-(ε₀ - (1 - μ) * γ * r₀ * pBar) * (t - t₀)) ∧
        x₀ t ≤ x₀Bar) := by
    intro n; induction n with
    | zero =>
      intro t ht
      simp only [Nat.cast_zero, zero_sub, neg_one_mul, zero_mul, add_zero] at ht
      have ht_mem : t ∈ Icc (t₀ - τ) t₀ := ⟨by linarith [ht.1], ht.2⟩
      refine ⟨(hbox t ht_mem).2.2.2, fun ht_ge ↦ ?_⟩
      have ht_eq : t = t₀ := le_antisymm ht.2 ht_ge
      subst ht_eq; simp [(hbox t ht_mem).2.1]
    | succ n ih =>
      set t₁ := t₀ + (n : ℝ) * τ
      have ht₁_ge_t0 : t₀ ≤ t₁ := by linarith [mul_nonneg (Nat.cast_nonneg n) hτ.le]
      have hprev := ih t₁ ⟨by simp only [t₁]; linarith, le_rfl⟩
      have hinv := qs_interval_box_decay hr₀ hμ1 hγ0 hk hεp hdde
        hpBar_lt0 hx₀Bar_lt (ht₀.trans ht₁_ge_t0) (by linarith : t₁ ≤ t₁ + τ)
        (hprev.2 ht₁_ge_t0).2 hprev.1
        (fun s hs ↦ (ih (s - τ)
          ⟨by simp only [t₁] at hs ⊢; linarith [hs.1], by linarith [hs.2]⟩).1)
        (fun s hs ↦ hbounds s (ht₁_ge_t0.trans hs))
      intro t ht
      simp only [Nat.cast_succ, add_sub_cancel_right] at ht
      obtain ⟨hxt_step, hxt_bar, hpt_bar⟩ := hinv t ⟨ht.1, by simp only [t₁]; linarith [ht.2]⟩
      refine ⟨hpt_bar, fun _ ↦ ⟨?_, hxt_bar⟩⟩
      calc
        x₀ t ≤ x₀ t₁ * Real.exp (-(ε₀ - (1 - μ) * γ * r₀ * pBar) * (t - t₁)) := hxt_step
        _ ≤ (x₀ t₀ * Real.exp (-(ε₀ - (1 - μ) * γ * r₀ * pBar) * (t₁ - t₀))) *
              Real.exp (-(ε₀ - (1 - μ) * γ * r₀ * pBar) * (t - t₁)) :=
            mul_le_mul_of_nonneg_right (hprev.2 ht₁_ge_t0).1 (Real.exp_pos _).le
        _ = x₀ t₀ * Real.exp (-(ε₀ - (1 - μ) * γ * r₀ * pBar) * (t - t₀)) := by
            rw [mul_assoc, ← Real.exp_add]; congr 2; ring
  have hall : ∀ t ≥ t₀ - τ, p t ≤ pBar ∧ (t ≥ t₀ →
      x₀ t ≤ x₀ t₀ * Real.exp (-(ε₀ - (1 - μ) * γ * r₀ * pBar) * (t - t₀)) ∧ x₀ t ≤ x₀Bar) := by
    intro t ht
    by_cases ht_le : t ≤ t₀
    · exact hstep_ind 0 t ⟨by simp; linarith, by simp [ht_le]⟩
    · push Not at ht_le
      set m : ℕ := ⌊(t - t₀) / τ⌋₊
      have hm_le : (m : ℝ) * τ ≤ t - t₀ :=
        (le_div_iff₀ hτ).mp (Nat.floor_le (div_nonneg (by linarith) hτ.le))
      have hm_gt : t - t₀ < ((m : ℝ) + 1) * τ :=
        (div_lt_iff₀ hτ).mp (Nat.lt_floor_add_one ((t - t₀) / τ))
      exact hstep_ind (m + 1) t ⟨by push_cast; linarith, by push_cast; linarith⟩
  have hx₀_tendsto : Tendsto x₀ atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (qs_tendsto_const_mul_exp_neg_sub_atTop (x₀ t₀)
        (ε₀ - (1 - μ) * γ * r₀ * pBar) t₀ (by linarith)) ?_ ?_
    · filter_upwards [eventually_ge_atTop t₀] with t ht using (hbounds t ht).1
    · filter_upwards [eventually_ge_atTop t₀] with t ht using ((hall t (by linarith)).2 ht).1
  have hdde_iff := (isQuasispeciesDDE_iff r₀ r₁ μ γ k ε₀ ε₁ εp τ x₀ x₁ p).mp hdde
  have hp_tendsto : Tendsto p atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]; intro η hη_pos
    obtain ⟨T₁, hT₁⟩ :=
      (Metric.tendsto_atTop.mp hx₀_tendsto) (εp * (η / 2) / (k + 1)) (by positivity)
    set T₂ := max t₀ T₁
    have hT₂_t0 : t₀ ≤ T₂ := le_max_left _ _
    have hp_decay : ∀ t ≥ T₂, p t ≤ η / 2 + p T₂ * Real.exp (-εp * (t - T₂)) := by
      intro t ht
      have hpstep := qs_linear_gronwall_le (c := εp * (η / 2)) hεp ht
        (fun s hs ↦ (hdde_iff s (by change 0 ≤ s; linarith [hs.1])).2.2)
        (fun s hs ↦ by
          have hs_cc := Ioo_subset_Icc_self hs
          obtain ⟨hx0_nn, _, _, hps_nn⟩ := hbounds s (hT₂_t0.trans hs_cc.1)
          have hd := hT₁ s ((le_max_right _ _).trans hs_cc.1)
          rw [Real.dist_eq, sub_zero, abs_of_nonneg hx0_nn] at hd
          have hkx0 : k * x₀ s ≤ εp * (η / 2) := by
            have hk_le : k ≤ k + 1 := by linarith
            calc
              k * x₀ s ≤ (k + 1) * (εp * (η / 2) / (k + 1)) :=
                mul_le_mul hk_le hd.le hx0_nn (by positivity)
              _ = εp * (η / 2) := mul_div_cancel₀ _ (by linarith)
          have h1p : k * x₀ s * (1 - p s) ≤ k * x₀ s := by
            have h1 : 1 - p s ≤ 1 := by linarith
            calc
              k * x₀ s * (1 - p s) ≤ k * x₀ s * 1 :=
                mul_le_mul_of_nonneg_left h1 (mul_nonneg hk hx0_nn)
              _ = k * x₀ s := mul_one _
          rw [quasispeciesVecField_def]; dsimp only; linarith)
      rw [mul_div_cancel_left₀ (η / 2) hεp.ne'] at hpstep
      have hsub : p t - η / 2 ≤ (p T₂ - η / 2) * Real.exp (-εp * (t - T₂)) := by
        calc
          p t - η / 2 = (p t - η / 2) * Real.exp (εp * (t - T₂)) * Real.exp (-εp * (t - T₂)) := by
            rw [mul_assoc, ← Real.exp_add, show εp * (t - T₂) + -εp * (t - T₂) = 0 by ring,
              Real.exp_zero, mul_one]
          _ ≤ (p T₂ - η / 2) * Real.exp (-εp * (t - T₂)) :=
            mul_le_mul_of_nonneg_right hpstep (Real.exp_pos _).le
      linarith [mul_le_mul_of_nonneg_right (by linarith : p T₂ - η / 2 ≤ p T₂)
        (Real.exp_pos (-εp * (t - T₂))).le]
    obtain ⟨T₃, hT₃⟩ := (Metric.tendsto_atTop.mp
      (qs_tendsto_const_mul_exp_neg_sub_atTop (p T₂) εp T₂ hεp)) (η / 2) (by positivity)
    refine ⟨max T₂ T₃, fun t ht ↦ ?_⟩
    have ht_T2 : T₂ ≤ t := (le_max_left _ _).trans ht
    have hd := hT₃ t ((le_max_right _ _).trans ht)
    rw [Real.dist_eq, sub_zero] at hd
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (hbounds t (hT₂_t0.trans ht_T2)).2.2.2]
    linarith [hp_decay t ht_T2, (le_abs_self (p T₂ * Real.exp (-εp * (t - T₂)))).trans_lt hd]
  have hx₁_tendsto : Tendsto x₁ atTop (𝓝 0) := by
    set rEff := ε₁ - (1 - γ) * r₁ * pBar
    have hrEff : 0 < rEff := by change 0 < ε₁ - (1 - γ) * r₁ * pBar; linarith
    set cMut := pBar * μ * γ * r₀ + 1
    have hcMut : 0 < cMut := by
      have : 0 ≤ pBar * μ * γ * r₀ := mul_nonneg (mul_nonneg (mul_nonneg hpBar_nn hμ0) hγ0) hr₀
      linarith
    rw [Metric.tendsto_atTop]; intro η hη_pos
    obtain ⟨T₁, hT₁⟩ :=
      (Metric.tendsto_atTop.mp hx₀_tendsto) (rEff * (η / 2) / cMut) (by positivity)
    set T₂ := max t₀ T₁
    have hT₂_t0 : t₀ ≤ T₂ := le_max_left _ _
    have hx₁_decay : ∀ t ≥ T₂, x₁ t ≤ η / 2 + x₁ T₂ * Real.exp (-rEff * (t - T₂)) := by
      intro t ht
      have hx1step := qs_linear_gronwall_le (c := rEff * (η / 2)) hrEff ht
        (fun s hs ↦ (hdde_iff s (by change 0 ≤ s; linarith [hs.1])).2.1)
        (fun s hs ↦ by
          have hs_cc := Ioo_subset_Icc_self hs
          have hs_ge : t₀ ≤ s := hT₂_t0.trans hs_cc.1
          obtain ⟨hx0_nn, hx1_nn, hsum_le1, _⟩ := hbounds s hs_ge
          have hΦ_nn : 0 ≤ carryingCapacity (x₀ s) (x₁ s) := by rw [carryingCapacity_def]; linarith
          have hΦ_le1 : carryingCapacity (x₀ s) (x₁ s) ≤ 1 := by rw [carryingCapacity_def]; linarith
          have hp_del : p (s - τ) ≤ pBar := (hall (s - τ) (by linarith)).1
          have hd := hT₁ s ((le_max_right _ _).trans hs_cc.1)
          rw [Real.dist_eq, sub_zero, abs_of_nonneg hx0_nn] at hd
          have h1 : p (s - τ) * (μ * γ * r₀ * x₀ s + (1 - γ) * r₁ * x₁ s) *
              (1 - x₀ s - x₁ s) ≤
              pBar * (μ * γ * r₀ * x₀ s + (1 - γ) * r₁ * x₁ s) := by
            have hbr_nn : 0 ≤ μ * γ * r₀ * x₀ s + (1 - γ) * r₁ * x₁ s :=
              add_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hμ0 hγ0) hr₀) hx0_nn)
                (mul_nonneg (mul_nonneg (by linarith) hr₁) hx1_nn)
            rw [← carryingCapacity_def]
            calc
              p (s - τ) * (μ * γ * r₀ * x₀ s + (1 - γ) * r₁ * x₁ s) *
                  carryingCapacity (x₀ s) (x₁ s)
                  ≤ pBar * (μ * γ * r₀ * x₀ s + (1 - γ) * r₁ * x₁ s) * 1 :=
                mul_le_mul (mul_le_mul_of_nonneg_right hp_del hbr_nn)
                  hΦ_le1 hΦ_nn (mul_nonneg hpBar_nn hbr_nn)
              _ = pBar * (μ * γ * r₀ * x₀ s + (1 - γ) * r₁ * x₁ s) := mul_one _
          have h2 : pBar * μ * γ * r₀ * x₀ s ≤ rEff * (η / 2) := by
            have hcoef_le : pBar * μ * γ * r₀ ≤ cMut := by dsimp only [cMut]; linarith
            have hcoef_nn : 0 ≤ pBar * μ * γ * r₀ :=
              mul_nonneg (mul_nonneg (mul_nonneg hpBar_nn hμ0) hγ0) hr₀
            calc
              pBar * μ * γ * r₀ * x₀ s ≤ cMut * (rEff * (η / 2) / cMut) :=
                mul_le_mul hcoef_le hd.le hx0_nn hcMut.le
              _ = rEff * (η / 2) := mul_div_cancel₀ _ hcMut.ne'
          rw [quasispeciesVecField_def]; dsimp only [rEff]; nlinarith)
      rw [mul_div_cancel_left₀ (η / 2) hrEff.ne'] at hx1step
      have hsub : x₁ t - η / 2 ≤ (x₁ T₂ - η / 2) * Real.exp (-rEff * (t - T₂)) := by
        calc
          x₁ t - η / 2 =
              (x₁ t - η / 2) * Real.exp (rEff * (t - T₂)) * Real.exp (-rEff * (t - T₂)) := by
            rw [mul_assoc, ← Real.exp_add, show rEff * (t - T₂) + -rEff * (t - T₂) = 0 by ring,
              Real.exp_zero, mul_one]
          _ ≤ (x₁ T₂ - η / 2) * Real.exp (-rEff * (t - T₂)) :=
            mul_le_mul_of_nonneg_right hx1step (Real.exp_pos _).le
      linarith [mul_le_mul_of_nonneg_right (by linarith : x₁ T₂ - η / 2 ≤ x₁ T₂)
        (Real.exp_pos (-rEff * (t - T₂))).le]
    obtain ⟨T₃, hT₃⟩ := (Metric.tendsto_atTop.mp
      (qs_tendsto_const_mul_exp_neg_sub_atTop (x₁ T₂) rEff T₂ hrEff)) (η / 2) (by positivity)
    refine ⟨max T₂ T₃, fun t ht ↦ ?_⟩
    have ht_T2 : T₂ ≤ t := (le_max_left _ _).trans ht
    have hd := hT₃ t ((le_max_right _ _).trans ht)
    rw [Real.dist_eq, sub_zero] at hd
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (hbounds t (hT₂_t0.trans ht_T2)).2.1]
    linarith [hx₁_decay t ht_T2, (le_abs_self (x₁ T₂ * Real.exp (-rEff * (t - T₂)))).trans_lt hd]
  exact ⟨hx₀_tendsto, hx₁_tendsto, hp_tendsto⟩

/-- **Analytical lag-induced extinction (`τ`-tipping) for the quasispecies–RdRp DDE**:
for any non-negative replication rates `r₀, r₁ ≥ 0`, mutation rate `μ ∈ [0, 1]`, master
allocation `γ ∈ [0, 1]`, RdRp synthesis rate `k ≥ 0`, and positive decay rates
`ε₀, ε₁, εp > 0`, there exists a critical lag `τCrit > 0` such that for every `τ ≥ τCrit`,
every simplex-bounded trajectory `(x₀, x₁, p)` of `\eqref{eq:DIviruses}` starting with zero
initial functional RdRp history `p|_{[-τ, 0]} = 0` collapses asymptotically to `(0, 0, 0)` at
fixed mutation rate and fitness landscape. -/
theorem quasispecies_tau_tipping_extinction
    {r₀ r₁ μ γ k ε₀ ε₁ εp : ℝ}
    (hr₀ : 0 ≤ r₀) (hr₁ : 0 ≤ r₁) (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1) (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (hk : 0 ≤ k) (hε₀ : 0 < ε₀) (hε₁ : 0 < ε₁) (hεp : 0 < εp) :
    ∃ τCrit > 0, ∀ τ ≥ τCrit, ∀ x₀ x₁ p : ℝ → ℝ,
      IsQuasispeciesDDE r₀ r₁ μ γ k ε₀ ε₁ εp τ x₀ x₁ p →
      (∀ ξ ∈ Icc (-τ) 0, p ξ = 0) →
      (∀ t ≥ 0, 0 ≤ x₀ t ∧ 0 ≤ x₁ t ∧ x₀ t + x₁ t ≤ 1 ∧ 0 ≤ p t) →
      Tendsto x₀ atTop (𝓝 0) ∧ Tendsto x₁ atTop (𝓝 0) ∧ Tendsto p atTop (𝓝 0) := by
  set pBar : ℝ := min (ε₀ / (2 * (r₀ + 1))) (ε₁ / (2 * (r₁ + 1)))
  have hpBar_pos : 0 < pBar := lt_min (by positivity) (by positivity)
  have hpBar_lt0 : (1 - μ) * γ * r₀ * pBar < ε₀ := by
    have h1 : (1 - μ) * γ ≤ 1 := by nlinarith
    have h1' : (1 - μ) * γ * r₀ ≤ r₀ := by simpa using mul_le_mul_of_nonneg_right h1 hr₀
    have h2 : pBar ≤ ε₀ / (2 * (r₀ + 1)) := min_le_left _ _
    have h3 : (1 - μ) * γ * r₀ * pBar ≤ r₀ * (ε₀ / (2 * (r₀ + 1))) :=
      mul_le_mul h1' h2 hpBar_pos.le hr₀
    have h4 : r₀ * (ε₀ / (2 * (r₀ + 1))) < ε₀ := by
      rw [← mul_div_assoc, div_lt_iff₀ (by positivity)]; nlinarith
    linarith
  have hpBar_lt1 : (1 - γ) * r₁ * pBar < ε₁ := by
    have h1 : (1 - γ) * r₁ ≤ r₁ := by nlinarith
    have h2 : pBar ≤ ε₁ / (2 * (r₁ + 1)) := min_le_right _ _
    have h3 : (1 - γ) * r₁ * pBar ≤ r₁ * (ε₁ / (2 * (r₁ + 1))) :=
      mul_le_mul h1 h2 hpBar_pos.le hr₁
    have h4 : r₁ * (ε₁ / (2 * (r₁ + 1))) < ε₁ := by
      rw [← mul_div_assoc, div_lt_iff₀ (by positivity)]; nlinarith
    linarith
  set x₀Bar : ℝ := εp * pBar / (2 * (k + 1))
  have hx₀Bar_pos : 0 < x₀Bar := by positivity
  have hx₀Bar_lt : k * x₀Bar < εp * pBar := by
    dsimp only [x₀Bar]
    have hprod_pos : 0 < εp * pBar := mul_pos hεp hpBar_pos
    rw [← mul_div_assoc, div_lt_iff₀ (by positivity)]; nlinarith
  set εm := min ε₀ εp
  have hεm : 0 < εm := lt_min hε₀ hεp
  have hexp_lim : Tendsto (fun s ↦ Real.exp (-ε₀ * s)) atTop (𝓝 0) := by
    simpa [sub_zero] using qs_tendsto_const_mul_exp_neg_sub_atTop 1 ε₀ 0 hε₀
  have hmul_exp_lim : Tendsto (fun s ↦ k * s * Real.exp (-εm * s)) atTop (𝓝 0) := by
    have h1 := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp
      (tendsto_id.const_mul_atTop hεm)).const_mul (k / εm)
    simp only [mul_zero] at h1
    refine h1.congr fun s ↦ ?_
    simp only [Function.comp_apply, pow_one, id_eq]
    rw [show k / εm * (εm * s * Real.exp (-(εm * s))) = k * s * Real.exp (-(εm * s)) by
      field_simp [hεm.ne']]
    congr 2; ring
  obtain ⟨T₁, hT₁⟩ := (Metric.tendsto_atTop.mp hexp_lim) x₀Bar hx₀Bar_pos
  obtain ⟨T₂, hT₂⟩ := (Metric.tendsto_atTop.mp hmul_exp_lim) pBar hpBar_pos
  set M : ℝ := max 1 (max T₁ T₂)
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hM_T1 : T₁ ≤ M := (le_max_left _ _).trans (le_max_right _ _)
  have hM_T2 : T₂ ≤ M := (le_max_right _ _).trans (le_max_right _ _)
  set B : ℝ := (1 - μ) * γ * r₀ * (k * M) * M
  have hB_nn : 0 ≤ B :=
    mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by linarith) hγ0) hr₀)
      (mul_nonneg hk hM_pos.le)) hM_pos.le
  have hbridge_lim : Tendsto (fun τ ↦ Real.exp B * Real.exp (-ε₀ * τ)) atTop (𝓝 0) := by
    simpa [sub_zero] using qs_tendsto_const_mul_exp_neg_sub_atTop (Real.exp B) ε₀ 0 hε₀
  obtain ⟨T₃, hT₃⟩ := (Metric.tendsto_atTop.mp hbridge_lim) x₀Bar hx₀Bar_pos
  refine ⟨max (2 * M) T₃, lt_of_lt_of_le (by positivity) (le_max_left _ _),
    fun τ hτ x₀ x₁ p hdde hp_hist hbounds ↦ ?_⟩
  have hτ_2M : 2 * M ≤ τ := (le_max_left _ _).trans hτ
  have hτ_T3 : T₃ ≤ τ := (le_max_right _ _).trans hτ
  have hτ_pos : 0 < τ := by linarith
  have hx0_nn : 0 ≤ x₀ 0 := (hbounds 0 le_rfl).1
  have hx0_le1 : x₀ 0 ≤ 1 := by linarith [(hbounds 0 le_rfl).2.1, (hbounds 0 le_rfl).2.2.1]
  have hsteps := quasispeciesDDE_method_of_steps_on_initial_delay hk hε₀ hεp hτ_pos.le
    hdde hx0_nn hp_hist (fun t ht ↦ (hbounds t ht.1).2.2.2)
  have hbox_M_τ : ∀ t ∈ Icc M τ, x₀ t ≤ x₀Bar ∧ p t ≤ pBar := by
    intro t ht
    obtain ⟨hxt_eq, _, hpt_le⟩ := hsteps t ⟨by linarith [ht.1], ht.2⟩
    have hd1 := hT₁ t (hM_T1.trans ht.1)
    rw [Real.dist_eq, sub_zero, abs_of_pos (Real.exp_pos _)] at hd1
    have hd2 := hT₂ t (hM_T2.trans ht.1)
    rw [Real.dist_eq, sub_zero,
      abs_of_nonneg (mul_nonneg (mul_nonneg hk (by linarith [ht.1])) (Real.exp_pos _).le)] at hd2
    refine ⟨?_, ?_⟩
    · calc
        x₀ t = x₀ 0 * Real.exp (-ε₀ * t) := hxt_eq
        _ ≤ 1 * Real.exp (-ε₀ * t) := mul_le_mul_of_nonneg_right hx0_le1 (Real.exp_pos _).le
        _ ≤ x₀Bar := by linarith
    · calc
        p t ≤ k * x₀ 0 * t * Real.exp (-εm * t) := hpt_le
        _ ≤ k * 1 * t * Real.exp (-εm * t) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hx0_le1 hk) (by linarith [ht.1]))
            (Real.exp_pos _).le
        _ = k * t * Real.exp (-εm * t) := by ring
        _ ≤ pBar := hd2.le
  have hp_le_kM : ∀ u ∈ Icc 0 M, p u ≤ k * M := by
    intro u hu
    have hpu := (hsteps u ⟨hu.1, hu.2.trans (by linarith)⟩).2.2
    have hexp_le1 : Real.exp (-εm * u) ≤ 1 :=
      Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith) hu.1)
    calc
      p u ≤ k * x₀ 0 * u * Real.exp (-εm * u) := hpu
      _ ≤ k * x₀ 0 * u * 1 :=
        mul_le_mul_of_nonneg_left hexp_le1 (mul_nonneg (mul_nonneg hk hx0_nn) hu.1)
      _ = k * x₀ 0 * u := mul_one _
      _ ≤ k * 1 * M :=
        mul_le_mul (mul_le_mul_of_nonneg_left hx0_le1 hk) hu.2 hu.1 (mul_nonneg hk zero_le_one)
      _ = k * M := by ring
  have hbox_τ_τM : ∀ t ∈ Icc τ (τ + M), x₀ t ≤ x₀Bar ∧ p t ≤ pBar := by
    have hx_exp := qs_x0_step_bound (c₀ := k * M) hr₀ hμ1 hγ0 hdde
      hτ_pos.le (by linarith : τ ≤ τ + M) (mul_nonneg hk hM_pos.le)
      (fun s hs ↦ hp_le_kM (s - τ) ⟨by linarith [hs.1], by linarith [hs.2]⟩)
      (fun t ht ↦ hbounds t (by linarith))
    have hx_bridge : ∀ s ∈ Icc τ (τ + M), x₀ s ≤ x₀Bar := by
      intro s hs
      have hxτ_eq : x₀ τ = x₀ 0 * Real.exp (-ε₀ * τ) := (hsteps τ ⟨hτ_pos.le, le_rfl⟩).1
      have harg_le : ((1 - μ) * γ * r₀ * (k * M) - ε₀) * (s - τ) ≤ B := by
        have h1 : (1 - μ) * γ * r₀ * (k * M) - ε₀ ≤ (1 - μ) * γ * r₀ * (k * M) := by linarith
        have h2 : 0 ≤ (1 - μ) * γ * r₀ * (k * M) :=
          mul_nonneg (mul_nonneg (mul_nonneg (by linarith) hγ0) hr₀) (mul_nonneg hk hM_pos.le)
        calc
          ((1 - μ) * γ * r₀ * (k * M) - ε₀) * (s - τ)
              ≤ ((1 - μ) * γ * r₀ * (k * M)) * M :=
            mul_le_mul h1 (by linarith [hs.2]) (by linarith [hs.1]) h2
          _ = B := rfl
      have hd3 := hT₃ τ hτ_T3
      rw [Real.dist_eq, sub_zero, abs_of_pos (mul_pos (Real.exp_pos _) (Real.exp_pos _))] at hd3
      calc
        x₀ s ≤ x₀ τ * Real.exp (((1 - μ) * γ * r₀ * (k * M) - ε₀) * (s - τ)) := hx_exp s hs
        _ ≤ x₀ τ * Real.exp B :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr harg_le) (hbounds τ hτ_pos.le).1
        _ ≤ (1 * Real.exp (-ε₀ * τ)) * Real.exp B := by
          rw [hxτ_eq]
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hx0_le1 (Real.exp_pos _).le) (Real.exp_pos _).le
        _ = Real.exp B * Real.exp (-ε₀ * τ) := by ring
        _ ≤ x₀Bar := hd3.le
    have hdde_iff := (isQuasispeciesDDE_iff r₀ r₁ μ γ k ε₀ ε₁ εp τ x₀ x₁ p).mp hdde
    intro t ht
    refine ⟨hx_bridge t ht, ?_⟩
    have hpstep := qs_linear_gronwall_le (c := εp * pBar) hεp ht.1
      (fun s hs ↦ (hdde_iff s (by change 0 ≤ s; linarith [hs.1])).2.2)
      (fun s hs ↦ by
        have hs_cc := Ioo_subset_Icc_self hs
        obtain ⟨hx0s_nn, _, _, hps_nn⟩ := hbounds s (by linarith [hs_cc.1])
        have hk_x0_le : k * x₀ s ≤ εp * pBar :=
          (mul_le_mul_of_nonneg_left (hx_bridge s ⟨hs_cc.1, hs_cc.2.trans ht.2⟩) hk).trans
            hx₀Bar_lt.le
        have h1p : k * x₀ s * (1 - p s) ≤ k * x₀ s := by
          have h1 : 1 - p s ≤ 1 := by linarith
          calc
            k * x₀ s * (1 - p s) ≤ k * x₀ s * 1 :=
              mul_le_mul_of_nonneg_left h1 (mul_nonneg hk hx0s_nn)
            _ = k * x₀ s := mul_one _
        rw [quasispeciesVecField_def]; dsimp only; linarith)
    rw [mul_div_cancel_left₀ pBar hεp.ne'] at hpstep
    have hpτ_le : p τ ≤ pBar := (hbox_M_τ τ ⟨by linarith, le_rfl⟩).2
    by_contra hgt; push Not at hgt
    linarith [mul_pos (by linarith : 0 < p t - pBar) (Real.exp_pos (εp * (t - τ)))]
  have hbox_full : ∀ t ∈ Icc ((τ + M) - τ) (τ + M),
      0 ≤ x₀ t ∧ x₀ t ≤ x₀Bar ∧ 0 ≤ p t ∧ p t ≤ pBar := by
    intro t ht
    have ht_M : M ≤ t := by linarith [ht.1]
    obtain ⟨hxt_nn, _, _, hpt_nn⟩ := hbounds t (by linarith)
    by_cases ht_le : t ≤ τ
    · exact ⟨hxt_nn, (hbox_M_τ t ⟨ht_M, ht_le⟩).1, hpt_nn, (hbox_M_τ t ⟨ht_M, ht_le⟩).2⟩
    · push Not at ht_le
      exact ⟨hxt_nn, (hbox_τ_τM t ⟨ht_le.le, ht.2⟩).1, hpt_nn, (hbox_τ_τM t ⟨ht_le.le, ht.2⟩).2⟩
  exact quasispeciesDDE_subthreshold_exponential_extinction hr₀ hr₁ hμ0 hμ1 hγ0 hγ1 hk hε₀ hε₁ hεp
    hτ_pos hdde (by linarith) hpBar_lt0 hpBar_lt1 hx₀Bar_lt hbox_full
    (fun t ht ↦ hbounds t (by linarith))

end

end Papers.arxiv_2603_02036
