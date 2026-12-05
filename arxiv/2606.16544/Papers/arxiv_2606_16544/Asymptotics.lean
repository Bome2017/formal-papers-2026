module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yujin Guo, Yong Luo, Juncheng Wei,
   "Complete Classification and Nondegeneracy of $N$-Component Cubic Nonlinear Schrödinger
   System in ${\mathbb R}$", arXiv:2606.16544 (v1), https://arxiv.org/abs/2606.16544v1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Papers.arxiv_2606_16544.JostBasis

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Left/Right Exponential Asymptotics and Diagonal Left-Uniqueness for Hyperbolic ODEs

This module formalizes under standard Lean axioms the inhomogeneous leading exponential
asymptotics and coupled diagonal left-uniqueness results building on `JostBasis`:

1. Leading exponential asymptotics $y(x) = a e^{\eta x} + o(e^{\eta x})$ and
   $y'(x) = \eta a e^{\eta x} + o(e^{\eta x})$ as $x \to -\infty$ for $H^1(-\infty, R) \cap C^2$
   solutions of $y'' - \eta^2 y = q(x) y + h(x)$ with $q \in C \cap L^1$ and
   $h(x) = O(e^{(\eta + \sigma)x})$, with $a = 0 \implies y \equiv 0$ when $h \equiv 0$; plus
   whole-line homogeneous specializations at $-\infty$ and (by reflection $x \mapsto -x$) $+\infty$.
2. Left-uniqueness on a sufficiently far left half-line $(-\infty, R)$ for $N$-component solutions
   of $z_i'' - \eta_i^2 z_i = F_i(x)$ satisfying $z_i(x) = o(e^{\eta_i x})$ and a coupled
   weighted exponential bound on $|F_i(x)|$.

## Main declarations

* `Papers.arxiv_2606_16544.exists_left_asymptotic_of_l1_perturbed`: leading exponential
  asymptotics at $-\infty$ and homogeneous vanishing criterion on $(-\infty, R)$.
* `Papers.arxiv_2606_16544.exists_left_asymptotic_of_l1_homogeneous`,
  `Papers.arxiv_2606_16544.exists_left_asymptotic_univ_homogeneous`,
  `Papers.arxiv_2606_16544.exists_right_asymptotic_of_l1_perturbed`,
  `Papers.arxiv_2606_16544.exists_right_asymptotic_univ_homogeneous`: homogeneous and right-tail
  reflected exponential asymptotic expansions.
* `Papers.arxiv_2606_16544.exists_eq_zero_on_Iio_of_exp_bound`: left-uniqueness principle on
  $(-\infty, R)$ for coupled diagonal hyperbolic systems with super-exponentially damped source.

## Source correspondence

* `GLW-Classifycation-Nsystem-2026-06-14.tex`:
  * `\label{lem:L1-asymptotic}`: `Papers.arxiv_2606_16544.exists_left_asymptotic_of_l1_perturbed`,
    `Papers.arxiv_2606_16544.exists_left_asymptotic_univ_homogeneous`,
    `Papers.arxiv_2606_16544.exists_right_asymptotic_univ_homogeneous`.
  * `\label{lem:zero-left-principle}`:
    `Papers.arxiv_2606_16544.exists_eq_zero_on_Iio_of_exp_bound`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2606_16544

open Asymptotics Filter MeasureTheory Set TopologicalSpace
open scoped ContDiff ENNReal Topology

private lemma hasDerivAt_exp_const_mul (c x : ℝ) :
    HasDerivAt (fun t ↦ Real.exp (c * t)) (c * Real.exp (c * x)) x :=
  ((Real.hasDerivAt_exp (c * x)).scomp x ((hasDerivAt_id x).const_mul c)).congr_deriv (by simp)

private lemma exists_particular_solution {η R₀ R σ : ℝ} (hη : 0 < η) (hR₀ : R₀ < R)
    (hσ : 0 < σ) {q h φ ψ : ℝ → ℝ}
    (hq_cont : ContinuousOn q (Set.Iio R))
    (hh_cont : ContinuousOn h (Set.Iio R))
    (hφ_c2 : ContDiffOn ℝ 2 φ (Set.Iio R₀))
    (hψ_c2 : ContDiffOn ℝ 2 ψ (Set.Iio R₀))
    (hφ_ode : ∀ x ∈ Set.Iio R₀, iteratedDeriv 2 φ x = (η ^ 2 + q x) * φ x)
    (hψ_ode : ∀ x ∈ Set.Iio R₀, iteratedDeriv 2 ψ x = (η ^ 2 + q x) * ψ x)
    (hW : ∀ x ∈ Set.Iio R₀, φ x * deriv ψ x - deriv φ x * ψ x = -2 * η)
    (hφ_lim : Tendsto (fun x ↦ Real.exp (-η * x) * φ x) atBot (𝓝 1))
    (hdφ_lim : Tendsto (fun x ↦ Real.exp (-η * x) * deriv φ x) atBot (𝓝 η))
    (hψ_lim : Tendsto (fun x ↦ Real.exp (η * x) * ψ x) atBot (𝓝 1))
    (hdψ_lim : Tendsto (fun x ↦ Real.exp (η * x) * deriv ψ x) atBot (𝓝 (-η)))
    (hh_decay : h =O[atBot] fun x ↦ Real.exp ((η + σ) * x)) :
    ∃ R₃ < R₀, ∃ p : ℝ → ℝ,
      ContDiffOn ℝ 2 p (Set.Iio R₃) ∧
      (∀ x ∈ Set.Iio R₃, iteratedDeriv 2 p x = (η ^ 2 + q x) * p x + h x) ∧
      (p =o[atBot] fun x ↦ Real.exp (η * x)) ∧
      (deriv p =o[atBot] fun x ↦ Real.exp (η * x)) ∧
      (∀ x ∈ Set.Iio R₃, (1 / 2) * Real.exp (-η * x) ≤ ‖ψ x‖) ∧
      ((∀ x ∈ Set.Iio R, h x = 0) → ∀ x ∈ Set.Iio R₃, p x = 0) := by
  obtain ⟨Ch, hCh_ev⟩ := hh_decay.bound
  let Ch' : ℝ := max Ch 0
  have hφ_ev := (isBigO_and_isLittleO_of_tendsto_exp hφ_lim).1
  have hdφ_ev := (isBigO_and_isLittleO_of_tendsto_exp hdφ_lim).1
  have hψ_ev := (isBigO_and_isLittleO_of_tendsto_exp (γ := -η) (by simpa using hψ_lim)).1
  have hdψ_ev := (isBigO_and_isLittleO_of_tendsto_exp (γ := -η) (by simpa using hdψ_lim)).1
  have hψ_lo_ev : ∀ᶠ x in atBot, (1 / 2) * Real.exp (-η * x) ≤ ‖ψ x‖ := by
    filter_upwards [hψ_lim.eventually (Metric.ball_mem_nhds 1 (by norm_num : (0 : ℝ) < 1 / 2))]
      with x hx
    have hb : ‖Real.exp (η * x) * ψ x - 1‖ < 1 / 2 := by
      simpa [Real.dist_eq, Real.norm_eq_abs] using hx
    have h2 := norm_sub_norm_le 1 (Real.exp (η * x) * ψ x)
    rw [norm_one, norm_sub_rev, norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le] at h2
    have hc : Real.exp (-η * x) * Real.exp (η * x) = 1 := by rw [← Real.exp_add]; simp
    have hm := mul_le_mul_of_nonneg_left
      (show 1 / 2 ≤ Real.exp (η * x) * ‖ψ x‖ by linarith) (Real.exp_pos (-η * x)).le
    have hr : Real.exp (-η * x) * (Real.exp (η * x) * ‖ψ x‖) = ‖ψ x‖ := by
      rw [← mul_assoc, hc, one_mul]
    linarith
  obtain ⟨R₃, hR₃_all⟩ := eventually_atBot.mp <| (eventually_lt_atBot R₀).and <|
    hCh_ev.and <| hφ_ev.and <| hdφ_ev.and <| hψ_ev.and <| hdψ_ev.and hψ_lo_ev
  have hR₃_lt_R₀ : R₃ < R₀ := (hR₃_all R₃ le_rfl).1
  have hsub₀ : Set.Iic R₃ ⊆ Set.Iio R₀ := fun x hx ↦ lt_of_le_of_lt hx hR₃_lt_R₀
  have hsubR : Set.Iic R₃ ⊆ Set.Iio R := fun x hx ↦ (hsub₀ hx).trans hR₀
  let C₀ : ℝ := |(1 : ℝ)| + 1
  let C₁ : ℝ := |η| + 1
  let C₂ : ℝ := |-η| + 1
  have hh_bd : ∀ x ∈ Set.Iic R₃, ‖h x‖ ≤ Ch' * Real.exp ((η + σ) * x) := fun x hx ↦ by
    have h1 := (hR₃_all x hx).2.1
    rw [Real.norm_of_nonneg (Real.exp_pos _).le] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right (le_max_left Ch 0) (Real.exp_pos _).le)
  have hψh_cont : ContinuousOn (fun s ↦ ψ s * h s) (Set.Iic R₃) :=
    (hψ_c2.continuousOn.mono hsub₀).mul (hh_cont.mono hsubR)
  have hφh_cont : ContinuousOn (fun s ↦ φ s * h s) (Set.Iic R₃) :=
    (hφ_c2.continuousOn.mono hsub₀).mul (hh_cont.mono hsubR)
  obtain ⟨hI₁_int, hI₁_bd⟩ := integrableOn_and_norm_setIntegral_Iic_le_of_exp_bound
    (R₀ := R₃) (γ := σ) (M := C₀ * Ch') hσ hψh_cont fun s hs ↦ by
      rw [norm_mul]
      calc
        ‖ψ s‖ * ‖h s‖ ≤ (C₀ * Real.exp (-η * s)) * (Ch' * Real.exp ((η + σ) * s)) :=
          mul_le_mul (hR₃_all s hs).2.2.2.2.1 (hh_bd s hs) (norm_nonneg _)
            (mul_nonneg (by positivity) (Real.exp_pos _).le)
        _ = (C₀ * Ch') * Real.exp (σ * s) := by
            rw [show (C₀ * Real.exp (-η * s)) * (Ch' * Real.exp ((η + σ) * s)) =
              (C₀ * Ch') * (Real.exp (-η * s) * Real.exp ((η + σ) * s)) by ring, ← Real.exp_add]
            congr 2; ring
  obtain ⟨hI₂_int, hI₂_bd⟩ := integrableOn_and_norm_setIntegral_Iic_le_of_exp_bound
    (R₀ := R₃) (γ := 2 * η + σ) (M := C₀ * Ch') (by positivity) hφh_cont fun s hs ↦ by
      rw [norm_mul]
      calc
        ‖φ s‖ * ‖h s‖ ≤ (C₀ * Real.exp (η * s)) * (Ch' * Real.exp ((η + σ) * s)) :=
          mul_le_mul (hR₃_all s hs).2.2.1 (hh_bd s hs) (norm_nonneg _)
            (mul_nonneg (by positivity) (Real.exp_pos _).le)
        _ = (C₀ * Ch') * Real.exp ((2 * η + σ) * s) := by
            rw [show (C₀ * Real.exp (η * s)) * (Ch' * Real.exp ((η + σ) * s)) =
              (C₀ * Ch') * (Real.exp (η * s) * Real.exp ((η + σ) * s)) by ring, ← Real.exp_add]
            congr 2; ring
  let I₁ : ℝ → ℝ := fun x ↦ ∫ s in Set.Iic x, ψ s * h s
  let I₂ : ℝ → ℝ := fun x ↦ ∫ s in Set.Iic x, φ s * h s
  let p : ℝ → ℝ := fun x ↦ (1 / (2 * η)) * (φ x * I₁ x - ψ x * I₂ x)
  let p' : ℝ → ℝ := fun x ↦ (1 / (2 * η)) * (deriv φ x * I₁ x - deriv ψ x * I₂ x)
  let p'' : ℝ → ℝ := fun x ↦ (η ^ 2 + q x) * p x + h x
  have hI₁_deriv : ∀ x ∈ Set.Iio R₃, HasDerivAt I₁ (ψ x * h x) x :=
    fun x hx ↦ hasDerivAt_setIntegral_Iic hψh_cont hI₁_int hx
  have hI₂_deriv : ∀ x ∈ Set.Iio R₃, HasDerivAt I₂ (φ x * h x) x :=
    fun x hx ↦ hasDerivAt_setIntegral_Iic hφh_cont hI₂_int hx
  have hp_deriv : ∀ x ∈ Set.Iio R₃, HasDerivAt p (p' x) x := fun x hx ↦
    ((((hasDerivAt_deriv_of_contDiffOn_two_Iio hφ_c2 (hsub₀ hx.le)).1.mul (hI₁_deriv x hx)).sub
      ((hasDerivAt_deriv_of_contDiffOn_two_Iio hψ_c2 (hsub₀ hx.le)).1.mul
        (hI₂_deriv x hx))).const_mul (1 / (2 * η))).congr_deriv (by dsimp [p']; ring)
  have hp'_deriv : ∀ x ∈ Set.Iio R₃, HasDerivAt p' (p'' x) x := by
    intro x hx
    have hx₀ : x ∈ Set.Iio R₀ := hsub₀ hx.le
    obtain ⟨-, hdφ'⟩ := hasDerivAt_deriv_of_contDiffOn_two_Iio hφ_c2 hx₀
    obtain ⟨-, hdψ'⟩ := hasDerivAt_deriv_of_contDiffOn_two_Iio hψ_c2 hx₀
    rw [hφ_ode x hx₀] at hdφ'; rw [hψ_ode x hx₀] at hdψ'
    refine (((hdφ'.mul (hI₁_deriv x hx)).sub (hdψ'.mul (hI₂_deriv x hx))).const_mul
      (1 / (2 * η))).congr_deriv ?_
    have hw_eq : deriv φ x * ψ x - deriv ψ x * φ x = 2 * η := by linarith [hW x hx₀]
    dsimp [p'', p]
    calc
      1 / (2 * η) * ((η ^ 2 + q x) * φ x * I₁ x + deriv φ x * (ψ x * h x) -
          ((η ^ 2 + q x) * ψ x * I₂ x + deriv ψ x * (φ x * h x)))
        = (η ^ 2 + q x) * (1 / (2 * η) * (φ x * I₁ x - ψ x * I₂ x)) +
            (1 / (2 * η)) * (deriv φ x * ψ x - deriv ψ x * φ x) * h x := by ring
      _ = (η ^ 2 + q x) * (1 / (2 * η) * (φ x * I₁ x - ψ x * I₂ x)) + h x := by
            rw [hw_eq]; have := hη.ne'; field_simp
  have hp''_cont : ContinuousOn p'' (Set.Iio R₃) :=
    ((continuousOn_const.add (hq_cont.mono (Iio_subset_Iic_self.trans hsubR))).mul
      (fun x hx ↦ (hp_deriv x hx).continuousAt.continuousWithinAt)).add
      (hh_cont.mono (Iio_subset_Iic_self.trans hsubR))
  have hp_c2 : ContDiffOn ℝ 2 p (Set.Iio R₃) :=
    contDiffOn_two_of_hasDerivAt_on_Iio hp_deriv hp'_deriv hp''_cont
  have hCh'_nn : 0 ≤ Ch' := le_max_right Ch 0
  have hp_o : p =o[atBot] fun x ↦ Real.exp (η * x) := by
    refine isLittleO_exp_of_exp_add_pos_bound
      (M := (1 / (2 * η)) * (C₀ * (C₀ * Ch' / σ) + C₀ * (C₀ * Ch' / (2 * η + σ)))) hσ ?_
    filter_upwards [eventually_le_atBot R₃] with x hx
    change ‖(1 / (2 * η)) * (φ x * I₁ x - ψ x * I₂ x)‖ ≤ _
    rw [norm_mul, Real.norm_of_nonneg (by positivity)]
    have htri := norm_sub_le (φ x * I₁ x) (ψ x * I₂ x)
    rw [norm_mul, norm_mul] at htri
    have hb1 : ‖φ x‖ * ‖I₁ x‖ ≤ C₀ * (C₀ * Ch' / σ) * Real.exp ((η + σ) * x) := by
      calc
        ‖φ x‖ * ‖I₁ x‖ ≤ (C₀ * Real.exp (η * x)) * ((C₀ * Ch' / σ) * Real.exp (σ * x)) :=
          mul_le_mul (hR₃_all x hx).2.2.1 (hI₁_bd x hx) (norm_nonneg _)
            (mul_nonneg (by dsimp [C₀]; positivity) (Real.exp_pos _).le)
        _ = C₀ * (C₀ * Ch' / σ) * Real.exp ((η + σ) * x) := by
            rw [show (C₀ * Real.exp (η * x)) * ((C₀ * Ch' / σ) * Real.exp (σ * x)) =
              C₀ * (C₀ * Ch' / σ) * (Real.exp (η * x) * Real.exp (σ * x)) by ring, ← Real.exp_add]
            congr 2; ring
    have hb2 : ‖ψ x‖ * ‖I₂ x‖ ≤ C₀ * (C₀ * Ch' / (2 * η + σ)) * Real.exp ((η + σ) * x) := by
      calc
        ‖ψ x‖ * ‖I₂ x‖ ≤ (C₀ * Real.exp (-η * x)) *
            ((C₀ * Ch' / (2 * η + σ)) * Real.exp ((2 * η + σ) * x)) :=
          mul_le_mul (hR₃_all x hx).2.2.2.2.1 (hI₂_bd x hx) (norm_nonneg _)
            (mul_nonneg (by dsimp [C₀]; positivity) (Real.exp_pos _).le)
        _ = C₀ * (C₀ * Ch' / (2 * η + σ)) * Real.exp ((η + σ) * x) := by
            rw [show (C₀ * Real.exp (-η * x)) *
                ((C₀ * Ch' / (2 * η + σ)) * Real.exp ((2 * η + σ) * x)) =
              C₀ * (C₀ * Ch' / (2 * η + σ)) *
                (Real.exp (-η * x) * Real.exp ((2 * η + σ) * x)) by ring, ← Real.exp_add]
            congr 2; ring
    calc
      (1 / (2 * η)) * ‖φ x * I₁ x - ψ x * I₂ x‖
        ≤ (1 / (2 * η)) * (C₀ * (C₀ * Ch' / σ) * Real.exp ((η + σ) * x) +
            C₀ * (C₀ * Ch' / (2 * η + σ)) * Real.exp ((η + σ) * x)) := by gcongr; linarith
      _ = _ := by ring
  have hdp_o : deriv p =o[atBot] fun x ↦ Real.exp (η * x) := by
    refine isLittleO_exp_of_exp_add_pos_bound
      (M := (1 / (2 * η)) * (C₁ * (C₀ * Ch' / σ) + C₂ * (C₀ * Ch' / (2 * η + σ)))) hσ ?_
    filter_upwards [eventually_lt_atBot R₃] with x hx
    rw [(hp_deriv x hx).deriv]
    change ‖(1 / (2 * η)) * (deriv φ x * I₁ x - deriv ψ x * I₂ x)‖ ≤ _
    rw [norm_mul, Real.norm_of_nonneg (by positivity)]
    have htri := norm_sub_le (deriv φ x * I₁ x) (deriv ψ x * I₂ x)
    rw [norm_mul, norm_mul] at htri
    have hb1 : ‖deriv φ x‖ * ‖I₁ x‖ ≤ C₁ * (C₀ * Ch' / σ) * Real.exp ((η + σ) * x) := by
      calc
        ‖deriv φ x‖ * ‖I₁ x‖ ≤ (C₁ * Real.exp (η * x)) * ((C₀ * Ch' / σ) * Real.exp (σ * x)) :=
          mul_le_mul (hR₃_all x hx.le).2.2.2.1 (hI₁_bd x hx.le) (norm_nonneg _)
            (mul_nonneg (by dsimp [C₁]; positivity) (Real.exp_pos _).le)
        _ = C₁ * (C₀ * Ch' / σ) * Real.exp ((η + σ) * x) := by
            rw [show (C₁ * Real.exp (η * x)) * ((C₀ * Ch' / σ) * Real.exp (σ * x)) =
              C₁ * (C₀ * Ch' / σ) * (Real.exp (η * x) * Real.exp (σ * x)) by ring, ← Real.exp_add]
            congr 2; ring
    have hb2 : ‖deriv ψ x‖ * ‖I₂ x‖ ≤ C₂ * (C₀ * Ch' / (2 * η + σ)) * Real.exp ((η + σ) * x) := by
      calc
        ‖deriv ψ x‖ * ‖I₂ x‖ ≤ (C₂ * Real.exp (-η * x)) *
            ((C₀ * Ch' / (2 * η + σ)) * Real.exp ((2 * η + σ) * x)) :=
          mul_le_mul (hR₃_all x hx.le).2.2.2.2.2.1 (hI₂_bd x hx.le) (norm_nonneg _)
            (mul_nonneg (by dsimp [C₂]; positivity) (Real.exp_pos _).le)
        _ = C₂ * (C₀ * Ch' / (2 * η + σ)) * Real.exp ((η + σ) * x) := by
            rw [show (C₂ * Real.exp (-η * x)) *
                ((C₀ * Ch' / (2 * η + σ)) * Real.exp ((2 * η + σ) * x)) =
              C₂ * (C₀ * Ch' / (2 * η + σ)) *
                (Real.exp (-η * x) * Real.exp ((2 * η + σ) * x)) by ring, ← Real.exp_add]
            congr 2; ring
    calc
      (1 / (2 * η)) * ‖deriv φ x * I₁ x - deriv ψ x * I₂ x‖
        ≤ (1 / (2 * η)) * (C₁ * (C₀ * Ch' / σ) * Real.exp ((η + σ) * x) +
            C₂ * (C₀ * Ch' / (2 * η + σ)) * Real.exp ((η + σ) * x)) := by gcongr; linarith
      _ = _ := by ring
  refine ⟨R₃, hR₃_lt_R₀, p, hp_c2,
    fun x hx ↦ iteratedDeriv_two_eq_of_hasDerivAt_on_Iio hp_deriv hx (hp'_deriv x hx),
    hp_o, hdp_o, fun x hx ↦ (hR₃_all x hx.le).2.2.2.2.2.2, ?_⟩
  intro hh_zero x hx
  have hI₁_zero : I₁ x = 0 := by
    dsimp [I₁]
    rw [setIntegral_congr_fun measurableSet_Iic (g := fun _ ↦ (0 : ℝ))
      (fun s hs ↦ by rw [hh_zero s (hsubR (hs.trans hx.le)), mul_zero])]
    simp
  have hI₂_zero : I₂ x = 0 := by
    dsimp [I₂]
    rw [setIntegral_congr_fun measurableSet_Iic (g := fun _ ↦ (0 : ℝ))
      (fun s hs ↦ by rw [hh_zero s (hsubR (hs.trans hx.le)), mul_zero])]
    simp
  dsimp [p]; rw [hI₁_zero, hI₂_zero]; ring

/-- **Leading exponential asymptotics at $-\infty$ for $L^1$-perturbed hyperbolic ODEs**: if
$\eta > 0$, $q \in C(-\infty, R) \cap L^1(-\infty, R)$, $h \in C(-\infty, R)$ satisfies
$h(x) = O(e^{(\eta + \sigma)x})$ as $x \to -\infty$ for some $\sigma > 0$, and
$y \in H^1(-\infty, R) \cap C^2(-\infty, R)$ solves $y'' - \eta^2 y = q(x) y + h(x)$ on
$(-\infty, R)$, then there exists $a \in \mathbb{R}$ such that $y(x) = a e^{\eta x} + o(e^{\eta x})$
and $y'(x) = \eta a e^{\eta x} + o(e^{\eta x})$ as $x \to -\infty$. Moreover, in the homogeneous
case $h \equiv 0$, $a = 0$ implies $y \equiv 0$ on $(-\infty, R)$. -/
theorem exists_left_asymptotic_of_l1_perturbed {η R : ℝ} (hη : 0 < η)
    {q h y : ℝ → ℝ}
    (hq_cont : ContinuousOn q (Set.Iio R))
    (hq_int : IntegrableOn q (Set.Iio R) volume)
    (hh_cont : ContinuousOn h (Set.Iio R))
    (hy_h1 : MemH1Left R y)
    (hy_c2 : ContDiffOn ℝ 2 y (Set.Iio R))
    (hode : ∀ x ∈ Set.Iio R, iteratedDeriv 2 y x - η ^ 2 * y x = q x * y x + h x)
    {σ : ℝ} (hσ : 0 < σ)
    (hh_decay : h =O[Filter.atBot] fun x ↦ Real.exp ((η + σ) * x)) :
    ∃ a : ℝ,
      ((fun x ↦ y x - a * Real.exp (η * x)) =o[Filter.atBot] fun x ↦ Real.exp (η * x)) ∧
      ((fun x ↦ deriv y x - η * a * Real.exp (η * x)) =o[Filter.atBot]
        fun x ↦ Real.exp (η * x)) ∧
      ((∀ x ∈ Set.Iio R, h x = 0) → a = 0 → ∀ x ∈ Set.Iio R, y x = 0) := by
  obtain ⟨R₀, hR₀_lt_R, φ, ψ, hφ_c2, hψ_c2, hφ_ode, hψ_ode, hW,
      hφ_lim, hdφ_lim, hψ_lim, hdψ_lim⟩ :=
    exists_fundamental_pair hη hq_cont hq_int
  obtain ⟨R₃, hR₃_lt_R₀, p, hp_c2, hp_ode, hp_o, hdp_o, hψ_lo, hp_hom⟩ :=
    exists_particular_solution hη hR₀_lt_R hσ hq_cont hh_cont hφ_c2 hψ_c2
      hφ_ode hψ_ode hW hφ_lim hdφ_lim hψ_lim hdψ_lim hh_decay
  obtain ⟨hφ_bd_ev, hφ_o⟩ := isBigO_and_isLittleO_of_tendsto_exp hφ_lim
  simp_rw [one_mul] at hφ_o
  obtain ⟨-, hdφ_o⟩ := isBigO_and_isLittleO_of_tendsto_exp hdφ_lim
  have hR₃_lt_R : R₃ < R := hR₃_lt_R₀.trans hR₀_lt_R
  have hsub₀ : Set.Iio R₃ ⊆ Set.Iio R₀ := Iio_subset_Iio hR₃_lt_R₀.le
  have hsubR : Set.Iio R₃ ⊆ Set.Iio R := Iio_subset_Iio hR₃_lt_R.le
  let w : ℝ → ℝ := fun x ↦ y x - p x
  have hw_c2 : ContDiffOn ℝ 2 w (Set.Iio R₃) := (hy_c2.mono hsubR).sub hp_c2
  have hw_ode : ∀ x ∈ Set.Iio R₃, iteratedDeriv 2 w x = (η ^ 2 + q x) * w x := by
    intro x hx
    obtain ⟨-, hdy'⟩ := hasDerivAt_deriv_of_contDiffOn_two_Iio hy_c2 (hsubR hx)
    obtain ⟨-, hdp'⟩ := hasDerivAt_deriv_of_contDiffOn_two_Iio hp_c2 hx
    have hdw : ∀ t ∈ Set.Iio R₃, HasDerivAt w (deriv y t - deriv p t) t := fun t ht ↦
      (hasDerivAt_deriv_of_contDiffOn_two_Iio hy_c2 (hsubR ht)).1.sub
        (hasDerivAt_deriv_of_contDiffOn_two_Iio hp_c2 ht).1
    rw [iteratedDeriv_two_eq_of_hasDerivAt_on_Iio
      (f'' := fun t ↦ iteratedDeriv 2 y t - iteratedDeriv 2 p t) hdw hx (hdy'.sub hdp'),
      hp_ode x hx]
    dsimp [w]; linarith [hode x (hsubR hx)]
  let x₀ : ℝ := R₃ - 1
  have hx₀ : x₀ ∈ Set.Iio R₃ := by change R₃ - 1 < R₃; linarith
  let c₁ : ℝ := w x₀ * deriv ψ x₀ - deriv w x₀ * ψ x₀
  let c₂ : ℝ := φ x₀ * deriv w x₀ - deriv φ x₀ * w x₀
  let α : ℝ := -c₁ / (2 * η)
  let β : ℝ := -c₂ / (2 * η)
  have hw_decomp : ∀ x ∈ Set.Iio R₃, w x = α * φ x + β * ψ x := by
    intro x hx
    have hc₁ := wronskian_const_on_Iio hw_c2 (hψ_c2.mono hsub₀) hw_ode
      (fun t ht ↦ hψ_ode t (hsub₀ ht)) hx hx₀
    have hc₂ := wronskian_const_on_Iio (hφ_c2.mono hsub₀) hw_c2
      (fun t ht ↦ hφ_ode t (hsub₀ ht)) hw_ode hx hx₀
    have halg : c₁ * φ x + c₂ * ψ x = (φ x * deriv ψ x - deriv φ x * ψ x) * w x := by
      dsimp [c₁, c₂]; rw [← hc₁, ← hc₂]; ring
    rw [hW x (hsub₀ hx)] at halg
    dsimp [α, β]; have := hη.ne'; field_simp; linarith
  have hβ_zero : β = 0 := by
    by_contra hβ_ne
    let Mα : ℝ := |α| * (|(1 : ℝ)| + 1) + 1
    obtain ⟨R₄, hR₄_lt_R₃, hφ_p_bd⟩ :
        ∃ R₄ < R₃, ∀ x ∈ Set.Iio R₄, ‖α * φ x + p x‖ ≤ Mα * Real.exp (η * x) := by
      rcases eventually_atBot.mp ((eventually_lt_atBot R₃).and ((hp_o.def one_pos).and hφ_bd_ev))
        with ⟨B, hB⟩
      refine ⟨B, (hB B le_rfl).1, fun x hx ↦ ?_⟩
      have hpx := (hB x hx.le).2.1
      rw [one_mul, Real.norm_of_nonneg (Real.exp_pos _).le] at hpx
      have hφn := (hB x hx.le).2.2
      have htri := norm_add_le (α * φ x) (p x)
      rw [norm_mul, Real.norm_eq_abs] at htri
      calc
        ‖α * φ x + p x‖ ≤ |α| * ((|(1 : ℝ)| + 1) * Real.exp (η * x)) + Real.exp (η * x) :=
          htri.trans (add_le_add (mul_le_mul_of_nonneg_left hφn (abs_nonneg α)) hpx)
        _ = Mα * Real.exp (η * x) := by dsimp [Mα]; ring
    have hy_l2 : MemLp y 2 (volume.restrict (Set.Iio R₄)) :=
      (memLp_of_memH1Left hy_h1).mono_measure
        (Measure.restrict_mono (Iio_subset_Iio (hR₄_lt_R₃.trans hR₃_lt_R).le) le_rfl)
    have hrem_l2 : MemLp (fun x ↦ α * φ x + p x) 2 (volume.restrict (Set.Iio R₄)) := by
      refine ((memLp_two_exp_pos_Iio hη).const_mul Mα).mono'
        ((((continuousOn_const.mul (hφ_c2.continuousOn.mono hsub₀)).add hp_c2.continuousOn).mono
          (Iio_subset_Iio hR₄_lt_R₃.le)).aestronglyMeasurable measurableSet_Iio) ?_
      rw [ae_restrict_iff' measurableSet_Iio]; exact Eventually.of_forall hφ_p_bd
    have hβψ_l2 : MemLp (fun x ↦ β * ψ x) 2 (volume.restrict (Set.Iio R₄)) := by
      refine (hy_l2.sub hrem_l2).ae_eq ?_
      rw [EventuallyEq, ae_restrict_iff' measurableSet_Iio]
      refine Eventually.of_forall fun x hx ↦ ?_
      have hwx := hw_decomp x (hx.trans hR₄_lt_R₃)
      dsimp [w] at hwx; simp only [Pi.sub_apply]; linarith
    refine not_memLp_exp_neg_Iio (R₀ := R₄) hη ?_
    refine ((hβψ_l2.norm).const_mul (2 / |β|)).mono'
      (Real.continuous_exp.comp (continuous_const.mul continuous_id)).aestronglyMeasurable ?_
    rw [ae_restrict_iff' measurableSet_Iio]
    refine Eventually.of_forall fun x hx ↦ ?_
    have hlo := hψ_lo x (hx.trans hR₄_lt_R₃)
    have hβ_abs : |β| ≠ 0 := abs_ne_zero.mpr hβ_ne
    rw [Real.norm_of_nonneg (Real.exp_pos _).le, norm_mul, Real.norm_eq_abs]
    calc
      Real.exp (-η * x) = (2 / |β|) * (|β| * ((1 / 2) * Real.exp (-η * x))) := by field_simp
      _ ≤ (2 / |β|) * (|β| * ‖ψ x‖) := by gcongr
  have hy_eq : ∀ x ∈ Set.Iio R₃, y x = α * φ x + p x := fun x hx ↦ by
    have hwx := hw_decomp x hx; rw [hβ_zero, zero_mul, add_zero] at hwx; dsimp [w] at hwx; linarith
  refine ⟨α, ?_, ?_, ?_⟩
  · refine ((hφ_o.const_mul_left α).add hp_o).congr' ?_ EventuallyEq.rfl
    filter_upwards [eventually_lt_atBot R₃] with x hx; rw [hy_eq x hx]; ring
  · refine ((hdφ_o.const_mul_left α).add hdp_o).congr' ?_ EventuallyEq.rfl
    filter_upwards [eventually_lt_atBot R₃] with x hx
    have hev : y =ᶠ[𝓝 x] fun t ↦ α * φ t + p t := by
      filter_upwards [Iio_mem_nhds hx] with t ht; exact hy_eq t ht
    have hd_sum : HasDerivAt (fun t ↦ α * φ t + p t) (α * deriv φ x + deriv p x) x :=
      ((hasDerivAt_deriv_of_contDiffOn_two_Iio hφ_c2 (hsub₀ hx)).1.const_mul α).add
        (hasDerivAt_deriv_of_contDiffOn_two_Iio hp_c2 hx).1
    rw [hev.deriv_eq, hd_sum.deriv]; ring
  · intro hh_zero hα_zero
    exact eq_zero_on_Iio_of_eq_zero_on_Iio_left (R₀ := R₃) (Q := fun x ↦ η ^ 2 + q x)
      (continuousOn_const.add hq_cont) hy_c2
      (fun x hx ↦ by have := hode x hx; rw [hh_zero x hx, add_zero] at this; linarith)
      (fun x hx ↦ by rw [hy_eq x hx, hα_zero, zero_mul, zero_add, hp_hom hh_zero x hx])

/-- Homogeneous specialization at $-\infty$: any $H^1(-\infty, R) \cap C^2(-\infty, R)$ solution
of $y'' - \eta^2 y = q(x) y$ with $q \in C(-\infty, R) \cap L^1(-\infty, R)$ admits a unique
leading coefficient $a \in \mathbb{R}$ with $y(x) = a e^{\eta x} + o(e^{\eta x})$ and
$y'(x) = \eta a e^{\eta x} + o(e^{\eta x})$ as $x \to -\infty$, and $a = 0$ forces $y \equiv 0$
on $(-\infty, R)$. -/
theorem exists_left_asymptotic_of_l1_homogeneous {η R : ℝ} (hη : 0 < η)
    {q y : ℝ → ℝ}
    (hq_cont : ContinuousOn q (Set.Iio R))
    (hq_int : IntegrableOn q (Set.Iio R) volume)
    (hy_h1 : MemH1Left R y)
    (hy_c2 : ContDiffOn ℝ 2 y (Set.Iio R))
    (hode : ∀ x ∈ Set.Iio R, iteratedDeriv 2 y x - η ^ 2 * y x = q x * y x) :
    ∃ a : ℝ,
      ((fun x ↦ y x - a * Real.exp (η * x)) =o[Filter.atBot] fun x ↦ Real.exp (η * x)) ∧
      ((fun x ↦ deriv y x - η * a * Real.exp (η * x)) =o[Filter.atBot]
        fun x ↦ Real.exp (η * x)) ∧
      (a = 0 → ∀ x ∈ Set.Iio R, y x = 0) := by
  obtain ⟨a, hy_o, hdy_o, hzero⟩ := exists_left_asymptotic_of_l1_perturbed hη hq_cont hq_int
    continuousOn_const hy_h1 hy_c2 (fun x hx ↦ by rw [add_zero]; exact hode x hx) one_pos
    (isBigO_zero _ _)
  exact ⟨a, hy_o, hdy_o, hzero fun _ _ ↦ rfl⟩

/-- Whole-line homogeneous specialization at $-\infty$: if
$q \in C(\mathbb{R}) \cap L^1(\mathbb{R})$ and $y \in C^2(\mathbb{R})$ with
$y, y' \in L^2(\mathbb{R})$ solves $y'' - \eta^2 y = q(x) y$ on $\mathbb{R}$, then
$y(x) = a^- e^{\eta x} + o(e^{\eta x})$ and
$y'(x) = \eta a^- e^{\eta x} + o(e^{\eta x})$ as $x \to -\infty$, with $a^- = 0 \implies y = 0$
everywhere on $\mathbb{R}$. -/
theorem exists_left_asymptotic_univ_homogeneous {η : ℝ} (hη : 0 < η)
    {q y : ℝ → ℝ}
    (hq_cont : Continuous q) (hq_int : Integrable q volume)
    (hy_c2 : ContDiff ℝ 2 y)
    (hy_l2 : MemLp y 2 volume) (hdy_l2 : MemLp (deriv y) 2 volume)
    (hode : ∀ x : ℝ, iteratedDeriv 2 y x - η ^ 2 * y x = q x * y x) :
    ∃ a : ℝ,
      ((fun x ↦ y x - a * Real.exp (η * x)) =o[Filter.atBot] fun x ↦ Real.exp (η * x)) ∧
      ((fun x ↦ deriv y x - η * a * Real.exp (η * x)) =o[Filter.atBot]
        fun x ↦ Real.exp (η * x)) ∧
      (a = 0 → ∀ x : ℝ, y x = 0) := by
  have hy_c1 : ContDiff ℝ 1 y := hy_c2.of_le (by norm_num)
  obtain ⟨a, hy_o, hdy_o, -⟩ := exists_left_asymptotic_of_l1_homogeneous (R := 0) hη
    hq_cont.continuousOn hq_int.integrableOn (memH1Left_of_memLp_univ hy_c1 hy_l2 hdy_l2 0)
    hy_c2.contDiffOn (fun x _ ↦ hode x)
  refine ⟨a, hy_o, hdy_o, fun ha x ↦ ?_⟩
  obtain ⟨a', hy_o', -, hzero'⟩ := exists_left_asymptotic_of_l1_homogeneous (R := x + 1) hη
    hq_cont.continuousOn hq_int.integrableOn (memH1Left_of_memLp_univ hy_c1 hy_l2 hdy_l2 (x + 1))
    hy_c2.contDiffOn (fun t _ ↦ hode t)
  have h1 : (fun t ↦ y t - a' * Real.exp (η * t)) =o[atBot] fun t ↦ Real.exp (η * t) := hy_o'
  have h2 : (fun t ↦ y t - a * Real.exp (η * t)) =o[atBot] fun t ↦ Real.exp (η * t) := hy_o
  exact hzero' ((left_asymptotic_coeff_unique h1 h2).trans ha) x (by norm_num)

/-- **Leading exponential asymptotics at $+\infty$ for $L^1$-perturbed hyperbolic ODEs** (via
spatial reflection $x \mapsto -x$): if $\eta > 0$, $q \in C(R, \infty) \cap L^1(R, \infty)$,
$h \in C(R, \infty)$ satisfies $h(x) = O(e^{-(\eta + \sigma)x})$ as $x \to +\infty$ for some
$\sigma > 0$, and $y \in H^1(R, \infty) \cap C^2(R, \infty)$ solves
$y'' - \eta^2 y = q(x) y + h(x)$ on $(R, \infty)$, then there exists $a^+ \in \mathbb{R}$ such that
$y(x) = a^+ e^{-\eta x} + o(e^{-\eta x})$ and $y'(x) = -\eta a^+ e^{-\eta x} + o(e^{-\eta x})$ as
$x \to +\infty$, with $a^+ = 0 \implies y \equiv 0$ on $(R, \infty)$ when $h \equiv 0$. -/
theorem exists_right_asymptotic_of_l1_perturbed {η R : ℝ} (hη : 0 < η)
    {q h y : ℝ → ℝ}
    (hq_cont : ContinuousOn q (Set.Ioi R))
    (hq_int : IntegrableOn q (Set.Ioi R) volume)
    (hh_cont : ContinuousOn h (Set.Ioi R))
    (hy_h1 : MemH1Right R y)
    (hy_c2 : ContDiffOn ℝ 2 y (Set.Ioi R))
    (hode : ∀ x ∈ Set.Ioi R, iteratedDeriv 2 y x - η ^ 2 * y x = q x * y x + h x)
    {σ : ℝ} (hσ : 0 < σ)
    (hh_decay : h =O[Filter.atTop] fun x ↦ Real.exp (-((η + σ) * x))) :
    ∃ a : ℝ,
      ((fun x ↦ y x - a * Real.exp (-η * x)) =o[Filter.atTop] fun x ↦ Real.exp (-η * x)) ∧
      ((fun x ↦ deriv y x + η * a * Real.exp (-η * x)) =o[Filter.atTop]
        fun x ↦ Real.exp (-η * x)) ∧
      ((∀ x ∈ Set.Ioi R, h x = 0) → a = 0 → ∀ x ∈ Set.Ioi R, y x = 0) := by
  let qm : ℝ → ℝ := fun x ↦ q (-x)
  let hm : ℝ → ℝ := fun x ↦ h (-x)
  let ym : ℝ → ℝ := fun x ↦ y (-x)
  have hmaps : MapsTo Neg.neg (Set.Iio (-R)) (Set.Ioi R) := fun x hx ↦ lt_neg.mp hx
  have hqm_cont : ContinuousOn qm (Set.Iio (-R)) := hq_cont.comp continuous_neg.continuousOn hmaps
  have hhm_cont : ContinuousOn hm (Set.Iio (-R)) := hh_cont.comp continuous_neg.continuousOn hmaps
  have hym_c2 : ContDiffOn ℝ 2 ym (Set.Iio (-R)) :=
    hy_c2.comp contDiff_neg.contDiffOn (fun x hx ↦ hmaps hx)
  have hpre : Neg.neg ⁻¹' Set.Ioi R = Set.Iio (-R) := by ext x; simp
  have hqm_int : IntegrableOn qm (Set.Iio (-R)) volume := by
    rw [← hpre]
    exact ((Measure.measurePreserving_neg (volume : Measure ℝ)).integrableOn_comp_preimage
      (Homeomorph.neg ℝ).measurableEmbedding).mpr hq_int
  have hym_deriv : ∀ x ∈ Set.Iio (-R), HasDerivAt ym (-deriv y (-x)) x := by
    intro x hx
    have hneg_x : -x ∈ Set.Ioi R := hmaps hx
    have hy_diff : DifferentiableAt ℝ y (-x) :=
      (((hy_c2 (-x) hneg_x).contDiffAt (Ioi_mem_nhds hneg_x)).of_le (by norm_num)).differentiableAt
        one_ne_zero
    exact (hy_diff.hasDerivAt.scomp x (hasDerivAt_neg x)).congr_deriv (by ring)
  have hym_ode : ∀ x ∈ Set.Iio (-R), iteratedDeriv 2 ym x - η ^ 2 * ym x = qm x * ym x + hm x := by
    intro x hx
    have hneg_x : -x ∈ Set.Ioi R := hmaps hx
    have hc1_dy : ContDiffOn ℝ 1 (deriv y) (Set.Ioi R) :=
      ((contDiffOn_succ_iff_deriv_of_isOpen (n := 1) isOpen_Ioi).mp hy_c2).2.2
    have hdy_diff : DifferentiableAt ℝ (deriv y) (-x) :=
      ((hc1_dy (-x) hneg_x).contDiffAt (Ioi_mem_nhds hneg_x)).differentiableAt one_ne_zero
    have hd2 : HasDerivAt (fun t ↦ -deriv y (-t)) (iteratedDeriv 2 y (-x)) x := by
      have h2 : deriv (deriv y) (-x) = iteratedDeriv 2 y (-x) := by
        rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one]
      exact ((hdy_diff.hasDerivAt.scomp x (hasDerivAt_neg x)).neg).congr_deriv (by rw [← h2]; ring)
    rw [iteratedDeriv_two_eq_of_hasDerivAt_on_Iio (f'' := fun t ↦ iteratedDeriv 2 y (-t))
      hym_deriv hx hd2]
    exact hode (-x) hneg_x
  have hym_h1 : MemH1Left (-R) ym := by
    obtain ⟨hy2, hdy2⟩ := (memH1Right_iff_memLp_of_contDiffOn (hy_c2.of_le (by norm_num))).mp hy_h1
    refine (memH1Left_iff_memLp_of_contDiffOn (hym_c2.of_le (by norm_num))).mpr ⟨?_, ?_⟩
    · have hy_sq := (memLp_two_iff_integrable_sq_norm hy2.aestronglyMeasurable).mp hy2
      have hym_sq : IntegrableOn (fun x ↦ ‖ym x‖ ^ 2) (Set.Iio (-R)) volume := by
        rw [← hpre]
        exact ((Measure.measurePreserving_neg (volume : Measure ℝ)).integrableOn_comp_preimage
          (Homeomorph.neg ℝ).measurableEmbedding).mpr hy_sq
      exact (memLp_two_iff_integrable_sq_norm
        (hym_c2.continuousOn.aestronglyMeasurable measurableSet_Iio)).mpr hym_sq
    · have hdy_sq := (memLp_two_iff_integrable_sq_norm hdy2.aestronglyMeasurable).mp hdy2
      have hdym_sq : IntegrableOn (fun x ↦ ‖-deriv y (-x)‖ ^ 2) (Set.Iio (-R)) volume := by
        have hcomp : IntegrableOn (fun x ↦ ‖deriv y (-x)‖ ^ 2) (Set.Iio (-R)) volume := by
          rw [← hpre]
          exact ((Measure.measurePreserving_neg (volume : Measure ℝ)).integrableOn_comp_preimage
            (Homeomorph.neg ℝ).measurableEmbedding).mpr hdy_sq
        exact hcomp.congr_fun (fun x _ ↦ by simp) measurableSet_Iio
      have hdym_cont : ContinuousOn (deriv ym) (Set.Iio (-R)) :=
        (((contDiffOn_succ_iff_deriv_of_isOpen (n := 1) isOpen_Iio).mp hym_c2).2.2).continuousOn
      have hdym_meas : AEStronglyMeasurable (deriv ym) (volume.restrict (Set.Iio (-R))) :=
        hdym_cont.aestronglyMeasurable measurableSet_Iio
      exact (memLp_two_iff_integrable_sq_norm hdym_meas).mpr
        (hdym_sq.congr_fun (fun x hx ↦ by rw [(hym_deriv x hx).deriv]) measurableSet_Iio)
  have hhm_decay : hm =O[atBot] fun x ↦ Real.exp ((η + σ) * x) := by
    refine (hh_decay.comp_tendsto tendsto_neg_atBot_atTop).congr' EventuallyEq.rfl
      (Eventually.of_forall fun x ↦ ?_)
    dsimp; congr 1; ring
  obtain ⟨a, hym_o, hdym_o, hm_zero⟩ := exists_left_asymptotic_of_l1_perturbed hη
    hqm_cont hqm_int hhm_cont hym_h1 hym_c2 hym_ode hσ hhm_decay
  refine ⟨a, ?_, ?_, ?_⟩
  · refine (hym_o.comp_tendsto tendsto_neg_atTop_atBot).congr'
      (Eventually.of_forall fun x ↦ ?_) (Eventually.of_forall fun x ↦ ?_)
    · change y (- -x) - a * Real.exp (η * -x) = y x - a * Real.exp (-η * x)
      rw [neg_neg, show η * -x = -η * x by ring]
    · change Real.exp (η * -x) = Real.exp (-η * x)
      congr 1; ring
  · have hneg := (hdym_o.comp_tendsto tendsto_neg_atTop_atBot).neg_left
    refine hneg.congr' ?_ (Eventually.of_forall fun x ↦ by
      change Real.exp (η * -x) = Real.exp (-η * x); congr 1; ring)
    filter_upwards [eventually_gt_atTop R] with x hx
    have hmx : -x ∈ Set.Iio (-R) := neg_lt_neg hx
    change -(deriv ym (-x) - η * a * Real.exp (η * -x)) = deriv y x + η * a * Real.exp (-η * x)
    rw [(hym_deriv (-x) hmx).deriv, neg_neg, show η * -x = -η * x by ring]
    ring
  · intro hh_zero ha x hx
    have hmx : -x ∈ Set.Iio (-R) := neg_lt_neg hx
    simpa [ym] using hm_zero (fun t ht ↦ hh_zero (-t) (hmaps ht)) ha (-x) hmx

/-- Whole-line homogeneous specialization at $+\infty$: if
$q \in C(\mathbb{R}) \cap L^1(\mathbb{R})$ and $y \in C^2(\mathbb{R})$ with
$y, y' \in L^2(\mathbb{R})$ solves $y'' - \eta^2 y = q(x) y$ on $\mathbb{R}$, then
$y(x) = a^+ e^{-\eta x} + o(e^{-\eta x})$ and
$y'(x) = -\eta a^+ e^{-\eta x} + o(e^{-\eta x})$ as $x \to +\infty$, with $a^+ = 0 \implies y = 0$
everywhere on $\mathbb{R}$. -/
theorem exists_right_asymptotic_univ_homogeneous {η : ℝ} (hη : 0 < η)
    {q y : ℝ → ℝ}
    (hq_cont : Continuous q) (hq_int : Integrable q volume)
    (hy_c2 : ContDiff ℝ 2 y)
    (hy_l2 : MemLp y 2 volume) (hdy_l2 : MemLp (deriv y) 2 volume)
    (hode : ∀ x : ℝ, iteratedDeriv 2 y x - η ^ 2 * y x = q x * y x) :
    ∃ a : ℝ,
      ((fun x ↦ y x - a * Real.exp (-η * x)) =o[Filter.atTop] fun x ↦ Real.exp (-η * x)) ∧
      ((fun x ↦ deriv y x + η * a * Real.exp (-η * x)) =o[Filter.atTop]
        fun x ↦ Real.exp (-η * x)) ∧
      (a = 0 → ∀ x : ℝ, y x = 0) := by
  have hy_c1 : ContDiff ℝ 1 y := hy_c2.of_le (by norm_num)
  obtain ⟨a, hy_o, hdy_o, -⟩ := exists_right_asymptotic_of_l1_perturbed (R := 0) hη
    hq_cont.continuousOn hq_int.integrableOn continuousOn_const
    (memH1Right_of_memLp_univ hy_c1 hy_l2 hdy_l2 0) hy_c2.contDiffOn
    (fun x _ ↦ by rw [add_zero]; exact hode x) one_pos (isBigO_zero _ _)
  refine ⟨a, hy_o, hdy_o, fun ha x ↦ ?_⟩
  obtain ⟨a', hy_o', -, hzero'⟩ := exists_right_asymptotic_of_l1_perturbed (R := x - 1) hη
    hq_cont.continuousOn hq_int.integrableOn continuousOn_const
    (memH1Right_of_memLp_univ hy_c1 hy_l2 hdy_l2 (x - 1)) hy_c2.contDiffOn
    (fun t _ ↦ by rw [add_zero]; exact hode t) one_pos (isBigO_zero _ _)
  have h1 : (fun t ↦ y (-t) - a' * Real.exp (η * t)) =o[atBot] fun t ↦ Real.exp (η * t) := by
    refine (hy_o'.comp_tendsto tendsto_neg_atBot_atTop).congr'
      (Eventually.of_forall fun t ↦ by
        change y (-t) - a' * Real.exp (-η * -t) = y (-t) - a' * Real.exp (η * t)
        rw [show -η * -t = η * t by ring])
      (Eventually.of_forall fun t ↦ by
        change Real.exp (-η * -t) = Real.exp (η * t); congr 1; ring)
  have h2 : (fun t ↦ y (-t) - a * Real.exp (η * t)) =o[atBot] fun t ↦ Real.exp (η * t) := by
    refine (hy_o.comp_tendsto tendsto_neg_atBot_atTop).congr'
      (Eventually.of_forall fun t ↦ by
        change y (-t) - a * Real.exp (-η * -t) = y (-t) - a * Real.exp (η * t)
        rw [show -η * -t = η * t by ring])
      (Eventually.of_forall fun t ↦ by
        change Real.exp (-η * -t) = Real.exp (η * t); congr 1; ring)
  exact hzero' (fun _ _ ↦ rfl) ((left_asymptotic_coeff_unique h1 h2).trans ha) x (by norm_num)

/-! ### Diagonal left-uniqueness principle on $(-\infty, R_0)$ -/

/-- **Coupled diagonal left-uniqueness principle**: let $\eta_i > 0$ for $i \in \mathrm{Fin}\, N$
and let $\eta_* > 0$ satisfy $\eta_* \le \eta_i$ for all $i$. Suppose $z_i \in H^1(-\infty, R_0)
\cap C^2(-\infty, R_0)$ and $F_i \in C(-\infty, R_0)$ satisfy $z_i'' - \eta_i^2 z_i = F_i(x)$ on
$(-\infty, R_0)$, $z_i(x) = o(e^{\eta_i x})$ as $x \to -\infty$, and
$|F_i(x)| \le C e^{(\eta_i + 2\eta_*)x} \max_j e^{-\eta_j x} |z_j(x)|$ (expressed uniformly over
all $j$) for all $x < R_0$. Then there exists $R < R_0$ such that $z_i(x) = 0$ for all $i$ and
all $x \in (-\infty, R)$. -/
theorem exists_eq_zero_on_Iio_of_exp_bound {N : ℕ} {η : Fin N → ℝ} {η_star R₀ C : ℝ}
    (hη_pos : ∀ i, 0 < η i)
    (hη_star_pos : 0 < η_star)
    (hη_star_le : ∀ i, η_star ≤ η i)
    (hC_pos : 0 < C)
    {z F : Fin N → ℝ → ℝ}
    (hz_h1 : ∀ i, MemH1Left R₀ (z i))
    (hz_c2 : ∀ i, ContDiffOn ℝ 2 (z i) (Set.Iio R₀))
    (hF_cont : ∀ i, ContinuousOn (F i) (Set.Iio R₀))
    (hode : ∀ i, ∀ x ∈ Set.Iio R₀, iteratedDeriv 2 (z i) x - (η i) ^ 2 * z i x = F i x)
    (hz_o : ∀ i, z i =o[Filter.atBot] fun x ↦ Real.exp (η i * x))
    (hF_bound : ∀ i, ∀ x ∈ Set.Iio R₀, ∃ j,
      |F i x| ≤ C * Real.exp ((η i + 2 * η_star) * x) * (Real.exp (-η j * x) * |z j x|)) :
    ∃ R < R₀, ∀ i, ∀ x ∈ Set.Iio R, z i x = 0 := by
  by_cases hN : N = 0
  · subst hN
    exact ⟨R₀ - 1, by linarith, fun i ↦ Fin.elim0 i⟩
  have hN_pos : 0 < N := Nat.pos_of_ne_zero hN
  let i₀ : Fin N := ⟨0, hN_pos⟩
  have hbdd_each : ∀ j : Fin N,
      ∃ B_j, ∀ x ≤ R₀ - 1, Real.exp (-η j * x) * |z j x| ≤ B_j := by
    intro j
    obtain ⟨a, ha⟩ := eventually_atBot.mp ((hz_o j).def one_pos)
    let a' : ℝ := min a (R₀ - 1)
    have hcomp : ContinuousOn (fun x ↦ Real.exp (-η j * x) * |z j x|) (Set.Icc a' (R₀ - 1)) :=
      ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn).mul
        ((hz_c2 j).continuousOn.mono fun x (hx : x ∈ Set.Icc a' (R₀ - 1)) ↦
          lt_of_le_of_lt hx.2 (by linarith)).abs
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hcomp
    refine ⟨max 1 M, fun x hx ↦ ?_⟩
    rcases le_or_gt x a' with hxa | hax
    · have hza := ha x (hxa.trans (min_le_left _ _))
      rw [one_mul, Real.norm_eq_abs, Real.norm_of_nonneg (Real.exp_pos _).le] at hza
      have hc : Real.exp (-η j * x) * Real.exp (η j * x) = 1 := by rw [← Real.exp_add]; simp
      have hm := mul_le_mul_of_nonneg_left hza (Real.exp_pos (-η j * x)).le
      have hl : Real.exp (-η j * x) * Real.exp (η j * x) = 1 := hc
      calc
        Real.exp (-η j * x) * |z j x| ≤ Real.exp (-η j * x) * Real.exp (η j * x) := hm
        _ = 1 := hc
        _ ≤ max 1 M := le_max_left 1 M
    · have hm := hM x ⟨hax.le, hx⟩
      rw [Real.norm_of_nonneg (by positivity)] at hm
      exact hm.trans (le_max_right 1 M)
  choose B_fn hB_fn using hbdd_each
  have hexp_small : Tendsto (fun R ↦ (C / (4 * η_star ^ 2)) * Real.exp (2 * η_star * R))
      atBot (𝓝 0) := by
    simpa using (Real.tendsto_exp_atBot.comp
      (tendsto_id.const_mul_atBot (by positivity : 0 < 2 * η_star))).const_mul
      (C / (4 * η_star ^ 2))
  obtain ⟨R, hR_le, hR_contr⟩ :
      ∃ R ≤ R₀ - 1, (C / (4 * η_star ^ 2)) * Real.exp (2 * η_star * R) ≤ 1 / 2 := by
    rcases eventually_atBot.mp ((eventually_le_atBot (R₀ - 1)).and
      (hexp_small.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)))) with ⟨R, hR⟩
    exact ⟨R, (hR R le_rfl).1, (hR R le_rfl).2.le⟩
  have hR_lt_R₀ : R < R₀ := by linarith
  let S_set : Fin N → Set ℝ := fun j ↦ (fun x ↦ Real.exp (-η j * x) * |z j x|) '' Set.Iic R
  have hS_bdd : ∀ j, BddAbove (S_set j) := fun j ↦
    ⟨B_fn j, by rintro _ ⟨x, hx, rfl⟩; exact hB_fn j x (hx.trans hR_le)⟩
  have hS_ne : ∀ j, (S_set j).Nonempty := fun j ↦ ⟨_, ⟨R, le_rfl, rfl⟩⟩
  let W_j : Fin N → ℝ := fun j ↦ sSup (S_set j)
  let W_R : ℝ := Finset.univ.sup' ⟨i₀, Finset.mem_univ i₀⟩ W_j
  have hW_nonneg : 0 ≤ W_R := by
    have h0 : 0 ≤ W_j i₀ := le_trans (by positivity) (le_csSup (hS_bdd i₀) ⟨R, le_rfl, rfl⟩)
    exact h0.trans (Finset.le_sup' W_j (Finset.mem_univ i₀))
  have hpt_le_WR : ∀ j, ∀ x ≤ R, Real.exp (-η j * x) * |z j x| ≤ W_R := fun j x hx ↦
    (le_csSup (hS_bdd j) ⟨x, hx, rfl⟩).trans (Finset.le_sup' W_j (Finset.mem_univ j))
  have hF_le_WR : ∀ i, ∀ x ≤ R,
      ‖F i x‖ ≤ (C * W_R) * Real.exp ((η i + 2 * η_star) * x) := by
    intro i x hx
    obtain ⟨j, hj⟩ := hF_bound i x (lt_of_le_of_lt hx hR_lt_R₀)
    rw [Real.norm_eq_abs]
    calc
      |F i x| ≤ C * Real.exp ((η i + 2 * η_star) * x) * W_R :=
        hj.trans (mul_le_mul_of_nonneg_left (hpt_le_WR j x hx) (by positivity))
      _ = (C * W_R) * Real.exp ((η i + 2 * η_star) * x) := by ring
  have hcomp_bound : ∀ i, ∀ x ≤ R,
      Real.exp (-η i * x) * |z i x| ≤ (1 / 2) * W_R := by
    intro i
    have hηi : 0 < η i := hη_pos i
    have hηi_ge : η_star ≤ η i := hη_star_le i
    have hFi_cont : ContinuousOn (F i) (Set.Iic R) :=
      (hF_cont i).mono fun t (ht : t ≤ R) ↦ lt_of_le_of_lt ht hR_lt_R₀
    obtain ⟨hK₁_int, hK₁_bd⟩ := integrableOn_and_norm_setIntegral_Iic_le_of_exp_bound
      (R₀ := R) (γ := 2 * η_star) (M := C * W_R) (by positivity)
      (((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn).mul hFi_cont)
      fun s hs ↦ by
        change ‖Real.exp (-η i * s) * F i s‖ ≤ _
        rw [norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le]
        have he1 := Real.exp_pos (-η i * s)
        calc
          Real.exp (-η i * s) * ‖F i s‖
            ≤ Real.exp (-η i * s) * ((C * W_R) * Real.exp ((η i + 2 * η_star) * s)) :=
              mul_le_mul_of_nonneg_left (hF_le_WR i s hs) he1.le
          _ = (C * W_R) * Real.exp (2 * η_star * s) := by
              rw [show Real.exp (-η i * s) * ((C * W_R) * Real.exp ((η i + 2 * η_star) * s)) =
                (C * W_R) * (Real.exp (-η i * s) * Real.exp ((η i + 2 * η_star) * s)) by ring,
                ← Real.exp_add]
              congr 2; ring
    obtain ⟨hK₂_int, hK₂_bd⟩ := integrableOn_and_norm_setIntegral_Iic_le_of_exp_bound
      (R₀ := R) (γ := 2 * η i + 2 * η_star) (M := C * W_R) (by positivity)
      (((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn).mul hFi_cont)
      fun s hs ↦ by
        change ‖Real.exp (η i * s) * F i s‖ ≤ _
        rw [norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le]
        have he1 := Real.exp_pos (η i * s)
        calc
          Real.exp (η i * s) * ‖F i s‖
            ≤ Real.exp (η i * s) * ((C * W_R) * Real.exp ((η i + 2 * η_star) * s)) :=
              mul_le_mul_of_nonneg_left (hF_le_WR i s hs) he1.le
          _ = (C * W_R) * Real.exp ((2 * η i + 2 * η_star) * s) := by
              rw [show Real.exp (η i * s) * ((C * W_R) * Real.exp ((η i + 2 * η_star) * s)) =
                (C * W_R) * (Real.exp (η i * s) * Real.exp ((η i + 2 * η_star) * s)) by ring,
                ← Real.exp_add]
              congr 2; ring
    let K₁ : ℝ → ℝ := fun x ↦ ∫ s in Set.Iic x, Real.exp (-η i * s) * F i s
    let K₂ : ℝ → ℝ := fun x ↦ ∫ s in Set.Iic x, Real.exp (η i * s) * F i s
    let Y : ℝ → ℝ := fun x ↦
      (1 / (2 * η i)) * (Real.exp (η i * x) * K₁ x - Real.exp (-η i * x) * K₂ x)
    let Y' : ℝ → ℝ := fun x ↦
      (1 / 2) * (Real.exp (η i * x) * K₁ x + Real.exp (-η i * x) * K₂ x)
    have hK₁_deriv : ∀ x ∈ Set.Iio R, HasDerivAt K₁ (Real.exp (-η i * x) * F i x) x :=
      fun x hx ↦ hasDerivAt_setIntegral_Iic
        (((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn).mul
          hFi_cont) hK₁_int hx
    have hK₂_deriv : ∀ x ∈ Set.Iio R, HasDerivAt K₂ (Real.exp (η i * x) * F i x) x :=
      fun x hx ↦ hasDerivAt_setIntegral_Iic
        (((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn).mul
          hFi_cont) hK₂_int hx
    have hY_deriv : ∀ x ∈ Set.Iio R, HasDerivAt Y (Y' x) x := by
      intro x hx
      refine (((((hasDerivAt_exp_const_mul (η i) x).mul (hK₁_deriv x hx)).sub
        ((hasDerivAt_exp_const_mul (-η i) x).mul (hK₂_deriv x hx)))).const_mul
        (1 / (2 * η i))).congr_deriv ?_
      have hc1 : Real.exp (η i * x) * Real.exp (-η i * x) = 1 := by rw [← Real.exp_add]; simp
      have hc2 : Real.exp (-η i * x) * Real.exp (η i * x) = 1 := by rw [← Real.exp_add]; simp
      have hp1 : Real.exp (η i * x) * (Real.exp (-η i * x) * F i x) = F i x := by
        rw [← mul_assoc, hc1, one_mul]
      have hp2 : Real.exp (-η i * x) * (Real.exp (η i * x) * F i x) = F i x := by
        rw [← mul_assoc, hc2, one_mul]
      dsimp [Y']
      rw [hp1, hp2]
      have := hηi.ne'; field_simp; ring
    have hY'_deriv : ∀ x ∈ Set.Iio R, HasDerivAt Y' ((η i) ^ 2 * Y x + F i x) x := by
      intro x hx
      refine (((((hasDerivAt_exp_const_mul (η i) x).mul (hK₁_deriv x hx)).add
        ((hasDerivAt_exp_const_mul (-η i) x).mul (hK₂_deriv x hx)))).const_mul
        (1 / 2)).congr_deriv ?_
      have hc1 : Real.exp (η i * x) * Real.exp (-η i * x) = 1 := by rw [← Real.exp_add]; simp
      have hc2 : Real.exp (-η i * x) * Real.exp (η i * x) = 1 := by rw [← Real.exp_add]; simp
      have hp1 : Real.exp (η i * x) * (Real.exp (-η i * x) * F i x) = F i x := by
        rw [← mul_assoc, hc1, one_mul]
      have hp2 : Real.exp (-η i * x) * (Real.exp (η i * x) * F i x) = F i x := by
        rw [← mul_assoc, hc2, one_mul]
      dsimp [Y]
      rw [hp1, hp2]
      have := hηi.ne'; field_simp; ring
    have hY_bound : ∀ x ≤ R,
        Real.exp (-η i * x) * |Y x| ≤
          ((C / (4 * η_star ^ 2)) * Real.exp (2 * η_star * R)) * W_R := by
      intro x hx
      have hsinh_eq : Y x =
          (1 / η i) * ∫ s in Set.Iic x, Real.sinh (η i * (x - s)) * F i s := by
        have hsub : ∫ s in Set.Iic x,
            (Real.exp (η i * x) * (Real.exp (-η i * s) * F i s) -
              Real.exp (-η i * x) * (Real.exp (η i * s) * F i s)) =
            Real.exp (η i * x) * (∫ s in Set.Iic x, Real.exp (-η i * s) * F i s) -
              Real.exp (-η i * x) * ∫ s in Set.Iic x, Real.exp (η i * s) * F i s := by
          have hint1 : IntegrableOn (fun s ↦ Real.exp (η i * x) * (Real.exp (-η i * s) * F i s))
              (Set.Iic x) volume :=
            ((hK₁_int.mono_set (Iic_subset_Iic.mpr hx)).congr_fun
              (fun _ _ ↦ rfl) measurableSet_Iic).const_mul (Real.exp (η i * x))
          have hint2 : IntegrableOn (fun s ↦ Real.exp (-η i * x) * (Real.exp (η i * s) * F i s))
              (Set.Iic x) volume :=
            ((hK₂_int.mono_set (Iic_subset_Iic.mpr hx)).congr_fun
              (fun _ _ ↦ rfl) measurableSet_Iic).const_mul (Real.exp (-η i * x))
          rw [integral_sub hint1 hint2, integral_const_mul, integral_const_mul]
        dsimp [Y, K₁, K₂]
        have hcongr : ∫ s in Set.Iic x,
            (Real.exp (η i * x) * (Real.exp (-η i * s) * F i s) -
              Real.exp (-η i * x) * (Real.exp (η i * s) * F i s)) =
            ∫ s in Set.Iic x, 2 * Real.sinh (η i * (x - s)) * F i s := by
          refine setIntegral_congr_fun measurableSet_Iic fun s _ ↦ ?_
          rw [Real.sinh_eq]
          have he1 : Real.exp (η i * x) * Real.exp (-η i * s) = Real.exp (η i * (x - s)) := by
            rw [← Real.exp_add]; congr 1; ring
          have he2 : Real.exp (-η i * x) * Real.exp (η i * s) = Real.exp (-(η i * (x - s))) := by
            rw [← Real.exp_add]; congr 1; ring
          calc
            Real.exp (η i * x) * (Real.exp (-η i * s) * F i s) -
                Real.exp (-η i * x) * (Real.exp (η i * s) * F i s)
              = (Real.exp (η i * x) * Real.exp (-η i * s) -
                  Real.exp (-η i * x) * Real.exp (η i * s)) * F i s := by ring
            _ = _ := by rw [he1, he2]; ring
        have h2mul : ∫ s in Set.Iic x, 2 * Real.sinh (η i * (x - s)) * F i s =
            2 * ∫ s in Set.Iic x, Real.sinh (η i * (x - s)) * F i s := by
          rw [← integral_const_mul (2 : ℝ)]
          exact setIntegral_congr_fun measurableSet_Iic fun s _ ↦ by ring
        have := hηi.ne'
        calc
          1 / (2 * η i) * (Real.exp (η i * x) * (∫ s in Set.Iic x, Real.exp (-η i * s) * F i s) -
              Real.exp (-η i * x) * ∫ s in Set.Iic x, Real.exp (η i * s) * F i s)
            = 1 / (2 * η i) * (2 * ∫ s in Set.Iic x, Real.sinh (η i * (x - s)) * F i s) := by
              rw [← hsub, hcongr, h2mul]
          _ = _ := by field_simp
      rw [hsinh_eq, abs_mul, abs_of_pos (by positivity)]
      have hdom_int : IntegrableOn
          (fun s ↦ (1 / 2) * Real.exp (η i * x) * (C * W_R) * Real.exp (2 * η_star * s))
          (Set.Iic x) volume :=
        (integrableOn_exp_mul_Iic (by positivity) x).const_mul _
      have hpt_sinh : ∀ s ∈ Set.Iic x,
          ‖Real.sinh (η i * (x - s)) * F i s‖ ≤
            (1 / 2) * Real.exp (η i * x) * (C * W_R) * Real.exp (2 * η_star * s) := by
        intro s hs
        have hxs_nn : 0 ≤ η i * (x - s) := by have : s ≤ x := hs; nlinarith
        have hsinh_nn : 0 ≤ Real.sinh (η i * (x - s)) := Real.sinh_nonneg_iff.mpr hxs_nn
        have hsinh_ub : Real.sinh (η i * (x - s)) ≤ (1 / 2) * Real.exp (η i * (x - s)) := by
          rw [Real.sinh_eq]; have := Real.exp_pos (-(η i * (x - s))); linarith
        rw [norm_mul, Real.norm_of_nonneg hsinh_nn]
        have he1 := Real.exp_pos (η i * (x - s))
        calc
          Real.sinh (η i * (x - s)) * ‖F i s‖
            ≤ ((1 / 2) * Real.exp (η i * (x - s))) *
                ((C * W_R) * Real.exp ((η i + 2 * η_star) * s)) :=
              mul_le_mul hsinh_ub (hF_le_WR i s (hs.trans hx)) (norm_nonneg _) (by positivity)
          _ = (1 / 2) * (C * W_R) *
              (Real.exp (η i * (x - s)) * Real.exp ((η i + 2 * η_star) * s)) := by ring
          _ = (1 / 2) * Real.exp (η i * x) * (C * W_R) * Real.exp (2 * η_star * s) := by
              rw [← Real.exp_add, show η i * (x - s) + (η i + 2 * η_star) * s =
                η i * x + 2 * η_star * s by ring, Real.exp_add]; ring
      have hsinh_int : IntegrableOn (fun s ↦ Real.sinh (η i * (x - s)) * F i s)
          (Set.Iic x) volume :=
        hdom_int.mono'
          ((((Real.continuous_sinh.comp (continuous_const.mul
            (continuous_const.sub continuous_id))).continuousOn).mul
            (hFi_cont.mono (Iic_subset_Iic.mpr hx))).aestronglyMeasurable measurableSet_Iic)
          ((ae_restrict_iff' measurableSet_Iic).mpr (Eventually.of_forall hpt_sinh))
      have hint_est : |∫ s in Set.Iic x, Real.sinh (η i * (x - s)) * F i s| ≤
          ((1 / 2) * Real.exp (η i * x) * (C * W_R)) *
            (Real.exp (2 * η_star * x) / (2 * η_star)) := by
        rw [← Real.norm_eq_abs]
        calc
          ‖∫ s in Set.Iic x, Real.sinh (η i * (x - s)) * F i s‖
            ≤ ∫ s in Set.Iic x, ‖Real.sinh (η i * (x - s)) * F i s‖ :=
              norm_integral_le_integral_norm _
          _ ≤ ∫ s in Set.Iic x,
                ((1 / 2) * Real.exp (η i * x) * (C * W_R)) * Real.exp (2 * η_star * s) :=
              setIntegral_mono_on hsinh_int.norm hdom_int measurableSet_Iic hpt_sinh
          _ = ((1 / 2) * Real.exp (η i * x) * (C * W_R)) *
                ∫ s in Set.Iic x, Real.exp (2 * η_star * s) := integral_const_mul _ _
          _ = _ := by rw [integral_exp_mul_Iic (by positivity) x]
      have hc : Real.exp (-η i * x) * Real.exp (η i * x) = 1 := by rw [← Real.exp_add]; simp
      have hexp_mono : Real.exp (2 * η_star * x) ≤ Real.exp (2 * η_star * R) :=
        Real.exp_le_exp.mpr (by nlinarith)
      have hη_inv_le : 1 / η i ≤ 1 / η_star := one_div_le_one_div_of_le hη_star_pos hηi_ge
      calc
        Real.exp (-η i * x) * (1 / η i * |∫ s in Set.Iic x, Real.sinh (η i * (x - s)) * F i s|)
          ≤ Real.exp (-η i * x) * ((1 / η i) *
              (((1 / 2) * Real.exp (η i * x) * (C * W_R)) *
                (Real.exp (2 * η_star * x) / (2 * η_star)))) := by gcongr
        _ = (1 / η i) * ((C * W_R) / (4 * η_star) * Real.exp (2 * η_star * x)) *
              (Real.exp (-η i * x) * Real.exp (η i * x)) := by ring
        _ = (1 / η i) * ((C * W_R) / (4 * η_star) * Real.exp (2 * η_star * x)) := by
              rw [hc, mul_one]
        _ ≤ (1 / η_star) * ((C * W_R) / (4 * η_star) * Real.exp (2 * η_star * R)) := by gcongr
        _ = ((C / (4 * η_star ^ 2)) * Real.exp (2 * η_star * R)) * W_R := by ring
    let hm_fn : ℝ → ℝ := fun x ↦ z i x - Y x
    have hY_c2 : ContDiffOn ℝ 2 Y (Set.Iio R) :=
      contDiffOn_two_of_hasDerivAt_on_Iio hY_deriv hY'_deriv
        ((continuousOn_const.mul (fun x hx ↦ (hY_deriv x hx).continuousAt.continuousWithinAt)).add
          (hFi_cont.mono Iio_subset_Iic_self))
    have hhm_c2 : ContDiffOn ℝ 2 hm_fn (Set.Iio R) :=
      ((hz_c2 i).mono (Iio_subset_Iio hR_lt_R₀.le)).sub hY_c2
    have hhm_ode : ∀ x ∈ Set.Iio R, iteratedDeriv 2 hm_fn x = (η i) ^ 2 * hm_fn x := by
      intro x hx
      obtain ⟨-, hdz'⟩ := hasDerivAt_deriv_of_contDiffOn_two_Iio (hz_c2 i) (hx.trans hR_lt_R₀)
      have hdh : ∀ t ∈ Set.Iio R, HasDerivAt hm_fn (deriv (z i) t - Y' t) t := fun t ht ↦
        (hasDerivAt_deriv_of_contDiffOn_two_Iio (hz_c2 i) (ht.trans hR_lt_R₀)).1.sub
          (hY_deriv t ht)
      rw [iteratedDeriv_two_eq_of_hasDerivAt_on_Iio
        (f'' := fun t ↦ iteratedDeriv 2 (z i) t - ((η i) ^ 2 * Y t + F i t)) hdh hx
        (hdz'.sub (hY'_deriv x hx))]
      dsimp [hm_fn]; linarith [hode i x (hx.trans hR_lt_R₀)]
    let x₀ : ℝ := R - 1
    have hx₀ : x₀ ∈ Set.Iio R := by change R - 1 < R; linarith
    have hep_c2 : ContDiffOn ℝ 2 (fun x ↦ Real.exp (η i * x)) (Set.Iio R) :=
      (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id)).contDiffOn
    have hem_c2 : ContDiffOn ℝ 2 (fun x ↦ Real.exp (-η i * x)) (Set.Iio R) :=
      (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id)).contDiffOn
    have hep_ode : ∀ x ∈ Set.Iio R,
        iteratedDeriv 2 (fun t ↦ Real.exp (η i * t)) x = (η i) ^ 2 * Real.exp (η i * x) := by
      intro x hx
      have h1 : ∀ t ∈ Set.Iio R,
          HasDerivAt (fun s ↦ Real.exp (η i * s)) (η i * Real.exp (η i * t)) t :=
        fun t _ ↦ hasDerivAt_exp_const_mul (η i) t
      have h2 : HasDerivAt (fun s ↦ η i * Real.exp (η i * s))
          ((η i) ^ 2 * Real.exp (η i * x)) x :=
        ((hasDerivAt_exp_const_mul (η i) x).const_mul (η i)).congr_deriv (by ring)
      exact iteratedDeriv_two_eq_of_hasDerivAt_on_Iio
        (f'' := fun t ↦ (η i) ^ 2 * Real.exp (η i * t)) h1 hx h2
    have hem_ode : ∀ x ∈ Set.Iio R,
        iteratedDeriv 2 (fun t ↦ Real.exp (-η i * t)) x = (η i) ^ 2 * Real.exp (-η i * x) := by
      intro x hx
      have h1 : ∀ t ∈ Set.Iio R,
          HasDerivAt (fun s ↦ Real.exp (-η i * s)) (-η i * Real.exp (-η i * t)) t :=
        fun t _ ↦ hasDerivAt_exp_const_mul (-η i) t
      have h2 : HasDerivAt (fun s ↦ -η i * Real.exp (-η i * s))
          ((η i) ^ 2 * Real.exp (-η i * x)) x :=
        ((hasDerivAt_exp_const_mul (-η i) x).const_mul (-η i)).congr_deriv (by ring)
      exact iteratedDeriv_two_eq_of_hasDerivAt_on_Iio
        (f'' := fun t ↦ (η i) ^ 2 * Real.exp (-η i * t)) h1 hx h2
    let c₁ : ℝ := hm_fn x₀ * deriv (fun t ↦ Real.exp (-η i * t)) x₀ -
      deriv hm_fn x₀ * Real.exp (-η i * x₀)
    let c₂ : ℝ := Real.exp (η i * x₀) * deriv hm_fn x₀ -
      deriv (fun t ↦ Real.exp (η i * t)) x₀ * hm_fn x₀
    let α : ℝ := -c₁ / (2 * η i)
    let β : ℝ := -c₂ / (2 * η i)
    have hhm_eq : ∀ x ∈ Set.Iio R,
        hm_fn x = α * Real.exp (η i * x) + β * Real.exp (-η i * x) := by
      intro x hx
      have hc₁ := wronskian_const_on_Iio hhm_c2 hem_c2 hhm_ode hem_ode hx hx₀
      have hc₂ := wronskian_const_on_Iio hep_c2 hhm_c2 hep_ode hhm_ode hx hx₀
      have hW₀ : Real.exp (η i * x) * deriv (fun t ↦ Real.exp (-η i * t)) x -
          deriv (fun t ↦ Real.exp (η i * t)) x * Real.exp (-η i * x) = -2 * η i := by
        rw [(hasDerivAt_exp_const_mul (-η i) x).deriv, (hasDerivAt_exp_const_mul (η i) x).deriv]
        have hc : Real.exp (η i * x) * Real.exp (-η i * x) = 1 := by rw [← Real.exp_add]; simp
        calc
          Real.exp (η i * x) * (-η i * Real.exp (-η i * x)) -
              η i * Real.exp (η i * x) * Real.exp (-η i * x)
            = -2 * η i * (Real.exp (η i * x) * Real.exp (-η i * x)) := by ring
          _ = -2 * η i := by rw [hc, mul_one]
      have halg : c₁ * Real.exp (η i * x) + c₂ * Real.exp (-η i * x) = -2 * η i * hm_fn x := by
        dsimp [c₁, c₂]; rw [← hc₁, ← hc₂, ← hW₀]; ring
      dsimp [α, β]
      have hη_ne : 2 * η i ≠ 0 := by positivity
      calc
        hm_fn x = (-2 * η i * hm_fn x) / (-2 * η i) := by field_simp
        _ = (c₁ * Real.exp (η i * x) + c₂ * Real.exp (-η i * x)) / (-2 * η i) := by rw [halg]
        _ = -c₁ / (2 * η i) * Real.exp (η i * x) + -c₂ / (2 * η i) * Real.exp (-η i * x) := by
            field_simp; ring
    have hY_pt : ∀ x ∈ Set.Iio R,
        ‖Y x‖ ≤ ((C * W_R / (4 * η_star ^ 2)) * Real.exp (2 * η_star * R)) *
          Real.exp (η i * x) := by
      intro x hx
      have hb := hY_bound x hx.le
      have hc : Real.exp (η i * x) * Real.exp (-η i * x) = 1 := by rw [← Real.exp_add]; simp
      have hm := mul_le_mul_of_nonneg_left hb (Real.exp_pos (η i * x)).le
      rw [Real.norm_eq_abs]
      linarith [show Real.exp (η i * x) * (Real.exp (-η i * x) * |Y x|) = |Y x| by
        rw [← mul_assoc, hc, one_mul],
        show Real.exp (η i * x) * ((C / (4 * η_star ^ 2) * Real.exp (2 * η_star * R)) * W_R) =
          ((C * W_R / (4 * η_star ^ 2)) * Real.exp (2 * η_star * R)) * Real.exp (η i * x) by ring]
    have hβ_zero : β = 0 := by
      by_contra hβ_ne
      have hz_l2 : MemLp (z i) 2 (volume.restrict (Set.Iio R)) :=
        (memLp_of_memH1Left (hz_h1 i)).mono_measure
          (Measure.restrict_mono (Iio_subset_Iio hR_lt_R₀.le) le_rfl)
      let MY : ℝ := |α| + (C * W_R / (4 * η_star ^ 2)) * Real.exp (2 * η_star * R)
      have hrem_l2 : MemLp (fun x ↦ α * Real.exp (η i * x) + Y x) 2
          (volume.restrict (Set.Iio R)) := by
        have hrem_meas : AEStronglyMeasurable (fun x ↦ α * Real.exp (η i * x) + Y x)
            (volume.restrict (Set.Iio R)) :=
          ((continuousOn_const.mul hep_c2.continuousOn).add
            hY_c2.continuousOn).aestronglyMeasurable measurableSet_Iio
        refine ((memLp_two_exp_pos_Iio hηi).const_mul MY).mono' hrem_meas ?_
        rw [ae_restrict_iff' measurableSet_Iio]
        refine Eventually.of_forall fun x hx ↦ ?_
        have htri := norm_add_le (α * Real.exp (η i * x)) (Y x)
        rw [norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg (Real.exp_pos _).le] at htri
        have hYx := hY_pt x hx
        have hMY : |α| * Real.exp (η i * x) + ‖Y x‖ ≤ MY * Real.exp (η i * x) := by
          dsimp [MY]
          calc
            |α| * Real.exp (η i * x) + ‖Y x‖
              ≤ |α| * Real.exp (η i * x) +
                  ((C * W_R / (4 * η_star ^ 2)) * Real.exp (2 * η_star * R)) *
                    Real.exp (η i * x) := add_le_add_right hYx _
            _ = _ := by ring
        exact htri.trans hMY
      have hβe_l2 : MemLp (fun x ↦ β * Real.exp (-η i * x)) 2 (volume.restrict (Set.Iio R)) := by
        refine (hz_l2.sub hrem_l2).ae_eq ?_
        rw [EventuallyEq, ae_restrict_iff' measurableSet_Iio]
        refine Eventually.of_forall fun x hx ↦ ?_
        have hhx := hhm_eq x hx; dsimp [hm_fn] at hhx; simp only [Pi.sub_apply]; linarith
      have hexp_l2 : MemLp (fun x ↦ Real.exp (-η i * x)) 2 (volume.restrict (Set.Iio R)) := by
        refine (hβe_l2.const_mul β⁻¹).ae_eq ?_
        rw [EventuallyEq, ae_restrict_iff' measurableSet_Iio]
        exact Eventually.of_forall fun x _ ↦ by
          change β⁻¹ * (β * Real.exp (-η i * x)) = Real.exp (-η i * x)
          rw [← mul_assoc, inv_mul_cancel₀ hβ_ne, one_mul]
      exact not_memLp_exp_neg_Iio hηi hexp_l2
    have hY_o : Y =o[atBot] fun x ↦ Real.exp (η i * x) := by
      refine isLittleO_exp_of_exp_add_pos_bound
        (M := (1 / (2 * η i)) * (C * W_R / (2 * η_star) + C * W_R / (2 * η i + 2 * η_star)))
        (by positivity : 0 < 2 * η_star) ?_
      filter_upwards [eventually_le_atBot R] with x hx
      change ‖(1 / (2 * η i)) * (Real.exp (η i * x) * K₁ x - Real.exp (-η i * x) * K₂ x)‖ ≤ _
      rw [norm_mul, Real.norm_of_nonneg (by positivity)]
      have htri := norm_sub_le (Real.exp (η i * x) * K₁ x) (Real.exp (-η i * x) * K₂ x)
      rw [norm_mul, norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le,
        Real.norm_of_nonneg (Real.exp_pos _).le] at htri
      have hb1 : Real.exp (η i * x) * ‖K₁ x‖ ≤
          (C * W_R / (2 * η_star)) * Real.exp ((η i + 2 * η_star) * x) := by
        calc
          Real.exp (η i * x) * ‖K₁ x‖
            ≤ Real.exp (η i * x) * ((C * W_R / (2 * η_star)) * Real.exp (2 * η_star * x)) :=
              mul_le_mul_of_nonneg_left (hK₁_bd x hx) (Real.exp_pos _).le
          _ = _ := by
              rw [show Real.exp (η i * x) * ((C * W_R / (2 * η_star)) * Real.exp (2 * η_star * x)) =
                (C * W_R / (2 * η_star)) * (Real.exp (η i * x) * Real.exp (2 * η_star * x)) by ring,
                ← Real.exp_add]
              congr 2; ring
      have hb2 : Real.exp (-η i * x) * ‖K₂ x‖ ≤
          (C * W_R / (2 * η i + 2 * η_star)) * Real.exp ((η i + 2 * η_star) * x) := by
        calc
          Real.exp (-η i * x) * ‖K₂ x‖
            ≤ Real.exp (-η i * x) * ((C * W_R / (2 * η i + 2 * η_star)) *
                Real.exp ((2 * η i + 2 * η_star) * x)) :=
              mul_le_mul_of_nonneg_left (hK₂_bd x hx) (Real.exp_pos _).le
          _ = _ := by
              rw [show Real.exp (-η i * x) * ((C * W_R / (2 * η i + 2 * η_star)) *
                  Real.exp ((2 * η i + 2 * η_star) * x)) =
                (C * W_R / (2 * η i + 2 * η_star)) *
                  (Real.exp (-η i * x) * Real.exp ((2 * η i + 2 * η_star) * x)) by ring,
                ← Real.exp_add]
              congr 2; ring
      calc
        (1 / (2 * η i)) * ‖Real.exp (η i * x) * K₁ x - Real.exp (-η i * x) * K₂ x‖
          ≤ (1 / (2 * η i)) * ((C * W_R / (2 * η_star)) * Real.exp ((η i + 2 * η_star) * x) +
              (C * W_R / (2 * η i + 2 * η_star)) * Real.exp ((η i + 2 * η_star) * x)) := by
            gcongr; linarith
        _ = _ := by ring
    have hα_zero : α = 0 := by
      refine left_asymptotic_coeff_unique (η := η i) (y := z i) ?_ ?_
      · refine hY_o.congr' ?_ EventuallyEq.rfl
        filter_upwards [eventually_lt_atBot R] with x hx
        have hhx := hhm_eq x hx
        rw [hβ_zero, zero_mul, add_zero] at hhx
        dsimp [hm_fn] at hhx; linarith
      · simpa using hz_o i
    have hz_eq_Y : ∀ x ≤ R, z i x = Y x := by
      intro x hx
      rcases lt_or_eq_of_le hx with hlt | hxeq
      · have hhx := hhm_eq x hlt
        simp only [hα_zero, hβ_zero, zero_mul, add_zero] at hhx
        dsimp [hm_fn] at hhx; linarith
      · rw [hxeq]
        have hcont_z : ContinuousWithinAt (z i) (Set.Iic R) R :=
          ((hz_c2 i).continuousOn.continuousWithinAt hR_lt_R₀).mono_of_mem_nhdsWithin
            (mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hR_lt_R₀))
        have hcont_Y : ContinuousWithinAt Y (Set.Iic R) R := by
          have hc1 := continuousOn_setIntegral_Iic
            (((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn).mul
              hFi_cont) hK₁_int
          have hc2 := continuousOn_setIntegral_Iic
            (((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn).mul
              hFi_cont) hK₂_int
          exact (continuousOn_const.mul
            ((((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn).mul
              hc1).sub
              (((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn).mul
                hc2)) R le_rfl)
        have hne : (𝓝[Set.Iio R] R).NeBot := by
          rw [← mem_closure_iff_nhdsWithin_neBot, Metric.mem_closure_iff]
          intro ε hε
          refine ⟨R - ε / 2, ?_, ?_⟩
          · change R - ε / 2 < R; linarith
          · rw [Real.dist_eq, abs_of_pos (by linarith)]; linarith
        have heq_on : Set.EqOn (z i) Y (Set.Iio R) := fun t ht ↦ by
          have hhx := hhm_eq t ht
          simp only [hα_zero, hβ_zero, zero_mul, add_zero] at hhx
          dsimp [hm_fn] at hhx; linarith
        have hlim_z : Tendsto (z i) (𝓝[Set.Iio R] R) (𝓝 (z i R)) :=
          hcont_z.tendsto.mono_left (nhdsWithin_mono R Iio_subset_Iic_self)
        have hlim_Y : Tendsto (z i) (𝓝[Set.Iio R] R) (𝓝 (Y R)) :=
          (hcont_Y.tendsto.mono_left (nhdsWithin_mono R Iio_subset_Iic_self)).congr'
            (eventually_nhdsWithin_of_forall fun t ht ↦ (heq_on ht).symm)
        exact tendsto_nhds_unique hlim_z hlim_Y
    intro x hx
    rw [hz_eq_Y x hx]
    exact (hY_bound x hx).trans (mul_le_mul_of_nonneg_right hR_contr hW_nonneg)
  have hWR_le_half : W_R ≤ (1 / 2) * W_R := by
    refine Finset.sup'_le ⟨i₀, Finset.mem_univ i₀⟩ W_j fun i _ ↦ ?_
    refine csSup_le (hS_ne i) ?_
    rintro _ ⟨x, hx, rfl⟩
    exact hcomp_bound i x hx
  have hWR_zero : W_R = 0 := by linarith
  refine ⟨R, hR_lt_R₀, fun i x hx ↦ ?_⟩
  have hle := hpt_le_WR i x hx.le
  rw [hWR_zero] at hle
  have hnonneg : 0 ≤ Real.exp (-η i * x) * |z i x| := by positivity
  have hmul_zero : Real.exp (-η i * x) * |z i x| = 0 := le_antisymm hle hnonneg
  rcases mul_eq_zero.mp hmul_zero with hexp0 | habs0
  · exact absurd hexp0 (Real.exp_pos _).ne'
  · exact abs_eq_zero.mp habs0

end Papers.arxiv_2606_16544
