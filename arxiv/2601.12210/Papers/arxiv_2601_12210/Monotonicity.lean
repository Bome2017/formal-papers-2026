module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Alexander Medvedev, Anton V. Proskurnikov,
"Solvability of the Output Corridor Control Problem by Pulse-Modulated Feedback",
arXiv:2601.12210 (v2), https://arxiv.org/abs/2601.12210.
Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See Papers/arxiv_2601_12210/README.md.
-/

public import Papers.arxiv_2601_12210.Extrema

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.FinCases

/-!
# Continuity, Danskin Derivatives, and Monotonicity of 1-Cycle Extrema

This module formalizes the remaining results of Section 6.1 of `arXiv:2601.12210v2`
(`solvability-arxiv.tex`) and strengthens the v2 manuscript by resolving Remark 4.2:
* The extended 1-cycle output function $\hat{z}(\tau, T)$ on $[0, \infty) \times (0, \infty)$ and
  uniqueness of $\tau_1(T), \tau_2(T)$ as the global extrema of $\tau \mapsto \hat{z}(\tau, T)$ on
  $[0, \infty)$.
* Corollary 6.4 (`\label{cor:contin}`): continuity of $\tau_1, \tau_2, z_{\min}, z_{\max}$ on
  $(0, \infty)$.
* Strengthening v2 (resolving Remark 4.2, where the Danskin/monotonicity sketch is commented out in
  `solvability-arxiv.tex`): rigorous Danskin envelope derivative formulas
  $\dot{z}_{\min}(T) = \frac{\partial z}{\partial T}(\tau_1, T)$ and
  $\dot{z}_{\max}(T) = \frac{\partial z}{\partial T}(\tau_2, T)$, together with strict decrease of
  $z_{\min}, z_{\max}$ and strict increase of $z_{\max} - z_{\min}$ on $(0, \infty)$.

## Main declarations

* `Papers.arxiv_2601_12210.CascadeSystem.zHat`,
  `Papers.arxiv_2601_12210.CascadeSystem.zHat_eq_zMin_iff`,
  `Papers.arxiv_2601_12210.CascadeSystem.zHat_eq_zMax_iff`: extended 1-cycle output
  $\hat{z}(\tau, T)$.
* `Papers.arxiv_2601_12210.CascadeSystem.continuousOn_tau1`,
  `Papers.arxiv_2601_12210.CascadeSystem.continuousOn_tau2`,
  `Papers.arxiv_2601_12210.CascadeSystem.continuousOn_zMin`,
  `Papers.arxiv_2601_12210.CascadeSystem.continuousOn_zMax`: continuity of
  $\tau_1, \tau_2, z_{\min}, z_{\max}$ on $(0, \infty)$ (Corollary 6.4).
* `Papers.arxiv_2601_12210.CascadeSystem.zDerivT`,
  `Papers.arxiv_2601_12210.CascadeSystem.hasDerivAt_zMin`,
  `Papers.arxiv_2601_12210.CascadeSystem.hasDerivAt_zMax`: Danskin derivatives of
  $z_{\min}, z_{\max}$.
* `Papers.arxiv_2601_12210.CascadeSystem.zDerivT_neg`,
  `Papers.arxiv_2601_12210.CascadeSystem.strictAntiOn_zMin`,
  `Papers.arxiv_2601_12210.CascadeSystem.strictAntiOn_zMax`,
  `Papers.arxiv_2601_12210.CascadeSystem.zDerivT_tau2_sub_zDerivT_tau1_pos`,
  `Papers.arxiv_2601_12210.CascadeSystem.strictMonoOn_zMax_sub_zMin`: strict monotonicity results
  resolving Remark 4.2 of `solvability-arxiv.tex`.

## Source correspondence

* Section 6.1 ($\hat{z}(\tau, T)$) -> `Papers.arxiv_2601_12210.CascadeSystem.zHat`,
  `Papers.arxiv_2601_12210.CascadeSystem.isMinOn_zHat_Ici`,
  `Papers.arxiv_2601_12210.CascadeSystem.isMaxOn_zHat_Ici`
* `\label{cor:contin}` -> `Papers.arxiv_2601_12210.CascadeSystem.continuousOn_tau1`,
  `Papers.arxiv_2601_12210.CascadeSystem.continuousOn_tau2`,
  `Papers.arxiv_2601_12210.CascadeSystem.continuousOn_zMin`,
  `Papers.arxiv_2601_12210.CascadeSystem.continuousOn_zMax`
* Remark 4.2 (strengthening v2) -> `Papers.arxiv_2601_12210.CascadeSystem.zDerivT`,
  `Papers.arxiv_2601_12210.CascadeSystem.hasDerivAt_zMin`,
  `Papers.arxiv_2601_12210.CascadeSystem.hasDerivAt_zMax`,
  `Papers.arxiv_2601_12210.CascadeSystem.strictAntiOn_zMin`,
  `Papers.arxiv_2601_12210.CascadeSystem.strictAntiOn_zMax`,
  `Papers.arxiv_2601_12210.CascadeSystem.zDerivT_tau2_sub_zDerivT_tau1_pos`,
  `Papers.arxiv_2601_12210.CascadeSystem.strictMonoOn_zMax_sub_zMin`
-/

public section
noncomputable section
namespace Papers.arxiv_2601_12210
open Matrix NormedSpace

/-! ### Auxiliary Identities and Strict Convexity Lemmas for $\mu(s)$ -/

/-- For $s < 0$, $\mu(s) = (\mathrm{e}^{-s} - 1)^{-1} = \frac{\mathrm{e}^s}{1 - \mathrm{e}^s}$. -/
theorem muAux_eq_exp_div_one_sub_exp {s : ℝ} (hs : s < 0) :
    muAux s = Real.exp s / (1 - Real.exp s) := by
  have h1 := (exp_neg_sub_one_pos hs).ne'
  have h2 := (sub_pos.mpr (Real.exp_lt_one_iff.mpr hs)).ne'
  have hexp : Real.exp (-s) * Real.exp s = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  rw [muAux_apply]; field_simp; linear_combination -hexp
/-- For $s < 0$, $\mu(s) + 1 = (1 - \mathrm{e}^s)^{-1}$. -/
theorem muAux_add_one {s : ℝ} (hs : s < 0) : muAux s + 1 = (1 - Real.exp s)⁻¹ := by
  have h2 := (sub_pos.mpr (Real.exp_lt_one_iff.mpr hs)).ne'
  rw [muAux_eq_exp_div_one_sub_exp hs]; field_simp; ring
/-- The function $\mu$ is strictly increasing on $(-\infty, 0)$. -/
theorem strictMonoOn_muAux_Iio : StrictMonoOn muAux (Set.Iio 0) := by
  refine strictMonoOn_of_deriv_pos (convex_Iio 0)
    (fun _ hs ↦ (differentiableAt_muAux hs).continuousAt.continuousWithinAt) fun s hs ↦ ?_
  rw [interior_Iio] at hs; exact deriv_muAux_pos hs

private lemma hasDerivAt_muAux_neg_mul {T a : ℝ} (hT : 0 < T) (ha : 0 < a) :
    HasDerivAt (fun x ↦ muAux (-x * T))
      (-T * Real.exp (a * T) / (Real.exp (a * T) - 1) ^ 2) a := by
  have hfun : (fun x ↦ muAux (-x * T)) = fun x ↦ (Real.exp (x * T) - 1)⁻¹ := by
    ext x; simp [muAux_apply]
  rw [hfun]
  have hcomp : HasDerivAt (Real.exp ∘ fun x ↦ x * T) (Real.exp (a * T) * (1 * T)) a :=
    (Real.hasDerivAt_exp (a * T)).comp a ((hasDerivAt_id a).mul_const T)
  have hexp : HasDerivAt (fun x ↦ Real.exp (x * T) - 1) (Real.exp (a * T) * (1 * T)) a :=
    hcomp.sub_const 1
  exact (hexp.inv (sub_pos.mpr (Real.one_lt_exp_iff.mpr (mul_pos ha hT))).ne').congr_deriv (by ring)

private lemma sinh_sub_two_pos {x : ℝ} (hx : 0 < x) :
    0 < Real.exp x - Real.exp (-x) - 2 * x := by
  let q : ℝ → ℝ := fun u ↦ Real.exp u - Real.exp (-u) - 2 * u
  have hq : ∀ u : ℝ, HasDerivAt q (Real.exp u + Real.exp (-u) - 2) u := fun u ↦
    (((Real.hasDerivAt_exp u).sub ((Real.hasDerivAt_exp (-u)).comp u (hasDerivAt_neg u))).sub
      ((hasDerivAt_id u).const_mul 2)).congr_deriv (by ring)
  obtain ⟨c, hc, hce⟩ := exists_deriv_eq_slope q hx
    (fun u _ ↦ (hq u).continuousAt.continuousWithinAt)
    (fun u _ ↦ (hq u).differentiableAt.differentiableWithinAt)
  rw [(hq c).deriv] at hce
  have hexp : Real.exp c * Real.exp (-c) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have hsq : Real.exp c + Real.exp (-c) - 2 = Real.exp (-c) * (Real.exp c - 1) ^ 2 := by
    linear_combination (2 - Real.exp c) * hexp
  have hc_pos : 0 < Real.exp c + Real.exp (-c) - 2 := by
    rw [hsq]
    exact mul_pos (Real.exp_pos _) (sq_pos_of_pos (sub_pos.mpr (Real.one_lt_exp_iff.mpr hc.1)))
  rw [hce, div_pos_iff_of_pos_right (sub_pos.mpr hx)] at hc_pos
  have hq0 : q 0 = 0 := by simp [q]
  linarith

private lemma exp_sub_exp_neg_pos {u : ℝ} (hu : 0 < u) : 0 < Real.exp u - Real.exp (-u) := by
  linarith [Real.exp_lt_one_iff.mpr (neg_neg_of_pos hu), Real.one_lt_exp_iff.mpr hu]
private def cothMul (u : ℝ) : ℝ :=
  u * (Real.exp u + Real.exp (-u)) / (Real.exp u - Real.exp (-u))
private lemma hasDerivAt_cothMul {u : ℝ} (hu : 0 < u) :
    HasDerivAt cothMul ((Real.exp (2 * u) - Real.exp (-(2 * u)) - 4 * u) /
      (Real.exp u - Real.exp (-u)) ^ 2) u := by
  unfold cothMul
  have h1 : HasDerivAt (fun v ↦ Real.exp (-v)) (-Real.exp (-u)) u :=
    ((Real.hasDerivAt_exp (-u)).comp u (hasDerivAt_neg u)).congr_deriv (by ring)
  have hsum : HasDerivAt (fun v ↦ Real.exp v + Real.exp (-v))
      (Real.exp u - Real.exp (-u)) u := ((Real.hasDerivAt_exp u).add h1).congr_deriv (by ring)
  have hdiff : HasDerivAt (fun v ↦ Real.exp v - Real.exp (-v))
      (Real.exp u + Real.exp (-u)) u := ((Real.hasDerivAt_exp u).sub h1).congr_deriv (by ring)
  have hnum : HasDerivAt (fun v ↦ v * (Real.exp v + Real.exp (-v)))
      (1 * (Real.exp u + Real.exp (-u)) + u * (Real.exp u - Real.exp (-u))) u :=
    (hasDerivAt_id u).mul hsum
  refine (hnum.div hdiff (exp_sub_exp_neg_pos hu).ne').congr_deriv ?_; congr 1
  have hexp1 : Real.exp (2 * u) = Real.exp u * Real.exp u := by rw [← Real.exp_add, two_mul]
  have hexp2 : Real.exp (-(2 * u)) = Real.exp (-u) * Real.exp (-u) := by
    rw [← Real.exp_add]; congr 1; ring
  have hexp3 : Real.exp u * Real.exp (-u) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  rw [hexp1, hexp2]; linear_combination -4 * u * hexp3

private lemma strictMonoOn_cothMul_Ioi : StrictMonoOn cothMul (Set.Ioi 0) := by
  refine strictMonoOn_of_deriv_pos (convex_Ioi 0)
    (fun u hu ↦ (hasDerivAt_cothMul hu).continuousAt.continuousWithinAt) fun u hu ↦ ?_
  rw [interior_Ioi] at hu; rw [(hasDerivAt_cothMul hu).deriv]
  have hnum : 0 < Real.exp (2 * u) - Real.exp (-(2 * u)) - 4 * u := by
    linarith [sinh_sub_two_pos (mul_pos two_pos hu)]
  exact div_pos hnum (sq_pos_of_pos (exp_sub_exp_neg_pos hu))

private def sinhRatio (Δ T a : ℝ) : ℝ :=
  (Real.exp (a * (Δ / 2)) - Real.exp (-(a * (Δ / 2)))) /
    (Real.exp (a * (T / 2)) - Real.exp (-(a * (T / 2))))
private lemma sinhRatio_pos {Δ T a : ℝ} (hΔ : 0 < Δ) (hT : 0 < T) (ha : 0 < a) :
    0 < sinhRatio Δ T a :=
  div_pos (exp_sub_exp_neg_pos (mul_pos ha (half_pos hΔ)))
    (exp_sub_exp_neg_pos (mul_pos ha (half_pos hT)))
private lemma hasDerivAt_exp_sub_exp_neg_mul (c a : ℝ) :
    HasDerivAt (fun x ↦ Real.exp (x * c) - Real.exp (-(x * c)))
      (c * (Real.exp (a * c) + Real.exp (-(a * c)))) a := by
  have hlin : HasDerivAt (fun x ↦ x * c) (1 * c) a := (hasDerivAt_id a).mul_const c
  have h1 : HasDerivAt (Real.exp ∘ fun x ↦ x * c) (Real.exp (a * c) * (1 * c)) a :=
    (Real.hasDerivAt_exp (a * c)).comp a hlin
  have h2 : HasDerivAt (Real.exp ∘ fun x ↦ -(x * c)) (Real.exp (-(a * c)) * -(1 * c)) a :=
    (Real.hasDerivAt_exp (-(a * c))).comp a hlin.neg
  exact (h1.sub h2).congr_deriv (by ring)

private lemma strictAntiOn_sinhRatio_Ioi {Δ T : ℝ} (hΔ : 0 < Δ) (hΔT : Δ < T) :
    StrictAntiOn (sinhRatio Δ T) (Set.Ioi 0) := by
  have hT : 0 < T := hΔ.trans hΔT
  have hd : ∀ a > 0, HasDerivAt (sinhRatio Δ T)
      ((Δ / 2 * (Real.exp (a * (Δ / 2)) + Real.exp (-(a * (Δ / 2)))) *
          (Real.exp (a * (T / 2)) - Real.exp (-(a * (T / 2)))) -
        (Real.exp (a * (Δ / 2)) - Real.exp (-(a * (Δ / 2)))) *
          (T / 2 * (Real.exp (a * (T / 2)) + Real.exp (-(a * (T / 2)))))) /
        (Real.exp (a * (T / 2)) - Real.exp (-(a * (T / 2)))) ^ 2) a := fun a ha ↦
    (hasDerivAt_exp_sub_exp_neg_mul (Δ / 2) a).div
      (hasDerivAt_exp_sub_exp_neg_mul (T / 2) a)
      (exp_sub_exp_neg_pos (mul_pos ha (half_pos hT))).ne'
  refine strictAntiOn_of_deriv_neg (convex_Ioi 0)
    (fun a ha ↦ (hd a ha).continuousAt.continuousWithinAt) fun a ha ↦ ?_
  rw [interior_Ioi] at ha; rw [(hd a ha).deriv]
  have hu₁ : 0 < a * (Δ / 2) := mul_pos ha (half_pos hΔ)
  have hu₂ : 0 < a * (T / 2) := mul_pos ha (half_pos hT)
  have hcoth := strictMonoOn_cothMul_Ioi hu₁ hu₂
    (mul_lt_mul_of_pos_left (div_lt_div_of_pos_right hΔT two_pos) ha)
  unfold cothMul at hcoth
  rw [div_lt_div_iff₀ (exp_sub_exp_neg_pos hu₁) (exp_sub_exp_neg_pos hu₂)] at hcoth
  have hnum : Δ / 2 * (Real.exp (a * (Δ / 2)) + Real.exp (-(a * (Δ / 2)))) *
      (Real.exp (a * (T / 2)) - Real.exp (-(a * (T / 2)))) -
    (Real.exp (a * (Δ / 2)) - Real.exp (-(a * (Δ / 2)))) *
      (T / 2 * (Real.exp (a * (T / 2)) + Real.exp (-(a * (T / 2))))) < 0 := by
    by_contra hge; linarith [mul_nonneg ha.le (not_lt.mp hge)]
  exact div_neg_of_neg_of_pos hnum (sq_pos_of_pos (exp_sub_exp_neg_pos hu₂))

private lemma muAux_deriv_ratio_eq_sinhRatio_sq {Δ T a : ℝ}
    (hΔ : 0 < Δ) (hT : 0 < T) (ha : 0 < a) :
    (-T * Real.exp (a * T) / (Real.exp (a * T) - 1) ^ 2) /
      (-Δ * Real.exp (a * Δ) / (Real.exp (a * Δ) - 1) ^ 2) =
      (T / Δ) * (sinhRatio Δ T a) ^ 2 := by
  unfold sinhRatio
  have h1 := (sub_pos.mpr (Real.one_lt_exp_iff.mpr (mul_pos ha hT))).ne'
  have h2 := (sub_pos.mpr (Real.one_lt_exp_iff.mpr (mul_pos ha hΔ))).ne'
  have h3 := (exp_sub_exp_neg_pos (mul_pos ha (half_pos hT))).ne'
  have hid : ∀ c : ℝ,
      (Real.exp (a * (c / 2)) - Real.exp (-(a * (c / 2)))) ^ 2 * Real.exp (a * c) =
        (Real.exp (a * c) - 1) ^ 2 := fun c ↦ by
    have hmul1 : Real.exp (a * (c / 2)) * Real.exp (a * (c / 2)) = Real.exp (a * c) := by
      rw [← Real.exp_add]; congr 1; ring
    have hmul2 : Real.exp (a * (c / 2)) * Real.exp (-(a * (c / 2))) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    have hmul3 : Real.exp (-(a * (c / 2))) * Real.exp (a * c) = Real.exp (a * (c / 2)) := by
      rw [← Real.exp_add]; congr 1; ring
    calc (Real.exp (a * (c / 2)) - Real.exp (-(a * (c / 2)))) ^ 2 * Real.exp (a * c)
        = (Real.exp (a * (c / 2)) * Real.exp (a * (c / 2)) -
            2 * (Real.exp (a * (c / 2)) * Real.exp (-(a * (c / 2)))) +
            Real.exp (-(a * (c / 2))) * Real.exp (-(a * (c / 2)))) * Real.exp (a * c) := by ring
      _ = Real.exp (a * c) * Real.exp (a * c) - 2 * Real.exp (a * c) +
            Real.exp (-(a * (c / 2))) * (Real.exp (-(a * (c / 2))) * Real.exp (a * c)) := by
          rw [hmul1, hmul2]; ring
      _ = (Real.exp (a * c) - 1) ^ 2 := by
          rw [hmul3, mul_comm (Real.exp (-(a * (c / 2)))), hmul2]; ring
  have hΔ_ne := hΔ.ne'; have hexpΔ := (Real.exp_pos (a * Δ)).ne'
  rw [div_pow, ← hid T, ← hid Δ]; field_simp

private lemma exists_muAux_ratio_eq_sinhRatio_sq {Δ T u v : ℝ} (hΔ : 0 < Δ) (hT : 0 < T)
    (hu : 0 < u) (huv : u < v) :
    ∃ c ∈ Set.Ioo u v, 0 < c ∧ 0 < muAux (-u * Δ) - muAux (-v * Δ) ∧
      (muAux (-u * T) - muAux (-v * T)) / (muAux (-u * Δ) - muAux (-v * Δ)) =
        (T / Δ) * (sinhRatio Δ T c) ^ 2 := by
  let f : ℝ → ℝ := fun x ↦ muAux (-x * T)
  let f' : ℝ → ℝ := fun x ↦ -T * Real.exp (x * T) / (Real.exp (x * T) - 1) ^ 2
  let g : ℝ → ℝ := fun x ↦ muAux (-x * Δ)
  let g' : ℝ → ℝ := fun x ↦ -Δ * Real.exp (x * Δ) / (Real.exp (x * Δ) - 1) ^ 2
  have hdf : ∀ x > 0, HasDerivAt f (f' x) x := fun _ hx ↦ hasDerivAt_muAux_neg_mul hT hx
  have hdg : ∀ x > 0, HasDerivAt g (g' x) x := fun _ hx ↦ hasDerivAt_muAux_neg_mul hΔ hx
  obtain ⟨c, hc, hce⟩ := exists_ratio_hasDerivAt_eq_ratio_slope f f' huv
    (fun x hx ↦ (hdf x (lt_of_lt_of_le hu hx.1)).continuousAt.continuousWithinAt)
    (fun x hx ↦ hdf x (hu.trans hx.1)) g g'
    (fun x hx ↦ (hdg x (lt_of_lt_of_le hu hx.1)).continuousAt.continuousWithinAt)
    (fun x hx ↦ hdg x (hu.trans hx.1))
  have hc_pos : 0 < c := hu.trans hc.1
  have hg' : g' c ≠ 0 := div_ne_zero (mul_ne_zero (neg_ne_zero.mpr hΔ.ne') (Real.exp_pos _).ne')
    (sq_pos_of_pos (sub_pos.mpr (Real.one_lt_exp_iff.mpr (mul_pos hc_pos hΔ)))).ne'
  have hg_pos : 0 < g u - g v := sub_pos.mpr (strictMonoOn_muAux_Iio
    (mul_neg_of_neg_of_pos (neg_neg_of_pos (hu.trans huv)) hΔ)
    (mul_neg_of_neg_of_pos (neg_neg_of_pos hu) hΔ)
    (mul_lt_mul_of_pos_right (neg_lt_neg huv) hΔ))
  refine ⟨c, hc, hc_pos, hg_pos, ?_⟩
  rw [← muAux_deriv_ratio_eq_sinhRatio_sq hΔ hT hc_pos]
  exact (div_eq_div_iff hg_pos.ne' hg').mpr (by linear_combination hce)

/-- Three-point ratio inequality for $\mu(s) = (\mathrm{e}^{-s} - 1)^{-1}$ under period scaling:
for $0 < \Delta < T$ and $0 < a_1 < a_2 < a_3$,
$(\mu(-a_2 T) - \mu(-a_3 T))(\mu(-a_1 \Delta) - \mu(-a_2 \Delta))
  < (\mu(-a_1 T) - \mu(-a_2 T))(\mu(-a_2 \Delta) - \mu(-a_3 \Delta))$. -/
theorem muAux_cross_diff_pos {Δ T a₁ a₂ a₃ : ℝ}
    (hΔ : 0 < Δ) (hΔT : Δ < T) (ha₁ : 0 < a₁) (h₁₂ : a₁ < a₂) (h₂₃ : a₂ < a₃) :
    (muAux (-a₂ * T) - muAux (-a₃ * T)) * (muAux (-a₁ * Δ) - muAux (-a₂ * Δ)) <
      (muAux (-a₁ * T) - muAux (-a₂ * T)) * (muAux (-a₂ * Δ) - muAux (-a₃ * Δ)) := by
  have hT : 0 < T := hΔ.trans hΔT
  obtain ⟨c₁, hc₁, hc₁_pos, hg₁₂, hr₁⟩ := exists_muAux_ratio_eq_sinhRatio_sq hΔ hT ha₁ h₁₂
  obtain ⟨c₂, hc₂, hc₂_pos, hg₂₃, hr₂⟩ :=
    exists_muAux_ratio_eq_sinhRatio_sq hΔ hT (ha₁.trans h₁₂) h₂₃
  have hlt_sinh := strictAntiOn_sinhRatio_Ioi hΔ hΔT hc₁_pos hc₂_pos (hc₁.2.trans hc₂.1)
  have hpos_sinh : 0 < sinhRatio Δ T c₂ := sinhRatio_pos hΔ hT hc₂_pos
  have hsq_lt : (sinhRatio Δ T c₂) ^ 2 < (sinhRatio Δ T c₁) ^ 2 := sq_lt_sq.mpr
    (by rw [abs_of_pos hpos_sinh, abs_of_pos (hpos_sinh.trans hlt_sinh)]; exact hlt_sinh)
  refine (div_lt_div_iff₀ hg₂₃ hg₁₂).mp ?_
  rw [hr₁, hr₂]; exact mul_lt_mul_of_pos_left hsq_lt (div_pos hT hΔ)

namespace CascadeSystem

variable (sys : CascadeSystem)

/-! ### Extended Function $\hat{z}(\tau, T)$ and Corollary 7 (`\label{cor:contin}`) -/

/-- The extended normalized 1-cycle output function
$\hat{z}(\tau, T) = \begin{cases} z(\tau, T), & \tau \le T, \\ z(T, T), & \tau > T \end{cases}$
on $[0, \infty) \times (0, \infty)$ (Section 6.1, line 392). -/
def zHat (τ T : ℝ) : ℝ := if τ ≤ T then sys.zOutput τ T else sys.zOutput T T
theorem zHat_def (τ T : ℝ) :
    sys.zHat τ T = if τ ≤ T then sys.zOutput τ T else sys.zOutput T T := by rfl
@[simp, grind =] theorem zHat_apply (τ T : ℝ) :
    sys.zHat τ T = if τ ≤ T then sys.zOutput τ T else sys.zOutput T T := by rfl
/-- On $(-\infty, T]$, $\hat{z}(\tau, T) = z(\tau, T)$. -/
theorem zHat_of_le {τ T : ℝ} (h : τ ≤ T) : sys.zHat τ T = sys.zOutput τ T := by simp [zHat, h]
/-- On $(T, \infty)$, $\hat{z}(\tau, T) = z(T, T)$. -/
theorem zHat_of_gt {τ T : ℝ} (h : T < τ) : sys.zHat τ T = sys.zOutput T T := by
  simp [zHat, not_le.mpr h]
/-- Representation of $\hat{z}(\tau, T)$ as $z(\min(\tau, T), T)$. -/
theorem zHat_eq_zOutput_min (τ T : ℝ) : sys.zHat τ T = sys.zOutput (min τ T) T := by
  by_cases h : τ ≤ T
  · rw [sys.zHat_of_le h, min_eq_left h]
  · rw [sys.zHat_of_gt (not_le.mp h), min_eq_right (not_le.mp h).le]
/-- For $T > 0$, $\hat{z}(\tau_1(T), T) = z_{\min}(T)$. -/
theorem zHat_tau1 {T : ℝ} (hT : 0 < T) : sys.zHat (sys.tau1 T) T = sys.zMin T := by
  rw [sys.zHat_of_le (sys.tau1_lt_self hT).le, ← zMin_def]
/-- For $T > 0$, $\hat{z}(\tau_2(T), T) = z_{\max}(T)$. -/
theorem zHat_tau2 {T : ℝ} (hT : 0 < T) : sys.zHat (sys.tau2 T) T = sys.zMax T := by
  rw [sys.zHat_of_le (sys.tau2_lt_self hT).le, ← zMax_def]
/-- For $T > 0$ and $\tau \ge 0$, $z_{\min}(T) \le \hat{z}(\tau, T)$. -/
theorem zMin_le_zHat {τ T : ℝ} (hT : 0 < T) (hτ : 0 ≤ τ) : sys.zMin T ≤ sys.zHat τ T := by
  by_cases h : τ ≤ T
  · rw [sys.zHat_of_le h]; exact sys.zMin_le_zOutput hT ⟨hτ, h⟩
  · rw [sys.zHat_of_gt (not_le.mp h), ← sys.zOutput_zero_eq_self hT]
    exact (sys.zMin_lt_zOutput_zero hT).le
/-- Strict global minimum of $\hat{z}(\cdot, T)$ at $\tau_1(T)$ on $[0, \infty)$:
for $T > 0$ and $\tau \ge 0$ with $\tau \ne \tau_1(T)$, $z_{\min}(T) < \hat{z}(\tau, T)$. -/
theorem zMin_lt_zHat {τ T : ℝ} (hT : 0 < T) (hτ : 0 ≤ τ) (hne : τ ≠ sys.tau1 T) :
    sys.zMin T < sys.zHat τ T := by
  by_cases h : τ ≤ T
  · rw [sys.zHat_of_le h]; exact sys.zMin_lt_zOutput hT ⟨hτ, h⟩ hne
  · rw [sys.zHat_of_gt (not_le.mp h), ← sys.zOutput_zero_eq_self hT]
    exact sys.zMin_lt_zOutput_zero hT
/-- **Section 6.1 (line 394)**: for $T > 0$ and $\tau \ge 0$,
$\hat{z}(\tau, T) = z_{\min}(T) \leftrightarrow \tau = \tau_1(T)$. -/
theorem zHat_eq_zMin_iff {τ T : ℝ} (hT : 0 < T) (hτ : 0 ≤ τ) :
    sys.zHat τ T = sys.zMin T ↔ τ = sys.tau1 T :=
  ⟨fun heq ↦ by_contra fun hne ↦ (sys.zMin_lt_zHat hT hτ hne).ne' heq,
    fun h ↦ h ▸ sys.zHat_tau1 hT⟩
/-- **Section 6.1 (line 394)**: for $T > 0$, $\tau_1(T)$ is a global minimum of
$\tau \mapsto \hat{z}(\tau, T)$ on $[0, \infty)$. -/
theorem isMinOn_zHat_Ici {T : ℝ} (hT : 0 < T) :
    IsMinOn (fun τ ↦ sys.zHat τ T) (Set.Ici 0) (sys.tau1 T) := fun τ hτ ↦ by
  change sys.zHat (sys.tau1 T) T ≤ sys.zHat τ T
  rw [sys.zHat_tau1 hT]; exact sys.zMin_le_zHat hT hτ
/-- For $T > 0$ and $\tau \ge 0$, $\hat{z}(\tau, T) \le z_{\max}(T)$. -/
theorem zHat_le_zMax {τ T : ℝ} (hT : 0 < T) (hτ : 0 ≤ τ) : sys.zHat τ T ≤ sys.zMax T := by
  by_cases h : τ ≤ T
  · rw [sys.zHat_of_le h]; exact sys.zOutput_le_zMax hT ⟨hτ, h⟩
  · rw [sys.zHat_of_gt (not_le.mp h), ← sys.zOutput_zero_eq_self hT]
    exact (sys.zOutput_zero_lt_zMax hT).le
/-- Strict global maximum of $\hat{z}(\cdot, T)$ at $\tau_2(T)$ on $[0, \infty)$:
for $T > 0$ and $\tau \ge 0$ with $\tau \ne \tau_2(T)$, $\hat{z}(\tau, T) < z_{\max}(T)$. -/
theorem zHat_lt_zMax {τ T : ℝ} (hT : 0 < T) (hτ : 0 ≤ τ) (hne : τ ≠ sys.tau2 T) :
    sys.zHat τ T < sys.zMax T := by
  by_cases h : τ ≤ T
  · rw [sys.zHat_of_le h]; exact sys.zOutput_lt_zMax hT ⟨hτ, h⟩ hne
  · rw [sys.zHat_of_gt (not_le.mp h), ← sys.zOutput_zero_eq_self hT]
    exact sys.zOutput_zero_lt_zMax hT
/-- **Section 6.1 (line 394)**: for $T > 0$ and $\tau \ge 0$,
$\hat{z}(\tau, T) = z_{\max}(T) \leftrightarrow \tau = \tau_2(T)$. -/
theorem zHat_eq_zMax_iff {τ T : ℝ} (hT : 0 < T) (hτ : 0 ≤ τ) :
    sys.zHat τ T = sys.zMax T ↔ τ = sys.tau2 T :=
  ⟨fun heq ↦ by_contra fun hne ↦ (sys.zHat_lt_zMax hT hτ hne).ne heq,
    fun h ↦ h ▸ sys.zHat_tau2 hT⟩
/-- **Section 6.1 (line 394)**: for $T > 0$, $\tau_2(T)$ is a global maximum of
$\tau \mapsto \hat{z}(\tau, T)$ on $[0, \infty)$. -/
theorem isMaxOn_zHat_Ici {T : ℝ} (hT : 0 < T) :
    IsMaxOn (fun τ ↦ sys.zHat τ T) (Set.Ici 0) (sys.tau2 T) := fun τ hτ ↦ by
  change sys.zHat τ T ≤ sys.zHat (sys.tau2 T) T
  rw [sys.zHat_tau2 hT]; exact sys.zHat_le_zMax hT hτ

/-! ### Joint Continuity and Corollary 7 (`\label{cor:contin}`) -/

private lemma hasDerivAt_inv_one_sub_exp_mul (i : Fin 3) {T : ℝ} (hT : 0 < T) :
    HasDerivAt (fun s ↦ (1 - Real.exp (s * sys.poles i))⁻¹)
      (sys.poles i * Real.exp (T * sys.poles i) / (1 - Real.exp (T * sys.poles i)) ^ 2) T := by
  have hneg : T * sys.poles i < 0 := mul_neg_of_pos_of_neg hT (sys.poles_neg i)
  have hne : 1 - Real.exp (T * sys.poles i) ≠ 0 :=
    (sub_pos.mpr (Real.exp_lt_one_iff.mpr hneg)).ne'
  have hlin : HasDerivAt (fun s ↦ s * sys.poles i) (sys.poles i) T := by
    simpa using (hasDerivAt_id T).mul_const (sys.poles i)
  have hexp : HasDerivAt (fun s ↦ 1 - Real.exp (s * sys.poles i))
      (-(Real.exp (T * sys.poles i) * sys.poles i)) T := by
    simpa using ((Real.hasDerivAt_exp (T * sys.poles i)).comp T hlin).const_sub 1
  convert hexp.inv hne using 1; ring

private lemma continuousAt_uncurry_of_eq_expPoly (F : ℝ → ℝ → ℝ) (c : ℝ → Fin 3 → ℝ)
    (hF : ∀ τ {T : ℝ}, 0 < T → F τ T = expPoly sys.poles (c T) τ) {p : ℝ × ℝ} (hp : 0 < p.2)
    (hc : ∀ i : Fin 3, ContinuousAt (fun s ↦ c s i) p.2) :
    ContinuousAt (Function.uncurry F) p := by
  have hmem : Set.univ ×ˢ Set.Ioi (0 : ℝ) ∈ nhds p :=
    prod_mem_nhds Filter.univ_mem (isOpen_Ioi.mem_nhds hp)
  have heq : Function.uncurry F =ᶠ[nhds p]
      fun q : ℝ × ℝ ↦ c q.2 0 * Real.exp (q.1 * sys.poles 0) +
        c q.2 1 * Real.exp (q.1 * sys.poles 1) + c q.2 2 * Real.exp (q.1 * sys.poles 2) := by
    filter_upwards [hmem] with q hq
    change F q.1 q.2 = _; rw [hF q.1 hq.2, expPoly_apply, Fin.sum_univ_three]
  refine ContinuousAt.congr ?_ heq.symm
  have hterm : ∀ i : Fin 3,
      ContinuousAt (fun q : ℝ × ℝ ↦ c q.2 i * Real.exp (q.1 * sys.poles i)) p :=
    fun i ↦ ((hc i).comp continuousAt_snd).mul
      (Real.continuous_exp.comp (continuous_fst.mul continuous_const)).continuousAt
  exact ((hterm 0).add (hterm 1)).add (hterm 2)

/-- For $T > 0$ and $i \in \{0, 1, 2\}$, $s \mapsto c_i(s)$ is continuous at $T$. -/
theorem continuousAt_zModalCoeff (i : Fin 3) {T : ℝ} (hT : 0 < T) :
    ContinuousAt (fun s ↦ sys.zModalCoeff s i) T := by
  have hd := ((sys.hasDerivAt_inv_one_sub_exp_mul i hT).const_mul (sys.modalWeight i)).continuousAt
  simpa only [zModalCoeff_def, div_eq_mul_inv] using hd
/-- Joint continuity of $(\tau, T) \mapsto z(\tau, T)$ at any $(\tau_0, T_0)$ with $T_0 > 0$. -/
theorem continuousAt_zOutput_uncurry {p : ℝ × ℝ} (hp : 0 < p.2) :
    ContinuousAt (Function.uncurry sys.zOutput) p :=
  sys.continuousAt_uncurry_of_eq_expPoly sys.zOutput sys.zModalCoeff sys.zOutput_eq_expPoly hp
    fun i ↦ sys.continuousAt_zModalCoeff i hp
/-- Joint continuity of $(\tau, T) \mapsto \hat{z}(\tau, T)$ at any $(\tau_0, T_0)$ with
$T_0 > 0$. -/
theorem continuousAt_zHat_uncurry {p : ℝ × ℝ} (hp : 0 < p.2) :
    ContinuousAt (Function.uncurry sys.zHat) p := by
  have hfun : Function.uncurry sys.zHat =
      (Function.uncurry sys.zOutput) ∘ fun q : ℝ × ℝ ↦ (min q.1 q.2, q.2) := by
    ext q; exact sys.zHat_eq_zOutput_min q.1 q.2
  rw [hfun]
  exact ContinuousAt.comp (g := Function.uncurry sys.zOutput)
    (f := fun q : ℝ × ℝ ↦ (min q.1 q.2, q.2))
    (sys.continuousAt_zOutput_uncurry (p := (min p.1 p.2, p.2)) hp)
    ((continuous_fst.min continuous_snd).prodMk continuous_snd).continuousAt
/-- Joint continuity of $(\tau, T) \mapsto \frac{\partial z}{\partial \tau}(\tau, T)$ at any
$(\tau_0, T_0)$ with $T_0 > 0$. -/
theorem continuousAt_zDerivTau_uncurry {p : ℝ × ℝ} (hp : 0 < p.2) :
    ContinuousAt (Function.uncurry sys.zDerivTau) p :=
  sys.continuousAt_uncurry_of_eq_expPoly sys.zDerivTau
    (fun T i ↦ sys.zModalCoeff T i * sys.poles i) sys.zDerivTau_eq_expPoly hp
    fun i ↦ (sys.continuousAt_zModalCoeff i hp).mul continuousAt_const
/-- For fixed $\tau \in \mathbb{R}$ and $T > 0$, $s \mapsto z(\tau, s)$ is continuous at $T$. -/
theorem continuousAt_zOutput_right (τ : ℝ) {T : ℝ} (hT : 0 < T) :
    ContinuousAt (fun s ↦ sys.zOutput τ s) T :=
  (sys.continuousAt_zOutput_uncurry (p := (τ, T)) hT).comp
    (continuousAt_const.prodMk continuousAt_id)
/-- For fixed $\tau \in \mathbb{R}$, $s \mapsto z(\tau, s)$ is continuous on $(0, \infty)$. -/
theorem continuousOn_zOutput_right (τ : ℝ) :
    ContinuousOn (fun s ↦ sys.zOutput τ s) (Set.Ioi 0) :=
  fun _ hT ↦ (sys.continuousAt_zOutput_right τ hT).continuousWithinAt
/-- For fixed $\tau \in \mathbb{R}$ and $T > 0$,
$s \mapsto \frac{\partial z}{\partial \tau}(\tau, s)$ is continuous at $T$. -/
theorem continuousAt_zDerivTau_right (τ : ℝ) {T : ℝ} (hT : 0 < T) :
    ContinuousAt (fun s ↦ sys.zDerivTau τ s) T :=
  (sys.continuousAt_zDerivTau_uncurry (p := (τ, T)) hT).comp
    (continuousAt_const.prodMk continuousAt_id)
/-- For fixed $\tau \in \mathbb{R}$, $s \mapsto \frac{\partial z}{\partial \tau}(\tau, s)$ is
continuous on $(0, \infty)$. -/
theorem continuousOn_zDerivTau_right (τ : ℝ) :
    ContinuousOn (fun s ↦ sys.zDerivTau τ s) (Set.Ioi 0) :=
  fun _ hT ↦ (sys.continuousAt_zDerivTau_right τ hT).continuousWithinAt

private lemma mem_Ioo_tau1_tau2_of_zDerivTau_pos {τ T : ℝ} (hT : 0 < T)
    (hpos : 0 < sys.zDerivTau τ T) : τ ∈ Set.Ioo (sys.tau1 T) (sys.tau2 T) := by
  refine ⟨by_contra fun hle₁ ↦ ?_, by_contra fun hge₂ ↦ ?_⟩
  · rcases eq_or_lt_of_le (not_lt.mp hle₁) with rfl | hlt₁
    · exact hpos.ne' (sys.zDerivTau_tau1 hT)
    · exact lt_asymm hpos (sys.zDerivTau_neg_of_lt_tau1 hT hlt₁)
  · rcases eq_or_lt_of_le (not_lt.mp hge₂) with rfl | hgt₂
    · exact hpos.ne' (sys.zDerivTau_tau2 hT)
    · exact lt_asymm hpos (sys.zDerivTau_neg_of_tau2_lt hT hgt₂)
private lemma lt_tau1_of_lt_tau2_of_zDerivTau_neg {τ T : ℝ} (hT : 0 < T)
    (h₂ : τ < sys.tau2 T) (hneg : sys.zDerivTau τ T < 0) : τ < sys.tau1 T := by
  by_contra hge₁
  rcases eq_or_lt_of_le (not_lt.mp hge₁) with rfl | hgt₁
  · exact hneg.ne (sys.zDerivTau_tau1 hT)
  · exact lt_asymm hneg (sys.zDerivTau_pos_of_mem_Ioo hT ⟨hgt₁, h₂⟩)
private lemma tau2_lt_of_tau1_lt_of_zDerivTau_neg {τ T : ℝ} (hT : 0 < T)
    (h₁ : sys.tau1 T < τ) (hneg : sys.zDerivTau τ T < 0) : sys.tau2 T < τ := by
  by_contra hle₂
  rcases eq_or_lt_of_le (not_lt.mp hle₂) with rfl | hlt₂
  · exact hneg.ne (sys.zDerivTau_tau2 hT)
  · exact lt_asymm hneg (sys.zDerivTau_pos_of_mem_Ioo hT ⟨h₁, hlt₂⟩)

/-- **Corollary 7 (`\label{cor:contin}`)**: the minimum time function $\tau_1$ is continuous at
every $T > 0$. -/
theorem continuousAt_tau1 {T : ℝ} (hT : 0 < T) : ContinuousAt sys.tau1 T := by
  rw [ContinuousAt, Metric.tendsto_nhds]; intro ε hε
  let δ : ℝ := min (ε / 2) ((sys.tau2 T - sys.tau1 T) / 2)
  have hδ_pos : 0 < δ := lt_min (half_pos hε) (half_pos (sub_pos.mpr (sys.tau1_lt_tau2 hT)))
  let a : ℝ := sys.tau1 T - δ; let b : ℝ := sys.tau1 T + δ
  have ha_lt : a < sys.tau1 T := sub_lt_self _ hδ_pos
  have hb_mem : b ∈ Set.Ioo (sys.tau1 T) (sys.tau2 T) :=
    ⟨lt_add_of_pos_right _ hδ_pos,
      by linarith [min_le_right (ε / 2) ((sys.tau2 T - sys.tau1 T) / 2)]⟩
  filter_upwards [isOpen_Ioi.mem_nhds hT,
    (sys.continuousAt_zDerivTau_right a hT).eventually
      (gt_mem_nhds (sys.zDerivTau_neg_of_lt_tau1 hT ha_lt)),
    (sys.continuousAt_zDerivTau_right b hT).eventually
      (lt_mem_nhds (sys.zDerivTau_pos_of_mem_Ioo hT hb_mem))] with T' hT' ha' hb'
  have hb_Ioo := sys.mem_Ioo_tau1_tau2_of_zDerivTau_pos hT' hb'
  have ha_lt' :=
    sys.lt_tau1_of_lt_tau2_of_zDerivTau_neg hT' ((ha_lt.trans hb_mem.1).trans hb_Ioo.2) ha'
  rw [Real.dist_eq, abs_lt]
  have hδ_lt_ε : δ < ε := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hε)
  exact ⟨by linarith [ha_lt'], by linarith [hb_Ioo.1]⟩
/-- **Corollary 7 (`\label{cor:contin}`)**: the maximum time function $\tau_2$ is continuous at
every $T > 0$. -/
theorem continuousAt_tau2 {T : ℝ} (hT : 0 < T) : ContinuousAt sys.tau2 T := by
  rw [ContinuousAt, Metric.tendsto_nhds]; intro ε hε
  let δ : ℝ := min (ε / 2) ((sys.tau2 T - sys.tau1 T) / 2)
  have hδ_pos : 0 < δ := lt_min (half_pos hε) (half_pos (sub_pos.mpr (sys.tau1_lt_tau2 hT)))
  let a : ℝ := sys.tau2 T - δ; let b : ℝ := sys.tau2 T + δ
  have ha_mem : a ∈ Set.Ioo (sys.tau1 T) (sys.tau2 T) :=
    ⟨by linarith [min_le_right (ε / 2) ((sys.tau2 T - sys.tau1 T) / 2)], sub_lt_self _ hδ_pos⟩
  have hb_gt : sys.tau2 T < b := lt_add_of_pos_right _ hδ_pos
  filter_upwards [isOpen_Ioi.mem_nhds hT,
    (sys.continuousAt_zDerivTau_right a hT).eventually
      (lt_mem_nhds (sys.zDerivTau_pos_of_mem_Ioo hT ha_mem)),
    (sys.continuousAt_zDerivTau_right b hT).eventually
      (gt_mem_nhds (sys.zDerivTau_neg_of_tau2_lt hT hb_gt))] with T' hT' ha' hb'
  have ha_Ioo := sys.mem_Ioo_tau1_tau2_of_zDerivTau_pos hT' ha'
  have hb_gt' :=
    sys.tau2_lt_of_tau1_lt_of_zDerivTau_neg hT' (ha_Ioo.1.trans (ha_mem.2.trans hb_gt)) hb'
  rw [Real.dist_eq, abs_lt]
  have hδ_lt_ε : δ < ε := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hε)
  exact ⟨by linarith [ha_Ioo.2], by linarith [hb_gt']⟩
/-- **Corollary 7 (`\label{cor:contin}`)**: $\tau_1$ is continuous on $(0, \infty)$. -/
theorem continuousOn_tau1 : ContinuousOn sys.tau1 (Set.Ioi 0) :=
  fun _ hT ↦ (sys.continuousAt_tau1 hT).continuousWithinAt
/-- **Corollary 7 (`\label{cor:contin}`)**: $\tau_2$ is continuous on $(0, \infty)$. -/
theorem continuousOn_tau2 : ContinuousOn sys.tau2 (Set.Ioi 0) :=
  fun _ hT ↦ (sys.continuousAt_tau2 hT).continuousWithinAt
/-- **Corollary 7 (`\label{cor:contin}`)**: $z_{\min}$ is continuous at every $T > 0$. -/
theorem continuousAt_zMin {T : ℝ} (hT : 0 < T) : ContinuousAt sys.zMin T := by
  rw [funext sys.zMin_def]
  exact ContinuousAt.comp (g := Function.uncurry sys.zOutput) (f := fun s ↦ (sys.tau1 s, s))
    (sys.continuousAt_zOutput_uncurry (p := (sys.tau1 T, T)) hT)
    ((sys.continuousAt_tau1 hT).prodMk continuousAt_id)
/-- **Corollary 7 (`\label{cor:contin}`)**: $z_{\max}$ is continuous at every $T > 0$. -/
theorem continuousAt_zMax {T : ℝ} (hT : 0 < T) : ContinuousAt sys.zMax T := by
  rw [funext sys.zMax_def]
  exact ContinuousAt.comp (g := Function.uncurry sys.zOutput) (f := fun s ↦ (sys.tau2 s, s))
    (sys.continuousAt_zOutput_uncurry (p := (sys.tau2 T, T)) hT)
    ((sys.continuousAt_tau2 hT).prodMk continuousAt_id)
/-- **Corollary 7 (`\label{cor:contin}`)**: $z_{\min}$ is continuous on $(0, \infty)$. -/
theorem continuousOn_zMin : ContinuousOn sys.zMin (Set.Ioi 0) :=
  fun _ hT ↦ (sys.continuousAt_zMin hT).continuousWithinAt
/-- **Corollary 7 (`\label{cor:contin}`)**: $z_{\max}$ is continuous on $(0, \infty)$. -/
theorem continuousOn_zMax : ContinuousOn sys.zMax (Set.Ioi 0) :=
  fun _ hT ↦ (sys.continuousAt_zMax hT).continuousWithinAt

/-! ### Danskin Derivatives $\dot{z}_{\min}(T)$ and $\dot{z}_{\max}(T)$ (Lines 399–405) -/

/-- The partial derivative
$\frac{\partial z}{\partial T}(\tau, T) =
  C A \mathrm{e}^{(T + \tau) A} ((I - \mathrm{e}^{T A})^{-1})^2 B$
of the normalized 1-cycle output $z(\tau, T)$ with respect to the period $T$ (lines 402–403). -/
def zDerivT (τ T : ℝ) : ℝ :=
  sys.output ((sys.A * NormedSpace.exp ((T + τ) • sys.A) *
    ((1 - NormedSpace.exp (T • sys.A))⁻¹) ^ 2).mulVec sys.B)
theorem zDerivT_def (τ T : ℝ) : sys.zDerivT τ T =
    sys.output ((sys.A * NormedSpace.exp ((T + τ) • sys.A) *
      ((1 - NormedSpace.exp (T • sys.A))⁻¹) ^ 2).mulVec sys.B) := by rfl
@[simp, grind =] theorem zDerivT_apply (τ T : ℝ) : sys.zDerivT τ T =
    ((sys.A * NormedSpace.exp ((T + τ) • sys.A) *
      ((1 - NormedSpace.exp (T • sys.A))⁻¹) ^ 2).mulVec sys.B) 2 := by
  rw [zDerivT_def, output_apply]
/-- Modal expansion of $\frac{\partial z}{\partial T}(\tau, T)$ for $T > 0$:
$\frac{\partial z}{\partial T}(\tau, T) =
  \sum_{i=1}^3 w_i \frac{(-a_i) \mathrm{e}^{-a_i (T + \tau)}}{(1 - \mathrm{e}^{-a_i T})^2}$. -/
theorem zDerivT_eq_sum (τ : ℝ) {T : ℝ} (hT : 0 < T) :
    sys.zDerivT τ T = ∑ i : Fin 3, sys.modalWeight i *
      (sys.poles i * Real.exp ((T + τ) * sys.poles i) /
        (1 - Real.exp (T * sys.poles i)) ^ 2) := by
  rw [zDerivT_def, sys.exp_smul_A (T + τ), sys.inv_one_sub_exp_smul_A hT, ← sys.opitzMatrix_id, sq,
    ← sys.opitzMatrix_mul, ← sys.opitzMatrix_mul, ← sys.opitzMatrix_mul,
    sys.output_opitzMatrix_mulVec_B]
  refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [div_eq_mul_inv, sq, mul_inv]
/-- Modal expansion of $\frac{\partial z}{\partial T}(\tau, T)$ in terms of `zModalCoeff` and
`muAux` for $T > 0$. -/
theorem zDerivT_eq_sum_muAux (τ : ℝ) {T : ℝ} (hT : 0 < T) :
    sys.zDerivT τ T = ∑ i : Fin 3, sys.zModalCoeff T i * sys.poles i * muAux (T * sys.poles i) *
      Real.exp (τ * sys.poles i) := by
  rw [sys.zDerivT_eq_sum τ hT]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hneg : T * sys.poles i < 0 := mul_neg_of_pos_of_neg hT (sys.poles_neg i)
  rw [zModalCoeff_apply, muAux_eq_exp_div_one_sub_exp hneg, add_mul, Real.exp_add,
    div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, sq, mul_inv]; ring
/-- Exponential-polynomial representation of $\frac{\partial z}{\partial T}(\tau, T)$ for
$T > 0$. -/
theorem zDerivT_eq_expPoly (τ : ℝ) {T : ℝ} (hT : 0 < T) :
    sys.zDerivT τ T = expPoly sys.poles
      (fun i ↦ sys.zModalCoeff T i * sys.poles i * muAux (T * sys.poles i)) τ := by
  rw [sys.zDerivT_eq_sum_muAux τ hT, expPoly_apply]
/-- For fixed $\tau \in \mathbb{R}$ and $T > 0$, $s \mapsto z(\tau, s)$ has derivative
`sys.zDerivT τ T` at $T$. -/
theorem hasDerivAt_zOutput_right (τ : ℝ) {T : ℝ} (hT : 0 < T) :
    HasDerivAt (fun s ↦ sys.zOutput τ s) (sys.zDerivT τ T) T := by
  let g : Fin 3 → ℝ → ℝ := fun i s ↦
    (sys.modalWeight i * Real.exp (τ * sys.poles i)) * (1 - Real.exp (s * sys.poles i))⁻¹
  let g' : Fin 3 → ℝ := fun i ↦ (sys.modalWeight i * Real.exp (τ * sys.poles i)) *
    (sys.poles i * Real.exp (T * sys.poles i) / (1 - Real.exp (T * sys.poles i)) ^ 2)
  have heq : (fun s ↦ sys.zOutput τ s) =ᶠ[nhds T] fun s ↦ g 0 s + g 1 s + g 2 s := by
    filter_upwards [isOpen_Ioi.mem_nhds hT] with s hs
    rw [sys.zOutput_eq_expPoly τ hs, expPoly_apply, Fin.sum_univ_three]
    dsimp [g]; simp only [zModalCoeff_apply, div_eq_mul_inv]; ring
  have hdg : ∀ i : Fin 3, HasDerivAt (g i) (g' i) T := fun i ↦
    (sys.hasDerivAt_inv_one_sub_exp_mul i hT).const_mul
      (sys.modalWeight i * Real.exp (τ * sys.poles i))
  have hd := ((hdg 0).add (hdg 1)).add (hdg 2)
  have hval : g' 0 + g' 1 + g' 2 = sys.zDerivT τ T := by
    rw [sys.zDerivT_eq_sum τ hT, Fin.sum_univ_three]
    dsimp [g']; simp only [add_mul, Real.exp_add]; ring
  rw [hval] at hd; exact hd.congr_of_eventuallyEq heq
/-- For fixed $\tau \in \mathbb{R}$ and $T > 0$,
$\frac{\mathrm{d}}{\mathrm{d}T} z(\tau, T) = \frac{\partial z}{\partial T}(\tau, T)$. -/
theorem deriv_zOutput_right (τ : ℝ) {T : ℝ} (hT : 0 < T) :
    deriv (fun s ↦ sys.zOutput τ s) T = sys.zDerivT τ T :=
  (sys.hasDerivAt_zOutput_right τ hT).deriv
/-- Joint continuity of $(\tau, T) \mapsto \frac{\partial z}{\partial T}(\tau, T)$ at any
$(\tau_0, T_0)$ with $T_0 > 0$. -/
theorem continuousAt_zDerivT_uncurry {p : ℝ × ℝ} (hp : 0 < p.2) :
    ContinuousAt (Function.uncurry sys.zDerivT) p :=
  sys.continuousAt_uncurry_of_eq_expPoly sys.zDerivT
    (fun T i ↦ sys.zModalCoeff T i * sys.poles i * muAux (T * sys.poles i))
    sys.zDerivT_eq_expPoly hp fun i ↦
      ((sys.continuousAt_zModalCoeff i hp).mul continuousAt_const).mul
        (ContinuousAt.comp (g := muAux) (f := fun s ↦ s * sys.poles i)
          (differentiableAt_muAux (mul_neg_of_pos_of_neg hp (sys.poles_neg i))).continuousAt
          (continuous_id.mul continuous_const).continuousAt)

private lemma tendsto_slope_zOutput_of_continuousAt {τ : ℝ → ℝ} {T : ℝ} (hT : 0 < T)
    (hτ : ContinuousAt τ T) :
    Filter.Tendsto (fun T' ↦ (T' - T)⁻¹ • (sys.zOutput (τ T') T' - sys.zOutput (τ T') T))
      (nhdsWithin T {T}ᶜ) (nhds (sys.zDerivT (τ T) T)) := by
  let g : Fin 3 → ℝ → ℝ := fun i T' ↦ (sys.modalWeight i * Real.exp (τ T' * sys.poles i)) *
    ((T' - T)⁻¹ • ((1 - Real.exp (T' * sys.poles i))⁻¹ - (1 - Real.exp (T * sys.poles i))⁻¹))
  let g' : Fin 3 → ℝ := fun i ↦ (sys.modalWeight i * Real.exp (τ T * sys.poles i)) *
    (sys.poles i * Real.exp (T * sys.poles i) / (1 - Real.exp (T * sys.poles i)) ^ 2)
  have heq :
      (fun T' ↦ (T' - T)⁻¹ • (sys.zOutput (τ T') T' - sys.zOutput (τ T') T)) =ᶠ[nhdsWithin T {T}ᶜ]
        fun T' ↦ g 0 T' + g 1 T' + g 2 T' := by
    filter_upwards [nhdsWithin_le_nhds (isOpen_Ioi.mem_nhds hT)] with T' hT'
    rw [sys.zOutput_eq_expPoly (τ T') hT', sys.zOutput_eq_expPoly (τ T') hT,
      expPoly_apply, expPoly_apply, Fin.sum_univ_three, Fin.sum_univ_three]
    dsimp [g]; simp only [zModalCoeff_apply, div_eq_mul_inv]; ring
  have hterm : ∀ i : Fin 3, Filter.Tendsto (g i) (nhdsWithin T {T}ᶜ) (nhds (g' i)) := fun i ↦
    ((continuousAt_const.mul (Real.continuous_exp.continuousAt.comp
      (hτ.mul continuousAt_const))).tendsto.mono_left nhdsWithin_le_nhds).mul
      (hasDerivAt_iff_tendsto_slope.mp (sys.hasDerivAt_inv_one_sub_exp_mul i hT))
  have hlim := ((hterm 0).add (hterm 1)).add (hterm 2)
  have hval : g' 0 + g' 1 + g' 2 = sys.zDerivT (τ T) T := by
    rw [sys.zDerivT_eq_sum (τ T) hT, Fin.sum_univ_three]
    dsimp [g']; simp only [add_mul, Real.exp_add]; ring
  rw [hval] at hlim; exact hlim.congr' heq.symm

private lemma min_mul_le_and_le_max_mul {a b x : ℝ} (c : ℝ) (ha : a ≤ x) (hb : x ≤ b) :
    min (c • a) (c • b) ≤ c • x ∧ c • x ≤ max (c • a) (c • b) := by
  simp only [smul_eq_mul]; rcases le_total 0 c with hc | hc
  · exact ⟨(min_le_left _ _).trans (mul_le_mul_of_nonneg_left ha hc),
      (mul_le_mul_of_nonneg_left hb hc).trans (le_max_right _ _)⟩
  · exact ⟨(min_le_right _ _).trans (mul_le_mul_of_nonpos_left hb hc),
      (mul_le_mul_of_nonpos_left ha hc).trans (le_max_left _ _)⟩

private lemma hasDerivAt_of_zOutput_bounds {f τ : ℝ → ℝ} {T : ℝ} (hT : 0 < T)
    (hτ : ContinuousAt τ T) (hlt : τ T < T)
    (hbd : ∀ {T'}, 0 < T' → τ T < T' → τ T' < T →
      (sys.zOutput (τ T') T' - sys.zOutput (τ T') T ≤ f T' - f T ∧
        f T' - f T ≤ sys.zOutput (τ T) T' - sys.zOutput (τ T) T) ∨
      (sys.zOutput (τ T) T' - sys.zOutput (τ T) T ≤ f T' - f T ∧
        f T' - f T ≤ sys.zOutput (τ T') T' - sys.zOutput (τ T') T)) :
    HasDerivAt f (sys.zDerivT (τ T) T) T := by
  rw [hasDerivAt_iff_tendsto_slope]
  let l : ℝ → ℝ := fun T' ↦ (T' - T)⁻¹ • (sys.zOutput (τ T') T' - sys.zOutput (τ T') T)
  let u : ℝ → ℝ := fun T' ↦ (T' - T)⁻¹ • (sys.zOutput (τ T) T' - sys.zOutput (τ T) T)
  have hl : Filter.Tendsto l (nhdsWithin T {T}ᶜ) (nhds (sys.zDerivT (τ T) T)) :=
    sys.tendsto_slope_zOutput_of_continuousAt hT hτ
  have hu : Filter.Tendsto u (nhdsWithin T {T}ᶜ) (nhds (sys.zDerivT (τ T) T)) :=
    sys.tendsto_slope_zOutput_of_continuousAt (τ := fun _ ↦ τ T) hT continuousAt_const
  have h1_mem : ∀ᶠ T' in nhds T, 0 < T' := isOpen_Ioi.mem_nhds hT
  have h2_mem : ∀ᶠ T' in nhds T, τ T < T' := isOpen_Ioi.mem_nhds hlt
  have h3_mem : ∀ᶠ T' in nhds T, τ T' < T := hτ.eventually (gt_mem_nhds hlt)
  have hlu : ∀ᶠ T' in nhdsWithin T {T}ᶜ,
      min (l T') (u T') ≤ (T' - T)⁻¹ • (f T' - f T) ∧
        (T' - T)⁻¹ • (f T' - f T) ≤ max (l T') (u T') := by
    filter_upwards [nhdsWithin_le_nhds (h1_mem.and (h2_mem.and h3_mem))] with T' ⟨hT', h1, h2⟩
    rcases hbd hT' h1 h2 with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · exact min_mul_le_and_le_max_mul (T' - T)⁻¹ ha hb
    · rw [min_comm, max_comm]; exact min_mul_le_and_le_max_mul (T' - T)⁻¹ ha hb
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' (by simpa using hl.min hu)
    (by simpa using hl.max hu) (hlu.mono fun _ h ↦ h.1) (hlu.mono fun _ h ↦ h.2)
/-- **Danskin derivative of $z_{\min}$ (`\label{cor:contin}` / line 402)**: for every $T > 0$,
$z_{\min}$ has derivative
$\dot{z}_{\min}(T) = \frac{\partial z}{\partial T}(\tau_1(T), T) =
  C A \mathrm{e}^{(T + \tau_1(T)) A} ((I - \mathrm{e}^{T A})^{-1})^2 B$. -/
theorem hasDerivAt_zMin {T : ℝ} (hT : 0 < T) :
    HasDerivAt sys.zMin (sys.zDerivT (sys.tau1 T) T) T :=
  sys.hasDerivAt_of_zOutput_bounds hT (sys.continuousAt_tau1 hT) (sys.tau1_lt_self hT)
    fun {T'} hT' h1 h2 ↦ Or.inl ⟨by
      rw [sys.zMin_def T']
      exact sub_le_sub_left (sys.zMin_le_zOutput hT ⟨(sys.tau1_pos hT').le, h2.le⟩) _, by
      rw [sys.zMin_def T]
      exact sub_le_sub_right (sys.zMin_le_zOutput hT' ⟨(sys.tau1_pos hT).le, h1.le⟩) _⟩
/-- **Danskin derivative of $z_{\max}$ (line 403)**: for every $T > 0$, $z_{\max}$ has derivative
$\dot{z}_{\max}(T) = \frac{\partial z}{\partial T}(\tau_2(T), T) =
  C A \mathrm{e}^{(T + \tau_2(T)) A} ((I - \mathrm{e}^{T A})^{-1})^2 B$. -/
theorem hasDerivAt_zMax {T : ℝ} (hT : 0 < T) :
    HasDerivAt sys.zMax (sys.zDerivT (sys.tau2 T) T) T :=
  sys.hasDerivAt_of_zOutput_bounds hT (sys.continuousAt_tau2 hT) (sys.tau2_lt_self hT)
    fun {T'} hT' h1 h2 ↦ Or.inr ⟨by
      rw [sys.zMax_def T]
      exact sub_le_sub_right (sys.zOutput_le_zMax hT' ⟨(sys.tau2_pos hT).le, h1.le⟩) _, by
      rw [sys.zMax_def T']
      exact sub_le_sub_left (sys.zOutput_le_zMax hT ⟨(sys.tau2_pos hT').le, h2.le⟩) _⟩
/-- Derivative formula $\dot{z}_{\min}(T) = \frac{\partial z}{\partial T}(\tau_1(T), T)$ for
$T > 0$ (line 402). -/
theorem deriv_zMin {T : ℝ} (hT : 0 < T) : deriv sys.zMin T = sys.zDerivT (sys.tau1 T) T :=
  (sys.hasDerivAt_zMin hT).deriv
/-- Derivative formula $\dot{z}_{\max}(T) = \frac{\partial z}{\partial T}(\tau_2(T), T)$ for
$T > 0$ (line 403). -/
theorem deriv_zMax {T : ℝ} (hT : 0 < T) : deriv sys.zMax T = sys.zDerivT (sys.tau2 T) T :=
  (sys.hasDerivAt_zMax hT).deriv
/-- For $T > 0$, $z_{\min}$ is differentiable at $T$. -/
theorem differentiableAt_zMin {T : ℝ} (hT : 0 < T) : DifferentiableAt ℝ sys.zMin T :=
  (sys.hasDerivAt_zMin hT).differentiableAt
/-- For $T > 0$, $z_{\max}$ is differentiable at $T$. -/
theorem differentiableAt_zMax {T : ℝ} (hT : 0 < T) : DifferentiableAt ℝ sys.zMax T :=
  (sys.hasDerivAt_zMax hT).differentiableAt
/-- The derivative $T \mapsto \dot{z}_{\min}(T) = \frac{\partial z}{\partial T}(\tau_1(T), T)$ is
continuous at every $T > 0$ (line 400). -/
theorem continuousAt_deriv_zMin {T : ℝ} (hT : 0 < T) :
    ContinuousAt (fun s ↦ sys.zDerivT (sys.tau1 s) s) T :=
  ContinuousAt.comp (g := Function.uncurry sys.zDerivT) (f := fun s ↦ (sys.tau1 s, s))
    (sys.continuousAt_zDerivT_uncurry (p := (sys.tau1 T, T)) hT)
    ((sys.continuousAt_tau1 hT).prodMk continuousAt_id)
/-- The derivative $T \mapsto \dot{z}_{\max}(T) = \frac{\partial z}{\partial T}(\tau_2(T), T)$ is
continuous at every $T > 0$ (line 400). -/
theorem continuousAt_deriv_zMax {T : ℝ} (hT : 0 < T) :
    ContinuousAt (fun s ↦ sys.zDerivT (sys.tau2 s) s) T :=
  ContinuousAt.comp (g := Function.uncurry sys.zDerivT) (f := fun s ↦ (sys.tau2 s, s))
    (sys.continuousAt_zDerivT_uncurry (p := (sys.tau2 T, T)) hT)
    ((sys.continuousAt_tau2 hT).prodMk continuousAt_id)
/-- The derivative $T \mapsto \dot{z}_{\min}(T)$ is continuous on $(0, \infty)$ (line 400). -/
theorem continuousOn_deriv_zMin :
    ContinuousOn (fun s ↦ sys.zDerivT (sys.tau1 s) s) (Set.Ioi 0) :=
  fun _ hT ↦ (sys.continuousAt_deriv_zMin hT).continuousWithinAt
/-- The derivative $T \mapsto \dot{z}_{\max}(T)$ is continuous on $(0, \infty)$ (line 400). -/
theorem continuousOn_deriv_zMax :
    ContinuousOn (fun s ↦ sys.zDerivT (sys.tau2 s) s) (Set.Ioi 0) :=
  fun _ hT ↦ (sys.continuousAt_deriv_zMax hT).continuousWithinAt

/-! ### Proposition 8 (`\label{prop:monotone}`): Monotonicity of $z_{\min}, z_{\max}$ and
$z_{\max} - z_{\min}$ -/

/-- Matrix factorization identity for $\frac{\partial z}{\partial T}(\tau, T)$ when $T > 0$
(Section 6.1, line 413):
$\frac{\partial z}{\partial T}(\tau, T) = C \mathrm{e}^{\tau A} (I - \mathrm{e}^{T A})^{-1} A X_T$
where $X_T = (\mathrm{e}^{-T A} - I)^{-1} B$. -/
theorem zDerivT_eq_output_mulVec_A_mulVec_fixedPointUnit (τ : ℝ) {T : ℝ} (hT : 0 < T) :
    sys.zDerivT τ T =
      sys.output ((NormedSpace.exp (τ • sys.A) * (1 - NormedSpace.exp (T • sys.A))⁻¹).mulVec
        (sys.A.mulVec (sys.fixedPointUnit T))) := by
  rw [zDerivT_def, fixedPointUnit_def, mulVec_mulVec, mulVec_mulVec]; congr 2
  rw [sys.exp_smul_A (T + τ), sys.exp_smul_A τ, sys.inv_one_sub_exp_smul_A hT,
    sys.inv_exp_neg_smul_A_sub_one hT, ← sys.opitzMatrix_id, sq,
    ← sys.opitzMatrix_mul, ← sys.opitzMatrix_mul, ← sys.opitzMatrix_mul,
    ← sys.opitzMatrix_mul, ← sys.opitzMatrix_mul, ← sys.opitzMatrix_mul]
  refine sys.opitzMatrix_congr fun i ↦ ?_
  have hneg : T * sys.poles i < 0 := mul_neg_of_pos_of_neg hT (sys.poles_neg i)
  simp only [muAux_eq_exp_div_one_sub_exp hneg, add_mul, Real.exp_add, div_eq_mul_inv]; ring
/-- For $T > 0$, all lower-triangular entries $(i, j)$ with $j \le i$ of
$(\mathrm{e}^{-T A} - I)^{-1}$ are strictly positive. -/
theorem inv_exp_neg_smul_A_sub_one_pos_of_le {T : ℝ} (hT : 0 < T) {i j : Fin 3} (hij : j ≤ i) :
    0 < (NormedSpace.exp ((-T) • sys.A) - 1)⁻¹ i j := by
  rw [sys.inv_exp_neg_smul_A_sub_one hT]
  have hp1 : T * -sys.a₁ < 0 := mul_neg_of_pos_of_neg hT (neg_neg_of_pos sys.a₁_pos)
  have hp2 : T * -sys.a₂ < 0 := mul_neg_of_pos_of_neg hT (neg_neg_of_pos sys.a₂_pos)
  have hp3 : T * -sys.a₃ < 0 := mul_neg_of_pos_of_neg hT (neg_neg_of_pos sys.a₃_pos)
  have hne12 : T * -sys.a₁ ≠ T * -sys.a₂ := fun h ↦
    sys.a₁_ne_a₂ (neg_inj.mp (mul_left_cancel₀ hT.ne' h))
  have hne13 : T * -sys.a₁ ≠ T * -sys.a₃ := fun h ↦
    sys.a₁_ne_a₃ (neg_inj.mp (mul_left_cancel₀ hT.ne' h))
  have hne23 : T * -sys.a₂ ≠ T * -sys.a₃ := fun h ↦
    sys.a₂_ne_a₃ (neg_inj.mp (mul_left_cancel₀ hT.ne' h))
  fin_cases i <;> fin_cases j <;> first
    | (exfalso; revert hij; decide)
    | (simp only [opitzMatrix_apply]; exact muAux_pos (by assumption))
    | (simp only [opitzMatrix_apply, divDiff1_comp_mul_left]
       exact mul_pos (by first | exact sys.g₁_pos | exact sys.g₂_pos) (mul_pos hT
         (divDiff1_pos_of_deriv_pos (fun _ hs ↦ deriv_muAux_pos hs)
           (by assumption) (by assumption) (by assumption))))
    | (simp only [opitzMatrix_apply, divDiff2_comp_mul_left]
       exact mul_pos (mul_pos sys.g₁_pos sys.g₂_pos) (mul_pos (sq_pos_of_pos hT)
         (divDiff2_pos_of_deriv_deriv_pos (fun _ hs ↦ differentiableAt_muAux hs)
           (fun _ hs ↦ deriv_deriv_muAux_pos hs) hp1 hp2 hp3 hne12 hne13 hne23)))
/-- For $T > 0$, all entries of $(I - \mathrm{e}^{T A})^{-1}$ are nonnegative. -/
theorem inv_one_sub_exp_smul_A_nonneg {T : ℝ} (hT : 0 < T) (i j : Fin 3) :
    0 ≤ (1 - NormedSpace.exp (T • sys.A))⁻¹ i j := by
  rw [sys.inv_one_sub_exp_smul_A_eq_inv_exp_neg_sub_one_add_one hT, Matrix.add_apply]
  have h1 : 0 ≤ (1 : Matrix (Fin 3) (Fin 3) ℝ) i j := by fin_cases i <;> fin_cases j <;> simp
  by_cases hij : j ≤ i
  · exact add_nonneg (sys.inv_exp_neg_smul_A_sub_one_pos_of_le hT hij).le h1
  · rw [sys.inv_exp_neg_smul_A_sub_one hT]
    have h0 : sys.opitzMatrix (fun s ↦ muAux (T * s)) i j = 0 := by
      fin_cases i <;> fin_cases j <;> simp_all [opitzMatrix_apply]
    linarith
/-- For $T > 0$, all lower-triangular entries $(i, j)$ with $j \le i$ of
$(I - \mathrm{e}^{T A})^{-1}$ are strictly positive. -/
theorem inv_one_sub_exp_smul_A_pos_of_le {T : ℝ} (hT : 0 < T) {i j : Fin 3} (hij : j ≤ i) :
    0 < (1 - NormedSpace.exp (T • sys.A))⁻¹ i j := by
  rw [sys.inv_one_sub_exp_smul_A_eq_inv_exp_neg_sub_one_add_one hT, Matrix.add_apply]
  have h1 : 0 ≤ (1 : Matrix (Fin 3) (Fin 3) ℝ) i j := by fin_cases i <;> fin_cases j <;> simp
  exact add_pos_of_pos_of_nonneg (sys.inv_exp_neg_smul_A_sub_one_pos_of_le hT hij) h1
/-- For $\tau \ge 0$ and $T > 0$, every entry in the third row (index `2`) of
$\mathrm{e}^{\tau A} (I - \mathrm{e}^{T A})^{-1}$ is strictly positive. -/
theorem exp_mul_inv_one_sub_exp_row_two_pos {τ T : ℝ} (hτ : 0 ≤ τ) (hT : 0 < T) (j : Fin 3) :
    0 < (NormedSpace.exp (τ • sys.A) * (1 - NormedSpace.exp (T • sys.A))⁻¹) 2 j := by
  rw [Matrix.mul_apply, Fin.sum_univ_three]
  exact add_pos_of_nonneg_of_pos (add_nonneg
    (mul_nonneg (sys.exp_smul_A_nonneg hτ 2 0) (sys.inv_one_sub_exp_smul_A_nonneg hT 0 j))
    (mul_nonneg (sys.exp_smul_A_nonneg hτ 2 1) (sys.inv_one_sub_exp_smul_A_nonneg hT 1 j)))
    (mul_pos (sys.exp_smul_A_diag_pos τ 2)
      (sys.inv_one_sub_exp_smul_A_pos_of_le hT (Fin.le_last j)))
/-- **Proposition 8 (lines 411–416)**: for any $\tau \ge 0$ and $T > 0$,
$\frac{\partial z}{\partial T}(\tau, T) < 0$. -/
theorem zDerivT_neg {τ T : ℝ} (hτ : 0 ≤ τ) (hT : 0 < T) : sys.zDerivT τ T < 0 := by
  rw [sys.zDerivT_eq_output_mulVec_A_mulVec_fixedPointUnit τ hT, output_apply,
    mulVec, dotProduct, Fin.sum_univ_three]
  linarith [mul_neg_of_pos_of_neg (sys.exp_mul_inv_one_sub_exp_row_two_pos hτ hT 0)
    (sys.A_mulVec_fixedPointUnit_neg hT 0),
    mul_neg_of_pos_of_neg (sys.exp_mul_inv_one_sub_exp_row_two_pos hτ hT 1)
    (sys.A_mulVec_fixedPointUnit_neg hT 1),
    mul_neg_of_pos_of_neg (sys.exp_mul_inv_one_sub_exp_row_two_pos hτ hT 2)
    (sys.A_mulVec_fixedPointUnit_neg hT 2)]
/-- **Proposition 8 (line 413)**: for every $T > 0$,
$\dot{z}_{\min}(T) = \frac{\partial z}{\partial T}(\tau_1(T), T) < 0$. -/
theorem zDerivT_tau1_neg {T : ℝ} (hT : 0 < T) : sys.zDerivT (sys.tau1 T) T < 0 :=
  sys.zDerivT_neg (sys.tau1_pos hT).le hT
/-- **Proposition 8 (line 416)**: for every $T > 0$,
$\dot{z}_{\max}(T) = \frac{\partial z}{\partial T}(\tau_2(T), T) < 0$. -/
theorem zDerivT_tau2_neg {T : ℝ} (hT : 0 < T) : sys.zDerivT (sys.tau2 T) T < 0 :=
  sys.zDerivT_neg (sys.tau2_pos hT).le hT
/-- **Proposition 8 (`\label{prop:monotone}`)**: $z_{\min}$ is strictly decreasing on
$(0, \infty)$. -/
theorem strictAntiOn_zMin : StrictAntiOn sys.zMin (Set.Ioi 0) := by
  refine strictAntiOn_of_deriv_neg (convex_Ioi 0) sys.continuousOn_zMin fun T hT ↦ ?_
  rw [interior_Ioi] at hT; rw [sys.deriv_zMin hT]; exact sys.zDerivT_tau1_neg hT
/-- **Proposition 8 (`\label{prop:monotone}`)**: $z_{\max}$ is strictly decreasing on
$(0, \infty)$. -/
theorem strictAntiOn_zMax : StrictAntiOn sys.zMax (Set.Ioi 0) := by
  refine strictAntiOn_of_deriv_neg (convex_Ioi 0) sys.continuousOn_zMax fun T hT ↦ ?_
  rw [interior_Ioi] at hT; rw [sys.deriv_zMax hT]; exact sys.zDerivT_tau2_neg hT

/-! ### Strict Increase of $z_{\max} - z_{\min}$ (Proposition 8, Second Part) -/

private def swap12 (sys : CascadeSystem) : CascadeSystem :=
  { a₁ := sys.a₂, a₂ := sys.a₁, a₃ := sys.a₃, g₁ := sys.g₁, g₂ := sys.g₂
    a₁_pos := sys.a₂_pos, a₂_pos := sys.a₁_pos, a₃_pos := sys.a₃_pos
    a₁_ne_a₂ := sys.a₁_ne_a₂.symm, a₁_ne_a₃ := sys.a₂_ne_a₃, a₂_ne_a₃ := sys.a₁_ne_a₃
    g₁_pos := sys.g₁_pos, g₂_pos := sys.g₂_pos }
private def swap23 (sys : CascadeSystem) : CascadeSystem :=
  { a₁ := sys.a₁, a₂ := sys.a₃, a₃ := sys.a₂, g₁ := sys.g₁, g₂ := sys.g₂
    a₁_pos := sys.a₁_pos, a₂_pos := sys.a₃_pos, a₃_pos := sys.a₂_pos
    a₁_ne_a₂ := sys.a₁_ne_a₃, a₁_ne_a₃ := sys.a₁_ne_a₂, a₂_ne_a₃ := sys.a₂_ne_a₃.symm
    g₁_pos := sys.g₁_pos, g₂_pos := sys.g₂_pos }
private lemma zDerivT_diff_eq_of_divDiff2_eq (s₁ s₂ : CascadeSystem)
    (hg₁ : s₁.g₁ = s₂.g₁) (hg₂ : s₁.g₂ = s₂.g₂)
    (hd : ∀ ψ, divDiff2 ψ (-s₁.a₁) (-s₁.a₂) (-s₁.a₃) = divDiff2 ψ (-s₂.a₁) (-s₂.a₂) (-s₂.a₃))
    {T : ℝ} (hT : 0 < T) :
    s₁.zDerivT (s₁.tau2 T) T - s₁.zDerivT (s₁.tau1 T) T =
      s₂.zDerivT (s₂.tau2 T) T - s₂.zDerivT (s₂.tau1 T) T := by
  have hop : ∀ ψ, s₁.output ((s₁.opitzMatrix ψ).mulVec s₁.B) =
      s₂.output ((s₂.opitzMatrix ψ).mulVec s₂.B) := fun ψ ↦ by
    simp only [output_apply, opitzMatrix_mulVec_B, Matrix.cons_val_two, Matrix.tail_cons,
      Matrix.head_cons, hg₁, hg₂, hd ψ]
  have hdtau : ∀ τ, s₁.zDerivTau τ T = s₂.zDerivTau τ T := fun τ ↦ by
    rw [zDerivTau_def, zDerivTau_def, s₁.exp_smul_A τ, s₂.exp_smul_A τ,
      s₁.inv_one_sub_exp_smul_A hT, s₂.inv_one_sub_exp_smul_A hT,
      ← s₁.opitzMatrix_id, ← s₂.opitzMatrix_id, ← s₁.opitzMatrix_mul, ← s₁.opitzMatrix_mul,
      ← s₂.opitzMatrix_mul, ← s₂.opitzMatrix_mul, hop]
  have hdT : ∀ τ, s₁.zDerivT τ T = s₂.zDerivT τ T := fun τ ↦ by
    rw [zDerivT_def, zDerivT_def, s₁.exp_smul_A (T + τ), s₂.exp_smul_A (T + τ),
      s₁.inv_one_sub_exp_smul_A hT, s₂.inv_one_sub_exp_smul_A hT,
      ← s₁.opitzMatrix_id, ← s₂.opitzMatrix_id, sq, sq,
      ← s₁.opitzMatrix_mul, ← s₁.opitzMatrix_mul, ← s₁.opitzMatrix_mul,
      ← s₂.opitzMatrix_mul, ← s₂.opitzMatrix_mul, ← s₂.opitzMatrix_mul, hop]
  simp only [tau1_def, tau2_def, hdtau, hdT]

private lemma zDerivT_tau2_sub_zDerivT_tau1_pos_of_lt
    (h₁₂ : sys.a₁ < sys.a₂) (h₂₃ : sys.a₂ < sys.a₃) {T : ℝ} (hT : 0 < T) :
    0 < sys.zDerivT (sys.tau2 T) T - sys.zDerivT (sys.tau1 T) T := by
  let τ₁ : ℝ := sys.tau1 T; let τ₂ : ℝ := sys.tau2 T; let Δ : ℝ := τ₂ - τ₁
  have hΔ : 0 < Δ := sub_pos.mpr (sys.tau1_lt_tau2 hT)
  have hΔT : Δ < T := by dsimp [Δ, τ₁, τ₂]; linarith [sys.tau1_pos hT, sys.tau2_lt_self hT]
  let b : Fin 3 → ℝ := fun i ↦ -(sys.zModalCoeff T i * sys.poles i)
  let E : Fin 3 → ℝ := fun i ↦ Real.exp (τ₁ * sys.poles i)
  let D : Fin 3 → ℝ := fun i ↦ Real.exp (Δ * sys.poles i)
  let δ : Fin 3 → ℝ := fun i ↦ b i * (E i - E i * D i)
  have hE₂ : ∀ i : Fin 3, Real.exp (τ₂ * sys.poles i) = E i * D i := fun i ↦ by
    dsimp [E, D, Δ]; rw [← Real.exp_add]; congr 1; ring
  have hstat₁ : b 0 * E 0 + b 1 * E 1 + b 2 * E 2 = 0 := by
    have h := sys.zDerivTau_tau1 hT
    rw [sys.zDerivTau_eq_expPoly τ₁ hT, expPoly_apply, Fin.sum_univ_three] at h
    dsimp [b, E, τ₁]; linarith
  have hstat₂ : b 0 * (E 0 * D 0) + b 1 * (E 1 * D 1) + b 2 * (E 2 * D 2) = 0 := by
    have h := sys.zDerivTau_tau2 hT
    rw [sys.zDerivTau_eq_expPoly τ₂ hT, expPoly_apply, Fin.sum_univ_three,
      hE₂ 0, hE₂ 1, hE₂ 2] at h; dsimp [b]; linarith
  have hδ_sum : δ 0 + δ 1 + δ 2 = 0 := by dsimp [δ]; linear_combination hstat₁ - hstat₂
  have hD_sub_pos : ∀ i : Fin 3, 0 < 1 - D i := fun i ↦
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (mul_neg_of_pos_of_neg hΔ (sys.poles_neg i)))
  have hμΔ : ∀ i : Fin 3, muAux (Δ * sys.poles i) = D i / (1 - D i) := fun i ↦
    muAux_eq_exp_div_one_sub_exp (mul_neg_of_pos_of_neg hΔ (sys.poles_neg i))
  have hratio : δ 0 * (muAux (Δ * sys.poles 0) - muAux (Δ * sys.poles 1)) =
      δ 2 * (muAux (Δ * sys.poles 1) - muAux (Δ * sys.poles 2)) := by
    have h0 := (hD_sub_pos 0).ne'; have h1 := (hD_sub_pos 1).ne'; have h2 := (hD_sub_pos 2).ne'
    have h01 : δ 0 * (muAux (Δ * sys.poles 0) - muAux (Δ * sys.poles 1)) =
        b 0 * E 0 * (D 0 - D 1) / (1 - D 1) := by rw [hμΔ 0, hμΔ 1]; dsimp [δ]; field_simp; ring
    have h21 : δ 2 * (muAux (Δ * sys.poles 1) - muAux (Δ * sys.poles 2)) =
        b 2 * E 2 * (D 1 - D 2) / (1 - D 1) := by rw [hμΔ 1, hμΔ 2]; dsimp [δ]; field_simp; ring
    have hnum : b 0 * E 0 * (D 0 - D 1) = b 2 * E 2 * (D 1 - D 2) := by
      linear_combination hstat₂ - D 1 * hstat₁
    rw [h01, h21, hnum]
  have hw2 : 0 < sys.modalWeight 2 := by
    rw [modalWeight_two]
    exact div_pos (mul_pos sys.g₁_pos sys.g₂_pos)
      (mul_pos_of_neg_of_neg (sub_neg.mpr (h₁₂.trans h₂₃)) (sub_neg.mpr h₂₃))
  have hb2 : 0 < b 2 := by
    dsimp [b]; rw [zModalCoeff_apply, poles_two]
    have hden : 0 < 1 - Real.exp (T * -sys.a₃) :=
      sub_pos.mpr (Real.exp_lt_one_iff.mpr (mul_neg_of_pos_of_neg hT (neg_neg_of_pos sys.a₃_pos)))
    linarith [mul_neg_of_pos_of_neg (div_pos hw2 hden) (neg_neg_of_pos sys.a₃_pos)]
  have hδ2_pos : 0 < δ 2 := by
    have hfac : E 2 - E 2 * D 2 = E 2 * (1 - D 2) := by ring
    dsimp [δ]; rw [hfac]; exact mul_pos hb2 (mul_pos (Real.exp_pos _) (hD_sub_pos 2))
  have hdiff_eq : sys.zDerivT τ₂ T - sys.zDerivT τ₁ T =
      (muAux (T * sys.poles 0) - muAux (T * sys.poles 1)) * δ 0 -
        (muAux (T * sys.poles 1) - muAux (T * sys.poles 2)) * δ 2 := by
    rw [sys.zDerivT_eq_sum_muAux τ₂ hT, sys.zDerivT_eq_sum_muAux τ₁ hT,
      Fin.sum_univ_three, Fin.sum_univ_three, hE₂ 0, hE₂ 1, hE₂ 2]
    dsimp [δ, b, E] at hδ_sum ⊢; linear_combination muAux (T * sys.poles 1) * hδ_sum
  have hμΔ01_pos : 0 < muAux (Δ * sys.poles 0) - muAux (Δ * sys.poles 1) := by
    rw [poles_zero, poles_one]
    exact sub_pos.mpr (strictMonoOn_muAux_Iio
      (mul_neg_of_pos_of_neg hΔ (neg_neg_of_pos sys.a₂_pos))
      (mul_neg_of_pos_of_neg hΔ (neg_neg_of_pos sys.a₁_pos))
      (mul_lt_mul_of_pos_left (neg_lt_neg h₁₂) hΔ))
  have hcross : (muAux (Δ * sys.poles 0) - muAux (Δ * sys.poles 1)) *
      (sys.zDerivT τ₂ T - sys.zDerivT τ₁ T) =
      δ 2 * ((muAux (-sys.a₁ * T) - muAux (-sys.a₂ * T)) *
        (muAux (-sys.a₂ * Δ) - muAux (-sys.a₃ * Δ)) -
      (muAux (-sys.a₂ * T) - muAux (-sys.a₃ * T)) *
        (muAux (-sys.a₁ * Δ) - muAux (-sys.a₂ * Δ))) := by
    rw [hdiff_eq]; have hr := hratio
    simp only [poles_zero, poles_one, poles_two, mul_comm T, mul_comm Δ] at hr ⊢
    linear_combination (muAux (-sys.a₁ * T) - muAux (-sys.a₂ * T)) * hr
  have hpos_prod : 0 < (muAux (Δ * sys.poles 0) - muAux (Δ * sys.poles 1)) *
      (sys.zDerivT τ₂ T - sys.zDerivT τ₁ T) := by
    rw [hcross]
    exact mul_pos hδ2_pos (sub_pos.mpr (muAux_cross_diff_pos hΔ hΔT sys.a₁_pos h₁₂ h₂₃))
  exact (mul_pos_iff_of_pos_left hμΔ01_pos).mp hpos_prod

/-- **Proposition 8 (`\label{prop:monotone}`)**: for every period $T > 0$,
$\dot{z}_{\max}(T) - \dot{z}_{\min}(T) =
  \frac{\partial z}{\partial T}(\tau_2(T), T) - \frac{\partial z}{\partial T}(\tau_1(T), T) > 0$. -/
theorem zDerivT_tau2_sub_zDerivT_tau1_pos {T : ℝ} (hT : 0 < T) :
    0 < sys.zDerivT (sys.tau2 T) T - sys.zDerivT (sys.tau1 T) T := by
  have h12 : ∀ s : CascadeSystem,
      s.swap12.zDerivT (s.swap12.tau2 T) T - s.swap12.zDerivT (s.swap12.tau1 T) T =
        s.zDerivT (s.tau2 T) T - s.zDerivT (s.tau1 T) T := fun s ↦
    zDerivT_diff_eq_of_divDiff2_eq s.swap12 s rfl rfl (fun ψ ↦ divDiff2_swap_first_second ψ
      (neg_inj.ne.mpr s.a₁_ne_a₂) (neg_inj.ne.mpr s.a₁_ne_a₃) (neg_inj.ne.mpr s.a₂_ne_a₃)) hT
  have h23 : ∀ s : CascadeSystem,
      s.swap23.zDerivT (s.swap23.tau2 T) T - s.swap23.zDerivT (s.swap23.tau1 T) T =
        s.zDerivT (s.tau2 T) T - s.zDerivT (s.tau1 T) T := fun s ↦
    zDerivT_diff_eq_of_divDiff2_eq s.swap23 s rfl rfl (fun ψ ↦ divDiff2_swap_second_third ψ
      (neg_inj.ne.mpr s.a₁_ne_a₂) (neg_inj.ne.mpr s.a₁_ne_a₃) (neg_inj.ne.mpr s.a₂_ne_a₃)) hT
  rcases sys.a₁_ne_a₂.lt_or_gt with h_12 | h_21
  · rcases sys.a₂_ne_a₃.lt_or_gt with h_23 | h_32
    · exact sys.zDerivT_tau2_sub_zDerivT_tau1_pos_of_lt h_12 h_23 hT
    · rcases sys.a₁_ne_a₃.lt_or_gt with h_13 | h_31
      · rw [← h23 sys]; exact sys.swap23.zDerivT_tau2_sub_zDerivT_tau1_pos_of_lt h_13 h_32 hT
      · rw [← h23 sys, ← h12 sys.swap23]
        exact sys.swap23.swap12.zDerivT_tau2_sub_zDerivT_tau1_pos_of_lt h_31 h_12 hT
  · rcases sys.a₁_ne_a₃.lt_or_gt with h_13 | h_31
    · rw [← h12 sys]; exact sys.swap12.zDerivT_tau2_sub_zDerivT_tau1_pos_of_lt h_21 h_13 hT
    · rcases sys.a₂_ne_a₃.lt_or_gt with h_23 | h_32
      · rw [← h12 sys, ← h23 sys.swap12]
        exact sys.swap12.swap23.zDerivT_tau2_sub_zDerivT_tau1_pos_of_lt h_23 h_31 hT
      · rw [← h12 sys, ← h23 sys.swap12, ← h12 sys.swap12.swap23]
        exact sys.swap12.swap23.swap12.zDerivT_tau2_sub_zDerivT_tau1_pos_of_lt h_32 h_21 hT
/-- Derivative of $T \mapsto z_{\max}(T) - z_{\min}(T)$ at $T > 0$. -/
theorem hasDerivAt_zMax_sub_zMin {T : ℝ} (hT : 0 < T) :
    HasDerivAt (fun s ↦ sys.zMax s - sys.zMin s)
      (sys.zDerivT (sys.tau2 T) T - sys.zDerivT (sys.tau1 T) T) T :=
  (sys.hasDerivAt_zMax hT).sub (sys.hasDerivAt_zMin hT)
/-- Derivative formula for $z_{\max} - z_{\min}$ at $T > 0$. -/
theorem deriv_zMax_sub_zMin {T : ℝ} (hT : 0 < T) :
    deriv (fun s ↦ sys.zMax s - sys.zMin s) T =
      sys.zDerivT (sys.tau2 T) T - sys.zDerivT (sys.tau1 T) T :=
  (sys.hasDerivAt_zMax_sub_zMin hT).deriv
/-- **Proposition 8 (`\label{prop:monotone}`)**: $\dot{z}_{\max}(T) - \dot{z}_{\min}(T) > 0$. -/
theorem deriv_zMax_sub_zMin_pos {T : ℝ} (hT : 0 < T) :
    0 < deriv (fun s ↦ sys.zMax s - sys.zMin s) T := by
  rw [sys.deriv_zMax_sub_zMin hT]; exact sys.zDerivT_tau2_sub_zDerivT_tau1_pos hT
/-- **Proposition 8 (`\label{prop:monotone}`)**: the oscillation amplitude $z_{\max} - z_{\min}$ is
strictly increasing on $(0, \infty)$. -/
theorem strictMonoOn_zMax_sub_zMin :
    StrictMonoOn (fun T ↦ sys.zMax T - sys.zMin T) (Set.Ioi 0) :=
  strictMonoOn_of_deriv_pos (convex_Ioi 0) (sys.continuousOn_zMax.sub sys.continuousOn_zMin)
    fun _ hT ↦ sys.deriv_zMax_sub_zMin_pos (by rwa [interior_Ioi] at hT)

end CascadeSystem
end Papers.arxiv_2601_12210
end
