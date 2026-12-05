module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christian Kuehn, Giacomo Landi, "Unstable
   Manifolds for the Kuramoto Model: Convergence to the Ott-Antonsen Manifold",
   arXiv:2608.24453, https://arxiv.org/abs/2608.24453. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Papers.arxiv_2608_24453.OttAntonsenManifolds
public import Papers.arxiv_2608_24453.UnstableManifoldParam

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.IntermediateValue

/-!
# Reduced Dynamics Estimates, Splitting Time Bounds, and Phase-Shift Drift Control

This module formalizes the global $\alpha_N$ drift bound and Lemma
`\label{estimate_finite_dim_parameters}` from `MFL_CL_connection.tex` of Kuehn and Landi,
*Unstable Manifolds for the Kuramoto Model: Convergence to the Ott-Antonsen Manifold*
(`arXiv:2608.24453`), proved under standard Lean axioms.

## Main declarations

- `reduced3DSolution_const_of_sin_two_mul_zero`, `reduced3DSolution_alpha_sub_le`: constancy of
  $(A_N, \alpha_N)$ on the invariant loci $\sin(2 N A_N) = 0$ and global drift bound
  $|\alpha_N(t_2) - \alpha_N(t_1)| \le \pi / N$.
- `hitTimeLog`, `splittingTime`, `oaBeta_hitTime`, `exists_unique_betaN_hitTime`,
  `splittingTime_eq_min`, `splittingTime_bounds`: logarithmic hitting time, splitting time
  $\tau_N$, and sharp two-sided hitting-time estimates $(3 / (4 K)) L_N$ and $(3 / K) L_N$
  (together with the paper's lower bound $(1 / (3 K)) L_N$).
- `estimate_finite_dim_parameters_beta`, `estimate_finite_dim_parameters_alpha`,
  `estimate_finite_dim_parameters_A`, `estimate_finite_dim_parameters_explicit`,
  `estimate_finite_dim_parameters`, `estimate_finite_dim_parameters_zero`: Gronwall comparison
  between the finite-$N$ and limiting reduced dynamics with exact exponent $e^{(K/2) t}$ via the
  one-sided Lipschitz bound $H'(x) \le K / 2$, plus the $\beta(0) = \beta_N(0) = 0$ case.
- `counterexample_estimate_finite_dim_parameters_upper`: explicit counterexample refuting the
  inverted upper-bound coefficient $4 / (3 K)$ in `MFL_CL_connection.tex`.

## Source correspondence (`arXiv:2608.24453`)

- `MFL_CL_connection.tex`: Lemma `\ref{estimate_finite_dim_parameters}` and its proof.
- `README.md#formalization-notes`: counterexample and sharp repair for the hitting-time upper
  bound.
-/

public section

open Filter Function Metric Set Topology

namespace Papers.arxiv_2608_24453

/-! ### 1. Global `\alpha_N` Drift Bound and Invariant Loci -/

section AlphaDriftBound

private lemma cexp_I_mul_re_rde (x : ℝ) : (Complex.exp (Complex.I * (x : ℂ))).re = Real.cos x := by
  rw [mul_comm]; exact Complex.exp_ofReal_mul_I_re x

private lemma cexp_I_mul_im_rde (x : ℝ) : (Complex.exp (Complex.I * (x : ℂ))).im = Real.sin x := by
  rw [mul_comm]; exact Complex.exp_ofReal_mul_I_im x

private lemma sin_mul_add_eq_mobius {r v : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) {θ : ℝ}
    (h : Complex.exp (Complex.I * (θ : ℂ)) =
      ((r : ℂ) + Complex.exp (Complex.I * (v : ℂ))) /
        (1 + (r : ℂ) * Complex.exp (Complex.I * (v : ℂ)))) :
    Real.sin θ = (1 - r ^ 2) * Real.sin v / (1 + 2 * r * Real.cos v + r ^ 2) := by
  set E : ℂ := Complex.exp (Complex.I * (v : ℂ))
  set Ebar : ℂ := Complex.exp (Complex.I * ((-v : ℝ) : ℂ))
  have hEEbar : E * Ebar = 1 := by
    dsimp [E, Ebar]; rw [← Complex.exp_add]; convert Complex.exp_zero; push_cast; ring
  have hDpos : 0 < 1 + 2 * r * Real.cos v + r ^ 2 := by
    nlinarith [Real.neg_one_le_cos v, sq_pos_of_pos (sub_pos.mpr hr1)]
  have hden_prod : (1 + (r : ℂ) * E) * (1 + (r : ℂ) * Ebar) =
      ((1 + 2 * r * Real.cos v + r ^ 2 : ℝ) : ℂ) := by
    have hsum : E + Ebar = ((2 * Real.cos v : ℝ) : ℂ) := by
      apply Complex.ext
      · rw [Complex.add_re, cexp_I_mul_re_rde, cexp_I_mul_re_rde, Real.cos_neg, Complex.ofReal_re]
        ring
      · rw [Complex.add_im, cexp_I_mul_im_rde, cexp_I_mul_im_rde, Real.sin_neg, Complex.ofReal_im]
        ring
    calc (1 + (r : ℂ) * E) * (1 + (r : ℂ) * Ebar)
        = 1 + (r : ℂ) * (E + Ebar) + (r : ℂ) ^ 2 * (E * Ebar) := by ring
      _ = ((1 + 2 * r * Real.cos v + r ^ 2 : ℝ) : ℂ) := by
          rw [hsum, hEEbar, mul_one]; push_cast; ring
  have hden_ne : 1 + (r : ℂ) * E ≠ 0 := fun h0 ↦ by
    rw [h0, zero_mul] at hden_prod
    exact (Complex.ofReal_ne_zero.mpr hDpos.ne') hden_prod.symm
  have hbar_ne : 1 + (r : ℂ) * Ebar ≠ 0 := fun h0 ↦ by
    rw [h0, mul_zero] at hden_prod
    exact (Complex.ofReal_ne_zero.mpr hDpos.ne') hden_prod.symm
  have hfrac : ((r : ℂ) + E) / (1 + (r : ℂ) * E) =
      (((r : ℂ) + E) * (1 + (r : ℂ) * Ebar)) / ((1 + 2 * r * Real.cos v + r ^ 2 : ℝ) : ℂ) := by
    rw [← hden_prod, mul_div_mul_right _ _ hbar_ne]
  have him := congrArg Complex.im (h.trans hfrac)
  rw [cexp_I_mul_im_rde, Complex.div_ofReal_im] at him
  have hnum : ((r : ℂ) + E) * (1 + (r : ℂ) * Ebar) =
      ((2 * r : ℝ) : ℂ) + E + ((r ^ 2 : ℝ) : ℂ) * Ebar := by
    calc ((r : ℂ) + E) * (1 + (r : ℂ) * Ebar)
        = (r : ℂ) + (r : ℂ) * (E * Ebar) + E + (r : ℂ) ^ 2 * Ebar := by ring
      _ = ((2 * r : ℝ) : ℂ) + E + ((r ^ 2 : ℝ) : ℂ) * Ebar := by
          rw [hEEbar, mul_one]; push_cast; ring
  rw [hnum] at him
  dsimp only [E, Ebar] at him
  simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
    cexp_I_mul_im_rde, Real.sin_neg, zero_add, zero_mul, add_zero] at him
  rw [him]; ring

/-- If a solution of the reduced 3D system satisfies `sin (2 * N * A_N t₀) = 0` at some time `t₀`,
then both `A_N` and `α_N` are globally constant on `ℝ`. -/
theorem reduced3DSolution_const_of_sin_two_mul_zero {K : ℝ} {N : ℕ} (hN : 3 ≤ N)
    {α_N β_N A_N : ℝ → ℝ} (hsol : IsReduced3DSolution K N α_N β_N A_N) {t₀ : ℝ}
    (hsin : Real.sin (2 * (N : ℝ) * A_N t₀) = 0) :
    ∀ t, A_N t = A_N t₀ ∧ α_N t = α_N t₀ := by
  obtain ⟨hβmem, hβd, hαd, hAd⟩ := isReduced3DSolution_iff.mp hsol
  have hβcont : Continuous β_N := continuous_iff_continuousAt.mpr fun s ↦ (hβd s).continuousAt
  have hA_eq : ∀ t, A_N t = A_N t₀ := by
    intro t
    set a : ℝ := min t₀ t
    set b : ℝ := max t₀ t
    have hab : a ≤ b := min_le_max
    obtain ⟨s_max, _, hs_max⟩ := isCompact_Icc.exists_isMaxOn
      (Set.nonempty_Icc.mpr hab) hβcont.continuousOn
    set β_max : ℝ := β_N s_max
    have hβ_max0 : 0 ≤ β_max := (hβmem s_max).1
    have hβ_max1 : β_max < 1 := (hβmem s_max).2
    have hden_pos : 0 < (1 - β_max ^ N) ^ 2 :=
      sq_pos_of_pos (sub_pos.mpr (pow_lt_one₀ hβ_max0 hβ_max1 (by omega)))
    set L : ℝ := 2 * (N : ℝ) * (|K / 4| / (1 - β_max ^ N) ^ 2)
    have hL_nn : 0 ≤ L := by positivity
    have hderiv_bd : ∀ s ∈ Set.Icc a b,
        |(K / 4) * (1 - β_N s ^ 2) * kuramotoDN N (A_N s) (β_N s)| ≤ L * |A_N s - A_N t₀| := by
      intro s hs
      have hβs0 : 0 ≤ β_N s := (hβmem s).1
      have hβs1 : β_N s < 1 := (hβmem s).2
      have hβsle : β_N s ≤ β_max := hs_max hs
      have hden_ge : (1 - β_max ^ N) ^ 2 ≤ kuramotoDenom N (A_N s) (β_N s) :=
        (pow_le_pow_left₀ (sub_nonneg.mpr (pow_le_one₀ hβ_max0 hβ_max1.le))
          (sub_le_sub_left (pow_le_pow_left₀ hβs0 hβsle N) 1) 2).trans
          (kuramotoDenom_ge_sq N (A_N s) hβs0)
      have hsin_eq : Real.sin (2 * A_N s * (N : ℝ)) =
          Real.sin (2 * (N : ℝ) * (A_N s - A_N t₀)) * Real.cos (2 * (N : ℝ) * A_N t₀) := by
        rw [show 2 * A_N s * (N : ℝ) =
            2 * (N : ℝ) * (A_N s - A_N t₀) + 2 * (N : ℝ) * A_N t₀ by ring,
          Real.sin_add, hsin, mul_zero, add_zero]
      have hsin_le : |Real.sin (2 * A_N s * (N : ℝ))| ≤ 2 * (N : ℝ) * |A_N s - A_N t₀| := by
        rw [hsin_eq, abs_mul]
        calc |Real.sin (2 * (N : ℝ) * (A_N s - A_N t₀))| * |Real.cos (2 * (N : ℝ) * A_N t₀)|
            ≤ |Real.sin (2 * (N : ℝ) * (A_N s - A_N t₀))| * 1 :=
              mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (abs_nonneg _)
          _ = |Real.sin (2 * (N : ℝ) * (A_N s - A_N t₀))| := mul_one _
          _ ≤ |2 * (N : ℝ) * (A_N s - A_N t₀)| := Real.abs_sin_le_abs
          _ = 2 * (N : ℝ) * |A_N s - A_N t₀| := by
              rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * (N : ℝ))]
      have hDN_le : |kuramotoDN N (A_N s) (β_N s)| ≤
          2 * (N : ℝ) * |A_N s - A_N t₀| / (1 - β_max ^ N) ^ 2 := by
        have hkd_pos : 0 < kuramotoDenom N (A_N s) (β_N s) :=
          kuramotoDenom_pos (by omega) (A_N s) hβs0 hβs1
        rw [kuramotoDN_def, abs_div, abs_of_pos hkd_pos, abs_mul, abs_mul, abs_pow, abs_neg,
          abs_of_nonneg hβs0, abs_sub_comm, abs_of_nonneg (by nlinarith : 0 ≤ 1 - β_N s ^ 2)]
        have hnum_le : |Real.sin (2 * A_N s * (N : ℝ))| * β_N s ^ (N - 2) * (1 - β_N s ^ 2) ≤
            2 * (N : ℝ) * |A_N s - A_N t₀| := by
          have h1 : β_N s ^ (N - 2) ≤ 1 := pow_le_one₀ hβs0 hβs1.le
          have h2 : 1 - β_N s ^ 2 ≤ 1 := by nlinarith
          have h3 : β_N s ^ (N - 2) * (1 - β_N s ^ 2) ≤ 1 := by
            have := mul_le_mul h1 h2 (by nlinarith) zero_le_one; linarith
          have h3nn : 0 ≤ β_N s ^ (N - 2) * (1 - β_N s ^ 2) :=
            mul_nonneg (pow_nonneg hβs0 _) (by nlinarith)
          calc |Real.sin (2 * A_N s * (N : ℝ))| * β_N s ^ (N - 2) * (1 - β_N s ^ 2)
              = |Real.sin (2 * A_N s * (N : ℝ))| * (β_N s ^ (N - 2) * (1 - β_N s ^ 2)) := by ring
            _ ≤ (2 * (N : ℝ) * |A_N s - A_N t₀|) * 1 :=
                mul_le_mul hsin_le h3 h3nn (by positivity)
            _ = 2 * (N : ℝ) * |A_N s - A_N t₀| := mul_one _
        exact (div_le_div_of_nonneg_right hnum_le hkd_pos.le).trans
          (div_le_div_of_nonneg_left (by positivity) hden_pos hden_ge)
      rw [abs_mul, abs_mul, abs_of_nonneg (by nlinarith : 0 ≤ 1 - β_N s ^ 2)]
      have h1 : |K / 4| * (1 - β_N s ^ 2) ≤ |K / 4| := by
        nlinarith [abs_nonneg (K / 4), sq_nonneg (β_N s)]
      calc |K / 4| * (1 - β_N s ^ 2) * |kuramotoDN N (A_N s) (β_N s)|
          ≤ |K / 4| * (2 * (N : ℝ) * |A_N s - A_N t₀| / (1 - β_max ^ N) ^ 2) :=
            mul_le_mul h1 hDN_le (abs_nonneg _) (abs_nonneg _)
        _ = L * |A_N s - A_N t₀| := by dsimp [L]; ring
    set u : ℝ → ℝ := fun s ↦ A_N s - A_N t₀
    have hu_d : ∀ s, HasDerivAt u ((K / 4) * (1 - β_N s ^ 2) * kuramotoDN N (A_N s) (β_N s)) s :=
      fun s ↦ (hAd s).sub_const (A_N t₀)
    have hprod_bd : ∀ s ∈ Set.Icc a b,
        |u s * ((K / 4) * (1 - β_N s ^ 2) * kuramotoDN N (A_N s) (β_N s))| ≤ L * u s ^ 2 := by
      intro s hs
      rw [abs_mul]
      exact (mul_le_mul_of_nonneg_left (hderiv_bd s hs) (abs_nonneg (u s))).trans_eq
        (by rw [← mul_assoc, mul_comm |u s| L, mul_assoc, ← sq, sq_abs])
    rcases le_total t₀ t with hle | hle
    · have ha_eq : a = t₀ := min_eq_left hle
      have hb_eq : b = t := max_eq_right hle
      let f : ℝ → ℝ := fun s ↦ Real.exp (-2 * L * (s - t₀)) * u s ^ 2
      have hf_d : ∀ s, HasDerivAt f
          (Real.exp (-2 * L * (s - t₀)) *
            (2 * (u s * ((K / 4) * (1 - β_N s ^ 2) * kuramotoDN N (A_N s) (β_N s))) -
              2 * L * u s ^ 2)) s := fun s ↦ by
        have he := (((hasDerivAt_id s).sub_const t₀).const_mul (-2 * L)).exp
        have hsq := (hu_d s).fun_pow 2
        refine (he.fun_mul hsq).congr_deriv ?_
        simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, mul_one, id_eq]; ring
      have hanti : AntitoneOn f (Set.Icc t₀ t) :=
        antitoneOn_of_deriv_nonpos (convex_Icc t₀ t)
          (fun s _ ↦ (hf_d s).continuousAt.continuousWithinAt)
          (fun s _ ↦ (hf_d s).differentiableAt.differentiableWithinAt)
          fun s hs ↦ by
            rw [(hf_d s).deriv]
            have hmem : s ∈ Set.Icc a b := by
              rw [ha_eq, hb_eq]; exact interior_subset hs
            have hle' := (abs_le.mp (hprod_bd s hmem)).2
            exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (by linarith)
      have hft : f t ≤ f t₀ := hanti ⟨le_rfl, hle⟩ ⟨hle, le_rfl⟩ hle
      have hft0 : f t₀ = 0 := by simp [f, u]
      rw [hft0] at hft
      have husq : u t ^ 2 ≤ 0 := nonpos_of_mul_nonpos_right hft (Real.exp_pos _)
      exact sub_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm husq (sq_nonneg _)))
    · have ha_eq : a = t := min_eq_right hle
      have hb_eq : b = t₀ := max_eq_left hle
      let g : ℝ → ℝ := fun s ↦ Real.exp (2 * L * (s - t₀)) * u s ^ 2
      have hg_d : ∀ s, HasDerivAt g
          (Real.exp (2 * L * (s - t₀)) *
            (2 * (u s * ((K / 4) * (1 - β_N s ^ 2) * kuramotoDN N (A_N s) (β_N s))) +
              2 * L * u s ^ 2)) s := fun s ↦ by
        have he := (((hasDerivAt_id s).sub_const t₀).const_mul (2 * L)).exp
        have hsq := (hu_d s).fun_pow 2
        refine (he.fun_mul hsq).congr_deriv ?_
        simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, mul_one, id_eq]; ring
      have hmono : MonotoneOn g (Set.Icc t t₀) :=
        monotoneOn_of_deriv_nonneg (convex_Icc t t₀)
          (fun s _ ↦ (hg_d s).continuousAt.continuousWithinAt)
          (fun s _ ↦ (hg_d s).differentiableAt.differentiableWithinAt)
          fun s hs ↦ by
            rw [(hg_d s).deriv]
            have hmem : s ∈ Set.Icc a b := by
              rw [ha_eq, hb_eq]; exact interior_subset hs
            have hge' := (abs_le.mp (hprod_bd s hmem)).1
            exact mul_nonneg (Real.exp_pos _).le (by linarith)
      have hgt : g t ≤ g t₀ := hmono ⟨le_rfl, hle⟩ ⟨hle, le_rfl⟩ hle
      have hgt0 : g t₀ = 0 := by simp [g, u]
      rw [hgt0] at hgt
      have husq : u t ^ 2 ≤ 0 := nonpos_of_mul_nonpos_right hgt (Real.exp_pos _)
      exact sub_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm husq (sq_nonneg _)))
  have hα_eq : ∀ t, α_N t = α_N t₀ := by
    have hα_deriv0 : ∀ s, HasDerivAt α_N 0 s := fun s ↦ by
      refine (hαd s).congr_deriv ?_
      rw [hA_eq s, kuramotoDN_def,
        show 2 * A_N t₀ * (N : ℝ) = 2 * (N : ℝ) * A_N t₀ by ring, hsin]
      simp
    exact fun t ↦ is_const_of_deriv_eq_zero (fun s ↦ (hα_deriv0 s).differentiableAt)
      (fun s ↦ (hα_deriv0 s).deriv) t t₀
  exact fun t ↦ ⟨hA_eq t, hα_eq t⟩

/-- Global drift bound `|α_N t₂ - α_N t₁| ≤ π / N` for any solution of the reduced 3D Kuramoto
ODE system with `3 ≤ N`. -/
theorem reduced3DSolution_alpha_sub_le (K : ℝ) {N : ℕ} (hN : 3 ≤ N)
    {α_N β_N A_N : ℝ → ℝ} (hsol : IsReduced3DSolution K N α_N β_N A_N) (t₁ t₂ : ℝ) :
    |α_N t₂ - α_N t₁| ≤ Real.pi / N := by
  obtain ⟨hβmem, _, hαd, _⟩ := isReduced3DSolution_iff.mp hsol
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  set q : ℝ := kuramotoMeanPhase (ansatzPhiVec N (α_N 0) (β_N 0) (A_N 0))
  have hq : ∀ t, kuramotoMeanPhase (ansatzPhiVec N (α_N t) (β_N t) (A_N t)) = q := fun t ↦ by
    rw [← kuramotoRealFlow_ansatzPhiVec_of_isReduced3DSolution (by omega) hsol t]
    exact kuramotoMeanPhase_flow_eq K N t _
  have hsin_eq : ∀ t, Real.sin ((N : ℝ) * (α_N t + q)) =
      (1 - (β_N t ^ N) ^ 2) * ((-1 : ℝ) ^ N * Real.sin (2 * (N : ℝ) * A_N t)) /
        (1 + 2 * β_N t ^ N * Real.cos (2 * (N : ℝ) * A_N t + (N : ℝ) * Real.pi) +
          (β_N t ^ N) ^ 2) := by
    intro t
    have hβ0 : 0 ≤ β_N t := (hβmem t).1
    have hβ1 : β_N t < 1 := (hβmem t).2
    have hr0 : 0 ≤ β_N t ^ N := pow_nonneg hβ0 N
    have hr1 : β_N t ^ N < 1 := pow_lt_one₀ hβ0 hβ1 (by omega)
    have hfi := first_int_express (by omega) hβ0 hβ1 (hq t)
    set v : ℝ := 2 * (N : ℝ) * A_N t + (N : ℝ) * Real.pi
    have hneg1 : (-1 : ℂ) ^ N = Complex.exp (Complex.I * (N : ℂ) * (Real.pi : ℂ)) := by
      rw [show Complex.I * (N : ℂ) * (Real.pi : ℂ) =
          (N : ℂ) * ((Real.pi : ℂ) * Complex.I) by ring,
        Complex.exp_nat_mul, Complex.exp_pi_mul_I]
    have hEv : Complex.exp (Complex.I * (v : ℂ)) =
        (-1 : ℂ) ^ N * Complex.exp (2 * Complex.I * (N : ℂ) * (A_N t : ℂ)) := by
      rw [hneg1, ← Complex.exp_add]; dsimp [v]; congr 1; push_cast; ring
    have hmob : Complex.exp (Complex.I * (((N : ℝ) * (α_N t + q) : ℝ) : ℂ)) =
        (((β_N t ^ N : ℝ) : ℂ) + Complex.exp (Complex.I * (v : ℂ))) /
          (1 + ((β_N t ^ N : ℝ) : ℂ) * Complex.exp (Complex.I * (v : ℂ))) := by
      have hmul := congrArg (fun z ↦ Complex.exp (Complex.I * (N : ℂ) * (α_N t : ℂ)) * z) hfi
      have hL : Complex.exp (Complex.I * (N : ℂ) * (α_N t : ℂ)) *
          Complex.exp (Complex.I * (N : ℂ) * (q : ℂ)) =
          Complex.exp (Complex.I * (((N : ℝ) * (α_N t + q) : ℝ) : ℂ)) := by
        rw [← Complex.exp_add]; congr 1; push_cast; ring
      have hcancel : Complex.exp (Complex.I * (N : ℂ) * (α_N t : ℂ)) *
          Complex.exp (-Complex.I * (N : ℂ) * (α_N t : ℂ)) = 1 := by
        rw [← Complex.exp_add,
          show Complex.I * (N : ℂ) * (α_N t : ℂ) + -Complex.I * (N : ℂ) * (α_N t : ℂ) = 0 by ring,
          Complex.exp_zero]
      rw [hL, mul_div_assoc', ← mul_assoc, hcancel, one_mul] at hmul
      rw [hmul, hEv]
      have hneg_pow : (-(β_N t : ℂ)) ^ N = ((β_N t ^ N : ℝ) : ℂ) * (-1 : ℂ) ^ N := by
        rw [neg_eq_neg_one_mul, mul_pow]; push_cast; ring
      rw [hneg_pow]; push_cast; ring
    have hsin_v : Real.sin v = (-1 : ℝ) ^ N * Real.sin (2 * (N : ℝ) * A_N t) := by
      dsimp [v]; rw [Real.sin_add_nat_mul_pi]
    simpa only [hsin_v] using sin_mul_add_eq_mobius hr0 hr1 hmob
  by_cases hzero : ∃ t₀, Real.sin ((N : ℝ) * (α_N t₀ + q)) = 0
  · obtain ⟨t₀, ht₀⟩ := hzero
    rw [hsin_eq t₀] at ht₀
    have hβ0 : 0 ≤ β_N t₀ := (hβmem t₀).1
    have hβ1 : β_N t₀ < 1 := (hβmem t₀).2
    have hr0 : 0 ≤ β_N t₀ ^ N := pow_nonneg hβ0 N
    have hr1 : β_N t₀ ^ N < 1 := pow_lt_one₀ hβ0 hβ1 (by omega)
    have hden_pos : 0 < 1 + 2 * β_N t₀ ^ N *
        Real.cos (2 * (N : ℝ) * A_N t₀ + (N : ℝ) * Real.pi) + (β_N t₀ ^ N) ^ 2 := by
      nlinarith [Real.neg_one_le_cos (2 * (N : ℝ) * A_N t₀ + (N : ℝ) * Real.pi),
        sq_pos_of_pos (sub_pos.mpr hr1)]
    have hnum0 : (1 - (β_N t₀ ^ N) ^ 2) *
        ((-1 : ℝ) ^ N * Real.sin (2 * (N : ℝ) * A_N t₀)) = 0 :=
      (div_eq_zero_iff.mp ht₀).resolve_right hden_pos.ne'
    have h1r : 1 - (β_N t₀ ^ N) ^ 2 ≠ 0 := by nlinarith
    have hsin0 : Real.sin (2 * (N : ℝ) * A_N t₀) = 0 :=
      (mul_eq_zero.mp ((mul_eq_zero.mp hnum0).resolve_left h1r)).resolve_left
        (pow_ne_zero N (by norm_num))
    have hconst := reduced3DSolution_const_of_sin_two_mul_zero hN hsol hsin0
    rw [(hconst t₂).2, (hconst t₁).2, sub_self, abs_zero]
    positivity
  · push Not at hzero
    set φ : ℝ → ℝ := fun t ↦ (N : ℝ) * (α_N t + q)
    have hφ_cont : Continuous φ :=
      continuous_const.mul ((continuous_iff_continuousAt.mpr fun s ↦
        (hαd s).continuousAt).add continuous_const)
    have hdiff_le : |φ t₂ - φ t₁| ≤ Real.pi := by
      by_contra hgt
      push Not at hgt
      set x : ℝ := min (φ t₁) (φ t₂)
      set y : ℝ := max (φ t₁) (φ t₂)
      have hxy : Real.pi < y - x := by
        dsimp [x, y]
        rcases le_total (φ t₁) (φ t₂) with h | h
        · rw [min_eq_left h, max_eq_right h]; rwa [abs_of_nonneg (sub_nonneg.mpr h)] at hgt
        · rw [min_eq_right h, max_eq_left h]
          rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr h)] at hgt; exact hgt
      set m : ℤ := ⌊x / Real.pi⌋ + 1
      have hm_lo : x < (m : ℝ) * Real.pi := by
        have h1 : x / Real.pi < (m : ℝ) := by
          dsimp [m]; push_cast; exact Int.lt_floor_add_one (x / Real.pi)
        exact (div_lt_iff₀ Real.pi_pos).mp h1
      have hm_hi : (m : ℝ) * Real.pi < y := by
        have h1 : (⌊x / Real.pi⌋ : ℝ) ≤ x / Real.pi := Int.floor_le (x / Real.pi)
        have h2 : (m : ℝ) * Real.pi ≤ x + Real.pi := by
          dsimp [m]; push_cast
          have := mul_le_mul_of_nonneg_right h1 Real.pi_pos.le
          rw [div_mul_cancel₀ _ Real.pi_pos.ne'] at this; linarith
        linarith
      have hmem : (m : ℝ) * Real.pi ∈ Set.Icc x y := ⟨hm_lo.le, hm_hi.le⟩
      have hex : ∃ s, φ s = (m : ℝ) * Real.pi := by
        rcases le_total t₁ t₂ with h12 | h21
        · rcases le_total (φ t₁) (φ t₂) with hf | hf
          · rw [show x = φ t₁ from min_eq_left hf, show y = φ t₂ from max_eq_right hf] at hmem
            obtain ⟨s, _, hs⟩ := intermediate_value_Icc h12 hφ_cont.continuousOn hmem
            exact ⟨s, hs⟩
          · rw [show x = φ t₂ from min_eq_right hf, show y = φ t₁ from max_eq_left hf] at hmem
            obtain ⟨s, _, hs⟩ := intermediate_value_Icc' h12 hφ_cont.continuousOn hmem
            exact ⟨s, hs⟩
        · rcases le_total (φ t₂) (φ t₁) with hf | hf
          · rw [show x = φ t₂ from min_eq_right hf, show y = φ t₁ from max_eq_left hf] at hmem
            obtain ⟨s, _, hs⟩ := intermediate_value_Icc h21 hφ_cont.continuousOn hmem
            exact ⟨s, hs⟩
          · rw [show x = φ t₁ from min_eq_left hf, show y = φ t₂ from max_eq_right hf] at hmem
            obtain ⟨s, _, hs⟩ := intermediate_value_Icc' h21 hφ_cont.continuousOn hmem
            exact ⟨s, hs⟩
      obtain ⟨s, hs⟩ := hex
      have hsin_s : Real.sin (φ s) = 0 := by rw [hs, Real.sin_int_mul_pi]
      exact hzero s hsin_s
    have hmul : (N : ℝ) * |α_N t₂ - α_N t₁| ≤ Real.pi := by
      have heq : φ t₂ - φ t₁ = (N : ℝ) * (α_N t₂ - α_N t₁) := by dsimp [φ]; ring
      rwa [heq, abs_mul, abs_of_pos hNpos] at hdiff_le
    exact (le_div_iff₀' hNpos).mpr hmul

end AlphaDriftBound

/-! ### 2. Splitting Time `\tau_N` and Hitting-Time Bounds -/

section SplittingTime

/-- Logarithmic hitting-time factor
`L(β₀, βtilde) = log ((βtilde^2 (1 - β₀^2)) / (β₀^2 (1 - βtilde^2)))`. -/
noncomputable def hitTimeLog (β₀ βtilde : ℝ) : ℝ :=
  Real.log ((βtilde ^ 2 * (1 - β₀ ^ 2)) / (β₀ ^ 2 * (1 - βtilde ^ 2)))

theorem hitTimeLog_def (β₀ βtilde : ℝ) :
    hitTimeLog β₀ βtilde =
      Real.log ((βtilde ^ 2 * (1 - β₀ ^ 2)) / (β₀ ^ 2 * (1 - βtilde ^ 2))) := by rfl

theorem hitTimeLog_pos {β₀ βtilde : ℝ} (hβ₀ : 0 < β₀) (hlt : β₀ < βtilde) (hβt : βtilde < 1) :
    0 < hitTimeLog β₀ βtilde := by
  rw [hitTimeLog_def]
  have hden : 0 < β₀ ^ 2 * (1 - βtilde ^ 2) := mul_pos (sq_pos_of_pos hβ₀) (by nlinarith)
  refine Real.log_pos ((one_lt_div hden).mpr ?_)
  nlinarith [sq_pos_of_pos hβ₀, sub_pos.mpr hlt]

/-- Splitting time `\tau_N = inf { t ≥ 0 | β(t) = βtilde ∨ β_N(t) = βtilde }` from
Lemma `\ref{estimate_finite_dim_parameters}`. -/
noncomputable def splittingTime (K β₀ : ℝ) (β_N : ℝ → ℝ) (βtilde : ℝ) : ℝ :=
  sInf {t : ℝ | 0 ≤ t ∧ (oaBeta K β₀ t = βtilde ∨ β_N t = βtilde)}

theorem splittingTime_def (K β₀ : ℝ) (β_N : ℝ → ℝ) (βtilde : ℝ) :
    splittingTime K β₀ β_N βtilde =
      sInf {t : ℝ | 0 ≤ t ∧ (oaBeta K β₀ t = βtilde ∨ β_N t = βtilde)} := by rfl

/-- Exact hitting time and strict monotonicity of the Ott–Antonsen trajectory `oaBeta K β₀`. -/
theorem oaBeta_hitTime {K β₀ βtilde : ℝ} (hK : 0 < K) (hβ₀ : 0 < β₀)
    (hlt : β₀ < βtilde) (hβt : βtilde < 1) :
    oaBeta K β₀ (hitTimeLog β₀ βtilde / K) = βtilde ∧
      StrictMono (oaBeta K β₀) ∧
      ∀ t ≤ hitTimeLog β₀ βtilde / K, oaBeta K β₀ t ≤ βtilde := by
  have hβ₀1 : β₀ < 1 := hlt.trans hβt
  have hβt0 : 0 < βtilde := hβ₀.trans hlt
  have hsm : StrictMono (oaBeta K β₀) := by
    refine strictMono_of_deriv_pos fun t ↦ ?_
    rw [(hasDerivAt_oaBeta K hβ₀.le hβ₀1 t).deriv]
    have hpos := oaBeta_pos (K := K) hβ₀ hβ₀1 t
    have hlt1 := oaBeta_lt_one (K := K) hβ₀.le hβ₀1 t
    have : 0 < 1 - oaBeta K β₀ t ^ 2 := by nlinarith
    positivity
  have hhit : oaBeta K β₀ (hitTimeLog β₀ βtilde / K) = βtilde := by
    rw [oaBeta_def, hitTimeLog_def,
      show -K * (Real.log ((βtilde ^ 2 * (1 - β₀ ^ 2)) / (β₀ ^ 2 * (1 - βtilde ^ 2))) / K) =
        -Real.log ((βtilde ^ 2 * (1 - β₀ ^ 2)) / (β₀ ^ 2 * (1 - βtilde ^ 2))) by
        field_simp [hK.ne'],
      Real.exp_neg, Real.exp_log (div_pos (mul_pos (sq_pos_of_pos hβt0) (by nlinarith))
        (mul_pos (sq_pos_of_pos hβ₀) (by nlinarith))), inv_div]
    have h1β₀ : 1 - β₀ ^ 2 ≠ 0 := by nlinarith
    have hrad : β₀ ^ 2 + (1 - β₀ ^ 2) * (β₀ ^ 2 * (1 - βtilde ^ 2) / (βtilde ^ 2 * (1 - β₀ ^ 2))) =
        (β₀ / βtilde) ^ 2 := by
      field_simp [h1β₀, hβt0.ne']; ring
    rw [hrad, Real.sqrt_sq (div_nonneg hβ₀.le hβt0.le)]
    field_simp [hβ₀.ne', hβt0.ne']
  exact ⟨hhit, hsm, fun t ht ↦ (hsm.monotone ht).trans_eq hhit⟩

/-- If `β_N 0 = 0` in a reduced 3D solution (`3 ≤ N`), then `α_N`, `β_N`, and `A_N` are constant
with `β_N ≡ 0`. -/
theorem reduced3DSolution_eq_const_of_beta_zero {K : ℝ} {N : ℕ} (hN : 3 ≤ N)
    {α_N β_N A_N : ℝ → ℝ} (hsol : IsReduced3DSolution K N α_N β_N A_N) (hβ0 : β_N 0 = 0) :
    (∀ t, α_N t = α_N 0) ∧ (∀ t, β_N t = 0) ∧ (∀ t, A_N t = A_N 0) := by
  have hconst : IsReduced3DSolution K N (fun _ ↦ α_N 0) (fun _ ↦ 0) (fun _ ↦ A_N 0) := by
    rw [isReduced3DSolution_iff]
    refine ⟨fun _ ↦ ⟨le_rfl, zero_lt_one⟩, fun t ↦ by simpa using hasDerivAt_const t (0 : ℝ),
      fun t ↦ by simpa [kuramotoDN_beta_zero hN] using hasDerivAt_const t (α_N 0),
      fun t ↦ by simpa [kuramotoDN_beta_zero hN] using hasDerivAt_const t (A_N 0)⟩
  obtain ⟨hα, hβ, hA⟩ := isReduced3DSolution_unique hN hsol hconst rfl hβ0 rfl
  exact ⟨fun t ↦ congrFun hα t, fun t ↦ congrFun hβ t, fun t ↦ congrFun hA t⟩

/-- Positivity persistence: if `0 < K`, `3 ≤ N`, and `0 < β_N 0`, then `0 < β_N t` for all `t`. -/
theorem reduced3DSolution_beta_pos {K : ℝ} (hK : 0 < K) {N : ℕ} (hN : 3 ≤ N)
    {α_N β_N A_N : ℝ → ℝ} (hsol : IsReduced3DSolution K N α_N β_N A_N) (hβ0 : 0 < β_N 0) :
    ∀ t, 0 < β_N t := by
  obtain ⟨hβmem, hβd, _, _⟩ := isReduced3DSolution_iff.mp hsol
  have hmono : Monotone β_N := by
    refine monotone_of_deriv_nonneg (fun s ↦ (hβd s).differentiableAt) fun s ↦ ?_
    rw [(hβd s).deriv]
    have h1β : 0 < 1 - β_N s ^ 2 := by nlinarith [(hβmem s).1, (hβmem s).2]
    have hBN : 1 / 3 ≤ kuramotoBN N (A_N s) (β_N s) :=
      (kuramotoBN_lower_bound hN (hβmem s).1 (hβmem s).2 (A_N s)).2.2
    have := (hβmem s).1; positivity
  have hanti : Antitone (fun s ↦ (β_N s ^ 2 / (1 - β_N s ^ 2)) * Real.exp (-(4 * K / 3) * s)) := by
    have hd : ∀ s, HasDerivAt
        (fun τ ↦ (β_N τ ^ 2 / (1 - β_N τ ^ 2)) * Real.exp (-(4 * K / 3) * τ))
        ((β_N s ^ 2 / (1 - β_N s ^ 2)) * (K * kuramotoBN N (A_N s) (β_N s) - 4 * K / 3) *
          Real.exp (-(4 * K / 3) * s)) s := fun s ↦ by
      have h1β : 0 < 1 - β_N s ^ 2 := by nlinarith [(hβmem s).1, (hβmem s).2]
      have hsq := (hβd s).fun_pow 2
      have hquot := hsq.fun_div ((hasDerivAt_const s (1 : ℝ)).fun_sub hsq) h1β.ne'
      have hexp := ((hasDerivAt_id s).const_mul (-(4 * K / 3))).exp
      refine (hquot.fun_mul hexp).congr_deriv ?_
      simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, mul_one, id_eq]
      field_simp [h1β.ne']; ring
    refine antitone_of_deriv_nonpos (fun s ↦ (hd s).differentiableAt) fun s ↦ ?_
    rw [(hd s).deriv]
    have h1β : 0 < 1 - β_N s ^ 2 := by nlinarith [(hβmem s).1, (hβmem s).2]
    have hBN : kuramotoBN N (A_N s) (β_N s) ≤ 4 / 3 :=
      (kuramotoBN_upper_bound hN (hβmem s).1 (hβmem s).2 (A_N s)).2.2
    have hcoeff : K * kuramotoBN N (A_N s) (β_N s) - 4 * K / 3 ≤ 0 := by nlinarith
    exact mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos (by positivity) hcoeff) (Real.exp_pos _).le
  intro t
  rcases le_or_gt 0 t with ht | ht
  · exact hβ0.trans_le (hmono ht)
  · have hle := hanti ht.le
    simp only [mul_zero, Real.exp_zero, mul_one] at hle
    have hpos0 : 0 < β_N 0 ^ 2 / (1 - β_N 0 ^ 2) :=
      div_pos (sq_pos_of_pos hβ0) (by nlinarith [(hβmem 0).1, (hβmem 0).2])
    have hpost : 0 < β_N t ^ 2 / (1 - β_N t ^ 2) :=
      pos_of_mul_pos_left (hpos0.trans_le hle) (Real.exp_pos _).le
    have hsqpos : 0 < β_N t ^ 2 :=
      (div_pos_iff_of_pos_right (by nlinarith [(hβmem t).1, (hβmem t).2])).mp hpost
    exact lt_of_le_of_ne (hβmem t).1 fun h0 ↦ by rw [← h0] at hsqpos; norm_num at hsqpos

/-- Derivative of the log-odds `log (β_N(t)^2 / (1 - β_N(t)^2))` along a positive reduced 3D
trajectory equals `K * B_N(A_N(t), β_N(t))`. -/
theorem hasDerivAt_log_beta_sq_div {K : ℝ} (hK : 0 < K) {N : ℕ} (hN : 3 ≤ N)
    {α_N β_N A_N : ℝ → ℝ} (hsol : IsReduced3DSolution K N α_N β_N A_N) (hβ0 : 0 < β_N 0)
    (t : ℝ) :
    HasDerivAt (fun s ↦ Real.log (β_N s ^ 2 / (1 - β_N s ^ 2)))
      (K * kuramotoBN N (A_N t) (β_N t)) t := by
  obtain ⟨hβmem, hβd, _, _⟩ := isReduced3DSolution_iff.mp hsol
  have hβpos : 0 < β_N t := reduced3DSolution_beta_pos hK hN hsol hβ0 t
  have hβlt : β_N t < 1 := (hβmem t).2
  have h1β : 0 < 1 - β_N t ^ 2 := by nlinarith
  have hsq := (hβd t).fun_pow 2
  have hquot := hsq.fun_div ((hasDerivAt_const t (1 : ℝ)).fun_sub hsq) h1β.ne'
  have hqpos : 0 < β_N t ^ 2 / (1 - β_N t ^ 2) := div_pos (sq_pos_of_pos hβpos) h1β
  refine (hquot.log hqpos.ne').congr_deriv ?_
  simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
  field_simp [hβpos.ne', h1β.ne']; ring

/-- Existence, strict monotonicity, and sharp two-sided bounds `(3/(4K)) L_N ≤ t_N ≤ (3/K) L_N`
for the unique time `t_N > 0` at which `β_N(t_N) = βtilde`. -/
theorem exists_unique_betaN_hitTime {K : ℝ} (hK : 0 < K) {N : ℕ} (hN : 3 ≤ N)
    {βtilde : ℝ} (hβt1 : βtilde < 1)
    {α_N β_N A_N : ℝ → ℝ} (hsol : IsReduced3DSolution K N α_N β_N A_N)
    (hβ0_pos : 0 < β_N 0) (hβ0_lt : β_N 0 < βtilde) :
    ∃ t_N : ℝ, 0 < t_N ∧
      β_N t_N = βtilde ∧
      StrictMono β_N ∧
      (3 / (4 * K)) * hitTimeLog (β_N 0) βtilde ≤ t_N ∧
      t_N ≤ (3 / K) * hitTimeLog (β_N 0) βtilde := by
  obtain ⟨hβmem, hβd, _, _⟩ := isReduced3DSolution_iff.mp hsol
  have hsm : StrictMono β_N := by
    refine strictMono_of_deriv_pos fun s ↦ ?_
    rw [(hβd s).deriv]
    have hpos := reduced3DSolution_beta_pos hK hN hsol hβ0_pos s
    have hlt1 := (hβmem s).2
    have h1β : 0 < 1 - β_N s ^ 2 := by nlinarith
    have hBN : 1 / 3 ≤ kuramotoBN N (A_N s) (β_N s) :=
      (kuramotoBN_lower_bound hN hpos.le hlt1 (A_N s)).2.2
    positivity
  have hcont : Continuous β_N := continuous_iff_continuousAt.mpr fun s ↦ (hβd s).continuousAt
  have htend := reduced3DSolution_beta_tendsto_one_atTop hK hN hsol hβ0_pos
  have hev : ∀ᶠ s in atTop, βtilde < β_N s := htend.eventually (Ioi_mem_nhds hβt1)
  obtain ⟨T, hT⟩ := (hev.and (eventually_ge_atTop (0 : ℝ))).exists
  obtain ⟨t_N, ht_N_mem, ht_N_eq⟩ := intermediate_value_Icc hT.2 hcont.continuousOn
    ⟨hβ0_lt.le, hT.1.le⟩
  have ht_N_pos : 0 < t_N := lt_of_le_of_ne ht_N_mem.1 fun h0 ↦ by
    rw [← h0] at ht_N_eq; linarith
  set g : ℝ → ℝ := fun s ↦ Real.log (β_N s ^ 2 / (1 - β_N s ^ 2))
  have hg_d : ∀ s, HasDerivAt g (K * kuramotoBN N (A_N s) (β_N s)) s :=
    hasDerivAt_log_beta_sq_div hK hN hsol hβ0_pos
  obtain ⟨c, _, hc⟩ := exists_hasDerivAt_eq_slope g
    (fun s ↦ K * kuramotoBN N (A_N s) (β_N s)) ht_N_pos
    (fun s _ ↦ (hg_d s).continuousAt.continuousWithinAt)
    (fun s _ ↦ hg_d s)
  have hdiff : g t_N - g 0 = hitTimeLog (β_N 0) βtilde := by
    have hβt0 : 0 < βtilde := hβ0_pos.trans hβ0_lt
    have h1 : 0 < βtilde ^ 2 / (1 - βtilde ^ 2) :=
      div_pos (sq_pos_of_pos hβt0) (by nlinarith)
    have h2 : 0 < β_N 0 ^ 2 / (1 - β_N 0 ^ 2) :=
      div_pos (sq_pos_of_pos hβ0_pos) (by nlinarith [(hβmem 0).2])
    dsimp [g]
    rw [ht_N_eq, ← Real.log_div h1.ne' h2.ne', hitTimeLog_def]
    congr 1; field_simp [(by nlinarith : 1 - βtilde ^ 2 ≠ 0),
      (by nlinarith [(hβmem 0).2] : 1 - β_N 0 ^ 2 ≠ 0), hβ0_pos.ne']
  rw [sub_zero, hdiff] at hc
  have hL_eq : hitTimeLog (β_N 0) βtilde = K * kuramotoBN N (A_N c) (β_N c) * t_N := by
    have := (eq_div_iff ht_N_pos.ne').mp hc; linarith
  have hBN_lo := (kuramotoBN_lower_bound hN (hβmem c).1 (hβmem c).2 (A_N c)).2.2
  have hBN_hi := (kuramotoBN_upper_bound hN (hβmem c).1 (hβmem c).2 (A_N c)).2.2
  have hlo : (3 / (4 * K)) * hitTimeLog (β_N 0) βtilde ≤ t_N := by
    rw [hL_eq, show (3 / (4 * K)) * (K * kuramotoBN N (A_N c) (β_N c) * t_N) =
      (3 / 4) * kuramotoBN N (A_N c) (β_N c) * t_N by field_simp [hK.ne']]
    nlinarith
  have hhi : t_N ≤ (3 / K) * hitTimeLog (β_N 0) βtilde := by
    rw [hL_eq, show (3 / K) * (K * kuramotoBN N (A_N c) (β_N c) * t_N) =
      3 * kuramotoBN N (A_N c) (β_N c) * t_N by field_simp [hK.ne']]
    nlinarith
  exact ⟨t_N, ht_N_pos, ht_N_eq, hsm, hlo, hhi⟩

/-- When both `β₀ > 0` and `β_N 0 > 0`, the splitting time equals the minimum of the two unique
hitting times. -/
theorem splittingTime_eq_min {K : ℝ} (hK : 0 < K) {N : ℕ} (hN : 3 ≤ N)
    {β₀ βtilde t_N : ℝ} (hβ₀ : 0 < β₀) (hβ₀lt : β₀ < βtilde) (hβt1 : βtilde < 1)
    {α_N β_N A_N : ℝ → ℝ} (hsol : IsReduced3DSolution K N α_N β_N A_N)
    (hβN0_pos : 0 < β_N 0) (hβN0_lt : β_N 0 < βtilde)
    (ht_N_eq : β_N t_N = βtilde) :
    splittingTime K β₀ β_N βtilde = min (hitTimeLog β₀ βtilde / K) t_N := by
  obtain ⟨hoa_eq, hoa_sm, _⟩ := oaBeta_hitTime hK hβ₀ hβ₀lt hβt1
  obtain ⟨t_N', ht_N'_pos, ht_N'_eq, hβ_sm, _, _⟩ :=
    exists_unique_betaN_hitTime hK hN hβt1 hsol hβN0_pos hβN0_lt
  have ht_eq : t_N = t_N' := hβ_sm.injective (ht_N_eq.trans ht_N'_eq.symm)
  subst ht_eq
  set t₁ : ℝ := hitTimeLog β₀ βtilde / K
  have ht₁_pos : 0 < t₁ := div_pos (hitTimeLog_pos hβ₀ hβ₀lt hβt1) hK
  have hset : {t : ℝ | 0 ≤ t ∧ (oaBeta K β₀ t = βtilde ∨ β_N t = βtilde)} = {t₁, t_N} := by
    ext t; simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨_, h1 | h2⟩
      · exact Or.inl (hoa_sm.injective (h1.trans hoa_eq.symm))
      · exact Or.inr (hβ_sm.injective (h2.trans ht_N_eq.symm))
    · rintro (rfl | rfl)
      · exact ⟨ht₁_pos.le, Or.inl hoa_eq⟩
      · exact ⟨ht_N'_pos.le, Or.inr ht_N_eq⟩
  rw [splittingTime_def, hset, csInf_pair]

/-- Exact splitting time when `0 < β₀ < βtilde` and `β_N 0 = 0`. -/
theorem splittingTime_of_betaN_zero {K : ℝ} (hK : 0 < K) {N : ℕ} (hN : 3 ≤ N)
    {β₀ βtilde : ℝ} (hβ₀ : 0 < β₀) (hβ₀lt : β₀ < βtilde) (hβt1 : βtilde < 1)
    {α_N β_N A_N : ℝ → ℝ} (hsol : IsReduced3DSolution K N α_N β_N A_N) (hβN0 : β_N 0 = 0) :
    splittingTime K β₀ β_N βtilde = hitTimeLog β₀ βtilde / K := by
  obtain ⟨hoa_eq, hoa_sm, _⟩ := oaBeta_hitTime hK hβ₀ hβ₀lt hβt1
  have hβz := (reduced3DSolution_eq_const_of_beta_zero hN hsol hβN0).2.1
  have hβt0 : 0 < βtilde := hβ₀.trans hβ₀lt
  have ht₁_pos : 0 < hitTimeLog β₀ βtilde / K := div_pos (hitTimeLog_pos hβ₀ hβ₀lt hβt1) hK
  have hset : {t : ℝ | 0 ≤ t ∧ (oaBeta K β₀ t = βtilde ∨ β_N t = βtilde)} =
      {hitTimeLog β₀ βtilde / K} := by
    ext t; simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · rintro ⟨_, h1 | h2⟩
      · exact hoa_sm.injective (h1.trans hoa_eq.symm)
      · rw [hβz t] at h2; exact absurd h2.symm hβt0.ne'
    · rintro rfl; exact ⟨ht₁_pos.le, Or.inl hoa_eq⟩
  rw [splittingTime_def, hset, csInf_singleton]

/-- Exact splitting time and two-sided bounds when `β₀ = 0` and `0 < β_N 0 < βtilde`. -/
theorem splittingTime_of_beta0_zero {K : ℝ} (hK : 0 < K) {N : ℕ} (hN : 3 ≤ N)
    {βtilde : ℝ} (hβt1 : βtilde < 1)
    {α_N β_N A_N : ℝ → ℝ} (hsol : IsReduced3DSolution K N α_N β_N A_N)
    (hβN0_pos : 0 < β_N 0) (hβN0_lt : β_N 0 < βtilde) :
    (3 / (4 * K)) * hitTimeLog (β_N 0) βtilde ≤ splittingTime K 0 β_N βtilde ∧
      splittingTime K 0 β_N βtilde ≤ (3 / K) * hitTimeLog (β_N 0) βtilde ∧
      β_N (splittingTime K 0 β_N βtilde) = βtilde := by
  obtain ⟨t_N, ht_N_pos, ht_N_eq, hβ_sm, hlo, hhi⟩ :=
    exists_unique_betaN_hitTime hK hN hβt1 hsol hβN0_pos hβN0_lt
  have hβt0 : 0 < βtilde := hβN0_pos.trans hβN0_lt
  have hset : {t : ℝ | 0 ≤ t ∧ (oaBeta K 0 t = βtilde ∨ β_N t = βtilde)} = {t_N} := by
    ext t; simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, oaBeta_beta_zero]
    constructor
    · rintro ⟨_, h1 | h2⟩
      · exact absurd h1.symm hβt0.ne'
      · exact hβ_sm.injective (h2.trans ht_N_eq.symm)
    · rintro rfl; exact ⟨ht_N_pos.le, Or.inr ht_N_eq⟩
  have hτ : splittingTime K 0 β_N βtilde = t_N := by
    rw [splittingTime_def, hset, csInf_singleton]
  rw [hτ]
  exact ⟨hlo, hhi, ht_N_eq⟩

/-- Complete collection of splitting-time bounds for Lemma `\ref{estimate_finite_dim_parameters}`:
positivity, trajectory confinement `oaBeta ≤ βtilde` and `β_N ≤ βtilde` on `[0, τ_N]`, sharp
two-sided hitting-time estimates `(3/(4K)) L_N` and `(3/K) L_N` (and the paper's `(1/(3K)) L_N`
lower bound), exponential factor bound `exp((K/2) τ_N) ≤ √(...)`, and both boundary cases
`β_N 0 = 0` and `β₀ = 0`. -/
theorem splittingTime_bounds {K : ℝ} (hK : 0 < K) {N : ℕ} (hN : 3 ≤ N)
    {β₀ βtilde : ℝ} (hβt1 : βtilde < 1) (hβ₀0 : 0 ≤ β₀) (hβ₀lt : β₀ < βtilde)
    {α_N β_N A_N : ℝ → ℝ} (hsol : IsReduced3DSolution K N α_N β_N A_N)
    (hβN0lt : β_N 0 < βtilde) (hpos : 0 < β₀ ∨ 0 < β_N 0) :
    0 < splittingTime K β₀ β_N βtilde ∧
    (∀ t ∈ Set.Icc 0 (splittingTime K β₀ β_N βtilde),
      oaBeta K β₀ t ≤ βtilde ∧ β_N t ≤ βtilde) ∧
    (0 < β₀ → 0 < β_N 0 →
      min (hitTimeLog β₀ βtilde) ((3 / 4) * hitTimeLog (β_N 0) βtilde) / K ≤
        splittingTime K β₀ β_N βtilde ∧
      min (hitTimeLog β₀ βtilde) ((1 / 3) * hitTimeLog (β_N 0) βtilde) / K ≤
        splittingTime K β₀ β_N βtilde ∧
      splittingTime K β₀ β_N βtilde ≤
        min (hitTimeLog β₀ βtilde) (3 * hitTimeLog (β_N 0) βtilde) / K ∧
      Real.exp ((K / 2) * splittingTime K β₀ β_N βtilde) ≤
        Real.sqrt ((βtilde ^ 2 * (1 - β₀ ^ 2)) / (β₀ ^ 2 * (1 - βtilde ^ 2)))) ∧
    (0 < β₀ → β_N 0 = 0 → splittingTime K β₀ β_N βtilde = hitTimeLog β₀ βtilde / K) ∧
    (β₀ = 0 → 0 < β_N 0 →
      (3 / (4 * K)) * hitTimeLog (β_N 0) βtilde ≤ splittingTime K 0 β_N βtilde ∧
      splittingTime K 0 β_N βtilde ≤ (3 / K) * hitTimeLog (β_N 0) βtilde) := by
  obtain ⟨hβmem, _, _, _⟩ := isReduced3DSolution_iff.mp hsol
  have hβt0 : 0 < βtilde := by
    rcases hpos with h | h
    · exact h.trans hβ₀lt
    · exact h.trans hβN0lt
  have hmin_div : ∀ a b : ℝ, min a b / K = min (a / K) (b / K) := fun a b ↦ by
    rcases le_total a b with h | h
    · rw [min_eq_left h, min_eq_left (div_le_div_of_nonneg_right h hK.le)]
    · rw [min_eq_right h, min_eq_right (div_le_div_of_nonneg_right h hK.le)]
  have hboth : 0 < β₀ → 0 < β_N 0 →
      min (hitTimeLog β₀ βtilde) ((3 / 4) * hitTimeLog (β_N 0) βtilde) / K ≤
        splittingTime K β₀ β_N βtilde ∧
      min (hitTimeLog β₀ βtilde) ((1 / 3) * hitTimeLog (β_N 0) βtilde) / K ≤
        splittingTime K β₀ β_N βtilde ∧
      splittingTime K β₀ β_N βtilde ≤
        min (hitTimeLog β₀ βtilde) (3 * hitTimeLog (β_N 0) βtilde) / K ∧
      Real.exp ((K / 2) * splittingTime K β₀ β_N βtilde) ≤
        Real.sqrt ((βtilde ^ 2 * (1 - β₀ ^ 2)) / (β₀ ^ 2 * (1 - βtilde ^ 2))) := by
    intro h0 hN0
    obtain ⟨t_N, _, ht_N_eq, _, hlo, hhi⟩ :=
      exists_unique_betaN_hitTime hK hN hβt1 hsol hN0 hβN0lt
    have hτ := splittingTime_eq_min hK hN h0 hβ₀lt hβt1 hsol hN0 hβN0lt ht_N_eq
    have hLN_pos := hitTimeLog_pos hN0 hβN0lt hβt1
    have hlo' : ((3 / 4) * hitTimeLog (β_N 0) βtilde) / K ≤ t_N := by
      rwa [show ((3 / 4) * hitTimeLog (β_N 0) βtilde) / K =
        (3 / (4 * K)) * hitTimeLog (β_N 0) βtilde by ring]
    have hlo13 : ((1 / 3) * hitTimeLog (β_N 0) βtilde) / K ≤ t_N :=
      (div_le_div_of_nonneg_right (by nlinarith) hK.le).trans hlo'
    have hhi' : t_N ≤ (3 * hitTimeLog (β_N 0) βtilde) / K := by
      rwa [show (3 * hitTimeLog (β_N 0) βtilde) / K =
        (3 / K) * hitTimeLog (β_N 0) βtilde by ring]
    have hmin1 : min (hitTimeLog β₀ βtilde) ((3 / 4) * hitTimeLog (β_N 0) βtilde) / K ≤
        splittingTime K β₀ β_N βtilde := by
      rw [hτ, hmin_div]; exact min_le_min_left _ hlo'
    have hmin2 : min (hitTimeLog β₀ βtilde) ((1 / 3) * hitTimeLog (β_N 0) βtilde) / K ≤
        splittingTime K β₀ β_N βtilde := by
      rw [hτ, hmin_div]; exact min_le_min_left _ hlo13
    have hmax : splittingTime K β₀ β_N βtilde ≤
        min (hitTimeLog β₀ βtilde) (3 * hitTimeLog (β_N 0) βtilde) / K := by
      rw [hτ, hmin_div]; exact min_le_min_left _ hhi'
    have hexp : Real.exp ((K / 2) * splittingTime K β₀ β_N βtilde) ≤
        Real.sqrt ((βtilde ^ 2 * (1 - β₀ ^ 2)) / (β₀ ^ 2 * (1 - βtilde ^ 2))) := by
      set X : ℝ := (βtilde ^ 2 * (1 - β₀ ^ 2)) / (β₀ ^ 2 * (1 - βtilde ^ 2))
      have hX_pos : 0 < X :=
        div_pos (mul_pos (sq_pos_of_pos hβt0) (by nlinarith [hβ₀lt.trans hβt1]))
          (mul_pos (sq_pos_of_pos h0) (by nlinarith))
      have hτ_le : splittingTime K β₀ β_N βtilde ≤ hitTimeLog β₀ βtilde / K := by
        rw [hτ]; exact min_le_left _ _
      have hle_half : (K / 2) * splittingTime K β₀ β_N βtilde ≤ Real.log X / 2 := by
        have := mul_le_mul_of_nonneg_left hτ_le (by positivity : (0 : ℝ) ≤ K / 2)
        refine this.trans_eq ?_
        rw [hitTimeLog_def]; dsimp [X]; field_simp [hK.ne']
      calc Real.exp ((K / 2) * splittingTime K β₀ β_N βtilde)
          ≤ Real.exp (Real.log X / 2) := Real.exp_le_exp.mpr hle_half
        _ = Real.sqrt X :=
            ((Real.sqrt_eq_iff_eq_sq hX_pos.le (Real.exp_pos _).le).mpr
              (by rw [sq, ← Real.exp_add, add_halves, Real.exp_log hX_pos])).symm
    exact ⟨hmin1, hmin2, hmax, hexp⟩
  have hcase1 : 0 < β₀ → β_N 0 = 0 → splittingTime K β₀ β_N βtilde = hitTimeLog β₀ βtilde / K :=
    fun h0 hN0 ↦ splittingTime_of_betaN_zero hK hN h0 hβ₀lt hβt1 hsol hN0
  have hcase2 : β₀ = 0 → 0 < β_N 0 →
      (3 / (4 * K)) * hitTimeLog (β_N 0) βtilde ≤ splittingTime K 0 β_N βtilde ∧
      splittingTime K 0 β_N βtilde ≤ (3 / K) * hitTimeLog (β_N 0) βtilde := by
    intro _ hN0
    have h := splittingTime_of_beta0_zero hK hN hβt1 hsol hN0 hβN0lt
    exact ⟨h.1, h.2.1⟩
  have hτ_pos_and_bd : 0 < splittingTime K β₀ β_N βtilde ∧
      ∀ t ∈ Set.Icc 0 (splittingTime K β₀ β_N βtilde),
        oaBeta K β₀ t ≤ βtilde ∧ β_N t ≤ βtilde := by
    rcases eq_or_lt_of_le hβ₀0 with rfl | h0
    · have hN0 : 0 < β_N 0 := hpos.resolve_left (lt_irrefl 0)
      obtain ⟨t_N, ht_N_pos, ht_N_eq, hβ_sm, _, _⟩ :=
        exists_unique_betaN_hitTime hK hN hβt1 hsol hN0 hβN0lt
      have hτ_eq : splittingTime K 0 β_N βtilde = t_N := by
        have h := (splittingTime_of_beta0_zero hK hN hβt1 hsol hN0 hβN0lt).2.2
        exact hβ_sm.injective (h.trans ht_N_eq.symm)
      rw [hτ_eq]
      exact ⟨ht_N_pos, fun t ht ↦ ⟨by rw [oaBeta_beta_zero]; exact hβt0.le,
        (hβ_sm.monotone ht.2).trans_eq ht_N_eq⟩⟩
    · rcases eq_or_lt_of_le (hβmem 0).1 with hN0 | hN0
      · have hτ_eq := splittingTime_of_betaN_zero hK hN h0 hβ₀lt hβt1 hsol hN0.symm
        obtain ⟨_, _, hoa_le⟩ := oaBeta_hitTime hK h0 hβ₀lt hβt1
        have hβz := (reduced3DSolution_eq_const_of_beta_zero hN hsol hN0.symm).2.1
        rw [hτ_eq]
        exact ⟨div_pos (hitTimeLog_pos h0 hβ₀lt hβt1) hK,
          fun t ht ↦ ⟨hoa_le t ht.2, by rw [hβz t]; exact hβt0.le⟩⟩
      · obtain ⟨_, _, hoa_le⟩ := oaBeta_hitTime hK h0 hβ₀lt hβt1
        obtain ⟨t_N, ht_N_pos, ht_N_eq, hβ_sm, _, _⟩ :=
          exists_unique_betaN_hitTime hK hN hβt1 hsol hN0 hβN0lt
        have hτ_eq := splittingTime_eq_min hK hN h0 hβ₀lt hβt1 hsol hN0 hβN0lt ht_N_eq
        rw [hτ_eq]
        refine ⟨lt_min (div_pos (hitTimeLog_pos h0 hβ₀lt hβt1) hK) ht_N_pos, fun t ht ↦ ?_⟩
        exact ⟨hoa_le t (ht.2.trans (min_le_left _ _)),
          (hβ_sm.monotone (ht.2.trans (min_le_right _ _))).trans_eq ht_N_eq⟩
  exact ⟨hτ_pos_and_bd.1, hτ_pos_and_bd.2, hboth, hcase1, hcase2⟩

end SplittingTime

/-! ### 3. Gronwall Parameter Comparison (Lemma `\ref{estimate_finite_dim_parameters}`) -/

section ParameterComparison

private lemma one_sided_lipschitz_cubic {K x y : ℝ} (hK : 0 < K)
    (hx0 : 0 ≤ x) (hy0 : 0 ≤ y) :
    (y - x) * ((K / 2) * y * (1 - y ^ 2) - (K / 2) * x * (1 - x ^ 2)) ≤ (K / 2) * (y - x) ^ 2 := by
  have hident : (y - x) * ((K / 2) * y * (1 - y ^ 2) - (K / 2) * x * (1 - x ^ 2)) =
      (K / 2) * (y - x) ^ 2 * (1 - (x ^ 2 + x * y + y ^ 2)) := by ring
  rw [hident]
  have h1 : 0 ≤ (K / 2) * (y - x) ^ 2 := by positivity
  have hnn : 0 ≤ x ^ 2 + x * y + y ^ 2 := by nlinarith [mul_nonneg hx0 hy0]
  nlinarith [mul_nonneg h1 hnn]

private lemma mul_one_sub_sq_le_two_sqrt_three_div_nine {x : ℝ} (hx0 : 0 ≤ x) :
    x * (1 - x ^ 2) ≤ 2 * Real.sqrt 3 / 9 := by
  set a : ℝ := 1 / Real.sqrt 3
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs3 : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have ha2 : a ^ 2 = 1 / 3 := by dsimp [a]; rw [div_pow, one_pow, hsq3]
  have ha3 : 2 * a ^ 3 = 2 * Real.sqrt 3 / 9 := by
    dsimp [a]; field_simp [hs3.ne']; nlinarith [hsq3]
  have hident : 2 * Real.sqrt 3 / 9 - x * (1 - x ^ 2) = (x - a) ^ 2 * (x + 2 * a) := by
    have : (x - a) ^ 2 * (x + 2 * a) = x ^ 3 - 3 * a ^ 2 * x + 2 * a ^ 3 := by ring
    rw [this, ha2, ha3]; ring
  have hnn : 0 ≤ (x - a) ^ 2 * (x + 2 * a) := mul_nonneg (sq_nonneg _) (by positivity)
  linarith

private lemma error_factor_mono {N : ℕ} (hN : 3 ≤ N) {β βtilde : ℝ}
    (hβ0 : 0 ≤ β) (hβle : β ≤ βtilde) (hβt1 : βtilde < 1) :
    β ^ (N - 2) / (1 - β ^ N) ^ 2 ≤ βtilde ^ (N - 2) / (1 - βtilde ^ N) ^ 2 := by
  have hβt0 : 0 ≤ βtilde := hβ0.trans hβle
  have hden_pos : 0 < (1 - βtilde ^ N) ^ 2 :=
    sq_pos_of_pos (sub_pos.mpr (pow_lt_one₀ hβt0 hβt1 (by omega)))
  have hnum : β ^ (N - 2) ≤ βtilde ^ (N - 2) := pow_le_pow_left₀ hβ0 hβle (N - 2)
  have hden : (1 - βtilde ^ N) ^ 2 ≤ (1 - β ^ N) ^ 2 :=
    pow_le_pow_left₀ (sub_nonneg.mpr (pow_le_one₀ hβt0 hβt1.le))
      (sub_le_sub_left (pow_le_pow_left₀ hβ0 hβle N) 1) 2
  exact div_le_div₀ (pow_nonneg hβt0 _) hnum hden_pos hden

/-- Gronwall comparison estimate for `|β_N(t) - β(t)|` on `[0, T]` with exact exponent
`exp ((K / 2) * t)` via the one-sided Lipschitz bound `H'(x) ≤ K / 2`. -/
theorem estimate_finite_dim_parameters_beta {K : ℝ} (hK : 0 < K) {N : ℕ} (hN : 3 ≤ N)
    {βtilde β₀ : ℝ} (hβt0 : 0 ≤ βtilde) (hβt1 : βtilde < 1)
    (hβ₀0 : 0 ≤ β₀) (hβ₀1 : β₀ < 1)
    {α_N β_N A_N : ℝ → ℝ} (hsol : IsReduced3DSolution K N α_N β_N A_N)
    {T : ℝ} (hT : 0 ≤ T)
    (hbd : ∀ s ∈ Set.Icc 0 T, oaBeta K β₀ s ≤ βtilde ∧ β_N s ≤ βtilde)
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    |β_N t - oaBeta K β₀ t| ≤
      |β_N 0 - β₀| * Real.exp ((K / 2) * t) +
        (4 * Real.sqrt 3 / 9) * (Real.exp ((K / 2) * t) - 1) *
          (βtilde ^ (N - 2) / (1 - βtilde ^ N) ^ 2) := by
  obtain ⟨hβmem, hβd, _, _⟩ := isReduced3DSolution_iff.mp hsol
  set E : ℝ := βtilde ^ (N - 2) / (1 - βtilde ^ N) ^ 2
  have hE_nn : 0 ≤ E := div_nonneg (pow_nonneg hβt0 _) (sq_nonneg _)
  set M : ℝ := (2 * Real.sqrt 3 / 9) * K * E
  have hM_nn : 0 ≤ M := by positivity
  set u : ℝ → ℝ := fun s ↦ β_N s - oaBeta K β₀ s
  set u' : ℝ → ℝ := fun s ↦
    (K / 2) * β_N s * (1 - β_N s ^ 2) * kuramotoBN N (A_N s) (β_N s) -
      (K / 2) * oaBeta K β₀ s * (1 - oaBeta K β₀ s ^ 2)
  have hu_d : ∀ s, HasDerivAt u (u' s) s := fun s ↦
    (hβd s).fun_sub (hasDerivAt_oaBeta K hβ₀0 hβ₀1 s)
  have hu_ineq : ∀ s ∈ Set.Icc 0 T, u s * u' s ≤ (K / 2) * u s ^ 2 + |u s| * M := by
    intro s hs
    have hβs0 : 0 ≤ β_N s := (hβmem s).1
    have hβs1 : β_N s < 1 := (hβmem s).2
    have hoa0 : 0 ≤ oaBeta K β₀ s := oaBeta_nonneg hβ₀0 s
    have hsplit : u s * u' s =
        (β_N s - oaBeta K β₀ s) *
          ((K / 2) * β_N s * (1 - β_N s ^ 2) -
            (K / 2) * oaBeta K β₀ s * (1 - oaBeta K β₀ s ^ 2)) +
        u s * ((K / 2) * β_N s * (1 - β_N s ^ 2) * (kuramotoBN N (A_N s) (β_N s) - 1)) := by
      dsimp [u, u']; ring
    have h1 := one_sided_lipschitz_cubic hK hoa0 hβs0
    have hH_nn : 0 ≤ (K / 2) * β_N s * (1 - β_N s ^ 2) := by
      have : 0 ≤ 1 - β_N s ^ 2 := by nlinarith
      positivity
    have hH_le : (K / 2) * β_N s * (1 - β_N s ^ 2) ≤ K * Real.sqrt 3 / 9 := by
      have h := mul_one_sub_sq_le_two_sqrt_three_div_nine hβs0
      rw [mul_assoc]; nlinarith
    have hBN_err : |kuramotoBN N (A_N s) (β_N s) - 1| ≤ 2 * E := by
      refine (abs_kuramotoBN_sub_one_le hN hβs0 hβs1 (A_N s)).trans ?_
      have hmon := error_factor_mono hN hβs0 (hbd s hs).2 hβt1
      rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_left hmon zero_le_two
    have hrem : u s * ((K / 2) * β_N s * (1 - β_N s ^ 2) *
        (kuramotoBN N (A_N s) (β_N s) - 1)) ≤ |u s| * M := by
      refine (le_abs_self _).trans ?_
      rw [abs_mul, abs_mul, abs_of_nonneg hH_nn]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg (u s))
      calc (K / 2) * β_N s * (1 - β_N s ^ 2) * |kuramotoBN N (A_N s) (β_N s) - 1|
          ≤ (K * Real.sqrt 3 / 9) * (2 * E) :=
            mul_le_mul hH_le hBN_err (abs_nonneg _) (by positivity)
        _ = M := by dsimp [M]; ring
    linarith
  have hstep : ∀ ε : ℝ, 0 < ε →
      |u t| ≤ (|u 0| + ε) * Real.exp ((K / 2) * t) +
        (4 * Real.sqrt 3 / 9) * (Real.exp ((K / 2) * t) - 1) * E := by
    intro ε hε
    let ψ : ℝ → ℝ := fun s ↦
      Real.exp (-(K / 2) * s) * Real.sqrt (u s ^ 2 + ε ^ 2) +
        (2 * M / K) * Real.exp (-(K / 2) * s)
    have hψ_d : ∀ s, HasDerivAt ψ
        (Real.exp (-(K / 2) * s) / Real.sqrt (u s ^ 2 + ε ^ 2) *
          (u s * u' s - (K / 2) * (u s ^ 2 + ε ^ 2) - M * Real.sqrt (u s ^ 2 + ε ^ 2))) s := by
      intro s
      have hrad : 0 < u s ^ 2 + ε ^ 2 := by positivity
      have hsr_pos : 0 < Real.sqrt (u s ^ 2 + ε ^ 2) := Real.sqrt_pos.mpr hrad
      have he := ((hasDerivAt_id s).const_mul (-(K / 2))).exp
      have hsr := ((hu_d s).fun_pow 2 |>.add_const (ε ^ 2)).sqrt hrad.ne'
      have h1 := he.fun_mul hsr
      have h2 := he.const_mul (2 * M / K)
      refine (h1.fun_add h2).congr_deriv ?_
      simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, mul_one, id_eq]
      field_simp [hsr_pos.ne', hK.ne']
      rw [Real.sq_sqrt hrad.le]; ring
    have hanti : AntitoneOn ψ (Set.Icc 0 T) :=
      antitoneOn_of_deriv_nonpos (convex_Icc 0 T)
        (fun s _ ↦ (hψ_d s).continuousAt.continuousWithinAt)
        (fun s _ ↦ (hψ_d s).differentiableAt.differentiableWithinAt)
        fun s hs ↦ by
          rw [(hψ_d s).deriv]
          have hmem : s ∈ Set.Icc 0 T := interior_subset hs
          have habs_le : |u s| ≤ Real.sqrt (u s ^ 2 + ε ^ 2) := by
            rw [← Real.sqrt_sq_eq_abs]
            exact Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg ε))
          have hpar : u s * u' s - (K / 2) * (u s ^ 2 + ε ^ 2) -
              M * Real.sqrt (u s ^ 2 + ε ^ 2) ≤ 0 := by
            have h1 := hu_ineq s hmem
            have h2 : |u s| * M ≤ M * Real.sqrt (u s ^ 2 + ε ^ 2) := by
              rw [mul_comm |u s| M]; exact mul_le_mul_of_nonneg_left habs_le hM_nn
            nlinarith [sq_nonneg ε]
          exact mul_nonpos_of_nonneg_of_nonpos
            (div_nonneg (Real.exp_pos _).le (Real.sqrt_nonneg _)) hpar
    have hψ_le : ψ t ≤ ψ 0 := hanti ⟨le_rfl, hT⟩ ht ht.1
    dsimp [ψ] at hψ_le
    simp only [mul_zero, Real.exp_zero, one_mul, mul_one] at hψ_le
    have hmul := mul_le_mul_of_nonneg_right hψ_le (Real.exp_pos ((K / 2) * t)).le
    have hecancel : Real.exp (-(K / 2) * t) * Real.exp ((K / 2) * t) = 1 := by
      rw [← Real.exp_add, show -(K / 2) * t + (K / 2) * t = 0 by ring, Real.exp_zero]
    have hmul' : Real.sqrt (u t ^ 2 + ε ^ 2) + 2 * M / K ≤
        Real.sqrt (u 0 ^ 2 + ε ^ 2) * Real.exp ((K / 2) * t) +
          (2 * M / K) * Real.exp ((K / 2) * t) := by
      calc Real.sqrt (u t ^ 2 + ε ^ 2) + 2 * M / K
          = (Real.exp (-(K / 2) * t) * Real.sqrt (u t ^ 2 + ε ^ 2) +
              (2 * M / K) * Real.exp (-(K / 2) * t)) * Real.exp ((K / 2) * t) := by
            linear_combination -(Real.sqrt (u t ^ 2 + ε ^ 2) + 2 * M / K) * hecancel
        _ ≤ (Real.sqrt (u 0 ^ 2 + ε ^ 2) + 2 * M / K) * Real.exp ((K / 2) * t) := hmul
        _ = _ := by ring
    have hut : |u t| ≤ Real.sqrt (u t ^ 2 + ε ^ 2) := by
      rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg ε))
    have hu0 : Real.sqrt (u 0 ^ 2 + ε ^ 2) ≤ |u 0| + ε := by
      refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
      nlinarith [sq_abs (u 0), abs_nonneg (u 0)]
    have h2MK : 2 * M / K = (4 * Real.sqrt 3 / 9) * E := by
      dsimp [M]; field_simp [hK.ne']; ring
    have hexp_pos := Real.exp_pos ((K / 2) * t)
    nlinarith [mul_le_mul_of_nonneg_right hu0 hexp_pos.le]
  have hu0_eq : u 0 = β_N 0 - β₀ := by simp [u]
  change |u t| ≤ _
  rw [← hu0_eq]
  refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
  have hε_pos : 0 < δ / Real.exp ((K / 2) * t) := div_pos hδ (Real.exp_pos _)
  have h := hstep (δ / Real.exp ((K / 2) * t)) hε_pos
  have hcancel : (δ / Real.exp ((K / 2) * t)) * Real.exp ((K / 2) * t) = δ :=
    div_mul_cancel₀ δ (Real.exp_pos _).ne'
  linarith

/-- Drift comparison estimate for `|α_N(t) - α₀|` on `[0, T]`. -/
theorem estimate_finite_dim_parameters_alpha {K : ℝ} (hK : 0 < K) {N : ℕ} (hN : 3 ≤ N)
    {βtilde : ℝ} (hβt0 : 0 ≤ βtilde) (hβt1 : βtilde < 1) (α₀ : ℝ)
    {α_N β_N A_N : ℝ → ℝ} (hsol : IsReduced3DSolution K N α_N β_N A_N)
    {T : ℝ} (_hT : 0 ≤ T) (hbd : ∀ s ∈ Set.Icc 0 T, β_N s ≤ βtilde)
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    |α_N t - α₀| ≤ |α_N 0 - α₀| + K * t * (βtilde ^ (N - 2) / (1 - βtilde ^ N) ^ 2) := by
  obtain ⟨hβmem, _, hαd, _⟩ := isReduced3DSolution_iff.mp hsol
  set E : ℝ := βtilde ^ (N - 2) / (1 - βtilde ^ N) ^ 2
  have hE_nn : 0 ≤ E := div_nonneg (pow_nonneg hβt0 _) (sq_nonneg _)
  have hmv := (convex_Icc 0 t).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := α_N) (C := K * E)
    (fun s _ ↦ (hαd s).hasDerivWithinAt)
    (fun s hs ↦ by
      have hsT : s ∈ Set.Icc 0 T := ⟨hs.1, hs.2.trans ht.2⟩
      have hβ0 : 0 ≤ β_N s := (hβmem s).1
      have hβ1 : β_N s < 1 := (hβmem s).2
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (by positivity : 0 < K / 2),
        abs_of_pos (by positivity : 0 < 1 + β_N s ^ 2)]
      have hDN : |kuramotoDN N (A_N s) (β_N s)| ≤ E :=
        (abs_kuramotoDN_le hN hβ0 hβ1 (A_N s)).trans (error_factor_mono hN hβ0 (hbd s hsT) hβt1)
      have hβsq : β_N s ^ 2 ≤ 1 := by nlinarith
      have h1 : (K / 2) * (1 + β_N s ^ 2) ≤ K := by nlinarith
      exact mul_le_mul h1 hDN (abs_nonneg _) hK.le)
    ⟨le_rfl, ht.1⟩ ⟨ht.1, le_rfl⟩
  simp only [Real.norm_eq_abs, sub_zero, abs_of_nonneg ht.1] at hmv
  have htri : |α_N t - α₀| ≤ |α_N t - α_N 0| + |α_N 0 - α₀| := abs_sub_le _ _ _
  linarith

/-- Drift comparison estimate for `|A_N(t) - A₀|` on `[0, T]`. -/
theorem estimate_finite_dim_parameters_A {K : ℝ} (hK : 0 < K) {N : ℕ} (hN : 3 ≤ N)
    {βtilde : ℝ} (hβt0 : 0 ≤ βtilde) (hβt1 : βtilde < 1) (A₀ : ℝ)
    {α_N β_N A_N : ℝ → ℝ} (hsol : IsReduced3DSolution K N α_N β_N A_N)
    {T : ℝ} (_hT : 0 ≤ T) (hbd : ∀ s ∈ Set.Icc 0 T, β_N s ≤ βtilde)
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    |A_N t - A₀| ≤ |A_N 0 - A₀| + (K / 4) * t * (βtilde ^ (N - 2) / (1 - βtilde ^ N) ^ 2) := by
  obtain ⟨hβmem, _, _, hAd⟩ := isReduced3DSolution_iff.mp hsol
  set E : ℝ := βtilde ^ (N - 2) / (1 - βtilde ^ N) ^ 2
  have hE_nn : 0 ≤ E := div_nonneg (pow_nonneg hβt0 _) (sq_nonneg _)
  have hmv := (convex_Icc 0 t).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := A_N) (C := (K / 4) * E)
    (fun s _ ↦ (hAd s).hasDerivWithinAt)
    (fun s hs ↦ by
      have hsT : s ∈ Set.Icc 0 T := ⟨hs.1, hs.2.trans ht.2⟩
      have hβ0 : 0 ≤ β_N s := (hβmem s).1
      have hβ1 : β_N s < 1 := (hβmem s).2
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (by positivity : 0 < K / 4),
        abs_of_nonneg (by nlinarith : 0 ≤ 1 - β_N s ^ 2)]
      have hDN : |kuramotoDN N (A_N s) (β_N s)| ≤ E :=
        (abs_kuramotoDN_le hN hβ0 hβ1 (A_N s)).trans (error_factor_mono hN hβ0 (hbd s hsT) hβt1)
      have h1 : (K / 4) * (1 - β_N s ^ 2) ≤ K / 4 := by nlinarith [sq_nonneg (β_N s)]
      exact mul_le_mul h1 hDN (abs_nonneg _) (by positivity))
    ⟨le_rfl, ht.1⟩ ⟨ht.1, le_rfl⟩
  simp only [Real.norm_eq_abs, sub_zero, abs_of_nonneg ht.1] at hmv
  have htri : |A_N t - A₀| ≤ |A_N t - A_N 0| + |A_N 0 - A₀| := abs_sub_le _ _ _
  linarith

/-- Explicit combined parameter estimate on `[0, τ_N]` from Lemma
`\ref{estimate_finite_dim_parameters}`. -/
theorem estimate_finite_dim_parameters_explicit {K : ℝ} (hK : 0 < K) {N : ℕ} (hN : 3 ≤ N)
    {βtilde β₀ : ℝ} (hβt1 : βtilde < 1) (hβ₀0 : 0 ≤ β₀) (hβ₀lt : β₀ < βtilde)
    (α₀ A₀ : ℝ) {α_N β_N A_N : ℝ → ℝ} (hsol : IsReduced3DSolution K N α_N β_N A_N)
    (hβN0lt : β_N 0 < βtilde) (hpos : 0 < β₀ ∨ 0 < β_N 0)
    {t : ℝ} (ht : t ∈ Set.Icc 0 (splittingTime K β₀ β_N βtilde)) :
    |β_N t - oaBeta K β₀ t| + |α_N t - α₀| + |A_N t - A₀| ≤
      ((5 / 4) * K * splittingTime K β₀ β_N βtilde +
          (4 * Real.sqrt 3 / 9) * (Real.exp ((K / 2) * splittingTime K β₀ β_N βtilde) - 1)) *
        (βtilde ^ (N - 2) / (1 - βtilde ^ N) ^ 2) +
      |β_N 0 - β₀| * Real.exp ((K / 2) * splittingTime K β₀ β_N βtilde) +
      |α_N 0 - α₀| + |A_N 0 - A₀| := by
  have hβt0 : 0 ≤ βtilde := hβ₀0.trans hβ₀lt.le
  have hβ₀1 : β₀ < 1 := hβ₀lt.trans hβt1
  obtain ⟨hτ_pos, hbd, _, _, _⟩ :=
    splittingTime_bounds hK hN hβt1 hβ₀0 hβ₀lt hsol hβN0lt hpos
  set τ := splittingTime K β₀ β_N βtilde
  set E : ℝ := βtilde ^ (N - 2) / (1 - βtilde ^ N) ^ 2
  have hE_nn : 0 ≤ E := div_nonneg (pow_nonneg hβt0 _) (sq_nonneg _)
  have hβ := estimate_finite_dim_parameters_beta hK hN hβt0 hβt1 hβ₀0 hβ₀1 hsol hτ_pos.le hbd ht
  have hα := estimate_finite_dim_parameters_alpha hK hN hβt0 hβt1 α₀ hsol hτ_pos.le
    (fun s hs ↦ (hbd s hs).2) ht
  have hA := estimate_finite_dim_parameters_A hK hN hβt0 hβt1 A₀ hsol hτ_pos.le
    (fun s hs ↦ (hbd s hs).2) ht
  have hexp_mono : Real.exp ((K / 2) * t) ≤ Real.exp ((K / 2) * τ) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2 (by positivity))
  have h1 : |β_N 0 - β₀| * Real.exp ((K / 2) * t) ≤ |β_N 0 - β₀| * Real.exp ((K / 2) * τ) :=
    mul_le_mul_of_nonneg_left hexp_mono (abs_nonneg _)
  have h2 : (4 * Real.sqrt 3 / 9) * (Real.exp ((K / 2) * t) - 1) * E ≤
      (4 * Real.sqrt 3 / 9) * (Real.exp ((K / 2) * τ) - 1) * E :=
    mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (sub_le_sub_right hexp_mono 1) (by positivity)) hE_nn
  have h3 : K * t * E + (K / 4) * t * E ≤ (5 / 4) * K * τ * E := by
    have : K * t * E + (K / 4) * t * E = (5 / 4) * K * t * E := by ring
    rw [this]; exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left ht.2 (by positivity)) hE_nn
  linarith

/-- Lemma `\ref{estimate_finite_dim_parameters}`: existence of an `N`-independent constant
`C(K, βtilde, β₀, βN₀) > 0` controlling `|β_N(t) - β(t)| + |α_N(t) - α₀| + |A_N(t) - A₀|`
uniformly on `[0, τ_N]`. -/
theorem estimate_finite_dim_parameters {K : ℝ} (hK : 0 < K)
    {βtilde β₀ βN₀ : ℝ} (hβt1 : βtilde < 1)
    (hβ₀0 : 0 ≤ β₀) (hβ₀lt : β₀ < βtilde) (hβN0 : 0 ≤ βN₀) (hβN0lt : βN₀ < βtilde)
    (hpos : 0 < β₀ ∨ 0 < βN₀) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {N : ℕ}, 3 ≤ N → ∀ (α₀ A₀ : ℝ) {α_N β_N A_N : ℝ → ℝ},
        IsReduced3DSolution K N α_N β_N A_N → β_N 0 = βN₀ →
        ∀ t ∈ Set.Icc 0 (splittingTime K β₀ β_N βtilde),
          |β_N t - oaBeta K β₀ t| + |α_N t - α₀| + |A_N t - A₀| ≤
            C * (βtilde ^ (N - 2) / (1 - βtilde ^ N) ^ 2) +
              |β_N 0 - β₀| * Real.exp ((K / 2) * splittingTime K β₀ β_N βtilde) +
              |α_N 0 - α₀| + |A_N 0 - A₀| := by
  let T_max : ℝ :=
    if 0 < β₀ then
      if 0 < βN₀ then min (hitTimeLog β₀ βtilde) (3 * hitTimeLog βN₀ βtilde) / K
      else hitTimeLog β₀ βtilde / K
    else (3 / K) * hitTimeLog βN₀ βtilde
  have hT_pos : 0 < T_max := by
    dsimp [T_max]
    split_ifs with h0 hN0
    · exact div_pos (lt_min (hitTimeLog_pos h0 hβ₀lt hβt1)
        (mul_pos (by norm_num) (hitTimeLog_pos hN0 hβN0lt hβt1))) hK
    · exact div_pos (hitTimeLog_pos h0 hβ₀lt hβt1) hK
    · have hN0' : 0 < βN₀ := hpos.resolve_left h0
      exact mul_pos (div_pos (by norm_num) hK) (hitTimeLog_pos hN0' hβN0lt hβt1)
  refine ⟨(5 / 4) * K * T_max + (4 * Real.sqrt 3 / 9) * Real.exp ((K / 2) * T_max),
    by positivity, ?_⟩
  intro N hN α₀ A₀ α_N β_N A_N hsol hβN_eq t ht
  have hβN0lt' : β_N 0 < βtilde := hβN_eq.symm ▸ hβN0lt
  have hpos' : 0 < β₀ ∨ 0 < β_N 0 := hβN_eq.symm ▸ hpos
  obtain ⟨_, _, hboth, hcase1, hcase2⟩ :=
    splittingTime_bounds hK hN hβt1 hβ₀0 hβ₀lt hsol hβN0lt' hpos'
  have hτ_le : splittingTime K β₀ β_N βtilde ≤ T_max := by
    dsimp [T_max]
    split_ifs with h0 hN0
    · rw [← hβN_eq]; exact (hboth h0 (hβN_eq.symm ▸ hN0)).2.2.1
    · have hN0z : β_N 0 = 0 := hβN_eq.trans (le_antisymm (not_lt.mp hN0) hβN0)
      exact (hcase1 h0 hN0z).le
    · have h0z : β₀ = 0 := le_antisymm (not_lt.mp h0) hβ₀0
      have hN0' : 0 < β_N 0 := hβN_eq.symm ▸ (hpos.resolve_left h0)
      rw [h0z, ← hβN_eq]; exact (hcase2 h0z hN0').2
  have hexp := estimate_finite_dim_parameters_explicit hK hN hβt1 hβ₀0 hβ₀lt α₀ A₀ hsol
    hβN0lt' hpos' ht
  have hE_nn : 0 ≤ βtilde ^ (N - 2) / (1 - βtilde ^ N) ^ 2 :=
    div_nonneg (pow_nonneg (hβ₀0.trans hβ₀lt.le) _) (sq_nonneg _)
  have hcoeff : (5 / 4) * K * splittingTime K β₀ β_N βtilde +
      (4 * Real.sqrt 3 / 9) * (Real.exp ((K / 2) * splittingTime K β₀ β_N βtilde) - 1) ≤
      (5 / 4) * K * T_max + (4 * Real.sqrt 3 / 9) * Real.exp ((K / 2) * T_max) := by
    have h1 : (5 / 4) * K * splittingTime K β₀ β_N βtilde ≤ (5 / 4) * K * T_max :=
      mul_le_mul_of_nonneg_left hτ_le (by positivity)
    have h2 : Real.exp ((K / 2) * splittingTime K β₀ β_N βtilde) - 1 ≤
        Real.exp ((K / 2) * T_max) := by
      have := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hτ_le (by positivity : 0 ≤ K / 2))
      linarith
    have h3 : (4 * Real.sqrt 3 / 9) *
        (Real.exp ((K / 2) * splittingTime K β₀ β_N βtilde) - 1) ≤
        (4 * Real.sqrt 3 / 9) * Real.exp ((K / 2) * T_max) :=
      mul_le_mul_of_nonneg_left h2 (by positivity)
    linarith
  have hmul := mul_le_mul_of_nonneg_right hcoeff hE_nn
  linarith

/-- Zero-initial-order-parameter case `β(0) = β_N(0) = 0` of Lemma
`\ref{estimate_finite_dim_parameters}`. -/
theorem estimate_finite_dim_parameters_zero {K : ℝ} {N : ℕ} (hN : 3 ≤ N)
    (α₀ A₀ : ℝ) {α_N β_N A_N : ℝ → ℝ} (hsol : IsReduced3DSolution K N α_N β_N A_N)
    (hβN0 : β_N 0 = 0) (t : ℝ) :
    |β_N t - oaBeta K 0 t| + |α_N t - α₀| + |A_N t - A₀| ≤
      |α_N 0 - α₀| + |A_N 0 - A₀| := by
  obtain ⟨hα, hβ, hA⟩ := reduced3DSolution_eq_const_of_beta_zero hN hsol hβN0
  rw [hβ t, oaBeta_beta_zero, sub_self, abs_zero, zero_add, hα t, hA t]

end ParameterComparison

/-! ### 4. Counterexample to the Paper's Inverted Upper Bound -/

section Counterexample

private lemma kuramotoBN_three_zero {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) :
    kuramotoBN 3 0 β = 1 / (1 + β + β ^ 2) := by
  rw [kuramotoBN_def, kuramotoDenom_def]
  simp only [mul_zero, zero_mul, Real.cos_zero, one_mul, mul_one,
    Nat.reduceMul, Nat.reduceSub, pow_one]
  have h1m : 1 - β ≠ 0 := (sub_pos.mpr hβ1).ne'
  have hquad : 1 + β + β ^ 2 ≠ 0 := by positivity
  have hden : 1 + β ^ 6 + 2 * (-β) ^ 3 = (1 - β) ^ 2 * (1 + β + β ^ 2) ^ 2 := by ring
  rw [hden]
  field_simp [h1m, hquad]; ring

/-- Compiling counterexample refuting the paper's inverted hitting-time upper-bound coefficient
`4 / (3 K)` in Lemma `\ref{estimate_finite_dim_parameters}` (`MFL_CL_connection.tex`): for `K = 1`,
`N = 3`, `β₀ = 1/10`, `β_N(0) = 4/5`, `βtilde = 9/10`, `A_N(0) = 0`, we have
`min (L(1/10, 9/10)) ((4/3) * L(4/5, 9/10)) < τ_3`. -/
theorem counterexample_estimate_finite_dim_parameters_upper :
    ∃ α_N β_N A_N : ℝ → ℝ,
      IsReduced3DSolution 1 3 α_N β_N A_N ∧
      α_N 0 = 0 ∧ β_N 0 = 4 / 5 ∧ A_N 0 = 0 ∧
      min (hitTimeLog (1 / 10) (9 / 10)) ((4 / 3) * hitTimeLog (4 / 5) (9 / 10)) <
        splittingTime 1 (1 / 10) β_N (9 / 10) := by
  obtain ⟨α_N, β_N, A_N, hsol, hα0, hβ0, hA0⟩ :=
    exists_isReduced3DSolution 1 (by omega : 3 ≤ 3) 0
      (⟨by norm_num, by norm_num⟩ : (4 / 5 : ℝ) ∈ Set.Ico 0 1) 0
  refine ⟨α_N, β_N, A_N, hsol, hα0, hβ0, hA0, ?_⟩
  obtain ⟨hβmem, _, _, _⟩ := isReduced3DSolution_iff.mp hsol
  have hA_zero : ∀ t, A_N t = 0 := fun t ↦ by
    have hsin0 : Real.sin (2 * ((3 : ℕ) : ℝ) * A_N 0) = 0 := by simp [hA0]
    exact ((reduced3DSolution_const_of_sin_two_mul_zero (by omega) hsol hsin0 t).1).trans hA0
  have hβ0_pos : 0 < β_N 0 := by linarith
  have hβ0_lt : β_N 0 < 9 / 10 := by linarith
  obtain ⟨t_3, ht_3_pos, ht_3_eq, hβ_sm, _, ht_3_hi⟩ :=
    exists_unique_betaN_hitTime (by norm_num : (0 : ℝ) < 1) (by omega : 3 ≤ 3)
      (by norm_num : (9 / 10 : ℝ) < 1) hsol hβ0_pos hβ0_lt
  set g : ℝ → ℝ := fun s ↦ Real.log (β_N s ^ 2 / (1 - β_N s ^ 2))
  have hg_d : ∀ s, HasDerivAt g (1 * kuramotoBN 3 (A_N s) (β_N s)) s :=
    hasDerivAt_log_beta_sq_div (by norm_num) (by omega) hsol hβ0_pos
  obtain ⟨c, hc_mem, hc⟩ := exists_hasDerivAt_eq_slope g
    (fun s ↦ 1 * kuramotoBN 3 (A_N s) (β_N s)) ht_3_pos
    (fun s _ ↦ (hg_d s).continuousAt.continuousWithinAt)
    (fun s _ ↦ hg_d s)
  have hdiff : g t_3 - g 0 = hitTimeLog (4 / 5) (9 / 10) := by
    dsimp [g]; rw [ht_3_eq, hβ0, ← Real.log_div (by norm_num) (by norm_num), hitTimeLog_def]
    congr 1; norm_num
  rw [one_mul, sub_zero, hdiff] at hc
  have hβc_ge : (4 / 5 : ℝ) ≤ β_N c := hβ0 ▸ hβ_sm.monotone hc_mem.1.le
  have hBN_le : kuramotoBN 3 (A_N c) (β_N c) ≤ 25 / 61 := by
    rw [hA_zero c, kuramotoBN_three_zero (hβmem c).1 (hβmem c).2]
    have hquad : (61 / 25 : ℝ) ≤ 1 + β_N c + β_N c ^ 2 := by nlinarith
    exact (one_div_le_one_div_of_le (by norm_num) hquad).trans_eq (by norm_num)
  have ht_3_ge : (61 / 25 : ℝ) * hitTimeLog (4 / 5) (9 / 10) ≤ t_3 := by
    have hL_eq : hitTimeLog (4 / 5) (9 / 10) = kuramotoBN 3 (A_N c) (β_N c) * t_3 := by
      have := (eq_div_iff ht_3_pos.ne').mp hc; linarith
    rw [hL_eq]; nlinarith
  have hL_pos : 0 < hitTimeLog (4 / 5) (9 / 10) :=
    hitTimeLog_pos (by norm_num) (by norm_num) (by norm_num)
  have ht_3_lt_oa : t_3 < hitTimeLog (1 / 10) (9 / 10) := by
    have h3L_lt : 3 * hitTimeLog (4 / 5) (9 / 10) < hitTimeLog (1 / 10) (9 / 10) := by
      rw [hitTimeLog_def, hitTimeLog_def,
        show (3 : ℝ) * Real.log (((9 / 10 : ℝ) ^ 2 * (1 - (4 / 5) ^ 2)) /
            ((4 / 5) ^ 2 * (1 - (9 / 10) ^ 2))) =
          Real.log ((((9 / 10 : ℝ) ^ 2 * (1 - (4 / 5) ^ 2)) /
            ((4 / 5) ^ 2 * (1 - (9 / 10) ^ 2))) ^ (3 : ℕ)) by
          rw [Real.log_pow]; norm_num]
      exact Real.log_lt_log (by norm_num) (by norm_num)
    have hhi' : t_3 ≤ 3 * hitTimeLog (4 / 5) (9 / 10) := by
      simpa [hβ0] using ht_3_hi
    exact hhi'.trans_lt h3L_lt
  have hτ_eq : splittingTime 1 (1 / 10) β_N (9 / 10) = t_3 := by
    rw [splittingTime_eq_min (by norm_num) (by omega) (by norm_num) (by norm_num) (by norm_num)
      hsol hβ0_pos hβ0_lt ht_3_eq, div_one, min_eq_right ht_3_lt_oa.le]
  rw [hτ_eq]
  exact (min_le_right _ _).trans_lt (by linarith)

end Counterexample

end Papers.arxiv_2608_24453
