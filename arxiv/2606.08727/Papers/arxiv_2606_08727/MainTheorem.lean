module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dennis Elbrächter, Philipp Petersen,
   "Compositional Approximation Can Strictly Outperform Superpositional Approximation",
   arXiv:2606.08727, https://arxiv.org/abs/2606.08727. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2606_08727.CombinatorialSpoon
public import Papers.arxiv_2606_08727.Defs
public import Papers.arxiv_2606_08727.ReachBound

import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Positivity

/-!
# Central Riesz Approximation Rate Upper Bound for SPOONs

Formalizes `thm:main` (Theorem 3.3 / `\label{thm:main}`) of Elbrächter and Petersen
(arXiv:2606.08727): any function class `C ⊆ H` containing a `(μ, ν)`-SPOON `V` (`μ, ν > 0`)
has Riesz approximation rate at most `1 / 2 + μ / ν`.

## Main declarations

- `Papers.arxiv_2606_08727.rieszApproxRate_le_of_isSpoon`: if `V` is a `(μ, ν)`-SPOON with
  `spoonUnion V ⊆ C`, then `rieszApproxRate C ≤ ((1 / 2 + μ / ν : ℝ) : EReal)`.

## Source correspondence

- `arxiv_version.tex`:
  - `\label{thm:main}`: `rieszApproxRate_le_of_isSpoon`.

## Formalization Notes

None in this module. (Minor proof-text typos in `arxiv_version.tex`, such as the inequality
direction for `c_S m^(-ν)` in the proof of `thm:main` and the triangle-inequality expression
for `‖A_M(v) - A_M(w)‖`, do not affect the statement of `thm:main`; the exact geometric
inequalities are proved directly.)
-/

@[expose] public section

noncomputable section

open Filter Set
open scoped Finset RealInnerProductSpace

namespace Papers.arxiv_2606_08727

section AsymptoticHelpers

/-- For any `s > 0`, `C₀`, and exponent `p : ℕ`, we eventually have
`C₀ * (M : ℝ) ^ p < (2 : ℝ) ^ ((M : ℝ) ^ s)` as `M → ∞`. -/
private lemma eventually_mul_pow_lt_two_rpow {s C₀ : ℝ} (hs : 0 < s) (p : ℕ) :
    ∀ᶠ M : ℕ in Filter.atTop, C₀ * (M : ℝ) ^ p < (2 : ℝ) ^ ((M : ℝ) ^ s) := by
  let k : ℕ := Nat.ceil ((p + 1 : ℝ) / s)
  have hk_ge : (p + 1 : ℝ) / s ≤ (k : ℝ) := Nat.le_ceil _
  have hks : (p + 1 : ℝ) ≤ (k : ℝ) * s := (div_le_iff₀ hs).mp hk_ge
  have hm_top : Filter.Tendsto (fun M : ℕ ↦ (M : ℝ) ^ s) Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop hs).comp tendsto_natCast_atTop_atTop
  have h2_tendsto :
      Filter.Tendsto (fun x : ℝ ↦ x ^ (k + 1) / (2 : ℝ) ^ x) Filter.atTop (nhds 0) := by
    have hlog : 0 < Real.log 2 := Real.log_pos one_lt_two
    have hexp := Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero (k + 1)
    have hscale :
        Filter.Tendsto (fun x : ℝ ↦ (Real.log 2 * x) ^ (k + 1) * Real.exp (-(Real.log 2 * x)))
          Filter.atTop (nhds 0) := hexp.comp (tendsto_id.const_mul_atTop hlog)
    have hconst : Filter.Tendsto
        (fun x : ℝ ↦ ((Real.log 2) ^ (k + 1))⁻¹ *
          ((Real.log 2 * x) ^ (k + 1) * Real.exp (-(Real.log 2 * x))))
        Filter.atTop (nhds (((Real.log 2) ^ (k + 1))⁻¹ * 0)) := hscale.const_mul _
    rw [mul_zero] at hconst
    refine hconst.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with x _
    rw [mul_pow, ← mul_assoc, inv_mul_cancel_left₀ (pow_ne_zero _ hlog.ne')]
    rw [Real.rpow_def_of_pos two_pos, mul_comm (Real.log 2) x, div_eq_mul_inv, ← Real.exp_neg]
  have hdiv_tendsto :
      Filter.Tendsto (fun M : ℕ ↦ ((M : ℝ) ^ s) ^ (k + 1) / (2 : ℝ) ^ ((M : ℝ) ^ s))
        Filter.atTop (nhds 0) := h2_tendsto.comp hm_top
  have hC_pos : 0 < max 1 C₀ := lt_of_lt_of_le zero_lt_one (le_max_left 1 C₀)
  have hev_small : ∀ᶠ M : ℕ in Filter.atTop,
      ((M : ℝ) ^ s) ^ (k + 1) / (2 : ℝ) ^ ((M : ℝ) ^ s) < (max 1 C₀)⁻¹ :=
    hdiv_tendsto.eventually (Iio_mem_nhds (inv_pos.mpr hC_pos))
  filter_upwards [hev_small, Filter.eventually_ge_atTop (1 : ℕ)] with M hM hM1
  have hM_ge1 : (1 : ℝ) ≤ (M : ℝ) := Nat.one_le_cast.mpr hM1
  have hM_pos : (0 : ℝ) < (M : ℝ) := zero_lt_one.trans_le hM_ge1
  have h2_pos : (0 : ℝ) < (2 : ℝ) ^ ((M : ℝ) ^ s) := Real.rpow_pos_of_pos two_pos _
  have hbound : max 1 C₀ * ((M : ℝ) ^ s) ^ (k + 1) < (2 : ℝ) ^ ((M : ℝ) ^ s) := by
    rw [div_lt_iff₀ h2_pos] at hM
    have hmul := mul_lt_mul_of_pos_left hM hC_pos
    rwa [mul_inv_cancel_left₀ hC_pos.ne'] at hmul
  have hp_le_ks : (p : ℝ) ≤ (k + 1 : ℕ) * s := by
    have hk1 : (k : ℝ) ≤ (k + 1 : ℕ) := by push_cast; linarith
    calc
      (p : ℝ) ≤ (p + 1 : ℝ) := by linarith
      _ ≤ (k : ℝ) * s := hks
      _ ≤ ((k + 1 : ℕ) : ℝ) * s := mul_le_mul_of_nonneg_right hk1 hs.le
  have hMp_le : (M : ℝ) ^ p ≤ ((M : ℝ) ^ s) ^ (k + 1) := by
    calc
      (M : ℝ) ^ p = (M : ℝ) ^ (p : ℝ) := (Real.rpow_natCast _ _).symm
      _ ≤ (M : ℝ) ^ (((k + 1 : ℕ) : ℝ) * s) :=
            Real.rpow_le_rpow_of_exponent_le hM_ge1 hp_le_ks
      _ = ((M : ℝ) ^ s) ^ ((k + 1 : ℕ) : ℝ) := by
            rw [mul_comm, Real.rpow_mul hM_pos.le]
      _ = ((M : ℝ) ^ s) ^ (k + 1) := Real.rpow_natCast _ _
  have hC0Mp : C₀ * (M : ℝ) ^ p ≤ max 1 C₀ * ((M : ℝ) ^ s) ^ (k + 1) :=
    mul_le_mul (le_max_right 1 C₀) hMp_le (pow_nonneg hM_pos.le p) hC_pos.le
  exact hC0Mp.trans_lt hbound

/-- For `a < b`, `A > 0`, and `C`, we eventually have `C * (M : ℝ) ^ (-b) ≤ (A * M) ^ (-a)`. -/
private lemma eventually_mul_rpow_neg_le_mul_rpow_neg {a b A C : ℝ} (hab : a < b) (hA : 0 < A) :
    ∀ᶠ M : ℕ in Filter.atTop, C * (M : ℝ) ^ (-b) ≤ (A * (M : ℝ)) ^ (-a) := by
  have hba : 0 < b - a := sub_pos.mpr hab
  have hlim : Filter.Tendsto (fun M : ℕ ↦ (C * A ^ a) * (M : ℝ) ^ (-(b - a)))
      Filter.atTop (nhds 0) := by
    have h0 := (tendsto_rpow_neg_atTop hba).comp tendsto_natCast_atTop_atTop
    simpa [Function.comp_def] using h0.const_mul (C * A ^ a)
  filter_upwards [hlim.eventually (Iic_mem_nhds one_pos),
    Filter.eventually_ge_atTop (1 : ℕ)] with M hM hM1
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM1
  have hMa_pos : 0 < (M : ℝ) ^ (-a) := Real.rpow_pos_of_pos hM_pos (-a)
  have hAM : (A * (M : ℝ)) ^ (-a) = A ^ (-a) * (M : ℝ) ^ (-a) :=
    Real.mul_rpow hA.le hM_pos.le
  rw [hAM]
  have hC_step : C * A ^ a * (M : ℝ) ^ (-b) ≤ (M : ℝ) ^ (-a) := by
    have heq : (M : ℝ) ^ (-b) = (M : ℝ) ^ (-(b - a)) * (M : ℝ) ^ (-a) := by
      rw [← Real.rpow_add hM_pos]; ring_nf
    rw [heq]
    calc
      C * A ^ a * ((M : ℝ) ^ (-(b - a)) * (M : ℝ) ^ (-a))
          = (C * A ^ a * (M : ℝ) ^ (-(b - a))) * (M : ℝ) ^ (-a) := by ring
      _ ≤ 1 * (M : ℝ) ^ (-a) := mul_le_mul_of_nonneg_right hM hMa_pos.le
      _ = (M : ℝ) ^ (-a) := one_mul _
  have hdiv := mul_le_mul_of_nonneg_right hC_step (Real.rpow_pos_of_pos hA (-a)).le
  have hcancel : A ^ a * A ^ (-a) = 1 := by
    rw [← Real.rpow_add hA, add_neg_cancel, Real.rpow_zero]
  calc
    C * (M : ℝ) ^ (-b) = C * (M : ℝ) ^ (-b) * (A ^ a * A ^ (-a)) := by rw [hcancel, mul_one]
    _ = (C * A ^ a * (M : ℝ) ^ (-b)) * A ^ (-a) := by ring
    _ ≤ (M : ℝ) ^ (-a) * A ^ (-a) := hdiv
    _ = A ^ (-a) * (M : ℝ) ^ (-a) := mul_comm _ _

/-- For `a < b` and `C`, we eventually have `C * (M : ℝ) ^ (-b) ≤ (M : ℝ) ^ (-a)`. -/
private lemma eventually_mul_rpow_neg_le_rpow_neg {a b C : ℝ} (hab : a < b) :
    ∀ᶠ M : ℕ in Filter.atTop, C * (M : ℝ) ^ (-b) ≤ (M : ℝ) ^ (-a) := by
  simpa using eventually_mul_rpow_neg_le_mul_rpow_neg hab zero_lt_one (C := C)

/-- For `A > 0` and `B`, we eventually have `B ≤ A * (M : ℝ)`. -/
private lemma eventually_le_const_mul_nat {A : ℝ} (hA : 0 < A) (B : ℝ) :
    ∀ᶠ M : ℕ in Filter.atTop, B ≤ A * (M : ℝ) :=
  (Filter.Tendsto.const_mul_atTop hA tendsto_natCast_atTop_atTop).eventually
    (Filter.eventually_ge_atTop B)

/-- Eventually `π.eval M ≤ M ^ (π.natDegree + 1)` for `π ∈ \cP_+`. -/
private lemma eventually_nonnegPoly_le_pow {π : Polynomial ℝ} (hπ : IsNonnegPoly π) :
    ∀ᶠ M : ℕ in Filter.atTop, π.eval (M : ℝ) ≤ ((M ^ (π.natDegree + 1) : ℕ) : ℝ) := by
  filter_upwards [eventually_le_const_mul_nat zero_lt_one (2 * (π.eval 1 + 1)),
    Filter.eventually_ge_atTop (1 : ℕ)] with M hM hM1
  have hM_ge1 : (1 : ℝ) ≤ (M : ℝ) := Nat.one_le_cast.mpr hM1
  have hM_pos : (0 : ℝ) < (M : ℝ) := zero_lt_one.trans_le hM_ge1
  have hπ1 : 0 ≤ π.eval 1 := IsNonnegPoly.eval_nonneg hπ zero_le_one
  have hle := IsNonnegPoly.eval_le_const_mul hπ hM_pos.le
  have hpow_le : 1 + (M : ℝ) ^ π.natDegree ≤ 2 * (M : ℝ) ^ π.natDegree := by
    have h1_le : 1 ≤ (M : ℝ) ^ π.natDegree := one_le_pow₀ hM_ge1
    linarith
  have hmul : π.eval 1 * (1 + (M : ℝ) ^ π.natDegree) ≤ (M : ℝ) * (M : ℝ) ^ π.natDegree := by
    calc
      π.eval 1 * (1 + (M : ℝ) ^ π.natDegree)
          ≤ π.eval 1 * (2 * (M : ℝ) ^ π.natDegree) := mul_le_mul_of_nonneg_left hpow_le hπ1
      _ = (2 * π.eval 1) * (M : ℝ) ^ π.natDegree := by ring
      _ ≤ (M : ℝ) * (M : ℝ) ^ π.natDegree :=
            mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg hM_pos.le _)
  have htau : (M : ℝ) * (M : ℝ) ^ π.natDegree = ((M ^ (π.natDegree + 1) : ℕ) : ℝ) := by
    push_cast
    simp [pow_succ']
  exact hle.trans (hmul.trans_eq htau)

end AsymptoticHelpers

section StepLemmas

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private lemma spanProj_hasOrth (D : ℕ → H) (I : Finset ℕ) :
    (Submodule.span ℝ (D '' (I : Set ℕ))).HasOrthogonalProjection := by
  have : FiniteDimensional ℝ (Submodule.span ℝ (D '' (I : Set ℕ))) :=
    FiniteDimensional.span_of_finite ℝ ((Finset.finite_toSet I).image D)
  have : CompleteSpace (Submodule.span ℝ (D '' (I : Set ℕ))) := FiniteDimensional.completeSpace ℝ _
  exact .ofCompleteSpace _

/-- Orthogonal projection of `v` onto the finite-dimensional span of `D '' I`. -/
private noncomputable def spanProj (D : ℕ → H) (I : Finset ℕ) (v : H) : H :=
  have := spanProj_hasOrth D I
  (Submodule.span ℝ (D '' (I : Set ℕ))).starProjection v

private lemma spanProj_mem (D : ℕ → H) (I : Finset ℕ) (v : H) :
    spanProj D I v ∈ Submodule.span ℝ (D '' (I : Set ℕ)) := by
  have := spanProj_hasOrth D I
  exact (Submodule.span ℝ (D '' (I : Set ℕ))).starProjection_apply_mem v

private lemma norm_sub_spanProj_le (D : ℕ → H) (I : Finset ℕ) (v u : H)
    (hu : u ∈ Submodule.span ℝ (D '' (I : Set ℕ))) :
    ‖v - spanProj D I v‖ ≤ ‖v - u‖ := by
  have := spanProj_hasOrth D I
  let U : Submodule ℝ H := Submodule.span ℝ (D '' (I : Set ℕ))
  have hd : ‖v - U.starProjection v‖ = Metric.infDist v (U : Set H) := by
    rw [← dist_eq_norm]
    exact U.dist_starProjection_eq_infDist v
  change ‖v - U.starProjection v‖ ≤ ‖v - u‖
  rw [hd, ← dist_eq_norm]
  exact Metric.infDist_le_dist_of_mem hu

/-- Pairwise almost-orthogonality estimate (`eq:vw_bound`) for two points `v, w` whose
approximation residuals satisfy the `P`/`Q` off-cap bounds. -/
private lemma normalized_approx_inner_le
    {cS μ ν σ η r C₁ C₂ : ℝ} {M m : ℕ}
    (hM_ge1 : (1 : ℝ) ≤ (M : ℝ)) (hM_real_pos : (0 : ℝ) < (M : ℝ)) (hm_pos : (0 : ℝ) < (m : ℝ))
    (hcS_pos : 0 < cS) (hμ_pos : 0 < μ) (hν_pos : 0 < ν)
    (hC₂_def : C₂ = (4 : ℝ) ^ (μ + 1) * (cS + C₁ ^ 2 + 8 * C₁))
    (hη1 : η ≤ σ * ν) (hη2 : η ≤ 2 * (r - σ * μ)) (hη3 : η ≤ r + 1 / 2 - σ * μ)
    (hm_gt_Mσ : (M : ℝ) ^ σ < (m : ℝ))
    {v w Av Aw Rv Rw : H} (hAv_eq : Av = v - Rv) (hAw_eq : Aw = w - Rw)
    (hv_norm : ‖v‖ = (m : ℝ) ^ (-μ)) (hw_norm : ‖w‖ = (m : ℝ) ^ (-μ))
    (hvw_orth : |⟪(‖v‖)⁻¹ • v, (‖w‖)⁻¹ • w⟫| ≤ cS * (m : ℝ) ^ (-ν))
    (hRv : ‖Rv‖ ≤ C₁ * (M : ℝ) ^ (-r)) (hRw : ‖Rw‖ ≤ C₁ * (M : ℝ) ^ (-r))
    (hAv_ge : (2 : ℝ) ^ (-(μ + 1)) * (M : ℝ) ^ (-(σ * μ)) ≤ ‖Av‖)
    (hAw_ge : (2 : ℝ) ^ (-(μ + 1)) * (M : ℝ) ^ (-(σ * μ)) ≤ ‖Aw‖)
    (hRv_w : |⟪Rv, w⟫| ≤ 4 * (M : ℝ) ^ (-(1 / 2 : ℝ)) * ‖Rv‖ * ‖w‖)
    (hRw_v : |⟪Rw, v⟫| ≤ 4 * (M : ℝ) ^ (-(1 / 2 : ℝ)) * ‖Rw‖ * ‖v‖) :
    |⟪(‖Av‖)⁻¹ • Av, (‖Aw‖)⁻¹ • Aw⟫| ≤ C₂ * (M : ℝ) ^ (-η) := by
  have hAv_pos : 0 < ‖Av‖ := lt_of_lt_of_le (by positivity) hAv_ge
  have hAw_pos : 0 < ‖Aw‖ := lt_of_lt_of_le (by positivity) hAw_ge
  have hC₁_nonneg : 0 ≤ C₁ := by
    have h0 : 0 ≤ C₁ * (M : ℝ) ^ (-r) := (norm_nonneg Rv).trans hRv
    exact nonneg_of_mul_nonneg_left h0 (Real.rpow_pos_of_pos hM_real_pos (-r))
  have hm_inv_mu_le : (m : ℝ) ^ (-μ) ≤ (M : ℝ) ^ (-(σ * μ)) := by
    have h1 := Real.rpow_le_rpow_of_nonpos (by positivity) hm_gt_Mσ.le (neg_nonpos.mpr hμ_pos.le)
    rw [← Real.rpow_mul hM_real_pos.le] at h1
    simpa [mul_neg] using h1
  have hm_inv_nu_le : (m : ℝ) ^ (-ν) ≤ (M : ℝ) ^ (-(σ * ν)) := by
    have h1 := Real.rpow_le_rpow_of_nonpos (by positivity) hm_gt_Mσ.le (neg_nonpos.mpr hν_pos.le)
    rw [← Real.rpow_mul hM_real_pos.le] at h1
    simpa [mul_neg] using h1
  have hv_norm_le : ‖v‖ ≤ (M : ℝ) ^ (-(σ * μ)) := by rw [hv_norm]; exact hm_inv_mu_le
  have hw_norm_le : ‖w‖ ≤ (M : ℝ) ^ (-(σ * μ)) := by rw [hw_norm]; exact hm_inv_mu_le
  have h_vw_inner : |⟪v, w⟫| ≤ cS * (M : ℝ) ^ (-(σ * ν + 2 * (σ * μ))) := by
    have hrew : ⟪(‖v‖)⁻¹ • v, (‖w‖)⁻¹ • w⟫ = (‖v‖ * ‖w‖)⁻¹ * ⟪v, w⟫ := by
      rw [inner_smul_left, inner_smul_right, starRingEnd_apply, star_trivial, mul_inv]; ring
    have hv_n_pos : 0 < ‖v‖ := by rw [hv_norm]; exact Real.rpow_pos_of_pos hm_pos _
    have hw_n_pos : 0 < ‖w‖ := by rw [hw_norm]; exact Real.rpow_pos_of_pos hm_pos _
    have h1 := hvw_orth
    rw [hrew, abs_mul, abs_of_pos (inv_pos.mpr (mul_pos hv_n_pos hw_n_pos)),
      inv_mul_le_iff₀ (mul_pos hv_n_pos hw_n_pos), mul_comm (‖v‖ * ‖w‖)] at h1
    have hprod : ‖v‖ * ‖w‖ ≤ (M : ℝ) ^ (-(2 * (σ * μ))) := by
      calc
        ‖v‖ * ‖w‖ ≤ (M : ℝ) ^ (-(σ * μ)) * (M : ℝ) ^ (-(σ * μ)) :=
              mul_le_mul hv_norm_le hw_norm_le (norm_nonneg w) (by positivity)
        _ = (M : ℝ) ^ (-(2 * (σ * μ))) := by
              rw [← Real.rpow_add hM_real_pos]; congr 1; ring
    calc
      |⟪v, w⟫| ≤ cS * (m : ℝ) ^ (-ν) * (‖v‖ * ‖w‖) := h1
      _ ≤ cS * (M : ℝ) ^ (-(σ * ν)) * (M : ℝ) ^ (-(2 * (σ * μ))) := by gcongr
      _ = cS * (M : ℝ) ^ (-(σ * ν + 2 * (σ * μ))) := by
            rw [mul_assoc, ← Real.rpow_add hM_real_pos]; congr 2; ring
  have h_RR_inner : |⟪Rv, Rw⟫| ≤ C₁ ^ 2 * (M : ℝ) ^ (-2 * r) := by
    calc
      |⟪Rv, Rw⟫| ≤ ‖Rv‖ * ‖Rw‖ := abs_real_inner_le_norm _ _
      _ ≤ (C₁ * (M : ℝ) ^ (-r)) * (C₁ * (M : ℝ) ^ (-r)) :=
            mul_le_mul hRv hRw (norm_nonneg _) (mul_nonneg hC₁_nonneg (by positivity))
      _ = C₁ ^ 2 * (M : ℝ) ^ (-2 * r) := by
            have hr2 : (M : ℝ) ^ (-r) * (M : ℝ) ^ (-r) = (M : ℝ) ^ (-2 * r) := by
              rw [← Real.rpow_add hM_real_pos]; congr 1; ring
            nlinarith [hr2]
  have h_Rvw_inner : |⟪Rv, w⟫| ≤ 4 * C₁ * (M : ℝ) ^ (-(r + 1 / 2 + σ * μ)) := by
    calc
      |⟪Rv, w⟫| ≤ 4 * (M : ℝ) ^ (-(1 / 2 : ℝ)) * ‖Rv‖ * ‖w‖ := hRv_w
      _ ≤ 4 * (M : ℝ) ^ (-(1 / 2 : ℝ)) * (C₁ * (M : ℝ) ^ (-r)) * (M : ℝ) ^ (-(σ * μ)) := by
            gcongr
      _ = 4 * C₁ * ((M : ℝ) ^ (-r) * (M : ℝ) ^ (-(1 / 2 : ℝ)) * (M : ℝ) ^ (-(σ * μ))) := by ring
      _ = 4 * C₁ * (M : ℝ) ^ (-(r + 1 / 2 + σ * μ)) := by
            rw [← Real.rpow_add hM_real_pos, ← Real.rpow_add hM_real_pos]; congr 2; ring
  have h_Rwv_inner : |⟪Rw, v⟫| ≤ 4 * C₁ * (M : ℝ) ^ (-(r + 1 / 2 + σ * μ)) := by
    calc
      |⟪Rw, v⟫| ≤ 4 * (M : ℝ) ^ (-(1 / 2 : ℝ)) * ‖Rw‖ * ‖v‖ := hRw_v
      _ ≤ 4 * (M : ℝ) ^ (-(1 / 2 : ℝ)) * (C₁ * (M : ℝ) ^ (-r)) * (M : ℝ) ^ (-(σ * μ)) := by
            gcongr
      _ = 4 * C₁ * ((M : ℝ) ^ (-r) * (M : ℝ) ^ (-(1 / 2 : ℝ)) * (M : ℝ) ^ (-(σ * μ))) := by ring
      _ = 4 * C₁ * (M : ℝ) ^ (-(r + 1 / 2 + σ * μ)) := by
            rw [← Real.rpow_add hM_real_pos, ← Real.rpow_add hM_real_pos]; congr 2; ring
  have h_Avw_id : ⟪Av, Aw⟫ = ⟪v, w⟫ + ⟪Rv, Rw⟫ - ⟪Rv, w⟫ - ⟪Rw, v⟫ := by
    conv_lhs => rw [hAv_eq, hAw_eq]
    rw [inner_sub_left, inner_sub_right, inner_sub_right, real_inner_comm v Rw]
    ring
  have h_Avw_abs : |⟪Av, Aw⟫| ≤ |⟪v, w⟫| + |⟪Rv, Rw⟫| + |⟪Rv, w⟫| + |⟪Rw, v⟫| := by
    rw [h_Avw_id]
    have h1 := abs_sub (⟪v, w⟫ + ⟪Rv, Rw⟫ - ⟪Rv, w⟫) (⟪Rw, v⟫)
    have h2 := abs_sub (⟪v, w⟫ + ⟪Rv, Rw⟫) (⟪Rv, w⟫)
    have h3 := abs_add_le (⟪v, w⟫) (⟪Rv, Rw⟫)
    linarith
  have hdenom : (4 : ℝ) ^ (-(μ + 1)) * (M : ℝ) ^ (-(2 * (σ * μ))) ≤ ‖Av‖ * ‖Aw‖ := by
    have h1 := mul_le_mul hAv_ge hAw_ge (by positivity) (by positivity)
    have h4eq : (2 : ℝ) ^ (-(μ + 1)) * (2 : ℝ) ^ (-(μ + 1)) = (4 : ℝ) ^ (-(μ + 1)) := by
      rw [← Real.mul_rpow (by positivity) (by positivity)]; norm_num
    have hMeq : (M : ℝ) ^ (-(σ * μ)) * (M : ℝ) ^ (-(σ * μ)) = (M : ℝ) ^ (-(2 * (σ * μ))) := by
      rw [← Real.rpow_add hM_real_pos]; congr 1; ring
    calc
      (4 : ℝ) ^ (-(μ + 1)) * (M : ℝ) ^ (-(2 * (σ * μ)))
          = ((2 : ℝ) ^ (-(μ + 1)) * (M : ℝ) ^ (-(σ * μ))) *
              ((2 : ℝ) ^ (-(μ + 1)) * (M : ℝ) ^ (-(σ * μ))) := by
            rw [← h4eq, ← hMeq]; ring
      _ ≤ ‖Av‖ * ‖Aw‖ := h1
  have hinv_denom : (‖Av‖ * ‖Aw‖)⁻¹ ≤ (4 : ℝ) ^ (μ + 1) * (M : ℝ) ^ (2 * (σ * μ)) := by
    have h4pos : (0 : ℝ) < (4 : ℝ) ^ (-(μ + 1)) * (M : ℝ) ^ (-(2 * (σ * μ))) := by positivity
    have hinv := inv_anti₀ h4pos hdenom
    have hrew : ((4 : ℝ) ^ (-(μ + 1)) * (M : ℝ) ^ (-(2 * (σ * μ))))⁻¹ =
        (4 : ℝ) ^ (μ + 1) * (M : ℝ) ^ (2 * (σ * μ)) := by
      rw [mul_inv, ← Real.rpow_neg (by norm_num), ← Real.rpow_neg hM_real_pos.le, neg_neg, neg_neg]
    rwa [hrew] at hinv
  have hunit_rew : |⟪(‖Av‖)⁻¹ • Av, (‖Aw‖)⁻¹ • Aw⟫| = (‖Av‖ * ‖Aw‖)⁻¹ * |⟪Av, Aw⟫| := by
    rw [inner_smul_left, inner_smul_right, starRingEnd_apply, star_trivial, abs_mul, abs_mul,
      abs_of_pos (inv_pos.mpr hAv_pos), abs_of_pos (inv_pos.mpr hAw_pos)]
    ring
  rw [hunit_rew]
  have hterm1 : (M : ℝ) ^ (2 * (σ * μ)) * (M : ℝ) ^ (-(σ * ν + 2 * (σ * μ))) ≤ (M : ℝ) ^ (-η) := by
    rw [← Real.rpow_add hM_real_pos]
    exact Real.rpow_le_rpow_of_exponent_le hM_ge1 (by linarith)
  have hterm2 : (M : ℝ) ^ (2 * (σ * μ)) * (M : ℝ) ^ (-2 * r) ≤ (M : ℝ) ^ (-η) := by
    rw [← Real.rpow_add hM_real_pos]
    exact Real.rpow_le_rpow_of_exponent_le hM_ge1 (by linarith)
  have hterm3 : (M : ℝ) ^ (2 * (σ * μ)) * (M : ℝ) ^ (-(r + 1 / 2 + σ * μ)) ≤ (M : ℝ) ^ (-η) := by
    rw [← Real.rpow_add hM_real_pos]
    exact Real.rpow_le_rpow_of_exponent_le hM_ge1 (by linarith)
  calc
    (‖Av‖ * ‖Aw‖)⁻¹ * |⟪Av, Aw⟫|
        ≤ ((4 : ℝ) ^ (μ + 1) * (M : ℝ) ^ (2 * (σ * μ))) *
            (cS * (M : ℝ) ^ (-(σ * ν + 2 * (σ * μ))) + C₁ ^ 2 * (M : ℝ) ^ (-2 * r) +
              8 * C₁ * (M : ℝ) ^ (-(r + 1 / 2 + σ * μ))) := by
            refine mul_le_mul hinv_denom ?_ (abs_nonneg _) (by positivity)
            linarith
    _ = (4 : ℝ) ^ (μ + 1) *
          (cS * ((M : ℝ) ^ (2 * (σ * μ)) * (M : ℝ) ^ (-(σ * ν + 2 * (σ * μ)))) +
            C₁ ^ 2 * ((M : ℝ) ^ (2 * (σ * μ)) * (M : ℝ) ^ (-2 * r)) +
            8 * C₁ * ((M : ℝ) ^ (2 * (σ * μ)) * (M : ℝ) ^ (-(r + 1 / 2 + σ * μ)))) := by ring
    _ ≤ (4 : ℝ) ^ (μ + 1) * (cS * (M : ℝ) ^ (-η) + C₁ ^ 2 * (M : ℝ) ^ (-η) +
            8 * C₁ * (M : ℝ) ^ (-η)) := by gcongr
    _ = C₂ * (M : ℝ) ^ (-η) := by rw [hC₂_def]; ring

/-- Single-`M` finite combinatorial and geometric step of `thm:main`: given the finite set
`Vm ⊆ V m` and the asymptotic estimates at a fixed `M`, deduce the polynomial upper bound
`(Vm.card : ℝ) ≤ 6 * ((K_T : ℝ) + 1) * (M : ℝ) ^ (τ + 3)`. -/
private lemma spoon_fixed_M_card_le
    {c cS μ ν σ η θ θ₁ r C₁ C₂ : ℝ}
    {M m τ K_T : ℕ} (hM2 : 2 ≤ M) (hc_pos : 0 < c) (hcS_pos : 0 < cS) (hμ_pos : 0 < μ)
    (hν_pos : 0 < ν) (hσ_pos : 0 < σ) (hθ_gt1 : 1 < θ) (hθ₁_gt1 : 1 < θ₁)
    (hKT_gt : 16 / c < (K_T : ℝ))
    (hC₂_def : C₂ = (4 : ℝ) ^ (μ + 1) * (cS + C₁ ^ 2 + 8 * C₁))
    (hη1 : η ≤ σ * ν) (hη2 : η ≤ 2 * (r - σ * μ)) (hη3 : η ≤ r + 1 / 2 - σ * μ)
    (hM_T1 : (4 : ℝ) ^ (1 / (θ₁ - 1)) ≤ (M : ℝ))
    (hM_T1_orth : cS * (M : ℝ) ^ (-(σ * ν)) ≤ (M : ℝ) ^ (-θ₁))
    (hM_R_small : C₁ * (M : ℝ) ^ (-r) ≤ (1 / 4 : ℝ) * (2 : ℝ) ^ (-μ) * (M : ℝ) ^ (-(σ * μ)))
    (hM_T2 : (4 : ℝ) ^ (1 / (θ - 1)) ≤ (K_T : ℝ) * (M : ℝ))
    (hM_T2_orth : C₂ * (M : ℝ) ^ (-η) ≤ ((K_T : ℝ) * (M : ℝ)) ^ (-θ))
    (hm_gt_Mσ : (M : ℝ) ^ σ < (m : ℝ)) (hm_le_2Mσ : (m : ℝ) ≤ 2 * (M : ℝ) ^ σ)
    {D : ℕ → H} (hD : IsRieszDictionary (Set.Ici (1 : ℕ)) D c)
    {Vm : Finset H}
    (hVm_norm : ∀ v ∈ Vm, ‖v‖ = (m : ℝ) ^ (-μ))
    (hVm_orth : ∀ v ∈ Vm, ∀ v' ∈ Vm, v ≠ v' →
      |⟪(‖v‖)⁻¹ • v, (‖v'‖)⁻¹ • v'⟫| ≤ cS * (m : ℝ) ^ (-ν))
    (hVm_approx : ∀ v ∈ Vm, ∃ (I : Finset ℕ) (cI : ℕ → ℝ),
      (∀ i ∈ I, i ∈ Finset.Icc 1 (M ^ τ)) ∧ I.card ≤ M ∧
      ‖v - ∑ i ∈ I, cI i • D i‖ ≤ C₁ * (M : ℝ) ^ (-r)) :
    (Vm.card : ℝ) ≤ 6 * ((K_T : ℝ) + 1) * (M : ℝ) ^ (τ + 3) := by
  classical
  have hM_pos : 0 < M := by omega
  have hM_ge1 : (1 : ℝ) ≤ (M : ℝ) := Nat.one_le_cast.mpr hM_pos
  have hM_real_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM_pos
  have hMσ_ge1 : (1 : ℝ) ≤ (M : ℝ) ^ σ := Real.one_le_rpow hM_ge1 hσ_pos.le
  have hm_pos : (0 : ℝ) < (m : ℝ) := zero_lt_one.trans (hMσ_ge1.trans_lt hm_gt_Mσ)
  let ℐ : Finset (Finset ℕ) :=
    (Finset.Icc 1 (M ^ τ)).powerset.filter fun I ↦ I.card ≤ M
  have hℐ_ne : ℐ.Nonempty := ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr
    (Finset.empty_subset _), Nat.zero_le M⟩⟩
  let pickI : H → Finset ℕ := fun v ↦
    (Finset.exists_min_image ℐ (fun I ↦ ‖v - spanProj D I v‖) hℐ_ne).choose
  have hpickI_mem : ∀ v, pickI v ∈ ℐ := fun v ↦
    (Finset.exists_min_image ℐ (fun I ↦ ‖v - spanProj D I v‖) hℐ_ne).choose_spec.1
  have hpickI_min : ∀ v, ∀ I ∈ ℐ, ‖v - spanProj D (pickI v) v‖ ≤ ‖v - spanProj D I v‖ := fun v ↦
    (Finset.exists_min_image ℐ (fun I ↦ ‖v - spanProj D I v‖) hℐ_ne).choose_spec.2
  let A : H → H := fun v ↦ spanProj D (pickI v) v
  let R : H → H := fun v ↦ v - A v
  have hA_mem : ∀ v, A v ∈ Submodule.span ℝ (D '' ((pickI v : Finset ℕ) : Set ℕ)) :=
    fun v ↦ spanProj_mem D (pickI v) v
  have hR_bound : ∀ v ∈ Vm, ‖R v‖ ≤ C₁ * (M : ℝ) ^ (-r) := fun v hv ↦ by
    obtain ⟨I, cI, hI_idx, hI_card, hvu⟩ := hVm_approx v hv
    have hI_in_ℐ : I ∈ ℐ :=
      Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hI_idx, hI_card⟩
    have hu_span : ∑ i ∈ I, cI i • D i ∈ Submodule.span ℝ (D '' (I : Set ℕ)) :=
      Submodule.sum_mem _ fun i hi ↦
        Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_image_of_mem D hi))
    exact (hpickI_min v I hI_in_ℐ).trans ((norm_sub_spanProj_le D I v _ hu_span).trans hvu)
  have hm_neg_mu_ge : (2 : ℝ) ^ (-μ) * (M : ℝ) ^ (-(σ * μ)) ≤ (m : ℝ) ^ (-μ) := by
    have h1 : (2 * (M : ℝ) ^ σ) ^ (-μ) ≤ (m : ℝ) ^ (-μ) :=
      Real.rpow_le_rpow_of_nonpos hm_pos hm_le_2Mσ (neg_nonpos.mpr hμ_pos.le)
    rw [Real.mul_rpow zero_le_two (by positivity), ← Real.rpow_mul hM_real_pos.le] at h1
    simpa [mul_neg, mul_comm σ μ] using h1
  have hA_norm_ge : ∀ v ∈ Vm, (2 : ℝ) ^ (-(μ + 1)) * (M : ℝ) ^ (-(σ * μ)) ≤ ‖A v‖ := by
    intro v hv
    have hv_norm : ‖v‖ = (m : ℝ) ^ (-μ) := hVm_norm v hv
    have htri : ‖v‖ - ‖R v‖ ≤ ‖A v‖ := by
      have h := norm_le_norm_sub_add v (R v)
      have heq : v - R v = A v := by simp [R]
      rw [heq] at h
      linarith
    have hhalf : (1 / 2 : ℝ) * (2 : ℝ) ^ (-μ) * (M : ℝ) ^ (-(σ * μ)) ≤ ‖A v‖ := by
      have hM_R' : C₁ * (M : ℝ) ^ (-r) ≤ (1 / 4 : ℝ) * ((2 : ℝ) ^ (-μ) * (M : ℝ) ^ (-(σ * μ))) := by
        simpa only [mul_assoc] using hM_R_small
      have hRv_le : ‖R v‖ ≤ (1 / 4 : ℝ) * ((2 : ℝ) ^ (-μ) * (M : ℝ) ^ (-(σ * μ))) :=
        (hR_bound v hv).trans hM_R'
      have hB_nonneg : 0 ≤ (2 : ℝ) ^ (-μ) * (M : ℝ) ^ (-(σ * μ)) := by positivity
      calc
        (1 / 2 : ℝ) * (2 : ℝ) ^ (-μ) * (M : ℝ) ^ (-(σ * μ))
            ≤ (1 - 1 / 4 : ℝ) * ((2 : ℝ) ^ (-μ) * (M : ℝ) ^ (-(σ * μ))) := by
              rw [mul_assoc]
              exact mul_le_mul_of_nonneg_right (by norm_num) hB_nonneg
        _ = (2 : ℝ) ^ (-μ) * (M : ℝ) ^ (-(σ * μ)) -
              (1 / 4 : ℝ) * ((2 : ℝ) ^ (-μ) * (M : ℝ) ^ (-(σ * μ))) := by ring
        _ ≤ ‖v‖ - ‖R v‖ := sub_le_sub (hm_neg_mu_ge.trans_eq hv_norm.symm) hRv_le
        _ ≤ ‖A v‖ := htri
    have hpow_eq : (2 : ℝ) ^ (-(μ + 1)) = (1 / 2 : ℝ) * (2 : ℝ) ^ (-μ) := by
      have : -(μ + 1) = -1 + -μ := by ring
      rw [this, Real.rpow_add two_pos, Real.rpow_neg_one]
      norm_num
    rw [hpow_eq]
    exact hhalf
  have hA_norm_pos : ∀ v ∈ Vm, 0 < ‖A v‖ := fun v hv ↦
    lt_of_lt_of_le (by positivity) (hA_norm_ge v hv)
  let P : H → Finset H := fun v ↦
    (Vm.erase v).filter fun w ↦
      4 * (M : ℝ) ^ (-(1 / 2 : ℝ)) * ‖R v‖ * ‖w‖ < |⟪R v, w⟫|
  let Q : H → Finset H := fun v ↦
    (Vm.erase v).filter fun w ↦
      4 * (M : ℝ) ^ (-(1 / 2 : ℝ)) * ‖R w‖ * ‖v‖ < |⟪R w, v⟫|
  have hP_card_lt : ∀ v ∈ Vm, (P v).card < M := by
    intro v hv
    by_cases hRv0 : R v = 0
    · have hP0 : P v = ∅ := by
        ext w
        simp only [P, Finset.mem_filter, hRv0, norm_zero, mul_zero, zero_mul, inner_zero_left,
          abs_zero, lt_self_iff_false, and_false, Finset.notMem_empty]
      rw [hP0, Finset.card_empty]
      exact hM_pos
    have hRv_pos : 0 < ‖R v‖ := norm_pos_iff.mpr hRv0
    let e := (Vm.erase v).equivFin
    let x : H := (‖R v‖)⁻¹ • R v
    have hx_norm : ‖x‖ = 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hRv_pos),
        inv_mul_cancel₀ hRv_pos.ne']
    let z : Fin (Vm.erase v).card → H := fun j ↦ (‖(e.symm j).1‖)⁻¹ • (e.symm j).1
    have hw_pos : ∀ w ∈ Vm, 0 < ‖w‖ := fun w hw ↦ by
      rw [hVm_norm w hw]
      exact Real.rpow_pos_of_pos hm_pos _
    have hz_norm : ∀ j, ‖z j‖ = 1 := fun j ↦ by
      have hw : (e.symm j).1 ∈ Vm := Finset.mem_of_mem_erase (e.symm j).2
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (hw_pos _ hw)),
        inv_mul_cancel₀ (hw_pos _ hw).ne']
    have hm_rpow_le : (m : ℝ) ^ (-ν) ≤ (M : ℝ) ^ (-(σ * ν)) := by
      have h1 := Real.rpow_le_rpow_of_nonpos (by positivity) hm_gt_Mσ.le (neg_nonpos.mpr hν_pos.le)
      rw [← Real.rpow_mul hM_real_pos.le] at h1
      simpa [mul_neg] using h1
    have hz_orth : ∀ i j, i ≠ j → |⟪z i, z j⟫| ≤ (M : ℝ) ^ (-θ₁) := by
      intro i j hij
      have hne : (e.symm i).1 ≠ (e.symm j).1 := fun h ↦
        hij (e.symm.injective (Subtype.ext h))
      have hi_mem := Finset.mem_of_mem_erase (e.symm i).2
      have hj_mem := Finset.mem_of_mem_erase (e.symm j).2
      exact (hVm_orth _ hi_mem _ hj_mem hne).trans
        ((mul_le_mul_of_nonneg_left hm_rpow_le hcS_pos.le).trans hM_T1_orth)
    have hreach := card_filter_abs_inner_gt_lt hθ₁_gt1 hM_T1 hx_norm hz_norm hz_orth
    let S_idx : Finset (Fin (Vm.erase v).card) :=
      Finset.univ.filter fun j ↦ 4 * (M : ℝ) ^ (-(1 / 2 : ℝ)) < |⟪z j, x⟫|
    have hcard_eq : (P v).card = S_idx.card := by
      refine Finset.card_bij (fun w hw ↦ e ⟨w, (Finset.mem_filter.mp hw).1⟩) ?_ ?_ ?_
      · intro w hw
        obtain ⟨hw_er, hw_lt⟩ := Finset.mem_filter.mp hw
        have hw_n : 0 < ‖w‖ := hw_pos w (Finset.mem_of_mem_erase hw_er)
        simp only [S_idx, Finset.mem_filter, Finset.mem_univ, true_and]
        have hrew : |⟪z (e ⟨w, hw_er⟩), x⟫| = |⟪R v, w⟫| / (‖R v‖ * ‖w‖) := by
          dsimp [z, x]
          rw [Equiv.symm_apply_apply, real_inner_comm, inner_smul_left, inner_smul_right,
            starRingEnd_apply, star_trivial, abs_mul, abs_mul, abs_inv, abs_inv,
            abs_of_pos hRv_pos, abs_of_pos hw_n]
          ring
        rw [hrew, lt_div_iff₀ (mul_pos hRv_pos hw_n)]
        linarith
      · intro w₁ _ w₂ _ h
        exact congrArg Subtype.val (e.injective h)
      · intro j hj
        have hj_lt := (Finset.mem_filter.mp hj).2
        have hw_er := (e.symm j).2
        have hw_n : 0 < ‖(e.symm j).1‖ := hw_pos _ (Finset.mem_of_mem_erase hw_er)
        refine ⟨(e.symm j).1, Finset.mem_filter.mpr ⟨hw_er, ?_⟩, e.apply_symm_apply j⟩
        have hrew : |⟪z j, x⟫| = |⟪R v, (e.symm j).1⟫| / (‖R v‖ * ‖(e.symm j).1‖) := by
          dsimp [z, x]
          rw [real_inner_comm, inner_smul_left, inner_smul_right, starRingEnd_apply, star_trivial,
            abs_mul, abs_mul, abs_inv, abs_inv, abs_of_pos hRv_pos, abs_of_pos hw_n]
          ring
        rw [hrew, lt_div_iff₀ (mul_pos hRv_pos hw_n)] at hj_lt
        linarith
    rwa [hcard_eq]
  have hQ_sum_le : ∑ v ∈ Vm, (Q v).card ≤ M * Vm.card := by
    have hswap : ∀ v ∈ Vm, ∀ w ∈ Vm, (w ∈ Q v ↔ v ∈ P w) := fun v hv w hw ↦ by
      simp only [Q, P, Finset.mem_filter, Finset.mem_erase]
      exact ⟨fun ⟨⟨hwv, _⟩, h⟩ ↦ ⟨⟨hwv.symm, hv⟩, h⟩, fun ⟨⟨hvw, _⟩, h⟩ ↦ ⟨⟨hvw.symm, hw⟩, h⟩⟩
    have hsum_eq : ∑ v ∈ Vm, (Q v).card = ∑ w ∈ Vm, (P w).card := by
      have h1 : ∑ v ∈ Vm, (Q v).card = ∑ v ∈ Vm, ∑ w ∈ Vm, if w ∈ Q v then 1 else 0 := by
        refine Finset.sum_congr rfl fun v _ ↦ ?_
        rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
        congr 1; ext w; simp only [Finset.mem_filter, Q]
        exact ⟨fun h ↦ ⟨Finset.mem_of_mem_erase h.1, h⟩, fun h ↦ h.2⟩
      have h2 : ∑ w ∈ Vm, (P w).card = ∑ w ∈ Vm, ∑ v ∈ Vm, if v ∈ P w then 1 else 0 := by
        refine Finset.sum_congr rfl fun w _ ↦ ?_
        rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
        congr 1; ext v; simp only [Finset.mem_filter, P]
        exact ⟨fun h ↦ ⟨Finset.mem_of_mem_erase h.1, h⟩, fun h ↦ h.2⟩
      rw [h1, h2, Finset.sum_comm]
      refine Finset.sum_congr rfl fun w hw ↦ Finset.sum_congr rfl fun v hv ↦ ?_
      simp [hswap v hv w hw]
    rw [hsum_eq]
    calc
      ∑ w ∈ Vm, (P w).card ≤ ∑ _w ∈ Vm, M := Finset.sum_le_sum fun w hw ↦ (hP_card_lt w hw).le
      _ = M * Vm.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
  let Wm : Finset H := Vm.filter fun v ↦ (Q v).card ≤ M ^ 2
  have hWm_sub : Wm ⊆ Vm := Finset.filter_subset _ _
  have hWm_card : Vm.card ≤ 2 * Wm.card := by
    let Bm : Finset H := Vm.filter fun v ↦ M ^ 2 < (Q v).card
    have hpart : Wm.card + Bm.card = Vm.card := by
      simpa [Wm, Bm, not_le] using Finset.card_filter_add_card_filter_not (s := Vm)
        (p := fun v ↦ (Q v).card ≤ M ^ 2)
    have hBm_bound : M ^ 2 * Bm.card ≤ M * Vm.card := by
      calc
        M ^ 2 * Bm.card = ∑ _v ∈ Bm, M ^ 2 := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
        _ ≤ ∑ v ∈ Bm, (Q v).card := Finset.sum_le_sum fun v hv ↦ (Finset.mem_filter.mp hv).2.le
        _ ≤ ∑ v ∈ Vm, (Q v).card := Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
        _ ≤ M * Vm.card := hQ_sum_le
    have hBm_le : M * Bm.card ≤ Vm.card := by
      have h1 : M * (M * Bm.card) ≤ M * Vm.card := by
        calc M * (M * Bm.card) = M ^ 2 * Bm.card := by ring
          _ ≤ M * Vm.card := hBm_bound
      exact Nat.le_of_mul_le_mul_left h1 hM_pos
    have h2Bm : 2 * Bm.card ≤ Vm.card := (Nat.mul_le_mul_right Bm.card hM2).trans hBm_le
    omega
  have hRiesz_pick : ∀ v ∈ Wm, ∃ i ∈ Finset.Icc 1 (M ^ τ),
      Real.sqrt (c / (M : ℝ)) ≤ |⟪(‖A v‖)⁻¹ • A v, D i⟫| := fun v hv ↦ by
    have hAv_pos := hA_norm_pos v (hWm_sub hv)
    have hI_mem := Finset.mem_filter.mp (hpickI_mem v)
    have hIT : ∀ i ∈ pickI v, i ∈ Set.Ici (1 : ℕ) := fun i hi ↦
      (Finset.mem_Icc.mp (Finset.mem_powerset.mp hI_mem.1 hi)).1
    have hx_span : (‖A v‖)⁻¹ • A v ∈ Submodule.span ℝ (D '' ((pickI v : Finset ℕ) : Set ℕ)) :=
      Submodule.smul_mem _ _ (hA_mem v)
    have hx_norm : ‖(‖A v‖)⁻¹ • A v‖ = 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hAv_pos),
        inv_mul_cancel₀ hAv_pos.ne']
    obtain ⟨j, hjI, hj_le⟩ :=
      exists_abs_inner_ge_sqrt_div_of_riesz hD hIT hI_mem.2 hx_span hx_norm
    exact ⟨j, Finset.mem_powerset.mp hI_mem.1 hjI, hj_le⟩
  let fiber : ℕ → Finset H := fun i ↦
    Wm.filter fun v ↦ Real.sqrt (c / (M : ℝ)) ≤ |⟪(‖A v‖)⁻¹ • A v, D i⟫|
  have hWm_cover : Wm ⊆ (Finset.Icc 1 (M ^ τ)).biUnion fiber := fun v hv ↦ by
    obtain ⟨i, hi_Icc, hi_ge⟩ := hRiesz_pick v hv
    exact Finset.mem_biUnion.mpr ⟨i, hi_Icc, Finset.mem_filter.mpr ⟨hv, hi_ge⟩⟩
  have hIcc_ne : (Finset.Icc 1 (M ^ τ)).Nonempty :=
    ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, Nat.one_le_pow _ _ hM_pos⟩⟩
  obtain ⟨i₀, hi₀_Icc, hi₀_max⟩ :=
    Finset.exists_max_image (Finset.Icc 1 (M ^ τ)) (fun i ↦ (fiber i).card) hIcc_ne
  let Wi : Finset H := fiber i₀
  have hWi_sub_Wm : Wi ⊆ Wm := Finset.filter_subset _ _
  have hWi_card : Wm.card ≤ (M ^ τ) * Wi.card := by
    calc
      Wm.card ≤ ((Finset.Icc 1 (M ^ τ)).biUnion fiber).card := Finset.card_le_card hWm_cover
      _ ≤ ∑ i ∈ Finset.Icc 1 (M ^ τ), (fiber i).card := Finset.card_biUnion_le
      _ ≤ ∑ _i ∈ Finset.Icc 1 (M ^ τ), Wi.card := Finset.sum_le_sum fun i hi ↦ hi₀_max i hi
      _ = M ^ τ * Wi.card := by simp [Nat.card_Icc]
  let Rrel : H → H → Prop := fun v w ↦ w ∈ P v ∨ w ∈ Q v
  let Kdeg : ℕ := M + M ^ 2
  have hdeg : ∀ v ∈ Wi, (Wi.filter fun w ↦ w ≠ v ∧ (Rrel v w ∨ Rrel w v)).card ≤ Kdeg := by
    intro v hv
    have hv_Wm : v ∈ Wm := hWi_sub_Wm hv
    have hv_Vm : v ∈ Vm := hWm_sub hv_Wm
    have hsub : (Wi.filter fun w ↦ w ≠ v ∧ (Rrel v w ∨ Rrel w v)) ⊆ P v ∪ Q v := by
      intro w hw
      obtain ⟨hw_Wi, _, hrel⟩ := Finset.mem_filter.mp hw
      have hw_Vm : w ∈ Vm := hWm_sub (hWi_sub_Wm hw_Wi)
      have hPQ_symm : Rrel w v → Rrel v w := by
        rintro (h1 | h1)
        · right; simp only [Q, P, Finset.mem_filter, Finset.mem_erase] at h1 ⊢
          exact ⟨⟨h1.1.1.symm, hw_Vm⟩, h1.2⟩
        · left; simp only [P, Q, Finset.mem_filter, Finset.mem_erase] at h1 ⊢
          exact ⟨⟨h1.1.1.symm, hw_Vm⟩, h1.2⟩
      exact Finset.mem_union.mpr (hrel.elim id hPQ_symm)
    calc
      (Wi.filter fun w ↦ w ≠ v ∧ (Rrel v w ∨ Rrel w v)).card ≤ (P v ∪ Q v).card :=
        Finset.card_le_card hsub
      _ ≤ (P v).card + (Q v).card := Finset.card_union_le _ _
      _ ≤ M + M ^ 2 := add_le_add (hP_card_lt v hv_Vm).le (Finset.mem_filter.mp hv_Wm).2
  let nY : ℕ := Wi.card / (Kdeg + 1)
  obtain ⟨Y, hY_sub, hY_card, hY_rel⟩ :=
    exists_subset_pairwise_not_rel Wi Rrel Kdeg nY hdeg (Nat.div_mul_le_self _ _)
  have hY_orth : ∀ v ∈ Y, ∀ w ∈ Y, v ≠ w →
      |⟪(‖A v‖)⁻¹ • A v, (‖A w‖)⁻¹ • A w⟫| ≤ C₂ * (M : ℝ) ^ (-η) := by
    intro v hv w hw hvw
    have hv_Vm : v ∈ Vm := hWm_sub (hWi_sub_Wm (hY_sub hv))
    have hw_Vm : w ∈ Vm := hWm_sub (hWi_sub_Wm (hY_sub hw))
    have hnotR : ¬ Rrel v w := hY_rel v hv w hw hvw
    have hRv_w : |⟪R v, w⟫| ≤ 4 * (M : ℝ) ^ (-(1 / 2 : ℝ)) * ‖R v‖ * ‖w‖ := by
      by_contra! hgt
      exact hnotR (Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hvw.symm, hw_Vm⟩, hgt⟩))
    have hRw_v : |⟪R w, v⟫| ≤ 4 * (M : ℝ) ^ (-(1 / 2 : ℝ)) * ‖R w‖ * ‖v‖ := by
      by_contra! hgt
      exact hnotR (Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hvw.symm, hw_Vm⟩, hgt⟩))
    exact normalized_approx_inner_le hM_ge1 hM_real_pos hm_pos hcS_pos hμ_pos hν_pos hC₂_def
      hη1 hη2 hη3 hm_gt_Mσ (show A v = v - R v by simp [R]) (show A w = w - R w by simp [R])
      (hVm_norm v hv_Vm) (hVm_norm w hw_Vm) (hVm_orth v hv_Vm w hw_Vm hvw)
      (hR_bound v hv_Vm) (hR_bound w hw_Vm) (hA_norm_ge v hv_Vm) (hA_norm_ge w hw_Vm)
      hRv_w hRw_v
  have hKT_pos : (0 : ℝ) < (K_T : ℝ) := (div_pos (by norm_num) hc_pos).trans hKT_gt
  let T₂ : ℕ := K_T * M
  have hT₂_real : (T₂ : ℝ) = (K_T : ℝ) * (M : ℝ) := by dsimp [T₂]; push_cast; ring
  have hT₂_bound : (4 : ℝ) ^ (1 / (θ - 1)) ≤ (T₂ : ℝ) := by rw [hT₂_real]; exact hM_T2
  have hi₀_T : i₀ ∈ Set.Ici (1 : ℕ) := (Finset.mem_Icc.mp hi₀_Icc).1
  have hDi₀_norm : ‖D i₀‖ = 1 := hD.2.1 i₀ hi₀_T
  let eY := Y.equivFin
  let zY : Fin Y.card → H := fun j ↦ (‖A (eY.symm j).1‖)⁻¹ • A (eY.symm j).1
  have hzY_norm : ∀ j, ‖zY j‖ = 1 := fun j ↦ by
    have hv_Vm : (eY.symm j).1 ∈ Vm := hWm_sub (hWi_sub_Wm (hY_sub (eY.symm j).2))
    have hpos := hA_norm_pos _ hv_Vm
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hpos), inv_mul_cancel₀ hpos.ne']
  have hzY_orth : ∀ i j, i ≠ j → |⟪zY i, zY j⟫| ≤ (T₂ : ℝ) ^ (-θ) := fun i j hij ↦ by
    have hne : (eY.symm i).1 ≠ (eY.symm j).1 := fun h ↦
      hij (eY.symm.injective (Subtype.ext h))
    rw [hT₂_real]
    exact (hY_orth _ (eY.symm i).2 _ (eY.symm j).2 hne).trans hM_T2_orth
  have hreachY := card_filter_abs_inner_gt_lt hθ_gt1 hT₂_bound hDi₀_norm hzY_norm hzY_orth
  have hY_filter_all : ∀ j : Fin Y.card, 4 * (T₂ : ℝ) ^ (-(1 / 2 : ℝ)) < |⟪zY j, D i₀⟫| := by
    intro j
    have hv_Wi : (eY.symm j).1 ∈ Wi := hY_sub (eY.symm j).2
    have hge : Real.sqrt (c / (M : ℝ)) ≤ |⟪zY j, D i₀⟫| := (Finset.mem_filter.mp hv_Wi).2
    have h4_lt : 4 * (T₂ : ℝ) ^ (-(1 / 2 : ℝ)) < Real.sqrt (c / (M : ℝ)) := by
      have h16 : 16 / (K_T : ℝ) < c := by
        rw [div_lt_iff₀ hKT_pos]
        have h1 := (div_lt_iff₀ hc_pos).mp hKT_gt
        linarith
      have hdiv_lt : 16 / (T₂ : ℝ) < c / (M : ℝ) := by
        rw [hT₂_real, show 16 / ((K_T : ℝ) * (M : ℝ)) = (16 / (K_T : ℝ)) / (M : ℝ) by ring]
        exact div_lt_div_of_pos_right h16 hM_real_pos
      have hsqrt_lt := Real.sqrt_lt_sqrt (by positivity) hdiv_lt
      have hT2_pos : (0 : ℝ) < (T₂ : ℝ) := by rw [hT₂_real]; positivity
      have h4eq : 4 * (T₂ : ℝ) ^ (-(1 / 2 : ℝ)) = Real.sqrt (16 / (T₂ : ℝ)) := by
        have h16_eq : Real.sqrt 16 = 4 := by
          rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
        rw [Real.sqrt_div (by norm_num), h16_eq, Real.sqrt_eq_rpow (T₂ : ℝ),
          Real.rpow_neg hT2_pos.le, div_eq_mul_inv]
        ring
      rwa [h4eq]
    exact h4_lt.trans_le hge
  have hY_lt_T₂ : Y.card < T₂ := by
    have hfilt : (Finset.univ.filter fun j : Fin Y.card ↦
        4 * (T₂ : ℝ) ^ (-(1 / 2 : ℝ)) < |⟪zY j, D i₀⟫|) = Finset.univ := by
      ext j; simpa using hY_filter_all j
    rw [hfilt, Finset.card_univ, Fintype.card_fin] at hreachY
    exact hreachY
  have hWi_le : Wi.card ≤ (Y.card + 1) * (Kdeg + 1) := by
    rw [hY_card]
    have hlt := Nat.lt_div_mul_add (a := Wi.card) (Nat.succ_pos Kdeg)
    dsimp [nY]
    nlinarith
  have hVm_nat : Vm.card ≤ 2 * M ^ τ * ((Y.card + 1) * (M + M ^ 2 + 1)) := by
    calc
      Vm.card ≤ 2 * Wm.card := hWm_card
      _ ≤ 2 * (M ^ τ * Wi.card) := Nat.mul_le_mul_left 2 hWi_card
      _ = 2 * M ^ τ * Wi.card := by ring
      _ ≤ 2 * M ^ τ * ((Y.card + 1) * (Kdeg + 1)) := Nat.mul_le_mul_left _ hWi_le
  have hVm_real : (Vm.card : ℝ) ≤
      2 * (M : ℝ) ^ τ * (((Y.card : ℝ) + 1) * ((M : ℝ) + (M : ℝ) ^ 2 + 1)) := by
    exact_mod_cast hVm_nat
  have hY1_le : (Y.card : ℝ) + 1 ≤ ((K_T : ℝ) + 1) * (M : ℝ) := by
    have h1 : (Y.card : ℝ) < (T₂ : ℝ) := by exact_mod_cast hY_lt_T₂
    rw [hT₂_real] at h1
    linarith
  have hK_le : (M : ℝ) + (M : ℝ) ^ 2 + 1 ≤ 3 * (M : ℝ) ^ 2 := by
    have hM_sq : (M : ℝ) ≤ (M : ℝ) ^ 2 := by nlinarith
    have h1_sq : (1 : ℝ) ≤ (M : ℝ) ^ 2 := by nlinarith
    linarith
  calc
    (Vm.card : ℝ)
        ≤ 2 * (M : ℝ) ^ τ * (((Y.card : ℝ) + 1) * ((M : ℝ) + (M : ℝ) ^ 2 + 1)) := hVm_real
    _ ≤ 2 * (M : ℝ) ^ τ * ((((K_T : ℝ) + 1) * (M : ℝ)) * (3 * (M : ℝ) ^ 2)) := by gcongr
    _ = 6 * ((K_T : ℝ) + 1) * ((M : ℝ) ^ τ * ((M : ℝ) * (M : ℝ) ^ 2)) := by ring
    _ = 6 * ((K_T : ℝ) + 1) * (M : ℝ) ^ (τ + 3) := by congr 1; ring

end StepLemmas

section MainTheorem

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- **Main SPOON Riesz-rate upper bound** (`thm:main`): if `V` is a `(μ, ν)`-SPOON in `H`
(`μ, ν > 0`) and `spoonUnion V ⊆ C`, then `rieszApproxRate C ≤ ((1 / 2 + μ / ν : ℝ) : EReal)`. -/
theorem rieszApproxRate_le_of_isSpoon {C : Set H} {V : ℕ → Set H} {μ ν : ℝ}
    (hV : IsSpoon V μ ν) (hVC : spoonUnion V ⊆ C) :
    rieszApproxRate C ≤ ((1 / 2 + μ / ν : ℝ) : EReal) := by
  refine (rieszApproxRate_anti_set hVC).trans ?_
  refine iSup_le fun c ↦ iSup_le fun D ↦ iSup₂_le fun π hπ ↦ ?_
  rcases hπ with ⟨hc_pos, hD, hπ_nonneg⟩
  refine approxRate_le_of_not_decay fun r _ hr_gt ↦ ?_
  rintro ⟨C₀, hC₀_pos, hev_err⟩
  rcases hV with ⟨hμ_pos, hν_pos, cS, α, hcS_pos, hα_pos, m₀, _, hVm_spec⟩
  have hinv_lt : 1 / ν < (r - 1 / 2) / μ := by
    rw [lt_div_iff₀ hμ_pos, one_div_mul_eq_div]
    linarith
  let σ : ℝ := (1 / ν + (r - 1 / 2) / μ) / 2
  have hσ_gt_invν : 1 / ν < σ := by dsimp [σ]; linarith
  have hσ_lt_rmu : σ < (r - 1 / 2) / μ := by dsimp [σ]; linarith
  have hσ_pos : 0 < σ := (div_pos one_pos hν_pos).trans hσ_gt_invν
  have hσν_gt1 : 1 < σ * ν := (div_lt_iff₀ hν_pos).mp hσ_gt_invν
  have hr_sub_gt : 1 / 2 < r - σ * μ := by
    have h1 : σ * μ < r - 1 / 2 := (lt_div_iff₀ hμ_pos).mp hσ_lt_rmu
    linarith
  let η : ℝ := min (σ * ν) (min (2 * (r - σ * μ)) (r + 1 / 2 - σ * μ))
  have hη_gt1 : 1 < η := by
    dsimp [η]; exact lt_min hσν_gt1 (lt_min (by linarith) (by linarith))
  let θ : ℝ := (1 + η) / 2
  have hθ_gt1 : 1 < θ := by dsimp [θ]; linarith
  have hθ_lt_η : θ < η := by dsimp [θ]; linarith
  let θ₁ : ℝ := (1 + σ * ν) / 2
  have hθ₁_gt1 : 1 < θ₁ := by dsimp [θ₁]; linarith
  have hθ₁_lt_σν : θ₁ < σ * ν := by dsimp [θ₁]; linarith
  let τ : ℕ := π.natDegree + 1
  let C₁ : ℝ := 2 * C₀
  let C₂ : ℝ := (4 : ℝ) ^ (μ + 1) * (cS + C₁ ^ 2 + 8 * C₁)
  let K_T : ℕ := Nat.ceil (16 / c) + 1
  have hKT_gt : 16 / c < (K_T : ℝ) := by
    have h1 : 16 / c ≤ (Nat.ceil (16 / c) : ℝ) := Nat.le_ceil _
    have h2 : (Nat.ceil (16 / c) : ℝ) < (K_T : ℝ) := by dsimp [K_T]; push_cast; linarith
    exact h1.trans_lt h2
  have hKT_pos : (0 : ℝ) < (K_T : ℝ) := (div_pos (by norm_num) hc_pos).trans hKT_gt
  have hev_M2 : ∀ᶠ M : ℕ in Filter.atTop, 2 ≤ M := Filter.eventually_ge_atTop 2
  have hev_pi := eventually_nonnegPoly_le_pow hπ_nonneg
  have hev_m0 : ∀ᶠ M : ℕ in Filter.atTop, m₀ ≤ Nat.floor ((M : ℝ) ^ σ) + 1 := by
    have hm_top : Filter.Tendsto (fun M : ℕ ↦ (M : ℝ) ^ σ) Filter.atTop Filter.atTop :=
      (tendsto_rpow_atTop hσ_pos).comp tendsto_natCast_atTop_atTop
    filter_upwards [hm_top.eventually (Filter.eventually_ge_atTop (m₀ : ℝ))] with M hM
    have hlt : (m₀ : ℝ) < (Nat.floor ((M : ℝ) ^ σ) : ℝ) + 1 := hM.trans_lt (Nat.lt_floor_add_one _)
    have hltN : m₀ < Nat.floor ((M : ℝ) ^ σ) + 1 := by exact_mod_cast hlt
    exact hltN.le
  have hev_T1 : ∀ᶠ M : ℕ in Filter.atTop, (4 : ℝ) ^ (1 / (θ₁ - 1)) ≤ (M : ℝ) :=
    eventually_le_const_mul_nat zero_lt_one _ |>.mono fun M hM ↦ by simpa using hM
  have hev_T1_orth : ∀ᶠ M : ℕ in Filter.atTop, cS * (M : ℝ) ^ (-(σ * ν)) ≤ (M : ℝ) ^ (-θ₁) :=
    eventually_mul_rpow_neg_le_rpow_neg hθ₁_lt_σν
  have hev_R_small : ∀ᶠ M : ℕ in Filter.atTop,
      C₁ * (M : ℝ) ^ (-r) ≤ (1 / 4 : ℝ) * (2 : ℝ) ^ (-μ) * (M : ℝ) ^ (-(σ * μ)) := by
    have hdiv : ∀ᶠ M : ℕ in Filter.atTop,
        (4 * (2 : ℝ) ^ μ * C₁) * (M : ℝ) ^ (-r) ≤ (M : ℝ) ^ (-(σ * μ)) :=
      eventually_mul_rpow_neg_le_rpow_neg (by linarith : σ * μ < r)
    filter_upwards [hdiv] with M hM
    have hpos : (0 : ℝ) < (2 : ℝ) ^ (-μ) := Real.rpow_pos_of_pos two_pos (-μ)
    have hmul := mul_le_mul_of_nonneg_left hM hpos.le
    have hinv : (2 : ℝ) ^ (-μ) * (4 * (2 : ℝ) ^ μ * C₁) = 4 * C₁ := by
      have h2 : (2 : ℝ) ^ (-μ) * (2 : ℝ) ^ μ = 1 := by
        rw [← Real.rpow_add two_pos, neg_add_cancel, Real.rpow_zero]
      calc (2 : ℝ) ^ (-μ) * (4 * (2 : ℝ) ^ μ * C₁)
          = 4 * ((2 : ℝ) ^ (-μ) * (2 : ℝ) ^ μ) * C₁ := by ring
        _ = 4 * C₁ := by rw [h2, mul_one]
    linarith [show (2 : ℝ) ^ (-μ) * (4 * (2 : ℝ) ^ μ * C₁ * (M : ℝ) ^ (-r)) =
        4 * C₁ * (M : ℝ) ^ (-r) from by rw [← mul_assoc, hinv]]
  have hev_T2 : ∀ᶠ M : ℕ in Filter.atTop, (4 : ℝ) ^ (1 / (θ - 1)) ≤ (K_T : ℝ) * (M : ℝ) :=
    eventually_le_const_mul_nat hKT_pos _
  have hev_T2_orth : ∀ᶠ M : ℕ in Filter.atTop,
      C₂ * (M : ℝ) ^ (-η) ≤ ((K_T : ℝ) * (M : ℝ)) ^ (-θ) :=
    eventually_mul_rpow_neg_le_mul_rpow_neg hθ_lt_η hKT_pos
  have hev_contra : ∀ᶠ M : ℕ in Filter.atTop,
      6 * ((K_T : ℝ) + 1) * (M : ℝ) ^ (τ + 3) < (2 : ℝ) ^ ((M : ℝ) ^ (σ * α)) :=
    eventually_mul_pow_lt_two_rpow (mul_pos hσ_pos hα_pos) (τ + 3)
  have hev_all := hev_err.and (hev_M2.and (hev_pi.and (hev_m0.and (hev_T1.and
    (hev_T1_orth.and (hev_R_small.and (hev_T2.and (hev_T2_orth.and hev_contra))))))))
  obtain ⟨M, hM_err, hM2, hM_pi, hM_m0, hM_T1, hM_T1_orth, hM_R_small, hM_T2,
    hM_T2_orth, hM_contra⟩ := hev_all.exists
  have hM_pos : 0 < M := by omega
  have hM_ge1 : (1 : ℝ) ≤ (M : ℝ) := Nat.one_le_cast.mpr hM_pos
  have hM_real_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM_pos
  let m : ℕ := Nat.floor ((M : ℝ) ^ σ) + 1
  have hm_gt_Mσ : (M : ℝ) ^ σ < (m : ℝ) := by push_cast [m]; exact Nat.lt_floor_add_one _
  have hm_le_2Mσ : (m : ℝ) ≤ 2 * (M : ℝ) ^ σ := by
    have hfl : (Nat.floor ((M : ℝ) ^ σ) : ℝ) ≤ (M : ℝ) ^ σ := Nat.floor_le (by positivity)
    have hMσ_ge1 : (1 : ℝ) ≤ (M : ℝ) ^ σ := Real.one_le_rpow hM_ge1 hσ_pos.le
    push_cast [m]; linarith
  obtain ⟨⟨Vm, hVm_sub, hVm_card⟩, hVm_norm, hVm_orth⟩ := hVm_spec m hM_m0
  have hVm_approx : ∀ v ∈ Vm, ∃ (I : Finset ℕ) (cI : ℕ → ℝ),
      (∀ i ∈ I, i ∈ Finset.Icc 1 (M ^ τ)) ∧ I.card ≤ M ∧
      ‖v - ∑ i ∈ I, cI i • D i‖ ≤ C₁ * (M : ℝ) ^ (-r) := fun v hv ↦ by
    have hv_union : v ∈ spoonUnion V := mem_spoonUnion.mpr ⟨m, hVm_sub hv⟩
    obtain ⟨u, huS, hvu⟩ :=
      exists_norm_sub_le_two_mul_of_schemeError_le hM_pos hC₀_pos hM_err hv_union
    obtain ⟨I, cI, hI_idx, hI_card, _, rfl⟩ := huS
    refine ⟨I, cI, fun i hi ↦ ?_, hI_card, hvu⟩
    obtain ⟨hi1, hi_pi⟩ := hI_idx i hi
    have hi_le : (i : ℝ) ≤ ((M ^ τ : ℕ) : ℝ) := hi_pi.trans hM_pi
    exact Finset.mem_Icc.mpr ⟨hi1, by exact_mod_cast hi_le⟩
  have hVm_le_poly := spoon_fixed_M_card_le hM2 hc_pos hcS_pos hμ_pos hν_pos hσ_pos hθ_gt1
    hθ₁_gt1 hKT_gt rfl (min_le_left _ _) ((min_le_right _ _).trans (min_le_left _ _))
    ((min_le_right _ _).trans (min_le_right _ _)) hM_T1 hM_T1_orth hM_R_small hM_T2 hM_T2_orth
    hm_gt_Mσ hm_le_2Mσ hD (fun v hv ↦ hVm_norm v (hVm_sub hv))
    (fun v hv w hw hne ↦ hVm_orth v (hVm_sub hv) w (hVm_sub hw) hne) hVm_approx
  have h2_le_Vm : (2 : ℝ) ^ ((M : ℝ) ^ (σ * α)) ≤ (Vm.card : ℝ) := by
    have hexp_le : (M : ℝ) ^ (σ * α) ≤ (m : ℝ) ^ α := by
      rw [Real.rpow_mul hM_real_pos.le]
      exact Real.rpow_le_rpow (by positivity) hm_gt_Mσ.le hα_pos.le
    exact (Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp_le).trans hVm_card
  linarith

end MainTheorem

end Papers.arxiv_2606_08727
