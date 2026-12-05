module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Raul Hindov, Evgeniy Lokharu, "On a class
   of sharp Sobolev type estimates with weights", arXiv:2605.25637,
   https://arxiv.org/abs/2605.25637. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_25637.MaximumPrinciple
public import Papers.arxiv_2605_25637.VariationalMinimizer

import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Positive Eigenpair Uniqueness and Euler–Lagrange Equation for Minimizers

This module proves existence and uniqueness of the positive eigenpair solving the polyharmonic
eigenvalue problem and derives the Euler–Lagrange equation for normalized variational minimizers.

## Main declarations

* `Papers.arxiv_2605_25637.IsPolyharmonicBVP.neg`, `IsPolyharmonicBVP.congr_eqOn`, and
  `isPolyharmonicBVP_congr_rhs`: negation and congruence invariance for `IsPolyharmonicBVP`.
* `Papers.arxiv_2605_25637.existsUnique_positive_eigenpair`: existence and uniqueness on
  `[0, 1]` of the normalized positive eigenpair `(v, lam)`.
* `Papers.arxiv_2605_25637.eigenpair_of_variational_minimizer`: rigorous Euler–Lagrange
  derivation and strong bootstrap proving that every normalized variational minimizer solves
  `IsEigenpair k ρ u₀ μ` with `μ = ∫_0^1 (u₀^{(k)})^2 > 0`.

## Source correspondence

* `Final_arxiv_valid.tex` (`arXiv:2605.25637`):
  - Section 2 (lines 253–262 and 279), deriving the Euler–Lagrange eigenvalue problem
    `\eqref{eq:eigenproblem}` for minimizers and establishing existence and uniqueness of the
    normalized positive eigenpair.

## Formalization Notes

* None.
-/

@[expose] public section

namespace Papers.arxiv_2605_25637

open MeasureTheory Set Filter Topology
open scoped Topology

private lemma zero_le_one_el : (0 : ℝ) ≤ 1 := zero_le_one

private lemma measurable_real_sign : Measurable Real.sign := by
  have heq : Real.sign = fun r : ℝ => if r < 0 then (-1 : ℝ) else if 0 < r then 1 else 0 := by
    ext r
    rfl
  rw [heq]
  exact Measurable.ite (measurableSet_lt measurable_id measurable_const) measurable_const
    (Measurable.ite (measurableSet_lt measurable_const measurable_id) measurable_const
      measurable_const)

private lemma abs_real_sign_le_one (r : ℝ) : |Real.sign r| ≤ 1 := by
  rcases Real.sign_apply_eq r with h | h | h <;> rw [h] <;> norm_num

/-- Integrability of `c * ρ(x) * sign(u(x))` on `[0, 1]` when `ρ ∈ L^1(0, 1)` and `u` is
continuous on `[0, 1]`. -/
theorem intervalIntegrable_mul_sign {ρ u : ℝ → ℝ} (hρ : IntervalIntegrable ρ volume 0 1)
    (hu : ContinuousOn u (Icc (0 : ℝ) 1)) (c : ℝ) :
    IntervalIntegrable (fun x => c * ρ x * Real.sign (u x)) volume 0 1 := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one_el] at hρ ⊢
  have hu_ae : AEStronglyMeasurable u (volume.restrict (Ioc (0 : ℝ) 1)) :=
    (hu.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
  have hs_ae : AEStronglyMeasurable (fun x => Real.sign (u x)) (volume.restrict (Ioc (0 : ℝ) 1)) :=
    (measurable_real_sign.comp_aemeasurable hu_ae.aemeasurable).aestronglyMeasurable
  have hint := (hρ.const_mul c).bdd_mul hs_ae (Filter.Eventually.of_forall fun x => by
    rw [Real.norm_eq_abs]
    exact abs_real_sign_le_one (u x))
  refine hint.congr (Filter.Eventually.of_forall fun x => ?_)
  ring

/-- Integrability of `|u(x)| * ρ(x)` on `[0, 1]` when `ρ ∈ L^1(0, 1)` and `u` is continuous on
`[0, 1]`. -/
theorem intervalIntegrable_abs_mul {ρ u : ℝ → ℝ} (hρ : IntervalIntegrable ρ volume 0 1)
    (hu : ContinuousOn u (Icc (0 : ℝ) 1)) :
    IntervalIntegrable (fun x => |u x| * ρ x) volume 0 1 := by
  have hu_abs : ContinuousOn (fun x => |u x|) (uIcc (0 : ℝ) 1) := by
    rw [uIcc_of_le zero_le_one_el]
    exact hu.abs
  exact hρ.continuousOn_mul hu_abs

/-- Nonnegativity of `∫_0^1 |u(x)| * ρ(x) dx` when `ρ ≥ 0` a.e. on `(0, 1)` and `u` is
continuous on `[0, 1]`. -/
theorem integral_abs_mul_nonneg {ρ u : ℝ → ℝ} (hρ_int : IntervalIntegrable ρ volume 0 1)
    (hρ_nn : ∀ᵐ x ∂volume, x ∈ Ioo (0 : ℝ) 1 → 0 ≤ ρ x) (hu : ContinuousOn u (Icc (0 : ℝ) 1)) :
    0 ≤ ∫ x in (0 : ℝ)..1, |u x| * ρ x := by
  have _ := intervalIntegrable_abs_mul hρ_int hu
  refine intervalIntegral.integral_nonneg_of_ae_restrict zero_le_one_el ?_
  rw [Filter.EventuallyLE, ae_restrict_iff' measurableSet_Icc]
  filter_upwards [hρ_nn, volume.ae_ne 0, volume.ae_ne 1] with x hρx hx0 hx1 hxIcc
  have hx_oo : x ∈ Ioo (0 : ℝ) 1 := ⟨lt_of_le_of_ne hxIcc.1 hx0.symm, lt_of_le_of_ne hxIcc.2 hx1⟩
  exact mul_nonneg (abs_nonneg _) (hρx hx_oo)

/-! ### BVP negation, congruence, and RHS equivalence -/

/-- Negation of a polyharmonic BVP solution. -/
theorem IsPolyharmonicBVP.neg {k : ℕ} {w f : ℝ → ℝ} (hw : IsPolyharmonicBVP k w f) :
    IsPolyharmonicBVP k (-w) (-f) := by
  have h1 : (-w : ℝ → ℝ) = (-1 : ℝ) • w := funext fun x => by simp
  have h2 : (-f : ℝ → ℝ) = (-1 : ℝ) • f := funext fun x => by simp
  rw [h1, h2]
  exact hw.smul (-1)

/-- Congruence of `IsPolyharmonicBVP` under `EqOn w₁ w₂ (Icc 0 1)`. -/
theorem IsPolyharmonicBVP.congr_eqOn {k : ℕ} {w₁ w₂ f : ℝ → ℝ}
    (hw₁ : IsPolyharmonicBVP k w₁ f) (heq : EqOn w₁ w₂ (Icc (0 : ℝ) 1)) :
    IsPolyharmonicBVP k w₂ f where
  hk := hw₁.hk
  f_int := hw₁.f_int
  contDiff := hw₁.contDiff.congr fun _ hx => (heq hx).symm
  ac_top := by
    have hm := iteratedDerivWithin_congr (n := 2 * k - 1) heq
    refine hw₁.ac_top.congr fun x hx => ?_
    rw [uIcc_of_le zero_le_one_el] at hx
    exact hm hx
  ae_deriv_top := by
    have hm := iteratedDerivWithin_congr (n := 2 * k - 1) heq
    filter_upwards [hw₁.ae_deriv_top, volume.ae_ne 1] with x hdx hx1 hxmem
    have hmem' := hxmem
    rw [uIoc_of_le zero_le_one_el] at hxmem
    have hx_oo : x ∈ Ioo (0 : ℝ) 1 := ⟨hxmem.1, lt_of_le_of_ne hxmem.2 hx1⟩
    have h_nhds : iteratedDerivWithin (2 * k - 1) w₁ (Icc (0 : ℝ) 1) =ᶠ[𝓝 x]
        iteratedDerivWithin (2 * k - 1) w₂ (Icc (0 : ℝ) 1) :=
      Filter.eventuallyEq_of_mem (Icc_mem_nhds hx_oo.1 hx_oo.2) hm
    have h_succ : iteratedDerivWithin (2 * k) w₂ (Icc (0 : ℝ) 1) x =
        iteratedDerivWithin (2 * k) w₁ (Icc (0 : ℝ) 1) x := by
      have hk1 : 1 ≤ k := hw₁.hk
      have h2k : 2 * k - 1 + 1 = 2 * k := by omega
      rw [← h2k, iteratedDerivWithin_succ, iteratedDerivWithin_succ,
        h_nhds.symm.derivWithin_eq_of_nhds]
    rw [h_succ]
    exact (hdx hmem').congr_of_eventuallyEq h_nhds.symm
  bc := fun j hj => by
    rw [← iteratedDerivWithin_congr heq (left_mem_Icc.mpr zero_le_one_el),
      ← iteratedDerivWithin_congr heq (right_mem_Icc.mpr zero_le_one_el)]
    exact hw₁.bc j hj
  ode := by
    have hm := iteratedDerivWithin_congr (n := 2 * k - 1) heq
    filter_upwards [hw₁.ode] with x hx hx_oo
    have h_nhds : iteratedDerivWithin (2 * k - 1) w₁ (Icc (0 : ℝ) 1) =ᶠ[𝓝 x]
        iteratedDerivWithin (2 * k - 1) w₂ (Icc (0 : ℝ) 1) :=
      Filter.eventuallyEq_of_mem (Icc_mem_nhds hx_oo.1 hx_oo.2) hm
    have h_succ : iteratedDerivWithin (2 * k) w₂ (Icc (0 : ℝ) 1) x =
        iteratedDerivWithin (2 * k) w₁ (Icc (0 : ℝ) 1) x := by
      have hk1 : 1 ≤ k := hw₁.hk
      have h2k : 2 * k - 1 + 1 = 2 * k := by omega
      rw [← h2k, iteratedDerivWithin_succ, iteratedDerivWithin_succ,
        h_nhds.symm.derivWithin_eq_of_nhds]
    rw [h_succ]
    exact hx hx_oo

/-- Congruence of `IsPolyharmonicBVP` under a.e. equality of right-hand sides on `(0, 1)`. -/
theorem isPolyharmonicBVP_congr_rhs {k : ℕ} {w f₁ f₂ : ℝ → ℝ}
    (hw : IsPolyharmonicBVP k w f₁) (hf₂_int : IntervalIntegrable f₂ volume 0 1)
    (hae : ∀ᵐ x ∂volume, x ∈ Ioo (0 : ℝ) 1 → f₁ x = f₂ x) :
    IsPolyharmonicBVP k w f₂ where
  hk := hw.hk
  f_int := hf₂_int
  contDiff := hw.contDiff
  ac_top := hw.ac_top
  ae_deriv_top := hw.ae_deriv_top
  bc := hw.bc
  ode := by
    filter_upwards [hw.ode, hae] with x h1 h2 hx_oo
    exact (h1 hx_oo).trans (h2 hx_oo)

/-! ### Positive eigenpair existence and uniqueness -/

/-- Existence and uniqueness on `[0, 1]` of the normalized positive eigenpair `(v, lam)` solving
`IsEigenpair k ρ v lam` for any nontrivial nonnegative `ρ ∈ L^1(0, 1)`. -/
theorem existsUnique_positive_eigenpair {k : ℕ} (hk : 1 ≤ k) {ρ : ℝ → ℝ}
    (hρ_int : IntervalIntegrable ρ volume 0 1)
    (hρ_nn : ∀ᵐ x ∂volume, x ∈ Ioo (0 : ℝ) 1 → 0 ≤ ρ x)
    (hρ_pos : 0 < ∫ x in (0 : ℝ)..1, ρ x) :
    ∃ (v : ℝ → ℝ) (lam : ℝ),
      IsEigenpair k ρ v lam ∧ 0 < lam ∧ (∀ x ∈ Ioo (0 : ℝ) 1, 0 < v x) ∧
        ∀ (w : ℝ → ℝ) (μ' : ℝ), IsEigenpair k ρ w μ' → (∀ x ∈ Ioo (0 : ℝ) 1, 0 ≤ w x) →
          μ' = lam ∧ EqOn w v (Icc (0 : ℝ) 1) := by
  let v₀ : ℝ → ℝ := explicitBVPSolution k ρ
  have hv₀_bvp : IsPolyharmonicBVP k v₀ ρ := isPolyharmonicBVP_explicitBVPSolution hk hρ_int
  have hv₀_pos : ∀ x ∈ Ioo (0 : ℝ) 1, 0 < v₀ x :=
    polyharmonic_pos_of_pos_rhs hv₀_bvp hρ_nn hρ_pos
  have hv₀_cont : ContinuousOn v₀ (Icc (0 : ℝ) 1) := hv₀_bvp.inH1k0.continuousOn_iteratedDeriv hk
  let I₀ : ℝ := ∫ x in (0 : ℝ)..1, v₀ x * ρ x
  have hI₀_pos : 0 < I₀ :=
    integral_pos_of_pos_on_Ioo hv₀_cont hv₀_pos hρ_int hρ_nn hρ_pos
  let lam : ℝ := I₀⁻¹
  let v : ℝ → ℝ := lam • v₀
  have hlam_pos : 0 < lam := inv_pos.mpr hI₀_pos
  have hv_pos : ∀ x ∈ Ioo (0 : ℝ) 1, 0 < v x := fun x hx =>
    mul_pos hlam_pos (hv₀_pos x hx)
  have hv_cont : ContinuousOn v (Icc (0 : ℝ) 1) := hv₀_cont.const_smul lam
  have hv_bvp_lin : IsPolyharmonicBVP k v (fun x => lam * ρ x) := hv₀_bvp.smul lam
  have hv_bvp : IsPolyharmonicBVP k v (fun x => lam * ρ x * Real.sign (v x)) := by
    refine isPolyharmonicBVP_congr_rhs hv_bvp_lin
      (intervalIntegrable_mul_sign hρ_int hv_cont lam) ?_
    refine Filter.Eventually.of_forall fun x hx => ?_
    rw [Real.sign_of_pos (hv_pos x hx), mul_one]
  have hv_norm : ∫ x in (0 : ℝ)..1, |v x| * ρ x = 1 := by
    have hae : ∀ᵐ x ∂volume, x ∈ uIoc (0 : ℝ) 1 → |v x| * ρ x = lam * (v₀ x * ρ x) := by
      filter_upwards [volume.ae_ne 1] with x hx1 hmem
      rw [uIoc_of_le zero_le_one_el] at hmem
      have hx_oo : x ∈ Ioo (0 : ℝ) 1 := ⟨hmem.1, lt_of_le_of_ne hmem.2 hx1⟩
      rw [abs_of_pos (hv_pos x hx_oo)]
      dsimp only [v]
      rw [Pi.smul_apply, smul_eq_mul]
      ring
    rw [intervalIntegral.integral_congr_ae hae, intervalIntegral.integral_const_mul]
    exact inv_mul_cancel₀ hI₀_pos.ne'
  refine ⟨v, lam, ⟨hv_bvp, hv_norm⟩, hlam_pos, hv_pos, fun w μ' hw_eig hw_nn => ?_⟩
  have hμ'_eq : μ' = ∫ x in (0 : ℝ)..1, (iteratedDerivWithin k w (Icc (0 : ℝ) 1) x) ^ 2 :=
    (integral_iteratedDeriv_sq_of_eigenpair hw_eig).symm
  have hμ'_pos : 0 < μ' := by
    have hμ'_nn : 0 ≤ μ' := by
      rw [hμ'_eq]
      exact intervalIntegral.integral_nonneg zero_le_one_el fun _ _ => sq_nonneg _
    refine lt_of_le_of_ne hμ'_nn fun h0 => ?_
    have hsq0 : ∫ x in (0 : ℝ)..1, (iteratedDerivWithin k w (Icc (0 : ℝ) 1) x) ^ 2 = 0 := by
      rw [← hμ'_eq, ← h0]
    have hw0 := eqOn_zero_of_inH1k0_integral_sq_zero hw_eig.bvp.inH1k0 hsq0
    have hint0 : ∫ x in (0 : ℝ)..1, |w x| * ρ x = 0 := by
      have hae : ∀ᵐ x ∂volume, x ∈ uIoc (0 : ℝ) 1 → |w x| * ρ x = 0 := by
        refine Filter.Eventually.of_forall fun x hx => ?_
        rw [uIoc_of_le zero_le_one_el] at hx
        have hw0x : w x = 0 := hw0 ⟨hx.1.le, hx.2⟩
        rw [hw0x, abs_zero, zero_mul]
      rw [intervalIntegral.integral_congr_ae hae, intervalIntegral.integral_zero]
    linarith [hw_eig.norm_eq_one]
  have hw_rhs_nn : ∀ᵐ x ∂volume, x ∈ Ioo (0 : ℝ) 1 → 0 ≤ μ' * ρ x * Real.sign (w x) := by
    filter_upwards [hρ_nn] with x hxρ hx_oo
    have hs_nn : 0 ≤ Real.sign (w x) := by
      rcases lt_or_eq_of_le (hw_nn x hx_oo) with hlt | heq
      · rw [Real.sign_of_pos hlt]
        norm_num
      · rw [← heq, Real.sign_zero]
    exact mul_nonneg (mul_nonneg hμ'_pos.le (hxρ hx_oo)) hs_nn
  have hw_pos : ∀ x ∈ Ioo (0 : ℝ) 1, 0 < w x := by
    rcases lemma1_polyharmonic_pos_or_zero hw_eig.bvp hw_rhs_nn with hpos | hw0
    · exact hpos
    · exfalso
      have hint0 : ∫ x in (0 : ℝ)..1, |w x| * ρ x = 0 := by
        have hae : ∀ᵐ x ∂volume, x ∈ uIoc (0 : ℝ) 1 → |w x| * ρ x = 0 :=
          Filter.Eventually.of_forall fun x hx => by
            rw [uIoc_of_le zero_le_one_el] at hx
            have hw0x : w x = 0 := hw0 ⟨hx.1.le, hx.2⟩
            rw [hw0x, abs_zero, zero_mul]
        rw [intervalIntegral.integral_congr_ae hae, intervalIntegral.integral_zero]
      linarith [hw_eig.norm_eq_one]
  have hw_bvp_lin : IsPolyharmonicBVP k w (fun x => μ' * ρ x) := by
    refine isPolyharmonicBVP_congr_rhs hw_eig.bvp (hρ_int.const_mul μ') ?_
    refine Filter.Eventually.of_forall fun x hx => ?_
    rw [Real.sign_of_pos (hw_pos x hx), mul_one]
  have hscaled_bvp : IsPolyharmonicBVP k ((μ' / lam) • v) (fun x => μ' * ρ x) := by
    have hsm := hv_bvp_lin.smul (μ' / lam)
    refine isPolyharmonicBVP_congr_rhs hsm (hρ_int.const_mul μ') ?_
    refine Filter.Eventually.of_forall fun x _ => ?_
    simp only [Pi.smul_apply, smul_eq_mul]
    field_simp [hlam_pos.ne']
  have heq_w : EqOn w ((μ' / lam) • v) (Icc (0 : ℝ) 1) :=
    isPolyharmonicBVP_unique hw_bvp_lin hscaled_bvp
  have hnorm_eq : 1 = (μ' / lam) * 1 := by
    have hae : ∀ᵐ x ∂volume, x ∈ uIoc (0 : ℝ) 1 →
        |w x| * ρ x = (μ' / lam) * (|v x| * ρ x) := by
      refine Filter.Eventually.of_forall fun x hx => ?_
      rw [uIoc_of_le zero_le_one_el] at hx
      rw [heq_w ⟨hx.1.le, hx.2⟩, Pi.smul_apply, smul_eq_mul, abs_mul,
        abs_of_pos (div_pos hμ'_pos hlam_pos)]
      ring
    calc
      1 = ∫ x in (0 : ℝ)..1, |w x| * ρ x := hw_eig.norm_eq_one.symm
      _ = ∫ x in (0 : ℝ)..1, (μ' / lam) * (|v x| * ρ x) :=
          intervalIntegral.integral_congr_ae hae
      _ = (μ' / lam) * ∫ x in (0 : ℝ)..1, |v x| * ρ x :=
          intervalIntegral.integral_const_mul _ _
      _ = (μ' / lam) * 1 := by rw [hv_norm]
  have hμ'_lam : μ' = lam := by
    field_simp [hlam_pos.ne'] at hnorm_eq
    linarith
  refine ⟨hμ'_lam, fun x hx => ?_⟩
  rw [heq_w hx, hμ'_lam, div_self hlam_pos.ne', one_smul]

/-! ### Euler–Lagrange derivation for variational minimizers -/

private lemma iteratedDerivWithin_Icc_add_smul_ae {k : ℕ} {u φ : ℝ → ℝ} (hu : InH1k0 k u)
    (hφ : InH1k0 k φ) (t : ℝ) :
    iteratedDerivWithin k (u + t • φ) (Icc (0 : ℝ) 1) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)]
      fun x => iteratedDerivWithin k u (Icc (0 : ℝ) 1) x +
        t * iteratedDerivWithin k φ (Icc (0 : ℝ) 1) x := by
  have hk1 : 1 ≤ k := hu.hk
  obtain ⟨m, hm_eq⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hk1)
  subst hm_eq
  have hua := hu.ae_hasDerivAt_iteratedDeriv (j := m) (Nat.lt_succ_self m)
  have hφa := (hφ.smul t).ae_hasDerivAt_iteratedDeriv (j := m) (Nat.lt_succ_self m)
  have heq_m : EqOn (iteratedDerivWithin m (u + t • φ) (Icc (0 : ℝ) 1))
      (fun y => iteratedDerivWithin m u (Icc (0 : ℝ) 1) y +
        t * iteratedDerivWithin m φ (Icc (0 : ℝ) 1) y) (Icc (0 : ℝ) 1) := fun y hy => by
    rw [iteratedDerivWithin_Icc_add (Nat.le_pred_of_lt (Nat.lt_succ_self m))
      hu.contDiffOn_pred (hφ.smul t).contDiffOn_pred hy, iteratedDerivWithin_const_smul_field,
      smul_eq_mul]
  refine (ae_restrict_iff' measurableSet_Ioo).mpr ?_
  filter_upwards [hua, hφa] with x hxu hxφ hx
  have hx_uoc : x ∈ uIoc (0 : ℝ) 1 := by
    rw [uIoc_of_le zero_le_one_el]
    exact ⟨hx.1, hx.2.le⟩
  have h_nhds : iteratedDerivWithin m (u + t • φ) (Icc (0 : ℝ) 1) =ᶠ[𝓝 x]
      fun y => iteratedDerivWithin m u (Icc (0 : ℝ) 1) y +
        iteratedDerivWithin m (t • φ) (Icc (0 : ℝ) 1) y := by
    refine Filter.eventuallyEq_of_mem (Ioo_mem_nhds hx.1 hx.2) fun y hy => ?_
    rw [heq_m (Ioo_subset_Icc_self hy), iteratedDerivWithin_const_smul_field, smul_eq_mul]
  have hd_sum : HasDerivAt (iteratedDerivWithin m (u + t • φ) (Icc (0 : ℝ) 1))
      (iteratedDerivWithin (m + 1) u (Icc (0 : ℝ) 1) x +
        iteratedDerivWithin (m + 1) (t • φ) (Icc (0 : ℝ) 1) x) x :=
    ((hxu hx_uoc).add (hxφ hx_uoc)).congr_of_eventuallyEq h_nhds
  rw [show m.succ = m + 1 from rfl, iteratedDerivWithin_succ]
  have hd_w : HasDerivWithinAt (iteratedDerivWithin m (u + t • φ) (Icc (0 : ℝ) 1))
      (iteratedDerivWithin (m + 1) u (Icc (0 : ℝ) 1) x +
        iteratedDerivWithin (m + 1) (t • φ) (Icc (0 : ℝ) 1) x) (Icc (0 : ℝ) 1) x :=
    hd_sum.hasDerivWithinAt
  rw [hd_w.derivWithin (uniqueDiffOn_Icc_zero_one x (Ioo_subset_Icc_self hx)),
    iteratedDerivWithin_const_smul_field, smul_eq_mul]

private lemma tendsto_abs_diff_quotient_integral {ρ u₀ φ : ℝ → ℝ}
    (hρ : IntervalIntegrable ρ volume 0 1) (hu₀ : ContinuousOn u₀ (Icc (0 : ℝ) 1))
    (hφ : ContinuousOn φ (Icc (0 : ℝ) 1)) :
    let t : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
    Tendsto (fun n =>
        ((∫ x in (0 : ℝ)..1, |u₀ x + t n * φ x| * ρ x) -
          ∫ x in (0 : ℝ)..1, |u₀ x| * ρ x) / t n)
      atTop
      (𝓝 (∫ x in (0 : ℝ)..1,
        ((if u₀ x = 0 then |φ x| else 0) + Real.sign (u₀ x) * φ x) * ρ x)) := by
  intro t
  have ht_pos : ∀ n, 0 < t n := fun n => by dsimp [t]; positivity
  have ht_lim : Tendsto t atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hrewrite : ∀ n,
      ((∫ x in (0 : ℝ)..1, |u₀ x + t n * φ x| * ρ x) -
        ∫ x in (0 : ℝ)..1, |u₀ x| * ρ x) / t n =
        ∫ x in Ioc (0 : ℝ) 1, ((|u₀ x + t n * φ x| - |u₀ x|) / t n) * ρ x := fun n => by
    have h1 := intervalIntegrable_abs_mul hρ
      (hu₀.add ((continuousOn_const : ContinuousOn (fun _ => t n) (Icc (0 : ℝ) 1)).mul hφ))
    have h1' : IntervalIntegrable (fun x => |u₀ x + t n * φ x| * ρ x) volume 0 1 := h1
    have h2 := intervalIntegrable_abs_mul hρ hu₀
    have hsub : (∫ x in (0 : ℝ)..1, |u₀ x + t n * φ x| * ρ x) -
        ∫ x in (0 : ℝ)..1, |u₀ x| * ρ x =
        ∫ x in (0 : ℝ)..1, (|u₀ x + t n * φ x| - |u₀ x|) * ρ x := by
      rw [← intervalIntegral.integral_sub h1' h2]
      refine intervalIntegral.integral_congr fun x _ => by ring
    rw [hsub, div_eq_inv_mul, ← intervalIntegral.integral_const_mul,
      intervalIntegral.integral_of_le zero_le_one_el]
    refine setIntegral_congr_fun measurableSet_Ioc fun x _ => by ring
  simp_rw [hrewrite, intervalIntegral.integral_of_le zero_le_one_el]
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hφ
  have hρ_Ioc : Integrable ρ (volume.restrict (Ioc (0 : ℝ) 1)) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one_el).mp hρ
  let bound : ℝ → ℝ := fun x => M * |ρ x|
  have hbound_int : Integrable bound (volume.restrict (Ioc (0 : ℝ) 1)) := hρ_Ioc.abs.const_mul M
  refine MeasureTheory.tendsto_integral_of_dominated_convergence bound ?_ hbound_int ?_ ?_
  · intro n
    have hcont : ContinuousOn (fun x => (|u₀ x + t n * φ x| - |u₀ x|) / t n) (Ioc (0 : ℝ) 1) := by
      refine ContinuousOn.div_const ?_ _
      exact (((hu₀.add ((continuousOn_const :
        ContinuousOn (fun _ => t n) (Icc (0 : ℝ) 1)).mul hφ)).abs).sub hu₀.abs).mono
        Ioc_subset_Icc_self
    exact (hcont.aestronglyMeasurable measurableSet_Ioc).mul hρ_Ioc.aestronglyMeasurable
  · intro n
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    have hxIcc : x ∈ Icc (0 : ℝ) 1 := Ioc_subset_Icc_self hx
    have h_diff : |(|u₀ x + t n * φ x| - |u₀ x|)| ≤ t n * |φ x| := by
      have h1 := abs_abs_sub_abs_le_abs_sub (u₀ x + t n * φ x) (u₀ x)
      have h2 : u₀ x + t n * φ x - u₀ x = t n * φ x := by ring
      rwa [h2, abs_mul, abs_of_pos (ht_pos n)] at h1
    have h_quot : |(|u₀ x + t n * φ x| - |u₀ x|) / t n| ≤ M := by
      rw [abs_div, abs_of_pos (ht_pos n), div_le_iff₀ (ht_pos n)]
      have hφM : |φ x| ≤ M := by simpa only [Real.norm_eq_abs] using hM x hxIcc
      nlinarith [ht_pos n]
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_right h_quot (abs_nonneg _)
  · refine Filter.Eventually.of_forall fun x => ?_
    refine tendsto_const_nhds.congr' ?_
    rcases lt_trichotomy (u₀ x) 0 with hx_neg | hx_zero | hx_pos
    · have hev : ∀ᶠ n in atTop, t n * |φ x| < -u₀ x := by
        have hlim : Tendsto (fun n => t n * |φ x|) atTop (𝓝 0) := by
          simpa using ht_lim.mul_const |φ x|
        exact hlim.eventually (Iio_mem_nhds (neg_pos.mpr hx_neg))
      filter_upwards [hev] with n hn
      have hneg_sum : u₀ x + t n * φ x < 0 := by
        have h1 : t n * φ x ≤ t n * |φ x| :=
          mul_le_mul_of_nonneg_left (le_abs_self _) (ht_pos n).le
        linarith
      rw [abs_of_neg hx_neg, abs_of_neg hneg_sum, Real.sign_of_neg hx_neg]
      simp only [hx_neg.ne, ↓reduceIte, zero_add]
      have ht_ne : t n ≠ 0 := (ht_pos n).ne'
      field_simp [ht_ne]
      ring
    · filter_upwards with n
      rw [hx_zero, zero_add, abs_zero, sub_zero, abs_mul, abs_of_pos (ht_pos n),
        Real.sign_zero, zero_mul, add_zero]
      simp only [↓reduceIte]
      have ht_ne : t n ≠ 0 := (ht_pos n).ne'
      field_simp [ht_ne]
    · have hev : ∀ᶠ n in atTop, t n * |φ x| < u₀ x := by
        have hlim : Tendsto (fun n => t n * |φ x|) atTop (𝓝 0) := by
          simpa using ht_lim.mul_const |φ x|
        exact hlim.eventually (Iio_mem_nhds hx_pos)
      filter_upwards [hev] with n hn
      have hpos_sum : 0 < u₀ x + t n * φ x := by
        have h1 : -(t n * |φ x|) ≤ t n * φ x := by
          have h2 := neg_le_abs (φ x)
          nlinarith [ht_pos n]
        linarith
      rw [abs_of_pos hx_pos, abs_of_pos hpos_sum, Real.sign_of_pos hx_pos]
      simp only [hx_pos.ne', ↓reduceIte, zero_add, one_mul]
      have ht_ne : t n ≠ 0 := (ht_pos n).ne'
      field_simp [ht_ne]
      ring

private lemma variational_one_sided_ineq {k : ℕ} {ρ u₀ φ : ℝ → ℝ}
    (hρ_int : IntervalIntegrable ρ volume 0 1)
    (hu₀ : InH1k0 k u₀) (hu₀_norm : ∫ x in (0 : ℝ)..1, |u₀ x| * ρ x = 1)
    (hmin : ∀ w : ℝ → ℝ, InH1k0 k w →
      (∫ x in (0 : ℝ)..1, (iteratedDerivWithin k u₀ (Icc (0 : ℝ) 1) x) ^ 2) *
          (∫ x in (0 : ℝ)..1, |w x| * ρ x) ^ 2 ≤
        ∫ x in (0 : ℝ)..1, (iteratedDerivWithin k w (Icc (0 : ℝ) 1) x) ^ 2)
    (hφ : InH1k0 k φ) :
    (∫ x in (0 : ℝ)..1, (iteratedDerivWithin k u₀ (Icc (0 : ℝ) 1) x) ^ 2) *
        ∫ x in (0 : ℝ)..1, ((if u₀ x = 0 then |φ x| else 0) + Real.sign (u₀ x) * φ x) * ρ x ≤
      ∫ x in (0 : ℝ)..1,
        iteratedDerivWithin k u₀ (Icc (0 : ℝ) 1) x * iteratedDerivWithin k φ (Icc (0 : ℝ) 1) x := by
  let μ := ∫ x in (0 : ℝ)..1, (iteratedDerivWithin k u₀ (Icc (0 : ℝ) 1) x) ^ 2
  change μ * _ ≤ _
  let t : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  have ht_pos : ∀ n, 0 < t n := fun n => by dsimp [t]; positivity
  have ht_lim : Tendsto t atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  let I : ℕ → ℝ := fun n => ∫ x in (0 : ℝ)..1, |u₀ x + t n * φ x| * ρ x
  have hu₀_cont : ContinuousOn u₀ (Icc (0 : ℝ) 1) := by
    simpa only [iteratedDerivWithin_zero] using hu₀.continuousOn_iteratedDeriv hu₀.hk
  have hφ_cont : ContinuousOn φ (Icc (0 : ℝ) 1) := by
    simpa only [iteratedDerivWithin_zero] using hφ.continuousOn_iteratedDeriv hφ.hk
  have hI_diff : Tendsto (fun n => (I n - 1) / t n) atTop
      (𝓝 (∫ x in (0 : ℝ)..1,
        ((if u₀ x = 0 then |φ x| else 0) + Real.sign (u₀ x) * φ x) * ρ x)) := by
    have h := tendsto_abs_diff_quotient_integral hρ_int hu₀_cont hφ_cont
    simpa only [hu₀_norm] using h
  have hI_lim : Tendsto I atTop (𝓝 1) := by
    have hmul : Tendsto (fun n => t n * ((I n - 1) / t n) + 1) atTop (𝓝 (0 * _ + 1)) :=
      (ht_lim.mul hI_diff).add_const 1
    rw [zero_mul, zero_add] at hmul
    refine hmul.congr fun n => ?_
    have ht_ne : t n ≠ 0 := (ht_pos n).ne'
    field_simp [ht_ne]
    ring
  have hLHS_lim : Tendsto (fun n => μ * ((I n ^ 2 - 1) / t n)) atTop
      (𝓝 (2 * μ * ∫ x in (0 : ℝ)..1,
        ((if u₀ x = 0 then |φ x| else 0) + Real.sign (u₀ x) * φ x) * ρ x)) := by
    have heq : (fun n => μ * ((I n ^ 2 - 1) / t n)) =
        fun n => μ * ((I n + 1) * ((I n - 1) / t n)) := by
      ext n
      ring
    rw [heq]
    have h := ((hI_lim.add_const 1).mul hI_diff).const_mul μ
    simpa only [one_add_one_eq_two, mul_assoc, mul_left_comm] using h
  have h_prod_int : IntervalIntegrable (fun x =>
      iteratedDerivWithin k u₀ (Icc (0 : ℝ) 1) x * iteratedDerivWithin k φ (Icc (0 : ℝ) 1) x)
      volume 0 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one_el]
    exact hu₀.memLp_top.integrable_mul hφ.memLp_top
  let Q : ℕ → ℝ := fun n =>
    ∫ x in (0 : ℝ)..1, (iteratedDerivWithin k (u₀ + t n • φ) (Icc (0 : ℝ) 1) x) ^ 2
  have hQ_eq : ∀ n, Q n = μ + 2 * t n *
      (∫ x in (0 : ℝ)..1,
        iteratedDerivWithin k u₀ (Icc (0 : ℝ) 1) x * iteratedDerivWithin k φ (Icc (0 : ℝ) 1) x) +
      t n ^ 2 * ∫ x in (0 : ℝ)..1, (iteratedDerivWithin k φ (Icc (0 : ℝ) 1) x) ^ 2 := by
    intro n
    have hae_sq : ∀ᵐ x ∂volume, x ∈ uIoc (0 : ℝ) 1 →
        (iteratedDerivWithin k (u₀ + t n • φ) (Icc (0 : ℝ) 1) x) ^ 2 =
          (iteratedDerivWithin k u₀ (Icc (0 : ℝ) 1) x) ^ 2 +
            2 * t n * (iteratedDerivWithin k u₀ (Icc (0 : ℝ) 1) x *
              iteratedDerivWithin k φ (Icc (0 : ℝ) 1) x) +
            t n ^ 2 * (iteratedDerivWithin k φ (Icc (0 : ℝ) 1) x) ^ 2 := by
      have hae_oo := (ae_restrict_iff' measurableSet_Ioo).mp
        (iteratedDerivWithin_Icc_add_smul_ae hu₀ hφ (t n))
      filter_upwards [hae_oo, volume.ae_ne 1] with x hx hx1 hmem
      rw [uIoc_of_le zero_le_one_el] at hmem
      have hx_oo : x ∈ Ioo (0 : ℝ) 1 := ⟨hmem.1, lt_of_le_of_ne hmem.2 hx1⟩
      rw [hx hx_oo]
      ring
    have h_mid : IntervalIntegrable (fun x => 2 * t n *
        (iteratedDerivWithin k u₀ (Icc (0 : ℝ) 1) x * iteratedDerivWithin k φ (Icc (0 : ℝ) 1) x))
        volume 0 1 := h_prod_int.const_mul _
    have h_tail : IntervalIntegrable (fun x =>
        t n ^ 2 * (iteratedDerivWithin k φ (Icc (0 : ℝ) 1) x) ^ 2) volume 0 1 :=
      hφ.intervalIntegrable_top_sq.const_mul _
    rw [show Q n = ∫ x in (0 : ℝ)..1,
      (iteratedDerivWithin k (u₀ + t n • φ) (Icc (0 : ℝ) 1) x) ^ 2 from rfl,
      intervalIntegral.integral_congr_ae hae_sq,
      intervalIntegral.integral_add (hu₀.intervalIntegrable_top_sq.add h_mid) h_tail,
      intervalIntegral.integral_add hu₀.intervalIntegrable_top_sq h_mid,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  have hRHS_lim : Tendsto (fun n => (Q n - μ) / t n) atTop
      (𝓝 (2 * ∫ x in (0 : ℝ)..1,
        iteratedDerivWithin k u₀ (Icc (0 : ℝ) 1) x *
          iteratedDerivWithin k φ (Icc (0 : ℝ) 1) x)) := by
    have heq : (fun n => (Q n - μ) / t n) = fun n =>
        2 * (∫ x in (0 : ℝ)..1,
          iteratedDerivWithin k u₀ (Icc (0 : ℝ) 1) x * iteratedDerivWithin k φ (Icc (0 : ℝ) 1) x) +
          t n * ∫ x in (0 : ℝ)..1, (iteratedDerivWithin k φ (Icc (0 : ℝ) 1) x) ^ 2 := by
      ext n
      rw [hQ_eq n]
      have ht_ne : t n ≠ 0 := (ht_pos n).ne'
      field_simp [ht_ne]
      ring
    rw [heq]
    have h := (ht_lim.mul_const (∫ x in (0 : ℝ)..1,
      (iteratedDerivWithin k φ (Icc (0 : ℝ) 1) x) ^ 2)).const_add (2 * ∫ x in (0 : ℝ)..1,
      iteratedDerivWithin k u₀ (Icc (0 : ℝ) 1) x * iteratedDerivWithin k φ (Icc (0 : ℝ) 1) x)
    simpa only [zero_mul, add_zero] using h
  have hle : ∀ n, μ * ((I n ^ 2 - 1) / t n) ≤ (Q n - μ) / t n := fun n => by
    have hm := hmin (u₀ + t n • φ) (hu₀.add (hφ.smul (t n)))
    have hIn : I n = ∫ x in (0 : ℝ)..1, |(u₀ + t n • φ) x| * ρ x := by
      refine intervalIntegral.integral_congr fun x _ => ?_
      simp [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [← hIn] at hm
    have hsub : μ * (I n ^ 2 - 1) ≤ Q n - μ := by
      change μ * I n ^ 2 ≤ Q n at hm
      linarith
    have heqL : μ * ((I n ^ 2 - 1) / t n) = (μ * (I n ^ 2 - 1)) / t n := by ring
    rw [heqL]
    exact div_le_div_of_nonneg_right hsub (ht_pos n).le
  have h2 := le_of_tendsto_of_tendsto hLHS_lim hRHS_lim (Filter.Eventually.of_forall hle)
  linarith

/-- Euler–Lagrange characterization: any normalized minimizer `u₀ ∈ InH1k0 k` of `∫ (u^{(k)})^2`
subject to `∫ |u| ρ = 1` solves `IsEigenpair k ρ u₀ μ` with `μ = ∫_0^1 (u₀^{(k)})^2 > 0`. -/
theorem eigenpair_of_variational_minimizer {k : ℕ} (hk : 1 ≤ k) {ρ u₀ : ℝ → ℝ}
    (hρ_int : IntervalIntegrable ρ volume 0 1)
    (hρ_nn : ∀ᵐ x ∂volume, x ∈ Ioo (0 : ℝ) 1 → 0 ≤ ρ x)
    (hu₀ : InH1k0 k u₀) (hu₀_norm : ∫ x in (0 : ℝ)..1, |u₀ x| * ρ x = 1)
    (hu₀_min : ∀ v : ℝ → ℝ, InH1k0 k v → (∫ x in (0 : ℝ)..1, |v x| * ρ x = 1) →
      ∫ x in (0 : ℝ)..1, (iteratedDerivWithin k u₀ (Icc (0 : ℝ) 1) x) ^ 2 ≤
        ∫ x in (0 : ℝ)..1, (iteratedDerivWithin k v (Icc (0 : ℝ) 1) x) ^ 2) :
    IsEigenpair k ρ u₀ (∫ x in (0 : ℝ)..1, (iteratedDerivWithin k u₀ (Icc (0 : ℝ) 1) x) ^ 2) := by
  let μ := ∫ x in (0 : ℝ)..1, (iteratedDerivWithin k u₀ (Icc (0 : ℝ) 1) x) ^ 2
  have hμ_nn : 0 ≤ μ := intervalIntegral.integral_nonneg zero_le_one_el fun _ _ => sq_nonneg _
  have hμ_pos : 0 < μ := by
    refine lt_of_le_of_ne hμ_nn fun h0 => ?_
    have hu₀_zero := eqOn_zero_of_inH1k0_integral_sq_zero hu₀ h0.symm
    have hint0 : ∫ x in (0 : ℝ)..1, |u₀ x| * ρ x = 0 := by
      have hae : ∀ᵐ x ∂volume, x ∈ uIoc (0 : ℝ) 1 → |u₀ x| * ρ x = 0 :=
        Filter.Eventually.of_forall fun x hx => by
          rw [uIoc_of_le zero_le_one_el] at hx
          have hu0x : u₀ x = 0 := hu₀_zero ⟨hx.1.le, hx.2⟩
          rw [hu0x, abs_zero, zero_mul]
      rw [intervalIntegral.integral_congr_ae hae, intervalIntegral.integral_zero]
    linarith
  have hmin_all : ∀ w : ℝ → ℝ, InH1k0 k w →
      μ * (∫ x in (0 : ℝ)..1, |w x| * ρ x) ^ 2 ≤
        ∫ x in (0 : ℝ)..1, (iteratedDerivWithin k w (Icc (0 : ℝ) 1) x) ^ 2 := by
    intro w hw
    by_cases hIw : ∫ x in (0 : ℝ)..1, |w x| * ρ x = 0
    · rw [hIw, sq, mul_zero, mul_zero]
      exact intervalIntegral.integral_nonneg zero_le_one_el fun _ _ => sq_nonneg _
    · have hIw_nn : 0 ≤ ∫ x in (0 : ℝ)..1, |w x| * ρ x :=
        integral_abs_mul_nonneg hρ_int hρ_nn (hw.continuousOn_iteratedDeriv hk)
      have hIw_pos : 0 < ∫ x in (0 : ℝ)..1, |w x| * ρ x := lt_of_le_of_ne hIw_nn (Ne.symm hIw)
      let v : ℝ → ℝ := (∫ x in (0 : ℝ)..1, |w x| * ρ x)⁻¹ • w
      have hv_inH1 : InH1k0 k v := hw.smul _
      have hv_norm : ∫ x in (0 : ℝ)..1, |v x| * ρ x = 1 := by
        have heq : (fun x => |v x| * ρ x) =
            fun x => (∫ y in (0 : ℝ)..1, |w y| * ρ y)⁻¹ * (|w x| * ρ x) := by
          ext x
          simp only [v, Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_pos (inv_pos.mpr hIw_pos)]
          ring
        rw [heq, intervalIntegral.integral_const_mul, inv_mul_cancel₀ hIw_pos.ne']
      have hmin_v := hu₀_min v hv_inH1 hv_norm
      have hv_deriv : (fun x => (iteratedDerivWithin k v (Icc (0 : ℝ) 1) x) ^ 2) =
          fun x => ((∫ y in (0 : ℝ)..1, |w y| * ρ y)⁻¹) ^ 2 *
            (iteratedDerivWithin k w (Icc (0 : ℝ) 1) x) ^ 2 := by
        ext x
        simp only [v, iteratedDerivWithin_const_smul_field, smul_eq_mul, mul_pow]
      rw [hv_deriv, intervalIntegral.integral_const_mul] at hmin_v
      have hsq_pos : 0 < (∫ y in (0 : ℝ)..1, |w y| * ρ y) ^ 2 := pow_pos hIw_pos 2
      have hmul := mul_le_mul_of_nonneg_left hmin_v hsq_pos.le
      have hcancel : (∫ y in (0 : ℝ)..1, |w y| * ρ y) ^ 2 *
          (((∫ y in (0 : ℝ)..1, |w y| * ρ y)⁻¹) ^ 2 *
            ∫ x in (0 : ℝ)..1, (iteratedDerivWithin k w (Icc (0 : ℝ) 1) x) ^ 2) =
          ∫ x in (0 : ℝ)..1, (iteratedDerivWithin k w (Icc (0 : ℝ) 1) x) ^ 2 := by
        field_simp [hIw_pos.ne']
      change μ * _ ≤ _
      change (∫ y in (0 : ℝ)..1, |w y| * ρ y) ^ 2 * μ ≤ _ at hmul
      rw [mul_comm] at hmul
      exact hmul.trans_eq hcancel
  have hEL : ∀ φ : ℝ → ℝ, InH1k0 k φ →
      ∫ x in (0 : ℝ)..1,
          iteratedDerivWithin k u₀ (Icc (0 : ℝ) 1) x * iteratedDerivWithin k φ (Icc (0 : ℝ) 1) x =
        ∫ x in (0 : ℝ)..1, φ x * (μ * ρ x * Real.sign (u₀ x)) := by
    intro φ hφ
    have h1 := variational_one_sided_ineq hρ_int hu₀ hu₀_norm hmin_all hφ
    have h2 := variational_one_sided_ineq hρ_int hu₀ hu₀_norm hmin_all hφ.neg
    have hφ_cont_icc : ContinuousOn φ (Icc (0 : ℝ) 1) := by
      simpa only [iteratedDerivWithin_zero] using hφ.continuousOn_iteratedDeriv hk
    have hu₀_cont_icc : ContinuousOn u₀ (Icc (0 : ℝ) 1) := by
      simpa only [iteratedDerivWithin_zero] using hu₀.continuousOn_iteratedDeriv hk
    have hint_φρ : IntervalIntegrable (fun x => Real.sign (u₀ x) * φ x * ρ x) volume 0 1 := by
      have heq : (fun x => Real.sign (u₀ x) * φ x * ρ x) =
          fun x => φ x * (1 * ρ x * Real.sign (u₀ x)) := by ext x; ring
      rw [heq]
      have hφ_cont : ContinuousOn φ (uIcc (0 : ℝ) 1) := by
        rw [uIcc_of_le zero_le_one_el]
        exact hφ_cont_icc
      exact (intervalIntegrable_mul_sign hρ_int hu₀_cont_icc 1).continuousOn_mul hφ_cont
    have hint_zero : IntervalIntegrable
        (fun x => (if u₀ x = 0 then |φ x| else 0) * ρ x) volume 0 1 := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one_el]
      have hρ_Ioc : Integrable ρ (volume.restrict (Ioc (0 : ℝ) 1)) :=
        (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one_el).mp hρ_int
      have hu₀_meas : AEMeasurable u₀ (volume.restrict (Ioc (0 : ℝ) 1)) :=
        (hu₀_cont_icc.mono Ioc_subset_Icc_self).aestronglyMeasurable
          measurableSet_Ioc |>.aemeasurable
      have hφ_abs_meas : AEStronglyMeasurable (fun x => |φ x|) (volume.restrict (Ioc (0 : ℝ) 1)) :=
        (hφ_cont_icc.abs.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
      have hm_ind : AEMeasurable (fun x => if u₀ x = 0 then (1 : ℝ) else 0)
          (volume.restrict (Ioc (0 : ℝ) 1)) :=
        (Measurable.ite (measurableSet_eq : MeasurableSet {(0 : ℝ)}) measurable_const
          measurable_const).comp_aemeasurable hu₀_meas
      have h_all : AEStronglyMeasurable (fun x => if u₀ x = 0 then |φ x| else 0)
          (volume.restrict (Ioc (0 : ℝ) 1)) := by
        have heq : (fun x => if u₀ x = 0 then |φ x| else 0) =
            fun x => (if u₀ x = 0 then (1 : ℝ) else 0) * |φ x| := by
          ext x
          split_ifs <;> simp
        rw [heq]
        exact hm_ind.aestronglyMeasurable.mul hφ_abs_meas
      obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hφ_cont_icc
      refine (hρ_Ioc.bdd_mul (c := max M 0) h_all ?_).congr
        (Filter.Eventually.of_forall fun x => ?_)
      · filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
        rw [Real.norm_eq_abs]
        have hφx : |φ x| ≤ M := by simpa only [Real.norm_eq_abs] using hM x (Ioc_subset_Icc_self hx)
        have hbd : |φ x| ≤ max M 0 := hφx.trans (le_max_left M 0)
        split_ifs
        · exact (abs_abs (φ x)).le.trans hbd
        · simpa only [abs_zero] using le_max_right M 0
      · ring
    have hsplit1 : ∫ x in (0 : ℝ)..1,
        ((if u₀ x = 0 then |φ x| else 0) + Real.sign (u₀ x) * φ x) * ρ x =
        (∫ x in (0 : ℝ)..1, (if u₀ x = 0 then |φ x| else 0) * ρ x) +
          ∫ x in (0 : ℝ)..1, Real.sign (u₀ x) * φ x * ρ x := by
      have heq : (fun x => ((if u₀ x = 0 then |φ x| else 0) + Real.sign (u₀ x) * φ x) * ρ x) =
          fun x => (if u₀ x = 0 then |φ x| else 0) * ρ x + Real.sign (u₀ x) * φ x * ρ x := by
        ext x; ring
      rw [heq, intervalIntegral.integral_add hint_zero hint_φρ]
    have hsplit2 : ∫ x in (0 : ℝ)..1,
        ((if u₀ x = 0 then |(-φ) x| else 0) + Real.sign (u₀ x) * (-φ) x) * ρ x =
        (∫ x in (0 : ℝ)..1, (if u₀ x = 0 then |φ x| else 0) * ρ x) -
          ∫ x in (0 : ℝ)..1, Real.sign (u₀ x) * φ x * ρ x := by
      have heq : (fun x =>
          ((if u₀ x = 0 then |(-φ) x| else 0) + Real.sign (u₀ x) * (-φ) x) * ρ x) =
          fun x => (if u₀ x = 0 then |φ x| else 0) * ρ x - Real.sign (u₀ x) * φ x * ρ x := by
        ext x
        simp only [Pi.neg_apply, abs_neg]
        ring
      rw [heq, intervalIntegral.integral_sub hint_zero hint_φρ]
    have hderiv_neg : ∫ x in (0 : ℝ)..1,
        iteratedDerivWithin k u₀ (Icc (0 : ℝ) 1) x * iteratedDerivWithin k (-φ) (Icc (0 : ℝ) 1) x =
        -∫ x in (0 : ℝ)..1,
          iteratedDerivWithin k u₀ (Icc (0 : ℝ) 1) x *
            iteratedDerivWithin k φ (Icc (0 : ℝ) 1) x := by
      have heq : (fun x => iteratedDerivWithin k u₀ (Icc (0 : ℝ) 1) x *
            iteratedDerivWithin k (-φ) (Icc (0 : ℝ) 1) x) =
          fun x => -(iteratedDerivWithin k u₀ (Icc (0 : ℝ) 1) x *
            iteratedDerivWithin k φ (Icc (0 : ℝ) 1) x) := by
        ext x
        rw [iteratedDerivWithin_neg]
        ring
      rw [heq, intervalIntegral.integral_neg]
    have hzero_nn : 0 ≤ ∫ x in (0 : ℝ)..1, (if u₀ x = 0 then |φ x| else 0) * ρ x := by
      refine intervalIntegral.integral_nonneg_of_ae_restrict zero_le_one_el ?_
      rw [Filter.EventuallyLE, ae_restrict_iff' measurableSet_Icc]
      filter_upwards [hρ_nn, volume.ae_ne 0, volume.ae_ne 1] with x hρx hx0 hx1 hxIcc
      change 0 ≤ (if u₀ x = 0 then |φ x| else 0) * ρ x
      have hx_oo : x ∈ Ioo (0 : ℝ) 1 :=
        ⟨lt_of_le_of_ne hxIcc.1 hx0.symm, lt_of_le_of_ne hxIcc.2 hx1⟩
      split_ifs
      · exact mul_nonneg (abs_nonneg _) (hρx hx_oo)
      · rw [zero_mul]
    rw [hsplit1, mul_add] at h1
    rw [hsplit2, mul_sub, hderiv_neg] at h2
    change μ * _ + μ * _ ≤ _ at h1
    change μ * _ - μ * _ ≤ _ at h2
    have hmul_le0 : μ * ∫ x in (0 : ℝ)..1, (if u₀ x = 0 then |φ x| else 0) * ρ x ≤ 0 := by linarith
    have hmul_ge0 : 0 ≤ μ * ∫ x in (0 : ℝ)..1, (if u₀ x = 0 then |φ x| else 0) * ρ x :=
      mul_nonneg hμ_pos.le hzero_nn
    have h_zero_eq : ∫ x in (0 : ℝ)..1, (if u₀ x = 0 then |φ x| else 0) * ρ x = 0 :=
      (mul_eq_zero.mp (le_antisymm hmul_le0 hmul_ge0)).resolve_left hμ_pos.ne'
    rw [h_zero_eq, mul_zero, zero_add] at h1
    rw [h_zero_eq, mul_zero, zero_sub] at h2
    have hmain : ∫ x in (0 : ℝ)..1,
        iteratedDerivWithin k u₀ (Icc (0 : ℝ) 1) x * iteratedDerivWithin k φ (Icc (0 : ℝ) 1) x =
        μ * ∫ x in (0 : ℝ)..1, Real.sign (u₀ x) * φ x * ρ x := by
      linarith
    rw [hmain, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun x _ => by ring
  let f : ℝ → ℝ := fun x => μ * ρ x * Real.sign (u₀ x)
  have hf_int : IntervalIntegrable f volume 0 1 :=
    intervalIntegrable_mul_sign hρ_int (hu₀.continuousOn_iteratedDeriv hk) μ
  let w : ℝ → ℝ := explicitBVPSolution k f
  have hw_bvp : IsPolyharmonicBVP k w f := isPolyharmonicBVP_explicitBVPSolution hk hf_int
  have hφ_inH1 : InH1k0 k (u₀ - w) := hu₀.sub hw_bvp.inH1k0
  have hEL_diff := hEL (u₀ - w) hφ_inH1
  have hIBP_diff := integral_iteratedDeriv_mul_polyharmonicBVP hφ_inH1 hw_bvp
  have hae_sub : iteratedDerivWithin k (u₀ - w) (Icc (0 : ℝ) 1) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)]
      fun x => iteratedDerivWithin k u₀ (Icc (0 : ℝ) 1) x -
        iteratedDerivWithin k w (Icc (0 : ℝ) 1) x := by
    have hsub_eq : u₀ - w = u₀ + (-1 : ℝ) • w := by ext x; simp [sub_eq_add_neg]
    rw [hsub_eq]
    filter_upwards [iteratedDerivWithin_Icc_add_smul_ae hu₀ hw_bvp.inH1k0 (-1 : ℝ)] with x hx
    rw [hx]
    ring
  have h_prod1 : IntervalIntegrable (fun x => iteratedDerivWithin k u₀ (Icc (0 : ℝ) 1) x *
      iteratedDerivWithin k (u₀ - w) (Icc (0 : ℝ) 1) x) volume 0 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one_el]
    exact hu₀.memLp_top.integrable_mul hφ_inH1.memLp_top
  have h_prod2 : IntervalIntegrable (fun x => iteratedDerivWithin k (u₀ - w) (Icc (0 : ℝ) 1) x *
      iteratedDerivWithin k w (Icc (0 : ℝ) 1) x) volume 0 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one_el]
    exact hφ_inH1.memLp_top.integrable_mul hw_bvp.inH1k0.memLp_top
  have hsq0 : ∫ x in (0 : ℝ)..1,
      (iteratedDerivWithin k (u₀ - w) (Icc (0 : ℝ) 1) x) ^ 2 = 0 := by
    have hae_sq : ∀ᵐ x ∂volume, x ∈ uIoc (0 : ℝ) 1 →
        (iteratedDerivWithin k (u₀ - w) (Icc (0 : ℝ) 1) x) ^ 2 =
          iteratedDerivWithin k u₀ (Icc (0 : ℝ) 1) x *
              iteratedDerivWithin k (u₀ - w) (Icc (0 : ℝ) 1) x -
            iteratedDerivWithin k (u₀ - w) (Icc (0 : ℝ) 1) x *
              iteratedDerivWithin k w (Icc (0 : ℝ) 1) x := by
      have hae_oo := (ae_restrict_iff' measurableSet_Ioo).mp hae_sub
      filter_upwards [hae_oo, volume.ae_ne 1] with x hx hx1 hmem
      rw [uIoc_of_le zero_le_one_el] at hmem
      have hx_oo : x ∈ Ioo (0 : ℝ) 1 := ⟨hmem.1, lt_of_le_of_ne hmem.2 hx1⟩
      rw [sq, hx hx_oo]
      ring
    rw [intervalIntegral.integral_congr_ae hae_sq,
      intervalIntegral.integral_sub h_prod1 h_prod2, hEL_diff, hIBP_diff, sub_self]
  have hw_eq : EqOn w u₀ (Icc (0 : ℝ) 1) := by
    intro x hx
    have h0 := eqOn_zero_of_inH1k0_integral_sq_zero hφ_inH1 hsq0 hx
    exact (sub_eq_zero.mp h0).symm
  exact ⟨hw_bvp.congr_eqOn hw_eq, hu₀_norm⟩

end Papers.arxiv_2605_25637
