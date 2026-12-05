module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gurkirat Wadhwa, Priyank Sinha, "On
   Analyzing the Conditions for Stability of Opportunistic Supply Chains Under Network Growth",
   arXiv:2601.11566 (v1), https://arxiv.org/abs/2601.11566. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2601_11566.Defs
public import Mathlib.Analysis.Calculus.ImplicitContDiff
public import Mathlib.Analysis.Convex.Deriv

import Papers.arxiv_2601_11566.ModelFormulation
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Pi
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Invertible

/-!
# Profit Sensitivity, Optimal Procurement, and Comparative Statics (`arXiv:2601.11566`, 3.4–3.5)

This module formalizes Sections 3.4 and 3.5 (with Appendix B proofs) of Gurkirat Wadhwa and
Priyank Sinha, *"On Analyzing the Conditions for Stability of Opportunistic Supply Chains Under
Network Growth"* (`arXiv:2601.11566v1`) under standard Lean axioms:

1. **Section 3.4 — Profit sensitivity to trust beliefs**:
   `hasDerivAt_expectedDistributorProfit_belief`, `monotone_expectedDistributorProfit_belief`, and
   `strictMono_expectedDistributorProfit_belief`.
2. **Section 3.5 — Optimal procurement behavior**:
   `procurementObjective`, both the algebraic concavity proof requiring no second derivatives
   (`strictConcaveOn_procurementObjective_of_concave`, `existsUnique_optimalProcurement_of_concave`)
   and Appendix B's twice-differentiable proof (`strictConcaveOn_procurementObjective`,
   `existsUnique_optimalProcurement`), plus `optimalProcurement_interior_foc`,
   `optimalProcurement_interior_foc_iff`, `optimalProcurement_zero_of_deriv_nonpos`, and
   `optimalProcurement_qmax_of_deriv_nonneg`. Here `∃ k ∈ K_j, 0 < B k` reflects
   `B_{jk} ∈ (0, 1)` on a nonempty customer set (`not_unique_optimalProcurement_of_empty_customers`
   shows sharpness).
3. **Section 3.5 — Monotone comparative statics**:
   Global revealed-preference comparative statics (`optimalProcurement_anti_price`,
   `optimalProcurement_mono_belief`) and local `C¹` Implicit Function Theorem comparative statics
   (`comparative_statics_implicit`, `comparative_statics_implicit_from_model`) on arbitrary
   `V : Type*` via restriction of beliefs to `↥K_j → ℝ`.
4. **Intended-domain non-vacuity witness**: `linearMarket_procurement_witness`.

## Source correspondence

Anchored to `output.tex`:
- Section 3.4: Lemma 1 (`\label{lem:beliefs_updated}`, lines 651–693).
- Section 3.5: Theorem 4 (`\label{thm:procurement_utility}`, lines 711–732; App. B 1234–1277) and
  Theorem 5 (`\label{thm:comparative}`, lines 739–753; App. B 1279–1368).

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2601_11566

open Filter MeasureTheory ProbabilityTheory Real
open scoped Topology

/-! ### Private Calculus and Measure Helpers -/

private theorem aestronglyMeasurable_of_hasDerivAt {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {U : Set ℝ} (hU : IsOpen U) {f f' : ℝ → Ω → ℝ} (hf_meas : ∀ q ∈ U, AEStronglyMeasurable (f q) P)
    (hderiv : ∀ᵐ ω ∂P, ∀ q ∈ U, HasDerivAt (fun r ↦ f r ω) (f' q ω) q) {q : ℝ} (hq : q ∈ U) :
    AEStronglyMeasurable (f' q) P := by
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp hU q hq
  let u : ℕ → ℝ := fun n ↦ q + r / ((n : ℝ) + 2)
  have hu_mem : ∀ n : ℕ, u n ∈ U := fun n ↦ hr_sub <| by
    rw [Metric.mem_ball, dist_eq_norm, Real.norm_eq_abs]
    have hden : (1 : ℝ) < (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    simp only [u, add_sub_cancel_left]
    rw [abs_of_pos (div_pos hr_pos (by linarith))]; exact div_lt_self hr_pos hden
  have hu_ne : ∀ n : ℕ, u n ≠ q := fun n ↦ by
    simp only [u, ne_eq, add_eq_left]
    exact ne_of_gt (div_pos hr_pos (by linarith [Nat.cast_nonneg (α := ℝ) n]))
  have hu_tendsto : Tendsto u atTop (𝓝[≠] q) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall hu_ne⟩
    have ht0 : Tendsto (fun n : ℕ ↦ r / ((n : ℝ) + 2)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    simpa [u] using tendsto_const_nhds.add ht0
  have hslope_meas : ∀ n : ℕ, AEStronglyMeasurable (fun ω ↦ slope (fun x ↦ f x ω) q (u n)) P :=
    fun n ↦ by
      have heq : (fun ω ↦ slope (fun x ↦ f x ω) q (u n)) =
          fun ω ↦ (f (u n) ω - f q ω) * (u n - q)⁻¹ := by
        ext ω; rw [slope_def_field, div_eq_mul_inv]
      rw [heq]; exact ((hf_meas (u n) (hu_mem n)).sub (hf_meas q hq)).mul_const _
  refine aestronglyMeasurable_of_tendsto_ae atTop hslope_meas ?_
  filter_upwards [hderiv] with ω hω
  exact (hasDerivAt_iff_tendsto_slope.mp (hω q hq)).comp hu_tendsto

private theorem integral_lt_zero_of_ae {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {f : Ω → ℝ} (hf_int : Integrable f P) (hf_neg : ∀ᵐ ω ∂P, f ω < 0) :
    ∫ ω, f ω ∂P < 0 := by
  have hnn : 0 ≤ᵐ[P] fun ω ↦ -f ω := hf_neg.mono fun _ h ↦ neg_nonneg.mpr h.le
  have hle : 0 ≤ ∫ ω, -f ω ∂P := integral_nonneg_of_ae hnn
  have hneg : ∫ ω, -f ω ∂P = -∫ ω, f ω ∂P := integral_neg f
  by_contra hcon; push Not at hcon
  have hzero : ∫ ω, -f ω ∂P = 0 := le_antisymm (by linarith) hle
  rw [integral_eq_zero_iff_of_nonneg_ae hnn hf_int.neg] at hzero
  obtain ⟨ω, h1, h2⟩ := (hf_neg.and hzero).exists
  simp only [Pi.zero_apply, neg_eq_zero] at h2; linarith

private theorem abs_le_add_one_of_mem_ball {q y : ℝ} (hq : q ∈ Metric.ball y 1) :
    |q| ≤ |y| + 1 := by
  have hdist : |q - y| < 1 := by simpa [Metric.mem_ball, dist_eq_norm, Real.norm_eq_abs] using hq
  have htri : |q| ≤ |q - y| + |y| := by convert abs_add_le (q - y) y using 1; ring_nf
  linarith

private theorem sum_mul_neg_of_nonneg_of_pos {V : Type*} (K_j : Finset V) (B f : V → ℝ)
    (hB_nonneg : ∀ k ∈ K_j, 0 ≤ B k) (hB_pos : ∃ k ∈ K_j, 0 < B k) (hf_neg : ∀ k ∈ K_j, f k < 0) :
    ∑ k ∈ K_j, B k * f k < 0 := by
  classical
  obtain ⟨k₀, hk₀, hBk₀⟩ := hB_pos
  rw [← Finset.add_sum_erase K_j _ hk₀]
  have h1 : B k₀ * f k₀ < 0 := mul_neg_of_pos_of_neg hBk₀ (hf_neg k₀ hk₀)
  have h2 : ∑ k ∈ K_j.erase k₀, B k * f k ≤ 0 := Finset.sum_nonpos fun k hk ↦
    mul_nonpos_of_nonneg_of_nonpos (hB_nonneg k (Finset.erase_subset k₀ K_j hk))
      (hf_neg k (Finset.erase_subset k₀ K_j hk)).le
  linarith

/-! ### Profit Sensitivity to Trust Beliefs -/

private theorem integral_realizedDistributorProfit_update_eq {V Ω : Type*} [DecidableEq V]
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] (K_j : Finset V) {κ : V}
    (hκ : κ ∈ K_j) (B : V → ℝ) (P_resale : V → ℝ → Ω → ℝ) (q_down : V → ℝ) (p_i : ℝ)
    (β_i : ℝ → ℝ) (q_up : ℝ)
    (hInt : ∀ k ∈ K_j, Integrable (fun ω ↦ P_resale k (q_down k) ω * q_down k) P) (b : ℝ) :
    ∫ ω, realizedDistributorProfit K_j (Function.update B κ b) P_resale q_down p_i β_i q_up ω ∂P =
      b * (∫ ω, P_resale κ (q_down κ) ω * q_down κ ∂P) +
        ((∑ k ∈ K_j.erase κ, B k * ∫ ω, P_resale k (q_down k) ω * q_down k ∂P) -
          totalProcurementCost p_i β_i q_up) := by
  rw [integral_realizedDistributorProfit_eq K_j (Function.update B κ b) P_resale q_down p_i β_i
    q_up hInt, expectedDistributorProfit_def, ← Finset.add_sum_erase K_j _ hκ, Function.update_self]
  have hsum :
      ∑ k ∈ K_j.erase κ, Function.update B κ b k * ∫ ω, P_resale k (q_down k) ω * q_down k ∂P =
        ∑ k ∈ K_j.erase κ, B k * ∫ ω, P_resale k (q_down k) ω * q_down k ∂P :=
    Finset.sum_congr rfl fun k hk ↦ by rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)]
  rw [hsum]; ring

/-- The derivative of expected distributor profit with respect to a downstream trust belief `B κ`
(`κ ∈ K_j`) equals the expected downstream resale revenue. -/
theorem hasDerivAt_expectedDistributorProfit_belief {V Ω : Type*} [DecidableEq V]
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] (K_j : Finset V) {κ : V}
    (hκ : κ ∈ K_j) (B : V → ℝ) (P_resale : V → ℝ → Ω → ℝ) (q_down : V → ℝ) (p_i : ℝ)
    (β_i : ℝ → ℝ) (q_up : ℝ)
    (hInt : ∀ k ∈ K_j, Integrable (fun ω ↦ P_resale k (q_down k) ω * q_down k) P) (b₀ : ℝ) :
    HasDerivAt (fun b ↦ ∫ ω, realizedDistributorProfit K_j (Function.update B κ b) P_resale q_down
      p_i β_i q_up ω ∂P) (∫ ω, P_resale κ (q_down κ) ω * q_down κ ∂P) b₀ := by
  let E := ∫ ω, P_resale κ (q_down κ) ω * q_down κ ∂P
  let C := (∑ k ∈ K_j.erase κ, B k * ∫ ω, P_resale k (q_down k) ω * q_down k ∂P) -
    totalProcurementCost p_i β_i q_up
  have heq : (fun b ↦ ∫ ω, realizedDistributorProfit K_j (Function.update B κ b) P_resale q_down
      p_i β_i q_up ω ∂P) = fun b ↦ b * E + C := funext fun b ↦
    integral_realizedDistributorProfit_update_eq K_j hκ B P_resale q_down p_i β_i q_up hInt b
  rw [heq]; simpa [E, C] using ((hasDerivAt_id' b₀).mul_const E).add_const C

/-- Expected distributor profit is nondecreasing in each downstream trust belief `B κ` when
`P_resale κ (q_down κ)` is almost surely nonnegative and `0 ≤ q_down κ`. -/
theorem monotone_expectedDistributorProfit_belief {V Ω : Type*} [DecidableEq V]
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] (K_j : Finset V) {κ : V}
    (hκ : κ ∈ K_j) (B : V → ℝ) (P_resale : V → ℝ → Ω → ℝ) (q_down : V → ℝ) (p_i : ℝ)
    (β_i : ℝ → ℝ) (q_up : ℝ)
    (hInt : ∀ k ∈ K_j, Integrable (fun ω ↦ P_resale k (q_down k) ω * q_down k) P)
    (hP_nonneg : ∀ᵐ ω ∂P, 0 ≤ P_resale κ (q_down κ) ω) (hq_nonneg : 0 ≤ q_down κ) :
    Monotone (fun b ↦ ∫ ω, realizedDistributorProfit K_j (Function.update B κ b) P_resale q_down
      p_i β_i q_up ω ∂P) := by
  refine monotone_of_deriv_nonneg (fun b ↦ (hasDerivAt_expectedDistributorProfit_belief K_j hκ B
    P_resale q_down p_i β_i q_up hInt b).differentiableAt) fun b ↦ ?_
  rw [(hasDerivAt_expectedDistributorProfit_belief K_j hκ B P_resale q_down p_i β_i q_up
    hInt b).deriv]
  exact integral_nonneg_of_ae (hP_nonneg.mono fun _ hω ↦ mul_nonneg hω hq_nonneg)

/-- Expected distributor profit is strictly increasing in downstream trust belief `B κ` whenever
the expected resale revenue `∫ ω, P_resale κ (q_down κ) ω * q_down κ ∂P` is strictly positive. -/
theorem strictMono_expectedDistributorProfit_belief {V Ω : Type*} [DecidableEq V]
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] (K_j : Finset V) {κ : V}
    (hκ : κ ∈ K_j) (B : V → ℝ) (P_resale : V → ℝ → Ω → ℝ) (q_down : V → ℝ) (p_i : ℝ)
    (β_i : ℝ → ℝ) (q_up : ℝ)
    (hInt : ∀ k ∈ K_j, Integrable (fun ω ↦ P_resale k (q_down k) ω * q_down k) P)
    (hExp_pos : 0 < ∫ ω, P_resale κ (q_down κ) ω * q_down κ ∂P) :
    StrictMono (fun b ↦ ∫ ω, realizedDistributorProfit K_j (Function.update B κ b) P_resale q_down
      p_i β_i q_up ω ∂P) :=
  strictMono_of_deriv_pos fun b ↦ by
    rw [(hasDerivAt_expectedDistributorProfit_belief K_j hκ B P_resale q_down p_i β_i q_up
      hInt b).deriv]
    exact hExp_pos

/-! ### Optimal Procurement Behavior -/

/-- The distributor's expected procurement objective
`𝒰_j(q) = ∑_{k ∈ K_j} B_k ∫ ω, P_{jk}(q, ω) q ∂P - (p_i - β_i(q)) q`. -/
def procurementObjective {V Ω : Type*} [MeasurableSpace Ω] (K_j : Finset V) (B : V → ℝ)
    (P_resale : V → ℝ → Ω → ℝ) (P : Measure Ω) (p_i : ℝ) (β_i : ℝ → ℝ) (q : ℝ) : ℝ :=
  (∑ k ∈ K_j, B k * ∫ ω, P_resale k q ω * q ∂P) - totalProcurementCost p_i β_i q

/-- Definitional equation for `procurementObjective`. -/
theorem procurementObjective_def {V Ω : Type*} [MeasurableSpace Ω] (K_j : Finset V) (B : V → ℝ)
    (P_resale : V → ℝ → Ω → ℝ) (P : Measure Ω) (p_i : ℝ) (β_i : ℝ → ℝ) (q : ℝ) :
    procurementObjective K_j B P_resale P p_i β_i q =
      (∑ k ∈ K_j, B k * ∫ ω, P_resale k q ω * q ∂P) - totalProcurementCost p_i β_i q := by rfl

@[simp, grind =]
theorem procurementObjective_apply {V Ω : Type*} [MeasurableSpace Ω] (K_j : Finset V) (B : V → ℝ)
    (P_resale : V → ℝ → Ω → ℝ) (P : Measure Ω) (p_i : ℝ) (β_i : ℝ → ℝ) (q : ℝ) :
    procurementObjective K_j B P_resale P p_i β_i q =
      (∑ k ∈ K_j, B k * ∫ ω, P_resale k q ω * q ∂P) - (p_i - β_i q) * q := by
  rw [procurementObjective_def, totalProcurementCost_apply]

/-- `procurementObjective` agrees with `expectedDistributorProfit` at `q_down = fun _ ↦ q`. -/
theorem procurementObjective_eq_expectedDistributorProfit {V Ω : Type*} [MeasurableSpace Ω]
    (K_j : Finset V) (B : V → ℝ) (P_resale : V → ℝ → Ω → ℝ) (P : Measure Ω) (p_i : ℝ)
    (β_i : ℝ → ℝ) (q : ℝ) :
    procurementObjective K_j B P_resale P p_i β_i q =
      expectedDistributorProfit K_j B (fun k r ↦ ∫ ω, P_resale k r ω * r ∂P)
        (fun _ ↦ q) p_i β_i q := by
  rw [procurementObjective_def, expectedDistributorProfit_def]

private theorem strictConcaveOn_mul_id_of_concaveOn_strictAntiOn {q_max : ℝ} {f : ℝ → ℝ}
    (hf_conc : ConcaveOn ℝ (Set.Icc 0 q_max) f) (hf_anti : StrictAntiOn f (Set.Icc 0 q_max)) :
    StrictConcaveOn ℝ (Set.Icc 0 q_max) (fun q ↦ f q * q) := by
  refine ⟨convex_Icc 0 q_max, fun x hx y hy hxy a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul]
  have hmul_le : (a * f x + b * f y) * (a * x + b * y) ≤ f (a * x + b * y) * (a * x + b * y) :=
    mul_le_mul_of_nonneg_right (hf_conc.2 hx hy ha.le hb.le hab)
      (add_nonneg (mul_nonneg ha.le hx.1) (mul_nonneg hb.le hy.1))
  have hid : (a * f x + b * f y) * (a * x + b * y) -
      (a + b) * (a * (f x * x) + b * (f y * y)) = a * b * (f x - f y) * (y - x) := by ring
  rw [hab, one_mul] at hid
  have hprod_pos : 0 < a * b * (f x - f y) * (y - x) := by
    rcases lt_or_gt_of_ne hxy with hlt | hgt
    · exact mul_pos (mul_pos (mul_pos ha hb) (sub_pos.mpr (hf_anti hx hy hlt))) (sub_pos.mpr hlt)
    · rw [show a * b * (f x - f y) * (y - x) = a * b * (f y - f x) * (x - y) by ring]
      exact mul_pos (mul_pos (mul_pos ha hb) (sub_pos.mpr (hf_anti hy hx hgt))) (sub_pos.mpr hgt)
  linarith

private theorem convexOn_mul_id_of_convexOn_monotoneOn {q_max : ℝ} {c_fn : ℝ → ℝ}
    (hc_conv : ConvexOn ℝ (Set.Icc 0 q_max) c_fn) (hc_mono : MonotoneOn c_fn (Set.Icc 0 q_max)) :
    ConvexOn ℝ (Set.Icc 0 q_max) (fun q ↦ c_fn q * q) := by
  refine ⟨convex_Icc 0 q_max, fun x hx y hy a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul]
  have hmul_le : c_fn (a * x + b * y) * (a * x + b * y) ≤
      (a * c_fn x + b * c_fn y) * (a * x + b * y) :=
    mul_le_mul_of_nonneg_right (hc_conv.2 hx hy ha hb hab)
      (add_nonneg (mul_nonneg ha hx.1) (mul_nonneg hb hy.1))
  have hid : (a + b) * (a * (c_fn x * x) + b * (c_fn y * y)) -
      (a * c_fn x + b * c_fn y) * (a * x + b * y) = a * b * (c_fn y - c_fn x) * (y - x) := by ring
  rw [hab, one_mul] at hid
  have hprod_nn : 0 ≤ a * b * (c_fn y - c_fn x) * (y - x) := by
    rcases le_total x y with hle | hge
    · exact mul_nonneg (mul_nonneg (mul_nonneg ha hb) (sub_nonneg.mpr (hc_mono hx hy hle)))
        (sub_nonneg.mpr hle)
    · rw [show a * b * (c_fn y - c_fn x) * (y - x) = a * b * (c_fn x - c_fn y) * (x - y) by ring]
      exact mul_nonneg (mul_nonneg (mul_nonneg ha hb) (sub_nonneg.mpr (hc_mono hy hx hge)))
        (sub_nonneg.mpr hge)
  linarith

/-- Strict concavity of `procurementObjective` on `[0, q_max]` when each downstream resale price
is almost surely concave and strictly decreasing, `effectiveUnitCost p_i β_i` is nondecreasing and
convex, beliefs are nonnegative, and at least one customer in `K_j` has strictly positive belief. -/
theorem strictConcaveOn_procurementObjective_of_concave {V Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (K_j : Finset V) (B : V → ℝ) {q_max : ℝ}
    (P_resale : V → ℝ → Ω → ℝ) (p_i : ℝ) (β_i : ℝ → ℝ)
    (hB_nonneg : ∀ k ∈ K_j, 0 ≤ B k) (hB_pos : ∃ k ∈ K_j, 0 < B k)
    (hP_int : ∀ k ∈ K_j, ∀ q ∈ Set.Icc 0 q_max, Integrable (P_resale k q) P)
    (hP_anti : ∀ k ∈ K_j, ∀ᵐ ω ∂P, StrictAntiOn (fun q ↦ P_resale k q ω) (Set.Icc 0 q_max))
    (hP_conc : ∀ k ∈ K_j, ∀ᵐ ω ∂P, ConcaveOn ℝ (Set.Icc 0 q_max) (fun q ↦ P_resale k q ω))
    (hc_mono : MonotoneOn (effectiveUnitCost p_i β_i) (Set.Icc 0 q_max))
    (hc_conv : ConvexOn ℝ (Set.Icc 0 q_max) (effectiveUnitCost p_i β_i)) :
    StrictConcaveOn ℝ (Set.Icc 0 q_max) (procurementObjective K_j B P_resale P p_i β_i) := by
  let R : V → ℝ → ℝ := fun k q ↦ ∫ ω, P_resale k q ω * q ∂P
  have hR_sconc : ∀ k ∈ K_j, StrictConcaveOn ℝ (Set.Icc 0 q_max) (R k) := fun k hk ↦ by
    refine ⟨convex_Icc 0 q_max, fun x hx y hy hxy a b ha hb hab ↦ ?_⟩
    simp only [smul_eq_mul]; set z := a * x + b * y
    have hz : z ∈ Set.Icc 0 q_max := (convex_Icc 0 q_max) hx hy ha.le hb.le hab
    have hIx := (hP_int k hk x hx).mul_const x
    have hIy := (hP_int k hk y hy).mul_const y
    have hIz := (hP_int k hk z hz).mul_const z
    have hg_neg : ∀ᵐ ω ∂P,
        (a * (P_resale k x ω * x) + b * (P_resale k y ω * y)) - P_resale k z ω * z < 0 := by
      filter_upwards [hP_conc k hk, hP_anti k hk] with ω hconc hanti
      have hsc := (strictConcaveOn_mul_id_of_concaveOn_strictAntiOn hconc hanti).2
        hx hy hxy ha hb hab
      simp only [smul_eq_mul] at hsc; linarith
    have hsub := integral_sub ((hIx.const_mul a).add (hIy.const_mul b)) hIz
    have hadd := integral_add (hIx.const_mul a) (hIy.const_mul b)
    have hneg := integral_lt_zero_of_ae (((hIx.const_mul a).add (hIy.const_mul b)).sub hIz) hg_neg
    simp only [Pi.add_apply, Pi.sub_apply, integral_const_mul] at hsub hadd hneg; linarith
  have hCost_conv : ConvexOn ℝ (Set.Icc 0 q_max) (totalProcurementCost p_i β_i) := by
    rw [funext (totalProcurementCost_def p_i β_i)]
    exact convexOn_mul_id_of_convexOn_monotoneOn hc_conv hc_mono
  refine ⟨convex_Icc 0 q_max, fun x hx y hy hxy a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul, procurementObjective_def]; set z := a * x + b * y
  have hd_neg : ∑ k ∈ K_j, B k * ((a * R k x + b * R k y) - R k z) < 0 :=
    sum_mul_neg_of_nonneg_of_pos K_j B (fun k ↦ (a * R k x + b * R k y) - R k z) hB_nonneg hB_pos
      fun k hk ↦ by
        have h := (hR_sconc k hk).2 hx hy hxy ha hb hab; simp only [smul_eq_mul] at h; linarith
  have hsum_id : ∑ k ∈ K_j, B k * ((a * R k x + b * R k y) - R k z) =
      a * (∑ k ∈ K_j, B k * R k x) + b * (∑ k ∈ K_j, B k * R k y) - ∑ k ∈ K_j, B k * R k z := by
    simp_rw [mul_sub, mul_add, mul_left_comm _ a, mul_left_comm _ b, Finset.sum_sub_distrib,
      Finset.sum_add_distrib, ← Finset.mul_sum]
  have hcost := hCost_conv.2 hx hy ha.le hb.le hab; simp only [smul_eq_mul] at hcost; linarith

/-- Existence and uniqueness of an optimal procurement quantity `q_star ∈ [0, q_max]` under
pathwise concavity, strict antitonicity, continuity, and integrability of resale prices together
with continuity, monotonicity, and convexity of `effectiveUnitCost p_i β_i`. -/
theorem existsUnique_optimalProcurement_of_concave {V Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (K_j : Finset V) (B : V → ℝ) {q_max : ℝ}
    (hqmax : 0 ≤ q_max) (P_resale : V → ℝ → Ω → ℝ) (p_i : ℝ) (β_i : ℝ → ℝ)
    (hB_nonneg : ∀ k ∈ K_j, 0 ≤ B k) (hB_pos : ∃ k ∈ K_j, 0 < B k)
    (hP_int : ∀ k ∈ K_j, ∀ q ∈ Set.Icc 0 q_max, Integrable (P_resale k q) P)
    (hP_cont : ∀ k ∈ K_j, ∀ᵐ ω ∂P, ContinuousOn (fun q ↦ P_resale k q ω) (Set.Icc 0 q_max))
    (hP_anti : ∀ k ∈ K_j, ∀ᵐ ω ∂P, StrictAntiOn (fun q ↦ P_resale k q ω) (Set.Icc 0 q_max))
    (hP_conc : ∀ k ∈ K_j, ∀ᵐ ω ∂P, ConcaveOn ℝ (Set.Icc 0 q_max) (fun q ↦ P_resale k q ω))
    (hc_cont : ContinuousOn (effectiveUnitCost p_i β_i) (Set.Icc 0 q_max))
    (hc_mono : MonotoneOn (effectiveUnitCost p_i β_i) (Set.Icc 0 q_max))
    (hc_conv : ConvexOn ℝ (Set.Icc 0 q_max) (effectiveUnitCost p_i β_i)) :
    ∃! q_star ∈ Set.Icc 0 q_max,
      IsMaxOn (procurementObjective K_j B P_resale P p_i β_i) (Set.Icc 0 q_max) q_star := by
  have hConc := strictConcaveOn_procurementObjective_of_concave K_j B P_resale p_i β_i
    hB_nonneg hB_pos hP_int hP_anti hP_conc hc_mono hc_conv
  have h0_mem : (0 : ℝ) ∈ Set.Icc 0 q_max := ⟨le_rfl, hqmax⟩
  have hmax_mem : q_max ∈ Set.Icc 0 q_max := ⟨hqmax, le_rfl⟩
  have hR_cont : ∀ k ∈ K_j, ContinuousOn (fun q ↦ ∫ ω, P_resale k q ω * q ∂P) (Set.Icc 0 q_max) :=
    fun k hk ↦ by
      let bound : Ω → ℝ := fun ω ↦ (‖P_resale k 0 ω‖ + ‖P_resale k q_max ω‖) * q_max
      refine continuousOn_of_dominated
        (fun q hq ↦ ((hP_int k hk q hq).aestronglyMeasurable).mul_const q) (fun q hq ↦ ?_)
        ((((hP_int k hk 0 h0_mem).norm).add ((hP_int k hk q_max hmax_mem).norm)).mul_const q_max) ?_
      · filter_upwards [hP_anti k hk] with ω hanti
        have hle0 : P_resale k q ω ≤ P_resale k 0 ω :=
          hq.1.eq_or_lt.elim (fun h ↦ h ▸ le_rfl) fun hlt ↦ (hanti h0_mem hq hlt).le
        have hge_max : P_resale k q_max ω ≤ P_resale k q ω :=
          hq.2.eq_or_lt.elim (fun h ↦ h ▸ le_rfl) fun hlt ↦ (hanti hq hmax_mem hlt).le
        have habs : |P_resale k q ω| ≤ |P_resale k 0 ω| + |P_resale k q_max ω| :=
          abs_le.mpr
            ⟨by linarith [neg_abs_le (P_resale k 0 ω), neg_abs_le (P_resale k q_max ω),
              abs_nonneg (P_resale k 0 ω), abs_nonneg (P_resale k q_max ω)],
             by linarith [le_abs_self (P_resale k 0 ω), le_abs_self (P_resale k q_max ω),
              abs_nonneg (P_resale k 0 ω), abs_nonneg (P_resale k q_max ω)]⟩
        simp only [Pi.add_apply, Real.norm_eq_abs, abs_mul, abs_of_nonneg hq.1]
        exact mul_le_mul habs hq.2 hq.1 (by positivity)
      · filter_upwards [hP_cont k hk] with ω hcont; exact hcont.mul continuousOn_id
  have hCont : ContinuousOn (procurementObjective K_j B P_resale P p_i β_i) (Set.Icc 0 q_max) := by
    have heq : procurementObjective K_j B P_resale P p_i β_i = fun q ↦
        (∑ k ∈ K_j, B k * ∫ ω, P_resale k q ω * q ∂P) - effectiveUnitCost p_i β_i q * q := by
      ext q; rw [procurementObjective_def, totalProcurementCost_def]
    rw [heq]
    exact (continuousOn_finsetSum K_j fun k hk ↦ continuousOn_const.mul (hR_cont k hk)).sub
      (hc_cont.mul continuousOn_id)
  obtain ⟨q_star, hq_mem, hq_max⟩ :=
    isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr hqmax) hCont
  exact ⟨q_star, ⟨hq_mem, hq_max⟩,
    fun q' ⟨hq'_mem, hq'_max⟩ ↦ hConc.eq_of_isMaxOn hq'_max hq_max hq'_mem hq_mem⟩

/-- First-order differentiation under the expectation for `q ↦ ∫ ω, P_k q ω * q ∂P`. -/
theorem hasDerivAt_expectedResaleRevenue {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {U : Set ℝ} (hU : IsOpen U) {P_k P'_k : ℝ → Ω → ℝ} {bound₀ bound₁ : Ω → ℝ}
    (hP_meas : ∀ q ∈ U, AEStronglyMeasurable (P_k q) P)
    (hInt₀ : Integrable bound₀ P) (hInt₁ : Integrable bound₁ P)
    (hBound₀ : ∀ᵐ ω ∂P, ∀ q ∈ U, ‖P_k q ω‖ ≤ bound₀ ω)
    (hBound₁ : ∀ᵐ ω ∂P, ∀ q ∈ U, ‖P'_k q ω‖ ≤ bound₁ ω)
    (hDeriv₁ : ∀ᵐ ω ∂P, ∀ q ∈ U, HasDerivAt (fun r ↦ P_k r ω) (P'_k q ω) q)
    {y : ℝ} (hy : y ∈ U) :
    Integrable (fun ω ↦ P'_k y ω * y + P_k y ω) P ∧
      HasDerivAt (fun q ↦ ∫ ω, P_k q ω * q ∂P) (∫ ω, (P'_k y ω * y + P_k y ω) ∂P) y := by
  let s : Set ℝ := U ∩ Metric.ball y 1
  have hs_nhds : s ∈ 𝓝 y := Filter.inter_mem (hU.mem_nhds hy) (Metric.ball_mem_nhds y one_pos)
  have hF_meas : ∀ᶠ q in 𝓝 y, AEStronglyMeasurable (fun ω ↦ P_k q ω * q) P :=
    Filter.Eventually.mono (hU.mem_nhds hy) fun q hq ↦ (hP_meas q hq).mul_const q
  have hF_int : Integrable (fun ω ↦ P_k y ω * y) P := by
    refine Integrable.mono' (hInt₀.mul_const |y|) ((hP_meas y hy).mul_const y) ?_
    filter_upwards [hBound₀] with ω hω
    simpa [Real.norm_eq_abs, abs_mul] using mul_le_mul_of_nonneg_right (hω y hy) (abs_nonneg y)
  have hP'_meas := aestronglyMeasurable_of_hasDerivAt hU hP_meas hDeriv₁ hy
  have h_bound :
      ∀ᵐ ω ∂P, ∀ q ∈ s, ‖P'_k q ω * q + P_k q ω‖ ≤ bound₁ ω * (|y| + 1) + bound₀ ω := by
    filter_upwards [hBound₀, hBound₁] with ω h0 h1 q hq
    have hq_abs := abs_le_add_one_of_mem_ball hq.2
    calc ‖P'_k q ω * q + P_k q ω‖ ≤ ‖P'_k q ω * q‖ + ‖P_k q ω‖ := norm_add_le _ _
      _ = ‖P'_k q ω‖ * |q| + ‖P_k q ω‖ := by simp [Real.norm_eq_abs]
      _ ≤ bound₁ ω * (|y| + 1) + bound₀ ω := by
          gcongr; exacts [(norm_nonneg _).trans (h1 q hq.1), h1 q hq.1, h0 q hq.1]
  have h_diff : ∀ᵐ ω ∂P, ∀ q ∈ s, HasDerivAt (fun r ↦ P_k r ω * r) (P'_k q ω * q + P_k q ω) q := by
    filter_upwards [hDeriv₁] with ω hω q hq
    simpa only [mul_one] using (hω q hq.1).fun_mul (hasDerivAt_id' q)
  exact hasDerivAt_integral_of_dominated_loc_of_deriv_le hs_nhds hF_meas hF_int
    ((hP'_meas.mul_const y).add (hP_meas y hy)) h_bound
    ((hInt₁.mul_const (|y| + 1)).add hInt₀) h_diff

/-- Second-order differentiation under the expectation for `q ↦ ∫ ω, P_k q ω * q ∂P`. -/
theorem hasDerivAt_deriv_expectedResaleRevenue {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {U : Set ℝ} (hU : IsOpen U) {P_k P'_k P''_k : ℝ → Ω → ℝ} {bound₀ bound₁ bound₂ : Ω → ℝ}
    (hP_meas : ∀ q ∈ U, AEStronglyMeasurable (P_k q) P)
    (hInt₀ : Integrable bound₀ P) (hInt₁ : Integrable bound₁ P) (hInt₂ : Integrable bound₂ P)
    (hBound₀ : ∀ᵐ ω ∂P, ∀ q ∈ U, ‖P_k q ω‖ ≤ bound₀ ω)
    (hBound₁ : ∀ᵐ ω ∂P, ∀ q ∈ U, ‖P'_k q ω‖ ≤ bound₁ ω)
    (hBound₂ : ∀ᵐ ω ∂P, ∀ q ∈ U, ‖P''_k q ω‖ ≤ bound₂ ω)
    (hDeriv₁ : ∀ᵐ ω ∂P, ∀ q ∈ U, HasDerivAt (fun r ↦ P_k r ω) (P'_k q ω) q)
    (hDeriv₂ : ∀ᵐ ω ∂P, ∀ q ∈ U, HasDerivAt (fun r ↦ P'_k r ω) (P''_k q ω) q)
    {y : ℝ} (hy : y ∈ U) :
    Integrable (fun ω ↦ P''_k y ω * y + 2 * P'_k y ω) P ∧
      HasDerivAt (deriv (fun q ↦ ∫ ω, P_k q ω * q ∂P))
        (∫ ω, (P''_k y ω * y + 2 * P'_k y ω) ∂P) y := by
  have hP'_meas : ∀ q ∈ U, AEStronglyMeasurable (P'_k q) P :=
    fun q hq ↦ aestronglyMeasurable_of_hasDerivAt hU hP_meas hDeriv₁ hq
  have hP''_meas := aestronglyMeasurable_of_hasDerivAt hU hP'_meas hDeriv₂ hy
  let F₂ : ℝ → Ω → ℝ := fun q ω ↦ P'_k q ω * q + P_k q ω
  let F₂' : ℝ → Ω → ℝ := fun q ω ↦ P''_k q ω * q + 2 * P'_k q ω
  let s : Set ℝ := U ∩ Metric.ball y 1
  have hs_nhds : s ∈ 𝓝 y := Filter.inter_mem (hU.mem_nhds hy) (Metric.ball_mem_nhds y one_pos)
  have hF₂_meas : ∀ᶠ q in 𝓝 y, AEStronglyMeasurable (F₂ q) P :=
    Filter.Eventually.mono (hU.mem_nhds hy) fun q hq ↦
      ((hP'_meas q hq).mul_const q).add (hP_meas q hq)
  have hF₂_int := (hasDerivAt_expectedResaleRevenue hU hP_meas hInt₀ hInt₁ hBound₀ hBound₁
    hDeriv₁ hy).1
  have h_bound : ∀ᵐ ω ∂P, ∀ q ∈ s, ‖F₂' q ω‖ ≤ bound₂ ω * (|y| + 1) + 2 * bound₁ ω := by
    filter_upwards [hBound₁, hBound₂] with ω h1 h2 q hq
    have hq_abs := abs_le_add_one_of_mem_ball hq.2
    calc ‖P''_k q ω * q + 2 * P'_k q ω‖
        ≤ ‖P''_k q ω * q‖ + ‖(2 : ℝ) * P'_k q ω‖ := norm_add_le _ _
      _ = ‖P''_k q ω‖ * |q| + 2 * ‖P'_k q ω‖ := by simp [Real.norm_eq_abs]
      _ ≤ bound₂ ω * (|y| + 1) + 2 * bound₁ ω := by
          gcongr; exacts [(norm_nonneg _).trans (h2 q hq.1), h2 q hq.1, h1 q hq.1]
  have h_diff : ∀ᵐ ω ∂P, ∀ q ∈ s, HasDerivAt (F₂ · ω) (F₂' q ω) q := by
    filter_upwards [hDeriv₁, hDeriv₂] with ω h1 h2 q hq
    convert ((h2 q hq.1).fun_mul (hasDerivAt_id' q)).fun_add (h1 q hq.1) using 1; ring
  obtain ⟨hInt_sec, hDeriv_sec⟩ := hasDerivAt_integral_of_dominated_loc_of_deriv_le hs_nhds hF₂_meas
    hF₂_int ((hP''_meas.mul_const y).add ((hP'_meas y hy).const_mul 2)) h_bound
    ((hInt₂.mul_const (|y| + 1)).add (hInt₁.const_mul 2)) h_diff
  refine ⟨hInt_sec, hDeriv_sec.congr_of_eventuallyEq ?_⟩
  filter_upwards [hU.mem_nhds hy] with q hq
  exact (hasDerivAt_expectedResaleRevenue hU hP_meas hInt₀ hInt₁ hBound₀ hBound₁ hDeriv₁ hq).2.deriv

/-- Strict negativity of the second derivative of expected resale revenue on `[0, q_max]` when
`P'_k < 0` and `P''_k ≤ 0` almost surely under a probability measure `P`. -/
theorem deriv2_expectedResaleRevenue_lt_zero {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {q_max : ℝ} {U : Set ℝ} (hU : IsOpen U) (hIU : Set.Icc 0 q_max ⊆ U)
    {P_k P'_k P''_k : ℝ → Ω → ℝ} {bound₀ bound₁ bound₂ : Ω → ℝ}
    (hP_meas : ∀ q ∈ U, AEStronglyMeasurable (P_k q) P)
    (hInt₀ : Integrable bound₀ P) (hInt₁ : Integrable bound₁ P) (hInt₂ : Integrable bound₂ P)
    (hBound₀ : ∀ᵐ ω ∂P, ∀ q ∈ U, ‖P_k q ω‖ ≤ bound₀ ω)
    (hBound₁ : ∀ᵐ ω ∂P, ∀ q ∈ U, ‖P'_k q ω‖ ≤ bound₁ ω)
    (hBound₂ : ∀ᵐ ω ∂P, ∀ q ∈ U, ‖P''_k q ω‖ ≤ bound₂ ω)
    (hDeriv₁ : ∀ᵐ ω ∂P, ∀ q ∈ U, HasDerivAt (fun r ↦ P_k r ω) (P'_k q ω) q)
    (hDeriv₂ : ∀ᵐ ω ∂P, ∀ q ∈ U, HasDerivAt (fun r ↦ P'_k r ω) (P''_k q ω) q)
    (hP'_neg : ∀ q ∈ Set.Icc 0 q_max, ∀ᵐ ω ∂P, P'_k q ω < 0)
    (hP''_nonpos : ∀ q ∈ Set.Icc 0 q_max, ∀ᵐ ω ∂P, P''_k q ω ≤ 0)
    {q : ℝ} (hq : q ∈ Set.Icc 0 q_max) :
    deriv^[2] (fun r ↦ ∫ ω, P_k r ω * r ∂P) q < 0 := by
  obtain ⟨hInt_sec, hDeriv_sec⟩ := hasDerivAt_deriv_expectedResaleRevenue hU hP_meas hInt₀ hInt₁
    hInt₂ hBound₀ hBound₁ hBound₂ hDeriv₁ hDeriv₂ (hIU hq)
  change deriv (deriv (fun r ↦ ∫ ω, P_k r ω * r ∂P)) q < 0
  rw [hDeriv_sec.deriv]; refine integral_lt_zero_of_ae hInt_sec ?_
  filter_upwards [hP'_neg q hq, hP''_nonpos q hq] with ω h1 h2
  linarith [mul_nonpos_of_nonpos_of_nonneg h2 hq.1]

/-- First derivative of `totalProcurementCost p_i β_i`. -/
theorem hasDerivAt_totalProcurementCost {p_i : ℝ} {β_i : ℝ → ℝ} {q : ℝ}
    (hc₁ : DifferentiableAt ℝ (effectiveUnitCost p_i β_i) q) :
    HasDerivAt (totalProcurementCost p_i β_i)
      (deriv (effectiveUnitCost p_i β_i) q * q + effectiveUnitCost p_i β_i q) q := by
  rw [funext (totalProcurementCost_def p_i β_i)]
  simpa only [mul_one] using hc₁.hasDerivAt.fun_mul (hasDerivAt_id' q)

private theorem hasDerivAt_deriv_totalProcurementCost {U : Set ℝ} (hU : IsOpen U) {p_i : ℝ}
    {β_i : ℝ → ℝ} (hc₁ : ∀ q ∈ U, DifferentiableAt ℝ (effectiveUnitCost p_i β_i) q)
    (hc₂ : ∀ q ∈ U, DifferentiableAt ℝ (deriv (effectiveUnitCost p_i β_i)) q)
    {q : ℝ} (hqU : q ∈ U) :
    HasDerivAt (deriv (totalProcurementCost p_i β_i))
      (deriv^[2] (effectiveUnitCost p_i β_i) q * q +
        2 * deriv (effectiveUnitCost p_i β_i) q) q := by
  have hprod :
      HasDerivAt (fun r ↦ deriv (effectiveUnitCost p_i β_i) r * r + effectiveUnitCost p_i β_i r)
        (deriv^[2] (effectiveUnitCost p_i β_i) q * q +
          2 * deriv (effectiveUnitCost p_i β_i) q) q := by
    convert ((hc₂ q hqU).hasDerivAt.fun_mul (hasDerivAt_id' q)).fun_add (hc₁ q hqU).hasDerivAt
      using 1
    change deriv (deriv (effectiveUnitCost p_i β_i)) q * q +
        2 * deriv (effectiveUnitCost p_i β_i) q = _
    ring
  refine hprod.congr_of_eventuallyEq ?_
  filter_upwards [hU.mem_nhds hqU] with r hr
  exact (hasDerivAt_totalProcurementCost (hc₁ r hr)).deriv

/-- Nonnegativity of `deriv^[2] (totalProcurementCost p_i β_i)` on `[0, q_max]` when the first and
second derivatives of `effectiveUnitCost p_i β_i` are nonnegative. -/
theorem deriv2_totalProcurementCost_nonneg {q_max : ℝ} {U : Set ℝ} (hU : IsOpen U)
    (hIU : Set.Icc 0 q_max ⊆ U) {p_i : ℝ} {β_i : ℝ → ℝ}
    (hc₁ : ∀ q ∈ U, DifferentiableAt ℝ (effectiveUnitCost p_i β_i) q)
    (hc₂ : ∀ q ∈ U, DifferentiableAt ℝ (deriv (effectiveUnitCost p_i β_i)) q)
    (hc'_nonneg : ∀ q ∈ Set.Icc 0 q_max, 0 ≤ deriv (effectiveUnitCost p_i β_i) q)
    (hc''_nonneg : ∀ q ∈ Set.Icc 0 q_max, 0 ≤ deriv^[2] (effectiveUnitCost p_i β_i) q)
    {q : ℝ} (hq : q ∈ Set.Icc 0 q_max) :
    0 ≤ deriv^[2] (totalProcurementCost p_i β_i) q := by
  change 0 ≤ deriv (deriv (totalProcurementCost p_i β_i)) q
  rw [(hasDerivAt_deriv_totalProcurementCost hU hc₁ hc₂ (hIU hq)).deriv]
  exact add_nonneg (mul_nonneg (hc''_nonneg q hq) hq.1) (mul_nonneg two_pos.le (hc'_nonneg q hq))

/-- First derivative of `procurementObjective` on an open set `U`. -/
theorem hasDerivAt_procurementObjective {V Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (K_j : Finset V) (B : V → ℝ) {U : Set ℝ} (hU : IsOpen U) {P_resale P'_resale : V → ℝ → Ω → ℝ}
    {bound₀ bound₁ : V → Ω → ℝ} {p_i : ℝ} {β_i : ℝ → ℝ}
    (hP_meas : ∀ k ∈ K_j, ∀ q ∈ U, AEStronglyMeasurable (P_resale k q) P)
    (hInt₀ : ∀ k ∈ K_j, Integrable (bound₀ k) P) (hInt₁ : ∀ k ∈ K_j, Integrable (bound₁ k) P)
    (hBound₀ : ∀ k ∈ K_j, ∀ᵐ ω ∂P, ∀ q ∈ U, ‖P_resale k q ω‖ ≤ bound₀ k ω)
    (hBound₁ : ∀ k ∈ K_j, ∀ᵐ ω ∂P, ∀ q ∈ U, ‖P'_resale k q ω‖ ≤ bound₁ k ω)
    (hDeriv₁ : ∀ k ∈ K_j, ∀ᵐ ω ∂P, ∀ q ∈ U,
      HasDerivAt (fun r ↦ P_resale k r ω) (P'_resale k q ω) q)
    (hc₁ : ∀ q ∈ U, DifferentiableAt ℝ (effectiveUnitCost p_i β_i) q) {q : ℝ} (hq : q ∈ U) :
    HasDerivAt (procurementObjective K_j B P_resale P p_i β_i)
      ((∑ k ∈ K_j, B k * deriv (fun r ↦ ∫ ω, P_resale k r ω * r ∂P) q) -
        (deriv (effectiveUnitCost p_i β_i) q * q + effectiveUnitCost p_i β_i q)) q := by
  rw [funext (procurementObjective_def K_j B P_resale P p_i β_i)]
  refine (HasDerivAt.fun_sum fun k hk ↦ ?_).fun_sub (hasDerivAt_totalProcurementCost (hc₁ q hq))
  have hk_d := (hasDerivAt_expectedResaleRevenue hU (hP_meas k hk) (hInt₀ k hk) (hInt₁ k hk)
    (hBound₀ k hk) (hBound₁ k hk) (hDeriv₁ k hk) hq).2
  rw [← hk_d.deriv] at hk_d; exact hk_d.const_mul (B k)

/-- Second-derivative proof of strict concavity of `procurementObjective` on `[0, q_max]` when all
beliefs are nonnegative and at least one customer in `K_j` has strictly positive belief. -/
theorem strictConcaveOn_procurementObjective {V Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (K_j : Finset V) (B : V → ℝ) {q_max : ℝ} {U : Set ℝ}
    (hU : IsOpen U) (hIU : Set.Icc 0 q_max ⊆ U)
    (P_resale P'_resale P''_resale : V → ℝ → Ω → ℝ) (bound₀ bound₁ bound₂ : V → Ω → ℝ)
    (p_i : ℝ) (β_i : ℝ → ℝ) (hB_nonneg : ∀ k ∈ K_j, 0 ≤ B k) (hB_pos : ∃ k ∈ K_j, 0 < B k)
    (hP_meas : ∀ k ∈ K_j, ∀ q ∈ U, AEStronglyMeasurable (P_resale k q) P)
    (hInt₀ : ∀ k ∈ K_j, Integrable (bound₀ k) P) (hInt₁ : ∀ k ∈ K_j, Integrable (bound₁ k) P)
    (hInt₂ : ∀ k ∈ K_j, Integrable (bound₂ k) P)
    (hBound₀ : ∀ k ∈ K_j, ∀ᵐ ω ∂P, ∀ q ∈ U, ‖P_resale k q ω‖ ≤ bound₀ k ω)
    (hBound₁ : ∀ k ∈ K_j, ∀ᵐ ω ∂P, ∀ q ∈ U, ‖P'_resale k q ω‖ ≤ bound₁ k ω)
    (hBound₂ : ∀ k ∈ K_j, ∀ᵐ ω ∂P, ∀ q ∈ U, ‖P''_resale k q ω‖ ≤ bound₂ k ω)
    (hDeriv₁ : ∀ k ∈ K_j, ∀ᵐ ω ∂P, ∀ q ∈ U,
      HasDerivAt (fun r ↦ P_resale k r ω) (P'_resale k q ω) q)
    (hDeriv₂ : ∀ k ∈ K_j, ∀ᵐ ω ∂P, ∀ q ∈ U,
      HasDerivAt (fun r ↦ P'_resale k r ω) (P''_resale k q ω) q)
    (hP'_neg : ∀ k ∈ K_j, ∀ q ∈ Set.Icc 0 q_max, ∀ᵐ ω ∂P, P'_resale k q ω < 0)
    (hP''_nonpos : ∀ k ∈ K_j, ∀ q ∈ Set.Icc 0 q_max, ∀ᵐ ω ∂P, P''_resale k q ω ≤ 0)
    (hc₁ : ∀ q ∈ U, DifferentiableAt ℝ (effectiveUnitCost p_i β_i) q)
    (hc₂ : ∀ q ∈ U, DifferentiableAt ℝ (deriv (effectiveUnitCost p_i β_i)) q)
    (hc'_nonneg : ∀ q ∈ Set.Icc 0 q_max, 0 ≤ deriv (effectiveUnitCost p_i β_i) q)
    (hc''_nonneg : ∀ q ∈ Set.Icc 0 q_max, 0 ≤ deriv^[2] (effectiveUnitCost p_i β_i) q) :
    StrictConcaveOn ℝ (Set.Icc 0 q_max) (procurementObjective K_j B P_resale P p_i β_i) := by
  refine strictConcaveOn_of_deriv2_neg' (convex_Icc 0 q_max) (fun q hq ↦
    (hasDerivAt_procurementObjective K_j B hU hP_meas hInt₀ hInt₁ hBound₀ hBound₁ hDeriv₁ hc₁
      (hIU hq)).continuousAt.continuousWithinAt) fun q hq ↦ ?_
  have heq_d : ∀ r ∈ U, deriv (procurementObjective K_j B P_resale P p_i β_i) r =
      (∑ k ∈ K_j, B k * deriv (fun s ↦ ∫ ω, P_resale k s ω * s ∂P) r) -
        deriv (totalProcurementCost p_i β_i) r := fun r hr ↦ by
    rw [(hasDerivAt_procurementObjective K_j B hU hP_meas hInt₀ hInt₁ hBound₀ hBound₁
      hDeriv₁ hc₁ hr).deriv, (hasDerivAt_totalProcurementCost (hc₁ r hr)).deriv]
  have hsum_d : HasDerivAt (fun r ↦ ∑ k ∈ K_j, B k * deriv (fun s ↦ ∫ ω, P_resale k s ω * s ∂P) r)
      (∑ k ∈ K_j, B k * deriv^[2] (fun s ↦ ∫ ω, P_resale k s ω * s ∂P) q) q := by
    refine HasDerivAt.fun_sum fun k hk ↦ ?_
    have hdk := (hasDerivAt_deriv_expectedResaleRevenue hU (hP_meas k hk) (hInt₀ k hk)
      (hInt₁ k hk) (hInt₂ k hk) (hBound₀ k hk) (hBound₁ k hk) (hBound₂ k hk)
      (hDeriv₁ k hk) (hDeriv₂ k hk) (hIU hq)).2
    rw [← hdk.deriv] at hdk; exact hdk.const_mul (B k)
  have hcost_d := hasDerivAt_deriv_totalProcurementCost hU hc₁ hc₂ (hIU hq)
  rw [← hcost_d.deriv] at hcost_d
  have hD2 := (hsum_d.fun_sub hcost_d).congr_of_eventuallyEq
    (Filter.Eventually.mono (hU.mem_nhds (hIU hq)) heq_d)
  have hRev_neg := sum_mul_neg_of_nonneg_of_pos K_j B
    (fun k ↦ deriv^[2] (fun s ↦ ∫ ω, P_resale k s ω * s ∂P) q) hB_nonneg hB_pos
    fun k hk ↦ deriv2_expectedResaleRevenue_lt_zero hU hIU (hP_meas k hk) (hInt₀ k hk)
      (hInt₁ k hk) (hInt₂ k hk) (hBound₀ k hk) (hBound₁ k hk) (hBound₂ k hk)
      (hDeriv₁ k hk) (hDeriv₂ k hk) (hP'_neg k hk) (hP''_nonpos k hk) hq
  have hCost_nn : 0 ≤ deriv (deriv (totalProcurementCost p_i β_i)) q :=
    deriv2_totalProcurementCost_nonneg hU hIU hc₁ hc₂ hc'_nonneg hc''_nonneg hq
  change deriv (deriv (procurementObjective K_j B P_resale P p_i β_i)) q < 0
  rw [hD2.deriv]; linarith

/-- Existence and uniqueness of an optimal procurement quantity `q_star ∈ [0, q_max]` under
twice-differentiable resale-price and procurement-cost regularity when `∃ k ∈ K_j, 0 < B k`. -/
theorem existsUnique_optimalProcurement {V Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (K_j : Finset V) (B : V → ℝ) {q_max : ℝ} {U : Set ℝ}
    (hqmax : 0 ≤ q_max) (hU : IsOpen U) (hIU : Set.Icc 0 q_max ⊆ U)
    (P_resale P'_resale P''_resale : V → ℝ → Ω → ℝ) (bound₀ bound₁ bound₂ : V → Ω → ℝ)
    (p_i : ℝ) (β_i : ℝ → ℝ) (hB_nonneg : ∀ k ∈ K_j, 0 ≤ B k) (hB_pos : ∃ k ∈ K_j, 0 < B k)
    (hP_meas : ∀ k ∈ K_j, ∀ q ∈ U, AEStronglyMeasurable (P_resale k q) P)
    (hInt₀ : ∀ k ∈ K_j, Integrable (bound₀ k) P) (hInt₁ : ∀ k ∈ K_j, Integrable (bound₁ k) P)
    (hInt₂ : ∀ k ∈ K_j, Integrable (bound₂ k) P)
    (hBound₀ : ∀ k ∈ K_j, ∀ᵐ ω ∂P, ∀ q ∈ U, ‖P_resale k q ω‖ ≤ bound₀ k ω)
    (hBound₁ : ∀ k ∈ K_j, ∀ᵐ ω ∂P, ∀ q ∈ U, ‖P'_resale k q ω‖ ≤ bound₁ k ω)
    (hBound₂ : ∀ k ∈ K_j, ∀ᵐ ω ∂P, ∀ q ∈ U, ‖P''_resale k q ω‖ ≤ bound₂ k ω)
    (hDeriv₁ : ∀ k ∈ K_j, ∀ᵐ ω ∂P, ∀ q ∈ U,
      HasDerivAt (fun r ↦ P_resale k r ω) (P'_resale k q ω) q)
    (hDeriv₂ : ∀ k ∈ K_j, ∀ᵐ ω ∂P, ∀ q ∈ U,
      HasDerivAt (fun r ↦ P'_resale k r ω) (P''_resale k q ω) q)
    (hP'_neg : ∀ k ∈ K_j, ∀ q ∈ Set.Icc 0 q_max, ∀ᵐ ω ∂P, P'_resale k q ω < 0)
    (hP''_nonpos : ∀ k ∈ K_j, ∀ q ∈ Set.Icc 0 q_max, ∀ᵐ ω ∂P, P''_resale k q ω ≤ 0)
    (hc₁ : ∀ q ∈ U, DifferentiableAt ℝ (effectiveUnitCost p_i β_i) q)
    (hc₂ : ∀ q ∈ U, DifferentiableAt ℝ (deriv (effectiveUnitCost p_i β_i)) q)
    (hc'_nonneg : ∀ q ∈ Set.Icc 0 q_max, 0 ≤ deriv (effectiveUnitCost p_i β_i) q)
    (hc''_nonneg : ∀ q ∈ Set.Icc 0 q_max, 0 ≤ deriv^[2] (effectiveUnitCost p_i β_i) q) :
    ∃! q_star ∈ Set.Icc 0 q_max,
      IsMaxOn (procurementObjective K_j B P_resale P p_i β_i) (Set.Icc 0 q_max) q_star := by
  have hConc := strictConcaveOn_procurementObjective K_j B hU hIU P_resale P'_resale P''_resale
    bound₀ bound₁ bound₂ p_i β_i hB_nonneg hB_pos hP_meas hInt₀ hInt₁ hInt₂ hBound₀ hBound₁
    hBound₂ hDeriv₁ hDeriv₂ hP'_neg hP''_nonpos hc₁ hc₂ hc'_nonneg hc''_nonneg
  obtain ⟨q_star, hq_mem, hq_max⟩ := isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr hqmax)
    fun q hq ↦ (hasDerivAt_procurementObjective K_j B hU hP_meas hInt₀ hInt₁ hBound₀ hBound₁
      hDeriv₁ hc₁ (hIU hq)).continuousAt.continuousWithinAt
  exact ⟨q_star, ⟨hq_mem, hq_max⟩,
    fun q' ⟨hq'_mem, hq'_max⟩ ↦ hConc.eq_of_isMaxOn hq'_max hq_max hq'_mem hq_mem⟩

private theorem isMaxOn_and_unique_of_strictConcaveOn_hasDerivAt_zero {S : Set ℝ} {f : ℝ → ℝ}
    (hfc : StrictConcaveOn ℝ S f) {x : ℝ} (hx : x ∈ S) (hf' : HasDerivAt f 0 x) :
    IsMaxOn f S x ∧ ∀ y ∈ S, IsMaxOn f S y → y = x := by
  have hlt : ∀ y ∈ S, y ≠ x → f y < f x := fun y hy hne ↦ by
    rcases lt_or_gt_of_ne hne with hyx | hxy
    · have h := hfc.lt_slope_of_hasDerivAt hy hx hyx hf'
      rw [slope_def_field, div_pos_iff_of_pos_right (sub_pos.mpr hyx)] at h; linarith
    · have h := hfc.slope_lt_of_hasDerivAt hx hy hxy hf'
      rw [slope_def_field, div_neg_iff] at h
      rcases h with ⟨_, h2⟩ | ⟨h1, _⟩ <;> linarith
  refine ⟨isMaxOn_iff.mpr fun y hy ↦ ?_, fun y hy hymax ↦ ?_⟩
  · exact (eq_or_ne y x).elim (fun h ↦ h ▸ le_rfl) fun hne ↦ (hlt y hy hne).le
  · by_contra hne; exact (hlt y hy hne).not_ge (isMaxOn_iff.mp hymax x hx)

private theorem isMaxOn_left_of_strictConcaveOn_hasDerivAt_nonpos {q_max d : ℝ}
    (hqmax : 0 ≤ q_max) {f : ℝ → ℝ} (hfc : StrictConcaveOn ℝ (Set.Icc 0 q_max) f)
    (hf' : HasDerivAt f d 0) (hd : d ≤ 0) : IsMaxOn f (Set.Icc 0 q_max) 0 :=
  isMaxOn_iff.mpr fun y hy ↦ hy.1.eq_or_lt.elim (fun h ↦ h ▸ le_rfl) fun h0y ↦ by
    have hlt := hfc.slope_lt_of_hasDerivAt ⟨le_rfl, hqmax⟩ hy h0y hf'
    rw [slope_def_field, sub_zero, div_lt_iff₀ h0y] at hlt
    nlinarith

private theorem isMaxOn_right_of_strictConcaveOn_hasDerivAt_nonneg {q_max d : ℝ}
    (hqmax : 0 ≤ q_max) {f : ℝ → ℝ} (hfc : StrictConcaveOn ℝ (Set.Icc 0 q_max) f)
    (hf' : HasDerivAt f d q_max) (hd : 0 ≤ d) : IsMaxOn f (Set.Icc 0 q_max) q_max :=
  isMaxOn_iff.mpr fun y hy ↦ hy.2.eq_or_lt.elim (fun h ↦ h ▸ le_rfl) fun hyq ↦ by
    have hlt := hfc.lt_slope_of_hasDerivAt hy ⟨hqmax, le_rfl⟩ hyq hf'
    rw [slope_def_field, lt_div_iff₀ (sub_pos.mpr hyq)] at hlt
    nlinarith [sub_pos.mpr hyq]

/-- Interior first-order condition `∑ B_k r'_k(q_star) = c'_i(q_star) * q_star + c_i(q_star)`
for an interior maximizer `q_star ∈ (0, q_max)`. -/
theorem optimalProcurement_interior_foc {V Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (K_j : Finset V) (B : V → ℝ) {q_max : ℝ} {U : Set ℝ} (hU : IsOpen U)
    (P_resale P'_resale : V → ℝ → Ω → ℝ) (bound₀ bound₁ : V → Ω → ℝ) (p_i : ℝ) (β_i : ℝ → ℝ)
    (hP_meas : ∀ k ∈ K_j, ∀ q ∈ U, AEStronglyMeasurable (P_resale k q) P)
    (hInt₀ : ∀ k ∈ K_j, Integrable (bound₀ k) P) (hInt₁ : ∀ k ∈ K_j, Integrable (bound₁ k) P)
    (hBound₀ : ∀ k ∈ K_j, ∀ᵐ ω ∂P, ∀ q ∈ U, ‖P_resale k q ω‖ ≤ bound₀ k ω)
    (hBound₁ : ∀ k ∈ K_j, ∀ᵐ ω ∂P, ∀ q ∈ U, ‖P'_resale k q ω‖ ≤ bound₁ k ω)
    (hDeriv₁ : ∀ k ∈ K_j, ∀ᵐ ω ∂P, ∀ q ∈ U,
      HasDerivAt (fun r ↦ P_resale k r ω) (P'_resale k q ω) q)
    (hc₁ : ∀ q ∈ U, DifferentiableAt ℝ (effectiveUnitCost p_i β_i) q)
    {q_star : ℝ} (hq_int : q_star ∈ Set.Ioo 0 q_max) (hqU : q_star ∈ U)
    (hmax : IsMaxOn (procurementObjective K_j B P_resale P p_i β_i) (Set.Icc 0 q_max) q_star) :
    ∑ k ∈ K_j, B k * deriv (fun r ↦ ∫ ω, P_resale k r ω * r ∂P) q_star =
      deriv (effectiveUnitCost p_i β_i) q_star * q_star + effectiveUnitCost p_i β_i q_star := by
  have hloc := hmax.isLocalMax
    (Filter.mem_of_superset (Ioo_mem_nhds hq_int.1 hq_int.2) Set.Ioo_subset_Icc_self)
  linarith [hloc.deriv_eq_zero, (hasDerivAt_procurementObjective K_j B hU hP_meas hInt₀ hInt₁
    hBound₀ hBound₁ hDeriv₁ hc₁ hqU).deriv]

/-- Necessary and sufficient interior first-order optimality on `[0, q_max]` when
`procurementObjective` is strictly concave. -/
theorem optimalProcurement_interior_foc_iff {V Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (K_j : Finset V) (B : V → ℝ) {q_max : ℝ} {U : Set ℝ} (hU : IsOpen U)
    (P_resale P'_resale : V → ℝ → Ω → ℝ) (bound₀ bound₁ : V → Ω → ℝ) (p_i : ℝ) (β_i : ℝ → ℝ)
    (hConc : StrictConcaveOn ℝ (Set.Icc 0 q_max) (procurementObjective K_j B P_resale P p_i β_i))
    (hP_meas : ∀ k ∈ K_j, ∀ q ∈ U, AEStronglyMeasurable (P_resale k q) P)
    (hInt₀ : ∀ k ∈ K_j, Integrable (bound₀ k) P) (hInt₁ : ∀ k ∈ K_j, Integrable (bound₁ k) P)
    (hBound₀ : ∀ k ∈ K_j, ∀ᵐ ω ∂P, ∀ q ∈ U, ‖P_resale k q ω‖ ≤ bound₀ k ω)
    (hBound₁ : ∀ k ∈ K_j, ∀ᵐ ω ∂P, ∀ q ∈ U, ‖P'_resale k q ω‖ ≤ bound₁ k ω)
    (hDeriv₁ : ∀ k ∈ K_j, ∀ᵐ ω ∂P, ∀ q ∈ U,
      HasDerivAt (fun r ↦ P_resale k r ω) (P'_resale k q ω) q)
    (hc₁ : ∀ q ∈ U, DifferentiableAt ℝ (effectiveUnitCost p_i β_i) q)
    {q_star : ℝ} (hq_int : q_star ∈ Set.Ioo 0 q_max) (hqU : q_star ∈ U) :
    IsMaxOn (procurementObjective K_j B P_resale P p_i β_i) (Set.Icc 0 q_max) q_star ↔
      ∑ k ∈ K_j, B k * deriv (fun r ↦ ∫ ω, P_resale k r ω * r ∂P) q_star =
        deriv (effectiveUnitCost p_i β_i) q_star * q_star + effectiveUnitCost p_i β_i q_star :=
  ⟨optimalProcurement_interior_foc K_j B hU P_resale P'_resale bound₀ bound₁ p_i β_i
      hP_meas hInt₀ hInt₁ hBound₀ hBound₁ hDeriv₁ hc₁ hq_int hqU,
    fun hfoc ↦ (isMaxOn_and_unique_of_strictConcaveOn_hasDerivAt_zero hConc
      (Set.Ioo_subset_Icc_self hq_int) ((hasDerivAt_procurementObjective K_j B hU hP_meas hInt₀
        hInt₁ hBound₀ hBound₁ hDeriv₁ hc₁ hqU).congr_deriv (sub_eq_zero.mpr hfoc))).1⟩

/-- Lower-endpoint boundary optimality (`q_star = 0`) when marginal expected revenue at `0` does
not exceed the unit procurement cost `effectiveUnitCost p_i β_i 0`. -/
theorem optimalProcurement_zero_of_deriv_nonpos {V Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (K_j : Finset V) (B : V → ℝ) {q_max : ℝ} (hqmax : 0 ≤ q_max) {U : Set ℝ} (hU : IsOpen U)
    (P_resale P'_resale : V → ℝ → Ω → ℝ) (bound₀ bound₁ : V → Ω → ℝ) (p_i : ℝ) (β_i : ℝ → ℝ)
    (hConc : StrictConcaveOn ℝ (Set.Icc 0 q_max) (procurementObjective K_j B P_resale P p_i β_i))
    (hP_meas : ∀ k ∈ K_j, ∀ q ∈ U, AEStronglyMeasurable (P_resale k q) P)
    (hInt₀ : ∀ k ∈ K_j, Integrable (bound₀ k) P) (hInt₁ : ∀ k ∈ K_j, Integrable (bound₁ k) P)
    (hBound₀ : ∀ k ∈ K_j, ∀ᵐ ω ∂P, ∀ q ∈ U, ‖P_resale k q ω‖ ≤ bound₀ k ω)
    (hBound₁ : ∀ k ∈ K_j, ∀ᵐ ω ∂P, ∀ q ∈ U, ‖P'_resale k q ω‖ ≤ bound₁ k ω)
    (hDeriv₁ : ∀ k ∈ K_j, ∀ᵐ ω ∂P, ∀ q ∈ U,
      HasDerivAt (fun r ↦ P_resale k r ω) (P'_resale k q ω) q)
    (hc₁ : ∀ q ∈ U, DifferentiableAt ℝ (effectiveUnitCost p_i β_i) q) (h0U : (0 : ℝ) ∈ U)
    (hd : ∑ k ∈ K_j, B k * deriv (fun r ↦ ∫ ω, P_resale k r ω * r ∂P) 0 ≤
      effectiveUnitCost p_i β_i 0) :
    IsMaxOn (procurementObjective K_j B P_resale P p_i β_i) (Set.Icc 0 q_max) 0 :=
  isMaxOn_left_of_strictConcaveOn_hasDerivAt_nonpos hqmax hConc
    (hasDerivAt_procurementObjective K_j B hU hP_meas hInt₀ hInt₁ hBound₀ hBound₁ hDeriv₁ hc₁ h0U)
    (by linarith [mul_zero (deriv (effectiveUnitCost p_i β_i) 0)])

/-- Upper-endpoint boundary optimality (`q_star = q_max`) when marginal expected revenue at `q_max`
is at least marginal procurement cost `c'_i(q_max) * q_max + c_i(q_max)`. -/
theorem optimalProcurement_qmax_of_deriv_nonneg {V Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (K_j : Finset V) (B : V → ℝ) {q_max : ℝ} (hqmax : 0 ≤ q_max) {U : Set ℝ} (hU : IsOpen U)
    (P_resale P'_resale : V → ℝ → Ω → ℝ) (bound₀ bound₁ : V → Ω → ℝ) (p_i : ℝ) (β_i : ℝ → ℝ)
    (hConc : StrictConcaveOn ℝ (Set.Icc 0 q_max) (procurementObjective K_j B P_resale P p_i β_i))
    (hP_meas : ∀ k ∈ K_j, ∀ q ∈ U, AEStronglyMeasurable (P_resale k q) P)
    (hInt₀ : ∀ k ∈ K_j, Integrable (bound₀ k) P) (hInt₁ : ∀ k ∈ K_j, Integrable (bound₁ k) P)
    (hBound₀ : ∀ k ∈ K_j, ∀ᵐ ω ∂P, ∀ q ∈ U, ‖P_resale k q ω‖ ≤ bound₀ k ω)
    (hBound₁ : ∀ k ∈ K_j, ∀ᵐ ω ∂P, ∀ q ∈ U, ‖P'_resale k q ω‖ ≤ bound₁ k ω)
    (hDeriv₁ : ∀ k ∈ K_j, ∀ᵐ ω ∂P, ∀ q ∈ U,
      HasDerivAt (fun r ↦ P_resale k r ω) (P'_resale k q ω) q)
    (hc₁ : ∀ q ∈ U, DifferentiableAt ℝ (effectiveUnitCost p_i β_i) q) (hqU : q_max ∈ U)
    (hd : deriv (effectiveUnitCost p_i β_i) q_max * q_max + effectiveUnitCost p_i β_i q_max ≤
      ∑ k ∈ K_j, B k * deriv (fun r ↦ ∫ ω, P_resale k r ω * r ∂P) q_max) :
    IsMaxOn (procurementObjective K_j B P_resale P p_i β_i) (Set.Icc 0 q_max) q_max :=
  isMaxOn_right_of_strictConcaveOn_hasDerivAt_nonneg hqmax hConc
    (hasDerivAt_procurementObjective K_j B hU hP_meas hInt₀ hInt₁ hBound₀ hBound₁ hDeriv₁ hc₁ hqU)
    (sub_nonneg.mpr hd)

/-- Sharpness of `∃ k ∈ K_j, 0 < B k`: when `K_j = ∅`, `p_i = 0`, and `β_i ≡ 0`, the procurement
objective vanishes identically on `[0, 1]`, so maximizer uniqueness fails. -/
theorem not_unique_optimalProcurement_of_empty_customers {V Ω : Type*} [MeasurableSpace Ω]
    (B : V → ℝ) (P_resale : V → ℝ → Ω → ℝ) (P : Measure Ω) :
    ¬ ∃! q_star ∈ Set.Icc (0 : ℝ) 1,
      IsMaxOn (procurementObjective (∅ : Finset V) B P_resale P 0 (fun _ ↦ 0))
        (Set.Icc 0 1) q_star := by
  rintro ⟨q_star, -, huniq⟩
  have h0 := huniq 0 ⟨⟨le_rfl, zero_le_one⟩, isMaxOn_iff.mpr fun _ _ ↦ by simp⟩
  have h1 := huniq 1 ⟨⟨zero_le_one, le_rfl⟩, isMaxOn_iff.mpr fun _ _ ↦ by simp⟩
  linarith

/-! ### Monotone Comparative Statics -/

/-- Global revealed-preference comparative statics in supplier price for strict price increases:
if `p₁ < p₂`, any maximizer `q₂` at `p₂` satisfies `q₂ ≤ q₁` for any maximizer `q₁` at `p₁`. -/
theorem optimalProcurement_anti_price_of_lt {V Ω : Type*} [MeasurableSpace Ω]
    (K_j : Finset V) (B : V → ℝ) (P_resale : V → ℝ → Ω → ℝ) (P : Measure Ω) (β_i : ℝ → ℝ)
    {q_max p₁ p₂ q₁ q₂ : ℝ} (hp : p₁ < p₂)
    (hq₁_mem : q₁ ∈ Set.Icc 0 q_max) (hq₂_mem : q₂ ∈ Set.Icc 0 q_max)
    (hq₁ : IsMaxOn (procurementObjective K_j B P_resale P p₁ β_i) (Set.Icc 0 q_max) q₁)
    (hq₂ : IsMaxOn (procurementObjective K_j B P_resale P p₂ β_i) (Set.Icc 0 q_max) q₂) :
    q₂ ≤ q₁ := by
  have hdiff : ∀ q : ℝ, procurementObjective K_j B P_resale P p₁ β_i q -
      procurementObjective K_j B P_resale P p₂ β_i q = (p₂ - p₁) * q := fun q ↦ by
    simp only [procurementObjective_apply]; ring
  have hprod : (p₂ - p₁) * (q₂ - q₁) ≤ 0 := by
    linarith [add_le_add (isMaxOn_iff.mp hq₁ q₂ hq₂_mem) (isMaxOn_iff.mp hq₂ q₁ hq₁_mem),
      hdiff q₁, hdiff q₂]
  nlinarith

/-- Global revealed-preference comparative statics in supplier price `p₁ ≤ p₂`, given uniqueness of
the maximizer at `p₁`. -/
theorem optimalProcurement_anti_price {V Ω : Type*} [MeasurableSpace Ω]
    (K_j : Finset V) (B : V → ℝ) (P_resale : V → ℝ → Ω → ℝ) (P : Measure Ω) (β_i : ℝ → ℝ)
    {q_max p₁ p₂ q₁ q₂ : ℝ} (hp : p₁ ≤ p₂)
    (hq₁_mem : q₁ ∈ Set.Icc 0 q_max) (hq₂_mem : q₂ ∈ Set.Icc 0 q_max)
    (hq₁ : IsMaxOn (procurementObjective K_j B P_resale P p₁ β_i) (Set.Icc 0 q_max) q₁)
    (hq₂ : IsMaxOn (procurementObjective K_j B P_resale P p₂ β_i) (Set.Icc 0 q_max) q₂)
    (huniq : ∀ q ∈ Set.Icc 0 q_max,
      IsMaxOn (procurementObjective K_j B P_resale P p₁ β_i) (Set.Icc 0 q_max) q → q = q₁) :
    q₂ ≤ q₁ :=
  hp.eq_or_lt.elim (fun h ↦ (huniq q₂ hq₂_mem (h ▸ hq₂)).le) fun hlt ↦
    optimalProcurement_anti_price_of_lt K_j B P_resale P β_i hlt hq₁_mem hq₂_mem hq₁ hq₂

/-- Strict price monotonicity at an interior differentiable maximizer: if `p₁ < p₂` and
`q₁ ∈ (0, q_max)` is a differentiable maximizer at `p₁`, then `q₂ < q₁`. -/
theorem optimalProcurement_strictAnti_price_of_interior {V Ω : Type*} [MeasurableSpace Ω]
    (K_j : Finset V) (B : V → ℝ) (P_resale : V → ℝ → Ω → ℝ) (P : Measure Ω) (β_i : ℝ → ℝ)
    {q_max p₁ p₂ q₁ q₂ : ℝ} (hp : p₁ < p₂)
    (hq₁_int : q₁ ∈ Set.Ioo 0 q_max) (hq₂_mem : q₂ ∈ Set.Icc 0 q_max)
    (hq₁ : IsMaxOn (procurementObjective K_j B P_resale P p₁ β_i) (Set.Icc 0 q_max) q₁)
    (hq₂ : IsMaxOn (procurementObjective K_j B P_resale P p₂ β_i) (Set.Icc 0 q_max) q₂)
    (hdiff : DifferentiableAt ℝ (procurementObjective K_j B P_resale P p₁ β_i) q₁) :
    q₂ < q₁ := by
  refine lt_of_le_of_ne (optimalProcurement_anti_price_of_lt K_j B P_resale P β_i hp
    (Set.Ioo_subset_Icc_self hq₁_int) hq₂_mem hq₁ hq₂) ?_
  intro hEq; subst hEq
  have hnhds : Set.Icc 0 q_max ∈ 𝓝 q₂ :=
    Filter.mem_of_superset (Ioo_mem_nhds hq₁_int.1 hq₁_int.2) Set.Ioo_subset_Icc_self
  have hfun : procurementObjective K_j B P_resale P p₂ β_i =
      fun q ↦ procurementObjective K_j B P_resale P p₁ β_i q - (p₂ - p₁) * q :=
    funext fun q ↦ by simp only [procurementObjective_apply]; ring
  have hderiv2 : HasDerivAt (procurementObjective K_j B P_resale P p₂ β_i)
      (deriv (procurementObjective K_j B P_resale P p₁ β_i) q₂ - (p₂ - p₁)) q₂ := by
    rw [hfun]
    simpa only [mul_one] using hdiff.hasDerivAt.fun_sub ((hasDerivAt_id' q₂).const_mul (p₂ - p₁))
  linarith [(hq₁.isLocalMax hnhds).deriv_eq_zero, (hq₂.isLocalMax hnhds).deriv_eq_zero,
    hderiv2.deriv]

private theorem procurementObjective_update_sub {V Ω : Type*} [DecidableEq V] [MeasurableSpace Ω]
    (K_j : Finset V) (B : V → ℝ) {k₀ : V} (hk₀ : k₀ ∈ K_j) (b' : ℝ)
    (P_resale : V → ℝ → Ω → ℝ) (P : Measure Ω) (p_i : ℝ) (β_i : ℝ → ℝ) (q : ℝ) :
    procurementObjective K_j (Function.update B k₀ b') P_resale P p_i β_i q -
        procurementObjective K_j B P_resale P p_i β_i q =
      (b' - B k₀) * ∫ ω, P_resale k₀ q ω * q ∂P := by
  simp only [procurementObjective_apply, ← Finset.add_sum_erase K_j _ hk₀, Function.update_self]
  have hsum : ∑ k ∈ K_j.erase k₀, Function.update B k₀ b' k * ∫ ω, P_resale k q ω * q ∂P =
      ∑ k ∈ K_j.erase k₀, B k * ∫ ω, P_resale k q ω * q ∂P :=
    Finset.sum_congr rfl fun k hk ↦ by rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)]
  rw [hsum]; ring

/-- Global comparative statics in trust belief `B k₀ < b'` when expected downstream revenue for
customer `k₀` is strictly increasing on `[0, q_max]`. -/
theorem optimalProcurement_mono_belief_of_lt {V Ω : Type*} [DecidableEq V] [MeasurableSpace Ω]
    (K_j : Finset V) (B : V → ℝ) {k₀ : V} (hk₀ : k₀ ∈ K_j) {b' : ℝ} (hb : B k₀ < b')
    (P_resale : V → ℝ → Ω → ℝ) (P : Measure Ω) (p_i : ℝ) (β_i : ℝ → ℝ) {q_max q₁ q₂ : ℝ}
    (hq₁_mem : q₁ ∈ Set.Icc 0 q_max) (hq₂_mem : q₂ ∈ Set.Icc 0 q_max)
    (hq₁ : IsMaxOn (procurementObjective K_j B P_resale P p_i β_i) (Set.Icc 0 q_max) q₁)
    (hq₂ : IsMaxOn (procurementObjective K_j (Function.update B k₀ b') P_resale P p_i β_i)
      (Set.Icc 0 q_max) q₂)
    (hR_smono : StrictMonoOn (fun q ↦ ∫ ω, P_resale k₀ q ω * q ∂P) (Set.Icc 0 q_max)) :
    q₁ ≤ q₂ := by
  by_contra hlt; push Not at hlt
  have hsub1 := procurementObjective_update_sub K_j B hk₀ b' P_resale P p_i β_i q₁
  have hsub2 := procurementObjective_update_sub K_j B hk₀ b' P_resale P p_i β_i q₂
  have hprod : 0 ≤ (b' - B k₀) *
      ((∫ ω, P_resale k₀ q₂ ω * q₂ ∂P) - ∫ ω, P_resale k₀ q₁ ω * q₁ ∂P) := by
    linarith [add_le_add (isMaxOn_iff.mp hq₁ q₂ hq₂_mem) (isMaxOn_iff.mp hq₂ q₁ hq₁_mem)]
  linarith [mul_neg_of_pos_of_neg (sub_pos.mpr hb) (sub_neg.mpr (hR_smono hq₂_mem hq₁_mem hlt))]

/-- Global comparative statics in trust belief `B k₀ ≤ b'` when expected downstream revenue for
customer `k₀` is nondecreasing on `[0, q_max]` and `q₁` is the unique maximizer at `B`. -/
theorem optimalProcurement_mono_belief {V Ω : Type*} [DecidableEq V] [MeasurableSpace Ω]
    (K_j : Finset V) (B : V → ℝ) {k₀ : V} (hk₀ : k₀ ∈ K_j) {b' : ℝ} (hb : B k₀ ≤ b')
    (P_resale : V → ℝ → Ω → ℝ) (P : Measure Ω) (p_i : ℝ) (β_i : ℝ → ℝ) {q_max q₁ q₂ : ℝ}
    (hq₁_mem : q₁ ∈ Set.Icc 0 q_max) (hq₂_mem : q₂ ∈ Set.Icc 0 q_max)
    (hq₁ : IsMaxOn (procurementObjective K_j B P_resale P p_i β_i) (Set.Icc 0 q_max) q₁)
    (hq₂ : IsMaxOn (procurementObjective K_j (Function.update B k₀ b') P_resale P p_i β_i)
      (Set.Icc 0 q_max) q₂)
    (hR_mono : MonotoneOn (fun q ↦ ∫ ω, P_resale k₀ q ω * q ∂P) (Set.Icc 0 q_max))
    (huniq : ∀ q ∈ Set.Icc 0 q_max,
      IsMaxOn (procurementObjective K_j B P_resale P p_i β_i) (Set.Icc 0 q_max) q → q = q₁) :
    q₁ ≤ q₂ := by
  by_contra hlt; push Not at hlt
  have h2 := isMaxOn_iff.mp hq₂ q₁ hq₁_mem
  have hsub1 := procurementObjective_update_sub K_j B hk₀ b' P_resale P p_i β_i q₁
  have hsub2 := procurementObjective_update_sub K_j B hk₀ b' P_resale P p_i β_i q₂
  have hmul := mul_le_mul_of_nonneg_left (hR_mono hq₂_mem hq₁_mem hlt.le) (sub_nonneg.mpr hb)
  exact hlt.ne (huniq q₂ hq₂_mem (isMaxOn_iff.mpr fun q hq ↦ by linarith [isMaxOn_iff.mp hq₁ q hq]))

/-! ### Local `C¹` Implicit Function Comparative Statics -/

/-- First-order condition map `F((B, p), q) = ∑ k ∈ K_j, B k * r' k q - (c_base'(q) q +
c_base q + p)` coupling marginal expected downstream revenue to marginal procurement cost. -/
def procurementFOC {V : Type*} (K_j : Finset V) (r' : V → ℝ → ℝ) (c_base : ℝ → ℝ)
    (z : ((V → ℝ) × ℝ) × ℝ) : ℝ :=
  (∑ k ∈ K_j, z.1.1 k * r' k z.2) - (deriv c_base z.2 * z.2 + c_base z.2 + z.1.2)

/-- Definitional equation for `procurementFOC`. -/
theorem procurementFOC_def {V : Type*} (K_j : Finset V) (r' : V → ℝ → ℝ) (c_base : ℝ → ℝ)
    (z : ((V → ℝ) × ℝ) × ℝ) :
    procurementFOC K_j r' c_base z =
      (∑ k ∈ K_j, z.1.1 k * r' k z.2) - (deriv c_base z.2 * z.2 + c_base z.2 + z.1.2) := by rfl

@[simp, grind =]
theorem procurementFOC_apply {V : Type*} (K_j : Finset V) (r' : V → ℝ → ℝ) (c_base : ℝ → ℝ)
    (B : V → ℝ) (p q : ℝ) :
    procurementFOC K_j r' c_base ((B, p), q) =
      (∑ k ∈ K_j, B k * r' k q) - (deriv c_base q * q + c_base q + p) := by rfl

private abbrev SubParam {V : Type*} (K_j : Finset V) := (↥K_j → ℝ) × ℝ
private def restrictBelief {V : Type*} (K_j : Finset V) (B : V → ℝ) : ↥K_j → ℝ := fun k ↦ B k.1

private def restrictedProcurementFOC {V : Type*} (K_j : Finset V) (r' : V → ℝ → ℝ)
    (c_base : ℝ → ℝ) (w : SubParam K_j × ℝ) : ℝ :=
  (∑ k : ↥K_j, w.1.1 k * r' k.1 w.2) - (deriv c_base w.2 * w.2 + c_base w.2 + w.1.2)

private theorem restrictedProcurementFOC_restrict {V : Type*} (K_j : Finset V)
    (r' : V → ℝ → ℝ) (c_base : ℝ → ℝ) (B : V → ℝ) (p q : ℝ) :
    restrictedProcurementFOC K_j r' c_base ((restrictBelief K_j B, p), q) =
      procurementFOC K_j r' c_base ((B, p), q) := by
  simp only [restrictedProcurementFOC, restrictBelief, procurementFOC_apply]
  rw [Finset.sum_coe_sort K_j (fun k ↦ B k * r' k q)]

private def projSubBelief {V : Type*} {K_j : Finset V} (k : ↥K_j) : (SubParam K_j × ℝ) →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj k).comp
    ((ContinuousLinearMap.fst ℝ (↥K_j → ℝ) ℝ).comp (ContinuousLinearMap.fst ℝ (SubParam K_j) ℝ))

private def projSubPrice {V : Type*} {K_j : Finset V} : (SubParam K_j × ℝ) →L[ℝ] ℝ :=
  (ContinuousLinearMap.snd ℝ (↥K_j → ℝ) ℝ).comp (ContinuousLinearMap.fst ℝ (SubParam K_j) ℝ)

private def projSubQty {V : Type*} {K_j : Finset V} : (SubParam K_j × ℝ) →L[ℝ] ℝ :=
  ContinuousLinearMap.snd ℝ (SubParam K_j) ℝ

@[simp] private theorem projSubBelief_apply {V : Type*} {K_j : Finset V} (k : ↥K_j)
    (w : SubParam K_j × ℝ) : projSubBelief k w = w.1.1 k := rfl
@[simp] private theorem projSubPrice_apply {V : Type*} {K_j : Finset V}
    (w : SubParam K_j × ℝ) : projSubPrice w = w.1.2 := rfl
@[simp] private theorem projSubQty_apply {V : Type*} {K_j : Finset V}
    (w : SubParam K_j × ℝ) : projSubQty w = w.2 := rfl

private theorem hasFDerivAt_restrictedProcurementFOC {V : Type*} (K_j : Finset V)
    (r' : V → ℝ → ℝ) (c_base : ℝ → ℝ) (w₀ : SubParam K_j × ℝ)
    (hr' : ∀ k ∈ K_j, DifferentiableAt ℝ (r' k) w₀.2)
    (hc₁ : DifferentiableAt ℝ c_base w₀.2) (hc₂ : DifferentiableAt ℝ (deriv c_base) w₀.2) :
    HasFDerivAt (restrictedProcurementFOC K_j r' c_base)
      ((∑ k : ↥K_j, ((w₀.1.1 k * deriv (r' k.1) w₀.2) • projSubQty +
          (r' k.1 w₀.2) • projSubBelief k)) -
        ((deriv^[2] c_base w₀.2 * w₀.2 + 2 * deriv c_base w₀.2) • projSubQty + projSubPrice))
      w₀ := by
  have heq : restrictedProcurementFOC K_j r' c_base =
      fun w ↦ (∑ k : ↥K_j, projSubBelief k w * r' k.1 (projSubQty w)) -
        ((deriv c_base (projSubQty w) * projSubQty w + c_base (projSubQty w)) + projSubPrice w) :=
    funext fun _ ↦ rfl
  rw [heq]
  have hsum : HasFDerivAt (fun w : SubParam K_j × ℝ ↦
        ∑ k : ↥K_j, projSubBelief k w * r' k.1 (projSubQty w))
      (∑ k : ↥K_j, ((w₀.1.1 k * deriv (r' k.1) w₀.2) • projSubQty +
        (r' k.1 w₀.2) • projSubBelief k)) w₀ := by
    refine HasFDerivAt.fun_sum fun k _ ↦ ?_
    have hrk := (hr' k.1 k.2).hasDerivAt.comp_hasFDerivAt w₀ projSubQty.hasFDerivAt
    refine ((projSubBelief k).hasFDerivAt.fun_mul hrk).congr_fderiv ?_
    apply ContinuousLinearMap.ext; intro w; simp; ring
  have hcost1d : HasDerivAt (fun q : ℝ ↦ deriv c_base q * q + c_base q)
      (deriv^[2] c_base w₀.2 * w₀.2 + 2 * deriv c_base w₀.2) w₀.2 := by
    convert (hc₂.hasDerivAt.fun_mul (hasDerivAt_id' w₀.2)).fun_add hc₁.hasDerivAt using 1
    change deriv (deriv c_base) w₀.2 * w₀.2 + 2 * deriv c_base w₀.2 = _; ring
  exact hsum.fun_sub
    ((hcost1d.comp_hasFDerivAt w₀ projSubQty.hasFDerivAt).fun_add projSubPrice.hasFDerivAt)

private theorem contDiffAt_restrictedProcurementFOC {V : Type*} (K_j : Finset V)
    (r' : V → ℝ → ℝ) (c_base : ℝ → ℝ) (w₀ : SubParam K_j × ℝ)
    (hr' : ∀ k ∈ K_j, ContDiffAt ℝ 1 (r' k) w₀.2) (hc : ContDiffAt ℝ 2 c_base w₀.2) :
    ContDiffAt ℝ 1 (restrictedProcurementFOC K_j r' c_base) w₀ := by
  have heq : restrictedProcurementFOC K_j r' c_base =
      fun w ↦ (∑ k : ↥K_j, projSubBelief k w * r' k.1 (projSubQty w)) -
        (deriv c_base (projSubQty w) * projSubQty w + c_base (projSubQty w) + projSubPrice w) :=
    funext fun _ ↦ rfl
  rw [heq]; refine ContDiffAt.sub (ContDiffAt.sum fun k _ ↦ ?_) ?_
  · exact (projSubBelief k).contDiff.contDiffAt.mul
      ((hr' k.1 k.2).comp w₀ projSubQty.contDiff.contDiffAt)
  · have hc1 : ContDiffAt ℝ 1 c_base w₀.2 := hc.of_le (by norm_num)
    have hc_deriv : ContDiffAt ℝ 1 (deriv c_base) w₀.2 := hc.derivWithin (m := 1) (by norm_num)
    exact (((hc_deriv.comp w₀ projSubQty.contDiff.contDiffAt).mul
      projSubQty.contDiff.contDiffAt).add (hc1.comp w₀ projSubQty.contDiff.contDiffAt)).add
      projSubPrice.contDiff.contDiffAt

private lemma strictMonoOn_ball_of_contDiffAt_deriv_pos {g : ℝ → ℝ} {x₀ : ℝ}
    (hg : ContDiffAt ℝ 1 g x₀) (hpos : 0 < deriv g x₀) :
    ∃ δ > 0, StrictMonoOn g (Metric.ball x₀ δ) := by
  obtain ⟨u, hu_open, hxu, hcd⟩ := hg.contDiffOn' (m := 1) le_rfl (fun h ↦ by simp at h)
  rw [Set.insert_eq_of_mem (Set.mem_univ _), Set.univ_inter] at hcd
  obtain ⟨r₁, hr₁, hball₁⟩ := Metric.isOpen_iff.mp hu_open x₀ hxu
  have hcd_ball : ContDiffOn ℝ 1 g (Metric.ball x₀ r₁) := hcd.mono hball₁
  have hcont_d : ContinuousAt (deriv g) x₀ :=
    (hcd_ball.continuousOn_deriv_of_isOpen Metric.isOpen_ball le_rfl).continuousAt
      (Metric.ball_mem_nhds x₀ hr₁)
  obtain ⟨r₂, hr₂, hball₂⟩ :=
    Metric.mem_nhds_iff.mp (hcont_d.preimage_mem_nhds (isOpen_Ioi.mem_nhds hpos))
  refine ⟨min r₁ r₂, lt_min hr₁ hr₂, strictMonoOn_of_deriv_pos (convex_ball x₀ (min r₁ r₂))
    (hcd_ball.continuousOn.mono (Metric.ball_subset_ball (min_le_left r₁ r₂)))
    fun x hx ↦ hball₂ (Metric.ball_subset_ball (min_le_right r₁ r₂) (interior_subset hx))⟩

private lemma strictAntiOn_ball_of_contDiffAt_deriv_neg {g : ℝ → ℝ} {x₀ : ℝ}
    (hg : ContDiffAt ℝ 1 g x₀) (hneg : deriv g x₀ < 0) :
    ∃ δ > 0, StrictAntiOn g (Metric.ball x₀ δ) := by
  have hd_neg : deriv (fun y ↦ -g y) x₀ = -deriv g x₀ :=
    (hg.differentiableAt one_ne_zero).hasDerivAt.neg.deriv
  obtain ⟨δ, hδ, hmono⟩ := strictMonoOn_ball_of_contDiffAt_deriv_pos hg.neg
    (by change 0 < deriv (fun y ↦ -g y) x₀; linarith)
  exact ⟨δ, hδ, fun x hx y hy hxy ↦ by simpa using hmono hx hy hxy⟩

/-- Local `C¹` Implicit Function Theorem comparative statics for an interior root `q₀ ∈ (0, q_max)`
of `procurementFOC` with negative quantity Jacobian `F_q < 0`: there exists a local solution map
`q_star : (V → ℝ) → ℝ → ℝ` satisfying `procurementFOC` near `(B₀, p₀)` that is locally `C¹` and
strictly decreasing in supplier price `p` (`∂q*/∂p = 1 / F_q < 0` and `StrictAntiOn` on a ball
around `p₀`) and locally `C¹` and monotone/strictly increasing in each customer belief `B κ`
(`κ ∈ K_j`) on a ball around `B₀ κ`. -/
theorem comparative_statics_implicit {V : Type*} [DecidableEq V] (K_j : Finset V)
    (r' : V → ℝ → ℝ) (c_base : ℝ → ℝ) (B₀ : V → ℝ) (p₀ q₀ q_max : ℝ)
    (hq₀ : q₀ ∈ Set.Ioo 0 q_max) (hroot : procurementFOC K_j r' c_base ((B₀, p₀), q₀) = 0)
    (hr' : ∀ k ∈ K_j, ContDiffAt ℝ 1 (r' k) q₀) (hc : ContDiffAt ℝ 2 c_base q₀)
    (hFq : (∑ k ∈ K_j, B₀ k * deriv (r' k) q₀) -
      (deriv^[2] c_base q₀ * q₀ + 2 * deriv c_base q₀) < 0) :
    let F_q := (∑ k ∈ K_j, B₀ k * deriv (r' k) q₀) -
      (deriv^[2] c_base q₀ * q₀ + 2 * deriv c_base q₀)
    ∃ q_star : (V → ℝ) → ℝ → ℝ,
      q_star B₀ p₀ = q₀ ∧
      (∀ᶠ bp in 𝓝 (B₀, p₀), q_star bp.1 bp.2 ∈ Set.Ioo 0 q_max ∧
        procurementFOC K_j r' c_base ((bp.1, bp.2), q_star bp.1 bp.2) = 0) ∧
      (∀ᶠ z in 𝓝 ((B₀, p₀), q₀),
        procurementFOC K_j r' c_base z = 0 ↔ q_star z.1.1 z.1.2 = z.2) ∧
      ContDiffAt ℝ 1 (fun p ↦ q_star B₀ p) p₀ ∧
      HasDerivAt (fun p ↦ q_star B₀ p) (1 / F_q) p₀ ∧ 1 / F_q < 0 ∧
      (∃ δ > 0, StrictAntiOn (fun p ↦ q_star B₀ p) (Metric.ball p₀ δ)) ∧
      ∀ κ ∈ K_j,
        ContDiffAt ℝ 1 (fun b ↦ q_star (Function.update B₀ κ b) p₀) (B₀ κ) ∧
        HasDerivAt (fun b ↦ q_star (Function.update B₀ κ b) p₀) (-r' κ q₀ / F_q) (B₀ κ) ∧
        (0 ≤ r' κ q₀ → 0 ≤ -r' κ q₀ / F_q ∧
          ∃ δ > 0, MonotoneOn (fun b ↦ q_star (Function.update B₀ κ b) p₀)
            (Metric.ball (B₀ κ) δ)) ∧
        (0 < r' κ q₀ → 0 < -r' κ q₀ / F_q ∧
          ∃ δ > 0, StrictMonoOn (fun b ↦ q_star (Function.update B₀ κ b) p₀)
            (Metric.ball (B₀ κ) δ)) := by
  intro F_q
  let b₀_sub : ↥K_j → ℝ := restrictBelief K_j B₀
  let u₀ : SubParam K_j × ℝ := ((b₀_sub, p₀), q₀)
  let F := restrictedProcurementFOC K_j r' c_base
  have hF_u₀ : F u₀ = 0 := by simpa [F, u₀, b₀_sub, restrictedProcurementFOC_restrict] using hroot
  have cdf : ContDiffAt ℝ 1 F u₀ := contDiffAt_restrictedProcurementFOC K_j r' c_base u₀ hr' hc
  have hr'_diff : ∀ k ∈ K_j, DifferentiableAt ℝ (r' k) q₀ :=
    fun k hk ↦ (hr' k hk).differentiableAt one_ne_zero
  have hc₁ : DifferentiableAt ℝ c_base q₀ := (hc.of_le (by norm_num)).differentiableAt one_ne_zero
  have hc₂ : DifferentiableAt ℝ (deriv c_base) q₀ :=
    (hc.derivWithin (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hfd_eq : fderiv ℝ F u₀ =
      (∑ k : ↥K_j, ((u₀.1.1 k * deriv (r' k.1) u₀.2) • projSubQty +
          (r' k.1 u₀.2) • projSubBelief k)) -
        ((deriv^[2] c_base u₀.2 * u₀.2 + 2 * deriv c_base u₀.2) • projSubQty + projSubPrice) :=
    (hasFDerivAt_restrictedProcurementFOC K_j r' c_base u₀ hr'_diff hc₁ hc₂).fderiv
  have hFq_sub : (∑ k : ↥K_j, b₀_sub k * deriv (r' k.1) q₀) -
      (deriv^[2] c_base q₀ * q₀ + 2 * deriv c_base q₀) = F_q := by
    simp only [b₀_sub, restrictBelief, F_q]
    rw [Finset.sum_coe_sort K_j (fun k ↦ B₀ k * deriv (r' k) q₀)]
  have hinr_eq : fderiv ℝ F u₀ ∘L .inr ℝ (SubParam K_j) ℝ = F_q • ContinuousLinearMap.id ℝ ℝ := by
    apply ContinuousLinearMap.ext; intro y
    rw [ContinuousLinearMap.comp_apply, hfd_eq, ← hFq_sub]
    simp only [Finset.univ_eq_attach, Function.iterate_succ, Function.comp_apply,
      ContinuousLinearMap.inr_apply, sub_apply, sum_apply, add_apply, smul_apply, projSubQty_apply,
      smul_eq_mul, projSubBelief_apply, Prod.fst_zero, Pi.zero_apply, mul_zero, add_zero,
      projSubPrice_apply, Prod.snd_zero, ContinuousLinearMap.id_apply, u₀]
    rw [← Finset.sum_mul]; ring
  have hcomp_id₁ : (F_q • ContinuousLinearMap.id ℝ ℝ) ∘L (F_q⁻¹ • ContinuousLinearMap.id ℝ ℝ) =
      ContinuousLinearMap.id ℝ ℝ := by
    apply ContinuousLinearMap.ext; intro x
    simp only [ContinuousLinearMap.comp_apply, smul_apply, ContinuousLinearMap.id_apply,
      smul_eq_mul]
    rw [← mul_assoc, mul_inv_cancel₀ hFq.ne, one_mul]
  have hcomp_id₂ : (F_q⁻¹ • ContinuousLinearMap.id ℝ ℝ) ∘L (F_q • ContinuousLinearMap.id ℝ ℝ) =
      ContinuousLinearMap.id ℝ ℝ := by
    apply ContinuousLinearMap.ext; intro x
    simp only [ContinuousLinearMap.comp_apply, smul_apply, ContinuousLinearMap.id_apply,
      smul_eq_mul]
    rw [← mul_assoc, inv_mul_cancel₀ hFq.ne, one_mul]
  have if₂ : (fderiv ℝ F u₀ ∘L .inr ℝ (SubParam K_j) ℝ).IsInvertible := by
    rw [hinr_eq]; exact .of_inverse hcomp_id₁ hcomp_id₂
  have hinv_eq : (fderiv ℝ F u₀ ∘L .inr ℝ (SubParam K_j) ℝ).inverse =
      F_q⁻¹ • ContinuousLinearMap.id ℝ ℝ := by
    rw [hinr_eq]; exact ContinuousLinearMap.inverse_eq hcomp_id₁ hcomp_id₂
  let rawSol : SubParam K_j → ℝ := cdf.implicitFunction one_ne_zero if₂
  let q_star : (V → ℝ) → ℝ → ℝ := fun B p ↦ rawSol (restrictBelief K_j B, p)
  have hself : rawSol (b₀_sub, p₀) = q₀ := cdf.implicitFunction_apply_self one_ne_zero if₂
  have hraw_cd : ContDiffAt ℝ 1 rawSol (b₀_sub, p₀) :=
    cdf.contDiffAt_implicitFunction one_ne_zero if₂
  have hraw_fd : HasFDerivAt rawSol
      (-(fderiv ℝ F u₀ ∘L .inr ℝ (SubParam K_j) ℝ).inverse ∘L
        (fderiv ℝ F u₀ ∘L .inl ℝ (SubParam K_j) ℝ)) (b₀_sub, p₀) :=
    (cdf.hasStrictFDerivAt_implicitFunction one_ne_zero if₂).hasFDerivAt
  have hcont_res : Continuous (fun bp : (V → ℝ) × ℝ ↦ (restrictBelief K_j bp.1, bp.2)) :=
    (continuous_pi fun k ↦ (continuous_apply k.1).comp continuous_fst).prodMk continuous_snd
  have hcont_res₂ : Continuous (fun z : ((V → ℝ) × ℝ) × ℝ ↦
      ((restrictBelief K_j z.1.1, z.1.2), z.2)) :=
    (hcont_res.comp continuous_fst).prodMk continuous_snd
  have hcd_p : ContDiffAt ℝ 1 (fun p ↦ q_star B₀ p) p₀ :=
    hraw_cd.comp p₀ (contDiff_const.prodMk contDiff_id).contDiffAt
  have hd_p : HasDerivAt (fun p ↦ q_star B₀ p) (1 / F_q) p₀ := by
    have hgp_d : HasDerivAt (fun p : ℝ ↦ (b₀_sub, p)) ((0 : ↥K_j → ℝ), (1 : ℝ)) p₀ :=
      (hasDerivAt_const p₀ b₀_sub).prodMk (hasDerivAt_id' p₀)
    refine (hraw_fd.comp_hasDerivAt p₀ hgp_d).congr_deriv ?_
    rw [neg_apply, ContinuousLinearMap.comp_apply, hinv_eq, ContinuousLinearMap.comp_apply, hfd_eq]
    simp
  have hanti_p : ∃ δ > 0, StrictAntiOn (fun p ↦ q_star B₀ p) (Metric.ball p₀ δ) :=
    strictAntiOn_ball_of_contDiffAt_deriv_neg hcd_p
      (by rw [hd_p.deriv]; exact div_neg_of_pos_of_neg one_pos hFq)
  refine ⟨q_star, hself, ?_, ?_, hcd_p, hd_p, div_neg_of_pos_of_neg one_pos hFq, hanti_p, ?_⟩
  · have hev_foc := cdf.eventually_apply_implicitFunction one_ne_zero if₂
    have hev_ioo := hraw_cd.continuousAt.eventually (hself.symm ▸ Ioo_mem_nhds hq₀.1 hq₀.2)
    refine (hcont_res.continuousAt.eventually (hev_ioo.and hev_foc)).mono fun bp ⟨h1, h2⟩ ↦ ⟨h1, ?_⟩
    simpa [F, q_star, hF_u₀, restrictedProcurementFOC_restrict] using h2
  · refine (hcont_res₂.continuousAt.eventually
      (cdf.eventually_apply_eq_iff_implicitFunction one_ne_zero if₂)).mono fun z hz ↦ ?_
    simpa [F, q_star, hF_u₀, restrictedProcurementFOC_restrict] using hz
  · intro κ hκ
    let κ_sub : ↥K_j := ⟨κ, hκ⟩
    let e_κ : ↥K_j → ℝ := Pi.single (M := fun _ : ↥K_j ↦ ℝ) κ_sub 1
    have hupd_eq : ∀ b : ℝ, restrictBelief K_j (Function.update B₀ κ b) =
        b₀_sub + (b - B₀ κ) • e_κ := fun b ↦ by
      ext ⟨k, hk⟩; simp only [restrictBelief, b₀_sub, e_κ, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      by_cases hkeq : k = κ
      · subst hkeq; have hsub_eq : (⟨k, hk⟩ : ↥K_j) = κ_sub := rfl; simp [hsub_eq]
      · have hsub_ne : (⟨k, hk⟩ : ↥K_j) ≠ κ_sub := fun h ↦ hkeq (congrArg Subtype.val h)
        simp [Function.update_of_ne hkeq, Pi.single_eq_of_ne hsub_ne]
    let gb : ℝ → SubParam K_j := fun b ↦ (b₀_sub + (b - B₀ κ) • e_κ, p₀)
    have hgb_at : gb (B₀ κ) = (b₀_sub, p₀) := by simp [gb]
    have hq_eq : (fun b ↦ q_star (Function.update B₀ κ b) p₀) = rawSol ∘ gb := by
      ext b; simp [q_star, gb, hupd_eq]
    have hgb_cd : ContDiff ℝ 1 gb :=
      (contDiff_const.add ((contDiff_id.sub contDiff_const).smul contDiff_const)).prodMk
        contDiff_const
    have hcd_b : ContDiffAt ℝ 1 (fun b ↦ q_star (Function.update B₀ κ b) p₀) (B₀ κ) := by
      rw [hq_eq]; exact (hgb_at.symm ▸ hraw_cd).comp (B₀ κ) hgb_cd.contDiffAt
    have hgb_d : HasDerivAt gb (e_κ, (0 : ℝ)) (B₀ κ) := by
      have h2 : HasDerivAt (fun b : ℝ ↦ b₀_sub + (b - B₀ κ) • e_κ) e_κ (B₀ κ) := by
        simpa [one_smul] using
          (((hasDerivAt_id' (B₀ κ)).sub_const (B₀ κ)).smul_const e_κ).const_add b₀_sub
      exact h2.prodMk (hasDerivAt_const (B₀ κ) p₀)
    have hd_b : HasDerivAt (fun b ↦ q_star (Function.update B₀ κ b) p₀)
        (-r' κ q₀ / F_q) (B₀ κ) := by
      rw [hq_eq]; refine ((hgb_at.symm ▸ hraw_fd).comp_hasDerivAt (B₀ κ) hgb_d).congr_deriv ?_
      rw [neg_apply, ContinuousLinearMap.comp_apply, hinv_eq,
        ContinuousLinearMap.comp_apply, hfd_eq]
      simp only [Finset.univ_eq_attach, Function.iterate_succ, Function.comp_apply,
        ContinuousLinearMap.inl_apply, sub_apply, sum_apply, add_apply, smul_apply,
        projSubQty_apply, smul_eq_mul, mul_zero, projSubBelief_apply, zero_add,
        projSubPrice_apply, add_zero, sub_zero, map_sum, ContinuousLinearMap.id_apply, u₀]
      rw [Finset.sum_eq_single κ_sub]
      · simp only [e_κ, Pi.single_eq_same, mul_one]; ring
      · intro x _ hx; simp [e_κ, Pi.single_eq_of_ne hx]
      · intro h; exact False.elim (h (Finset.mem_attach K_j κ_sub))
    have hsmono : 0 < r' κ q₀ →
        ∃ δ > 0, StrictMonoOn (fun b ↦ q_star (Function.update B₀ κ b) p₀)
          (Metric.ball (B₀ κ) δ) := fun hrpos ↦
      strictMonoOn_ball_of_contDiffAt_deriv_pos hcd_b
        (by rw [hd_b.deriv]; exact div_pos_of_neg_of_neg (neg_neg_of_pos hrpos) hFq)
    refine ⟨hcd_b, hd_b, fun hr0 ↦ ⟨div_nonneg_of_nonpos (neg_nonpos.mpr hr0) hFq.le, ?_⟩,
      fun hrpos ↦ ⟨div_pos_of_neg_of_neg (neg_neg_of_pos hrpos) hFq, hsmono hrpos⟩⟩
    rcases hr0.eq_or_lt with hrzero | hrpos
    · have hcont_at : Tendsto (fun b : ℝ ↦ (gb b, q₀)) (𝓝 (B₀ κ)) (𝓝 u₀) := by
        have hc : ContinuousAt (fun b : ℝ ↦ (gb b, q₀)) (B₀ κ) :=
          (hgb_cd.continuous.prodMk (continuous_const : Continuous fun _ : ℝ ↦ q₀)).continuousAt
        simpa [u₀, hgb_at] using hc.tendsto
      have hev_eq : ∀ᶠ b in 𝓝 (B₀ κ), F (gb b, q₀) = F u₀ ↔ rawSol (gb b) = q₀ :=
        hcont_at.eventually (cdf.eventually_apply_eq_iff_implicitFunction one_ne_zero if₂)
      have hF_const : ∀ b : ℝ, F (gb b, q₀) = F u₀ := fun b ↦ by
        rw [show gb b = (restrictBelief K_j (Function.update B₀ κ b), p₀) by rw [hupd_eq]]
        change restrictedProcurementFOC K_j r' c_base
          ((restrictBelief K_j (Function.update B₀ κ b), p₀), q₀) = F u₀
        rw [restrictedProcurementFOC_restrict, hF_u₀, procurementFOC_apply]
        have hsum_eq : ∑ k ∈ K_j, Function.update B₀ κ b k * r' k q₀ = ∑ k ∈ K_j, B₀ k * r' k q₀ :=
          Finset.sum_congr rfl fun k _ ↦ by
            by_cases hk : k = κ
            · subst hk; simp [← hrzero]
            · simp [Function.update_of_ne hk]
        rw [hsum_eq, ← procurementFOC_apply, hroot]
      obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp
        (hev_eq.mono fun b hb ↦ (hb.mp (hF_const b) : rawSol (gb b) = q₀))
      refine ⟨δ, hδ, fun x hx y hy _ ↦ ?_⟩
      dsimp only
      have hqx : q_star (Function.update B₀ κ x) p₀ = q₀ := by
        simpa [q_star, gb, hupd_eq] using hball hx
      have hqy : q_star (Function.update B₀ κ y) p₀ = q₀ := by
        simpa [q_star, gb, hupd_eq] using hball hy
      rw [hqx, hqy]
    · obtain ⟨δ, hδ, hsm⟩ := hsmono hrpos
      exact ⟨δ, hδ, hsm.monotoneOn⟩

private theorem contDiffAt_deriv_expectedResaleRevenue {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {U : Set ℝ} (hU : IsOpen U) {P_k P'_k P''_k : ℝ → Ω → ℝ}
    {bound₀ bound₁ bound₂ : Ω → ℝ} (hP_meas : ∀ q ∈ U, AEStronglyMeasurable (P_k q) P)
    (hInt₀ : Integrable bound₀ P) (hInt₁ : Integrable bound₁ P) (hInt₂ : Integrable bound₂ P)
    (hBound₀ : ∀ᵐ ω ∂P, ∀ q ∈ U, ‖P_k q ω‖ ≤ bound₀ ω)
    (hBound₁ : ∀ᵐ ω ∂P, ∀ q ∈ U, ‖P'_k q ω‖ ≤ bound₁ ω)
    (hBound₂ : ∀ᵐ ω ∂P, ∀ q ∈ U, ‖P''_k q ω‖ ≤ bound₂ ω)
    (hDeriv₁ : ∀ᵐ ω ∂P, ∀ q ∈ U, HasDerivAt (fun r ↦ P_k r ω) (P'_k q ω) q)
    (hDeriv₂ : ∀ᵐ ω ∂P, ∀ q ∈ U, HasDerivAt (fun r ↦ P'_k r ω) (P''_k q ω) q)
    (hP''_cont : ∀ᵐ ω ∂P, ContinuousOn (fun q ↦ P''_k q ω) U) {q₀ : ℝ} (hq₀ : q₀ ∈ U) :
    ContDiffAt ℝ 1 (deriv (fun q ↦ ∫ ω, P_k q ω * q ∂P)) q₀ := by
  let s : Set ℝ := U ∩ Metric.ball q₀ 1
  have hs_open : IsOpen s := hU.inter Metric.isOpen_ball
  let r' : ℝ → ℝ := deriv (fun q ↦ ∫ ω, P_k q ω * q ∂P)
  have hr'_diff : DifferentiableOn ℝ r' s := fun y hy ↦
    (hasDerivAt_deriv_expectedResaleRevenue hU hP_meas hInt₀ hInt₁ hInt₂ hBound₀ hBound₁ hBound₂
      hDeriv₁ hDeriv₂ hy.1).2.differentiableAt.differentiableWithinAt
  have hP'_meas : ∀ q ∈ U, AEStronglyMeasurable (P'_k q) P :=
    fun q hq ↦ aestronglyMeasurable_of_hasDerivAt hU hP_meas hDeriv₁ hq
  have hP''_meas : ∀ q ∈ U, AEStronglyMeasurable (P''_k q) P :=
    fun q hq ↦ aestronglyMeasurable_of_hasDerivAt hU hP'_meas hDeriv₂ hq
  have hr''_cont : ContinuousOn (deriv r') s := by
    have hint_cont : ContinuousOn (fun y ↦ ∫ ω, (P''_k y ω * y + 2 * P'_k y ω) ∂P) s := by
      refine continuousOn_of_dominated
        (fun y hy ↦ ((hP''_meas y hy.1).mul_const y).add ((hP'_meas y hy.1).const_mul 2))
        (fun y hy ↦ ?_) ((hInt₂.mul_const (|q₀| + 1)).add (hInt₁.const_mul 2)) ?_
      · filter_upwards [hBound₁, hBound₂] with ω h1 h2
        have hy_abs := abs_le_add_one_of_mem_ball hy.2
        calc ‖P''_k y ω * y + 2 * P'_k y ω‖
            ≤ ‖P''_k y ω * y‖ + ‖(2 : ℝ) * P'_k y ω‖ := norm_add_le _ _
          _ = ‖P''_k y ω‖ * |y| + 2 * ‖P'_k y ω‖ := by simp [Real.norm_eq_abs]
          _ ≤ bound₂ ω * (|q₀| + 1) + 2 * bound₁ ω := by
              gcongr; exacts [(norm_nonneg _).trans (h2 y hy.1), h2 y hy.1, h1 y hy.1]
      · filter_upwards [hDeriv₂, hP''_cont] with ω hd2 hc2
        exact ((hc2.mono Set.inter_subset_left).mul continuousOn_id).add
          (continuousOn_const.mul fun y hy ↦ (hd2 y hy.1).continuousAt.continuousWithinAt)
    exact hint_cont.congr fun y hy ↦ (hasDerivAt_deriv_expectedResaleRevenue hU hP_meas hInt₀
      hInt₁ hInt₂ hBound₀ hBound₁ hBound₂ hDeriv₁ hDeriv₂ hy.1).2.deriv
  have hcd_s : ContDiffOn ℝ 1 r' s := by
    rw [show (1 : WithTop ℕ∞) = 0 + 1 from rfl, contDiffOn_succ_iff_deriv_of_isOpen hs_open]
    exact ⟨hr'_diff, fun h ↦ by simp at h, contDiffOn_zero.mpr hr''_cont⟩
  exact hcd_s.contDiffAt (hs_open.mem_nhds ⟨hq₀, Metric.mem_ball_self one_pos⟩)

/-- End-to-end local `C¹` Implicit Function Theorem comparative statics for an interior maximizer
`q₀ ∈ (0, q_max)` of `procurementObjective`: near `(B₀, p₀)`, the implicit optimal quantity
`q_star B p ∈ (0, q_max)` is the unique global maximizer on `[0, q_max]`, is locally `C¹` and
strictly decreasing in `p`, and is locally `C¹` in each belief `B κ` (`κ ∈ K_j`) with derivative
sharing the sign of marginal expected resale revenue. -/
theorem comparative_statics_implicit_from_model {V Ω : Type*} [DecidableEq V] [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (K_j : Finset V) (hK : K_j.Nonempty)
    (B₀ : V → ℝ) (p₀ : ℝ) {q_max : ℝ} {U : Set ℝ} (hU : IsOpen U) (hIU : Set.Icc 0 q_max ⊆ U)
    (P_resale P'_resale P''_resale : V → ℝ → Ω → ℝ) (bound₀ bound₁ bound₂ : V → Ω → ℝ)
    (β_i : ℝ → ℝ) (hB₀_pos : ∀ k ∈ K_j, 0 < B₀ k)
    (hP_meas : ∀ k ∈ K_j, ∀ q ∈ U, AEStronglyMeasurable (P_resale k q) P)
    (hInt₀ : ∀ k ∈ K_j, Integrable (bound₀ k) P) (hInt₁ : ∀ k ∈ K_j, Integrable (bound₁ k) P)
    (hInt₂ : ∀ k ∈ K_j, Integrable (bound₂ k) P)
    (hBound₀ : ∀ k ∈ K_j, ∀ᵐ ω ∂P, ∀ q ∈ U, ‖P_resale k q ω‖ ≤ bound₀ k ω)
    (hBound₁ : ∀ k ∈ K_j, ∀ᵐ ω ∂P, ∀ q ∈ U, ‖P'_resale k q ω‖ ≤ bound₁ k ω)
    (hBound₂ : ∀ k ∈ K_j, ∀ᵐ ω ∂P, ∀ q ∈ U, ‖P''_resale k q ω‖ ≤ bound₂ k ω)
    (hDeriv₁ : ∀ k ∈ K_j, ∀ᵐ ω ∂P, ∀ q ∈ U,
      HasDerivAt (fun r ↦ P_resale k r ω) (P'_resale k q ω) q)
    (hDeriv₂ : ∀ k ∈ K_j, ∀ᵐ ω ∂P, ∀ q ∈ U,
      HasDerivAt (fun r ↦ P'_resale k r ω) (P''_resale k q ω) q)
    (hP''_cont : ∀ k ∈ K_j, ∀ᵐ ω ∂P, ContinuousOn (fun q ↦ P''_resale k q ω) U)
    (hP'_neg : ∀ k ∈ K_j, ∀ q ∈ Set.Icc 0 q_max, ∀ᵐ ω ∂P, P'_resale k q ω < 0)
    (hP''_nonpos : ∀ k ∈ K_j, ∀ q ∈ Set.Icc 0 q_max, ∀ᵐ ω ∂P, P''_resale k q ω ≤ 0)
    (hβ_cd : ∀ q ∈ U, ContDiffAt ℝ 2 β_i q)
    (hc'_nonneg : ∀ q ∈ Set.Icc 0 q_max, 0 ≤ deriv (effectiveUnitCost p₀ β_i) q)
    (hc''_nonneg : ∀ q ∈ Set.Icc 0 q_max, 0 ≤ deriv^[2] (effectiveUnitCost p₀ β_i) q)
    {q₀ : ℝ} (hq₀ : q₀ ∈ Set.Ioo 0 q_max)
    (hmax₀ : IsMaxOn (procurementObjective K_j B₀ P_resale P p₀ β_i) (Set.Icc 0 q_max) q₀) :
    let r' : V → ℝ → ℝ := fun k q ↦ deriv (fun r ↦ ∫ ω, P_resale k r ω * r ∂P) q
    let F_q : ℝ := (∑ k ∈ K_j, B₀ k * deriv^[2] (fun r ↦ ∫ ω, P_resale k r ω * r ∂P) q₀) -
      (deriv^[2] (effectiveUnitCost p₀ β_i) q₀ * q₀ + 2 * deriv (effectiveUnitCost p₀ β_i) q₀)
    F_q < 0 ∧
      ∃ q_star : (V → ℝ) → ℝ → ℝ,
        q_star B₀ p₀ = q₀ ∧
        (∀ᶠ bp in 𝓝 (B₀, p₀), q_star bp.1 bp.2 ∈ Set.Ioo 0 q_max ∧
          IsMaxOn (procurementObjective K_j bp.1 P_resale P bp.2 β_i) (Set.Icc 0 q_max)
            (q_star bp.1 bp.2) ∧
          ∀ q ∈ Set.Icc 0 q_max,
            IsMaxOn (procurementObjective K_j bp.1 P_resale P bp.2 β_i) (Set.Icc 0 q_max) q →
              q = q_star bp.1 bp.2) ∧
        ContDiffAt ℝ 1 (fun p ↦ q_star B₀ p) p₀ ∧
        HasDerivAt (fun p ↦ q_star B₀ p) (1 / F_q) p₀ ∧ 1 / F_q < 0 ∧
        (∃ δ > 0, StrictAntiOn (fun p ↦ q_star B₀ p) (Metric.ball p₀ δ)) ∧
        ∀ κ ∈ K_j,
          ContDiffAt ℝ 1 (fun b ↦ q_star (Function.update B₀ κ b) p₀) (B₀ κ) ∧
          HasDerivAt (fun b ↦ q_star (Function.update B₀ κ b) p₀) (-r' κ q₀ / F_q) (B₀ κ) ∧
          (0 ≤ r' κ q₀ → 0 ≤ -r' κ q₀ / F_q ∧
            ∃ δ > 0, MonotoneOn (fun b ↦ q_star (Function.update B₀ κ b) p₀)
              (Metric.ball (B₀ κ) δ)) ∧
          (0 < r' κ q₀ → 0 < -r' κ q₀ / F_q ∧
            ∃ δ > 0, StrictMonoOn (fun b ↦ q_star (Function.update B₀ κ b) p₀)
              (Metric.ball (B₀ κ) δ)) := by
  intro r' F_q
  let c_base : ℝ → ℝ := fun q ↦ -β_i q
  have hc_eq : ∀ p : ℝ, effectiveUnitCost p β_i = fun q ↦ p + c_base q :=
    fun p ↦ funext fun q ↦ by simp [effectiveUnitCost_apply, c_base, sub_eq_add_neg]
  have hd1_eq : ∀ p : ℝ, deriv (effectiveUnitCost p β_i) = deriv c_base := fun p ↦ by
    ext q; rw [hc_eq p, deriv_const_add]
  have hd2_eq : ∀ p : ℝ, deriv^[2] (effectiveUnitCost p β_i) = deriv^[2] c_base := fun p ↦ by
    change deriv (deriv (effectiveUnitCost p β_i)) = deriv (deriv c_base); rw [hd1_eq p]
  have hc_cd : ∀ q ∈ U, ContDiffAt ℝ 2 c_base q := fun q hq ↦ (hβ_cd q hq).neg
  have hc₁_all : ∀ p : ℝ, ∀ q ∈ U, DifferentiableAt ℝ (effectiveUnitCost p β_i) q :=
    fun p q hq ↦ by
      rw [hc_eq p]
      exact ((hc_cd q hq).of_le (by norm_num)).differentiableAt one_ne_zero |>.const_add p
  have hc₂_all : ∀ p : ℝ, ∀ q ∈ U, DifferentiableAt ℝ (deriv (effectiveUnitCost p β_i)) q :=
    fun p q hq ↦ by
      rw [hd1_eq p]
      exact ((hc_cd q hq).derivWithin (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hq₀_icc : q₀ ∈ Set.Icc 0 q_max := Set.Ioo_subset_Icc_self hq₀
  have hq₀_U : q₀ ∈ U := hIU hq₀_icc
  have hfoc₀ := optimalProcurement_interior_foc K_j B₀ hU P_resale P'_resale bound₀ bound₁ p₀ β_i
    hP_meas hInt₀ hInt₁ hBound₀ hBound₁ hDeriv₁ (hc₁_all p₀) hq₀ hq₀_U hmax₀
  have hroot : procurementFOC K_j r' c_base ((B₀, p₀), q₀) = 0 := by
    rw [procurementFOC_apply, ← hd1_eq p₀]
    have hcost_q₀ : effectiveUnitCost p₀ β_i q₀ = c_base q₀ + p₀ := by
      simp [effectiveUnitCost_apply, c_base]; ring
    linarith [hfoc₀, hcost_q₀]
  have hr'_cd : ∀ k ∈ K_j, ContDiffAt ℝ 1 (r' k) q₀ := fun k hk ↦
    contDiffAt_deriv_expectedResaleRevenue hU (hP_meas k hk) (hInt₀ k hk) (hInt₁ k hk)
      (hInt₂ k hk) (hBound₀ k hk) (hBound₁ k hk) (hBound₂ k hk) (hDeriv₁ k hk) (hDeriv₂ k hk)
      (hP''_cont k hk) hq₀_U
  obtain ⟨k_wit, hk_wit⟩ := hK
  have hRev_neg := sum_mul_neg_of_nonneg_of_pos K_j B₀
    (fun k ↦ deriv^[2] (fun s ↦ ∫ ω, P_resale k s ω * s ∂P) q₀) (fun k hk ↦ (hB₀_pos k hk).le)
    ⟨k_wit, hk_wit, hB₀_pos k_wit hk_wit⟩ fun k hk ↦ deriv2_expectedResaleRevenue_lt_zero hU hIU
      (hP_meas k hk) (hInt₀ k hk) (hInt₁ k hk) (hInt₂ k hk) (hBound₀ k hk) (hBound₁ k hk)
      (hBound₂ k hk) (hDeriv₁ k hk) (hDeriv₂ k hk) (hP'_neg k hk) (hP''_nonpos k hk) hq₀_icc
  have hCost_nn := add_nonneg (mul_nonneg (hc''_nonneg q₀ hq₀_icc) hq₀_icc.1)
    (mul_nonneg two_pos.le (hc'_nonneg q₀ hq₀_icc))
  have hFq_lt : F_q < 0 := sub_neg.mpr (lt_of_lt_of_le hRev_neg hCost_nn)
  have hFq_eq : (∑ k ∈ K_j, B₀ k * deriv (r' k) q₀) -
      (deriv^[2] c_base q₀ * q₀ + 2 * deriv c_base q₀) = F_q := by
    simp only [F_q, r', hd1_eq p₀, hd2_eq p₀]; rfl
  obtain ⟨q_star, hself, hev_foc, -, hcd_p, hd_p, hneg_p, hanti_p, hbelief⟩ :=
    comparative_statics_implicit K_j r' c_base B₀ p₀ q₀ q_max hq₀ hroot hr'_cd
      (hc_cd q₀ hq₀_U) (hFq_eq.symm ▸ hFq_lt)
  rw [hFq_eq] at hd_p hneg_p hbelief
  have hev_Bpos : ∀ᶠ bp : (V → ℝ) × ℝ in 𝓝 (B₀, p₀), ∀ k ∈ K_j, 0 < bp.1 k :=
    (Filter.eventually_all_finset K_j).mpr fun k hk ↦
      ((continuous_apply k).comp continuous_fst).continuousAt.eventually
        (Ioi_mem_nhds (hB₀_pos k hk))
  refine ⟨hFq_lt, q_star, hself, (hev_foc.and hev_Bpos).mono fun bp ⟨⟨hq_ioo, hfoc_bp⟩, hBp⟩ ↦
    ⟨hq_ioo, ?_⟩, hcd_p, hd_p, hneg_p, hanti_p, hbelief⟩
  have hq_icc : q_star bp.1 bp.2 ∈ Set.Icc 0 q_max := Set.Ioo_subset_Icc_self hq_ioo
  have hConc_bp := strictConcaveOn_procurementObjective K_j bp.1 hU hIU P_resale P'_resale
    P''_resale bound₀ bound₁ bound₂ bp.2 β_i (fun k hk ↦ (hBp k hk).le)
    ⟨k_wit, hk_wit, hBp k_wit hk_wit⟩ hP_meas hInt₀ hInt₁ hInt₂ hBound₀ hBound₁ hBound₂ hDeriv₁
    hDeriv₂ hP'_neg hP''_nonpos (hc₁_all bp.2) (hc₂_all bp.2)
    (fun q hq ↦ by rw [hd1_eq bp.2, ← hd1_eq p₀]; exact hc'_nonneg q hq)
    (fun q hq ↦ by rw [hd2_eq bp.2, ← hd2_eq p₀]; exact hc''_nonneg q hq)
  have hd_zero : HasDerivAt (procurementObjective K_j bp.1 P_resale P bp.2 β_i) 0
      (q_star bp.1 bp.2) := by
    refine (hasDerivAt_procurementObjective K_j bp.1 hU hP_meas hInt₀ hInt₁ hBound₀ hBound₁
      hDeriv₁ (hc₁_all bp.2) (hIU hq_icc)).congr_deriv ?_
    rw [procurementFOC_apply] at hfoc_bp
    have hcost_bp : effectiveUnitCost bp.2 β_i (q_star bp.1 bp.2) =
        c_base (q_star bp.1 bp.2) + bp.2 := by simp [effectiveUnitCost_apply, c_base]; ring
    rw [hd1_eq bp.2, hcost_bp]; linarith [hfoc_bp]
  exact isMaxOn_and_unique_of_strictConcaveOn_hasDerivAt_zero hConc_bp hq_icc hd_zero

/-! ### Intended-Domain Non-Vacuity Witness -/

/-- Concrete intended-domain witness on a single-customer linear inverse-demand market
`P_resale k q ω = linearDemandPrice a₀ b₀ q` (`0 < b₀`), trust belief `B 0 ∈ (0, 1)`, zero volume
rebate, and supplier price `0 < p_i < B 0 * a₀`: `q_opt = (B 0 * a₀ - p_i) / (2 * B 0 * b₀)` is
the unique global maximizer on `[0, q_max]`, expected distributor profit is strictly increasing in
`B 0`, the interior first-order condition holds, and the local `C¹` optimal procurement function
satisfies `∂q*/∂p_i = -1 / (2 * B 0 * b₀) < 0` and `∂q*/∂B_0 = p_i / (2 * B 0 ^ 2 * b₀) > 0`. -/
theorem linearMarket_procurement_witness {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {a₀ b₀ p_i q_max : ℝ} (B : ℕ → ℝ)
    (hb₀ : 0 < b₀) (hB : B 0 ∈ Set.Ioo (0 : ℝ) 1) (hp_pos : 0 < p_i)
    (hp_lt : p_i < B 0 * a₀) (hq_max : (B 0 * a₀ - p_i) / (2 * B 0 * b₀) < q_max) :
    let P_lin : ℕ → ℝ → Ω → ℝ := fun _ q _ ↦ linearDemandPrice a₀ b₀ q
    let q_opt : ℝ := (B 0 * a₀ - p_i) / (2 * B 0 * b₀)
    q_opt ∈ Set.Ioo 0 q_max ∧
      StrictMono (fun b ↦ ∫ ω, realizedDistributorProfit ({0} : Finset ℕ)
        (Function.update B 0 b) P_lin (fun _ ↦ q_opt) p_i (fun _ ↦ 0) q_opt ω ∂P) ∧
      IsMaxOn (procurementObjective ({0} : Finset ℕ) B P_lin P p_i (fun _ ↦ 0))
        (Set.Icc 0 q_max) q_opt ∧
      (∀ q ∈ Set.Icc 0 q_max,
        IsMaxOn (procurementObjective ({0} : Finset ℕ) B P_lin P p_i (fun _ ↦ 0))
          (Set.Icc 0 q_max) q → q = q_opt) ∧
      B 0 * (a₀ - 2 * b₀ * q_opt) = p_i ∧
      ∃ q_star : (ℕ → ℝ) → ℝ → ℝ, q_star B p_i = q_opt ∧
        HasDerivAt (fun p ↦ q_star B p) (-1 / (2 * B 0 * b₀)) p_i ∧ -1 / (2 * B 0 * b₀) < 0 ∧
        HasDerivAt (fun b ↦ q_star (Function.update B 0 b) p_i)
          (p_i / (2 * B 0 ^ 2 * b₀)) (B 0) ∧ 0 < p_i / (2 * B 0 ^ 2 * b₀) := by
  intro P_lin q_opt
  have hB_pos : 0 < B 0 := hB.1
  have hB_ne : B 0 ≠ 0 := hB_pos.ne'
  have hb_ne : b₀ ≠ 0 := hb₀.ne'
  have hden_pos : 0 < 2 * B 0 * b₀ := by positivity
  have hq_pos : 0 < q_opt := div_pos (sub_pos.mpr hp_lt) hden_pos
  have hq_ioo : q_opt ∈ Set.Ioo 0 q_max := ⟨hq_pos, hq_max⟩
  have hq_icc : q_opt ∈ Set.Icc 0 q_max := Set.Ioo_subset_Icc_self hq_ioo
  have hqmax_nn : 0 ≤ q_max := (hq_pos.trans hq_max).le
  have hP_qopt_pos : 0 < linearDemandPrice a₀ b₀ q_opt := by
    have heq : linearDemandPrice a₀ b₀ q_opt = (B 0 * a₀ + p_i) / (2 * B 0) := by
      simp only [linearDemandPrice_apply, q_opt]; field_simp; ring
    have hBa_pos : 0 < B 0 * a₀ := hp_pos.trans hp_lt
    rw [heq]; positivity
  have hsmono : StrictMono (fun b ↦ ∫ ω, realizedDistributorProfit ({0} : Finset ℕ)
      (Function.update B 0 b) P_lin (fun _ ↦ q_opt) p_i (fun _ ↦ 0) q_opt ω ∂P) := by
    refine strictMono_expectedDistributorProfit_belief ({0} : Finset ℕ)
      (Finset.mem_singleton_self 0) B P_lin (fun _ ↦ q_opt) p_i (fun _ ↦ 0) q_opt
      (fun _ _ ↦ integrable_const (linearDemandPrice a₀ b₀ q_opt * q_opt)) ?_
    simp only [P_lin, integral_const, Measure.real, measure_univ, ENNReal.toReal_one, one_smul]
    exact mul_pos hP_qopt_pos hq_pos
  have hmax_opt : IsMaxOn (procurementObjective ({0} : Finset ℕ) B P_lin P p_i (fun _ ↦ 0))
      (Set.Icc 0 q_max) q_opt := isMaxOn_iff.mpr fun q _ ↦ by
    have hsq : procurementObjective ({0} : Finset ℕ) B P_lin P p_i (fun _ ↦ 0) q_opt -
        procurementObjective ({0} : Finset ℕ) B P_lin P p_i (fun _ ↦ 0) q =
        B 0 * b₀ * (q - q_opt) ^ 2 := by
      simp only [procurementObjective_apply, P_lin, linearDemandPrice_apply, Finset.sum_singleton,
        integral_const, Measure.real, measure_univ, ENNReal.toReal_one, one_smul, sub_zero, q_opt]
      field_simp; ring
    have hnn : 0 ≤ B 0 * b₀ * (q - q_opt) ^ 2 := by positivity
    linarith
  have hc_const : effectiveUnitCost p_i (fun _ ↦ 0) = fun _ ↦ p_i := funext fun _ ↦ by simp
  have hPlin_eq : linearDemandPrice a₀ b₀ = fun q ↦ a₀ - b₀ * q :=
    funext (linearDemandPrice_apply a₀ b₀)
  obtain ⟨q_u, -, hq_u_uniq⟩ :=
    existsUnique_optimalProcurement_of_concave (P := P) ({0} : Finset ℕ) B hqmax_nn P_lin p_i
      (fun _ ↦ 0) (fun k hk ↦ by rw [Finset.mem_singleton.mp hk]; exact hB_pos.le)
      ⟨0, Finset.mem_singleton_self 0, hB_pos⟩
      (fun _ _ q _ ↦ integrable_const (linearDemandPrice a₀ b₀ q))
      (fun _ _ ↦ Eventually.of_forall fun _ ↦ by
        change ContinuousOn (linearDemandPrice a₀ b₀) (Set.Icc 0 q_max); rw [hPlin_eq]
        exact (continuous_const.sub (continuous_const.mul continuous_id)).continuousOn)
      (fun _ _ ↦ Eventually.of_forall fun _ _ _ _ _ hxy ↦ by
        simp only [P_lin, linearDemandPrice_apply]; nlinarith)
      (fun _ _ ↦ Eventually.of_forall fun _ ↦
        ⟨convex_Icc 0 q_max, fun x _ y _ a b _ _ hab ↦ by
          simp only [P_lin, linearDemandPrice_apply, smul_eq_mul]
          have hid : a * (a₀ - b₀ * x) + b * (a₀ - b₀ * y) =
              (a + b) * a₀ - b₀ * (a * x + b * y) := by ring
          rw [hab, one_mul] at hid; linarith⟩)
      (hc_const ▸ continuousOn_const) (fun _ _ _ _ _ ↦ by simp [effectiveUnitCost_apply])
      (hc_const ▸ convexOn_const p_i (convex_Icc 0 q_max))
  have huniq_opt : ∀ q ∈ Set.Icc 0 q_max,
      IsMaxOn (procurementObjective ({0} : Finset ℕ) B P_lin P p_i (fun _ ↦ 0))
        (Set.Icc 0 q_max) q → q = q_opt :=
    fun q hq hqm ↦ (hq_u_uniq q ⟨hq, hqm⟩).trans (hq_u_uniq q_opt ⟨hq_icc, hmax_opt⟩).symm
  have hfoc_lin : B 0 * (a₀ - 2 * b₀ * q_opt) = p_i := by simp only [q_opt]; field_simp; ring
  have hBound₀ : ∀ k ∈ ({0} : Finset ℕ), ∀ᵐ ω ∂P, ∀ q ∈ Set.Ioo (-1 : ℝ) (q_max + 1),
      ‖P_lin k q ω‖ ≤ |a₀| + b₀ * (q_max + 1) :=
    fun _ _ ↦ Eventually.of_forall fun _ q hq ↦ by
      simp only [P_lin, linearDemandPrice_apply, Real.norm_eq_abs]
      have hq_abs : |q| ≤ q_max + 1 := abs_le.mpr ⟨by linarith [hq.1, hqmax_nn], hq.2.le⟩
      calc |a₀ - b₀ * q| ≤ |a₀| + |b₀ * q| := abs_sub _ _
        _ = |a₀| + b₀ * |q| := by rw [abs_mul, abs_of_pos hb₀]
        _ ≤ |a₀| + b₀ * (q_max + 1) := by gcongr
  obtain ⟨_, q_star, hself_cs, -, -, hd_p_cs, -, -, hbel_cs⟩ :=
    comparative_statics_implicit_from_model ({0} : Finset ℕ) (Finset.singleton_nonempty 0)
      B p_i isOpen_Ioo (fun q hq ↦ ⟨by linarith [hq.1], by linarith [hq.2]⟩)
      P_lin (fun _ _ _ ↦ -b₀) (fun _ _ _ ↦ 0)
      (fun _ _ ↦ |a₀| + b₀ * (q_max + 1)) (fun _ _ ↦ b₀) (fun _ _ ↦ 0) (fun _ ↦ 0)
      (fun k hk ↦ by rw [Finset.mem_singleton.mp hk]; exact hB_pos)
      (fun _ _ _ _ ↦ aestronglyMeasurable_const)
      (fun _ _ ↦ integrable_const (|a₀| + b₀ * (q_max + 1)))
      (fun _ _ ↦ integrable_const b₀) (fun _ _ ↦ integrable_const 0)
      hBound₀ (fun _ _ ↦ Eventually.of_forall fun _ _ _ ↦ by
        simp [Real.norm_eq_abs, abs_of_pos hb₀])
      (fun _ _ ↦ Eventually.of_forall fun _ _ _ ↦ by simp)
      (fun _ _ ↦ Eventually.of_forall fun _ q _ ↦ by
        simp only [P_lin]; rw [hPlin_eq]
        exact ((hasDerivAt_const q a₀).fun_sub ((hasDerivAt_id' q).const_mul b₀)).congr_deriv
          (by ring))
      (fun _ _ ↦ Eventually.of_forall fun _ q _ ↦ hasDerivAt_const q (-b₀))
      (fun _ _ ↦ Eventually.of_forall fun _ ↦ continuousOn_const)
      (fun _ _ _ _ ↦ Eventually.of_forall fun _ ↦ neg_lt_zero.mpr hb₀)
      (fun _ _ _ _ ↦ Eventually.of_forall fun _ ↦ le_rfl) (fun _ _ ↦ contDiffAt_const)
      (fun q _ ↦ by rw [hc_const, deriv_const])
      (fun q _ ↦ by
        change 0 ≤ deriv (deriv (effectiveUnitCost p_i (fun _ ↦ 0))) q
        rw [hc_const, deriv_const', deriv_const])
      hq_ioo hmax_opt
  obtain ⟨-, hd_b_cs, -, -⟩ := hbel_cs 0 (Finset.mem_singleton_self 0)
  have hr'_eq : deriv (fun r ↦ ∫ ω, P_lin 0 r ω * r ∂P) = fun r ↦ a₀ - 2 * b₀ * r := by
    have hR : (fun r ↦ ∫ ω, P_lin 0 r ω * r ∂P) = fun r ↦ a₀ * r - b₀ * r ^ 2 := by
      ext r; simp [P_lin, linearDemandPrice_apply, Measure.real]; ring
    rw [hR]; ext r
    exact ((((hasDerivAt_id' r).const_mul a₀).fun_sub
      ((hasDerivAt_pow 2 r).const_mul b₀)).congr_deriv (by ring)).deriv
  have hr''_qopt : deriv^[2] (fun r ↦ ∫ ω, P_lin 0 r ω * r ∂P) q_opt = -2 * b₀ := by
    change deriv (deriv (fun r ↦ ∫ ω, P_lin 0 r ω * r ∂P)) q_opt = -2 * b₀; rw [hr'_eq]
    exact (((hasDerivAt_const q_opt a₀).fun_sub
      ((hasDerivAt_id' q_opt).const_mul (2 * b₀))).congr_deriv (by ring)).deriv
  have hFq_val :
      (∑ k ∈ ({0} : Finset ℕ), B k * deriv^[2] (fun r ↦ ∫ ω, P_lin k r ω * r ∂P) q_opt) -
        (deriv^[2] (effectiveUnitCost p_i (fun _ ↦ 0)) q_opt * q_opt +
          2 * deriv (effectiveUnitCost p_i (fun _ ↦ 0)) q_opt) = -2 * B 0 * b₀ := by
    change (∑ k ∈ ({0} : Finset ℕ), B k * deriv^[2] (fun r ↦ ∫ ω, P_lin k r ω * r ∂P) q_opt) -
      (deriv (deriv (effectiveUnitCost p_i (fun _ ↦ 0))) q_opt * q_opt +
        2 * deriv (effectiveUnitCost p_i (fun _ ↦ 0)) q_opt) = -2 * B 0 * b₀
    rw [Finset.sum_singleton, hr''_qopt, hc_const, deriv_const', deriv_const]; ring
  have hd_p_final : HasDerivAt (fun p ↦ q_star B p) (-1 / (2 * B 0 * b₀)) p_i :=
    hd_p_cs.congr_deriv (by rw [hFq_val]; field_simp)
  have hd_b_final : HasDerivAt (fun b ↦ q_star (Function.update B 0 b) p_i)
      (p_i / (2 * B 0 ^ 2 * b₀)) (B 0) := by
    refine hd_b_cs.congr_deriv ?_
    dsimp only; rw [hFq_val, hr'_eq]; dsimp only
    rw [show a₀ - 2 * b₀ * q_opt = p_i / B 0 from (eq_div_iff hB_ne).mpr (by linarith [hfoc_lin])]
    field_simp
  exact ⟨hq_ioo, hsmono, hmax_opt, huniq_opt, hfoc_lin, q_star, hself_cs, hd_p_final,
    div_neg_of_neg_of_pos (by norm_num) hden_pos, hd_b_final, by positivity⟩

end Papers.arxiv_2601_11566

end
