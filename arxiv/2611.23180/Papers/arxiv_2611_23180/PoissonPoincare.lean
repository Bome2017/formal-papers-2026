module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guy Blachar, Jonathan Hermon, Justin Salez,
   "Cutoff on abelian groups", arXiv:2611.23180, https://arxiv.org/abs/2611.23180. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Distributions.Poisson.Basic
public import Papers.arxiv_2611_23180.PoincareBirthDeath

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Stirling
import TauCeti.Probability.Concentration.EfronStein
import TauCeti.Probability.Distributions.Poisson.Basic

/-!
# Weighted Poincaré Inequalities for Poisson and Product Poisson Distributions

This module establishes the weighted Poincaré inequalities for one-dimensional Poisson
distributions and finite product Poisson distributions on `Fin d → ℕ`.

## Main declarations

* `ProbabilityTheory.prop1_proof_bound_counterexample`: counterexample showing that the bound
  claimed for $t < 1$ in the proof of Proposition 1 fails near $t = 1$.
* `ProbabilityTheory.poisson_poincare_ennreal`, `ProbabilityTheory.poisson_poincare_real`,
  `ProbabilityTheory.poisson_poincare_real_of_bounded`: weighted Poincaré inequality for the
  Poisson distribution.
* `ProbabilityTheory.poisson_tensor_poincare_ennreal`,
  `ProbabilityTheory.poisson_tensor_poincare_real`,
  `ProbabilityTheory.poisson_tensor_poincare_real_of_bounded`: tensorized weighted Poincaré
  inequality for finite products of Poisson distributions.

## Source correspondence

* `draft.tex` (`arXiv:2611.23180v1`):
  * Proposition 1 (`\label{pr:poisson}`): `ProbabilityTheory.poisson_poincare_ennreal`,
    `ProbabilityTheory.poisson_poincare_real`,
    `ProbabilityTheory.poisson_poincare_real_of_bounded`.
  * Proposition 2 (`\label{pr:tensor}`): `ProbabilityTheory.poisson_tensor_poincare_ennreal`,
    `ProbabilityTheory.poisson_tensor_poincare_real`,
    `ProbabilityTheory.poisson_tensor_poincare_real_of_bounded`.

## Formalization notes

* In `draft.tex` (`arXiv:2611.23180v1`, proof of Proposition 1, line 276), the intermediate lower
  bound $\phi(t) / (t e^{2t}) \ge 1 / (3 t e^2 \log(1/t))$ is stated for all $t < 1$; this fails
  as $t \to 1^-$ (see `ProbabilityTheory.prop1_proof_bound_counterexample` at $t = 9/10$).
  Splitting at $t = e^{-1}$ repairs the proof without changing the proposition statement.
-/

@[expose] public section

open MeasureTheory Filter Finset
open scoped Topology ENNReal NNReal BigOperators

open ProbabilityTheory

namespace Papers.arxiv_2611_23180

/-! ### 1. Weighted Poincaré Inequality for the Poisson Distribution (`\label{pr:poisson}`) -/

section Poisson

/-- Counterexample to the intermediate bound
$\frac{\phi(t)}{t e^{2t}} \ge \frac{1}{3 t e^2 \log(1/t)}$ claimed for all $t < 1$ in the proof
of Proposition 1 (`draft.tex`, line 276), evaluated at $t = 9/10$. -/
theorem prop1_proof_bound_counterexample :
    phi (9 / 10) / ((9 / 10) * Real.exp (2 * (9 / 10))) <
      1 / (3 * (9 / 10) * Real.exp 2 * Real.log (1 / (9 / 10))) := by
  have hphi : phi (9 / 10) < 1 / 2 := by
    rw [← phi_one]
    exact strictMonoOn_phi (by norm_num) (by norm_num) (by norm_num)
  have hexp1 : (19 : ℝ) / 10 < Real.exp (9 / 10) := by
    linarith [Real.add_one_lt_exp (show (9 / 10 : ℝ) ≠ 0 by norm_num)]
  have hexp2 : (3 : ℝ) < (9 / 10 : ℝ) * Real.exp (2 * (9 / 10)) := by
    rw [show 2 * (9 / 10 : ℝ) = 9 / 10 + 9 / 10 by ring, Real.exp_add]
    nlinarith
  have h_lhs : phi (9 / 10) / ((9 / 10) * Real.exp (2 * (9 / 10))) < 1 / 6 := by
    rw [div_lt_iff₀ (by positivity)]
    nlinarith
  have hlog_pos : 0 < Real.log (1 / (9 / 10)) := Real.log_pos (by norm_num)
  have hlog_le : Real.log (1 / (9 / 10)) ≤ 1 / 9 := by
    linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 1 / (9 / 10) by norm_num)]
  have he2 : Real.exp 2 < 9 := by
    rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
    nlinarith [Real.exp_one_lt_d9, Real.exp_pos 1]
  have h_den : 3 * (9 / 10) * Real.exp 2 * Real.log (1 / (9 / 10)) < 6 := by
    nlinarith
  have h_rhs : (1 : ℝ) / 6 < 1 / (3 * (9 / 10) * Real.exp 2 * Real.log (1 / (9 / 10))) :=
    one_div_lt_one_div_of_lt (by positivity) h_den
  linarith

private lemma factorial_le_three_mul_sqrt {n : ℕ} (hn : 0 < n) :
    (Nat.factorial n : ℝ) ≤ 3 * Real.sqrt n * (n / Real.exp 1) ^ n := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  have hlog := Stirling.log_stirlingSeq'_antitone (Nat.zero_le m)
  simp only [Function.comp_apply, Nat.succ_eq_add_one, zero_add] at hlog
  have hs_pos : 0 < Stirling.stirlingSeq (m + 1) := by
    rw [Stirling.stirlingSeq]
    positivity
  have h1_pos : 0 < Stirling.stirlingSeq 1 := by
    rw [Stirling.stirlingSeq_one]
    positivity
  have hs_le : Stirling.stirlingSeq (m + 1) ≤ Real.exp 1 / Real.sqrt 2 := by
    rw [← Stirling.stirlingSeq_one]
    exact (Real.log_le_log_iff hs_pos h1_pos).mp hlog
  rw [Stirling.stirlingSeq] at hs_le
  have hden_pos : 0 <
      Real.sqrt (2 * ((m + 1 : ℕ) : ℝ)) * (((m + 1 : ℕ) : ℝ) / Real.exp 1) ^ (m + 1) := by
    positivity
  rw [div_le_iff₀ hden_pos] at hs_le
  have hsqrt : (Real.exp 1 / Real.sqrt 2) * Real.sqrt (2 * ((m + 1 : ℕ) : ℝ)) =
      Real.exp 1 * Real.sqrt ((m + 1 : ℕ) : ℝ) := by
    rw [Real.sqrt_mul (by norm_num)]
    field_simp
  calc (Nat.factorial (m + 1) : ℝ)
      ≤ ((Real.exp 1 / Real.sqrt 2) * Real.sqrt (2 * ((m + 1 : ℕ) : ℝ))) *
          (((m + 1 : ℕ) : ℝ) / Real.exp 1) ^ (m + 1) := by
          simpa [mul_assoc] using hs_le
    _ = (Real.exp 1 * Real.sqrt ((m + 1 : ℕ) : ℝ)) *
          (((m + 1 : ℕ) : ℝ) / Real.exp 1) ^ (m + 1) := by rw [hsqrt]
    _ ≤ (3 * Real.sqrt ((m + 1 : ℕ) : ℝ)) *
          (((m + 1 : ℕ) : ℝ) / Real.exp 1) ^ (m + 1) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          exact mul_le_mul_of_nonneg_right (by linarith [Real.exp_one_lt_d9]) (Real.sqrt_nonneg _)

private def natSumEquivInt : ℕ ⊕ ℕ ≃ ℤ where
  toFun := Sum.elim (fun n ↦ (n : ℤ)) (fun n ↦ -((n + 1 : ℕ) : ℤ))
  invFun z := if 0 ≤ z then Sum.inl z.toNat else Sum.inr (-z - 1).toNat
  left_inv s := by
    rcases s with n | n <;> dsimp only [Sum.elim_inl, Sum.elim_inr]
    · split_ifs with h
      · simp
      · omega
    · split_ifs with h
      · omega
      · congr 1; omega
  right_inv z := by
    dsimp only
    split_ifs
    · simp only [Sum.elim_inl]; omega
    · simp only [Sum.elim_inr]; omega

/-- **Proposition 1 (`\label{pr:poisson}`): Weighted Poincaré inequality for the Poisson
distribution (`ℝ≥0∞` form).** -/
theorem poisson_poincare_ennreal {t : ℝ} (ht : 0 < t) {f : ℕ → ℝ}
    (hf : MemLp f 2 (poissonMeasure t.toNNReal)) :
    ENNReal.ofReal Var[f; poissonMeasure t.toNNReal] ≤
      ENNReal.ofReal (psiPoincare t) *
        ∑' x : ℕ, ENNReal.ofReal (phiWeight ((poissonMeasure t.toNNReal).real {x})
          ((poissonMeasure t.toNNReal).real {x + 1}) * (f (x + 1) - f x) ^ 2) := by
  let r : ℝ≥0 := t.toNNReal
  have hr : (r : ℝ) = t := Real.coe_toNNReal t ht.le
  have hr_pos : 0 < r := Real.toNNReal_pos.mpr ht
  let I : Set ℤ := Set.Ici 0
  have hI : I.OrdConnected := Set.ordConnected_Ici
  have hne : ∃ a ∈ I, ∃ b ∈ I, a ≠ b := ⟨0, Set.mem_Ici.mpr le_rfl, 1, by simp [I], by omega⟩
  let π : ℤ → ℝ := fun z ↦ if 0 ≤ z then (poissonMeasure r).real {z.toNat} else 0
  let qPlus : ℤ → ℝ := fun z ↦ if 0 ≤ z then phi (t / (z.toNat + 1 : ℝ)) else 0
  let qMinus : ℤ → ℝ := fun z ↦ if 0 < z then (z.toNat : ℝ) / t * phi (t / (z.toNat : ℝ)) else 0
  have hπ_out : ∀ z ∉ I, π z = 0 := fun z hz ↦ by
    have hz' : ¬ 0 ≤ z := hz
    simp [π, hz']
  have hπ_pos : ∀ z ∈ I, 0 < π z := fun z hz ↦ by
    have hz' : 0 ≤ z := hz
    simp only [π, hz', ↓reduceIte]
    exact poissonMeasure_real_singleton_pos z.toNat hr_pos
  have hπ_sum : ∑' z : ℤ, π z = 1 := by
    have h1 : (fun n : ℕ ↦ π (n : ℤ)) =
        fun n : ℕ ↦ Real.exp (-t) * t ^ n / (Nat.factorial n : ℝ) := by
      ext n
      simp [π, poissonMeasure_real_singleton, hr]
    have h_nat : ∑' n : ℕ, π (n : ℤ) = 1 := by
      rw [h1]
      simpa [hr] using (hasSum_one_poissonMeasure r).tsum_eq
    have h_summ : Summable fun n : ℕ ↦ π (n : ℤ) := by
      rw [h1]
      simpa [hr] using (hasSum_one_poissonMeasure r).summable
    have h_eq : ∑' z : ℤ, π z = ∑' n : ℕ, π (n : ℤ) := by
      have h0 : ∀ n : ℕ, π (-((n + 1 : ℕ) : ℤ)) = 0 := fun n ↦ by
        dsimp [π]
        split_ifs <;> [omega; rfl]
      have h0' : (fun c ↦ π (natSumEquivInt c)) ∘ Sum.inr = 0 := funext h0
      have h_inl : Summable ((fun c ↦ π (natSumEquivInt c)) ∘ Sum.inl) := by
        change Summable (fun n : ℕ ↦ π (n : ℤ))
        exact h_summ
      have h_inr : Summable ((fun c ↦ π (natSumEquivInt c)) ∘ Sum.inr) := by
        rw [h0']; exact summable_zero
      rw [← natSumEquivInt.tsum_eq, Summable.tsum_sum h_inl h_inr]
      simp only [natSumEquivInt, Equiv.coe_fn_mk, Sum.elim_inl, Sum.elim_inr, h0, tsum_zero,
        add_zero]
    exact h_eq.trans h_nat
  have hqMinus_nn : ∀ z, 0 ≤ qMinus z := fun z ↦ by
    by_cases hz : 0 < z
    · simp only [qMinus, hz, ↓reduceIte]
      exact mul_nonneg (by positivity) (phi_pos (div_pos ht (Nat.cast_pos.mpr (by omega)))).le
    · simp [qMinus, hz]
  have h_edge : ∀ z ∈ I, z + 1 ∈ I → 0 < qPlus z ∧ 0 < qMinus (z + 1) := fun z hz _ ↦ by
    have hz0 : 0 ≤ z := hz
    have hz1 : 0 < z + 1 := by omega
    refine ⟨?_, ?_⟩
    · simp only [qPlus, hz0, ↓reduceIte]
      exact phi_pos (by positivity)
    · simp only [qMinus, hz1, ↓reduceIte]
      exact mul_pos (div_pos (Nat.cast_pos.mpr (by omega)) ht)
        (phi_pos (div_pos ht (Nat.cast_pos.mpr (by omega))))
  have hqPlus_anti : AntitoneOn qPlus I := fun x hx y hy hxy ↦ by
    have hx0 : 0 ≤ x := hx
    have hy0 : 0 ≤ y := hy
    simp only [qPlus, hx0, hy0, ↓reduceIte]
    have hle : t / ((y.toNat : ℝ) + 1) ≤ t / ((x.toNat : ℝ) + 1) := by
      refine div_le_div_of_nonneg_left ht.le (by positivity) ?_
      linarith [Nat.cast_le (α := ℝ).mpr (Int.toNat_le_toNat hxy)]
    exact strictMonoOn_phi.monotoneOn (div_pos ht (by positivity))
      (div_pos ht (by positivity)) hle
  have hqMinus_mono : MonotoneOn qMinus I := fun x hx y hy hxy ↦ by
    have hx0 : 0 ≤ x := hx
    have hy0 : 0 ≤ y := hy
    rcases eq_or_lt_of_le hx0 with rfl | hx_pos
    · simpa [qMinus] using hqMinus_nn y
    · have hy_pos : 0 < y := hx_pos.trans_le hxy
      simp only [qMinus, hx_pos, hy_pos, ↓reduceIte]
      have hx_nat : 0 < x.toNat := by omega
      have hy_nat : 0 < y.toNat := by omega
      have h_eqx : (x.toNat : ℝ) / t * phi (t / x.toNat) =
          phi (t / x.toNat) / (t / x.toNat) := by field_simp
      have h_eqy : (y.toNat : ℝ) / t * phi (t / y.toNat) =
          phi (t / y.toNat) / (t / y.toNat) := by field_simp
      rw [h_eqx, h_eqy]
      refine antitoneOn_phi_div (div_pos ht (Nat.cast_pos.mpr hy_nat))
        (div_pos ht (Nat.cast_pos.mpr hx_nat)) ?_
      exact div_le_div_of_nonneg_left ht.le (Nat.cast_pos.mpr hx_nat)
        (Nat.cast_le.mpr (Int.toNat_le_toNat hxy))
  have h_db : ∀ z ∈ I, z + 1 ∈ I → π z * qPlus z = π (z + 1) * qMinus (z + 1) := fun z hz _ ↦ by
    have hz0 : 0 ≤ z := hz
    have hz1 : 0 ≤ z + 1 := by omega
    have hz_pos : 0 < z + 1 := by omega
    have hto : (z + 1).toNat = z.toNat + 1 := by omega
    simp only [π, qPlus, qMinus, hz0, hz1, hz_pos, ↓reduceIte, hto,
      poissonMeasure_real_singleton, hr, Nat.cast_add, Nat.cast_one, pow_succ,
      Nat.factorial_succ, Nat.cast_mul]
    field_simp [ht.ne']
  let μπ : Measure ℤ := (poissonMeasure r).map (Nat.cast : ℕ → ℤ)
  have hμπ : ∀ z : ℤ, μπ {z} = ENNReal.ofReal (π z) := fun z ↦ by
    by_cases hz : 0 ≤ z
    · have hpre : (Nat.cast : ℕ → ℤ) ⁻¹' {z} = {z.toNat} := by
        ext n
        simp only [Set.mem_preimage, Set.mem_singleton_iff]
        omega
      rw [Measure.map_apply measurable_from_top (measurableSet_singleton z), hpre,
        poissonMeasure_singleton, ← poissonMeasure_real_singleton]
      simp [π, hz]
    · have hpre : (Nat.cast : ℕ → ℤ) ⁻¹' {z} = ∅ := by
        ext n
        simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false]
        omega
      rw [Measure.map_apply measurable_from_top (measurableSet_singleton z), hpre, measure_empty]
      simp [π, hz]
  let fℤ : ℤ → ℝ := fun z ↦ f z.toNat
  have hfℤ : MemLp fℤ 2 μπ := by
    have h_emb : MeasurableEmbedding (Nat.cast : ℕ → ℤ) :=
      ⟨Nat.cast_injective, measurable_from_top, fun _ _ ↦ .of_discrete⟩
    rw [h_emb.memLp_map_measure_iff]
    convert hf using 1
    ext n
    simp [fℤ]
  have hvar_eq : Var[fℤ; μπ] = Var[f; poissonMeasure r] := by
    rw [variance_map hfℤ.aestronglyMeasurable.aemeasurable measurable_from_top.aemeasurable]
    rfl
  -- Pick optimal anchor `o` depending on `t ≥ 1` or `t < 1`.
  have h_anchor : ∃ o ∈ I, 4 / (π o ^ 2 * bdMinRate qPlus qMinus I o) ≤ psiPoincare t := by
    by_cases ht1 : 1 ≤ t
    · let n := Nat.floor t
      have hn1 : 1 ≤ n := Nat.le_floor (by exact_mod_cast ht1)
      have hn_le : (n : ℝ) ≤ t := Nat.floor_le ht.le
      have hn_lt : t < (n : ℝ) + 1 := Nat.lt_floor_add_one t
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
      refine ⟨(n : ℤ), by simp [I], ?_⟩
      have hq_ge : 1 / 2 ≤ bdMinRate qPlus qMinus I (n : ℤ) := by
        have h1 : (n : ℤ) - 1 ∈ I := by simp [I]; omega
        have hnb := h_edge ((n : ℤ) - 1) h1 (by simpa using (show (n : ℤ) ∈ I by simp [I]))
        have hS_ne : {r₀ : ℝ | ((n : ℤ) - 1 ∈ I ∧ 0 < qPlus ((n : ℤ) - 1) ∧
              r₀ = qPlus ((n : ℤ) - 1)) ∨
            ((n : ℤ) + 1 ∈ I ∧ 0 < qMinus ((n : ℤ) + 1) ∧ r₀ = qMinus ((n : ℤ) + 1))}.Nonempty :=
          ⟨qPlus ((n : ℤ) - 1), Or.inl ⟨h1, hnb.1, rfl⟩⟩
        refine le_csInf hS_ne fun r₀ hr₀ ↦ ?_
        rcases hr₀ with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩
        · have hto : ((n : ℤ) - 1).toNat + 1 = n := by omega
          simp only [qPlus, show 0 ≤ (n : ℤ) - 1 by omega, ↓reduceIte]
          rw [show (((n : ℤ) - 1).toNat : ℝ) + 1 = n by exact_mod_cast hto, ← phi_one]
          exact strictMonoOn_phi.monotoneOn zero_lt_one (div_pos ht hn_pos)
            ((one_le_div hn_pos).mpr hn_le)
        · have hto : ((n : ℤ) + 1).toNat = n + 1 := by omega
          simp only [qMinus, show 0 < (n : ℤ) + 1 by omega, ↓reduceIte, hto,
            Nat.cast_add, Nat.cast_one]
          have h_eq : ((n : ℝ) + 1) / t * phi (t / ((n : ℝ) + 1)) =
              phi (t / ((n : ℝ) + 1)) / (t / ((n : ℝ) + 1)) := by field_simp
          rw [h_eq, show (1 : ℝ) / 2 = phi 1 / 1 by simp]
          exact antitoneOn_phi_div (div_pos ht (by positivity)) zero_lt_one
            ((div_le_one (by positivity)).mpr hn_lt.le)
      have hπ_ge : 1 / (3 * Real.exp 1 * Real.sqrt t) ≤ π (n : ℤ) := by
        simp only [π, show 0 ≤ (n : ℤ) by omega, ↓reduceIte, Int.toNat_natCast,
          poissonMeasure_real_singleton, hr]
        have hst := factorial_le_three_mul_sqrt hn1
        have h_sqrt : Real.sqrt n ≤ Real.sqrt t := Real.sqrt_le_sqrt hn_le
        have h_fac_pos : 0 < (Nat.factorial n : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
        rw [div_le_div_iff₀ (by positivity) h_fac_pos, one_mul]
        have hexp_inv : (Real.exp 1)⁻¹ ^ n = Real.exp (- (n : ℝ)) := by
          rw [← Real.exp_neg, ← Real.exp_nat_mul]; simp
        have h_exp_prod : Real.exp 1 * Real.exp (-1 - (n : ℝ)) = Real.exp (- (n : ℝ)) := by
          rw [← Real.exp_add]; ring_nf
        have h_exp_le : Real.exp (-1 - (n : ℝ)) ≤ Real.exp (-t) :=
          Real.exp_le_exp.mpr (by linarith)
        calc (Nat.factorial n : ℝ)
            ≤ 3 * Real.sqrt n * (n / Real.exp 1) ^ n := hst
          _ ≤ 3 * Real.sqrt t * (n / Real.exp 1) ^ n := by
              refine mul_le_mul_of_nonneg_right ?_ (by positivity)
              exact mul_le_mul_of_nonneg_left h_sqrt (by norm_num)
          _ = 3 * Real.sqrt t * ((n : ℝ) ^ n * Real.exp (- (n : ℝ))) := by
              rw [div_pow, div_eq_mul_inv, ← inv_pow, hexp_inv]
          _ ≤ 3 * Real.sqrt t * (t ^ n * Real.exp (- (n : ℝ))) := by
              refine mul_le_mul_of_nonneg_left ?_ (by positivity)
              exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hn_pos.le hn_le n) (by positivity)
          _ = 3 * Real.exp 1 * Real.sqrt t * (Real.exp (-1 - (n : ℝ)) * t ^ n) := by
              rw [← h_exp_prod]; ring
          _ ≤ (Real.exp (-t) * t ^ n) * (3 * Real.exp 1 * Real.sqrt t) := by
              rw [mul_comm (Real.exp (-t) * t ^ n)]
              refine mul_le_mul_of_nonneg_left ?_ (by positivity)
              exact mul_le_mul_of_nonneg_right h_exp_le (by positivity)
      have he2 : Real.exp 1 ^ 2 < 550 / 72 := by
        have h1 : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
        nlinarith [Real.exp_pos 1]
      have h_psi_ge : 550 * t ≤ psiPoincare t := by
        rw [psiPoincare_def]
        exact le_mul_of_one_le_right (by positivity) (le_max_left _ _)
      have h_bound : 4 / (π (n : ℤ) ^ 2 * bdMinRate qPlus qMinus I (n : ℤ)) ≤ 550 * t := by
        have h_den_ge : 1 / (18 * Real.exp 1 ^ 2 * t) ≤
            π (n : ℤ) ^ 2 * bdMinRate qPlus qMinus I (n : ℤ) := by
          have hsq : (1 / (3 * Real.exp 1 * Real.sqrt t)) ^ 2 = 1 / (9 * Real.exp 1 ^ 2 * t) := by
            rw [div_pow, one_pow, mul_pow, mul_pow, Real.sq_sqrt ht.le]
            ring
          calc 1 / (18 * Real.exp 1 ^ 2 * t)
              = (1 / (9 * Real.exp 1 ^ 2 * t)) * (1 / 2) := by ring
            _ = (1 / (3 * Real.exp 1 * Real.sqrt t)) ^ 2 * (1 / 2) := by rw [hsq]
            _ ≤ π (n : ℤ) ^ 2 * bdMinRate qPlus qMinus I (n : ℤ) :=
                mul_le_mul (pow_le_pow_left₀ (by positivity) hπ_ge 2) hq_ge (by positivity)
                  (sq_nonneg _)
        have h_den_pos : 0 < π (n : ℤ) ^ 2 * bdMinRate qPlus qMinus I (n : ℤ) :=
          lt_of_lt_of_le (by positivity) h_den_ge
        calc 4 / (π (n : ℤ) ^ 2 * bdMinRate qPlus qMinus I (n : ℤ))
            ≤ 4 / (1 / (18 * Real.exp 1 ^ 2 * t)) :=
              div_le_div_of_nonneg_left (by norm_num) (by positivity) h_den_ge
          _ = 72 * Real.exp 1 ^ 2 * t := by field_simp; ring
          _ ≤ 550 * t := by nlinarith
      exact h_bound.trans h_psi_ge
    · refine ⟨0, by simp [I], ?_⟩
      have h0_le : bdMinRate qPlus qMinus I 0 = qMinus 1 := by
        rw [bdMinRate_def]
        have hS_eq : {r₀ : ℝ | ((0 : ℤ) - 1 ∈ I ∧ 0 < qPlus ((0 : ℤ) - 1) ∧
              r₀ = qPlus ((0 : ℤ) - 1)) ∨
            ((0 : ℤ) + 1 ∈ I ∧ 0 < qMinus ((0 : ℤ) + 1) ∧ r₀ = qMinus ((0 : ℤ) + 1))} =
            {qMinus 1} := by
          ext r₀
          simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, I, Set.mem_Ici]
          constructor
          · rintro (⟨hneg, _, rfl⟩ | ⟨_, _, rfl⟩)
            · omega
            · norm_num
          · rintro rfl
            right
            refine ⟨by omega, ?_, by norm_num⟩
            exact (h_edge 0 (by simp [I]) (by simp [I])).2
        rw [hS_eq, csInf_singleton]
      have hπ0 : π 0 = Real.exp (-t) := by
        simp [π, poissonMeasure_real_singleton, hr]
      have hq1 : qMinus 1 = (1 / t) * phi t := by
        simp [qMinus, div_eq_mul_inv]
      have h_eq : 4 / (π 0 ^ 2 * bdMinRate qPlus qMinus I 0) =
          4 * t * Real.exp (2 * t) / phi t := by
        rw [h0_le, hπ0, hq1, ← Real.exp_nat_mul]
        have h_exp : Real.exp (-(2 : ℝ) * t) = (Real.exp (2 * t))⁻¹ := by
          rw [← Real.exp_neg]; ring_nf
        have hphi_pos := phi_pos ht
        rw [show (2 : ℕ) * (-t) = -(2 : ℝ) * t by push_cast; ring, h_exp]
        field_simp
      rw [h_eq]
      rcases le_total t (Real.exp (-1)) with ht_le | ht_ge
      · have hphi_lb := phi_ge_one_div_three_log ht ht_le
        have hexp_bound : Real.exp (2 * t) ≤ Real.exp 1 := by
          apply Real.exp_le_exp.mpr
          have he2 : (2 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
          have h_inv : Real.exp (-1) < 1 / 2 := by
            rw [Real.exp_neg, one_div]
            exact inv_lt_of_inv_lt₀ (by norm_num) (by linarith)
          linarith
        have hlog_pos : 0 < Real.log (1 / t) := Real.log_pos (one_lt_one_div ht (by linarith))
        have he1 : Real.exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
        calc 4 * t * Real.exp (2 * t) / phi t
            ≤ 4 * t * Real.exp 1 / (1 / (3 * Real.log (1 / t))) :=
              div_le_div₀ (by positivity)
                (mul_le_mul_of_nonneg_left hexp_bound (by positivity))
                (by positivity) hphi_lb
          _ = 12 * Real.exp 1 * t * Real.log (1 / t) := by
              rw [one_div, one_div, div_inv_eq_mul]; ring
          _ ≤ 550 * t * Real.log (1 / t) := by
              refine mul_le_mul_of_nonneg_right ?_ hlog_pos.le
              nlinarith
          _ ≤ 550 * t * max 1 (Real.log (1 / t)) :=
              mul_le_mul_of_nonneg_left (le_max_right _ _) (by positivity)
      · have hphi_lb := phi_ge_exp_neg_one ht_ge
        have hexp_bound : Real.exp (2 * t) ≤ Real.exp 2 :=
          Real.exp_le_exp.mpr (by linarith)
        have hexp3 : Real.exp 2 / Real.exp (-1) = Real.exp 1 ^ 3 := by
          rw [Real.exp_neg, div_inv_eq_mul, show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
          ring
        have h_c : 4 * Real.exp 1 ^ 3 ≤ 550 := by
          have h1 : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
          have h2 : Real.exp 1 ^ 2 < 8 := by nlinarith [Real.exp_pos 1]
          nlinarith [Real.exp_pos 1]
        have h_psi_ge : 550 * t ≤ psiPoincare t := by
          rw [psiPoincare_def]
          exact le_mul_of_one_le_right (by positivity) (le_max_left _ _)
        calc 4 * t * Real.exp (2 * t) / phi t
            ≤ 4 * t * Real.exp 2 / Real.exp (-1) :=
              div_le_div₀ (by positivity)
                (mul_le_mul_of_nonneg_left hexp_bound (by positivity))
                (Real.exp_pos _) hphi_lb
          _ = 4 * Real.exp 1 ^ 3 * t := by rw [← hexp3]; ring
          _ ≤ 550 * t := by nlinarith
          _ ≤ psiPoincare t := h_psi_ge
  obtain ⟨o, ho, ho_bound⟩ := h_anchor
  have hbdc := birthDeath_poincare_ennreal hI hne hπ_out hπ_pos hπ_sum
    h_edge hqPlus_anti hqMinus_mono h_db hμπ ho hfℤ
  rw [hvar_eq] at hbdc
  have h_dirichlet : (∑' z : ℤ, ENNReal.ofReal (π z * qPlus z * (fℤ (z + 1) - fℤ z) ^ 2)) =
      ∑' x : ℕ, ENNReal.ofReal (phiWeight ((poissonMeasure r).real {x})
        ((poissonMeasure r).real {x + 1}) * (f (x + 1) - f x) ^ 2) := by
    have h_bij : ∑' z : ℤ, ENNReal.ofReal (π z * qPlus z * (fℤ (z + 1) - fℤ z) ^ 2) =
        ∑' x : ℕ, ENNReal.ofReal (π (x : ℤ) * qPlus (x : ℤ) *
          (fℤ ((x : ℤ) + 1) - fℤ (x : ℤ)) ^ 2) := by
      have h0 : ∀ n : ℕ, ENNReal.ofReal (π (-((n + 1 : ℕ) : ℤ)) * qPlus (-((n + 1 : ℕ) : ℤ)) *
          (fℤ (-((n + 1 : ℕ) : ℤ) + 1) - fℤ (-((n + 1 : ℕ) : ℤ))) ^ 2) = 0 := fun n ↦ by
        have hπ0 : π (-((n + 1 : ℕ) : ℤ)) = 0 := by dsimp [π]; split_ifs <;> [omega; rfl]
        rw [hπ0, zero_mul, zero_mul, ENNReal.ofReal_zero]
      rw [← natSumEquivInt.tsum_eq,
        Summable.tsum_sum CompleteLattice.summable CompleteLattice.summable]
      simp only [natSumEquivInt, Equiv.coe_fn_mk, Sum.elim_inl, Sum.elim_inr]
      have h_zero : ∑' n : ℕ, ENNReal.ofReal (π (-((n + 1 : ℕ) : ℤ)) * qPlus (-((n + 1 : ℕ) : ℤ)) *
          (fℤ (-((n + 1 : ℕ) : ℤ) + 1) - fℤ (-((n + 1 : ℕ) : ℤ))) ^ 2) = 0 := by
        rw [tsum_congr h0, tsum_zero]
      rw [h_zero, add_zero]
    rw [h_bij]
    refine tsum_congr fun x ↦ ?_
    have h_wt : π (x : ℤ) * qPlus (x : ℤ) =
        phiWeight ((poissonMeasure r).real {x}) ((poissonMeasure r).real {x + 1}) := by
      have h_ratio : (poissonMeasure r).real {x + 1} / (poissonMeasure r).real {x} =
          t / (x + 1 : ℝ) := by
        simp only [poissonMeasure_real_singleton, hr, pow_succ, Nat.factorial_succ, Nat.cast_mul,
          Nat.cast_add, Nat.cast_one]
        field_simp [ht.ne', (Real.exp_pos (-t)).ne']
      rw [phiWeight_apply (poissonMeasure_real_singleton_pos x hr_pos).ne', h_ratio]
      simp only [π, qPlus, Nat.cast_nonneg, ↓reduceIte, Int.toNat_natCast]
    have h_f : fℤ ((x : ℤ) + 1) - fℤ (x : ℤ) = f (x + 1) - f x := by
      simp [fℤ, show ((x : ℤ) + 1).toNat = x + 1 by omega]
    rw [h_wt, h_f]
  rw [h_dirichlet] at hbdc
  exact hbdc.trans (mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal ho_bound) zero_le)

/-- **Proposition 1 (`\label{pr:poisson}`): Weighted Poincaré inequality for the Poisson
distribution (`ℝ` form, guarded by summability of the Dirichlet form).** -/
theorem poisson_poincare_real {t : ℝ} (ht : 0 < t) {f : ℕ → ℝ}
    (hf : MemLp f 2 (poissonMeasure t.toNNReal))
    (hsum : Summable fun x : ℕ ↦ phiWeight ((poissonMeasure t.toNNReal).real {x})
      ((poissonMeasure t.toNNReal).real {x + 1}) * (f (x + 1) - f x) ^ 2) :
    Var[f; poissonMeasure t.toNNReal] ≤
      psiPoincare t * ∑' x : ℕ, phiWeight ((poissonMeasure t.toNNReal).real {x})
        ((poissonMeasure t.toNNReal).real {x + 1}) * (f (x + 1) - f x) ^ 2 := by
  have h_enn := poisson_poincare_ennreal ht hf
  have hterm_nn : ∀ x : ℕ, 0 ≤ phiWeight ((poissonMeasure t.toNNReal).real {x})
      ((poissonMeasure t.toNNReal).real {x + 1}) * (f (x + 1) - f x) ^ 2 := fun x ↦
    mul_nonneg (phiWeight_nonneg measureReal_nonneg measureReal_nonneg) (sq_nonneg _)
  rw [← ENNReal.ofReal_tsum_of_nonneg hterm_nn hsum,
    ← ENNReal.ofReal_mul (psiPoincare_pos ht).le] at h_enn
  exact (ENNReal.ofReal_le_ofReal_iff
    (mul_nonneg (psiPoincare_pos ht).le (tsum_nonneg hterm_nn))).mp h_enn

/-- **Proposition 1 (`\label{pr:poisson}`): Weighted Poincaré inequality for bounded functions
under the Poisson distribution (`ℝ` form, discharging `MemLp` and summability).** -/
theorem poisson_poincare_real_of_bounded {t : ℝ} (ht : 0 < t) {f : ℕ → ℝ} {C : ℝ}
    (hf : ∀ x, |f x| ≤ C) :
    Var[f; poissonMeasure t.toNNReal] ≤
      psiPoincare t * ∑' x : ℕ, phiWeight ((poissonMeasure t.toNNReal).real {x})
        ((poissonMeasure t.toNNReal).real {x + 1}) * (f (x + 1) - f x) ^ 2 := by
  have hC : 0 ≤ C := (abs_nonneg (f 0)).trans (hf 0)
  have hf_memLp : MemLp f 2 (poissonMeasure t.toNNReal) :=
    MemLp.of_bound (measurable_of_countable f).aestronglyMeasurable C
      (.of_forall fun x ↦ by simpa [Real.norm_eq_abs] using hf x)
  have h_poiss_sum : Summable fun x : ℕ ↦ (poissonMeasure t.toNNReal).real {x} := by
    have h1 : (fun x : ℕ ↦ (poissonMeasure t.toNNReal).real {x}) =
        fun x : ℕ ↦ Real.exp (-t) * t ^ x / (Nat.factorial x : ℝ) := by
      ext x
      simp [poissonMeasure_real_singleton, Real.coe_toNNReal t ht.le]
    rw [h1]
    simpa [Real.coe_toNNReal t ht.le] using (hasSum_one_poissonMeasure t.toNNReal).summable
  have h_poiss_shift : Summable fun x : ℕ ↦ (poissonMeasure t.toNNReal).real {x + 1} :=
    (summable_nat_add_iff 1).mpr h_poiss_sum
  have h_wt_sum : Summable fun x : ℕ ↦ phiWeight ((poissonMeasure t.toNNReal).real {x})
      ((poissonMeasure t.toNNReal).real {x + 1}) :=
    summable_phiWeight h_poiss_sum h_poiss_shift (fun _ ↦ measureReal_nonneg)
      (fun _ ↦ measureReal_nonneg)
  have hsum : Summable fun x : ℕ ↦ phiWeight ((poissonMeasure t.toNNReal).real {x})
      ((poissonMeasure t.toNNReal).real {x + 1}) * (f (x + 1) - f x) ^ 2 := by
    refine Summable.of_nonneg_of_le (fun x ↦ mul_nonneg
        (phiWeight_nonneg measureReal_nonneg measureReal_nonneg) (sq_nonneg _)) (fun x ↦ ?_)
      (h_wt_sum.mul_right ((2 * C) ^ 2))
    refine mul_le_mul_of_nonneg_left ?_ (phiWeight_nonneg measureReal_nonneg measureReal_nonneg)
    have habs : |f (x + 1) - f x| ≤ 2 * C := by
      calc |f (x + 1) - f x| ≤ |f (x + 1)| + |f x| := abs_sub _ _
        _ ≤ C + C := add_le_add (hf (x + 1)) (hf x)
        _ = 2 * C := by ring
    rw [← sq_abs (f (x + 1) - f x)]
    exact pow_le_pow_left₀ (abs_nonneg _) habs 2
  exact poisson_poincare_real ht hf_memLp hsum

end Poisson

/-! ### 2. Tensorized Weighted Poincaré Inequality for Product Poisson (`\label{pr:tensor}`) -/

section Tensor

private lemma pi_poisson_singleton {d : ℕ} (t : Fin d → ℝ) (x : Fin d → ℕ) :
    (Measure.pi fun i ↦ poissonMeasure (t i).toNNReal) {x} =
      ∏ i : Fin d, poissonMeasure (t i).toNNReal {x i} := by
  have huniv : ({x} : Set (Fin d → ℕ)) = Set.pi Set.univ fun i ↦ ({x i} : Set ℕ) := by
    ext y
    simp [funext_iff]
  rw [huniv, Measure.pi_pi]

private lemma pi_poisson_real_singleton {d : ℕ} (t : Fin d → ℝ) (x : Fin d → ℕ) :
    (Measure.pi fun i ↦ poissonMeasure (t i).toNNReal).real {x} =
      ∏ i : Fin d, (poissonMeasure (t i).toNNReal).real {x i} := by
  simp only [measureReal_def, pi_poisson_singleton, ENNReal.toReal_prod]

private lemma pi_poisson_real_singleton_pos {d : ℕ} {t : Fin d → ℝ} (ht : ∀ i, 0 < t i)
    (x : Fin d → ℕ) :
    0 < (Measure.pi fun i ↦ poissonMeasure (t i).toNNReal).real {x} := by
  rw [pi_poisson_real_singleton]
  exact Finset.prod_pos fun i _ ↦
    poissonMeasure_real_singleton_pos (x i) (Real.toNNReal_pos.mpr (ht i))

/-- **Proposition 2 (`\label{pr:tensor}`): Tensorized weighted Poincaré inequality for finite
products of Poisson distributions (`ℝ≥0∞` form).** -/
theorem poisson_tensor_poincare_ennreal {d : ℕ} {t : Fin d → ℝ} (ht : ∀ i, 0 < t i)
    {f : (Fin d → ℕ) → ℝ}
    (hf : MemLp f 2 (Measure.pi fun i ↦ poissonMeasure (t i).toNNReal)) :
    ENNReal.ofReal Var[f; Measure.pi fun i ↦ poissonMeasure (t i).toNNReal] ≤
      ∑ i : Fin d, ENNReal.ofReal (psiPoincare (t i)) *
        ∑' x : Fin d → ℕ, ENNReal.ofReal
          (phiWeight ((Measure.pi fun j ↦ poissonMeasure (t j).toNNReal).real {x})
            ((Measure.pi fun j ↦ poissonMeasure (t j).toNNReal).real {x + Pi.single i 1}) *
            (f (x + Pi.single i 1) - f x) ^ 2) := by
  classical
  let πi : Fin d → Measure ℕ := fun i ↦ poissonMeasure (t i).toNNReal
  let μ : Measure (Fin d → ℕ) := Measure.pi πi
  have hf_meas : Measurable f := measurable_of_countable f
  have hES := TauCeti.Probability.efronStein πi hf_meas hf
  have hvar_eq : ENNReal.ofReal Var[f; Measure.pi fun i ↦ poissonMeasure (t i).toNNReal] =
      evariance f (Measure.pi πi) := hf.ofReal_variance_eq
  rw [hvar_eq]
  refine hES.trans (Finset.sum_le_sum fun i _ ↦ ?_)
  let W := {w : Fin d → ℕ // w i = 0}
  let ei : ℕ × W ≃ (Fin d → ℕ) :=
    { toFun := fun p ↦ Function.update p.2.1 i p.1
      invFun := fun x ↦ (x i, ⟨Function.update x i 0, by simp⟩)
      left_inv := fun ⟨k, w, hw⟩ ↦ by
        simp only [Function.update_self, Prod.mk.injEq, true_and]
        ext j
        by_cases hj : j = i
        · subst hj; simpa using hw.symm
        · simp [Function.update_of_ne hj]
      right_inv := fun x ↦ by
        ext j
        by_cases hj : j = i
        · subst hj; simp
        · simp [Function.update_of_ne hj] }
  have hμ_decomp : ∀ (k : ℕ) (w : W),
      μ {ei (k, w)} = πi i {k} * ∏ j ∈ Finset.univ.erase i, πi j {w.1 j} := by
    intro k w
    rw [show μ = Measure.pi πi from rfl, pi_poisson_singleton,
      ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
    congr 1
    · simp [πi, ei]
    · refine Finset.prod_congr rfl fun j hj ↦ ?_
      simp [πi, ei, (Finset.mem_erase.mp hj).1]
  have hμ_real_decomp : ∀ (k : ℕ) (w : W),
      μ.real {ei (k, w)} =
        (πi i).real {k} * ∏ j ∈ Finset.univ.erase i, (πi j).real {w.1 j} := by
    intro k w
    simp only [measureReal_def, hμ_decomp, ENNReal.toReal_mul, ENNReal.toReal_prod]
  -- Every fiber `y ↦ f (Function.update x i y)` is in `L²(πi i)`.
  have hf_fiber : ∀ x : Fin d → ℕ, MemLp (fun y ↦ f (Function.update x i y)) 2 (πi i) := by
    intro x
    refine (memLp_two_iff_integrable_sq (measurable_of_countable _).aestronglyMeasurable).mpr
      ⟨(measurable_of_countable _).aestronglyMeasurable, ?_⟩
    change ∫⁻ y, ‖f (Function.update x i y) ^ 2‖ₑ ∂(πi i) < ∞
    rw [lintegral_countable']
    have h_ne_zero : ∏ j ∈ Finset.univ.erase i, πi j {x j} ≠ 0 := by
      refine Finset.prod_ne_zero_iff.mpr fun j _ ↦ ?_
      dsimp [πi]
      rw [poissonMeasure_singleton]
      have hpos : (0 : ℝ) < (t j).toNNReal := Real.toNNReal_pos.mpr (ht j)
      exact (ENNReal.ofReal_pos.mpr (by positivity)).ne'
    have h_prod_le : (∏ j ∈ Finset.univ.erase i, πi j {x j}) *
        ∑' y : ℕ, ENNReal.ofReal ((f (Function.update x i y)) ^ 2) * πi i {y} ≤
        ∫⁻ z, ENNReal.ofReal ((f z) ^ 2) ∂μ := by
      rw [← ENNReal.tsum_mul_left, lintegral_countable']
      calc ∑' y : ℕ, (∏ j ∈ Finset.univ.erase i, πi j {x j}) *
              (ENNReal.ofReal (f (Function.update x i y) ^ 2) * πi i {y})
          = ∑' y : ℕ, ENNReal.ofReal (f (Function.update x i y) ^ 2) *
              μ {Function.update x i y} := by
            refine tsum_congr fun y ↦ ?_
            have h_single : μ {Function.update x i y} =
                πi i {y} * ∏ j ∈ Finset.univ.erase i, πi j {x j} := by
              rw [show μ = Measure.pi πi from rfl, pi_poisson_singleton,
                ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
              congr 1
              · simp [πi]
              · refine Finset.prod_congr rfl fun j hj ↦ ?_
                simp [πi, (Finset.mem_erase.mp hj).1]
            rw [h_single]
            ring
        _ ≤ ∑' z : Fin d → ℕ, ENNReal.ofReal (f z ^ 2) * μ {z} := by
            have h_inj : Function.Injective (fun y : ℕ ↦ Function.update x i y) := by
              intro a b hab
              simpa using congrFun hab i
            exact tsum_comp_le_tsum_of_injective h_inj
              (fun z : Fin d → ℕ ↦ ENNReal.ofReal (f z ^ 2) * μ {z})
    have h_tot' : ∫⁻ z, ENNReal.ofReal (f z ^ 2) ∂μ < ∞ := by
      have h2 := (memLp_two_iff_integrable_sq hf_meas.aestronglyMeasurable).mp hf
      have hfin : ∫⁻ z, ‖f z ^ 2‖ₑ ∂μ < ∞ := h2.2
      simpa [Real.eNorm_of_nonneg (sq_nonneg _)] using hfin
    have h_lt_top : ∑' y : ℕ, ENNReal.ofReal (f (Function.update x i y) ^ 2) * πi i {y} < ∞ := by
      by_contra htop
      rw [not_lt, top_le_iff] at htop
      have hmul_top : (∏ j ∈ Finset.univ.erase i, πi j {x j}) *
          ∑' y : ℕ, ENNReal.ofReal (f (Function.update x i y) ^ 2) * πi i {y} = ∞ := by
        rw [htop, ENNReal.mul_top h_ne_zero]
      rw [hmul_top, top_le_iff] at h_prod_le
      exact h_tot'.ne h_prod_le
    simpa [Real.eNorm_of_nonneg (sq_nonneg _)] using h_lt_top
  -- Apply 1D Poisson Poincaré to each fiber and integrate over `μ`.
  have h_fiber_bound : ∀ x : Fin d → ℕ,
      evariance (fun y ↦ f (Function.update x i y)) (πi i) ≤
        ENNReal.ofReal (psiPoincare (t i)) *
          ∑' y : ℕ, ENNReal.ofReal (phiWeight ((πi i).real {y}) ((πi i).real {y + 1}) *
            (f (Function.update x i (y + 1)) - f (Function.update x i y)) ^ 2) := by
    intro x
    rw [← (hf_fiber x).ofReal_variance_eq]
    exact poisson_poincare_ennreal (ht i) (hf_fiber x)
  calc ∫⁻ x, evariance (fun y ↦ f (Function.update x i y)) (πi i) ∂μ
      ≤ ∫⁻ x, ENNReal.ofReal (psiPoincare (t i)) *
          ∑' y : ℕ, ENNReal.ofReal (phiWeight ((πi i).real {y}) ((πi i).real {y + 1}) *
            (f (Function.update x i (y + 1)) - f (Function.update x i y)) ^ 2) ∂μ :=
        lintegral_mono h_fiber_bound
    _ = ENNReal.ofReal (psiPoincare (t i)) *
          ∫⁻ x, ∑' y : ℕ, ENNReal.ofReal (phiWeight ((πi i).real {y}) ((πi i).real {y + 1}) *
            (f (Function.update x i (y + 1)) - f (Function.update x i y)) ^ 2) ∂μ :=
        lintegral_const_mul _ (measurable_of_countable _)
    _ = ENNReal.ofReal (psiPoincare (t i)) *
          ∑' x : Fin d → ℕ, μ {x} *
            ∑' y : ℕ, ENNReal.ofReal (phiWeight ((πi i).real {y}) ((πi i).real {y + 1}) *
              (f (Function.update x i (y + 1)) - f (Function.update x i y)) ^ 2) := by
        congr 1
        rw [lintegral_countable']
        refine tsum_congr fun x ↦ mul_comm _ _
    _ = ENNReal.ofReal (psiPoincare (t i)) *
          ∑' x : Fin d → ℕ, ENNReal.ofReal
            (phiWeight (μ.real {x}) (μ.real {x + Pi.single i 1}) *
              (f (x + Pi.single i 1) - f x) ^ 2) := by
        congr 1
        rw [← ei.tsum_eq, tsum_prod']
        have h_collapse : ∀ w : W,
            (∑' k : ℕ, μ {ei (k, w)} * ∑' y : ℕ, ENNReal.ofReal
              (phiWeight ((πi i).real {y}) ((πi i).real {y + 1}) *
                (f (Function.update (ei (k, w)) i (y + 1)) -
                  f (Function.update (ei (k, w)) i y)) ^ 2)) =
            ∑' y : ℕ, ENNReal.ofReal
              (phiWeight (μ.real {ei (y, w)}) (μ.real {ei (y, w) + Pi.single i 1}) *
                (f (ei (y, w) + Pi.single i 1) - f (ei (y, w))) ^ 2) := by
          intro w
          have h_upd_eq : ∀ k y : ℕ, Function.update (ei (k, w)) i y = ei (y, w) := by
            intro k y
            ext j
            by_cases hj : j = i
            · subst hj; simp [ei]
            · simp [ei, Function.update_of_ne hj]
          have h_add_eq : ∀ y : ℕ, ei (y, w) + Pi.single i 1 = ei (y + 1, w) := by
            intro y
            ext j
            by_cases hj : j = i
            · subst hj; simp [ei]
            · simp [ei, hj]
          have h_const_sum : ∑' k : ℕ, μ {ei (k, w)} =
              ∏ j ∈ Finset.univ.erase i, πi j {w.1 j} := by
            simp_rw [hμ_decomp, ENNReal.tsum_mul_right]
            have h_sum1 : ∑' k : ℕ, πi i {k} = 1 := by
              have huniv : (Set.univ : Set ℕ) = ⋃ k : ℕ, {k} := (Set.iUnion_of_singleton ℕ).symm
              rw [← measure_univ (μ := πi i), huniv,
                measure_iUnion (fun a b hab ↦ by simp [hab]) (fun k ↦ measurableSet_singleton k)]
            rw [h_sum1, one_mul]
          calc ∑' k : ℕ, μ {ei (k, w)} * ∑' y : ℕ, ENNReal.ofReal
                  (phiWeight ((πi i).real {y}) ((πi i).real {y + 1}) *
                    (f (Function.update (ei (k, w)) i (y + 1)) -
                      f (Function.update (ei (k, w)) i y)) ^ 2)
              = ∑' k : ℕ, μ {ei (k, w)} * ∑' y : ℕ, ENNReal.ofReal
                  (phiWeight ((πi i).real {y}) ((πi i).real {y + 1}) *
                    (f (ei (y + 1, w)) - f (ei (y, w))) ^ 2) := by
                  refine tsum_congr fun k ↦ ?_
                  congr 1
                  refine tsum_congr fun y ↦ ?_
                  rw [h_upd_eq k (y + 1), h_upd_eq k y]
            _ = (∏ j ∈ Finset.univ.erase i, πi j {w.1 j}) *
                  ∑' y : ℕ, ENNReal.ofReal
                    (phiWeight ((πi i).real {y}) ((πi i).real {y + 1}) *
                      (f (ei (y + 1, w)) - f (ei (y, w))) ^ 2) := by
                  rw [ENNReal.tsum_mul_right, h_const_sum]
            _ = ∑' y : ℕ, ENNReal.ofReal
                  (phiWeight (μ.real {ei (y, w)}) (μ.real {ei (y, w) + Pi.single i 1}) *
                    (f (ei (y, w) + Pi.single i 1) - f (ei (y, w))) ^ 2) := by
                  rw [← ENNReal.tsum_mul_left]
                  refine tsum_congr fun y ↦ ?_
                  have h_prod_enn : (∏ j ∈ Finset.univ.erase i, πi j {w.1 j}) =
                      ENNReal.ofReal (∏ j ∈ Finset.univ.erase i, (πi j).real {w.1 j}) := by
                    rw [ENNReal.ofReal_prod_of_nonneg (fun _ _ ↦ measureReal_nonneg)]
                    refine Finset.prod_congr rfl fun j _ ↦ ?_
                    rw [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]
                  have hc : 0 ≤ ∏ j ∈ Finset.univ.erase i, (πi j).real {w.1 j} :=
                    Finset.prod_nonneg fun _ _ ↦ measureReal_nonneg
                  rw [h_prod_enn, ← ENNReal.ofReal_mul hc]
                  congr 1
                  rw [← mul_assoc, h_add_eq y, hμ_real_decomp y w, hμ_real_decomp (y + 1) w,
                    mul_comm ((πi i).real {y}) (∏ j ∈ Finset.univ.erase i, (πi j).real {w.1 j}),
                    mul_comm ((πi i).real {y + 1}) (∏ j ∈ Finset.univ.erase i, (πi j).real {w.1 j}),
                    phiWeight_mul_left hc]
        calc ∑' k : ℕ, ∑' w : W, μ {ei (k, w)} * ∑' y : ℕ, ENNReal.ofReal
                (phiWeight ((πi i).real {y}) ((πi i).real {y + 1}) *
                  (f (Function.update (ei (k, w)) i (y + 1)) -
                    f (Function.update (ei (k, w)) i y)) ^ 2)
            = ∑' w : W, ∑' k : ℕ, μ {ei (k, w)} * ∑' y : ℕ, ENNReal.ofReal
                (phiWeight ((πi i).real {y}) ((πi i).real {y + 1}) *
                  (f (Function.update (ei (k, w)) i (y + 1)) -
                    f (Function.update (ei (k, w)) i y)) ^ 2) := tsum_comm
          _ = ∑' w : W, ∑' y : ℕ, ENNReal.ofReal
                (phiWeight (μ.real {ei (y, w)}) (μ.real {ei (y, w) + Pi.single i 1}) *
                  (f (ei (y, w) + Pi.single i 1) - f (ei (y, w))) ^ 2) :=
              tsum_congr h_collapse
          _ = ∑' x : Fin d → ℕ, ENNReal.ofReal
                (phiWeight (μ.real {x}) (μ.real {x + Pi.single i 1}) *
                  (f (x + Pi.single i 1) - f x) ^ 2) := by
              rw [← ei.tsum_eq, tsum_prod']
              exact tsum_comm

/-- **Proposition 2 (`\label{pr:tensor}`): Tensorized weighted Poincaré inequality for finite
products of Poisson distributions (`ℝ` form, guarded by summability of each coordinate Dirichlet
form).** -/
theorem poisson_tensor_poincare_real {d : ℕ} {t : Fin d → ℝ} (ht : ∀ i, 0 < t i)
    {f : (Fin d → ℕ) → ℝ}
    (hf : MemLp f 2 (Measure.pi fun i ↦ poissonMeasure (t i).toNNReal))
    (hsum : ∀ i : Fin d, Summable fun x : Fin d → ℕ ↦
      phiWeight ((Measure.pi fun j ↦ poissonMeasure (t j).toNNReal).real {x})
        ((Measure.pi fun j ↦ poissonMeasure (t j).toNNReal).real {x + Pi.single i 1}) *
        (f (x + Pi.single i 1) - f x) ^ 2) :
    Var[f; Measure.pi fun i ↦ poissonMeasure (t i).toNNReal] ≤
      ∑ i : Fin d, psiPoincare (t i) * ∑' x : Fin d → ℕ,
        phiWeight ((Measure.pi fun j ↦ poissonMeasure (t j).toNNReal).real {x})
          ((Measure.pi fun j ↦ poissonMeasure (t j).toNNReal).real {x + Pi.single i 1}) *
          (f (x + Pi.single i 1) - f x) ^ 2 := by
  have h_enn := poisson_tensor_poincare_ennreal ht hf
  have hterm_nn : ∀ (i : Fin d) (x : Fin d → ℕ), 0 ≤
      phiWeight ((Measure.pi fun j ↦ poissonMeasure (t j).toNNReal).real {x})
        ((Measure.pi fun j ↦ poissonMeasure (t j).toNNReal).real {x + Pi.single i 1}) *
        (f (x + Pi.single i 1) - f x) ^ 2 := fun i x ↦
    mul_nonneg (phiWeight_nonneg measureReal_nonneg measureReal_nonneg) (sq_nonneg _)
  have hsum_eq : (∑ i : Fin d, ENNReal.ofReal (psiPoincare (t i)) *
        ∑' x : Fin d → ℕ, ENNReal.ofReal
          (phiWeight ((Measure.pi fun j ↦ poissonMeasure (t j).toNNReal).real {x})
            ((Measure.pi fun j ↦ poissonMeasure (t j).toNNReal).real {x + Pi.single i 1}) *
            (f (x + Pi.single i 1) - f x) ^ 2)) =
      ENNReal.ofReal (∑ i : Fin d, psiPoincare (t i) * ∑' x : Fin d → ℕ,
        phiWeight ((Measure.pi fun j ↦ poissonMeasure (t j).toNNReal).real {x})
          ((Measure.pi fun j ↦ poissonMeasure (t j).toNNReal).real {x + Pi.single i 1}) *
          (f (x + Pi.single i 1) - f x) ^ 2) := by
    rw [ENNReal.ofReal_sum_of_nonneg (fun i _ ↦
      mul_nonneg (psiPoincare_pos (ht i)).le (tsum_nonneg (hterm_nn i)))]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← ENNReal.ofReal_tsum_of_nonneg (hterm_nn i) (hsum i),
      ← ENNReal.ofReal_mul (psiPoincare_pos (ht i)).le]
  rw [hsum_eq] at h_enn
  exact (ENNReal.ofReal_le_ofReal_iff (Finset.sum_nonneg fun i _ ↦
    mul_nonneg (psiPoincare_pos (ht i)).le (tsum_nonneg (hterm_nn i)))).mp h_enn

/-- **Proposition 2 (`\label{pr:tensor}`): Tensorized weighted Poincaré inequality for bounded
functions on finite products of Poisson distributions (`ℝ` form).** -/
theorem poisson_tensor_poincare_real_of_bounded {d : ℕ} {t : Fin d → ℝ} (ht : ∀ i, 0 < t i)
    {f : (Fin d → ℕ) → ℝ} {C : ℝ} (hf : ∀ x, |f x| ≤ C) :
    Var[f; Measure.pi fun i ↦ poissonMeasure (t i).toNNReal] ≤
      ∑ i : Fin d, psiPoincare (t i) * ∑' x : Fin d → ℕ,
        phiWeight ((Measure.pi fun j ↦ poissonMeasure (t j).toNNReal).real {x})
          ((Measure.pi fun j ↦ poissonMeasure (t j).toNNReal).real {x + Pi.single i 1}) *
          (f (x + Pi.single i 1) - f x) ^ 2 := by
  let μ := Measure.pi fun i : Fin d ↦ poissonMeasure (t i).toNNReal
  have hf_memLp : MemLp f 2 μ :=
    MemLp.of_bound (measurable_of_countable f).aestronglyMeasurable C
      (.of_forall fun x ↦ by simpa [Real.norm_eq_abs] using hf x)
  have hμ_sum : Summable fun x : Fin d → ℕ ↦ μ.real {x} := by
    refine summable_of_sum_le (c := 1) (fun _ ↦ measureReal_nonneg) fun s ↦ ?_
    have hunion : ∑ x ∈ s, μ.real {x} = μ.real (⋃ x ∈ s, {x}) := by
      rw [measureReal_biUnion_finset (fun x _ y _ hxy ↦ by simp [hxy])
        (fun x _ ↦ measurableSet_singleton x)]
    rw [hunion]
    exact measureReal_mono (Set.subset_univ _) |>.trans (by simp)
  have hsum : ∀ i : Fin d, Summable fun x : Fin d → ℕ ↦
      phiWeight (μ.real {x}) (μ.real {x + Pi.single i 1}) * (f (x + Pi.single i 1) - f x) ^ 2 := by
    intro i
    have h_inj : Function.Injective (fun x : Fin d → ℕ ↦ x + Pi.single i 1) := by
      intro x y hxy
      ext j
      have hj := congrFun hxy j
      dsimp at hj
      omega
    have h_shift : Summable fun x : Fin d → ℕ ↦ μ.real {x + Pi.single i 1} :=
      hμ_sum.comp_injective h_inj
    have h_wt := summable_phiWeight hμ_sum h_shift (fun _ ↦ measureReal_nonneg)
      (fun _ ↦ measureReal_nonneg)
    refine Summable.of_nonneg_of_le (fun x ↦ mul_nonneg
        (phiWeight_nonneg measureReal_nonneg measureReal_nonneg) (sq_nonneg _)) (fun x ↦ ?_)
      (h_wt.mul_right ((2 * C) ^ 2))
    refine mul_le_mul_of_nonneg_left ?_ (phiWeight_nonneg measureReal_nonneg measureReal_nonneg)
    have habs : |f (x + Pi.single i 1) - f x| ≤ 2 * C := by
      calc |f (x + Pi.single i 1) - f x| ≤ |f (x + Pi.single i 1)| + |f x| := abs_sub _ _
        _ ≤ C + C := add_le_add (hf _) (hf x)
        _ = 2 * C := by ring
    rw [← sq_abs (f (x + Pi.single i 1) - f x)]
    exact pow_le_pow_left₀ (abs_nonneg _) habs 2
  exact poisson_tensor_poincare_real ht hf_memLp hsum

end Tensor

end Papers.arxiv_2611_23180
