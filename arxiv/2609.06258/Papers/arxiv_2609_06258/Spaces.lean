module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jelena Dimitrić, Đorđe Vučković,
   Milica Žigić, "An interpolation problem for extended Gevrey regularity", arXiv:2609.06258,
   https://arxiv.org/abs/2609.06258. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Basic
public import Mathlib.Topology.Algebra.Module.LocallyConvex
public import Papers.arxiv_2609_06258.Weights
public import TauCeti.Analysis.LocallyConvex.FinalTopology

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Extended Gevrey Spaces and Locally Convex Equivalence

Formalization of Remark 2.2, the analytic lower bound for extended Gevrey weights, the
constructive Banach spaces $\mathcal{E}_{h,\tau,\sigma}([a,b])$, the continuous inclusion
Lemma 2.9, and the locally convex topological equivalence Theorem 2.5 between the extended Gevrey
spaces $\mathcal{E}_{\{\sigma\}}([a,b])$, $\mathcal{E}_{(\sigma)}([a,b])$ and their
supergeometric-factor counterparts $\mathscr{E}_{\{\sigma\}}([a,b])$,
$\mathscr{E}_{(\sigma)}([a,b])$.

## Main declarations

- **Boundary regime $\sigma = 1$ & lower bound**: `extGevreyWeight_sigma_one`,
  `extGevreyWeight_sigma_one_komatsu_M2_prime_of_tilde`,
  `extGevreyWeight_sigma_one_komatsu_M2_of_tilde`,
  `extGevreyWeight_sigma_one_komatsu_M2_prime`, `extGevreyWeight_sigma_one_komatsu_M2`,
  `summable_extGevreyWeight_sigma_one_iff`, `analytic_lower_bound_extGevreyWeight`.
- **Banach spaces $\mathcal{E}_{h,\tau,\sigma}([a,b])$**: `supNormOnIcc`, `iteratedDerivSupNorm`,
  `MemExtGevreyBanach`, `ExtGevreyBanach`, `extendIcc`, `instNormedAddCommGroupExtGevreyBanach`,
  `instNormedSpaceExtGevreyBanach`, `instCompleteSpaceExtGevreyBanach`, `extGevreyBanachInclusion`.
- **Extended Gevrey spaces & Theorem 2.5**: `MemExtGevreyRoumieu`, `MemExtGevreyBeurling`,
  `MemExtGevreyWithFactorRoumieu`, `MemExtGevreyWithFactorBeurling`, `ExtGevreyRoumieu`,
  `ExtGevreyBeurling`, `ExtGevreyWithFactorRoumieu`, `ExtGevreyWithFactorBeurling`,
  `memExtGevreyRoumieu_iff_withFactor`, `memExtGevreyBeurling_iff_withFactor`,
  `memExtGevreyWithFactorBeurling_iff_exists_h`, `extGevreyRoumieuEquivWithFactor`,
  `extGevreyBeurlingEquivWithFactor`, `constExtGevreyBeurling_one_ne_zero`,
  `constExtGevreyRoumieu_one_ne_zero`.

## Source correspondence

Reference: `novo.tex` (`arXiv:2609.06258`).
- Remark 2.2 (`lines 160–164`) & lower bound (`lines 167–170`): Section 1 declarations.
- Definition 2.3 (`\label{Def:extGS}`, `lines 265–278`), `\eqref{eq:GS-with-factor}`
  (`lines 306–324`), Theorem 2.5 (`\label{thm:with-or-without-h}`, `lines 329–338, 442–454`),
  Remark 2.6 (`lines 342–344`), Definition 2.8 (`lines 361–371`), Lemma 2.9 (`\label{tau12}`,
  `lines 390–396`), and union/intersection representations (`lines 415–417`).
-/

public section

open Filter Set TopologicalSpace
open scoped ContDiff Topology

namespace Papers.arxiv_2609_06258.ExtGevrey

/-! ### Boundary case `σ = 1` and analytic lower bound -/

/-- At `σ = 1` and `p ≥ 1`, the extended Gevrey weight reduces to the classical Gevrey weight
`M_p^{τ, 1} = p ^ (τ * p)`. -/
theorem extGevreyWeight_sigma_one {τ : ℝ} {p : ℕ} (hp : 1 ≤ p) :
    extGevreyWeight τ 1 p = (p : ℝ) ^ (τ * (p : ℝ)) := by
  rw [extGevreyWeight_of_ne_zero τ 1 (by omega), Real.rpow_one]

/-- At `σ = 1`, the generalized stability inequality `\widetilde{(M.2)'}` immediately implies
Komatsu's classical condition `(M.2)'`. -/
theorem extGevreyWeight_sigma_one_komatsu_M2_prime_of_tilde {τ C : ℝ} (hC : 1 ≤ C)
    (h : ∀ p : ℕ, extGevreyWeight τ 1 (p + 1) ≤ C ^ ((p : ℝ) ^ (1 : ℝ)) * extGevreyWeight τ 1 p) :
    ∃ C' > (0 : ℝ), ∀ p : ℕ,
      extGevreyWeight τ 1 (p + 1) ≤ C' ^ (p + 1) * extGevreyWeight τ 1 p := by
  refine ⟨C, lt_of_lt_of_le zero_lt_one hC, fun p ↦ (h p).trans ?_⟩
  have hpow : C ^ ((p : ℝ) ^ (1 : ℝ)) ≤ C ^ (p + 1) := by
    rw [Real.rpow_one, Real.rpow_natCast]; exact pow_le_pow_right₀ hC (Nat.le_succ p)
  exact mul_le_mul_of_nonneg_right hpow (extGevreyWeight_pos _ _ _).le

/-- At `σ = 1`, the generalized moderate growth inequality `\widetilde{(M.2)}` immediately
reduces to Komatsu's classical condition `(M.2)`. -/
theorem extGevreyWeight_sigma_one_komatsu_M2_of_tilde {τ C : ℝ} (hC : 1 ≤ C)
    (h : ∀ n m : ℕ, extGevreyWeight τ 1 (n + m) ≤
        C ^ ((n : ℝ) ^ (1 : ℝ) + (m : ℝ) ^ (1 : ℝ)) *
          extGevreyWeight (τ * (2 : ℝ) ^ ((1 : ℝ) - 1)) 1 n *
          extGevreyWeight (τ * (2 : ℝ) ^ ((1 : ℝ) - 1)) 1 m) :
    ∃ C' > (0 : ℝ), ∀ n m : ℕ,
      extGevreyWeight τ 1 (n + m) ≤
        C' ^ (n + m + 1) * extGevreyWeight τ 1 n * extGevreyWeight τ 1 m := by
  refine ⟨C, lt_of_lt_of_le zero_lt_one hC, fun n m ↦ ?_⟩
  have hpow : C ^ ((n : ℝ) ^ (1 : ℝ) + (m : ℝ) ^ (1 : ℝ)) ≤ C ^ (n + m + 1) := by
    rw [Real.rpow_one, Real.rpow_one, ← Nat.cast_add, Real.rpow_natCast]
    exact pow_le_pow_right₀ hC (Nat.le_succ (n + m))
  have hnm := h n m; simp only [sub_self, Real.rpow_zero, mul_one] at hnm
  exact hnm.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hpow (extGevreyWeight_pos _ _ _).le) (extGevreyWeight_pos _ _ _).le)

/-- For `τ > 0`, the Gevrey sequence `M_p^{τ, 1}` satisfies Komatsu's `(M.2)'`. -/
theorem extGevreyWeight_sigma_one_komatsu_M2_prime {τ : ℝ} (hτ : 0 < τ) :
    ∃ C > (0 : ℝ), ∀ p : ℕ,
      extGevreyWeight τ 1 (p + 1) ≤ C ^ (p + 1) * extGevreyWeight τ 1 p := by
  refine ⟨Real.exp (τ * 2), Real.exp_pos _, fun p ↦ ?_⟩
  rcases eq_or_ne p 0 with rfl | hp
  · simp [Real.one_le_exp (mul_nonneg hτ.le zero_le_two)]
  · have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hp)
    have hp1 : (1 : ℝ) ≤ (p : ℝ) := Nat.one_le_cast.mpr (Nat.pos_of_ne_zero hp)
    have hlog_succ : Real.log ((p + 1 : ℕ) : ℝ) ≤ (p : ℝ) := by
      simpa [Nat.cast_add, Nat.cast_one] using
        Real.log_le_sub_one_of_pos (x := ((p + 1 : ℕ) : ℝ)) (by positivity)
    have hlog_diff : Real.log ((p + 1 : ℕ) : ℝ) - Real.log p ≤ 1 := by
      rw [← Real.log_div (by positivity) hp_pos.ne']
      have hdiv : ((p + 1 : ℕ) : ℝ) / p = 1 + 1 / (p : ℝ) := by
        rw [Nat.cast_add, Nat.cast_one, add_div, div_self hp_pos.ne']
      have h1 := Real.log_le_sub_one_of_pos (x := ((p + 1 : ℕ) : ℝ) / p) (by positivity)
      rw [hdiv] at h1 ⊢; linarith [div_le_one_of_le₀ hp1 hp_pos.le]
    have h2 : (p : ℝ) * (Real.log ((p + 1 : ℕ) : ℝ) - Real.log p) ≤ (p : ℝ) := by
      simpa using mul_le_mul_of_nonneg_left hlog_diff hp_pos.le
    rw [extGevreyWeight_eq_exp, extGevreyWeight_eq_exp, ← Real.exp_nat_mul, ← Real.exp_add,
      Real.exp_le_exp]; simp only [Real.rpow_one]
    have h3 : ((p + 1 : ℕ) : ℝ) * Real.log ((p + 1 : ℕ) : ℝ) - (p : ℝ) * Real.log p ≤
        2 * ((p + 1 : ℕ) : ℝ) := by
      have hid : ((p + 1 : ℕ) : ℝ) * Real.log ((p + 1 : ℕ) : ℝ) - (p : ℝ) * Real.log p =
          Real.log ((p + 1 : ℕ) : ℝ) + (p : ℝ) * (Real.log ((p + 1 : ℕ) : ℝ) - Real.log p) := by
        push_cast; ring
      have hp2 : (p : ℝ) + (p : ℝ) ≤ 2 * ((p + 1 : ℕ) : ℝ) := by push_cast; linarith
      linarith [hlog_succ, h2]
    linarith [mul_le_mul_of_nonneg_left h3 hτ.le]

/-- For `τ > 0`, the Gevrey sequence `M_n^{τ, 1}` satisfies Komatsu's `(M.2)`. -/
theorem extGevreyWeight_sigma_one_komatsu_M2 {τ : ℝ} (hτ : 0 < τ) :
    ∃ C > (0 : ℝ), ∀ n m : ℕ,
      extGevreyWeight τ 1 (n + m) ≤
        C ^ (n + m + 1) * extGevreyWeight τ 1 n * extGevreyWeight τ 1 m := by
  let c : ℝ := τ * (Real.log 2 + 1)
  have hc_nonneg : 0 ≤ c :=
    mul_nonneg hτ.le (by linarith [Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2)])
  refine ⟨Real.exp c, Real.exp_pos c, fun n m ↦ ?_⟩
  wlog hmn : m ≤ n generalizing n m
  · simpa [add_comm, mul_assoc, mul_left_comm, mul_comm] using this m n (Nat.le_of_not_ge hmn)
  rcases eq_or_ne m 0 with rfl | hm
  · simpa [extGevreyWeight_zero] using
      le_mul_of_one_le_left (extGevreyWeight_pos _ _ _).le (one_le_pow₀ (Real.one_le_exp hc_nonneg))
  · have hm_pos : 0 < (m : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm)
    have hn_pos : 0 < (n : ℝ) := lt_of_lt_of_le hm_pos (Nat.cast_le.mpr hmn)
    have hlog_add : Real.log ((n + m : ℕ) : ℝ) ≤ Real.log 2 + Real.log n :=
      (Real.log_le_log (by positivity) (by exact_mod_cast (by omega : n + m ≤ 2 * n))).trans_eq
        (Real.log_mul two_ne_zero hn_pos.ne')
    have hlog_div : (m : ℝ) * Real.log n ≤ (m : ℝ) * Real.log m + ((n : ℝ) + (m : ℝ)) := by
      have hdiv_log : Real.log ((n : ℝ) / m) ≤ (n : ℝ) / (m : ℝ) := by
        linarith [Real.log_le_sub_one_of_pos (x := (n : ℝ) / m) (by positivity)]
      have hlog_n : Real.log n = Real.log m + Real.log ((n : ℝ) / m) := by
        rw [← Real.log_mul hm_pos.ne' (div_ne_zero hn_pos.ne' hm_pos.ne'),
          mul_div_cancel₀ _ hm_pos.ne']
      have h2 : (m : ℝ) * Real.log ((n : ℝ) / m) ≤ (n : ℝ) :=
        (mul_le_mul_of_nonneg_left hdiv_log hm_pos.le).trans_eq (mul_div_cancel₀ _ hm_pos.ne')
      rw [hlog_n, mul_add]; linarith
    rw [extGevreyWeight_eq_exp, extGevreyWeight_eq_exp, extGevreyWeight_eq_exp, ← Real.exp_nat_mul,
      ← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]; simp only [Real.rpow_one]
    have hstep1 : τ * ((n + m : ℕ) : ℝ) * Real.log ((n + m : ℕ) : ℝ) ≤
        τ * ((n : ℝ) + (m : ℝ)) * (Real.log 2 + Real.log n) := by
      simpa only [Nat.cast_add] using
        mul_le_mul_of_nonneg_left hlog_add (mul_nonneg hτ.le (Nat.cast_nonneg (n + m)))
    have hstep2 : ((n : ℝ) + (m : ℝ)) * c ≤ ((n + m + 1 : ℕ) : ℝ) * c :=
      mul_le_mul_of_nonneg_right (by push_cast; linarith) hc_nonneg
    have hstep3 : τ * ((n : ℝ) + (m : ℝ)) * (Real.log 2 + Real.log n) ≤
        ((n : ℝ) + (m : ℝ)) * c + τ * (n : ℝ) * Real.log n + τ * (m : ℝ) * Real.log m := by
      have := mul_le_mul_of_nonneg_left hlog_div hτ.le
      simp only [c]; linarith [show τ * ((n : ℝ) + (m : ℝ)) * (Real.log 2 + Real.log n) =
        τ * Real.log 2 * ((n : ℝ) + (m : ℝ)) + τ * (n : ℝ) * Real.log n +
          τ * ((m : ℝ) * Real.log n) by ring,
        show ((n : ℝ) + (m : ℝ)) * (τ * (Real.log 2 + 1)) =
          τ * Real.log 2 * ((n : ℝ) + (m : ℝ)) + τ * ((n : ℝ) + (m : ℝ)) by ring]
    linarith

private lemma extGevreyWeight_sigma_one_ratio_bounds {τ : ℝ} (hτ : 0 < τ) {n : ℕ} (hn : 1 ≤ n) :
    (Real.exp τ)⁻¹ * (((n + 1 : ℕ) : ℝ) ^ τ)⁻¹ ≤
        extGevreyWeight τ 1 n / extGevreyWeight τ 1 (n + 1) ∧
      extGevreyWeight τ 1 n / extGevreyWeight τ 1 (n + 1) ≤ (((n + 1 : ℕ) : ℝ) ^ τ)⁻¹ := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hn1_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
  rw [extGevreyWeight_sigma_one hn, extGevreyWeight_sigma_one (by omega : 1 ≤ n + 1)]
  have hsplit : ((n + 1 : ℕ) : ℝ) ^ (τ * ((n + 1 : ℕ) : ℝ)) =
      ((n + 1 : ℕ) : ℝ) ^ (τ * (n : ℝ)) * ((n + 1 : ℕ) : ℝ) ^ τ := by
    rw [← Real.rpow_add hn1_pos]; congr 1; push_cast; ring
  have hbase_ge : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) / (n : ℝ) := by
    rw [one_le_div hn_pos]; exact_mod_cast Nat.le_succ n
  have hbase_le : ((n + 1 : ℕ) : ℝ) / (n : ℝ) ≤ Real.exp (1 / (n : ℝ)) := by
    have hdiv : ((n + 1 : ℕ) : ℝ) / (n : ℝ) = 1 / (n : ℝ) + 1 := by
      rw [Nat.cast_add, Nat.cast_one, add_div, div_self hn_pos.ne', add_comm]
    rw [hdiv]; exact Real.add_one_le_exp (1 / (n : ℝ))
  have hpow_le : (((n + 1 : ℕ) : ℝ) / (n : ℝ)) ^ (τ * (n : ℝ)) ≤ Real.exp τ :=
    (Real.rpow_le_rpow (by positivity) hbase_le (by positivity)).trans_eq (by
      rw [← Real.exp_mul]; congr 1; rw [one_div_mul_eq_div, mul_div_cancel_right₀ _ hn_pos.ne'])
  rw [hsplit, div_mul_eq_div_div, ← Real.div_rpow hn_pos.le hn1_pos.le,
    ← inv_div ((n + 1 : ℕ) : ℝ) (n : ℝ), Real.inv_rpow (by positivity), div_eq_mul_inv]
  have hinv_pos : 0 < (((n + 1 : ℕ) : ℝ) ^ τ)⁻¹ := inv_pos.mpr (Real.rpow_pos_of_pos hn1_pos τ)
  exact ⟨mul_le_mul_of_nonneg_right (inv_anti₀ (by positivity) hpow_le) hinv_pos.le,
    (mul_le_mul_of_nonneg_right
      (inv_le_one_of_one_le₀ (Real.one_le_rpow hbase_ge (by positivity))) hinv_pos.le).trans_eq
      (one_mul _)⟩

/-- Non-quasianalyticity `(M.3)'` at `σ = 1`: the Gevrey sequence `M_n^{τ, 1}` (`τ > 0`)
satisfies `∑' n, M_n^{τ, 1} / M_{n+1}^{τ, 1} < ∞` if and only if `τ > 1`. -/
theorem summable_extGevreyWeight_sigma_one_iff {τ : ℝ} (hτ : 0 < τ) :
    Summable (fun n : ℕ ↦ extGevreyWeight τ 1 n / extGevreyWeight τ 1 (n + 1)) ↔ 1 < τ := by
  have hp_iff : Summable (fun n : ℕ ↦ (((n + 1 : ℕ) : ℝ) ^ τ)⁻¹) ↔ 1 < τ := by
    rw [summable_nat_add_iff (f := fun n : ℕ ↦ ((n : ℝ) ^ τ)⁻¹) 1]; exact Real.summable_nat_rpow_inv
  rw [← hp_iff, ← summable_nat_add_iff 1]; constructor
  · intro hsum
    have hdom : Summable (fun n : ℕ ↦ Real.exp τ * ((Real.exp τ)⁻¹ * (((n + 2 : ℕ) : ℝ) ^ τ)⁻¹)) :=
      (Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ by
        simpa [Nat.add_assoc] using
          (extGevreyWeight_sigma_one_ratio_bounds hτ (by omega : 1 ≤ n + 1)).1) hsum).mul_left
        (Real.exp τ)
    have hsimp : (fun n : ℕ ↦ Real.exp τ * ((Real.exp τ)⁻¹ * (((n + 2 : ℕ) : ℝ) ^ τ)⁻¹)) =
        fun n : ℕ ↦ (((n + 1 + 1 : ℕ) : ℝ) ^ τ)⁻¹ := by
      ext n; rw [← mul_assoc, mul_inv_cancel₀ (Real.exp_pos τ).ne', one_mul]
    rw [hsimp] at hdom
    exact (summable_nat_add_iff (f := fun n : ℕ ↦ (((n + 1 : ℕ) : ℝ) ^ τ)⁻¹) 1).mp hdom
  · exact fun hsum ↦ Summable.of_nonneg_of_le
      (fun n ↦ div_nonneg (extGevreyWeight_pos _ _ _).le (extGevreyWeight_pos _ _ _).le)
      (fun n ↦ (extGevreyWeight_sigma_one_ratio_bounds hτ (by omega : 1 ≤ n + 1)).2)
      ((summable_nat_add_iff (f := fun n : ℕ ↦ (((n + 1 : ℕ) : ℝ) ^ τ)⁻¹) 1).2 hsum)

/-- Analytic lower bound for extended Gevrey weights: for all `τ > 0` and `σ > 1`, there exists
`c > 0` such that `c ^ n * n ^ n ≤ M_n^{τ, σ}` for every `n : ℕ`. -/
theorem analytic_lower_bound_extGevreyWeight {τ σ : ℝ} (hτ : 0 < τ) (hσ : 1 < σ) :
    ∃ c > (0 : ℝ), ∀ n : ℕ, c ^ n * (n : ℝ) ^ n ≤ extGevreyWeight τ σ n := by
  let R : ℝ := 1 / (Real.exp 1 * (σ - 1)); let h : ℝ := Real.exp R
  let A : ℝ := Real.exp (τ / (σ * Real.exp 1) * h ^ (σ / τ))
  have hA1 : 1 ≤ A := Real.one_le_exp (by positivity); have hA_pos : 0 < A := by linarith
  refine ⟨A⁻¹, inv_pos.mpr hA_pos, fun n ↦ ?_⟩
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    have hnn_le : (n : ℝ) ^ n ≤ h ^ ((n : ℝ) ^ σ) := by
      rw [← Real.rpow_natCast, Real.rpow_def_of_pos hn_pos, mul_comm]
      exact (Real.exp_le_exp.mpr (mul_log_le_div_exp_mul_rpow hσ
        (Nat.one_le_cast.mpr (Nat.pos_of_ne_zero hn)))).trans_eq (Real.exp_mul R ((n : ℝ) ^ σ))
    have hdiv := rpow_div_extGevreyWeight_le (Real.exp_pos R) hτ hσ n
    rw [div_le_iff₀ (extGevreyWeight_pos τ σ n)] at hdiv
    have hpow_le : (A⁻¹) ^ n ≤ A⁻¹ :=
      pow_le_of_le_one (inv_nonneg.mpr hA_pos.le) (inv_le_one_of_one_le₀ hA1) hn
    exact (mul_le_mul hpow_le hnn_le (by positivity) (inv_nonneg.mpr hA_pos.le)).trans
      ((mul_le_mul_of_nonneg_left hdiv (inv_nonneg.mpr hA_pos.le)).trans_eq (by
        rw [← mul_assoc, inv_mul_cancel₀ hA_pos.ne', one_mul]))

/-! ### Supremum norms on `[a, b]` and constructive Banach spaces `E_{h,τ,σ}([a,b])` -/

/-- Supremum norm of a real-valued function on the closed interval `[a, b]`. -/
@[expose] noncomputable def supNormOnIcc (a b : ℝ) (g : ℝ → ℝ) : ℝ :=
  sSup ((fun x ↦ |g x|) '' Set.Icc a b)

/-- Definitional unfolding of `supNormOnIcc`. -/
theorem supNormOnIcc_def (a b : ℝ) (g : ℝ → ℝ) :
    supNormOnIcc a b g = sSup ((fun x ↦ |g x|) '' Set.Icc a b) := rfl

/-- Supremum norm of the `n`-th within-derivative of `f` on `[a, b]`. -/
@[expose] noncomputable def iteratedDerivSupNorm (a b : ℝ) (f : ℝ → ℝ) (n : ℕ) : ℝ :=
  supNormOnIcc a b (iteratedDerivWithin n f (Set.Icc a b))

/-- Definitional unfolding of `iteratedDerivSupNorm`. -/
theorem iteratedDerivSupNorm_def (a b : ℝ) (f : ℝ → ℝ) (n : ℕ) :
    iteratedDerivSupNorm a b f n = supNormOnIcc a b (iteratedDerivWithin n f (Set.Icc a b)) := rfl

private lemma bddAbove_abs_image_Icc {a b : ℝ} {g : ℝ → ℝ} (hg : ContinuousOn g (Set.Icc a b)) :
    BddAbove ((fun x ↦ |g x|) '' Set.Icc a b) := isCompact_Icc.bddAbove_image hg.norm

private lemma supNormOnIcc_nonneg {a b : ℝ} (hab : a ≤ b) {g : ℝ → ℝ}
    (hg : ContinuousOn g (Set.Icc a b)) : 0 ≤ supNormOnIcc a b g :=
  le_trans (abs_nonneg (g a)) (le_csSup (bddAbove_abs_image_Icc hg) ⟨a, left_mem_Icc.mpr hab, rfl⟩)

private lemma abs_le_supNormOnIcc {a b : ℝ} {g : ℝ → ℝ} (hg : ContinuousOn g (Set.Icc a b))
    {x : ℝ} (hx : x ∈ Set.Icc a b) : |g x| ≤ supNormOnIcc a b g :=
  le_csSup (bddAbove_abs_image_Icc hg) ⟨x, hx, rfl⟩

private lemma supNormOnIcc_le {a b M : ℝ} (hab : a ≤ b) {g : ℝ → ℝ}
    (hg : ∀ x ∈ Set.Icc a b, |g x| ≤ M) : supNormOnIcc a b g ≤ M := by
  refine csSup_le ((Set.nonempty_Icc.mpr hab).image _) ?_; rintro _ ⟨x, hx, rfl⟩; exact hg x hx

private lemma supNormOnIcc_of_lt {a b : ℝ} (hba : b < a) (g : ℝ → ℝ) : supNormOnIcc a b g = 0 := by
  simp [supNormOnIcc, Set.Icc_eq_empty_of_lt hba]

private lemma supNormOnIcc_zero (a b : ℝ) : supNormOnIcc a b 0 = 0 := by
  by_cases hab : a ≤ b
  · exact le_antisymm (supNormOnIcc_le hab fun _ _ ↦ by simp)
      (supNormOnIcc_nonneg hab continuousOn_const)
  · exact supNormOnIcc_of_lt (not_le.mp hab) 0

private lemma supNormOnIcc_congr {a b : ℝ} {g₁ g₂ : ℝ → ℝ} (h : Set.EqOn g₁ g₂ (Set.Icc a b)) :
    supNormOnIcc a b g₁ = supNormOnIcc a b g₂ := by
  simp only [supNormOnIcc]; congr 1; exact Set.image_congr fun x hx ↦ by rw [h hx]

private lemma supNormOnIcc_add_le {a b : ℝ} (hab : a ≤ b) {g₁ g₂ : ℝ → ℝ}
    (hg₁ : ContinuousOn g₁ (Set.Icc a b)) (hg₂ : ContinuousOn g₂ (Set.Icc a b)) :
    supNormOnIcc a b (g₁ + g₂) ≤ supNormOnIcc a b g₁ + supNormOnIcc a b g₂ :=
  supNormOnIcc_le hab fun x hx ↦ (abs_add_le (g₁ x) (g₂ x)).trans
    (add_le_add (abs_le_supNormOnIcc hg₁ hx) (abs_le_supNormOnIcc hg₂ hx))

private lemma supNormOnIcc_smul {a b : ℝ} (hab : a ≤ b) (c : ℝ) {g : ℝ → ℝ}
    (hg : ContinuousOn g (Set.Icc a b)) : supNormOnIcc a b (c • g) = |c| * supNormOnIcc a b g := by
  refine le_antisymm (supNormOnIcc_le hab fun x hx ↦ ?_) ?_
  · simp only [Pi.smul_apply, smul_eq_mul, abs_mul]
    exact mul_le_mul_of_nonneg_left (abs_le_supNormOnIcc hg hx) (abs_nonneg c)
  · rcases eq_or_ne c 0 with rfl | hc
    · simp [supNormOnIcc_zero]
    · have h1 := supNormOnIcc_le hab (g := c⁻¹ • (c • g)) fun x hx ↦ by
        have hpt := abs_le_supNormOnIcc (hg.const_smul c) hx
        simp only [Pi.smul_apply, smul_eq_mul, abs_mul] at hpt ⊢
        exact mul_le_mul_of_nonneg_left hpt (abs_nonneg c⁻¹)
      rw [inv_smul_smul₀ hc, abs_inv] at h1
      exact (mul_le_mul_of_nonneg_left h1 (abs_nonneg c)).trans_eq (by
        rw [← mul_assoc, mul_inv_cancel₀ (abs_ne_zero.mpr hc), one_mul])

private lemma continuousOn_iteratedDerivWithin_Icc {a b : ℝ} {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ ∞ f (Set.Icc a b)) (n : ℕ) :
    ContinuousOn (iteratedDerivWithin n f (Set.Icc a b)) (Set.Icc a b) := by
  by_cases hab : a < b
  · exact hf.continuousOn_iteratedDerivWithin (WithTop.coe_le_coe.mpr le_top) (uniqueDiffOn_Icc hab)
  · exact Set.Subsingleton.continuousOn (f := iteratedDerivWithin n f (Set.Icc a b))
      fun x hx y hy ↦ by linarith [hx.1, hx.2, hy.1, hy.2, not_lt.mp hab]

private lemma iteratedDerivWithin_zero_fun_Icc (a b : ℝ) (n : ℕ) :
    iteratedDerivWithin n (0 : ℝ → ℝ) (Set.Icc a b) = 0 := by
  induction n with
  | zero => exact iteratedDerivWithin_zero
  | succ k ih =>
    rw [iteratedDerivWithin_succ, ih]; exact derivWithin_zero (𝕜 := ℝ) (F := ℝ) (Set.Icc a b)

/-- Predicate asserting that `f : ℝ → ℝ` belongs to the constructive Banach space
`E_{h,τ,σ}([a,b])`: `f` is smooth on `[a, b]` and the ratios
`sup_{x ∈ [a,b]} |f^{(n)}(x)| / (h ^ (n ^ σ) * M_n^{τ,σ})` are uniformly bounded in `n`. -/
@[expose] def MemExtGevreyBanach (h τ σ a b : ℝ) (f : ℝ → ℝ) : Prop :=
  ContDiffOn ℝ ∞ f (Set.Icc a b) ∧
    BddAbove (Set.range fun n : ℕ ↦
      iteratedDerivSupNorm a b f n / (h ^ ((n : ℝ) ^ σ) * extGevreyWeight τ σ n))

/-- Definitional unfolding of `MemExtGevreyBanach`. -/
theorem memExtGevreyBanach_def (h τ σ a b : ℝ) (f : ℝ → ℝ) :
    MemExtGevreyBanach h τ σ a b f =
      (ContDiffOn ℝ ∞ f (Set.Icc a b) ∧
        BddAbove (Set.range fun n : ℕ ↦
          iteratedDerivSupNorm a b f n / (h ^ ((n : ℝ) ^ σ) * extGevreyWeight τ σ n))) :=
  rfl

/-- Submodule of `α → ℝ` determined by a predicate closed under `0`, `+`, and `ℝ`-scalar
multiplication. -/
@[expose] def predSubmodule {α : Type*} (P : (α → ℝ) → Prop)
    (h0 : P 0) (hadd : ∀ {_f _g}, P _f → P _g → P (_f + _g))
    (hsmul : ∀ (c : ℝ) {_f}, P _f → P (c • _f)) : Submodule ℝ (α → ℝ) where
  carrier := { f | P f }
  zero_mem' := h0
  add_mem' hf hg := hadd hf hg
  smul_mem' c {_} hf := hsmul c hf

/-- Induced `AddCommGroup` on `{ f : α → ℝ // P f }` from a linear predicate `P`. -/
@[expose, instance_reducible] def subtypeAddCommGroup {α : Type*} (P : (α → ℝ) → Prop)
    (h0 : P 0) (hadd : ∀ {_f _g}, P _f → P _g → P (_f + _g))
    (hsmul : ∀ (c : ℝ) {_f}, P _f → P (c • _f)) : AddCommGroup { f : α → ℝ // P f } :=
  show AddCommGroup { f : α → ℝ // P f } from (predSubmodule P h0 hadd hsmul).addCommGroup

/-- Induced `Module ℝ` on `{ f : α → ℝ // P f }` from a linear predicate `P`. -/
@[expose, instance_reducible] def subtypeModule {α : Type*} (P : (α → ℝ) → Prop)
    (h0 : P 0) (hadd : ∀ {_f _g}, P _f → P _g → P (_f + _g))
    (hsmul : ∀ (c : ℝ) {_f}, P _f → P (c • _f)) :
    @Module ℝ { f : α → ℝ // P f } _ (subtypeAddCommGroup P h0 hadd hsmul).toAddCommMonoid :=
  show @Module ℝ { f : α → ℝ // P f } _ (subtypeAddCommGroup P h0 hadd hsmul).toAddCommMonoid from
    (predSubmodule P h0 hadd hsmul).module

/-- Restriction predicate on `[a, b]` induced by a predicate `P` on `ℝ → ℝ`. -/
@[expose] def restrictPred (a b : ℝ) (P : (ℝ → ℝ) → Prop) (f : Set.Icc a b → ℝ) : Prop :=
  ∃ F : ℝ → ℝ, (∀ x : Set.Icc a b, F x = f x) ∧ P F

/-- Induced `AddCommGroup` on `{ f : Set.Icc a b → ℝ // restrictPred a b P f }`. -/
@[expose, instance_reducible] def restrictAddCommGroup (a b : ℝ) (P : (ℝ → ℝ) → Prop)
    (h0 : P 0) (hadd : ∀ {F G}, P F → P G → P (F + G))
    (hsmul : ∀ (c : ℝ) {F}, P F → P (c • F)) :
    AddCommGroup { f : Set.Icc a b → ℝ // restrictPred a b P f } :=
  subtypeAddCommGroup (restrictPred a b P) ⟨0, fun _ ↦ rfl, h0⟩
    (fun ⟨F, hF, hf⟩ ⟨G, hG, hg⟩ ↦ ⟨F + G, fun x ↦ by simp [hF x, hG x], hadd hf hg⟩)
    (fun c _ ⟨F, hF, hf⟩ ↦ ⟨c • F, fun x ↦ by simp [hF x], hsmul c hf⟩)

/-- Induced `Module ℝ` on `{ f : Set.Icc a b → ℝ // restrictPred a b P f }`. -/
@[expose, instance_reducible] def restrictModule (a b : ℝ) (P : (ℝ → ℝ) → Prop)
    (h0 : P 0) (hadd : ∀ {F G}, P F → P G → P (F + G))
    (hsmul : ∀ (c : ℝ) {F}, P F → P (c • F)) :
    @Module ℝ { f : Set.Icc a b → ℝ // restrictPred a b P f } _
      (restrictAddCommGroup a b P h0 hadd hsmul).toAddCommMonoid :=
  subtypeModule (restrictPred a b P) ⟨0, fun _ ↦ rfl, h0⟩
    (fun ⟨F, hF, hf⟩ ⟨G, hG, hg⟩ ↦ ⟨F + G, fun x ↦ by simp [hF x, hG x], hadd hf hg⟩)
    (fun c _ ⟨F, hF, hf⟩ ↦ ⟨c • F, fun x ↦ by simp [hF x], hsmul c hf⟩)

lemma restrict_ext {a b : ℝ} {P : (ℝ → ℝ) → Prop}
    {f g : { f : Set.Icc a b → ℝ // restrictPred a b P f }}
    (h : ∀ x : Set.Icc a b, f.1 x = g.1 x) : f = g :=
  Subtype.ext (funext h)

/-- Constructive Banach space `E_{h,τ,σ}([a,b])` realized as functions on `[a, b]` admitting a
smooth extension to `ℝ` with finite `‖·‖_{h,τ,σ}` norm. -/
@[expose] def ExtGevreyBanach (h τ σ a b : ℝ) : Type :=
  { f : Set.Icc a b → ℝ // restrictPred a b (MemExtGevreyBanach h τ σ a b) f }

/-- Canonical zero-extension of a function on `[a, b]` to `ℝ`. -/
@[expose] noncomputable def extendIcc {a b : ℝ} (f : Set.Icc a b → ℝ) : ℝ → ℝ :=
  Function.extend Subtype.val f 0

/-- Evaluation of `extendIcc f` at points of `[a, b]`. -/
@[simp]
theorem extendIcc_apply {a b : ℝ} (f : Set.Icc a b → ℝ) (x : Set.Icc a b) :
    extendIcc f x = f x :=
  Subtype.val_injective.extend_apply f 0 x

private lemma eqOn_extendIcc {a b : ℝ} {f : Set.Icc a b → ℝ} {F : ℝ → ℝ}
    (hF : ∀ x : Set.Icc a b, F x = f x) : Set.EqOn (extendIcc f) F (Set.Icc a b) :=
  fun x hx ↦ by rw [extendIcc_apply f ⟨x, hx⟩, hF ⟨x, hx⟩]

private lemma memExtGevreyBanach_congr {h τ σ a b : ℝ} {F₁ F₂ : ℝ → ℝ}
    (hEq : Set.EqOn F₁ F₂ (Set.Icc a b)) :
    MemExtGevreyBanach h τ σ a b F₁ ↔ MemExtGevreyBanach h τ σ a b F₂ := by
  simp only [memExtGevreyBanach_def, iteratedDerivSupNorm_def]
  have hcd : ContDiffOn ℝ ∞ F₁ (Set.Icc a b) ↔ ContDiffOn ℝ ∞ F₂ (Set.Icc a b) :=
    ⟨fun h1 ↦ h1.congr hEq.symm, fun h2 ↦ h2.congr hEq⟩
  have hsup : ∀ n : ℕ, supNormOnIcc a b (iteratedDerivWithin n F₁ (Set.Icc a b)) =
      supNormOnIcc a b (iteratedDerivWithin n F₂ (Set.Icc a b)) :=
    fun n ↦ supNormOnIcc_congr (iteratedDerivWithin_congr hEq)
  simp_rw [hcd, hsup]

private lemma memExtGevreyBanach_extendIcc {h τ σ a b : ℝ} {f : Set.Icc a b → ℝ}
    (hf : restrictPred a b (MemExtGevreyBanach h τ σ a b) f) :
    MemExtGevreyBanach h τ σ a b (extendIcc f) :=
  let ⟨_, hF, hmem⟩ := hf; (memExtGevreyBanach_congr (eqOn_extendIcc hF)).mpr hmem

lemma memExtGevreyBanach_zero (h τ σ a b : ℝ) :
    MemExtGevreyBanach h τ σ a b 0 :=
  ⟨contDiffOn_const, ⟨0, by
    rintro _ ⟨n, rfl⟩
    simp [iteratedDerivSupNorm, iteratedDerivWithin_zero_fun_Icc, supNormOnIcc_zero]⟩⟩

lemma memExtGevreyBanach_add {h τ σ a b : ℝ} {F₁ F₂ : ℝ → ℝ}
    (hf₁ : MemExtGevreyBanach h τ σ a b F₁) (hf₂ : MemExtGevreyBanach h τ σ a b F₂) :
    MemExtGevreyBanach h τ σ a b (F₁ + F₂) := by
  refine ⟨hf₁.1.add hf₂.1, ?_⟩
  obtain ⟨M₁, hM₁⟩ := hf₁.2; obtain ⟨M₂, hM₂⟩ := hf₂.2
  refine ⟨max M₁ 0 + max M₂ 0, ?_⟩; rintro _ ⟨n, rfl⟩
  let d : ℝ := h ^ ((n : ℝ) ^ σ) * extGevreyWeight τ σ n
  by_cases hab : a ≤ b
  · have hnum_le : iteratedDerivSupNorm a b (F₁ + F₂) n ≤
        iteratedDerivSupNorm a b F₁ n + iteratedDerivSupNorm a b F₂ n := by
      rcases lt_or_eq_of_le hab with hlt | rfl
      · have hcongr : Set.EqOn (iteratedDerivWithin n (F₁ + F₂) (Set.Icc a b))
            (iteratedDerivWithin n F₁ (Set.Icc a b) + iteratedDerivWithin n F₂ (Set.Icc a b))
            (Set.Icc a b) := fun x hx ↦
          iteratedDerivWithin_add (n := n) hx (uniqueDiffOn_Icc hlt)
            ((hf₁.1.contDiffWithinAt hx).of_le (WithTop.coe_le_coe.mpr le_top))
            ((hf₂.1.contDiffWithinAt hx).of_le (WithTop.coe_le_coe.mpr le_top))
        rw [iteratedDerivSupNorm_def, supNormOnIcc_congr hcongr]
        exact supNormOnIcc_add_le hab (continuousOn_iteratedDerivWithin_Icc hf₁.1 n)
          (continuousOn_iteratedDerivWithin_Icc hf₂.1 n)
      · refine supNormOnIcc_le le_rfl fun x hx ↦ ?_
        have hxa : x = a := le_antisymm hx.2 hx.1; subst hxa
        rcases eq_or_ne n 0 with rfl | hn
        · simp only [iteratedDerivWithin_zero, Pi.add_apply]
          exact (abs_add_le _ _).trans
            (add_le_add (abs_le_supNormOnIcc (continuousOn_iteratedDerivWithin_Icc hf₁.1 0) hx)
              (abs_le_supNormOnIcc (continuousOn_iteratedDerivWithin_Icc hf₂.1 0) hx))
        · obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
          have hnotu : ¬UniqueDiffWithinAt ℝ ({x} : Set ℝ) x := fun hu ↦ by
            have h1 := (hasFDerivWithinAt_singleton (fun _ : ℝ ↦ (0 : ℝ)) x).fderivWithin hu
            have h2 := (((hasDerivAt_id x).sub_const x).hasDerivWithinAt
              (s := {x})).hasFDerivWithinAt.fderivWithin hu
            have hcongr : fderivWithin ℝ (fun _ : ℝ ↦ (0 : ℝ)) {x} x =
                fderivWithin ℝ (fun t : ℝ ↦ t - x) {x} x :=
              fderivWithin_congr (fun y hy ↦ by simp [Set.mem_singleton_iff.mp hy]) (by simp)
            simpa using congrArg (fun L : ℝ →L[ℝ] ℝ ↦ L 1) (h1.symm.trans (hcongr.trans h2))
          rw [iteratedDerivWithin_succ, Set.Icc_self,
            derivWithin_zero_of_not_uniqueDiffWithinAt hnotu]
          simp only [abs_zero]
          exact add_nonneg
            (supNormOnIcc_nonneg le_rfl (continuousOn_iteratedDerivWithin_Icc hf₁.1 _))
            (supNormOnIcc_nonneg le_rfl (continuousOn_iteratedDerivWithin_Icc hf₂.1 _))
    by_cases hd : 0 < d
    · exact ((div_le_div_of_nonneg_right hnum_le hd.le).trans_eq (add_div _ _ _)).trans
        (add_le_add ((hM₁ ⟨n, rfl⟩).trans (le_max_left _ _))
          ((hM₂ ⟨n, rfl⟩).trans (le_max_left _ _)))
    · exact (div_nonpos_of_nonneg_of_nonpos
        (supNormOnIcc_nonneg hab (continuousOn_iteratedDerivWithin_Icc (hf₁.1.add hf₂.1) n))
        (not_lt.mp hd)).trans (add_nonneg (le_max_right _ _) (le_max_right _ _))
  · simp [iteratedDerivSupNorm_def, supNormOnIcc_of_lt (not_le.mp hab),
      add_nonneg (le_max_right M₁ 0) (le_max_right M₂ 0)]

lemma memExtGevreyBanach_smul {h τ σ a b : ℝ} (c : ℝ) {F : ℝ → ℝ}
    (hf : MemExtGevreyBanach h τ σ a b F) : MemExtGevreyBanach h τ σ a b (c • F) := by
  refine ⟨hf.1.const_smul c, ?_⟩
  obtain ⟨M, hM⟩ := hf.2; refine ⟨|c| * max M 0, ?_⟩; rintro _ ⟨n, rfl⟩; dsimp only
  let d : ℝ := h ^ ((n : ℝ) ^ σ) * extGevreyWeight τ σ n
  by_cases hab : a ≤ b
  · have hnum_eq : iteratedDerivSupNorm a b (c • F) n = |c| * iteratedDerivSupNorm a b F n := by
      rw [iteratedDerivSupNorm_def, supNormOnIcc_congr (fun _ _ ↦
        iteratedDerivWithin_const_smul_field c F)]
      exact supNormOnIcc_smul hab c (continuousOn_iteratedDerivWithin_Icc hf.1 n)
    by_cases hd : 0 < d
    · rw [hnum_eq, mul_div_assoc]
      exact mul_le_mul_of_nonneg_left ((hM ⟨n, rfl⟩).trans (le_max_left _ _)) (abs_nonneg c)
    · exact (div_nonpos_of_nonneg_of_nonpos
        (supNormOnIcc_nonneg hab (continuousOn_iteratedDerivWithin_Icc (hf.1.const_smul c) n))
        (not_lt.mp hd)).trans (mul_nonneg (abs_nonneg c) (le_max_right _ _))
  · simp [iteratedDerivSupNorm_def, supNormOnIcc_of_lt (not_le.mp hab),
      mul_nonneg (abs_nonneg c) (le_max_right M 0)]

instance instAddCommGroupExtGevreyBanach (h τ σ a b : ℝ) :
    AddCommGroup (ExtGevreyBanach h τ σ a b) :=
  restrictAddCommGroup a b (MemExtGevreyBanach h τ σ a b)
    (memExtGevreyBanach_zero h τ σ a b) memExtGevreyBanach_add memExtGevreyBanach_smul

instance instModuleExtGevreyBanach (h τ σ a b : ℝ) :
    Module ℝ (ExtGevreyBanach h τ σ a b) :=
  restrictModule a b (MemExtGevreyBanach h τ σ a b)
    (memExtGevreyBanach_zero h τ σ a b) memExtGevreyBanach_add memExtGevreyBanach_smul

@[simp] private lemma extGevreyBanach_zero_val {h τ σ a b : ℝ} (x : Set.Icc a b) :
    (0 : ExtGevreyBanach h τ σ a b).1 x = 0 := rfl

@[simp] private lemma extGevreyBanach_add_val {h τ σ a b : ℝ}
    (f g : ExtGevreyBanach h τ σ a b) (x : Set.Icc a b) :
    (f + g).1 x = f.1 x + g.1 x := rfl

@[simp] private lemma extGevreyBanach_sub_val {h τ σ a b : ℝ}
    (f g : ExtGevreyBanach h τ σ a b) (x : Set.Icc a b) :
    (f - g).1 x = f.1 x - g.1 x := rfl

@[simp] private lemma extGevreyBanach_smul_val {h τ σ a b : ℝ}
    (c : ℝ) (f : ExtGevreyBanach h τ σ a b) (x : Set.Icc a b) :
    (c • f).1 x = c * f.1 x := rfl

/-- Underlying norm functional `‖f‖_{h,τ,σ}` on `ExtGevreyBanach h τ σ a b`. -/
@[expose] noncomputable def extGevreyBanachNorm (h τ σ a b : ℝ)
    (f : ExtGevreyBanach h τ σ a b) : ℝ :=
  sSup (Set.range fun n : ℕ ↦
    iteratedDerivSupNorm a b (extendIcc f.1) n / (h ^ ((n : ℝ) ^ σ) * extGevreyWeight τ σ n))

noncomputable instance instNormExtGevreyBanach (h τ σ a b : ℝ) :
    Norm (ExtGevreyBanach h τ σ a b) :=
  ⟨extGevreyBanachNorm h τ σ a b⟩

lemma weightDenom_pos {h τ σ : ℝ} (hh : 0 < h) (n : ℕ) :
    0 < h ^ ((n : ℝ) ^ σ) * extGevreyWeight τ σ n :=
  mul_pos (Real.rpow_pos_of_pos hh _) (extGevreyWeight_pos τ σ n)

private lemma extGevreyBanachNorm_nonneg {h τ σ a b : ℝ} (hh : 0 < h) (hab : a ≤ b)
    (f : ExtGevreyBanach h τ σ a b) : 0 ≤ extGevreyBanachNorm h τ σ a b f := by
  have hf := memExtGevreyBanach_extendIcc f.2
  have h0 : 0 ≤ iteratedDerivSupNorm a b (extendIcc f.1) 0 /
      (h ^ (((0 : ℕ) : ℝ) ^ σ) * extGevreyWeight τ σ 0) :=
    div_nonneg (supNormOnIcc_nonneg hab (continuousOn_iteratedDerivWithin_Icc hf.1 0))
      (weightDenom_pos (τ := τ) (σ := σ) hh 0).le
  exact h0.trans (le_csSup hf.2 ⟨0, rfl⟩)

private lemma term_le_extGevreyBanachNorm {h τ σ a b : ℝ} (f : ExtGevreyBanach h τ σ a b)
    (n : ℕ) : iteratedDerivSupNorm a b (extendIcc f.1) n /
      (h ^ ((n : ℝ) ^ σ) * extGevreyWeight τ σ n) ≤ extGevreyBanachNorm h τ σ a b f :=
  le_csSup (memExtGevreyBanach_extendIcc f.2).2 ⟨n, rfl⟩

private lemma eq_zero_of_extGevreyBanachNorm_eq_zero {h τ σ a b : ℝ} (hσ : 1 < σ)
    {f : ExtGevreyBanach h τ σ a b} (hf : extGevreyBanachNorm h τ σ a b f = 0) : f = 0 := by
  have hmem := memExtGevreyBanach_extendIcc f.2
  have h0_le := term_le_extGevreyBanachNorm f 0; rw [hf] at h0_le
  have hdenom0 : h ^ (((0 : ℕ) : ℝ) ^ σ) * extGevreyWeight τ σ 0 = 1 := by
    simp [Real.zero_rpow (zero_lt_one.trans hσ).ne']
  rw [hdenom0, div_one, iteratedDerivSupNorm_def, iteratedDerivWithin_zero] at h0_le
  refine restrict_ext fun x ↦ ?_
  have hx_le := abs_le_supNormOnIcc hmem.1.continuousOn x.2; rw [extendIcc_apply] at hx_le
  simp [abs_nonpos_iff.mp (hx_le.trans h0_le)]

private lemma extGevreyBanachNorm_add_le {h τ σ a b : ℝ} (hh : 0 < h) (hab : a < b)
    (f g : ExtGevreyBanach h τ σ a b) : extGevreyBanachNorm h τ σ a b (f + g) ≤
      extGevreyBanachNorm h τ σ a b f + extGevreyBanachNorm h τ σ a b g := by
  have hf := memExtGevreyBanach_extendIcc f.2; have hg := memExtGevreyBanach_extendIcc g.2
  refine csSup_le (Set.range_nonempty _) ?_; rintro _ ⟨n, rfl⟩
  let d : ℝ := h ^ ((n : ℝ) ^ σ) * extGevreyWeight τ σ n
  have hd : 0 < d := weightDenom_pos hh n
  have hcongr1 : Set.EqOn (extendIcc (f + g).1) (extendIcc f.1 + extendIcc g.1) (Set.Icc a b) :=
    fun x hx ↦ by simp [extendIcc_apply _ ⟨x, hx⟩]
  have hcongr2 : Set.EqOn (iteratedDerivWithin n (extendIcc f.1 + extendIcc g.1) (Set.Icc a b))
      (iteratedDerivWithin n (extendIcc f.1) (Set.Icc a b) +
        iteratedDerivWithin n (extendIcc g.1) (Set.Icc a b)) (Set.Icc a b) := fun x hx ↦
    iteratedDerivWithin_add (n := n) hx (uniqueDiffOn_Icc hab)
      ((hf.1.contDiffWithinAt hx).of_le (WithTop.coe_le_coe.mpr le_top))
      ((hg.1.contDiffWithinAt hx).of_le (WithTop.coe_le_coe.mpr le_top))
  have hnum : iteratedDerivSupNorm a b (extendIcc (f + g).1) n ≤
      iteratedDerivSupNorm a b (extendIcc f.1) n + iteratedDerivSupNorm a b (extendIcc g.1) n := by
    rw [iteratedDerivSupNorm_def, supNormOnIcc_congr (iteratedDerivWithin_congr hcongr1),
      supNormOnIcc_congr hcongr2]
    exact supNormOnIcc_add_le hab.le (continuousOn_iteratedDerivWithin_Icc hf.1 n)
      (continuousOn_iteratedDerivWithin_Icc hg.1 n)
  calc iteratedDerivSupNorm a b (extendIcc (f + g).1) n / d
      ≤ (iteratedDerivSupNorm a b (extendIcc f.1) n +
          iteratedDerivSupNorm a b (extendIcc g.1) n) / d := div_le_div_of_nonneg_right hnum hd.le
    _ = iteratedDerivSupNorm a b (extendIcc f.1) n / d +
          iteratedDerivSupNorm a b (extendIcc g.1) n / d := add_div _ _ _
    _ ≤ extGevreyBanachNorm h τ σ a b f + extGevreyBanachNorm h τ σ a b g :=
        add_le_add (term_le_extGevreyBanachNorm f n) (term_le_extGevreyBanachNorm g n)

private lemma extGevreyBanachNorm_smul {h τ σ a b : ℝ} (hh : 0 < h) (hab : a ≤ b)
    (c : ℝ) (f : ExtGevreyBanach h τ σ a b) :
    extGevreyBanachNorm h τ σ a b (c • f) = |c| * extGevreyBanachNorm h τ σ a b f := by
  have hf := memExtGevreyBanach_extendIcc f.2
  have hcongr1 : Set.EqOn (extendIcc (c • f).1) (c • extendIcc f.1) (Set.Icc a b) :=
    fun x hx ↦ by simp [extendIcc_apply _ ⟨x, hx⟩]
  have hterm : ∀ n : ℕ,
      iteratedDerivSupNorm a b (extendIcc (c • f).1) n /
          (h ^ ((n : ℝ) ^ σ) * extGevreyWeight τ σ n) =
        |c| * (iteratedDerivSupNorm a b (extendIcc f.1) n /
          (h ^ ((n : ℝ) ^ σ) * extGevreyWeight τ σ n)) := by
    intro n
    have hcongr2 : Set.EqOn (iteratedDerivWithin n (c • extendIcc f.1) (Set.Icc a b))
        (c • iteratedDerivWithin n (extendIcc f.1) (Set.Icc a b)) (Set.Icc a b) := fun _ _ ↦
      iteratedDerivWithin_const_smul_field c (extendIcc f.1)
    rw [iteratedDerivSupNorm_def, supNormOnIcc_congr (iteratedDerivWithin_congr hcongr1),
      supNormOnIcc_congr hcongr2,
      supNormOnIcc_smul hab c (continuousOn_iteratedDerivWithin_Icc hf.1 n),
      iteratedDerivSupNorm_def, mul_div_assoc]
  refine le_antisymm (csSup_le (Set.range_nonempty _) ?_) ?_
  · rw [Set.forall_mem_range]; intro n
    rw [hterm n]; exact mul_le_mul_of_nonneg_left (term_le_extGevreyBanachNorm f n) (abs_nonneg c)
  · rcases eq_or_ne c 0 with rfl | hc
    · simp [extGevreyBanachNorm_nonneg hh hab]
    · rw [← le_div_iff₀' (abs_pos.mpr hc)]; refine csSup_le (Set.range_nonempty _) ?_
      rw [Set.forall_mem_range]; intro n
      rw [le_div_iff₀' (abs_pos.mpr hc), ← hterm n]
      exact term_le_extGevreyBanachNorm (c • f) n

/-- Normed space core on `ExtGevreyBanach h τ σ a b`. -/
theorem extGevreyBanachNormCore (h τ σ a b : ℝ)
    (hh : 0 < h) (hσ : 1 < σ) (hab : a < b) :
    NormedSpace.Core ℝ (ExtGevreyBanach h τ σ a b) where
  norm_eq_zero_iff f := by
    refine ⟨eq_zero_of_extGevreyBanachNorm_eq_zero hσ, ?_⟩; rintro rfl
    refine le_antisymm (csSup_le (Set.range_nonempty _) ?_)
      (extGevreyBanachNorm_nonneg hh hab.le 0)
    rw [Set.forall_mem_range]; intro n
    have hcongr : Set.EqOn (extendIcc (0 : ExtGevreyBanach h τ σ a b).1) 0 (Set.Icc a b) :=
      fun x hx ↦ by simp [extendIcc_apply _ ⟨x, hx⟩]
    rw [iteratedDerivSupNorm_def, supNormOnIcc_congr (iteratedDerivWithin_congr hcongr),
      iteratedDerivWithin_zero_fun_Icc, supNormOnIcc_zero, zero_div]
  norm_nonneg := extGevreyBanachNorm_nonneg hh hab.le
  norm_smul c f := by
    change extGevreyBanachNorm h τ σ a b (c • f) = |c| * extGevreyBanachNorm h τ σ a b f
    exact extGevreyBanachNorm_smul hh hab.le c f
  norm_triangle := extGevreyBanachNorm_add_le hh hab

noncomputable instance instNormedAddCommGroupExtGevreyBanach (h τ σ a b : ℝ)
    [Fact (0 < h)] [Fact (1 < σ)] [Fact (a < b)] :
    NormedAddCommGroup (ExtGevreyBanach h τ σ a b) :=
  NormedAddCommGroup.ofCore (extGevreyBanachNormCore h τ σ a b Fact.out Fact.out Fact.out)

noncomputable instance instNormedSpaceExtGevreyBanach (h τ σ a b : ℝ)
    [Fact (0 < h)] [Fact (1 < σ)] [Fact (a < b)] :
    NormedSpace ℝ (ExtGevreyBanach h τ σ a b) :=
  NormedSpace.ofCore (extGevreyBanachNormCore h τ σ a b Fact.out Fact.out Fact.out)

/-- Definitional unfolding of the norm on `ExtGevreyBanach`. -/
theorem norm_extGevreyBanach_def {h τ σ a b : ℝ} (f : ExtGevreyBanach h τ σ a b) :
    ‖f‖ = sSup (Set.range fun n : ℕ ↦
      iteratedDerivSupNorm a b (extendIcc f.1) n /
        (h ^ ((n : ℝ) ^ σ) * extGevreyWeight τ σ n)) :=
  rfl

lemma term_le_norm_extGevreyBanach {h τ σ a b : ℝ} (f : ExtGevreyBanach h τ σ a b) (n : ℕ) :
    iteratedDerivSupNorm a b (extendIcc f.1) n /
        (h ^ ((n : ℝ) ^ σ) * extGevreyWeight τ σ n) ≤ ‖f‖ :=
  term_le_extGevreyBanachNorm f n

private lemma contDiffOn_of_uniformCauchySeqOn_iteratedDerivWithin {a b : ℝ} (hab : a < b)
    {f : ℕ → ℝ → ℝ} (hf_cd : ∀ k : ℕ, ContDiffOn ℝ ∞ (f k) (Set.Icc a b))
    (hf_cauchy : ∀ n : ℕ,
      UniformCauchySeqOn (fun k ↦ iteratedDerivWithin n (f k) (Set.Icc a b)) atTop (Set.Icc a b)) :
    ∃ g : ℝ → ℝ, ContDiffOn ℝ ∞ g (Set.Icc a b) ∧
      ∀ n : ℕ, TendstoUniformlyOn (fun k ↦ iteratedDerivWithin n (f k) (Set.Icc a b))
        (iteratedDerivWithin n g (Set.Icc a b)) atTop (Set.Icc a b) := by
  classical
  let g_seq : ℕ → ℝ → ℝ := fun n x ↦
    if hx : x ∈ Set.Icc a b then
      limUnder atTop (fun k ↦ iteratedDerivWithin n (f k) (Set.Icc a b) x)
    else 0
  have hg_tend : ∀ n : ℕ, TendstoUniformlyOn
      (fun k ↦ iteratedDerivWithin n (f k) (Set.Icc a b)) (g_seq n) atTop (Set.Icc a b) := by
    intro n; refine (hf_cauchy n).tendstoUniformlyOn_of_tendsto fun x hx ↦ ?_
    obtain ⟨y, hy⟩ := cauchySeq_tendsto_of_complete ((hf_cauchy n).cauchySeq hx)
    simp only [g_seq, hx, ↓reduceDIte]; rwa [hy.limUnder_eq]
  have hg_cont : ∀ n : ℕ, ContinuousOn (g_seq n) (Set.Icc a b) := fun n ↦
    (hg_tend n).continuousOn (Frequently.of_forall fun k ↦
      continuousOn_iteratedDerivWithin_Icc (hf_cd k) n)
  have hint_eq : ∀ (m : ℕ), ∀ y ∈ Set.Icc a b,
      g_seq m y = g_seq m a + ∫ t in a..y, g_seq (m + 1) t := by
    intro m y hy
    have hftc : ∀ k : ℕ, iteratedDerivWithin m (f k) (Set.Icc a b) y -
          iteratedDerivWithin m (f k) (Set.Icc a b) a =
        ∫ t in a..y, iteratedDerivWithin (m + 1) (f k) (Set.Icc a b) t := by
      intro k
      refine (intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hy.1
        ((continuousOn_iteratedDerivWithin_Icc (hf_cd k) m).mono (Set.Icc_subset_Icc le_rfl hy.2))
        (fun t ht ↦ ?_) ((continuousOn_iteratedDerivWithin_Icc (hf_cd k) (m + 1)).mono
          (Set.uIcc_subset_Icc (left_mem_Icc.mpr hab.le) hy)).intervalIntegrable).symm
      have hd := (((hf_cd k).differentiableOn_iteratedDerivWithin
        (WithTop.coe_lt_coe.mpr (ENat.natCast_lt_top m)) (uniqueDiffOn_Icc hab)) t
        ⟨ht.1.le, (ht.2.trans_le hy.2).le⟩).hasDerivWithinAt
      rw [← iteratedDerivWithin_succ] at hd
      exact hd.hasDerivAt (Icc_mem_nhds ht.1 (ht.2.trans_le hy.2))
    have hl1 : Tendsto (fun k ↦ iteratedDerivWithin m (f k) (Set.Icc a b) y -
          iteratedDerivWithin m (f k) (Set.Icc a b) a) atTop (𝓝 (g_seq m y - g_seq m a)) :=
      ((hg_tend m).tendsto_at hy).sub ((hg_tend m).tendsto_at (left_mem_Icc.mpr hab.le))
    have hl2 : Tendsto (fun k ↦ ∫ t in a..y, iteratedDerivWithin (m + 1) (f k) (Set.Icc a b) t)
        atTop (𝓝 (∫ t in a..y, g_seq (m + 1) t)) :=
      TendstoUniformlyOn.tendsto_intervalIntegral_of_continuousOn
        (Eventually.of_forall fun k ↦ (continuousOn_iteratedDerivWithin_Icc (hf_cd k) (m + 1)).mono
          (Set.uIcc_subset_Icc (left_mem_Icc.mpr hab.le) hy))
        ((hg_tend (m + 1)).mono (Set.uIcc_subset_Icc (left_mem_Icc.mpr hab.le) hy))
    simp_rw [hftc] at hl1; linarith [tendsto_nhds_unique hl1 hl2]
  have hderiv_seq : ∀ (m : ℕ), ∀ x ∈ Set.Icc a b,
      HasDerivWithinAt (g_seq m) (g_seq (m + 1) x) (Set.Icc a b) x := by
    intro m x hx
    let clamp : ℝ → ℝ := fun t ↦ max a (min t b)
    have hclamp_eq : ∀ {t : ℝ}, t ∈ Set.Icc a b → clamp t = t := fun ht ↦ by
      simp [clamp, min_eq_left ht.2, max_eq_right ht.1]
    let G : ℝ → ℝ := fun t ↦ g_seq (m + 1) (clamp t)
    have hG_cont : Continuous G := (hg_cont (m + 1)).comp_continuous
      (continuous_const.max (continuous_id.min continuous_const))
      fun t ↦ ⟨le_max_left _ _, max_le hab.le (min_le_right _ _)⟩
    have hderivG : HasDerivWithinAt (fun y ↦ g_seq m a + ∫ t in a..y, G t)
        (g_seq (m + 1) x) (Set.Icc a b) x := by
      simpa [G, hclamp_eq hx] using ((intervalIntegral.integral_hasDerivAt_right
        (hG_cont.intervalIntegrable a x) (hG_cont.stronglyMeasurableAtFilter _ _)
        hG_cont.continuousAt).const_add (g_seq m a)).hasDerivWithinAt (s := Set.Icc a b)
    have hcongr_int : ∀ z ∈ Set.Icc a b, ∫ t in a..z, G t = ∫ t in a..z, g_seq (m + 1) t :=
      fun z hz ↦ intervalIntegral.integral_congr fun t ht ↦ by
        simp [G, hclamp_eq (Set.uIcc_subset_Icc (left_mem_Icc.mpr hab.le) hz ht)]
    exact hderivG.congr (fun y hy ↦ by rw [hcongr_int y hy, ← hint_eq m y hy])
      (by rw [hcongr_int x hx, ← hint_eq m x hx])
  let g : ℝ → ℝ := g_seq 0
  have hg_eq : ∀ n : ℕ,
      Set.EqOn (iteratedDerivWithin n g (Set.Icc a b)) (g_seq n) (Set.Icc a b) := by
    intro n; induction n with
    | zero => intro x _; rw [iteratedDerivWithin_zero]
    | succ m ih =>
      intro x hx; rw [iteratedDerivWithin_succ]
      exact ((hderiv_seq m x hx).congr (fun y hy ↦ ih hy) (ih hx)).derivWithin
        ((uniqueDiffOn_Icc hab) x hx)
  refine ⟨g, contDiffOn_of_continuousOn_differentiableOn_deriv
    (fun m _ ↦ (hg_cont m).congr (hg_eq m)) fun m _ x hx ↦
      ((hderiv_seq m x hx).congr (fun y hy ↦ hg_eq m hy) (hg_eq m hx)).differentiableWithinAt,
    fun n ↦ (hg_tend n).congr_right (hg_eq n).symm⟩

private lemma iteratedDerivWithin_sub_Icc {a b : ℝ} (hab : a < b) {F G : ℝ → ℝ}
    (hF : ContDiffOn ℝ ∞ F (Set.Icc a b)) (hG : ContDiffOn ℝ ∞ G (Set.Icc a b)) (n : ℕ) :
    Set.EqOn (iteratedDerivWithin n (F - G) (Set.Icc a b))
      (iteratedDerivWithin n F (Set.Icc a b) - iteratedDerivWithin n G (Set.Icc a b))
      (Set.Icc a b) := by
  intro y hy; rw [sub_eq_add_neg]
  have hadd := iteratedDerivWithin_add (n := n) (g := -G) hy (uniqueDiffOn_Icc hab)
    ((hF.contDiffWithinAt hy).of_le (WithTop.coe_le_coe.mpr le_top))
    ((hG.neg.contDiffWithinAt hy).of_le (WithTop.coe_le_coe.mpr le_top))
  have hneg : iteratedDerivWithin n (-G) (Set.Icc a b) y =
      -iteratedDerivWithin n G (Set.Icc a b) y := by simp
  rw [hadd, hneg, Pi.sub_apply]; ring

instance instCompleteSpaceExtGevreyBanach (h τ σ a b : ℝ)
    [Fact (0 < h)] [Fact (1 < σ)] [Fact (a < b)] :
    CompleteSpace (ExtGevreyBanach h τ σ a b) := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
  have hh : 0 < h := Fact.out; have hab : a < b := Fact.out
  let w : ℕ → ℝ := fun n ↦ h ^ ((n : ℝ) ^ σ) * extGevreyWeight τ σ n
  have hw_pos : ∀ n : ℕ, 0 < w n := weightDenom_pos hh
  have hdiff_bound : ∀ k m n : ℕ, ∀ x ∈ Set.Icc a b,
      |iteratedDerivWithin n (extendIcc (u k).1) (Set.Icc a b) x -
        iteratedDerivWithin n (extendIcc (u m).1) (Set.Icc a b) x| ≤ w n * dist (u k) (u m) := by
    intro k m n x hx
    have hfk := memExtGevreyBanach_extendIcc (u k).2
    have hfm := memExtGevreyBanach_extendIcc (u m).2
    have hcongr1 : Set.EqOn (extendIcc (u k - u m).1)
        (extendIcc (u k).1 - extendIcc (u m).1) (Set.Icc a b) :=
      fun y hy ↦ by simp [extendIcc_apply _ ⟨y, hy⟩]
    have hpt : |iteratedDerivWithin n (extendIcc (u k).1) (Set.Icc a b) x -
        iteratedDerivWithin n (extendIcc (u m).1) (Set.Icc a b) x| ≤
        iteratedDerivSupNorm a b (extendIcc (u k - u m).1) n := by
      rw [iteratedDerivSupNorm_def, supNormOnIcc_congr (iteratedDerivWithin_congr hcongr1),
        supNormOnIcc_congr (iteratedDerivWithin_sub_Icc hab hfk.1 hfm.1 n)]
      exact abs_le_supNormOnIcc ((continuousOn_iteratedDerivWithin_Icc hfk.1 n).sub
        (continuousOn_iteratedDerivWithin_Icc hfm.1 n)) hx
    have hnorm_le := term_le_norm_extGevreyBanach (u k - u m) n
    rw [div_le_iff₀ (hw_pos n), mul_comm, ← dist_eq_norm] at hnorm_le; exact hpt.trans hnorm_le
  have hcauchy_deriv : ∀ n : ℕ, UniformCauchySeqOn
      (fun k ↦ iteratedDerivWithin n (extendIcc (u k).1) (Set.Icc a b)) atTop (Set.Icc a b) := by
    intro n; rw [Metric.uniformCauchySeqOn_iff]; intro ε hε
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hu (ε / w n) (div_pos hε (hw_pos n))
    refine ⟨N, fun k hk m hm x hx ↦ ?_⟩; rw [Real.dist_eq]
    exact (hdiff_bound k m n x hx).trans_lt
      ((mul_lt_mul_of_pos_left (hN k hk m hm) (hw_pos n)).trans_eq
        (mul_div_cancel₀ ε (hw_pos n).ne'))
  obtain ⟨g, hg_cd, hg_unif⟩ := contDiffOn_of_uniformCauchySeqOn_iteratedDerivWithin hab
    (fun k ↦ (memExtGevreyBanach_extendIcc (u k).2).1) hcauchy_deriv
  obtain ⟨M, hM⟩ := hu.isBounded_range.exists_norm_le
  have hg_bdd : BddAbove (Set.range fun n : ℕ ↦ iteratedDerivSupNorm a b g n / w n) := by
    refine ⟨max M 0, ?_⟩; rintro _ ⟨n, rfl⟩; rw [div_le_iff₀ (hw_pos n), mul_comm]
    refine supNormOnIcc_le hab.le fun x hx ↦ le_of_tendsto ((hg_unif n).tendsto_at hx).norm
      (Eventually.of_forall fun k ↦ ?_)
    have hfk := memExtGevreyBanach_extendIcc (u k).2
    have hnk := term_le_norm_extGevreyBanach (u k) n; rw [div_le_iff₀ (hw_pos n), mul_comm] at hnk
    exact (abs_le_supNormOnIcc (continuousOn_iteratedDerivWithin_Icc hfk.1 n) hx).trans
      (hnk.trans (mul_le_mul_of_nonneg_left
        ((hM (u k) ⟨k, rfl⟩).trans (le_max_left _ _)) (hw_pos n).le))
  let L : ExtGevreyBanach h τ σ a b := ⟨fun x ↦ g x, ⟨g, fun _ ↦ rfl, ⟨hg_cd, hg_bdd⟩⟩⟩
  refine ⟨L, Metric.tendsto_atTop.mpr fun ε hε ↦ ?_⟩
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hu (ε / 2) (half_pos hε)
  refine ⟨N, fun k hk ↦ ?_⟩
  have hle_half : dist (u k) L ≤ ε / 2 := by
    rw [dist_eq_norm, norm_extGevreyBanach_def]
    refine csSup_le (Set.range_nonempty _) ?_; rintro _ ⟨n, rfl⟩
    rw [div_le_iff₀ (hw_pos n), mul_comm]
    have hcongr : Set.EqOn (extendIcc (u k - L).1) (extendIcc (u k).1 - g) (Set.Icc a b) :=
      fun x hx ↦ by
        rw [Pi.sub_apply, extendIcc_apply _ ⟨x, hx⟩, extendIcc_apply _ ⟨x, hx⟩]; rfl
    have hfk := memExtGevreyBanach_extendIcc (u k).2
    rw [iteratedDerivSupNorm_def, supNormOnIcc_congr (iteratedDerivWithin_congr hcongr),
      supNormOnIcc_congr (iteratedDerivWithin_sub_Icc hab hfk.1 hg_cd n)]
    refine supNormOnIcc_le hab.le fun x hx ↦ le_of_tendsto
      ((tendsto_const_nhds.sub ((hg_unif n).tendsto_at hx)).norm) ?_
    rw [eventually_atTop]
    exact ⟨N, fun m hm ↦ (hdiff_bound k m n x hx).trans
      (mul_le_mul_of_nonneg_left (hN k hk m hm).le (hw_pos n).le)⟩
  linarith

/-! ### Canonical continuous linear inclusion between constructive Banach spaces -/

lemma memExtGevreyBanach_of_lt {h₁ h₂ τ₁ τ₂ σ a b : ℝ} (hh₁ : 0 < h₁) (hh₂ : 0 < h₂)
    (hτ : τ₁ < τ₂) (hσ : 1 < σ) {F : ℝ → ℝ} (hf : MemExtGevreyBanach h₁ τ₁ σ a b F) :
    MemExtGevreyBanach h₂ τ₂ σ a b F := by
  obtain ⟨A, _, hA⟩ := rpow_mul_extGevreyWeight_le_of_lt hh₁ hh₂ hτ hσ
  obtain ⟨M, hM⟩ := hf.2; refine ⟨hf.1, ⟨max M 0 * A, ?_⟩⟩; rintro _ ⟨n, rfl⟩; dsimp only
  let d₁ : ℝ := h₁ ^ ((n : ℝ) ^ σ) * extGevreyWeight τ₁ σ n
  let d₂ : ℝ := h₂ ^ ((n : ℝ) ^ σ) * extGevreyWeight τ₂ σ n
  have hd₁ : 0 < d₁ := weightDenom_pos hh₁ n; have hd₂ : 0 < d₂ := weightDenom_pos hh₂ n
  have hratio : d₁ ≤ A * d₂ := by simpa [d₁, d₂, mul_assoc] using hA n
  rw [← div_mul_div_cancel₀ hd₁.ne']
  exact mul_le_mul ((hM ⟨n, rfl⟩).trans (le_max_left _ _))
    ((div_le_iff₀ hd₂).mpr hratio) (div_nonneg hd₁.le hd₂.le) (le_max_right _ _)

/-- Canonical continuous linear inclusion
`E_{h₁,τ₁,σ}([a,b]) ↪ E_{h₂,τ₂,σ}([a,b])` for `τ₁ < τ₂`, `h₁, h₂ > 0`, `σ > 1`, and `a < b`. -/
@[expose] noncomputable def extGevreyBanachInclusion {h₁ h₂ τ₁ τ₂ σ a b : ℝ}
    [Fact (0 < h₁)] [Fact (0 < h₂)] (hτ : τ₁ < τ₂) [Fact (1 < σ)] [Fact (a < b)] :
    ExtGevreyBanach h₁ τ₁ σ a b →L[ℝ] ExtGevreyBanach h₂ τ₂ σ a b := by
  have hh₁ : 0 < h₁ := Fact.out; have hh₂ : 0 < h₂ := Fact.out; have hσ : 1 < σ := Fact.out
  let A : ℝ := Real.exp ((τ₂ - τ₁) / (σ * Real.exp 1) * (h₁ / h₂) ^ (σ / (τ₂ - τ₁)))
  let lin : ExtGevreyBanach h₁ τ₁ σ a b →ₗ[ℝ] ExtGevreyBanach h₂ τ₂ σ a b :=
    { toFun := fun f ↦
        ⟨f.1, let ⟨F, hF, hf⟩ := f.2; ⟨F, hF, memExtGevreyBanach_of_lt hh₁ hh₂ hτ hσ hf⟩⟩
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ Subtype.ext (funext fun _ ↦ rfl) }
  refine lin.mkContinuous A fun f ↦ csSup_le (Set.range_nonempty _) ?_
  rw [Set.forall_mem_range]; intro n
  let d₁ : ℝ := h₁ ^ ((n : ℝ) ^ σ) * extGevreyWeight τ₁ σ n
  let d₂ : ℝ := h₂ ^ ((n : ℝ) ^ σ) * extGevreyWeight τ₂ σ n
  have hd₁ : 0 < d₁ := weightDenom_pos hh₁ n; have hd₂ : 0 < d₂ := weightDenom_pos hh₂ n
  have hdiv := rpow_div_extGevreyWeight_le (div_pos hh₁ hh₂) (sub_pos.mpr hτ) hσ n
  rw [Real.div_rpow hh₁.le hh₂.le, div_div,
    div_le_iff₀ (mul_pos (Real.rpow_pos_of_pos hh₂ _) (extGevreyWeight_pos _ _ _))] at hdiv
  have hsplit : extGevreyWeight τ₂ σ n =
      extGevreyWeight (τ₂ - τ₁) σ n * extGevreyWeight τ₁ σ n := by
    rw [← extGevreyWeight_add_tau, sub_add_cancel]
  have hratio : d₁ ≤ A * d₂ :=
    (mul_le_mul_of_nonneg_right hdiv (extGevreyWeight_pos _ _ _).le).trans_eq (by
      simp only [d₂, hsplit, A]; ring)
  have heq : iteratedDerivSupNorm a b (extendIcc (lin f).1) n / d₂ =
      (iteratedDerivSupNorm a b (extendIcc f.1) n / d₁) * (d₁ / d₂) := by
    rw [div_mul_div_cancel₀ hd₁.ne']; rfl
  exact heq.le.trans ((mul_le_mul (term_le_norm_extGevreyBanach f n)
    ((div_le_iff₀ hd₂).mpr hratio) (div_nonneg hd₁.le hd₂.le) (norm_nonneg f)).trans_eq
    (mul_comm _ _))

/-- Action of `extGevreyBanachInclusion` on underlying functions. -/
@[simp]
theorem extGevreyBanachInclusion_apply {h₁ h₂ τ₁ τ₂ σ a b : ℝ}
    [Fact (0 < h₁)] [Fact (0 < h₂)] (hτ : τ₁ < τ₂) [Fact (1 < σ)] [Fact (a < b)]
    (f : ExtGevreyBanach h₁ τ₁ σ a b) :
    (extGevreyBanachInclusion (h₂ := h₂) (τ₂ := τ₂) hτ f).1 = f.1 :=
  rfl

private noncomputable def extGevreyBanachInclusionOfLt {h₁ h₂ τ₁ τ₂ σ a b : ℝ}
    (hh₁ : 0 < h₁) (hh₂ : 0 < h₂) (hτ : τ₁ < τ₂) (hσ : 1 < σ) (hab : a < b) :
    @ContinuousLinearMap ℝ ℝ _ _ (RingHom.id ℝ)
      (ExtGevreyBanach h₁ τ₁ σ a b)
      (let _ := @instNormedAddCommGroupExtGevreyBanach h₁ τ₁ σ a b ⟨hh₁⟩ ⟨hσ⟩ ⟨hab⟩
       inferInstance)
      (instAddCommGroupExtGevreyBanach h₁ τ₁ σ a b).toAddCommMonoid
      (ExtGevreyBanach h₂ τ₂ σ a b)
      (let _ := @instNormedAddCommGroupExtGevreyBanach h₂ τ₂ σ a b ⟨hh₂⟩ ⟨hσ⟩ ⟨hab⟩
       inferInstance)
      (instAddCommGroupExtGevreyBanach h₂ τ₂ σ a b).toAddCommMonoid
      (instModuleExtGevreyBanach h₁ τ₁ σ a b) (instModuleExtGevreyBanach h₂ τ₂ σ a b) :=
  @extGevreyBanachInclusion h₁ h₂ τ₁ τ₂ σ a b ⟨hh₁⟩ ⟨hh₂⟩ hτ ⟨hσ⟩ ⟨hab⟩

/-! ### Extended Gevrey spaces of Roumieu and Beurling type and Theorem 2.5 -/

/-- Extended Gevrey Roumieu membership predicate without supergeometric scaling factor
(`E_{\{σ\}}([a,b])`). -/
@[expose] def MemExtGevreyRoumieu (σ a b : ℝ) (f : ℝ → ℝ) : Prop :=
  ContDiffOn ℝ ∞ f (Set.Icc a b) ∧
    ∃ τ > (0 : ℝ), ∃ C > (0 : ℝ), ∀ n : ℕ,
      iteratedDerivSupNorm a b f n ≤ C * extGevreyWeight τ σ n

/-- Definitional unfolding of `MemExtGevreyRoumieu`. -/
theorem memExtGevreyRoumieu_def (σ a b : ℝ) (f : ℝ → ℝ) :
    MemExtGevreyRoumieu σ a b f = (ContDiffOn ℝ ∞ f (Set.Icc a b) ∧
      ∃ τ > (0 : ℝ), ∃ C > (0 : ℝ), ∀ n : ℕ,
        iteratedDerivSupNorm a b f n ≤ C * extGevreyWeight τ σ n) := rfl

/-- Extended Gevrey Beurling membership predicate without supergeometric scaling factor
(`E_{(σ)}([a,b])`). -/
@[expose] def MemExtGevreyBeurling (σ a b : ℝ) (f : ℝ → ℝ) : Prop :=
  ContDiffOn ℝ ∞ f (Set.Icc a b) ∧
    ∀ τ > (0 : ℝ), ∃ C > (0 : ℝ), ∀ n : ℕ,
      iteratedDerivSupNorm a b f n ≤ C * extGevreyWeight τ σ n

/-- Definitional unfolding of `MemExtGevreyBeurling`. -/
theorem memExtGevreyBeurling_def (σ a b : ℝ) (f : ℝ → ℝ) :
    MemExtGevreyBeurling σ a b f = (ContDiffOn ℝ ∞ f (Set.Icc a b) ∧
      ∀ τ > (0 : ℝ), ∃ C > (0 : ℝ), ∀ n : ℕ,
        iteratedDerivSupNorm a b f n ≤ C * extGevreyWeight τ σ n) := rfl

/-- Extended Gevrey Roumieu membership predicate with supergeometric factor `h ^ (n ^ σ)`
(`\mathscr{E}_{\{σ\}}([a,b])`). -/
@[expose] def MemExtGevreyWithFactorRoumieu (σ a b : ℝ) (f : ℝ → ℝ) : Prop :=
  ContDiffOn ℝ ∞ f (Set.Icc a b) ∧
    ∃ τ > (0 : ℝ), ∃ h > (0 : ℝ), ∃ C > (0 : ℝ), ∀ n : ℕ,
      iteratedDerivSupNorm a b f n ≤ C * (h ^ ((n : ℝ) ^ σ) * extGevreyWeight τ σ n)

/-- Definitional unfolding of `MemExtGevreyWithFactorRoumieu`. -/
theorem memExtGevreyWithFactorRoumieu_def (σ a b : ℝ) (f : ℝ → ℝ) :
    MemExtGevreyWithFactorRoumieu σ a b f = (ContDiffOn ℝ ∞ f (Set.Icc a b) ∧
      ∃ τ > (0 : ℝ), ∃ h > (0 : ℝ), ∃ C > (0 : ℝ), ∀ n : ℕ,
        iteratedDerivSupNorm a b f n ≤ C * (h ^ ((n : ℝ) ^ σ) * extGevreyWeight τ σ n)) := rfl

/-- Extended Gevrey Beurling membership predicate with supergeometric factor `h ^ (n ^ σ)`
(`\mathscr{E}_{(σ)}([a,b])`). -/
@[expose] def MemExtGevreyWithFactorBeurling (σ a b : ℝ) (f : ℝ → ℝ) : Prop :=
  ContDiffOn ℝ ∞ f (Set.Icc a b) ∧
    ∀ τ > (0 : ℝ), ∀ h > (0 : ℝ), ∃ C > (0 : ℝ), ∀ n : ℕ,
      iteratedDerivSupNorm a b f n ≤ C * (h ^ ((n : ℝ) ^ σ) * extGevreyWeight τ σ n)

/-- Definitional unfolding of `MemExtGevreyWithFactorBeurling`. -/
theorem memExtGevreyWithFactorBeurling_def (σ a b : ℝ) (f : ℝ → ℝ) :
    MemExtGevreyWithFactorBeurling σ a b f = (ContDiffOn ℝ ∞ f (Set.Icc a b) ∧
      ∀ τ > (0 : ℝ), ∀ h > (0 : ℝ), ∃ C > (0 : ℝ), ∀ n : ℕ,
        iteratedDerivSupNorm a b f n ≤ C * (h ^ ((n : ℝ) ^ σ) * extGevreyWeight τ σ n)) := rfl

/-- Set-level equivalence in the Roumieu case: `E_{\{σ\}}([a,b]) = \mathscr{E}_{\{σ\}}([a,b])`. -/
theorem memExtGevreyRoumieu_iff_withFactor {σ a b : ℝ} (hσ : 1 < σ) {f : ℝ → ℝ} :
    MemExtGevreyRoumieu σ a b f ↔ MemExtGevreyWithFactorRoumieu σ a b f := by
  constructor
  · rintro ⟨hcd, τ, hτ, C, hC, hb⟩
    exact ⟨hcd, τ, hτ, 1, zero_lt_one, C, hC, fun n ↦ by simpa using hb n⟩
  · rintro ⟨hcd, τ, hτ, h, hh, C, hC, hb⟩
    refine ⟨hcd, 2 * τ, mul_pos two_pos hτ, C * extGevreyAbsorbConst h (2 * τ) σ,
      mul_pos hC (extGevreyAbsorbConst_pos h (2 * τ) σ), fun n ↦ ?_⟩
    have habs := rpow_mul_extGevreyWeight_half_le hh (mul_pos two_pos hτ) hσ n
    rw [mul_div_cancel_left₀ τ two_ne_zero] at habs
    exact (hb n).trans ((mul_le_mul_of_nonneg_left habs hC.le).trans_eq (by ring))

/-- Set-level equivalence in the Beurling case: `E_{(σ)}([a,b]) = \mathscr{E}_{(σ)}([a,b])`. -/
theorem memExtGevreyBeurling_iff_withFactor {σ a b : ℝ} (hσ : 1 < σ) {f : ℝ → ℝ} :
    MemExtGevreyBeurling σ a b f ↔ MemExtGevreyWithFactorBeurling σ a b f := by
  constructor
  · rintro ⟨hcd, hb⟩; refine ⟨hcd, fun τ hτ h hh ↦ ?_⟩
    obtain ⟨C₀, hC₀, hb₀⟩ := hb (τ / 2) (half_pos hτ)
    refine ⟨C₀ * extGevreyAbsorbConst h⁻¹ τ σ, mul_pos hC₀ (extGevreyAbsorbConst_pos h⁻¹ τ σ),
      fun n ↦ ?_⟩
    have habs := rpow_mul_extGevreyWeight_half_le (inv_pos.mpr hh) hτ hσ n
    rw [Real.inv_rpow hh.le, inv_mul_eq_div, div_le_iff₀ (Real.rpow_pos_of_pos hh _)] at habs
    exact (hb₀ n).trans ((mul_le_mul_of_nonneg_left habs hC₀.le).trans_eq (by ring))
  · rintro ⟨hcd, hb⟩; refine ⟨hcd, fun τ hτ ↦ ?_⟩
    obtain ⟨C, hC, h⟩ := hb τ hτ 1 zero_lt_one; exact ⟨C, hC, fun n ↦ by simpa using h n⟩

/-- Remark 2.6: in the Beurling space with supergeometric factor `\mathscr{E}_{(σ)}([a,b])`,
the universal quantifier `∀ h > 0` may be equivalently replaced by `∃ h > 0`. -/
theorem memExtGevreyWithFactorBeurling_iff_exists_h {σ a b : ℝ} (hσ : 1 < σ) {f : ℝ → ℝ} :
    MemExtGevreyWithFactorBeurling σ a b f ↔
      ContDiffOn ℝ ∞ f (Set.Icc a b) ∧
        ∀ τ > (0 : ℝ), ∃ h > (0 : ℝ), ∃ C > (0 : ℝ), ∀ n : ℕ,
          iteratedDerivSupNorm a b f n ≤ C * (h ^ ((n : ℝ) ^ σ) * extGevreyWeight τ σ n) := by
  constructor
  · rintro ⟨hcd, hb⟩; exact ⟨hcd, fun τ hτ ↦ ⟨1, zero_lt_one, hb τ hτ 1 zero_lt_one⟩⟩
  · rintro ⟨hcd, hb⟩; refine ⟨hcd, fun τ hτ h hh ↦ ?_⟩
    obtain ⟨h₀, hh₀, C₀, hC₀, hb₀⟩ := hb (τ / 2) (half_pos hτ)
    refine ⟨C₀ * extGevreyAbsorbConst (h₀ / h) τ σ,
      mul_pos hC₀ (extGevreyAbsorbConst_pos (h₀ / h) τ σ), fun n ↦ ?_⟩
    have habs := rpow_mul_extGevreyWeight_half_le (div_pos hh₀ hh) hτ hσ n
    rw [Real.div_rpow hh₀.le hh.le, div_mul_eq_mul_div,
      div_le_iff₀ (Real.rpow_pos_of_pos hh _)] at habs
    exact (hb₀ n).trans ((mul_le_mul_of_nonneg_left habs hC₀.le).trans_eq (by ring))

private lemma memExtGevreyBanach_iff_exists_bound {h τ σ a b : ℝ} (hh : 0 < h) {F : ℝ → ℝ} :
    MemExtGevreyBanach h τ σ a b F ↔
      ContDiffOn ℝ ∞ F (Set.Icc a b) ∧ ∃ C > (0 : ℝ), ∀ n : ℕ,
        iteratedDerivSupNorm a b F n ≤ C * (h ^ ((n : ℝ) ^ σ) * extGevreyWeight τ σ n) :=
  and_congr_right fun _ ↦ ⟨fun ⟨M, hM⟩ ↦ ⟨max M 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _),
    fun n ↦ (div_le_iff₀ (weightDenom_pos hh n)).mp ((hM ⟨n, rfl⟩).trans (le_max_left _ _))⟩,
    fun ⟨C, _, hb⟩ ↦ ⟨C, by rintro _ ⟨n, rfl⟩; rw [div_le_iff₀ (weightDenom_pos hh n)]; exact hb n⟩⟩

private lemma memExtGevreyRoumieu_iff_exists_banach {σ a b : ℝ} {F : ℝ → ℝ} :
    MemExtGevreyRoumieu σ a b F ↔ ∃ τ > (0 : ℝ), MemExtGevreyBanach 1 τ σ a b F := by
  simp only [memExtGevreyRoumieu_def, memExtGevreyBanach_iff_exists_bound zero_lt_one,
    Real.one_rpow, one_mul]
  exact ⟨fun ⟨hcd, τ, hτ, C, hC, hb⟩ ↦ ⟨τ, hτ, hcd, C, hC, hb⟩,
    fun ⟨τ, hτ, hcd, C, hC, hb⟩ ↦ ⟨hcd, τ, hτ, C, hC, hb⟩⟩

private lemma memExtGevreyBeurling_iff_forall_banach {σ a b : ℝ} {F : ℝ → ℝ} :
    MemExtGevreyBeurling σ a b F ↔
      ContDiffOn ℝ ∞ F (Set.Icc a b) ∧ ∀ τ > (0 : ℝ), MemExtGevreyBanach 1 τ σ a b F := by
  simp only [memExtGevreyBeurling_def, memExtGevreyBanach_iff_exists_bound zero_lt_one,
    Real.one_rpow, one_mul]
  exact ⟨fun ⟨hcd, hb⟩ ↦ ⟨hcd, fun τ hτ ↦ ⟨hcd, hb τ hτ⟩⟩,
    fun ⟨hcd, hb⟩ ↦ ⟨hcd, fun τ hτ ↦ (hb τ hτ).2⟩⟩

private lemma memExtGevreyWithFactorRoumieu_iff_exists_banach {σ a b : ℝ} {F : ℝ → ℝ} :
    MemExtGevreyWithFactorRoumieu σ a b F ↔
      ∃ τ > (0 : ℝ), ∃ h > (0 : ℝ), MemExtGevreyBanach h τ σ a b F :=
  ⟨fun ⟨hcd, τ, hτ, h, hh, C, hC, hb⟩ ↦ ⟨τ, hτ, h, hh,
      (memExtGevreyBanach_iff_exists_bound hh).mpr ⟨hcd, C, hC, hb⟩⟩,
    fun ⟨τ, hτ, h, hh, hm⟩ ↦ let ⟨hcd, C, hC, hb⟩ := (memExtGevreyBanach_iff_exists_bound hh).mp hm
      ⟨hcd, τ, hτ, h, hh, C, hC, hb⟩⟩

private lemma memExtGevreyWithFactorBeurling_iff_forall_banach {σ a b : ℝ} {F : ℝ → ℝ} :
    MemExtGevreyWithFactorBeurling σ a b F ↔ ContDiffOn ℝ ∞ F (Set.Icc a b) ∧
      ∀ τ > (0 : ℝ), ∀ h > (0 : ℝ), MemExtGevreyBanach h τ σ a b F :=
  ⟨fun ⟨hcd, hb⟩ ↦ ⟨hcd, fun τ hτ h hh ↦
      (memExtGevreyBanach_iff_exists_bound hh).mpr ⟨hcd, hb τ hτ h hh⟩⟩,
    fun ⟨hcd, hb⟩ ↦ ⟨hcd, fun τ hτ h hh ↦
      ((memExtGevreyBanach_iff_exists_bound hh).mp (hb τ hτ h hh)).2⟩⟩

/-- Extended Gevrey space of Roumieu type `E_{\{σ\}}([a,b])`. -/
@[expose] def ExtGevreyRoumieu (σ a b : ℝ) : Type :=
  { f : Set.Icc a b → ℝ // restrictPred a b (MemExtGevreyRoumieu σ a b) f }

/-- Extended Gevrey space of Beurling type `E_{(σ)}([a,b])`. -/
@[expose] def ExtGevreyBeurling (σ a b : ℝ) : Type :=
  { f : Set.Icc a b → ℝ // restrictPred a b (MemExtGevreyBeurling σ a b) f }

/-- Extended Gevrey space of Roumieu type with supergeometric factor
`\mathscr{E}_{\{σ\}}([a,b])`. -/
@[expose] def ExtGevreyWithFactorRoumieu (σ a b : ℝ) : Type :=
  { f : Set.Icc a b → ℝ // restrictPred a b (MemExtGevreyWithFactorRoumieu σ a b) f }

/-- Extended Gevrey space of Beurling type with supergeometric factor
`\mathscr{E}_{(σ)}([a,b])`. -/
@[expose] def ExtGevreyWithFactorBeurling (σ a b : ℝ) : Type :=
  { f : Set.Icc a b → ℝ // restrictPred a b (MemExtGevreyWithFactorBeurling σ a b) f }

/-- Countable union representation `E_{\{σ\}}([a,b]) = ⋃_{n ∈ ℕ} E_{1, n+1, σ}([a,b])`. -/
theorem range_val_extGevreyRoumieu_eq_iUnion_nat {σ a b : ℝ} (hσ : 1 < σ) :
    Set.range (Subtype.val : ExtGevreyRoumieu σ a b → Set.Icc a b → ℝ) =
      ⋃ n : ℕ, Set.range
        (Subtype.val : ExtGevreyBanach 1 ((n : ℝ) + 1) σ a b → Set.Icc a b → ℝ) := by
  ext f; simp only [Set.mem_range, Subtype.exists, exists_prop, exists_eq_right, Set.mem_iUnion]
  refine ⟨fun ⟨F, hF, hm⟩ ↦ ?_, fun ⟨n, F, hF, hb⟩ ↦
    ⟨F, hF, memExtGevreyRoumieu_iff_exists_banach.mpr ⟨(n : ℝ) + 1, by positivity, hb⟩⟩⟩
  obtain ⟨τ, _, hb⟩ := memExtGevreyRoumieu_iff_exists_banach.mp hm
  obtain ⟨n, hn⟩ := exists_nat_gt τ
  exact ⟨n, F, hF, memExtGevreyBanach_of_lt zero_lt_one zero_lt_one (by linarith) hσ hb⟩

/-- Countable intersection representation
`E_{(σ)}([a,b]) = ⋂_{n ∈ ℕ} E_{1, 1/(n+1), σ}([a,b])`. -/
theorem range_val_extGevreyBeurling_eq_iInter_nat {σ a b : ℝ} (hσ : 1 < σ) :
    Set.range (Subtype.val : ExtGevreyBeurling σ a b → Set.Icc a b → ℝ) =
      ⋂ n : ℕ, Set.range
        (Subtype.val : ExtGevreyBanach 1 (1 / ((n : ℝ) + 1)) σ a b → Set.Icc a b → ℝ) := by
  ext f; simp only [Set.mem_range, Subtype.exists, exists_prop, exists_eq_right, Set.mem_iInter]
  refine ⟨fun ⟨F, hF, hm⟩ n ↦ ⟨F, hF,
      (memExtGevreyBeurling_iff_forall_banach.mp hm).2 (1 / ((n : ℝ) + 1)) (by positivity)⟩,
    fun hall ↦ ?_⟩
  obtain ⟨F₀, hF₀, hb₀⟩ := hall 0
  refine ⟨F₀, hF₀, memExtGevreyBeurling_iff_forall_banach.mpr ⟨hb₀.1, fun τ hτ ↦ ?_⟩⟩
  obtain ⟨n, hn⟩ := exists_nat_gt τ⁻¹
  have hlt : 1 / ((n : ℝ) + 1) < τ := by
    rw [one_div]; exact (inv_lt_comm₀ hτ (by positivity)).mp (by linarith)
  obtain ⟨Fn, hFn, hbn⟩ := hall n
  exact (memExtGevreyBanach_congr fun x hx ↦ by rw [hFn ⟨x, hx⟩, hF₀ ⟨x, hx⟩]).mp
    (memExtGevreyBanach_of_lt zero_lt_one zero_lt_one hlt hσ hbn)

lemma memExtGevreyRoumieu_zero (σ a b : ℝ) : MemExtGevreyRoumieu σ a b 0 :=
  memExtGevreyRoumieu_iff_exists_banach.mpr ⟨1, zero_lt_one, memExtGevreyBanach_zero 1 1 σ a b⟩

lemma memExtGevreyRoumieu_add {σ a b : ℝ} {F₁ F₂ : ℝ → ℝ}
    (hf₁ : MemExtGevreyRoumieu σ a b F₁) (hf₂ : MemExtGevreyRoumieu σ a b F₂) :
    MemExtGevreyRoumieu σ a b (F₁ + F₂) := by
  obtain ⟨hcd₁, τ₁, hτ₁, C₁, hC₁, hb₁⟩ := hf₁; obtain ⟨hcd₂, τ₂, hτ₂, C₂, hC₂, hb₂⟩ := hf₂
  let τ : ℝ := max τ₁ τ₂
  have h1 : MemExtGevreyBanach 1 τ σ a b F₁ :=
    (memExtGevreyBanach_iff_exists_bound zero_lt_one).mpr ⟨hcd₁, C₁, hC₁, fun n ↦ by
      simpa using (hb₁ n).trans
        (mul_le_mul_of_nonneg_left (extGevreyWeight_mono_tau (le_max_left τ₁ τ₂) n) hC₁.le)⟩
  have h2 : MemExtGevreyBanach 1 τ σ a b F₂ :=
    (memExtGevreyBanach_iff_exists_bound zero_lt_one).mpr ⟨hcd₂, C₂, hC₂, fun n ↦ by
      simpa using (hb₂ n).trans
        (mul_le_mul_of_nonneg_left (extGevreyWeight_mono_tau (le_max_right τ₁ τ₂) n) hC₂.le)⟩
  exact memExtGevreyRoumieu_iff_exists_banach.mpr
    ⟨τ, lt_of_lt_of_le hτ₁ (le_max_left _ _), memExtGevreyBanach_add h1 h2⟩

lemma memExtGevreyRoumieu_smul {σ a b : ℝ} (c : ℝ) {F : ℝ → ℝ}
    (hf : MemExtGevreyRoumieu σ a b F) : MemExtGevreyRoumieu σ a b (c • F) :=
  let ⟨τ, hτ, h1⟩ := memExtGevreyRoumieu_iff_exists_banach.mp hf
  memExtGevreyRoumieu_iff_exists_banach.mpr ⟨τ, hτ, memExtGevreyBanach_smul c h1⟩

lemma memExtGevreyBeurling_zero (σ a b : ℝ) : MemExtGevreyBeurling σ a b 0 :=
  memExtGevreyBeurling_iff_forall_banach.mpr ⟨contDiffOn_const,
    fun τ _ ↦ memExtGevreyBanach_zero 1 τ σ a b⟩

lemma memExtGevreyBeurling_add {σ a b : ℝ} {F₁ F₂ : ℝ → ℝ}
    (hf₁ : MemExtGevreyBeurling σ a b F₁) (hf₂ : MemExtGevreyBeurling σ a b F₂) :
    MemExtGevreyBeurling σ a b (F₁ + F₂) :=
  memExtGevreyBeurling_iff_forall_banach.mpr ⟨hf₁.1.add hf₂.1, fun τ hτ ↦
    memExtGevreyBanach_add ((memExtGevreyBeurling_iff_forall_banach.mp hf₁).2 τ hτ)
      ((memExtGevreyBeurling_iff_forall_banach.mp hf₂).2 τ hτ)⟩

lemma memExtGevreyBeurling_smul {σ a b : ℝ} (c : ℝ) {F : ℝ → ℝ}
    (hf : MemExtGevreyBeurling σ a b F) : MemExtGevreyBeurling σ a b (c • F) :=
  memExtGevreyBeurling_iff_forall_banach.mpr ⟨hf.1.const_smul c, fun τ hτ ↦
    memExtGevreyBanach_smul c ((memExtGevreyBeurling_iff_forall_banach.mp hf).2 τ hτ)⟩

instance instAddCommGroupExtGevreyRoumieu (σ a b : ℝ) : AddCommGroup (ExtGevreyRoumieu σ a b) :=
  restrictAddCommGroup a b _ (memExtGevreyRoumieu_zero σ a b)
    memExtGevreyRoumieu_add memExtGevreyRoumieu_smul

instance instModuleExtGevreyRoumieu (σ a b : ℝ) : Module ℝ (ExtGevreyRoumieu σ a b) :=
  restrictModule a b _ (memExtGevreyRoumieu_zero σ a b)
    memExtGevreyRoumieu_add memExtGevreyRoumieu_smul

instance instAddCommGroupExtGevreyBeurling (σ a b : ℝ) : AddCommGroup (ExtGevreyBeurling σ a b) :=
  restrictAddCommGroup a b _ (memExtGevreyBeurling_zero σ a b)
    memExtGevreyBeurling_add memExtGevreyBeurling_smul

instance instModuleExtGevreyBeurling (σ a b : ℝ) : Module ℝ (ExtGevreyBeurling σ a b) :=
  restrictModule a b _ (memExtGevreyBeurling_zero σ a b)
    memExtGevreyBeurling_add memExtGevreyBeurling_smul

instance instAddCommGroupExtGevreyWithFactorRoumieu (σ a b : ℝ) [Fact (1 < σ)] :
    AddCommGroup (ExtGevreyWithFactorRoumieu σ a b) :=
  restrictAddCommGroup a b _
    ((memExtGevreyRoumieu_iff_withFactor Fact.out).mp (memExtGevreyRoumieu_zero σ a b))
    (fun hf₁ hf₂ ↦ (memExtGevreyRoumieu_iff_withFactor Fact.out).mp (memExtGevreyRoumieu_add
      ((memExtGevreyRoumieu_iff_withFactor Fact.out).mpr hf₁)
      ((memExtGevreyRoumieu_iff_withFactor Fact.out).mpr hf₂)))
    (fun c _ hf ↦ (memExtGevreyRoumieu_iff_withFactor Fact.out).mp
      (memExtGevreyRoumieu_smul c ((memExtGevreyRoumieu_iff_withFactor Fact.out).mpr hf)))

instance instModuleExtGevreyWithFactorRoumieu (σ a b : ℝ) [Fact (1 < σ)] :
    Module ℝ (ExtGevreyWithFactorRoumieu σ a b) :=
  restrictModule a b _
    ((memExtGevreyRoumieu_iff_withFactor Fact.out).mp (memExtGevreyRoumieu_zero σ a b))
    (fun hf₁ hf₂ ↦ (memExtGevreyRoumieu_iff_withFactor Fact.out).mp (memExtGevreyRoumieu_add
      ((memExtGevreyRoumieu_iff_withFactor Fact.out).mpr hf₁)
      ((memExtGevreyRoumieu_iff_withFactor Fact.out).mpr hf₂)))
    (fun c _ hf ↦ (memExtGevreyRoumieu_iff_withFactor Fact.out).mp
      (memExtGevreyRoumieu_smul c ((memExtGevreyRoumieu_iff_withFactor Fact.out).mpr hf)))

instance instAddCommGroupExtGevreyWithFactorBeurling (σ a b : ℝ) [Fact (1 < σ)] :
    AddCommGroup (ExtGevreyWithFactorBeurling σ a b) :=
  restrictAddCommGroup a b _
    ((memExtGevreyBeurling_iff_withFactor Fact.out).mp (memExtGevreyBeurling_zero σ a b))
    (fun hf₁ hf₂ ↦ (memExtGevreyBeurling_iff_withFactor Fact.out).mp (memExtGevreyBeurling_add
      ((memExtGevreyBeurling_iff_withFactor Fact.out).mpr hf₁)
      ((memExtGevreyBeurling_iff_withFactor Fact.out).mpr hf₂)))
    (fun c _ hf ↦ (memExtGevreyBeurling_iff_withFactor Fact.out).mp
      (memExtGevreyBeurling_smul c ((memExtGevreyBeurling_iff_withFactor Fact.out).mpr hf)))

instance instModuleExtGevreyWithFactorBeurling (σ a b : ℝ) [Fact (1 < σ)] :
    Module ℝ (ExtGevreyWithFactorBeurling σ a b) :=
  restrictModule a b _
    ((memExtGevreyBeurling_iff_withFactor Fact.out).mp (memExtGevreyBeurling_zero σ a b))
    (fun hf₁ hf₂ ↦ (memExtGevreyBeurling_iff_withFactor Fact.out).mp (memExtGevreyBeurling_add
      ((memExtGevreyBeurling_iff_withFactor Fact.out).mpr hf₁)
      ((memExtGevreyBeurling_iff_withFactor Fact.out).mpr hf₂)))
    (fun c _ hf ↦ (memExtGevreyBeurling_iff_withFactor Fact.out).mp
      (memExtGevreyBeurling_smul c ((memExtGevreyBeurling_iff_withFactor Fact.out).mpr hf)))

/-- Canonical inclusion of `E_{1, τ, σ}([a, b])` into `E_{\{σ\}}([a, b])`. -/
def roumieuBanachIncl (σ a b : ℝ) (τ : { τ : ℝ // 0 < τ }) :
    ExtGevreyBanach 1 τ.1 σ a b →ₗ[ℝ] ExtGevreyRoumieu σ a b where
  toFun f := ⟨f.1, let ⟨F, hF, hf⟩ := f.2
    ⟨F, hF, memExtGevreyRoumieu_iff_exists_banach.mpr ⟨τ.1, τ.2, hf⟩⟩⟩
  map_add' _ _ := rfl; map_smul' _ _ := Subtype.ext (funext fun _ ↦ rfl)

/-- Canonical inclusion of `E_{h, τ, σ}([a, b])` into `\mathscr{E}_{\{σ\}}([a, b])`. -/
def withFactorRoumieuBanachIncl (σ a b : ℝ) [Fact (1 < σ)]
    (p : { τ : ℝ // 0 < τ } × { h : ℝ // 0 < h }) :
    ExtGevreyBanach p.2.1 p.1.1 σ a b →ₗ[ℝ] ExtGevreyWithFactorRoumieu σ a b where
  toFun f := ⟨f.1, let ⟨F, hF, hf⟩ := f.2
    ⟨F, hF, memExtGevreyWithFactorRoumieu_iff_exists_banach.mpr ⟨p.1.1, p.1.2, p.2.1, p.2.2, hf⟩⟩⟩
  map_add' _ _ := rfl; map_smul' _ _ := Subtype.ext (funext fun _ ↦ rfl)

/-- Canonical restriction of `E_{(σ)}([a, b])` into `E_{1, τ, σ}([a, b])`. -/
def beurlingBanachProj (σ a b : ℝ) (τ : { τ : ℝ // 0 < τ }) :
    ExtGevreyBeurling σ a b →ₗ[ℝ] ExtGevreyBanach 1 τ.1 σ a b where
  toFun f := ⟨f.1, let ⟨F, hF, hf⟩ := f.2
    ⟨F, hF, (memExtGevreyBeurling_iff_forall_banach.mp hf).2 τ.1 τ.2⟩⟩
  map_add' _ _ := rfl; map_smul' _ _ := Subtype.ext (funext fun _ ↦ rfl)

/-- Canonical restriction of `\mathscr{E}_{(σ)}([a, b])` into `E_{h, τ, σ}([a, b])`. -/
def withFactorBeurlingBanachProj (σ a b : ℝ) [Fact (1 < σ)]
    (p : { τ : ℝ // 0 < τ } × { h : ℝ // 0 < h }) :
    ExtGevreyWithFactorBeurling σ a b →ₗ[ℝ] ExtGevreyBanach p.2.1 p.1.1 σ a b where
  toFun f := ⟨f.1, let ⟨F, hF, hf⟩ := f.2
    ⟨F, hF, (memExtGevreyWithFactorBeurling_iff_forall_banach.mp hf).2 p.1.1 p.1.2 p.2.1 p.2.2⟩⟩
  map_add' _ _ := rfl; map_smul' _ _ := Subtype.ext (funext fun _ ↦ rfl)

/-- Norm-induced topology on `ExtGevreyBanach h τ σ a b` for positive parameters. -/
@[expose, instance_reducible] noncomputable def banachTopSpace (h τ σ a b : ℝ)
    (hh : 0 < h) (hσ : 1 < σ) (hab : a < b) :
    TopologicalSpace (ExtGevreyBanach h τ σ a b) :=
  let _ := @instNormedAddCommGroupExtGevreyBanach h τ σ a b ⟨hh⟩ ⟨hσ⟩ ⟨hab⟩; inferInstance

/-- Norm-induced topology on `ExtGevreyBanach 1 τ.1 σ a b`. -/
@[expose, instance_reducible] noncomputable def banachTop1 (σ a b : ℝ)
    [Fact (1 < σ)] [Fact (a < b)] (τ : { τ : ℝ // 0 < τ }) :
    TopologicalSpace (ExtGevreyBanach 1 τ.1 σ a b) :=
  banachTopSpace 1 τ.1 σ a b zero_lt_one Fact.out Fact.out

/-- Norm-induced topology on `ExtGevreyBanach p.2.1 p.1.1 σ a b`. -/
@[expose, instance_reducible] noncomputable def banachTop2 (σ a b : ℝ)
    [Fact (1 < σ)] [Fact (a < b)] (p : { τ : ℝ // 0 < τ } × { h : ℝ // 0 < h }) :
    TopologicalSpace (ExtGevreyBanach p.2.1 p.1.1 σ a b) :=
  banachTopSpace p.2.1 p.1.1 σ a b p.2.2 Fact.out Fact.out

private lemma banachTVS (h τ σ a b : ℝ) (hh : 0 < h) (hσ : 1 < σ) (hab : a < b) :
    let _ := banachTopSpace h τ σ a b hh hσ hab
    IsTopologicalAddGroup (ExtGevreyBanach h τ σ a b) ∧
      ContinuousSMul ℝ (ExtGevreyBanach h τ σ a b) ∧
      LocallyConvexSpace ℝ (ExtGevreyBanach h τ σ a b) :=
  let _ := @instNormedAddCommGroupExtGevreyBanach h τ σ a b ⟨hh⟩ ⟨hσ⟩ ⟨hab⟩
  let _ := @instNormedSpaceExtGevreyBanach h τ σ a b ⟨hh⟩ ⟨hσ⟩ ⟨hab⟩
  ⟨inferInstance, inferInstance, inferInstance⟩

private lemma finalLCV_tvs1 (σ a b : ℝ) [Fact (1 < σ)] [Fact (a < b)]
    {F : Type*} [AddCommGroup F] [Module ℝ F]
    (f : ∀ τ : { τ : ℝ // 0 < τ }, ExtGevreyBanach 1 τ.1 σ a b →ₗ[ℝ] F) :
    let _ := let _ := banachTop1 σ a b; TauCeti.finalLocallyConvexTopology f
    IsTopologicalAddGroup F ∧ ContinuousSMul ℝ F ∧ LocallyConvexSpace ℝ F :=
  let _ := banachTop1 σ a b
  have htvs := fun τ : { τ : ℝ // 0 < τ } ↦ banachTVS 1 τ.1 σ a b zero_lt_one Fact.out Fact.out
  have _ := fun τ ↦ (htvs τ).1; have _ := fun τ ↦ (htvs τ).2.1; have _ := fun τ ↦ (htvs τ).2.2
  let _ := TauCeti.finalLocallyConvexTopology f; ⟨inferInstance, inferInstance, inferInstance⟩

private lemma finalLCV_tvs2 (σ a b : ℝ) [Fact (1 < σ)] [Fact (a < b)]
    {F : Type*} [AddCommGroup F] [Module ℝ F]
    (f : ∀ p : { τ : ℝ // 0 < τ } × { h : ℝ // 0 < h }, ExtGevreyBanach p.2.1 p.1.1 σ a b →ₗ[ℝ] F) :
    let _ := let _ := banachTop2 σ a b; TauCeti.finalLocallyConvexTopology f
    IsTopologicalAddGroup F ∧ ContinuousSMul ℝ F ∧ LocallyConvexSpace ℝ F :=
  let _ := banachTop2 σ a b
  have htvs := fun p : { τ : ℝ // 0 < τ } × { h : ℝ // 0 < h } ↦
    banachTVS p.2.1 p.1.1 σ a b p.2.2 Fact.out Fact.out
  have _ := fun p ↦ (htvs p).1; have _ := fun p ↦ (htvs p).2.1; have _ := fun p ↦ (htvs p).2.2
  let _ := TauCeti.finalLocallyConvexTopology f; ⟨inferInstance, inferInstance, inferInstance⟩

private lemma iInfInduced_tvs1 (σ a b : ℝ) [Fact (1 < σ)] [Fact (a < b)]
    {F : Type*} [AddCommGroup F] [Module ℝ F]
    (f : ∀ τ : { τ : ℝ // 0 < τ }, F →ₗ[ℝ] ExtGevreyBanach 1 τ.1 σ a b) :
    let _ := ⨅ τ, TopologicalSpace.induced (f τ) (banachTop1 σ a b τ)
    IsTopologicalAddGroup F ∧ ContinuousSMul ℝ F ∧ LocallyConvexSpace ℝ F :=
  let _ := banachTop1 σ a b
  have htvs := fun τ : { τ : ℝ // 0 < τ } ↦ banachTVS 1 τ.1 σ a b zero_lt_one Fact.out Fact.out
  have _ := fun τ ↦ (htvs τ).1; have _ := fun τ ↦ (htvs τ).2.1; have _ := fun τ ↦ (htvs τ).2.2
  let _ := ⨅ τ, TopologicalSpace.induced (f τ) (banachTop1 σ a b τ)
  ⟨isTopologicalAddGroup_iInf fun τ ↦ isTopologicalAddGroup_induced (f τ).toAddMonoidHom,
    continuousSMul_iInf fun τ ↦ continuousSMul_induced (f τ).toMulActionHom,
    LocallyConvexSpace.iInf fun τ ↦ LocallyConvexSpace.induced (f τ)⟩

private lemma iInfInduced_tvs2 (σ a b : ℝ) [Fact (1 < σ)] [Fact (a < b)]
    {F : Type*} [AddCommGroup F] [Module ℝ F]
    (f : ∀ p : { τ : ℝ // 0 < τ } × { h : ℝ // 0 < h }, F →ₗ[ℝ] ExtGevreyBanach p.2.1 p.1.1 σ a b) :
    let _ := ⨅ p, TopologicalSpace.induced (f p) (banachTop2 σ a b p)
    IsTopologicalAddGroup F ∧ ContinuousSMul ℝ F ∧ LocallyConvexSpace ℝ F :=
  let _ := banachTop2 σ a b
  have htvs := fun p : { τ : ℝ // 0 < τ } × { h : ℝ // 0 < h } ↦
    banachTVS p.2.1 p.1.1 σ a b p.2.2 Fact.out Fact.out
  have _ := fun p ↦ (htvs p).1; have _ := fun p ↦ (htvs p).2.1; have _ := fun p ↦ (htvs p).2.2
  let _ := ⨅ p, TopologicalSpace.induced (f p) (banachTop2 σ a b p)
  ⟨isTopologicalAddGroup_iInf fun p ↦ isTopologicalAddGroup_induced (f p).toAddMonoidHom,
    continuousSMul_iInf fun p ↦ continuousSMul_induced (f p).toMulActionHom,
    LocallyConvexSpace.iInf fun p ↦ LocallyConvexSpace.induced (f p)⟩

/-- Locally convex inductive limit topology on `ExtGevreyRoumieu σ a b`. -/
@[expose, instance_reducible] noncomputable def roumieuTopology (σ a b : ℝ)
    [Fact (1 < σ)] [Fact (a < b)] : TopologicalSpace (ExtGevreyRoumieu σ a b) :=
  let _ := banachTop1 σ a b; TauCeti.finalLocallyConvexTopology (roumieuBanachIncl σ a b)

noncomputable instance instTopologicalSpaceExtGevreyRoumieu (σ a b : ℝ)
    [Fact (1 < σ)] [Fact (a < b)] : TopologicalSpace (ExtGevreyRoumieu σ a b) :=
  roumieuTopology σ a b

instance instIsTopologicalAddGroupExtGevreyRoumieu (σ a b : ℝ) [Fact (1 < σ)] [Fact (a < b)] :
    IsTopologicalAddGroup (ExtGevreyRoumieu σ a b) := (finalLCV_tvs1 σ a b _).1

instance instContinuousSMulExtGevreyRoumieu (σ a b : ℝ) [Fact (1 < σ)] [Fact (a < b)] :
    ContinuousSMul ℝ (ExtGevreyRoumieu σ a b) := (finalLCV_tvs1 σ a b _).2.1

instance instLocallyConvexSpaceExtGevreyRoumieu (σ a b : ℝ) [Fact (1 < σ)] [Fact (a < b)] :
    LocallyConvexSpace ℝ (ExtGevreyRoumieu σ a b) := (finalLCV_tvs1 σ a b _).2.2

/-- Locally convex inductive limit topology on `ExtGevreyWithFactorRoumieu σ a b`. -/
@[expose, instance_reducible] noncomputable def withFactorRoumieuTopology (σ a b : ℝ)
    [Fact (1 < σ)] [Fact (a < b)] : TopologicalSpace (ExtGevreyWithFactorRoumieu σ a b) :=
  let _ := banachTop2 σ a b; TauCeti.finalLocallyConvexTopology (withFactorRoumieuBanachIncl σ a b)

noncomputable instance instTopologicalSpaceExtGevreyWithFactorRoumieu (σ a b : ℝ)
    [Fact (1 < σ)] [Fact (a < b)] : TopologicalSpace (ExtGevreyWithFactorRoumieu σ a b) :=
  withFactorRoumieuTopology σ a b

instance instIsTopologicalAddGroupExtGevreyWithFactorRoumieu (σ a b : ℝ)
    [Fact (1 < σ)] [Fact (a < b)] :
    IsTopologicalAddGroup (ExtGevreyWithFactorRoumieu σ a b) := (finalLCV_tvs2 σ a b _).1

instance instContinuousSMulExtGevreyWithFactorRoumieu (σ a b : ℝ)
    [Fact (1 < σ)] [Fact (a < b)] :
    ContinuousSMul ℝ (ExtGevreyWithFactorRoumieu σ a b) := (finalLCV_tvs2 σ a b _).2.1

instance instLocallyConvexSpaceExtGevreyWithFactorRoumieu (σ a b : ℝ)
    [Fact (1 < σ)] [Fact (a < b)] :
    LocallyConvexSpace ℝ (ExtGevreyWithFactorRoumieu σ a b) := (finalLCV_tvs2 σ a b _).2.2

/-- Projective limit topology on `ExtGevreyBeurling σ a b`. -/
@[expose, instance_reducible] noncomputable def beurlingTopology (σ a b : ℝ)
    [Fact (1 < σ)] [Fact (a < b)] : TopologicalSpace (ExtGevreyBeurling σ a b) :=
  ⨅ τ : { τ : ℝ // 0 < τ },
    TopologicalSpace.induced (beurlingBanachProj σ a b τ) (banachTop1 σ a b τ)

noncomputable instance instTopologicalSpaceExtGevreyBeurling (σ a b : ℝ)
    [Fact (1 < σ)] [Fact (a < b)] : TopologicalSpace (ExtGevreyBeurling σ a b) :=
  beurlingTopology σ a b

instance instIsTopologicalAddGroupExtGevreyBeurling (σ a b : ℝ) [Fact (1 < σ)] [Fact (a < b)] :
    IsTopologicalAddGroup (ExtGevreyBeurling σ a b) := (iInfInduced_tvs1 σ a b _).1

instance instContinuousSMulExtGevreyBeurling (σ a b : ℝ) [Fact (1 < σ)] [Fact (a < b)] :
    ContinuousSMul ℝ (ExtGevreyBeurling σ a b) := (iInfInduced_tvs1 σ a b _).2.1

instance instLocallyConvexSpaceExtGevreyBeurling (σ a b : ℝ) [Fact (1 < σ)] [Fact (a < b)] :
    LocallyConvexSpace ℝ (ExtGevreyBeurling σ a b) := (iInfInduced_tvs1 σ a b _).2.2

/-- Projective limit topology on `ExtGevreyWithFactorBeurling σ a b`. -/
@[expose, instance_reducible] noncomputable def withFactorBeurlingTopology (σ a b : ℝ)
    [Fact (1 < σ)] [Fact (a < b)] : TopologicalSpace (ExtGevreyWithFactorBeurling σ a b) :=
  ⨅ p : { τ : ℝ // 0 < τ } × { h : ℝ // 0 < h },
    TopologicalSpace.induced (withFactorBeurlingBanachProj σ a b p) (banachTop2 σ a b p)

noncomputable instance instTopologicalSpaceExtGevreyWithFactorBeurling (σ a b : ℝ)
    [Fact (1 < σ)] [Fact (a < b)] : TopologicalSpace (ExtGevreyWithFactorBeurling σ a b) :=
  withFactorBeurlingTopology σ a b

instance instIsTopologicalAddGroupExtGevreyWithFactorBeurling (σ a b : ℝ)
    [Fact (1 < σ)] [Fact (a < b)] :
    IsTopologicalAddGroup (ExtGevreyWithFactorBeurling σ a b) := (iInfInduced_tvs2 σ a b _).1

instance instContinuousSMulExtGevreyWithFactorBeurling (σ a b : ℝ)
    [Fact (1 < σ)] [Fact (a < b)] :
    ContinuousSMul ℝ (ExtGevreyWithFactorBeurling σ a b) := (iInfInduced_tvs2 σ a b _).2.1

instance instLocallyConvexSpaceExtGevreyWithFactorBeurling (σ a b : ℝ)
    [Fact (1 < σ)] [Fact (a < b)] :
    LocallyConvexSpace ℝ (ExtGevreyWithFactorBeurling σ a b) := (iInfInduced_tvs2 σ a b _).2.2

/-- Topological linear isomorphism `E_{\{σ\}}([a,b]) ≃L[ℝ] \mathscr{E}_{\{σ\}}([a,b])`
between the extended Gevrey spaces of Roumieu type with and without the supergeometric factor
`h ^ (n ^ σ)`. -/
noncomputable def extGevreyRoumieuEquivWithFactor (σ a b : ℝ) [Fact (1 < σ)] [Fact (a < b)] :
    ExtGevreyRoumieu σ a b ≃L[ℝ] ExtGevreyWithFactorRoumieu σ a b := by
  let toLin : ExtGevreyRoumieu σ a b →ₗ[ℝ] ExtGevreyWithFactorRoumieu σ a b :=
    { toFun := fun f ↦
        ⟨f.1, let ⟨F, hF, hf⟩ := f.2; ⟨F, hF, (memExtGevreyRoumieu_iff_withFactor Fact.out).mp hf⟩⟩
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ Subtype.ext (funext fun _ ↦ rfl) }
  let invLin : ExtGevreyWithFactorRoumieu σ a b →ₗ[ℝ] ExtGevreyRoumieu σ a b :=
    { toFun := fun f ↦
        ⟨f.1, let ⟨F, hF, hf⟩ := f.2; ⟨F, hF, (memExtGevreyRoumieu_iff_withFactor Fact.out).mpr hf⟩⟩
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ Subtype.ext (funext fun _ ↦ rfl) }
  let _ := banachTop1 σ a b; let _ := banachTop2 σ a b
  refine { toLin with
    invFun := invLin
    left_inv := fun _ ↦ restrict_ext fun _ ↦ rfl, right_inv := fun _ ↦ restrict_ext fun _ ↦ rfl
    continuous_toFun := (TauCeti.FinalLocallyConvexTopology.continuous_iff_continuous_comp
      (roumieuBanachIncl σ a b) toLin).mpr fun τ ↦
      TauCeti.FinalLocallyConvexTopology.continuous
        (withFactorRoumieuBanachIncl σ a b) (τ, ⟨1, zero_lt_one⟩)
    continuous_invFun := (TauCeti.FinalLocallyConvexTopology.continuous_iff_continuous_comp
      (withFactorRoumieuBanachIncl σ a b) invLin).mpr fun p ↦ ?_ }
  let τ₂ : { τ : ℝ // 0 < τ } := ⟨2 * p.1.1, mul_pos two_pos p.1.2⟩
  let _ := @instNormedAddCommGroupExtGevreyBanach 1 τ₂.1 σ a b ⟨zero_lt_one⟩ inferInstance
    inferInstance
  let incl := extGevreyBanachInclusionOfLt (τ₂ := τ₂.1) (σ := σ) (a := a) (b := b)
    p.2.2 zero_lt_one (by dsimp [τ₂]; linarith [p.1.2]) Fact.out Fact.out
  rw [show (invLin : ExtGevreyWithFactorRoumieu σ a b → ExtGevreyRoumieu σ a b) ∘
      withFactorRoumieuBanachIncl σ a b p = (roumieuBanachIncl σ a b τ₂) ∘ incl from
    funext fun _ ↦ restrict_ext fun _ ↦ rfl]
  exact (TauCeti.FinalLocallyConvexTopology.continuous (roumieuBanachIncl σ a b) τ₂).comp
    incl.continuous

/-- Topological linear isomorphism `E_{(σ)}([a,b]) ≃L[ℝ] \mathscr{E}_{(σ)}([a,b])`
between the extended Gevrey spaces of Beurling type with and without the supergeometric factor
`h ^ (n ^ σ)`. -/
noncomputable def extGevreyBeurlingEquivWithFactor (σ a b : ℝ) [Fact (1 < σ)] [Fact (a < b)] :
    ExtGevreyBeurling σ a b ≃L[ℝ] ExtGevreyWithFactorBeurling σ a b := by
  let toLin : ExtGevreyBeurling σ a b →ₗ[ℝ] ExtGevreyWithFactorBeurling σ a b :=
    { toFun := fun f ↦ ⟨f.1,
        let ⟨F, hF, hf⟩ := f.2; ⟨F, hF, (memExtGevreyBeurling_iff_withFactor Fact.out).mp hf⟩⟩
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ Subtype.ext (funext fun _ ↦ rfl) }
  let invLin : ExtGevreyWithFactorBeurling σ a b →ₗ[ℝ] ExtGevreyBeurling σ a b :=
    { toFun := fun f ↦ ⟨f.1,
        let ⟨F, hF, hf⟩ := f.2; ⟨F, hF, (memExtGevreyBeurling_iff_withFactor Fact.out).mpr hf⟩⟩
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ Subtype.ext (funext fun _ ↦ rfl) }
  refine { toLin with
    invFun := invLin
    left_inv := fun _ ↦ restrict_ext fun _ ↦ rfl, right_inv := fun _ ↦ restrict_ext fun _ ↦ rfl
    continuous_toFun := continuous_iInf_rng.mpr fun p ↦ ?_
    continuous_invFun := continuous_iInf_rng.mpr fun τ ↦ ?_ }
  · let _ := banachTop2 σ a b p; let τ₁ : { τ : ℝ // 0 < τ } := ⟨p.1.1 / 2, half_pos p.1.2⟩
    let _ := banachTop1 σ a b τ₁
    let incl := extGevreyBanachInclusionOfLt (τ₂ := p.1.1) (σ := σ) (a := a) (b := b)
      zero_lt_one p.2.2 (half_lt_self p.1.2) Fact.out Fact.out
    rw [continuous_induced_rng, show (withFactorBeurlingBanachProj σ a b p) ∘ toLin.toFun =
        incl ∘ (beurlingBanachProj σ a b τ₁) from funext fun _ ↦ restrict_ext fun _ ↦ rfl]
    exact incl.continuous.comp (continuous_iInf_dom (i := τ₁) continuous_induced_dom)
  · let _ := banachTop1 σ a b τ; rw [continuous_induced_rng]
    exact continuous_iInf_dom (i := (τ, ⟨1, zero_lt_one⟩)) continuous_induced_dom

/-! ### Non-vacuity witnesses -/

private lemma iteratedDerivWithin_const_Icc (c a b : ℝ) (n : ℕ) :
    iteratedDerivWithin n (fun _ : ℝ ↦ c) (Set.Icc a b) =
      if n = 0 then (fun _ : ℝ ↦ c) else 0 := by
  induction n with
  | zero => simp [iteratedDerivWithin_zero]
  | succ k ih =>
    rw [iteratedDerivWithin_succ, ih]
    rcases eq_or_ne k 0 with rfl | hk <;> simp [*, derivWithin_zero]

/-- Constant functions belong to the extended Gevrey space of Beurling type `E_{(σ)}([a,b])`. -/
theorem memExtGevreyBeurling_const (c σ a b : ℝ) (hab : a ≤ b) :
    MemExtGevreyBeurling σ a b (fun _ ↦ c) := by
  refine ⟨contDiffOn_const, fun τ _ ↦ ⟨|c| + 1, by positivity, fun n ↦ ?_⟩⟩
  rw [iteratedDerivSupNorm_def, iteratedDerivWithin_const_Icc]
  rcases eq_or_ne n 0 with rfl | hn
  · simp only [↓reduceIte, extGevreyWeight_zero, mul_one]
    linarith [supNormOnIcc_le hab (g := fun _ : ℝ ↦ c) fun _ _ ↦ le_rfl]
  · simp only [hn, ↓reduceIte, supNormOnIcc_zero]
    exact mul_nonneg (by positivity) (extGevreyWeight_pos τ σ n).le

/-- Constant functions belong to the extended Gevrey space of Roumieu type `E_{\{σ\}}([a,b])`. -/
theorem memExtGevreyRoumieu_const (c σ a b : ℝ) (hab : a ≤ b) :
    MemExtGevreyRoumieu σ a b (fun _ ↦ c) :=
  let ⟨hcd, hb⟩ := memExtGevreyBeurling_const c σ a b hab
  let ⟨C, hC, h⟩ := hb 1 zero_lt_one; ⟨hcd, 1, zero_lt_one, C, hC, h⟩

/-- Concrete constant element of `ExtGevreyBeurling σ a b`. -/
def constExtGevreyBeurling (c σ a b : ℝ) (hab : a ≤ b) : ExtGevreyBeurling σ a b :=
  ⟨fun _ ↦ c, ⟨fun _ ↦ c, fun _ ↦ rfl, memExtGevreyBeurling_const c σ a b hab⟩⟩

/-- Concrete constant element of `ExtGevreyRoumieu σ a b`. -/
def constExtGevreyRoumieu (c σ a b : ℝ) (hab : a ≤ b) : ExtGevreyRoumieu σ a b :=
  ⟨fun _ ↦ c, ⟨fun _ ↦ c, fun _ ↦ rfl, memExtGevreyRoumieu_const c σ a b hab⟩⟩

/-- Non-degeneracy of `ExtGevreyBeurling σ a b` on any nonempty interval `[a, b]`. -/
theorem constExtGevreyBeurling_one_ne_zero (σ a b : ℝ) (hab : a ≤ b) :
    constExtGevreyBeurling 1 σ a b hab ≠ 0 := fun h ↦
  one_ne_zero (congrFun (congrArg Subtype.val h) ⟨a, left_mem_Icc.mpr hab⟩ : (1 : ℝ) = 0)

/-- Non-degeneracy of `ExtGevreyRoumieu σ a b` on any nonempty interval `[a, b]`. -/
theorem constExtGevreyRoumieu_one_ne_zero (σ a b : ℝ) (hab : a ≤ b) :
    constExtGevreyRoumieu 1 σ a b hab ≠ 0 := fun h ↦
  one_ne_zero (congrFun (congrArg Subtype.val h) ⟨a, left_mem_Icc.mpr hab⟩ : (1 : ℝ) = 0)

end Papers.arxiv_2609_06258.ExtGevrey
