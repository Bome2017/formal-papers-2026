module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Meikle, Adri Olde Daalhuis,
   "Second-Order Linear $q$-Difference Equations", arXiv:2611.12688 (v1),
   https://arxiv.org/abs/2611.12688v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2611_12688.BilateralAndIsmailLi
public import Papers.arxiv_2611_12688.Defs

import PaperLib.Analysis.MacdonaldPolynomialsAt.QPochhammer
import Mathlib.Analysis.Analytic.Basic
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Papers.arxiv_2611_12688.AnalyticKummer
import Papers.arxiv_2611_12688.BilateralPsi02
import Papers.arxiv_2611_12688.Differences
import Papers.arxiv_2611_12688.HypergeometricExamples
import Papers.arxiv_2611_12688.HyperterminantKernels
import Papers.arxiv_2611_12688.ThetaIdentities
import Papers.arxiv_2611_12688.ThetaLaplaceAnalyticity
import Papers.arxiv_2611_12688.UniversalPeriodic
import Papers.arxiv_2611_12688.Wronskian
import TauCeti.Analysis.Complex.UniformLimit
import TauCeti.Analysis.SpecialFunctions.QPochhammer

/-!
# The Ismail–Li Connection Relation (§10)

This module formalizes the Ismail–Li connection relation `\eqref{1070}`
(`main.tex` L1067–1076) for the $a = b = 0$ specialization of ${}_2\phi_0$:

1. `dCoeff_twoPhi0_zero_zero`, `uSol_twoPhi0_zero_zero`: exact identification of the second
   solution $u(-z / q^2)$ at $a = b = 0$ with Ramanujan's entire function $F_q(z; 0)$.
2. `ySolTheta_sub_uKumMeromDiscrete_zero_zero_complex`: analytic continuation of
   `\eqref{fulldifference}` at $a = b = 0$ to all $w$ with $\mathrm{Im}(w) > 0$ and all
   $\lambda \in \mathbb{C} \setminus (\{0\} \cup \{-q^m\} \cup \{-q^{m+1} w\})$.
3. `ismailLi_connection_relation`: the connection formula
   $$p(z e^{\pi i}; s) F_q(z; s) =
     \theta_q(z) \mathrm{U}_{q,\theta}\!\left(0, 0; \frac{z e^{\pi i}}{q}\right) -
     \frac{P_q^{(d)}(z e^{\pi i}; \lambda(s))}{(q; q)_\infty} F_q(z; 0).$$
-/

public section

namespace Papers.arxiv_2611_12688

open Complex Filter MeasureTheory Metric Set
open TauCeti (qPochhammer qPochhammerInf)
open scoped BigOperators Real Topology

section Helpers

private lemma q_norm_lt_one_il {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) : ‖(q : ℂ)‖ < 1 := by
  simpa [Real.norm_of_nonneg hq0.le] using hq1

private lemma q_ne_zero_il {q : ℝ} (hq0 : 0 < q) : (q : ℂ) ≠ 0 :=
  Complex.ofReal_ne_zero.mpr hq0.ne'

private lemma one_sub_qpow_succ_ne_zero_il {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (n : ℕ) :
    1 - (q : ℂ) ^ (n + 1) ≠ 0 := fun h0 ↦ by
  have hp : ‖(q : ℂ) ^ (n + 1)‖ = 1 := by rw [(sub_eq_zero.mp h0).symm, norm_one]
  rw [norm_pow, Complex.norm_real, Real.norm_of_nonneg hq0.le] at hp
  exact (pow_lt_one₀ hq0.le hq1 (Nat.succ_ne_zero n)).ne hp

private lemma qPochhammer_self_ne_zero_il {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (n : ℕ) :
    qPochhammer (q : ℂ) (q : ℂ) n ≠ 0 := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [TauCeti.qPochhammer_succ]
    refine mul_ne_zero ih ?_
    rw [← pow_succ']
    exact one_sub_qpow_succ_ne_zero_il hq0 hq1 k

private lemma slitPlane_mul_ofReal_pos_il {r : ℝ} (hr : 0 < r) {z : ℂ}
    (hz : z ∈ Complex.slitPlane) : (r : ℂ) * z ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff] at hz ⊢
  rcases hz with hre | him
  · exact Or.inl (by simpa using mul_pos hr hre)
  · exact Or.inr (by simpa using mul_ne_zero hr.ne' him)

private lemma inv_mem_slitPlane_il {z : ℂ} (hz : z ∈ Complex.slitPlane) :
    z⁻¹ ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff] at hz ⊢
  rcases hz with hre | him
  · have hpos : 0 < Complex.normSq z := Complex.normSq_pos.mpr
      (fun h0 ↦ by rw [h0, Complex.zero_re] at hre; exact lt_irrefl 0 hre)
    exact Or.inl (by rw [Complex.inv_re]; exact div_pos hre hpos)
  · have hpos : 0 < Complex.normSq z := Complex.normSq_pos.mpr
      (fun h0 ↦ by rw [h0, Complex.zero_im] at him; exact him rfl)
    exact Or.inr (by rw [Complex.inv_im]; exact div_ne_zero (neg_ne_zero.mpr him) hpos.ne')

private lemma qThetaFn_differentiableOn_compl_zero {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    DifferentiableOn ℂ (qThetaFn (q : ℂ)) {0}ᶜ := by
  have hd := TauCeti.differentiableOn_qTheta (q_norm_lt_one_il hq0 hq1)
  have hneg : DifferentiableOn ℂ (fun x : ℂ ↦ TauCeti.qTheta (q : ℂ) (-x)) {0}ᶜ :=
    hd.comp differentiable_neg.differentiableOn fun x hx ↦ by simpa using hx
  have hmul : DifferentiableOn ℂ
      (fun x : ℂ ↦ qPochhammerInf (q : ℂ) (q : ℂ) * TauCeti.qTheta (q : ℂ) (-x))
      {0}ᶜ := (differentiableOn_const _).mul hneg
  exact hmul.congr fun x _ ↦ qThetaFn_def (q : ℂ) x

private lemma qThetaFn_ne_zero_il {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {x : ℂ}
    (hx0 : x ≠ 0) (hx : ∀ k : ℤ, x ≠ -((q : ℂ) ^ k)) :
    qThetaFn (q : ℂ) x ≠ 0 :=
  qThetaFn_ne_zero (q_norm_lt_one_il hq0 hq1) hx0 hx

private lemma one_le_qPochhammerInf_neg_ofReal {q t : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (ht : 0 ≤ t) : 1 ≤ qPochhammerInf (-t) q := by
  have hqnorm : ‖q‖ < 1 := by simpa [Real.norm_of_nonneg hq0.le] using hq1
  have hlim := TauCeti.tendsto_qPochhammer hqnorm (-t)
  refine ge_of_tendsto hlim (Eventually.of_forall fun n ↦ ?_)
  induction n with
  | zero => simp
  | succ k ih =>
    rw [TauCeti.qPochhammer_succ]
    have hfac : 1 ≤ 1 - (-t) * q ^ k := by
      rw [neg_mul, sub_neg_eq_add]; linarith [mul_nonneg ht (pow_nonneg hq0.le k)]
    exact one_le_mul_of_one_le_of_one_le ih hfac

private lemma qPochhammerInf_ofReal_neg_eq {q t : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    qPochhammerInf (-(t : ℂ)) (q : ℂ) = ((qPochhammerInf (-t) q : ℝ) : ℂ) := by
  have h1 : (-(t : ℂ)) = (((-t : ℝ) : ℂ)) := by push_cast; rfl
  rw [h1]
  have hc : Tendsto (fun n : ℕ ↦ ((qPochhammer (-t) q n : ℝ) : ℂ)) atTop
      (𝓝 ((qPochhammerInf (-t) q : ℝ) : ℂ)) :=
    (Complex.continuous_ofReal.tendsto _).comp
      (TauCeti.tendsto_qPochhammer (by simpa [Real.norm_of_nonneg hq0.le] using hq1) (-t))
  have hc2 : Tendsto (fun n : ℕ ↦ qPochhammer ((-t : ℝ) : ℂ) (q : ℂ) n) atTop
      (𝓝 (qPochhammerInf ((-t : ℝ) : ℂ) (q : ℂ))) :=
    TauCeti.tendsto_qPochhammer (q_norm_lt_one_il hq0 hq1) ((-t : ℝ) : ℂ)
  have heq : (fun n : ℕ ↦ ((qPochhammer (-t) q n : ℝ) : ℂ)) =
      fun n : ℕ ↦ qPochhammer ((-t : ℝ) : ℂ) (q : ℂ) n := funext fun n ↦ by
    induction n with
    | zero => simp
    | succ k ih =>
      rw [TauCeti.qPochhammer_succ, TauCeti.qPochhammer_succ]; push_cast at ih ⊢; rw [ih]
  rw [heq] at hc
  exact tendsto_nhds_unique hc2 hc

private lemma inv_qPochhammerInf_neg_ofReal_norm_le_one {q t : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (ht : 0 ≤ t) :
    ‖(qPochhammerInf (-(t : ℂ)) (q : ℂ))⁻¹‖ ≤ 1 := by
  have hge := one_le_qPochhammerInf_neg_ofReal hq0 hq1 ht
  rw [qPochhammerInf_ofReal_neg_eq hq0 hq1, norm_inv, Complex.norm_real,
    Real.norm_of_nonneg (by linarith)]
  exact inv_le_one_of_one_le₀ hge

private lemma qPochhammer_self_nonneg_il {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (n : ℕ) :
    0 ≤ qPochhammer q q n := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [TauCeti.qPochhammer_succ]
    have hle1 : q * q ^ k ≤ 1 :=
      (mul_le_of_le_one_left (pow_nonneg hq0 k) hq1.le).trans (pow_le_one₀ hq0 hq1.le)
    exact mul_nonneg ih (sub_nonneg.mpr hle1)

private lemma prod_unit_le_one_il {ι : Type*} (s : Finset ι) (g : ι → ℝ)
    (h0 : ∀ i ∈ s, 0 ≤ g i) (h1 : ∀ i ∈ s, g i ≤ 1) :
    0 ≤ ∏ i ∈ s, g i ∧ ∏ i ∈ s, g i ≤ 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t hat ih =>
    rw [Finset.prod_insert hat]
    have ih' := ih (fun i hi ↦ h0 i (Finset.mem_insert_of_mem hi))
      (fun i hi ↦ h1 i (Finset.mem_insert_of_mem hi))
    have ha0 := h0 a (Finset.mem_insert_self a t)
    have ha1 := h1 a (Finset.mem_insert_self a t)
    exact ⟨mul_nonneg ha0 ih'.1, (mul_le_of_le_one_left ih'.1 ha1).trans ih'.2⟩

private lemma qPochhammerInf_le_qPochhammer_il {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (n : ℕ) :
    qPochhammerInf q q ≤ qPochhammer q q n := by
  have hqnorm : ‖q‖ < 1 := by simpa [Real.norm_of_nonneg hq0] using hq1
  have hanti : Antitone (fun m : ℕ ↦ qPochhammer q q m) :=
    antitone_nat_of_succ_le fun k ↦ by
      rw [TauCeti.qPochhammer_succ]
      exact mul_le_of_le_one_right (qPochhammer_self_nonneg_il hq0 hq1 k)
        (sub_le_self 1 (mul_nonneg hq0 (pow_nonneg hq0 k)))
  have hlim := (TauCeti.tendsto_qPochhammer hqnorm q).comp (tendsto_add_atTop_nat n)
  exact le_of_tendsto hlim (Eventually.of_forall fun k ↦ hanti (Nat.le_add_left n k))

private lemma qPochhammerInf_half_le_norm {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {a : ℂ}
    (ha : ‖a‖ ≤ 1 / 2) :
    qPochhammerInf (1 / 2 : ℝ) q ≤ ‖qPochhammerInf a (q : ℂ)‖ := by
  have hqnorm_r : ‖q‖ < 1 := by simpa [Real.norm_of_nonneg hq0.le] using hq1
  have hqnorm_c : ‖(q : ℂ)‖ < 1 := q_norm_lt_one_il hq0 hq1
  have hlim1 := TauCeti.tendsto_qPochhammer hqnorm_r (1 / 2 : ℝ)
  have hlim2 := (continuous_norm.tendsto _).comp (TauCeti.tendsto_qPochhammer hqnorm_c a)
  refine le_of_tendsto_of_tendsto hlim1 hlim2 (Eventually.of_forall fun n ↦ ?_)
  induction n with
  | zero => simp
  | succ k ih =>
    dsimp only [Function.comp_apply] at ih ⊢
    simp only [TauCeti.qPochhammer_succ]
    rw [norm_mul]
    have h1_nn : 0 ≤ 1 - (1 / 2 : ℝ) * q ^ k := by
      have : q ^ k ≤ 1 := pow_le_one₀ hq0.le hq1.le; nlinarith
    have hfac : 1 - (1 / 2 : ℝ) * q ^ k ≤ ‖1 - a * (q : ℂ) ^ k‖ := by
      have hsub := norm_sub_norm_le (1 : ℂ) (a * (q : ℂ) ^ k)
      rw [norm_one, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hq0.le] at hsub
      have haq : ‖a‖ * q ^ k ≤ (1 / 2 : ℝ) * q ^ k :=
        mul_le_mul_of_nonneg_right ha (pow_nonneg hq0.le k)
      linarith
    exact mul_le_mul ih hfac h1_nn (norm_nonneg _)

private lemma summable_qpow_tri_mul_abs {q R : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hR : 0 ≤ R) :
    Summable fun n : ℤ ↦ q ^ (n * (n - 1) / 2) * R ^ |n| := by
  obtain ⟨N, hN⟩ : ∃ N : ℕ, q ^ N * R ≤ 1 / 2 := by
    have hlim : Tendsto (fun k : ℕ ↦ q ^ k * R) atTop (𝓝 (0 * R)) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one hq0.le hq1).mul_const R
    rw [zero_mul] at hlim
    exact (hlim.eventually (ge_mem_nhds (by norm_num))).exists
  have hpos : Summable fun n : ℕ ↦
      q ^ (((n : ℤ) * ((n : ℤ) - 1)) / 2) * R ^ |(n : ℤ)| := by
    have hgeom : Summable fun k : ℕ ↦ (1 / 2 : ℝ) ^ k * R ^ (2 * (N + 1)) :=
      (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_right _
    rw [← summable_nat_add_iff (2 * (N + 1))]
    refine hgeom.of_nonneg_of_le (fun _ ↦ by positivity) fun k ↦ ?_
    set m : ℕ := k + 2 * (N + 1)
    have hpow_tri : ((m : ℤ) * ((m : ℤ) - 1)) / 2 ≥ (N : ℤ) * (k : ℤ) := by
      have hm_eq : (m : ℤ) = (k : ℤ) + 2 * ((N : ℤ) + 1) := by
        exact_mod_cast (rfl : m = k + 2 * (N + 1))
      have h1 : 2 * ((N : ℤ) * (k : ℤ)) ≤ (m : ℤ) * ((m : ℤ) - 1) := by
        rw [hm_eq]; nlinarith
      exact (Int.le_ediv_iff_mul_le (by norm_num)).mpr (by linarith)
    have hq_le : q ^ (((m : ℤ) * ((m : ℤ) - 1)) / 2) ≤ (q ^ N) ^ k := by
      rw [← zpow_natCast (q ^ N) k, ← zpow_natCast q N, ← zpow_mul]
      exact zpow_le_zpow_right_of_le_one₀ hq0 hq1.le hpow_tri
    have hR_pow : R ^ |(m : ℤ)| = R ^ k * R ^ (2 * (N + 1)) := by
      rw [Int.abs_natCast, zpow_natCast, pow_add]
    calc q ^ (((m : ℤ) * ((m : ℤ) - 1)) / 2) * R ^ |(m : ℤ)|
        ≤ (q ^ N) ^ k * (R ^ k * R ^ (2 * (N + 1))) := by
          rw [hR_pow]; gcongr
      _ = (q ^ N * R) ^ k * R ^ (2 * (N + 1)) := by rw [mul_pow]; ring
      _ ≤ (1 / 2 : ℝ) ^ k * R ^ (2 * (N + 1)) := by gcongr
  have hneg : Summable fun m : ℕ ↦
      q ^ ((-(m : ℤ) * (-(m : ℤ) - 1)) / 2) * R ^ |-(m : ℤ)| := by
    refine hpos.of_nonneg_of_le (fun _ ↦ by positivity) fun m ↦ ?_
    have hexp_ge : ((m : ℤ) * ((m : ℤ) - 1)) / 2 ≤ (-(m : ℤ) * (-(m : ℤ) - 1)) / 2 := by
      have h1 : (m : ℤ) * ((m : ℤ) - 1) ≤ -(m : ℤ) * (-(m : ℤ) - 1) := by nlinarith
      exact Int.ediv_le_ediv (by norm_num) h1
    have hq_le : q ^ ((-(m : ℤ) * (-(m : ℤ) - 1)) / 2) ≤
        q ^ (((m : ℤ) * ((m : ℤ) - 1)) / 2) :=
      zpow_le_zpow_right_of_le_one₀ hq0 hq1.le hexp_ge
    rw [abs_neg]
    exact mul_le_mul_of_nonneg_right hq_le (zpow_nonneg hR _)
  exact summable_int_iff_summable_nat_and_neg.mpr ⟨hpos, hneg⟩

end Helpers

/-! ### Part 1: $a = b = 0$ Identification of $d_n$ and $u(-z / q^2) = F_q(z; 0)$ -/

section SecondSolutionZeroZero

/-- Exact formula for $d_n$ when $a = b = 0$:
$d_n = \frac{q^{n^2 + 2n}}{(q; q)_n}$. -/
theorem dCoeff_twoPhi0_zero_zero {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (n : ℕ) :
    dCoeff (q : ℂ) (twoPhi0ACoeff 0 0) (twoPhi0BCoeff 0 0) n =
      (q : ℂ) ^ (n ^ 2 + 2 * n) / qPochhammer (q : ℂ) (q : ℂ) n := by
  have hq_ne := q_ne_zero_il hq0
  induction n with
  | zero => simp
  | succ k ih =>
    rw [dCoeff_succ, Finset.sum_range_succ]
    have hprev : ∑ x ∈ Finset.range k,
        (q : ℂ) ^ (-(x : ℤ)) * dCoeff (q : ℂ) (twoPhi0ACoeff 0 0) (twoPhi0BCoeff 0 0) x *
          (twoPhi0ACoeff 0 0 (k + 1 - x) +
            (q : ℂ) ^ (x + 1) * twoPhi0BCoeff 0 0 (k - x)) = 0 := by
      refine Finset.sum_eq_zero fun x hx ↦ ?_
      have hxk : x < k := Finset.mem_range.mp hx
      have ha0 : twoPhi0ACoeff 0 0 (k + 1 - x) = 0 := by
        obtain ⟨m, hm⟩ : ∃ m : ℕ, k + 1 - x = m + 2 := ⟨k - x - 1, by omega⟩
        rw [hm, twoPhi0ACoeff_add_two]
      have hb0 : twoPhi0BCoeff 0 0 (k - x) = 0 := by
        obtain ⟨m, hm⟩ : ∃ m : ℕ, k - x = m + 1 := ⟨k - x - 1, by omega⟩
        rcases m with _ | m
        · rw [hm, twoPhi0BCoeff_one]; simp
        · rw [hm, twoPhi0BCoeff_add_two]
      rw [ha0, hb0, mul_zero, add_zero, mul_zero]
    rw [hprev, zero_add, Nat.sub_self, show k + 1 - k = 1 by omega, twoPhi0ACoeff_one,
      twoPhi0BCoeff_zero, add_zero, neg_zero, zero_add, mul_one, ih]
    have hpow1 : (q : ℂ) ^ (-(k : ℤ)) * (q : ℂ) ^ (k + 1) = (q : ℂ) := by
      rw [← zpow_natCast (q : ℂ) (k + 1), ← zpow_add₀ hq_ne]
      norm_num [show -(k : ℤ) + ((k : ℤ) + 1) = 1 by ring]
    have hpow2 : (q : ℂ) ^ (2 * (k + 1)) * (q : ℂ) ^ (k ^ 2 + 2 * k) * (q : ℂ) =
        (q : ℂ) ^ ((k + 1) ^ 2 + 2 * (k + 1)) := by
      rw [← pow_add, ← pow_succ]; congr 1; ring
    rw [TauCeti.qPochhammer_succ]
    calc (q : ℂ) ^ (2 * (k + 1)) / (1 - (q : ℂ) ^ (k + 1)) *
          ((q : ℂ) ^ (-(k : ℤ)) * ((q : ℂ) ^ (k ^ 2 + 2 * k) /
            qPochhammer (q : ℂ) (q : ℂ) k) * (q : ℂ) ^ (k + 1))
        = ((q : ℂ) ^ (2 * (k + 1)) * (q : ℂ) ^ (k ^ 2 + 2 * k) *
            ((q : ℂ) ^ (-(k : ℤ)) * (q : ℂ) ^ (k + 1))) /
            (qPochhammer (q : ℂ) (q : ℂ) k * (1 - (q : ℂ) * (q : ℂ) ^ k)) := by
          rw [← pow_succ']
          field_simp [one_sub_qpow_succ_ne_zero_il hq0 hq1 k,
            qPochhammer_self_ne_zero_il hq0 hq1 k]
      _ = (q : ℂ) ^ ((k + 1) ^ 2 + 2 * (k + 1)) /
            (qPochhammer (q : ℂ) (q : ℂ) k * (1 - (q : ℂ) * (q : ℂ) ^ k)) := by
          rw [hpow1, hpow2]

/-- Exact evaluation of `uSol` at $a = b = 0$:
$u(-z / q^2) = \sum_{n=0}^\infty \frac{q^{n^2} (-z)^n}{(q; q)_n}$. -/
theorem uSol_twoPhi0_zero_zero {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (z : ℂ) :
    uSol (q : ℂ) (twoPhi0ACoeff 0 0) (twoPhi0BCoeff 0 0) (-(z / (q : ℂ) ^ 2)) =
      ∑' n : ℕ, (q : ℂ) ^ (n ^ 2) * (-z) ^ n / qPochhammer (q : ℂ) (q : ℂ) n := by
  have hq_ne := q_ne_zero_il hq0
  rw [uSol_def]
  refine tsum_congr fun n ↦ ?_
  rw [dCoeff_twoPhi0_zero_zero hq0 hq1 n,
    show -(z / (q : ℂ) ^ 2) = (-z) / (q : ℂ) ^ 2 by ring, div_pow, ← pow_mul,
    pow_add, show (2 : ℕ) * n = 2 * n by rfl]
  field_simp [pow_ne_zero (2 * n) hq_ne, qPochhammer_self_ne_zero_il hq0 hq1 n]

/-- Identification of $u(-z / q^2)$ at $a = b = 0$ with $F_q(z; 0)$ (`main.tex` L1075). -/
theorem uSol_twoPhi0_zero_zero_eq_ismailLiF {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {z : ℂ}
    (hz : z ≠ 0) :
    uSol (q : ℂ) (twoPhi0ACoeff 0 0) (twoPhi0BCoeff 0 0) (-(z / (q : ℂ) ^ 2)) =
      ismailLiF (q : ℂ) z 0 := by
  rw [uSol_twoPhi0_zero_zero hq0 hq1 z, ismailLiF_zero_eq_ramanujan hq0 hq1 hz]

end SecondSolutionZeroZero

/-! ### Part 2: Analytic Continuation of `\eqref{fulldifference}` at $a = b = 0$ -/

section AnalyticContinuationZeroZero

private lemma analyticOnNhd_uKumMeromTheta_zero_zero {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    AnalyticOnNhd ℂ (fun w : ℂ ↦ uKumMeromTheta q 0 0 ((q : ℂ) * w))
      Complex.slitPlane := by
  have heq : (fun w : ℂ ↦ uKumMeromTheta q 0 0 ((q : ℂ) * w)) =
      fun w : ℂ ↦
        qLaplaceTheta q (fun t ↦ (qPochhammerInf (-t) (q : ℂ))⁻¹) ((q : ℂ) * w) := by
    ext w
    rw [uKumMeromTheta_def, qLaplaceTheta_def, qLaplaceTheta_def]
    congr 1
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
    have hsep : ∀ m : ℕ, (t : ℂ) ≠ -((q : ℂ) ^ (-(m : ℤ))) := fun m hm ↦ by
      have hre := congrArg Complex.re hm
      simp only [Complex.ofReal_re, Complex.neg_re, ← Complex.ofReal_zpow] at hre
      have hqm : 0 < q ^ (-(m : ℤ)) := zpow_pos hq0 _
      linarith [Set.mem_Ioi.mp ht]
    rw [qBorelMerom_zero_zero_eq_inv_qPochhammerInf hq0 hq1 hsep]
  have hmeas : AEStronglyMeasurable (fun t : ℝ ↦ (qPochhammerInf (-(t : ℂ)) (q : ℂ))⁻¹)
      (volume.restrict (Set.Ioi (0 : ℝ))) := by
    have hcont_qp : Continuous fun t : ℝ ↦ qPochhammerInf (-(t : ℂ)) (q : ℂ) :=
      (TauCeti.differentiable_qPochhammerInf_left (q_norm_lt_one_il hq0 hq1)).continuous.comp
        (continuous_neg.comp Complex.continuous_ofReal)
    have hcont : ContinuousOn (fun t : ℝ ↦ (qPochhammerInf (-(t : ℂ)) (q : ℂ))⁻¹)
        (Set.Ioi (0 : ℝ)) := fun t ht ↦ by
      have ht_pos : 0 < t := Set.mem_Ioi.mp ht
      have hne : qPochhammerInf (-(t : ℂ)) (q : ℂ) ≠ 0 := fun h0 ↦ by
        have hle := one_le_qPochhammerInf_neg_ofReal hq0 hq1 ht_pos.le
        rw [qPochhammerInf_ofReal_neg_eq hq0 hq1] at h0
        have h0' := congrArg Complex.re h0
        simp only [Complex.ofReal_re, Complex.zero_re] at h0'
        linarith
      exact (hcont_qp.continuousAt.inv₀ hne).continuousWithinAt
    exact hcont.aestronglyMeasurable measurableSet_Ioi
  rw [heq]
  exact analyticOnNhd_qLaplaceTheta_of_bdd hq0 hq1 hmeas zero_le_one
    fun t ht ↦ inv_qPochhammerInf_neg_ofReal_norm_le_one hq0 hq1 ht.le

private lemma uKumMeromDiscrete_zero_zero_eq_tsum {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    {lam w : ℂ} (hlam_pole : ∀ m : ℤ, lam ≠ -((q : ℂ) ^ m)) :
    uKumMeromDiscrete q lam 0 0 ((q : ℂ) * w) =
      ∑' n : ℤ, (qPochhammerInf (-((q : ℂ) ^ n * lam)) (q : ℂ))⁻¹ /
        qThetaFn (q : ℂ) ((q : ℂ) ^ n * lam / ((q : ℂ) * w)) := by
  have hq_ne := q_ne_zero_il hq0
  rw [uKumMeromDiscrete_def, qLaplaceDiscrete_def]
  refine tsum_congr fun n ↦ ?_
  have hsep : ∀ m : ℕ, (q : ℂ) ^ n * lam ≠ -((q : ℂ) ^ (-(m : ℤ))) := fun m hm ↦ by
    apply hlam_pole (-(m : ℤ) - n)
    rw [zpow_sub₀ hq_ne]
    field_simp [zpow_ne_zero n hq_ne] at hm ⊢
    linear_combination hm
  rw [qBorelMerom_zero_zero_eq_inv_qPochhammerInf hq0 hq1 hsep]

private lemma analyticOnNhd_uKumMeromDiscrete_zero_zero_w {q lam : ℝ} (hq0 : 0 < q)
    (hq1 : q < 1) (hlam : 0 < lam) :
    AnalyticOnNhd ℂ (fun w : ℂ ↦ uKumMeromDiscrete q (lam : ℂ) 0 0 ((q : ℂ) * w))
      Complex.slitPlane := by
  have hq_ne := q_ne_zero_il hq0
  have hqnorm := q_norm_lt_one_il hq0 hq1
  have hlam_pole : ∀ m : ℤ, (lam : ℂ) ≠ -((q : ℂ) ^ m) := fun m hm ↦ by
    have hre := congrArg Complex.re hm
    simp only [Complex.ofReal_re, Complex.neg_re, ← Complex.ofReal_zpow] at hre
    have hqm : 0 < q ^ m := zpow_pos hq0 m
    linarith
  have heq : (fun w : ℂ ↦ uKumMeromDiscrete q (lam : ℂ) 0 0 ((q : ℂ) * w)) =
      fun w : ℂ ↦
        ∑' n : ℤ, (qPochhammerInf (-((q : ℂ) ^ n * (lam : ℂ))) (q : ℂ))⁻¹ /
          qThetaFn (q : ℂ) ((q : ℂ) ^ n * (lam : ℂ) / ((q : ℂ) * w)) :=
    funext fun w ↦ uKumMeromDiscrete_zero_zero_eq_tsum hq0 hq1 hlam_pole
  rw [heq]
  refine DifferentiableOn.analyticOnNhd (fun w₀ hw₀ ↦ ?_) Complex.isOpen_slitPlane
  obtain ⟨r, hr0, hr_sub⟩ := Metric.isOpen_iff.mp Complex.isOpen_slitPlane w₀ hw₀
  have hw₀_norm : 0 < ‖w₀‖ := norm_pos_iff.mpr (Complex.slitPlane_ne_zero hw₀)
  set r₁ : ℝ := min (r / 2) (‖w₀‖ / 2)
  have hr₁0 : 0 < r₁ := lt_min (half_pos hr0) (half_pos hw₀_norm)
  have hcl_sub : Metric.closedBall w₀ r₁ ⊆ Complex.slitPlane :=
    (Metric.closedBall_subset_ball (lt_of_le_of_lt (min_le_left _ _) (half_lt_self hr0))).trans
      hr_sub
  have hcl_comp : IsCompact (Metric.closedBall w₀ r₁) := isCompact_closedBall w₀ r₁
  have htau_slit : ∀ w ∈ Metric.closedBall w₀ r₁,
      (lam : ℂ) / ((q : ℂ) * w) ∈ Complex.slitPlane := fun w hw ↦ by
    rw [div_eq_mul_inv]
    exact slitPlane_mul_ofReal_pos_il hlam
      (inv_mem_slitPlane_il (slitPlane_mul_ofReal_pos_il hq0 (hcl_sub hw)))
  have hcont_th : ContinuousOn
      (fun w : ℂ ↦ ‖qThetaFn (q : ℂ) ((lam : ℂ) / ((q : ℂ) * w))‖⁻¹)
      (Metric.closedBall w₀ r₁) := by
    refine ContinuousOn.inv₀ ?_ fun w hw ↦ ?_
    · refine ((qThetaFn_differentiableOn_compl_zero hq0 hq1).continuousOn.comp ?_
        fun w hw ↦ ?_).norm
      · exact continuousOn_const.div (continuousOn_const.mul continuousOn_id)
          fun w hw ↦ mul_ne_zero hq_ne (Complex.slitPlane_ne_zero (hcl_sub hw))
      · exact div_ne_zero (Complex.ofReal_ne_zero.mpr hlam.ne')
          (mul_ne_zero hq_ne (Complex.slitPlane_ne_zero (hcl_sub hw)))
    · rw [norm_ne_zero_iff]
      exact qThetaFn_ne_zero_of_slitPlane hq0 hq1 (htau_slit w hw)
  obtain ⟨w_max, _, hw_max⟩ :=
    hcl_comp.exists_isMaxOn ⟨w₀, Metric.mem_closedBall_self hr₁0.le⟩ hcont_th
  set C_θ : ℝ := ‖qThetaFn (q : ℂ) ((lam : ℂ) / ((q : ℂ) * w_max))‖⁻¹
  have hCθ_nn : 0 ≤ C_θ := by dsimp [C_θ]; positivity
  set r_min : ℝ := (1 / 2 : ℝ) * ‖w₀‖
  have hr_min0 : 0 < r_min := by dsimp [r_min]; positivity
  have hw_lo : ∀ w ∈ Metric.closedBall w₀ r₁, r_min ≤ ‖w‖ := fun w hw ↦ by
    have hd : ‖w - w₀‖ ≤ r₁ := by simpa [Metric.mem_closedBall, dist_eq_norm] using hw
    have hr₁_le : r₁ ≤ ‖w₀‖ / 2 := min_le_right _ _
    have := norm_sub_norm_le w₀ w; rw [norm_sub_rev] at this
    dsimp [r_min]; linarith
  have hw_hi : ∀ w ∈ Metric.closedBall w₀ r₁,
      ‖w‖ ≤ (3 / 2 : ℝ) * ‖w₀‖ := fun w hw ↦ by
    have hd : ‖w - w₀‖ ≤ r₁ := by simpa [Metric.mem_closedBall, dist_eq_norm] using hw
    have hr₁_le : r₁ ≤ ‖w₀‖ / 2 := min_le_right _ _
    have := norm_le_insert' w w₀; linarith
  set R : ℝ := max (lam / (q * r_min)) (q * ((3 / 2 : ℝ) * ‖w₀‖) / lam)
  have hR_pos : 0 < R := lt_max_iff.mpr (Or.inl (by positivity))
  let f : ℤ → ℂ → ℂ := fun n w ↦
    (qPochhammerInf (-((q : ℂ) ^ n * (lam : ℂ))) (q : ℂ))⁻¹ /
      qThetaFn (q : ℂ) ((q : ℂ) ^ n * (lam : ℂ) / ((q : ℂ) * w))
  have hunif : TendstoUniformlyOn (fun t : Finset ℤ ↦ fun w ↦ ∑ n ∈ t, f n w)
      (fun w ↦ ∑' n : ℤ, f n w) atTop (Metric.ball w₀ r₁) := by
    refine tendstoUniformlyOn_tsum (u := fun n : ℤ ↦ C_θ * (q ^ (n * (n - 1) / 2) * R ^ |n|))
      ((summable_qpow_tri_mul_abs hq0 hq1 hR_pos.le).mul_left C_θ) fun n w hw ↦ ?_
    have hw_cl : w ∈ Metric.closedBall w₀ r₁ := Metric.ball_subset_closedBall hw
    have hw_ne : w ≠ 0 := Complex.slitPlane_ne_zero (hcl_sub hw_cl)
    have hq_lam_pos : 0 ≤ q ^ n * lam := mul_nonneg (zpow_pos hq0 n).le hlam.le
    have hqp_bd :
        ‖(qPochhammerInf (-((q : ℂ) ^ n * (lam : ℂ))) (q : ℂ))⁻¹‖ ≤ 1 := by
      have hcast :
          -((q : ℂ) ^ n * (lam : ℂ)) = -(((q ^ n * lam : ℝ) : ℂ)) := by push_cast; rfl
      rw [hcast]
      exact inv_qPochhammerInf_neg_ofReal_norm_le_one hq0 hq1 hq_lam_pos
    have hτ_ne : (lam : ℂ) / ((q : ℂ) * w) ≠ 0 :=
      div_ne_zero (Complex.ofReal_ne_zero.mpr hlam.ne') (mul_ne_zero hq_ne hw_ne)
    have hth_eq : qThetaFn (q : ℂ) ((q : ℂ) ^ n * (lam : ℂ) / ((q : ℂ) * w)) =
        ((lam : ℂ) / ((q : ℂ) * w)) ^ (-n) * (q : ℂ) ^ (-(n * (n - 1) / 2)) *
          qThetaFn (q : ℂ) ((lam : ℂ) / ((q : ℂ) * w)) := by
      rw [mul_div_assoc, qThetaFn_qpow_mul hqnorm hq_ne n hτ_ne]
    have hnorm_τ : ‖(lam : ℂ) / ((q : ℂ) * w)‖ ^ n ≤ R ^ |n| := by
      have hτn : ‖(lam : ℂ) / ((q : ℂ) * w)‖ = lam / (q * ‖w‖) := by
        rw [norm_div, norm_mul, Complex.norm_real, Complex.norm_real,
          Real.norm_of_nonneg hlam.le, Real.norm_of_nonneg hq0.le]
      rw [hτn]
      rcases le_or_gt 0 n with hn | hn
      · have hle : lam / (q * ‖w‖) ≤ R := le_trans
          (div_le_div_of_nonneg_left hlam.le (mul_pos hq0 hr_min0)
            (mul_le_mul_of_nonneg_left (hw_lo w hw_cl) hq0.le)) (le_max_left _ _)
        rw [abs_of_nonneg hn, ← Int.toNat_of_nonneg hn, zpow_natCast, zpow_natCast]
        exact pow_le_pow_left₀ (by positivity) hle _
      · have hn_eq : n = -|n| := by rw [abs_of_neg hn, neg_neg]
        conv_lhs => rw [hn_eq]
        rw [zpow_neg, ← inv_zpow, ← Int.toNat_of_nonneg (abs_nonneg n), zpow_natCast,
          zpow_natCast]
        have hle : (lam / (q * ‖w‖))⁻¹ ≤ R := by
          rw [inv_div]
          exact le_trans (div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left (hw_hi w hw_cl) hq0.le) hlam.le) (le_max_right _ _)
        exact pow_le_pow_left₀ (by positivity) hle _
    have hth_inv_le :
        ‖qThetaFn (q : ℂ) ((lam : ℂ) / ((q : ℂ) * w))‖⁻¹ ≤ C_θ := hw_max hw_cl
    have h_inv_th :
        ‖qThetaFn (q : ℂ) ((q : ℂ) ^ n * (lam : ℂ) / ((q : ℂ) * w))‖⁻¹ =
        ‖qThetaFn (q : ℂ) ((lam : ℂ) / ((q : ℂ) * w))‖⁻¹ *
          (q ^ (n * (n - 1) / 2) * ‖(lam : ℂ) / ((q : ℂ) * w)‖ ^ n) := by
      rw [hth_eq, norm_mul, norm_mul, norm_zpow, norm_zpow, Complex.norm_real,
        Real.norm_of_nonneg hq0.le, zpow_neg, zpow_neg, mul_inv, mul_inv, inv_inv, inv_inv]
      ring
    dsimp [f]
    rw [norm_div, div_eq_mul_inv, h_inv_th]
    calc ‖(qPochhammerInf (-((q : ℂ) ^ n * (lam : ℂ))) (q : ℂ))⁻¹‖ *
          (‖qThetaFn (q : ℂ) ((lam : ℂ) / ((q : ℂ) * w))‖⁻¹ *
            (q ^ (n * (n - 1) / 2) * ‖(lam : ℂ) / ((q : ℂ) * w)‖ ^ n))
        ≤ 1 * (C_θ * (q ^ (n * (n - 1) / 2) * R ^ |n|)) := by gcongr
      _ = C_θ * (q ^ (n * (n - 1) / 2) * R ^ |n|) := one_mul _
  have hterm_diff : ∀ t : Finset ℤ,
      DifferentiableOn ℂ (fun w ↦ ∑ n ∈ t, f n w) (Metric.ball w₀ r₁) := fun t ↦ by
    refine DifferentiableOn.fun_sum fun n _ ↦ ?_
    refine DifferentiableOn.div (differentiableOn_const _) ?_ fun w hw ↦ ?_
    · refine (qThetaFn_differentiableOn_compl_zero hq0 hq1).comp ?_ fun w hw ↦ ?_
      · exact (differentiableOn_const _).div ((differentiableOn_const _).mul differentiableOn_id)
          fun w hw ↦ mul_ne_zero hq_ne (Complex.slitPlane_ne_zero (hcl_sub
            (Metric.ball_subset_closedBall hw)))
      · exact div_ne_zero
          (mul_ne_zero (zpow_ne_zero n hq_ne) (Complex.ofReal_ne_zero.mpr hlam.ne'))
          (mul_ne_zero hq_ne (Complex.slitPlane_ne_zero (hcl_sub
            (Metric.ball_subset_closedBall hw))))
    · have hmem : (q : ℂ) ^ n * (lam : ℂ) / ((q : ℂ) * w) ∈ Complex.slitPlane := by
        rw [mul_div_assoc, ← Complex.ofReal_zpow]
        exact slitPlane_mul_ofReal_pos_il (zpow_pos hq0 n)
          (htau_slit w (Metric.ball_subset_closedBall hw))
      exact qThetaFn_ne_zero_of_slitPlane hq0 hq1 hmem
  have hball_diff :
      DifferentiableOn ℂ (fun w ↦ ∑' n : ℤ, f n w) (Metric.ball w₀ r₁) :=
    hunif.differentiableOn (Eventually.of_forall hterm_diff) Metric.isOpen_ball
  exact (hball_diff.differentiableAt (Metric.ball_mem_nhds w₀ hr₁0)).differentiableWithinAt

private lemma ySolTheta_sub_uKumMeromDiscrete_zero_zero_ofReal_lam {q lam : ℝ} (hq0 : 0 < q)
    (hq1 : q < 1) (hlam : 0 < lam) {w : ℂ} (hw : 0 < w.im) :
    uKumMeromTheta q 0 0 ((q : ℂ) * w) - uKumMeromDiscrete q (lam : ℂ) 0 0 ((q : ℂ) * w) =
      (qPochhammerInf (q : ℂ) (q : ℂ))⁻¹ *
        (uSol (q : ℂ) (twoPhi0ACoeff 0 0) (twoPhi0BCoeff 0 0) w /
          qThetaFn (q : ℂ) (-(q : ℂ) ^ 2 * w)) *
        pUniversalD q w (lam : ℂ) := by
  have hq_ne := q_ne_zero_il hq0
  let H : Set ℂ := {ζ : ℂ | 0 < ζ.im}
  have hH_open : IsOpen H := isOpen_lt continuous_const Complex.continuous_im
  have hH_conv : Convex ℝ H := convex_halfSpace_im_gt 0
  have hH_slit : H ⊆ Complex.slitPlane := fun ζ hζ ↦
    Complex.mem_slitPlane_iff.mpr (Or.inr hζ.ne')
  have hH_ne0 : ∀ ζ ∈ H, ζ ≠ 0 := fun ζ hζ h0 ↦ by
    rw [h0] at hζ; simp [H] at hζ
  have hH_th : ∀ ζ ∈ H, qThetaFn (q : ℂ) (-(q : ℂ) ^ 2 * ζ) ≠ 0 := fun ζ hζ ↦ by
    refine qThetaFn_ne_zero_il hq0 hq1
      (mul_ne_zero (neg_ne_zero.mpr (pow_ne_zero 2 hq_ne)) (hH_ne0 ζ hζ)) fun k hk ↦ ?_
    have him := congrArg Complex.im hk
    simp only [Complex.neg_im, Complex.mul_im, ← Complex.ofReal_pow, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, add_zero, ← Complex.ofReal_zpow, Complex.neg_re, neg_zero]
      at him
    have : 0 < q ^ 2 * ζ.im := mul_pos (sq_pos_of_pos hq0) hζ
    linarith
  have hH_lam_div : ∀ ζ ∈ H, (lam : ℂ) / ζ ∈ Complex.slitPlane := fun ζ hζ ↦ by
    rw [div_eq_mul_inv]
    exact slitPlane_mul_ofReal_pos_il hlam (inv_mem_slitPlane_il (hH_slit hζ))
  have hf_an : AnalyticOnNhd ℂ
      (fun ζ ↦ uKumMeromTheta q 0 0 ((q : ℂ) * ζ) -
        uKumMeromDiscrete q (lam : ℂ) 0 0 ((q : ℂ) * ζ)) H :=
    ((analyticOnNhd_uKumMeromTheta_zero_zero hq0 hq1).mono hH_slit).sub
      ((analyticOnNhd_uKumMeromDiscrete_zero_zero_w hq0 hq1 hlam).mono hH_slit)
  have hu_an : AnalyticOnNhd ℂ (uSol (q : ℂ) (twoPhi0ACoeff 0 0) (twoPhi0BCoeff 0 0)) H := by
    have heq : uSol (q : ℂ) (twoPhi0ACoeff 0 0) (twoPhi0BCoeff 0 0) = fun ζ : ℂ ↦
        ∑' n : ℕ, (q : ℂ) ^ (n ^ 2 + 2 * n) / qPochhammer (q : ℂ) (q : ℂ) n * ζ ^ n := by
      ext ζ; rw [uSol_def]; exact tsum_congr fun n ↦ by rw [dCoeff_twoPhi0_zero_zero hq0 hq1 n]
    rw [heq]
    have hdiff : Differentiable ℂ (fun ζ : ℂ ↦ ∑' n : ℕ,
        (q : ℂ) ^ (n ^ 2 + 2 * n) / qPochhammer (q : ℂ) (q : ℂ) n * ζ ^ n) :=
        fun ζ₀ ↦ by
      have hqp_pos : 0 < qPochhammerInf q q := qPochhammerInf_self_pos hq0.le hq1
      have hqp_bd : ∀ n : ℕ,
          qPochhammerInf q q ≤ ‖qPochhammer (q : ℂ) (q : ℂ) n‖ := fun n ↦ by
        have hnn := qPochhammer_self_nonneg_il hq0.le hq1 n
        have hc : qPochhammer (q : ℂ) (q : ℂ) n = ((qPochhammer q q n : ℝ) : ℂ) := by
          clear hnn
          induction n with
          | zero => simp
          | succ k ih =>
            rw [TauCeti.qPochhammer_succ, TauCeti.qPochhammer_succ, ih]; push_cast; rfl
        rw [hc, Complex.norm_real, Real.norm_of_nonneg hnn]
        exact qPochhammerInf_le_qPochhammer_il hq0.le hq1 n
      have hsum : Summable fun n : ℕ ↦ ‖(q : ℂ) ^ (n ^ 2 + 2 * n) /
          qPochhammer (q : ℂ) (q : ℂ) n‖ * (‖ζ₀‖ + 1) ^ n := by
        set R : ℝ := ‖ζ₀‖ + 1
        obtain ⟨N, hN⟩ : ∃ N : ℕ, q ^ N * R ≤ 1 / 2 := by
          have hlim : Tendsto (fun k : ℕ ↦ q ^ k * R) atTop (𝓝 (0 * R)) :=
            (tendsto_pow_atTop_nhds_zero_of_lt_one hq0.le hq1).mul_const R
          rw [zero_mul] at hlim
          exact (hlim.eventually (ge_mem_nhds (by norm_num))).exists
        have hgeom : Summable fun k : ℕ ↦
            ((qPochhammerInf q q)⁻¹ * R ^ N) * (1 / 2 : ℝ) ^ k :=
          (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
        rw [← summable_nat_add_iff N]
        refine hgeom.of_nonneg_of_le (fun _ ↦ by positivity) fun k ↦ ?_
        set m : ℕ := k + N
        rw [norm_div, norm_pow, Complex.norm_real, Real.norm_of_nonneg hq0.le]
        have hpow_le : q ^ (m ^ 2 + 2 * m) ≤ (q ^ N) ^ k := by
          rw [← pow_mul]
          refine pow_le_pow_of_le_one hq0.le hq1.le ?_
          dsimp [m]; nlinarith
        have hqp_inv :
            (‖qPochhammer (q : ℂ) (q : ℂ) m‖)⁻¹ ≤ (qPochhammerInf q q)⁻¹ :=
          inv_anti₀ hqp_pos (hqp_bd m)
        have hRm : R ^ m = R ^ k * R ^ N := by dsimp [m]; rw [pow_add]
        rw [div_eq_mul_inv]
        calc q ^ (m ^ 2 + 2 * m) * (‖qPochhammer (q : ℂ) (q : ℂ) m‖)⁻¹ * R ^ m
            ≤ (q ^ N) ^ k * (qPochhammerInf q q)⁻¹ * (R ^ k * R ^ N) := by
              rw [← hRm]; gcongr
          _ = ((qPochhammerInf q q)⁻¹ * R ^ N) * (q ^ N * R) ^ k := by rw [mul_pow]; ring
          _ ≤ ((qPochhammerInf q q)⁻¹ * R ^ N) * (1 / 2 : ℝ) ^ k := by gcongr
      have hunif := tendstoUniformlyOn_tsum hsum (s := Metric.ball ζ₀ 1) (f := fun n ζ ↦
          (q : ℂ) ^ (n ^ 2 + 2 * n) / qPochhammer (q : ℂ) (q : ℂ) n * ζ ^ n)
        fun n ζ hζ ↦ by
          rw [norm_mul, norm_pow]
          have hd : ‖ζ - ζ₀‖ < 1 := by simpa [Metric.mem_ball, dist_eq_norm] using hζ
          have hζ_le : ‖ζ‖ ≤ ‖ζ₀‖ + 1 := by
            have := norm_le_insert' ζ ζ₀; linarith
          gcongr
      have hball : DifferentiableOn ℂ (fun ζ ↦ ∑' n : ℕ,
          (q : ℂ) ^ (n ^ 2 + 2 * n) / qPochhammer (q : ℂ) (q : ℂ) n * ζ ^ n)
          (Metric.ball ζ₀ 1) :=
        hunif.differentiableOn (Eventually.of_forall fun s ↦
          (Differentiable.fun_sum fun n _ ↦ by fun_prop).differentiableOn) Metric.isOpen_ball
      exact hball.differentiableAt (Metric.ball_mem_nhds ζ₀ one_pos)
    exact (hdiff.differentiableOn.analyticOnNhd isOpen_univ).mono (Set.subset_univ _)
  have hθ_an : AnalyticOnNhd ℂ (fun ζ : ℂ ↦ qThetaFn (q : ℂ) (-(q : ℂ) ^ 2 * ζ)) H :=
    ((qThetaFn_differentiableOn_compl_zero hq0 hq1).comp
      ((differentiableOn_const _).mul differentiableOn_id) fun ζ hζ ↦
      mul_ne_zero (neg_ne_zero.mpr (pow_ne_zero 2 hq_ne)) (hH_ne0 ζ hζ)).analyticOnNhd hH_open
  have hp_an : AnalyticOnNhd ℂ (fun ζ : ℂ ↦ pUniversalD q ζ (lam : ℂ)) H := by
    have heq : (fun ζ : ℂ ↦ pUniversalD q ζ (lam : ℂ)) = fun ζ : ℂ ↦
        (lam : ℂ) * deriv (qThetaFn (q : ℂ)) (lam : ℂ) / qThetaFn (q : ℂ) (lam : ℂ) -
          (lam : ℂ) * deriv (qThetaFn (q : ℂ)) ((lam : ℂ) / ζ) /
            (ζ * qThetaFn (q : ℂ) ((lam : ℂ) / ζ)) +
          Complex.log ζ / (Real.log q : ℂ) :=
      funext fun ζ ↦ pUniversalD_def q ζ (lam : ℂ)
    rw [heq]
    have hθ_an_all : AnalyticOnNhd ℂ (qThetaFn (q : ℂ)) {0}ᶜ :=
      (qThetaFn_differentiableOn_compl_zero hq0 hq1).analyticOnNhd isOpen_compl_singleton
    have hθ'_diff : DifferentiableOn ℂ (deriv (qThetaFn (q : ℂ))) {0}ᶜ :=
      fun ζ hζ ↦ (hθ_an_all ζ hζ).deriv.differentiableAt.differentiableWithinAt
    have hcomp1 :
        DifferentiableOn ℂ (fun ζ : ℂ ↦ deriv (qThetaFn (q : ℂ)) ((lam : ℂ) / ζ)) H :=
      hθ'_diff.comp ((differentiableOn_const _).div differentiableOn_id hH_ne0) fun ζ hζ ↦
        div_ne_zero (Complex.ofReal_ne_zero.mpr hlam.ne') (hH_ne0 ζ hζ)
    have hcomp2 :
        DifferentiableOn ℂ (fun ζ : ℂ ↦ qThetaFn (q : ℂ) ((lam : ℂ) / ζ)) H :=
      (qThetaFn_differentiableOn_compl_zero hq0 hq1).comp
        ((differentiableOn_const _).div differentiableOn_id hH_ne0) fun ζ hζ ↦
        div_ne_zero (Complex.ofReal_ne_zero.mpr hlam.ne') (hH_ne0 ζ hζ)
    have hlog_diff : DifferentiableOn ℂ Complex.log H := fun ζ hζ ↦
      (Complex.hasDerivAt_log (hH_slit hζ)).differentiableAt.differentiableWithinAt
    refine DifferentiableOn.analyticOnNhd ?_ hH_open
    refine (DifferentiableOn.sub (differentiableOn_const _) ?_).add (hlog_diff.div_const _)
    refine ((differentiableOn_const _).mul hcomp1).div (differentiableOn_id.mul hcomp2)
      fun ζ hζ ↦ mul_ne_zero (hH_ne0 ζ hζ)
        (qThetaFn_ne_zero_of_slitPlane hq0 hq1 (hH_lam_div ζ hζ))
  have hg_an : AnalyticOnNhd ℂ (fun ζ : ℂ ↦
      (qPochhammerInf (q : ℂ) (q : ℂ))⁻¹ *
        (uSol (q : ℂ) (twoPhi0ACoeff 0 0) (twoPhi0BCoeff 0 0) ζ /
          qThetaFn (q : ℂ) (-(q : ℂ) ^ 2 * ζ)) *
        pUniversalD q ζ (lam : ℂ)) H :=
    AnalyticOnNhd.mul (AnalyticOnNhd.mul analyticOnNhd_const (hu_an.div hθ_an hH_th)) hp_an
  obtain ⟨M, hM, D, hD, hsum⟩ := exists_bound_sum_dCoeff_mul_alphaCoeff hq0 hq1 one_pos one_pos
    (fun m ↦ (norm_twoPhi0ACoeff_le 0 0 m).trans_eq (by simp))
    (fun m ↦ (norm_twoPhi0BCoeff_le 0 0 m).trans_eq (by simp))
  let ζ₀ : ℂ := ((q / (2 * D) : ℝ) : ℂ) * Complex.I
  have hζ₀_im : ζ₀.im = q / (2 * D) := by
    dsimp [ζ₀]
    rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
    ring
  have hζ₀_mem : ζ₀ ∈ H := by dsimp [H]; rw [hζ₀_im]; positivity
  have hζ₀_rad : ‖ζ₀‖ < q / D := by
    rw [norm_mul, Complex.norm_real, Complex.norm_I, mul_one,
      Real.norm_of_nonneg (by positivity : 0 ≤ q / (2 * D)),
      div_lt_div_iff_of_pos_left hq0 (by positivity) hD]
    linarith
  have hopen_ball : IsOpen (H ∩ Metric.ball 0 (q / D)) := hH_open.inter Metric.isOpen_ball
  have hζ₀_in : ζ₀ ∈ H ∩ Metric.ball 0 (q / D) :=
    ⟨hζ₀_mem, by simpa [Metric.mem_ball, dist_zero_right] using hζ₀_rad⟩
  have hev : (fun ζ ↦ uKumMeromTheta q 0 0 ((q : ℂ) * ζ) -
        uKumMeromDiscrete q (lam : ℂ) 0 0 ((q : ℂ) * ζ)) =ᶠ[𝓝 ζ₀]
      fun ζ ↦ (qPochhammerInf (q : ℂ) (q : ℂ))⁻¹ *
        (uSol (q : ℂ) (twoPhi0ACoeff 0 0) (twoPhi0BCoeff 0 0) ζ /
          qThetaFn (q : ℂ) (-(q : ℂ) ^ 2 * ζ)) *
        pUniversalD q ζ (lam : ℂ) := by
    filter_upwards [hopen_ball.mem_nhds hζ₀_in] with ζ hζ
    have hζ_H : ζ ∈ H := hζ.1
    have hζ_rad : ‖ζ‖ < q / D := by simpa [Metric.mem_ball, dist_zero_right] using hζ.2
    have hζ_q : ∀ k : ℤ, ζ ≠ (q : ℂ) ^ k := fun k hk ↦ by
      have him := congrArg Complex.im hk
      rw [← Complex.ofReal_zpow, Complex.ofReal_im] at him
      have h_im : 0 < ζ.im := hζ_H
      linarith
    have hlam0 : (lam : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hlam.ne'
    have hlam_p : ∀ m : ℤ, (lam : ℂ) ≠ -((q : ℂ) ^ m) :=
      slitPlane_ne_neg_qpow hq0 (Complex.mem_slitPlane_iff.mpr (Or.inl (by simpa using hlam)))
    have hζ_p : ∀ k : ℤ, (lam : ℂ) / ((q : ℂ) * ζ) ≠ -((q : ℂ) ^ k) :=
      slitPlane_ne_neg_qpow hq0 (by
        rw [div_eq_mul_inv]
        exact slitPlane_mul_ofReal_pos_il hlam
          (inv_mem_slitPlane_il (slitPlane_mul_ofReal_pos_il hq0 (hH_slit hζ_H))))
    have hdiff := ySolTheta_sub_ySolDiscrete hq0 hq1 hlam0 hlam_p hM.le hD hsum
      (hH_slit hζ_H) hζ_q (slitPlane_ne_neg_qpow hq0 (hH_lam_div ζ hζ_H)) hζ_rad
    rw [uKumMeromTheta_eq_ySolTheta hq0 hq1 hM.le hD 0 0 hsum (hH_slit hζ_H) hζ_rad,
      uKumMeromDiscrete_eq_ySolDiscrete hq0 hq1 hM.le hD hlam0 hlam_p 0 0 hsum
        (hH_ne0 ζ hζ_H) hζ_p hζ_rad,
      hdiff, stokesMult_twoPhi0 hq0 hq1 0 0, TauCeti.qPochhammerInf_zero_left, mul_one, one_div]
  exact hf_an.eqOn_of_preconnected_of_eventuallyEq hg_an hH_conv.isPreconnected hζ₀_mem hev hw

private noncomputable def ismailLiLamDomain (q : ℝ) (w : ℂ) : Set ℂ :=
  {lam : ℂ | lam ≠ 0 ∧ (∀ m : ℤ, lam ≠ -((q : ℂ) ^ m)) ∧
    (∀ m : ℤ, lam ≠ -((q : ℂ) ^ m * ((q : ℂ) * w)))}

private lemma isOpen_compl_qpow_orbit {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {a : ℂ}
    (ha : a ≠ 0) :
    IsOpen {lam : ℂ | lam ≠ 0 ∧ ∀ m : ℤ, lam ≠ (q : ℂ) ^ m * a} := by
  rw [Metric.isOpen_iff]
  intro lam₀ hlam₀
  have hnorm0 : 0 < ‖lam₀‖ := norm_pos_iff.mpr hlam₀.1
  have hanorm : 0 < ‖a‖ := norm_pos_iff.mpr ha
  obtain ⟨M₁, hM₁⟩ : ∃ M₁ : ℕ, q ^ M₁ * ‖a‖ < ‖lam₀‖ / 2 := by
    have hlim : Tendsto (fun k : ℕ ↦ q ^ k * ‖a‖) atTop (𝓝 (0 * ‖a‖)) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one hq0.le hq1).mul_const _
    rw [zero_mul] at hlim
    exact (hlim.eventually (gt_mem_nhds (half_pos hnorm0))).exists
  obtain ⟨M₂, hM₂⟩ : ∃ M₂ : ℕ, q ^ M₂ * (2 * ‖lam₀‖) < ‖a‖ := by
    have hlim : Tendsto (fun k : ℕ ↦ q ^ k * (2 * ‖lam₀‖)) atTop
        (𝓝 (0 * (2 * ‖lam₀‖))) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one hq0.le hq1).mul_const _
    rw [zero_mul] at hlim
    exact (hlim.eventually (gt_mem_nhds hanorm)).exists
  set M : ℕ := max M₁ M₂
  have hU_open : IsOpen (Metric.ball lam₀ (‖lam₀‖ / 2) ∩
      ⋂ m ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), ({(q : ℂ) ^ m * a} : Set ℂ)ᶜ) :=
    Metric.isOpen_ball.inter (isOpen_biInter_finset fun _ _ ↦ isClosed_singleton.isOpen_compl)
  have hlam₀_mem : lam₀ ∈ Metric.ball lam₀ (‖lam₀‖ / 2) ∩
      ⋂ m ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), ({(q : ℂ) ^ m * a} : Set ℂ)ᶜ :=
    ⟨Metric.mem_ball_self (half_pos hnorm0), Set.mem_iInter₂.mpr fun m _ ↦ hlam₀.2 m⟩
  obtain ⟨ε, hε0, hε_sub⟩ := Metric.isOpen_iff.mp hU_open lam₀ hlam₀_mem
  refine ⟨ε, hε0, fun lam hlam ↦ ?_⟩
  have hmem := hε_sub hlam
  have hball : ‖lam - lam₀‖ < ‖lam₀‖ / 2 := by
    simpa [Metric.mem_ball, dist_eq_norm] using hmem.1
  have hlam_lo : ‖lam₀‖ / 2 < ‖lam‖ := by
    have := norm_sub_norm_le lam₀ lam; rw [norm_sub_rev] at this; linarith
  have hlam_hi : ‖lam‖ < (3 / 2 : ℝ) * ‖lam₀‖ := by
    have := norm_le_insert' lam lam₀; linarith
  refine ⟨norm_ne_zero_iff.mp (by linarith), fun m hm ↦ ?_⟩
  by_cases hm_lo : -(M : ℤ) ≤ m
  · by_cases hm_hi : m ≤ (M : ℤ)
    · exact Set.mem_iInter₂.mp hmem.2 m (Finset.mem_Icc.mpr ⟨hm_lo, hm_hi⟩) hm
    · have hq_le : q ^ m ≤ q ^ (M₁ : ℤ) :=
        zpow_le_zpow_right_of_le_one₀ hq0 hq1.le (by omega)
      have hnm := congrArg norm hm
      rw [norm_mul, norm_zpow, Complex.norm_real, Real.norm_of_nonneg hq0.le] at hnm
      rw [zpow_natCast] at hq_le
      have hle : ‖lam‖ ≤ q ^ M₁ * ‖a‖ := by
        rw [hnm]; exact mul_le_mul_of_nonneg_right hq_le hanorm.le
      linarith
  · have hq_ge : q ^ (-(M₂ : ℤ)) ≤ q ^ m :=
      zpow_le_zpow_right_of_le_one₀ hq0 hq1.le (by omega)
    have hnm := congrArg norm hm
    rw [norm_mul, norm_zpow, Complex.norm_real, Real.norm_of_nonneg hq0.le] at hnm
    rw [zpow_neg, zpow_natCast] at hq_ge
    have h2 : 2 * ‖lam₀‖ < (q ^ M₂)⁻¹ * ‖a‖ := by
      rw [inv_mul_eq_div, lt_div_iff₀ (pow_pos hq0 M₂), mul_comm]; exact hM₂
    have hge : 2 * ‖lam₀‖ < ‖lam‖ := by
      rw [hnm]; exact h2.trans_le (mul_le_mul_of_nonneg_right hq_ge hanorm.le)
    linarith

private lemma isOpen_ismailLiLamDomain {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {w : ℂ}
    (hw : w ≠ 0) : IsOpen (ismailLiLamDomain q w) := by
  have h1 := isOpen_compl_qpow_orbit hq0 hq1 (by norm_num : (-1 : ℂ) ≠ 0)
  have h2 := isOpen_compl_qpow_orbit hq0 hq1 (neg_ne_zero.mpr (mul_ne_zero (q_ne_zero_il hq0) hw))
  have heq : ismailLiLamDomain q w =
      {lam : ℂ | lam ≠ 0 ∧ ∀ m : ℤ, lam ≠ (q : ℂ) ^ m * (-1)} ∩
      {lam : ℂ | lam ≠ 0 ∧ ∀ m : ℤ, lam ≠ (q : ℂ) ^ m * (-((q : ℂ) * w))} := by
    ext lam
    simp only [ismailLiLamDomain, Set.mem_inter_iff, Set.mem_ofPred_eq]
    exact ⟨fun ⟨h0, h1, h2⟩ ↦ ⟨⟨h0, fun m hm ↦ h1 m (by simpa using hm)⟩,
        ⟨h0, fun m hm ↦ h2 m (by simpa [mul_neg, neg_mul] using hm)⟩⟩,
      fun ⟨⟨h0, h1⟩, ⟨_, h2⟩⟩ ↦ ⟨h0, fun m hm ↦ h1 m (by simpa using hm),
        fun m hm ↦ h2 m (by simpa [mul_neg, neg_mul] using hm)⟩⟩
  rw [heq]; exact h1.inter h2

private lemma analyticOnNhd_uKumMeromDiscrete_zero_zero_lam {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    {w : ℂ} (hw : w ≠ 0) :
    AnalyticOnNhd ℂ (fun lam : ℂ ↦ uKumMeromDiscrete q lam 0 0 ((q : ℂ) * w))
      (ismailLiLamDomain q w) := by
  have hq_ne := q_ne_zero_il hq0
  have hqnorm := q_norm_lt_one_il hq0 hq1
  have hS_open := isOpen_ismailLiLamDomain hq0 hq1 hw
  refine DifferentiableOn.analyticOnNhd (fun lam₀ hlam₀ ↦ ?_) hS_open
  obtain ⟨r, hr0, hr_sub⟩ := Metric.isOpen_iff.mp hS_open lam₀ hlam₀
  have hlam₀_norm : 0 < ‖lam₀‖ := norm_pos_iff.mpr hlam₀.1
  set r₁ : ℝ := min (r / 2) (‖lam₀‖ / 2)
  have hr₁0 : 0 < r₁ := lt_min (half_pos hr0) (half_pos hlam₀_norm)
  have hcl_sub : Metric.closedBall lam₀ r₁ ⊆ ismailLiLamDomain q w :=
    (Metric.closedBall_subset_ball (lt_of_le_of_lt (min_le_left _ _) (half_lt_self hr0))).trans
      hr_sub
  have hcl_comp : IsCompact (Metric.closedBall lam₀ r₁) := isCompact_closedBall lam₀ r₁
  have hlam_lo :
      ∀ lam ∈ Metric.closedBall lam₀ r₁, (1 / 2 : ℝ) * ‖lam₀‖ ≤ ‖lam‖ := by
    intro lam hl
    have hd : ‖lam - lam₀‖ ≤ r₁ := by simpa [Metric.mem_closedBall, dist_eq_norm] using hl
    have hr₁_le : r₁ ≤ ‖lam₀‖ / 2 := min_le_right _ _
    have := norm_sub_norm_le lam₀ lam; rw [norm_sub_rev] at this; linarith
  have hlam_hi :
      ∀ lam ∈ Metric.closedBall lam₀ r₁, ‖lam‖ ≤ (3 / 2 : ℝ) * ‖lam₀‖ := by
    intro lam hl
    have hd : ‖lam - lam₀‖ ≤ r₁ := by simpa [Metric.mem_closedBall, dist_eq_norm] using hl
    have hr₁_le : r₁ ≤ ‖lam₀‖ / 2 := min_le_right _ _
    have := norm_le_insert' lam lam₀; linarith
  have hqw_ne : (q : ℂ) * w ≠ 0 := mul_ne_zero hq_ne hw
  have hcont_th : ContinuousOn
      (fun lam : ℂ ↦ ‖qThetaFn (q : ℂ) (lam / ((q : ℂ) * w))‖⁻¹)
      (Metric.closedBall lam₀ r₁) := by
    refine ContinuousOn.inv₀ ?_ fun lam hlam ↦ ?_
    · refine ((qThetaFn_differentiableOn_compl_zero hq0 hq1).continuousOn.comp
        (continuousOn_id.div_const _) fun lam hlam ↦
        div_ne_zero (hcl_sub hlam).1 hqw_ne).norm
    · rw [norm_ne_zero_iff]
      refine qThetaFn_ne_zero_il hq0 hq1 (div_ne_zero (hcl_sub hlam).1 hqw_ne) fun k hk ↦ ?_
      apply (hcl_sub hlam).2.2 k
      rw [div_eq_iff hqw_ne] at hk
      rw [hk, neg_mul]
  obtain ⟨lam_max, _, hlam_max⟩ :=
    hcl_comp.exists_isMaxOn ⟨lam₀, Metric.mem_closedBall_self hr₁0.le⟩ hcont_th
  set C_θ : ℝ := ‖qThetaFn (q : ℂ) (lam_max / ((q : ℂ) * w))‖⁻¹
  have hCθ_nn : 0 ≤ C_θ := by dsimp [C_θ]; positivity
  obtain ⟨N₀, hN₀⟩ :
      ∃ N₀ : ℕ, q ^ N₀ * ((3 / 2 : ℝ) * ‖lam₀‖) ≤ 1 / 2 := by
    have hlim : Tendsto (fun k : ℕ ↦ q ^ k * ((3 / 2 : ℝ) * ‖lam₀‖)) atTop
        (𝓝 (0 * ((3 / 2 : ℝ) * ‖lam₀‖))) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one hq0.le hq1).mul_const _
    rw [zero_mul] at hlim
    exact (hlim.eventually (ge_mem_nhds (by norm_num))).exists
  obtain ⟨M₁, hM₁⟩ : ∃ M₁ : ℕ, q ^ M₁ * 2 ≤ (1 / 2 : ℝ) * ‖lam₀‖ := by
    have hlim : Tendsto (fun k : ℕ ↦ q ^ k * (2 : ℝ)) atTop (𝓝 (0 * 2)) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one hq0.le hq1).mul_const 2
    rw [zero_mul] at hlim
    exact (hlim.eventually (ge_mem_nhds (by positivity))).exists
  let finProd : ℂ → ℝ := fun lam ↦
    ∏ m ∈ Finset.Ico (-(M₁ : ℤ)) (N₀ : ℤ), min (1 : ℝ) ‖1 + (q : ℂ) ^ m * lam‖
  have hfinProd_cont : ContinuousOn finProd (Metric.closedBall lam₀ r₁) := by
    classical
    change ContinuousOn (fun lam ↦ ∏ m ∈ Finset.Ico (-(M₁ : ℤ)) (N₀ : ℤ),
      min (1 : ℝ) ‖1 + (q : ℂ) ^ m * lam‖) (Metric.closedBall lam₀ r₁)
    induction (Finset.Ico (-(M₁ : ℤ)) (N₀ : ℤ)) using Finset.induction_on with
    | empty => simpa using continuousOn_const
    | insert a s has ih =>
      simp_rw [Finset.prod_insert has]
      exact (continuous_const.min
        ((continuous_const.add (continuous_const.mul continuous_id)).norm)).continuousOn.mul ih
  have hfinProd_pos :
      ∀ lam ∈ Metric.closedBall lam₀ r₁, 0 < finProd lam := fun lam hlam ↦ by
    refine Finset.prod_pos fun m _ ↦ lt_min one_pos (norm_pos_iff.mpr fun h0 ↦ ?_)
    have heq : lam = -((q : ℂ) ^ (-m)) := by
      have h1 : (q : ℂ) ^ m * lam = -1 := eq_neg_of_add_eq_zero_right h0
      calc lam = (q : ℂ) ^ (-m) * ((q : ℂ) ^ m * lam) := by
            rw [← mul_assoc, ← zpow_add₀ hq_ne, neg_add_cancel, zpow_zero, one_mul]
        _ = (q : ℂ) ^ (-m) * (-1) := by rw [h1]
        _ = -((q : ℂ) ^ (-m)) := by ring
    exact (hcl_sub hlam).2.1 (-m) heq
  obtain ⟨lam_min, hlam_min_mem, hlam_min⟩ :=
    hcl_comp.exists_isMinOn ⟨lam₀, Metric.mem_closedBall_self hr₁0.le⟩ hfinProd_cont
  set c_fin : ℝ := finProd lam_min
  have hc_fin_pos : 0 < c_fin := hfinProd_pos lam_min hlam_min_mem
  have hhalf_pos : 0 < qPochhammerInf (1 / 2 : ℝ) q := by
    have hqnorm_r : ‖q‖ < 1 := by simpa [Real.norm_of_nonneg hq0.le] using hq1
    have hne : qPochhammerInf (1 / 2 : ℝ) q ≠ 0 :=
      TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hqnorm_r (by norm_num)
    have hnn : 0 ≤ qPochhammerInf (1 / 2 : ℝ) q := by
      refine ge_of_tendsto (TauCeti.tendsto_qPochhammer hqnorm_r (1 / 2 : ℝ))
        (Eventually.of_forall fun n ↦ ?_)
      induction n with
      | zero => simp
      | succ k ih =>
        rw [TauCeti.qPochhammer_succ]
        have : q ^ k ≤ 1 := pow_le_one₀ hq0.le hq1.le
        exact mul_nonneg ih (by nlinarith)
    exact lt_of_le_of_ne hnn hne.symm
  set C_inf : ℝ := (c_fin * qPochhammerInf (1 / 2 : ℝ) q)⁻¹
  have hCinf_nn : 0 ≤ C_inf := by positivity
  have hqp_unif : ∀ (n : ℤ) {lam : ℂ}, lam ∈ Metric.closedBall lam₀ r₁ →
      ‖(qPochhammerInf (-((q : ℂ) ^ n * lam)) (q : ℂ))⁻¹‖ ≤ C_inf :=
      fun n {lam} hlam ↦ by
    have hlow : c_fin * qPochhammerInf (1 / 2 : ℝ) q ≤
        ‖qPochhammerInf (-((q : ℂ) ^ n * lam)) (q : ℂ)‖ := by
      by_cases hn : (N₀ : ℤ) ≤ n
      · have hnorm_le : ‖-((q : ℂ) ^ n * lam)‖ ≤ 1 / 2 := by
          rw [norm_neg, norm_mul, norm_zpow, Complex.norm_real, Real.norm_of_nonneg hq0.le]
          have hq_le : q ^ n ≤ q ^ (N₀ : ℤ) := zpow_le_zpow_right_of_le_one₀ hq0 hq1.le hn
          rw [zpow_natCast] at hq_le
          calc q ^ n * ‖lam‖ ≤ q ^ N₀ * ((3 / 2 : ℝ) * ‖lam₀‖) :=
                mul_le_mul hq_le (hlam_hi lam hlam) (norm_nonneg _) (pow_nonneg hq0.le N₀)
            _ ≤ 1 / 2 := hN₀
        have hc_le_one : c_fin ≤ 1 :=
          (prod_unit_le_one_il _ _ (fun _ _ ↦ le_min zero_le_one (norm_nonneg _))
            fun _ _ ↦ min_le_left _ _).2
        calc c_fin * qPochhammerInf (1 / 2 : ℝ) q
            ≤ 1 * qPochhammerInf (1 / 2 : ℝ) q := by gcongr
          _ = qPochhammerInf (1 / 2 : ℝ) q := one_mul _
          _ ≤ ‖qPochhammerInf (-((q : ℂ) ^ n * lam)) (q : ℂ)‖ :=
              qPochhammerInf_half_le_norm hq0 hq1 hnorm_le
      · push Not at hn
        set K : ℕ := ((N₀ : ℤ) - n).toNat
        have hK : n + (K : ℤ) = N₀ := by dsimp [K]; omega
        have hsplit := TauCeti.qPochhammerInf_eq_qPochhammer_mul hqnorm (-((q : ℂ) ^ n * lam)) K
        have hargK :
            -((q : ℂ) ^ n * lam) * (q : ℂ) ^ K = -((q : ℂ) ^ (N₀ : ℤ) * lam) := by
          rw [← zpow_natCast (q : ℂ) K, neg_mul]; congr 1
          calc (q : ℂ) ^ n * lam * (q : ℂ) ^ (K : ℤ)
              = (q : ℂ) ^ (n + (K : ℤ)) * lam := by rw [zpow_add₀ hq_ne]; ring
            _ = (q : ℂ) ^ (N₀ : ℤ) * lam := by rw [hK]
        rw [hsplit, hargK, norm_mul]
        have hnorm_N0 : ‖-((q : ℂ) ^ (N₀ : ℤ) * lam)‖ ≤ 1 / 2 := by
          rw [norm_neg, norm_mul, norm_zpow, Complex.norm_real, Real.norm_of_nonneg hq0.le,
            zpow_natCast]
          exact (mul_le_mul_of_nonneg_left (hlam_hi lam hlam)
            (pow_nonneg hq0.le N₀)).trans hN₀
        have htail_ge := qPochhammerInf_half_le_norm hq0 hq1 hnorm_N0
        have hprod_eq : ‖qPochhammer (-((q : ℂ) ^ n * lam)) (q : ℂ) K‖ =
            ∏ j ∈ Finset.range K, ‖1 + (q : ℂ) ^ (n + (j : ℤ)) * lam‖ := by
          clear htail_ge hsplit hargK
          induction K with
          | zero => simp
          | succ j ih =>
            rw [TauCeti.qPochhammer_succ, norm_mul, Finset.prod_range_succ, ih]
            congr 1
            rw [neg_mul, sub_neg_eq_add, ← zpow_natCast (q : ℂ) j,
              mul_comm ((q : ℂ) ^ n * lam), ← mul_assoc,
              mul_comm ((q : ℂ) ^ (j : ℤ)) ((q : ℂ) ^ n), ← zpow_add₀ hq_ne]
        have hIco_eq : ∏ j ∈ Finset.range K, ‖1 + (q : ℂ) ^ (n + (j : ℤ)) * lam‖ =
            ∏ m ∈ Finset.Ico n (N₀ : ℤ), ‖1 + (q : ℂ) ^ m * lam‖ := by
          refine Finset.prod_bij (fun j _ ↦ n + (j : ℤ)) ?_ ?_ ?_ fun _ _ ↦ rfl
          · intro j hj; rw [Finset.mem_range] at hj; rw [Finset.mem_Ico]; omega
          · intro a _ b _ hab; omega
          · intro m hm; rw [Finset.mem_Ico] at hm
            exact ⟨(m - n).toNat, Finset.mem_range.mpr (by omega), by omega⟩
        have hprod_ge :
            c_fin ≤ ∏ m ∈ Finset.Ico n (N₀ : ℤ), ‖1 + (q : ℂ) ^ m * lam‖ := by
          let g_fac : ℤ → ℝ := fun m ↦ min (1 : ℝ) ‖1 + (q : ℂ) ^ m * lam‖
          have hg_le :
              ∀ m : ℤ, g_fac m ≤ ‖1 + (q : ℂ) ^ m * lam‖ := fun m ↦ min_le_right _ _
          have hg_le1 : ∀ m : ℤ, g_fac m ≤ 1 := fun m ↦ min_le_left _ _
          have hg_nn : ∀ m : ℤ, 0 ≤ g_fac m := fun m ↦ le_min zero_le_one (norm_nonneg _)
          have hg_one : ∀ m : ℤ, m < -(M₁ : ℤ) → g_fac m = 1 := fun m hm ↦ by
            refine min_eq_left ?_
            have hq_ge : q ^ (-(M₁ : ℤ)) ≤ q ^ m :=
              zpow_le_zpow_right_of_le_one₀ hq0 hq1.le (by omega)
            have h2_le : 2 ≤ q ^ m * ‖lam‖ := by
              rw [zpow_neg, zpow_natCast] at hq_ge
              have h1 : 2 ≤ (q ^ M₁)⁻¹ * ((1 / 2 : ℝ) * ‖lam₀‖) := by
                rw [inv_mul_eq_div, le_div_iff₀ (pow_pos hq0 M₁), mul_comm]; exact hM₁
              exact h1.trans (mul_le_mul hq_ge (hlam_lo lam hlam) (by positivity)
                (zpow_pos hq0 m).le)
            have hsub := norm_sub_norm_le ((q : ℂ) ^ m * lam) (-1 : ℂ)
            rw [sub_neg_eq_add, add_comm, norm_neg, norm_one, norm_mul, norm_zpow,
              Complex.norm_real, Real.norm_of_nonneg hq0.le] at hsub
            linarith
          calc c_fin ≤ finProd lam := hlam_min hlam
            _ = ∏ m ∈ Finset.Ico (-(M₁ : ℤ)) (N₀ : ℤ), g_fac m := rfl
            _ = ∏ m ∈ Finset.Ico (min n (-(M₁ : ℤ))) (N₀ : ℤ), g_fac m := by
                by_cases hmn : n ≤ -(M₁ : ℤ)
                · rw [min_eq_left hmn]
                  have hsub :
                      Finset.Ico (-(M₁ : ℤ)) (N₀ : ℤ) ⊆ Finset.Ico n (N₀ : ℤ) :=
                    Finset.Ico_subset_Ico hmn le_rfl
                  rw [← Finset.prod_sdiff hsub]
                  have hones : ∏ m ∈
                      Finset.Ico n (N₀ : ℤ) \ Finset.Ico (-(M₁ : ℤ)) (N₀ : ℤ),
                      g_fac m = 1 := Finset.prod_eq_one fun m hm ↦ by
                    rw [Finset.mem_sdiff, Finset.mem_Ico, Finset.mem_Ico] at hm
                    exact hg_one m (by omega)
                  rw [hones, one_mul]
                · push Not at hmn; rw [min_eq_right hmn.le]
            _ ≤ ∏ m ∈ Finset.Ico n (N₀ : ℤ), g_fac m := by
                have hsub : Finset.Ico n (N₀ : ℤ) ⊆
                    Finset.Ico (min n (-(M₁ : ℤ))) (N₀ : ℤ) :=
                  Finset.Ico_subset_Ico (min_le_left _ _) le_rfl
                rw [← Finset.prod_sdiff hsub]
                have hle1 : ∏ m ∈ Finset.Ico (min n (-(M₁ : ℤ))) (N₀ : ℤ) \
                    Finset.Ico n (N₀ : ℤ), g_fac m ≤ 1 :=
                  (prod_unit_le_one_il _ _ (fun m _ ↦ hg_nn m) fun m _ ↦ hg_le1 m).2
                exact mul_le_of_le_one_left (Finset.prod_nonneg fun m _ ↦ hg_nn m) hle1
            _ ≤ ∏ m ∈ Finset.Ico n (N₀ : ℤ), ‖1 + (q : ℂ) ^ m * lam‖ := by
                classical
                induction (Finset.Ico n (N₀ : ℤ)) using Finset.induction_on with
                | empty => simp
                | insert a s has ih =>
                  rw [Finset.prod_insert has, Finset.prod_insert has]
                  exact mul_le_mul (hg_le a) ih (Finset.prod_nonneg fun m _ ↦ hg_nn m)
                    (norm_nonneg _)
        rw [hprod_eq, hIco_eq]
        exact mul_le_mul hprod_ge htail_ge hhalf_pos.le
          (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _)
    rw [norm_inv]
    exact inv_le_of_inv_le₀ (by positivity) (by simpa [C_inf, inv_inv] using hlow)
  set R : ℝ := max (((3 / 2 : ℝ) * ‖lam₀‖) / (q * ‖w‖))
    (q * ‖w‖ / ((1 / 2 : ℝ) * ‖lam₀‖))
  have hR_pos : 0 < R := lt_max_iff.mpr (Or.inl (by positivity))
  let f : ℤ → ℂ → ℂ := fun n lam ↦
    (qPochhammerInf (-((q : ℂ) ^ n * lam)) (q : ℂ))⁻¹ /
      qThetaFn (q : ℂ) ((q : ℂ) ^ n * lam / ((q : ℂ) * w))
  have heq_on : ∀ lam ∈ Metric.ball lam₀ r₁,
      uKumMeromDiscrete q lam 0 0 ((q : ℂ) * w) = ∑' n : ℤ, f n lam := fun lam hlam ↦
    uKumMeromDiscrete_zero_zero_eq_tsum hq0 hq1 (hcl_sub (Metric.ball_subset_closedBall hlam)).2.1
  have hunif : TendstoUniformlyOn (fun t : Finset ℤ ↦ fun lam ↦ ∑ n ∈ t, f n lam)
      (fun lam ↦ ∑' n : ℤ, f n lam) atTop (Metric.ball lam₀ r₁) := by
    refine tendstoUniformlyOn_tsum
      (u := fun n : ℤ ↦ C_inf * C_θ * (q ^ (n * (n - 1) / 2) * R ^ |n|))
      ((summable_qpow_tri_mul_abs hq0 hq1 hR_pos.le).mul_left (C_inf * C_θ))
      fun n lam hlam ↦ ?_
    have hlam_cl : lam ∈ Metric.closedBall lam₀ r₁ := Metric.ball_subset_closedBall hlam
    have hlam_S := hcl_sub hlam_cl
    have hτ_ne : lam / ((q : ℂ) * w) ≠ 0 := div_ne_zero hlam_S.1 hqw_ne
    have hth_eq : qThetaFn (q : ℂ) ((q : ℂ) ^ n * lam / ((q : ℂ) * w)) =
        (lam / ((q : ℂ) * w)) ^ (-n) * (q : ℂ) ^ (-(n * (n - 1) / 2)) *
          qThetaFn (q : ℂ) (lam / ((q : ℂ) * w)) := by
      rw [mul_div_assoc, qThetaFn_qpow_mul hqnorm hq_ne n hτ_ne]
    have hnorm_τ : ‖lam / ((q : ℂ) * w)‖ ^ n ≤ R ^ |n| := by
      have hτn : ‖lam / ((q : ℂ) * w)‖ = ‖lam‖ / (q * ‖w‖) := by
        rw [norm_div, norm_mul, Complex.norm_real, Real.norm_of_nonneg hq0.le]
      rw [hτn]
      rcases le_or_gt 0 n with hn | hn
      · have hle : ‖lam‖ / (q * ‖w‖) ≤ R := le_trans
          (div_le_div_of_nonneg_right (hlam_hi lam hlam_cl) (by positivity)) (le_max_left _ _)
        rw [abs_of_nonneg hn, ← Int.toNat_of_nonneg hn, zpow_natCast, zpow_natCast]
        exact pow_le_pow_left₀ (by positivity) hle _
      · have hn_eq : n = -|n| := by rw [abs_of_neg hn, neg_neg]
        conv_lhs => rw [hn_eq]
        rw [zpow_neg, ← inv_zpow, ← Int.toNat_of_nonneg (abs_nonneg n), zpow_natCast,
          zpow_natCast]
        have hle : (‖lam‖ / (q * ‖w‖))⁻¹ ≤ R := by
          rw [inv_div]
          exact le_trans (div_le_div_of_nonneg_left (by positivity) (by positivity)
            (hlam_lo lam hlam_cl)) (le_max_right _ _)
        exact pow_le_pow_left₀ (by positivity) hle _
    have hqp_le := hqp_unif n hlam_cl
    have hth_inv_le :
        ‖qThetaFn (q : ℂ) (lam / ((q : ℂ) * w))‖⁻¹ ≤ C_θ := hlam_max hlam_cl
    have h_inv_th : ‖qThetaFn (q : ℂ) ((q : ℂ) ^ n * lam / ((q : ℂ) * w))‖⁻¹ =
        ‖qThetaFn (q : ℂ) (lam / ((q : ℂ) * w))‖⁻¹ *
          (q ^ (n * (n - 1) / 2) * ‖lam / ((q : ℂ) * w)‖ ^ n) := by
      rw [hth_eq, norm_mul, norm_mul, norm_zpow, norm_zpow, Complex.norm_real,
        Real.norm_of_nonneg hq0.le, zpow_neg, zpow_neg, mul_inv, mul_inv, inv_inv, inv_inv]
      ring
    dsimp [f]
    rw [norm_div, div_eq_mul_inv, h_inv_th]
    calc ‖(qPochhammerInf (-((q : ℂ) ^ n * lam)) (q : ℂ))⁻¹‖ *
          (‖qThetaFn (q : ℂ) (lam / ((q : ℂ) * w))‖⁻¹ *
            (q ^ (n * (n - 1) / 2) * ‖lam / ((q : ℂ) * w)‖ ^ n))
        ≤ C_inf * (C_θ * (q ^ (n * (n - 1) / 2) * R ^ |n|)) := by gcongr
      _ = C_inf * C_θ * (q ^ (n * (n - 1) / 2) * R ^ |n|) := by ring
  have hterm_diff : ∀ t : Finset ℤ,
      DifferentiableOn ℂ (fun lam ↦ ∑ n ∈ t, f n lam) (Metric.ball lam₀ r₁) :=
      fun t ↦ by
    refine DifferentiableOn.fun_sum fun n _ ↦ ?_
    have hnum : DifferentiableOn ℂ
        (fun lam ↦ (qPochhammerInf (-((q : ℂ) ^ n * lam)) (q : ℂ))⁻¹)
        (Metric.ball lam₀ r₁) := by
      refine DifferentiableOn.inv ?_ fun lam hlam ↦ ?_
      · exact ((TauCeti.differentiable_qPochhammerInf_left hqnorm).comp
          (((differentiable_const _).mul differentiable_id).neg)).differentiableOn
      · refine TauCeti.qPochhammerInf_ne_zero hqnorm fun k hk ↦ ?_
        have hlam_S := hcl_sub (Metric.ball_subset_closedBall hlam)
        apply hlam_S.2.1 (-(k : ℤ) - n)
        rw [zpow_sub₀ hq_ne, zpow_neg, zpow_natCast]
        have hk' : -((q : ℂ) ^ n * lam) * (q : ℂ) ^ k = 1 := hk
        field_simp [zpow_ne_zero n hq_ne, pow_ne_zero k hq_ne] at hk' ⊢
        linear_combination -hk'
    have hden : DifferentiableOn ℂ
        (fun lam ↦ qThetaFn (q : ℂ) ((q : ℂ) ^ n * lam / ((q : ℂ) * w)))
        (Metric.ball lam₀ r₁) := by
      refine (qThetaFn_differentiableOn_compl_zero hq0 hq1).comp ?_ fun lam hlam ↦ ?_
      · exact ((differentiableOn_const _).mul differentiableOn_id).div_const _
      · exact div_ne_zero (mul_ne_zero (zpow_ne_zero n hq_ne)
          (hcl_sub (Metric.ball_subset_closedBall hlam)).1) hqw_ne
    refine hnum.div hden fun lam hlam ↦ ?_
    have hlam_S := hcl_sub (Metric.ball_subset_closedBall hlam)
    refine qThetaFn_ne_zero_il hq0 hq1
      (div_ne_zero (mul_ne_zero (zpow_ne_zero n hq_ne) hlam_S.1) hqw_ne) fun k hk ↦ ?_
    apply hlam_S.2.2 (k - n)
    rw [zpow_sub₀ hq_ne]
    field_simp [hqw_ne, zpow_ne_zero n hq_ne] at hk ⊢
    linear_combination hk
  have hball_diff :
      DifferentiableOn ℂ (fun lam ↦ ∑' n : ℤ, f n lam) (Metric.ball lam₀ r₁) :=
    hunif.differentiableOn (Eventually.of_forall hterm_diff) Metric.isOpen_ball
  exact ((hball_diff.congr heq_on).differentiableAt
    (Metric.ball_mem_nhds lam₀ hr₁0)).differentiableWithinAt

private lemma exp_image_strip_eq_sector {a b : ℝ} (hab : -Real.pi ≤ a) (_hba : a < b)
    (hb : b ≤ Real.pi) :
    Complex.exp '' {ζ : ℂ | a < ζ.im ∧ ζ.im < b} =
      {ζ : ℂ | ζ ≠ 0 ∧ a < ζ.arg ∧ ζ.arg < b} := by
  ext ζ
  simp only [Set.mem_image, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨z, ⟨hz1, hz2⟩, rfl⟩
    refine ⟨Complex.exp_ne_zero z, ?_⟩
    have hlog := Complex.log_exp (hab.trans_lt hz1) (hz2.trans_le hb).le
    have harg : (Complex.exp z).arg = z.im := by
      simpa [Complex.log_im] using congrArg Complex.im hlog
    rw [harg]; exact ⟨hz1, hz2⟩
  · rintro ⟨hζ0, hζ1, hζ2⟩
    refine ⟨Complex.log ζ, ?_, Complex.exp_log hζ0⟩
    simpa [Complex.log_im] using ⟨hζ1, hζ2⟩

private lemma isPreconnected_openSector_pair {a b : ℝ} (hab : -Real.pi ≤ a) (hba : a < b)
    (hb : b ≤ Real.pi) :
    IsPreconnected {ζ : ℂ | ζ ≠ 0 ∧ a < ζ.arg ∧ ζ.arg < b} := by
  rw [← exp_image_strip_eq_sector hab hba hb]
  have hconv : Convex ℝ {ζ : ℂ | a < ζ.im ∧ ζ.im < b} :=
    (convex_halfSpace_im_gt a).inter (convex_halfSpace_im_lt b)
  exact hconv.isPreconnected.image _ Complex.continuous_exp.continuousOn

private lemma mem_ismailLiLamDomain_of_arg {q : ℝ} (hq0 : 0 < q) {w : ℂ} (_hw : 0 < w.im)
    {ζ : ℂ} (hζ0 : ζ ≠ 0) (hζ1 : ζ.arg ≠ Real.pi)
    (hζ2 : ζ.arg ≠ (-((q : ℂ) * w)).arg) :
    ζ ∈ ismailLiLamDomain q w := by
  refine ⟨hζ0, fun m hm ↦ ?_, fun m hm ↦ ?_⟩
  · have harg : ζ.arg = Real.pi := by
      have h1 : -((q : ℂ) ^ m) = (((-(q ^ m) : ℝ) : ℂ)) := by push_cast; rfl
      rw [hm, h1, Complex.arg_ofReal_of_neg (neg_lt_zero.mpr (zpow_pos hq0 m))]
    exact hζ1 harg
  · have harg : ζ.arg = (-((q : ℂ) * w)).arg := by
      have h1 :
          -((q : ℂ) ^ m * ((q : ℂ) * w)) = ((q ^ m : ℝ) : ℂ) * (-((q : ℂ) * w)) := by
        push_cast; ring
      rw [hm, h1, Complex.arg_real_mul _ (zpow_pos hq0 m)]
    exact hζ2 harg

/-- Analytic continuation of `\eqref{fulldifference}` at $a = b = 0$ to all $w \in \mathbb{C}$
with $\mathrm{Im}(w) > 0$ and all $\lambda \in \mathbb{C} \setminus (\{0\} \cup \{-q^m\} \cup
\{-q^{m+1} w\})$ (`main.tex` L1068–1072). -/
theorem ySolTheta_sub_uKumMeromDiscrete_zero_zero_complex {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    {w lam : ℂ} (hw : 0 < w.im) (hlam0 : lam ≠ 0)
    (hlam_pole : ∀ m : ℤ, lam ≠ -((q : ℂ) ^ m))
    (hlam_w : ∀ m : ℤ, lam ≠ -((q : ℂ) ^ m * ((q : ℂ) * w))) :
    uKumMeromTheta q 0 0 ((q : ℂ) * w) - uKumMeromDiscrete q lam 0 0 ((q : ℂ) * w) =
      (qPochhammerInf (q : ℂ) (q : ℂ))⁻¹ *
        (uSol (q : ℂ) (twoPhi0ACoeff 0 0) (twoPhi0BCoeff 0 0) w /
          qThetaFn (q : ℂ) (-(q : ℂ) ^ 2 * w)) *
        pUniversalD q w lam := by
  have hq_ne := q_ne_zero_il hq0
  have hw0 : w ≠ 0 := fun h0 ↦ by rw [h0, Complex.zero_im] at hw; exact lt_irrefl 0 hw
  have hqw_ne : (q : ℂ) * w ≠ 0 := mul_ne_zero hq_ne hw0
  set S : Set ℂ := ismailLiLamDomain q w
  have hS_open : IsOpen S := isOpen_ismailLiLamDomain hq0 hq1 hw0
  let f_lhs : ℂ → ℂ := fun ζ ↦
    uKumMeromTheta q 0 0 ((q : ℂ) * w) - uKumMeromDiscrete q ζ 0 0 ((q : ℂ) * w)
  let g_rhs : ℂ → ℂ := fun ζ ↦
    (qPochhammerInf (q : ℂ) (q : ℂ))⁻¹ *
      (uSol (q : ℂ) (twoPhi0ACoeff 0 0) (twoPhi0BCoeff 0 0) w /
        qThetaFn (q : ℂ) (-(q : ℂ) ^ 2 * w)) * pUniversalD q w ζ
  have hf_an : AnalyticOnNhd ℂ f_lhs S := AnalyticOnNhd.sub analyticOnNhd_const
    (analyticOnNhd_uKumMeromDiscrete_zero_zero_lam hq0 hq1 hw0)
  have hg_an : AnalyticOnNhd ℂ g_rhs S := by
    have heq : (fun ζ ↦ pUniversalD q w ζ) = fun ζ ↦
        ζ * deriv (qThetaFn (q : ℂ)) ζ / qThetaFn (q : ℂ) ζ -
          ζ * deriv (qThetaFn (q : ℂ)) (ζ / w) / (w * qThetaFn (q : ℂ) (ζ / w)) +
          Complex.log w / (Real.log q : ℂ) := funext fun ζ ↦ pUniversalD_def q w ζ
    have hp_an : AnalyticOnNhd ℂ (fun ζ ↦ pUniversalD q w ζ) S := by
      rw [heq]
      have hθ_an_all : AnalyticOnNhd ℂ (qThetaFn (q : ℂ)) {0}ᶜ :=
        (qThetaFn_differentiableOn_compl_zero hq0 hq1).analyticOnNhd isOpen_compl_singleton
      have hθ'_diff : DifferentiableOn ℂ (deriv (qThetaFn (q : ℂ))) {0}ᶜ :=
        fun ζ hζ ↦ (hθ_an_all ζ hζ).deriv.differentiableAt.differentiableWithinAt
      have hS_ne0 : S ⊆ ({0}ᶜ : Set ℂ) := fun _ hζ ↦ hζ.1
      have h1 : DifferentiableOn ℂ
          (fun ζ ↦ ζ * deriv (qThetaFn (q : ℂ)) ζ / qThetaFn (q : ℂ) ζ) S :=
        (differentiableOn_id.mul (hθ'_diff.mono hS_ne0)).div
          ((qThetaFn_differentiableOn_compl_zero hq0 hq1).mono hS_ne0)
          fun ζ hζ ↦ qThetaFn_ne_zero_il hq0 hq1 hζ.1 hζ.2.1
      have h2 : DifferentiableOn ℂ
          (fun ζ ↦ ζ * deriv (qThetaFn (q : ℂ)) (ζ / w) /
            (w * qThetaFn (q : ℂ) (ζ / w))) S := by
        have hcomp_d : DifferentiableOn ℂ (fun ζ ↦ deriv (qThetaFn (q : ℂ)) (ζ / w)) S :=
          hθ'_diff.comp (differentiableOn_id.div_const w) fun _ hζ ↦ div_ne_zero hζ.1 hw0
        have hcomp_θ : DifferentiableOn ℂ (fun ζ ↦ qThetaFn (q : ℂ) (ζ / w)) S :=
          (qThetaFn_differentiableOn_compl_zero hq0 hq1).comp
            (differentiableOn_id.div_const w) fun _ hζ ↦ div_ne_zero hζ.1 hw0
        refine (differentiableOn_id.mul hcomp_d).div ((differentiableOn_const w).mul hcomp_θ)
          fun ζ hζ ↦ mul_ne_zero hw0 (qThetaFn_ne_zero_il hq0 hq1 (div_ne_zero hζ.1 hw0)
            fun k hk ↦ hζ.2.2 (k - 1) (by
              rw [div_eq_iff hw0] at hk; rw [hk, zpow_sub₀ hq_ne, zpow_one]; field_simp [hq_ne]))
      exact ((h1.sub h2).add (differentiableOn_const _)).analyticOnNhd hS_open
    exact AnalyticOnNhd.mul analyticOnNhd_const hp_an
  set φ₀ : ℝ := (-((q : ℂ) * w)).arg
  have hqw_neg_im : (-((q : ℂ) * w)).im < 0 := by
    simp only [Complex.neg_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
      add_zero]
    linarith [mul_pos hq0 hw]
  have hφ₀_gt : -Real.pi < φ₀ := Complex.neg_pi_lt_arg _
  have hφ₀_lt : φ₀ < 0 := by
    have hsin : Real.sin φ₀ < 0 := by
      have h := Complex.norm_mul_sin_arg (-((q : ℂ) * w))
      rw [← h] at hqw_neg_im
      exact neg_of_mul_neg_right hqw_neg_im (norm_nonneg _)
    by_contra hle; push Not at hle
    have hsin_nn := Real.sin_nonneg_of_nonneg_of_le_pi hle (Complex.arg_le_pi _)
    linarith
  let U₁ : Set ℂ := {ζ : ℂ | ζ ≠ 0 ∧ φ₀ < ζ.arg ∧ ζ.arg < Real.pi}
  let U₂ : Set ℂ := {ζ : ℂ | ζ ≠ 0 ∧ -Real.pi < ζ.arg ∧ ζ.arg < φ₀}
  have hU₁_sub : U₁ ⊆ S := fun ζ hζ ↦
    mem_ismailLiLamDomain_of_arg hq0 hw hζ.1 hζ.2.2.ne hζ.2.1.ne'
  have hU₂_sub : U₂ ⊆ S := fun ζ hζ ↦
    mem_ismailLiLamDomain_of_arg hq0 hw hζ.1 ((hζ.2.2.trans hφ₀_lt).trans Real.pi_pos).ne
      hζ.2.2.ne
  have hU₁_conn : IsPreconnected U₁ :=
    isPreconnected_openSector_pair hφ₀_gt.le (hφ₀_lt.trans Real.pi_pos) le_rfl
  have hU₂_conn : IsPreconnected U₂ :=
    isPreconnected_openSector_pair le_rfl hφ₀_gt (hφ₀_lt.le.trans Real.pi_pos.le)
  have h1_in_U₁ : (1 : ℂ) ∈ U₁ :=
    ⟨one_ne_zero, by simpa using hφ₀_lt, by simpa using Real.pi_pos⟩
  set mid : ℂ := -(((1 + q) / 2 : ℝ) : ℂ)
  have hmid_mem : mid ∈ S := by
    refine ⟨?_, fun m hm ↦ ?_, fun m hm ↦ ?_⟩
    · intro h0; have hre := congrArg Complex.re h0; simp [mid] at hre; linarith
    · have hre := congrArg Complex.re hm
      simp only [mid, Complex.neg_re, Complex.ofReal_re, ← Complex.ofReal_zpow] at hre
      rcases le_or_gt 0 m with hm0 | hm0
      · rcases eq_or_lt_of_le hm0 with rfl | hm_pos
        · simp at hre; linarith
        · have : q ^ m ≤ q := by
            rw [show m = ((m.toNat : ℕ) : ℤ) by omega, zpow_natCast]
            exact pow_le_of_le_one hq0.le hq1.le (by omega)
          linarith
      · have hq_gt : 1 < q ^ m := by
          rw [show m = -(((-m).toNat : ℕ) : ℤ) by omega, zpow_neg, zpow_natCast]
          exact one_lt_inv_iff₀.mpr ⟨pow_pos hq0 _, pow_lt_one₀ hq0.le hq1 (by omega)⟩
        linarith
    · have him := congrArg Complex.im hm
      simp only [mid, Complex.neg_im, Complex.ofReal_im, neg_zero, Complex.mul_im,
        ← Complex.ofReal_zpow, Complex.ofReal_re, zero_mul, add_zero] at him
      have h1 : 0 < q ^ m * (q * w.im) := mul_pos (zpow_pos hq0 m) (mul_pos hq0 hw)
      linarith
  obtain ⟨r_B, hrB0, hrB_sub⟩ := Metric.isOpen_iff.mp hS_open mid hmid_mem
  have hU₁_of_im : ∀ ζ : ℂ, 0 < ζ.im → ζ ∈ U₁ := fun ζ him ↦ by
    have hne : ζ ≠ 0 := fun h0 ↦ by rw [h0, Complex.zero_im] at him; exact lt_irrefl 0 him
    have hsin : 0 < Real.sin ζ.arg := by
      have h := Complex.norm_mul_sin_arg ζ; rw [← h] at him
      exact pos_of_mul_pos_right him (norm_nonneg _)
    have hpos : 0 < ζ.arg := by
      by_contra hle; push Not at hle
      have := Real.sin_nonneg_of_nonneg_of_le_pi (neg_nonneg.mpr hle)
        (by linarith [Complex.neg_pi_lt_arg ζ])
      rw [Real.sin_neg] at this; linarith
    have hlt : ζ.arg < Real.pi :=
      lt_of_le_of_ne (Complex.arg_le_pi ζ) fun h ↦ by
        rw [h, Real.sin_pi] at hsin; exact lt_irrefl 0 hsin
    exact ⟨hne, hφ₀_lt.trans hpos, hlt⟩
  let ζ₁ : ℂ := mid + ((r_B / 2 : ℝ) : ℂ) * Complex.I
  have hζ₁_ball : ζ₁ ∈ Metric.ball mid r_B := by
    rw [Metric.mem_ball, dist_eq_norm]; dsimp [ζ₁]
    rw [add_sub_cancel_left, norm_mul, Complex.norm_real, Complex.norm_I, mul_one,
      Real.norm_of_nonneg (half_pos hrB0).le]
    exact half_lt_self hrB0
  have hζ₁_U₁ : ζ₁ ∈ U₁ :=
    hU₁_of_im ζ₁ (by simpa [ζ₁, mid] using hrB0)
  set x_m : ℝ := (1 + q) / 2
  have hxm0 : 0 < x_m := by dsimp [x_m]; linarith
  have hcos_lt : -1 < Real.cos φ₀ := by
    by_contra hle; push Not at hle
    have h1 : Real.cos φ₀ = -1 := le_antisymm
      (by linarith [Real.neg_one_le_cos φ₀]) (by linarith [Real.neg_one_le_cos φ₀])
    have hsin0 : Real.sin φ₀ = 0 := by
      have := Real.sin_sq_add_cos_sq φ₀; rw [h1] at this
      nlinarith [sq_nonneg (Real.sin φ₀)]
    have := Complex.norm_mul_sin_arg (-((q : ℂ) * w))
    rw [hsin0, mul_zero] at this
    linarith [hqw_neg_im]
  obtain ⟨δ, hδ0, hδ_rB, hδ_cos⟩ : ∃ δ : ℝ, 0 < δ ∧ δ < r_B ∧
      -x_m / Real.sqrt (x_m ^ 2 + δ ^ 2) < Real.cos φ₀ := by
    have hlim : Tendsto (fun δ : ℝ ↦ -x_m / Real.sqrt (x_m ^ 2 + δ ^ 2)) (𝓝 0)
        (𝓝 (-x_m / Real.sqrt (x_m ^ 2 + 0 ^ 2))) := by
      refine ContinuousAt.tendsto ?_; fun_prop (disch := positivity)
    have hval : -x_m / Real.sqrt (x_m ^ 2 + 0 ^ 2) = -1 := by
      rw [zero_pow two_ne_zero, add_zero, Real.sqrt_sq hxm0.le, neg_div_self hxm0.ne']
    rw [hval] at hlim
    obtain ⟨η, hη0, hη⟩ := Metric.mem_nhds_iff.mp
      (Metric.tendsto_nhds.mp hlim (Real.cos φ₀ - (-1)) (by linarith))
    set δ : ℝ := min (r_B / 2) (η / 2)
    have hδ0' : 0 < δ := lt_min (half_pos hrB0) (half_pos hη0)
    refine ⟨δ, hδ0', (min_le_left _ _).trans_lt (half_lt_self hrB0), ?_⟩
    have h1 := hη (show δ ∈ Metric.ball 0 η by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hδ0']
      exact (min_le_right _ _).trans_lt (half_lt_self hη0))
    rw [Set.mem_ofPred_eq, Real.dist_eq, abs_lt] at h1; linarith
  let ζ₂ : ℂ := mid - (δ : ℂ) * Complex.I
  have hζ₂_ball : ζ₂ ∈ Metric.ball mid r_B := by
    simp only [Metric.mem_ball, dist_eq_norm, ζ₂, sub_sub_cancel_left, norm_neg, norm_mul,
      Complex.norm_real, Complex.norm_I, mul_one, Real.norm_of_nonneg hδ0.le]
    exact hδ_rB
  have hζ₂_U₂ : ζ₂ ∈ U₂ := by
    have him : ζ₂.im < 0 := by simp [ζ₂, mid]; linarith
    have hne : ζ₂ ≠ 0 := fun h0 ↦ by rw [h0, Complex.zero_im] at him; exact lt_irrefl 0 him
    have hre_neg : ζ₂.re = -x_m := by simp [ζ₂, mid, x_m]
    have hnorm_eq : ‖ζ₂‖ = Real.sqrt (x_m ^ 2 + δ ^ 2) := by
      rw [Complex.norm_def, Complex.normSq_apply, hre_neg,
        show ζ₂.im = -δ by simp [ζ₂, mid]]
      congr 1; ring
    have hcos_eq : Real.cos ζ₂.arg = -x_m / Real.sqrt (x_m ^ 2 + δ ^ 2) := by
      have h := Complex.norm_mul_cos_arg ζ₂
      rw [hnorm_eq, hre_neg] at h
      have hsq_pos : 0 < Real.sqrt (x_m ^ 2 + δ ^ 2) := by positivity
      field_simp [hsq_pos.ne'] at h ⊢; exact h
    have harg_neg : ζ₂.arg < 0 := by
      have hsin : Real.sin ζ₂.arg < 0 := by
        have h := Complex.norm_mul_sin_arg ζ₂
        rw [← h] at him
        exact neg_of_mul_neg_right him (norm_nonneg _)
      by_contra hle; push Not at hle
      have := Real.sin_nonneg_of_nonneg_of_le_pi hle (Complex.arg_le_pi _)
      linarith
    have harg_lt : ζ₂.arg < φ₀ := by
      by_contra hle; push Not at hle
      have hcos_le := Real.cos_le_cos_of_nonneg_of_le_pi (by linarith)
        (by linarith [Complex.neg_pi_lt_arg ζ₂]) (neg_le_neg hle)
      rw [Real.cos_neg, Real.cos_neg, hcos_eq] at hcos_le
      linarith
    exact ⟨hne, Complex.neg_pi_lt_arg ζ₂, harg_lt⟩
  have hlam_mem : lam ∈ S := ⟨hlam0, hlam_pole, hlam_w⟩
  obtain ⟨ε, hε0, hε_sub⟩ := Metric.isOpen_iff.mp hS_open lam hlam_mem
  have hU₁₂_conn : IsPreconnected (U₁ ∪ Metric.ball mid r_B ∪ U₂) :=
    (hU₁_conn.union' ⟨ζ₁, hζ₁_U₁, hζ₁_ball⟩
      (convex_ball mid r_B).isPreconnected).union'
      ⟨ζ₂, Or.inr hζ₂_ball, hζ₂_U₂⟩ hU₂_conn
  have hU₁₂_sub : U₁ ∪ Metric.ball mid r_B ∪ U₂ ⊆ S :=
    Set.union_subset (Set.union_subset hU₁_sub hrB_sub) hU₂_sub
  have hfreq : ∃ᶠ ζ in 𝓝[≠] (1 : ℂ), f_lhs ζ = g_rhs ζ := by
    rw [Filter.frequently_iff]
    intro V hV
    obtain ⟨ρ, hρ0, hρ_sub⟩ := Metric.mem_nhdsWithin_iff.mp hV
    set δ₀ : ℝ := min (1 / 2) (ρ / 2)
    have hδ₀ : 0 < δ₀ := lt_min (by norm_num) (half_pos hρ0)
    refine ⟨((1 + δ₀ : ℝ) : ℂ), hρ_sub ⟨?_, fun h1 ↦ by
        have := congrArg Complex.re h1; simp at this; linarith⟩,
      ySolTheta_sub_uKumMeromDiscrete_zero_zero_ofReal_lam hq0 hq1 (by linarith) hw⟩
    rw [Metric.mem_ball, dist_eq_norm,
      show ((1 + δ₀ : ℝ) : ℂ) - 1 = (δ₀ : ℂ) by push_cast; ring,
      Complex.norm_real, Real.norm_of_nonneg hδ₀.le]
    exact (min_le_right _ _).trans_lt (half_lt_self hρ0)
  obtain ⟨ζ₃, hζ₃_ball, hζ₃_in⟩ :
      ∃ ζ₃ ∈ Metric.ball lam ε, ζ₃ ∈ U₁ ∪ Metric.ball mid r_B ∪ U₂ := by
    by_cases h1 : lam ∈ U₁ ∪ Metric.ball mid r_B ∪ U₂
    · exact ⟨lam, Metric.mem_ball_self hε0, h1⟩
    have harg_cases : lam.arg = Real.pi ∨ lam.arg = φ₀ := by
      by_contra hnot; push Not at hnot
      rcases lt_trichotomy lam.arg φ₀ with hlt | heq | hgt
      · exact h1 (Or.inr ⟨hlam0, Complex.neg_pi_lt_arg lam, hlt⟩)
      · exact hnot.2 heq
      · rcases lt_trichotomy lam.arg Real.pi with hlt_pi | heq_pi | hgt_pi
        · exact h1 (Or.inl (Or.inl ⟨hlam0, hgt, hlt_pi⟩))
        · exact hnot.1 heq_pi
        · linarith [Complex.arg_le_pi lam]
    rcases harg_cases with hpi | hphi
    · refine ⟨lam + ((ε / 2 : ℝ) : ℂ) * Complex.I, ?_, Or.inl (Or.inl ?_)⟩
      · simp only [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul,
          Complex.norm_real, Complex.norm_I, mul_one,
          Real.norm_of_nonneg (half_pos hε0).le]
        exact half_lt_self hε0
      · have him_eq : lam.im = 0 := by
          rw [← Complex.norm_mul_sin_arg lam, hpi, Real.sin_pi, mul_zero]
        exact hU₁_of_im _ (by simp [him_eq]; linarith)
    · have hlam_norm : 0 < ‖lam‖ := norm_pos_iff.mpr hlam0
      set δ₃ : ℝ := min (-φ₀ / 2) (ε / (2 * ‖lam‖ + 2))
      have hδ₃0 : 0 < δ₃ := lt_min (by linarith) (div_pos hε0 (by positivity))
      let ζ₃ : ℂ := lam * Complex.exp ((δ₃ : ℂ) * Complex.I)
      refine ⟨ζ₃, ?_, Or.inl (Or.inl ?_)⟩
      · simp only [Metric.mem_ball, dist_eq_norm, ζ₃]
        rw [show lam * Complex.exp ((δ₃ : ℂ) * Complex.I) - lam =
            lam * (Complex.exp ((δ₃ : ℂ) * Complex.I) - 1) by ring, norm_mul]
        have hexp_sub : ‖Complex.exp ((δ₃ : ℂ) * Complex.I) - 1‖ ≤ δ₃ := by
          have h := Real.norm_exp_I_mul_ofReal_sub_one_le (x := δ₃)
          rw [Real.norm_of_nonneg hδ₃0.le] at h
          simpa [mul_comm] using h
        calc ‖lam‖ * ‖Complex.exp ((δ₃ : ℂ) * Complex.I) - 1‖
            ≤ ‖lam‖ * δ₃ := by gcongr
          _ ≤ ‖lam‖ * (ε / (2 * ‖lam‖ + 2)) := by gcongr; exact min_le_right _ _
          _ < ε := by rw [mul_div_assoc', div_lt_iff₀ (by positivity)]; nlinarith
      · have hζ₃_ne : ζ₃ ≠ 0 := mul_ne_zero hlam0 (Complex.exp_ne_zero _)
        have hexp_eq : Complex.exp (Complex.log lam + (δ₃ : ℂ) * Complex.I) = ζ₃ := by
          rw [Complex.exp_add, Complex.exp_log hlam0]
        have him_eq : (Complex.log lam + (δ₃ : ℂ) * Complex.I).im = φ₀ + δ₃ := by
          simp [Complex.log_im, hphi]
        have him_mem :
            (Complex.log lam + (δ₃ : ℂ) * Complex.I).im ∈ Set.Ioc (-Real.pi) Real.pi := by
          rw [him_eq]
          exact ⟨by linarith,
            by linarith [min_le_left (-φ₀ / 2) (ε / (2 * ‖lam‖ + 2))]⟩
        have harg_eq : ζ₃.arg = φ₀ + δ₃ := by
          have hlog := congrArg Complex.im
            (by rw [← hexp_eq, Complex.log_exp him_mem.1 him_mem.2] :
              Complex.log ζ₃ = Complex.log lam + (δ₃ : ℂ) * Complex.I)
          simpa [Complex.log_im, him_eq] using hlog
        exact ⟨hζ₃_ne, by rw [harg_eq]; linarith,
          by rw [harg_eq]; linarith [min_le_left (-φ₀ / 2) (ε / (2 * ‖lam‖ + 2))]⟩
  have htot_conn :
      IsPreconnected ((U₁ ∪ Metric.ball mid r_B ∪ U₂) ∪ Metric.ball lam ε) :=
    hU₁₂_conn.union' ⟨ζ₃, hζ₃_in, hζ₃_ball⟩ (convex_ball lam ε).isPreconnected
  have htot_sub : (U₁ ∪ Metric.ball mid r_B ∪ U₂) ∪ Metric.ball lam ε ⊆ S :=
    Set.union_subset hU₁₂_sub hε_sub
  have hEq_tot :
      Set.EqOn f_lhs g_rhs ((U₁ ∪ Metric.ball mid r_B ∪ U₂) ∪ Metric.ball lam ε) :=
    (hf_an.mono htot_sub).eqOn_of_preconnected_of_frequently_eq
      (hg_an.mono htot_sub) htot_conn (Or.inl (Or.inl (Or.inl h1_in_U₁))) hfreq
  exact hEq_tot (Or.inr (Metric.mem_ball_self hε0))

end AnalyticContinuationZeroZero

/-! ### Part 3: The Ismail–Li Connection Relation (`\eqref{1070}`) -/

section IsmailLiRelation

/-- The Ismail–Li connection relation `\eqref{1070}` (`main.tex` L1067–1076):
for $0 < q < 1$, $z \in \mathbb{C}$ with $\mathrm{Im}(z) < 0$, and $s \in \mathbb{C}$ avoiding
the poles $-q^{-s} \ne -q^m$ and $z q^s \ne -q^k$ ($m, k \in \mathbb{Z}$),
$$p(z e^{\pi i}; s) F_q(z; s) =
  \theta_q(z) \mathrm{U}_{q,\theta}\!\left(0, 0; \frac{z e^{\pi i}}{q}\right) -
  \frac{P_q^{(d)}(z e^{\pi i}; \lambda(s))}{(q; q)_\infty} F_q(z; 0),$$
where $\lambda(s) = -q^{-s}$. -/
theorem ismailLi_connection_relation {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {z s : ℂ}
    (hz_im : z.im < 0) (hs_pole : ∀ m : ℤ, -((q : ℂ) ^ (-s)) ≠ -((q : ℂ) ^ m))
    (hz_pole : ∀ k : ℤ, z * (q : ℂ) ^ s ≠ -((q : ℂ) ^ k)) :
    ismailLiMult (q : ℂ) (z * Complex.exp (Real.pi * Complex.I)) s * ismailLiF (q : ℂ) z s =
      qThetaFn (q : ℂ) z *
        uKumTheta q 0 0 (z * Complex.exp (Real.pi * Complex.I) / (q : ℂ)) -
      (pUniversalD q (z * Complex.exp (Real.pi * Complex.I)) (-((q : ℂ) ^ (-s))) /
        qPochhammerInf (q : ℂ) (q : ℂ)) * ismailLiF (q : ℂ) z 0 := by
  have hq_ne := q_ne_zero_il hq0
  have hz0 : z ≠ 0 := fun h0 ↦ by rw [h0, Complex.zero_im] at hz_im; exact lt_irrefl 0 hz_im
  have hz_exp_eq : z * Complex.exp (Real.pi * Complex.I) = -z := by
    rw [Complex.exp_pi_mul_I, mul_neg_one]
  have hnz_im : 0 < (-z).im := by rw [Complex.neg_im]; linarith
  have hθ_ne : qThetaFn (q : ℂ) z ≠ 0 :=
    qThetaFn_ne_zero_of_slitPlane hq0 hq1 (Complex.mem_slitPlane_iff.mpr (Or.inr hz_im.ne))
  have hdisc := uKumMeromDiscrete_lam_s_eq_ismailLi hq0 hq1 hnz_im hs_pole
    (by simpa [neg_neg] using hz_pole) (by simpa [neg_neg] using hθ_ne)
  have hback : (-z) * Complex.exp ((-Real.pi : ℂ) * Complex.I) = z := by
    rw [neg_mul, show (-Real.pi : ℂ) * Complex.I = -(Real.pi * Complex.I) by ring,
      Complex.exp_neg, Complex.exp_pi_mul_I]; ring
  rw [neg_neg, hback] at hdisc
  let w : ℂ := -z / (q : ℂ) ^ 2
  have hw_im : 0 < w.im := by
    have h1 : w = ((-1 / q ^ 2 : ℝ) : ℂ) * z := by dsimp [w]; push_cast; ring
    rw [h1, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
    exact mul_pos_of_neg_of_neg (div_neg_of_neg_of_pos (by norm_num) (sq_pos_of_pos hq0)) hz_im
  have hqw_eq : (q : ℂ) * w = -z / (q : ℂ) := by dsimp [w]; field_simp [hq_ne]
  have hq2w_eq : -(q : ℂ) ^ 2 * w = z := by dsimp [w]; field_simp [hq_ne]
  have hlam0 : -((q : ℂ) ^ (-s)) ≠ 0 :=
    neg_ne_zero.mpr (Complex.cpow_ne_zero_iff.mpr (Or.inl hq_ne))
  have hlam_w :
      ∀ m : ℤ, -((q : ℂ) ^ (-s)) ≠ -((q : ℂ) ^ m * ((q : ℂ) * w)) := fun m hm ↦ by
    apply hz_pole (1 - m); rw [hqw_eq] at hm
    have hqs : (q : ℂ) ^ (-s) * (q : ℂ) ^ s = 1 := by
      rw [← Complex.cpow_add _ _ hq_ne, neg_add_cancel, Complex.cpow_zero]
    have hm' : (q : ℂ) ^ (-s) = (q : ℂ) ^ m * (-z / (q : ℂ)) := by linear_combination -hm
    rw [zpow_sub₀ hq_ne, zpow_one]
    calc z * (q : ℂ) ^ s
        = -((q : ℂ) / (q : ℂ) ^ m) * ((q : ℂ) ^ m * (-z / (q : ℂ))) * (q : ℂ) ^ s := by
            field_simp [zpow_ne_zero m hq_ne, hq_ne]
      _ = -((q : ℂ) / (q : ℂ) ^ m) * ((q : ℂ) ^ (-s) * (q : ℂ) ^ s) := by rw [← hm']; ring
      _ = -((q : ℂ) / (q : ℂ) ^ m) := by rw [hqs, mul_one]
  have hconn :=
    ySolTheta_sub_uKumMeromDiscrete_zero_zero_complex hq0 hq1 hw_im hlam0 hs_pole hlam_w
  rw [hqw_eq, hq2w_eq] at hconn
  have hu_eq :
      uSol (q : ℂ) (twoPhi0ACoeff 0 0) (twoPhi0BCoeff 0 0) w = ismailLiF (q : ℂ) z 0 := by
    rw [show w = -(z / (q : ℂ) ^ 2) by dsimp [w]; ring,
      uSol_twoPhi0_zero_zero_eq_ismailLiF hq0 hq1 hz0]
  have hp_per :
      pUniversalD q w (-((q : ℂ) ^ (-s))) = pUniversalD q (-z) (-((q : ℂ) ^ (-s))) := by
    have hw0 : w ≠ 0 := fun h0 ↦ by rw [h0, Complex.zero_im] at hw_im; exact lt_irrefl 0 hw_im
    have hqw0 : (q : ℂ) * w ≠ 0 := mul_ne_zero hq_ne hw0
    rw [show -z = (q : ℂ) * ((q : ℂ) * w) by dsimp [w]; field_simp [hq_ne],
      pUniversalD_q_mul hq0 hq1 hlam0 hqw0 hs_pole fun k hk ↦
        hlam_w k (by rw [div_eq_iff hqw0] at hk; rw [hk, neg_mul]),
      pUniversalD_q_mul hq0 hq1 hlam0 hw0 hs_pole fun k hk ↦ hlam_w (k - 1) (by
        rw [div_eq_iff hw0] at hk; rw [hk, zpow_sub₀ hq_ne, zpow_one]; field_simp [hq_ne])]
  rw [hu_eq, hp_per] at hconn; rw [hz_exp_eq, ← uKumMeromTheta_eq_uKumTheta]
  have hmul :
      qThetaFn (q : ℂ) z * uKumMeromDiscrete q (-((q : ℂ) ^ (-s))) 0 0 (-z / (q : ℂ)) =
        ismailLiMult (q : ℂ) (-z) s * ismailLiF (q : ℂ) z s := by
    rw [hdisc]; field_simp [hθ_ne]
  have hmul2 : qThetaFn (q : ℂ) z * (uKumMeromTheta q 0 0 (-z / (q : ℂ)) -
      uKumMeromDiscrete q (-((q : ℂ) ^ (-s))) 0 0 (-z / (q : ℂ))) = (pUniversalD q (-z)
        (-((q : ℂ) ^ (-s))) / qPochhammerInf (q : ℂ) (q : ℂ)) * ismailLiF (q : ℂ) z 0 := by
    rw [hconn]; field_simp [hθ_ne]
  linear_combination -(hmul + hmul2)

end IsmailLiRelation

end Papers.arxiv_2611_12688
