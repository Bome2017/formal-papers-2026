module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mahouton Norbert Hounkonnou, "Generalized
   Charlier Recurrence Coefficients: Hankel Formulas, Laguerre--Freud Dynamics, and Painlevé V
   Connections", arXiv:2609.35895 (v1), https://arxiv.org/abs/2609.35895. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Topology.Order.Basic
public import Papers.arxiv_2609_35895.WeightMoments

import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Eval.Subring
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Nat.Choose.Basic

/-!
# Discrete Laguerre--Freud Dynamics and Leading Asymptotics

Formalization of Section 4 (`\label{sec:laguerre-freud}`) and Section 7.4
(`\label{eq:numerical-leading-asymptotics}`) of Hounkonnou (`arXiv:2609.35895v1`):
the discrete Pearson shift identity, the polynomial structure relation for
`x^2 P_n(x - 1)`, strict positivity `0 < \gamma_n < \mu` and nonvanishing `P_n(0) \ne 0`,
the local and shifted Laguerre--Freud equations, the scalar second-order difference equation
for `\beta_n`, the cumulative Hounkonnou--Hounga--Ronveaux (HHR) system and its algebraic
reduction to the local equations, and the large-degree asymptotics `\beta_n \sim n` and
`\gamma_n \to \mu` as `n \to \infty`.

## Main declarations

* `Papers.«arxiv-2609.35895».genCharlierInner_X_sq_mul_comp_sub_one`:
  discrete Pearson shift identity
  `\langle x^2 f(x - 1), g(x) \rangle_\mu = \mu \langle f(x), g(x + 1) \rangle_\mu`.
* `Papers.«arxiv-2609.35895».X_sq_mul_genCharlierPoly_comp_sub_one`,
  `Papers.«arxiv-2609.35895».X_sq_mul_genCharlierPoly_comp_sub_one_alt`:
  structure relations for `x^2 P_n(x - 1)`.
* `Papers.«arxiv-2609.35895».eval_zero_genCharlierPoly_ne_zero`,
  `Papers.«arxiv-2609.35895».gammaCoeff_lt_mu`:
  nonvanishing `P_n(0) \ne 0` and strict upper bound `\gamma_n < \mu`.
* `Papers.«arxiv-2609.35895».shiftedBeta`,
  `Papers.«arxiv-2609.35895».laguerre_freud_first`,
  `Papers.«arxiv-2609.35895».hhr_shifted_first`,
  `Papers.«arxiv-2609.35895».laguerre_freud_second`,
  `Papers.«arxiv-2609.35895».shiftedBeta_ne_zero`,
  `Papers.«arxiv-2609.35895».gammaCoeff_eq_mu_mul_div`,
  `Papers.«arxiv-2609.35895».gammaCoeff_succ_eq`,
  `Papers.«arxiv-2609.35895».betaCoeff_succ_eq`,
  `Papers.«arxiv-2609.35895».scalar_discrete_beta`:
  local Laguerre--Freud system and scalar second-order difference equation.
* `Papers.«arxiv-2609.35895».hhr_shifted_second`,
  `Papers.«arxiv-2609.35895».lf_cumulative_identity`,
  `Papers.«arxiv-2609.35895».hhr_shifted_sum_relation`,
  `Papers.«arxiv-2609.35895».hhr_original_first`,
  `Papers.«arxiv-2609.35895».hhr_original_second`,
  `Papers.«arxiv-2609.35895».laguerre_freud_of_shifted_hhr`:
  shifted and original HHR cumulative systems and algebraic reduction to the local system.
* `Papers.«arxiv-2609.35895».abs_betaCoeff_sub_nat_lt_sqrt`,
  `Papers.«arxiv-2609.35895».sub_gammaCoeff_lt`,
  `Papers.«arxiv-2609.35895».tendsto_gammaCoeff`,
  `Papers.«arxiv-2609.35895».tendsto_betaCoeff_sub_nat`,
  `Papers.«arxiv-2609.35895».tendsto_betaCoeff_div_nat`:
  large-degree bounds and leading asymptotics `\beta_n \sim n` and `\gamma_n \to \mu`.

## Source correspondence

`Arxiv_Hounkonnou1_Sept_27_2026_submitted.tex`
(`arXiv:2609.35895v1`):
`\label{sec:laguerre-freud}`, `\label{eq:lf-monic-recurrence}`,
`\label{eq:hhr-original-first}`, `\label{eq:hhr-original-second}`,
`\label{eq:lf-shifted-beta}`, `\label{eq:hhr-shifted-sum-relation}`,
`\label{eq:hhr-shifted-first}`, `\label{eq:hhr-shifted-second}`,
`\label{eq:lf-summed-left}`, `\label{eq:lf-summed-right}`,
`\label{eq:lf-cumulative-identity}`, `\label{eq:lf-cumulative-elimination}`,
`\label{eq:lf-prelocal-second}`, `\label{eq:lf-local-shifted-second}`,
`\label{eq:laguerre-freud-first}`, `\label{eq:laguerre-freud-second}`,
`\label{eq:gamma-from-beta-discrete}`, `\label{eq:gamma-next-discrete}`,
`\label{eq:beta-next-discrete}`, `\label{eq:scalar-discrete-beta}`,
`\label{eq:numerical-leading-asymptotics}`.
-/

public section

noncomputable section

open Finset Filter Polynomial
open scoped Nat Topology

namespace Papers.arxiv_2609_35895

/-! ### Discrete Pearson shift identity and polynomial composition helpers -/

/-- Discrete Pearson shift identity
`\langle x^2 f(x - 1), g(x) \rangle_\mu = \mu \langle f(x), g(x + 1) \rangle_\mu`. -/
theorem genCharlierInner_X_sq_mul_comp_sub_one (μ : ℝ) (f g : ℝ[X]) :
    genCharlierInner μ (X ^ 2 * f.comp (X - 1)) g = μ * genCharlierInner μ f (g.comp (X + 1)) := by
  simp only [genCharlierInner_def]
  have hsum :
      Summable fun k : ℕ ↦
        (X ^ 2 * f.comp (X - 1)).eval (k : ℝ) * g.eval (k : ℝ) * genCharlierWeight μ k :=
    summable_eval_mul_eval_mul_genCharlierWeight μ (X ^ 2 * f.comp (X - 1)) g
  rw [hsum.tsum_eq_zero_add]
  have hzero :
      (X ^ 2 * f.comp (X - 1)).eval ((0 : ℕ) : ℝ) * g.eval ((0 : ℕ) : ℝ) *
        genCharlierWeight μ 0 = 0 := by
    simp
  rw [hzero, zero_add, ← tsum_mul_left]
  congr 1 with m
  simp only [Nat.cast_add, Nat.cast_one, eval_mul, eval_pow, eval_X, eval_comp, eval_sub,
    eval_add, eval_one, add_sub_cancel_right]
  calc
    (m + 1 : ℝ) ^ 2 * f.eval (m : ℝ) * g.eval ((m : ℝ) + 1) * genCharlierWeight μ (m + 1) =
        f.eval (m : ℝ) * g.eval ((m : ℝ) + 1) *
          ((m + 1 : ℝ) ^ 2 * genCharlierWeight μ (m + 1)) := by ring
    _ = f.eval (m : ℝ) * g.eval ((m : ℝ) + 1) * (μ * genCharlierWeight μ m) := by
        rw [succ_sq_mul_genCharlierWeight_succ]
    _ = μ * (f.eval (m : ℝ) * g.eval ((m : ℝ) + 1) * genCharlierWeight μ m) := by ring

private lemma genCharlierInner_add_right (μ : ℝ) (f g₁ g₂ : ℝ[X]) :
    genCharlierInner μ f (g₁ + g₂) = genCharlierInner μ f g₁ + genCharlierInner μ f g₂ := by
  rw [genCharlierInner_comm, genCharlierInner_add_left, genCharlierInner_comm μ g₁ f,
    genCharlierInner_comm μ g₂ f]

private lemma natDegree_comp_X_add_C (p : ℝ[X]) (a : ℝ) :
    (p.comp (X + C a)).natDegree = p.natDegree := by
  rw [natDegree_comp, natDegree_X_add_C, mul_one]

private lemma monic_comp_X_add_C {p : ℝ[X]} (hp : p.Monic) (a : ℝ) :
    (p.comp (X + C a)).Monic :=
  hp.comp (monic_X_add_C a) (by rw [natDegree_X_add_C]; exact one_ne_zero)

private lemma coeff_range_sum (n : ℕ) (f : ℕ → ℝ[X]) (k : ℕ) :
    (∑ i ∈ Finset.range n, f i).coeff k = ∑ i ∈ Finset.range n, (f i).coeff k := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, coeff_add, ih, Finset.sum_range_succ]

private lemma coeff_X_add_C_pow_sub_one (a : ℝ) :
    ∀ n : ℕ, 1 ≤ n → ((X + C a) ^ n).coeff (n - 1) = (n : ℝ) * a := by
  intro n hn
  induction n with
  | zero => omega
  | succ m ih =>
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
      have hmon : ((X + C a) ^ (k + 1)).Monic := (monic_X_add_C a).pow (k + 1)
      have hdeg : ((X + C a) ^ (k + 1)).natDegree = k + 1 := by
        rw [natDegree_pow, natDegree_X_add_C, mul_one]
      have hself : ((X + C a) ^ (k + 1)).coeff (k + 1) = 1 := by
        have hc := hmon.coeff_natDegree
        rwa [hdeg] at hc
      have ih' := ih hm
      rw [Nat.succ_sub_one] at ih'
      rw [Nat.succ_sub_one, pow_succ, mul_add, coeff_add, coeff_mul_X, coeff_mul_C,
        ih', hself]
      push_cast
      ring

private lemma coeff_comp_X_add_C_sub_one {p : ℝ[X]} (hp : p.Monic) {d : ℕ}
    (hd : p.natDegree = d) (hd1 : 1 ≤ d) (a : ℝ) :
    (p.comp (X + C a)).coeff (d - 1) = p.coeff (d - 1) + (d : ℝ) * a := by
  have hp_sum : p = ∑ i ∈ Finset.range (d + 1), C (p.coeff i) * X ^ i := by
    have h := p.as_sum_range' (d + 1) (by omega)
    simp_rw [← C_mul_X_pow_eq_monomial] at h
    exact h
  have hcomp :
      p.comp (X + C a) = ∑ i ∈ Finset.range (d + 1), C (p.coeff i) * (X + C a) ^ i := by
    conv_lhs => rw [hp_sum]
    simp [Polynomial.sum_comp]
  rw [hcomp, coeff_range_sum]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0)
  rw [Nat.succ_sub_one, Finset.sum_range_succ, Finset.sum_range_succ]
  have hlt_zero :
      ∑ i ∈ Finset.range m, (C (p.coeff i) * (X + C a) ^ i).coeff m = 0 := by
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    have him : i < m := Finset.mem_range.mp hi
    rw [coeff_C_mul]
    have hdeg_i : ((X + C a) ^ i).natDegree < m := by
      rw [natDegree_pow, natDegree_X_add_C, mul_one]
      exact him
    rw [coeff_eq_zero_of_natDegree_lt hdeg_i, mul_zero]
  have hmon_m : ((X + C a) ^ m).Monic := (monic_X_add_C a).pow m
  have hdeg_m : ((X + C a) ^ m).natDegree = m := by
    rw [natDegree_pow, natDegree_X_add_C, mul_one]
  have hcoeff_m : ((X + C a) ^ m).coeff m = 1 := by
    have hc := hmon_m.coeff_natDegree
    rwa [hdeg_m] at hc
  have hcoeff_top : p.coeff (m + 1) = 1 := by
    have hc := hp.coeff_natDegree
    rwa [hd] at hc
  have hpow := coeff_X_add_C_pow_sub_one a (m + 1) (by omega)
  rw [Nat.succ_sub_one] at hpow
  rw [hlt_zero, zero_add, coeff_C_mul, hcoeff_m, mul_one, coeff_C_mul, hcoeff_top, one_mul,
    hpow]

private lemma X_sub_one_eq_X_add_C : (X - 1 : ℝ[X]) = X + C (-1 : ℝ) := by
  rw [sub_eq_add_neg, ← C_1, ← map_neg]

private lemma X_add_one_eq_X_add_C : (X + 1 : ℝ[X]) = X + C (1 : ℝ) := by
  rw [← C_1]

private lemma genCharlierPoly_comp_add_one_sub_self {μ : ℝ} (n : ℕ) :
    ∃ S : ℝ[X],
      (genCharlierPoly μ n).comp (X + 1) - genCharlierPoly μ n =
        C (n : ℝ) * genCharlierPoly μ (n - 1) + S ∧
      (S = 0 ∨ S.natDegree < n - 1) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · refine ⟨0, ?_, Or.inl rfl⟩
    simp [genCharlierPoly_zero]
  · set P := genCharlierPoly μ n
    set P1 := P.comp (X + 1)
    set S := P1 - P - C (n : ℝ) * genCharlierPoly μ (n - 1)
    refine ⟨S, by dsimp only [S]; ring, ?_⟩
    by_cases hS0 : S = 0
    · exact Or.inl hS0
    · refine Or.inr ?_
      have hP_mon : P.Monic := genCharlierPoly_monic μ n
      have hP_deg : P.natDegree = n := genCharlierPoly_natDegree μ n
      have hP1_mon : P1.Monic := by
        dsimp only [P1]
        rw [X_add_one_eq_X_add_C]
        exact monic_comp_X_add_C hP_mon 1
      have hP1_deg : P1.natDegree = n := by
        dsimp only [P1]
        rw [X_add_one_eq_X_add_C, natDegree_comp_X_add_C, hP_deg]
      have hP1_coeff_n : P1.coeff n = 1 := by
        have hc := hP1_mon.coeff_natDegree; rwa [hP1_deg] at hc
      have hP_coeff_n : P.coeff n = 1 := by
        have hc := hP_mon.coeff_natDegree; rwa [hP_deg] at hc
      have hP1_coeff_sub : P1.coeff (n - 1) = P.coeff (n - 1) + (n : ℝ) := by
        dsimp only [P1]
        rw [X_add_one_eq_X_add_C]
        simpa using coeff_comp_X_add_C_sub_one hP_mon hP_deg hn 1
      have hPm1_mon : (genCharlierPoly μ (n - 1)).Monic := genCharlierPoly_monic μ (n - 1)
      have hPm1_deg : (genCharlierPoly μ (n - 1)).natDegree = n - 1 :=
        genCharlierPoly_natDegree μ (n - 1)
      have hPm1_coeff : (genCharlierPoly μ (n - 1)).coeff (n - 1) = 1 := by
        have hc := hPm1_mon.coeff_natDegree; rwa [hPm1_deg] at hc
      have hS_deg_le : S.natDegree ≤ n := by
        have h1 : (P1 - P).natDegree ≤ n :=
          (natDegree_sub_le _ _).trans (max_le hP1_deg.le hP_deg.le)
        have h2 : (C (n : ℝ) * genCharlierPoly μ (n - 1)).natDegree ≤ n :=
          (natDegree_C_mul_le _ _).trans (hPm1_deg.le.trans (by omega))
        exact (natDegree_sub_le _ _).trans (max_le h1 h2)
      have hS_coeff_ge : ∀ k : ℕ, n - 1 ≤ k → S.coeff k = 0 := by
        intro k hk
        rcases eq_or_lt_of_le hk with rfl | hgt
        · simp only [S, coeff_sub, coeff_C_mul, hP1_coeff_sub, hPm1_coeff]
          ring
        · have hk1 : n ≤ k := by omega
          rcases eq_or_lt_of_le hk1 with rfl | hkgt
          · have hzero_m1 : (genCharlierPoly μ (n - 1)).coeff n = 0 :=
              coeff_eq_zero_of_natDegree_lt (by omega)
            simp only [S, coeff_sub, coeff_C_mul, hP1_coeff_n, hP_coeff_n, hzero_m1]
            ring
          · exact coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hS_deg_le hkgt)
      refine lt_of_not_ge fun hge ↦ ?_
      have hlc : S.leadingCoeff = 0 := by
        rw [leadingCoeff]
        exact hS_coeff_ge S.natDegree hge
      exact leadingCoeff_ne_zero.mpr hS0 hlc

private lemma genCharlierInner_self_comp_add_one {μ : ℝ} (hμ : 0 < μ) (n : ℕ) :
    genCharlierInner μ (genCharlierPoly μ n) ((genCharlierPoly μ n).comp (X + 1)) =
      genCharlierNormSq μ n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [genCharlierPoly_zero, genCharlierNormSq_def]
  · obtain ⟨S, hdecomp, hS⟩ := genCharlierPoly_comp_add_one_sub_self (μ := μ) n
    have hcomp :
        (genCharlierPoly μ n).comp (X + 1) =
          genCharlierPoly μ n + (C (n : ℝ) * genCharlierPoly μ (n - 1) + S) := by
      linear_combination hdecomp
    have hS_lt : S = 0 ∨ S.natDegree < n := by
      rcases hS with rfl | hlt
      · exact Or.inl rfl
      · exact Or.inr (lt_of_lt_of_le hlt (Nat.sub_le n 1))
    rw [hcomp, genCharlierInner_comm, genCharlierInner_add_left, genCharlierInner_add_left,
      genCharlierInner_smul_left, genCharlierInner_eq_zero_of_natDegree_lt hμ hS_lt, add_zero,
      genCharlierInner_genCharlierPoly_self,
      genCharlierInner_genCharlierPoly_of_ne hμ (by omega : n - 1 ≠ n), mul_zero, add_zero]

private lemma eq_zero_of_natDegree_le_of_inner_eq_zero {μ : ℝ} (hμ : 0 < μ) {n : ℕ}
    {Q : ℝ[X]} (hQdeg : Q.natDegree ≤ n)
    (horth : ∀ m ≤ n, genCharlierInner μ Q (genCharlierPoly μ m) = 0) :
    Q = 0 := by
  by_contra hQ0
  let d := Q.natDegree
  have hd : d ≤ n := hQdeg
  let Q' := Q - C Q.leadingCoeff * genCharlierPoly μ d
  have hQ'_deg : Q' = 0 ∨ Q'.natDegree < d := by
    by_cases h0' : Q' = 0
    · exact Or.inl h0'
    · refine Or.inr ?_
      have hmon := genCharlierPoly_monic μ d
      have hdeg := genCharlierPoly_natDegree μ d
      have hle : Q'.natDegree ≤ d :=
        (natDegree_sub_le _ _).trans
          (max_le le_rfl ((natDegree_C_mul_le _ _).trans hdeg.le))
      refine lt_of_le_of_ne hle fun heq ↦ ?_
      have hc : Q'.coeff d = 0 := by
        simp only [Q', coeff_sub, coeff_C_mul]
        have hc1 : Q.coeff d = Q.leadingCoeff := coeff_natDegree
        have hc2 : (genCharlierPoly μ d).coeff d = 1 := by
          have hc' := hmon.coeff_natDegree; rwa [hdeg] at hc'
        rw [hc1, hc2]
        ring
      have hlc : Q'.leadingCoeff = 0 := by rw [leadingCoeff, heq, hc]
      exact leadingCoeff_ne_zero.mpr h0' hlc
  have hdec : Q = Q' + C Q.leadingCoeff * genCharlierPoly μ d := by simp [Q']
  have hinner : genCharlierInner μ Q (genCharlierPoly μ d) = 0 := horth d hd
  rw [hdec, genCharlierInner_add_left, genCharlierInner_smul_left,
    genCharlierInner_eq_zero_of_natDegree_lt hμ hQ'_deg, zero_add,
    genCharlierInner_genCharlierPoly_self] at hinner
  rcases mul_eq_zero.mp hinner with hlc | hnorm
  · exact leadingCoeff_ne_zero.mpr hQ0 hlc
  · exact (genCharlierNormSq_pos hμ d).ne' hnorm

/-! ### Structure relations for `x^2 P_n(x - 1)` -/

/-- Polynomial structure relation
`x^2 P_n(x - 1) = P_{n+2}(x) + (\beta_n + \beta_{n+1} - n) P_{n+1}(x) + \mu P_n(x)`. -/
theorem X_sq_mul_genCharlierPoly_comp_sub_one {μ : ℝ} (hμ : 0 < μ) (n : ℕ) :
    X ^ 2 * (genCharlierPoly μ n).comp (X - 1) =
      genCharlierPoly μ (n + 2) +
        C (betaCoeff μ n + betaCoeff μ (n + 1) - (n : ℝ)) * genCharlierPoly μ (n + 1) +
        C μ * genCharlierPoly μ n := by
  let L := X ^ 2 * (genCharlierPoly μ n).comp (X - 1)
  let c := betaCoeff μ n + betaCoeff μ (n + 1) - (n : ℝ)
  let RHS := genCharlierPoly μ (n + 2) + C c * genCharlierPoly μ (n + 1) +
    C μ * genCharlierPoly μ n
  let R := L - RHS
  suffices hR : R = 0 by
    have h1 : L - RHS = 0 := hR
    exact sub_eq_zero.mp h1
  have hPn_mon : (genCharlierPoly μ n).Monic := genCharlierPoly_monic μ n
  have hPn_deg : (genCharlierPoly μ n).natDegree = n := genCharlierPoly_natDegree μ n
  have hcomp_mon : ((genCharlierPoly μ n).comp (X - 1)).Monic := by
    rw [X_sub_one_eq_X_add_C]
    exact monic_comp_X_add_C hPn_mon (-1)
  have hcomp_deg : ((genCharlierPoly μ n).comp (X - 1)).natDegree = n := by
    rw [X_sub_one_eq_X_add_C, natDegree_comp_X_add_C, hPn_deg]
  have hL_mon : L.Monic := (monic_X_pow 2).mul hcomp_mon
  have hL_deg : L.natDegree = n + 2 := by
    rw [natDegree_mul (pow_ne_zero 2 X_ne_zero) hcomp_mon.ne_zero, natDegree_X_pow, hcomp_deg]
    ring
  have hL_coeff_top : L.coeff (n + 2) = 1 := by
    have hc := hL_mon.coeff_natDegree; rwa [hL_deg] at hc
  have hRHS_deg_le : RHS.natDegree ≤ n + 2 := by
    have h1 : (genCharlierPoly μ (n + 2)).natDegree ≤ n + 2 :=
      (genCharlierPoly_natDegree μ (n + 2)).le
    have h2 : (C c * genCharlierPoly μ (n + 1)).natDegree ≤ n + 2 :=
      (natDegree_C_mul_le _ _).trans ((genCharlierPoly_natDegree μ (n + 1)).le.trans (by omega))
    have h3 : (C μ * genCharlierPoly μ n).natDegree ≤ n + 2 :=
      (natDegree_C_mul_le _ _).trans (hPn_deg.le.trans (by omega))
    exact (natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le h1 h2)) h3)
  have hR_deg_le_top : R.natDegree ≤ n + 2 :=
    (natDegree_sub_le _ _).trans (max_le hL_deg.le hRHS_deg_le)
  have hPn2_coeff_top : (genCharlierPoly μ (n + 2)).coeff (n + 2) = 1 := by
    have hc := (genCharlierPoly_monic μ (n + 2)).coeff_natDegree
    rwa [genCharlierPoly_natDegree] at hc
  have hPn1_coeff_top : (genCharlierPoly μ (n + 1)).coeff (n + 2) = 0 :=
    coeff_eq_zero_of_natDegree_lt (by rw [genCharlierPoly_natDegree]; omega)
  have hPn_coeff_top : (genCharlierPoly μ n).coeff (n + 2) = 0 :=
    coeff_eq_zero_of_natDegree_lt (by rw [genCharlierPoly_natDegree]; omega)
  have hR_coeff_top : R.coeff (n + 2) = 0 := by
    simp only [R, RHS, coeff_sub, coeff_add, coeff_C_mul, hL_coeff_top, hPn2_coeff_top,
      hPn1_coeff_top, hPn_coeff_top]
    ring
  have hPn2_coeff_sub :
      (genCharlierPoly μ (n + 2)).coeff (n + 1) =
        -(∑ j ∈ Finset.range (n + 2), betaCoeff μ j) := by
    have hsum := sum_betaCoeff_eq_neg_coeff hμ (n + 2)
    rw [ite_eq_right (Nat.succ_ne_zero (n + 1)), Nat.succ_sub_one] at hsum
    linarith
  have hPn1_coeff_sub : (genCharlierPoly μ (n + 1)).coeff (n + 1) = 1 := by
    have hc := (genCharlierPoly_monic μ (n + 1)).coeff_natDegree
    rwa [genCharlierPoly_natDegree] at hc
  have hPn_coeff_sub : (genCharlierPoly μ n).coeff (n + 1) = 0 :=
    coeff_eq_zero_of_natDegree_lt (by rw [genCharlierPoly_natDegree]; omega)
  have hL_coeff_sub :
      L.coeff (n + 1) = -(∑ j ∈ Finset.range n, betaCoeff μ j) - (n : ℝ) := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · dsimp only [L]
      rw [genCharlierPoly_zero, one_comp, mul_one, coeff_X_pow]
      simp
    · have hmul : L.coeff (n + 1) = ((genCharlierPoly μ n).comp (X - 1)).coeff (n - 1) := by
        dsimp only [L]
        have hidx : n + 1 = (n - 1) + 2 := by omega
        rw [hidx, coeff_X_pow_mul]
      rw [hmul]
      have hc := coeff_comp_X_add_C_sub_one hPn_mon hPn_deg hn (-1)
      rw [← X_sub_one_eq_X_add_C] at hc
      have hsum := sum_betaCoeff_eq_neg_coeff hμ n
      rw [ite_eq_right hn.ne'] at hsum
      linarith
  have hR_coeff_sub : R.coeff (n + 1) = 0 := by
    simp only [R, RHS, coeff_sub, coeff_add, coeff_C_mul, hL_coeff_sub, hPn2_coeff_sub,
      hPn1_coeff_sub, hPn_coeff_sub, c]
    rw [Finset.sum_range_succ, Finset.sum_range_succ]
    ring
  have hR_deg : R.natDegree ≤ n := by
    refine le_of_not_gt fun hgt ↦ ?_
    have hcases : R.natDegree = n + 1 ∨ R.natDegree = n + 2 := by omega
    have hlc : R.leadingCoeff = 0 := by
      rw [leadingCoeff]
      rcases hcases with h1 | h2
      · rw [h1]; exact hR_coeff_sub
      · rw [h2]; exact hR_coeff_top
    by_cases hR0 : R = 0
    · simp [hR0] at hgt
    · exact leadingCoeff_ne_zero.mpr hR0 hlc
  refine eq_zero_of_natDegree_le_of_inner_eq_zero hμ hR_deg fun m hm ↦ ?_
  simp only [R, RHS, L, genCharlierInner_sub_left, genCharlierInner_add_left,
    genCharlierInner_smul_left, genCharlierInner_X_sq_mul_comp_sub_one]
  rw [genCharlierInner_genCharlierPoly_of_ne hμ (by omega),
    genCharlierInner_genCharlierPoly_of_ne hμ (by omega)]
  rcases eq_or_lt_of_le hm with rfl | hlt
  · rw [genCharlierInner_self_comp_add_one hμ m, genCharlierInner_genCharlierPoly_self]
    ring
  · have hdeg_m1 : ((genCharlierPoly μ m).comp (X + 1)).natDegree < n := by
      rw [X_add_one_eq_X_add_C, natDegree_comp_X_add_C, genCharlierPoly_natDegree]
      exact hlt
    rw [genCharlierInner_comm,
      genCharlierInner_eq_zero_of_natDegree_lt hμ (Or.inr hdeg_m1),
      genCharlierInner_genCharlierPoly_of_ne hμ hlt.ne']
    ring

/-- Alternative structure relation obtained by eliminating `P_{n+2}` via the three-term
recurrence:
`x^2 P_n(x - 1) = (x + \beta_n - n) P_{n+1}(x) + (\mu - \gamma_{n+1}) P_n(x)`. -/
theorem X_sq_mul_genCharlierPoly_comp_sub_one_alt {μ : ℝ} (hμ : 0 < μ) (n : ℕ) :
    X ^ 2 * (genCharlierPoly μ n).comp (X - 1) =
      (X + C (betaCoeff μ n - (n : ℝ))) * genCharlierPoly μ (n + 1) +
        C (μ - gammaCoeff μ (n + 1)) * genCharlierPoly μ n := by
  have h1 := X_sq_mul_genCharlierPoly_comp_sub_one hμ n
  have h2 := three_term_recurrence hμ (n + 1)
  simp only [Nat.add_sub_cancel, map_sub, map_add] at h1 h2 ⊢
  linear_combination h1 - h2

/-! ### Nonvanishing at `0` and strict upper bound `0 < \gamma_n < \mu` -/

/-- Every generalized Charlier monic orthogonal polynomial satisfies `P_n(0) \ne 0`. -/
theorem eval_zero_genCharlierPoly_ne_zero {μ : ℝ} (hμ : 0 < μ) (n : ℕ) :
    (genCharlierPoly μ n).eval 0 ≠ 0 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [genCharlierPoly_zero]
  · intro hzero
    obtain ⟨S, hXS⟩ := X_dvd_iff.mpr ((coeff_zero_eq_eval_zero _).trans hzero)
    have hS0 : S ≠ 0 := by
      rintro rfl
      rw [mul_zero] at hXS
      exact genCharlierPoly_ne_zero μ n hXS
    have hS_deg : S.natDegree < n := by
      have hd := genCharlierPoly_natDegree μ n
      rw [hXS, natDegree_X_mul hS0] at hd
      omega
    have horth : genCharlierInner μ (X * S) S = 0 := by
      rw [← hXS, genCharlierInner_comm]
      exact genCharlierInner_eq_zero_of_natDegree_lt hμ (Or.inr hS_deg)
    obtain ⟨m₀, hm₀⟩ : ∃ m₀ : ℕ, S.eval ((m₀ + 1 : ℕ) : ℝ) ≠ 0 := by
      by_contra h
      push Not at h
      have hroot : ∀ m : ℕ, ((m + 1 : ℕ) : ℝ) ∈ S.roots := fun m ↦ (mem_roots hS0).mpr (h m)
      have hsub : Set.range (fun m : ℕ ↦ ((m + 1 : ℕ) : ℝ)) ⊆ {x : ℝ | x ∈ S.roots} := by
        rintro _ ⟨m, rfl⟩
        exact hroot m
      have hinj : Function.Injective (fun m : ℕ ↦ ((m + 1 : ℕ) : ℝ)) := by
        intro a b hab
        exact Nat.succ_injective (Nat.cast_injective hab)
      exact (Set.infinite_range_of_injective hinj).mono hsub S.roots.finite_toSet
    have hsum :
        Summable fun k : ℕ ↦ (X * S).eval (k : ℝ) * S.eval (k : ℝ) * genCharlierWeight μ k :=
      summable_eval_mul_eval_mul_genCharlierWeight μ (X * S) S
    have hpos :
        0 < (X * S).eval ((m₀ + 1 : ℕ) : ℝ) * S.eval ((m₀ + 1 : ℕ) : ℝ) *
          genCharlierWeight μ (m₀ + 1) := by
      have hrew :
          (X * S).eval ((m₀ + 1 : ℕ) : ℝ) * S.eval ((m₀ + 1 : ℕ) : ℝ) *
              genCharlierWeight μ (m₀ + 1) =
            ((m₀ + 1 : ℕ) : ℝ) * (S.eval ((m₀ + 1 : ℕ) : ℝ) * S.eval ((m₀ + 1 : ℕ) : ℝ)) *
              genCharlierWeight μ (m₀ + 1) := by
        simp only [eval_mul, eval_X]
        ring
      rw [hrew]
      have hw := genCharlierWeight_pos hμ (m₀ + 1)
      have hsq : 0 < S.eval ((m₀ + 1 : ℕ) : ℝ) * S.eval ((m₀ + 1 : ℕ) : ℝ) :=
        mul_self_pos.mpr hm₀
      positivity
    have hinner_pos : 0 < genCharlierInner μ (X * S) S := by
      rw [genCharlierInner_def]
      refine lt_of_lt_of_le hpos (hsum.le_tsum (m₀ + 1) fun k _ ↦ ?_)
      have hrew :
          (X * S).eval (k : ℝ) * S.eval (k : ℝ) * genCharlierWeight μ k =
            (k : ℝ) * (S.eval (k : ℝ) * S.eval (k : ℝ)) * genCharlierWeight μ k := by
        simp only [eval_mul, eval_X]
        ring
      rw [hrew]
      have hw := genCharlierWeight_nonneg hμ.le k
      have hk : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      have hsq : 0 ≤ S.eval (k : ℝ) * S.eval (k : ℝ) := mul_self_nonneg _
      positivity
    exact hinner_pos.ne' horth

/-- Strict upper bound `\gamma_n < \mu` for all `n \ge 1`. -/
theorem gammaCoeff_lt_mu {μ : ℝ} (hμ : 0 < μ) {n : ℕ} (hn : 1 ≤ n) :
    gammaCoeff μ n < μ := by
  let Q := X * (genCharlierPoly μ (n - 1)).comp (X - 1)
  have hcomp_mon : ((genCharlierPoly μ (n - 1)).comp (X - 1)).Monic := by
    rw [X_sub_one_eq_X_add_C]
    exact monic_comp_X_add_C (genCharlierPoly_monic μ (n - 1)) (-1)
  have hcomp_deg : ((genCharlierPoly μ (n - 1)).comp (X - 1)).natDegree = n - 1 := by
    rw [X_sub_one_eq_X_add_C, natDegree_comp_X_add_C, genCharlierPoly_natDegree]
  have hQ_mon : Q.Monic := monic_X.mul hcomp_mon
  have hQ_deg : Q.natDegree = n := by
    rw [natDegree_X_mul hcomp_mon.ne_zero, hcomp_deg]
    omega
  have hQ_zero : Q.eval 0 = 0 := by simp [Q]
  have hQP_ne : Q - genCharlierPoly μ n ≠ 0 := by
    intro h0
    have hev : (Q - genCharlierPoly μ n).eval 0 = 0 := by rw [h0, eval_zero]
    rw [eval_sub, hQ_zero, zero_sub, neg_eq_zero] at hev
    exact eval_zero_genCharlierPoly_ne_zero hμ n hev
  have hQP_deg : (Q - genCharlierPoly μ n).natDegree < n := by
    have hle : (Q - genCharlierPoly μ n).natDegree ≤ n :=
      (natDegree_sub_le _ _).trans (max_le hQ_deg.le (genCharlierPoly_natDegree μ n).le)
    refine lt_of_le_of_ne hle fun heq ↦ ?_
    have hc : (Q - genCharlierPoly μ n).coeff n = 0 := by
      rw [coeff_sub]
      have hc1 : Q.coeff n = 1 := by
        have hc' := hQ_mon.coeff_natDegree; rwa [hQ_deg] at hc'
      have hc2 : (genCharlierPoly μ n).coeff n = 1 := by
        have hc' := (genCharlierPoly_monic μ n).coeff_natDegree
        rwa [genCharlierPoly_natDegree] at hc'
      rw [hc1, hc2, sub_self]
    have hlc : (Q - genCharlierPoly μ n).leadingCoeff = 0 := by rw [leadingCoeff, heq, hc]
    exact leadingCoeff_ne_zero.mpr hQP_ne hlc
  have horth : genCharlierInner μ (Q - genCharlierPoly μ n) (genCharlierPoly μ n) = 0 :=
    genCharlierInner_eq_zero_of_natDegree_lt hμ (Or.inr hQP_deg)
  have hQ_decomp : Q = (Q - genCharlierPoly μ n) + genCharlierPoly μ n := by ring
  have hQQ_expand :
      genCharlierInner μ Q Q =
        genCharlierInner μ (Q - genCharlierPoly μ n) (Q - genCharlierPoly μ n) +
          genCharlierNormSq μ n := by
    conv_lhs => rw [hQ_decomp]
    rw [genCharlierInner_add_left, genCharlierInner_add_right, genCharlierInner_add_right,
      horth, genCharlierInner_comm μ (genCharlierPoly μ n) _, horth,
      genCharlierInner_genCharlierPoly_self]
    ring
  have hQQ_eq : genCharlierInner μ Q Q = μ * genCharlierNormSq μ (n - 1) := by
    have hX2 :
        genCharlierInner μ Q Q =
          genCharlierInner μ (X ^ 2 * (genCharlierPoly μ (n - 1)).comp (X - 1))
            ((genCharlierPoly μ (n - 1)).comp (X - 1)) := by
      dsimp only [Q]
      rw [genCharlierInner_X_mul_left, ← mul_assoc, ← sq, genCharlierInner_comm]
    rw [hX2, genCharlierInner_X_sq_mul_comp_sub_one, comp_assoc]
    have hcomp_id : ((X - 1 : ℝ[X]).comp (X + 1)) = X := by
      simp [sub_comp]
    rw [hcomp_id, comp_X, genCharlierInner_genCharlierPoly_self]
  have hdiff_pos : 0 < genCharlierInner μ (Q - genCharlierPoly μ n) (Q - genCharlierPoly μ n) :=
    genCharlierInner_self_pos hμ hQP_ne
  have hnorm_lt : genCharlierNormSq μ n < μ * genCharlierNormSq μ (n - 1) := by
    linarith
  rw [gammaCoeff_def, ite_eq_right (by omega), div_lt_iff₀ (genCharlierNormSq_pos hμ (n - 1))]
  exact hnorm_lt

/-! ### Local Laguerre--Freud system and scalar discrete equation -/

/-- Shifted diagonal recurrence coefficient `b_n = \beta_n - n` (`\label{eq:lf-shifted-beta}`). -/
@[expose] def shiftedBeta (μ : ℝ) (n : ℕ) : ℝ :=
  betaCoeff μ n - (n : ℝ)

theorem shiftedBeta_def (μ : ℝ) (n : ℕ) :
    shiftedBeta μ n = betaCoeff μ n - (n : ℝ) :=
  rfl

theorem betaCoeff_eq_add_shiftedBeta (μ : ℝ) (n : ℕ) :
    betaCoeff μ n = (n : ℝ) + shiftedBeta μ n := by
  rw [shiftedBeta_def]
  ring

/-- First local Laguerre--Freud equation
`\beta_n + \beta_{n-1} - n + 1 = \mu n / \gamma_n` for `n \ge 1`
(`\label{eq:laguerre-freud-first}`). -/
theorem laguerre_freud_first {μ : ℝ} (hμ : 0 < μ) {n : ℕ} (hn : 1 ≤ n) :
    betaCoeff μ n + betaCoeff μ (n - 1) - (n : ℝ) + 1 = μ * (n : ℝ) / gammaCoeff μ n := by
  have hstruct := X_sq_mul_genCharlierPoly_comp_sub_one hμ (n - 1)
  have hn1 : n - 1 + 1 = n := Nat.sub_add_cancel hn
  have hn2 : n - 1 + 2 = n + 1 := by omega
  rw [hn1, hn2] at hstruct
  have hinner := congrArg (fun p : ℝ[X] ↦ genCharlierInner μ p (genCharlierPoly μ n)) hstruct
  simp only [genCharlierInner_add_left, genCharlierInner_smul_left,
    genCharlierInner_X_sq_mul_comp_sub_one, genCharlierInner_genCharlierPoly_self,
    genCharlierInner_genCharlierPoly_of_ne hμ (by omega : n + 1 ≠ n),
    genCharlierInner_genCharlierPoly_of_ne hμ (by omega : n - 1 ≠ n),
    zero_add, mul_zero, add_zero] at hinner
  obtain ⟨S, hdecomp, hS⟩ := genCharlierPoly_comp_add_one_sub_self (μ := μ) n
  have hcomp :
      (genCharlierPoly μ n).comp (X + 1) =
        genCharlierPoly μ n + (C (n : ℝ) * genCharlierPoly μ (n - 1) + S) := by
    linear_combination hdecomp
  have hinner_n1 :
      genCharlierInner μ (genCharlierPoly μ (n - 1)) ((genCharlierPoly μ n).comp (X + 1)) =
        (n : ℝ) * genCharlierNormSq μ (n - 1) := by
    rw [hcomp, genCharlierInner_comm, genCharlierInner_add_left, genCharlierInner_add_left,
      genCharlierInner_smul_left, genCharlierInner_eq_zero_of_natDegree_lt hμ hS,
      genCharlierInner_genCharlierPoly_of_ne hμ (by omega : n ≠ n - 1),
      genCharlierInner_genCharlierPoly_self]
    ring
  rw [hinner_n1] at hinner
  have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by rw [Nat.cast_sub hn, Nat.cast_one]
  rw [hcast] at hinner
  have hγ : gammaCoeff μ n = genCharlierNormSq μ n / genCharlierNormSq μ (n - 1) := by
    rw [gammaCoeff_def, ite_eq_right (by omega)]
  have hhn_ne : genCharlierNormSq μ n ≠ 0 := (genCharlierNormSq_pos hμ n).ne'
  have hhn1_ne : genCharlierNormSq μ (n - 1) ≠ 0 := (genCharlierNormSq_pos hμ (n - 1)).ne'
  rw [hγ]
  field_simp
  linarith

/-- First shifted Laguerre--Freud equation
`(n + b_n + b_{n-1}) \gamma_n = \mu n` for `n \ge 1` (`\label{eq:hhr-shifted-first}`). -/
theorem hhr_shifted_first {μ : ℝ} (hμ : 0 < μ) {n : ℕ} (hn : 1 ≤ n) :
    ((n : ℝ) + shiftedBeta μ n + shiftedBeta μ (n - 1)) * gammaCoeff μ n = μ * (n : ℝ) := by
  have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by rw [Nat.cast_sub hn, Nat.cast_one]
  have hsum :
      (n : ℝ) + shiftedBeta μ n + shiftedBeta μ (n - 1) =
        betaCoeff μ n + betaCoeff μ (n - 1) - (n : ℝ) + 1 := by
    simp only [shiftedBeta_def, hcast]
    ring
  rw [hsum, laguerre_freud_first hμ hn, div_mul_cancel₀ _ (gammaCoeff_pos hμ hn).ne']

/-- Second local Laguerre--Freud equation
`(\gamma_{n+1} - \mu)(\gamma_n - \mu) = \mu (\beta_n - n)^2` for all `n \ge 0`
(`\label{eq:laguerre-freud-second}`). -/
theorem laguerre_freud_second {μ : ℝ} (hμ : 0 < μ) (n : ℕ) :
    (gammaCoeff μ (n + 1) - μ) * (gammaCoeff μ n - μ) = μ * (betaCoeff μ n - (n : ℝ)) ^ 2 := by
  have hP_ne : (genCharlierPoly μ n).eval 0 ≠ 0 := eval_zero_genCharlierPoly_ne_zero hμ n
  have hrec0 := congrArg (fun p : ℝ[X] ↦ p.eval 0) (three_term_recurrence hμ n)
  simp only [eval_mul, eval_X, zero_mul, eval_add, eval_C] at hrec0
  have halt0 := congrArg (fun p : ℝ[X] ↦ p.eval 0)
    (X_sq_mul_genCharlierPoly_comp_sub_one_alt hμ n)
  simp only [eval_mul, eval_pow, eval_X, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, zero_mul, eval_add, eval_C, zero_add] at halt0
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp only [gammaCoeff_zero, zero_mul, add_zero, Nat.cast_zero, sub_zero] at hrec0 halt0 ⊢
    have hrel :
        ((gammaCoeff μ 1 - μ) * (0 - μ) - μ * (betaCoeff μ 0) ^ 2) *
          (genCharlierPoly μ 0).eval 0 = 0 := by
      linear_combination (-μ) * (betaCoeff μ 0 * hrec0.symm - halt0.symm)
    exact sub_eq_zero.mp ((mul_eq_zero.mp hrel).resolve_right hP_ne)
  · have halt_pred := congrArg (fun p : ℝ[X] ↦ p.eval 0)
      (X_sq_mul_genCharlierPoly_comp_sub_one_alt hμ (n - 1))
    simp only [eval_mul, eval_pow, eval_X, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, zero_mul, eval_add, eval_C, zero_add] at halt_pred
    have hn1 : n - 1 + 1 = n := Nat.sub_add_cancel hn
    have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by rw [Nat.cast_sub hn, Nat.cast_one]
    rw [hn1, hcast] at halt_pred
    have hlf1 := hhr_shifted_first hμ hn
    simp only [shiftedBeta_def, hcast] at hlf1
    have hrel :
        ((gammaCoeff μ (n + 1) - μ) * (gammaCoeff μ n - μ) -
          μ * (betaCoeff μ n - (n : ℝ)) ^ 2) * (genCharlierPoly μ n).eval 0 = 0 := by
      linear_combination
        -(gammaCoeff μ n - μ) * halt0.symm +
        (gammaCoeff μ n - μ) * (betaCoeff μ n - (n : ℝ)) * hrec0.symm +
        gammaCoeff μ n * (betaCoeff μ n - (n : ℝ)) * halt_pred.symm -
        (betaCoeff μ n - (n : ℝ)) * (genCharlierPoly μ n).eval 0 * hlf1
    exact sub_eq_zero.mp ((mul_eq_zero.mp hrel).resolve_right hP_ne)

/-- Nonvanishing `b_n = \beta_n - n \ne 0` for all `n \ge 0`. -/
theorem shiftedBeta_ne_zero {μ : ℝ} (hμ : 0 < μ) (n : ℕ) :
    shiftedBeta μ n ≠ 0 := by
  intro h0
  have h1 : betaCoeff μ n - (n : ℝ) = 0 := h0
  have h2 := laguerre_freud_second hμ n
  rw [h1] at h2
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
    mul_eq_zero] at h2
  have hsucc : gammaCoeff μ (n + 1) < μ := gammaCoeff_lt_mu hμ (Nat.succ_pos n)
  rcases h2 with h2a | h2b
  · linarith
  · rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp only [gammaCoeff_zero, zero_sub, neg_eq_zero] at h2b
      exact hμ.ne' h2b
    · linarith [gammaCoeff_lt_mu hμ hn]

/-- Expression for `\gamma_n` in terms of `\beta_n, \beta_{n-1}`
(`\label{eq:gamma-from-beta-discrete}`). -/
theorem gammaCoeff_eq_mu_mul_div {μ : ℝ} (hμ : 0 < μ) {n : ℕ} (hn : 1 ≤ n) :
    gammaCoeff μ n = μ * (n : ℝ) / (betaCoeff μ n + betaCoeff μ (n - 1) - (n : ℝ) + 1) := by
  have h1 := laguerre_freud_first hμ hn
  have hγ_ne : gammaCoeff μ n ≠ 0 := (gammaCoeff_pos hμ hn).ne'
  have hden_ne : betaCoeff μ n + betaCoeff μ (n - 1) - (n : ℝ) + 1 ≠ 0 := by
    rw [h1]
    exact div_ne_zero (mul_ne_zero hμ.ne' (Nat.cast_ne_zero.mpr (by omega))) hγ_ne
  rw [eq_div_iff hden_ne]
  rw [eq_div_iff hγ_ne] at h1
  linarith

/-- Recursive update for `\gamma_{n+1}` (`\label{eq:gamma-next-discrete}`). -/
theorem gammaCoeff_succ_eq {μ : ℝ} (hμ : 0 < μ) (n : ℕ) :
    gammaCoeff μ (n + 1) =
      μ + μ * (betaCoeff μ n - (n : ℝ)) ^ 2 / (gammaCoeff μ n - μ) := by
  have hne : gammaCoeff μ n - μ ≠ 0 := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [hμ.ne']
    · linarith [gammaCoeff_lt_mu hμ hn]
  have h2 := laguerre_freud_second hμ n
  have hsub :
      gammaCoeff μ (n + 1) - μ = μ * (betaCoeff μ n - (n : ℝ)) ^ 2 / (gammaCoeff μ n - μ) :=
    eq_div_of_mul_eq hne h2
  linarith

/-- Recursive update for `\beta_{n+1}` (`\label{eq:beta-next-discrete}`). -/
theorem betaCoeff_succ_eq {μ : ℝ} (hμ : 0 < μ) (n : ℕ) :
    betaCoeff μ (n + 1) =
      μ * ((n + 1 : ℕ) : ℝ) / gammaCoeff μ (n + 1) - betaCoeff μ n + (n : ℝ) := by
  have h1 := laguerre_freud_first hμ (Nat.succ_pos n)
  simp only [Nat.succ_sub_one, Nat.cast_succ] at h1 ⊢
  linarith

/-- Scalar second-order difference equation satisfied by `\{\beta_n\}_{n \ge 0}`
(`\label{eq:scalar-discrete-beta}`). -/
theorem scalar_discrete_beta {μ : ℝ} (hμ : 0 < μ) {n : ℕ} (hn : 1 ≤ n) :
    (((n + 1 : ℕ) : ℝ) / (betaCoeff μ (n + 1) + betaCoeff μ n - (n : ℝ)) - 1) *
      ((n : ℝ) / (betaCoeff μ n + betaCoeff μ (n - 1) - (n : ℝ) + 1) - 1) =
      (betaCoeff μ n - (n : ℝ)) ^ 2 / μ := by
  have h1 := laguerre_freud_first hμ hn
  have h2 := laguerre_freud_first hμ (Nat.succ_pos n)
  simp only [Nat.succ_sub_one, Nat.cast_succ] at h2 ⊢
  have hγn_ne : gammaCoeff μ n ≠ 0 := (gammaCoeff_pos hμ hn).ne'
  have hγn1_ne : gammaCoeff μ (n + 1) ≠ 0 := (gammaCoeff_pos hμ (Nat.succ_pos n)).ne'
  have hden1 : betaCoeff μ n + betaCoeff μ (n - 1) - (n : ℝ) + 1 ≠ 0 := by
    rw [h1]; exact div_ne_zero (mul_ne_zero hμ.ne' (Nat.cast_ne_zero.mpr (by omega))) hγn_ne
  have h2_eq :
      betaCoeff μ (n + 1) + betaCoeff μ n - (n : ℝ) =
        μ * ((n : ℝ) + 1) / gammaCoeff μ (n + 1) := by
    linarith
  have hden2 : betaCoeff μ (n + 1) + betaCoeff μ n - (n : ℝ) ≠ 0 := by
    rw [h2_eq]
    exact div_ne_zero (mul_ne_zero hμ.ne' (by positivity)) hγn1_ne
  have hf1 :
      (n : ℝ) / (betaCoeff μ n + betaCoeff μ (n - 1) - (n : ℝ) + 1) - 1 =
        (gammaCoeff μ n - μ) / μ := by
    rw [div_sub_one hden1, div_eq_div_iff hden1 hμ.ne']
    have h1' : (betaCoeff μ n + betaCoeff μ (n - 1) - (n : ℝ) + 1) * gammaCoeff μ n =
        μ * (n : ℝ) := by
      rw [h1, div_mul_cancel₀ _ hγn_ne]
    linear_combination -h1'
  have hf2 :
      ((n : ℝ) + 1) / (betaCoeff μ (n + 1) + betaCoeff μ n - (n : ℝ)) - 1 =
        (gammaCoeff μ (n + 1) - μ) / μ := by
    rw [div_sub_one hden2, div_eq_div_iff hden2 hμ.ne']
    have h2' : (betaCoeff μ (n + 1) + betaCoeff μ n - (n : ℝ)) * gammaCoeff μ (n + 1) =
        μ * ((n : ℝ) + 1) := by
      rw [h2_eq, div_mul_cancel₀ _ hγn1_ne]
    linear_combination -h2'
  rw [hf2, hf1, div_mul_div_comm, laguerre_freud_second hμ n]
  field_simp [hμ.ne']

/-! ### Shifted and original Hounkonnou--Hounga--Ronveaux (HHR) cumulative systems -/

/-- Second shifted Laguerre--Freud equation
`\mu n (b_{n-1} - b_n) = \gamma_n (\gamma_{n+1} - \gamma_{n-1})` for `n \ge 1`
(`\label{eq:hhr-shifted-second}`). -/
theorem hhr_shifted_second {μ : ℝ} (hμ : 0 < μ) {n : ℕ} (hn : 1 ≤ n) :
    μ * (n : ℝ) * (shiftedBeta μ (n - 1) - shiftedBeta μ n) =
      gammaCoeff μ n * (gammaCoeff μ (n + 1) - gammaCoeff μ (n - 1)) := by
  have h2_n := laguerre_freud_second hμ n
  have h2_pred := laguerre_freud_second hμ (n - 1)
  rw [Nat.sub_add_cancel hn] at h2_pred
  have h1 := hhr_shifted_first hμ hn
  have hne : gammaCoeff μ n - μ ≠ 0 := by linarith [gammaCoeff_lt_mu hμ hn]
  have hmul :
      (gammaCoeff μ n - μ) *
        (μ * (n : ℝ) * (shiftedBeta μ (n - 1) - shiftedBeta μ n) -
          gammaCoeff μ n * (gammaCoeff μ (n + 1) - gammaCoeff μ (n - 1))) = 0 := by
    simp only [shiftedBeta_def] at h1 ⊢
    linear_combination
      -gammaCoeff μ n * (h2_n - h2_pred) +
      μ * (betaCoeff μ (n - 1) - ((n - 1 : ℕ) : ℝ) - (betaCoeff μ n - (n : ℝ))) * h1
  exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hne)

private lemma sum_mul_sub_shiftedBeta (μ : ℝ) (n : ℕ) :
    ∑ k ∈ Finset.Icc 1 n, (k : ℝ) * (shiftedBeta μ (k - 1) - shiftedBeta μ k) =
      (∑ j ∈ Finset.range n, shiftedBeta μ j) - (n : ℝ) * shiftedBeta μ n := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_Icc_succ_top (Nat.le_add_left 1 m), ih, Finset.sum_range_succ]
    simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
    ring

private lemma sum_gamma_mul_sub (μ : ℝ) (n : ℕ) :
    ∑ k ∈ Finset.Icc 1 n, gammaCoeff μ k * (gammaCoeff μ (k + 1) - gammaCoeff μ (k - 1)) =
      gammaCoeff μ n * gammaCoeff μ (n + 1) := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_Icc_succ_top (Nat.le_add_left 1 m), ih]
    simp only [Nat.add_sub_cancel]
    ring

/-- Cumulative elimination identity
`\mu (\sum_{j=0}^{n-1} b_j - n b_n) = \gamma_n \gamma_{n+1}`
(`\label{eq:lf-cumulative-identity}`). -/
theorem lf_cumulative_identity {μ : ℝ} (hμ : 0 < μ) (n : ℕ) :
    μ * ((∑ j ∈ Finset.range n, shiftedBeta μ j) - (n : ℝ) * shiftedBeta μ n) =
      gammaCoeff μ n * gammaCoeff μ (n + 1) := by
  rw [← sum_mul_sub_shiftedBeta μ n, Finset.mul_sum, ← sum_gamma_mul_sub μ n]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
  rw [← mul_assoc]
  exact hhr_shifted_second hμ hk1

/-- Shifted cumulative sum relation
`\gamma_n + \gamma_{n+1} = \sum_{j=0}^{n-1} b_j - b_n^2 - n b_n + \mu`
(`\label{eq:hhr-shifted-sum-relation}`). -/
theorem hhr_shifted_sum_relation {μ : ℝ} (hμ : 0 < μ) (n : ℕ) :
    gammaCoeff μ n + gammaCoeff μ (n + 1) =
      (∑ j ∈ Finset.range n, shiftedBeta μ j) - (shiftedBeta μ n) ^ 2 -
        (n : ℝ) * shiftedBeta μ n + μ := by
  have hcum := lf_cumulative_identity hμ n
  have h2 := laguerre_freud_second hμ n
  simp only [shiftedBeta_def] at hcum ⊢
  have hmul :
      μ *
        (gammaCoeff μ n + gammaCoeff μ (n + 1) -
          ((∑ j ∈ Finset.range n, (betaCoeff μ j - (j : ℝ))) -
            (betaCoeff μ n - (n : ℝ)) ^ 2 - (n : ℝ) * (betaCoeff μ n - (n : ℝ)) + μ)) = 0 := by
    linear_combination -hcum - h2
  exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hμ.ne')

private lemma sum_nat_cast_eq_choose_two (n : ℕ) :
    ∑ j ∈ Finset.range n, (j : ℝ) = ((n.choose 2 : ℕ) : ℝ) := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih, Nat.choose_succ_succ, Nat.choose_one_right]
    push_cast
    ring

/-- First original Hounkonnou--Hounga--Ronveaux Laguerre--Freud equation
`\gamma_n + \gamma_{n+1} = -\binom{n}{2} - \beta_n^2 + n \beta_n + \sum_{j=0}^{n-1} \beta_j + \mu`
for all `n \ge 0` (`\label{eq:hhr-original-first}`). -/
theorem hhr_original_first {μ : ℝ} (hμ : 0 < μ) (n : ℕ) :
    gammaCoeff μ n + gammaCoeff μ (n + 1) =
      -((n.choose 2 : ℕ) : ℝ) - (betaCoeff μ n) ^ 2 + (n : ℝ) * betaCoeff μ n +
        (∑ j ∈ Finset.range n, betaCoeff μ j) + μ := by
  rw [hhr_shifted_sum_relation hμ n]
  simp only [shiftedBeta_def, Finset.sum_sub_distrib, sum_nat_cast_eq_choose_two]
  ring

private lemma choose_succ_three_sub (n : ℕ) :
    (((n + 2).choose 3 : ℕ) : ℝ) - (((n + 1).choose 3 : ℕ) : ℝ) =
      (((n + 1).choose 2 : ℕ) : ℝ) := by
  rw [Nat.choose_succ_succ (n + 1) 2]
  push_cast
  ring

/-- Second original Hounkonnou--Hounga--Ronveaux Laguerre--Freud equation
`(\beta_n + \beta_{n+1}) \gamma_{n+1} = -n \sum_{j=0}^n \beta_j + n \gamma_{n+1} +
\binom{n+1}{3} + \sum_{j=0}^n \beta_j^2 + 2 \sum_{j=1}^n \gamma_j + \gamma_{n+1}` for all
`n \ge 0` (`\label{eq:hhr-original-second}`). -/
theorem hhr_original_second {μ : ℝ} (hμ : 0 < μ) (n : ℕ) :
    (betaCoeff μ n + betaCoeff μ (n + 1)) * gammaCoeff μ (n + 1) =
      -(n : ℝ) * (∑ j ∈ Finset.range (n + 1), betaCoeff μ j) + (n : ℝ) * gammaCoeff μ (n + 1) +
        (((n + 1).choose 3 : ℕ) : ℝ) + (∑ j ∈ Finset.range (n + 1), (betaCoeff μ j) ^ 2) +
        2 * (∑ j ∈ Finset.Icc 1 n, gammaCoeff μ j) + gammaCoeff μ (n + 1) := by
  induction n with
  | zero =>
    have hch0 : (1 : ℕ).choose 3 = 0 := Nat.choose_eq_zero_of_lt (by omega)
    simp only [Finset.range_one, Finset.sum_singleton, Nat.cast_zero, neg_zero, zero_mul,
      zero_add, hch0, Finset.Icc_eq_empty_of_lt Nat.one_pos, Finset.sum_empty, mul_zero,
      add_zero]
    have h1 := hhr_shifted_first hμ (n := 1) le_rfl
    simp only [shiftedBeta_def, Nat.sub_self, Nat.cast_zero, sub_zero, Nat.cast_one,
      mul_one] at h1
    rw [gammaCoeff_one_eq_sub_sq hμ] at h1 ⊢
    linarith
  | succ m ih =>
    have hstep (k : ℕ) :
        (betaCoeff μ k + betaCoeff μ (k + 1)) * gammaCoeff μ (k + 1) =
          μ * ((k + 1 : ℕ) : ℝ) + (k : ℝ) * gammaCoeff μ (k + 1) := by
      have hk := hhr_shifted_first hμ (Nat.succ_pos k)
      simp only [shiftedBeta_def, Nat.succ_sub_one, Nat.cast_succ] at hk ⊢
      linarith
    have hfirst :
        gammaCoeff μ (m + 1) + gammaCoeff μ (m + 2) =
          -(((m + 1).choose 2 : ℕ) : ℝ) - (betaCoeff μ (m + 1)) ^ 2 +
            ((m + 1 : ℕ) : ℝ) * betaCoeff μ (m + 1) +
            (∑ j ∈ Finset.range (m + 1), betaCoeff μ j) + μ :=
      hhr_original_first hμ (m + 1)
    have hch := choose_succ_three_sub m
    have hs_m := hstep m
    have hs_m1 := hstep (m + 1)
    have hdiff :
        (betaCoeff μ (m + 1) + betaCoeff μ (m + 2)) * gammaCoeff μ (m + 2) -
          (betaCoeff μ m + betaCoeff μ (m + 1)) * gammaCoeff μ (m + 1) =
          -(∑ j ∈ Finset.range (m + 1), betaCoeff μ j) -
            ((m + 1 : ℕ) : ℝ) * betaCoeff μ (m + 1) +
            ((m + 1 : ℕ) : ℝ) * gammaCoeff μ (m + 2) - (m : ℝ) * gammaCoeff μ (m + 1) +
            (((m + 1).choose 2 : ℕ) : ℝ) + (betaCoeff μ (m + 1)) ^ 2 +
            2 * gammaCoeff μ (m + 1) + gammaCoeff μ (m + 2) - gammaCoeff μ (m + 1) := by
      push_cast at hs_m hs_m1 hfirst ⊢
      linear_combination hs_m1 - hs_m - hfirst
    have hs1 :
        ∑ j ∈ Finset.range (m + 2), betaCoeff μ j =
          (∑ j ∈ Finset.range (m + 1), betaCoeff μ j) + betaCoeff μ (m + 1) :=
      Finset.sum_range_succ _ (m + 1)
    have hs2 :
        ∑ j ∈ Finset.range (m + 2), (betaCoeff μ j) ^ 2 =
          (∑ j ∈ Finset.range (m + 1), (betaCoeff μ j) ^ 2) + (betaCoeff μ (m + 1)) ^ 2 :=
      Finset.sum_range_succ _ (m + 1)
    have hg :
        ∑ j ∈ Finset.Icc 1 (m + 1), gammaCoeff μ j =
          (∑ j ∈ Finset.Icc 1 m, gammaCoeff μ j) + gammaCoeff μ (m + 1) :=
      Finset.sum_Icc_succ_top (Nat.le_add_left 1 m) (fun j ↦ gammaCoeff μ j)
    rw [hs1, hs2, hg, show m + 1 + 1 = m + 2 from rfl]
    push_cast at hdiff hch ⊢
    linear_combination ih + hdiff - hch

/-- Explicit algebraic reduction from the shifted Hounkonnou--Hounga--Ronveaux equations
(`\eqref{eq:hhr-shifted-sum-relation}`, `\eqref{eq:hhr-shifted-first}`,
`\eqref{eq:hhr-shifted-second}`) to the local Laguerre--Freud equations
(`\eqref{eq:laguerre-freud-first}`, `\eqref{eq:laguerre-freud-second}`) and the scalar
second-order difference equation (`\eqref{eq:scalar-discrete-beta}`). -/
theorem laguerre_freud_of_shifted_hhr {μ : ℝ} (hμ : μ ≠ 0) {β γ : ℕ → ℝ}
    (hγ₀ : γ 0 = 0) (hγ_ne : ∀ {n : ℕ}, 1 ≤ n → γ n ≠ 0)
    (h_sum :
      ∀ n : ℕ,
        γ n + γ (n + 1) =
          (∑ j ∈ Finset.range n, (β j - (j : ℝ))) - (β n - (n : ℝ)) ^ 2 -
            (n : ℝ) * (β n - (n : ℝ)) + μ)
    (h_first :
      ∀ {n : ℕ}, 1 ≤ n →
        ((n : ℝ) + (β n - (n : ℝ)) + (β (n - 1) - ((n - 1 : ℕ) : ℝ))) * γ n = μ * (n : ℝ))
    (h_second :
      ∀ {n : ℕ}, 1 ≤ n →
        μ * (n : ℝ) * ((β (n - 1) - ((n - 1 : ℕ) : ℝ)) - (β n - (n : ℝ))) =
          γ n * (γ (n + 1) - γ (n - 1))) :
    (∀ {n : ℕ}, 1 ≤ n → β n + β (n - 1) - (n : ℝ) + 1 = μ * (n : ℝ) / γ n) ∧
    (∀ n : ℕ, (γ (n + 1) - μ) * (γ n - μ) = μ * (β n - (n : ℝ)) ^ 2) ∧
    (∀ {n : ℕ}, 1 ≤ n →
      (((n + 1 : ℕ) : ℝ) / (β (n + 1) + β n - (n : ℝ)) - 1) *
        ((n : ℝ) / (β n + β (n - 1) - (n : ℝ) + 1) - 1) =
        (β n - (n : ℝ)) ^ 2 / μ) := by
  have hlf1 : ∀ {n : ℕ}, 1 ≤ n → β n + β (n - 1) - (n : ℝ) + 1 = μ * (n : ℝ) / γ n := by
    intro n hn
    have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by rw [Nat.cast_sub hn, Nat.cast_one]
    have h1 := h_first hn
    rw [hcast] at h1
    rw [eq_div_iff (hγ_ne hn)]
    linarith
  have hlf2 : ∀ n : ℕ, (γ (n + 1) - μ) * (γ n - μ) = μ * (β n - (n : ℝ)) ^ 2 := by
    let b : ℕ → ℝ := fun k ↦ β k - (k : ℝ)
    have hsum_left :
        ∀ k : ℕ,
          ∑ j ∈ Finset.Icc 1 k, (j : ℝ) * (b (j - 1) - b j) =
            (∑ j ∈ Finset.range k, b j) - (k : ℝ) * b k := by
      intro k
      induction k with
      | zero => simp
      | succ m ih =>
        rw [Finset.sum_Icc_succ_top (Nat.le_add_left 1 m), ih, Finset.sum_range_succ]
        simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
        ring
    have hsum_right :
        ∀ k : ℕ,
          ∑ j ∈ Finset.Icc 1 k, γ j * (γ (j + 1) - γ (j - 1)) = γ k * γ (k + 1) := by
      intro k
      induction k with
      | zero => simp [hγ₀]
      | succ m ih =>
        rw [Finset.sum_Icc_succ_top (Nat.le_add_left 1 m), ih]
        simp only [Nat.add_sub_cancel]
        ring
    intro n
    have hcum : μ * ((∑ j ∈ Finset.range n, b j) - (n : ℝ) * b n) = γ n * γ (n + 1) := by
      rw [← hsum_left n, Finset.mul_sum, ← hsum_right n]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [← mul_assoc]
      exact h_second (Finset.mem_Icc.mp hk).1
    have hs := h_sum n
    have hmul :
        μ * ((γ (n + 1) - μ) * (γ n - μ) - μ * (β n - (n : ℝ)) ^ 2) = 0 := by
      dsimp only [b] at hcum
      linear_combination -μ * hcum - μ ^ 2 * hs
    exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hμ)
  refine ⟨hlf1, hlf2, ?_⟩
  intro n hn
  have h1 := hlf1 hn
  have h2 := hlf1 (Nat.succ_pos n)
  simp only [Nat.succ_sub_one, Nat.cast_succ] at h2 ⊢
  have hden1 : β n + β (n - 1) - (n : ℝ) + 1 ≠ 0 := by
    rw [h1]
    exact div_ne_zero (mul_ne_zero hμ (Nat.cast_ne_zero.mpr (by omega))) (hγ_ne hn)
  have h2_eq : β (n + 1) + β n - (n : ℝ) = μ * ((n : ℝ) + 1) / γ (n + 1) := by
    linarith
  have hden2 : β (n + 1) + β n - (n : ℝ) ≠ 0 := by
    rw [h2_eq]
    exact div_ne_zero (mul_ne_zero hμ (by positivity)) (hγ_ne (Nat.succ_pos n))
  have hf1 :
      (n : ℝ) / (β n + β (n - 1) - (n : ℝ) + 1) - 1 = (γ n - μ) / μ := by
    rw [div_sub_one hden1, div_eq_div_iff hden1 hμ]
    have h1' : (β n + β (n - 1) - (n : ℝ) + 1) * γ n = μ * (n : ℝ) := by
      rw [h1, div_mul_cancel₀ _ (hγ_ne hn)]
    linear_combination -h1'
  have hf2 :
      ((n : ℝ) + 1) / (β (n + 1) + β n - (n : ℝ)) - 1 = (γ (n + 1) - μ) / μ := by
    rw [div_sub_one hden2, div_eq_div_iff hden2 hμ]
    have h2' : (β (n + 1) + β n - (n : ℝ)) * γ (n + 1) = μ * ((n : ℝ) + 1) := by
      rw [h2_eq, div_mul_cancel₀ _ (hγ_ne (Nat.succ_pos n))]
    linear_combination -h2'
  rw [hf2, hf1, div_mul_div_comm, hlf2 n]
  field_simp [hμ]

/-! ### Large-degree bounds and leading asymptotics -/

/-- Uniform bound `|\beta_n - n| < \sqrt{\mu}` for all `n \ge 0`. -/
theorem abs_betaCoeff_sub_nat_lt_sqrt {μ : ℝ} (hμ : 0 < μ) (n : ℕ) :
    |betaCoeff μ n - (n : ℝ)| < Real.sqrt μ := by
  have h2 := laguerre_freud_second hμ n
  have hγn1_pos : 0 < gammaCoeff μ (n + 1) := gammaCoeff_pos hμ (Nat.succ_pos n)
  have hγn1_lt : gammaCoeff μ (n + 1) < μ := gammaCoeff_lt_mu hμ (Nat.succ_pos n)
  have hγn_nonneg : 0 ≤ gammaCoeff μ n := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · exact (gammaCoeff_pos hμ hn).le
  have hγn_lt : gammaCoeff μ n < μ := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simpa using hμ
    · exact gammaCoeff_lt_mu hμ hn
  have hprod_lt : (μ - gammaCoeff μ (n + 1)) * (μ - gammaCoeff μ n) < μ * μ := by
    have ha2 : μ - gammaCoeff μ (n + 1) < μ := by linarith
    have hb1 : 0 < μ - gammaCoeff μ n := by linarith
    have hb2 : μ - gammaCoeff μ n ≤ μ := by linarith
    calc
      (μ - gammaCoeff μ (n + 1)) * (μ - gammaCoeff μ n) < μ * (μ - gammaCoeff μ n) :=
        mul_lt_mul_of_pos_right ha2 hb1
      _ ≤ μ * μ := mul_le_mul_of_nonneg_left hb2 hμ.le
  have hsq_lt : μ * (betaCoeff μ n - (n : ℝ)) ^ 2 < μ * (Real.sqrt μ) ^ 2 := by
    rw [Real.sq_sqrt hμ.le]
    have hrew : μ * (betaCoeff μ n - (n : ℝ)) ^ 2 =
        (μ - gammaCoeff μ (n + 1)) * (μ - gammaCoeff μ n) := by
      linarith
    rw [hrew, ← sq] at *
    exact hprod_lt
  have hsq_lt' : (betaCoeff μ n - (n : ℝ)) ^ 2 < (Real.sqrt μ) ^ 2 :=
    lt_of_mul_lt_mul_left hsq_lt hμ.le
  exact abs_lt.mpr (abs_lt_of_sq_lt_sq' hsq_lt' (Real.sqrt_nonneg μ))

/-- Quantitative rate `0 < \mu - \gamma_n < 2 \mu \sqrt{\mu} / n` for all `n \ge 1`. -/
theorem sub_gammaCoeff_lt {μ : ℝ} (hμ : 0 < μ) {n : ℕ} (hn : 1 ≤ n) :
    μ - gammaCoeff μ n < 2 * μ * Real.sqrt μ / (n : ℝ) := by
  have h1 := hhr_shifted_first hμ hn
  have hγ_pos : 0 < gammaCoeff μ n := gammaCoeff_pos hμ hn
  have hγ_lt : gammaCoeff μ n < μ := gammaCoeff_lt_mu hμ hn
  have hb_sum_lt : shiftedBeta μ n + shiftedBeta μ (n - 1) < 2 * Real.sqrt μ := by
    have hbn : shiftedBeta μ n < Real.sqrt μ :=
      lt_of_le_of_lt (le_abs_self _) (abs_betaCoeff_sub_nat_lt_sqrt hμ n)
    have hbn1 : shiftedBeta μ (n - 1) < Real.sqrt μ :=
      lt_of_le_of_lt (le_abs_self _) (abs_betaCoeff_sub_nat_lt_sqrt hμ (n - 1))
    linarith
  have hprod :
      (μ - gammaCoeff μ n) * (n : ℝ) =
        (shiftedBeta μ n + shiftedBeta μ (n - 1)) * gammaCoeff μ n := by
    linear_combination -h1
  have hbound : (μ - gammaCoeff μ n) * (n : ℝ) < 2 * μ * Real.sqrt μ := by
    rw [hprod]
    have hstep1 :
        (shiftedBeta μ n + shiftedBeta μ (n - 1)) * gammaCoeff μ n <
          (2 * Real.sqrt μ) * gammaCoeff μ n :=
      mul_lt_mul_of_pos_right hb_sum_lt hγ_pos
    have hstep2 : (2 * Real.sqrt μ) * gammaCoeff μ n < (2 * Real.sqrt μ) * μ :=
      mul_lt_mul_of_pos_left hγ_lt (by positivity)
    linarith
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  exact (lt_div_iff₀ hn_pos).mpr hbound

/-- Convergence `\gamma_n \to \mu` as `n \to \infty`
(`\label{eq:numerical-leading-asymptotics}`). -/
theorem tendsto_gammaCoeff {μ : ℝ} (hμ : 0 < μ) :
    Filter.Tendsto (fun n : ℕ ↦ gammaCoeff μ n) Filter.atTop (𝓝 μ) := by
  have hupper :
      Filter.Tendsto (fun n : ℕ ↦ 2 * μ * Real.sqrt μ / (n : ℝ)) Filter.atTop (𝓝 0) :=
    (tendsto_const_nhds (x := 2 * μ * Real.sqrt μ)).div_atTop tendsto_natCast_atTop_atTop
  have hdiff_tendsto :
      Filter.Tendsto (fun n : ℕ ↦ μ - gammaCoeff μ n) Filter.atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (g := fun _ : ℕ ↦ (0 : ℝ)) (h := fun n : ℕ ↦ 2 * μ * Real.sqrt μ / (n : ℝ))
      tendsto_const_nhds hupper ?_ ?_
    · filter_upwards [eventually_ge_atTop 1] with n hn
      exact (sub_pos.mpr (gammaCoeff_lt_mu hμ hn)).le
    · filter_upwards [eventually_ge_atTop 1] with n hn
      exact (sub_gammaCoeff_lt hμ hn).le
  have heq : (fun n : ℕ ↦ gammaCoeff μ n) = fun n : ℕ ↦ μ - (μ - gammaCoeff μ n) := by
    ext n; ring
  rw [heq]
  simpa using (tendsto_const_nhds (x := μ)).sub hdiff_tendsto

/-- Convergence `\beta_n - n \to 0` as `n \to \infty`. -/
theorem tendsto_betaCoeff_sub_nat {μ : ℝ} (hμ : 0 < μ) :
    Filter.Tendsto (fun n : ℕ ↦ betaCoeff μ n - (n : ℝ)) Filter.atTop (𝓝 0) := by
  have hsq :
      Filter.Tendsto (fun n : ℕ ↦ (betaCoeff μ n - (n : ℝ)) ^ 2) Filter.atTop (𝓝 0) := by
    have heq :
        (fun n : ℕ ↦ (betaCoeff μ n - (n : ℝ)) ^ 2) =
          fun n : ℕ ↦ (gammaCoeff μ (n + 1) - μ) * (gammaCoeff μ n - μ) / μ := by
      ext n
      rw [laguerre_freud_second hμ n, mul_div_cancel_left₀ _ hμ.ne']
    rw [heq]
    have hγ1 :
        Filter.Tendsto (fun n : ℕ ↦ gammaCoeff μ (n + 1) - μ) Filter.atTop (𝓝 0) := by
      simpa using ((tendsto_gammaCoeff hμ).comp (tendsto_add_atTop_nat 1)).sub
        (tendsto_const_nhds (x := μ))
    have hγ0 : Filter.Tendsto (fun n : ℕ ↦ gammaCoeff μ n - μ) Filter.atTop (𝓝 0) := by
      simpa using (tendsto_gammaCoeff hμ).sub (tendsto_const_nhds (x := μ))
    simpa using (hγ1.mul hγ0).div_const μ
  have habs :
      Filter.Tendsto (fun n : ℕ ↦ |betaCoeff μ n - (n : ℝ)|) Filter.atTop (𝓝 0) := by
    have heq :
        (fun n : ℕ ↦ |betaCoeff μ n - (n : ℝ)|) =
          fun n : ℕ ↦ Real.sqrt ((betaCoeff μ n - (n : ℝ)) ^ 2) := by
      ext n; rw [Real.sqrt_sq_eq_abs]
    rw [heq]
    have hsqrt :
        Filter.Tendsto (fun n : ℕ ↦ Real.sqrt ((betaCoeff μ n - (n : ℝ)) ^ 2))
          Filter.atTop (𝓝 (Real.sqrt 0)) :=
      (Real.continuous_sqrt.tendsto 0).comp hsq
    simpa using hsqrt
  rw [tendsto_zero_iff_abs_tendsto_zero]
  exact habs

/-- Leading asymptotic `\beta_n / n \to 1` as `n \to \infty`
(`\label{eq:numerical-leading-asymptotics}`). -/
theorem tendsto_betaCoeff_div_nat {μ : ℝ} (hμ : 0 < μ) :
    Filter.Tendsto (fun n : ℕ ↦ betaCoeff μ n / (n : ℝ)) Filter.atTop (𝓝 1) := by
  have hratio :
      Filter.Tendsto (fun n : ℕ ↦ (betaCoeff μ n - (n : ℝ)) / (n : ℝ)) Filter.atTop (𝓝 0) := by
    have hinv : Filter.Tendsto (fun n : ℕ ↦ ((n : ℝ))⁻¹) Filter.atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
    simpa [div_eq_mul_inv] using (tendsto_betaCoeff_sub_nat hμ).mul hinv
  have hev :
      (fun n : ℕ ↦ betaCoeff μ n / (n : ℝ)) =ᶠ[Filter.atTop]
        fun n : ℕ ↦ 1 + (betaCoeff μ n - (n : ℝ)) / (n : ℝ) := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp [hn_ne]
    ring
  rw [tendsto_congr' hev]
  simpa using tendsto_const_nhds.add hratio

end Papers.arxiv_2609_35895
