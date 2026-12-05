module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joao Luiz de Oliveira Madeira, Marcel
   Ortgiese, Sarah Penington, "Can deleterious mutations surf deterministic population waves?",
   arXiv:2607.12864, https://arxiv.org/abs/2607.12864. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2607_12864.SolutionDefs

import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Degree.SmallDegree
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Spatial Muller's Ratchet: Weak Selection–Low Mutation Regime and Population Dynamics

Concrete fitness sequences, weak selection–low mutation convergence of the rescaled equilibrium
mutational profile $(\alpha^{(n)}_k)_{k \in \mathbb{N}_0}$ to the Poisson equilibrium profile
$(\hat{\alpha}_k)_{k \in \mathbb{N}_0}$ in `ℓ¹(ℕ, ℝ)`, Foutel-Rodier–Etheridge and strong Allee
birth–death polynomial regimes, and intended-domain non-vacuity initial profiles for the
deterministic spatial Muller's ratchet (`arXiv:2607.12864`), proved under standard Lean axioms.

## Main declarations

* `geometricFitnessSeq`, `epistaticFitnessSeq`: multiplicative fitness $s_k = (1 - s)^k$ and
  epistatic reciprocal fitness $s_k = 1 / (k + 1)$, with `IsFitnessSeq` and `StrictAnti` proofs.
* `weakSelectionAlphaSeq`, `poissonAlphaSeq`, `tendsto_weakSelectionAlphaSeq`,
  `tendsto_weakSelectionAlphaSeq_div_norm`: equilibrium profile $\alpha^{(n)} \in \ell_1$ in the
  weak selection–low mutation regime ($n s^{(n)} \to s$, $n \mu^{(n)} \to \mu$), Poisson profile
  $\hat{\alpha}_k = (\mu / s)^k / k!$, $\ell_1$ convergence $\alpha^{(n)} \to \hat{\alpha}$, and
  normalized limit $\alpha^{(n)}_k / \|\alpha^{(n)}\|_{\ell_1} \to e^{-\mu / s} (\mu / s)^k / k!$.
* `foutelEtheridgeBirthPoly`, `foutelEtheridgeDeathPoly`, `isBirthDeathPolyPair_foutelEtheridge`,
  `isMonostableReaction_foutelEtheridge`, `isFisherKPPReaction_foutelEtheridge_iff`,
  `criticalSpeed_foutelEtheridge`: Foutel-Rodier–Etheridge birth/death polynomials, monostability,
  sharp Fisher–KPP threshold $B \le 1 / (1 - \mu)$, and critical speed $\sqrt{2 m r (1 - \mu)}$.
* `strongAlleeBirthPoly`, `strongAlleeDeathPoly`, `isBirthDeathPolyPair_strongAllee`,
  `not_isMonostableReaction_strongAllee`: strong Allee polynomials satisfying the standing growth
  bounds while failing monostability.
* `exampleInitialProfile`, `exampleTracerProfile`,
  `isControlledInitialProfile_exampleInitialProfile`, `support_exampleInitialProfile_subset`,
  `isTracerInitialPair_example`, `exampleTracerProfile_zero_coord`,
  `exists_exampleTracerProfile_ne_zero`: compactly supported non-degenerate step profiles
  witnessing joint satisfiability of the initial-condition and tracer assumptions.

## Source correspondence

* `main.tex` (`arXiv:2607.12864`):
  * `\label{Paper02_foutel_etheridge_birth_death_rates}`,
    `\label{Paper02_regime_fisher_kpp_mullers_ratchet}`: `foutelEtheridgeBirthPoly`,
    `foutelEtheridgeDeathPoly`, `isBirthDeathPolyPair_foutelEtheridge`,
    `isMonostableReaction_foutelEtheridge`, `isFisherKPPReaction_foutelEtheridge_iff`,
    `criticalSpeed_foutelEtheridge`.
  * Section 3 (line 469): `strongAlleeBirthPoly`, `strongAlleeDeathPoly`,
    `isBirthDeathPolyPair_strongAllee`, `not_isMonostableReaction_strongAllee`.
  * `\label{Paper02_weak_selection_low_mutation_regime}`,
    `\label{Paper02_sequence_proportions_weak_selection_low_mutation}`,
    `\label{Paper02_lim_Poisson_equil}`, `\label{Paper02_lim_Poisson_equil_ell_1}`:
    `geometricFitnessSeq`, `weakSelectionAlphaSeq`, `weakSelectionAlphaSeq_eq_prod`,
    `poissonAlphaSeq`, `tendsto_weakSelectionAlphaSeq_div_norm`.
  * Section 3 (line 500): `epistaticFitnessSeq`, `isFitnessSeq_epistaticFitnessSeq`,
    `strictAnti_epistaticFitnessSeq`.
  * Appendix A.4, Lemma A.5 (`\label{Paper02_app_lem_weak_selec_low_mut}`):
    `tendsto_weakSelectionAlphaSeq`.

-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2607_12864

open Filter MeasureTheory Real Set
open scoped ENNReal NNReal Topology lp Polynomial

/-! ### 1. Concrete Fitness Sequences -/

/-- Multiplicative non-epistatic fitness sequence $s_k = (1 - s)^k$. -/
def geometricFitnessSeq (sParam : ℝ) (k : ℕ) : ℝ := (1 - sParam) ^ k

theorem geometricFitnessSeq_def (sParam : ℝ) :
    geometricFitnessSeq sParam = fun k : ℕ ↦ (1 - sParam) ^ k := rfl

@[simp, grind =] theorem geometricFitnessSeq_apply (sParam : ℝ) (k : ℕ) :
    geometricFitnessSeq sParam k = (1 - sParam) ^ k := rfl

/-- For $s \in (0, 1)$, `geometricFitnessSeq s` is strictly decreasing. -/
theorem strictAnti_geometricFitnessSeq {sParam : ℝ} (hs : sParam ∈ Ioo (0 : ℝ) 1) :
    StrictAnti (geometricFitnessSeq sParam) :=
  strictAnti_nat_of_succ_lt fun k ↦ by
    simp only [geometricFitnessSeq_apply, pow_succ]
    exact mul_lt_of_lt_one_right (pow_pos (sub_pos.mpr hs.2) k) (sub_lt_self 1 hs.1)

/-- For $s \in (0, 1)$, `geometricFitnessSeq s` satisfies
`\label{Paper02_assumption_fitness_sequence}`. -/
theorem isFitnessSeq_geometricFitnessSeq {sParam : ℝ} (hs : sParam ∈ Ioo (0 : ℝ) 1) :
    IsFitnessSeq (geometricFitnessSeq sParam) := by
  rw [isFitnessSeq_iff]
  refine ⟨by simp, fun k ↦ pow_nonneg (sub_nonneg.mpr hs.2.le) k,
    (strictAnti_geometricFitnessSeq hs).antitone, ?_⟩
  simpa [geometricFitnessSeq_def] using
    tendsto_pow_atTop_nhds_zero_of_lt_one (sub_nonneg.mpr hs.2.le) (sub_lt_self 1 hs.1)

/-- Epistatic reciprocal fitness sequence $s_k = 1 / (k + 1)$. -/
def epistaticFitnessSeq (k : ℕ) : ℝ := 1 / (k + 1 : ℝ)

theorem epistaticFitnessSeq_def : epistaticFitnessSeq = fun k : ℕ ↦ 1 / (k + 1 : ℝ) := rfl

@[simp, grind =] theorem epistaticFitnessSeq_apply (k : ℕ) :
    epistaticFitnessSeq k = 1 / (k + 1 : ℝ) := rfl

/-- The reciprocal fitness sequence $k \mapsto 1 / (k + 1)$ is strictly decreasing. -/
theorem strictAnti_epistaticFitnessSeq : StrictAnti epistaticFitnessSeq := fun _ _ hab ↦ by
  simp only [epistaticFitnessSeq_apply]
  exact one_div_lt_one_div_of_lt (by positivity) (by exact_mod_cast Nat.add_lt_add_right hab 1)

/-- `epistaticFitnessSeq` satisfies `\label{Paper02_assumption_fitness_sequence}`. -/
theorem isFitnessSeq_epistaticFitnessSeq : IsFitnessSeq epistaticFitnessSeq := by
  rw [isFitnessSeq_iff]
  refine ⟨by simp, fun k ↦ by simp only [epistaticFitnessSeq_apply]; positivity,
    strictAnti_epistaticFitnessSeq.antitone, ?_⟩
  simpa [epistaticFitnessSeq_def] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))

/-! ### 2. Weak Selection–Low Mutation Equilibrium and Poisson Limit -/

lemma memℓp_weakSelectionAlpha (μParam sParam : ℝ)
    (hμ : μParam ∈ Ioo (0 : ℝ) 1) (hs : sParam ∈ Ioo (0 : ℝ) 1) :
    Memℓp (alphaSeq μParam (geometricFitnessSeq sParam)) 1 := by
  simpa only [one_pow, mul_one] using memℓp_alphaSeq_mul_pow
    (isFitnessSeq_geometricFitnessSeq hs) (strictAnti_geometricFitnessSeq hs) hμ 1

/-- Rescaled stationary mutational profile $\alpha \in \ell_1(\mathbb{N}_0)$ associated with
mutation probability $\mu \in (0, 1)$ and multiplicative fitness parameter $s \in (0, 1)$
(`\label{Paper02_sequence_proportions_weak_selection_low_mutation}`). -/
def weakSelectionAlphaSeq (μParam sParam : ℝ) : ℓ¹(ℕ, ℝ) :=
  let := Classical.dec (μParam ∈ Ioo (0 : ℝ) 1 ∧ sParam ∈ Ioo (0 : ℝ) 1)
  if h : μParam ∈ Ioo (0 : ℝ) 1 ∧ sParam ∈ Ioo (0 : ℝ) 1 then
    ⟨alphaSeq μParam (geometricFitnessSeq sParam),
      memℓp_weakSelectionAlpha μParam sParam h.1 h.2⟩
  else 0

theorem weakSelectionAlphaSeq_def (μParam sParam : ℝ) :
    weakSelectionAlphaSeq μParam sParam =
      let := Classical.dec (μParam ∈ Ioo (0 : ℝ) 1 ∧ sParam ∈ Ioo (0 : ℝ) 1)
      if h : μParam ∈ Ioo (0 : ℝ) 1 ∧ sParam ∈ Ioo (0 : ℝ) 1 then
        ⟨alphaSeq μParam (geometricFitnessSeq sParam),
          memℓp_weakSelectionAlpha μParam sParam h.1 h.2⟩
      else 0 := rfl

@[simp, grind =] theorem weakSelectionAlphaSeq_apply {μParam sParam : ℝ}
    (hμ : μParam ∈ Ioo (0 : ℝ) 1) (hs : sParam ∈ Ioo (0 : ℝ) 1) (k : ℕ) :
    weakSelectionAlphaSeq μParam sParam k =
      alphaSeq μParam (geometricFitnessSeq sParam) k := by
  rw [weakSelectionAlphaSeq_def]; dsimp only
  split_ifs with h <;> [rfl; exact absurd ⟨hμ, hs⟩ h]

private lemma alphaSeq_geometricFitnessSeq_nonneg {μParam sParam : ℝ}
    (hμ : μParam ∈ Ioo (0 : ℝ) 1) (hs : sParam ∈ Ioo (0 : ℝ) 1) (k : ℕ) :
    0 ≤ alphaSeq μParam (geometricFitnessSeq sParam) k := by
  rw [alphaSeq_def]; refine Finset.prod_nonneg fun i hi ↦ ?_
  have h1s : 0 < 1 - (1 - sParam) ^ i := sub_pos.mpr (pow_lt_one₀ (sub_nonneg.mpr hs.2.le)
    (sub_lt_self 1 hs.1) (by have := (Finset.mem_Icc.mp hi).1; omega))
  simp only [geometricFitnessSeq_apply]
  exact div_nonneg (mul_nonneg hμ.1.le (pow_nonneg (sub_nonneg.mpr hs.2.le) _))
    (mul_pos (sub_pos.mpr hμ.2) h1s).le

/-- Every weak-selection equilibrium sequence lies in the non-negative cone $\ell_1^+$. -/
theorem isNonnegSeq_weakSelectionAlphaSeq (μParam sParam : ℝ) :
    IsNonnegSeq (weakSelectionAlphaSeq μParam sParam) := by
  rw [isNonnegSeq_iff]; intro k; rw [weakSelectionAlphaSeq_def]; dsimp only
  split_ifs with h <;> [exact alphaSeq_geometricFitnessSeq_nonneg h.1 h.2 k; exact le_rfl]

/-- Explicit product formula for the rescaled stationary mutational profile under multiplicative
fitness (`\label{Paper02_sequence_proportions_weak_selection_low_mutation}`). -/
theorem weakSelectionAlphaSeq_eq_prod {μParam sParam : ℝ}
    (hμ : μParam ∈ Ioo (0 : ℝ) 1) (hs : sParam ∈ Ioo (0 : ℝ) 1) (k : ℕ) :
    weakSelectionAlphaSeq μParam sParam k =
      (μParam / (1 - μParam)) ^ k *
        ∏ i ∈ Finset.Icc 1 k, (1 - sParam) ^ (i - 1) / (1 - (1 - sParam) ^ i) := by
  rw [weakSelectionAlphaSeq_apply hμ hs k, alphaSeq_def]
  have hfac : ∀ i ∈ Finset.Icc 1 k,
      (μParam * geometricFitnessSeq sParam (i - 1)) /
          ((1 - μParam) * (1 - geometricFitnessSeq sParam i)) =
        (μParam / (1 - μParam)) * ((1 - sParam) ^ (i - 1) / (1 - (1 - sParam) ^ i)) := fun i _ ↦
    mul_div_mul_comm μParam ((1 - sParam) ^ (i - 1)) (1 - μParam) (1 - (1 - sParam) ^ i)
  rw [Finset.prod_congr rfl hfac, Finset.prod_mul_distrib, Finset.prod_const, Nat.card_Icc]; simp

lemma memℓp_poissonAlphaCoord (μ s : ℝ) :
    Memℓp (fun k : ℕ ↦ (μ / s) ^ k / (k.factorial : ℝ)) 1 := by
  rw [memℓp_gen_iff (by norm_num)]
  simp only [ENNReal.toReal_one, Real.rpow_one, Real.norm_eq_abs]
  refine (Real.summable_pow_div_factorial |μ / s|).congr fun k ↦ ?_
  have hfac : (0 : ℝ) < (k.factorial : ℝ) := Nat.cast_pos.mpr k.factorial_pos
  simp only [abs_div, abs_pow, abs_of_pos hfac]

/-- Unnormalized Poisson equilibrium $\hat{\alpha}_k = (\mu / s)^k / k!$
(`\label{Paper02_lim_Poisson_equil}`). -/
def poissonAlphaSeq (μ s : ℝ) : ℓ¹(ℕ, ℝ) :=
  ⟨fun k : ℕ ↦ (μ / s) ^ k / (k.factorial : ℝ), memℓp_poissonAlphaCoord μ s⟩

theorem poissonAlphaSeq_def (μ s : ℝ) :
    poissonAlphaSeq μ s =
      ⟨fun k : ℕ ↦ (μ / s) ^ k / (k.factorial : ℝ), memℓp_poissonAlphaCoord μ s⟩ := rfl

@[simp, grind =] theorem poissonAlphaSeq_apply (μ s : ℝ) (k : ℕ) :
    poissonAlphaSeq μ s k = (μ / s) ^ k / (k.factorial : ℝ) := rfl

/-- For $\mu \ge 0$ and $s \ge 0$, the Poisson equilibrium profile lies in $\ell_1^+$. -/
theorem isNonnegSeq_poissonAlphaSeq {μ s : ℝ} (hμ : 0 ≤ μ) (hs : 0 ≤ s) :
    IsNonnegSeq (poissonAlphaSeq μ s) := by
  rw [isNonnegSeq_iff]; intro k; rw [poissonAlphaSeq_apply]; positivity

/-- For $\mu \ge 0$ and $s > 0$, `‖poissonAlphaSeq μ s‖ = exp (μ / s)`. -/
theorem norm_poissonAlphaSeq {μ s : ℝ} (hμ : 0 ≤ μ) (hs : 0 < s) :
    ‖poissonAlphaSeq μ s‖ = exp (μ / s) := by
  rw [(isNonnegSeq_poissonAlphaSeq hμ hs.le).norm_eq_tsum]
  simp only [poissonAlphaSeq_apply]; rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]

/-! ### 3. Proof of Weak Selection–Low Mutation $\ell_1$ Convergence -/

private lemma one_sub_exp_neg_ge_mul_min {y : ℝ} (hy : 0 ≤ y) :
    (1 - exp (-1)) * min y 1 ≤ 1 - exp (-y) := by
  by_cases hy1 : y ≤ 1
  · rw [min_eq_left hy1]
    have hconv := convexOn_exp.2 (mem_univ (0 : ℝ)) (mem_univ (-1 : ℝ))
      (sub_nonneg.mpr hy1) hy (sub_add_cancel 1 y)
    simp only [smul_eq_mul, mul_zero, zero_add, mul_neg, mul_one, exp_zero] at hconv; linarith
  · push Not at hy1; rw [min_eq_right hy1.le, mul_one]
    linarith [exp_le_exp.mpr (show -y ≤ -1 by linarith)]

private lemma one_sub_one_sub_pow_ge {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) (i : ℕ) :
    (1 - exp (-1)) * min ((i : ℝ) * x) 1 ≤ 1 - (1 - x) ^ i := by
  have h1 : 1 - x ≤ exp (-x) := by linarith [add_one_le_exp (-x)]
  have hpow : (1 - x) ^ i ≤ exp (-((i : ℝ) * x)) :=
    (pow_le_pow_left₀ (sub_nonneg.mpr hx.2.le) h1 i).trans_eq
      (by rw [← exp_nat_mul]; exact congrArg exp (by ring))
  linarith [one_sub_exp_neg_ge_mul_min (mul_nonneg (Nat.cast_nonneg i) hx.1.le)]

private lemma prod_Icc_cast_eq_factorial (k : ℕ) :
    (∏ i ∈ Finset.Icc 1 k, (i : ℝ)) = (k.factorial : ℝ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hIcc : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
      ext i; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc, Finset.prod_insert (by simp), ih, Nat.factorial_succ]; push_cast; ring

private lemma one_sub_one_sub_pow_eq_mul_sum (x : ℝ) (m : ℕ) :
    1 - (1 - x) ^ m = x * ∑ j ∈ Finset.range m, (1 - x) ^ j := by
  induction m with
  | zero => simp
  | succ m ih => rw [Finset.sum_range_succ, pow_succ]; linarith

private lemma tendsto_sum_range {f : ℕ → ℕ → ℝ} {g : ℕ → ℝ} (N : ℕ)
    (hf : ∀ j < N, Tendsto (f j) atTop (𝓝 (g j))) :
    Tendsto (fun n ↦ ∑ j ∈ Finset.range N, f j n) atTop (𝓝 (∑ j ∈ Finset.range N, g j)) := by
  induction N with
  | zero => simp
  | succ N ih =>
    simp only [Finset.sum_range_succ]
    exact (ih fun j hj ↦ hf j (Nat.lt_succ_of_lt hj)).add (hf N (Nat.lt_succ_self N))

private lemma tendsto_tsum_tail_zero {f : ℕ → ℝ} (hf : Summable f) :
    Tendsto (fun j : ℕ ↦ ∑' m : ℕ, f (m + j)) atTop (𝓝 0) := by
  have h := (tendsto_const_nhds (x := ∑' k : ℕ, f k)).sub hf.hasSum.tendsto_sum_nat
  rw [sub_self] at h; exact h.congr fun j ↦ by linarith [hf.sum_add_tsum_nat_add j]

private lemma tendsto_zero_of_tendsto_nat_mul {a : ℕ → ℝ} {L : ℝ}
    (hL : Tendsto (fun n : ℕ ↦ (n : ℝ) * a n) atTop (𝓝 L)) : Tendsto a atTop (𝓝 0) := by
  have hprod := hL.mul (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
  rw [mul_zero] at hprod; refine hprod.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  dsimp only [Function.comp_apply]; field_simp [Nat.cast_ne_zero.mpr (by omega : n ≠ 0)]

private lemma tendsto_div_of_tendsto_nat_mul {a b : ℕ → ℝ} {La Lb : ℝ} (hLb : Lb ≠ 0)
    (ha : Tendsto (fun n : ℕ ↦ (n : ℝ) * a n) atTop (𝓝 La))
    (hb : Tendsto (fun n : ℕ ↦ (n : ℝ) * b n) atTop (𝓝 Lb)) :
    Tendsto (fun n : ℕ ↦ a n / b n) atTop (𝓝 (La / Lb)) := by
  refine (ha.div hb hLb).congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  exact mul_div_mul_left (a n) (b n) (Nat.cast_ne_zero.mpr (by omega))

private lemma weakSelectionAlphaSeq_le_split {μParam sParam C : ℝ}
    (hμ : μParam ∈ Ioo (0 : ℝ) 1) (hs : sParam ∈ Ioo (0 : ℝ) 1)
    (hμ_small : μParam < (1 / 2) * exp (-1) * (1 - exp (-1)))
    (hratio : μParam / sParam ≤ C) (hC : 0 ≤ C) (k : ℕ) :
    let A := C * exp 1 / (1 - exp (-1))
    let I := ⌊1 / sParam⌋₊
    weakSelectionAlphaSeq μParam sParam k ≤
      A ^ k / (k.factorial : ℝ) +
        (if I < k then (A ^ I / (I.factorial : ℝ)) * (1 / 2 : ℝ) ^ (k - I) else 0) := by
  intro A I
  have h1e : 0 < 1 - exp (-1 : ℝ) := sub_pos.mpr (exp_lt_one_iff.mpr (by norm_num))
  have hexp_mul : exp (-1 : ℝ) * exp (1 : ℝ) = 1 := by rw [← exp_add]; simp
  have h1m_gt : exp (-1 : ℝ) < 1 - μParam := by
    have := mul_pos h1e (show 0 < 1 - (1 / 2 : ℝ) * exp (-1 : ℝ) by linarith [exp_pos (-1 : ℝ)])
    nlinarith
  have hμ_factor_le : μParam * exp 1 / (1 - exp (-1)) ≤ 1 / 2 := by
    rw [div_le_iff₀ h1e]
    have hmul := mul_lt_mul_of_pos_right hμ_small (exp_pos 1)
    rw [show (1 / 2) * exp (-1) * (1 - exp (-1)) * exp 1 =
      (1 / 2) * (1 - exp (-1)) * (exp (-1) * exp 1) by ring, hexp_mul, mul_one] at hmul
    linarith
  have hfac_nn (i : ℕ) (hi : 1 ≤ i) :
      0 ≤ (μParam * exp 1) / ((1 - exp (-1)) * min ((i : ℝ) * sParam) 1) :=
    div_nonneg (mul_nonneg hμ.1.le (exp_pos 1).le)
      (mul_pos h1e (lt_min (mul_pos (Nat.cast_pos.mpr hi) hs.1) zero_lt_one)).le
  have hprod_le : weakSelectionAlphaSeq μParam sParam k ≤
      ∏ i ∈ Finset.Icc 1 k,
        (μParam * exp 1) / ((1 - exp (-1)) * min ((i : ℝ) * sParam) 1) := by
    rw [weakSelectionAlphaSeq_apply hμ hs k, alphaSeq_def]
    refine Finset.prod_le_prod₀ (fun i hi ↦ ?_) (fun i hi ↦ ?_)
    · have hlt : (1 - sParam) ^ i < 1 := pow_lt_one₀ (sub_nonneg.mpr hs.2.le)
        (sub_lt_self 1 hs.1) (by have := (Finset.mem_Icc.mp hi).1; omega)
      simp only [geometricFitnessSeq_apply]
      exact div_nonneg (mul_nonneg hμ.1.le (pow_nonneg (sub_nonneg.mpr hs.2.le) _))
        (mul_pos (sub_pos.mpr hμ.2) (by linarith)).le
    · simp only [geometricFitnessSeq_apply]
      have hi_pos : 0 < (i : ℝ) := Nat.cast_pos.mpr (Finset.mem_Icc.mp hi).1
      have hnum : μParam * (1 - sParam) ^ (i - 1) ≤ μParam * 1 :=
        mul_le_mul_of_nonneg_left
          (pow_le_one₀ (sub_nonneg.mpr hs.2.le) (sub_le_self 1 hs.1.le)) hμ.1.le
      have hden : exp (-1) * ((1 - exp (-1)) * min ((i : ℝ) * sParam) 1) ≤
          (1 - μParam) * (1 - (1 - sParam) ^ i) :=
        mul_le_mul h1m_gt.le (one_sub_one_sub_pow_ge hs i)
          (mul_pos h1e (lt_min (mul_pos hi_pos hs.1) zero_lt_one)).le (sub_pos.mpr hμ.2).le
      calc (μParam * (1 - sParam) ^ (i - 1)) / ((1 - μParam) * (1 - (1 - sParam) ^ i))
          ≤ μParam / (exp (-1) * ((1 - exp (-1)) * min ((i : ℝ) * sParam) 1)) :=
            div_le_div₀ hμ.1.le (by linarith)
              (mul_pos (exp_pos _) (mul_pos h1e (lt_min (mul_pos hi_pos hs.1) zero_lt_one))) hden
        _ = (μParam * exp 1) / ((1 - exp (-1)) * min ((i : ℝ) * sParam) 1) := by
            rw [← div_div]; congr 1; rw [div_eq_inv_mul, ← exp_neg, neg_neg, mul_comm]
  have hsmall_prod (m : ℕ) (hm : m ≤ I) :
      (∏ i ∈ Finset.Icc 1 m,
        (μParam * exp 1) / ((1 - exp (-1)) * min ((i : ℝ) * sParam) 1)) ≤
        A ^ m / (m.factorial : ℝ) := by
    have hle_fac : (∏ i ∈ Finset.Icc 1 m,
        (μParam * exp 1) / ((1 - exp (-1)) * min ((i : ℝ) * sParam) 1)) ≤
        ∏ i ∈ Finset.Icc 1 m, A / (i : ℝ) := by
      refine Finset.prod_le_prod₀ (fun i hi ↦ hfac_nn i (Finset.mem_Icc.mp hi).1) fun i hi ↦ ?_
      have hi_le : i ≤ I := (Finset.mem_Icc.mp hi).2.trans hm
      have hi_pos : 0 < (i : ℝ) := Nat.cast_pos.mpr (Finset.mem_Icc.mp hi).1
      have his_le : (i : ℝ) * sParam ≤ 1 := (le_div_iff₀ hs.1).mp
        ((Nat.cast_le.mpr hi_le).trans (Nat.floor_le (div_nonneg zero_le_one hs.1.le)))
      rw [min_eq_left his_le, show (μParam * exp 1) / ((1 - exp (-1)) * ((i : ℝ) * sParam)) =
          ((μParam / sParam) * exp 1 / (1 - exp (-1))) / (i : ℝ) by
        field_simp [hs.1.ne', hi_pos.ne', h1e.ne']]
      exact div_le_div_of_nonneg_right
        (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hratio (exp_pos 1).le) h1e.le)
        hi_pos.le
    simpa [Finset.prod_div_distrib, Finset.prod_const, Nat.card_Icc, prod_Icc_cast_eq_factorial]
      using hle_fac
  have hA_nn : 0 ≤ A := div_nonneg (mul_nonneg hC (exp_pos 1).le) h1e.le
  by_cases hkI : I < k
  · rw [ite_eq_left_iff.mpr (absurd hkI)]
    have hsplit : Finset.Icc 1 k = Finset.Icc 1 I ∪ Finset.Icc (I + 1) k := by
      ext i; simp only [Finset.mem_Icc, Finset.mem_union]; omega
    have hdisj : Disjoint (Finset.Icc 1 I) (Finset.Icc (I + 1) k) :=
      Finset.disjoint_left.mpr fun i hi1 hi2 ↦ by
        have := (Finset.mem_Icc.mp hi1).2; have := (Finset.mem_Icc.mp hi2).1; omega
    have htail_prod : (∏ i ∈ Finset.Icc (I + 1) k,
        (μParam * exp 1) / ((1 - exp (-1)) * min ((i : ℝ) * sParam) 1)) ≤
        (1 / 2 : ℝ) ^ (k - I) := by
      have hle : (∏ i ∈ Finset.Icc (I + 1) k,
          (μParam * exp 1) / ((1 - exp (-1)) * min ((i : ℝ) * sParam) 1)) ≤
          ∏ _i ∈ Finset.Icc (I + 1) k, (1 / 2 : ℝ) := by
        refine Finset.prod_le_prod₀
          (fun i hi ↦ hfac_nn i (by have := (Finset.mem_Icc.mp hi).1; omega)) fun i hi ↦ ?_
        have hIi : I < i := by have := (Finset.mem_Icc.mp hi).1; omega
        rw [min_eq_right ((div_lt_iff₀ hs.1).mp (Nat.lt_of_floor_lt hIi)).le, mul_one]
        exact hμ_factor_le
      simpa [Finset.prod_const, Nat.card_Icc, show k + 1 - (I + 1) = k - I by omega] using hle
    rw [hsplit, Finset.prod_union hdisj] at hprod_le
    have hprod_split := mul_le_mul (hsmall_prod I le_rfl) htail_prod
      (Finset.prod_nonneg fun i hi ↦ hfac_nn i (by have := (Finset.mem_Icc.mp hi).1; omega))
      (by positivity)
    linarith [hprod_le.trans hprod_split, (show 0 ≤ A ^ k / (k.factorial : ℝ) by positivity)]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hkI, add_zero]
    exact hprod_le.trans (hsmall_prod k (not_lt.mp hkI))

private lemma shifted_half_pow_add (I : ℕ) :
    (fun r : ℕ ↦ if I < r + (I + 1) then (1 / 2 : ℝ) ^ (r + (I + 1) - I) else 0) =
      fun r : ℕ ↦ (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ r := by
  ext r; have hlt : I < r + (I + 1) := by omega
  rw [ite_eq_left_iff.mpr (absurd hlt), show r + (I + 1) - I = r + 1 by omega, pow_succ]; ring

private lemma summable_shifted_half_pow (I : ℕ) :
    Summable (fun k : ℕ ↦ if I < k then (1 / 2 : ℝ) ^ (k - I) else 0) := by
  rw [← summable_nat_add_iff (I + 1), shifted_half_pow_add]
  exact summable_geometric_two.mul_left (1 / 2)

private lemma tsum_tail_shifted_half_pow_le_one (I j : ℕ) :
    (∑' m : ℕ, if I < m + j then (1 / 2 : ℝ) ^ (m + j - I) else 0) ≤ 1 := by
  have hsum1 := (summable_shifted_half_pow I).sum_add_tsum_nat_add (I + 1)
  have hfin0 : (∑ k ∈ Finset.range (I + 1), if I < k then (1 / 2 : ℝ) ^ (k - I) else 0) = 0 :=
    Finset.sum_eq_zero fun k hk ↦ by rw [Finset.mem_range] at hk; simp [show ¬ I < k by omega]
  have htail1 :
      (∑' r : ℕ, if I < r + (I + 1) then (1 / 2 : ℝ) ^ (r + (I + 1) - I) else (0 : ℝ)) = 1 := by
    rw [shifted_half_pow_add, tsum_mul_left, tsum_geometric_two]; norm_num
  have hsplit := (summable_shifted_half_pow I).sum_add_tsum_nat_add j
  have hfin_nn : 0 ≤ ∑ k ∈ Finset.range j, if I < k then (1 / 2 : ℝ) ^ (k - I) else (0 : ℝ) :=
    Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> positivity
  linarith

private lemma eventual_tail_weakSelectionAlphaSeq {s μ : ℝ} (hs : 0 < s) (hμ : 0 < μ)
    {sSeq μSeq : ℕ → ℝ} (hsSeq : ∀ n : ℕ, sSeq n ∈ Ioo (0 : ℝ) 1)
    (hμSeq : ∀ n : ℕ, μSeq n ∈ Ioo (0 : ℝ) 1)
    (hsLim : Tendsto (fun n : ℕ ↦ (n : ℝ) * sSeq n) atTop (𝓝 s))
    (hμLim : Tendsto (fun n : ℕ ↦ (n : ℝ) * μSeq n) atTop (𝓝 μ)) :
    ∀ ε > 0, ∃ N J : ℕ, ∀ n ≥ N, ∀ j ≥ J,
      (∑' m : ℕ, weakSelectionAlphaSeq (μSeq n) (sSeq n) (m + j)) < ε := by
  have hsZero := tendsto_zero_of_tendsto_nat_mul hsLim
  have hμZero := tendsto_zero_of_tendsto_nat_mul hμLim
  have hRatio := tendsto_div_of_tendsto_nat_mul hs.ne' hμLim hsLim
  have h1e : 0 < 1 - exp (-1 : ℝ) := sub_pos.mpr (exp_lt_one_iff.mpr (by norm_num))
  obtain ⟨n₁, hn₁⟩ := Metric.tendsto_atTop.mp hμZero _
    (show 0 < (1 / 2 : ℝ) * exp (-1) * (1 - exp (-1)) by positivity)
  let C : ℝ := μ / s + 1
  have hC_pos : 0 < C := by positivity
  obtain ⟨n₂, hn₂⟩ := Metric.tendsto_atTop.mp hRatio 1 zero_lt_one
  let A : ℝ := C * exp 1 / (1 - exp (-1))
  intro ε hε
  have hA_summ := Real.summable_pow_div_factorial A
  obtain ⟨M, hM⟩ := Metric.tendsto_atTop.mp hA_summ.tendsto_atTop_zero (ε / 2) (half_pos hε)
  obtain ⟨n₃, hn₃⟩ := Metric.tendsto_atTop.mp hsZero (1 / ((M : ℝ) + 1)) (by positivity)
  obtain ⟨J₁, hJ₁⟩ := Metric.tendsto_atTop.mp (tendsto_tsum_tail_zero hA_summ) (ε / 2)
    (half_pos hε)
  refine ⟨max (max n₁ n₂) n₃, J₁, fun n hn j hj ↦ ?_⟩
  have hn12 : max n₁ n₂ ≤ n := (le_max_left _ _).trans hn
  have hμ_small : μSeq n < (1 / 2) * exp (-1) * (1 - exp (-1)) := by
    simpa [Real.dist_eq, abs_of_pos (hμSeq n).1] using hn₁ n ((le_max_left n₁ n₂).trans hn12)
  have hratio_le : μSeq n / sSeq n ≤ C := by
    have hd := hn₂ n ((le_max_right n₁ n₂).trans hn12)
    rw [Real.dist_eq] at hd; linarith [(le_abs_self _).trans hd.le]
  let I : ℕ := ⌊1 / sSeq n⌋₊
  have hMI : M ≤ I := by
    have hd := hn₃ n ((le_max_right _ _).trans hn)
    rw [Real.dist_eq, sub_zero, abs_of_pos (hsSeq n).1] at hd
    have h1 := (lt_div_iff₀ (by positivity : (0 : ℝ) < (M : ℝ) + 1)).mp hd
    have h2 : (M : ℝ) + 1 < 1 / sSeq n := (lt_div_iff₀ (hsSeq n).1).mpr (by linarith)
    exact Nat.le_floor (by linarith)
  have hα_summ : Summable (fun m : ℕ ↦ weakSelectionAlphaSeq (μSeq n) (sSeq n) (m + j)) :=
    (summable_nat_add_iff j).mpr (summable_lp_one _)
  have hA_tail : Summable (fun m : ℕ ↦ A ^ (m + j) / ((m + j).factorial : ℝ)) :=
    (summable_nat_add_iff j).mpr hA_summ
  have hI_tail : Summable (fun m : ℕ ↦
      (A ^ I / (I.factorial : ℝ)) * (if I < m + j then (1 / 2 : ℝ) ^ (m + j - I) else 0)) :=
    ((summable_nat_add_iff j).mpr (summable_shifted_half_pow I)).mul_left _
  have htsum_le : (∑' m : ℕ, weakSelectionAlphaSeq (μSeq n) (sSeq n) (m + j)) ≤
      (∑' m : ℕ, A ^ (m + j) / ((m + j).factorial : ℝ)) +
        (A ^ I / (I.factorial : ℝ)) *
          (∑' m : ℕ, if I < m + j then (1 / 2 : ℝ) ^ (m + j - I) else 0) := by
    rw [← tsum_mul_left, ← hA_tail.tsum_add hI_tail]
    refine hα_summ.tsum_le_tsum (fun m ↦ ?_) (hA_tail.add hI_tail)
    have hpt :=
      weakSelectionAlphaSeq_le_split (hμSeq n) (hsSeq n) hμ_small hratio_le hC_pos.le (m + j)
    dsimp only at hpt
    have hrew : (if I < m + j then (A ^ I / (I.factorial : ℝ)) * (1 / 2 : ℝ) ^ (m + j - I)
        else 0) = (A ^ I / (I.factorial : ℝ)) *
          (if I < m + j then (1 / 2 : ℝ) ^ (m + j - I) else 0) := by split_ifs <;> ring
    linarith
  have hpart1 : (∑' m : ℕ, A ^ (m + j) / ((m + j).factorial : ℝ)) < ε / 2 := by
    have hd := hJ₁ j hj
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (tsum_nonneg fun _ ↦ by positivity)] at hd
  have hAI : A ^ I / (I.factorial : ℝ) < ε / 2 := by
    have hd := hM I hMI; rwa [Real.dist_eq, sub_zero,
      abs_of_nonneg (div_nonneg (pow_nonneg (by positivity) _) (by positivity))] at hd
  have hpart2 := mul_le_mul_of_nonneg_left (tsum_tail_shifted_half_pow_le_one I j)
    (show 0 ≤ A ^ I / (I.factorial : ℝ) from
      div_nonneg (pow_nonneg (by positivity) _) (by positivity))
  linarith

private lemma tendsto_weakSelectionAlphaSeq_coord {s μ : ℝ} (hs : 0 < s)
    {sSeq μSeq : ℕ → ℝ} (hsSeq : ∀ n : ℕ, sSeq n ∈ Ioo (0 : ℝ) 1)
    (hμSeq : ∀ n : ℕ, μSeq n ∈ Ioo (0 : ℝ) 1)
    (hsLim : Tendsto (fun n : ℕ ↦ (n : ℝ) * sSeq n) atTop (𝓝 s))
    (hμLim : Tendsto (fun n : ℕ ↦ (n : ℝ) * μSeq n) atTop (𝓝 μ)) (k : ℕ) :
    Tendsto (fun n : ℕ ↦ weakSelectionAlphaSeq (μSeq n) (sSeq n) k) atTop
      (𝓝 (poissonAlphaSeq μ s k)) := by
  have hsZero := tendsto_zero_of_tendsto_nat_mul hsLim
  have hμZero := tendsto_zero_of_tendsto_nat_mul hμLim
  have hRatio := tendsto_div_of_tendsto_nat_mul hs.ne' hμLim hsLim
  induction k with
  | zero =>
    have heq : (fun n : ℕ ↦ weakSelectionAlphaSeq (μSeq n) (sSeq n) 0) = fun _ ↦ (1 : ℝ) := by
      ext n; rw [weakSelectionAlphaSeq_apply (hμSeq n) (hsSeq n) 0, alphaSeq_zero]
    rw [heq, poissonAlphaSeq_apply]; simp
  | succ k ih =>
    have h1s : Tendsto (fun n : ℕ ↦ 1 - sSeq n) atTop (𝓝 1) := by
      simpa using tendsto_const_nhds.sub hsZero
    have h1m : Tendsto (fun n : ℕ ↦ 1 - μSeq n) atTop (𝓝 1) := by
      simpa using tendsto_const_nhds.sub hμZero
    have hpow : Tendsto (fun n : ℕ ↦ (1 - sSeq n) ^ k) atTop (𝓝 1) := by simpa using h1s.pow k
    have hsum : Tendsto (fun n : ℕ ↦ ∑ j ∈ Finset.range (k + 1), (1 - sSeq n) ^ j)
        atTop (𝓝 (k + 1 : ℝ)) := by
      simpa using tendsto_sum_range (g := fun _ ↦ (1 : ℝ)) (k + 1)
        fun j _ ↦ by simpa using h1s.pow j
    have hfac : Tendsto
        (fun n : ℕ ↦ (μSeq n / sSeq n) *
          ((1 - sSeq n) ^ k / ((1 - μSeq n) * ∑ j ∈ Finset.range (k + 1), (1 - sSeq n) ^ j)))
        atTop (𝓝 ((μ / s) * (1 / (1 * (k + 1 : ℝ))))) :=
      hRatio.mul (hpow.div (h1m.mul hsum) (by positivity))
    have hprod := ih.mul hfac
    have hlim_eq : poissonAlphaSeq μ s k * ((μ / s) * (1 / (1 * (k + 1 : ℝ)))) =
        poissonAlphaSeq μ s (k + 1) := by
      simp only [poissonAlphaSeq_apply, Nat.factorial_succ, pow_succ]; push_cast
      have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
      field_simp [hk1, (Nat.cast_ne_zero (R := ℝ)).mpr k.factorial_ne_zero]
    rw [hlim_eq] at hprod; refine hprod.congr fun n ↦ ?_
    rw [weakSelectionAlphaSeq_apply (hμSeq n) (hsSeq n) (k + 1),
      weakSelectionAlphaSeq_apply (hμSeq n) (hsSeq n) k, alphaSeq_succ]
    simp only [geometricFitnessSeq_apply]
    rw [one_sub_one_sub_pow_eq_mul_sum (sSeq n) (k + 1)]
    have hsum_pos : 0 < ∑ j ∈ Finset.range (k + 1), (1 - sSeq n) ^ j :=
      Finset.sum_pos (fun j _ ↦ pow_pos (sub_pos.mpr (hsSeq n).2) j)
        (Finset.nonempty_range_iff.mpr (Nat.succ_ne_zero k))
    congr 1; field_simp [(hsSeq n).1.ne', (sub_pos.mpr (hμSeq n).2).ne', hsum_pos.ne']

/-- Weak selection–low mutation $\ell_1$ convergence: when $n s^{(n)} \to s > 0$ and
$n \mu^{(n)} \to \mu > 0$ with $s^{(n)}, \mu^{(n)} \in (0, 1)$, the rescaled stationary profiles
$\alpha^{(n)}$ converge in `ℓ¹(ℕ, ℝ)` to the Poisson profile $\hat{\alpha}$
(`\label{Paper02_app_lem_weak_selec_low_mut}`). -/
theorem tendsto_weakSelectionAlphaSeq {s μ : ℝ} (hs : 0 < s) (hμ : 0 < μ)
    {sSeq μSeq : ℕ → ℝ} (hsSeq : ∀ n : ℕ, sSeq n ∈ Ioo (0 : ℝ) 1)
    (hμSeq : ∀ n : ℕ, μSeq n ∈ Ioo (0 : ℝ) 1)
    (hsLim : Tendsto (fun n : ℕ ↦ (n : ℝ) * sSeq n) atTop (𝓝 s))
    (hμLim : Tendsto (fun n : ℕ ↦ (n : ℝ) * μSeq n) atTop (𝓝 μ)) :
    Tendsto (fun n : ℕ ↦ weakSelectionAlphaSeq (μSeq n) (sSeq n)) atTop
      (𝓝 (poissonAlphaSeq μ s)) := by
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨nStar, J₁, hUnifTail⟩ :=
    eventual_tail_weakSelectionAlphaSeq hs hμ hsSeq hμSeq hsLim hμLim (ε / 3) (by linarith)
  have hPoissSumm : Summable (fun k : ℕ ↦ poissonAlphaSeq μ s k) := summable_lp_one _
  obtain ⟨J₂, hJ₂⟩ :=
    Metric.tendsto_atTop.mp (tendsto_tsum_tail_zero hPoissSumm) (ε / 3) (by linarith)
  let J : ℕ := max J₁ J₂
  have hFinLim : Tendsto
      (fun n : ℕ ↦ ∑ k ∈ Finset.range J,
        |weakSelectionAlphaSeq (μSeq n) (sSeq n) k - poissonAlphaSeq μ s k|) atTop (𝓝 0) := by
    simpa using tendsto_sum_range (g := fun _ ↦ (0 : ℝ)) J fun k _ ↦ by
      have hc := tendsto_weakSelectionAlphaSeq_coord hs hsSeq hμSeq hsLim hμLim k
      simpa using (hc.sub (tendsto_const_nhds (x := poissonAlphaSeq μ s k))).abs
  obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp hFinLim (ε / 3) (by linarith)
  refine ⟨max nStar N₁, fun n hn ↦ ?_⟩
  rw [dist_eq_norm, norm_lp_one_eq_tsum_abs]
  have hdiff_summ := summable_abs_lp_one (weakSelectionAlphaSeq (μSeq n) (sSeq n) -
    poissonAlphaSeq μ s)
  have hsplit := hdiff_summ.sum_add_tsum_nat_add J
  have hfin_lt : (∑ k ∈ Finset.range J,
      |(weakSelectionAlphaSeq (μSeq n) (sSeq n) - poissonAlphaSeq μ s) k|) < ε / 3 := by
    have hd := hN₁ n ((le_max_right nStar N₁).trans hn)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)] at hd
    simpa [lp.coeFn_sub] using hd
  have htail_α : Summable (fun m : ℕ ↦ weakSelectionAlphaSeq (μSeq n) (sSeq n) (m + J)) :=
    (summable_nat_add_iff J).mpr (summable_lp_one _)
  have htail_p : Summable (fun m : ℕ ↦ poissonAlphaSeq μ s (m + J)) :=
    (summable_nat_add_iff J).mpr hPoissSumm
  have htail_le : (∑' m : ℕ,
      |(weakSelectionAlphaSeq (μSeq n) (sSeq n) - poissonAlphaSeq μ s) (m + J)|) ≤
      (∑' m : ℕ, weakSelectionAlphaSeq (μSeq n) (sSeq n) (m + J)) +
        (∑' m : ℕ, poissonAlphaSeq μ s (m + J)) := by
    rw [← htail_α.tsum_add htail_p]
    refine ((summable_nat_add_iff J).mpr hdiff_summ).tsum_le_tsum (fun m ↦ ?_)
      (htail_α.add htail_p)
    simp only [lp.coeFn_sub, Pi.sub_apply]
    have h1 := isNonnegSeq_weakSelectionAlphaSeq (μSeq n) (sSeq n) (m + J)
    have h2 := isNonnegSeq_poissonAlphaSeq hμ.le hs.le (m + J)
    exact (abs_sub _ _).trans (by rw [abs_of_nonneg h1, abs_of_nonneg h2])
  have htail_α_lt := hUnifTail n ((le_max_left nStar N₁).trans hn) J (le_max_left J₁ J₂)
  have htail_p_lt : (∑' m : ℕ, poissonAlphaSeq μ s (m + J)) < ε / 3 := by
    have hd := hJ₂ J (le_max_right J₁ J₂); rwa [Real.dist_eq, sub_zero, abs_of_nonneg
      (tsum_nonneg fun m ↦ isNonnegSeq_poissonAlphaSeq hμ.le hs.le (m + J))] at hd
  linarith

/-- Normalized mutational proportion limit $\alpha^{(n)}_k / \|\alpha^{(n)}\|_{\ell_1} \to
\exp(-\mu / s) (\mu / s)^k / k!$ in the weak selection–low mutation regime
(`\label{Paper02_lim_Poisson_equil_ell_1}`). -/
theorem tendsto_weakSelectionAlphaSeq_div_norm {s μ : ℝ} (hs : 0 < s) (hμ : 0 < μ)
    {sSeq μSeq : ℕ → ℝ} (hsSeq : ∀ n : ℕ, sSeq n ∈ Ioo (0 : ℝ) 1)
    (hμSeq : ∀ n : ℕ, μSeq n ∈ Ioo (0 : ℝ) 1)
    (hsLim : Tendsto (fun n : ℕ ↦ (n : ℝ) * sSeq n) atTop (𝓝 s))
    (hμLim : Tendsto (fun n : ℕ ↦ (n : ℝ) * μSeq n) atTop (𝓝 μ)) (k : ℕ) :
    Tendsto (fun n ↦ weakSelectionAlphaSeq (μSeq n) (sSeq n) k /
      ‖weakSelectionAlphaSeq (μSeq n) (sSeq n)‖) atTop
      (𝓝 (exp (-(μ / s)) * ((μ / s) ^ k / (k.factorial : ℝ)))) := by
  have hcoord : Tendsto (fun n : ℕ ↦ weakSelectionAlphaSeq (μSeq n) (sSeq n) k) atTop
      (𝓝 ((μ / s) ^ k / (k.factorial : ℝ))) := by
    simpa [poissonAlphaSeq_apply] using
      tendsto_weakSelectionAlphaSeq_coord hs hsSeq hμSeq hsLim hμLim k
  have hnorm : Tendsto (fun n : ℕ ↦ ‖weakSelectionAlphaSeq (μSeq n) (sSeq n)‖) atTop
      (𝓝 (exp (μ / s))) := by
    simpa [norm_poissonAlphaSeq hμ.le hs] using
      (tendsto_weakSelectionAlphaSeq hs hμ hsSeq hμSeq hsLim hμLim).norm
  have hlim : ((μ / s) ^ k / (k.factorial : ℝ)) / exp (μ / s) =
      exp (-(μ / s)) * ((μ / s) ^ k / (k.factorial : ℝ)) := by rw [div_eq_inv_mul, ← exp_neg]
  exact hlim ▸ (hcoord.div hnorm (exp_pos (μ / s)).ne')

/-! ### 4. Foutel-Rodier–Etheridge and Strong Allee Population Dynamics Regimes -/

/-- Birth polynomial $r(B U + 1)$ (`\label{Paper02_foutel_etheridge_birth_death_rates}`). -/
def foutelEtheridgeBirthPoly (r B : ℝ) : Polynomial ℝ :=
  Polynomial.C r * (Polynomial.C B * Polynomial.X + 1)

theorem foutelEtheridgeBirthPoly_def (r B : ℝ) :
    foutelEtheridgeBirthPoly r B = Polynomial.C r * (Polynomial.C B * Polynomial.X + 1) := rfl

@[simp, grind =] theorem eval_foutelEtheridgeBirthPoly (r B u : ℝ) :
    (foutelEtheridgeBirthPoly r B).eval u = r * (B * u + 1) := by simp [foutelEtheridgeBirthPoly]

/-- Death polynomial $r(B U + 1) U$ (`\label{Paper02_foutel_etheridge_birth_death_rates}`). -/
def foutelEtheridgeDeathPoly (r B : ℝ) : Polynomial ℝ :=
  Polynomial.C r * (Polynomial.C B * Polynomial.X + 1) * Polynomial.X

theorem foutelEtheridgeDeathPoly_def (r B : ℝ) :
    foutelEtheridgeDeathPoly r B =
      Polynomial.C r * (Polynomial.C B * Polynomial.X + 1) * Polynomial.X := rfl

@[simp, grind =] theorem eval_foutelEtheridgeDeathPoly (r B u : ℝ) :
    (foutelEtheridgeDeathPoly r B).eval u = r * (B * u + 1) * u := by
  simp [foutelEtheridgeDeathPoly]

/-- Foutel-Rodier–Etheridge polynomial bounds (`\label{Paper02_assumption_polynomials}`). -/
theorem isBirthDeathPolyPair_foutelEtheridge {r B : ℝ} (hr : 0 < r) (hB : 0 ≤ B) :
    IsBirthDeathPolyPair (foutelEtheridgeBirthPoly r B) (foutelEtheridgeDeathPoly r B) := by
  have hpos_ne : foutelEtheridgeBirthPoly r B ≠ 0 := fun h0 ↦ by
    have hev : (foutelEtheridgeBirthPoly r B).eval 0 = 0 := by simp [h0]
    simp only [eval_foutelEtheridgeBirthPoly, mul_zero, zero_add, mul_one] at hev; linarith
  rw [isBirthDeathPolyPair_iff]
  refine ⟨fun u hu ↦ by simp only [eval_foutelEtheridgeBirthPoly]; positivity,
    fun u hu ↦ by simp only [eval_foutelEtheridgeDeathPoly]; positivity,
    Polynomial.zero_le_degree_iff.mpr hpos_ne, ?_⟩
  have hmul : foutelEtheridgeDeathPoly r B = foutelEtheridgeBirthPoly r B * Polynomial.X := rfl
  rw [hmul, Polynomial.degree_mul, Polynomial.degree_X, Polynomial.degree_eq_natDegree hpos_ne]
  exact_mod_cast Nat.lt_succ_self _

/-- Monostability of the Foutel-Rodier–Etheridge reaction operator
(`\label{Paper02_assumption_monostable_condition}`). -/
theorem isMonostableReaction_foutelEtheridge {r B μ : ℝ} {s : ℕ → ℝ}
    (hr : 0 < r) (hB : 0 ≤ B) (hμ : μ ∈ Ioo (0 : ℝ) 1)
    (hs : IsFitnessSeq s) (hstrict : StrictAnti s) :
    IsMonostableReaction s (foutelEtheridgeBirthPoly r B) (foutelEtheridgeDeathPoly r B) μ := by
  refine ⟨hs, hstrict, hμ, isBirthDeathPolyPair_foutelEtheridge hr hB,
    fun u hu ↦ ?_, fun u hu ↦ ?_, by simp, ?_, ?_⟩
  · simp only [eval_foutelEtheridgeDeathPoly, eval_foutelEtheridgeBirthPoly]
    exact mul_le_of_le_one_right (by have := hu.1; positivity) hu.2
  · simp only [eval_foutelEtheridgeBirthPoly]; have := hu.1; positivity
  · have hmul : foutelEtheridgeDeathPoly r B = foutelEtheridgeBirthPoly r B * Polynomial.X := rfl
    rw [hmul, Polynomial.derivative_mul, Polynomial.derivative_X, mul_one, Polynomial.eval_add,
      Polynomial.eval_mul, Polynomial.eval_X, mul_one, eval_foutelEtheridgeBirthPoly]
    linarith [mul_pos hr (show 0 < B * 1 + 1 by positivity)]
  · simp only [eval_foutelEtheridgeBirthPoly, eval_foutelEtheridgeDeathPoly, mul_zero, zero_add,
      mul_one, sub_zero]
    exact mul_pos (sub_pos.mpr hμ.2) hr

/-- Sharp Fisher–KPP characterization $B \le 1 / (1 - \mu)$ for the Foutel-Rodier–Etheridge model
(`\label{Paper02_regime_fisher_kpp_mullers_ratchet}`). -/
theorem isFisherKPPReaction_foutelEtheridge_iff {r B μ : ℝ} {s : ℕ → ℝ}
    (hr : 0 < r) (hB : 0 ≤ B) (hμ : μ ∈ Ioo (0 : ℝ) 1)
    (hs : IsFitnessSeq s) (hstrict : StrictAnti s) :
    IsFisherKPPReaction s (foutelEtheridgeBirthPoly r B) (foutelEtheridgeDeathPoly r B) μ ↔
      B ≤ 1 / (1 - μ) := by
  have h1m : 0 < 1 - μ := sub_pos.mpr hμ.2
  constructor
  · intro hfkpp
    by_contra hgt; push Not at hgt
    have hBm : 1 < B * (1 - μ) := (div_lt_iff₀ h1m).mp hgt
    have hB_pos : 0 < B := by nlinarith
    let u₀ : ℝ := ((1 - μ) - 1 / B) / 2
    have hu₀_pos : 0 < u₀ := by
      dsimp [u₀]; linarith [(div_lt_iff₀ hB_pos).mpr (show 1 < (1 - μ) * B by linarith)]
    have hu₀_le : u₀ ≤ 1 := by dsimp [u₀]; linarith [hμ.1, div_pos zero_lt_one hB_pos]
    have hineq := hfkpp.fisher_kpp u₀ ⟨hu₀_pos.le, hu₀_le⟩
    simp only [eval_foutelEtheridgeBirthPoly, eval_foutelEtheridgeDeathPoly, mul_zero, zero_add,
      mul_one, sub_zero] at hineq
    have hBu₀ : B * u₀ = (B * (1 - μ) - 1) / 2 := by dsimp [u₀]; field_simp [hB_pos.ne']
    have hdiff : (1 - μ) * r - ((1 - μ) * (r * (B * u₀ + 1)) - r * (B * u₀ + 1) * u₀) =
        r * u₀ * (-(B * (1 - μ) - 1) / 2) := by
      rw [show (1 - μ) * r - ((1 - μ) * (r * (B * u₀ + 1)) - r * (B * u₀ + 1) * u₀) =
        r * u₀ * (B * u₀ + 1 - B * (1 - μ)) by ring, hBu₀]; ring
    linarith [mul_neg_of_pos_of_neg (mul_pos hr hu₀_pos)
      (show -(B * (1 - μ) - 1) / 2 < 0 by linarith)]
  · intro hBle
    refine ⟨isMonostableReaction_foutelEtheridge hr hB hμ hs hstrict, fun u hu ↦ ?_⟩
    simp only [eval_foutelEtheridgeBirthPoly, eval_foutelEtheridgeDeathPoly, mul_zero, zero_add,
      mul_one, sub_zero]
    have hBm : B * (1 - μ) ≤ 1 := (le_div_iff₀ h1m).mp hBle
    have hdiff : (1 - μ) * r - ((1 - μ) * (r * (B * u + 1)) - r * (B * u + 1) * u) =
        r * u * (B * u + (1 - B * (1 - μ))) := by ring
    linarith [mul_nonneg (mul_nonneg hr.le hu.1)
      (add_nonneg (mul_nonneg hB hu.1) (show 0 ≤ 1 - B * (1 - μ) by linarith))]

/-- Critical speed $c^* = \sqrt{2 m r (1 - \mu)}$ in the Foutel-Rodier–Etheridge model. -/
@[simp] theorem criticalSpeed_foutelEtheridge (m r B μ : ℝ) :
    criticalSpeed m (foutelEtheridgeBirthPoly r B) (foutelEtheridgeDeathPoly r B) μ =
      √(2 * m * r * (1 - μ)) := by
  rw [criticalSpeed_def]
  simp only [eval_foutelEtheridgeBirthPoly, eval_foutelEtheridgeDeathPoly, mul_zero, zero_add,
    mul_one, sub_zero]; ring_nf

/-- Positivity of the Foutel-Rodier–Etheridge speed for $m, r > 0$ and $\mu \in (0, 1)$. -/
theorem criticalSpeed_foutelEtheridge_pos {m r : ℝ} (hm : 0 < m) (hr : 0 < r) (B : ℝ)
    {μ : ℝ} (hμ : μ ∈ Ioo (0 : ℝ) 1) :
    0 < criticalSpeed m (foutelEtheridgeBirthPoly r B) (foutelEtheridgeDeathPoly r B) μ := by
  rw [criticalSpeed_foutelEtheridge]; have := sub_pos.mpr hμ.2; positivity

/-- Strong Allee birth polynomial $q_+(U) = (B + 1) U$. -/
def strongAlleeBirthPoly (B : ℝ) : Polynomial ℝ := Polynomial.C (B + 1) * Polynomial.X

theorem strongAlleeBirthPoly_def (B : ℝ) :
    strongAlleeBirthPoly B = Polynomial.C (B + 1) * Polynomial.X := rfl

@[simp, grind =] theorem eval_strongAlleeBirthPoly (B u : ℝ) :
    (strongAlleeBirthPoly B).eval u = (B + 1) * u := by simp [strongAlleeBirthPoly]

/-- Strong Allee death polynomial $q_-(U) = U^2 + B$. -/
def strongAlleeDeathPoly (B : ℝ) : Polynomial ℝ := Polynomial.X ^ 2 + Polynomial.C B

theorem strongAlleeDeathPoly_def (B : ℝ) :
    strongAlleeDeathPoly B = Polynomial.X ^ 2 + Polynomial.C B := rfl

@[simp, grind =] theorem eval_strongAlleeDeathPoly (B u : ℝ) :
    (strongAlleeDeathPoly B).eval u = u ^ 2 + B := by simp [strongAlleeDeathPoly]

/-- Strong Allee polynomial growth bounds (`\label{Paper02_assumption_polynomials}`). -/
theorem isBirthDeathPolyPair_strongAllee {B : ℝ} (hB : B ∈ Ioo (0 : ℝ) (1 / 2)) :
    IsBirthDeathPolyPair (strongAlleeBirthPoly B) (strongAlleeDeathPoly B) := by
  have hdeg_pos : (strongAlleeBirthPoly B).degree = 1 :=
    Polynomial.degree_C_mul_X (by linarith [hB.1])
  have hdeg_neg : (strongAlleeDeathPoly B).degree = 2 := by
    rw [strongAlleeDeathPoly_def, Polynomial.degree_add_eq_left_of_degree_lt]
    · exact Polynomial.degree_X_pow 2
    · rw [Polynomial.degree_X_pow 2]; exact Polynomial.degree_C_le.trans_lt (by decide)
  rw [isBirthDeathPolyPair_iff]
  refine ⟨fun u hu ↦ by simp only [eval_strongAlleeBirthPoly]; have := hB.1; positivity,
    fun u hu ↦ by simp only [eval_strongAlleeDeathPoly]; have := hB.1; positivity,
    by rw [hdeg_pos]; decide, by rw [hdeg_pos, hdeg_neg]; decide⟩

/-- Negative net growth $q_+(U) - q_-(U) < 0$ for $U \in [0, B)$ in the strong Allee model. -/
theorem eval_strongAllee_sub_neg {B u : ℝ} (hB : B ∈ Ioo (0 : ℝ) (1 / 2))
    (hu : u ∈ Ico (0 : ℝ) B) :
    (strongAlleeBirthPoly B).eval u - (strongAlleeDeathPoly B).eval u < 0 := by
  simp only [eval_strongAlleeBirthPoly, eval_strongAlleeDeathPoly]
  rw [show (B + 1) * u - (u ^ 2 + B) = (1 - u) * (u - B) by ring]
  exact mul_neg_of_pos_of_neg (by linarith [hu.2, hB.2]) (sub_neg.mpr hu.2)

/-- Strong Allee failure of monostability (`\label{Paper02_assumption_monostable_condition}`). -/
theorem not_isMonostableReaction_strongAllee {B : ℝ} (hB : B ∈ Ioo (0 : ℝ) (1 / 2))
    (s : ℕ → ℝ) (μ : ℝ) :
    ¬ IsMonostableReaction s (strongAlleeBirthPoly B) (strongAlleeDeathPoly B) μ := fun hm ↦ by
  have h0 := hm.le_on_Icc 0 ⟨le_rfl, zero_le_one⟩
  simp only [eval_strongAlleeDeathPoly, eval_strongAlleeBirthPoly, sq, mul_zero, zero_add] at h0
  linarith [hB.1]

/-! ### 5. Intended-Domain Non-Vacuity Initial Profiles -/

/-- Indicator profile on $[-1, 0]$ with wild-type density $1 / 2$ and mutant density $1 / 4$. -/
def exampleInitialProfile : ℝ → ℓ¹(ℕ, ℝ) :=
  (Icc (-1 : ℝ) 0).indicator (fun _ ↦ lp.single 1 0 (1 / 2 : ℝ) + lp.single 1 1 (1 / 4 : ℝ))

theorem exampleInitialProfile_def : exampleInitialProfile = (Icc (-1 : ℝ) 0).indicator
    (fun _ ↦ lp.single 1 0 (1 / 2 : ℝ) + lp.single 1 1 (1 / 4 : ℝ)) := rfl

/-- Tracer indicator profile on $[-1, 0]$ labelling the initial single-mutant subpopulation. -/
def exampleTracerProfile : ℝ → ℓ¹(ℕ, ℝ) :=
  (Icc (-1 : ℝ) 0).indicator (fun _ ↦ lp.single 1 1 (1 / 4 : ℝ))

theorem exampleTracerProfile_def : exampleTracerProfile =
    (Icc (-1 : ℝ) 0).indicator (fun _ ↦ lp.single 1 1 (1 / 4 : ℝ)) := rfl

private lemma stronglyMeasurable_indicator_Icc (c : ℓ¹(ℕ, ℝ)) :
    StronglyMeasurable ((Icc (-1 : ℝ) 0).indicator (fun _ ↦ c)) :=
  stronglyMeasurable_const.indicator measurableSet_Icc

private lemma ae_continuous_indicator_Icc (c : ℓ¹(ℕ, ℝ)) :
    ∃ N : Set ℝ, volume N = 0 ∧
      ∀ x ∈ univ \ N, ContinuousAt ((Icc (-1 : ℝ) 0).indicator (fun _ ↦ c)) x := by
  refine ⟨({-1, 0} : Set ℝ), by
    rw [Set.insert_eq, measure_union_null (measure_singleton (-1)) (measure_singleton 0)],
    fun x hx ↦ ?_⟩
  rcases lt_trichotomy x (-1) with hlt | rfl | hgt
  · refine (continuousAt_const (y := (0 : ℓ¹(ℕ, ℝ)))).congr ?_
    filter_upwards [Iio_mem_nhds hlt] with y hy; simp [not_le.mpr hy]
  · exact absurd (by simp : (-1 : ℝ) ∈ ({-1, 0} : Set ℝ)) hx.2
  · rcases lt_trichotomy x 0 with hlt0 | rfl | hgt0
    · refine (continuousAt_const (y := c)).congr ?_
      filter_upwards [Ioo_mem_nhds hgt hlt0] with y hy; simp [hy.1.le, hy.2.le]
    · exact absurd (by simp : (0 : ℝ) ∈ ({-1, 0} : Set ℝ)) hx.2
    · refine (continuousAt_const (y := (0 : ℓ¹(ℕ, ℝ)))).congr ?_
      filter_upwards [Ioi_mem_nhds hgt0] with y hy; simp [not_le.mpr hy]

private lemma norm_indicator_Icc_le (c : ℓ¹(ℕ, ℝ)) (x : ℝ) :
    ‖(Icc (-1 : ℝ) 0).indicator (fun _ ↦ c) x‖ ≤ ‖c‖ := by
  by_cases hx : x ∈ Icc (-1 : ℝ) 0 <;> simp [hx]

private lemma isNonnegSeq_indicator_Icc {c : ℓ¹(ℕ, ℝ)} (hc : IsNonnegSeq c) (x : ℝ) :
    IsNonnegSeq ((Icc (-1 : ℝ) 0).indicator (fun _ ↦ c) x) := by
  rw [isNonnegSeq_iff]; intro k
  by_cases hx : x ∈ Icc (-1 : ℝ) 0 <;> [simpa [hx] using hc k; simp [hx]]

private lemma memLp_top_indicator_Icc (c : ℓ¹(ℕ, ℝ)) :
    MemLp ((Icc (-1 : ℝ) 0).indicator (fun _ ↦ c)) ⊤ volume :=
  memLp_top_of_bound (stronglyMeasurable_indicator_Icc c).aestronglyMeasurable ‖c‖
    (Filter.Eventually.of_forall (norm_indicator_Icc_le c))

private lemma norm_exampleVec_le_one :
    ‖(lp.single (E := fun _ : ℕ ↦ ℝ) 1 0 (1 / 2 : ℝ) +
      lp.single (E := fun _ : ℕ ↦ ℝ) 1 1 (1 / 4 : ℝ))‖ ≤ 1 := by
  refine (norm_add_le _ _).trans ?_
  rw [lp.norm_single zero_lt_one, lp.norm_single zero_lt_one, Real.norm_eq_abs, Real.norm_eq_abs]
  norm_num

/-- `exampleInitialProfile` satisfies `\label{Paper02_assumption_initial_condition}`. -/
theorem isInitialProfile_exampleInitialProfile : IsInitialProfile exampleInitialProfile := by
  refine ⟨isNonnegSeq_indicator_Icc ?_, stronglyMeasurable_indicator_Icc _,
    ae_continuous_indicator_Icc _, memLp_top_indicator_Icc _,
    ⟨∅, measure_empty, fun ε hε ↦ ⟨2, fun k hk x _ ↦ ?_⟩⟩⟩
  · rw [isNonnegSeq_iff]; intro k
    simp only [lp.coeFn_add, Pi.add_apply, lp.single_apply, Pi.single_apply]
    split_ifs <;> norm_num
  · have hzero (j : ℕ) : exampleInitialProfile x (j + k) = 0 := by
      rw [exampleInitialProfile_def]
      by_cases hx : x ∈ Icc (-1 : ℝ) 0
      · simp only [Set.indicator_of_mem hx, lp.coeFn_add, Pi.add_apply, lp.single_apply,
          Pi.single_apply, show j + k ≠ 0 by omega, show j + k ≠ 1 by omega, ↓reduceIte, add_zero]
      · simp [hx]
    simpa [hzero] using hε

/-- `exampleInitialProfile` satisfies `\label{Paper02_assumption_initial_condition_modified}`. -/
theorem isControlledInitialProfile_exampleInitialProfile :
    IsControlledInitialProfile exampleInitialProfile := by
  refine ⟨isInitialProfile_exampleInitialProfile, ?_, ?_, ?_⟩
  · rw [exampleInitialProfile_def,
      eLpNorm_exponent_top (stronglyMeasurable_indicator_Icc _).aestronglyMeasurable]
    exact (eLpNormEssSup_le_of_ae_bound (Filter.Eventually.of_forall fun x ↦
      (norm_indicator_Icc_le _ x).trans norm_exampleVec_le_one)).trans_eq ENNReal.ofReal_one
  · refine (show (0 : ℝ≥0∞) < volume (Icc (-1 : ℝ) 0) by rw [Real.volume_Icc]; norm_num).trans_le
      (measure_mono fun x hx ↦ by simp [exampleInitialProfile_def, hx, lp.single_apply])
  · refine ⟨lp.single 1 1 (1 / 2 : ℝ), ?_, fun k hk ↦ Filter.Eventually.of_forall fun x ↦
      ⟨isInitialProfile_exampleInitialProfile.nonneg x k, ?_⟩⟩
    · rw [isNonnegSeq_iff]; intro j
      simp only [lp.single_apply, Pi.single_apply]; split_ifs <;> norm_num
    · rw [exampleInitialProfile_def]
      by_cases hx : x ∈ Icc (-1 : ℝ) 0
      · simp only [Set.indicator_of_mem hx, lp.coeFn_add, Pi.add_apply, lp.single_apply,
          Pi.single_apply]
        by_cases hk1 : k = 1
        · subst hk1; norm_num
        · simp [hk1, show k ≠ 0 by omega]
      · simp [hx]

/-- The support of `exampleInitialProfile` is contained in $(-\infty, 1]$. -/
theorem support_exampleInitialProfile_subset :
    Function.support exampleInitialProfile ⊆ Iic (1 : ℝ) := fun x hx ↦ by
  rw [Function.mem_support, exampleInitialProfile_def] at hx
  by_cases hmem : x ∈ Icc (-1 : ℝ) 0 <;>
    [exact Set.mem_Iic.mpr (hmem.2.trans zero_le_one); simp [hmem] at hx]

/-- `(exampleInitialProfile, exampleTracerProfile)` satisfies
`\label{Paper02_assumption_initial_condition_labelled_particles}`. -/
theorem isTracerInitialPair_example :
    IsTracerInitialPair exampleInitialProfile exampleTracerProfile := by
  refine ⟨isControlledInitialProfile_exampleInitialProfile, isNonnegSeq_indicator_Icc ?_,
    stronglyMeasurable_indicator_Icc _, memLp_top_indicator_Icc _,
    ae_continuous_indicator_Icc _, fun x k ↦ ?_⟩
  · rw [isNonnegSeq_iff]; intro k
    simp only [lp.single_apply, Pi.single_apply]; split_ifs <;> norm_num
  · rw [exampleTracerProfile_def, exampleInitialProfile_def]
    by_cases hx : x ∈ Icc (-1 : ℝ) 0
    · simp only [Set.indicator_of_mem hx, lp.coeFn_add, Pi.add_apply, lp.single_apply,
        Pi.single_apply]; split_ifs <;> norm_num
    · simp [hx]

/-- The wild-type coordinate of `exampleTracerProfile` vanishes identically. -/
@[simp] theorem exampleTracerProfile_zero_coord (x : ℝ) : exampleTracerProfile x 0 = 0 := by
  rw [exampleTracerProfile_def]; by_cases hx : x ∈ Icc (-1 : ℝ) 0 <;> simp [hx, lp.single_apply]

/-- `exampleTracerProfile` is non-zero at $x = 0$. -/
theorem exists_exampleTracerProfile_ne_zero : ∃ x : ℝ, exampleTracerProfile x ≠ 0 := by
  refine ⟨0, fun h0 ↦ ?_⟩
  have h1 := congrArg (fun v : ℓ¹(ℕ, ℝ) ↦ v 1) h0
  simp [exampleTracerProfile_def, show (0 : ℝ) ∈ Icc (-1 : ℝ) 0 from ⟨by norm_num, le_rfl⟩,
    lp.single_apply] at h1

end Papers.arxiv_2607_12864
