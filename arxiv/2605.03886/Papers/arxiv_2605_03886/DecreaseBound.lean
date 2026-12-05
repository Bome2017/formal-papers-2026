module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Suman Cha, Seongchan Lee, Antonin Schrab,
   Ilmun Kim, "More Permutations Do Not Always Increase Power: Non-monotonicity in Monte Carlo
   Permutation Tests", arXiv:2605.03886 (v1), https://arxiv.org/abs/2605.03886. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_03886.Setup
public import Mathlib.Analysis.SpecialFunctions.Stirling

/-!
# Quantitative Power-Decrease Bound on Critical-Count Plateaus (Proposition 1 & Appendix A.2)

Formalizes Proposition 1 (`\label{prop:decrease_size_uncond}`) and its complete proof in
Appendix A.2 from:
Suman Cha, Seongchan Lee, Antonin Schrab, and Ilmun Kim,
*More Permutations Do Not Always Increase Power: Non-monotonicity in Monte Carlo Permutation Tests*
(`arXiv:2605.03886v1`).

## Main declarations

- `Papers.«arxiv-2605.03886».condPower_sub_succ_of_plateau`,
  `Papers.«arxiv-2605.03886».condPower_sub_succ_of_plateau_toNat`,
  `Papers.«arxiv-2605.03886».uncondPower_sub_succ_eq_integral`,
  `Papers.«arxiv-2605.03886».uncondPower_sub_succ_eq_integral_toNat`: exact conditional and
  unconditional power-decrease identities on a critical-count plateau $k_{B+1} = k_B =: k$:
  $$\mathrm{Pow}(B) - \mathrm{Pow}(B + 1) =
    \mathbb{E}\bigl[q(\mathcal{X})\,\mathbb{P}(\mathrm{Binomial}(B, q(\mathcal{X})) = k)\bigr].$$
- `Papers.«arxiv-2605.03886».modeProb`,
  `Papers.«arxiv-2605.03886».choose_eq_modeProb_mul_choose_succ`,
  `Papers.«arxiv-2605.03886».binomial_pmf_at_mode_eq`,
  `Papers.«arxiv-2605.03886».pow_mul_one_sub_pow_le_at_mode`,
  `Papers.«arxiv-2605.03886».mul_binomial_real_singleton_le_at_mode`: mode probability
  $q^\star = (k + 1) / (B + 1)$, absorption identity $b(k; B, q^\star) = b(k + 1; B + 1, q^\star)$,
  and global maximization of $q \mapsto q\,b(k; B, q)$ on $[0, 1]$ at $q^\star$.
- `Papers.«arxiv-2605.03886».robbins_factorial_lower`,
  `Papers.«arxiv-2605.03886».robbins_factorial_upper`,
  `Papers.«arxiv-2605.03886».robbins_exponent_neg`,
  `Papers.«arxiv-2605.03886».binomial_mode_pmf_le`,
  `Papers.«arxiv-2605.03886».modeProb_mul_binomial_real_singleton_le`: Robbins' effective double
  inequality for $n!$ ($n \ge 1$), strict negativity of the Robbins exponent
  $\frac{1}{12N} - \frac{1}{12m + 1} - \frac{1}{12(N - m) + 1} < 0$, and the resulting upper bound
  $q^\star b(k; B, q^\star) \le (2\pi(B + 1))^{-1/2} \sqrt{q^\star / (1 - q^\star)}$.
- `Papers.«arxiv-2605.03886».condPower_sub_succ_le`,
  `Papers.«arxiv-2605.03886».uncondPower_sub_succ_le`: **Proposition 1**
  (`\label{prop:decrease_size_uncond}`), proving the distribution-free $O(B^{-1/2})$ upper bound
  $$\mathrm{Pow}(B) - \mathrm{Pow}(B + 1) \le
    \frac{1}{\sqrt{2\pi(B + 1)}} \sqrt{\frac{\alpha}{1 - \alpha}}$$
  whenever $k_{B+1} = k_B$.
-/

@[expose] public section

namespace Papers.arxiv_2605_03886

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal unitInterval Topology Real

/-! ### Part 1: Exact conditional and unconditional power-decrease identities on a plateau -/

section PlateauIdentity

/-- On a critical-count plateau $k_{B+1} = k_B < 0$, both $\phi_B(\mathcal{X})$ and
$\phi_{B+1}(\mathcal{X})$ vanish, so the conditional power difference is zero. -/
theorem condPower_sub_succ_of_plateau_neg (G : Type*) [MeasurableSpace G] {𝒳 : Type*} [SMul G 𝒳]
    (T : 𝒳 → ℝ) {α : ℝ} {B : ℕ}
    (hk : criticalCount α (B + 1) = criticalCount α B) (hk0 : criticalCount α B < 0) (x : 𝒳) :
    condPower G T α B x - condPower G T α (B + 1) x = 0 := by
  have hk1 : criticalCount α (B + 1) < 0 := hk.trans_lt hk0
  rw [condPower_eq_zero_of_criticalCount_neg G T hk0 x,
    condPower_eq_zero_of_criticalCount_neg G T hk1 x, sub_self]

/-- When $k_{B+1} = k_B < 0$, the unconditional power difference
$\mathrm{Pow}(B) - \mathrm{Pow}(B + 1)$ vanishes. -/
theorem uncondPower_sub_succ_eq_zero_of_neg (G : Type*) [MeasurableSpace G] {𝒳 : Type*}
    [MeasurableSpace 𝒳] [SMul G 𝒳] (P : Measure 𝒳) (T : 𝒳 → ℝ) {α : ℝ} {B : ℕ}
    (hk : criticalCount α (B + 1) = criticalCount α B) (hk0 : criticalCount α B < 0) :
    uncondPower G P T α B - uncondPower G P T α (B + 1) = 0 := by
  have hk1 : criticalCount α (B + 1) < 0 := hk.trans_lt hk0
  simp [uncondPower_def, condPower_eq_zero_of_criticalCount_neg G T hk0,
    condPower_eq_zero_of_criticalCount_neg G T hk1]

variable (G : Type*) [Group G] [Fintype G] [MeasurableSpace G] [MeasurableSingletonClass G]
  {𝒳 : Type*} [MulAction G 𝒳]

/-- On a critical-count plateau $k_{B+1} = k_B \ge 0$, the conditional power decrease equals
$q(\mathcal{X})\,\mathbb{P}(\mathrm{Binomial}(B, q(\mathcal{X})) = k_B.\mathrm{toNat})$. -/
theorem condPower_sub_succ_of_plateau_toNat (T : 𝒳 → ℝ) {α : ℝ} {B : ℕ}
    (hk : criticalCount α (B + 1) = criticalCount α B) (hk0 : 0 ≤ criticalCount α B) (x : 𝒳) :
    condPower G T α B x - condPower G T α (B + 1) x =
      (exceedanceProb G T x : ℝ) *
        Bin(B, exceedanceProb G T x).real {(criticalCount α B).toNat} := by
  have hk1 : 0 ≤ criticalCount α (B + 1) := hk ▸ hk0
  rw [condPower_eq_binomial_Iic G T hk0 x, condPower_eq_binomial_Iic G T hk1 x, hk,
    binomial_real_succ_Iic]
  ring

/-- **Conditional plateau power-decrease identity** (Proposition 1, conditional form): when
$k_{B+1} = k_B$,
$\phi_B(\mathcal{X}) - \phi_{B+1}(\mathcal{X}) =
  q(\mathcal{X})\,\mathbb{P}(\mathrm{Binomial}(B, q(\mathcal{X})) = k_B)$. -/
theorem condPower_sub_succ_of_plateau (T : 𝒳 → ℝ) {α : ℝ} {B : ℕ}
    (hk : criticalCount α (B + 1) = criticalCount α B) (x : 𝒳) :
    condPower G T α B x - condPower G T α (B + 1) x =
      (exceedanceProb G T x : ℝ) *
        Bin(B, exceedanceProb G T x).real {r : ℕ | (r : ℤ) = criticalCount α B} := by
  rcases lt_or_ge (criticalCount α B) 0 with hk0 | hk0
  · rw [condPower_sub_succ_of_plateau_neg G T hk hk0 x]
    have hempty : {r : ℕ | (r : ℤ) = criticalCount α B} = ∅ := by
      ext r
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      exact ((Nat.cast_nonneg r).trans_lt' hk0).ne'
    rw [hempty, measureReal_empty, mul_zero]
  · rw [condPower_sub_succ_of_plateau_toNat G T hk hk0 x]
    congr 2
    ext r
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    omega

/-- **Proposition 1, Part 1 (`\label{prop:decrease_size_uncond}`)**: on a critical-count plateau
$k_{B+1} = k_B$, the unconditional power decrease equals
$\mathrm{Pow}(B) - \mathrm{Pow}(B + 1) =
  \mathbb{E}[q(\mathcal{X})\,\mathbb{P}(\mathrm{Binomial}(B, q(\mathcal{X})) = k_B)]$. -/
theorem uncondPower_sub_succ_eq_integral [MeasurableSpace 𝒳] [MeasurableConstSMul G 𝒳]
    (P : Measure 𝒳) [IsProbabilityMeasure P] {T : 𝒳 → ℝ} (hT : Measurable T) {α : ℝ} {B : ℕ}
    (hk : criticalCount α (B + 1) = criticalCount α B) :
    uncondPower G P T α B - uncondPower G P T α (B + 1) =
      ∫ x, (exceedanceProb G T x : ℝ) *
        Bin(B, exceedanceProb G T x).real {r : ℕ | (r : ℤ) = criticalCount α B} ∂P := by
  rw [uncondPower_def, uncondPower_def,
    ← integral_sub (integrable_condPower G P hT α B) (integrable_condPower G P hT α (B + 1))]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  exact condPower_sub_succ_of_plateau G T hk x

/-- **Proposition 1, Part 1 (nonnegative threshold form)**: when $k_{B+1} = k_B \ge 0$,
$\mathrm{Pow}(B) - \mathrm{Pow}(B + 1) =
  \mathbb{E}[q(\mathcal{X})\,\mathbb{P}(\mathrm{Binomial}(B, q(\mathcal{X})) =
  k_B.\mathrm{toNat})]$. -/
theorem uncondPower_sub_succ_eq_integral_toNat [MeasurableSpace 𝒳] [MeasurableConstSMul G 𝒳]
    (P : Measure 𝒳) [IsProbabilityMeasure P] {T : 𝒳 → ℝ} (hT : Measurable T) {α : ℝ} {B : ℕ}
    (hk : criticalCount α (B + 1) = criticalCount α B) (hk0 : 0 ≤ criticalCount α B) :
    uncondPower G P T α B - uncondPower G P T α (B + 1) =
      ∫ x, (exceedanceProb G T x : ℝ) *
        Bin(B, exceedanceProb G T x).real {(criticalCount α B).toNat} ∂P := by
  rw [uncondPower_def, uncondPower_def,
    ← integral_sub (integrable_condPower G P hT α B) (integrable_condPower G P hT α (B + 1))]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  exact condPower_sub_succ_of_plateau_toNat G T hk hk0 x

end PlateauIdentity

/-! ### Part 2: Maximizer $q^\star = (k + 1) / (B + 1)$ and binomial absorption identity -/

section ModeMaximization

/-- Maximizing success probability $q^\star \coloneqq (k + 1) / (B + 1)$ of the weighted binomial
point mass $q \mapsto q \, \binom{B}{k} q^k (1 - q)^{B - k}$ (Appendix A.2). -/
noncomputable def modeProb (B k : ℕ) : ℝ :=
  ((k + 1 : ℕ) : ℝ) / ((B + 1 : ℕ) : ℝ)

/-- Definitional equation for `modeProb`. -/
theorem modeProb_def (B k : ℕ) :
    modeProb B k = ((k + 1 : ℕ) : ℝ) / ((B + 1 : ℕ) : ℝ) := rfl

/-- `modeProb B k` is strictly positive for all $B, k \in \mathbb{N}$. -/
theorem modeProb_pos (B k : ℕ) : 0 < modeProb B k := by
  rw [modeProb_def]
  positivity

/-- For $k \le B$, `modeProb B k ≤ 1`. -/
theorem modeProb_le_one {B k : ℕ} (hk : k ≤ B) : modeProb B k ≤ 1 := by
  rw [modeProb_def, div_le_one (by positivity)]
  exact Nat.cast_le.2 (Nat.add_le_add_right hk 1)

/-- For $k < B$, `modeProb B k < 1`. -/
theorem modeProb_lt_one {B k : ℕ} (hk : k < B) : modeProb B k < 1 := by
  rw [modeProb_def, div_lt_one (by positivity)]
  exact Nat.cast_lt.2 (Nat.add_lt_add_right hk 1)

/-- Complement formula $1 - q^\star = (B - k) / (B + 1)$ for $k \le B$. -/
theorem one_sub_modeProb {B k : ℕ} (hk : k ≤ B) :
    1 - modeProb B k = ((B - k : ℕ) : ℝ) / ((B + 1 : ℕ) : ℝ) := by
  have hB : ((B + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  rw [modeProb_def, one_sub_div hB, Nat.cast_sub hk]
  push_cast
  ring

/-- For $k < B$, $1 - q^\star > 0$. -/
theorem one_sub_modeProb_pos {B k : ℕ} (hk : k < B) : 0 < 1 - modeProb B k :=
  sub_pos.2 (modeProb_lt_one hk)

/-- `modeProb B k` bundled as an element of `unitInterval` for $k \le B$. -/
noncomputable def modeProbUnitInterval (B k : ℕ) (hk : k ≤ B) : unitInterval :=
  ⟨modeProb B k, (modeProb_pos B k).le, modeProb_le_one hk⟩

@[simp, grind =]
theorem coe_modeProbUnitInterval (B k : ℕ) (hk : k ≤ B) :
    ((modeProbUnitInterval B k hk : unitInterval) : ℝ) = modeProb B k := rfl

/-- Binomial absorption identity $\binom{B}{k} = q^\star \binom{B + 1}{k + 1}$ with
$q^\star = (k + 1) / (B + 1)$ (Appendix A.2). -/
theorem choose_eq_modeProb_mul_choose_succ (B k : ℕ) :
    (B.choose k : ℝ) = modeProb B k * ((B + 1).choose (k + 1) : ℝ) := by
  have hnat : (B + 1) * B.choose k = (B + 1).choose (k + 1) * (k + 1) :=
    Nat.add_one_mul_choose_eq B k
  have hreal : ((B + 1 : ℕ) : ℝ) * (B.choose k : ℝ) =
      ((B + 1).choose (k + 1) : ℝ) * ((k + 1 : ℕ) : ℝ) := by
    exact_mod_cast hnat
  have hB : ((B + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  rw [modeProb_def, div_mul_eq_mul_div, eq_div_iff hB]
  linarith

/-- Absorption identity for the binomial probability mass function at $q^\star = (k + 1) / (B + 1)$:
$b(k; B, q^\star) = b(k + 1; B + 1, q^\star)$ (Appendix A.2, lines 579–583). -/
theorem binomial_pmf_at_mode_eq (B k : ℕ) :
    (B.choose k : ℝ) * modeProb B k ^ k * (1 - modeProb B k) ^ (B - k) =
      ((B + 1).choose (k + 1) : ℝ) * modeProb B k ^ (k + 1) *
        (1 - modeProb B k) ^ (B + 1 - (k + 1)) := by
  rw [choose_eq_modeProb_mul_choose_succ, Nat.succ_sub_succ, pow_succ]
  ring

/-- Absorption identity for `Bin(B, q^\star).real {k}` at $q^\star = (k + 1) / (B + 1)$:
$\mathrm{Bin}(B, q^\star)(\{k\}) = \mathrm{Bin}(B + 1, q^\star)(\{k + 1\})$. -/
theorem binomial_real_singleton_at_mode_eq {B k : ℕ} (hk : k ≤ B) :
    Bin(B, modeProbUnitInterval B k hk).real {k} =
      Bin(B + 1, modeProbUnitInterval B k hk).real {k + 1} := by
  rw [binomial_real_singleton, binomial_real_singleton, coe_modeProbUnitInterval]
  exact binomial_pmf_at_mode_eq B k

/-- Global maximization of $q \mapsto q^{k+1}(1 - q)^{B - k}$ on $[0, 1]$ at
$q^\star = (k + 1) / (B + 1)$ (Appendix A.2, lines 571–575). -/
theorem pow_mul_one_sub_pow_le_at_mode {B k : ℕ} (hk : k ≤ B) {q : ℝ}
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    q ^ (k + 1) * (1 - q) ^ (B - k) ≤
      modeProb B k ^ (k + 1) * (1 - modeProb B k) ^ (B - k) := by
  rcases eq_or_lt_of_le hk with rfl | hlt
  · simp only [Nat.sub_self, pow_zero, mul_one, modeProb_def, div_self (by positivity :
      ((k + 1 : ℕ) : ℝ) ≠ 0), one_pow]
    exact pow_le_one₀ hq0 hq1
  · set qstar := modeProb B k
    have hqstar_pos : 0 < qstar := modeProb_pos B k
    have h1qstar_pos : 0 < 1 - qstar := one_sub_modeProb_pos hlt
    have h1 : (q / qstar) ^ (k + 1) ≤ Real.exp (((k + 1 : ℕ) : ℝ) * (q / qstar - 1)) := by
      rw [Real.exp_nat_mul]
      refine pow_le_pow_left₀ (by positivity) ?_ (k + 1)
      linarith [Real.add_one_le_exp (q / qstar - 1)]
    have h2 : ((1 - q) / (1 - qstar)) ^ (B - k) ≤
        Real.exp (((B - k : ℕ) : ℝ) * ((1 - q) / (1 - qstar) - 1)) := by
      rw [Real.exp_nat_mul]
      refine pow_le_pow_left₀ (by positivity) ?_ (B - k)
      linarith [Real.add_one_le_exp ((1 - q) / (1 - qstar) - 1)]
    have hmul : (q / qstar) ^ (k + 1) * ((1 - q) / (1 - qstar)) ^ (B - k) ≤
        Real.exp (((k + 1 : ℕ) : ℝ) * (q / qstar - 1) +
          ((B - k : ℕ) : ℝ) * ((1 - q) / (1 - qstar) - 1)) := by
      rw [Real.exp_add]
      exact mul_le_mul h1 h2 (by positivity) (by positivity)
    have hexp_zero : ((k + 1 : ℕ) : ℝ) * (q / qstar - 1) +
        ((B - k : ℕ) : ℝ) * ((1 - q) / (1 - qstar) - 1) = 0 := by
      have hk1 : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      have hBk : ((B - k : ℕ) : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.2 (Nat.sub_ne_zero_of_lt hlt)
      have hB1 : ((B + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      have hqstar_eq : qstar = ((k + 1 : ℕ) : ℝ) / ((B + 1 : ℕ) : ℝ) := rfl
      have h1qstar_eq : 1 - qstar = ((B - k : ℕ) : ℝ) / ((B + 1 : ℕ) : ℝ) :=
        one_sub_modeProb hk
      rw [h1qstar_eq, hqstar_eq]
      field_simp [hk1, hBk, hB1]
      rw [Nat.cast_sub hk]
      push_cast
      ring
    rw [hexp_zero, Real.exp_zero, div_pow, div_pow, div_mul_div_comm,
      div_le_one (by positivity)] at hmul
    exact hmul

/-- For any $q \in [0, 1]$ and $0 \le k \le B$,
$q\,\mathrm{Bin}(B, q)(\{k\}) \le q^\star\,\mathrm{Bin}(B, q^\star)(\{k\})$. -/
theorem mul_binomial_real_singleton_le_at_mode {B k : ℕ} (hk : k ≤ B) (q : unitInterval) :
    (q : ℝ) * Bin(B, q).real {k} ≤
      modeProb B k * Bin(B, modeProbUnitInterval B k hk).real {k} := by
  rw [binomial_real_singleton, binomial_real_singleton, coe_modeProbUnitInterval]
  have hpow := pow_mul_one_sub_pow_le_at_mode hk q.2.1 q.2.2
  have hchoose : (0 : ℝ) ≤ (B.choose k : ℝ) := Nat.cast_nonneg _
  calc
    (q : ℝ) * ((B.choose k : ℝ) * (q : ℝ) ^ k * (1 - (q : ℝ)) ^ (B - k))
      = (B.choose k : ℝ) * ((q : ℝ) ^ (k + 1) * (1 - (q : ℝ)) ^ (B - k)) := by
        rw [pow_succ]; ring
    _ ≤ (B.choose k : ℝ) * (modeProb B k ^ (k + 1) * (1 - modeProb B k) ^ (B - k)) :=
        mul_le_mul_of_nonneg_left hpow hchoose
    _ = modeProb B k *
          ((B.choose k : ℝ) * modeProb B k ^ k * (1 - modeProb B k) ^ (B - k)) := by
        rw [pow_succ]; ring

end ModeMaximization

/-! ### Part 3: Robbins' bounds for Stirling's formula -/

section RobbinsBounds

private theorem tendsto_log_stirlingSeq_add_one :
    Tendsto (fun k : ℕ ↦ Real.log (Stirling.stirlingSeq (k + 1))) atTop (𝓝 (Real.log (√π))) :=
  (Stirling.tendsto_stirlingSeq_sqrt_pi.comp (tendsto_add_atTop_nat 1)).log (by positivity)

private theorem tendsto_inv_linear_atTop (a b : ℝ) (ha : 0 < a) :
    Tendsto (fun k : ℕ ↦ 1 / (a * ((k + 1 : ℕ) : ℝ) + b)) atTop (𝓝 0) := by
  have h1 : Tendsto (fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)
  have h2 : Tendsto (fun k : ℕ ↦ a * ((k + 1 : ℕ) : ℝ) + b) atTop atTop :=
    (Tendsto.const_mul_atTop ha h1).atTop_add tendsto_const_nhds
  exact tendsto_const_nhds.div_atTop h2

/-- Upper bound on $\log(\mathrm{stirlingSeq}\, n)$ from Robbins' telescopic inequality:
$\log(\mathrm{stirlingSeq}\, n) - \frac{1}{12n} \le \log\sqrt{\pi}$ for all $n \ge 1$. -/
theorem log_stirlingSeq_sub_le_log_sqrt_pi {n : ℕ} (hn : n ≠ 0) :
    Real.log (Stirling.stirlingSeq n) - 1 / (12 * (n : ℝ)) ≤ Real.log (√π) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  let u : ℕ → ℝ := fun m ↦
    Real.log (Stirling.stirlingSeq (m + 1)) - 1 / (12 * ((m + 1 : ℕ) : ℝ) + 0)
  have hmono : Monotone u := by
    refine monotone_nat_of_le_succ fun m ↦ ?_
    dsimp only [u]
    have hdiff := Stirling.log_stirlingSeq_sdiff_le (m + 1)
    have hfrac : (1 : ℝ) / (12 * ((m + 1 : ℕ) : ℝ) * (((m + 1 : ℕ) : ℝ) + 1)) =
        1 / (12 * ((m + 1 : ℕ) : ℝ) + 0) - 1 / (12 * ((m + 1 + 1 : ℕ) : ℝ) + 0) := by
      have hm1 : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      have hm2 : ((m + 1 + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      push_cast
      field_simp
      ring
    linarith
  have htend : Tendsto u atTop (𝓝 (Real.log (√π))) := by
    simpa only [sub_zero] using
      tendsto_log_stirlingSeq_add_one.sub (tendsto_inv_linear_atTop 12 0 (by norm_num))
  simpa only [u, add_zero] using hmono.ge_of_tendsto htend k

/-- Lower bound on successive differences of $\log(\mathrm{stirlingSeq})$ from the first term of
the series `Stirling.log_stirlingSeq_sdiff_hasSum`:
$\frac{1}{12(m + 1) + 1} - \frac{1}{12(m + 2) + 1} \le
  \log(\mathrm{stirlingSeq}(m + 1)) - \log(\mathrm{stirlingSeq}(m + 2))$. -/
theorem log_stirlingSeq_sdiff_ge (m : ℕ) :
    1 / (12 * ((m + 1 : ℕ) : ℝ) + 1) - 1 / (12 * ((m + 1 + 1 : ℕ) : ℝ) + 1) ≤
      Real.log (Stirling.stirlingSeq (m + 1)) - Real.log (Stirling.stirlingSeq (m + 1 + 1)) := by
  let f : ℕ → ℝ := fun k ↦
    (1 : ℝ) / (2 * ↑(k + 1) + 1) * ((1 / (2 * ↑(m + 1) + 1)) ^ 2) ^ ↑(k + 1)
  have hf0 : f 0 ≤
      Real.log (Stirling.stirlingSeq (m + 1)) - Real.log (Stirling.stirlingSeq (m + 2)) := by
    refine hasSum_le (fun k ↦ ?_)
      (hasSum_ite_eq 0 (f 0)) (Stirling.log_stirlingSeq_sdiff_hasSum m)
    split_ifs with hk
    · subst hk; exact le_rfl
    · positivity
  refine le_trans ?_ hf0
  dsimp only [f]
  set x : ℝ := (m : ℝ)
  have hx : 0 ≤ x := Nat.cast_nonneg m
  have hdiff :
      (1 : ℝ) / (2 * ↑(0 + 1) + 1) * ((1 / (2 * ↑(m + 1) + 1)) ^ 2) ^ ↑(0 + 1) -
        (1 / (12 * ((m + 1 : ℕ) : ℝ) + 1) - 1 / (12 * ((m + 1 + 1 : ℕ) : ℝ) + 1)) =
      (24 * x + 1) /
        (3 * (2 * x + 3) ^ 2 * (12 * x + 13) * (12 * x + 25)) := by
    dsimp only [x]
    push_cast
    field_simp
    ring
  have hnonneg : 0 ≤ (24 * x + 1) /
      (3 * (2 * x + 3) ^ 2 * (12 * x + 13) * (12 * x + 25)) := by positivity
  linarith

/-- Lower bound on $\log(\mathrm{stirlingSeq}\, n)$ from Robbins' telescopic inequality:
$\log\sqrt{\pi} \le \log(\mathrm{stirlingSeq}\, n) - \frac{1}{12n + 1}$ for all $n \ge 1$. -/
theorem log_sqrt_pi_le_log_stirlingSeq_sub {n : ℕ} (hn : n ≠ 0) :
    Real.log (√π) ≤ Real.log (Stirling.stirlingSeq n) - 1 / (12 * (n : ℝ) + 1) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  let v : ℕ → ℝ := fun m ↦
    Real.log (Stirling.stirlingSeq (m + 1)) - 1 / (12 * ((m + 1 : ℕ) : ℝ) + 1)
  have hanti : Antitone v := by
    refine antitone_nat_of_succ_le fun m ↦ ?_
    dsimp only [v]
    linarith [log_stirlingSeq_sdiff_ge m]
  have htend : Tendsto v atTop (𝓝 (Real.log (√π))) := by
    simpa only [sub_zero] using
      tendsto_log_stirlingSeq_add_one.sub (tendsto_inv_linear_atTop 12 1 (by norm_num))
  exact hanti.le_of_tendsto htend k

/-- Robbins' upper bound on `Stirling.stirlingSeq n` for $n \ge 1$:
$\mathrm{stirlingSeq}\, n \le \sqrt{\pi} \exp\bigl(\frac{1}{12n}\bigr)$. -/
theorem stirlingSeq_le_sqrt_pi_mul_exp {n : ℕ} (hn : n ≠ 0) :
    Stirling.stirlingSeq n ≤ √π * Real.exp (1 / (12 * (n : ℝ))) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  have hpos : 0 < Stirling.stirlingSeq (k + 1) := Stirling.stirlingSeq'_pos k
  have hlog := log_stirlingSeq_sub_le_log_sqrt_pi (Nat.succ_ne_zero k)
  rw [sub_le_iff_le_add] at hlog
  have hexp := Real.exp_le_exp.2 hlog
  rwa [Real.exp_log hpos, Real.exp_add, Real.exp_log (by positivity)] at hexp

/-- Robbins' lower bound on `Stirling.stirlingSeq n` for $n \ge 1$:
$\sqrt{\pi} \exp\bigl(\frac{1}{12n + 1}\bigr) \le \mathrm{stirlingSeq}\, n$. -/
theorem sqrt_pi_mul_exp_le_stirlingSeq {n : ℕ} (hn : n ≠ 0) :
    √π * Real.exp (1 / (12 * (n : ℝ) + 1)) ≤ Stirling.stirlingSeq n := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  have hpos : 0 < Stirling.stirlingSeq (k + 1) := Stirling.stirlingSeq'_pos k
  have hlog := log_sqrt_pi_le_log_stirlingSeq_sub (Nat.succ_ne_zero k)
  rw [le_sub_iff_add_le] at hlog
  have hexp := Real.exp_le_exp.2 hlog
  rwa [Real.exp_add, Real.exp_log (by positivity), Real.exp_log hpos] at hexp

private theorem rpow_add_half_mul_exp_neg_eq {n : ℕ} (hn : 1 ≤ n) (c : ℝ) :
    √(2 * π) * (n : ℝ) ^ ((n : ℝ) + 1 / 2) * Real.exp (-(n : ℝ) + c) =
      √π * Real.exp c * (√(2 * (n : ℝ)) * ((n : ℝ) / Real.exp 1) ^ n) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.2 (Nat.pos_of_ne_zero (by omega))
  have hexpn : Real.exp (n : ℝ) = Real.exp 1 ^ n := by
    simp [← Real.exp_nat_mul]
  rw [Real.rpow_add hn_pos, Real.rpow_natCast, ← Real.sqrt_eq_rpow,
    Real.exp_add, Real.exp_neg, hexpn,
    Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 2), Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 2),
    div_pow, div_eq_mul_inv]
  ring

/-- **Robbins' lower bound for Stirling's formula** (Appendix A.2, line 585): for every integer
$n \ge 1$,
$$\sqrt{2\pi}\, n^{n + 1/2} e^{-n + 1 / (12n + 1)} \le n!.$$ -/
theorem robbins_factorial_lower {n : ℕ} (hn : 1 ≤ n) :
    √(2 * π) * (n : ℝ) ^ ((n : ℝ) + 1 / 2) * Real.exp (-(n : ℝ) + 1 / (12 * (n : ℝ) + 1)) ≤
      (n.factorial : ℝ) := by
  have hn0 : n ≠ 0 := by omega
  have hpos : (0 : ℝ) < √(2 * (n : ℝ)) * ((n : ℝ) / Real.exp 1) ^ n := by positivity
  rw [rpow_add_half_mul_exp_neg_eq hn, ← le_div_iff₀ hpos]
  exact sqrt_pi_mul_exp_le_stirlingSeq hn0

/-- **Robbins' upper bound for Stirling's formula** (Appendix A.2, line 585): for every integer
$n \ge 1$,
$$n! \le \sqrt{2\pi}\, n^{n + 1/2} e^{-n + 1 / (12n)}.$$ -/
theorem robbins_factorial_upper {n : ℕ} (hn : 1 ≤ n) :
    (n.factorial : ℝ) ≤
      √(2 * π) * (n : ℝ) ^ ((n : ℝ) + 1 / 2) * Real.exp (-(n : ℝ) + 1 / (12 * (n : ℝ))) := by
  have hn0 : n ≠ 0 := by omega
  have hpos : (0 : ℝ) < √(2 * (n : ℝ)) * ((n : ℝ) / Real.exp 1) ^ n := by positivity
  rw [rpow_add_half_mul_exp_neg_eq hn, ← div_le_iff₀ hpos]
  exact stirlingSeq_le_sqrt_pi_mul_exp hn0

end RobbinsBounds

/-! ### Part 4: Robbins exponent inequality, binomial mode bound, and Proposition 1 -/

section BinomialModeBound

/-- Algebraic factorization expressing the binomial mass at the empirical frequency $m / N$ in
terms of `Stirling.stirlingSeq` at $N$, $m$, and $N - m$ (Appendix A.2, lines 586–601). -/
theorem choose_mul_div_pow_eq_stirlingSeq {N m : ℕ} (hm : 1 ≤ m) (hmN : m < N) :
    (N.choose m : ℝ) * ((m : ℝ) / (N : ℝ)) ^ m * (((N - m : ℕ) : ℝ) / (N : ℝ)) ^ (N - m) =
      Stirling.stirlingSeq N / (Stirling.stirlingSeq m * Stirling.stirlingSeq (N - m)) *
        (1 / √2 * √((N : ℝ) / ((m : ℝ) * ((N - m : ℕ) : ℝ)))) := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.2 (by omega)
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.2 (by omega)
  have hd_pos : (0 : ℝ) < ((N - m : ℕ) : ℝ) := Nat.cast_pos.2 (Nat.sub_pos_of_lt hmN)
  have hm_fac : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero m)
  have hd_fac : ((N - m).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero (N - m))
  have hchoose : (N.choose m : ℝ) =
      (N.factorial : ℝ) / ((m.factorial : ℝ) * ((N - m).factorial : ℝ)) := by
    rw [eq_div_iff (mul_ne_zero hm_fac hd_fac), ← mul_assoc]
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hmN.le
  have hadd : m + (N - m) = N := Nat.add_sub_of_le hmN.le
  have hexp : Real.exp 1 ^ N = Real.exp 1 ^ m * Real.exp 1 ^ (N - m) := by
    rw [← pow_add, hadd]
  have hN_pow : (N : ℝ) ^ N = (N : ℝ) ^ m * (N : ℝ) ^ (N - m) := by
    rw [← pow_add, hadd]
  have hsqrt : √(2 * (N : ℝ)) / (√(2 * (m : ℝ)) * √(2 * ((N - m : ℕ) : ℝ))) =
      1 / √2 * √((N : ℝ) / ((m : ℝ) * ((N - m : ℕ) : ℝ))) := by
    rw [Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 2),
      Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 2),
      Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 2),
      Real.sqrt_div hN_pos.le, Real.sqrt_mul hm_pos.le]
    have h2 : (√2 : ℝ) ≠ 0 := by positivity
    field_simp [h2]
  rw [hchoose, ← hsqrt]
  simp only [Stirling.stirlingSeq, div_pow]
  rw [hexp, hN_pow]
  field_simp

/-- Robbins' exponential bound on the binomial mass at $m / N$ prior to dropping the negative
exponential factor (Appendix A.2, lines 599–601). -/
theorem choose_mul_div_pow_le_robbins_exp {N m : ℕ} (hm : 1 ≤ m) (hmN : m < N) :
    (N.choose m : ℝ) * ((m : ℝ) / (N : ℝ)) ^ m * (((N - m : ℕ) : ℝ) / (N : ℝ)) ^ (N - m) ≤
      1 / √(2 * π) * √((N : ℝ) / ((m : ℝ) * ((N - m : ℕ) : ℝ))) *
        Real.exp (1 / (12 * (N : ℝ)) - 1 / (12 * (m : ℝ) + 1) -
          1 / (12 * ((N - m : ℕ) : ℝ) + 1)) := by
  have hN0 : N ≠ 0 := by omega
  have hm0 : m ≠ 0 := by omega
  have hd0 : N - m ≠ 0 := Nat.sub_ne_zero_of_lt hmN
  have hup := stirlingSeq_le_sqrt_pi_mul_exp hN0
  have hlow_m := sqrt_pi_mul_exp_le_stirlingSeq hm0
  have hlow_d := sqrt_pi_mul_exp_le_stirlingSeq hd0
  have hm_pos : 0 < Stirling.stirlingSeq m :=
    (by positivity : (0 : ℝ) < √π * Real.exp (1 / (12 * (m : ℝ) + 1))).trans_le hlow_m
  have hratio : Stirling.stirlingSeq N / (Stirling.stirlingSeq m * Stirling.stirlingSeq (N - m)) ≤
      (√π * Real.exp (1 / (12 * (N : ℝ)))) /
        ((√π * Real.exp (1 / (12 * (m : ℝ) + 1))) *
          (√π * Real.exp (1 / (12 * ((N - m : ℕ) : ℝ) + 1)))) := by
    refine div_le_div₀ (by positivity) hup (by positivity) ?_
    exact mul_le_mul hlow_m hlow_d (by positivity) hm_pos.le
  have hsimp : (√π * Real.exp (1 / (12 * (N : ℝ)))) /
      ((√π * Real.exp (1 / (12 * (m : ℝ) + 1))) *
        (√π * Real.exp (1 / (12 * ((N - m : ℕ) : ℝ) + 1)))) *
      (1 / √2 * √((N : ℝ) / ((m : ℝ) * ((N - m : ℕ) : ℝ)))) =
      1 / √(2 * π) * √((N : ℝ) / ((m : ℝ) * ((N - m : ℕ) : ℝ))) *
        Real.exp (1 / (12 * (N : ℝ)) - 1 / (12 * (m : ℝ) + 1) -
          1 / (12 * ((N - m : ℕ) : ℝ) + 1)) := by
    rw [sub_sub, Real.exp_sub, Real.exp_add, Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 2)]
    have hpi : (√π : ℝ) ≠ 0 := by positivity
    field_simp [hpi]
  rw [choose_mul_div_pow_eq_stirlingSeq hm hmN, ← hsimp]
  exact mul_le_mul_of_nonneg_right hratio (by positivity)

/-- Strict negativity of the Robbins exponent (Appendix A.2, lines 602–605): for $1 \le m < N$,
$$\frac{1}{12N} - \frac{1}{12m + 1} - \frac{1}{12(N - m) + 1} < 0.$$ -/
theorem robbins_exponent_neg {N m : ℕ} (hm : 1 ≤ m) (hmN : m < N) :
    1 / (12 * (N : ℝ)) - 1 / (12 * (m : ℝ) + 1) - 1 / (12 * ((N - m : ℕ) : ℝ) + 1) < 0 := by
  set a : ℝ := (m : ℝ)
  set b : ℝ := ((N - m : ℕ) : ℝ)
  have ha : (1 : ℝ) ≤ a := Nat.one_le_cast.2 hm
  have hb : (1 : ℝ) ≤ b := Nat.one_le_cast.2 (Nat.sub_pos_of_lt hmN)
  have hN : (N : ℝ) = a + b := by
    dsimp only [a, b]
    rw [← Nat.cast_add, Nat.add_sub_of_le hmN.le]
  rw [hN]
  have h1 : 2 / (6 * (a + b) + 1) ≤ 1 / (12 * a + 1) + 1 / (12 * b + 1) := by
    have hdiff : 1 / (12 * a + 1) + 1 / (12 * b + 1) - 2 / (6 * (a + b) + 1) =
        72 * (a - b) ^ 2 / ((12 * a + 1) * (12 * b + 1) * (6 * (a + b) + 1)) := by
      field_simp
      ring
    have hnonneg : 0 ≤ 72 * (a - b) ^ 2 /
        ((12 * a + 1) * (12 * b + 1) * (6 * (a + b) + 1)) := by positivity
    linarith
  have h2 : 1 / (12 * (a + b)) < 2 / (6 * (a + b) + 1) := by
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    linarith
  linarith

/-- Upper bound on the binomial mass at the mode $q^\star = (k + 1) / (B + 1)$ (Appendix A.2,
line 606): for $k < B$, with $N = B + 1$ and $m = k + 1$,
$$b(k; B, q^\star) = b(m; N, q^\star) \le
  \frac{1}{\sqrt{2\pi (B + 1) q^\star (1 - q^\star)}}.$$ -/
theorem binomial_mode_pmf_le {B k : ℕ} (hk : k < B) :
    Bin(B, modeProbUnitInterval B k hk.le).real {k} ≤
      1 / √(2 * π * ((B + 1 : ℕ) : ℝ) * modeProb B k * (1 - modeProb B k)) := by
  have hm : 1 ≤ k + 1 := Nat.succ_le_succ (Nat.zero_le k)
  have hmN : k + 1 < B + 1 := Nat.add_lt_add_right hk 1
  rw [binomial_real_singleton_at_mode_eq hk.le, binomial_real_singleton, coe_modeProbUnitInterval]
  have h1q : 1 - modeProb B k = (((B + 1) - (k + 1) : ℕ) : ℝ) / ((B + 1 : ℕ) : ℝ) := by
    rw [Nat.succ_sub_succ]
    exact one_sub_modeProb hk.le
  rw [h1q, modeProb_def]
  have hrobbins := choose_mul_div_pow_le_robbins_exp hm hmN
  have hexp_le : Real.exp (1 / (12 * ((B + 1 : ℕ) : ℝ)) - 1 / (12 * ((k + 1 : ℕ) : ℝ) + 1) -
      1 / (12 * (((B + 1) - (k + 1) : ℕ) : ℝ) + 1)) ≤ 1 :=
    Real.exp_le_one_iff.2 (robbins_exponent_neg hm hmN).le
  have hdrop : 1 / √(2 * π) *
      √(((B + 1 : ℕ) : ℝ) / (((k + 1 : ℕ) : ℝ) * (((B + 1) - (k + 1) : ℕ) : ℝ))) *
      Real.exp (1 / (12 * ((B + 1 : ℕ) : ℝ)) - 1 / (12 * ((k + 1 : ℕ) : ℝ) + 1) -
        1 / (12 * (((B + 1) - (k + 1) : ℕ) : ℝ) + 1)) ≤
      1 / √(2 * π) *
        √(((B + 1 : ℕ) : ℝ) / (((k + 1 : ℕ) : ℝ) * (((B + 1) - (k + 1) : ℕ) : ℝ))) :=
    mul_le_of_le_one_right (by positivity) hexp_le
  refine hrobbins.trans (hdrop.trans_eq ?_)
  have hB1 : (0 : ℝ) < ((B + 1 : ℕ) : ℝ) := by positivity
  have harg : 2 * π * ((B + 1 : ℕ) : ℝ) * (((k + 1 : ℕ) : ℝ) / ((B + 1 : ℕ) : ℝ)) *
      ((((B + 1) - (k + 1) : ℕ) : ℝ) / ((B + 1 : ℕ) : ℝ)) =
      (2 * π) * ((((k + 1 : ℕ) : ℝ) * (((B + 1) - (k + 1) : ℕ) : ℝ)) /
        ((B + 1 : ℕ) : ℝ)) := by
    field_simp [hB1.ne']
  rw [harg, Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 2 * π),
    ← inv_div (((B + 1 : ℕ) : ℝ)), Real.sqrt_inv]
  field_simp

/-- Mode product bound (Appendix A.2, lines 607–609): for $k < B$ and
$q^\star = (k + 1) / (B + 1)$,
$$q^\star \, b(k; B, q^\star) \le
  \frac{1}{\sqrt{2\pi (B + 1)}} \sqrt{\frac{q^\star}{1 - q^\star}}.$$ -/
theorem modeProb_mul_binomial_real_singleton_le {B k : ℕ} (hk : k < B) :
    modeProb B k * Bin(B, modeProbUnitInterval B k hk.le).real {k} ≤
      1 / √(2 * π * ((B + 1 : ℕ) : ℝ)) * √(modeProb B k / (1 - modeProb B k)) := by
  have hpmf := mul_le_mul_of_nonneg_left (binomial_mode_pmf_le hk) (modeProb_pos B k).le
  refine hpmf.trans_eq ?_
  have hq : 0 < modeProb B k := modeProb_pos B k
  have h2piB : (0 : ℝ) < 2 * π * ((B + 1 : ℕ) : ℝ) := by positivity
  have h1 : modeProb B k *
      (1 / √(2 * π * ((B + 1 : ℕ) : ℝ) * modeProb B k * (1 - modeProb B k))) =
      1 / √(2 * π * ((B + 1 : ℕ) : ℝ)) *
        (modeProb B k / (√(modeProb B k) * √(1 - modeProb B k))) := by
    rw [Real.sqrt_mul (mul_nonneg h2piB.le hq.le), Real.sqrt_mul h2piB.le]
    ring
  have h2 : modeProb B k / (√(modeProb B k) * √(1 - modeProb B k)) =
      √(modeProb B k / (1 - modeProb B k)) := by
    rw [Real.sqrt_div hq.le, ← mul_div_mul_left (√(modeProb B k)) _ (Real.sqrt_ne_zero'.2 hq),
      Real.mul_self_sqrt hq.le]
  rw [h1, h2]

/-- Pointwise bound on $q\,\mathrm{Bin}(B, q)(\{k\})$ for any $q \in [0, 1]$ and $k < B$:
$$q\,\mathrm{Bin}(B, q)(\{k\}) \le
  \frac{1}{\sqrt{2\pi (B + 1)}} \sqrt{\frac{q^\star}{1 - q^\star}}.$$ -/
theorem mul_binomial_real_singleton_le {B k : ℕ} (hk : k < B) (q : unitInterval) :
    (q : ℝ) * Bin(B, q).real {k} ≤
      1 / √(2 * π * ((B + 1 : ℕ) : ℝ)) * √(modeProb B k / (1 - modeProb B k)) :=
  (mul_binomial_real_singleton_le_at_mode hk.le q).trans
    (modeProb_mul_binomial_real_singleton_le hk)

/-- When $\alpha < 1$ and $0 \le k_B$, the natural threshold $k = k_B.\mathrm{toNat}$ satisfies
$k < B$ and $\mathrm{modeProb}\, B\, k \le \alpha$. -/
theorem criticalCount_toNat_lt_and_modeProb_le {α : ℝ} {B : ℕ} (hα1 : α < 1)
    (hk0 : 0 ≤ criticalCount α B) :
    (criticalCount α B).toNat < B ∧ modeProb B (criticalCount α B).toNat ≤ α := by
  have hB1 : (0 : ℝ) < ((B + 1 : ℕ) : ℝ) := by positivity
  have htoNat : (((criticalCount α B).toNat : ℤ) : ℝ) = (criticalCount α B : ℝ) := by
    rw [Int.toNat_of_nonneg hk0]
  have hle_alpha : (((criticalCount α B).toNat + 1 : ℕ) : ℝ) ≤ ((B + 1 : ℕ) : ℝ) * α := by
    have hfl : (criticalCount α B : ℝ) + 1 ≤ ((B + 1 : ℕ) : ℝ) * α := by
      rw [criticalCount_def, Int.cast_sub, Int.cast_one, sub_add_cancel]
      exact Int.floor_le (((B + 1 : ℕ) : ℝ) * α)
    rwa [Nat.cast_add, Nat.cast_one, ← Int.cast_natCast, htoNat]
  have hmode : modeProb B (criticalCount α B).toNat ≤ α := by
    rw [modeProb_def, div_le_iff₀ hB1, mul_comm]
    exact hle_alpha
  have hlt_B1 : (((criticalCount α B).toNat + 1 : ℕ) : ℝ) < ((B + 1 : ℕ) : ℝ) :=
    hle_alpha.trans_lt (mul_lt_of_lt_one_right hB1 hα1)
  have hlt_nat : (criticalCount α B).toNat + 1 < B + 1 := Nat.cast_lt.1 hlt_B1
  exact ⟨Nat.lt_of_add_lt_add_right hlt_nat, hmode⟩

variable (G : Type*) [Group G] [Finite G] [MeasurableSpace G] [MeasurableSingletonClass G]
  {𝒳 : Type*} [MulAction G 𝒳]

/-- **Conditional power-decrease bound on a plateau** (Appendix A.2): for $\alpha \in [0, 1)$,
whenever $k_{B+1} = k_B$, every dataset $\mathcal{X}$ satisfies
$$\phi_B(\mathcal{X}) - \phi_{B+1}(\mathcal{X}) \le
  \frac{1}{\sqrt{2\pi (B + 1)}} \sqrt{\frac{\alpha}{1 - \alpha}}.$$ -/
theorem condPower_sub_succ_le (T : 𝒳 → ℝ) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) {B : ℕ}
    (hk : criticalCount α (B + 1) = criticalCount α B) (x : 𝒳) :
    condPower G T α B x - condPower G T α (B + 1) x ≤
      1 / √(2 * π * ((B + 1 : ℕ) : ℝ)) * √(α / (1 - α)) := by
  cases nonempty_fintype G
  have h1α : 0 < 1 - α := sub_pos.2 hα1
  have hα_div : 0 ≤ α / (1 - α) := div_nonneg hα0 h1α.le
  rcases lt_or_ge (criticalCount α B) 0 with hk0 | hk0
  · rw [condPower_sub_succ_of_plateau_neg G T hk hk0 x]
    exact mul_nonneg (by positivity) (Real.sqrt_nonneg (α / (1 - α)))
  · rw [condPower_sub_succ_of_plateau_toNat G T hk hk0 x]
    obtain ⟨hk_lt, hmode_le⟩ := criticalCount_toNat_lt_and_modeProb_le hα1 hk0
    refine (mul_binomial_real_singleton_le hk_lt (exceedanceProb G T x)).trans ?_
    refine mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) (by positivity)
    have h1q : 0 < 1 - modeProb B (criticalCount α B).toNat := one_sub_modeProb_pos hk_lt
    rw [div_le_div_iff₀ h1q h1α]
    linarith [hα_div]

/-- **Proposition 1 (`\label{prop:decrease_size_uncond}`)**: distribution-free $O(B^{-1/2})$ upper
bound on the unconditional power decrease on any critical-count plateau $k_{B+1} = k_B$:
$$\mathrm{Pow}(B) - \mathrm{Pow}(B + 1) \le
  \frac{1}{\sqrt{2\pi (B + 1)}} \sqrt{\frac{\alpha}{1 - \alpha}}.$$ -/
theorem uncondPower_sub_succ_le [MeasurableSpace 𝒳] [MeasurableConstSMul G 𝒳]
    (P : Measure 𝒳) [IsProbabilityMeasure P] {T : 𝒳 → ℝ} (hT : Measurable T)
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) {B : ℕ}
    (hk : criticalCount α (B + 1) = criticalCount α B) :
    uncondPower G P T α B - uncondPower G P T α (B + 1) ≤
      1 / √(2 * π * ((B + 1 : ℕ) : ℝ)) * √(α / (1 - α)) := by
  let c : ℝ := 1 / √(2 * π * ((B + 1 : ℕ) : ℝ)) * √(α / (1 - α))
  rw [uncondPower_def, uncondPower_def,
    ← integral_sub (integrable_condPower G P hT α B) (integrable_condPower G P hT α (B + 1))]
  have hle := integral_mono_ae
    ((integrable_condPower G P hT α B).sub (integrable_condPower G P hT α (B + 1)))
    (integrable_const c)
    (Filter.Eventually.of_forall fun x ↦ condPower_sub_succ_le G T hα0 hα1 hk x)
  simpa [c] using hle

end BinomialModeBound

end Papers.arxiv_2605_03886
