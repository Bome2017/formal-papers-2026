module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas Wright, "$(a,a)$-Carmichael numbers
   and greatest common divisors of $p-a$", arXiv:2607.02738 (v2),
   https://arxiv.org/abs/2607.02738. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Nat.PrimeFin
public import Mathlib.Data.Nat.Squarefree
public import Mathlib.NumberTheory.ArithmeticFunction.Carmichael
public import Mathlib.NumberTheory.Divisors
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Topology.Defs.Filter
public import Papers.arxiv_2607_02738.Defs

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Nat.Totient
import Mathlib.NumberTheory.Chebyshev
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.NumberTheory.ArithmeticDirichletSeries.Counting
import TauCeti.NumberTheory.ArithmeticDirichletSeries.Prime.PrimeIdealTheorem
import TauCeti.NumberTheory.NumberField.Ideal.IntegersRat

/-!
# Smooth Shifted-Prime Moduli and Carmichael Lambda Bounds

This module formalizes the construction of the coprime smooth-shifted-prime moduli $L_1$ and $L_2$
and establishes quantitative bounds on their prime factors $q \in \mathcal{Q}_i$, the moduli $L_i$,
$\log L_i$, and the Carmichael function $\lambda(L_1 L_2)$ under standard Lean axioms.

1. **Dyadic prime products and smooth shifted-prime sets**: defines the dyadic prime band
   `dyadicPrimes z` ($\{r \text{ prime} : z/2 \le r \le z\}$), its product `dyadicPrimeProd z`
   ($J$), the fixed-omega divisor family `smoothDivisors z`
   ($\{g \mid J : \omega(g) = \lfloor \log z \rfloor\}$), the shifted-prime sets
   `smoothPrimeSet z j` ($\mathcal{R}_j = \{q \text{ prime} : q = g j + 1,\, g \in
   \mathrm{smoothDivisors}(z)\}$), the subset target cardinality `subsetTargetCard z`
   ($\lfloor (z / (16 \log^2 z))^{\log z} \rfloor$), the maximizing shift `chosenShift A z`
   ($j_0 \le (\log z)^{2A}$), the disjoint prime subsets `primeSetQ₁ A z` ($\mathcal{Q}_1$) and
   `primeSetQ₂ A z` ($\mathcal{Q}_2$), and the coprime squarefree odd moduli `modulusL₁ A z`
   ($L_1$) and `modulusL₂ A z` ($L_2$).
2. **Smooth divisor bounds, disjointness, and conditional lower bounds**: proves the divisor size
   estimates $g \le z^{\log z}$ and $(\log g)^A \le (\log z)^{2A}$, pairwise disjointness of
   $\mathcal{R}_j$ for $1 \le j < z/2$, the binomial lower bound $\binom{n}{k} \ge (n/k)^k$,
   unconditional Prime Number Theorem bounds on $|\mathrm{dyadicPrimes}(z)|$ via
   `TauCeti.primeIdealTheorem` at `K = ℚ`, the lower bound
   $|\mathrm{smoothDivisors}(z)| > (z / (15 \log^2 z))^{\log z}$, conditional lower bounds on
   $\sum_j |\mathcal{R}_j|$ and $|\mathcal{R}_{j_0}|$ under `HeathBrownWeakBoundAt A l₀`,
   eventual exactness $|\mathcal{Q}_i| = \mathrm{subsetTargetCard}(z)$, and the two-sided
   asymptotic rewriting of $\lfloor (z / (16 \log^2 z))^{\log z} \rfloor$.
3. **Bounds on $q$, $L_i$, $\log L_i$, and $\lambda(L_1 L_2)$**: proves
   $(z/6)^{\log z} \le q \le 2 z^{\log z} (\log z)^{2A}$ for $q \in \mathcal{Q}_i$, explicit and
   asymptotic upper bounds on $L_i$ and $\log L_i \le z^{(3/2)\log z}$, exact divisibility
   $\lambda(L_1 L_2) \mid J j_0$, and the eventual upper bound $\lambda(L_1 L_2) \le e^{(4/5)z}$.

## Main declarations

- `Papers.arxiv_2607_02738.dyadicPrimes`, `Papers.arxiv_2607_02738.dyadicPrimeProd`,
  `Papers.arxiv_2607_02738.smoothDivisors`, `Papers.arxiv_2607_02738.smoothPrimeSet`:
  dyadic prime band, product $J$, fixed-omega divisors of $J$, and shifted-prime sets
  $\mathcal{R}_j$.
- `Papers.arxiv_2607_02738.subsetTargetCard`, `Papers.arxiv_2607_02738.chosenShift`,
  `Papers.arxiv_2607_02738.primeSetQ₁`, `Papers.arxiv_2607_02738.primeSetQ₂`,
  `Papers.arxiv_2607_02738.modulusL₁`, `Papers.arxiv_2607_02738.modulusL₂`:
  target cardinality, optimal shift $j_0$, disjoint prime subsets $\mathcal{Q}_1, \mathcal{Q}_2$,
  and coprime squarefree moduli $L_1, L_2$.
- `Papers.arxiv_2607_02738.pairwiseDisjoint_smoothPrimeSet`,
  `Papers.arxiv_2607_02738.card_smoothDivisors_le_sum_card_smoothPrimeSet`,
  `Papers.arxiv_2607_02738.rpow_div_le_choose`,
  `Papers.arxiv_2607_02738.eventually_card_dyadicPrimes_ge`,
  `Papers.arxiv_2607_02738.eventually_card_dyadicPrimes_le`,
  `Papers.arxiv_2607_02738.eventually_card_smoothDivisors_gt`,
  `Papers.arxiv_2607_02738.eventually_card_smoothPrimeSet_chosenShift_ge`,
  `Papers.arxiv_2607_02738.eventually_card_primeSetQ_eq`,
  `Papers.arxiv_2607_02738.eventually_subsetTargetCard_bounds`:
  combinatorial, Prime Number Theorem, and conditional Heath-Brown cardinality bounds.
- `Papers.arxiv_2607_02738.qbound_of_mem_smoothPrimeSet`,
  `Papers.arxiv_2607_02738.qbound_primeSetQ₁`, `Papers.arxiv_2607_02738.qbound_primeSetQ₂`,
  `Papers.arxiv_2607_02738.modulusL₁_le_exp`, `Papers.arxiv_2607_02738.modulusL₂_le_exp`,
  `Papers.arxiv_2607_02738.modulusL_le_exp_asymptotic`,
  `Papers.arxiv_2607_02738.eventually_log_modulusL_le`,
  `Papers.arxiv_2607_02738.carmichael_modulusL_mul_dvd`,
  `Papers.arxiv_2607_02738.eventually_carmichael_modulusL_mul_le`:
  factor, modulus, logarithmic, and Carmichael lambda estimates.

## Source correspondence

`aa_carm_with_fixed_GCD_7_final_copy.tex` (`arXiv:2607.02738v2`):
- Section 3 (*"Constructing $L_i$"*, lines 259--296):
  - Line 264 ($J$): `dyadicPrimes`, `dyadicPrimeProd`.
  - Line 269 ($\mathcal{R}_j$ and $\{g \mid J : \omega(g) = \lfloor \log z \rfloor\}$):
    `smoothDivisors`, `card_smoothDivisors`, `smoothPrimeSet`.
  - Lines 271--275, eq. `(\ref{gbound})`: `le_rpow_log_of_mem_smoothDivisors`,
    `rpow_log_le_of_mem_smoothDivisors`.
  - Lines 277--278: `coprime_of_lt_half_of_mem_smoothDivisors`, `pairwiseDisjoint_smoothPrimeSet`,
    `card_smoothDivisors_le_sum_card_smoothPrimeSet`.
  - Lines 281--293, eq. `(\ref{combid})`: `rpow_div_le_choose`,
    `eventually_card_dyadicPrimes_ge`, `eventually_card_smoothDivisors_gt`, `chosenShift`,
    `eventually_card_smoothPrimeSet_chosenShift_ge`, `subsetTargetCard`, `primeSetQ₁`,
    `primeSetQ₂`, `eventually_card_primeSetQ_eq`, `modulusL₁`, `modulusL₁_def`, `modulusL₂`,
    `modulusL₂_def`.
  - Lines 295--296, eq. `(\ref{zeqn})`: `subsetTargetCard_le`,
    `eventually_subsetTargetCard_bounds`.
- Section 4 (*"The Sizes of $q$, $L_i$ and $\lambda(L_i)$"*, lines 297--334):
  - Lemma 1 (`\label{qbound}`, lines 299--310): `qbound_of_mem_smoothPrimeSet`,
    `qbound_primeSetQ₁`, `qbound_primeSetQ₂`, `rpow_div_six_le_of_prime_dvd_modulusL_mul`.
  - Lemma 2 (`\label{Lbound}`, lines 312--322) and eq. `(\ref{logL})` (line 324):
    `log_modulusL₁_le`, `log_modulusL₂_le`, `modulusL₁_le_exp`, `modulusL₂_le_exp`,
    `modulusL_le_exp_of_pos`, `modulusL_le_exp_asymptotic`, `eventually_log_modulusL_le`.
  - Lemma 3 (`\label{lambdaL}`, lines 327--334) and line 332 dyadic prime upper bound:
    `eventually_card_dyadicPrimes_le`, `carmichael_modulusL_mul_dvd`,
    `eventually_carmichael_modulusL_mul_le`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2607_02738

/-! ### 1. Internal Helpers on Prime Products and Asymptotic Growth -/

private lemma prod_primes_pos {s : Finset ℕ} (hs : ∀ p ∈ s, p.Prime) : 0 < ∏ p ∈ s, p :=
  Finset.prod_pos fun p hp ↦ (hs p hp).pos

private lemma squarefree_prod_primes {s : Finset ℕ} (hs : ∀ p ∈ s, p.Prime) :
    Squarefree (∏ p ∈ s, p) :=
  Finset.squarefree_prod_of_pairwise_isCoprime
    (fun _ hp _ hq hpq ↦ Nat.coprime_iff_isRelPrime.mp <|
      (Nat.coprime_primes (hs _ hp) (hs _ hq)).mpr hpq)
    fun _ hp ↦ (hs _ hp).prime.squarefree

private lemma one_lt_log_of_three_le {z : ℕ} (hz : 3 ≤ z) : 1 < Real.log (z : ℝ) := by
  rw [Real.lt_log_iff_exp_lt (by positivity)]
  exact Real.exp_one_lt_three.trans_le (by exact_mod_cast hz)

private lemma log_two_lt_one : Real.log 2 < 1 := by
  rw [Real.log_lt_iff_lt_exp two_pos]
  linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)]

private lemma inv_three_rpow_log_lt_inv {z : ℕ} (hz : 3 ≤ z) :
    (1 / 3 : ℝ) ^ (Real.log (z : ℝ)) < ((z : ℝ))⁻¹ := by
  have hz_pos : (0 : ℝ) < (z : ℝ) := by positivity
  have hlog_pos : 0 < Real.log (z : ℝ) := zero_lt_one.trans (one_lt_log_of_three_le hz)
  have hlog3 : 1 < Real.log 3 := by simpa using one_lt_log_of_three_le le_rfl
  have hlt : (z : ℝ) < (3 : ℝ) ^ (Real.log (z : ℝ)) := by
    conv_lhs => rw [← Real.exp_log hz_pos]
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 3)]
    exact Real.exp_lt_exp.mpr (by nlinarith)
  have hinv : ((3 : ℝ) ^ (Real.log (z : ℝ)))⁻¹ < ((z : ℝ))⁻¹ := inv_strictAnti₀ hz_pos hlt
  rwa [← Real.inv_rpow (by norm_num : (0 : ℝ) ≤ 3), ← one_div] at hinv

private lemma one_le_floor_log_of_three_le {z : ℕ} (hz : 3 ≤ z) : 1 ≤ ⌊Real.log (z : ℝ)⌋₊ :=
  Nat.floor_pos.mpr (one_lt_log_of_three_le hz).le

private lemma tendsto_rpow_div_log_rpow_atTop {b : ℝ} (hb : 0 < b) (s : ℝ) :
    Filter.Tendsto (fun x : ℝ ↦ x ^ b / (Real.log x) ^ s) Filter.atTop Filter.atTop := by
  refine ((tendsto_exp_mul_div_rpow_atTop s b hb).comp Real.tendsto_log_atTop).congr' ?_
  filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with x hx
  simp only [Function.comp_apply, Real.rpow_def_of_pos hx, mul_comm b (Real.log x)]

private lemma tendsto_log_rpow_div_self_nat (s : ℝ) :
    Filter.Tendsto (fun z : ℕ ↦ (Real.log (z : ℝ)) ^ s / (z : ℝ)) Filter.atTop (nhds 0) := by
  have h := ((tendsto_rpow_div_log_rpow_atTop one_pos s).inv_tendsto_atTop).comp
    tendsto_natCast_atTop_atTop
  refine h.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with z _
  simp only [Function.comp_apply, Pi.inv_apply, inv_div, Real.rpow_one]

private lemma tendsto_self_div_log_sq_nat :
    Filter.Tendsto (fun z : ℕ ↦ (z : ℝ) / (Real.log (z : ℝ)) ^ 2) Filter.atTop Filter.atTop := by
  have h := (tendsto_rpow_div_log_rpow_atTop one_pos 2).comp tendsto_natCast_atTop_atTop
  refine h.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with z _
  simp only [Function.comp_apply, Real.rpow_one, Real.rpow_two]

private lemma primeTheta_rat_univ_eq_chebyshev_theta (x : ℝ) :
    TauCeti.primeTheta ℚ Set.univ x = Chebyshev.theta x := by
  by_cases hx : x < 2
  · rw [TauCeti.primeTheta_eq_zero_of_lt_two Set.univ hx, Chebyshev.theta_eq_zero_of_lt_two hx]
  · have hx0 : 0 ≤ x := by linarith [not_lt.mp hx]
    rw [TauCeti.primeTheta_apply, Chebyshev.theta_eq_sum_primesLE]
    refine Finset.sum_bij (fun v _ ↦ Ideal.absNorm v.asIdeal) ?_ ?_ ?_ ?_
    · intro v hv
      rw [TauCeti.mem_normLE _] at hv
      rw [Nat.mem_primesLE]
      refine ⟨(Nat.le_floor_iff hx0).mpr hv, ?_⟩
      rw [Rat.HeightOneSpectrum.absNorm_asIdeal]
      exact Rat.HeightOneSpectrum.prime_natGenerator v
    · intro v₁ _ v₂ _ h
      exact Rat.HeightOneSpectrum.absNorm_asIdeal_injective h
    · intro p hp
      rw [Nat.mem_primesLE] at hp
      obtain ⟨v, hv⟩ := Rat.HeightOneSpectrum.exists_absNorm_eq hp.2
      refine ⟨v, ?_, hv⟩
      rw [TauCeti.mem_normLE _, hv]
      exact (Nat.le_floor_iff hx0).mp hp.1
    · intro v _
      simp only [Set.indicator_univ]

private lemma tendsto_theta_div_self_atTop :
    Filter.Tendsto (fun x : ℝ ↦ Chebyshev.theta x / x) Filter.atTop (nhds 1) := by
  have hpi : Filter.Tendsto (fun x : ℝ ↦ TauCeti.primeTheta ℚ Set.univ x / x)
      Filter.atTop (nhds 1) :=
    (Asymptotics.isEquivalent_iff_tendsto_one (Filter.eventually_ne_atTop (0 : ℝ))).mp
      (TauCeti.primeIdealTheorem (K := ℚ)).2.1
  exact hpi.congr fun x ↦ by rw [primeTheta_rat_univ_eq_chebyshev_theta x]

/-! ### 2. Dyadic Primes, Smooth Divisors, Shifted-Prime Sets, and Moduli $L_1, L_2$ -/

/-- The dyadic prime band $\{r \text{ prime} : z / 2 \le r \le z\}$. -/
noncomputable def dyadicPrimes (z : ℕ) : Finset ℕ :=
  (Finset.Icc 1 z).filter fun r ↦ r.Prime ∧ (z : ℝ) / 2 ≤ (r : ℝ)

/-- Definitional equality for `dyadicPrimes`. -/
theorem dyadicPrimes_def (z : ℕ) :
    dyadicPrimes z =
      (Finset.Icc 1 z).filter (fun r : ℕ ↦ r.Prime ∧ (z : ℝ) / 2 ≤ (r : ℝ)) := by rfl

/-- Membership characterization for `dyadicPrimes`. -/
@[simp, grind =]
theorem mem_dyadicPrimes_iff {z r : ℕ} :
    r ∈ dyadicPrimes z ↔ r.Prime ∧ (z : ℝ) / 2 ≤ (r : ℝ) ∧ r ≤ z := by
  simp only [dyadicPrimes, Finset.mem_filter, Finset.mem_Icc]
  exact ⟨fun ⟨⟨_, hrz⟩, hp, hhalf⟩ ↦ ⟨hp, hhalf, hrz⟩,
    fun ⟨hp, hhalf, hrz⟩ ↦ ⟨⟨hp.one_le, hrz⟩, hp, hhalf⟩⟩

/-- Every element of `dyadicPrimes z` is prime. -/
theorem prime_of_mem_dyadicPrimes {z r : ℕ} (hr : r ∈ dyadicPrimes z) : r.Prime :=
  (mem_dyadicPrimes_iff.mp hr).1

/-- Every element of `dyadicPrimes z` is at least `z / 2` over `ℝ`. -/
theorem half_le_of_mem_dyadicPrimes {z r : ℕ} (hr : r ∈ dyadicPrimes z) :
    (z : ℝ) / 2 ≤ (r : ℝ) := (mem_dyadicPrimes_iff.mp hr).2.1

/-- Every element of `dyadicPrimes z` is at most `z`. -/
theorem le_of_mem_dyadicPrimes {z r : ℕ} (hr : r ∈ dyadicPrimes z) : r ≤ z :=
  (mem_dyadicPrimes_iff.mp hr).2.2

/-- The product $J = \prod_{z/2 \le r \le z,\, r\text{ prime}} r$ of all primes in
`dyadicPrimes z`. -/
noncomputable def dyadicPrimeProd (z : ℕ) : ℕ := ∏ r ∈ dyadicPrimes z, r

/-- Definitional equality for `dyadicPrimeProd`. -/
theorem dyadicPrimeProd_def (z : ℕ) : dyadicPrimeProd z = ∏ r ∈ dyadicPrimes z, r := by rfl

/-- `dyadicPrimeProd z` is strictly positive for every `z`. -/
theorem dyadicPrimeProd_pos (z : ℕ) : 0 < dyadicPrimeProd z :=
  prod_primes_pos fun _ hr ↦ prime_of_mem_dyadicPrimes hr

/-- `dyadicPrimeProd z` is squarefree for every `z`. -/
theorem squarefree_dyadicPrimeProd (z : ℕ) : Squarefree (dyadicPrimeProd z) :=
  squarefree_prod_primes fun _ hr ↦ prime_of_mem_dyadicPrimes hr

/-- The prime factors of `dyadicPrimeProd z` are precisely `dyadicPrimes z`. -/
@[simp]
theorem primeFactors_dyadicPrimeProd (z : ℕ) :
    (dyadicPrimeProd z).primeFactors = dyadicPrimes z :=
  Nat.primeFactors_prod fun _ hr ↦ prime_of_mem_dyadicPrimes hr

/-- The set $\{g \mid J : \omega(g) = \lfloor \log z \rfloor\}$ of divisors of `dyadicPrimeProd z`
with exactly `⌊Real.log z⌋₊` distinct prime factors. -/
noncomputable def smoothDivisors (z : ℕ) : Finset ℕ :=
  (dyadicPrimeProd z).divisors.filter fun g ↦ g.primeFactors.card = ⌊Real.log (z : ℝ)⌋₊

/-- Definitional equality for `smoothDivisors`. -/
theorem smoothDivisors_def (z : ℕ) :
    smoothDivisors z =
      (dyadicPrimeProd z).divisors.filter
        (fun g ↦ g.primeFactors.card = ⌊Real.log (z : ℝ)⌋₊) := by rfl

/-- Membership characterization for `smoothDivisors`. -/
@[simp, grind =]
theorem mem_smoothDivisors_iff {z g : ℕ} :
    g ∈ smoothDivisors z ↔
      g ∣ dyadicPrimeProd z ∧ g.primeFactors.card = ⌊Real.log (z : ℝ)⌋₊ := by
  simp [smoothDivisors, Nat.mem_divisors, (dyadicPrimeProd_pos z).ne']

/-- Every `g ∈ smoothDivisors z` is strictly positive. -/
theorem pos_of_mem_smoothDivisors {z g : ℕ} (hg : g ∈ smoothDivisors z) : 0 < g :=
  Nat.pos_of_dvd_of_pos (mem_smoothDivisors_iff.mp hg).1 (dyadicPrimeProd_pos z)

/-- Every `g ∈ smoothDivisors z` is squarefree. -/
theorem squarefree_of_mem_smoothDivisors {z g : ℕ} (hg : g ∈ smoothDivisors z) : Squarefree g :=
  (squarefree_dyadicPrimeProd z).squarefree_of_dvd (mem_smoothDivisors_iff.mp hg).1

/-- Every `g ∈ smoothDivisors z` equals the product of its prime factors. -/
theorem prod_primeFactors_of_mem_smoothDivisors {z g : ℕ} (hg : g ∈ smoothDivisors z) :
    ∏ r ∈ g.primeFactors, r = g :=
  Nat.prod_primeFactors_of_squarefree (squarefree_of_mem_smoothDivisors hg)

/-- The prime factors of any `g ∈ smoothDivisors z` lie in `dyadicPrimes z`. -/
theorem primeFactors_subset_of_mem_smoothDivisors {z g : ℕ} (hg : g ∈ smoothDivisors z) :
    g.primeFactors ⊆ dyadicPrimes z := by
  rw [← primeFactors_dyadicPrimeProd z]
  exact Nat.primeFactors_mono (mem_smoothDivisors_iff.mp hg).1 (dyadicPrimeProd_pos z).ne'

/-- Exact binomial cardinality formula for `smoothDivisors z` via bijection with
`(dyadicPrimes z).powersetCard ⌊Real.log z⌋₊`. -/
theorem card_smoothDivisors (z : ℕ) :
    (smoothDivisors z).card = (dyadicPrimes z).card.choose ⌊Real.log (z : ℝ)⌋₊ := by
  rw [← Finset.card_powersetCard]
  refine Finset.card_bij (fun g _ ↦ g.primeFactors)
    (fun g hg ↦ Finset.mem_powersetCard.mpr
      ⟨primeFactors_subset_of_mem_smoothDivisors hg, (mem_smoothDivisors_iff.mp hg).2⟩)
    (fun g₁ hg₁ g₂ hg₂ hEq ↦ by
      rw [← prod_primeFactors_of_mem_smoothDivisors hg₁,
        ← prod_primeFactors_of_mem_smoothDivisors hg₂, hEq]) ?_
  intro T hT
  rw [Finset.mem_powersetCard] at hT
  have hTp : ∀ r ∈ T, r.Prime := fun r hr ↦ prime_of_mem_dyadicPrimes (hT.1 hr)
  refine ⟨∏ r ∈ T, r, ?_, Nat.primeFactors_prod hTp⟩
  rw [mem_smoothDivisors_iff, dyadicPrimeProd_def, Nat.primeFactors_prod hTp, hT.2]
  exact ⟨Finset.prod_dvd_prod_of_subset _ _ _ hT.1, rfl⟩

/-- The shifted-prime set $\mathcal{R}_j = \{q \text{ prime} : q = g j + 1,\, g \in
\mathrm{smoothDivisors}(z)\}$. -/
noncomputable def smoothPrimeSet (z j : ℕ) : Finset ℕ :=
  ((smoothDivisors z).image fun g ↦ g * j + 1).filter Nat.Prime

/-- Definitional equality for `smoothPrimeSet`. -/
theorem smoothPrimeSet_def (z j : ℕ) :
    smoothPrimeSet z j =
      ((smoothDivisors z).image fun g ↦ g * j + 1).filter Nat.Prime := by rfl

/-- Membership characterization for `smoothPrimeSet`. -/
@[simp, grind =]
theorem mem_smoothPrimeSet_iff {z j q : ℕ} :
    q ∈ smoothPrimeSet z j ↔ q.Prime ∧ ∃ g ∈ smoothDivisors z, q = g * j + 1 := by
  simp only [smoothPrimeSet, Finset.mem_filter, Finset.mem_image]
  exact ⟨fun ⟨⟨g, hg, heq⟩, hq⟩ ↦ ⟨hq, g, hg, heq.symm⟩,
    fun ⟨hq, g, hg, heq⟩ ↦ ⟨⟨g, hg, heq.symm⟩, hq⟩⟩

/-- Every `q ∈ smoothPrimeSet z j` is prime. -/
theorem prime_of_mem_smoothPrimeSet {z j q : ℕ} (hq : q ∈ smoothPrimeSet z j) : q.Prime :=
  (mem_smoothPrimeSet_iff.mp hq).1

/-- For `3 ≤ z` and `1 ≤ j`, every `q ∈ smoothPrimeSet z j` is odd. -/
theorem odd_of_mem_smoothPrimeSet {z j q : ℕ} (hz : 3 ≤ z) (hj : 1 ≤ j)
    (hq : q ∈ smoothPrimeSet z j) : Odd q := by
  obtain ⟨hq_p, g, hg, rfl⟩ := mem_smoothPrimeSet_iff.mp hq
  refine hq_p.odd_of_ne_two ?_
  have hcard : 0 < g.primeFactors.card := by
    rw [(mem_smoothDivisors_iff.mp hg).2]
    exact one_le_floor_log_of_three_le hz
  obtain ⟨r, hr⟩ := Finset.card_pos.mp hcard
  have hg2 : 2 ≤ g := (Nat.prime_of_mem_primeFactors hr).two_le.trans
    (Nat.le_of_dvd (pos_of_mem_smoothDivisors hg) (Nat.dvd_of_mem_primeFactors hr))
  have hgj : 2 ≤ g * j := by nlinarith
  omega

/-- The target subset cardinality $\lfloor (z / (16 \log^2 z))^{\log z} \rfloor$ for
$\mathcal{Q}_1$ and $\mathcal{Q}_2$. -/
noncomputable def subsetTargetCard (z : ℕ) : ℕ :=
  ⌊((z : ℝ) / (16 * (Real.log (z : ℝ)) ^ 2)) ^ (Real.log (z : ℝ))⌋₊

/-- Definitional equality for `subsetTargetCard`. -/
theorem subsetTargetCard_def (z : ℕ) :
    subsetTargetCard z =
      ⌊((z : ℝ) / (16 * (Real.log (z : ℝ)) ^ 2)) ^ (Real.log (z : ℝ))⌋₊ := by rfl

/-- Canonical shift $j_0 \in [1, \lfloor (\log z)^{2A} \rfloor]$ maximizing
$|\mathcal{R}_{j_0}|$, defaulting to `1` when the interval is empty. -/
noncomputable def chosenShift (A : ℝ) (z : ℕ) : ℕ :=
  if h : (Finset.Icc 1 ⌊(Real.log (z : ℝ)) ^ (2 * A)⌋₊).Nonempty then
    ((Finset.Icc 1 ⌊(Real.log (z : ℝ)) ^ (2 * A)⌋₊).exists_max_image
      (fun j ↦ (smoothPrimeSet z j).card) h).choose
  else 1

/-- Definitional equality for `chosenShift`. -/
theorem chosenShift_def (A : ℝ) (z : ℕ) :
    chosenShift A z =
      if h : (Finset.Icc 1 ⌊(Real.log (z : ℝ)) ^ (2 * A)⌋₊).Nonempty then
        ((Finset.Icc 1 ⌊(Real.log (z : ℝ)) ^ (2 * A)⌋₊).exists_max_image
          (fun j ↦ (smoothPrimeSet z j).card) h).choose
      else 1 := by rfl

/-- `chosenShift A z` is always at least `1`. -/
theorem one_le_chosenShift (A : ℝ) (z : ℕ) : 1 ≤ chosenShift A z := by
  rw [chosenShift_def]
  split_ifs with h
  · exact (Finset.mem_Icc.mp
      ((Finset.Icc 1 ⌊(Real.log (z : ℝ)) ^ (2 * A)⌋₊).exists_max_image
        (fun j ↦ (smoothPrimeSet z j).card) h).choose_spec.1).1
  · exact le_rfl

/-- Maximality of `chosenShift A z` on `Finset.Icc 1 ⌊(Real.log z) ^ (2 * A)⌋₊`. -/
theorem card_smoothPrimeSet_le_chosenShift {A : ℝ} {z j : ℕ}
    (hj : j ∈ Finset.Icc 1 ⌊(Real.log (z : ℝ)) ^ (2 * A)⌋₊) :
    (smoothPrimeSet z j).card ≤ (smoothPrimeSet z (chosenShift A z)).card := by
  rw [chosenShift_def]
  split_ifs with h
  · exact ((Finset.Icc 1 ⌊(Real.log (z : ℝ)) ^ (2 * A)⌋₊).exists_max_image
      (fun k ↦ (smoothPrimeSet z k).card) h).choose_spec.2 j hj
  · exact False.elim (h ⟨j, hj⟩)

/-- For `3 ≤ z` and `0 ≤ A`, `chosenShift A z` lies in
`Finset.Icc 1 ⌊(Real.log z) ^ (2 * A)⌋₊`. -/
theorem chosenShift_mem_Icc {A : ℝ} {z : ℕ} (hA : 0 ≤ A) (hz : 3 ≤ z) :
    chosenShift A z ∈ Finset.Icc 1 ⌊(Real.log (z : ℝ)) ^ (2 * A)⌋₊ := by
  have hne : (Finset.Icc 1 ⌊(Real.log (z : ℝ)) ^ (2 * A)⌋₊).Nonempty :=
    Finset.nonempty_Icc.mpr (Nat.floor_pos.mpr
      (Real.one_le_rpow (one_lt_log_of_three_le hz).le (by linarith)))
  rw [chosenShift_def]
  split_ifs
  exact ((Finset.Icc 1 ⌊(Real.log (z : ℝ)) ^ (2 * A)⌋₊).exists_max_image
    (fun k ↦ (smoothPrimeSet z k).card) hne).choose_spec.1

/-- For `3 ≤ z` and `0 ≤ A`, `(chosenShift A z : ℝ) ≤ (Real.log z) ^ (2 * A)`. -/
theorem chosenShift_le_rpow {A : ℝ} {z : ℕ} (hA : 0 ≤ A) (hz : 3 ≤ z) :
    (chosenShift A z : ℝ) ≤ (Real.log (z : ℝ)) ^ (2 * A) :=
  (Nat.cast_le.mpr (Finset.mem_Icc.mp (chosenShift_mem_Icc hA hz)).2).trans
    (Nat.floor_le (Real.rpow_nonneg (zero_lt_one.trans (one_lt_log_of_three_le hz)).le _))

/-- First canonical subset $\mathcal{Q}_1 \subseteq \mathcal{R}_{j_0}$, taking up to
`subsetTargetCard z` smallest elements of `smoothPrimeSet z (chosenShift A z)`. -/
noncomputable def primeSetQ₁ (A : ℝ) (z : ℕ) : Finset ℕ :=
  (((smoothPrimeSet z (chosenShift A z)).sort (· ≤ ·)).take (subsetTargetCard z)).toFinset

/-- Definitional equality for `primeSetQ₁`. -/
theorem primeSetQ₁_def (A : ℝ) (z : ℕ) :
    primeSetQ₁ A z =
      (((smoothPrimeSet z (chosenShift A z)).sort (· ≤ ·)).take (subsetTargetCard z)).toFinset :=
  by rfl

/-- Second canonical subset $\mathcal{Q}_2 \subseteq \mathcal{R}_{j_0}$, taking the next
`subsetTargetCard z` elements of `smoothPrimeSet z (chosenShift A z)`. -/
noncomputable def primeSetQ₂ (A : ℝ) (z : ℕ) : Finset ℕ :=
  ((((smoothPrimeSet z (chosenShift A z)).sort (· ≤ ·)).drop (subsetTargetCard z)).take
    (subsetTargetCard z)).toFinset

/-- Definitional equality for `primeSetQ₂`. -/
theorem primeSetQ₂_def (A : ℝ) (z : ℕ) :
    primeSetQ₂ A z =
      ((((smoothPrimeSet z (chosenShift A z)).sort (· ≤ ·)).drop (subsetTargetCard z)).take
        (subsetTargetCard z)).toFinset := by rfl

/-- `primeSetQ₁ A z` is a subset of `smoothPrimeSet z (chosenShift A z)`. -/
theorem primeSetQ₁_subset (A : ℝ) (z : ℕ) :
    primeSetQ₁ A z ⊆ smoothPrimeSet z (chosenShift A z) := fun _ hq ↦
  (Finset.mem_sort (· ≤ ·)).mp (List.mem_of_mem_take (List.mem_toFinset.mp hq))

/-- `primeSetQ₂ A z` is a subset of `smoothPrimeSet z (chosenShift A z)`. -/
theorem primeSetQ₂_subset (A : ℝ) (z : ℕ) :
    primeSetQ₂ A z ⊆ smoothPrimeSet z (chosenShift A z) := fun _ hq ↦
  (Finset.mem_sort (· ≤ ·)).mp
    (List.mem_of_mem_drop (List.mem_of_mem_take (List.mem_toFinset.mp hq)))

/-- Every element of `primeSetQ₁ A z` is prime. -/
theorem prime_of_mem_primeSetQ₁ {A : ℝ} {z q : ℕ} (hq : q ∈ primeSetQ₁ A z) : q.Prime :=
  prime_of_mem_smoothPrimeSet (primeSetQ₁_subset A z hq)

/-- Every element of `primeSetQ₂ A z` is prime. -/
theorem prime_of_mem_primeSetQ₂ {A : ℝ} {z q : ℕ} (hq : q ∈ primeSetQ₂ A z) : q.Prime :=
  prime_of_mem_smoothPrimeSet (primeSetQ₂_subset A z hq)

/-- `primeSetQ₁ A z` and `primeSetQ₂ A z` are unconditionally disjoint. -/
theorem disjoint_primeSetQ₁_primeSetQ₂ (A : ℝ) (z : ℕ) :
    Disjoint (primeSetQ₁ A z) (primeSetQ₂ A z) := by
  rw [Finset.disjoint_left]
  intro q hq₁ hq₂
  set L := (smoothPrimeSet z (chosenShift A z)).sort (· ≤ ·)
  have hnodup : (L.take (subsetTargetCard z) ++ L.drop (subsetTargetCard z)).Nodup := by
    rw [List.take_append_drop]; exact Finset.sort_nodup _ _
  exact (List.nodup_append.mp hnodup).2.2 q (List.mem_toFinset.mp hq₁)
    q (List.mem_of_mem_take (List.mem_toFinset.mp hq₂)) rfl

/-- `(primeSetQ₁ A z).card` is unconditionally at most `subsetTargetCard z`. -/
theorem card_primeSetQ₁_le (A : ℝ) (z : ℕ) :
    (primeSetQ₁ A z).card ≤ subsetTargetCard z := by
  rw [primeSetQ₁_def, List.toFinset_card_of_nodup ((Finset.sort_nodup _ _).take)]
  exact List.length_take_le _ _

/-- `(primeSetQ₂ A z).card` is unconditionally at most `subsetTargetCard z`. -/
theorem card_primeSetQ₂_le (A : ℝ) (z : ℕ) :
    (primeSetQ₂ A z).card ≤ subsetTargetCard z := by
  rw [primeSetQ₂_def, List.toFinset_card_of_nodup (((Finset.sort_nodup _ _).drop).take)]
  exact List.length_take_le _ _

/-- When `smoothPrimeSet z (chosenShift A z)` has at least `2 * subsetTargetCard z` elements,
`primeSetQ₁ A z` has cardinality exactly `subsetTargetCard z`. -/
theorem card_primeSetQ₁_eq {A : ℝ} {z : ℕ}
    (hcard : 2 * subsetTargetCard z ≤ (smoothPrimeSet z (chosenShift A z)).card) :
    (primeSetQ₁ A z).card = subsetTargetCard z := by
  rw [primeSetQ₁_def, List.toFinset_card_of_nodup ((Finset.sort_nodup _ _).take),
    List.length_take, Finset.length_sort]; omega

/-- When `smoothPrimeSet z (chosenShift A z)` has at least `2 * subsetTargetCard z` elements,
`primeSetQ₂ A z` has cardinality exactly `subsetTargetCard z`. -/
theorem card_primeSetQ₂_eq {A : ℝ} {z : ℕ}
    (hcard : 2 * subsetTargetCard z ≤ (smoothPrimeSet z (chosenShift A z)).card) :
    (primeSetQ₂ A z).card = subsetTargetCard z := by
  rw [primeSetQ₂_def, List.toFinset_card_of_nodup (((Finset.sort_nodup _ _).drop).take),
    List.length_take, List.length_drop, Finset.length_sort]; omega

/-- The first smooth-shifted-prime modulus $L_1 = \prod_{q \in \mathcal{Q}_1} q$. -/
noncomputable def modulusL₁ (A : ℝ) (z : ℕ) : ℕ := ∏ q ∈ primeSetQ₁ A z, q

/-- Definitional equality for `modulusL₁`. -/
theorem modulusL₁_def (A : ℝ) (z : ℕ) : modulusL₁ A z = ∏ q ∈ primeSetQ₁ A z, q := by rfl

/-- The second smooth-shifted-prime modulus $L_2 = \prod_{q \in \mathcal{Q}_2} q$. -/
noncomputable def modulusL₂ (A : ℝ) (z : ℕ) : ℕ := ∏ q ∈ primeSetQ₂ A z, q

/-- Definitional equality for `modulusL₂`. -/
theorem modulusL₂_def (A : ℝ) (z : ℕ) : modulusL₂ A z = ∏ q ∈ primeSetQ₂ A z, q := by rfl

/-- `modulusL₁ A z` is strictly positive. -/
theorem modulusL₁_pos (A : ℝ) (z : ℕ) : 0 < modulusL₁ A z :=
  prod_primes_pos fun _ hq ↦ prime_of_mem_primeSetQ₁ hq

/-- `modulusL₂ A z` is strictly positive. -/
theorem modulusL₂_pos (A : ℝ) (z : ℕ) : 0 < modulusL₂ A z :=
  prod_primes_pos fun _ hq ↦ prime_of_mem_primeSetQ₂ hq

/-- `modulusL₁ A z` is squarefree. -/
theorem squarefree_modulusL₁ (A : ℝ) (z : ℕ) : Squarefree (modulusL₁ A z) :=
  squarefree_prod_primes fun _ hq ↦ prime_of_mem_primeSetQ₁ hq

/-- `modulusL₂ A z` is squarefree. -/
theorem squarefree_modulusL₂ (A : ℝ) (z : ℕ) : Squarefree (modulusL₂ A z) :=
  squarefree_prod_primes fun _ hq ↦ prime_of_mem_primeSetQ₂ hq

/-- The prime factors of `modulusL₁ A z` are precisely `primeSetQ₁ A z`. -/
@[simp]
theorem primeFactors_modulusL₁ (A : ℝ) (z : ℕ) :
    (modulusL₁ A z).primeFactors = primeSetQ₁ A z :=
  Nat.primeFactors_prod fun _ hq ↦ prime_of_mem_primeSetQ₁ hq

/-- The prime factors of `modulusL₂ A z` are precisely `primeSetQ₂ A z`. -/
@[simp]
theorem primeFactors_modulusL₂ (A : ℝ) (z : ℕ) :
    (modulusL₂ A z).primeFactors = primeSetQ₂ A z :=
  Nat.primeFactors_prod fun _ hq ↦ prime_of_mem_primeSetQ₂ hq

/-- `modulusL₁ A z` and `modulusL₂ A z` are coprime for all `A` and `z`. -/
theorem coprime_modulusL₁_modulusL₂ (A : ℝ) (z : ℕ) :
    Nat.Coprime (modulusL₁ A z) (modulusL₂ A z) := by
  refine Nat.Coprime.prod_left fun q₁ hq₁ ↦ Nat.Coprime.prod_right fun q₂ hq₂ ↦ ?_
  refine (Nat.coprime_primes (prime_of_mem_primeSetQ₁ hq₁) (prime_of_mem_primeSetQ₂ hq₂)).mpr ?_
  rintro rfl
  exact Finset.disjoint_left.mp (disjoint_primeSetQ₁_primeSetQ₂ A z) hq₁ hq₂

/-- For `3 ≤ z`, `modulusL₁ A z` is odd. -/
theorem odd_modulusL₁ {A : ℝ} {z : ℕ} (hz : 3 ≤ z) : Odd (modulusL₁ A z) := by
  rw [modulusL₁_def, Nat.odd_iff, Finset.prod_nat_mod]
  suffices h : ∏ x ∈ primeSetQ₁ A z, (x % 2) = 1 by omega
  exact Finset.prod_eq_one fun q hq ↦ Nat.odd_iff.mp
    (odd_of_mem_smoothPrimeSet hz (one_le_chosenShift A z) (primeSetQ₁_subset A z hq))

/-- For `3 ≤ z`, `modulusL₂ A z` is odd. -/
theorem odd_modulusL₂ {A : ℝ} {z : ℕ} (hz : 3 ≤ z) : Odd (modulusL₂ A z) := by
  rw [modulusL₂_def, Nat.odd_iff, Finset.prod_nat_mod]
  suffices h : ∏ x ∈ primeSetQ₂ A z, (x % 2) = 1 by omega
  exact Finset.prod_eq_one fun q hq ↦ Nat.odd_iff.mp
    (odd_of_mem_smoothPrimeSet hz (one_le_chosenShift A z) (primeSetQ₂_subset A z hq))

/-! ### 3. Divisor Bounds, Disjointness, PNT Band Estimates, and Existence Proofs -/

/-- Every `g ∈ smoothDivisors z` satisfies $g \le z^{\log z}$ for `1 ≤ z`. -/
theorem le_rpow_log_of_mem_smoothDivisors {z g : ℕ} (hz : 1 ≤ z) (hg : g ∈ smoothDivisors z) :
    (g : ℝ) ≤ (z : ℝ) ^ (Real.log (z : ℝ)) := by
  have hprod : g ≤ z ^ g.primeFactors.card := by
    calc g = ∏ r ∈ g.primeFactors, r := (prod_primeFactors_of_mem_smoothDivisors hg).symm
      _ ≤ ∏ _r ∈ g.primeFactors, z := by
          gcongr with r hr
          exact le_of_mem_dyadicPrimes (primeFactors_subset_of_mem_smoothDivisors hg hr)
      _ = z ^ g.primeFactors.card := Finset.prod_const z
  rw [(mem_smoothDivisors_iff.mp hg).2] at hprod
  have hz1 : (1 : ℝ) ≤ (z : ℝ) := by exact_mod_cast hz
  calc (g : ℝ) ≤ ((z ^ ⌊Real.log (z : ℝ)⌋₊ : ℕ) : ℝ) := by exact_mod_cast hprod
    _ = (z : ℝ) ^ ((⌊Real.log (z : ℝ)⌋₊ : ℕ) : ℝ) := by rw [Nat.cast_pow, Real.rpow_natCast]
    _ ≤ (z : ℝ) ^ (Real.log (z : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le hz1 (Nat.floor_le (Real.log_nonneg hz1))

/-- Every `g ∈ smoothDivisors z` satisfies $(\log g)^A \le (\log z)^{2A}$ for `0 ≤ A` and
`3 ≤ z`. -/
theorem rpow_log_le_of_mem_smoothDivisors {A : ℝ} {z g : ℕ}
    (hA : 0 ≤ A) (hz : 3 ≤ z) (hg : g ∈ smoothDivisors z) :
    (Real.log (g : ℝ)) ^ A ≤ (Real.log (z : ℝ)) ^ (2 * A) := by
  have hg_pos : 0 < g := pos_of_mem_smoothDivisors hg
  have hg1 : (1 : ℝ) ≤ (g : ℝ) := by exact_mod_cast hg_pos
  have hz_pos : (0 : ℝ) < (z : ℝ) := by positivity
  have hlog_z_nn : 0 ≤ Real.log (z : ℝ) := (zero_lt_one.trans (one_lt_log_of_three_le hz)).le
  have hlog_le : Real.log (g : ℝ) ≤ (Real.log (z : ℝ)) ^ 2 := by
    calc Real.log (g : ℝ)
        ≤ Real.log ((z : ℝ) ^ (Real.log (z : ℝ))) :=
          Real.log_le_log (by positivity) (le_rpow_log_of_mem_smoothDivisors (by omega) hg)
      _ = (Real.log (z : ℝ)) ^ 2 := by rw [Real.log_rpow hz_pos, sq]
  calc (Real.log (g : ℝ)) ^ A
      ≤ ((Real.log (z : ℝ)) ^ 2) ^ A := Real.rpow_le_rpow (Real.log_nonneg hg1) hlog_le hA
    _ = (Real.log (z : ℝ)) ^ (2 * A) := by
        rw [← Real.rpow_natCast (Real.log (z : ℝ)) 2, ← Real.rpow_mul hlog_z_nn]; norm_num

/-- Every `j` with `1 ≤ j` and `2 * j < z` is coprime to every `g ∈ smoothDivisors z`, since
every prime divisor of `g` is at least `z / 2 > j`. -/
theorem coprime_of_lt_half_of_mem_smoothDivisors {z j g : ℕ}
    (hj : 1 ≤ j) (hjz : 2 * j < z) (hg : g ∈ smoothDivisors z) :
    Nat.Coprime j g := by
  rw [Nat.coprime_iff_gcd_eq_one]
  by_contra hne
  obtain ⟨p, hp, hpdvd⟩ := Nat.exists_prime_and_dvd hne
  have hpj : p ≤ j := Nat.le_of_dvd hj (hpdvd.trans (Nat.gcd_dvd_left j g))
  have hpg : p ∈ g.primeFactors := Nat.mem_primeFactors.mpr
    ⟨hp, hpdvd.trans (Nat.gcd_dvd_right j g), (pos_of_mem_smoothDivisors hg).ne'⟩
  have hhalf : (z : ℝ) / 2 ≤ (p : ℝ) :=
    half_le_of_mem_dyadicPrimes (primeFactors_subset_of_mem_smoothDivisors hg hpg)
  have hpj_r : (p : ℝ) ≤ (j : ℝ) := by exact_mod_cast hpj
  have hjz_r : 2 * (j : ℝ) < (z : ℝ) := by exact_mod_cast hjz
  linarith

private lemma eq_of_mul_eq_of_mem_smoothDivisors {z j₁ j₂ g₁ g₂ : ℕ}
    (hj₁ : 1 ≤ j₁) (hj₁z : 2 * j₁ < z) (hj₂ : 1 ≤ j₂) (hj₂z : 2 * j₂ < z)
    (hg₁ : g₁ ∈ smoothDivisors z) (hg₂ : g₂ ∈ smoothDivisors z)
    (heq : g₁ * j₁ = g₂ * j₂) : g₁ = g₂ ∧ j₁ = j₂ := by
  have hdvd₁ : g₂ ∣ g₁ := (coprime_of_lt_half_of_mem_smoothDivisors hj₁ hj₁z hg₂).symm
    |>.dvd_of_dvd_mul_right ⟨j₂, heq⟩
  have hdvd₂ : g₁ ∣ g₂ := (coprime_of_lt_half_of_mem_smoothDivisors hj₂ hj₂z hg₁).symm
    |>.dvd_of_dvd_mul_right ⟨j₁, heq.symm⟩
  have hg_eq : g₁ = g₂ := Nat.dvd_antisymm hdvd₂ hdvd₁
  subst hg_eq
  exact ⟨rfl, Nat.eq_of_mul_eq_mul_left (pos_of_mem_smoothDivisors hg₁) heq⟩

/-- The shifted-prime sets `smoothPrimeSet z j` are pairwise disjoint on
`{j : ℕ | 1 ≤ j ∧ 2 * j < z}`. -/
theorem pairwiseDisjoint_smoothPrimeSet (z : ℕ) :
    Set.PairwiseDisjoint {j : ℕ | 1 ≤ j ∧ 2 * j < z} (smoothPrimeSet z) := by
  intro j₁ hj₁ j₂ hj₂ hne
  rw [Function.onFun, Finset.disjoint_left]
  intro q hq₁ hq₂
  obtain ⟨_, g₁, hg₁, rfl⟩ := mem_smoothPrimeSet_iff.mp hq₁
  obtain ⟨_, g₂, hg₂, hq_eq⟩ := mem_smoothPrimeSet_iff.mp hq₂
  exact hne (eq_of_mul_eq_of_mem_smoothDivisors hj₁.1 hj₁.2 hj₂.1 hj₂.2 hg₁ hg₂ (by omega)).2

/-- Assuming `2 ≤ A` and `HeathBrownWeakBoundAt A l₀`, for all sufficiently large `z`,
every `g ∈ smoothDivisors z` produces a prime in `smoothPrimeSet z j` for some
`1 ≤ j ≤ ⌊(Real.log z) ^ (2 * A)⌋₊`, yielding
`(smoothDivisors z).card ≤ ∑ j, (smoothPrimeSet z j).card`. -/
theorem card_smoothDivisors_le_sum_card_smoothPrimeSet {A : ℝ} {l₀ : ℕ}
    (hA : 2 ≤ A) (hHB : HeathBrownWeakBoundAt A l₀) :
    ∀ᶠ z : ℕ in Filter.atTop,
      (smoothDivisors z).card ≤
        ∑ j ∈ Finset.Icc 1 ⌊(Real.log (z : ℝ)) ^ (2 * A)⌋₊, (smoothPrimeSet z j).card := by
  have hsmall : ∀ᶠ z : ℕ in Filter.atTop, 2 * ⌊(Real.log (z : ℝ)) ^ (2 * A)⌋₊ < z := by
    filter_upwards [(tendsto_log_rpow_div_self_nat (2 * A)).eventually
      (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 3)), Filter.eventually_ge_atTop 3] with z hlt hz
    have hz_pos : (0 : ℝ) < (z : ℝ) := by positivity
    have hle : (⌊(Real.log (z : ℝ)) ^ (2 * A)⌋₊ : ℝ) ≤ (Real.log (z : ℝ)) ^ (2 * A) :=
      Nat.floor_le (Real.rpow_nonneg (zero_lt_one.trans (one_lt_log_of_three_le hz)).le _)
    have hr : (Real.log (z : ℝ)) ^ (2 * A) < (z : ℝ) / 3 := by
      have hlt' : (Real.log (z : ℝ)) ^ (2 * A) < 1 / 3 * (z : ℝ) := (div_lt_iff₀ hz_pos).mp hlt
      linarith
    have h2 : 2 * (⌊(Real.log (z : ℝ)) ^ (2 * A)⌋₊ : ℝ) < (z : ℝ) := by linarith
    exact_mod_cast h2
  filter_upwards [hsmall, Filter.eventually_ge_atTop (max 6 (2 * l₀))] with z hz_half hz_max
  have hz6 : 6 ≤ z := (le_max_left _ _).trans hz_max
  have hz_l₀ : 2 * l₀ ≤ z := (le_max_right _ _).trans hz_max
  set S := Finset.Icc 1 ⌊(Real.log (z : ℝ)) ^ (2 * A)⌋₊
  have hex : ∀ g : ℕ, ∃ q : ℕ, g ∈ smoothDivisors z →
      q ∈ S.biUnion (smoothPrimeSet z) ∧ ∃ j ∈ S, q = g * j + 1 := by
    intro g
    by_cases hg : g ∈ smoothDivisors z
    · have hcard : 0 < g.primeFactors.card := by
        rw [(mem_smoothDivisors_iff.mp hg).2]; exact one_le_floor_log_of_three_le (by omega)
      obtain ⟨r, hr⟩ := Finset.card_pos.mp hcard
      have hrg : r ≤ g :=
        Nat.le_of_dvd (pos_of_mem_smoothDivisors hg) (Nat.dvd_of_mem_primeFactors hr)
      have hr_half : (z : ℝ) / 2 ≤ (r : ℝ) :=
        half_le_of_mem_dyadicPrimes (primeFactors_subset_of_mem_smoothDivisors hg hr)
      have hg3 : 3 ≤ g := by
        have hr3 : (3 : ℝ) ≤ (r : ℝ) := by
          have : (6 : ℝ) ≤ (z : ℝ) := by exact_mod_cast hz6
          linarith
        exact le_trans (by exact_mod_cast hr3) hrg
      have hl₀_g : l₀ ≤ g := by
        have hlr : (l₀ : ℝ) ≤ (r : ℝ) := by
          have : 2 * (l₀ : ℝ) ≤ (z : ℝ) := by exact_mod_cast hz_l₀
          linarith
        exact le_trans (by exact_mod_cast hlr) hrg
      obtain ⟨q, hq_p, hq_mod, hq_lt⟩ :=
        (heathBrownWeakBoundAt_iff_nat (by omega : 1 ≤ g)).mp
          ((heathBrownWeakBoundAt_iff.mp hHB) g hl₀_g) 1 (Nat.coprime_one_left g)
      have hmod_eq : q % g = 1 := by
        rw [Nat.ModEq, Nat.mod_eq_of_lt (by omega : 1 < g)] at hq_mod; exact hq_mod
      have hq_eq : q = g * (q / g) + 1 := by
        have hdiv := Nat.div_add_mod q g
        rw [hmod_eq] at hdiv; exact hdiv.symm
      have hj1 : 1 ≤ q / g := by
        rcases eq_or_ne (q / g) 0 with hj0 | hj0
        · rw [hj0, mul_zero, zero_add] at hq_eq
          exact absurd hq_eq hq_p.ne_one
        · exact Nat.pos_of_ne_zero hj0
      have hj_le : q / g ≤ ⌊(Real.log (z : ℝ)) ^ (2 * A)⌋₊ := by
        refine (Nat.le_floor_iff
          (Real.rpow_nonneg (zero_lt_one.trans (one_lt_log_of_three_le (by omega))).le _)).mpr ?_
        have hg_pos : (0 : ℝ) < (g : ℝ) := by exact_mod_cast (by omega : 0 < g)
        have hq_cast : (q : ℝ) = (g : ℝ) * ((q / g : ℕ) : ℝ) + 1 := by exact_mod_cast hq_eq
        have hj_r : ((q / g : ℕ) : ℝ) < (Real.log (g : ℝ)) ^ A :=
          lt_of_mul_lt_mul_left (by linarith) hg_pos.le
        exact hj_r.le.trans (rpow_log_le_of_mem_smoothDivisors (by linarith) (by omega) hg)
      have hj_mem : q / g ∈ S := Finset.mem_Icc.mpr ⟨hj1, hj_le⟩
      have hq_mem : q ∈ smoothPrimeSet z (q / g) :=
        mem_smoothPrimeSet_iff.mpr ⟨hq_p, g, hg, hq_eq⟩
      exact ⟨q, fun _ ↦ ⟨Finset.mem_biUnion.mpr ⟨q / g, hj_mem, hq_mem⟩, q / g, hj_mem, hq_eq⟩⟩
    · exact ⟨0, fun h ↦ False.elim (hg h)⟩
  classical
  choose f hf using hex
  refine (Finset.card_le_card_of_injOn f (fun g hg ↦ (hf g hg).1) ?_).trans Finset.card_biUnion_le
  intro g₁ hg₁ g₂ hg₂ hfeq
  obtain ⟨j₁, hj₁, heq₁⟩ := (hf g₁ hg₁).2
  obtain ⟨j₂, hj₂, heq₂⟩ := (hf g₂ hg₂).2
  have hj₁_mem := Finset.mem_Icc.mp hj₁
  have hj₂_mem := Finset.mem_Icc.mp hj₂
  have hm : g₁ * j₁ = g₂ * j₂ := Nat.add_right_cancel (heq₁.symm.trans (hfeq.trans heq₂))
  exact (eq_of_mul_eq_of_mem_smoothDivisors hj₁_mem.1 (by omega) hj₂_mem.1 (by omega)
    hg₁ hg₂ hm).1

/-- Elementary binomial lower bound $\binom{n}{k} \ge (n / k)^k$ for `k ≤ n`. -/
theorem rpow_div_le_choose {n k : ℕ} (hk : k ≤ n) :
    ((n : ℝ) / (k : ℝ)) ^ k ≤ (n.choose k : ℝ) := by
  induction k generalizing n with
  | zero => simp
  | succ k ih =>
    rcases n with _ | m
    · omega
    have hkm : k ≤ m := by omega
    rcases eq_or_ne k 0 with rfl | hk0
    · simp
    · have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
      have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
      have hratio : ((m + 1 : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ) ≤ (m : ℝ) / (k : ℝ) := by
        rw [div_le_div_iff₀ hk1_pos hk_pos]; push_cast
        have hkm_r : (k : ℝ) ≤ (m : ℝ) := by exact_mod_cast hkm
        nlinarith
      have hpow : (((m + 1 : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ)) ^ k ≤ (m.choose k : ℝ) :=
        (pow_le_pow_left₀ (by positivity) hratio k).trans (ih hkm)
      have hid : ((m + 1 : ℕ) : ℝ) * (m.choose k : ℝ) =
          ((m + 1).choose (k + 1) : ℝ) * ((k + 1 : ℕ) : ℝ) := by
        exact_mod_cast Nat.add_one_mul_choose_eq m k
      rw [pow_succ']
      calc (((m + 1 : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ)) *
            (((m + 1 : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ)) ^ k
          ≤ (((m + 1 : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ)) * (m.choose k : ℝ) :=
            mul_le_mul_of_nonneg_left hpow (by positivity)
        _ = ((m + 1).choose (k + 1) : ℝ) := by
            rw [div_mul_eq_mul_div, hid, mul_div_cancel_right₀ _ hk1_pos.ne']

private lemma sum_log_dyadicPrimes_eq_theta_sub {z : ℕ} (hz : 1 ≤ z) :
    ∑ r ∈ dyadicPrimes z, Real.log (r : ℝ) =
      Chebyshev.theta (z : ℝ) - Chebyshev.theta (((z : ℝ) - 1) / 2) := by
  have hy_nn : 0 ≤ ((z : ℝ) - 1) / 2 := by
    have : (1 : ℝ) ≤ (z : ℝ) := by exact_mod_cast hz
    linarith
  have hsub : (Finset.Icc 0 ⌊((z : ℝ) - 1) / 2⌋₊).filter Nat.Prime ⊆
      (Finset.Icc 0 ⌊(z : ℝ)⌋₊).filter Nat.Prime := by
    refine Finset.filter_subset_filter _ (Finset.Icc_subset_Icc_right (Nat.floor_mono ?_))
    have : (1 : ℝ) ≤ (z : ℝ) := by exact_mod_cast hz
    linarith
  have hsdiff : (Finset.Icc 0 ⌊(z : ℝ)⌋₊).filter Nat.Prime \
      (Finset.Icc 0 ⌊((z : ℝ) - 1) / 2⌋₊).filter Nat.Prime = dyadicPrimes z := by
    ext r
    simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_Icc, zero_le, true_and,
      Nat.floor_natCast, mem_dyadicPrimes_iff]
    constructor
    · rintro ⟨⟨hrz, hp⟩, hnot⟩
      have hnle : ¬ r ≤ ⌊((z : ℝ) - 1) / 2⌋₊ := fun h ↦ hnot ⟨h, hp⟩
      rw [Nat.le_floor_iff hy_nn, not_le] at hnle
      have h2 : z < 2 * r + 1 := by
        have hr_lt : (z : ℝ) < 2 * (r : ℝ) + 1 := by linarith
        exact_mod_cast hr_lt
      have hzr : (z : ℝ) ≤ 2 * (r : ℝ) := by exact_mod_cast (by omega : z ≤ 2 * r)
      exact ⟨hp, by linarith, hrz⟩
    · rintro ⟨hp, hhalf, hrz⟩
      refine ⟨⟨hrz, hp⟩, fun ⟨hry, _⟩ ↦ ?_⟩
      linarith [(Nat.le_floor_iff hy_nn).mp hry]
  rw [Chebyshev.theta_eq_sum_Icc, Chebyshev.theta_eq_sum_Icc, ← hsdiff,
    Finset.sum_sdiff_eq_sub hsub]

private lemma tendsto_sum_log_dyadicPrimes_div_atTop :
    Filter.Tendsto (fun z : ℕ ↦ (∑ r ∈ dyadicPrimes z, Real.log (r : ℝ)) / (z : ℝ))
      Filter.atTop (nhds (1 / 2)) := by
  have ht1 : Filter.Tendsto (fun z : ℕ ↦ Chebyshev.theta (z : ℝ) / (z : ℝ))
      Filter.atTop (nhds 1) :=
    tendsto_theta_div_self_atTop.comp tendsto_natCast_atTop_atTop
  have hy_top : Filter.Tendsto (fun z : ℕ ↦ ((z : ℝ) - 1) / 2) Filter.atTop Filter.atTop :=
    Filter.Tendsto.atTop_div_const two_pos
      (Filter.Tendsto.atTop_add tendsto_natCast_atTop_atTop tendsto_const_nhds)
  have hratio : Filter.Tendsto (fun z : ℕ ↦ (((z : ℝ) - 1) / 2) / (z : ℝ))
      Filter.atTop (nhds (1 / 2)) := by
    have hinv : Filter.Tendsto (fun z : ℕ ↦ (1 : ℝ) / 2 - (1 / 2) * ((z : ℝ))⁻¹)
        Filter.atTop (nhds (1 / 2 - (1 / 2) * 0)) :=
      tendsto_const_nhds.sub
        ((tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).const_mul (1 / 2))
    rw [mul_zero, sub_zero] at hinv
    refine hinv.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with z hz
    have hz0 : (z : ℝ) ≠ 0 := by positivity
    field_simp [hz0]
  have ht2 : Filter.Tendsto (fun z : ℕ ↦ Chebyshev.theta (((z : ℝ) - 1) / 2) / (z : ℝ))
      Filter.atTop (nhds (1 / 2)) := by
    have hm := (tendsto_theta_div_self_atTop.comp hy_top).mul hratio
    rw [one_mul] at hm
    refine hm.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 2] with z hz
    simp only [Function.comp_apply]
    have hz1_ne : (z : ℝ) - 1 ≠ 0 := by
      have : (2 : ℝ) ≤ (z : ℝ) := by exact_mod_cast hz
      linarith
    have hy0 : ((z : ℝ) - 1) / 2 ≠ 0 := div_ne_zero hz1_ne two_ne_zero
    field_simp [hy0, hz1_ne]
  have hdiff := ht1.sub ht2
  rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num] at hdiff
  refine hdiff.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with z hz
  rw [sum_log_dyadicPrimes_eq_theta_sub hz]
  exact (sub_div _ _ _).symm

/-- Prime Number Theorem lower bound on `dyadicPrimes z`: eventually
`⌊z / (4 * log z)⌋₊ ≤ (dyadicPrimes z).card`. -/
theorem eventually_card_dyadicPrimes_ge :
    ∀ᶠ z : ℕ in Filter.atTop,
      ⌊(z : ℝ) / (4 * Real.log (z : ℝ))⌋₊ ≤ (dyadicPrimes z).card := by
  filter_upwards [tendsto_sum_log_dyadicPrimes_div_atTop.eventually
    (Ici_mem_nhds (by norm_num : (1 / 4 : ℝ) < 1 / 2)),
    Filter.eventually_ge_atTop 3] with z hsum hz
  have hz_pos : (0 : ℝ) < (z : ℝ) := by positivity
  have hlog_pos : 0 < Real.log (z : ℝ) := zero_lt_one.trans (one_lt_log_of_three_le hz)
  have hquarter : (z : ℝ) / 4 ≤ ∑ r ∈ dyadicPrimes z, Real.log (r : ℝ) := by
    have hsum' := (le_div_iff₀ hz_pos).mp hsum
    linarith
  have hle_card : ∑ r ∈ dyadicPrimes z, Real.log (r : ℝ) ≤
      ((dyadicPrimes z).card : ℝ) * Real.log (z : ℝ) := by
    calc ∑ r ∈ dyadicPrimes z, Real.log (r : ℝ)
        ≤ ∑ _r ∈ dyadicPrimes z, Real.log (z : ℝ) :=
          Finset.sum_le_sum fun r hr ↦ Real.log_le_log
            (by exact_mod_cast (prime_of_mem_dyadicPrimes hr).pos)
            (by exact_mod_cast le_of_mem_dyadicPrimes hr)
      _ = ((dyadicPrimes z).card : ℝ) * Real.log (z : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul]
  have hdiv : (z : ℝ) / (4 * Real.log (z : ℝ)) ≤ ((dyadicPrimes z).card : ℝ) := by
    rw [div_le_iff₀ (by positivity)]; linarith
  have hfl := Nat.floor_mono hdiv
  rwa [Nat.floor_natCast] at hfl

/-- Prime Number Theorem upper bound on `dyadicPrimes z`: eventually
`((dyadicPrimes z).card : ℝ) ≤ 3 * z / (4 * log z)`. -/
theorem eventually_card_dyadicPrimes_le :
    ∀ᶠ z : ℕ in Filter.atTop,
      ((dyadicPrimes z).card : ℝ) ≤ 3 * (z : ℝ) / (4 * Real.log (z : ℝ)) := by
  have hlog_ratio : Filter.Tendsto
      (fun z : ℕ ↦ Real.log ((z : ℝ) / 2) / Real.log (z : ℝ)) Filter.atTop (nhds 1) := by
    have hsub : Filter.Tendsto
        (fun z : ℕ ↦ (1 : ℝ) - Real.log 2 * (Real.log (z : ℝ))⁻¹)
        Filter.atTop (nhds (1 - Real.log 2 * 0)) :=
      tendsto_const_nhds.sub (((tendsto_inv_atTop_zero.comp Real.tendsto_log_atTop).comp
        tendsto_natCast_atTop_atTop).const_mul (Real.log 2))
    rw [mul_zero, sub_zero] at hsub
    refine hsub.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 3] with z hz
    have hz_pos : (0 : ℝ) < (z : ℝ) := by positivity
    have hlog_ne : Real.log (z : ℝ) ≠ 0 := (zero_lt_one.trans (one_lt_log_of_three_le hz)).ne'
    rw [Real.log_div hz_pos.ne' two_ne_zero]
    field_simp [hlog_ne]
  have hquot := tendsto_sum_log_dyadicPrimes_div_atTop.div hlog_ratio one_ne_zero
  rw [div_one] at hquot
  filter_upwards [hquot.eventually (Iic_mem_nhds (by norm_num : (1 / 2 : ℝ) < 3 / 4)),
    Filter.eventually_ge_atTop 6] with z hle hz
  dsimp only [Pi.div_apply] at hle
  have hz_pos : (0 : ℝ) < (z : ℝ) := by positivity
  have hlog_pos : 0 < Real.log (z : ℝ) := zero_lt_one.trans (one_lt_log_of_three_le (by omega))
  have hhalf_gt : (1 : ℝ) < (z : ℝ) / 2 := by
    have : (6 : ℝ) ≤ (z : ℝ) := by exact_mod_cast hz
    linarith
  have hlog_half_pos : 0 < Real.log ((z : ℝ) / 2) := Real.log_pos hhalf_gt
  have hsum_ge : ((dyadicPrimes z).card : ℝ) * Real.log ((z : ℝ) / 2) ≤
      ∑ r ∈ dyadicPrimes z, Real.log (r : ℝ) := by
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_le_sum fun r hr ↦
      Real.log_le_log (by positivity) (half_le_of_mem_dyadicPrimes hr)
  have hcard_le : ((dyadicPrimes z).card : ℝ) ≤
      (∑ r ∈ dyadicPrimes z, Real.log (r : ℝ)) / Real.log ((z : ℝ) / 2) :=
    (le_div_iff₀ hlog_half_pos).mpr hsum_ge
  have halg : (∑ r ∈ dyadicPrimes z, Real.log (r : ℝ)) / Real.log ((z : ℝ) / 2) =
      (((∑ r ∈ dyadicPrimes z, Real.log (r : ℝ)) / (z : ℝ)) /
        (Real.log ((z : ℝ) / 2) / Real.log (z : ℝ))) * ((z : ℝ) / Real.log (z : ℝ)) := by
    field_simp [hz_pos.ne', hlog_pos.ne', hlog_half_pos.ne']
  calc ((dyadicPrimes z).card : ℝ)
      ≤ (((∑ r ∈ dyadicPrimes z, Real.log (r : ℝ)) / (z : ℝ)) /
          (Real.log ((z : ℝ) / 2) / Real.log (z : ℝ))) * ((z : ℝ) / Real.log (z : ℝ)) := by
        rwa [← halg]
    _ ≤ (3 / 4 : ℝ) * ((z : ℝ) / Real.log (z : ℝ)) :=
        mul_le_mul_of_nonneg_right hle (by positivity)
    _ = 3 * (z : ℝ) / (4 * Real.log (z : ℝ)) := by ring

/-- Unconditional lower bound on `(smoothDivisors z).card`: for all sufficiently large `z`,
`((z : ℝ) / (15 * (log z) ^ 2)) ^ (log z) < (smoothDivisors z).card`. -/
theorem eventually_card_smoothDivisors_gt :
    ∀ᶠ z : ℕ in Filter.atTop,
      ((z : ℝ) / (15 * (Real.log (z : ℝ)) ^ 2)) ^ (Real.log (z : ℝ)) <
        ((smoothDivisors z).card : ℝ) := by
  filter_upwards [eventually_card_dyadicPrimes_ge,
    tendsto_self_div_log_sq_nat.eventually (Filter.eventually_ge_atTop (20 : ℝ)),
    Filter.eventually_ge_atTop 3] with z hdy h20 hz3
  have hz_pos : (0 : ℝ) < (z : ℝ) := by positivity
  have hlog1 : 1 < Real.log (z : ℝ) := one_lt_log_of_three_le hz3
  have hlog_pos : 0 < Real.log (z : ℝ) := zero_lt_one.trans hlog1
  set n := ⌊(z : ℝ) / (4 * Real.log (z : ℝ))⌋₊
  set k := ⌊Real.log (z : ℝ)⌋₊
  have hk1 : 1 ≤ k := one_le_floor_log_of_three_le hz3
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  have hk_le : (k : ℝ) ≤ Real.log (z : ℝ) := Nat.floor_le hlog_pos.le
  have hk_gt : Real.log (z : ℝ) - 1 < (k : ℝ) := by
    linarith [Nat.lt_floor_add_one (Real.log (z : ℝ))]
  have hz20 : 20 * (Real.log (z : ℝ)) ^ 2 ≤ (z : ℝ) := by
    rwa [le_div_iff₀ (by positivity)] at h20
  have hn_gt : (z : ℝ) / (5 * Real.log (z : ℝ)) < (n : ℝ) := by
    have hfl : (z : ℝ) / (4 * Real.log (z : ℝ)) - 1 < (n : ℝ) := by
      linarith [Nat.lt_floor_add_one ((z : ℝ) / (4 * Real.log (z : ℝ)))]
    have hdiff : 1 ≤ (z : ℝ) / (20 * Real.log (z : ℝ)) := by
      rw [one_le_div (by positivity)]; nlinarith
    have hid : (z : ℝ) / (4 * Real.log (z : ℝ)) - (z : ℝ) / (5 * Real.log (z : ℝ)) =
        (z : ℝ) / (20 * Real.log (z : ℝ)) := by field_simp [hlog_pos.ne']; ring
    linarith
  have hkn : k ≤ n := by
    have hkl : (k : ℝ) ≤ (z : ℝ) / (5 * Real.log (z : ℝ)) := by
      rw [le_div_iff₀ (by positivity)]; nlinarith
    exact_mod_cast (hkl.trans_lt hn_gt).le
  have hchoose_le : (n.choose k : ℝ) ≤ ((smoothDivisors z).card : ℝ) := by
    rw [card_smoothDivisors]; exact_mod_cast Nat.choose_le_choose k hdy
  set u := (z : ℝ) / (5 * (Real.log (z : ℝ)) ^ 2)
  have hnk_ge : u ≤ (n : ℝ) / (k : ℝ) := by
    calc u = ((z : ℝ) / (5 * Real.log (z : ℝ))) / Real.log (z : ℝ) := by
          dsimp only [u]; field_simp [hlog_pos.ne']
      _ ≤ (n : ℝ) / (k : ℝ) := div_le_div₀ (by positivity) hn_gt.le hk_pos hk_le
  have hu1 : 1 ≤ u := by
    dsimp only [u]; rw [one_le_div (by positivity)]; nlinarith
  have hu_pos : 0 < u := zero_lt_one.trans_le hu1
  have hu_le_z : u ≤ (z : ℝ) := by
    dsimp only [u]; rw [div_le_iff₀ (by positivity)]
    have h5 : 1 ≤ 5 * (Real.log (z : ℝ)) ^ 2 := by nlinarith
    exact le_mul_of_one_le_right hz_pos.le h5
  have hpow1 : u ^ (Real.log (z : ℝ) - 1) ≤ ((n : ℝ) / (k : ℝ)) ^ k := by
    calc u ^ (Real.log (z : ℝ) - 1)
        ≤ u ^ (k : ℝ) := Real.rpow_le_rpow_of_exponent_le hu1 hk_gt.le
      _ = u ^ k := Real.rpow_natCast u k
      _ ≤ ((n : ℝ) / (k : ℝ)) ^ k := pow_le_pow_left₀ hu_pos.le hnk_ge k
  have hpow2 : ((z : ℝ) / (15 * (Real.log (z : ℝ)) ^ 2)) ^ (Real.log (z : ℝ)) <
      u ^ (Real.log (z : ℝ) - 1) := by
    have hsplit : u ^ (Real.log (z : ℝ) - 1) = u ^ (Real.log (z : ℝ)) * u⁻¹ := by
      rw [sub_eq_add_neg, Real.rpow_add hu_pos, Real.rpow_neg_one]
    have hmul_u : u ^ (Real.log (z : ℝ)) * (1 / 3 : ℝ) ^ (Real.log (z : ℝ)) =
        ((z : ℝ) / (15 * (Real.log (z : ℝ)) ^ 2)) ^ (Real.log (z : ℝ)) := by
      rw [← Real.mul_rpow hu_pos.le (by positivity)]; congr 1; dsimp only [u]; ring
    rw [hsplit, ← hmul_u]
    exact mul_lt_mul_of_pos_left
      ((inv_three_rpow_log_lt_inv hz3).trans_le (inv_anti₀ hu_pos hu_le_z))
      (Real.rpow_pos_of_pos hu_pos _)
  exact hpow2.trans_le ((hpow1.trans (rpow_div_le_choose hkn)).trans hchoose_le)

/-- Under `2 ≤ A` and `HeathBrownWeakBoundAt A l₀`, eventually `chosenShift A z` achieves
`((z / (15 * log^2 z)) ^ (log z)) / (log z) ^ (2 * A) ≤ (smoothPrimeSet z (chosenShift A z)).card`.
-/
theorem eventually_card_smoothPrimeSet_chosenShift_ge {A : ℝ} {l₀ : ℕ}
    (hA : 2 ≤ A) (hHB : HeathBrownWeakBoundAt A l₀) :
    ∀ᶠ z : ℕ in Filter.atTop,
      ((z : ℝ) / (15 * (Real.log (z : ℝ)) ^ 2)) ^ (Real.log (z : ℝ)) /
          (Real.log (z : ℝ)) ^ (2 * A) ≤
        ((smoothPrimeSet z (chosenShift A z)).card : ℝ) := by
  filter_upwards [card_smoothDivisors_le_sum_card_smoothPrimeSet hA hHB,
    eventually_card_smoothDivisors_gt, Filter.eventually_ge_atTop 3] with z hsum hgt hz3
  set M := ⌊(Real.log (z : ℝ)) ^ (2 * A)⌋₊
  have h1M : 1 ≤ M := Nat.floor_pos.mpr
    (Real.one_le_rpow (one_lt_log_of_three_le hz3).le (by linarith))
  have hsum_le : ∑ j ∈ Finset.Icc 1 M, (smoothPrimeSet z j).card ≤
      M * (smoothPrimeSet z (chosenShift A z)).card := by
    calc ∑ j ∈ Finset.Icc 1 M, (smoothPrimeSet z j).card
        ≤ ∑ _j ∈ Finset.Icc 1 M, (smoothPrimeSet z (chosenShift A z)).card :=
          Finset.sum_le_sum fun j hj ↦ card_smoothPrimeSet_le_chosenShift hj
      _ = M * (smoothPrimeSet z (chosenShift A z)).card := by
          rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, smul_eq_mul]
  have hM_le : (M : ℝ) ≤ (Real.log (z : ℝ)) ^ (2 * A) :=
    Nat.floor_le (Real.rpow_nonneg (zero_lt_one.trans (one_lt_log_of_three_le hz3)).le _)
  rw [div_le_iff₀ (Real.rpow_pos_of_pos (zero_lt_one.trans (one_lt_log_of_three_le hz3)) _)]
  calc ((z : ℝ) / (15 * (Real.log (z : ℝ)) ^ 2)) ^ (Real.log (z : ℝ))
      ≤ ((smoothDivisors z).card : ℝ) := hgt.le
    _ ≤ ((M * (smoothPrimeSet z (chosenShift A z)).card : ℕ) : ℝ) := by
        exact_mod_cast hsum.trans hsum_le
    _ = (M : ℝ) * ((smoothPrimeSet z (chosenShift A z)).card : ℝ) := by push_cast; ring
    _ ≤ ((smoothPrimeSet z (chosenShift A z)).card : ℝ) * (Real.log (z : ℝ)) ^ (2 * A) := by
        rw [mul_comm]; exact mul_le_mul_of_nonneg_left hM_le (by positivity)

/-- Clean pointwise upper bound on `subsetTargetCard z`. -/
theorem subsetTargetCard_le (z : ℕ) :
    (subsetTargetCard z : ℝ) ≤
      ((z : ℝ) / (16 * (Real.log (z : ℝ)) ^ 2)) ^ (Real.log (z : ℝ)) :=
  Nat.floor_le (Real.rpow_nonneg (by positivity) _)

/-- Under `2 ≤ A` and `HeathBrownWeakBoundAt A l₀`, both `primeSetQ₁ A z` and
`primeSetQ₂ A z` eventually have exact cardinality `subsetTargetCard z`. -/
theorem eventually_card_primeSetQ_eq {A : ℝ} {l₀ : ℕ}
    (hA : 2 ≤ A) (hHB : HeathBrownWeakBoundAt A l₀) :
    ∀ᶠ z : ℕ in Filter.atTop,
      (primeSetQ₁ A z).card = subsetTargetCard z ∧
        (primeSetQ₂ A z).card = subsetTargetCard z := by
  have hgain : Filter.Tendsto
      (fun z : ℕ ↦ (16 / 15 : ℝ) ^ (Real.log (z : ℝ)) / (Real.log (z : ℝ)) ^ (2 * A))
      Filter.atTop Filter.atTop := by
    have hb : 0 < Real.log (16 / 15 : ℝ) := Real.log_pos (by norm_num)
    have h := (tendsto_rpow_div_log_rpow_atTop hb (2 * A)).comp tendsto_natCast_atTop_atTop
    refine h.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 3] with z _
    simp only [Function.comp_apply]
    have hz_pos : (0 : ℝ) < (z : ℝ) := by positivity
    rw [Real.rpow_def_of_pos hz_pos, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 16 / 15),
      mul_comm]
  filter_upwards [eventually_card_smoothPrimeSet_chosenShift_ge hA hHB,
    hgain.eventually (Filter.eventually_ge_atTop (2 : ℝ)),
    Filter.eventually_ge_atTop 3] with z hcard h2 hz3
  have hlog_pos : 0 < Real.log (z : ℝ) := zero_lt_one.trans (one_lt_log_of_three_le hz3)
  set W := ((z : ℝ) / (16 * (Real.log (z : ℝ)) ^ 2)) ^ (Real.log (z : ℝ))
  have hid : ((z : ℝ) / (15 * (Real.log (z : ℝ)) ^ 2)) ^ (Real.log (z : ℝ)) =
      (16 / 15 : ℝ) ^ (Real.log (z : ℝ)) * W := by
    dsimp only [W]
    rw [← Real.mul_rpow (by norm_num) (by positivity)]
    congr 1; field_simp [hlog_pos.ne']
  have h2_le : 2 * (subsetTargetCard z : ℝ) ≤
      ((smoothPrimeSet z (chosenShift A z)).card : ℝ) := by
    calc 2 * (subsetTargetCard z : ℝ)
        ≤ 2 * W := mul_le_mul_of_nonneg_left (subsetTargetCard_le z) two_pos.le
      _ ≤ ((16 / 15 : ℝ) ^ (Real.log (z : ℝ)) / (Real.log (z : ℝ)) ^ (2 * A)) * W :=
          mul_le_mul_of_nonneg_right h2 (Real.rpow_nonneg (by positivity) _)
      _ = ((z : ℝ) / (15 * (Real.log (z : ℝ)) ^ 2)) ^ (Real.log (z : ℝ)) /
            (Real.log (z : ℝ)) ^ (2 * A) := by rw [hid, div_mul_eq_mul_div]
      _ ≤ ((smoothPrimeSet z (chosenShift A z)).card : ℝ) := hcard
  have h2_nat : 2 * subsetTargetCard z ≤ (smoothPrimeSet z (chosenShift A z)).card := by
    exact_mod_cast h2_le
  exact ⟨card_primeSetQ₁_eq h2_nat, card_primeSetQ₂_eq h2_nat⟩

/-- Two-sided asymptotic bounds for `subsetTargetCard z`: for every `ε > 0`, eventually
`z ^ (log z - (2 + ε) * log (log z)) ≤ subsetTargetCard z ≤ z ^ (log z - (2 - ε) * log (log z))`.
-/
theorem eventually_subsetTargetCard_bounds {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ z : ℕ in Filter.atTop,
      (z : ℝ) ^ (Real.log (z : ℝ) - (2 + ε) * Real.log (Real.log (z : ℝ))) ≤
          (subsetTargetCard z : ℝ) ∧
        (subsetTargetCard z : ℝ) ≤
          (z : ℝ) ^ (Real.log (z : ℝ) - (2 - ε) * Real.log (Real.log (z : ℝ))) := by
  have hz_log2 : Filter.Tendsto (fun z : ℕ ↦ (z : ℝ) / (16 * (Real.log (z : ℝ)) ^ 2))
      Filter.atTop Filter.atTop := by
    refine (tendsto_self_div_log_sq_nat.atTop_div_const (by norm_num : (0 : ℝ) < 16)).congr' ?_
    filter_upwards with z; ring
  have hllog : Filter.Tendsto (fun z : ℕ ↦ Real.log (Real.log (z : ℝ)))
      Filter.atTop Filter.atTop :=
    (Real.tendsto_log_atTop.comp Real.tendsto_log_atTop).comp tendsto_natCast_atTop_atTop
  filter_upwards [hz_log2.eventually (Filter.eventually_ge_atTop (2 : ℝ)),
    hllog.eventually (Filter.eventually_ge_atTop ((Real.log 16 + Real.log 2) / ε)),
    Filter.eventually_ge_atTop 3] with z hbase hll hz3
  have hz_pos : (0 : ℝ) < (z : ℝ) := by positivity
  have hlog1 : 1 < Real.log (z : ℝ) := one_lt_log_of_three_le hz3
  have hlog_pos : 0 < Real.log (z : ℝ) := zero_lt_one.trans hlog1
  have hll_pos : 0 < Real.log (Real.log (z : ℝ)) := Real.log_pos hlog1
  set W := ((z : ℝ) / (16 * (Real.log (z : ℝ)) ^ 2)) ^ (Real.log (z : ℝ))
  have hW_ge2 : 2 ≤ W := by
    calc (2 : ℝ) = (2 : ℝ) ^ (1 : ℝ) := (Real.rpow_one 2).symm
      _ ≤ ((z : ℝ) / (16 * (Real.log (z : ℝ)) ^ 2)) ^ (1 : ℝ) :=
          Real.rpow_le_rpow two_pos.le hbase zero_le_one
      _ ≤ W := Real.rpow_le_rpow_of_exponent_le (by linarith) hlog1.le
  have hW_log : Real.log W =
      Real.log (z : ℝ) * (Real.log (z : ℝ) - Real.log 16 - 2 * Real.log (Real.log (z : ℝ))) := by
    dsimp only [W]
    rw [Real.log_rpow (by linarith), Real.log_div hz_pos.ne' (by positivity),
      Real.log_mul (by norm_num) (by positivity), Real.log_pow, Nat.cast_ofNat]
    ring
  constructor
  · have hhalf_le : W / 2 ≤ (subsetTargetCard z : ℝ) := by
      have hgt : W - 1 < (subsetTargetCard z : ℝ) := by
        dsimp only [subsetTargetCard, W]
        linarith [Nat.lt_floor_add_one (((z : ℝ) / (16 * (Real.log (z : ℝ)) ^ 2)) ^
          (Real.log (z : ℝ)))]
      linarith
    have hlhs_pos : 0 < (z : ℝ) ^ (Real.log (z : ℝ) - (2 + ε) * Real.log (Real.log (z : ℝ))) :=
      Real.rpow_pos_of_pos hz_pos _
    have hlog_cmp : Real.log ((z : ℝ) ^
        (Real.log (z : ℝ) - (2 + ε) * Real.log (Real.log (z : ℝ)))) ≤ Real.log (W / 2) := by
      rw [Real.log_rpow hz_pos, Real.log_div (by linarith) two_ne_zero, hW_log]
      have hε_ll : Real.log 16 + Real.log 2 ≤ Real.log (Real.log (z : ℝ)) * ε :=
        (div_le_iff₀ hε).mp hll
      have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
      nlinarith
    exact ((Real.log_le_log_iff hlhs_pos (by linarith)).mp hlog_cmp).trans hhalf_le
  · refine (subsetTargetCard_le z).trans ?_
    have hrhs_pos : 0 < (z : ℝ) ^ (Real.log (z : ℝ) - (2 - ε) * Real.log (Real.log (z : ℝ))) :=
      Real.rpow_pos_of_pos hz_pos _
    refine (Real.log_le_log_iff (by linarith) hrhs_pos).mp ?_
    rw [hW_log, Real.log_rpow hz_pos, mul_comm _ (Real.log (z : ℝ))]
    refine mul_le_mul_of_nonneg_left ?_ hlog_pos.le
    have hlog16 : 0 < Real.log 16 := Real.log_pos (by norm_num)
    have hεll : 0 < ε * Real.log (Real.log (z : ℝ)) := mul_pos hε hll_pos
    linarith

/-! ### 4. Sizes of $q$, $L_i$, $\log L_i$, and $\lambda(L_1 L_2)$ -/

/-- Two-sided bound for any prime `q ∈ smoothPrimeSet z j` when `3 ≤ z`, `1 ≤ j`, and
`(j : ℝ) ≤ (log z) ^ (2 * A)`:
`((z / 6) ^ (log z)) ≤ q ≤ 2 * z ^ (log z) * (log z) ^ (2 * A)`. -/
theorem qbound_of_mem_smoothPrimeSet {A : ℝ} {z j q : ℕ}
    (hz : 3 ≤ z) (hj : 1 ≤ j) (hj_le : (j : ℝ) ≤ (Real.log (z : ℝ)) ^ (2 * A))
    (hq : q ∈ smoothPrimeSet z j) :
    ((z : ℝ) / 6) ^ (Real.log (z : ℝ)) ≤ (q : ℝ) ∧
      (q : ℝ) ≤ 2 * (z : ℝ) ^ (Real.log (z : ℝ)) * (Real.log (z : ℝ)) ^ (2 * A) := by
  obtain ⟨_, g, hg, rfl⟩ := mem_smoothPrimeSet_iff.mp hq
  have hg_pos : 1 ≤ g := pos_of_mem_smoothDivisors hg
  have hz_pos : (0 : ℝ) < (z : ℝ) := by positivity
  constructor
  · have hhalf1 : (1 : ℝ) ≤ (z : ℝ) / 2 := by
      have : (3 : ℝ) ≤ (z : ℝ) := by exact_mod_cast hz
      linarith
    have hg_ge : ((z : ℝ) / 2) ^ g.primeFactors.card ≤ (g : ℝ) := by
      calc ((z : ℝ) / 2) ^ g.primeFactors.card
          = ∏ _r ∈ g.primeFactors, ((z : ℝ) / 2) := (Finset.prod_const _).symm
        _ ≤ ∏ r ∈ g.primeFactors, (r : ℝ) := by
            gcongr with r hr
            exact half_le_of_mem_dyadicPrimes (primeFactors_subset_of_mem_smoothDivisors hg hr)
        _ = (g : ℝ) := by
            rw [← Nat.cast_prod, prod_primeFactors_of_mem_smoothDivisors hg]
    rw [(mem_smoothDivisors_iff.mp hg).2] at hg_ge
    have hfl_gt : Real.log (z : ℝ) - 1 < (⌊Real.log (z : ℝ)⌋₊ : ℝ) := by
      linarith [Nat.lt_floor_add_one (Real.log (z : ℝ))]
    have h1 : ((z : ℝ) / 2) ^ (Real.log (z : ℝ) - 1) ≤ (g : ℝ) := by
      calc ((z : ℝ) / 2) ^ (Real.log (z : ℝ) - 1)
          ≤ ((z : ℝ) / 2) ^ ((⌊Real.log (z : ℝ)⌋₊ : ℕ) : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hhalf1 hfl_gt.le
        _ = ((z : ℝ) / 2) ^ ⌊Real.log (z : ℝ)⌋₊ := Real.rpow_natCast _ _
        _ ≤ (g : ℝ) := hg_ge
    have h2 : ((z : ℝ) / 6) ^ (Real.log (z : ℝ)) ≤
        ((z : ℝ) / 2) ^ (Real.log (z : ℝ) - 1) := by
      have hsplit : ((z : ℝ) / 2) ^ (Real.log (z : ℝ) - 1) =
          ((z : ℝ) / 2) ^ (Real.log (z : ℝ)) * (2 / (z : ℝ)) := by
        rw [sub_eq_add_neg, Real.rpow_add (by positivity), Real.rpow_neg_one, inv_div]
      have h3 : (1 / 3 : ℝ) ^ (Real.log (z : ℝ)) ≤ 2 / (z : ℝ) := by
        have hinv_le : ((z : ℝ))⁻¹ ≤ 2 / (z : ℝ) := by
          rw [inv_eq_one_div]; exact div_le_div_of_nonneg_right one_le_two hz_pos.le
        exact (inv_three_rpow_log_lt_inv hz).le.trans hinv_le
      have hmul : ((z : ℝ) / 2) ^ (Real.log (z : ℝ)) * (1 / 3 : ℝ) ^ (Real.log (z : ℝ)) =
          ((z : ℝ) / 6) ^ (Real.log (z : ℝ)) := by
        rw [← Real.mul_rpow (by positivity) (by positivity)]; congr 1; ring
      rw [hsplit, ← hmul]
      exact mul_le_mul_of_nonneg_left h3 (by positivity)
    have hg_le_q : (g : ℝ) ≤ ((g * j + 1 : ℕ) : ℝ) := by
      exact_mod_cast (by nlinarith : g ≤ g * j + 1)
    exact (h2.trans h1).trans hg_le_q
  · have hq_le_2gj : g * j + 1 ≤ 2 * g * j := by nlinarith
    have hg_le : (g : ℝ) ≤ (z : ℝ) ^ (Real.log (z : ℝ)) :=
      le_rpow_log_of_mem_smoothDivisors (by omega) hg
    calc ((g * j + 1 : ℕ) : ℝ)
        ≤ ((2 * g * j : ℕ) : ℝ) := by exact_mod_cast hq_le_2gj
      _ = 2 * (g : ℝ) * (j : ℝ) := by push_cast; ring
      _ ≤ 2 * (z : ℝ) ^ (Real.log (z : ℝ)) * (Real.log (z : ℝ)) ^ (2 * A) := by gcongr

/-- Two-sided size bound for every prime `q ∈ primeSetQ₁ A z` when `3 ≤ z` and `0 ≤ A`. -/
theorem qbound_primeSetQ₁ {A : ℝ} {z q : ℕ} (hz : 3 ≤ z) (hA : 0 ≤ A)
    (hq : q ∈ primeSetQ₁ A z) :
    ((z : ℝ) / 6) ^ (Real.log (z : ℝ)) ≤ (q : ℝ) ∧
      (q : ℝ) ≤ 2 * (z : ℝ) ^ (Real.log (z : ℝ)) * (Real.log (z : ℝ)) ^ (2 * A) :=
  qbound_of_mem_smoothPrimeSet hz (one_le_chosenShift A z) (chosenShift_le_rpow hA hz)
    (primeSetQ₁_subset A z hq)

/-- Two-sided size bound for every prime `q ∈ primeSetQ₂ A z` when `3 ≤ z` and `0 ≤ A`. -/
theorem qbound_primeSetQ₂ {A : ℝ} {z q : ℕ} (hz : 3 ≤ z) (hA : 0 ≤ A)
    (hq : q ∈ primeSetQ₂ A z) :
    ((z : ℝ) / 6) ^ (Real.log (z : ℝ)) ≤ (q : ℝ) ∧
      (q : ℝ) ≤ 2 * (z : ℝ) ^ (Real.log (z : ℝ)) * (Real.log (z : ℝ)) ^ (2 * A) :=
  qbound_of_mem_smoothPrimeSet hz (one_le_chosenShift A z) (chosenShift_le_rpow hA hz)
    (primeSetQ₂_subset A z hq)

/-- Every prime divisor `q` of `modulusL₁ A z * modulusL₂ A z` satisfies
`((z : ℝ) / 6) ^ (Real.log z) ≤ q` when `3 ≤ z` and `0 ≤ A`. -/
theorem rpow_div_six_le_of_prime_dvd_modulusL_mul {A : ℝ} {z q : ℕ}
    (hz : 3 ≤ z) (hA : 0 ≤ A) (hq : q.Prime) (hdvd : q ∣ modulusL₁ A z * modulusL₂ A z) :
    ((z : ℝ) / 6) ^ (Real.log (z : ℝ)) ≤ (q : ℝ) := by
  rcases hq.dvd_mul.mp hdvd with h₁ | h₂
  · refine (qbound_primeSetQ₁ hz hA ?_).1
    rw [← primeFactors_modulusL₁]
    exact Nat.mem_primeFactors.mpr ⟨hq, h₁, (modulusL₁_pos A z).ne'⟩
  · refine (qbound_primeSetQ₂ hz hA ?_).1
    rw [← primeFactors_modulusL₂]
    exact Nat.mem_primeFactors.mpr ⟨hq, h₂, (modulusL₂_pos A z).ne'⟩

private lemma log_prod_primeSet_le {A : ℝ} {z : ℕ} {Q : Finset ℕ}
    (hz : 3 ≤ z) (hA : 0 ≤ A)
    (hQ_sub : Q ⊆ smoothPrimeSet z (chosenShift A z))
    (hQ_card : Q.card ≤ subsetTargetCard z) :
    Real.log ((∏ q ∈ Q, q : ℕ) : ℝ) ≤
      (z : ℝ) ^ (Real.log (z : ℝ) - 2 * Real.log (Real.log (z : ℝ))) *
        ((Real.log (z : ℝ)) ^ 2 + 2 * A * Real.log (Real.log (z : ℝ))) := by
  have hz_pos : (0 : ℝ) < (z : ℝ) := by positivity
  have hlog1 : 1 < Real.log (z : ℝ) := one_lt_log_of_three_le hz
  have hlog_pos : 0 < Real.log (z : ℝ) := zero_lt_one.trans hlog1
  have hll_pos : 0 < Real.log (Real.log (z : ℝ)) := Real.log_pos hlog1
  set B : ℝ := 2 * (z : ℝ) ^ (Real.log (z : ℝ)) * (Real.log (z : ℝ)) ^ (2 * A)
  have hB1 : 1 ≤ B := by
    have hz_rpow : 1 ≤ (z : ℝ) ^ (Real.log (z : ℝ)) :=
      Real.one_le_rpow (by exact_mod_cast (by omega : 1 ≤ z)) hlog_pos.le
    have hlog_rpow : 1 ≤ (Real.log (z : ℝ)) ^ (2 * A) := Real.one_le_rpow hlog1.le (by linarith)
    dsimp only [B]; nlinarith
  have hprod_le : ((∏ q ∈ Q, q : ℕ) : ℝ) ≤ B ^ (subsetTargetCard z) := by
    calc ((∏ q ∈ Q, q : ℕ) : ℝ)
        = ∏ q ∈ Q, (q : ℝ) := Nat.cast_prod _ _
      _ ≤ ∏ _q ∈ Q, B := by
          gcongr with q hq
          exact (qbound_of_mem_smoothPrimeSet hz (one_le_chosenShift A z)
            (chosenShift_le_rpow hA hz) (hQ_sub hq)).2
      _ = B ^ Q.card := Finset.prod_const B
      _ ≤ B ^ (subsetTargetCard z) := pow_le_pow_right₀ hB1 hQ_card
  have hprod_pos : (0 : ℝ) < ((∏ q ∈ Q, q : ℕ) : ℝ) :=
    by exact_mod_cast prod_primes_pos fun q hq ↦ prime_of_mem_smoothPrimeSet (hQ_sub hq)
  have hlog_prod : Real.log ((∏ q ∈ Q, q : ℕ) : ℝ) ≤
      (subsetTargetCard z : ℝ) * Real.log B := by
    calc Real.log ((∏ q ∈ Q, q : ℕ) : ℝ)
        ≤ Real.log (B ^ (subsetTargetCard z)) := Real.log_le_log hprod_pos hprod_le
      _ = (subsetTargetCard z : ℝ) * Real.log B := Real.log_pow B _
  have hlogB_le : Real.log B ≤
      2 * ((Real.log (z : ℝ)) ^ 2 + 2 * A * Real.log (Real.log (z : ℝ))) := by
    have hlogB : Real.log B =
        Real.log 2 + (Real.log (z : ℝ)) ^ 2 + 2 * A * Real.log (Real.log (z : ℝ)) := by
      dsimp only [B]
      rw [Real.log_mul (by positivity) (by positivity), Real.log_mul two_ne_zero (by positivity),
        Real.log_rpow hz_pos, Real.log_rpow hlog_pos]; ring
    rw [hlogB]
    have hlog2 : Real.log 2 < 1 := log_two_lt_one
    have hsq1 : 1 < (Real.log (z : ℝ)) ^ 2 := by nlinarith
    have h2A_nn : 0 ≤ 2 * A * Real.log (Real.log (z : ℝ)) := by positivity
    linarith
  have hsub_le : (subsetTargetCard z : ℝ) ≤
      (1 / 16 : ℝ) * (z : ℝ) ^ (Real.log (z : ℝ) - 2 * Real.log (Real.log (z : ℝ))) := by
    have h16_inv : (1 / 16 : ℝ) ^ (Real.log (z : ℝ)) ≤ 1 / 16 := by
      calc (1 / 16 : ℝ) ^ (Real.log (z : ℝ))
          ≤ (1 / 16 : ℝ) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) hlog1.le
        _ = 1 / 16 := Real.rpow_one _
    calc (subsetTargetCard z : ℝ)
        ≤ ((z : ℝ) / (16 * (Real.log (z : ℝ)) ^ 2)) ^ (Real.log (z : ℝ)) :=
          subsetTargetCard_le z
      _ = (1 / 16 : ℝ) ^ (Real.log (z : ℝ)) *
            ((z : ℝ) / (Real.log (z : ℝ)) ^ 2) ^ (Real.log (z : ℝ)) := by
          rw [← Real.mul_rpow (by norm_num) (by positivity)]; congr 1; ring
      _ ≤ (1 / 16 : ℝ) * ((z : ℝ) / (Real.log (z : ℝ)) ^ 2) ^ (Real.log (z : ℝ)) :=
          mul_le_mul_of_nonneg_right h16_inv (by positivity)
      _ = (1 / 16 : ℝ) * (z : ℝ) ^ (Real.log (z : ℝ) - 2 * Real.log (Real.log (z : ℝ))) := by
          congr 1
          rw [← Real.exp_log (Real.rpow_pos_of_pos (by positivity) _),
            ← Real.exp_log (Real.rpow_pos_of_pos hz_pos _)]
          congr 1
          rw [Real.log_rpow (by positivity), Real.log_div hz_pos.ne' (by positivity),
            Real.log_pow, Nat.cast_ofNat, Real.log_rpow hz_pos]; ring
  set E := (z : ℝ) ^ (Real.log (z : ℝ) - 2 * Real.log (Real.log (z : ℝ)))
  have hE_pos : 0 < E := Real.rpow_pos_of_pos hz_pos _
  have hterm_pos : 0 < (Real.log (z : ℝ)) ^ 2 + 2 * A * Real.log (Real.log (z : ℝ)) := by
    positivity
  calc Real.log ((∏ q ∈ Q, q : ℕ) : ℝ)
      ≤ (subsetTargetCard z : ℝ) * Real.log B := hlog_prod
    _ ≤ ((1 / 16 : ℝ) * E) *
          (2 * ((Real.log (z : ℝ)) ^ 2 + 2 * A * Real.log (Real.log (z : ℝ)))) :=
        mul_le_mul hsub_le hlogB_le (Real.log_nonneg hB1) (by positivity)
    _ = (1 / 8 : ℝ) * (E * ((Real.log (z : ℝ)) ^ 2 + 2 * A * Real.log (Real.log (z : ℝ)))) := by
        ring
    _ ≤ E * ((Real.log (z : ℝ)) ^ 2 + 2 * A * Real.log (Real.log (z : ℝ))) := by
        nlinarith [mul_pos hE_pos hterm_pos]

/-- Explicit upper bound on `Real.log (modulusL₁ A z)` for `3 ≤ z` and `0 ≤ A`. -/
theorem log_modulusL₁_le {A : ℝ} {z : ℕ} (hz : 3 ≤ z) (hA : 0 ≤ A) :
    Real.log (modulusL₁ A z : ℝ) ≤
      (z : ℝ) ^ (Real.log (z : ℝ) - 2 * Real.log (Real.log (z : ℝ))) *
        ((Real.log (z : ℝ)) ^ 2 + 2 * A * Real.log (Real.log (z : ℝ))) :=
  log_prod_primeSet_le hz hA (primeSetQ₁_subset A z) (card_primeSetQ₁_le A z)

/-- Explicit upper bound on `Real.log (modulusL₂ A z)` for `3 ≤ z` and `0 ≤ A`. -/
theorem log_modulusL₂_le {A : ℝ} {z : ℕ} (hz : 3 ≤ z) (hA : 0 ≤ A) :
    Real.log (modulusL₂ A z : ℝ) ≤
      (z : ℝ) ^ (Real.log (z : ℝ) - 2 * Real.log (Real.log (z : ℝ))) *
        ((Real.log (z : ℝ)) ^ 2 + 2 * A * Real.log (Real.log (z : ℝ))) :=
  log_prod_primeSet_le hz hA (primeSetQ₂_subset A z) (card_primeSetQ₂_le A z)

/-- Explicit exponential upper bound on `modulusL₁ A z` for `3 ≤ z` and `0 ≤ A`. -/
theorem modulusL₁_le_exp {A : ℝ} {z : ℕ} (hz : 3 ≤ z) (hA : 0 ≤ A) :
    (modulusL₁ A z : ℝ) ≤
      Real.exp ((z : ℝ) ^ (Real.log (z : ℝ) - 2 * Real.log (Real.log (z : ℝ))) *
        ((Real.log (z : ℝ)) ^ 2 + 2 * A * Real.log (Real.log (z : ℝ)))) := by
  have hpos : (0 : ℝ) < (modulusL₁ A z : ℝ) := by exact_mod_cast modulusL₁_pos A z
  rw [← Real.exp_log hpos]
  exact Real.exp_le_exp.mpr (log_modulusL₁_le hz hA)

/-- Explicit exponential upper bound on `modulusL₂ A z` for `3 ≤ z` and `0 ≤ A`. -/
theorem modulusL₂_le_exp {A : ℝ} {z : ℕ} (hz : 3 ≤ z) (hA : 0 ≤ A) :
    (modulusL₂ A z : ℝ) ≤
      Real.exp ((z : ℝ) ^ (Real.log (z : ℝ) - 2 * Real.log (Real.log (z : ℝ))) *
        ((Real.log (z : ℝ)) ^ 2 + 2 * A * Real.log (Real.log (z : ℝ)))) := by
  have hpos : (0 : ℝ) < (modulusL₂ A z : ℝ) := by exact_mod_cast modulusL₂_pos A z
  rw [← Real.exp_log hpos]
  exact Real.exp_le_exp.mpr (log_modulusL₂_le hz hA)

/-- For any `ε > 0`, `3 ≤ z`, and `0 ≤ A`, both `modulusL₁ A z` and `modulusL₂ A z` are bounded
above by `exp (z ^ (log z - (2 - ε) * log (log z)) * (log^2 z + 2 * A * log (log z)))`. -/
theorem modulusL_le_exp_of_pos {A ε : ℝ} {z : ℕ} (hz : 3 ≤ z) (hA : 0 ≤ A) (hε : 0 < ε) :
    (modulusL₁ A z : ℝ) ≤
        Real.exp ((z : ℝ) ^ (Real.log (z : ℝ) - (2 - ε) * Real.log (Real.log (z : ℝ))) *
          ((Real.log (z : ℝ)) ^ 2 + 2 * A * Real.log (Real.log (z : ℝ)))) ∧
      (modulusL₂ A z : ℝ) ≤
        Real.exp ((z : ℝ) ^ (Real.log (z : ℝ) - (2 - ε) * Real.log (Real.log (z : ℝ))) *
          ((Real.log (z : ℝ)) ^ 2 + 2 * A * Real.log (Real.log (z : ℝ)))) := by
  have hll_pos : 0 < Real.log (Real.log (z : ℝ)) := Real.log_pos (one_lt_log_of_three_le hz)
  have hexp_le : (z : ℝ) ^ (Real.log (z : ℝ) - 2 * Real.log (Real.log (z : ℝ))) ≤
      (z : ℝ) ^ (Real.log (z : ℝ) - (2 - ε) * Real.log (Real.log (z : ℝ))) :=
    Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ z)) (by nlinarith)
  have hmono := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hexp_le
    (by positivity : 0 ≤ (Real.log (z : ℝ)) ^ 2 + 2 * A * Real.log (Real.log (z : ℝ))))
  exact ⟨(modulusL₁_le_exp hz hA).trans hmono, (modulusL₂_le_exp hz hA).trans hmono⟩

/-- Asymptotic `2 + o(1)` form of the exponential upper bound on `modulusL₁ A z` and
`modulusL₂ A z` for `0 ≤ A`. -/
theorem modulusL_le_exp_asymptotic {A : ℝ} (hA : 0 ≤ A) :
    ∃ δ : ℕ → ℝ, Filter.Tendsto δ Filter.atTop (nhds 0) ∧
      ∀ᶠ z : ℕ in Filter.atTop,
        (modulusL₁ A z : ℝ) ≤
          Real.exp ((z : ℝ) ^ (Real.log (z : ℝ) - (2 + δ z) * Real.log (Real.log (z : ℝ))) *
            ((Real.log (z : ℝ)) ^ 2 + 2 * A * Real.log (Real.log (z : ℝ)))) ∧
        (modulusL₂ A z : ℝ) ≤
          Real.exp ((z : ℝ) ^ (Real.log (z : ℝ) - (2 + δ z) * Real.log (Real.log (z : ℝ))) *
            ((Real.log (z : ℝ)) ^ 2 + 2 * A * Real.log (Real.log (z : ℝ)))) := by
  refine ⟨fun _ ↦ 0, tendsto_const_nhds, ?_⟩
  filter_upwards [Filter.eventually_ge_atTop 3] with z hz
  simpa only [add_zero] using ⟨modulusL₁_le_exp hz hA, modulusL₂_le_exp hz hA⟩

/-- Simplified logarithmic upper bound: for `0 ≤ A`, eventually
`Real.log (modulusL₁ A z) ≤ z ^ ((3 / 2) * log z)` and
`Real.log (modulusL₂ A z) ≤ z ^ ((3 / 2) * log z)`. -/
theorem eventually_log_modulusL_le {A : ℝ} (hA : 0 ≤ A) :
    ∀ᶠ z : ℕ in Filter.atTop,
      Real.log (modulusL₁ A z : ℝ) ≤ (z : ℝ) ^ ((3 / 2 : ℝ) * Real.log (z : ℝ)) ∧
        Real.log (modulusL₂ A z : ℝ) ≤ (z : ℝ) ^ ((3 / 2 : ℝ) * Real.log (z : ℝ)) := by
  have hsmall : Filter.Tendsto (fun z : ℕ ↦ (1 + 2 * A) * ((Real.log (z : ℝ)) ^ 2 / (z : ℝ)))
      Filter.atTop (nhds 0) := by
    have h := (tendsto_log_rpow_div_self_nat 2).const_mul (1 + 2 * A)
    rw [mul_zero] at h
    refine h.congr' ?_
    filter_upwards with z; rw [Real.rpow_two]
  have hlog_ge2 : ∀ᶠ z : ℕ in Filter.atTop, 2 ≤ Real.log (z : ℝ) :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
      (Filter.eventually_ge_atTop 2)
  filter_upwards [hsmall.eventually (Iic_mem_nhds zero_lt_one), hlog_ge2,
    Filter.eventually_ge_atTop 3] with z hle hlog2 hz3
  have hz_pos : (0 : ℝ) < (z : ℝ) := by positivity
  have hz1 : (1 : ℝ) ≤ (z : ℝ) := by exact_mod_cast (by omega : 1 ≤ z)
  have hll_pos : 0 < Real.log (Real.log (z : ℝ)) := Real.log_pos (one_lt_log_of_three_le hz3)
  have hll_le_sq : Real.log (Real.log (z : ℝ)) ≤ (Real.log (z : ℝ)) ^ 2 := by
    have h1 : Real.log (Real.log (z : ℝ)) ≤ Real.log (z : ℝ) :=
      (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
    nlinarith
  have hfac_le_z : (Real.log (z : ℝ)) ^ 2 + 2 * A * Real.log (Real.log (z : ℝ)) ≤ (z : ℝ) := by
    have h1 : (Real.log (z : ℝ)) ^ 2 + 2 * A * Real.log (Real.log (z : ℝ)) ≤
        (1 + 2 * A) * (Real.log (z : ℝ)) ^ 2 := by nlinarith
    rw [← mul_div_assoc, div_le_one hz_pos] at hle
    exact h1.trans hle
  have hz_le_half : (z : ℝ) ≤ (z : ℝ) ^ ((1 / 2 : ℝ) * Real.log (z : ℝ)) := by
    calc (z : ℝ) = (z : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ (z : ℝ) ^ ((1 / 2 : ℝ) * Real.log (z : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_le hz1 (by linarith)
  have hbase_le : (z : ℝ) ^ (Real.log (z : ℝ) - 2 * Real.log (Real.log (z : ℝ))) ≤
      (z : ℝ) ^ (Real.log (z : ℝ)) := Real.rpow_le_rpow_of_exponent_le hz1 (by linarith)
  have hrhs : (z : ℝ) ^ (Real.log (z : ℝ) - 2 * Real.log (Real.log (z : ℝ))) *
      ((Real.log (z : ℝ)) ^ 2 + 2 * A * Real.log (Real.log (z : ℝ))) ≤
      (z : ℝ) ^ ((3 / 2 : ℝ) * Real.log (z : ℝ)) := by
    calc (z : ℝ) ^ (Real.log (z : ℝ) - 2 * Real.log (Real.log (z : ℝ))) *
            ((Real.log (z : ℝ)) ^ 2 + 2 * A * Real.log (Real.log (z : ℝ)))
        ≤ (z : ℝ) ^ (Real.log (z : ℝ)) * (z : ℝ) ^ ((1 / 2 : ℝ) * Real.log (z : ℝ)) :=
          mul_le_mul hbase_le (hfac_le_z.trans hz_le_half) (by positivity) (by positivity)
      _ = (z : ℝ) ^ ((3 / 2 : ℝ) * Real.log (z : ℝ)) := by
          rw [← Real.rpow_add hz_pos]; congr 1; ring
  exact ⟨(log_modulusL₁_le hz3 hA).trans hrhs, (log_modulusL₂_le hz3 hA).trans hrhs⟩

/-- Exact divisibility of the Carmichael function of $L_1 L_2$:
`ArithmeticFunction.carmichael (modulusL₁ A z * modulusL₂ A z)` divides
`dyadicPrimeProd z * chosenShift A z`. -/
theorem carmichael_modulusL_mul_dvd (A : ℝ) (z : ℕ) :
    ArithmeticFunction.carmichael (modulusL₁ A z * modulusL₂ A z) ∣
      dyadicPrimeProd z * chosenShift A z := by
  classical
  set S := primeSetQ₁ A z ∪ primeSetQ₂ A z
  have hprod : modulusL₁ A z * modulusL₂ A z = ∏ q ∈ S, q :=
    (Finset.prod_union (disjoint_primeSetQ₁_primeSetQ₂ A z)).symm
  have hS_sub : S ⊆ smoothPrimeSet z (chosenShift A z) :=
    Finset.union_subset (primeSetQ₁_subset A z) (primeSetQ₂_subset A z)
  have hpair : Set.Pairwise (S : Set ℕ) (Nat.Coprime.onFun fun q ↦ q) := by
    intro q₁ hq₁ q₂ hq₂ hne
    exact (Nat.coprime_primes (prime_of_mem_smoothPrimeSet (hS_sub hq₁))
      (prime_of_mem_smoothPrimeSet (hS_sub hq₂))).mpr hne
  rw [hprod, ArithmeticFunction.carmichael_finsetProd hpair]
  refine Finset.lcm_dvd fun q hq ↦ ?_
  obtain ⟨hq_p, g, hg, hq_eq⟩ := mem_smoothPrimeSet_iff.mp (hS_sub hq)
  simp only [Function.comp_apply, ArithmeticFunction.carmichael_of_prime hq_p]
  have hsub : q - 1 = g * chosenShift A z := by omega
  rw [hsub]
  exact Nat.mul_dvd_mul_right (mem_smoothDivisors_iff.mp hg).1 (chosenShift A z)

/-- Eventual exponential upper bound on the Carmichael function of $L_1 L_2$: for `0 ≤ A`,
eventually `carmichael (modulusL₁ A z * modulusL₂ A z) ≤ exp ((4 / 5) * z)`. -/
theorem eventually_carmichael_modulusL_mul_le {A : ℝ} (hA : 0 ≤ A) :
    ∀ᶠ z : ℕ in Filter.atTop,
      (ArithmeticFunction.carmichael (modulusL₁ A z * modulusL₂ A z) : ℝ) ≤
        Real.exp ((4 / 5 : ℝ) * (z : ℝ)) := by
  have hshift_small : Filter.Tendsto
      (fun z : ℕ ↦ 2 * A * Real.log (Real.log (z : ℝ)) / (z : ℝ))
      Filter.atTop (nhds 0) := by
    have hlog_div : Filter.Tendsto (fun z : ℕ ↦ Real.log (z : ℝ) / (z : ℝ))
        Filter.atTop (nhds 0) := by
      refine (tendsto_log_rpow_div_self_nat 1).congr' ?_
      filter_upwards with z; rw [Real.rpow_one]
    have hmul0 := hlog_div.const_mul (2 * A)
    rw [mul_zero] at hmul0
    refine squeeze_zero_norm' ?_ hmul0
    filter_upwards [Filter.eventually_ge_atTop 3] with z hz3
    have hlog1 : 1 < Real.log (z : ℝ) := one_lt_log_of_three_le hz3
    have hll_pos : 0 < Real.log (Real.log (z : ℝ)) := Real.log_pos hlog1
    have hll_le : Real.log (Real.log (z : ℝ)) ≤ Real.log (z : ℝ) :=
      (Real.log_le_sub_one_of_pos (zero_lt_one.trans hlog1)).trans (by linarith)
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    calc 2 * A * Real.log (Real.log (z : ℝ)) / (z : ℝ)
        ≤ 2 * A * Real.log (z : ℝ) / (z : ℝ) := by gcongr
      _ = 2 * A * (Real.log (z : ℝ) / (z : ℝ)) := by ring
  filter_upwards [eventually_card_dyadicPrimes_le,
    hshift_small.eventually (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1 / 20)),
    Filter.eventually_ge_atTop 3] with z hdy h20 hz3
  have hz_pos : (0 : ℝ) < (z : ℝ) := by positivity
  have hz1 : (1 : ℝ) ≤ (z : ℝ) := by exact_mod_cast (by omega : 1 ≤ z)
  have hlog_pos : 0 < Real.log (z : ℝ) := zero_lt_one.trans (one_lt_log_of_three_le hz3)
  have hle_nat : ArithmeticFunction.carmichael (modulusL₁ A z * modulusL₂ A z) ≤
      dyadicPrimeProd z * chosenShift A z :=
    Nat.le_of_dvd (Nat.mul_pos (dyadicPrimeProd_pos z) (one_le_chosenShift A z))
      (carmichael_modulusL_mul_dvd A z)
  have hJ_le : (dyadicPrimeProd z : ℝ) ≤ Real.exp ((3 / 4 : ℝ) * (z : ℝ)) := by
    have hprod_le : dyadicPrimeProd z ≤ z ^ (dyadicPrimes z).card := by
      calc dyadicPrimeProd z = ∏ r ∈ dyadicPrimes z, r := dyadicPrimeProd_def z
        _ ≤ ∏ _r ∈ dyadicPrimes z, z := by
            gcongr with r hr
            exact le_of_mem_dyadicPrimes hr
        _ = z ^ (dyadicPrimes z).card := Finset.prod_const z
    calc (dyadicPrimeProd z : ℝ)
        ≤ ((z ^ (dyadicPrimes z).card : ℕ) : ℝ) := by exact_mod_cast hprod_le
      _ = (z : ℝ) ^ (((dyadicPrimes z).card : ℕ) : ℝ) := by rw [Nat.cast_pow, Real.rpow_natCast]
      _ ≤ (z : ℝ) ^ (3 * (z : ℝ) / (4 * Real.log (z : ℝ))) :=
          Real.rpow_le_rpow_of_exponent_le hz1 hdy
      _ = Real.exp ((3 / 4 : ℝ) * (z : ℝ)) := by
          rw [Real.rpow_def_of_pos hz_pos]; congr 1; field_simp [hlog_pos.ne']
  have hj_le : (chosenShift A z : ℝ) ≤ Real.exp ((1 / 20 : ℝ) * (z : ℝ)) := by
    have hmul20 : 2 * A * Real.log (Real.log (z : ℝ)) ≤ (1 / 20 : ℝ) * (z : ℝ) := by
      rwa [div_le_iff₀ hz_pos] at h20
    calc (chosenShift A z : ℝ)
        ≤ (Real.log (z : ℝ)) ^ (2 * A) := chosenShift_le_rpow hA hz3
      _ = Real.exp (2 * A * Real.log (Real.log (z : ℝ))) := by
          rw [Real.rpow_def_of_pos hlog_pos, mul_comm]
      _ ≤ Real.exp ((1 / 20 : ℝ) * (z : ℝ)) := Real.exp_le_exp.mpr hmul20
  calc (ArithmeticFunction.carmichael (modulusL₁ A z * modulusL₂ A z) : ℝ)
      ≤ ((dyadicPrimeProd z * chosenShift A z : ℕ) : ℝ) := by exact_mod_cast hle_nat
    _ = (dyadicPrimeProd z : ℝ) * (chosenShift A z : ℝ) := by push_cast; ring
    _ ≤ Real.exp ((3 / 4 : ℝ) * (z : ℝ)) * Real.exp ((1 / 20 : ℝ) * (z : ℝ)) :=
        mul_le_mul hJ_le hj_le (by positivity) (by positivity)
    _ = Real.exp ((4 / 5 : ℝ) * (z : ℝ)) := by rw [← Real.exp_add]; congr 1; ring

end Papers.arxiv_2607_02738

end
