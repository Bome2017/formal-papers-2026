module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shisheng Li, Zhong Zhuang, "Coprime pairs
   with equal sum of divisors, assuming smooth shifted primes", arXiv:2610.15674,
   https://arxiv.org/abs/2610.15674. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.SmoothNumbers.ShiftedPrimes

/-!
# Smooth Shifted Prime Hypotheses and Pair-Count Equivalences for Erdős Problem #824

This module formalizes under standard Lean axioms the smooth shifted prime hypotheses,
preprint-claim predicates, canonical conjecture equivalences, and equal-divisor-sum pair-count
bridges of Shisheng Li and Zhong Zhuang, *Coprime pairs with equal sum of divisors, assuming
smooth shifted primes* (`arXiv:2610.15674v1`):
* the unproved smooth-predecessor claim `WeightedDilationPredecessorClaim` on $(2x, 5x]$
  as a `Prop` predicate, its `Filter.atTop` and greatest-prime-factor ($P^+(p - 1) \le x^\delta$)
  characterizations, and its implications from `Nat.SmoothShiftedPrimesConjectureFor 1` and to
  `Nat.SmoothShiftedPrimesUpToConjectureFor 1`;
* Hypothesis $\mathrm{A}^+$ (`HypothesisAPlus`) and the verbatim prime-factor formulation
  `SmoothSuccessorHypWeak`, their `Filter.atTop` and $P^+(p + 1) \le y^\delta$
  characterizations, their exact equivalence `hypothesisAPlus_iff_smoothSuccessorHypWeak`,
  and the equivalence `hypothesisAPlus_iff_smoothShiftedPrimesUpToConjectureFor` with
  Erdős's cumulative smooth shifted primes conjecture at $a = -1$;
* the smooth-successor claim `WeightedDilationSuccessorClaim` on $(2x - 2, 5x]$, its
  greatest-prime-factor characterization, its derivation from
  `Nat.SmoothShiftedPrimesConjectureFor (-1)`, and the unconditional implication
  `Papers.arxiv_2610_15674.WeightedDilationSuccessorClaim.hypothesisAPlus`;
* the verbatim filtered-product formula `equalSigmaCoprimeCount_eq_filter_card` for $h(x)$,
  ceiling-based integer-to-real lower-bound transfers for $0 < \varepsilon < 1$, Pollack and
  Pomerance's inclusive count `equalSigmaCoprimeCountIccReal` ($1 \le a < b \le x$) with
  sandwiching bounds $h(x) \le h_{\le}(x) \le h(x + 1)$ and separation witness at $x = 11$, and the
  asymptotic equivalence with `Nat.ErdosProblem824`.

## Main declarations

- `Papers.arxiv_2610_15674.WeightedDilationPredecessorClaim`,
  `Papers.arxiv_2610_15674.weightedDilationPredecessorClaim_iff_maxPrimeFac`,
  `Papers.arxiv_2610_15674.weightedDilationPredecessorClaim_of_smoothShiftedPrimesConjectureFor`,
  `WeightedDilationPredecessorClaim.smoothShiftedPrimesUpToConjectureFor`: smooth
  predecessors on $(2x, 5x]$ and links to Erdős's conjectures at $a = 1$
- `Papers.arxiv_2610_15674.HypothesisAPlus`, `Papers.arxiv_2610_15674.SmoothSuccessorHypWeak`,
  `Papers.arxiv_2610_15674.hypothesisAPlus_iff_maxPrimeFac`,
  `Papers.arxiv_2610_15674.hypothesisAPlus_iff_smoothShiftedPrimesUpToConjectureFor`,
  `hypothesisAPlus_iff_smoothSuccessorHypWeak`: Hypothesis $\mathrm{A}^+$ and its
  equivalences with Erdős's cumulative conjecture at $a = -1$ and `SmoothSuccessorHypWeak`
- `Papers.arxiv_2610_15674.WeightedDilationSuccessorClaim`,
  `Papers.arxiv_2610_15674.weightedDilationSuccessorClaim_iff_maxPrimeFac`,
  `Papers.arxiv_2610_15674.weightedDilationSuccessorClaim_of_smoothShiftedPrimesConjectureFor`,
  `WeightedDilationSuccessorClaim.hypothesisAPlus`: smooth successors on $(2x - 2, 5x]$
  and the unconditional implication to Hypothesis $\mathrm{A}^+$
- `Papers.arxiv_2610_15674.equalSigmaCoprimeCount_eq_filter_card`,
  `Papers.arxiv_2610_15674.real_rpow_lt_equalSigmaCoprimeCountReal_of_nat`,
  `Papers.arxiv_2610_15674.real_rpow_lt_squarefreeEqualSigmaCoprimeCountReal_of_nat`,
  `Papers.arxiv_2610_15674.erdosProblem824_iff_nat_of_lt_one`,
  `Papers.arxiv_2610_15674.equalSigmaCoprimeCountIccReal`,
  `erdosProblem824_iff_eventually_equalSigmaCoprimeCountIccReal`: integer-to-real ceiling
  transfers and Pollack–Pomerance inclusive pair-count equivalence

## Source correspondence

Corresponds to `erdos824.tex` (`arXiv:2610.15674v1`):
- Section 1, Theorem 1.1 (`\label{thm:wd}`, `erdos824.tex`, lines 45–48):
  `Papers.arxiv_2610_15674.smoothShiftedPrimesIoc_one_eq_filter_maxPrimeFac`,
  `Papers.arxiv_2610_15674.WeightedDilationPredecessorClaim`,
  `Papers.arxiv_2610_15674.weightedDilationPredecessorClaim_def`,
  `Papers.arxiv_2610_15674.weightedDilationPredecessorClaim_iff`,
  `Papers.arxiv_2610_15674.weightedDilationPredecessorClaim_iff_eventually`,
  `Papers.arxiv_2610_15674.weightedDilationPredecessorClaim_iff_maxPrimeFac`,
  `Papers.arxiv_2610_15674.weightedDilationPredecessorClaim_of_smoothShiftedPrimesConjectureFor`,
  `Papers.arxiv_2610_15674.WeightedDilationPredecessorClaim.smoothShiftedPrimesUpToConjectureFor`
- Section 1, Definition 1.2 (`\label{def:aplus}`, `erdos824.tex`, lines 52–57) and Section 4
  (`\label{sec:lean}`, `erdos824.tex`, lines 137–142):
  `Papers.arxiv_2610_15674.smoothShiftedPrimesUpTo_neg_one_eq_filter_primeFactors`,
  `Papers.arxiv_2610_15674.smoothShiftedPrimesUpTo_neg_one_eq_filter_maxPrimeFac`,
  `HypothesisAPlus`, `hypothesisAPlus_def`, `hypothesisAPlus_iff`,
  `hypothesisAPlus_iff_eventually`, `hypothesisAPlus_iff_maxPrimeFac`,
  `Papers.arxiv_2610_15674.hypothesisAPlus_iff_smoothShiftedPrimesUpToConjectureFor`,
  `Papers.arxiv_2610_15674.hypothesisAPlus_of_smoothShiftedPrimesConjectureFor`,
  `SmoothSuccessorHypWeak`, `smoothSuccessorHypWeak_def`,
  `smoothSuccessorHypWeak_iff`, `hypothesisAPlus_iff_smoothSuccessorHypWeak`
- Section 1, Theorem 1.4 (`\label{thm:aplus}`, `erdos824.tex`, lines 65–67):
  `Papers.arxiv_2610_15674.smoothShiftedPrimesIoc_neg_one_eq_filter_maxPrimeFac`,
  `Papers.arxiv_2610_15674.WeightedDilationSuccessorClaim`,
  `Papers.arxiv_2610_15674.weightedDilationSuccessorClaim_def`,
  `Papers.arxiv_2610_15674.weightedDilationSuccessorClaim_iff`,
  `Papers.arxiv_2610_15674.weightedDilationSuccessorClaim_iff_eventually`,
  `Papers.arxiv_2610_15674.weightedDilationSuccessorClaim_iff_maxPrimeFac`,
  `Papers.arxiv_2610_15674.weightedDilationSuccessorClaim_of_smoothShiftedPrimesConjectureFor`,
  `Papers.arxiv_2610_15674.WeightedDilationSuccessorClaim.hypothesisAPlus`,
  `Papers.arxiv_2610_15674.WeightedDilationSuccessorClaim.smoothShiftedPrimesUpToConjectureFor`
- Section 3, opening reduction and Remark 3.1 (`\label{sec:reduction}`, `erdos824.tex`, line 83 and
  lines 126–128), and Section 4 (`\label{sec:lean}`, `erdos824.tex`, lines 134–136):
  `Papers.arxiv_2610_15674.equalSigmaCoprimeCount_eq_filter_card`,
  `Papers.arxiv_2610_15674.real_rpow_lt_equalSigmaCoprimeCountReal_of_nat`,
  `Papers.arxiv_2610_15674.real_rpow_lt_squarefreeEqualSigmaCoprimeCountReal_of_nat`,
  `Papers.arxiv_2610_15674.erdosProblem824_iff_nat_of_lt_one`,
  `Papers.arxiv_2610_15674.equalSigmaCoprimeCountIccReal`,
  `Papers.arxiv_2610_15674.equalSigmaCoprimeCountIccReal_def`,
  `Papers.arxiv_2610_15674.equalSigmaCoprimeCountIccReal_eq_floor_add_one`,
  `Papers.arxiv_2610_15674.equalSigmaCoprimeCountIccReal_natCast`,
  `Papers.arxiv_2610_15674.equalSigmaCoprimeCountReal_le_equalSigmaCoprimeCountIccReal`,
  `Papers.arxiv_2610_15674.equalSigmaCoprimeCountIccReal_le_equalSigmaCoprimeCountReal_add_one`,
  `Papers.arxiv_2610_15674.equalSigmaCoprimeCountIccReal_ten`,
  `Papers.arxiv_2610_15674.equalSigmaCoprimeCountIccReal_eleven`,
  `Papers.arxiv_2610_15674.equalSigmaCoprimeCountReal_lt_equalSigmaCoprimeCountIccReal_eleven`,
  `Papers.arxiv_2610_15674.erdosProblem824_iff_equalSigmaCoprimeCountIccReal`,
  `Papers.arxiv_2610_15674.erdosProblem824_iff_eventually_equalSigmaCoprimeCountIccReal`
-/

@[expose] public section

namespace Papers.arxiv_2610_15674

/-! ### Private Filter and Floor Helpers -/

section Helpers

private lemma exists_one_le_forall_iff_eventually {P : ℝ → Prop} :
    (∃ x₀ : ℝ, 1 ≤ x₀ ∧ ∀ x : ℝ, x₀ ≤ x → P x) ↔ ∀ᶠ x : ℝ in Filter.atTop, P x := by
  rw [Filter.eventually_atTop]
  exact ⟨fun ⟨x₀, _, hx₀⟩ ↦ ⟨x₀, hx₀⟩,
    fun ⟨b, hb⟩ ↦ ⟨max 1 b, le_max_left 1 b, fun x hx ↦ hb x ((le_max_right 1 b).trans hx)⟩⟩

private lemma prime_mem_Iic_floor_iff {X : ℝ} {p : ℕ} (hp : p.Prime) :
    p ∈ Finset.Iic ⌊X⌋₊ ↔ (p : ℝ) ≤ X := by
  rw [Finset.mem_Iic]
  refine ⟨fun hp_fl ↦ ?_, fun hpX ↦ ?_⟩
  · have hfl_pos : 0 < ⌊X⌋₊ := lt_of_lt_of_le hp.pos hp_fl
    exact (Nat.le_floor_iff (Nat.pos_of_floor_pos hfl_pos).le).mp hp_fl
  · exact (Nat.le_floor_iff ((Nat.cast_nonneg p).trans hpX)).mpr hpX

end Helpers

/-! ### Smooth Predecessor Claim on `(2x, 5x]` -/

section PredecessorClaim

/-- For $z \ge 1$, `Nat.smoothShiftedPrimesIoc 1 X₁ X₂ z` coincides with the filtered set of primes
$p \in (X_1, X_2]$ whose shifted predecessor $p - 1$ has greatest prime factor at most $z$. -/
theorem smoothShiftedPrimesIoc_one_eq_filter_maxPrimeFac (X₁ X₂ : ℝ) {z : ℝ} (hz : 1 ≤ z) :
    Nat.smoothShiftedPrimesIoc 1 X₁ X₂ z =
      (Finset.Iic ⌊X₂⌋₊).filter fun p : ℕ ↦
        p.Prime ∧ X₁ < (p : ℝ) ∧ (((p - 1).maxPrimeFac : ℕ) : ℝ) ≤ z := by
  ext p
  rw [Nat.mem_smoothShiftedPrimesIoc_iff_maxPrimeFac hz, Finset.mem_filter]
  refine ⟨fun ⟨hp, hpX₁, hpX₂, _, hmax⟩ ↦ ⟨(prime_mem_Iic_floor_iff hp).mpr hpX₂, hp, hpX₁, ?_⟩,
    fun ⟨hp_fl, hp, hpX₁, hmax⟩ ↦ ⟨hp, hpX₁, (prime_mem_Iic_floor_iff hp).mp hp_fl, ?_, ?_⟩⟩
  · have hp2 : 2 ≤ p := hp.two_le
    have hnat : ((p : ℤ) - 1).natAbs = p - 1 := by omega
    rwa [hnat] at hmax
  · have hp2 : 2 ≤ p := hp.two_le
    omega
  · have hp2 : 2 ≤ p := hp.two_le
    have hnat : ((p : ℤ) - 1).natAbs = p - 1 := by omega
    rwa [hnat]

/-- The unproved smooth-predecessor claim on $(2x, 5x]$: for every $0 < \delta < 1 / 4$ and every
$\eta > 0$, there exists $x_0 \ge 1$ such that for all $x \ge x_0$, there are at least
$x^{1 - \eta}$ primes $p \in (2x, 5x]$ whose predecessor $p - 1$ is $x^\delta$-smooth. -/
def WeightedDilationPredecessorClaim : Prop :=
  ∀ δ : ℝ, 0 < δ → δ < 1 / 4 → ∀ η : ℝ, 0 < η → ∃ x₀ : ℝ, 1 ≤ x₀ ∧ ∀ x : ℝ, x₀ ≤ x →
    x ^ (1 - η) ≤ ((Nat.smoothShiftedPrimesIoc 1 (2 * x) (5 * x) (x ^ δ)).card : ℝ)

/-- Explicit definition of `Papers.arxiv_2610_15674.WeightedDilationPredecessorClaim`. -/
theorem weightedDilationPredecessorClaim_def :
    WeightedDilationPredecessorClaim =
      (∀ δ : ℝ, 0 < δ → δ < 1 / 4 → ∀ η : ℝ, 0 < η → ∃ x₀ : ℝ, 1 ≤ x₀ ∧ ∀ x : ℝ, x₀ ≤ x →
        x ^ (1 - η) ≤ ((Nat.smoothShiftedPrimesIoc 1 (2 * x) (5 * x) (x ^ δ)).card : ℝ)) :=
  rfl

/-- Equivalence characterization of `Papers.arxiv_2610_15674.WeightedDilationPredecessorClaim`. -/
@[simp, grind =]
theorem weightedDilationPredecessorClaim_iff :
    WeightedDilationPredecessorClaim ↔
      ∀ δ : ℝ, 0 < δ → δ < 1 / 4 → ∀ η : ℝ, 0 < η → ∃ x₀ : ℝ, 1 ≤ x₀ ∧ ∀ x : ℝ, x₀ ≤ x →
        x ^ (1 - η) ≤ ((Nat.smoothShiftedPrimesIoc 1 (2 * x) (5 * x) (x ^ δ)).card : ℝ) :=
  Iff.rfl

/-- `Filter.atTop` characterization of `WeightedDilationPredecessorClaim`. -/
theorem weightedDilationPredecessorClaim_iff_eventually :
    WeightedDilationPredecessorClaim ↔
      ∀ δ : ℝ, 0 < δ → δ < 1 / 4 → ∀ η : ℝ, 0 < η → ∀ᶠ x : ℝ in Filter.atTop,
        x ^ (1 - η) ≤ ((Nat.smoothShiftedPrimesIoc 1 (2 * x) (5 * x) (x ^ δ)).card : ℝ) := by
  simp only [WeightedDilationPredecessorClaim, exists_one_le_forall_iff_eventually]

/-- Greatest-prime-factor ($P^+(p - 1) \le x^\delta$) characterization of
`Papers.arxiv_2610_15674.WeightedDilationPredecessorClaim`. -/
theorem weightedDilationPredecessorClaim_iff_maxPrimeFac :
    WeightedDilationPredecessorClaim ↔
      ∀ δ : ℝ, 0 < δ → δ < 1 / 4 → ∀ η : ℝ, 0 < η → ∃ x₀ : ℝ, 1 ≤ x₀ ∧ ∀ x : ℝ, x₀ ≤ x →
        x ^ (1 - η) ≤
          (((Finset.Iic ⌊5 * x⌋₊).filter fun p : ℕ ↦
            p.Prime ∧ 2 * x < (p : ℝ) ∧ (((p - 1).maxPrimeFac : ℕ) : ℝ) ≤ x ^ δ).card : ℝ) := by
  rw [weightedDilationPredecessorClaim_iff]
  refine forall_congr' fun δ ↦ imp_congr_right fun hδ ↦ forall_congr' fun _ ↦
    forall_congr' fun η ↦ forall_congr' fun _ ↦ exists_congr fun x₀ ↦
      and_congr_right fun hx₀ ↦ forall_congr' fun x ↦ imp_congr_right fun hx ↦ ?_
  rw [smoothShiftedPrimesIoc_one_eq_filter_maxPrimeFac (2 * x) (5 * x)
    (Real.one_le_rpow (hx₀.trans hx) hδ.le)]

/-- Erdős's dyadic smooth shifted primes conjecture at shift $a = 1$ implies
`Papers.arxiv_2610_15674.WeightedDilationPredecessorClaim`. -/
theorem weightedDilationPredecessorClaim_of_smoothShiftedPrimesConjectureFor
    (h : Nat.SmoothShiftedPrimesConjectureFor 1) :
    WeightedDilationPredecessorClaim := by
  intro δ hδ _ η hη
  obtain ⟨x₀, hx₀, hx⟩ := h.exists_card_smoothShiftedPrimesIoc_ge
    (c₁ := 2) (c₂ := 5) (c₀ := 0) (by norm_num) (by norm_num) le_rfl hδ hη
  refine ⟨x₀, hx₀, fun x hxx₀ ↦ ?_⟩
  simpa only [add_zero] using hx x hxx₀

/-- `WeightedDilationPredecessorClaim` implies Erdős's cumulative smooth shifted primes
conjecture at shift $a = 1$. -/
theorem WeightedDilationPredecessorClaim.smoothShiftedPrimesUpToConjectureFor
    (h : WeightedDilationPredecessorClaim) :
    Nat.SmoothShiftedPrimesUpToConjectureFor 1 := by
  rw [Nat.smoothShiftedPrimesUpToConjectureFor_iff_lt_and_mul (δ₀ := 1 / 4) (c := 5)
    (by norm_num) (by norm_num)]
  intro δ hδ hδ_lt η hη
  obtain ⟨y₀, hy₀, hy⟩ := h δ hδ hδ_lt η hη
  refine ⟨y₀, hy₀, fun y hyy₀ ↦ (hy y hyy₀).trans (Nat.cast_le.mpr (Finset.card_le_card ?_))⟩
  exact Nat.smoothShiftedPrimesIoc_subset_smoothShiftedPrimesUpTo 1 (2 * y) (5 * y) (y ^ δ)

end PredecessorClaim

/-! ### Hypothesis `A⁺` and `SmoothSuccessorHypWeak` -/

section HypothesisAPlus

/-- `Nat.smoothShiftedPrimesUpTo (-1) X z` coincides with the filtered set of primes
$p \le \lfloor X \rfloor_+$ such that every prime factor of $p + 1$ is at most $z$. -/
theorem smoothShiftedPrimesUpTo_neg_one_eq_filter_primeFactors (X z : ℝ) :
    Nat.smoothShiftedPrimesUpTo (-1) X z =
      (Finset.Iic ⌊X⌋₊).filter fun p : ℕ ↦
        p.Prime ∧ ∀ q ∈ (p + (1 : ℕ)).primeFactors, ((q : ℕ) : ℝ) ≤ z := by
  ext p
  rw [Nat.mem_smoothShiftedPrimesUpTo_neg_one, Finset.mem_filter]
  exact ⟨fun ⟨hp, hpX, hq⟩ ↦ ⟨(prime_mem_Iic_floor_iff hp).mpr hpX, hp, hq⟩,
    fun ⟨hp_fl, hp, hq⟩ ↦ ⟨hp, (prime_mem_Iic_floor_iff hp).mp hp_fl, hq⟩⟩

/-- `Nat.smoothShiftedPrimesUpTo (-1) X z` coincides with the filtered set of primes
$p \le \lfloor X \rfloor_+$ whose successor $p + 1$ has greatest prime factor at most $z$. -/
theorem smoothShiftedPrimesUpTo_neg_one_eq_filter_maxPrimeFac (X z : ℝ) :
    Nat.smoothShiftedPrimesUpTo (-1) X z =
      (Finset.Iic ⌊X⌋₊).filter fun p : ℕ ↦
        p.Prime ∧ (((p + 1).maxPrimeFac : ℕ) : ℝ) ≤ z := by
  ext p
  rw [Nat.mem_smoothShiftedPrimesUpTo_neg_one_iff_maxPrimeFac, Finset.mem_filter]
  exact ⟨fun ⟨hp, hpX, hmax⟩ ↦ ⟨(prime_mem_Iic_floor_iff hp).mpr hpX, hp, hmax⟩,
    fun ⟨hp_fl, hp, hmax⟩ ↦ ⟨hp, (prime_mem_Iic_floor_iff hp).mp hp_fl, hmax⟩⟩

/-- **Hypothesis $\mathrm{A}^+$**: for every $0 < \delta < 1 / 4$ and every $\eta > 0$, there
exists $y_0 \ge 1$ such that for every real $y \ge y_0$, there are at least $y^{1 - \eta}$ primes
$p \le 5y$ whose successor $p + 1$ is $y^\delta$-smooth. -/
def HypothesisAPlus : Prop :=
  ∀ δ : ℝ, 0 < δ → δ < 1 / 4 → ∀ η : ℝ, 0 < η → ∃ y₀ : ℝ, 1 ≤ y₀ ∧ ∀ y : ℝ, y₀ ≤ y →
    y ^ (1 - η) ≤ ((Nat.smoothShiftedPrimesUpTo (-1) (5 * y) (y ^ δ)).card : ℝ)

/-- Explicit definition of `Papers.arxiv_2610_15674.HypothesisAPlus`. -/
theorem hypothesisAPlus_def :
    HypothesisAPlus =
      (∀ δ : ℝ, 0 < δ → δ < 1 / 4 → ∀ η : ℝ, 0 < η → ∃ y₀ : ℝ, 1 ≤ y₀ ∧ ∀ y : ℝ, y₀ ≤ y →
        y ^ (1 - η) ≤ ((Nat.smoothShiftedPrimesUpTo (-1) (5 * y) (y ^ δ)).card : ℝ)) :=
  rfl

/-- Equivalence characterization of `Papers.arxiv_2610_15674.HypothesisAPlus`. -/
@[simp, grind =]
theorem hypothesisAPlus_iff :
    HypothesisAPlus ↔
      ∀ δ : ℝ, 0 < δ → δ < 1 / 4 → ∀ η : ℝ, 0 < η → ∃ y₀ : ℝ, 1 ≤ y₀ ∧ ∀ y : ℝ, y₀ ≤ y →
        y ^ (1 - η) ≤ ((Nat.smoothShiftedPrimesUpTo (-1) (5 * y) (y ^ δ)).card : ℝ) :=
  Iff.rfl

/-- `Filter.atTop` characterization of `Papers.arxiv_2610_15674.HypothesisAPlus`. -/
theorem hypothesisAPlus_iff_eventually :
    HypothesisAPlus ↔
      ∀ δ : ℝ, 0 < δ → δ < 1 / 4 → ∀ η : ℝ, 0 < η → ∀ᶠ y : ℝ in Filter.atTop,
        y ^ (1 - η) ≤ ((Nat.smoothShiftedPrimesUpTo (-1) (5 * y) (y ^ δ)).card : ℝ) := by
  simp only [HypothesisAPlus, exists_one_le_forall_iff_eventually]

/-- Greatest-prime-factor ($P^+(p + 1) \le y^\delta$) characterization of
`Papers.arxiv_2610_15674.HypothesisAPlus`. -/
theorem hypothesisAPlus_iff_maxPrimeFac :
    HypothesisAPlus ↔
      ∀ δ : ℝ, 0 < δ → δ < 1 / 4 → ∀ η : ℝ, 0 < η → ∃ y₀ : ℝ, 1 ≤ y₀ ∧ ∀ y : ℝ, y₀ ≤ y →
        y ^ (1 - η) ≤
          (((Finset.Iic ⌊5 * y⌋₊).filter fun p : ℕ ↦
            p.Prime ∧ (((p + 1).maxPrimeFac : ℕ) : ℝ) ≤ y ^ δ).card : ℝ) := by
  simp only [hypothesisAPlus_iff, smoothShiftedPrimesUpTo_neg_one_eq_filter_maxPrimeFac]

/-- `HypothesisAPlus` is equivalent to Erdős's cumulative smooth shifted primes conjecture
at shift $a = -1$. -/
theorem hypothesisAPlus_iff_smoothShiftedPrimesUpToConjectureFor :
    HypothesisAPlus ↔ Nat.SmoothShiftedPrimesUpToConjectureFor (-1) :=
  (Nat.smoothShiftedPrimesUpToConjectureFor_iff_lt_and_mul (a := -1) (δ₀ := 1 / 4) (c := 5)
    (by norm_num) (by norm_num)).symm

/-- Erdős's dyadic smooth shifted primes conjecture at shift $a = -1$ implies
`Papers.arxiv_2610_15674.HypothesisAPlus`. -/
theorem hypothesisAPlus_of_smoothShiftedPrimesConjectureFor
    (h : Nat.SmoothShiftedPrimesConjectureFor (-1)) :
    HypothesisAPlus :=
  hypothesisAPlus_iff_smoothShiftedPrimesUpToConjectureFor.mpr
    h.smoothShiftedPrimesUpToConjectureFor

/-- Smooth-successor hypothesis formulated directly in terms of prime factors of $p + 1$ for primes
$p \le \lfloor 5y \rfloor_+$ without restricting the threshold $y_0$ to satisfy $y_0 \ge 1$. -/
def SmoothSuccessorHypWeak : Prop :=
  ∀ δ : ℝ, 0 < δ → δ < 1 / 4 → ∀ η : ℝ, 0 < η → ∃ y₀ : ℝ, ∀ y : ℝ, y₀ ≤ y →
    y ^ (1 - η) ≤
      (((Finset.Iic ⌊5 * y⌋₊).filter fun p : ℕ ↦
        p.Prime ∧ ∀ q ∈ (p + (1 : ℕ)).primeFactors, ((q : ℕ) : ℝ) ≤ y ^ δ).card : ℝ)

/-- Explicit definition of `Papers.arxiv_2610_15674.SmoothSuccessorHypWeak`. -/
theorem smoothSuccessorHypWeak_def :
    SmoothSuccessorHypWeak =
      (∀ δ : ℝ, 0 < δ → δ < 1 / 4 → ∀ η : ℝ, 0 < η → ∃ y₀ : ℝ, ∀ y : ℝ, y₀ ≤ y →
        y ^ (1 - η) ≤
          (((Finset.Iic ⌊5 * y⌋₊).filter fun p : ℕ ↦
            p.Prime ∧ ∀ q ∈ (p + (1 : ℕ)).primeFactors, ((q : ℕ) : ℝ) ≤ y ^ δ).card : ℝ)) :=
  rfl

/-- Equivalence characterization of `Papers.arxiv_2610_15674.SmoothSuccessorHypWeak`. -/
@[simp, grind =]
theorem smoothSuccessorHypWeak_iff :
    SmoothSuccessorHypWeak ↔
      ∀ δ : ℝ, 0 < δ → δ < 1 / 4 → ∀ η : ℝ, 0 < η → ∃ y₀ : ℝ, ∀ y : ℝ, y₀ ≤ y →
        y ^ (1 - η) ≤
          (((Finset.Iic ⌊5 * y⌋₊).filter fun p : ℕ ↦
            p.Prime ∧ ∀ q ∈ (p + (1 : ℕ)).primeFactors, ((q : ℕ) : ℝ) ≤ y ^ δ).card : ℝ) :=
  Iff.rfl

/-- Exact equivalence between `HypothesisAPlus` and `SmoothSuccessorHypWeak`. -/
theorem hypothesisAPlus_iff_smoothSuccessorHypWeak :
    HypothesisAPlus ↔ SmoothSuccessorHypWeak := by
  simp only [hypothesisAPlus_iff, smoothSuccessorHypWeak_iff,
    smoothShiftedPrimesUpTo_neg_one_eq_filter_primeFactors]
  refine forall₄_congr fun _ _ _ _ ↦ forall_congr' fun _ ↦
    ⟨fun ⟨y₀, _, hy₀⟩ ↦ ⟨y₀, hy₀⟩, fun ⟨y₀, hy₀⟩ ↦
      ⟨max 1 y₀, le_max_left 1 y₀, fun y hy ↦ hy₀ y ((le_max_right 1 y₀).trans hy)⟩⟩

end HypothesisAPlus

/-! ### Smooth Successor Claim on `(2x - 2, 5x]` -/

section SuccessorClaim

/-- `Nat.smoothShiftedPrimesIoc (-1) X₁ X₂ z` coincides with the filtered set of primes
$p \in (X_1, X_2]$ whose successor $p + 1$ has greatest prime factor at most $z$. -/
theorem smoothShiftedPrimesIoc_neg_one_eq_filter_maxPrimeFac (X₁ X₂ z : ℝ) :
    Nat.smoothShiftedPrimesIoc (-1) X₁ X₂ z =
      (Finset.Iic ⌊X₂⌋₊).filter fun p : ℕ ↦
        p.Prime ∧ X₁ < (p : ℝ) ∧ (((p + 1).maxPrimeFac : ℕ) : ℝ) ≤ z := by
  ext p
  rw [Nat.mem_smoothShiftedPrimesIoc_neg_one_iff_maxPrimeFac, Finset.mem_filter]
  exact ⟨fun ⟨hp, hpX₁, hpX₂, hmax⟩ ↦ ⟨(prime_mem_Iic_floor_iff hp).mpr hpX₂, hp, hpX₁, hmax⟩,
    fun ⟨hp_fl, hp, hpX₁, hmax⟩ ↦ ⟨hp, hpX₁, (prime_mem_Iic_floor_iff hp).mp hp_fl, hmax⟩⟩

/-- The smooth-successor claim on $(2x - 2, 5x]$: for every $0 < \delta < 1 / 4$ and every
$\eta > 0$, there exists $x_0 \ge 1$ such that for all $x \ge x_0$, there are at least
$x^{1 - \eta}$ primes $p \in (2x - 2, 5x]$ whose successor $p + 1$ is $x^\delta$-smooth. -/
def WeightedDilationSuccessorClaim : Prop :=
  ∀ δ : ℝ, 0 < δ → δ < 1 / 4 → ∀ η : ℝ, 0 < η → ∃ x₀ : ℝ, 1 ≤ x₀ ∧ ∀ x : ℝ, x₀ ≤ x →
    x ^ (1 - η) ≤ ((Nat.smoothShiftedPrimesIoc (-1) (2 * x - 2) (5 * x) (x ^ δ)).card : ℝ)

/-- Explicit definition of `Papers.arxiv_2610_15674.WeightedDilationSuccessorClaim`. -/
theorem weightedDilationSuccessorClaim_def :
    WeightedDilationSuccessorClaim =
      (∀ δ : ℝ, 0 < δ → δ < 1 / 4 → ∀ η : ℝ, 0 < η → ∃ x₀ : ℝ, 1 ≤ x₀ ∧ ∀ x : ℝ, x₀ ≤ x →
        x ^ (1 - η) ≤
          ((Nat.smoothShiftedPrimesIoc (-1) (2 * x - 2) (5 * x) (x ^ δ)).card : ℝ)) :=
  rfl

/-- Equivalence characterization of `Papers.arxiv_2610_15674.WeightedDilationSuccessorClaim`. -/
@[simp, grind =]
theorem weightedDilationSuccessorClaim_iff :
    WeightedDilationSuccessorClaim ↔
      ∀ δ : ℝ, 0 < δ → δ < 1 / 4 → ∀ η : ℝ, 0 < η → ∃ x₀ : ℝ, 1 ≤ x₀ ∧ ∀ x : ℝ, x₀ ≤ x →
        x ^ (1 - η) ≤
          ((Nat.smoothShiftedPrimesIoc (-1) (2 * x - 2) (5 * x) (x ^ δ)).card : ℝ) :=
  Iff.rfl

/-- `Filter.atTop` characterization of `Papers.arxiv_2610_15674.WeightedDilationSuccessorClaim`. -/
theorem weightedDilationSuccessorClaim_iff_eventually :
    WeightedDilationSuccessorClaim ↔
      ∀ δ : ℝ, 0 < δ → δ < 1 / 4 → ∀ η : ℝ, 0 < η → ∀ᶠ x : ℝ in Filter.atTop,
        x ^ (1 - η) ≤
          ((Nat.smoothShiftedPrimesIoc (-1) (2 * x - 2) (5 * x) (x ^ δ)).card : ℝ) := by
  simp only [WeightedDilationSuccessorClaim, exists_one_le_forall_iff_eventually]

/-- Greatest-prime-factor ($P^+(p + 1) \le x^\delta$) characterization of
`Papers.arxiv_2610_15674.WeightedDilationSuccessorClaim`. -/
theorem weightedDilationSuccessorClaim_iff_maxPrimeFac :
    WeightedDilationSuccessorClaim ↔
      ∀ δ : ℝ, 0 < δ → δ < 1 / 4 → ∀ η : ℝ, 0 < η → ∃ x₀ : ℝ, 1 ≤ x₀ ∧ ∀ x : ℝ, x₀ ≤ x →
        x ^ (1 - η) ≤
          (((Finset.Iic ⌊5 * x⌋₊).filter fun p : ℕ ↦
            p.Prime ∧ 2 * x - 2 < (p : ℝ) ∧
              (((p + 1).maxPrimeFac : ℕ) : ℝ) ≤ x ^ δ).card : ℝ) := by
  simp only [weightedDilationSuccessorClaim_iff,
    smoothShiftedPrimesIoc_neg_one_eq_filter_maxPrimeFac]

/-- Erdős's dyadic smooth shifted primes conjecture at shift $a = -1$ implies
`Papers.arxiv_2610_15674.WeightedDilationSuccessorClaim`. -/
theorem weightedDilationSuccessorClaim_of_smoothShiftedPrimesConjectureFor
    (h : Nat.SmoothShiftedPrimesConjectureFor (-1)) :
    WeightedDilationSuccessorClaim := by
  intro δ hδ _ η hη
  obtain ⟨x₀, hx₀, hx⟩ := h.exists_card_smoothShiftedPrimesIoc_ge
    (c₁ := 2) (c₂ := 5) (c₀ := -2) (by norm_num) (by norm_num) (by norm_num) hδ hη
  refine ⟨x₀, hx₀, fun x hxx₀ ↦ ?_⟩
  simpa only [← sub_eq_add_neg] using hx x hxx₀

/-- Unconditional implication: `Papers.arxiv_2610_15674.WeightedDilationSuccessorClaim` implies
`Papers.arxiv_2610_15674.HypothesisAPlus`. -/
theorem WeightedDilationSuccessorClaim.hypothesisAPlus (h : WeightedDilationSuccessorClaim) :
    HypothesisAPlus := by
  intro δ hδ hδ_lt η hη
  obtain ⟨y₀, hy₀, hy⟩ := h δ hδ hδ_lt η hη
  refine ⟨y₀, hy₀, fun y hyy₀ ↦ (hy y hyy₀).trans (Nat.cast_le.mpr (Finset.card_le_card ?_))⟩
  exact Nat.smoothShiftedPrimesIoc_subset_smoothShiftedPrimesUpTo (-1) (2 * y - 2) (5 * y) (y ^ δ)

/-- `WeightedDilationSuccessorClaim` implies Erdős's cumulative smooth shifted primes
conjecture at shift $a = -1$. -/
theorem WeightedDilationSuccessorClaim.smoothShiftedPrimesUpToConjectureFor
    (h : WeightedDilationSuccessorClaim) :
    Nat.SmoothShiftedPrimesUpToConjectureFor (-1) :=
  hypothesisAPlus_iff_smoothShiftedPrimesUpToConjectureFor.mp h.hypothesisAPlus

end SuccessorClaim

/-! ### Equal-Divisor-Sum Pair-Count Bridges and Inclusive Cutoff Equivalence -/

section EqualSigmaBridges

/-- Explicit filtered-product cardinality formula for `Nat.equalSigmaCoprimeCount`. -/
theorem equalSigmaCoprimeCount_eq_filter_card (x : ℕ) :
    Nat.equalSigmaCoprimeCount x =
      ((Finset.Ico 1 x ×ˢ Finset.Ico 1 x).filter fun p ↦
        p.1 < p.2 ∧ Nat.Coprime p.1 p.2 ∧
          ArithmeticFunction.sigma 1 p.1 = ArithmeticFunction.sigma 1 p.2).card := by
  rw [Nat.equalSigmaCoprimeCount_def, Nat.equalSigmaCoprimePairs_def]

/-- Integer-to-real ceiling transfer: if $\varepsilon < 1$ and $h(n) > n^{2 - \varepsilon}$ holds
for every integer $n \ge X$, then $h(x) > x^{2 - \varepsilon}$ holds for every real
$x \ge \max(X, 1)$ via $h(x) = h(\lceil x \rceil_+) > \lceil x \rceil_+^{2 - \varepsilon} \ge
x^{2 - \varepsilon}$. -/
theorem real_rpow_lt_equalSigmaCoprimeCountReal_of_nat {ε X x : ℝ} (hε : ε < 1)
    (hnat : ∀ n : ℕ, X ≤ (n : ℝ) → (n : ℝ) ^ (2 - ε) < (Nat.equalSigmaCoprimeCount n : ℝ))
    (hx : max X 1 ≤ x) :
    x ^ (2 - ε) < (Nat.equalSigmaCoprimeCountReal x : ℝ) := by
  have hx1 : 1 ≤ x := (le_max_right X 1).trans hx
  have hxX : X ≤ (⌈x⌉₊ : ℝ) := ((le_max_left X 1).trans hx).trans (Nat.le_ceil x)
  have hpow : x ^ (2 - ε) ≤ (⌈x⌉₊ : ℝ) ^ (2 - ε) :=
    Real.rpow_le_rpow (zero_le_one.trans hx1) (Nat.le_ceil x) (by linarith)
  rw [Nat.equalSigmaCoprimeCountReal_eq_ceil]
  exact hpow.trans_lt (hnat ⌈x⌉₊ hxX)

/-- Squarefree integer-to-real ceiling transfer: if $\varepsilon < 1$ and
$h^{\mathrm{sf}}(n) > n^{2 - \varepsilon}$ holds for every integer $n \ge X$, then
$h^{\mathrm{sf}}(x) > x^{2 - \varepsilon}$ holds for every real $x \ge \max(X, 1)$. -/
theorem real_rpow_lt_squarefreeEqualSigmaCoprimeCountReal_of_nat {ε X x : ℝ} (hε : ε < 1)
    (hnat : ∀ n : ℕ, X ≤ (n : ℝ) →
      (n : ℝ) ^ (2 - ε) < (Nat.squarefreeEqualSigmaCoprimeCount n : ℝ))
    (hx : max X 1 ≤ x) :
    x ^ (2 - ε) < (Nat.squarefreeEqualSigmaCoprimeCountReal x : ℝ) := by
  have hx1 : 1 ≤ x := (le_max_right X 1).trans hx
  have hxX : X ≤ (⌈x⌉₊ : ℝ) := ((le_max_left X 1).trans hx).trans (Nat.le_ceil x)
  have hpow : x ^ (2 - ε) ≤ (⌈x⌉₊ : ℝ) ^ (2 - ε) :=
    Real.rpow_le_rpow (zero_le_one.trans hx1) (Nat.le_ceil x) (by linarith)
  rw [Nat.squarefreeEqualSigmaCoprimeCountReal_eq_ceil]
  exact hpow.trans_lt (hnat ⌈x⌉₊ hxX)

/-- `Nat.ErdosProblem824` is equivalent to the integer-cutoff bound restricted to exponents
$0 < \varepsilon < 1$. -/
theorem erdosProblem824_iff_nat_of_lt_one :
    Nat.ErdosProblem824 ↔
      ∀ ε : ℝ, 0 < ε → ε < 1 → ∃ X : ℝ, ∀ n : ℕ, X ≤ (n : ℝ) →
        (n : ℝ) ^ (2 - ε) < (Nat.equalSigmaCoprimeCount n : ℝ) := by
  constructor
  · intro h ε hε _
    exact Nat.erdosProblem824_iff_nat.mp h ε hε
  · intro h
    rw [Nat.erdosProblem824_iff]
    intro ε hε
    set ε' : ℝ := min ε (1 / 2)
    have hε'_pos : 0 < ε' := lt_min hε (by norm_num)
    have hε'_lt : ε' < 1 := (min_le_right ε (1 / 2)).trans_lt (by norm_num)
    obtain ⟨X, hX⟩ := h ε' hε'_pos hε'_lt
    refine ⟨max X 1, fun x hx ↦ ?_⟩
    have hx1 : 1 ≤ x := (le_max_right X 1).trans hx
    have hpow : x ^ (2 - ε) ≤ x ^ (2 - ε') :=
      Real.rpow_le_rpow_of_exponent_le hx1 (by have : ε' ≤ ε := min_le_left _ _; linarith)
    exact hpow.trans_lt (real_rpow_lt_equalSigmaCoprimeCountReal_of_nat hε'_lt hX hx)

/-- Pollack and Pomerance's inclusive count of coprime integer pairs $(a, b)$ with
$1 \le a < b \le x$ and $\sigma_1(a) = \sigma_1(b)$. -/
noncomputable def equalSigmaCoprimeCountIccReal (x : ℝ) : ℕ :=
  ((Finset.Icc 1 ⌊x⌋₊ ×ˢ Finset.Icc 1 ⌊x⌋₊).filter fun p ↦
    p.1 < p.2 ∧ p.1.Coprime p.2 ∧
      ArithmeticFunction.sigma 1 p.1 = ArithmeticFunction.sigma 1 p.2).card

/-- Explicit definition of `Papers.arxiv_2610_15674.equalSigmaCoprimeCountIccReal`. -/
theorem equalSigmaCoprimeCountIccReal_def (x : ℝ) :
    equalSigmaCoprimeCountIccReal x =
      ((Finset.Icc 1 ⌊x⌋₊ ×ˢ Finset.Icc 1 ⌊x⌋₊).filter fun p ↦
        p.1 < p.2 ∧ p.1.Coprime p.2 ∧
          ArithmeticFunction.sigma 1 p.1 = ArithmeticFunction.sigma 1 p.2).card :=
  rfl

/-- Floor-successor reduction: counting coprime equal-$\sigma_1$ pairs with $1 \le a < b \le x$
equals `Nat.equalSigmaCoprimeCount (⌊x⌋₊ + 1)`. -/
theorem equalSigmaCoprimeCountIccReal_eq_floor_add_one (x : ℝ) :
    equalSigmaCoprimeCountIccReal x = Nat.equalSigmaCoprimeCount (⌊x⌋₊ + 1) := by
  have hIcc : Finset.Icc 1 ⌊x⌋₊ = Finset.Ico 1 (⌊x⌋₊ + 1) := by
    ext m
    simp only [Finset.mem_Icc, Finset.mem_Ico, Nat.lt_succ_iff]
  rw [equalSigmaCoprimeCountIccReal_def, hIcc, equalSigmaCoprimeCount_eq_filter_card]

/-- At an integer cutoff $x = n \in \mathbb{N}$, `equalSigmaCoprimeCountIccReal n` equals
`Nat.equalSigmaCoprimeCount (n + 1)`. -/
@[simp, grind =]
theorem equalSigmaCoprimeCountIccReal_natCast (n : ℕ) :
    equalSigmaCoprimeCountIccReal n = Nat.equalSigmaCoprimeCount (n + 1) := by
  rw [equalSigmaCoprimeCountIccReal_eq_floor_add_one, Nat.floor_natCast]

/-- Lower sandwich bound: `Nat.equalSigmaCoprimeCountReal x ≤ equalSigmaCoprimeCountIccReal x` for
every $x \in \mathbb{R}$. -/
theorem equalSigmaCoprimeCountReal_le_equalSigmaCoprimeCountIccReal (x : ℝ) :
    Nat.equalSigmaCoprimeCountReal x ≤ equalSigmaCoprimeCountIccReal x := by
  rw [Nat.equalSigmaCoprimeCountReal_eq_ceil, equalSigmaCoprimeCountIccReal_eq_floor_add_one]
  apply Nat.equalSigmaCoprimeCount_mono
  rcases le_or_gt x 0 with hx | hx
  · simp [Nat.ceil_eq_zero.mpr hx]
  · exact Nat.ceil_le.mpr (by exact_mod_cast (Nat.lt_floor_add_one x).le)

/-- Upper sandwich bound: `equalSigmaCoprimeCountIccReal x ≤ Nat.equalSigmaCoprimeCountReal (x + 1)`
for every $x \in \mathbb{R}$. -/
theorem equalSigmaCoprimeCountIccReal_le_equalSigmaCoprimeCountReal_add_one (x : ℝ) :
    equalSigmaCoprimeCountIccReal x ≤ Nat.equalSigmaCoprimeCountReal (x + 1) := by
  rcases lt_or_ge x 0 with hx | hx
  · have hfl : ⌊x⌋₊ = 0 := Nat.floor_of_nonpos hx.le
    simp [equalSigmaCoprimeCountIccReal_def, hfl]
  · rw [equalSigmaCoprimeCountIccReal_eq_floor_add_one, Nat.equalSigmaCoprimeCountReal_eq_ceil]
    apply Nat.equalSigmaCoprimeCount_mono
    have hle : ((⌊x⌋₊ + 1 : ℕ) : ℝ) ≤ x + 1 := by
      push_cast
      linarith [Nat.floor_le hx]
    exact Nat.cast_le.mp (hle.trans (Nat.le_ceil (x + 1)))

/-- Exact evaluation `equalSigmaCoprimeCountIccReal 10 = 0`: no coprime pair with
$1 \le a < b \le 10$ has equal divisor sums. -/
theorem equalSigmaCoprimeCountIccReal_ten : equalSigmaCoprimeCountIccReal 10 = 0 := by
  simpa using equalSigmaCoprimeCountIccReal_natCast 10 |>.trans Nat.equalSigmaCoprimeCount_eleven

/-- Exact evaluation `equalSigmaCoprimeCountIccReal 11 = 1`, witnessed by $(6, 11)$ with
$\sigma_1(6) = \sigma_1(11) = 12$. -/
theorem equalSigmaCoprimeCountIccReal_eleven : equalSigmaCoprimeCountIccReal 11 = 1 := by
  simpa using equalSigmaCoprimeCountIccReal_natCast 11 |>.trans Nat.equalSigmaCoprimeCount_twelve

/-- Separation witness at $x = 11$: the strict count $b < 11$ is $0$ whereas Pollack and
Pomerance's inclusive count $b \le 11$ is $1$. -/
theorem equalSigmaCoprimeCountReal_lt_equalSigmaCoprimeCountIccReal_eleven :
    Nat.equalSigmaCoprimeCountReal 11 < equalSigmaCoprimeCountIccReal 11 := by
  have hstrict : Nat.equalSigmaCoprimeCountReal 11 = 0 := by
    simpa using (Nat.equalSigmaCoprimeCountReal_natCast 11).trans Nat.equalSigmaCoprimeCount_eleven
  rw [hstrict, equalSigmaCoprimeCountIccReal_eleven]
  exact Nat.zero_lt_one

/-- Equivalence between `Nat.ErdosProblem824` and the explicit cutoff lower bound for Pollack and
Pomerance's inclusive count `equalSigmaCoprimeCountIccReal`. -/
theorem erdosProblem824_iff_equalSigmaCoprimeCountIccReal :
    Nat.ErdosProblem824 ↔
      ∀ ε : ℝ, 0 < ε → ∃ X : ℝ, ∀ x : ℝ, X ≤ x →
        x ^ (2 - ε) < (equalSigmaCoprimeCountIccReal x : ℝ) := by
  constructor
  · intro h ε hε
    obtain ⟨X, hX⟩ := Nat.erdosProblem824_iff.mp h ε hε
    exact ⟨X, fun x hx ↦ (hX x hx).trans_le
      (Nat.cast_le.mpr (equalSigmaCoprimeCountReal_le_equalSigmaCoprimeCountIccReal x))⟩
  · intro h
    rw [Nat.erdosProblem824_iff]
    intro ε hε
    set ε' : ℝ := min (ε / 2) 1
    have hε'_pos : 0 < ε' := lt_min (half_pos hε) one_pos
    have hdiff : 0 < ε - ε' := by
      have : ε' ≤ ε / 2 := min_le_left _ _
      linarith
    obtain ⟨X₀, hX₀⟩ := h ε' hε'_pos
    set C : ℝ := max ((2 : ℝ) ^ (2 - ε')) 1
    set x₁ : ℝ := C ^ (1 / (ε - ε'))
    refine ⟨max (max x₁ 2) (X₀ + 1), fun x hx ↦ ?_⟩
    have hx_ge₁ : x₁ ≤ x := (le_max_left _ _).trans ((le_max_left _ _).trans hx)
    have hx2 : 2 ≤ x := (le_max_right _ _).trans ((le_max_left _ _).trans hx)
    have hxX₀ : X₀ ≤ x - 1 := by
      have : X₀ + 1 ≤ x := (le_max_right _ _).trans hx
      linarith
    have hx_pos : 0 < x := by linarith
    have hC_ge1 : 1 ≤ C := le_max_right _ _
    have hpow_diff : (2 : ℝ) ^ (2 - ε') ≤ x ^ (ε - ε') := by
      have hC_eq : C = x₁ ^ (ε - ε') := by
        dsimp [x₁]
        rw [← Real.rpow_mul (zero_le_one.trans hC_ge1), one_div_mul_cancel hdiff.ne',
          Real.rpow_one]
      exact (le_max_left _ _).trans
        (hC_eq.trans_le (Real.rpow_le_rpow (by positivity) hx_ge₁ hdiff.le))
    have hx_le_half : x ^ (2 - ε) ≤ (x / 2) ^ (2 - ε') := by
      have hmul : (2 : ℝ) ^ (2 - ε') * x ^ (2 - ε) ≤
          (2 : ℝ) ^ (2 - ε') * (x / 2) ^ (2 - ε') := by
        calc
          (2 : ℝ) ^ (2 - ε') * x ^ (2 - ε)
            ≤ x ^ (ε - ε') * x ^ (2 - ε) :=
              mul_le_mul_of_nonneg_right hpow_diff (Real.rpow_nonneg hx_pos.le _)
          _ = x ^ (2 - ε') := by
              rw [← Real.rpow_add hx_pos]
              ring_nf
          _ = (2 * (x / 2)) ^ (2 - ε') := by ring_nf
          _ = (2 : ℝ) ^ (2 - ε') * (x / 2) ^ (2 - ε') :=
              Real.mul_rpow two_pos.le (by positivity)
      exact le_of_mul_le_mul_left hmul (Real.rpow_pos_of_pos two_pos _)
    have hhalf_le_sub : (x / 2) ^ (2 - ε') ≤ (x - 1) ^ (2 - ε') :=
      Real.rpow_le_rpow (by positivity) (by linarith)
        (by have : ε' ≤ 1 := min_le_right _ _; linarith)
    have hsub_le_real :
        (equalSigmaCoprimeCountIccReal (x - 1) : ℝ) ≤ (Nat.equalSigmaCoprimeCountReal x : ℝ) := by
      simpa only [sub_add_cancel] using Nat.cast_le.mpr
        (equalSigmaCoprimeCountIccReal_le_equalSigmaCoprimeCountReal_add_one (x - 1))
    exact (hx_le_half.trans hhalf_le_sub).trans_lt ((hX₀ (x - 1) hxX₀).trans_le hsub_le_real)

/-- `Filter.atTop` equivalence between `Nat.ErdosProblem824` and Pollack and Pomerance's inclusive
pair count ($1 \le a < b \le x$). -/
theorem erdosProblem824_iff_eventually_equalSigmaCoprimeCountIccReal :
    Nat.ErdosProblem824 ↔
      ∀ ε : ℝ, 0 < ε →
        ∀ᶠ x : ℝ in Filter.atTop, x ^ (2 - ε) < (equalSigmaCoprimeCountIccReal x : ℝ) := by
  simp only [erdosProblem824_iff_equalSigmaCoprimeCountIccReal, Filter.eventually_atTop]

end EqualSigmaBridges

end Papers.arxiv_2610_15674
