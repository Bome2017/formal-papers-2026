module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gorgi Pavlov, "The Banach-Butterfly
   Invariant: Influence-Adaptive Walsh Geometry for Ternary Polynomial Threshold Functions",
   arXiv:2605.01637 (v1), https://arxiv.org/abs/2605.01637. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2605_01637.Defs
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.FieldTheory.Minpoly.Basic
public import Mathlib.NumberTheory.Real.Irrational
public import Mathlib.RingTheory.Algebraic.Defs
import Mathlib.Basic.Complex.Basic
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.FieldTheory.Minpoly.Field
import Mathlib.RingTheory.Polynomial.Eisenstein.Basic
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.SetTheory.Cardinal.Finite

/-!
# Rational Invariant Separation and Multi-Start Fourier Repair Algorithms

Formalizes Sections 5 and 6 (and the degree-$35$ algebraic witness from Section 8.3) of Gorgi
Pavlov, *The Banach-Butterfly Invariant: Influence-Adaptive Walsh Geometry for Ternary Polynomial
Threshold Functions* (`arXiv:2605.01637v1`), proved under standard Lean axioms:

- Dyadic rationality of Walsh–Fourier coefficients $\widehat{f}(S) \in 2^{-n}\mathbb{Z}$ and
  coordinate influences $\mathrm{Inf}_\ell(f) \in 4^{-n}\mathbb{N}$, algebraicity over $\mathbb{Q}$
  of $2^{1 / p_\ell(f)}$, rationality of $\log_2 \mu(f) \in \mathbb{Q}_{\le 0}$, algebraicity and
  minimal-polynomial degree divisibility of $\mu(f)$, and an explicit $3$-variable Boolean function
  whose Banach–Butterfly invariant has minimal-polynomial degree $35$ over $\mathbb{Q}$.
- Representation of $\log_2 \mu(f)$ as a formal rational function of the Fourier coefficients over
  $\mathbb{Q}$, non-polynomiality on every nonempty open subset of Fourier space for $n \ge 1$,
  irrationality of $\mu(f)$ on a single character, and non-rationality of $\mu(f)$ over
  $\mathbb{Q}$ in Fourier data.
- Separation beyond total influence for all $n \ge 2$, explicit $n = 3$ truth-table-$3$ and
  truth-table-$15$ witnesses, and exhaustive $n = 3$ enumeration establishing $576$ ordered pairs
  and $288$ unordered $2$-element pairs of Boolean functions with identical total influence and
  distinct Banach–Butterfly invariant.
- Thresholded Fourier heuristic masks, violation sets and gradients, greedy and deterministic
  multi-start ternary repair with soundness theorems, and Strategy $3$ equivalence with sorted
  Walsh–Fourier rounding via $\delta = 2^n \widehat{f}$.

## Main declarations

- `Papers.arxiv_2605_01637.fourierCoeff_dyadic_int`,
  `Papers.arxiv_2605_01637.fourierCoeff_rat_den_dvd`,
  `Papers.arxiv_2605_01637.coordInf_dyadic_nat`, `Papers.arxiv_2605_01637.coordInf_rat_den_dvd`,
  `Papers.arxiv_2605_01637.butterflyNorm_bbtExp_algebraic`,
  `Papers.arxiv_2605_01637.bbtInvariant_algebraic_and_minpoly_dvd`,
  `Papers.arxiv_2605_01637.deg35Witness`, `Papers.arxiv_2605_01637.isBoolValued_deg35Witness`,
  `Papers.arxiv_2605_01637.log2_bbtInvariant_deg35Witness`,
  `Papers.arxiv_2605_01637.minpoly_natDegree_bbtInvariant_deg35Witness`.
- `Papers.arxiv_2605_01637.coordInfMvPoly`, `Papers.arxiv_2605_01637.log2BbtDenomMvPoly`,
  `Papers.arxiv_2605_01637.log2BbtNumerMvPoly`,
  `Papers.arxiv_2605_01637.one_le_eval_log2BbtDenomMvPoly`,
  `Papers.arxiv_2605_01637.log2_bbtInvariant_eq_mvPolynomial_div`,
  `Papers.arxiv_2605_01637.not_exists_mvPolynomial_log2_bbt`,
  `Papers.arxiv_2605_01637.irrational_bbtInvariant_single_char`,
  `Papers.arxiv_2605_01637.not_exists_rat_mvPolynomial_bbtInvariant`.
- `Papers.arxiv_2605_01637.exists_same_totalInf_ne_bbtInvariant`,
  `Papers.arxiv_2605_01637.fin3TruthTable`,
  `Papers.arxiv_2605_01637.separation_witness_fin3_3_and_15`,
  `Papers.arxiv_2605_01637.boolValuedEquiv`,
  `Papers.arxiv_2605_01637.card_ordered_separation_pairs_fin3`,
  `Papers.arxiv_2605_01637.card_unordered_separation_pairs_fin3`,
  `Papers.arxiv_2605_01637.card_unordered_separation_pairs_fin3_ne_122`.
- `Papers.arxiv_2605_01637.heuristicMask`, `Papers.arxiv_2605_01637.violationSet`,
  `Papers.arxiv_2605_01637.violationSet_eq_empty_iff_isTernaryPTF`,
  `Papers.arxiv_2605_01637.violationGradient`, `Papers.arxiv_2605_01637.fullViolationGradient`,
  `Papers.arxiv_2605_01637.ternaryClip`, `Papers.arxiv_2605_01637.greedyRepairStep`,
  `Papers.arxiv_2605_01637.greedyRepair`, `Papers.arxiv_2605_01637.multiStartRepair`,
  `Papers.arxiv_2605_01637.isTernaryPTF_of_greedyRepair_eq_some`,
  `Papers.arxiv_2605_01637.isTernaryPTF_of_multiStartRepair_eq_some`,
  `Papers.arxiv_2605_01637.fullViolationGradient_eq_two_pow_mul_fourierCoeff`,
  `Papers.arxiv_2605_01637.realSign_fullViolationGradient`,
  `Papers.arxiv_2605_01637.abs_fullViolationGradient_le_iff`.

## Source correspondence

- `bbt_paper.tex` (`arXiv:2605.01637v1`):
  - Proposition 5.1 (`\label{prop:rational}`, L376–389) & Section 8.3 (L594–610):
    `fourierCoeff_dyadic_int`, `fourierCoeff_rat_den_dvd`, `coordInf_dyadic_nat`,
    `coordInf_rat_den_dvd`, `butterflyNorm_bbtExp_algebraic`,
    `bbtInvariant_algebraic_and_minpoly_dvd`, `deg35Witness`,
    `minpoly_natDegree_bbtInvariant_deg35Witness`.
  - Proposition 5.2 (`\label{prop:nonpoly}`, L395–408): `coordInfMvPoly`, `log2BbtDenomMvPoly`,
    `log2BbtNumerMvPoly`, `one_le_eval_log2BbtDenomMvPoly`,
    `log2_bbtInvariant_eq_mvPolynomial_div`, `not_exists_mvPolynomial_log2_bbt`,
    `irrational_bbtInvariant_single_char`, `not_exists_rat_mvPolynomial_bbtInvariant`.
  - Theorem 5.3 (`\label{thm:separation}`, L410–419): `exists_same_totalInf_ne_bbtInvariant`,
    `fin3TruthTable`, `separation_witness_fin3_3_and_15`, `boolValuedEquiv`,
    `card_ordered_separation_pairs_fin3`, `card_unordered_separation_pairs_fin3`.
  - Section 6 (`\label{eq:heuristic}`, L423–491): `heuristicMask`, `violationSet`,
    `violationGradient`,
    `fullViolationGradient`, `ternaryClip`, `greedyRepairStep`, `greedyRepair`, `multiStartRepair`,
    `isTernaryPTF_of_greedyRepair_eq_some`, `isTernaryPTF_of_multiStartRepair_eq_some`,
    `fullViolationGradient_eq_two_pow_mul_fourierCoeff`, `realSign_fullViolationGradient`,
    `abs_fullViolationGradient_le_iff`, `topKSignedMask_fullViolationGradient_eq_fourierCoeff`.

## Formalization Notes

- Theorem 5.3 (`\label{thm:separation}`, L414 of `arXiv:2605.01637v1`) states that at $n = 3$
  there are $122$ pairs of Boolean functions with identical total influence and distinct
  Banach–Butterfly invariants. Across all $256$ Boolean functions on $3$ variables, $I(f) = 1$
  splits into $24$ functions with $\log_2 \mu(f) = -2/3$ and $6$ with $\log_2 \mu(f) = -1/2$
  ($144$ unordered pairs), $I(f) = 2$ splits into $24$ functions with $\log_2 \mu(f) = -7/6$ and
  $6$ with $\log_2 \mu(f) = -1$ ($144$ unordered pairs), and all other total-influence values
  determine $\mu(f)$ uniquely, giving $288$ unordered $2$-element pairs ($576$ ordered pairs).
-/

public section
noncomputable section

namespace Papers.arxiv_2605_01637

open scoped BigOperators
open BooleanFunction
open CommunicationComplexity (boolSign boolSign_false boolSign_true boolSign_not boolSign_mul_self
  boolSign_sq boolSign_eq_one_or_neg_one)

/-! ### Section 5.1: Dyadic Rationality and Algebraicity of BBT Quantities -/

private def boolValToInt {n : ℕ} (f : (Fin n → Bool) → ℝ) (x : Fin n → Bool) : ℤ :=
  by classical exact if f x = 1 then 1 else -1

private lemma cast_boolValToInt {n : ℕ} {f : (Fin n → Bool) → ℝ} (hf : IsBoolValued f)
    (x : Fin n → Bool) : ((boolValToInt f x : ℤ) : ℝ) = f x := by
  classical dsimp [boolValToInt]; rcases hf x with h | h <;> norm_num [h]

private lemma rat_den_dvd_of_eq_int_div_nat {q : ℚ} (z : ℤ) {d : ℕ} (hd : d ≠ 0)
    (hq : q = (z : ℚ) / (d : ℚ)) : q.den ∣ d := by
  have hqd : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.pos.ne'
  have hdn : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hd
  have hrel : (q.num : ℚ) / (q.den : ℚ) = (z : ℚ) / (d : ℚ) := by rw [Rat.num_div_den, hq]
  have hcross : q.num * (d : ℤ) = z * (q.den : ℤ) := by
    exact_mod_cast (div_eq_div_iff hqd hdn).mp hrel
  have hdvd_nat : q.den ∣ (q.num * (d : ℤ)).natAbs := Int.natCast_dvd.mp ⟨z, by linarith⟩
  rw [Int.natAbs_mul, Int.natAbs_natCast] at hdvd_nat
  exact q.reduced.symm.dvd_of_dvd_mul_left hdvd_nat

/-- Every Walsh–Fourier coefficient $\widehat{f}(S)$ of a Boolean-valued function on $n$ bits has
the dyadic form $z / 2^n$ for an integer $z \in \mathbb{Z}$. -/
theorem fourierCoeff_dyadic_int {n : ℕ} {f : (Fin n → Bool) → ℝ} (hf : IsBoolValued f)
    (S : Finset (Fin n)) : ∃ z : ℤ, fourierCoeff f S = (z : ℝ) / (2 : ℝ) ^ n := by
  refine ⟨∑ x ∈ (@Finset.univ (Fin n → Bool) instFintypeBoolCube),
    boolValToInt f x * walshCharInt S x, ?_⟩
  rw [fourierCoeff_def, cubeInner_def, cubeExpect_def, Fintype.card_fin]; congr 1; rw [Int.cast_sum]
  exact Finset.sum_congr rfl fun x _ ↦ by
    rw [Int.cast_mul, cast_boolValToInt hf, cast_walshCharInt]

/-- Every Walsh–Fourier coefficient $\widehat{f}(S)$ of a Boolean-valued function is rational with
reduced denominator dividing $2^n$. -/
theorem fourierCoeff_rat_den_dvd {n : ℕ} {f : (Fin n → Bool) → ℝ} (hf : IsBoolValued f)
    (S : Finset (Fin n)) : ∃ q : ℚ, (q : ℝ) = fourierCoeff f S ∧ q.den ∣ 2 ^ n := by
  obtain ⟨z, hz⟩ := fourierCoeff_dyadic_int hf S
  refine ⟨(z : ℚ) / ((2 ^ n : ℕ) : ℚ), ?_, rat_den_dvd_of_eq_int_div_nat z (by positivity) rfl⟩
  rw [hz]; push_cast; rfl

/-- Every coordinate influence $\mathrm{Inf}_\ell(f)$ of a Boolean-valued function on $n$ bits has
the dyadic form $m / 4^n$ for a natural number $m \in \mathbb{N}$. -/
theorem coordInf_dyadic_nat {n : ℕ} {f : (Fin n → Bool) → ℝ} (hf : IsBoolValued f) (ℓ : Fin n) :
    ∃ m : ℕ, coordInf ℓ f = (m : ℝ) / (4 : ℝ) ^ n := by
  choose z hz using fourierCoeff_dyadic_int hf
  refine ⟨∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) ↦ ℓ ∈ S), (z S).natAbs ^ 2, ?_⟩
  rw [coordInf_eq_sum_fourierCoeff_sq, Nat.cast_sum, div_eq_mul_inv, Finset.sum_mul]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  rw [hz S, div_pow, ← pow_mul, mul_comm n 2, pow_mul, ← div_eq_mul_inv]
  have hsq : ((z S : ℝ)) ^ 2 = (((z S).natAbs ^ 2 : ℕ) : ℝ) := by
    rw [Nat.cast_pow, Nat.cast_natAbs, Int.cast_abs, sq_abs]
  rw [hsq]; norm_num

/-- Every coordinate influence $\mathrm{Inf}_\ell(f)$ of a Boolean-valued function is a
nonnegative rational number with reduced denominator dividing $4^n$. -/
theorem coordInf_rat_den_dvd {n : ℕ} {f : (Fin n → Bool) → ℝ} (hf : IsBoolValued f) (ℓ : Fin n) :
    ∃ q : ℚ, 0 ≤ q ∧ (q : ℝ) = coordInf ℓ f ∧ q.den ∣ 4 ^ n := by
  obtain ⟨m, hm⟩ := coordInf_dyadic_nat hf ℓ
  refine ⟨(m : ℚ) / ((4 ^ n : ℕ) : ℚ), by positivity, by rw [hm]; push_cast; rfl,
    rat_den_dvd_of_eq_int_div_nat (m : ℤ) (by positivity) (by push_cast; rfl)⟩

/-- The layer operator norm $2^{1 / p_\ell(f)}$ is algebraic over $\mathbb{Q}$, and whenever
$p_\ell(f) = q \in \mathbb{Q}$ in lowest terms, $a = |q.\mathrm{num}| > 0$, $b = q.\mathrm{den} >
0$, and $(2^{1 / p_\ell(f)})^a - 2^b = 0$. -/
theorem butterflyNorm_bbtExp_algebraic {n : ℕ} {f : (Fin n → Bool) → ℝ} (hf : IsBoolValued f)
    (ℓ : Fin n) :
    IsAlgebraic ℚ ((2 : ℝ) ^ (1 / bbtExp ℓ f)) ∧
      ∀ q : ℚ, (q : ℝ) = bbtExp ℓ f →
        0 < q.num.natAbs ∧ 0 < q.den ∧
          ((2 : ℝ) ^ (1 / bbtExp ℓ f)) ^ q.num.natAbs - (2 : ℝ) ^ q.den = 0 := by
  have hrel : ∀ q : ℚ, (q : ℝ) = bbtExp ℓ f →
      0 < q.num.natAbs ∧ 0 < q.den ∧
        ((2 : ℝ) ^ (1 / bbtExp ℓ f)) ^ q.num.natAbs - (2 : ℝ) ^ q.den = 0 := fun q hq ↦ by
    have hq_pos : (0 : ℚ) < q := by
      exact_mod_cast (by linarith [(bbtExp_mem_Icc hf ℓ).1] : (0 : ℝ) < (q : ℝ))
    have hnum_pos : 0 < q.num := Rat.num_pos.mpr hq_pos
    have ha_pos : 0 < q.num.natAbs := Int.natAbs_pos.mpr hnum_pos.ne'
    refine ⟨ha_pos, q.pos, ?_⟩
    have ha_ne : (q.num.natAbs : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr ha_pos.ne'
    have hb_ne : (q.den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr q.pos.ne'
    have hq_div : bbtExp ℓ f = (q.num.natAbs : ℝ) / (q.den : ℝ) := by
      rw [← hq, eq_div_iff hb_ne]
      have hmR : (q : ℝ) * (q.den : ℝ) = (q.num : ℝ) := by exact_mod_cast Rat.mul_den_eq_num q
      rw [hmR, ← Int.cast_natCast (R := ℝ) q.num.natAbs]
      exact congr_arg (Int.cast : ℤ → ℝ) (Int.natAbs_of_nonneg hnum_pos.le).symm
    rw [hq_div, one_div_div, ← Real.rpow_natCast, ← Real.rpow_mul two_pos.le,
      div_mul_cancel₀ _ ha_ne, Real.rpow_natCast, sub_self]
  refine ⟨?_, hrel⟩
  obtain ⟨q₀, _, hq₀, _⟩ := coordInf_rat_den_dvd hf ℓ
  let q : ℚ := 1 + q₀
  obtain ⟨ha_pos, _, hpow⟩ := hrel q (by simp [q, bbtExp_apply, hq₀])
  refine ⟨Polynomial.X ^ q.num.natAbs - Polynomial.C ((2 : ℚ) ^ q.den), fun hzero ↦ ?_, ?_⟩
  · have hc := congr_arg (Polynomial.eval 0) hzero
    simp only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C,
      Polynomial.eval_zero, zero_pow ha_pos.ne', zero_sub, neg_eq_zero] at hc
    exact absurd hc (by positivity)
  · simp only [map_sub, map_pow, Polynomial.aeval_X, map_ofNat]; exact hpow

private lemma irreducible_X_pow_sub_two_rat {q : ℕ} (hq : 0 < q) :
    Irreducible ((Polynomial.X : Polynomial ℚ) ^ q - Polynomial.C 2) := by
  let pℤ : Polynomial ℤ := Polynomial.X ^ q - Polynomial.C 2
  have hmonic : pℤ.Monic := Polynomial.monic_X_pow_sub_C (2 : ℤ) hq.ne'
  have hdeg : pℤ.natDegree = q := Polynomial.natDegree_X_pow_sub_C (a := (2 : ℤ)) (n := q)
  let P : Ideal ℤ := Ideal.span {(2 : ℤ)}
  have hprime : P.IsPrime := (Ideal.span_singleton_prime (by norm_num)).mpr Int.prime_two
  have hmem : ∀ {k : ℕ}, k < pℤ.natDegree → pℤ.coeff k ∈ P := fun {k} hk ↦ by
    rw [hdeg] at hk
    simp only [pℤ, Polynomial.coeff_sub, Polynomial.coeff_X_pow, hk.ne, ↓reduceIte,
      Polynomial.coeff_C]
    split_ifs
    · exact Ideal.mem_span_singleton.mpr ⟨-1, by ring⟩
    · simp
  have hnotMem : pℤ.coeff 0 ∉ P ^ 2 := by
    rw [show pℤ.coeff 0 = -2 by simp [pℤ, Polynomial.coeff_X_pow, hq.ne],
      Ideal.span_singleton_pow, Ideal.mem_span_singleton]; omega
  have hirrℤ : Irreducible pℤ :=
    (hmonic.isEisensteinAt_of_mem_of_notMem hprime.ne_top hmem hnotMem).irreducible hprime
      hmonic.isPrimitive (by rw [hdeg]; exact hq)
  have hirrℚ : Irreducible (pℤ.map (Int.castRingHom ℚ)) :=
    (Polynomial.IsPrimitive.Int.irreducible_iff_irreducible_map_cast hmonic.isPrimitive).mp hirrℤ
  have hmap : pℤ.map (Int.castRingHom ℚ) = (Polynomial.X : Polynomial ℚ) ^ q - Polynomial.C 2 := by
    dsimp [pℤ]
    rw [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C]
    norm_num
  rwa [← hmap]

private lemma isIntegral_and_minpoly_natDegree_two_rpow_rat (r : ℚ) :
    IsIntegral ℚ ((2 : ℝ) ^ (r : ℝ)) ∧
      (minpoly ℚ ((2 : ℝ) ^ (r : ℝ))).natDegree = r.den := by
  let q : ℕ := r.den
  have hq : 0 < q := r.pos
  have hq_ne : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
  let β : ℝ := (2 : ℝ) ^ ((1 : ℝ) / (q : ℝ))
  have hβ_pos : 0 < β := Real.rpow_pos_of_pos two_pos _
  have hβ_pow : β ^ q = 2 := by
    dsimp [β]
    rw [← Real.rpow_natCast, ← Real.rpow_mul two_pos.le, one_div_mul_cancel hq_ne, Real.rpow_one]
  let Pℚ : Polynomial ℚ := Polynomial.X ^ q - Polynomial.C 2
  have hP_monic : Pℚ.Monic := Polynomial.monic_X_pow_sub_C (2 : ℚ) hq.ne'
  have hP_aeval : Polynomial.aeval β Pℚ = 0 := by simp [Pℚ, hβ_pow]
  have hβ_int : IsIntegral ℚ β := ⟨Pℚ, hP_monic, hP_aeval⟩
  have hβ_deg : (minpoly ℚ β).natDegree = q := by
    rw [(minpoly.eq_of_irreducible_of_monic (irreducible_X_pow_sub_two_rat hq)
      hP_aeval hP_monic).symm]
    exact Polynomial.natDegree_X_pow_sub_C (a := (2 : ℚ)) (n := q)
  let α : ℝ := (2 : ℝ) ^ (r : ℝ)
  have hα_eq_zpow : α = β ^ r.num := by
    dsimp [α, β]
    have hrmul : (r : ℝ) * (q : ℝ) = (r.num : ℝ) := by exact_mod_cast Rat.mul_den_eq_num r
    have hr : (r : ℝ) = ((1 : ℝ) / (q : ℝ)) * (r.num : ℝ) := by rw [← hrmul]; field_simp [hq_ne]
    rw [hr, Real.rpow_mul two_pos.le, Real.rpow_intCast]
  have hα_zpow_q : α ^ q = (2 : ℝ) ^ r.num := by
    rw [hα_eq_zpow, ← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, hβ_pow]
  have hα_int : IsIntegral ℚ α := by
    refine ⟨Polynomial.X ^ q - Polynomial.C ((2 : ℚ) ^ r.num),
      Polynomial.monic_X_pow_sub_C _ hq.ne', ?_⟩
    rw [Polynomial.eval₂_sub, Polynomial.eval₂_pow, Polynomial.eval₂_X, Polynomial.eval₂_C,
      map_zpow₀, map_ofNat, hα_zpow_q, sub_self]
  have hα_mem_β : α ∈ IntermediateField.adjoin ℚ ({β} : Set ℝ) :=
    hα_eq_zpow ▸ zpow_mem (IntermediateField.mem_adjoin_simple_self ℚ β) r.num
  have hβ_mem_α : β ∈ IntermediateField.adjoin ℚ ({α} : Set ℝ) := by
    let u : ℤ := r.num.gcdA (q : ℤ); let v : ℤ := r.num.gcdB (q : ℤ)
    have hgcd_nat : Int.gcd r.num (q : ℤ) = 1 := by simpa [Int.gcd, q] using r.reduced
    have hbez : (1 : ℤ) = r.num * u + (q : ℤ) * v := by
      have h := Int.gcd_eq_gcd_ab r.num (q : ℤ); rw [hgcd_nat] at h; exact_mod_cast h
    have hβ_expr : β = α ^ u * (2 : ℝ) ^ v := by
      rw [← zpow_one β, hbez, zpow_add₀ hβ_pos.ne', zpow_mul, zpow_mul, ← hα_eq_zpow,
        zpow_natCast, hβ_pow]
    rw [hβ_expr]
    exact mul_mem (zpow_mem (IntermediateField.mem_adjoin_simple_self ℚ α) u)
      (zpow_mem (by simp) v)
  have hadj_eq :
      IntermediateField.adjoin ℚ ({α} : Set ℝ) = IntermediateField.adjoin ℚ ({β} : Set ℝ) :=
    le_antisymm (IntermediateField.adjoin_simple_le_iff.mpr hα_mem_β)
      (IntermediateField.adjoin_simple_le_iff.mpr hβ_mem_α)
  refine ⟨hα_int, ?_⟩
  rw [← IntermediateField.adjoin.finrank hα_int, hadj_eq,
    IntermediateField.adjoin.finrank hβ_int, hβ_deg]

private lemma rat_den_eq_of_coprime {q : ℚ} (z : ℤ) {d : ℕ} (hd : 0 < d)
    (hcop : z.natAbs.Coprime d) (hq : q = (z : ℚ) / (d : ℚ)) : q.den = d := by
  have hdvd1 : q.den ∣ d := rat_den_dvd_of_eq_int_div_nat z hd.ne' hq
  have hqd : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.pos.ne'
  have hdn : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  have hrel : (q.num : ℚ) / (q.den : ℚ) = (z : ℚ) / (d : ℚ) := by rw [Rat.num_div_den, hq]
  have hcross : z * (q.den : ℤ) = q.num * (d : ℤ) := by
    exact_mod_cast ((div_eq_div_iff hqd hdn).mp hrel).symm
  have hdvd_nat : d ∣ (z * (q.den : ℤ)).natAbs := Int.natCast_dvd.mp ⟨q.num, by linarith⟩
  rw [Int.natAbs_mul, Int.natAbs_natCast] at hdvd_nat
  exact Nat.dvd_antisymm hdvd1 (hcop.symm.dvd_of_dvd_mul_left hdvd_nat)

/-- For any Boolean-valued function $f$, $\log_2 \mu(f)$ is a nonpositive rational number $r \le 0$
such that $\mu(f) = 2^r$ is algebraic over $\mathbb{Q}$, satisfies
$2^{|(-r).\mathrm{num}|}\,\mu(f)^{r.\mathrm{den}} - 1 = 0$, and has minimal-polynomial degree over
$\mathbb{Q}$ dividing $r.\mathrm{den}$. -/
theorem bbtInvariant_algebraic_and_minpoly_dvd {n : ℕ} {f : (Fin n → Bool) → ℝ}
    (hf : IsBoolValued f) :
    ∃ r : ℚ, r ≤ 0 ∧ Real.logb 2 (bbtInvariant f) = (r : ℝ) ∧
      bbtInvariant f = (2 : ℝ) ^ (r : ℝ) ∧ IsAlgebraic ℚ (bbtInvariant f) ∧
      (2 : ℝ) ^ ((-r).num.natAbs) * (bbtInvariant f) ^ r.den - 1 = 0 ∧
      (minpoly ℚ (bbtInvariant f)).natDegree ∣ r.den := by
  choose qℓ hqℓ_nonneg hqℓ_eq _ using coordInf_rat_den_dvd hf
  let r : ℚ := - ∑ ℓ : Fin n, qℓ ℓ / (1 + qℓ ℓ)
  have hr_nonpos : r ≤ 0 := by
    dsimp [r]; rw [neg_nonpos]
    exact Finset.sum_nonneg fun ℓ _ ↦ div_nonneg (hqℓ_nonneg ℓ) (by linarith [hqℓ_nonneg ℓ])
  have hr_log : Real.logb 2 (bbtInvariant f) = (r : ℝ) := by
    rw [log2_bbtInvariant]; dsimp [r]; push_cast; congr 1
    exact Finset.sum_congr rfl fun ℓ _ ↦ by rw [hqℓ_eq ℓ]
  have hr_rpow : bbtInvariant f = (2 : ℝ) ^ (r : ℝ) := by
    rw [← hr_log, Real.rpow_logb two_pos one_lt_two.ne' (bbtInvariant_pos f)]
  obtain ⟨h_int, h_deg⟩ := isIntegral_and_minpoly_natDegree_two_rpow_rat r
  refine ⟨r, hr_nonpos, hr_log, hr_rpow, hr_rpow ▸ h_int.isAlgebraic, ?_, by rw [hr_rpow, h_deg]⟩
  have hnum_nonneg : 0 ≤ (-r).num := Rat.num_nonneg.mpr (neg_nonneg.mpr hr_nonpos)
  have hnum_abs : (((-r).num.natAbs : ℕ) : ℝ) = ((-r).num : ℝ) :=
    congr_arg (Int.cast : ℤ → ℝ) (Int.natAbs_of_nonneg hnum_nonneg)
  have hden_neg : (-r).den = r.den :=
    rat_den_eq_of_coprime (-r.num) r.pos (by rw [Int.natAbs_neg]; exact r.reduced)
      (by rw [Int.cast_neg, neg_div, Rat.num_div_den])
  have hmul_nr : ((-r : ℚ) : ℝ) * (r.den : ℝ) = (((-r).num.natAbs : ℕ) : ℝ) := by
    have hm : (-r) * (r.den : ℚ) = ((-r).num : ℚ) := hden_neg ▸ Rat.mul_den_eq_num (-r)
    have hmR : ((-r : ℚ) : ℝ) * (r.den : ℝ) = ((-r).num : ℝ) := by exact_mod_cast hm
    rw [hmR, hnum_abs]
  have hr_mul : (r : ℝ) * (r.den : ℝ) = - (((-r).num.natAbs : ℕ) : ℝ) := by
    rw [Rat.cast_neg] at hmul_nr; linarith
  rw [hr_rpow, ← Real.rpow_natCast ((2 : ℝ) ^ _), ← Real.rpow_mul two_pos.le, hr_mul,
    Real.rpow_neg two_pos.le, Real.rpow_natCast, mul_inv_cancel₀ (by positivity), sub_self]

/-! ### Degree-35 Algebraic Witness at $n = 3$ -/

/-- Three-variable Boolean function taking value $-1$ on $(0, 0, 0)$, $(1, 0, 0)$, and $(0, 1, 0)$
and $+1$ elsewhere, realizing coordinate influences $(1/4, 1/4, 3/4)$ and minimal-polynomial degree
$35$ for $\mu(f)$. -/
def deg35Witness : (Fin 3 → Bool) → ℝ := fun x ↦
  if (!x 0 && !x 1 && !x 2) || (x 0 && !x 1 && !x 2) || (!x 0 && x 1 && !x 2) then -1 else 1

lemma deg35Witness_def : deg35Witness = fun x : Fin 3 → Bool ↦
    if (!x 0 && !x 1 && !x 2) || (x 0 && !x 1 && !x 2) || (!x 0 && x 1 && !x 2) then -1 else 1 := by
  rfl

@[simp, grind =] lemma deg35Witness_apply (x : Fin 3 → Bool) : deg35Witness x =
    if (!x 0 && !x 1 && !x 2) || (x 0 && !x 1 && !x 2) || (!x 0 && x 1 && !x 2) then -1 else 1 := by
  rfl

/-- `deg35Witness` takes Boolean values in $\{-1, +1\}$. -/
theorem isBoolValued_deg35Witness : IsBoolValued deg35Witness := by
  intro x; rw [deg35Witness_apply]; split_ifs <;> simp

private def deg35WitnessBool (x : Fin 3 → Bool) : Bool :=
  (!x 0 && !x 1 && !x 2) || (x 0 && !x 1 && !x 2) || (!x 0 && x 1 && !x 2)

private lemma deg35Witness_eq_boolSign (x : Fin 3 → Bool) :
    deg35Witness x = boolSign (deg35WitnessBool x) := by
  cases h0 : x 0 <;> cases h1 : x 1 <;> cases h2 : x 2 <;>
    simp [deg35Witness_apply, deg35WitnessBool, h0, h1, h2]

private lemma coordInf_boolSign_eq_card {n : ℕ} (b : (Fin n → Bool) → Bool) (ℓ : Fin n) :
    coordInf ℓ (fun x ↦ boolSign (b x)) =
      ((Finset.univ.filter (fun x : Fin n → Bool ↦ b x != b (flipCoord ℓ x))).card : ℝ) /
        (2 : ℝ) ^ n := by
  rw [(coordInf_eq_prob_and_fourier (fun x ↦ boolSign_eq_one_or_neg_one (b x)) ℓ).1]
  have hfilt : Finset.univ.filter (fun x : Fin n → Bool ↦
        boolSign (b x) ≠ boolSign (b (flipCoord ℓ x))) =
      Finset.univ.filter (fun x : Fin n → Bool ↦ b x != b (flipCoord ℓ x)) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    cases h1 : b x <;> cases h2 : b (flipCoord ℓ x) <;>
      norm_num [h1, h2, boolSign_false, boolSign_true]
  rw [hfilt]

private lemma card_disagree_deg35Witness :
    (Finset.univ.filter (fun x : Fin 3 → Bool ↦
        deg35WitnessBool x != deg35WitnessBool (flipCoord 0 x))).card = 2 ∧
      (Finset.univ.filter (fun x : Fin 3 → Bool ↦
        deg35WitnessBool x != deg35WitnessBool (flipCoord 1 x))).card = 2 ∧
      (Finset.univ.filter (fun x : Fin 3 → Bool ↦
        deg35WitnessBool x != deg35WitnessBool (flipCoord 2 x))).card = 6 := by decide

/-- Exact base-$2$ logarithm $\log_2 \mu(\mathrm{deg35Witness}) = -29/35$ arising from coordinate
influences $(1/4, 1/4, 3/4)$. -/
theorem log2_bbtInvariant_deg35Witness :
    Real.logb 2 (bbtInvariant deg35Witness) = - (29 / 35 : ℝ) := by
  obtain ⟨hc0, hc1, hc2⟩ := card_disagree_deg35Witness
  rw [log2_bbtInvariant, Fin.sum_univ_three,
    show deg35Witness = fun x ↦ boolSign (deg35WitnessBool x) from funext deg35Witness_eq_boolSign,
    coordInf_boolSign_eq_card, coordInf_boolSign_eq_card, coordInf_boolSign_eq_card, hc0, hc1, hc2]
  norm_num

/-- The Banach–Butterfly invariant $\mu(\mathrm{deg35Witness}) = 2^{-29/35}$ has minimal-polynomial
degree $35$ over $\mathbb{Q}$. -/
theorem minpoly_natDegree_bbtInvariant_deg35Witness :
    (minpoly ℚ (bbtInvariant deg35Witness)).natDegree = 35 := by
  let r : ℚ := ((-29 : ℤ) : ℚ) / ((35 : ℕ) : ℚ)
  have hrpow : bbtInvariant deg35Witness = (2 : ℝ) ^ (r : ℝ) := by
    have h := (Real.rpow_logb two_pos one_lt_two.ne' (bbtInvariant_pos deg35Witness)).symm
    rw [log2_bbtInvariant_deg35Witness] at h; convert h using 2; dsimp [r]; norm_num
  rw [hrpow, (isIntegral_and_minpoly_natDegree_two_rpow_rat r).2]
  exact rat_den_eq_of_coprime (-29) (by decide) (by decide) rfl

/-! ### Section 5.2: Rationality of $\log_2 \mu$ vs. Non-Polynomiality of $\mu$ -/

/-- Formal multivariate polynomial $\sum_{S \ni \ell} X_S^2 \in
\mathbb{Q}[X_S : S \subseteq \mathrm{Fin}\,n]$ representing coordinate influence
$\mathrm{Inf}_\ell$ in Fourier variables. -/
def coordInfMvPoly (n : ℕ) (ℓ : Fin n) : MvPolynomial (Finset (Fin n)) ℚ :=
  ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) ↦ ℓ ∈ S), MvPolynomial.X S ^ 2

lemma coordInfMvPoly_def (n : ℕ) (ℓ : Fin n) : coordInfMvPoly n ℓ =
    ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) ↦ ℓ ∈ S), MvPolynomial.X S ^ 2 := by rfl

/-- Formal denominator polynomial $\prod_{\ell=0}^{n-1} (1 + \mathrm{coordInfMvPoly}\,n\,\ell)$ of
$\log_2 \mu$ in Fourier indeterminates over $\mathbb{Q}$. -/
def log2BbtDenomMvPoly (n : ℕ) : MvPolynomial (Finset (Fin n)) ℚ :=
  ∏ ℓ : Fin n, (1 + coordInfMvPoly n ℓ)

lemma log2BbtDenomMvPoly_def (n : ℕ) :
    log2BbtDenomMvPoly n = ∏ ℓ : Fin n, (1 + coordInfMvPoly n ℓ) := by rfl

/-- Formal numerator polynomial
$-\sum_{\ell=0}^{n-1} \mathrm{coordInfMvPoly}\,n\,\ell \prod_{j \neq \ell}
(1 + \mathrm{coordInfMvPoly}\,n\,j)$ of $\log_2 \mu$ in Fourier indeterminates over
$\mathbb{Q}$. -/
def log2BbtNumerMvPoly (n : ℕ) : MvPolynomial (Finset (Fin n)) ℚ :=
  - ∑ ℓ : Fin n, coordInfMvPoly n ℓ * ∏ j ∈ Finset.univ.erase ℓ, (1 + coordInfMvPoly n j)

lemma log2BbtNumerMvPoly_def (n : ℕ) : log2BbtNumerMvPoly n =
    - ∑ ℓ : Fin n, coordInfMvPoly n ℓ * ∏ j ∈ Finset.univ.erase ℓ, (1 + coordInfMvPoly n j) := by
  rfl

private lemma eval₂_coordInfMvPoly_real (n : ℕ) (ℓ : Fin n) (c : Finset (Fin n) → ℝ) :
    MvPolynomial.eval₂ (algebraMap ℚ ℝ) c (coordInfMvPoly n ℓ) =
      ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) ↦ ℓ ∈ S), c S ^ 2 := by
  simp [coordInfMvPoly_def, MvPolynomial.eval₂_sum, MvPolynomial.eval₂_pow, MvPolynomial.eval₂_X]

/-- Evaluated at any real vector $c : \mathrm{Finset}\,(\mathrm{Fin}\,n) \to \mathbb{R}$, the
denominator polynomial `log2BbtDenomMvPoly n` is bounded below by $1$. -/
theorem one_le_eval_log2BbtDenomMvPoly (n : ℕ) (c : Finset (Fin n) → ℝ) :
    1 ≤ MvPolynomial.eval₂ (algebraMap ℚ ℝ) c (log2BbtDenomMvPoly n) := by
  rw [log2BbtDenomMvPoly_def, MvPolynomial.eval₂_prod]
  refine Finset.prod_induction _ (fun y : ℝ ↦ 1 ≤ y)
    (fun _ _ ha hb ↦ one_le_mul_of_one_le_of_one_le ha hb) le_rfl fun ℓ _ ↦ ?_
  rw [MvPolynomial.eval₂_add, MvPolynomial.eval₂_one, eval₂_coordInfMvPoly_real]
  linarith [Finset.sum_nonneg fun (S : Finset (Fin n)) (_ : S ∈ Finset.univ.filter
    (fun S ↦ ℓ ∈ S)) ↦ sq_nonneg (c S)]

/-- Rational-function identity expressing $\log_2 \mu(f)$ as the ratio of two formal multivariate
polynomials over $\mathbb{Q}$ evaluated at the Walsh–Fourier coefficients $\widehat{f}$. -/
theorem log2_bbtInvariant_eq_mvPolynomial_div (n : ℕ) (f : (Fin n → Bool) → ℝ) :
    Real.logb 2 (bbtInvariant f) =
      MvPolynomial.eval₂ (algebraMap ℚ ℝ) (fourierCoeff f) (log2BbtNumerMvPoly n) /
        MvPolynomial.eval₂ (algebraMap ℚ ℝ) (fourierCoeff f) (log2BbtDenomMvPoly n) := by
  have hcoord : ∀ ℓ : Fin n,
      MvPolynomial.eval₂ (algebraMap ℚ ℝ) (fourierCoeff f) (coordInfMvPoly n ℓ) = coordInf ℓ f :=
    fun ℓ ↦ by rw [eval₂_coordInfMvPoly_real, coordInf_eq_sum_fourierCoeff_sq]
  have hden : MvPolynomial.eval₂ (algebraMap ℚ ℝ) (fourierCoeff f) (log2BbtDenomMvPoly n) =
      ∏ j : Fin n, (1 + coordInf j f) := by
    rw [log2BbtDenomMvPoly_def, MvPolynomial.eval₂_prod]
    exact Finset.prod_congr rfl fun j _ ↦ by
      rw [MvPolynomial.eval₂_add, MvPolynomial.eval₂_one, hcoord]
  have hnum : MvPolynomial.eval₂ (algebraMap ℚ ℝ) (fourierCoeff f) (log2BbtNumerMvPoly n) =
      - ∑ ℓ : Fin n, coordInf ℓ f * ∏ j ∈ Finset.univ.erase ℓ, (1 + coordInf j f) := by
    rw [log2BbtNumerMvPoly_def]
    change (MvPolynomial.eval₂Hom (algebraMap ℚ ℝ) (fourierCoeff f)) (- _) = _
    rw [map_neg]; congr 1
    change MvPolynomial.eval₂ (algebraMap ℚ ℝ) (fourierCoeff f) _ = _
    rw [MvPolynomial.eval₂_sum]; refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
    rw [MvPolynomial.eval₂_mul, hcoord, MvPolynomial.eval₂_prod]; congr 1
    exact Finset.prod_congr rfl fun j _ ↦ by
      rw [MvPolynomial.eval₂_add, MvPolynomial.eval₂_one, hcoord]
  rw [log2_bbtInvariant, hnum, hden, neg_div, div_eq_mul_inv, Finset.sum_mul]; congr 1
  refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
  have hsplit := Finset.mul_prod_erase Finset.univ (fun j ↦ 1 + coordInf j f) (Finset.mem_univ ℓ)
  have hPpos : 0 < ∏ j ∈ Finset.univ.erase ℓ, (1 + coordInf j f) :=
    Finset.prod_pos fun j _ ↦ by linarith [coordInf_nonneg j f]
  rw [← div_eq_mul_inv, ← hsplit, mul_div_mul_right _ _ hPpos.ne']

/-- On any nonempty open subset $U \subseteq (\mathrm{Finset}\,(\mathrm{Fin}\,n) \to \mathbb{R})$
with $n > 0$, the rational expression for $\log_2 \mu$ in the Fourier coordinates cannot coincide
with any multivariate polynomial over $\mathbb{R}$. -/
theorem not_exists_mvPolynomial_log2_bbt {n : ℕ} (hn : 0 < n)
    {U : Set (Finset (Fin n) → ℝ)} (hU_open : IsOpen U) (hU_ne : U.Nonempty) :
    ¬ ∃ P : MvPolynomial (Finset (Fin n)) ℝ, ∀ c ∈ U,
      - ∑ ℓ : Fin n,
          (∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) ↦ ℓ ∈ S), c S ^ 2) /
            (1 + ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) ↦ ℓ ∈ S), c S ^ 2) =
        MvPolynomial.eval c P := by
  rintro ⟨P, hP⟩; obtain ⟨c₀, hc₀⟩ := hU_ne
  let ℓ₀ : Fin n := ⟨0, hn⟩
  let line : ℝ → (Finset (Fin n) → ℝ) := fun t ↦ Function.update c₀ {ℓ₀} t
  let gPoly : Finset (Fin n) → Polynomial ℝ :=
    Function.update (fun S ↦ Polynomial.C (c₀ S)) {ℓ₀} Polynomial.X
  let r : Polynomial ℝ := MvPolynomial.eval₂ Polynomial.C gPoly P
  have hr_eval : ∀ t : ℝ, Polynomial.eval t r = MvPolynomial.eval (line t) P := fun t ↦ by
    change (Polynomial.evalRingHom t) (MvPolynomial.eval₂ Polynomial.C gPoly P) = _
    rw [MvPolynomial.hom_eval₂]
    have hcomp : (Polynomial.evalRingHom t).comp Polynomial.C = RingHom.id ℝ := by ext a; simp
    have hg : (fun S ↦ (Polynomial.evalRingHom t) (gPoly S)) = line t := by
      ext S; by_cases hS : S = {ℓ₀} <;> simp [gPoly, line, hS]
    rw [hcomp, hg, MvPolynomial.eval₂_id]
  let Fℓ : Fin n → Finset (Finset (Fin n)) :=
    fun ℓ ↦ Finset.univ.filter (fun S : Finset (Fin n) ↦ ℓ ∈ S)
  have hmem₀ : ({ℓ₀} : Finset (Fin n)) ∈ Fℓ ℓ₀ := by simp [Fℓ]
  let A : ℝ := ∑ S ∈ (Fℓ ℓ₀).erase {ℓ₀}, c₀ S ^ 2
  have hA_nonneg : 0 ≤ A := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hsum_ℓ₀ : ∀ t : ℝ, (∑ S ∈ Fℓ ℓ₀, (line t S) ^ 2) = A + t ^ 2 := fun t ↦ by
    rw [← Finset.add_sum_erase _ _ hmem₀, show (line t {ℓ₀}) ^ 2 = t ^ 2 by simp [line],
      show (∑ S ∈ (Fℓ ℓ₀).erase {ℓ₀}, (line t S) ^ 2) = A from Finset.sum_congr rfl fun S hS ↦ by
        simp [line, (Finset.mem_erase.mp hS).1], add_comm]
  have hsum_ne : ∀ (ℓ : Fin n), ℓ ≠ ℓ₀ → ∀ t : ℝ,
      (∑ S ∈ Fℓ ℓ, (line t S) ^ 2) = ∑ S ∈ Fℓ ℓ, c₀ S ^ 2 := fun ℓ hne t ↦
    Finset.sum_congr rfl fun S hS ↦ by
      simp [line, show S ≠ {ℓ₀} from fun heq ↦
        hne (by simpa [heq] using (Finset.mem_filter.mp hS).2)]
  let B : ℝ := ∑ ℓ ∈ Finset.univ.erase ℓ₀, (∑ S ∈ Fℓ ℓ, c₀ S ^ 2) / (1 + ∑ S ∈ Fℓ ℓ, c₀ S ^ 2)
  let Q : Polynomial ℝ := (Polynomial.C (1 + A) + Polynomial.X ^ 2) * (r + Polynomial.C B) +
    (Polynomial.C A + Polynomial.X ^ 2)
  have hQ_root : ∀ t : ℝ, line t ∈ U → Q.IsRoot t := fun t ht ↦ by
    have hPt := hP (line t) ht
    rw [← hr_eval t, ← Finset.add_sum_erase _ _ (Finset.mem_univ ℓ₀), hsum_ℓ₀ t] at hPt
    have hrest : (∑ ℓ ∈ Finset.univ.erase ℓ₀,
        (∑ S ∈ Fℓ ℓ, (line t S) ^ 2) / (1 + ∑ S ∈ Fℓ ℓ, (line t S) ^ 2)) = B :=
      Finset.sum_congr rfl fun ℓ hℓ ↦ by rw [hsum_ne ℓ (Finset.mem_erase.mp hℓ).1 t]
    rw [hrest] at hPt
    have hpos : 0 < 1 + A + t ^ 2 := by positivity
    rw [Polynomial.IsRoot.def]
    simp only [Q, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
      Polynomial.eval_X, Polynomial.eval_C]
    have hlin : -((A + t ^ 2) / (1 + A + t ^ 2) + B) = Polynomial.eval t r := by
      simpa [add_assoc] using hPt
    have hmul := congr_arg (fun y : ℝ ↦ (1 + A + t ^ 2) * (y + B)) hlin
    have hsimp : (1 + A + t ^ 2) * (-((A + t ^ 2) / (1 + A + t ^ 2) + B) + B) = -(A + t ^ 2) := by
      field_simp [hpos.ne']; ring
    linarith
  have hline_cont : Continuous line := continuous_pi fun S ↦ by
    by_cases hS : S = {ℓ₀}
    · subst hS; simpa [line] using continuous_id'
    · simpa [line, hS] using continuous_const
  let V : Set ℝ := {t : ℝ | line t ∈ U}
  have ht₀_mem : c₀ {ℓ₀} ∈ V := by
    change Function.update c₀ {ℓ₀} (c₀ {ℓ₀}) ∈ U; simpa [Function.update_eq_self] using hc₀
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp (hU_open.preimage hline_cont) (c₀ {ℓ₀}) ht₀_mem
  have hV_inf : V.Infinite := by
    refine Set.infinite_of_injective_forall_mem (f := fun k : ℕ ↦ c₀ {ℓ₀} + ε / ((k : ℝ) + 2))
      (fun k₁ k₂ hk ↦ ?_) (fun k ↦ hball ?_)
    · have hdiv : ε / ((k₁ : ℝ) + 2) = ε / ((k₂ : ℝ) + 2) := by linarith
      have hk1 : (0 : ℝ) < (k₁ : ℝ) + 2 := by positivity
      have hk2 : (0 : ℝ) < (k₂ : ℝ) + 2 := by positivity
      have hmul := (div_eq_div_iff hk1.ne' hk2.ne').mp hdiv
      exact_mod_cast (by nlinarith [hε] : (k₁ : ℝ) = (k₂ : ℝ))
    · rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left,
        abs_of_pos (div_pos hε (by positivity))]
      exact div_lt_self hε (by linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)])
  have hQ_zero : Q = 0 := by
    by_contra hQ_ne
    exact hV_inf ((Q.roots.toFinset.finite_toSet).subset fun t ht ↦ by
      rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hQ_ne]; exact hQ_root t ht)
  let z : ℂ := Complex.I * ((Real.sqrt (1 + A) : ℝ) : ℂ)
  have hz_sq : z ^ 2 = -((1 : ℂ) + (A : ℂ)) := by
    dsimp [z]; rw [mul_pow, Complex.I_sq, ← Complex.ofReal_pow, Real.sq_sqrt (by linarith)]
    push_cast; ring
  have haeval_zero : Polynomial.aeval z Q = 0 := by rw [hQ_zero, map_zero]
  have halg : ∀ y : ℝ, algebraMap ℝ ℂ y = (y : ℂ) := fun _ ↦ rfl
  have haeval_neg_one : Polynomial.aeval z Q = -1 := by
    simp only [Q, map_add, map_mul, map_pow, Polynomial.aeval_X, Polynomial.aeval_C, halg,
      Complex.ofReal_one, hz_sq]; ring
  rw [haeval_neg_one] at haeval_zero; norm_num at haeval_zero

private lemma coordInf_single_char {n : ℕ} (i₀ ℓ : Fin n) :
    coordInf ℓ (fun x : Fin n → Bool ↦ boolSign (x i₀)) = if ℓ = i₀ then 1 else 0 := by
  have hchar : (fun x : Fin n → Bool ↦ boolSign (x i₀)) = walshChar {i₀} := by
    ext x; simp [walshChar_singleton]
  rw [hchar, coordInf_eq_sum_fourierCoeff_sq]; simp_rw [fourierCoeff_walshChar]
  by_cases hℓ : ℓ = i₀
  · subst hℓ
    have hmem : ({ℓ} : Finset (Fin n)) ∈ Finset.univ.filter (fun S : Finset (Fin n) ↦ ℓ ∈ S) := by
      simp
    rw [← Finset.add_sum_erase _ _ hmem]
    have hrest : ∑ S ∈ (Finset.univ.filter (fun S : Finset (Fin n) ↦ ℓ ∈ S)).erase {ℓ},
        (if ({ℓ} : Finset (Fin n)) = S then (1 : ℝ) else 0) ^ 2 = 0 :=
      Finset.sum_eq_zero fun S hS ↦ by simp [(Finset.mem_erase.mp hS).1.symm]
    rw [hrest]; simp
  · simp only [hℓ, ↓reduceIte]; refine Finset.sum_eq_zero fun S hS ↦ ?_
    simp [show ({i₀} : Finset (Fin n)) ≠ S from
      fun heq ↦ hℓ (by simpa [← heq] using (Finset.mem_filter.mp hS).2)]

/-- For $n > 0$, the single-coordinate character $x \mapsto \sigma(x_0)$ has irrational
Banach–Butterfly invariant $\mu(f) = 2^{-1/2} = (\sqrt{2})^{-1} \notin \mathbb{Q}$. -/
theorem irrational_bbtInvariant_single_char {n : ℕ} (hn : 0 < n) :
    Irrational (bbtInvariant (fun x : Fin n → Bool ↦ boolSign (x ⟨0, hn⟩))) := by
  let i₀ : Fin n := ⟨0, hn⟩
  let f : (Fin n → Bool) → ℝ := fun x ↦ boolSign (x i₀)
  have hval : bbtInvariant f = (Real.sqrt 2)⁻¹ := by
    rw [bbtInvariant_def, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀)]
    have h0 : coordInf i₀ f = 1 := by simp [f, coordInf_single_char]
    have hrest : (∏ ℓ ∈ Finset.univ.erase i₀,
        (2 : ℝ) ^ (-(coordInf ℓ f / (1 + coordInf ℓ f)))) = 1 :=
      Finset.prod_eq_one fun ℓ hℓ ↦ by simp [f, coordInf_single_char, (Finset.mem_erase.mp hℓ).1]
    rw [h0, hrest, mul_one]; norm_num [Real.rpow_neg two_pos.le, ← Real.sqrt_eq_rpow]
  rw [hval]; exact irrational_sqrt_two.inv

/-- For $n > 0$, there do not exist formal multivariate polynomials $P, Q$ over $\mathbb{Q}$ in the
Fourier indeterminates whose ratio equals $\mu(f)$ across all Boolean-valued functions $f$. -/
theorem not_exists_rat_mvPolynomial_bbtInvariant {n : ℕ} (hn : 0 < n) :
    ¬ ∃ P Q : MvPolynomial (Finset (Fin n)) ℚ,
      ∀ f : (Fin n → Bool) → ℝ, IsBoolValued f →
        MvPolynomial.eval₂ (algebraMap ℚ ℝ) (fourierCoeff f) Q ≠ 0 ∧
          bbtInvariant f =
            MvPolynomial.eval₂ (algebraMap ℚ ℝ) (fourierCoeff f) P /
              MvPolynomial.eval₂ (algebraMap ℚ ℝ) (fourierCoeff f) Q := by
  rintro ⟨P, Q, hPQ⟩
  let i₀ : Fin n := ⟨0, hn⟩
  let f : (Fin n → Bool) → ℝ := fun x ↦ boolSign (x i₀)
  let cℚ : Finset (Fin n) → ℚ := fun S ↦ if ({i₀} : Finset (Fin n)) = S then 1 else 0
  have hfc : fourierCoeff f = (algebraMap ℚ ℝ) ∘ cℚ := by
    ext S; have hchar : f = walshChar {i₀} := by ext x; simp [f, walshChar_singleton]
    rw [hchar, fourierCoeff_walshChar]; simp [cℚ]
  obtain ⟨_, hrat⟩ := hPQ f (fun x ↦ boolSign_eq_one_or_neg_one (x i₀))
  rw [hfc, ← MvPolynomial.eval₂_comp, ← MvPolynomial.eval₂_comp] at hrat
  exact (irrational_bbtInvariant_single_char hn).ne_rat
    (MvPolynomial.eval cℚ P / MvPolynomial.eval cℚ Q) (by simpa using hrat)

/-! ### Section 5.3: Separation Beyond Total Influence and Exact $n = 3$ Pair Enumeration -/

private lemma coordInf_two_var_nand {n : ℕ} {i₀ i₁ : Fin n} (hi : i₀ ≠ i₁) (ℓ : Fin n) :
    coordInf ℓ (fun x : Fin n → Bool ↦ if x i₀ && x i₁ then (-1 : ℝ) else 1) =
      if ℓ = i₀ ∨ ℓ = i₁ then 1 / 2 else 0 := by
  let f : (Fin n → Bool) → ℝ := fun x ↦ if x i₀ && x i₁ then -1 else 1
  rw [coordInf_def]
  by_cases h0 : ℓ = i₀
  · subst h0
    have hsq : (fun x : Fin n → Bool ↦ coordDiff ℓ f x ^ 2) =
        fun x ↦ (1 / 2 : ℝ) * (1 - walshChar {i₁} x) := by
      ext x; rw [coordDiff_apply, walshChar_singleton]
      simp only [f, Function.update_self, Function.update_of_ne hi.symm]; cases x i₁ <;> norm_num
    rw [hsq, ite_eq_left_iff.mpr fun h ↦ absurd (Or.inl rfl) h, cubeExpect_smul, cubeExpect_sub,
      cubeExpect_const, ← fourierCoeff_empty, fourierCoeff_walshChar]; simp
  · by_cases h1 : ℓ = i₁
    · subst h1
      have hsq : (fun x : Fin n → Bool ↦ coordDiff ℓ f x ^ 2) =
          fun x ↦ (1 / 2 : ℝ) * (1 - walshChar {i₀} x) := by
        ext x; rw [coordDiff_apply, walshChar_singleton]
        simp only [f, Function.update_self, Function.update_of_ne hi]; cases x i₀ <;> norm_num
      rw [hsq, ite_eq_left_iff.mpr fun h ↦ absurd (Or.inr rfl) h, cubeExpect_smul, cubeExpect_sub,
        cubeExpect_const, ← fourierCoeff_empty, fourierCoeff_walshChar]; simp
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h (by tauto)]
      have hzero : (fun x : Fin n → Bool ↦ coordDiff ℓ f x ^ 2) = 0 := by
        ext x; rw [Pi.zero_apply, coordDiff_apply]
        simp [f, Function.update_of_ne (Ne.symm h0), Function.update_of_ne (Ne.symm h1)]
      rw [hzero, cubeExpect_zero]

/-- For every dimension $n \ge 2$, there exist Boolean-valued functions $f, g$ on $n$ bits with
identical total influence $I(f) = I(g) = 1$ and distinct Banach–Butterfly invariants
$\mu(f) \neq \mu(g)$. -/
theorem exists_same_totalInf_ne_bbtInvariant {n : ℕ} (hn : 2 ≤ n) :
    ∃ f g : (Fin n → Bool) → ℝ,
      IsBoolValued f ∧ IsBoolValued g ∧
        totalInf f = totalInf g ∧ bbtInvariant f ≠ bbtInvariant g := by
  let i₀ : Fin n := ⟨0, by omega⟩
  let i₁ : Fin n := ⟨1, by omega⟩
  have hi01 : i₀ ≠ i₁ := by simp [i₀, i₁, Fin.ext_iff]
  let f : (Fin n → Bool) → ℝ := fun x ↦ if x i₀ && x i₁ then -1 else 1
  let g : (Fin n → Bool) → ℝ := fun x ↦ boolSign (x i₀)
  have hmem1 : i₁ ∈ (Finset.univ : Finset (Fin n)).erase i₀ := by simp [hi01.symm]
  have hsum2 : ∀ c : ℝ, (∑ ℓ : Fin n, if ℓ = i₀ ∨ ℓ = i₁ then c else 0) = c + c := fun c ↦ by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀), ← Finset.add_sum_erase _ _ hmem1]
    have hrest : ∑ ℓ ∈ ((Finset.univ : Finset (Fin n)).erase i₀).erase i₁,
        (if ℓ = i₀ ∨ ℓ = i₁ then c else 0) = 0 :=
      Finset.sum_eq_zero fun ℓ hℓ ↦ by
        simp [(Finset.mem_erase.mp hℓ).1, (Finset.mem_erase.mp (Finset.mem_erase.mp hℓ).2).1]
    simp [hrest]
  have hsum1 : ∀ c : ℝ, (∑ ℓ : Fin n, if ℓ = i₀ then c else 0) = c := fun c ↦ by simp
  have htot_f : totalInf f = 1 := by
    rw [totalInf_def]; simp_rw [f, coordInf_two_var_nand hi01]; rw [hsum2]; norm_num
  have htot_g : totalInf g = 1 := by
    rw [totalInf_def]; simp_rw [g, coordInf_single_char]; rw [hsum1]
  have hlog_f : Real.logb 2 (bbtInvariant f) = - (2 / 3 : ℝ) := by
    rw [log2_bbtInvariant]
    have hterm : (fun ℓ : Fin n ↦ coordInf ℓ f / (1 + coordInf ℓ f)) =
        fun ℓ ↦ if ℓ = i₀ ∨ ℓ = i₁ then (1 / 3 : ℝ) else 0 := by
      ext ℓ; rw [coordInf_two_var_nand hi01]; split_ifs <;> norm_num
    rw [hterm, hsum2]; norm_num
  have hlog_g : Real.logb 2 (bbtInvariant g) = - (1 / 2 : ℝ) := by
    rw [log2_bbtInvariant]
    have hterm : (fun ℓ : Fin n ↦ coordInf ℓ g / (1 + coordInf ℓ g)) =
        fun ℓ ↦ if ℓ = i₀ then (1 / 2 : ℝ) else 0 := by
      ext ℓ; rw [coordInf_single_char]; split_ifs <;> norm_num
    rw [hterm, hsum1]
  refine ⟨f, g, fun x ↦ by dsimp [f]; split_ifs <;> simp,
    fun x ↦ boolSign_eq_one_or_neg_one (x i₀), htot_f.trans htot_g.symm, fun heq ↦ ?_⟩
  have hlog_eq := congr_arg (Real.logb 2) heq
  rw [hlog_f, hlog_g] at hlog_eq; norm_num at hlog_eq

private def fin3BitIdx (x : Fin 3 → Bool) : Fin 8 :=
  ⟨4 * (if x 0 then 1 else 0) + 2 * (if x 1 then 1 else 0) + (if x 2 then 1 else 0), by
    cases x 0 <;> cases x 1 <;> cases x 2 <;> decide⟩

/-- The $k$-th Boolean function on $3$ variables ($k \in \mathrm{Fin}\,256$) in lexicographic
truth-table ordering, taking values in $\{-1, +1\}$. -/
def fin3TruthTable (k : Fin 256) (x : Fin 3 → Bool) : ℝ :=
  boolSign (k.val.testBit (fin3BitIdx x).val)

lemma fin3TruthTable_def (k : Fin 256) (x : Fin 3 → Bool) :
    fin3TruthTable k x = boolSign (k.val.testBit
      (4 * (if x 0 then 1 else 0) + 2 * (if x 1 then 1 else 0) + (if x 2 then 1 else 0))) := by rfl

/-- Every `fin3TruthTable k` is Boolean-valued. -/
theorem isBoolValued_fin3TruthTable (k : Fin 256) : IsBoolValued (fin3TruthTable k) :=
  fun _ ↦ boolSign_eq_one_or_neg_one _

private def ttDisagree (k : ℕ) (ℓ : Fin 3) : ℕ :=
  (Finset.univ.filter (fun x : Fin 3 → Bool ↦
    k.testBit (fin3BitIdx x).val != k.testBit (fin3BitIdx (flipCoord ℓ x)).val)).card

private lemma card_disagree_tt3_tt15 :
    ttDisagree 3 0 = 4 ∧ ttDisagree 3 1 = 4 ∧ ttDisagree 3 2 = 0 ∧
      ttDisagree 15 0 = 8 ∧ ttDisagree 15 1 = 0 ∧ ttDisagree 15 2 = 0 := by decide

private lemma coordInf_fin3TruthTable (k : Fin 256) (ℓ : Fin 3) :
    coordInf ℓ (fin3TruthTable k) = (ttDisagree k.val ℓ : ℝ) / 8 := by
  change coordInf ℓ (fun x ↦ boolSign (k.val.testBit (fin3BitIdx x).val)) = _
  rw [coordInf_boolSign_eq_card]; norm_num [ttDisagree]

/-- Explicit $3$-variable separation witnesses at truth-table indices $3$ and $15$:
`fin3TruthTable 3` has influence profile $(1/2, 1/2, 0)$ and $\log_2 \mu = -2/3$, while
`fin3TruthTable 15` has influence profile $(1, 0, 0)$ and $\log_2 \mu = -1/2$, with identical
total influence $1$. -/
theorem separation_witness_fin3_3_and_15 :
    influenceVec (fin3TruthTable 3) 0 = 1 / 2 ∧
      influenceVec (fin3TruthTable 3) 1 = 1 / 2 ∧
      influenceVec (fin3TruthTable 3) 2 = 0 ∧
      influenceVec (fin3TruthTable 15) 0 = 1 ∧
      influenceVec (fin3TruthTable 15) 1 = 0 ∧
      influenceVec (fin3TruthTable 15) 2 = 0 ∧
      totalInf (fin3TruthTable 3) = 1 ∧
      totalInf (fin3TruthTable 15) = 1 ∧
      Real.logb 2 (bbtInvariant (fin3TruthTable 3)) = - (2 / 3 : ℝ) ∧
      Real.logb 2 (bbtInvariant (fin3TruthTable 15)) = - (1 / 2 : ℝ) ∧
      bbtInvariant (fin3TruthTable 3) ≠ bbtInvariant (fin3TruthTable 15) := by
  simp only [influenceVec_apply, totalInf_def, log2_bbtInvariant, Fin.sum_univ_three]
  obtain ⟨h30, h31, h32, h150, h151, h152⟩ := card_disagree_tt3_tt15
  have hv3 : (3 : Fin 256).val = 3 := rfl
  have hv15 : (15 : Fin 256).val = 15 := rfl
  have i30 : coordInf 0 (fin3TruthTable 3) = 1 / 2 := by
    rw [coordInf_fin3TruthTable, hv3, h30]; norm_num
  have i31 : coordInf 1 (fin3TruthTable 3) = 1 / 2 := by
    rw [coordInf_fin3TruthTable, hv3, h31]; norm_num
  have i32 : coordInf 2 (fin3TruthTable 3) = 0 := by
    rw [coordInf_fin3TruthTable, hv3, h32]; norm_num
  have i150 : coordInf 0 (fin3TruthTable 15) = 1 := by
    rw [coordInf_fin3TruthTable, hv15, h150]; norm_num
  have i151 : coordInf 1 (fin3TruthTable 15) = 0 := by
    rw [coordInf_fin3TruthTable, hv15, h151]; norm_num
  have i152 : coordInf 2 (fin3TruthTable 15) = 0 := by
    rw [coordInf_fin3TruthTable, hv15, h152]; norm_num
  rw [i30, i31, i32, i150, i151, i152]
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, by norm_num, by norm_num, by norm_num, by norm_num,
    fun heq ↦ ?_⟩
  have hlog := congr_arg (Real.logb 2) heq
  rw [log2_bbtInvariant, log2_bbtInvariant, Fin.sum_univ_three, Fin.sum_univ_three,
    i30, i31, i32, i150, i151, i152] at hlog; norm_num at hlog

/-- Canonical equivalence between Boolean truth tables `(Fin n → Bool) → Bool` and the subtype
`{f : (Fin n → Bool) → ℝ // IsBoolValued f}` via `b ↦ fun x ↦ boolSign (b x)`. -/
def boolValuedEquiv (n : ℕ) :
    ((Fin n → Bool) → Bool) ≃ {f : (Fin n → Bool) → ℝ // IsBoolValued f} where
  toFun b := ⟨fun x ↦ boolSign (b x), fun x ↦ boolSign_eq_one_or_neg_one (b x)⟩
  invFun f x := by classical exact decide (f.val x = -1)
  left_inv b := by classical ext x; cases hb : b x <;> norm_num [hb, boolSign_false, boolSign_true]
  right_inv f := by
    classical ext x; rcases f.prop x with h | h <;> norm_num [h, boolSign_false, boolSign_true]

lemma boolValuedEquiv_apply_val {n : ℕ} (b : (Fin n → Bool) → Bool) (x : Fin n → Bool) :
    ((boolValuedEquiv n b).val x) = boolSign (b x) := by rfl

/-- Canonical `Fintype` structure on `{f : (Fin n → Bool) → ℝ // IsBoolValued f}` transported from
`((Fin n → Bool) → Bool)` via `boolValuedEquiv`. -/
instance instFintypeIsBoolValued (n : ℕ) :
    Fintype {f : (Fin n → Bool) → ℝ // IsBoolValued f} :=
  Fintype.ofEquiv ((Fin n → Bool) → Bool) (boolValuedEquiv n)

private def halfBoolTable (k : Fin 128) (x : Fin 3 → Bool) : Bool :=
  let idx := (fin3BitIdx x).val; if idx = 0 then false else k.val.testBit (idx - 1)

private def vecOfIdx1to7 (j : Fin 7) : Fin 3 → Bool :=
  ![(j.val + 1).testBit 2, (j.val + 1).testBit 1, (j.val + 1).testBit 0]

private lemma fin3BitIdx_vecOfIdx1to7 :
    ∀ j : Fin 7, (fin3BitIdx (vecOfIdx1to7 j)).val = j.val + 1 := by decide

private def pairToCube (p : Bool × Fin 128) (x : Fin 3 → Bool) : Bool :=
  xor p.1 (halfBoolTable p.2 x)

private lemma injective_pairToCube : Function.Injective pairToCube := by
  rintro ⟨s1, k1⟩ ⟨s2, k2⟩ h
  have hs : s1 = s2 := by
    simpa [pairToCube, halfBoolTable, fin3BitIdx] using congr_fun h (fun _ ↦ false)
  subst hs
  refine Prod.ext rfl (Fin.ext (Nat.eq_of_testBit_eq fun j ↦ ?_))
  by_cases hj : j < 7
  · have hx := congr_fun h (vecOfIdx1to7 ⟨j, hj⟩)
    simp only [pairToCube] at hx; simpa [halfBoolTable, fin3BitIdx_vecOfIdx1to7] using hx
  · have hle : 2 ^ 7 ≤ 2 ^ j := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 7 ≤ j)
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le k1.isLt hle),
      Nat.testBit_lt_two_pow (lt_of_lt_of_le k2.isLt hle)]

private def boolFin128EquivCube : (Bool × Fin 128) ≃ ((Fin 3 → Bool) → Bool) :=
  Equiv.ofBijective pairToCube
    ((Fintype.bijective_iff_injective_and_card pairToCube).mpr ⟨injective_pairToCube, by simp⟩)

private def kDisagree (ℓ : Fin 3) (k : Fin 128) : ℕ :=
  (Finset.univ.filter (fun x : Fin 3 → Bool ↦
    halfBoolTable k x != halfBoolTable k (flipCoord ℓ x))).card

private def kTot8 (k : Fin 128) : ℕ := kDisagree 0 k + kDisagree 1 k + kDisagree 2 k

private def kPhiNum (k : Fin 128) : ℕ :=
  let d0 := kDisagree 0 k; let d1 := kDisagree 1 k; let d2 := kDisagree 2 k
  d0 * (8 + d1) * (8 + d2) + d1 * (8 + d0) * (8 + d2) + d2 * (8 + d0) * (8 + d1)

private def kPhiDen (k : Fin 128) : ℕ :=
  (8 + kDisagree 0 k) * (8 + kDisagree 1 k) * (8 + kDisagree 2 k)

private lemma kPhiDen_pos (k : Fin 128) : 0 < kPhiDen k := by dsimp [kPhiDen]; positivity

private def kRedPair (k : Fin 128) : ℕ × ℕ :=
  let g := Nat.gcd (kPhiNum k) (kPhiDen k); (kPhiNum k / g, kPhiDen k / g)

private lemma kRedPair_spec :
    ∀ k : Fin 128, kPhiNum k * (kRedPair k).2 = (kRedPair k).1 * kPhiDen k ∧
      Nat.Coprime (kRedPair k).1 (kRedPair k).2 ∧ 0 < (kRedPair k).2 := by decide

private lemma totalInf_and_bbtInvariant_boolFin128 (p q : Bool × Fin 128) :
    (totalInf ((boolValuedEquiv 3 (boolFin128EquivCube p)).val) =
        totalInf ((boolValuedEquiv 3 (boolFin128EquivCube q)).val) ∧
      bbtInvariant ((boolValuedEquiv 3 (boolFin128EquivCube p)).val) ≠
        bbtInvariant ((boolValuedEquiv 3 (boolFin128EquivCube q)).val)) ↔
      (kTot8 p.2 = kTot8 q.2 ∧ kRedPair p.2 ≠ kRedPair q.2) := by
  have hcoord : ∀ (r : Bool × Fin 128) (ℓ : Fin 3),
      coordInf ℓ ((boolValuedEquiv 3 (boolFin128EquivCube r)).val) =
        (kDisagree ℓ r.2 : ℝ) / 8 := fun ⟨sgn, k⟩ ℓ ↦ by
    have hfun : (boolValuedEquiv 3 (boolFin128EquivCube (sgn, k))).val =
        fun x ↦ boolSign (xor sgn (halfBoolTable k x)) := rfl
    rw [hfun, coordInf_boolSign_eq_card]
    have hcard : (Finset.univ.filter (fun x : Fin 3 → Bool ↦
        xor sgn (halfBoolTable k x) != xor sgn (halfBoolTable k (flipCoord ℓ x)))) =
        Finset.univ.filter (fun x : Fin 3 → Bool ↦
          halfBoolTable k x != halfBoolTable k (flipCoord ℓ x)) := by
      ext x; cases sgn <;> cases halfBoolTable k x <;> cases halfBoolTable k (flipCoord ℓ x) <;>
        simp
    rw [hcard]; norm_num [kDisagree]
  have htot : ∀ r : Bool × Fin 128,
      totalInf ((boolValuedEquiv 3 (boolFin128EquivCube r)).val) = (kTot8 r.2 : ℝ) / 8 := fun r ↦ by
    rw [totalInf_def, Fin.sum_univ_three, hcoord r 0, hcoord r 1, hcoord r 2]
    dsimp [kTot8]; push_cast; ring
  have hlog : ∀ r : Bool × Fin 128,
      Real.logb 2 (bbtInvariant ((boolValuedEquiv 3 (boolFin128EquivCube r)).val)) =
        - (((kRedPair r.2).1 : ℝ) / ((kRedPair r.2).2 : ℝ)) := fun r ↦ by
    obtain ⟨hred, _, hpos⟩ := kRedPair_spec r.2
    rw [log2_bbtInvariant, Fin.sum_univ_three, hcoord r 0, hcoord r 1, hcoord r 2]
    have hsum : (kDisagree 0 r.2 : ℝ) / 8 / (1 + (kDisagree 0 r.2 : ℝ) / 8) +
        (kDisagree 1 r.2 : ℝ) / 8 / (1 + (kDisagree 1 r.2 : ℝ) / 8) +
        (kDisagree 2 r.2 : ℝ) / 8 / (1 + (kDisagree 2 r.2 : ℝ) / 8) =
        (kPhiNum r.2 : ℝ) / (kPhiDen r.2 : ℝ) := by
      dsimp [kPhiNum, kPhiDen]
      have h0 : (0 : ℝ) < 8 + (kDisagree 0 r.2 : ℝ) := by positivity
      have h1 : (0 : ℝ) < 8 + (kDisagree 1 r.2 : ℝ) := by positivity
      have h2 : (0 : ℝ) < 8 + (kDisagree 2 r.2 : ℝ) := by positivity
      push_cast; field_simp [h0.ne', h1.ne', h2.ne']
    rw [hsum, neg_inj, div_eq_div_iff (Nat.cast_ne_zero.mpr (kPhiDen_pos r.2).ne')
      (Nat.cast_ne_zero.mpr hpos.ne')]
    exact_mod_cast hred
  have htot_iff : totalInf ((boolValuedEquiv 3 (boolFin128EquivCube p)).val) =
      totalInf ((boolValuedEquiv 3 (boolFin128EquivCube q)).val) ↔ kTot8 p.2 = kTot8 q.2 := by
    rw [htot p, htot q, div_eq_div_iff (by norm_num) (by norm_num)]
    exact ⟨fun h ↦ by exact_mod_cast (by linarith : (kTot8 p.2 : ℝ) = (kTot8 q.2 : ℝ)),
      fun h ↦ by rw [h]⟩
  have hbbt_iff : bbtInvariant ((boolValuedEquiv 3 (boolFin128EquivCube p)).val) =
      bbtInvariant ((boolValuedEquiv 3 (boolFin128EquivCube q)).val) ↔
      kRedPair p.2 = kRedPair q.2 := by
    obtain ⟨_, hc1, hp1⟩ := kRedPair_spec p.2; obtain ⟨_, hc2, hp2⟩ := kRedPair_spec q.2
    have hlog_inj : bbtInvariant ((boolValuedEquiv 3 (boolFin128EquivCube p)).val) =
          bbtInvariant ((boolValuedEquiv 3 (boolFin128EquivCube q)).val) ↔
        Real.logb 2 (bbtInvariant ((boolValuedEquiv 3 (boolFin128EquivCube p)).val)) =
          Real.logb 2 (bbtInvariant ((boolValuedEquiv 3 (boolFin128EquivCube q)).val)) := by
      refine ⟨congr_arg (Real.logb 2), fun h ↦ ?_⟩
      rw [← Real.rpow_logb two_pos one_lt_two.ne' (bbtInvariant_pos _), h,
        Real.rpow_logb two_pos one_lt_two.ne' (bbtInvariant_pos _)]
    rw [hlog_inj, hlog p, hlog q, neg_inj,
      div_eq_div_iff (Nat.cast_ne_zero.mpr hp1.ne') (Nat.cast_ne_zero.mpr hp2.ne')]
    norm_cast; refine ⟨fun hrel ↦ ?_, fun h ↦ by rw [h]⟩
    have hdvd12 : (kRedPair p.2).2 ∣ (kRedPair p.2).1 * (kRedPair q.2).2 :=
      hrel ▸ dvd_mul_left _ _
    have hdvd21 : (kRedPair q.2).2 ∣ (kRedPair q.2).1 * (kRedPair p.2).2 :=
      hrel.symm ▸ dvd_mul_left _ _
    have hden : (kRedPair p.2).2 = (kRedPair q.2).2 :=
      Nat.dvd_antisymm (hc1.symm.dvd_of_dvd_mul_left hdvd12) (hc2.symm.dvd_of_dvd_mul_left hdvd21)
    rw [hden] at hrel; exact Prod.ext (Nat.eq_of_mul_eq_mul_right hp2 hrel) hden
  rw [htot_iff, ne_eq, ne_eq, hbbt_iff]

private def uniquePairForTot (t : ℕ) : ℕ × ℕ :=
  match t with
  | 0 => (0, 1) | 6 => (3, 5) | 10 => (29, 35) | 12 => (1, 1)
  | 14 => (37, 35) | 18 => (9, 7) | _ => (3, 2)

private lemma fin128_red_classify :
    ∀ k : Fin 128,
      (kTot8 k = 8 → kRedPair k = (2, 3) ∨ kRedPair k = (1, 2)) ∧
        (kTot8 k = 16 → kRedPair k = (7, 6) ∨ kRedPair k = (1, 1)) ∧
        (kTot8 k ≠ 8 → kTot8 k ≠ 16 → kRedPair k = uniquePairForTot (kTot8 k)) := by decide

private lemma fin128_red_bucket_cards :
    (Finset.univ.filter (fun k : Fin 128 ↦ kTot8 k = 8 ∧ kRedPair k = (2, 3))).card = 12 ∧
      (Finset.univ.filter (fun k : Fin 128 ↦ kTot8 k = 8 ∧ kRedPair k = (1, 2))).card = 3 ∧
      (Finset.univ.filter (fun k : Fin 128 ↦ kTot8 k = 16 ∧ kRedPair k = (7, 6))).card = 12 ∧
      (Finset.univ.filter (fun k : Fin 128 ↦ kTot8 k = 16 ∧ kRedPair k = (1, 1))).card = 3 := by
  decide

private lemma card_fin128_sep_pairs :
    (Finset.univ.filter (fun p : Fin 128 × Fin 128 ↦
      kTot8 p.1 = kTot8 p.2 ∧ kRedPair p.1 ≠ kRedPair p.2)).card = 144 := by
  let B8a := Finset.univ.filter (fun k : Fin 128 ↦ kTot8 k = 8 ∧ kRedPair k = (2, 3))
  let B8b := Finset.univ.filter (fun k : Fin 128 ↦ kTot8 k = 8 ∧ kRedPair k = (1, 2))
  let B16a := Finset.univ.filter (fun k : Fin 128 ↦ kTot8 k = 16 ∧ kRedPair k = (7, 6))
  let B16b := Finset.univ.filter (fun k : Fin 128 ↦ kTot8 k = 16 ∧ kRedPair k = (1, 1))
  obtain ⟨h8a, h8b, h16a, h16b⟩ := fin128_red_bucket_cards
  have hset : Finset.univ.filter (fun p : Fin 128 × Fin 128 ↦
      kTot8 p.1 = kTot8 p.2 ∧ kRedPair p.1 ≠ kRedPair p.2) =
      (B8a ×ˢ B8b) ∪ (B8b ×ˢ B8a) ∪ (B16a ×ˢ B16b) ∪ (B16b ×ˢ B16a) := by
    ext ⟨k1, k2⟩
    obtain ⟨c1_8, c1_16, c1_o⟩ := fin128_red_classify k1
    obtain ⟨c2_8, c2_16, c2_o⟩ := fin128_red_classify k2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, Finset.mem_product,
      B8a, B8b, B16a, B16b]
    by_cases ht8 : kTot8 k1 = 8
    · refine ⟨fun ⟨ht, hne⟩ ↦ ?_, ?_⟩
      · have ht2 := ht.symm.trans ht8
        rcases c1_8 ht8 with r1 | r1 <;> rcases c2_8 ht2 with r2 | r2
        · exact absurd (r1.trans r2.symm) hne
        · exact Or.inl (Or.inl (Or.inl ⟨⟨ht8, r1⟩, ⟨ht2, r2⟩⟩))
        · exact Or.inl (Or.inl (Or.inr ⟨⟨ht8, r1⟩, ⟨ht2, r2⟩⟩))
        · exact absurd (r1.trans r2.symm) hne
      · rintro (((⟨⟨_, r1⟩, ⟨ht2, r2⟩⟩ | ⟨⟨_, r1⟩, ⟨ht2, r2⟩⟩) | ⟨⟨h16, _⟩, _⟩) | ⟨⟨h16, _⟩, _⟩)
        · exact ⟨ht8.trans ht2.symm, by rw [r1, r2]; decide⟩
        · exact ⟨ht8.trans ht2.symm, by rw [r1, r2]; decide⟩
        · omega
        · omega
    · by_cases ht16 : kTot8 k1 = 16
      · refine ⟨fun ⟨ht, hne⟩ ↦ ?_, ?_⟩
        · have ht2 := ht.symm.trans ht16
          rcases c1_16 ht16 with r1 | r1 <;> rcases c2_16 ht2 with r2 | r2
          · exact absurd (r1.trans r2.symm) hne
          · exact Or.inl (Or.inr ⟨⟨ht16, r1⟩, ⟨ht2, r2⟩⟩)
          · exact Or.inr ⟨⟨ht16, r1⟩, ⟨ht2, r2⟩⟩
          · exact absurd (r1.trans r2.symm) hne
        · rintro (((⟨⟨h8, _⟩, _⟩ | ⟨⟨h8, _⟩, _⟩) | ⟨⟨_, r1⟩, ⟨ht2, r2⟩⟩) | ⟨⟨_, r1⟩, ⟨ht2, r2⟩⟩)
          · exact absurd h8 ht8
          · exact absurd h8 ht8
          · exact ⟨ht16.trans ht2.symm, by rw [r1, r2]; decide⟩
          · exact ⟨ht16.trans ht2.symm, by rw [r1, r2]; decide⟩
      · refine ⟨fun ⟨ht, hne⟩ ↦
          absurd ((c1_o ht8 ht16).trans (ht ▸ (c2_o (ht ▸ ht8) (ht ▸ ht16)).symm)) hne, ?_⟩
        rintro (((⟨⟨h8, _⟩, _⟩ | ⟨⟨h8, _⟩, _⟩) | ⟨⟨h16, _⟩, _⟩) | ⟨⟨h16, _⟩, _⟩) <;> omega
  have hdisj1 : Disjoint (B8a ×ˢ B8b) (B8b ×ˢ B8a) := by
    rw [Finset.disjoint_left]; rintro ⟨_, _⟩ hm1 hm2
    simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and, B8a, B8b]
      at hm1 hm2
    exact absurd (hm1.1.2.symm.trans hm2.1.2) (by decide)
  have hdisj2 : Disjoint ((B8a ×ˢ B8b) ∪ (B8b ×ˢ B8a)) (B16a ×ˢ B16b) := by
    rw [Finset.disjoint_left]; rintro ⟨_, _⟩ hm1 hm2
    simp only [Finset.mem_union, Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and,
      B8a, B8b, B16a, B16b] at hm1 hm2; omega
  have hdisj3 : Disjoint ((B8a ×ˢ B8b) ∪ (B8b ×ˢ B8a) ∪ (B16a ×ˢ B16b)) (B16b ×ˢ B16a) := by
    rw [Finset.disjoint_left]; rintro ⟨_, _⟩ hm1 hm2
    simp only [Finset.mem_union, Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and,
      B8a, B8b, B16a, B16b] at hm1 hm2
    rcases hm1 with (h | h) | h
    · omega
    · omega
    · exact absurd (h.1.2.symm.trans hm2.1.2) (by decide)
  rw [hset, Finset.card_union_of_disjoint hdisj3, Finset.card_union_of_disjoint hdisj2,
    Finset.card_union_of_disjoint hdisj1, Finset.card_product, Finset.card_product,
    Finset.card_product, Finset.card_product, h8a, h8b, h16a, h16b]

/-- Among all $256$ Boolean-valued functions on $3$ variables, there are exactly $576$ ordered
pairs $(f, g)$ with identical total influence $I(f) = I(g)$ and distinct Banach–Butterfly
invariants $\mu(f) \neq \mu(g)$. -/
theorem card_ordered_separation_pairs_fin3 :
    Nat.card
        {p : {f : (Fin 3 → Bool) → ℝ // IsBoolValued f} ×
            {f : (Fin 3 → Bool) → ℝ // IsBoolValued f} //
          totalInf p.1.val = totalInf p.2.val ∧ bbtInvariant p.1.val ≠ bbtInvariant p.2.val} =
      576 := by
  classical
  let e := boolFin128EquivCube.trans (boolValuedEquiv 3)
  let R128 : Fin 128 → Fin 128 → Prop := fun k1 k2 ↦ kTot8 k1 = kTot8 k2 ∧ kRedPair k1 ≠ kRedPair k2
  have hequiv1 :
      {p : {f : (Fin 3 → Bool) → ℝ // IsBoolValued f} ×
          {f : (Fin 3 → Bool) → ℝ // IsBoolValued f} //
        totalInf p.1.val = totalInf p.2.val ∧ bbtInvariant p.1.val ≠ bbtInvariant p.2.val} ≃
      {r : (Bool × Fin 128) × (Bool × Fin 128) // R128 r.1.2 r.2.2} :=
    Equiv.subtypeEquiv (Equiv.prodCongr e.symm e.symm) fun ⟨p1, p2⟩ ↦ by
      obtain ⟨r1, rfl⟩ := e.surjective p1; obtain ⟨r2, rfl⟩ := e.surjective p2
      simp [e, R128, totalInf_and_bbtInvariant_boolFin128]
  have hequiv2 : {r : (Bool × Fin 128) × (Bool × Fin 128) // R128 r.1.2 r.2.2} ≃
      ((Bool × Bool) × {q : Fin 128 × Fin 128 // R128 q.1 q.2}) :=
    { toFun := fun ⟨⟨⟨b1, k1⟩, ⟨b2, k2⟩⟩, h⟩ ↦ ((b1, b2), ⟨(k1, k2), h⟩)
      invFun := fun ⟨⟨b1, b2⟩, ⟨⟨k1, k2⟩, h⟩⟩ ↦ ⟨((b1, k1), (b2, k2)), h⟩
      left_inv := fun ⟨⟨⟨_, _⟩, ⟨_, _⟩⟩, _⟩ ↦ rfl
      right_inv := fun ⟨⟨_, _⟩, ⟨⟨_, _⟩, _⟩⟩ ↦ rfl }
  rw [Nat.card_congr (hequiv1.trans hequiv2), Nat.card_eq_fintype_card, Fintype.card_prod,
    Fintype.card_prod, Fintype.card_bool, Fintype.card_subtype, card_fin128_sep_pairs]

private lemma two_mul_card_powersetCard_two {β : Type*} [Fintype β] {R : β → β → Prop}
    [DecidableRel R] (hirr : ∀ a, ¬ R a a) (hsym : ∀ a b, R a b → R b a) :
    2 * ((Finset.univ : Finset β).powersetCard 2 |>.filter
        (fun s ↦ ∃ a ∈ s, ∃ b ∈ s, R a b)).card =
      (Finset.univ.filter (fun p : β × β ↦ R p.1 p.2)).card := by
  classical
  let S_ord : Finset (β × β) := Finset.univ.filter (fun p : β × β ↦ R p.1 p.2)
  let S_unord : Finset (Finset β) :=
    (Finset.univ : Finset β).powersetCard 2 |>.filter (fun s ↦ ∃ a ∈ s, ∃ b ∈ s, R a b)
  have hmaps : ∀ p ∈ S_ord, ({p.1, p.2} : Finset β) ∈ S_unord := by
    rintro ⟨a, b⟩ hp
    have habR : R a b := (Finset.mem_filter.mp hp).2
    have hab : a ≠ b := fun heq ↦ hirr a (heq ▸ habR)
    rw [Finset.mem_filter, Finset.mem_powersetCard]
    exact ⟨⟨Finset.subset_univ _, Finset.card_pair hab⟩, a, by simp, b, by simp, habR⟩
  have hfiber : ∀ s ∈ S_unord,
      (S_ord.filter (fun p : β × β ↦ ({p.1, p.2} : Finset β) = s)).card = 2 := fun s hs ↦ by
    obtain ⟨hpow, a, ha, b, hb, habR⟩ := Finset.mem_filter.mp hs
    have hab_ne : a ≠ b := fun heq ↦ hirr a (heq ▸ habR)
    have hs_eq : s = {a, b} := by
      refine (Finset.eq_of_subset_of_card_le (fun x hx ↦ ?_)
        (by rw [(Finset.mem_powersetCard.mp hpow).2, Finset.card_pair hab_ne])).symm
      rcases Finset.mem_insert.mp hx with rfl | hx'
      · exact ha
      · exact Finset.mem_singleton.mp hx' ▸ hb
    have hfilt_eq : S_ord.filter (fun p : β × β ↦ ({p.1, p.2} : Finset β) = s) =
        {(a, b), (b, a)} := by
      ext ⟨x, y⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, hs_eq, Finset.mem_insert,
        Finset.mem_singleton, Prod.mk.injEq, S_ord]
      refine ⟨fun ⟨_, hpair⟩ ↦ ?_, ?_⟩
      · have hx_mem : x ∈ ({a, b} : Finset β) := by rw [← hpair]; simp
        have hy_mem : y ∈ ({a, b} : Finset β) := by rw [← hpair]; simp
        have ha_mem : a ∈ ({x, y} : Finset β) := by rw [hpair]; simp
        have hb_mem : b ∈ ({x, y} : Finset β) := by rw [hpair]; simp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx_mem hy_mem ha_mem hb_mem
        rcases hx_mem with rfl | rfl <;> rcases hy_mem with rfl | rfl
        · exfalso; rcases hb_mem with h | h <;> exact hab_ne h.symm
        · exact Or.inl ⟨rfl, rfl⟩
        · exact Or.inr ⟨rfl, rfl⟩
        · exfalso; rcases ha_mem with h | h <;> exact hab_ne h
      · rintro (⟨hx, hy⟩ | ⟨hx, hy⟩)
        · rw [hx, hy]; exact ⟨habR, rfl⟩
        · rw [hx, hy]; exact ⟨hsym a b habR, Finset.pair_comm b a⟩
    rw [hfilt_eq, Finset.card_pair (fun h ↦ hab_ne (Prod.mk.inj h).1)]
  have hsum := (Finset.card_eq_sum_card_fiberwise hmaps).symm
  rw [Finset.sum_congr rfl hfiber, Finset.sum_const, smul_eq_mul, mul_comm] at hsum; exact hsum

/-- Among all $256$ Boolean-valued functions on $3$ variables, there are exactly $288$ unordered
$2$-element subsets $\{f, g\}$ with identical total influence $I(f) = I(g)$ and distinct
Banach–Butterfly invariants $\mu(f) \neq \mu(g)$. -/
theorem card_unordered_separation_pairs_fin3 :
    Nat.card
        {s : Finset {f : (Fin 3 → Bool) → ℝ // IsBoolValued f} //
          s ∈ (Finset.univ : Finset {f : (Fin 3 → Bool) → ℝ // IsBoolValued f}).powersetCard 2 ∧
            ∃ f ∈ s, ∃ g ∈ s,
              totalInf f.val = totalInf g.val ∧ bbtInvariant f.val ≠ bbtInvariant g.val} =
      288 := by
  classical
  have hord := card_ordered_separation_pairs_fin3
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype] at hord ⊢
  have htwo := two_mul_card_powersetCard_two
    (β := {f : (Fin 3 → Bool) → ℝ // IsBoolValued f})
    (R := fun f g ↦ totalInf f.val = totalInf g.val ∧ bbtInvariant f.val ≠ bbtInvariant g.val)
    (fun _ h ↦ h.2 rfl) (fun _ _ h ↦ ⟨h.1.symm, h.2.symm⟩)
  have hcongr : (Finset.univ : Finset (Finset {f : (Fin 3 → Bool) → ℝ // IsBoolValued f})).filter
      (fun s ↦ s ∈ Finset.univ.powersetCard 2 ∧ ∃ f ∈ s, ∃ g ∈ s,
        totalInf f.val = totalInf g.val ∧ bbtInvariant f.val ≠ bbtInvariant g.val) =
      ((Finset.univ : Finset {f : (Fin 3 → Bool) → ℝ // IsBoolValued f}).powersetCard 2).filter
        (fun s ↦ ∃ f ∈ s, ∃ g ∈ s, totalInf f.val = totalInf g.val ∧
          bbtInvariant f.val ≠ bbtInvariant g.val) := by ext s; simp
  rw [hcongr]; omega

/-- The number of unordered $2$-element separation pairs at $n = 3$ does not equal $122$. -/
theorem card_unordered_separation_pairs_fin3_ne_122 :
    Nat.card
        {s : Finset {f : (Fin 3 → Bool) → ℝ // IsBoolValued f} //
          s ∈ (Finset.univ : Finset {f : (Fin 3 → Bool) → ℝ // IsBoolValued f}).powersetCard 2 ∧
            ∃ f ∈ s, ∃ g ∈ s,
              totalInf f.val = totalInf g.val ∧ bbtInvariant f.val ≠ bbtInvariant g.val} ≠
      122 := by rw [card_unordered_separation_pairs_fin3]; decide

/-! ### Section 6: Heuristic Mask Generation, Multi-Start Greedy Repair, and Fourier Rounding -/

/-- Thresholded Walsh–Fourier heuristic mask assigning $\mathrm{sign}(\widehat{f}(S)) \in
\{-1, +1\}$ when $|\widehat{f}(S)| > \tau$ and $0$ otherwise. -/
def heuristicMask {n : ℕ} (τ : ℝ) (f : (Fin n → Bool) → ℝ) (S : Finset (Fin n)) : ℤ :=
  by classical exact if τ < |fourierCoeff f S| then if 0 < fourierCoeff f S then 1 else -1 else 0

lemma heuristicMask_def {n : ℕ} (τ : ℝ) (f : (Fin n → Bool) → ℝ) (S : Finset (Fin n)) :
    heuristicMask τ f S = (by
      classical
      exact if τ < |fourierCoeff f S| then if 0 < fourierCoeff f S then 1 else -1 else 0) := by rfl

/-- Every thresholded Fourier mask `heuristicMask τ f` is ternary. -/
theorem isTernaryWeight_heuristicMask {n : ℕ} (τ : ℝ) (f : (Fin n → Bool) → ℝ) :
    IsTernaryWeight (heuristicMask τ f) := by
  classical rw [isTernaryWeight_iff]; intro S; rw [heuristicMask_def]; split_ifs <;> simp

/-- For nonnegative thresholds $\tau \ge 0$, `heuristicMask τ f` casts to `realSign (fourierCoeff f
S)` above threshold $\tau$ and $0$ otherwise. -/
theorem cast_heuristicMask_of_nonneg {n : ℕ} {τ : ℝ} (hτ : 0 ≤ τ) (f : (Fin n → Bool) → ℝ)
    (S : Finset (Fin n)) :
    ((heuristicMask τ f S : ℤ) : ℝ) =
      by classical exact if τ < |fourierCoeff f S| then realSign (fourierCoeff f S) else 0 := by
  classical
  rw [heuristicMask_def, realSign_apply]
  rcases lt_trichotomy (fourierCoeff f S) 0 with hlt | hz | hgt
  · by_cases h1 : τ < |fourierCoeff f S| <;> simp [h1, not_lt.mpr hlt.le, hlt]
  · simp [hz, not_lt.mpr hτ]
  · by_cases h1 : τ < |fourierCoeff f S| <;> simp [h1, hgt]

/-- Set of hypercube inputs violated by an integer Walsh mask $w$, i.e. inputs $x$ with
$f(x)\,(H_n w)_x \le 0$. -/
def violationSet {n : ℕ} (f : (Fin n → Bool) → ℝ) (w : Finset (Fin n) → ℤ) :
    Finset (Fin n → Bool) := by
  classical
  exact (@Finset.univ (Fin n → Bool) instFintypeBoolCube).filter
    (fun x ↦ f x * (walshHadamardMatrix n).mulVec (fun S ↦ (w S : ℝ)) x ≤ 0)

lemma violationSet_def {n : ℕ} (f : (Fin n → Bool) → ℝ) (w : Finset (Fin n) → ℤ) :
    violationSet f w = (by
      classical
      exact (@Finset.univ (Fin n → Bool) instFintypeBoolCube).filter
        (fun x ↦ f x * (walshHadamardMatrix n).mulVec (fun S ↦ (w S : ℝ)) x ≤ 0)) := by rfl

@[simp, grind =] lemma mem_violationSet_iff {n : ℕ} {f : (Fin n → Bool) → ℝ}
    {w : Finset (Fin n) → ℤ} {x : Fin n → Bool} :
    x ∈ violationSet f w ↔ f x * (walshHadamardMatrix n).mulVec (fun S ↦ (w S : ℝ)) x ≤ 0 := by
  classical rw [violationSet_def, Finset.mem_filter]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨@Finset.mem_univ (Fin n → Bool) instFintypeBoolCube x, h⟩⟩

/-- For a Boolean-valued function $f$ and ternary mask $w$, the violation set is empty if and only
if $w$ is a valid ternary PTF representation of $f$. -/
theorem violationSet_eq_empty_iff_isTernaryPTF {n : ℕ} {f : (Fin n → Bool) → ℝ}
    {w : Finset (Fin n) → ℤ} (hf : IsBoolValued f) (hw : IsTernaryWeight w) :
    violationSet f w = ∅ ↔ IsTernaryPTF f w := by
  rw [Finset.eq_empty_iff_forall_notMem, isTernaryPTF_iff_pos_margin hf]
  simp only [mem_violationSet_iff, not_le]; exact ⟨fun h ↦ ⟨hw, h⟩, fun ⟨_, h⟩ ↦ h⟩

/-- Violation gradient $\delta_S(V) = \sum_{x \in V} f(x)\,\chi_S(x)$ accumulated over a subset
$V$ of hypercube inputs. -/
def violationGradient {n : ℕ} (V : Finset (Fin n → Bool)) (f : (Fin n → Bool) → ℝ)
    (S : Finset (Fin n)) : ℝ := ∑ x ∈ V, f x * walshChar S x

lemma violationGradient_def {n : ℕ} (V : Finset (Fin n → Bool)) (f : (Fin n → Bool) → ℝ)
    (S : Finset (Fin n)) : violationGradient V f S = ∑ x ∈ V, f x * walshChar S x := by rfl

@[simp, grind =] lemma violationGradient_apply {n : ℕ} (V : Finset (Fin n → Bool))
    (f : (Fin n → Bool) → ℝ) (S : Finset (Fin n)) :
    violationGradient V f S = ∑ x ∈ V, f x * walshChar S x := by rfl

/-- Full violation gradient $\delta = f^\top H_n$ over the entire Boolean hypercube. -/
def fullViolationGradient {n : ℕ} (f : (Fin n → Bool) → ℝ) : Finset (Fin n) → ℝ :=
  violationGradient (@Finset.univ (Fin n → Bool) instFintypeBoolCube) f

lemma fullViolationGradient_def {n : ℕ} (f : (Fin n → Bool) → ℝ) :
    fullViolationGradient f =
      violationGradient (@Finset.univ (Fin n → Bool) instFintypeBoolCube) f := by rfl

@[simp, grind =] lemma fullViolationGradient_apply {n : ℕ} (f : (Fin n → Bool) → ℝ)
    (S : Finset (Fin n)) :
    fullViolationGradient f S =
      ∑ x ∈ (@Finset.univ (Fin n → Bool) instFintypeBoolCube), f x * walshChar S x := by rfl

/-- Matrix–vector identity $\delta = H_n^\top f$ for the full violation gradient. -/
theorem fullViolationGradient_eq_transpose_mulVec {n : ℕ} (f : (Fin n → Bool) → ℝ) :
    fullViolationGradient f = (walshHadamardMatrix n).transpose.mulVec f := by
  ext S; rw [fullViolationGradient_apply, Matrix.mulVec, dotProduct]
  rw [show (@Finset.univ (Fin n → Bool) instFintypeBoolCube) = Finset.univ by ext x; simp]
  exact Finset.sum_congr rfl fun x _ ↦ by simp [mul_comm]

/-- Clipping map $\mathrm{clip}_{\{-1, 0, +1\}}(z) = \max(-1, \min(1, z))$ onto ternary integers. -/
def ternaryClip (z : ℤ) : ℤ := max (-1) (min 1 z)

lemma ternaryClip_def : ternaryClip = fun z : ℤ ↦ max (-1) (min 1 z) := by rfl

@[simp, grind =] lemma ternaryClip_apply (z : ℤ) : ternaryClip z = max (-1) (min 1 z) := by rfl

/-- Composing any integer vector with `ternaryClip` produces a ternary weight vector. -/
theorem isTernaryWeight_comp_ternaryClip {α : Type*} (w : α → ℤ) :
    IsTernaryWeight (fun a ↦ ternaryClip (w a)) := by
  rw [isTernaryWeight_iff]; intro a; rw [ternaryClip_apply]; omega

/-- Integer-valued sign function on $\mathbb{R}$ taking $+1$ on $(0, \infty)$, $-1$ on
$(-\infty, 0)$, and $0$ at $0$. -/
def intSign (t : ℝ) : ℤ := by classical exact if 0 < t then 1 else if t < 0 then -1 else 0

lemma intSign_def :
    intSign = fun t : ℝ ↦ by classical exact if 0 < t then 1 else if t < 0 then -1 else 0 := by rfl

lemma intSign_apply (t : ℝ) :
    intSign t = by classical exact if 0 < t then 1 else if t < 0 then -1 else 0 := by rfl

@[simp] lemma cast_intSign (t : ℝ) : ((intSign t : ℤ) : ℝ) = realSign t := by
  classical rw [intSign_apply, realSign_apply]
  rcases lt_trichotomy t 0 with hlt | rfl | hgt
  · simp [not_lt.mpr hlt.le, hlt]
  · simp
  · simp [hgt]

private lemma intSign_mem (t : ℝ) : intSign t = -1 ∨ intSign t = 0 ∨ intSign t = 1 := by
  classical rw [intSign_apply]; split_ifs <;> simp

/-- Candidate single-coordinate clipped gradient update
$w' = w[S \mapsto \mathrm{clip}_{\{-1, 0, +1\}}(w_S + \mathrm{sign}(\delta_S(V)))]$ at subset
$S$. -/
def greedyCandidateUpdate {n : ℕ} (f : (Fin n → Bool) → ℝ) (w : Finset (Fin n) → ℤ)
    (S : Finset (Fin n)) : Finset (Fin n) → ℤ :=
  Function.update w S (ternaryClip (w S + intSign (violationGradient (violationSet f w) f S)))

lemma greedyCandidateUpdate_def {n : ℕ} (f : (Fin n → Bool) → ℝ) (w : Finset (Fin n) → ℤ)
    (S : Finset (Fin n)) : greedyCandidateUpdate f w S =
      Function.update w S
        (ternaryClip (w S + intSign (violationGradient (violationSet f w) f S))) := by rfl

/-- Single-coordinate clipped updates preserve ternary weights. -/
theorem isTernaryWeight_greedyCandidateUpdate {n : ℕ} (f : (Fin n → Bool) → ℝ)
    {w : Finset (Fin n) → ℤ} (hw : IsTernaryWeight w) (S : Finset (Fin n)) :
    IsTernaryWeight (greedyCandidateUpdate f w S) := by
  rw [isTernaryWeight_iff]; intro T; rw [greedyCandidateUpdate_def]
  by_cases hTS : T = S
  · subst hTS; simp only [Function.update_self, ternaryClip_apply]; omega
  · rw [Function.update_of_ne hTS]; exact isTernaryWeight_iff.mp hw T

/-- Single step of greedy ternary repair: among all coordinates $S$ whose clipped gradient update
strictly decreases $|V|$, chooses one maximizing $|\delta_S(V)|$, or returns `none` if no update
reduces $|V|$. -/
def greedyRepairStep {n : ℕ} (f : (Fin n → Bool) → ℝ) (w : Finset (Fin n) → ℤ) :
    Option (Finset (Fin n) → ℤ) := by
  classical
  let V := violationSet f w
  let cand : Finset (Finset (Fin n)) := Finset.univ.filter
    (fun S ↦ (violationSet f (greedyCandidateUpdate f w S)).card < V.card)
  exact if h : cand.Nonempty then
    some (greedyCandidateUpdate f w
      (Classical.choose (Finset.exists_max_image cand (fun S ↦ |violationGradient V f S|) h)))
  else none

/-- Whenever `greedyRepairStep` returns `some w'`, $w'$ is ternary (when $w$ is ternary), strictly
decreases the violation-set cardinality, and arises from a coordinate maximizing $|\delta_S(V)|$
among all violation-reducing candidates. -/
theorem greedyRepairStep_spec {n : ℕ} {f : (Fin n → Bool) → ℝ} {w w' : Finset (Fin n) → ℤ}
    (hw : IsTernaryWeight w) (hstep : greedyRepairStep f w = some w') :
    IsTernaryWeight w' ∧ (violationSet f w').card < (violationSet f w).card ∧
      ∃ S_star : Finset (Fin n), w' = greedyCandidateUpdate f w S_star ∧
        ∀ S : Finset (Fin n),
          (violationSet f (greedyCandidateUpdate f w S)).card < (violationSet f w).card →
            |violationGradient (violationSet f w) f S| ≤
              |violationGradient (violationSet f w) f S_star| := by
  classical
  dsimp [greedyRepairStep] at hstep; split_ifs at hstep with hne; injection hstep with hw'
  let V := violationSet f w
  let cand : Finset (Finset (Fin n)) := Finset.univ.filter
    (fun S ↦ (violationSet f (greedyCandidateUpdate f w S)).card < V.card)
  let hmax := Classical.choose_spec
    (Finset.exists_max_image cand (fun S ↦ |violationGradient V f S|) hne)
  let S_star := Classical.choose
    (Finset.exists_max_image cand (fun S ↦ |violationGradient V f S|) hne)
  rw [← hw']
  exact ⟨isTernaryWeight_greedyCandidateUpdate f hw S_star, (Finset.mem_filter.mp hmax.1).2,
    S_star, rfl, fun S hS ↦ hmax.2 S (Finset.mem_filter.mpr ⟨Finset.mem_univ S, hS⟩)⟩

/-- Bounded-iteration greedy ternary repair: checks whether the violation set is empty and
iteratively applies `greedyRepairStep` for at most $T$ updates. -/
def greedyRepair {n : ℕ} :
    ℕ → ((Fin n → Bool) → ℝ) → (Finset (Fin n) → ℤ) → Option (Finset (Fin n) → ℤ)
  | 0, f, w => by classical exact if violationSet f w = ∅ then some w else none
  | t + 1, f, w => by
      classical
      exact if violationSet f w = ∅ then some w
        else match greedyRepairStep f w with | some w' => greedyRepair t f w' | none => none

lemma greedyRepair_zero {n : ℕ} (f : (Fin n → Bool) → ℝ) (w : Finset (Fin n) → ℤ) :
    greedyRepair 0 f w = by classical exact if violationSet f w = ∅ then some w else none := by rfl

/-- **Soundness of Greedy Ternary Repair**: whenever `greedyRepair` returns `some w'` from a
ternary initial mask $w$ on a Boolean-valued function $f$, $w'$ is a valid ternary PTF
representation of $f$. -/
theorem isTernaryPTF_of_greedyRepair_eq_some {n : ℕ} :
    ∀ {T : ℕ} {f : (Fin n → Bool) → ℝ} {w w' : Finset (Fin n) → ℤ},
      IsBoolValued f → IsTernaryWeight w → greedyRepair T f w = some w' → IsTernaryPTF f w'
  | 0, f, w, w', hf, hw, h => by
    classical simp only [greedyRepair] at h; split_ifs at h with hV; injection h with hw'
    exact hw' ▸ (violationSet_eq_empty_iff_isTernaryPTF hf hw).mp hV
  | t + 1, f, w, w', hf, hw, h => by
    classical simp only [greedyRepair] at h; split_ifs at h with hV
    · injection h with hw'; exact hw' ▸ (violationSet_eq_empty_iff_isTernaryPTF hf hw).mp hV
    · cases hstep : greedyRepairStep f w with
      | none => simp [hstep] at h
      | some w_mid =>
        simp only [hstep] at h
        exact isTernaryPTF_of_greedyRepair_eq_some hf (greedyRepairStep_spec hw hstep).1 h

/-- Canonical duplicate-free enumeration of all $2^n$ subsets of $\mathrm{Fin}\,n$. -/
def cubeSubsetsList : ∀ n : ℕ, List (Finset (Fin n))
  | 0 => [∅]
  | n + 1 => (cubeSubsetsList n).map (Finset.map (Fin.succEmb n)) ++
      (cubeSubsetsList n).map (fun S ↦ insert 0 (S.map (Fin.succEmb n)))

/-- Top-$k$ signed ternary mask formed by sorting all $2^n$ subsets $S \subseteq \mathrm{Fin}\,n$
in non-increasing order of $|g(S)|$ and assigning $\mathrm{sign}(g(S))$ to the first $k$ subsets
and $0$ elsewhere. -/
def topKSignedMask {n : ℕ} (g : Finset (Fin n) → ℝ) (k : ℕ) (S : Finset (Fin n)) : ℤ := by
  classical
  let sorted := (cubeSubsetsList n).mergeSort (fun A B ↦ decide (|g B| ≤ |g A|))
  exact if S ∈ sorted.take k then intSign (g S) else 0

lemma topKSignedMask_def {n : ℕ} (g : Finset (Fin n) → ℝ) (k : ℕ) (S : Finset (Fin n)) :
    topKSignedMask g k S = (by
      classical
      let sorted := (cubeSubsetsList n).mergeSort (fun A B ↦ decide (|g B| ≤ |g A|))
      exact if S ∈ sorted.take k then intSign (g S) else 0) := by rfl

/-- Every `topKSignedMask g k` is a ternary weight vector. -/
theorem isTernaryWeight_topKSignedMask {n : ℕ} (g : Finset (Fin n) → ℝ) (k : ℕ) :
    IsTernaryWeight (topKSignedMask g k) := by
  classical rw [isTernaryWeight_iff]; intro S; rw [topKSignedMask_def]; dsimp only; split_ifs
  · exact intSign_mem (g S)
  · simp

/-- Deterministic multi-start ternary repair combining (1) greedy repair from `heuristicMask τ₀ f`,
(2) greedy repair across thresholds $\tau \in \{0.01, 0.1, 0.2, 0.3\}$, and (3) exact sign
verification of top-$k$ signed masks of `fullViolationGradient f` for $k = 1, \dots, 2^n$. -/
def multiStartRepair {n : ℕ} (τ₀ : ℝ) (T : ℕ) (f : (Fin n → Bool) → ℝ) :
    Option (Finset (Fin n) → ℤ) := by
  classical
  exact match greedyRepair T f (heuristicMask τ₀ f) with
    | some w => some w
    | none => match ([1 / 100, 1 / 10, 1 / 5, 3 / 10] : List ℝ).findSome?
          (fun τ ↦ greedyRepair T f (heuristicMask τ f)) with
      | some w => some w
      | none => (List.range (2 ^ n)).findSome? fun j ↦
          let w₀ := topKSignedMask (fullViolationGradient f) (j + 1)
          if violationSet f w₀ = ∅ then some w₀ else none

lemma multiStartRepair_def {n : ℕ} (τ₀ : ℝ) (T : ℕ) (f : (Fin n → Bool) → ℝ) :
    multiStartRepair τ₀ T f = (by
      classical
      exact match greedyRepair T f (heuristicMask τ₀ f) with
        | some w => some w
        | none => match ([1 / 100, 1 / 10, 1 / 5, 3 / 10] : List ℝ).findSome?
              (fun τ ↦ greedyRepair T f (heuristicMask τ f)) with
          | some w => some w
          | none => (List.range (2 ^ n)).findSome? fun j ↦
              let w₀ := topKSignedMask (fullViolationGradient f) (j + 1)
              if violationSet f w₀ = ∅ then some w₀ else none) := by rfl

/-- **Soundness of Multi-Start Ternary Repair**: whenever `multiStartRepair` returns `some w` on a
Boolean-valued function $f$, $w$ is a valid ternary PTF representation of $f$. -/
theorem isTernaryPTF_of_multiStartRepair_eq_some {n : ℕ} {τ₀ : ℝ} {T : ℕ}
    {f : (Fin n → Bool) → ℝ} (hf : IsBoolValued f) {w : Finset (Fin n) → ℤ}
    (h : multiStartRepair τ₀ T f = some w) : IsTernaryPTF f w := by
  classical rw [multiStartRepair_def] at h
  cases h1 : greedyRepair T f (heuristicMask τ₀ f) with
  | some w1 =>
    rw [h1] at h; injection h with hw
    exact hw ▸ isTernaryPTF_of_greedyRepair_eq_some hf (isTernaryWeight_heuristicMask τ₀ f) h1
  | none =>
    rw [h1] at h
    cases h2 : ([1 / 100, 1 / 10, 1 / 5, 3 / 10] : List ℝ).findSome?
        (fun τ ↦ greedyRepair T f (heuristicMask τ f)) with
    | some w2 =>
      rw [h2] at h; injection h with hw
      obtain ⟨_, τ, _, _, hτ, _⟩ := List.findSome?_eq_some_iff.mp h2
      exact hw ▸ isTernaryPTF_of_greedyRepair_eq_some hf (isTernaryWeight_heuristicMask τ f) hτ
    | none =>
      rw [h2] at h; obtain ⟨_, j, _, _, hj, _⟩ := List.findSome?_eq_some_iff.mp h
      dsimp at hj; split_ifs at hj with hV; injection hj with hw
      exact hw ▸ (violationSet_eq_empty_iff_isTernaryPTF hf
        (isTernaryWeight_topKSignedMask (fullViolationGradient f) (j + 1))).mp hV

/-- For every Walsh character $\chi_S$ and threshold $\tau_0 \in [0, 1)$, `multiStartRepair τ₀ T`
succeeds and returns `some (heuristicMask τ₀ (walshChar S))`. -/
theorem multiStartRepair_walshChar_eq_some {n : ℕ} {τ₀ : ℝ} (hτ₀ : 0 ≤ τ₀) (hτ₁ : τ₀ < 1)
    (T : ℕ) (S : Finset (Fin n)) :
    multiStartRepair τ₀ T (walshChar S) = some (heuristicMask τ₀ (walshChar S)) := by
  classical
  have hmask : ∀ U : Finset (Fin n),
      ((heuristicMask τ₀ (walshChar S) U : ℤ) : ℝ) = if U = S then 1 else 0 := fun U ↦ by
    rw [cast_heuristicMask_of_nonneg hτ₀, fourierCoeff_walshChar]
    by_cases hUS : S = U
    · subst hUS; simp [hτ₁]
    · simp [hUS, Ne.symm hUS, not_lt.mpr hτ₀]
  have hV : violationSet (walshChar S) (heuristicMask τ₀ (walshChar S)) = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]; intro x; rw [mem_violationSet_iff, not_le]
    have hmul : (walshHadamardMatrix n).mulVec
        (fun U ↦ ((heuristicMask τ₀ (walshChar S) U : ℤ) : ℝ)) x = walshChar S x := by
      simp [Matrix.mulVec, dotProduct, hmask]
    rw [hmul, walshChar_mul_self]; exact zero_lt_one
  have hg : greedyRepair T (walshChar S) (heuristicMask τ₀ (walshChar S)) =
      some (heuristicMask τ₀ (walshChar S)) := by cases T <;> simp [greedyRepair, hV]
  rw [multiStartRepair_def, hg]

/-- **Full Violation Gradient Scaling Identity**: for every subset $S \subseteq \mathrm{Fin}\,n$,
$\delta_S = (f^\top H_n)_S = 2^n \widehat{f}(S)$. -/
theorem fullViolationGradient_eq_two_pow_mul_fourierCoeff {n : ℕ} (f : (Fin n → Bool) → ℝ)
    (S : Finset (Fin n)) : fullViolationGradient f S = (2 : ℝ) ^ n * fourierCoeff f S := by
  rw [fullViolationGradient_apply, fourierCoeff_def, cubeInner_def, cubeExpect_def,
    Fintype.card_fin]
  exact (mul_div_cancel₀ _ (by positivity : (2 : ℝ) ^ n ≠ 0)).symm

/-- Because $2^n > 0$, the full violation gradient has the exact same pointwise sign as the
Walsh–Fourier spectrum: $\mathrm{sign}(\delta_S) = \mathrm{sign}(\widehat{f}(S))$. -/
theorem realSign_fullViolationGradient {n : ℕ} (f : (Fin n → Bool) → ℝ) (S : Finset (Fin n)) :
    realSign (fullViolationGradient f S) = realSign (fourierCoeff f S) := by
  rw [fullViolationGradient_eq_two_pow_mul_fourierCoeff]
  have hpos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  rcases lt_trichotomy (fourierCoeff f S) 0 with hlt | hzero | hgt
  · rw [realSign_of_neg (mul_neg_of_pos_of_neg hpos hlt), realSign_of_neg hlt]
  · rw [hzero, mul_zero, realSign_zero]
  · rw [realSign_of_pos (mul_pos hpos hgt), realSign_of_pos hgt]

/-- Magnitude ordering of the full violation gradient coincides with magnitude ordering of the
Walsh–Fourier coefficients: $|\delta_S| \le |\delta_T| \iff |\widehat{f}(S)| \le
|\widehat{f}(T)|$. -/
theorem abs_fullViolationGradient_le_iff {n : ℕ} (f : (Fin n → Bool) → ℝ)
    (S T : Finset (Fin n)) :
    |fullViolationGradient f S| ≤ |fullViolationGradient f T| ↔
      |fourierCoeff f S| ≤ |fourierCoeff f T| := by
  rw [fullViolationGradient_eq_two_pow_mul_fourierCoeff,
    fullViolationGradient_eq_two_pow_mul_fourierCoeff]
  have hpos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  rw [abs_mul, abs_mul, abs_of_pos hpos, mul_le_mul_iff_right₀ hpos]

/-- **Equivalence of Strategy 3 and Sorted Walsh–Fourier Rounding**: the top-$k$ signed mask of the
full violation gradient equals the top-$k$ signed mask of the Walsh–Fourier coefficients for every
$k$. -/
theorem topKSignedMask_fullViolationGradient_eq_fourierCoeff {n : ℕ} (f : (Fin n → Bool) → ℝ)
    (k : ℕ) : topKSignedMask (fullViolationGradient f) k = topKSignedMask (fourierCoeff f) k := by
  classical ext S; rw [topKSignedMask_def, topKSignedMask_def]
  have hcmp : (fun A B : Finset (Fin n) ↦
      decide (|fullViolationGradient f B| ≤ |fullViolationGradient f A|)) =
      (fun A B : Finset (Fin n) ↦ decide (|fourierCoeff f B| ≤ |fourierCoeff f A|)) := by
    ext A B; rw [decide_eq_decide]; exact abs_fullViolationGradient_le_iff f B A
  have hsgn : intSign (fullViolationGradient f S) = intSign (fourierCoeff f S) := by
    have h := realSign_fullViolationGradient f S
    rw [← cast_intSign, ← cast_intSign] at h; exact_mod_cast h
  rw [hcmp, hsgn]

end Papers.arxiv_2605_01637
end
