module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sophie Zhu, "Connected components of the
   ranges of twisted divisor functions on number fields", arXiv:2605.26482v1,
   https://arxiv.org/abs/2605.26482v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.NumberTheory.Padics.HeightOneSpectrum
public import Mathlib.RingTheory.Ideal.Over
public import Mathlib.RingTheory.RamificationInertia.Inertia
public import Mathlib.Topology.Algebra.InfiniteSum.Group
public import Papers.arxiv_2605_26482.Defs
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.Analysis.SumIntegralComparisons
import Mathlib.Data.Nat.ChineseRemainder
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.FieldTheory.PrimitiveElement
import Mathlib.FieldTheory.Separable
import Mathlib.NumberTheory.NumberField.Ideal.KummerDedekind
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.Polynomial.Eisenstein.Basic
import Mathlib.RingTheory.Polynomial.GaussLemma
import TauCeti.Analysis.SpecialFunctions.Log.NegLogOneSub
import TauCeti.NumberTheory.ArithmeticDirichletSeries.Convergence
import TauCeti.NumberTheory.ArithmeticDirichletSeries.EulerProduct.Logarithm.DedekindZeta.Basic
import TauCeti.NumberTheory.ArithmeticDirichletSeries.ResidueDegree
import TauCeti.NumberTheory.NumberField.Ideal.KummerDedekind
import TauCeti.NumberTheory.NumberField.Index.Discriminant
import TauCeti.NumberTheory.NumberField.Index.Exponent
import TauCeti.NumberTheory.NumberField.PrimeIdeal
import TauCeti.NumberTheory.NumberField.ResidueDegree
import TauCeti.NumberTheory.RamificationInertia.Splitting
import TauCeti.RingTheory.DedekindDomain.Ideal.Basic

/-!
# Unbounded connected components at fixed degree

This module formalizes under standard Lean axioms the fixed-degree unboundedness result for the
trivial-character divisor range on number fields: for every real `r > 1` and every integer `s ≥ 2`,
the connected-component count `C_{r, K, 1}` is unbounded over number fields `K` of degree
`[K : ℚ] = s`.

## Main declarations

* `Papers.arxiv_2605_26482.IsMightyNorm`: predicate for an `r`-mighty prime-ideal norm `d > 1`
  of `K`, and its `_iff` lemma `isMightyNorm_iff`.
* `Papers.arxiv_2605_26482.enatCard_ge_succ_of_isMightyNorm`: `M` strictly increasing `r`-mighty
  norms of `K` force at least `M + 1` connected components in the closure of `\sigma_{r,K,1}(I_K)`.
* `Papers.arxiv_2605_26482.exists_prime_seq_for_mighty_norms`: existence of a sparse sequence
  of rational primes satisfying the analytic separation estimates needed for `r`-mighty norms.
* `Papers.arxiv_2605_26482.exists_numberField_splits_and_inert`: existence of a degree-`s`
  number field in which a given finite set of rational primes `> s` splits completely and another
  disjoint finite set of rational primes remains inert.
* `Papers.arxiv_2605_26482.unbounded_connectedComponentCount_of_finrank_eq`: for any `r > 1`,
  `s ≥ 2`, and `M : ℕ`, there exists a number field `K` of degree `s` over `ℚ` with
  `M < C_{r, K, 1}`.

## Source correspondence

* Section 6 (`arXiv:2605.26482`, Definition of `r`-mighty norms, gap lemma, prime-sequence
  construction, splitting/inertia number field existence lemma, and main fixed-degree theorem) and
  Section 1 (`fix-s`): all declarations above.
-/

public section

open Filter IsDedekindDomain Polynomial UniqueFactorizationMonoid
open scoped nonZeroDivisors NumberField

namespace Papers.arxiv_2605_26482

/-! ### Mighty norms and divisor-sum Euler product bounds -/

/-- A natural number `d > 1` is an `r`-mighty norm of `K` if `d` is the absolute norm of some
height-one prime ideal of `𝓞 K` and the Euler tail over primes of norm greater than `d` is
strictly smaller than `1 + d^{-r}`. -/
@[expose]
def IsMightyNorm (r : ℝ) (K : Type*) [Field K] [NumberField K] (d : ℕ) : Prop :=
  1 < d ∧
  (∃ 𝔭 : HeightOneSpectrum (𝓞 K), Ideal.absNorm 𝔭.asIdeal = d) ∧
  ∏' 𝔭 : {𝔭 : HeightOneSpectrum (𝓞 K) // d < Ideal.absNorm 𝔭.asIdeal},
    (1 - (Ideal.absNorm 𝔭.1.asIdeal : ℝ) ^ (-r))⁻¹ < 1 + (d : ℝ) ^ (-r)

theorem isMightyNorm_iff (r : ℝ) (K : Type*) [Field K] [NumberField K] (d : ℕ) :
    IsMightyNorm r K d ↔
      1 < d ∧
      (∃ 𝔭 : HeightOneSpectrum (𝓞 K), Ideal.absNorm 𝔭.asIdeal = d) ∧
      ∏' 𝔭 : {𝔭 : HeightOneSpectrum (𝓞 K) // d < Ideal.absNorm 𝔭.asIdeal},
        (1 - (Ideal.absNorm 𝔭.1.asIdeal : ℝ) ^ (-r))⁻¹ < 1 + (d : ℝ) ^ (-r) :=
  Iff.rfl

private theorem one_sub_absNorm_rpow_pos {r : ℝ} (hr : 1 < r) {K : Type*} [Field K]
    [NumberField K] (𝔭 : HeightOneSpectrum (𝓞 K)) :
    0 < 1 - (Ideal.absNorm 𝔭.asIdeal : ℝ) ^ (-r) := by
  have hhalf := HeightOneSpectrum.absNorm_rpow_neg_le_half 𝔭 hr.le
  linarith

private theorem neg_log_one_sub_absNorm_rpow_nonneg {r : ℝ} (hr : 1 < r) {K : Type*} [Field K]
    [NumberField K] (𝔭 : HeightOneSpectrum (𝓞 K)) :
    0 ≤ -Real.log (1 - (Ideal.absNorm 𝔭.asIdeal : ℝ) ^ (-r)) := by
  have hpos := one_sub_absNorm_rpow_pos hr 𝔭
  have hle : 1 - (Ideal.absNorm 𝔭.asIdeal : ℝ) ^ (-r) ≤ 1 := by
    have hnn : 0 ≤ (Ideal.absNorm 𝔭.asIdeal : ℝ) ^ (-r) := by positivity
    linarith
  linarith [Real.log_nonpos hpos.le hle]

private theorem summable_neg_log_one_sub_subtype {r : ℝ} (hr : 1 < r) {K : Type*} [Field K]
    [NumberField K] (P : HeightOneSpectrum (𝓞 K) → Prop) :
    Summable fun 𝔭 : {𝔭 : HeightOneSpectrum (𝓞 K) // P 𝔭} ↦
      -Real.log (1 - (Ideal.absNorm 𝔭.1.asIdeal : ℝ) ^ (-r)) :=
  (TauCeti.summable_neg_log_one_sub_absNorm_rpow (K := K) hr).subtype P

private theorem tprod_one_sub_absNorm_rpow_inv_eq_exp {r : ℝ} (hr : 1 < r) {K : Type*} [Field K]
    [NumberField K] (P : HeightOneSpectrum (𝓞 K) → Prop) :
    ∏' 𝔭 : {𝔭 : HeightOneSpectrum (𝓞 K) // P 𝔭},
        (1 - (Ideal.absNorm 𝔭.1.asIdeal : ℝ) ^ (-r))⁻¹ =
      Real.exp (∑' 𝔭 : {𝔭 : HeightOneSpectrum (𝓞 K) // P 𝔭},
        -Real.log (1 - (Ideal.absNorm 𝔭.1.asIdeal : ℝ) ^ (-r))) := by
  have hpos : ∀ 𝔭 : {𝔭 : HeightOneSpectrum (𝓞 K) // P 𝔭},
      0 < (1 - (Ideal.absNorm 𝔭.1.asIdeal : ℝ) ^ (-r))⁻¹ :=
    fun 𝔭 ↦ inv_pos.mpr (one_sub_absNorm_rpow_pos hr 𝔭.1)
  have hlog : Summable fun 𝔭 : {𝔭 : HeightOneSpectrum (𝓞 K) // P 𝔭} ↦
      Real.log ((1 - (Ideal.absNorm 𝔭.1.asIdeal : ℝ) ^ (-r))⁻¹) := by
    simpa only [Real.log_inv] using summable_neg_log_one_sub_subtype hr P
  rw [← Real.rexp_tsum_eq_tprod hpos hlog]
  congr 1
  exact tsum_congr fun 𝔭 ↦ Real.log_inv _

/-- For `1 < r`, the local Euler factors `(1 - N(𝔭)^{-r})⁻¹` are multipliable over all height-one
primes of `𝓞 K`. -/
theorem multipliable_one_sub_absNorm_rpow_inv {r : ℝ} (hr : 1 < r) (K : Type*) [Field K]
    [NumberField K] :
    Multipliable fun 𝔭 : HeightOneSpectrum (𝓞 K) ↦
      (1 - (Ideal.absNorm 𝔭.asIdeal : ℝ) ^ (-r))⁻¹ := by
  refine Real.multipliable_of_summable_log (fun 𝔭 ↦ inv_pos.mpr (one_sub_absNorm_rpow_pos hr 𝔭)) ?_
  simpa only [Real.log_inv] using TauCeti.summable_neg_log_one_sub_absNorm_rpow (K := K) hr

private theorem finset_prod_one_sub_inv_le_tprod {r : ℝ} (hr : 1 < r) {K : Type*} [Field K]
    [NumberField K] (P : HeightOneSpectrum (𝓞 K) → Prop)
    (U : Finset {𝔭 : HeightOneSpectrum (𝓞 K) // P 𝔭}) :
    ∏ 𝔭 ∈ U, (1 - (Ideal.absNorm 𝔭.1.asIdeal : ℝ) ^ (-r))⁻¹ ≤
      ∏' 𝔭 : {𝔭 : HeightOneSpectrum (𝓞 K) // P 𝔭},
        (1 - (Ideal.absNorm 𝔭.1.asIdeal : ℝ) ^ (-r))⁻¹ := by
  rw [tprod_one_sub_absNorm_rpow_inv_eq_exp hr P]
  have hprod_eq : ∏ 𝔭 ∈ U, (1 - (Ideal.absNorm 𝔭.1.asIdeal : ℝ) ^ (-r))⁻¹ =
      Real.exp (∑ 𝔭 ∈ U, -Real.log (1 - (Ideal.absNorm 𝔭.1.asIdeal : ℝ) ^ (-r))) := by
    rw [Real.exp_sum]
    refine Finset.prod_congr rfl fun 𝔭 _ ↦ ?_
    rw [Real.exp_neg, Real.exp_log (one_sub_absNorm_rpow_pos hr 𝔭.1)]
  rw [hprod_eq]
  exact Real.exp_le_exp.mpr ((summable_neg_log_one_sub_subtype hr P).sum_le_tsum U
    fun 𝔭 _ ↦ neg_log_one_sub_absNorm_rpow_nonneg hr 𝔭.1)

private theorem one_sub_inv_le_tprod {r : ℝ} (hr : 1 < r) {K : Type*} [Field K] [NumberField K]
    (P : HeightOneSpectrum (𝓞 K) → Prop) (q : {𝔭 : HeightOneSpectrum (𝓞 K) // P 𝔭}) :
    (1 - (Ideal.absNorm q.1.asIdeal : ℝ) ^ (-r))⁻¹ ≤
      ∏' 𝔭 : {𝔭 : HeightOneSpectrum (𝓞 K) // P 𝔭},
        (1 - (Ideal.absNorm 𝔭.1.asIdeal : ℝ) ^ (-r))⁻¹ := by
  simpa only [Finset.prod_singleton] using finset_prod_one_sub_inv_le_tprod hr P {q}

private theorem one_le_tprod_one_sub_inv {r : ℝ} (hr : 1 < r) {K : Type*} [Field K] [NumberField K]
    (P : HeightOneSpectrum (𝓞 K) → Prop) :
    1 ≤ ∏' 𝔭 : {𝔭 : HeightOneSpectrum (𝓞 K) // P 𝔭},
      (1 - (Ideal.absNorm 𝔭.1.asIdeal : ℝ) ^ (-r))⁻¹ := by
  simpa only [Finset.prod_empty] using finset_prod_one_sub_inv_le_tprod hr P ∅

private theorem idealDivisorSumReal_one_char {r : ℝ} {K : Type*} [Field K] [NumberField K]
    (I : (Ideal (𝓞 K))⁰) :
    idealDivisorSumReal r K (1 : DirichletCharacter ℂ 1) I =
      ∑ J ∈ divisorIdeals K I, (Ideal.absNorm (J : Ideal (𝓞 K)) : ℝ) ^ (-r) := by
  rw [idealDivisorSumReal_def]
  refine Finset.sum_congr rfl fun J _ ↦ ?_
  rw [Subsingleton.elim ((Ideal.absNorm (J : Ideal (𝓞 K)) : ℕ) : ZMod 1) (1 : ZMod 1),
    map_one, Complex.one_re, mul_one]

private theorem mem_divisorIdeals_primeIdealPow {K : Type*} [Field K] [NumberField K]
    (𝔭 : HeightOneSpectrum (𝓞 K)) (e : ℕ) :
    divisorIdeals K (𝔭.primeIdealPow e) =
      (Finset.range (e + 1)).image (𝔭.primeIdealPow) := by
  ext J
  simp only [mem_divisorIdeals, 𝔭.coe_primeIdealPow, Finset.mem_image, Finset.mem_range]
  constructor
  · intro hdvd
    have hprimeTo : Ideal.IsPrimeTo (J : Ideal (𝓞 K)) {𝔭}ᶜ := by
      refine Ideal.isPrimeTo_iff.mpr ⟨mem_nonZeroDivisors_iff_ne_zero.mp J.2, fun 𝔮 h𝔮 hdvd_q ↦ ?_⟩
      have hqp : 𝔮.asIdeal ∣ 𝔭.asIdeal ^ e := hdvd_q.trans hdvd
      have hqdvd : 𝔮.asIdeal ∣ 𝔭.asIdeal :=
        (Ideal.prime_of_isPrime 𝔮.ne_bot 𝔮.isPrime).dvd_of_dvd_pow hqp
      have heq : 𝔮 = 𝔭 := HeightOneSpectrum.ext
        ((Ideal.IsMaximal.eq_of_le (Ideal.IsPrime.isMaximal 𝔭.isPrime 𝔭.ne_bot)
          𝔮.isPrime.ne_top (Ideal.dvd_iff_le.mp hqdvd)).symm)
      exact h𝔮 (Set.mem_singleton_iff.mpr heq)
    obtain ⟨k, hk⟩ := Ideal.isPrimeTo_compl_singleton_iff.mp hprimeTo
    have hnorm_dvd : Ideal.absNorm 𝔭.asIdeal ^ k ∣ Ideal.absNorm 𝔭.asIdeal ^ e := by
      rw [← map_pow, ← map_pow, ← hk]
      exact Ideal.absNorm_dvd_absNorm_of_le (Ideal.dvd_iff_le.mp hdvd)
    have hk_le : k ≤ e :=
      (Nat.pow_dvd_pow_iff_le_right (NumberField.HeightOneSpectrum.one_lt_absNorm 𝔭)).mp hnorm_dvd
    refine ⟨k, Nat.lt_succ_of_le hk_le, Subtype.ext ?_⟩
    rw [𝔭.coe_primeIdealPow, hk]
  · rintro ⟨k, hk, rfl⟩
    rw [𝔭.coe_primeIdealPow]
    exact pow_dvd_pow _ (Nat.lt_succ_iff.mp hk)

private theorem idealDivisorSumReal_primeIdealPow_le {r : ℝ} (hr : 1 < r) {K : Type*}
    [Field K] [NumberField K] (𝔭 : HeightOneSpectrum (𝓞 K)) (e : ℕ) :
    idealDivisorSumReal r K (1 : DirichletCharacter ℂ 1) (𝔭.primeIdealPow e) ≤
      (1 - (Ideal.absNorm 𝔭.asIdeal : ℝ) ^ (-r))⁻¹ := by
  rw [idealDivisorSumReal_one_char, mem_divisorIdeals_primeIdealPow,
    Finset.sum_image (fun a _ b _ h ↦ 𝔭.primeIdealPow_injective h)]
  have hsum : ∑ k ∈ Finset.range (e + 1),
      (Ideal.absNorm (𝔭.primeIdealPow k : Ideal (𝓞 K)) : ℝ) ^ (-r) =
      ∑ k ∈ Finset.range (e + 1), ((Ideal.absNorm 𝔭.asIdeal : ℝ) ^ (-r)) ^ k := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [𝔭.coe_primeIdealPow, map_pow, Nat.cast_pow, ← Real.rpow_natCast,
      ← Real.rpow_natCast ((Ideal.absNorm 𝔭.asIdeal : ℝ) ^ (-r)) k,
      ← Real.rpow_mul (Nat.cast_nonneg _), ← Real.rpow_mul (Nat.cast_nonneg _), mul_comm]
  rw [hsum]
  have hx0 : 0 ≤ (Ideal.absNorm 𝔭.asIdeal : ℝ) ^ (-r) := by positivity
  have hx1 : (Ideal.absNorm 𝔭.asIdeal : ℝ) ^ (-r) < 1 :=
    (HeightOneSpectrum.absNorm_rpow_neg_le_half 𝔭 hr.le).trans_lt (by norm_num)
  rw [← tsum_geometric_of_lt_one hx0 hx1]
  exact (summable_geometric_of_lt_one hx0 hx1).sum_le_tsum _ fun _ _ ↦ by positivity

private theorem idealDivisorSumReal_primeIdealPow_one {r : ℝ} {K : Type*} [Field K]
    [NumberField K] (𝔭 : HeightOneSpectrum (𝓞 K)) :
    idealDivisorSumReal r K (1 : DirichletCharacter ℂ 1) (𝔭.primeIdealPow 1) =
      1 + (Ideal.absNorm 𝔭.asIdeal : ℝ) ^ (-r) := by
  rw [idealDivisorSumReal_one_char, mem_divisorIdeals_primeIdealPow]
  have hne : 𝔭.primeIdealPow 0 ≠ 𝔭.primeIdealPow 1 :=
    fun h ↦ zero_ne_one (𝔭.primeIdealPow_injective h)
  rw [show Finset.range (1 + 1) = {0, 1} by rfl, Finset.image_insert, Finset.image_singleton,
    Finset.sum_pair hne, 𝔭.primeIdealPow_zero, Submonoid.coe_one, Ideal.one_eq_top,
    Ideal.absNorm_top, Nat.cast_one, Real.one_rpow, 𝔭.coe_primeIdealPow, pow_one]

private theorem coe_finset_prod_nonZeroDivisors {K : Type*} [Field K]
    (S : Finset (HeightOneSpectrum (𝓞 K))) (f : HeightOneSpectrum (𝓞 K) → (Ideal (𝓞 K))⁰) :
    ((∏ 𝔭 ∈ S, f 𝔭 : (Ideal (𝓞 K))⁰) : Ideal (𝓞 K)) = ∏ 𝔭 ∈ S, (f 𝔭 : Ideal (𝓞 K)) :=
  map_prod (Submonoid.subtype (Ideal (𝓞 K))⁰) f S

private theorem idealDivisorSumReal_prod_primeIdealPow {r : ℝ} {K : Type*} [Field K]
    [NumberField K] (S : Finset (HeightOneSpectrum (𝓞 K))) (e : HeightOneSpectrum (𝓞 K) → ℕ) :
    idealDivisorSumReal r K (1 : DirichletCharacter ℂ 1)
        (∏ 𝔭 ∈ S, 𝔭.primeIdealPow (e 𝔭)) =
      ∏ 𝔭 ∈ S, idealDivisorSumReal r K (1 : DirichletCharacter ℂ 1) (𝔭.primeIdealPow (e 𝔭)) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert 𝔭 S h𝔭S ih =>
      rw [Finset.prod_insert h𝔭S, Finset.prod_insert h𝔭S]
      have hcop : IsCoprime (𝔭.primeIdealPow (e 𝔭) : Ideal (𝓞 K))
          ((∏ 𝔮 ∈ S, 𝔮.primeIdealPow (e 𝔮) : (Ideal (𝓞 K))⁰) : Ideal (𝓞 K)) := by
        rw [coe_finset_prod_nonZeroDivisors]
        refine IsCoprime.prod_right fun 𝔮 h𝔮S ↦ ?_
        have hne : 𝔭.asIdeal ≠ 𝔮.asIdeal := fun h ↦ h𝔭S (HeightOneSpectrum.ext h ▸ h𝔮S)
        have hmax : IsCoprime 𝔭.asIdeal 𝔮.asIdeal :=
          Ideal.isCoprime_iff_sup_eq.mpr (Ideal.IsMaximal.coprime_of_ne
            (Ideal.IsPrime.isMaximal 𝔭.isPrime 𝔭.ne_bot)
            (Ideal.IsPrime.isMaximal 𝔮.isPrime 𝔮.ne_bot) hne)
        simpa [𝔭.coe_primeIdealPow, 𝔮.coe_primeIdealPow] using (hmax.pow_left).pow_right
      rw [idealDivisorSumReal_mul_of_isCoprime r K 1 isRealCharacter_one hcop, ih]

/-- If every height-one prime ideal dividing `I` has norm strictly greater than `d`, then
`\sigma_{r, K, 1}(I)` is bounded above by the Euler tail over primes of norm `> d`. -/
theorem idealDivisorSumReal_le_tprod_of_forall_lt_absNorm {r : ℝ} (hr : 1 < r) {K : Type*}
    [Field K] [NumberField K] {d : ℕ} {I : (Ideal (𝓞 K))⁰}
    (hI : ∀ 𝔭 : HeightOneSpectrum (𝓞 K), 𝔭.asIdeal ∣ (I : Ideal (𝓞 K)) →
      d < Ideal.absNorm 𝔭.asIdeal) :
    idealDivisorSumReal r K (1 : DirichletCharacter ℂ 1) I ≤
      ∏' 𝔭 : {𝔭 : HeightOneSpectrum (𝓞 K) // d < Ideal.absNorm 𝔭.asIdeal},
        (1 - (Ideal.absNorm 𝔭.1.asIdeal : ℝ) ^ (-r))⁻¹ := by
  classical
  obtain ⟨S, e, hprod⟩ := Ideal.exists_eq_prod_pow (mem_nonZeroDivisors_iff_ne_zero.mp I.2)
  let S' := S.filter fun 𝔭 ↦ 0 < e 𝔭
  have hprod' : I = ∏ 𝔭 ∈ S', 𝔭.primeIdealPow (e 𝔭) := by
    apply Subtype.ext
    rw [hprod, coe_finset_prod_nonZeroDivisors]
    have hpow0 : ∀ 𝔭 ∈ S, 𝔭 ∉ S' → 𝔭.asIdeal ^ e 𝔭 = 1 := by
      intro 𝔭 h𝔭 hnot
      have he0 : e 𝔭 = 0 := by
        simp only [S', Finset.mem_filter, h𝔭, true_and, not_lt, Nat.le_zero] at hnot
        exact hnot
      rw [he0, pow_zero]
    rw [← Finset.prod_subset (Finset.filter_subset _ S) (fun 𝔭 h𝔭 hnot ↦ hpow0 𝔭 h𝔭 hnot)]
    refine Finset.prod_congr rfl fun 𝔭 _ ↦ (𝔭.coe_primeIdealPow (e 𝔭)).symm
  have hS'_gt : ∀ 𝔭 ∈ S', d < Ideal.absNorm 𝔭.asIdeal := by
    intro 𝔭 h𝔭
    have hepos : 0 < e 𝔭 := (Finset.mem_filter.mp h𝔭).2
    refine hI 𝔭 ?_
    rw [hprod', coe_finset_prod_nonZeroDivisors]
    exact dvd_trans (dvd_pow_self _ hepos.ne')
      (by simpa only [𝔭.coe_primeIdealPow] using
        Finset.dvd_prod_of_mem (fun 𝔮 ↦ (𝔮.primeIdealPow (e 𝔮) : Ideal (𝓞 K))) h𝔭)
  rw [hprod', idealDivisorSumReal_prod_primeIdealPow]
  have hle_fin : ∏ 𝔭 ∈ S', idealDivisorSumReal r K (1 : DirichletCharacter ℂ 1)
        (𝔭.primeIdealPow (e 𝔭)) ≤
      ∏ 𝔭 ∈ S', (1 - (Ideal.absNorm 𝔭.asIdeal : ℝ) ^ (-r))⁻¹ := by
    refine Finset.prod_le_prod₀ (fun 𝔭 _ ↦ ?_)
      (fun 𝔭 _ ↦ idealDivisorSumReal_primeIdealPow_le hr 𝔭 _)
    rw [idealDivisorSumReal_one_char]
    exact Finset.sum_nonneg fun _ _ ↦ by positivity
  let U : Finset {𝔭 : HeightOneSpectrum (𝓞 K) // d < Ideal.absNorm 𝔭.asIdeal} :=
    S'.subtype fun 𝔭 ↦ d < Ideal.absNorm 𝔭.asIdeal
  have hprod_sub : ∏ 𝔭 ∈ U, (1 - (Ideal.absNorm 𝔭.1.asIdeal : ℝ) ^ (-r))⁻¹ =
      ∏ 𝔭 ∈ S', (1 - (Ideal.absNorm 𝔭.asIdeal : ℝ) ^ (-r))⁻¹ := by
    refine Finset.prod_bij (fun 𝔭 _ ↦ 𝔭.1) (fun 𝔭 h𝔭 ↦ Finset.mem_subtype.mp h𝔭)
      (fun a _ b _ h ↦ Subtype.ext h) (fun 𝔭 h𝔭 ↦ ⟨⟨𝔭, hS'_gt 𝔭 h𝔭⟩,
        Finset.mem_subtype.mpr h𝔭, rfl⟩) (fun _ _ ↦ rfl)
  exact hle_fin.trans (hprod_sub.symm ▸ finset_prod_one_sub_inv_le_tprod hr _ U)

/-- If some height-one prime ideal dividing `I` has norm at most `d`, then
`1 + d^{-r} ≤ \sigma_{r, K, 1}(I)`. -/
theorem le_idealDivisorSumReal_of_exists_absNorm_le {r : ℝ} (hr : 0 ≤ r) {K : Type*}
    [Field K] [NumberField K] {d : ℕ} {I : (Ideal (𝓞 K))⁰}
    (hI : ∃ 𝔮 : HeightOneSpectrum (𝓞 K), 𝔮.asIdeal ∣ (I : Ideal (𝓞 K)) ∧
      Ideal.absNorm 𝔮.asIdeal ≤ d) :
    1 + (d : ℝ) ^ (-r) ≤ idealDivisorSumReal r K (1 : DirichletCharacter ℂ 1) I := by
  classical
  obtain ⟨𝔮, hqdvd, hqle⟩ := hI
  let Q : (Ideal (𝓞 K))⁰ := 𝔮.primeIdealPow 1
  have h1mem : (1 : (Ideal (𝓞 K))⁰) ∈ divisorIdeals K I := by
    rw [mem_divisorIdeals, Submonoid.coe_one]
    exact one_dvd _
  have hQmem : Q ∈ divisorIdeals K I := by
    rw [mem_divisorIdeals]
    simpa [Q, 𝔮.coe_primeIdealPow, pow_one] using hqdvd
  have hQne1 : Q ≠ 1 := by
    intro h
    have hnorm := congrArg (fun J : (Ideal (𝓞 K))⁰ ↦ Ideal.absNorm (J : Ideal (𝓞 K))) h
    simp only [Q, 𝔮.coe_primeIdealPow, pow_one, Submonoid.coe_one, Ideal.one_eq_top,
      Ideal.absNorm_top] at hnorm
    have := NumberField.HeightOneSpectrum.one_lt_absNorm 𝔮
    omega
  have hsub : ({1, Q} : Finset ((Ideal (𝓞 K))⁰)) ⊆ divisorIdeals K I := by
    intro J hJ
    simp only [Finset.mem_insert, Finset.mem_singleton] at hJ
    rcases hJ with rfl | rfl <;> assumption
  rw [idealDivisorSumReal_one_char]
  have hpair := Finset.sum_le_sum_of_subset_of_nonneg hsub
    (fun J _ _ ↦ by positivity : ∀ J ∈ divisorIdeals K I, J ∉ ({1, Q} : Finset _) →
      0 ≤ (Ideal.absNorm (J : Ideal (𝓞 K)) : ℝ) ^ (-r))
  rw [Finset.sum_pair hQne1.symm, Submonoid.coe_one, Ideal.one_eq_top, Ideal.absNorm_top,
    Nat.cast_one, Real.one_rpow] at hpair
  have hqpos : (0 : ℝ) < Ideal.absNorm 𝔮.asIdeal := by
    exact_mod_cast zero_lt_one.trans (NumberField.HeightOneSpectrum.one_lt_absNorm 𝔮)
  have hpow_le : (d : ℝ) ^ (-r) ≤ (Ideal.absNorm 𝔮.asIdeal : ℝ) ^ (-r) :=
    Real.rpow_le_rpow_of_nonpos hqpos (by exact_mod_cast hqle) (by linarith)
  have hQnorm : (Ideal.absNorm (Q : Ideal (𝓞 K)) : ℝ) ^ (-r) =
      (Ideal.absNorm 𝔮.asIdeal : ℝ) ^ (-r) := by
    simp [Q]
  linarith [hpair, hpow_le, hQnorm]

/-! ### Gaps from mighty norms -/

private theorem one_add_lt_inv_one_sub {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    1 + x < (1 - x)⁻¹ := by
  have h1x : 0 < 1 - x := sub_pos.mpr hx1
  rw [← one_div, lt_div_iff₀ h1x]
  nlinarith [sq_pos_of_pos hx0]

/-- `M` strictly increasing `r`-mighty norms of `K` force at least `M + 1` connected components
in the closure of the range of `\sigma_{r, K, 1}`. -/
theorem enatCard_ge_succ_of_isMightyNorm {r : ℝ} (hr : 1 < r)
    {K : Type*} [Field K] [NumberField K] {M : ℕ} (d : Fin M → ℕ) (hd_mono : StrictMono d)
    (hd_mighty : ∀ i, IsMightyNorm r K (d i)) :
    ((M + 1 : ℕ) : ℕ∞) ≤ connectedComponentCount (r : ℂ) K (1 : DirichletCharacter ℂ 1) := by
  classical
  rw [connectedComponentCount_eq_real 1 isRealCharacter_one]
  let S : Set ℝ := closure (Set.range (idealDivisorSumReal r K (1 : DirichletCharacter ℂ 1)))
  let P : ℕ → ℝ := fun m ↦
    ∏' 𝔭 : {𝔭 : HeightOneSpectrum (𝓞 K) // m < Ideal.absNorm 𝔭.asIdeal},
      (1 - (Ideal.absNorm 𝔭.1.asIdeal : ℝ) ^ (-r))⁻¹
  have hprime_witness : ∀ i : Fin M, ∃ 𝔭 : HeightOneSpectrum (𝓞 K),
      Ideal.absNorm 𝔭.asIdeal = d i := fun i ↦ (hd_mighty i).2.1
  choose 𝔭_wit h𝔭_wit using hprime_witness
  have h1_le_P : ∀ m : ℕ, 1 ≤ P m := fun m ↦ one_le_tprod_one_sub_inv hr _
  have hgap : ∀ i : Fin M, P (d i) < 1 + (d i : ℝ) ^ (-r) := fun i ↦ (hd_mighty i).2.2
  have hsep_step : ∀ a b : Fin M, a < b → 1 + (d a.rev : ℝ) ^ (-r) < P (d b.rev) := by
    intro a b hab
    have hrev : b.rev < a.rev := Fin.rev_lt_rev.mpr hab
    have hd_lt : d b.rev < d a.rev := hd_mono hrev
    have h1lt : 1 < d a.rev := (hd_mighty a.rev).1
    have hx0 : 0 < (d a.rev : ℝ) ^ (-r) := by positivity
    have hx1 : (d a.rev : ℝ) ^ (-r) < 1 :=
      Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast h1lt) (by linarith)
    have hstep1 : 1 + (d a.rev : ℝ) ^ (-r) < (1 - (d a.rev : ℝ) ^ (-r))⁻¹ :=
      one_add_lt_inv_one_sub hx0 hx1
    let q : {𝔭 : HeightOneSpectrum (𝓞 K) // d b.rev < Ideal.absNorm 𝔭.asIdeal} :=
      ⟨𝔭_wit a.rev, by rw [h𝔭_wit a.rev]; exact hd_lt⟩
    have hstep2 : (1 - (d a.rev : ℝ) ^ (-r))⁻¹ ≤ P (d b.rev) := by
      have hle := one_sub_inv_le_tprod hr (fun 𝔭 ↦ d b.rev < Ideal.absNorm 𝔭.asIdeal) q
      simpa [q, P, h𝔭_wit a.rev] using hle
    exact hstep1.trans_le hstep2
  let g : Fin M → ℝ := fun i ↦ (P (d i.rev) + (1 + (d i.rev : ℝ) ^ (-r))) / 2
  have hg_bounds : ∀ i : Fin M, P (d i.rev) < g i ∧ g i < 1 + (d i.rev : ℝ) ^ (-r) := by
    intro i
    have h := hgap i.rev
    dsimp only [g]
    exact ⟨by linarith, by linarith⟩
  have hg_mono : StrictMono g := by
    intro a b hab
    exact (hg_bounds a).2.trans ((hsep_step a b hab).trans (hg_bounds b).1)
  have hg_nmem : ∀ i : Fin M, g i ∉ S := by
    intro i hmem
    let C : Set ℝ := Set.Iic (P (d i.rev)) ∪ Set.Ici (1 + (d i.rev : ℝ) ^ (-r))
    have hC_closed : IsClosed C := isClosed_Iic.union isClosed_Ici
    have hsub : Set.range (idealDivisorSumReal r K (1 : DirichletCharacter ℂ 1)) ⊆ C := by
      rintro _ ⟨I, rfl⟩
      by_cases hex : ∃ 𝔮 : HeightOneSpectrum (𝓞 K),
          𝔮.asIdeal ∣ (I : Ideal (𝓞 K)) ∧ Ideal.absNorm 𝔮.asIdeal ≤ d i.rev
      · exact Or.inr (le_idealDivisorSumReal_of_exists_absNorm_le (by linarith) hex)
      · push Not at hex
        exact Or.inl (idealDivisorSumReal_le_tprod_of_forall_lt_absNorm hr hex)
    have hmemC := closure_minimal hsub hC_closed hmem
    rcases hmemC with hle | hge
    · linarith [(hg_bounds i).1, Set.mem_Iic.mp hle]
    · linarith [(hg_bounds i).2, Set.mem_Ici.mp hge]
  let w : Fin (M + 1) → ℝ := Fin.cases 1 (fun i ↦ 1 + (d i.rev : ℝ) ^ (-r))
  have hw_mem : ∀ k : Fin (M + 1), w k ∈ S := by
    intro k
    refine Fin.cases ?_ ?_ k
    · exact subset_closure ⟨1, idealDivisorSumReal_one r K 1⟩
    · intro i
      refine subset_closure ⟨(𝔭_wit i.rev).primeIdealPow 1, ?_⟩
      rw [idealDivisorSumReal_primeIdealPow_one, h𝔭_wit i.rev]
      rfl
  have hw_lt : ∀ i : Fin M, w i.castSucc < g i := by
    intro i
    rcases i with ⟨iv, hiv⟩
    cases iv with
    | zero =>
        have hcast : (⟨0, hiv⟩ : Fin M).castSucc = 0 := Fin.ext rfl
        rw [hcast]
        change (1 : ℝ) < g ⟨0, hiv⟩
        exact (h1_le_P (d (⟨0, hiv⟩ : Fin M).rev)).trans_lt (hg_bounds ⟨0, hiv⟩).1
    | succ k =>
        let j : Fin M := ⟨k, by omega⟩
        have hcast : (⟨k + 1, hiv⟩ : Fin M).castSucc = j.succ := Fin.ext rfl
        rw [hcast]
        change 1 + (d j.rev : ℝ) ^ (-r) < g ⟨k + 1, hiv⟩
        exact (hsep_step j ⟨k + 1, hiv⟩ (by simp [j, Fin.lt_def])).trans
          (hg_bounds ⟨k + 1, hiv⟩).1
  have hw_gt : ∀ i : Fin M, g i < w i.succ := by
    intro i
    change g i < 1 + (d i.rev : ℝ) ^ (-r)
    exact (hg_bounds i).2
  exact enatCard_connectedComponents_ge_of_separating_points g hg_mono hg_nmem w hw_mem hw_lt hw_gt

/-! ### Constructing the prime sequence -/

/-- The finite set of primes `q` satisfying `n < q ^ s` and `q ≤ n`. -/
@[expose]
def primeBand (s n : ℕ) : Finset ℕ :=
  (Finset.Icc 1 n).filter fun q ↦ q.Prime ∧ n < q ^ s

theorem primeBand_def (s n : ℕ) :
    primeBand s n = (Finset.Icc 1 n).filter fun q ↦ q.Prime ∧ n < q ^ s :=
  rfl

@[simp]
theorem mem_primeBand {s n q : ℕ} :
    q ∈ primeBand s n ↔ q.Prime ∧ n < q ^ s ∧ q ≤ n := by
  simp only [primeBand, Finset.mem_filter, Finset.mem_Icc]
  constructor
  · rintro ⟨⟨_, hqn⟩, hqp, hnq⟩
    exact ⟨hqp, hnq, hqn⟩
  · rintro ⟨hqp, hnq, hqn⟩
    exact ⟨⟨hqp.one_lt.le, hqn⟩, hqp, hnq⟩

private theorem log_inv_one_sub_le_two_mul {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    Real.log (1 - x)⁻¹ ≤ 2 * x := by
  rw [Real.log_inv]
  have h := Real.neg_log_one_sub_le_add_two_mul_sq hx1
  nlinarith

private theorem half_mul_le_log_one_add {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    x / 2 ≤ Real.log (1 + x) := by
  have hpos : 0 < 1 + x := by linarith
  have h := Real.one_sub_inv_le_log_of_pos hpos
  have hdiv : x / 2 ≤ 1 - (1 + x)⁻¹ := by
    have heq : 1 - (1 + x)⁻¹ = x / (1 + x) := by
      field_simp
      ring
    rw [heq]
    have h2 : (1 : ℝ) + x ≤ 2 := by linarith
    exact div_le_div_of_nonneg_left hx0 hpos h2
  exact hdiv.trans h

private theorem summable_prime_gt_rpow_neg {t : ℝ} (ht : 1 < t) (N : ℕ) :
    Summable fun q : {q : ℕ // q.Prime ∧ N < q} ↦ (q.1 : ℝ) ^ (-t) :=
  (Real.summable_nat_rpow.mpr (by linarith)).comp_injective Subtype.val_injective

private theorem tsum_prime_gt_rpow_neg_le {t : ℝ} (ht : 1 < t) {N : ℕ} (hN : 1 ≤ N) :
    (∑' q : {q : ℕ // q.Prime ∧ N < q}, (q.1 : ℝ) ^ (-t)) ≤ (N : ℝ) ^ (1 - t) / (t - 1) := by
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  have hf_sum : Summable fun n : ℕ ↦ ((n + N + 1 : ℕ) : ℝ) ^ (-t) :=
    (Real.summable_nat_rpow.mpr (by linarith)).comp_injective
      (fun a b (h : a + N + 1 = b + N + 1) ↦ by omega)
  let e : {q : ℕ // q.Prime ∧ N < q} → ℕ := fun q ↦ q.1 - (N + 1)
  have he_inj : Function.Injective e := by
    intro a b hab
    apply Subtype.ext
    have ha := a.2.2
    have hb := b.2.2
    dsimp only [e] at hab
    omega
  have hterm : ∀ q : {q : ℕ // q.Prime ∧ N < q},
      (q.1 : ℝ) ^ (-t) = ((e q + N + 1 : ℕ) : ℝ) ^ (-t) := by
    intro q
    have hq := q.2.2
    congr 2
    dsimp only [e]
    omega
  have hsum_le : (∑' q : {q : ℕ // q.Prime ∧ N < q}, (q.1 : ℝ) ^ (-t)) ≤
      ∑' n : ℕ, ((n + N + 1 : ℕ) : ℝ) ^ (-t) :=
    (summable_prime_gt_rpow_neg ht N).tsum_le_tsum_of_inj e he_inj
      (fun _ _ ↦ Real.rpow_nonneg (Nat.cast_nonneg _) _) (fun q ↦ (hterm q).le) hf_sum
  have hanti : AntitoneOn (fun x : ℝ ↦ x ^ (-t)) (Set.Ici (N : ℝ)) := by
    intro x hx y _ hxy
    exact Real.rpow_le_rpow_of_nonpos (hNpos.trans_le hx) hxy (by linarith)
  have hint : MeasureTheory.IntegrableOn (fun x : ℝ ↦ x ^ (-t)) (Set.Ioi (N : ℝ)) :=
    integrableOn_Ioi_rpow_of_lt (by linarith) hNpos
  have hnonneg : ∀ x ∈ Set.Ioi (N : ℝ), 0 ≤ x ^ (-t) :=
    fun _ hx ↦ Real.rpow_nonneg (hNpos.trans hx).le _
  have hint_le := hanti.tsum_comp_add_le_integral N hint hnonneg
  rw [integral_Ioi_rpow_of_lt (by linarith) hNpos] at hint_le
  have hint_eq : -(N : ℝ) ^ (-t + 1) / (-t + 1) = (N : ℝ) ^ (1 - t) / (t - 1) := by
    have hpow : (-t + 1 : ℝ) = 1 - t := by ring
    rw [hpow]
    have hne : t - 1 ≠ 0 := by linarith
    have hden : (1 - t : ℝ) = -(t - 1) := by ring
    rw [hden, neg_div_neg_eq]
  exact hsum_le.trans (hint_eq ▸ hint_le)

private theorem sum_primeBand_le_rpow {r : ℝ} (hr : 1 < r) {s : ℕ} (hs : 2 ≤ s)
    {n : ℕ} (hn : 1 ≤ n) :
    ∑ q ∈ primeBand s n, (q : ℝ) ^ (-r) ≤
      (2 ^ (r - 1) / (r - 1)) * (n : ℝ) ^ ((1 - r) / (s : ℝ)) := by
  have hs0 : (0 : ℝ) < s := by exact_mod_cast (by omega : 0 < s)
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  let a : ℝ := (n : ℝ) ^ ((1 : ℝ) / (s : ℝ))
  have ha1 : 1 ≤ a := Real.one_le_rpow hn1 (by positivity)
  let N : ℕ := ⌊a⌋₊
  have hN1 : 1 ≤ N := Nat.le_floor (by exact_mod_cast ha1)
  have ha_le_two_N : a ≤ 2 * (N : ℝ) := by
    have hlt := Nat.lt_floor_add_one a
    have h1N : (1 : ℝ) ≤ N := by exact_mod_cast hN1
    linarith
  have hband_gt : ∀ q ∈ primeBand s n, N < q := by
    intro q hq
    obtain ⟨_, hnq, _⟩ := mem_primeBand.mp hq
    have hnq_r : (n : ℝ) < (q : ℝ) ^ (s : ℝ) := by exact_mod_cast hnq
    have ha_lt_q : a < (q : ℝ) := by
      have hpow : a < ((q : ℝ) ^ (s : ℝ)) ^ ((1 : ℝ) / (s : ℝ)) :=
        Real.rpow_lt_rpow (by positivity) hnq_r (by positivity)
      rwa [← Real.rpow_mul (Nat.cast_nonneg q), mul_one_div_cancel hs0.ne',
        Real.rpow_one] at hpow
    have hNa : (N : ℝ) ≤ a := Nat.floor_le (by positivity)
    exact_mod_cast hNa.trans_lt ha_lt_q
  let U : Finset {q : ℕ // q.Prime ∧ N < q} :=
    (primeBand s n).subtype fun q ↦ q.Prime ∧ N < q
  have hsum_eq' : ∑ q ∈ U, (q.1 : ℝ) ^ (-r) = ∑ q ∈ primeBand s n, (q : ℝ) ^ (-r) := by
    refine Finset.sum_bij (fun q _ ↦ q.1) (fun q hq ↦ Finset.mem_subtype.mp hq)
      (fun a _ b _ h ↦ Subtype.ext h) (fun q hq ↦ ⟨⟨q, (mem_primeBand.mp hq).1, hband_gt q hq⟩,
        Finset.mem_subtype.mpr hq, rfl⟩) (fun _ _ ↦ rfl)
  have hsum_le_tsum : ∑ q ∈ primeBand s n, (q : ℝ) ^ (-r) ≤
      ∑' q : {q : ℕ // q.Prime ∧ N < q}, (q.1 : ℝ) ^ (-r) := by
    rw [← hsum_eq']
    exact (summable_prime_gt_rpow_neg hr N).sum_le_tsum U fun _ _ ↦ by positivity
  have hhalf_le : a / 2 ≤ (N : ℝ) := by linarith
  have hrpow : (N : ℝ) ^ (1 - r) ≤ (a / 2) ^ (1 - r) :=
    Real.rpow_le_rpow_of_nonpos (by positivity) hhalf_le (by linarith)
  have ha_simp : (a / 2) ^ (1 - r) = 2 ^ (r - 1) * (n : ℝ) ^ ((1 - r) / (s : ℝ)) := by
    rw [div_eq_mul_one_div, Real.mul_rpow (by positivity) (by positivity)]
    have h2 : ((1 : ℝ) / 2) ^ (1 - r) = 2 ^ (r - 1) := by
      rw [one_div, Real.inv_rpow zero_le_two, ← Real.rpow_neg zero_le_two]
      congr 1
      ring
    have ha_pow : a ^ (1 - r) = (n : ℝ) ^ ((1 - r) / (s : ℝ)) := by
      dsimp only [a]
      rw [← Real.rpow_mul (Nat.cast_nonneg n), one_div_mul_eq_div]
    rw [h2, ha_pow, mul_comm]
  rw [ha_simp] at hrpow
  calc ∑ q ∈ primeBand s n, (q : ℝ) ^ (-r)
      ≤ ∑' q : {q : ℕ // q.Prime ∧ N < q}, (q.1 : ℝ) ^ (-r) := hsum_le_tsum
    _ ≤ (N : ℝ) ^ (1 - r) / (r - 1) := tsum_prime_gt_rpow_neg_le hr hN1
    _ ≤ (2 ^ (r - 1) * (n : ℝ) ^ ((1 - r) / (s : ℝ))) / (r - 1) :=
        div_le_div_of_nonneg_right hrpow (by linarith)
    _ = (2 ^ (r - 1) / (r - 1)) * (n : ℝ) ^ ((1 - r) / (s : ℝ)) := by ring

private theorem tendsto_nat_rpow_neg_atTop {c : ℝ} (hc : 0 < c) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (-c)) atTop (nhds 0) :=
  (tendsto_rpow_neg_atTop hc).comp tendsto_natCast_atTop_atTop

/-- For any `r > 1`, `s ≥ 2`, and `M ≥ 1`, there exists a strictly increasing sequence of rational
primes `p : Fin M → ℕ` satisfying the separation, logarithm, and tail-sum conditions. -/
theorem exists_prime_seq_for_mighty_norms {r : ℝ} (hr : 1 < r) {s M : ℕ}
    (hs : 2 ≤ s) (hM : 1 ≤ M) :
    ∃ p : Fin M → ℕ,
      (∀ i, (p i).Prime) ∧
      StrictMono p ∧
      (max 2 s ^ s < p ⟨0, hM⟩) ∧
      (∀ x : ℝ, 0 ≤ x → x ≤ (p ⟨0, hM⟩ : ℝ) ^ (-r) →
        Real.log (1 - x)⁻¹ ≤ 2 * x ∧ x / 2 ≤ Real.log (1 + x)) ∧
      (∀ i j : Fin M, i < j → p i ^ s < p j) ∧
      (∀ i j : Fin M, j < i →
        (s : ℝ) * ∑ q ∈ primeBand s (p i), (q : ℝ) ^ (-r) <
          (1 / (12 * (M : ℝ))) * (p j : ℝ) ^ (-r)) ∧
      (∀ i : Fin M,
        ∑' q : {q : ℕ // q.Prime ∧ p i < q}, (q.1 : ℝ) ^ (-((s : ℝ) * r)) <
          (1 / 12) * (p i : ℝ) ^ (-r)) := by
  have hs0 : (0 : ℝ) < s := by exact_mod_cast (by omega : 0 < s)
  have hMpos : (0 : ℝ) < M := by exact_mod_cast hM
  have hsr : 1 < (s : ℝ) * r := by
    have hs2 : (2 : ℝ) ≤ s := by exact_mod_cast hs
    nlinarith
  let bandSum : ℕ → ℝ := fun n ↦ (s : ℝ) * ∑ q ∈ primeBand s n, (q : ℝ) ^ (-r)
  let tailSum : ℕ → ℝ := fun n ↦
    ∑' q : {q : ℕ // q.Prime ∧ n < q}, (q.1 : ℝ) ^ (-((s : ℝ) * r))
  let GoodPrefix : ∀ m : ℕ, (Fin m → ℕ) → Prop := fun m p ↦
    (∀ i, (p i).Prime) ∧
    StrictMono p ∧
    (∀ hi : 0 < m, max 2 s ^ s < p ⟨0, hi⟩) ∧
    (∀ i j : Fin m, i < j → p i ^ s < p j) ∧
    (∀ i j : Fin m, j < i → bandSum (p i) < (1 / (12 * (M : ℝ))) * (p j : ℝ) ^ (-r)) ∧
    (∀ i : Fin m, tailSum (p i) < (1 / 12) * (p i : ℝ) ^ (-r))
  have hex_prefix : ∀ m : ℕ, ∃ p : Fin m → ℕ, GoodPrefix m p := by
    intro m
    induction m with
    | zero =>
        exact ⟨Fin.elim0, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i, fun hi ↦ absurd hi (by omega),
          fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i⟩
    | succ m ih =>
        obtain ⟨p, hp_prime, hp_mono, hp_init, hp_pow, hp_band, hp_tail⟩ := ih
        have hcond1 : ∀ᶠ P : ℕ in atTop, max 2 s ^ s < P :=
          eventually_gt_atTop (max 2 s ^ s)
        have hcond2 : ∀ᶠ P : ℕ in atTop, ∀ j : Fin m, p j < P ∧ p j ^ s < P := by
          rw [eventually_all]
          intro j
          exact (eventually_gt_atTop (p j)).and (eventually_gt_atTop (p j ^ s))
        have hcond3 : ∀ᶠ P : ℕ in atTop, ∀ j : Fin m,
            (s : ℝ) * ((2 ^ (r - 1) / (r - 1)) * (P : ℝ) ^ ((1 - r) / (s : ℝ))) <
              (1 / (12 * (M : ℝ))) * (p j : ℝ) ^ (-r) := by
          rw [eventually_all]
          intro j
          have hexp : 0 < (r - 1) / (s : ℝ) := div_pos (by linarith) hs0
          have hpow_lim : Tendsto (fun P : ℕ ↦ (P : ℝ) ^ ((1 - r) / (s : ℝ))) atTop (nhds 0) :=
            (tendsto_nat_rpow_neg_atTop hexp).congr (fun P ↦ by
              congr 1; ring)
          have hlim : Tendsto (fun P : ℕ ↦
              (s : ℝ) * ((2 ^ (r - 1) / (r - 1)) * (P : ℝ) ^ ((1 - r) / (s : ℝ))))
              atTop (nhds 0) := by
            simpa only [mul_zero] using
              (hpow_lim.const_mul (2 ^ (r - 1) / (r - 1))).const_mul (s : ℝ)
          have hrhs_pos : 0 < (1 / (12 * (M : ℝ))) * (p j : ℝ) ^ (-r) := by
            have hjp : (0 : ℝ) < p j := by exact_mod_cast (hp_prime j).pos
            positivity
          exact hlim.eventually (gt_mem_nhds hrhs_pos)
        have hcond4 : ∀ᶠ P : ℕ in atTop,
            (P : ℝ) ^ (1 - ((s : ℝ) - 1) * r) / ((s : ℝ) * r - 1) < 1 / 12 := by
          have hexp : 0 < ((s : ℝ) - 1) * r - 1 := by
            have hs2 : (2 : ℝ) ≤ s := by exact_mod_cast hs
            nlinarith
          have hpow : Tendsto (fun P : ℕ ↦ (P : ℝ) ^ (1 - ((s : ℝ) - 1) * r)) atTop (nhds 0) :=
            (tendsto_nat_rpow_neg_atTop hexp).congr (fun P ↦ by congr 1; ring)
          have hpow_lim : Tendsto (fun P : ℕ ↦
              (P : ℝ) ^ (1 - ((s : ℝ) - 1) * r) / ((s : ℝ) * r - 1)) atTop (nhds 0) := by
            simpa only [zero_div] using hpow.div_const ((s : ℝ) * r - 1)
          exact hpow_lim.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 12))
        have hcond5 : ∀ᶠ P : ℕ in atTop, 1 ≤ P := eventually_ge_atTop 1
        obtain ⟨B, hB⟩ :=
          (hcond1.and (hcond2.and (hcond3.and (hcond4.and hcond5)))).exists_forall_of_atTop
        obtain ⟨P, hPB, hP_prime⟩ := Nat.exists_infinite_primes B
        obtain ⟨hP1, hP2, hP3, hP4, hP5⟩ := hB P hPB
        let p' : Fin (m + 1) → ℕ := fun k ↦ if hk : k.1 < m then p ⟨k.1, hk⟩ else P
        refine ⟨p', ?_, ?_, ?_, ?_, ?_, ?_⟩
        · intro k
          dsimp only [p']
          by_cases hk : k.1 < m
          · rw [dite_eq_left hk]; exact hp_prime ⟨k.1, hk⟩
          · rw [dite_eq_right hk]; exact hP_prime
        · intro a b hab
          have hab_nat : a.1 < b.1 := Fin.lt_def.mp hab
          dsimp only [p']
          by_cases hb : b.1 < m
          · have ha : a.1 < m := lt_trans hab_nat hb
            rw [dite_eq_left ha, dite_eq_left hb]
            exact hp_mono (Fin.lt_def.mpr hab_nat)
          · have ha : a.1 < m := by omega
            rw [dite_eq_left ha, dite_eq_right hb]
            exact (hP2 ⟨a.1, ha⟩).1
        · intro hi
          dsimp only [p']
          cases m with
          | zero =>
              rw [dite_eq_right (by omega : ¬ (0 : ℕ) < 0)]
              exact hP1
          | succ m' =>
              rw [dite_eq_left (Nat.zero_lt_succ m')]
              exact hp_init (Nat.zero_lt_succ m')
        · intro a b hab
          have hab_nat : a.1 < b.1 := Fin.lt_def.mp hab
          dsimp only [p']
          by_cases hb : b.1 < m
          · have ha : a.1 < m := lt_trans hab_nat hb
            rw [dite_eq_left ha, dite_eq_left hb]
            exact hp_pow ⟨a.1, ha⟩ ⟨b.1, hb⟩ (Fin.lt_def.mpr hab_nat)
          · have ha : a.1 < m := by omega
            rw [dite_eq_left ha, dite_eq_right hb]
            exact (hP2 ⟨a.1, ha⟩).2
        · intro a b hba
          have hba_nat : b.1 < a.1 := Fin.lt_def.mp hba
          have hb : b.1 < m := by omega
          dsimp only [p']
          rw [dite_eq_left hb]
          by_cases ha : a.1 < m
          · rw [dite_eq_left ha]
            exact hp_band ⟨a.1, ha⟩ ⟨b.1, hb⟩ (Fin.lt_def.mpr hba_nat)
          · rw [dite_eq_right ha]
            have hband_le := sum_primeBand_le_rpow hr hs hP5
            have hs_nonneg : (0 : ℝ) ≤ s := Nat.cast_nonneg s
            calc bandSum P
                ≤ (s : ℝ) * ((2 ^ (r - 1) / (r - 1)) * (P : ℝ) ^ ((1 - r) / (s : ℝ))) :=
                  mul_le_mul_of_nonneg_left hband_le hs_nonneg
              _ < (1 / (12 * (M : ℝ))) * (p ⟨b.1, hb⟩ : ℝ) ^ (-r) := hP3 ⟨b.1, hb⟩
        · intro a
          dsimp only [p']
          by_cases ha : a.1 < m
          · rw [dite_eq_left ha]
            exact hp_tail ⟨a.1, ha⟩
          · rw [dite_eq_right ha]
            have hPpos : (0 : ℝ) < P := by exact_mod_cast hP5
            have htail_le := tsum_prime_gt_rpow_neg_le hsr hP5
            have hpow_eq : (P : ℝ) ^ (1 - (s : ℝ) * r) =
                (P : ℝ) ^ (1 - ((s : ℝ) - 1) * r) * (P : ℝ) ^ (-r) := by
              rw [← Real.rpow_add hPpos]
              congr 1
              ring
            calc tailSum P
                ≤ (P : ℝ) ^ (1 - (s : ℝ) * r) / ((s : ℝ) * r - 1) := htail_le
              _ = ((P : ℝ) ^ (1 - ((s : ℝ) - 1) * r) / ((s : ℝ) * r - 1)) * (P : ℝ) ^ (-r) := by
                  rw [hpow_eq]; ring
              _ < (1 / 12) * (P : ℝ) ^ (-r) :=
                  mul_lt_mul_of_pos_right hP4 (Real.rpow_pos_of_pos hPpos (-r))
  obtain ⟨p, hp_prime, hp_mono, hp_init, hp_pow, hp_band, hp_tail⟩ := hex_prefix M
  refine ⟨p, hp_prime, hp_mono, hp_init hM, ?_, hp_pow, hp_band, hp_tail⟩
  intro x hx0 hxp
  have hp0_ge : 2 ≤ p ⟨0, hM⟩ := (hp_prime ⟨0, hM⟩).two_le
  have hp0_rpow_le : (p ⟨0, hM⟩ : ℝ) ^ (-r) ≤ 1 / 2 := by
    calc (p ⟨0, hM⟩ : ℝ) ^ (-r) ≤ (2 : ℝ) ^ (-r) :=
          Real.rpow_le_rpow_of_nonpos two_pos (by exact_mod_cast hp0_ge) (by linarith)
      _ ≤ (2 : ℝ) ^ (-(1 : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)
      _ = 1 / 2 := by norm_num
  have hx_half : x ≤ 1 / 2 := hxp.trans hp0_rpow_le
  exact ⟨log_inv_one_sub_le_two_mul hx0 hx_half,
    half_mul_le_log_one_add hx0 (hx_half.trans (by norm_num))⟩

/-! ### Prescribed splitting and inertia in a fixed-degree number field -/

private noncomputable def localTargetPoly {s : ℕ} (hs : 2 ≤ s) (S : Finset ℕ) (p : ℕ)
    (hp : p.Prime) : (ZMod p)[X] :=
  if p ∈ S then ∏ i : Fin s, (X - C (i.1 : ZMod p))
  else
    have : Fact p.Prime := ⟨hp⟩
    have : NeZero s := ⟨by omega⟩
    let α := (Field.exists_primitive_element_of_finite_bot (ZMod p) (GaloisField p s)).choose
    minpoly (ZMod p) α

private theorem localTargetPoly_monic {s : ℕ} (hs : 2 ≤ s) (S : Finset ℕ) {p : ℕ}
    (hp : p.Prime) : (localTargetPoly hs S p hp).Monic := by
  classical
  dsimp only [localTargetPoly]
  split_ifs
  · exact monic_prod_of_monic _ _ fun _ _ ↦ monic_X_sub_C _
  · have : Fact p.Prime := ⟨hp⟩
    exact minpoly.monic (IsIntegral.of_finite (ZMod p) _)

private theorem localTargetPoly_natDegree {s : ℕ} (hs : 2 ≤ s) (S : Finset ℕ) {p : ℕ}
    (hp : p.Prime) : (localTargetPoly hs S p hp).natDegree = s := by
  classical
  dsimp only [localTargetPoly]
  split_ifs
  · have : Fact p.Prime := ⟨hp⟩
    rw [natDegree_prod_of_monic _ _ fun _ _ ↦ monic_X_sub_C _,
      Finset.sum_congr rfl (fun _ _ ↦ natDegree_X_sub_C _)]
    simp
  · have : Fact p.Prime := ⟨hp⟩
    have hprim := (Field.exists_primitive_element_of_finite_bot (ZMod p)
      (GaloisField p s)).choose_spec
    rw [(Field.primitive_element_iff_minpoly_natDegree_eq (ZMod p) _).mp hprim]
    exact GaloisField.finrank p (by omega : s ≠ 0)

private theorem localTargetPoly_squarefree {s : ℕ} (hs : 2 ≤ s) (S : Finset ℕ)
    (hS : ∀ p ∈ S, p.Prime ∧ s < p) {p : ℕ} (hp : p.Prime) :
    Squarefree (localTargetPoly hs S p hp) := by
  classical
  dsimp only [localTargetPoly]
  split_ifs with hpS
  · have : Fact p.Prime := ⟨hp⟩
    have hinj : Function.Injective (fun i : Fin s ↦ (i.1 : ZMod p)) := by
      intro i j hij
      have hsp := (hS p hpS).2
      have hi : i.1 < p := lt_trans i.2 hsp
      have hj : j.1 < p := lt_trans j.2 hsp
      have hval := congrArg ZMod.val hij
      simp only [ZMod.val_natCast, Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] at hval
      exact Fin.ext hval
    exact (separable_prod_X_sub_C_iff.mpr hinj).squarefree
  · have : Fact p.Prime := ⟨hp⟩
    exact (minpoly.irreducible (IsIntegral.of_finite (ZMod p) _)).squarefree

private theorem localTargetPoly_irreducible_of_notMem {s : ℕ} (hs : 2 ≤ s) (S : Finset ℕ)
    {p : ℕ} (hp : p.Prime) (hpS : p ∉ S) : Irreducible (localTargetPoly hs S p hp) := by
  classical
  dsimp only [localTargetPoly]
  rw [ite_eq_right hpS]
  have : Fact p.Prime := ⟨hp⟩
  exact minpoly.irreducible (IsIntegral.of_finite (ZMod p) _)

/-- For any `s ≥ 2` and disjoint finite sets of rational primes `S`, `T` with all primes in `S`
strictly greater than `s`, there exists a number field `K` of degree `s` over `ℚ` in which every
prime of `S` splits completely and every prime of `T` remains inert. -/
theorem exists_numberField_splits_and_inert {s : ℕ} (hs : 2 ≤ s)
    (S T : Finset ℕ) (hS : ∀ p ∈ S, p.Prime ∧ s < p) (hT : ∀ p ∈ T, p.Prime)
    (hST : Disjoint S T) :
    ∃ (K : Type) (_ : Field K) (_ : NumberField K),
      Module.finrank ℚ K = s ∧
      (∀ p ∈ S, (Ideal.primesOver (Ideal.span {(p : ℤ)}) (𝓞 K)).ncard = s) ∧
      (∀ p ∈ T, (Ideal.primesOver (Ideal.span {(p : ℤ)}) (𝓞 K)).ncard = 1 ∧
        ∀ Q : Ideal (𝓞 K), Q.IsPrime → Q.LiesOver (Ideal.span {(p : ℤ)}) →
          Q.inertiaDeg ℤ = s) := by
  classical
  let U : Finset ℕ := S ∪ T
  have hU : ∀ p ∈ U, p.Prime := by
    intro p hp
    rcases Finset.mem_union.mp hp with hpS | hpT
    · exact (hS p hpS).1
    · exact hT p hpT
  obtain ⟨q, hqB, hq⟩ := Nat.exists_infinite_primes (U.sup id + 1)
  have : Fact q.Prime := ⟨hq⟩
  have hq_nmem : q ∉ U := by
    intro hmem
    have hle := Finset.le_sup (f := id) hmem
    dsimp only [id_eq] at hle
    omega
  have hq2_nprime : ¬ (q ^ 2).Prime := by
    intro hp2
    have hdvd : q ∣ q ^ 2 := dvd_pow_self q two_ne_zero
    rcases hp2.eq_one_or_self_of_dvd q hdvd with h1 | h2
    · exact hq.ne_one h1
    · have : q < q ^ 2 := lt_self_pow₀ hq.one_lt (by omega)
      omega
  have hq2_nmem : q ^ 2 ∉ U := fun h ↦ hq2_nprime (hU _ h)
  let Mfin : Finset ℕ := insert (q ^ 2) U
  have hMfin_ne : ∀ m ∈ Mfin, m ≠ 0 := by
    intro m hm
    rcases Finset.mem_insert.mp hm with rfl | hmU
    · exact pow_ne_zero 2 hq.ne_zero
    · exact (hU m hmU).ne_zero
  have hMfin_cop : Set.Pairwise (Mfin : Set ℕ) Nat.Coprime := by
    intro a ha b hb hab
    rcases Finset.mem_insert.mp (Finset.mem_coe.mp ha) with rfl | haU <;>
      rcases Finset.mem_insert.mp (Finset.mem_coe.mp hb) with rfl | hbU
    · exact absurd rfl hab
    · refine Nat.Coprime.pow_left 2 ?_
      exact (Nat.coprime_primes hq (hU b hbU)).mpr (fun h ↦ hq_nmem (h ▸ hbU))
    · refine Nat.Coprime.pow_right 2 ?_
      exact (Nat.coprime_primes (hU a haU) hq).mpr (fun h ↦ hq_nmem (h.symm ▸ haU))
    · exact (Nat.coprime_primes (hU a haU) (hU b hbU)).mpr hab
  let target : ℕ → ℕ → ℕ := fun k m ↦
    if hm : m ∈ U then ((localTargetPoly hs S m (hU m hm)).coeff k).val
    else if k = 0 then q else 0
  let n : Fin s → ℕ := fun k ↦
    (Nat.chineseRemainderOfFinset (target k.1) id Mfin hMfin_ne hMfin_cop).1
  have hn_mod : ∀ k : Fin s, ∀ m ∈ Mfin, n k ≡ target k.1 m [MOD m] :=
    fun k ↦ (Nat.chineseRemainderOfFinset (target k.1) id Mfin hMfin_ne hMfin_cop).2
  let f : ℤ[X] := X ^ s + ∑ k : Fin s, C (n k : ℤ) * X ^ k.1
  have hf_deg_lt : (∑ k : Fin s, C (n k : ℤ) * X ^ k.1).degree < (s : WithBot ℕ) :=
    degree_sum_fin_lt (fun k : Fin s ↦ (n k : ℤ))
  have hf_monic : f.Monic := monic_X_pow_add hf_deg_lt
  have hf_natDeg : f.natDegree = s := by
    have hlt_nat : (∑ k : Fin s, C (n k : ℤ) * X ^ k.1).natDegree < s := by
      rcases eq_or_ne (∑ k : Fin s, C (n k : ℤ) * X ^ k.1) 0 with h0 | h0
      · rw [h0, natDegree_zero]; omega
      · exact (natDegree_lt_iff_degree_lt h0).mpr hf_deg_lt
    rw [show f = X ^ s + ∑ k : Fin s, C (n k : ℤ) * X ^ k.1 from rfl,
      natDegree_add_eq_left_of_natDegree_lt (by rwa [natDegree_X_pow])]
    exact natDegree_X_pow s
  have hf_coeff : ∀ k : ℕ, (hk : k < s) → f.coeff k = (n ⟨k, hk⟩ : ℤ) := by
    intro k hk
    simp only [f, coeff_add, coeff_X_pow, ite_eq_right hk.ne, zero_add, finsetSum_coeff]
    rw [Finset.sum_eq_single ⟨k, hk⟩]
    · simp
    · intro j _ hj
      have hjk : j.1 ≠ k := fun h ↦ hj (Fin.ext h)
      rw [coeff_C_mul, coeff_X_pow, ite_eq_right hjk.symm, mul_zero]
    · intro habs
      exact absurd (Finset.mem_univ _) habs
  have hq_eis : f.IsEisensteinAt (Ideal.span {(q : ℤ)}) := by
    have hq_max : (Ideal.span {(q : ℤ)}).IsMaximal := Int.ideal_span_isMaximal_of_prime q
    refine hf_monic.isEisensteinAt_of_mem_of_notMem hq_max.ne_top ?_ ?_
    · intro k hk
      rw [hf_natDeg] at hk
      rw [hf_coeff k hk, Ideal.mem_span_singleton]
      have hmod := hn_mod ⟨k, hk⟩ (q ^ 2) (Finset.mem_insert_self _ _)
      have htar : target k (q ^ 2) = if k = 0 then q else 0 := by
        dsimp only [target]
        rw [dite_eq_right hq2_nmem]
      rw [htar] at hmod
      have hq_dvd_n : q ∣ n ⟨k, hk⟩ := by
        have h1 : q ∣ q ^ 2 := dvd_pow_self q two_ne_zero
        have hmod' := hmod.of_dvd h1
        split_ifs at hmod'
        · exact Nat.dvd_of_mod_eq_zero (by simpa [Nat.ModEq] using hmod')
        · exact Nat.dvd_of_mod_eq_zero (by simpa [Nat.ModEq] using hmod')
      exact Int.natCast_dvd_natCast.mpr hq_dvd_n
    · rw [hf_coeff 0 (by omega), Ideal.span_singleton_pow, Ideal.mem_span_singleton]
      have hmod := hn_mod ⟨0, by omega⟩ (q ^ 2) (Finset.mem_insert_self _ _)
      have htar : target 0 (q ^ 2) = q := by
        dsimp only [target]
        rw [dite_eq_right hq2_nmem, ite_eq_left rfl]
      rw [htar] at hmod
      intro hdvd
      have hdvd_nat : q ^ 2 ∣ n ⟨0, by omega⟩ := by
        exact_mod_cast hdvd
      have hmod_zero : (n ⟨0, by omega⟩) % (q ^ 2) = 0 := Nat.mod_eq_zero_of_dvd hdvd_nat
      have hq_lt : q < q ^ 2 := lt_self_pow₀ hq.one_lt (by omega)
      have hq_mod : q % (q ^ 2) = q := Nat.mod_eq_of_lt hq_lt
      rw [Nat.ModEq, hmod_zero, hq_mod] at hmod
      exact hq.ne_zero hmod.symm
  have hq_prime_ideal : (Ideal.span {(q : ℤ)}).IsPrime :=
    (Int.ideal_span_isMaximal_of_prime q).isPrime
  have hf_irr : Irreducible f :=
    hq_eis.irreducible hq_prime_ideal hf_monic.isPrimitive (hf_natDeg ▸ (by omega : 0 < s))
  let fQ : ℚ[X] := f.map (Int.castRingHom ℚ)
  have hfQ_irr : Irreducible fQ :=
    (IsPrimitive.Int.irreducible_iff_irreducible_map_cast hf_monic.isPrimitive).mp hf_irr
  have : Fact (Irreducible fQ) := ⟨hfQ_irr⟩
  let K : Type := AdjoinRoot fQ
  have hfinrank : Module.finrank ℚ K = s := by
    rw [(AdjoinRoot.powerBasis hfQ_irr.ne_zero).finrank, AdjoinRoot.powerBasis_dim,
      hf_monic.natDegree_map, hf_natDeg]
  let α : K := AdjoinRoot.root fQ
  have haeval_f : Polynomial.aeval α f = 0 := by
    rw [← aeval_map_algebraMap ℚ α f]
    change Polynomial.aeval (AdjoinRoot.root fQ) fQ = 0
    exact AdjoinRoot.aeval_eq fQ ▸ AdjoinRoot.mk_self
  let θ₀ : 𝓞 K := ⟨α, ⟨f, hf_monic, haeval_f⟩⟩
  have hθ₀_gen : Algebra.adjoin ℚ {(θ₀ : K)} = ⊤ := by
    rw [eq_top_iff]
    intro x _
    obtain ⟨g, rfl⟩ := AdjoinRoot.mk_surjective x
    change AdjoinRoot.mk fQ g ∈ Algebra.adjoin ℚ {α}
    rw [← AdjoinRoot.aeval_eq]
    exact Polynomial.aeval_mem_adjoin_singleton ℚ α
  let θ : TauCeti.NumberField.IntegralPrimitiveElement K := ⟨θ₀, hθ₀_gen⟩
  have hmin_θ : minpoly ℤ θ₀ = f := by
    rw [← NumberField.RingOfIntegers.minpoly_coe]
    exact eq_of_monic_of_associated (minpoly.monic θ₀.isIntegral_coe) hf_monic
      ((minpoly.irreducible θ₀.isIntegral_coe).associated_of_dvd hf_irr
        (minpoly.isIntegrallyClosed_dvd θ₀.isIntegral_coe haeval_f))
  have hf_mod : ∀ p (hpU : p ∈ U),
      (minpoly ℤ θ₀).map (Int.castRingHom (ZMod p)) = localTargetPoly hs S p (hU p hpU) := by
    intro p hpU
    have : Fact p.Prime := ⟨hU p hpU⟩
    rw [hmin_θ]
    ext k
    rw [coeff_map]
    rcases lt_trichotomy k s with hk | hks | hk
    · rw [hf_coeff k hk, eq_intCast, Int.cast_natCast]
      have hmod := hn_mod ⟨k, hk⟩ p (Finset.mem_insert_of_mem hpU)
      have htar : target k p = ((localTargetPoly hs S p (hU p hpU)).coeff k).val := by
        dsimp only [target]
        rw [dite_eq_left hpU]
      rw [htar] at hmod
      have hcast : (n ⟨k, hk⟩ : ZMod p) =
          (((localTargetPoly hs S p (hU p hpU)).coeff k).val : ZMod p) :=
        (ZMod.natCast_eq_natCast_iff _ _ _).mpr hmod
      rwa [ZMod.natCast_zmod_val] at hcast
    · rw [hks, show f.coeff s = 1 from hf_natDeg ▸ hf_monic.leadingCoeff, map_one]
      have hlc := (localTargetPoly_monic hs S (hU p hpU)).leadingCoeff
      have hdeg := localTargetPoly_natDegree hs S (hU p hpU)
      rw [Polynomial.leadingCoeff, hdeg] at hlc
      exact hlc.symm
    · rw [coeff_eq_zero_of_natDegree_lt (hf_natDeg ▸ hk), map_zero,
        coeff_eq_zero_of_natDegree_lt ((localTargetPoly_natDegree hs S (hU p hpU)).symm ▸ hk)]
  have hnot_dvd_exp : ∀ p (hpU : p ∈ U), ¬ p ∣ NumberField.RingOfIntegers.exponent θ₀ := by
    intro p hpU
    have : Fact p.Prime := ⟨hU p hpU⟩
    have hsq : Squarefree ((minpoly ℤ θ.1).map (Int.castRingHom (ZMod p))) := by
      change Squarefree ((minpoly ℤ θ₀).map (Int.castRingHom (ZMod p)))
      rw [hf_mod p hpU]
      exact localTargetPoly_squarefree hs S hS (hU p hpU)
    exact fun h ↦ θ.not_dvd_index_of_squarefree_map hsq
      ((θ.dvd_index_iff_dvd_exponent).mpr h)
  refine ⟨K, inferInstance, inferInstance, hfinrank, ?_, ?_⟩
  · intro p hpS
    have hpU : p ∈ U := Finset.mem_union_left T hpS
    have : Fact p.Prime := ⟨hU p hpU⟩
    have hexp := hnot_dvd_exp p hpU
    rw [RingOfIntegers.ncard_primesOver_eq_card_monicFactorsMod θ₀ hexp]
    simp only [NumberField.RingOfIntegers.monicFactorsMod, hf_mod p hpU, localTargetPoly,
      ite_eq_left hpS]
    have hprod_fac : normalizedFactors (∏ i : Fin s, (X - C (i.1 : ZMod p))) =
        (Finset.univ : Finset (Fin s)).val.map (fun i ↦ X - C (i.1 : ZMod p)) := by
      have hprod_eq : (∏ i : Fin s, (X - C (i.1 : ZMod p))) =
          ((Finset.univ : Finset (Fin s)).val.map (fun i ↦ X - C (i.1 : ZMod p))).prod := by
        simp [Finset.prod_eq_multiset_prod]
      rw [hprod_eq, normalizedFactors_prod_eq _ (fun g hg ↦ by
        obtain ⟨i, _, rfl⟩ := Multiset.mem_map.mp hg
        exact irreducible_X_sub_C _), Multiset.map_map]
      refine Multiset.map_congr rfl fun i _ ↦ ?_
      exact (monic_X_sub_C (i.1 : ZMod p)).normalize_eq_self
    rw [hprod_fac]
    have hinj : Function.Injective (fun i : Fin s ↦ (X - C (i.1 : ZMod p) : (ZMod p)[X])) := by
      intro i j hij
      have hsp := (hS p hpS).2
      have hi : i.1 < p := lt_trans i.2 hsp
      have hj : j.1 < p := lt_trans j.2 hsp
      have hc : (i.1 : ZMod p) = (j.1 : ZMod p) := by
        have := congrArg (fun g : (ZMod p)[X] ↦ -g.coeff 0) hij
        simpa using this
      have hval := congrArg ZMod.val hc
      simp only [ZMod.val_natCast, Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] at hval
      exact Fin.ext hval
    have hnodup : ((Finset.univ : Finset (Fin s)).val.map
        (fun i ↦ (X - C (i.1 : ZMod p) : (ZMod p)[X]))).Nodup :=
      Finset.univ.nodup.map hinj
    rw [Multiset.toFinset_card_of_nodup hnodup, Multiset.card_map, Finset.card_val,
      Finset.card_fin]
  · intro p hpT
    have hpU : p ∈ U := Finset.mem_union_right S hpT
    have hpS : p ∉ S := Finset.disjoint_right.mp hST hpT
    have : Fact p.Prime := ⟨hU p hpU⟩
    have hexp := hnot_dvd_exp p hpU
    have hirr := localTargetPoly_irreducible_of_notMem hs S (hU p hpU) hpS
    have hmon := localTargetPoly_monic hs S (hU p hpU)
    have hdeg := localTargetPoly_natDegree hs S (hU p hpU)
    have hfac : NumberField.RingOfIntegers.monicFactorsMod θ₀ p =
        {localTargetPoly hs S p (hU p hpU)} := by
      rw [NumberField.RingOfIntegers.monicFactorsMod, hf_mod p hpU,
        normalizedFactors_irreducible hirr, hmon.normalize_eq_self, Multiset.toFinset_singleton]
    refine ⟨?_, ?_⟩
    · rw [RingOfIntegers.ncard_primesOver_eq_card_monicFactorsMod θ₀ hexp, hfac,
        Finset.card_singleton]
    · intro Q hQp hQo
      have hmap := RingOfIntegers.map_inertiaDeg_primesOver_eq_map_natDegree_monicFactorsMod
        θ₀ hexp
      have hQmem : Q.inertiaDeg ℤ ∈
          Multiset.map natDegree (NumberField.RingOfIntegers.monicFactorsMod θ₀ p).val := by
        rw [← hmap]
        exact Multiset.mem_map.mpr ⟨⟨Q, ⟨hQp, hQo⟩⟩, Finset.mem_univ _, rfl⟩
      rw [hfac] at hQmem
      obtain ⟨g, hg, hgd⟩ := Multiset.mem_map.mp hQmem
      rw [Finset.mem_val, Finset.mem_singleton] at hg
      rw [← hgd, hg, hdeg]

/-! ### Unboundedness of connected components for fixed degree -/

private theorem inertiaDeg_eq_one_of_ncard_primesOver_eq_finrank {K : Type*} [Field K]
    [NumberField K] {p : ℕ}
    (hsplit : (Ideal.primesOver (Ideal.span {(p : ℤ)}) (𝓞 K)).ncard = Module.finrank ℚ K)
    (𝔭 : HeightOneSpectrum (𝓞 K)) (hunder : TauCeti.rationalPrimeBelow 𝔭 = p) :
    𝔭.asIdeal.inertiaDeg ℤ = 1 := by
  have : 𝔭.asIdeal.IsPrime := 𝔭.isPrime
  have hover : 𝔭.asIdeal.LiesOver (Ideal.span {(p : ℤ)}) := by
    rw [Ideal.liesOver_iff, ← hunder]
    exact (TauCeti.under_eq_span_rationalPrimeBelow 𝔭).symm
  rw [← NumberField.RingOfIntegers.rank K] at hsplit
  exact (Ideal.ramificationIdx_eq_one_and_inertiaDeg_eq_one_of_ncard_primesOver_eq_finrank
    (Ideal.span {(p : ℤ)}) 𝔭.asIdeal hsplit).2

private theorem absNorm_eq_rationalPrimeBelow_of_ncard_primesOver_eq_finrank {K : Type*}
    [Field K] [NumberField K] {p : ℕ}
    (hsplit : (Ideal.primesOver (Ideal.span {(p : ℤ)}) (𝓞 K)).ncard = Module.finrank ℚ K)
    (𝔭 : HeightOneSpectrum (𝓞 K)) (hunder : TauCeti.rationalPrimeBelow 𝔭 = p) :
    Ideal.absNorm 𝔭.asIdeal = p := by
  rw [TauCeti.absNorm_eq_rationalPrimeBelow_pow 𝔭,
    inertiaDeg_eq_one_of_ncard_primesOver_eq_finrank hsplit 𝔭 hunder, pow_one, hunder]

private theorem tsum_split_le_three_pieces {r : ℝ} (hr : 1 < r) {K : Type*} [Field K]
    [NumberField K] {U A₁ A₂ A₃ : Set (HeightOneSpectrum (𝓞 K))} (hcov : U ⊆ A₁ ∪ A₂ ∪ A₃) :
    (∑' 𝔭 : U, (Ideal.absNorm 𝔭.1.asIdeal : ℝ) ^ (-r)) ≤
      (∑' 𝔭 : A₁, (Ideal.absNorm 𝔭.1.asIdeal : ℝ) ^ (-r)) +
      (∑' 𝔭 : A₂, (Ideal.absNorm 𝔭.1.asIdeal : ℝ) ^ (-r)) +
      (∑' 𝔭 : A₃, (Ideal.absNorm 𝔭.1.asIdeal : ℝ) ^ (-r)) := by
  let f : HeightOneSpectrum (𝓞 K) → ℝ := fun 𝔭 ↦ (Ideal.absNorm 𝔭.asIdeal : ℝ) ^ (-r)
  have hf_sum : Summable f := TauCeti.summable_absNorm_rpow_primes_of_one_lt hr
  rw [tsum_subtype U f, tsum_subtype A₁ f, tsum_subtype A₂ f, tsum_subtype A₃ f,
    ← (hf_sum.indicator A₁).tsum_add (hf_sum.indicator A₂),
    ← ((hf_sum.indicator A₁).add (hf_sum.indicator A₂)).tsum_add (hf_sum.indicator A₃)]
  refine (hf_sum.indicator U).tsum_le_tsum (fun 𝔭 ↦ ?_)
    (((hf_sum.indicator A₁).add (hf_sum.indicator A₂)).add (hf_sum.indicator A₃))
  by_cases h𝔭 : 𝔭 ∈ U
  · rw [Set.indicator_of_mem h𝔭]
    have hnn : ∀ B : Set (HeightOneSpectrum (𝓞 K)), 0 ≤ B.indicator f 𝔭 :=
      fun B ↦ Set.indicator_nonneg (fun _ _ ↦ by positivity) 𝔭
    rcases hcov h𝔭 with (h1 | h2) | h3
    · rw [Set.indicator_of_mem h1]; linarith [hnn A₂, hnn A₃]
    · rw [Set.indicator_of_mem h2]; linarith [hnn A₁, hnn A₃]
    · rw [Set.indicator_of_mem h3]; linarith [hnn A₁, hnn A₂]
  · rw [Set.indicator_of_notMem h𝔭]
    exact add_nonneg (add_nonneg (Set.indicator_nonneg (fun _ _ ↦ by positivity) _)
      (Set.indicator_nonneg (fun _ _ ↦ by positivity) _))
      (Set.indicator_nonneg (fun _ _ ↦ by positivity) _)

private theorem tsum_split_primes_part_lt {r : ℝ} (hr : 1 < r) {s M' : ℕ} (hM' : 1 ≤ M')
    {K : Type*} [Field K] [NumberField K] (hK_rank : Module.finrank ℚ K = s)
    {p : Fin M' → ℕ} (hp_prime : ∀ i, (p i).Prime) (hp_mono : StrictMono p)
    (hp_band : ∀ i j : Fin M', j < i →
      (s : ℝ) * ∑ q ∈ primeBand s (p i), (q : ℝ) ^ (-r) <
        (1 / (12 * (M' : ℝ))) * (p j : ℝ) ^ (-r))
    (hK_splits : ∀ q ∈ Finset.univ.biUnion (fun i : Fin M' ↦ primeBand s (p i)),
      (Ideal.primesOver (Ideal.span {(q : ℤ)}) (𝓞 K)).ncard = s)
    (i : Fin M') :
    ∑' 𝔭 : {𝔭 : HeightOneSpectrum (𝓞 K) // p i < Ideal.absNorm 𝔭.asIdeal ∧
        TauCeti.rationalPrimeBelow 𝔭 ∈
          Finset.univ.biUnion (fun j : Fin M' ↦ primeBand s (p j))},
        (Ideal.absNorm 𝔭.1.asIdeal : ℝ) ^ (-r) < (1 / 12) * (p i : ℝ) ^ (-r) := by
  classical
  let idx_gt : Finset (Fin M') := Finset.univ.filter fun j ↦ i < j
  let S_gt : Finset ℕ := idx_gt.biUnion fun j ↦ primeBand s (p j)
  have hle_fin : ∑' 𝔭 : {𝔭 : HeightOneSpectrum (𝓞 K) // p i < Ideal.absNorm 𝔭.asIdeal ∧
      TauCeti.rationalPrimeBelow 𝔭 ∈
        Finset.univ.biUnion (fun j : Fin M' ↦ primeBand s (p j))},
      (Ideal.absNorm 𝔭.1.asIdeal : ℝ) ^ (-r) ≤
      (s : ℝ) * ∑ q ∈ S_gt, (q : ℝ) ^ (-r) := by
    refine Real.tsum_le_of_sum_le (fun _ ↦ by positivity) fun u ↦ ?_
    let F := u.image Subtype.val
    have hF_under : ∀ 𝔭 ∈ F, TauCeti.rationalPrimeBelow 𝔭 ∈ S_gt := by
      intro 𝔭 h𝔭
      obtain ⟨𝔮, _, rfl⟩ := Finset.mem_image.mp h𝔭
      obtain ⟨h𝔭_gt, h𝔭_S⟩ := 𝔮.2
      obtain ⟨j, _, hj⟩ := Finset.mem_biUnion.mp h𝔭_S
      refine Finset.mem_biUnion.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, hj⟩
      by_contra hij
      have hji : j ≤ i := not_lt.mp hij
      have hnorm := absNorm_eq_rationalPrimeBelow_of_ncard_primesOver_eq_finrank
        (hK_rank ▸ hK_splits _ h𝔭_S) 𝔮.1 rfl
      have hq_le : TauCeti.rationalPrimeBelow 𝔮.1 ≤ p j := (mem_primeBand.mp hj).2.2
      have hpj_le : p j ≤ p i := hp_mono.monotone hji
      omega
    rw [← Finset.sum_image (f := fun 𝔭 : HeightOneSpectrum (𝓞 K) ↦
      (Ideal.absNorm 𝔭.asIdeal : ℝ) ^ (-r)) (fun a _ b _ h ↦ Subtype.ext h)]
    have hterm_le : ∑ 𝔭 ∈ F, (Ideal.absNorm 𝔭.asIdeal : ℝ) ^ (-r) ≤
        ∑ 𝔭 ∈ F, (TauCeti.rationalPrimeBelow 𝔭 : ℝ) ^ (-r) := by
      refine Finset.sum_le_sum fun 𝔭 _ ↦ ?_
      have hp_le : TauCeti.rationalPrimeBelow 𝔭 ≤ Ideal.absNorm 𝔭.asIdeal := by
        simpa using TauCeti.rationalPrimeBelow_pow_le_absNorm (𝔭.asIdeal.inertiaDeg_pos ℤ)
      have hqpos : (0 : ℝ) < TauCeti.rationalPrimeBelow 𝔭 := by
        exact_mod_cast (TauCeti.prime_rationalPrimeBelow 𝔭).pos
      exact Real.rpow_le_rpow_of_nonpos hqpos (by exact_mod_cast hp_le) (by linarith)
    have hcomp := TauCeti.sum_comp_rationalPrimeBelow_le (K := K)
      (g := fun q : ℕ ↦ (q : ℝ) ^ (-r)) (fun q _ ↦ by positivity) hF_under
    rw [hK_rank] at hcomp
    exact hterm_le.trans hcomp
  have hbi_sub : ∑ q ∈ S_gt, (q : ℝ) ^ (-r) ≤
      ∑ j ∈ idx_gt, ∑ q ∈ primeBand s (p j), (q : ℝ) ^ (-r) := by
    dsimp only [S_gt]
    induction idx_gt using Finset.induction_on with
    | empty => simp
    | insert j t hj ih =>
        rw [Finset.biUnion_insert, Finset.sum_insert hj]
        have hinter := Finset.sum_union_inter (f := fun q : ℕ ↦ (q : ℝ) ^ (-r))
          (s₁ := primeBand s (p j)) (s₂ := t.biUnion (fun k ↦ primeBand s (p k)))
        have hnn : 0 ≤ ∑ q ∈ primeBand s (p j) ∩ t.biUnion (fun k ↦ primeBand s (p k)),
            (q : ℝ) ^ (-r) := Finset.sum_nonneg fun _ _ ↦ by positivity
        linarith
  have hbi_le : (s : ℝ) * ∑ q ∈ S_gt, (q : ℝ) ^ (-r) ≤
      ∑ j ∈ idx_gt, (s : ℝ) * ∑ q ∈ primeBand s (p j), (q : ℝ) ^ (-r) := by
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left hbi_sub (Nat.cast_nonneg s)
  have hidx_lt : ∑ j ∈ idx_gt, (s : ℝ) * ∑ q ∈ primeBand s (p j), (q : ℝ) ^ (-r) <
      (1 / 12) * (p i : ℝ) ^ (-r) := by
    have hpi_pos : (0 : ℝ) < (p i : ℝ) ^ (-r) := by
      have hpos : (0 : ℝ) < p i := by exact_mod_cast (hp_prime i).pos
      positivity
    rcases Finset.eq_empty_or_nonempty idx_gt with h_emp | h_ne
    · rw [h_emp, Finset.sum_empty]
      positivity
    · have hstep : ∑ j ∈ idx_gt, (s : ℝ) * ∑ q ∈ primeBand s (p j), (q : ℝ) ^ (-r) <
          ∑ _j ∈ idx_gt, (1 / (12 * (M' : ℝ))) * (p i : ℝ) ^ (-r) :=
        Finset.sum_lt_sum_of_nonempty h_ne fun j hj ↦ hp_band j i (Finset.mem_filter.mp hj).2
      rw [Finset.sum_const, nsmul_eq_mul] at hstep
      have hcard_le : (idx_gt.card : ℝ) ≤ M' := by
        exact_mod_cast (Finset.card_filter_le _ _).trans (by simp)
      have hle_rhs : (idx_gt.card : ℝ) * ((1 / (12 * (M' : ℝ))) * (p i : ℝ) ^ (-r)) ≤
          (1 / 12) * (p i : ℝ) ^ (-r) := by
        have hM'_pos : (0 : ℝ) < M' := by exact_mod_cast hM'
        calc (idx_gt.card : ℝ) * ((1 / (12 * (M' : ℝ))) * (p i : ℝ) ^ (-r))
            ≤ (M' : ℝ) * ((1 / (12 * (M' : ℝ))) * (p i : ℝ) ^ (-r)) :=
              mul_le_mul_of_nonneg_right hcard_le (by positivity)
          _ = (1 / 12) * (p i : ℝ) ^ (-r) := by field_simp
      exact hstep.trans_le hle_rhs
  exact hle_fin.trans_lt (hbi_le.trans_lt hidx_lt)

private theorem tsum_inert_primes_part_lt {r : ℝ} (hr : 1 < r) {s M' : ℕ} (hs : 2 ≤ s)
    {K : Type*} [Field K] [NumberField K]
    {p : Fin M' → ℕ} (hp_tail : ∀ i : Fin M',
      ∑' q : {q : ℕ // q.Prime ∧ p i < q}, (q.1 : ℝ) ^ (-((s : ℝ) * r)) <
        (1 / 12) * (p i : ℝ) ^ (-r))
    {S T : Finset ℕ} (hST : Disjoint S T)
    (hS_eq : S = Finset.univ.biUnion (fun i : Fin M' ↦ primeBand s (p i)))
    (hK_inert : ∀ q ∈ T, (Ideal.primesOver (Ideal.span {(q : ℤ)}) (𝓞 K)).ncard = 1 ∧
      ∀ Q : Ideal (𝓞 K), Q.IsPrime → Q.LiesOver (Ideal.span {(q : ℤ)}) →
        Q.inertiaDeg ℤ = s)
    (i : Fin M') :
    ∑' 𝔭 : {𝔭 : HeightOneSpectrum (𝓞 K) // p i < Ideal.absNorm 𝔭.asIdeal ∧
        TauCeti.rationalPrimeBelow 𝔭 ∈ T},
        (Ideal.absNorm 𝔭.1.asIdeal : ℝ) ^ (-r) < (1 / 12) * (p i : ℝ) ^ (-r) := by
  have hsr : 1 < (s : ℝ) * r := by
    have hs2 : (2 : ℝ) ≤ s := by exact_mod_cast hs
    nlinarith
  have hq_gt : ∀ 𝔭 : {𝔭 : HeightOneSpectrum (𝓞 K) // p i < Ideal.absNorm 𝔭.asIdeal ∧
      TauCeti.rationalPrimeBelow 𝔭 ∈ T}, p i < TauCeti.rationalPrimeBelow 𝔭.1 := by
    intro 𝔭
    have hq_prime := TauCeti.prime_rationalPrimeBelow 𝔭.1
    have hqT : TauCeti.rationalPrimeBelow 𝔭.1 ∈ T := 𝔭.2.2
    obtain ⟨_, hQ_inertia⟩ := hK_inert _ hqT
    have hover : 𝔭.1.asIdeal.LiesOver (Ideal.span {(TauCeti.rationalPrimeBelow 𝔭.1 : ℤ)}) :=
      ⟨(TauCeti.under_eq_span_rationalPrimeBelow 𝔭.1).symm⟩
    have hf_eq := hQ_inertia 𝔭.1.asIdeal 𝔭.1.isPrime hover
    have hnorm_pow : Ideal.absNorm 𝔭.1.asIdeal = TauCeti.rationalPrimeBelow 𝔭.1 ^ s := by
      rw [TauCeti.absNorm_eq_rationalPrimeBelow_pow 𝔭.1, hf_eq]
    have hpi_pow : p i < TauCeti.rationalPrimeBelow 𝔭.1 ^ s := hnorm_pow ▸ 𝔭.2.1
    by_contra hle
    have hq_le : TauCeti.rationalPrimeBelow 𝔭.1 ≤ p i := not_lt.mp hle
    have hqS : TauCeti.rationalPrimeBelow 𝔭.1 ∈ S := by
      rw [hS_eq]
      exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _,
        mem_primeBand.mpr ⟨hq_prime, hpi_pow, hq_le⟩⟩
    exact Finset.disjoint_left.mp hST hqS hqT
  let g : {𝔭 : HeightOneSpectrum (𝓞 K) // p i < Ideal.absNorm 𝔭.asIdeal ∧
      TauCeti.rationalPrimeBelow 𝔭 ∈ T} → {q : ℕ // q.Prime ∧ p i < q} :=
    fun 𝔭 ↦ ⟨TauCeti.rationalPrimeBelow 𝔭.1, TauCeti.prime_rationalPrimeBelow 𝔭.1, hq_gt 𝔭⟩
  have hg_inj : Function.Injective g := by
    intro a b hab
    have hq_eq : TauCeti.rationalPrimeBelow a.1 = TauCeti.rationalPrimeBelow b.1 :=
      congrArg Subtype.val hab
    have hcard := (hK_inert _ a.2.2).1
    obtain ⟨P, hP⟩ := Set.ncard_eq_one.mp hcard
    have ha_over : a.1.asIdeal ∈
        Ideal.primesOver (Ideal.span {(TauCeti.rationalPrimeBelow a.1 : ℤ)}) (𝓞 K) :=
      ⟨a.1.isPrime, ⟨(TauCeti.under_eq_span_rationalPrimeBelow a.1).symm⟩⟩
    have hb_over : b.1.asIdeal ∈
        Ideal.primesOver (Ideal.span {(TauCeti.rationalPrimeBelow a.1 : ℤ)}) (𝓞 K) := by
      refine ⟨b.1.isPrime, ⟨?_⟩⟩
      rw [hq_eq]
      exact (TauCeti.under_eq_span_rationalPrimeBelow b.1).symm
    rw [hP, Set.mem_singleton_iff] at ha_over hb_over
    exact Subtype.ext (HeightOneSpectrum.ext (ha_over.trans hb_over.symm))
  have hg_term : ∀ 𝔭, (Ideal.absNorm 𝔭.1.asIdeal : ℝ) ^ (-r) =
      ((g 𝔭).1 : ℝ) ^ (-((s : ℝ) * r)) := by
    intro 𝔭
    obtain ⟨_, hQ_inertia⟩ := hK_inert _ 𝔭.2.2
    have hover : 𝔭.1.asIdeal.LiesOver (Ideal.span {(TauCeti.rationalPrimeBelow 𝔭.1 : ℤ)}) :=
      ⟨(TauCeti.under_eq_span_rationalPrimeBelow 𝔭.1).symm⟩
    have hf_eq := hQ_inertia 𝔭.1.asIdeal 𝔭.1.isPrime hover
    have hnorm_pow : Ideal.absNorm 𝔭.1.asIdeal = TauCeti.rationalPrimeBelow 𝔭.1 ^ s := by
      rw [TauCeti.absNorm_eq_rationalPrimeBelow_pow 𝔭.1, hf_eq]
    dsimp only [g]
    rw [hnorm_pow, Nat.cast_pow, ← Real.rpow_natCast,
      ← Real.rpow_mul (Nat.cast_nonneg _)]
    congr 1
    ring
  have hf_sub : Summable fun 𝔭 : {𝔭 : HeightOneSpectrum (𝓞 K) //
      p i < Ideal.absNorm 𝔭.asIdeal ∧ TauCeti.rationalPrimeBelow 𝔭 ∈ T} ↦
      (Ideal.absNorm 𝔭.1.asIdeal : ℝ) ^ (-r) :=
    (TauCeti.summable_absNorm_rpow_primes_of_one_lt hr).subtype _
  have hle_tail : (∑' 𝔭 : {𝔭 : HeightOneSpectrum (𝓞 K) // p i < Ideal.absNorm 𝔭.asIdeal ∧
      TauCeti.rationalPrimeBelow 𝔭 ∈ T}, (Ideal.absNorm 𝔭.1.asIdeal : ℝ) ^ (-r)) ≤
      ∑' q : {q : ℕ // q.Prime ∧ p i < q}, (q.1 : ℝ) ^ (-((s : ℝ) * r)) :=
    hf_sub.tsum_le_tsum_of_inj g hg_inj (fun _ _ ↦ Real.rpow_nonneg (Nat.cast_nonneg _) _)
      (fun 𝔭 ↦ (hg_term 𝔭).le) (summable_prime_gt_rpow_neg hsr (p i))
  exact hle_tail.trans_lt (hp_tail i)

private theorem tsum_large_primes_part_lt {r : ℝ} (hr : 1 < r) {s M' X : ℕ}
    {K : Type*} [Field K] [NumberField K] (hK_rank : Module.finrank ℚ K = s)
    {p : Fin M' → ℕ} (hp_prime : ∀ i, (p i).Prime) (hp_mono : StrictMono p)
    (i last : Fin M') (hi_le_last : i ≤ last)
    (hX_sum : (s : ℝ) * ∑' q : {q : ℕ // q.Prime ∧ X < q}, (q.1 : ℝ) ^ (-r) <
      (1 / 12) * (p last : ℝ) ^ (-r)) :
    ∑' 𝔭 : {𝔭 : HeightOneSpectrum (𝓞 K) // p i < Ideal.absNorm 𝔭.asIdeal ∧
        X < TauCeti.rationalPrimeBelow 𝔭},
        (Ideal.absNorm 𝔭.1.asIdeal : ℝ) ^ (-r) < (1 / 12) * (p i : ℝ) ^ (-r) := by
  classical
  have hA₃_le : ∑' 𝔭 : {𝔭 : HeightOneSpectrum (𝓞 K) // p i < Ideal.absNorm 𝔭.asIdeal ∧
      X < TauCeti.rationalPrimeBelow 𝔭}, (Ideal.absNorm 𝔭.1.asIdeal : ℝ) ^ (-r) ≤
      (s : ℝ) * ∑' q : {q : ℕ // q.Prime ∧ X < q}, (q.1 : ℝ) ^ (-r) := by
    refine Real.tsum_le_of_sum_le (fun _ ↦ by positivity) fun u ↦ ?_
    let F := u.image Subtype.val
    let TF := F.image TauCeti.rationalPrimeBelow
    have hF_under : ∀ 𝔭 ∈ F, TauCeti.rationalPrimeBelow 𝔭 ∈ TF :=
      fun 𝔭 h𝔭 ↦ Finset.mem_image_of_mem _ h𝔭
    have hTF_gt : ∀ q ∈ TF, q.Prime ∧ X < q := by
      intro q hq
      obtain ⟨𝔭, h𝔭F, rfl⟩ := Finset.mem_image.mp hq
      obtain ⟨𝔮, _, rfl⟩ := Finset.mem_image.mp h𝔭F
      exact ⟨TauCeti.prime_rationalPrimeBelow 𝔮.1, 𝔮.2.2⟩
    rw [← Finset.sum_image (f := fun 𝔭 : HeightOneSpectrum (𝓞 K) ↦
      (Ideal.absNorm 𝔭.asIdeal : ℝ) ^ (-r)) (fun a _ b _ h ↦ Subtype.ext h)]
    have hterm_le : ∑ 𝔭 ∈ F, (Ideal.absNorm 𝔭.asIdeal : ℝ) ^ (-r) ≤
        ∑ 𝔭 ∈ F, (TauCeti.rationalPrimeBelow 𝔭 : ℝ) ^ (-r) := by
      refine Finset.sum_le_sum fun 𝔭 _ ↦ ?_
      have hp_le : TauCeti.rationalPrimeBelow 𝔭 ≤ Ideal.absNorm 𝔭.asIdeal := by
        simpa using TauCeti.rationalPrimeBelow_pow_le_absNorm (𝔭.asIdeal.inertiaDeg_pos ℤ)
      have hqpos : (0 : ℝ) < TauCeti.rationalPrimeBelow 𝔭 := by
        exact_mod_cast (TauCeti.prime_rationalPrimeBelow 𝔭).pos
      exact Real.rpow_le_rpow_of_nonpos hqpos (by exact_mod_cast hp_le) (by linarith)
    have hcomp := TauCeti.sum_comp_rationalPrimeBelow_le (K := K)
      (g := fun q : ℕ ↦ (q : ℝ) ^ (-r)) (fun q _ ↦ by positivity) hF_under
    rw [hK_rank] at hcomp
    let UTF : Finset {q : ℕ // q.Prime ∧ X < q} := TF.subtype fun q ↦ q.Prime ∧ X < q
    have hTF_eq : ∑ q ∈ TF, (q : ℝ) ^ (-r) = ∑ q ∈ UTF, (q.1 : ℝ) ^ (-r) := by
      refine Finset.sum_bij (fun q hq ↦ ⟨q, hTF_gt q hq⟩)
        (fun q hq ↦ Finset.mem_subtype.mpr hq) (fun _ _ _ _ h ↦ congrArg Subtype.val h)
        (fun q hq ↦ ⟨q.1, Finset.mem_subtype.mp hq, rfl⟩) (fun _ _ ↦ rfl)
    have hTF_le_tsum : ∑ q ∈ TF, (q : ℝ) ^ (-r) ≤
        ∑' q : {q : ℕ // q.Prime ∧ X < q}, (q.1 : ℝ) ^ (-r) := by
      rw [hTF_eq]
      exact (summable_prime_gt_rpow_neg hr X).sum_le_tsum UTF fun _ _ ↦ by positivity
    exact (hterm_le.trans hcomp).trans (mul_le_mul_of_nonneg_left hTF_le_tsum (Nat.cast_nonneg s))
  have hlast_rpow_le : (p last : ℝ) ^ (-r) ≤ (p i : ℝ) ^ (-r) := by
    have hpipos : (0 : ℝ) < p i := by exact_mod_cast (hp_prime i).pos
    exact Real.rpow_le_rpow_of_nonpos hpipos (by exact_mod_cast hp_mono.monotone hi_le_last)
      (by linarith)
  exact hA₃_le.trans_lt (hX_sum.trans_le (mul_le_mul_of_nonneg_left hlast_rpow_le (by norm_num)))

/-- For every real `r > 1` and integer `s ≥ 2`, the connected-component count `C_{r, K, 1}` is
unbounded over number fields `K` of degree `s` over `ℚ`. -/
theorem unbounded_connectedComponentCount_of_finrank_eq {r : ℝ} (hr : 1 < r)
    {s : ℕ} (hs : 2 ≤ s) (M : ℕ) :
    ∃ (K : Type) (_ : Field K) (_ : NumberField K),
      Module.finrank ℚ K = s ∧
      (M : ℕ∞) < connectedComponentCount (r : ℂ) K (1 : DirichletCharacter ℂ 1) := by
  classical
  let M' : ℕ := max M 1
  have hM' : 1 ≤ M' := le_max_right M 1
  obtain ⟨p, hp_prime, hp_mono, hp_init, hp_log, _, hp_band, hp_tail⟩ :=
    exists_prime_seq_for_mighty_norms hr hs hM'
  let last : Fin M' := ⟨M' - 1, by omega⟩
  have hX_ev : ∀ᶠ X : ℕ in atTop, p last < X ∧
      (s : ℝ) * ((X : ℝ) ^ (1 - r) / (r - 1)) < (1 / 12) * (p last : ℝ) ^ (-r) := by
    refine (eventually_gt_atTop (p last)).and ?_
    have hexp : 0 < r - 1 := by linarith
    have hpow : Tendsto (fun X : ℕ ↦ (X : ℝ) ^ (1 - r)) atTop (nhds 0) :=
      (tendsto_nat_rpow_neg_atTop hexp).congr (fun X ↦ by congr 1; ring)
    have hlim : Tendsto (fun X : ℕ ↦ (s : ℝ) * ((X : ℝ) ^ (1 - r) / (r - 1))) atTop (nhds 0) := by
      simpa only [zero_div, mul_zero] using (hpow.div_const (r - 1)).const_mul (s : ℝ)
    have hrhs_pos : 0 < (1 / 12) * (p last : ℝ) ^ (-r) := by
      have hplast : (0 : ℝ) < p last := by exact_mod_cast (hp_prime last).pos
      positivity
    exact hlim.eventually (gt_mem_nhds hrhs_pos)
  obtain ⟨X, hX_gt, hX_tail⟩ := hX_ev.exists
  have hX1 : 1 ≤ X := le_trans (hp_prime last).one_lt.le hX_gt.le
  have hX_sum : (s : ℝ) * ∑' q : {q : ℕ // q.Prime ∧ X < q}, (q.1 : ℝ) ^ (-r) <
      (1 / 12) * (p last : ℝ) ^ (-r) := by
    have hs_nonneg : (0 : ℝ) ≤ s := Nat.cast_nonneg s
    exact (mul_le_mul_of_nonneg_left (tsum_prime_gt_rpow_neg_le hr hX1) hs_nonneg).trans_lt hX_tail
  let S : Finset ℕ := Finset.univ.biUnion fun i : Fin M' ↦ primeBand s (p i)
  let T : Finset ℕ := ((Finset.Icc 1 X).filter Nat.Prime) \ S
  have hS : ∀ q ∈ S, q.Prime ∧ s < q := by
    intro q hq
    obtain ⟨i, _, hqi⟩ := Finset.mem_biUnion.mp hq
    obtain ⟨hq_prime, hpi_lt, _⟩ := mem_primeBand.mp hqi
    refine ⟨hq_prime, ?_⟩
    have hp0_le : p ⟨0, hM'⟩ ≤ p i := hp_mono.monotone (Fin.le_def.mpr (Nat.zero_le i.1))
    have hs_pow : s ^ s < q ^ s :=
      (Nat.pow_le_pow_left (le_max_right 2 s) s).trans_lt (hp_init.trans (hp0_le.trans_lt hpi_lt))
    exact (Nat.pow_lt_pow_iff_left (by omega : s ≠ 0)).mp hs_pow
  have hT : ∀ q ∈ T, q.Prime := fun q hq ↦
    (Finset.mem_filter.mp (Finset.mem_sdiff.mp hq).1).2
  have hST : Disjoint S T := disjoint_sdiff_self_right
  obtain ⟨K, _, _, hK_rank, hK_splits, hK_inert⟩ :=
    exists_numberField_splits_and_inert hs S T hS hT hST
  have hp_mem_S : ∀ i : Fin M', p i ∈ S := by
    intro i
    refine Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, ?_⟩
    rw [mem_primeBand]
    exact ⟨hp_prime i, lt_self_pow₀ (hp_prime i).one_lt (by omega : 1 < s), le_rfl⟩
  have hp_mighty : ∀ i : Fin M', IsMightyNorm r K (p i) := by
    intro i
    refine ⟨(hp_prime i).one_lt, ?_, ?_⟩
    · have hcard := hK_splits (p i) (hp_mem_S i)
      have hne : ((Ideal.span {(p i : ℤ)}).primesOver (𝓞 K)).Nonempty :=
        Set.nonempty_of_ncard_ne_zero (by rw [hcard]; omega)
      obtain ⟨Q, hQp, hQo⟩ := hne
      have : Q.IsPrime := hQp
      have : Q.LiesOver (Ideal.span {(p i : ℤ)}) := hQo
      have hne_bot : Q ≠ ⊥ := by
        rw [← Ideal.zero_eq_bot, ← mem_nonZeroDivisors_iff_ne_zero]
        exact NumberField.mem_nonZeroDivisors_of_prime_of_liesOver (hp_prime i) Q
      let 𝔭 : HeightOneSpectrum (𝓞 K) := ⟨Q, hQp, hne_bot⟩
      have hunder : TauCeti.rationalPrimeBelow 𝔭 = p i := by
        rw [TauCeti.rationalPrimeBelow_def, ← hQo.over]
        simp
      exact ⟨𝔭, absNorm_eq_rationalPrimeBelow_of_ncard_primesOver_eq_finrank
        (hK_rank ▸ hcard) 𝔭 hunder⟩
    · let U_i : Set (HeightOneSpectrum (𝓞 K)) := {𝔭 | p i < Ideal.absNorm 𝔭.asIdeal}
      let f : HeightOneSpectrum (𝓞 K) → ℝ := fun 𝔭 ↦ (Ideal.absNorm 𝔭.asIdeal : ℝ) ^ (-r)
      have hf_sum : Summable f := TauCeti.summable_absNorm_rpow_primes_of_one_lt hr
      have hlog_sum : Summable fun 𝔭 : U_i ↦ -Real.log (1 - f 𝔭.1) :=
        summable_neg_log_one_sub_subtype hr (fun 𝔭 ↦ p i < Ideal.absNorm 𝔭.asIdeal)
      have hlog_le : ∑' 𝔭 : U_i, -Real.log (1 - f 𝔭.1) ≤ 2 * ∑' 𝔭 : U_i, f 𝔭.1 := by
        rw [← tsum_mul_left]
        refine hlog_sum.tsum_le_tsum (fun 𝔭 ↦ ?_) ((hf_sum.subtype (· ∈ U_i)).mul_left 2)
        have hle_p0 : f 𝔭.1 ≤ (p ⟨0, hM'⟩ : ℝ) ^ (-r) := by
          have hp0_le : p ⟨0, hM'⟩ ≤ p i := hp_mono.monotone (Fin.le_def.mpr (Nat.zero_le i.1))
          have hp0_lt : p ⟨0, hM'⟩ < Ideal.absNorm 𝔭.1.asIdeal := lt_of_le_of_lt hp0_le 𝔭.2
          have hp0_pos : (0 : ℝ) < p ⟨0, hM'⟩ := by exact_mod_cast (hp_prime ⟨0, hM'⟩).pos
          exact Real.rpow_le_rpow_of_nonpos hp0_pos (by exact_mod_cast hp0_lt.le) (by linarith)
        have h := (hp_log (f 𝔭.1) (by positivity) hle_p0).1
        rwa [Real.log_inv] at h
      let A₁ : Set (HeightOneSpectrum (𝓞 K)) :=
        {𝔭 | p i < Ideal.absNorm 𝔭.asIdeal ∧ TauCeti.rationalPrimeBelow 𝔭 ∈ S}
      let A₂ : Set (HeightOneSpectrum (𝓞 K)) :=
        {𝔭 | p i < Ideal.absNorm 𝔭.asIdeal ∧ TauCeti.rationalPrimeBelow 𝔭 ∈ T}
      let A₃ : Set (HeightOneSpectrum (𝓞 K)) :=
        {𝔭 | p i < Ideal.absNorm 𝔭.asIdeal ∧ X < TauCeti.rationalPrimeBelow 𝔭}
      have hcov : U_i ⊆ A₁ ∪ A₂ ∪ A₃ := by
        intro 𝔭 h𝔭
        by_cases hX_q : X < TauCeti.rationalPrimeBelow 𝔭
        · exact Or.inr ⟨h𝔭, hX_q⟩
        · have hq_le : TauCeti.rationalPrimeBelow 𝔭 ≤ X := not_lt.mp hX_q
          have hq_prime := TauCeti.prime_rationalPrimeBelow 𝔭
          by_cases hq_S : TauCeti.rationalPrimeBelow 𝔭 ∈ S
          · exact Or.inl (Or.inl ⟨h𝔭, hq_S⟩)
          · exact Or.inl (Or.inr ⟨h𝔭, Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr
              ⟨Finset.mem_Icc.mpr ⟨hq_prime.one_lt.le, hq_le⟩, hq_prime⟩, hq_S⟩⟩)
      have hsplit_sum := tsum_split_le_three_pieces hr hcov
      have hA₁_lt := tsum_split_primes_part_lt hr hM' hK_rank hp_prime hp_mono hp_band hK_splits i
      have hA₂_lt := tsum_inert_primes_part_lt hr hs hp_tail hST rfl hK_inert i
      have hA₃_lt := tsum_large_primes_part_lt hr hK_rank hp_prime hp_mono i last
        (by simp [last, Fin.le_def]; omega) hX_sum
      have htotal : ∑' 𝔭 : U_i, f 𝔭.1 < (1 / 4) * (p i : ℝ) ^ (-r) := by
        have hA₁' : ∑' 𝔭 : A₁, (Ideal.absNorm 𝔭.1.asIdeal : ℝ) ^ (-r) <
            (1 / 12) * (p i : ℝ) ^ (-r) := hA₁_lt
        have hA₂' : ∑' 𝔭 : A₂, (Ideal.absNorm 𝔭.1.asIdeal : ℝ) ^ (-r) <
            (1 / 12) * (p i : ℝ) ^ (-r) := hA₂_lt
        have hA₃' : ∑' 𝔭 : A₃, (Ideal.absNorm 𝔭.1.asIdeal : ℝ) ^ (-r) <
            (1 / 12) * (p i : ℝ) ^ (-r) := hA₃_lt
        calc ∑' 𝔭 : U_i, f 𝔭.1
            ≤ (∑' 𝔭 : A₁, (Ideal.absNorm 𝔭.1.asIdeal : ℝ) ^ (-r)) +
              (∑' 𝔭 : A₂, (Ideal.absNorm 𝔭.1.asIdeal : ℝ) ^ (-r)) +
              (∑' 𝔭 : A₃, (Ideal.absNorm 𝔭.1.asIdeal : ℝ) ^ (-r)) := hsplit_sum
          _ < (1 / 12) * (p i : ℝ) ^ (-r) + (1 / 12) * (p i : ℝ) ^ (-r) +
              (1 / 12) * (p i : ℝ) ^ (-r) := add_lt_add (add_lt_add hA₁' hA₂') hA₃'
          _ = (1 / 4) * (p i : ℝ) ^ (-r) := by ring
      have hpi_le_p0 : (p i : ℝ) ^ (-r) ≤ (p ⟨0, hM'⟩ : ℝ) ^ (-r) := by
        have hp0_le : p ⟨0, hM'⟩ ≤ p i := hp_mono.monotone (Fin.le_def.mpr (Nat.zero_le i.1))
        have hp0_pos : (0 : ℝ) < p ⟨0, hM'⟩ := by exact_mod_cast (hp_prime ⟨0, hM'⟩).pos
        exact Real.rpow_le_rpow_of_nonpos hp0_pos (by exact_mod_cast hp0_le) (by linarith)
      have hlog_pi := (hp_log ((p i : ℝ) ^ (-r)) (by positivity) hpi_le_p0).2
      have hlog_lt : ∑' 𝔭 : U_i, -Real.log (1 - f 𝔭.1) < Real.log (1 + (p i : ℝ) ^ (-r)) := by
        linarith [hlog_le, htotal, hlog_pi]
      change ∏' 𝔭 : U_i, (1 - (Ideal.absNorm 𝔭.1.asIdeal : ℝ) ^ (-r))⁻¹ < 1 + (p i : ℝ) ^ (-r)
      rw [tprod_one_sub_absNorm_rpow_inv_eq_exp hr]
      simpa only [Real.exp_log (by positivity : (0 : ℝ) < 1 + (p i : ℝ) ^ (-r))] using
        Real.exp_lt_exp.mpr hlog_lt
  have hcomp_ge := enatCard_ge_succ_of_isMightyNorm hr p hp_mono hp_mighty
  refine ⟨K, inferInstance, inferInstance, hK_rank, ?_⟩
  have hM_lt : (M : ℕ∞) < ((M' + 1 : ℕ) : ℕ∞) := by
    exact_mod_cast (by omega : M < M' + 1)
  exact hM_lt.trans_le hcomp_ge

end Papers.arxiv_2605_26482
