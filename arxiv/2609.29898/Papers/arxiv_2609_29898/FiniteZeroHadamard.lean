module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Aiken Kazin and Shirali Kadyrov,
"Infinitely Many Off-Critical-Line Zeros of the Tempered Xi Function: A Disproof of Yang's
Conjecture", arXiv:2609.29898 (v1), https://arxiv.org/abs/2609.29898v1. Original paper copyright
(c) 2026 Aiken Kazin and Shirali Kadyrov, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import TauCeti.Analysis.Complex.GrowthOrder

import Mathlib.Analysis.Complex.RemovableSingularity
import TauCeti.Analysis.Complex.BorelCaratheodory
import TauCeti.Analysis.Complex.DivisorFactorization
import TauCeti.Analysis.Complex.Liouville
import TauCeti.Analysis.Convex.SimplyConnected
import TauCeti.Analysis.Polynomial.Order

/-!
# Finite-Zero Hadamard Factorization and Real-Axis Decay Obstruction

This module formalizes under standard Lean axioms the finite-zero case of Hadamard's
factorization theorem for entire functions of finite integer order (Boas, *Entire Functions*,
Chapter 2), its specialization to order at most one, the two-sided real-axis decay obstruction
for products of nonzero polynomials with affine exponentials, and the resulting general criterion
forcing infinitely many distinct complex zeros for any nonzero entire function of order at most
one that tends to zero along both directions of the real axis.

## Mathematical overview

1. **Finite-zero Hadamard factorization at integer order `n`**: If `f : ℂ → ℂ` is a nonzero
   entire function of growth order at most `n : ℕ` (`TauCeti.OrderLE f (n : ℝ)`) whose zero set
   `{z : ℂ | f z = 0}` is finite, dividing out the monic polynomial
   `P(z) = ∏_{w ∈ Z} (z - w)^{\mathrm{ord}_w(f)}` cancels the meromorphic divisor of `f` on the
   simply connected plane `ℂ`, yielding an entire logarithm `L` with `f(z) = P(z) exp(L(z))`.
   Polynomial lower bounds near infinity transfer `OrderLE f n` to `exp ∘ L`, Borel–Carathéodory
   (`Differentiable.isBigO_of_cexp_isBigO` at exponent `n + 1 / 2`) upgrades this to
   `L(z) = o(z^{n + 1})`, and strict-growth Liouville rigidity
   (`Differentiable.exists_eq_polynomial_eval_of_isLittleO_pow`) identifies `L` as a polynomial
   `Q` of degree at most `n`. Conversely, every such product `P(z) exp(Q(z))` with `P` monic and
   `Q.natDegree ≤ n` has growth order at most `n` and finitely many zeros.
2. **Order-at-most-one specialization**: For `n = 1`, `Q.natDegree ≤ 1` expresses `Q(z)` as an
   affine function `a * z + b`, producing `f(z) = P(z) exp(a * z + b)` with `P` monic (hence
   nonzero).
3. **Real-axis two-sided decay obstruction and infinite-zeros criterion**: For `P ≠ 0` and
   `a, b ∈ ℂ`, `y ↦ P(y) exp(a * y + b)` cannot tend to `0` as `y → +∞` when `0 < a.re` or
   `a.re = 0`, and cannot tend to `0` as `y → -∞` when `a.re < 0`. Consequently, every nonzero
   entire function of order at most one that vanishes at `±∞` along `ℝ` has infinitely many
   distinct complex zeros.
4. **Sharpness and intended-domain witnesses**: The complex Gaussian `z ↦ exp(-z^2)` is entire,
   nonzero, of growth order at most `2` (and not at most `1`), tends to `0` at `±∞` on `ℝ`, and
   has empty zero set, showing that `TauCeti.OrderLE f 1` cannot be relaxed to
   `TauCeti.OrderLE f 2`. Conversely, the complex cardinal sine `dslope Complex.sin 0` inhabits
   all hypotheses of the order-at-most-one infinite-zeros criterion.

## Main declarations

- `Complex.exists_monic_mul_cexp_polynomial_of_orderLE`: finite-zero Hadamard factorization
  `f(z) = P(z) exp(Q(z))` with `P` monic, `P(z) = 0 ↔ f(z) = 0`, and `Q.natDegree ≤ n`.
- `Complex.orderLE_polynomial_mul_cexp_polynomial`: converse growth bound showing
  `z ↦ P(z) exp(Q(z))` has order at most `n` whenever `Q.natDegree ≤ n`.
- `Complex.orderLE_and_finite_zeros_iff_exists_monic_mul_cexp_polynomial`: characterization of
  nonzero entire functions of order at most `n` with finitely many zeros.
- `Complex.exists_monic_mul_cexp_affine_of_orderLE_one`: monic affine-exponential factorization
  `f(z) = P(z) exp(a * z + b)` at order at most one.
- `Complex.exists_polynomial_mul_cexp_affine_of_orderLE_one`: nonzero-polynomial
  affine-exponential factorization `f(z) = P(z) exp(a * z + b)` at order at most one.
- `Complex.not_tendsto_zero_atTop_polynomial_mul_cexp_of_re_pos`: obstruction at `+∞` when
  `0 < a.re`.
- `Complex.not_tendsto_zero_atBot_polynomial_mul_cexp_of_re_neg`: obstruction at `-∞` when
  `a.re < 0`.
- `Complex.not_tendsto_zero_atTop_polynomial_mul_cexp_of_re_eq_zero`: obstruction at `+∞` when
  `a.re = 0`.
- `Complex.not_tendsto_zero_atTop_and_atBot_polynomial_mul_cexp`: two-sided real-axis decay
  obstruction for `y ↦ P(y) exp(a * y + b)` with `P ≠ 0`.
- `Complex.infinite_zeros_of_orderLE_one_of_tendsto_real_zero`: general infinite-zeros criterion
  for nonzero entire functions of order at most one vanishing at `±∞` along `ℝ`.
- `Complex.orderLE_cexp_neg_sq`, `Complex.not_orderLE_one_cexp_neg_sq`,
  `Complex.tendsto_cexp_neg_sq_ofReal_atTop`, `Complex.tendsto_cexp_neg_sq_ofReal_atBot`,
  `Complex.setOf_cexp_neg_sq_eq_zero`, `Complex.exists_orderLE_two_tendsto_real_zero_empty_zeros`:
  complex Gaussian sharpness witness at growth order `2`.
- `Complex.exists_orderLE_one_tendsto_real_zero_infinite_zeros`: intended-domain inhabitation
  witness (`dslope Complex.sin 0`) satisfying all hypotheses of the order-one criterion.

## Source correspondence

Anchored to `disproof.tex` (`arXiv:2609.29898v1`):
- Section 4 (`\label{sec:complexzeros}`, lines 262–285): finite-zero Hadamard factorization
  (`\label{eq:factor}`, lines 273–278; R. P. Boas, Jr., *Entire Functions*, Chapter 2), the
  real-axis asymptotic contradiction in `\label{lem:hadamard}` (lines 280–284), and the general
  order-at-most-one complex-zero mechanism behind `\label{lem:hadamard}`.

-/

public section

open Asymptotics Bornology Filter Polynomial Set Topology

namespace Papers.arxiv_2609_29898

namespace Complex

open _root_.Complex

/-! ### Auxiliary lemmas on zero multiplicities and polynomial lower bounds -/

/-- The root multiplicity at `z` of a finite product `∏ w ∈ s, (X - C w) ^ (m w)` equals `m z`
if `z ∈ s` and `0` otherwise. -/
private lemma rootMultiplicity_prod_X_sub_C_pow (s : Finset ℂ) (m : ℂ → ℕ) (z : ℂ) :
    (∏ w ∈ s, (Polynomial.X - Polynomial.C w) ^ m w).rootMultiplicity z =
      if z ∈ s then m z else 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    have hpow_monic (w : ℂ) : ((Polynomial.X - Polynomial.C w) ^ m w).Monic :=
      (Polynomial.monic_X_sub_C w).pow (m w)
    have hprod_monic : (∏ w ∈ t, (Polynomial.X - Polynomial.C w) ^ m w).Monic :=
      Polynomial.monic_prod_of_monic t _ fun w _ ↦ hpow_monic w
    have hmul_ne :
        (Polynomial.X - Polynomial.C a) ^ m a *
          (∏ w ∈ t, (Polynomial.X - Polynomial.C w) ^ m w) ≠ 0 :=
      mul_ne_zero (hpow_monic a).ne_zero hprod_monic.ne_zero
    rw [Finset.prod_insert ha, Polynomial.rootMultiplicity_mul hmul_ne, ih]
    rcases eq_or_ne z a with rfl | hza
    · simp [ha, Polynomial.rootMultiplicity_X_sub_C_pow]
    · have hnot_root : ¬ Polynomial.IsRoot ((Polynomial.X - Polynomial.C a) ^ m a) z := by
        rw [Polynomial.IsRoot.def, Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X,
          Polynomial.eval_C]
        exact pow_ne_zero (m a) (sub_ne_zero.mpr hza)
      simp [hza, Polynomial.rootMultiplicity_eq_zero hnot_root]

/-- For a nonzero entire function `f : ℂ → ℂ`, `analyticOrderNatAt f z` is nonzero if and only if
`f z = 0`. -/
private lemma analyticOrderNatAt_ne_zero_iff_eq_zero {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (hne : f ≠ 0) (z : ℂ) :
    analyticOrderNatAt f z ≠ 0 ↔ f z = 0 := by
  have htop : analyticOrderAt f z ≠ ⊤ :=
    mt (AnalyticOnNhd.analyticOrderAt_eq_top_iff_eq_zero z hf.analyticAt).mp hne
  rw [← Nat.cast_ne_zero (R := ℕ∞), Nat.cast_analyticOrderNatAt htop,
    (hf.analyticAt z).analyticOrderAt_ne_zero]

/-- For any natural number `n`, `‖z‖ ^ (n + 1 / 2) = o(z ^ (n + 1))` on `cobounded ℂ`. -/
private lemma isLittleO_norm_rpow_add_half_pow (n : ℕ) :
    (fun z : ℂ ↦ ‖z‖ ^ ((n : ℝ) + 1 / 2)) =o[cobounded ℂ] (fun z : ℂ ↦ z ^ (n + 1)) := by
  have hr_real : (fun r : ℝ ↦ r ^ ((n : ℝ) + 1 / 2)) =o[atTop] (fun r : ℝ ↦ r ^ (n + 1)) := by
    have hgf : ∀ᶠ r : ℝ in atTop, r ^ (n + 1) = 0 → r ^ ((n : ℝ) + 1 / 2) = 0 := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr hz
      exact False.elim (pow_ne_zero (n + 1) hr.ne' hz)
    refine (isLittleO_iff_tendsto' hgf).mpr ?_
    refine (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
    rw [← Real.rpow_natCast r (n + 1), ← Real.rpow_sub hr]
    push_cast
    ring_nf
  have hr_cob :
      (fun z : ℂ ↦ ‖z‖ ^ ((n : ℝ) + 1 / 2)) =o[cobounded ℂ] (fun z : ℂ ↦ ‖z‖ ^ (n + 1)) :=
    (hr_real.comp_tendsto
      (tendsto_norm_cobounded_atTop : Tendsto (fun z : ℂ ↦ ‖z‖) (cobounded ℂ) atTop)).congr
      (fun _ ↦ rfl) (fun _ ↦ rfl)
  have hnorm : (fun z : ℂ ↦ ‖z‖ ^ (n + 1)) =O[cobounded ℂ] (fun z : ℂ ↦ z ^ (n + 1)) :=
    isBigO_of_le _ fun z ↦ by simp [norm_pow]
  exact hr_cob.trans_isBigO hnorm

/-- Outside a bounded set, a complex polynomial has norm at least half its leading coefficient's
norm: eventually in `cobounded ℂ`, `‖P.leadingCoeff‖ / 2 ≤ ‖P.eval z‖`. -/
private lemma eventually_cobounded_le_norm_eval (P : Polynomial ℂ) :
    ∀ᶠ z : ℂ in cobounded ℂ, ‖P.leadingCoeff‖ / 2 ≤ ‖P.eval z‖ := by
  have heq : P.eval ~[cobounded ℂ] (fun z : ℂ ↦ P.leadingCoeff * z ^ P.natDegree) :=
    Polynomial.isEquivalent_cobounded_leading_monomial
  have hdiff :
      ∀ᶠ z : ℂ in cobounded ℂ,
        ‖P.eval z - P.leadingCoeff * z ^ P.natDegree‖ ≤
          (1 / 2 : ℝ) * ‖P.leadingCoeff * z ^ P.natDegree‖ :=
    heq.isLittleO.def (by norm_num : (0 : ℝ) < 1 / 2)
  filter_upwards [hdiff, eventually_cobounded_le_norm 1] with z hz hz1
  have hpow : 1 ≤ ‖z‖ ^ P.natDegree := one_le_pow₀ hz1
  have htri :
      ‖P.leadingCoeff * z ^ P.natDegree‖ - ‖P.eval z - P.leadingCoeff * z ^ P.natDegree‖ ≤
        ‖P.eval z‖ := by
    have h := norm_sub_norm_le (P.leadingCoeff * z ^ P.natDegree)
      (P.leadingCoeff * z ^ P.natDegree - P.eval z)
    rwa [sub_sub_cancel, norm_sub_rev] at h
  have hnorm_lead :
      ‖P.leadingCoeff * z ^ P.natDegree‖ = ‖P.leadingCoeff‖ * ‖z‖ ^ P.natDegree := by
    rw [norm_mul, norm_pow]
  calc
    ‖P.leadingCoeff‖ / 2
      ≤ (‖P.leadingCoeff‖ / 2) * ‖z‖ ^ P.natDegree :=
        le_mul_of_one_le_right (by positivity) hpow
    _ = (1 / 2 : ℝ) * ‖P.leadingCoeff * z ^ P.natDegree‖ := by
        rw [hnorm_lead]
        ring
    _ ≤ ‖P.leadingCoeff * z ^ P.natDegree‖ -
          ‖P.eval z - P.leadingCoeff * z ^ P.natDegree‖ := by linarith
    _ ≤ ‖P.eval z‖ := htri

/-! ### Finite-zero Hadamard factorization at integer growth order -/

/-- **Finite-zero Hadamard factorization at integer order.** Every nonzero entire function
`f : ℂ → ℂ` of growth order at most `n : ℕ` (`TauCeti.OrderLE f (n : ℝ)`) with finitely many
zeros factors globally as `f z = P.eval z * Complex.exp (Q.eval z)` for a monic polynomial `P`
having the exact zero set of `f` and a polynomial `Q` of degree at most `n`. -/
theorem exists_monic_mul_cexp_polynomial_of_orderLE {f : ℂ → ℂ} {n : ℕ}
    (hf : Differentiable ℂ f) (hne : f ≠ 0) (ho : TauCeti.OrderLE f (n : ℝ))
    (hfin : {z : ℂ | f z = 0}.Finite) :
    ∃ P Q : Polynomial ℂ, P.Monic ∧ (∀ z : ℂ, P.eval z = 0 ↔ f z = 0) ∧
      Q.natDegree ≤ n ∧ ∀ z : ℂ, f z = P.eval z * Complex.exp (Q.eval z) := by
  let Z : Finset ℂ := hfin.toFinset
  let P : Polynomial ℂ := ∏ w ∈ Z, (Polynomial.X - Polynomial.C w) ^ analyticOrderNatAt f w
  have hP_monic : P.Monic :=
    Polynomial.monic_prod_of_monic Z _ fun w _ ↦
      (Polynomial.monic_X_sub_C w).pow (analyticOrderNatAt f w)
  have hP_ne : P ≠ 0 := hP_monic.ne_zero
  have hP_zero (z : ℂ) : P.eval z = 0 ↔ f z = 0 := by
    simp only [P, Polynomial.eval_prod, Polynomial.eval_pow, Polynomial.eval_sub,
      Polynomial.eval_X, Polynomial.eval_C, Finset.prod_eq_zero_iff]
    constructor
    · rintro ⟨w, hwZ, hw0⟩
      have hzw : z = w :=
        sub_eq_zero.mp (by_contra fun hne_zw ↦ pow_ne_zero _ hne_zw hw0)
      exact hzw ▸ hfin.mem_toFinset.mp hwZ
    · intro hfz
      refine ⟨z, hfin.mem_toFinset.mpr hfz, ?_⟩
      rw [sub_self]
      exact zero_pow ((analyticOrderNatAt_ne_zero_iff_eq_zero hf hne z).mpr hfz)
  have hf_an : AnalyticOnNhd ℂ f Set.univ := fun z _ ↦ hf.analyticAt z
  have hP_an : AnalyticOnNhd ℂ P.eval Set.univ := AnalyticOnNhd.eval_polynomial P
  have hdiv : MeromorphicOn.divisor f Set.univ = MeromorphicOn.divisor P.eval Set.univ := by
    ext z
    rw [MeromorphicOn.divisor_eq_analyticOrderNatAt hf_an.meromorphicOn
        (hf.analyticAt z) (Set.mem_univ z),
      MeromorphicOn.divisor_eq_analyticOrderNatAt hP_an.meromorphicOn
        (hP_an z (Set.mem_univ z)) (Set.mem_univ z)]
    have hP_ord : analyticOrderNatAt P.eval z = P.rootMultiplicity z := by
      rw [analyticOrderNatAt, Polynomial.analyticOrderAt_eval hP_ne z, ENat.toNat_natCast]
    rw [hP_ord]
    have hrm : P.rootMultiplicity z = analyticOrderNatAt f z := by
      rw [rootMultiplicity_prod_X_sub_C_pow]
      by_cases hz : z ∈ Z
      · simp [hz]
      · simp only [hz, ↓reduceIte]
        have hfz : f z ≠ 0 := fun h0 ↦ hz (hfin.mem_toFinset.mpr h0)
        by_contra hne0
        exact hfz ((analyticOrderNatAt_ne_zero_iff_eq_zero hf hne z).mp (Ne.symm hne0))
    rw [hrm]
  obtain ⟨z₀, hfz₀⟩ := Function.ne_iff.mp hne
  have hPz₀ : P.eval z₀ ≠ 0 := mt (hP_zero z₀).mp hfz₀
  obtain ⟨L, hL_on, heq⟩ := TauCeti.exists_differentiableOn_eqOn_mul_exp_of_divisor_eq
    (convex_univ.isSimplyConnected Set.univ_nonempty) isOpen_univ hf_an hP_an
    ⟨z₀, Set.mem_univ z₀, hfz₀⟩ ⟨z₀, Set.mem_univ z₀, hPz₀⟩ hdiv
  have hL : Differentiable ℂ L := differentiableOn_univ.mp hL_on
  have hfac (z : ℂ) : f z = P.eval z * Complex.exp (L z) := heq (Set.mem_univ z)
  have hexp_O : (fun z ↦ Complex.exp (L z)) =O[cobounded ℂ] f := by
    have hpoly := Polynomial.isBigO_cobounded_of_degree_le
      (P := (1 : Polynomial ℂ)) (Q := P) (by simpa using Polynomial.zero_le_degree_iff.mpr hP_ne)
    exact (hpoly.mul (isBigO_refl (fun z ↦ Complex.exp (L z)) (cobounded ℂ))).congr'
      (Eventually.of_forall fun z ↦ by simp)
      (Eventually.of_forall fun z ↦ (hfac z).symm)
  have hL_ord : TauCeti.OrderLE (fun z ↦ Complex.exp (L z)) (n : ℝ) := hexp_O.orderLE ho
  have hL_bigO : L =O[cobounded ℂ] (fun z : ℂ ↦ ‖z‖ ^ ((n : ℝ) + 1 / 2)) :=
    hL.isBigO_of_cexp_isBigO (by positivity) (hL_ord.isBigO (by linarith))
  have hL_littleO : L =o[cobounded ℂ] (fun z : ℂ ↦ z ^ (n + 1)) :=
    hL_bigO.trans_isLittleO (isLittleO_norm_rpow_add_half_pow n)
  obtain ⟨Q, hQ_deg, rfl⟩ := hL.exists_eq_polynomial_eval_of_isLittleO_pow hL_littleO
  exact ⟨P, Q, hP_monic, hP_zero, hQ_deg, hfac⟩

/-- For any polynomials `P Q : Polynomial ℂ` with `Q.natDegree ≤ n`, the entire function
`z ↦ P.eval z * Complex.exp (Q.eval z)` has growth order at most `n`. -/
theorem orderLE_polynomial_mul_cexp_polynomial {P Q : Polynomial ℂ} {n : ℕ}
    (hQ : Q.natDegree ≤ n) :
    TauCeti.OrderLE (fun z : ℂ ↦ P.eval z * Complex.exp (Q.eval z)) (n : ℝ) := by
  have hP_ord : TauCeti.OrderLE P.eval (n : ℝ) :=
    P.orderLE_eval.mono (Nat.cast_nonneg n)
  have hQ_exp : TauCeti.OrderLE (fun z : ℂ ↦ Complex.exp (Q.eval z)) (n : ℝ) := by
    have hexp_eq :
        (fun z : ℂ ↦ Complex.exp (Q.eval z)) =
          fun z : ℂ ↦ ∏ k ∈ Finset.range (Q.natDegree + 1), Complex.exp (Q.coeff k * z ^ k) := by
      funext z
      rw [Polynomial.eval_eq_sum_range, Complex.exp_sum]
    rw [hexp_eq]
    refine TauCeti.OrderLE.prod fun k hk ↦ ?_
    have hkn : (k : ℝ) ≤ (n : ℝ) := by
      exact_mod_cast (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)).trans hQ
    exact (TauCeti.orderLE_cexp_mul_pow (Q.coeff k) k).mono hkn
  exact hP_ord.mul hQ_exp

/-- **Characterization of finite-zero entire functions of integer order.** A nonzero entire
function `f : ℂ → ℂ` has growth order at most `n : ℕ` and finitely many zeros if and only if
`f` factors as `f z = P.eval z * Complex.exp (Q.eval z)` with `P` monic and `Q.natDegree ≤ n`. -/
theorem orderLE_and_finite_zeros_iff_exists_monic_mul_cexp_polynomial {f : ℂ → ℂ} {n : ℕ}
    (hf : Differentiable ℂ f) (hne : f ≠ 0) :
    (TauCeti.OrderLE f (n : ℝ) ∧ {z : ℂ | f z = 0}.Finite) ↔
      ∃ P Q : Polynomial ℂ, P.Monic ∧ Q.natDegree ≤ n ∧
        ∀ z : ℂ, f z = P.eval z * Complex.exp (Q.eval z) := by
  constructor
  · rintro ⟨ho, hfin⟩
    obtain ⟨P, Q, hPm, -, hQd, hfac⟩ :=
      exists_monic_mul_cexp_polynomial_of_orderLE hf hne ho hfin
    exact ⟨P, Q, hPm, hQd, hfac⟩
  · rintro ⟨P, Q, hPm, hQd, hfac⟩
    have hf_eq : f = fun z : ℂ ↦ P.eval z * Complex.exp (Q.eval z) := funext hfac
    refine ⟨hf_eq ▸ orderLE_polynomial_mul_cexp_polynomial hQd, ?_⟩
    refine (Polynomial.finite_setOfPred_isRoot hPm.ne_zero).subset fun z hz ↦ ?_
    have hmul : P.eval z * Complex.exp (Q.eval z) = 0 := (hfac z).symm.trans hz
    exact (mul_eq_zero.mp hmul).resolve_right (Complex.exp_ne_zero (Q.eval z))

/-! ### Order-at-most-one Hadamard factorization -/

/-- **Finite-zero Hadamard factorization at order at most one (monic form).** Every nonzero
entire function `f : ℂ → ℂ` of growth order at most `1` with finitely many zeros factors as
`f z = P.eval z * Complex.exp (a * z + b)` for a monic polynomial `P` with the same zero set as
`f` and complex constants `a, b`. -/
theorem exists_monic_mul_cexp_affine_of_orderLE_one {f : ℂ → ℂ}
    (hf : Differentiable ℂ f) (hne : f ≠ 0) (ho : TauCeti.OrderLE f 1)
    (hfin : {z : ℂ | f z = 0}.Finite) :
    ∃ (P : Polynomial ℂ) (a b : ℂ), P.Monic ∧ (∀ z : ℂ, P.eval z = 0 ↔ f z = 0) ∧
      ∀ z : ℂ, f z = P.eval z * Complex.exp (a * z + b) := by
  have ho_nat : TauCeti.OrderLE f ((1 : ℕ) : ℝ) := by simpa using ho
  obtain ⟨P, Q, hPm, hPz, hQd, hfac⟩ :=
    exists_monic_mul_cexp_polynomial_of_orderLE hf hne ho_nat hfin
  refine ⟨P, Q.coeff 1, Q.coeff 0, hPm, hPz, fun z ↦ ?_⟩
  rw [hfac z]
  congr 2
  conv_lhs => rw [Polynomial.eq_X_add_C_of_natDegree_le_one hQd]
  simp

/-- **Finite-zero Hadamard factorization at order at most one.** Every nonzero entire function
`f : ℂ → ℂ` of growth order at most `1` with finitely many zeros has the form
`f z = P.eval z * Complex.exp (a * z + b)` for a nonzero polynomial `P` and complex constants
`a, b`. -/
theorem exists_polynomial_mul_cexp_affine_of_orderLE_one {f : ℂ → ℂ}
    (hf : Differentiable ℂ f) (hne : f ≠ 0) (ho : TauCeti.OrderLE f 1)
    (hfin : {z : ℂ | f z = 0}.Finite) :
    ∃ (P : Polynomial ℂ) (a b : ℂ), P ≠ 0 ∧
      ∀ z : ℂ, f z = P.eval z * Complex.exp (a * z + b) := by
  obtain ⟨P, a, b, hPm, -, hfac⟩ := exists_monic_mul_cexp_affine_of_orderLE_one hf hne ho hfin
  exact ⟨P, a, b, hPm.ne_zero, hfac⟩

/-! ### Real-axis two-sided decay obstructions -/

/-- If `P` is a nonzero complex polynomial and `0 < a.re`, then
`y ↦ P.eval (y : ℂ) * Complex.exp (a * (y : ℂ) + b)` does not tend to `0` as `y → +∞`. -/
theorem not_tendsto_zero_atTop_polynomial_mul_cexp_of_re_pos {P : Polynomial ℂ} (hP : P ≠ 0)
    {a : ℂ} (ha : 0 < a.re) (b : ℂ) :
    ¬ Filter.Tendsto (fun y : ℝ ↦ P.eval (y : ℂ) * Complex.exp (a * (y : ℂ) + b))
      Filter.atTop (nhds 0) := by
  intro htend
  have hnorm_zero :
      Tendsto (fun y : ℝ ↦ ‖P.eval (y : ℂ) * Complex.exp (a * (y : ℂ) + b)‖) atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mp htend
  have hP_low : ∀ᶠ y : ℝ in atTop, ‖P.leadingCoeff‖ / 2 ≤ ‖P.eval (y : ℂ)‖ :=
    (RCLike.tendsto_ofReal_atTop_cobounded ℂ).eventually (eventually_cobounded_le_norm_eval P)
  have hc_pos : 0 < ‖P.leadingCoeff‖ / 2 :=
    half_pos (norm_pos_iff.mpr (Polynomial.leadingCoeff_ne_zero.mpr hP))
  have hexp_top :
      Tendsto (fun y : ℝ ↦ (‖P.leadingCoeff‖ / 2) * Real.exp (a.re * y + b.re)) atTop atTop :=
    (Real.tendsto_exp_atTop.comp
      ((tendsto_id.const_mul_atTop ha).atTop_add tendsto_const_nhds)).const_mul_atTop hc_pos
  have hnorm_top :
      Tendsto (fun y : ℝ ↦ ‖P.eval (y : ℂ) * Complex.exp (a * (y : ℂ) + b)‖) atTop atTop := by
    refine tendsto_atTop_mono' atTop ?_ hexp_top
    filter_upwards [hP_low] with y hy
    rw [norm_mul, Complex.norm_exp]
    have hre : (a * (y : ℂ) + b).re = a.re * y + b.re := by simp
    rw [hre]
    exact mul_le_mul_of_nonneg_right hy (Real.exp_pos _).le
  exact not_tendsto_nhds_of_tendsto_atTop hnorm_top 0 hnorm_zero

/-- If `P` is a nonzero complex polynomial and `a.re < 0`, then
`y ↦ P.eval (y : ℂ) * Complex.exp (a * (y : ℂ) + b)` does not tend to `0` as `y → -∞`. -/
theorem not_tendsto_zero_atBot_polynomial_mul_cexp_of_re_neg {P : Polynomial ℂ} (hP : P ≠ 0)
    {a : ℂ} (ha : a.re < 0) (b : ℂ) :
    ¬ Filter.Tendsto (fun y : ℝ ↦ P.eval (y : ℂ) * Complex.exp (a * (y : ℂ) + b))
      Filter.atBot (nhds 0) := by
  intro htend
  have hP_neg : P.comp (-Polynomial.X) ≠ 0 := by
    rw [Ne, Polynomial.comp_eq_zero_iff]
    simp [hP]
  have ha_pos : 0 < (-a).re := by simpa using neg_pos.mpr ha
  refine not_tendsto_zero_atTop_polynomial_mul_cexp_of_re_pos hP_neg ha_pos b ?_
  refine (htend.comp Filter.tendsto_neg_atTop_atBot).congr fun y ↦ ?_
  simp [Function.comp_apply, mul_neg, neg_mul]

/-- If `P` is a nonzero complex polynomial and `a.re = 0`, then
`y ↦ P.eval (y : ℂ) * Complex.exp (a * (y : ℂ) + b)` does not tend to `0` as `y → +∞`. -/
theorem not_tendsto_zero_atTop_polynomial_mul_cexp_of_re_eq_zero {P : Polynomial ℂ} (hP : P ≠ 0)
    {a : ℂ} (ha : a.re = 0) (b : ℂ) :
    ¬ Filter.Tendsto (fun y : ℝ ↦ P.eval (y : ℂ) * Complex.exp (a * (y : ℂ) + b))
      Filter.atTop (nhds 0) := by
  intro htend
  have hnorm_zero :
      Tendsto (fun y : ℝ ↦ ‖P.eval (y : ℂ) * Complex.exp (a * (y : ℂ) + b)‖) atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mp htend
  have hP_low : ∀ᶠ y : ℝ in atTop, ‖P.leadingCoeff‖ / 2 ≤ ‖P.eval (y : ℂ)‖ :=
    (RCLike.tendsto_ofReal_atTop_cobounded ℂ).eventually (eventually_cobounded_le_norm_eval P)
  have hc_pos : 0 < (‖P.leadingCoeff‖ / 2) * Real.exp b.re :=
    mul_pos (half_pos (norm_pos_iff.mpr (Polynomial.leadingCoeff_ne_zero.mpr hP)))
      (Real.exp_pos b.re)
  have hlow :
      ∀ᶠ y : ℝ in atTop,
        (‖P.leadingCoeff‖ / 2) * Real.exp b.re ≤
          ‖P.eval (y : ℂ) * Complex.exp (a * (y : ℂ) + b)‖ := by
    filter_upwards [hP_low] with y hy
    have hre : (a * (y : ℂ) + b).re = b.re := by simp [ha]
    rw [norm_mul, Complex.norm_exp, hre]
    exact mul_le_mul_of_nonneg_right hy (Real.exp_pos b.re).le
  exact hc_pos.not_ge (ge_of_tendsto hnorm_zero hlow)

/-- **Two-sided real-axis decay obstruction.** For any nonzero polynomial `P : Polynomial ℂ` and
constants `a b : ℂ`, the function `y ↦ P.eval (y : ℂ) * Complex.exp (a * (y : ℂ) + b)` cannot
tend to `0` along both `atTop` and `atBot` on `ℝ`. -/
theorem not_tendsto_zero_atTop_and_atBot_polynomial_mul_cexp {P : Polynomial ℂ} (hP : P ≠ 0)
    (a b : ℂ) :
    ¬ (Filter.Tendsto (fun y : ℝ ↦ P.eval (y : ℂ) * Complex.exp (a * (y : ℂ) + b))
        Filter.atTop (nhds 0) ∧
      Filter.Tendsto (fun y : ℝ ↦ P.eval (y : ℂ) * Complex.exp (a * (y : ℂ) + b))
        Filter.atBot (nhds 0)) := by
  rintro ⟨htop, hbot⟩
  rcases lt_trichotomy a.re 0 with ha | ha | ha
  · exact not_tendsto_zero_atBot_polynomial_mul_cexp_of_re_neg hP ha b hbot
  · exact not_tendsto_zero_atTop_polynomial_mul_cexp_of_re_eq_zero hP ha b htop
  · exact not_tendsto_zero_atTop_polynomial_mul_cexp_of_re_pos hP ha b htop

/-! ### General infinite-zeros criterion at order at most one -/

/-- **Infinite complex zeros from order at most one and real-axis vanishing at `±∞`.** Every
nonzero entire function `f : ℂ → ℂ` of growth order at most `1` satisfying `f(y) → 0` as
`y → +∞` and as `y → -∞` along `ℝ` has infinitely many distinct complex zeros. -/
theorem infinite_zeros_of_orderLE_one_of_tendsto_real_zero {f : ℂ → ℂ}
    (hf : Differentiable ℂ f) (hne : f ≠ 0) (ho : TauCeti.OrderLE f 1)
    (htop : Filter.Tendsto (fun y : ℝ ↦ f (y : ℂ)) Filter.atTop (nhds 0))
    (hbot : Filter.Tendsto (fun y : ℝ ↦ f (y : ℂ)) Filter.atBot (nhds 0)) :
    {z : ℂ | f z = 0}.Infinite := by
  by_contra hnot_inf
  obtain ⟨P, a, b, hP, hfac⟩ :=
    exists_polynomial_mul_cexp_affine_of_orderLE_one hf hne ho (Set.not_infinite.mp hnot_inf)
  have hreal :
      (fun y : ℝ ↦ f (y : ℂ)) =
        fun y : ℝ ↦ P.eval (y : ℂ) * Complex.exp (a * (y : ℂ) + b) :=
    funext fun y ↦ hfac (y : ℂ)
  rw [hreal] at htop hbot
  exact not_tendsto_zero_atTop_and_atBot_polynomial_mul_cexp hP a b ⟨htop, hbot⟩

/-! ### Sharpness at order `2` and intended-domain benchmark witnesses -/

/-- The complex Gaussian `z ↦ Complex.exp (-z ^ 2)` has growth order at most `2`. -/
theorem orderLE_cexp_neg_sq : TauCeti.OrderLE (fun z : ℂ ↦ Complex.exp (-z ^ 2)) 2 := by
  simpa using TauCeti.orderLE_cexp_mul_pow (-1 : ℂ) 2

/-- The complex Gaussian `z ↦ Complex.exp (-z ^ 2)` does not have growth order at most `1`. -/
theorem not_orderLE_one_cexp_neg_sq :
    ¬ TauCeti.OrderLE (fun z : ℂ ↦ Complex.exp (-z ^ 2)) 1 := by
  intro ho
  have hrot : TauCeti.OrderLE (fun w : ℂ ↦ Complex.exp (w ^ 2)) 1 := by
    refine (ho.comp_mul_add Complex.I 0).mono le_rfl |> fun h ↦ ?_
    convert h using 1
    ext w
    simp [mul_pow]
  have hle : (2 : ℝ) ≤ 1 := (TauCeti.orderLE_cexp_pow_iff (by decide : 2 ≠ 0)).mp hrot
  linarith

/-- Along the positive real axis, `y ↦ Complex.exp (-(y : ℂ) ^ 2)` tends to `0`. -/
theorem tendsto_cexp_neg_sq_ofReal_atTop :
    Filter.Tendsto (fun y : ℝ ↦ Complex.exp (-(y : ℂ) ^ 2)) Filter.atTop (nhds 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hsq : Tendsto (fun y : ℝ ↦ -y ^ 2) atTop atBot :=
    tendsto_neg_atTop_atBot.comp (tendsto_pow_atTop (by decide : 2 ≠ 0))
  refine (Real.tendsto_exp_atBot.comp hsq).congr fun y ↦ ?_
  simp [Complex.norm_exp, ← ofReal_pow]

/-- Along the negative real axis, `y ↦ Complex.exp (-(y : ℂ) ^ 2)` tends to `0`. -/
theorem tendsto_cexp_neg_sq_ofReal_atBot :
    Filter.Tendsto (fun y : ℝ ↦ Complex.exp (-(y : ℂ) ^ 2)) Filter.atBot (nhds 0) := by
  refine (tendsto_cexp_neg_sq_ofReal_atTop.comp Filter.tendsto_neg_atBot_atTop).congr fun y ↦ ?_
  simp

/-- The complex Gaussian `z ↦ Complex.exp (-z ^ 2)` has no complex zeros. -/
theorem setOf_cexp_neg_sq_eq_zero :
    {z : ℂ | Complex.exp (-z ^ 2) = 0} = ∅ :=
  Set.eq_empty_iff_forall_notMem.mpr fun z hz ↦ Complex.exp_ne_zero (-z ^ 2) hz

/-- **Order-two sharpness of the infinite-zeros criterion.** There exists a nonzero entire
function `f : ℂ → ℂ` of growth order at most `2` (specifically `z ↦ Complex.exp (-z ^ 2)`) that
tends to `0` as `y → +∞` and as `y → -∞` along `ℝ` yet has empty complex zero set; thus
`TauCeti.OrderLE f 1` in `infinite_zeros_of_orderLE_one_of_tendsto_real_zero` cannot be relaxed
to `TauCeti.OrderLE f 2`. -/
theorem exists_orderLE_two_tendsto_real_zero_empty_zeros :
    ∃ f : ℂ → ℂ, Differentiable ℂ f ∧ f ≠ 0 ∧ TauCeti.OrderLE f 2 ∧ ¬ TauCeti.OrderLE f 1 ∧
      Filter.Tendsto (fun y : ℝ ↦ f (y : ℂ)) Filter.atTop (nhds 0) ∧
      Filter.Tendsto (fun y : ℝ ↦ f (y : ℂ)) Filter.atBot (nhds 0) ∧
      {z : ℂ | f z = 0} = ∅ :=
  ⟨fun z ↦ Complex.exp (-z ^ 2),
    (differentiable_id.pow 2).neg.cexp,
    fun h ↦ Complex.exp_ne_zero (-(0 : ℂ) ^ 2) (congrFun h 0),
    orderLE_cexp_neg_sq,
    not_orderLE_one_cexp_neg_sq,
    tendsto_cexp_neg_sq_ofReal_atTop,
    tendsto_cexp_neg_sq_ofReal_atBot,
    setOf_cexp_neg_sq_eq_zero⟩

/-- **Intended-domain inhabitation witness at order at most one.** The entire cardinal sine
`dslope Complex.sin 0` is complex differentiable, nonzero, of growth order at most `1`, and
tends to `0` at both `+∞` and `-∞` on `ℝ`, hence has infinitely many complex zeros by
`infinite_zeros_of_orderLE_one_of_tendsto_real_zero`. -/
theorem exists_orderLE_one_tendsto_real_zero_infinite_zeros :
    ∃ f : ℂ → ℂ, Differentiable ℂ f ∧ f ≠ 0 ∧ TauCeti.OrderLE f 1 ∧
      Filter.Tendsto (fun y : ℝ ↦ f (y : ℂ)) Filter.atTop (nhds 0) ∧
      Filter.Tendsto (fun y : ℝ ↦ f (y : ℂ)) Filter.atBot (nhds 0) ∧
      {z : ℂ | f z = 0}.Infinite := by
  let f : ℂ → ℂ := dslope Complex.sin 0
  have hf : Differentiable ℂ f :=
    differentiableOn_univ.mp
      ((Complex.differentiableOn_dslope Filter.univ_mem).mpr
        Complex.differentiable_sin.differentiableOn)
  have hne : f ≠ 0 := by
    intro h0
    have hf0 : f 0 = 0 := congrFun h0 0
    simp [f, dslope_same, Complex.deriv_sin] at hf0
  have hsin_ord : TauCeti.OrderLE Complex.sin 1 := by
    have hsin_eq :
        Complex.sin = fun z : ℂ ↦
          (Complex.I / 2) * (Complex.exp ((-Complex.I) * z) - Complex.exp (Complex.I * z)) := by
      funext z
      have he₁ : -z * Complex.I = (-Complex.I) * z := by ring
      have he₂ : z * Complex.I = Complex.I * z := by ring
      rw [Complex.sin, he₁, he₂]
      ring
    rw [hsin_eq]
    exact ((TauCeti.orderLE_cexp_mul (-Complex.I)).sub
      (TauCeti.orderLE_cexp_mul Complex.I)).const_mul (Complex.I / 2)
  have hf_O : f =O[cobounded ℂ] Complex.sin := by
    refine IsBigO.of_bound 1 ?_
    filter_upwards [eventually_cobounded_le_norm 1] with z hz
    have hz0 : z ≠ 0 := by
      rintro rfl
      simp only [norm_zero] at hz
      linarith
    have hfz : f z = Complex.sin z / z := by
      simp [f, dslope_of_ne _ hz0, slope_def_field]
    rw [hfz, norm_div, one_mul]
    exact div_le_self (norm_nonneg _) hz
  have ho : TauCeti.OrderLE f 1 := hf_O.orderLE hsin_ord
  have htop : Filter.Tendsto (fun y : ℝ ↦ f (y : ℂ)) Filter.atTop (nhds 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
      tendsto_inv_atTop_zero
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with y hy
    have hyc : (y : ℂ) ≠ 0 := ofReal_ne_zero.mpr hy.ne'
    have hfy : f (y : ℂ) = Complex.sin (y : ℂ) / (y : ℂ) := by
      simp [f, dslope_of_ne _ hyc, slope_def_field]
    rw [hfy, norm_div, ← ofReal_sin, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_eq_abs, abs_of_pos hy, div_eq_mul_inv]
    exact mul_le_of_le_one_left (inv_nonneg.mpr hy.le) (Real.abs_sin_le_one y)
  have hbot : Filter.Tendsto (fun y : ℝ ↦ f (y : ℂ)) Filter.atBot (nhds 0) := by
    refine (htop.comp Filter.tendsto_neg_atBot_atTop).congr' ?_
    filter_upwards [eventually_lt_atBot (0 : ℝ)] with y hy
    have hyc : (y : ℂ) ≠ 0 := ofReal_ne_zero.mpr hy.ne
    have hnyc : -(y : ℂ) ≠ 0 := neg_ne_zero.mpr hyc
    have hf_pos : f (-(y : ℂ)) = Complex.sin (-(y : ℂ)) / (-(y : ℂ)) := by
      simp [f, dslope_of_ne _ hnyc, slope_def_field]
    have hf_neg : f (y : ℂ) = Complex.sin (y : ℂ) / (y : ℂ) := by
      simp [f, dslope_of_ne _ hyc, slope_def_field]
    simp only [Function.comp_apply, ofReal_neg, hf_pos, hf_neg, Complex.sin_neg, neg_div_neg_eq]
  exact ⟨f, hf, hne, ho, htop, hbot,
    infinite_zeros_of_orderLE_one_of_tendsto_real_zero hf hne ho htop hbot⟩

end Complex

end Papers.arxiv_2609_29898
