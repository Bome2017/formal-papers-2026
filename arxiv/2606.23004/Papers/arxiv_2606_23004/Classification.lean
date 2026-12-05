module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hal Simpson, Paul J. Truman, "Bicyclic
   biskew braces", arXiv:2606.23004, https://arxiv.org/abs/2606.23004. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Data.Nat.Squarefree
public import Papers.arxiv_2606_23004.OddPrimePower
public import Papers.arxiv_2606_23004.TwoPower

import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Bicyclic Braces of Arbitrary Order and Classification of Bicyclic Biskew Braces

This module formalizes the general classification of finite bicyclic braces and finite bicyclic
biskew braces from Hal Simpson and Paul J. Truman, *Bicyclic biskew braces* (`arXiv:2606.23004`),
combining the Sylow decomposition and circle-operation tools with the odd prime-power and $2$-power
classifications to establish the main theorem and all compiled examples, proved in Lean with
standard axioms.

## Main declarations

- `Papers.arxiv_2606_23004.IsAdmissibleDivisor`,
  `Papers.arxiv_2606_23004.isUnit_one_add_mul_of_isAdmissibleDivisor`,
  `Papers.arxiv_2606_23004.zmodCircleBracePiEquiv`: admissible divisors $w \mid n$ (divisible by
  every prime factor of $n$, and divisible by $4$ whenever $4 \mid n$), their $p$-adic valuation
  characterization, and the Chinese Remainder Theorem decomposition of
  $(\mathbb{Z}/n\mathbb{Z}, +, \circ_w)$ into prime-power circle braces.
- `Papers.arxiv_2606_23004.isBicyclicBrace_zmodCircleBrace_of_isAdmissibleDivisor`,
  `Papers.arxiv_2606_23004.nonempty_skewLeftBraceEquiv_zmodCircleBrace_admissible_iff`,
  `Papers.arxiv_2606_23004.admissibleDivisorEquivBicyclicBraceIsoClass`: classification of
  isomorphism classes of bicyclic braces of order $n$ via admissible divisors of $n$.
- `Papers.arxiv_2606_23004.isTrivial_zmodCircleBrace_iff`,
  `Papers.arxiv_2606_23004.isBiSkewBrace_zmodCircleBrace_iff_sq_eq_zero`,
  `Papers.arxiv_2606_23004.exists_circleOp_conj_iff_sq_eq_zero`,
  `Papers.arxiv_2606_23004.isBiSkewBrace_zmodCircleBrace_iff`: algebraic and left-regular
  normalizer criteria characterizing when $(\mathbb{Z}/n\mathbb{Z}, +, \circ_w)$ is biskew
  ($w^2 = 0$ in $\mathbb{Z}/n\mathbb{Z}$, i.e., $n \mid w^2$).
- `Papers.arxiv_2606_23004.admissibleBiSkewDivisorEquivBicyclicBiSkewBraceIsoClass`,
  `Papers.arxiv_2606_23004.existsUnique_admissibleDivisor_skewLeftBraceEquiv`,
  `Papers.arxiv_2606_23004.isBiSkewBrace_iff_dvd_sq_of_skewLeftBraceEquiv_zmodCircleBrace`,
  `Papers.arxiv_2606_23004.existsUnique_admissibleDivisor_of_natCard_eq`: main classification of
  finite bicyclic braces and bicyclic biskew braces.
- `Papers.arxiv_2606_23004.isAdmissibleDivisor_iff_eq_of_squarefree`,
  `Papers.arxiv_2606_23004.natCard_bicyclicBraceIsoClass_of_squarefree`,
  `Papers.arxiv_2606_23004.isBiSkewBrace_of_squarefree`,
  `Papers.arxiv_2606_23004.isAdmissibleDivisor_div_prime_of_odd`,
  `Papers.arxiv_2606_23004.not_isTrivial_zmodCircleBrace_div_prime_of_odd`,
  `Papers.arxiv_2606_23004.forall_isTrivial_bicyclicBrace_iff_squarefree_of_odd`: squarefree
  uniqueness and odd non-squarefree nontrivial biskew construction.
- `Papers.arxiv_2606_23004.prodOddPrimesPowAdmissibleEquiv`,
  `Papers.arxiv_2606_23004.natCard_bicyclicBraceIsoClass_prod_odd_primes_pow`,
  `Papers.arxiv_2606_23004.natCard_bicyclicBiSkewBraceIsoClass_prod_odd_primes_pow`: enumeration
  of bicyclic ($e^r$) and bicyclic biskew ($\lfloor (e + 2)/2 \rfloor^r$) braces of order
  $(p_1 \cdots p_r)^e$ for distinct odd primes.
- `Papers.arxiv_2606_23004.isAdmissibleDivisor_7500_iff`,
  `Papers.arxiv_2606_23004.isAdmissibleDivisor_7500_and_dvd_sq_iff`,
  `Papers.arxiv_2606_23004.not_exists_group_circleOp_7500_10`,
  `Papers.arxiv_2606_23004.not_isBiSkewBrace_zmodCircleBrace_7500_60`,
  `Papers.arxiv_2606_23004.zmodCircleBrace_7500_300_bicyclic_biSkew_nontrivial`: explicit
  benchmarks at $n = 7500 = 2^2 \cdot 3 \cdot 5^4$.

## Source correspondence

- `main.tex`, Section 1 and Section 5:
  - `\label{theorem_main}` (lines 85--92): `IsAdmissibleDivisor`,
    `admissibleDivisorEquivBicyclicBraceIsoClass`,
    `admissibleBiSkewDivisorEquivBicyclicBiSkewBraceIsoClass`,
    `existsUnique_admissibleDivisor_skewLeftBraceEquiv`,
    `isBiSkewBrace_iff_dvd_sq_of_skewLeftBraceEquiv_zmodCircleBrace`,
    `existsUnique_admissibleDivisor_of_natCard_eq`.
  - `\label{prop_circle_general}` (lines 365--374): `zmodCircleBracePiEquiv`,
    `isBicyclicBrace_zmodCircleBrace_of_isAdmissibleDivisor`,
    `nonempty_skewLeftBraceEquiv_zmodCircleBrace_admissible_iff`,
    `exists_admissibleDivisor_skewLeftBraceEquiv`,
    `admissibleDivisorEquivBicyclicBraceIsoClass`.
  - `\label{prop_biskew_general}` and `\label{eqn_biskew_condition}` (lines 379--398):
    `isBiSkewBrace_zmodCircleBrace_iff_sq_eq_zero`, `exists_circleOp_conj_iff_sq_eq_zero`,
    `exists_mulLeftRegHom_conj_one_iff_sq_eq_zero`, `isBiSkewBrace_zmodCircleBrace_iff`,
    `isBiSkewBrace_zmodCircleBrace_of_isAdmissibleDivisor_iff`.
  - Odd squarefree vs non-squarefree family (lines 400--404):
    `isAdmissibleDivisor_iff_eq_of_squarefree`,
    `subsingleton_bicyclicBraceIsoClass_of_squarefree`,
    `natCard_bicyclicBraceIsoClass_of_squarefree`,
    `nonempty_skewLeftBraceEquiv_trivial_of_squarefree`,
    `isBiSkewBrace_of_squarefree`, `exists_prime_sq_dvd_of_odd_of_not_squarefree`,
    `isAdmissibleDivisor_div_prime_of_odd`, `dvd_sq_div_prime`,
    `not_isTrivial_zmodCircleBrace_div_prime_of_odd`,
    `forall_isTrivial_bicyclicBrace_iff_squarefree_of_odd`.
  - Prime-product power family $n = (p_1 \cdots p_r)^e$ (lines 406--408):
    `prodOddPrimesPowAdmissibleEquiv`, `dvd_sq_prod_odd_primes_pow_iff`,
    `natCard_bicyclicBraceIsoClass_prod_odd_primes_pow`,
    `natCard_bicyclicBiSkewBraceIsoClass_prod_odd_primes_pow`.
  - Order $n = 7500$ benchmarks (lines 410--421): `isAdmissibleDivisor_7500_iff`,
    `isAdmissibleDivisor_7500_and_dvd_sq_iff`, `natCard_bicyclicBraceIsoClass_7500`,
    `natCard_bicyclicBiSkewBraceIsoClass_7500`, `circleOp_7500_10_5000`,
    `not_exists_group_circleOp_7500_10`, `not_isBiSkewBrace_zmodCircleBrace_7500_60`,
    `zmodCircleBrace_7500_60_inv_one`, `zmodCircleBrace_7500_60_lhs_val`,
    `zmodCircleBrace_7500_60_rhs_val`, `zmodCircleBrace_7500_300_bicyclic_biSkew_nontrivial`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2606_23004

open PaperLib
open scoped IsMulCommutative

/-! ### 1. Admissible Divisors and Prime-Power CRT Decomposition of `ZModCircleBrace` -/

section AdmissibleDivisorsAndCRT

/-- A positive divisor $w$ of $n$ is **admissible** if every prime dividing $n$ also divides $w$
and $4 \mid w$ whenever $4 \mid n$. -/
def IsAdmissibleDivisor (n w : ℕ) : Prop :=
  0 < w ∧ w ∣ n ∧ (∀ p : ℕ, p.Prime → p ∣ n → p ∣ w) ∧ (4 ∣ n → 4 ∣ w)

/-- Definitional expansion of `IsAdmissibleDivisor`. -/
theorem isAdmissibleDivisor_def (n w : ℕ) :
    IsAdmissibleDivisor n w =
      (0 < w ∧ w ∣ n ∧ (∀ p : ℕ, p.Prime → p ∣ n → p ∣ w) ∧ (4 ∣ n → 4 ∣ w)) := rfl

@[simp, grind =]
theorem isAdmissibleDivisor_iff {n w : ℕ} :
    IsAdmissibleDivisor n w ↔
      0 < w ∧ w ∣ n ∧ (∀ p : ℕ, p.Prime → p ∣ n → p ∣ w) ∧ (4 ∣ n → 4 ∣ w) := Iff.rfl

/-- Every positive integer $n$ is an admissible divisor of itself. -/
theorem isAdmissibleDivisor_self {n : ℕ} (hn : 0 < n) : IsAdmissibleDivisor n n :=
  ⟨hn, dvd_rfl, fun _ _ hp ↦ hp, id⟩

/-- For $n \ne 0$ and any admissible divisor $w$ of $n$, $1 + w x$ is a unit in `ZMod n` for all
$x \in \mathbb{Z}/n\mathbb{Z}$. -/
theorem isUnit_one_add_mul_of_isAdmissibleDivisor {n w : ℕ} [NeZero n]
    (hw : IsAdmissibleDivisor n w) (x : ZMod n) :
    IsUnit (1 + (w : ZMod n) * x) :=
  for_all_isUnit_one_add_mul_of_prime_dvd hw.2.2.1 x

/-- For $n \ne 0$, an admissible divisor $w$ of $n$ satisfies $v_p(w) \le v_p(n)$ at every prime
$p$. -/
theorem padicValNat_le_factorization_of_isAdmissibleDivisor {n w : ℕ} [NeZero n]
    (hw : IsAdmissibleDivisor n w) {p : ℕ} (hp : p.Prime) :
    padicValNat p w ≤ n.factorization p := by
  rw [Nat.padicValNat_def, ← Nat.factorization_def w hp]
  exact (Nat.factorization_le_iff_dvd hw.1.ne' (NeZero.ne n)).mpr hw.2.1 p

/-- At every $p \notin n.\mathrm{primeFactors}$ ($n \ne 0$), an admissible divisor $w$ of $n$ has
$w.\mathrm{factorization}\; p = 0$. -/
theorem factorization_eq_zero_of_notMem_primeFactors_of_isAdmissibleDivisor {n w : ℕ} [NeZero n]
    (hw : IsAdmissibleDivisor n w) {p : ℕ} (hp_notMem : p ∉ n.primeFactors) :
    w.factorization p = 0 := by
  have hn0 : n.factorization p = 0 := Finsupp.notMem_support_iff.mp hp_notMem
  have hle : w.factorization p ≤ n.factorization p :=
    (Nat.factorization_le_iff_dvd hw.1.ne' (NeZero.ne n)).mpr hw.2.1 p
  omega

/-- At every prime factor $p \in n.\mathrm{primeFactors}$ ($n \ne 0$), an admissible divisor $w$
of $n$ satisfies $1 \le v_p(w) \le v_p(n)$. -/
theorem padicValNat_bounds_of_isAdmissibleDivisor {n w : ℕ} [NeZero n]
    (hw : IsAdmissibleDivisor n w) {p : ℕ} (hp_mem : p ∈ n.primeFactors) :
    1 ≤ padicValNat p w ∧ padicValNat p w ≤ n.factorization p := by
  have hp : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
  have : Fact p.Prime := ⟨hp⟩
  have hpw : p ^ 1 ∣ w := by
    simpa using hw.2.2.1 p hp (Nat.dvd_of_mem_primeFactors hp_mem)
  refine ⟨?_, padicValNat_le_factorization_of_isAdmissibleDivisor hw hp⟩
  rwa [Nat.padicValNat_def, ← multiplicity_dvd_iff_le hw.1.ne']

/-- When $2 \in n.\mathrm{primeFactors}$ and $v_2(n) = 1$, every admissible divisor $w$ of $n$
satisfies $v_2(w) = 1$. -/
theorem padicValNat_two_eq_one_of_isAdmissibleDivisor {n w : ℕ} [NeZero n]
    (hw : IsAdmissibleDivisor n w) (h2_mem : 2 ∈ n.primeFactors)
    (h2_eq : n.factorization 2 = 1) :
    padicValNat 2 w = 1 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have h2w : 2 ^ 1 ∣ w := by
    simpa using hw.2.2.1 2 Nat.prime_two (Nat.dvd_of_mem_primeFactors h2_mem)
  have hlb : 1 ≤ padicValNat 2 w := by
    rwa [Nat.padicValNat_def, ← multiplicity_dvd_iff_le hw.1.ne']
  have hub := padicValNat_le_factorization_of_isAdmissibleDivisor hw Nat.prime_two
  omega

/-- When $2 \le v_2(n)$ ($n \ne 0$), every admissible divisor $w$ of $n$ satisfies
$2 \le v_2(w) \le v_2(n)$. -/
theorem padicValNat_two_bounds_of_isAdmissibleDivisor {n w : ℕ} [NeZero n]
    (hw : IsAdmissibleDivisor n w) (h2_ge : 2 ≤ n.factorization 2) :
    2 ≤ padicValNat 2 w ∧ padicValNat 2 w ≤ n.factorization 2 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have h4n : 4 ∣ n := (pow_dvd_pow 2 h2_ge).trans (Nat.ordProj_dvd n 2)
  have h4w : 2 ^ 2 ∣ w := hw.2.2.2 h4n
  have hlb : 2 ≤ padicValNat 2 w := by
    rwa [Nat.padicValNat_def, ← multiplicity_dvd_iff_le hw.1.ne']
  exact ⟨hlb, padicValNat_le_factorization_of_isAdmissibleDivisor hw Nat.prime_two⟩

/-- Restriction of the circle unit condition along any divisibility $m \mid n$. -/
theorem isUnit_one_add_mul_of_dvd {m n w : ℕ} (hdvd : m ∣ n)
    (hw : ∀ x : ZMod n, IsUnit (1 + (w : ZMod n) * x)) :
    ∀ x : ZMod m, IsUnit (1 + (w : ZMod m) * x) := by
  intro x
  obtain ⟨k, rfl⟩ := ZMod.intCast_surjective x
  have hu := (hw (k : ZMod n)).map (ZMod.castHom hdvd (ZMod m))
  simpa only [map_add, map_one, map_mul, map_natCast, map_intCast] using hu

/-- **Chinese Remainder Theorem Prime-Power Decomposition of `ZModCircleBrace`**: for $n \ne 0$ and
any natural parameter $w$ satisfying the circle unit condition modulo $n$, the circle brace
$(\mathbb{Z}/n\mathbb{Z}, +, \circ_w)$ decomposes canonically as the direct product over
$p \in n.\mathrm{primeFactors}$ of $(\mathbb{Z}/p^{v_p(n)}\mathbb{Z}, +, \circ_w)$. -/
noncomputable def zmodCircleBracePiEquiv (n : ℕ) [NeZero n] {w : ℕ}
    (hw : ∀ x : ZMod n, IsUnit (1 + (w : ZMod n) * x))
    (hw_p : ∀ p : n.primeFactors,
      ∀ x : ZMod (p.1 ^ n.factorization p.1),
        IsUnit (1 + (w : ZMod (p.1 ^ n.factorization p.1)) * x) :=
      fun p ↦ isUnit_one_add_mul_of_dvd (Nat.ordProj_dvd n p.1) hw) :
    SkewLeftBraceEquiv (ZModCircleBrace n (w : ZMod n) hw)
      (∀ p : n.primeFactors,
        ZModCircleBrace (p.1 ^ n.factorization p.1)
          (w : ZMod (p.1 ^ n.factorization p.1)) (hw_p p)) := by
  let toPiHom : SkewLeftBraceHom (ZModCircleBrace n (w : ZMod n) hw)
      (∀ p : n.primeFactors,
        ZModCircleBrace (p.1 ^ n.factorization p.1)
          (w : ZMod (p.1 ^ n.factorization p.1)) (hw_p p)) :=
    { toFun := fun x p ↦
        ZModCircleBrace.mk
          (ZMod.castHom (Nat.ordProj_dvd n p.1) (ZMod (p.1 ^ n.factorization p.1)) x.val)
      map_zero' := funext fun _ ↦ ZModCircleBrace.ext (by simp)
      map_add' := fun x y ↦ funext fun p ↦ ZModCircleBrace.ext <| by
        change ZMod.castHom (Nat.ordProj_dvd n p.1) (ZMod (p.1 ^ n.factorization p.1))
            (x.val + y.val) =
          ZMod.castHom (Nat.ordProj_dvd n p.1) (ZMod (p.1 ^ n.factorization p.1)) x.val +
            ZMod.castHom (Nat.ordProj_dvd n p.1) (ZMod (p.1 ^ n.factorization p.1)) y.val
        exact map_add _ _ _
      map_one' := funext fun _ ↦ ZModCircleBrace.ext (by simp)
      map_mul' := fun x y ↦ funext fun p ↦ ZModCircleBrace.ext <| by
        change ZMod.castHom (Nat.ordProj_dvd n p.1) (ZMod (p.1 ^ n.factorization p.1))
            (x.val + y.val + (w : ZMod n) * x.val * y.val) =
          ZMod.castHom (Nat.ordProj_dvd n p.1) (ZMod (p.1 ^ n.factorization p.1)) x.val +
            ZMod.castHom (Nat.ordProj_dvd n p.1) (ZMod (p.1 ^ n.factorization p.1)) y.val +
            (w : ZMod (p.1 ^ n.factorization p.1)) *
              ZMod.castHom (Nat.ordProj_dvd n p.1) (ZMod (p.1 ^ n.factorization p.1)) x.val *
              ZMod.castHom (Nat.ordProj_dvd n p.1) (ZMod (p.1 ^ n.factorization p.1)) y.val
        simp only [map_add, map_mul, map_natCast] }
  have hinj : Function.Injective toPiHom := by
    rw [injective_iff_map_eq_zero]
    intro z hz
    have hdvd_each : ∀ p ∈ n.primeFactors, p ^ n.factorization p ∣ z.val.val := by
      intro p hp
      have hcast0 :
          ZMod.castHom (Nat.ordProj_dvd n p) (ZMod (p ^ n.factorization p)) z.val = 0 :=
        congrArg ZModCircleBrace.val (congrFun hz ⟨p, hp⟩)
      rw [← ZMod.natCast_zmod_val z.val, map_natCast, ZMod.natCast_eq_zero_iff] at hcast0
      exact hcast0
    have hn_dvd : n ∣ z.val.val := by
      by_cases hz0 : z.val.val = 0
      · simp [hz0]
      · rw [← Nat.factorization_le_iff_dvd (NeZero.ne n) hz0]
        intro p
        by_cases hp : p ∈ n.primeFactors
        · exact (Nat.factorization_le_iff_dvd
            (pow_ne_zero _ (Nat.prime_of_mem_primeFactors hp).ne_zero) hz0).mpr
            (hdvd_each p hp) p |>.trans' (by
              rw [(Nat.prime_of_mem_primeFactors hp).factorization_pow, Finsupp.single_eq_same])
        · rw [Finsupp.notMem_support_iff.mp hp]
          exact Nat.zero_le _
    apply ZModCircleBrace.ext
    rw [← ZMod.natCast_zmod_val z.val, ZModCircleBrace.val_zero]
    exact (ZMod.natCast_eq_zero_iff z.val.val n).mpr hn_dvd
  have _ : ∀ p : n.primeFactors, NeZero (p.1 ^ n.factorization p.1) := fun p ↦
    ⟨pow_ne_zero _ (Nat.prime_of_mem_primeFactors p.2).ne_zero⟩
  have hbij : Function.Bijective toPiHom := by
    refine (Fintype.bijective_iff_injective_and_card toPiHom).mpr ⟨hinj, ?_⟩
    rw [ZModCircleBrace.card_zmodCircleBrace, Fintype.card_pi]
    have hcard_p : ∀ p : n.primeFactors,
        Fintype.card (ZModCircleBrace (p.1 ^ n.factorization p.1)
          (w : ZMod (p.1 ^ n.factorization p.1)) (hw_p p)) =
          p.1 ^ n.factorization p.1 := fun _ ↦ ZModCircleBrace.card_zmodCircleBrace
    simp_rw [hcard_p]
    have hprod_eq : (∏ p : n.primeFactors, p.1 ^ n.factorization p.1) = n := by
      rw [Finset.univ_eq_attach]
      rw [Finset.prod_attach n.primeFactors (fun p ↦ p ^ n.factorization p)]
      exact (Nat.prod_primeFactors_pow_factorization (NeZero.ne n)).symm
    exact hprod_eq.symm
  exact SkewLeftBraceEquiv.ofBijective toPiHom hbij

@[simp, grind =]
theorem zmodCircleBracePiEquiv_apply_val (n : ℕ) [NeZero n] {w : ℕ}
    (hw : ∀ x : ZMod n, IsUnit (1 + (w : ZMod n) * x))
    (hw_p : ∀ p : n.primeFactors,
      ∀ x : ZMod (p.1 ^ n.factorization p.1),
        IsUnit (1 + (w : ZMod (p.1 ^ n.factorization p.1)) * x))
    (x : ZModCircleBrace n (w : ZMod n) hw) (p : n.primeFactors) :
    (zmodCircleBracePiEquiv n hw hw_p x p).val =
      ZMod.castHom (Nat.ordProj_dvd n p.1) (ZMod (p.1 ^ n.factorization p.1)) x.val := rfl

end AdmissibleDivisorsAndCRT

/-! ### 2. General Bicyclic Classification via Admissible Divisors -/

section BicyclicClassification

private lemma isBicyclicBrace_prime_pow_of_bounds {p e w : ℕ} (hp : p.Prime) (he : 1 ≤ e)
    (hw_pos : 0 < w)
    (hodd_b : Odd p → 1 ≤ padicValNat p w)
    (htwo_1 : p = 2 → e = 1 → padicValNat 2 w = 1)
    (htwo_2 : p = 2 → 2 ≤ e → 2 ≤ padicValNat 2 w)
    (hw : ∀ x : ZMod (p ^ e), IsUnit (1 + (w : ZMod (p ^ e)) * x)) :
    IsBicyclicBrace (ZModCircleBrace (p ^ e) (w : ZMod (p ^ e)) hw) := by
  rcases hp.eq_two_or_odd' with rfl | hodd
  · obtain rfl | he2 : e = 1 ∨ 2 ≤ e := by omega
    · exact isBicyclicBrace_zmodCircleBrace_two hw_pos (htwo_1 rfl rfl) hw
    · exact isBicyclicBrace_zmodCircleBrace_two_pow he2 hw_pos (htwo_2 rfl he2) hw
  · exact isBicyclicBrace_zmodCircleBrace_odd_prime_pow hp hodd (hodd_b hodd) hw

/-- For $n \ne 0$ and any admissible divisor $w$ of $n$, the circle brace
$(\mathbb{Z}/n\mathbb{Z}, +, \circ_w)$ is bicyclic. -/
theorem isBicyclicBrace_zmodCircleBrace_of_isAdmissibleDivisor {n w : ℕ} [NeZero n]
    (hadm : IsAdmissibleDivisor n w)
    (hw : ∀ x : ZMod n, IsUnit (1 + (w : ZMod n) * x) :=
      isUnit_one_add_mul_of_isAdmissibleDivisor hadm) :
    IsBicyclicBrace (ZModCircleBrace n (w : ZMod n) hw) := by
  refine (isBicyclicBrace_iff_of_skewLeftBraceEquiv (zmodCircleBracePiEquiv n hw)).mpr ?_
  have hcop : Pairwise fun p r : n.primeFactors ↦
      Nat.Coprime
        (Nat.card (ZModCircleBrace (p.1 ^ n.factorization p.1)
          (w : ZMod (p.1 ^ n.factorization p.1))
          (isUnit_one_add_mul_of_dvd (Nat.ordProj_dvd n p.1) hw)))
        (Nat.card (ZModCircleBrace (r.1 ^ n.factorization r.1)
          (w : ZMod (r.1 ^ n.factorization r.1))
          (isUnit_one_add_mul_of_dvd (Nat.ordProj_dvd n r.1) hw))) := by
    intro p r hne
    rw [ZModCircleBrace.natCard_zmodCircleBrace, ZModCircleBrace.natCard_zmodCircleBrace]
    exact ((Nat.coprime_primes (Nat.prime_of_mem_primeFactors p.2)
      (Nat.prime_of_mem_primeFactors r.2)).mpr (Subtype.coe_ne_coe.mpr hne)).pow _ _
  refine (isBicyclicBrace_pi_iff_of_pairwise_coprime hcop).mpr fun p ↦ ?_
  have hp : p.1.Prime := Nat.prime_of_mem_primeFactors p.2
  have he : 1 ≤ n.factorization p.1 :=
    Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp p.2)
  exact isBicyclicBrace_prime_pow_of_bounds hp he hadm.1
    (fun _ ↦ (padicValNat_bounds_of_isAdmissibleDivisor hadm p.2).1)
    (fun h2 he1 ↦ padicValNat_two_eq_one_of_isAdmissibleDivisor hadm (h2 ▸ p.2) (h2 ▸ he1))
    (fun h2 he2 ↦ (padicValNat_two_bounds_of_isAdmissibleDivisor hadm (h2 ▸ he2)).1)
    _

/-- Coordinate projection of a skew left brace isomorphism between finite indexed products whose
factors have pairwise coprime orders. -/
noncomputable def skewLeftBraceEquivPiComponent {ι : Type*} {A₁ A₂ : ι → Type*}
    [∀ i, SkewLeftBrace (A₁ i)] [∀ i, SkewLeftBrace (A₂ i)]
    [∀ i, Finite (A₁ i)] [∀ i, Finite (A₂ i)]
    (hcard : ∀ i, Nat.card (A₁ i) = Nat.card (A₂ i))
    (hcop : Pairwise fun i j ↦ Nat.Coprime (Nat.card (A₁ i)) (Nat.card (A₁ j)))
    (Φ : SkewLeftBraceEquiv (∀ i, A₁ i) (∀ i, A₂ i)) (p : ι) :
    SkewLeftBraceEquiv (A₁ p) (A₂ p) := by
  classical
  have : Fintype (A₁ p) := Fintype.ofFinite (A₁ p)
  have : Fintype (A₂ p) := Fintype.ofFinite (A₂ p)
  let singleHom : SkewLeftBraceHom (A₁ p) (∀ i, A₁ i) :=
    { toFun := Pi.single p
      map_zero' := Pi.single_zero p
      map_add' := Pi.single_add p
      map_one' := funext fun j ↦ by
        by_cases hj : j = p <;> simp [hj, SkewLeftBrace.one_eq_zero]
      map_mul' := fun x y ↦ funext fun j ↦ by
        by_cases hj : j = p
        · subst hj; simp
        · simp [hj] }
  let compHom : ∀ r : ι, SkewLeftBraceHom (A₁ p) (A₂ r) := fun r ↦
    (SkewLeftBraceHom.proj A₂ r).comp (Φ.toSkewLeftBraceHom.comp singleHom)
  have hvanish : ∀ r : ι, p ≠ r → ∀ x : A₁ p, compHom r x = 0 := by
    intro r hne x
    have : Fintype (A₂ r) := Fintype.ofFinite (A₂ r)
    set y : A₂ r := compHom r x
    have hy1 : y ^ Nat.card (A₁ p) = 1 := by
      have hx1 : x ^ Nat.card (A₁ p) = 1 := by
        rw [Nat.card_eq_fintype_card]; exact pow_card_eq_one
      change compHom r x ^ Nat.card (A₁ p) = 1
      rw [← map_pow, hx1, map_one]
    have hy2 : y ^ Nat.card (A₂ r) = 1 := by
      rw [Nat.card_eq_fintype_card]; exact pow_card_eq_one
    have hd1 : orderOf y ∣ Nat.card (A₁ p) := orderOf_dvd_iff_pow_eq_one.mpr hy1
    have hd2 : orderOf y ∣ Nat.card (A₁ r) :=
      hcard r ▸ orderOf_dvd_iff_pow_eq_one.mpr hy2
    have hord1 : orderOf y = 1 :=
      Nat.dvd_one.mp ((hcop hne).gcd_eq_one ▸ Nat.dvd_gcd hd1 hd2)
    exact (orderOf_eq_one_iff.mp hord1).trans SkewLeftBrace.one_eq_zero
  have hinj : Function.Injective (compHom p) := by
    intro x₁ x₂ hx
    have hΦ_eq : Φ (Pi.single p x₁) = Φ (Pi.single p x₂) := by
      ext r
      rcases eq_or_ne p r with rfl | hne
      · exact hx
      · exact (hvanish r hne x₁).trans (hvanish r hne x₂).symm
    exact Pi.single_injective (M := A₁) p (Φ.injective hΦ_eq)
  have hbij : Function.Bijective (compHom p) :=
    (Fintype.bijective_iff_injective_and_card (compHom p)).mpr
      ⟨hinj, by rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, hcard p]⟩
  exact SkewLeftBraceEquiv.ofBijective (compHom p) hbij

private lemma padicValNat_eq_of_prime_pow_equiv {p e w₁ w₂ : ℕ} (hp : p.Prime) (he : 1 ≤ e)
    (hw₁_pos : 0 < w₁) (hw₂_pos : 0 < w₂)
    (hub₁ : padicValNat p w₁ ≤ e) (hub₂ : padicValNat p w₂ ≤ e)
    (hodd₁ : Odd p → 1 ≤ padicValNat p w₁) (hodd₂ : Odd p → 1 ≤ padicValNat p w₂)
    (htwo1_₁ : p = 2 → e = 1 → padicValNat 2 w₁ = 1)
    (htwo1_₂ : p = 2 → e = 1 → padicValNat 2 w₂ = 1)
    (htwo2_₁ : p = 2 → 2 ≤ e → 2 ≤ padicValNat 2 w₁)
    (htwo2_₂ : p = 2 → 2 ≤ e → 2 ≤ padicValNat 2 w₂)
    {u₁ : ∀ x : ZMod (p ^ e), IsUnit (1 + (w₁ : ZMod (p ^ e)) * x)}
    {u₂ : ∀ x : ZMod (p ^ e), IsUnit (1 + (w₂ : ZMod (p ^ e)) * x)}
    (e_iso : SkewLeftBraceEquiv
      (ZModCircleBrace (p ^ e) (w₁ : ZMod (p ^ e)) u₁)
      (ZModCircleBrace (p ^ e) (w₂ : ZMod (p ^ e)) u₂)) :
    padicValNat p w₁ = padicValNat p w₂ := by
  let lb_iso := LeftBrace.leftBraceEquivOfSkewLeftBraceEquiv e_iso
  rcases hp.eq_two_or_odd' with rfl | hodd
  · obtain rfl | he2 : e = 1 ∨ 2 ≤ e := by omega
    · exact (htwo1_₁ rfl rfl).trans (htwo1_₂ rfl rfl).symm
    · exact (nonempty_leftBraceEquiv_zmodCircleBrace_two_pow_iff he2 hw₁_pos
        (htwo2_₁ rfl he2) hub₁ hw₂_pos (htwo2_₂ rfl he2) hub₂ u₁ u₂).mp ⟨lb_iso⟩
  · exact (nonempty_leftBraceEquiv_zmodCircleBrace_odd_prime_pow_iff hp hodd hw₁_pos
      (hodd₁ hodd) hub₁ hw₂_pos (hodd₂ hodd) hub₂ u₁ u₂).mp ⟨lb_iso⟩

/-- For $n \ne 0$ and admissible divisors $w_1, w_2$ of $n$, the circle braces
$(\mathbb{Z}/n\mathbb{Z}, +, \circ_{w_1})$ and $(\mathbb{Z}/n\mathbb{Z}, +, \circ_{w_2})$ are
isomorphic as skew left braces if and only if $w_1 = w_2$. -/
theorem nonempty_skewLeftBraceEquiv_zmodCircleBrace_admissible_iff {n w₁ w₂ : ℕ} [NeZero n]
    (h₁ : IsAdmissibleDivisor n w₁) (h₂ : IsAdmissibleDivisor n w₂)
    (hw₁ : ∀ x : ZMod n, IsUnit (1 + (w₁ : ZMod n) * x) :=
      isUnit_one_add_mul_of_isAdmissibleDivisor h₁)
    (hw₂ : ∀ x : ZMod n, IsUnit (1 + (w₂ : ZMod n) * x) :=
      isUnit_one_add_mul_of_isAdmissibleDivisor h₂) :
    Nonempty (SkewLeftBraceEquiv
      (ZModCircleBrace n (w₁ : ZMod n) hw₁)
      (ZModCircleBrace n (w₂ : ZMod n) hw₂)) ↔ w₁ = w₂ := by
  refine ⟨fun ⟨Φ⟩ ↦ ?_, fun h ↦ ?_⟩
  · let hw₁_p : ∀ p : n.primeFactors,
        ∀ x : ZMod (p.1 ^ n.factorization p.1),
          IsUnit (1 + (w₁ : ZMod (p.1 ^ n.factorization p.1)) * x) :=
      fun p ↦ isUnit_one_add_mul_of_dvd (Nat.ordProj_dvd n p.1) hw₁
    let hw₂_p : ∀ p : n.primeFactors,
        ∀ x : ZMod (p.1 ^ n.factorization p.1),
          IsUnit (1 + (w₂ : ZMod (p.1 ^ n.factorization p.1)) * x) :=
      fun p ↦ isUnit_one_add_mul_of_dvd (Nat.ordProj_dvd n p.1) hw₂
    let Ψ := (zmodCircleBracePiEquiv n hw₁ hw₁_p).symm.trans
      (Φ.trans (zmodCircleBracePiEquiv n hw₂ hw₂_p))
    have _ : ∀ p : n.primeFactors,
        Finite (ZModCircleBrace (p.1 ^ n.factorization p.1)
          (w₁ : ZMod (p.1 ^ n.factorization p.1)) (hw₁_p p)) := fun p ↦
      let _ : NeZero (p.1 ^ n.factorization p.1) :=
        ⟨pow_ne_zero _ (Nat.prime_of_mem_primeFactors p.2).ne_zero⟩
      inferInstance
    have _ : ∀ p : n.primeFactors,
        Finite (ZModCircleBrace (p.1 ^ n.factorization p.1)
          (w₂ : ZMod (p.1 ^ n.factorization p.1)) (hw₂_p p)) := fun p ↦
      let _ : NeZero (p.1 ^ n.factorization p.1) :=
        ⟨pow_ne_zero _ (Nat.prime_of_mem_primeFactors p.2).ne_zero⟩
      inferInstance
    have hcard : ∀ p : n.primeFactors,
        Nat.card (ZModCircleBrace (p.1 ^ n.factorization p.1)
          (w₁ : ZMod (p.1 ^ n.factorization p.1)) (hw₁_p p)) =
        Nat.card (ZModCircleBrace (p.1 ^ n.factorization p.1)
          (w₂ : ZMod (p.1 ^ n.factorization p.1)) (hw₂_p p)) := fun p ↦ by
      rw [ZModCircleBrace.natCard_zmodCircleBrace (hw := hw₁_p p),
        ZModCircleBrace.natCard_zmodCircleBrace (hw := hw₂_p p)]
    have hcop : Pairwise fun p r : n.primeFactors ↦
        Nat.Coprime
          (Nat.card (ZModCircleBrace (p.1 ^ n.factorization p.1)
            (w₁ : ZMod (p.1 ^ n.factorization p.1)) (hw₁_p p)))
          (Nat.card (ZModCircleBrace (r.1 ^ n.factorization r.1)
            (w₁ : ZMod (r.1 ^ n.factorization r.1)) (hw₁_p r))) := by
      intro p r hne
      rw [ZModCircleBrace.natCard_zmodCircleBrace (hw := hw₁_p p),
        ZModCircleBrace.natCard_zmodCircleBrace (hw := hw₁_p r)]
      exact ((Nat.coprime_primes (Nat.prime_of_mem_primeFactors p.2)
        (Nat.prime_of_mem_primeFactors r.2)).mpr (Subtype.coe_ne_coe.mpr hne)).pow _ _
    apply Nat.factorization_inj h₁.1.ne' h₂.1.ne'
    ext p
    by_cases hp_mem : p ∈ n.primeFactors
    · have hp : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
      have he : 1 ≤ n.factorization p := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hp_mem)
      rw [Nat.factorization_def w₁ hp, Nat.factorization_def w₂ hp,
        ← Nat.padicValNat_def, ← Nat.padicValNat_def]
      exact padicValNat_eq_of_prime_pow_equiv hp he h₁.1 h₂.1
        (padicValNat_le_factorization_of_isAdmissibleDivisor h₁ hp)
        (padicValNat_le_factorization_of_isAdmissibleDivisor h₂ hp)
        (fun _ ↦ (padicValNat_bounds_of_isAdmissibleDivisor h₁ hp_mem).1)
        (fun _ ↦ (padicValNat_bounds_of_isAdmissibleDivisor h₂ hp_mem).1)
        (fun h2 he1 ↦ padicValNat_two_eq_one_of_isAdmissibleDivisor h₁ (h2 ▸ hp_mem) (h2 ▸ he1))
        (fun h2 he1 ↦ padicValNat_two_eq_one_of_isAdmissibleDivisor h₂ (h2 ▸ hp_mem) (h2 ▸ he1))
        (fun h2 he2 ↦ (padicValNat_two_bounds_of_isAdmissibleDivisor h₁ (h2 ▸ he2)).1)
        (fun h2 he2 ↦ (padicValNat_two_bounds_of_isAdmissibleDivisor h₂ (h2 ▸ he2)).1)
        (skewLeftBraceEquivPiComponent hcard hcop Ψ ⟨p, hp_mem⟩)
    · rw [factorization_eq_zero_of_notMem_primeFactors_of_isAdmissibleDivisor h₁ hp_mem,
        factorization_eq_zero_of_notMem_primeFactors_of_isAdmissibleDivisor h₂ hp_mem]
  · subst h
    exact ⟨SkewLeftBraceEquiv.refl _⟩

private def skewLeftBraceEquivPiCongrRight {ι : Type*} {A C : ι → Type*}
    [∀ i, SkewLeftBrace (A i)] [∀ i, SkewLeftBrace (C i)]
    (f : ∀ i, SkewLeftBraceEquiv (A i) (C i)) :
    SkewLeftBraceEquiv (∀ i, A i) (∀ i, C i) where
  toFun x i := f i (x i)
  invFun y i := (f i).symm (y i)
  left_inv x := funext fun i ↦ (f i).symm_apply_apply (x i)
  right_inv y := funext fun i ↦ (f i).apply_symm_apply (y i)
  map_add' x y := funext fun i ↦ (f i).map_add (x i) (y i)
  map_mul' x y := funext fun i ↦ (f i).map_mul (x i) (y i)

private lemma exists_prime_pow_exp_of_isBicyclicBrace {p e : ℕ} (hp : p.Prime) (he : 1 ≤ e)
    (P : Type*) [SkewLeftBrace P] [IsBicyclicBrace P] (hcard : Nat.card P = p ^ e) :
    ∃ a : ℕ, 1 ≤ a ∧ a ≤ e ∧ (p = 2 → 2 ≤ e → 2 ≤ a) ∧
      ∀ (w : ℕ), 0 < w → padicValNat p w = a →
        ∀ (uw : ∀ x : ZMod (p ^ e), IsUnit (1 + (w : ZMod (p ^ e)) * x)),
          Nonempty (SkewLeftBraceEquiv P (ZModCircleBrace (p ^ e) (w : ZMod (p ^ e)) uw)) := by
  rcases hp.eq_two_or_odd' with rfl | hodd
  · obtain rfl | he2 : e = 1 ∨ 2 ≤ e := by omega
    · refine ⟨1, le_rfl, le_rfl, fun _ h2 ↦ by omega, fun w hw_pos hvw uw ↦ ?_⟩
      let _ : IsBicyclicBrace (ZModCircleBrace 2 (w : ZMod 2) uw) :=
        isBicyclicBrace_zmodCircleBrace_two hw_pos hvw uw
      have hcls : bicyclicIsoClassOfCard P hcard =
          bicyclicIsoClassOfCard (ZModCircleBrace 2 (w : ZMod 2) uw)
            ZModCircleBrace.natCard_zmodCircleBrace :=
        subsingleton_bicyclicBraceIsoClass_two.elim _ _
      exact (bicyclicIsoClassOfCard_eq_iff hcard ZModCircleBrace.natCard_zmodCircleBrace).mp hcls
    · set eqv := finEquivBicyclicBraceIsoClassTwoPowCircle he2
      set k : Fin (e - 1) := eqv.symm (bicyclicIsoClassOfCard P hcard)
      refine ⟨k.1 + 2, by omega, by omega, fun _ _ ↦ by omega, fun w hw_pos hvw uw ↦ ?_⟩
      have happ := eqv.apply_symm_apply (bicyclicIsoClassOfCard P hcard)
      rw [finEquivBicyclicBraceIsoClassTwoPowCircle_apply] at happ
      have hv_pow : padicValNat 2 (2 ^ (k.1 + 2)) = k.1 + 2 := by
        have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
        rw [Nat.padicValNat_def, Nat.multiplicity_prime_pow]
      have hv_lb : 2 ≤ padicValNat 2 (2 ^ (k.1 + 2)) := by omega
      let u_pow := isUnit_one_add_mul_two_pow (e := e) (Nat.pow_pos (by decide))
        (le_trans (by decide) hv_lb)
      let _ : IsBicyclicBrace (ZModCircleBrace (2 ^ e) ((2 ^ (k.1 + 2) : ℕ) : ZMod (2 ^ e))
          u_pow) :=
        isBicyclicBrace_zmodCircleBrace_two_pow he2 (Nat.pow_pos (by decide)) hv_lb u_pow
      obtain ⟨e₁⟩ := (bicyclicIsoClassOfCard_eq_iff
        ZModCircleBrace.natCard_zmodCircleBrace hcard).mp happ
      obtain ⟨e₂⟩ := (nonempty_leftBraceEquiv_zmodCircleBrace_two_pow_iff he2
        (Nat.pow_pos (by decide)) hv_lb (by omega) hw_pos (by omega) (by omega) u_pow uw).mpr
        (hv_pow.trans hvw.symm)
      exact ⟨e₁.symm.trans (LeftBrace.skewLeftBraceEquivOfLeftBraceEquiv e₂)⟩
  · obtain ⟨k, hk, -⟩ :=
      existsUnique_skewLeftBraceEquiv_zmodCircleBrace_odd_prime_pow hp hodd he P hcard
    refine ⟨k.1 + 1, by omega, by omega, fun h2 _ ↦ absurd (h2 ▸ hodd) (by decide),
      fun w hw_pos hvw uw ↦ ?_⟩
    have hv_pow : padicValNat p (p ^ (k.1 + 1)) = k.1 + 1 := by
      have : Fact p.Prime := ⟨hp⟩
      rw [Nat.padicValNat_def, multiplicity_base_pow hp.one_lt]
    have hv_lb : 1 ≤ padicValNat p (p ^ (k.1 + 1)) := by omega
    obtain ⟨e₁⟩ := hk
    obtain ⟨e₂⟩ := (nonempty_leftBraceEquiv_zmodCircleBrace_odd_prime_pow_iff hp hodd
      (pow_pos hp.pos _) hv_lb (by omega) hw_pos (by omega) (by omega)
      (isUnit_one_add_mul_odd_prime_pow hp hv_lb) uw).mpr (hv_pow.trans hvw.symm)
    exact ⟨e₁.trans (LeftBrace.skewLeftBraceEquivOfLeftBraceEquiv e₂)⟩

private lemma factorization_prod_primeFactors_attach {s : Finset ℕ}
    (hs : ∀ p ∈ s, p.Prime) (a : s → ℕ) (q : ℕ) :
    (∏ p : s, p.1 ^ a p).factorization q = if hq : q ∈ s then a ⟨q, hq⟩ else 0 := by
  classical
  have hne_s : ∀ p ∈ s.attach, p.1 ^ a p ≠ 0 :=
    fun p _ ↦ pow_ne_zero _ (hs p.1 p.2).ne_zero
  change (s.attach.prod fun p : s ↦ p.1 ^ a p).factorization q = _
  rw [Nat.factorization_prod hne_s]
  have hsum : ∀ (t : Finset s) (f : s → ℕ →₀ ℕ), (∑ x ∈ t, f x) q = ∑ x ∈ t, f x q := by
    intro t f
    induction t using Finset.induction with
    | empty => simp
    | insert x t hx ih => rw [Finset.sum_insert hx, Finset.sum_insert hx, Finsupp.add_apply, ih]
  rw [hsum]
  by_cases hq : q ∈ s
  · rw [Finset.sum_eq_single ⟨q, hq⟩]
    · rw [(hs q hq).factorization_pow, Finsupp.single_eq_same]; simp [hq]
    · intro p _ hpq
      rw [(hs p.1 p.2).factorization_pow, Finsupp.single_eq_of_ne]
      exact fun h ↦ hpq (Subtype.ext h.symm)
    · intro hmem
      exact False.elim (hmem (Finset.mem_attach s ⟨q, hq⟩))
  · simp only [hq, ↓reduceDIte]
    refine Finset.sum_eq_zero fun p _ ↦ ?_
    rw [(hs p.1 p.2).factorization_pow, Finsupp.single_eq_of_ne]
    exact fun h ↦ hq (h ▸ p.2)

/-- Every bicyclic skew left brace $B$ of finite cardinality $n \ne 0$ is isomorphic as a skew left
brace to $(\mathbb{Z}/n\mathbb{Z}, +, \circ_w)$ for some admissible divisor $w$ of $n$. -/
theorem exists_admissibleDivisor_skewLeftBraceEquiv {n : ℕ} [NeZero n]
    (B : Type*) [SkewLeftBrace B] [IsBicyclicBrace B] (hcard : Nat.card B = n) :
    ∃ (w : ℕ) (hadm : IsAdmissibleDivisor n w),
      Nonempty (SkewLeftBraceEquiv B
        (ZModCircleBrace n (w : ZMod n) (isUnit_one_add_mul_of_isAdmissibleDivisor hadm))) := by
  subst hcard
  have : Finite B := Nat.finite_of_card_ne_zero (NeZero.ne (Nat.card B))
  let m := Nat.card B
  have hex_p : ∀ p : m.primeFactors,
      ∃ a : ℕ, 1 ≤ a ∧ a ≤ m.factorization p.1 ∧
        (p.1 = 2 → 2 ≤ m.factorization p.1 → 2 ≤ a) ∧
        ∀ (w : ℕ), 0 < w → padicValNat p.1 w = a →
          ∀ (uw : ∀ x : ZMod (p.1 ^ m.factorization p.1),
            IsUnit (1 + (w : ZMod (p.1 ^ m.factorization p.1)) * x)),
            Nonempty (SkewLeftBraceEquiv (sylowAddIdeal p.1 B)
              (ZModCircleBrace (p.1 ^ m.factorization p.1)
                (w : ZMod (p.1 ^ m.factorization p.1)) uw)) := by
    intro p
    have hp : p.1.Prime := Nat.prime_of_mem_primeFactors p.2
    have : Fact p.1.Prime := ⟨hp⟩
    have he : 1 ≤ m.factorization p.1 := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp p.2)
    exact exists_prime_pow_exp_of_isBicyclicBrace hp he (sylowAddIdeal p.1 B)
      (natCard_sylowAddIdeal B)
  choose a ha_lb ha_ub ha_two ha_iso using hex_p
  set w : ℕ := ∏ p : m.primeFactors, p.1 ^ a p
  have hw_pos : 0 < w :=
    Finset.prod_pos fun p _ ↦ pow_pos (Nat.prime_of_mem_primeFactors p.2).pos _
  have hfact_w : ∀ q : ℕ,
      w.factorization q = if hq : q ∈ m.primeFactors then a ⟨q, hq⟩ else 0 :=
    factorization_prod_primeFactors_attach (fun _ hp ↦ Nat.prime_of_mem_primeFactors hp) a
  have hadm : IsAdmissibleDivisor m w := by
    refine ⟨hw_pos, ?_, ?_, ?_⟩
    · rw [← Nat.factorization_le_iff_dvd hw_pos.ne' (NeZero.ne m)]
      intro q
      rw [hfact_w q]
      split_ifs with hq
      · exact ha_ub ⟨q, hq⟩
      · exact Nat.zero_le _
    · intro q hq hqm
      have hq_mem : q ∈ m.primeFactors := Nat.mem_primeFactors.mpr ⟨hq, hqm, NeZero.ne m⟩
      have h1 : 1 ≤ w.factorization q := by
        rw [hfact_w q]; simp [hq_mem, ha_lb ⟨q, hq_mem⟩]
      exact hq.dvd_iff_one_le_factorization hw_pos.ne' |>.mpr h1
    · intro h4m
      have h2m : 2 ∣ m := dvd_trans (by decide : 2 ∣ 4) h4m
      have h2_mem : 2 ∈ m.primeFactors :=
        Nat.mem_primeFactors.mpr ⟨Nat.prime_two, h2m, NeZero.ne m⟩
      have h2_ge : 2 ≤ m.factorization 2 := by
        have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
        rw [Nat.factorization_def m Nat.prime_two]
        exact (multiplicity_dvd_iff_le (NeZero.ne m)).mp h4m
      have hw2_ge : 2 ≤ w.factorization 2 := by
        rw [hfact_w 2]; simp [h2_mem, ha_two ⟨2, h2_mem⟩ rfl h2_ge]
      exact (pow_dvd_pow 2 hw2_ge).trans (Nat.ordProj_dvd w 2)
  refine ⟨w, hadm, ?_⟩
  let uw := isUnit_one_add_mul_of_isAdmissibleDivisor hadm
  have hcomp_iso : ∀ p : m.primeFactors,
      Nonempty (SkewLeftBraceEquiv (sylowAddIdeal p.1 B)
        (ZModCircleBrace (p.1 ^ m.factorization p.1)
          (w : ZMod (p.1 ^ m.factorization p.1))
          (isUnit_one_add_mul_of_dvd (Nat.ordProj_dvd m p.1) uw))) := by
    intro p
    have hp : p.1.Prime := Nat.prime_of_mem_primeFactors p.2
    have hvw : padicValNat p.1 w = a p := by
      rw [Nat.padicValNat_def, ← Nat.factorization_def w hp, hfact_w p.1]
      simp [p.2]
    exact ha_iso p w hw_pos hvw _
  exact ⟨(sylowDecompositionEquiv B).trans
    ((skewLeftBraceEquivPiCongrRight fun p ↦ Classical.choice (hcomp_iso p)).trans
      (zmodCircleBracePiEquiv m uw).symm)⟩

/-- **Classification of Finite Bicyclic Braces by Admissible Divisors**: for every $n \ne 0$,
admissible divisors $w$ of $n$ correspond bijectively to isomorphism classes of bicyclic braces of
order $n$ via $w \mapsto [(\mathbb{Z}/n\mathbb{Z}, +, \circ_w)]$. -/
noncomputable def admissibleDivisorEquivBicyclicBraceIsoClass (n : ℕ) [NeZero n] :
    { w : ℕ // IsAdmissibleDivisor n w } ≃ BicyclicBraceIsoClass n :=
  let toIsoClass : { w : ℕ // IsAdmissibleDivisor n w } → BicyclicBraceIsoClass n := fun w ↦
    let _ : IsBicyclicBrace
        (ZModCircleBrace n (w.1 : ZMod n) (isUnit_one_add_mul_of_isAdmissibleDivisor w.2)) :=
      isBicyclicBrace_zmodCircleBrace_of_isAdmissibleDivisor w.2
    bicyclicIsoClassOfCard
      (ZModCircleBrace n (w.1 : ZMod n) (isUnit_one_add_mul_of_isAdmissibleDivisor w.2))
      ZModCircleBrace.natCard_zmodCircleBrace
  Equiv.ofBijective toIsoClass
    ⟨fun w₁ w₂ h ↦ Subtype.ext <| by
        let _ := isBicyclicBrace_zmodCircleBrace_of_isAdmissibleDivisor w₁.2
        let _ := isBicyclicBrace_zmodCircleBrace_of_isAdmissibleDivisor w₂.2
        obtain ⟨e⟩ := (bicyclicIsoClassOfCard_eq_iff
          ZModCircleBrace.natCard_zmodCircleBrace ZModCircleBrace.natCard_zmodCircleBrace).mp h
        exact (nonempty_skewLeftBraceEquiv_zmodCircleBrace_admissible_iff w₁.2 w₂.2).mp ⟨e⟩,
      fun c ↦ by
        obtain ⟨B, inst, _, hbic, hcard, rfl⟩ := bicyclicIsoClassOfCard_surjective n c
        let _ := inst
        let _ := hbic
        obtain ⟨w, hadm, ⟨e⟩⟩ := exists_admissibleDivisor_skewLeftBraceEquiv B hcard
        refine ⟨⟨w, hadm⟩, ?_⟩
        let _ := isBicyclicBrace_zmodCircleBrace_of_isAdmissibleDivisor hadm
        exact (bicyclicIsoClassOfCard_eq_iff
          ZModCircleBrace.natCard_zmodCircleBrace hcard).mpr ⟨e.symm⟩⟩

@[simp, grind =]
theorem admissibleDivisorEquivBicyclicBraceIsoClass_apply (n : ℕ) [NeZero n]
    (w : { w : ℕ // IsAdmissibleDivisor n w }) :
    admissibleDivisorEquivBicyclicBraceIsoClass n w =
      (let _ : IsBicyclicBrace
          (ZModCircleBrace n (w.1 : ZMod n) (isUnit_one_add_mul_of_isAdmissibleDivisor w.2)) :=
        isBicyclicBrace_zmodCircleBrace_of_isAdmissibleDivisor w.2
       bicyclicIsoClassOfCard
        (ZModCircleBrace n (w.1 : ZMod n) (isUnit_one_add_mul_of_isAdmissibleDivisor w.2))
        ZModCircleBrace.natCard_zmodCircleBrace) := rfl

end BicyclicClassification

/-! ### 3. Triviality and Biskew Criteria for Circle Braces -/

section BiSkewCriterion

/-- A circle brace $(\mathbb{Z}/n\mathbb{Z}, +, \circ_w)$ is trivial ($x \circ_w y = x + y$ for all
$x, y$) if and only if $w = 0$ in $\mathbb{Z}/n\mathbb{Z}$. -/
theorem isTrivial_zmodCircleBrace_iff {n : ℕ} {w : ZMod n}
    (hw : ∀ x : ZMod n, IsUnit (1 + w * x)) :
    SkewLeftBrace.IsTrivial (ZModCircleBrace n w hw) ↔ w = 0 := by
  rw [SkewLeftBrace.isTrivial_iff]
  refine ⟨fun h ↦ ?_, fun hw0 a b ↦ ZModCircleBrace.ext (by simp [circleOp_apply, hw0])⟩
  have h1 := congrArg ZModCircleBrace.val (h (ZModCircleBrace.mk 1) (ZModCircleBrace.mk 1))
  simpa [circleOp_apply] using h1

/-- **Algebraic Biskew Criterion for Circle Braces**: for any $n \in \mathbb{N}$ and any
$w \in \mathbb{Z}/n\mathbb{Z}$ satisfying $\forall x,\; \mathrm{IsUnit}(1 + w x)$, the circle brace
$(\mathbb{Z}/n\mathbb{Z}, +, \circ_w)$ is a biskew brace if and only if $w^2 = 0$ in
$\mathbb{Z}/n\mathbb{Z}$. -/
theorem isBiSkewBrace_zmodCircleBrace_iff_sq_eq_zero {n : ℕ} {w : ZMod n}
    (hw : ∀ x : ZMod n, IsUnit (1 + w * x)) :
    IsBiSkewBrace (ZModCircleBrace n w hw) ↔ w ^ 2 = 0 := by
  constructor
  · intro hbi
    have hspec := IsBiSkewBrace.add_mul
      (ZModCircleBrace.mk 1 : ZModCircleBrace n w hw)
      (ZModCircleBrace.mk (-1))
      (ZModCircleBrace.mk 1)
    have hzero : (ZModCircleBrace.mk 1 : ZModCircleBrace n w hw) + ZModCircleBrace.mk (-1) = 1 :=
      ZModCircleBrace.ext (by simp)
    rw [hzero, one_mul] at hspec
    have hmul := congrArg (ZModCircleBrace.mk 1 * ·) hspec
    rw [mul_inv_cancel_left] at hmul
    have hval := congrArg ZModCircleBrace.val hmul
    simp only [ZModCircleBrace.val_mul, ZModCircleBrace.val_add, circleOp_apply] at hval
    have hring : (1 : ZMod n) + (1 + (-1 + 1 + w * -1 * 1)) +
        w * 1 * (1 + (-1 + 1 + w * -1 * 1)) = (1 + 1) - w ^ 2 := by ring
    rw [hring] at hval
    exact sub_eq_self.mp hval
  · intro hw2
    have hinv_val : ∀ x : ZModCircleBrace n w hw, x⁻¹.val = -x.val + w * x.val ^ 2 := by
      intro x
      have hx_mul : ZModCircleBrace.mk (-x.val + w * x.val ^ 2) * x = 1 := by
        apply ZModCircleBrace.ext
        simp only [ZModCircleBrace.val_mul, ZModCircleBrace.val_one, circleOp_apply]
        calc
          -x.val + w * x.val ^ 2 + x.val + w * (-x.val + w * x.val ^ 2) * x.val
              = w ^ 2 * x.val ^ 3 := by ring
          _ = 0 := by rw [hw2, zero_mul]
      exact congrArg ZModCircleBrace.val (inv_eq_of_mul_eq_one_left hx_mul)
    refine isBiSkewBrace_iff.mpr fun a b c ↦ ZModCircleBrace.ext ?_
    have hstep1 : ((a + b) * a⁻¹).val = b.val - w * a.val * b.val := by
      simp only [ZModCircleBrace.val_mul, ZModCircleBrace.val_add, hinv_val, circleOp_apply]
      calc
        a.val + b.val + (-a.val + w * a.val ^ 2) +
            w * (a.val + b.val) * (-a.val + w * a.val ^ 2)
            = b.val - w * a.val * b.val + w ^ 2 * (a.val ^ 2 * (a.val + b.val)) := by ring
        _ = b.val - w * a.val * b.val := by rw [hw2, zero_mul, add_zero]
    simp only [ZModCircleBrace.val_mul, hstep1, ZModCircleBrace.val_add, circleOp_apply]
    calc
      a.val + (b.val + c.val + w * b.val * c.val)
          = b.val - w * a.val * b.val + (a.val + c.val) +
              w * (b.val - w * a.val * b.val) * (a.val + c.val) +
              w ^ 2 * (a.val * b.val * (a.val + c.val)) := by ring
      _ = b.val - w * a.val * b.val + (a.val + c.val) +
            w * (b.val - w * a.val * b.val) * (a.val + c.val) := by
          rw [hw2, zero_mul, add_zero]

/-- Pointwise left-regular conjugation equation on $\mathbb{Z}/n\mathbb{Z}$: there exists
$j \in \mathbb{Z}/n\mathbb{Z}$ such that $1 + i + w (i - 1) = j \circ_w i$ for all
$i \in \mathbb{Z}/n\mathbb{Z}$ if and only if $w^2 = 0$. -/
theorem exists_circleOp_conj_iff_sq_eq_zero (n : ℕ) (w : ZMod n) :
    (∃ j : ZMod n, ∀ i : ZMod n, 1 + i + w * (i - 1) = circleOp n w j i) ↔ w ^ 2 = 0 := by
  constructor
  · rintro ⟨j, hj⟩
    have hj0 := hj 0
    simp only [circleOp_apply, add_zero, zero_sub, mul_neg, mul_one, mul_zero] at hj0
    have hj_eq : j = 1 - w := by rw [← hj0]; ring
    have hj1 := hj 1
    rw [hj_eq, circleOp_apply] at hj1
    have hring : (1 - w) + 1 + w * (1 - w) * 1 = (1 + 1 + w * (1 - 1)) - w ^ 2 := by ring
    rw [hring] at hj1
    exact sub_eq_self.mp hj1.symm
  · intro hw2
    refine ⟨1 - w, fun i ↦ ?_⟩
    rw [circleOp_apply]
    calc
      1 + i + w * (i - 1) = (1 - w) + i + w * (1 - w) * i + w ^ 2 * i := by ring
      _ = (1 - w) + i + w * (1 - w) * i := by rw [hw2, zero_mul, add_zero]

/-- Left-regular generator conjugation criterion: in `ZModCircleBrace n w hw`, the conjugate
$\lambda_+(1)\, \lambda_\circ(1)\, \lambda_+(1)^{-1}$ belongs to
$\lambda_\circ(\mathbb{Z}/n\mathbb{Z})$ if and only if $w^2 = 0$. -/
theorem exists_mulLeftRegHom_conj_one_iff_sq_eq_zero {n : ℕ} {w : ZMod n}
    (hw : ∀ x : ZMod n, IsUnit (1 + w * x)) :
    (∃ y : ZModCircleBrace n w hw,
      addLeftRegHom (ZModCircleBrace n w hw) (Multiplicative.ofAdd (ZModCircleBrace.mk 1)) *
        mulLeftRegHom (ZModCircleBrace n w hw) (ZModCircleBrace.mk 1) *
        (addLeftRegHom (ZModCircleBrace n w hw)
          (Multiplicative.ofAdd (ZModCircleBrace.mk 1)))⁻¹ =
        mulLeftRegHom (ZModCircleBrace n w hw) y) ↔ w ^ 2 = 0 := by
  rw [← exists_circleOp_conj_iff_sq_eq_zero n w]
  have hinv :
      (addLeftRegHom (ZModCircleBrace n w hw)
        (Multiplicative.ofAdd (ZModCircleBrace.mk 1)))⁻¹ =
        addLeftRegHom (ZModCircleBrace n w hw)
          (Multiplicative.ofAdd (ZModCircleBrace.mk (-1))) := by
    ext x
    change (-ZModCircleBrace.mk 1 + x).val = (ZModCircleBrace.mk (-1) + x).val
    rfl
  constructor
  · rintro ⟨y, hy⟩
    refine ⟨y.val, fun i ↦ ?_⟩
    have hi := congrArg ZModCircleBrace.val (Equiv.Perm.ext_iff.mp hy (ZModCircleBrace.mk i))
    rw [hinv] at hi
    simp only [Equiv.Perm.mul_apply, addLeftRegHom_apply, mulLeftRegHom_apply,
      toAdd_ofAdd, ZModCircleBrace.val_add, ZModCircleBrace.val_mul,
      circleOp_apply] at hi
    rw [circleOp_apply, ← hi]
    ring
  · rintro ⟨j, hj⟩
    refine ⟨ZModCircleBrace.mk j, ?_⟩
    ext x
    rw [hinv]
    simp only [Equiv.Perm.mul_apply, addLeftRegHom_apply, mulLeftRegHom_apply,
      toAdd_ofAdd, ZModCircleBrace.val_add, ZModCircleBrace.val_mul,
      circleOp_apply]
    have hx := hj x.val
    rw [circleOp_apply] at hx
    calc
      (1 : ZMod n) + (1 + (-1 + x.val) + w * 1 * (-1 + x.val))
          = 1 + x.val + w * (x.val - 1) := by ring
      _ = j + x.val + w * j * x.val := hx

/-- For natural numbers $n, w \in \mathbb{N}$ satisfying the circle unit condition modulo $n$, the
circle brace $(\mathbb{Z}/n\mathbb{Z}, +, \circ_w)$ is biskew if and only if $n \mid w^2$. -/
theorem isBiSkewBrace_zmodCircleBrace_iff {n w : ℕ}
    (hw : ∀ x : ZMod n, IsUnit (1 + (w : ZMod n) * x)) :
    IsBiSkewBrace (ZModCircleBrace n (w : ZMod n) hw) ↔ n ∣ w ^ 2 := by
  rw [isBiSkewBrace_zmodCircleBrace_iff_sq_eq_zero, ← Nat.cast_pow, ZMod.natCast_eq_zero_iff]

/-- Specialization of `isBiSkewBrace_zmodCircleBrace_iff` to admissible divisors $w$ of $n \ne 0$:
the bicyclic circle brace $(\mathbb{Z}/n\mathbb{Z}, +, \circ_w)$ is biskew if and only if
$n \mid w^2$. -/
theorem isBiSkewBrace_zmodCircleBrace_of_isAdmissibleDivisor_iff {n w : ℕ} [NeZero n]
    (hadm : IsAdmissibleDivisor n w) :
    IsBiSkewBrace
      (ZModCircleBrace n (w : ZMod n) (isUnit_one_add_mul_of_isAdmissibleDivisor hadm)) ↔
      n ∣ w ^ 2 :=
  isBiSkewBrace_zmodCircleBrace_iff _

end BiSkewCriterion

/-! ### 4. Main Classification of Finite Bicyclic Braces and Bicyclic Biskew Braces -/

section MainTheorem

/-- **Classification of Finite Bicyclic Biskew Braces**: for every $n \ne 0$, isomorphism classes
of bicyclic biskew braces of order $n$ correspond bijectively to admissible divisors $w$ of $n$
satisfying $n \mid w^2$. -/
noncomputable def admissibleBiSkewDivisorEquivBicyclicBiSkewBraceIsoClass (n : ℕ) [NeZero n] :
    { w : ℕ // IsAdmissibleDivisor n w ∧ n ∣ w ^ 2 } ≃ BicyclicBiSkewBraceIsoClass n :=
  let step₁ : { w : ℕ // IsAdmissibleDivisor n w ∧ n ∣ w ^ 2 } ≃
      { u : { w : ℕ // IsAdmissibleDivisor n w } // n ∣ u.1 ^ 2 } :=
    { toFun := fun x ↦ ⟨⟨x.1, x.2.1⟩, x.2.2⟩
      invFun := fun y ↦ ⟨y.1.1, y.1.2, y.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  let step₂ : { u : { w : ℕ // IsAdmissibleDivisor n w } // n ∣ u.1 ^ 2 } ≃
      { bc : BicyclicBraceIsoClass n // isBiSkewIsoClass bc.1 } :=
    Equiv.subtypeEquiv (admissibleDivisorEquivBicyclicBraceIsoClass n) fun u ↦ by
      rw [admissibleDivisorEquivBicyclicBraceIsoClass_apply]
      let _ := isBicyclicBrace_zmodCircleBrace_of_isAdmissibleDivisor u.2
      rw [isBiSkewIsoClass_bicyclicIsoClassOfCard_iff,
        isBiSkewBrace_zmodCircleBrace_of_isAdmissibleDivisor_iff u.2]
  let step₃ : { bc : BicyclicBraceIsoClass n // isBiSkewIsoClass bc.1 } ≃
      BicyclicBiSkewBraceIsoClass n :=
    { toFun := fun x ↦ ⟨x.1.1, x.1.2, x.2⟩
      invFun := fun y ↦ ⟨⟨y.1, y.2.1⟩, y.2.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  step₁.trans (step₂.trans step₃)

@[simp, grind =]
theorem admissibleBiSkewDivisorEquivBicyclicBiSkewBraceIsoClass_apply (n : ℕ) [NeZero n]
    (w : { w : ℕ // IsAdmissibleDivisor n w ∧ n ∣ w ^ 2 }) :
    (admissibleBiSkewDivisorEquivBicyclicBiSkewBraceIsoClass n w).1 =
      (let _ : IsBicyclicBrace
          (ZModCircleBrace n (w.1 : ZMod n) (isUnit_one_add_mul_of_isAdmissibleDivisor w.2.1)) :=
        isBicyclicBrace_zmodCircleBrace_of_isAdmissibleDivisor w.2.1
       (bicyclicIsoClassOfCard
        (ZModCircleBrace n (w.1 : ZMod n) (isUnit_one_add_mul_of_isAdmissibleDivisor w.2.1))
        ZModCircleBrace.natCard_zmodCircleBrace).1) := rfl

/-- Any skew left brace $B$ isomorphic to $(\mathbb{Z}/n\mathbb{Z}, +, \circ_w)$ is biskew if and
only if $n \mid w^2$. -/
theorem isBiSkewBrace_iff_dvd_sq_of_skewLeftBraceEquiv_zmodCircleBrace {n w : ℕ}
    (hw : ∀ x : ZMod n, IsUnit (1 + (w : ZMod n) * x)) {B : Type*} [SkewLeftBrace B]
    (e : SkewLeftBraceEquiv B (ZModCircleBrace n (w : ZMod n) hw)) :
    IsBiSkewBrace B ↔ n ∣ w ^ 2 :=
  (isBiSkewBrace_iff_of_skewLeftBraceEquiv e).trans (isBiSkewBrace_zmodCircleBrace_iff hw)

/-- **Unique Admissible Circle Realization of Finite Bicyclic Braces**: every finite bicyclic skew
left brace $B$ is isomorphic to $(\mathbb{Z}/|B|\mathbb{Z}, +, \circ_w)$ for a unique admissible
divisor $w$ of $|B|$. -/
theorem existsUnique_admissibleDivisor_skewLeftBraceEquiv (B : Type*) [SkewLeftBrace B]
    [Finite B] [IsBicyclicBrace B] :
    let _ : NeZero (Nat.card B) := ⟨Nat.card_pos.ne'⟩
    ∃! w : ℕ, ∃ hadm : IsAdmissibleDivisor (Nat.card B) w,
      Nonempty (SkewLeftBraceEquiv B
        (ZModCircleBrace (Nat.card B) (w : ZMod (Nat.card B))
          (isUnit_one_add_mul_of_isAdmissibleDivisor hadm))) := by
  let _ : NeZero (Nat.card B) := ⟨Nat.card_pos.ne'⟩
  obtain ⟨w, hadm, ⟨e⟩⟩ := exists_admissibleDivisor_skewLeftBraceEquiv B rfl
  refine ⟨w, ⟨hadm, ⟨e⟩⟩, fun w' ⟨hadm', ⟨e'⟩⟩ ↦ ?_⟩
  exact (nonempty_skewLeftBraceEquiv_zmodCircleBrace_admissible_iff hadm' hadm).mp
    ⟨e'.symm.trans e⟩

/-- **Main Classification Theorem for Finite Bicyclic and Bicyclic Biskew Braces**: for any
$n \ne 0$ and any bicyclic skew left brace $B$ of cardinality $n$, there exists a unique admissible
divisor $w$ of $n$ realizing $B \simeq (\mathbb{Z}/n\mathbb{Z}, +, \circ_w)$, and $B$ is biskew if
and only if $n \mid w^2$. -/
theorem existsUnique_admissibleDivisor_of_natCard_eq {n : ℕ} [NeZero n]
    (B : Type*) [SkewLeftBrace B] [IsBicyclicBrace B] (hcard : Nat.card B = n) :
    ∃! w : ℕ, ∃ hadm : IsAdmissibleDivisor n w,
      Nonempty (SkewLeftBraceEquiv B
        (ZModCircleBrace n (w : ZMod n) (isUnit_one_add_mul_of_isAdmissibleDivisor hadm))) ∧
      (IsBiSkewBrace B ↔ n ∣ w ^ 2) := by
  obtain ⟨w, hadm, ⟨e⟩⟩ := exists_admissibleDivisor_skewLeftBraceEquiv B hcard
  refine ⟨w, ⟨hadm, ⟨e⟩,
      isBiSkewBrace_iff_dvd_sq_of_skewLeftBraceEquiv_zmodCircleBrace _ e⟩,
    fun w' ⟨hadm', ⟨e'⟩, _⟩ ↦ ?_⟩
  exact (nonempty_skewLeftBraceEquiv_zmodCircleBrace_admissible_iff hadm' hadm).mp
    ⟨e'.symm.trans e⟩

end MainTheorem

/-! ### 5. Odd Squarefree vs Non-Squarefree Bicyclic Braces -/

section OddSquarefreeFamily

/-- When $n$ is squarefree, the only admissible divisor of $n$ is $n$ itself. -/
theorem isAdmissibleDivisor_iff_eq_of_squarefree {n w : ℕ} (hsq : Squarefree n) :
    IsAdmissibleDivisor n w ↔ w = n := by
  have hn_pos : 0 < n := Nat.pos_of_ne_zero hsq.ne_zero
  refine ⟨fun hadm ↦ ?_, fun h ↦ h.symm ▸ isAdmissibleDivisor_self hn_pos⟩
  have hnw : n ∣ w := by
    rw [← Nat.factorization_le_iff_dvd hn_pos.ne' hadm.1.ne']
    intro p
    by_cases hp : p.Prime
    · by_cases hpn : p ∣ n
      · have hn_le1 : n.factorization p ≤ 1 := hsq.natFactorization_le_one p
        have hw_ge1 : 1 ≤ w.factorization p :=
          (hp.dvd_iff_one_le_factorization hadm.1.ne').mp (hadm.2.2.1 p hp hpn)
        omega
      · rw [Nat.factorization_eq_zero_of_not_dvd hpn]
        exact Nat.zero_le _
    · rw [Nat.factorization_eq_zero_of_not_prime n hp]
      exact Nat.zero_le _
  exact Nat.dvd_antisymm hadm.2.1 hnw

/-- Every squarefree order $n$ admits at most one bicyclic brace isomorphism class. -/
theorem subsingleton_bicyclicBraceIsoClass_of_squarefree {n : ℕ} (hsq : Squarefree n) :
    Subsingleton (BicyclicBraceIsoClass n) := by
  have : NeZero n := ⟨hsq.ne_zero⟩
  refine ⟨fun c₁ c₂ ↦ (admissibleDivisorEquivBicyclicBraceIsoClass n).symm.injective ?_⟩
  apply Subtype.ext
  have h₁ := (isAdmissibleDivisor_iff_eq_of_squarefree hsq).mp
    ((admissibleDivisorEquivBicyclicBraceIsoClass n).symm c₁).2
  have h₂ := (isAdmissibleDivisor_iff_eq_of_squarefree hsq).mp
    ((admissibleDivisorEquivBicyclicBraceIsoClass n).symm c₂).2
  exact h₁.trans h₂.symm

/-- For every squarefree $n$, there is a unique isomorphism class of bicyclic braces of order
$n$. -/
theorem natCard_bicyclicBraceIsoClass_of_squarefree {n : ℕ} (hsq : Squarefree n) :
    Nat.card (BicyclicBraceIsoClass n) = 1 := by
  have : NeZero n := ⟨hsq.ne_zero⟩
  have hsub := subsingleton_bicyclicBraceIsoClass_of_squarefree hsq
  have : Unique (BicyclicBraceIsoClass n) :=
    { default := bicyclicIsoClassOfCard (TrivialLeftBrace (ZMod n))
        (natCard_trivialLeftBrace_zmod n)
      uniq := fun c ↦ hsub.elim c _ }
  exact Nat.card_unique

/-- Every bicyclic skew left brace $B$ of squarefree cardinality is isomorphic to the trivial left
brace on $\mathbb{Z}/|B|\mathbb{Z}$ and has trivial brace operation. -/
theorem nonempty_skewLeftBraceEquiv_trivial_of_squarefree (B : Type*) [SkewLeftBrace B]
    [IsBicyclicBrace B] (hsq : Squarefree (Nat.card B)) :
    Nonempty (SkewLeftBraceEquiv B (TrivialLeftBrace (ZMod (Nat.card B)))) ∧
      SkewLeftBrace.IsTrivial B := by
  have hsub := subsingleton_bicyclicBraceIsoClass_of_squarefree hsq
  have hcls : bicyclicIsoClassOfCard B rfl =
      bicyclicIsoClassOfCard (TrivialLeftBrace (ZMod (Nat.card B)))
        (natCard_trivialLeftBrace_zmod (Nat.card B)) :=
    hsub.elim _ _
  obtain ⟨e⟩ := (bicyclicIsoClassOfCard_eq_iff rfl
    (natCard_trivialLeftBrace_zmod (Nat.card B))).mp hcls
  refine ⟨⟨e⟩, SkewLeftBrace.isTrivial_iff.mpr fun a b ↦ e.injective ?_⟩
  change e (a * b) = e (a + b)
  rw [e.map_mul, e.map_add]
  exact TrivialLeftBrace.ext rfl

/-- Every bicyclic skew left brace of squarefree cardinality is biskew. -/
theorem isBiSkewBrace_of_squarefree (B : Type*) [SkewLeftBrace B] [IsBicyclicBrace B]
    (hsq : Squarefree (Nat.card B)) :
    IsBiSkewBrace B := by
  obtain ⟨⟨e⟩, _⟩ := nonempty_skewLeftBraceEquiv_trivial_of_squarefree B hsq
  exact (isBiSkewBrace_iff_of_skewLeftBraceEquiv e).mpr inferInstance

/-- Every odd non-squarefree natural number $n$ is divisible by $p^2$ for some prime $p$. -/
theorem exists_prime_sq_dvd_of_odd_of_not_squarefree {n : ℕ} (hodd : Odd n)
    (hnsq : ¬ Squarefree n) :
    ∃ p : ℕ, p.Prime ∧ p ^ 2 ∣ n := by
  have hn0 : n ≠ 0 := hodd.pos.ne'
  rw [Squarefree] at hnsq
  push Not at hnsq
  obtain ⟨d, hdd, hd_unit⟩ := hnsq
  have hd1 : d ≠ 1 := fun h1 ↦ hd_unit (h1 ▸ isUnit_one)
  have hd0 : d ≠ 0 := fun h0 ↦ hn0 (zero_dvd_iff.mp (by simpa [h0] using hdd))
  obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hd1
  exact ⟨p, hp, (pow_dvd_pow_of_dvd hpd 2).trans (by simpa [sq] using hdd)⟩

/-- If $n$ is odd and $p^2 \mid n$ for a prime $p$, then $w = n / p$ is an admissible divisor of
$n$. -/
theorem isAdmissibleDivisor_div_prime_of_odd {n p : ℕ} (hodd : Odd n) (hp : p.Prime)
    (hp2 : p ^ 2 ∣ n) :
    IsAdmissibleDivisor n (n / p) := by
  obtain ⟨m, hm⟩ := hp2
  have hn_pos : 0 < n := hodd.pos
  have hm_pos : 0 < m := by
    refine Nat.pos_of_ne_zero fun h0 ↦ ?_
    rw [h0, mul_zero] at hm
    omega
  have hdiv_eq : n / p = p * m := by
    rw [hm, sq, mul_assoc, Nat.mul_div_cancel_left _ hp.pos]
  refine ⟨by rw [hdiv_eq]; exact mul_pos hp.pos hm_pos, ?_, ?_, ?_⟩
  · refine ⟨p, ?_⟩
    rw [hdiv_eq, hm, sq]
    ring
  · intro q hq hqn
    rw [hdiv_eq]
    rcases eq_or_ne q p with rfl | hne
    · exact dvd_mul_right _ m
    · rw [hm, sq, mul_assoc] at hqn
      have hqm : q ∣ m :=
        (((Nat.coprime_primes hq hp).mpr hne).dvd_of_dvd_mul_left
          (((Nat.coprime_primes hq hp).mpr hne).dvd_of_dvd_mul_left hqn))
      exact dvd_mul_of_dvd_right hqm p
  · intro h4n
    obtain ⟨k, hk⟩ := h4n
    exact False.elim (Nat.not_even_iff_odd.mpr hodd ⟨2 * k, by omega⟩)

/-- Whenever $p^2 \mid n$, $n$ divides $(n / p)^2$. -/
theorem dvd_sq_div_prime {n p : ℕ} (hp : p.Prime) (hp2 : p ^ 2 ∣ n) :
    n ∣ (n / p) ^ 2 := by
  obtain ⟨m, rfl⟩ := hp2
  have hdiv : p ^ 2 * m / p = p * m := by
    rw [sq, mul_assoc, Nat.mul_div_cancel_left _ hp.pos]
  rw [hdiv]
  exact ⟨m, by ring⟩

/-- If $n$ is odd and $p^2 \mid n$ for a prime $p$, then the circle brace
$(\mathbb{Z}/n\mathbb{Z}, +, \circ_{n / p})$ is a nontrivial bicyclic biskew brace of order $n$. -/
theorem not_isTrivial_zmodCircleBrace_div_prime_of_odd {n p : ℕ} (hodd : Odd n) (hp : p.Prime)
    (hp2 : p ^ 2 ∣ n) :
    let _ : NeZero n := ⟨hodd.pos.ne'⟩
    let hadm := isAdmissibleDivisor_div_prime_of_odd hodd hp hp2
    let hw := isUnit_one_add_mul_of_isAdmissibleDivisor hadm
    IsBicyclicBrace (ZModCircleBrace n ((n / p : ℕ) : ZMod n) hw) ∧
      IsBiSkewBrace (ZModCircleBrace n ((n / p : ℕ) : ZMod n) hw) ∧
      ¬ SkewLeftBrace.IsTrivial (ZModCircleBrace n ((n / p : ℕ) : ZMod n) hw) := by
  let _ : NeZero n := ⟨hodd.pos.ne'⟩
  set hadm := isAdmissibleDivisor_div_prime_of_odd hodd hp hp2
  set hw := isUnit_one_add_mul_of_isAdmissibleDivisor hadm
  refine ⟨isBicyclicBrace_zmodCircleBrace_of_isAdmissibleDivisor hadm hw,
    (isBiSkewBrace_zmodCircleBrace_iff hw).mpr (dvd_sq_div_prime hp hp2), ?_⟩
  rw [isTrivial_zmodCircleBrace_iff, ZMod.natCast_eq_zero_iff]
  intro hndvd
  have hlt : n / p < n := Nat.div_lt_self hodd.pos hp.one_lt
  exact absurd (Nat.le_of_dvd hadm.1 hndvd) (not_le.mpr hlt)

/-- For odd $n$, every bicyclic skew left brace of order $n$ is trivial if and only if $n$ is
squarefree. -/
theorem forall_isTrivial_bicyclicBrace_iff_squarefree_of_odd {n : ℕ} (hodd : Odd n) :
    (∀ (B : Type) [SkewLeftBrace B] [IsBicyclicBrace B],
      Nat.card B = n → SkewLeftBrace.IsTrivial B) ↔ Squarefree n := by
  refine ⟨fun hall ↦ ?_, fun hsq B _ _ hcard ↦
    (nonempty_skewLeftBraceEquiv_trivial_of_squarefree B (hcard.symm ▸ hsq)).2⟩
  by_contra hnsq
  obtain ⟨p, hp, hp2⟩ := exists_prime_sq_dvd_of_odd_of_not_squarefree hodd hnsq
  let _ : NeZero n := ⟨hodd.pos.ne'⟩
  obtain ⟨hbic, _, hntriv⟩ := not_isTrivial_zmodCircleBrace_div_prime_of_odd hodd hp hp2
  exact hntriv (@hall _ _ hbic ZModCircleBrace.natCard_zmodCircleBrace)

end OddSquarefreeFamily

/-! ### 6. Prime-Product Power Family $n = (p_1 \cdots p_r)^e$ -/

section ProdOddPrimesPow

private lemma prod_odd_primes_pow_pos_and_odd {s : Finset ℕ}
    (hs : ∀ p ∈ s, p.Prime ∧ Odd p) (e : ℕ) :
    0 < (∏ p ∈ s, p) ^ e ∧ Odd ((∏ p ∈ s, p) ^ e) := by
  have hodd_prod : Odd (∏ p ∈ s, p) := by
    induction s using Finset.induction with
    | empty => exact odd_one
    | insert r t hr ih =>
      rw [Finset.prod_insert hr]
      exact (hs r (Finset.mem_insert_self r t)).2.mul
        (ih fun p hp ↦ hs p (Finset.mem_insert_of_mem hp))
  exact ⟨(hodd_prod.pow).pos, hodd_prod.pow⟩

private lemma factorization_prod_primes_const_pow {s : Finset ℕ}
    (hs : ∀ p ∈ s, p.Prime) (e q : ℕ) :
    ((∏ p ∈ s, p) ^ e).factorization q = if q ∈ s then e else 0 := by
  have hrew : (∏ p ∈ s, p) ^ e = ∏ p : s, p.1 ^ (fun _ : s ↦ e) p := by
    rw [← Finset.prod_pow, Finset.univ_eq_attach, Finset.prod_attach s fun p ↦ p ^ e]
  rw [hrew, factorization_prod_primeFactors_attach hs]
  by_cases hq : q ∈ s <;> simp [hq]

/-- Explicit bijection between exponent tuples $f : s \to \{1, \dots, e\}$ and admissible divisors
$w$ of $n = (\prod_{p \in s} p)^e$ for any finite set $s$ of odd primes and $e \ge 1$, given by
$f \mapsto \prod_{p \in s} p^{f(p)}$. -/
def prodOddPrimesPowAdmissibleEquiv {s : Finset ℕ} (hs : ∀ p ∈ s, p.Prime ∧ Odd p)
    {e : ℕ} (he : 1 ≤ e) :
    (s → Finset.Icc 1 e) ≃ { w : ℕ // IsAdmissibleDivisor ((∏ p ∈ s, p) ^ e) w } where
  toFun f :=
    ⟨∏ p : s, p.1 ^ (f p).1, by
      obtain ⟨hn_pos, hn_odd⟩ := prod_odd_primes_pow_pos_and_odd hs e
      have hs_prime : ∀ p ∈ s, p.Prime := fun p hp ↦ (hs p hp).1
      have hw_pos : 0 < ∏ p : s, p.1 ^ (f p).1 :=
        Finset.prod_pos fun p _ ↦ pow_pos (hs p.1 p.2).1.pos _
      have hfact_w := factorization_prod_primeFactors_attach hs_prime (fun p ↦ (f p).1)
      have hfact_n := factorization_prod_primes_const_pow hs_prime e
      refine ⟨hw_pos, ?_, ?_, ?_⟩
      · rw [← Nat.factorization_le_iff_dvd hw_pos.ne' hn_pos.ne']
        intro q
        rw [hfact_w q, hfact_n q]
        by_cases hq : q ∈ s
        · simp only [hq, ↓reduceDIte, ↓reduceIte]
          exact (Finset.mem_Icc.mp (f ⟨q, hq⟩).2).2
        · simp [hq]
      · intro q hq hqn
        have h1_n : 1 ≤ ((∏ p ∈ s, p) ^ e).factorization q :=
          (hq.dvd_iff_one_le_factorization hn_pos.ne').mp hqn
        rw [hfact_n q] at h1_n
        have hqs : q ∈ s := by by_contra hns; simp [hns] at h1_n
        refine (hq.dvd_iff_one_le_factorization hw_pos.ne').mpr ?_
        rw [hfact_w q]; simp [hqs, (Finset.mem_Icc.mp (f ⟨q, hqs⟩).2).1]
      · intro h4n
        obtain ⟨k, hk⟩ := h4n
        exact False.elim (Nat.not_even_iff_odd.mpr hn_odd ⟨2 * k, by omega⟩)⟩
  invFun w := fun p ↦
    ⟨w.1.factorization p.1, by
      obtain ⟨hn_pos, _⟩ := prod_odd_primes_pow_pos_and_odd hs e
      have hs_prime : ∀ r ∈ s, r.Prime := fun r hr ↦ (hs r hr).1
      have hp_prime : p.1.Prime := (hs p.1 p.2).1
      have hpn : p.1 ∣ (∏ r ∈ s, r) ^ e := by
        refine (hp_prime.dvd_iff_one_le_factorization hn_pos.ne').mpr ?_
        rw [factorization_prod_primes_const_pow hs_prime e p.1]
        simp [p.2, he]
      have hlb : 1 ≤ w.1.factorization p.1 :=
        (hp_prime.dvd_iff_one_le_factorization w.2.1.ne').mp (w.2.2.2.1 p.1 hp_prime hpn)
      have hub : w.1.factorization p.1 ≤ e := by
        have hle := (Nat.factorization_le_iff_dvd w.2.1.ne' hn_pos.ne').mpr w.2.2.1 p.1
        rw [factorization_prod_primes_const_pow hs_prime e p.1] at hle
        simpa [p.2] using hle
      exact Finset.mem_Icc.mpr ⟨hlb, hub⟩⟩
  left_inv f := funext fun p ↦ Subtype.ext <| by
    have hs_prime : ∀ r ∈ s, r.Prime := fun r hr ↦ (hs r hr).1
    change (∏ r : s, r.1 ^ (f r).1).factorization p.1 = (f p).1
    rw [factorization_prod_primeFactors_attach hs_prime (fun r ↦ (f r).1) p.1]
    simp [p.2]
  right_inv w := Subtype.ext <| by
    obtain ⟨hn_pos, _⟩ := prod_odd_primes_pow_pos_and_odd hs e
    have hs_prime : ∀ r ∈ s, r.Prime := fun r hr ↦ (hs r hr).1
    have hprod_pos : 0 < ∏ p : s, p.1 ^ w.1.factorization p.1 :=
      Finset.prod_pos fun p _ ↦ pow_pos (hs p.1 p.2).1.pos _
    apply Nat.factorization_inj hprod_pos.ne' w.2.1.ne'
    ext q
    rw [factorization_prod_primeFactors_attach hs_prime (fun p ↦ w.1.factorization p.1) q]
    by_cases hqs : q ∈ s
    · simp [hqs]
    · simp only [hqs, ↓reduceDIte]
      have hle := (Nat.factorization_le_iff_dvd w.2.1.ne' hn_pos.ne').mpr w.2.2.1 q
      rw [factorization_prod_primes_const_pow hs_prime e q] at hle
      simp [hqs] at hle
      omega

@[simp, grind =]
theorem prodOddPrimesPowAdmissibleEquiv_apply {s : Finset ℕ}
    (hs : ∀ p ∈ s, p.Prime ∧ Odd p) {e : ℕ} (he : 1 ≤ e) (f : s → Finset.Icc 1 e) :
    (prodOddPrimesPowAdmissibleEquiv hs he f).1 = ∏ p : s, p.1 ^ (f p).1 := rfl

/-- For $n = (\prod_{p \in s} p)^e$ ($s$ a finite set of odd primes) and any tuple
$f : s \to \{1, \dots, e\}$, $n$ divides $(\prod_{p \in s} p^{f(p)})^2$ if and only if
$e \le 2 f(p)$ for every $p \in s$. -/
theorem dvd_sq_prod_odd_primes_pow_iff {s : Finset ℕ} (hs : ∀ p ∈ s, p.Prime ∧ Odd p)
    {e : ℕ} (f : s → Finset.Icc 1 e) :
    (∏ p ∈ s, p) ^ e ∣ (∏ p : s, p.1 ^ (f p).1) ^ 2 ↔ ∀ p : s, e ≤ 2 * (f p).1 := by
  obtain ⟨hn_pos, _⟩ := prod_odd_primes_pow_pos_and_odd hs e
  have hs_prime : ∀ p ∈ s, p.Prime := fun p hp ↦ (hs p hp).1
  set w := ∏ p : s, p.1 ^ (f p).1
  have hw_pos : 0 < w := Finset.prod_pos fun p _ ↦ pow_pos (hs p.1 p.2).1.pos _
  have hw2_ne : w ^ 2 ≠ 0 := pow_ne_zero 2 hw_pos.ne'
  rw [← Nat.factorization_le_iff_dvd hn_pos.ne' hw2_ne]
  have hfact_n := factorization_prod_primes_const_pow hs_prime e
  have hfact_w := factorization_prod_primeFactors_attach hs_prime (fun p ↦ (f p).1)
  have hfact_s : ∀ q : ℕ, (∏ r ∈ s, r).factorization q = if q ∈ s then 1 else 0 :=
    fun q ↦ by simpa using factorization_prod_primes_const_pow hs_prime 1 q
  constructor
  · intro hle p
    have hp := hle p.1
    simp only [Nat.factorization_pow, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul,
      hfact_s, p.2, ↓reduceIte, mul_one] at hp
    have hw_eval : w.factorization p.1 = (f p).1 := by
      dsimp only [w]; rw [hfact_w p.1]; simp [p.2]
    rwa [hw_eval] at hp
  · intro hbound q
    simp only [Nat.factorization_pow, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, hfact_s]
    by_cases hqs : q ∈ s
    · have hw_eval : w.factorization q = (f ⟨q, hqs⟩).1 := by
        dsimp only [w]; rw [hfact_w q]; simp [hqs]
      simp [hqs, hw_eval, hbound ⟨q, hqs⟩]
    · simp [hqs]

/-- For a finite set $s$ of odd primes and $e \ge 1$, there are $e^{|s|}$ isomorphism classes of
bicyclic braces of order $(\prod_{p \in s} p)^e$. -/
theorem natCard_bicyclicBraceIsoClass_prod_odd_primes_pow {s : Finset ℕ}
    (hs : ∀ p ∈ s, p.Prime ∧ Odd p) {e : ℕ} (he : 1 ≤ e) :
    Nat.card (BicyclicBraceIsoClass ((∏ p ∈ s, p) ^ e)) = e ^ s.card := by
  obtain ⟨hn_pos, _⟩ := prod_odd_primes_pow_pos_and_odd hs e
  have : NeZero ((∏ p ∈ s, p) ^ e) := ⟨hn_pos.ne'⟩
  let eqv := (prodOddPrimesPowAdmissibleEquiv hs he).trans
    (admissibleDivisorEquivBicyclicBraceIsoClass ((∏ p ∈ s, p) ^ e))
  rw [← Nat.card_congr eqv, Nat.card_pi]
  have hcard_icc : Nat.card (Finset.Icc 1 e) = e := by
    rw [Nat.card_eq_fintype_card, Fintype.card_coe, Nat.card_Icc]
    omega
  simp_rw [hcard_icc, Finset.prod_const, Finset.card_univ, Fintype.card_coe]

/-- For a finite set $s$ of odd primes and $e \ge 1$, there are $\lfloor (e + 2) / 2 \rfloor^{|s|}$
isomorphism classes of bicyclic biskew braces of order $(\prod_{p \in s} p)^e$. -/
theorem natCard_bicyclicBiSkewBraceIsoClass_prod_odd_primes_pow {s : Finset ℕ}
    (hs : ∀ p ∈ s, p.Prime ∧ Odd p) {e : ℕ} (he : 1 ≤ e) :
    Nat.card (BicyclicBiSkewBraceIsoClass ((∏ p ∈ s, p) ^ e)) = ((e + 2) / 2) ^ s.card := by
  obtain ⟨hn_pos, _⟩ := prod_odd_primes_pow_pos_and_odd hs e
  have : NeZero ((∏ p ∈ s, p) ^ e) := ⟨hn_pos.ne'⟩
  set n := (∏ p ∈ s, p) ^ e
  let e_adm := prodOddPrimesPowAdmissibleEquiv hs he
  let step₁ : (s → Finset.Icc ((e + 1) / 2) e) ≃
      { f : s → Finset.Icc 1 e // ∀ p : s, e ≤ 2 * (f p).1 } :=
    { toFun := fun g ↦
        ⟨fun p ↦ ⟨(g p).1, by
            have hg := Finset.mem_Icc.mp (g p).2
            exact Finset.mem_Icc.mpr ⟨by omega, hg.2⟩⟩,
          fun p ↦ by
            have hg := Finset.mem_Icc.mp (g p).2
            have hge : (e + 1) / 2 ≤ (g p).1 := hg.1
            have hlt : e ≤ 2 * ((e + 1) / 2) := by
              have hmod : (e + 1) % 2 ≤ 1 := Nat.lt_succ_iff.mp (Nat.mod_lt (e + 1) (by decide))
              have hdiv := Nat.div_add_mod (e + 1) 2
              omega
            exact le_trans hlt (Nat.mul_le_mul_left 2 hge)⟩
      invFun := fun f p ↦
        ⟨(f.1 p).1, by
          have hf1 := Finset.mem_Icc.mp (f.1 p).2
          have hf2 := f.2 p
          exact Finset.mem_Icc.mpr ⟨by omega, hf1.2⟩⟩
      left_inv := fun _ ↦ funext fun _ ↦ Subtype.ext rfl
      right_inv := fun _ ↦ Subtype.ext (funext fun _ ↦ Subtype.ext rfl) }
  let step₂ : { f : s → Finset.Icc 1 e // ∀ p : s, e ≤ 2 * (f p).1 } ≃
      { u : { w : ℕ // IsAdmissibleDivisor n w } // n ∣ u.1 ^ 2 } :=
    Equiv.subtypeEquiv e_adm fun f ↦ by
      change (∀ p : s, e ≤ 2 * (f p).1) ↔ n ∣ (e_adm f).1 ^ 2
      rw [prodOddPrimesPowAdmissibleEquiv_apply]
      exact (dvd_sq_prod_odd_primes_pow_iff hs f).symm
  let step₃ : { u : { w : ℕ // IsAdmissibleDivisor n w } // n ∣ u.1 ^ 2 } ≃
      { w : ℕ // IsAdmissibleDivisor n w ∧ n ∣ w ^ 2 } :=
    { toFun := fun u ↦ ⟨u.1.1, u.1.2, u.2⟩
      invFun := fun w ↦ ⟨⟨w.1, w.2.1⟩, w.2.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  let eqv := step₁.trans (step₂.trans (step₃.trans
    (admissibleBiSkewDivisorEquivBicyclicBiSkewBraceIsoClass n)))
  rw [← Nat.card_congr eqv, Nat.card_pi]
  have hcard_icc : Nat.card (Finset.Icc ((e + 1) / 2) e) = (e + 2) / 2 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_coe, Nat.card_Icc]
    omega
  simp_rw [hcard_icc, Finset.prod_const, Finset.card_univ, Fintype.card_coe]

end ProdOddPrimesPow

/-! ### 7. Concrete Benchmarks at Order $n = 7500 = 2^2 \cdot 3 \cdot 5^4$ -/

section Example7500

private lemma isAdmissibleDivisor_7500_of_sixty_dvd {w : ℕ} (hw_pos : 0 < w)
    (h60 : 60 ∣ w) (hw7500 : w ∣ 7500) :
    IsAdmissibleDivisor 7500 w := by
  refine ⟨hw_pos, hw7500, ?_, fun _ ↦ dvd_trans (by norm_num : 4 ∣ 60) h60⟩
  intro p hp hp7500
  have hfact : (7500 : ℕ) = 2 ^ 2 * (3 * 5 ^ 4) := by norm_num
  rw [hfact] at hp7500
  rcases hp.dvd_mul.mp hp7500 with hp4 | hp35
  · exact dvd_trans (hp.dvd_of_dvd_pow hp4) (dvd_trans (by norm_num : 2 ∣ 60) h60)
  · rcases hp.dvd_mul.mp hp35 with hp3 | hp54
    · exact dvd_trans hp3 (dvd_trans (by norm_num : 3 ∣ 60) h60)
    · exact dvd_trans (hp.dvd_of_dvd_pow hp54) (dvd_trans (by norm_num : 5 ∣ 60) h60)

/-- The admissible divisors of $7500 = 2^2 \cdot 3 \cdot 5^4$ are precisely
$\{60, 300, 1500, 7500\}$. -/
theorem isAdmissibleDivisor_7500_iff {w : ℕ} :
    IsAdmissibleDivisor 7500 w ↔ w ∈ ({60, 300, 1500, 7500} : Finset ℕ) := by
  constructor
  · intro hadm
    have h4w : 4 ∣ w := hadm.2.2.2 (by norm_num)
    have h3w : 3 ∣ w := hadm.2.2.1 3 (by decide) (by norm_num)
    have h5w : 5 ∣ w := hadm.2.2.1 5 (by decide) (by norm_num)
    have h12w : 12 ∣ w := (by norm_num : Nat.Coprime 4 3).mul_dvd_of_dvd_of_dvd h4w h3w
    have h60w : 60 ∣ w := (by norm_num : Nat.Coprime 12 5).mul_dvd_of_dvd_of_dvd h12w h5w
    obtain ⟨k, rfl⟩ := h60w
    have hk_dvd : k ∣ 5 ^ 3 :=
      (Nat.mul_dvd_mul_iff_left (by norm_num : 0 < 60)).mp
        (by simpa [show (7500 : ℕ) = 60 * 5 ^ 3 by norm_num] using hadm.2.1)
    obtain ⟨i, hi_le, rfl⟩ := (Nat.dvd_prime_pow (by decide : Nat.Prime 5)).mp hk_dvd
    interval_cases i <;> norm_num
  · intro hmem
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with rfl | rfl | rfl | rfl <;>
      exact isAdmissibleDivisor_7500_of_sixty_dvd (by norm_num) (by norm_num) (by norm_num)

/-- The admissible divisors $w$ of $7500$ satisfying $7500 \mid w^2$ are precisely
$\{300, 1500, 7500\}$. -/
theorem isAdmissibleDivisor_7500_and_dvd_sq_iff {w : ℕ} :
    IsAdmissibleDivisor 7500 w ∧ 7500 ∣ w ^ 2 ↔ w ∈ ({300, 1500, 7500} : Finset ℕ) := by
  rw [isAdmissibleDivisor_7500_iff]
  simp only [Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨rfl | rfl | rfl | rfl, hdvd⟩
    · norm_num at hdvd
    · left; rfl
    · right; left; rfl
    · right; right; rfl
  · rintro (rfl | rfl | rfl) <;> norm_num

/-- There are precisely $4$ isomorphism classes of bicyclic braces of order $7500$. -/
theorem natCard_bicyclicBraceIsoClass_7500 :
    Nat.card (BicyclicBraceIsoClass 7500) = 4 := by
  let eqv := (Equiv.subtypeEquivRight fun w ↦ isAdmissibleDivisor_7500_iff).symm.trans
    (admissibleDivisorEquivBicyclicBraceIsoClass 7500)
  rw [← Nat.card_congr eqv, Nat.card_eq_fintype_card, Fintype.card_coe]
  norm_num

/-- There are precisely $3$ isomorphism classes of bicyclic biskew braces of order $7500$. -/
theorem natCard_bicyclicBiSkewBraceIsoClass_7500 :
    Nat.card (BicyclicBiSkewBraceIsoClass 7500) = 3 := by
  let eqv := (Equiv.subtypeEquivRight fun w ↦ isAdmissibleDivisor_7500_and_dvd_sq_iff).symm.trans
    (admissibleBiSkewDivisorEquivBicyclicBiSkewBraceIsoClass 7500)
  rw [← Nat.card_congr eqv, Nat.card_eq_fintype_card, Fintype.card_coe]
  norm_num

/-- At $n = 7500$ and $w = 10$, the nonzero residue $5000 \in \mathbb{Z}/7500\mathbb{Z}$ is
idempotent under $\circ_{10}$: $5000 \circ_{10} 5000 = 5000$. -/
theorem circleOp_7500_10_5000 :
    circleOp 7500 10 5000 5000 = 5000 ∧ (5000 : ZMod 7500) ≠ 0 := by
  refine ⟨?_, ?_⟩
  · rw [circleOp_apply]
    change (((5000 + 5000 + 10 * 5000 * 5000 : ℕ) : ZMod 7500)) = ((5000 : ℕ) : ZMod 7500)
    exact (ZMod.natCast_eq_natCast_iff _ _ 7500).mpr (by norm_num [Nat.ModEq])
  · intro h0
    have hdvd := (ZMod.natCast_eq_zero_iff 5000 7500).mp (by simpa using h0)
    norm_num at hdvd

private lemma not_exists_group_of_two_idempotents {α : Type*} {op : α → α → α} {a b : α}
    (hab : a ≠ b) (ha : op a a = a) (hb : op b b = b) :
    ¬ ∃ g : Group α, ∀ x y : α, @HMul.hMul _ _ _ (@instHMul _ g.toMul) x y = op x y := by
  rintro ⟨g, hg⟩
  let _ : Group α := g
  have ha1 : a = 1 := mul_left_cancel (a := a) (by rw [mul_one, hg a a, ha])
  have hb1 : b = 1 := mul_left_cancel (a := b) (by rw [mul_one, hg b b, hb])
  exact hab (ha1.trans hb1.symm)

/-- At $n = 7500$ and $w = 10$, the circle operation $\circ_{10}$ does not define a group structure
on $\mathbb{Z}/7500\mathbb{Z}$. -/
theorem not_exists_group_circleOp_7500_10 :
    ¬ ∃ g : Group (ZMod 7500),
      ∀ x y : ZMod 7500, @HMul.hMul _ _ _ (@instHMul _ g.toMul) x y = circleOp 7500 10 x y :=
  not_exists_group_of_two_idempotents circleOp_7500_10_5000.2 circleOp_7500_10_5000.1 (by simp)

/-- Admissibility of $w = 60$ for $n = 7500$. -/
theorem isAdmissibleDivisor_7500_60 : IsAdmissibleDivisor 7500 60 :=
  isAdmissibleDivisor_7500_iff.mpr (by simp)

/-- At $n = 7500$ and $w = 60$, $(\mathbb{Z}/7500\mathbb{Z}, +, \circ_{60})$ is a bicyclic brace
that is not biskew. -/
theorem not_isBiSkewBrace_zmodCircleBrace_7500_60 :
    let hw := isUnit_one_add_mul_of_isAdmissibleDivisor isAdmissibleDivisor_7500_60
    IsBicyclicBrace (ZModCircleBrace 7500 (60 : ZMod 7500) hw) ∧
      ¬ IsBiSkewBrace (ZModCircleBrace 7500 (60 : ZMod 7500) hw) := by
  set hw := isUnit_one_add_mul_of_isAdmissibleDivisor isAdmissibleDivisor_7500_60
  refine ⟨isBicyclicBrace_zmodCircleBrace_of_isAdmissibleDivisor isAdmissibleDivisor_7500_60 hw, ?_⟩
  intro hbi
  have hdvd : 7500 ∣ 60 ^ 2 :=
    (isBiSkewBrace_zmodCircleBrace_of_isAdmissibleDivisor_iff isAdmissibleDivisor_7500_60).mp hbi
  norm_num at hdvd

/-- In $(\mathbb{Z}/7500\mathbb{Z}, +, \circ_{60})$, the multiplicative inverse $\bar{1}$ of $1$ is
$2459$. -/
theorem zmodCircleBrace_7500_60_inv_one :
    let hw := isUnit_one_add_mul_of_isAdmissibleDivisor isAdmissibleDivisor_7500_60
    (ZModCircleBrace.mk 1 : ZModCircleBrace 7500 (60 : ZMod 7500) hw)⁻¹ =
      ZModCircleBrace.mk 2459 := by
  set hw := isUnit_one_add_mul_of_isAdmissibleDivisor isAdmissibleDivisor_7500_60
  apply inv_eq_of_mul_eq_one_right
  apply ZModCircleBrace.ext
  simp only [ZModCircleBrace.val_mul, ZModCircleBrace.val_one, circleOp_apply]
  change (((1 + 2459 + 60 * 1 * 2459 : ℕ) : ZMod 7500)) = 0
  exact (ZMod.natCast_eq_zero_iff _ 7500).mpr (by norm_num)

/-- In $(\mathbb{Z}/7500\mathbb{Z}, +, \circ_{60})$, $1 + (2 \circ_{60} 3) = 366$. -/
theorem zmodCircleBrace_7500_60_lhs_val :
    let hw := isUnit_one_add_mul_of_isAdmissibleDivisor isAdmissibleDivisor_7500_60
    (ZModCircleBrace.mk 1 + ZModCircleBrace.mk 2 * ZModCircleBrace.mk 3 :
      ZModCircleBrace 7500 (60 : ZMod 7500) hw).val = 366 := by
  simp only [ZModCircleBrace.val_add, ZModCircleBrace.val_mul, circleOp_apply]
  norm_num

/-- In $(\mathbb{Z}/7500\mathbb{Z}, +, \circ_{60})$,
$(1 + 2) \circ_{60} \bar{1} \circ_{60} (1 + 3) = 7266 \ne 366$. -/
theorem zmodCircleBrace_7500_60_rhs_val :
    let hw := isUnit_one_add_mul_of_isAdmissibleDivisor isAdmissibleDivisor_7500_60
    ((ZModCircleBrace.mk 1 + ZModCircleBrace.mk 2) *
      (ZModCircleBrace.mk 1 : ZModCircleBrace 7500 (60 : ZMod 7500) hw)⁻¹ *
      (ZModCircleBrace.mk 1 + ZModCircleBrace.mk 3)).val = 7266 ∧
      (366 : ZMod 7500) ≠ 7266 := by
  refine ⟨?_, ?_⟩
  · rw [zmodCircleBrace_7500_60_inv_one]
    simp only [ZModCircleBrace.val_mul, ZModCircleBrace.val_add, circleOp_apply]
    change (((((1 + 2) + 2459 + 60 * (1 + 2) * 2459) + (1 + 3) +
      60 * ((1 + 2) + 2459 + 60 * (1 + 2) * 2459) * (1 + 3) : ℕ) : ZMod 7500)) =
      ((7266 : ℕ) : ZMod 7500)
    exact (ZMod.natCast_eq_natCast_iff _ _ 7500).mpr (by norm_num [Nat.ModEq])
  · intro h
    have hm := (ZMod.natCast_eq_natCast_iff 366 7266 7500).mp (by simpa using h)
    norm_num [Nat.ModEq] at hm

/-- Admissibility of $w = 300$ for $n = 7500$. -/
theorem isAdmissibleDivisor_7500_300 : IsAdmissibleDivisor 7500 300 :=
  isAdmissibleDivisor_7500_iff.mpr (by simp)

/-- Intended-domain joint-satisfiability benchmark at $n = 7500$, $w = 300$: the circle brace
$(\mathbb{Z}/7500\mathbb{Z}, +, \circ_{300})$ has order $7500$ and is simultaneously bicyclic,
biskew, and nontrivial. -/
theorem zmodCircleBrace_7500_300_bicyclic_biSkew_nontrivial :
    let hw := isUnit_one_add_mul_of_isAdmissibleDivisor isAdmissibleDivisor_7500_300
    Nat.card (ZModCircleBrace 7500 (300 : ZMod 7500) hw) = 7500 ∧
      IsBicyclicBrace (ZModCircleBrace 7500 (300 : ZMod 7500) hw) ∧
      IsBiSkewBrace (ZModCircleBrace 7500 (300 : ZMod 7500) hw) ∧
      ¬ SkewLeftBrace.IsTrivial (ZModCircleBrace 7500 (300 : ZMod 7500) hw) := by
  set hw := isUnit_one_add_mul_of_isAdmissibleDivisor isAdmissibleDivisor_7500_300
  refine ⟨ZModCircleBrace.natCard_zmodCircleBrace,
    isBicyclicBrace_zmodCircleBrace_of_isAdmissibleDivisor isAdmissibleDivisor_7500_300 hw,
    (isBiSkewBrace_zmodCircleBrace_iff hw).mpr (by norm_num), ?_⟩
  rw [isTrivial_zmodCircleBrace_iff]
  intro h0
  have hdvd := (ZMod.natCast_eq_zero_iff 300 7500).mp (by simpa using h0)
  norm_num at hdvd

end Example7500

end Papers.arxiv_2606_23004
