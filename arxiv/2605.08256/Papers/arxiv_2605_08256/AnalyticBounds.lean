module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander R Povolotsky, "Frequency Ordered
   Ratio Families Arising from the Factorization of $p_{m-1}+1$", arXiv:2605.08256,
   https://arxiv.org/abs/2605.08256. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.Sieve.TwoStepPrime
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Papers.arxiv_2605_08256.Basic

import PaperLib.NumberTheory.ExplicitPrimeAbundancy.PsiMasterBound
import PaperLib.NumberTheory.ExplicitPrimeAbundancy.RosserProof
import PaperLib.NumberTheory.ExplicitPrimeBounds.Hanson
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.NumberTheory.Chebyshev
import Mathlib.Tactic

/-!
# Analytic Bounds, Conjectures, and Refutations for `arXiv:2605.08256`

Formalization of Sections 5–7, 9 (Table 1), and 11 of Alexander R. Povolotsky,
*"The Frequency-Ordered Ratio Sequence Derived from Prime Successors and OEIS A223881"*
(`arXiv:2605.08256`), under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- **Section 5 (Conjecture 1) & Section 11 (Open Problems)**: `RatioAsymptoticConjecture`,
  `ratioAsymptoticConjecture_iff`, `UnfilteredRatioAsymptoticConjecture`,
  `unfilteredRatioAsymptoticConjecture_iff`, `unfilteredRatioCount_sub_ratioCount_le`,
  `ratioAsymptoticConjecture_iff_unfiltered`, `AllEvenRatiosOccur`,
  `allEvenRatiosOccur_iff`, `RatioAsymptoticWithConstOne`,
  `ratioAsymptoticWithConstOne_iff`, `RatioToTwoAsymptotic`,
  `ratioToTwoAsymptotic_iff`, `RatioToTwoAsymptoticEqTotient`,
  `ratioToTwoAsymptoticEqTotient_iff`, `ratioToTwoAsymptoticEqTotient_holds`,
  `ratioToTwoAsymptotic_of_constOne`
- **Section 6 (Theorem 2 & Erratum 1)**: `theorem2_counterexample_m6`,
  `not_theorem2_unfiltered`, `ratioSeq_lt_log_add_log_log`, `theorem2_ratioSeq_lt`
- **Section 7 (Theorem 3)**: `unfilteredRatioCount_le_twoStepPrimeCount`,
  `unfilteredRatioCount_le_explicit`, `theorem3_unfiltered_isBigO`, `theorem3_isBigO`
- **Section 9 (Table 1 Refutation, Erratum 2)**: `table1_count_14_counterexample`,
  `ratioCount_2000000_14_ne_one`

## Source correspondence

- Section 5 (Conjecture 1): `RatioAsymptoticConjecture`, `ratioAsymptoticConjecture_iff`,
  `UnfilteredRatioAsymptoticConjecture`, `unfilteredRatioAsymptoticConjecture_iff`,
  `ratioAsymptoticConjecture_iff_unfiltered`, and odd-`r` vanishing in `Basic.lean`.
- Section 6 (Theorem 2): `ratioSeq_lt_log_add_log_log`, `theorem2_ratioSeq_lt` (repaired with
  `IsA223881 m`), and `theorem2_counterexample_m6`, `not_theorem2_unfiltered`.
- Section 7 (Theorem 3): `unfilteredRatioCount_le_explicit`, `theorem3_unfiltered_isBigO`,
  `theorem3_isBigO`.
- Section 9 (Table 1, $N = 2000000$): `table1_count_14_counterexample`,
  `ratioCount_2000000_14_ne_one`.
- Section 11 (Open Problems): `AllEvenRatiosOccur` / `allEvenRatiosOccur_iff` (preliminary
  eventual-occurrence predicate; the open-ended gap-distribution characterization prompt in
  Problem 1 is not formalized), `RatioAsymptoticWithConstOne` / `ratioAsymptoticWithConstOne_iff`,
  `RatioToTwoAsymptoticEqTotient` / `ratioToTwoAsymptoticEqTotient_iff` (literal
  $\varphi(r) = \varphi(2)$ predicate, proved via `ratioToTwoAsymptoticEqTotient_holds` since even
  $r \ge 2$ with $\varphi(r) = 1$ forces $r = 2$), and `RatioToTwoAsymptotic` /
  `ratioToTwoAsymptotic_iff` (general $1/\varphi(r)$ form, derived from
  `RatioAsymptoticWithConstOne` via `ratioToTwoAsymptotic_of_constOne`).

## Formalization Notes

1. Section 6 (Theorem 2): as literally stated without $L_m > m$, fails at $m = 6$
   ($R_6 = 4 > \ln 6 + \ln \ln 6 + 1$); holds under `IsA223881 m` ($L_m > m$).
2. Section 9 (Table 1, $N = 2000000$): reports `Count (N=2000000)` for $R_m = 14$ as $1$, whereas
   `2 ≤ ratioCount 2000000 14` (witnessed by $p_{m-1} = 28807813$ and $29149777$).
-/

@[expose] public section

namespace Papers.arxiv_2605_08256

open Filter Finset Asymptotics

/-! ### 1. Section 5 (Conjecture 1) & Section 11 (Open Problems) -/

/-- Asymptotic density conjecture (filtered $\mathcal{M}(N)$ form): there exists $C > 0$ such
that for every even integer $r \ge 2$,
$\#\{3 \le m \le N : L_m > m,\; R_m = r\} \sim \frac{C N}{\varphi(r) \log N}$ as $N \to \infty$. -/
def RatioAsymptoticConjecture : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ r : ℕ, 2 ≤ r → Even r →
    Tendsto
      (fun N : ℕ ↦ (ratioCount N r : ℝ) / (C * (N : ℝ) / ((r.totient : ℝ) * Real.log N)))
      atTop (nhds 1)

/-- Unfolding characterization of `RatioAsymptoticConjecture`. -/
@[grind =]
theorem ratioAsymptoticConjecture_iff :
    RatioAsymptoticConjecture ↔
      ∃ C : ℝ, 0 < C ∧ ∀ r : ℕ, 2 ≤ r → Even r →
        Tendsto
          (fun N : ℕ ↦ (ratioCount N r : ℝ) / (C * (N : ℝ) / ((r.totient : ℝ) * Real.log N)))
          atTop (nhds 1) :=
  Iff.rfl

/-- Asymptotic density conjecture (unfiltered form): there exists $C > 0$ such that for every even
integer $r \ge 2$,
$\#\{3 \le m \le N : R_m = r\} \sim \frac{C N}{\varphi(r) \log N}$ as $N \to \infty$. -/
def UnfilteredRatioAsymptoticConjecture : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ r : ℕ, 2 ≤ r → Even r →
    Tendsto
      (fun N : ℕ ↦
        (unfilteredRatioCount N r : ℝ) / (C * (N : ℝ) / ((r.totient : ℝ) * Real.log N)))
      atTop (nhds 1)

/-- Unfolding characterization of `UnfilteredRatioAsymptoticConjecture`. -/
@[grind =]
theorem unfilteredRatioAsymptoticConjecture_iff :
    UnfilteredRatioAsymptoticConjecture ↔
      ∃ C : ℝ, 0 < C ∧ ∀ r : ℕ, 2 ≤ r → Even r →
        Tendsto
          (fun N : ℕ ↦
            (unfilteredRatioCount N r : ℝ) / (C * (N : ℝ) / ((r.totient : ℝ) * Real.log N)))
          atTop (nhds 1) :=
  Iff.rfl

/-- For fixed $r$, any index $m \ge 3$ with $R_m = r$ and $L_m \le m$ satisfies
$m \le \lfloor \exp(2 r) \rfloor_+ + 2$, so `unfilteredRatioCount N r - ratioCount N r` is
uniformly bounded independently of $N$. -/
theorem unfilteredRatioCount_sub_ratioCount_le (N r : ℕ) :
    unfilteredRatioCount N r - ratioCount N r ≤ Nat.floor (Real.exp (2 * (r : ℝ))) + 3 := by
  classical
  have hsub_eq : unfilteredRatioCount N r - ratioCount N r =
      ((Finset.Icc 3 N).filter (fun m ↦ ¬ IsA223881 m ∧ ratioSeq m = r)).card := by
    rw [unfilteredRatioCount_def, ratioCount_eq_card]
    have hcard_eq :
        (@Finset.filter ℕ (fun m ↦ IsA223881 m ∧ ratioSeq m = r)
          (Classical.decPred _) (Finset.Icc 3 N)).card =
        ((Finset.Icc 3 N).filter (fun m ↦ IsA223881 m ∧ ratioSeq m = r)).card := by
      congr!
    have hpart : (Finset.Icc 3 N).filter (fun m ↦ ratioSeq m = r) =
        (Finset.Icc 3 N).filter (fun m ↦ IsA223881 m ∧ ratioSeq m = r) ∪
        (Finset.Icc 3 N).filter (fun m ↦ ¬ IsA223881 m ∧ ratioSeq m = r) := by
      ext m
      simp only [Finset.mem_filter, Finset.mem_union]
      tauto
    have hdisj : Disjoint
        ((Finset.Icc 3 N).filter (fun m ↦ IsA223881 m ∧ ratioSeq m = r))
        ((Finset.Icc 3 N).filter (fun m ↦ ¬ IsA223881 m ∧ ratioSeq m = r)) := by
      rw [Finset.disjoint_left]
      intro m h1 h2
      exact (Finset.mem_filter.mp h2).2.1 (Finset.mem_filter.mp h1).2.1
    rw [hcard_eq, hpart, Finset.card_union_of_disjoint hdisj, Nat.add_sub_cancel_left]
  rw [hsub_eq]
  have hmem_le : ∀ m ∈ (Finset.Icc 3 N).filter (fun m ↦ ¬ IsA223881 m ∧ ratioSeq m = r),
      m ≤ Nat.floor (Real.exp (2 * (r : ℝ))) + 2 := by
    intro m hm
    rcases Finset.mem_filter.mp hm with ⟨hmIcc, hnotA, hr_eq⟩
    have hm3 : 3 ≤ m := (Finset.mem_Icc.mp hmIcc).1
    have hLm_le : largestPrimeFactor m ≤ m := by
      rw [isA223881_iff] at hnotA
      omega
    have hps_le : primeSucc m ≤ m * r := by
      rw [← largestPrimeFactor_mul_ratioSeq m, hr_eq]
      exact Nat.mul_le_mul_right r hLm_le
    have hros := Nat.rosser_nth_prime_lower_bound (m - 2)
    have hm1_eq : ((m - 2 : ℕ) : ℝ) + 1 = ((m - 1 : ℕ) : ℝ) := by
      have : m - 2 + 1 = m - 1 := by omega
      exact_mod_cast this
    have hp_eq : Nat.nth Nat.Prime (m - 2) + 1 = primeSucc m := by
      rw [primeSucc_def, oneIndexedPrime_def, show m - 1 - 1 = m - 2 by omega]
    have hm_le2 : (m : ℝ) ≤ 2 * ((m - 1 : ℕ) : ℝ) := by
      have : m ≤ 2 * (m - 1) := by omega
      exact_mod_cast this
    have hm1_pos : (0 : ℝ) < ((m - 1 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : 0 < m - 1)
    have hlt_mr : ((m - 1 : ℕ) : ℝ) * Real.log ((m - 1 : ℕ) : ℝ) < (m : ℝ) * (r : ℝ) := by
      calc ((m - 1 : ℕ) : ℝ) * Real.log ((m - 1 : ℕ) : ℝ)
          ≤ (Nat.nth Nat.Prime (m - 2) : ℝ) := by rwa [hm1_eq] at hros
        _ < (primeSucc m : ℝ) := by
            exact_mod_cast (by omega : Nat.nth Nat.Prime (m - 2) < primeSucc m)
        _ ≤ (m : ℝ) * (r : ℝ) := by exact_mod_cast hps_le
    have hlog_lt : Real.log ((m - 1 : ℕ) : ℝ) < 2 * (r : ℝ) := by
      have hmul_lt : ((m - 1 : ℕ) : ℝ) * Real.log ((m - 1 : ℕ) : ℝ) <
          ((m - 1 : ℕ) : ℝ) * (2 * (r : ℝ)) := by
        nlinarith [Nat.cast_nonneg (α := ℝ) r]
      exact lt_of_mul_lt_mul_left hmul_lt hm1_pos.le
    have hexp_lt : ((m - 1 : ℕ) : ℝ) < Real.exp (2 * (r : ℝ)) :=
      (Real.log_lt_iff_lt_exp hm1_pos).mp hlog_lt
    have hm1_lt : m - 1 ≤ Nat.floor (Real.exp (2 * (r : ℝ))) + 1 := by
      have hfl := Nat.lt_floor_add_one (Real.exp (2 * (r : ℝ)))
      have : ((m - 1 : ℕ) : ℝ) < ((Nat.floor (Real.exp (2 * (r : ℝ))) + 1 : ℕ) : ℝ) := by
        push_cast; linarith
      exact Nat.le_of_lt (by exact_mod_cast this)
    omega
  refine (Finset.card_le_card (t := Finset.Icc 3 (Nat.floor (Real.exp (2 * (r : ℝ))) + 2))
    fun m hm ↦ Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1).1,
      hmem_le m hm⟩).trans ?_
  rw [Nat.card_Icc]
  omega

private lemma tendsto_denom_atTop {C : ℝ} (hC : 0 < C) {r : ℕ} (hr : 2 ≤ r) :
    Tendsto (fun N : ℕ ↦ C * (N : ℝ) / ((r.totient : ℝ) * Real.log N)) atTop atTop := by
  have hphi_pos : (0 : ℝ) < r.totient := by exact_mod_cast Nat.totient_pos.mpr (by omega)
  have hdiv : Tendsto (fun N : ℕ ↦ (N : ℝ) / Real.log N) atTop atTop := by
    have hlog_div : Tendsto (fun x : ℝ ↦ Real.log x / x) atTop (nhds 0) :=
      (Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).congr fun x ↦ by simp
    have hinv : Tendsto (fun x : ℝ ↦ x / Real.log x) atTop atTop := by
      have := Filter.Tendsto.inv_tendsto_nhdsGT_zero <|
        (tendsto_nhdsWithin_iff.mpr ⟨hlog_div, eventually_atTop.mpr ⟨2, fun x hx ↦
          div_pos (Real.log_pos (by linarith)) (by linarith)⟩⟩)
      exact this.congr (fun x ↦ by simp [inv_div])
    exact hinv.comp tendsto_natCast_atTop_atTop
  have hmul : Tendsto (fun N : ℕ ↦ (C / r.totient) * ((N : ℝ) / Real.log N)) atTop atTop :=
    hdiv.const_mul_atTop (div_pos hC hphi_pos)
  exact hmul.congr fun N ↦ by ring

/-- Equivalence between the filtered and unfiltered asymptotic ratio conjectures. -/
theorem ratioAsymptoticConjecture_iff_unfiltered :
    RatioAsymptoticConjecture ↔ UnfilteredRatioAsymptoticConjecture := by
  have hbridge : ∀ (f g : ℕ → ℝ) (B : ℕ),
      (∀ N, g N ≤ f N ∧ f N ≤ g N + B) →
      ∀ (d : ℕ → ℝ), Tendsto d atTop atTop →
      (Tendsto (fun N ↦ g N / d N) atTop (nhds 1) ↔
        Tendsto (fun N ↦ f N / d N) atTop (nhds 1)) := by
    intro f g B hfg d hd
    have hd_pos : ∀ᶠ N in atTop, 0 < d N := hd.eventually_gt_atTop 0
    have hdiff_zero : Tendsto (fun N ↦ (f N - g N) / d N) atTop (nhds 0) := by
      refine squeeze_zero' ?_ ?_ ((tendsto_const_nhds (x := (B : ℝ))).div_atTop hd)
      · filter_upwards [hd_pos] with N hdN
        exact div_nonneg (sub_nonneg.mpr (hfg N).1) hdN.le
      · filter_upwards [hd_pos] with N hdN
        exact div_le_div_of_nonneg_right (by linarith [(hfg N).2]) hdN.le
    constructor
    · intro hg
      have hadd : Tendsto (fun N ↦ g N / d N + (f N - g N) / d N) atTop (nhds (1 + 0)) :=
        hg.add hdiff_zero
      rw [add_zero] at hadd
      refine hadd.congr fun N ↦ ?_
      ring
    · intro hf
      have hsub : Tendsto (fun N ↦ f N / d N - (f N - g N) / d N) atTop (nhds (1 - 0)) :=
        hf.sub hdiff_zero
      rw [sub_zero] at hsub
      refine hsub.congr fun N ↦ ?_
      ring
  constructor
  · rintro ⟨C, hC, hlim⟩
    refine ⟨C, hC, fun r hr he ↦ ?_⟩
    have hbound : ∀ N, (ratioCount N r : ℝ) ≤ (unfilteredRatioCount N r : ℝ) ∧
        (unfilteredRatioCount N r : ℝ) ≤
          (ratioCount N r : ℝ) + ((Nat.floor (Real.exp (2 * (r : ℝ))) + 3 : ℕ) : ℝ) := by
      intro N
      have h1 : ratioCount N r ≤ unfilteredRatioCount N r := ratioCount_le_unfilteredRatioCount N r
      have h2 := unfilteredRatioCount_sub_ratioCount_le N r
      refine ⟨by exact_mod_cast h1, ?_⟩
      exact_mod_cast (by omega : unfilteredRatioCount N r ≤
        ratioCount N r + (Nat.floor (Real.exp (2 * (r : ℝ))) + 3))
    exact (hbridge _ _ (Nat.floor (Real.exp (2 * (r : ℝ))) + 3) hbound _
      (tendsto_denom_atTop hC hr)).mp (hlim r hr he)
  · rintro ⟨C, hC, hlim⟩
    refine ⟨C, hC, fun r hr he ↦ ?_⟩
    have hbound : ∀ N, (ratioCount N r : ℝ) ≤ (unfilteredRatioCount N r : ℝ) ∧
        (unfilteredRatioCount N r : ℝ) ≤
          (ratioCount N r : ℝ) + ((Nat.floor (Real.exp (2 * (r : ℝ))) + 3 : ℕ) : ℝ) := by
      intro N
      have h1 : ratioCount N r ≤ unfilteredRatioCount N r := ratioCount_le_unfilteredRatioCount N r
      have h2 := unfilteredRatioCount_sub_ratioCount_le N r
      refine ⟨by exact_mod_cast h1, ?_⟩
      exact_mod_cast (by omega : unfilteredRatioCount N r ≤
        ratioCount N r + (Nat.floor (Real.exp (2 * (r : ℝ))) + 3))
    exact (hbridge _ _ (Nat.floor (Real.exp (2 * (r : ℝ))) + 3) hbound _
      (tendsto_denom_atTop hC hr)).mpr (hlim r hr he)

/-- Preliminary eventual-occurrence predicate related to gap-distribution questions: every even
integer $r \ge 2$ eventually occurs in the filtered ratio multiset $\mathcal{M}(N)$. -/
def AllEvenRatiosOccur : Prop :=
  ∀ r : ℕ, 2 ≤ r → Even r → ∃ N : ℕ, r ∈ ratioMultiset N

/-- Unfolding characterization of `AllEvenRatiosOccur`. -/
@[grind =]
theorem allEvenRatiosOccur_iff :
    AllEvenRatiosOccur ↔ ∀ r : ℕ, 2 ≤ r → Even r → ∃ N : ℕ, r ∈ ratioMultiset N :=
  Iff.rfl

/-- Unit-constant ($C = 1$) asymptotic law: for every even $r \ge 2$,
$\#\{3 \le m \le N : L_m > m,\; R_m = r\} \sim \frac{N}{\varphi(r) \log N}$. -/
def RatioAsymptoticWithConstOne : Prop :=
  ∀ r : ℕ, 2 ≤ r → Even r →
    Tendsto
      (fun N : ℕ ↦ (ratioCount N r : ℝ) / ((N : ℝ) / ((r.totient : ℝ) * Real.log N)))
      atTop (nhds 1)

/-- Unfolding characterization of `RatioAsymptoticWithConstOne`. -/
@[grind =]
theorem ratioAsymptoticWithConstOne_iff :
    RatioAsymptoticWithConstOne ↔
      ∀ r : ℕ, 2 ≤ r → Even r →
        Tendsto
          (fun N : ℕ ↦ (ratioCount N r : ℝ) / ((N : ℝ) / ((r.totient : ℝ) * Real.log N)))
          atTop (nhds 1) :=
  Iff.rfl

/-- Normalized count ratio asymptotic for arbitrary even $r \ge 2$:
$\frac{\#\{R_m = r\}}{\#\{R_m = 2\}} \to \frac{1}{\varphi(r)}$ as $N \to \infty$. -/
def RatioToTwoAsymptotic : Prop :=
  ∀ r : ℕ, 2 ≤ r → Even r →
    Tendsto (fun N : ℕ ↦ (ratioCount N r : ℝ) / (ratioCount N 2 : ℝ))
      atTop (nhds (1 / (r.totient : ℝ)))

/-- Unfolding characterization of `RatioToTwoAsymptotic`. -/
@[grind =]
theorem ratioToTwoAsymptotic_iff :
    RatioToTwoAsymptotic ↔
      ∀ r : ℕ, 2 ≤ r → Even r →
        Tendsto (fun N : ℕ ↦ (ratioCount N r : ℝ) / (ratioCount N 2 : ℝ))
          atTop (nhds (1 / (r.totient : ℝ))) :=
  Iff.rfl

/-- Literal normalized count ratio predicate restricted to even $r \ge 2$ with
$\varphi(r) = \varphi(2)$: $\frac{\#\{R_m = r\}}{\#\{R_m = 2\}} \to 1$ as $N \to \infty$. -/
def RatioToTwoAsymptoticEqTotient : Prop :=
  ∀ r : ℕ, 2 ≤ r → Even r → r.totient = (2 : ℕ).totient →
    Tendsto (fun N : ℕ ↦ (ratioCount N r : ℝ) / (ratioCount N 2 : ℝ))
      atTop (nhds 1)

/-- Unfolding characterization of `RatioToTwoAsymptoticEqTotient`. -/
@[grind =]
theorem ratioToTwoAsymptoticEqTotient_iff :
    RatioToTwoAsymptoticEqTotient ↔
      ∀ r : ℕ, 2 ≤ r → Even r → r.totient = (2 : ℕ).totient →
        Tendsto (fun N : ℕ ↦ (ratioCount N r : ℝ) / (ratioCount N 2 : ℝ))
          atTop (nhds 1) :=
  Iff.rfl

/-- `RatioToTwoAsymptoticEqTotient` holds unconditionally because $r = 2$ is the unique even
integer $r \ge 2$ with $\varphi(r) = \varphi(2) = 1$, and `2 ∈ ratioMultiset N` for all
$N \ge 13$. -/
theorem ratioToTwoAsymptoticEqTotient_holds : RatioToTwoAsymptoticEqTotient := by
  intro r hr _ hphi
  have hodd : Odd r.totient := by
    rw [hphi]
    norm_num
  have hr_eq : r = 2 := by
    rcases Nat.odd_totient_iff.mp hodd with rfl | rfl <;> omega
  subst hr_eq
  refine (tendsto_const_nhds (x := (1 : ℝ))).congr' ?_
  filter_upwards [eventually_ge_atTop 13] with N hN
  have hpos : (0 : ℝ) < (ratioCount N 2 : ℝ) := by
    exact_mod_cast ratioCount_pos_iff_mem.mpr (two_mem_ratioMultiset hN)
  exact (div_self hpos.ne').symm

/-- `RatioAsymptoticWithConstOne` implies `RatioAsymptoticConjecture` with $C = 1$. -/
theorem ratioAsymptoticConjecture_of_constOne (h : RatioAsymptoticWithConstOne) :
    RatioAsymptoticConjecture :=
  ⟨1, one_pos, fun r hr he ↦ by simpa using h r hr he⟩

/-- `RatioAsymptoticWithConstOne` implies `RatioToTwoAsymptotic`. -/
theorem ratioToTwoAsymptotic_of_constOne (h : RatioAsymptoticWithConstOne) :
    RatioToTwoAsymptotic := by
  intro r hr he
  have hr_lim := h r hr he
  have h2_lim := h 2 le_rfl even_two
  have hquot := hr_lim.div h2_lim one_ne_zero
  rw [div_one] at hquot
  have hphi2 : ((2 : ℕ).totient : ℝ) = 1 := by simp
  have hphi_pos : (0 : ℝ) < r.totient := by exact_mod_cast Nat.totient_pos.mpr (by omega)
  have hlim_eq :
      Tendsto (fun N : ℕ ↦ ((ratioCount N r : ℝ) / (ratioCount N 2 : ℝ)) * (r.totient : ℝ))
        atTop (nhds 1) := by
    refine hquot.congr' ?_
    filter_upwards [eventually_ge_atTop 2] with N hN
    have hlog_ne : Real.log (N : ℝ) ≠ 0 := (Real.log_pos (by exact_mod_cast (by omega : 1 < N))).ne'
    have hN_ne : (N : ℝ) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
    simp only [Pi.div_apply, hphi2, one_mul]
    field_simp [hlog_ne, hN_ne, hphi_pos.ne']
  have hfinal := hlim_eq.div_const (r.totient : ℝ)
  simpa only [mul_div_cancel_right₀ _ hphi_pos.ne', one_div] using hfinal

/-! ### 2. Section 6: Theorem 2 and Erratum Counterexample at $m = 6$ -/

/-- Counterexample at $m = 6$: without $L_m > m$, $R_6 = 4 > \ln 6 + \ln \ln 6 + 1$. -/
theorem theorem2_counterexample_m6 :
    6 ≤ (6 : ℕ) ∧ Real.log (6 : ℕ) + Real.log (Real.log (6 : ℕ)) + 1 < (ratioSeq 6 : ℝ) := by
  refine ⟨le_rfl, ?_⟩
  have hr6 : (ratioSeq 6 : ℝ) = 4 := by exact_mod_cast ratioSeq_six
  have hexp2 : (6 : ℝ) < Real.exp 2 := by
    have h1 := Real.exp_one_gt_d9
    have he2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
      rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
    nlinarith
  have hlog6 : Real.log (6 : ℝ) < 2 := (Real.log_lt_iff_lt_exp (by norm_num)).mpr hexp2
  have hlog6_pos : 0 < Real.log (6 : ℝ) := Real.log_pos (by norm_num)
  have hll6 : Real.log (Real.log (6 : ℝ)) < 1 := by
    have h1 := Real.log_lt_log hlog6_pos hlog6
    linarith [Real.log_two_lt_d9]
  norm_num at hr6 ⊢
  linarith

/-- Disproof of the unfiltered upper bound $R_m < \ln m + \ln \ln m + 1$ for all $m \ge 6$. -/
theorem not_theorem2_unfiltered :
    ¬ ∀ m : ℕ, 6 ≤ m → (ratioSeq m : ℝ) < Real.log m + Real.log (Real.log m) + 1 := by
  intro h
  exact (theorem2_counterexample_m6.2).not_ge (h 6 le_rfl).le

/-- Analytic upper bound under $L_m > m$: for every $m \ge 6$ with `IsA223881 m`,
$R_m < \ln m + \ln \ln m$. -/
theorem ratioSeq_lt_log_add_log_log {m : ℕ} (hm : 6 ≤ m) (hA : IsA223881 m) :
    (ratioSeq m : ℝ) < Real.log m + Real.log (Real.log m) := by
  have hm_ne6 : m ≠ 6 := by
    rintro rfl
    exact not_isA223881_six hA
  have hm7 : 7 ≤ m := by omega
  have hp_ub := Nat.nth_prime_sub_one_le_mul_log_add_log_log_proved (n := m - 1) (by omega)
  have hm1_eq : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one]
  have hnth_eq : Nat.nth Nat.Prime (m - 1 - 1) = oneIndexedPrime (m - 1) := rfl
  have hm1_ge6 : (6 : ℝ) ≤ ((m - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 6 ≤ m - 1)
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  have hm1_pos : (0 : ℝ) < ((m - 1 : ℕ) : ℝ) := by positivity
  have hlog_m1_gt1 : 1 < Real.log ((m - 1 : ℕ) : ℝ) := by
    have hexp3 : Real.exp 1 < 6 := by linarith [Real.exp_one_lt_d9]
    exact (Real.lt_log_iff_exp_lt hm1_pos).mpr (hexp3.trans_le hm1_ge6)
  have hlog_lt : Real.log ((m - 1 : ℕ) : ℝ) < Real.log (m : ℝ) :=
    Real.log_lt_log hm1_pos (by linarith)
  have hll_lt : Real.log (Real.log ((m - 1 : ℕ) : ℝ)) < Real.log (Real.log (m : ℝ)) :=
    Real.log_lt_log (by linarith) hlog_lt
  set S : ℝ := Real.log (m : ℝ) + Real.log (Real.log (m : ℝ))
  have hS_gt1 : 1 < S := by
    have hll_pos : 0 < Real.log (Real.log (m : ℝ)) := Real.log_pos (by linarith)
    dsimp [S]; linarith
  have hL_ge : ((m + 1 : ℕ) : ℝ) ≤ (largestPrimeFactor m : ℝ) := by
    rw [isA223881_iff] at hA
    exact_mod_cast hA
  have hr_nn : (0 : ℝ) ≤ (ratioSeq m : ℝ) := Nat.cast_nonneg _
  have hprod : ((m + 1 : ℕ) : ℝ) * (ratioSeq m : ℝ) ≤ (primeSucc m : ℝ) := by
    calc ((m + 1 : ℕ) : ℝ) * (ratioSeq m : ℝ)
        ≤ (largestPrimeFactor m : ℝ) * (ratioSeq m : ℝ) :=
          mul_le_mul_of_nonneg_right hL_ge hr_nn
      _ = (primeSucc m : ℝ) := by exact_mod_cast largestPrimeFactor_mul_ratioSeq m
  have hsucc_le : (primeSucc m : ℝ) ≤ ((m - 1 : ℕ) : ℝ) * S + 1 := by
    rw [primeSucc_def, Nat.cast_add, Nat.cast_one, ← hnth_eq]
    have hS1 : Real.log ((m - 1 : ℕ) : ℝ) + Real.log (Real.log ((m - 1 : ℕ) : ℝ)) ≤ S := by
      dsimp [S]; linarith
    have hm1_mul := mul_le_mul_of_nonneg_left hS1 hm1_pos.le
    linarith
  have hm1_plus : ((m + 1 : ℕ) : ℝ) = ((m - 1 : ℕ) : ℝ) + 2 := by
    push_cast [hm1_eq]; ring
  have hlt_prod : ((m + 1 : ℕ) : ℝ) * (ratioSeq m : ℝ) < ((m + 1 : ℕ) : ℝ) * S := by
    rw [hm1_plus] at hprod ⊢
    nlinarith
  exact lt_of_mul_lt_mul_left hlt_prod (by positivity)

/-- Filtered analytic upper bound: for all $m \ge 6$ with $L_m > m$,
$R_m < \ln m + \ln(\ln m) + 1$. -/
theorem theorem2_ratioSeq_lt {m : ℕ} (hm : 6 ≤ m) (hA : IsA223881 m) :
    (ratioSeq m : ℝ) < Real.log m + Real.log (Real.log m) + 1 :=
  (ratioSeq_lt_log_add_log_log hm hA).trans (by linarith)

/-! ### 3. Section 7: Sieve Upper Bound (Theorem 3) -/

/-- Bounds `unfilteredRatioCount N r` by `Nat.twoStepPrimeCount r (-1) ((p_{N-1} + 1) / r)`. -/
theorem unfilteredRatioCount_le_twoStepPrimeCount (N r : ℕ) (hr : 1 ≤ r) :
    unfilteredRatioCount N r ≤
      Nat.twoStepPrimeCount r (-1) (((oneIndexedPrime (N - 1) + 1 : ℕ) : ℝ) / (r : ℝ)) := by
  classical
  by_cases hN3 : N < 3
  · have hempty : (Finset.Icc 3 N).filter (fun m ↦ ratioSeq m = r) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro m hm
      have := Finset.mem_Icc.mp hm
      omega
    rw [unfilteredRatioCount_def, hempty, Finset.card_empty]
    exact Nat.zero_le _
  have hN3' : 3 ≤ N := by omega
  set y : ℝ := ((oneIndexedPrime (N - 1) + 1 : ℕ) : ℝ) / (r : ℝ)
  rw [unfilteredRatioCount_def, Nat.twoStepPrimeCount_def]
  refine Finset.card_le_card_of_injOn largestPrimeFactor ?_ ?_
  · intro m hm
    rcases Finset.mem_coe.mp hm with hmF
    rcases Finset.mem_filter.mp hmF with ⟨hmI, hrm⟩
    rcases Finset.mem_Icc.mp hmI with ⟨hm3, hmN⟩
    have hL_prime : (largestPrimeFactor m).Prime := prime_largestPrimeFactor m
    have hL_pos : 0 < largestPrimeFactor m := hL_prime.pos
    have hmul : r * largestPrimeFactor m = oneIndexedPrime (m - 1) + 1 := by
      rw [← hrm, ratioSeq_mul_largestPrimeFactor, primeSucc_def]
    have h2step : Nat.IsTwoStepPrime r (-1) (largestPrimeFactor m) := by
      rw [Nat.isTwoStepPrime_iff]
      have hsub_eq : (r : ℤ) * (largestPrimeFactor m : ℤ) + (-1 : ℤ) =
          (oneIndexedPrime (m - 1) : ℤ) := by
        have hmulZ : (r : ℤ) * (largestPrimeFactor m : ℤ) = (oneIndexedPrime (m - 1) : ℤ) + 1 := by
          exact_mod_cast hmul
        linarith
      refine ⟨hL_prime, ?_, ?_⟩
      · rw [hsub_eq]; exact_mod_cast oneIndexedPrime_pos (m - 1)
      · rw [hsub_eq, Int.natAbs_natCast]; exact prime_oneIndexedPrime (m - 1)
    have hp_mono : oneIndexedPrime (m - 1) ≤ oneIndexedPrime (N - 1) := by
      by_cases heq : m = N
      · rw [heq]
      · exact (oneIndexedPrime_strictMonoOn (by omega : 1 ≤ m - 1)
          (by omega : 1 ≤ N - 1) (by omega)).le
    have hL_le_y : (largestPrimeFactor m : ℝ) ≤ y := by
      dsimp [y]
      rw [le_div_iff₀ (by exact_mod_cast hr)]
      have : largestPrimeFactor m * r ≤ oneIndexedPrime (N - 1) + 1 := by
        rw [mul_comm, hmul]; omega
      exact_mod_cast this
    exact Finset.mem_coe.mpr (Finset.mem_filter.mpr
      ⟨Finset.mem_Ioc.mpr ⟨hL_pos, Nat.le_floor hL_le_y⟩, h2step⟩)
  · intro m₁ hm₁ m₂ hm₂ hLeq
    rcases Finset.mem_filter.mp (Finset.mem_coe.mp hm₁) with ⟨hm1I, h1r⟩
    rcases Finset.mem_filter.mp (Finset.mem_coe.mp hm₂) with ⟨hm2I, h2r⟩
    have hp1 : oneIndexedPrime (m₁ - 1) + 1 = r * largestPrimeFactor m₁ := by
      rw [← h1r, ratioSeq_mul_largestPrimeFactor, primeSucc_def]
    have hp2 : oneIndexedPrime (m₂ - 1) + 1 = r * largestPrimeFactor m₂ := by
      rw [← h2r, ratioSeq_mul_largestPrimeFactor, primeSucc_def]
    have hp_eq : oneIndexedPrime (m₁ - 1) = oneIndexedPrime (m₂ - 1) := by
      rw [hLeq] at hp1; omega
    have h1 := (Finset.mem_Icc.mp hm1I).1
    have h2 := (Finset.mem_Icc.mp hm2I).1
    have hm_eq := oneIndexedPrime_injOn
      (show 1 ≤ m₁ - 1 by omega) (show 1 ≤ m₂ - 1 by omega) hp_eq
    omega

/-- For even $r$, $\varphi(2 r) = 2 \varphi(r)$. -/
private lemma totient_two_mul_of_even {r : ℕ} (hr : Even r) :
    (2 * r).totient = 2 * r.totient := by
  obtain ⟨k, rfl⟩ := hr
  rcases eq_or_ne k 0 with rfl | hk
  · simp
  have hcop : Nat.Coprime 2 (2 * k / 2 ^ (2 * k).factorization 2) :=
    Nat.prime_two.coprime_iff_not_dvd.mpr
      (Nat.not_dvd_ordCompl Nat.prime_two (by omega))
  have heq : (k + k) = 2 ^ ((k + k).factorization 2) * ((k + k) / 2 ^ ((k + k).factorization 2)) :=
    (Nat.mul_div_cancel' (Nat.ordProj_dvd (k + k) 2)).symm
  have hk_pos : 0 < (k + k).factorization 2 := by
    rw [← two_mul]
    exact Nat.Prime.factorization_pos_of_dvd Nat.prime_two (by omega) (dvd_mul_right 2 k)
  set e := (k + k).factorization 2
  set u := (k + k) / 2 ^ e
  have h2u : Nat.Coprime 2 u := by
    simpa [e, u, two_mul] using hcop
  have heq2 : 2 * (k + k) = 2 ^ (e + 1) * u := by
    rw [heq, pow_succ', ← mul_assoc]
  have hcop1 : Nat.Coprime (2 ^ e) u := h2u.pow_left e
  have hcop2 : Nat.Coprime (2 ^ (e + 1)) u := h2u.pow_left (e + 1)
  rw [heq2, Nat.totient_mul hcop2, Nat.totient_prime_pow Nat.prime_two (by omega)]
  conv_rhs => rw [heq]
  rw [Nat.totient_mul hcop1, Nat.totient_prime_pow Nat.prime_two hk_pos]
  have hpow : 2 ^ e = 2 * 2 ^ (e - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hk_pos]
    rw [pow_succ']
  rw [Nat.add_sub_cancel, hpow]
  ring

/-- Explicit Brun–Selberg upper bound for fixed even $r \ge 2$ and $N \ge \max(16, r^2)$. -/
theorem unfilteredRatioCount_le_explicit {r N : ℕ} (hr_pos : 2 ≤ r) (hr_even : Even r)
    (hN : max 16 (r ^ 2) ≤ N) :
    (unfilteredRatioCount N r : ℝ) ≤
      (2 : ℝ) ^ 20 * ((r : ℝ) / r.totient) * ((N : ℝ) / ((r.totient : ℝ) * Real.log N)) := by
  have hN16 : 16 ≤ N := (le_max_left 16 (r ^ 2)).trans hN
  have hNr2 : r ^ 2 ≤ N := (le_max_right 16 (r ^ 2)).trans hN
  have hr_pos' : 1 ≤ r := by omega
  have hrR_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
  have hNR_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hphi_pos : (0 : ℝ) < (r.totient : ℝ) := by
    exact_mod_cast Nat.totient_pos.mpr (by omega)
  set y : ℝ := ((oneIndexedPrime (N - 1) + 1 : ℕ) : ℝ) / (r : ℝ)
  have hp_ge : N ≤ oneIndexedPrime (N - 1) := by
    have h := Nat.add_two_le_nth_prime (N - 2)
    rw [oneIndexedPrime_def, show N - 1 - 1 = N - 2 by omega]
    omega
  have hy_ge_sqrt : Real.sqrt N ≤ y := by
    have hr_le_sqrt : (r : ℝ) ≤ Real.sqrt N := by
      calc (r : ℝ) = Real.sqrt ((r : ℝ) ^ 2) := (Real.sqrt_sq hrR_pos.le).symm
        _ ≤ Real.sqrt N := Real.sqrt_le_sqrt (by exact_mod_cast hNr2)
    have hsqrt_pos : 0 < Real.sqrt N := Real.sqrt_pos.mpr hNR_pos
    rw [le_div_iff₀ hrR_pos]
    calc Real.sqrt N * (r : ℝ)
        ≤ Real.sqrt N * Real.sqrt N := mul_le_mul_of_nonneg_left hr_le_sqrt hsqrt_pos.le
      _ = (N : ℝ) := Real.mul_self_sqrt hNR_pos.le
      _ ≤ ((oneIndexedPrime (N - 1) + 1 : ℕ) : ℝ) := by
          exact_mod_cast (by omega : N ≤ oneIndexedPrime (N - 1) + 1)
  have hy_ge3 : 3 ≤ y := by
    have h4 : (4 : ℝ) ≤ Real.sqrt N := by
      calc (4 : ℝ) = Real.sqrt ((4 : ℝ) ^ 2) := (Real.sqrt_sq (by norm_num)).symm
        _ ≤ Real.sqrt N := Real.sqrt_le_sqrt (by exact_mod_cast (by omega : 4 ^ 2 ≤ N))
    linarith
  have hy_pos : 0 < y := by linarith
  have hlogN_pos : 0 < Real.log (N : ℝ) := by
    exact Real.log_pos (by exact_mod_cast (by omega : 1 < N))
  have hlog_y : Real.log (N : ℝ) / 2 ≤ Real.log y := by
    have h1 := Real.log_le_log (Real.sqrt_pos.mpr hNR_pos) hy_ge_sqrt
    rwa [Real.log_sqrt hNR_pos.le] at h1
  have hlog_y_pos : 0 < Real.log y := by linarith
  have hp_ub : ((oneIndexedPrime (N - 1) + 1 : ℕ) : ℝ) ≤
      3 * (N : ℝ) * Real.log (N : ℝ) := by
    have hros := Nat.nth_prime_sub_one_le_mul_log_add_log_log_proved (n := N - 1) (by omega)
    have hnth_eq : Nat.nth Nat.Prime (N - 1 - 1) = oneIndexedPrime (N - 1) := rfl
    have hm1_le : ((N - 1 : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast Nat.sub_le N 1
    have hm1_pos : (0 : ℝ) < ((N - 1 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : 0 < N - 1)
    have hlog_le : Real.log ((N - 1 : ℕ) : ℝ) ≤ Real.log (N : ℝ) :=
      Real.log_le_log hm1_pos hm1_le
    have hlogN1 : 1 ≤ Real.log (N : ℝ) := by
      have hexp : Real.exp 1 ≤ (N : ℝ) := by
        have := Real.exp_one_lt_d9
        exact_mod_cast (by linarith [show (16 : ℝ) ≤ N from by exact_mod_cast hN16])
      exact (Real.le_log_iff_exp_le hNR_pos).mpr hexp
    have hlog_m1_pos : 0 < Real.log ((N - 1 : ℕ) : ℝ) := by
      have h15 : (15 : ℝ) ≤ ((N - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 15 ≤ N - 1)
      exact Real.log_pos (by linarith)
    have hll_nn : 0 ≤ Real.log (Real.log ((N - 1 : ℕ) : ℝ)) := by
      have h15 : (15 : ℝ) ≤ ((N - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 15 ≤ N - 1)
      have hexp : Real.exp 1 ≤ ((N - 1 : ℕ) : ℝ) := by linarith [Real.exp_one_lt_d9]
      exact Real.log_nonneg ((Real.le_log_iff_exp_le hm1_pos).mpr hexp)
    have hll_le : Real.log (Real.log ((N - 1 : ℕ) : ℝ)) ≤ Real.log (N : ℝ) := by
      have hsub := Real.log_le_sub_one_of_pos hlog_m1_pos
      linarith
    have hps_le : (oneIndexedPrime (N - 1) : ℝ) ≤
        2 * (N : ℝ) * Real.log (N : ℝ) := by
      rw [← hnth_eq]
      have hsum_nn : 0 ≤ Real.log ((N - 1 : ℕ) : ℝ) +
          Real.log (Real.log ((N - 1 : ℕ) : ℝ)) := add_nonneg hlog_m1_pos.le hll_nn
      nlinarith [mul_le_mul hm1_le (add_le_add hlog_le hll_le) hsum_nn hNR_pos.le]
    have h1_le : (1 : ℝ) ≤ (N : ℝ) * Real.log (N : ℝ) := by
      have : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ N)
      nlinarith
    push_cast
    linarith
  have hsieve := Nat.twoStepPrimeCount_le (k := r) (r := -1) hr_pos' (by decide) hy_ge3
  simp only [Int.natAbs_neg, Int.natAbs_one, mul_one] at hsieve
  have hE0 : ((2 * r : ℕ) : ℝ) / ((2 * r).totient : ℝ) = (r : ℝ) / (r.totient : ℝ) := by
    rw [totient_two_mul_of_even hr_even]
    push_cast
    field_simp
  rw [hE0] at hsieve
  have hcnt_le : (unfilteredRatioCount N r : ℝ) ≤
      (Nat.twoStepPrimeCount r (-1) y : ℝ) := by
    exact_mod_cast unfilteredRatioCount_le_twoStepPrimeCount N r hr_pos'
  have hy_div_le : y / (Real.log y) ^ 2 ≤
      12 * ((N : ℝ) / ((r : ℝ) * Real.log (N : ℝ))) := by
    have hy_ub : y ≤ 3 * (N : ℝ) * Real.log (N : ℝ) / (r : ℝ) :=
      div_le_div_of_nonneg_right hp_ub hrR_pos.le
    have hlog_sq : (Real.log (N : ℝ)) ^ 2 / 4 ≤ (Real.log y) ^ 2 := by
      have := pow_le_pow_left₀ (by positivity) hlog_y 2
      linarith [show (Real.log (N : ℝ) / 2) ^ 2 = (Real.log (N : ℝ)) ^ 2 / 4 by ring]
    calc y / (Real.log y) ^ 2
        ≤ (3 * (N : ℝ) * Real.log (N : ℝ) / (r : ℝ)) / ((Real.log (N : ℝ)) ^ 2 / 4) :=
          div_le_div₀ (by positivity) hy_ub (by positivity) hlog_sq
      _ = 12 * ((N : ℝ) / ((r : ℝ) * Real.log (N : ℝ))) := by
          field_simp [hrR_pos.ne', hlogN_pos.ne']; ring
  have htot_ge : ((r : ℝ) / (r.totient : ℝ)) *
      ((N : ℝ) / ((r.totient : ℝ) * Real.log (N : ℝ))) =
      ((r : ℝ) / (r.totient : ℝ)) ^ 2 * ((N : ℝ) / ((r : ℝ) * Real.log (N : ℝ))) := by
    field_simp [hrR_pos.ne', hphi_pos.ne', hlogN_pos.ne']
  calc (unfilteredRatioCount N r : ℝ)
      ≤ (Nat.twoStepPrimeCount r (-1) y : ℝ) := hcnt_le
    _ ≤ (2 : ℝ) ^ 16 * ((r : ℝ) / r.totient) ^ 2 * (y / (Real.log y) ^ 2) := hsieve
    _ ≤ (2 : ℝ) ^ 16 * ((r : ℝ) / r.totient) ^ 2 *
          (12 * ((N : ℝ) / ((r : ℝ) * Real.log (N : ℝ)))) :=
        mul_le_mul_of_nonneg_left hy_div_le (by positivity)
    _ = (12 * (2 : ℝ) ^ 16) * (((r : ℝ) / r.totient) *
          ((N : ℝ) / ((r.totient : ℝ) * Real.log (N : ℝ)))) := by
        rw [htot_ge]; ring
    _ ≤ (2 : ℝ) ^ 20 * ((r : ℝ) / r.totient) *
          ((N : ℝ) / ((r.totient : ℝ) * Real.log (N : ℝ))) := by
        have hconst : (12 * (2 : ℝ) ^ 16 : ℝ) ≤ (2 : ℝ) ^ 20 := by norm_num
        rw [mul_assoc (2 ^ 20 : ℝ)]
        exact mul_le_mul_of_nonneg_right hconst (by positivity)

/-- Unfiltered sieve upper bound: for any fixed even integer $r \ge 2$,
$\#\{3 \le m \le N : R_m = r\} \ll \frac{N}{\varphi(r) \log N}$. -/
theorem theorem3_unfiltered_isBigO {r : ℕ} (hr_pos : 2 ≤ r) (hr_even : Even r) :
    (fun N : ℕ ↦ (unfilteredRatioCount N r : ℝ)) =O[atTop]
      (fun N : ℕ ↦ (N : ℝ) / ((r.totient : ℝ) * Real.log N)) := by
  refine IsBigO.of_bound ((2 : ℝ) ^ 20 * ((r : ℝ) / r.totient)) ?_
  filter_upwards [eventually_ge_atTop (max 16 (r ^ 2))] with N hN
  have hN16 : 16 ≤ N := (le_max_left 16 (r ^ 2)).trans hN
  have hlogN : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ N))
  have hrhs_nn : 0 ≤ (N : ℝ) / ((r.totient : ℝ) * Real.log N) := by positivity
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg hrhs_nn]
  exact unfilteredRatioCount_le_explicit hr_pos hr_even hN

/-- Filtered sieve upper bound on $\mathcal{M}(N)$: for any fixed even integer $r \ge 2$,
$\#\{3 \le m \le N : L_m > m,\; R_m = r\} \ll \frac{N}{\varphi(r) \log N}$. -/
theorem theorem3_isBigO {r : ℕ} (hr_pos : 2 ≤ r) (hr_even : Even r) :
    (fun N : ℕ ↦ (ratioCount N r : ℝ)) =O[atTop]
      (fun N : ℕ ↦ (N : ℝ) / ((r.totient : ℝ) * Real.log N)) := by
  have hle : (fun N : ℕ ↦ (ratioCount N r : ℝ)) =O[atTop]
      (fun N : ℕ ↦ (unfilteredRatioCount N r : ℝ)) := by
    refine IsBigO.of_bound 1 (eventually_atTop.mpr ⟨0, fun N _ ↦ ?_⟩)
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (Nat.cast_nonneg _), one_mul]
    exact_mod_cast ratioCount_le_unfilteredRatioCount N r
  exact hle.trans (theorem3_unfiltered_isBigO hr_pos hr_even)

/-! ### 4. Section 9 (Table 1 at $N = 2000000$): Explicit Counterexample for $R_m = 14$ -/

private lemma exp_nat_le_of_base_le {b : ℝ} (n : ℕ) (hb : Real.exp 1 ≤ b) :
    Real.exp (n : ℝ) ≤ b ^ n := by
  rw [← mul_one (n : ℝ), Real.exp_nat_mul]
  exact pow_le_pow_left₀ (Real.exp_pos 1).le hb n

private lemma base_le_exp_nat {b : ℝ} (hb0 : 0 ≤ b) (n : ℕ) (hb : b ≤ Real.exp 1) :
    b ^ n ≤ Real.exp (n : ℝ) := by
  rw [← mul_one (n : ℝ), Real.exp_nat_mul]
  exact pow_le_pow_left₀ hb0 hb n

private lemma psi_div_x_le_of_bounds {x A B c : ℝ} (hx0 : 0 < x)
    (he10 : Real.exp 10 ≤ x)
    (hA : Real.exp (-Real.log x / 2) ≤ A) (hB : Real.exp (-Real.log x) ≤ B)
    (hc : 1 + 3 / 2 * (1 / 50) + 3 / 2 * (1 / 50) ^ 2 + 7 / 2 * (1 + 2 * (1 / 50)) * A +
      ((235 / 10 ^ 11 : ℝ) + (7 / (9 * (1000 : ℝ) ^ 3) + 232 / (1000 : ℝ) ^ 4)) * 102 ^ 3 +
      12 * B + 30 * 49 * B ^ 2 ≤ c) :
    Chebyshev.psi x ≤ c * x := by
  have hL10 : 10 ≤ Real.log x := (Real.le_log_iff_exp_le hx0).mpr he10
  have hmain := Complex.psi_div_x_sub_one_le he10 (η := (1 / 50 : ℝ)) (T1 := (1000 : ℝ))
    (by norm_num) (by norm_num) (by norm_num)
  dsimp only at hmain
  have he7 : (1000 : ℝ) ≤ Real.exp 7 := by
    have hpow := base_le_exp_nat (b := 2718281828 / 1000000000) (by norm_num) 7
      (by linarith [Real.exp_one_gt_d9])
    norm_num at hpow ⊢; linarith
  have he5 : (100 : ℝ) ≤ Real.exp 5 := by
    have hpow := base_le_exp_nat (b := 2718281828 / 1000000000) (by norm_num) 5
      (by linarith [Real.exp_one_gt_d9])
    norm_num at hpow ⊢; linarith
  have hlog1000 : Real.log (1000 : ℝ) ≤ 7 := (Real.log_le_iff_le_exp (by norm_num)).mpr he7
  have hlog100 : Real.log (100 : ℝ) ≤ 5 := (Real.log_le_iff_le_exp (by norm_num)).mpr he5
  have hexp2 : Real.exp (-2 * Real.log x) ≤ B ^ 2 := by
    rw [show Real.exp (-2 * Real.log x) = (Real.exp (-Real.log x)) ^ 2 by
      rw [← Real.exp_nat_mul]; congr 1; push_cast; ring]
    exact pow_le_pow_left₀ (Real.exp_pos _).le hB 2
  have hexp_st : Real.exp (-Real.log x / ((97 / 10 : ℝ) * Real.log 1000)) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    exact div_nonpos_of_nonpos_of_nonneg (by linarith)
      (mul_nonneg (by norm_num) (Real.log_nonneg (by norm_num)))
  have hT1 : 1 / (3 * Real.pi * (1000 : ℝ) ^ 3) *
      (Real.log (1000 / (2 * Real.pi * Real.exp 1)) + 4 / 3) ≤ 7 / (9 * (1000 : ℝ) ^ 3) := by
    have hle100 : (1000 : ℝ) / (2 * Real.pi * Real.exp 1) ≤ 100 := by
      rw [div_le_iff₀ (by positivity)]; nlinarith [Real.pi_gt_three, Real.exp_one_gt_d9]
    have harg : Real.log (1000 / (2 * Real.pi * Real.exp 1)) + 4 / 3 ≤ 7 := by
      linarith [Real.log_le_log (by positivity) hle100]
    have hinv : 1 / (3 * Real.pi * (1000 : ℝ) ^ 3) ≤ 1 / (9 * (1000 : ℝ) ^ 3) :=
      div_le_div_of_nonneg_left zero_le_one (by positivity) (by nlinarith [Real.pi_gt_three])
    calc _ ≤ 1 / (3 * Real.pi * (1000 : ℝ) ^ 3) * 7 :=
          mul_le_mul_of_nonneg_left harg (by positivity)
      _ ≤ 1 / (9 * (1000 : ℝ) ^ 3) * 7 := mul_le_mul_of_nonneg_right hinv (by norm_num)
      _ = 7 / (9 * (1000 : ℝ) ^ 3) := by ring
  have hT2 : (20 * Real.log (1000 : ℝ) + 92) / (1000 : ℝ) ^ 4 ≤ 232 / (1000 : ℝ) ^ 4 :=
    div_le_div_of_nonneg_right (by linarith) (by positivity)
  have htail : 30 * (Real.log (2 / (1 / 50 : ℝ)) + 2) ^ 2 * Real.exp (-2 * Real.log x) ≤
      30 * 49 * B ^ 2 := by
    have hsq : (Real.log (2 / (1 / 50 : ℝ)) + 2) ^ 2 ≤ 49 := by
      rw [show (2 / (1 / 50 : ℝ)) = 100 by norm_num]
      nlinarith [Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 100)]
    linarith [mul_le_mul hsq hexp2 (Real.exp_pos _).le (by norm_num)]
  have hbc :
      ((235 / 10 ^ 11 : ℝ) * Real.exp (-Real.log x / ((97 / 10) * Real.log 1000)) +
        ((1 / (3 * Real.pi * (1000 : ℝ) ^ 3)) *
          (Real.log (1000 / (2 * Real.pi * Real.exp 1)) + 4 / 3) +
          (20 * Real.log 1000 + 92) / (1000 : ℝ) ^ 4)) *
        ((2 + 2 * (1 / 50 : ℝ)) / (1 / 50 : ℝ)) ^ 3 ≤
      ((235 / 10 ^ 11 : ℝ) + (7 / (9 * (1000 : ℝ) ^ 3) + 232 / (1000 : ℝ) ^ 4)) * 102 ^ 3 := by
    rw [show ((2 + 2 * (1 / 50 : ℝ)) / (1 / 50 : ℝ)) ^ 3 = 102 ^ 3 by norm_num]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    linarith [mul_le_mul_of_nonneg_left hexp_st (by positivity : (0 : ℝ) ≤ 235 / 10 ^ 11)]
  exact (div_le_iff₀ hx0).mp (by linarith)

private lemma psi_le_1036_mul_of_ge_25M {x : ℝ} (hx : 25000000 ≤ x) :
    Chebyshev.psi x ≤ (1036 / 1000 : ℝ) * x := by
  have hx0 : 0 < x := by linarith
  have he17 : Real.exp 17 ≤ (25000000 : ℝ) := by
    have hpow := exp_nat_le_of_base_le (b := 2718281829 / 1000000000) 17
      (by linarith [Real.exp_one_lt_d9])
    norm_num at hpow ⊢; linarith
  have he10_le : Real.exp 10 ≤ x :=
    (Real.exp_le_exp.mpr (by norm_num)).trans (he17.trans hx)
  have hL17 : 17 ≤ Real.log x := (Real.le_log_iff_exp_le hx0).mpr (he17.trans hx)
  have he8 : (2980 : ℝ) ≤ Real.exp 8 := by
    have hpow := base_le_exp_nat (b := 2718281828 / 1000000000) (by norm_num) 8
      (by linarith [Real.exp_one_gt_d9])
    norm_num at hpow ⊢; linarith
  have he17_lb : (24000000 : ℝ) ≤ Real.exp 17 := by
    have hpow := base_le_exp_nat (b := 2718281828 / 1000000000) (by norm_num) 17
      (by linarith [Real.exp_one_gt_d9])
    norm_num at hpow ⊢; linarith
  have hA : Real.exp (-Real.log x / 2) ≤ 1 / 2980 := by
    calc Real.exp (-Real.log x / 2) ≤ Real.exp (-8) := Real.exp_le_exp.mpr (by linarith)
      _ = (Real.exp 8)⁻¹ := Real.exp_neg 8
      _ ≤ (2980 : ℝ)⁻¹ := inv_anti₀ (by norm_num) he8
      _ = 1 / 2980 := (one_div _).symm
  have hB : Real.exp (-Real.log x) ≤ 1 / 24000000 := by
    calc Real.exp (-Real.log x) ≤ Real.exp (-17) := Real.exp_le_exp.mpr (by linarith)
      _ = (Real.exp 17)⁻¹ := Real.exp_neg 17
      _ ≤ (24000000 : ℝ)⁻¹ := inv_anti₀ (by norm_num) he17_lb
      _ = 1 / 24000000 := (one_div _).symm
  exact psi_div_x_le_of_bounds hx0 he10_le hA hB (by norm_num)

private lemma psi_le_106_mul_of_ge_25k {x : ℝ} (hx : 25000 ≤ x) :
    Chebyshev.psi x ≤ (106 / 100 : ℝ) * x := by
  have hx0 : 0 < x := by linarith
  have he10 : Real.exp 10 ≤ (22027 : ℝ) := by
    have hpow := exp_nat_le_of_base_le (b := 2718281829 / 1000000000) 10
      (by linarith [Real.exp_one_lt_d9])
    norm_num at hpow ⊢; linarith
  have he10_le : Real.exp 10 ≤ x := by linarith
  have hL10 : 10 ≤ Real.log x := (Real.le_log_iff_exp_le hx0).mpr he10_le
  have he5 : (148 : ℝ) ≤ Real.exp 5 := by
    have hpow := base_le_exp_nat (b := 2718281828 / 1000000000) (by norm_num) 5
      (by linarith [Real.exp_one_gt_d9])
    norm_num at hpow ⊢; linarith
  have he10_lb : (22000 : ℝ) ≤ Real.exp 10 := by
    have hpow := base_le_exp_nat (b := 2718281828 / 1000000000) (by norm_num) 10
      (by linarith [Real.exp_one_gt_d9])
    norm_num at hpow ⊢; linarith
  have hA : Real.exp (-Real.log x / 2) ≤ 1 / 148 := by
    calc Real.exp (-Real.log x / 2) ≤ Real.exp (-5) := Real.exp_le_exp.mpr (by linarith)
      _ = (Real.exp 5)⁻¹ := Real.exp_neg 5
      _ ≤ (148 : ℝ)⁻¹ := inv_anti₀ (by norm_num) he5
      _ = 1 / 148 := (one_div _).symm
  have hB : Real.exp (-Real.log x) ≤ 1 / 22000 := by
    calc Real.exp (-Real.log x) ≤ Real.exp (-10) := Real.exp_le_exp.mpr (by linarith)
      _ = (Real.exp 10)⁻¹ := Real.exp_neg 10
      _ ≤ (22000 : ℝ)⁻¹ := inv_anti₀ (by norm_num) he10_lb
      _ = 1 / 22000 := (one_div _).symm
  exact psi_div_x_le_of_bounds hx0 he10_le hA hB (by norm_num)

private lemma integral_one_div_log_sq_le_F_25M {a b : ℝ} (ha : 25000 ≤ a) (hab : a ≤ b) :
    ∫ t in a..b, 1 / Real.log t ^ 2 ≤
      (b / Real.log b ^ 2 + 3 * b / Real.log b ^ 3) -
      (a / Real.log a ^ 2 + 3 * a / Real.log a ^ 3) := by
  let F : ℝ → ℝ := fun t ↦ t / Real.log t ^ 2 + 3 * t / Real.log t ^ 3
  let g : ℝ → ℝ := fun t ↦ 1 / Real.log t ^ 2 + (Real.log t - 9) / Real.log t ^ 4
  have he9 : Real.exp 9 ≤ 25000 := by
    have hpow := exp_nat_le_of_base_le (b := 2718281829 / 1000000000) 9
      (by linarith [Real.exp_one_lt_d9])
    norm_num at hpow ⊢; linarith
  have hlog25k : (9 : ℝ) ≤ Real.log 25000 :=
    (Real.le_log_iff_exp_le (by norm_num)).mpr he9
  have hlog_ge : ∀ t : ℝ, a ≤ t → 9 ≤ Real.log t := fun t ht ↦
    hlog25k.trans (Real.log_le_log (by norm_num) (by linarith))
  have hderiv : ∀ t ∈ Set.uIcc a b, HasDerivAt F (g t) t := fun t ht ↦ by
    rw [Set.uIcc_of_le hab] at ht
    have ht_pos : 0 < t := by linarith [ht.1]
    have hlog_ne : Real.log t ≠ 0 := (lt_of_lt_of_le (by norm_num) (hlog_ge t ht.1)).ne'
    have hdlog := Real.hasDerivAt_log ht_pos.ne'
    refine (((hasDerivAt_id t).div (hdlog.pow 2) (pow_ne_zero 2 hlog_ne)).add
      (((hasDerivAt_id t).const_mul 3).div (hdlog.pow 3) (pow_ne_zero 3 hlog_ne))).congr_deriv ?_
    simp only [g, id_eq, Pi.pow_apply]; field_simp [ht_pos.ne', hlog_ne]; ring
  have hg_cont : ContinuousOn g (Set.uIcc a b) := fun t ht ↦ by
    rw [Set.uIcc_of_le hab] at ht
    have ht_pos : 0 < t := by linarith [ht.1]
    have hlog_ne : Real.log t ≠ 0 := (lt_of_lt_of_le (by norm_num) (hlog_ge t ht.1)).ne'
    exact ContinuousAt.continuousWithinAt (by fun_prop (disch := positivity))
  rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hg_cont.intervalIntegrable]
  refine intervalIntegral.integral_mono_on hab
    (Chebyshev.intervalIntegrable_one_div_log_sq (by linarith) (by linarith))
    hg_cont.intervalIntegrable fun t ht ↦ ?_
  have hnn : 0 ≤ (Real.log t - 9) / Real.log t ^ 4 :=
    div_nonneg (by linarith [hlog_ge t ht.1]) (by positivity)
  simp only [g]; linarith

private lemma primeCounting_le_1999999_of_le_29149777 {n : ℕ}
    (hn_lo : 25000000 ≤ n) (hn_hi : n ≤ 29149777) :
    n.primeCounting ≤ 1999999 := by
  set x : ℝ := (n : ℝ)
  have hx : 25000000 ≤ x := by dsimp [x]; exact_mod_cast hn_lo
  have hx_hi : x ≤ 29149777 := by dsimp [x]; exact_mod_cast hn_hi
  have hx_pos : 0 < x := by linarith
  have habel := Chebyshev.primeCounting_eq_theta_div_log_add_integral (by linarith : 2 ≤ x)
  have hint_all : ∀ a b : ℝ, 2 ≤ a → a ≤ b → b ≤ x →
      IntervalIntegrable (fun t ↦ Chebyshev.theta t / (t * Real.log t ^ 2))
        MeasureTheory.volume a b :=
    fun a b ha hab hbx ↦ (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mpr
      ((Chebyshev.integrableOn_theta_div_id_mul_log_sq x).mono_set
        (Set.Ioc_subset_Icc_self.trans (Set.Icc_subset_Icc ha hbx)))
  have hsplit : ∫ t in (2 : ℝ)..x, Chebyshev.theta t / (t * Real.log t ^ 2) =
      (∫ t in (2 : ℝ)..25000, Chebyshev.theta t / (t * Real.log t ^ 2)) +
      (∫ t in (25000 : ℝ)..25000000, Chebyshev.theta t / (t * Real.log t ^ 2)) +
      (∫ t in (25000000 : ℝ)..x, Chebyshev.theta t / (t * Real.log t ^ 2)) := by
    rw [← intervalIntegral.integral_add_adjacent_intervals
        (hint_all 2 25000000 le_rfl (by norm_num) hx)
        (hint_all 25000000 x (by norm_num) hx le_rfl),
      ← intervalIntegral.integral_add_adjacent_intervals
        (hint_all 2 25000 le_rfl (by norm_num) (by linarith))
        (hint_all 25000 25000000 (by norm_num) (by norm_num) hx)]
  have hI_bd : ∀ (a b C : ℝ), 2 ≤ a → a ≤ b → b ≤ x →
      (∀ t ∈ Set.Icc a b, Chebyshev.theta t ≤ C * t) →
      ∫ t in a..b, Chebyshev.theta t / (t * Real.log t ^ 2) ≤
        C * ∫ t in a..b, 1 / Real.log t ^ 2 := fun a b C ha hab hbx hth ↦ by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on hab (hint_all a b ha hab hbx)
      ((Chebyshev.intervalIntegrable_one_div_log_sq (by linarith) (by linarith)).const_mul C)
      fun t ht ↦ ?_
    have ht_pos : 0 < t := by linarith [ht.1]
    calc Chebyshev.theta t / (t * Real.log t ^ 2)
        ≤ (C * t) / (t * Real.log t ^ 2) := div_le_div_of_nonneg_right (hth t ht) (by positivity)
      _ = C * (1 / Real.log t ^ 2) := by field_simp [ht_pos.ne']
  have hI1 := hI_bd 2 25000 (Real.log 3) le_rfl (by norm_num) (by linarith)
    fun t ht ↦ Chebyshev.theta_le_log_three_mul (by linarith [ht.1])
  have hI2 := hI_bd 25000 25000000 (106 / 100) (by norm_num) (by norm_num) hx
    fun t ht ↦ (Chebyshev.theta_le_psi t).trans (psi_le_106_mul_of_ge_25k ht.1)
  have hI3 := hI_bd 25000000 x (1036 / 1000) (by norm_num) hx le_rfl
    fun t ht ↦ (Chebyshev.theta_le_psi t).trans (psi_le_1036_mul_of_ge_25M ht.1)
  have hJ1 : ∫ t in (2 : ℝ)..25000, 1 / Real.log t ^ 2 ≤ 1200 := by
    have hpiece : ∀ a b c : ℝ, 1 < a → a ≤ b → 0 < c → c ≤ Real.log a →
        ∫ t in a..b, 1 / Real.log t ^ 2 ≤ (b - a) / c ^ 2 := fun a b c ha hab hc hca ↦ by
      have hlog_pos : 0 < Real.log a := Real.log_pos ha
      calc ∫ t in a..b, 1 / Real.log t ^ 2
          ≤ ∫ _ in a..b, 1 / Real.log a ^ 2 :=
            intervalIntegral.integral_mono_on hab
              (Chebyshev.intervalIntegrable_one_div_log_sq ha (lt_of_lt_of_le ha hab))
              intervalIntegrable_const fun t ht ↦
              div_le_div_of_nonneg_left zero_le_one (sq_pos_of_pos hlog_pos)
                (pow_le_pow_left₀ hlog_pos.le (Real.log_le_log (by linarith) ht.1) 2)
        _ = (b - a) / Real.log a ^ 2 := by
            rw [intervalIntegral.integral_const, smul_eq_mul, mul_one_div]
        _ ≤ (b - a) / c ^ 2 :=
            div_le_div_of_nonneg_left (by linarith) (sq_pos_of_pos hc)
              (pow_le_pow_left₀ hc.le hca 2)
    have hi := fun (a b : ℝ) (ha : 1 < a) (hb : 1 < b) ↦
      Chebyshev.intervalIntegrable_one_div_log_sq ha hb
    have hs1 : ∫ t in (2 : ℝ)..25000, 1 / Real.log t ^ 2 =
        (∫ t in (2 : ℝ)..16, 1 / Real.log t ^ 2) + (∫ t in (16 : ℝ)..256, 1 / Real.log t ^ 2) +
        (∫ t in (256 : ℝ)..25000, 1 / Real.log t ^ 2) := by
      rw [← intervalIntegral.integral_add_adjacent_intervals
          (hi 2 256 (by norm_num) (by norm_num)) (hi 256 25000 (by norm_num) (by norm_num)),
        ← intervalIntegral.integral_add_adjacent_intervals
          (hi 2 16 (by norm_num) (by norm_num)) (hi 16 256 (by norm_num) (by norm_num))]
    have hlog16 : (277 / 100 : ℝ) ≤ Real.log 16 := by
      rw [show (16 : ℝ) = (2 : ℝ) ^ (4 : ℕ) by norm_num, Real.log_pow]
      linarith [Real.log_two_gt_d9]
    have hlog256 : (554 / 100 : ℝ) ≤ Real.log 256 := by
      rw [show (256 : ℝ) = (2 : ℝ) ^ (8 : ℕ) by norm_num, Real.log_pow]
      linarith [Real.log_two_gt_d9]
    have d1 := hpiece 2 16 (693 / 1000) (by norm_num) (by norm_num) (by norm_num)
      (by linarith [Real.log_two_gt_d9])
    have d2 := hpiece 16 256 (277 / 100) (by norm_num) (by norm_num) (by norm_num) hlog16
    have d3 := hpiece 256 25000 (554 / 100) (by norm_num) (by norm_num) (by norm_num) hlog256
    linarith
  have hlog3_le : Real.log 3 ≤ 11 / 10 := by
    have hpow : (3 : ℝ) ^ (10 : ℕ) ≤ Real.exp ((11 : ℕ) : ℝ) := by
      have h1 : (3 : ℝ) ^ (10 : ℕ) ≤ (2718281828 / 1000000000 : ℝ) ^ (11 : ℕ) := by norm_num
      exact h1.trans (base_le_exp_nat (by norm_num) 11 (by linarith [Real.exp_one_gt_d9]))
    have hlog_pow : 10 * Real.log 3 ≤ 11 := by
      have h := (Real.log_le_iff_le_exp (by positivity)).mpr hpow
      rwa [Real.log_pow, Nat.cast_ofNat] at h
    linarith
  have hJ2 := integral_one_div_log_sq_le_F_25M (a := 25000) (b := 25000000) le_rfl (by norm_num)
  have hJ3 := integral_one_div_log_sq_le_F_25M (a := 25000000) (b := x) (by norm_num) hx
  have he17 : Real.exp 17 ≤ (25000000 : ℝ) := by
    have hpow := exp_nat_le_of_base_le (b := 2718281829 / 1000000000) 17
      (by linarith [Real.exp_one_lt_d9])
    norm_num at hpow ⊢; linarith
  have hlog25M : (17 : ℝ) ≤ Real.log 25000000 := (Real.le_log_iff_exp_le (by norm_num)).mpr he17
  have hlogx : (17 : ℝ) ≤ Real.log x := hlog25M.trans (Real.log_le_log (by norm_num) hx)
  have hF_mono : ∀ (t u v : ℝ), 0 ≤ t → 0 < u → u ≤ v →
      t / v ^ 2 + 3 * t / v ^ 3 ≤ t / u ^ 2 + 3 * t / u ^ 3 := fun t u v ht hu huv ↦
    add_le_add (div_le_div_of_nonneg_left ht (pow_pos hu 2) (pow_le_pow_left₀ hu.le huv 2))
      (div_le_div_of_nonneg_left (by linarith) (pow_pos hu 3) (pow_le_pow_left₀ hu.le huv 3))
  have hF25M_le : (25000000 : ℝ) / Real.log 25000000 ^ 2 +
      3 * 25000000 / Real.log 25000000 ^ 3 ≤ 25000000 / 17 ^ 2 + 3 * 25000000 / 17 ^ 3 :=
    hF_mono 25000000 17 (Real.log 25000000) (by norm_num) (by norm_num) hlog25M
  have hFx_le : x / Real.log x ^ 2 + 3 * x / Real.log x ^ 3 ≤ x / 17 ^ 2 + 3 * x / 17 ^ 3 :=
    hF_mono x 17 (Real.log x) hx_pos.le (by norm_num) hlogx
  have hF25k_nn : 0 ≤ (25000 : ℝ) / Real.log 25000 ^ 2 + 3 * 25000 / Real.log 25000 ^ 3 :=
    by positivity
  have hF25M_nn : 0 ≤ (25000000 : ℝ) / Real.log 25000000 ^ 2 +
      3 * 25000000 / Real.log 25000000 ^ 3 := by positivity
  have hth_x : Chebyshev.theta x / Real.log x ≤ (1036 / 1000 : ℝ) * x / 17 := by
    have h1 := (Chebyshev.theta_le_psi x).trans (psi_le_1036_mul_of_ge_25M hx)
    calc Chebyshev.theta x / Real.log x
        ≤ ((1036 / 1000 : ℝ) * x) / Real.log x :=
          div_le_div_of_nonneg_right h1 (by linarith)
      _ ≤ ((1036 / 1000 : ℝ) * x) / 17 :=
          div_le_div_of_nonneg_left (by positivity) (by norm_num) hlogx
  have hm1 : Real.log 3 * ∫ t in (2 : ℝ)..25000, 1 / Real.log t ^ 2 ≤ 1320 := by
    have h1 := mul_le_mul hlog3_le hJ1
      (intervalIntegral.integral_nonneg (by norm_num) fun t _ ↦ by positivity) (by norm_num)
    linarith
  have hm2 : (106 / 100 : ℝ) * ∫ t in (25000 : ℝ)..25000000, 1 / Real.log t ^ 2 ≤
      (106 / 100 : ℝ) * (25000000 / 17 ^ 2 + 3 * 25000000 / 17 ^ 3) := by
    have : ∫ t in (25000 : ℝ)..25000000, 1 / Real.log t ^ 2 ≤
        25000000 / 17 ^ 2 + 3 * 25000000 / 17 ^ 3 := by linarith
    exact mul_le_mul_of_nonneg_left this (by norm_num)
  have hm3 : (1036 / 1000 : ℝ) * ∫ t in (25000000 : ℝ)..x, 1 / Real.log t ^ 2 ≤
      (1036 / 1000 : ℝ) * (x / 17 ^ 2 + 3 * x / 17 ^ 3) := by
    have : ∫ t in (25000000 : ℝ)..x, 1 / Real.log t ^ 2 ≤ x / 17 ^ 2 + 3 * x / 17 ^ 3 := by
      linarith
    exact mul_le_mul_of_nonneg_left this (by norm_num)
  have hpi_real : ((Nat.floor x).primeCounting : ℝ) ≤ 1999999 := by
    rw [habel, hsplit]
    linarith
  rw [Nat.floor_natCast] at hpi_real
  exact_mod_cast hpi_real

private lemma prime_2057701 : Nat.Prime 2057701 := by norm_num

private lemma prime_28807813 : Nat.Prime 28807813 := by norm_num

private lemma prime_2082127 : Nat.Prime 2082127 := by norm_num

private lemma prime_29149777 : Nat.Prime 29149777 := by norm_num

private lemma witness_14_mem {L q : ℕ} (hL : L.Prime) (hq : q.Prime) (hL_gt : 2000000 < L)
    (hq_eq : q + 1 = 14 * L) (hq_lo : 25000000 ≤ q) (hq_hi : q ≤ 29149777) :
    let m := q.primeCounting + 1
    3 ≤ m ∧ m ≤ 2000000 ∧ IsA223881 m ∧ ratioSeq m = 14 := by
  intro m
  have hm3 : 3 ≤ m := by
    have h3 : 3 ≤ q.primeCounting := by
      have : (5 : ℕ).primeCounting ≤ q.primeCounting := Nat.monotone_primeCounting (by omega)
      have h5 : (5 : ℕ).primeCounting = 3 := by decide
      omega
    omega
  have hm_le : m ≤ 2000000 := by
    have hle := primeCounting_le_1999999_of_le_29149777 hq_lo hq_hi
    omega
  have hp_eq : oneIndexedPrime (m - 1) = q := by
    rw [show m - 1 = q.primeCounting by omega]
    exact oneIndexedPrime_primeCounting hq
  have hsucc : primeSucc m = 14 * L := by
    rw [primeSucc_def, hp_eq, hq_eq]
  have hLR := largestPrimeFactor_and_ratioSeq_of_mul hL hsucc fun p hp hd ↦ by
    have := Nat.le_of_dvd (by decide) hd
    omega
  have hA : IsA223881 m := by
    rw [isA223881_iff, hLR.1]
    omega
  exact ⟨hm3, hm_le, hA, hLR.2⟩

/-- Lower bound witnessing at least $2$ indices $m \in [3, 2000000]$ with $L_m > m$ and
$R_m = 14$, refuting a reported count of $1$ up to $2000000$. -/
theorem table1_count_14_counterexample : 2 ≤ ratioCount 2000000 14 := by
  classical
  obtain ⟨m₁, hm1_def⟩ : ∃ m₁, m₁ = (28807813 : ℕ).primeCounting + 1 := ⟨_, rfl⟩
  obtain ⟨m₂, hm2_def⟩ : ∃ m₂, m₂ = (29149777 : ℕ).primeCounting + 1 := ⟨_, rfl⟩
  have hw1 : 3 ≤ m₁ ∧ m₁ ≤ 2000000 ∧ IsA223881 m₁ ∧ ratioSeq m₁ = 14 := by
    rw [hm1_def]
    exact witness_14_mem prime_2057701 prime_28807813 (by decide) (by norm_num)
      (by decide) (by decide)
  have hw2 : 3 ≤ m₂ ∧ m₂ ≤ 2000000 ∧ IsA223881 m₂ ∧ ratioSeq m₂ = 14 := by
    rw [hm2_def]
    exact witness_14_mem prime_2082127 prime_29149777 (by decide) (by norm_num)
      (by decide) (by decide)
  have hne : m₁ ≠ m₂ := by
    intro heq
    have hq1 : oneIndexedPrime (m₁ - 1) = 28807813 := by
      rw [show m₁ - 1 = (28807813 : ℕ).primeCounting by omega]
      exact oneIndexedPrime_primeCounting prime_28807813
    have hq2 : oneIndexedPrime (m₂ - 1) = 29149777 := by
      rw [show m₂ - 1 = (29149777 : ℕ).primeCounting by omega]
      exact oneIndexedPrime_primeCounting prime_29149777
    rw [heq, hq2] at hq1
    omega
  rw [ratioCount_eq_card]
  have hcard_eq :
      (@Finset.filter ℕ (fun m ↦ IsA223881 m ∧ ratioSeq m = 14)
        (Classical.decPred _) (Finset.Icc 3 2000000)).card =
      ((Finset.Icc 3 2000000).filter (fun m ↦ IsA223881 m ∧ ratioSeq m = 14)).card := by
    congr!
  rw [hcard_eq]
  have hpair : ({m₁, m₂} : Finset ℕ) ⊆
      (Finset.Icc 3 2000000).filter (fun m ↦ IsA223881 m ∧ ratioSeq m = 14) := by
    intro m hm
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    simp only [Finset.mem_filter, Finset.mem_Icc]
    rcases hm with rfl | rfl
    · exact ⟨⟨hw1.1, hw1.2.1⟩, hw1.2.2⟩
    · exact ⟨⟨hw2.1, hw2.2.1⟩, hw2.2.2⟩
  calc 2 = ({m₁, m₂} : Finset ℕ).card := (Finset.card_pair hne).symm
    _ ≤ ((Finset.Icc 3 2000000).filter (fun m ↦ IsA223881 m ∧ ratioSeq m = 14)).card :=
      Finset.card_le_card hpair

/-- Non-unit count of $R_m = 14$ in $\mathcal{M}(2000000)$: `ratioCount 2000000 14 ≠ 1`. -/
theorem ratioCount_2000000_14_ne_one : ratioCount 2000000 14 ≠ 1 := by
  have h := table1_count_14_counterexample
  omega

end Papers.arxiv_2605_08256
