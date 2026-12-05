module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antonio J. Durán, Mario Pérez, Juan L.
   Varona, "Zeros of GKP sequences of polynomials", arXiv:2607.06578 (v1),
   https://arxiv.org/abs/2607.06578. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_06578.LinearCombinationsOperators
public import Papers.arxiv_2607_06578.ConstantParameters
public import Mathlib.Basic.Complex.Basic

import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Newton's Real-Root Inequality, Non-Real Zeros for Double-Root `P(x)`, and Section 6.2 Conjecture

Formalizes Lemma 6.4 (`GKP-pol-para-arxiv.tex`, lines 1372–1378) and states the open Conjecture
from Section 6.2 (`GKP-pol-para-arxiv.tex`, lines 1382–1384) of Durán, Pérez, and Varona:
when `|v| + u < 0` and `P(x) = (x - u - v + 2l)^2` with `l ≥ 1` (which violates the non-vanishing
condition `P(u + v - 2l) ≠ 0`), the linear combination
`q_n^{v, u}(x) = \sum_{j=0}^2 \gamma_j s_{n-j}^{v, u}(2x + 1)` has exact degree `n`, `n - 2`
simple real zeros, and always two non-real zeros for every `n ≥ 2`. Also formalizes the Section
6.2 open conjecture (`GkpLinCombConjecture`) as a named `Prop` predicate and provides a
counterexample showing why `P(±(u + v - 2l)) ≠ 0` in the printed conjecture must be replaced by
`P(u + v - 2l) ≠ 0 ∧ P(-u + v + 2l) ≠ 0`.

## Main declarations

* `coeff_sq_ge_mul_of_allRealSimpleZeros`: Newton's real-root coefficient inequality
  `a_j^2 ≥ a_{j-1} a_{j+1}` for any polynomial `p ∈ ℝ[X]` with only simple real zeros.
* `doubleRootGamma`: coefficient sequence `γ_0 = 1`, `γ_1 = -2(u + v - 2l)`,
  `γ_2 = (u + v - 2l)^2` corresponding to `P(x) = (x - u - v + 2l)^2`.
* `gkpLinComb_doubleRoot_card_realZeroSet_eq_sub_two`: Lemma 6.4: for `|v| + u < 0`, `l ≥ 1`, and
  all `n ≥ 2`, `q_n^{v, u}` has degree `n`, `q_n^{v, u}.roots.Nodup`, `n - 2` real zeros, and
  two strictly non-real complex zeros.
* `GkpLinCombConjecture`, `gkpLinCombConjecture_def`: Section 6.2 open conjecture as a `Prop`.
* `gkpLinCombConjecture_printed_sign_counterexample`: counterexample refuting the printed
  `P(±(u + v - 2l)) ≠ 0` sign in the Section 6.2 Conjecture.

## Source correspondence

* `GKP-pol-para-arxiv.tex`: Lemma 6.4 (lines 1372–1378) and
  Conjecture (lines 1382–1384).

## Formalization notes

* In `arXiv:2607.06578v1` (lines 1382–1384), the Conjecture writes `P(±(u + v - 2l)) ≠ 0` and
  `q_n^{u, v}` instead of `P(u + v - 2l) ≠ 0 ∧ P(-u + v + 2l) ≠ 0` and `q_n^{v, u}`;
  `gkpLinCombConjecture_printed_sign_counterexample` refutes the printed `P(±(u + v - 2l)) ≠ 0`
  condition via reflection and Lemma 6.4.
-/

@[expose] public section

noncomputable section

open Polynomial Finset Filter Topology

namespace Papers.arxiv_2607_06578

section NewtonRealRootInequality

private lemma natDegree_derivative_of_pos {p : ℝ[X]} (hp : p ≠ 0) (hd : 1 ≤ p.natDegree) :
    p.derivative.natDegree = p.natDegree - 1 := by
  refine le_antisymm (Nat.le_sub_one_of_lt (natDegree_derivative_lt (by omega))) ?_
  refine le_natDegree_of_ne_zero ?_
  rw [coeff_derivative, Nat.sub_add_cancel hd, Nat.cast_sub hd, Nat.cast_one, sub_add_cancel]
  have hd_ne : (p.natDegree : ℝ) ≠ 0 := by positivity
  exact mul_ne_zero (leadingCoeff_ne_zero.mpr hp) hd_ne

private lemma allRealSimpleZeros_derivative {p : ℝ[X]} (hp : AllRealSimpleZeros p)
    (hd : 1 ≤ p.natDegree) :
    p.derivative.natDegree = p.natDegree - 1 ∧ AllRealSimpleZeros p.derivative := by
  have hp_ne : p ≠ 0 := hp.1
  have hdeg : p.derivative.natDegree = p.natDegree - 1 := natDegree_derivative_of_pos hp_ne hd
  have hdp_ne : p.derivative ≠ 0 := by
    intro hz; rw [hz, natDegree_zero] at hdeg
    rcases eq_or_lt_of_le hd with hd1 | hd2
    · obtain ⟨_, hcard⟩ := allRealSimpleZeros_iff_card_eq_natDegree.mp hp
      rw [← hd1] at hcard
      have hmem := orderEmbOfFin_mem (realZeroSet p) hcard ⟨0, by omega⟩
      have hroot : p.eval ((realZeroSet p).orderEmbOfFin hcard ⟨0, by omega⟩) = 0 :=
        (mem_realZeroSet_iff hp_ne).mp hmem
      have hlin := p.eq_X_add_C_of_natDegree_le_one (by omega)
      have hc1 : p.coeff 1 = 0 := by
        have := congrArg (fun q : ℝ[X] ↦ q.derivative.coeff 0) hlin
        rw [hz] at this; simpa using this.symm
      have hroot' : (C (p.coeff 1) * X + C (p.coeff 0)).eval
          ((realZeroSet p).orderEmbOfFin hcard ⟨0, by omega⟩) = 0 := by
        simpa [← hlin] using hroot
      simp only [hc1, eval_add, eval_mul, eval_C, zero_mul, zero_add] at hroot'
      have hp0 : p = 0 := by
        rw [hlin, hc1, hroot']
        simp only [map_zero, zero_mul, add_zero]
      exact hp_ne hp0
    · omega
  refine ⟨hdeg, ?_⟩
  obtain ⟨_, hcard⟩ := allRealSimpleZeros_iff_card_eq_natDegree.mp hp
  set d := p.natDegree
  set E : Fin d ↪o ℝ := (realZeroSet p).orderEmbOfFin hcard
  have hex : ∀ k : Fin (d - 1),
      ∃ c ∈ Set.Ioo (E ⟨k.1, by omega⟩) (E ⟨k.1 + 1, by omega⟩), p.derivative.eval c = 0 := by
    intro k
    have hlt : E ⟨k.1, by omega⟩ < E ⟨k.1 + 1, by omega⟩ :=
      E.strictMono (Fin.mk_lt_mk.mpr (Nat.lt_succ_self k.1))
    have hev1 : p.eval (E ⟨k.1, by omega⟩) = 0 :=
      (mem_realZeroSet_iff hp_ne).mp (orderEmbOfFin_mem (realZeroSet p) hcard _)
    have hev2 : p.eval (E ⟨k.1 + 1, by omega⟩) = 0 :=
      (mem_realZeroSet_iff hp_ne).mp (orderEmbOfFin_mem (realZeroSet p) hcard _)
    obtain ⟨c, hc_mem, hc_der⟩ :=
      exists_deriv_eq_zero hlt (fun x _ ↦ (p.hasDerivAt x).continuousAt.continuousWithinAt)
        (hev1.trans hev2.symm)
    rw [(p.hasDerivAt c).deriv] at hc_der
    exact ⟨c, hc_mem, hc_der⟩
  choose c hc_mem hc_eval using hex
  have hc_sm : StrictMono c := fun i j hij ↦ by
    have hle := E.monotone
      (show (⟨i.1 + 1, by omega⟩ : Fin d) ≤ ⟨j.1, by omega⟩ from Fin.mk_le_mk.mpr (by omega))
    linarith [(hc_mem i).2, (hc_mem j).1]
  have hsub : Finset.univ.image c ⊆ realZeroSet p.derivative := by
    intro x hx; obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hx
    exact (mem_realZeroSet_iff hdp_ne).mpr (hc_eval k)
  have hle_deg : (realZeroSet p.derivative).card ≤ p.derivative.natDegree := by
    rw [realZeroSet_def]; exact (Multiset.toFinset_card_le _).trans (Polynomial.card_roots' _)
  have hge_deg : d - 1 ≤ (realZeroSet p.derivative).card := by
    calc d - 1 = (Finset.univ.image c).card := by
          rw [Finset.card_image_of_injective _ hc_sm.injective, Finset.card_univ, Fintype.card_fin]
      _ ≤ (realZeroSet p.derivative).card := Finset.card_le_card hsub
  exact allRealSimpleZeros_iff_card_eq_natDegree.mpr ⟨hdp_ne, by omega⟩

private lemma allRealSimpleZeros_reverse {p : ℝ[X]} (hp : AllRealSimpleZeros p)
    (hc0 : p.coeff 0 ≠ 0) :
    p.reverse.natDegree = p.natDegree ∧ AllRealSimpleZeros p.reverse := by
  have hp_ne : p ≠ 0 := hp.1
  have hrev_ne : p.reverse ≠ 0 := mt reverse_eq_zero.mp hp_ne
  have htrail : p.natTrailingDegree = 0 :=
    Nat.eq_zero_of_le_zero (natTrailingDegree_le_of_ne_zero hc0)
  have hrev_deg : p.reverse.natDegree = p.natDegree := by rw [reverse_natDegree, htrail, tsub_zero]
  refine ⟨hrev_deg, ?_⟩
  obtain ⟨_, hcard⟩ := allRealSimpleZeros_iff_card_eq_natDegree.mp hp
  have hsub : (realZeroSet p).image (fun x : ℝ ↦ x⁻¹) ⊆ realZeroSet p.reverse := by
    intro y hy; obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hy
    have hr_eval : p.eval r = 0 := (mem_realZeroSet_iff hp_ne).mp hr
    have hr0 : r ≠ 0 := by
      rintro rfl; rw [← coeff_zero_eq_eval_zero] at hr_eval; exact hc0 hr_eval
    have : Invertible r := invertibleOfNonzero hr0
    refine (mem_realZeroSet_iff hrev_ne).mpr ?_
    rw [← invOf_eq_inv r]
    change eval₂ (RingHom.id ℝ) (⅟r) p.reverse = 0
    rw [eval₂_reverse_eq_zero_iff]
    exact hr_eval
  have hle_deg : (realZeroSet p.reverse).card ≤ p.reverse.natDegree := by
    rw [realZeroSet_def]; exact (Multiset.toFinset_card_le _).trans (Polynomial.card_roots' _)
  have hge_deg : p.natDegree ≤ (realZeroSet p.reverse).card := by
    calc p.natDegree = ((realZeroSet p).image (fun x : ℝ ↦ x⁻¹)).card := by
          rw [Finset.card_image_of_injective _ inv_injective, hcard]
      _ ≤ (realZeroSet p.reverse).card := Finset.card_le_card hsub
  exact allRealSimpleZeros_iff_card_eq_natDegree.mpr ⟨hrev_ne, by omega⟩

private lemma newton_weighted_coeff_sq_ge :
    ∀ (d : ℕ) (p : ℝ[X]), p.natDegree = d → AllRealSimpleZeros p →
      ∀ j : ℕ, 1 ≤ j → j + 1 ≤ d →
        (((j + 1 : ℕ) : ℝ) * ((d - j + 1 : ℕ) : ℝ)) * (p.coeff (j - 1) * p.coeff (j + 1)) ≤
          ((j : ℝ) * ((d - j : ℕ) : ℝ)) * (p.coeff j) ^ 2 := by
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro p hd hp j hj1 hjd
    have hp_ne : p ≠ 0 := hp.1
    by_cases hd2 : d = 2
    · subst hd2
      have hj_eq : j = 1 := by omega
      subst hj_eq
      obtain ⟨_, hcard⟩ := allRealSimpleZeros_iff_card_eq_natDegree.mp hp
      rw [hd] at hcard
      set E : Fin 2 ↪o ℝ := (realZeroSet p).orderEmbOfFin hcard
      set r₀ : ℝ := E ⟨0, by omega⟩
      set r₁ : ℝ := E ⟨1, by omega⟩
      have hr01 : r₀ < r₁ := E.strictMono (Fin.mk_lt_mk.mpr (by omega))
      have hev0 : p.eval r₀ = 0 :=
        (mem_realZeroSet_iff hp_ne).mp (orderEmbOfFin_mem (realZeroSet p) hcard ⟨0, by omega⟩)
      have hev1 : p.eval r₁ = 0 :=
        (mem_realZeroSet_iff hp_ne).mp (orderEmbOfFin_mem (realZeroSet p) hcard ⟨1, by omega⟩)
      have hp_eq : p = C (p.coeff 0) + C (p.coeff 1) * X + C (p.coeff 2) * X ^ 2 := by
        nth_rw 1 [p.as_sum_range' 3 (by omega)]
        rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
        simp only [← C_mul_X_pow_eq_monomial, pow_zero, mul_one, pow_one]
      have hq0 : p.coeff 0 + p.coeff 1 * r₀ + p.coeff 2 * r₀ ^ 2 = 0 := by
        have := congrArg (fun q : ℝ[X] ↦ q.eval r₀) hp_eq; simpa [hev0] using this.symm
      have hq1 : p.coeff 0 + p.coeff 1 * r₁ + p.coeff 2 * r₁ ^ 2 = 0 := by
        have := congrArg (fun q : ℝ[X] ↦ q.eval r₁) hp_eq; simpa [hev1] using this.symm
      have hsub : (r₁ - r₀) * (p.coeff 1 + p.coeff 2 * (r₀ + r₁)) = 0 := by
        linear_combination hq1 - hq0
      have hc1 : p.coeff 1 = -p.coeff 2 * (r₀ + r₁) := by
        have hfac := (mul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr hr01.ne')
        linarith
      have hc0 : p.coeff 0 = p.coeff 2 * (r₀ * r₁) := by
        rw [hc1] at hq0; linarith [show p.coeff 0 + (-p.coeff 2 * (r₀ + r₁)) * r₀ +
          p.coeff 2 * r₀ ^ 2 = p.coeff 0 - p.coeff 2 * (r₀ * r₁) by ring]
      norm_num
      rw [hc1, hc0]
      have hdisc : (-p.coeff 2 * (r₀ + r₁)) ^ 2 - 4 * (p.coeff 2 * (r₀ * r₁) * p.coeff 2) =
          (p.coeff 2 * (r₀ - r₁)) ^ 2 := by ring
      have hsq : 0 ≤ (p.coeff 2 * (r₀ - r₁)) ^ 2 := sq_nonneg _
      linarith
    · have hstep_ge2 : ∀ (q : ℝ[X]), q.natDegree = d → AllRealSimpleZeros q →
          ∀ k : ℕ, 2 ≤ k → k + 1 ≤ d →
            (((k + 1 : ℕ) : ℝ) * ((d - k + 1 : ℕ) : ℝ)) * (q.coeff (k - 1) * q.coeff (k + 1)) ≤
              ((k : ℝ) * ((d - k : ℕ) : ℝ)) * (q.coeff k) ^ 2 := by
        intro q hqd hq k hk2 hkd
        obtain ⟨hdeg_der, hp_der⟩ := allRealSimpleZeros_derivative hq (by omega)
        rw [hqd] at hdeg_der
        have hih := ih (d - 1) (by omega) q.derivative hdeg_der hp_der (k - 1) (by omega) (by omega)
        rw [coeff_derivative, coeff_derivative, coeff_derivative] at hih
        rw [show k - 1 + 1 = k by omega, show k - 1 - 1 + 1 = k - 1 by omega] at hih
        have hk_cast : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by rw [Nat.cast_sub (by omega)]; simp
        have hk2_cast : ((k - 1 - 1 : ℕ) : ℝ) = (k : ℝ) - 2 := by
          rw [Nat.cast_sub (by omega), hk_cast]; ring
        have hd_cast1 : ((d - 1 - (k - 1) : ℕ) : ℝ) = (d : ℝ) - (k : ℝ) := by
          rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
          push_cast; ring
        have hd_cast3 : ((d - k : ℕ) : ℝ) = (d : ℝ) - (k : ℝ) := by
          rw [Nat.cast_sub (by omega)]
        push_cast at hih ⊢
        rw [hk_cast, hk2_cast, hd_cast1] at hih
        rw [hd_cast3]
        have hpos_fac : 0 < ((k : ℝ) - 1) * (k : ℝ) := by
          have : (2 : ℝ) ≤ (k : ℝ) := Nat.ofNat_le_cast.mpr hk2
          nlinarith
        refine le_of_mul_le_mul_left ?_ hpos_fac
        have hid_l : ((k : ℝ) - 1) * (k : ℝ) *
            (((k : ℝ) + 1) * ((d : ℝ) - (k : ℝ) + 1) * (q.coeff (k - 1) * q.coeff (k + 1))) =
            (k : ℝ) * ((d : ℝ) - (k : ℝ) + 1) *
              (((k : ℝ) - 1) * q.coeff (k - 1) * (((k : ℝ) + 1) * q.coeff (k + 1))) := by ring
        have hid_r : ((k : ℝ) - 1) * (k : ℝ) *
            ((k : ℝ) * ((d : ℝ) - (k : ℝ)) * q.coeff k ^ 2) =
            ((k : ℝ) - 1) * ((d : ℝ) - (k : ℝ)) * ((k : ℝ) * q.coeff k) ^ 2 := by ring
        rw [hid_l, hid_r]
        convert hih using 1 <;> ring
      by_cases hj2 : 2 ≤ j
      · exact hstep_ge2 p hd hp j hj2 hjd
      · have hj_eq : j = 1 := by omega
        subst hj_eq
        by_cases hc0 : p.coeff 0 = 0
        · simp only [Nat.sub_self, hc0, zero_mul, mul_zero, Nat.cast_one, one_mul]
          exact mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)
        · obtain ⟨hdeg_rev, hp_rev⟩ := allRealSimpleZeros_reverse hp hc0
          rw [hd] at hdeg_rev
          have hih := hstep_ge2 p.reverse hdeg_rev hp_rev (d - 1) (by omega) (by omega)
          rw [coeff_reverse, coeff_reverse, coeff_reverse, hd,
            revAt_le (by omega : d - 1 ≤ d), revAt_le (by omega : d - 1 - 1 ≤ d),
            revAt_le (by omega : d - 1 + 1 ≤ d),
            show d - (d - 1) = 1 by omega, show d - (d - 1 - 1) = 2 by omega,
            show d - (d - 1 + 1) = 0 by omega] at hih
          have h1 : d - 1 + 1 = d := by omega
          rw [h1] at hih
          simp only [Nat.sub_self, Nat.reduceAdd]
          rw [h1]
          linarith [show (2 : ℝ) * (d : ℝ) * (p.coeff 0 * p.coeff 2) =
            (d : ℝ) * 2 * (p.coeff 2 * p.coeff 0) by ring]

/-- **Newton's real-root coefficient inequality**: if `p ∈ ℝ[X]` has only simple real zeros,
then for `1 ≤ j` with `j + 1 ≤ p.natDegree`, `(p.coeff j)^2 ≥ p.coeff (j - 1) * p.coeff (j + 1)`. -/
theorem coeff_sq_ge_mul_of_allRealSimpleZeros {p : ℝ[X]} (hp : AllRealSimpleZeros p)
    {j : ℕ} (hj1 : 1 ≤ j) (hjd : j + 1 ≤ p.natDegree) :
    p.coeff (j - 1) * p.coeff (j + 1) ≤ (p.coeff j) ^ 2 := by
  have hwt := newton_weighted_coeff_sq_ge p.natDegree p rfl hp j hj1 hjd
  by_cases hprod : p.coeff (j - 1) * p.coeff (j + 1) ≤ 0
  · exact hprod.trans (sq_nonneg _)
  · push Not at hprod
    have hd_sub : ((p.natDegree - j : ℕ) : ℝ) = (p.natDegree : ℝ) - (j : ℝ) :=
      Nat.cast_sub (by omega)
    have hd_sub1 : ((p.natDegree - j + 1 : ℕ) : ℝ) = (p.natDegree : ℝ) - (j : ℝ) + 1 := by
      push_cast; rw [hd_sub]
    rw [hd_sub, hd_sub1] at hwt
    push_cast at hwt
    have hj_pos : (0 : ℝ) < (j : ℝ) := by positivity
    have hdj_pos : (0 : ℝ) < (p.natDegree : ℝ) - (j : ℝ) := by
      have : (j : ℝ) + 1 ≤ (p.natDegree : ℝ) := by exact_mod_cast hjd
      linarith
    have hwt_lt : (j : ℝ) * ((p.natDegree : ℝ) - (j : ℝ)) <
        ((j : ℝ) + 1) * ((p.natDegree : ℝ) - (j : ℝ) + 1) := by nlinarith
    have hden_pos : 0 < ((j : ℝ) + 1) * ((p.natDegree : ℝ) - (j : ℝ) + 1) := by positivity
    exact le_of_mul_le_mul_left
      (hwt.trans (mul_le_mul_of_nonneg_right hwt_lt.le (sq_nonneg (p.coeff j)))) hden_pos

end NewtonRealRootInequality

section Lemma64DoubleRootExample

/-- Coefficient sequence `\gamma_0 = 1`, `\gamma_1 = -2(u + v - 2l)`, `\gamma_2 = (u + v - 2l)^2`
associated with `P(x) = (x - u - v + 2l)^2`. -/
def doubleRootGamma (v u : ℝ) (l : ℕ) : ℕ → ℝ
  | 0 => 1
  | 1 => -2 * (u + v - 2 * (l : ℝ))
  | 2 => (u + v - 2 * (l : ℝ)) ^ 2
  | _ => 0

/-- `charPoly (doubleRootGamma v u l) 2 = (X - C (u + v - 2l))^2`. -/
theorem charPoly_doubleRootGamma (v u : ℝ) (l : ℕ) :
    charPoly (doubleRootGamma v u l) 2 = (X - C (u + v - 2 * (l : ℝ))) ^ 2 := by
  rw [charPoly_def, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  simp only [doubleRootGamma, map_one, one_mul, pow_zero, mul_one, pow_one, Nat.reduceSub,
    Nat.sub_self, map_pow, map_mul, map_neg, map_ofNat]
  rw [sub_sq]
  ring

private lemma natDegree_gkpLinComb_doubleRoot {v u : ℝ} (h : |v| + u < 0) (l : ℕ)
    {n : ℕ} (hn : 2 ≤ n) :
    (gkpLinComb v u (doubleRootGamma v u l) 2 n).natDegree = n := by
  have hγ0 : doubleRootGamma v u l 0 = 1 := rfl
  refine le_antisymm (natDegree_gkpLinComb_le v u (doubleRootGamma v u l) 2 n) ?_
  refine le_natDegree_of_ne_zero ?_
  rw [gkpLinComb_def, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  simp only [doubleRootGamma, map_one, one_mul, coeff_add, coeff_C_mul, Nat.sub_zero]
  have h1 : (shiftedGkpSeq v u (n - 1)).coeff n = 0 :=
    coeff_eq_zero_of_natDegree_lt
      (lt_of_le_of_lt (natDegree_shiftedGkpSeq_le v u (n - 1)) (by omega))
  have h2 : (shiftedGkpSeq v u (n - 2)).coeff n = 0 :=
    coeff_eq_zero_of_natDegree_lt
      (lt_of_le_of_lt (natDegree_shiftedGkpSeq_le v u (n - 2)) (by omega))
  rw [h1, h2, mul_zero, mul_zero, add_zero, add_zero]
  have hu : u < 0 := by have := abs_nonneg v; linarith
  have hvu : v + u < 0 := by have := le_abs_self v; linarith
  have hpos := coeff_shiftedGkpSeq_signed_pos hu hvu (le_rfl : n ≤ n)
  intro hz; rw [hz, mul_zero] at hpos; exact lt_irrefl 0 hpos

private lemma eventually_not_allRealSimpleZeros_doubleRoot {v u : ℝ} (h : |v| + u < 0)
    {l : ℕ} (hl : 1 ≤ l) :
    ∀ᶠ n : ℕ in Filter.atTop,
      ¬ AllRealSimpleZeros (gkpLinComb v u (doubleRootGamma v u l) 2 n) := by
  have hu : u < 0 := by have := abs_nonneg v; linarith
  have hvu : v + u < 0 := by have := le_abs_self v; linarith
  let A : ℝ := -u - v + 2 * (l : ℝ)
  have hA_gt2 : 2 < A := by
    have : (1 : ℝ) ≤ (l : ℝ) := Nat.one_le_cast.mpr hl
    dsimp only [A]; linarith
  have hAm2_pos : 0 < A - 2 := by linarith
  have hAp2_pos : 0 < A + 2 := by linarith
  let c_prev : ℝ := Ring.choose (-u + ((l - 1 : ℕ) : ℝ) - 1) (l - 1)
  let c_mid : ℝ := Ring.choose (-u + (l : ℝ) - 1) l
  let c_next : ℝ := Ring.choose (-u + ((l + 1 : ℕ) : ℝ) - 1) (l + 1)
  have hc_prev_pos : 0 < c_prev := ringChoose_neg_sub_one_pos hu (l - 1)
  have hc_mid_pos : 0 < c_mid := ringChoose_neg_sub_one_pos hu l
  have hc_next_pos : 0 < c_next := ringChoose_neg_sub_one_pos hu (l + 1)
  have hlim_prev := tendsto_coeff_shiftedGkpSeq_div hu hvu (l - 1)
  have hlim_next := tendsto_coeff_shiftedGkpSeq_div hu hvu (l + 1)
  rw [Metric.tendsto_nhds] at hlim_prev hlim_next
  let ε : ℝ := 1 / (4 * (A + 2) ^ 2 + 1)
  have hε_pos : 0 < ε := by positivity
  have hprev_ev := hlim_prev ε hε_pos
  have hnext_ev := hlim_next ε hε_pos
  let K_mid : ℝ := (l : ℝ) * c_mid * ((A - 2) ^ 2 + A ^ 2)
  have hK_mid_nonneg : 0 ≤ K_mid := by positivity
  let K_outer : ℝ := 4 * c_prev * c_next
  have hK_outer_pos : 0 < K_outer := by positivity
  have hratio_lt1 : (A - 2) ^ 2 / ((A - 2) * (A + 2)) < 1 := by
    rw [div_lt_one (mul_pos hAm2_pos hAp2_pos)]; nlinarith
  have hratio_nonneg : 0 ≤ (A - 2) ^ 2 / ((A - 2) * (A + 2)) := by positivity
  have hpow_lim := tendsto_pow_atTop_nhds_zero_of_lt_one hratio_nonneg hratio_lt1
  rw [Metric.tendsto_nhds] at hpow_lim
  let δ_lim : ℝ := K_outer / (2 * (K_mid ^ 2 + 1))
  have hδ_pos : 0 < δ_lim := by positivity
  have hpow_ev := hpow_lim δ_lim hδ_pos
  have hshift_prev : ∀ᶠ n : ℕ in Filter.atTop,
      ∀ d ∈ Finset.Icc 0 2,
        dist ((shiftedGkpSeq v u (n - d)).coeff (l - 1) /
          (c_prev * (u + v - 2 * ((l - 1 : ℕ) : ℝ)) ^ (n - d))) 1 < ε := by
    rw [Finset.eventually_all]; intro d _
    exact (Filter.tendsto_sub_atTop_nat d).eventually hprev_ev
  have hshift_next : ∀ᶠ n : ℕ in Filter.atTop,
      ∀ d ∈ Finset.Icc 0 2,
        dist ((shiftedGkpSeq v u (n - d)).coeff (l + 1) /
          (c_next * (u + v - 2 * ((l + 1 : ℕ) : ℝ)) ^ (n - d))) 1 < ε := by
    rw [Finset.eventually_all]; intro d _
    exact (Filter.tendsto_sub_atTop_nat d).eventually hnext_ev
  refine ((Filter.eventually_ge_atTop (l + 3)).and
    (hshift_prev.and (hshift_next.and ((Filter.tendsto_sub_atTop_nat 2).eventually hpow_ev)))).mono
    fun n ⟨hn, hp_prev, hp_next, hp_pow⟩ hsimple ↦ ?_
  have hdeg_n : (gkpLinComb v u (doubleRootGamma v u l) 2 n).natDegree = n :=
    natDegree_gkpLinComb_doubleRoot h l (by omega)
  have hnewton := coeff_sq_ge_mul_of_allRealSimpleZeros hsimple hl (by omega : l + 1 ≤ _)
  have hcoeff_eq : ∀ j : ℕ, (gkpLinComb v u (doubleRootGamma v u l) 2 n).coeff j =
      (shiftedGkpSeq v u n).coeff j +
        2 * A * (shiftedGkpSeq v u (n - 1)).coeff j +
        A ^ 2 * (shiftedGkpSeq v u (n - 2)).coeff j := fun j ↦ by
    rw [gkpLinComb_def, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    simp only [doubleRootGamma, map_one, one_mul, coeff_add, coeff_C_mul, Nat.sub_zero]
    have hA_eq : u + v - 2 * (l : ℝ) = -A := by dsimp only [A]; ring
    rw [hA_eq]; ring
  -- 1. Upper bound on `(coeff l)^2` via Lemma 5.1 (`coeff_shiftedGkpSeq_ratio_bounds`)
  have hmid_bound : |(gkpLinComb v u (doubleRootGamma v u l) 2 n).coeff l| ≤
      K_mid * (A - 2) ^ (n - 2) := by
    have hb0 := coeff_shiftedGkpSeq_ratio_bounds hu hvu (by omega : l ≤ n)
    have hb1 := coeff_shiftedGkpSeq_ratio_bounds hu hvu (by omega : l ≤ n - 1)
    have hb2 := coeff_shiftedGkpSeq_ratio_bounds hu hvu (by omega : l ≤ n - 2)
    have hA_eq : -u - v + 2 * (l : ℝ) = A := rfl
    rw [hA_eq] at hb0 hb1 hb2
    have hA_pos : 0 < A := by linarith only [hA_gt2]
    have hden0 : 0 < c_mid * A ^ n := mul_pos hc_mid_pos (pow_pos hA_pos n)
    have hden1 : 0 < c_mid * A ^ (n - 1) := mul_pos hc_mid_pos (pow_pos hA_pos (n - 1))
    have hden2 : 0 < c_mid * A ^ (n - 2) := mul_pos hc_mid_pos (pow_pos hA_pos (n - 2))
    rw [le_div_iff₀ hden0, div_le_iff₀ hden0, one_mul] at hb0
    rw [le_div_iff₀ hden1, div_le_iff₀ hden1, one_mul] at hb1
    rw [le_div_iff₀ hden2, div_le_iff₀ hden2, one_mul] at hb2
    have hdiv0 : ((A - 2) / A) ^ n * (c_mid * A ^ n) = c_mid * (A - 2) ^ n := by
      rw [div_pow]; field_simp [hA_pos.ne']
    have hdiv1 : ((A - 2) / A) ^ (n - 1) * (c_mid * A ^ (n - 1)) = c_mid * (A - 2) ^ (n - 1) := by
      rw [div_pow]; field_simp [hA_pos.ne']
    have hdiv2 : ((A - 2) / A) ^ (n - 2) * (c_mid * A ^ (n - 2)) = c_mid * (A - 2) ^ (n - 2) := by
      rw [div_pow]; field_simp [hA_pos.ne']
    have hpowA0 : A ^ n = A ^ 2 * A ^ (n - 2) := by
      rw [← pow_add, show 2 + (n - 2) = n by omega]
    have hpowA1 : A * A ^ (n - 1) = A ^ 2 * A ^ (n - 2) := by
      rw [← pow_succ', show n - 1 + 1 = 2 + (n - 2) by omega, pow_add]
    have hpowAm0 : (A - 2) ^ n = (A - 2) ^ 2 * (A - 2) ^ (n - 2) := by
      rw [← pow_add, show 2 + (n - 2) = n by omega]
    have hpowAm1 : (A - 2) ^ (n - 1) = (A - 2) * (A - 2) ^ (n - 2) := by
      nth_rw 1 [show n - 1 = (n - 2) + 1 by omega]; rw [pow_succ']
    have hs_eq : (-1 : ℝ) ^ n * (gkpLinComb v u (doubleRootGamma v u l) 2 n).coeff l =
        (-1 : ℝ) ^ n * (shiftedGkpSeq v u n).coeff l -
          2 * A * ((-1 : ℝ) ^ (n - 1) * (shiftedGkpSeq v u (n - 1)).coeff l) +
          A ^ 2 * ((-1 : ℝ) ^ (n - 2) * (shiftedGkpSeq v u (n - 2)).coeff l) := by
      rw [hcoeff_eq l]
      have hp1 : (-1 : ℝ) ^ n = -((-1 : ℝ) ^ (n - 1)) := by
        nth_rw 1 [show n = (n - 1) + 1 by omega]; rw [pow_succ']; ring
      have hp2 : (-1 : ℝ) ^ n = (-1 : ℝ) ^ (n - 2) := by
        nth_rw 1 [show n = (n - 2) + 2 by omega]; rw [pow_add]; norm_num
      linear_combination (2 * A * (shiftedGkpSeq v u (n - 1)).coeff l) * hp1 +
        (A ^ 2 * (shiftedGkpSeq v u (n - 2)).coeff l) * hp2
    have hl_nonneg : (0 : ℝ) ≤ (l : ℝ) := Nat.cast_nonneg l
    have h_hi : (-1 : ℝ) ^ n * (gkpLinComb v u (doubleRootGamma v u l) 2 n).coeff l ≤
        K_mid * (A - 2) ^ (n - 2) := by
      have h1 : (1 - (l : ℝ) * ((A - 2) / A) ^ (n - 1)) * (c_mid * A ^ (n - 1)) =
          c_mid * A ^ (n - 1) - (l : ℝ) * c_mid * (A - 2) ^ (n - 1) := by
        linear_combination -(l : ℝ) * hdiv1
      have h2 : c_mid * A ^ (n - 1) - (l : ℝ) * c_mid * (A - 2) ^ (n - 1) ≤
          (-1 : ℝ) ^ (n - 1) * (shiftedGkpSeq v u (n - 1)).coeff l := by linarith only [hb1.1, h1]
      have h3a := mul_le_mul_of_nonneg_left h2 (show 0 ≤ 2 * A by linarith only [hA_pos])
      have h3 : 2 * c_mid * (A * A ^ (n - 1)) - 2 * (l : ℝ) * c_mid * (A * (A - 2) ^ (n - 1)) ≤
          2 * A * ((-1 : ℝ) ^ (n - 1) * (shiftedGkpSeq v u (n - 1)).coeff l) := by
        linarith only [h3a]
      have h4 : 2 * A * (A - 2) ≤ (A - 2) ^ 2 + A ^ 2 := by nlinarith only [sq_nonneg (2 : ℝ)]
      have h5 : 2 * (l : ℝ) * c_mid * (A * (A - 2) ^ (n - 1)) ≤ K_mid * (A - 2) ^ (n - 2) := by
        rw [hpowAm1]; dsimp only [K_mid]
        have hfac : 0 ≤ (l : ℝ) * c_mid * (A - 2) ^ (n - 2) :=
          mul_nonneg (mul_nonneg hl_nonneg hc_mid_pos.le) (pow_nonneg hAm2_pos.le _)
        have hmul := mul_le_mul_of_nonneg_left h4 hfac
        linarith only [hmul]
      have hA2_prod := mul_le_mul_of_nonneg_left hb2.2 (sq_nonneg A)
      have hb0_hi := hb0.2; rw [hpowA0] at hb0_hi; rw [hpowA1] at h3
      linarith only [hs_eq, hb0_hi, hA2_prod, h3, h5]
    have h_lo : -(K_mid * (A - 2) ^ (n - 2)) ≤
        (-1 : ℝ) ^ n * (gkpLinComb v u (doubleRootGamma v u l) 2 n).coeff l := by
      have h1 : (1 - (l : ℝ) * ((A - 2) / A) ^ n) * (c_mid * A ^ n) =
          c_mid * A ^ n - (l : ℝ) * c_mid * (A - 2) ^ n := by
        linear_combination -(l : ℝ) * hdiv0
      have h2 : (1 - (l : ℝ) * ((A - 2) / A) ^ (n - 2)) * (c_mid * A ^ (n - 2)) =
          c_mid * A ^ (n - 2) - (l : ℝ) * c_mid * (A - 2) ^ (n - 2) := by
        linear_combination -(l : ℝ) * hdiv2
      have h3a := mul_le_mul_of_nonneg_left hb1.2 (show 0 ≤ 2 * A by linarith only [hA_pos])
      have h3 : 2 * A * ((-1 : ℝ) ^ (n - 1) * (shiftedGkpSeq v u (n - 1)).coeff l) ≤
          2 * c_mid * (A * A ^ (n - 1)) := by
        linarith only [h3a]
      have h4a := mul_le_mul_of_nonneg_left hb2.1 (sq_nonneg A)
      rw [h2] at h4a
      have h4 : c_mid * (A ^ 2 * A ^ (n - 2)) -
            (l : ℝ) * c_mid * (A ^ 2 * (A - 2) ^ (n - 2)) ≤
          A ^ 2 * ((-1 : ℝ) ^ (n - 2) * (shiftedGkpSeq v u (n - 2)).coeff l) := by
        linarith only [h4a]
      have h5 : (l : ℝ) * c_mid * (A - 2) ^ n + (l : ℝ) * c_mid * (A ^ 2 * (A - 2) ^ (n - 2)) =
          K_mid * (A - 2) ^ (n - 2) := by
        rw [hpowAm0]; dsimp only [K_mid]; ring
      have hb0_lo := hb0.1; rw [hpowA0] at hb0_lo; rw [hpowA0] at h1; rw [hpowA1] at h3
      linarith only [hs_eq, hb0_lo, h1, h3, h4, h5]
    have habs_eq : |(gkpLinComb v u (doubleRootGamma v u l) 2 n).coeff l| =
        |(-1 : ℝ) ^ n * (gkpLinComb v u (doubleRootGamma v u l) 2 n).coeff l| := by
      rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
    rw [habs_eq]; exact abs_le.mpr ⟨h_lo, h_hi⟩
  -- 2. Lower bound on `coeff (l - 1) * coeff (l + 1)` via Lemma 5.1
  have hprev_lb : 2 * c_prev * (A - 2) ^ (n - 2) ≤
      (-1 : ℝ) ^ n * (gkpLinComb v u (doubleRootGamma v u l) 2 n).coeff (l - 1) := by
    have hsign_d : ∀ d ∈ Finset.Icc 0 2,
        (1 - ε) * (c_prev * (A - 2) ^ (n - d)) ≤
          (-1 : ℝ) ^ (n - d) * (shiftedGkpSeq v u (n - d)).coeff (l - 1) ∧
        (-1 : ℝ) ^ (n - d) * (shiftedGkpSeq v u (n - d)).coeff (l - 1) ≤
          (1 + ε) * (c_prev * (A - 2) ^ (n - d)) := fun d hd ↦ by
      have hd_dist := hp_prev d hd
      rw [Real.dist_eq, abs_lt] at hd_dist
      have hbase : u + v - 2 * ((l - 1 : ℕ) : ℝ) = -(A - 2) := by
        rw [Nat.cast_sub hl]; push_cast; dsimp only [A]; ring
      have hpow_eq : (u + v - 2 * ((l - 1 : ℕ) : ℝ)) ^ (n - d) =
          (-1 : ℝ) ^ (n - d) * (A - 2) ^ (n - d) := by
        rw [hbase, ← mul_pow]; congr 1; ring
      have hden_pos : 0 < c_prev * (A - 2) ^ (n - d) := mul_pos hc_prev_pos (pow_pos hAm2_pos _)
      have hne1 : (-1 : ℝ) ^ (n - d) ≠ 0 := pow_ne_zero _ (by norm_num)
      have hsq1 : (-1 : ℝ) ^ (n - d) * (-1 : ℝ) ^ (n - d) = 1 := by
        rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
      rw [hpow_eq, show c_prev * ((-1 : ℝ) ^ (n - d) * (A - 2) ^ (n - d)) =
          (-1 : ℝ) ^ (n - d) * (c_prev * (A - 2) ^ (n - d)) by ring,
        ← mul_div_mul_left _ _ hne1, ← mul_assoc, hsq1, one_mul,
        lt_sub_iff_add_lt, sub_lt_iff_lt_add, lt_div_iff₀ hden_pos, div_lt_iff₀ hden_pos] at hd_dist
      exact ⟨by linarith [hd_dist.1], by linarith [hd_dist.2]⟩
    have h0 := hsign_d 0 (Finset.mem_Icc.mpr ⟨le_rfl, by norm_num⟩)
    have h1 := hsign_d 1 (Finset.mem_Icc.mpr ⟨by norm_num, by norm_num⟩)
    have h2 := hsign_d 2 (Finset.mem_Icc.mpr ⟨by norm_num, le_rfl⟩)
    simp only [Nat.sub_zero] at h0
    have hs_eq : (-1 : ℝ) ^ n * (gkpLinComb v u (doubleRootGamma v u l) 2 n).coeff (l - 1) =
        (-1 : ℝ) ^ n * (shiftedGkpSeq v u n).coeff (l - 1) -
          2 * A * ((-1 : ℝ) ^ (n - 1) * (shiftedGkpSeq v u (n - 1)).coeff (l - 1)) +
          A ^ 2 * ((-1 : ℝ) ^ (n - 2) * (shiftedGkpSeq v u (n - 2)).coeff (l - 1)) := by
      rw [hcoeff_eq (l - 1)]
      have hp1 : (-1 : ℝ) ^ n = -((-1 : ℝ) ^ (n - 1)) := by
        conv_lhs => rw [show n = (n - 1) + 1 by omega, pow_succ']
        ring
      have hp2 : (-1 : ℝ) ^ n = (-1 : ℝ) ^ (n - 2) := by
        conv_lhs => rw [show n = (n - 2) + 2 by omega, pow_add]
        norm_num
      linear_combination (2 * A * (shiftedGkpSeq v u (n - 1)).coeff (l - 1)) * hp1 +
        (A ^ 2 * (shiftedGkpSeq v u (n - 2)).coeff (l - 1)) * hp2
    have hp0 : (A - 2) ^ n = (A - 2) ^ 2 * (A - 2) ^ (n - 2) := by
      rw [← pow_add, show 2 + (n - 2) = n by omega]
    have hp1 : (A - 2) ^ (n - 1) = (A - 2) * (A - 2) ^ (n - 2) := by
      rw [show n - 1 = (n - 2) + 1 by omega, pow_succ]; ring
    have hquad_ge :
        (2 : ℝ) ≤ (1 - ε) * (A - 2) ^ 2 - 2 * A * (1 + ε) * (A - 2) + (1 - ε) * A ^ 2 := by
      have hid : (1 - ε) * (A - 2) ^ 2 - 2 * A * (1 + ε) * (A - 2) + (1 - ε) * A ^ 2 =
          4 - ε * ((A - 2) ^ 2 + 2 * A * (A - 2) + A ^ 2) := by ring
      have hsum_le : (A - 2) ^ 2 + 2 * A * (A - 2) + A ^ 2 ≤ 4 * (A + 2) ^ 2 := by
        nlinarith only [hA_gt2]
      have hε_mul : ε * ((A - 2) ^ 2 + 2 * A * (A - 2) + A ^ 2) ≤ 1 := by
        calc ε * ((A - 2) ^ 2 + 2 * A * (A - 2) + A ^ 2) ≤ ε * (4 * (A + 2) ^ 2) :=
              mul_le_mul_of_nonneg_left hsum_le hε_pos.le
          _ ≤ 1 := by
              dsimp only [ε]; rw [div_mul_eq_mul_div, div_le_one (by positivity)]; linarith
      linarith only [hid, hε_mul]
    have hcomb : (1 - ε) * (c_prev * (A - 2) ^ n) -
        2 * A * ((1 + ε) * (c_prev * (A - 2) ^ (n - 1))) +
        A ^ 2 * ((1 - ε) * (c_prev * (A - 2) ^ (n - 2))) =
        ((1 - ε) * (A - 2) ^ 2 - 2 * A * (1 + ε) * (A - 2) + (1 - ε) * A ^ 2) *
          (c_prev * (A - 2) ^ (n - 2)) := by
      rw [hp0, hp1]; ring
    have hmul_ge : 2 * (c_prev * (A - 2) ^ (n - 2)) ≤
        ((1 - ε) * (A - 2) ^ 2 - 2 * A * (1 + ε) * (A - 2) + (1 - ε) * A ^ 2) *
          (c_prev * (A - 2) ^ (n - 2)) :=
      mul_le_mul_of_nonneg_right hquad_ge (mul_nonneg hc_prev_pos.le (pow_nonneg hAm2_pos.le _))
    have h1a := mul_le_mul_of_nonneg_left h1.2 (show 0 ≤ 2 * A by linarith only [hA_gt2])
    have h2a := mul_le_mul_of_nonneg_left h2.1 (sq_nonneg A)
    linarith only [hs_eq, h0.1, h1a, h2a, hcomb, hmul_ge]
  have hnext_lb : 2 * c_next * (A + 2) ^ (n - 2) ≤
      (-1 : ℝ) ^ n * (gkpLinComb v u (doubleRootGamma v u l) 2 n).coeff (l + 1) := by
    have hsign_d : ∀ d ∈ Finset.Icc 0 2,
        (1 - ε) * (c_next * (A + 2) ^ (n - d)) ≤
          (-1 : ℝ) ^ (n - d) * (shiftedGkpSeq v u (n - d)).coeff (l + 1) ∧
        (-1 : ℝ) ^ (n - d) * (shiftedGkpSeq v u (n - d)).coeff (l + 1) ≤
          (1 + ε) * (c_next * (A + 2) ^ (n - d)) := fun d hd ↦ by
      have hd_dist := hp_next d hd
      rw [Real.dist_eq, abs_lt] at hd_dist
      have hbase : u + v - 2 * ((l + 1 : ℕ) : ℝ) = -(A + 2) := by
        push_cast; dsimp only [A]; ring
      have hpow_eq : (u + v - 2 * ((l + 1 : ℕ) : ℝ)) ^ (n - d) =
          (-1 : ℝ) ^ (n - d) * (A + 2) ^ (n - d) := by
        rw [hbase, ← mul_pow]; congr 1; ring
      have hden_pos : 0 < c_next * (A + 2) ^ (n - d) := mul_pos hc_next_pos (pow_pos hAp2_pos _)
      have hne1 : (-1 : ℝ) ^ (n - d) ≠ 0 := pow_ne_zero _ (by norm_num)
      have hsq1 : (-1 : ℝ) ^ (n - d) * (-1 : ℝ) ^ (n - d) = 1 := by
        rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
      rw [hpow_eq, show c_next * ((-1 : ℝ) ^ (n - d) * (A + 2) ^ (n - d)) =
          (-1 : ℝ) ^ (n - d) * (c_next * (A + 2) ^ (n - d)) by ring,
        ← mul_div_mul_left _ _ hne1, ← mul_assoc, hsq1, one_mul,
        lt_sub_iff_add_lt, sub_lt_iff_lt_add, lt_div_iff₀ hden_pos, div_lt_iff₀ hden_pos] at hd_dist
      exact ⟨by linarith [hd_dist.1], by linarith [hd_dist.2]⟩
    have h0 := hsign_d 0 (Finset.mem_Icc.mpr ⟨le_rfl, by norm_num⟩)
    have h1 := hsign_d 1 (Finset.mem_Icc.mpr ⟨by norm_num, by norm_num⟩)
    have h2 := hsign_d 2 (Finset.mem_Icc.mpr ⟨by norm_num, le_rfl⟩)
    simp only [Nat.sub_zero] at h0
    have hs_eq : (-1 : ℝ) ^ n * (gkpLinComb v u (doubleRootGamma v u l) 2 n).coeff (l + 1) =
        (-1 : ℝ) ^ n * (shiftedGkpSeq v u n).coeff (l + 1) -
          2 * A * ((-1 : ℝ) ^ (n - 1) * (shiftedGkpSeq v u (n - 1)).coeff (l + 1)) +
          A ^ 2 * ((-1 : ℝ) ^ (n - 2) * (shiftedGkpSeq v u (n - 2)).coeff (l + 1)) := by
      rw [hcoeff_eq (l + 1)]
      have hp1 : (-1 : ℝ) ^ n = -((-1 : ℝ) ^ (n - 1)) := by
        conv_lhs => rw [show n = (n - 1) + 1 by omega, pow_succ']
        ring
      have hp2 : (-1 : ℝ) ^ n = (-1 : ℝ) ^ (n - 2) := by
        conv_lhs => rw [show n = (n - 2) + 2 by omega, pow_add]
        norm_num
      linear_combination (2 * A * (shiftedGkpSeq v u (n - 1)).coeff (l + 1)) * hp1 +
        (A ^ 2 * (shiftedGkpSeq v u (n - 2)).coeff (l + 1)) * hp2
    have hp0 : (A + 2) ^ n = (A + 2) ^ 2 * (A + 2) ^ (n - 2) := by
      rw [← pow_add, show 2 + (n - 2) = n by omega]
    have hp1 : (A + 2) ^ (n - 1) = (A + 2) * (A + 2) ^ (n - 2) := by
      rw [show n - 1 = (n - 2) + 1 by omega, pow_succ]; ring
    have hquad_ge :
        (2 : ℝ) ≤ (1 - ε) * (A + 2) ^ 2 - 2 * A * (1 + ε) * (A + 2) + (1 - ε) * A ^ 2 := by
      have hid : (1 - ε) * (A + 2) ^ 2 - 2 * A * (1 + ε) * (A + 2) + (1 - ε) * A ^ 2 =
          4 - ε * ((A + 2) ^ 2 + 2 * A * (A + 2) + A ^ 2) := by ring
      have hsum_le : (A + 2) ^ 2 + 2 * A * (A + 2) + A ^ 2 ≤ 4 * (A + 2) ^ 2 := by
        nlinarith only [hA_gt2]
      have hε_mul : ε * ((A + 2) ^ 2 + 2 * A * (A + 2) + A ^ 2) ≤ 1 := by
        calc ε * ((A + 2) ^ 2 + 2 * A * (A + 2) + A ^ 2) ≤ ε * (4 * (A + 2) ^ 2) :=
              mul_le_mul_of_nonneg_left hsum_le hε_pos.le
          _ ≤ 1 := by
              dsimp only [ε]; rw [div_mul_eq_mul_div, div_le_one (by positivity)]; linarith
      linarith only [hid, hε_mul]
    have hcomb : (1 - ε) * (c_next * (A + 2) ^ n) -
        2 * A * ((1 + ε) * (c_next * (A + 2) ^ (n - 1))) +
        A ^ 2 * ((1 - ε) * (c_next * (A + 2) ^ (n - 2))) =
        ((1 - ε) * (A + 2) ^ 2 - 2 * A * (1 + ε) * (A + 2) + (1 - ε) * A ^ 2) *
          (c_next * (A + 2) ^ (n - 2)) := by
      rw [hp0, hp1]; ring
    have hmul_ge : 2 * (c_next * (A + 2) ^ (n - 2)) ≤
        ((1 - ε) * (A + 2) ^ 2 - 2 * A * (1 + ε) * (A + 2) + (1 - ε) * A ^ 2) *
          (c_next * (A + 2) ^ (n - 2)) :=
      mul_le_mul_of_nonneg_right hquad_ge (mul_nonneg hc_next_pos.le (pow_nonneg hAp2_pos.le _))
    have h1a := mul_le_mul_of_nonneg_left h1.2 (show 0 ≤ 2 * A by linarith only [hA_gt2])
    have h2a := mul_le_mul_of_nonneg_left h2.1 (sq_nonneg A)
    linarith only [hs_eq, h0.1, h1a, h2a, hcomb, hmul_ge]
  -- 3. Combine upper bound on `(coeff l)^2` and lower bound on `coeff (l - 1) * coeff (l + 1)`
  have hprod_lb : K_outer * ((A - 2) * (A + 2)) ^ (n - 2) ≤
      (gkpLinComb v u (doubleRootGamma v u l) 2 n).coeff (l - 1) *
        (gkpLinComb v u (doubleRootGamma v u l) 2 n).coeff (l + 1) := by
    have hprev_nonneg : 0 ≤ 2 * c_prev * (A - 2) ^ (n - 2) :=
      mul_nonneg (by positivity) (pow_nonneg hAm2_pos.le _)
    have hnext_nonneg : 0 ≤ 2 * c_next * (A + 2) ^ (n - 2) :=
      mul_nonneg (by positivity) (pow_nonneg hAp2_pos.le _)
    have hmul := mul_le_mul hprev_lb hnext_lb hnext_nonneg (hprev_nonneg.trans hprev_lb)
    have hid1 : (2 * c_prev * (A - 2) ^ (n - 2)) * (2 * c_next * (A + 2) ^ (n - 2)) =
        K_outer * ((A - 2) * (A + 2)) ^ (n - 2) := by
      rw [mul_pow]; dsimp only [K_outer]; ring
    have hid2 : ((-1 : ℝ) ^ n * (gkpLinComb v u (doubleRootGamma v u l) 2 n).coeff (l - 1)) *
        ((-1 : ℝ) ^ n * (gkpLinComb v u (doubleRootGamma v u l) 2 n).coeff (l + 1)) =
        (gkpLinComb v u (doubleRootGamma v u l) 2 n).coeff (l - 1) *
          (gkpLinComb v u (doubleRootGamma v u l) 2 n).coeff (l + 1) := by
      have hsq : (-1 : ℝ) ^ n * (-1 : ℝ) ^ n = 1 := by
        rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
      linear_combination
        ((gkpLinComb v u (doubleRootGamma v u l) 2 n).coeff (l - 1) *
          (gkpLinComb v u (doubleRootGamma v u l) 2 n).coeff (l + 1)) * hsq
    linarith [hmul, hid1, hid2]
  have hmid_sq_ub : (gkpLinComb v u (doubleRootGamma v u l) 2 n).coeff l ^ 2 ≤
      K_mid ^ 2 * ((A - 2) ^ 2) ^ (n - 2) := by
    rw [← sq_abs]
    calc |(gkpLinComb v u (doubleRootGamma v u l) 2 n).coeff l| ^ 2 ≤
          (K_mid * (A - 2) ^ (n - 2)) ^ 2 :=
        pow_le_pow_left₀ (abs_nonneg _) hmid_bound 2
      _ = K_mid ^ 2 * ((A - 2) ^ 2) ^ (n - 2) := by
        rw [mul_pow, ← pow_mul, ← pow_mul, Nat.mul_comm 2 (n - 2)]
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (pow_nonneg hratio_nonneg _)] at hp_pow
  have hden_outer : 0 < ((A - 2) * (A + 2)) ^ (n - 2) :=
    pow_pos (mul_pos hAm2_pos hAp2_pos) _
  have hpow_lt : ((A - 2) ^ 2) ^ (n - 2) < δ_lim * ((A - 2) * (A + 2)) ^ (n - 2) := by
    rwa [div_pow, div_lt_iff₀ hden_outer] at hp_pow
  have hcontr1 : K_mid ^ 2 * ((A - 2) ^ 2) ^ (n - 2) ≤
      (K_mid ^ 2 + 1) * ((A - 2) ^ 2) ^ (n - 2) :=
    mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg (sq_nonneg _) _)
  have hcontr2 : (K_mid ^ 2 + 1) * ((A - 2) ^ 2) ^ (n - 2) <
      (K_mid ^ 2 + 1) * (δ_lim * ((A - 2) * (A + 2)) ^ (n - 2)) :=
    mul_lt_mul_of_pos_left hpow_lt (by positivity)
  have hcontr3 : (K_mid ^ 2 + 1) * (δ_lim * ((A - 2) * (A + 2)) ^ (n - 2)) =
      (1 / 2 : ℝ) * K_outer * ((A - 2) * (A + 2)) ^ (n - 2) := by
    dsimp only [δ_lim]; field_simp [(by positivity : K_mid ^ 2 + 1 ≠ 0)]
  have hK0 : 0 < K_outer * ((A - 2) * (A + 2)) ^ (n - 2) := mul_pos hK_outer_pos hden_outer
  linarith only [hnewton, hprod_lb, hmid_sq_ub, hcontr1, hcontr2, hcontr3, hK0]

private lemma card_realZeroSet_lt_of_double_root {v u : ℝ} (h : |v| + u < 0) {p : ℝ[X]}
    (hp : p ≠ 0) {r₀ : ℝ} (hr₀ : (X - C r₀) ^ 2 ∣ p) (hr₀_0 : r₀ ≠ 0) (hr₀_m1 : r₀ ≠ -1) :
    (realZeroSet p).card + 1 < (realZeroSet (shiftedGkpStepOp v u p)).card := by
  let q₀ : ℝ[X] := p.comp (C (1 / 2 : ℝ) * (X - 1))
  have hq₀_comp : q₀.comp (C 2 * X + 1) = p := by
    rw [comp_assoc]; convert comp_X using 2
    simp only [mul_comp, sub_comp, C_comp, X_comp, one_comp]
    rw [add_sub_cancel_right, ← mul_assoc, ← C_mul, show (1 / 2 : ℝ) * 2 = 1 by norm_num, C_1,
      one_mul]
  have hq₀_ne : q₀ ≠ 0 := fun hz ↦ hp (by rw [← hq₀_comp, hz, zero_comp])
  have hzero_p : realZeroSet p = (realZeroSet q₀).image (fun y ↦ (y - 1) / 2) := by
    conv_lhs => rw [← hq₀_comp]
    ext x; rw [mem_realZeroSet_iff (by rwa [hq₀_comp]), eval_comp, mem_image]
    simp only [eval_add, eval_mul, eval_C, eval_X, eval_one]
    refine ⟨fun hx ↦ ⟨2 * x + 1, (mem_realZeroSet_iff hq₀_ne).mpr hx, by ring⟩,
      fun ⟨y, hy, hyx⟩ ↦ ?_⟩
    rw [mem_realZeroSet_iff hq₀_ne] at hy
    rw [← hyx, show 2 * ((y - 1) / 2) + 1 = y by ring]; exact hy
  have hstep : shiftedGkpStepOp v u p = (gkpStepOp v u q₀).comp (C 2 * X + 1) := by
    conv_lhs => rw [← hq₀_comp]; exact shiftedGkpStepOp_comp v u q₀
  have hg_ne := gkpStepOp_ne_zero h hq₀_ne
  have hstep_ne : shiftedGkpStepOp v u p ≠ 0 := by
    rw [hstep]
    refine fun hz ↦ hg_ne ?_
    have h0 := congrArg (fun f : ℝ[X] ↦ f.comp (C (1 / 2 : ℝ) * (X - 1))) hz
    have hlin_id : ((C (2 : ℝ) * X + 1 : ℝ[X])).comp (C (1 / 2 : ℝ) * (X - 1)) = X := by
      simp only [add_comp, mul_comp, C_comp, X_comp, one_comp]
      rw [← mul_assoc, ← C_mul, show (2 : ℝ) * (1 / 2) = 1 by norm_num, C_1, one_mul,
        sub_add_cancel]
    rwa [comp_assoc, hlin_id, comp_X, zero_comp] at h0
  have hzero_q : realZeroSet (shiftedGkpStepOp v u p) =
      (realZeroSet (gkpStepOp v u q₀)).image (fun y ↦ (y - 1) / 2) := by
    ext x; rw [mem_realZeroSet_iff hstep_ne, hstep, eval_comp, mem_image]
    simp only [eval_add, eval_mul, eval_C, eval_X, eval_one]
    refine ⟨fun hx ↦ ⟨2 * x + 1, (mem_realZeroSet_iff hg_ne).mpr hx, by ring⟩,
      fun ⟨y, hy, hyx⟩ ↦ ?_⟩
    rw [mem_realZeroSet_iff hg_ne] at hy
    rw [← hyx, show 2 * ((y - 1) / 2) + 1 = y by ring]; exact hy
  rw [hzero_p, hzero_q, card_image_of_injective _ (fun a b hab ↦ by linarith),
    card_image_of_injective _ (fun a b hab ↦ by linarith)]
  let y₀ : ℝ := 2 * r₀ + 1
  have hy₀_not_pm1 : y₀ ∉ ({-1, 1} : Finset ℝ) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, y₀]; push Not
    exact ⟨fun h1 ↦ hr₀_m1 (by linarith), fun h2 ↦ hr₀_0 (by linarith)⟩
  have hy₀_dvd : (X - C y₀) ^ 2 ∣ q₀ := by
    obtain ⟨g, hg⟩ := hr₀
    have hcomp : q₀ = (C (1 / 2 : ℝ) * (X - 1) - C r₀) ^ 2 * g.comp (C (1 / 2 : ℝ) * (X - 1)) := by
      have h0 := congrArg (fun f : ℝ[X] ↦ f.comp (C (1 / 2 : ℝ) * (X - 1))) hg
      simpa only [mul_comp, pow_comp, sub_comp, X_comp, C_comp] using h0
    have hlin : C (1 / 2 : ℝ) * (X - 1) - C r₀ = C (1 / 2 : ℝ) * (X - C y₀) := by
      have hhalf : C (1 / 2 : ℝ) * C y₀ = C r₀ + C (1 / 2 : ℝ) := by
        rw [← C_mul, ← C_add]; congr 1; dsimp only [y₀]; ring
      rw [mul_sub, mul_one, mul_sub, hhalf]; ring
    rw [hlin, mul_pow] at hcomp
    refine ⟨C ((1 / 2 : ℝ) ^ 2) * g.comp (C (1 / 2 : ℝ) * (X - 1)), ?_⟩
    rw [hcomp]; simp only [map_pow]; ring
  have hy₀_root : q₀.eval y₀ = 0 := by
    obtain ⟨g, hg⟩ := hy₀_dvd; rw [hg]; simp
  have hy₀_der : q₀.derivative.eval y₀ = 0 := by
    obtain ⟨g, hg⟩ := hy₀_dvd
    rw [hg, derivative_mul, derivative_pow, derivative_sub, derivative_X, derivative_C]
    simp
  have hy₀_gstep : (gkpStepOp v u q₀).eval y₀ = 0 := by
    rw [eval_gkpStepOp, hy₀_der, hy₀_root]; ring
  set q := gkpStepOp v u q₀; have hq : q ≠ 0 := gkpStepOp_ne_zero h hq₀_ne
  set S : Finset ℝ := realZeroSet q₀ ∪ {-1, 1}
  have hm1_ne_p1 : (-1 : ℝ) ≠ 1 := by norm_num
  have hM2 : 2 ≤ S.card := (card_pair hm1_ne_p1).symm.trans_le (card_le_card subset_union_right)
  set emb : Fin S.card ↪o ℝ := S.orderEmbOfFin rfl
  have hex : ∀ i : Fin (S.card - 1),
      ∃ r ∈ Set.Ioo (emb ⟨i.1, by omega⟩) (emb ⟨i.1 + 1, by omega⟩), q.eval r = 0 := fun i ↦ by
    refine exists_root_gkpStepOp_Ioo_of_consecutive h hq₀_ne
      (emb.strictMono (Fin.mk_lt_mk.mpr (Nat.lt_succ_self i.1)))
      (orderEmbOfFin_mem S rfl _) (orderEmbOfFin_mem S rfl _) fun x hx hxS ↦ ?_
    obtain ⟨k, rfl⟩ := (range_orderEmbOfFin S rfl ▸ hxS : x ∈ Set.range emb)
    have hk1 := Fin.lt_def.mp (emb.lt_iff_lt.mp hx.1)
    have hk2 := Fin.lt_def.mp (emb.lt_iff_lt.mp hx.2)
    dsimp only at hk1 hk2; omega
  choose r hr_mem hr_eval using hex
  have hr_sm : StrictMono r := fun i j hij ↦ by
    have := emb.monotone
      (show (⟨i.1 + 1, by omega⟩ : Fin S.card) ≤ ⟨j.1, by omega⟩ from Fin.mk_le_mk.mpr (by omega))
    linarith [(hr_mem i).2, (hr_mem j).1]
  let R₀ : Finset ℝ := Finset.univ.image r
  have hR₀_card : R₀.card = S.card - 1 := by
    rw [Finset.card_image_of_injective _ hr_sm.injective, Finset.card_univ, Fintype.card_fin]
  have hR₀_not_S : ∀ x ∈ R₀, x ∉ S := fun x hx hxS ↦ by
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨k, hk⟩ := (range_orderEmbOfFin S rfl ▸ hxS : r i ∈ Set.range emb)
    have hk1 := Fin.lt_def.mp (emb.lt_iff_lt.mp (hk ▸ (hr_mem i).1))
    have hk2 := Fin.lt_def.mp (emb.lt_iff_lt.mp (hk ▸ (hr_mem i).2))
    dsimp only at hk1 hk2; omega
  let B : Finset ℝ := realZeroSet q₀ ∩ {-1, 1}
  have hy₀_mem_S : y₀ ∈ S :=
    Finset.mem_union_left _ ((mem_realZeroSet_iff hq₀_ne).mpr hy₀_root)
  have hy₀_not_R₀ : y₀ ∉ R₀ := fun hmem ↦ hR₀_not_S y₀ hmem hy₀_mem_S
  have hy₀_not_B : y₀ ∉ B := fun hmem ↦ hy₀_not_pm1 (Finset.mem_inter.mp hmem).2
  have hy₀_not_union : y₀ ∉ R₀ ∪ B :=
    fun hmem ↦ (Finset.mem_union.mp hmem).elim hy₀_not_R₀ hy₀_not_B
  have hsub_q : insert y₀ (R₀ ∪ B) ⊆ realZeroSet q := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx'
    · exact (mem_realZeroSet_iff hq).mpr hy₀_gstep
    · rcases Finset.mem_union.mp hx' with hxR | hxB
      · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hxR
        exact (mem_realZeroSet_iff hq).mpr (hr_eval i)
      · obtain ⟨hxp, hbpm⟩ := Finset.mem_inter.mp hxB
        have hxsq : 1 - x ^ 2 = 0 := by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hbpm
          rcases hbpm with rfl | rfl <;> norm_num
        refine (mem_realZeroSet_iff hq).mpr ?_
        rw [eval_gkpStepOp, hxsq, (mem_realZeroSet_iff hq₀_ne).mp hxp]; ring
  have hdisj : Disjoint R₀ B := Finset.disjoint_left.mpr fun x hxR hxB ↦
    hR₀_not_S x hxR ((Finset.inter_subset_right.trans subset_union_right) hxB)
  have hcard_id : S.card + B.card = (realZeroSet q₀).card + 2 := by
    simpa only [S, B, card_pair hm1_ne_p1] using
      Finset.card_union_add_card_inter (realZeroSet q₀) ({-1, 1} : Finset ℝ)
  have hunion_card : (insert y₀ (R₀ ∪ B)).card = (S.card - 1) + B.card + 1 := by
    rw [Finset.card_insert_of_notMem hy₀_not_union, Finset.card_union_of_disjoint hdisj, hR₀_card]
  have hle : (S.card - 1) + B.card + 1 ≤ (realZeroSet q).card :=
    hunion_card ▸ Finset.card_le_card hsub_q
  omega

private lemma gkpLinComb_doubleRoot_eval_zero_ne_zero {v u : ℝ} (h : |v| + u < 0)
    {l : ℕ} (hl : 1 ≤ l) {m : ℕ} (hm : 2 ≤ m) :
    (gkpLinComb v u (doubleRootGamma v u l) 2 m).eval 0 ≠ 0 := by
  let γ := doubleRootGamma v u l
  have huv : u + v < 0 := by have := le_abs_self v; linarith
  rw [eval_gkpLinComb]
  have hterm : ∀ j ∈ range 3, γ j * (shiftedGkpSeq v u (m - j)).eval 0 =
      (u + v) ^ (m - 2) * (γ j * (u + v) ^ (2 - j)) := fun j hj ↦ by
    have hj2 : j ≤ 2 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hev0 : (shiftedGkpSeq v u (m - j)).eval 0 = (u + v) ^ (m - j) := by
      induction (m - j) with
      | zero => simp
      | succ r ih => rw [shiftedGkpSeq_succ, ← coe_evalRingHom]; simp [ih, pow_succ']
    rw [hev0, show m - j = (m - 2) + (2 - j) by omega, pow_add]; ring
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, ← eval_charPoly, charPoly_doubleRootGamma]
  simp only [eval_pow, eval_sub, eval_X, eval_C]
  have hl_pos : (0 : ℝ) < 2 * (l : ℝ) := by positivity
  exact mul_ne_zero (pow_ne_zero _ huv.ne) (pow_ne_zero 2 (by linarith))

private lemma gkpLinComb_doubleRoot_eval_neg_one_ne_zero {v u : ℝ} (h : |v| + u < 0)
    {l : ℕ} (hl : 1 ≤ l) {m : ℕ} (hm : 2 ≤ m) :
    (gkpLinComb v u (doubleRootGamma v u l) 2 m).eval (-1) ≠ 0 := by
  let γ := doubleRootGamma v u l
  have hu : u < 0 := by have := abs_nonneg v; linarith
  have huv_neg : u - v < 0 := by have := neg_le_abs v; linarith
  rw [eval_gkpLinComb_reflection v u γ hm, show -1 - (-1 : ℝ) = 0 by ring, eval_gkpLinComb]
  have hterm : ∀ j ∈ range 3, ((-1 : ℝ) ^ j * γ j) * (shiftedGkpSeq (-v) u (m - j)).eval 0 =
      (-1 : ℝ) ^ 2 * (u - v) ^ (m - 2) * (γ j * (-u + v) ^ (2 - j)) := fun j hj ↦ by
    have hj2 : j ≤ 2 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hev0 : (shiftedGkpSeq (-v) u (m - j)).eval 0 = (u - v) ^ (m - j) := by
      have : u + -v = u - v := by ring
      rw [← this]
      induction (m - j) with
      | zero => simp
      | succ r ih => rw [shiftedGkpSeq_succ, ← coe_evalRingHom]; simp [ih, pow_succ']
    have hpow1 : (-1 : ℝ) ^ j = (-1 : ℝ) ^ 2 * (-1 : ℝ) ^ (2 - j) := by
      rw [← pow_add, show 2 + (2 - j) = j + 2 * (2 - j) by omega, pow_add, pow_mul, neg_one_sq,
        one_pow, mul_one]
    have hpow2 : (-1 : ℝ) ^ (2 - j) * (u - v) ^ (2 - j) = (-u + v) ^ (2 - j) := by
      rw [← mul_pow]; congr 1; ring
    rw [hev0, show m - j = (m - 2) + (2 - j) by omega, pow_add, hpow1]
    linear_combination (-1 : ℝ) ^ 2 * (u - v) ^ (m - 2) * γ j * hpow2
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, ← eval_charPoly, charPoly_doubleRootGamma]
  simp only [eval_pow, eval_sub, eval_X, eval_C]
  have hl_pos : (0 : ℝ) < 2 * (l : ℝ) := by positivity
  exact mul_ne_zero (pow_ne_zero m (by norm_num))
    (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 (by norm_num)) (pow_ne_zero _ huv_neg.ne))
      (pow_ne_zero 2 (by linarith)))

private lemma gkpLinComb_doubleRoot_card_realZeroSet_aux {v u : ℝ} (h : |v| + u < 0)
    {l : ℕ} (hl : 1 ≤ l) {n : ℕ} (hn : 2 ≤ n) :
    (gkpLinComb v u (doubleRootGamma v u l) 2 n).natDegree = n ∧
      (realZeroSet (gkpLinComb v u (doubleRootGamma v u l) 2 n)).card = n - 2 := by
  let γ := doubleRootGamma v u l
  have hγ0 : γ 0 ≠ 0 := by simp [γ, doubleRootGamma]
  have hdeg : (gkpLinComb v u γ 2 n).natDegree = n := natDegree_gkpLinComb_doubleRoot h l hn
  refine ⟨hdeg, ?_⟩
  have hlo : n - 2 ≤ (realZeroSet (gkpLinComb v u γ 2 n)).card :=
    sub_le_card_realZeroSet_gkpLinComb h hγ0 hn
  have hle_deg : (realZeroSet (gkpLinComb v u γ 2 n)).card ≤ n := by
    rw [realZeroSet_def]
    exact (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' _).trans_eq hdeg)
  have hnot_all : ¬ AllRealSimpleZeros (gkpLinComb v u γ 2 n) := by
    intro hsimple
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (eventually_not_allRealSimpleZeros_doubleRoot h hl)
    exact hN (max n N) (le_max_right _ _)
      (allRealSimpleZeros_gkpLinComb_of_le h γ hn hsimple (le_max_left _ _))
  have hne_n : (realZeroSet (gkpLinComb v u γ 2 n)).card ≠ n := fun hc ↦
    hnot_all (allRealSimpleZeros_iff_card_eq_natDegree.mpr
      ⟨gkpLinComb_ne_zero_of_abs_add_lt h hγ0 hn, hc.trans hdeg.symm⟩)
  have hne_nm1 : (realZeroSet (gkpLinComb v u γ 2 n)).card ≠ n - 1 := by
    intro hc
    set q := gkpLinComb v u γ 2 n
    have hq_ne : q ≠ 0 := gkpLinComb_ne_zero_of_abs_add_lt h hγ0 hn
    have hq0_ne : q.eval 0 ≠ 0 := gkpLinComb_doubleRoot_eval_zero_ne_zero h hl hn
    have hqm1_ne : q.eval (-1) ≠ 0 := gkpLinComb_doubleRoot_eval_neg_one_ne_zero h hl hn
    let M : ℝ[X] := ∏ r ∈ realZeroSet q, (X - C r)
    have hM_monic : M.Monic := monic_prod_of_monic _ _ fun _ _ ↦ monic_X_sub_C _
    have hM_deg : M.natDegree = n - 1 := by
      rw [natDegree_prod_of_monic _ _ fun _ _ ↦ monic_X_sub_C _]
      simp [hc]
    have hM_dvd : M ∣ q := by
      refine Finset.prod_dvd_of_coprime (fun a _ b _ hab ↦ ?_) fun r hr ↦
        dvd_iff_isRoot.mpr ((mem_realZeroSet_iff hq_ne).mp hr)
      exact isCoprime_X_sub_C_of_isUnit_sub (IsUnit.mk0 (a - b) (sub_ne_zero.mpr hab))
    obtain ⟨L, hq_eq⟩ := hM_dvd
    have hL_ne : L ≠ 0 := right_ne_zero_of_mul (hq_eq ▸ hq_ne)
    have hL_deg : L.natDegree = 1 := by
      have hd := congrArg natDegree hq_eq
      rw [hdeg, natDegree_mul hM_monic.ne_zero hL_ne, hM_deg] at hd; omega
    have hL_c1 : L.coeff 1 ≠ 0 := fun hz ↦ by
      have : L.leadingCoeff = 0 := by rw [leadingCoeff, hL_deg, hz]
      exact leadingCoeff_ne_zero.mpr hL_ne this
    let r₀ : ℝ := -L.coeff 0 / L.coeff 1
    have hL_lin : L = C (L.coeff 1) * X + C (L.coeff 0) := by
      conv_lhs => rw [L.as_sum_range' 2 (by omega)]
      rw [Finset.sum_range_succ, Finset.sum_range_one]
      simp only [← C_mul_X_pow_eq_monomial, pow_zero, pow_one, mul_one, add_comm]
    have hL_eval : L.eval r₀ = 0 := by
      rw [hL_lin]
      simp only [eval_add, eval_mul, eval_C, eval_X]
      dsimp only [r₀]; field_simp [hL_c1]; ring
    have hr₀_mem : r₀ ∈ realZeroSet q :=
      (mem_realZeroSet_iff hq_ne).mpr (by rw [hq_eq, eval_mul, hL_eval, mul_zero])
    have hr₀_dvd_M : (X - C r₀) ∣ M := Finset.dvd_prod_of_mem _ hr₀_mem
    have hr₀_dvd_L : (X - C r₀) ∣ L := dvd_iff_isRoot.mpr hL_eval
    have hr₀_dvd : (X - C r₀) ^ 2 ∣ q := by
      rw [hq_eq, sq]; exact mul_dvd_mul hr₀_dvd_M hr₀_dvd_L
    have hr₀_0 : r₀ ≠ 0 := fun h0 ↦ hq0_ne (h0 ▸ (mem_realZeroSet_iff hq_ne).mp hr₀_mem)
    have hr₀_m1 : r₀ ≠ -1 := fun hm1 ↦ hqm1_ne (hm1 ▸ (mem_realZeroSet_iff hq_ne).mp hr₀_mem)
    have hlt_step := card_realZeroSet_lt_of_double_root h hq_ne hr₀_dvd hr₀_0 hr₀_m1
    rw [← gkpLinComb_succ v u γ hn, hc] at hlt_step
    have hdeg_n1 : (gkpLinComb v u γ 2 (n + 1)).natDegree = n + 1 :=
      natDegree_gkpLinComb_doubleRoot h l (by omega)
    have hle_deg_n1 : (realZeroSet (gkpLinComb v u γ 2 (n + 1))).card ≤ n + 1 := by
      rw [realZeroSet_def]
      exact (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' _).trans_eq hdeg_n1)
    have hsimple_n1 : AllRealSimpleZeros (gkpLinComb v u γ 2 (n + 1)) :=
      allRealSimpleZeros_iff_card_eq_natDegree.mpr
        ⟨gkpLinComb_ne_zero_of_abs_add_lt h hγ0 (by omega), by omega⟩
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (eventually_not_allRealSimpleZeros_doubleRoot h hl)
    exact hN (max (n + 1) N) (le_max_right _ _)
      (allRealSimpleZeros_gkpLinComb_of_le h γ (by omega) hsimple_n1 (le_max_left _ _))
  have hcard_bounds : n - 2 ≤ (realZeroSet (gkpLinComb v u γ 2 n)).card ∧
      (realZeroSet (gkpLinComb v u γ 2 n)).card ≤ n := ⟨hlo, hle_deg⟩
  change (realZeroSet (gkpLinComb v u γ 2 n)).card = n - 2
  omega

private lemma countP_im_ne_zero_of_roots_card {q : ℝ[X]} (hq_ne : q ≠ 0) {n : ℕ}
    (hn : 2 ≤ n) (hdeg : q.natDegree = n) (hcard_roots : q.roots.card = n - 2) :
    ((q.map (algebraMap ℝ ℂ)).roots.countP (fun z : ℂ ↦ z.im ≠ 0)) = 2 := by
  let ι : ℝ →+* ℂ := algebraMap ℝ ℂ
  have hι : Function.Injective ι := Complex.ofReal_injective
  have hqC_ne : q.map ι ≠ 0 := Polynomial.map_ne_zero hq_ne
  have hsplit : (q.map ι).Splits := IsAlgClosed.splits (q.map ι)
  have hqC_card : (q.map ι).roots.card = n := by
    rw [Polynomial.splits_iff_card_roots.mp hsplit,
      Polynomial.natDegree_map_eq_of_injective hι, hdeg]
  have hrm_eq : ∀ r : ℝ, (q.map ι).rootMultiplicity (ι r) = q.rootMultiplicity r := fun r ↦ by
    refine le_antisymm ?_ ?_
    · rw [Polynomial.le_rootMultiplicity_iff hq_ne]
      have hdv : (X - C (ι r)) ^ (q.map ι).rootMultiplicity (ι r) ∣ q.map ι :=
        Polynomial.pow_rootMultiplicity_dvd _ _
      have hmon : ((X - C r) ^ (q.map ι).rootMultiplicity (ι r)).Monic := (monic_X_sub_C r).pow _
      rw [← Polynomial.modByMonic_eq_zero_iff_dvd hmon]
      apply Polynomial.map_injective ι hι
      rw [Polynomial.map_zero, Polynomial.map_modByMonic ι hmon, Polynomial.map_pow,
        Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
      exact (Polynomial.modByMonic_eq_zero_iff_dvd ((monic_X_sub_C (ι r)).pow _)).mpr hdv
    · rw [Polynomial.le_rootMultiplicity_iff hqC_ne]
      simpa using Polynomial.map_dvd ι (Polynomial.pow_rootMultiplicity_dvd q r)
  have hfilt : (q.map ι).roots.filter (fun z : ℂ ↦ z.im = 0) = q.roots.map ι := by
    ext z
    rw [Multiset.count_filter]
    by_cases him : z.im = 0
    · have hz : z = ι z.re := Complex.ext rfl (by simp [ι, him])
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd him h), hz, Multiset.count_map_eq_count' _ _ hι,
        Polynomial.count_roots, Polynomial.count_roots, hrm_eq]
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h him), eq_comm, Multiset.count_eq_zero]
      intro hz
      obtain ⟨r, _, rfl⟩ := Multiset.mem_map.mp hz
      exact him (by simp [ι])
  have hcard_im0 : (q.map ι).roots.countP (fun z : ℂ ↦ z.im = 0) = n - 2 := by
    rw [Multiset.countP_eq_card_filter, hfilt, Multiset.card_map, hcard_roots]
  have hpart := Multiset.card_eq_countP_add_countP (fun z : ℂ ↦ z.im ≠ 0) (q.map ι).roots
  have hnot : (q.map ι).roots.countP (fun z : ℂ ↦ ¬ z.im ≠ 0) = n - 2 :=
    (Multiset.countP_congr rfl fun z _ ↦ propext not_not).trans hcard_im0
  dsimp only [ι] at hqC_card hpart hnot
  omega

/-- **Lemma 6.4**: let `|v| + u < 0`, `l ≥ 1`, and `P(x) = (x - u - v + 2l)^2`. Then for every
`n ≥ 2`, `q_n^{v, u}(x) = \sum_{j=0}^2 \gamma_j s_{n-j}^{v, u}(2x + 1)` has degree `n`, `n - 2`
simple real zeros (`q_n^{v, u}.roots.Nodup` and `q_n^{v, u}.roots.card = n - 2`), and always
exactly two strictly non-real complex zeros. -/
theorem gkpLinComb_doubleRoot_card_realZeroSet_eq_sub_two {v u : ℝ} (h : |v| + u < 0)
    {l : ℕ} (hl : 1 ≤ l) {n : ℕ} (hn : 2 ≤ n) :
    let q := gkpLinComb v u (doubleRootGamma v u l) 2 n
    q.natDegree = n ∧ q.roots.Nodup ∧ q.roots.card = n - 2 ∧
      (realZeroSet q).card = n - 2 ∧
      ((q.map (algebraMap ℝ ℂ)).roots.countP (fun z : ℂ ↦ z.im ≠ 0)) = 2 := by
  intro q
  let γ := doubleRootGamma v u l
  have hγ0 : γ 0 ≠ 0 := by simp [γ, doubleRootGamma]
  have hq_ne : q ≠ 0 := gkpLinComb_ne_zero_of_abs_add_lt h hγ0 hn
  obtain ⟨hdeg, hreal⟩ := gkpLinComb_doubleRoot_card_realZeroSet_aux h hl hn
  have hreal_succ := (gkpLinComb_doubleRoot_card_realZeroSet_aux (n := n + 1) h hl (by omega)).2
  have hnodup : q.roots.Nodup := by
    rw [Multiset.nodup_iff_count_le_one]
    intro r₀
    by_contra hgt
    have hle2 : 2 ≤ q.rootMultiplicity r₀ := by rw [← Polynomial.count_roots]; omega
    have hdvd : (X - C r₀) ^ 2 ∣ q := (Polynomial.le_rootMultiplicity_iff hq_ne).mp hle2
    have hroot : q.eval r₀ = 0 := by
      have h1 : (X - C r₀) ∣ q := dvd_trans (dvd_pow_self _ (by norm_num : 2 ≠ 0)) hdvd
      exact dvd_iff_isRoot.mp h1
    have hr₀_0 : r₀ ≠ 0 := fun h0 ↦
      gkpLinComb_doubleRoot_eval_zero_ne_zero h hl hn (h0 ▸ hroot)
    have hr₀_m1 : r₀ ≠ -1 := fun hm1 ↦
      gkpLinComb_doubleRoot_eval_neg_one_ne_zero h hl hn (hm1 ▸ hroot)
    have hlt := card_realZeroSet_lt_of_double_root h hq_ne hdvd hr₀_0 hr₀_m1
    rw [← gkpLinComb_succ v u γ hn, hreal] at hlt
    change n - 2 + 1 < (realZeroSet (gkpLinComb v u γ 2 (n + 1))).card at hlt
    rw [hreal_succ] at hlt
    omega
  have hcard_roots : q.roots.card = n - 2 := by
    rw [← Multiset.toFinset_card_of_nodup hnodup, ← realZeroSet_def, hreal]
  exact ⟨hdeg, hnodup, hcard_roots, hreal,
    countP_im_ne_zero_of_roots_card hq_ne hn hdeg hcard_roots⟩

end Lemma64DoubleRootExample

section Section62Conjecture

/-- Open conjecture from Section 6.2 (`GKP-pol-para-arxiv.tex`, lines 1382–1384): if `|v| + u < 0`
and `P(x) = \sum_{j=0}^K \gamma_j x^{K - j}` (with `\gamma_0 = 1`) satisfies
`P(u + v - 2l) ≠ 0` and `P(-u + v + 2l) ≠ 0` for all `l : ℕ`, then for all sufficiently large `n`
all complex zeros of `q_n^{v, u}` are real (`(gkpLinComb v u γ K n).Splits`).
(This replaces the source's `P(±(u + v - 2l)) ≠ 0` and superscript `q_n^{u, v}` typo with the
repaired non-vanishing condition and `q_n^{v, u}`; see
`gkpLinCombConjecture_printed_sign_counterexample`.) -/
def GkpLinCombConjecture : Prop :=
  ∀ {v u : ℝ}, |v| + u < 0 → ∀ (K : ℕ) (γ : ℕ → ℝ), γ 0 = 1 →
    (∀ l : ℕ, (charPoly γ K).eval (u + v - 2 * (l : ℝ)) ≠ 0 ∧
      (charPoly γ K).eval (-u + v + 2 * (l : ℝ)) ≠ 0) →
    ∃ n₀ ≥ K, ∀ n ≥ n₀, (gkpLinComb v u γ K n).Splits

/-- Definitional unfolding of `GkpLinCombConjecture`. -/
theorem gkpLinCombConjecture_def :
    GkpLinCombConjecture ↔
      ∀ {v u : ℝ}, |v| + u < 0 → ∀ (K : ℕ) (γ : ℕ → ℝ), γ 0 = 1 →
        (∀ l : ℕ, (charPoly γ K).eval (u + v - 2 * (l : ℝ)) ≠ 0 ∧
          (charPoly γ K).eval (-u + v + 2 * (l : ℝ)) ≠ 0) →
        ∃ n₀ ≥ K, ∀ n ≥ n₀, (gkpLinComb v u γ K n).Splits :=
  Iff.rfl

/-- Counterexample showing that the printed non-vanishing hypothesis `P(±(u + v - 2l)) ≠ 0` in the
Section 6.2 Conjecture (`GKP-pol-para-arxiv.tex:1383`) fails without replacing `-(u + v - 2l)` by
`-u + v + 2l`: for `v = 1/2`, `u = -2`, `K = 2`, and `P(x) = (x - 9/2)^2`, we have
`P(±(u + v - 2l)) ≠ 0` (and `P(-u - v + 2l) ≠ 0`) for every `l : ℕ`, yet by reflection and
Lemma 6.4 (`gkpLinComb_doubleRoot_card_realZeroSet_eq_sub_two`) the polynomial `q_n^{v, u}` has
two strictly non-real complex zeros and does not split over `ℝ` for every `n ≥ 2`. -/
theorem gkpLinCombConjecture_printed_sign_counterexample :
    let v : ℝ := 1 / 2; let u : ℝ := -2; let K : ℕ := 2
    let γ : ℕ → ℝ := fun j ↦ if j = 0 then 1 else if j = 1 then -9 else 81 / 4
    let P : ℝ[X] := charPoly γ K
    |v| + u < 0 ∧ γ 0 = 1 ∧ γ K ≠ 0 ∧ P = (X - C (9 / 2)) ^ 2 ∧
      (∀ l : ℕ, P.eval (u + v - 2 * (l : ℝ)) ≠ 0 ∧
        P.eval (-(u + v - 2 * (l : ℝ))) ≠ 0 ∧ P.eval (-u - v + 2 * (l : ℝ)) ≠ 0) ∧
      ∀ n ≥ 2, ¬ (gkpLinComb v u γ K n).Splits ∧
        (((gkpLinComb v u γ K n).map (algebraMap ℝ ℂ)).roots.countP
          (fun z : ℂ ↦ z.im ≠ 0)) = 2 := by
  dsimp only
  set γ : ℕ → ℝ := fun j ↦ if j = 0 then 1 else if j = 1 then -9 else 81 / 4
  set P : ℝ[X] := charPoly γ 2
  have hv_u : |(1 / 2 : ℝ)| + (-2) < 0 := by norm_num
  have hv_u' : |(-(1 / 2 : ℝ))| + (-2) < 0 := by norm_num
  have hγ0 : γ 0 = 1 := by simp [γ]
  have hγ2 : γ 2 ≠ 0 := by norm_num [γ]
  have hP_eq : P = (X - C (9 / 2)) ^ 2 := by
    have h0 : γ 0 = 1 := rfl
    have h1 : γ 1 = -9 := by norm_num [γ]
    have h2 : γ 2 = 81 / 4 := by norm_num [γ]
    dsimp only [P]
    rw [charPoly_def, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one,
      Nat.sub_zero, show 2 - 1 = 1 by rfl, Nat.sub_self, pow_zero, pow_one, mul_one,
      h0, h1, h2, sub_sq]
    have hC1 : (C 1 : ℝ[X]) = 1 := map_one C
    have hC2 : (2 : ℝ[X]) = C 2 := (map_ofNat C 2).symm
    have hC9 : (2 : ℝ[X]) * X * C (9 / 2) = X * C 9 := by
      rw [hC2, mul_right_comm, ← map_mul]; norm_num
    have hCm9 : C (-9 : ℝ) = -C 9 := map_neg C 9
    have hC81 : C (9 / 2 : ℝ) ^ 2 = C (81 / 4) := by rw [← map_pow]; norm_num
    rw [hC1, hC9, hCm9, hC81]; ring
  have hne : ∀ l : ℕ, P.eval (-2 + 1 / 2 - 2 * (l : ℝ)) ≠ 0 ∧
      P.eval (-(-2 + 1 / 2 - 2 * (l : ℝ))) ≠ 0 ∧
      P.eval (-(-2) - 1 / 2 + 2 * (l : ℝ)) ≠ 0 := fun l ↦ by
    rw [hP_eq]; simp only [eval_pow, eval_sub, eval_X, eval_C]
    refine ⟨pow_ne_zero 2 (by linarith), pow_ne_zero 2 fun h ↦ ?_, pow_ne_zero 2 fun h ↦ ?_⟩
    · have : 2 * l = 3 := by
        exact_mod_cast (show ((2 * l : ℕ) : ℝ) = ((3 : ℕ) : ℝ) by push_cast; linarith)
      omega
    · have : 2 * l = 3 := by
        exact_mod_cast (show ((2 * l : ℕ) : ℝ) = ((3 : ℕ) : ℝ) by push_cast; linarith)
      omega
  refine ⟨hv_u, hγ0, hγ2, hP_eq, hne, fun n hn ↦ ?_⟩
  let q := gkpLinComb (1 / 2) (-2) γ 2 n
  let q' := gkpLinComb (-(1 / 2)) (-2) (doubleRootGamma (-(1 / 2)) (-2) 1) 2 n
  have hrefl : q = (-1 : ℝ) ^ n • q'.comp (-1 - X) := by
    dsimp only [q, q']
    rw [gkpLinComb_reflection (1 / 2) (-2) γ hn]
    congr 2; simp only [gkpLinComb_def]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj3 : j < 3 := Finset.mem_range.mp hj
    rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2) with rfl | rfl | rfl <;>
      norm_num [γ, doubleRootGamma]
  have hq'_res := gkpLinComb_doubleRoot_card_realZeroSet_eq_sub_two hv_u' (l := 1) le_rfl hn
  obtain ⟨_, hq'_nodup, hq'_card, _, _⟩ := hq'_res
  have hq_ne : q ≠ 0 := gkpLinComb_ne_zero_of_abs_add_lt hv_u (by norm_num [hγ0]) hn
  have hq_deg : q.natDegree = n :=
    natDegree_gkpLinComb_of_abs_add_lt hv_u (by norm_num [hγ0]) hn
  have hq'_ne : q' ≠ 0 := gkpLinComb_ne_zero_of_abs_add_lt hv_u'
    (by simp [doubleRootGamma]) hn
  have hinv : ∀ p : ℝ[X], (p.comp (-1 - X)).comp (-1 - X) = p := fun p ↦ by
    rw [comp_assoc]; convert comp_X using 2; ext; simp
  have hcomp_ne : q'.comp (-1 - X) ≠ 0 := fun hz ↦ hq'_ne (by
    have h0 := congrArg (fun p : ℝ[X] ↦ p.comp (-1 - X)) hz
    rwa [hinv, zero_comp] at h0)
  have hrm_eq : ∀ r : ℝ, q.rootMultiplicity r = q'.rootMultiplicity (-1 - r) := fun r ↦ by
    rw [hrefl, Algebra.smul_def, ← C_eq_algebraMap,
      rootMultiplicity_C_mul (pow_ne_zero n (by norm_num))]
    refine le_antisymm ?_ ?_
    · rw [Polynomial.le_rootMultiplicity_iff hq'_ne]
      obtain ⟨s, hs⟩ := Polynomial.pow_rootMultiplicity_dvd (q'.comp (-1 - X)) r
      have h0 := congrArg (fun p : ℝ[X] ↦ p.comp (-1 - X)) hs
      rw [hinv, mul_comp, pow_comp, sub_comp, X_comp, C_comp,
        show (-1 - X - C r : ℝ[X]) = -(X - C (-1 - r)) by
          simp only [map_sub, map_neg, map_one]; ring] at h0
      rcases Nat.even_or_odd ((q'.comp (-1 - X)).rootMultiplicity r) with hev | hodd
      · rw [hev.neg_pow] at h0; exact ⟨s.comp (-1 - X), h0⟩
      · rw [hodd.neg_pow, neg_mul] at h0
        exact ⟨-(s.comp (-1 - X)), by linear_combination h0⟩
    · rw [Polynomial.le_rootMultiplicity_iff hcomp_ne]
      obtain ⟨s, hs⟩ := Polynomial.pow_rootMultiplicity_dvd q' (-1 - r)
      have h0 := congrArg (fun p : ℝ[X] ↦ p.comp (-1 - X)) hs
      rw [mul_comp, pow_comp, sub_comp, X_comp, C_comp,
        show (-1 - X - C (-1 - r) : ℝ[X]) = -(X - C r) by
          simp only [map_sub, map_neg, map_one]; ring] at h0
      rcases Nat.even_or_odd (q'.rootMultiplicity (-1 - r)) with hev | hodd
      · rw [hev.neg_pow] at h0; exact ⟨s.comp (-1 - X), h0⟩
      · rw [hodd.neg_pow, neg_mul] at h0; exact ⟨-(s.comp (-1 - X)), by linear_combination h0⟩
  have hroots_eq : q.roots = q'.roots.map (fun y ↦ -1 - y) := by
    ext r
    have hbij : Function.Bijective (fun y : ℝ ↦ -1 - y) :=
      ⟨fun a b hab ↦ by linarith, fun y ↦ ⟨-1 - y, by ring⟩⟩
    have hcnt := Multiset.count_map_eq_count' (fun y : ℝ ↦ -1 - y) q'.roots hbij.injective
      (-1 - r)
    rw [show (-1 - (-1 - r) : ℝ) = r by ring] at hcnt
    rw [hcnt, Polynomial.count_roots, Polynomial.count_roots, hrm_eq]
  have hq_card : q.roots.card = n - 2 := by rw [hroots_eq, Multiset.card_map, hq'_card]
  refine ⟨fun hsp ↦ ?_, countP_im_ne_zero_of_roots_card hq_ne hn hq_deg hq_card⟩
  have hsp_card := Polynomial.splits_iff_card_roots.mp hsp
  dsimp only [q] at hsp_card hq_card hq_deg
  rw [hq_deg] at hsp_card
  omega

end Section62Conjecture

end Papers.arxiv_2607_06578
