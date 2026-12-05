module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martin Klazar, "The transcendence of
   $\mathrm{e}$ via formal power series", arXiv:2601.01019, https://arxiv.org/abs/2601.01019.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_01019.BeukersRationality
public import Papers.arxiv_2601_01019.Defs
public import Papers.arxiv_2601_01019.HilbertAux
public import Papers.arxiv_2601_01019.PartialFractions
public import Papers.arxiv_2601_01019.PoleAmplification
public import Mathlib.RingTheory.Binomial

import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Data.Fin.VecNotation

/-!
# Beukers–Bézivin–Robba Proof of the Transcendence of $\mathrm{e}$

This module formalizes the Beukers–Bézivin–Robba algebraic formal-power-series proof of the
transcendence of $\mathrm{e}$ over $\mathbb{Z}$ and $\mathbb{Q}$ from Section 2 of Martin Klazar's
paper *"The transcendence of $\mathrm{e}$ via formal power series"* (`arXiv:2601.01019v8`) under
standard Lean axioms:

1. **Transcendence of $\mathrm{e}$**:
   `beukers_exp_linear_combination_ne_zero` and `beukers_complex_exp_linear_combination_ne_zero`
   establish that $\sum_{j=1}^t b_j \mathrm{e}^{\alpha_j} \ne 0$ for nonzero $b_j \in \mathbb{Z}$
   and distinct $\alpha_j \in \mathbb{Z}$ by comparing the first-order pole decomposition of
   $(1 - X) V(X) - X^2 V'(X) = \sum_{j=1}^t b_j (1 - \alpha'_j X)^{-1}$ against the pole-order
   amplification theorem (`poly_mul_add_pow_mul_derivative_poles`) and the rationality criterion
   (`isRational_sum_factorial_mul_partial_sum`); `beukers_exp_relation_ne_zero` and
   `beukers_transcendental_exp_one` deduce transcendence of $\mathrm{e}$ over $\mathbb{Z}$ and
   $\mathbb{Q}$ in $\mathbb{R}$ and $\mathbb{C}$.
2. **Partial fraction binomial sign correction**:
   `invOneSubPowSeries_eq_mk_neg_one_pow_ring_choose` establishes the corrected binomial expansion
   $\beta (1 - \alpha X)^{-i} = \sum_{n \ge 0} (-1)^n \binom{-i}{n} \beta \alpha^n X^n$, while
   `partialFraction_binomial_sign_counterexample` and
   `not_forall_invOneSubPowSeries_eq_mk_ring_choose` exhibit an explicit counterexample and refute
   the universally quantified un-signed formula on canonical carriers.
3. **Non-degenerate benchmark witnesses**:
   concrete instantiations exercising `beukers_exp_linear_combination_ne_zero` and
   `beukers_complex_exp_linear_combination_ne_zero`.

## Main declarations

* `Papers.arxiv_2601_01019.beukers_exp_linear_combination_ne_zero`,
  `Papers.arxiv_2601_01019.beukers_complex_exp_linear_combination_ne_zero`,
  `Papers.arxiv_2601_01019.beukers_exp_relation_ne_zero`,
  `Papers.arxiv_2601_01019.beukers_transcendental_exp_one`: nonvanishing of integer exponential
  combinations and transcendence of $\mathrm{e}$.
* `Papers.arxiv_2601_01019.invOneSubPowSeries_eq_mk_neg_one_pow_ring_choose`,
  `Papers.arxiv_2601_01019.partialFraction_binomial_sign_counterexample`,
  `Papers.arxiv_2601_01019.not_forall_invOneSubPowSeries_eq_mk_ring_choose`: corrected binomial
  partial fraction expansion, counterexample at $(\alpha, i, \beta) = (1, 1, 1)$, and universal
  refutation of the un-signed expansion.
* `Papers.arxiv_2601_01019.benchmark_beukers_exp_linear_combination_ne_zero`,
  `Papers.arxiv_2601_01019.benchmark_beukers_complex_exp_linear_combination_ne_zero`: concrete
  non-degenerate benchmark instantiations.

## Source correspondence

`SFtwoP.tex` (`arXiv:2601.01019v8`, Section 2):

* Partial fraction binomial expansion (`lines 249–254`, line `252`):
  `invOneSubPowSeries_eq_mk_neg_one_pow_ring_choose`,
  `partialFraction_binomial_sign_counterexample`,
  `not_forall_invOneSubPowSeries_eq_mk_ring_choose`.
* Beukers–Bézivin–Robba transcendence proof (`lines 420–475`):
  `beukers_exp_linear_combination_ne_zero`,
  `beukers_complex_exp_linear_combination_ne_zero`,
  `beukers_exp_relation_ne_zero`,
  `beukers_transcendental_exp_one`.

## Formalization notes

* In `SFtwoP.tex` (`arXiv:2601.01019v8`, Section 2, line 252), the
  displayed binomial expansion of $\beta_{j,i} (1 - \alpha_j x)^{-i}$ omits the alternating sign
  factor $(-1)^n$ in $(-1)^n \binom{-i}{n} \beta_{j,i} \alpha_j^n x^n$.
  `partialFraction_binomial_sign_counterexample` refutes the un-signed formula at
  $(\alpha, i, \beta) = (1, 1, 1)$ (all nonzero/positive, realized by `geomPartialFractionRep`),
  `not_forall_invOneSubPowSeries_eq_mk_ring_choose` deduces the negation of the universally
  quantified un-signed identity under all standing hypotheses, and
  `invOneSubPowSeries_eq_mk_neg_one_pow_ring_choose` establishes the corrected identity with
  $(-1)^n$ for all $\alpha, \beta \in \mathbb{C}$ and $i \in \mathbb{N}$.
-/

public section

namespace Papers.arxiv_2601_01019

open PowerSeries
open scoped Nat Polynomial

/-! ### 1. Beukers–Bézivin–Robba proof of the transcendence of $\mathrm{e}$ -/

private theorem beukers_exp_linear_combination_pos_ne_zero
    {t : ℕ} (ht : 0 < t) (b : Fin t → ℤ) (hb : ∀ j, b j ≠ 0)
    (α : Fin t → ℕ) (hα : Function.Injective α) (hα_pos : ∀ j, 0 < α j) :
    ∑ j : Fin t, (b j : ℝ) * Real.exp (α j : ℝ) ≠ 0 := by
  intro hsum
  let j₀ : Fin t := ⟨0, ht⟩
  let A : ℝ := Finset.univ.sup' ⟨j₀, Finset.mem_univ j₀⟩ fun j ↦ (α j : ℝ)
  have hA : 1 ≤ A := by
    have h1 : (1 : ℝ) ≤ (α j₀ : ℝ) := by exact_mod_cast hα_pos j₀
    exact h1.trans (Finset.le_sup' (fun j ↦ (α j : ℝ)) (Finset.mem_univ j₀))
  let c₁ : ℝ := ∑ j : Fin t, |(b j : ℝ)|
  have hc₁ : 0 ≤ c₁ := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hu_bound : ∀ r : ℕ, |(beukersU b α r : ℝ)| ≤ c₁ * A ^ r := by
    intro r
    rw [beukersU_def]
    push_cast
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc
      ∑ j : Fin t, |(b j : ℝ) * (α j : ℝ) ^ r|
        = ∑ j : Fin t, |(b j : ℝ)| * (α j : ℝ) ^ r := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          have hnonneg : (0 : ℝ) ≤ (α j : ℝ) ^ r := by positivity
          rw [abs_mul, abs_of_nonneg hnonneg]
      _ ≤ ∑ j : Fin t, |(b j : ℝ)| * A ^ r := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          have hjA : (α j : ℝ) ≤ A :=
            Finset.le_sup' (fun j ↦ (α j : ℝ)) (Finset.mem_univ j)
          exact mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (Nat.cast_nonneg (α j)) hjA r) (abs_nonneg _)
      _ = c₁ * A ^ r := (Finset.sum_mul _ _ _).symm
  have hsum_term : ∀ j : Fin t,
      Summable (fun r : ℕ ↦ (b j : ℝ) * ((α j : ℝ) ^ r / (r ! : ℝ))) :=
    fun j ↦ (Real.summable_pow_div_factorial (α j : ℝ)).mul_left (b j : ℝ)
  have hsum_u : Summable (fun r : ℕ ↦ (beukersU b α r : ℝ) / (r ! : ℝ)) := by
    have heq : (fun r : ℕ ↦ (beukersU b α r : ℝ) / (r ! : ℝ)) =
        fun r : ℕ ↦ ∑ j : Fin t, (b j : ℝ) * ((α j : ℝ) ^ r / (r ! : ℝ)) := by
      ext r
      rw [beukersU_def]
      push_cast
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    rw [heq]
    exact summable_sum fun j _ ↦ hsum_term j
  have htsum_u : (∑' r : ℕ, (beukersU b α r : ℝ) / (r ! : ℝ)) = 0 := by
    have heq : (fun r : ℕ ↦ (beukersU b α r : ℝ) / (r ! : ℝ)) =
        fun r : ℕ ↦ ∑ j : Fin t, (b j : ℝ) * ((α j : ℝ) ^ r / (r ! : ℝ)) := by
      ext r
      rw [beukersU_def]
      push_cast
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    rw [heq, Summable.tsum_finsetSum fun j _ ↦ hsum_term j]
    have hexp_eq : ∀ j : Fin t,
        (∑' r : ℕ, (b j : ℝ) * ((α j : ℝ) ^ r / (r ! : ℝ))) =
          (b j : ℝ) * Real.exp (α j : ℝ) := by
      intro j
      rw [tsum_mul_left, Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum ℝ]
      simp [smul_eq_mul, div_eq_inv_mul]
    rw [Finset.sum_congr rfl fun j _ ↦ hexp_eq j]
    exact hsum
  have hV_bound : ∃ c ≥ 0, ∀ n : ℕ, |(beukersV b α n : ℝ)| ≤ c * A ^ n := by
    refine ⟨c₁ * A * Real.exp A, by positivity, fun n ↦ ?_⟩
    have hrat : (beukersV b α n : ℝ) =
        (n ! : ℝ) * ∑ r ∈ Finset.range (n + 1), (beukersU b α r : ℝ) / (r ! : ℝ) := by
      exact_mod_cast beukersV_rat_eq b α n
    have hsplit := hsum_u.sum_add_tsum_nat_add (n + 1)
    rw [htsum_u] at hsplit
    have htail : (∑ r ∈ Finset.range (n + 1), (beukersU b α r : ℝ) / (r ! : ℝ)) =
        - ∑' m : ℕ, (beukersU b α (m + (n + 1)) : ℝ) / ((m + (n + 1))! : ℝ) :=
      eq_neg_of_add_eq_zero_left hsplit
    let g : ℕ → ℝ := fun m ↦
      (n ! : ℝ) * ((beukersU b α (m + (n + 1)) : ℝ) / ((m + (n + 1))! : ℝ))
    let bound : ℕ → ℝ := fun m ↦ (c₁ * A * A ^ n) * (A ^ m / (m ! : ℝ))
    have hg_sum : Summable g := ((summable_nat_add_iff (n + 1)).mpr hsum_u).mul_left (n ! : ℝ)
    have hbound_sum : Summable bound :=
      (Real.summable_pow_div_factorial A).mul_left (c₁ * A * A ^ n)
    have hterm_le : ∀ m : ℕ, ‖g m‖ ≤ bound m := by
      intro m
      dsimp only [g, bound]
      have hn_nonneg : (0 : ℝ) ≤ (n ! : ℝ) := by positivity
      have hmn_nonneg : (0 : ℝ) ≤ ((m + (n + 1))! : ℝ) := by positivity
      rw [Real.norm_eq_abs, abs_mul, abs_div, abs_of_nonneg hn_nonneg,
        abs_of_nonneg hmn_nonneg]
      have hfact_mul : n ! * m ! ≤ (m + (n + 1))! := by
        have h1 : n ! * m ! ≤ (n + m)! :=
          Nat.le_of_dvd (Nat.factorial_pos _) (Nat.factorial_mul_factorial_dvd_factorial_add n m)
        have h2 : (n + m)! ≤ (m + (n + 1))! := Nat.factorial_le (by omega)
        exact h1.trans h2
      have hratio_le : (n ! : ℝ) / ((m + (n + 1))! : ℝ) ≤ 1 / (m ! : ℝ) := by
        rw [div_le_div_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos _))
          (Nat.cast_pos.mpr (Nat.factorial_pos _)), one_mul]
        exact_mod_cast hfact_mul
      have hu_m : |(beukersU b α (m + (n + 1)) : ℝ)| ≤ (c₁ * A * A ^ n) * A ^ m := by
        refine (hu_bound (m + (n + 1))).trans_eq ?_
        rw [pow_add, pow_add, pow_one]
        ring
      calc
        (n ! : ℝ) * (|(beukersU b α (m + (n + 1)) : ℝ)| / ((m + (n + 1))! : ℝ))
          = |(beukersU b α (m + (n + 1)) : ℝ)| * ((n ! : ℝ) / ((m + (n + 1))! : ℝ)) := by ring
        _ ≤ ((c₁ * A * A ^ n) * A ^ m) * (1 / (m ! : ℝ)) :=
            mul_le_mul hu_m hratio_le (by positivity) (by positivity)
        _ = (c₁ * A * A ^ n) * (A ^ m / (m ! : ℝ)) := by ring
    have htsum_le : ‖∑' m : ℕ, g m‖ ≤ ∑' m : ℕ, bound m :=
      (norm_tsum_le_tsum_norm hg_sum.norm).trans
        (hg_sum.norm.tsum_le_tsum hterm_le hbound_sum)
    have hbound_eq : (∑' m : ℕ, bound m) = (c₁ * A * Real.exp A) * A ^ n := by
      dsimp only [bound]
      rw [tsum_mul_left, Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum ℝ]
      simp [smul_eq_mul, div_eq_inv_mul]
      ring
    rw [hrat, htail, mul_neg, abs_neg, ← tsum_mul_left]
    change ‖∑' m : ℕ, g m‖ ≤ _
    exact htsum_le.trans_eq hbound_eq
  obtain ⟨_, _, _, _, hV_rat⟩ :=
    isRational_sum_factorial_mul_partial_sum ht b hb α hα hA hV_bound
  let V_C : ℂ⟦X⟧ := PowerSeries.map (Int.castRingHom ℂ) (PowerSeries.mk (beukersV b α))
  obtain ⟨pf₂, hpf₂, hord₂⟩ := poly_mul_add_pow_mul_derivative_poles
    (1 - Polynomial.X) 2 (c := -1) (by norm_num) hV_rat
  let pf₁ : PartialFractionRep := {
    polyPart := 0
    numPoles := t
    poleInv := fun j ↦ (α j : ℂ)
    poleOrder := fun _ ↦ 1
    coeff := fun j _ ↦ (b j : ℂ)
    poleInv_ne_zero := fun j ↦ Nat.cast_ne_zero.mpr (Nat.ne_of_gt (hα_pos j))
    poleInv_injective := fun j₁ j₂ h ↦ hα (Nat.cast_injective h)
    poleOrder_pos := fun _ ↦ Nat.one_pos
    topCoeff_ne_zero := fun j _ ↦ Int.cast_ne_zero.mpr (hb j)
  }
  have hpf_eq : pf₁.toPowerSeries = pf₂.toPowerSeries := by
    rw [hpf₂]
    ext n
    have hlhs : PowerSeries.coeff n pf₁.toPowerSeries = (beukersU b α n : ℂ) := by
      rw [PartialFractionRep.toPowerSeries_def, Polynomial.coe_zero, zero_add, map_sum]
      dsimp only [pf₁]
      simp only [Fin.sum_univ_one, Fin.val_zero, zero_add, PowerSeries.coeff_C_mul]
      have h0 : ∀ j : Fin t, PowerSeries.coeff n (invOneSubPowSeries (α j : ℂ) 1) =
          (α j : ℂ) ^ n := by
        intro j
        simp
      rw [beukersU_def]
      push_cast
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [h0 j]
    have hrhs : PowerSeries.coeff n
        (((1 - Polynomial.X : ℂ[X]) : ℂ⟦X⟧) * V_C + C (-1 : ℂ) * X ^ 2 * d⁄dX V_C) =
        (beukersU b α n : ℂ) := by
      have hpoly : ((1 - Polynomial.X : ℂ[X]) : ℂ⟦X⟧) = (1 : ℂ⟦X⟧) - X := by
        push_cast
        rfl
      have hC1 : C (-1 : ℂ) * X ^ 2 * d⁄dX V_C = -(X ^ 2 * d⁄dX V_C) := by
        rw [map_neg, map_one]
        ring
      rw [hpoly, hC1, sub_mul, one_mul, map_add, map_sub, map_neg]
      have hVc : ∀ m : ℕ, PowerSeries.coeff m V_C = (beukersV b α m : ℂ) := by
        intro m
        dsimp only [V_C]
        rw [PowerSeries.coeff_map, PowerSeries.coeff_mk]
        rfl
      cases n with
      | zero =>
        simp [hVc, beukersV_zero]
      | succ m =>
        rw [hVc (m + 1), PowerSeries.coeff_succ_X_mul, hVc m]
        have hderiv : PowerSeries.coeff (m + 1) (X ^ 2 * d⁄dX V_C) =
            (m : ℂ) * (beukersV b α m : ℂ) := by
          cases m with
          | zero =>
            rw [PowerSeries.coeff_X_pow_mul', ite_eq_right (by decide : ¬ 2 ≤ 1),
              Nat.cast_zero, zero_mul]
          | succ r =>
            rw [PowerSeries.coeff_X_pow_mul', ite_eq_left (by omega : 2 ≤ r + 2),
              show r + 2 - 2 = r by omega, PowerSeries.coeff_derivative, hVc (r + 1)]
            push_cast
            ring
        rw [hderiv, beukersV_succ]
        push_cast
        ring
    exact hlhs.trans hrhs.symm
  exact not_all_poles_ge_two_of_pole_order_one hpf_eq ⟨j₀, rfl⟩ hord₂

/-- Beukers–Bézivin–Robba theorem: for any $t > 0$, nonzero integers $b_1, \dots, b_t$, and
distinct integers $\alpha_1, \dots, \alpha_t$, $\sum_{j=1}^t b_j \mathrm{e}^{\alpha_j} \ne 0$. -/
theorem beukers_exp_linear_combination_ne_zero
    {t : ℕ} (ht : 0 < t) (b : Fin t → ℤ) (hb : ∀ j, b j ≠ 0)
    (α : Fin t → ℤ) (hα : Function.Injective α) :
    ∑ j : Fin t, (b j : ℝ) * Real.exp (α j : ℝ) ≠ 0 := by
  intro hsum
  let j₀ : Fin t := ⟨0, ht⟩
  let m : ℤ := Finset.univ.inf' ⟨j₀, Finset.mem_univ j₀⟩ α
  let s : ℤ := 1 - m
  have hm_le : ∀ j : Fin t, m ≤ α j :=
    fun j ↦ Finset.inf'_le α (Finset.mem_univ j)
  let α' : Fin t → ℕ := fun j ↦ (α j + s).toNat
  have hα'_cast : ∀ j : Fin t, (α' j : ℤ) = α j + s := by
    intro j
    have hnonneg : 0 ≤ α j + s := by
      have hm := hm_le j
      dsimp only [s]
      omega
    exact Int.toNat_of_nonneg hnonneg
  have hα'_pos : ∀ j : Fin t, 0 < α' j := by
    intro j
    have hm := hm_le j
    have hge1 : (1 : ℤ) ≤ (α' j : ℤ) := by
      rw [hα'_cast j]
      dsimp only [s]
      omega
    exact_mod_cast hge1
  have hα'_inj : Function.Injective α' := by
    intro j₁ j₂ h
    have hZ : (α' j₁ : ℤ) = (α' j₂ : ℤ) := congrArg Nat.cast h
    rw [hα'_cast j₁, hα'_cast j₂] at hZ
    exact hα (by omega)
  have hsum' : ∑ j : Fin t, (b j : ℝ) * Real.exp (α' j : ℝ) = 0 := by
    have hterm : ∀ j : Fin t,
        (b j : ℝ) * Real.exp (α' j : ℝ) =
          ((b j : ℝ) * Real.exp (α j : ℝ)) * Real.exp (s : ℝ) := by
      intro j
      have hr : (α' j : ℝ) = (α j : ℝ) + (s : ℝ) := by exact_mod_cast hα'_cast j
      rw [hr, Real.exp_add]
      ring
    rw [Finset.sum_congr rfl fun j _ ↦ hterm j, ← Finset.sum_mul, hsum, zero_mul]
  exact beukers_exp_linear_combination_pos_ne_zero ht b hb α' hα'_inj hα'_pos hsum'

/-- Complex version of the Beukers–Bézivin–Robba theorem: for any $t > 0$, nonzero integers
$b_1, \dots, b_t$, and distinct integers $\alpha_1, \dots, \alpha_t$,
$\sum_{j=1}^t b_j \mathrm{e}^{\alpha_j} \ne 0$ in $\mathbb{C}$. -/
theorem beukers_complex_exp_linear_combination_ne_zero
    {t : ℕ} (ht : 0 < t) (b : Fin t → ℤ) (hb : ∀ j, b j ≠ 0)
    (α : Fin t → ℤ) (hα : Function.Injective α) :
    ∑ j : Fin t, (b j : ℂ) * Complex.exp (α j : ℂ) ≠ 0 := by
  have hR := beukers_exp_linear_combination_ne_zero ht b hb α hα
  have hcast :
      (((∑ j : Fin t, (b j : ℝ) * Real.exp (α j : ℝ)) : ℝ) : ℂ) =
        ∑ j : Fin t, (b j : ℂ) * Complex.exp (α j : ℂ) := by
    push_cast
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rfl
  rw [← hcast]
  exact Complex.ofReal_ne_zero.mpr hR

/-- Nonvanishing of nontrivial polynomial exponential relations
$\sum_{j=0}^n a_j \mathrm{e}^j \ne 0$ with $n > 0$ and $a_0 \ne 0$, deduced from
`beukers_exp_linear_combination_ne_zero`. -/
theorem beukers_exp_relation_ne_zero {n : ℕ} (hn : 0 < n) (a : Fin (n + 1) → ℤ)
    (ha0 : a 0 ≠ 0) :
    ∑ j : Fin (n + 1), (a j : ℝ) * Real.exp (j : ℝ) ≠ 0 := by
  classical
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  let S : Finset (Fin ((m + 1) + 1)) := Finset.univ.filter (fun j ↦ a j ≠ 0)
  have h0_mem : (0 : Fin ((m + 1) + 1)) ∈ S :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha0⟩
  have hS_pos : 0 < S.card := Finset.card_pos.mpr ⟨0, h0_mem⟩
  let e : S ≃ Fin S.card := S.equivFin
  let b : Fin S.card → ℤ := fun k ↦ a (e.symm k).1
  let α : Fin S.card → ℤ := fun k ↦ ((e.symm k).1 : ℤ)
  have hb : ∀ k : Fin S.card, b k ≠ 0 :=
    fun k ↦ (Finset.mem_filter.mp (e.symm k).2).2
  have hα : Function.Injective α := by
    intro k₁ k₂ h
    exact e.symm.injective (Subtype.ext (Fin.ext (Nat.cast_injective h)))
  have hsum_eq :
      (∑ j : Fin ((m + 1) + 1), (a j : ℝ) * Real.exp (j : ℝ)) =
        ∑ k : Fin S.card, (b k : ℝ) * Real.exp (α k : ℝ) := by
    have hfilt :
        (∑ j : Fin ((m + 1) + 1), (a j : ℝ) * Real.exp (j : ℝ)) =
          ∑ j ∈ S, (a j : ℝ) * Real.exp (j : ℝ) := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j ↦ a j ≠ 0)]
      have hzero :
          (∑ j ∈ Finset.univ.filter (fun j ↦ ¬ a j ≠ 0),
            (a j : ℝ) * Real.exp (j : ℝ)) = 0 := by
        refine Finset.sum_eq_zero fun j hj ↦ ?_
        have haj : a j = 0 := not_not.mp (Finset.mem_filter.mp hj).2
        simp [haj]
      rw [hzero, add_zero]
    rw [hfilt, ← Finset.sum_coe_sort S (fun j ↦ (a j : ℝ) * Real.exp (j : ℝ))]
    refine (Fintype.sum_equiv e.symm
      (fun k ↦ (b k : ℝ) * Real.exp (α k : ℝ))
      (fun j : S ↦ (a j.1 : ℝ) * Real.exp ((j.1 : ℕ) : ℝ)) fun k ↦ ?_).symm
    dsimp only [b, α]
    simp
  rw [hsum_eq]
  exact beukers_exp_linear_combination_ne_zero hS_pos b hb α hα

/-- Transcendence of $\mathrm{e}$ over $\mathbb{Z}$ and over $\mathbb{Q}$ in both $\mathbb{R}$ and
$\mathbb{C}$, proved via the Beukers–Bézivin–Robba formal power series argument. -/
theorem beukers_transcendental_exp_one :
    Transcendental ℤ (Real.exp 1) ∧ Transcendental ℚ (Real.exp 1) ∧
      Transcendental ℤ (Complex.exp 1) ∧ Transcendental ℚ (Complex.exp 1) :=
  transcendental_exp_one_of_forall_relation_ne_zero
    (fun _ a hn ha0 ↦ beukers_exp_relation_ne_zero hn a ha0)

/-! ### 2. Partial fraction binomial sign correction and counterexample -/

/-- Corrected generalized binomial series expansion for a partial fraction atom:
$\beta (1 - \alpha X)^{-i} = \sum_{n \ge 0} (-1)^n \binom{-i}{n} \beta \alpha^n X^n$ in
$\mathbb{C}\llbracket X \rrbracket$ for all $\alpha, \beta \in \mathbb{C}$ and
$i \in \mathbb{N}$. -/
theorem invOneSubPowSeries_eq_mk_neg_one_pow_ring_choose (α β : ℂ) (i : ℕ) :
    C β * invOneSubPowSeries α i =
      PowerSeries.mk fun n ↦ (-1 : ℂ) ^ n * Ring.choose (-(i : ℂ)) n * β * α ^ n := by
  ext n
  rw [coeff_C_mul, coeff_mk]
  cases i with
  | zero =>
    rw [invOneSubPowSeries_zero, Nat.cast_zero, neg_zero, Ring.choose_zero_ite]
    cases n with
    | zero => simp
    | succ n => simp
  | succ k =>
    rw [coeff_invOneSubPowSeries]
    have hneg : Ring.choose (-((k + 1 : ℕ) : ℂ)) n =
        (-1 : ℂ) ^ n * (Nat.choose (k + n) k : ℂ) := by
      rw [Ring.choose_neg]
      have hadd : ((k + 1 : ℕ) : ℂ) + (n : ℂ) - 1 = ((k + n : ℕ) : ℂ) := by
        push_cast
        ring
      rw [hadd, Ring.choose_natCast, Nat.choose_symm_add]
      simp [Units.smul_def]
    rw [hneg]
    calc
      β * ((Nat.choose (k + n) k : ℂ) * α ^ n)
        = (1 : ℂ) ^ n * (Nat.choose (k + n) k : ℂ) * β * α ^ n := by
          rw [one_pow, one_mul]
          ring
      _ = ((-1 : ℂ) * (-1 : ℂ)) ^ n * (Nat.choose (k + n) k : ℂ) * β * α ^ n := by
          norm_num
      _ = (-1 : ℂ) ^ n * ((-1 : ℂ) ^ n * (Nat.choose (k + n) k : ℂ)) * β * α ^ n := by
          rw [mul_pow]
          ring

/-- Counterexample on canonical carriers ($i = 1$, $\alpha = 1$, $\beta = 1$) disproving the
un-signed binomial partial fraction formula $\beta (1 - \alpha x)^{-i} = \sum_{n \ge 0}
\binom{-i}{n} \beta \alpha^n x^n$ (`SFtwoP.tex`, line 252 in
`arXiv:2601.01019v8`): at $n = 1$, $(1 - x)^{-1}$ has coefficient $1$ whereas $\binom{-1}{1} = -1$.
Here $(\alpha, i, \beta) = (1, 1, 1)$ realizes the canonical single-pole representation
`geomPartialFractionRep`, so all standing hypotheses of Section 2 hold. -/
theorem partialFraction_binomial_sign_counterexample :
    C (1 : ℂ) * invOneSubPowSeries (1 : ℂ) 1 ≠
      PowerSeries.mk fun n ↦ Ring.choose (-((1 : ℕ) : ℂ)) n * (1 : ℂ) * (1 : ℂ) ^ n := by
  intro h
  have hcoeff := congrArg (PowerSeries.coeff 1) h
  rw [coeff_C_mul, coeff_invOneSubPowSeries, coeff_mk] at hcoeff
  simp only [Nat.cast_one, Ring.choose_one_right, mul_one, one_pow, zero_add] at hcoeff
  norm_num at hcoeff

/-- Negation of the un-signed universally quantified binomial partial fraction formula from
`SFtwoP.tex` (line 252 in `arXiv:2601.01019v8`) under all
standing non-degeneracy hypotheses ($\alpha \ne 0$, $\beta \ne 0$, $0 < i$). -/
theorem not_forall_invOneSubPowSeries_eq_mk_ring_choose :
    ¬ ∀ (α β : ℂ) (i : ℕ), α ≠ 0 → β ≠ 0 → 0 < i →
      C β * invOneSubPowSeries α i =
        PowerSeries.mk fun n ↦ Ring.choose (-(i : ℂ)) n * β * α ^ n :=
  fun h ↦ partialFraction_binomial_sign_counterexample
    (h 1 1 1 one_ne_zero one_ne_zero Nat.one_pos)

/-! ### 3. Non-degenerate benchmark witnesses -/

/-- Non-degenerate benchmark instantiation of `beukers_exp_linear_combination_ne_zero` for
$2 \mathrm{e}^3 - 5 \mathrm{e} + 3 \mathrm{e}^{-2} \ne 0$. -/
theorem benchmark_beukers_exp_linear_combination_ne_zero :
    2 * Real.exp 3 - 5 * Real.exp 1 + 3 * Real.exp (-2) ≠ 0 := by
  let b : Fin 3 → ℤ := ![2, -5, 3]
  let α : Fin 3 → ℤ := ![3, 1, -2]
  have h := beukers_exp_linear_combination_ne_zero (by decide : 0 < 3) b
    (fun j ↦ by fin_cases j <;> decide) α
    (fun j₁ j₂ h ↦ by fin_cases j₁ <;> fin_cases j₂ <;> simp_all [α])
  rw [Fin.sum_univ_three] at h
  convert h using 1
  simp [b, α]
  ring

/-- Non-degenerate complex benchmark instantiation of
`beukers_complex_exp_linear_combination_ne_zero` for
$2 \mathrm{e}^3 - 5 \mathrm{e} + 3 \mathrm{e}^{-2} \ne 0$ in $\mathbb{C}$. -/
theorem benchmark_beukers_complex_exp_linear_combination_ne_zero :
    (2 : ℂ) * Complex.exp 3 - 5 * Complex.exp 1 + 3 * Complex.exp (-2) ≠ 0 := by
  let b : Fin 3 → ℤ := ![2, -5, 3]
  let α : Fin 3 → ℤ := ![3, 1, -2]
  have h := beukers_complex_exp_linear_combination_ne_zero (by decide : 0 < 3) b
    (fun j ↦ by fin_cases j <;> decide) α
    (fun j₁ j₂ h ↦ by fin_cases j₁ <;> fin_cases j₂ <;> simp_all [α])
  rw [Fin.sum_univ_three] at h
  convert h using 1
  simp [b, α]
  ring

end Papers.arxiv_2601_01019
