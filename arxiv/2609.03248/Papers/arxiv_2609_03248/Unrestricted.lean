module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Karl Dilcher, Larry Ericksen, "Connections
   between colored restricted $b$-ary and ordinary partitions", arXiv:2609.03248,
   https://arxiv.org/abs/2609.03248. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Enumerative.PartitionStats
public import PaperLib.RingTheory.HabiroRing.QAnalogue
public import Papers.arxiv_2609_03248.Analytic
public import Papers.arxiv_2609_03248.Core

import PaperLib.Combinatorics.Enumerative.Composition
import Mathlib.Combinatorics.Enumerative.Partition.Glaisher
import Mathlib.RingTheory.PowerSeries.WellKnown
import TauCeti.RingTheory.PowerSeries.ProdOneSubXPow

/-!
# Unrestricted Colored $b$-ary Partitions, Recurrences, and $q$-Pochhammer Congruences

Formalization of Sections 5 and 6 of Karl Dilcher and Larry Ericksen, *"Connections between
colored restricted $b$-ary and ordinary partitions"* (`arXiv:2609.03248`), in Lean with standard
axioms:

- **Section 5**: `unrestrictedParamSeries`, `unrestrictedParamCoeff`, `unrestrictedParamY`,
  `unrestrictedParamGF`, `unrestrictedCount`, analytic convergence, combinatorial identity,
  recurrence, and functional equation.
- **Section 6.1**: negative-binomial series, weak- and shifted positive-composition counts for
  `unrestrictedAllOneY` (with `Composition` counterexamples), $\rho = 1, 2$ recurrences, binary
  2-color values ($0 \le n \le 6$), and alternating binomial difference equations.
- **Section 6.2**: `unrestrictedMultDivCount` and infinite-product generating functions, `overlineY`
  via conjugation duality ($\lfloor (n+2)/2 \rfloor$ at $\rho = 2$), binary 2-color identities and
  values ($0 \le n \le 10$ and $b=2,\rho=4$), `qPochCoeff` (Table 1), $q$-Pochhammer congruences,
  and $\rho = 2$ three-term recurrences with the ternary 2-color example ($0 \le n \le 11$).

## Main declarations

- **Section 5**: `unrestrictedParamSeries`, `unrestrictedParamCoeff`, `unrestrictedCount`,
  `unrestrictedParamY`, `unrestrictedParamGF`, `hasSum_unrestrictedParamCoeff_complex`,
  `hasProd_unrestrictedParam_complex`, `hasSum_unrestrictedCount_complex`,
  `hasProd_unrestrictedCount_complex`, `unrestrictedCount_eq_card_coloredPartition`,
  `coeff_unrestrictedSeries_eq_coloredBAryCount`, `unrestrictedParamSeries_eq_mul_expand`,
  `unrestrictedParamCoeff_recurrence`, `hasSum_unrestrictedParamY_complex`,
  `unrestrictedParamGF_eq_tsum_paramY_mul_tsum_expand`, `unrestrictedParamGF_functional_eq`.
- **Section 6.1**: `mk_one_pow_eq_mk_choose_add_sub`, `hasSum_choose_add_sub_complex`,
  `unrestrictedAllOneY`, `weakCompFinEquivComposition`, `unrestrictedAllOneY_eq_card_composition`,
  `unrestrictedAllOneY_eq_ncard_weakComp`, `counterexample_lem_6_1_one`,
  `counterexample_lem_6_1_two`, `unrestrictedCount_recurrence`, `counterexample_prop_6_2`,
  `unrestrictedCount_one_recurrence`, `unrestrictedCount_one_mul_add_eq`,
  `unrestrictedCount_one_mul_sub`, `unrestrictedSeries_mul_one_sub_pow`,
  `unrestrictedCount_alternating_mul`, `unrestrictedCount_alternating_mul_add`,
  `unrestrictedCount_two_mul_add_one_sub`, `unrestrictedCount_two_mul_sub`,
  `unrestrictedCount_two_two_values`.
- **Section 6.2**: `unrestrictedMultDivCount`, `isColoredBAryMult_multDiv_iff`,
  `unrestrictedMultDivSeries`, `coeff_unrestrictedMultDivSeries_eq`,
  `hasProd_unrestrictedMultDivCount_complex`, `hasSum_unrestrictedMultDivCount_complex`,
  `overlineY`, `overlineY_eq_card_filter_card_parts_le`, `mk_overlineY_eq_prod_expand`,
  `hasSum_overlineY_complex`, `unrestrictedMultDivCount_recurrence`,
  `card_filter_card_parts_le_two`, `overlineY_two_left`,
  `unrestrictedMultDivCount_two_recurrence`, `unrestrictedMultDivCount_two_two_recurrence`,
  `unrestrictedMultDivCount_two_two_second_diff`, `unrestrictedMultDivCount_two_two_even_sub_odd`,
  `unrestrictedMultDivCount_two_two_values`, `qPochCoeff`, `polyQPochhammer_eq_sum_qPochCoeff`,
  `qPochCoeff_table_one`, `unrestrictedMultDivSeries_mul_polyQPochhammer`,
  `unrestrictedMultDivCount_qPoch_mul`, `unrestrictedMultDivCount_qPoch_mul_add`,
  `unrestrictedMultDivCount_two_four_values`, `unrestrictedMultDivCount_two_three_term_mul`,
  `unrestrictedMultDivCount_two_three_term_mul_sub_one`,
  `unrestrictedMultDivCount_three_two_values`.

## Source correspondence

`connections8.tex`, lines 622–1228: Section 5 (`def:5.1`,
`\eqref{5.1}`, `\eqref{5.2}`, `lem:5.2`, `ex:5.3`, `prop:5.4`, `cor:5.5`); Section 6.1
(`\eqref{6.1}`, `lem:6.1`, `prop:6.2`, `cor:6.3`, `cor:6.4`, `prop:6.5`); Section 6.2 (`def:6.6`,
`lem:6.7`, `ex:6.8`, `\eqref{6a.4}`, `prop:6.9`, `lem:6.10`, `cor:6.11`, `cor:6.12`,
`\eqref{6a.8a}`, `cor:6.12a`, `ex:6.12`, `def:6.14`, Table 1, `prop:6.15`, `cor:6.16`, `ex:6.17`).

## Formalization Notes

Section 4.1 defines compositions as tuples of positive parts ($\ge 1$). In Section 6.1, Lemma 6.1
(`lem:6.1`) and Proposition 6.2(b) (`prop:6.2`) state that $Y_n = \binom{n + \rho - 1}{\rho - 1}$
counts compositions of $n$ into $\rho$ parts; for positive-part `Composition n`, the count is
$\binom{n - 1}{\rho - 1}$ for $n \ge \rho \ge 1$ and $0$ for $n < \rho$. At $\rho = 2$,
`Composition 1` has $0 \ne 2$ and `Composition 2` has $1 \ne 3$ length-2 compositions, and the
literal positive-composition recurrence at $b = 2, \rho = 2, n = 1, j = 0$ gives $1 \ne 5 =
C_2^2(2)$. The matching objects are weak compositions of $n$ (`Fin ρ → ℕ`) or positive
compositions of $n + \rho$ of length $\rho$.
-/

@[expose] public section

open Filter
open scoped BigOperators Finset Polynomial PowerSeries PowerSeries.WithPiTopology

namespace Papers.arxiv_2609_03248

/-! ### Private algebraic and analytic helpers -/

private lemma norm_pow_lt_one_div_of_two_le {b : ℕ} (hb : 2 ≤ b) {r : ℝ} (hr : 1 ≤ r)
    {q : ℂ} (hq : ‖q‖ < 1 / r) (j : ℕ) : ‖q ^ (b ^ j)‖ < 1 / r := by
  have hq1 : ‖q‖ < 1 := hq.trans_le (div_le_one_of_le₀ hr (by linarith))
  rw [norm_pow]
  exact (pow_le_of_le_one (norm_nonneg q) hq1.le (pow_ne_zero j (by omega))).trans_lt hq

private lemma onOpenDisc_prod_fin {R₀ : ℝ} :
    ∀ {ρ : ℕ} (f : Fin ρ → ℂ⟦X⟧), (∀ i, (f i).OnOpenDisc R₀) → (∏ i, f i).OnOpenDisc R₀
  | 0, _, _ => by simp
  | _ + 1, f, hf => by
    rw [Fin.prod_univ_succ]; exact (hf 0).mul (onOpenDisc_prod_fin _ fun i ↦ hf i.succ)

private lemma evalAt_prod_fin {R₀ : ℝ} {q : ℂ} (hq : ‖q‖ < R₀) :
    ∀ {ρ : ℕ} (f : Fin ρ → ℂ⟦X⟧), (∀ i, (f i).OnOpenDisc R₀) →
      (∏ i, f i).evalAt q = ∏ i, (f i).evalAt q
  | 0, _, _ => by simp
  | _ + 1, f, hf => by
    rw [Fin.prod_univ_succ, Fin.prod_univ_succ]
    have h2 := onOpenDisc_prod_fin (R₀ := R₀) (fun i ↦ f i.succ) fun i ↦ hf i.succ
    rw [(hf 0).evalAt_mul h2 hq, evalAt_prod_fin hq _ fun i ↦ hf i.succ]

private lemma coeff_mul_polynomial_eq_sum_extendZero {R : Type*} [CommRing R]
    (F : R⟦X⟧) (P : Polynomial R) {D : ℕ} (hD : P.natDegree ≤ D) (n : ℕ) :
    PowerSeries.coeff n (F * (P : R⟦X⟧)) =
      ∑ j ∈ Finset.range (D + 1),
        P.coeff j * Int.extendZero (fun m ↦ PowerSeries.coeff m F) ((n : ℤ) - j) := by
  have hP : P = ∑ j ∈ Finset.range (D + 1), Polynomial.C (P.coeff j) * Polynomial.X ^ j := by
    have h := P.as_sum_range' (D + 1) (Nat.lt_succ_of_le hD)
    simp_rw [← Polynomial.C_mul_X_pow_eq_monomial] at h; exact h
  have hcoe : (P : R⟦X⟧) =
      ∑ j ∈ Finset.range (D + 1), PowerSeries.C (P.coeff j) * PowerSeries.X ^ j := by
    simpa [Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_C, Polynomial.coe_X] using
      congrArg Polynomial.coeToPowerSeries.ringHom hP
  rw [hcoe, Finset.mul_sum, map_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [mul_left_comm, mul_comm F _, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul']
  split_ifs with hj
  · rw [Int.extendZero_of_nonneg _ (by omega), show ((n : ℤ) - j).toNat = n - j by omega]
  · rw [Int.extendZero_of_neg _ (by omega)]

private lemma bAryFactorSeries_ite_dvd' {R : Type*} [CommRing R] (m : ℕ) (hm : 1 ≤ m)
    [DecidablePred (m ∣ ·)] :
    bAryFactorSeries (fun k ↦ if m ∣ k then (1 : R) else 0) =
      PowerSeries.expand m (by omega) (PowerSeries.mk 1 : R⟦X⟧) := by
  rw [← bAryFactorSeries_ite_dvd (R := R) hm]; congr 1; funext k; split_ifs <;> rfl

/-! ### Section 5: Recurrences for Unrestricted $b$-ary Partitions -/

/-- Formal parametric generating series for unrestricted $\rho$-color $b$-ary partitions. -/
noncomputable def unrestrictedParamSeries (b : ℕ) (hb : 2 ≤ b) (ρ : ℕ) {R : Type*} [CommRing R]
    (z : Fin ρ → ℕ → R) : R⟦X⟧ := bAryProductSeries b hb fun i ↦ bAryFactorSeries (z i)

/-- Definitional unfolding of `unrestrictedParamSeries`. -/
theorem unrestrictedParamSeries_def (b : ℕ) (hb : 2 ≤ b) (ρ : ℕ) {R : Type*} [CommRing R]
    (z : Fin ρ → ℕ → R) :
    unrestrictedParamSeries b hb ρ z = bAryProductSeries b hb fun i ↦ bAryFactorSeries (z i) := rfl

/-- Parametric unrestricted $\rho$-color $b$-ary sequence $C_b^\rho(n; Z)$. -/
noncomputable def unrestrictedParamCoeff (b : ℕ) (hb : 2 ≤ b) (ρ : ℕ) {R : Type*} [CommRing R]
    (z : Fin ρ → ℕ → R) (n : ℕ) : R := PowerSeries.coeff n (unrestrictedParamSeries b hb ρ z)

/-- Definitional unfolding of `unrestrictedParamCoeff`. -/
theorem unrestrictedParamCoeff_def (b : ℕ) (hb : 2 ≤ b) (ρ : ℕ) {R : Type*} [CommRing R]
    (z : Fin ρ → ℕ → R) (n : ℕ) :
    unrestrictedParamCoeff b hb ρ z n = PowerSeries.coeff n (unrestrictedParamSeries b hb ρ z) :=
  rfl

/-- Base value $C_b^\rho(0; Z) = 1$. -/
@[simp, grind =] theorem unrestrictedParamCoeff_zero (b : ℕ) (hb : 2 ≤ b) (ρ : ℕ) {R : Type*}
    [CommRing R] (z : Fin ρ → ℕ → R) : unrestrictedParamCoeff b hb ρ z 0 = 1 := by
  rw [unrestrictedParamCoeff_def, unrestrictedParamSeries_def,
    PowerSeries.coeff_zero_eq_constantCoeff_apply,
    constantCoeff_bAryProductSeries hb fun _ ↦ constantCoeff_bAryFactorSeries _]

/-- Base change preserves `unrestrictedParamCoeff`. -/
theorem map_unrestrictedParamCoeff (b : ℕ) (hb : 2 ≤ b) (ρ : ℕ) {R S : Type*} [CommRing R]
    [CommRing S] (φ : R →+* S) (z : Fin ρ → ℕ → R) (n : ℕ) :
    φ (unrestrictedParamCoeff b hb ρ z n) =
      unrestrictedParamCoeff b hb ρ (fun i k ↦ φ (z i k)) n := by
  rw [unrestrictedParamCoeff_def, unrestrictedParamCoeff_def, unrestrictedParamSeries_def,
    unrestrictedParamSeries_def, ← PowerSeries.coeff_map, map_bAryProductSeries]
  congr 1; exact congrArg (bAryProductSeries b hb) (funext fun i ↦ map_bAryFactorSeries φ (z i))

/-- Unrestricted $\rho$-color $b$-ary partition count $C_b^\rho(n)$. -/
noncomputable def unrestrictedCount (b ρ n : ℕ) : ℕ := coloredBAryCount b ρ (fun _ _ ↦ True) n

/-- Definitional unfolding of `unrestrictedCount`. -/
theorem unrestrictedCount_def (b ρ n : ℕ) :
    unrestrictedCount b ρ n = coloredBAryCount b ρ (fun _ _ ↦ True) n := rfl

/-- Base value $C_b^\rho(0) = 1$. -/
@[simp, grind =] theorem unrestrictedCount_zero (b ρ : ℕ) : unrestrictedCount b ρ 0 = 1 :=
  coloredBAryCount_zero b ρ fun _ ↦ trivial

/-- Parametric inner-product coefficient $Y_n(Z)$. -/
noncomputable def unrestrictedParamY {ρ : ℕ} {R : Type*} [CommRing R] (z : Fin ρ → ℕ → R)
    (n : ℕ) : R := PowerSeries.coeff n (∏ i : Fin ρ, bAryFactorSeries (z i))

/-- Definitional unfolding of `unrestrictedParamY`. -/
theorem unrestrictedParamY_def {ρ : ℕ} {R : Type*} [CommRing R] (z : Fin ρ → ℕ → R) (n : ℕ) :
    unrestrictedParamY z n = PowerSeries.coeff n (∏ i : Fin ρ, bAryFactorSeries (z i)) := rfl

/-- Base value $Y_0(Z) = 1$. -/
@[simp, grind =] theorem unrestrictedParamY_zero {ρ : ℕ} {R : Type*} [CommRing R]
    (z : Fin ρ → ℕ → R) : unrestrictedParamY z 0 = 1 := by
  rw [unrestrictedParamY_def, PowerSeries.coeff_zero_eq_constantCoeff_apply, map_prod]
  exact Finset.prod_eq_one fun i _ ↦ constantCoeff_bAryFactorSeries (z i)

/-- Base change preserves `unrestrictedParamY`. -/
theorem map_unrestrictedParamY {ρ : ℕ} {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (z : Fin ρ → ℕ → R) (n : ℕ) :
    φ (unrestrictedParamY z n) = unrestrictedParamY (fun i k ↦ φ (z i k)) n := by
  rw [unrestrictedParamY_def, unrestrictedParamY_def, ← PowerSeries.coeff_map, map_prod]
  congr 1; exact Finset.prod_congr rfl fun i _ ↦ map_bAryFactorSeries φ (z i)

/-- Complex parametric generating function $\sum_{m=0}^\infty C_b^\rho(m; Z) q^m$. -/
noncomputable def unrestrictedParamGF (b : ℕ) (hb : 2 ≤ b) (ρ : ℕ) (z : Fin ρ → ℕ → ℂ)
    (q : ℂ) : ℂ := ∑' m : ℕ, unrestrictedParamCoeff b hb ρ z m * q ^ m

/-- Definitional unfolding of `unrestrictedParamGF`. -/
theorem unrestrictedParamGF_def (b : ℕ) (hb : 2 ≤ b) (ρ : ℕ) (z : Fin ρ → ℕ → ℂ) (q : ℂ) :
    unrestrictedParamGF b hb ρ z q = ∑' m : ℕ, unrestrictedParamCoeff b hb ρ z m * q ^ m := rfl

/-- `unrestrictedParamGF` agrees with `PowerSeries.evalAt` on `unrestrictedParamSeries`. -/
theorem unrestrictedParamGF_eq_evalAt (b : ℕ) (hb : 2 ≤ b) (ρ : ℕ) (z : Fin ρ → ℕ → ℂ)
    (q : ℂ) : unrestrictedParamGF b hb ρ z q = (unrestrictedParamSeries b hb ρ z).evalAt q := by
  rw [unrestrictedParamGF_def, PowerSeries.evalAt_def]
  simp_rw [smul_eq_mul, unrestrictedParamCoeff_def]

/-- Analytic series convergence of $\sum_{n=0}^\infty C_b^\rho(n; Z) q^n$ on $|q| < 1/r$. -/
theorem hasSum_unrestrictedParamCoeff_complex {b : ℕ} (hb : 2 ≤ b) (ρ : ℕ) {r : ℝ} (hr : 1 ≤ r)
    {z : Fin ρ → ℕ → ℂ} (hz : ∀ i {j : ℕ}, 1 ≤ j → ‖z i j‖ ≤ r ^ j)
    {q : ℂ} (hq : ‖q‖ < 1 / r) :
    HasSum (fun n : ℕ ↦ unrestrictedParamCoeff b hb ρ z n * q ^ n)
      (unrestrictedParamGF b hb ρ z q) := by
  rw [unrestrictedParamGF_eq_evalAt]; exact hasSum_bAryProductSeries_evalAt hb hr hz hq

/-- Infinite-product convergence of the parametric generating function on $|q| < 1/r$. -/
theorem hasProd_unrestrictedParam_complex {b : ℕ} (hb : 2 ≤ b) (ρ : ℕ) {r : ℝ} (hr : 1 ≤ r)
    {z : Fin ρ → ℕ → ℂ} (hz : ∀ i {j : ℕ}, 1 ≤ j → ‖z i j‖ ≤ r ^ j)
    {q : ℂ} (hq : ‖q‖ < 1 / r) :
    HasProd
      (fun j : ℕ ↦ ∏ i : Fin ρ, (1 + ∑' k : ℕ, z i (k + 1) * q ^ ((k + 1) * b ^ j)))
      (unrestrictedParamGF b hb ρ z q) := by
  rw [unrestrictedParamGF_eq_evalAt, unrestrictedParamSeries_def]
  refine (hasProd_bAryProduct_complex hb hr hz hq).congr_fun fun j ↦
    Finset.prod_congr rfl fun i _ ↦ ?_
  rw [evalAt_bAryFactorSeries_eq_one_add_tsum hr (hz i)
    (norm_pow_lt_one_div_of_two_le hb hr hq j)]
  congr 1; exact tsum_congr fun k ↦ by rw [← pow_mul, mul_comm (b ^ j) (k + 1)]

/-- Complex identity equating the parametric power series and infinite product on $|q| < 1/r$. -/
theorem tsum_unrestrictedParamCoeff_eq_tprod {b : ℕ} (hb : 2 ≤ b) (ρ : ℕ) {r : ℝ} (hr : 1 ≤ r)
    {z : Fin ρ → ℕ → ℂ} (hz : ∀ i {j : ℕ}, 1 ≤ j → ‖z i j‖ ≤ r ^ j)
    {q : ℂ} (hq : ‖q‖ < 1 / r) :
    (∑' n : ℕ, unrestrictedParamCoeff b hb ρ z n * q ^ n) =
      ∏' j : ℕ, ∏ i : Fin ρ, (1 + ∑' k : ℕ, z i (k + 1) * q ^ ((k + 1) * b ^ j)) :=
  (hasProd_unrestrictedParam_complex hb ρ hr hz hq).tprod_eq.symm

/-- `unrestrictedCount b ρ n` equals the number of $\rho$-color $b$-ary partitions of `n`. -/
theorem unrestrictedCount_eq_card_coloredPartition (b ρ n : ℕ) :
    unrestrictedCount b ρ n =
      Fintype.card (Combinatorics.ColoredPartition (bAryColorWeight b ρ) n) :=
  coloredBAryCount_true b ρ n

/-- Coefficient identity for `bAryProductSeries` with constant-one factors over `R`. -/
theorem coeff_unrestrictedSeries_eq_coloredBAryCount {b : ℕ} (hb : 2 ≤ b) (ρ : ℕ)
    {R : Type*} [CommRing R] (n : ℕ) :
    PowerSeries.coeff n
        (bAryProductSeries b hb (fun _ : Fin ρ ↦ (PowerSeries.mk 1 : R⟦X⟧))) =
      (unrestrictedCount b ρ n : R) := by
  have h := coeff_bAryProductSeries_indicator_eq_coloredBAryCount (R := R) hb ρ
    (fun _ _ ↦ True) (fun _ ↦ trivial) n
  rw [unrestrictedCount_def, ← h]; congr 1
  refine congrArg (bAryProductSeries b hb) (funext fun i ↦ ?_)
  rw [← bAryFactorSeries_const_one]
  exact congrArg bAryFactorSeries (funext fun k ↦ by split_ifs <;> rfl)

/-- Specialization of `unrestrictedParamCoeff` at $z_{i,j} = 1$ equals `unrestrictedCount`. -/
theorem unrestrictedParamCoeff_const_one {b : ℕ} (hb : 2 ≤ b) (ρ : ℕ) {R : Type*} [CommRing R]
    (n : ℕ) :
    unrestrictedParamCoeff b hb ρ (fun _ _ ↦ (1 : R)) n = (unrestrictedCount b ρ n : R) := by
  rw [unrestrictedParamCoeff_def, unrestrictedParamSeries_def]
  have hf : (fun _ : Fin ρ ↦ bAryFactorSeries (fun _ ↦ (1 : R))) =
      fun _ : Fin ρ ↦ (PowerSeries.mk 1 : R⟦X⟧) := funext fun _ ↦ bAryFactorSeries_const_one
  rw [hf]; exact coeff_unrestrictedSeries_eq_coloredBAryCount hb ρ n

private lemma unrestrictedCount_evalAt_complex {b : ℕ} (hb : 2 ≤ b) (ρ : ℕ) (q : ℂ) :
    (unrestrictedParamSeries b hb ρ (fun _ _ ↦ (1 : ℂ))).evalAt q =
      ∑' n : ℕ, (unrestrictedCount b ρ n : ℂ) * q ^ n := by
  rw [← unrestrictedParamGF_eq_evalAt, unrestrictedParamGF_def]
  exact tsum_congr fun n ↦ by rw [unrestrictedParamCoeff_const_one hb ρ n]

/-- Product formula $\prod_{j=0}^\infty (1 - q^{b^j})^{-\rho} = \sum_n C_b^\rho(n) q^n$. -/
theorem hasProd_unrestrictedCount_complex {b : ℕ} (hb : 2 ≤ b) (ρ : ℕ) {q : ℂ} (hq : ‖q‖ < 1) :
    HasProd (fun j : ℕ ↦ ((1 - q ^ (b ^ j))⁻¹) ^ ρ)
      (∑' n : ℕ, (unrestrictedCount b ρ n : ℂ) * q ^ n) := by
  have hz : ∀ _ : Fin ρ, ∀ {k : ℕ}, 1 ≤ k → ‖(1 : ℂ)‖ ≤ (1 : ℝ) ^ k := fun _ _ _ ↦ by simp
  have hq1 : ‖q‖ < 1 / (1 : ℝ) := by simpa using hq
  rw [← unrestrictedCount_evalAt_complex hb ρ q, unrestrictedParamSeries_def]
  refine (hasProd_bAryProduct_complex hb le_rfl hz hq1).congr_fun fun j ↦ ?_
  have hqj : ‖q ^ (b ^ j)‖ < 1 := by simpa using norm_pow_lt_one_div_of_two_le hb le_rfl hq1 j
  rw [Finset.prod_congr rfl fun _ _ ↦ evalAt_bAryFactorSeries_const_one hqj, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin]

/-- Series identity $\sum_n C_b^\rho(n) q^n = \prod_{j=0}^\infty (1 - q^{b^j})^{-\rho}$. -/
theorem hasSum_unrestrictedCount_complex {b : ℕ} (hb : 2 ≤ b) (ρ : ℕ) {q : ℂ} (hq : ‖q‖ < 1) :
    HasSum (fun n : ℕ ↦ (unrestrictedCount b ρ n : ℂ) * q ^ n)
      (∏' j : ℕ, ((1 - q ^ (b ^ j))⁻¹) ^ ρ) := by
  have hz : ∀ _ : Fin ρ, ∀ {k : ℕ}, 1 ≤ k → ‖(1 : ℂ)‖ ≤ (1 : ℝ) ^ k := fun _ _ _ ↦ by simp
  have hs := hasSum_bAryProductSeries_evalAt hb le_rfl hz (by simpa using hq)
  rw [← unrestrictedParamSeries_def, unrestrictedCount_evalAt_complex hb ρ q,
    ← (hasProd_unrestrictedCount_complex hb ρ hq).tprod_eq] at hs
  refine hs.congr_fun fun n ↦ ?_
  rw [← unrestrictedParamCoeff_def, unrestrictedParamCoeff_const_one hb ρ n]

/-- Self-similarity equation $F_b^\rho(X; Z) = (\prod_{i=1}^\rho f_i(X)) F_b^\rho(X^b; Z)$. -/
theorem unrestrictedParamSeries_eq_mul_expand (b : ℕ) (hb : 2 ≤ b) (ρ : ℕ) {R : Type*}
    [CommRing R] (z : Fin ρ → ℕ → R) :
    unrestrictedParamSeries b hb ρ z = (∏ i : Fin ρ, bAryFactorSeries (z i)) *
      PowerSeries.expand b (by omega) (unrestrictedParamSeries b hb ρ z) :=
  bAryProductSeries_eq_mul_expand hb fun _ ↦ constantCoeff_bAryFactorSeries _

/-- Parametric recurrence $C_b^\rho(bn + j; Z) = \sum_{k=0}^n Y_{bk+j}(Z) C_b^\rho(n - k; Z)$. -/
theorem unrestrictedParamCoeff_recurrence {b : ℕ} (hb : 2 ≤ b) (ρ : ℕ) {R : Type*} [CommRing R]
    (z : Fin ρ → ℕ → R) (n : ℕ) {j : ℕ} (hj : j < b) :
    unrestrictedParamCoeff b hb ρ z (b * n + j) =
      ∑ k ∈ Finset.range (n + 1),
        unrestrictedParamY z (b * k + j) * unrestrictedParamCoeff b hb ρ z (n - k) :=
  coeff_bAryProductSeries_recurrence hb (fun _ ↦ constantCoeff_bAryFactorSeries _) n hj

/-- Analytic generating series of $Y_n(Z)$ on $|q| < 1/r$. -/
theorem hasSum_unrestrictedParamY_complex {ρ : ℕ} {r : ℝ} (hr : 1 ≤ r) {z : Fin ρ → ℕ → ℂ}
    (hz : ∀ i {k : ℕ}, 1 ≤ k → ‖z i k‖ ≤ r ^ k) {q : ℂ} (hq : ‖q‖ < 1 / r) :
    HasSum (fun n : ℕ ↦ unrestrictedParamY z n * q ^ n)
      (∏ i : Fin ρ, (bAryFactorSeries (z i)).evalAt q) := by
  have hdisc := onOpenDisc_prod_bAryFactorSeries hr hz
  rw [← evalAt_prod_fin hq (fun i ↦ bAryFactorSeries (z i))
    fun i ↦ onOpenDisc_bAryFactorSeries hr (fun {_} hk ↦ hz i hk)]
  simpa [unrestrictedParamY_def, smul_eq_mul] using hdisc.hasSum_evalAt hq

/-- Analytic factorization of $F_b^\rho(q; Z)$ into $Y$-series and $q^b$-series on $|q| < 1/r$. -/
theorem unrestrictedParamGF_eq_tsum_paramY_mul_tsum_expand {b : ℕ} (hb : 2 ≤ b) (ρ : ℕ)
    {r : ℝ} (hr : 1 ≤ r) {z : Fin ρ → ℕ → ℂ} (hz : ∀ i {k : ℕ}, 1 ≤ k → ‖z i k‖ ≤ r ^ k)
    {q : ℂ} (hq : ‖q‖ < 1 / r) :
    (∑' m : ℕ, unrestrictedParamCoeff b hb ρ z m * q ^ m) =
      (∑' n : ℕ, unrestrictedParamY z n * q ^ n) *
        (∑' ν : ℕ, unrestrictedParamCoeff b hb ρ z ν * q ^ (b * ν)) := by
  have h1 := evalAt_bAryProductSeries_eq_mul_evalAt_pow hb hr hz hq
  have h2 := (hasSum_unrestrictedParamY_complex hr hz hq).tsum_eq
  have h3 := (hasSum_unrestrictedParamCoeff_complex hb ρ hr hz hq).tsum_eq
  have hqb : ‖q ^ b‖ < 1 / r := by simpa [pow_one] using norm_pow_lt_one_div_of_two_le hb hr hq 1
  have h4 := (hasSum_unrestrictedParamCoeff_complex hb ρ hr hz hqb).tsum_eq
  rw [unrestrictedParamGF_eq_evalAt, unrestrictedParamSeries_def] at h3 h4
  rw [h3, h1, ← h2, ← h4]; congr 1; exact tsum_congr fun ν ↦ by rw [← pow_mul]

/-- Functional equation $F_b^\rho(q; Z) = (\sum_{n=0}^\infty Y_n(Z) q^n) F_b^\rho(q^b; Z)$. -/
theorem unrestrictedParamGF_functional_eq {b : ℕ} (hb : 2 ≤ b) (ρ : ℕ) {r : ℝ} (hr : 1 ≤ r)
    {z : Fin ρ → ℕ → ℂ} (hz : ∀ i {k : ℕ}, 1 ≤ k → ‖z i k‖ ≤ r ^ k)
    {q : ℂ} (hq : ‖q‖ < 1 / r) :
    unrestrictedParamGF b hb ρ z q =
      (∑' n : ℕ, unrestrictedParamY z n * q ^ n) * unrestrictedParamGF b hb ρ z (q ^ b) := by
  rw [unrestrictedParamGF_def, unrestrictedParamGF_def,
    unrestrictedParamGF_eq_tsum_paramY_mul_tsum_expand hb ρ hr hz hq]
  congr 1; exact tsum_congr fun ν ↦ by rw [← pow_mul]

/-! ### Section 6.1: Constant-One Parameters $z_{i,j} = 1$ -/

/-- Negative-binomial series $(1 - X)^{-\rho} = \sum_{n \ge 0} \binom{n+\rho-1}{\rho-1} X^n$. -/
theorem mk_one_pow_eq_mk_choose_add_sub {R : Type*} [CommRing R] {ρ : ℕ} (hρ : 1 ≤ ρ) :
    (PowerSeries.mk 1 : R⟦X⟧) ^ ρ =
      PowerSeries.mk fun n ↦ ((n + ρ - 1).choose (ρ - 1) : R) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : ρ ≠ 0)
  rw [PowerSeries.mk_one_pow_eq_mk_choose_add]; ext n; simp [Nat.add_comm d n]

/-- Complex sum $\sum_{n=0}^\infty \binom{n+\rho-1}{\rho-1} q^n = (1 - q)^{-\rho}$ on $|q| < 1$. -/
theorem hasSum_choose_add_sub_complex {ρ : ℕ} (hρ : 1 ≤ ρ) {q : ℂ} (hq : ‖q‖ < 1) :
    HasSum (fun n : ℕ ↦ ((n + ρ - 1).choose (ρ - 1) : ℂ) * q ^ n) (((1 - q)⁻¹) ^ ρ) := by
  have hz : ∀ _ : Fin ρ, ∀ {k : ℕ}, 1 ≤ k → ‖(1 : ℂ)‖ ≤ (1 : ℝ) ^ k := fun _ _ _ ↦ by simp
  have hq1 : ‖q‖ < 1 / (1 : ℝ) := by simpa using hq
  have hs := (onOpenDisc_prod_bAryFactorSeries le_rfl hz).hasSum_evalAt hq1
  have hprod : (∏ _ : Fin ρ, bAryFactorSeries (fun _ ↦ (1 : ℂ))) =
      PowerSeries.mk fun n ↦ ((n + ρ - 1).choose (ρ - 1) : ℂ) := by
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, bAryFactorSeries_const_one,
      mk_one_pow_eq_mk_choose_add_sub hρ]
  have hev : (∏ _ : Fin ρ, bAryFactorSeries (fun _ ↦ (1 : ℂ))).evalAt q = ((1 - q)⁻¹) ^ ρ := by
    rw [evalAt_prod_fin hq1 _ fun _ ↦ onOpenDisc_bAryFactorSeries le_rfl fun {_} _ ↦ by simp,
      Finset.prod_congr rfl fun _ _ ↦ evalAt_bAryFactorSeries_const_one hq, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin]
  rw [hev] at hs; exact hs.congr_fun fun n ↦ by rw [hprod, PowerSeries.coeff_mk, smul_eq_mul]

/-- The all-ones specialization $Y_n = \binom{n + \rho - 1}{\rho - 1}$. -/
def unrestrictedAllOneY (ρ n : ℕ) : ℕ := (n + ρ - 1).choose (ρ - 1)

/-- Definitional unfolding of `unrestrictedAllOneY`. -/
theorem unrestrictedAllOneY_def (ρ n : ℕ) :
    unrestrictedAllOneY ρ n = (n + ρ - 1).choose (ρ - 1) := rfl

/-- Base value $Y_0 = 1$. -/
@[simp, grind =] theorem unrestrictedAllOneY_zero (ρ : ℕ) : unrestrictedAllOneY ρ 0 = 1 := by
  simp [unrestrictedAllOneY_def]

/-- At $\rho = 1$, $Y_n = 1$ for all $n$. -/
@[simp, grind =] theorem unrestrictedAllOneY_one_left (n : ℕ) : unrestrictedAllOneY 1 n = 1 := by
  simp [unrestrictedAllOneY_def]

/-- At $\rho = 2$, $Y_n = n + 1$ for all $n$. -/
@[simp, grind =] theorem unrestrictedAllOneY_two_left (n : ℕ) :
    unrestrictedAllOneY 2 n = n + 1 := by simp [unrestrictedAllOneY_def]

/-- For $\rho \ge 1$, `unrestrictedParamY` at constant-one equals `unrestrictedAllOneY`. -/
theorem unrestrictedParamY_const_one {ρ : ℕ} (hρ : 1 ≤ ρ) {R : Type*} [CommRing R] (n : ℕ) :
    unrestrictedParamY (fun (_ : Fin ρ) _ ↦ (1 : R)) n = (unrestrictedAllOneY ρ n : R) := by
  rw [unrestrictedParamY_def]
  have hf : (fun _ : Fin ρ ↦ bAryFactorSeries (fun _ ↦ (1 : R))) =
      fun _ : Fin ρ ↦ (PowerSeries.mk 1 : R⟦X⟧) := funext fun _ ↦ bAryFactorSeries_const_one
  simp_rw [hf, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    mk_one_pow_eq_mk_choose_add_sub hρ, PowerSeries.coeff_mk, unrestrictedAllOneY_def]

/-- Canonical bijection between weak compositions of `n` into `ρ` nonnegative parts and positive
integer compositions of `n + ρ` of length `ρ`. -/
def weakCompFinEquivComposition (ρ n : ℕ) :
    {x : Fin ρ → ℕ // ∑ i, x i = n} ≃ {c : Composition (n + ρ) // c.length = ρ} where
  toFun x :=
    ⟨{ blocks := List.ofFn fun i : Fin ρ ↦ x.1 i + 1
       blocks_pos hi := by obtain ⟨_, rfl⟩ := List.mem_ofFn.mp hi; exact Nat.succ_pos _
       blocks_sum := by
         rw [List.sum_ofFn, Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin,
           smul_eq_mul, mul_one, x.2] }, List.length_ofFn⟩
  invFun c :=
    ⟨fun i ↦ c.1.blocksFun (finCongr c.2.symm i) - 1, by
      have h1 : (∑ i : Fin ρ, (c.1.blocksFun (finCongr c.2.symm i) - 1)) + ρ =
          ∑ i : Fin ρ, c.1.blocksFun (finCongr c.2.symm i) := by
        calc (∑ i : Fin ρ, (c.1.blocksFun (finCongr c.2.symm i) - 1)) + ρ
            = ∑ i : Fin ρ, (c.1.blocksFun (finCongr c.2.symm i) - 1 + 1) := by
              rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin, smul_eq_mul, mul_one]
          _ = ∑ i : Fin ρ, c.1.blocksFun (finCongr c.2.symm i) :=
              Finset.sum_congr rfl fun i _ ↦ Nat.sub_add_cancel (c.1.one_le_blocksFun _)
      rw [Fintype.sum_equiv (finCongr c.2.symm) _ c.1.blocksFun fun _ ↦ rfl,
        c.1.sum_blocksFun] at h1
      dsimp only; omega⟩
  left_inv x := by ext1; funext i; simp [Composition.blocksFun]
  right_inv c := by
    have hlen : (List.ofFn fun i : Fin ρ ↦ c.1.blocksFun (finCongr c.2.symm i) - 1 + 1).length =
        c.1.blocks.length := by simp [c.2]
    refine Subtype.ext (Composition.ext (List.ext_getElem hlen fun k hk1 _ ↦ ?_))
    simp only [List.length_ofFn] at hk1
    rw [List.getElem_ofFn, Nat.sub_add_cancel (c.1.one_le_blocksFun (finCongr c.2.symm ⟨k, hk1⟩))]
    rfl

/-- Weak compositions of `n` into `ρ` parts and positive compositions of `n + ρ` of length `ρ` have
the same cardinality. -/
theorem ncard_weakComp_eq_card_composition (ρ n : ℕ) :
    {x : Fin ρ → ℕ | ∑ i, x i = n}.ncard = #{c : Composition (n + ρ) | c.length = ρ} := by
  rw [← Nat.card_coe_set_eq]; change Nat.card {x : Fin ρ → ℕ // ∑ i, x i = n} = _
  rw [Nat.card_congr (weakCompFinEquivComposition ρ n), Nat.card_eq_fintype_card,
    Fintype.card_subtype]

/-- For $\rho \ge 1$, `unrestrictedAllOneY ρ n` counts positive-part compositions of $n + \rho$ of
length $\rho$. -/
theorem unrestrictedAllOneY_eq_card_composition {ρ : ℕ} (hρ : 1 ≤ ρ) (n : ℕ) :
    unrestrictedAllOneY ρ n = #{c : Composition (n + ρ) | c.length = ρ} := by
  rw [Composition.card_filter_length_eq_choose (by omega) hρ, unrestrictedAllOneY_def]

/-- For $\rho \ge 1$, `unrestrictedAllOneY ρ n` counts weak compositions of `n` into $\rho$
nonnegative parts. -/
theorem unrestrictedAllOneY_eq_ncard_weakComp {ρ : ℕ} (hρ : 1 ≤ ρ) (n : ℕ) :
    unrestrictedAllOneY ρ n = {x : Fin ρ → ℕ | ∑ i, x i = n}.ncard := by
  rw [ncard_weakComp_eq_card_composition, unrestrictedAllOneY_eq_card_composition hρ n]

/-- Source counterexample at $\rho = 2, n = 1$: `Composition 1` has `0` length-2 compositions,
whereas $Y_1 = 2$. -/
theorem counterexample_lem_6_1_one :
    #{c : Composition 1 | c.length = 2} = 0 ∧ unrestrictedAllOneY 2 1 = 2 ∧
      #{c : Composition 1 | c.length = 2} ≠ unrestrictedAllOneY 2 1 := by
  have h0 : #{c : Composition 1 | c.length = 2} = 0 := by
    rw [Composition.card_filter_length_eq_choose (by omega) (by omega)]; decide
  have h2 : unrestrictedAllOneY 2 1 = 2 := by decide
  exact ⟨h0, h2, by rw [h0, h2]; decide⟩

/-- Source counterexample at $\rho = 2, n = 2$: `Composition 2` has `1` length-2 composition,
whereas $Y_2 = 3$. -/
theorem counterexample_lem_6_1_two :
    #{c : Composition 2 | c.length = 2} = 1 ∧ unrestrictedAllOneY 2 2 = 3 ∧
      #{c : Composition 2 | c.length = 2} ≠ unrestrictedAllOneY 2 2 := by
  have h1 : #{c : Composition 2 | c.length = 2} = 1 := by
    rw [Composition.card_filter_length_eq_choose (by omega) (by omega)]; decide
  have h3 : unrestrictedAllOneY 2 2 = 3 := by decide
  exact ⟨h1, h3, by rw [h1, h3]; decide⟩

/-- Repaired recurrence for $C_b^\rho(n)$ using $Y_m = \binom{m + \rho - 1}{\rho - 1}$. -/
theorem unrestrictedCount_recurrence {b : ℕ} (hb : 2 ≤ b) {ρ : ℕ} (hρ : 1 ≤ ρ) (n : ℕ)
    {j : ℕ} (hj : j < b) :
    unrestrictedCount b ρ (b * n + j) =
      ∑ k ∈ Finset.range (n + 1),
        unrestrictedAllOneY ρ (b * k + j) * unrestrictedCount b ρ (n - k) := by
  have h := unrestrictedParamCoeff_recurrence hb ρ (fun _ _ ↦ (1 : ℤ)) n hj
  simp_rw [unrestrictedParamCoeff_const_one hb ρ, unrestrictedParamY_const_one hρ] at h
  exact_mod_cast h

/-- Repaired recurrence expressed via positive-part compositions of $bk + j + \rho$ of length
$\rho$. -/
theorem unrestrictedCount_recurrence_composition {b : ℕ} (hb : 2 ≤ b) {ρ : ℕ} (hρ : 1 ≤ ρ)
    (n : ℕ) {j : ℕ} (hj : j < b) :
    unrestrictedCount b ρ (b * n + j) =
      ∑ k ∈ Finset.range (n + 1),
        #{c : Composition (b * k + j + ρ) | c.length = ρ} * unrestrictedCount b ρ (n - k) := by
  rw [unrestrictedCount_recurrence hb hρ n hj]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [unrestrictedAllOneY_eq_card_composition hρ]

/-- Repaired recurrence expressed via weak compositions of $bk + j$ into $\rho$ parts. -/
theorem unrestrictedCount_recurrence_weakComp {b : ℕ} (hb : 2 ≤ b) {ρ : ℕ} (hρ : 1 ≤ ρ)
    (n : ℕ) {j : ℕ} (hj : j < b) :
    unrestrictedCount b ρ (b * n + j) =
      ∑ k ∈ Finset.range (n + 1),
        {x : Fin ρ → ℕ | ∑ i, x i = b * k + j}.ncard * unrestrictedCount b ρ (n - k) := by
  rw [unrestrictedCount_recurrence hb hρ n hj]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [unrestrictedAllOneY_eq_ncard_weakComp hρ]

/-- Source counterexample at $b = 2, \rho = 2, n = 1, j = 0$: literal positive-part compositions
yield `1`, whereas $C_2^2(2) = 5$. -/
theorem counterexample_prop_6_2 :
    (∑ k ∈ Finset.range (1 + 1),
        #{c : Composition (2 * k + 0) | c.length = 2} * unrestrictedCount 2 2 (1 - k)) = 1 ∧
      unrestrictedCount 2 2 (2 * 1 + 0) = 5 ∧
      (∑ k ∈ Finset.range (1 + 1),
          #{c : Composition (2 * k + 0) | c.length = 2} * unrestrictedCount 2 2 (1 - k)) ≠
        unrestrictedCount 2 2 (2 * 1 + 0) := by
  have hc0 : unrestrictedCount 2 2 0 = 1 := unrestrictedCount_zero 2 2
  have hc1 : unrestrictedCount 2 2 1 = 2 := by
    simpa [hc0] using unrestrictedCount_recurrence (by omega : 2 ≤ 2) (by omega : 1 ≤ 2) 0
      (by omega : 1 < 2)
  have hc2 : unrestrictedCount 2 2 2 = 5 := by
    have h := unrestrictedCount_recurrence (by omega : 2 ≤ 2) (by omega : 1 ≤ 2) 1
      (by omega : 0 < 2)
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add] at h
    simpa [unrestrictedAllOneY_two_left, hc0, hc1] using h
  have hcomp0 : #{c : Composition 0 | c.length = 2} = 0 :=
    Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun c _ hlen ↦ by
      have := c.length_le; omega)
  have hcomp2 : #{c : Composition 2 | c.length = 2} = 1 := by
    rw [Composition.card_filter_length_eq_choose (by omega) (by omega)]; decide
  have hsum : (∑ k ∈ Finset.range (1 + 1),
      #{c : Composition (2 * k + 0) | c.length = 2} * unrestrictedCount 2 2 (1 - k)) = 1 := by
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
      zero_add]
    change #{c : Composition 0 | c.length = 2} * unrestrictedCount 2 2 1 +
        #{c : Composition 2 | c.length = 2} * unrestrictedCount 2 2 0 = 1
    rw [hcomp0, hcomp2, hc0]; simp
  exact ⟨hsum, by simpa using hc2, by rw [hsum]; simp [hc2]⟩

/-- One-color $b$-ary recurrence $C_b^1(bn + j) = \sum_{k=0}^n C_b^1(n - k)$ for $j < b$. -/
theorem unrestrictedCount_one_recurrence {b : ℕ} (hb : 2 ≤ b) (n : ℕ) {j : ℕ} (hj : j < b) :
    unrestrictedCount b 1 (b * n + j) =
      ∑ k ∈ Finset.range (n + 1), unrestrictedCount b 1 (n - k) := by
  simpa [unrestrictedAllOneY_one_left] using
    unrestrictedCount_recurrence hb (by omega : 1 ≤ 1) n hj

/-- Residue invariance for 1-color $b$-ary partitions: $C_b^1(bn + j) = C_b^1(bn)$ for $j < b$. -/
theorem unrestrictedCount_one_mul_add_eq {b : ℕ} (hb : 2 ≤ b) (n : ℕ) {j : ℕ} (hj : j < b) :
    unrestrictedCount b 1 (b * n + j) = unrestrictedCount b 1 (b * n) := by
  rw [unrestrictedCount_one_recurrence hb n hj,
    ← unrestrictedCount_one_recurrence hb n (by omega : 0 < b), add_zero]

/-- Backward-difference identity $C_b^1(bn) - C_b^1(bn - 1) = C_b^1(n)$ for $n \ge 1$. -/
theorem unrestrictedCount_one_mul_sub {b : ℕ} (hb : 2 ≤ b) {n : ℕ} (hn : 1 ≤ n) :
    (unrestrictedCount b 1 (b * n) : ℤ) - (unrestrictedCount b 1 (b * n - 1) : ℤ) =
      (unrestrictedCount b 1 n : ℤ) := by
  have h1 : unrestrictedCount b 1 (b * n) =
      ∑ k ∈ Finset.range (n + 1), unrestrictedCount b 1 (n - k) := by
    simpa using unrestrictedCount_one_recurrence hb n (by omega : 0 < b)
  have hsub : b * n - 1 = b * (n - 1) + (b - 1) := by
    have : b * n = b * (n - 1) + b := by
      calc b * n = b * (n - 1 + 1) := by rw [Nat.sub_add_cancel hn]
        _ = b * (n - 1) + b := by ring
    omega
  have h2 : unrestrictedCount b 1 (b * n - 1) =
      ∑ k ∈ Finset.range n, unrestrictedCount b 1 (n - 1 - k) := by
    rw [hsub]
    simpa [Nat.sub_add_cancel hn] using
      unrestrictedCount_one_recurrence hb (n - 1) (by omega : b - 1 < b)
  have hcongr : (∑ k ∈ Finset.range n, unrestrictedCount b 1 (n - (k + 1))) =
      ∑ k ∈ Finset.range n, unrestrictedCount b 1 (n - 1 - k) :=
    Finset.sum_congr rfl fun k _ ↦ by rw [Nat.sub_sub, Nat.add_comm]
  rw [h1, Finset.sum_range_succ', Nat.sub_zero, h2, hcongr]; omega

/-- Zero-extended 1-color difference identity $C_b^1(bn) - C_b^1(bn - 1) = C_b^1(n)$ for all
$n \ge 0$. -/
theorem extendZero_unrestrictedCount_one_sub {b : ℕ} (hb : 2 ≤ b) (n : ℕ) :
    Int.extendZero (fun m ↦ (unrestrictedCount b 1 m : ℤ)) (b * n) -
        Int.extendZero (fun m ↦ (unrestrictedCount b 1 m : ℤ)) ((b : ℤ) * n - 1) =
      (unrestrictedCount b 1 n : ℤ) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · have hge : (1 : ℤ) ≤ (b : ℤ) * n := by nlinarith
    rw [show (b : ℤ) * n = ((b * n : ℕ) : ℤ) by push_cast; rfl, Int.extendZero_natCast,
      Int.extendZero_of_nonneg _ (by omega),
      show (((b * n : ℕ) : ℤ) - 1).toNat = b * n - 1 by omega]
    exact unrestrictedCount_one_mul_sub hb hn

/-- Formal product identity $F_b^\rho(X) (1 - X)^\rho = F_b^\rho(X^b)$ over any commutative
ring `R`. -/
theorem unrestrictedSeries_mul_one_sub_pow {b : ℕ} (hb : 2 ≤ b) (ρ : ℕ) {R : Type*} [CommRing R] :
    unrestrictedParamSeries b hb ρ (fun _ _ ↦ (1 : R)) * (1 - PowerSeries.X) ^ ρ =
      PowerSeries.expand b (by omega) (unrestrictedParamSeries b hb ρ (fun _ _ ↦ (1 : R))) := by
  have h1 := unrestrictedParamSeries_eq_mul_expand b hb ρ (fun _ _ ↦ (1 : R))
  have hf : (∏ _ : Fin ρ, bAryFactorSeries (fun _ ↦ (1 : R))) = (PowerSeries.mk 1 : R⟦X⟧) ^ ρ := by
    simp_rw [bAryFactorSeries_const_one, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hmul : (PowerSeries.mk 1 : R⟦X⟧) ^ ρ * (1 - PowerSeries.X) ^ ρ = 1 := by
    rw [← mul_pow, PowerSeries.mk_one_mul_one_sub_eq_one, one_pow]
  conv_lhs => rw [h1]
  rw [hf, mul_assoc, mul_comm (PowerSeries.expand _ _ _) _, ← mul_assoc, hmul, one_mul]

/-- Coefficient-wise alternating binomial difference identity equal to $[X^n] F_b^\rho(X^b)$. -/
theorem sum_neg_one_pow_choose_mul_extendZero_unrestrictedCount {b : ℕ} (hb : 2 ≤ b) (ρ n : ℕ) :
    ∑ j ∈ Finset.range (ρ + 1),
        (-1 : ℤ) ^ j * (ρ.choose j : ℤ) *
          Int.extendZero (fun m ↦ (unrestrictedCount b ρ m : ℤ)) ((n : ℤ) - j) =
      PowerSeries.coeff n
        (PowerSeries.expand b (by omega) (unrestrictedParamSeries b hb ρ (fun _ _ ↦ (1 : ℤ)))) := by
  let P : Polynomial ℤ := (1 - Polynomial.X) ^ ρ
  have hP_deg : P.natDegree ≤ ρ := by
    have h1 : (1 - Polynomial.X : Polynomial ℤ).natDegree ≤ 1 := by compute_degree!
    exact Polynomial.natDegree_pow_le.trans (by simpa using Nat.mul_le_mul_left ρ h1)
  have hP_eq : P = ∑ j ∈ Finset.range (ρ + 1),
      Polynomial.C ((-1 : ℤ) ^ j * (ρ.choose j : ℤ)) * Polynomial.X ^ j := by
    dsimp only [P]; rw [sub_eq_add_neg, add_comm, add_pow]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [one_pow, mul_one, neg_pow, map_mul, map_pow, Polynomial.C_neg, Polynomial.C_1,
      Polynomial.C_eq_natCast]; ring
  have hP_coeff : ∀ j ∈ Finset.range (ρ + 1), P.coeff j = (-1 : ℤ) ^ j * (ρ.choose j : ℤ) := by
    intro j hj; rw [Finset.mem_range] at hj
    rw [hP_eq, Polynomial.finsetSum_coeff, Finset.sum_eq_single j]
    · simp only [Polynomial.coeff_C_mul_X_pow, ite_true]
    · intro i _ hi; rw [Polynomial.coeff_C_mul_X_pow, ite_eq_right hi.symm]
    · exact fun hnot ↦ absurd (Finset.mem_range.mpr hj) hnot
  have hP_coe : (P : ℤ⟦X⟧) = (1 - PowerSeries.X) ^ ρ := by simp [P, Polynomial.coe_X]
  have hF := congrArg (PowerSeries.coeff n) (unrestrictedSeries_mul_one_sub_pow hb ρ (R := ℤ))
  rw [← hP_coe, coeff_mul_polynomial_eq_sum_extendZero _ P hP_deg n] at hF
  refine Eq.trans ?_ hF
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  simp_rw [← unrestrictedParamCoeff_def, unrestrictedParamCoeff_const_one hb ρ, hP_coeff j hj]

/-- Alternating binomial difference identity at multiples of $b$:
$\sum_{i=0}^\rho (-1)^i \binom{\rho}{i} C_b^\rho(bn - i) = C_b^\rho(n)$. -/
theorem unrestrictedCount_alternating_mul {b : ℕ} (hb : 2 ≤ b) (ρ n : ℕ) :
    ∑ i ∈ Finset.range (ρ + 1),
        (-1 : ℤ) ^ i * (ρ.choose i : ℤ) *
          Int.extendZero (fun m ↦ (unrestrictedCount b ρ m : ℤ)) ((b : ℤ) * n - i) =
      (unrestrictedCount b ρ n : ℤ) := by
  have h := sum_neg_one_pow_choose_mul_extendZero_unrestrictedCount hb ρ (b * n)
  rw [PowerSeries.coeff_expand_mul] at h
  have hc := unrestrictedParamCoeff_const_one hb ρ (R := ℤ) n
  rw [unrestrictedParamCoeff_def] at hc; simpa [hc] using h

/-- Alternating binomial difference identity off multiples of $b$:
$\sum_{i=0}^\rho (-1)^i \binom{\rho}{i} C_b^\rho(bn + r - i) = 0$ for $1 \le r \le b - 1$. -/
theorem unrestrictedCount_alternating_mul_add {b : ℕ} (hb : 2 ≤ b) (ρ n : ℕ)
    {r : ℕ} (hr1 : 1 ≤ r) (hrb : r ≤ b - 1) :
    ∑ i ∈ Finset.range (ρ + 1),
        (-1 : ℤ) ^ i * (ρ.choose i : ℤ) *
          Int.extendZero (fun m ↦ (unrestrictedCount b ρ m : ℤ)) ((b : ℤ) * n + r - i) = 0 := by
  have h := sum_neg_one_pow_choose_mul_extendZero_unrestrictedCount hb ρ (b * n + r)
  have hnd : ¬ b ∣ b * n + r := fun hd ↦ by
    have hmod : (b * n + r) % b = 0 := Nat.mod_eq_zero_of_dvd hd
    rw [Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega : r < b)] at hmod; omega
  rw [PowerSeries.coeff_expand_of_not_dvd b (by omega) _ hnd] at h; simpa [add_sub_assoc] using h

/-- Second-difference relation $C_b^2(bn + 1) - 2 C_b^2(bn) + C_b^2(bn - 1) = 0$ for $b \ge 2$
and $n \ge 1$. -/
theorem unrestrictedCount_two_mul_add_one_sub {b : ℕ} (hb : 2 ≤ b) {n : ℕ} (hn : 1 ≤ n) :
    (unrestrictedCount b 2 (b * n + 1) : ℤ) - 2 * (unrestrictedCount b 2 (b * n) : ℤ) +
        (unrestrictedCount b 2 (b * n - 1) : ℤ) = 0 := by
  have h := unrestrictedCount_alternating_mul_add hb 2 n (r := 1) (by omega) (by omega)
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add] at h
  have h2 : 2 ≤ b * n + 1 := by nlinarith
  rw [show (b : ℤ) * n + (1 : ℕ) - (0 : ℕ) = ((b * n + 1 : ℕ) : ℤ) by push_cast; ring,
    show (b : ℤ) * n + (1 : ℕ) - (1 : ℕ) = ((b * n : ℕ) : ℤ) by push_cast; ring,
    show (b : ℤ) * n + (1 : ℕ) - (2 : ℕ) = ((b * n - 1 : ℕ) : ℤ) by omega,
    Int.extendZero_natCast, Int.extendZero_natCast, Int.extendZero_natCast] at h
  norm_num at h; linarith

/-- Second-difference recurrence $C_b^2(bn) - 2 C_b^2(bn - 1) + C_b^2(bn - 2) = C_b^2(n)$ for
$b \ge 2$ and $n \ge 1$. -/
theorem unrestrictedCount_two_mul_sub {b : ℕ} (hb : 2 ≤ b) {n : ℕ} (hn : 1 ≤ n) :
    (unrestrictedCount b 2 (b * n) : ℤ) - 2 * (unrestrictedCount b 2 (b * n - 1) : ℤ) +
        (unrestrictedCount b 2 (b * n - 2) : ℤ) = (unrestrictedCount b 2 n : ℤ) := by
  have h := unrestrictedCount_alternating_mul hb 2 n
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add] at h
  have h2 : 2 ≤ b * n := by nlinarith
  rw [show (b : ℤ) * n - (0 : ℕ) = ((b * n : ℕ) : ℤ) by push_cast; ring,
    show (b : ℤ) * n - (1 : ℕ) = ((b * n - 1 : ℕ) : ℤ) by omega,
    show (b : ℤ) * n - (2 : ℕ) = ((b * n - 2 : ℕ) : ℤ) by omega,
    Int.extendZero_natCast, Int.extendZero_natCast, Int.extendZero_natCast] at h
  norm_num at h; linarith

/-- Concrete evaluation of $C_2^2(n)$ for $0 \le n \le 6$ (`1, 2, 5, 8, 16, 24, 40`) via the
second-difference recurrences, together with the $(2, 3)$-restricted comparison $16 = 13 + 3$ at
$n = 4$. -/
theorem unrestrictedCount_two_two_values :
    unrestrictedCount 2 2 0 = 1 ∧ unrestrictedCount 2 2 1 = 2 ∧
      unrestrictedCount 2 2 2 = 5 ∧ unrestrictedCount 2 2 3 = 8 ∧
      unrestrictedCount 2 2 4 = 16 ∧ unrestrictedCount 2 2 5 = 24 ∧
      unrestrictedCount 2 2 6 = 40 ∧
      coloredBAryCount 2 2 (fun r m ↦ if r.1 = 0 then m ≤ 2 else m ≤ 3) 4 = 13 ∧
      unrestrictedCount 2 2 4 =
        coloredBAryCount 2 2 (fun r m ↦ if r.1 = 0 then m ≤ 2 else m ≤ 3) 4 + 3 := by
  classical
  have c0 : unrestrictedCount 2 2 0 = 1 := unrestrictedCount_zero 2 2
  have c1 : unrestrictedCount 2 2 1 = 2 := by
    simpa [c0] using unrestrictedCount_recurrence (by omega : 2 ≤ 2) (by omega : 1 ≤ 2) 0
      (by omega : 1 < 2)
  have hrec := fun n hn ↦ unrestrictedCount_two_mul_sub (by omega : 2 ≤ 2) (n := n) hn
  have hodd := fun n hn ↦ unrestrictedCount_two_mul_add_one_sub (by omega : 2 ≤ 2) (n := n) hn
  have c2 : unrestrictedCount 2 2 2 = 5 := by have h := hrec 1 (by omega); norm_num at h; omega
  have c3 : unrestrictedCount 2 2 3 = 8 := by have h := hodd 1 (by omega); norm_num at h; omega
  have c4 : unrestrictedCount 2 2 4 = 16 := by have h := hrec 2 (by omega); norm_num at h; omega
  have c5 : unrestrictedCount 2 2 5 = 24 := by have h := hodd 2 (by omega); norm_num at h; omega
  have c6 : unrestrictedCount 2 2 6 = 40 := by have h := hrec 3 (by omega); norm_num at h; omega
  let allow : Fin 2 → ℕ → Prop := fun r m ↦ if r.1 = 0 then m ≤ 2 else m ≤ 3
  let f : Fin 2 → ℤ⟦X⟧ := fun r ↦ bAryFactorSeries (fun k ↦ if allow r k then (1 : ℤ) else 0)
  have hf : ∀ i, PowerSeries.constantCoeff (f i) = 1 := fun _ ↦ constantCoeff_bAryFactorSeries _
  have hf0 : f 0 = 1 + PowerSeries.X + PowerSeries.X ^ 2 := by
    ext k; rcases k with _ | _ | _ | k <;> simp [f, allow, PowerSeries.coeff_X]
  have hf1 : f 1 = 1 + PowerSeries.X + PowerSeries.X ^ 2 + PowerSeries.X ^ 3 := by
    ext k; rcases k with _ | _ | _ | _ | k <;> simp [f, allow, PowerSeries.coeff_X]
  have hprod : (∏ i : Fin 2, f i) = 1 + 2 * PowerSeries.X + 3 * PowerSeries.X ^ 2 +
      3 * PowerSeries.X ^ 3 + 2 * PowerSeries.X ^ 4 + PowerSeries.X ^ 5 := by
    rw [Fin.prod_univ_two, hf0, hf1]; ring
  have hres : ∀ m, (coloredBAryCount 2 2 allow m : ℤ) =
      PowerSeries.coeff m (bAryProductSeries 2 (by omega) f) := fun m ↦ by
    have h := coeff_bAryProductSeries_indicator_eq_coloredBAryCount (R := ℤ) (by omega : 2 ≤ 2) 2
      allow (fun r ↦ by dsimp [allow]; split_ifs <;> omega) m
    rw [← h]; congr 1; refine congrArg (bAryProductSeries 2 (by omega)) (funext fun r ↦ ?_)
    exact congrArg bAryFactorSeries (funext fun k ↦ by split_ifs <;> rfl)
  have r0 : (coloredBAryCount 2 2 allow 0 : ℤ) = 1 := by
    rw [coloredBAryCount_zero 2 2 fun r ↦ by dsimp [allow]; split_ifs <;> omega]; rfl
  have hr_rec : ∀ n {j : ℕ}, j < 2 →
      (coloredBAryCount 2 2 allow (2 * n + j) : ℤ) = ∑ k ∈ Finset.range (n + 1),
        PowerSeries.coeff (2 * k + j) (∏ i : Fin 2, f i) *
          (coloredBAryCount 2 2 allow (n - k) : ℤ) := fun n j hj ↦ by
    rw [hres, coeff_bAryProductSeries_recurrence (by omega : 2 ≤ 2) hf n hj]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [← hres]
  have r1 : (coloredBAryCount 2 2 allow 1 : ℤ) = 2 := by
    have h := hr_rec 0 (j := 1) (by omega); simp [hprod, PowerSeries.coeff_X, r0] at h; omega
  have r2 : (coloredBAryCount 2 2 allow 2 : ℤ) = 5 := by
    have h := hr_rec 1 (j := 0) (by omega)
    simp [Finset.sum_range_succ, hprod, PowerSeries.coeff_X, PowerSeries.coeff_X_pow, r0, r1] at h
    omega
  have r4 : (coloredBAryCount 2 2 allow 4 : ℤ) = 13 := by
    have h := hr_rec 2 (j := 0) (by omega)
    simp [Finset.sum_range_succ, hprod, PowerSeries.coeff_X, PowerSeries.coeff_X_pow, r0, r1, r2]
      at h; omega
  have h13 : coloredBAryCount 2 2 allow 4 = 13 := by exact_mod_cast r4
  exact ⟨c0, c1, c2, c3, c4, c5, c6, h13, by dsimp [allow] at h13; omega⟩

/-! ### Section 6.2: Divisibility-Constrained Multiplicities and $q$-Pochhammer Congruences -/

/-- Number of $\rho$-color $b$-ary partitions of `n` in which every part of color $r + 1$ occurs a
multiple of $r + 1$ times ($\overline{C}_b^\rho(n)$). -/
noncomputable def unrestrictedMultDivCount (b ρ n : ℕ) : ℕ :=
  coloredBAryCount b ρ (fun r m ↦ (r.1 + 1) ∣ m) n

/-- Definitional unfolding of `unrestrictedMultDivCount`. -/
theorem unrestrictedMultDivCount_def (b ρ n : ℕ) :
    unrestrictedMultDivCount b ρ n = coloredBAryCount b ρ (fun r m ↦ (r.1 + 1) ∣ m) n := rfl

/-- Base value $\overline{C}_b^\rho(0) = 1$. -/
@[simp, grind =] theorem unrestrictedMultDivCount_zero (b ρ : ℕ) :
    unrestrictedMultDivCount b ρ 0 = 1 := coloredBAryCount_zero b ρ fun r ↦ dvd_zero (r.1 + 1)

/-- Characterization of the divisibility-constrained multiplicity condition on occurring parts. -/
theorem isColoredBAryMult_multDiv_iff {b ρ n : ℕ}
    (Λ : Combinatorics.ColoredPartition (bAryColorWeight b ρ) n) :
    IsColoredBAryMult b ρ (fun r m ↦ (r.1 + 1) ∣ m) Λ ↔
      ∀ p ∈ Λ.parts, ∀ _ : p.2 < ρ, (p.2 + 1) ∣ Λ.parts.count p :=
  isColoredBAryMult_iff_forall_mem (fun r ↦ dvd_zero (r.1 + 1)) Λ

/-- Combinatorial filter expression for `unrestrictedMultDivCount b ρ n`. -/
theorem unrestrictedMultDivCount_eq_card_filter (b ρ n : ℕ) :
    unrestrictedMultDivCount b ρ n =
      #{Λ : Combinatorics.ColoredPartition (bAryColorWeight b ρ) n |
        ∀ p ∈ Λ.parts, ∀ _ : p.2 < ρ, (p.2 + 1) ∣ Λ.parts.count p} := by
  classical
  rw [unrestrictedMultDivCount_def, coloredBAryCount_def]
  congr 1; ext Λ; simp [isColoredBAryMult_multDiv_iff]

/-- Formal generating series $\sum_{n \ge 0} \overline{C}_b^\rho(n) X^n$. -/
noncomputable def unrestrictedMultDivSeries (b : ℕ) (hb : 2 ≤ b) (ρ : ℕ) {R : Type*}
    [CommRing R] : R⟦X⟧ :=
  bAryProductSeries b hb fun r : Fin ρ ↦
    PowerSeries.expand (r.1 + 1) (Nat.succ_ne_zero r.1) (PowerSeries.mk 1 : R⟦X⟧)

/-- Definitional unfolding of `unrestrictedMultDivSeries`. -/
theorem unrestrictedMultDivSeries_def (b : ℕ) (hb : 2 ≤ b) (ρ : ℕ) {R : Type*} [CommRing R] :
    unrestrictedMultDivSeries b hb ρ =
      bAryProductSeries b hb (fun r : Fin ρ ↦
        PowerSeries.expand (r.1 + 1) (Nat.succ_ne_zero r.1) (PowerSeries.mk 1 : R⟦X⟧)) := rfl

/-- Exact coefficient identity $[X^n] \mathrm{unrestrictedMultDivSeries} =
\overline{C}_b^\rho(n)$ over any commutative ring `R`. -/
theorem coeff_unrestrictedMultDivSeries_eq {b : ℕ} (hb : 2 ≤ b) (ρ : ℕ) {R : Type*} [CommRing R]
    (n : ℕ) :
    PowerSeries.coeff n (unrestrictedMultDivSeries b hb ρ (R := R)) =
      (unrestrictedMultDivCount b ρ n : R) := by
  have h := coeff_bAryProductSeries_indicator_eq_coloredBAryCount (R := R) hb ρ
    (fun r m ↦ (r.1 + 1) ∣ m) (fun r ↦ dvd_zero (r.1 + 1)) n
  rw [unrestrictedMultDivCount_def, ← h, unrestrictedMultDivSeries_def]; congr 1
  refine congrArg (bAryProductSeries b hb) (funext fun r ↦ ?_)
  rw [← bAryFactorSeries_ite_dvd (R := R) (Nat.succ_pos r.1)]
  exact congrArg bAryFactorSeries (funext fun k ↦ by split_ifs <;> rfl)

private lemma unrestrictedMultDivSeries_eq_param (b : ℕ) (hb : 2 ≤ b) (ρ : ℕ) {R : Type*}
    [CommRing R] :
    (bAryProductSeries b hb fun r : Fin ρ ↦
        bAryFactorSeries (fun k ↦ if (r.1 + 1) ∣ k then (1 : R) else 0)) =
      unrestrictedMultDivSeries b hb ρ := by
  rw [unrestrictedMultDivSeries_def]
  congr 1; funext r; exact bAryFactorSeries_ite_dvd' (r.1 + 1) (Nat.succ_pos r.1)

/-- Infinite-product convergence $\prod_{j=0}^\infty \prod_{i=1}^\rho (1 - q^{i b^j})^{-1} =
\sum_{n=0}^\infty \overline{C}_b^\rho(n) q^n$ on $|q| < 1$. -/
theorem hasProd_unrestrictedMultDivCount_complex {b : ℕ} (hb : 2 ≤ b) (ρ : ℕ) {q : ℂ}
    (hq : ‖q‖ < 1) :
    HasProd (fun j : ℕ ↦ ∏ i : Fin ρ, (1 - q ^ ((i.1 + 1) * b ^ j))⁻¹)
      (∑' n : ℕ, (unrestrictedMultDivCount b ρ n : ℂ) * q ^ n) := by
  let z : Fin ρ → ℕ → ℂ := fun r m ↦ if (r.1 + 1) ∣ m then 1 else 0
  have hz : ∀ i {k : ℕ}, 1 ≤ k → ‖z i k‖ ≤ (1 : ℝ) ^ k := fun i k _ ↦ by
    dsimp [z]; split_ifs <;> norm_num
  have hq1 : ‖q‖ < 1 / (1 : ℝ) := by simpa using hq
  have hgf : (∑' n : ℕ, (unrestrictedMultDivCount b ρ n : ℂ) * q ^ n) =
      (bAryProductSeries b hb fun i ↦ bAryFactorSeries (z i)).evalAt q := by
    rw [PowerSeries.evalAt_def, unrestrictedMultDivSeries_eq_param b hb ρ]
    exact tsum_congr fun n ↦ by rw [smul_eq_mul, coeff_unrestrictedMultDivSeries_eq hb ρ n]
  rw [hgf]
  refine (hasProd_bAryProduct_complex hb le_rfl hz hq1).congr_fun fun j ↦
    Finset.prod_congr rfl fun i _ ↦ ?_
  have hqj : ‖q ^ (b ^ j)‖ < 1 := by simpa using norm_pow_lt_one_div_of_two_le hb le_rfl hq1 j
  have hqij : ‖(q ^ (b ^ j)) ^ (i.1 + 1)‖ < 1 := by
    rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hqj (Nat.succ_ne_zero i.1)
  rw [bAryFactorSeries_ite_dvd' (i.1 + 1) (Nat.succ_pos i.1),
    evalAt_expand _ (Nat.succ_pos i.1), ← bAryFactorSeries_const_one (R := ℂ),
    evalAt_bAryFactorSeries_const_one hqij, ← pow_mul, mul_comm (b ^ j) (i.1 + 1)]

/-- Analytic series convergence $\sum_{n=0}^\infty \overline{C}_b^\rho(n) q^n =
\prod_{j=0}^\infty \prod_{i=1}^\rho (1 - q^{i b^j})^{-1}$ on $|q| < 1$. -/
theorem hasSum_unrestrictedMultDivCount_complex {b : ℕ} (hb : 2 ≤ b) (ρ : ℕ) {q : ℂ}
    (hq : ‖q‖ < 1) :
    HasSum (fun n : ℕ ↦ (unrestrictedMultDivCount b ρ n : ℂ) * q ^ n)
      (∏' j : ℕ, ∏ i : Fin ρ, (1 - q ^ ((i.1 + 1) * b ^ j))⁻¹) := by
  let z : Fin ρ → ℕ → ℂ := fun r m ↦ if (r.1 + 1) ∣ m then 1 else 0
  have hz : ∀ i {k : ℕ}, 1 ≤ k → ‖z i k‖ ≤ (1 : ℝ) ^ k := fun i k _ ↦ by
    dsimp [z]; split_ifs <;> norm_num
  have hs := hasSum_bAryProductSeries_evalAt hb le_rfl hz (by simpa using hq)
  rw [PowerSeries.evalAt_def, unrestrictedMultDivSeries_eq_param b hb ρ] at hs
  have hgf : (∑' n : ℕ, PowerSeries.coeff n (unrestrictedMultDivSeries b hb ρ (R := ℂ)) • q ^ n) =
      ∏' j : ℕ, ∏ i : Fin ρ, (1 - q ^ ((i.1 + 1) * b ^ j))⁻¹ := by
    rw [(hasProd_unrestrictedMultDivCount_complex hb ρ hq).tprod_eq]
    exact tsum_congr fun n ↦ by rw [smul_eq_mul, coeff_unrestrictedMultDivSeries_eq hb ρ n]
  rw [hgf] at hs
  exact hs.congr_fun fun n ↦ by rw [coeff_unrestrictedMultDivSeries_eq hb ρ n]

/-- Geometric-series product form $\prod_{j=0}^\infty \prod_{i=1}^\rho (1 + \sum_{k \ge 1}
q^{k i b^j}) = \sum_{n=0}^\infty \overline{C}_b^\rho(n) q^n$ on $|q| < 1$. -/
theorem hasProd_unrestrictedMultDivCount_geom_complex {b : ℕ} (hb : 2 ≤ b) (ρ : ℕ) {q : ℂ}
    (hq : ‖q‖ < 1) :
    HasProd (fun j : ℕ ↦ ∏ i : Fin ρ, (1 + ∑' k : ℕ, q ^ ((k + 1) * (i.1 + 1) * b ^ j)))
      (∑' n : ℕ, (unrestrictedMultDivCount b ρ n : ℂ) * q ^ n) := by
  refine (hasProd_unrestrictedMultDivCount_complex hb ρ hq).congr_fun fun j ↦
    Finset.prod_congr rfl fun i _ ↦ ?_
  have hne : (i.1 + 1) * b ^ j ≠ 0 := mul_ne_zero (Nat.succ_ne_zero i.1) (pow_ne_zero j (by omega))
  have hnorm : ‖q ^ ((i.1 + 1) * b ^ j)‖ < 1 := by
    rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hq hne
  have hgeom := hasSum_geometric_of_norm_lt_one hnorm
  have hshift := hgeom.summable.tsum_eq_zero_add
  rw [pow_zero, hgeom.tsum_eq] at hshift; rw [hshift]; congr 1
  exact tsum_congr fun k ↦ by rw [← pow_mul]; congr 1; ring

/-- The number $\overline{Y}_n(\rho)$ of ordinary partitions of `n` with all parts at most $\rho$.
-/
def overlineY (ρ n : ℕ) : ℕ := #(Nat.Partition.restricted n (· ≤ ρ))

/-- Definitional unfolding of `overlineY`. -/
theorem overlineY_def (ρ n : ℕ) : overlineY ρ n = #(Nat.Partition.restricted n (· ≤ ρ)) := rfl

/-- Base value $\overline{Y}_0(\rho) = 1$. -/
@[simp, grind =] theorem overlineY_zero (ρ : ℕ) : overlineY ρ 0 = 1 := by
  have huniv : Nat.Partition.restricted 0 (· ≤ ρ) = Finset.univ := by
    ext p; simp [Nat.Partition.restricted, Nat.Partition.partition_zero_parts]
  rw [overlineY_def, huniv, Finset.card_univ, Fintype.card_unique]

/-- Conjugation duality: `overlineY ρ n` equals the number of partitions of `n` having at most
$\rho$ parts. -/
theorem overlineY_eq_card_filter_card_parts_le (ρ n : ℕ) :
    overlineY ρ n = #{p : n.Partition | p.parts.card ≤ ρ} := by
  rw [overlineY_def]
  refine Finset.card_bij (fun p _ ↦ p.conjugate) ?_ ?_ ?_
  · intro p hp
    simp only [Nat.Partition.restricted, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
    rw [Nat.Partition.card_conjugate_parts]
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · exact hp _ (Nat.Partition.largestPart_mem_parts hn p)
  · exact fun _ _ _ _ h ↦ by
      simpa [Nat.Partition.conjugate_conjugate] using congrArg Nat.Partition.conjugate h
  · intro q hq; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq
    refine ⟨q.conjugate, ?_, Nat.Partition.conjugate_conjugate q⟩
    simp only [Nat.Partition.restricted, Finset.mem_filter, Finset.mem_univ, true_and]
    exact fun a ha ↦ (Nat.Partition.le_largestPart_of_mem ha).trans (by simpa using hq)

/-- At $\rho = 1$, $\overline{Y}_n(1) = 1$ for every $n$. -/
@[simp, grind =] theorem overlineY_one_left (n : ℕ) : overlineY 1 n = 1 := by
  rw [overlineY_def]
  have hpart : Nat.Partition.restricted n (· ≤ 1) = {TauCeti.Nat.Partition.ones n} := by
    ext p; simp only [Nat.Partition.restricted, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_singleton]
    refine ⟨fun hp ↦ ?_, fun h a ha ↦ ?_⟩
    · ext1; rw [TauCeti.Nat.Partition.ones_parts]
      have h1 : ∀ a ∈ p.parts, a = 1 := fun a ha ↦ by
        have := p.parts_pos ha; have := hp a ha; omega
      refine Multiset.eq_replicate.mpr ⟨?_, h1⟩
      have hs := p.parts_sum
      rw [Multiset.eq_replicate_card.mpr h1, Multiset.sum_replicate, smul_eq_mul, mul_one] at hs
      exact hs
    · subst h; rw [TauCeti.Nat.Partition.ones_parts, Multiset.mem_replicate] at ha; omega
  rw [hpart, Finset.card_singleton]

/-- Formal generating series $\sum_{n \ge 0} \overline{Y}_n(\rho) X^n = \prod_{i=1}^\rho
(1 + X^i + X^{2i} + \dots)$ over any commutative ring `R`. -/
theorem mk_overlineY_eq_prod_expand {R : Type*} [CommRing R] (ρ : ℕ) :
    PowerSeries.mk (fun n ↦ (overlineY ρ n : R)) =
      ∏ i : Fin ρ,
        PowerSeries.expand (i.1 + 1) (Nat.succ_ne_zero i.1) (PowerSeries.mk 1 : R⟦X⟧) := by
  have hz : PowerSeries.mk (fun n ↦ (overlineY ρ n : ℤ)) =
      ∏ i : Fin ρ,
        PowerSeries.expand (i.1 + 1) (Nat.succ_ne_zero i.1) (PowerSeries.mk 1 : ℤ⟦X⟧) := by
    let instTop : TopologicalSpace ℤ := ⊥
    have instDisc : DiscreteTopology ℤ := ⟨rfl⟩
    have htp := Nat.Partition.powerSeriesMk_card_restricted_eq_tprod ℤ (· ≤ ρ)
    change PowerSeries.mk (fun n ↦ (overlineY ρ n : ℤ)) =
      ∏' i : ℕ, if i + 1 ≤ ρ then ∑' j : ℕ, (PowerSeries.X : ℤ⟦X⟧) ^ ((i + 1) * j) else 1 at htp
    have htprod : (∏' i : ℕ, if i + 1 ≤ ρ then ∑' j : ℕ, (PowerSeries.X : ℤ⟦X⟧) ^ ((i + 1) * j)
        else 1) =
        ∏ i ∈ Finset.range ρ, ∑' j : ℕ, (PowerSeries.X : ℤ⟦X⟧) ^ ((i + 1) * j) := by
      rw [tprod_eq_prod (s := Finset.range ρ) fun i hi ↦ by
        rw [Finset.mem_range, not_lt] at hi; exact ite_eq_right (by omega)]
      exact Finset.prod_congr rfl fun i hi ↦ ite_eq_left (by rw [Finset.mem_range] at hi; omega)
    have hfactor : ∀ m : ℕ, (hm : 1 ≤ m) →
        (∑' j : ℕ, (PowerSeries.X : ℤ⟦X⟧) ^ (m * j)) =
          PowerSeries.expand m (by omega) (PowerSeries.mk 1 : ℤ⟦X⟧) := fun m hm ↦ by
      have hsumm : Summable fun j : ℕ ↦ (PowerSeries.X : ℤ⟦X⟧) ^ (m * j) := by
        refine PowerSeries.WithPiTopology.summable_of_tendsto_order_atTop_nhds_top _
          (ENat.tendsto_nhds_top_iff_natCast_lt.mpr fun N ↦
            Filter.eventually_atTop.mpr ⟨N + 1, fun j hj ↦ ?_⟩)
        rw [PowerSeries.order_X_pow]; exact_mod_cast (show N < m * j by nlinarith)
      ext n
      have hc := (hsumm.hasSum.map (PowerSeries.coeff n)
        (PowerSeries.WithPiTopology.continuous_coeff ℤ n)).tsum_eq
      change (∑' j : ℕ, PowerSeries.coeff n ((PowerSeries.X : ℤ⟦X⟧) ^ (m * j))) = _ at hc
      rw [← hc]; simp only [PowerSeries.coeff_X_pow]
      by_cases hd : m ∣ n
      · obtain ⟨k, rfl⟩ := hd
        rw [PowerSeries.coeff_expand_mul, PowerSeries.coeff_mk, Pi.one_apply, tsum_eq_single k]
        · simp
        · exact fun j hj ↦ ite_eq_right fun h ↦ hj (Nat.mul_left_cancel hm h.symm)
      · rw [PowerSeries.coeff_expand_of_not_dvd m (by omega) _ hd,
          tsum_congr fun j ↦ ite_eq_right fun h ↦ hd ⟨j, h⟩, tsum_zero]
    rw [htp, htprod, Finset.prod_congr rfl fun i _ ↦ hfactor (i + 1) (Nat.succ_pos i),
      ← Fin.prod_univ_eq_prod_range
        (fun k ↦ PowerSeries.expand (k + 1) (Nat.succ_ne_zero k) (PowerSeries.mk 1 : ℤ⟦X⟧)) ρ]
  have hmk : PowerSeries.map (Int.castRingHom R) (PowerSeries.mk 1 : ℤ⟦X⟧) = PowerSeries.mk 1 := by
    ext k; simp
  ext n
  simpa [PowerSeries.coeff_map, map_prod, PowerSeries.map_expand, hmk] using
    congrArg (fun F ↦ PowerSeries.coeff n (PowerSeries.map (Int.castRingHom R) F)) hz

/-- Analytic generating function $\sum_{n=0}^\infty \overline{Y}_n(\rho) q^n = \prod_{i=1}^\rho
(1 - q^i)^{-1}$ on $|q| < 1$. -/
theorem hasSum_overlineY_complex (ρ : ℕ) {q : ℂ} (hq : ‖q‖ < 1) :
    HasSum (fun n : ℕ ↦ (overlineY ρ n : ℂ) * q ^ n) (∏ i : Fin ρ, (1 - q ^ (i.1 + 1))⁻¹) := by
  let f : Fin ρ → ℂ⟦X⟧ := fun i ↦
    PowerSeries.expand (i.1 + 1) (Nat.succ_ne_zero i.1) (PowerSeries.mk 1 : ℂ⟦X⟧)
  have hmk : (PowerSeries.mk 1 : ℂ⟦X⟧).OnOpenDisc 1 := by
    simpa [bAryFactorSeries_const_one] using
      onOpenDisc_bAryFactorSeries le_rfl (z := fun _ ↦ (1 : ℂ)) (fun {_} _ ↦ by simp)
  have hf_disc : ∀ i : Fin ρ, (f i).OnOpenDisc 1 := fun i ↦
    onOpenDisc_expand_of_le_one hmk le_rfl (Nat.succ_pos i.1)
  have hs := (onOpenDisc_prod_fin f hf_disc).hasSum_evalAt hq
  have heval_prod := evalAt_prod_fin hq f hf_disc
  rw [← mk_overlineY_eq_prod_expand (R := ℂ) ρ] at hs heval_prod; rw [heval_prod] at hs
  have hprod_eq : (∏ i : Fin ρ, (f i).evalAt q) = ∏ i : Fin ρ, (1 - q ^ (i.1 + 1))⁻¹ := by
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    have hqi : ‖q ^ (i.1 + 1)‖ < 1 := by
      rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hq (Nat.succ_ne_zero i.1)
    rw [evalAt_expand _ (Nat.succ_pos i.1), ← bAryFactorSeries_const_one (R := ℂ),
      evalAt_bAryFactorSeries_const_one hqi]
  rw [hprod_eq] at hs; exact hs.congr_fun fun n ↦ by simp [smul_eq_mul]

/-- Recurrence connecting $\overline{C}_b^\rho(n)$ and $\overline{Y}_n(\rho)$ for $j < b$. -/
theorem unrestrictedMultDivCount_recurrence {b : ℕ} (hb : 2 ≤ b) (ρ n : ℕ) {j : ℕ} (hj : j < b) :
    unrestrictedMultDivCount b ρ (b * n + j) =
      ∑ k ∈ Finset.range (n + 1),
        overlineY ρ (b * k + j) * unrestrictedMultDivCount b ρ (n - k) := by
  let f : Fin ρ → ℤ⟦X⟧ := fun i ↦
    PowerSeries.expand (i.1 + 1) (Nat.succ_ne_zero i.1) (PowerSeries.mk 1 : ℤ⟦X⟧)
  have hf : ∀ i, PowerSeries.constantCoeff (f i) = 1 := fun i ↦ by
    simp [f, PowerSeries.constantCoeff_expand]
  have hrec := coeff_bAryProductSeries_recurrence hb hf n hj
  have hC : ∀ m, PowerSeries.coeff m (bAryProductSeries b hb f) =
      (unrestrictedMultDivCount b ρ m : ℤ) := fun m ↦ by
    simpa [unrestrictedMultDivSeries_def, f] using
      coeff_unrestrictedMultDivSeries_eq hb ρ (R := ℤ) m
  have hY : ∀ m, PowerSeries.coeff m (∏ i : Fin ρ, f i) = (overlineY ρ m : ℤ) := fun m ↦ by
    rw [← mk_overlineY_eq_prod_expand (R := ℤ) ρ, PowerSeries.coeff_mk]
  simp_rw [hC, hY] at hrec; exact_mod_cast hrec

/-- Number of ordinary partitions of `n` into at most two parts equals $\lfloor (n+2)/2 \rfloor$.
-/
theorem card_filter_card_parts_le_two (n : ℕ) :
    #{p : n.Partition | p.parts.card ≤ 2} = (n + 2) / 2 := by
  let S := Finset.univ.filter fun p : n.Partition ↦ p.parts.card ≤ 2
  have hpos2 : ∀ p : n.Partition, p.parts.card = 2 → 0 < n := fun p hp ↦ by
    by_contra h0; have h0' : n = 0 := by omega
    subst h0'; simp only [Nat.Partition.partition_zero_parts, Multiset.card_zero] at hp; omega
  have htwo : ∀ p : n.Partition, p.parts.card = 2 →
      p.parts = p.smallestPart ::ₘ {n - p.smallestPart} := fun p hp ↦ by
    obtain ⟨t, ht⟩ := Multiset.exists_cons_of_mem
      (Nat.Partition.smallestPart_mem_parts (hpos2 p hp) p)
    have ht1 : t.card = 1 := by
      have := congrArg Multiset.card ht; rw [Multiset.card_cons] at this; omega
    obtain ⟨x, rfl⟩ := Multiset.card_eq_one.mp ht1
    have hs := congrArg Multiset.sum ht
    simp only [p.parts_sum, Multiset.sum_cons, Multiset.sum_singleton] at hs
    rw [ht]; congr 2; omega
  change S.card = (n + 2) / 2; rw [← Finset.card_range ((n + 2) / 2)]
  refine Finset.card_bij (fun p _ ↦ if p.parts.card ≤ 1 then 0 else p.smallestPart) ?_ ?_ ?_
  · intro p hp; simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hp
    rw [Finset.mem_range]; split_ifs with h1
    · omega
    · have h2 : p.parts.card = 2 := by omega
      have hle := Nat.Partition.smallestPart_le_of_mem (by
        rw [htwo p h2]; exact Multiset.mem_cons_of_mem (Multiset.mem_singleton_self _))
      have hpos := Nat.Partition.smallestPart_pos (hpos2 p h2) p; omega
  · intro p₁ hp₁ p₂ hp₂ heq
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hp₁ hp₂
    have hle1 : ∀ p : n.Partition, p.parts.card ≤ 1 → p = Nat.Partition.indiscrete n :=
      fun p hp ↦ by
        rcases Nat.eq_zero_or_pos n with rfl | hn
        · exact Subsingleton.elim _ _
        · have hc1 : p.parts.card = 1 := by
            by_contra hne
            have hp0 : p.parts = 0 := Multiset.card_eq_zero.mp (by omega)
            have hs := p.parts_sum; rw [hp0, Multiset.sum_zero] at hs; omega
          obtain ⟨x, hx⟩ := Multiset.card_eq_one.mp hc1
          have hs := p.parts_sum; rw [hx, Multiset.sum_singleton] at hs
          ext1; rw [hx, hs, Nat.Partition.indiscrete_parts hn.ne']
    split_ifs at heq with h1 h2 h2
    · exact (hle1 p₁ h1).trans (hle1 p₂ h2).symm
    · exact absurd heq.symm (Nat.Partition.smallestPart_pos (hpos2 p₂ (by omega)) p₂).ne'
    · exact absurd heq (Nat.Partition.smallestPart_pos (hpos2 p₁ (by omega)) p₁).ne'
    · exact Nat.Partition.ext ((htwo p₁ (by omega)).trans (heq ▸ (htwo p₂ (by omega)).symm))
  · intro k hk; rw [Finset.mem_range] at hk
    rcases Nat.eq_zero_or_pos k with rfl | hkpos
    · have h0n : (Nat.Partition.indiscrete n).parts.card ≤ 1 := by
        rcases Nat.eq_zero_or_pos n with rfl | hn
        · simp
        · simp [Nat.Partition.indiscrete_parts hn.ne']
      exact ⟨Nat.Partition.indiscrete n,
        by simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]; omega, by simp [h0n]⟩
    · let p : n.Partition :=
        { parts := k ::ₘ {n - k}
          parts_pos := fun hx ↦ by
            simp only [Multiset.mem_cons, Multiset.mem_singleton] at hx
            rcases hx with rfl | rfl <;> omega
          parts_sum := by simp; omega }
      have hpcard : p.parts.card = 2 := by simp [p]
      have hpsmall : p.smallestPart = k := by
        rw [Nat.Partition.smallestPart_eq_iff hkpos]; refine ⟨by simp [p], fun a ha ↦ ?_⟩
        simp only [p, Multiset.mem_cons, Multiset.mem_singleton] at ha
        rcases ha with rfl | rfl <;> omega
      refine ⟨p, by simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, hpcard]; omega, ?_⟩
      rw [ite_eq_right (by omega : ¬ p.parts.card ≤ 1), hpsmall]

/-- At $\rho = 2$, $\overline{Y}_n(2) = \lfloor (n + 2) / 2 \rfloor$. -/
@[simp, grind =] theorem overlineY_two_left (n : ℕ) : overlineY 2 n = (n + 2) / 2 := by
  rw [overlineY_eq_card_filter_card_parts_le, card_filter_card_parts_le_two]

/-- Characterization of the $\rho = 2$ divisibility constraint: parts of color `1` (`r = 0`) have
arbitrary multiplicity and parts of color `2` (`r = 1`) have even multiplicity. -/
theorem isColoredBAryMult_multDiv_two_iff {b n : ℕ}
    (Λ : Combinatorics.ColoredPartition (bAryColorWeight b 2) n) :
    IsColoredBAryMult b 2 (fun r m ↦ (r.1 + 1) ∣ m) Λ ↔
      ∀ j : ℕ, Even (Λ.parts.count (b ^ j, 1)) := by
  rw [isColoredBAryMult_iff]
  refine ⟨fun h j ↦ even_iff_two_dvd.mpr (h j 1), fun h j r ↦ ?_⟩
  fin_cases r; exacts [one_dvd _, even_iff_two_dvd.mp (h j)]

/-- 2-color $b$-ary recurrence $\overline{C}_b^2(bn + j) = \sum_{k=0}^n \lfloor (bk + j + 2)/2
\rfloor \overline{C}_b^2(n - k)$ for $j < b$. -/
theorem unrestrictedMultDivCount_two_recurrence {b : ℕ} (hb : 2 ≤ b) (n : ℕ) {j : ℕ}
    (hj : j < b) :
    unrestrictedMultDivCount b 2 (b * n + j) =
      ∑ k ∈ Finset.range (n + 1),
        ((b * k + j + 2) / 2) * unrestrictedMultDivCount b 2 (n - k) := by
  simpa [overlineY_two_left] using unrestrictedMultDivCount_recurrence hb 2 n hj

/-- Binary 2-color parity identity $\overline{C}_2^2(2n) = \overline{C}_2^2(2n + 1)$. -/
theorem unrestrictedMultDivCount_two_two_even_eq_odd (n : ℕ) :
    unrestrictedMultDivCount 2 2 (2 * n) = unrestrictedMultDivCount 2 2 (2 * n + 1) := by
  have h0 := unrestrictedMultDivCount_two_recurrence (by omega : 2 ≤ 2) n (j := 0) (by omega)
  have h1 := unrestrictedMultDivCount_two_recurrence (by omega : 2 ≤ 2) n (j := 1) (by omega)
  rw [add_zero] at h0; rw [h0, h1]; exact Finset.sum_congr rfl fun k _ ↦ by congr 1; omega

/-- Binary 2-color recurrence $\overline{C}_2^2(2n + 1) = \sum_{k=0}^n (k + 1)
\overline{C}_2^2(n - k)$. -/
theorem unrestrictedMultDivCount_two_two_recurrence (n : ℕ) :
    unrestrictedMultDivCount 2 2 (2 * n + 1) =
      ∑ k ∈ Finset.range (n + 1), (k + 1) * unrestrictedMultDivCount 2 2 (n - k) := by
  rw [unrestrictedMultDivCount_two_recurrence (by omega : 2 ≤ 2) n (j := 1) (by omega)]
  exact Finset.sum_congr rfl fun k _ ↦ by congr 1; omega

/-- Binary 2-color consecutive difference $\overline{C}_2^2(2n + 1) - \overline{C}_2^2(2n) = 0$.
-/
theorem unrestrictedMultDivCount_two_two_odd_sub_even (n : ℕ) :
    (unrestrictedMultDivCount 2 2 (2 * n + 1) : ℤ) -
        (unrestrictedMultDivCount 2 2 (2 * n) : ℤ) = 0 := by
  rw [unrestrictedMultDivCount_two_two_even_eq_odd, sub_self]

/-- Binary 2-color cumulative difference $\overline{C}_2^2(2n) - \overline{C}_2^2(2n - 1) =
\sum_{k=0}^n \overline{C}_2^2(k)$ for $n \ge 1$. -/
theorem unrestrictedMultDivCount_two_two_even_sub_odd {n : ℕ} (hn : 1 ≤ n) :
    (unrestrictedMultDivCount 2 2 (2 * n) : ℤ) -
        (unrestrictedMultDivCount 2 2 (2 * n - 1) : ℤ) =
      ∑ k ∈ Finset.range (n + 1), (unrestrictedMultDivCount 2 2 k : ℤ) := by
  have h2n : unrestrictedMultDivCount 2 2 (2 * n) =
      ∑ k ∈ Finset.range (n + 1), (k + 1) * unrestrictedMultDivCount 2 2 (n - k) := by
    rw [unrestrictedMultDivCount_two_two_even_eq_odd, unrestrictedMultDivCount_two_two_recurrence]
  have h2nm1 : unrestrictedMultDivCount 2 2 (2 * n - 1) =
      ∑ k ∈ Finset.range n, (k + 1) * unrestrictedMultDivCount 2 2 (n - 1 - k) := by
    rw [show 2 * n - 1 = 2 * (n - 1) + 1 by omega, unrestrictedMultDivCount_two_two_recurrence,
      Nat.sub_add_cancel hn]
  have hsplit : (∑ k ∈ Finset.range (n + 1), (k + 1) * unrestrictedMultDivCount 2 2 (n - k)) =
      unrestrictedMultDivCount 2 2 n +
        ∑ k ∈ Finset.range n, (k + 2) * unrestrictedMultDivCount 2 2 (n - 1 - k) := by
    rw [Finset.sum_range_succ', Nat.sub_zero, zero_add, one_mul, add_comm]
    congr 1; exact Finset.sum_congr rfl fun k _ ↦ by rw [Nat.sub_sub, Nat.add_comm 1 k]
  have hsum_k : (∑ k ∈ Finset.range n, (k + 2) * unrestrictedMultDivCount 2 2 (n - 1 - k)) =
      (∑ k ∈ Finset.range n, (k + 1) * unrestrictedMultDivCount 2 2 (n - 1 - k)) +
        ∑ k ∈ Finset.range n, unrestrictedMultDivCount 2 2 (n - 1 - k) := by
    rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun k _ ↦ by ring
  have hreflect : (∑ k ∈ Finset.range n, unrestrictedMultDivCount 2 2 (n - 1 - k)) +
      unrestrictedMultDivCount 2 2 n =
      ∑ k ∈ Finset.range (n + 1), unrestrictedMultDivCount 2 2 k := by
    rw [Finset.sum_range_succ, Finset.sum_range_reflect (fun k ↦ unrestrictedMultDivCount 2 2 k) n]
  have hnat : unrestrictedMultDivCount 2 2 (2 * n) = unrestrictedMultDivCount 2 2 (2 * n - 1) +
      ∑ k ∈ Finset.range (n + 1), unrestrictedMultDivCount 2 2 k := by
    rw [h2n, hsplit, hsum_k, h2nm1]; omega
  have haddZ := congrArg (Nat.cast (R := ℤ)) hnat
  push_cast at haddZ; linarith

/-- Binary 2-color second-difference recurrence
$\overline{C}_2^2(2n) - 2 \overline{C}_2^2(2n - 2) + \overline{C}_2^2(2n - 4) =
\overline{C}_2^2(n)$ for $n \ge 2$. -/
theorem unrestrictedMultDivCount_two_two_second_diff {n : ℕ} (hn : 2 ≤ n) :
    (unrestrictedMultDivCount 2 2 (2 * n) : ℤ) -
        2 * (unrestrictedMultDivCount 2 2 (2 * n - 2) : ℤ) +
        (unrestrictedMultDivCount 2 2 (2 * n - 4) : ℤ) =
      (unrestrictedMultDivCount 2 2 n : ℤ) := by
  have h1 := unrestrictedMultDivCount_two_two_even_sub_odd (n := n) (by omega)
  have h2 := unrestrictedMultDivCount_two_two_even_sub_odd (n := n - 1) (by omega)
  have hp1 : unrestrictedMultDivCount 2 2 (2 * n - 2) =
      unrestrictedMultDivCount 2 2 (2 * n - 1) := by
    rw [show 2 * n - 2 = 2 * (n - 1) by omega, show 2 * n - 1 = 2 * (n - 1) + 1 by omega,
      unrestrictedMultDivCount_two_two_even_eq_odd]
  have hp2 : unrestrictedMultDivCount 2 2 (2 * (n - 1) - 1) =
      unrestrictedMultDivCount 2 2 (2 * n - 4) := by
    rw [show 2 * (n - 1) - 1 = 2 * (n - 2) + 1 by omega, show 2 * n - 4 = 2 * (n - 2) by omega,
      unrestrictedMultDivCount_two_two_even_eq_odd]
  rw [hp2, show 2 * (n - 1) = 2 * n - 2 by omega, Nat.sub_add_cancel (by omega : 1 ≤ n)] at h2
  rw [Finset.sum_range_succ] at h1; omega

/-- Concrete evaluation of $\overline{C}_2^2(n)$ for $0 \le n \le 10$ (`1, 1, 3, 3, 8, 8, 16, 16,
32, 32, 56`) together with the $n = 5$ recurrence checks. -/
theorem unrestrictedMultDivCount_two_two_values :
    unrestrictedMultDivCount 2 2 0 = 1 ∧ unrestrictedMultDivCount 2 2 1 = 1 ∧
      unrestrictedMultDivCount 2 2 2 = 3 ∧ unrestrictedMultDivCount 2 2 3 = 3 ∧
      unrestrictedMultDivCount 2 2 4 = 8 ∧ unrestrictedMultDivCount 2 2 5 = 8 ∧
      unrestrictedMultDivCount 2 2 6 = 16 ∧ unrestrictedMultDivCount 2 2 7 = 16 ∧
      unrestrictedMultDivCount 2 2 8 = 32 ∧ unrestrictedMultDivCount 2 2 9 = 32 ∧
      unrestrictedMultDivCount 2 2 10 = 56 ∧
      (unrestrictedMultDivCount 2 2 10 : ℤ) - 2 * (unrestrictedMultDivCount 2 2 8 : ℤ) +
        (unrestrictedMultDivCount 2 2 6 : ℤ) = (unrestrictedMultDivCount 2 2 5 : ℤ) ∧
      (unrestrictedMultDivCount 2 2 10 : ℤ) - (unrestrictedMultDivCount 2 2 9 : ℤ) =
        ∑ k ∈ Finset.range 6, (unrestrictedMultDivCount 2 2 k : ℤ) := by
  have c0 : unrestrictedMultDivCount 2 2 0 = 1 := unrestrictedMultDivCount_zero 2 2
  have hodd := unrestrictedMultDivCount_two_two_even_eq_odd
  have hev := fun n hn ↦ unrestrictedMultDivCount_two_two_even_sub_odd (n := n) hn
  have h1 := hodd 0; have h2 := hev 1 (by omega); have h3 := hodd 1
  have h4 := hev 2 (by omega); have h5 := hodd 2; have h6 := hev 3 (by omega)
  have h7 := hodd 3; have h8 := hev 4 (by omega); have h9 := hodd 4
  have h10 := hev 5 (by omega)
  norm_num [Finset.sum_range_succ] at h1 h2 h3 h4 h5 h6 h7 h8 h9 h10
  exact ⟨c0, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
    by omega, by omega, unrestrictedMultDivCount_two_two_second_diff (n := 5) (by omega),
    unrestrictedMultDivCount_two_two_even_sub_odd (n := 5) (by omega)⟩

/-- The finite $q$-Pochhammer expansion coefficients $T(n, k) := [X^k] (X; X)_n \in \mathbb{Z}$. -/
noncomputable def qPochCoeff (n k : ℕ) : ℤ := (QAnalogue.polyQPochhammer ℤ n).coeff k

/-- Definitional unfolding of `qPochCoeff`. -/
theorem qPochCoeff_def (n k : ℕ) : qPochCoeff n k = (QAnalogue.polyQPochhammer ℤ n).coeff k := rfl

/-- Base value $T(0, 0) = 1$. -/
@[simp, grind =] theorem qPochCoeff_zero_zero : qPochCoeff 0 0 = 1 := by simp [qPochCoeff_def]

/-- Vanishing of $T(n, k)$ above degree $n(n + 1)/2$. -/
theorem qPochCoeff_eq_zero_of_lt {n k : ℕ} (hk : n * (n + 1) / 2 < k) : qPochCoeff n k = 0 := by
  rw [qPochCoeff_def]; refine Polynomial.coeff_eq_zero_of_natDegree_lt ?_
  rw [QAnalogue.natDegree_polyQPochhammer, Nat.choose_two_right, Nat.add_sub_cancel, Nat.mul_comm]
  exact hk

/-- Polynomial expansion $(X; X)_n = \sum_{k=0}^{n(n+1)/2} T(n, k) X^k$ over `R`. -/
theorem polyQPochhammer_eq_sum_qPochCoeff {R : Type*} [CommRing R] (n : ℕ) :
    QAnalogue.polyQPochhammer R n =
      ∑ k ∈ Finset.range (n * (n + 1) / 2 + 1),
        Polynomial.C (qPochCoeff n k : R) * Polynomial.X ^ k := by
  have hdeg : (QAnalogue.polyQPochhammer ℤ n).natDegree < n * (n + 1) / 2 + 1 := by
    rw [QAnalogue.natDegree_polyQPochhammer, Nat.choose_two_right, Nat.add_sub_cancel,
      Nat.mul_comm]; omega
  have hz : QAnalogue.polyQPochhammer ℤ n =
      ∑ k ∈ Finset.range (n * (n + 1) / 2 + 1),
        Polynomial.C (qPochCoeff n k) * Polynomial.X ^ k := by
    have h := (QAnalogue.polyQPochhammer ℤ n).as_sum_range' (n * (n + 1) / 2 + 1) hdeg
    simp_rw [← Polynomial.C_mul_X_pow_eq_monomial, ← qPochCoeff_def] at h; exact h
  have hmap := congrArg (Polynomial.map (Int.castRingHom R)) hz
  rw [Polynomial.map_sum, QAnalogue.map_polyQPochhammer] at hmap
  refine hmap.trans (Finset.sum_congr rfl fun k _ ↦ ?_)
  simp [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X]

/-- Series expansion $\prod_{i=1}^n (1 - X^i) = \sum_{k=0}^{n(n+1)/2} T(n, k) X^k$ in $R\llbracket
X \rrbracket$. -/
theorem polyQPochhammer_coe_eq_sum_qPochCoeff {R : Type*} [CommRing R] (n : ℕ) :
    (∏ i ∈ Finset.Icc 1 n, (1 - (PowerSeries.X : R⟦X⟧) ^ i)) =
      ∑ k ∈ Finset.range (n * (n + 1) / 2 + 1),
        PowerSeries.C (qPochCoeff n k : R) * PowerSeries.X ^ k := by
  have hp := congrArg Polynomial.coeToPowerSeries.ringHom
    (QAnalogue.qPochhammer_self_eq_prod_Icc (Polynomial.X : R[X]) n)
  rw [← QAnalogue.polyQPochhammer_def, polyQPochhammer_eq_sum_qPochCoeff (R := R) n] at hp
  simp only [Polynomial.coeToPowerSeries.ringHom_apply, map_sum, map_mul, map_prod, map_sub,
    map_one, map_pow, Polynomial.coe_C, Polynomial.coe_X] at hp
  exact hp.symm

/-- Exact evaluations of the $q$-Pochhammer expansion coefficients $T(n, k)$ for $0 \le n \le 4$
and $0 \le k \le n(n + 1)/2$. -/
theorem qPochCoeff_table_one :
    qPochCoeff 0 0 = 1 ∧ (qPochCoeff 1 0 = 1 ∧ qPochCoeff 1 1 = -1) ∧
      (qPochCoeff 2 0 = 1 ∧ qPochCoeff 2 1 = -1 ∧ qPochCoeff 2 2 = -1 ∧ qPochCoeff 2 3 = 1) ∧
      (qPochCoeff 3 0 = 1 ∧ qPochCoeff 3 1 = -1 ∧ qPochCoeff 3 2 = -1 ∧ qPochCoeff 3 3 = 0 ∧
        qPochCoeff 3 4 = 1 ∧ qPochCoeff 3 5 = 1 ∧ qPochCoeff 3 6 = -1) ∧
      (qPochCoeff 4 0 = 1 ∧ qPochCoeff 4 1 = -1 ∧ qPochCoeff 4 2 = -1 ∧ qPochCoeff 4 3 = 0 ∧
        qPochCoeff 4 4 = 0 ∧ qPochCoeff 4 5 = 2 ∧ qPochCoeff 4 6 = 0 ∧ qPochCoeff 4 7 = 0 ∧
        qPochCoeff 4 8 = -1 ∧ qPochCoeff 4 9 = -1 ∧ qPochCoeff 4 10 = 1) := by
  have h2 : QAnalogue.polyQPochhammer ℤ 2 =
      1 - Polynomial.X - Polynomial.X ^ 2 + Polynomial.X ^ 3 := by
    rw [QAnalogue.polyQPochhammer_def, QAnalogue.qPochhammer_succ_right,
      ← QAnalogue.polyQPochhammer_def, QAnalogue.polyQPochhammer_one]; ring
  have h3 : QAnalogue.polyQPochhammer ℤ 3 = 1 - Polynomial.X - Polynomial.X ^ 2 +
      Polynomial.X ^ 4 + Polynomial.X ^ 5 - Polynomial.X ^ 6 := by
    rw [QAnalogue.polyQPochhammer_def, QAnalogue.qPochhammer_succ_right,
      ← QAnalogue.polyQPochhammer_def, h2]; ring
  have h4 : QAnalogue.polyQPochhammer ℤ 4 = 1 - Polynomial.X - Polynomial.X ^ 2 +
      Polynomial.C 2 * Polynomial.X ^ 5 - Polynomial.X ^ 8 - Polynomial.X ^ 9 +
      Polynomial.X ^ 10 := by
    rw [QAnalogue.polyQPochhammer_def, QAnalogue.qPochhammer_succ_right,
      ← QAnalogue.polyQPochhammer_def, h3, Polynomial.C_ofNat]; ring
  refine ⟨qPochCoeff_zero_zero, ?_, ?_, ?_, ?_⟩
  · simp [qPochCoeff_def, Polynomial.coeff_one]
  · simp [qPochCoeff_def, h2, Polynomial.coeff_one, Polynomial.coeff_X, Polynomial.coeff_X_pow]
  · simp [qPochCoeff_def, h3, Polynomial.coeff_one, Polynomial.coeff_X, Polynomial.coeff_X_pow]
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp [qPochCoeff_def, h4, Polynomial.coeff_one, Polynomial.coeff_X, Polynomial.coeff_X_pow]

/-- Formal $q$-Pochhammer identity $\overline{F}_b^\rho(X) \cdot (X; X)_\rho =
\overline{F}_b^\rho(X^b)$ over any commutative ring `R`. -/
theorem unrestrictedMultDivSeries_mul_polyQPochhammer {b : ℕ} (hb : 2 ≤ b) (ρ : ℕ) {R : Type*}
    [CommRing R] :
    unrestrictedMultDivSeries b hb ρ * (QAnalogue.polyQPochhammer R ρ : R⟦X⟧) =
      PowerSeries.expand b (by omega) (unrestrictedMultDivSeries b hb ρ) := by
  let f : Fin ρ → R⟦X⟧ := fun r ↦
    PowerSeries.expand (r.1 + 1) (Nat.succ_ne_zero r.1) (PowerSeries.mk 1 : R⟦X⟧)
  have hf : ∀ r, PowerSeries.constantCoeff (f r) = 1 := fun _ ↦ by
    simp [f, PowerSeries.constantCoeff_expand]
  have h1 := bAryProductSeries_eq_mul_expand hb hf
  have hP : (QAnalogue.polyQPochhammer R ρ : R⟦X⟧) =
      ∏ r : Fin ρ, (1 - (PowerSeries.X : R⟦X⟧) ^ (r.1 + 1)) := by
    have hq := congrArg Polynomial.coeToPowerSeries.ringHom
      (QAnalogue.qPochhammer_self_eq_prod_range (Polynomial.X : R[X]) ρ)
    rw [← QAnalogue.polyQPochhammer_def] at hq
    simp only [Polynomial.coeToPowerSeries.ringHom_apply, map_prod, map_sub, map_one, map_pow,
      Polynomial.coe_X] at hq
    rw [hq, Fin.prod_univ_eq_prod_range (fun k ↦ 1 - (PowerSeries.X : R⟦X⟧) ^ (k + 1)) ρ]
  have hmul : (∏ r : Fin ρ, f r) * (QAnalogue.polyQPochhammer R ρ : R⟦X⟧) = 1 := by
    rw [hP, ← Finset.prod_mul_distrib]
    exact Finset.prod_eq_one fun r _ ↦
      PowerSeries.expand_mk_one_mul_one_sub_X_pow (r.1 + 1) (Nat.succ_ne_zero r.1)
  conv_lhs => rw [show unrestrictedMultDivSeries b hb ρ =
    (∏ r : Fin ρ, f r) * PowerSeries.expand b (by omega) (unrestrictedMultDivSeries b hb ρ) from
      h1]
  rw [mul_assoc, mul_comm (PowerSeries.expand _ _ _) _, ← mul_assoc, hmul, one_mul]

/-- Coefficient-wise $q$-Pochhammer difference relation equal to $[X^n]
\overline{F}_b^\rho(X^b)$. -/
theorem sum_qPochCoeff_mul_extendZero_unrestrictedMultDivCount {b : ℕ} (hb : 2 ≤ b) (ρ n : ℕ) :
    ∑ j ∈ Finset.range (ρ * (ρ + 1) / 2 + 1),
        qPochCoeff ρ j *
          Int.extendZero (fun m ↦ (unrestrictedMultDivCount b ρ m : ℤ)) ((n : ℤ) - j) =
      PowerSeries.coeff n (PowerSeries.expand b (by omega) (unrestrictedMultDivSeries b hb ρ)) := by
  have hdeg : (QAnalogue.polyQPochhammer ℤ ρ).natDegree ≤ ρ * (ρ + 1) / 2 := by
    rw [QAnalogue.natDegree_polyQPochhammer, Nat.choose_two_right, Nat.add_sub_cancel, Nat.mul_comm]
  have hF := congrArg (PowerSeries.coeff n)
    (unrestrictedMultDivSeries_mul_polyQPochhammer hb ρ (R := ℤ))
  rw [coeff_mul_polynomial_eq_sum_extendZero _ (QAnalogue.polyQPochhammer ℤ ρ) hdeg n] at hF
  refine Eq.trans ?_ hF
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp_rw [coeff_unrestrictedMultDivSeries_eq hb ρ (R := ℤ), qPochCoeff_def]

/-- $q$-Pochhammer congruence identity at multiples of $b$:
$\sum_{j=0}^{\rho(\rho+1)/2} T(\rho, j) \overline{C}_b^\rho(bn - j) = \overline{C}_b^\rho(n)$. -/
theorem unrestrictedMultDivCount_qPoch_mul {b : ℕ} (hb : 2 ≤ b) (ρ n : ℕ) :
    ∑ j ∈ Finset.range (ρ * (ρ + 1) / 2 + 1),
        qPochCoeff ρ j *
          Int.extendZero (fun m ↦ (unrestrictedMultDivCount b ρ m : ℤ)) ((b : ℤ) * n - j) =
      (unrestrictedMultDivCount b ρ n : ℤ) := by
  have h := sum_qPochCoeff_mul_extendZero_unrestrictedMultDivCount hb ρ (b * n)
  rw [PowerSeries.coeff_expand_mul, coeff_unrestrictedMultDivSeries_eq hb ρ] at h; simpa using h

/-- $q$-Pochhammer congruence identity off multiples of $b$:
$\sum_{j=0}^{\rho(\rho+1)/2} T(\rho, j) \overline{C}_b^\rho(bn + r - j) = 0$ for
$1 \le r \le b - 1$. -/
theorem unrestrictedMultDivCount_qPoch_mul_add {b : ℕ} (hb : 2 ≤ b) (ρ n : ℕ) {r : ℕ}
    (hr1 : 1 ≤ r) (hrb : r ≤ b - 1) :
    ∑ j ∈ Finset.range (ρ * (ρ + 1) / 2 + 1), qPochCoeff ρ j *
        Int.extendZero (fun m ↦ (unrestrictedMultDivCount b ρ m : ℤ)) ((b : ℤ) * n + r - j) =
      0 := by
  have h := sum_qPochCoeff_mul_extendZero_unrestrictedMultDivCount hb ρ (b * n + r)
  have hnd : ¬ b ∣ b * n + r := fun hd ↦ by
    have hmod : (b * n + r) % b = 0 := Nat.mod_eq_zero_of_dvd hd
    rw [Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega : r < b)] at hmod; omega
  rw [PowerSeries.coeff_expand_of_not_dvd b (by omega) _ hnd] at h; simpa [add_sub_assoc] using h

/-- Concrete evaluation of $\overline{C}_2^4(n)$ for $0 \le n \le 7$ (`1, 1, 3, 4, 10, 12, 24, 30`).
-/
theorem unrestrictedMultDivCount_two_four_values :
    unrestrictedMultDivCount 2 4 0 = 1 ∧ unrestrictedMultDivCount 2 4 1 = 1 ∧
      unrestrictedMultDivCount 2 4 2 = 3 ∧ unrestrictedMultDivCount 2 4 3 = 4 ∧
      unrestrictedMultDivCount 2 4 4 = 10 ∧ unrestrictedMultDivCount 2 4 5 = 12 ∧
      unrestrictedMultDivCount 2 4 6 = 24 ∧ unrestrictedMultDivCount 2 4 7 = 30 := by
  have ht := qPochCoeff_table_one.2.2.2.2
  have heven := fun n ↦ unrestrictedMultDivCount_qPoch_mul (by omega : 2 ≤ 2) 4 n
  have hodd := fun n ↦
    unrestrictedMultDivCount_qPoch_mul_add (by omega : 2 ≤ 2) 4 n (r := 1) (by omega) (by omega)
  have hsimp : ∀ z : ℤ, (∑ j ∈ Finset.range (4 * (4 + 1) / 2 + 1),
      qPochCoeff 4 j * Int.extendZero (fun m ↦ (unrestrictedMultDivCount 2 4 m : ℤ)) (z - j)) =
      Int.extendZero (fun m ↦ (unrestrictedMultDivCount 2 4 m : ℤ)) z -
      Int.extendZero (fun m ↦ (unrestrictedMultDivCount 2 4 m : ℤ)) (z - 1) -
      Int.extendZero (fun m ↦ (unrestrictedMultDivCount 2 4 m : ℤ)) (z - 2) +
      2 * Int.extendZero (fun m ↦ (unrestrictedMultDivCount 2 4 m : ℤ)) (z - 5) -
      Int.extendZero (fun m ↦ (unrestrictedMultDivCount 2 4 m : ℤ)) (z - 8) -
      Int.extendZero (fun m ↦ (unrestrictedMultDivCount 2 4 m : ℤ)) (z - 9) +
      Int.extendZero (fun m ↦ (unrestrictedMultDivCount 2 4 m : ℤ)) (z - 10) := fun z ↦ by
    rw [show 4 * (4 + 1) / 2 + 1 = 11 by decide]
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, ht.1, ht.2.1,
      ht.2.2.1, ht.2.2.2.1, ht.2.2.2.2.1, ht.2.2.2.2.2.1, ht.2.2.2.2.2.2.1, ht.2.2.2.2.2.2.2.1,
      ht.2.2.2.2.2.2.2.2.1, ht.2.2.2.2.2.2.2.2.2.1, ht.2.2.2.2.2.2.2.2.2.2]
    norm_num; ring
  have c0 : unrestrictedMultDivCount 2 4 0 = 1 := unrestrictedMultDivCount_zero 2 4
  have h1 := hodd 0; have h2 := heven 1; have h3 := hodd 1; have h4 := heven 2
  have h5 := hodd 2; have h6 := heven 3; have h7 := hodd 3
  rw [hsimp] at h1 h2 h3 h4 h5 h6 h7
  simp only [Int.extendZero_def] at h1 h2 h3 h4 h5 h6 h7
  norm_num at h1 h2 h3 h4 h5 h6 h7
  exact ⟨c0, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩

/-- Four-term relation for $\rho = 2$ at multiples of $b$:
$\overline{C}_b^2(bn) - \overline{C}_b^2(bn - 1) - \overline{C}_b^2(bn - 2) +
\overline{C}_b^2(bn - 3) = \overline{C}_b^2(n)$. -/
theorem unrestrictedMultDivCount_two_qPoch_mul {b : ℕ} (hb : 2 ≤ b) (n : ℕ) :
    Int.extendZero (fun m ↦ (unrestrictedMultDivCount b 2 m : ℤ)) (b * n) -
        Int.extendZero (fun m ↦ (unrestrictedMultDivCount b 2 m : ℤ)) ((b : ℤ) * n - 1) -
        Int.extendZero (fun m ↦ (unrestrictedMultDivCount b 2 m : ℤ)) ((b : ℤ) * n - 2) +
        Int.extendZero (fun m ↦ (unrestrictedMultDivCount b 2 m : ℤ)) ((b : ℤ) * n - 3) =
      (unrestrictedMultDivCount b 2 n : ℤ) := by
  have ht := qPochCoeff_table_one.2.2.1
  have h := unrestrictedMultDivCount_qPoch_mul hb 2 n
  rw [show 2 * (2 + 1) / 2 + 1 = 4 by decide] at h
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, ht.1, ht.2.1,
    ht.2.2.1, ht.2.2.2] at h; norm_num at h; linarith

/-- Four-term relation for $\rho = 2$ at $bn - 1$ ($n \ge 1$):
$\overline{C}_b^2(bn - 1) - \overline{C}_b^2(bn - 2) - \overline{C}_b^2(bn - 3) +
\overline{C}_b^2(bn - 4) = 0$. -/
theorem unrestrictedMultDivCount_two_qPoch_mul_sub_one {b : ℕ} (hb : 2 ≤ b) {n : ℕ} (hn : 1 ≤ n) :
    Int.extendZero (fun m ↦ (unrestrictedMultDivCount b 2 m : ℤ)) ((b : ℤ) * n - 1) -
        Int.extendZero (fun m ↦ (unrestrictedMultDivCount b 2 m : ℤ)) ((b : ℤ) * n - 2) -
        Int.extendZero (fun m ↦ (unrestrictedMultDivCount b 2 m : ℤ)) ((b : ℤ) * n - 3) +
        Int.extendZero (fun m ↦ (unrestrictedMultDivCount b 2 m : ℤ)) ((b : ℤ) * n - 4) = 0 := by
  have ht := qPochCoeff_table_one.2.2.1
  have h := unrestrictedMultDivCount_qPoch_mul_add hb 2 (n - 1) (r := b - 1) (by omega) le_rfl
  rw [show 2 * (2 + 1) / 2 + 1 = 4 by decide] at h
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, ht.1, ht.2.1,
    ht.2.2.1, ht.2.2.2] at h
  have hshift : (b : ℤ) * ((n - 1 : ℕ) : ℤ) + ((b - 1 : ℕ) : ℤ) = (b : ℤ) * n - 1 := by
    zify [hn, show 1 ≤ b by omega]; ring
  rw [hshift] at h; simp only [sub_sub] at h; norm_num at h; linarith

/-- Three-term recurrence $\overline{C}_b^2(bn) - 2 \overline{C}_b^2(bn - 2) +
\overline{C}_b^2(bn - 4) = \overline{C}_b^2(n)$ for $b \ge 2$ and $n \ge 1$. -/
theorem unrestrictedMultDivCount_two_three_term_mul {b : ℕ} (hb : 2 ≤ b) {n : ℕ} (hn : 1 ≤ n) :
    Int.extendZero (fun m ↦ (unrestrictedMultDivCount b 2 m : ℤ)) (b * n) -
        2 * Int.extendZero (fun m ↦ (unrestrictedMultDivCount b 2 m : ℤ)) ((b : ℤ) * n - 2) +
        Int.extendZero (fun m ↦ (unrestrictedMultDivCount b 2 m : ℤ)) ((b : ℤ) * n - 4) =
      (unrestrictedMultDivCount b 2 n : ℤ) := by
  have h1 := unrestrictedMultDivCount_two_qPoch_mul hb n
  have h2 := unrestrictedMultDivCount_two_qPoch_mul_sub_one hb hn; linarith

/-- Three-term recurrence $\overline{C}_b^2(bn - 1) - 2 \overline{C}_b^2(bn - 3) +
\overline{C}_b^2(bn - 5) = 0$ for $b \ge 3$ and $n \ge 1$. -/
theorem unrestrictedMultDivCount_two_three_term_mul_sub_one {b : ℕ} (hb : 3 ≤ b) {n : ℕ}
    (hn : 1 ≤ n) :
    Int.extendZero (fun m ↦ (unrestrictedMultDivCount b 2 m : ℤ)) ((b : ℤ) * n - 1) -
        2 * Int.extendZero (fun m ↦ (unrestrictedMultDivCount b 2 m : ℤ)) ((b : ℤ) * n - 3) +
        Int.extendZero (fun m ↦ (unrestrictedMultDivCount b 2 m : ℤ)) ((b : ℤ) * n - 5) = 0 := by
  have ht := qPochCoeff_table_one.2.2.1
  have h1 := unrestrictedMultDivCount_two_qPoch_mul_sub_one (by omega : 2 ≤ b) hn
  have h2 := unrestrictedMultDivCount_qPoch_mul_add (by omega : 2 ≤ b) 2 (n - 1)
    (r := b - 2) (by omega) (by omega)
  rw [show 2 * (2 + 1) / 2 + 1 = 4 by decide] at h2
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, ht.1, ht.2.1,
    ht.2.2.1, ht.2.2.2] at h2
  have hshift : (b : ℤ) * ((n - 1 : ℕ) : ℤ) + ((b - 2 : ℕ) : ℤ) = (b : ℤ) * n - 2 := by
    zify [hn, show 2 ≤ b by omega]; ring
  rw [hshift] at h2; simp only [sub_sub] at h2; norm_num at h2; linarith

/-- Concrete evaluation of $\overline{C}_3^2(n)$ for $0 \le n \le 11$ (`1, 1, 2, 3, 4, 5, 8, 9,
12, 16, 19, 23`), $n = 3$ and $n = 4$ recurrence checks, and $n = 7 \mapsto 9$. -/
theorem unrestrictedMultDivCount_three_two_values :
    unrestrictedMultDivCount 3 2 0 = 1 ∧ unrestrictedMultDivCount 3 2 1 = 1 ∧
      unrestrictedMultDivCount 3 2 2 = 2 ∧ unrestrictedMultDivCount 3 2 3 = 3 ∧
      unrestrictedMultDivCount 3 2 4 = 4 ∧ unrestrictedMultDivCount 3 2 5 = 5 ∧
      unrestrictedMultDivCount 3 2 6 = 8 ∧ unrestrictedMultDivCount 3 2 7 = 9 ∧
      unrestrictedMultDivCount 3 2 8 = 12 ∧ unrestrictedMultDivCount 3 2 9 = 16 ∧
      unrestrictedMultDivCount 3 2 10 = 19 ∧ unrestrictedMultDivCount 3 2 11 = 23 ∧
      (unrestrictedMultDivCount 3 2 9 : ℤ) - 2 * (unrestrictedMultDivCount 3 2 7 : ℤ) +
        (unrestrictedMultDivCount 3 2 5 : ℤ) = (unrestrictedMultDivCount 3 2 3 : ℤ) ∧
      (unrestrictedMultDivCount 3 2 11 : ℤ) - 2 * (unrestrictedMultDivCount 3 2 9 : ℤ) +
        (unrestrictedMultDivCount 3 2 7 : ℤ) = 0 := by
  have ht := qPochCoeff_table_one.2.2.1
  have hmul := fun n ↦ unrestrictedMultDivCount_two_qPoch_mul (by omega : 2 ≤ 3) n
  have hmod : ∀ n r : ℕ, 1 ≤ r → r ≤ 2 →
      Int.extendZero (fun m ↦ (unrestrictedMultDivCount 3 2 m : ℤ)) ((3 : ℤ) * n + r) -
        Int.extendZero (fun m ↦ (unrestrictedMultDivCount 3 2 m : ℤ)) ((3 : ℤ) * n + r - 1) -
        Int.extendZero (fun m ↦ (unrestrictedMultDivCount 3 2 m : ℤ)) ((3 : ℤ) * n + r - 2) +
        Int.extendZero (fun m ↦ (unrestrictedMultDivCount 3 2 m : ℤ)) ((3 : ℤ) * n + r - 3) =
      0 := fun n r hr1 hrb ↦ by
    have h := unrestrictedMultDivCount_qPoch_mul_add (by omega : 2 ≤ 3) 2 n (r := r) hr1 hrb
    rw [show 2 * (2 + 1) / 2 + 1 = 4 by decide] at h
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, ht.1, ht.2.1,
      ht.2.2.1, ht.2.2.2] at h; norm_num at h; linarith
  have c0 : unrestrictedMultDivCount 3 2 0 = 1 := unrestrictedMultDivCount_zero 3 2
  have h1 := hmod 0 1 (by omega) (by omega); have h2 := hmod 0 2 (by omega) (by omega)
  have h3 := hmul 1; have h4 := hmod 1 1 (by omega) (by omega)
  have h5 := hmod 1 2 (by omega) (by omega); have h6 := hmul 2
  have h7 := hmod 2 1 (by omega) (by omega); have h8 := hmod 2 2 (by omega) (by omega)
  have h9 := hmul 3; have h10 := hmod 3 1 (by omega) (by omega)
  have h11 := hmod 3 2 (by omega) (by omega)
  have hcheck3 := unrestrictedMultDivCount_two_three_term_mul (by omega : 2 ≤ 3) (n := 3) (by omega)
  have hcheck4 := unrestrictedMultDivCount_two_three_term_mul_sub_one (by omega : 3 ≤ 3)
    (n := 4) (by omega)
  simp only [Int.extendZero_def] at h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 hcheck3 hcheck4
  norm_num at h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 hcheck3 hcheck4
  exact ⟨c0, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
    by omega, by omega, by omega, hcheck3, hcheck4⟩

end Papers.arxiv_2609_03248
