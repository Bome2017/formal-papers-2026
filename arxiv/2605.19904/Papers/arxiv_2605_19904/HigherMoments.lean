module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jia Huang, "Moments for generalizations of
   a coin flip game", arXiv:2605.19904, https://arxiv.org/abs/2605.19904. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_19904.DieExpectation

/-!
# Higher Moments of Stopping Times via the Euler Operator

This module formalizes Subsection 4.2 (`\subsection{Higher Moments}`) and Equation (1) of
*Moments for generalizations of a coin flip game* by Jia Huang (`arXiv:2605.19904`,
`CoinMoment.tex`, lines 81–89 and 626–738):

* **Euler operator $\Omega := x \frac{d}{dx}$ and Faà di Bruno adaptation**:
  the iterated operator `CoinMoment.iteratedOmega`, its congruence and basic algebraic laws, the
  set-partition insertion bijection `CoinMoment.finpartitionInsertEquiv` implementing the
  recurrence on partitions of $\{1, \dots, k+1\}$, the composite formula
  `CoinMoment.iteratedOmega_comp`, and the exponential-substitution bridge
  `CoinMoment.iteratedDeriv_comp_exp_zero`.
* **Higher-moment theorem (`\label{thm:moment}` and Eq. (1))**: evaluation of
  `CoinMoment.iteratedOmega` on `CoinMoment.dieDenominator`, the reciprocal derivatives
  `CoinMoment.iteratedDeriv_inv_one` and `CoinMoment.iteratedOmega_inv_comp`, and the closed-form
  moment formula for `CoinMoment.wordWaitTime S` over `Finpartition (Finset.Icc 1 n)`.
* **Explicit small-moment examples ($n = 1, \dots, 4$)**: evaluation of the `Finpartition` sums for
  $k = 1, 2, 3, 4$, the explicit expansions of $\Omega^n(u^{-1})$ for $n = 2, 3, 4$, and the closed
  formulas for $E(Y^2), E(Y^3), E(Y^4)$.
* **Reversal invariance, variance, and coin-flip corollaries**: reversal invariance of $E(Y^n)$ for
  all $n \in \mathbb{N}$, the variance formula $\mathrm{Var}(Y)$, the biased coin-flip moment
  formulas for $S = \mathrm{H}^k$ and $S = \mathrm{H}^k \mathrm{T}^\ell$, and concrete
  consistency checks on fair-coin patterns.

## Main declarations

* `CoinMoment.iteratedOmega`, `CoinMoment.iteratedOmega_def`, `CoinMoment.iteratedOmega_zero`,
  `CoinMoment.iteratedOmega_succ`, `CoinMoment.iteratedOmega_one`, `CoinMoment.iteratedOmega_congr`.
* `CoinMoment.finpartitionInsertSingleton`, `CoinMoment.finpartitionInsertIntoPart`,
  `CoinMoment.finpartitionInsertEquiv`, `CoinMoment.sum_finpartition_insert`.
* `CoinMoment.iteratedOmega_comp`, `CoinMoment.iteratedDeriv_comp_exp`,
  `CoinMoment.iteratedDeriv_comp_exp_zero`.
* `CoinMoment.iteratedOmega_dieDenominator_one`, `CoinMoment.iteratedDeriv_inv_one`,
  `CoinMoment.iteratedOmega_inv_comp`.
* `CoinMoment.integral_pow_wordWaitTime_eq_sum_finpartition`,
  `CoinMoment.moment_wordWaitTime_eq_sum_finpartition`,
  `CoinMoment.integral_pow_wordWaitTime_dieMeasure_eq`,
  `CoinMoment.moment_wordWaitTime_dieMeasure_eq`.
* `CoinMoment.sum_finpartition_Icc_one` through `CoinMoment.sum_finpartition_Icc_four`,
  `CoinMoment.iteratedOmega_inv_comp_two` through `CoinMoment.iteratedOmega_inv_comp_four`,
  `CoinMoment.integral_pow_one_wordWaitTime_eq`, `CoinMoment.integral_sq_wordWaitTime_eq`,
  `CoinMoment.integral_cube_wordWaitTime_eq`, `CoinMoment.integral_pow_four_wordWaitTime_eq`.
* `CoinMoment.integral_pow_wordWaitTime_reverse`,
  `CoinMoment.integral_pow_wordWaitTime_dieMeasure_reverse`, `CoinMoment.variance_wordWaitTime_eq`,
  `CoinMoment.variance_wordWaitTime_dieMeasure_eq`.
* `CoinMoment.integral_pow_wordWaitTime_coinMeasure_replicate_true`,
  `CoinMoment.integral_pow_wordWaitTime_coinMeasure_replicate_true_append_replicate_false`.
* `CoinMoment.integral_sq_wordWaitTime_fairCoin_heads`,
  `CoinMoment.variance_wordWaitTime_fairCoin_ht`, `CoinMoment.moments_wordWaitTime_fairCoin_ht`.

## Source correspondence

* `CoinMoment.tex`:
  * Lines 638–656: `CoinMoment.iteratedOmega`,
    `CoinMoment.finpartitionInsertEquiv`, `CoinMoment.sum_finpartition_insert`,
    `CoinMoment.iteratedOmega_comp`, `CoinMoment.iteratedDeriv_comp_exp_zero`.
  * Lines 81–84 and 658–681:
    `CoinMoment.iteratedOmega_inv_comp`, `CoinMoment.iteratedOmega_dieDenominator_one`,
    `CoinMoment.iteratedDeriv_inv_one`, `CoinMoment.integral_pow_wordWaitTime_eq_sum_finpartition`,
    `CoinMoment.moment_wordWaitTime_eq_sum_finpartition`,
    `CoinMoment.integral_pow_wordWaitTime_dieMeasure_eq`,
    `CoinMoment.moment_wordWaitTime_dieMeasure_eq`.
  * Lines 683–703 (Example, $n = 1, \dots, 4$): `CoinMoment.sum_finpartition_Icc_one` through
    `CoinMoment.sum_finpartition_Icc_four`, `CoinMoment.iteratedOmega_inv_comp_two` through
    `CoinMoment.iteratedOmega_inv_comp_four`, `CoinMoment.integral_pow_one_wordWaitTime_eq`,
    `CoinMoment.integral_sq_wordWaitTime_eq`, `CoinMoment.integral_cube_wordWaitTime_eq`,
    `CoinMoment.integral_pow_four_wordWaitTime_eq`.
  * Lines 710–712 (Reversal invariance): `CoinMoment.integral_pow_wordWaitTime_reverse`,
    `CoinMoment.integral_pow_wordWaitTime_dieMeasure_reverse`.
  * Lines 714–721 (Variance formula): `CoinMoment.variance_wordWaitTime_eq`,
    `CoinMoment.variance_wordWaitTime_dieMeasure_eq`.
  * Lines 727–737 (Coin-flip corollary):
    `CoinMoment.integral_pow_wordWaitTime_coinMeasure_replicate_true`,
    `CoinMoment.integral_pow_wordWaitTime_coinMeasure_replicate_true_append_replicate_false`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped Topology

namespace CoinMoment

section EulerOperatorAndFaaDiBruno

/-- The `n`-th iterate of the Euler differential operator `\Omega := x \frac{d}{dx}` applied to
`g : ℝ → ℝ` at `x : ℝ`. -/
noncomputable def iteratedOmega : ℕ → (ℝ → ℝ) → ℝ → ℝ
  | 0, g, x => g x
  | n + 1, g, x => x * deriv (iteratedOmega n g) x

/-- Definitional pattern-matching expansion of `CoinMoment.iteratedOmega`. -/
theorem iteratedOmega_def (n : ℕ) (g : ℝ → ℝ) (x : ℝ) :
    iteratedOmega n g x =
      match n with
      | 0 => g x
      | m + 1 => x * deriv (iteratedOmega m g) x := by
  cases n <;> rfl

/-- Zero-th iterate of the Euler operator: `\Omega^0 g x = g x`. -/
@[simp] theorem iteratedOmega_zero (g : ℝ → ℝ) (x : ℝ) :
    iteratedOmega 0 g x = g x := rfl

/-- Step recurrence of the Euler operator: `\Omega^{n+1} g x = x * deriv (\Omega^n g) x`. -/
theorem iteratedOmega_succ (n : ℕ) (g : ℝ → ℝ) (x : ℝ) :
    iteratedOmega (n + 1) g x = x * deriv (iteratedOmega n g) x := rfl

/-- First iterate of the Euler operator: `\Omega^1 g x = x * deriv g x`. -/
theorem iteratedOmega_one (g : ℝ → ℝ) (x : ℝ) :
    iteratedOmega 1 g x = x * deriv g x := rfl

private lemma iteratedOmega_eventuallyEq {n : ℕ} {g₁ g₂ : ℝ → ℝ} {x : ℝ}
    (h : g₁ =ᶠ[𝓝 x] g₂) :
    iteratedOmega n g₁ =ᶠ[𝓝 x] iteratedOmega n g₂ := by
  induction n with
  | zero => exact h
  | succ n ih =>
    obtain ⟨u, hu, hu_open, hxu⟩ := eventually_nhds_iff.mp ih
    filter_upwards [hu_open.mem_nhds hxu] with y hy
    rw [iteratedOmega_succ, iteratedOmega_succ]
    congr 1
    exact Filter.EventuallyEq.deriv_eq (eventually_nhds_iff.mpr ⟨u, hu, hu_open, hy⟩)

/-- Local congruence for `iteratedOmega`: if `g₁ =ᶠ[𝓝 x] g₂`, then
`iteratedOmega n g₁ x = iteratedOmega n g₂ x`. -/
theorem iteratedOmega_congr {n : ℕ} {g₁ g₂ : ℝ → ℝ} {x : ℝ} (h : g₁ =ᶠ[𝓝 x] g₂) :
    iteratedOmega n g₁ x = iteratedOmega n g₂ x :=
  (iteratedOmega_eventuallyEq h).eq_of_nhds

private lemma contDiffAt_iteratedDeriv {n m r : ℕ} {f : ℝ → ℝ} {z : ℝ}
    (hf : ContDiffAt ℝ n f z) (hmr : m + r ≤ n) :
    ContDiffAt ℝ r (iteratedDeriv m f) z := by
  induction m generalizing r with
  | zero =>
    simpa only [iteratedDeriv_zero] using
      hf.of_le (by exact_mod_cast (Nat.le_add_left r 0).trans hmr)
  | succ m ih =>
    rw [iteratedDeriv_succ]
    exact (ih (r := r + 1) (by omega)).derivWithin (by norm_cast)

private lemma contDiffAt_iteratedOmega {n m r : ℕ} {g : ℝ → ℝ} {x : ℝ}
    (hg : ContDiffAt ℝ n g x) (hmr : m + r ≤ n) :
    ContDiffAt ℝ r (iteratedOmega m g) x := by
  induction m generalizing r with
  | zero =>
    rw [show iteratedOmega 0 g = g from funext fun _ ↦ rfl]
    exact hg.of_le (by exact_mod_cast (Nat.le_add_left r 0).trans hmr)
  | succ m ih =>
    rw [show iteratedOmega (m + 1) g = fun y ↦ y * deriv (iteratedOmega m g) y from
      funext fun _ ↦ rfl]
    exact contDiffAt_id.mul ((ih (r := r + 1) (by omega)).derivWithin (by norm_cast))

private lemma contDiffAt_zpow (k : ℤ) {n : ℕ} {x : ℝ} (hx : x ≠ 0) :
    ContDiffAt ℝ n (fun y : ℝ ↦ y ^ k) x := by
  cases k with
  | ofNat m =>
    have hpow : ContDiffAt ℝ n (fun y : ℝ ↦ y ^ m) x := by fun_prop
    simpa only [Int.ofNat_eq_natCast, zpow_natCast] using hpow
  | negSucc m =>
    have hpow : ContDiffAt ℝ n (fun y : ℝ ↦ y ^ (m + 1)) x := by fun_prop
    simp only [zpow_negSucc]
    exact hpow.fun_inv (pow_ne_zero _ hx)

private lemma iteratedOmega_const {n : ℕ} (hn : 1 ≤ n) (c x : ℝ) :
    iteratedOmega n (fun _ ↦ c) x = 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  clear hn
  induction m generalizing x with
  | zero => simp [iteratedOmega_one]
  | succ m ih =>
    rw [iteratedOmega_succ, show iteratedOmega (m + 1) (fun _ ↦ c) = fun _ ↦ 0 from funext ih]
    simp

private lemma iteratedOmega_const_mul (n : ℕ) (c : ℝ) (g : ℝ → ℝ) (x : ℝ) :
    iteratedOmega n (fun y ↦ c * g y) x = c * iteratedOmega n g x := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    rw [iteratedOmega_succ, iteratedOmega_succ,
      show iteratedOmega n (fun y ↦ c * g y) = fun y ↦ c * iteratedOmega n g y from funext ih,
      deriv_const_mul_field]
    ring

private lemma iteratedOmega_add {n : ℕ} {g₁ g₂ : ℝ → ℝ} {x : ℝ}
    (h₁ : ContDiffAt ℝ n g₁ x) (h₂ : ContDiffAt ℝ n g₂ x) :
    iteratedOmega n (fun y ↦ g₁ y + g₂ y) x = iteratedOmega n g₁ x + iteratedOmega n g₂ x := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    have h₁_ev : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ n g₁ y :=
      (h₁.of_le (by exact_mod_cast Nat.le_succ n)).eventually (by simp)
    have h₂_ev : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ n g₂ y :=
      (h₂.of_le (by exact_mod_cast Nat.le_succ n)).eventually (by simp)
    have heq : iteratedOmega n (fun y ↦ g₁ y + g₂ y) =ᶠ[𝓝 x]
        fun y ↦ iteratedOmega n g₁ y + iteratedOmega n g₂ y := by
      filter_upwards [h₁_ev, h₂_ev] with y hy₁ hy₂; exact ih hy₁ hy₂
    have hd₁ := (contDiffAt_iteratedOmega h₁ (le_refl (n + 1))).differentiableAt one_ne_zero
    have hd₂ := (contDiffAt_iteratedOmega h₂ (le_refl (n + 1))).differentiableAt one_ne_zero
    rw [iteratedOmega_succ, heq.deriv_eq, deriv_fun_add hd₁ hd₂, iteratedOmega_succ,
      iteratedOmega_succ]
    ring

private lemma iteratedOmega_sub {n : ℕ} {g₁ g₂ : ℝ → ℝ} {x : ℝ}
    (h₁ : ContDiffAt ℝ n g₁ x) (h₂ : ContDiffAt ℝ n g₂ x) :
    iteratedOmega n (fun y ↦ g₁ y - g₂ y) x = iteratedOmega n g₁ x - iteratedOmega n g₂ x := by
  rw [show (fun y ↦ g₁ y - g₂ y) = fun y ↦ g₁ y + (-1 : ℝ) * g₂ y by ext y; ring]
  rw [iteratedOmega_add h₁ (contDiffAt_const.mul h₂), iteratedOmega_const_mul]; ring

private lemma iteratedOmega_finset_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ)
    {n : ℕ} {x : ℝ} (hf : ∀ r ∈ s, ContDiffAt ℝ n (f r) x) :
    iteratedOmega n (fun y ↦ ∑ r ∈ s, f r y) x = ∑ r ∈ s, iteratedOmega n (f r) x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · exact iteratedOmega_const hn 0 x
  | @insert a s has ih =>
    simp only [Finset.sum_insert has]
    have ha := hf a (Finset.mem_insert_self a s)
    have hs : ∀ r ∈ s, ContDiffAt ℝ n (f r) x := fun r hr ↦ hf r (Finset.mem_insert_of_mem hr)
    rw [iteratedOmega_add ha (ContDiffAt.sum hs), ih hs]

private lemma iteratedOmega_zpow (n : ℕ) (k : ℤ) {x : ℝ} (hx : x ≠ 0) :
    iteratedOmega n (fun y : ℝ ↦ y ^ k) x = (k : ℝ) ^ n * x ^ k := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    have heq : iteratedOmega n (fun y : ℝ ↦ y ^ k) =ᶠ[𝓝 x] fun y ↦ (k : ℝ) ^ n * y ^ k := by
      filter_upwards [continuousAt_id.eventually_ne hx] with y hy; exact ih hy
    rw [iteratedOmega_succ, heq.deriv_eq, deriv_const_mul_field, deriv_zpow]
    have hmul : x * x ^ (k - 1) = x ^ k := by
      rw [mul_comm, zpow_sub_one₀ hx, mul_assoc, inv_mul_cancel₀ hx, mul_one]
    rw [show x * ((k : ℝ) ^ n * ((k : ℝ) * x ^ (k - 1))) =
      (k : ℝ) ^ (n + 1) * (x * x ^ (k - 1)) by rw [pow_succ]; ring, hmul]

/-- Adjoining a singleton block `{a}` to a `Finpartition` of `s` when `a ∉ s` produces a
`Finpartition` of `insert a s`. -/
def finpartitionInsertSingleton {ι : Type*} [DecidableEq ι] {s : Finset ι} {a : ι}
    (Q : Finpartition s) (ha : a ∉ s) : Finpartition (insert a s) :=
  Q.extend (Finset.singleton_ne_empty a) (Finset.disjoint_singleton_right.mpr ha)
    (by ext x; simp [Finset.mem_insert])

@[simp] theorem parts_finpartitionInsertSingleton {ι : Type*} [DecidableEq ι] {s : Finset ι}
    {a : ι} (Q : Finpartition s) (ha : a ∉ s) :
    (finpartitionInsertSingleton Q ha).parts = insert {a} Q.parts :=
  Q.extend_parts _ _ _

/-- Adjoining `{a}` as a new block increases the part count by `1`. -/
theorem card_parts_finpartitionInsertSingleton {ι : Type*} [DecidableEq ι] {s : Finset ι}
    {a : ι} (Q : Finpartition s) (ha : a ∉ s) :
    (finpartitionInsertSingleton Q ha).parts.card = Q.parts.card + 1 := by
  rw [parts_finpartitionInsertSingleton, Finset.card_insert_of_notMem]
  intro hmem; exact ha (Q.le hmem (Finset.mem_singleton_self a))

/-- Inserting `a` into an existing block `A` of a `Finpartition` of `s` when `a ∉ s` produces a
`Finpartition` of `insert a s`. -/
def finpartitionInsertIntoPart {ι : Type*} [DecidableEq ι] {s : Finset ι} {a : ι}
    (Q : Finpartition s) (ha : a ∉ s) (A : Q.parts) : Finpartition (insert a s) where
  parts := insert (insert a A.1) (Q.parts.erase A.1)
  supIndep := by
    rw [Finset.supIndep_iff_pairwiseDisjoint]
    intro B₁ hB₁ B₂ hB₂ hne
    rw [Finset.mem_coe, Finset.mem_insert] at hB₁ hB₂
    rcases hB₁ with rfl | hB₁ <;> rcases hB₂ with rfl | hB₂
    · exact absurd rfl hne
    · rw [Finset.mem_erase] at hB₂
      exact Finset.disjoint_insert_left.mpr
        ⟨fun haB₂ ↦ ha (Q.le hB₂.2 haB₂), Q.disjoint A.2 hB₂.2 hB₂.1.symm⟩
    · rw [Finset.mem_erase] at hB₁
      exact Finset.disjoint_insert_right.mpr
        ⟨fun haB₁ ↦ ha (Q.le hB₁.2 haB₁), Q.disjoint hB₁.2 A.2 hB₁.1⟩
    · rw [Finset.mem_erase] at hB₁ hB₂; exact Q.disjoint hB₁.2 hB₂.2 hne
  sup_parts := by
    rw [Finset.sup_insert, id_eq, Finset.insert_eq, sup_assoc]
    have hsup : A.1 ⊔ (Q.parts.erase A.1).sup id = s := by
      have h := congrArg (Finset.sup · id) (Finset.insert_erase A.2)
      rwa [Finset.sup_insert, id_eq, Q.sup_parts] at h
    rw [hsup]; ext x; simp [Finset.mem_insert]
  bot_notMem := by
    rw [Finset.mem_insert, Finset.bot_eq_empty, not_or]
    exact ⟨(Finset.insert_ne_empty a A.1).symm, fun h ↦ Q.bot_notMem (Finset.mem_of_mem_erase h)⟩

@[simp] theorem parts_finpartitionInsertIntoPart {ι : Type*} [DecidableEq ι] {s : Finset ι}
    {a : ι} (Q : Finpartition s) (ha : a ∉ s) (A : Q.parts) :
    (finpartitionInsertIntoPart Q ha A).parts = insert (insert a A.1) (Q.parts.erase A.1) := rfl

/-- Inserting `a` into an existing block leaves the part count unchanged. -/
theorem card_parts_finpartitionInsertIntoPart {ι : Type*} [DecidableEq ι] {s : Finset ι}
    {a : ι} (Q : Finpartition s) (ha : a ∉ s) (A : Q.parts) :
    (finpartitionInsertIntoPart Q ha A).parts.card = Q.parts.card := by
  rw [parts_finpartitionInsertIntoPart, Finset.card_insert_of_notMem, Finset.card_erase_add_one A.2]
  intro hmem; exact ha (Q.le (Finset.mem_of_mem_erase hmem) (Finset.mem_insert_self a A.1))

private lemma sigma_opt_ext {ι : Type*} [DecidableEq ι] {s : Finset ι}
    {Q₁ Q₂ : Finpartition s} {o₁ : Option Q₁.parts} {o₂ : Option Q₂.parts}
    (hQ : Q₁ = Q₂) (ho : Option.map Subtype.val o₁ = Option.map Subtype.val o₂) :
    (⟨Q₁, o₁⟩ : Σ Q : Finpartition s, Option Q.parts) = ⟨Q₂, o₂⟩ := by
  subst hQ; rcases o₁ with _ | ⟨A₁, h₁⟩ <;> rcases o₂ with _ | ⟨A₂, h₂⟩ <;> simp_all

private lemma mem_copy_avoid_singleton {ι : Type*} [DecidableEq ι] {s : Finset ι} {a : ι}
    (ha : a ∉ s) (P : Finpartition (insert a s)) (B : Finset ι) :
    B ∈ ((P.avoid {a}).copy (by
        rw [Finset.sdiff_singleton_eq_erase, Finset.erase_insert ha])).parts ↔
      ∃ D ∈ P.parts, D ≠ {a} ∧ D.erase a = B := by
  simp only [Finpartition.copy_parts, Finpartition.mem_avoid, Finset.subset_singleton_iff,
    Finset.sdiff_singleton_eq_erase]
  refine ⟨fun ⟨D, hD, hnot, hDB⟩ ↦ ⟨D, hD, fun h1 ↦ hnot (Or.inr h1), hDB⟩,
    fun ⟨D, hD, hne, hDB⟩ ↦ ⟨D, hD, ?_, hDB⟩⟩
  rintro (h0 | h1)
  · exact P.ne_empty hD h0
  · exact hne h1

/-- Explicit equivalence `(Σ Q : Finpartition s, Option Q.parts) ≃ Finpartition (insert a s)`
for `a ∉ s`, sending `(Q, none)` to adjoining `{a}` as a new block and `(Q, some A)` to
inserting `a` into the existing block `A`. -/
def finpartitionInsertEquiv {ι : Type*} [DecidableEq ι] {s : Finset ι} {a : ι} (ha : a ∉ s) :
    (Σ Q : Finpartition s, Option Q.parts) ≃ Finpartition (insert a s) where
  toFun
  | ⟨Q, none⟩ => finpartitionInsertSingleton Q ha
  | ⟨Q, some A⟩ => finpartitionInsertIntoPart Q ha A
  invFun P :=
    let Q : Finpartition s := (P.avoid {a}).copy (by
      rw [Finset.sdiff_singleton_eq_erase, Finset.erase_insert ha])
    if hsing : P.part a = {a} then ⟨Q, none⟩
    else ⟨Q, some ⟨(P.part a).erase a, by
      exact (mem_copy_avoid_singleton ha P _).mpr
        ⟨P.part a, P.part_mem.mpr (Finset.mem_insert_self a s), hsing, rfl⟩⟩⟩
  left_inv
  | ⟨Q, none⟩ => by
    dsimp only
    let P := finpartitionInsertSingleton Q ha
    have hpart : P.part a = {a} := P.part_eq_of_mem
      (by simp [P, parts_finpartitionInsertSingleton]) (Finset.mem_singleton_self a)
    split_ifs with hsing
    · refine sigma_opt_ext ?_ rfl
      ext C; rw [mem_copy_avoid_singleton ha, parts_finpartitionInsertSingleton]
      simp only [Finset.mem_insert]
      refine ⟨?_, fun hC ↦ ⟨C, Or.inr hC, fun h ↦ ha (Q.le hC (h ▸ Finset.mem_singleton_self a)),
        Finset.erase_eq_of_notMem fun h ↦ ha (Q.le hC h)⟩⟩
      rintro ⟨D, rfl | hD, hne, rfl⟩
      · exact absurd rfl hne
      · rwa [Finset.erase_eq_of_notMem (fun h ↦ ha (Q.le hD h))]
    · exact absurd hpart hsing
  | ⟨Q, some ⟨A, hA⟩⟩ => by
    dsimp only
    let P := finpartitionInsertIntoPart Q ha ⟨A, hA⟩
    have haA : a ∉ A := fun h ↦ ha (Q.le hA h)
    have hpart : P.part a = insert a A :=
      P.part_eq_of_mem (by simp [P]) (Finset.mem_insert_self a A)
    have hnot_sing : P.part a ≠ {a} := by
      rw [hpart]; obtain ⟨b, hb⟩ := Q.nonempty_of_mem_parts hA; intro heq
      have hba : b ∈ ({a} : Finset ι) := heq ▸ Finset.mem_insert_of_mem hb
      rw [Finset.mem_singleton] at hba; exact haA (hba ▸ hb)
    split_ifs with hsing
    · exact absurd hsing hnot_sing
    · refine sigma_opt_ext ?_ ?_
      · ext C; rw [mem_copy_avoid_singleton ha, parts_finpartitionInsertIntoPart]
        simp only [Finset.mem_insert, Finset.mem_erase]
        constructor
        · rintro ⟨D, rfl | ⟨_, hDQ⟩, _, rfl⟩
          · rwa [Finset.erase_insert haA]
          · rwa [Finset.erase_eq_of_notMem (fun h ↦ ha (Q.le hDQ h))]
        · intro hC; by_cases hCA : C = A
          · subst hCA
            exact ⟨insert a C, Or.inl rfl, fun h ↦ hnot_sing (hpart.trans h),
              Finset.erase_insert haA⟩
          · exact ⟨C, Or.inr ⟨hCA, hC⟩, fun h ↦ ha (Q.le hC (h ▸ Finset.mem_singleton_self a)),
              Finset.erase_eq_of_notMem fun h ↦ ha (Q.le hC h)⟩
      · simp only [Option.map_some]
        rw [show (finpartitionInsertIntoPart Q ha ⟨A, hA⟩).part a = insert a A from hpart,
          Finset.erase_insert haA]
  right_inv P := by
    dsimp only
    have hmem := P.part_mem.mpr (Finset.mem_insert_self a s)
    have ha_mem := P.mem_part (Finset.mem_insert_self a s)
    split_ifs with hsing
    · ext B; rw [parts_finpartitionInsertSingleton, Finset.mem_insert, mem_copy_avoid_singleton ha]
      constructor
      · rintro (rfl | ⟨D, hD, hne, rfl⟩)
        · exact hsing ▸ hmem
        · rwa [Finset.erase_eq_of_notMem
            (fun h ↦ hne ((P.eq_of_mem_parts hD hmem h ha_mem).trans hsing))]
      · intro hB; by_cases hBa : B = {a}
        · exact Or.inl hBa
        · exact Or.inr ⟨B, hB, hBa, Finset.erase_eq_of_notMem
            (fun h ↦ hBa ((P.eq_of_mem_parts hB hmem h ha_mem).trans hsing))⟩
    · ext B
      rw [parts_finpartitionInsertIntoPart, Finset.mem_insert, Finset.mem_erase,
        Finset.insert_erase ha_mem, mem_copy_avoid_singleton ha]
      constructor
      · rintro (rfl | ⟨hne_er, D, hD, _, rfl⟩)
        · exact hmem
        · have hne_D : D ≠ P.part a := fun heq ↦ hne_er (congrArg (Finset.erase · a) heq)
          rwa [Finset.erase_eq_of_notMem (fun h ↦ hne_D (P.eq_of_mem_parts hD hmem h ha_mem))]
      · intro hB; by_cases hBpart : B = P.part a
        · exact Or.inl hBpart
        · have haB : a ∉ B := fun h ↦ hBpart (P.eq_of_mem_parts hB hmem h ha_mem)
          refine Or.inr ⟨fun heq ↦ ?_, B, hB, fun h ↦ haB (h ▸ Finset.mem_singleton_self a),
            Finset.erase_eq_of_notMem haB⟩
          obtain ⟨x, hx⟩ := P.nonempty_of_mem_parts hB
          exact Finset.disjoint_left.mp (P.disjoint hB hmem hBpart) hx
            (Finset.mem_of_mem_erase (heq ▸ hx))

/-- Splitting a sum over `Finpartition (insert a s)` (`a ∉ s`) into adjoining `{a}` as a new block
and inserting `a` into each existing block of `Q : Finpartition s`. -/
theorem sum_finpartition_insert {ι M : Type*} [DecidableEq ι] [AddCommMonoid M]
    {s : Finset ι} {a : ι} (ha : a ∉ s) (F : Finpartition (insert a s) → M) :
    ∑ π : Finpartition (insert a s), F π =
      ∑ Q : Finpartition s,
        (F (finpartitionInsertSingleton Q ha) +
          ∑ A ∈ Q.parts.attach, F (finpartitionInsertIntoPart Q ha A)) := by
  rw [← (finpartitionInsertEquiv ha).sum_comp, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun Q _ ↦ ?_
  rw [Fintype.sum_option, Finset.univ_eq_attach]
  dsimp only [finpartitionInsertEquiv]
  rfl

private lemma Icc_one_succ (k : ℕ) : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
  ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega

private lemma succ_notMem_Icc_one (k : ℕ) : k + 1 ∉ Finset.Icc 1 k := by simp

private lemma card_part_pos_of_mem {ι : Type*} [DecidableEq ι] {s : Finset ι}
    (π : Finpartition s) {B : Finset ι} (hB : B ∈ π.parts) : 1 ≤ B.card :=
  Finset.card_pos.mpr (π.nonempty_of_mem_parts hB)

private lemma deriv_finpartition_term {k : ℕ} {f g : ℝ → ℝ} {x : ℝ}
    (hf : ContDiffAt ℝ (k + 2) f (g x)) (hg : ContDiffAt ℝ (k + 2) g x)
    (π : Finpartition (Finset.Icc 1 (k + 1))) :
    DifferentiableAt ℝ (fun y ↦ iteratedDeriv π.parts.card f (g y) *
        ∏ B ∈ π.parts, iteratedOmega B.card g y) x ∧
      x * deriv (fun y ↦ iteratedDeriv π.parts.card f (g y) *
          ∏ B ∈ π.parts, iteratedOmega B.card g y) x =
        iteratedDeriv (π.parts.card + 1) f (g x) * iteratedOmega 1 g x *
          ∏ B ∈ π.parts, iteratedOmega B.card g x +
        ∑ A ∈ π.parts.attach,
          iteratedDeriv π.parts.card f (g x) *
            (iteratedOmega (A.1.card + 1) g x *
              ∏ B ∈ π.parts.erase A.1, iteratedOmega B.card g x) := by
  have hcard_pi : π.parts.card + 1 ≤ k + 2 := by
    have := π.card_parts_le_card; rw [Nat.card_Icc] at this; omega
  have hfd : DifferentiableAt ℝ (iteratedDeriv π.parts.card f) (g x) :=
    (contDiffAt_iteratedDeriv hf hcard_pi).differentiableAt one_ne_zero
  have hgd : DifferentiableAt ℝ g x :=
    (hg.of_le (by norm_cast; omega)).differentiableAt one_ne_zero
  have hf_comp : DifferentiableAt ℝ (fun y ↦ iteratedDeriv π.parts.card f (g y)) x := hfd.comp x hgd
  have hB_diff : ∀ B ∈ π.parts, DifferentiableAt ℝ (iteratedOmega B.card g) x := by
    intro B hB
    have hB_le : B.card + 1 ≤ k + 2 := by
      have := Finset.card_le_card (π.le hB); rw [Nat.card_Icc] at this; omega
    exact (contDiffAt_iteratedOmega hg hB_le).differentiableAt one_ne_zero
  have hprod_diff : DifferentiableAt ℝ (fun y ↦ ∏ B ∈ π.parts, iteratedOmega B.card g y) x :=
    DifferentiableAt.fun_finsetProd hB_diff
  refine ⟨hf_comp.mul hprod_diff, ?_⟩
  rw [deriv_fun_mul hf_comp hprod_diff]
  have hcomp_deriv : deriv (fun y ↦ iteratedDeriv π.parts.card f (g y)) x =
      iteratedDeriv (π.parts.card + 1) f (g x) * deriv g x := by
    rw [iteratedDeriv_succ]; exact (hfd.hasDerivAt.comp x hgd.hasDerivAt).deriv
  have hprod_deriv : deriv (fun y ↦ ∏ B ∈ π.parts, iteratedOmega B.card g y) x =
      ∑ A ∈ π.parts, (∏ B ∈ π.parts.erase A, iteratedOmega B.card g x) *
        deriv (iteratedOmega A.card g) x := by
    simpa [smul_eq_mul] using deriv_fun_finsetProd hB_diff
  rw [hcomp_deriv, hprod_deriv, mul_add, Finset.mul_sum, iteratedOmega_one,
    ← Finset.sum_attach π.parts]
  congr 1
  · ring
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun A _ ↦ ?_
    rw [iteratedOmega_succ]; ring

/-- **Lemma `\label{lem:Omega}`**: Repeated application of `\Omega := x \frac{d}{dx}` to a
composite function `f ∘ g` for `n ≥ 1`. -/
theorem iteratedOmega_comp {n : ℕ} (hn : 1 ≤ n) {f g : ℝ → ℝ} {x : ℝ}
    (hf : ContDiffAt ℝ n f (g x)) (hg : ContDiffAt ℝ n g x) :
    iteratedOmega n (fun y ↦ f (g y)) x =
      ∑ π : Finpartition (Finset.Icc 1 n),
        iteratedDeriv π.parts.card f (g x) * ∏ B ∈ π.parts, iteratedOmega B.card g x := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  clear hn
  induction k generalizing x with
  | zero =>
    have hdiff_f := hf.differentiableAt one_ne_zero
    have hdiff_g := hg.differentiableAt one_ne_zero
    have hcomp : deriv (fun y ↦ f (g y)) x = deriv f (g x) * deriv g x :=
      (hdiff_f.hasDerivAt.comp x hdiff_g.hasDerivAt).deriv
    rw [iteratedOmega_one, hcomp]
    have hIcc_ne : Finset.Icc 1 (0 + 1) ≠ (⊥ : Finset ℕ) := by rw [Finset.bot_eq_empty]; decide
    let P₀ : Finpartition (Finset.Icc 1 (0 + 1)) := Finpartition.indiscrete hIcc_ne
    have huniq : ∀ π : Finpartition (Finset.Icc 1 (0 + 1)), π = P₀ := by
      intro π; ext B; simp only [P₀, Finpartition.indiscrete_parts, Finset.mem_singleton]
      have hsub_one : ∀ C ∈ π.parts, C = Finset.Icc 1 (0 + 1) := fun C hC ↦ by
        have hsub : C ⊆ {1} := fun y hy ↦ by
          have := π.le hC hy; simp only [Finset.mem_Icc] at this
          exact Finset.mem_singleton.mpr (by omega)
        rcases Finset.subset_singleton_iff.mp hsub with h0 | h1
        · exact absurd h0 (π.ne_empty hC)
        · rw [h1]; ext y; simp
      refine ⟨fun hB ↦ hsub_one B hB, ?_⟩
      rintro rfl
      obtain ⟨B', hB', _⟩ := π.exists_mem (by simp : 1 ∈ Finset.Icc 1 (0 + 1))
      exact (hsub_one B' hB') ▸ hB'
    rw [Finset.sum_eq_single P₀ (fun π _ hne ↦ absurd (huniq π) hne) (by simp)]
    simp [P₀, iteratedOmega_one]; ring
  | succ k ih =>
    have hg_ev : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ (k + 1 : ℕ) g y :=
      (hg.of_le (by exact_mod_cast Nat.le_succ (k + 1))).eventually (by simp)
    have hf_ev_gx : ∀ᶠ z in 𝓝 (g x), ContDiffAt ℝ (k + 1 : ℕ) f z :=
      (hf.of_le (by exact_mod_cast Nat.le_succ (k + 1))).eventually (by simp)
    have hf_ev : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ (k + 1 : ℕ) f (g y) :=
      hg.continuousAt.eventually hf_ev_gx
    have heq : iteratedOmega (k + 1) (fun y ↦ f (g y)) =ᶠ[𝓝 x]
        fun y ↦ ∑ π : Finpartition (Finset.Icc 1 (k + 1)),
          iteratedDeriv π.parts.card f (g y) * ∏ B ∈ π.parts, iteratedOmega B.card g y := by
      filter_upwards [hf_ev, hg_ev] with y hyf hyg; exact ih hyf hyg
    rw [iteratedOmega_succ, heq.deriv_eq,
      deriv_fun_sum (fun π _ ↦ (deriv_finpartition_term hf hg π).1), Finset.mul_sum]
    simp_rw [fun π ↦ (deriv_finpartition_term hf hg π).2]
    have hnot := succ_notMem_Icc_one (k + 1)
    rw [show Finset.Icc 1 (k + 1 + 1) = insert (k + 1 + 1) (Finset.Icc 1 (k + 1)) from
      Icc_one_succ (k + 1), sum_finpartition_insert hnot]
    refine Finset.sum_congr rfl fun Q _ ↦ ?_
    congr 1
    · have hnot_mem : {k + 1 + 1} ∉ Q.parts := fun hmem ↦
        hnot (Q.le hmem (Finset.mem_singleton_self _))
      rw [card_parts_finpartitionInsertSingleton, parts_finpartitionInsertSingleton,
        Finset.prod_insert hnot_mem, Finset.card_singleton]
      ring
    · refine Finset.sum_congr rfl fun A _ ↦ ?_
      have hk_not_A : k + 1 + 1 ∉ A.1 := fun hmem ↦ hnot (Q.le A.2 hmem)
      have hnot_er : insert (k + 1 + 1) A.1 ∉ Q.parts.erase A.1 := fun hmem ↦
        hnot (Q.le (Finset.mem_of_mem_erase hmem) (Finset.mem_insert_self _ _))
      rw [card_parts_finpartitionInsertIntoPart, parts_finpartitionInsertIntoPart,
        Finset.prod_insert hnot_er, Finset.card_insert_of_notMem hk_not_A]

/-- Exponential substitution: for `h` of class `C^n` at `Real.exp t`,
`iteratedDeriv n (fun s ↦ h (Real.exp s)) t = iteratedOmega n h (Real.exp t)`. -/
theorem iteratedDeriv_comp_exp {n : ℕ} {h : ℝ → ℝ} {t : ℝ}
    (hh : ContDiffAt ℝ n h (Real.exp t)) :
    iteratedDeriv n (fun s ↦ h (Real.exp s)) t = iteratedOmega n h (Real.exp t) := by
  induction n generalizing t with
  | zero => simp
  | succ n ih =>
    have hh_ev : ∀ᶠ z in 𝓝 (Real.exp t), ContDiffAt ℝ n h z :=
      (hh.of_le (by exact_mod_cast Nat.le_succ n)).eventually (by simp)
    have ht_ev : ∀ᶠ s in 𝓝 t, ContDiffAt ℝ n h (Real.exp s) :=
      Real.continuous_exp.continuousAt.eventually hh_ev
    have heq : iteratedDeriv n (fun s ↦ h (Real.exp s)) =ᶠ[𝓝 t]
        fun s ↦ iteratedOmega n h (Real.exp s) := by
      filter_upwards [ht_ev] with s hs; exact ih hs
    rw [iteratedDeriv_succ, heq.deriv_eq, iteratedOmega_succ]
    have hdiff_om : DifferentiableAt ℝ (iteratedOmega n h) (Real.exp t) :=
      (contDiffAt_iteratedOmega hh (le_refl (n + 1))).differentiableAt one_ne_zero
    have hcomp : deriv (fun s ↦ iteratedOmega n h (Real.exp s)) t =
        deriv (iteratedOmega n h) (Real.exp t) * Real.exp t :=
      (hdiff_om.hasDerivAt.comp t (Real.hasDerivAt_exp t)).deriv
    rw [hcomp, mul_comm]

/-- Specialization of `iteratedDeriv_comp_exp` at `t = 0`:
`iteratedDeriv n (fun t ↦ h (Real.exp t)) 0 = iteratedOmega n h 1`. -/
theorem iteratedDeriv_comp_exp_zero {n : ℕ} {h : ℝ → ℝ} (hh : ContDiffAt ℝ n h 1) :
    iteratedDeriv n (fun t ↦ h (Real.exp t)) 0 = iteratedOmega n h 1 := by
  simpa only [Real.exp_zero] using iteratedDeriv_comp_exp (t := 0) (by simpa using hh)

end EulerOperatorAndFaaDiBruno

section HigherMomentTheorem

private lemma dieDenominator_eventuallyEq_zpow {α : Type*} [MeasurableSpace α] (μ₀ : Measure α)
    (S : List α) :
    dieDenominator μ₀ S =ᶠ[𝓝 (1 : ℝ)]
      fun y : ℝ ↦ 1 + ∑ R ∈ wordOverlaps S,
        (wordProb μ₀ R)⁻¹ * (y ^ (-(R.length : ℤ)) - y ^ (1 - (R.length : ℤ))) := by
  filter_upwards [Ioi_mem_nhds zero_lt_one] with y hy
  have hy0 : y ≠ 0 := ne_of_gt hy
  rw [dieDenominator_def]; congr 1
  refine Finset.sum_congr rfl fun R _ ↦ ?_
  have h1 : y ^ (-(R.length : ℤ)) = (y ^ R.length)⁻¹ := by rw [zpow_neg, zpow_natCast]
  have h2 : y ^ (1 - (R.length : ℤ)) = y * (y ^ R.length)⁻¹ := by
    rw [sub_eq_add_neg, zpow_add₀ hy0, zpow_one, h1]
  rw [h1, h2]; ring

private lemma contDiffAt_dieDenominator_one {α : Type*} [MeasurableSpace α] (μ₀ : Measure α)
    (S : List α) (n : ℕ) : ContDiffAt ℝ n (dieDenominator μ₀ S) 1 := by
  refine ContDiffAt.congr_of_eventuallyEq ?_ (dieDenominator_eventuallyEq_zpow μ₀ S)
  refine contDiffAt_const.add (ContDiffAt.sum fun R _ ↦ contDiffAt_const.mul ?_)
  exact (contDiffAt_zpow _ one_ne_zero).sub (contDiffAt_zpow _ one_ne_zero)

/-- Iterated Euler operator applied to the PGF denominator `dieDenominator μ₀ S` at `x = 1`. -/
theorem iteratedOmega_dieDenominator_one {α : Type*} [MeasurableSpace α] (μ₀ : Measure α)
    {S : List α} (hS : 0 < wordProb μ₀ S) {i : ℕ} (hi : 1 ≤ i) :
    iteratedOmega i (dieDenominator μ₀ S) 1 =
      -∑ R ∈ wordOverlaps S,
        ((1 - (R.length : ℝ)) ^ i - (-(R.length : ℝ)) ^ i) / wordProb μ₀ R := by
  rw [iteratedOmega_congr (dieDenominator_eventuallyEq_zpow μ₀ S)]
  have hterm_cd : ∀ R ∈ wordOverlaps S,
      ContDiffAt ℝ i (fun y : ℝ ↦
        (wordProb μ₀ R)⁻¹ * (y ^ (-(R.length : ℤ)) - y ^ (1 - (R.length : ℤ)))) 1 :=
    fun R _ ↦ contDiffAt_const.mul ((contDiffAt_zpow _ one_ne_zero).sub
      (contDiffAt_zpow _ one_ne_zero))
  have hsum_cd := ContDiffAt.sum hterm_cd
  rw [iteratedOmega_add contDiffAt_const hsum_cd, iteratedOmega_const hi 1 1, zero_add,
    iteratedOmega_finset_sum _ _ hterm_cd, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun R hR ↦ ?_
  have hR_pos := wordProb_prefix_pos_of_pos (mem_wordOverlaps_iff.mp hR).2.1 hS
  rw [iteratedOmega_const_mul, iteratedOmega_sub (contDiffAt_zpow _ one_ne_zero)
    (contDiffAt_zpow _ one_ne_zero), iteratedOmega_zpow i _ one_ne_zero,
    iteratedOmega_zpow i _ one_ne_zero]
  simp only [one_zpow, mul_one, Int.cast_neg, Int.cast_natCast, Int.cast_sub, Int.cast_one]
  field_simp [hR_pos.ne']
  ring

private lemma iteratedDeriv_inv (m : ℕ) (y : ℝ) :
    iteratedDeriv m (fun z : ℝ ↦ z⁻¹) y =
      (-1 : ℝ) ^ m * (m.factorial : ℝ) * y ^ (-1 - (m : ℤ)) := by
  have heq : (fun z : ℝ ↦ z⁻¹) = fun z : ℝ ↦ z ^ (-1 : ℤ) := by ext z; rw [zpow_neg_one]
  rw [heq, iteratedDeriv_eq_iterate, iter_deriv_zpow]
  have hprod : (∏ i ∈ Finset.range m, ((-1 : ℝ) - (i : ℝ))) =
      (-1 : ℝ) ^ m * (m.factorial : ℝ) := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.prod_range_succ, ih, Nat.factorial_succ, Nat.cast_mul, pow_succ]
      push_cast; ring
  simp only [Int.cast_neg, Int.cast_one]
  rw [hprod]

/-- Value of the `m`-th derivative of `y ↦ y⁻¹` at `y = 1`: `(-1)^m * m!`. -/
theorem iteratedDeriv_inv_one (m : ℕ) :
    iteratedDeriv m (fun y : ℝ ↦ y⁻¹) 1 = (-1 : ℝ) ^ m * (m.factorial : ℝ) := by
  simpa using iteratedDeriv_inv m 1

/-- Explicit `\Omega^n (g⁻¹)` formula via `Finpartition (Finset.Icc 1 n)` when `g x ≠ 0`. -/
theorem iteratedOmega_inv_comp {n : ℕ} (hn : 1 ≤ n) {g : ℝ → ℝ} {x : ℝ}
    (hg : ContDiffAt ℝ n g x) (hgx : g x ≠ 0) :
    iteratedOmega n (fun y ↦ (g y)⁻¹) x =
      ∑ π : Finpartition (Finset.Icc 1 n),
        (-1 : ℝ) ^ π.parts.card * (π.parts.card.factorial : ℝ) *
          (g x) ^ (-1 - (π.parts.card : ℤ)) *
          ∏ B ∈ π.parts, iteratedOmega B.card g x := by
  rw [iteratedOmega_comp hn (contDiffAt_inv ℝ hgx) hg]
  refine Finset.sum_congr rfl fun π _ ↦ ?_
  rw [iteratedDeriv_inv π.parts.card (g x)]

/-- **Theorem `\label{thm:moment}`**: for any finite discrete probability space `(α, μ₀)`,
word `S` with `0 < wordProb μ₀ S`, and `n ≥ 1`,
`E(Y^n) = ∑ π : Finpartition (Finset.Icc 1 n), |π|! * ∏ B ∈ π, ∑ R ∈ wordOverlaps S,
  ((1 - |R|)^|B| - (-|R|)^|B|) / P(R)`. -/
theorem integral_pow_wordWaitTime_eq_sum_finpartition {α : Type*} [Finite α]
    [MeasurableSpace α] [MeasurableSingletonClass α] (μ₀ : Measure α)
    [IsProbabilityMeasure μ₀] {S : List α} (hS : 0 < wordProb μ₀ S)
    {n : ℕ} (hn : 1 ≤ n) :
    ∫ ω, (wordWaitTime S ω : ℝ) ^ n ∂(iidMeasure μ₀) =
      ∑ π : Finpartition (Finset.Icc 1 n),
        (π.parts.card.factorial : ℝ) *
          ∏ B ∈ π.parts, ∑ R ∈ wordOverlaps S,
            ((1 - (R.length : ℝ)) ^ B.card - (-(R.length : ℝ)) ^ B.card) / wordProb μ₀ R := by
  have hzero := zero_mem_interior_integrableExpSet_wordWaitTime μ₀ hS
  have hmgf := ProbabilityTheory.iteratedDeriv_mgf_zero hzero n
  have hmgf_eq : ProbabilityTheory.mgf (fun ω ↦ (wordWaitTime S ω : ℝ)) (iidMeasure μ₀) =
      fun t ↦ TauCeti.Probability.pgf (wordWaitTime S) (iidMeasure μ₀) (Real.exp t) := by
    ext t; exact (TauCeti.Probability.pgf_exp (wordWaitTime S) (iidMeasure μ₀) t).symm
  rw [hmgf_eq] at hmgf
  obtain ⟨R₀, hR₀, heq⟩ := exists_gt_one_pgf_wordWaitTime_eq_diePgfRat μ₀ hS
  have hexp_mem : ∀ᶠ t : ℝ in 𝓝 0, Real.exp t ∈ Set.Ioo 0 R₀ :=
    Real.continuous_exp.continuousAt.eventually
      (isOpen_Ioo.mem_nhds (by rw [Real.exp_zero]; exact ⟨zero_lt_one, hR₀⟩))
  have hpgf_ev : (fun t ↦ TauCeti.Probability.pgf (wordWaitTime S) (iidMeasure μ₀) (Real.exp t))
      =ᶠ[𝓝 0] fun t ↦ diePgfRat μ₀ S (Real.exp t) := by
    filter_upwards [hexp_mem] with t ht; exact (heq (Real.exp t) ht).2
  have hdie_cd := contDiffAt_dieDenominator_one μ₀ S n
  have hrat_cd : ContDiffAt ℝ n (diePgfRat μ₀ S) 1 := by
    rw [show diePgfRat μ₀ S = fun y ↦ (dieDenominator μ₀ S y)⁻¹ from
      funext (diePgfRat_def μ₀ S)]
    exact hdie_cd.fun_inv (by simp)
  have hid : ∫ ω, (wordWaitTime S ω : ℝ) ^ n ∂(iidMeasure μ₀) =
      iteratedOmega n (diePgfRat μ₀ S) 1 := by
    change (iidMeasure μ₀)[(fun ω ↦ (wordWaitTime S ω : ℝ)) ^ n] = _
    rw [← hmgf, hpgf_ev.iteratedDeriv_eq n, iteratedDeriv_comp_exp_zero hrat_cd]
  rw [hid, show diePgfRat μ₀ S = fun y ↦ (dieDenominator μ₀ S y)⁻¹ from
    funext (diePgfRat_def μ₀ S), iteratedOmega_inv_comp hn hdie_cd (by simp), dieDenominator_one]
  refine Finset.sum_congr rfl fun π _ ↦ ?_
  have hprod : ∏ B ∈ π.parts, iteratedOmega B.card (dieDenominator μ₀ S) 1 =
      (-1 : ℝ) ^ π.parts.card * ∏ B ∈ π.parts, ∑ R ∈ wordOverlaps S,
        ((1 - (R.length : ℝ)) ^ B.card - (-(R.length : ℝ)) ^ B.card) / wordProb μ₀ R := by
    rw [← Finset.prod_neg]
    refine Finset.prod_congr rfl fun B hB ↦ ?_
    exact iteratedOmega_dieDenominator_one μ₀ hS (card_part_pos_of_mem π hB)
  rw [one_zpow, mul_one, hprod]
  have hsign : (-1 : ℝ) ^ π.parts.card * (-1 : ℝ) ^ π.parts.card = 1 := by
    rw [← mul_pow]; norm_num
  linear_combination (π.parts.card.factorial : ℝ) *
    (∏ B ∈ π.parts, ∑ R ∈ wordOverlaps S,
      ((1 - (R.length : ℝ)) ^ B.card - (-(R.length : ℝ)) ^ B.card) / wordProb μ₀ R) * hsign

/-- **Theorem `\label{thm:moment}`** (`ProbabilityTheory.moment` form). -/
theorem moment_wordWaitTime_eq_sum_finpartition {α : Type*} [Finite α]
    [MeasurableSpace α] [MeasurableSingletonClass α] (μ₀ : Measure α)
    [IsProbabilityMeasure μ₀] {S : List α} (hS : 0 < wordProb μ₀ S)
    {n : ℕ} (hn : 1 ≤ n) :
    ProbabilityTheory.moment (fun ω ↦ (wordWaitTime S ω : ℝ)) n (iidMeasure μ₀) =
      ∑ π : Finpartition (Finset.Icc 1 n),
        (π.parts.card.factorial : ℝ) *
          ∏ B ∈ π.parts, ∑ R ∈ wordOverlaps S,
            ((1 - (R.length : ℝ)) ^ B.card - (-(R.length : ℝ)) ^ B.card) / wordProb μ₀ R := by
  rw [ProbabilityTheory.moment_def]
  exact integral_pow_wordWaitTime_eq_sum_finpartition μ₀ hS hn

/-- **Theorem `\label{thm:moment}`** (`dieMeasure` expectation form). -/
theorem integral_pow_wordWaitTime_dieMeasure_eq {m : ℕ} (p : Fin m → ℝ) (hp0 : ∀ i, 0 ≤ p i)
    (hp1 : ∑ i, p i = 1) {S : List (Fin m)} (hS : ∀ a ∈ S, 0 < p a)
    {n : ℕ} (hn : 1 ≤ n) :
    ∫ ω, (wordWaitTime S ω : ℝ) ^ n ∂(iidMeasure (dieMeasure p hp0 hp1)) =
      ∑ π : Finpartition (Finset.Icc 1 n),
        (π.parts.card.factorial : ℝ) *
          ∏ B ∈ π.parts, ∑ R ∈ wordOverlaps S,
            ((1 - (R.length : ℝ)) ^ B.card - (-(R.length : ℝ)) ^ B.card) /
              wordProb (dieMeasure p hp0 hp1) R :=
  integral_pow_wordWaitTime_eq_sum_finpartition (dieMeasure p hp0 hp1)
    ((wordProb_pos_iff _ S).mpr fun a ha ↦ by simp [hS a ha]) hn

/-- **Theorem `\label{thm:moment}`** (`dieMeasure` `ProbabilityTheory.moment` form). -/
theorem moment_wordWaitTime_dieMeasure_eq {m : ℕ} (p : Fin m → ℝ) (hp0 : ∀ i, 0 ≤ p i)
    (hp1 : ∑ i, p i = 1) {S : List (Fin m)} (hS : ∀ a ∈ S, 0 < p a)
    {n : ℕ} (hn : 1 ≤ n) :
    ProbabilityTheory.moment (fun ω ↦ (wordWaitTime S ω : ℝ)) n
        (iidMeasure (dieMeasure p hp0 hp1)) =
      ∑ π : Finpartition (Finset.Icc 1 n),
        (π.parts.card.factorial : ℝ) *
          ∏ B ∈ π.parts, ∑ R ∈ wordOverlaps S,
            ((1 - (R.length : ℝ)) ^ B.card - (-(R.length : ℝ)) ^ B.card) /
              wordProb (dieMeasure p hp0 hp1) R :=
  moment_wordWaitTime_eq_sum_finpartition (dieMeasure p hp0 hp1)
    ((wordProb_pos_iff _ S).mpr fun a ha ↦ by simp [hS a ha]) hn

end HigherMomentTheorem

section SmallMomentExamples

private def bellTypes : ℕ → List (List ℕ)
  | 0 => [[]]
  | n + 1 =>
    (bellTypes n).flatMap fun L ↦
      (1 :: L) :: (List.finRange L.length).map fun i ↦ L.set i.1 (L[i.1] + 1)

private lemma sum_finRange_set_succ (L : List ℕ) (w : Multiset ℕ → ℝ) :
    ∑ i : Fin L.length, w (Multiset.ofList (L.set i.1 (L[i.1] + 1))) =
      ((Multiset.ofList L).map fun x ↦ w ((x + 1) ::ₘ (Multiset.ofList L).erase x)).sum := by
  induction L generalizing w with
  | nil => simp
  | @cons a xs ih =>
    change ∑ i : Fin (xs.length + 1),
      w (Multiset.ofList ((a :: xs).set i.1 ((a :: xs)[i.1] + 1))) = _
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, List.getElem_cons_zero, List.set_cons_zero,
      Fin.val_succ, List.getElem_cons_succ, List.set_cons_succ]
    have hcons : Multiset.ofList (a :: xs) = a ::ₘ Multiset.ofList xs := rfl
    rw [hcons, Multiset.map_cons, Multiset.sum_cons, Multiset.erase_cons_head]
    congr 1
    change ∑ i : Fin xs.length, w (a ::ₘ Multiset.ofList (xs.set i.1 (xs[i.1] + 1))) = _
    rw [ih (fun M ↦ w (a ::ₘ M))]
    refine congrArg Multiset.sum (Multiset.map_congr rfl fun x hx ↦ ?_)
    congr 1
    by_cases hax : a = x
    · subst hax; rw [Multiset.erase_cons_head, Multiset.cons_swap, Multiset.cons_erase hx]
    · rw [Multiset.cons_swap, Multiset.erase_cons_tail _ hax]

private lemma list_sum_map_flatMap {α β : Type*} (L : List α) (f : α → List β) (g : β → ℝ) :
    ((L.flatMap f).map g).sum = (L.map fun a ↦ ((f a).map g).sum).sum := by
  induction L with
  | nil => simp
  | cons a xs ih => simp [List.flatMap_cons, List.map_append, List.sum_append, ih]

private lemma list_sum_map_finRange {n : ℕ} (f : Fin n → ℝ) :
    ((List.finRange n).map f).sum = ∑ i : Fin n, f i := by
  induction n with
  | zero => simp
  | succ n ih => simp [List.finRange_succ, Fin.sum_univ_succ, Function.comp_def, ih]

private lemma sum_finpartition_eq_bellTypes (n : ℕ) (w : Multiset ℕ → ℝ) :
    ∑ π : Finpartition (Finset.Icc 1 n), w (π.parts.val.map Finset.card) =
      ((bellTypes n).map fun L ↦ w (Multiset.ofList L)).sum := by
  induction n generalizing w with
  | zero =>
    let P₀ : Finpartition (Finset.Icc 1 0) :=
      (Finpartition.empty (Finset ℕ)).copy (by ext y; simp)
    have huniq : ∀ π : Finpartition (Finset.Icc 1 0), π = P₀ := fun π ↦ by
      ext B; simp only [P₀, Finpartition.copy_parts, Finpartition.empty_parts, Finset.notMem_empty,
        iff_false]
      intro hB; have hsub := π.le hB
      rw [show Finset.Icc 1 0 = (∅ : Finset ℕ) by simp, Finset.subset_empty] at hsub
      exact π.ne_empty hB hsub
    rw [Finset.sum_eq_single P₀ (fun π _ hne ↦ absurd (huniq π) hne)
      (fun h ↦ absurd (Finset.mem_univ P₀) h)]
    simp [P₀, bellTypes]
  | succ n ih =>
    rw [Icc_one_succ, sum_finpartition_insert (succ_notMem_Icc_one n)]
    have hstep : ∀ Q : Finpartition (Finset.Icc 1 n),
        w ((finpartitionInsertSingleton Q (succ_notMem_Icc_one n)).parts.val.map Finset.card) +
            ∑ A ∈ Q.parts.attach,
              w ((finpartitionInsertIntoPart Q (succ_notMem_Icc_one n) A).parts.val.map
                Finset.card) =
          w (1 ::ₘ (Q.parts.val.map Finset.card)) +
            ((Q.parts.val.map Finset.card).map fun x ↦
              w ((x + 1) ::ₘ (Q.parts.val.map Finset.card).erase x)).sum := fun Q ↦ by
      have h1 : (finpartitionInsertSingleton Q (succ_notMem_Icc_one n)).parts.val.map Finset.card =
          1 ::ₘ (Q.parts.val.map Finset.card) := by
        have hnot : ({n + 1} : Finset ℕ) ∉ Q.parts := fun hm ↦
          succ_notMem_Icc_one n (Q.le hm (Finset.mem_singleton_self _))
        rw [parts_finpartitionInsertSingleton, Finset.insert_val_of_notMem hnot,
          Multiset.map_cons, Finset.card_singleton]
      have hsub : ∀ A : Q.parts,
          (finpartitionInsertIntoPart Q (succ_notMem_Icc_one n) A).parts.val.map Finset.card =
            (A.1.card + 1) ::ₘ (Q.parts.val.map Finset.card).erase A.1.card := fun A ↦ by
        have hnA : n + 1 ∉ A.1 := fun hm ↦ succ_notMem_Icc_one n (Q.le A.2 hm)
        have hnot_er : insert (n + 1) A.1 ∉ Q.parts.erase A.1 := fun hm ↦
          succ_notMem_Icc_one n (Q.le (Finset.mem_of_mem_erase hm) (Finset.mem_insert_self _ _))
        rw [parts_finpartitionInsertIntoPart, Finset.insert_val_of_notMem hnot_er,
          Multiset.map_cons, Finset.card_insert_of_notMem hnA, Finset.erase_val]
        congr 1
        have hcons : A.1 ::ₘ (Q.parts.val.erase A.1) = Q.parts.val :=
          Multiset.cons_erase (Finset.mem_def.mp A.2)
        conv_rhs => rw [← hcons, Multiset.map_cons, Multiset.erase_cons_head]
      rw [h1]; congr 1; simp_rw [hsub]
      rw [Finset.sum_attach Q.parts (fun A ↦
        w ((A.card + 1) ::ₘ (Q.parts.val.map Finset.card).erase A.card))]
      change (Q.parts.val.map fun A ↦
        w ((A.card + 1) ::ₘ (Q.parts.val.map Finset.card).erase A.card)).sum = _
      rw [Multiset.map_map]; rfl
    simp_rw [hstep]
    rw [ih (fun M ↦ w (1 ::ₘ M) + (M.map fun x ↦ w ((x + 1) ::ₘ M.erase x)).sum),
      bellTypes, list_sum_map_flatMap]
    refine congrArg List.sum (List.map_congr_left fun L _ ↦ ?_)
    rw [List.map_cons, List.sum_cons, List.map_map, Function.comp_def,
      list_sum_map_finRange, sum_finRange_set_succ]
    rfl

private lemma sum_finpartition_mul_prod_eq_bellTypes (n : ℕ) (h c : ℕ → ℝ) :
    ∑ π : Finpartition (Finset.Icc 1 n), h π.parts.card * ∏ B ∈ π.parts, c B.card =
      ((bellTypes n).map fun L ↦ h L.length * (L.map c).prod).sum := by
  let w : Multiset ℕ → ℝ := fun M ↦ h M.card * (M.map c).prod
  have hcongr : ∀ π : Finpartition (Finset.Icc 1 n),
      h π.parts.card * ∏ B ∈ π.parts, c B.card = w (π.parts.val.map Finset.card) := fun π ↦ by
    simp only [w, Multiset.card_map, Multiset.map_map, Function.comp_def, Finset.card_def,
      Finset.prod_eq_multiset_prod]
  simp_rw [hcongr]
  rw [sum_finpartition_eq_bellTypes n w]
  exact congrArg List.sum (List.map_congr_left fun L _ ↦ by simp [w])

/-- Explicit evaluation of `Finpartition (Finset.Icc 1 1)` weighted sums. -/
theorem sum_finpartition_Icc_one (h c : ℕ → ℝ) :
    ∑ π : Finpartition (Finset.Icc 1 1), h π.parts.card * ∏ B ∈ π.parts, c B.card =
      h 1 * c 1 := by
  rw [sum_finpartition_mul_prod_eq_bellTypes]
  simp only [bellTypes, List.flatMap_cons, List.flatMap_nil, List.length_nil, List.finRange_zero,
    List.map_nil, List.map_cons, List.append_nil, List.sum_cons, List.sum_nil, add_zero,
    List.length_cons, zero_add, List.prod_cons, List.prod_nil, mul_one]

/-- Explicit evaluation of `Finpartition (Finset.Icc 1 2)` weighted sums. -/
theorem sum_finpartition_Icc_two (h c : ℕ → ℝ) :
    ∑ π : Finpartition (Finset.Icc 1 2), h π.parts.card * ∏ B ∈ π.parts, c B.card =
      h 2 * c 1 ^ 2 + h 1 * c 2 := by
  rw [sum_finpartition_mul_prod_eq_bellTypes]
  simp only [bellTypes, List.flatMap_cons, List.flatMap_nil, List.length_nil, List.finRange_zero,
    List.length_cons, List.finRange_succ, Fin.isValue, Fin.val_zero, List.getElem_cons_zero,
    List.set_cons_zero, List.map_nil, List.map_cons, List.append_nil, List.sum_cons,
    List.sum_nil, add_zero, List.prod_cons, List.prod_nil, mul_one]
  ring

/-- Explicit evaluation of `Finpartition (Finset.Icc 1 3)` weighted sums. -/
theorem sum_finpartition_Icc_three (h c : ℕ → ℝ) :
    ∑ π : Finpartition (Finset.Icc 1 3), h π.parts.card * ∏ B ∈ π.parts, c B.card =
      h 3 * c 1 ^ 3 + 3 * h 2 * c 1 * c 2 + h 1 * c 3 := by
  rw [sum_finpartition_mul_prod_eq_bellTypes]
  simp only [bellTypes, List.flatMap_cons, List.flatMap_nil, List.length_nil, List.finRange_zero,
    List.length_cons, List.finRange_succ, Fin.isValue, Fin.val_zero, Fin.val_succ,
    List.getElem_cons_zero, List.getElem_cons_succ, List.set_cons_zero, List.set_cons_succ,
    List.map_nil, List.map_cons, List.append_nil, List.cons_append, List.nil_append,
    List.sum_cons, List.sum_nil, add_zero, List.prod_cons, List.prod_nil, mul_one]
  ring

/-- Explicit evaluation of `Finpartition (Finset.Icc 1 4)` weighted sums. -/
theorem sum_finpartition_Icc_four (h c : ℕ → ℝ) :
    ∑ π : Finpartition (Finset.Icc 1 4), h π.parts.card * ∏ B ∈ π.parts, c B.card =
      h 4 * c 1 ^ 4 + 6 * h 3 * c 1 ^ 2 * c 2 + 3 * h 2 * c 2 ^ 2 +
        4 * h 2 * c 1 * c 3 + h 1 * c 4 := by
  rw [sum_finpartition_mul_prod_eq_bellTypes]
  simp only [bellTypes, List.flatMap_cons, List.flatMap_nil, List.length_nil, List.finRange_zero,
    List.length_cons, List.finRange_succ, Fin.isValue, Fin.val_zero, Fin.val_succ,
    List.getElem_cons_zero, List.getElem_cons_succ, List.set_cons_zero, List.set_cons_succ,
    List.map_nil, List.map_cons, List.append_nil, List.cons_append, List.nil_append,
    List.sum_cons, List.sum_nil, add_zero, List.prod_cons, List.prod_nil, mul_one]
  ring

/-- Explicit expansion of `\Omega^2(g⁻¹)` at `x`: `2 u^{-3} (\Omega u)^2 - u^{-2} \Omega^2 u`. -/
theorem iteratedOmega_inv_comp_two {g : ℝ → ℝ} {x : ℝ} (hg : ContDiffAt ℝ 2 g x) (hgx : g x ≠ 0) :
    iteratedOmega 2 (fun y ↦ (g y)⁻¹) x =
      2 * (g x) ^ (-3 : ℤ) * (iteratedOmega 1 g x) ^ 2 -
        (g x) ^ (-2 : ℤ) * iteratedOmega 2 g x := by
  rw [iteratedOmega_inv_comp (by norm_num) hg hgx,
    sum_finpartition_Icc_two (fun m : ℕ ↦ (-1 : ℝ) ^ m * m.factorial * (g x) ^ (-1 - (m : ℤ)))
      (iteratedOmega · g x)]
  norm_num; ring

/-- Explicit expansion of `\Omega^3(g⁻¹)` at `x`:
`-6 u^{-4} (\Omega u)^3 + 6 u^{-3} (\Omega u)(\Omega^2 u) - u^{-2} \Omega^3 u`. -/
theorem iteratedOmega_inv_comp_three {g : ℝ → ℝ} {x : ℝ} (hg : ContDiffAt ℝ 3 g x)
    (hgx : g x ≠ 0) :
    iteratedOmega 3 (fun y ↦ (g y)⁻¹) x =
      -6 * (g x) ^ (-4 : ℤ) * (iteratedOmega 1 g x) ^ 3 +
        6 * (g x) ^ (-3 : ℤ) * iteratedOmega 1 g x * iteratedOmega 2 g x -
        (g x) ^ (-2 : ℤ) * iteratedOmega 3 g x := by
  rw [iteratedOmega_inv_comp (by norm_num) hg hgx,
    sum_finpartition_Icc_three (fun m : ℕ ↦ (-1 : ℝ) ^ m * m.factorial * (g x) ^ (-1 - (m : ℤ)))
      (iteratedOmega · g x)]
  norm_num; ring

/-- Explicit expansion of `\Omega^4(g⁻¹)` at `x`:
`24 u^{-5} (\Omega u)^4 - 36 u^{-4} (\Omega u)^2 (\Omega^2 u) + 6 u^{-3} (\Omega^2 u)^2 +
8 u^{-3} (\Omega u)(\Omega^3 u) - u^{-2} \Omega^4 u`. -/
theorem iteratedOmega_inv_comp_four {g : ℝ → ℝ} {x : ℝ} (hg : ContDiffAt ℝ 4 g x)
    (hgx : g x ≠ 0) :
    iteratedOmega 4 (fun y ↦ (g y)⁻¹) x =
      24 * (g x) ^ (-5 : ℤ) * (iteratedOmega 1 g x) ^ 4 -
        36 * (g x) ^ (-4 : ℤ) * (iteratedOmega 1 g x) ^ 2 * iteratedOmega 2 g x +
        6 * (g x) ^ (-3 : ℤ) * (iteratedOmega 2 g x) ^ 2 +
        8 * (g x) ^ (-3 : ℤ) * iteratedOmega 1 g x * iteratedOmega 3 g x -
        (g x) ^ (-2 : ℤ) * iteratedOmega 4 g x := by
  rw [iteratedOmega_inv_comp (by norm_num) hg hgx,
    sum_finpartition_Icc_four (fun m : ℕ ↦ (-1 : ℝ) ^ m * m.factorial * (g x) ^ (-1 - (m : ℤ)))
      (iteratedOmega · g x)]
  norm_num; ring

/-- **Example ($n = 1$, lines 684)**: explicit closed formula for `E(Y^1)`. -/
theorem integral_pow_one_wordWaitTime_eq {α : Type*} [Finite α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (μ₀ : Measure α) [IsProbabilityMeasure μ₀]
    {S : List α} (hS : 0 < wordProb μ₀ S) :
    ∫ ω, (wordWaitTime S ω : ℝ) ^ 1 ∂(iidMeasure μ₀) =
      ∑ R ∈ wordOverlaps S, (wordProb μ₀ R)⁻¹ := by
  rw [integral_pow_wordWaitTime_eq_sum_finpartition μ₀ hS (by norm_num),
    sum_finpartition_Icc_one (fun m : ℕ ↦ (m.factorial : ℝ)) (fun k : ℕ ↦
      ∑ R ∈ wordOverlaps S, ((1 - (R.length : ℝ)) ^ k - (-(R.length : ℝ)) ^ k) / wordProb μ₀ R)]
  norm_num

/-- **Example ($n = 2$, lines 686–689)**: explicit closed formula for `E(Y^2)`. -/
theorem integral_sq_wordWaitTime_eq {α : Type*} [Finite α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (μ₀ : Measure α) [IsProbabilityMeasure μ₀]
    {S : List α} (hS : 0 < wordProb μ₀ S) :
    ∫ ω, (wordWaitTime S ω : ℝ) ^ 2 ∂(iidMeasure μ₀) =
      2 * (∑ R ∈ wordOverlaps S, (wordProb μ₀ R)⁻¹) ^ 2 +
        ∑ R ∈ wordOverlaps S, ((1 - (R.length : ℝ)) ^ 2 - (R.length : ℝ) ^ 2) / wordProb μ₀ R := by
  rw [integral_pow_wordWaitTime_eq_sum_finpartition μ₀ hS (by norm_num),
    sum_finpartition_Icc_two (fun m : ℕ ↦ (m.factorial : ℝ)) (fun k : ℕ ↦
      ∑ R ∈ wordOverlaps S, ((1 - (R.length : ℝ)) ^ k - (-(R.length : ℝ)) ^ k) / wordProb μ₀ R)]
  norm_num

/-- **Example ($n = 3$, lines 691–694)**: explicit closed formula for `E(Y^3)`. -/
theorem integral_cube_wordWaitTime_eq {α : Type*} [Finite α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (μ₀ : Measure α) [IsProbabilityMeasure μ₀]
    {S : List α} (hS : 0 < wordProb μ₀ S) :
    ∫ ω, (wordWaitTime S ω : ℝ) ^ 3 ∂(iidMeasure μ₀) =
      6 * (∑ R ∈ wordOverlaps S, (wordProb μ₀ R)⁻¹) ^ 3 +
        6 * (∑ R ∈ wordOverlaps S, (wordProb μ₀ R)⁻¹) *
          (∑ R ∈ wordOverlaps S, ((1 - (R.length : ℝ)) ^ 2 - (R.length : ℝ) ^ 2) / wordProb μ₀ R) +
        ∑ R ∈ wordOverlaps S, ((1 - (R.length : ℝ)) ^ 3 + (R.length : ℝ) ^ 3) / wordProb μ₀ R := by
  rw [integral_pow_wordWaitTime_eq_sum_finpartition μ₀ hS (by norm_num),
    sum_finpartition_Icc_three (fun m : ℕ ↦ (m.factorial : ℝ)) (fun k : ℕ ↦
      ∑ R ∈ wordOverlaps S, ((1 - (R.length : ℝ)) ^ k - (-(R.length : ℝ)) ^ k) / wordProb μ₀ R)]
  norm_num
  have hs3 :
      ∑ R ∈ wordOverlaps S, ((1 - (R.length : ℝ)) ^ 3 - (-(R.length : ℝ)) ^ 3) / wordProb μ₀ R =
        ∑ R ∈ wordOverlaps S,
          ((1 - (R.length : ℝ)) ^ 3 + (R.length : ℝ) ^ 3) / wordProb μ₀ R :=
    Finset.sum_congr rfl fun R _ ↦ by ring
  rw [hs3]

/-- **Example ($n = 4$, lines 697–703)**: explicit closed formula for `E(Y^4)`. -/
theorem integral_pow_four_wordWaitTime_eq {α : Type*} [Finite α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (μ₀ : Measure α) [IsProbabilityMeasure μ₀]
    {S : List α} (hS : 0 < wordProb μ₀ S) :
    ∫ ω, (wordWaitTime S ω : ℝ) ^ 4 ∂(iidMeasure μ₀) =
      24 * (∑ R ∈ wordOverlaps S, (wordProb μ₀ R)⁻¹) ^ 4 +
        36 * (∑ R ∈ wordOverlaps S, (wordProb μ₀ R)⁻¹) ^ 2 *
          (∑ R ∈ wordOverlaps S,
            ((1 - (R.length : ℝ)) ^ 2 - (R.length : ℝ) ^ 2) / wordProb μ₀ R) +
        6 * (∑ R ∈ wordOverlaps S,
          ((1 - (R.length : ℝ)) ^ 2 - (R.length : ℝ) ^ 2) / wordProb μ₀ R) ^ 2 +
        8 * (∑ R ∈ wordOverlaps S, (wordProb μ₀ R)⁻¹) *
          (∑ R ∈ wordOverlaps S,
            ((1 - (R.length : ℝ)) ^ 3 + (R.length : ℝ) ^ 3) / wordProb μ₀ R) +
        ∑ R ∈ wordOverlaps S, ((1 - (R.length : ℝ)) ^ 4 - (R.length : ℝ) ^ 4) / wordProb μ₀ R := by
  rw [integral_pow_wordWaitTime_eq_sum_finpartition μ₀ hS (by norm_num),
    sum_finpartition_Icc_four (fun m : ℕ ↦ (m.factorial : ℝ)) (fun k : ℕ ↦
      ∑ R ∈ wordOverlaps S, ((1 - (R.length : ℝ)) ^ k - (-(R.length : ℝ)) ^ k) / wordProb μ₀ R)]
  norm_num
  congr 1
  · congr 2; refine Finset.sum_congr rfl fun R _ ↦ ?_; ring
  · refine Finset.sum_congr rfl fun R _ ↦ ?_; ring

end SmallMomentExamples

section ReversalAndVariance

/-- **Reversal invariance (lines 710–712, general measure)**: reversing `S` preserves `E(Y^n)` for
all `n : ℕ`. -/
theorem integral_pow_wordWaitTime_reverse {α : Type*} [Finite α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (μ₀ : Measure α) [IsProbabilityMeasure μ₀]
    {S : List α} (hS : 0 < wordProb μ₀ S) (n : ℕ) :
    ∫ ω, (wordWaitTime S.reverse ω : ℝ) ^ n ∂(iidMeasure μ₀) =
      ∫ ω, (wordWaitTime S ω : ℝ) ^ n ∂(iidMeasure μ₀) := by
  classical
  cases n with
  | zero => simp
  | succ m =>
    have hS_rev : 0 < wordProb μ₀ S.reverse := by simpa [wordProb_reverse] using hS
    rw [integral_pow_wordWaitTime_eq_sum_finpartition μ₀ hS_rev (Nat.succ_pos m),
      integral_pow_wordWaitTime_eq_sum_finpartition μ₀ hS (Nat.succ_pos m)]
    refine Finset.sum_congr rfl fun π _ ↦ congrArg _ (Finset.prod_congr rfl fun B _ ↦ ?_)
    rw [wordOverlaps_reverse, Finset.sum_image (fun R₁ _ R₂ _ h ↦ List.reverse_injective h)]
    simp only [List.length_reverse, wordProb_reverse]

/-- **Reversal invariance (lines 710–712, `dieMeasure` form)**: reversing `S` preserves `E(Y^n)`
for all `n : ℕ`. -/
theorem integral_pow_wordWaitTime_dieMeasure_reverse {m : ℕ} (p : Fin m → ℝ)
    (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∑ i, p i = 1) {S : List (Fin m)}
    (hS : ∀ a ∈ S, 0 < p a) (n : ℕ) :
    ∫ ω, (wordWaitTime S.reverse ω : ℝ) ^ n ∂(iidMeasure (dieMeasure p hp0 hp1)) =
      ∫ ω, (wordWaitTime S ω : ℝ) ^ n ∂(iidMeasure (dieMeasure p hp0 hp1)) :=
  integral_pow_wordWaitTime_reverse (dieMeasure p hp0 hp1)
    ((wordProb_pos_iff _ S).mpr fun a ha ↦ by simp [hS a ha]) n

/-- **Variance formula (lines 714–721, general measure)**:
`\mathrm{Var}(Y) = (\sum_{R \in \mathrm{ov}(S)} P(R)⁻¹)^2 +
  \sum_{R \in \mathrm{ov}(S)} ((1 - |R|)^2 - |R|^2) / P(R)`. -/
theorem variance_wordWaitTime_eq {α : Type*} [Finite α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (μ₀ : Measure α) [IsProbabilityMeasure μ₀]
    {S : List α} (hS : 0 < wordProb μ₀ S) :
    ProbabilityTheory.variance (fun ω ↦ (wordWaitTime S ω : ℝ)) (iidMeasure μ₀) =
      (∑ R ∈ wordOverlaps S, (wordProb μ₀ R)⁻¹) ^ 2 +
        ∑ R ∈ wordOverlaps S,
          ((1 - (R.length : ℝ)) ^ 2 - (R.length : ℝ) ^ 2) / wordProb μ₀ R := by
  have hmeas : AEStronglyMeasurable (fun ω ↦ (wordWaitTime S ω : ℝ)) (iidMeasure μ₀) :=
    ((measurable_from_top : Measurable (Nat.cast : ℕ → ℝ)).comp
      (measurable_wordWaitTime S)).aestronglyMeasurable
  have hmemLp : MemLp (fun ω ↦ (wordWaitTime S ω : ℝ)) 2 (iidMeasure μ₀) :=
    (memLp_two_iff_integrable_sq hmeas).mpr (integrable_pow_wordWaitTime μ₀ hS 2)
  rw [ProbabilityTheory.variance_eq_sub hmemLp]
  change (∫ ω, (wordWaitTime S ω : ℝ) ^ 2 ∂(iidMeasure μ₀)) -
      (∫ ω, (wordWaitTime S ω : ℝ) ∂(iidMeasure μ₀)) ^ 2 = _
  rw [integral_sq_wordWaitTime_eq μ₀ hS, integral_wordWaitTime_eq_sum_wordOverlaps μ₀ hS]
  ring

/-- **Variance formula (lines 714–721, `dieMeasure` form)**. -/
theorem variance_wordWaitTime_dieMeasure_eq {m : ℕ} (p : Fin m → ℝ) (hp0 : ∀ i, 0 ≤ p i)
    (hp1 : ∑ i, p i = 1) {S : List (Fin m)} (hS : ∀ a ∈ S, 0 < p a) :
    ProbabilityTheory.variance (fun ω ↦ (wordWaitTime S ω : ℝ))
        (iidMeasure (dieMeasure p hp0 hp1)) =
      (∑ R ∈ wordOverlaps S, (wordProb (dieMeasure p hp0 hp1) R)⁻¹) ^ 2 +
        ∑ R ∈ wordOverlaps S,
          ((1 - (R.length : ℝ)) ^ 2 - (R.length : ℝ) ^ 2) /
            wordProb (dieMeasure p hp0 hp1) R :=
  variance_wordWaitTime_eq (dieMeasure p hp0 hp1)
    ((wordProb_pos_iff _ S).mpr fun a ha ↦ by simp [hS a ha])

end ReversalAndVariance

section CoinFlipCorollariesAndChecks

private lemma wordOverlaps_replicate_eq {α : Type*} [DecidableEq α] (k : ℕ) (a : α) :
    wordOverlaps (List.replicate k a) = (Finset.Icc 1 k).image (fun r ↦ List.replicate r a) := by
  ext R
  simp only [mem_wordOverlaps_iff, isOverlap_iff, Finset.mem_image]
  constructor
  · rintro ⟨hRne, hpref, _⟩
    refine ⟨R.length, Finset.mem_Icc.mpr ⟨List.length_pos_of_ne_nil hRne, ?_⟩, ?_⟩
    · simpa using hpref.length_le
    · have htake := (List.prefix_iff_eq_take.mp hpref).symm
      rw [List.take_replicate, Nat.min_eq_left (by simpa using hpref.length_le)] at htake
      exact htake
  · rintro ⟨r, hr, rfl⟩
    rw [Finset.mem_Icc] at hr
    refine ⟨List.ne_nil_of_length_pos (by simp; omega), ?_, ?_⟩
    · rw [List.prefix_iff_eq_take, List.take_replicate, List.length_replicate, Nat.min_eq_left hr.2]
    · rw [List.suffix_iff_eq_drop, List.drop_replicate, List.length_replicate]
      congr 1; simp only [List.length_replicate] at *; omega

private lemma one_sub_pow_sub_neg_pow (r m : ℕ) (hr : 1 ≤ r) (hm : 1 ≤ m) :
    (1 - (r : ℝ)) ^ m - (-(r : ℝ)) ^ m =
      (-1 : ℝ) ^ (m - 1) * ((r : ℝ) ^ m - ((r - 1 : ℕ) : ℝ) ^ m) := by
  have h1 : 1 - (r : ℝ) = -((r - 1 : ℕ) : ℝ) := by rw [Nat.cast_sub hr, Nat.cast_one]; ring
  rw [h1, neg_eq_neg_one_mul ((r - 1 : ℕ) : ℝ), neg_eq_neg_one_mul (r : ℝ), mul_pow, mul_pow]
  obtain ⟨m', hm_eq⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
  subst hm_eq
  rw [Nat.succ_sub_one, pow_succ (-1 : ℝ) m']
  ring

private lemma prod_finpartition_one_sub_pow {β : Type*} {n : ℕ}
    (π : Finpartition (Finset.Icc 1 n)) (S : Finset β) (len : β → ℕ)
    (hlen : ∀ r ∈ S, 1 ≤ len r) (f : β → ℝ) :
    ∏ B ∈ π.parts, ∑ r ∈ S, ((1 - (len r : ℝ)) ^ B.card - (-(len r : ℝ)) ^ B.card) / f r =
      (-1 : ℝ) ^ (n - π.parts.card) *
        ∏ B ∈ π.parts, ∑ r ∈ S,
          ((len r : ℝ) ^ B.card - ((len r - 1 : ℕ) : ℝ) ^ B.card) / f r := by
  have hsum_sub : ∑ B ∈ π.parts, (B.card - 1) = n - π.parts.card := by
    have hadd : ∑ B ∈ π.parts, ((B.card - 1) + 1) = ∑ B ∈ π.parts, B.card :=
      Finset.sum_congr rfl fun B hB ↦ by have := card_part_pos_of_mem π hB; omega
    rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one, π.sum_card_parts,
      Nat.card_Icc, Nat.add_sub_cancel] at hadd
    omega
  have hterm : ∀ B ∈ π.parts,
      (∑ r ∈ S, ((1 - (len r : ℝ)) ^ B.card - (-(len r : ℝ)) ^ B.card) / f r) =
        (-1 : ℝ) ^ (B.card - 1) *
          ∑ r ∈ S, ((len r : ℝ) ^ B.card - ((len r - 1 : ℕ) : ℝ) ^ B.card) / f r := fun B hB ↦ by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r hr ↦ ?_
    rw [one_sub_pow_sub_neg_pow (len r) B.card (hlen r hr) (card_part_pos_of_mem π hB),
      mul_div_assoc]
  rw [Finset.prod_congr rfl hterm, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hsum_sub]

/-- **Coin-flip Corollary (lines 727–732)**: closed formula for `E(Y^n)` when `S = \mathrm{H}^k`,
`0 < p < 1`, and `1 ≤ n`. -/
theorem integral_pow_wordWaitTime_coinMeasure_replicate_true {p : ℝ} (hp0 : 0 < p)
    (hp1 : p < 1) (k : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    ∫ ω, (wordWaitTime (List.replicate k true) ω : ℝ) ^ n
        ∂(iidMeasure (coinMeasure p hp0.le hp1.le)) =
      ∑ π : Finpartition (Finset.Icc 1 n),
        (-1 : ℝ) ^ (n - π.parts.card) * (π.parts.card.factorial : ℝ) *
          ∏ B ∈ π.parts, ∑ i ∈ Finset.Icc 1 k,
            ((i : ℝ) ^ B.card - ((i - 1 : ℕ) : ℝ) ^ B.card) / p ^ i := by
  let μ₀ := coinMeasure p hp0.le hp1.le
  have hS : 0 < wordProb μ₀ (List.replicate k true) := by
    rw [wordProb_replicate, coinMeasure_real_true]; exact pow_pos hp0 k
  rw [integral_pow_wordWaitTime_eq_sum_finpartition μ₀ hS hn]
  refine Finset.sum_congr rfl fun π _ ↦ ?_
  have hprod : ∏ B ∈ π.parts, ∑ R ∈ wordOverlaps (List.replicate k true),
        ((1 - (R.length : ℝ)) ^ B.card - (-(R.length : ℝ)) ^ B.card) / wordProb μ₀ R =
      (-1 : ℝ) ^ (n - π.parts.card) * ∏ B ∈ π.parts, ∑ i ∈ Finset.Icc 1 k,
        ((i : ℝ) ^ B.card - ((i - 1 : ℕ) : ℝ) ^ B.card) / p ^ i := by
    have hrew := prod_finpartition_one_sub_pow π (Finset.Icc 1 k) (fun i ↦ i)
      (fun i hi ↦ (Finset.mem_Icc.mp hi).1) (fun i ↦ p ^ i)
    rw [← hrew]
    refine Finset.prod_congr rfl fun B _ ↦ ?_
    rw [wordOverlaps_replicate_eq k true, Finset.sum_image (fun r₁ _ r₂ _ h ↦ by
      simpa using congrArg List.length h)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [μ₀, wordProb_replicate, coinMeasure_real_true]
  rw [hprod]; ring

/-- **Coin-flip Corollary (lines 733–736)**: closed formula for `E(Y^n)` when
`S = \mathrm{H}^k \mathrm{T}^\ell`, `0 < p < 1`, `1 ≤ k`, `1 ≤ l`, and `1 ≤ n`. -/
theorem integral_pow_wordWaitTime_coinMeasure_replicate_true_append_replicate_false
    {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) {k l : ℕ} (hk : 1 ≤ k) (hl : 1 ≤ l)
    {n : ℕ} (hn : 1 ≤ n) :
    ∫ ω, (wordWaitTime (List.replicate k true ++ List.replicate l false) ω : ℝ) ^ n
        ∂(iidMeasure (coinMeasure p hp0.le hp1.le)) =
      ∑ π : Finpartition (Finset.Icc 1 n),
        (-1 : ℝ) ^ (n - π.parts.card) * (π.parts.card.factorial : ℝ) *
          ∏ B ∈ π.parts,
            (((k + l : ℕ) : ℝ) ^ B.card - ((k + l - 1 : ℕ) : ℝ) ^ B.card) /
              (p ^ k * (1 - p) ^ l) := by
  let μ₀ := coinMeasure p hp0.le hp1.le
  let S := List.replicate k true ++ List.replicate l false
  have hS : 0 < wordProb μ₀ S := by
    simp only [S, wordProb_append, wordProb_replicate, μ₀, coinMeasure_real_true,
      coinMeasure_real_false]
    exact mul_pos (pow_pos hp0 k) (pow_pos (sub_pos.mpr hp1) l)
  have hov : wordOverlaps S = {S} := wordOverlaps_two_runs (by decide : true ≠ false) hk hl
  rw [integral_pow_wordWaitTime_eq_sum_finpartition μ₀ hS hn]
  refine Finset.sum_congr rfl fun π _ ↦ ?_
  have hrew := prod_finpartition_one_sub_pow π {()} (fun _ ↦ k + l)
    (fun _ _ ↦ by omega) (fun _ ↦ p ^ k * (1 - p) ^ l)
  simp only [Finset.sum_singleton] at hrew ⊢
  have hprod : ∏ B ∈ π.parts,
        ((1 - (S.length : ℝ)) ^ B.card - (-(S.length : ℝ)) ^ B.card) / wordProb μ₀ S =
      (-1 : ℝ) ^ (n - π.parts.card) * ∏ B ∈ π.parts,
        (((k + l : ℕ) : ℝ) ^ B.card - ((k + l - 1 : ℕ) : ℝ) ^ B.card) /
          (p ^ k * (1 - p) ^ l) := by
    rw [← hrew]
    refine Finset.prod_congr rfl fun B _ ↦ ?_
    simp [S, μ₀, wordProb_append, wordProb_replicate, coinMeasure_real_true, coinMeasure_real_false]
  rw [hov]
  simp only [Finset.sum_singleton]
  rw [hprod]; ring

private lemma wordOverlaps_ht :
    wordOverlaps ([true, false] : List Bool) = {[true, false]} := by
  simpa using wordOverlaps_two_runs (by decide : true ≠ false) (le_rfl : 1 ≤ 1) (le_rfl : 1 ≤ 1)

/-- Consistency check: for a fair coin (`p = 1/2`) and `S = [true]`, `E(Y^2) = 6`. -/
theorem integral_sq_wordWaitTime_fairCoin_heads :
    ∫ ω, (wordWaitTime ([true] : List Bool) ω : ℝ) ^ 2
        ∂(iidMeasure (coinMeasure (1 / 2) (by norm_num) (by norm_num))) = 6 := by
  let μ₀ := coinMeasure (1 / 2) (by norm_num) (by norm_num)
  have hS : 0 < wordProb μ₀ [true] := by simp [μ₀, wordProb_cons, coinMeasure_real_true]
  rw [integral_sq_wordWaitTime_eq μ₀ hS, wordOverlaps_singleton]
  simp only [Finset.sum_singleton, wordProb_cons, wordProb_nil, mul_one, μ₀,
    coinMeasure_real_true, List.length_cons, List.length_nil]
  norm_num

/-- Consistency check: for a fair coin (`p = 1/2`) and `S = [true, false]` (`HT`),
`Var(Y) = 4`. -/
theorem variance_wordWaitTime_fairCoin_ht :
    ProbabilityTheory.variance (fun ω ↦ (wordWaitTime ([true, false] : List Bool) ω : ℝ))
        (iidMeasure (coinMeasure (1 / 2) (by norm_num) (by norm_num))) = 4 := by
  let μ₀ := coinMeasure (1 / 2) (by norm_num) (by norm_num)
  have hS : 0 < wordProb μ₀ [true, false] := by
    simp only [μ₀, wordProb_cons, wordProb_nil, mul_one, coinMeasure_real_true,
      coinMeasure_real_false]; norm_num
  rw [variance_wordWaitTime_eq μ₀ hS, wordOverlaps_ht]
  simp only [Finset.sum_singleton, wordProb_cons, wordProb_nil, mul_one, μ₀,
    coinMeasure_real_true, coinMeasure_real_false, List.length_cons, List.length_nil]
  norm_num

/-- Consistency check: for a fair coin (`p = 1/2`) and `S = [true, false]` (`HT`),
`E(Y^2) = 20`, `E(Y^3) = 124`, and `E(Y^4) = 932` (matching OEIS A162509). -/
theorem moments_wordWaitTime_fairCoin_ht :
    let μ := iidMeasure (coinMeasure (1 / 2) (by norm_num) (by norm_num))
    ∫ ω, (wordWaitTime ([true, false] : List Bool) ω : ℝ) ^ 2 ∂μ = 20 ∧
      ∫ ω, (wordWaitTime ([true, false] : List Bool) ω : ℝ) ^ 3 ∂μ = 124 ∧
      ∫ ω, (wordWaitTime ([true, false] : List Bool) ω : ℝ) ^ 4 ∂μ = 932 := by
  intro μ
  let μ₀ := coinMeasure (1 / 2) (by norm_num) (by norm_num)
  have hS : 0 < wordProb μ₀ [true, false] := by
    simp only [μ₀, wordProb_cons, wordProb_nil, mul_one, coinMeasure_real_true,
      coinMeasure_real_false]; norm_num
  refine ⟨?_, ?_, ?_⟩ <;>
    · first
      | rw [show μ = iidMeasure μ₀ from rfl, integral_sq_wordWaitTime_eq μ₀ hS, wordOverlaps_ht]
      | rw [show μ = iidMeasure μ₀ from rfl, integral_cube_wordWaitTime_eq μ₀ hS, wordOverlaps_ht]
      | rw [show μ = iidMeasure μ₀ from rfl, integral_pow_four_wordWaitTime_eq μ₀ hS,
          wordOverlaps_ht]
      simp only [Finset.sum_singleton, wordProb_cons, wordProb_nil, mul_one, μ₀,
        coinMeasure_real_true, coinMeasure_real_false, List.length_cons, List.length_nil]
      norm_num

end CoinFlipCorollariesAndChecks

end CoinMoment
