module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergio F. Alonso, Susana Montes, Susana
   Diaz-Vazquez, "On the formal definition of average function for interval data",
   arXiv:2610.30138 (v1), https://arxiv.org/abs/2610.30138v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2610_30138.Preliminaries

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Total-Order and Separable Interval Medians

This module formalizes Section 5.4 ("The median") of Alonso, Montes, and Diaz-Vazquez
(`arXiv:2610.30138v1`) under standard Lean axioms, covering both the total-order (ontic)
interval median $\mathrm{Median}_{\preceq_{to}}$ and the separable (epistemic) interval median
$\mathrm{Median}^*$, their average-function properties, their agreement on $\preceq_{Lo}$-chains,
and exact monotonicity characterizations and counterexamples across all arities.

## Main declarations

* **Total-order sorting and ontic interval median**:
  `exists_sorting_perm`, `sortedInterval`, `exists_perm_sorted`, `sortedInterval_eq_of_perm`,
  `sortedInterval_mono`, `sortedInterval_const`, `sortedInterval_comp_perm`, `onticMedian`,
  `onticMedian_of_odd_sorted`, `onticMedian_of_even_sorted`, `onticMedian_fin_two`.
* **Idempotency, even-arity counterexample, and sharp ontic-median average theorems**:
  `isIdempotent_onticMedian`, `cubicAdmissibleLe`, `instIsAdmissibleOrderCubicAdmissibleLe`,
  `isGeneratedAdmissibleOrder_cubicAdmissibleLe`,
  `not_isOrderIncreasing_onticMedian_cubicAdmissibleLe_of_even`,
  `not_isIntervalAverage_onticMedian_cubicAdmissibleLe_of_even`,
  `isIntervalAverage_onticMedian_of_odd`, `isIntervalAverage_onticMedian_of_midpoint_mono`,
  `forall_isIntervalAverage_onticMedian_iff`, `isIntervalAverage_onticMedian_alphaBetaLe`,
  `isIntervalAverage_onticMedian_lex1Le`, `isIntervalAverage_onticMedian_lex2Le`,
  `isIntervalAverage_onticMedian_xuYagerLe`.
* **Separable interval median and $\preceq_{Lo}$-chain agreement**:
  `separableMedian`, `isSeparableWith_separableMedian`,
  `isIntervalAverage_separableMedian_latticeLe`, `sortedChainMedian`,
  `sortedChainMedian_eq_separableMedian`, `onticMedian_eq_separableMedian_of_latticeLe_chain`.
* **Separable median vs. $\preceq_{\alpha,\beta}$ across all arities**:
  `separableMedian_fin_two`, `isIntervalAverage_separableMedian_alphaBetaLe_of_le_two`,
  `not_isOrderIncreasing_separableMedian_alphaBetaLe`,
  `not_isIntervalAverage_separableMedian_alphaBetaLe`,
  `not_isOrderIncreasing_separableMedian_lex1Le`, `not_isIntervalAverage_separableMedian_lex1Le`,
  `not_isOrderIncreasing_separableMedian_lex2Le`, `not_isIntervalAverage_separableMedian_lex2Le`,
  `not_isOrderIncreasing_separableMedian_xuYagerLe`,
  `not_isIntervalAverage_separableMedian_xuYagerLe`.

## Source correspondence

From `251209_main_AveragesID.tex` (`arXiv:2610.30138v1`,
Section 5.4, lines 1354–1498):

* Definition 27 (lines 1366–1375) -> `sortedInterval`, `onticMedian`, `onticMedian_of_odd_sorted`,
  `onticMedian_of_even_sorted`.
* Proposition 17 (lines 1379–1381) -> `isIdempotent_onticMedian`, `cubicAdmissibleLe`,
  `not_isIntervalAverage_onticMedian_cubicAdmissibleLe_of_even`,
  `isIntervalAverage_onticMedian_of_odd`, `isIntervalAverage_onticMedian_of_midpoint_mono`,
  `forall_isIntervalAverage_onticMedian_iff`, `isIntervalAverage_onticMedian_alphaBetaLe`,
  `isIntervalAverage_onticMedian_lex1Le`, `isIntervalAverage_onticMedian_lex2Le`,
  `isIntervalAverage_onticMedian_xuYagerLe`.
* Definition 28 (lines 1400–1406) -> `separableMedian`, `isSeparableWith_separableMedian`.
* Proposition 18 (lines 1410–1418) -> `isIntervalAverage_separableMedian_latticeLe`.
* Lemma 19 (`\label{lem:eqMedianLo}`, lines 1422–1427) -> `sortedChainMedian`,
  `sortedChainMedian_eq_separableMedian`, `onticMedian_eq_separableMedian_of_latticeLe_chain`.
* Example 9 (lines 1435–1497) -> `separableMedian_fin_two`,
  `not_isOrderIncreasing_separableMedian_alphaBetaLe`,
  `not_isIntervalAverage_separableMedian_alphaBetaLe`,
  `not_isIntervalAverage_separableMedian_lex1Le`,
  `not_isIntervalAverage_separableMedian_lex2Le`,
  `not_isIntervalAverage_separableMedian_xuYagerLe`.

## Formalization Notes

* Section 5.4, Proposition 17 (`arXiv:2610.30138v1`, lines 1379–1381): the unrestricted claim that
  $\mathrm{Median}_{\preceq_{to}}$ is a $\preceq_{to}$-average for every total order
  $\preceq_{to}$ on $\mathcal{L}(\mathbb{R})$ holds unconditionally for all odd arities $n$
  (`isIntervalAverage_onticMedian_of_odd`), where $\mathrm{Median}_{\preceq_{to}}$ selects a single
  order statistic, and holds across all arities $n \ge 1$ if and only if $\preceq_{to}$ preserves
  arithmetic midpoints (`forall_isIntervalAverage_onticMedian_iff`), which includes all orders
  $\preceq_{\alpha,\beta}$ with $\alpha \neq \beta$ and in particular $\preceq_{\mathrm{Lex1}}$,
  $\preceq_{\mathrm{Lex2}}$, and $\preceq_{XY}$ (`isIntervalAverage_onticMedian_alphaBetaLe`).
  For every even arity $n = 2m \ge 2$, however, there exist continuously generated admissible total
  orders on $\mathcal{L}(\mathbb{R})$ — such as `cubicAdmissibleLe`, generated lexicographically by
  $(\underline{a}^3 + \overline{a}^3, \underline{a})$ — under which $\mathrm{Median}_{\preceq_{to}}$
  fails $\preceq_{to}$-monotonicity even on subintervals of $[0, 1]$
  (`not_isOrderIncreasing_onticMedian_cubicAdmissibleLe_of_even`,
  `not_isIntervalAverage_onticMedian_cubicAdmissibleLe_of_even`). Documented in
  `README.md#formalization-notes`.
* Section 5.4 prose (`arXiv:2610.30138v1`, line 1431): the statement that $\mathrm{Median}^*$ is
  not $\preceq_{\alpha,\beta}$-increasing for any $\alpha \in [0, 1]$ with $\beta \neq \alpha$
  holds for every arity $n \ge 3$ (`not_isOrderIncreasing_separableMedian_alphaBetaLe`,
  `not_isIntervalAverage_separableMedian_alphaBetaLe`), whereas for binary tuples ($n = 2$),
  $\mathrm{Median}^*(a_1, a_2) = \frac{1}{2}(a_1 + a_2)$ coincides with the interval arithmetic
  mean (`separableMedian_fin_two`) and is an $\preceq_{\alpha,\beta}$-average for all $\alpha \neq
  \beta$ (`isIntervalAverage_separableMedian_alphaBetaLe_of_le_two`). Documented in
  `README.md#formalization-notes`.
-/

@[expose] public section

namespace Papers.arxiv_2610_30138

/-! ### Total-order sorting and ontic interval median -/

@[ext]
private structure RelBox (r : NonemptyInterval ℝ → NonemptyInterval ℝ → Prop) where
  val : NonemptyInterval ℝ

private noncomputable instance instLinearOrderRelBox
    (r : NonemptyInterval ℝ → NonemptyInterval ℝ → Prop)
    [IsLinearOrder (NonemptyInterval ℝ) r] : LinearOrder (RelBox r) where
  le x y := r x.val y.val
  lt x y := r x.val y.val ∧ ¬ r y.val x.val
  le_refl x := refl_of r x.val
  le_trans _ _ _ hxy hyz := trans_of r hxy hyz
  lt_iff_le_not_ge _ _ := Iff.rfl
  le_antisymm _ _ hxy hyx := RelBox.ext (antisymm hxy hyx)
  le_total x y := total_of r x.val y.val
  toDecidableLE x y := Classical.propDecidable (r x.val y.val)

/-- Every finite tuple of compact real intervals admits a sorting permutation into nondecreasing
order with respect to any total order `r` on `NonemptyInterval ℝ`. -/
theorem exists_sorting_perm (r : NonemptyInterval ℝ → NonemptyInterval ℝ → Prop)
    [IsLinearOrder (NonemptyInterval ℝ) r] {n : ℕ} (a : Fin n → NonemptyInterval ℝ) :
    ∃ σ : Equiv.Perm (Fin n), ∀ i j : Fin n, i ≤ j → r (a (σ i)) (a (σ j)) := by
  let b : Fin n → RelBox r := fun i ↦ ⟨a i⟩
  exact ⟨Tuple.sort b, fun i j hij ↦ Tuple.monotone_sort b hij⟩

/-- The `k`-th interval of a finite tuple `a : Fin n → NonemptyInterval ℝ` when arranged in
`r`-nondecreasing order with respect to a total order `r`. -/
noncomputable def sortedInterval (r : NonemptyInterval ℝ → NonemptyInterval ℝ → Prop)
    [IsLinearOrder (NonemptyInterval ℝ) r] {n : ℕ} (k : Fin n)
    (a : Fin n → NonemptyInterval ℝ) : NonemptyInterval ℝ :=
  a ((exists_sorting_perm r a).choose k)

/-- Definitional unfolding of `sortedInterval`. -/
theorem sortedInterval_def (r : NonemptyInterval ℝ → NonemptyInterval ℝ → Prop)
    [IsLinearOrder (NonemptyInterval ℝ) r] {n : ℕ} (k : Fin n)
    (a : Fin n → NonemptyInterval ℝ) :
    sortedInterval r k a = a ((exists_sorting_perm r a).choose k) := rfl

/-- Existence of an `r`-sorting permutation realizing all `sortedInterval` entries of `a`. -/
theorem exists_perm_sorted (r : NonemptyInterval ℝ → NonemptyInterval ℝ → Prop)
    [IsLinearOrder (NonemptyInterval ℝ) r] {n : ℕ} (a : Fin n → NonemptyInterval ℝ) :
    ∃ σ : Equiv.Perm (Fin n),
      (∀ i j : Fin n, i ≤ j → r (a (σ i)) (a (σ j))) ∧
        ∀ k : Fin n, sortedInterval r k a = a (σ k) :=
  ⟨(exists_sorting_perm r a).choose, (exists_sorting_perm r a).choose_spec, fun _ ↦ rfl⟩

/-- Any `r`-nondecreasing permutation `σ` of `a` computes `sortedInterval r k a = a (σ k)` at
every rank `k`. -/
theorem sortedInterval_eq_of_perm (r : NonemptyInterval ℝ → NonemptyInterval ℝ → Prop)
    [IsLinearOrder (NonemptyInterval ℝ) r] {n : ℕ} {a : Fin n → NonemptyInterval ℝ}
    {σ : Equiv.Perm (Fin n)} (hσ : ∀ i j : Fin n, i ≤ j → r (a (σ i)) (a (σ j)))
    (k : Fin n) : sortedInterval r k a = a (σ k) := by
  let b : Fin n → RelBox r := fun i ↦ ⟨a i⟩
  let τ := (exists_sorting_perm r a).choose
  have hτ : Monotone (b ∘ τ) := fun i j hij ↦ (exists_sorting_perm r a).choose_spec i j hij
  have hσ' : Monotone (b ∘ σ) := fun i j hij ↦ hσ i j hij
  exact congrArg RelBox.val (congrFun (Tuple.unique_monotone hτ hσ') k)

private lemma sortedInterval_eq_orderStatistic
    (r : NonemptyInterval ℝ → NonemptyInterval ℝ → Prop)
    [IsLinearOrder (NonemptyInterval ℝ) r] {n : ℕ} (k : Fin n)
    (a : Fin n → NonemptyInterval ℝ) :
    sortedInterval r k a = (TauCeti.orderStatistic k (fun i ↦ (⟨a i⟩ : RelBox r))).val := by
  let b : Fin n → RelBox r := fun i ↦ ⟨a i⟩
  rw [TauCeti.orderStatistic_def]
  exact sortedInterval_eq_of_perm r (fun i j hij ↦ Tuple.monotone_sort b hij) k

/-- Coordinatewise `r`-monotonicity of `sortedInterval r k`. -/
theorem sortedInterval_mono (r : NonemptyInterval ℝ → NonemptyInterval ℝ → Prop)
    [IsLinearOrder (NonemptyInterval ℝ) r] {n : ℕ} {a b : Fin n → NonemptyInterval ℝ}
    (hab : ∀ i : Fin n, r (a i) (b i)) (k : Fin n) :
    r (sortedInterval r k a) (sortedInterval r k b) := by
  let ba : Fin n → RelBox r := fun i ↦ ⟨a i⟩
  let bb : Fin n → RelBox r := fun i ↦ ⟨b i⟩
  rw [sortedInterval_eq_orderStatistic, sortedInterval_eq_orderStatistic]
  change TauCeti.orderStatistic k ba ≤ TauCeti.orderStatistic k bb
  rw [TauCeti.orderStatistic_le_iff]
  have hbb : (k : ℕ) < (Finset.univ.filter fun i : Fin n ↦
      bb i ≤ TauCeti.orderStatistic k bb).card :=
    (TauCeti.orderStatistic_le_iff k bb (TauCeti.orderStatistic k bb)).mp le_rfl
  refine lt_of_lt_of_le hbb (Finset.card_le_card fun i hi ↦ ?_)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
  exact le_trans (hab i) hi

/-- Every rank of a constant tuple in `sortedInterval` equals the constant interval. -/
@[simp]
theorem sortedInterval_const (r : NonemptyInterval ℝ → NonemptyInterval ℝ → Prop)
    [IsLinearOrder (NonemptyInterval ℝ) r] {n : ℕ} (k : Fin n) (c : NonemptyInterval ℝ) :
    sortedInterval r k (fun _ : Fin n ↦ c) = c := rfl

/-- Permutation invariance of `sortedInterval`. -/
@[simp, grind =]
theorem sortedInterval_comp_perm (r : NonemptyInterval ℝ → NonemptyInterval ℝ → Prop)
    [IsLinearOrder (NonemptyInterval ℝ) r] {n : ℕ} (k : Fin n)
    (a : Fin n → NonemptyInterval ℝ) (σ : Equiv.Perm (Fin n)) :
    sortedInterval r k (a ∘ σ) = sortedInterval r k a := by
  rw [sortedInterval_eq_orderStatistic, sortedInterval_eq_orderStatistic]
  exact congrArg RelBox.val
    (TauCeti.orderStatistic_comp_perm k (fun i ↦ (⟨a i⟩ : RelBox r)) σ)

private lemma fst_half_smul_add (u v : NonemptyInterval ℝ) :
    (((2 : ℝ)⁻¹) • (u + v)).fst = (u.fst + v.fst) / 2 := by
  rw [(interval_smul_endpoints_of_nonneg (by norm_num : (0 : ℝ) ≤ 2⁻¹) (u + v)).1,
    (interval_add_endpoints u v).1]
  ring

private lemma snd_half_smul_add (u v : NonemptyInterval ℝ) :
    (((2 : ℝ)⁻¹) • (u + v)).snd = (u.snd + v.snd) / 2 := by
  rw [(interval_smul_endpoints_of_nonneg (by norm_num : (0 : ℝ) ≤ 2⁻¹) (u + v)).2,
    (interval_add_endpoints u v).2]
  ring

private lemma half_smul_add_self (u : NonemptyInterval ℝ) :
    ((2 : ℝ)⁻¹) • (u + u) = u := by
  ext
  · rw [fst_half_smul_add]; ring
  · rw [snd_half_smul_add]; ring

/-- Total-order (ontic) interval median $\mathrm{Median}_{\preceq_{to}}$ on nonempty finite tuples
of compact real intervals, returning the central `r`-sorted interval for odd `n` and the arithmetic
midpoint of the two central `r`-sorted intervals for even `n`. -/
noncomputable def onticMedian (r : NonemptyInterval ℝ → NonemptyInterval ℝ → Prop)
    [IsLinearOrder (NonemptyInterval ℝ) r] {n : ℕ} [NeZero n]
    (a : Fin n → NonemptyInterval ℝ) : NonemptyInterval ℝ :=
  ((2 : ℝ)⁻¹) • (sortedInterval r ⟨(n - 1) / 2, by have := NeZero.pos n; omega⟩ a +
    sortedInterval r ⟨n / 2, by have := NeZero.pos n; omega⟩ a)

/-- Definitional unfolding of `onticMedian`. -/
theorem onticMedian_def (r : NonemptyInterval ℝ → NonemptyInterval ℝ → Prop)
    [IsLinearOrder (NonemptyInterval ℝ) r] {n : ℕ} [NeZero n]
    (a : Fin n → NonemptyInterval ℝ) :
    onticMedian r a =
      ((2 : ℝ)⁻¹) • (sortedInterval r ⟨(n - 1) / 2, by have := NeZero.pos n; omega⟩ a +
        sortedInterval r ⟨n / 2, by have := NeZero.pos n; omega⟩ a) := rfl

/-- Evaluation of `onticMedian` on a constant tuple. -/
@[simp]
theorem onticMedian_const (r : NonemptyInterval ℝ → NonemptyInterval ℝ → Prop)
    [IsLinearOrder (NonemptyInterval ℝ) r] {n : ℕ} [NeZero n] (c : NonemptyInterval ℝ) :
    onticMedian r (fun _ : Fin n ↦ c) = c := by
  rw [onticMedian_def, sortedInterval_const, sortedInterval_const, half_smul_add_self]

/-- Permutation invariance of `onticMedian`. -/
@[simp, grind =]
theorem onticMedian_comp_perm (r : NonemptyInterval ℝ → NonemptyInterval ℝ → Prop)
    [IsLinearOrder (NonemptyInterval ℝ) r] {n : ℕ} [NeZero n]
    (a : Fin n → NonemptyInterval ℝ) (σ : Equiv.Perm (Fin n)) :
    onticMedian r (a ∘ σ) = onticMedian r a := by
  simp [onticMedian_def]

/-- Lower endpoint formula for `onticMedian`. -/
theorem fst_onticMedian (r : NonemptyInterval ℝ → NonemptyInterval ℝ → Prop)
    [IsLinearOrder (NonemptyInterval ℝ) r] {n : ℕ} [NeZero n]
    (a : Fin n → NonemptyInterval ℝ) :
    (onticMedian r a).fst =
      ((sortedInterval r ⟨(n - 1) / 2, by have := NeZero.pos n; omega⟩ a).fst +
        (sortedInterval r ⟨n / 2, by have := NeZero.pos n; omega⟩ a).fst) / 2 :=
  fst_half_smul_add _ _

/-- Upper endpoint formula for `onticMedian`. -/
theorem snd_onticMedian (r : NonemptyInterval ℝ → NonemptyInterval ℝ → Prop)
    [IsLinearOrder (NonemptyInterval ℝ) r] {n : ℕ} [NeZero n]
    (a : Fin n → NonemptyInterval ℝ) :
    (onticMedian r a).snd =
      ((sortedInterval r ⟨(n - 1) / 2, by have := NeZero.pos n; omega⟩ a).snd +
        (sortedInterval r ⟨n / 2, by have := NeZero.pos n; omega⟩ a).snd) / 2 :=
  snd_half_smul_add _ _

/-- For odd sample size `n`, `onticMedian r a` equals the middle entry `a (σ ⟨n / 2, _⟩)` under
any `r`-nondecreasing permutation `σ`. -/
theorem onticMedian_of_odd_sorted (r : NonemptyInterval ℝ → NonemptyInterval ℝ → Prop)
    [IsLinearOrder (NonemptyInterval ℝ) r] {n : ℕ} [NeZero n] (hn : Odd n)
    (a : Fin n → NonemptyInterval ℝ) {σ : Equiv.Perm (Fin n)}
    (hσ : ∀ i j : Fin n, i ≤ j → r (a (σ i)) (a (σ j))) :
    onticMedian r a = a (σ ⟨n / 2, by have := NeZero.pos n; omega⟩) := by
  rcases hn with ⟨m, hm⟩
  have hidx : (⟨(n - 1) / 2, by have := NeZero.pos n; omega⟩ : Fin n) =
      ⟨n / 2, by have := NeZero.pos n; omega⟩ := by ext; dsimp; omega
  rw [onticMedian_def, hidx, sortedInterval_eq_of_perm r hσ, half_smul_add_self]

/-- For even sample size `n = 2 * k`, `onticMedian r a` has endpoints equal to the arithmetic means
of the two central `r`-sorted intervals `a (σ ⟨k - 1, _⟩)` and `a (σ ⟨k, _⟩)`. -/
theorem onticMedian_of_even_sorted (r : NonemptyInterval ℝ → NonemptyInterval ℝ → Prop)
    [IsLinearOrder (NonemptyInterval ℝ) r] {n k : ℕ} [NeZero n] (hn : n = 2 * k)
    (a : Fin n → NonemptyInterval ℝ) {σ : Equiv.Perm (Fin n)}
    (hσ : ∀ i j : Fin n, i ≤ j → r (a (σ i)) (a (σ j))) :
    (onticMedian r a).fst =
        ((a (σ ⟨k - 1, by have := NeZero.pos n; omega⟩)).fst +
          (a (σ ⟨k, by have := NeZero.pos n; omega⟩)).fst) / 2 ∧
      (onticMedian r a).snd =
        ((a (σ ⟨k - 1, by have := NeZero.pos n; omega⟩)).snd +
          (a (σ ⟨k, by have := NeZero.pos n; omega⟩)).snd) / 2 := by
  have hk1 : (⟨(n - 1) / 2, by have := NeZero.pos n; omega⟩ : Fin n) =
      ⟨k - 1, by have := NeZero.pos n; omega⟩ := by
    ext; dsimp; have := NeZero.pos n; omega
  have hk2 : (⟨n / 2, by have := NeZero.pos n; omega⟩ : Fin n) =
      ⟨k, by have := NeZero.pos n; omega⟩ := by
    ext; dsimp; have := NeZero.pos n; omega
  rw [fst_onticMedian, snd_onticMedian, hk1, hk2,
    sortedInterval_eq_of_perm r hσ, sortedInterval_eq_of_perm r hσ]
  exact ⟨rfl, rfl⟩

/-- On two-element tuples, `onticMedian r` equals the interval midpoint independently of the total
order `r`. -/
theorem onticMedian_fin_two (r : NonemptyInterval ℝ → NonemptyInterval ℝ → Prop)
    [IsLinearOrder (NonemptyInterval ℝ) r] (a : Fin 2 → NonemptyInterval ℝ) :
    onticMedian r a = ((2 : ℝ)⁻¹) • (a 0 + a 1) := by
  rcases exists_perm_sorted r a with ⟨σ, -, hσ⟩
  have h0 : (⟨(2 - 1) / 2, by omega⟩ : Fin 2) = 0 := rfl
  have h1 : (⟨2 / 2, by omega⟩ : Fin 2) = 1 := rfl
  rw [onticMedian_def, h0, h1, hσ 0, hσ 1]
  have hne : σ 0 ≠ σ 1 := σ.injective.ne (by decide)
  generalize hs0 : σ 0 = s0
  generalize hs1 : σ 1 = s1
  rw [hs0, hs1] at hne
  fin_cases s0 <;> fin_cases s1
  · exact absurd rfl hne
  · rfl
  · rw [add_comm]; rfl
  · exact absurd rfl hne

/-! ### Idempotency, even-arity counterexample, and sharp ontic-median average theorems -/

/-- For every total order `r` on `NonemptyInterval ℝ` and every nonempty arity `n`, `onticMedian r`
is idempotent. -/
theorem isIdempotent_onticMedian (r : NonemptyInterval ℝ → NonemptyInterval ℝ → Prop)
    [IsLinearOrder (NonemptyInterval ℝ) r] {n : ℕ} [NeZero n] :
    IsIdempotent (onticMedian r (n := n)) :=
  isIdempotent_iff.mpr (onticMedian_const r)

/-- Admissible total order on `NonemptyInterval ℝ` comparing the cubic endpoint sum
$\underline{a}^3 + \overline{a}^3$ first and the lower endpoint $\underline{a}$ second. -/
def cubicAdmissibleLe (a b : NonemptyInterval ℝ) : Prop :=
  pairLexLe (a.fst ^ 3 + a.snd ^ 3, a.fst) (b.fst ^ 3 + b.snd ^ 3, b.fst)

/-- Definitional unfolding of `cubicAdmissibleLe`. -/
theorem cubicAdmissibleLe_def (a b : NonemptyInterval ℝ) :
    cubicAdmissibleLe a b =
      pairLexLe (a.fst ^ 3 + a.snd ^ 3, a.fst) (b.fst ^ 3 + b.snd ^ 3, b.fst) := rfl

/-- Characterization of `cubicAdmissibleLe` via `pairLexLe`. -/
@[simp, grind =]
theorem cubicAdmissibleLe_iff {a b : NonemptyInterval ℝ} :
    cubicAdmissibleLe a b ↔
      pairLexLe (a.fst ^ 3 + a.snd ^ 3, a.fst) (b.fst ^ 3 + b.snd ^ 3, b.fst) := Iff.rfl

/-- Total-order instance for `cubicAdmissibleLe`. -/
instance instIsLinearOrderCubicAdmissibleLe :
    IsLinearOrder (NonemptyInterval ℝ) cubicAdmissibleLe := by
  refine InvImage.isLinearOrder (r := pairLexLe)
    (f := fun a : NonemptyInterval ℝ ↦ (a.fst ^ 3 + a.snd ^ 3, a.fst)) ?_
  intro a b h
  rcases Prod.mk.inj h with ⟨hcub, hfst⟩
  have hsnd3 : a.snd ^ 3 = b.snd ^ 3 := by rw [hfst] at hcub; linarith
  have hsnd : a.snd = b.snd := (Odd.strictMono_pow (R := ℝ) (by decide : Odd 3)).injective hsnd3
  ext <;> [exact hfst; exact hsnd]

/-- Admissible-order instance for `cubicAdmissibleLe`. -/
instance instIsAdmissibleOrderCubicAdmissibleLe : IsAdmissibleOrder cubicAdmissibleLe where
  of_latticeLe a b hab := by
    rcases latticeLe_iff.mp hab with ⟨h1, h2⟩
    have hmono := (Odd.strictMono_pow (R := ℝ) (by decide : Odd 3)).monotone
    have hsum : a.fst ^ 3 + a.snd ^ 3 ≤ b.fst ^ 3 + b.snd ^ 3 := add_le_add (hmono h1) (hmono h2)
    rw [cubicAdmissibleLe_iff, pairLexLe_iff]
    exact hsum.lt_or_eq.elim .inl fun heq ↦ .inr ⟨heq, h1⟩

/-- `cubicAdmissibleLe` is a continuously generated admissible order on `NonemptyInterval ℝ`. -/
theorem isGeneratedAdmissibleOrder_cubicAdmissibleLe :
    IsGeneratedAdmissibleOrder cubicAdmissibleLe :=
  isGeneratedAdmissibleOrder_iff.mpr
    ⟨inferInstance, fun p ↦ p.1 ^ 3 + p.2 ^ 3, Prod.fst,
      (continuous_fst.pow 3).add (continuous_snd.pow 3), continuous_fst,
      fun _ _ _ _ _ _ ↦ Iff.rfl⟩

private def cubicTag {n : ℕ} (m : ℕ) (j : Fin n) : ℕ :=
  if (j : ℕ) < m - 1 then 0
  else if (j : ℕ) = m - 1 then 1
  else if (j : ℕ) = m then 2
  else 3

private lemma cubicTag_mono {n m : ℕ} {i j : Fin n} (hij : i ≤ j) :
    cubicTag m i ≤ cubicTag m j := by
  have hij' : (i : ℕ) ≤ (j : ℕ) := hij
  unfold cubicTag
  split_ifs <;> omega

private def cubicStageVal (mid : NonemptyInterval ℝ) : ℕ → NonemptyInterval ℝ
  | 0 => ⟨(0, 0), by norm_num⟩
  | 1 => mid
  | 2 => ⟨(0, 1), by norm_num⟩
  | _ => ⟨(1, 1), by norm_num⟩

private lemma cubicAdmissibleLe_cubicStageVal {mid : NonemptyInterval ℝ}
    (h0 : 0 < mid.fst ^ 3 + mid.snd ^ 3) (h1 : mid.fst ^ 3 + mid.snd ^ 3 < 1)
    {s t : ℕ} (hst : s ≤ t) (ht : t ≤ 3) :
    cubicAdmissibleLe (cubicStageVal mid s) (cubicStageVal mid t) := by
  rcases eq_or_lt_of_le hst with rfl | hlt
  · exact refl_of cubicAdmissibleLe _
  · rw [cubicAdmissibleLe_iff, pairLexLe_iff]
    left
    have hs : s = 0 ∨ s = 1 ∨ s = 2 := by omega
    have ht' : t = 1 ∨ t = 2 ∨ t = 3 := by omega
    rcases hs with rfl | rfl | rfl <;> rcases ht' with rfl | rfl | rfl <;> try omega
    · simp only [cubicStageVal]; norm_num; linarith
    · simp only [cubicStageVal]; norm_num
    · simp only [cubicStageVal]; norm_num
    · simp only [cubicStageVal]; norm_num; linarith
    · simp only [cubicStageVal]; norm_num; linarith
    · simp only [cubicStageVal]; norm_num

/-- For every nonzero even arity `n`, `onticMedian cubicAdmissibleLe` is not
`cubicAdmissibleLe`-increasing (witnessed even on subintervals of `[0, 1]`). -/
theorem not_isOrderIncreasing_onticMedian_cubicAdmissibleLe_of_even {n : ℕ} [NeZero n]
    (hn : Even n) : ¬ IsOrderIncreasing cubicAdmissibleLe
      (onticMedian cubicAdmissibleLe (n := n)) := by
  intro hinc
  rcases hn with ⟨m, hm⟩
  have hn2 : n = 2 * m := by omega
  have hm1 : 1 ≤ m := by have := NeZero.pos n; omega
  let u₁ : NonemptyInterval ℝ := ⟨(0, 5 / 8), by norm_num⟩
  let v₁ : NonemptyInterval ℝ := ⟨(1 / 2, 1 / 2), by norm_num⟩
  let a : Fin n → NonemptyInterval ℝ := fun j ↦ cubicStageVal u₁ (cubicTag m j)
  let i₀ : Fin n := ⟨m - 1, by omega⟩
  have htag_i₀ : cubicTag m i₀ = 1 := by simp [cubicTag, i₀]
  have hai₀ : a i₀ = u₁ := by
    change cubicStageVal u₁ (cubicTag m i₀) = u₁
    rw [htag_i₀]; rfl
  have hupd : Function.update a i₀ v₁ = fun j ↦ cubicStageVal v₁ (cubicTag m j) := by
    ext j : 1
    by_cases hj : j = i₀
    · subst hj
      simp [htag_i₀, cubicStageVal]
    · have hjne : (j : ℕ) ≠ m - 1 := fun heq ↦ hj (Fin.ext heq)
      rw [Function.update_of_ne hj]
      change cubicStageVal u₁ (cubicTag m j) = cubicStageVal v₁ (cubicTag m j)
      unfold cubicTag
      split_ifs <;> rfl
  have hrel : cubicAdmissibleLe (a i₀) v₁ := by
    rw [hai₀, cubicAdmissibleLe_iff, pairLexLe_iff]
    left; norm_num [u₁, v₁]
  have hmed_le := isOrderIncreasing_iff.mp hinc a i₀ v₁ hrel
  rw [hupd] at hmed_le
  let b : Fin n → NonemptyInterval ℝ := fun j ↦ cubicStageVal v₁ (cubicTag m j)
  have htag_le : ∀ j : Fin n, cubicTag m j ≤ 3 := by
    intro j; unfold cubicTag; split_ifs <;> omega
  have ha_sort : ∀ i j : Fin n, i ≤ j → cubicAdmissibleLe (a i) (a j) := fun i j hij ↦
    cubicAdmissibleLe_cubicStageVal (by norm_num [u₁]) (by norm_num [u₁])
      (cubicTag_mono hij) (htag_le j)
  have hb_sort : ∀ i j : Fin n, i ≤ j → cubicAdmissibleLe (b i) (b j) := fun i j hij ↦
    cubicAdmissibleLe_cubicStageVal (by norm_num [v₁]) (by norm_num [v₁])
      (cubicTag_mono hij) (htag_le j)
  have ha_med := onticMedian_of_even_sorted cubicAdmissibleLe hn2 a
    (σ := Equiv.refl (Fin n)) (fun i j hij ↦ ha_sort i j hij)
  have hb_med := onticMedian_of_even_sorted cubicAdmissibleLe hn2 b
    (σ := Equiv.refl (Fin n)) (fun i j hij ↦ hb_sort i j hij)
  have ha_k1 : a ⟨m - 1, by have := NeZero.pos n; omega⟩ = u₁ := hai₀
  have hb_k1 : b ⟨m - 1, by have := NeZero.pos n; omega⟩ = v₁ := by
    change cubicStageVal v₁ (cubicTag m ⟨m - 1, _⟩) = v₁
    have htag : cubicTag m (⟨m - 1, by have := NeZero.pos n; omega⟩ : Fin n) = 1 := by
      simp [cubicTag]
    rw [htag]; rfl
  have ha_k2 : a ⟨m, by have := NeZero.pos n; omega⟩ = ⟨(0, 1), by norm_num⟩ := by
    change cubicStageVal u₁ (cubicTag m ⟨m, _⟩) = _
    have htag : cubicTag m (⟨m, by have := NeZero.pos n; omega⟩ : Fin n) = 2 := by
      dsimp [cubicTag]; split_ifs <;> omega
    rw [htag]; rfl
  have hb_k2 : b ⟨m, by have := NeZero.pos n; omega⟩ = ⟨(0, 1), by norm_num⟩ := by
    change cubicStageVal v₁ (cubicTag m ⟨m, _⟩) = _
    have htag : cubicTag m (⟨m, by have := NeZero.pos n; omega⟩ : Fin n) = 2 := by
      dsimp [cubicTag]; split_ifs <;> omega
    rw [htag]; rfl
  simp only [Equiv.refl_apply, ha_k1, ha_k2] at ha_med
  simp only [Equiv.refl_apply, hb_k1, hb_k2] at hb_med
  rw [cubicAdmissibleLe_iff, pairLexLe_iff, ha_med.1, ha_med.2, hb_med.1, hb_med.2] at hmed_le
  norm_num [u₁, v₁] at hmed_le

/-- For every nonzero even arity `n`, `onticMedian cubicAdmissibleLe` is not a
`cubicAdmissibleLe`-average. -/
theorem not_isIntervalAverage_onticMedian_cubicAdmissibleLe_of_even {n : ℕ} [NeZero n]
    (hn : Even n) : ¬ IsIntervalAverage cubicAdmissibleLe
      (onticMedian cubicAdmissibleLe (n := n)) :=
  fun h ↦ not_isOrderIncreasing_onticMedian_cubicAdmissibleLe_of_even hn
    (isIntervalAverage_iff.mp h).2

/-- For every total order `r` and every odd arity `n`, `onticMedian r` is `r`-increasing. -/
theorem isOrderIncreasing_onticMedian_of_odd
    (r : NonemptyInterval ℝ → NonemptyInterval ℝ → Prop) [IsLinearOrder (NonemptyInterval ℝ) r]
    {n : ℕ} [NeZero n] (hn : Odd n) :
    IsOrderIncreasing r (onticMedian r (n := n)) := by
  rw [isOrderIncreasing_iff_forall_rel]
  intro a b hab
  rcases exists_perm_sorted r a with ⟨σ, hσ, hσeq⟩
  rcases exists_perm_sorted r b with ⟨τ, hτ, hτeq⟩
  rw [onticMedian_of_odd_sorted r hn a hσ, onticMedian_of_odd_sorted r hn b hτ,
    ← hσeq, ← hτeq]
  exact sortedInterval_mono r hab _

/-- Sharp odd-arity repair: for every total order `r` on `NonemptyInterval ℝ` and every odd arity
`n`, `onticMedian r` is an `r`-average. -/
theorem isIntervalAverage_onticMedian_of_odd
    (r : NonemptyInterval ℝ → NonemptyInterval ℝ → Prop) [IsLinearOrder (NonemptyInterval ℝ) r]
    {n : ℕ} [NeZero n] (hn : Odd n) :
    IsIntervalAverage r (onticMedian r (n := n)) :=
  isIntervalAverage_iff.mpr ⟨isIdempotent_onticMedian r, isOrderIncreasing_onticMedian_of_odd r hn⟩

/-- If a total order `r` preserves arithmetic midpoints of compact real intervals, then
`onticMedian r` is `r`-increasing for every nonempty arity `n`. -/
theorem isOrderIncreasing_onticMedian_of_midpoint_mono
    (r : NonemptyInterval ℝ → NonemptyInterval ℝ → Prop) [IsLinearOrder (NonemptyInterval ℝ) r]
    (hmid : ∀ u₁ u₂ v₁ v₂ : NonemptyInterval ℝ,
      r u₁ u₂ → r v₁ v₂ → r (((2 : ℝ)⁻¹) • (u₁ + v₁)) (((2 : ℝ)⁻¹) • (u₂ + v₂)))
    {n : ℕ} [NeZero n] :
    IsOrderIncreasing r (onticMedian r (n := n)) := by
  rw [isOrderIncreasing_iff_forall_rel]
  intro a b hab
  rw [onticMedian_def, onticMedian_def]
  exact hmid _ _ _ _ (sortedInterval_mono r hab _) (sortedInterval_mono r hab _)

/-- If a total order `r` preserves arithmetic midpoints of compact real intervals, then
`onticMedian r` is an `r`-average for every nonempty arity `n`. -/
theorem isIntervalAverage_onticMedian_of_midpoint_mono
    (r : NonemptyInterval ℝ → NonemptyInterval ℝ → Prop) [IsLinearOrder (NonemptyInterval ℝ) r]
    (hmid : ∀ u₁ u₂ v₁ v₂ : NonemptyInterval ℝ,
      r u₁ u₂ → r v₁ v₂ → r (((2 : ℝ)⁻¹) • (u₁ + v₁)) (((2 : ℝ)⁻¹) • (u₂ + v₂)))
    {n : ℕ} [NeZero n] :
    IsIntervalAverage r (onticMedian r (n := n)) :=
  isIntervalAverage_iff.mpr
    ⟨isIdempotent_onticMedian r, isOrderIncreasing_onticMedian_of_midpoint_mono r hmid⟩

/-- Exact all-arity characterization: under a total order `r` on `NonemptyInterval ℝ`,
`onticMedian r` is an `r`-average across all nonempty arities `n` if and only if `r` preserves
interval midpoints. -/
theorem forall_isIntervalAverage_onticMedian_iff
    (r : NonemptyInterval ℝ → NonemptyInterval ℝ → Prop) [IsLinearOrder (NonemptyInterval ℝ) r] :
    (∀ (n : ℕ) [NeZero n], IsIntervalAverage r (onticMedian r (n := n))) ↔
      ∀ u₁ u₂ v₁ v₂ : NonemptyInterval ℝ,
        r u₁ u₂ → r v₁ v₂ → r (((2 : ℝ)⁻¹) • (u₁ + v₁)) (((2 : ℝ)⁻¹) • (u₂ + v₂)) := by
  refine ⟨fun hall u₁ u₂ v₁ v₂ hu hv ↦ ?_,
    fun hmid n _ ↦ isIntervalAverage_onticMedian_of_midpoint_mono r hmid⟩
  have h2 := isOrderIncreasing_iff_forall_rel.mp (isIntervalAverage_iff.mp (hall 2)).2
  have hrel : ∀ i : Fin 2, r (![u₁, v₁] i) (![u₂, v₂] i) := fun i ↦ by
    fin_cases i <;> [exact hu; exact hv]
  have hmed := h2 ![u₁, v₁] ![u₂, v₂] hrel
  rwa [onticMedian_fin_two r ![u₁, v₁], onticMedian_fin_two r ![u₂, v₂]] at hmed

private lemma alphaBetaLe_midpoint_mono (α β : ℝ) :
    ∀ u₁ u₂ v₁ v₂ : NonemptyInterval ℝ,
      alphaBetaLe α β u₁ u₂ → alphaBetaLe α β v₁ v₂ →
        alphaBetaLe α β (((2 : ℝ)⁻¹) • (u₁ + v₁)) (((2 : ℝ)⁻¹) • (u₂ + v₂)) := by
  intro u₁ u₂ v₁ v₂ hu hv
  have hk : ∀ (γ : ℝ) (x y : NonemptyInterval ℝ),
      atanassovK γ (((2 : ℝ)⁻¹) • (x + y)).fst (((2 : ℝ)⁻¹) • (x + y)).snd =
        (atanassovK γ x.fst x.snd + atanassovK γ y.fst y.snd) / 2 := by
    intro γ x y
    rw [fst_half_smul_add, snd_half_smul_add]
    have hdiv1 : (x.fst + y.fst) / 2 = 2⁻¹ * (x.fst + y.fst) := by ring
    have hdiv2 : (x.snd + y.snd) / 2 = 2⁻¹ * (x.snd + y.snd) := by ring
    rw [hdiv1, hdiv2, atanassovK_smul, atanassovK_add]
    ring
  rw [alphaBetaLe_iff, pairLexLe_iff] at hu hv ⊢
  rw [hk α u₁ v₁, hk α u₂ v₂, hk β u₁ v₁, hk β u₂ v₂]
  rcases hu with hu1 | ⟨hu1, hu2⟩ <;> rcases hv with hv1 | ⟨hv1, hv2⟩
  · exact .inl (by linarith)
  · exact .inl (by linarith)
  · exact .inl (by linarith)
  · exact .inr ⟨by linarith, by linarith⟩

/-- For any distinct real parameters `α ≠ β` and every nonempty arity `n`,
`onticMedian (alphaBetaLe α β)` is an `alphaBetaLe α β`-average. -/
theorem isIntervalAverage_onticMedian_alphaBetaLe {α β : ℝ} (hne : α ≠ β) {n : ℕ} [NeZero n] :
    let _ := isLinearOrder_alphaBetaLe hne
    IsIntervalAverage (alphaBetaLe α β) (onticMedian (alphaBetaLe α β) (n := n)) := by
  let _ := isLinearOrder_alphaBetaLe hne
  exact isIntervalAverage_onticMedian_of_midpoint_mono (alphaBetaLe α β)
    (alphaBetaLe_midpoint_mono α β)

/-- For every nonempty arity `n`, `onticMedian lex1Le` is a `lex1Le`-average. -/
theorem isIntervalAverage_onticMedian_lex1Le {n : ℕ} [NeZero n] :
    IsIntervalAverage lex1Le (onticMedian lex1Le (n := n)) := by
  refine isIntervalAverage_onticMedian_of_midpoint_mono lex1Le ?_
  rw [lex1Le_eq_alphaBetaLe zero_lt_one]
  exact alphaBetaLe_midpoint_mono 0 1

/-- For every nonempty arity `n`, `onticMedian lex2Le` is a `lex2Le`-average. -/
theorem isIntervalAverage_onticMedian_lex2Le {n : ℕ} [NeZero n] :
    IsIntervalAverage lex2Le (onticMedian lex2Le (n := n)) := by
  refine isIntervalAverage_onticMedian_of_midpoint_mono lex2Le ?_
  rw [lex2Le_eq_alphaBetaLe zero_lt_one]
  exact alphaBetaLe_midpoint_mono 1 0

/-- For every nonempty arity `n`, `onticMedian xuYagerLe` is a `xuYagerLe`-average. -/
theorem isIntervalAverage_onticMedian_xuYagerLe {n : ℕ} [NeZero n] :
    IsIntervalAverage xuYagerLe (onticMedian xuYagerLe (n := n)) := by
  refine isIntervalAverage_onticMedian_of_midpoint_mono xuYagerLe ?_
  rw [xuYagerLe_eq_alphaBetaLe (by norm_num : (1 : ℝ) / 2 < 1)]
  exact alphaBetaLe_midpoint_mono (1 / 2) 1

/-! ### Separable interval median and agreement on $\preceq_{Lo}$-chains -/

/-- Separable (epistemic) interval median $\mathrm{Median}^*$, whose lower and upper endpoints are
the central real medians $\mathrm{Me}(\underline{a}_1, \dots, \underline{a}_n)$ and
$\mathrm{Me}(\overline{a}_1, \dots, \overline{a}_n)$. -/
noncomputable def separableMedian {n : ℕ} [NeZero n]
    (a : Fin n → NonemptyInterval ℝ) : NonemptyInterval ℝ :=
  ⟨(realMedian (fun i ↦ (a i).fst), realMedian (fun i ↦ (a i).snd)), by
    simpa only [realMedian_apply] using
      ProbabilityTheory.centralSampleMedian_mono fun i ↦ (a i).fst_le_snd⟩

/-- Definitional unfolding of `separableMedian`. -/
theorem separableMedian_def {n : ℕ} [NeZero n] (a : Fin n → NonemptyInterval ℝ) :
    separableMedian a =
      ⟨(realMedian (fun i ↦ (a i).fst), realMedian (fun i ↦ (a i).snd)), by
        simpa only [realMedian_apply] using
          ProbabilityTheory.centralSampleMedian_mono fun i ↦ (a i).fst_le_snd⟩ := rfl

/-- Lower endpoint of `separableMedian`. -/
@[simp, grind =]
theorem fst_separableMedian {n : ℕ} [NeZero n] (a : Fin n → NonemptyInterval ℝ) :
    (separableMedian a).fst = realMedian (fun i ↦ (a i).fst) := rfl

/-- Upper endpoint of `separableMedian`. -/
@[simp, grind =]
theorem snd_separableMedian {n : ℕ} [NeZero n] (a : Fin n → NonemptyInterval ℝ) :
    (separableMedian a).snd = realMedian (fun i ↦ (a i).snd) := rfl

/-- `separableMedian` is separable with both lower and upper components equal to `realMedian`. -/
theorem isSeparableWith_separableMedian {n : ℕ} [NeZero n] :
    IsSeparableWith (separableMedian (n := n)) realMedian realMedian :=
  isSeparableWith_iff.mpr fun _ ↦ ⟨rfl, rfl⟩

/-- `separableMedian` is a separable interval operator. -/
theorem isSeparable_separableMedian {n : ℕ} [NeZero n] :
    IsSeparable (separableMedian (n := n)) :=
  isSeparable_iff.mpr ⟨realMedian, realMedian, isSeparableWith_separableMedian⟩

/-- Idempotency of `separableMedian` across all nonempty arities. -/
theorem isIdempotent_separableMedian {n : ℕ} [NeZero n] :
    IsIdempotent (separableMedian (n := n)) :=
  (isIdempotent_iff_components isSeparableWith_separableMedian).mpr
    ⟨isIdempotent_realMedian, isIdempotent_realMedian⟩

/-- Componentwise `latticeLe`-monotonicity of `separableMedian` across all nonempty arities. -/
theorem isOrderIncreasing_separableMedian_latticeLe {n : ℕ} [NeZero n] :
    IsOrderIncreasing latticeLe (separableMedian (n := n)) :=
  (isOrderIncreasing_latticeLe_iff_components isSeparableWith_separableMedian).mpr
    ⟨isOrderIncreasing_realMedian, isOrderIncreasing_realMedian⟩

/-- `separableMedian` is a `latticeLe`-average across all nonempty arities `n`. -/
theorem isIntervalAverage_separableMedian_latticeLe {n : ℕ} [NeZero n] :
    IsIntervalAverage latticeLe (separableMedian (n := n)) :=
  (isIntervalAverage_latticeLe_iff_components isSeparableWith_separableMedian).mpr
    ⟨isIntervalAverage_iff.mpr ⟨isIdempotent_realMedian, isOrderIncreasing_realMedian⟩,
      isIntervalAverage_iff.mpr ⟨isIdempotent_realMedian, isOrderIncreasing_realMedian⟩⟩

/-- Permutation invariance of `separableMedian`. -/
theorem separableMedian_comp_perm {n : ℕ} [NeZero n] (a : Fin n → NonemptyInterval ℝ)
    (σ : Equiv.Perm (Fin n)) : separableMedian (a ∘ σ) = separableMedian a := by
  ext
  · rw [fst_separableMedian, fst_separableMedian, realMedian_apply, realMedian_apply]
    exact ProbabilityTheory.centralSampleMedian_comp_perm (fun i ↦ (a i).fst) σ
  · rw [snd_separableMedian, snd_separableMedian, realMedian_apply, realMedian_apply]
    exact ProbabilityTheory.centralSampleMedian_comp_perm (fun i ↦ (a i).snd) σ

/-- Central chain median of an indexed sequence `s : Fin n → NonemptyInterval ℝ`, returning
`s ⟨n / 2, _⟩` for odd `n` and the midpoint of the two central entries for even `n`. -/
noncomputable def sortedChainMedian {n : ℕ} [NeZero n]
    (s : Fin n → NonemptyInterval ℝ) : NonemptyInterval ℝ :=
  ((2 : ℝ)⁻¹) • (s ⟨(n - 1) / 2, by have := NeZero.pos n; omega⟩ +
    s ⟨n / 2, by have := NeZero.pos n; omega⟩)

/-- Definitional unfolding of `sortedChainMedian`. -/
theorem sortedChainMedian_def {n : ℕ} [NeZero n] (s : Fin n → NonemptyInterval ℝ) :
    sortedChainMedian s =
      ((2 : ℝ)⁻¹) • (s ⟨(n - 1) / 2, by have := NeZero.pos n; omega⟩ +
        s ⟨n / 2, by have := NeZero.pos n; omega⟩) := rfl

/-- Lower endpoint of `sortedChainMedian`. -/
@[simp, grind =]
theorem fst_sortedChainMedian {n : ℕ} [NeZero n] (s : Fin n → NonemptyInterval ℝ) :
    (sortedChainMedian s).fst =
      ((s ⟨(n - 1) / 2, by have := NeZero.pos n; omega⟩).fst +
        (s ⟨n / 2, by have := NeZero.pos n; omega⟩).fst) / 2 :=
  fst_half_smul_add _ _

/-- Upper endpoint of `sortedChainMedian`. -/
@[simp, grind =]
theorem snd_sortedChainMedian {n : ℕ} [NeZero n] (s : Fin n → NonemptyInterval ℝ) :
    (sortedChainMedian s).snd =
      ((s ⟨(n - 1) / 2, by have := NeZero.pos n; omega⟩).snd +
        (s ⟨n / 2, by have := NeZero.pos n; omega⟩).snd) / 2 :=
  snd_half_smul_add _ _

private lemma orderStatistic_eq_of_monotone_perm {n : ℕ} (x : Fin n → ℝ)
    {σ : Equiv.Perm (Fin n)} (hσ : Monotone (x ∘ σ)) (k : Fin n) :
    TauCeti.orderStatistic k x = x (σ k) := by
  rw [TauCeti.orderStatistic_def]
  exact congrFun (Tuple.unique_monotone (Tuple.monotone_sort x) hσ) k

/-- Whenever a permutation `σ` orders `a` into a `latticeLe`-chain, `sortedChainMedian (a ∘ σ)`
coincides with `separableMedian a` (for both odd and even nonempty arities `n`). -/
theorem sortedChainMedian_eq_separableMedian {n : ℕ} [NeZero n]
    (a : Fin n → NonemptyInterval ℝ) {σ : Equiv.Perm (Fin n)}
    (hσ : ∀ i j : Fin n, i ≤ j → latticeLe (a (σ i)) (a (σ j))) :
    sortedChainMedian (a ∘ σ) = separableMedian a := by
  have hfst : Monotone ((fun i ↦ (a i).fst) ∘ σ) := fun i j hij ↦
    (latticeLe_iff.mp (hσ i j hij)).1
  have hsnd : Monotone ((fun i ↦ (a i).snd) ∘ σ) := fun i j hij ↦
    (latticeLe_iff.mp (hσ i j hij)).2
  ext
  · rw [fst_sortedChainMedian, fst_separableMedian, realMedian_apply,
      ProbabilityTheory.centralSampleMedian_def,
      orderStatistic_eq_of_monotone_perm _ hfst,
      orderStatistic_eq_of_monotone_perm _ hfst]
    rfl
  · rw [snd_sortedChainMedian, snd_separableMedian, realMedian_apply,
      ProbabilityTheory.centralSampleMedian_def,
      orderStatistic_eq_of_monotone_perm _ hsnd,
      orderStatistic_eq_of_monotone_perm _ hsnd]
    rfl

/-- Under any admissible interval order `r`, whenever the input tuple `a` forms a `latticeLe`-chain
up to permutation, `onticMedian r a` coincides with `separableMedian a`. -/
theorem onticMedian_eq_separableMedian_of_latticeLe_chain
    (r : NonemptyInterval ℝ → NonemptyInterval ℝ → Prop) [IsAdmissibleOrder r]
    {n : ℕ} [NeZero n] (a : Fin n → NonemptyInterval ℝ)
    (hchain : ∃ σ : Equiv.Perm (Fin n), ∀ i j : Fin n, i ≤ j → latticeLe (a (σ i)) (a (σ j))) :
    onticMedian r a = separableMedian a := by
  rcases hchain with ⟨σ, hσ⟩
  have hσr : ∀ i j : Fin n, i ≤ j → r (a (σ i)) (a (σ j)) :=
    fun i j hij ↦ IsAdmissibleOrder.of_latticeLe (hσ i j hij)
  rw [onticMedian_def, sortedInterval_eq_of_perm r hσr, sortedInterval_eq_of_perm r hσr,
    ← sortedChainMedian_eq_separableMedian a hσ, sortedChainMedian_def]
  rfl

/-! ### Separable median vs. $\preceq_{\alpha,\beta}$: binary agreement and failure for $n \ge 3$ -/

/-- For `n = 2`, `separableMedian a` equals the arithmetic midpoint of `a 0` and `a 1`. -/
theorem separableMedian_fin_two (a : Fin 2 → NonemptyInterval ℝ) :
    separableMedian a = ((2 : ℝ)⁻¹) • (a 0 + a 1) := by
  have hfst : (fun i : Fin 2 ↦ (a i).fst) = ![(a 0).fst, (a 1).fst] := by
    ext i; fin_cases i <;> rfl
  have hsnd : (fun i : Fin 2 ↦ (a i).snd) = ![(a 0).snd, (a 1).snd] := by
    ext i; fin_cases i <;> rfl
  ext
  · rw [fst_separableMedian, fst_half_smul_add, realMedian_apply, hfst,
      ProbabilityTheory.centralSampleMedian_fin_two]
  · rw [snd_separableMedian, snd_half_smul_add, realMedian_apply, hsnd,
      ProbabilityTheory.centralSampleMedian_fin_two]

/-- Sharpness of `3 ≤ n`: for arities `n ≤ 2` (`n = 1` or `n = 2`) and any `α ≠ β`,
`separableMedian` IS an `alphaBetaLe α β`-average. -/
theorem isIntervalAverage_separableMedian_alphaBetaLe_of_le_two {n : ℕ} [NeZero n] (hn : n ≤ 2)
    {α β : ℝ} (hne : α ≠ β) :
    IsIntervalAverage (alphaBetaLe α β) (separableMedian (n := n)) := by
  have h12 : n = 1 ∨ n = 2 := by have := NeZero.pos n; omega
  revert ‹NeZero n›
  rcases h12 with rfl | rfl <;> intro _
  · refine isIntervalAverage_iff.mpr ⟨isIdempotent_separableMedian, ?_⟩
    let _ := isLinearOrder_alphaBetaLe hne
    rw [isOrderIncreasing_iff_forall_rel]
    intro a b hab
    have hsep : ∀ x : Fin 1 → NonemptyInterval ℝ, separableMedian x = x 0 := fun x ↦ by
      have hx : x = fun _ ↦ x 0 := by ext i : 1; fin_cases i; rfl
      conv_lhs => rw [hx]
      exact isIdempotent_iff.mp isIdempotent_separableMedian (x 0)
    rw [hsep a, hsep b]
    exact hab 0
  · let _ := isLinearOrder_alphaBetaLe hne
    have heq : (separableMedian (n := 2)) = onticMedian (alphaBetaLe α β) (n := 2) := by
      ext a : 1
      rw [separableMedian_fin_two, onticMedian_fin_two]
    rw [heq]
    exact isIntervalAverage_onticMedian_alphaBetaLe hne

private lemma realMedian_three_mid {x₀ x₁ x₂ : ℝ} (h01 : x₀ ≤ x₁) (h12 : x₁ ≤ x₂) :
    realMedian ![x₀, x₁, x₂] = x₁ := by
  have hmono : Monotone (![x₀, x₁, x₂] ∘ Equiv.refl (Fin 3)) := by
    intro i j hij
    fin_cases i <;> fin_cases j <;>
      first | exact absurd hij (by decide) | exact le_rfl | exact h01 | exact h12 |
        exact h01.trans h12
  rw [realMedian_apply, ProbabilityTheory.centralSampleMedian_two_mul_add_one 1 ![x₀, x₁, x₂]]
  exact orderStatistic_eq_of_monotone_perm ![x₀, x₁, x₂] hmono 1

private lemma realMedian_three_swap01 (x₀ x₁ x₂ : ℝ) :
    realMedian ![x₁, x₀, x₂] = realMedian ![x₀, x₁, x₂] := by
  have hp : (![x₁, x₀, x₂] : Fin 3 → ℝ) = ![x₀, x₁, x₂] ∘ Equiv.swap 0 1 := by
    ext i; fin_cases i <;> rfl
  rw [hp, realMedian_apply, realMedian_apply, ProbabilityTheory.centralSampleMedian_comp_perm]

private lemma realMedian_three_swap12 (x₀ x₁ x₂ : ℝ) :
    realMedian ![x₀, x₂, x₁] = realMedian ![x₀, x₁, x₂] := by
  have hp : (![x₀, x₂, x₁] : Fin 3 → ℝ) = ![x₀, x₁, x₂] ∘ Equiv.swap 1 2 := by
    ext i; fin_cases i <;> rfl
  rw [hp, realMedian_apply, realMedian_apply, ProbabilityTheory.centralSampleMedian_comp_perm]

private lemma realMedian_three_left {x₀ x₁ x₂ : ℝ} (h10 : x₁ ≤ x₀) (h02 : x₀ ≤ x₂) :
    realMedian ![x₀, x₁, x₂] = x₀ := by
  rw [← realMedian_three_swap01, realMedian_three_mid h10 h02]

private lemma realMedian_three_right {x₀ x₁ x₂ : ℝ} (h02 : x₀ ≤ x₂) (h21 : x₂ ≤ x₁) :
    realMedian ![x₀, x₁, x₂] = x₂ := by
  rw [← realMedian_three_swap12, realMedian_three_mid h02 h21]

private lemma fst_separableMedian_three (u₀ u₁ u₂ : NonemptyInterval ℝ) :
    (separableMedian ![u₀, u₁, u₂]).fst = realMedian ![u₀.fst, u₁.fst, u₂.fst] := by
  have h : (fun i : Fin 3 ↦ (![u₀, u₁, u₂] i).fst) = ![u₀.fst, u₁.fst, u₂.fst] := by
    ext i; fin_cases i <;> rfl
  rw [fst_separableMedian, h]

private lemma snd_separableMedian_three (u₀ u₁ u₂ : NonemptyInterval ℝ) :
    (separableMedian ![u₀, u₁, u₂]).snd = realMedian ![u₀.snd, u₁.snd, u₂.snd] := by
  have h : (fun i : Fin 3 ↦ (![u₀, u₁, u₂] i).snd) = ![u₀.snd, u₁.snd, u₂.snd] := by
    ext i; fin_cases i <;> rfl
  rw [snd_separableMedian, h]

private lemma realMedian_three_bounds (r₀ r₁ r₂ : ℝ) :
    min r₀ r₂ ≤ realMedian ![r₀, r₁, r₂] ∧ realMedian ![r₀, r₁, r₂] ≤ max r₀ r₂ := by
  rw [realMedian_apply, ProbabilityTheory.centralSampleMedian_two_mul_add_one 1 ![r₀, r₁, r₂]]
  refine ⟨?_, ?_⟩
  · refine not_lt.mp fun hlt ↦ ?_
    rw [TauCeti.orderStatistic_lt_iff] at hlt
    change 1 < (Finset.univ.filter fun i : Fin 3 ↦ ![r₀, r₁, r₂] i < min r₀ r₂).card at hlt
    have hsub : (Finset.univ.filter fun i : Fin 3 ↦ ![r₀, r₁, r₂] i < min r₀ r₂) ⊆ {1} := by
      intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton] at hi ⊢
      fin_cases i
      · exact absurd hi (not_lt.mpr (min_le_left r₀ r₂))
      · rfl
      · exact absurd hi (not_lt.mpr (min_le_right r₀ r₂))
    have hcard : (Finset.univ.filter fun i : Fin 3 ↦ ![r₀, r₁, r₂] i < min r₀ r₂).card ≤ 1 := by
      simpa using Finset.card_le_card hsub
    omega
  · rw [TauCeti.orderStatistic_le_iff]
    change 1 < (Finset.univ.filter fun i : Fin 3 ↦ ![r₀, r₁, r₂] i ≤ max r₀ r₂).card
    have hsub : ({0, 2} : Finset (Fin 3)) ⊆
        Finset.univ.filter fun i : Fin 3 ↦ ![r₀, r₁, r₂] i ≤ max r₀ r₂ := by
      intro i hi
      simp only [Finset.mem_insert, Finset.mem_singleton] at hi
      rcases hi with rfl | rfl
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_max_left r₀ r₂⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_max_right r₀ r₂⟩
    have hcard := Finset.card_le_card hsub
    have hpair : ({0, 2} : Finset (Fin 3)).card = 2 := by decide
    omega

private lemma realMedian_four_sorted {x₀ x₁ x₂ x₃ : ℝ}
    (h01 : x₀ ≤ x₁) (h12 : x₁ ≤ x₂) (h23 : x₂ ≤ x₃) :
    realMedian ![x₀, x₁, x₂, x₃] = (x₁ + x₂) / 2 := by
  have hmono : Monotone (![x₀, x₁, x₂, x₃] ∘ Equiv.refl (Fin 4)) := by
    intro i j hij
    fin_cases i <;> fin_cases j <;>
      first | exact absurd hij (by decide) | exact le_rfl | (dsimp; linarith)
  rw [realMedian_apply, ProbabilityTheory.centralSampleMedian_two_mul 2 ![x₀, x₁, x₂, x₃]]
  have h1 := orderStatistic_eq_of_monotone_perm ![x₀, x₁, x₂, x₃] hmono 1
  have h2 := orderStatistic_eq_of_monotone_perm ![x₀, x₁, x₂, x₃] hmono 2
  exact congrArg₂ (fun u v ↦ (u + v) / 2) h1 h2

private lemma realMedian_four_swap01 (x₀ x₁ x₂ x₃ : ℝ) :
    realMedian ![x₁, x₀, x₂, x₃] = realMedian ![x₀, x₁, x₂, x₃] := by
  have hp : (![x₁, x₀, x₂, x₃] : Fin 4 → ℝ) = ![x₀, x₁, x₂, x₃] ∘ Equiv.swap 0 1 := by
    ext i; fin_cases i <;> rfl
  rw [hp, realMedian_apply, realMedian_apply, ProbabilityTheory.centralSampleMedian_comp_perm]

private lemma realMedian_four_swap12 (x₀ x₁ x₂ x₃ : ℝ) :
    realMedian ![x₀, x₂, x₁, x₃] = realMedian ![x₀, x₁, x₂, x₃] := by
  have hp : (![x₀, x₂, x₁, x₃] : Fin 4 → ℝ) = ![x₀, x₁, x₂, x₃] ∘ Equiv.swap 1 2 := by
    ext i; fin_cases i <;> rfl
  rw [hp, realMedian_apply, realMedian_apply, ProbabilityTheory.centralSampleMedian_comp_perm]

private lemma realMedian_four_swap23 (x₀ x₁ x₂ x₃ : ℝ) :
    realMedian ![x₀, x₁, x₃, x₂] = realMedian ![x₀, x₁, x₂, x₃] := by
  have hp : (![x₀, x₁, x₃, x₂] : Fin 4 → ℝ) = ![x₀, x₁, x₂, x₃] ∘ Equiv.swap 2 3 := by
    ext i; fin_cases i <;> rfl
  rw [hp, realMedian_apply, realMedian_apply, ProbabilityTheory.centralSampleMedian_comp_perm]

private lemma realMedian_four_append_of_le {r₀ r₂ : ℝ} (h₀₂ : r₀ ≤ r₂) (r₁' : ℝ) {m : ℝ}
    (hm₀ : r₀ ≤ m) (hm₂ : m ≤ r₂) :
    realMedian ![r₀, r₁', r₂, m] = (realMedian ![r₀, r₁', r₂] + m) / 2 := by
  rcases le_total r₁' r₀ with h10 | h01
  · rw [realMedian_three_left h10 h₀₂, ← realMedian_four_swap01, ← realMedian_four_swap23,
      realMedian_four_sorted h10 hm₀ hm₂]
  · rcases le_total r₁' r₂ with h12 | h21
    · rw [realMedian_three_mid h01 h12]
      rcases le_total r₁' m with h1m | hm1
      · rw [← realMedian_four_swap23, realMedian_four_sorted h01 h1m hm₂]
      · rw [← realMedian_four_swap23, ← realMedian_four_swap12,
          realMedian_four_sorted hm₀ hm1 h12, add_comm]
    · rw [realMedian_three_right h₀₂ h21, ← realMedian_four_swap12, ← realMedian_four_swap23,
        ← realMedian_four_swap12, realMedian_four_sorted hm₀ hm₂ h21, add_comm]

private lemma realMedian_four_append (r₀ r₁' r₂ : ℝ) {m : ℝ}
    (hm₀ : min r₀ r₂ ≤ m) (hm₂ : m ≤ max r₀ r₂) :
    realMedian ![r₀, r₁', r₂, m] = (realMedian ![r₀, r₁', r₂] + m) / 2 := by
  rcases le_total r₀ r₂ with h₀₂ | h₂₀
  · rw [min_eq_left h₀₂] at hm₀
    rw [max_eq_right h₀₂] at hm₂
    exact realMedian_four_append_of_le h₀₂ r₁' hm₀ hm₂
  · rw [min_eq_right h₂₀] at hm₀
    rw [max_eq_left h₂₀] at hm₂
    have hp3 : (![r₂, r₁', r₀] : Fin 3 → ℝ) = ![r₀, r₁', r₂] ∘ Equiv.swap 0 2 := by
      ext i; fin_cases i <;> rfl
    have hp4 : (![r₂, r₁', r₀, m] : Fin 4 → ℝ) = ![r₀, r₁', r₂, m] ∘ Equiv.swap 0 2 := by
      ext i; fin_cases i <;> rfl
    have h3 : realMedian ![r₂, r₁', r₀] = realMedian ![r₀, r₁', r₂] := by
      rw [hp3, realMedian_apply, realMedian_apply, ProbabilityTheory.centralSampleMedian_comp_perm]
    have h4 : realMedian ![r₂, r₁', r₀, m] = realMedian ![r₀, r₁', r₂, m] := by
      rw [hp4, realMedian_apply, realMedian_apply, ProbabilityTheory.centralSampleMedian_comp_perm]
    rw [← h3, ← h4]
    exact realMedian_four_append_of_le h₂₀ r₁' hm₀ hm₂

private def inUnitBox (u : NonemptyInterval ℝ) : Prop := 0 ≤ u.fst ∧ u.snd ≤ 1

private lemma separableMedian_inUnitBox {n : ℕ} [NeZero n] {a : Fin n → NonemptyInterval ℝ}
    (ha : ∀ i, inUnitBox (a i)) : inUnitBox (separableMedian a) := by
  refine ⟨?_, ?_⟩
  · rw [fst_separableMedian, realMedian_apply]
    exact ProbabilityTheory.le_centralSampleMedian_of_forall_le fun i ↦ (ha i).1
  · rw [snd_separableMedian, realMedian_apply]
    exact ProbabilityTheory.centralSampleMedian_le_of_forall_le fun i ↦ (ha i).2

private lemma exists_fin3_counterexample_alphaBetaLe {α β : ℝ}
    (hα : α ∈ Set.Icc 0 1) (hβ : β ∈ Set.Icc 0 1) (hne : α ≠ β) :
    ∃ (u₀ a b u₂ : NonemptyInterval ℝ),
      inUnitBox u₀ ∧ inUnitBox a ∧ inUnitBox b ∧ inUnitBox u₂ ∧
        alphaBetaLe α β a b ∧
        ¬ alphaBetaLe α β (separableMedian ![u₀, a, u₂]) (separableMedian ![u₀, b, u₂]) := by
  rcases hα with ⟨hα0, hα1⟩
  rcases hβ with ⟨hβ0, hβ1⟩
  rcases eq_or_lt_of_le hα0 with rfl | hαpos
  · have hβpos : 0 < β := lt_of_le_of_ne hβ0 hne
    let u₀ : NonemptyInterval ℝ := ⟨(0, 0.4), by norm_num⟩
    let a : NonemptyInterval ℝ := ⟨(0.2, 0.7), by norm_num⟩
    let b : NonemptyInterval ℝ := ⟨(0.3, 0.5), by norm_num⟩
    let u₂ : NonemptyInterval ℝ := ⟨(0.2, 0.6), by norm_num⟩
    refine ⟨u₀, a, b, u₂, by norm_num [inUnitBox, u₀], by norm_num [inUnitBox, a],
      by norm_num [inUnitBox, b], by norm_num [inUnitBox, u₂], ?_, ?_⟩
    · rw [← lex1Le_eq_alphaBetaLe hβpos, lex1Le_iff]
      left; norm_num [a, b]
    · rw [← lex1Le_eq_alphaBetaLe hβpos, lex1Le_iff,
        fst_separableMedian_three, snd_separableMedian_three,
        fst_separableMedian_three, snd_separableMedian_three,
        realMedian_three_mid (by norm_num [u₀, a]) (by norm_num [a, u₂]),
        realMedian_three_right (by norm_num [u₀, u₂]) (by norm_num [u₂, a]),
        realMedian_three_right (by norm_num [u₀, u₂]) (by norm_num [u₂, b]),
        realMedian_three_mid (by norm_num [u₀, b]) (by norm_num [b, u₂])]
      norm_num [a, b, u₂]
  · rcases eq_or_lt_of_le hα1 with rfl | hαlt1
    · have hβlt1 : β < 1 := lt_of_le_of_ne hβ1 hne.symm
      let u₀ : NonemptyInterval ℝ := ⟨(0, 0.2), by norm_num⟩
      let a : NonemptyInterval ℝ := ⟨(0.3, 0.6), by norm_num⟩
      let b : NonemptyInterval ℝ := ⟨(0.2, 0.7), by norm_num⟩
      let u₂ : NonemptyInterval ℝ := ⟨(0.4, 0.5), by norm_num⟩
      refine ⟨u₀, a, b, u₂, by norm_num [inUnitBox, u₀], by norm_num [inUnitBox, a],
        by norm_num [inUnitBox, b], by norm_num [inUnitBox, u₂], ?_, ?_⟩
      · rw [← lex2Le_eq_alphaBetaLe hβlt1, lex2Le_iff]
        left; norm_num [a, b]
      · have hma1 : (separableMedian ![u₀, a, u₂]).fst = 0.3 := by
          rw [fst_separableMedian_three,
            realMedian_three_mid (by norm_num [u₀, a]) (by norm_num [a, u₂])]
        have hma2 : (separableMedian ![u₀, a, u₂]).snd = 0.5 := by
          rw [snd_separableMedian_three,
            realMedian_three_right (by norm_num [u₀, u₂]) (by norm_num [u₂, a])]
        have hmb1 : (separableMedian ![u₀, b, u₂]).fst = 0.2 := by
          rw [fst_separableMedian_three,
            realMedian_three_mid (by norm_num [u₀, b]) (by norm_num [b, u₂])]
        have hmb2 : (separableMedian ![u₀, b, u₂]).snd = 0.5 := by
          rw [snd_separableMedian_three,
            realMedian_three_right (by norm_num [u₀, u₂]) (by norm_num [u₂, b])]
        rw [← lex2Le_eq_alphaBetaLe hβlt1, lex2Le_iff, hma1, hma2, hmb1, hmb2]
        norm_num
    · rcases lt_or_gt_of_ne hne with hαβ | hβα
      · let u₀ : NonemptyInterval ℝ := ⟨(0, 0), by norm_num⟩
        let a : NonemptyInterval ℝ := ⟨(α, α), le_rfl⟩
        let b : NonemptyInterval ℝ := ⟨(0, 1), by norm_num⟩
        let u₂ : NonemptyInterval ℝ := ⟨(α, (1 + α) / 2), by linarith⟩
        refine ⟨u₀, a, b, u₂, ⟨le_rfl, zero_le_one⟩, ⟨hαpos.le, hαlt1.le⟩,
          ⟨le_rfl, le_rfl⟩, ⟨hαpos.le, show (1 + α) / 2 ≤ 1 by linarith⟩, ?_, ?_⟩
        · rw [alphaBetaLe_iff, pairLexLe_iff]
          right
          simp only [atanassovK_apply, a, b]
          exact ⟨by ring, by linarith⟩
        · have hma1 : (separableMedian ![u₀, a, u₂]).fst = α := by
            rw [fst_separableMedian_three]
            exact realMedian_three_mid (show 0 ≤ α from hαpos.le) (show α ≤ α from le_rfl)
          have hma2 : (separableMedian ![u₀, a, u₂]).snd = α := by
            rw [snd_separableMedian_three]
            exact realMedian_three_mid (show 0 ≤ α from hαpos.le)
              (show α ≤ (1 + α) / 2 by linarith)
          have hmb1 : (separableMedian ![u₀, b, u₂]).fst = 0 := by
            rw [fst_separableMedian_three]
            exact realMedian_three_mid (show (0 : ℝ) ≤ 0 from le_rfl)
              (show 0 ≤ α from hαpos.le)
          have hmb2 : (separableMedian ![u₀, b, u₂]).snd = (1 + α) / 2 := by
            rw [snd_separableMedian_three]
            exact realMedian_three_right (show 0 ≤ (1 + α) / 2 by linarith)
              (show (1 + α) / 2 ≤ 1 by linarith)
          rw [alphaBetaLe_iff, pairLexLe_iff, hma1, hma2, hmb1, hmb2]
          simp only [atanassovK_apply]
          rintro (hlt | ⟨heq, -⟩) <;> nlinarith
      · let u₀ : NonemptyInterval ℝ := ⟨(α / 2, α), by linarith⟩
        let a : NonemptyInterval ℝ := ⟨(0, 1), by norm_num⟩
        let b : NonemptyInterval ℝ := ⟨(α, α), le_rfl⟩
        let u₂ : NonemptyInterval ℝ := ⟨(1, 1), le_rfl⟩
        refine ⟨u₀, a, b, u₂, ⟨show 0 ≤ α / 2 by linarith, hαlt1.le⟩, ⟨le_rfl, le_rfl⟩,
          ⟨hαpos.le, hαlt1.le⟩, ⟨zero_le_one, le_rfl⟩, ?_, ?_⟩
        · rw [alphaBetaLe_iff, pairLexLe_iff]
          right
          simp only [atanassovK_apply, a, b]
          exact ⟨by ring, by linarith⟩
        · have hma1 : (separableMedian ![u₀, a, u₂]).fst = α / 2 := by
            rw [fst_separableMedian_three]
            exact realMedian_three_left (show 0 ≤ α / 2 by linarith)
              (show α / 2 ≤ 1 by linarith)
          have hma2 : (separableMedian ![u₀, a, u₂]).snd = 1 := by
            rw [snd_separableMedian_three]
            exact realMedian_three_mid (show α ≤ 1 from hαlt1.le)
              (show (1 : ℝ) ≤ 1 from le_rfl)
          have hmb1 : (separableMedian ![u₀, b, u₂]).fst = α := by
            rw [fst_separableMedian_three]
            exact realMedian_three_mid (show α / 2 ≤ α by linarith)
              (show α ≤ 1 from hαlt1.le)
          have hmb2 : (separableMedian ![u₀, b, u₂]).snd = α := by
            rw [snd_separableMedian_three]
            exact realMedian_three_mid (show α ≤ α from le_rfl)
              (show α ≤ 1 from hαlt1.le)
          rw [alphaBetaLe_iff, pairLexLe_iff, hma1, hma2, hmb1, hmb2]
          simp only [atanassovK_apply]
          rintro (hlt | ⟨heq, -⟩) <;> nlinarith

private lemma not_alphaBetaLe_midpoint_of_not_alphaBetaLe {α β : ℝ}
    {u v : NonemptyInterval ℝ} (h : ¬ alphaBetaLe α β u v) :
    ¬ alphaBetaLe α β u (((2 : ℝ)⁻¹) • (v + u)) := by
  have hk : ∀ γ : ℝ,
      atanassovK γ (((2 : ℝ)⁻¹) • (v + u)).fst (((2 : ℝ)⁻¹) • (v + u)).snd =
        (atanassovK γ v.fst v.snd + atanassovK γ u.fst u.snd) / 2 := by
    intro γ
    rw [fst_half_smul_add, snd_half_smul_add]
    have h1 : (v.fst + u.fst) / 2 = 2⁻¹ * (v.fst + u.fst) := by ring
    have h2 : (v.snd + u.snd) / 2 = 2⁻¹ * (v.snd + u.snd) := by ring
    rw [h1, h2, atanassovK_smul, atanassovK_add]
    ring
  rw [alphaBetaLe_iff, pairLexLe_iff] at h ⊢
  rw [hk α, hk β]
  intro hmid
  apply h
  rcases hmid with hlt | ⟨heq, hle⟩
  · exact .inl (by linarith)
  · exact .inr ⟨by linarith, by linarith⟩

private lemma exists_fin4_counterexample_alphaBetaLe {α β : ℝ}
    (hα : α ∈ Set.Icc 0 1) (hβ : β ∈ Set.Icc 0 1) (hne : α ≠ β) :
    ∃ (x : Fin 4 → NonemptyInterval ℝ) (b : NonemptyInterval ℝ),
      (∀ i, inUnitBox (x i)) ∧ inUnitBox b ∧
        alphaBetaLe α β (x 1) b ∧
        ¬ alphaBetaLe α β (separableMedian x) (separableMedian (Function.update x 1 b)) := by
  rcases exists_fin3_counterexample_alphaBetaLe hα hβ hne with
    ⟨u₀, a, b, u₂, hu₀, ha, hb, hu₂, hab, hnot⟩
  let ma := separableMedian ![u₀, a, u₂]
  have hma_box : inUnitBox ma := separableMedian_inUnitBox fun i ↦ by
    fin_cases i <;> assumption
  let x : Fin 4 → NonemptyInterval ℝ := ![u₀, a, u₂, ma]
  have hx_box : ∀ i, inUnitBox (x i) := fun i ↦ by fin_cases i <;> assumption
  have hupd : Function.update x 1 b = ![u₀, b, u₂, ma] := by
    ext i : 1; fin_cases i <;> rfl
  rcases realMedian_three_bounds u₀.fst a.fst u₂.fst with ⟨hfst_lo, hfst_hi⟩
  rcases realMedian_three_bounds u₀.snd a.snd u₂.snd with ⟨hsnd_lo, hsnd_hi⟩
  have hma_fst : ma.fst = realMedian ![u₀.fst, a.fst, u₂.fst] :=
    fst_separableMedian_three u₀ a u₂
  have hma_snd : ma.snd = realMedian ![u₀.snd, a.snd, u₂.snd] :=
    snd_separableMedian_three u₀ a u₂
  have hx_med : separableMedian x = ma := by
    have hxf : (fun i : Fin 4 ↦ (x i).fst) = ![u₀.fst, a.fst, u₂.fst, ma.fst] := by
      ext i; fin_cases i <;> rfl
    have hxs : (fun i : Fin 4 ↦ (x i).snd) = ![u₀.snd, a.snd, u₂.snd, ma.snd] := by
      ext i; fin_cases i <;> rfl
    ext
    · rw [fst_separableMedian, hxf,
        realMedian_four_append u₀.fst a.fst u₂.fst (hma_fst ▸ hfst_lo) (hma_fst ▸ hfst_hi),
        ← hma_fst]
      ring
    · rw [snd_separableMedian, hxs,
        realMedian_four_append u₀.snd a.snd u₂.snd (hma_snd ▸ hsnd_lo) (hma_snd ▸ hsnd_hi),
        ← hma_snd]
      ring
  have hy_med : separableMedian ![u₀, b, u₂, ma] =
      ((2 : ℝ)⁻¹) • (separableMedian ![u₀, b, u₂] + ma) := by
    have hyf : (fun i : Fin 4 ↦ (![u₀, b, u₂, ma] i).fst) = ![u₀.fst, b.fst, u₂.fst, ma.fst] := by
      ext i; fin_cases i <;> rfl
    have hys : (fun i : Fin 4 ↦ (![u₀, b, u₂, ma] i).snd) = ![u₀.snd, b.snd, u₂.snd, ma.snd] := by
      ext i; fin_cases i <;> rfl
    ext
    · rw [fst_separableMedian, hyf,
        realMedian_four_append u₀.fst b.fst u₂.fst (hma_fst ▸ hfst_lo) (hma_fst ▸ hfst_hi),
        fst_half_smul_add, ← fst_separableMedian_three u₀ b u₂]
    · rw [snd_separableMedian, hys,
        realMedian_four_append u₀.snd b.snd u₂.snd (hma_snd ▸ hsnd_lo) (hma_snd ▸ hsnd_hi),
        snd_half_smul_add, ← snd_separableMedian_three u₀ b u₂]
  refine ⟨x, b, hx_box, hb, hab, ?_⟩
  rw [hupd, hx_med, hy_med]
  exact not_alphaBetaLe_midpoint_of_not_alphaBetaLe hnot

private def padReal (k : ℕ) {m : ℕ} (x : Fin m → ℝ) (j : Fin (m + 2 * k)) : ℝ :=
  if _ : (j : ℕ) < k then 0
  else if h₂ : (j : ℕ) < k + m then x ⟨(j : ℕ) - k, by omega⟩
  else 1

private lemma padReal_of_lt (k : ℕ) {m : ℕ} (x : Fin m → ℝ) {j : Fin (m + 2 * k)}
    (hj : (j : ℕ) < k) : padReal k x j = 0 := by
  unfold padReal; split_ifs; rfl

private lemma padReal_of_mid (k : ℕ) {m : ℕ} (x : Fin m → ℝ) {j : Fin (m + 2 * k)}
    (hj1 : k ≤ (j : ℕ)) (hj2 : (j : ℕ) < k + m) :
    padReal k x j = x ⟨(j : ℕ) - k, by omega⟩ := by
  unfold padReal; split_ifs <;> first | rfl | omega

private lemma padReal_of_ge (k : ℕ) {m : ℕ} (x : Fin m → ℝ) {j : Fin (m + 2 * k)}
    (hj : k + m ≤ (j : ℕ)) : padReal k x j = 1 := by
  unfold padReal; split_ifs <;> first | rfl | omega

private def padPermFun (k : ℕ) {m : ℕ} (f : Fin m → Fin m) (j : Fin (m + 2 * k)) :
    Fin (m + 2 * k) :=
  if _ : (j : ℕ) < k then j
  else if h₂ : (j : ℕ) < k + m then
    ⟨k + (f ⟨(j : ℕ) - k, by omega⟩ : ℕ), by
      have := (f ⟨(j : ℕ) - k, by omega⟩).isLt; omega⟩
  else j

private lemma padPermFun_of_lt (k : ℕ) {m : ℕ} (f : Fin m → Fin m) {j : Fin (m + 2 * k)}
    (hj : (j : ℕ) < k) : padPermFun k f j = j := by
  unfold padPermFun; split_ifs; rfl

private lemma padPermFun_of_mid (k : ℕ) {m : ℕ} (f : Fin m → Fin m) {j : Fin (m + 2 * k)}
    (hj1 : k ≤ (j : ℕ)) (hj2 : (j : ℕ) < k + m) :
    padPermFun k f j = ⟨k + (f ⟨(j : ℕ) - k, by omega⟩ : ℕ), by
      have := (f ⟨(j : ℕ) - k, by omega⟩).isLt; omega⟩ := by
  unfold padPermFun; split_ifs <;> first | rfl | omega

private lemma padPermFun_of_ge (k : ℕ) {m : ℕ} (f : Fin m → Fin m) {j : Fin (m + 2 * k)}
    (hj : k + m ≤ (j : ℕ)) : padPermFun k f j = j := by
  unfold padPermFun; split_ifs <;> first | rfl | omega

private lemma padPermFun_comp (k : ℕ) {m : ℕ} {f g : Fin m → Fin m} (hfg : ∀ i, g (f i) = i)
    (j : Fin (m + 2 * k)) : padPermFun k g (padPermFun k f j) = j := by
  rcases lt_or_ge (j : ℕ) k with h1 | h1
  · rw [padPermFun_of_lt k f h1, padPermFun_of_lt k g h1]
  · rcases lt_or_ge (j : ℕ) (k + m) with h2 | h2
    · rw [padPermFun_of_mid k f h1 h2]
      have hm1 : k ≤ k + (f ⟨(j : ℕ) - k, by omega⟩ : ℕ) := by omega
      have hm2 : k + (f ⟨(j : ℕ) - k, by omega⟩ : ℕ) < k + m := by
        have := (f ⟨(j : ℕ) - k, by omega⟩).isLt; omega
      rw [padPermFun_of_mid k g hm1 hm2]
      ext
      dsimp
      have hsub : (⟨k + (f ⟨(j : ℕ) - k, by omega⟩ : ℕ) - k, by omega⟩ : Fin m) =
          f ⟨(j : ℕ) - k, by omega⟩ := by ext; dsimp; omega
      rw [hsub, hfg]
      dsimp; omega
    · rw [padPermFun_of_ge k f h2, padPermFun_of_ge k g h2]

private def padPerm (k : ℕ) {m : ℕ} (σ₀ : Equiv.Perm (Fin m)) : Equiv.Perm (Fin (m + 2 * k)) where
  toFun := padPermFun k σ₀
  invFun := padPermFun k σ₀.symm
  left_inv := padPermFun_comp k σ₀.symm_apply_apply
  right_inv := padPermFun_comp k σ₀.apply_symm_apply

private lemma padReal_padPermFun (k : ℕ) {m : ℕ} (x : Fin m → ℝ) (f : Fin m → Fin m)
    (t : Fin (m + 2 * k)) :
    padReal k x (padPermFun k f t) =
      if _ : (t : ℕ) < k then 0
      else if ht : (t : ℕ) < k + m then x (f ⟨(t : ℕ) - k, by omega⟩)
      else 1 := by
  rcases lt_or_ge (t : ℕ) k with h1 | h1
  · rw [padPermFun_of_lt k f h1, padReal_of_lt k x h1]
    simp only [h1, ↓reduceDIte]
  · rcases lt_or_ge (t : ℕ) (k + m) with h2 | h2
    · rw [padPermFun_of_mid k f h1 h2]
      have hm1 : k ≤ k + (f ⟨(t : ℕ) - k, by omega⟩ : ℕ) := by omega
      have hm2 : k + (f ⟨(t : ℕ) - k, by omega⟩ : ℕ) < k + m := by
        have := (f ⟨(t : ℕ) - k, by omega⟩).isLt; omega
      rw [padReal_of_mid k x hm1 hm2]
      have hn1 : ¬ (t : ℕ) < k := by omega
      simp only [hn1, ↓reduceDIte, h2]
      congr 1; ext; dsimp; omega
    · rw [padPermFun_of_ge k f h2, padReal_of_ge k x h2]
      split_ifs <;> first | rfl | omega

private lemma realMedian_padReal (k : ℕ) {m : ℕ} [NeZero m] {x : Fin m → ℝ}
    (hx : ∀ i, 0 ≤ x i ∧ x i ≤ 1) :
    realMedian (padReal k x) = realMedian x := by
  let σ₀ := Tuple.sort x
  let σ := padPerm k σ₀
  have hmono : Monotone (padReal k x ∘ σ) := by
    intro i j hij
    change padReal k x (padPermFun k σ₀ i) ≤ padReal k x (padPermFun k σ₀ j)
    rw [padReal_padPermFun, padReal_padPermFun]
    have hij' : (i : ℕ) ≤ (j : ℕ) := hij
    split_ifs <;> try omega
    · exact le_rfl
    · exact (hx _).1
    · exact zero_le_one
    · exact Tuple.monotone_sort x (show (⟨(i : ℕ) - k, _⟩ : Fin m) ≤ ⟨(j : ℕ) - k, _⟩ by
        change (i : ℕ) - k ≤ (j : ℕ) - k; omega)
    · exact (hx _).2
    · exact le_rfl
  have hm_pos := NeZero.pos m
  have hidx1 : (⟨(m + 2 * k - 1) / 2, by omega⟩ : Fin (m + 2 * k)) =
      ⟨k + (m - 1) / 2, by omega⟩ := by ext; dsimp; omega
  have hidx2 : (⟨(m + 2 * k) / 2, by omega⟩ : Fin (m + 2 * k)) =
      ⟨k + m / 2, by omega⟩ := by ext; dsimp; omega
  have hos : ∀ r : Fin m,
      TauCeti.orderStatistic ⟨k + (r : ℕ), by omega⟩ (padReal k x) =
        TauCeti.orderStatistic r x := by
    intro r
    rw [orderStatistic_eq_of_monotone_perm (padReal k x) hmono, TauCeti.orderStatistic_def]
    change padReal k x (padPermFun k σ₀ ⟨k + (r : ℕ), _⟩) = x (σ₀ r)
    rw [padReal_padPermFun]
    dsimp only
    split_ifs with ha hb
    · omega
    · congr 1; congr 1; ext; dsimp; omega
    · omega
  rw [realMedian_apply, realMedian_apply,
    ProbabilityTheory.centralSampleMedian_def, ProbabilityTheory.centralSampleMedian_def,
    hidx1, hidx2, hos ⟨(m - 1) / 2, by omega⟩, hos ⟨m / 2, by omega⟩]

private def padUnitInterval (k : ℕ) {m : ℕ} (a : Fin m → NonemptyInterval ℝ)
    (j : Fin (m + 2 * k)) : NonemptyInterval ℝ :=
  if _ : (j : ℕ) < k then ⟨(0, 0), le_rfl⟩
  else if h₂ : (j : ℕ) < k + m then a ⟨(j : ℕ) - k, by omega⟩
  else ⟨(1, 1), le_rfl⟩

private lemma padUnitInterval_mid (k : ℕ) {m : ℕ} (a : Fin m → NonemptyInterval ℝ) (i : Fin m) :
    padUnitInterval k a ⟨k + (i : ℕ), by omega⟩ = a i := by
  dsimp [padUnitInterval]
  split_ifs with ha hb
  · omega
  · congr 1; ext; dsimp; omega
  · omega

private lemma separableMedian_padUnitInterval (k : ℕ) {m : ℕ} [NeZero m]
    {a : Fin m → NonemptyInterval ℝ} (ha : ∀ i, inUnitBox (a i)) :
    separableMedian (padUnitInterval k a) = separableMedian a := by
  have hfst : (fun j ↦ (padUnitInterval k a j).fst) = padReal k (fun i ↦ (a i).fst) := by
    ext j; unfold padUnitInterval padReal; split_ifs <;> rfl
  have hsnd : (fun j ↦ (padUnitInterval k a j).snd) = padReal k (fun i ↦ (a i).snd) := by
    ext j; unfold padUnitInterval padReal; split_ifs <;> rfl
  ext
  · rw [fst_separableMedian, fst_separableMedian, hfst]
    exact realMedian_padReal k fun i ↦ ⟨(ha i).1, (a i).fst_le_snd.trans (ha i).2⟩
  · rw [snd_separableMedian, snd_separableMedian, hsnd]
    exact realMedian_padReal k fun i ↦ ⟨(ha i).1.trans (a i).fst_le_snd, (ha i).2⟩

private lemma padUnitInterval_update (k : ℕ) {m : ℕ} (a : Fin m → NonemptyInterval ℝ)
    (i : Fin m) (b : NonemptyInterval ℝ) :
    Function.update (padUnitInterval k a) ⟨k + (i : ℕ), by omega⟩ b =
      padUnitInterval k (Function.update a i b) := by
  ext j : 1
  by_cases hj : j = ⟨k + (i : ℕ), by omega⟩
  · subst hj
    rw [Function.update_self, padUnitInterval_mid, Function.update_self]
  · rw [Function.update_of_ne hj]
    unfold padUnitInterval
    split_ifs
    · rfl
    · have hjne : (⟨(j : ℕ) - k, by omega⟩ : Fin m) ≠ i := by
        intro heq; apply hj; ext; have := congrArg Fin.val heq; dsimp at this ⊢; omega
      rw [Function.update_of_ne hjne]
    · rfl

/-- For every arity `n ≥ 3` and all parameters `α, β ∈ [0, 1]` with `α ≠ β`, `separableMedian`
is not `alphaBetaLe α β`-increasing. -/
theorem not_isOrderIncreasing_separableMedian_alphaBetaLe {n : ℕ} [NeZero n] (hn : 3 ≤ n)
    {α β : ℝ} (hα : α ∈ Set.Icc 0 1) (hβ : β ∈ Set.Icc 0 1) (hne : α ≠ β) :
    ¬ IsOrderIncreasing (alphaBetaLe α β) (separableMedian (n := n)) := by
  have hpar : (∃ k, n = 3 + 2 * k) ∨ (∃ k, n = 4 + 2 * k) := by
    rcases Nat.even_or_odd n with ⟨k, hk⟩ | ⟨k, hk⟩
    · exact .inr ⟨k - 2, by omega⟩
    · exact .inl ⟨k - 1, by omega⟩
  clear hn
  revert ‹NeZero n›
  rcases hpar with ⟨k, rfl⟩ | ⟨k, rfl⟩ <;> intro _ hinc
  · rcases exists_fin3_counterexample_alphaBetaLe hα hβ hne with
      ⟨u₀, a, b, u₂, hu₀, ha, hb, hu₂, hab, hnot⟩
    let x : Fin 3 → NonemptyInterval ℝ := ![u₀, a, u₂]
    have hx_box : ∀ i, inUnitBox (x i) := fun i ↦ by fin_cases i <;> assumption
    have hupd_box : ∀ i, inUnitBox (Function.update x 1 b i) := fun i ↦ by
      fin_cases i <;> simpa [x]
    let ik : Fin (3 + 2 * k) := ⟨k + ((1 : Fin 3) : ℕ), by omega⟩
    have hpad_i : padUnitInterval k x ik = a := padUnitInterval_mid k x 1
    have hstep := isOrderIncreasing_iff.mp hinc (padUnitInterval k x) ik b (hpad_i.symm ▸ hab)
    rw [padUnitInterval_update, separableMedian_padUnitInterval k hx_box,
      separableMedian_padUnitInterval k hupd_box] at hstep
    have hupd3 : Function.update x 1 b = ![u₀, b, u₂] := by ext i : 1; fin_cases i <;> rfl
    rw [hupd3] at hstep
    exact hnot hstep
  · rcases exists_fin4_counterexample_alphaBetaLe hα hβ hne with
      ⟨x, b, hx_box, hb, hab, hnot⟩
    have hupd_box : ∀ i, inUnitBox (Function.update x 1 b i) := fun i ↦ by
      by_cases hi : i = 1
      · subst hi; simpa using hb
      · rw [Function.update_of_ne hi]; exact hx_box i
    let ik : Fin (4 + 2 * k) := ⟨k + ((1 : Fin 4) : ℕ), by omega⟩
    have hpad_i : padUnitInterval k x ik = x 1 := padUnitInterval_mid k x 1
    have hstep := isOrderIncreasing_iff.mp hinc (padUnitInterval k x) ik b (hpad_i.symm ▸ hab)
    rw [padUnitInterval_update, separableMedian_padUnitInterval k hx_box,
      separableMedian_padUnitInterval k hupd_box] at hstep
    exact hnot hstep

/-- For every arity `n ≥ 3` and all parameters `α, β ∈ [0, 1]` with `α ≠ β`, `separableMedian`
is not an `alphaBetaLe α β`-average. -/
theorem not_isIntervalAverage_separableMedian_alphaBetaLe {n : ℕ} [NeZero n] (hn : 3 ≤ n)
    {α β : ℝ} (hα : α ∈ Set.Icc 0 1) (hβ : β ∈ Set.Icc 0 1) (hne : α ≠ β) :
    ¬ IsIntervalAverage (alphaBetaLe α β) (separableMedian (n := n)) :=
  fun h ↦ not_isOrderIncreasing_separableMedian_alphaBetaLe hn hα hβ hne
    (isIntervalAverage_iff.mp h).2

/-- For every arity `n ≥ 3`, `separableMedian` is not `lex1Le`-increasing. -/
theorem not_isOrderIncreasing_separableMedian_lex1Le {n : ℕ} [NeZero n] (hn : 3 ≤ n) :
    ¬ IsOrderIncreasing lex1Le (separableMedian (n := n)) := by
  rw [lex1Le_eq_alphaBetaLe zero_lt_one]
  exact not_isOrderIncreasing_separableMedian_alphaBetaLe hn
    ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ zero_ne_one

/-- For every arity `n ≥ 3`, `separableMedian` is not a `lex1Le`-average. -/
theorem not_isIntervalAverage_separableMedian_lex1Le {n : ℕ} [NeZero n] (hn : 3 ≤ n) :
    ¬ IsIntervalAverage lex1Le (separableMedian (n := n)) :=
  fun h ↦ not_isOrderIncreasing_separableMedian_lex1Le hn (isIntervalAverage_iff.mp h).2

/-- For every arity `n ≥ 3`, `separableMedian` is not `lex2Le`-increasing. -/
theorem not_isOrderIncreasing_separableMedian_lex2Le {n : ℕ} [NeZero n] (hn : 3 ≤ n) :
    ¬ IsOrderIncreasing lex2Le (separableMedian (n := n)) := by
  rw [lex2Le_eq_alphaBetaLe zero_lt_one]
  exact not_isOrderIncreasing_separableMedian_alphaBetaLe hn
    ⟨zero_le_one, le_rfl⟩ ⟨le_rfl, zero_le_one⟩ one_ne_zero

/-- For every arity `n ≥ 3`, `separableMedian` is not a `lex2Le`-average. -/
theorem not_isIntervalAverage_separableMedian_lex2Le {n : ℕ} [NeZero n] (hn : 3 ≤ n) :
    ¬ IsIntervalAverage lex2Le (separableMedian (n := n)) :=
  fun h ↦ not_isOrderIncreasing_separableMedian_lex2Le hn (isIntervalAverage_iff.mp h).2

/-- For every arity `n ≥ 3`, `separableMedian` is not `xuYagerLe`-increasing. -/
theorem not_isOrderIncreasing_separableMedian_xuYagerLe {n : ℕ} [NeZero n] (hn : 3 ≤ n) :
    ¬ IsOrderIncreasing xuYagerLe (separableMedian (n := n)) := by
  rw [xuYagerLe_eq_alphaBetaLe (by norm_num : (1 : ℝ) / 2 < 1)]
  exact not_isOrderIncreasing_separableMedian_alphaBetaLe hn
    (by norm_num) ⟨zero_le_one, le_rfl⟩ (by norm_num)

/-- For every arity `n ≥ 3`, `separableMedian` is not a `xuYagerLe`-average. -/
theorem not_isIntervalAverage_separableMedian_xuYagerLe {n : ℕ} [NeZero n] (hn : 3 ≤ n) :
    ¬ IsIntervalAverage xuYagerLe (separableMedian (n := n)) :=
  fun h ↦ not_isOrderIncreasing_separableMedian_xuYagerLe hn (isIntervalAverage_iff.mp h).2

end Papers.arxiv_2610_30138
