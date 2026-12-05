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

public import Papers.arxiv_2610_30138.IntervalAverage
public import Papers.arxiv_2610_30138.PowerMean
public import Papers.arxiv_2610_30138.Median

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Order-Average Classification Tables and Parametric Median Counterexamples

This module formalizes the explicit concrete and parametric counterexamples of Example 9 and the
four summary classification tables at the end of Section 5 of Alonso, Montes, and Diaz-Vazquez
(`arXiv:2610.30138v1`) under standard Lean axioms.

## Main declarations

* **Section 5.4 — Example 9 concrete & parametric reversals and arity threshold**:
  `example9_lex1Le_reversal`, `example9_lex2Le_reversal`,
  `example9_alphaPlusLe_parametric_reversal`, `isIntervalAverage_separableMedian_alphaBetaLe_iff`.
* **Section 5 — Summary Table 1 (all nine operators vs. $\preceq_{Lo}$, $\preceq_{\mathrm{Lex1}}$,
  $\preceq_{\mathrm{Lex2}}$, $\preceq_{\alpha,\beta}$)**:
  `table1_orderMin`, `table1_orderMax`, `table1_latticeInf`, `table1_latticeSup`,
  `table1_powerMean_odd`, `table1_powerMean_even`, `table1_arithmeticMean`, `table1_onticMedian`,
  `table1_separableMedian`.
* **Section 5 — Summary Tables 2–4 ($\preceq_{\alpha+}$, $\preceq_{\alpha-}$, and
  $\mathcal{L}(\mathbb{R}^+)^n$)**:
  `table2_powerMean_odd_interior`, `isIntervalAverage_powerMean_alphaPlusLe_iff`,
  `isIntervalAverage_powerMean_alphaMinusLe_iff`, `table3_powerMean_even`, `table4_posPowerMean`.

## Source correspondence

From `251209_main_AveragesID.tex` (`arXiv:2610.30138v1`):

* Section 5.4, Example 9 (lines 1435–1497) -> `example9_lex1Le_reversal`,
  `example9_lex2Le_reversal`, `example9_alphaPlusLe_parametric_reversal`,
  `isIntervalAverage_separableMedian_alphaBetaLe_iff`.
* Section 5, Summary Table 1 (lines 1504–1534) -> `table1_orderMin`, `table1_orderMax`,
  `table1_latticeInf`, `table1_latticeSup`, `table1_powerMean_odd`, `table1_powerMean_even`,
  `table1_arithmeticMean`, `table1_onticMedian`, `table1_separableMedian`.
* Section 5, Summary Table 2 (lines 1538–1547) -> `table2_powerMean_odd_interior`,
  `isIntervalAverage_powerMean_alphaPlusLe_iff`, `isIntervalAverage_powerMean_alphaMinusLe_iff`.
* Section 5, Summary Table 3 (lines 1549–1558) -> `table3_powerMean_even`.
* Section 5, Summary Table 4 (lines 1560–1579) -> `table4_posPowerMean`.

## Formalization Notes

* Section 5, Summary Table 1 (`arXiv:2610.30138v1`, line 1532): the negative entries for the
  separable median $\mathrm{Median}^*$ under $\preceq_{\mathrm{Lex1}}$, $\preceq_{\mathrm{Lex2}}$,
  and $\preceq_{\alpha,\beta}$ hold for all arities $n \ge 3$ (`table1_separableMedian`), whereas at
  $n = 2$ (and $n = 1$) $\mathrm{Median}^*$ is an $\preceq_{\alpha,\beta}$-average
  (`isIntervalAverage_separableMedian_alphaBetaLe_iff`).
* Section 5, Summary Table 2 (`arXiv:2610.30138v1`, lines 1538–1547): for odd $m \ge 3$ and
  $n \ge 2$ on $\mathcal{L}(\mathbb{R})^n$, $m\mathrm{PM}$ fails to be a $\preceq_{\alpha+}$-average
  or $\preceq_{\alpha-}$-average for interior parameters $\alpha \in (0, 1)$
  (`table2_powerMean_odd_interior`), whereas at the endpoints $\alpha = 0$
  ($\preceq_{0+} = \preceq_{\mathrm{Lex1}}$) and $\alpha = 1$
  ($\preceq_{1-} = \preceq_{\mathrm{Lex2}}$) it is an average
  (`isIntervalAverage_powerMean_alphaPlusLe_iff`, `isIntervalAverage_powerMean_alphaMinusLe_iff`).
  Documented in `README.md#formalization-notes`.
-/

@[expose] public section

namespace Papers.arxiv_2610_30138

/-! ### Section 5.4: Example 9 concrete and parametric evaluations -/

private lemma realMedian_three_of_sorted {x₀ x₁ x₂ : ℝ} (h01 : x₀ ≤ x₁) (h12 : x₁ ≤ x₂) :
    realMedian ![x₀, x₁, x₂] = x₁ := by
  have hmono : Monotone (![x₀, x₁, x₂] ∘ Equiv.refl (Fin 3)) := by
    intro i j hij
    fin_cases i <;> fin_cases j <;>
      first | exact absurd hij (by decide) | exact le_rfl | exact h01 | exact h12 |
        exact h01.trans h12
  rw [realMedian_apply, ProbabilityTheory.centralSampleMedian_two_mul_add_one 1 ![x₀, x₁, x₂],
    TauCeti.orderStatistic_def]
  exact congrFun (Tuple.unique_monotone (Tuple.monotone_sort ![x₀, x₁, x₂]) hmono) 1

private lemma realMedian_three_of_swap12 {x₀ x₁ x₂ : ℝ} (h02 : x₀ ≤ x₂) (h21 : x₂ ≤ x₁) :
    realMedian ![x₀, x₁, x₂] = x₂ := by
  have hp : (![x₀, x₁, x₂] : Fin 3 → ℝ) = ![x₀, x₂, x₁] ∘ Equiv.swap 1 2 := by
    ext i; fin_cases i <;> rfl
  rw [hp, realMedian_apply, ProbabilityTheory.centralSampleMedian_comp_perm, ← realMedian_apply]
  exact realMedian_three_of_sorted h02 h21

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

/-- Explicit $\alpha = 0$ ($\preceq_{\mathrm{Lex1}}$) reversal for `separableMedian`:
$[0.2, 0.7] \preceq_{\mathrm{Lex1}} [0.3, 0.5]$, yet
$\mathrm{Median}^*([0, 0.4], [0.2, 0.7], [0.2, 0.6]) = [0.2, 0.6] \not\preceq_{\mathrm{Lex1}}
[0.2, 0.5] = \mathrm{Median}^*([0, 0.4], [0.3, 0.5], [0.2, 0.6])$. -/
theorem example9_lex1Le_reversal :
    let u₀ : NonemptyInterval ℝ := ⟨(0, 0.4), by norm_num⟩
    let a : NonemptyInterval ℝ := ⟨(0.2, 0.7), by norm_num⟩
    let b : NonemptyInterval ℝ := ⟨(0.3, 0.5), by norm_num⟩
    let u₂ : NonemptyInterval ℝ := ⟨(0.2, 0.6), by norm_num⟩
    lex1Le a b ∧
      separableMedian ![u₀, a, u₂] = ⟨(0.2, 0.6), by norm_num⟩ ∧
      separableMedian ![u₀, b, u₂] = ⟨(0.2, 0.5), by norm_num⟩ ∧
      ¬ lex1Le (separableMedian ![u₀, a, u₂]) (separableMedian ![u₀, b, u₂]) := by
  intro u₀ a b u₂
  have hma : separableMedian ![u₀, a, u₂] = ⟨(0.2, 0.6), by norm_num⟩ := by
    ext
    · rw [fst_separableMedian_three]; exact realMedian_three_of_sorted (by norm_num) (by norm_num)
    · rw [snd_separableMedian_three]; exact realMedian_three_of_swap12 (by norm_num) (by norm_num)
  have hmb : separableMedian ![u₀, b, u₂] = ⟨(0.2, 0.5), by norm_num⟩ := by
    ext
    · rw [fst_separableMedian_three]; exact realMedian_three_of_swap12 (by norm_num) (by norm_num)
    · rw [snd_separableMedian_three]; exact realMedian_three_of_sorted (by norm_num) (by norm_num)
  refine ⟨.inl (by change (0.2 : ℝ) < 0.3; norm_num), hma, hmb, ?_⟩
  rw [hma, hmb, lex1Le_iff]
  norm_num

/-- Explicit $\alpha = 1$ ($\preceq_{\mathrm{Lex2}}$) reversal for `separableMedian`:
$[0.3, 0.6] \preceq_{\mathrm{Lex2}} [0.2, 0.7]$, yet
$\mathrm{Median}^*([0, 0.2], [0.3, 0.6], [0.4, 0.5]) = [0.3, 0.5] \not\preceq_{\mathrm{Lex2}}
[0.2, 0.5] = \mathrm{Median}^*([0, 0.2], [0.2, 0.7], [0.4, 0.5])$. -/
theorem example9_lex2Le_reversal :
    let u₀ : NonemptyInterval ℝ := ⟨(0, 0.2), by norm_num⟩
    let a : NonemptyInterval ℝ := ⟨(0.3, 0.6), by norm_num⟩
    let b : NonemptyInterval ℝ := ⟨(0.2, 0.7), by norm_num⟩
    let u₂ : NonemptyInterval ℝ := ⟨(0.4, 0.5), by norm_num⟩
    lex2Le a b ∧
      separableMedian ![u₀, a, u₂] = ⟨(0.3, 0.5), by norm_num⟩ ∧
      separableMedian ![u₀, b, u₂] = ⟨(0.2, 0.5), by norm_num⟩ ∧
      ¬ lex2Le (separableMedian ![u₀, a, u₂]) (separableMedian ![u₀, b, u₂]) := by
  intro u₀ a b u₂
  have hma : separableMedian ![u₀, a, u₂] = ⟨(0.3, 0.5), by norm_num⟩ := by
    ext
    · rw [fst_separableMedian_three]; exact realMedian_three_of_sorted (by norm_num) (by norm_num)
    · rw [snd_separableMedian_three]; exact realMedian_three_of_swap12 (by norm_num) (by norm_num)
  have hmb : separableMedian ![u₀, b, u₂] = ⟨(0.2, 0.5), by norm_num⟩ := by
    ext
    · rw [fst_separableMedian_three]; exact realMedian_three_of_sorted (by norm_num) (by norm_num)
    · rw [snd_separableMedian_three]; exact realMedian_three_of_swap12 (by norm_num) (by norm_num)
  refine ⟨.inl (by change (0.6 : ℝ) < 0.7; norm_num), hma, hmb, ?_⟩
  rw [hma, hmb, lex2Le_iff]
  norm_num

/-- Parametric interior-$\alpha$ reversal for `separableMedian` (`α ∈ (0, 1)`, `α < β`): for any
`0 ≤ x₁ < x₂ ≤ 1`, `α * x₂ ≤ y ≤ 1 - (1 - α) * x₂`, and `0 < ε < (1 - α) * (x₂ - x₁)`, the
subintervals `a = [y - α x₁, y + (1 - α) x₁]`, `b = [y - α x₂, y + (1 - α) x₂]`, and
`c = [a.fst, a.snd + ε]` of `[0, 1]` satisfy `a ≤_{α,β} b`, `Median*([0,0], a, c) = a`,
`Median*([0,0], b, c) = [b.fst, a.snd + ε]`, and
`Median*([0,0], b, c) <_{α,β} Median*([0,0], a, c)`. -/
theorem example9_alphaPlusLe_parametric_reversal {α β x₁ x₂ y ε : ℝ}
    (hα : α ∈ Set.Ioo 0 1) (hαβ : α < β) (hx₁ : x₁ ∈ Set.Icc 0 1) (hx₂ : x₂ ∈ Set.Icc 0 1)
    (hx : x₁ < x₂) (hy₁ : α * x₂ ≤ y) (hy₂ : y ≤ 1 - (1 - α) * x₂)
    (hε₀ : 0 < ε) (hε₁ : ε < (1 - α) * (x₂ - x₁)) :
    let a : NonemptyInterval ℝ := ⟨(y - α * x₁, y + (1 - α) * x₁), by linarith [hx₁.1]⟩
    let b : NonemptyInterval ℝ := ⟨(y - α * x₂, y + (1 - α) * x₂), by linarith [hx₂.1]⟩
    let c : NonemptyInterval ℝ := ⟨(y - α * x₁, y + (1 - α) * x₁ + ε), by linarith [hx₁.1]⟩
    (0 ≤ a.fst ∧ a.snd ≤ 1) ∧
      (0 ≤ b.fst ∧ b.snd ≤ 1) ∧
      (0 ≤ c.fst ∧ c.snd ≤ 1) ∧
      atanassovK α a.fst a.snd = y ∧
      atanassovK α b.fst b.snd = y ∧
      alphaBetaLe α β a b ∧
      separableMedian ![0, a, c] = a ∧
      separableMedian ![0, b, c] = ⟨(b.fst, a.snd + ε), by
        dsimp [a, b]; nlinarith [hα.1, hα.2, hx₁.1]⟩ ∧
      atanassovK α b.fst (a.snd + ε) = y + α * (ε - (1 - α) * (x₂ - x₁)) ∧
      alphaBetaLe α β (separableMedian ![0, b, c]) (separableMedian ![0, a, c]) ∧
      ¬ alphaBetaLe α β (separableMedian ![0, a, c]) (separableMedian ![0, b, c]) := by
  intro a b c
  rcases hα with ⟨hα0, hα1⟩
  have hka : atanassovK α a.fst a.snd = y := by simp only [atanassovK_apply, a]; ring
  have hkb : atanassovK α b.fst b.snd = y := by simp only [atanassovK_apply, b]; ring
  have hab : alphaBetaLe α β a b := by
    rw [alphaBetaLe_iff, pairLexLe_iff, hka, hkb]
    right
    refine ⟨rfl, ?_⟩
    simp only [atanassovK_apply, a, b]
    nlinarith
  have hb_fst_nonneg : 0 ≤ y - α * x₂ := by linarith
  have hba_fst : y - α * x₂ ≤ y - α * x₁ := by nlinarith
  have ha_fst_nonneg : 0 ≤ y - α * x₁ := hb_fst_nonneg.trans hba_fst
  have ha_snd_nonneg : 0 ≤ y + (1 - α) * x₁ := by nlinarith [hx₁.1]
  have hc_le_b_snd : y + (1 - α) * x₁ + ε ≤ y + (1 - α) * x₂ := by linarith
  have hb_snd_le_one : y + (1 - α) * x₂ ≤ 1 := by linarith
  have hc_snd_le_one : y + (1 - α) * x₁ + ε ≤ 1 := hc_le_b_snd.trans hb_snd_le_one
  have ha_snd_le_one : y + (1 - α) * x₁ ≤ 1 := by linarith
  have hma : separableMedian ![0, a, c] = a := by
    ext
    · rw [fst_separableMedian_three]
      exact realMedian_three_of_sorted (show 0 ≤ a.fst from ha_fst_nonneg) le_rfl
    · rw [snd_separableMedian_three]
      exact realMedian_three_of_sorted (show 0 ≤ a.snd from ha_snd_nonneg)
        (show a.snd ≤ c.snd by dsimp [a, c]; linarith)
  have hmb : separableMedian ![0, b, c] = ⟨(b.fst, a.snd + ε), by
      dsimp [a, b]; nlinarith [hx₁.1]⟩ := by
    ext
    · rw [fst_separableMedian_three]
      exact realMedian_three_of_sorted (show 0 ≤ b.fst from hb_fst_nonneg) hba_fst
    · rw [snd_separableMedian_three]
      exact realMedian_three_of_swap12 (show 0 ≤ c.snd by dsimp [c]; linarith) hc_le_b_snd
  have hk_out : atanassovK α b.fst (a.snd + ε) = y + α * (ε - (1 - α) * (x₂ - x₁)) := by
    simp only [atanassovK_apply, a, b]; ring
  have hk_lt : atanassovK α b.fst (a.snd + ε) < atanassovK α a.fst a.snd := by
    rw [hk_out, hka]
    nlinarith
  refine ⟨⟨ha_fst_nonneg, ha_snd_le_one⟩, ⟨hb_fst_nonneg, hb_snd_le_one⟩,
    ⟨ha_fst_nonneg, hc_snd_le_one⟩, hka, hkb, hab, hma, hmb, hk_out, ?_, ?_⟩
  · rw [hma, hmb, alphaBetaLe_iff, pairLexLe_iff]
    exact .inl hk_lt
  · rw [hma, hmb, alphaBetaLe_iff, pairLexLe_iff]
    rintro (hlt | ⟨heq, -⟩)
    · dsimp at hlt; linarith
    · dsimp at heq; linarith

/-- Exact arity characterization for the separable median under admissible $\preceq_{\alpha,\beta}$
orders: for $\alpha, \beta \in [0, 1]$ with $\alpha \neq \beta$ and $n \ge 1$, `separableMedian` is
an `alphaBetaLe α β`-average if and only if $n \le 2$. -/
theorem isIntervalAverage_separableMedian_alphaBetaLe_iff {n : ℕ} [NeZero n]
    {α β : ℝ} (hα : α ∈ Set.Icc 0 1) (hβ : β ∈ Set.Icc 0 1) (hne : α ≠ β) :
    IsIntervalAverage (alphaBetaLe α β) (separableMedian (n := n)) ↔ n ≤ 2 :=
  ⟨fun havg ↦ le_of_not_gt fun hgt ↦
      not_isIntervalAverage_separableMedian_alphaBetaLe hgt hα hβ hne havg,
    fun hle ↦ isIntervalAverage_separableMedian_alphaBetaLe_of_le_two hle hne⟩

/-! ### Section 5: Summary Table 1 (all nine interval operators across four order columns) -/

/-- The minimum operator `orderMin` is an interval average with respect to `lex1Le`, `lex2Le`, and
every `alphaBetaLe α β` with `α, β ∈ (0, 1)` and `α ≠ β`. -/
theorem table1_orderMin {n : ℕ} [NeZero n] :
    IsIntervalAverage lex1Le (orderMin lex1Le (n := n)) ∧
      IsIntervalAverage lex2Le (orderMin lex2Le (n := n)) ∧
      ∀ ⦃α β : ℝ⦄, α ∈ Set.Ioo 0 1 → β ∈ Set.Ioo 0 1 → (hne : α ≠ β) →
        let _ := isLinearOrder_alphaBetaLe hne
        IsIntervalAverage (alphaBetaLe α β) (orderMin (alphaBetaLe α β) (n := n)) :=
  ⟨isIntervalAverage_orderMin lex1Le, isIntervalAverage_orderMin lex2Le,
    fun α β _ _ hne ↦ by
      let _ := isLinearOrder_alphaBetaLe hne
      exact isIntervalAverage_orderMin (alphaBetaLe α β)⟩

/-- The maximum operator `orderMax` is an interval average with respect to `lex1Le`, `lex2Le`, and
every `alphaBetaLe α β` with `α, β ∈ (0, 1)` and `α ≠ β`. -/
theorem table1_orderMax {n : ℕ} [NeZero n] :
    IsIntervalAverage lex1Le (orderMax lex1Le (n := n)) ∧
      IsIntervalAverage lex2Le (orderMax lex2Le (n := n)) ∧
      ∀ ⦃α β : ℝ⦄, α ∈ Set.Ioo 0 1 → β ∈ Set.Ioo 0 1 → (hne : α ≠ β) →
        let _ := isLinearOrder_alphaBetaLe hne
        IsIntervalAverage (alphaBetaLe α β) (orderMax (alphaBetaLe α β) (n := n)) :=
  ⟨isIntervalAverage_orderMax lex1Le, isIntervalAverage_orderMax lex2Le,
    fun α β _ _ hne ↦ by
      let _ := isLinearOrder_alphaBetaLe hne
      exact isIntervalAverage_orderMax (alphaBetaLe α β)⟩

/-- For `n ≥ 2`, `latticeInf` is a `latticeLe`-average and is neither a `lex1Le`-average, nor a
`lex2Le`-average, nor an `alphaBetaLe α β`-average for any `α, β ∈ (0, 1)` with `α ≠ β`. -/
theorem table1_latticeInf {n : ℕ} [NeZero n] (hn : 2 ≤ n) :
    IsIntervalAverage latticeLe (latticeInf (n := n)) ∧
      ¬ IsIntervalAverage lex1Le (latticeInf (n := n)) ∧
      ¬ IsIntervalAverage lex2Le (latticeInf (n := n)) ∧
      ∀ ⦃α β : ℝ⦄, α ∈ Set.Ioo 0 1 → β ∈ Set.Ioo 0 1 → α ≠ β →
        ¬ IsIntervalAverage (alphaBetaLe α β) (latticeInf (n := n)) :=
  ⟨isIntervalAverage_latticeInf,
    by rw [lex1Le_eq_alphaBetaLe zero_lt_one]
       exact not_isIntervalAverage_latticeInf_alphaBetaLe hn ⟨le_rfl, zero_le_one⟩
         ⟨zero_le_one, le_rfl⟩ zero_ne_one,
    by rw [lex2Le_eq_alphaBetaLe zero_lt_one]
       exact not_isIntervalAverage_latticeInf_alphaBetaLe hn ⟨zero_le_one, le_rfl⟩
         ⟨le_rfl, zero_le_one⟩ one_ne_zero,
    fun _ _ hα hβ hne ↦
      not_isIntervalAverage_latticeInf_alphaBetaLe hn ⟨hα.1.le, hα.2.le⟩ ⟨hβ.1.le, hβ.2.le⟩ hne⟩

/-- For `n ≥ 2`, `latticeSup` is a `latticeLe`-average and is neither a `lex1Le`-average, nor a
`lex2Le`-average, nor an `alphaBetaLe α β`-average for any `α, β ∈ (0, 1)` with `α ≠ β`. -/
theorem table1_latticeSup {n : ℕ} [NeZero n] (hn : 2 ≤ n) :
    IsIntervalAverage latticeLe (latticeSup (n := n)) ∧
      ¬ IsIntervalAverage lex1Le (latticeSup (n := n)) ∧
      ¬ IsIntervalAverage lex2Le (latticeSup (n := n)) ∧
      ∀ ⦃α β : ℝ⦄, α ∈ Set.Ioo 0 1 → β ∈ Set.Ioo 0 1 → α ≠ β →
        ¬ IsIntervalAverage (alphaBetaLe α β) (latticeSup (n := n)) :=
  ⟨isIntervalAverage_latticeSup,
    by rw [lex1Le_eq_alphaBetaLe zero_lt_one]
       exact not_isIntervalAverage_latticeSup_alphaBetaLe hn ⟨le_rfl, zero_le_one⟩
         ⟨zero_le_one, le_rfl⟩ zero_ne_one,
    by rw [lex2Le_eq_alphaBetaLe zero_lt_one]
       exact not_isIntervalAverage_latticeSup_alphaBetaLe hn ⟨zero_le_one, le_rfl⟩
         ⟨le_rfl, zero_le_one⟩ one_ne_zero,
    fun _ _ hα hβ hne ↦
      not_isIntervalAverage_latticeSup_alphaBetaLe hn ⟨hα.1.le, hα.2.le⟩ ⟨hβ.1.le, hβ.2.le⟩ hne⟩

/-- For odd `m ≥ 3` (`1 ≤ m`) and `n ≥ 2`, `powerMean m hm1` is a `latticeLe`-, `lex1Le`-, and
`lex2Le`-average, and is not an `alphaBetaLe α β`-average for any `α, β ∈ (0, 1)` with `α ≠ β`. -/
theorem table1_powerMean_odd {m : ℕ} (hm : Odd m) (hm1 : 1 ≤ m) (hm3 : 3 ≤ m)
    {n : ℕ} [NeZero n] (hn : 2 ≤ n) :
    IsIntervalAverage latticeLe (powerMean m hm1 (n := n)) ∧
      IsIntervalAverage lex1Le (powerMean m hm1 (n := n)) ∧
      IsIntervalAverage lex2Le (powerMean m hm1 (n := n)) ∧
      ∀ ⦃α β : ℝ⦄, α ∈ Set.Ioo 0 1 → β ∈ Set.Ioo 0 1 → α ≠ β →
        ¬ IsIntervalAverage (alphaBetaLe α β) (powerMean m hm1 (n := n)) :=
  ⟨isIntervalAverage_latticeLe_powerMean_of_odd hm hm1,
    isIntervalAverage_lex1Le_powerMean_of_odd hm hm1,
    isIntervalAverage_lex2Le_powerMean_of_odd hm hm1,
    fun _ β hα _ _ ↦ not_isIntervalAverage_powerMean_alphaBetaLe hm1 (by omega) hn hα β⟩

/-- For every even `m` (`1 ≤ m`) and `n ≥ 1`, `powerMean m hm1` is not an interval average under
`latticeLe`, `lex1Le`, `lex2Le`, or any `alphaBetaLe α β` with `α, β ∈ (0, 1)` and `α ≠ β`. -/
theorem table1_powerMean_even {m : ℕ} (he : Even m) (hm1 : 1 ≤ m) {n : ℕ} [NeZero n] :
    ¬ IsIntervalAverage latticeLe (powerMean m hm1 (n := n)) ∧
      ¬ IsIntervalAverage lex1Le (powerMean m hm1 (n := n)) ∧
      ¬ IsIntervalAverage lex2Le (powerMean m hm1 (n := n)) ∧
      ∀ ⦃α β : ℝ⦄, α ∈ Set.Ioo 0 1 → β ∈ Set.Ioo 0 1 → α ≠ β →
        ¬ IsIntervalAverage (alphaBetaLe α β) (powerMean m hm1 (n := n)) :=
  ⟨not_isIntervalAverage_latticeLe_powerMean_of_even he hm1,
    not_isIntervalAverage_admissible_powerMean_of_even he hm1 lex1Le,
    not_isIntervalAverage_admissible_powerMean_of_even he hm1 lex2Le,
    fun α β hα hβ hne ↦ by
      let _ := isAdmissibleOrder_alphaBetaLe ⟨hα.1.le, hα.2.le⟩ ⟨hβ.1.le, hβ.2.le⟩ hne
      exact not_isIntervalAverage_admissible_powerMean_of_even he hm1 (alphaBetaLe α β)⟩

/-- The interval arithmetic mean `arithmeticMean` is an interval average with respect to
`latticeLe`, `lex1Le`, `lex2Le`, and every `alphaBetaLe α β` with `α, β ∈ (0, 1)` and `α ≠ β`. -/
theorem table1_arithmeticMean {n : ℕ} [NeZero n] :
    IsIntervalAverage latticeLe (arithmeticMean (n := n)) ∧
      IsIntervalAverage lex1Le (arithmeticMean (n := n)) ∧
      IsIntervalAverage lex2Le (arithmeticMean (n := n)) ∧
      ∀ ⦃α β : ℝ⦄, α ∈ Set.Ioo 0 1 → β ∈ Set.Ioo 0 1 → α ≠ β →
        IsIntervalAverage (alphaBetaLe α β) (arithmeticMean (n := n)) :=
  ⟨isIntervalAverage_latticeLe_powerMean_of_odd odd_one le_rfl,
    isIntervalAverage_lex1Le_powerMean_of_odd odd_one le_rfl,
    isIntervalAverage_lex2Le_powerMean_of_odd odd_one le_rfl,
    fun α β _ _ _ ↦ isIntervalAverage_arithmeticMean_alphaBetaLe α β⟩

/-- The total-order interval median `onticMedian` is an interval average with respect to `lex1Le`,
`lex2Le`, and every `alphaBetaLe α β` with `α, β ∈ (0, 1)` and `α ≠ β`. -/
theorem table1_onticMedian {n : ℕ} [NeZero n] :
    IsIntervalAverage lex1Le (onticMedian lex1Le (n := n)) ∧
      IsIntervalAverage lex2Le (onticMedian lex2Le (n := n)) ∧
      ∀ ⦃α β : ℝ⦄, α ∈ Set.Ioo 0 1 → β ∈ Set.Ioo 0 1 → (hne : α ≠ β) →
        let _ := isLinearOrder_alphaBetaLe hne
        IsIntervalAverage (alphaBetaLe α β) (onticMedian (alphaBetaLe α β) (n := n)) :=
  ⟨isIntervalAverage_onticMedian_lex1Le, isIntervalAverage_onticMedian_lex2Le,
    fun _ _ _ _ hne ↦ isIntervalAverage_onticMedian_alphaBetaLe hne⟩

/-- For `n ≥ 3`, `separableMedian` is a `latticeLe`-average and is not an average under `lex1Le`,
`lex2Le`, or any `alphaBetaLe α β` with `α, β ∈ (0, 1)` and `α ≠ β`. -/
theorem table1_separableMedian {n : ℕ} [NeZero n] (hn : 3 ≤ n) :
    IsIntervalAverage latticeLe (separableMedian (n := n)) ∧
      ¬ IsIntervalAverage lex1Le (separableMedian (n := n)) ∧
      ¬ IsIntervalAverage lex2Le (separableMedian (n := n)) ∧
      ∀ ⦃α β : ℝ⦄, α ∈ Set.Ioo 0 1 → β ∈ Set.Ioo 0 1 → α ≠ β →
        ¬ IsIntervalAverage (alphaBetaLe α β) (separableMedian (n := n)) :=
  ⟨isIntervalAverage_separableMedian_latticeLe,
    not_isIntervalAverage_separableMedian_lex1Le hn,
    not_isIntervalAverage_separableMedian_lex2Le hn,
    fun _ _ hα hβ hne ↦
      not_isIntervalAverage_separableMedian_alphaBetaLe hn ⟨hα.1.le, hα.2.le⟩ ⟨hβ.1.le, hβ.2.le⟩
        hne⟩

/-! ### Section 5: Summary Tables 2, 3, and 4 ($\preceq_{\alpha+}$, $\preceq_{\alpha-}$, and
$\mathcal{L}(\mathbb{R}^+)^n$) -/

/-- For odd `m ≥ 3` (`1 ≤ m`), `n ≥ 2`, and interior parameter `α ∈ (0, 1)`, `powerMean m hm1` is a
`latticeLe`-average, and is neither an `alphaPlusLe α`-average nor an `alphaMinusLe α`-average. -/
theorem table2_powerMean_odd_interior {m : ℕ} (hm : Odd m) (hm1 : 1 ≤ m) (hm3 : 3 ≤ m)
    {n : ℕ} [NeZero n] (hn : 2 ≤ n) {α : ℝ} (hα : α ∈ Set.Ioo 0 1) :
    IsIntervalAverage latticeLe (powerMean m hm1 (n := n)) ∧
      ¬ IsIntervalAverage (alphaPlusLe α) (powerMean m hm1 (n := n)) ∧
      ¬ IsIntervalAverage (alphaMinusLe α) (powerMean m hm1 (n := n)) :=
  ⟨isIntervalAverage_latticeLe_powerMean_of_odd hm hm1,
    alphaBetaLe_eq_alphaPlusLe hα.2 ▸
      not_isIntervalAverage_powerMean_alphaBetaLe hm1 (by omega) hn hα 1,
    alphaBetaLe_eq_alphaMinusLe hα.1 ▸
      not_isIntervalAverage_powerMean_alphaBetaLe hm1 (by omega) hn hα 0⟩

/-- Across the full parameter domain `α ∈ [0, 1)` of `alphaPlusLe`, for odd `m ≥ 3` (`1 ≤ m`) and
`n ≥ 2`, `powerMean m hm1` is an `alphaPlusLe α`-average if and only if `α = 0` (where
`alphaPlusLe 0 = lex1Le`). -/
theorem isIntervalAverage_powerMean_alphaPlusLe_iff {m : ℕ} (hm : Odd m) (hm1 : 1 ≤ m)
    (hm3 : 3 ≤ m) {n : ℕ} [NeZero n] (hn : 2 ≤ n) {α : ℝ} (hα : α ∈ Set.Ico 0 1) :
    IsIntervalAverage (alphaPlusLe α) (powerMean m hm1 (n := n)) ↔ α = 0 := by
  rw [← alphaBetaLe_eq_alphaPlusLe hα.2,
    isIntervalAverage_powerMean_alphaBetaLe_iff_of_odd hm hm1 hm3 hn ⟨hα.1, hα.2.le⟩
      ⟨zero_le_one, le_rfl⟩ hα.2.ne]
  exact ⟨fun h ↦ h.resolve_right hα.2.ne, Or.inl⟩

/-- Across the full parameter domain `α ∈ (0, 1]` of `alphaMinusLe`, for odd `m ≥ 3` (`1 ≤ m`) and
`n ≥ 2`, `powerMean m hm1` is an `alphaMinusLe α`-average if and only if `α = 1` (where
`alphaMinusLe 1 = lex2Le`). -/
theorem isIntervalAverage_powerMean_alphaMinusLe_iff {m : ℕ} (hm : Odd m) (hm1 : 1 ≤ m)
    (hm3 : 3 ≤ m) {n : ℕ} [NeZero n] (hn : 2 ≤ n) {α : ℝ} (hα : α ∈ Set.Ioc 0 1) :
    IsIntervalAverage (alphaMinusLe α) (powerMean m hm1 (n := n)) ↔ α = 1 := by
  rw [← alphaBetaLe_eq_alphaMinusLe hα.1,
    isIntervalAverage_powerMean_alphaBetaLe_iff_of_odd hm hm1 hm3 hn ⟨hα.1.le, hα.2⟩
      ⟨le_rfl, zero_le_one⟩ hα.1.ne']
  exact ⟨fun h ↦ h.resolve_left hα.1.ne', Or.inr⟩

/-- For every even `m` (`1 ≤ m`) and `n ≥ 1`, `powerMean m hm1` is not a `latticeLe`-average, not
an `alphaPlusLe α`-average for any `α ∈ [0, 1)`, and not an `alphaMinusLe α`-average for any
`α ∈ (0, 1]`. -/
theorem table3_powerMean_even {m : ℕ} (he : Even m) (hm1 : 1 ≤ m) {n : ℕ} [NeZero n] :
    ¬ IsIntervalAverage latticeLe (powerMean m hm1 (n := n)) ∧
      (∀ α ∈ Set.Ico 0 1, ¬ IsIntervalAverage (alphaPlusLe α) (powerMean m hm1 (n := n))) ∧
      (∀ α ∈ Set.Ioc 0 1, ¬ IsIntervalAverage (alphaMinusLe α) (powerMean m hm1 (n := n))) :=
  ⟨not_isIntervalAverage_latticeLe_powerMean_of_even he hm1,
    fun α hα ↦ by
      let _ := isAdmissibleOrder_alphaPlusLe hα
      exact not_isIntervalAverage_admissible_powerMean_of_even he hm1 (alphaPlusLe α),
    fun α hα ↦ by
      let _ := isAdmissibleOrder_alphaMinusLe hα
      exact not_isIntervalAverage_admissible_powerMean_of_even he hm1 (alphaMinusLe α)⟩

/-- On non-negative intervals (`PosInterval`), for every `m ≥ 2` (`1 ≤ m`, regardless of parity)
and `n ≥ 2`, `posPowerMean m hm1` is an average with respect to the induced `latticeLe`, `lex1Le`,
and `lex2Le` orders, and is not an average with respect to `alphaBetaLe α β` for any `α, β ∈ (0, 1)`
with `α ≠ β`. -/
theorem table4_posPowerMean {m : ℕ} (hm1 : 1 ≤ m) (hm2 : 2 ≤ m) {n : ℕ} [NeZero n] (hn : 2 ≤ n) :
    IsIntervalAverage (fun x y : PosInterval ↦ latticeLe x.1 y.1)
        (posPowerMean m hm1 (n := n)) ∧
      IsIntervalAverage (fun x y : PosInterval ↦ lex1Le x.1 y.1)
        (posPowerMean m hm1 (n := n)) ∧
      IsIntervalAverage (fun x y : PosInterval ↦ lex2Le x.1 y.1)
        (posPowerMean m hm1 (n := n)) ∧
      ∀ ⦃α β : ℝ⦄, α ∈ Set.Ioo 0 1 → β ∈ Set.Ioo 0 1 → α ≠ β →
        ¬ IsIntervalAverage (fun x y : PosInterval ↦ alphaBetaLe α β x.1 y.1)
          (posPowerMean m hm1 (n := n)) :=
  ⟨isIntervalAverage_latticeLe_posPowerMean hm1,
    isIntervalAverage_lex1Le_posPowerMean hm1,
    isIntervalAverage_lex2Le_posPowerMean hm1,
    fun _ β hα _ _ ↦ not_isIntervalAverage_posPowerMean_alphaBetaLe hm1 hm2 hn hα β⟩

end Papers.arxiv_2610_30138
