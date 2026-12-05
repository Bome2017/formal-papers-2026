module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ulvi Yurtsever, "Does the Hardin-Taylor
   Predictor Actually Predict the Future? Yes; but Only in Retrospect", arXiv:2608.13899,
   https://arxiv.org/abs/2608.13899. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_13899.Predictor

import Mathlib.Basic.Real.Basic

/-!
# Two-Function Sanity Check and Online/Offline Dichotomy

Formalizes Sections IV and V of Ulvi Yurtsever, *"Does the Hardin--Taylor Predictor Actually
Predict the Future? Yes; but Only in Retrospect"* (`arXiv:2608.13899`):

1. **The two-function sanity check (Section IV)**: for `S = ℝ`, the unit step `stepZeroOne`
   (`0` on `(-∞, 0)` and `1` on `[0, ∞)`) and the constant zero function `constZeroTraj` share
   identical strict past histories before `0`, hence identical time-`0` predictions `G(f_{<0})`,
   so `0 ∈ failureSet r stepZeroOne ∪ failureSet r constZeroTraj` for every strict well-order
   `r` on `ℝ → ℝ`. Both disjuncts are individually realizable by suitable well-orders, while for
   every `t > 0` the strict past histories differ (`pastHistory_stepZeroOne_ne_of_pos`).
2. **Online prediction versus offline verification (Section V)**: while `predictor r f t` depends
   only on the strict past `pastHistory f t` (`predictor_online_of_pastHistory_eq`), for any
   nontrivial state space `S`, well-order `r`, time `t`, and past history `h : Set.Iio t → S`,
   there exist continuations `f₁, f₂ ∈ continuationClass h` such that `t ∉ failureSet r f₁` and
   `t ∈ failureSet r f₂`. Hence no online predicate of `pastHistory f t` alone can decide
   membership in `failureSet r f` (`no_online_criterion_for_failureSet`).

## Main declarations

- `Papers.arxiv_2608_13899.stepZeroOne`, `Papers.arxiv_2608_13899.constZeroTraj`
- `Papers.arxiv_2608_13899.pastHistory_stepZeroOne_zero_eq`,
  `Papers.arxiv_2608_13899.predictor_stepZeroOne_zero_eq`
- `Papers.arxiv_2608_13899.zero_mem_failureSet_union_two_func`,
  `Papers.arxiv_2608_13899.not_both_succeedsAt_zero_two_func`,
  `Papers.arxiv_2608_13899.two_function_sanity_check`
- `Papers.arxiv_2608_13899.pastHistory_stepZeroOne_ne_of_pos`
- `Papers.arxiv_2608_13899.wellOrderWithMin`,
  `Papers.arxiv_2608_13899.exists_wellOrder_two_func_fail_f1_succ_f2`,
  `Papers.arxiv_2608_13899.exists_wellOrder_two_func_succ_f1_fail_f2`
- `Papers.arxiv_2608_13899.predictor_online_of_pastHistory_eq`,
  `Papers.arxiv_2608_13899.succeedsAt_selector_continuation`,
  `Papers.arxiv_2608_13899.exists_continuation_fail_at`,
  `Papers.arxiv_2608_13899.no_online_criterion_for_failureSet`

## Source correspondence

`Hardin_Taylor_for_arxiv.tex` (`arXiv:2608.13899`):

- Section IV (`A two-function sanity check`, L496–534):
  `stepZeroOne`, `constZeroTraj`, `pastHistory_stepZeroOne_zero_eq`,
  `predictor_stepZeroOne_zero_eq`, `zero_mem_failureSet_union_two_func`,
  `not_both_succeedsAt_zero_two_func`, `two_function_sanity_check`,
  `pastHistory_stepZeroOne_ne_of_pos`.
- Section V (`Online prediction and offline verification`, L535–549):
  `predictor_online_of_pastHistory_eq`, `succeedsAt_selector_continuation`,
  `exists_continuation_fail_at`, `no_online_criterion_for_failureSet`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2608_13899

/-! ### Section IV: A two-function sanity check -/

section TwoFunction

/-- The Heaviside-style step function `f₁ : ℝ → ℝ` equal to `0` on `(-∞, 0)` and `1` on
`[0, ∞)`. -/
noncomputable def stepZeroOne (x : ℝ) : ℝ :=
  (Set.Ici (0 : ℝ)).indicator (fun _ ↦ 1) x

/-- Unfolding identity for `stepZeroOne`. -/
theorem stepZeroOne_def :
    stepZeroOne = (Set.Ici (0 : ℝ)).indicator (fun _ ↦ (1 : ℝ)) := by
  rfl

/-- Pointwise evaluation of `stepZeroOne`. -/
@[simp]
theorem stepZeroOne_apply (x : ℝ) :
    stepZeroOne x = (Set.Ici (0 : ℝ)).indicator (fun _ ↦ (1 : ℝ)) x := by
  rfl

/-- Value of `stepZeroOne` for negative inputs. -/
theorem stepZeroOne_of_neg {x : ℝ} (hx : x < 0) : stepZeroOne x = 0 := by
  rw [stepZeroOne_apply, Set.indicator_of_notMem (Set.notMem_Ici.mpr hx)]

/-- Value of `stepZeroOne` for nonnegative inputs. -/
theorem stepZeroOne_of_nonneg {x : ℝ} (hx : 0 ≤ x) : stepZeroOne x = 1 := by
  rw [stepZeroOne_apply, Set.indicator_of_mem hx]

/-- The identically zero trajectory `f₂ : ℝ → ℝ`. -/
def constZeroTraj : ℝ → ℝ :=
  fun _ ↦ 0

/-- Unfolding identity for `constZeroTraj`. -/
theorem constZeroTraj_def : constZeroTraj = fun _ : ℝ ↦ (0 : ℝ) := by
  rfl

/-- Pointwise evaluation of `constZeroTraj`. -/
@[simp]
theorem constZeroTraj_apply (x : ℝ) : constZeroTraj x = 0 := by
  rfl

/-- `stepZeroOne` and `constZeroTraj` have the exact same strict past history before time `0`. -/
theorem pastHistory_stepZeroOne_zero_eq :
    pastHistory stepZeroOne 0 = pastHistory constZeroTraj 0 := by
  rw [pastHistory_eq_iff]
  intro s hs
  rw [stepZeroOne_of_neg hs, constZeroTraj_apply]

/-- The selector returns the same total trajectory on the time-`0` past histories of
`stepZeroOne` and `constZeroTraj`. -/
theorem selector_stepZeroOne_zero_eq (r : (ℝ → ℝ) → (ℝ → ℝ) → Prop) [IsWellOrder (ℝ → ℝ) r] :
    selector r (pastHistory stepZeroOne 0) = selector r (pastHistory constZeroTraj 0) := by
  rw [pastHistory_stepZeroOne_zero_eq]

/-- The rolling predictors of `stepZeroOne` and `constZeroTraj` at time `0` are identical. -/
theorem predictor_stepZeroOne_zero_eq (r : (ℝ → ℝ) → (ℝ → ℝ) → Prop) [IsWellOrder (ℝ → ℝ) r] :
    predictor r stepZeroOne 0 = predictor r constZeroTraj 0 :=
  predictor_eq_of_pastHistory_eq r pastHistory_stepZeroOne_zero_eq

/-- For any well-order `r` on `ℝ → ℝ`, time `0` lies in the failure set of at least one of
`stepZeroOne` and `constZeroTraj`. -/
theorem zero_mem_failureSet_union_two_func (r : (ℝ → ℝ) → (ℝ → ℝ) → Prop)
    [IsWellOrder (ℝ → ℝ) r] :
    (0 : ℝ) ∈ failureSet r stepZeroOne ∪ failureSet r constZeroTraj := by
  classical
  have heq := predictor_stepZeroOne_zero_eq r
  by_cases h0 : predictor r stepZeroOne 0 0 = 0
  · refine Or.inl (pointwise_failure_mem_failureSet r ?_)
    rw [h0, stepZeroOne_of_nonneg le_rfl]
    norm_num
  · refine Or.inr (pointwise_failure_mem_failureSet r ?_)
    rw [← heq, constZeroTraj_apply]
    exact h0

/-- Equivalently, the predictor cannot succeed at time `0` on both `stepZeroOne` and
`constZeroTraj`. -/
theorem not_both_succeedsAt_zero_two_func (r : (ℝ → ℝ) → (ℝ → ℝ) → Prop)
    [IsWellOrder (ℝ → ℝ) r] :
    ¬ (SucceedsAt r stepZeroOne 0 ∧ SucceedsAt r constZeroTraj 0) := by
  rintro ⟨hs₁, hs₂⟩
  rcases zero_mem_failureSet_union_two_func r with hf₁ | hf₂
  · exact (succeedsAt_iff_not_mem_failureSet r).mp hs₁ hf₁
  · exact (succeedsAt_iff_not_mem_failureSet r).mp hs₂ hf₂

/-- **Two-function sanity check (Proposition IV.1)**: `stepZeroOne` and `constZeroTraj` share
the same past history before `0`, hence yield the same selector output `G(f_{<0})` and rolling
prediction at time `0`, forcing `0 ∈ failureSet r stepZeroOne ∪ failureSet r constZeroTraj`. -/
theorem two_function_sanity_check (r : (ℝ → ℝ) → (ℝ → ℝ) → Prop) [IsWellOrder (ℝ → ℝ) r] :
    pastHistory stepZeroOne 0 = pastHistory constZeroTraj 0 ∧
      selector r (pastHistory stepZeroOne 0) = selector r (pastHistory constZeroTraj 0) ∧
      predictor r stepZeroOne 0 = predictor r constZeroTraj 0 ∧
      (0 : ℝ) ∈ failureSet r stepZeroOne ∪ failureSet r constZeroTraj :=
  ⟨pastHistory_stepZeroOne_zero_eq, selector_stepZeroOne_zero_eq r,
    predictor_stepZeroOne_zero_eq r, zero_mem_failureSet_union_two_func r⟩

/-- Contrast for positive times `t > 0`: the strict past histories of `stepZeroOne` and
`constZeroTraj` before `t` are distinct, since they disagree at `0 ∈ [0, t)`. -/
theorem pastHistory_stepZeroOne_ne_of_pos {t : ℝ} (ht : 0 < t) :
    pastHistory stepZeroOne t ≠ pastHistory constZeroTraj t := by
  intro heq
  have h0 := (pastHistory_eq_iff.mp heq) 0 ht
  rw [stepZeroOne_of_nonneg le_rfl, constZeroTraj_apply] at h0
  norm_num at h0

/-- Modifying a strict relation `r` on `α` to place a designated element `a₀` strictly below all
other elements. -/
def wellOrderWithMin {α : Type*} (a₀ : α) (r : α → α → Prop) (x y : α) : Prop :=
  (x = a₀ ∧ y ≠ a₀) ∨ (x ≠ a₀ ∧ y ≠ a₀ ∧ r x y)

/-- Unfolding identity for `wellOrderWithMin`. -/
theorem wellOrderWithMin_def {α : Type*} (a₀ : α) (r : α → α → Prop) (x y : α) :
    wellOrderWithMin a₀ r x y = ((x = a₀ ∧ y ≠ a₀) ∨ (x ≠ a₀ ∧ y ≠ a₀ ∧ r x y)) := by
  rfl

/-- Unfolding equivalence for `wellOrderWithMin`. -/
theorem wellOrderWithMin_iff {α : Type*} (a₀ : α) (r : α → α → Prop) (x y : α) :
    wellOrderWithMin a₀ r x y ↔ (x = a₀ ∧ y ≠ a₀) ∨ (x ≠ a₀ ∧ y ≠ a₀ ∧ r x y) := by
  rfl

/-- If `r` is a strict well-order on `α`, then `wellOrderWithMin a₀ r` is also a strict well-order
on `α` (with `a₀` as its minimum element). -/
theorem isWellOrder_wellOrderWithMin {α : Type*} (a₀ : α) (r : α → α → Prop)
    [hr : IsWellOrder α r] :
    IsWellOrder α (wellOrderWithMin a₀ r) := by
  classical
  refine { toTrichotomous := ⟨fun x y hxy hyx ↦ ?_⟩, wf := ?_ }
  · by_cases hxa : x = a₀
    · by_cases hya : y = a₀
      · exact hxa.trans hya.symm
      · exact False.elim (hxy ((wellOrderWithMin_iff _ _ _ _).mpr (Or.inl ⟨hxa, hya⟩)))
    · by_cases hya : y = a₀
      · exact False.elim (hyx ((wellOrderWithMin_iff _ _ _ _).mpr (Or.inl ⟨hya, hxa⟩)))
      · exact hr.trichotomous x y
          (fun h ↦ hxy ((wellOrderWithMin_iff _ _ _ _).mpr (Or.inr ⟨hxa, hya, h⟩)))
          (fun h ↦ hyx ((wellOrderWithMin_iff _ _ _ _).mpr (Or.inr ⟨hya, hxa, h⟩)))
  · refine WellFounded.intro fun x ↦ ?_
    have hacc_ne : ∀ z, z ≠ a₀ → Acc (wellOrderWithMin a₀ r) z := by
      intro z
      refine hr.wf.induction (C := fun w ↦ w ≠ a₀ → Acc (wellOrderWithMin a₀ r) w) z
        fun w ih _ ↦ ?_
      refine Acc.intro w fun y hy ↦ ?_
      rw [wellOrderWithMin_iff] at hy
      rcases hy with ⟨hy_eq, _⟩ | ⟨hya, _, hyw⟩
      · refine Acc.intro y fun u hu ↦ ?_
        rw [wellOrderWithMin_iff] at hu
        rcases hu with ⟨_, ha⟩ | ⟨_, ha, _⟩ <;> exact False.elim (ha hy_eq)
      · exact ih y hyw hya
    by_cases hxa : x = a₀
    · refine Acc.intro x fun u hu ↦ ?_
      rw [wellOrderWithMin_iff] at hu
      rcases hu with ⟨_, ha⟩ | ⟨_, ha, _⟩ <;> exact False.elim (ha hxa)
    · exact hacc_ne x hxa

/-- `a₀` is minimal under `wellOrderWithMin a₀ r`, so `selector` chooses `a₀` whenever `a₀` belongs
to `continuationClass h`. -/
theorem selector_wellOrderWithMin_eq {S : Type*} (a₀ : ℝ → S)
    (r : (ℝ → S) → (ℝ → S) → Prop) {t : ℝ} (h : Set.Iio t → S)
    (ha₀ : a₀ ∈ continuationClass h)
    [IsWellOrder (ℝ → S) (wellOrderWithMin a₀ r)] :
    selector (wellOrderWithMin a₀ r) h = a₀ := by
  classical
  rw [selector_eq_iff]
  refine ⟨ha₀, fun g _ ↦ ?_⟩
  by_cases hga : g = a₀
  · rw [hga]
    exact woLe_refl _ _
  · exact woLe_of_lt ((wellOrderWithMin_iff a₀ r a₀ g).mpr (Or.inl ⟨rfl, hga⟩))

/-- Sharpness of `zero_mem_failureSet_union_two_func` (case 1): there exists a well-order `r` on
`ℝ → ℝ` under which `stepZeroOne` fails at `0` while `constZeroTraj` succeeds at `0`. -/
theorem exists_wellOrder_two_func_fail_f1_succ_f2 :
    ∃ r : (ℝ → ℝ) → (ℝ → ℝ) → Prop, ∃ _ : IsWellOrder (ℝ → ℝ) r,
      (0 : ℝ) ∈ failureSet r stepZeroOne ∧
      (0 : ℝ) ∉ failureSet r constZeroTraj := by
  let r := wellOrderWithMin constZeroTraj (WellOrderingRel : (ℝ → ℝ) → (ℝ → ℝ) → Prop)
  have hwo : IsWellOrder (ℝ → ℝ) r := isWellOrder_wellOrderWithMin constZeroTraj WellOrderingRel
  have hpred2 : predictor r constZeroTraj 0 = constZeroTraj := by
    rw [predictor_def]
    exact selector_wellOrderWithMin_eq constZeroTraj WellOrderingRel
      (pastHistory constZeroTraj 0) (mem_continuationClass_pastHistory constZeroTraj 0)
  have hsucc2 : (0 : ℝ) ∉ failureSet r constZeroTraj := by
    rw [not_mem_failureSet_iff]
    refine ⟨1, one_pos, fun s _ ↦ ?_⟩
    rw [hpred2]
  have hfail1 : (0 : ℝ) ∈ failureSet r stepZeroOne := by
    rcases zero_mem_failureSet_union_two_func r with h1 | h2
    · exact h1
    · exact False.elim (hsucc2 h2)
  exact ⟨r, hwo, hfail1, hsucc2⟩

/-- Sharpness of `zero_mem_failureSet_union_two_func` (case 2): there exists a well-order `r` on
`ℝ → ℝ` under which `stepZeroOne` succeeds at `0` while `constZeroTraj` fails at `0`. -/
theorem exists_wellOrder_two_func_succ_f1_fail_f2 :
    ∃ r : (ℝ → ℝ) → (ℝ → ℝ) → Prop, ∃ _ : IsWellOrder (ℝ → ℝ) r,
      (0 : ℝ) ∉ failureSet r stepZeroOne ∧
      (0 : ℝ) ∈ failureSet r constZeroTraj := by
  let r := wellOrderWithMin stepZeroOne (WellOrderingRel : (ℝ → ℝ) → (ℝ → ℝ) → Prop)
  have hwo : IsWellOrder (ℝ → ℝ) r := isWellOrder_wellOrderWithMin stepZeroOne WellOrderingRel
  have hpred1 : predictor r stepZeroOne 0 = stepZeroOne := by
    rw [predictor_def]
    exact selector_wellOrderWithMin_eq stepZeroOne WellOrderingRel
      (pastHistory stepZeroOne 0) (mem_continuationClass_pastHistory stepZeroOne 0)
  have hsucc1 : (0 : ℝ) ∉ failureSet r stepZeroOne := by
    rw [not_mem_failureSet_iff]
    refine ⟨1, one_pos, fun s _ ↦ ?_⟩
    rw [hpred1]
  have hfail2 : (0 : ℝ) ∈ failureSet r constZeroTraj := by
    rcases zero_mem_failureSet_union_two_func r with h1 | h2
    · exact False.elim (hsucc1 h1)
    · exact h2
  exact ⟨r, hwo, hsucc1, hfail2⟩

end TwoFunction

/-! ### Section V: Online prediction and offline verification -/

section OnlineOffline

/-- **Online causality of the Hardin–Taylor predictor (Section V)**: at time `t`, `predictor r f t`
depends solely on the strict past history `pastHistory f t`. -/
theorem predictor_online_of_pastHistory_eq {S : Type*} (r : (ℝ → S) → (ℝ → S) → Prop)
    [IsWellOrder (ℝ → S) r] {f₁ f₂ : ℝ → S} {t : ℝ}
    (h : pastHistory f₁ t = pastHistory f₂ t) :
    predictor r f₁ t = predictor r f₂ t :=
  predictor_eq_of_pastHistory_eq r h

/-- The selected continuation `selector r h` itself belongs to `continuationClass h`, succeeds at
time `t`, and has no failure times on `[t, ∞)`. -/
theorem succeedsAt_selector_continuation {S : Type*} (r : (ℝ → S) → (ℝ → S) → Prop)
    [IsWellOrder (ℝ → S) r] {t : ℝ} (h : Set.Iio t → S) :
    selector r h ∈ continuationClass h ∧
      t ∉ failureSet r (selector r h) ∧
      SucceedsAt r (selector r h) t ∧
      failureSet r (selector r h) ∩ Set.Ici t = ∅ := by
  have hmem : selector r h ∈ continuationClass h := selector_mem_continuationClass r h
  have hfail : failureSet r (selector r h) ∩ Set.Ici t = ∅ := by
    refine Set.eq_empty_iff_forall_notMem.mpr fun s ⟨hsf, hts⟩ ↦ ?_
    obtain ⟨u, _, hne⟩ := ((mem_failureSet_iff r).mp hsf) 1 one_pos
    exact hne (congrFun (predictor_idem_of_le r hts h) u)
  have ht_not : t ∉ failureSet r (selector r h) :=
    fun ht ↦ Set.eq_empty_iff_forall_notMem.mp hfail t ⟨ht, le_rfl⟩
  have hsucc : SucceedsAt r (selector r h) t :=
    (succeedsAt_iff_not_mem_failureSet r).mpr ht_not
  exact ⟨hmem, ht_not, hsucc, hfail⟩

/-- Whenever `S` is nontrivial, every partial history `h : Set.Iio t → S` also admits a
continuation `f ∈ continuationClass h` that fails at time `t` (indeed pointwise at `t`). -/
theorem exists_continuation_fail_at {S : Type*} [Nontrivial S] (r : (ℝ → S) → (ℝ → S) → Prop)
    [IsWellOrder (ℝ → S) r] {t : ℝ} (h : Set.Iio t → S) :
    ∃ f ∈ continuationClass h, t ∈ failureSet r f ∧ ¬ SucceedsAt r f t := by
  classical
  obtain ⟨y, hy⟩ := exists_ne (selector r h t)
  let f : ℝ → S := fun s ↦ if hs : s < t then h ⟨s, hs⟩ else y
  have hf_mem : f ∈ continuationClass h := by
    rw [mem_continuationClass_iff_forall]
    intro s hs
    simp [f, hs]
  have hf_pred : predictor r f t = selector r h := by
    rw [predictor_def, mem_continuationClass_iff.mp hf_mem]
  have hfail : t ∈ failureSet r f := by
    refine pointwise_failure_mem_failureSet r ?_
    rw [hf_pred]
    simp [f, hy.symm]
  exact ⟨f, hf_mem, hfail, fun hs ↦ (succeedsAt_iff_not_mem_failureSet r).mp hs hfail⟩

/-- **Offline nature of the failure set (Section V)**: for any nontrivial state space `S`, any
well-order `r` on `ℝ → S`, and any time `t : ℝ`, no predicate `D : (Set.Iio t → S) → Prop`
depending only on the strict past history `pastHistory f t` can characterize either
`t ∉ failureSet r f` or `t ∈ failureSet r f`. -/
theorem no_online_criterion_for_failureSet {S : Type*} [Nontrivial S]
    (r : (ℝ → S) → (ℝ → S) → Prop) [IsWellOrder (ℝ → S) r] (t : ℝ)
    (D : (Set.Iio t → S) → Prop) :
    (¬ ∀ f : ℝ → S, D (pastHistory f t) ↔ t ∉ failureSet r f) ∧
      (¬ ∀ f : ℝ → S, D (pastHistory f t) ↔ t ∈ failureSet r f) := by
  let h₀ : Set.Iio t → S := fun _ ↦ Classical.arbitrary S
  obtain ⟨hmem_s, hsucc, _, _⟩ := succeedsAt_selector_continuation r h₀
  obtain ⟨f_fail, hmem_f, hfail, _⟩ := exists_continuation_fail_at r h₀
  rw [mem_continuationClass_iff] at hmem_s hmem_f
  refine ⟨fun hD ↦ ?_, fun hD ↦ ?_⟩
  · have hs : D (pastHistory (selector r h₀) t) := (hD (selector r h₀)).mpr hsucc
    rw [hmem_s] at hs
    have hs' : D (pastHistory f_fail t) := hmem_f.symm ▸ hs
    exact (hD f_fail).mp hs' hfail
  · have hf : D (pastHistory f_fail t) := (hD f_fail).mpr hfail
    rw [hmem_f] at hf
    have hf' : D (pastHistory (selector r h₀) t) := hmem_s.symm ▸ hf
    exact hsucc ((hD (selector r h₀)).mp hf')

end OnlineOffline

end Papers.arxiv_2608_13899
