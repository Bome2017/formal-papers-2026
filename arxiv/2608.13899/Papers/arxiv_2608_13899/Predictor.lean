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

public import PaperLib.Topology.Order.WellOrderedSet
public import Mathlib.Order.WellFounded

import Mathlib.Basic.Real.Basic
import Mathlib.SetTheory.Cardinal.Order

/-!
# The Hardin–Taylor Predictor, Monotonicity, and Failure-Set Smallness

Formalizes Sections II and III of Ulvi Yurtsever, *"Does the Hardin--Taylor Predictor Actually
Predict the Future? Yes; but Only in Retrospect"* (`arXiv:2608.13899`):

1. **Past histories and continuation classes** (`pastHistory`, `continuationClass`): for a state
   type `S`, a trajectory `f : ℝ → S`, and a time `t : ℝ`, `pastHistory f t` is the restriction
   `f ↾ (-∞, t)` on `Set.Iio t`, and `continuationClass h` is the nonempty collection of all total
   trajectories extending a partial history `h : Set.Iio t → S`.
2. **Well-ordered past selector and rolling predictor** (`woLe`, `selector`, `predictor`): given a
   strict well-order `r` on `ℝ → S` (whose existence for any `S` is recorded by
   `exists_isWellOrder_traj`), `selector r h` picks the `r`-least element of `continuationClass h`,
   and `predictor r f t` is `selector r (pastHistory f t)`.
3. **Failure/success definition and monotonicity** (`SucceedsAt`, `failureSet`,
   `predictor_woLe_of_le`, `predictor_lt_of_disagree`): the right-interval failure set `P_f` and
   its monotonicity engine.
4. **Hardin–Taylor theorem and course-correction anchoring** (`failureSet_isWF`,
   `failureSet_countable`, `failureSet_isNowhereDense`, `hardinTaylor_theorem`,
   `courseCorrection_anchoring`): `P_f` is well-ordered in `ℝ`, hence countable and nowhere dense
   (via `PaperLib.Topology.Order.WellOrderedSet`), and between consecutive failure times
   the rolling predictor remains anchored and agrees with `f`.

## Main declarations

- `Papers.arxiv_2608_13899.pastHistory`, `Papers.arxiv_2608_13899.continuationClass`,
  `Papers.arxiv_2608_13899.woLe`, `Papers.arxiv_2608_13899.selector`,
  `Papers.arxiv_2608_13899.predictor`
- `Papers.arxiv_2608_13899.SucceedsAt`, `Papers.arxiv_2608_13899.failureSet`
- `Papers.arxiv_2608_13899.exists_isWellOrder_traj`
- `Papers.arxiv_2608_13899.predictor_woLe_of_lt`,
  `Papers.arxiv_2608_13899.predictor_lt_of_disagree`
- `Papers.arxiv_2608_13899.failureSet_isWF`, `Papers.arxiv_2608_13899.failureSet_countable`,
  `Papers.arxiv_2608_13899.failureSet_isNowhereDense`,
  `Papers.arxiv_2608_13899.hardinTaylor_theorem`
- `Papers.arxiv_2608_13899.courseCorrection_anchoring`,
  `Papers.arxiv_2608_13899.predictor_eq_self_of_no_later_failure`

## Source correspondence

`Hardin_Taylor_for_arxiv.tex` (`arXiv:2608.13899`):

- Section II (`Notation and definition of the predictor`, L371–435):
  `pastHistory`, `continuationClass`, `selector`, `predictor`, `SucceedsAt`, `failureSet`,
  `courseCorrection_anchoring`, `predictor_eq_self_of_no_later_failure`.
- Section III (`The Hardin--Taylor mechanism`, L436–494):
  `predictor_woLe_of_lt`, `predictor_lt_of_disagree` (Lemma III.1),
  `failureSet_isWF`, `failureSet_countable`, `failureSet_isNowhereDense`,
  `hardinTaylor_theorem` (Theorem III.2).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2608_13899

/-! ### Past histories and continuation classes -/

section PastHistory

variable {S : Type*}

/-- The strict past history of a trajectory `f : ℝ → S` prior to time `t : ℝ`, namely the
restriction of `f` to `(-∞, t)`. -/
def pastHistory (f : ℝ → S) (t : ℝ) : Set.Iio t → S :=
  fun s ↦ f s.1

/-- Unfolding identity for `pastHistory`. -/
theorem pastHistory_def (f : ℝ → S) (t : ℝ) :
    pastHistory f t = fun s : Set.Iio t ↦ f s.1 := by
  rfl

/-- Pointwise evaluation of `pastHistory`. -/
@[simp]
theorem pastHistory_apply (f : ℝ → S) (t : ℝ) (s : Set.Iio t) :
    pastHistory f t s = f s.1 := by
  rfl

/-- Two trajectories have the same strict past history prior to `t` if and only if they agree at
every time `s < t`. -/
theorem pastHistory_eq_iff {f g : ℝ → S} {t : ℝ} :
    pastHistory f t = pastHistory g t ↔ ∀ s < t, f s = g s :=
  ⟨fun h s hs ↦ congrFun h ⟨s, hs⟩, fun h ↦ funext fun s ↦ h s.1 s.2⟩

/-- Equality of strict past histories prior to `t` expressed as `Set.EqOn` on `Set.Iio t`. -/
theorem pastHistory_eq_iff_eqOn {f g : ℝ → S} {t : ℝ} :
    pastHistory f t = pastHistory g t ↔ Set.EqOn f g (Set.Iio t) :=
  pastHistory_eq_iff

/-- The continuation class of all total trajectories `g : ℝ → S` matching a given partial past
history `h : Set.Iio t → S`. -/
def continuationClass {t : ℝ} (h : Set.Iio t → S) : Set (ℝ → S) :=
  {g | pastHistory g t = h}

/-- Unfolding identity for `continuationClass`. -/
theorem continuationClass_def {t : ℝ} (h : Set.Iio t → S) :
    continuationClass h = {g | pastHistory g t = h} := by
  rfl

/-- Membership characterization for `continuationClass`. -/
@[simp]
theorem mem_continuationClass_iff {t : ℝ} {h : Set.Iio t → S} {g : ℝ → S} :
    g ∈ continuationClass h ↔ pastHistory g t = h := by
  rfl

/-- Pointwise characterization of membership in `continuationClass`. -/
theorem mem_continuationClass_iff_forall {t : ℝ} {h : Set.Iio t → S} {g : ℝ → S} :
    g ∈ continuationClass h ↔ ∀ (s : ℝ) (hs : s < t), g s = h ⟨s, hs⟩ :=
  ⟨fun hg s hs ↦ congrFun hg ⟨s, hs⟩, fun hg ↦ funext fun s ↦ hg s.1 s.2⟩

/-- Every trajectory `f` belongs to the continuation class of its own strict past history at `t`.
-/
theorem mem_continuationClass_pastHistory (f : ℝ → S) (t : ℝ) :
    f ∈ continuationClass (pastHistory f t) := by
  rw [mem_continuationClass_iff]

/-- Every partial history `h : Set.Iio t → S` extends to at least one total trajectory `ℝ → S`,
using a state value read at `t - 1 < t` outside `(-∞, t)`. -/
theorem continuationClass_nonempty {t : ℝ} (h : Set.Iio t → S) :
    (continuationClass h).Nonempty := by
  classical
  let s₀ : S := h ⟨t - 1, sub_one_lt t⟩
  refine ⟨fun x ↦ if hx : x < t then h ⟨x, hx⟩ else s₀, ?_⟩
  rw [mem_continuationClass_iff_forall]
  intro s hs
  simp [hs]

/-- Continuation classes are antitone in the cut time: if `s ≤ t`, any continuation of
`pastHistory f t` is also a continuation of `pastHistory f s`. -/
theorem continuationClass_subset_of_le {s t : ℝ} (hst : s ≤ t) (f : ℝ → S) :
    continuationClass (pastHistory f t) ⊆ continuationClass (pastHistory f s) := by
  intro g hg
  rw [mem_continuationClass_iff, pastHistory_eq_iff] at hg ⊢
  intro u hus
  exact hg u (hus.trans_le hst)

end PastHistory

/-! ### Reflexive well-order closure, selector, and rolling predictor -/

section WellOrder

/-- The reflexive closure `r x y ∨ x = y` of a strict relation `r`, corresponding to `⊴`. -/
def woLe {α : Type*} (r : α → α → Prop) (x y : α) : Prop :=
  r x y ∨ x = y

/-- Unfolding identity for `woLe`. -/
theorem woLe_def {α : Type*} (r : α → α → Prop) (x y : α) :
    woLe r x y = (r x y ∨ x = y) := by
  rfl

/-- Unfolding equivalence for `woLe`. -/
theorem woLe_iff {α : Type*} (r : α → α → Prop) (x y : α) :
    woLe r x y ↔ r x y ∨ x = y := by
  rfl

/-- Reflexivity of `woLe`. -/
@[simp]
theorem woLe_refl {α : Type*} (r : α → α → Prop) (x : α) : woLe r x x :=
  Or.inr rfl

/-- Strict order implies reflexive closure `woLe`. -/
theorem woLe_of_lt {α : Type*} {r : α → α → Prop} {x y : α} (h : r x y) : woLe r x y :=
  Or.inl h

/-- Strict inequality from `woLe` and distinctness. -/
theorem lt_of_woLe_of_ne {α : Type*} {r : α → α → Prop} {x y : α}
    (hle : woLe r x y) (hne : x ≠ y) : r x y :=
  hle.resolve_right hne

/-- Transitivity of `woLe` under a strict well-order. -/
theorem woLe_trans {α : Type*} {r : α → α → Prop} [IsWellOrder α r] {x y z : α}
    (hxy : woLe r x y) (hyz : woLe r y z) : woLe r x z := by
  rcases hxy with hxy | rfl
  · rcases hyz with hyz | rfl
    · exact Or.inl (trans_of r hxy hyz)
    · exact Or.inl hxy
  · exact hyz

/-- Antisymmetry of `woLe` under a strict well-order. -/
theorem woLe_antisymm {α : Type*} {r : α → α → Prop} [IsWellOrder α r] {x y : α}
    (hxy : woLe r x y) (hyx : woLe r y x) : x = y := by
  rcases hxy with hxy | rfl
  · rcases hyx with hyx | rfl
    · exact False.elim (irrefl_of r x (trans_of r hxy hyx))
    · rfl
  · rfl

/-- Every type of trajectories `ℝ → S` admits a strict well-order (by Zermelo's well-ordering
theorem). -/
theorem exists_isWellOrder_traj (S : Type*) :
    ∃ r : (ℝ → S) → (ℝ → S) → Prop, IsWellOrder (ℝ → S) r :=
  ⟨WellOrderingRel, inferInstance⟩

end WellOrder

section SelectorPredictor

variable {S : Type*} (r : (ℝ → S) → (ℝ → S) → Prop) [hr : IsWellOrder (ℝ → S) r]

/-- The Hardin–Taylor well-ordered past selector `G(h)`, returning the `r`-least total trajectory
in `continuationClass h`. -/
noncomputable def selector {t : ℝ} (h : Set.Iio t → S) : ℝ → S :=
  hr.wf.min (continuationClass h) (continuationClass_nonempty h)

/-- Unfolding identity for `selector`. -/
theorem selector_def {t : ℝ} (h : Set.Iio t → S) :
    selector r h = hr.wf.min (continuationClass h) (continuationClass_nonempty h) := by
  rfl

/-- The selected trajectory `selector r h` belongs to `continuationClass h`. -/
theorem selector_mem_continuationClass {t : ℝ} (h : Set.Iio t → S) :
    selector r h ∈ continuationClass h :=
  hr.wf.min_mem (continuationClass h) (continuationClass_nonempty h)

/-- The selected trajectory agrees with the given past history `h` on `(-∞, t)`. -/
@[simp]
theorem pastHistory_selector {t : ℝ} (h : Set.Iio t → S) :
    pastHistory (selector r h) t = h :=
  (mem_continuationClass_iff.mp (selector_mem_continuationClass r h))

/-- Pointwise evaluation of `selector r h` at any time `s < t`. -/
theorem selector_apply_of_lt {t : ℝ} (h : Set.Iio t → S) {s : ℝ} (hs : s < t) :
    selector r h s = h ⟨s, hs⟩ :=
  congrFun (pastHistory_selector r h) ⟨s, hs⟩

/-- Minimality of `selector r h`: for every `g ∈ continuationClass h`, `woLe r (selector r h) g`.
-/
theorem selector_woLe {t : ℝ} (h : Set.Iio t → S) {g : ℝ → S} (hg : g ∈ continuationClass h) :
    woLe r (selector r h) g := by
  by_cases heq : selector r h = g
  · exact Or.inr heq
  · refine Or.inl ?_
    by_contra hnot
    have hgt : r g (selector r h) :=
      by_contra fun hgt' ↦ heq (hr.trichotomous (selector r h) g hnot hgt')
    exact hr.wf.not_lt_min (continuationClass h) hg hgt

/-- Unique characterization of `selector r h` as the `woLe r`-least member of
`continuationClass h`. -/
theorem selector_eq_iff {t : ℝ} (h : Set.Iio t → S) {g : ℝ → S} :
    selector r h = g ↔ g ∈ continuationClass h ∧ ∀ g' ∈ continuationClass h, woLe r g g' := by
  constructor
  · rintro rfl
    exact ⟨selector_mem_continuationClass r h, fun g' hg' ↦ selector_woLe r h hg'⟩
  · rintro ⟨hg, hmin⟩
    exact woLe_antisymm (selector_woLe r h hg) (hmin _ (selector_mem_continuationClass r h))

/-- The Hardin–Taylor rolling predictor `g_t^f := G(f_{<t})` of `f` at time `t`. -/
noncomputable def predictor (f : ℝ → S) (t : ℝ) : ℝ → S :=
  selector r (pastHistory f t)

/-- Unfolding identity for `predictor`. -/
theorem predictor_def (f : ℝ → S) (t : ℝ) :
    predictor r f t = selector r (pastHistory f t) := by
  rfl

/-- The prediction `predictor r f t` belongs to `continuationClass (pastHistory f t)`. -/
theorem predictor_mem_continuationClass (f : ℝ → S) (t : ℝ) :
    predictor r f t ∈ continuationClass (pastHistory f t) :=
  selector_mem_continuationClass r (pastHistory f t)

/-- Past compatibility of the rolling predictor: `(predictor r f t)_{<t} = f_{<t}`. -/
@[simp]
theorem pastHistory_predictor (f : ℝ → S) (t : ℝ) :
    pastHistory (predictor r f t) t = pastHistory f t :=
  pastHistory_selector r (pastHistory f t)

/-- Pointwise past agreement: `predictor r f t s = f s` for all `s < t`. -/
theorem predictor_apply_of_lt (f : ℝ → S) {s t : ℝ} (hst : s < t) :
    predictor r f t s = f s :=
  selector_apply_of_lt r (pastHistory f t) hst

/-- Minimality against the realized trajectory: `woLe r (predictor r f t) f`. -/
theorem predictor_woLe_self (f : ℝ → S) (t : ℝ) :
    woLe r (predictor r f t) f :=
  selector_woLe r (pastHistory f t) (mem_continuationClass_pastHistory f t)

/-- Online causality: if `f₁` and `f₂` share the same strict past history before `t`, they yield
the exact same prediction at time `t`. -/
theorem predictor_eq_of_pastHistory_eq {f₁ f₂ : ℝ → S} {t : ℝ}
    (h : pastHistory f₁ t = pastHistory f₂ t) :
    predictor r f₁ t = predictor r f₂ t := by
  simp only [predictor_def, h]

/-- Forward idempotence of selected continuations: if `q = selector r h` for `h : Set.Iio t₀ → S`
and `t₀ ≤ s`, then `predictor r q s = q`. -/
theorem predictor_idem_of_le {t₀ s : ℝ} (hts : t₀ ≤ s) (h : Set.Iio t₀ → S) :
    predictor r (selector r h) s = selector r h := by
  rw [predictor_def, selector_eq_iff]
  refine ⟨mem_continuationClass_pastHistory _ _, fun g hg ↦ ?_⟩
  have hg_sub : continuationClass (pastHistory (selector r h) s) ⊆ continuationClass h := by
    intro u hu
    rw [mem_continuationClass_iff, pastHistory_eq_iff] at hu
    rw [mem_continuationClass_iff_forall]
    intro v hvt
    rw [hu v (hvt.trans_le hts)]
    exact selector_apply_of_lt r h hvt
  exact selector_woLe r h (hg_sub hg)

/-- Forward idempotence of `predictor`: if `t ≤ s`, predicting on `predictor r f t` at time `s`
returns `predictor r f t`. -/
theorem predictor_predictor_of_le (f : ℝ → S) {t s : ℝ} (hts : t ≤ s) :
    predictor r (predictor r f t) s = predictor r f t :=
  predictor_idem_of_le r hts (pastHistory f t)

/-! ### Failure/success sets and monotonicity -/

/-- The Hardin–Taylor predictor of `f` at time `t` succeeds if there exists `ε > 0` such that
`predictor r f t` agrees with `f` on `[t, t + ε)`. -/
def SucceedsAt (f : ℝ → S) (t : ℝ) : Prop :=
  ∃ ε > 0, Set.EqOn (predictor r f t) f (Set.Ico t (t + ε))

/-- Unfolding identity for `SucceedsAt`. -/
theorem succeedsAt_def (f : ℝ → S) (t : ℝ) :
    SucceedsAt r f t = ∃ ε > 0, Set.EqOn (predictor r f t) f (Set.Ico t (t + ε)) := by
  rfl

/-- Unfolding equivalence for `SucceedsAt`. -/
theorem succeedsAt_iff (f : ℝ → S) (t : ℝ) :
    SucceedsAt r f t ↔ ∃ ε > 0, Set.EqOn (predictor r f t) f (Set.Ico t (t + ε)) := by
  rfl

/-- The right-interval failure set `P_f` consisting of times `t` at which `predictor r f t` fails
to agree with `f` on every right half-open interval `[t, t + ε)`. -/
def failureSet (f : ℝ → S) : Set ℝ :=
  {t | ∀ ε > 0, ∃ s ∈ Set.Ico t (t + ε), predictor r f t s ≠ f s}

/-- Unfolding identity for `failureSet`. -/
theorem failureSet_def (f : ℝ → S) :
    failureSet r f = {t | ∀ ε > 0, ∃ s ∈ Set.Ico t (t + ε), predictor r f t s ≠ f s} := by
  rfl

/-- Membership characterization for `failureSet`. -/
@[simp]
theorem mem_failureSet_iff {f : ℝ → S} {t : ℝ} :
    t ∈ failureSet r f ↔ ∀ ε > 0, ∃ s ∈ Set.Ico t (t + ε), predictor r f t s ≠ f s := by
  rfl

/-- Complement membership characterization for `failureSet`. -/
theorem not_mem_failureSet_iff {f : ℝ → S} {t : ℝ} :
    t ∉ failureSet r f ↔ ∃ ε > 0, Set.EqOn (predictor r f t) f (Set.Ico t (t + ε)) := by
  rw [mem_failureSet_iff]
  constructor
  · intro h
    push Not at h
    obtain ⟨ε, hε, hEq⟩ := h
    exact ⟨ε, hε, fun _ hs ↦ hEq _ hs⟩
  · rintro ⟨ε, hε, hEq⟩ hfail
    obtain ⟨s, hs, hne⟩ := hfail ε hε
    exact hne (hEq hs)

/-- Equivalence between `SucceedsAt r f t` and `t ∉ failureSet r f`. -/
theorem succeedsAt_iff_not_mem_failureSet {f : ℝ → S} {t : ℝ} :
    SucceedsAt r f t ↔ t ∉ failureSet r f :=
  (not_mem_failureSet_iff r).symm

/-- Equivalent initial-ray agreement outside `failureSet`: `t ∉ failureSet r f` if and only if
there exists `ε > 0` such that `predictor r f t` agrees with `f` on `(-∞, t + ε)`. -/
theorem not_mem_failureSet_iff_exists_eqOn_Iio {f : ℝ → S} {t : ℝ} :
    t ∉ failureSet r f ↔ ∃ ε > 0, Set.EqOn (predictor r f t) f (Set.Iio (t + ε)) := by
  rw [not_mem_failureSet_iff]
  constructor
  · rintro ⟨ε, hε, hEq⟩
    refine ⟨ε, hε, fun s hs ↦ ?_⟩
    rcases lt_or_ge s t with hlt | hge
    · exact predictor_apply_of_lt r f hlt
    · exact hEq ⟨hge, hs⟩
  · rintro ⟨ε, hε, hEq⟩
    exact ⟨ε, hε, fun _ hs ↦ hEq hs.2⟩

/-- Pointwise failure at `t` implies right-interval failure `t ∈ failureSet r f`. -/
theorem pointwise_failure_mem_failureSet {f : ℝ → S} {t : ℝ} (h : predictor r f t t ≠ f t) :
    t ∈ failureSet r f :=
  fun _ hε ↦ ⟨t, ⟨le_rfl, lt_add_of_pos_right t hε⟩, h⟩

/-- Monotonicity of least compatible predictions: if `s ≤ t`, then `woLe r (predictor r f s)
(predictor r f t)`. -/
theorem predictor_woLe_of_le (f : ℝ → S) {s t : ℝ} (hst : s ≤ t) :
    woLe r (predictor r f s) (predictor r f t) :=
  selector_woLe r (pastHistory f s)
    (continuationClass_subset_of_le hst f (predictor_mem_continuationClass r f t))

/-- Strict-order monotonicity lemma (Section III): if `s < t`, then `woLe r (predictor r f s)
(predictor r f t)`. -/
theorem predictor_woLe_of_lt (f : ℝ → S) {s t : ℝ} (hst : s < t) :
    woLe r (predictor r f s) (predictor r f t) :=
  predictor_woLe_of_le r f hst.le

/-- Strict monotonicity upon disagreement (Section III): if `predictor r f s` disagrees with `f`
at some time `u < t`, then `s < t` and `r (predictor r f s) (predictor r f t)`. -/
theorem predictor_lt_of_disagree (f : ℝ → S) {s t u : ℝ} (hut : u < t)
    (hdis : predictor r f s u ≠ f u) :
    s < t ∧ r (predictor r f s) (predictor r f t) := by
  have hnot_le : ¬ t ≤ s := by
    intro hts
    exact hdis (predictor_apply_of_lt r f (hut.trans_le hts))
  have hst : s < t := lt_of_not_ge hnot_le
  have hne : predictor r f s ≠ predictor r f t := by
    intro heq
    apply hdis
    rw [heq]
    exact predictor_apply_of_lt r f hut
  exact ⟨hst, lt_of_woLe_of_ne (predictor_woLe_of_le r f hst.le) hne⟩

/-! ### The Hardin–Taylor theorem and course-correction anchoring -/

/-- **Hardin–Taylor theorem (well-ordering of failure times)**: for every trajectory `f : ℝ → S`,
the failure set `failureSet r f` is well-ordered by the standard order `≤` on `ℝ`. -/
theorem failureSet_isWF (f : ℝ → S) : (failureSet r f).IsWF := by
  rw [Set.isWF_iff_no_descending_seq]
  intro seq hanti hmem
  have hpred_anti : ∀ n : ℕ, r (predictor r f (seq (n + 1))) (predictor r f (seq n)) := by
    intro n
    have hlt : seq (n + 1) < seq n := hanti (Nat.lt_succ_self n)
    have hε : 0 < seq n - seq (n + 1) := sub_pos.mpr hlt
    obtain ⟨s, hs, hdis⟩ := ((mem_failureSet_iff r).mp (hmem (n + 1))) (seq n - seq (n + 1)) hε
    have hs_lt : s < seq n := by
      have : s < seq (n + 1) + (seq n - seq (n + 1)) := hs.2
      linarith
    exact (predictor_lt_of_disagree r f hs_lt hdis).2
  have hne : (Set.range fun n ↦ predictor r f (seq n)).Nonempty := ⟨_, 0, rfl⟩
  obtain ⟨n, hn⟩ := hr.wf.min_mem _ hne
  exact hr.wf.not_lt_min (Set.range fun n ↦ predictor r f (seq n)) ⟨n + 1, rfl⟩
    (by simpa [← hn] using hpred_anti n)

/-- **Hardin–Taylor theorem (countability)**: for every trajectory `f : ℝ → S`, the failure set
`failureSet r f` is countable. -/
theorem failureSet_countable (f : ℝ → S) : (failureSet r f).Countable :=
  (failureSet_isWF r f).countable

/-- **Hardin–Taylor theorem (nowhere density)**: for every trajectory `f : ℝ → S`, the failure set
`failureSet r f` is nowhere dense in `ℝ`. -/
theorem failureSet_isNowhereDense (f : ℝ → S) : IsNowhereDense (failureSet r f) :=
  (failureSet_isWF r f).isNowhereDense

/-- **Combined Hardin–Taylor theorem** (Section III): for every trajectory `f : ℝ → S`, the
failure set `failureSet r f` is well-ordered in `ℝ`, countable, and nowhere dense, and a time `t`
lies outside `failureSet r f` if and only if `predictor r f t` agrees with `f` on `(-∞, t + ε)`
for some `ε > 0`. -/
theorem hardinTaylor_theorem (f : ℝ → S) :
    (failureSet r f).IsWF ∧
      (failureSet r f).Countable ∧
      IsNowhereDense (failureSet r f) ∧
      ∀ t : ℝ, t ∉ failureSet r f ↔ ∃ ε > 0, Set.EqOn (predictor r f t) f (Set.Iio (t + ε)) :=
  ⟨failureSet_isWF r f, failureSet_countable r f, failureSet_isNowhereDense r f,
    fun _ ↦ not_mem_failureSet_iff_exists_eqOn_Iio r⟩

/-- Strict jump across a failure time: whenever `s ≤ u < t` with `u ∈ failureSet r f`, the rolling
predictor moves strictly upward in the well-order: `r (predictor r f s) (predictor r f t)` (and
in particular `predictor r f t ≠ predictor r f s`). -/
theorem predictor_lt_of_failure_between (f : ℝ → S) {s u t : ℝ} (hsu : s ≤ u) (hut : u < t)
    (hu : u ∈ failureSet r f) :
    r (predictor r f s) (predictor r f t) ∧ predictor r f t ≠ predictor r f s := by
  obtain ⟨v, hv, hdis⟩ := ((mem_failureSet_iff r).mp hu) (t - u) (sub_pos.mpr hut)
  have hvt : v < t := by
    have : v < u + (t - u) := hv.2
    linarith
  have huv : r (predictor r f u) (predictor r f t) := (predictor_lt_of_disagree r f hvt hdis).2
  have hlt : r (predictor r f s) (predictor r f t) := by
    rcases predictor_woLe_of_le r f hsu with hlt_su | heq_su
    · exact trans_of r hlt_su huv
    · rw [heq_su]
      exact huv
  exact ⟨hlt, fun heq ↦ irrefl_of r _ (heq ▸ hlt)⟩

/-- Predictor anchoring on any failure-free half-open interval `[t₀, t₁)`: if `[t₀, t₁)` contains
no failure times, then `predictor r f t₀` agrees with `f` on `[t₀, t₁)` and the rolling predictor
remains constant at `predictor r f t₀` throughout `[t₀, t₁]`. -/
theorem predictor_eqOn_of_disjoint_failureSet (f : ℝ → S) {t₀ t₁ : ℝ}
    (hdisj : Disjoint (Set.Ico t₀ t₁) (failureSet r f)) :
    (∀ s ∈ Set.Ico t₀ t₁, predictor r f t₀ s = f s) ∧
      (∀ s ∈ Set.Icc t₀ t₁, predictor r f s = predictor r f t₀) := by
  let D : Set ℝ := {s ∈ Set.Ico t₀ t₁ | predictor r f t₀ s ≠ f s}
  have hD_empty : D = ∅ := by
    by_contra hne_emp
    have hne : D.Nonempty := Set.nonempty_iff_ne_empty.mpr hne_emp
    have hbdd : BddBelow D := ⟨t₀, fun _ hs ↦ hs.1.1⟩
    let τ : ℝ := sInf D
    have ht₀τ : t₀ ≤ τ := le_csInf hne fun _ hs ↦ hs.1.1
    have ⟨s₀, hs₀⟩ := hne
    have hτt₁ : τ < t₁ := (csInf_le hbdd hs₀).trans_lt hs₀.1.2
    have hτ_mem : τ ∈ Set.Ico t₀ t₁ := ⟨ht₀τ, hτt₁⟩
    have hpred_τ : predictor r f τ = predictor r f t₀ := by
      refine woLe_antisymm ?_ (predictor_woLe_of_le r f ht₀τ)
      refine selector_woLe r (pastHistory f τ) ?_
      rw [mem_continuationClass_iff, pastHistory_eq_iff]
      intro u huτ
      rcases lt_or_ge u t₀ with hut₀ | ht₀u
      · exact predictor_apply_of_lt r f hut₀
      · by_contra hne_u
        have huD : u ∈ D := ⟨⟨ht₀u, huτ.trans hτt₁⟩, hne_u⟩
        exact huτ.not_ge (csInf_le hbdd huD)
    have hτ_fail : τ ∈ failureSet r f := by
      intro ε hε
      let b : ℝ := min (τ + ε) t₁
      have hτb : τ < b := lt_min (lt_add_of_pos_right τ hε) hτt₁
      obtain ⟨s, hsD, hsb⟩ := exists_lt_of_csInf_lt hne hτb
      refine ⟨s, ⟨csInf_le hbdd hsD, hsb.trans_le (min_le_left _ _)⟩, ?_⟩
      rw [hpred_τ]
      exact hsD.2
    exact (Set.disjoint_left.mp hdisj) hτ_mem hτ_fail
  have hagree : ∀ s ∈ Set.Ico t₀ t₁, predictor r f t₀ s = f s := by
    intro s hs
    by_contra hne
    have hsD : s ∈ D := ⟨hs, hne⟩
    rw [hD_empty] at hsD
    exact hsD
  refine ⟨hagree, fun s hs ↦ ?_⟩
  refine woLe_antisymm ?_ (predictor_woLe_of_le r f hs.1)
  refine selector_woLe r (pastHistory f s) ?_
  rw [mem_continuationClass_iff, pastHistory_eq_iff]
  intro u hus
  rcases lt_or_ge u t₀ with hut₀ | ht₀u
  · exact predictor_apply_of_lt r f hut₀
  · exact hagree u ⟨ht₀u, hus.trans_le hs.2⟩

/-- **Course-correction anchoring (Section II)**: if `t₀ ∉ failureSet r f` and there is at least
one failure time strictly after `t₀`, then the least subsequent failure time `t₁ :=
(failureSet_isWF r f).strictSucc hne` satisfies `t₁ ∈ failureSet r f`, `t₀ < t₁`, agreement of
`predictor r f t₀` with `f` on `[t₀, t₁)`, constancy `predictor r f s = predictor r f t₀` on
`[t₀, t₁]`, and strict jump `r (predictor r f t₀) (predictor r f t)` for all `t > t₁`. -/
theorem courseCorrection_anchoring (f : ℝ → S) {t₀ : ℝ} (ht₀ : t₀ ∉ failureSet r f)
    (hne : (failureSet r f ∩ Set.Ioi t₀).Nonempty) :
    let t₁ := (failureSet_isWF r f).strictSucc hne
    t₁ ∈ failureSet r f ∧
      t₀ < t₁ ∧
      (∀ s ∈ Set.Ico t₀ t₁, predictor r f t₀ s = f s) ∧
      (∀ s ∈ Set.Icc t₀ t₁, predictor r f s = predictor r f t₀) ∧
      (∀ t > t₁, r (predictor r f t₀) (predictor r f t) ∧ predictor r f t ≠ predictor r f t₀) := by
  intro t₁
  have ht₁_mem : t₁ ∈ failureSet r f := (failureSet_isWF r f).strictSucc_mem hne
  have ht₀_lt : t₀ < t₁ := (failureSet_isWF r f).lt_strictSucc hne
  have hdisj : Disjoint (Set.Ico t₀ t₁) (failureSet r f) := by
    refine Set.disjoint_left.mpr fun u hu huf ↦ ?_
    rcases eq_or_lt_of_le hu.1 with rfl | hlt
    · exact ht₀ huf
    · exact hu.2.not_ge ((failureSet_isWF r f).strictSucc_le_of_lt hne huf hlt)
  obtain ⟨hagree, hconst⟩ := predictor_eqOn_of_disjoint_failureSet r f hdisj
  refine ⟨ht₁_mem, ht₀_lt, hagree, hconst, fun t ht ↦ ?_⟩
  exact predictor_lt_of_failure_between r f ht₀_lt.le ht ht₁_mem

/-- If `t₀ ∉ failureSet r f` and no failure times lie strictly after `t₀`, then `predictor r f t₀`
equals `f` everywhere on `ℝ` and `predictor r f s = f` for all `s ≥ t₀`. -/
theorem predictor_eq_self_of_no_later_failure (f : ℝ → S) {t₀ : ℝ} (ht₀ : t₀ ∉ failureSet r f)
    (hnone : failureSet r f ∩ Set.Ioi t₀ = ∅) :
    predictor r f t₀ = f ∧ ∀ s ≥ t₀, predictor r f s = f := by
  have hdisj : ∀ t₁ > t₀, Disjoint (Set.Ico t₀ t₁) (failureSet r f) := by
    intro t₁ _
    refine Set.disjoint_left.mpr fun u hu huf ↦ ?_
    rcases eq_or_lt_of_le hu.1 with rfl | hlt
    · exact ht₀ huf
    · exact Set.eq_empty_iff_forall_notMem.mp hnone u ⟨huf, hlt⟩
  have heq : predictor r f t₀ = f := by
    ext x
    rcases lt_or_ge x t₀ with hx | hx
    · exact predictor_apply_of_lt r f hx
    · have hlt : t₀ < x + 1 := by linarith
      exact (predictor_eqOn_of_disjoint_failureSet r f (hdisj (x + 1) hlt)).1 x
        ⟨hx, lt_add_one x⟩
  refine ⟨heq, fun s hs ↦ ?_⟩
  have hlt : t₀ < s + 1 := by linarith
  have hconst := (predictor_eqOn_of_disjoint_failureSet r f (hdisj (s + 1) hlt)).2 s
    ⟨hs, (lt_add_one s).le⟩
  rw [hconst, heq]

end SelectorPredictor

end Papers.arxiv_2608_13899

