module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Keigo Oka, "Counting Linear Extensions
   Faster than $2^n$", arXiv:2608.19505, https://arxiv.org/abs/2608.19505. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_19505.Defs
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Logic.Relation
import Mathlib.Tactic.Linarith

/-!
# Section 3: First-Upper-Element Patterns and Profile Decoding (Lemma 1)

This module formalizes the mathematical core of Section 3 of Keigo Oka, *"Counting Linear
Extensions Faster than $2^n$"* (`arXiv:2608.19505`, `main.tex`, lines 103–165):

* **Lemma 1 (`lem:profile`, Profile decoding):** over any finite ground set $Y$ and family
  of nonempty subsets $S_1, \ldots, S_t \subseteq Y$, the deterministic decoding procedure
  `decodeProfile` recovers the unique realizable choice vector with multiplicity profile $m$
  or certifies that none exists (`decodeProfile_sound`, `decodeProfile_complete`,
  `profile_decoding_unique`). The polynomial-time multi-tape Turing-machine realization of
  this decoder is proved in `Papers.arxiv_2608_19505.ProfileDecodingTM`.
* Core decomposition $X = V \setminus B = X^- \mathbin{\dot\cup} X^+$ relative to a maximum
  antichain $B$, and order reversal yielding Equation (3) ($s = |X^+| \le k/2$).
* First-upper-element patterns $R = (u_b)$, added relations (Equation (4)), consistency and
  transitive closure $P_R$, Equation (5) ($\mathcal{L}(P) = \dot\bigcup_R \mathcal{L}(P_R)$ and
  $e(P) = \sum_R e(P_R)$), and profile injectivity on consistent patterns.

## Main definitions

* `IsRealizableChoice`, `choiceProfile`, `decodeProfile`: abstract profile decoding (Lemma 1).
* `core`, `lowerCore`, `upperCore`, `coreMinus`, `corePlus`, `activeAntichain`: core split.
* `Pattern`, `patternEdge`, `patternTC`, `Pattern.IsConsistent`, `PatternPoset`,
  `patternProfile`: first-upper-element patterns and induced posets $P_R$.

## Main results

* `decodeProfile_sound`, `decodeProfile_complete`, `profile_decoding_unique`: Lemma 1.
* `core_eq_union_minus_plus`, `disjoint_coreMinus_corePlus`,
  `corePlus_le_half_or_coreMinus_le_half`: Equation (3).
* `numLinearExtensionsOf_eq_sum_consistent_patterns`: Equation (5).
* `consistent_pattern_realizable`, `consistent_pattern_profile_injective`: pattern injectivity.
-/

public section

namespace Papers.arxiv_2608_19505

/-! ## Lemma 1: Profile decoding (abstract mathematical formulation) -/

section ProfileDecodingAbstract

variable {Y : Type*} {t : ℕ}

/-- A choice vector $g = (g_1, \dots, g_t)$ with $g_i \in S_i$ is **realizable** if there exists
a total order on $Y$ making $g_i$ the first element of $S_i$ for every $i$. -/
def IsRealizableChoice (S : Fin t → Finset Y) (g : Fin t → Y) : Prop :=
  (∀ i : Fin t, g i ∈ S i) ∧
    ∃ r : Y → Y → Prop, IsLinearOrder Y r ∧ ∀ i : Fin t, ∀ y ∈ S i, r (g i) y

theorem IsRealizableChoice.mem {S : Fin t → Finset Y} {g : Fin t → Y}
    (h : IsRealizableChoice S g) (i : Fin t) : g i ∈ S i :=
  h.1 i

/-- Characterization of `IsRealizableChoice`. -/
theorem isRealizableChoice_iff {S : Fin t → Finset Y} {g : Fin t → Y} :
    IsRealizableChoice S g ↔
      (∀ i : Fin t, g i ∈ S i) ∧
        ∃ r : Y → Y → Prop, IsLinearOrder Y r ∧ ∀ i : Fin t, ∀ y ∈ S i, r (g i) y := by
  rfl

/-- The multiplicity profile $m_y = |\{i : g_i = y\}|$ of a choice vector $g$. -/
noncomputable def choiceProfile [DecidableEq Y] (g : Fin t → Y) (y : Y) : ℕ :=
  (Finset.univ.filter fun i : Fin t => g i = y).card

/-- Definitional equation for `choiceProfile`. -/
theorem choiceProfile_eq [DecidableEq Y] (g : Fin t → Y) (y : Y) :
    choiceProfile g y = (Finset.univ.filter fun i : Fin t => g i = y).card := by
  rfl

theorem sum_choiceProfile [Fintype Y] [DecidableEq Y] (g : Fin t → Y) :
    ∑ y : Y, choiceProfile g y = t := by
  have h := Finset.card_eq_sum_card_fiberwise (s := (Finset.univ : Finset (Fin t)))
    (t := (Finset.univ : Finset Y)) (f := g) (fun _ _ => Finset.mem_univ _)
  simpa [choiceProfile] using h.symm

/-- Internal state of the iterative profile decoder of Lemma 1. -/
structure DecodeState (t : ℕ) (Y : Type*) where
  /-- Unassigned indices $\mathcal{F} \subseteq \{0, \dots, t - 1\}$. -/
  rem : Finset (Fin t)
  /-- Residual multiplicities $(m_y)_{y \in Y}$. -/
  mult : Y → ℕ
  /-- Assigned choices for already-deleted indices. -/
  acc : Fin t → Option Y
  /-- Round index at which each element of $Y$ was placed in $Z$. -/
  roundOf : Y → Option ℕ

/-- One round of the abstract profile decoder of Lemma 1. -/
noncomputable def decodeStep [Fintype Y] [DecidableEq Y]
    (S : Fin t → Finset Y) (stepIdx : ℕ) (st : DecodeState t Y) : Option (DecodeState t Y) := by
  classical
  let d : Y → ℕ := fun y => (st.rem.filter fun i => y ∈ S i).card
  let Z : Finset Y := Finset.univ.filter fun y => st.mult y = d y ∧ 0 < st.mult y
  exact
    if Z = ∅ then none
    else if ∃ i ∈ st.rem, 2 ≤ (S i ∩ Z).card then none
    else
      let acc' : Fin t → Option Y := fun i =>
        if hi : i ∈ st.rem ∧ (S i ∩ Z).Nonempty then
          some (Classical.choose hi.2)
        else st.acc i
      let rem' : Finset (Fin t) := st.rem.filter fun i => (S i ∩ Z) = ∅
      let mult' : Y → ℕ := fun y => if y ∈ Z then 0 else st.mult y
      let roundOf' : Y → Option ℕ := fun y => if y ∈ Z then some stepIdx else st.roundOf y
      some ⟨rem', mult', acc', roundOf'⟩

/-- Fuel-bounded iteration of `decodeStep`. -/
noncomputable def decodeLoop [Fintype Y] [DecidableEq Y]
    (S : Fin t → Finset Y) : ℕ → ℕ → DecodeState t Y → Option (DecodeState t Y)
  | 0, _, st => if st.rem = ∅ then some st else none
  | fuel + 1, stepIdx, st =>
      if st.rem = ∅ then some st
      else match decodeStep S stepIdx st with
        | none => none
        | some st' => decodeLoop S fuel (stepIdx + 1) st'

/-- **Deterministic profile decoder (Lemma 1, `lem:profile`):** given subsets $S_1, \dots, S_t$
of a finite set $Y$ and target multiplicities $m : Y \to \mathbb{N}$, attempts to recover the
unique realizable choice vector $g$ with profile $m$. -/
noncomputable def decodeProfile [Fintype Y] [DecidableEq Y]
    (S : Fin t → Finset Y) (m : Y → ℕ) : Option (Fin t → Y) := by
  classical
  exact
    if ∑ y : Y, m y ≠ t then none
    else match decodeLoop S t 0 ⟨Finset.univ, m, fun _ => none, fun _ => none⟩ with
      | none => none
      | some st =>
          if h : ∀ i : Fin t, (st.acc i).isSome then
            some fun i => (st.acc i).get (h i)
          else none

@[simp]
theorem decodeLoop_zero [Fintype Y] [DecidableEq Y]
    (S : Fin t → Finset Y) (stepIdx : ℕ) (st : DecodeState t Y) :
    decodeLoop S 0 stepIdx st = if st.rem = ∅ then some st else none := by rfl

theorem decodeLoop_succ [Fintype Y] [DecidableEq Y]
    (S : Fin t → Finset Y) (fuel stepIdx : ℕ) (st : DecodeState t Y) :
    decodeLoop S (fuel + 1) stepIdx st =
      if st.rem = ∅ then some st
      else match decodeStep S stepIdx st with
        | none => none
        | some st' => decodeLoop S fuel (stepIdx + 1) st' := by rfl

theorem decodeStep_eq_none_of_active_empty [Fintype Y] [DecidableEq Y]
    (S : Fin t → Finset Y) (stepIdx : ℕ) (st : DecodeState t Y)
    (hZ : (Finset.univ.filter fun y : Y =>
      st.mult y = (st.rem.filter fun i => y ∈ S i).card ∧ 0 < st.mult y) = ∅) :
    decodeStep S stepIdx st = none := by
  classical
  unfold decodeStep
  dsimp only
  rw [ite_eq_left hZ]

theorem decodeStep_eq_none_of_exists_two [Fintype Y] [DecidableEq Y]
    (S : Fin t → Finset Y) (stepIdx : ℕ) (st : DecodeState t Y)
    (hTwo : ∃ i ∈ st.rem, 2 ≤ (S i ∩ Finset.univ.filter fun y : Y =>
      st.mult y = (st.rem.filter fun i => y ∈ S i).card ∧ 0 < st.mult y).card) :
    decodeStep S stepIdx st = none := by
  classical
  unfold decodeStep
  dsimp only
  split_ifs
  · rfl
  · rfl

theorem decodeStep_eq_some_of_valid [Fintype Y] [DecidableEq Y]
    (S : Fin t → Finset Y) (stepIdx : ℕ) (st : DecodeState t Y)
    (hZne : (Finset.univ.filter fun y : Y =>
      st.mult y = (st.rem.filter fun i => y ∈ S i).card ∧ 0 < st.mult y) ≠ ∅)
    (hTwo : ¬∃ i ∈ st.rem, 2 ≤ (S i ∩ Finset.univ.filter fun y : Y =>
      st.mult y = (st.rem.filter fun i => y ∈ S i).card ∧ 0 < st.mult y).card) :
    let Z := Finset.univ.filter fun y : Y =>
      st.mult y = (st.rem.filter fun i => y ∈ S i).card ∧ 0 < st.mult y
    ∃ st' : DecodeState t Y,
      decodeStep S stepIdx st = some st' ∧
      st'.rem = (st.rem.filter fun i => S i ∩ Z = ∅) ∧
      (∀ y : Y, st'.mult y = if y ∈ Z then 0 else st.mult y) ∧
      (∀ i : Fin t, ∀ y₀ : Y, i ∈ st.rem → S i ∩ Z = {y₀} → st'.acc i = some y₀) ∧
      (∀ i : Fin t, ¬(i ∈ st.rem ∧ (S i ∩ Z).Nonempty) → st'.acc i = st.acc i) := by
  classical
  intro Z
  unfold decodeStep
  dsimp only
  rw [ite_eq_right hZne, ite_eq_right hTwo]
  refine ⟨_, rfl, rfl, fun _ => rfl, ?_, ?_⟩
  · intro i y₀ hi huniq
    have hne : (S i ∩ Z).Nonempty := huniq ▸ Finset.singleton_nonempty y₀
    have hcond : i ∈ st.rem ∧ (S i ∩ Z).Nonempty := ⟨hi, hne⟩
    dsimp only
    rw [dite_eq_left hcond]
    congr 1
    have hmem : Classical.choose hcond.2 ∈ ({y₀} : Finset Y) :=
      huniq ▸ Classical.choose_spec hcond.2
    exact Finset.mem_singleton.mp hmem
  · intro i hnot
    dsimp only
    rw [dite_eq_right hnot]

theorem decodeProfile_eq_none_of_sum_ne [Fintype Y] [DecidableEq Y]
    (S : Fin t → Finset Y) (m : Y → ℕ) (h : ∑ y : Y, m y ≠ t) :
    decodeProfile S m = none := by
  classical
  unfold decodeProfile
  rw [ite_eq_left h]

theorem decodeProfile_eq_of_loop_none [Fintype Y] [DecidableEq Y]
    (S : Fin t → Finset Y) (m : Y → ℕ)
    (hloop : decodeLoop S t 0 ⟨Finset.univ, m, fun _ => none, fun _ => none⟩ = none) :
    decodeProfile S m = none := by
  classical
  unfold decodeProfile
  split_ifs
  · rfl
  · rw [hloop]

theorem decodeProfile_eq_of_loop_some [Fintype Y] [DecidableEq Y]
    (S : Fin t → Finset Y) (m : Y → ℕ) (hsum : ∑ y : Y, m y = t)
    {st : DecodeState t Y}
    (hloop : decodeLoop S t 0 ⟨Finset.univ, m, fun _ => none, fun _ => none⟩ = some st) :
    decodeProfile S m =
      if h : ∀ i : Fin t, (st.acc i).isSome then
        some fun i => (st.acc i).get (h i)
      else none := by
  classical
  unfold decodeProfile
  rw [ite_eq_right (not_not.mpr hsum), hloop]

private theorem card_filter_inter_nonempty_eq_sum [DecidableEq Y]
    (S : Fin t → Finset Y) (F : Finset (Fin t)) (Z : Finset Y)
    (hdisj : ∀ i ∈ F, (S i ∩ Z).card ≤ 1) :
    (F.filter fun i => (S i ∩ Z).Nonempty).card =
      ∑ y ∈ Z, (F.filter fun i => y ∈ S i).card := by
  classical
  have hunion : F.filter (fun i => (S i ∩ Z).Nonempty) =
      Z.biUnion (fun y => F.filter fun i => y ∈ S i) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.Nonempty, Finset.mem_inter]
    constructor
    · rintro ⟨hiF, y, hyS, hyZ⟩
      exact ⟨y, hyZ, hiF, hyS⟩
    · rintro ⟨y, hyZ, hiF, hyS⟩
      exact ⟨hiF, y, hyS, hyZ⟩
  rw [hunion]
  refine Finset.card_biUnion fun y₁ hy₁ y₂ hy₂ hne => ?_
  dsimp only [Function.onFun]
  rw [Finset.disjoint_left]
  intro i hi₁ hi₂
  simp only [Finset.mem_filter] at hi₁ hi₂
  have hsub : ({y₁, y₂} : Finset Y) ⊆ S i ∩ Z := by
    intro y hy
    simp only [Finset.mem_insert, Finset.mem_singleton] at hy
    rcases hy with rfl | rfl
    · exact Finset.mem_inter.mpr ⟨hi₁.2, hy₁⟩
    · exact Finset.mem_inter.mpr ⟨hi₂.2, hy₂⟩
  have h2 : 2 ≤ (S i ∩ Z).card := by
    calc 2 = ({y₁, y₂} : Finset Y).card := (Finset.card_pair hne).symm
      _ ≤ (S i ∩ Z).card := Finset.card_le_card hsub
  have := hdisj i hi₁.1
  omega

/-- Loop invariant for soundness of `decodeLoop`. -/
structure DecodeSoundInv [Fintype Y] [DecidableEq Y]
    (S : Fin t → Finset Y) (m₀ : Y → ℕ) (stepIdx : ℕ) (st : DecodeState t Y) : Prop where
  /-- Residual multiplicity sum equals remaining set count. -/
  sum_eq : ∑ y : Y, st.mult y = st.rem.card
  /-- Assigned rounds are strictly less than the current round index. -/
  round_lt : ∀ y r, st.roundOf y = some r → r < stepIdx
  /-- Elements already placed in a block $Z_j$ have residual multiplicity 0. -/
  mult_zero_of_round : ∀ y, (st.roundOf y).isSome → st.mult y = 0
  /-- Unplaced elements keep their initial multiplicity $m_0(y)$. -/
  mult_eq_init : ∀ y, st.roundOf y = none → st.mult y = m₀ y
  /-- Surviving sets avoid all previously placed elements of $Y$. -/
  rem_avoids_assigned : ∀ i ∈ st.rem, ∀ y, (st.roundOf y).isSome → y ∉ S i
  /-- Unassigned indices are precisely those in `st.rem`. -/
  acc_none_iff : ∀ i, st.acc i = none ↔ i ∈ st.rem
  /-- Every assigned choice belongs to $S_i$. -/
  acc_mem : ∀ i y, st.acc i = some y → y ∈ S i
  /-- Every assigned choice strictly precedes every other element of $S_i$ in round order. -/
  acc_round_min : ∀ i y, st.acc i = some y →
    ∃ r, st.roundOf y = some r ∧
      ∀ z ∈ S i, z ≠ y → ∀ r', st.roundOf z = some r' → r < r'
  /-- Placed elements have been assigned exactly $m_0(y)$ times. -/
  acc_count_assigned : ∀ y, (st.roundOf y).isSome →
    (Finset.univ.filter fun i => st.acc i = some y).card = m₀ y
  /-- Unplaced elements have been assigned 0 times. -/
  acc_count_unassigned : ∀ y, st.roundOf y = none →
    (Finset.univ.filter fun i => st.acc i = some y).card = 0

private theorem decodeStep_soundInv [Fintype Y] [DecidableEq Y]
    (S : Fin t → Finset Y) (m₀ : Y → ℕ) {stepIdx : ℕ} {st st' : DecodeState t Y}
    (hinv : DecodeSoundInv S m₀ stepIdx st) (hstep : decodeStep S stepIdx st = some st') :
    DecodeSoundInv S m₀ (stepIdx + 1) st' ∧ st'.rem.card < st.rem.card := by
  classical
  unfold decodeStep at hstep
  dsimp only at hstep
  set d : Y → ℕ := fun y => (st.rem.filter fun i => y ∈ S i).card
  set Z : Finset Y := Finset.univ.filter fun y => st.mult y = d y ∧ 0 < st.mult y
  by_cases hZ : Z = ∅
  · rw [ite_eq_left hZ] at hstep; cases hstep
  · rw [ite_eq_right hZ] at hstep
    by_cases htwo : ∃ i ∈ st.rem, 2 ≤ (S i ∩ Z).card
    · rw [ite_eq_left htwo] at hstep; cases hstep
    · rw [ite_eq_right htwo] at hstep
      injection hstep with hst'
      subst hst'
      push Not at htwo
      have hdisj : ∀ i ∈ st.rem, (S i ∩ Z).card ≤ 1 := fun i hi => by
        have := htwo i hi; omega
      have hZne : Z.Nonempty := Finset.nonempty_iff_ne_empty.mpr hZ
      have hZ_unassigned : ∀ y ∈ Z, st.roundOf y = none := by
        intro y hy
        have hypos : 0 < st.mult y := (Finset.mem_filter.mp hy).2.2
        cases hr : st.roundOf y with
        | none => rfl
        | some r =>
          have hz := hinv.mult_zero_of_round y (by simp [hr])
          omega
      have hdel : (st.rem.filter fun i => (S i ∩ Z).Nonempty).card = ∑ y ∈ Z, st.mult y := by
        rw [card_filter_inter_nonempty_eq_sum S st.rem Z hdisj]
        refine Finset.sum_congr rfl fun y hy => ?_
        exact (Finset.mem_filter.mp hy).2.1.symm
      have hsplit_rem :
          (st.rem.filter fun i => S i ∩ Z = ∅).card +
            (st.rem.filter fun i => (S i ∩ Z).Nonempty).card = st.rem.card := by
        have := Finset.card_filter_add_card_filter_not
          (s := st.rem) (p := fun i => S i ∩ Z = ∅)
        simpa only [Finset.nonempty_iff_ne_empty] using this
      have hZpos : 0 < ∑ y ∈ Z, st.mult y := by
        obtain ⟨y₀, hy₀⟩ := hZne
        have hpos₀ : 0 < st.mult y₀ := (Finset.mem_filter.mp hy₀).2.2
        exact lt_of_lt_of_le hpos₀
          (Finset.single_le_sum (f := st.mult) (fun _ _ => Nat.zero_le _) hy₀)
      have hsum_new : ∑ y : Y, (if y ∈ Z then 0 else st.mult y) =
          (st.rem.filter fun i => S i ∩ Z = ∅).card := by
        have hsplit_m : (∑ y ∈ Z, st.mult y) + (∑ y : Y, if y ∈ Z then 0 else st.mult y) =
            ∑ y : Y, st.mult y := by
          rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ Z) st.mult]
          congr 1
          · simp
          · rw [Finset.sum_ite, Finset.sum_const_zero, zero_add]
        have := hinv.sum_eq
        omega
      have hchoose_unique : ∀ i ∈ st.rem, ∀ (hne : (S i ∩ Z).Nonempty), ∀ y ∈ S i ∩ Z,
          Classical.choose hne = y := by
        intro i hi hne y hy
        have hcard1 : (S i ∩ Z).card = 1 :=
          le_antisymm (hdisj i hi) (Finset.card_pos.mpr hne)
        obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hcard1
        have h1 : Classical.choose hne ∈ ({a} : Finset Y) := ha ▸ Classical.choose_spec hne
        have h2 : y ∈ ({a} : Finset Y) := ha ▸ hy
        rw [Finset.mem_singleton.mp h1, Finset.mem_singleton.mp h2]
      refine ⟨?_, by change (st.rem.filter fun i => S i ∩ Z = ∅).card < st.rem.card; omega⟩
      refine
        { sum_eq := hsum_new
          round_lt := ?_
          mult_zero_of_round := ?_
          mult_eq_init := ?_
          rem_avoids_assigned := ?_
          acc_none_iff := ?_
          acc_mem := ?_
          acc_round_min := ?_
          acc_count_assigned := ?_
          acc_count_unassigned := ?_ }
      · intro y r hr
        change (if y ∈ Z then some stepIdx else st.roundOf y) = some r at hr
        by_cases hyZ : y ∈ Z
        · rw [ite_eq_left hyZ] at hr; injection hr with hr; omega
        · rw [ite_eq_right hyZ] at hr; exact Nat.lt_succ_of_lt (hinv.round_lt y r hr)
      · intro y hy
        change (if y ∈ Z then some stepIdx else st.roundOf y).isSome = true at hy
        change (if y ∈ Z then 0 else st.mult y) = 0
        by_cases hyZ : y ∈ Z
        · rw [ite_eq_left hyZ]
        · rw [ite_eq_right hyZ] at hy ⊢
          exact hinv.mult_zero_of_round y hy
      · intro y hy
        change (if y ∈ Z then some stepIdx else st.roundOf y) = none at hy
        change (if y ∈ Z then 0 else st.mult y) = m₀ y
        by_cases hyZ : y ∈ Z
        · rw [ite_eq_left hyZ] at hy; cases hy
        · rw [ite_eq_right hyZ] at hy ⊢
          exact hinv.mult_eq_init y hy
      · intro i hi y hy
        change i ∈ st.rem.filter (fun j => S j ∩ Z = ∅) at hi
        change (if y ∈ Z then some stepIdx else st.roundOf y).isSome = true at hy
        simp only [Finset.mem_filter] at hi
        by_cases hyZ : y ∈ Z
        · intro hyS
          have : y ∈ S i ∩ Z := Finset.mem_inter.mpr ⟨hyS, hyZ⟩
          rw [hi.2] at this
          exact Finset.notMem_empty y this
        · rw [ite_eq_right hyZ] at hy
          exact hinv.rem_avoids_assigned i hi.1 y hy
      · intro i
        change (if hi : i ∈ st.rem ∧ (S i ∩ Z).Nonempty then
            some (Classical.choose hi.2) else st.acc i) = none ↔
          i ∈ st.rem.filter (fun j => S j ∩ Z = ∅)
        simp only [Finset.mem_filter]
        by_cases hi : i ∈ st.rem ∧ (S i ∩ Z).Nonempty
        · rw [dite_eq_left hi]
          simp [Finset.nonempty_iff_ne_empty.mp hi.2]
        · rw [dite_eq_right hi, hinv.acc_none_iff i]
          constructor
          · intro hiRem
            refine ⟨hiRem, ?_⟩
            by_contra hne
            exact hi ⟨hiRem, Finset.nonempty_iff_ne_empty.mpr hne⟩
          · exact And.left
      · intro i y hy
        change (if hi : i ∈ st.rem ∧ (S i ∩ Z).Nonempty then
            some (Classical.choose hi.2) else st.acc i) = some y at hy
        by_cases hi : i ∈ st.rem ∧ (S i ∩ Z).Nonempty
        · rw [dite_eq_left hi] at hy
          injection hy with hy
          rw [← hy]
          exact (Finset.mem_inter.mp (Classical.choose_spec hi.2)).1
        · rw [dite_eq_right hi] at hy
          exact hinv.acc_mem i y hy
      · intro i y hy
        change (if hi : i ∈ st.rem ∧ (S i ∩ Z).Nonempty then
            some (Classical.choose hi.2) else st.acc i) = some y at hy
        by_cases hi : i ∈ st.rem ∧ (S i ∩ Z).Nonempty
        · rw [dite_eq_left hi] at hy
          injection hy with hy
          subst hy
          have hch := Classical.choose_spec hi.2
          have hyZ : Classical.choose hi.2 ∈ Z := (Finset.mem_inter.mp hch).2
          refine ⟨stepIdx, ?_, fun z hzS hzne r' hr' => ?_⟩
          · change (if Classical.choose hi.2 ∈ Z then some stepIdx else _) = some stepIdx
            rw [ite_eq_left hyZ]
          · change (if z ∈ Z then some stepIdx else st.roundOf z) = some r' at hr'
            by_cases hzZ : z ∈ Z
            · exact absurd (hchoose_unique i hi.1 hi.2 z
                (Finset.mem_inter.mpr ⟨hzS, hzZ⟩)).symm hzne
            · rw [ite_eq_right hzZ] at hr'
              exact absurd hzS (hinv.rem_avoids_assigned i hi.1 z (by simp [hr']))
        · rw [dite_eq_right hi] at hy
          obtain ⟨r, hr, hmin⟩ := hinv.acc_round_min i y hy
          have hyNotZ : y ∉ Z := fun hyZ => by
            rw [hZ_unassigned y hyZ] at hr; cases hr
          refine ⟨r, ?_, fun z hzS hzne r' hr' => ?_⟩
          · change (if y ∈ Z then some stepIdx else st.roundOf y) = some r
            rw [ite_eq_right hyNotZ, hr]
          · change (if z ∈ Z then some stepIdx else st.roundOf z) = some r' at hr'
            by_cases hzZ : z ∈ Z
            · rw [ite_eq_left hzZ] at hr'
              injection hr' with hr'
              rw [← hr']
              exact hinv.round_lt y r hr
            · rw [ite_eq_right hzZ] at hr'
              exact hmin z hzS hzne r' hr'
      · intro y hy
        change (if y ∈ Z then some stepIdx else st.roundOf y).isSome = true at hy
        change (Finset.univ.filter fun i =>
            (if hi : i ∈ st.rem ∧ (S i ∩ Z).Nonempty then
              some (Classical.choose hi.2) else st.acc i) = some y).card = m₀ y
        by_cases hyZ : y ∈ Z
        · have hfilt : (Finset.univ.filter fun i =>
              (if hi : i ∈ st.rem ∧ (S i ∩ Z).Nonempty then
                some (Classical.choose hi.2) else st.acc i) = some y) =
              st.rem.filter fun i => y ∈ S i := by
            ext i
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            by_cases hi : i ∈ st.rem ∧ (S i ∩ Z).Nonempty
            · rw [dite_eq_left hi]
              constructor
              · intro h
                injection h with h
                rw [← h]
                exact ⟨hi.1, (Finset.mem_inter.mp (Classical.choose_spec hi.2)).1⟩
              · rintro ⟨hiRem, hyS⟩
                congr 1
                exact hchoose_unique i hiRem hi.2 y (Finset.mem_inter.mpr ⟨hyS, hyZ⟩)
            · rw [dite_eq_right hi]
              constructor
              · intro hacc
                have hzero := hinv.acc_count_unassigned y (hZ_unassigned y hyZ)
                have hmem : i ∈ Finset.univ.filter fun j => st.acc j = some y :=
                  Finset.mem_filter.mpr ⟨Finset.mem_univ i, hacc⟩
                have hpos : 0 < (Finset.univ.filter fun j => st.acc j = some y).card :=
                  Finset.card_pos.mpr ⟨i, hmem⟩
                omega
              · rintro ⟨hiRem, hyS⟩
                exact absurd ⟨hiRem, ⟨y, Finset.mem_inter.mpr ⟨hyS, hyZ⟩⟩⟩ hi
          rw [hfilt]
          have hd : st.mult y = (st.rem.filter fun i => y ∈ S i).card :=
            (Finset.mem_filter.mp hyZ).2.1
          rw [← hd, hinv.mult_eq_init y (hZ_unassigned y hyZ)]
        · rw [ite_eq_right hyZ] at hy
          have hfilt : (Finset.univ.filter fun i =>
              (if hi : i ∈ st.rem ∧ (S i ∩ Z).Nonempty then
                some (Classical.choose hi.2) else st.acc i) = some y) =
              Finset.univ.filter fun i => st.acc i = some y := by
            ext i
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            by_cases hi : i ∈ st.rem ∧ (S i ∩ Z).Nonempty
            · rw [dite_eq_left hi]
              constructor
              · intro h
                injection h with h
                exact absurd (h ▸ (Finset.mem_inter.mp (Classical.choose_spec hi.2)).2) hyZ
              · intro hacc
                have hnone := (hinv.acc_none_iff i).mpr hi.1
                rw [hnone] at hacc
                cases hacc
            · rw [dite_eq_right hi]
          rw [hfilt]
          exact hinv.acc_count_assigned y hy
      · intro y hy
        change (if y ∈ Z then some stepIdx else st.roundOf y) = none at hy
        change (Finset.univ.filter fun i =>
            (if hi : i ∈ st.rem ∧ (S i ∩ Z).Nonempty then
              some (Classical.choose hi.2) else st.acc i) = some y).card = 0
        by_cases hyZ : y ∈ Z
        · rw [ite_eq_left hyZ] at hy; cases hy
        · rw [ite_eq_right hyZ] at hy
          have hfilt : (Finset.univ.filter fun i =>
              (if hi : i ∈ st.rem ∧ (S i ∩ Z).Nonempty then
                some (Classical.choose hi.2) else st.acc i) = some y) =
              Finset.univ.filter fun i => st.acc i = some y := by
            ext i
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            by_cases hi : i ∈ st.rem ∧ (S i ∩ Z).Nonempty
            · rw [dite_eq_left hi]
              constructor
              · intro h
                injection h with h
                exact absurd (h ▸ (Finset.mem_inter.mp (Classical.choose_spec hi.2)).2) hyZ
              · intro hacc
                have hnone := (hinv.acc_none_iff i).mpr hi.1
                rw [hnone] at hacc
                cases hacc
            · rw [dite_eq_right hi]
          rw [hfilt]
          exact hinv.acc_count_unassigned y hy

/-- Loop invariant propagation for `decodeLoop`. -/
theorem decodeLoop_soundInv [Fintype Y] [DecidableEq Y]
    (S : Fin t → Finset Y) (m₀ : Y → ℕ) :
    ∀ fuel stepIdx st st',
      DecodeSoundInv S m₀ stepIdx st →
      decodeLoop S fuel stepIdx st = some st' →
      ∃ stepEnd, DecodeSoundInv S m₀ stepEnd st' ∧ st'.rem = ∅ := by
  intro fuel
  induction fuel with
  | zero =>
    intro stepIdx st st' hinv hloop
    unfold decodeLoop at hloop
    split_ifs at hloop with hrem
    · injection hloop with hst'; subst hst'
      exact ⟨stepIdx, hinv, hrem⟩
  | succ fuel ih =>
    intro stepIdx st st' hinv hloop
    unfold decodeLoop at hloop
    split_ifs at hloop with hrem
    · injection hloop with hst'; subst hst'
      exact ⟨stepIdx, hinv, hrem⟩
    · cases hstep : decodeStep S stepIdx st with
      | none => rw [hstep] at hloop; cases hloop
      | some st₁ =>
        rw [hstep] at hloop
        obtain ⟨hinv₁, _⟩ := decodeStep_soundInv S m₀ hinv hstep
        exact ih (stepIdx + 1) st₁ st' hinv₁ hloop

/-- **Soundness of Lemma 1 (`lem:profile`):** whenever `decodeProfile S m = some g`, the
recovered choice vector `g` is realizable and has multiplicity profile `m`. -/
theorem decodeProfile_sound [Fintype Y] [DecidableEq Y]
    (S : Fin t → Finset Y) (m : Y → ℕ) {g : Fin t → Y}
    (hdec : decodeProfile S m = some g) :
    IsRealizableChoice S g ∧ choiceProfile g = m := by
  classical
  unfold decodeProfile at hdec
  by_cases hsum : ∑ y : Y, m y ≠ t
  · rw [ite_eq_left hsum] at hdec; cases hdec
  · rw [ite_eq_right hsum] at hdec
    push Not at hsum
    cases hloop : decodeLoop S t 0 ⟨Finset.univ, m, fun _ => none, fun _ => none⟩ with
    | none => rw [hloop] at hdec; cases hdec
    | some st =>
      rw [hloop] at hdec
      dsimp only at hdec
      split_ifs at hdec with hall
      · injection hdec with hg
        subst hg
        have hinv₀ : DecodeSoundInv S m 0 ⟨Finset.univ, m, fun _ => none, fun _ => none⟩ :=
          { sum_eq := by simpa using hsum
            round_lt := fun _ _ h => by cases h
            mult_zero_of_round := fun _ h => by simp at h
            mult_eq_init := fun _ _ => rfl
            rem_avoids_assigned := fun _ _ _ h => by simp at h
            acc_none_iff := fun _ => by simp
            acc_mem := fun _ _ h => by cases h
            acc_round_min := fun _ _ h => by cases h
            acc_count_assigned := fun _ h => by simp at h
            acc_count_unassigned := fun _ _ => by simp }
        obtain ⟨stepEnd, hinv, hrem⟩ := decodeLoop_soundInv S m t 0 _ st hinv₀ hloop
        have hsumZero : ∑ y : Y, st.mult y = 0 := by rw [hinv.sum_eq, hrem]; rfl
        have hallZero : ∀ y : Y, st.mult y = 0 := fun y =>
          Nat.eq_zero_of_le_zero ((Finset.single_le_sum (f := st.mult)
            (fun _ _ => Nat.zero_le _) (Finset.mem_univ y)).trans_eq hsumZero)
        have haccEq : ∀ i : Fin t, st.acc i = some ((st.acc i).get (hall i)) := fun i =>
          (Option.some_get (hall i)).symm
        constructor
        · refine ⟨fun i => hinv.acc_mem i _ (haccEq i), ?_⟩
          let eY : Y ≃ Fin (Fintype.card Y) := Fintype.equivFin Y
          let key : Y → ℕ × ℕ := fun y => ((st.roundOf y).getD stepEnd, (eY y).val)
          have hkey_inj : Function.Injective key := fun y₁ y₂ h =>
            eY.injective (Fin.ext (congrArg Prod.snd h))
          let r : Y → Y → Prop := fun y₁ y₂ =>
            (key y₁).1 < (key y₂).1 ∨ ((key y₁).1 = (key y₂).1 ∧ (key y₁).2 ≤ (key y₂).2)
          refine ⟨r, ?_, ?_⟩
          · exact
              { refl := fun _ => Or.inr ⟨rfl, le_rfl⟩
                trans := fun _ _ _ h₁ h₂ => by
                  rcases h₁ with h₁ | ⟨he₁, hle₁⟩ <;> rcases h₂ with h₂ | ⟨he₂, hle₂⟩
                  · exact Or.inl (lt_trans h₁ h₂)
                  · exact Or.inl (he₂ ▸ h₁)
                  · exact Or.inl (he₁.symm ▸ h₂)
                  · exact Or.inr ⟨he₁.trans he₂, hle₁.trans hle₂⟩
                antisymm := fun y₁ y₂ h₁ h₂ => by
                  apply hkey_inj
                  ext
                  · rcases h₁ with h₁ | ⟨he₁, _⟩ <;> rcases h₂ with h₂ | ⟨he₂, _⟩ <;> omega
                  · rcases h₁ with h₁ | ⟨he₁, hle₁⟩ <;> rcases h₂ with h₂ | ⟨he₂, hle₂⟩ <;> omega
                total := fun y₁ y₂ => by
                  rcases lt_trichotomy (key y₁).1 (key y₂).1 with hlt | heq | hgt
                  · exact Or.inl (Or.inl hlt)
                  · rcases le_total (key y₁).2 (key y₂).2 with hle | hge
                    · exact Or.inl (Or.inr ⟨heq, hle⟩)
                    · exact Or.inr (Or.inr ⟨heq.symm, hge⟩)
                  · exact Or.inr (Or.inl hgt) }
          · intro i y hyS
            set g_i := (st.acc i).get (hall i)
            by_cases hyeq : y = g_i
            · subst hyeq; exact Or.inr ⟨rfl, le_rfl⟩
            · obtain ⟨r₀, hr₀, hmin⟩ := hinv.acc_round_min i g_i (haccEq i)
              have hr₀lt : r₀ < stepEnd := hinv.round_lt g_i r₀ hr₀
              cases hry : st.roundOf y with
              | none =>
                exact Or.inl (by
                  change (st.roundOf g_i).getD stepEnd < (st.roundOf y).getD stepEnd
                  rw [hr₀, hry]
                  exact hr₀lt)
              | some r' =>
                exact Or.inl (by
                  change (st.roundOf g_i).getD stepEnd < (st.roundOf y).getD stepEnd
                  rw [hr₀, hry]
                  exact hmin y hyS hyeq r' hry)
        · funext y
          unfold choiceProfile
          have hfilt : (Finset.univ.filter fun i : Fin t => (st.acc i).get (hall i) = y) =
              Finset.univ.filter fun i : Fin t => st.acc i = some y := by
            ext i
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            constructor
            · intro h; rw [← h]; exact haccEq i
            · intro h; rw [haccEq i] at h; exact Option.some.inj h
          rw [hfilt]
          cases hry : st.roundOf y with
          | some r => exact hinv.acc_count_assigned y (by simp [hry])
          | none =>
            rw [hinv.acc_count_unassigned y hry, ← hinv.mult_eq_init y hry, hallZero y]

/-- Loop invariant for completeness of `decodeLoop` given a realizing solution `(g, r)`. -/
private structure CompleteInv [DecidableEq Y]
    (S : Fin t → Finset Y) (g : Fin t → Y) (st : DecodeState t Y) : Prop where
  mult_eq : ∀ y : Y, st.mult y = (st.rem.filter fun i => g i = y).card
  acc_eq : ∀ i : Fin t, i ∉ st.rem → st.acc i = some (g i)

/-- Every nonempty finite subset of a linearly ordered set has a least element. -/
theorem exists_min_of_isLinearOrder {α : Type*} {r : α → α → Prop}
    (hr : IsLinearOrder α r) {A : Finset α} (hA : A.Nonempty) :
    ∃ y ∈ A, ∀ z ∈ A, r y z := by
  classical
  have haux : ∀ k : ℕ, ∀ B : Finset α, B.card = k → B.Nonempty →
      ∃ y ∈ B, ∀ z ∈ B, r y z := by
    intro k
    induction k with
    | zero => intro B hc hne; exact absurd hc (Finset.card_pos.mpr hne).ne'
    | succ k ih =>
      intro B hc hne
      obtain ⟨a, ha⟩ := hne
      by_cases hrest : (B.erase a).Nonempty
      · obtain ⟨y, hy, hmin⟩ :=
          ih (B.erase a) (by rw [Finset.card_erase_of_mem ha, hc]; simp) hrest
        rcases hr.toTotal.total a y with hay | hya
        · refine ⟨a, ha, fun z hz => ?_⟩
          by_cases hza : z = a
          · rw [hza]; exact hr.toIsPartialOrder.toIsPreorder.toRefl.refl a
          · exact hr.toIsPartialOrder.toIsPreorder.toIsTrans.trans a y z hay
              (hmin z (Finset.mem_erase.mpr ⟨hza, hz⟩))
        · refine ⟨y, Finset.mem_of_mem_erase hy, fun z hz => ?_⟩
          by_cases hza : z = a
          · rw [hza]; exact hya
          · exact hmin z (Finset.mem_erase.mpr ⟨hza, hz⟩)
      · rw [Finset.not_nonempty_iff_eq_empty] at hrest
        refine ⟨a, ha, fun z hz => ?_⟩
        have hza : z = a := by
          by_contra hne'
          have : z ∈ B.erase a := Finset.mem_erase.mpr ⟨hne', hz⟩
          rw [hrest] at this
          exact Finset.notMem_empty z this
        rw [hza]
        exact hr.toIsPartialOrder.toIsPreorder.toRefl.refl a
  exact haux A.card A rfl hA

private theorem decodeStep_completeInv [Fintype Y] [DecidableEq Y]
    (S : Fin t → Finset Y) (hS : ∀ i, (S i).Nonempty)
    {g : Fin t → Y} {r : Y → Y → Prop}
    (hgmem : ∀ i, g i ∈ S i) (hr : IsLinearOrder Y r)
    (hreal : ∀ i, ∀ y ∈ S i, r (g i) y)
    {stepIdx : ℕ} {st : DecodeState t Y} (hrem : st.rem.Nonempty)
    (hinv : CompleteInv S g st) :
    ∃ st', decodeStep S stepIdx st = some st' ∧
      CompleteInv S g st' ∧ st'.rem.card < st.rem.card := by
  classical
  let d : Y → ℕ := fun y => (st.rem.filter fun i => y ∈ S i).card
  let Z : Finset Y := Finset.univ.filter fun y => st.mult y = d y ∧ 0 < st.mult y
  have hsub : ∀ y : Y, (st.rem.filter fun i => g i = y) ⊆ (st.rem.filter fun i => y ∈ S i) := by
    intro y i hi
    simp only [Finset.mem_filter] at hi ⊢
    exact ⟨hi.1, hi.2 ▸ hgmem i⟩
  have hforced : ∀ y ∈ Z, ∀ i ∈ st.rem, y ∈ S i → g i = y := by
    intro y hyZ i hiRem hyS
    have hcardEq : (st.rem.filter fun j => g j = y).card =
        (st.rem.filter fun j => y ∈ S j).card := by
      rw [← hinv.mult_eq y]
      exact (Finset.mem_filter.mp hyZ).2.1
    have hEq := Finset.eq_of_subset_of_card_le (hsub y) hcardEq.ge
    have hiMem : i ∈ st.rem.filter fun j => y ∈ S j := Finset.mem_filter.mpr ⟨hiRem, hyS⟩
    rw [← hEq] at hiMem
    exact (Finset.mem_filter.mp hiMem).2
  have hZne : Z.Nonempty := by
    let U : Finset Y := st.rem.biUnion S
    have hUne : U.Nonempty := by
      obtain ⟨i₀, hi₀⟩ := hrem
      obtain ⟨y₀, hy₀⟩ := hS i₀
      exact ⟨y₀, Finset.mem_biUnion.mpr ⟨i₀, hi₀, hy₀⟩⟩
    obtain ⟨y₀, hy₀U, hmin⟩ := exists_min_of_isLinearOrder hr hUne
    obtain ⟨i₀, hi₀Rem, hy₀S⟩ := Finset.mem_biUnion.mp hy₀U
    have heqSet : (st.rem.filter fun i => g i = y₀) = (st.rem.filter fun i => y₀ ∈ S i) := by
      apply Finset.Subset.antisymm (hsub y₀)
      intro i hi
      simp only [Finset.mem_filter] at hi ⊢
      refine ⟨hi.1, ?_⟩
      have h1 : r (g i) y₀ := hreal i y₀ hi.2
      have h2 : r y₀ (g i) :=
        hmin (g i) (Finset.mem_biUnion.mpr ⟨i, hi.1, hgmem i⟩)
      exact hr.toIsPartialOrder.toAntisymm.antisymm _ _ h1 h2
    have hcard : st.mult y₀ = d y₀ := by rw [hinv.mult_eq y₀, heqSet]
    have hpos : 0 < st.mult y₀ := by
      rw [hcard]
      exact Finset.card_pos.mpr ⟨i₀, Finset.mem_filter.mpr ⟨hi₀Rem, hy₀S⟩⟩
    exact ⟨y₀, Finset.mem_filter.mpr ⟨Finset.mem_univ y₀, hcard, hpos⟩⟩
  have hnoTwo : ¬ ∃ i ∈ st.rem, 2 ≤ (S i ∩ Z).card := by
    rintro ⟨i, hiRem, htwo⟩
    obtain ⟨y₁, hy₁, y₂, hy₂, hne⟩ := Finset.one_lt_card.mp (by omega : 1 < (S i ∩ Z).card)
    have h1 := hforced y₁ (Finset.mem_inter.mp hy₁).2 i hiRem (Finset.mem_inter.mp hy₁).1
    have h2 := hforced y₂ (Finset.mem_inter.mp hy₂).2 i hiRem (Finset.mem_inter.mp hy₂).1
    exact hne (h1.symm.trans h2)
  have hZne_empty : Z ≠ ∅ := Finset.nonempty_iff_ne_empty.mp hZne
  let st' : DecodeState t Y :=
    ⟨st.rem.filter fun i => S i ∩ Z = ∅,
      fun y => if y ∈ Z then 0 else st.mult y,
      fun i => if hi : i ∈ st.rem ∧ (S i ∩ Z).Nonempty then
        some (Classical.choose hi.2) else st.acc i,
      fun y => if y ∈ Z then some stepIdx else st.roundOf y⟩
  refine ⟨st', ?_, ?_, ?_⟩
  · unfold decodeStep
    dsimp only [st']
    rw [ite_eq_right hZne_empty, ite_eq_right hnoTwo]
  · refine ⟨?_, ?_⟩
    · intro y
      dsimp only [st']
      by_cases hyZ : y ∈ Z
      · rw [ite_eq_left hyZ]
        symm
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro i hi
        simp only [Finset.mem_filter] at hi
        intro hgi
        have hyS : y ∈ S i := hgi ▸ hgmem i
        have : y ∈ S i ∩ Z := Finset.mem_inter.mpr ⟨hyS, hyZ⟩
        rw [hi.2] at this
        exact Finset.notMem_empty y this
      · rw [ite_eq_right hyZ, hinv.mult_eq y]
        congr 1
        ext i
        simp only [Finset.mem_filter]
        constructor
        · rintro ⟨hiRem, hgi⟩
          refine ⟨⟨hiRem, ?_⟩, hgi⟩
          rw [Finset.eq_empty_iff_forall_notMem]
          intro z hz
          have hzS := (Finset.mem_inter.mp hz).1
          have hzZ := (Finset.mem_inter.mp hz).2
          have hgz := hforced z hzZ i hiRem hzS
          rw [hgi] at hgz
          exact hyZ (hgz ▸ hzZ)
        · rintro ⟨⟨hiRem, _⟩, hgi⟩
          exact ⟨hiRem, hgi⟩
    · intro i hiNotRem'
      dsimp only [st'] at hiNotRem' ⊢
      simp only [Finset.mem_filter, not_and] at hiNotRem'
      by_cases hiRem : i ∈ st.rem
      · have hne : (S i ∩ Z).Nonempty := Finset.nonempty_iff_ne_empty.mpr (hiNotRem' hiRem)
        rw [dite_eq_left ⟨hiRem, hne⟩]
        have hch := Classical.choose_spec hne
        congr 1
        exact (hforced _ (Finset.mem_inter.mp hch).2 i hiRem (Finset.mem_inter.mp hch).1).symm
      · rw [dite_eq_right (fun h => hiRem h.1)]
        exact hinv.acc_eq i hiRem
  · obtain ⟨y₀, hy₀Z⟩ := hZne
    have hpos : 0 < d y₀ := by
      have := (Finset.mem_filter.mp hy₀Z).2
      omega
    obtain ⟨i₀, hi₀⟩ := Finset.card_pos.mp hpos
    simp only [Finset.mem_filter] at hi₀
    apply Finset.card_lt_card
    rw [Finset.ssubset_iff_of_subset (Finset.filter_subset _ _)]
    refine ⟨i₀, hi₀.1, ?_⟩
    simp only [Finset.mem_filter, not_and]
    intro _ hEmpty
    have : y₀ ∈ S i₀ ∩ Z := Finset.mem_inter.mpr ⟨hi₀.2, hy₀Z⟩
    rw [hEmpty] at this
    exact Finset.notMem_empty y₀ this

private theorem decodeLoop_completeInv [Fintype Y] [DecidableEq Y]
    (S : Fin t → Finset Y) (hS : ∀ i, (S i).Nonempty)
    {g : Fin t → Y} {r : Y → Y → Prop}
    (hgmem : ∀ i, g i ∈ S i) (hr : IsLinearOrder Y r)
    (hreal : ∀ i, ∀ y ∈ S i, r (g i) y) :
    ∀ fuel stepIdx st,
      st.rem.card ≤ fuel →
      CompleteInv S g st →
      ∃ st', decodeLoop S fuel stepIdx st = some st' ∧
        CompleteInv S g st' ∧ st'.rem = ∅ := by
  intro fuel
  induction fuel with
  | zero =>
    intro stepIdx st hle hinv
    have hrem : st.rem = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hle)
    exact ⟨st, by unfold decodeLoop; rw [ite_eq_left hrem], hinv, hrem⟩
  | succ fuel ih =>
    intro stepIdx st hle hinv
    by_cases hrem : st.rem = ∅
    · exact ⟨st, by unfold decodeLoop; rw [ite_eq_left hrem], hinv, hrem⟩
    · obtain ⟨st', hstep, hinv', hlt⟩ :=
        decodeStep_completeInv S hS hgmem hr hreal (Finset.nonempty_iff_ne_empty.mpr hrem) hinv
      obtain ⟨stEnd, hloop, hinvEnd, hremEnd⟩ := ih (stepIdx + 1) st' (by omega) hinv'
      refine ⟨stEnd, ?_, hinvEnd, hremEnd⟩
      unfold decodeLoop
      rw [ite_eq_right hrem, hstep]
      exact hloop

/-- **Completeness of Lemma 1 (`lem:profile`):** if all $S_i$ are nonempty and $g$ is any
realizable choice vector with multiplicity profile $m$, then `decodeProfile S m = some g`. -/
theorem decodeProfile_complete [Fintype Y] [DecidableEq Y]
    (S : Fin t → Finset Y) (hS : ∀ i, (S i).Nonempty)
    {g : Fin t → Y} (hreal : IsRealizableChoice S g) :
    decodeProfile S (choiceProfile g) = some g := by
  classical
  obtain ⟨hgmem, r, hr, hmin⟩ := hreal
  have hinv₀ : CompleteInv S g ⟨Finset.univ, choiceProfile g, fun _ => none, fun _ => none⟩ :=
    { mult_eq := fun _ => rfl
      acc_eq := fun i hi => absurd (Finset.mem_univ i) hi }
  obtain ⟨stEnd, hloop, hinvEnd, hremEnd⟩ :=
    decodeLoop_completeInv S hS hgmem hr hmin t 0 _ (by simp) hinv₀
  unfold decodeProfile
  rw [ite_eq_right (not_not.mpr (sum_choiceProfile g)), hloop]
  dsimp only
  have hall : ∀ i : Fin t, (stEnd.acc i).isSome := fun i => by
    have hEq := hinvEnd.acc_eq i (by rw [hremEnd]; exact Finset.notMem_empty i)
    simp [hEq]
  rw [dite_eq_left hall]
  congr 1
  funext i
  have hEq := hinvEnd.acc_eq i (by rw [hremEnd]; exact Finset.notMem_empty i)
  simp [hEq]

/-- **Uniqueness part of Lemma 1 (`lem:profile`):** two realizable choice vectors for nonempty
subsets $S_1, \dots, S_t$ with the same multiplicity profile must be identical. -/
theorem profile_decoding_unique [Finite Y] [DecidableEq Y]
    (S : Fin t → Finset Y) (hS : ∀ i, (S i).Nonempty)
    {g₁ g₂ : Fin t → Y} (h₁ : IsRealizableChoice S g₁) (h₂ : IsRealizableChoice S g₂)
    (hm : choiceProfile g₁ = choiceProfile g₂) : g₁ = g₂ := by
  let _ : Fintype Y := Fintype.ofFinite Y
  have hc₁ := decodeProfile_complete S hS h₁
  have hc₂ := decodeProfile_complete S hS h₂
  rw [hm] at hc₁
  exact Option.some.inj (hc₁.symm.trans hc₂)

end ProfileDecodingAbstract

/-! ## Core decomposition and first-upper-element patterns -/

section CoreAndPatterns

variable {V : Type*} [Fintype V] [PartialOrder V] [DecidableEq V]

/-- The core $X := V \setminus B$ relative to an antichain $B \subseteq V$. -/
def core (B : Finset V) : Finset V :=
  Finset.univ \ B

/-- Elements of the core strictly below $b \in B$: $D_b := \{x \in X : x <_P b\}$. -/
noncomputable def lowerCore (B : Finset V) (b : V) : Finset V := by
  classical
  exact (core B).filter fun x => x < b

/-- Elements of the core strictly above $b \in B$: $U_b := \{x \in X : b <_P x\}$. -/
noncomputable def upperCore (B : Finset V) (b : V) : Finset V := by
  classical
  exact (core B).filter fun x => b < x

/-- Lower core side $X^- := \bigcup_{b \in B} D_b$. -/
noncomputable def coreMinus (B : Finset V) : Finset V := by
  classical
  exact B.biUnion (lowerCore B)

/-- Upper core side $X^+ := \bigcup_{b \in B} U_b$. -/
noncomputable def corePlus (B : Finset V) : Finset V := by
  classical
  exact B.biUnion (upperCore B)

/-- Antichain elements having a nonempty upper core set:
$B^+ := \{b \in B : U_b \ne \varnothing\}$. -/
noncomputable def activeAntichain (B : Finset V) : Finset V := by
  classical
  exact B.filter fun b => (upperCore B b).Nonempty

omit [PartialOrder V] in
theorem mem_core {B : Finset V} {x : V} : x ∈ core B ↔ x ∉ B := by
  simp [core]

theorem mem_lowerCore {B : Finset V} {b x : V} :
    x ∈ lowerCore B b ↔ x ∉ B ∧ x < b := by
  classical
  simp [lowerCore, core]

theorem mem_upperCore {B : Finset V} {b x : V} :
    x ∈ upperCore B b ↔ x ∉ B ∧ b < x := by
  classical
  simp [upperCore, core]

theorem mem_coreMinus {B : Finset V} {x : V} :
    x ∈ coreMinus B ↔ x ∉ B ∧ ∃ b ∈ B, x < b := by
  classical
  simp only [coreMinus, Finset.mem_biUnion, mem_lowerCore]
  constructor
  · rintro ⟨b, hb, hxB, hxb⟩; exact ⟨hxB, b, hb, hxb⟩
  · rintro ⟨hxB, b, hb, hxb⟩; exact ⟨b, hb, hxB, hxb⟩

theorem mem_corePlus {B : Finset V} {x : V} :
    x ∈ corePlus B ↔ x ∉ B ∧ ∃ b ∈ B, b < x := by
  classical
  simp only [corePlus, Finset.mem_biUnion, mem_upperCore]
  constructor
  · rintro ⟨b, hb, hxB, hbx⟩; exact ⟨hxB, b, hb, hbx⟩
  · rintro ⟨hxB, b, hb, hbx⟩; exact ⟨b, hb, hxB, hbx⟩

theorem mem_activeAntichain {B : Finset V} {b : V} :
    b ∈ activeAntichain B ↔ b ∈ B ∧ (upperCore B b).Nonempty := by
  classical
  simp [activeAntichain]

/-- Every element of the core $X = V \setminus B$ lies in $X^- \cup X^+$ whenever $B$ is a
maximum antichain (`main.tex`, line 117). -/
theorem core_eq_union_minus_plus {B : Finset V}
    (hB : IsAntichain (· ≤ ·) (B : Set V)) (hmax : B.card = posetWidth V) :
    core B = coreMinus B ∪ corePlus B := by
  ext x
  simp only [core, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_union,
    mem_coreMinus, mem_corePlus]
  constructor
  · intro hxB
    by_contra hcomp
    push Not at hcomp
    have hanti : IsAntichain (· ≤ ·) ((insert x B : Finset V) : Set V) := by
      intro u hu v hv hne huv
      rw [Finset.mem_coe, Finset.mem_insert] at hu hv
      rcases hu with rfl | huB <;> rcases hv with rfl | hvB
      · exact hne rfl
      · exact hcomp.1 hxB v hvB (lt_of_le_of_ne huv hne)
      · exact hcomp.2 hxB u huB (lt_of_le_of_ne huv hne)
      · exact hB huB hvB hne huv
    have hle := card_le_posetWidth_of_isAntichain hanti
    rw [Finset.card_insert_of_notMem hxB, hmax] at hle
    omega
  · rintro (⟨hxB, _⟩ | ⟨hxB, _⟩) <;> exact hxB

/-- $X^-$ and $X^+$ are disjoint for any antichain $B$ (`main.tex`, line 117). -/
theorem disjoint_coreMinus_corePlus {B : Finset V}
    (hB : IsAntichain (· ≤ ·) (B : Set V)) :
    Disjoint (coreMinus B) (corePlus B) := by
  rw [Finset.disjoint_left]
  intro x hxMinus hxPlus
  obtain ⟨_, b₂, hb₂, hxb₂⟩ := mem_coreMinus.mp hxMinus
  obtain ⟨_, b₁, hb₁, hb₁x⟩ := mem_corePlus.mp hxPlus
  have hlt : b₁ < b₂ := lt_trans hb₁x hxb₂
  exact hB hb₁ hb₂ hlt.ne hlt.le

/-- Cardinality partition $|X^-| + |X^+| = |X|$ for a maximum antichain $B$. -/
theorem card_coreMinus_add_card_corePlus {B : Finset V}
    (hB : IsAntichain (· ≤ ·) (B : Set V)) (hmax : B.card = posetWidth V) :
    (coreMinus B).card + (corePlus B).card = (core B).card := by
  rw [← Finset.card_union_of_disjoint (disjoint_coreMinus_corePlus hB),
    ← core_eq_union_minus_plus hB hmax]

/-- Cardinality of the core: $|X| = |V| - \mathrm{width}(V)$. -/
theorem card_core {B : Finset V} (hmax : B.card = posetWidth V) :
    (core B).card = Fintype.card V - posetWidth V := by
  simp [core, Finset.card_sdiff, hmax]

/-- **Equation (3) (`eq:s-bound`, `main.tex`, lines 117–120):** for any maximum antichain $B$,
either $2 |X^+| \le |X|$ in $P$ or $2 |X^-| \le |X|$ (so reversing $P$ yields $s \le k/2$). -/
theorem corePlus_le_half_or_coreMinus_le_half {B : Finset V}
    (hB : IsAntichain (· ≤ ·) (B : Set V)) (hmax : B.card = posetWidth V) :
    2 * (corePlus B).card ≤ (core B).card ∨ 2 * (coreMinus B).card ≤ (core B).card := by
  have := card_coreMinus_add_card_corePlus hB hmax
  omega

/-- Reversing a `FinitePoset` swaps `coreMinus` and `corePlus` on the same index set `B`. -/
theorem card_corePlus_reverse (P : FinitePoset) (B : Finset P.Elem) :
    let B' : Finset P.reverse.Elem := B.map ⟨fun (x : P.Elem) => (⟨x.val⟩ : P.reverse.Elem),
      fun _ _ h => FinitePoset.Elem.ext (congrArg (fun z : P.reverse.Elem => z.val) h)⟩
    (corePlus B').card = (coreMinus B).card := by
  intro B'
  let f : P.Elem ↪ P.reverse.Elem :=
    ⟨fun x => ⟨x.val⟩, fun _ _ h =>
      FinitePoset.Elem.ext (congrArg (fun z : P.reverse.Elem => z.val) h)⟩
  have heq : corePlus B' = (coreMinus B).map f := by
    ext x
    simp only [mem_corePlus, Finset.mem_map, mem_coreMinus]
    constructor
    · rintro ⟨hxB', b', hb'B', hb'x⟩
      obtain ⟨b, hbB, rfl⟩ := Finset.mem_map.mp hb'B'
      refine ⟨⟨x.val⟩, ⟨fun h => hxB' (Finset.mem_map.mpr ⟨⟨x.val⟩, h, rfl⟩), b, hbB, ?_⟩, rfl⟩
      exact hb'x
    · rintro ⟨y, ⟨hyB, b, hbB, hyb⟩, rfl⟩
      refine ⟨fun h => ?_, ⟨b.val⟩, Finset.mem_map.mpr ⟨b, hbB, rfl⟩, hyb⟩
      obtain ⟨z, hzB, hzy⟩ := Finset.mem_map.mp h
      have : z = y := FinitePoset.Elem.ext (congrArg (fun w : P.reverse.Elem => w.val) hzy)
      exact hyB (this ▸ hzB)
  rw [heq, Finset.card_map]

/-- A first-upper-element pattern $R = (u_b)_{b \in B^+}$ choosing $u_b \in U_b$ for each
$b \in B$ with $U_b \ne \varnothing$. -/
@[ext]
structure Pattern (B : Finset V) where
  /-- Chosen first element $u_b \in U_b$ for each $b \in B^+$. -/
  choice : ∀ b : V, b ∈ activeAntichain B → V
  /-- Validity: $u_b \in U_b$. -/
  mem_upper : ∀ b (hb : b ∈ activeAntichain B), choice b hb ∈ upperCore B b

instance instFinitePattern (B : Finset V) : Finite (Pattern B) := by
  have hinj : Function.Injective (fun (R : Pattern B) (b : { b : V // b ∈ activeAntichain B }) =>
      R.choice b.1 b.2) := by
    intro R₁ R₂ h
    ext b hb
    exact congrFun h ⟨b, hb⟩
  exact Finite.of_injective _ hinj

/-- The combined strict edge relation for a pattern $R$: original relations $x <_P y$ together
with Equation (4) ($u_b < y$ for $y \in U_b \setminus \{u_b\}$). -/
def patternEdge (B : Finset V) (R : Pattern B) (x y : V) : Prop :=
  x < y ∨ ∃ (b : V) (hb : b ∈ activeAntichain B),
    x = R.choice b hb ∧ y ∈ upperCore B b ∧ y ≠ x

theorem patternEdge_iff {B : Finset V} {R : Pattern B} {x y : V} :
    patternEdge B R x y ↔
      x < y ∨ ∃ (b : V) (hb : b ∈ activeAntichain B),
        x = R.choice b hb ∧ y ∈ upperCore B b ∧ y ≠ x := by rfl

/-- Transitive closure of the pattern relations (`main.tex`, line 128). -/
def patternTC (B : Finset V) (R : Pattern B) : V → V → Prop :=
  Relation.TransGen (patternEdge B R)

theorem patternTC_iff {B : Finset V} {R : Pattern B} {x y : V} :
    patternTC B R x y ↔ Relation.TransGen (patternEdge B R) x y := by rfl

/-- A pattern $R$ is **consistent** iff the original relations together with Equation (4) are
acyclic (`main.tex`, line 128). -/
def Pattern.IsConsistent (B : Finset V) (R : Pattern B) : Prop :=
  ∀ x : V, ¬ patternTC B R x x

theorem Pattern.isConsistent_iff {B : Finset V} {R : Pattern B} :
    R.IsConsistent B ↔ ∀ x : V, ¬ patternTC B R x x := by rfl

/-- The poset $P_R$ obtained as the transitive closure of a consistent pattern $R$. -/
@[ext]
structure PatternPoset (B : Finset V) (R : Pattern B) (hR : R.IsConsistent B) where
  /-- Underlying element of $V$. -/
  val : V

/-- Underlying bijection between `PatternPoset B R hR` and `V`. -/
@[expose] def patternPosetEquiv (B : Finset V) (R : Pattern B) (hR : R.IsConsistent B) :
    PatternPoset B R hR ≃ V where
  toFun := PatternPoset.val
  invFun := PatternPoset.mk
  left_inv _ := rfl
  right_inv _ := rfl

instance instFintypePatternPoset (B : Finset V) (R : Pattern B) (hR : R.IsConsistent B) :
    Fintype (PatternPoset B R hR) :=
  Fintype.ofEquiv V (patternPosetEquiv B R hR).symm

instance instDecidableEqPatternPoset (B : Finset V) (R : Pattern B) (hR : R.IsConsistent B) :
    DecidableEq (PatternPoset B R hR) :=
  fun x y => decidable_of_iff (x.val = y.val) PatternPoset.ext_iff.symm

instance instPartialOrderPatternPoset (B : Finset V) (R : Pattern B) (hR : R.IsConsistent B) :
    PartialOrder (PatternPoset B R hR) where
  le x y := x = y ∨ patternTC B R x.val y.val
  lt x y := patternTC B R x.val y.val
  le_refl _ := Or.inl rfl
  le_trans _ _ _ hxy hyz := by
    rcases hxy with rfl | hxy
    · exact hyz
    · rcases hyz with rfl | hyz
      · exact Or.inr hxy
      · exact Or.inr (Relation.TransGen.trans hxy hyz)
  le_antisymm x _ hxy hyx := by
    rcases hxy with rfl | hxy
    · rfl
    · rcases hyx with rfl | hyx
      · rfl
      · exact (hR x.val (Relation.TransGen.trans hxy hyx)).elim
  lt_iff_le_not_ge x y := by
    constructor
    · intro hxy
      refine ⟨Or.inr hxy, ?_⟩
      rintro (heq | hyx)
      · cases heq; exact hR x.val hxy
      · exact hR x.val (Relation.TransGen.trans hxy hyx)
    · rintro ⟨rfl | hxy, hnot⟩
      · exact (hnot (Or.inl rfl)).elim
      · exact hxy

@[simp]
theorem patternPoset_lt_iff {B : Finset V} {R : Pattern B} {hR : R.IsConsistent B}
    (x y : PatternPoset B R hR) : x < y ↔ patternTC B R x.val y.val := Iff.rfl

@[simp]
theorem patternPoset_le_iff {B : Finset V} {R : Pattern B} {hR : R.IsConsistent B}
    (x y : PatternPoset B R hR) : x ≤ y ↔ x = y ∨ patternTC B R x.val y.val := Iff.rfl

/-- The multiplicity profile $M_u = |\{b \in B^+ : u_b = u\}|$ ($u \in X^+$) of a pattern $R$. -/
noncomputable def patternProfile (B : Finset V) (R : Pattern B) (u : V) : ℕ := by
  classical
  exact ((activeAntichain B).attach.filter fun b => R.choice b.1 b.2 = u).card

theorem patternProfile_eq (B : Finset V) (R : Pattern B) (u : V) :
    patternProfile B R u =
      ((activeAntichain B).attach.filter fun b => R.choice b.1 b.2 = u).card := by
  classical
  unfold patternProfile
  congr 1

/-- Every linear extension $L \in \mathcal{L}(P)$ uniquely determines a consistent pattern $R$
by selecting the $L$-first element of each nonempty $U_b$. -/
noncomputable def patternOfLinearExt (B : Finset V) (L : LinearExtensionRel V) :
    { R : Pattern B // R.IsConsistent B } := by
  classical
  have hex : ∀ b (hb : b ∈ activeAntichain B),
      ∃ u ∈ upperCore B b, ∀ y ∈ upperCore B b, L.rel u y := fun b hb =>
    exists_min_of_isLinearOrder L.isLinearOrder (mem_activeAntichain.mp hb).2
  let R : Pattern B :=
    ⟨fun b hb => Classical.choose (hex b hb), fun b hb => (Classical.choose_spec (hex b hb)).1⟩
  have hEdge : ∀ x y, patternEdge B R x y → L.rel x y ∧ x ≠ y := by
    intro x y h
    rcases h with hlt | ⟨b, hb, rfl, hyU, hne⟩
    · exact ⟨L.extends_le x y hlt.le, hlt.ne⟩
    · exact ⟨(Classical.choose_spec (hex b hb)).2 y hyU, hne.symm⟩
  have hTC : ∀ x y, patternTC B R x y → L.rel x y ∧ x ≠ y := by
    intro x y h
    induction h with
    | single hxy => exact hEdge _ _ hxy
    | tail _ hbc ih =>
      obtain ⟨h1, _⟩ := ih
      obtain ⟨h2, hne2⟩ := hEdge _ _ hbc
      refine ⟨L.isLinearOrder.toIsPartialOrder.toIsPreorder.toIsTrans.trans _ _ _ h1 h2, ?_⟩
      intro heq
      subst heq
      exact hne2 (L.isLinearOrder.toIsPartialOrder.toAntisymm.antisymm _ _ h2 h1)
  exact ⟨R, fun x hxx => (hTC x x hxx).2 rfl⟩

/-- **Equation (5) (`eq:partition`, `main.tex`, lines 130–133):** linear extensions of $P$
partition disjointly across consistent patterns $R$:
$$\mathcal{L}(P) \simeq \bigsqcup_{R \text{ consistent}} \mathcal{L}(P_R).$$ -/
noncomputable def linearExtPartitionEquiv (B : Finset V) :
    LinearExtensionRel V ≃
      Σ R : { R : Pattern B // R.IsConsistent B }, LinearExtensionRel (PatternPoset B R.1 R.2) := by
  classical
  let toBase : ∀ {R : Pattern B} {hR : R.IsConsistent B},
      LinearExtensionRel (PatternPoset B R hR) → LinearExtensionRel V := fun {R hR} L' =>
    ⟨fun x y => L'.rel ⟨x⟩ ⟨y⟩,
      { refl := fun x => L'.isLinearOrder.toIsPartialOrder.toIsPreorder.toRefl.refl ⟨x⟩
        trans := fun _ _ _ =>
          L'.isLinearOrder.toIsPartialOrder.toIsPreorder.toIsTrans.trans _ _ _
        antisymm := fun x y h₁ h₂ =>
          congrArg PatternPoset.val
            (L'.isLinearOrder.toIsPartialOrder.toAntisymm.antisymm ⟨x⟩ ⟨y⟩ h₁ h₂)
        total := fun x y => L'.isLinearOrder.toTotal.total ⟨x⟩ ⟨y⟩ },
      fun x y hxy => by
        rcases eq_or_lt_of_le hxy with rfl | hlt
        · exact L'.isLinearOrder.toIsPartialOrder.toIsPreorder.toRefl.refl ⟨x⟩
        · exact L'.extends_le ⟨x⟩ ⟨y⟩ (Or.inr (Relation.TransGen.single (Or.inl hlt)))⟩
  refine
    { toFun := fun L => ?_
      invFun := fun ⟨_, L'⟩ => toBase L'
      left_inv := ?_
      right_inv := ?_ }
  · let R := patternOfLinearExt B L
    have hEdge : ∀ x y, patternEdge B R.1 x y → L.rel x y := by
      intro x y h
      rcases h with hlt | ⟨b, hb, rfl, hyU, _⟩
      · exact L.extends_le x y hlt.le
      · have hex := exists_min_of_isLinearOrder L.isLinearOrder (mem_activeAntichain.mp hb).2
        exact (Classical.choose_spec hex).2 y hyU
    have hTC : ∀ x y, patternTC B R.1 x y → L.rel x y := by
      intro x y h
      induction h with
      | single hxy => exact hEdge _ _ hxy
      | tail _ hbc ih =>
        exact L.isLinearOrder.toIsPartialOrder.toIsPreorder.toIsTrans.trans _ _ _ ih (hEdge _ _ hbc)
    refine ⟨R, ⟨fun x y => L.rel x.val y.val, ?_, ?_⟩⟩
    · exact
        { refl := fun x => L.isLinearOrder.toIsPartialOrder.toIsPreorder.toRefl.refl x.val
          trans := fun _ _ _ =>
            L.isLinearOrder.toIsPartialOrder.toIsPreorder.toIsTrans.trans _ _ _
          antisymm := fun x y h₁ h₂ =>
            PatternPoset.ext
              (L.isLinearOrder.toIsPartialOrder.toAntisymm.antisymm x.val y.val h₁ h₂)
          total := fun x y => L.isLinearOrder.toTotal.total x.val y.val }
    · rintro x y (rfl | htc)
      · exact L.isLinearOrder.toIsPartialOrder.toIsPreorder.toRefl.refl x.val
      · exact hTC x.val y.val htc
  · intro L
    ext x y
    rfl
  · rintro ⟨⟨R, hR⟩, L'⟩
    let L₀ : LinearExtensionRel V := toBase L'
    have hReq : ∀ b (hb : b ∈ activeAntichain B),
        (patternOfLinearExt B L₀).1.choice b hb = R.choice b hb := by
      intro b hb
      set u := R.choice b hb
      set v := (patternOfLinearExt B L₀).1.choice b hb
      have hvU : v ∈ upperCore B b := (patternOfLinearExt B L₀).1.mem_upper b hb
      have hvu : L'.rel ⟨v⟩ ⟨u⟩ := by
        have hex := exists_min_of_isLinearOrder L₀.isLinearOrder (mem_activeAntichain.mp hb).2
        exact (Classical.choose_spec hex).2 u (R.mem_upper b hb)
      by_contra hne
      have huv : L'.rel ⟨u⟩ ⟨v⟩ :=
        L'.extends_le ⟨u⟩ ⟨v⟩
          (Or.inr (Relation.TransGen.single (Or.inr ⟨b, hb, rfl, hvU, hne⟩)))
      have heq := L'.isLinearOrder.toIsPartialOrder.toAntisymm.antisymm ⟨v⟩ ⟨u⟩ hvu huv
      exact hne (congrArg PatternPoset.val heq)
    have hfst : patternOfLinearExt B L₀ = ⟨R, hR⟩ := by
      apply Subtype.ext
      ext b hb
      exact hReq b hb
    have hheq : ∀ (R₁ : { R : Pattern B // R.IsConsistent B }) (hEq : R₁ = ⟨R, hR⟩)
        (L₁ : LinearExtensionRel (PatternPoset B R₁.1 R₁.2)),
        (∀ x y : V, L₁.rel ⟨x⟩ ⟨y⟩ ↔ L'.rel ⟨x⟩ ⟨y⟩) → HEq L₁ L' := by
      intro R₁ hEq L₁ hrel
      subst hEq
      apply heq_of_eq
      ext x y
      exact hrel x.val y.val
    exact Sigma.ext hfst (hheq _ hfst _ fun _ _ => Iff.rfl)

/-- **Equation (5) (`eq:partition`) in cardinality form:**
$$e(V) = \sum_{R \text{ consistent}} e(P_R).$$ -/
theorem numLinearExtensionsOf_eq_sum_consistent_patterns (B : Finset V) :
    let _ : Fintype { R : Pattern B // R.IsConsistent B } := Fintype.ofFinite _
    numLinearExtensionsOf V =
      ∑ R : { R : Pattern B // R.IsConsistent B },
        numLinearExtensionsOf (PatternPoset B R.1 R.2) := by
  classical
  let _ : Fintype { R : Pattern B // R.IsConsistent B } := Fintype.ofFinite _
  let _ : ∀ R : { R : Pattern B // R.IsConsistent B },
      Fintype (LinearExtensionRank (PatternPoset B R.1 R.2)) := fun _ => Fintype.ofFinite _
  let _ : ∀ R : { R : Pattern B // R.IsConsistent B },
      Fintype (LinearExtensionRel (PatternPoset B R.1 R.2)) := fun R =>
    Fintype.ofEquiv (LinearExtensionRank (PatternPoset B R.1 R.2))
      (linearExtensionRankEquivRel _)
  rw [numLinearExtensionsOf_eq_card_rel, Nat.card_congr (linearExtPartitionEquiv B),
    Nat.card_eq_fintype_card, Fintype.card_sigma]
  refine Finset.sum_congr rfl fun R _ => ?_
  rw [numLinearExtensionsOf_eq_card_rel, Nat.card_eq_fintype_card]

/-- **Every consistent pattern is realizable on $X^+$ (`main.tex`, line 158):** restricting any
linear extension of $P_R$ to $X^+$ makes $u_b$ the first element of $U_b$ for all $b \in B^+$. -/
theorem consistent_pattern_realizable {B : Finset V} {R : Pattern B} (hR : R.IsConsistent B) :
    ∃ r : V → V → Prop, IsLinearOrder V r ∧
      ∀ b (hb : b ∈ activeAntichain B), ∀ y ∈ upperCore B b, r (R.choice b hb) y := by
  classical
  have hpos : 0 < Nat.card (LinearExtensionRel (PatternPoset B R hR)) := by
    rw [← numLinearExtensionsOf_eq_card_rel]
    exact numLinearExtensionsOf_pos (PatternPoset B R hR)
  have hne : Nonempty (LinearExtensionRel (PatternPoset B R hR)) :=
    (Nat.card_pos_iff.mp hpos).1
  obtain ⟨L⟩ := hne
  refine ⟨fun x y => L.rel ⟨x⟩ ⟨y⟩, ?_, ?_⟩
  · exact
      { refl := fun x => L.isLinearOrder.toIsPartialOrder.toIsPreorder.toRefl.refl ⟨x⟩
        trans := fun _ _ _ =>
          L.isLinearOrder.toIsPartialOrder.toIsPreorder.toIsTrans.trans _ _ _
        antisymm := fun x y h₁ h₂ =>
          congrArg PatternPoset.val
            (L.isLinearOrder.toIsPartialOrder.toAntisymm.antisymm ⟨x⟩ ⟨y⟩ h₁ h₂)
        total := fun x y => L.isLinearOrder.toTotal.total ⟨x⟩ ⟨y⟩ }
  · intro b hb y hyU
    by_cases hyeq : y = R.choice b hb
    · subst hyeq
      exact L.isLinearOrder.toIsPartialOrder.toIsPreorder.toRefl.refl _
    · exact L.extends_le ⟨R.choice b hb⟩ ⟨y⟩
        (Or.inr (Relation.TransGen.single (Or.inr ⟨b, hb, rfl, hyU, hyeq⟩)))

/-- **Profile injectivity on consistent patterns (`main.tex`, lines 158–163):** distinct
consistent patterns have distinct multiplicity profiles $M_u = |\{b \in B^+ : u_b = u\}|$. -/
theorem consistent_pattern_profile_injective {B : Finset V}
    {R₁ R₂ : Pattern B} (h₁ : R₁.IsConsistent B) (h₂ : R₂.IsConsistent B)
    (hprof : ∀ u ∈ corePlus B, patternProfile B R₁ u = patternProfile B R₂ u) :
    R₁ = R₂ := by
  classical
  let eB : Fin (activeAntichain B).card ≃ { b : V // b ∈ activeAntichain B } :=
    (Fintype.equivFinOfCardEq (Fintype.card_coe _)).symm
  let S : Fin (activeAntichain B).card → Finset { u : V // u ∈ corePlus B } := fun i =>
    (upperCore B (eB i).1).attach.map
      ⟨fun (x : { u : V // u ∈ upperCore B (eB i).1 }) =>
          (⟨x.1, Finset.mem_biUnion.mpr
            ⟨(eB i).1, (mem_activeAntichain.mp (eB i).2).1, x.2⟩⟩ : { u : V // u ∈ corePlus B }),
        fun _ _ h => Subtype.ext (congrArg (fun z : { u : V // u ∈ corePlus B } => z.1) h)⟩
  have hSne : ∀ i, (S i).Nonempty := fun i => by
    obtain ⟨u, hu⟩ := (mem_activeAntichain.mp (eB i).2).2
    exact ⟨⟨u, Finset.mem_biUnion.mpr ⟨(eB i).1, (mem_activeAntichain.mp (eB i).2).1, hu⟩⟩,
      Finset.mem_map.mpr ⟨⟨u, hu⟩, Finset.mem_attach _ _, rfl⟩⟩
  let toChoice : Pattern B → Fin (activeAntichain B).card → { u : V // u ∈ corePlus B } :=
    fun R i => ⟨R.choice (eB i).1 (eB i).2,
      Finset.mem_biUnion.mpr ⟨(eB i).1, (mem_activeAntichain.mp (eB i).2).1,
        R.mem_upper (eB i).1 (eB i).2⟩⟩
  have hrealOf : ∀ R : Pattern B, R.IsConsistent B → IsRealizableChoice S (toChoice R) := by
    intro R hR
    obtain ⟨r, hr, hmin⟩ := consistent_pattern_realizable hR
    refine ⟨fun i => Finset.mem_map.mpr
      ⟨⟨R.choice (eB i).1 (eB i).2, R.mem_upper (eB i).1 (eB i).2⟩,
        Finset.mem_attach _ _, rfl⟩,
      fun x y => r x.1 y.1, ?_, ?_⟩
    · exact
        { refl := fun x => hr.toIsPartialOrder.toIsPreorder.toRefl.refl x.1
          trans := fun _ _ _ => hr.toIsPartialOrder.toIsPreorder.toIsTrans.trans _ _ _
          antisymm := fun x y h₁ h₂ =>
            Subtype.ext (hr.toIsPartialOrder.toAntisymm.antisymm x.1 y.1 h₁ h₂)
          total := fun x y => hr.toTotal.total x.1 y.1 }
    · intro i y hy
      obtain ⟨⟨u, hu⟩, _, hEq⟩ := Finset.mem_map.mp hy
      have huy : y.1 = u := congrArg (fun z : { u : V // u ∈ corePlus B } => z.1) hEq.symm
      rw [huy]
      exact hmin (eB i).1 (eB i).2 u hu
  have hprofEq : choiceProfile (toChoice R₁) = choiceProfile (toChoice R₂) := by
    funext u
    have hcard : ∀ R : Pattern B, choiceProfile (toChoice R) u = patternProfile B R u.1 := by
      intro R
      unfold choiceProfile patternProfile
      refine Finset.card_bij (fun i _ => eB i) (fun i hi => ?_) (fun i₁ _ i₂ _ h => eB.injective h)
        (fun b hb => ?_)
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_attach] at hi ⊢
        exact congrArg (fun z : { u : V // u ∈ corePlus B } => z.1) hi
      · simp only [Finset.mem_filter, Finset.mem_attach, true_and] at hb
        refine ⟨eB.symm b, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, eB.apply_symm_apply b⟩
        apply Subtype.ext
        simpa [toChoice] using hb
    rw [hcard R₁, hcard R₂]
    exact hprof u.1 u.2
  have hEqChoice :=
    profile_decoding_unique S hSne (hrealOf R₁ h₁) (hrealOf R₂ h₂) hprofEq
  ext b hb
  have h := congrArg (fun z : { u : V // u ∈ corePlus B } => z.1)
    (congrFun hEqChoice (eB.symm ⟨b, hb⟩))
  simpa [toChoice] using h

end CoreAndPatterns

end Papers.arxiv_2608_19505
