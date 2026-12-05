module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vishesh Jain, Dylan King, Clayton Mizgerd,
   "The online monotone array completion problem", arXiv:2606.32015 (v1),
   https://arxiv.org/abs/2606.32015. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_32015.Defs

/-!
# Online Monotone Array Completion: Block Decomposition and Potential Function

Formalization of the maximal-block decomposition and parameterized potential function $Q(a)$ on
monotone partial arrays of length $n$ for the without-replacement online monotone array completion
game:

- Maximal contiguous empty blocks (`PartialArray.blockStarts`, `leftFilled`, `rightFilled`,
  `blockEnd`, `blockCap`, `blockLeftVal`, `blockRightVal`, `blockLen`) and basic interval/length
  bounds.
- Parameterized block potential $q_a(B) = \max(c(B) + 1 - a \cdot \mathrm{len}(B), 0)$
  (`PartialArray.blockPotential`) and total potential $Q(a) = \sum_B q_a(B)$
  (`PartialArray.potential`), including nonnegativity, upper bound $Q(a) \le n + 1$, evaluation on
  the empty array, vanishing on complete arrays, and Borel measurability
  (`PartialArray.measurable_potential`).
- Deterministic one-step potential update bounds (`PartialArray.potential_le_of_interior_update`,
  `PartialArray.potential_sub_le_of_edge_update`,
  `PartialArray.potential_sub_eq_of_singleton_update`, and the uniform bound
  `PartialArray.potential_sub_le_two_of_isOneStepUpdate`).

## Main declarations

- `Papers.arxiv_2606_32015.PartialArray.blockStarts`,
  `Papers.arxiv_2606_32015.PartialArray.leftFilled`,
  `Papers.arxiv_2606_32015.PartialArray.rightFilled`,
  `Papers.arxiv_2606_32015.PartialArray.blockEnd`,
  `Papers.arxiv_2606_32015.PartialArray.blockCap`,
  `Papers.arxiv_2606_32015.PartialArray.blockLeftVal`,
  `Papers.arxiv_2606_32015.PartialArray.blockRightVal`,
  `Papers.arxiv_2606_32015.PartialArray.blockLen`,
  `Papers.arxiv_2606_32015.PartialArray.blockPotential`,
  `Papers.arxiv_2606_32015.PartialArray.potential`,
  `Papers.arxiv_2606_32015.PartialArray.measurable_potential`,
  `Papers.arxiv_2606_32015.PartialArray.potential_le_of_interior_update`,
  `Papers.arxiv_2606_32015.PartialArray.potential_sub_le_of_edge_update`,
  `Papers.arxiv_2606_32015.PartialArray.potential_sub_eq_of_singleton_update`,
  `Papers.arxiv_2606_32015.PartialArray.potential_sub_le_two_of_isOneStepUpdate`.

## Source correspondence

Corresponds to the block decomposition, potential definition, and deterministic one-step potential
properties in Section 2 of
`main.tex` (`arXiv:2606.32015v1`).

## Formalization Notes

None.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology Asymptotics

namespace Papers.arxiv_2606_32015

/-! ### Block Decomposition and Potential on Partial Arrays -/

namespace PartialArray

variable {n : ℕ}

/-- Starting coordinates of maximal contiguous empty blocks in `a`. -/
def blockStarts (a : PartialArray n) : Finset (Fin n) :=
  Finset.univ.filter fun l : Fin n ↦ !(a.entries l).isSome &&
    if 0 < l.val then
      (a.entries ⟨l.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) l.isLt⟩).isSome
    else true

lemma mem_blockStarts_iff {a : PartialArray n} {l : Fin n} :
    l ∈ a.blockStarts ↔ a.entries l = none ∧
      ∀ _ : 0 < l.val, (a.entries ⟨l.val - 1, by omega⟩).isSome = true := by
  simp only [blockStarts, Finset.mem_filter, Finset.mem_univ, true_and, Bool.and_eq_true,
    Bool.not_eq_true', Option.isSome_eq_false_iff, Option.isNone_iff_eq_none]
  refine ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, fun h ↦ by simpa [h] using h2⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, ?_⟩⟩
  split_ifs with h
  · exact h2 h
  · rfl

lemma mem_blockStarts {a : PartialArray n} {l : Fin n} :
    l ∈ a.blockStarts ↔ a.entries l = none ∧
      (l.val = 0 ∨ ∃ _ : 0 < l.val, (a.entries ⟨l.val - 1, by omega⟩).isSome = true) := by
  rw [mem_blockStarts_iff]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, if hl : l.val = 0 then Or.inl hl
    else Or.inr ⟨Nat.pos_of_ne_zero hl, h2 (Nat.pos_of_ne_zero hl)⟩⟩,
    fun ⟨h1, h2⟩ ↦ ⟨h1, fun h ↦ h2.elim (fun h0 ↦ absurd h0 (Nat.ne_of_gt h)) (fun ⟨_, h⟩ ↦ h)⟩⟩

/-- Filled coordinates strictly to the left of `l`. -/
def leftFilled (a : PartialArray n) (l : Fin n) : Finset (Fin n) :=
  Finset.univ.filter fun i : Fin n ↦ i < l ∧ (a.entries i).isSome

/-- Filled coordinates strictly to the right of `l`. -/
def rightFilled (a : PartialArray n) (l : Fin n) : Finset (Fin n) :=
  Finset.univ.filter fun j : Fin n ↦ l < j ∧ (a.entries j).isSome

/-- Exclusive right endpoint `≤ n` of the maximal contiguous block starting at `l`. -/
def blockEnd (a : PartialArray n) (l : Fin n) : ℕ :=
  if h : (a.rightFilled l).Nonempty then ((a.rightFilled l).min' h).val else n

lemma lt_blockEnd (a : PartialArray n) (l : Fin n) : l.val < a.blockEnd l := by
  rw [blockEnd]; split_ifs with h
  · exact (Finset.mem_filter.mp ((a.rightFilled l).min'_mem h)).2.1
  · exact l.isLt

lemma blockEnd_le (a : PartialArray n) (l : Fin n) : a.blockEnd l ≤ n := by
  rw [blockEnd]; split_ifs with h
  · exact ((a.rightFilled l).min' h).isLt.le
  · exact le_rfl

lemma entries_eq_none_of_lt_blockEnd {a : PartialArray n} {l k : Fin n}
    (hlk : l < k) (hke : k.val < a.blockEnd l) : a.entries k = none := by
  by_contra hne
  have hk : k ∈ a.rightFilled l :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlk, Option.isSome_iff_ne_none.mpr hne⟩
  have hle : a.blockEnd l ≤ k.val := by
    have hne' : (a.rightFilled l).Nonempty := ⟨k, hk⟩
    rw [blockEnd]; split_ifs; exact Finset.min'_le _ _ hk
  omega

lemma isSome_blockEnd {a : PartialArray n} {l : Fin n} (hr : a.blockEnd l < n) :
    (a.entries ⟨a.blockEnd l, hr⟩).isSome = true := by
  have hne : (a.rightFilled l).Nonempty := by
    by_contra h; have hr' := hr; rw [blockEnd] at hr'; split_ifs at hr'; exact lt_irrefl n hr'
  exact (show (⟨a.blockEnd l, hr⟩ : Fin n) = (a.rightFilled l).min' hne from by
    ext; dsimp; rw [blockEnd]; split_ifs; rfl) ▸
    (Finset.mem_filter.mp ((a.rightFilled l).min'_mem hne)).2.2

lemma blockEnd_le_of_isSome {a : PartialArray n} {l k : Fin n} (hlk : l < k)
    (hk : (a.entries k).isSome = true) : a.blockEnd l ≤ k.val := by
  have hmem : k ∈ a.rightFilled l := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlk, hk⟩
  have hne : (a.rightFilled l).Nonempty := ⟨k, hmem⟩
  rw [blockEnd]; split_ifs; exact Finset.min'_le _ _ hmem

lemma blockEnd_eq_iff {a : PartialArray n} {l : Fin n} {r : ℕ} :
    a.blockEnd l = r ↔ l.val < r ∧ r ≤ n ∧
      (∀ k : Fin n, l < k → k.val < r → a.entries k = none) ∧
      (∀ hr : r < n, (a.entries ⟨r, hr⟩).isSome = true) := by
  refine ⟨by rintro rfl; exact ⟨a.lt_blockEnd l, a.blockEnd_le l,
      fun k hlk hkr ↦ a.entries_eq_none_of_lt_blockEnd hlk hkr, fun hr ↦ a.isSome_blockEnd hr⟩,
    fun ⟨hlr, hrn, hnone, hsome⟩ ↦ le_antisymm ?_ ?_⟩
  · by_cases hr : r < n
    · exact a.blockEnd_le_of_isSome (Fin.mk_lt_mk.mpr hlr) (hsome hr)
    · exact (by omega : r = n) ▸ a.blockEnd_le l
  · by_contra hlt; have he : a.blockEnd l < n := lt_of_lt_of_le (Nat.lt_of_not_ge hlt) hrn
    have hs := a.isSome_blockEnd he
    simp [hnone ⟨a.blockEnd l, he⟩ (a.lt_blockEnd l) (Nat.lt_of_not_ge hlt)] at hs

/-- Number of empty positions in the block starting at `l`. -/
def blockCap (a : PartialArray n) (l : Fin n) : ℕ := a.blockEnd l - l.val

lemma blockCap_def (a : PartialArray n) (l : Fin n) : a.blockCap l = a.blockEnd l - l.val := rfl

/-- Left endpoint of the admissible interval for the block starting at `l`. -/
def blockLeftVal (a : PartialArray n) (l : Fin n) : ℝ :=
  if h : (a.leftFilled l).Nonempty then (a.entries ((a.leftFilled l).max' h)).getD 0 else 0

/-- Right endpoint of the admissible interval for the block starting at `l`. -/
def blockRightVal (a : PartialArray n) (l : Fin n) : ℝ :=
  if h : (a.rightFilled l).Nonempty then (a.entries ((a.rightFilled l).min' h)).getD 0 else 1

/-- Length of the admissible interval for the block starting at `l`. -/
def blockLen (a : PartialArray n) (l : Fin n) : ℝ := a.blockRightVal l - a.blockLeftVal l

lemma blockLen_def (a : PartialArray n) (l : Fin n) :
    a.blockLen l = a.blockRightVal l - a.blockLeftVal l := rfl

lemma blockLeftVal_mem_Icc (a : PartialArray n) (l : Fin n) :
    a.blockLeftVal l ∈ Icc (0 : ℝ) 1 := by
  rw [blockLeftVal]; split_ifs with h
  · obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp
      (Finset.mem_filter.mp ((a.leftFilled l).max'_mem h)).2.2
    have hy' : a.entries ((a.leftFilled l).max' h) = some y := hy
    rw [hy']; exact a.mem_Icc _ y hy'
  · exact ⟨le_rfl, zero_le_one⟩

lemma blockRightVal_mem_Icc (a : PartialArray n) (l : Fin n) :
    a.blockRightVal l ∈ Icc (0 : ℝ) 1 := by
  rw [blockRightVal]; split_ifs with h
  · obtain ⟨z, hz⟩ := Option.isSome_iff_exists.mp
      (Finset.mem_filter.mp ((a.rightFilled l).min'_mem h)).2.2
    have hz' : a.entries ((a.rightFilled l).min' h) = some z := hz
    rw [hz']; exact a.mem_Icc _ z hz'
  · exact ⟨zero_le_one, le_rfl⟩

lemma blockLeftVal_le_blockRightVal (a : PartialArray n) (l : Fin n) :
    a.blockLeftVal l ≤ a.blockRightVal l := by
  by_cases hl : (a.leftFilled l).Nonempty
  · by_cases hr : (a.rightFilled l).Nonempty
    · have hml := (Finset.mem_filter.mp ((a.leftFilled l).max'_mem hl)).2
      have hmr := (Finset.mem_filter.mp ((a.rightFilled l).min'_mem hr)).2
      obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp hml.2
      obtain ⟨z, hz⟩ := Option.isSome_iff_exists.mp hmr.2
      have hy' : a.entries ((a.leftFilled l).max' hl) = some y := hy
      have hz' : a.entries ((a.rightFilled l).min' hr) = some z := hz
      rw [show a.blockLeftVal l = y from by rw [blockLeftVal]; split_ifs; rw [hy']; rfl,
        show a.blockRightVal l = z from by rw [blockRightVal]; split_ifs; rw [hz']; rfl]
      exact a.monotone (hml.1.trans hmr.1) y z hy' hz'
    · rw [show a.blockRightVal l = 1 from by rw [blockRightVal]; split_ifs; rfl]
      exact (a.blockLeftVal_mem_Icc l).2
  · rw [show a.blockLeftVal l = 0 from by rw [blockLeftVal]; split_ifs; rfl]
    exact (a.blockRightVal_mem_Icc l).1

lemma blockLen_nonneg (a : PartialArray n) (l : Fin n) : 0 ≤ a.blockLen l :=
  sub_nonneg.mpr (a.blockLeftVal_le_blockRightVal l)

lemma blockLeftVal_of_zero {a : PartialArray n} {l : Fin n} (hl : l.val = 0) :
    a.blockLeftVal l = 0 := by
  have hne : ¬ (a.leftFilled l).Nonempty := fun ⟨i, hi⟩ ↦ by
    have : i < l := (Finset.mem_filter.mp hi).2.1; have : i.val < l.val := this; omega
  rw [blockLeftVal]; split_ifs; rfl

lemma blockLeftVal_of_pred_isSome {a : PartialArray n} {l : Fin n} (hl : 0 < l.val)
    (hp : (a.entries ⟨l.val - 1, by omega⟩).isSome = true) :
    a.blockLeftVal l = (a.entries ⟨l.val - 1, by omega⟩).getD 0 := by
  let p : Fin n := ⟨l.val - 1, by omega⟩
  have hp_mem : p ∈ a.leftFilled l :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.mk_lt_mk.mpr (by omega), hp⟩
  have hne : (a.leftFilled l).Nonempty := ⟨p, hp_mem⟩
  have hmax : (a.leftFilled l).max' hne = p := le_antisymm (Fin.mk_le_mk.mpr
    (Nat.le_pred_of_lt (Finset.mem_filter.mp ((a.leftFilled l).max'_mem hne)).2.1))
    (Finset.le_max' _ _ hp_mem)
  rw [blockLeftVal]; split_ifs; rw [hmax]

lemma blockRightVal_of_blockEnd_eq_n {a : PartialArray n} {l : Fin n}
    (hr : a.blockEnd l = n) : a.blockRightVal l = 1 := by
  have hne : ¬ (a.rightFilled l).Nonempty := fun h ↦ by
    have hlt : a.blockEnd l < n := by
      rw [blockEnd]; split_ifs; exact ((a.rightFilled l).min' h).isLt
    omega
  rw [blockRightVal]; split_ifs; rfl

lemma blockRightVal_of_blockEnd_lt_n {a : PartialArray n} {l : Fin n}
    (hr : a.blockEnd l < n) :
    a.blockRightVal l = (a.entries ⟨a.blockEnd l, hr⟩).getD 0 := by
  have hne : (a.rightFilled l).Nonempty := by
    by_contra h; have hr' := hr; rw [blockEnd] at hr'; split_ifs at hr'; exact lt_irrefl n hr'
  have hmin : (a.rightFilled l).min' hne = ⟨a.blockEnd l, hr⟩ := by
    ext; dsimp; rw [blockEnd]; split_ifs; rfl
  rw [blockRightVal]; split_ifs; rw [hmin]

/-- Parameterized potential contribution of a block starting at `l`. -/
def blockPotential (param : ℝ) (a : PartialArray n) (l : Fin n) : ℝ :=
  max ((a.blockCap l : ℝ) + 1 - param * a.blockLen l) 0

lemma blockPotential_def (param : ℝ) (a : PartialArray n) (l : Fin n) :
    a.blockPotential param l = max ((a.blockCap l : ℝ) + 1 - param * a.blockLen l) 0 := rfl

lemma blockPotential_nonneg (param : ℝ) (a : PartialArray n) (l : Fin n) :
    0 ≤ a.blockPotential param l := le_max_right _ _

/-- Total potential $Q(a) = \sum_{B} q_a(B)$ of a partial array state. -/
def potential (param : ℝ) (a : PartialArray n) : ℝ :=
  ∑ l ∈ a.blockStarts, a.blockPotential param l

lemma potential_def (param : ℝ) (a : PartialArray n) :
    a.potential param = ∑ l ∈ a.blockStarts, a.blockPotential param l := rfl

lemma blockEnd_lt_of_blockStart_lt {a : PartialArray n} {l₁ l₂ : Fin n}
    (hl₁ : l₁ ∈ a.blockStarts) (hl₂ : l₂ ∈ a.blockStarts) (hlt : l₁ < l₂) :
    a.blockEnd l₁ < l₂.val := by
  have h0 : 0 < l₂.val := lt_of_le_of_lt (Nat.zero_le _) hlt
  let p : Fin n := ⟨l₂.val - 1, by omega⟩
  have hp_some : (a.entries p).isSome = true := (mem_blockStarts_iff.mp hl₂).2 h0
  have hp_ne : p ≠ l₁ := fun heq ↦ by
    have h1 := (mem_blockStarts_iff.mp hl₁).1; rw [heq, h1] at hp_some; simp at hp_some
  have hle : a.blockEnd l₁ ≤ p.val := a.blockEnd_le_of_isSome
    (lt_of_le_of_ne (Fin.mk_le_mk.mpr (Nat.le_pred_of_lt hlt)) hp_ne.symm) hp_some
  change a.blockEnd l₁ ≤ l₂.val - 1 at hle; omega

lemma sum_blockCap_add_one_le (a : PartialArray n) :
    ∑ l ∈ a.blockStarts, (a.blockCap l + 1) ≤ n + 1 := by
  have hdisj : Set.PairwiseDisjoint (a.blockStarts : Set (Fin n))
      (fun l ↦ Finset.Icc l.val (a.blockEnd l)) := fun l₁ hl₁ l₂ hl₂ hne ↦ by
    change Disjoint (Finset.Icc l₁.val (a.blockEnd l₁)) (Finset.Icc l₂.val (a.blockEnd l₂))
    rw [Finset.disjoint_left]; intro x hx₁ hx₂; rw [Finset.mem_Icc] at hx₁ hx₂
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have := a.blockEnd_lt_of_blockStart_lt hl₁ hl₂ hlt; omega
    · have := a.blockEnd_lt_of_blockStart_lt hl₂ hl₁ hgt; omega
  calc ∑ l ∈ a.blockStarts, (a.blockCap l + 1)
      = ∑ l ∈ a.blockStarts, (Finset.Icc l.val (a.blockEnd l)).card := Finset.sum_congr rfl
        fun l _ ↦ by have := a.lt_blockEnd l; rw [blockCap_def, Nat.card_Icc]; omega
    _ = (a.blockStarts.biUnion fun l ↦ Finset.Icc l.val (a.blockEnd l)).card :=
        (Finset.card_biUnion hdisj).symm
    _ ≤ (Finset.Icc 0 n).card := Finset.card_le_card fun x hx ↦ by
        rcases Finset.mem_biUnion.mp hx with ⟨l, _, hxl⟩
        rw [Finset.mem_Icc] at hxl ⊢; exact ⟨Nat.zero_le _, hxl.2.trans (a.blockEnd_le l)⟩
    _ = n + 1 := by simp

lemma potential_nonneg (param : ℝ) (a : PartialArray n) : 0 ≤ a.potential param :=
  Finset.sum_nonneg fun l _ ↦ a.blockPotential_nonneg param l

lemma potential_le_add_one {param : ℝ} (hparam : 0 ≤ param) (a : PartialArray n) :
    a.potential param ≤ (n : ℝ) + 1 := by
  have hle : ∑ l ∈ a.blockStarts, a.blockPotential param l ≤
      ∑ l ∈ a.blockStarts, ((a.blockCap l : ℝ) + 1) := Finset.sum_le_sum fun l _ ↦
    max_le (by linarith [mul_nonneg hparam (a.blockLen_nonneg l)]) (by positivity)
  have hnat : ((∑ l ∈ a.blockStarts, (a.blockCap l + 1) : ℕ) : ℝ) ≤ ((n + 1 : ℕ) : ℝ) :=
    Nat.cast_le.mpr a.sum_blockCap_add_one_le
  push_cast at hnat; rw [potential_def]; exact hle.trans hnat

lemma potential_empty {param : ℝ} (hn : 0 < n) (_hparam0 : 0 < param)
    (hparam1 : param < (n : ℝ) + 1) :
    (PartialArray.empty n).potential param = (n : ℝ) + 1 - param := by
  let l0 : Fin n := ⟨0, hn⟩
  have hstarts : (PartialArray.empty n).blockStarts = {l0} := by
    ext l; rw [mem_blockStarts, Finset.mem_singleton]
    refine ⟨?_, fun h ↦ h ▸ ⟨empty_entries n _, Or.inl rfl⟩⟩
    rintro ⟨_, h0 | ⟨_, hsome⟩⟩
    · exact Fin.ext h0
    · simp at hsome
  have hbe : (PartialArray.empty n).blockEnd l0 = n := by
    rw [blockEnd_eq_iff]; exact ⟨hn, le_rfl, fun _ _ _ ↦ empty_entries n _, fun hr ↦ by simp at hr⟩
  have hlen : (PartialArray.empty n).blockLen l0 = 1 := by
    rw [blockLen_def, (PartialArray.empty n).blockLeftVal_of_zero rfl,
      (PartialArray.empty n).blockRightVal_of_blockEnd_eq_n hbe, sub_zero]
  rw [potential_def, hstarts, Finset.sum_singleton, blockPotential_def,
    show (PartialArray.empty n).blockCap l0 = n by rw [blockCap_def, hbe]; rfl,
    hlen, mul_one, max_eq_left (by linarith)]

lemma potential_eq_zero_of_isComplete (param : ℝ) {a : PartialArray n} (ha : a.isComplete) :
    a.potential param = 0 := by
  have he : a.blockStarts = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun l hl ↦
    (isComplete_iff_forall_ne_none a).mp ha l (mem_blockStarts.mp hl).1
  rw [potential_def, he, Finset.sum_empty]

/-! #### Measurability of the Potential -/

private lemma measurable_entries_isSome (i : Fin n) :
    Measurable (fun a : PartialArray n ↦ (a.entries i).isSome) :=
  measurable_fst.comp ((measurable_pi_apply i).comp measurable_toBoolReal)

private lemma measurable_entries_getD (i : Fin n) :
    Measurable (fun a : PartialArray n ↦ (a.entries i).getD 0) :=
  measurable_snd.comp ((measurable_pi_apply i).comp measurable_toBoolReal)

private lemma measurableSet_order_cond (i : Fin n) (hlt : Prop) (hmid : Fin n → Prop) :
    MeasurableSet {a : PartialArray n | hlt ∧ (a.entries i).isSome = true ∧
      ∀ k : Fin n, hmid k → (a.entries k).isSome = false} := by
  classical
  rw [show {a : PartialArray n | hlt ∧ (a.entries i).isSome = true ∧
      ∀ k : Fin n, hmid k → (a.entries k).isSome = false} = (if hlt then Set.univ else ∅) ∩
        ((fun a : PartialArray n ↦ (a.entries i).isSome) ⁻¹' {true}) ∩ ⋂ k : Fin n, ⋂ (_ : hmid k),
          ((fun a : PartialArray n ↦ (a.entries k).isSome) ⁻¹' {false}) by
    ext a; simp only [mem_ofPred_eq, mem_inter_iff, mem_preimage, mem_singleton_iff, mem_iInter]
    exact ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨⟨by simp [h1], h2⟩, h3⟩,
      fun ⟨⟨h1, h2⟩, h3⟩ ↦ ⟨by by_contra hnot; simp [hnot] at h1, h2, h3⟩⟩]
  exact ((by split_ifs <;> simp : MeasurableSet (if hlt then (Set.univ : Set _) else ∅)).inter
    ((measurable_entries_isSome i) (measurableSet_singleton true))).inter
    (MeasurableSet.iInter fun k ↦ MeasurableSet.iInter fun _ ↦
      (measurable_entries_isSome k) (measurableSet_singleton false))

private lemma measurable_extremal_sel (P : PartialArray n → Fin n → Prop)
    (hPm : ∀ j, MeasurableSet {a | P a j}) (hPu : ∀ a j₁ j₂, P a j₁ → P a j₂ → j₁ = j₂)
    (f : PartialArray n → ℝ) (g : PartialArray n → Fin n → ℝ)
    (hg : ∀ j, Measurable (fun a ↦ g a j)) (d : ℝ)
    (hpos : ∀ a, (∃ j, P a j) → ∃ j, P a j ∧ f a = g a j) (hneg : ∀ a, ¬ (∃ j, P a j) → f a = d) :
    Measurable f := by
  classical
  have hex : MeasurableSet {a : PartialArray n | ∃ j, P a j} := by
    rw [show {a : PartialArray n | ∃ j, P a j} = ⋃ j, {a | P a j} by ext; simp]
    exact MeasurableSet.iUnion hPm
  rw [show f = fun a ↦ if ∃ j, P a j then ∑ j : Fin n, if P a j then g a j else 0 else d from
    funext fun a ↦ by
      split_ifs with h
      · obtain ⟨j₀, hj₀, hfa⟩ := hpos a h; rw [hfa]; symm; rw [Finset.sum_eq_single j₀]
        · rw [ite_eq_left hj₀]
        · intro j _ hne; exact ite_eq_right fun hj ↦ hne (hPu a j j₀ hj hj₀)
        · intro hmem; exact (hmem (Finset.mem_univ _)).elim
      · exact hneg a h]
  exact Measurable.ite hex (Finset.measurable_sum _ fun j _ ↦
    Measurable.ite (hPm j) (hg j) measurable_const) measurable_const

private lemma measurable_rightFilled_min (l : Fin n) (g : PartialArray n → Fin n → ℝ)
    (hg : ∀ j, Measurable (fun a ↦ g a j)) (d : ℝ) :
    Measurable (fun a : PartialArray n ↦
      if h : (a.rightFilled l).Nonempty then g a ((a.rightFilled l).min' h) else d) := by
  let P : PartialArray n → Fin n → Prop := fun a j ↦
    l < j ∧ (a.entries j).isSome = true ∧ ∀ k, l < k ∧ k < j → (a.entries k).isSome = false
  refine measurable_extremal_sel P
    (fun j ↦ measurableSet_order_cond j (l < j) (fun k ↦ l < k ∧ k < j))
    (fun a j₁ j₂ ⟨h1, hs1, hm1⟩ ⟨h2, hs2, hm2⟩ ↦ by
      rcases lt_trichotomy j₁ j₂ with h | rfl | h
      · exact absurd hs1 (by simp [hm2 j₁ ⟨h1, h⟩])
      · rfl
      · exact absurd hs2 (by simp [hm1 j₂ ⟨h2, h⟩])) _ g hg d
    (fun a ⟨j, hj⟩ ↦ by
      have hne : (a.rightFilled l).Nonempty :=
        ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj.1, hj.2.1⟩⟩
      have hm := (Finset.mem_filter.mp ((a.rightFilled l).min'_mem hne)).2
      refine ⟨_, ⟨hm.1, hm.2, fun k ⟨hlk, hkj⟩ ↦ ?_⟩, dite_eq_left hne⟩
      by_contra hn; exact absurd (Finset.min'_le _ _ (Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, hlk, Bool.eq_true_of_not_eq_false hn⟩)) (not_le_of_gt hkj))
    (fun a hno ↦ dite_eq_right fun hne ↦ by
      have hm := (Finset.mem_filter.mp ((a.rightFilled l).min'_mem hne)).2
      refine hno ⟨_, hm.1, hm.2, fun k ⟨hlk, hkm⟩ ↦ Bool.eq_false_of_not_eq_true fun hk ↦
        not_le_of_gt hkm (Finset.min'_le (a.rightFilled l) k
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlk, hk⟩))⟩)

private lemma measurable_blockLeftVal (l : Fin n) :
    Measurable (fun a : PartialArray n ↦ a.blockLeftVal l) := by
  let P : PartialArray n → Fin n → Prop := fun a i ↦
    i < l ∧ (a.entries i).isSome = true ∧ ∀ k, i < k ∧ k < l → (a.entries k).isSome = false
  refine measurable_extremal_sel P
    (fun i ↦ measurableSet_order_cond i (i < l) (fun k ↦ i < k ∧ k < l))
    (fun a i₁ i₂ ⟨h1, hs1, hm1⟩ ⟨h2, hs2, hm2⟩ ↦ by
      rcases lt_trichotomy i₁ i₂ with h | rfl | h
      · exact absurd hs2 (by simp [hm1 i₂ ⟨h, h2⟩])
      · rfl
      · exact absurd hs1 (by simp [hm2 i₁ ⟨h, h1⟩])) _
    (fun a i ↦ (a.entries i).getD 0) measurable_entries_getD 0
    (fun a ⟨i, hi⟩ ↦ by
      have hne : (a.leftFilled l).Nonempty :=
        ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi.1, hi.2.1⟩⟩
      have hm := (Finset.mem_filter.mp ((a.leftFilled l).max'_mem hne)).2
      refine ⟨_, ⟨hm.1, hm.2, fun k ⟨hik, hkl⟩ ↦ ?_⟩, by rw [blockLeftVal, dite_eq_left hne]⟩
      by_contra hn; exact absurd (Finset.le_max' _ _ (Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, hkl, Bool.eq_true_of_not_eq_false hn⟩)) (not_le_of_gt hik))
    (fun a hno ↦ by
      rw [blockLeftVal, dite_eq_right]; rintro ⟨i, hi⟩
      have hm := (Finset.mem_filter.mp ((a.leftFilled l).max'_mem ⟨i, hi⟩)).2
      refine hno ⟨_, hm.1, hm.2, fun k ⟨hik, hkl⟩ ↦ Bool.eq_false_of_not_eq_true fun hk ↦
        not_le_of_gt hik (Finset.le_max' _ _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hkl, hk⟩))⟩)

private lemma measurable_blockPotential (param : ℝ) (l : Fin n) :
    Measurable (fun a : PartialArray n ↦ a.blockPotential param l) := by
  have hm_right : Measurable (fun a : PartialArray n ↦ a.blockRightVal l) := by
    simpa only [blockRightVal] using
      measurable_rightFilled_min l (fun a j ↦ (a.entries j).getD 0) measurable_entries_getD 1
  have hm_end : Measurable (fun a : PartialArray n ↦ (a.blockEnd l : ℝ)) := by
    rw [show (fun a : PartialArray n ↦ (a.blockEnd l : ℝ)) = fun a ↦
        if h : (a.rightFilled l).Nonempty then (((a.rightFilled l).min' h).val : ℝ)
        else (n : ℝ) from funext fun a ↦ by rw [blockEnd]; split_ifs <;> rfl]
    exact measurable_rightFilled_min l (fun _ j ↦ (j.val : ℝ)) (fun _ ↦ measurable_const) n
  have hcap : Measurable (fun a : PartialArray n ↦ (a.blockCap l : ℝ)) := by
    rw [show (fun a : PartialArray n ↦ (a.blockCap l : ℝ)) =
        fun a ↦ (a.blockEnd l : ℝ) - (l.val : ℝ) from
      funext fun a ↦ by rw [blockCap_def, Nat.cast_sub (a.lt_blockEnd l).le]]
    exact hm_end.sub measurable_const
  exact ((hcap.add measurable_const).sub (measurable_const.mul
    (hm_right.sub (measurable_blockLeftVal l)))).max measurable_const

/-- The potential `PartialArray.potential param` is measurable on `PartialArray n`. -/
lemma measurable_potential (param : ℝ) : Measurable (potential param (n := n)) := by
  classical
  have hm_start : ∀ l : Fin n, MeasurableSet {a : PartialArray n | l ∈ a.blockStarts} := fun l ↦ by
    rw [show {a : PartialArray n | l ∈ a.blockStarts} =
        {a : PartialArray n | (a.entries l).isSome = false} ∩
          (if 0 < l.val then {a | (a.entries ⟨l.val - 1, by omega⟩).isSome = true} else Set.univ) by
      ext a; simp only [mem_ofPred_eq, mem_blockStarts_iff, mem_inter_iff,
        Option.isSome_eq_false_iff, Option.isNone_iff_eq_none]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, by split_ifs with h <;> [exact h2 h; trivial]⟩,
        fun ⟨h1, h2⟩ ↦ ⟨h1, fun h ↦ by simpa [h] using h2⟩⟩]
    refine ((measurable_entries_isSome l) (measurableSet_singleton false)).inter ?_
    split_ifs
    · exact (measurable_entries_isSome ⟨l.val - 1, by omega⟩) (measurableSet_singleton true)
    · exact MeasurableSet.univ
  rw [show (potential param (n := n)) = fun a ↦ ∑ l : Fin n,
      if l ∈ a.blockStarts then a.blockPotential param l else 0 from
    funext fun a ↦ by rw [potential_def, ← Finset.sum_filter]; congr 1; ext l; simp]
  exact Finset.measurable_sum _ fun l _ ↦
    Measurable.ite (hm_start l) (measurable_blockPotential param l) measurable_const

/-! ### One-Step Update Bounds -/

/-- Every empty cell `j` lies inside a unique maximal contiguous empty block starting at some
`l ∈ a.blockStarts`. -/
lemma exists_blockStart_of_entries_none {a : PartialArray n} {j : Fin n}
    (hj : a.entries j = none) : ∃ l ∈ a.blockStarts, l ≤ j ∧ j.val < a.blockEnd l := by
  let S : Finset (Fin n) := Finset.univ.filter fun l : Fin n ↦
    l ≤ j ∧ ∀ k : Fin n, l ≤ k → k ≤ j → a.entries k = none
  have hne : S.Nonempty := ⟨j, Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, le_rfl, fun k hjk hkj ↦ (le_antisymm hkj hjk) ▸ hj⟩⟩
  obtain ⟨l, hl_mem, hl_min⟩ : ∃ l ∈ S, ∀ m ∈ S, l ≤ m :=
    ⟨S.min' hne, S.min'_mem hne, fun m hm ↦ Finset.min'_le _ _ hm⟩
  obtain ⟨hlj, hlall⟩ := (Finset.mem_filter.mp hl_mem).2
  have hl_start : l ∈ a.blockStarts := by
    rw [mem_blockStarts_iff]; refine ⟨hlall l le_rfl hlj, fun h0 ↦ ?_⟩; by_contra hnot
    let p : Fin n := ⟨l.val - 1, by omega⟩
    have hp_none : a.entries p = none := Option.isNone_iff_eq_none.mp
      (Option.isSome_eq_false_iff.mp (Bool.eq_false_of_not_eq_true hnot))
    have hle_j : l.val ≤ j.val := hlj
    have hle : l.val ≤ p.val := hl_min p (Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, Fin.mk_le_mk.mpr (by omega), fun k hpk hkj ↦ by
        by_cases hkeq : k = p
        · exact hkeq ▸ hp_none
        · have hpk' : p < k := lt_of_le_of_ne hpk (Ne.symm hkeq)
          have hpk_val : p.val < k.val := hpk'
          exact hlall k (Fin.mk_le_mk.mpr (by
            have : l.val - 1 < k.val := hpk_val; omega)) hkj⟩)
    change l.val ≤ l.val - 1 at hle; omega
  refine ⟨l, hl_start, hlj, ?_⟩; by_contra hnot
  have hle : a.blockEnd l ≤ j.val := Nat.le_of_not_lt hnot
  have hs := a.isSome_blockEnd (lt_of_le_of_lt hle j.isLt)
  simp [hlall ⟨a.blockEnd l, lt_of_le_of_lt hle j.isLt⟩ (a.lt_blockEnd l).le
    (Fin.mk_le_mk.mpr hle)] at hs

/-- Any value `x ∈ [0, 1]` placed into cell `j` of the block starting at `l` lies in
`[a.blockLeftVal l, a.blockRightVal l]`. -/
lemma mem_Icc_block_of_update {a a' : PartialArray n} {x : ℝ} {j l : Fin n}
    (ha' : a'.entries = Function.update a.entries j (some x))
    (hx : x ∈ Icc (0 : ℝ) 1) (hlj : l ≤ j) (hjend : j.val < a.blockEnd l) :
    x ∈ Icc (a.blockLeftVal l) (a.blockRightVal l) := by
  constructor
  · by_cases hne : (a.leftFilled l).Nonempty
    · let i := (a.leftFilled l).max' hne
      have hi_mem := (Finset.mem_filter.mp ((a.leftFilled l).max'_mem hne)).2
      obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp hi_mem.2
      have hy' : a.entries i = some y := hy; have hij : i < j := lt_of_lt_of_le hi_mem.1 hlj
      rw [show a.blockLeftVal l = y from by
        rw [blockLeftVal]; split_ifs; change (a.entries i).getD 0 = y; rw [hy']; rfl]
      exact a'.monotone hij y x (by rw [ha', Function.update_of_ne hij.ne]; exact hy')
        (by rw [ha', Function.update_self])
    · rw [blockLeftVal]; split_ifs; exact hx.1
  · by_cases hne : (a.rightFilled l).Nonempty
    · let k := (a.rightFilled l).min' hne
      obtain ⟨z, hz⟩ := Option.isSome_iff_exists.mp
        (Finset.mem_filter.mp ((a.rightFilled l).min'_mem hne)).2.2
      have hz' : a.entries k = some z := hz
      have hjk : j < k := Fin.lt_def.mpr (hjend.trans_eq (by rw [blockEnd]; split_ifs; rfl))
      rw [show a.blockRightVal l = z from by
        rw [blockRightVal]; split_ifs; change (a.entries k).getD 0 = z; rw [hz']; rfl]
      exact a'.monotone hjk x z (by rw [ha', Function.update_self])
        (by rw [ha', Function.update_of_ne hjk.ne']; exact hz')
    · rw [blockRightVal]; split_ifs; exact hx.2

private lemma mem_blockStarts_update_of_ne {a a' : PartialArray n} {x : ℝ} {j m : Fin n}
    (ha' : a'.entries = Function.update a.entries j (some x))
    (hmj : m ≠ j) (hmj1 : m.val ≠ j.val + 1) : m ∈ a'.blockStarts ↔ m ∈ a.blockStarts := by
  rw [mem_blockStarts_iff, mem_blockStarts_iff]
  refine and_congr (by rw [ha', Function.update_of_ne hmj]) (forall_congr' fun _ ↦ ?_)
  have hne : (⟨m.val - 1, by omega⟩ : Fin n) ≠ j := fun h ↦ hmj1 (by
    have := congrArg Fin.val h; change m.val - 1 = j.val at this; omega)
  rw [ha', Function.update_of_ne hne]

private lemma leftFilled_update_of_le {a a' : PartialArray n} {x : ℝ} {j m : Fin n}
    (ha' : a'.entries = Function.update a.entries j (some x)) (hmj : m ≤ j) :
    a'.blockLeftVal m = a.blockLeftVal m := by
  have hlf : a'.leftFilled m = a.leftFilled m := by
    ext i; simp only [leftFilled, Finset.mem_filter, Finset.mem_univ, true_and]
    have hij : ∀ _ : i < m, i ≠ j := fun him ↦ (lt_of_lt_of_le him hmj).ne
    constructor <;> rintro ⟨him, his⟩ <;>
      exact ⟨him, by simpa [ha', Function.update_of_ne (hij him)] using his⟩
  rw [blockLeftVal, blockLeftVal]; simp only [hlf]; split_ifs with h
  · rw [ha', Function.update_of_ne
      (lt_of_lt_of_le (Finset.mem_filter.mp ((a.leftFilled m).max'_mem h)).2.1 hmj).ne]
  · rfl

private lemma blockLeftVal_succ_of_update {a a' : PartialArray n} {x : ℝ} {j m : Fin n}
    (ha' : a'.entries = Function.update a.entries j (some x)) (hm : m.val = j.val + 1) :
    a'.blockLeftVal m = x := by
  have heq : (⟨m.val - 1, by omega⟩ : Fin n) = j := Fin.ext (by change m.val - 1 = j.val; omega)
  have hs : (a'.entries ⟨m.val - 1, by omega⟩).isSome = true := by
    rw [heq, ha', Function.update_self]; rfl
  rw [a'.blockLeftVal_of_pred_isSome (by omega) hs, heq, ha', Function.update_self]; rfl

private lemma blockEnd_rightVal_of_update_lt {a a' : PartialArray n} {x : ℝ} {j l : Fin n}
    (ha' : a'.entries = Function.update a.entries j (some x))
    (hlj : l < j) (hjend : j.val < a.blockEnd l) :
    a'.blockEnd l = j.val ∧ a'.blockRightVal l = x := by
  have hend' : a'.blockEnd l = j.val := by
    rw [blockEnd_eq_iff]; refine ⟨hlj, j.isLt.le, fun k hlk hkj ↦ ?_, fun _ ↦ ?_⟩
    · rw [ha', Function.update_of_ne (Fin.ne_of_lt hkj)]
      exact a.entries_eq_none_of_lt_blockEnd hlk (lt_trans hkj hjend)
    · rw [show (⟨j.val, j.isLt⟩ : Fin n) = j from Fin.ext rfl, ha', Function.update_self]; rfl
  refine ⟨hend', ?_⟩
  rw [a'.blockRightVal_of_blockEnd_lt_n (by rw [hend']; exact j.isLt),
    show (⟨a'.blockEnd l, by rw [hend']; exact j.isLt⟩ : Fin n) = j from Fin.ext hend',
    ha', Function.update_self]; rfl

private lemma blockEnd_rightVal_of_update_gt {a a' : PartialArray n} {x : ℝ} {j l m : Fin n}
    (ha' : a'.entries = Function.update a.entries j (some x))
    (hjm : j < m) (hmend : m.val < a.blockEnd l) (hlm : l < m) :
    a'.blockEnd m = a.blockEnd l ∧ a'.blockRightVal m = a.blockRightVal l := by
  have hne : ∀ hr : a.blockEnd l < n, (⟨a.blockEnd l, hr⟩ : Fin n) ≠ j := fun hr h ↦ by
    have h1 := congrArg Fin.val h; change a.blockEnd l = j.val at h1
    have : j.val < m.val := hjm; omega
  have hend' : a'.blockEnd m = a.blockEnd l := by
    rw [blockEnd_eq_iff]; refine ⟨hmend, a.blockEnd_le l, fun k hmk hkend ↦ ?_, fun hr ↦ ?_⟩
    · rw [ha', Function.update_of_ne (lt_trans hjm hmk).ne']
      exact a.entries_eq_none_of_lt_blockEnd (lt_trans hlm hmk) hkend
    · rw [ha', Function.update_of_ne (hne hr)]; exact a.isSome_blockEnd hr
  refine ⟨hend', ?_⟩; by_cases hr : a.blockEnd l = n
  · rw [a'.blockRightVal_of_blockEnd_eq_n (hend'.trans hr), a.blockRightVal_of_blockEnd_eq_n hr]
  · have hrlt : a.blockEnd l < n := lt_of_le_of_ne (a.blockEnd_le l) hr
    rw [a'.blockRightVal_of_blockEnd_lt_n (by rw [hend']; exact hrlt),
      a.blockRightVal_of_blockEnd_lt_n hrlt]
    simp only [hend', ha', Function.update_of_ne (hne hrlt)]

private lemma blockPotential_update_of_ne {a a' : PartialArray n} {x : ℝ} {j l m : Fin n}
    (param : ℝ) (ha' : a'.entries = Function.update a.entries j (some x))
    (hl : l ∈ a.blockStarts) (hlj : l ≤ j) (hjend : j.val < a.blockEnd l)
    (hm : m ∈ a.blockStarts) (hml : m ≠ l) :
    a'.blockPotential param m = a.blockPotential param m := by
  have hm_start := mem_blockStarts_iff.mp hm
  rcases lt_or_gt_of_ne hml with hml_lt | hlm_lt
  · have hend_m := a.blockEnd_lt_of_blockStart_lt hm hl hml_lt
    have hm_lt_j : m < j := lt_of_lt_of_le hml_lt hlj; have hlj_val : l.val ≤ j.val := hlj
    have hm_end_lt_n : a.blockEnd m < n := lt_of_lt_of_le hend_m (le_trans hlj_val j.isLt.le)
    have hne : ∀ hr : a.blockEnd m < n, (⟨a.blockEnd m, hr⟩ : Fin n) ≠ j := fun hr h ↦ by
      have := congrArg Fin.val h; change a.blockEnd m = j.val at this; omega
    have hend' : a'.blockEnd m = a.blockEnd m := by
      rw [blockEnd_eq_iff]
      refine ⟨a.lt_blockEnd m, a.blockEnd_le m, fun k hmk hkm ↦ ?_, fun hr ↦ ?_⟩
      · rw [ha', Function.update_of_ne (fun h ↦ by subst h; omega)]
        exact a.entries_eq_none_of_lt_blockEnd hmk hkm
      · rw [ha', Function.update_of_ne (hne hr)]; exact a.isSome_blockEnd hr
    have hright' : a'.blockRightVal m = a.blockRightVal m := by
      rw [a'.blockRightVal_of_blockEnd_lt_n (by rw [hend']; exact hm_end_lt_n),
        a.blockRightVal_of_blockEnd_lt_n hm_end_lt_n]
      simp only [hend', ha', Function.update_of_ne (hne hm_end_lt_n)]
    simp only [blockPotential_def, blockCap_def, blockLen_def, hend',
      leftFilled_update_of_le ha' hm_lt_j.le, hright']
  · have hend_l := a.blockEnd_lt_of_blockStart_lt hl hm hlm_lt
    have hm0 : 0 < m.val := by omega
    have hjm : j < m := Fin.mk_lt_mk.mpr (by omega)
    have hrf : a'.rightFilled m = a.rightFilled m := by
      ext k; simp only [rightFilled, Finset.mem_filter, Finset.mem_univ, true_and]
      have hkj : ∀ _ : m < k, k ≠ j := fun hmk ↦ (lt_trans hjm hmk).ne'
      constructor <;> rintro ⟨hmk, hks⟩ <;>
        exact ⟨hmk, by simpa [ha', Function.update_of_ne (hkj hmk)] using hks⟩
    have hend' : a'.blockEnd m = a.blockEnd m := by rw [blockEnd, blockEnd]; simp only [hrf]
    have hleft' : a'.blockLeftVal m = a.blockLeftVal m := by
      have hp_ne : (⟨m.val - 1, by omega⟩ : Fin n) ≠ j := fun h ↦ by
        have := congrArg Fin.val h; change m.val - 1 = j.val at this; omega
      have hp_a' : (a'.entries ⟨m.val - 1, by omega⟩).isSome = true := by
        rw [ha', Function.update_of_ne hp_ne]; exact hm_start.2 hm0
      rw [a'.blockLeftVal_of_pred_isSome hm0 hp_a',
        a.blockLeftVal_of_pred_isSome hm0 (hm_start.2 hm0), ha', Function.update_of_ne hp_ne]
    have hright' : a'.blockRightVal m = a.blockRightVal m := by
      rw [blockRightVal, blockRightVal]; simp only [hrf]; split_ifs with h
      · rw [ha', Function.update_of_ne
          (lt_trans hjm (Finset.mem_filter.mp ((a.rightFilled m).min'_mem h)).2.1).ne']
      · rfl
    simp only [blockPotential_def, blockCap_def, blockLen_def, hend', hleft', hright']

private lemma sum_erase_update {a a' : PartialArray n} {x : ℝ} {j l : Fin n} (param : ℝ)
    (ha' : a'.entries = Function.update a.entries j (some x))
    (hl : l ∈ a.blockStarts) (hlj : l ≤ j) (hjend : j.val < a.blockEnd l) :
    ∑ m ∈ a.blockStarts.erase l, a'.blockPotential param m =
      ∑ m ∈ a.blockStarts.erase l, a.blockPotential param m :=
  Finset.sum_congr rfl fun _ hm ↦ blockPotential_update_of_ne param ha' hl hlj hjend
    (Finset.mem_erase.mp hm).2 (Finset.mem_erase.mp hm).1

private lemma notMem_blockStarts_of_in_block {a : PartialArray n} {l m : Fin n}
    (hl : l ∈ a.blockStarts) (hlm : l < m) (hmend : m.val ≤ a.blockEnd l) :
    m ∉ a.blockStarts := fun hm ↦ by
  have hlt_val : l.val < m.val := hlm
  have hs := (mem_blockStarts_iff.mp hm).2 (by omega)
  by_cases hpred : m.val = l.val + 1
  · rw [show (⟨m.val - 1, by omega⟩ : Fin n) = l from
      Fin.ext (by change m.val - 1 = l.val; omega), (mem_blockStarts_iff.mp hl).1] at hs
    simp at hs
  · have hlt_fin : l < (⟨m.val - 1, by omega⟩ : Fin n) :=
      Fin.lt_def.mpr (by change l.val < m.val - 1; omega)
    simp [a.entries_eq_none_of_lt_blockEnd hlt_fin
      (by change m.val - 1 < a.blockEnd l; omega)] at hs

private lemma blockStarts_update_of_lt_end {a a' : PartialArray n} {x : ℝ} {j l : Fin n}
    (ha' : a'.entries = Function.update a.entries j (some x))
    (hl : l ∈ a.blockStarts) (hlj : l ≤ j) (hj1 : j.val + 1 < a.blockEnd l)
    (hj1_lt_n : j.val + 1 < n) :
    let j1 : Fin n := ⟨j.val + 1, hj1_lt_n⟩
    j1 ∉ a.blockStarts ∧
      a'.blockStarts = insert j1 (if j = l then a.blockStarts.erase l else a.blockStarts) := by
  intro j1
  have hj1_not : j1 ∉ a.blockStarts := notMem_blockStarts_of_in_block hl
    (Fin.lt_def.mpr (by have : l.val ≤ j.val := hlj; change l.val < j.val + 1; omega)) hj1.le
  refine ⟨hj1_not, ?_⟩; ext m; by_cases hmj : m = j
  · subst hmj
    have hm_not' : m ∉ a'.blockStarts := fun h ↦ by
      have := (mem_blockStarts_iff.mp h).1; rw [ha', Function.update_self] at this; simp at this
    simp only [hm_not', false_iff, Finset.mem_insert]; rintro (h | h)
    · have := congrArg Fin.val h; change m.val = m.val + 1 at this; omega
    · split_ifs at h with hml
      · exact (Finset.mem_erase.mp h).1 hml
      · exact notMem_blockStarts_of_in_block hl (lt_of_le_of_ne hlj (Ne.symm hml)) (by omega) h
  · by_cases hmj1 : m = j1
    · subst hmj1
      have hj1_none : a'.entries j1 = none := by
        rw [ha', Function.update_of_ne hmj]; exact a.entries_eq_none_of_lt_blockEnd
          (Fin.mk_lt_mk.mpr (by have : l.val ≤ j.val := hlj; change l.val < j.val + 1; omega)) hj1
      have hj_some : (a'.entries ⟨j1.val - 1, by omega⟩).isSome = true := by
        rw [show (⟨j1.val - 1, by omega⟩ : Fin n) = j from Fin.ext rfl, ha', Function.update_self]
        rfl
      simp [mem_blockStarts_iff, hj1_none, hj_some]
    · rw [mem_blockStarts_update_of_ne ha' hmj (fun h ↦ hmj1 (Fin.ext h)), Finset.mem_insert,
        or_iff_right hmj1]
      split_ifs with hjl
      · rw [Finset.mem_erase, and_iff_right (hjl ▸ hmj)]
      · rfl

private lemma blockStarts_update_of_eq_end {a a' : PartialArray n} {x : ℝ} {j l : Fin n}
    (ha' : a'.entries = Function.update a.entries j (some x))
    (hl : l ∈ a.blockStarts) (hlj : l ≤ j) (hj1 : j.val + 1 = a.blockEnd l) :
    a'.blockStarts = if j = l then a.blockStarts.erase l else a.blockStarts := by
  ext m; by_cases hmj : m = j
  · subst hmj
    have hm_not' : m ∉ a'.blockStarts := fun h ↦ by
      have := (mem_blockStarts_iff.mp h).1; rw [ha', Function.update_self] at this; simp at this
    simp only [hm_not', false_iff]; split_ifs with hml
    · exact fun h ↦ (Finset.mem_erase.mp h).1 hml
    · exact notMem_blockStarts_of_in_block hl (lt_of_le_of_ne hlj (Ne.symm hml)) (by omega)
  · by_cases hmj1 : m.val = j.val + 1
    · have hend_lt : a.blockEnd l < n := by rw [← hj1, ← hmj1]; exact m.isLt
      have hmeq : m = ⟨a.blockEnd l, hend_lt⟩ := Fin.ext (hmj1.trans hj1)
      have hsome := a.isSome_blockEnd hend_lt
      have hnot_a : m ∉ a.blockStarts := fun h ↦ by
        have h1 := (mem_blockStarts_iff.mp h).1; rw [hmeq] at h1; rw [h1] at hsome; simp at hsome
      have hnot_a' : m ∉ a'.blockStarts := fun h ↦ by
        have h1 := (mem_blockStarts_iff.mp h).1
        rw [ha', Function.update_of_ne hmj, hmeq] at h1; rw [h1] at hsome; simp at hsome
      simp only [hnot_a', false_iff]; split_ifs
      · exact fun h ↦ hnot_a (Finset.mem_erase.mp h).2
      · exact hnot_a
    · rw [mem_blockStarts_update_of_ne ha' hmj hmj1]
      split_ifs with hjl
      · rw [Finset.mem_erase, and_iff_right (hjl ▸ hmj)]
      · rfl

lemma potential_le_of_interior_update {a a' : PartialArray n} {x : ℝ} {j l : Fin n}
    (param : ℝ) (ha' : a'.entries = Function.update a.entries j (some x))
    (hl : l ∈ a.blockStarts) (hlj : l.val < j.val) (hjend : j.val + 1 < a.blockEnd l) :
    a.potential param ≤ a'.potential param := by
  have hj1_lt_n : j.val + 1 < n := lt_of_lt_of_le hjend (a.blockEnd_le l)
  let j1 : Fin n := ⟨j.val + 1, hj1_lt_n⟩
  have hjne : j ≠ l := fun h ↦ by subst h; exact lt_irrefl _ hlj
  have hst := blockStarts_update_of_lt_end ha' hl (Fin.mk_le_mk.mpr hlj.le) hjend hj1_lt_n
  have hstarts : a'.blockStarts = insert j1 a.blockStarts := by simpa [hjne] using hst.2
  have hl_er := blockEnd_rightVal_of_update_lt ha' (Fin.lt_def.mpr hlj) (by omega)
  have hl_l := leftFilled_update_of_le ha' (Fin.le_def.mpr hlj.le)
  have hj1_er := blockEnd_rightVal_of_update_gt ha' (m := j1)
    (Fin.lt_def.mpr (by change j.val < j.val + 1; omega)) hjend
    (Fin.lt_def.mpr (by change l.val < j.val + 1; omega))
  have hj1_l := blockLeftVal_succ_of_update ha' (m := j1) rfl
  have hcap_real : (a'.blockCap l : ℝ) + 1 + ((a'.blockCap j1 : ℝ) + 1) =
      (a.blockCap l : ℝ) + 1 := by exact_mod_cast (by
    rw [blockCap_def, blockCap_def, blockCap_def, hl_er.1, hj1_er.1]
    change j.val - l.val + 1 + (a.blockEnd l - (j.val + 1) + 1) = a.blockEnd l - l.val + 1
    omega : a'.blockCap l + 1 + (a'.blockCap j1 + 1) = a.blockCap l + 1)
  have hmul : param * a'.blockLen l + param * a'.blockLen j1 = param * a.blockLen l := by
    rw [← mul_add, blockLen_def, blockLen_def, blockLen_def, hl_l, hl_er.2, hj1_l, hj1_er.2]; ring
  have hlocal : a.blockPotential param l ≤
      a'.blockPotential param l + a'.blockPotential param j1 := by
    rw [blockPotential_def, blockPotential_def, blockPotential_def]
    have h1 := le_max_left ((a'.blockCap l : ℝ) + 1 - param * a'.blockLen l) 0
    have h2 := le_max_left ((a'.blockCap j1 : ℝ) + 1 - param * a'.blockLen j1) 0
    exact max_le (by linarith) (by positivity)
  rw [potential_def, ← Finset.add_sum_erase _ _ hl, potential_def, hstarts, Finset.sum_insert hst.1,
    ← Finset.add_sum_erase _ _ hl,
    sum_erase_update param ha' hl (Fin.mk_le_mk.mpr hlj.le) (by omega)]
  linarith

private lemma edge_blockPotential_bound {c c' : ℕ} {len len' param δ : ℝ}
    (hc : (c' : ℝ) + 1 = c) (hparam : 0 ≤ param) (hδ : 0 ≤ δ) (hlen' : len' = len - δ) :
    let q := max ((c : ℝ) + 1 - param * len) 0
    let q' := max ((c' : ℝ) + 1 - param * len') 0
    q - q' ≤ 1 ∧ q - q' ≤ q ∧ (0 < param → q' < q → param * δ < 1) := by
  intro q q'
  have harg : (c' : ℝ) + 1 - param * len' = ((c : ℝ) + 1 - param * len) - 1 + param * δ := by
    rw [hc, hlen']; ring
  have hshift : 0 ≤ param * δ := mul_nonneg hparam hδ
  refine ⟨?_, ?_, ?_⟩
  · dsimp only [q, q']; rw [harg]
    exact sub_le_iff_le_add'.mpr (max_le
      (by linarith [le_max_left ((c : ℝ) + 1 - param * len - 1 + param * δ) 0]) (by positivity))
  · dsimp only [q, q']; linarith [le_max_right ((c' : ℝ) + 1 - param * len') 0]
  · intro _ hlt; by_contra hge
    have hge' : 1 ≤ param * δ := le_of_not_gt hge
    have : q ≤ q' := by dsimp only [q, q']; rw [harg]; exact max_le_max_right _ (by linarith)
    linarith

lemma potential_sub_le_of_edge_update {a a' : PartialArray n} {x : ℝ} {j l : Fin n}
    {param : ℝ} (hparam : 0 ≤ param)
    (_hj : a.entries j = none) (hx : x ∈ Icc (0 : ℝ) 1)
    (ha' : a'.entries = Function.update a.entries j (some x)) (hl : l ∈ a.blockStarts)
    (hedge : (j.val = l.val ∧ j.val + 1 < a.blockEnd l) ∨
      (l.val < j.val ∧ j.val + 1 = a.blockEnd l)) :
    a.potential param - a'.potential param ≤ 1 ∧
      a.potential param - a'.potential param ≤ a.blockPotential param l ∧
      (0 < param → a'.potential param < a.potential param →
        x ∈ Ico (a.blockLeftVal l) (a.blockLeftVal l + 1 / param) ∪
          Ioc (a.blockRightVal l - 1 / param) (a.blockRightVal l)) := by
  have hlj : l ≤ j := Fin.mk_le_mk.mpr (by rcases hedge with h | h <;> omega)
  have hjend : j.val < a.blockEnd l := by rcases hedge with h | h <;> omega
  have hx_mem := mem_Icc_block_of_update ha' hx hlj hjend
  rcases hedge with ⟨hjl, hj1end⟩ | ⟨hlj_lt, hj1end⟩
  · have hjeq : j = l := Fin.ext hjl; subst hjeq
    have hl1_lt_n : j.val + 1 < n := lt_of_lt_of_le hj1end (a.blockEnd_le j)
    let l1 : Fin n := ⟨j.val + 1, hl1_lt_n⟩
    have hst := blockStarts_update_of_lt_end ha' hl le_rfl hj1end hl1_lt_n
    have hl1_not : l1 ∉ a.blockStarts.erase j := fun h ↦ hst.1 (Finset.mem_erase.mp h).2
    have hstarts : a'.blockStarts = insert l1 (a.blockStarts.erase j) := by simpa using hst.2
    have hjl1 : j < l1 := Fin.lt_def.mpr (by change j.val < j.val + 1; omega)
    have hl1_er := blockEnd_rightVal_of_update_gt ha' hjl1 hj1end hjl1
    have hl1_l := blockLeftVal_succ_of_update ha' (m := l1) rfl
    have hdiff : a.potential param - a'.potential param =
        a.blockPotential param j - a'.blockPotential param l1 := by
      rw [potential_def, ← Finset.add_sum_erase _ _ hl, potential_def, hstarts,
        Finset.sum_insert hl1_not, sum_erase_update param ha' hl le_rfl hjend]; ring
    have hcap_eq : (a'.blockCap l1 : ℝ) + 1 = (a.blockCap j : ℝ) := by exact_mod_cast (by
      rw [blockCap_def, blockCap_def, hl1_er.1]
      change a.blockEnd j - (j.val + 1) + 1 = a.blockEnd j - j.val; omega :
      a'.blockCap l1 + 1 = a.blockCap j)
    have hb := edge_blockPotential_bound hcap_eq hparam (sub_nonneg.mpr hx_mem.1)
      (len := a.blockLen j) (len' := a'.blockLen l1)
      (by rw [blockLen_def, blockLen_def, hl1_l, hl1_er.2]; ring)
    rw [← PartialArray.blockPotential_def, ← PartialArray.blockPotential_def] at hb
    refine ⟨hdiff ▸ hb.1, hdiff ▸ hb.2.1, fun hpos hlt ↦ Or.inl ⟨hx_mem.1, ?_⟩⟩
    linarith [(lt_div_iff₀' hpos).mpr (hb.2.2 hpos (by rw [← sub_pos, hdiff] at hlt; linarith))]
  · have hjne : j ≠ l := Fin.ne_of_gt hlj_lt
    have hstarts : a'.blockStarts = a.blockStarts := by
      simpa [hjne] using blockStarts_update_of_eq_end ha' hl hlj hj1end
    have hl_er := blockEnd_rightVal_of_update_lt ha' hlj_lt hjend
    have hl_l := leftFilled_update_of_le ha' hlj
    have hdiff : a.potential param - a'.potential param =
        a.blockPotential param l - a'.blockPotential param l := by
      rw [potential_def, ← Finset.add_sum_erase _ _ hl, potential_def, hstarts,
        ← Finset.add_sum_erase _ _ hl, sum_erase_update param ha' hl hlj hjend]; ring
    have hcap_eq : (a'.blockCap l : ℝ) + 1 = (a.blockCap l : ℝ) := by
      exact_mod_cast (by rw [blockCap_def, blockCap_def, hl_er.1]; omega :
        a'.blockCap l + 1 = a.blockCap l)
    have hb := edge_blockPotential_bound hcap_eq hparam (sub_nonneg.mpr hx_mem.2)
      (len := a.blockLen l) (len' := a'.blockLen l)
      (by rw [blockLen_def, blockLen_def, hl_l, hl_er.2]; ring)
    rw [← PartialArray.blockPotential_def, ← PartialArray.blockPotential_def] at hb
    refine ⟨hdiff ▸ hb.1, hdiff ▸ hb.2.1, fun hpos hlt ↦ Or.inr ⟨?_, hx_mem.2⟩⟩
    linarith [(lt_div_iff₀' hpos).mpr (hb.2.2 hpos (by rw [← sub_pos, hdiff] at hlt; linarith))]

lemma potential_sub_eq_of_singleton_update {a a' : PartialArray n} {x : ℝ} {j l : Fin n}
    (param : ℝ) (ha' : a'.entries = Function.update a.entries j (some x))
    (hl : l ∈ a.blockStarts) (hjl : j.val = l.val) (hj1end : j.val + 1 = a.blockEnd l) :
    a.potential param - a'.potential param = a.blockPotential param l := by
  have hjeq : j = l := Fin.ext hjl; subst hjeq
  have hstarts : a'.blockStarts = a.blockStarts.erase j := by
    simpa using blockStarts_update_of_eq_end ha' hl le_rfl hj1end
  rw [potential_def, ← Finset.add_sum_erase _ _ hl, potential_def, hstarts,
    sum_erase_update param ha' hl le_rfl (by omega)]; ring

lemma potential_sub_le_two_of_isOneStepUpdate {a a' : PartialArray n} {x : ℝ}
    {param : ℝ} (hparam : 0 ≤ param) (hupd : IsOneStepUpdate a x a') :
    a.potential param - a'.potential param ≤ 2 := by
  rw [isOneStepUpdate_def] at hupd; rcases hupd with rfl | ⟨j, hj, hx, ha'⟩; · norm_num
  obtain ⟨l, hl, hlj, hjend⟩ := exists_blockStart_of_entries_none hj
  have hle : l.val ≤ j.val := hlj
  rcases hle.eq_or_lt with hjl | hlj_lt
  · by_cases hj1 : j.val + 1 = a.blockEnd l
    · rw [potential_sub_eq_of_singleton_update param ha' hl hjl.symm hj1, blockPotential_def,
        show a.blockCap l = 1 by rw [blockCap_def]; omega]
      refine max_le ?_ (by norm_num)
      have hmul : 0 ≤ param * a.blockLen l := mul_nonneg hparam (a.blockLen_nonneg l)
      norm_num; linarith
    · exact (potential_sub_le_of_edge_update hparam hj hx ha' hl
        (Or.inl ⟨hjl.symm, by omega⟩)).1.trans (by norm_num)
  · by_cases hj1 : j.val + 1 = a.blockEnd l
    · exact (potential_sub_le_of_edge_update hparam hj hx ha' hl
        (Or.inr ⟨hlj_lt, hj1⟩)).1.trans (by norm_num)
    · linarith [potential_le_of_interior_update param ha' hl hlj_lt (by omega)]

end PartialArray

end Papers.arxiv_2606_32015
