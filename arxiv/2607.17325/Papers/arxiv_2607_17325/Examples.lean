module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yingcui Zhao, Lidong Wang, "Shadowing
   property and transitivity of a set-valued map and its inverse limit", arXiv:2607.17325,
   https://arxiv.org/abs/2607.17325. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_17325.Defs
public import Mathlib.Topology.UnitInterval

import Mathlib.Topology.Semicontinuity.Hemicontinuity
import Papers.arxiv_2607_17325.InverseLimitMixing
import Papers.arxiv_2607_17325.MixingEquivalence
import Papers.arxiv_2607_17325.Shadowing

/-!
# Set-Valued Dynamical Systems on the Unit Interval: Examples

Concrete examples on the compact unit interval `[0, 1]` illustrating upper and lower
hemicontinuity, inverse set-valued maps, shadowing, topological mixing, and joint instantiations of
the main shadowing and mixing equivalences under standard Lean axioms.

## Main declarations

- `diam_unitInterval_eq_one`, `diam_unitInterval_le_one`: unit diameter of `[0, 1]`.
- `exUscMap`: an upper hemicontinuous surjective set-valued map on `[0, 1]` that fails lower
  hemicontinuity at `1` and fails openness yet possesses the shadowing property together with
  `invSetValued exUscMap` and both Mahavier shifts (`shadowing_exUscMap_suite`).
- `exDriftMap`: a continuous surjective set-valued map `x ↦ [0, x]` on `[0, 1]` whose orbits are
  non-increasing sequences and which fails shadowing together with `invSetValued exDriftMap` and
  both Mahavier shifts (`not_shadowing_exDriftMap_suite`).
- `exDoublingMap`, `exMahavierDoublingMap`: the set-valued doubling map on `[0, 1]` and its
  two-valued contracting inverse map `x ↦ {x / 2, (x + 1) / 2}`, jointly instantiating both
  `shadowing_tfae` (`shadowing_exDoublingMap_suite`) and `mixing_equivalence_tfae`
  (`mixing_exDoublingMap_suite`, `mixing_exMahavierDoublingMap_suite`).

## Source correspondence

Corresponds to `arxiv.tex` (`arXiv:2607.17325`, Section 3):
- `\label{ex:usc}` (`exUscMap`, its regularity, non-openness, inverse map, and
  `shadowing_exUscMap_suite`).
- `\label{ex:nodrift}` (`exDriftMap`, orbit characterizations, and
  `not_shadowing_exDriftMap_suite`).
- `\label{ex:doubling}` (`exDoublingMap`, `exMahavierDoublingMap`, `shadowing_exDoublingMap_suite`,
  and joint mixing/specification witnesses).
-/

@[expose] public section

namespace Papers.arxiv_2607_17325

open Filter PaperLib Set Topology

/-! ### Auxiliary endpoints and metric helpers on `[0, 1]` -/

section IntervalHelpers

private def unitZero : Set.Icc (0 : ℝ) 1 := ⟨0, le_rfl, zero_le_one⟩

private def unitOne : Set.Icc (0 : ℝ) 1 := ⟨1, zero_le_one, le_rfl⟩

private lemma dist_unit_eq (x y : Set.Icc (0 : ℝ) 1) : dist x y = |x.1 - y.1| :=
  Real.dist_eq x.1 y.1

private lemma dist_unitZero_eq (x : Set.Icc (0 : ℝ) 1) : dist x unitZero = x.1 := by
  rw [dist_unit_eq, unitZero, sub_zero, abs_of_nonneg x.2.1]

private lemma dist_unitOne_eq (x : Set.Icc (0 : ℝ) 1) : dist x unitOne = 1 - x.1 := by
  rw [dist_unit_eq, unitOne, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr x.2.2)]

private lemma mk_unit_mem {r : ℝ} (h0 : 0 ≤ r) (h1 : r ≤ 1) :
    (⟨r, h0, h1⟩ : Set.Icc (0 : ℝ) 1).1 = r := rfl

/-- The compact unit interval `[0, 1]` has diameter `1`. -/
theorem diam_unitInterval_eq_one : Metric.diam (Set.univ : Set (Set.Icc (0 : ℝ) 1)) = 1 := by
  refine le_antisymm ?_ ?_
  · refine Metric.diam_le_of_forall_dist_le zero_le_one fun x _ y _ ↦ ?_
    rw [dist_unit_eq, abs_le]
    constructor <;> linarith [x.2.1, x.2.2, y.2.1, y.2.2]
  · calc (1 : ℝ) = dist unitOne unitZero := by rw [dist_unitZero_eq, unitOne]
      _ ≤ Metric.diam (Set.univ : Set (Set.Icc (0 : ℝ) 1)) :=
        Metric.dist_le_diam_of_mem isCompact_univ.isBounded (mem_univ _) (mem_univ _)

/-- The compact unit interval `[0, 1]` has diameter at most `1`. -/
theorem diam_unitInterval_le_one : Metric.diam (Set.univ : Set (Set.Icc (0 : ℝ) 1)) ≤ 1 :=
  diam_unitInterval_eq_one.le

end IntervalHelpers

/-! ### Upper hemicontinuous non-lower-hemicontinuous map with shadowing -/

section ExampleUsc

/-- Set-valued map on `[0, 1]` sending `x < 1` to `{0}` and `1` to `[0, 1]`. -/
noncomputable def exUscMap (x : Set.Icc (0 : ℝ) 1) : Set (Set.Icc (0 : ℝ) 1) :=
  if x.1 < 1 then {⟨0, le_rfl, zero_le_one⟩} else Set.univ

lemma exUscMap_of_lt {x : Set.Icc (0 : ℝ) 1} (hx : x.1 < 1) :
    exUscMap x = {⟨0, le_rfl, zero_le_one⟩} :=
  ite_eq_left_iff.mpr fun hnot ↦ False.elim (hnot hx)

lemma exUscMap_of_eq_one {x : Set.Icc (0 : ℝ) 1} (hx : x.1 = 1) :
    exUscMap x = Set.univ :=
  ite_eq_right_iff.mpr fun hlt ↦ False.elim (by linarith)

/-- `exUscMap` takes nonempty closed values on `[0, 1]`. -/
theorem isNonemptyClosedValued_exUscMap : IsNonemptyClosedValued exUscMap := by
  intro x
  by_cases hx : x.1 < 1
  · rw [exUscMap_of_lt hx]
    exact ⟨⟨⟨0, le_rfl, zero_le_one⟩, mem_singleton _⟩, isClosed_singleton⟩
  · have hx1 : x.1 = 1 := le_antisymm x.2.2 (not_lt.mp hx)
    rw [exUscMap_of_eq_one hx1]
    exact ⟨⟨unitZero, mem_univ _⟩, isClosed_univ⟩

/-- The graph of `exUscMap` is closed in `[0, 1] × [0, 1]`. -/
theorem hasClosedGraph_exUscMap : HasClosedGraph exUscMap := by
  rw [hasClosedGraph_iff]
  have heq : {p : Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1 | p.2 ∈ exUscMap p.1} =
      {p | p.2.1 = 0} ∪ {p | p.1.1 = 1} := by
    ext ⟨x, y⟩
    simp only [mem_ofPred_eq, mem_union]
    by_cases hx : x.1 < 1
    · rw [exUscMap_of_lt hx, mem_singleton_iff]
      constructor
      · rintro rfl; exact Or.inl rfl
      · rintro (hy | hx1)
        · exact Subtype.ext hy
        · linarith
    · have hx1 : x.1 = 1 := le_antisymm x.2.2 (not_lt.mp hx)
      rw [exUscMap_of_eq_one hx1]
      simp [hx1]
  rw [heq]
  exact (isClosed_eq (continuous_subtype_val.comp continuous_snd) continuous_const).union
    (isClosed_eq (continuous_subtype_val.comp continuous_fst) continuous_const)

/-- `exUscMap` is upper hemicontinuous on `[0, 1]`. -/
theorem upperHemicontinuous_exUscMap : UpperHemicontinuous exUscMap :=
  upperHemicontinuous_of_hasClosedGraph hasClosedGraph_exUscMap

/-- `exUscMap` is surjective onto `[0, 1]`. -/
theorem surjective_exUscMap :
    ∀ y : Set.Icc (0 : ℝ) 1, ∃ x : Set.Icc (0 : ℝ) 1, y ∈ exUscMap x := by
  intro y
  refine ⟨⟨1, zero_le_one, le_rfl⟩, ?_⟩
  rw [exUscMap_of_eq_one rfl]
  exact mem_univ y

/-- `exUscMap` is not lower hemicontinuous at `1`. -/
theorem not_lowerHemicontinuousAt_exUscMap_one :
    ¬ LowerHemicontinuousAt exUscMap ⟨1, zero_le_one, le_rfl⟩ := by
  intro hlhc
  let U : Set (Set.Icc (0 : ℝ) 1) := {y | (1 / 2 : ℝ) < y.1}
  have hU : IsOpen U := isOpen_lt continuous_const continuous_subtype_val
  have hne : (exUscMap ⟨1, zero_le_one, le_rfl⟩ ∩ U).Nonempty := by
    refine ⟨⟨1, zero_le_one, le_rfl⟩, ?_, ?_⟩
    · rw [exUscMap_of_eq_one rfl]; exact mem_univ _
    · change (1 / 2 : ℝ) < 1; norm_num
  have hev := (lowerHemicontinuousAt_iff.mp hlhc) U hU hne
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.mp hev
  let t : ℝ := max 0 (1 - r / 2)
  have ht0 : 0 ≤ t := le_max_left 0 _
  have ht1 : t < 1 := max_lt zero_lt_one (by linarith)
  let x : Set.Icc (0 : ℝ) 1 := ⟨t, ht0, ht1.le⟩
  have hdist : dist x ⟨1, zero_le_one, le_rfl⟩ < r := by
    change dist x unitOne < r
    rw [dist_unitOne_eq]
    have hle : 1 - r / 2 ≤ t := le_max_right 0 _
    linarith
  obtain ⟨y, hyF, hyU⟩ := hball hdist
  rw [exUscMap_of_lt ht1, mem_singleton_iff] at hyF
  subst hyF
  change (1 / 2 : ℝ) < 0 at hyU
  linarith

private lemma exUscMap_step_lt {δ : ℝ} (hδ1 : δ ≤ 1) {x y : Set.Icc (0 : ℝ) 1}
    (hx : x.1 < 1) (hstep : Metric.infDist y (exUscMap x) < δ) :
    y.1 < δ ∧ y.1 < 1 := by
  rw [exUscMap_of_lt hx, Metric.infDist_singleton] at hstep
  change dist y unitZero < δ at hstep
  rw [dist_unitZero_eq] at hstep
  exact ⟨hstep, lt_of_lt_of_le hstep hδ1⟩

/-- `exUscMap` has the shadowing property on `[0, 1]`. -/
theorem setValuedHasShadowing_exUscMap : SetValuedHasShadowing exUscMap := by
  intro ε hε
  let δ : ℝ := min (ε / 2) (1 / 2)
  have hδ : 0 < δ := lt_min (half_pos hε) (by norm_num)
  have hδε : δ < ε := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hε)
  have hδ1 : δ ≤ 1 := le_trans (min_le_right _ _) (by norm_num)
  refine ⟨δ, hδ, fun x hx ↦ ?_⟩
  by_cases hex : ∃ n : ℕ, (x n).1 < 1
  · classical
    let l : ℕ := Nat.find hex
    have hl_lt : (x l).1 < 1 := Nat.find_spec hex
    have hlt_l : ∀ i < l, (x i).1 = 1 := fun i hi ↦
      le_antisymm (x i).2.2 (not_lt.mp (Nat.find_min hex hi))
    have hgt_l : ∀ m : ℕ, (x (l + m + 1)).1 < δ := by
      intro m
      induction m with
      | zero =>
        exact (exUscMap_step_lt hδ1 hl_lt (hx l)).1
      | succ m ih =>
        have hprev : (x (l + m + 1)).1 < 1 := lt_of_lt_of_le ih hδ1
        exact (exUscMap_step_lt hδ1 hprev (hx (l + m + 1))).1
    let z : ℕ → Set.Icc (0 : ℝ) 1 := fun i ↦
      if i < l then unitOne else if i = l then x l else unitZero
    refine ⟨z, fun i ↦ ?_, fun i ↦ ?_⟩
    · by_cases hil : i < l
      · have hzi : z i = unitOne := ite_eq_left_iff.mpr fun hnot ↦ False.elim (hnot hil)
        rw [hzi, exUscMap_of_eq_one rfl]
        exact mem_univ _
      · by_cases hieq : i = l
        · subst hieq
          have hzi : z l = x l := by simp [z]
          have hzi1 : z (l + 1) = unitZero := by simp [z]
          rw [hzi, hzi1, exUscMap_of_lt hl_lt]
          exact mem_singleton _
        · have hl_lt_i : l < i := lt_of_le_of_ne (not_lt.mp hil) (Ne.symm hieq)
          have hzi : z i = unitZero := by
            simp [z, not_lt.mpr hl_lt_i.le, hl_lt_i.ne']
          have hzi1 : z (i + 1) = unitZero := by
            have h1 : ¬ i + 1 < l := by omega
            have h2 : i + 1 ≠ l := by omega
            simp [z, h1, h2]
          rw [hzi, hzi1, exUscMap_of_lt zero_lt_one]
          exact mem_singleton _
    · by_cases hil : i < l
      · have hzi : z i = unitOne := ite_eq_left_iff.mpr fun hnot ↦ False.elim (hnot hil)
        rw [hzi, dist_comm, dist_unitOne_eq, hlt_l i hil, sub_self]
        exact hε
      · by_cases hieq : i = l
        · subst hieq
          have hzi : z l = x l := by simp [z]
          rw [hzi, dist_self]
          exact hε
        · have hl_lt_i : l < i := lt_of_le_of_ne (not_lt.mp hil) (Ne.symm hieq)
          have hzi : z i = unitZero := by
            simp [z, not_lt.mpr hl_lt_i.le, hl_lt_i.ne']
          obtain ⟨m, rfl⟩ : ∃ m : ℕ, i = l + m + 1 := ⟨i - l - 1, by omega⟩
          rw [hzi, dist_comm, dist_unitZero_eq]
          exact lt_trans (hgt_l m) hδε
  · push Not at hex
    have hx1 : ∀ i : ℕ, (x i).1 = 1 := fun i ↦ le_antisymm (x i).2.2 (hex i)
    refine ⟨x, fun i ↦ ?_, fun i ↦ ?_⟩
    · rw [exUscMap_of_eq_one (hx1 i)]
      exact mem_univ _
    · rw [dist_self]
      exact hε

/-- `exUscMap` is not lower hemicontinuous on `[0, 1]`. -/
theorem not_lowerHemicontinuous_exUscMap : ¬ LowerHemicontinuous exUscMap := fun h ↦
  not_lowerHemicontinuousAt_exUscMap_one (h.lowerHemicontinuousAt _)

/-- `exUscMap` is not an open set-valued map: the image of the nonempty open interval
`(1 / 2, 1)` is `{0}`, which is not open in `[0, 1]`. -/
theorem not_isOpen_image_exUscMap :
    ∃ U : Set (Set.Icc (0 : ℝ) 1),
      IsOpen U ∧ U.Nonempty ∧ ¬ IsOpen (⋃ x ∈ U, exUscMap x) := by
  let U : Set (Set.Icc (0 : ℝ) 1) := {x | (1 / 2 : ℝ) < x.1 ∧ x.1 < 1}
  have hU_open : IsOpen U :=
    (isOpen_lt continuous_const continuous_subtype_val).inter
      (isOpen_lt continuous_subtype_val continuous_const)
  have hU_ne : U.Nonempty := ⟨⟨3 / 4, by norm_num, by norm_num⟩, by norm_num, by norm_num⟩
  refine ⟨U, hU_open, hU_ne, fun himg_open ↦ ?_⟩
  have himg_eq : (⋃ x ∈ U, exUscMap x) = {unitZero} := by
    ext y
    simp only [mem_iUnion, exists_prop]
    constructor
    · rintro ⟨x, hxU, hy⟩
      rw [exUscMap_of_lt hxU.2, mem_singleton_iff] at hy
      exact hy
    · intro hy
      obtain ⟨x, hxU⟩ := hU_ne
      refine ⟨x, hxU, ?_⟩
      rw [exUscMap_of_lt hxU.2]
      exact hy
  rw [himg_eq] at himg_open
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp himg_open unitZero (mem_singleton unitZero)
  let t : Set.Icc (0 : ℝ) 1 :=
    ⟨min (r / 2) (1 / 2), le_min (half_pos hr).le (by norm_num),
      le_trans (min_le_right _ _) (by norm_num)⟩
  have ht_ball : t ∈ Metric.ball unitZero r := by
    rw [Metric.mem_ball, dist_unitZero_eq]
    exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hr)
  have ht_eq : t = unitZero := mem_singleton_iff.mp (hball ht_ball)
  have ht_pos : (0 : ℝ) < t.1 := lt_min (half_pos hr) (by norm_num)
  have ht_zero : t.1 = 0 := congrArg Subtype.val ht_eq
  linarith

lemma mem_invSetValued_exUscMap_iff {x y : Set.Icc (0 : ℝ) 1} :
    y ∈ invSetValued exUscMap x ↔ x.1 = 0 ∨ y.1 = 1 := by
  rw [mem_invSetValued_iff]
  by_cases hy : y.1 < 1
  · rw [exUscMap_of_lt hy, mem_singleton_iff]
    constructor
    · intro h
      left
      exact congrArg Subtype.val h
    · rintro (hx0 | hy1)
      · exact Subtype.ext hx0
      · linarith
  · have hy1 : y.1 = 1 := le_antisymm y.2.2 (not_lt.mp hy)
    rw [exUscMap_of_eq_one hy1]
    simp [hy1]

/-- `invSetValued exUscMap` takes nonempty closed values on `[0, 1]`. -/
theorem isNonemptyClosedValued_invSetValued_exUscMap :
    IsNonemptyClosedValued (invSetValued exUscMap) :=
  isNonemptyClosedValued_invSetValued hasClosedGraph_exUscMap surjective_exUscMap

/-- `invSetValued exUscMap` is upper hemicontinuous on `[0, 1]`. -/
theorem upperHemicontinuous_invSetValued_exUscMap :
    UpperHemicontinuous (invSetValued exUscMap) :=
  upperHemicontinuous_invSetValued hasClosedGraph_exUscMap

/-- `invSetValued exUscMap` is surjective onto `[0, 1]`. -/
theorem surjective_invSetValued_exUscMap :
    ∀ y : Set.Icc (0 : ℝ) 1, ∃ x : Set.Icc (0 : ℝ) 1, y ∈ invSetValued exUscMap x :=
  fun y ↦ (isNonemptyClosedValued_exUscMap y).1

end ExampleUsc

/-! ### Lower-interval map `x ↦ [0, x]` failing shadowing -/

section ExampleDrift

/-- Set-valued map on `[0, 1]` sending each `x` to `[0, x]`. -/
def exDriftMap (x : Set.Icc (0 : ℝ) 1) : Set (Set.Icc (0 : ℝ) 1) :=
  {y : Set.Icc (0 : ℝ) 1 | y.1 ≤ x.1}

@[simp]
lemma mem_exDriftMap_iff {x y : Set.Icc (0 : ℝ) 1} :
    y ∈ exDriftMap x ↔ y.1 ≤ x.1 := Iff.rfl

/-- `exDriftMap` takes nonempty closed values on `[0, 1]`. -/
theorem isNonemptyClosedValued_exDriftMap : IsNonemptyClosedValued exDriftMap := fun x ↦
  ⟨⟨x, mem_exDriftMap_iff.mpr le_rfl⟩, isClosed_le continuous_subtype_val continuous_const⟩

/-- The graph of `exDriftMap` is closed in `[0, 1] × [0, 1]`. -/
theorem hasClosedGraph_exDriftMap : HasClosedGraph exDriftMap := by
  rw [hasClosedGraph_iff]
  exact isClosed_le (continuous_subtype_val.comp continuous_snd)
    (continuous_subtype_val.comp continuous_fst)

/-- `exDriftMap` is upper hemicontinuous on `[0, 1]`. -/
theorem upperHemicontinuous_exDriftMap : UpperHemicontinuous exDriftMap :=
  upperHemicontinuous_of_hasClosedGraph hasClosedGraph_exDriftMap

/-- `exDriftMap` is surjective onto `[0, 1]`. -/
theorem surjective_exDriftMap :
    ∀ y : Set.Icc (0 : ℝ) 1, ∃ x : Set.Icc (0 : ℝ) 1, y ∈ exDriftMap x :=
  fun y ↦ ⟨y, mem_exDriftMap_iff.mpr le_rfl⟩

private lemma exDriftMap_orbit_antitone {z : ℕ → Set.Icc (0 : ℝ) 1}
    (hz : IsSetValuedOrbit exDriftMap z) (i : ℕ) : (z i).1 ≤ (z 0).1 := by
  induction i with
  | zero => exact le_rfl
  | succ i ih => exact le_trans (hz i) ih

/-- `exDriftMap` fails the shadowing property on `[0, 1]`. -/
theorem not_setValuedHasShadowing_exDriftMap : ¬ SetValuedHasShadowing exDriftMap := by
  intro hshad
  obtain ⟨δ, hδ, hprop⟩ := hshad (1 / 4) (by norm_num)
  let s : ℝ := min (δ / 2) (1 / 2)
  have hs : 0 < s := lt_min (half_pos hδ) (by norm_num)
  have hsδ : s < δ := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ)
  let x : ℕ → Set.Icc (0 : ℝ) 1 := fun i ↦
    ⟨min ((i : ℝ) * s) 1, le_min (mul_nonneg (Nat.cast_nonneg i) hs.le) zero_le_one,
      min_le_right _ _⟩
  have hx_po : IsSetValuedDeltaPseudoOrbit exDriftMap δ x := by
    intro i
    refine lt_of_le_of_lt
      (Metric.infDist_le_dist_of_mem (mem_exDriftMap_iff.mpr (le_rfl : (x i).1 ≤ (x i).1))) ?_
    rw [dist_unit_eq]
    have hmono : (x i).1 ≤ (x (i + 1)).1 := by
      dsimp only [x]
      refine min_le_min ?_ le_rfl
      have hi : (i : ℝ) ≤ ((i + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ i
      exact mul_le_mul_of_nonneg_right hi hs.le
    rw [abs_of_nonneg (sub_nonneg.mpr hmono)]
    have hstep : (x (i + 1)).1 - (x i).1 ≤ s := by
      dsimp only [x]
      by_cases h1 : (i : ℝ) * s ≤ 1
      · rw [min_eq_left h1]
        have h2 : min (((i + 1 : ℕ) : ℝ) * s) 1 ≤ ((i + 1 : ℕ) : ℝ) * s := min_le_left _ _
        push_cast at h2 ⊢
        linarith
      · push Not at h1
        have h2 : 1 ≤ ((i + 1 : ℕ) : ℝ) * s := by
          push_cast
          linarith
        rw [min_eq_right h1.le, min_eq_right h2]
        linarith
    exact lt_of_le_of_lt hstep hsδ
  obtain ⟨z, hz_orb, hz_shad⟩ := hprop x hx_po
  have hz0 : (z 0).1 < 1 / 4 := by
    have h0 := hz_shad 0
    have hx0 : x 0 = unitZero := by
      ext; simp [x, unitZero]
    rw [hx0, dist_unitZero_eq] at h0
    exact h0
  obtain ⟨N, hN⟩ := exists_nat_ge (1 / s)
  have hNs : 1 ≤ (N : ℝ) * s := (div_le_iff₀ hs).mp hN
  have hxN : x N = unitOne := by
    ext
    simp [x, unitOne, min_eq_right hNs]
  have hN_bound := hz_shad N
  rw [hxN, dist_unitOne_eq] at hN_bound
  have hzN : (z N).1 < 1 / 4 := lt_of_le_of_lt (exDriftMap_orbit_antitone hz_orb N) hz0
  linarith

/-- `exDriftMap` is lower hemicontinuous on `[0, 1]`. -/
theorem lowerHemicontinuous_exDriftMap : LowerHemicontinuous exDriftMap := by
  intro x
  rintro U ⟨hU, y, hy_le, hyU⟩
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hU y hyU
  rw [Metric.eventually_nhds_iff]
  refine ⟨r, hr, fun {t} ht ↦ ⟨hU, ?_⟩⟩
  by_cases hyt : y.1 ≤ t.1
  · exact ⟨y, mem_exDriftMap_iff.mpr hyt, hyU⟩
  · have hty : t.1 < y.1 := not_le.mp hyt
    have hyx : y.1 ≤ x.1 := mem_exDriftMap_iff.mp hy_le
    have htx : dist t x < r := ht
    rw [dist_unit_eq, abs_lt] at htx
    have hdist_ty : dist t y < r := by
      rw [dist_unit_eq, abs_of_neg (sub_neg.mpr hty), neg_sub]
      linarith
    exact ⟨t, mem_exDriftMap_iff.mpr le_rfl, hball (Metric.mem_ball.mpr hdist_ty)⟩

lemma mem_invSetValued_exDriftMap_iff {x y : Set.Icc (0 : ℝ) 1} :
    y ∈ invSetValued exDriftMap x ↔ x.1 ≤ y.1 := Iff.rfl

/-- Orbits of `exDriftMap` are precisely the non-increasing sequences in `[0, 1]`. -/
theorem isSetValuedOrbit_exDriftMap_iff {z : ℕ → Set.Icc (0 : ℝ) 1} :
    IsSetValuedOrbit exDriftMap z ↔ ∀ i : ℕ, (z (i + 1)).1 ≤ (z i).1 := Iff.rfl

/-- Orbits of `invSetValued exDriftMap` are precisely the non-decreasing sequences in `[0, 1]`. -/
theorem isSetValuedOrbit_invSetValued_exDriftMap_iff {z : ℕ → Set.Icc (0 : ℝ) 1} :
    IsSetValuedOrbit (invSetValued exDriftMap) z ↔ ∀ i : ℕ, (z i).1 ≤ (z (i + 1)).1 := Iff.rfl

end ExampleDrift

/-! ### Set-valued doubling map and its two-valued contracting inverse -/

section ExampleDoubling

/-- Set-valued doubling map on `[0, 1]` with graph
`{(x, 2x) : x ≤ 1/2} ∪ {(x, 2x - 1) : 1/2 ≤ x}`. -/
def exDoublingMap (x : Set.Icc (0 : ℝ) 1) : Set (Set.Icc (0 : ℝ) 1) :=
  {y : Set.Icc (0 : ℝ) 1 | (x.1 ≤ 1 / 2 ∧ y.1 = 2 * x.1) ∨ (1 / 2 ≤ x.1 ∧ y.1 = 2 * x.1 - 1)}

/-- Inverse set-valued map `\underleftarrow{T}` of `exDoublingMap`, sending `x` to
`{x / 2, (x + 1) / 2}`. -/
def exMahavierDoublingMap : Set.Icc (0 : ℝ) 1 → Set (Set.Icc (0 : ℝ) 1) :=
  invSetValued exDoublingMap

@[simp]
lemma mem_exDoublingMap_iff {x y : Set.Icc (0 : ℝ) 1} :
    y ∈ exDoublingMap x ↔
      (x.1 ≤ 1 / 2 ∧ y.1 = 2 * x.1) ∨ (1 / 2 ≤ x.1 ∧ y.1 = 2 * x.1 - 1) := Iff.rfl

@[simp]
lemma mem_exMahavierDoublingMap_iff {x y : Set.Icc (0 : ℝ) 1} :
    y ∈ exMahavierDoublingMap x ↔ y.1 = x.1 / 2 ∨ y.1 = (x.1 + 1) / 2 := by
  rw [exMahavierDoublingMap, mem_invSetValued_iff, mem_exDoublingMap_iff]
  constructor
  · rintro (⟨_, h⟩ | ⟨_, h⟩)
    · left; linarith
    · right; linarith
  · rintro (h | h)
    · left
      refine ⟨by linarith [x.2.2], by linarith⟩
    · right
      refine ⟨by linarith [x.2.1], by linarith⟩

private noncomputable def halfLeft (x : Set.Icc (0 : ℝ) 1) : Set.Icc (0 : ℝ) 1 :=
  ⟨x.1 / 2, by linarith [x.2.1], by linarith [x.2.2]⟩

private noncomputable def halfRight (x : Set.Icc (0 : ℝ) 1) : Set.Icc (0 : ℝ) 1 :=
  ⟨(x.1 + 1) / 2, by linarith [x.2.1], by linarith [x.2.2]⟩

private lemma halfLeft_mem_exMahavierDoublingMap (x : Set.Icc (0 : ℝ) 1) :
    halfLeft x ∈ exMahavierDoublingMap x :=
  mem_exMahavierDoublingMap_iff.mpr (Or.inl rfl)

private lemma halfRight_mem_exMahavierDoublingMap (x : Set.Icc (0 : ℝ) 1) :
    halfRight x ∈ exMahavierDoublingMap x :=
  mem_exMahavierDoublingMap_iff.mpr (Or.inr rfl)

private lemma dist_halfLeft (x y : Set.Icc (0 : ℝ) 1) :
    dist (halfLeft x) (halfLeft y) = dist x y / 2 := by
  simp only [dist_unit_eq, halfLeft]
  have heq : x.1 / 2 - y.1 / 2 = (x.1 - y.1) / 2 := by ring
  rw [heq, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]

private lemma dist_halfRight (x y : Set.Icc (0 : ℝ) 1) :
    dist (halfRight x) (halfRight y) = dist x y / 2 := by
  simp only [dist_unit_eq, halfRight]
  have heq : (x.1 + 1) / 2 - (y.1 + 1) / 2 = (x.1 - y.1) / 2 := by ring
  rw [heq, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]

/-- The graph of `exDoublingMap` is closed in `[0, 1] × [0, 1]`. -/
theorem hasClosedGraph_exDoublingMap : HasClosedGraph exDoublingMap := by
  rw [hasClosedGraph_iff]
  have heq : {p : Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1 | p.2 ∈ exDoublingMap p.1} =
      ({p | p.1.1 ≤ 1 / 2} ∩ {p | p.2.1 = 2 * p.1.1}) ∪
      ({p | 1 / 2 ≤ p.1.1} ∩ {p | p.2.1 = 2 * p.1.1 - 1}) := by
    ext ⟨x, y⟩
    rfl
  rw [heq]
  refine IsClosed.union (IsClosed.inter ?_ ?_) (IsClosed.inter ?_ ?_)
  · exact isClosed_le (continuous_subtype_val.comp continuous_fst) continuous_const
  · exact isClosed_eq (continuous_subtype_val.comp continuous_snd)
      (continuous_const.mul (continuous_subtype_val.comp continuous_fst))
  · exact isClosed_le continuous_const (continuous_subtype_val.comp continuous_fst)
  · exact isClosed_eq (continuous_subtype_val.comp continuous_snd)
      ((continuous_const.mul (continuous_subtype_val.comp continuous_fst)).sub continuous_const)

/-- `exDoublingMap` takes nonempty closed values on `[0, 1]`. -/
theorem isNonemptyClosedValued_exDoublingMap : IsNonemptyClosedValued exDoublingMap := by
  intro x
  refine ⟨?_, hasClosedGraph_exDoublingMap.isClosed_apply x⟩
  by_cases hx : x.1 ≤ 1 / 2
  · exact ⟨⟨2 * x.1, by linarith [x.2.1], by linarith⟩, Or.inl ⟨hx, rfl⟩⟩
  · have hx' : 1 / 2 ≤ x.1 := by linarith
    exact ⟨⟨2 * x.1 - 1, by linarith, by linarith [x.2.2]⟩, Or.inr ⟨hx', rfl⟩⟩

/-- `exDoublingMap` is upper hemicontinuous on `[0, 1]`. -/
theorem upperHemicontinuous_exDoublingMap : UpperHemicontinuous exDoublingMap :=
  upperHemicontinuous_of_hasClosedGraph hasClosedGraph_exDoublingMap

/-- `exDoublingMap` is surjective onto `[0, 1]`. -/
theorem surjective_exDoublingMap :
    ∀ y : Set.Icc (0 : ℝ) 1, ∃ x : Set.Icc (0 : ℝ) 1, y ∈ exDoublingMap x :=
  fun y ↦ ⟨halfLeft y, halfLeft_mem_exMahavierDoublingMap y⟩

/-- `exMahavierDoublingMap` takes nonempty closed values on `[0, 1]`. -/
theorem isNonemptyClosedValued_exMahavierDoublingMap :
    IsNonemptyClosedValued exMahavierDoublingMap :=
  isNonemptyClosedValued_invSetValued hasClosedGraph_exDoublingMap surjective_exDoublingMap

/-- `exMahavierDoublingMap` is upper hemicontinuous on `[0, 1]`. -/
theorem upperHemicontinuous_exMahavierDoublingMap :
    UpperHemicontinuous exMahavierDoublingMap :=
  upperHemicontinuous_invSetValued hasClosedGraph_exDoublingMap

/-- `exMahavierDoublingMap` is surjective onto `[0, 1]`. -/
theorem surjective_exMahavierDoublingMap :
    ∀ y : Set.Icc (0 : ℝ) 1, ∃ x : Set.Icc (0 : ℝ) 1, y ∈ exMahavierDoublingMap x := by
  intro y
  obtain ⟨x, hx⟩ := (isNonemptyClosedValued_exDoublingMap y).1
  exact ⟨x, hx⟩

private lemma exDoublingMap_shadow_prefix {δ : ℝ} (hδ : 0 < δ) :
    ∀ (N : ℕ) (u : ℕ → Set.Icc (0 : ℝ) 1),
      IsSetValuedDeltaPseudoOrbit exDoublingMap δ u →
      ∃ z : ℕ → Set.Icc (0 : ℝ) 1,
        IsSetValuedOrbit exDoublingMap z ∧ ∀ i ≤ N, dist (z i) (u i) < δ
  | 0, u, _ => by
    choose g hg using fun x : Set.Icc (0 : ℝ) 1 ↦ (isNonemptyClosedValued_exDoublingMap x).1
    let z : ℕ → Set.Icc (0 : ℝ) 1 := Nat.rec (u 0) (fun _ prev ↦ g prev)
    refine ⟨z, fun i ↦ hg (z i), fun i hi ↦ ?_⟩
    obtain rfl : i = 0 := Nat.eq_zero_of_le_zero hi
    simpa [z] using hδ
  | N + 1, u, hu => by
    have hu' : IsSetValuedDeltaPseudoOrbit exDoublingMap δ (fun i ↦ u (i + 1)) :=
      fun i ↦ hu (i + 1)
    obtain ⟨z', hz'_orb, hz'_bound⟩ := exDoublingMap_shadow_prefix hδ N (fun i ↦ u (i + 1)) hu'
    obtain ⟨v, hv_mem, hv_dist⟩ :=
      (Metric.infDist_lt_iff (isNonemptyClosedValued_exDoublingMap (u 0)).1).mp (hu 0)
    have hv_inv : u 0 ∈ exMahavierDoublingMap v := hv_mem
    rw [mem_exMahavierDoublingMap_iff] at hv_inv
    classical
    let z0 : Set.Icc (0 : ℝ) 1 :=
      if (u 0).1 = v.1 / 2 then halfLeft (z' 0) else halfRight (z' 0)
    have hz0_step : z' 0 ∈ exDoublingMap z0 := by
      change z0 ∈ exMahavierDoublingMap (z' 0)
      dsimp only [z0]
      split_ifs
      · exact halfLeft_mem_exMahavierDoublingMap (z' 0)
      · exact halfRight_mem_exMahavierDoublingMap (z' 0)
    have hz0_dist : dist z0 (u 0) < δ := by
      have hhalf : dist z0 (u 0) = dist (z' 0) v / 2 := by
        dsimp only [z0]
        split_ifs with hcase
        · have hu0_eq : u 0 = halfLeft v := Subtype.ext hcase
          rw [hu0_eq, dist_halfLeft]
        · have hcase2 : (u 0).1 = (v.1 + 1) / 2 := hv_inv.resolve_left hcase
          have hu0_eq : u 0 = halfRight v := Subtype.ext hcase2
          rw [hu0_eq, dist_halfRight]
      rw [hhalf]
      have htri : dist (z' 0) v ≤ dist (z' 0) (u 1) + dist (u 1) v := dist_triangle _ _ _
      have h1 : dist (z' 0) (u 1) < δ := hz'_bound 0 (Nat.zero_le N)
      linarith
    let z : ℕ → Set.Icc (0 : ℝ) 1 := fun | 0 => z0 | n + 1 => z' n
    refine ⟨z, fun i ↦ ?_, fun i hi ↦ ?_⟩
    · cases i with
      | zero => exact hz0_step
      | succ i => exact hz'_orb i
    · cases i with
      | zero => exact hz0_dist
      | succ i => exact hz'_bound i (Nat.le_of_succ_le_succ hi)

/-- `exDoublingMap` has the shadowing property on `[0, 1]`. -/
theorem setValuedHasShadowing_exDoublingMap : SetValuedHasShadowing exDoublingMap := by
  intro ε hε
  let δ : ℝ := ε / 2
  have hδ : 0 < δ := half_pos hε
  refine ⟨δ, hδ, fun x hx ↦ ?_⟩
  choose Z hZ_orb hZ_bound using fun N : ℕ ↦ exDoublingMap_shadow_prefix hδ N x hx
  obtain ⟨z, -, φ, hφ_mono, hφ_tendsto⟩ :=
    isCompact_univ.tendsto_subseq (fun N : ℕ ↦ mem_univ (Z N))
  refine ⟨z, fun i ↦ ?_, fun i ↦ ?_⟩
  · have hlim_i : Tendsto (fun k ↦ Z (φ k) i) atTop (𝓝 (z i)) :=
      (tendsto_pi_nhds.mp hφ_tendsto) i
    have hlim_i1 : Tendsto (fun k ↦ Z (φ k) (i + 1)) atTop (𝓝 (z (i + 1))) :=
      (tendsto_pi_nhds.mp hφ_tendsto) (i + 1)
    exact hasClosedGraph_exDoublingMap.mem_of_tendsto hlim_i hlim_i1
      (fun k ↦ hZ_orb (φ k) i)
  · have hlim_i : Tendsto (fun k ↦ Z (φ k) i) atTop (𝓝 (z i)) :=
      (tendsto_pi_nhds.mp hφ_tendsto) i
    have hev : ∀ᶠ k in atTop, dist (Z (φ k) i) (x i) ≤ δ := by
      filter_upwards [hφ_mono.tendsto_atTop.eventually (eventually_ge_atTop i)] with k hk
      exact (hZ_bound (φ k) i hk).le
    have hcl : IsClosed {y : Set.Icc (0 : ℝ) 1 | dist y (x i) ≤ δ} :=
      isClosed_le (continuous_id.dist continuous_const) continuous_const
    have hle : dist (z i) (x i) ≤ δ := hcl.mem_of_tendsto hlim_i hev
    exact lt_of_le_of_lt hle (half_lt_self hε)

/-- `exMahavierDoublingMap` has the shadowing property on `[0, 1]`. -/
theorem setValuedHasShadowing_exMahavierDoublingMap :
    SetValuedHasShadowing exMahavierDoublingMap := by
  intro ε hε
  let δ : ℝ := ε / 2
  have hδ : 0 < δ := half_pos hε
  refine ⟨δ, hδ, fun x hx ↦ ?_⟩
  choose w hw_mem hw_dist using fun i : ℕ ↦
    (Metric.infDist_lt_iff (isNonemptyClosedValued_exMahavierDoublingMap (x i)).1).mp (hx i)
  classical
  let step : ℕ → Set.Icc (0 : ℝ) 1 → Set.Icc (0 : ℝ) 1 := fun i prev ↦
    if (w i).1 = (x i).1 / 2 then halfLeft prev else halfRight prev
  let z : ℕ → Set.Icc (0 : ℝ) 1 := Nat.rec (x 0) step
  refine ⟨z, fun i ↦ ?_, fun i ↦ ?_⟩
  · change step i (z i) ∈ exMahavierDoublingMap (z i)
    dsimp only [step]
    split_ifs
    · exact halfLeft_mem_exMahavierDoublingMap (z i)
    · exact halfRight_mem_exMahavierDoublingMap (z i)
  · induction i with
    | zero => simpa [z] using hε
    | succ i ih =>
      have hstep_eq : z (i + 1) = step i (z i) := rfl
      have hhalf : dist (z (i + 1)) (w i) = dist (z i) (x i) / 2 := by
        rw [hstep_eq]
        dsimp only [step]
        split_ifs with hcase
        · have hwi : w i = halfLeft (x i) := Subtype.ext hcase
          rw [hwi, dist_halfLeft]
        · have hcase2 : (w i).1 = ((x i).1 + 1) / 2 :=
            (mem_exMahavierDoublingMap_iff.mp (hw_mem i)).resolve_left hcase
          have hwi : w i = halfRight (x i) := Subtype.ext hcase2
          rw [hwi, dist_halfRight]
      have htri : dist (z (i + 1)) (x (i + 1)) ≤
          dist (z (i + 1)) (w i) + dist (w i) (x (i + 1)) := dist_triangle _ _ _
      have hdist2 : dist (w i) (x (i + 1)) < δ := by
        rw [dist_comm]; exact hw_dist i
      dsimp only [δ] at hdist2
      linarith

/-- `exMahavierDoublingMap` is lower hemicontinuous on `[0, 1]`. -/
theorem lowerHemicontinuous_exMahavierDoublingMap :
    LowerHemicontinuous exMahavierDoublingMap := by
  intro x
  rintro U ⟨hU, y, hy_mem, hyU⟩
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hU y hyU
  rw [Metric.eventually_nhds_iff]
  refine ⟨2 * r, by positivity, fun {t} ht ↦ ⟨hU, ?_⟩⟩
  rcases mem_exMahavierDoublingMap_iff.mp hy_mem with hyL | hyR
  · have hy_eq : y = halfLeft x := Subtype.ext hyL
    refine ⟨halfLeft t, halfLeft_mem_exMahavierDoublingMap t, hball ?_⟩
    rw [Metric.mem_ball, hy_eq, dist_halfLeft]
    linarith
  · have hy_eq : y = halfRight x := Subtype.ext hyR
    refine ⟨halfRight t, halfRight_mem_exMahavierDoublingMap t, hball ?_⟩
    rw [Metric.mem_ball, hy_eq, dist_halfRight]
    linarith

/-- Every value `exMahavierDoublingMap x` contains two distinct points `x / 2` and
`(x + 1) / 2`. -/
theorem nontrivial_exMahavierDoublingMap (x : Set.Icc (0 : ℝ) 1) :
    ∃ a b : Set.Icc (0 : ℝ) 1,
      a ≠ b ∧ a ∈ exMahavierDoublingMap x ∧ b ∈ exMahavierDoublingMap x := by
  refine ⟨halfLeft x, halfRight x, fun heq ↦ ?_,
    halfLeft_mem_exMahavierDoublingMap x, halfRight_mem_exMahavierDoublingMap x⟩
  have hval : (halfLeft x).1 = (halfRight x).1 := congrArg Subtype.val heq
  change x.1 / 2 = (x.1 + 1) / 2 at hval
  linarith

private lemma lt_two_pow (m : ℕ) : m < 2 ^ m := by
  induction m with
  | zero => norm_num
  | succ m ih =>
    have hpow : 1 ≤ 2 ^ m := Nat.one_le_two_pow
    rw [pow_succ, mul_two]
    omega

private lemma mem_setValuedIter_exMahavierDoublingMap_dyadic (y : Set.Icc (0 : ℝ) 1) :
    ∀ (m k : ℕ) (_hk : k < 2 ^ m)
      (h0 : 0 ≤ (y.1 + (k : ℝ)) / (2 : ℝ) ^ m)
      (h1 : (y.1 + (k : ℝ)) / (2 : ℝ) ^ m ≤ 1),
      (⟨(y.1 + (k : ℝ)) / (2 : ℝ) ^ m, h0, h1⟩ : Set.Icc (0 : ℝ) 1) ∈
        setValuedIter exMahavierDoublingMap m y
  | 0, k, hk, h0, h1 => by
    have hk0 : k = 0 := by simpa using hk
    subst hk0
    have heq : (⟨(y.1 + ((0 : ℕ) : ℝ)) / (2 : ℝ) ^ 0, h0, h1⟩ : Set.Icc (0 : ℝ) 1) = y := by
      ext; simp
    rw [heq, setValuedIter_zero]
    exact mem_singleton y
  | m + 1, k, hk, h0, h1 => by
    rw [mem_setValuedIter_succ_iff]
    by_cases hlt : k < 2 ^ m
    · have hw0 : 0 ≤ (y.1 + (k : ℝ)) / (2 : ℝ) ^ m := by
        have hy0 : 0 ≤ y.1 := y.2.1
        positivity
      have hw1 : (y.1 + (k : ℝ)) / (2 : ℝ) ^ m ≤ 1 := by
        have hk_le : (k : ℝ) + 1 ≤ (2 : ℝ) ^ m := by exact_mod_cast hlt
        rw [div_le_one (by positivity)]
        linarith [y.2.2]
      let w : Set.Icc (0 : ℝ) 1 := ⟨(y.1 + (k : ℝ)) / (2 : ℝ) ^ m, hw0, hw1⟩
      refine ⟨w, mem_setValuedIter_exMahavierDoublingMap_dyadic y m k hlt hw0 hw1, ?_⟩
      have heq : (⟨(y.1 + (k : ℝ)) / (2 : ℝ) ^ (m + 1), h0, h1⟩ : Set.Icc (0 : ℝ) 1) =
          halfLeft w := by
        ext
        change (y.1 + (k : ℝ)) / (2 : ℝ) ^ (m + 1) = ((y.1 + (k : ℝ)) / (2 : ℝ) ^ m) / 2
        rw [pow_succ]
        ring
      rw [heq]
      exact halfLeft_mem_exMahavierDoublingMap w
    · have hge : 2 ^ m ≤ k := not_lt.mp hlt
      let k' : ℕ := k - 2 ^ m
      have hk'_lt : k' < 2 ^ m := by
        have h2 : 2 ^ (m + 1) = 2 ^ m + 2 ^ m := by rw [pow_succ, mul_two]
        omega
      have hw0 : 0 ≤ (y.1 + (k' : ℝ)) / (2 : ℝ) ^ m := by
        have hy0 : 0 ≤ y.1 := y.2.1
        positivity
      have hw1 : (y.1 + (k' : ℝ)) / (2 : ℝ) ^ m ≤ 1 := by
        have hk'_le : (k' : ℝ) + 1 ≤ (2 : ℝ) ^ m := by exact_mod_cast hk'_lt
        rw [div_le_one (by positivity)]
        linarith [y.2.2]
      let w : Set.Icc (0 : ℝ) 1 := ⟨(y.1 + (k' : ℝ)) / (2 : ℝ) ^ m, hw0, hw1⟩
      refine ⟨w, mem_setValuedIter_exMahavierDoublingMap_dyadic y m k' hk'_lt hw0 hw1, ?_⟩
      have hk_cast : (k : ℝ) = (k' : ℝ) + (2 : ℝ) ^ m := by
        have hsum : k = k' + 2 ^ m := by omega
        exact_mod_cast hsum
      have heq : (⟨(y.1 + (k : ℝ)) / (2 : ℝ) ^ (m + 1), h0, h1⟩ : Set.Icc (0 : ℝ) 1) =
          halfRight w := by
        ext
        have hpow : (2 : ℝ) ^ m ≠ 0 := by positivity
        change (y.1 + (k : ℝ)) / (2 : ℝ) ^ (m + 1) = ((y.1 + (k' : ℝ)) / (2 : ℝ) ^ m + 1) / 2
        rw [hk_cast, pow_succ]
        field_simp [hpow]
        ring
      rw [heq]
      exact halfRight_mem_exMahavierDoublingMap w

/-- `exDoublingMap` is topologically mixing on `[0, 1]`. -/
theorem setValuedIsTopologicallyMixing_exDoublingMap :
    SetValuedIsTopologicallyMixing exDoublingMap := by
  intro U V hU ⟨x, hxU⟩ hV ⟨y, hyV⟩
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hU x hxU
  obtain ⟨M, hM⟩ := exists_nat_gt (1 / r)
  refine ⟨M, fun n hn ↦ ?_⟩
  have h2pow_gt : (1 : ℝ) / r < (2 : ℝ) ^ n := by
    have hn_lt : (n : ℝ) < (2 : ℝ) ^ n := by exact_mod_cast lt_two_pow n
    have hMn : (M : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hinv_lt : 1 / (2 : ℝ) ^ n < r := by
    have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
    rw [div_lt_iff₀ hpow_pos]
    have h1 : 1 < r * (2 : ℝ) ^ n := by
      have := (div_lt_iff₀ hr).mp h2pow_gt
      linarith
    linarith
  let k : ℕ := min (Nat.floor (x.1 * (2 : ℝ) ^ n)) (2 ^ n - 1)
  have hpow_one : 1 ≤ 2 ^ n := Nat.one_le_two_pow
  have hk_lt : k < 2 ^ n := by
    have h1 : k ≤ 2 ^ n - 1 := min_le_right _ _
    omega
  have hu0 : 0 ≤ (y.1 + (k : ℝ)) / (2 : ℝ) ^ n := by
    have hy0 : 0 ≤ y.1 := y.2.1
    positivity
  have hu1 : (y.1 + (k : ℝ)) / (2 : ℝ) ^ n ≤ 1 := by
    have hk_le : (k : ℝ) + 1 ≤ (2 : ℝ) ^ n := by exact_mod_cast hk_lt
    rw [div_le_one (by positivity)]
    linarith [y.2.2]
  let u : Set.Icc (0 : ℝ) 1 := ⟨(y.1 + (k : ℝ)) / (2 : ℝ) ^ n, hu0, hu1⟩
  have hu_dist : dist u x < r := by
    have hnum_le : |(y.1 + (k : ℝ)) - x.1 * (2 : ℝ) ^ n| ≤ 1 := by
      by_cases hfl : Nat.floor (x.1 * (2 : ℝ) ^ n) < 2 ^ n
      · have hk_eq : k = Nat.floor (x.1 * (2 : ℝ) ^ n) :=
          min_eq_left (by omega)
        rw [hk_eq]
        have hfl_nonneg : 0 ≤ x.1 * (2 : ℝ) ^ n := by
          have hx0 : 0 ≤ x.1 := x.2.1
          positivity
        have hfl_le : (Nat.floor (x.1 * (2 : ℝ) ^ n) : ℝ) ≤ x.1 * (2 : ℝ) ^ n :=
          Nat.floor_le hfl_nonneg
        have hlt_fl : x.1 * (2 : ℝ) ^ n < (Nat.floor (x.1 * (2 : ℝ) ^ n) : ℝ) + 1 :=
          Nat.lt_floor_add_one _
        rw [abs_le]
        constructor <;> linarith [y.2.1, y.2.2]
      · have hfl_ge : 2 ^ n ≤ Nat.floor (x.1 * (2 : ℝ) ^ n) := not_lt.mp hfl
        have hk_eq : k = 2 ^ n - 1 := min_eq_right (by omega)
        have hpow_le : (2 : ℝ) ^ n ≤ x.1 * (2 : ℝ) ^ n := by
          have hcast :=
            (Nat.le_floor_iff (by have hx0 : 0 ≤ x.1 := x.2.1; positivity)).mp hfl_ge
          simpa using hcast
        have hx_mul_le : x.1 * (2 : ℝ) ^ n ≤ (2 : ℝ) ^ n := by
          have hpow_nonneg : 0 ≤ (2 : ℝ) ^ n := by positivity
          calc x.1 * (2 : ℝ) ^ n ≤ 1 * (2 : ℝ) ^ n :=
                mul_le_mul_of_nonneg_right x.2.2 hpow_nonneg
            _ = (2 : ℝ) ^ n := one_mul _
        have hx_mul_eq : x.1 * (2 : ℝ) ^ n = (2 : ℝ) ^ n := le_antisymm hx_mul_le hpow_le
        have hk_real : (k : ℝ) = (2 : ℝ) ^ n - 1 := by
          rw [hk_eq, Nat.cast_sub hpow_one, Nat.cast_one]
          norm_cast
        rw [hk_real, hx_mul_eq, abs_le]
        constructor <;> linarith [y.2.1, y.2.2]
    have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
    have hdiv_le : dist u x ≤ 1 / (2 : ℝ) ^ n := by
      rw [dist_unit_eq]
      change |(y.1 + (k : ℝ)) / (2 : ℝ) ^ n - x.1| ≤ 1 / (2 : ℝ) ^ n
      have heq : (y.1 + (k : ℝ)) / (2 : ℝ) ^ n - x.1 =
          ((y.1 + (k : ℝ)) - x.1 * (2 : ℝ) ^ n) / (2 : ℝ) ^ n := by
        field_simp [hpow_pos.ne']
      rw [heq, abs_div, abs_of_pos hpow_pos]
      exact div_le_div_of_nonneg_right hnum_le hpow_pos.le
    exact lt_of_le_of_lt hdiv_le hinv_lt
  have huU : u ∈ U := hball (Metric.mem_ball.mpr hu_dist)
  have hu_iter : u ∈ setValuedIter exMahavierDoublingMap n y :=
    mem_setValuedIter_exMahavierDoublingMap_dyadic y n k hk_lt hu0 hu1
  have hy_iter : y ∈ setValuedIter exDoublingMap n u :=
    mem_setValuedIter_invSetValued_iff.mp hu_iter
  exact ⟨y, mem_setValuedImageIter_iff.mpr ⟨u, huU, hy_iter⟩, hyV⟩

/-- `exMahavierDoublingMap` is topologically mixing on `[0, 1]`. -/
theorem setValuedIsTopologicallyMixing_exMahavierDoublingMap :
    SetValuedIsTopologicallyMixing exMahavierDoublingMap :=
  (setValuedIsTopologicallyMixing_iff_invSetValued exDoublingMap).mp
    setValuedIsTopologicallyMixing_exDoublingMap

end ExampleDoubling

/-! ### Joint instantiations of main equivalence theorems -/

section JointInstantiations

/-- Joint instantiation of the four-way shadowing equivalence on `exUscMap`: `exUscMap`,
`invSetValued exUscMap`, `mahavierShift (F := invSetValued exUscMap)`, and
`mahavierShift (F := exUscMap)` all have shadowing. -/
theorem shadowing_exUscMap_suite :
    SetValuedHasShadowing (invSetValued exUscMap) ∧
      Dynamics.HasShadowing (mahavierShift (F := invSetValued exUscMap)) ∧
      Dynamics.HasShadowing (mahavierShift (F := exUscMap)) := by
  have htfae := shadowing_tfae diam_unitInterval_le_one isNonemptyClosedValued_exUscMap
    upperHemicontinuous_exUscMap surjective_exUscMap
  exact ⟨(htfae.out 1 2 rfl rfl).mp setValuedHasShadowing_exUscMap,
    (htfae.out 1 3 rfl rfl).mp setValuedHasShadowing_exUscMap,
    (htfae.out 1 4 rfl rfl).mp setValuedHasShadowing_exUscMap⟩

/-- Joint instantiation of the four-way shadowing equivalence on `exDriftMap`: `exDriftMap`,
`invSetValued exDriftMap`, `mahavierShift (F := invSetValued exDriftMap)`, and
`mahavierShift (F := exDriftMap)` all fail shadowing. -/
theorem not_shadowing_exDriftMap_suite :
    ¬ SetValuedHasShadowing (invSetValued exDriftMap) ∧
      ¬ Dynamics.HasShadowing (mahavierShift (F := invSetValued exDriftMap)) ∧
      ¬ Dynamics.HasShadowing (mahavierShift (F := exDriftMap)) := by
  have htfae := shadowing_tfae diam_unitInterval_le_one isNonemptyClosedValued_exDriftMap
    upperHemicontinuous_exDriftMap surjective_exDriftMap
  exact ⟨fun h ↦ not_setValuedHasShadowing_exDriftMap ((htfae.out 1 2 rfl rfl).mpr h),
    fun h ↦ not_setValuedHasShadowing_exDriftMap ((htfae.out 1 3 rfl rfl).mpr h),
    fun h ↦ not_setValuedHasShadowing_exDriftMap ((htfae.out 1 4 rfl rfl).mpr h)⟩

/-- Joint instantiation of the four-way shadowing equivalence on `exDoublingMap`:
`exDoublingMap`, `exMahavierDoublingMap`, and both Mahavier shifts have shadowing. -/
theorem shadowing_exDoublingMap_suite :
    Dynamics.HasShadowing (mahavierShift (F := exMahavierDoublingMap)) ∧
      Dynamics.HasShadowing (mahavierShift (F := exDoublingMap)) := by
  have htfae := shadowing_tfae diam_unitInterval_le_one isNonemptyClosedValued_exDoublingMap
    upperHemicontinuous_exDoublingMap surjective_exDoublingMap
  exact ⟨(htfae.out 1 3 rfl rfl).mp setValuedHasShadowing_exDoublingMap,
    (htfae.out 1 4 rfl rfl).mp setValuedHasShadowing_exDoublingMap⟩

/-- Joint instantiation of the five-way mixing equivalence on `exDoublingMap`: total
transitivity, weak mixing, topological mixing, specification, and chain mixing all hold. -/
theorem mixing_exDoublingMap_suite :
    SetValuedIsTotallyTransitive exDoublingMap ∧
      SetValuedIsWeaklyMixing exDoublingMap ∧
      SetValuedIsTopologicallyMixing exDoublingMap ∧
      SetValuedHasSpecification exDoublingMap ∧
      SetValuedIsChainMixing exDoublingMap := by
  have htfae := mixing_equivalence_tfae isNonemptyClosedValued_exDoublingMap
    upperHemicontinuous_exDoublingMap setValuedHasShadowing_exDoublingMap
  have hmix := setValuedIsTopologicallyMixing_exDoublingMap
  exact ⟨(htfae.out 3 1 rfl rfl).mp hmix,
    (htfae.out 3 2 rfl rfl).mp hmix,
    hmix,
    (htfae.out 3 4 rfl rfl).mp hmix,
    (htfae.out 3 5 rfl rfl).mp hmix⟩

/-- Joint instantiation of the five-way mixing equivalence on `exMahavierDoublingMap`: total
transitivity, weak mixing, topological mixing, specification, and chain mixing all hold. -/
theorem mixing_exMahavierDoublingMap_suite :
    SetValuedIsTotallyTransitive exMahavierDoublingMap ∧
      SetValuedIsWeaklyMixing exMahavierDoublingMap ∧
      SetValuedIsTopologicallyMixing exMahavierDoublingMap ∧
      SetValuedHasSpecification exMahavierDoublingMap ∧
      SetValuedIsChainMixing exMahavierDoublingMap := by
  have htfae := mixing_equivalence_tfae isNonemptyClosedValued_exMahavierDoublingMap
    upperHemicontinuous_exMahavierDoublingMap setValuedHasShadowing_exMahavierDoublingMap
  have hmix := setValuedIsTopologicallyMixing_exMahavierDoublingMap
  exact ⟨(htfae.out 3 1 rfl rfl).mp hmix,
    (htfae.out 3 2 rfl rfl).mp hmix,
    hmix,
    (htfae.out 3 4 rfl rfl).mp hmix,
    (htfae.out 3 5 rfl rfl).mp hmix⟩

end JointInstantiations

end Papers.arxiv_2607_17325
