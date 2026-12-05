module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
John Harding and Ilya Shapirovsky, "On Modal Logics of Connectedness in Metric Spaces",
arXiv:2606.31880, https://arxiv.org/abs/2606.31880, EPTCS 447 (2026), pp. 484-499,
doi:10.4204/EPTCS.447.27. Original paper copyright (c) 2026 John Harding and Ilya Shapirovsky,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Mathlib.Topology.Connected.Basic
public import Mathlib.Topology.MetricSpace.Defs

import Mathlib.Tactic

/-!
# Metric Realization of Metric Frames and Jump Metrics

This module formalizes the two metric realization constructions from John Harding and
Ilya Shapirovsky, *On Modal Logics of Connectedness in Metric Spaces* (`arXiv:2606.31880`):

1. **Metric realization of finite-alphabet point-generated metric frames**
   (`MetricModalLogic.RelListAux`, `MetricModalLogic.exists_metricSpace_of_metrFrame`,
   `MetricModalLogic.exists_metricSpace_of_metrFrame_nontrivial`).
2. **Jump-modified metrics and topological equivalence**
   (`MetricModalLogic.jumpWeight`, `MetricModalLogic.pathWeight`, `MetricModalLogic.jumpDist`,
   `MetricModalLogic.jumpMetricSpace`, `MetricModalLogic.jumpMetricSpaceOfSInf`,
   `MetricModalLogic.jumpDist_lt_iff_dist_lt_of_le`,
   `MetricModalLogic.jumpDist_lt_iff_dist_lt_of_sInf`,
   `MetricModalLogic.connectedSpace_jumpMetricSpace`,
   `MetricModalLogic.compactSpace_jumpMetricSpace`, and
   `MetricModalLogic.jumpDist_lt_one_cases`).

## Main declarations

- `MetricModalLogic.RelListAux`, `MetricModalLogic.relListAux_def`,
  `MetricModalLogic.relListAux_nil`, `MetricModalLogic.relListAux_cons`,
  `MetricModalLogic.relListAux_singleton`, `MetricModalLogic.relListAux_append`.
- `MetricModalLogic.exists_metricSpace_of_metrFrame`,
  `MetricModalLogic.exists_metricSpace_of_metrFrame_nontrivial`.
- `MetricModalLogic.jumpWeight`, `MetricModalLogic.jumpWeight_def`,
  `MetricModalLogic.jumpWeight_of_lt`, `MetricModalLogic.jumpWeight_of_not`,
  `MetricModalLogic.jumpWeight_of_not_edge`, `MetricModalLogic.jumpWeight_of_le`,
  `MetricModalLogic.jumpWeight_le_dist`, `MetricModalLogic.jumpWeight_le_of_edge`,
  `MetricModalLogic.jumpWeight_nonneg`, `MetricModalLogic.jumpWeight_self`,
  `MetricModalLogic.jumpWeight_comm`.
- `MetricModalLogic.pathWeight`, `MetricModalLogic.pathWeight_def`,
  `MetricModalLogic.pathWeight_nil`, `MetricModalLogic.pathWeight_cons`,
  `MetricModalLogic.pathWeight_nonneg`, `MetricModalLogic.pathWeight_append`.
- `MetricModalLogic.jumpDist`, `MetricModalLogic.jumpDist_def`,
  `MetricModalLogic.jumpDist_nonneg`, `MetricModalLogic.jumpDist_self`,
  `MetricModalLogic.jumpDist_comm`, `MetricModalLogic.jumpDist_triangle`,
  `MetricModalLogic.jumpDist_le_dist`, `MetricModalLogic.jumpDist_le_of_edge`.
- `MetricModalLogic.jumpDist_lt_iff_dist_lt_of_le`,
  `MetricModalLogic.jumpDist_lt_iff_dist_lt_of_sInf`.
- `MetricModalLogic.jumpMetricSpace`, `MetricModalLogic.jumpMetricSpace_dist`,
  `MetricModalLogic.jumpMetricSpace_toTopologicalSpace`,
  `MetricModalLogic.jumpMetricSpaceOfSInf`, `MetricModalLogic.jumpMetricSpaceOfSInf_dist`,
  `MetricModalLogic.jumpMetricSpaceOfSInf_toTopologicalSpace`,
  `MetricModalLogic.connectedSpace_jumpMetricSpace`,
  `MetricModalLogic.compactSpace_jumpMetricSpace`,
  `MetricModalLogic.connectedSpace_jumpMetricSpaceOfSInf`,
  `MetricModalLogic.compactSpace_jumpMetricSpaceOfSInf`.
- `MetricModalLogic.jumpDist_lt_one_cases`.

## Source correspondence

- `sections/4-5-MetrComp.tex` and
  `sections/Appendix.tex`:
  - `\label{lem:space-from-frame}` (`4-5-MetrComp.tex`, lines 18–25; `Appendix.tex`, lines 1–120):
    `MetricModalLogic.RelListAux`, `MetricModalLogic.exists_metricSpace_of_metrFrame`,
    `MetricModalLogic.exists_metricSpace_of_metrFrame_nontrivial`.
  - `\label{def:jumps}` (`4-5-MetrComp.tex`, lines 289–303):
    `MetricModalLogic.jumpWeight`, `MetricModalLogic.pathWeight`, `MetricModalLogic.jumpDist`,
    `MetricModalLogic.jumpDist_nonneg`, `MetricModalLogic.jumpDist_self`,
    `MetricModalLogic.jumpDist_comm`, `MetricModalLogic.jumpDist_triangle`,
    `MetricModalLogic.jumpDist_le_dist`, `MetricModalLogic.jumpDist_le_of_edge`.
  - `\label{lem:JumpsTop}` (`4-5-MetrComp.tex`, lines 327–336):
    `MetricModalLogic.jumpMetricSpace`, `MetricModalLogic.jumpDist_lt_iff_dist_lt_of_le`,
    `MetricModalLogic.jumpMetricSpaceOfSInf`, `MetricModalLogic.jumpDist_lt_iff_dist_lt_of_sInf`,
    `MetricModalLogic.connectedSpace_jumpMetricSpace`,
    `MetricModalLogic.compactSpace_jumpMetricSpace`.
  - At-most-one-jump decomposition (`4-5-MetrComp.tex`, lines 639–657):
    `MetricModalLogic.jumpDist_lt_one_cases`.

## Formalization Notes

None.
-/

@[expose] public section

namespace MetricModalLogic

open Set

/-! ### Path Weights and Relational Composition -/

/-- Relational composition along a list of parameter indices: `RelListAux R [] x y` holds iff
`x = y`, and `RelListAux R (r :: l) x y` holds iff `∃ z, R r x z ∧ RelListAux R l z y`. -/
def RelListAux {ι X : Type*} (R : ι → X → X → Prop) : List ι → X → X → Prop
  | [], x, y => x = y
  | r :: l, x, y => ∃ z, R r x z ∧ RelListAux R l z y

/-- Definitional unfolding of `MetricModalLogic.RelListAux`. -/
lemma relListAux_def {ι X : Type*} (R : ι → X → X → Prop) (l : List ι) (x y : X) :
    RelListAux R l x y =
      match l with
      | [] => x = y
      | r :: l' => ∃ z, R r x z ∧ RelListAux R l' z y := by
  cases l <;> rfl

/-- Empty-list characterization for `MetricModalLogic.RelListAux`. -/
@[simp, grind =]
lemma relListAux_nil {ι X : Type*} (R : ι → X → X → Prop) (x y : X) :
    RelListAux R [] x y ↔ x = y := Iff.rfl

/-- Cons characterization for `MetricModalLogic.RelListAux`. -/
@[simp, grind =]
lemma relListAux_cons {ι X : Type*} (R : ι → X → X → Prop) (r : ι) (l : List ι) (x y : X) :
    RelListAux R (r :: l) x y ↔ ∃ z, R r x z ∧ RelListAux R l z y := Iff.rfl

/-- Singleton-list characterization for `MetricModalLogic.RelListAux`. -/
lemma relListAux_singleton {ι X : Type*} (R : ι → X → X → Prop) (r : ι) (x y : X) :
    RelListAux R [r] x y ↔ R r x y := by
  simp

/-- Relational composition along concatenated lists splits at an intermediate point. -/
lemma relListAux_append {ι X : Type*} (R : ι → X → X → Prop)
    (l₁ l₂ : List ι) (x y : X) :
    RelListAux R (l₁ ++ l₂) x y ↔ ∃ z, RelListAux R l₁ x z ∧ RelListAux R l₂ z y := by
  induction l₁ generalizing x with
  | nil => simp
  | cons r l₁ ih =>
    constructor
    · rintro ⟨w, hxw, hwy⟩
      obtain ⟨z, hwz, hzy⟩ := (ih w).1 hwy
      exact ⟨z, ⟨w, hxw, hwz⟩, hzy⟩
    · rintro ⟨z, ⟨w, hxw, hwz⟩, hzy⟩
      exact ⟨w, hxw, (ih w).2 ⟨z, hwz, hzy⟩⟩

/-- Total weight of a nonempty vertex path represented by its initial vertex `x` and tail list `l`
under edge-weight function `w`. -/
def pathWeight {X : Type*} (w : X → X → ℝ) : X → List X → ℝ
  | _, [] => 0
  | x, z :: l => w x z + pathWeight w z l

/-- Definitional unfolding of `MetricModalLogic.pathWeight`. -/
lemma pathWeight_def {X : Type*} (w : X → X → ℝ) (x : X) (l : List X) :
    pathWeight w x l =
      match l with
      | [] => 0
      | z :: l' => w x z + pathWeight w z l' := by
  cases l <;> rfl

/-- The empty tail path has weight zero. -/
@[simp, grind =]
lemma pathWeight_nil {X : Type*} (w : X → X → ℝ) (x : X) :
    pathWeight w x [] = 0 := rfl

/-- Evaluation of `MetricModalLogic.pathWeight` on a cons tail list. -/
@[simp, grind =]
lemma pathWeight_cons {X : Type*} (w : X → X → ℝ) (x z : X) (l : List X) :
    pathWeight w x (z :: l) = w x z + pathWeight w z l := rfl

/-- A path weight is nonnegative whenever the edge weights are nonnegative. -/
lemma pathWeight_nonneg {X : Type*} {w : X → X → ℝ} (hw : ∀ u v, 0 ≤ w u v)
    (x : X) (l : List X) : 0 ≤ pathWeight w x l := by
  induction l generalizing x with
  | nil => simp
  | cons z l ih =>
    simp only [pathWeight_cons]
    exact add_nonneg (hw x z) (ih z)

/-- Weight of a concatenated path equals the sum of the two sub-path weights. -/
lemma pathWeight_append {X : Type*} (w : X → X → ℝ) {x y : X} (l₁ l₂ : List X)
    (hlast : (x :: l₁).getLast (List.cons_ne_nil _ _) = y) :
    pathWeight w x (l₁ ++ l₂) = pathWeight w x l₁ + pathWeight w y l₂ := by
  induction l₁ generalizing x with
  | nil =>
    simp only [List.getLast_singleton] at hlast
    subst hlast
    simp
  | cons z l₁ ih =>
    have hlast' : (z :: l₁).getLast (List.cons_ne_nil _ _) = y := by
      simpa [List.getLast_cons (List.cons_ne_nil z l₁)] using hlast
    simp only [List.cons_append, pathWeight_cons, ih hlast', add_assoc]

/-! ### Private Path Helpers -/

private def IsEdgePath {X : Type*} (E : X → X → Prop) : X → List X → Prop
  | _, [] => True
  | x, z :: l => E x z ∧ IsEdgePath E z l

private lemma isEdgePath_append {X : Type*} {E : X → X → Prop} {x y : X}
    {l₁ l₂ : List X} (h₁ : IsEdgePath E x l₁)
    (hlast : (x :: l₁).getLast (List.cons_ne_nil _ _) = y)
    (h₂ : IsEdgePath E y l₂) : IsEdgePath E x (l₁ ++ l₂) := by
  induction l₁ generalizing x with
  | nil =>
    simp only [List.getLast_singleton] at hlast
    subst hlast
    simpa using h₂
  | cons z l₁ ih =>
    have hlast' : (z :: l₁).getLast (List.cons_ne_nil _ _) = y := by
      simpa [List.getLast_cons (List.cons_ne_nil z l₁)] using hlast
    exact ⟨h₁.1, ih h₁.2 hlast'⟩

private lemma getLast_append_tail {X : Type*} {x y z : X} (l₁ l₂ : List X)
    (h₁ : (x :: l₁).getLast (List.cons_ne_nil _ _) = y)
    (h₂ : (y :: l₂).getLast (List.cons_ne_nil _ _) = z) :
    (x :: (l₁ ++ l₂)).getLast (List.cons_ne_nil _ _) = z := by
  induction l₁ generalizing x with
  | nil =>
    simp only [List.getLast_singleton] at h₁
    simpa [h₁] using h₂
  | cons w l₁ ih =>
    have h₁' : (w :: l₁).getLast (List.cons_ne_nil _ _) = y := by
      simpa [List.getLast_cons (List.cons_ne_nil w l₁)] using h₁
    simpa [List.getLast_cons (List.cons_ne_nil w (l₁ ++ l₂))] using ih h₁'

private lemma isEdgePath_reverse_exists {X : Type*} {E : X → X → Prop} {w : X → X → ℝ}
    (hsymmE : ∀ u v, E u v → E v u) (hw : ∀ u v, w u v = w v u)
    {x y : X} (l : List X) (hpath : IsEdgePath E x l)
    (hlast : (x :: l).getLast (List.cons_ne_nil _ _) = y) :
    ∃ l' : List X, IsEdgePath E y l' ∧
      (y :: l').getLast (List.cons_ne_nil _ _) = x ∧
      pathWeight w y l' = pathWeight w x l := by
  induction l generalizing x with
  | nil =>
    simp only [List.getLast_singleton] at hlast
    subst hlast
    exact ⟨[], trivial, rfl, rfl⟩
  | cons z l' ih =>
    have hlast' : (z :: l').getLast (List.cons_ne_nil _ _) = y := by
      simpa [List.getLast_cons (List.cons_ne_nil z l')] using hlast
    obtain ⟨lrev, hrev_path, hrev_last, hrev_wt⟩ := ih hpath.2 hlast'
    refine ⟨lrev ++ [x], ?_, ?_, ?_⟩
    · exact isEdgePath_append hrev_path hrev_last ⟨hsymmE x z hpath.1, trivial⟩
    · exact getLast_append_tail lrev [x] hrev_last rfl
    · rw [pathWeight_append w lrev [x] hrev_last, hrev_wt, pathWeight_cons, pathWeight_nil,
        add_zero, hw z x, pathWeight_cons, add_comm]

private lemma exists_isEdgePath_of_reflTransGen {X : Type*} {E : X → X → Prop}
    {x y : X} (h : Relation.ReflTransGen E x y) :
    ∃ l : List X, IsEdgePath E x l ∧ (x :: l).getLast (List.cons_ne_nil _ _) = y := by
  induction h with
  | refl => exact ⟨[], trivial, rfl⟩
  | @tail b c _ hbc ih =>
    obtain ⟨l, hl_path, hl_last⟩ := ih
    refine ⟨l ++ [c], isEdgePath_append hl_path hl_last ⟨hbc, trivial⟩, ?_⟩
    exact getLast_append_tail l [c] hl_last rfl

private def dedupPath {X : Type*} [DecidableEq X] (a : X) : List X → List X
  | [] => []
  | z :: l => if a = z then dedupPath a l else z :: dedupPath z l

private def NoAdjEq {X : Type*} : X → List X → Prop
  | _, [] => True
  | a, z :: l => a ≠ z ∧ NoAdjEq z l

private lemma noAdjEq_dedupPath {X : Type*} [DecidableEq X] (a : X) (l : List X) :
    NoAdjEq a (dedupPath a l) := by
  induction l generalizing a with
  | nil => simp [dedupPath, NoAdjEq]
  | cons z l ih =>
    by_cases haz : a = z
    · simpa [dedupPath, haz] using ih a
    · simp only [dedupPath, haz, ↓reduceIte, NoAdjEq]
      exact ⟨haz, ih z⟩

private lemma getLast_dedupPath {X : Type*} [DecidableEq X] (a : X) (l : List X) :
    (a :: dedupPath a l).getLast (List.cons_ne_nil _ _) =
      (a :: l).getLast (List.cons_ne_nil _ _) := by
  induction l generalizing a with
  | nil => simp [dedupPath]
  | cons z l ih =>
    by_cases haz : a = z
    · subst haz
      simp only [dedupPath, ↓reduceIte]
      rw [ih a]
      exact (List.getLast_cons (List.cons_ne_nil a l)).symm
    · simp only [dedupPath, haz, ↓reduceIte]
      have h1 : (a :: z :: dedupPath z l).getLast (List.cons_ne_nil _ _) =
          (z :: dedupPath z l).getLast (List.cons_ne_nil _ _) :=
        List.getLast_cons (List.cons_ne_nil z (dedupPath z l))
      have h2 : (a :: z :: l).getLast (List.cons_ne_nil _ _) =
          (z :: l).getLast (List.cons_ne_nil _ _) :=
        List.getLast_cons (List.cons_ne_nil z l)
      rw [h1, h2, ih z]

private lemma isEdgePath_dedupPath {X : Type*} [DecidableEq X] {E : X → X → Prop}
    (a : X) (l : List X) (h : IsEdgePath E a l) :
    IsEdgePath E a (dedupPath a l) := by
  induction l generalizing a with
  | nil => simpa [dedupPath] using h
  | cons z l ih =>
    by_cases haz : a = z
    · subst haz
      simp only [dedupPath, ↓reduceIte]
      exact ih a h.2
    · simp only [dedupPath, haz, ↓reduceIte]
      exact ⟨h.1, ih z h.2⟩

private lemma pathWeight_dedupPath {X : Type*} [DecidableEq X] {w : X → X → ℝ}
    (hwself : ∀ u, w u u = 0) (a : X) (l : List X) :
    pathWeight w a (dedupPath a l) = pathWeight w a l := by
  induction l generalizing a with
  | nil => simp [dedupPath]
  | cons z l ih =>
    by_cases haz : a = z
    · subst haz
      simp only [dedupPath, ↓reduceIte, pathWeight_cons, hwself a, zero_add]
      exact ih a
    · simp only [dedupPath, haz, ↓reduceIte, pathWeight_cons]
      rw [ih z]

private noncomputable def listsUpTo {α : Type*} [DecidableEq α]
    (s : Finset α) : ℕ → Finset (List α)
  | 0 => {[]}
  | n + 1 => insert [] (s.biUnion fun a ↦ (listsUpTo s n).image (a :: ·))

private lemma mem_listsUpTo {α : Type*} [DecidableEq α] (s : Finset α) (n : ℕ)
    (hs : ∀ a, a ∈ s) (l : List α) :
    l ∈ listsUpTo s n ↔ l.length ≤ n := by
  induction n generalizing l with
  | zero => simp [listsUpTo]
  | succ n ih =>
    cases l with
    | nil => simp [listsUpTo]
    | cons a l' =>
      simp [listsUpTo, ih, hs a]

private lemma dist_getLast_le_pathWeight {X : Type*} [PseudoMetricSpace X]
    (x : X) (l : List X) :
    dist x ((x :: l).getLast (List.cons_ne_nil _ _)) ≤ pathWeight dist x l := by
  induction l generalizing x with
  | nil => simp
  | cons z l ih =>
    have hlast : (x :: z :: l).getLast (List.cons_ne_nil _ _) =
        (z :: l).getLast (List.cons_ne_nil _ _) :=
      List.getLast_cons (List.cons_ne_nil z l)
    rw [hlast, pathWeight_cons]
    exact (dist_triangle x z _).trans (add_le_add le_rfl (ih z))

/-! ### Metric Realization of Finite-Alphabet Metric Frames -/

private lemma exists_metricSpace_of_metrFrame_empty {X : Type*} {A : Set ℝ}
    (hA : A = ∅) (R : A → X → X → Prop) :
    ∃ m : MetricSpace X,
      (∀ (r : A) (x y : X), R r x y ↔ @dist X m.toDist x y < r.val) ∧
        ∃ δ > 0, ∀ x y : X, x ≠ y → δ ≤ @dist X m.toDist x y := by
  classical
  let d : X → X → ℝ := fun x y ↦ if x = y then 0 else 1
  have hd_self : ∀ x, d x x = 0 := fun x ↦ by simp [d]
  have hd_comm : ∀ x y, d x y = d y x := fun x y ↦ by
    by_cases h : x = y <;> simp [d, h, eq_comm]
  have hd_tri : ∀ x y z, d x z ≤ d x y + d y z := fun x y z ↦ by
    by_cases h1 : x = z <;> by_cases h2 : x = y <;> by_cases h3 : y = z <;> simp_all [d]
  have hd_eq : ∀ {x y}, d x y = 0 → x = y := fun {x y} h ↦ by
    by_contra hne
    simp [d, hne] at h
  let pm : PseudoMetricSpace X :=
    { dist := d
      dist_self := hd_self
      dist_comm := hd_comm
      dist_triangle := hd_tri
      edist := fun x y ↦ ENNReal.ofReal (d x y)
      edist_dist := fun _ _ ↦ rfl
      toUniformSpace := UniformSpace.ofDist d hd_self hd_comm hd_tri
      uniformity_dist := rfl
      toBornology := Bornology.ofDist d hd_comm hd_tri
      cobounded_sets := rfl }
  let m : MetricSpace X :=
    { toPseudoMetricSpace := pm
      eq_of_dist_eq_zero := @hd_eq }
  refine ⟨m, ?_, 1, one_pos, ?_⟩
  · intro r
    exfalso
    have hr : (r : ℝ) ∈ (∅ : Set ℝ) := hA ▸ r.2
    exact hr
  · intro x y hne
    change (1 : ℝ) ≤ d x y
    simp [d, hne]

private lemma exists_metricSpace_of_metrFrame_nonempty {X : Type*} {A : Set ℝ}
    (hAfin : A.Finite) (hAne : A.Nonempty) (hpos : ∀ r ∈ A, 0 < r)
    (R : A → X → X → Prop)
    (hsymm : ∀ r x y, R r x y → R r y x)
    (htri : ∀ (l : List A) (r : A), (l.map Subtype.val).sum ≤ r.val →
      ∀ x y, RelListAux R l x y → R r x y)
    (hconn : ∀ x y : X, Relation.ReflTransGen (fun u v ↦ ∃ r : A, R r u v) x y) :
    ∃ m : MetricSpace X,
      (∀ (r : A) (x y : X), R r x y ↔ @dist X m.toDist x y < r.val) ∧
        ∃ δ > 0, ∀ x y : X, x ≠ y → δ ≤ @dist X m.toDist x y := by
  classical
  let F : Finset ℝ := hAfin.toFinset
  have hFne : F.Nonempty := hAfin.toFinset_nonempty.2 hAne
  let FA : Finset A := F.attach.image fun x ↦ ⟨x.1, hAfin.mem_toFinset.1 x.2⟩
  have hFA_all : ∀ r : A, r ∈ FA := fun r ↦
    Finset.mem_image.2 ⟨⟨r.1, hAfin.mem_toFinset.2 r.2⟩, Finset.mem_attach _ _, rfl⟩
  let minA : ℝ := F.min' hFne
  let maxA : ℝ := F.max' hFne
  have hminA_mem : minA ∈ A := hAfin.mem_toFinset.1 (F.min'_mem hFne)
  have hmaxA_mem : maxA ∈ A := hAfin.mem_toFinset.1 (F.max'_mem hFne)
  have hminA_pos : 0 < minA := hpos minA hminA_mem
  have hminA_le : ∀ r : A, minA ≤ r.val := fun r ↦
    F.min'_le r.1 (hAfin.mem_toFinset.2 r.2)
  have hle_maxA : ∀ r : A, r.val ≤ maxA := fun r ↦
    F.le_max' r.1 (hAfin.mem_toFinset.2 r.2)
  have hmin_le_max : minA ≤ maxA := F.min'_le maxA (F.max'_mem hFne)
  let k : ℝ := (maxA + 1) / minA
  have hk_gt_one : 1 < k := by
    rw [one_lt_div hminA_pos]
    linarith
  have hk2_pos : 0 < 2 * k := by linarith
  have hk2_gt_two : 2 < 2 * k := by linarith
  let N : ℕ := Nat.ceil (2 * k)
  have hN_gt_two : 2 < N := Nat.lt_ceil.2 hk2_gt_two
  have hN_pos : 0 < N := by omega
  let Sfin : Finset ℝ :=
    (((listsUpTo FA (N - 1)) ×ˢ FA).image
      (fun p ↦ (p.1.map Subtype.val).sum - p.2.1)).filter (0 < ·)
  let Tfin : Finset ℝ := Sfin ∪ F
  have hTne : Tfin.Nonempty := Finset.Nonempty.inr hFne
  let mT : ℝ := Tfin.min' hTne
  have hmT_pos : 0 < mT := by
    have hmT_mem : mT ∈ Tfin := Tfin.min'_mem hTne
    rcases Finset.mem_union.1 hmT_mem with hS | hF
    · exact (Finset.mem_filter.1 hS).2
    · exact hpos mT (hAfin.mem_toFinset.1 hF)
  have hmT_le_minA : mT ≤ minA :=
    Tfin.min'_le minA (Finset.mem_union_right _ (hAfin.mem_toFinset.2 hminA_mem))
  let ε : ℝ := mT / (2 * k)
  have hε_pos : 0 < ε := div_pos hmT_pos hk2_pos
  have hε_mul : 2 * k * ε = mT := mul_div_cancel₀ mT hk2_pos.ne'
  have hε_lt_half : ε < minA / 2 := by
    have h1 : mT / (2 * k) ≤ minA / (2 * k) :=
      div_le_div_of_nonneg_right hmT_le_minA hk2_pos.le
    have h2 : minA / (2 * k) < minA / 2 :=
      div_lt_div_of_pos_left hminA_pos zero_lt_two hk2_gt_two
    exact h1.trans_lt h2
  have hmin_sub_ε_pos : 0 < minA - ε := by linarith
  let R_union : X → X → Prop := fun u v ↦ ∃ r : A, R r u v
  have hR_union_symm : ∀ u v, R_union u v → R_union v u := by
    rintro u v ⟨r, hr⟩
    exact ⟨r, hsymm r u v hr⟩
  let E_ab : X → X → Finset A := fun a b ↦ FA.filter (fun r ↦ R r a b)
  have hE_ab_eq : ∀ a b, E_ab a b = E_ab b a := by
    intro a b
    ext r
    simp only [E_ab, Finset.mem_filter]
    exact and_congr_right fun _ ↦ ⟨hsymm r a b, hsymm r b a⟩
  have hE_ab_nonempty : ∀ a b, (E_ab a b).Nonempty ↔ R_union a b := by
    intro a b
    constructor
    · rintro ⟨r, hr⟩
      exact ⟨r, (Finset.mem_filter.1 hr).2⟩
    · rintro ⟨r, hr⟩
      exact ⟨r, Finset.mem_filter.2 ⟨hFA_all r, hr⟩⟩
  let edgeIdxR : X → X → ℝ := fun a b ↦
    if h : (E_ab a b).Nonempty then ((E_ab a b).image Subtype.val).min' (h.image _) else 0
  have hedgeIdxR_comm : ∀ a b, edgeIdxR a b = edgeIdxR b a := by
    intro a b
    simp only [edgeIdxR, hE_ab_eq a b]
  have hedgeIdxR_spec : ∀ {a b}, R_union a b →
      (∃ r : A, R r a b ∧ r.val = edgeIdxR a b) ∧ (∀ r : A, R r a b → edgeIdxR a b ≤ r.val) := by
    intro a b hab
    have hne : (E_ab a b).Nonempty := (hE_ab_nonempty a b).2 hab
    have himg : ((E_ab a b).image Subtype.val).Nonempty := hne.image _
    have hmin_mem : edgeIdxR a b ∈ (E_ab a b).image Subtype.val := by
      simp only [edgeIdxR, hne, ↓reduceDIte]
      exact Finset.min'_mem _ himg
    obtain ⟨r₀, hr₀_mem, hr₀_eq⟩ := Finset.mem_image.1 hmin_mem
    refine ⟨⟨r₀, (Finset.mem_filter.1 hr₀_mem).2, hr₀_eq⟩, fun r hr ↦ ?_⟩
    simp only [edgeIdxR, hne, ↓reduceDIte]
    exact Finset.min'_le _ r.1 (Finset.mem_image.2 ⟨r, Finset.mem_filter.2 ⟨hFA_all r, hr⟩, rfl⟩)
  let edgeWeight : X → X → ℝ := fun a b ↦
    if a = b then 0 else if (E_ab a b).Nonempty then edgeIdxR a b - ε else 0
  have hedgeWeight_self : ∀ a, edgeWeight a a = 0 := fun a ↦ by simp [edgeWeight]
  have hedgeWeight_comm : ∀ a b, edgeWeight a b = edgeWeight b a := by
    intro a b
    by_cases hab : a = b
    · subst hab; rfl
    · have hba : b ≠ a := Ne.symm hab
      simp only [edgeWeight, hab, hba, ↓reduceIte, hE_ab_eq a b, hedgeIdxR_comm a b]
  have hedgeWeight_ge : ∀ {a b}, a ≠ b → R_union a b → minA - ε ≤ edgeWeight a b := by
    intro a b hab hR
    have hne : (E_ab a b).Nonempty := (hE_ab_nonempty a b).2 hR
    obtain ⟨⟨r₀, _, hr₀⟩, _⟩ := hedgeIdxR_spec hR
    simp only [edgeWeight, hab, hne, ↓reduceIte]
    linarith [hminA_le r₀]
  have hedgeWeight_nonneg : ∀ a b, 0 ≤ edgeWeight a b := by
    intro a b
    by_cases hab : a = b
    · simp [edgeWeight, hab]
    · by_cases hne : (E_ab a b).Nonempty
      · exact hmin_sub_ε_pos.le.trans (hedgeWeight_ge hab ((hE_ab_nonempty a b).1 hne))
      · simp [edgeWeight, hab, hne]
  let P : X → X → Set ℝ := fun a b ↦
    {t : ℝ | ∃ l : List X, IsEdgePath R_union a l ∧
      (a :: l).getLast (List.cons_ne_nil _ _) = b ∧ pathWeight edgeWeight a l = t}
  have hP_ne : ∀ a b, (P a b).Nonempty := by
    intro a b
    obtain ⟨l, hl_path, hl_last⟩ := exists_isEdgePath_of_reflTransGen (hconn a b)
    exact ⟨pathWeight edgeWeight a l, l, hl_path, hl_last, rfl⟩
  have hP_bdd : ∀ a b, BddBelow (P a b) := by
    intro a b
    exact ⟨0, fun t ⟨l, _, _, ht⟩ ↦ ht ▸ pathWeight_nonneg hedgeWeight_nonneg a l⟩
  let d : X → X → ℝ := fun a b ↦ sInf (P a b)
  have hd_nonneg : ∀ a b, 0 ≤ d a b := fun a b ↦
    le_csInf (hP_ne a b) (fun t ⟨l, _, _, ht⟩ ↦ ht ▸ pathWeight_nonneg hedgeWeight_nonneg a l)
  have hd_self : ∀ a, d a a = 0 := by
    intro a
    apply le_antisymm _ (hd_nonneg a a)
    exact csInf_le (hP_bdd a a) ⟨[], trivial, rfl, rfl⟩
  have hd_comm : ∀ a b, d a b = d b a := by
    intro a b
    have hset : P a b = P b a := by
      ext t
      constructor <;> rintro ⟨l, hp, hl, ht⟩
      · obtain ⟨l', hp', hl', hw'⟩ :=
          isEdgePath_reverse_exists hR_union_symm hedgeWeight_comm l hp hl
        exact ⟨l', hp', hl', hw'.trans ht⟩
      · obtain ⟨l', hp', hl', hw'⟩ :=
          isEdgePath_reverse_exists hR_union_symm hedgeWeight_comm l hp hl
        exact ⟨l', hp', hl', hw'.trans ht⟩
    simp only [d, hset]
  have hd_tri : ∀ a b c, d a c ≤ d a b + d b c := by
    intro a b c
    have h1 : ∀ t₁ ∈ P a b, d a c - t₁ ≤ d b c := by
      intro t₁ ⟨l₁, hp₁, hl₁, ht₁⟩
      apply le_csInf (hP_ne b c)
      rintro t₂ ⟨l₂, hp₂, hl₂, ht₂⟩
      have hmem : t₁ + t₂ ∈ P a c :=
        ⟨l₁ ++ l₂, isEdgePath_append hp₁ hl₁ hp₂, getLast_append_tail l₁ l₂ hl₁ hl₂,
          by rw [pathWeight_append edgeWeight l₁ l₂ hl₁, ht₁, ht₂]⟩
      linarith [csInf_le (hP_bdd a c) hmem]
    have h2 : d a c - d b c ≤ d a b := by
      apply le_csInf (hP_ne a b)
      intro t₁ ht₁
      linarith [h1 t₁ ht₁]
    linarith
  have hd_lower : ∀ a b, a ≠ b → minA - ε ≤ d a b := by
    intro a b hab
    apply le_csInf (hP_ne a b)
    rintro t ⟨l, hp, hl, ht⟩
    rw [← ht]
    clear ht t
    induction l generalizing a with
    | nil =>
      simp only [List.getLast_singleton] at hl
      exact False.elim (hab hl)
    | cons z l ih =>
      have hl' : (z :: l).getLast (List.cons_ne_nil _ _) = b := by
        simpa [List.getLast_cons (List.cons_ne_nil z l)] using hl
      rw [pathWeight_cons]
      by_cases haz : a = z
      · have hzb : z ≠ b := by rwa [← haz]
        have hrec := ih z hzb hp.2 hl'
        linarith [hedgeWeight_nonneg a z]
      · have hstep := hedgeWeight_ge haz hp.1
        linarith [pathWeight_nonneg hedgeWeight_nonneg z l]
  have hd_eq : ∀ {a b}, d a b = 0 → a = b := by
    intro a b hd0
    by_contra hab
    linarith [hd_lower a b hab]
  let pm : PseudoMetricSpace X :=
    { dist := d
      dist_self := hd_self
      dist_comm := hd_comm
      dist_triangle := hd_tri
      edist := fun x y ↦ ENNReal.ofReal (d x y)
      edist_dist := fun _ _ ↦ rfl
      toUniformSpace := UniformSpace.ofDist d hd_self hd_comm hd_tri
      uniformity_dist := rfl
      toBornology := Bornology.ofDist d hd_comm hd_tri
      cobounded_sets := rfl }
  let m : MetricSpace X :=
    { toPseudoMetricSpace := pm
      eq_of_dist_eq_zero := @hd_eq }
  refine ⟨m, ?_, minA - ε, hmin_sub_ε_pos, hd_lower⟩
  intro r a b
  constructor
  · intro hr
    change d a b < r.val
    by_cases hab : a = b
    · subst hab
      rw [hd_self]
      exact hpos r.1 r.2
    · have hne : (E_ab a b).Nonempty := (hE_ab_nonempty a b).2 ⟨r, hr⟩
      have hmem : edgeWeight a b ∈ P a b :=
        ⟨[b], ⟨⟨r, hr⟩, trivial⟩, rfl, by simp [pathWeight]⟩
      have hle : d a b ≤ edgeWeight a b := csInf_le (hP_bdd a b) hmem
      have hle_idx : edgeIdxR a b ≤ r.val := (hedgeIdxR_spec ⟨r, hr⟩).2 r hr
      have hw_lt : edgeWeight a b < r.val := by
        simp only [edgeWeight, hab, hne, ↓reduceIte]
        linarith
      exact hle.trans_lt hw_lt
  · intro hd_lt
    change d a b < r.val at hd_lt
    obtain ⟨t, ⟨l, hp, hl, ht⟩, ht_lt⟩ := (csInf_lt_iff (hP_bdd a b) (hP_ne a b)).1 hd_lt
    rw [← ht] at ht_lt
    let l' := dedupPath a l
    have hp' : IsEdgePath R_union a l' := isEdgePath_dedupPath a l hp
    have hl' : (a :: l').getLast (List.cons_ne_nil _ _) = b := by
      rw [getLast_dedupPath, hl]
    have hnd' : NoAdjEq a l' := noAdjEq_dedupPath a l
    have hw' : pathWeight edgeWeight a l' < r.val := by
      rwa [pathWeight_dedupPath hedgeWeight_self]
    have hex_rs : ∀ {u : X} (ls : List X),
        IsEdgePath R_union u ls → NoAdjEq u ls →
        ∃ rs : List A, rs.length = ls.length ∧
          RelListAux R rs u ((u :: ls).getLast (List.cons_ne_nil _ _)) ∧
          pathWeight edgeWeight u ls =
            (rs.map Subtype.val).sum - (rs.length : ℝ) * ε := by
      intro u ls hps hnds
      induction ls generalizing u with
      | nil => exact ⟨[], rfl, rfl, by simp⟩
      | cons z ls ih =>
        obtain ⟨rs'', hlen'', hrel'', hwt''⟩ := ih hps.2 hnds.2
        obtain ⟨⟨r₀, hr₀_rel, hr₀_eq⟩, _⟩ := hedgeIdxR_spec hps.1
        have hne_uz : (E_ab u z).Nonempty := (hE_ab_nonempty u z).2 hps.1
        have hw_step : edgeWeight u z = r₀.val - ε := by
          simp [edgeWeight, hnds.1, hne_uz, hr₀_eq]
        refine ⟨r₀ :: rs'', by simp [hlen''], ?_, ?_⟩
        · rw [List.getLast_cons (List.cons_ne_nil z ls)]
          exact ⟨z, hr₀_rel, hrel''⟩
        · rw [pathWeight_cons, hw_step, hwt'']
          simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
          ring
    obtain ⟨rs, _, hrel_rs, hwt_rs⟩ := hex_rs l' hp' hnd'
    rw [hl'] at hrel_rs
    rw [hwt_rs] at hw'
    have hsum_ge_len_aux : ∀ rs' : List A, (rs'.length : ℝ) * minA ≤ (rs'.map Subtype.val).sum := by
      intro rs'
      induction rs' with
      | nil => simp
      | cons x xs ihxs =>
        simp only [List.length_cons, Nat.cast_add, Nat.cast_one, List.map_cons, List.sum_cons]
        linarith [hminA_le x]
    have hsum_ge_len : (rs.length : ℝ) * minA ≤ (rs.map Subtype.val).sum := hsum_ge_len_aux rs
    have hlen_lt_2k : (rs.length : ℝ) < 2 * k := by
      by_cases hlen0 : rs.length = 0
      · simpa [hlen0] using hk2_pos
      · have hm_pos : (0 : ℝ) < rs.length := Nat.cast_pos.2 (Nat.pos_of_ne_zero hlen0)
        have hstep1 : (rs.length : ℝ) * (minA / 2) < (rs.length : ℝ) * (minA - ε) :=
          mul_lt_mul_of_pos_left (by linarith) hm_pos
        have hstep2 : (rs.length : ℝ) * (minA - ε) < maxA := by
          have hr_max : r.val ≤ maxA := hle_maxA r
          linarith
        have hstep3 : (rs.length : ℝ) * (minA / 2) < maxA := hstep1.trans hstep2
        have hstep4 : (rs.length : ℝ) < 2 * maxA / minA := by
          rw [lt_div_iff₀ hminA_pos]
          linarith
        have hstep5 : 2 * maxA / minA < 2 * k := by
          have hnum : 2 * maxA < 2 * (maxA + 1) := by linarith
          calc 2 * maxA / minA < 2 * (maxA + 1) / minA := div_lt_div_of_pos_right hnum hminA_pos
            _ = 2 * k := by simp [k]; ring
        exact hstep4.trans hstep5
    have hsum_le : (rs.map Subtype.val).sum ≤ r.val := by
      by_contra hnot
      rw [not_le] at hnot
      have hrs_len_le : rs.length ≤ N - 1 := by
        have hlt_N : rs.length < N := Nat.lt_ceil.2 hlen_lt_2k
        omega
      have hmem_S : (rs.map Subtype.val).sum - r.val ∈ Sfin := by
        simp only [Sfin, Finset.mem_filter, Finset.mem_image, Finset.mem_product, Prod.exists]
        refine ⟨⟨rs, r, ⟨(mem_listsUpTo FA (N - 1) hFA_all rs).2 hrs_len_le, hFA_all r⟩, rfl⟩,
          sub_pos.2 hnot⟩
      have hmT_le : mT ≤ (rs.map Subtype.val).sum - r.val :=
        Tfin.min'_le _ (Finset.mem_union_left _ hmem_S)
      have hlen_eps : (rs.length : ℝ) * ε < 2 * k * ε :=
        mul_lt_mul_of_pos_right hlen_lt_2k hε_pos
      linarith
    exact htri rs r hsum_le a b hrel_rs

/-- A finite-alphabet point-generated metric frame `(X, R)` is realized as the open-ball frame
of a metric space `(X, d)` with a positive uniform lower bound on distances between distinct
points. -/
theorem exists_metricSpace_of_metrFrame {X : Type*} {A : Set ℝ}
    (hAfin : A.Finite) (hpos : ∀ r ∈ A, 0 < r)
    (R : A → X → X → Prop)
    (hrefl : ∀ r x, R r x x)
    (hsymm : ∀ r x y, R r x y → R r y x)
    (htri : ∀ (l : List A) (r : A), (l.map Subtype.val).sum ≤ r.val →
      ∀ x y, RelListAux R l x y → R r x y)
    (hconn : ∀ x y : X, Relation.ReflTransGen (fun u v ↦ ∃ r : A, R r u v) x y) :
    ∃ m : MetricSpace X,
      (∀ (r : A) (x y : X), R r x y ↔ @dist X m.toDist x y < r.val) ∧
        ∃ δ > 0, ∀ x y : X, x ≠ y → δ ≤ @dist X m.toDist x y := by
  rcases A.eq_empty_or_nonempty with hAempty | hAne
  · exact exists_metricSpace_of_metrFrame_empty hAempty R
  · have htri' : ∀ (l : List A) (r : A), (l.map Subtype.val).sum ≤ r.val →
        ∀ x y, RelListAux R l x y → R r x y := fun l r hs x y hl ↦ by
      cases l with
      | nil =>
        simp only [relListAux_nil] at hl
        subst hl
        exact hrefl r x
      | cons _ _ => exact htri _ r hs x y hl
    exact exists_metricSpace_of_metrFrame_nonempty hAfin hAne hpos R hsymm htri' hconn

/-- When the underlying carrier `X` is nontrivial, the realization metric of a finite-alphabet
point-generated metric frame has strictly positive infimum over distances between distinct
points. -/
theorem exists_metricSpace_of_metrFrame_nontrivial {X : Type*} [Nontrivial X] {A : Set ℝ}
    (hAfin : A.Finite) (hpos : ∀ r ∈ A, 0 < r)
    (R : A → X → X → Prop)
    (hrefl : ∀ r x, R r x x)
    (hsymm : ∀ r x y, R r x y → R r y x)
    (htri : ∀ (l : List A) (r : A), (l.map Subtype.val).sum ≤ r.val →
      ∀ x y, RelListAux R l x y → R r x y)
    (hconn : ∀ x y : X, Relation.ReflTransGen (fun u v ↦ ∃ r : A, R r u v) x y) :
    ∃ m : MetricSpace X,
      (∀ (r : A) (x y : X), R r x y ↔ @dist X m.toDist x y < r.val) ∧
        0 < sInf {t : ℝ | ∃ x y : X, x ≠ y ∧ @dist X m.toDist x y = t} := by
  obtain ⟨m, hmR, δ, hδpos, hδ⟩ :=
    exists_metricSpace_of_metrFrame hAfin hpos R hrefl hsymm htri hconn
  refine ⟨m, hmR, ?_⟩
  obtain ⟨x₀, y₀, hne₀⟩ := exists_pair_ne X
  have hne : ({t : ℝ | ∃ x y : X, x ≠ y ∧ @dist X m.toDist x y = t}).Nonempty :=
    ⟨@dist X m.toDist x₀ y₀, x₀, y₀, hne₀, rfl⟩
  have hle : δ ≤ sInf {t : ℝ | ∃ x y : X, x ≠ y ∧ @dist X m.toDist x y = t} := by
    apply le_csInf hne
    rintro t ⟨x, y, hxy, rfl⟩
    exact hδ x y hxy
  exact hδpos.trans_le hle

/-! ### Jump Weights, Jump Distance, and Topological Equivalence -/

/-- Edge weight induced by a jump system `(E, J)` on a space with `dist`: takes `J x y` when
`(x, y) ∈ E` and `J x y < dist x y`, and `dist x y` otherwise. -/
noncomputable def jumpWeight {X : Type*} [Dist X] (E : X → X → Prop) (J : X → X → ℝ)
    (x y : X) : ℝ :=
  @ite _ (E x y ∧ J x y < dist x y) (Classical.propDecidable _) (J x y) (dist x y)

/-- Definitional unfolding of `MetricModalLogic.jumpWeight`. -/
lemma jumpWeight_def {X : Type*} [Dist X] (E : X → X → Prop) (J : X → X → ℝ) (x y : X) :
    jumpWeight E J x y =
      @ite _ (E x y ∧ J x y < dist x y) (Classical.propDecidable _) (J x y) (dist x y) := rfl

/-- When `(x, y)` is a jump edge with `J x y < dist x y`, `jumpWeight E J x y` equals `J x y`. -/
lemma jumpWeight_of_lt {X : Type*} [Dist X] {E : X → X → Prop} {J : X → X → ℝ} {x y : X}
    (hE : E x y) (hJ : J x y < dist x y) : jumpWeight E J x y = J x y := by
  simp [jumpWeight_def, hE, hJ]

/-- When `(x, y)` is not an improving jump edge, `jumpWeight E J x y` equals `dist x y`. -/
lemma jumpWeight_of_not {X : Type*} [Dist X] {E : X → X → Prop} {J : X → X → ℝ} {x y : X}
    (h : ¬ (E x y ∧ J x y < dist x y)) : jumpWeight E J x y = dist x y := by
  simp [jumpWeight_def, h]

/-- When `¬ E x y`, `jumpWeight E J x y` equals `dist x y`. -/
lemma jumpWeight_of_not_edge {X : Type*} [Dist X] {E : X → X → Prop} {J : X → X → ℝ} {x y : X}
    (hE : ¬ E x y) : jumpWeight E J x y = dist x y :=
  jumpWeight_of_not fun h ↦ hE h.1

/-- When `dist x y ≤ J x y`, `jumpWeight E J x y` equals `dist x y`. -/
lemma jumpWeight_of_le {X : Type*} [Dist X] {E : X → X → Prop} {J : X → X → ℝ} {x y : X}
    (hle : dist x y ≤ J x y) : jumpWeight E J x y = dist x y :=
  jumpWeight_of_not fun h ↦ not_lt_of_ge hle h.2

/-- The jump weight never exceeds the original distance. -/
lemma jumpWeight_le_dist {X : Type*} [Dist X] (E : X → X → Prop) (J : X → X → ℝ) (x y : X) :
    jumpWeight E J x y ≤ dist x y := by
  by_cases h : E x y ∧ J x y < dist x y
  · rw [jumpWeight_of_lt h.1 h.2]
    exact h.2.le
  · rw [jumpWeight_of_not h]

/-- On any jump edge `(x, y) ∈ E`, the jump weight is at most `J x y`. -/
lemma jumpWeight_le_of_edge {X : Type*} [Dist X] {E : X → X → Prop} {J : X → X → ℝ}
    {x y : X} (hE : E x y) : jumpWeight E J x y ≤ J x y := by
  by_cases hlt : J x y < dist x y
  · rw [jumpWeight_of_lt hE hlt]
  · rw [jumpWeight_of_not fun h ↦ hlt h.2]
    exact le_of_not_gt hlt

/-- The jump weight is nonnegative whenever jump values on `E` are nonnegative. -/
lemma jumpWeight_nonneg {X : Type*} [PseudoMetricSpace X] {E : X → X → Prop} {J : X → X → ℝ}
    (hJ : ∀ u v, E u v → 0 ≤ J u v) (x y : X) : 0 ≤ jumpWeight E J x y := by
  by_cases h : E x y ∧ J x y < dist x y
  · rw [jumpWeight_of_lt h.1 h.2]
    exact hJ x y h.1
  · rw [jumpWeight_of_not h]
    exact dist_nonneg

/-- Diagonal jump weights vanish when jump values on `E` are nonnegative. -/
@[simp, grind =]
lemma jumpWeight_self {X : Type*} [PseudoMetricSpace X] {E : X → X → Prop} {J : X → X → ℝ}
    (hJ : ∀ u v, E u v → 0 ≤ J u v) (x : X) : jumpWeight E J x x = 0 := by
  by_cases hE : E x x
  · rw [jumpWeight_of_le (by simpa using hJ x x hE), dist_self]
  · rw [jumpWeight_of_not_edge hE, dist_self]

/-- Jump weights are symmetric when `E` and `J` (on `E`) are symmetric. -/
lemma jumpWeight_comm {X : Type*} [PseudoMetricSpace X] {E : X → X → Prop} {J : X → X → ℝ}
    (hsymmE : ∀ u v, E u v → E v u) (hsymmJ : ∀ u v, E u v → J u v = J v u)
    (x y : X) : jumpWeight E J x y = jumpWeight E J y x := by
  by_cases h : E x y ∧ J x y < dist x y
  · have h' : E y x ∧ J y x < dist y x := by
      refine ⟨hsymmE x y h.1, ?_⟩
      rw [← hsymmJ x y h.1, dist_comm]
      exact h.2
    rw [jumpWeight_of_lt h.1 h.2, jumpWeight_of_lt h'.1 h'.2, hsymmJ x y h.1]
  · have h' : ¬ (E y x ∧ J y x < dist y x) := by
      rintro ⟨hyx, hlt⟩
      apply h
      refine ⟨hsymmE y x hyx, ?_⟩
      rw [hsymmJ x y (hsymmE y x hyx), dist_comm]
      exact hlt
    rw [jumpWeight_of_not h, jumpWeight_of_not h', dist_comm]

/-- Infimum shortest-path distance induced by jump system `(E, J)` on a metric space. -/
noncomputable def jumpDist {X : Type*} [Dist X] (E : X → X → Prop) (J : X → X → ℝ)
    (x y : X) : ℝ :=
  sInf {t : ℝ | ∃ l : List X,
    (x :: l).getLast (List.cons_ne_nil _ _) = y ∧ pathWeight (jumpWeight E J) x l = t}

/-- Definitional unfolding of `MetricModalLogic.jumpDist`. -/
lemma jumpDist_def {X : Type*} [Dist X] (E : X → X → Prop) (J : X → X → ℝ) (x y : X) :
    jumpDist E J x y = sInf {t : ℝ | ∃ l : List X,
      (x :: l).getLast (List.cons_ne_nil _ _) = y ∧ pathWeight (jumpWeight E J) x l = t} := rfl

private lemma jumpPathSet_nonempty {X : Type*} [Dist X] (E : X → X → Prop)
    (J : X → X → ℝ) (x y : X) :
    ({t : ℝ | ∃ l : List X,
      (x :: l).getLast (List.cons_ne_nil _ _) = y ∧
        pathWeight (jumpWeight E J) x l = t}).Nonempty :=
  ⟨jumpWeight E J x y, [y], rfl, by simp⟩

private lemma jumpPathSet_bddBelow {X : Type*} [PseudoMetricSpace X] {E : X → X → Prop}
    {J : X → X → ℝ} (hJ : ∀ u v, E u v → 0 ≤ J u v) (x y : X) :
    BddBelow {t : ℝ | ∃ l : List X,
      (x :: l).getLast (List.cons_ne_nil _ _) = y ∧ pathWeight (jumpWeight E J) x l = t} :=
  ⟨0, fun _ ⟨l, _, ht⟩ ↦ ht ▸ pathWeight_nonneg (jumpWeight_nonneg hJ) x l⟩

/-- The jump distance is nonnegative whenever jump values on `E` are nonnegative. -/
lemma jumpDist_nonneg {X : Type*} [PseudoMetricSpace X] {E : X → X → Prop} {J : X → X → ℝ}
    (hJ : ∀ u v, E u v → 0 ≤ J u v) (x y : X) : 0 ≤ jumpDist E J x y := by
  rw [jumpDist_def]
  exact le_csInf (jumpPathSet_nonempty E J x y)
    fun _ ⟨l, _, ht⟩ ↦ ht ▸ pathWeight_nonneg (jumpWeight_nonneg hJ) x l

/-- Self jump distance vanishes whenever jump values on `E` are nonnegative. -/
@[simp, grind =]
lemma jumpDist_self {X : Type*} [PseudoMetricSpace X] {E : X → X → Prop} {J : X → X → ℝ}
    (hJ : ∀ u v, E u v → 0 ≤ J u v) (x : X) : jumpDist E J x x = 0 := by
  apply le_antisymm _ (jumpDist_nonneg hJ x x)
  rw [jumpDist_def]
  exact csInf_le (jumpPathSet_bddBelow hJ x x) ⟨[], rfl, rfl⟩

/-- Symmetry of the jump distance under symmetry of `E` and `J` on `E`. -/
lemma jumpDist_comm {X : Type*} [PseudoMetricSpace X] {E : X → X → Prop} {J : X → X → ℝ}
    (hsymmE : ∀ u v, E u v → E v u) (hsymmJ : ∀ u v, E u v → J u v = J v u)
    (x y : X) : jumpDist E J x y = jumpDist E J y x := by
  simp only [jumpDist_def]
  congr 1
  ext t
  constructor <;> rintro ⟨l, hl, ht⟩
  · obtain ⟨l', _, hl', hw'⟩ :=
      isEdgePath_reverse_exists (E := fun _ _ ↦ True) (fun _ _ _ ↦ trivial)
        (jumpWeight_comm hsymmE hsymmJ) l (by
          clear hl ht t
          induction l generalizing x with
          | nil => trivial
          | cons z l ih => exact ⟨trivial, ih z⟩) hl
    exact ⟨l', hl', hw'.trans ht⟩
  · obtain ⟨l', _, hl', hw'⟩ :=
      isEdgePath_reverse_exists (E := fun _ _ ↦ True) (fun _ _ _ ↦ trivial)
        (jumpWeight_comm hsymmE hsymmJ) l (by
          clear hl ht t
          induction l generalizing y with
          | nil => trivial
          | cons z l ih => exact ⟨trivial, ih z⟩) hl
    exact ⟨l', hl', hw'.trans ht⟩

/-- Triangle inequality for the jump distance when jump values on `E` are nonnegative. -/
lemma jumpDist_triangle {X : Type*} [PseudoMetricSpace X] {E : X → X → Prop} {J : X → X → ℝ}
    (hJ : ∀ u v, E u v → 0 ≤ J u v) (x y z : X) :
    jumpDist E J x z ≤ jumpDist E J x y + jumpDist E J y z := by
  have h1 : ∀ t₁ ∈ {t : ℝ | ∃ l : List X,
      (x :: l).getLast (List.cons_ne_nil _ _) = y ∧ pathWeight (jumpWeight E J) x l = t},
      jumpDist E J x z - t₁ ≤ jumpDist E J y z := by
    rintro t₁ ⟨l₁, hl₁, ht₁⟩
    nth_rw 2 [jumpDist_def]
    apply le_csInf (jumpPathSet_nonempty E J y z)
    rintro t₂ ⟨l₂, hl₂, ht₂⟩
    have hmem : t₁ + t₂ ∈ {t : ℝ | ∃ l : List X,
        (x :: l).getLast (List.cons_ne_nil _ _) = z ∧
          pathWeight (jumpWeight E J) x l = t} :=
      ⟨l₁ ++ l₂, getLast_append_tail l₁ l₂ hl₁ hl₂,
        by rw [pathWeight_append (jumpWeight E J) l₁ l₂ hl₁, ht₁, ht₂]⟩
    have hle : jumpDist E J x z ≤ t₁ + t₂ := csInf_le (jumpPathSet_bddBelow hJ x z) hmem
    linarith
  have h2 : jumpDist E J x z - jumpDist E J y z ≤ jumpDist E J x y := by
    nth_rw 3 [jumpDist_def]
    apply le_csInf (jumpPathSet_nonempty E J x y)
    intro t₁ ht₁
    linarith [h1 t₁ ht₁]
  linarith

/-- The jump distance is bounded above by the original distance. -/
lemma jumpDist_le_dist {X : Type*} [PseudoMetricSpace X] (E : X → X → Prop) (J : X → X → ℝ)
    (x y : X) : jumpDist E J x y ≤ dist x y := by
  rw [jumpDist_def]
  set S : Set ℝ := {t : ℝ | ∃ l : List X,
    (x :: l).getLast (List.cons_ne_nil _ _) = y ∧ pathWeight (jumpWeight E J) x l = t}
  by_cases hbdd : BddBelow S
  · have hmem : jumpWeight E J x y ∈ S := ⟨[y], rfl, by simp⟩
    exact (csInf_le hbdd hmem).trans (jumpWeight_le_dist E J x y)
  · rw [Real.sInf_of_not_bddBelow hbdd]
    exact dist_nonneg

/-- On a jump edge `(x, y) ∈ E` with `0 ≤ J x y`, the jump distance is at most `J x y`. -/
lemma jumpDist_le_of_edge {X : Type*} [Dist X] {E : X → X → Prop} {J : X → X → ℝ}
    {x y : X} (hE : E x y) (hJ : 0 ≤ J x y) : jumpDist E J x y ≤ J x y := by
  rw [jumpDist_def]
  set S : Set ℝ := {t : ℝ | ∃ l : List X,
    (x :: l).getLast (List.cons_ne_nil _ _) = y ∧ pathWeight (jumpWeight E J) x l = t}
  by_cases hbdd : BddBelow S
  · have hmem : jumpWeight E J x y ∈ S := ⟨[y], rfl, by simp⟩
    exact (csInf_le hbdd hmem).trans (jumpWeight_le_of_edge hE)
  · rw [Real.sInf_of_not_bddBelow hbdd]
    exact hJ

private lemma pathWeight_jumpWeight_eq_dist_of_lt {X : Type*} [PseudoMetricSpace X]
    {E : X → X → Prop} {J : X → X → ℝ} {c : ℝ}
    (hc : 0 < c) (hJ : ∀ x y, E x y → c ≤ J x y) {x : X} (l : List X)
    (hlt : pathWeight (jumpWeight E J) x l < c) :
    pathWeight (jumpWeight E J) x l = pathWeight dist x l := by
  have hJ0 : ∀ u v, E u v → 0 ≤ J u v := fun u v huv ↦ hc.le.trans (hJ u v huv)
  induction l generalizing x with
  | nil => simp
  | cons z l ih =>
    rw [pathWeight_cons] at hlt ⊢
    rw [pathWeight_cons]
    have hw_nn := jumpWeight_nonneg hJ0 x z
    have hp_nn := pathWeight_nonneg (jumpWeight_nonneg hJ0) z l
    have hstep_lt : jumpWeight E J x z < c := by linarith
    have htail_lt : pathWeight (jumpWeight E J) z l < c := by linarith
    have hstep_eq : jumpWeight E J x z = dist x z := by
      by_cases h : E x z ∧ J x z < dist x z
      · exfalso
        rw [jumpWeight_of_lt h.1 h.2] at hstep_lt
        exact not_lt_of_ge (hJ x z h.1) hstep_lt
      · exact jumpWeight_of_not h
    rw [hstep_eq, ih htail_lt]

/-- For radii `r ≤ c` below a uniform positive lower bound `c` on `J`, open jump-distance balls
coincide with open original-distance balls. -/
theorem jumpDist_lt_iff_dist_lt_of_le {X : Type*} [PseudoMetricSpace X]
    {E : X → X → Prop} {J : X → X → ℝ} {c : ℝ}
    (hc : 0 < c) (hJ : ∀ x y, E x y → c ≤ J x y)
    {r : ℝ} (hr : r ≤ c) (x y : X) :
    jumpDist E J x y < r ↔ dist x y < r := by
  constructor
  · intro hjd
    have hJ0 : ∀ u v, E u v → 0 ≤ J u v := fun u v huv ↦ hc.le.trans (hJ u v huv)
    rw [jumpDist_def] at hjd
    obtain ⟨t, ⟨l, hl, ht⟩, ht_lt⟩ :=
      (csInf_lt_iff (jumpPathSet_bddBelow hJ0 x y) (jumpPathSet_nonempty E J x y)).1 hjd
    rw [← ht] at ht_lt
    have hlt_c : pathWeight (jumpWeight E J) x l < c := ht_lt.trans_le hr
    have h_eq := pathWeight_jumpWeight_eq_dist_of_lt hc hJ l hlt_c
    have htri := dist_getLast_le_pathWeight x l
    rw [hl, ← h_eq] at htri
    exact htri.trans_lt ht_lt
  · intro hd
    exact (jumpDist_le_dist E J x y).trans_lt hd

/-- Version of `MetricModalLogic.jumpDist_lt_iff_dist_lt_of_le` using `sInf` of jump values as the
threshold. -/
theorem jumpDist_lt_iff_dist_lt_of_sInf {X : Type*} [PseudoMetricSpace X]
    {E : X → X → Prop} {J : X → X → ℝ}
    (hEne : ∃ x y, E x y)
    (hpos : 0 < sInf {t : ℝ | ∃ x y, E x y ∧ J x y = t})
    (hJpos : ∀ x y, E x y → 0 < J x y)
    {r : ℝ} (hr : r ≤ sInf {t : ℝ | ∃ x y, E x y ∧ J x y = t}) (x y : X) :
    jumpDist E J x y < r ↔ dist x y < r := by
  have hS_ne : ({t : ℝ | ∃ x y, E x y ∧ J x y = t}).Nonempty := by
    obtain ⟨x₀, y₀, hxy₀⟩ := hEne
    exact ⟨J x₀ y₀, x₀, y₀, hxy₀, rfl⟩
  have hS_bdd : BddBelow {t : ℝ | ∃ x y, E x y ∧ J x y = t} :=
    ⟨0, fun t ⟨u, v, huv, ht⟩ ↦ ht ▸ (hJpos u v huv).le⟩
  have hle : ∀ u v, E u v → sInf {t : ℝ | ∃ x y, E x y ∧ J x y = t} ≤ J u v :=
    fun u v huv ↦ (csInf_le_iff hS_bdd hS_ne).2 fun b hb ↦ hb ⟨u, v, huv, rfl⟩
  exact jumpDist_lt_iff_dist_lt_of_le hpos hle hr x y

/-- The metric space structure on `X` induced by the jump distance `jumpDist E J` when `E` and `J`
are symmetric and `J` has a uniform positive lower bound on `E`; its underlying topology equals
the original topology on `X`. -/
@[instance_reducible]
noncomputable def jumpMetricSpace {X : Type*} [MetricSpace X]
    (E : X → X → Prop) (J : X → X → ℝ)
    (hsymmE : ∀ x y, E x y → E y x)
    (hsymmJ : ∀ x y, E x y → J x y = J y x)
    (hinf : ∃ c > 0, ∀ x y, E x y → c ≤ J x y) : MetricSpace X :=
  let c := hinf.choose
  have hc : 0 < c := hinf.choose_spec.1
  have hJc : ∀ x y, E x y → c ≤ J x y := hinf.choose_spec.2
  have hJ0 : ∀ u v, E u v → 0 ≤ J u v := fun u v huv ↦ hc.le.trans (hJc u v huv)
  MetricSpace.ofDistTopology (jumpDist E J)
    (jumpDist_self hJ0)
    (jumpDist_comm hsymmE hsymmJ)
    (jumpDist_triangle hJ0)
    (fun s ↦ by
      rw [Metric.isOpen_iff]
      constructor
      · intro hs x hx
        obtain ⟨ε₀, hε₀_pos, hball⟩ := hs x hx
        refine ⟨min ε₀ c, lt_min hε₀_pos hc, fun y hy ↦ hball ?_⟩
        rw [Metric.mem_ball, dist_comm]
        exact ((jumpDist_lt_iff_dist_lt_of_le hc hJc (min_le_right _ _) x y).1 hy).trans_le
          (min_le_left _ _)
      · intro hs x hx
        obtain ⟨ε, hε_pos, hball⟩ := hs x hx
        refine ⟨ε, hε_pos, fun y hy ↦ hball y ?_⟩
        rw [Metric.mem_ball, dist_comm] at hy
        exact (jumpDist_le_dist E J x y).trans_lt hy)
    (fun x y hxy ↦ by
      by_contra hne
      have hd_pos : 0 < dist x y := dist_pos.2 hne
      let r : ℝ := min (dist x y) c
      have hr_pos : 0 < r := lt_min hd_pos hc
      have hjd_lt : jumpDist E J x y < r := by simpa [hxy] using hr_pos
      have hd_lt : dist x y < r :=
        (jumpDist_lt_iff_dist_lt_of_le hc hJc (min_le_right _ _) x y).1 hjd_lt
      exact absurd hd_lt (not_lt_of_ge (min_le_left _ _)))

/-- The distance function of `MetricModalLogic.jumpMetricSpace` is `MetricModalLogic.jumpDist`. -/
@[simp]
lemma jumpMetricSpace_dist {X : Type*} [MetricSpace X]
    (E : X → X → Prop) (J : X → X → ℝ)
    (hsymmE : ∀ x y, E x y → E y x)
    (hsymmJ : ∀ x y, E x y → J x y = J y x)
    (hinf : ∃ c > 0, ∀ x y, E x y → c ≤ J x y) (x y : X) :
    @dist X (jumpMetricSpace E J hsymmE hsymmJ hinf).toDist x y = jumpDist E J x y := rfl

/-- The topology induced by `MetricModalLogic.jumpMetricSpace` equals the original topology on
`X`. -/
lemma jumpMetricSpace_toTopologicalSpace {X : Type*} [MetricSpace X]
    (E : X → X → Prop) (J : X → X → ℝ)
    (hsymmE : ∀ x y, E x y → E y x)
    (hsymmJ : ∀ x y, E x y → J x y = J y x)
    (hinf : ∃ c > 0, ∀ x y, E x y → c ≤ J x y) :
    (jumpMetricSpace E J hsymmE hsymmJ hinf).toUniformSpace.toTopologicalSpace =
      (inferInstance : TopologicalSpace X) := rfl

/-- Connectedness is preserved by passing to `MetricModalLogic.jumpMetricSpace`. -/
theorem connectedSpace_jumpMetricSpace {X : Type*} [MetricSpace X] [ConnectedSpace X]
    (E : X → X → Prop) (J : X → X → ℝ)
    (hsymmE : ∀ x y, E x y → E y x)
    (hsymmJ : ∀ x y, E x y → J x y = J y x)
    (hinf : ∃ c > 0, ∀ x y, E x y → c ≤ J x y) :
    @ConnectedSpace X
      (jumpMetricSpace E J hsymmE hsymmJ hinf).toUniformSpace.toTopologicalSpace := by
  rw [jumpMetricSpace_toTopologicalSpace]
  infer_instance

/-- Compactness is preserved by passing to `MetricModalLogic.jumpMetricSpace`. -/
theorem compactSpace_jumpMetricSpace {X : Type*} [MetricSpace X] [CompactSpace X]
    (E : X → X → Prop) (J : X → X → ℝ)
    (hsymmE : ∀ x y, E x y → E y x)
    (hsymmJ : ∀ x y, E x y → J x y = J y x)
    (hinf : ∃ c > 0, ∀ x y, E x y → c ≤ J x y) :
    @CompactSpace X
      (jumpMetricSpace E J hsymmE hsymmJ hinf).toUniformSpace.toTopologicalSpace := by
  rw [jumpMetricSpace_toTopologicalSpace]
  infer_instance

/-- Version of `MetricModalLogic.jumpMetricSpace` assuming `0 < sInf {t | ∃ x y, E x y ∧ J x y = t}`
together with nonemptiness of `E` and positivity of `J` on `E`. -/
@[instance_reducible]
noncomputable def jumpMetricSpaceOfSInf {X : Type*} [MetricSpace X]
    (E : X → X → Prop) (J : X → X → ℝ)
    (hsymmE : ∀ x y, E x y → E y x)
    (hsymmJ : ∀ x y, E x y → J x y = J y x)
    (hEne : ∃ x y, E x y)
    (hpos : 0 < sInf {t : ℝ | ∃ x y, E x y ∧ J x y = t})
    (hJpos : ∀ x y, E x y → 0 < J x y) : MetricSpace X :=
  have hS_ne : ({t : ℝ | ∃ x y, E x y ∧ J x y = t}).Nonempty := by
    obtain ⟨x₀, y₀, hxy₀⟩ := hEne
    exact ⟨J x₀ y₀, x₀, y₀, hxy₀, rfl⟩
  have hS_bdd : BddBelow {t : ℝ | ∃ x y, E x y ∧ J x y = t} :=
    ⟨0, fun t ⟨u, v, huv, ht⟩ ↦ ht ▸ (hJpos u v huv).le⟩
  jumpMetricSpace E J hsymmE hsymmJ
    ⟨_, hpos, fun u v huv ↦ (csInf_le_iff hS_bdd hS_ne).2 fun b hb ↦ hb ⟨u, v, huv, rfl⟩⟩

/-- The distance function of `MetricModalLogic.jumpMetricSpaceOfSInf` is
`MetricModalLogic.jumpDist`. -/
@[simp]
lemma jumpMetricSpaceOfSInf_dist {X : Type*} [MetricSpace X]
    (E : X → X → Prop) (J : X → X → ℝ)
    (hsymmE : ∀ x y, E x y → E y x)
    (hsymmJ : ∀ x y, E x y → J x y = J y x)
    (hEne : ∃ x y, E x y)
    (hpos : 0 < sInf {t : ℝ | ∃ x y, E x y ∧ J x y = t})
    (hJpos : ∀ x y, E x y → 0 < J x y) (x y : X) :
    @dist X (jumpMetricSpaceOfSInf E J hsymmE hsymmJ hEne hpos hJpos).toDist x y =
      jumpDist E J x y := rfl

/-- The topology induced by `MetricModalLogic.jumpMetricSpaceOfSInf` equals the original topology
on `X`. -/
lemma jumpMetricSpaceOfSInf_toTopologicalSpace {X : Type*} [MetricSpace X]
    (E : X → X → Prop) (J : X → X → ℝ)
    (hsymmE : ∀ x y, E x y → E y x)
    (hsymmJ : ∀ x y, E x y → J x y = J y x)
    (hEne : ∃ x y, E x y)
    (hpos : 0 < sInf {t : ℝ | ∃ x y, E x y ∧ J x y = t})
    (hJpos : ∀ x y, E x y → 0 < J x y) :
    (jumpMetricSpaceOfSInf E J hsymmE hsymmJ hEne hpos hJpos).toUniformSpace.toTopologicalSpace =
      (inferInstance : TopologicalSpace X) := rfl

/-- Connectedness is preserved by passing to `MetricModalLogic.jumpMetricSpaceOfSInf`. -/
theorem connectedSpace_jumpMetricSpaceOfSInf {X : Type*} [MetricSpace X] [ConnectedSpace X]
    (E : X → X → Prop) (J : X → X → ℝ)
    (hsymmE : ∀ x y, E x y → E y x)
    (hsymmJ : ∀ x y, E x y → J x y = J y x)
    (hEne : ∃ x y, E x y)
    (hpos : 0 < sInf {t : ℝ | ∃ x y, E x y ∧ J x y = t})
    (hJpos : ∀ x y, E x y → 0 < J x y) :
    @ConnectedSpace X
      (jumpMetricSpaceOfSInf E J hsymmE hsymmJ hEne hpos
        hJpos).toUniformSpace.toTopologicalSpace := by
  rw [jumpMetricSpaceOfSInf_toTopologicalSpace]
  infer_instance

/-- Compactness is preserved by passing to `MetricModalLogic.jumpMetricSpaceOfSInf`. -/
theorem compactSpace_jumpMetricSpaceOfSInf {X : Type*} [MetricSpace X] [CompactSpace X]
    (E : X → X → Prop) (J : X → X → ℝ)
    (hsymmE : ∀ x y, E x y → E y x)
    (hsymmJ : ∀ x y, E x y → J x y = J y x)
    (hEne : ∃ x y, E x y)
    (hpos : 0 < sInf {t : ℝ | ∃ x y, E x y ∧ J x y = t})
    (hJpos : ∀ x y, E x y → 0 < J x y) :
    @CompactSpace X
      (jumpMetricSpaceOfSInf E J hsymmE hsymmJ hEne hpos
        hJpos).toUniformSpace.toTopologicalSpace := by
  rw [jumpMetricSpaceOfSInf_toTopologicalSpace]
  infer_instance

private lemma pathWeight_lt_one_cases {X : Type*} [PseudoMetricSpace X]
    {E : X → X → Prop} {J : X → X → ℝ}
    (hJ : ∀ u v, E u v → (1 / 2 : ℝ) < J u v) :
    ∀ (x : X) (l : List X),
      pathWeight (jumpWeight E J) x l < 1 →
      dist x ((x :: l).getLast (List.cons_ne_nil _ _)) ≤ pathWeight (jumpWeight E J) x l ∨
        ∃ u v : X, E u v ∧ J u v < dist u v ∧
          dist x u + J u v + dist v ((x :: l).getLast (List.cons_ne_nil _ _)) ≤
            pathWeight (jumpWeight E J) x l := by
  have hJ0 : ∀ u v, E u v → 0 ≤ J u v := fun u v huv ↦ by linarith [hJ u v huv]
  intro x l hlt
  induction l generalizing x with
  | nil =>
    left
    simp
  | cons z l ih =>
    have hlast : (x :: z :: l).getLast (List.cons_ne_nil _ _) =
        (z :: l).getLast (List.cons_ne_nil _ _) :=
      List.getLast_cons (List.cons_ne_nil z l)
    rw [pathWeight_cons] at hlt ⊢
    rw [hlast]
    have hw_nn := jumpWeight_nonneg hJ0 x z
    have htail_lt : pathWeight (jumpWeight E J) z l < 1 := by linarith
    rcases ih z htail_lt with htail_le | ⟨u, v, huvE, huvlt, huv_le⟩
    · by_cases hstep : E x z ∧ J x z < dist x z
      · right
        refine ⟨x, z, hstep.1, hstep.2, ?_⟩
        rw [jumpWeight_of_lt hstep.1 hstep.2, dist_self, zero_add]
        linarith
      · left
        rw [jumpWeight_of_not hstep]
        exact (dist_triangle x z _).trans (add_le_add le_rfl htail_le)
    · by_cases hstep : E x z ∧ J x z < dist x z
      · exfalso
        have h1 : (1 / 2 : ℝ) < jumpWeight E J x z := by
          rw [jumpWeight_of_lt hstep.1 hstep.2]
          exact hJ x z hstep.1
        have h2 : (1 / 2 : ℝ) < pathWeight (jumpWeight E J) z l := by
          have hzu : 0 ≤ dist z u := dist_nonneg
          have hvy : 0 ≤ dist v ((z :: l).getLast (List.cons_ne_nil _ _)) := dist_nonneg
          linarith [hJ u v huvE]
        linarith
      · right
        refine ⟨u, v, huvE, huvlt, ?_⟩
        rw [jumpWeight_of_not hstep]
        linarith [dist_triangle x z u]

/-- At-most-one-jump path decomposition: if every jump exceeds `1 / 2` and `jumpDist E J x y < 1`,
then either `dist x y < 1`, or there is a single improving jump `(u, v) ∈ E` such that
`dist x u + J u v + dist v y < 1`. -/
theorem jumpDist_lt_one_cases {X : Type*} [MetricSpace X]
    {E : X → X → Prop} {J : X → X → ℝ}
    (hJ : ∀ x y, E x y → (1 / 2 : ℝ) < J x y) {x y : X}
    (hdist : jumpDist E J x y < 1) :
    dist x y < 1 ∨
      ∃ u v : X, E u v ∧ J u v < dist u v ∧ dist x u + J u v + dist v y < 1 := by
  have hJ0 : ∀ u v, E u v → 0 ≤ J u v := fun u v huv ↦ by linarith [hJ u v huv]
  rw [jumpDist_def] at hdist
  obtain ⟨t, ⟨l, hl, ht⟩, ht_lt⟩ :=
    (csInf_lt_iff (jumpPathSet_bddBelow hJ0 x y) (jumpPathSet_nonempty E J x y)).1 hdist
  rw [← ht] at ht_lt
  rcases pathWeight_lt_one_cases hJ x l ht_lt with hno | ⟨u, v, huvE, huvlt, hle⟩
  · left
    rw [hl] at hno
    exact hno.trans_lt ht_lt
  · right
    rw [hl] at hle
    exact ⟨u, v, huvE, huvlt, hle.trans_lt ht_lt⟩

end MetricModalLogic
