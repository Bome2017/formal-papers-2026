module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mateus de Oliveira Oliveira, Sam Urmian,
   "TreeWidzard: An Engine for Width-Based Dynamic Programming and Automated Theorem Proving",
   arXiv:2605.09732 (v1), https://arxiv.org/abs/2605.09732. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.Enumerative.Bell
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.List.Lex
public import Mathlib.Order.Partition.Finpartition
public import Papers.arxiv_2605_09732.ATPSymmetryPruning

import PaperLib.Combinatorics.Enumerative.Twelvefold

/-!
# Example DP-Core: `ChromaticNumber_AtMost`

This file formalizes the decision dynamic programming core `ChromaticNumber_AtMost`, its local
witness representation over canonical active-bag color-class partitions, delimiter-separated
hashing, soundness and completeness with respect to $c$-colorability of $G(\tau)$, isomorphism
invariance, relabel-equivariance under label permutations, the Bell-number witness-set size
ceilings, the $(k + 1)$-colorability of graphs of treewidth at most $k$ proved directly via the
DP-core, the $K_5$ counterexample refuting $4$-colorability at treewidth $4$, and the concrete
model-checking evaluation on the diamond graph from `arXiv:2605.09732v1`.

## Main declarations
* `Papers.«arxiv-2605.09732».ChromaticWitness`,
  `Papers.«arxiv-2605.09732».chromaticNumberAtMostCore`: local partition witness (`toSortedLists`,
  `isEqual`, `isLess`, `relabel`, `hashTokens`, `hashTokensUndelimited`, `hashTokens_injective`,
  `hashTokensUndelimited_collision`) and the `ChromaticNumber_AtMost` Boolean DP-core.
* `Papers.«arxiv-2605.09732».mem_evalWitnesses_chromaticNumberAtMostCore_iff`,
  `Papers.«arxiv-2605.09732».accepts_chromaticNumberAtMostCore_iff`,
  `Papers.«arxiv-2605.09732».isIsoInvariant_chromaticNumberAtMostCore`,
  `Papers.«arxiv-2605.09732».isRelabelEquivariant_chromaticNumberAtMostCore`: active-bag fiber
  characterization, soundness/completeness, isomorphism invariance, and relabel-equivariance.
* `Papers.«arxiv-2605.09732».card_evalWitnesses_chromaticNumberAtMostCore_le_bell`,
  `Papers.«arxiv-2605.09732».maxWitnessSetSize_chromaticNumberAtMostCore_four_five_le`,
  `Papers.«arxiv-2605.09732».maxWitnessSetSize_chromaticNumberAtMostCore_four_four_le`:
  Bell-number witness-set ceilings ($B_{k+1}$, $B_5 = 52$, and $B_5 - 1 = 51$ for $c = 4$).
* `Papers.«arxiv-2605.09732».colorable_of_treewidth_le`, `Papers.«arxiv-2605.09732».k5ITD`,
  `Papers.«arxiv-2605.09732».not_accepts_chromaticNumberAtMostCore_k5ITD`,
  `Papers.«arxiv-2605.09732».accepts_diamondIPD_three`,
  `Papers.«arxiv-2605.09732».evalWitnesses_diamondIPDStage5_three`: $(k + 1)$-colorability via the
  DP-core, the $K_5$ counterexample at treewidth $4$, and diamond-graph model checking.
## Source correspondence

* Section 4.1–4.2: `ChromaticWitness`, `chromaticNumberAtMostCore`, `inducedChromaticWitness`,
  `mem_evalWitnesses_chromaticNumberAtMostCore_iff`, `accepts_chromaticNumberAtMostCore_iff`,
  `isIsoInvariant_chromaticNumberAtMostCore`, `isRelabelEquivariant_chromaticNumberAtMostCore`.
* Section 3.4 & Figure 4: `card_evalWitnesses_chromaticNumberAtMostCore_le_bell`, `nat_bell_five`,
  `maxWitnessSetSize_chromaticNumberAtMostCore_four_five_le`,
  `maxWitnessSetSize_chromaticNumberAtMostCore_four_four_le`, `colorable_of_treewidth_le`,
  `colorable_five_of_treewidth_le_four`, `treewidth_completeGraph_fin_five`, `k5ITD`,
  `not_accepts_chromaticNumberAtMostCore_k5ITD`.
* Section 3.2.1–3.2.2: `colorable_three_diamondGraph`, `accepts_diamondIPD_three`,
  `maxWitnessSetSize_diamondIPD_three`, `evalWitnesses_diamondIPDStage5_three`,
  `accepts_diamondJoinITD_three`, `maxWitnessSetSize_diamondJoinITD_three`.
-/

public section

namespace Papers.arxiv_2605_09732

/-! ### 1. Local Witness Representation, Strict Total Order, Relabeling, and Delimited Hashing -/

/-- Local witness for `ChromaticNumber_AtMost`, storing the canonical finite set of active-label
color classes. -/
@[ext]
structure ChromaticWitness (k : ℕ) where
  /-- Canonical finite set of color-class blocks over active labels `Fin (k + 1)`. -/
  classes : Finset (Finset (Fin (k + 1)))
  deriving DecidableEq

instance instFintypeChromaticWitness (k : ℕ) : Fintype (ChromaticWitness k) :=
  Fintype.ofEquiv (Finset (Finset (Fin (k + 1))))
    ⟨fun cs => ⟨cs⟩, ChromaticWitness.classes, fun _ => rfl, fun _ => rfl⟩

private def sortCellEmb (k : ℕ) : Finset (Fin (k + 1)) ↪ List (Fin (k + 1)) where
  toFun cell := cell.sort (· ≤ ·)
  inj' _ _ h := by simpa only [Finset.sort_toFinset] using congrArg List.toFinset h

@[simp] private theorem sortCellEmb_apply (k : ℕ) (cell : Finset (Fin (k + 1))) :
    sortCellEmb k cell = cell.sort (· ≤ ·) := rfl

/-- Canonical sorted list-of-lists representation of a `ChromaticWitness`: each color class is
sorted ascending by label, and the list of color classes is sorted ascending lexicographically. -/
def ChromaticWitness.toSortedLists {k : ℕ} (w : ChromaticWitness k) :
    List (List (Fin (k + 1))) :=
  (w.classes.map (sortCellEmb k)).sort (· ≤ ·)

@[simp, grind =] theorem ChromaticWitness.toSortedLists_empty {k : ℕ} :
    (⟨∅⟩ : ChromaticWitness k).toSortedLists = [] := by simp [ChromaticWitness.toSortedLists]

/-- The canonical sorted list-of-lists representation uniquely determines the `ChromaticWitness`. -/
theorem ChromaticWitness.toSortedLists_injective {k : ℕ} :
    Function.Injective (ChromaticWitness.toSortedLists (k := k)) := by
  intro w₁ w₂ h; have htf := congrArg List.toFinset h
  simp only [ChromaticWitness.toSortedLists, Finset.sort_toFinset, Finset.map_inj] at htf
  exact ChromaticWitness.ext htf

@[simp, grind =] theorem ChromaticWitness.toSortedLists_inj {k : ℕ} (w₁ w₂ : ChromaticWitness k) :
    w₁.toSortedLists = w₂.toSortedLists ↔ w₁ = w₂ :=
  ChromaticWitness.toSortedLists_injective.eq_iff

/-- Boolean equality test on `ChromaticWitness`. -/
def ChromaticWitness.isEqual {k : ℕ} (l r : ChromaticWitness k) : Bool := decide (l = r)

theorem ChromaticWitness.isEqual_def {k : ℕ} (l r : ChromaticWitness k) :
    l.isEqual r = decide (l = r) := by unfold ChromaticWitness.isEqual; rfl

@[simp, grind =] theorem ChromaticWitness.isEqual_eq_true_iff {k : ℕ} (l r : ChromaticWitness k) :
    l.isEqual r = true ↔ l = r := by rw [ChromaticWitness.isEqual_def, decide_eq_true_iff]

@[simp, grind =] theorem ChromaticWitness.isEqual_eq_false_iff {k : ℕ} (l r : ChromaticWitness k) :
    l.isEqual r = false ↔ l ≠ r := by rw [ChromaticWitness.isEqual_def, decide_eq_false_iff_not]

/-- Lexicographical strict order test on `ChromaticWitness` via its canonical sorted list
representation. -/
def ChromaticWitness.isLess {k : ℕ} (l r : ChromaticWitness k) : Bool :=
  decide (l.toSortedLists < r.toSortedLists)

theorem ChromaticWitness.isLess_def {k : ℕ} (l r : ChromaticWitness k) :
    l.isLess r = decide (l.toSortedLists < r.toSortedLists) := by
  unfold ChromaticWitness.isLess; rfl

@[simp, grind =] theorem ChromaticWitness.isLess_eq_true_iff {k : ℕ} (l r : ChromaticWitness k) :
    l.isLess r = true ↔ l.toSortedLists < r.toSortedLists := by
  rw [ChromaticWitness.isLess_def, decide_eq_true_iff]

@[simp] theorem ChromaticWitness.isLess_irrefl {k : ℕ} (w : ChromaticWitness k) :
    w.isLess w = false := by simp [ChromaticWitness.isLess]

theorem ChromaticWitness.isLess_trans {k : ℕ} {a b c : ChromaticWitness k}
    (hab : a.isLess b = true) (hbc : b.isLess c = true) : a.isLess c = true := by
  rw [ChromaticWitness.isLess_eq_true_iff] at hab hbc ⊢; exact lt_trans hab hbc

theorem ChromaticWitness.isLess_asymm {k : ℕ} {a b : ChromaticWitness k}
    (hab : a.isLess b = true) : b.isLess a = false := by
  rw [ChromaticWitness.isLess_eq_true_iff] at hab
  rw [Bool.eq_false_iff, ne_eq, ChromaticWitness.isLess_eq_true_iff]; exact lt_asymm hab

theorem ChromaticWitness.isLess_trichotomous {k : ℕ} (l r : ChromaticWitness k) :
    l.isLess r = true ∨ l = r ∨ r.isLess l = true := by
  rcases lt_trichotomy l.toSortedLists r.toSortedLists with hlt | heq | hgt
  · exact Or.inl ((ChromaticWitness.isLess_eq_true_iff l r).mpr hlt)
  · exact Or.inr (Or.inl (ChromaticWitness.toSortedLists_injective heq))
  · exact Or.inr (Or.inr ((ChromaticWitness.isLess_eq_true_iff r l).mpr hgt))

instance ChromaticWitness.instIsStrictTotalOrderIsLess (k : ℕ) :
    IsStrictTotalOrder (ChromaticWitness k) (fun l r => l.isLess r = true) where
  irrefl _ h := by simp at h
  trans _ _ _ hab hbc := ChromaticWitness.isLess_trans hab hbc
  trichotomous a b hab hba := by
    rcases ChromaticWitness.isLess_trichotomous a b with h | rfl | h
    · exact False.elim (hab h)
    · rfl
    · exact False.elim (hba h)

/-- Label-permutation action on a `ChromaticWitness`, replacing every label in every color class by
its image under $\sigma \in S_{k+1}$. -/
def ChromaticWitness.relabel {k : ℕ} (σ : Equiv.Perm (Fin (k + 1))) (w : ChromaticWitness k) :
    ChromaticWitness k where
  classes := w.classes.image (fun cell => cell.map σ.toEmbedding)

theorem ChromaticWitness.relabel_def {k : ℕ} :
    ChromaticWitness.relabel (k := k) =
      fun σ w => ⟨w.classes.image (fun cell => cell.map σ.toEmbedding)⟩ := by
  unfold ChromaticWitness.relabel; rfl

@[simp, grind =] theorem ChromaticWitness.classes_relabel {k : ℕ} (σ : Equiv.Perm (Fin (k + 1)))
    (w : ChromaticWitness k) :
    (w.relabel σ).classes = w.classes.image (fun cell => cell.map σ.toEmbedding) := by
  unfold ChromaticWitness.relabel; rfl

@[simp, grind =] theorem ChromaticWitness.relabel_empty {k : ℕ} (σ : Equiv.Perm (Fin (k + 1))) :
    ChromaticWitness.relabel σ (⟨∅⟩ : ChromaticWitness k) = ⟨∅⟩ := by
  ext; simp [ChromaticWitness.relabel]

@[simp, grind =] theorem ChromaticWitness.relabel_one {k : ℕ} (w : ChromaticWitness k) :
    w.relabel 1 = w := by
  have hmap (cell : Finset (Fin (k + 1))) :
      cell.map (1 : Equiv.Perm (Fin (k + 1))).toEmbedding = cell := by
    ext x; rw [Finset.mem_map_equiv]; rfl
  apply ChromaticWitness.ext; simp [ChromaticWitness.classes_relabel, hmap]

@[simp, grind =] theorem ChromaticWitness.relabel_mul {k : ℕ} (σ₁ σ₂ : Equiv.Perm (Fin (k + 1)))
    (w : ChromaticWitness k) : w.relabel (σ₁ * σ₂) = (w.relabel σ₂).relabel σ₁ := by
  apply ChromaticWitness.ext; simp only [ChromaticWitness.classes_relabel, Finset.image_image]
  refine Finset.image_congr fun cell _ => ?_
  dsimp only [Function.comp_apply]
  ext x; rw [Finset.mem_map_equiv, Finset.mem_map_equiv, Finset.mem_map_equiv]; rfl

theorem ChromaticWitness.relabel_symm_relabel {k : ℕ} (σ : Equiv.Perm (Fin (k + 1)))
    (w : ChromaticWitness k) : (w.relabel σ).relabel σ.symm = w := by
  have hmul : σ.symm * σ = 1 := Equiv.Perm.inv_def σ ▸ inv_mul_cancel σ
  rw [← ChromaticWitness.relabel_mul, hmul, ChromaticWitness.relabel_one]

theorem ChromaticWitness.relabel_injective {k : ℕ} (σ : Equiv.Perm (Fin (k + 1))) :
    Function.Injective (ChromaticWitness.relabel σ) :=
  Function.LeftInverse.injective (ChromaticWitness.relabel_symm_relabel σ)

/-- Relabeling a `ChromaticWitness` preserves the number of color classes. -/
@[grind =] theorem ChromaticWitness.card_classes_relabel {k : ℕ}
    (σ : Equiv.Perm (Fin (k + 1))) (w : ChromaticWitness k) :
    (w.relabel σ).classes.card = w.classes.card := by
  rw [ChromaticWitness.classes_relabel]
  exact Finset.card_image_of_injective _ fun _ _ h => Finset.map_inj.mp h

/-- Delimiter-separated token stream for witness hashing: each sorted color class emits `some c`
for its labels in ascending order followed by `none` as a class-boundary sentinel delimiter. -/
def ChromaticWitness.hashTokens {k : ℕ} (w : ChromaticWitness k) :
    List (Option (Fin (k + 1))) :=
  w.toSortedLists.flatMap (fun s => s.map some ++ [none])

theorem ChromaticWitness.hashTokens_def {k : ℕ} (w : ChromaticWitness k) :
    w.hashTokens = w.toSortedLists.flatMap (fun s => s.map some ++ [none]) := by
  unfold ChromaticWitness.hashTokens; rfl

private theorem map_some_append_none_inj {α : Type*} :
    ∀ {s₁ s₂ : List α} {r₁ r₂ : List (Option α)},
      s₁.map some ++ (none :: r₁) = s₂.map some ++ (none :: r₂) → s₁ = s₂ ∧ r₁ = r₂
  | [], [], _, _, h => ⟨rfl, (List.cons.inj h).2⟩
  | [], _ :: _, _, _, h => by simp at h
  | _ :: _, [], _, _, h => by simp at h
  | _ :: _, _ :: _, _, _, h => by
      simp only [List.map_cons, List.cons_append, List.cons.injEq, Option.some.injEq] at h
      obtain ⟨rfl, htail⟩ := h; obtain ⟨rfl, rfl⟩ := map_some_append_none_inj htail
      exact ⟨rfl, rfl⟩

private theorem flatMap_delimited_injective {α : Type*} :
    Function.Injective (fun L : List (List α) => L.flatMap (fun s => s.map some ++ [none])) := by
  intro L₁; induction L₁ with
  | nil =>
      rintro (_ | ⟨s₂, L₂⟩) h; · rfl
      dsimp only at h
      have hmem : (none : Option α) ∈ (s₂ :: L₂).flatMap (fun s => s.map some ++ [none]) := by simp
      rw [← h] at hmem; simp at hmem
  | cons s₁ L₁ ih =>
      rintro (_ | ⟨s₂, L₂⟩) h
      · dsimp only at h
        have hmem : (none : Option α) ∈ (s₁ :: L₁).flatMap (fun s => s.map some ++ [none]) := by
          simp
        rw [h] at hmem; simp at hmem
      · simp only [List.flatMap_cons, List.append_assoc, List.singleton_append] at h
        obtain ⟨rfl, hrest⟩ := map_some_append_none_inj h
        exact congrArg (List.cons s₁) (ih hrest)

/-- Delimiter-separated token streams uniquely determine the `ChromaticWitness`, preventing hash
collisions across distinct color-class partitions. -/
theorem ChromaticWitness.hashTokens_injective {k : ℕ} :
    Function.Injective (ChromaticWitness.hashTokens (k := k)) :=
  flatMap_delimited_injective.comp ChromaticWitness.toSortedLists_injective

/-- Undelimited token stream obtained by flattening the sorted color classes without inserting the
`none` sentinel delimiter. -/
def ChromaticWitness.hashTokensUndelimited {k : ℕ} (w : ChromaticWitness k) :
    List (Fin (k + 1)) :=
  w.toSortedLists.flatten

theorem ChromaticWitness.hashTokensUndelimited_def {k : ℕ} (w : ChromaticWitness k) :
    w.hashTokensUndelimited = w.toSortedLists.flatten := by
  unfold ChromaticWitness.hashTokensUndelimited; rfl

/-- First witness `{{0}, {1, 2}}` illustrating the necessity of the class-boundary delimiter during
witness hashing. -/
def collisionWitnessLeft : ChromaticWitness 2 := ⟨{{0}, {1, 2}}⟩

/-- Second witness `{{0, 1}, {2}}` illustrating the necessity of the class-boundary delimiter during
witness hashing. -/
def collisionWitnessRight : ChromaticWitness 2 := ⟨{{0, 1}, {2}}⟩

private theorem toSortedLists_collisionWitnessLeft :
    collisionWitnessLeft.toSortedLists = [[0], [1, 2]] := by
  unfold collisionWitnessLeft ChromaticWitness.toSortedLists
  have h12 : ({1, 2} : Finset (Fin 3)).sort (· ≤ ·) = [1, 2] := by
    rw [Finset.sort_insert (· ≤ ·) (by decide) (by decide), Finset.sort_singleton]
  have hmap : ({{0}, {1, 2}} : Finset (Finset (Fin 3))).map (sortCellEmb 2) = {[0], [1, 2]} := by
    rw [Finset.map_insert, Finset.map_singleton, sortCellEmb_apply, sortCellEmb_apply,
      Finset.sort_singleton, h12]
  have hord : ∀ b ∈ ({[1, 2]} : Finset (List (Fin 3))), ([0] : List (Fin 3)) ≤ b := by
    intro b hb; rw [Finset.mem_singleton] at hb; subst hb
    exact le_of_lt (List.Lex.rel (by decide))
  rw [hmap, Finset.sort_insert (· ≤ ·) hord (by decide), Finset.sort_singleton]

private theorem toSortedLists_collisionWitnessRight :
    collisionWitnessRight.toSortedLists = [[0, 1], [2]] := by
  unfold collisionWitnessRight ChromaticWitness.toSortedLists
  have h01 : ({0, 1} : Finset (Fin 3)).sort (· ≤ ·) = [0, 1] := by
    rw [Finset.sort_insert (· ≤ ·) (by decide) (by decide), Finset.sort_singleton]
  have hmap : ({{0, 1}, {2}} : Finset (Finset (Fin 3))).map (sortCellEmb 2) = {[0, 1], [2]} := by
    rw [Finset.map_insert, Finset.map_singleton, sortCellEmb_apply, sortCellEmb_apply,
      h01, Finset.sort_singleton]
  have hord : ∀ b ∈ ({[2]} : Finset (List (Fin 3))), ([0, 1] : List (Fin 3)) ≤ b := by
    intro b hb; rw [Finset.mem_singleton] at hb; subst hb
    exact le_of_lt (List.Lex.rel (by decide))
  rw [hmap, Finset.sort_insert (· ≤ ·) hord (by decide), Finset.sort_singleton]

/-- Without the `none` sentinel delimiter, the distinct partitions `{{0}, {1, 2}}` and
`{{0, 1}, {2}}` emit identical label streams `[0, 1, 2]`, whereas `hashTokens` distinguishes
them. -/
theorem hashTokensUndelimited_collision :
    collisionWitnessLeft ≠ collisionWitnessRight ∧
    collisionWitnessLeft.hashTokensUndelimited = collisionWitnessRight.hashTokensUndelimited ∧
    collisionWitnessLeft.hashTokens ≠ collisionWitnessRight.hashTokens := by
  refine ⟨fun heq => ?_, ?_, ?_⟩
  · have h := congrArg ChromaticWitness.toSortedLists heq
    rw [toSortedLists_collisionWitnessLeft, toSortedLists_collisionWitnessRight] at h; simp at h
  · rw [ChromaticWitness.hashTokensUndelimited_def, ChromaticWitness.hashTokensUndelimited_def,
      toSortedLists_collisionWitnessLeft, toSortedLists_collisionWitnessRight]; rfl
  · rw [ChromaticWitness.hashTokens_def, ChromaticWitness.hashTokens_def,
      toSortedLists_collisionWitnessLeft, toSortedLists_collisionWitnessRight]; decide

/-! ### 2. `ChromaticNumber_AtMost` DP-Core Transition Functions -/

/-- Local transition for `introVertex u` in `ChromaticNumber_AtMost`: extends each existing color
class with `u`, and also opens a new singleton color class `{u}` whenever fewer than `c` active
color classes are currently present. -/
def chromaticIntroV {k : ℕ} (c : ℕ) (u : Fin (k + 1)) (w : ChromaticWitness k) :
    Finset (ChromaticWitness k) :=
  let ext := w.classes.image (fun cell => ⟨insert (insert u cell) (w.classes.erase cell)⟩)
  if w.classes.card < c then insert ⟨insert {u} w.classes⟩ ext else ext

@[simp, grind =]
theorem mem_chromaticIntroV_iff {k c : ℕ} {u : Fin (k + 1)} {w w' : ChromaticWitness k} :
    w' ∈ chromaticIntroV c u w ↔
      (w.classes.card < c ∧ w' = ⟨insert {u} w.classes⟩) ∨
      ∃ cell ∈ w.classes, w' = ⟨insert (insert u cell) (w.classes.erase cell)⟩ := by
  unfold chromaticIntroV; dsimp only; split_ifs with hlt
  · simp only [Finset.mem_insert, Finset.mem_image, hlt, true_and]
    exact or_congr Iff.rfl ⟨fun ⟨cell, hm, heq⟩ => ⟨cell, hm, heq.symm⟩,
      fun ⟨cell, hm, heq⟩ => ⟨cell, hm, heq.symm⟩⟩
  · simp only [Finset.mem_image, hlt, false_and, false_or]
    exact ⟨fun ⟨cell, hm, heq⟩ => ⟨cell, hm, heq.symm⟩,
      fun ⟨cell, hm, heq⟩ => ⟨cell, hm, heq.symm⟩⟩

/-- Local transition for `introEdge u v` in `ChromaticNumber_AtMost`: discards `w` if `u` and `v`
share a color class, and retains `w` otherwise. -/
def chromaticIntroE {k : ℕ} (u v : Fin (k + 1)) (w : ChromaticWitness k) :
    Finset (ChromaticWitness k) :=
  if ∃ cell ∈ w.classes, u ∈ cell ∧ v ∈ cell then ∅ else {w}

@[simp, grind =]
theorem mem_chromaticIntroE_iff {k : ℕ} {u v : Fin (k + 1)} {w w' : ChromaticWitness k} :
    w' ∈ chromaticIntroE u v w ↔
      (¬∃ cell ∈ w.classes, u ∈ cell ∧ v ∈ cell) ∧ w' = w := by
  unfold chromaticIntroE; split_ifs with hex <;> simp [hex]

/-- Local transition for `forgetVertex u` in `ChromaticNumber_AtMost`: removes `u` from its color
class and drops the resulting cell if it becomes empty. -/
def chromaticForgetV {k : ℕ} (u : Fin (k + 1)) (w : ChromaticWitness k) :
    Finset (ChromaticWitness k) :=
  if ∃ cell ∈ w.classes, u ∈ cell then
    {⟨(w.classes.image (fun cell => cell.erase u)).filter Finset.Nonempty⟩}
  else ∅

@[simp, grind =]
theorem mem_chromaticForgetV_iff {k : ℕ} {u : Fin (k + 1)} {w w' : ChromaticWitness k} :
    w' ∈ chromaticForgetV u w ↔
      (∃ cell ∈ w.classes, u ∈ cell) ∧
      w' = ⟨(w.classes.image (fun cell => cell.erase u)).filter Finset.Nonempty⟩ := by
  unfold chromaticForgetV; split_ifs with hex <;> simp [hex]

/-- Local transition for `join` in `ChromaticNumber_AtMost`: retains `w₁` when `w₁ = w₂`. -/
def chromaticJoin {k : ℕ} (w₁ w₂ : ChromaticWitness k) : Finset (ChromaticWitness k) :=
  if w₁ = w₂ then {w₁} else ∅

@[simp, grind =]
theorem mem_chromaticJoin_iff {k : ℕ} {w₁ w₂ w' : ChromaticWitness k} :
    w' ∈ chromaticJoin w₁ w₂ ↔ w₁ = w₂ ∧ w' = w₁ := by
  unfold chromaticJoin; split_ifs with heq <;> simp [heq]

/-- The `ChromaticNumber_AtMost` Boolean decision DP-core deciding whether the evaluated graph of a
$k$-instructive tree decomposition is $c$-colorable. -/
def chromaticNumberAtMostCore (k c : ℕ) : DPCore k (ChromaticWitness k) where
  coreName := "ChromaticNumber_AtMost"
  coreType := .bool
  initializeLeaf := {⟨∅⟩}
  introV u _ w := chromaticIntroV c u w
  introE u v _ w := chromaticIntroE u v w
  forgetV u _ w := chromaticForgetV u w
  join _ w₁ w₂ := chromaticJoin w₁ w₂
  isFinalWitness _ _ := true
  clean := id
  inv _ _ := 1

@[simp, grind =] theorem chromaticNumberAtMostCore_coreName (k c : ℕ) :
    (chromaticNumberAtMostCore k c).coreName = "ChromaticNumber_AtMost" := by
  unfold chromaticNumberAtMostCore; rfl
@[simp, grind =] theorem chromaticNumberAtMostCore_coreType (k c : ℕ) :
    (chromaticNumberAtMostCore k c).coreType = .bool := by unfold chromaticNumberAtMostCore; rfl
@[simp, grind =] theorem chromaticNumberAtMostCore_initializeLeaf (k c : ℕ) :
    (chromaticNumberAtMostCore k c).initializeLeaf = {⟨∅⟩} := by
  unfold chromaticNumberAtMostCore; rfl
@[simp, grind =] theorem chromaticNumberAtMostCore_introV (k c : ℕ) (u : Fin (k + 1))
    (B : Finset (Fin (k + 1))) (w : ChromaticWitness k) :
    (chromaticNumberAtMostCore k c).introV u B w = chromaticIntroV c u w := by
  unfold chromaticNumberAtMostCore; rfl
@[simp, grind =] theorem chromaticNumberAtMostCore_introE (k c : ℕ) (u v : Fin (k + 1))
    (B : Finset (Fin (k + 1))) (w : ChromaticWitness k) :
    (chromaticNumberAtMostCore k c).introE u v B w = chromaticIntroE u v w := by
  unfold chromaticNumberAtMostCore; rfl
@[simp, grind =] theorem chromaticNumberAtMostCore_forgetV (k c : ℕ) (u : Fin (k + 1))
    (B : Finset (Fin (k + 1))) (w : ChromaticWitness k) :
    (chromaticNumberAtMostCore k c).forgetV u B w = chromaticForgetV u w := by
  unfold chromaticNumberAtMostCore; rfl
@[simp, grind =] theorem chromaticNumberAtMostCore_join (k c : ℕ) (B : Finset (Fin (k + 1)))
    (w₁ w₂ : ChromaticWitness k) :
    (chromaticNumberAtMostCore k c).join B w₁ w₂ = chromaticJoin w₁ w₂ := by
  unfold chromaticNumberAtMostCore; rfl
@[simp, grind =] theorem chromaticNumberAtMostCore_isFinalWitness (k c : ℕ)
    (B : Finset (Fin (k + 1))) (w : ChromaticWitness k) :
    (chromaticNumberAtMostCore k c).isFinalWitness B w = true := by
  unfold chromaticNumberAtMostCore; rfl
@[simp, grind =] theorem chromaticNumberAtMostCore_clean (k c : ℕ)
    (S : Finset (ChromaticWitness k)) : (chromaticNumberAtMostCore k c).clean S = S := by
  unfold chromaticNumberAtMostCore; rfl
@[simp, grind =] theorem chromaticNumberAtMostCore_inv (k c : ℕ)
    (B : Finset (Fin (k + 1))) (w : ChromaticWitness k) :
    (chromaticNumberAtMostCore k c).inv B w = 1 := by unfold chromaticNumberAtMostCore; rfl

@[simp, grind =] theorem finalWitnesses_chromaticNumberAtMostCore (k c : ℕ) (τ : ITDTerm k) :
    finalWitnesses (chromaticNumberAtMostCore k c) τ =
      evalWitnesses (chromaticNumberAtMostCore k c) τ := by rw [finalWitnesses_def]; simp

/-! ### 3. Exact Active-Bag Partition Invariant, Soundness, Completeness, and Equivariance -/

/-- The active-label fiber of color `col : Fin c` under a vertex coloring `f` of `itdGraph τ`. -/
def chromaticFiber {k c : ℕ} (τ : ITDTerm k) (f : (itdGraph τ).Coloring (Fin c))
    (col : Fin c) : Finset (Fin (k + 1)) :=
  (activeBag τ).filter (fun u => (labelMap τ u).map f = some col)

theorem chromaticFiber_def {k c : ℕ} (τ : ITDTerm k) (f : (itdGraph τ).Coloring (Fin c))
    (col : Fin c) :
    chromaticFiber τ f col = (activeBag τ).filter (fun u => (labelMap τ u).map f = some col) := by
  unfold chromaticFiber; rfl

@[simp, grind =] theorem mem_chromaticFiber_iff {k c : ℕ} (τ : ITDTerm k)
    (f : (itdGraph τ).Coloring (Fin c)) (col : Fin c) (u : Fin (k + 1)) :
    u ∈ chromaticFiber τ f col ↔ ∃ x : ITDVert τ, labelMap τ u = some x ∧ f x = col := by
  rw [chromaticFiber_def, Finset.mem_filter, Option.map_eq_some_iff]
  refine ⟨fun ⟨_, hx⟩ => hx, fun ⟨x, hx, hcol⟩ =>
    ⟨(isSome_labelMap_iff τ u).mp (by rw [hx]; rfl), x, hx, hcol⟩⟩

/-- The local witness induced on `activeBag τ` by a proper $c$-coloring `f` of `itdGraph τ`: the
finite set of all nonempty active-label color fibers of `f`. -/
def inducedChromaticWitness {k c : ℕ} (τ : ITDTerm k)
    (f : (itdGraph τ).Coloring (Fin c)) : ChromaticWitness k where
  classes := ((Finset.univ : Finset (Fin c)).image (chromaticFiber τ f)).filter Finset.Nonempty

theorem inducedChromaticWitness_def {k c : ℕ} (τ : ITDTerm k)
    (f : (itdGraph τ).Coloring (Fin c)) :
    inducedChromaticWitness τ f =
      ⟨((Finset.univ : Finset (Fin c)).image (chromaticFiber τ f)).filter Finset.Nonempty⟩ := by
  unfold inducedChromaticWitness; rfl

@[simp, grind =] theorem mem_classes_inducedChromaticWitness_iff {k c : ℕ} (τ : ITDTerm k)
    (f : (itdGraph τ).Coloring (Fin c)) (cell : Finset (Fin (k + 1))) :
    cell ∈ (inducedChromaticWitness τ f).classes ↔
      cell.Nonempty ∧ ∃ col : Fin c, chromaticFiber τ f col = cell := by
  rw [inducedChromaticWitness_def]
  simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and, and_comm]

private theorem chromaticFiber_eq_imp_col_eq {k c : ℕ} {τ : ITDTerm k}
    {f : (itdGraph τ).Coloring (Fin c)} {c₁ c₂ : Fin c}
    (hne : (chromaticFiber τ f c₁).Nonempty)
    (heq : chromaticFiber τ f c₁ = chromaticFiber τ f c₂) : c₁ = c₂ := by
  rcases hne with ⟨u, hu⟩
  obtain ⟨x₁, hx₁, rfl⟩ := (mem_chromaticFiber_iff τ f c₁ u).mp hu
  obtain ⟨x₂, hx₂, hcol₂⟩ := (mem_chromaticFiber_iff τ f c₂ u).mp (heq ▸ hu)
  cases hx₁.symm.trans hx₂; exact hcol₂

private theorem card_classes_inducedChromaticWitness_eq {k c : ℕ} (τ : ITDTerm k)
    (f : (itdGraph τ).Coloring (Fin c)) :
    (inducedChromaticWitness τ f).classes.card =
      ((Finset.univ : Finset (Fin c)).filter
        (fun col => (chromaticFiber τ f col).Nonempty)).card := by
  have himg : (inducedChromaticWitness τ f).classes =
      ((Finset.univ : Finset (Fin c)).filter
        (fun col => (chromaticFiber τ f col).Nonempty)).image (chromaticFiber τ f) := by
    ext cell
    simp only [mem_classes_inducedChromaticWitness_iff, Finset.mem_image, Finset.mem_filter,
      Finset.mem_univ, true_and]
    exact ⟨fun ⟨hne, col, hcol⟩ => ⟨col, hcol.symm ▸ hne, hcol⟩,
      fun ⟨col, hne, hcol⟩ => ⟨hcol ▸ hne, col, hcol⟩⟩
  rw [himg]
  exact Finset.card_image_of_injOn fun c₁ hc₁ _ _ heq =>
    chromaticFiber_eq_imp_col_eq (Finset.mem_filter.mp hc₁).2 heq

private theorem card_classes_inducedChromaticWitness_le {k c : ℕ} (τ : ITDTerm k)
    (f : (itdGraph τ).Coloring (Fin c)) :
    (inducedChromaticWitness τ f).classes.card ≤ c := by
  rw [card_classes_inducedChromaticWitness_eq]
  exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin c)

private theorem exists_empty_chromaticFiber_iff {k c : ℕ} (τ : ITDTerm k)
    (f : (itdGraph τ).Coloring (Fin c)) :
    (∃ col : Fin c, chromaticFiber τ f col = ∅) ↔
      (inducedChromaticWitness τ f).classes.card < c := by
  rw [card_classes_inducedChromaticWitness_eq]; constructor
  · rintro ⟨col, hempty⟩
    have hss : (Finset.univ : Finset (Fin c)).filter
        (fun col => (chromaticFiber τ f col).Nonempty) ⊂ Finset.univ :=
      Finset.ssubset_iff_subset_ne.mpr ⟨Finset.filter_subset _ _, fun heq => by
        have hm : col ∈ Finset.univ := Finset.mem_univ col
        rw [← heq] at hm; simp [hempty] at hm⟩
    exact (Finset.card_lt_card hss).trans_eq (by simp)
  · intro hlt; by_contra hno; push Not at hno
    have hall : (Finset.univ : Finset (Fin c)).filter
        (fun col => (chromaticFiber τ f col).Nonempty) = Finset.univ := by ext col; simp [hno col]
    rw [hall, Finset.card_univ, Fintype.card_fin] at hlt; exact Nat.lt_irrefl c hlt

private theorem same_cell_inducedChromaticWitness_iff {k c : ℕ} (τ : ITDTerm k)
    (f : (itdGraph τ).Coloring (Fin c)) {u v : Fin (k + 1)} {x y : ITDVert τ}
    (hx : labelMap τ u = some x) (hy : labelMap τ v = some y) :
    (∃ cell ∈ (inducedChromaticWitness τ f).classes, u ∈ cell ∧ v ∈ cell) ↔ f x = f y := by
  constructor
  · rintro ⟨cell, hcell, hu, hv⟩
    obtain ⟨_, col, rfl⟩ := (mem_classes_inducedChromaticWitness_iff τ f cell).mp hcell
    obtain ⟨x', hx', hfx'⟩ := (mem_chromaticFiber_iff τ f col u).mp hu
    obtain ⟨y', hy', hfy'⟩ := (mem_chromaticFiber_iff τ f col v).mp hv
    cases hx'.symm.trans hx; cases hy'.symm.trans hy; exact hfx'.trans hfy'.symm
  · intro heq
    have hu_f : u ∈ chromaticFiber τ f (f x) :=
      (mem_chromaticFiber_iff τ f (f x) u).mpr ⟨x, hx, rfl⟩
    exact ⟨chromaticFiber τ f (f x),
      (mem_classes_inducedChromaticWitness_iff τ f _).mpr ⟨⟨u, hu_f⟩, f x, rfl⟩,
      hu_f, (mem_chromaticFiber_iff τ f (f x) v).mpr ⟨y, hy, heq.symm⟩⟩

private def extendIntroVertexColoring {k c : ℕ} (u : Fin (k + 1)) (t : ITDTerm k)
    (f : (itdGraph t).Coloring (Fin c)) (col₀ : Fin c) :
    (itdGraph (.introVertex u t)).Coloring (Fin c) :=
  SimpleGraph.Coloring.mk (fun z => match z with | none => col₀ | some x => f x) fun {a b} hadj =>
    by
      rcases (itdGraph_introVertex_adj u t a b).mp hadj with ⟨_, _, rfl, rfl, hxy⟩
      exact f.valid hxy

private theorem chromaticFiber_extendIntroVertexColoring {k c : ℕ} {u : Fin (k + 1)}
    {t : ITDTerm k} (hu : u ∉ activeBag t)
    (f : (itdGraph t).Coloring (Fin c)) (col₀ col : Fin c) :
    chromaticFiber (.introVertex u t) (extendIntroVertexColoring u t f col₀) col =
      if col = col₀ then insert u (chromaticFiber t f col) else chromaticFiber t f col := by
  ext w; rw [mem_chromaticFiber_iff]; split_ifs with hcol
  · subst hcol; rw [Finset.mem_insert, mem_chromaticFiber_iff]; constructor
    · rintro ⟨z, hz, hfz⟩; rw [labelMap_introVertex] at hz; split_ifs at hz with hwu
      · exact Or.inl hwu
      · rcases Option.map_eq_some_iff.mp hz with ⟨x, hx, rfl⟩; exact Or.inr ⟨x, hx, hfz⟩
    · rintro (rfl | ⟨x, hx, hfx⟩)
      · exact ⟨(none : ITDVert (.introVertex w t)), by rw [labelMap_introVertex]; simp; rfl, rfl⟩
      · have hwu : w ≠ u := fun h => hu (h ▸ (isSome_labelMap_iff t w).mp (by rw [hx]; rfl))
        exact ⟨some x, by rw [labelMap_introVertex]; simp [hwu, hx]; rfl, hfx⟩
  · rw [mem_chromaticFiber_iff]; constructor
    · rintro ⟨z, hz, hfz⟩; rw [labelMap_introVertex] at hz; split_ifs at hz with hwu
      · cases hz; exact False.elim (hcol hfz.symm)
      · rcases Option.map_eq_some_iff.mp hz with ⟨x, hx, rfl⟩; exact ⟨x, hx, hfz⟩
    · rintro ⟨x, hx, hfx⟩
      have hwu : w ≠ u := fun h => hu (h ▸ (isSome_labelMap_iff t w).mp (by rw [hx]; rfl))
      exact ⟨some x, by rw [labelMap_introVertex]; simp [hwu, hx]; rfl, hfx⟩

private theorem inducedChromaticWitness_extendIntroVertexColoring {k c : ℕ} {u : Fin (k + 1)}
    {t : ITDTerm k} (hu : u ∉ activeBag t)
    (f : (itdGraph t).Coloring (Fin c)) (col₀ : Fin c) :
    inducedChromaticWitness (.introVertex u t) (extendIntroVertexColoring u t f col₀) =
      if (chromaticFiber t f col₀).Nonempty then
        ⟨insert (insert u (chromaticFiber t f col₀))
          ((inducedChromaticWitness t f).classes.erase (chromaticFiber t f col₀))⟩
      else ⟨insert {u} (inducedChromaticWitness t f).classes⟩ := by
  apply ChromaticWitness.ext; split_ifs with hne
  · ext cell
    simp only [mem_classes_inducedChromaticWitness_iff,
      chromaticFiber_extendIntroVertexColoring hu f col₀, Finset.mem_insert, Finset.mem_erase]
    constructor
    · rintro ⟨hcell_ne, col, rfl⟩
      by_cases hcol : col = col₀
      · subst hcol; simp
      · simp only [hcol, ↓reduceIte] at hcell_ne ⊢
        exact Or.inr ⟨fun heq => hcol (chromaticFiber_eq_imp_col_eq hcell_ne heq),
          hcell_ne, col, rfl⟩
    · rintro (rfl | ⟨hne_eq, hcell_ne, col, rfl⟩)
      · exact ⟨Finset.insert_nonempty _ _, col₀, by simp⟩
      · have hcol : col ≠ col₀ := fun h => hne_eq (h ▸ rfl)
        exact ⟨hcell_ne, col, by simp [hcol]⟩
  · have hempty : chromaticFiber t f col₀ = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
    ext cell
    simp only [mem_classes_inducedChromaticWitness_iff,
      chromaticFiber_extendIntroVertexColoring hu f col₀, Finset.mem_insert]
    constructor
    · rintro ⟨hcell_ne, col, rfl⟩
      by_cases hcol : col = col₀
      · subst hcol; simp [hempty]
      · simp only [hcol, ↓reduceIte] at hcell_ne ⊢; exact Or.inr ⟨hcell_ne, col, rfl⟩
    · rintro (rfl | ⟨hcell_ne, col, rfl⟩)
      · exact ⟨Finset.singleton_nonempty u, col₀, by simp [hempty]⟩
      · have hcol : col ≠ col₀ := by
          rintro rfl; rw [hempty] at hcell_ne; exact Finset.not_nonempty_empty hcell_ne
        exact ⟨hcell_ne, col, by simp [hcol]⟩

private theorem exists_perm_comp_eq_of_ker_eq {α : Type*} [Finite α] {c : ℕ}
    (g₁ g₂ : α → Fin c) (hker : ∀ a b : α, g₁ a = g₁ b ↔ g₂ a = g₂ b) :
    ∃ π : Equiv.Perm (Fin c), ∀ a : α, π (g₂ a) = g₁ a := by
  classical
  cases nonempty_fintype α
  let S₁ : Finset (Fin c) := Finset.univ.image g₁
  let S₂ : Finset (Fin c) := Finset.univ.image g₂
  have hmem₁ (a : α) : g₁ a ∈ S₁ := Finset.mem_image_of_mem _ (Finset.mem_univ a)
  have hmem₂ (a : α) : g₂ a ∈ S₂ := Finset.mem_image_of_mem _ (Finset.mem_univ a)
  let e₀ : {y : Fin c // y ∈ S₂} ≃ {x : Fin c // x ∈ S₁} :=
    { toFun := fun y => ⟨g₁ (Classical.choose (Finset.mem_image.mp y.2)), hmem₁ _⟩
      invFun := fun x => ⟨g₂ (Classical.choose (Finset.mem_image.mp x.2)), hmem₂ _⟩
      left_inv := fun y => by
        apply Subtype.ext; have hy := Finset.mem_image.mp y.2
        have hx := Finset.mem_image.mp (hmem₁ (Classical.choose hy))
        exact ((hker _ _).mp (Classical.choose_spec hx).2).trans (Classical.choose_spec hy).2
      right_inv := fun x => by
        apply Subtype.ext; have hx := Finset.mem_image.mp x.2
        have hy := Finset.mem_image.mp (hmem₂ (Classical.choose hx))
        exact ((hker _ _).mpr (Classical.choose_spec hy).2).trans (Classical.choose_spec hx).2 }
  have he₀_apply (a : α) : (e₀ ⟨g₂ a, hmem₂ a⟩).1 = g₁ a :=
    (hker _ _).mpr (Classical.choose_spec (Finset.mem_image.mp (hmem₂ a))).2
  have hcard_compl :
      Fintype.card {y : Fin c // y ∉ S₂} = Fintype.card {x : Fin c // x ∉ S₁} := by
    have h₁ := Fintype.card_congr (Equiv.sumCompl (· ∈ S₁))
    have h₂ := Fintype.card_congr (Equiv.sumCompl (· ∈ S₂))
    rw [Fintype.card_sum] at h₁ h₂; have heq := Fintype.card_congr e₀; omega
  let e₁ : {y : Fin c // y ∉ S₂} ≃ {x : Fin c // x ∉ S₁} := Fintype.equivOfCardEq hcard_compl
  let π : Equiv.Perm (Fin c) :=
    (Equiv.sumCompl (· ∈ S₂)).symm.trans
      ((Equiv.sumCongr e₀ e₁).trans (Equiv.sumCompl (· ∈ S₁)))
  refine ⟨π, fun a => ?_⟩
  have hsymm : (Equiv.sumCompl (· ∈ S₂)).symm (g₂ a) = Sum.inl ⟨g₂ a, hmem₂ a⟩ :=
    (Equiv.sumCompl (· ∈ S₂)).injective (by simp)
  dsimp only [π, Equiv.trans_apply]; rw [hsymm]; simpa using he₀_apply a

private theorem join_coloring_of_same_witness {k c : ℕ} {t₁ t₂ : ITDTerm k}
    (hbag : activeBag t₁ = activeBag t₂)
    (f₁ : (itdGraph t₁).Coloring (Fin c)) (f₂ : (itdGraph t₂).Coloring (Fin c))
    (hw : inducedChromaticWitness t₁ f₁ = inducedChromaticWitness t₂ f₂) :
    ∃ F : (itdGraph (.join t₁ t₂)).Coloring (Fin c),
      inducedChromaticWitness (.join t₁ t₂) F = inducedChromaticWitness t₁ f₁ := by
  let v₁ (u : activeBag t₁) : ITDVert t₁ :=
    (labelMap t₁ u.1).get ((isSome_labelMap_iff t₁ u.1).mpr u.2)
  let v₂ (u : activeBag t₁) : ITDVert t₂ :=
    (labelMap t₂ u.1).get ((isSome_labelMap_iff t₂ u.1).mpr (hbag ▸ u.2))
  have hv₁ (u : activeBag t₁) : labelMap t₁ u.1 = some (v₁ u) := Option.eq_some_of_isSome _
  have hv₂ (u : activeBag t₁) : labelMap t₂ u.1 = some (v₂ u) := Option.eq_some_of_isSome _
  have hker (a b : activeBag t₁) : f₁ (v₁ a) = f₁ (v₁ b) ↔ f₂ (v₂ a) = f₂ (v₂ b) := by
    rw [← same_cell_inducedChromaticWitness_iff t₁ f₁ (hv₁ a) (hv₁ b),
      ← same_cell_inducedChromaticWitness_iff t₂ f₂ (hv₂ a) (hv₂ b), hw]
  rcases exists_perm_comp_eq_of_ker_eq (fun u => f₁ (v₁ u)) (fun u => f₂ (v₂ u)) hker with ⟨π, hπ⟩
  let f₂' : (itdGraph t₂).Coloring (Fin c) :=
    SimpleGraph.Coloring.mk (fun y => π (f₂ y)) fun {_ _} hadj => π.injective.ne (f₂.valid hadj)
  let F_fun : ITDVert (.join t₁ t₂) → Fin c := fun z =>
    match z with | .inl x => f₁ x.1 | .inr y => f₂' y
  have hF_inl (x : ITDVert t₁) : F_fun (inlJoin t₁ t₂ x) = f₁ x := by
    cases h : inlJoin t₁ t₂ x with
    | inl z => simp [F_fun, (inlJoin_eq_inl_iff t₁ t₂ x z).mp h]
    | inr y =>
        change π (f₂ y) = f₁ x
        rcases (inlJoin_eq_inrJoin_iff t₁ t₂ x y).mp h with ⟨u, hxu, hyu⟩
        have hu_mem : u ∈ activeBag t₁ := (isSome_labelMap_iff t₁ u).mp (by rw [hxu]; rfl)
        have hx_eq : x = v₁ ⟨u, hu_mem⟩ := Option.some.inj (hxu.symm.trans (hv₁ ⟨u, hu_mem⟩))
        have hy_eq : y = v₂ ⟨u, hu_mem⟩ := Option.some.inj (hyu.symm.trans (hv₂ ⟨u, hu_mem⟩))
        rw [hx_eq, hy_eq]; exact hπ ⟨u, hu_mem⟩
  let F : (itdGraph (.join t₁ t₂)).Coloring (Fin c) :=
    SimpleGraph.Coloring.mk F_fun fun {a b} hadj => by
      rcases (itdGraph_join_adj t₁ t₂ a b).mp hadj with
        ⟨x₁, y₁, rfl, rfl, h₁⟩ | ⟨x₂, y₂, rfl, rfl, h₂⟩
      · rw [hF_inl x₁, hF_inl y₁]; exact f₁.valid h₁
      · exact f₂'.valid h₂
  have hfib : chromaticFiber (.join t₁ t₂) F = chromaticFiber t₁ f₁ := by
    funext col; ext u
    rw [chromaticFiber_def, chromaticFiber_def, Finset.mem_filter, Finset.mem_filter,
      activeBag_join, labelMap_join_inl, Option.map_map]
    refine and_congr_right fun _ => ?_
    have hcomp : ((F : ITDVert (.join t₁ t₂) → Fin c) ∘ inlJoin t₁ t₂) = f₁ := funext hF_inl
    rw [hcomp]
  exact ⟨F, by rw [inducedChromaticWitness_def, inducedChromaticWitness_def, hfib]⟩

/-- **Main Witness Characterization Theorem**: on every valid $k$-instructive tree decomposition
$\tau$, `evalWitnesses (chromaticNumberAtMostCore k c) τ` consists precisely of the active-bag
color-class partitions `inducedChromaticWitness τ f` induced by proper $c$-colorings `f` of
$G(\tau)$. -/
theorem mem_evalWitnesses_chromaticNumberAtMostCore_iff {k c : ℕ} {τ : ITDTerm k}
    (hτ : IsValidITD τ) (w : ChromaticWitness k) :
    w ∈ evalWitnesses (chromaticNumberAtMostCore k c) τ ↔
      ∃ f : (itdGraph τ).Coloring (Fin c), inducedChromaticWitness τ f = w := by
  induction τ generalizing w with
  | leaf =>
      have hempty (f : (itdGraph (.leaf : ITDTerm k)).Coloring (Fin c)) :
          inducedChromaticWitness .leaf f = ⟨∅⟩ := by
        apply ChromaticWitness.ext; ext cell; rw [mem_classes_inducedChromaticWitness_iff]
        simp only [Finset.notMem_empty, iff_false, not_and, not_exists]
        rintro hne col rfl
        rw [chromaticFiber_def, activeBag_leaf, Finset.filter_empty] at hne
        exact Finset.not_nonempty_empty hne
      simp only [evalWitnesses_leaf, chromaticNumberAtMostCore_initializeLeaf,
        chromaticNumberAtMostCore_clean, Finset.mem_singleton]
      exact ⟨fun h => ⟨SimpleGraph.Coloring.mk Empty.elim (fun {v} => Empty.elim v),
          h ▸ hempty _⟩, fun ⟨f, hf⟩ => hf.symm.trans (hempty f)⟩
  | introVertex u t ih =>
      obtain ⟨hu, ht⟩ := (isValidITD_introVertex_iff u t).mp hτ
      rw [evalWitnesses_introVertex, chromaticNumberAtMostCore_clean, Finset.mem_biUnion]
      constructor
      · rintro ⟨w₀, hw₀_mem, hw_mem⟩
        rcases (ih ht w₀).mp hw₀_mem with ⟨f, rfl⟩
        rw [chromaticNumberAtMostCore_introV, mem_chromaticIntroV_iff] at hw_mem
        rcases hw_mem with ⟨hlt, rfl⟩ | ⟨cell, hcell, rfl⟩
        · rcases (exists_empty_chromaticFiber_iff t f).mpr hlt with ⟨col₀, hempty⟩
          refine ⟨extendIntroVertexColoring u t f col₀, ?_⟩
          rw [inducedChromaticWitness_extendIntroVertexColoring hu f col₀]; simp [hempty]
        · obtain ⟨hcell_ne, col₀, rfl⟩ :=
            (mem_classes_inducedChromaticWitness_iff t f cell).mp hcell
          refine ⟨extendIntroVertexColoring u t f col₀, ?_⟩
          rw [inducedChromaticWitness_extendIntroVertexColoring hu f col₀]; simp [hcell_ne]
      · rintro ⟨F, rfl⟩
        let f : (itdGraph t).Coloring (Fin c) :=
          SimpleGraph.Coloring.mk (fun x => F (some x)) fun {x y} hadj =>
            F.valid ((itdGraph_introVertex_adj u t (some x) (some y)).mpr ⟨x, y, rfl, rfl, hadj⟩)
        have hF_eq : F = extendIntroVertexColoring u t f (F none) := by
          ext z; rcases z with _ | x <;> rfl
        refine ⟨inducedChromaticWitness t f, (ih ht _).mpr ⟨f, rfl⟩, ?_⟩
        rw [chromaticNumberAtMostCore_introV, mem_chromaticIntroV_iff, hF_eq,
          inducedChromaticWitness_extendIntroVertexColoring hu f (F none)]
        split_ifs with hne
        · exact Or.inr ⟨chromaticFiber t f (F none),
            (mem_classes_inducedChromaticWitness_iff t f _).mpr ⟨hne, F none, rfl⟩, rfl⟩
        · have hempty : chromaticFiber t f (F none) = ∅ :=
            Finset.not_nonempty_iff_eq_empty.mp hne
          exact Or.inl ⟨(exists_empty_chromaticFiber_iff t f).mp ⟨F none, hempty⟩, rfl⟩
  | forgetVertex u t ih =>
      obtain ⟨hu, ht⟩ := (isValidITD_forgetVertex_iff u t).mp hτ
      rw [evalWitnesses_forgetVertex, chromaticNumberAtMostCore_clean, Finset.mem_biUnion]
      let toChild (F : (itdGraph (.forgetVertex u t)).Coloring (Fin c)) :
          (itdGraph t).Coloring (Fin c) := SimpleGraph.Coloring.mk F fun hadj => F.valid hadj
      let fromChild (f : (itdGraph t).Coloring (Fin c)) :
          (itdGraph (.forgetVertex u t)).Coloring (Fin c) :=
        SimpleGraph.Coloring.mk f fun hadj => f.valid hadj
      have hfib_forget (f : (itdGraph t).Coloring (Fin c)) (col : Fin c) :
          chromaticFiber (.forgetVertex u t) (fromChild f) col =
            (chromaticFiber t f col).erase u := by
        ext w'
        rw [chromaticFiber_def, chromaticFiber_def, Finset.mem_filter, Finset.mem_erase,
          Finset.mem_filter, activeBag_forgetVertex, labelMap_forgetVertex]
        by_cases hwu : w' = u
        · subst hwu; simp
        · simp only [hwu, ↓reduceIte, Finset.mem_erase, ne_eq, not_false_eq_true, true_and]; rfl
      have hind_forget (f : (itdGraph t).Coloring (Fin c)) :
          inducedChromaticWitness (.forgetVertex u t) (fromChild f) =
            ⟨((inducedChromaticWitness t f).classes.image (·.erase u)).filter
              Finset.Nonempty⟩ := by
        apply ChromaticWitness.ext; ext cell
        rw [mem_classes_inducedChromaticWitness_iff, Finset.mem_filter, Finset.mem_image]
        constructor
        · rintro ⟨hne, col, rfl⟩; rw [hfib_forget] at hne ⊢
          exact ⟨⟨chromaticFiber t f col, (mem_classes_inducedChromaticWitness_iff t f _).mpr
            ⟨hne.mono (Finset.erase_subset _ _), col, rfl⟩, rfl⟩, hne⟩
        · rintro ⟨⟨cell₀, hcell₀, rfl⟩, hne⟩
          obtain ⟨_, col, rfl⟩ := (mem_classes_inducedChromaticWitness_iff t f cell₀).mp hcell₀
          exact ⟨hne, col, hfib_forget f col⟩
      constructor
      · rintro ⟨w₀, hw₀_mem, hw_mem⟩
        rcases (ih ht w₀).mp hw₀_mem with ⟨f, rfl⟩
        rw [chromaticNumberAtMostCore_forgetV, mem_chromaticForgetV_iff] at hw_mem
        exact ⟨fromChild f, hw_mem.2.trans (hind_forget f).symm |>.symm⟩
      · rintro ⟨F, rfl⟩
        let f := toChild F
        have hFF : fromChild f = F := by ext x; rfl
        rw [← hFF]
        rcases Option.isSome_iff_exists.mp ((isSome_labelMap_iff t u).mpr hu) with ⟨x, hx⟩
        refine ⟨inducedChromaticWitness t f, (ih ht _).mpr ⟨f, rfl⟩, ?_⟩
        rw [chromaticNumberAtMostCore_forgetV, mem_chromaticForgetV_iff]
        have hu_f : u ∈ chromaticFiber t f (f x) :=
          (mem_chromaticFiber_iff t f (f x) u).mpr ⟨x, hx, rfl⟩
        exact ⟨⟨chromaticFiber t f (f x),
          (mem_classes_inducedChromaticWitness_iff t f _).mpr ⟨⟨u, hu_f⟩, f x, rfl⟩, hu_f⟩,
          hind_forget f⟩
  | introEdge u v t ih =>
      obtain ⟨hu, hv, hne_uv, ht⟩ := (isValidITD_introEdge_iff u v t).mp hτ
      rcases Option.isSome_iff_exists.mp ((isSome_labelMap_iff t u).mpr hu) with ⟨x, hx⟩
      rcases Option.isSome_iff_exists.mp ((isSome_labelMap_iff t v).mpr hv) with ⟨y, hy⟩
      have hne_xy : x ≠ y := fun h => hne_uv (labelMap_injective t hx (h ▸ hy))
      rw [evalWitnesses_introEdge, chromaticNumberAtMostCore_clean, Finset.mem_biUnion]
      constructor
      · rintro ⟨w₀, hw₀_mem, hw_mem⟩
        rcases (ih ht w₀).mp hw₀_mem with ⟨f, rfl⟩
        rw [chromaticNumberAtMostCore_introE, mem_chromaticIntroE_iff] at hw_mem
        rcases hw_mem with ⟨hno_same, rfl⟩
        have hfxy : f x ≠ f y :=
          mt (same_cell_inducedChromaticWitness_iff t f hx hy).mpr hno_same
        let F : (itdGraph (.introEdge u v t)).Coloring (Fin c) :=
          SimpleGraph.Coloring.mk f fun {a b} hadj => by
            rcases (itdGraph_introEdge_adj u v t a b).mp hadj with
              h_old | ⟨x', y', hxu, hyv, _, hpair⟩
            · exact f.valid h_old
            · cases hxu.symm.trans hx; cases hyv.symm.trans hy
              rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact hfxy
              · exact hfxy.symm
        have hfib : chromaticFiber (.introEdge u v t) F = chromaticFiber t f := by
          funext col; ext w'
          rw [chromaticFiber_def, chromaticFiber_def, Finset.mem_filter, Finset.mem_filter,
            activeBag_introEdge, labelMap_introEdge]; rfl
        exact ⟨F, by rw [inducedChromaticWitness_def, inducedChromaticWitness_def, hfib]⟩
      · rintro ⟨F, rfl⟩
        let f : (itdGraph t).Coloring (Fin c) :=
          SimpleGraph.Coloring.mk F fun {a b} hadj =>
            F.valid ((itdGraph_introEdge_adj u v t a b).mpr (Or.inl hadj))
        have hfib : chromaticFiber (.introEdge u v t) F = chromaticFiber t f := by
          funext col; ext w'
          rw [chromaticFiber_def, chromaticFiber_def, Finset.mem_filter, Finset.mem_filter,
            activeBag_introEdge, labelMap_introEdge]; rfl
        have hind : inducedChromaticWitness (.introEdge u v t) F = inducedChromaticWitness t f := by
          rw [inducedChromaticWitness_def, inducedChromaticWitness_def, hfib]
        rw [hind]
        have hfxy : f x ≠ f y :=
          F.valid ((itdGraph_introEdge_adj u v t x y).mpr
            (Or.inr ⟨x, y, hx, hy, hne_xy, Or.inl ⟨rfl, rfl⟩⟩))
        refine ⟨inducedChromaticWitness t f, (ih ht _).mpr ⟨f, rfl⟩, ?_⟩
        rw [chromaticNumberAtMostCore_introE, mem_chromaticIntroE_iff]
        exact ⟨mt (same_cell_inducedChromaticWitness_iff t f hx hy).mp hfxy, rfl⟩
  | join t₁ t₂ ih₁ ih₂ =>
      obtain ⟨hbag, ht₁, ht₂⟩ := (isValidITD_join_iff t₁ t₂).mp hτ
      rw [evalWitnesses_join, chromaticNumberAtMostCore_clean, Finset.mem_biUnion]; constructor
      · rintro ⟨w₁, hw₁_mem, hw_mem⟩
        rw [Finset.mem_biUnion] at hw_mem; rcases hw_mem with ⟨w₂, hw₂_mem, hj_mem⟩
        rw [chromaticNumberAtMostCore_join, mem_chromaticJoin_iff] at hj_mem
        rcases hj_mem with ⟨rfl, rfl⟩
        rcases (ih₁ ht₁ w).mp hw₁_mem with ⟨f₁, rfl⟩
        rcases (ih₂ ht₂ (inducedChromaticWitness t₁ f₁)).mp hw₂_mem with ⟨f₂, hf₂⟩
        exact join_coloring_of_same_witness hbag f₁ f₂ hf₂.symm
      · rintro ⟨F, rfl⟩
        let f₁ : (itdGraph t₁).Coloring (Fin c) :=
          SimpleGraph.Coloring.mk (fun x => F (inlJoin t₁ t₂ x)) fun {x y} hadj =>
            F.valid ((itdGraph_join_adj t₁ t₂ _ _).mpr (Or.inl ⟨x, y, rfl, rfl, hadj⟩))
        let f₂ : (itdGraph t₂).Coloring (Fin c) :=
          SimpleGraph.Coloring.mk (fun y => F (inrJoin t₁ t₂ y)) fun {x y} hadj =>
            F.valid ((itdGraph_join_adj t₁ t₂ _ _).mpr (Or.inr ⟨x, y, rfl, rfl, hadj⟩))
        have hind₁ : inducedChromaticWitness t₁ f₁ = inducedChromaticWitness (.join t₁ t₂) F := by
          have hfib : chromaticFiber t₁ f₁ = chromaticFiber (.join t₁ t₂) F := by
            funext col; ext u
            rw [chromaticFiber_def, chromaticFiber_def, Finset.mem_filter, Finset.mem_filter,
              activeBag_join, labelMap_join_inl, Option.map_map]; rfl
          rw [inducedChromaticWitness_def, inducedChromaticWitness_def, hfib]
        have hind₂ : inducedChromaticWitness t₂ f₂ = inducedChromaticWitness (.join t₁ t₂) F := by
          have hfib : chromaticFiber t₂ f₂ = chromaticFiber (.join t₁ t₂) F := by
            funext col; ext u
            rw [chromaticFiber_def, chromaticFiber_def, Finset.mem_filter, Finset.mem_filter,
              activeBag_join, hbag, labelMap_join_inr t₁ t₂ hbag, Option.map_map]; rfl
          rw [inducedChromaticWitness_def, inducedChromaticWitness_def, hfib]
        refine ⟨inducedChromaticWitness (.join t₁ t₂) F, (ih₁ ht₁ _).mpr ⟨f₁, hind₁⟩, ?_⟩
        rw [Finset.mem_biUnion]
        exact ⟨inducedChromaticWitness (.join t₁ t₂) F, (ih₂ ht₂ _).mpr ⟨f₂, hind₂⟩,
          by simp [chromaticNumberAtMostCore_join]⟩

/-- **Soundness and Completeness of `ChromaticNumber_AtMost`**: on every valid $k$-instructive tree
decomposition $\tau$, `chromaticNumberAtMostCore k c` accepts $\tau$ if and only if $G(\tau)$ is
$c$-colorable. -/
theorem accepts_chromaticNumberAtMostCore_iff {k c : ℕ} {τ : ITDTerm k} (hτ : IsValidITD τ) :
    accepts (chromaticNumberAtMostCore k c) τ ↔ (itdGraph τ).Colorable c := by
  rw [accepts_iff, finalWitnesses_chromaticNumberAtMostCore]
  exact ⟨fun ⟨w, hw⟩ =>
      let ⟨f, _⟩ := (mem_evalWitnesses_chromaticNumberAtMostCore_iff hτ w).mp hw; ⟨f⟩,
    fun ⟨f⟩ => ⟨inducedChromaticWitness τ f,
      (mem_evalWitnesses_chromaticNumberAtMostCore_iff hτ _).mpr ⟨f, rfl⟩⟩⟩

/-- Boolean evaluation form of soundness and completeness for `ChromaticNumber_AtMost`. -/
theorem acceptsBool_chromaticNumberAtMostCore_eq_true_iff {k c : ℕ} {τ : ITDTerm k}
    (hτ : IsValidITD τ) :
    acceptsBool (chromaticNumberAtMostCore k c) τ = true ↔ (itdGraph τ).Colorable c := by
  rw [acceptsBool_eq_true_iff, accepts_chromaticNumberAtMostCore_iff hτ]

/-- The numerical invariant of `ChromaticNumber_AtMost` equals `1` on accepted terms and `0`
otherwise. -/
theorem evalInv_chromaticNumberAtMostCore (k c : ℕ) (τ : ITDTerm k) :
    evalInv (chromaticNumberAtMostCore k c) τ =
      if accepts (chromaticNumberAtMostCore k c) τ then 1 else 0 :=
  evalInv_of_bool (chromaticNumberAtMostCore_coreType k c) τ

/-- **Decomposition-Independence of `ChromaticNumber_AtMost`**: `chromaticNumberAtMostCore k c`
produces identical acceptance decisions and invariant values across all valid $k$-ITDs evaluating
to isomorphic simple graphs. -/
theorem isIsoInvariant_chromaticNumberAtMostCore (k c : ℕ) :
    IsIsoInvariant (chromaticNumberAtMostCore k c) := by
  rw [isIsoInvariant_def]; intro τ₁ τ₂ h₁ h₂ ⟨e⟩
  have hacc : accepts (chromaticNumberAtMostCore k c) τ₁ ↔
      accepts (chromaticNumberAtMostCore k c) τ₂ := by
    rw [accepts_chromaticNumberAtMostCore_iff h₁, accepts_chromaticNumberAtMostCore_iff h₂]
    exact ⟨SimpleGraph.Colorable.of_hom e.symm.toHom, SimpleGraph.Colorable.of_hom e.toHom⟩
  refine ⟨hacc, ?_⟩; rw [evalInv_chromaticNumberAtMostCore, evalInv_chromaticNumberAtMostCore]
  by_cases h : accepts (chromaticNumberAtMostCore k c) τ₁
  · have h' := hacc.mp h; simp only [h, h', ↓reduceIte]
  · have h' := mt hacc.mpr h; simp only [h, h', ↓reduceIte]

/-- **Relabel-Equivariance of `ChromaticNumber_AtMost`**: all transition functions of
`chromaticNumberAtMostCore k c` commute with label permutations $\sigma \in S_{k+1}$ and witness
relabeling `ChromaticWitness.relabel`. -/
theorem isRelabelEquivariant_chromaticNumberAtMostCore (k c : ℕ) :
    IsRelabelEquivariant (chromaticNumberAtMostCore k c) ChromaticWitness.relabel where
  initializeLeaf_relabel σ := by simp
  introV_relabel σ u B w := by
    have hinj : Function.Injective (fun s : Finset (Fin (k + 1)) => s.map σ.toEmbedding) :=
      fun _ _ h => Finset.map_inj.mp h
    ext w'
    simp only [chromaticNumberAtMostCore_introV, Finset.mem_image, mem_chromaticIntroV_iff,
      ChromaticWitness.card_classes_relabel]
    constructor
    · rintro (⟨hlt, rfl⟩ | ⟨cell', hcell', rfl⟩)
      · refine ⟨⟨insert {u} w.classes⟩, Or.inl ⟨hlt, rfl⟩, ChromaticWitness.ext ?_⟩
        simp [ChromaticWitness.classes_relabel, Finset.image_insert]
      · rcases Finset.mem_image.mp hcell' with ⟨cell, hcell, rfl⟩
        refine ⟨⟨insert (insert u cell) (w.classes.erase cell)⟩, Or.inr ⟨cell, hcell, rfl⟩,
          ChromaticWitness.ext ?_⟩
        simp [ChromaticWitness.classes_relabel, Finset.image_insert, Finset.map_insert,
          Finset.image_erase hinj]
    · rintro ⟨_, ⟨hlt, rfl⟩ | ⟨cell, hcell, rfl⟩, rfl⟩
      · refine Or.inl ⟨hlt, ChromaticWitness.ext ?_⟩
        simp [ChromaticWitness.classes_relabel, Finset.image_insert]
      · refine Or.inr ⟨cell.map σ.toEmbedding, Finset.mem_image_of_mem _ hcell,
          ChromaticWitness.ext ?_⟩
        simp [ChromaticWitness.classes_relabel, Finset.image_insert, Finset.map_insert,
          Finset.image_erase hinj]
  forgetV_relabel σ u B w := by
    have hmap_erase (cell : Finset (Fin (k + 1))) :
        (cell.map σ.toEmbedding).erase (σ u) = (cell.erase u).map σ.toEmbedding := by
      ext z; simp only [Finset.mem_erase, Finset.mem_map_equiv, ne_eq]
      exact ⟨fun ⟨hne, hm⟩ => ⟨fun h => hne (by rw [← h, σ.apply_symm_apply]), hm⟩,
        fun ⟨hne, hm⟩ => ⟨fun h => hne (by rw [h, σ.symm_apply_apply]), hm⟩⟩
    have hex_iff : (∃ cell' ∈ (w.relabel σ).classes, σ u ∈ cell') ↔
        ∃ cell ∈ w.classes, u ∈ cell := by
      simp only [ChromaticWitness.classes_relabel, Finset.mem_image]
      exact ⟨fun ⟨_, ⟨cell, hc, rfl⟩, hu⟩ => ⟨cell, hc, (Finset.mem_map' _).mp hu⟩,
        fun ⟨cell, hc, hu⟩ => ⟨cell.map σ.toEmbedding, ⟨cell, hc, rfl⟩,
          (Finset.mem_map' _).mpr hu⟩⟩
    have herase_eq :
        (((w.relabel σ).classes.image (fun cell' => cell'.erase (σ u))).filter Finset.Nonempty) =
          (((w.classes.image (fun cell => cell.erase u)).filter Finset.Nonempty).image
            (fun cell => cell.map σ.toEmbedding)) := by
      ext s'
      simp only [ChromaticWitness.classes_relabel, Finset.mem_filter, Finset.mem_image]
      constructor
      · rintro ⟨⟨_, ⟨cell, hc, rfl⟩, rfl⟩, hne⟩
        rw [hmap_erase cell] at hne ⊢
        exact ⟨cell.erase u, ⟨⟨cell, hc, rfl⟩, Finset.map_nonempty.mp hne⟩, rfl⟩
      · rintro ⟨_, ⟨⟨cell, hc, rfl⟩, hne⟩, rfl⟩
        exact ⟨⟨cell.map σ.toEmbedding, ⟨cell, hc, rfl⟩, hmap_erase cell⟩,
          Finset.map_nonempty.mpr hne⟩
    ext w'
    simp only [chromaticNumberAtMostCore_forgetV, Finset.mem_image, mem_chromaticForgetV_iff,
      hex_iff, herase_eq]
    constructor
    · rintro ⟨hex, rfl⟩
      exact ⟨⟨(w.classes.image (·.erase u)).filter Finset.Nonempty⟩, ⟨hex, rfl⟩,
        ChromaticWitness.ext (by simp [ChromaticWitness.classes_relabel])⟩
    · rintro ⟨_, ⟨hex, rfl⟩, rfl⟩
      exact ⟨hex, ChromaticWitness.ext (by simp [ChromaticWitness.classes_relabel])⟩
  introE_relabel σ u v B w := by
    have hex_iff : (∃ cell' ∈ (w.relabel σ).classes, σ u ∈ cell' ∧ σ v ∈ cell') ↔
        ∃ cell ∈ w.classes, u ∈ cell ∧ v ∈ cell := by
      simp only [ChromaticWitness.classes_relabel, Finset.mem_image]
      exact ⟨fun ⟨_, ⟨cell, hc, rfl⟩, hu, hv⟩ =>
          ⟨cell, hc, (Finset.mem_map' _).mp hu, (Finset.mem_map' _).mp hv⟩,
        fun ⟨cell, hc, hu, hv⟩ => ⟨cell.map σ.toEmbedding, ⟨cell, hc, rfl⟩,
          (Finset.mem_map' _).mpr hu, (Finset.mem_map' _).mpr hv⟩⟩
    ext w'
    simp only [chromaticNumberAtMostCore_introE, Finset.mem_image, mem_chromaticIntroE_iff, hex_iff]
    exact ⟨fun ⟨hno, h⟩ => ⟨w, ⟨hno, rfl⟩, h.symm⟩, fun ⟨_, ⟨hno, rfl⟩, h⟩ => ⟨hno, h.symm⟩⟩
  join_relabel σ B w₁ w₂ := by
    ext w'
    simp only [chromaticNumberAtMostCore_join, Finset.mem_image, mem_chromaticJoin_iff,
      (ChromaticWitness.relabel_injective σ).eq_iff]
    exact ⟨fun ⟨heq, h⟩ => ⟨w₁, ⟨heq, rfl⟩, h.symm⟩, fun ⟨_, ⟨heq, rfl⟩, h⟩ => ⟨heq, h.symm⟩⟩
  clean_relabel _ _ := rfl
  isFinalWitness_relabel _ _ _ := rfl
  inv_relabel _ _ _ := rfl

/-! ### 4. Set-Partition Structure and Bell-Number Witness-Set Ceilings -/

/-- The canonical `Finpartition (activeBag τ)` formed by the nonempty active-bag color fibers of a
proper $c$-coloring `f` of `itdGraph τ`. -/
def inducedFinpartition {k c : ℕ} (τ : ITDTerm k)
    (f : (itdGraph τ).Coloring (Fin c)) : Finpartition (activeBag τ) :=
  Finpartition.ofExistsUnique (inducedChromaticWitness τ f).classes
    (fun cell hcell u hu => by
      obtain ⟨_, col, rfl⟩ := (mem_classes_inducedChromaticWitness_iff τ f cell).mp hcell
      rw [chromaticFiber_def] at hu; exact (Finset.mem_filter.mp hu).1)
    (fun u hu => by
      rcases Option.isSome_iff_exists.mp ((isSome_labelMap_iff τ u).mpr hu) with ⟨x, hx⟩
      have hu_f : u ∈ chromaticFiber τ f (f x) :=
        (mem_chromaticFiber_iff τ f (f x) u).mpr ⟨x, hx, rfl⟩
      refine ⟨chromaticFiber τ f (f x),
        ⟨(mem_classes_inducedChromaticWitness_iff τ f _).mpr ⟨⟨u, hu_f⟩, f x, rfl⟩, hu_f⟩, ?_⟩
      rintro cell ⟨hcell, hu_cell⟩
      obtain ⟨_, col, rfl⟩ := (mem_classes_inducedChromaticWitness_iff τ f cell).mp hcell
      obtain ⟨x', hx', hfx'⟩ := (mem_chromaticFiber_iff τ f col u).mp hu_cell
      cases hx'.symm.trans hx; rw [hfx'])
    (fun hempty => Finset.not_nonempty_empty
      ((mem_classes_inducedChromaticWitness_iff τ f ∅).mp hempty).1)

@[simp, grind =] theorem parts_inducedFinpartition {k c : ℕ} (τ : ITDTerm k)
    (f : (itdGraph τ).Coloring (Fin c)) :
    (inducedFinpartition τ f).parts = (inducedChromaticWitness τ f).classes := by
  unfold inducedFinpartition; rfl

/-- Every witness `w ∈ evalWitnesses (chromaticNumberAtMostCore k c) τ` on a valid $k$-ITD $\tau$
is a `Finpartition` of `activeBag τ` into at most $c$ nonempty color classes. -/
theorem exists_finpartition_of_mem_evalWitnesses {k c : ℕ} {τ : ITDTerm k}
    (hτ : IsValidITD τ) {w : ChromaticWitness k}
    (hw : w ∈ evalWitnesses (chromaticNumberAtMostCore k c) τ) :
    (∃ P : Finpartition (activeBag τ), P.parts = w.classes) ∧ w.classes.card ≤ c := by
  rcases (mem_evalWitnesses_chromaticNumberAtMostCore_iff hτ w).mp hw with ⟨f, rfl⟩
  exact ⟨⟨inducedFinpartition τ f, parts_inducedFinpartition τ f⟩,
    card_classes_inducedChromaticWitness_le τ f⟩

private theorem monotone_nat_bell : Monotone Nat.bell := by
  refine monotone_nat_of_le_succ fun n => ?_; rw [Nat.bell_succ]
  simpa using Finset.single_le_sum (f := fun i => n.choose i * (n - i).bell)
    (fun _ _ => Nat.zero_le _) (Finset.mem_Iic.mpr (Nat.zero_le n))

/-- **Bell-Number Bag Ceiling**: on every valid $k$-instructive tree decomposition $\tau$, the
number of witnesses in `evalWitnesses (chromaticNumberAtMostCore k c) τ` is at most the Bell number
$B_{|B(\tau)|}$ of set partitions of `activeBag τ`. -/
theorem card_evalWitnesses_chromaticNumberAtMostCore_le_bell_activeBag {k c : ℕ}
    {τ : ITDTerm k} (hτ : IsValidITD τ) :
    (evalWitnesses (chromaticNumberAtMostCore k c) τ).card ≤ Nat.bell (activeBag τ).card := by
  classical
  let toPart : {w // w ∈ evalWitnesses (chromaticNumberAtMostCore k c) τ} →
      Finpartition (activeBag τ) :=
    fun w => Classical.choose (exists_finpartition_of_mem_evalWitnesses hτ w.2).1
  have hparts (w : {w // w ∈ evalWitnesses (chromaticNumberAtMostCore k c) τ}) :
      (toPart w).parts = w.1.classes :=
    Classical.choose_spec (exists_finpartition_of_mem_evalWitnesses hτ w.2).1
  have hinj : Function.Injective toPart := fun w₁ w₂ heq =>
    Subtype.ext (ChromaticWitness.ext (by rw [← hparts w₁, ← hparts w₂, heq]))
  simpa [Finpartition.card_finpartition] using Fintype.card_le_of_injective toPart hinj

/-- **Bell-Number Width Ceiling**: on every valid $k$-ITD $\tau$, the root witness set of
`chromaticNumberAtMostCore k c` has size at most $B_{k+1}$. -/
theorem card_evalWitnesses_chromaticNumberAtMostCore_le_bell {k c : ℕ}
    {τ : ITDTerm k} (hτ : IsValidITD τ) :
    (evalWitnesses (chromaticNumberAtMostCore k c) τ).card ≤ Nat.bell (k + 1) :=
  (card_evalWitnesses_chromaticNumberAtMostCore_le_bell_activeBag hτ).trans
    (monotone_nat_bell (card_activeBag_le τ))

private theorem maxWitnessSetSize_le_of_valid_bound {k : ℕ} {W : Type*} [DecidableEq W]
    (core : DPCore k W) {M : ℕ}
    (hbound : ∀ {t : ITDTerm k}, IsValidITD t → (evalWitnesses core t).card ≤ M)
    {τ : ITDTerm k} (hτ : IsValidITD τ) : maxWitnessSetSize core τ ≤ M := by
  induction τ with
  | leaf => rw [maxWitnessSetSize_leaf]; exact hbound isValidITD_leaf
  | introVertex u t ih =>
      rw [maxWitnessSetSize_introVertex]
      exact max_le (hbound hτ) (ih ((isValidITD_introVertex_iff u t).mp hτ).2)
  | forgetVertex u t ih =>
      rw [maxWitnessSetSize_forgetVertex]
      exact max_le (hbound hτ) (ih ((isValidITD_forgetVertex_iff u t).mp hτ).2)
  | introEdge u v t ih =>
      rw [maxWitnessSetSize_introEdge]
      exact max_le (hbound hτ) (ih ((isValidITD_introEdge_iff u v t).mp hτ).2.2.2)
  | join t₁ t₂ ih₁ ih₂ =>
      obtain ⟨_, ht₁, ht₂⟩ := (isValidITD_join_iff t₁ t₂).mp hτ; rw [maxWitnessSetSize_join]
      exact max_le (hbound hτ) (max_le (ih₁ ht₁) (ih₂ ht₂))

/-- Across all subtrees of any valid $k$-ITD $\tau$, `maxWitnessSetSize` for
`chromaticNumberAtMostCore k c` never exceeds the Bell number $B_{k+1}$. -/
theorem maxWitnessSetSize_chromaticNumberAtMostCore_le_bell {k c : ℕ}
    {τ : ITDTerm k} (hτ : IsValidITD τ) :
    maxWitnessSetSize (chromaticNumberAtMostCore k c) τ ≤ Nat.bell (k + 1) :=
  maxWitnessSetSize_le_of_valid_bound _ card_evalWitnesses_chromaticNumberAtMostCore_le_bell hτ

private theorem nat_bell_three : Nat.bell 3 = 5 := by
  have h2 : Finset.Iic 2 = {0, 1, 2} := by decide
  rw [Nat.bell_succ 2, h2]; simp [Nat.bell_two, Nat.bell_one, Nat.bell_zero]

private theorem nat_bell_four : Nat.bell 4 = 15 := by
  have h3 : Finset.Iic 3 = {0, 1, 2, 3} := by decide
  have hc1 : (3 : ℕ).choose 1 = 3 := by decide
  rw [Nat.bell_succ 3, h3]; simp [hc1, nat_bell_three, Nat.bell_two, Nat.bell_one, Nat.bell_zero]

/-- Explicit evaluation of the fifth Bell number $B_5 = 52$. -/
theorem nat_bell_five : Nat.bell 5 = 52 := by
  have h4 : Finset.Iic 4 = {0, 1, 2, 3, 4} := by decide
  have hc1 : (4 : ℕ).choose 1 = 4 := by decide
  have hc2 : (4 : ℕ).choose 2 = 6 := by decide
  rw [Nat.bell_succ 4, h4]
  simp [hc1, hc2, nat_bell_four, nat_bell_three, Nat.bell_two, Nat.bell_one, Nat.bell_zero]

/-- On every valid $4$-ITD $\tau$, `evalWitnesses (chromaticNumberAtMostCore 4 5) τ` has size at
most $B_5 = 52$. -/
theorem card_evalWitnesses_chromaticNumberAtMostCore_four_five_le {τ : ITDTerm 4}
    (hτ : IsValidITD τ) : (evalWitnesses (chromaticNumberAtMostCore 4 5) τ).card ≤ 52 := by
  simpa [nat_bell_five] using card_evalWitnesses_chromaticNumberAtMostCore_le_bell (c := 5) hτ

/-- On every valid $4$-ITD $\tau$, `maxWitnessSetSize (chromaticNumberAtMostCore 4 5) τ` is at most
$52$. -/
theorem maxWitnessSetSize_chromaticNumberAtMostCore_four_five_le {τ : ITDTerm 4}
    (hτ : IsValidITD τ) : maxWitnessSetSize (chromaticNumberAtMostCore 4 5) τ ≤ 52 := by
  simpa [nat_bell_five] using maxWitnessSetSize_chromaticNumberAtMostCore_le_bell (c := 5) hτ

private def discreteFinpartition {α : Type*} [DecidableEq α] (B : Finset α) : Finpartition B :=
  Finpartition.ofExistsUnique (B.image ({·}))
    (fun cell hcell x hx => by
      rcases Finset.mem_image.mp hcell with ⟨y, hy, rfl⟩
      simpa using (Finset.mem_singleton.mp hx ▸ hy))
    (fun x hx => ⟨{x}, ⟨Finset.mem_image_of_mem _ hx, Finset.mem_singleton_self x⟩, by
      rintro cell ⟨hcell, hx_c⟩; rcases Finset.mem_image.mp hcell with ⟨y, _, rfl⟩
      rw [Finset.mem_singleton.mp hx_c]⟩)
    (fun hempty => by
      rcases Finset.mem_image.mp hempty with ⟨y, _, h⟩; exact Finset.singleton_ne_empty y h)

private theorem nat_bell_lt_bell_succ {n : ℕ} (hn : 1 ≤ n) : Nat.bell n < Nat.bell (n + 1) := by
  rw [Nat.bell_succ]
  have h0 : 0 ∈ Finset.Iic n := Finset.mem_Iic.mpr (Nat.zero_le n)
  have hn_mem : n ∈ (Finset.Iic n).erase 0 :=
    Finset.mem_erase.mpr ⟨by omega, Finset.mem_Iic.mpr le_rfl⟩
  rw [← Finset.add_sum_erase _ _ h0]
  have hterm0 : n.choose 0 * (n - 0).bell = n.bell := by simp
  have htermn : 1 ≤ n.choose n * (n - n).bell := by simp
  have hle := Finset.single_le_sum (f := fun x => n.choose x * (n - x).bell)
    (fun _ _ => Nat.zero_le _) hn_mem
  omega

/-- Sharp witness-set ceiling when $c \le k$ and $1 \le k$: the discrete $(k + 1)$-block partition
of a full $(k + 1)$-element bag exceeds the color bound $c$, capping the witness-set size at
$B_{k+1} - 1$. -/
theorem card_evalWitnesses_chromaticNumberAtMostCore_le_bell_sub_one {k c : ℕ}
    (hk : 1 ≤ k) (hck : c ≤ k) {τ : ITDTerm k} (hτ : IsValidITD τ) :
    (evalWitnesses (chromaticNumberAtMostCore k c) τ).card ≤ Nat.bell (k + 1) - 1 := by
  classical
  have hbag_le : (activeBag τ).card ≤ k + 1 := card_activeBag_le τ
  by_cases hfull : (activeBag τ).card = k + 1
  · let S := evalWitnesses (chromaticNumberAtMostCore k c) τ
    let toPart : {w // w ∈ S} → Finpartition (activeBag τ) :=
      fun w => Classical.choose (exists_finpartition_of_mem_evalWitnesses hτ w.2).1
    have hparts (w : {w // w ∈ S}) : (toPart w).parts = w.1.classes :=
      Classical.choose_spec (exists_finpartition_of_mem_evalWitnesses hτ w.2).1
    have hinj : Function.Injective toPart := fun w₁ w₂ heq =>
      Subtype.ext (ChromaticWitness.ext (by rw [← hparts w₁, ← hparts w₂, heq]))
    let P₀ := discreteFinpartition (activeBag τ)
    have hsub : Finset.univ.image toPart ⊆
        (Finset.univ : Finset (Finpartition (activeBag τ))).erase P₀ := by
      intro P hP; rcases Finset.mem_image.mp hP with ⟨w, _, rfl⟩
      refine Finset.mem_erase.mpr ⟨fun heq => ?_, Finset.mem_univ _⟩
      have hcard_eq : (toPart w).parts.card = k + 1 := by
        rw [heq]; exact (Finset.card_image_of_injective _ Finset.singleton_injective).trans hfull
      rw [hparts w] at hcard_eq
      have hle_c := (exists_finpartition_of_mem_evalWitnesses hτ w.2).2; omega
    have hcard_img : (Finset.univ.image toPart).card = S.card := by
      rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_coe]
    have hcard_erase :
        ((Finset.univ : Finset (Finpartition (activeBag τ))).erase P₀).card =
          Nat.bell (k + 1) - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ P₀), Finset.card_univ,
        Finpartition.card_finpartition, hfull]
    exact hcard_img ▸ hcard_erase ▸ Finset.card_le_card hsub
  · have hle_k : (evalWitnesses (chromaticNumberAtMostCore k c) τ).card ≤ Nat.bell k :=
      (card_evalWitnesses_chromaticNumberAtMostCore_le_bell_activeBag hτ).trans
        (monotone_nat_bell (by omega))
    have hlt := nat_bell_lt_bell_succ hk; omega

/-- On every valid $4$-ITD $\tau$, `evalWitnesses (chromaticNumberAtMostCore 4 4) τ` has size at
most $B_5 - 1 = 51$. -/
theorem card_evalWitnesses_chromaticNumberAtMostCore_four_four_le {τ : ITDTerm 4}
    (hτ : IsValidITD τ) : (evalWitnesses (chromaticNumberAtMostCore 4 4) τ).card ≤ 51 := by
  simpa [nat_bell_five] using
    card_evalWitnesses_chromaticNumberAtMostCore_le_bell_sub_one (by omega) le_rfl hτ

/-- On every valid $4$-ITD $\tau$, `maxWitnessSetSize (chromaticNumberAtMostCore 4 4) τ` is at most
$51$. -/
theorem maxWitnessSetSize_chromaticNumberAtMostCore_four_four_le {τ : ITDTerm 4}
    (hτ : IsValidITD τ) : maxWitnessSetSize (chromaticNumberAtMostCore 4 4) τ ≤ 51 :=
  maxWitnessSetSize_le_of_valid_bound _ card_evalWitnesses_chromaticNumberAtMostCore_four_four_le hτ

/-! ### 5. $(k + 1)$-Colorability via DP-Core, the $K_5$ Counterexample, and Diamond Checking -/

/-- The discrete `ChromaticWitness` placing every active label in `B` into its own singleton color
class. -/
def discreteChromaticWitness {k : ℕ} (B : Finset (Fin (k + 1))) : ChromaticWitness k where
  classes := B.image ({·})

theorem discreteChromaticWitness_def {k : ℕ} (B : Finset (Fin (k + 1))) :
    discreteChromaticWitness B = ⟨B.image ({·})⟩ := by unfold discreteChromaticWitness; rfl

@[simp, grind =] theorem classes_discreteChromaticWitness {k : ℕ} (B : Finset (Fin (k + 1))) :
    (discreteChromaticWitness B).classes = B.image ({·}) := by unfold discreteChromaticWitness; rfl

/-- The discrete `ChromaticWitness` on active bag `B` has `B.card` singleton color classes. -/
@[grind =] theorem card_classes_discreteChromaticWitness {k : ℕ} (B : Finset (Fin (k + 1))) :
    (discreteChromaticWitness B).classes.card = B.card := by
  rw [classes_discreteChromaticWitness]
  exact Finset.card_image_of_injective B Finset.singleton_injective

/-- Inductive DP-core invariant: for color bound $c = k + 1$, the discrete singleton partition
`discreteChromaticWitness (activeBag τ)` survives at the root of every valid $k$-ITD $\tau$. -/
theorem discreteChromaticWitness_mem_evalWitnesses {k : ℕ} {τ : ITDTerm k}
    (hτ : IsValidITD τ) :
    discreteChromaticWitness (activeBag τ) ∈
      evalWitnesses (chromaticNumberAtMostCore k (k + 1)) τ := by
  induction τ with
  | leaf => simp [discreteChromaticWitness]
  | introVertex u t ih =>
      obtain ⟨hu, ht⟩ := (isValidITD_introVertex_iff u t).mp hτ
      rw [evalWitnesses_introVertex, chromaticNumberAtMostCore_clean, Finset.mem_biUnion]
      refine ⟨discreteChromaticWitness (activeBag t), ih ht, ?_⟩
      rw [chromaticNumberAtMostCore_introV, mem_chromaticIntroV_iff]
      have hcard_lt : (activeBag t).card < k + 1 := by
        have hle : (insert u (activeBag t)).card ≤ k + 1 := by
          simpa using Finset.card_le_univ (insert u (activeBag t))
        rw [Finset.card_insert_of_notMem hu] at hle; omega
      refine Or.inl ⟨by rwa [card_classes_discreteChromaticWitness], ChromaticWitness.ext ?_⟩
      simp [Finset.image_insert]
  | forgetVertex u t ih =>
      obtain ⟨hu, ht⟩ := (isValidITD_forgetVertex_iff u t).mp hτ
      rw [evalWitnesses_forgetVertex, chromaticNumberAtMostCore_clean, Finset.mem_biUnion]
      refine ⟨discreteChromaticWitness (activeBag t), ih ht, ?_⟩
      rw [chromaticNumberAtMostCore_forgetV, mem_chromaticForgetV_iff]
      refine ⟨⟨{u}, by rw [classes_discreteChromaticWitness]; exact Finset.mem_image_of_mem _ hu,
        Finset.mem_singleton_self u⟩, ChromaticWitness.ext ?_⟩
      ext cell
      simp only [activeBag_forgetVertex, classes_discreteChromaticWitness, Finset.mem_filter,
        Finset.mem_image, Finset.mem_erase]
      constructor
      · rintro ⟨v, ⟨hne, hv⟩, rfl⟩
        exact ⟨⟨{v}, ⟨v, hv, rfl⟩, by simp [Finset.erase_eq_of_notMem, hne.symm]⟩,
          Finset.singleton_nonempty v⟩
      · rintro ⟨⟨_, ⟨v, hv, rfl⟩, rfl⟩, hne⟩
        by_cases hvu : v = u
        · subst hvu; simp at hne
        · exact ⟨v, ⟨hvu, hv⟩, by simp [Finset.erase_eq_of_notMem, Ne.symm hvu]⟩
  | introEdge u v t ih =>
      obtain ⟨_, _, hne_uv, ht⟩ := (isValidITD_introEdge_iff u v t).mp hτ
      rw [evalWitnesses_introEdge, chromaticNumberAtMostCore_clean, Finset.mem_biUnion]
      refine ⟨discreteChromaticWitness (activeBag t), ih ht, ?_⟩
      rw [chromaticNumberAtMostCore_introE, mem_chromaticIntroE_iff, activeBag_introEdge]
      refine ⟨?_, rfl⟩; rintro ⟨cell, hcell, hu_c, hv_c⟩
      rw [classes_discreteChromaticWitness] at hcell
      rcases Finset.mem_image.mp hcell with ⟨z, _, rfl⟩
      exact hne_uv ((Finset.mem_singleton.mp hu_c).trans (Finset.mem_singleton.mp hv_c).symm)
  | join t₁ t₂ ih₁ ih₂ =>
      obtain ⟨hbag, ht₁, ht₂⟩ := (isValidITD_join_iff t₁ t₂).mp hτ
      rw [evalWitnesses_join, chromaticNumberAtMostCore_clean, Finset.mem_biUnion]
      refine ⟨discreteChromaticWitness (activeBag t₁), ih₁ ht₁, ?_⟩; rw [Finset.mem_biUnion]
      exact ⟨discreteChromaticWitness (activeBag t₁), hbag ▸ ih₂ ht₂,
        by simp [chromaticNumberAtMostCore_join, activeBag_join]⟩

/-- Every valid $k$-ITD is accepted by `chromaticNumberAtMostCore k (k + 1)`. -/
theorem accepts_chromaticNumberAtMostCore_succ (k : ℕ) {τ : ITDTerm k} (hτ : IsValidITD τ) :
    accepts (chromaticNumberAtMostCore k (k + 1)) τ := by
  rw [accepts_iff, finalWitnesses_chromaticNumberAtMostCore]
  exact ⟨discreteChromaticWitness (activeBag τ), discreteChromaticWitness_mem_evalWitnesses hτ⟩

/-- **Treewidth Coloring Theorem via `ChromaticNumber_AtMost`**: every finite simple graph of
treewidth at most $k$ is $(k + 1)$-colorable, proved by combining width-ITD equivalence with the
discrete-partition acceptance of `chromaticNumberAtMostCore k (k + 1)`. -/
theorem colorable_of_treewidth_le {V : Type*} [Finite V] (G : SimpleGraph V) {k : ℕ}
    (htw : G.treewidth ≤ k) : G.Colorable (k + 1) := by
  rcases treewidth_le_iff_exists_isValidITD.mp htw with ⟨τ, hτ, ⟨e⟩⟩
  exact SimpleGraph.Colorable.of_hom e.symm.toHom
    ((accepts_chromaticNumberAtMostCore_iff hτ).mp (accepts_chromaticNumberAtMostCore_succ k hτ))

/-- Every valid $4$-ITD is accepted by `chromaticNumberAtMostCore 4 5`. -/
theorem accepts_chromaticNumberAtMostCore_four_five {τ : ITDTerm 4} (hτ : IsValidITD τ) :
    accepts (chromaticNumberAtMostCore 4 5) τ := accepts_chromaticNumberAtMostCore_succ 4 hτ

/-- Every finite simple graph of treewidth at most $4$ is $5$-colorable. -/
theorem colorable_five_of_treewidth_le_four {V : Type*} [Finite V] (G : SimpleGraph V)
    (htw : G.treewidth ≤ 4) : G.Colorable 5 := colorable_of_treewidth_le G htw

/-- The complete graph $K_5$ on `Fin 5` has treewidth exactly $4$. -/
theorem treewidth_completeGraph_fin_five :
    (SimpleGraph.completeGraph (Fin 5)).treewidth = 4 := by
  simp [SimpleGraph.treewidth_completeGraph_fin]

/-- The complete graph $K_5$ on `Fin 5` is not $4$-colorable. -/
theorem not_colorable_four_completeGraph_fin_five :
    ¬(SimpleGraph.completeGraph (Fin 5)).Colorable 4 := by
  rintro ⟨f⟩
  have hinj : Function.Injective f := fun i j hij => by by_contra hne; exact f.valid hne hij
  have hcard := Fintype.card_le_of_injective f hinj; simp at hcard

/-- Explicit 15-node valid $4$-IPD / $4$-ITD constructing the complete graph $K_5$. -/
@[expose] def k5ITD : ITDTerm 4 :=
  .introEdge 3 4 (.introEdge 2 4 (.introEdge 2 3 (.introEdge 1 4 (.introEdge 1 3
    (.introEdge 1 2 (.introEdge 0 4 (.introEdge 0 3 (.introEdge 0 2 (.introEdge 0 1
      (.introVertex 4 (.introVertex 3 (.introVertex 2
        (.introVertex 1 (.introVertex 0 .leaf))))))))))))))

/-- `k5ITD` is a valid $4$-IPD. -/
theorem isValidIPD_k5ITD : IsValidIPD k5ITD := by decide

/-- `k5ITD` is a valid $4$-ITD. -/
theorem isValidITD_k5ITD : IsValidITD k5ITD := isValidIPD_k5ITD.isValidITD

/-- Explicit bijection between the 5 vertices constructed by `k5ITD` and `Fin 5`. -/
def k5ITDVertEquiv : ITDVert k5ITD ≃ Fin 5 where
  toFun
    | some (some (some (some none))) => 0 | some (some (some none)) => 1
    | some (some none) => 2 | some none => 3 | none => 4
    | some (some (some (some (some e)))) => Empty.elim e
  invFun
    | ⟨0, _⟩ => some (some (some (some none))) | ⟨1, _⟩ => some (some (some none))
    | ⟨2, _⟩ => some (some none) | ⟨3, _⟩ => some none | ⟨4, _⟩ => none
  left_inv x := by rcases x with _ | _ | _ | _ | _ | e <;> first | rfl | exact Empty.elim e
  right_inv i := by fin_cases i <;> rfl

/-- Graph isomorphism witnessing that `k5ITD` constructs the complete graph $K_5$. -/
def k5ITDGraphIso : itdGraph k5ITD ≃g SimpleGraph.completeGraph (Fin 5) where
  toEquiv := k5ITDVertEquiv
  map_rel_iff' := by
    intro a b
    have h : ∀ x ∈ itdVertList k5ITD, ∀ y ∈ itdVertList k5ITD,
        ((SimpleGraph.completeGraph (Fin 5)).Adj (k5ITDVertEquiv x) (k5ITDVertEquiv y) ↔
          (itdGraph k5ITD).Adj x y) := by decide
    exact h a (mem_itdVertList k5ITD a) b (mem_itdVertList k5ITD b)

/-- Nonemptiness of the graph isomorphism between `itdGraph k5ITD` and $K_5$. -/
theorem nonempty_k5ITDGraphIso :
    Nonempty (itdGraph k5ITD ≃g SimpleGraph.completeGraph (Fin 5)) := ⟨k5ITDGraphIso⟩

/-- Counterexample refuting $4$-colorability at treewidth $4$: `chromaticNumberAtMostCore 4 4`
rejects the valid $4$-ITD `k5ITD`. -/
theorem not_accepts_chromaticNumberAtMostCore_k5ITD :
    ¬accepts (chromaticNumberAtMostCore 4 4) k5ITD := by
  rw [accepts_chromaticNumberAtMostCore_iff isValidITD_k5ITD]
  exact fun hcol => not_colorable_four_completeGraph_fin_five
    (SimpleGraph.Colorable.of_hom k5ITDGraphIso.symm.toHom hcol)

/-- Boolean rejection of `k5ITD` by `chromaticNumberAtMostCore 4 4`. -/
theorem acceptsBool_chromaticNumberAtMostCore_k5ITD :
    acceptsBool (chromaticNumberAtMostCore 4 4) k5ITD = false :=
  (acceptsBool_eq_false_iff _ _).mpr not_accepts_chromaticNumberAtMostCore_k5ITD

/-- Invariant output `0` for `chromaticNumberAtMostCore 4 4` on `k5ITD`. -/
theorem evalInv_chromaticNumberAtMostCore_k5ITD :
    evalInv (chromaticNumberAtMostCore 4 4) k5ITD = 0 := by
  rw [evalInv_chromaticNumberAtMostCore]; simp [not_accepts_chromaticNumberAtMostCore_k5ITD]

private theorem finset_eq_of_card_union {α : Type*} [DecidableEq α] {s t : Finset α} (n : ℕ)
    (hs : s.card = n) (ht : t.card = n) (hu : (s ∪ t).card = n) : s = t :=
  (Finset.eq_of_subset_of_card_le Finset.subset_union_left (by omega)).trans
    (Finset.eq_of_subset_of_card_le Finset.subset_union_right (by omega)).symm

/-- Prefix subterm of `diamondIPD` with active bag `{0, 1, 2}` and edge `{0, 1}`. -/
def diamondIPDStage5 : ITDTerm 2 :=
  .introVertex 2 (.introEdge 0 1 (.introVertex 1 (.introVertex 0 .leaf)))

/-- On `diamondIPDStage5`, `chromaticNumberAtMostCore 2 3` produces the exact 3 admissible
partitions `{{0}, {1}, {2}}`, `{{0, 2}, {1}}`, and `{{0}, {1, 2}}`. -/
theorem evalWitnesses_diamondIPDStage5_three :
    activeBag diamondIPDStage5 = {0, 1, 2} ∧
    evalWitnesses (chromaticNumberAtMostCore 2 3) diamondIPDStage5 =
      {⟨{{0}, {1}, {2}}⟩, ⟨{{0, 2}, {1}}⟩, ⟨{{0}, {1, 2}}⟩} ∧
    (evalWitnesses (chromaticNumberAtMostCore 2 3) diamondIPDStage5).card = 3 := by
  refine ⟨finset_eq_of_card_union 3 (by decide) (by decide) (by decide), ?_, by decide⟩
  have herase : ({{1}, {0}} : Finset (Finset (Fin 3))).erase {0} = {{1}} := by
    ext c; simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
    refine ⟨fun ⟨hne, h⟩ => h.resolve_right hne, ?_⟩
    rintro rfl; refine ⟨fun h => ?_, Or.inl rfl⟩; have h1 := Finset.ext_iff.mp h 1; simp at h1
  have htriple : ({{2}, {1}, {0}} : Finset (Finset (Fin 3))) = {{0}, {1}, {2}} := by
    ext c; simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor <;> rintro (rfl | rfl | rfl) <;> simp
  have hstep : evalWitnesses (chromaticNumberAtMostCore 2 3) diamondIPDStage5 =
      {⟨{{2}, {1}, {0}}⟩, ⟨{{2, 1}, {0}}⟩,
        ⟨insert {2, 0} (({{1}, {0}} : Finset (Finset (Fin 3))).erase {0})⟩} := by
    simp [diamondIPDStage5, chromaticIntroV, chromaticIntroE]
  rw [hstep, herase, htriple,
    Finset.pair_comm (2 : Fin 3) 1, Finset.pair_comm ({1, 2} : Finset (Fin 3)) {0},
    Finset.pair_comm (2 : Fin 3) 0,
    Finset.pair_comm (⟨{{0}, {1, 2}}⟩ : ChromaticWitness 2) ⟨{{0, 2}, {1}}⟩]

/-- Model-checking acceptance of `diamondIPD` by `chromaticNumberAtMostCore 2 3`. -/
theorem accepts_diamondIPD_three :
    accepts (chromaticNumberAtMostCore 2 3) diamondIPD := by decide

/-- The 4-vertex, 5-edge diamond graph `SimpleGraph.diamondGraph` is $3$-colorable. -/
theorem colorable_three_diamondGraph : SimpleGraph.diamondGraph.Colorable 3 :=
  SimpleGraph.Colorable.of_hom diamondIPDGraphIso.symm.toHom
    ((accepts_chromaticNumberAtMostCore_iff isValidITD_diamondIPD).mp accepts_diamondIPD_three)

/-- Invariant output `1` for `chromaticNumberAtMostCore 2 3` on `diamondIPD`. -/
theorem evalInv_diamondIPD_three : evalInv (chromaticNumberAtMostCore 2 3) diamondIPD = 1 := by
  rw [evalInv_chromaticNumberAtMostCore]; simp [accepts_diamondIPD_three]

/-- Maximum witness-set size `3` for `chromaticNumberAtMostCore 2 3` on `diamondIPD`. -/
theorem maxWitnessSetSize_diamondIPD_three :
    maxWitnessSetSize (chromaticNumberAtMostCore 2 3) diamondIPD = 3 := by decide

/-- Model-checking acceptance of `diamondJoinITD` by `chromaticNumberAtMostCore 2 3`. -/
theorem accepts_diamondJoinITD_three :
    accepts (chromaticNumberAtMostCore 2 3) diamondJoinITD := by decide

/-- Invariant output `1` for `chromaticNumberAtMostCore 2 3` on `diamondJoinITD`. -/
theorem evalInv_diamondJoinITD_three :
    evalInv (chromaticNumberAtMostCore 2 3) diamondJoinITD = 1 := by
  rw [evalInv_chromaticNumberAtMostCore]; simp [accepts_diamondJoinITD_three]

/-- Maximum witness-set size `5` for `chromaticNumberAtMostCore 2 3` on `diamondJoinITD`. -/
theorem maxWitnessSetSize_diamondJoinITD_three :
    maxWitnessSetSize (chromaticNumberAtMostCore 2 3) diamondJoinITD = 5 := by decide

/-- Explicit 5-vertex edgeless $4$-IPD / $4$-ITD introducing all 5 active labels `0, 1, 2, 3, 4`. -/
@[expose] def edgeless5ITD : ITDTerm 4 :=
  .introVertex 4 (.introVertex 3 (.introVertex 2 (.introVertex 1 (.introVertex 0 .leaf))))

/-- `edgeless5ITD` is a valid $4$-IPD. -/
theorem isValidIPD_edgeless5ITD : IsValidIPD edgeless5ITD := by decide

/-- `edgeless5ITD` is a valid $4$-ITD. -/
theorem isValidITD_edgeless5ITD : IsValidITD edgeless5ITD := isValidIPD_edgeless5ITD.isValidITD

/-- Sharpness of the $B_5 = 52$ witness-set ceiling on `edgeless5ITD`. -/
theorem maxWitnessSetSize_chromaticNumberAtMostCore_edgeless5ITD_five :
    (evalWitnesses (chromaticNumberAtMostCore 4 5) edgeless5ITD).card = 52 ∧
      maxWitnessSetSize (chromaticNumberAtMostCore 4 5) edgeless5ITD = 52 :=
  ⟨by decide, by decide⟩

/-- Sharpness of the $B_5 - 1 = 51$ witness-set ceiling on `edgeless5ITD`. -/
theorem maxWitnessSetSize_chromaticNumberAtMostCore_edgeless5ITD_four :
    (evalWitnesses (chromaticNumberAtMostCore 4 4) edgeless5ITD).card = 51 ∧
      maxWitnessSetSize (chromaticNumberAtMostCore 4 4) edgeless5ITD = 51 :=
  ⟨by decide, by decide⟩

/-- Canonical sorted list key for global `ChromaticWitness` DP states. -/
def chromaticStateKey {k : ℕ}
    (s : GlobalDPState k (fun _ : Unit => ChromaticWitness k)) :
    List (List (List (Fin (k + 1)))) :=
  [s.bag.sort (· ≤ ·)] ::
    ((s.witnesses ()).map
      ⟨ChromaticWitness.toSortedLists, ChromaticWitness.toSortedLists_injective⟩).sort (· ≤ ·)

/-- `chromaticStateKey` is injective on global `ChromaticWitness` DP states. -/
theorem chromaticStateKey_injective {k : ℕ} :
    Function.Injective (chromaticStateKey (k := k)) := by
  rintro ⟨b₁, w₁⟩ ⟨b₂, w₂⟩ h; obtain ⟨hbag, hwit⟩ := List.cons.inj h
  have hb : b₁ = b₂ := by
    simpa only [Finset.sort_toFinset] using congrArg List.toFinset (List.cons.inj hbag).1
  have hw : w₁ () = w₂ () := by
    simpa only [Finset.sort_toFinset, Finset.map_inj] using congrArg List.toFinset hwit
  subst hb; congr; funext ⟨⟩; exact hw

/-- Concrete orbit-minimum state canonizer for `ChromaticNumber_AtMost` global DP states. -/
noncomputable def chromaticCanonState {k : ℕ} :
    GlobalDPState k (fun _ : Unit => ChromaticWitness k) →
      GlobalDPState k (fun _ : Unit => ChromaticWitness k) :=
  canonByKey (fun _ => ChromaticWitness.relabel) chromaticStateKey

/-- Finiteness of the reachable ATP global state space for `chromaticNumberAtMostCore k c`. -/
theorem finite_reachableDPState_chromaticNumberAtMostCore (k c : ℕ) :
    {s : GlobalDPState k (fun _ : Unit => ChromaticWitness k) |
      ReachableDPState (fun _ => chromaticNumberAtMostCore k c) s}.Finite :=
  finite_reachableDPState_of_witness_pool (fun _ => chromaticNumberAtMostCore k c)
    (fun _ => Finset.univ) (fun _ _ _ => Finset.subset_univ _)

/-- Finiteness of the canonized ATP global state space for `chromaticNumberAtMostCore k c` under
`chromaticCanonState`. -/
theorem finite_reachableCanonDPState_chromaticNumberAtMostCore (k c : ℕ) :
    {s : GlobalDPState k (fun _ : Unit => ChromaticWitness k) |
      ReachableCanonDPState (fun _ => chromaticNumberAtMostCore k c)
        (fun _ => ChromaticWitness.relabel) chromaticCanonState s}.Finite :=
  finite_reachableCanonDPState_of_witness_pool (fun _ => chromaticNumberAtMostCore k c)
    (fun _ => ChromaticWitness.relabel)
    (fun _ => isRelabelEquivariant_chromaticNumberAtMostCore k c) chromaticCanonState
    (exists_perm_canonByKey (fun _ => ChromaticWitness.relabel) chromaticStateKey)
    (fun _ => Finset.univ) (fun _ _ _ => Finset.subset_univ _)

/-- Single-vertex orbit collapse under `chromaticCanonState`: all $k + 1$ single-vertex
introductions `.introVertex u .leaf` collapse to the exact same canonical DP state. -/
theorem chromaticCanonState_introVertex_leaf_eq (k c : ℕ) (u v : Fin (k + 1)) :
    chromaticCanonState
        (stateOfITD (fun _ : Unit => chromaticNumberAtMostCore k c) (.introVertex u .leaf)) =
      chromaticCanonState
        (stateOfITD (fun _ : Unit => chromaticNumberAtMostCore k c) (.introVertex v .leaf)) := by
  have hperm : permTerm (Equiv.swap u v) (.introVertex v .leaf) = .introVertex u .leaf := by simp
  rw [← hperm, stateOfITD_permTerm (fun _ => chromaticNumberAtMostCore k c)
    (fun _ => ChromaticWitness.relabel)
    (fun _ => isRelabelEquivariant_chromaticNumberAtMostCore k c)]
  exact canonByKey_permGlobalState (fun _ => ChromaticWitness.relabel)
    (fun _ σ₁ σ₂ w => ChromaticWitness.relabel_mul σ₁ σ₂ w) chromaticStateKey_injective
    (Equiv.swap u v) _

end Papers.arxiv_2605_09732

end
