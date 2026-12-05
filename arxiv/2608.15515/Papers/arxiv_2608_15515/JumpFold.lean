module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Junwei Lu, Shengtao Guo, Ethan X. Fang,
   "Weak-Type Bounds for Convolution on the Boolean Hypercube", arXiv:2608.15515,
   https://arxiv.org/abs/2608.15515. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_15515.PoissonSpace
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import PaperLib.Probability.StochasticGeometry.CampbellMecke.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Order.Prod.Lex.Basic

/-!
# Time-Ordered Poisson Jump Folds and Pathwise Calculus

Time-ordered jump-SDE evaluation `jumpFoldLe` and pre-jump left limit `jumpFoldLt` on
`CubePoissonSpace n`, sort/filter structural identities, and pathwise jump-integral decomposition
(`arXiv:2608.15515`, Sections 2.2, 3.1, and 4–5), formalized in Lean with standard Lean axioms.

## Main declarations

- `TaggedJumpPt`, `mkTaggedPt`, `taggedJumpPoints`, `applyTaggedStep`: lexicographically ordered
  tagged Poisson points `(s, i, z)` in `(0, T) × (0, M]`.
- `jumpFoldLe`, `jumpFoldLt`: right-continuous and pre-jump left-limit time-ordered jump folds.
- `pathwise_jump_change_of_hasDistinctJumpTimes`: pathwise jump-Itô / finite-jump change formula
  for `jumpFoldLe` on intervals with distinct jump times.
- `jumpFoldLe_split`, `jumpFoldLe_map`, `jumpFoldLt_map`, `jumpFoldLe_eq_of_insertPt_gt`,
  `jumpFoldLe_eventuallyEq_right`: splitting, map commutation, future-point invariance, and
  right-continuity lemmas for jump folds.

## Source correspondence

- Lu, Guo, and Fang, *Weak-Type Bounds for Convolution on the Boolean Hypercube*
  (`arXiv:2608.15515`, Sections 2.2, 3.1, 4.1–4.3, and 5.1–5.2).

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2608_15515

open scoped BigOperators ENNReal
open MeasureTheory ProbabilityTheory Filter Set

section JumpFold

/-- Tagged point `(s, i, z)` in `(0, T) × (0, M]` equipped with lexicographic order. -/
abbrev TaggedJumpPt (n : ℕ) : Type := ℝ ×ₗ (Fin n ×ₗ ℝ)

/-- Construct a `TaggedJumpPt n` from jump time `s`, coordinate `i`, and height `z`. -/
def mkTaggedPt {n : ℕ} (s : ℝ) (i : Fin n) (z : ℝ) : TaggedJumpPt n :=
  toLex (s, toLex (i, z))

/-- Definitional unfolding of `mkTaggedPt`. -/
lemma mkTaggedPt_def {n : ℕ} (s : ℝ) (i : Fin n) (z : ℝ) :
    mkTaggedPt s i z = toLex (s, toLex (i, z)) := rfl

lemma mkTaggedPt_inj {n : ℕ} {s₁ s₂ : ℝ} {i₁ i₂ : Fin n} {z₁ z₂ : ℝ}
    (h : mkTaggedPt s₁ i₁ z₁ = mkTaggedPt s₂ i₂ z₂) : s₁ = s₂ ∧ i₁ = i₂ ∧ z₁ = z₂ := by
  have h1 := toLex.injective h; have h2 := toLex.injective (Prod.ext_iff.mp h1).2
  exact ⟨(Prod.ext_iff.mp h1).1, (Prod.ext_iff.mp h2).1, (Prod.ext_iff.mp h2).2⟩

lemma mkTaggedPt_lt_iff {n : ℕ} (s₁ : ℝ) (i₁ : Fin n) (z₁ : ℝ)
    (s₂ : ℝ) (i₂ : Fin n) (z₂ : ℝ) :
    mkTaggedPt s₁ i₁ z₁ < mkTaggedPt s₂ i₂ z₂ ↔
      s₁ < s₂ ∨ (s₁ = s₂ ∧ (i₁ < i₂ ∨ (i₁ = i₂ ∧ z₁ < z₂))) := by
  rw [mkTaggedPt, mkTaggedPt, Prod.Lex.toLex_lt_toLex, Prod.Lex.toLex_lt_toLex]

lemma mkTaggedPt_ofLex {n : ℕ} (p : TaggedJumpPt n) :
    mkTaggedPt (ofLex p).1 (ofLex (ofLex p).2).1 (ofLex (ofLex p).2).2 = p := rfl

@[simp]
lemma fst_ofLex_mkTaggedPt {n : ℕ} (s : ℝ) (i : Fin n) (z : ℝ) :
    (ofLex (mkTaggedPt s i z)).1 = s := rfl

@[simp]
lemma coord_ofLex_mkTaggedPt {n : ℕ} (s : ℝ) (i : Fin n) (z : ℝ) :
    (ofLex (ofLex (mkTaggedPt s i z)).2).1 = i := rfl

@[simp]
lemma height_ofLex_mkTaggedPt {n : ℕ} (s : ℝ) (i : Fin n) (z : ℝ) :
    (ofLex (ofLex (mkTaggedPt s i z)).2).2 = z := rfl

/-- Finite set of all tagged Poisson points `(s, i, z)` of `ω` in `(0, T) × (0, M]`. -/
def taggedJumpPoints {n : ℕ} (T M : ℝ) (ω : CubePoissonSpace n) : Finset (TaggedJumpPt n) :=
  Finset.univ.biUnion fun i : Fin n ↦
    ((ω.2 i).finite_inter ((Metric.isBounded_Ioo 0 T).prod
      (Metric.isBounded_Ioc 0 M))).toFinset.image fun p : ℝ × ℝ ↦ mkTaggedPt p.1 i p.2

/-- Definitional unfolding of `taggedJumpPoints`. -/
lemma taggedJumpPoints_def {n : ℕ} (T M : ℝ) (ω : CubePoissonSpace n) :
    taggedJumpPoints T M ω =
      Finset.univ.biUnion fun i : Fin n ↦
        ((ω.2 i).finite_inter ((Metric.isBounded_Ioo 0 T).prod
          (Metric.isBounded_Ioc 0 M))).toFinset.image fun p : ℝ × ℝ ↦ mkTaggedPt p.1 i p.2 :=
  rfl

lemma mem_taggedJumpPoints {n : ℕ} (T M : ℝ) (ω : CubePoissonSpace n)
    (s : ℝ) (i : Fin n) (z : ℝ) :
    mkTaggedPt s i z ∈ taggedJumpPoints T M ω ↔
      (s, z) ∈ (ω.2 i).pts ∧ s ∈ Set.Ioo 0 T ∧ z ∈ Set.Ioc 0 M := by
  rw [taggedJumpPoints_def, Finset.mem_biUnion]
  refine ⟨fun ⟨j, _, hj⟩ ↦ ?_, fun ⟨hmem, hs, hz⟩ ↦
    ⟨i, Finset.mem_univ i, Finset.mem_image.mpr ⟨(s, z), (Set.Finite.mem_toFinset _).mpr
      ⟨hmem, hs, hz⟩, rfl⟩⟩⟩
  rcases Finset.mem_image.mp hj with ⟨⟨s', z'⟩, hs', hmk⟩
  rcases mkTaggedPt_inj hmk with ⟨rfl, rfl, rfl⟩
  rw [Set.Finite.mem_toFinset] at hs'; exact ⟨hs'.1, hs'.2.1, hs'.2.2⟩

/-- Apply a jump-step transition function `step` at a tagged Poisson point `p`. -/
def applyTaggedStep {n : ℕ} {α : Type*}
    (step : CubePoissonSpace n → Fin n → ℝ → ℝ → α → α)
    (ω : CubePoissonSpace n) (a : α) (p : TaggedJumpPt n) : α :=
  let u := ofLex p; let v := ofLex u.2; step ω v.1 u.1 v.2 a

/-- Definitional unfolding of `applyTaggedStep`. -/
lemma applyTaggedStep_def {n : ℕ} {α : Type*}
    (step : CubePoissonSpace n → Fin n → ℝ → ℝ → α → α)
    (ω : CubePoissonSpace n) (a : α) (p : TaggedJumpPt n) :
    applyTaggedStep step ω a p =
      let u := ofLex p; let v := ofLex u.2; step ω v.1 u.1 v.2 a := rfl

/-- Right-continuous time-ordered jump-SDE state at time `t`, folding all Poisson points of `ω` in
`(0, T) × (0, M]` with jump time `s ≤ t` in lexicographic `(s, i, z)` order. -/
def jumpFoldLe {n : ℕ} {α : Type*} (T M : ℝ) (x₀ : CubePoissonSpace n → α)
    (step : CubePoissonSpace n → Fin n → ℝ → ℝ → α → α)
    (t : ℝ) (ω : CubePoissonSpace n) : α :=
  (((taggedJumpPoints T M ω).filter fun p ↦ (ofLex p).1 ≤ t).sort (· ≤ ·)).foldl
    (applyTaggedStep step ω) (x₀ ω)

/-- Definitional unfolding of `jumpFoldLe`. -/
lemma jumpFoldLe_def {n : ℕ} {α : Type*} (T M : ℝ) (x₀ : CubePoissonSpace n → α)
    (step : CubePoissonSpace n → Fin n → ℝ → ℝ → α → α)
    (t : ℝ) (ω : CubePoissonSpace n) :
    jumpFoldLe T M x₀ step t ω =
      (((taggedJumpPoints T M ω).filter fun p ↦ (ofLex p).1 ≤ t).sort (· ≤ ·)).foldl
        (applyTaggedStep step ω) (x₀ ω) := rfl

/-- Left-limit (pre-jump) time-ordered jump-SDE state at time `t`, folding all Poisson points of
`ω` in `(0, T) × (0, M]` with jump time `s < t` in lexicographic `(s, i, z)` order. -/
def jumpFoldLt {n : ℕ} {α : Type*} (T M : ℝ) (x₀ : CubePoissonSpace n → α)
    (step : CubePoissonSpace n → Fin n → ℝ → ℝ → α → α)
    (t : ℝ) (ω : CubePoissonSpace n) : α :=
  (((taggedJumpPoints T M ω).filter fun p ↦ (ofLex p).1 < t).sort (· ≤ ·)).foldl
    (applyTaggedStep step ω) (x₀ ω)

/-- Definitional unfolding of `jumpFoldLt`. -/
lemma jumpFoldLt_def {n : ℕ} {α : Type*} (T M : ℝ) (x₀ : CubePoissonSpace n → α)
    (step : CubePoissonSpace n → Fin n → ℝ → ℝ → α → α)
    (t : ℝ) (ω : CubePoissonSpace n) :
    jumpFoldLt T M x₀ step t ω =
      (((taggedJumpPoints T M ω).filter fun p ↦ (ofLex p).1 < t).sort (· ≤ ·)).foldl
        (applyTaggedStep step ω) (x₀ ω) := rfl

lemma sort_union_of_lt {β : Type*} [LinearOrder β] (S₁ S₂ : Finset β)
    (hlt : ∀ x ∈ S₁, ∀ y ∈ S₂, x < y) :
    (S₁ ∪ S₂).sort (· ≤ ·) = S₁.sort (· ≤ ·) ++ S₂.sort (· ≤ ·) := by
  have hnodup : (S₁.sort (· ≤ ·) ++ S₂.sort (· ≤ ·)).Nodup :=
    List.nodup_append.mpr ⟨Finset.sort_nodup S₁ (· ≤ ·), Finset.sort_nodup S₂ (· ≤ ·),
      fun x hx y hy hxy ↦
        (hlt x ((Finset.mem_sort (· ≤ ·)).mp hx) y ((Finset.mem_sort (· ≤ ·)).mp hy)).ne hxy⟩
  have hperm : List.Perm ((S₁ ∪ S₂).sort (· ≤ ·)) (S₁.sort (· ≤ ·) ++ S₂.sort (· ≤ ·)) :=
    List.perm_of_nodup_nodup_toFinset_eq (Finset.sort_nodup (S₁ ∪ S₂) (· ≤ ·)) hnodup
      (by ext x; simp)
  refine hperm.eq_of_pairwise (fun _ _ _ _ h1 h2 ↦ le_antisymm h1 h2)
    ((Finset.sortedLT_sort (S₁ ∪ S₂)).pairwise.imp fun h ↦ h.le) ?_
  rw [List.pairwise_append]
  exact ⟨(Finset.sortedLT_sort S₁).pairwise.imp fun h ↦ h.le,
    (Finset.sortedLT_sort S₂).pairwise.imp fun h ↦ h.le, fun x hx y hy ↦
      (hlt x ((Finset.mem_sort (· ≤ ·)).mp hx) y ((Finset.mem_sort (· ≤ ·)).mp hy)).le⟩

lemma sort_filter_eq_filter_sort {β : Type*} [LinearOrder β] (S : Finset β)
    (P : β → Prop) [DecidablePred P] : (S.filter P).sort (· ≤ ·) = (S.sort (· ≤ ·)).filter P :=
  (List.perm_of_nodup_nodup_toFinset_eq (Finset.sort_nodup (S.filter P) (· ≤ ·))
    ((Finset.sort_nodup S (· ≤ ·)).filter _) (by ext x; simp)).eq_of_pairwise
    (fun _ _ _ _ h1 h2 ↦ le_antisymm h1 h2)
    ((Finset.sortedLT_sort _).pairwise.imp fun h ↦ h.le)
    (((Finset.sortedLT_sort S).pairwise.imp fun h ↦ h.le).filter _)

lemma foldl_filter_eq {α β : Type*} (L : List β) (P : β → Prop) [DecidablePred P]
    (f : α → β → α) (init : α) :
    (L.filter P).foldl f init = L.foldl (fun a b ↦ if P b then f a b else a) init := by
  induction L generalizing init with
  | nil => simp
  | cons b L ih => by_cases hb : P b <;> simp [hb, ih]

lemma foldl_filterMap_eq {α β γ : Type*} (L : List β) (p : β → Option γ)
    (f : α → γ → α) (init : α) :
    L.foldl (fun a b ↦ match p b with | some c => f a c | none => a) init =
      (L.filterMap p).foldl f init := by
  induction L generalizing init with
  | nil => simp
  | cons b L ih => rcases hp : p b with _ | c <;> simp [hp, ih]

lemma jumpFoldLe_eq_of_le_zero {n : ℕ} {α : Type*} (T M : ℝ)
    (x₀ : CubePoissonSpace n → α) (step : CubePoissonSpace n → Fin n → ℝ → ℝ → α → α)
    {t : ℝ} (ht : t ≤ 0) (ω : CubePoissonSpace n) : jumpFoldLe T M x₀ step t ω = x₀ ω := by
  rw [jumpFoldLe, Finset.filter_eq_empty_iff.mpr fun p hp hle ↦ by
      have hm := (mem_taggedJumpPoints T M ω _ _ _).mp (mkTaggedPt_ofLex p ▸ hp)
      linarith [hm.2.1.1],
    Finset.sort_empty, List.foldl_nil]

lemma jumpFoldLe_split {n : ℕ} {α : Type*} (T M : ℝ)
    (x₀ : CubePoissonSpace n → α) (step : CubePoissonSpace n → Fin n → ℝ → ℝ → α → α)
    {a b : ℝ} (hab : a ≤ b) (ω : CubePoissonSpace n) :
    jumpFoldLe T M x₀ step b ω =
      (((taggedJumpPoints T M ω).filter fun p ↦ a < (ofLex p).1 ∧ (ofLex p).1 ≤ b).sort
        (· ≤ ·)).foldl (applyTaggedStep step ω) (jumpFoldLe T M x₀ step a ω) := by
  let S₁ := (taggedJumpPoints T M ω).filter fun p ↦ (ofLex p).1 ≤ a
  let S₂ := (taggedJumpPoints T M ω).filter fun p ↦ a < (ofLex p).1 ∧ (ofLex p).1 ≤ b
  rw [jumpFoldLe, ← show S₁ ∪ S₂ = (taggedJumpPoints T M ω).filter fun p ↦ (ofLex p).1 ≤ b from
      by ext p; simp only [S₁, S₂, Finset.mem_union, Finset.mem_filter]; grind,
    sort_union_of_lt S₁ S₂ (fun x hx y hy ↦ by
      rw [Finset.mem_filter] at hx hy
      rw [← mkTaggedPt_ofLex x, ← mkTaggedPt_ofLex y, mkTaggedPt_lt_iff]
      exact Or.inl (hx.2.trans_lt hy.2.1)), List.foldl_append]; rfl

lemma jumpFoldLt_insertPt_eq {n : ℕ} {α : Type*} (T M : ℝ)
    (x₀ : CubePoissonSpace n → α) (step : CubePoissonSpace n → Fin n → ℝ → ℝ → α → α)
    (s : ℝ) (i : Fin n) (z : ℝ) (ω : CubePoissonSpace n)
    (hx₀ : x₀ (ω.1, Function.update ω.2 i ((ω.2 i).insertPt (s, z))) = x₀ ω)
    (hstep : ∀ j s' z' a, s' < s →
      step (ω.1, Function.update ω.2 i ((ω.2 i).insertPt (s, z))) j s' z' a = step ω j s' z' a) :
    jumpFoldLt T M x₀ step s (ω.1, Function.update ω.2 i ((ω.2 i).insertPt (s, z))) =
      jumpFoldLt T M x₀ step s ω := by
  let ω' : CubePoissonSpace n := (ω.1, Function.update ω.2 i ((ω.2 i).insertPt (s, z)))
  have hfilter : ((taggedJumpPoints T M ω').filter fun p ↦ (ofLex p).1 < s) =
      ((taggedJumpPoints T M ω).filter fun p ↦ (ofLex p).1 < s) := by
    ext p; obtain ⟨s', j, z', rfl⟩ : ∃ s' j z', p = mkTaggedPt s' j z' :=
      ⟨_, _, _, (mkTaggedPt_ofLex p).symm⟩
    simp only [Finset.mem_filter, mem_taggedJumpPoints, fst_ofLex_mkTaggedPt]
    by_cases hji : j = i
    · subst hji; simp only [ω', Function.update_self, PointConfig.pts_insertPt, Set.mem_insert_iff]
      refine ⟨fun ⟨⟨h1, h2, h3⟩, hlt⟩ ↦ ⟨⟨h1.resolve_left fun h ↦
        hlt.ne (Prod.ext_iff.mp h).1, h2, h3⟩, hlt⟩,
        fun ⟨⟨h1, h2, h3⟩, hlt⟩ ↦ ⟨⟨Or.inr h1, h2, h3⟩, hlt⟩⟩
    · simp only [ω', Function.update_of_ne hji]
  have hfold : ∀ (L : List (TaggedJumpPt n)) (a : α), (∀ p ∈ L, (ofLex p).1 < s) →
      L.foldl (applyTaggedStep step ω') a = L.foldl (applyTaggedStep step ω) a := fun L ↦ by
    induction L with
    | nil => intro _ _; rfl
    | cons p L ih =>
      intro a hp; simp only [List.foldl_cons]
      rw [applyTaggedStep, applyTaggedStep, hstep _ _ _ _ (hp p List.mem_cons_self)]
      exact ih _ fun q hq ↦ hp q (List.mem_cons_of_mem p hq)
  rw [jumpFoldLt, jumpFoldLt, hfilter, hx₀]
  exact hfold _ (x₀ ω) fun p hp ↦ (Finset.mem_filter.mp ((Finset.mem_sort (· ≤ ·)).mp hp)).2

lemma jumpFoldLe_eq_jumpFoldLt_of_no_pt {n : ℕ} {α : Type*} (T M : ℝ)
    (x₀ : CubePoissonSpace n → α) (step : CubePoissonSpace n → Fin n → ℝ → ℝ → α → α)
    (t : ℝ) (ω : CubePoissonSpace n)
    (hno : ∀ i z, (t, z) ∈ (ω.2 i).pts → ¬ (t ∈ Set.Ioo 0 T ∧ z ∈ Set.Ioc 0 M)) :
    jumpFoldLe T M x₀ step t ω = jumpFoldLt T M x₀ step t ω := by
  rw [jumpFoldLe, jumpFoldLt, show ((taggedJumpPoints T M ω).filter fun p ↦ (ofLex p).1 ≤ t) =
      ((taggedJumpPoints T M ω).filter fun p ↦ (ofLex p).1 < t) from by
    ext p; rw [← mkTaggedPt_ofLex p]; simp only [Finset.mem_filter, mem_taggedJumpPoints]
    refine ⟨fun ⟨⟨hmem, hs, hz⟩, hle⟩ ↦ ?_, fun ⟨h, hlt⟩ ↦ ⟨h, hlt.le⟩⟩
    rcases eq_or_lt_of_le hle with rfl | hlt
    · exact absurd ⟨hs, hz⟩ (hno _ _ hmem)
    · exact ⟨⟨hmem, hs, hz⟩, hlt⟩]

lemma jumpFoldLe_at_pt_of_distinct {n : ℕ} {α : Type*} (T M : ℝ)
    (x₀ : CubePoissonSpace n → α) (step : CubePoissonSpace n → Fin n → ℝ → ℝ → α → α)
    {t : ℝ} {i₀ : Fin n} {z₀ : ℝ} (ω : CubePoissonSpace n) (hd : HasDistinctJumpTimes T M ω)
    (hmem : (t, z₀) ∈ (ω.2 i₀).pts) (ht : t ∈ Set.Ioo 0 T) (hz : z₀ ∈ Set.Ioc 0 M) :
    jumpFoldLe T M x₀ step t ω = step ω i₀ t z₀ (jumpFoldLt T M x₀ step t ω) := by
  let S₁ := (taggedJumpPoints T M ω).filter fun p ↦ (ofLex p).1 < t
  let S₂ := (taggedJumpPoints T M ω).filter fun p ↦ (ofLex p).1 = t
  have hS₂ : S₂ = {mkTaggedPt t i₀ z₀} := by
    ext p; rw [← mkTaggedPt_ofLex p]
    simp only [S₂, Finset.mem_filter, Finset.mem_singleton, mem_taggedJumpPoints]
    set s := (ofLex p).1; set i := (ofLex (ofLex p).2).1; set z := (ofLex (ofLex p).2).2
    refine ⟨fun ⟨⟨hp, _, _⟩, (hst : s = t)⟩ ↦ ?_, fun hp ↦ by
      rcases mkTaggedPt_inj hp with ⟨rfl, rfl, rfl⟩; exact ⟨⟨hmem, ht, hz⟩, rfl⟩⟩
    have hi : i = i₀ := by by_contra hne; exact hd.2.2 i i₀ (s, z) (t, z₀) hne hp hmem hst
    subst hst hi; rcases Prod.ext_iff.mp (hd.2.1 i (s, z) (s, z₀) hp hmem rfl) with ⟨_, rfl⟩; rfl
  rw [jumpFoldLe, ← show S₁ ∪ S₂ = (taggedJumpPoints T M ω).filter fun p ↦ (ofLex p).1 ≤ t from
      by ext p; simp only [S₁, S₂, Finset.mem_union, Finset.mem_filter]; grind,
    sort_union_of_lt S₁ S₂ (fun x hx y hy ↦ by
      rw [Finset.mem_filter] at hx hy
      rw [← mkTaggedPt_ofLex x, ← mkTaggedPt_ofLex y, mkTaggedPt_lt_iff]
      exact Or.inl (hx.2.trans_eq hy.2.symm)),
    hS₂, Finset.sort_singleton, List.foldl_append, List.foldl_cons, List.foldl_nil]; rfl

lemma jumpFold_const_on_Ioo_of_no_jump {n : ℕ} {α : Type*} (T M : ℝ)
    (x₀ : CubePoissonSpace n → α) (step : CubePoissonSpace n → Fin n → ℝ → ℝ → α → α)
    {a b : ℝ} (hab : a < b) (ω : CubePoissonSpace n)
    (hno : ∀ p ∈ taggedJumpPoints T M ω, ¬ (a < (ofLex p).1 ∧ (ofLex p).1 < b)) :
    (∀ t ∈ Set.Ioo a b, jumpFoldLt T M x₀ step t ω = jumpFoldLe T M x₀ step a ω) ∧
      jumpFoldLt T M x₀ step b ω = jumpFoldLe T M x₀ step a ω := by
  have hfilter_lt (t : ℝ) (hat : a < t) (htb : t ≤ b) :
      ((taggedJumpPoints T M ω).filter fun p ↦ (ofLex p).1 < t) =
        ((taggedJumpPoints T M ω).filter fun p ↦ (ofLex p).1 ≤ a) := by
    ext p; simp only [Finset.mem_filter]
    refine ⟨fun ⟨hp, hpt⟩ ↦ ⟨hp, ?_⟩, fun ⟨hp, hpa⟩ ↦ ⟨hp, hpa.trans_lt hat⟩⟩
    by_contra hnot
    exact hno p hp ⟨lt_of_not_ge hnot, lt_of_lt_of_le hpt htb⟩
  exact ⟨fun t ⟨hat, htb⟩ ↦ by rw [jumpFoldLt, jumpFoldLe, hfilter_lt t hat htb.le],
    by rw [jumpFoldLt, jumpFoldLe, hfilter_lt b hab le_rfl]⟩

private lemma tsum_Ioc_prod_right {n : ℕ} {T M u v : ℝ} (hu : 0 ≤ u) (hvT : v ≤ T)
    (ω : CubePoissonSpace n)
    (hno : ∀ p ∈ taggedJumpPoints T M ω, ¬ (u < (ofLex p).1 ∧ (ofLex p).1 < v))
    (g : Fin n → ℝ → ℝ → ℝ) :
    (∑ i : Fin n, ∑' p : (ω.2 i).pts,
      (Set.Ioc u v ×ˢ Set.Ioc 0 M).indicator (fun q ↦ g i q.1 q.2) p.1) =
      ∑ i : Fin n, ∑' p : (ω.2 i).pts,
        (if p.1.1 = v ∧ v ∈ Set.Ioc u v ∧ p.1.2 ∈ Set.Ioc 0 M then g i v p.1.2 else 0) := by
  refine Finset.sum_congr rfl fun i _ ↦ tsum_congr fun ⟨⟨s, z⟩, hmem⟩ ↦ ?_
  by_cases hmemR : (s, z) ∈ Set.Ioc u v ×ˢ Set.Ioc 0 M
  · rcases eq_or_lt_of_le hmemR.1.2 with rfl | hsv
    · simp [hmemR.1, hmemR.2]
    · exact False.elim (hno (mkTaggedPt s i z) ((mem_taggedJumpPoints T M ω s i z).mpr
        ⟨hmem, ⟨hu.trans_lt hmemR.1.1, hsv.trans_le hvT⟩, hmemR.2⟩) ⟨hmemR.1.1, hsv⟩)
  · simp only [Set.indicator_of_notMem hmemR]
    split_ifs with hc
    · exact False.elim (hmemR ⟨hc.1 ▸ hc.2.1, hc.2.2⟩)
    · rfl

private lemma tsum_Ioc_prod_split {n : ℕ} (M u w v : ℝ) (huw : u ≤ w) (hwv : w ≤ v)
    (ω : CubePoissonSpace n) (g : Fin n → ℝ → ℝ → ℝ) :
    (∑ i : Fin n, ∑' p : (ω.2 i).pts,
      (Set.Ioc u v ×ˢ Set.Ioc 0 M).indicator (fun q ↦ g i q.1 q.2) p.1) =
      (∑ i : Fin n, ∑' p : (ω.2 i).pts,
        (Set.Ioc u w ×ˢ Set.Ioc 0 M).indicator (fun q ↦ g i q.1 q.2) p.1) +
      (∑ i : Fin n, ∑' p : (ω.2 i).pts,
        (Set.Ioc w v ×ˢ Set.Ioc 0 M).indicator (fun q ↦ g i q.1 q.2) p.1) := by
  rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hfin : ∀ a' b' : ℝ, {p : (ω.2 i).pts | p.1 ∈ Set.Ioc a' b' ×ˢ Set.Ioc 0 M}.Finite :=
    fun a' b' ↦ Set.Finite.of_finite_image (((ω.2 i).finite_inter ((Metric.isBounded_Ioc a' b').prod
      (Metric.isBounded_Ioc 0 M))).subset (by rintro _ ⟨p, hp, rfl⟩; exact ⟨p.2, hp⟩))
      Subtype.coe_injective.injOn
  have hs1 : Summable (fun p : (ω.2 i).pts ↦
      (Set.Ioc u w ×ˢ Set.Ioc 0 M).indicator (fun q ↦ g i q.1 q.2) p.1) :=
    summable_of_ne_finset_zero (s := (hfin u w).toFinset) fun p hp ↦
      Set.indicator_of_notMem (a := p.1) (fun hm ↦ hp ((hfin u w).mem_toFinset.mpr hm)) _
  have hs2 : Summable (fun p : (ω.2 i).pts ↦
      (Set.Ioc w v ×ˢ Set.Ioc 0 M).indicator (fun q ↦ g i q.1 q.2) p.1) :=
    summable_of_ne_finset_zero (s := (hfin w v).toFinset) fun p hp ↦
      Set.indicator_of_notMem (a := p.1) (fun hm ↦ hp ((hfin w v).mem_toFinset.mpr hm)) _
  rw [← hs1.tsum_add hs2]
  refine tsum_congr fun ⟨⟨s, z⟩, _⟩ ↦ ?_
  by_cases hz : z ∈ Set.Ioc 0 M
  · by_cases h1s : s ∈ Set.Ioc u w
    · simp [Set.mem_prod, show s ∈ Set.Ioc u v from ⟨h1s.1, h1s.2.trans hwv⟩, h1s,
        show s ∉ Set.Ioc w v from fun h ↦ h1s.2.not_gt h.1, hz]
    · by_cases h2s : s ∈ Set.Ioc w v
      · simp [Set.mem_prod, show s ∈ Set.Ioc u v from ⟨huw.trans_lt h2s.1, h2s.2⟩, h1s, h2s, hz]
      · simp [Set.mem_prod, show s ∉ Set.Ioc u v from fun ⟨hu_s, hs_v⟩ ↦
          (le_or_gt s w).elim (fun hsw ↦ h1s ⟨hu_s, hsw⟩) (fun hws ↦ h2s ⟨hws, hs_v⟩), h1s, h2s]
  · simp [Set.mem_prod, hz]

/-- Pathwise jump-integral decomposition on `[a, b]` for `jumpFoldLe` when `ω` has
distinct jump times. -/
theorem pathwise_jump_change_of_hasDistinctJumpTimes {n : ℕ} {α : Type*}
    (T M : ℝ) (x₀ : CubePoissonSpace n → α) (step : CubePoissonSpace n → Fin n → ℝ → ℝ → α → α)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hbT : b ≤ T) (ω : CubePoissonSpace n)
    (hd : HasDistinctJumpTimes T M ω) (Φ Φ' : ℝ → α → ℝ)
    (hΦ : ∀ y : α, ∀ t ∈ Set.Icc a b, HasDerivAt (fun s ↦ Φ s y) (Φ' t y) t)
    (hΦ'_cont : ∀ y : α, ContinuousOn (fun t ↦ Φ' t y) (Set.Icc a b)) :
    IntervalIntegrable (fun t ↦ Φ' t (jumpFoldLt T M x₀ step t ω)) volume a b ∧
      Φ b (jumpFoldLe T M x₀ step b ω) - Φ a (jumpFoldLe T M x₀ step a ω) =
        (∫ t in a..b, Φ' t (jumpFoldLt T M x₀ step t ω)) +
          ∑ i : Fin n, ∑' p : (ω.2 i).pts,
            (Set.Ioc a b ×ˢ Set.Ioc 0 M).indicator
              (fun q ↦ Φ q.1 (step ω i q.1 q.2 (jumpFoldLt T M x₀ step q.1 ω)) -
                Φ q.1 (jumpFoldLt T M x₀ step q.1 ω)) p.1 := by
  let jumpTimes : ℝ → ℝ → Finset ℝ := fun u v ↦
    ((taggedJumpPoints T M ω).filter fun p ↦ u < (ofLex p).1 ∧ (ofLex p).1 < v).image
      (fun p ↦ (ofLex p).1)
  have h_ind : ∀ (k : ℕ) (u v : ℝ), (jumpTimes u v).card ≤ k → 0 ≤ u → u ≤ v → v ≤ T →
      (∀ y : α, ∀ t ∈ Set.Icc u v, HasDerivAt (fun s ↦ Φ s y) (Φ' t y) t) →
      (∀ y : α, ContinuousOn (fun t ↦ Φ' t y) (Set.Icc u v)) →
      IntervalIntegrable (fun t ↦ Φ' t (jumpFoldLt T M x₀ step t ω)) volume u v ∧
        Φ v (jumpFoldLe T M x₀ step v ω) - Φ u (jumpFoldLe T M x₀ step u ω) =
          (∫ t in u..v, Φ' t (jumpFoldLt T M x₀ step t ω)) +
            ∑ i : Fin n, ∑' p : (ω.2 i).pts,
              (Set.Ioc u v ×ˢ Set.Ioc 0 M).indicator
                (fun q ↦ Φ q.1 (step ω i q.1 q.2 (jumpFoldLt T M x₀ step q.1 ω)) -
                  Φ q.1 (jumpFoldLt T M x₀ step q.1 ω)) p.1 := by
    intro k; induction k with
    | zero =>
      intro u v hcard hu huv hvT hderiv hcont
      by_cases huv_eq : u = v
      · subst huv_eq; simp
      have huv_strict : u < v := lt_of_le_of_ne huv huv_eq
      rw [Nat.le_zero, Finset.card_eq_zero] at hcard
      have hno : ∀ p ∈ taggedJumpPoints T M ω, ¬ (u < (ofLex p).1 ∧ (ofLex p).1 < v) := by
        intro p hp hlt
        have hmem : (ofLex p).1 ∈ jumpTimes u v :=
          Finset.mem_image.mpr ⟨p, Finset.mem_filter.mpr ⟨hp, hlt⟩, rfl⟩
        rw [hcard] at hmem
        exact Finset.notMem_empty _ hmem
      have hconst := jumpFold_const_on_Ioo_of_no_jump T M x₀ step huv_strict ω hno
      have hint_const := (hcont (jumpFoldLe T M x₀ step u ω)).intervalIntegrable_of_Icc
        (μ := volume) huv
      have hint : IntervalIntegrable (fun t ↦ Φ' t (jumpFoldLt T M x₀ step t ω)) volume u v :=
        hint_const.congr_uIoo fun t ht ↦ by
          rw [Set.uIoo_of_le huv] at ht; rw [hconst.1 t ht]
      have hftc : (∫ t in u..v, Φ' t (jumpFoldLt T M x₀ step t ω)) =
          Φ v (jumpFoldLe T M x₀ step u ω) - Φ u (jumpFoldLe T M x₀ step u ω) := by
        rw [intervalIntegral.integral_congr_Ioo_of_le huv fun t ht ↦ by rw [hconst.1 t ht]]
        exact intervalIntegral.integral_eq_sub_of_hasDerivAt
          (fun t ht ↦ hderiv _ t (by rwa [Set.uIcc_of_le huv] at ht)) hint_const
      refine ⟨hint, ?_⟩
      rw [tsum_Ioc_prod_right hu hvT ω hno (fun i s z ↦
        Φ s (step ω i s z (jumpFoldLt T M x₀ step s ω)) - Φ s (jumpFoldLt T M x₀ step s ω))]
      by_cases hex : ∃ i₀ z₀, (v, z₀) ∈ (ω.2 i₀).pts ∧ v ∈ Set.Ioo 0 T ∧ z₀ ∈ Set.Ioc 0 M
      · rcases hex with ⟨i₀, z₀, hmem₀, hv0T, hz0M⟩
        have hle_v : jumpFoldLe T M x₀ step v ω =
            step ω i₀ v z₀ (jumpFoldLe T M x₀ step u ω) := by
          rw [jumpFoldLe_at_pt_of_distinct T M x₀ step ω hd hmem₀ hv0T hz0M, hconst.2]
        have hsum_eq : (∑ i : Fin n, ∑' p : (ω.2 i).pts,
            if p.1.1 = v ∧ v ∈ Set.Ioc u v ∧ p.1.2 ∈ Set.Ioc 0 M then
              Φ v (step ω i v p.1.2 (jumpFoldLt T M x₀ step v ω)) -
                Φ v (jumpFoldLt T M x₀ step v ω) else 0) =
            Φ v (step ω i₀ v z₀ (jumpFoldLe T M x₀ step u ω)) -
              Φ v (jumpFoldLe T M x₀ step u ω) := by
          have hcoord : ∀ i : Fin n, (∑' p : (ω.2 i).pts,
              if p.1.1 = v ∧ v ∈ Set.Ioc u v ∧ p.1.2 ∈ Set.Ioc 0 M then
                Φ v (step ω i v p.1.2 (jumpFoldLt T M x₀ step v ω)) -
                  Φ v (jumpFoldLt T M x₀ step v ω) else 0) =
              if i = i₀ then Φ v (step ω i₀ v z₀ (jumpFoldLe T M x₀ step u ω)) -
                Φ v (jumpFoldLe T M x₀ step u ω) else 0 := fun i ↦ by
            by_cases hi : i = i₀
            · subst hi
              rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), tsum_eq_single ⟨(v, z₀), hmem₀⟩]
              · simp [huv_strict, hz0M, hconst.2]
              · rintro ⟨⟨s, z⟩, hmem⟩ hne; split_ifs with hc
                · obtain rfl := hc.1
                  exact absurd (Subtype.ext (hd.2.1 i (s, z) (s, z₀) hmem hmem₀ rfl)) hne
                · rfl
            · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hi)]
              refine (tsum_congr fun ⟨⟨s, z⟩, hmem⟩ ↦ ?_).trans tsum_zero
              split_ifs with hc
              · obtain rfl := hc.1
                exact absurd (hd.2.2 i i₀ (s, z) (s, z₀) hi hmem hmem₀ rfl) (fun h ↦ h)
              · rfl
          simp_rw [hcoord, Finset.sum_ite_eq', Finset.mem_univ]; simp
        rw [hle_v, hftc, hsum_eq]; ring
      · push Not at hex
        rw [jumpFoldLe_eq_jumpFoldLt_of_no_pt T M x₀ step v ω (fun i z hm h ↦ hex i z hm h.1 h.2),
          hconst.2, hftc, Finset.sum_eq_zero fun i _ ↦ (tsum_congr fun ⟨⟨s, z⟩, hmem⟩ ↦ by
            split_ifs with hc
            · obtain rfl := hc.1
              exact False.elim (hex i z hmem (hd.1 i hmem).1 hc.2.2)
            · rfl).trans tsum_zero, add_zero]
    | succ k ih =>
      intro u v hcard hu huv hvT hderiv hcont
      by_cases hcard0 : (jumpTimes u v).card ≤ k
      · exact ih u v hcard0 hu huv hvT hderiv hcont
      · have hne : (jumpTimes u v).Nonempty := Finset.nonempty_iff_ne_empty.mpr fun hempty ↦
          hcard0 (hempty ▸ Finset.card_empty ▸ Nat.zero_le k)
        obtain ⟨p₀, hp₀, hp₀_min⟩ := Finset.mem_image.mp (Finset.min'_mem _ hne)
        rw [Finset.mem_filter] at hp₀
        set w : ℝ := (ofLex p₀).1
        have huw : u < w := hp₀.2.1; have hwv : w < v := hp₀.2.2
        have hcard1 : (jumpTimes u w).card ≤ 0 := by
          rw [Nat.le_zero, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
          intro t ht; rcases Finset.mem_image.mp ht with ⟨p, hp, rfl⟩
          rw [Finset.mem_filter] at hp
          have hmin_le : w ≤ (ofLex p).1 := hp₀_min ▸ Finset.min'_le (jumpTimes u v) _
            (Finset.mem_image.mpr ⟨p, Finset.mem_filter.mpr ⟨hp.1, hp.2.1, hp.2.2.trans hwv⟩, rfl⟩)
          exact hmin_le.not_gt hp.2.2
        have hcard2 : (jumpTimes w v).card ≤ k := by
          have h1 := (Finset.card_le_card (fun t (ht : t ∈ jumpTimes w v) ↦ by
            rcases Finset.mem_image.mp ht with ⟨p, hp, rfl⟩; rw [Finset.mem_filter] at hp
            exact Finset.mem_erase.mpr ⟨hp.2.1.ne', Finset.mem_image.mpr
              ⟨p, Finset.mem_filter.mpr ⟨hp.1, huw.trans hp.2.1, hp.2.2⟩, rfl⟩⟩)).trans_eq
            (Finset.card_erase_of_mem (hp₀_min ▸ Finset.min'_mem _ hne))
          omega
        have h1 := ih u w (hcard1.trans (Nat.zero_le k)) hu huw.le (hwv.le.trans hvT)
          (fun y t ht ↦ hderiv y t (Set.Icc_subset_Icc_right hwv.le ht))
          (fun y ↦ (hcont y).mono (Set.Icc_subset_Icc_right hwv.le))
        have h2 := ih w v hcard2 (hu.trans huw.le) hwv.le hvT
          (fun y t ht ↦ hderiv y t (Set.Icc_subset_Icc_left huw.le ht))
          (fun y ↦ (hcont y).mono (Set.Icc_subset_Icc_left huw.le))
        refine ⟨h1.1.trans h2.1, ?_⟩
        rw [← intervalIntegral.integral_add_adjacent_intervals h1.1 h2.1,
          tsum_Ioc_prod_split M u w v huw.le hwv.le ω
            (fun i s z ↦ Φ s (step ω i s z (jumpFoldLt T M x₀ step s ω)) -
              Φ s (jumpFoldLt T M x₀ step s ω))]
        linarith [h1.2, h2.2]
  exact h_ind (jumpTimes a b).card a b le_rfl ha hab hbT hΦ hΦ'_cont

lemma jumpFoldLe_eq_of_not_pos {n : ℕ} {α : Type*} (T M : ℝ) (x₀ : CubePoissonSpace n → α)
    (step : CubePoissonSpace n → Fin n → ℝ → ℝ → α → α)
    (hno : ¬ (0 < T ∧ 0 < M)) (t : ℝ) (ω : CubePoissonSpace n) :
    jumpFoldLe T M x₀ step t ω = x₀ ω := by
  have hTM : ¬ 0 < T ∨ ¬ 0 < M := not_and_or.mp hno
  rw [jumpFoldLe, Finset.filter_eq_empty_iff.mpr fun p hp _ ↦ by
      have hm := (mem_taggedJumpPoints T M ω _ _ _).mp (mkTaggedPt_ofLex p ▸ hp)
      rcases hTM with hT | hM <;> [exact hT (hm.2.1.1.trans hm.2.1.2);
        exact hM (hm.2.2.1.trans_le hm.2.2.2)], Finset.sort_empty, List.foldl_nil]

lemma jumpFoldLe_eq_of_insertPt_gt {n : ℕ} {α : Type*} (T M : ℝ)
    (x₀ : CubePoissonSpace n → α) (step : CubePoissonSpace n → Fin n → ℝ → ℝ → α → α)
    {r s : ℝ} (hrs : r < s) (i : Fin n) (z : ℝ) (ω : CubePoissonSpace n)
    (hx₀ : x₀ (ω.1, Function.update ω.2 i ((ω.2 i).insertPt (s, z))) = x₀ ω)
    (hstep : ∀ j s' z' a, s' ≤ r →
      step (ω.1, Function.update ω.2 i ((ω.2 i).insertPt (s, z))) j s' z' a = step ω j s' z' a) :
    jumpFoldLe T M x₀ step r (ω.1, Function.update ω.2 i ((ω.2 i).insertPt (s, z))) =
      jumpFoldLe T M x₀ step r ω := by
  let ω' : CubePoissonSpace n := (ω.1, Function.update ω.2 i ((ω.2 i).insertPt (s, z)))
  have hfilter : ((taggedJumpPoints T M ω').filter fun p ↦ (ofLex p).1 ≤ r) =
      ((taggedJumpPoints T M ω).filter fun p ↦ (ofLex p).1 ≤ r) := by
    ext p; obtain ⟨s', j, z', rfl⟩ : ∃ s' j z', p = mkTaggedPt s' j z' :=
      ⟨_, _, _, (mkTaggedPt_ofLex p).symm⟩
    simp only [Finset.mem_filter, mem_taggedJumpPoints, fst_ofLex_mkTaggedPt]
    by_cases hji : j = i
    · subst hji; simp only [ω', Function.update_self, PointConfig.pts_insertPt, Set.mem_insert_iff]
      refine ⟨fun ⟨⟨h1, h2, h3⟩, hle⟩ ↦ ⟨⟨h1.resolve_left fun h ↦ by
        rcases Prod.ext_iff.mp h with ⟨rfl, _⟩; exact (hrs.trans_le hle).false, h2, h3⟩, hle⟩,
        fun ⟨⟨h1, h2, h3⟩, hle⟩ ↦ ⟨⟨Or.inr h1, h2, h3⟩, hle⟩⟩
    · simp only [ω', Function.update_of_ne hji]
  have hfold : ∀ (L : List (TaggedJumpPt n)) (a : α), (∀ p ∈ L, (ofLex p).1 ≤ r) →
      L.foldl (applyTaggedStep step ω') a = L.foldl (applyTaggedStep step ω) a := fun L ↦ by
    induction L with
    | nil => intro _ _; rfl
    | cons p L ih =>
      intro a hp; simp only [List.foldl_cons]
      rw [applyTaggedStep, applyTaggedStep, hstep _ _ _ _ (hp p List.mem_cons_self)]
      exact ih _ fun q hq ↦ hp q (List.mem_cons_of_mem p hq)
  rw [jumpFoldLe, jumpFoldLe, hfilter, hx₀]
  exact hfold _ (x₀ ω) fun p hp ↦ (Finset.mem_filter.mp ((Finset.mem_sort (· ≤ ·)).mp hp)).2

lemma jumpFoldLe_eventuallyEq_right {n : ℕ} {α : Type*} (T M : ℝ)
    (x₀ : CubePoissonSpace n → α) (step : CubePoissonSpace n → Fin n → ℝ → ℝ → α → α)
    (t : ℝ) (ω : CubePoissonSpace n) :
    ∃ ε > 0, ∀ s ∈ Set.Ico t (t + ε),
      jumpFoldLe T M x₀ step s ω = jumpFoldLe T M x₀ step t ω := by
  let Sgt := (taggedJumpPoints T M ω).filter fun p ↦ t < (ofLex p).1
  by_cases hne : Sgt.Nonempty
  · obtain ⟨p₀, hp₀, hmin⟩ := Finset.exists_min_image Sgt (fun p ↦ (ofLex p).1) hne
    refine ⟨(ofLex p₀).1 - t, sub_pos.mpr (Finset.mem_filter.mp hp₀).2, fun s ⟨hts, hsp⟩ ↦ ?_⟩
    rw [jumpFoldLe, jumpFoldLe,
      show ((taggedJumpPoints T M ω).filter fun p ↦ (ofLex p).1 ≤ s) =
          ((taggedJumpPoints T M ω).filter fun p ↦ (ofLex p).1 ≤ t) from by
        ext p; simp only [Finset.mem_filter]
        exact ⟨fun ⟨hp, hps⟩ ↦ ⟨hp, by by_contra hnot; exact (hmin p (Finset.mem_filter.mpr
          ⟨hp, lt_of_not_ge hnot⟩)).not_gt (hps.trans_lt (by linarith))⟩,
          fun ⟨hp, hpt⟩ ↦ ⟨hp, hpt.trans hts⟩⟩]
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    refine ⟨1, zero_lt_one, fun s ⟨hts, _⟩ ↦ ?_⟩
    rw [jumpFoldLe, jumpFoldLe,
      show ((taggedJumpPoints T M ω).filter fun p ↦ (ofLex p).1 ≤ s) =
          ((taggedJumpPoints T M ω).filter fun p ↦ (ofLex p).1 ≤ t) from by
        ext p; simp only [Finset.mem_filter]
        refine ⟨fun ⟨hp, _⟩ ↦ ⟨hp, ?_⟩, fun ⟨hp, hpt⟩ ↦ ⟨hp, hpt.trans hts⟩⟩
        by_contra hnot
        exact Finset.notMem_empty p (hne ▸ Finset.mem_filter.mpr ⟨hp, lt_of_not_ge hnot⟩)]

lemma foldl_applyTaggedStep_congr {n : ℕ} {α : Type*}
    (step₁ step₂ : CubePoissonSpace n → Fin n → ℝ → ℝ → α → α)
    (ω₁ ω₂ : CubePoissonSpace n) (L : List (TaggedJumpPt n)) (a : α)
    (hstep : ∀ p ∈ L, ∀ x, step₁ ω₁ (ofLex (ofLex p).2).1 (ofLex p).1 (ofLex (ofLex p).2).2 x =
      step₂ ω₂ (ofLex (ofLex p).2).1 (ofLex p).1 (ofLex (ofLex p).2).2 x) :
    L.foldl (applyTaggedStep step₁ ω₁) a = L.foldl (applyTaggedStep step₂ ω₂) a := by
  induction L generalizing a with
  | nil => rfl
  | cons p L ih =>
    simp only [List.foldl_cons, applyTaggedStep]; rw [hstep p List.mem_cons_self a]
    exact ih _ fun q hq x ↦ hstep q (List.mem_cons_of_mem p hq) x

lemma jumpFoldLe_filter_le_split {n : ℕ} {α : Type*} (T M : ℝ)
    (x₀ : CubePoissonSpace n → α) (step : CubePoissonSpace n → Fin n → ℝ → ℝ → α → α)
    {a r b : ℝ} (har : a ≤ r) (hrb : r ≤ b) (ω : CubePoissonSpace n) :
    ((((taggedJumpPoints T M ω).filter fun p ↦ a < (ofLex p).1 ∧ (ofLex p).1 ≤ b).filter
        fun p ↦ (ofLex p).1 ≤ r).sort (· ≤ ·)).foldl
      (applyTaggedStep step ω) (jumpFoldLe T M x₀ step a ω) =
      jumpFoldLe T M x₀ step r ω := by
  have hfilt : (((taggedJumpPoints T M ω).filter fun p ↦ a < (ofLex p).1 ∧ (ofLex p).1 ≤ b).filter
      fun p ↦ (ofLex p).1 ≤ r) =
      (taggedJumpPoints T M ω).filter fun p ↦ a < (ofLex p).1 ∧ (ofLex p).1 ≤ r := by
    ext p; simp only [Finset.mem_filter]
    exact ⟨fun ⟨⟨h1, h2, _⟩, h3⟩ ↦ ⟨h1, h2, h3⟩, fun ⟨h1, h2, h3⟩ ↦ ⟨⟨h1, h2, h3.trans hrb⟩, h3⟩⟩
  rw [hfilt, ← jumpFoldLe_split T M x₀ step har ω]

lemma jumpFoldLe_eq_init_of_forall_le {n : ℕ} {α : Type*} (T M : ℝ)
    (x₀ : CubePoissonSpace n → α) (step : CubePoissonSpace n → Fin n → ℝ → ℝ → α → α)
    (t : ℝ) (ω : CubePoissonSpace n)
    (hfix : ∀ p ∈ taggedJumpPoints T M ω, (ofLex p).1 ≤ t →
      step ω (ofLex (ofLex p).2).1 (ofLex p).1 (ofLex (ofLex p).2).2 (x₀ ω) = x₀ ω) :
    jumpFoldLe T M x₀ step t ω = x₀ ω := by
  rw [jumpFoldLe]
  have hfold : ∀ (L : List (TaggedJumpPt n)),
      (∀ p ∈ L, step ω (ofLex (ofLex p).2).1 (ofLex p).1 (ofLex (ofLex p).2).2 (x₀ ω) = x₀ ω) →
      L.foldl (applyTaggedStep step ω) (x₀ ω) = x₀ ω := fun L ↦ by
    induction L with
    | nil => intro _; rfl
    | cons p L ih =>
      intro hp; simp only [List.foldl_cons, applyTaggedStep, hp p List.mem_cons_self]
      exact ih fun q hq ↦ hp q (List.mem_cons_of_mem p hq)
  exact hfold _ fun p hp ↦
    let h := Finset.mem_filter.mp ((Finset.mem_sort (· ≤ ·)).mp hp); hfix p h.1 h.2

lemma jumpFoldLe_map {n : ℕ} {α β : Type*} (T M : ℝ)
    (x₀ : CubePoissonSpace n → α) (step : CubePoissonSpace n → Fin n → ℝ → ℝ → α → α)
    (y₀ : CubePoissonSpace n → β) (step' : CubePoissonSpace n → Fin n → ℝ → ℝ → β → β)
    (π : α → β) {a b : ℝ} (hab : a ≤ b) (ω : CubePoissonSpace n)
    (hinit : π (jumpFoldLe T M x₀ step a ω) = jumpFoldLe T M y₀ step' a ω)
    (hstep : ∀ j s z x, a < s → s ≤ b → π (step ω j s z x) = step' ω j s z (π x)) :
    π (jumpFoldLe T M x₀ step b ω) = jumpFoldLe T M y₀ step' b ω := by
  have hfold : ∀ (L : List (TaggedJumpPt n)) (x : α),
      (∀ p ∈ L, a < (ofLex p).1 ∧ (ofLex p).1 ≤ b) →
      π (L.foldl (applyTaggedStep step ω) x) = L.foldl (applyTaggedStep step' ω) (π x) := fun L ↦ by
    induction L with
    | nil => intro _ _; rfl
    | cons p L ih =>
      intro x hp; simp only [List.foldl_cons, applyTaggedStep_def]
      have hp0 := hp p List.mem_cons_self
      rw [ih _ fun q hq ↦ hp q (List.mem_cons_of_mem p hq), hstep _ _ _ x hp0.1 hp0.2]
  rw [jumpFoldLe_split T M x₀ step hab ω, jumpFoldLe_split T M y₀ step' hab ω,
    hfold _ _ fun p hp ↦ (Finset.mem_filter.mp ((Finset.mem_sort (· ≤ ·)).mp hp)).2, hinit]

lemma jumpFoldLt_map {n : ℕ} {α β : Type*} (T M : ℝ)
    (x₀ : CubePoissonSpace n → α) (step : CubePoissonSpace n → Fin n → ℝ → ℝ → α → α)
    (y₀ : CubePoissonSpace n → β) (step' : CubePoissonSpace n → Fin n → ℝ → ℝ → β → β)
    (π : α → β) {a b : ℝ} (hab : a < b) (ω : CubePoissonSpace n)
    (hinit : π (jumpFoldLe T M x₀ step a ω) = jumpFoldLe T M y₀ step' a ω)
    (hstep : ∀ j s z x, a < s → s < b → π (step ω j s z x) = step' ω j s z (π x)) :
    π (jumpFoldLt T M x₀ step b ω) = jumpFoldLt T M y₀ step' b ω := by
  let S₁ := (taggedJumpPoints T M ω).filter fun p ↦ (ofLex p).1 ≤ a
  let S₂ := (taggedJumpPoints T M ω).filter fun p ↦ a < (ofLex p).1 ∧ (ofLex p).1 < b
  have hunion : S₁ ∪ S₂ = (taggedJumpPoints T M ω).filter fun p ↦ (ofLex p).1 < b := by
    ext p; simp only [S₁, S₂, Finset.mem_union, Finset.mem_filter]; grind
  have hlt : ∀ x ∈ S₁, ∀ y ∈ S₂, x < y := fun x hx y hy ↦ by
    rw [Finset.mem_filter] at hx hy
    rw [← mkTaggedPt_ofLex x, ← mkTaggedPt_ofLex y, mkTaggedPt_lt_iff]
    exact Or.inl (hx.2.trans_lt hy.2.1)
  have hfold : ∀ (L : List (TaggedJumpPt n)) (x : α),
      (∀ p ∈ L, a < (ofLex p).1 ∧ (ofLex p).1 < b) →
      π (L.foldl (applyTaggedStep step ω) x) = L.foldl (applyTaggedStep step' ω) (π x) := fun L ↦ by
    induction L with
    | nil => intro _ _; rfl
    | cons p L ih =>
      intro x hp; simp only [List.foldl_cons, applyTaggedStep_def]
      have hp0 := hp p List.mem_cons_self
      rw [ih _ fun q hq ↦ hp q (List.mem_cons_of_mem p hq), hstep _ _ _ x hp0.1 hp0.2]
  rw [jumpFoldLt, jumpFoldLt, ← hunion, sort_union_of_lt S₁ S₂ hlt, List.foldl_append,
    List.foldl_append]
  change π ((S₂.sort (· ≤ ·)).foldl (applyTaggedStep step ω) (jumpFoldLe T M x₀ step a ω)) =
    (S₂.sort (· ≤ ·)).foldl (applyTaggedStep step' ω) (jumpFoldLe T M y₀ step' a ω)
  rw [hfold _ _ fun p hp ↦ (Finset.mem_filter.mp ((Finset.mem_sort (· ≤ ·)).mp hp)).2, hinit]

lemma jumpFoldLe_init_congr {n : ℕ} {α : Type*} (T M : ℝ)
    (x₀ x₀' : CubePoissonSpace n → α) (step : CubePoissonSpace n → Fin n → ℝ → ℝ → α → α)
    (t : ℝ) (ω : CubePoissonSpace n) (h : x₀ ω = x₀' ω) :
    jumpFoldLe T M x₀ step t ω = jumpFoldLe T M x₀' step t ω := by
  simp only [jumpFoldLe, h]

end JumpFold

end Papers.arxiv_2608_15515
