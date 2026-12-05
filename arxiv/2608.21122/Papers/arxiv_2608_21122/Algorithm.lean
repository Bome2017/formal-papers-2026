module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Piotr Fryzlewicz, "LABS: Extending the
   scope of binary segmentation via a look-ahead device", arXiv:2608.21122 (v1),
   https://arxiv.org/abs/2608.21122. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Order.Round
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Binary Segmentation, LABS, and LABS-Grid Algorithms

This module formalizes the generic change-point segmentation recursions from Fryzlewicz (2026):
classical binary segmentation (`binSeg`), Look-Ahead Binary Segmentation (`labs`), the rounded
$M$-point grid search (`gridPoint`, `admissibleGridPairs`, `gridContrast`, `gridCandidateSet`,
`gridSearch`), and the grid-based extension (`labsGrid`), together with their structural
properties and the equivalence of `labsGrid` with `labs` when $M = R = 2$.

## Main declarations

- `leftmostArgmax`: leftmost maximizer of a real-valued function on a nonempty finite set of
  natural numbers, with `leftmostArgmax_mem`, `le_leftmostArgmax`, and `leftmostArgmax_le_of_eq`.
- `binSeg`: classical binary segmentation recursion, with unfolding equation `binSeg_eq` and
  interior containment `binSeg_subset_Ioo`.
- `labs`: Look-Ahead Binary Segmentation recursion, with unfolding equation `labs_eq`, interior
  containment `labs_subset_Ioo`, and branch characterizations `labs_le_max_contrast_le`,
  `labs_of_empty_children`, `labs_retest_accept`, and `labs_retest_reject`.
- `gridPoint`, `admissibleGridPairs`, `gridContrast`, `gridCandidateSet`, `gridSearch`: rounded
  $M$-point grid discretization and pooled contrast maximization, with boundary, monotonicity,
  half-unit rounding error (`abs_gridPoint_sub_le`), and `gridCandidateSet_eq_self`.
- `labsGrid`: grid-based Look-Ahead Binary Segmentation recursion, with unfolding equation
  `labsGrid_eq`, interior containment `labsGrid_subset_Ioo`, and `labsGrid_two_two_eq_labs`.

## Source correspondence

- Section 2 (`binSeg`): Classical Binary Segmentation (`Alg. BinSeg`).
- Section 3.1 (`leftmostArgmax`, `labs`): Look-Ahead Binary Segmentation (`Alg. LABS`).
- Section 3.2 (`gridPoint`, `admissibleGridPairs`, `gridContrast`, `gridCandidateSet`,
  `gridSearch`): Grid-based extension.
- Supplement Section S1 (`labsGrid`): LABS with grid-based contrast evaluation (`Alg. LABS-Grid`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2608_21122

/-! ### Leftmost argmax -/

/-- Leftmost maximizer of `f` on the nonempty finite set `S` of natural numbers. -/
noncomputable def leftmostArgmax (S : Finset ℕ) (hS : S.Nonempty) (f : ℕ → ℝ) : ℕ :=
  have := Classical.decEq ℝ
  (S.filter fun b ↦ f b = S.sup' hS f).min'
    ((Finset.exists_mem_eq_sup' hS f).elim fun b ⟨hb, hfb⟩ ↦
      ⟨b, Finset.mem_filter.mpr ⟨hb, hfb.symm⟩⟩)

/-- The leftmost maximizer of `f` on `S` belongs to `S`. -/
theorem leftmostArgmax_mem (S : Finset ℕ) (hS : S.Nonempty) (f : ℕ → ℝ) :
    leftmostArgmax S hS f ∈ S := by
  classical
  exact (Finset.mem_filter.mp (Finset.min'_mem _ _)).1

/-- The value of `f` at the leftmost maximizer equals the supremum `S.sup' hS f`. -/
theorem f_leftmostArgmax_eq_sup' (S : Finset ℕ) (hS : S.Nonempty) (f : ℕ → ℝ) :
    f (leftmostArgmax S hS f) = S.sup' hS f := by
  classical
  have hmem := Finset.min'_mem (S.filter fun b ↦ f b = S.sup' hS f)
    ((Finset.exists_mem_eq_sup' hS f).elim fun b ⟨hb, hfb⟩ ↦
      ⟨b, Finset.mem_filter.mpr ⟨hb, hfb.symm⟩⟩)
  exact (Finset.mem_filter.mp hmem).2

/-- Every element `b ∈ S` satisfies `f b ≤ f (leftmostArgmax S hS f)`. -/
theorem le_leftmostArgmax (S : Finset ℕ) (hS : S.Nonempty) (f : ℕ → ℝ) :
    ∀ b ∈ S, f b ≤ f (leftmostArgmax S hS f) := by
  intro b hb
  rw [f_leftmostArgmax_eq_sup' S hS f]
  exact Finset.le_sup' f hb

/-- Any element `b ∈ S` attaining the maximum value satisfies `leftmostArgmax S hS f ≤ b`. -/
theorem leftmostArgmax_le_of_eq (S : Finset ℕ) (hS : S.Nonempty) (f : ℕ → ℝ) :
    ∀ b ∈ S, f b = f (leftmostArgmax S hS f) → leftmostArgmax S hS f ≤ b := by
  intro b hb hfb
  classical
  rw [f_leftmostArgmax_eq_sup' S hS f] at hfb
  exact Finset.min'_le _ b (Finset.mem_filter.mpr ⟨hb, hfb⟩)

/-- Congruence for `leftmostArgmax` under set equality and pointwise agreement on the set. -/
theorem leftmostArgmax_congr {S₁ S₂ : Finset ℕ} (hS : S₁ = S₂) (h₁ : S₁.Nonempty)
    {f₁ f₂ : ℕ → ℝ} (hf : ∀ b ∈ S₁, f₁ b = f₂ b) :
    leftmostArgmax S₁ h₁ f₁ = leftmostArgmax S₂ (hS ▸ h₁) f₂ := by
  subst hS
  set b₁ := leftmostArgmax S₁ h₁ f₁
  set b₂ := leftmostArgmax S₁ h₁ f₂
  have hb₁_mem : b₁ ∈ S₁ := leftmostArgmax_mem S₁ h₁ f₁
  have hb₂_mem : b₂ ∈ S₁ := leftmostArgmax_mem S₁ h₁ f₂
  have hval : f₁ b₁ = f₁ b₂ := by
    apply le_antisymm
    · have hle : f₂ b₁ ≤ f₂ b₂ := le_leftmostArgmax S₁ h₁ f₂ b₁ hb₁_mem
      rwa [← hf b₁ hb₁_mem, ← hf b₂ hb₂_mem] at hle
    · exact le_leftmostArgmax S₁ h₁ f₁ b₂ hb₂_mem
  apply le_antisymm
  · exact leftmostArgmax_le_of_eq S₁ h₁ f₁ b₂ hb₂_mem hval.symm
  · exact leftmostArgmax_le_of_eq S₁ h₁ f₂ b₁ hb₁_mem
      ((hf b₁ hb₁_mem).symm.trans (hval.trans (hf b₂ hb₂_mem)))

/-! ### Classical Binary Segmentation and LABS -/

/-- Classical binary segmentation recursion on `(s, e]` with candidate sets `B`, contrast `C`,
and threshold `lam`. -/
noncomputable def binSeg (B : ℕ → ℕ → Finset ℕ) (C : ℕ → ℕ → ℕ → ℝ)
    (s e : ℕ) (lam : ℝ) : Finset ℕ :=
  if h : (B s e).Nonempty ∧ ∀ b ∈ B s e, s < b ∧ b < e then
    let bHat := leftmostArgmax (B s e) h.1 (C s e)
    if C s e bHat > lam then
      binSeg B C s bHat lam ∪ {bHat} ∪ binSeg B C bHat e lam
    else ∅
  else ∅
termination_by e - s
decreasing_by
  all_goals
    have hb := h.2 _ (leftmostArgmax_mem (B s e) h.1 (C s e))
    omega

/-- Unfolding equation for `binSeg` when candidate sets lie strictly inside `(u, v)`. -/
theorem binSeg_eq (B : ℕ → ℕ → Finset ℕ) (C : ℕ → ℕ → ℕ → ℝ)
    (hB : ∀ u v b, b ∈ B u v → u < b ∧ b < v) (s e : ℕ) (lam : ℝ) :
    binSeg B C s e lam =
      if hne : (B s e).Nonempty then
        let bHat := leftmostArgmax (B s e) hne (C s e)
        if C s e bHat > lam then
          binSeg B C s bHat lam ∪ {bHat} ∪ binSeg B C bHat e lam
        else ∅
      else ∅ := by
  rw [binSeg]
  by_cases hne : (B s e).Nonempty
  · have h : (B s e).Nonempty ∧ ∀ b ∈ B s e, s < b ∧ b < e := ⟨hne, hB s e⟩
    rw [dite_eq_left h, dite_eq_left hne]
  · have h : ¬ ((B s e).Nonempty ∧ ∀ b ∈ B s e, s < b ∧ b < e) := fun h' ↦ hne h'.1
    rw [dite_eq_right h, dite_eq_right hne]

/-- Every change-point returned by `binSeg` lies strictly between `s` and `e`. -/
theorem binSeg_subset_Ioo (B : ℕ → ℕ → Finset ℕ) (C : ℕ → ℕ → ℕ → ℝ)
    (hB : ∀ u v b, b ∈ B u v → u < b ∧ b < v) (s e : ℕ) (lam : ℝ) :
    ∀ x ∈ binSeg B C s e lam, s < x ∧ x < e := by
  induction hn : e - s using Nat.strong_induction_on generalizing s e with
  | ind n ih =>
    rw [binSeg_eq B C hB]
    by_cases hne : (B s e).Nonempty
    · rw [dite_eq_left hne]
      dsimp only
      set bHat := leftmostArgmax (B s e) hne (C s e)
      by_cases hgt : C s e bHat > lam
      · rw [ite_eq_left hgt]
        have hb := hB s e bHat (leftmostArgmax_mem (B s e) hne (C s e))
        have ihL := ih (bHat - s) (by omega) s bHat rfl
        have ihR := ih (e - bHat) (by omega) bHat e rfl
        intro x hx
        simp only [Finset.mem_union, Finset.mem_singleton] at hx
        rcases hx with (hx | rfl) | hx
        · exact ⟨(ihL x hx).1, (ihL x hx).2.trans hb.2⟩
        · exact hb
        · exact ⟨hb.1.trans (ihR x hx).1, (ihR x hx).2⟩
      · rw [ite_eq_right hgt]
        simp
    · rw [dite_eq_right hne]
      simp

/-- Look-Ahead Binary Segmentation recursion on `(s, e]` with candidate sets `B`, contrast `C`,
and threshold `lam`. -/
noncomputable def labs (B : ℕ → ℕ → Finset ℕ) (C : ℕ → ℕ → ℕ → ℝ)
    (s e : ℕ) (lam : ℝ) : Finset ℕ :=
  if h : (B s e).Nonempty ∧ ∀ b ∈ B s e, s < b ∧ b < e then
    let bHat := leftmostArgmax (B s e) h.1 (C s e)
    if C s e bHat > lam then
      let L := labs B C s bHat lam
      let R := labs B C bHat e lam
      if L.Nonempty ∨ R.Nonempty then
        let s' := if hL : L.Nonempty then L.max' hL else s
        let e' := if hR : R.Nonempty then R.min' hR else e
        if hne' : (B s' e').Nonempty then
          let bHat' := leftmostArgmax (B s' e') hne' (C s' e')
          if C s' e' bHat' > lam then L ∪ {bHat'} ∪ R else L ∪ R
        else L ∪ R
      else L ∪ {bHat} ∪ R
    else ∅
  else ∅
termination_by e - s
decreasing_by
  all_goals
    have hb := h.2 _ (leftmostArgmax_mem (B s e) h.1 (C s e))
    omega

/-- Unfolding equation for `labs` when candidate sets lie strictly inside `(u, v)`. -/
theorem labs_eq (B : ℕ → ℕ → Finset ℕ) (C : ℕ → ℕ → ℕ → ℝ)
    (hB : ∀ u v b, b ∈ B u v → u < b ∧ b < v) (s e : ℕ) (lam : ℝ) :
    labs B C s e lam =
      if hne : (B s e).Nonempty then
        let bHat := leftmostArgmax (B s e) hne (C s e)
        if C s e bHat > lam then
          let L := labs B C s bHat lam
          let R := labs B C bHat e lam
          if L.Nonempty ∨ R.Nonempty then
            let s' := if hL : L.Nonempty then L.max' hL else s
            let e' := if hR : R.Nonempty then R.min' hR else e
            if hne' : (B s' e').Nonempty then
              let bHat' := leftmostArgmax (B s' e') hne' (C s' e')
              if C s' e' bHat' > lam then L ∪ {bHat'} ∪ R else L ∪ R
            else L ∪ R
          else L ∪ {bHat} ∪ R
        else ∅
      else ∅ := by
  rw [labs]
  by_cases hne : (B s e).Nonempty
  · have h : (B s e).Nonempty ∧ ∀ b ∈ B s e, s < b ∧ b < e := ⟨hne, hB s e⟩
    rw [dite_eq_left h, dite_eq_left hne]
  · have h : ¬ ((B s e).Nonempty ∧ ∀ b ∈ B s e, s < b ∧ b < e) := fun h' ↦ hne h'.1
    rw [dite_eq_right h, dite_eq_right hne]

/-- Every change-point returned by `labs` lies strictly between `s` and `e`. -/
theorem labs_subset_Ioo (B : ℕ → ℕ → Finset ℕ) (C : ℕ → ℕ → ℕ → ℝ)
    (hB : ∀ u v b, b ∈ B u v → u < b ∧ b < v) (s e : ℕ) (lam : ℝ) :
    ∀ x ∈ labs B C s e lam, s < x ∧ x < e := by
  induction hn : e - s using Nat.strong_induction_on generalizing s e with
  | ind n ih =>
    rw [labs_eq B C hB]
    by_cases hne : (B s e).Nonempty
    · rw [dite_eq_left hne]
      dsimp only
      set bHat := leftmostArgmax (B s e) hne (C s e)
      by_cases hgt : C s e bHat > lam
      · rw [ite_eq_left hgt]
        have hb := hB s e bHat (leftmostArgmax_mem (B s e) hne (C s e))
        have ihL := ih (bHat - s) (by omega) s bHat rfl
        have ihR := ih (e - bHat) (by omega) bHat e rfl
        set L := labs B C s bHat lam
        set R := labs B C bHat e lam
        by_cases hLR : L.Nonempty ∨ R.Nonempty
        · rw [ite_eq_left hLR]
          set s' := if hL : L.Nonempty then L.max' hL else s
          set e' := if hR : R.Nonempty then R.min' hR else e
          have hs' : s ≤ s' := by
            dsimp only [s']
            by_cases hL : L.Nonempty
            · rw [dite_eq_left hL]
              exact (ihL _ (Finset.max'_mem L hL)).1.le
            · rw [dite_eq_right hL]
          have he' : e' ≤ e := by
            dsimp only [e']
            by_cases hR : R.Nonempty
            · rw [dite_eq_left hR]
              exact (ihR _ (Finset.min'_mem R hR)).2.le
            · rw [dite_eq_right hR]
          by_cases hne' : (B s' e').Nonempty
          · rw [dite_eq_left hne']
            set bHat' := leftmostArgmax (B s' e') hne' (C s' e')
            by_cases hgt' : C s' e' bHat' > lam
            · rw [ite_eq_left hgt']
              have hb' := hB s' e' bHat' (leftmostArgmax_mem (B s' e') hne' (C s' e'))
              intro x hx
              simp only [Finset.mem_union, Finset.mem_singleton] at hx
              rcases hx with (hx | rfl) | hx
              · exact ⟨(ihL x hx).1, (ihL x hx).2.trans hb.2⟩
              · exact ⟨hs'.trans_lt hb'.1, hb'.2.trans_le he'⟩
              · exact ⟨hb.1.trans (ihR x hx).1, (ihR x hx).2⟩
            · rw [ite_eq_right hgt']
              intro x hx
              rcases Finset.mem_union.mp hx with hx | hx
              · exact ⟨(ihL x hx).1, (ihL x hx).2.trans hb.2⟩
              · exact ⟨hb.1.trans (ihR x hx).1, (ihR x hx).2⟩
          · rw [dite_eq_right hne']
            intro x hx
            rcases Finset.mem_union.mp hx with hx | hx
            · exact ⟨(ihL x hx).1, (ihL x hx).2.trans hb.2⟩
            · exact ⟨hb.1.trans (ihR x hx).1, (ihR x hx).2⟩
        · rw [ite_eq_right hLR]
          intro x hx
          simp only [Finset.mem_union, Finset.mem_singleton] at hx
          rcases hx with (hx | rfl) | hx
          · exact ⟨(ihL x hx).1, (ihL x hx).2.trans hb.2⟩
          · exact hb
          · exact ⟨hb.1.trans (ihR x hx).1, (ihR x hx).2⟩
      · rw [ite_eq_right hgt]
        simp
    · rw [dite_eq_right hne]
      simp

/-- When the candidate set `B s e` is empty, `labs` returns `∅`. -/
theorem labs_of_not_nonempty (B : ℕ → ℕ → Finset ℕ) (C : ℕ → ℕ → ℕ → ℝ)
    (s e : ℕ) (lam : ℝ) (hne : ¬ (B s e).Nonempty) :
    labs B C s e lam = ∅ := by
  rw [labs]
  exact dite_eq_right (fun h ↦ hne h.1)

/-- When the maximum contrast on `(s, e]` is at most `lam`, `labs` returns `∅`. -/
theorem labs_le_max_contrast_le (B : ℕ → ℕ → Finset ℕ) (C : ℕ → ℕ → ℕ → ℝ)
    (hB : ∀ u v b, b ∈ B u v → u < b ∧ b < v) (s e : ℕ) (lam : ℝ)
    (hBne : (B s e).Nonempty)
    (hle : C s e (leftmostArgmax (B s e) hBne (C s e)) ≤ lam) :
    labs B C s e lam = ∅ := by
  rw [labs_eq B C hB, dite_eq_left hBne]
  exact ite_eq_right (not_lt_of_ge hle)

/-- When the proposal exceeds `lam` and both child recursions return `∅`, `labs` returns
the singleton `{bHat}`. -/
theorem labs_of_empty_children (B : ℕ → ℕ → Finset ℕ) (C : ℕ → ℕ → ℕ → ℝ)
    (hB : ∀ u v b, b ∈ B u v → u < b ∧ b < v) (s e : ℕ) (lam : ℝ)
    (hne : (B s e).Nonempty)
    (hgt : C s e (leftmostArgmax (B s e) hne (C s e)) > lam)
    (hL : labs B C s (leftmostArgmax (B s e) hne (C s e)) lam = ∅)
    (hR : labs B C (leftmostArgmax (B s e) hne (C s e)) e lam = ∅) :
    labs B C s e lam = {leftmostArgmax (B s e) hne (C s e)} := by
  rw [labs_eq B C hB, dite_eq_left hne, ite_eq_left hgt]
  dsimp only
  rw [hL, hR]
  simp

/-- When at least one child recursion is nonempty and the look-ahead re-test exceeds `lam`,
`labs` returns `L ∪ {bHat'} ∪ R`. -/
theorem labs_retest_accept (B : ℕ → ℕ → Finset ℕ) (C : ℕ → ℕ → ℕ → ℝ)
    (hB : ∀ u v b, b ∈ B u v → u < b ∧ b < v) (s e : ℕ) (lam : ℝ)
    (hne : (B s e).Nonempty)
    (hgt : C s e (leftmostArgmax (B s e) hne (C s e)) > lam)
    (hLR : (labs B C s (leftmostArgmax (B s e) hne (C s e)) lam).Nonempty ∨
      (labs B C (leftmostArgmax (B s e) hne (C s e)) e lam).Nonempty)
    (hne' : (B
      (if hL : (labs B C s (leftmostArgmax (B s e) hne (C s e)) lam).Nonempty
        then (labs B C s (leftmostArgmax (B s e) hne (C s e)) lam).max' hL else s)
      (if hR : (labs B C (leftmostArgmax (B s e) hne (C s e)) e lam).Nonempty
        then (labs B C (leftmostArgmax (B s e) hne (C s e)) e lam).min' hR else e)).Nonempty)
    (hgt' : C
      (if hL : (labs B C s (leftmostArgmax (B s e) hne (C s e)) lam).Nonempty
        then (labs B C s (leftmostArgmax (B s e) hne (C s e)) lam).max' hL else s)
      (if hR : (labs B C (leftmostArgmax (B s e) hne (C s e)) e lam).Nonempty
        then (labs B C (leftmostArgmax (B s e) hne (C s e)) e lam).min' hR else e)
      (leftmostArgmax
        (B
          (if hL : (labs B C s (leftmostArgmax (B s e) hne (C s e)) lam).Nonempty
            then (labs B C s (leftmostArgmax (B s e) hne (C s e)) lam).max' hL else s)
          (if hR : (labs B C (leftmostArgmax (B s e) hne (C s e)) e lam).Nonempty
            then (labs B C (leftmostArgmax (B s e) hne (C s e)) e lam).min' hR else e))
        hne'
        (C
          (if hL : (labs B C s (leftmostArgmax (B s e) hne (C s e)) lam).Nonempty
            then (labs B C s (leftmostArgmax (B s e) hne (C s e)) lam).max' hL else s)
          (if hR : (labs B C (leftmostArgmax (B s e) hne (C s e)) e lam).Nonempty
            then (labs B C (leftmostArgmax (B s e) hne (C s e)) e lam).min' hR else e))) >
      lam) :
    labs B C s e lam =
      labs B C s (leftmostArgmax (B s e) hne (C s e)) lam ∪
        {leftmostArgmax
          (B
            (if hL : (labs B C s (leftmostArgmax (B s e) hne (C s e)) lam).Nonempty
              then (labs B C s (leftmostArgmax (B s e) hne (C s e)) lam).max' hL else s)
            (if hR : (labs B C (leftmostArgmax (B s e) hne (C s e)) e lam).Nonempty
              then (labs B C (leftmostArgmax (B s e) hne (C s e)) e lam).min' hR else e))
          hne'
          (C
            (if hL : (labs B C s (leftmostArgmax (B s e) hne (C s e)) lam).Nonempty
              then (labs B C s (leftmostArgmax (B s e) hne (C s e)) lam).max' hL else s)
            (if hR : (labs B C (leftmostArgmax (B s e) hne (C s e)) e lam).Nonempty
              then (labs B C (leftmostArgmax (B s e) hne (C s e)) e lam).min' hR else e))} ∪
        labs B C (leftmostArgmax (B s e) hne (C s e)) e lam := by
  rw [labs_eq B C hB, dite_eq_left hne, ite_eq_left hgt]
  dsimp only
  rw [ite_eq_left hLR, dite_eq_left hne', ite_eq_left hgt']

/-- When at least one child recursion is nonempty and the look-ahead re-test fails (either
because the refined candidate set is empty or its maximum contrast is at most `lam`), `labs`
discards the parent estimate and returns `L ∪ R`. -/
theorem labs_retest_reject (B : ℕ → ℕ → Finset ℕ) (C : ℕ → ℕ → ℕ → ℝ)
    (hB : ∀ u v b, b ∈ B u v → u < b ∧ b < v) (s e : ℕ) (lam : ℝ)
    (hne : (B s e).Nonempty)
    (hgt : C s e (leftmostArgmax (B s e) hne (C s e)) > lam)
    (hLR : (labs B C s (leftmostArgmax (B s e) hne (C s e)) lam).Nonempty ∨
      (labs B C (leftmostArgmax (B s e) hne (C s e)) e lam).Nonempty)
    (hrej : ∀ hne' : (B
      (if hL : (labs B C s (leftmostArgmax (B s e) hne (C s e)) lam).Nonempty
        then (labs B C s (leftmostArgmax (B s e) hne (C s e)) lam).max' hL else s)
      (if hR : (labs B C (leftmostArgmax (B s e) hne (C s e)) e lam).Nonempty
        then (labs B C (leftmostArgmax (B s e) hne (C s e)) e lam).min' hR
        else e)).Nonempty,
      C
        (if hL : (labs B C s (leftmostArgmax (B s e) hne (C s e)) lam).Nonempty
          then (labs B C s (leftmostArgmax (B s e) hne (C s e)) lam).max' hL else s)
        (if hR : (labs B C (leftmostArgmax (B s e) hne (C s e)) e lam).Nonempty
          then (labs B C (leftmostArgmax (B s e) hne (C s e)) e lam).min' hR else e)
        (leftmostArgmax
          (B
            (if hL : (labs B C s (leftmostArgmax (B s e) hne (C s e)) lam).Nonempty
              then (labs B C s (leftmostArgmax (B s e) hne (C s e)) lam).max' hL else s)
            (if hR : (labs B C (leftmostArgmax (B s e) hne (C s e)) e lam).Nonempty
              then (labs B C (leftmostArgmax (B s e) hne (C s e)) e lam).min' hR else e))
          hne'
          (C
            (if hL : (labs B C s (leftmostArgmax (B s e) hne (C s e)) lam).Nonempty
              then (labs B C s (leftmostArgmax (B s e) hne (C s e)) lam).max' hL else s)
            (if hR : (labs B C (leftmostArgmax (B s e) hne (C s e)) e lam).Nonempty
              then (labs B C (leftmostArgmax (B s e) hne (C s e)) e lam).min' hR else e))) ≤
        lam) :
    labs B C s e lam =
      labs B C s (leftmostArgmax (B s e) hne (C s e)) lam ∪
        labs B C (leftmostArgmax (B s e) hne (C s e)) e lam := by
  rw [labs_eq B C hB, dite_eq_left hne, ite_eq_left hgt]
  dsimp only
  rw [ite_eq_left hLR]
  by_cases hne' : (B
    (if hL : (labs B C s (leftmostArgmax (B s e) hne (C s e)) lam).Nonempty
      then (labs B C s (leftmostArgmax (B s e) hne (C s e)) lam).max' hL else s)
    (if hR : (labs B C (leftmostArgmax (B s e) hne (C s e)) e lam).Nonempty
      then (labs B C (leftmostArgmax (B s e) hne (C s e)) e lam).min' hR else e)).Nonempty
  · rw [dite_eq_left hne', ite_eq_right (not_lt_of_ge (hrej hne'))]
  · rw [dite_eq_right hne']

/-! ### Grid-Based Extension and LABS-Grid -/

/-- The `i`-th point of an equally spaced `M`-point grid on `[s, e]`, rounded to the nearest
integer. -/
noncomputable def gridPoint (s e M : ℕ) (i : Fin M) : ℕ :=
  (round ((s : ℝ) + (i.1 : ℝ) * ((e : ℝ) - s) / ((M - 1 : ℕ) : ℝ))).toNat

private lemma round_mono {x y : ℝ} (hxy : x ≤ y) : round x ≤ round y := by
  rw [round_eq, round_eq]
  exact Int.floor_mono (by linarith)

/-- The first grid point (`i = 0`) equals `s` whenever `0 < M`. -/
theorem gridPoint_zero (s e M : ℕ) (hM : 0 < M) :
    gridPoint s e M ⟨0, hM⟩ = s := by
  simp [gridPoint]

/-- The last grid point (`i = M - 1`) equals `e` whenever `2 ≤ M`. -/
theorem gridPoint_last (s e M : ℕ) (hM : 2 ≤ M) :
    gridPoint s e M ⟨M - 1, Nat.sub_lt (by omega) Nat.one_pos⟩ = e := by
  unfold gridPoint
  have hM1 : ((M - 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [mul_div_cancel_left₀ _ hM1, add_sub_cancel, round_natCast, Int.toNat_natCast]

/-- Every grid point satisfies `s ≤ gridPoint s e M i` when `s ≤ e`. -/
theorem s_le_gridPoint (s e M : ℕ) (hse : s ≤ e) (i : Fin M) :
    s ≤ gridPoint s e M i := by
  unfold gridPoint
  have hnonneg : 0 ≤ (i.1 : ℝ) * ((e : ℝ) - s) / ((M - 1 : ℕ) : ℝ) := by
    have h1 : (0 : ℝ) ≤ (e : ℝ) - s := sub_nonneg.mpr (Nat.cast_le.mpr hse)
    positivity
  have hround :
      (s : ℤ) ≤ round ((s : ℝ) + (i.1 : ℝ) * ((e : ℝ) - s) / ((M - 1 : ℕ) : ℝ)) := by
    simpa only [round_natCast] using round_mono (le_add_of_nonneg_right (a := (s : ℝ)) hnonneg)
  omega

/-- Every grid point satisfies `gridPoint s e M i ≤ e` when `s ≤ e`. -/
theorem gridPoint_le_e (s e M : ℕ) (hse : s ≤ e) (i : Fin M) :
    gridPoint s e M i ≤ e := by
  unfold gridPoint
  have hle : (s : ℝ) + (i.1 : ℝ) * ((e : ℝ) - s) / ((M - 1 : ℕ) : ℝ) ≤ (e : ℝ) := by
    by_cases hM : M ≤ 1
    · have hi : i.1 = 0 := by omega
      simp [hi, hse]
    · have hM1pos : (0 : ℝ) < ((M - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
      have hi : (i.1 : ℝ) ≤ ((M - 1 : ℕ) : ℝ) := Nat.cast_le.mpr (by omega)
      have hes : (0 : ℝ) ≤ (e : ℝ) - s := sub_nonneg.mpr (Nat.cast_le.mpr hse)
      calc
        (s : ℝ) + (i.1 : ℝ) * ((e : ℝ) - s) / ((M - 1 : ℕ) : ℝ)
            ≤ (s : ℝ) + ((M - 1 : ℕ) : ℝ) * ((e : ℝ) - s) / ((M - 1 : ℕ) : ℝ) := by
              gcongr
        _ = (e : ℝ) := by
              rw [mul_div_cancel_left₀ _ hM1pos.ne', add_sub_cancel]
  have hround :
      round ((s : ℝ) + (i.1 : ℝ) * ((e : ℝ) - s) / ((M - 1 : ℕ) : ℝ)) ≤ (e : ℤ) := by
    simpa only [round_natCast] using round_mono hle
  omega

/-- Grid points are monotone in the index `i : Fin M` when `s ≤ e`. -/
theorem gridPoint_mono (s e M : ℕ) (hse : s ≤ e) {i j : Fin M} (hij : i ≤ j) :
    gridPoint s e M i ≤ gridPoint s e M j := by
  unfold gridPoint
  have hle :
      (s : ℝ) + (i.1 : ℝ) * ((e : ℝ) - s) / ((M - 1 : ℕ) : ℝ) ≤
        (s : ℝ) + (j.1 : ℝ) * ((e : ℝ) - s) / ((M - 1 : ℕ) : ℝ) := by
    have hij' : (i.1 : ℝ) ≤ (j.1 : ℝ) := Nat.cast_le.mpr hij
    have hes : (0 : ℝ) ≤ (e : ℝ) - s := sub_nonneg.mpr (Nat.cast_le.mpr hse)
    gcongr
  have hround := round_mono hle
  omega

/-- Each rounded grid point differs from its unrounded real grid coordinate by at most `1 / 2`. -/
theorem abs_gridPoint_sub_le (s e M : ℕ) (hse : s ≤ e) (i : Fin M) :
    |(gridPoint s e M i : ℝ) -
      ((s : ℝ) + (i.1 : ℝ) * ((e : ℝ) - s) / ((M - 1 : ℕ) : ℝ))| ≤ 1 / 2 := by
  set x : ℝ := (s : ℝ) + (i.1 : ℝ) * ((e : ℝ) - s) / ((M - 1 : ℕ) : ℝ)
  have hx_nonneg : 0 ≤ x := by
    have h1 : (0 : ℝ) ≤ (e : ℝ) - s := sub_nonneg.mpr (Nat.cast_le.mpr hse)
    positivity
  have hround_nonneg : 0 ≤ round x := by
    simpa only [round_zero] using round_mono hx_nonneg
  have hcast : (gridPoint s e M i : ℝ) = (round x : ℝ) := by
    change ((round x).toNat : ℝ) = (round x : ℝ)
    exact_mod_cast Int.toNat_of_nonneg hround_nonneg
  rw [hcast, abs_sub_comm]
  exact abs_sub_round x

/-- Admissible index pairs `(i, j)` with `i < j` on the `M`-point grid of `[s, e]` whose induced
sub-interval `(g_i, g_j]` has a nonempty candidate set. -/
noncomputable def admissibleGridPairs (B : ℕ → ℕ → Finset ℕ) (s e M : ℕ) :
    Finset (Fin M × Fin M) :=
  (Finset.univ : Finset (Fin M × Fin M)).filter fun p ↦
    p.1 < p.2 ∧ (B (gridPoint s e M p.1) (gridPoint s e M p.2)).Nonempty

/-- Membership characterization for `admissibleGridPairs`. -/
theorem mem_admissibleGridPairs (B : ℕ → ℕ → Finset ℕ) (s e M : ℕ) (p : Fin M × Fin M) :
    p ∈ admissibleGridPairs B s e M ↔
      p.1 < p.2 ∧ (B (gridPoint s e M p.1) (gridPoint s e M p.2)).Nonempty := by
  simp [admissibleGridPairs]

/-- Membership characterization for `admissibleGridPairs` when nonemptiness of `B u v` is
equivalent to `v - u ≥ 3`. -/
theorem mem_admissibleGridPairs_of_gap_three (B : ℕ → ℕ → Finset ℕ)
    (hB : ∀ u v, (B u v).Nonempty ↔ v - u ≥ 3) (s e M : ℕ) (p : Fin M × Fin M) :
    p ∈ admissibleGridPairs B s e M ↔
      p.1 < p.2 ∧ gridPoint s e M p.2 - gridPoint s e M p.1 ≥ 3 := by
  rw [mem_admissibleGridPairs, hB]

/-- Admissible grid pairs `(i, j)` on `[s, e]` whose induced candidate set `B g_i g_j` contains
`b`. -/
noncomputable def gridContrastPairs (B : ℕ → ℕ → Finset ℕ) (M s e b : ℕ) :
    Finset (Fin M × Fin M) :=
  (admissibleGridPairs B s e M).filter fun p ↦
    b ∈ B (gridPoint s e M p.1) (gridPoint s e M p.2)

/-- Pooled grid contrast at location `b`: maximum of `C (g_i) (g_j) b` over all admissible grid
pairs `(i, j)` for which `b ∈ B (g_i) (g_j)`, or `0` if no such pair exists. -/
noncomputable def gridContrast (B : ℕ → ℕ → Finset ℕ) (C : ℕ → ℕ → ℕ → ℝ)
    (M s e b : ℕ) : ℝ :=
  if hP : (gridContrastPairs B M s e b).Nonempty then
    (gridContrastPairs B M s e b).sup' hP fun p ↦
      C (gridPoint s e M p.1) (gridPoint s e M p.2) b
  else 0

/-- Union of candidate sets across all admissible grid pairs on `[s, e]`. -/
noncomputable def gridCandidateSet (B : ℕ → ℕ → Finset ℕ) (M s e : ℕ) : Finset ℕ :=
  (admissibleGridPairs B s e M).biUnion fun p ↦ B (gridPoint s e M p.1) (gridPoint s e M p.2)

/-- Every admissible grid pair containing `b` bounds `gridContrast` from below. -/
theorem le_gridContrast (B : ℕ → ℕ → Finset ℕ) (C : ℕ → ℕ → ℕ → ℝ) (M s e b : ℕ)
    {p : Fin M × Fin M} (hp : p ∈ admissibleGridPairs B s e M)
    (hb : b ∈ B (gridPoint s e M p.1) (gridPoint s e M p.2)) :
    C (gridPoint s e M p.1) (gridPoint s e M p.2) b ≤ gridContrast B C M s e b := by
  have hpP : p ∈ gridContrastPairs B M s e b := Finset.mem_filter.mpr ⟨hp, hb⟩
  have hP : (gridContrastPairs B M s e b).Nonempty := ⟨p, hpP⟩
  rw [gridContrast, dite_eq_left hP]
  exact Finset.le_sup' (s := gridContrastPairs B M s e b)
    (f := fun q ↦ C (gridPoint s e M q.1) (gridPoint s e M q.2) b) hpP

/-- For any `b ∈ gridCandidateSet B M s e`, there is an admissible grid pair attaining
`gridContrast B C M s e b`. -/
theorem exists_eq_gridContrast (B : ℕ → ℕ → Finset ℕ) (C : ℕ → ℕ → ℕ → ℝ) (M s e b : ℕ)
    (hb : b ∈ gridCandidateSet B M s e) :
    ∃ p ∈ admissibleGridPairs B s e M,
      b ∈ B (gridPoint s e M p.1) (gridPoint s e M p.2) ∧
        gridContrast B C M s e b = C (gridPoint s e M p.1) (gridPoint s e M p.2) b := by
  obtain ⟨p, hp, hbp⟩ := Finset.mem_biUnion.mp hb
  have hP : (gridContrastPairs B M s e b).Nonempty := ⟨p, Finset.mem_filter.mpr ⟨hp, hbp⟩⟩
  rw [gridContrast, dite_eq_left hP]
  obtain ⟨q, hqP, hqeq⟩ :=
    Finset.exists_mem_eq_sup' hP (fun q ↦ C (gridPoint s e M q.1) (gridPoint s e M q.2) b)
  rcases Finset.mem_filter.mp hqP with ⟨hq, hbq⟩
  exact ⟨q, hq, hbq, hqeq⟩

/-- When `2 ≤ M`, `s ≤ e`, and `B` is monotone under interval shrinking, the pooled grid
candidate set equals `B s e`. -/
theorem gridCandidateSet_eq_self (B : ℕ → ℕ → Finset ℕ) (M s e : ℕ)
    (hM : 2 ≤ M) (hse : s ≤ e)
    (hmono : ∀ u₁ u₂ v₂ v₁, u₁ ≤ u₂ → v₂ ≤ v₁ → B u₂ v₂ ⊆ B u₁ v₁) :
    gridCandidateSet B M s e = B s e := by
  apply Finset.Subset.antisymm
  · intro b hb
    obtain ⟨p, _, hbp⟩ := Finset.mem_biUnion.mp hb
    exact hmono s (gridPoint s e M p.1) (gridPoint s e M p.2) e
      (s_le_gridPoint s e M hse p.1) (gridPoint_le_e s e M hse p.2) hbp
  · intro b hb
    let i₀ : Fin M := ⟨0, by omega⟩
    let i₁ : Fin M := ⟨M - 1, Nat.sub_lt (by omega) Nat.one_pos⟩
    have hi₀ : gridPoint s e M i₀ = s := gridPoint_zero s e M (by omega)
    have hi₁ : gridPoint s e M i₁ = e := gridPoint_last s e M hM
    have hp : (i₀, i₁) ∈ admissibleGridPairs B s e M := by
      rw [mem_admissibleGridPairs, hi₀, hi₁]
      exact ⟨Fin.mk_lt_mk.mpr (by omega), ⟨b, hb⟩⟩
    exact Finset.mem_biUnion.mpr ⟨(i₀, i₁), hp, by simpa [hi₀, hi₁] using hb⟩

/-- Grid search on `[s, e]` with `M` grid points, returning `none` if `gridCandidateSet` is
empty and `some (bHat, gridContrast B C M s e bHat)` otherwise. -/
noncomputable def gridSearch (B : ℕ → ℕ → Finset ℕ) (C : ℕ → ℕ → ℕ → ℝ)
    (M s e : ℕ) : Option (ℕ × ℝ) :=
  if hne : (gridCandidateSet B M s e).Nonempty then
    let bHat := leftmostArgmax (gridCandidateSet B M s e) hne (gridContrast B C M s e)
    some (bHat, gridContrast B C M s e bHat)
  else none

/-- `gridSearch` returns `none` if and only if `gridCandidateSet` is empty. -/
theorem gridSearch_eq_none_iff (B : ℕ → ℕ → Finset ℕ) (C : ℕ → ℕ → ℕ → ℝ) (M s e : ℕ) :
    gridSearch B C M s e = none ↔ gridCandidateSet B M s e = ∅ := by
  unfold gridSearch
  by_cases hne : (gridCandidateSet B M s e).Nonempty
  · rw [dite_eq_left hne]
    simp [Finset.nonempty_iff_ne_empty.mp hne]
  · rw [dite_eq_right hne]
    simp [Finset.not_nonempty_iff_eq_empty.mp hne]

/-- If `gridSearch` returns `some (bHat, W)`, then `bHat ∈ gridCandidateSet B M s e` and
`W = gridContrast B C M s e bHat`. -/
theorem gridSearch_some_mem (B : ℕ → ℕ → Finset ℕ) (C : ℕ → ℕ → ℕ → ℝ)
    (M s e bHat : ℕ) (W : ℝ) (hgs : gridSearch B C M s e = some (bHat, W)) :
    bHat ∈ gridCandidateSet B M s e ∧ W = gridContrast B C M s e bHat := by
  unfold gridSearch at hgs
  by_cases hne : (gridCandidateSet B M s e).Nonempty
  · rw [dite_eq_left hne] at hgs
    cases hgs
    exact ⟨leftmostArgmax_mem (gridCandidateSet B M s e) hne (gridContrast B C M s e), rfl⟩
  · rw [dite_eq_right hne] at hgs
    cases hgs

/-- If `gridSearch` returns `some (bHat, W)`, then `W` bounds `gridContrast B C M s e b` for
every `b ∈ gridCandidateSet B M s e`. -/
theorem le_of_gridSearch_some (B : ℕ → ℕ → Finset ℕ) (C : ℕ → ℕ → ℕ → ℝ)
    (M s e bHat : ℕ) (W : ℝ) (hgs : gridSearch B C M s e = some (bHat, W)) :
    ∀ b ∈ gridCandidateSet B M s e, gridContrast B C M s e b ≤ W := by
  unfold gridSearch at hgs
  by_cases hne : (gridCandidateSet B M s e).Nonempty
  · rw [dite_eq_left hne] at hgs
    cases hgs
    exact le_leftmostArgmax (gridCandidateSet B M s e) hne (gridContrast B C M s e)
  · rw [dite_eq_right hne] at hgs
    cases hgs

private lemma gridCandidateSet_subset_Ioo (B : ℕ → ℕ → Finset ℕ)
    (hB : ∀ u v b, b ∈ B u v → u < b ∧ b < v) (M s e : ℕ) :
    ∀ b ∈ gridCandidateSet B M s e, s < b ∧ b < e := by
  intro b hb
  obtain ⟨p, hp, hbp⟩ := Finset.mem_biUnion.mp hb
  rw [mem_admissibleGridPairs] at hp
  obtain ⟨hlt, _⟩ := hp
  have hgp : gridPoint s e M p.1 < b ∧ b < gridPoint s e M p.2 := hB _ _ b hbp
  have hse : s ≤ e := by
    by_contra hlt_se
    push Not at hlt_se
    have hM2 : 2 ≤ M := by omega
    have hM1pos : (0 : ℝ) < ((M - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have hes : (e : ℝ) - s < 0 := sub_neg.mpr (Nat.cast_lt.mpr hlt_se)
    have hij : (p.1.1 : ℝ) < (p.2.1 : ℝ) := Nat.cast_lt.mpr hlt
    have hcoord :
        (s : ℝ) + (p.2.1 : ℝ) * ((e : ℝ) - s) / ((M - 1 : ℕ) : ℝ) ≤
          (s : ℝ) + (p.1.1 : ℝ) * ((e : ℝ) - s) / ((M - 1 : ℕ) : ℝ) := by
      have hmul : (p.2.1 : ℝ) * ((e : ℝ) - s) ≤ (p.1.1 : ℝ) * ((e : ℝ) - s) :=
        mul_le_mul_of_nonpos_right hij.le hes.le
      linarith [div_le_div_of_nonneg_right hmul hM1pos.le]
    have hround := round_mono hcoord
    have hle_gp : gridPoint s e M p.2 ≤ gridPoint s e M p.1 := by
      unfold gridPoint
      omega
    omega
  exact ⟨(s_le_gridPoint s e M hse p.1).trans_lt hgp.1,
    hgp.2.trans_le (gridPoint_le_e s e M hse p.2)⟩

/-- Grid-based Look-Ahead Binary Segmentation recursion on `(s, e]` with proposal grid size `M`
and re-test grid size `R`. -/
noncomputable def labsGrid (B : ℕ → ℕ → Finset ℕ) (C : ℕ → ℕ → ℕ → ℝ)
    (s e : ℕ) (lam : ℝ) (M R : ℕ) : Finset ℕ :=
  if h : (gridCandidateSet B M s e).Nonempty ∧
      ∀ b ∈ gridCandidateSet B M s e, s < b ∧ b < e then
    let bHat := leftmostArgmax (gridCandidateSet B M s e) h.1 (gridContrast B C M s e)
    let W := gridContrast B C M s e bHat
    if W > lam then
      let L := labsGrid B C s bHat lam M R
      let Rset := labsGrid B C bHat e lam M R
      if L.Nonempty ∨ Rset.Nonempty then
        let s' := if hL : L.Nonempty then L.max' hL else s
        let e' := if hR : Rset.Nonempty then Rset.min' hR else e
        match gridSearch B C R s' e' with
        | some (bHat', W') =>
          if W' > lam then L ∪ {bHat'} ∪ Rset else L ∪ Rset
        | none => L ∪ Rset
      else L ∪ {bHat} ∪ Rset
    else ∅
  else ∅
termination_by e - s
decreasing_by
  all_goals
    have hb :=
      h.2 _ (leftmostArgmax_mem (gridCandidateSet B M s e) h.1 (gridContrast B C M s e))
    omega

/-- Unfolding equation for `labsGrid` when candidate sets lie strictly inside `(u, v)`. -/
theorem labsGrid_eq (B : ℕ → ℕ → Finset ℕ) (C : ℕ → ℕ → ℕ → ℝ)
    (hB : ∀ u v b, b ∈ B u v → u < b ∧ b < v) (s e : ℕ) (lam : ℝ) (M R : ℕ) :
    labsGrid B C s e lam M R =
      match gridSearch B C M s e with
      | none => ∅
      | some (bHat, W) =>
        if W > lam then
          let L := labsGrid B C s bHat lam M R
          let Rset := labsGrid B C bHat e lam M R
          if L.Nonempty ∨ Rset.Nonempty then
            let s' := if hL : L.Nonempty then L.max' hL else s
            let e' := if hR : Rset.Nonempty then Rset.min' hR else e
            match gridSearch B C R s' e' with
            | some (bHat', W') =>
              if W' > lam then L ∪ {bHat'} ∪ Rset else L ∪ Rset
            | none => L ∪ Rset
          else L ∪ {bHat} ∪ Rset
        else ∅ := by
  rw [labsGrid]
  unfold gridSearch
  by_cases hne : (gridCandidateSet B M s e).Nonempty
  · have h :
        (gridCandidateSet B M s e).Nonempty ∧
          ∀ b ∈ gridCandidateSet B M s e, s < b ∧ b < e :=
      ⟨hne, gridCandidateSet_subset_Ioo B hB M s e⟩
    rw [dite_eq_left h, dite_eq_left hne]
  · have h :
        ¬ ((gridCandidateSet B M s e).Nonempty ∧
          ∀ b ∈ gridCandidateSet B M s e, s < b ∧ b < e) :=
      fun h' ↦ hne h'.1
    rw [dite_eq_right h, dite_eq_right hne]

/-- Every change-point returned by `labsGrid` lies strictly between `s` and `e`. -/
theorem labsGrid_subset_Ioo (B : ℕ → ℕ → Finset ℕ) (C : ℕ → ℕ → ℕ → ℝ)
    (hB : ∀ u v b, b ∈ B u v → u < b ∧ b < v) (s e : ℕ) (lam : ℝ) (M R : ℕ) :
    ∀ x ∈ labsGrid B C s e lam M R, s < x ∧ x < e := by
  induction hn : e - s using Nat.strong_induction_on generalizing s e with
  | ind n ih =>
    rw [labsGrid_eq B C hB]
    unfold gridSearch
    by_cases hne : (gridCandidateSet B M s e).Nonempty
    · rw [dite_eq_left hne]
      dsimp only
      set bHat := leftmostArgmax (gridCandidateSet B M s e) hne (gridContrast B C M s e)
      have hb := gridCandidateSet_subset_Ioo B hB M s e bHat
        (leftmostArgmax_mem (gridCandidateSet B M s e) hne (gridContrast B C M s e))
      by_cases hgt : gridContrast B C M s e bHat > lam
      · rw [ite_eq_left hgt]
        have ihL := ih (bHat - s) (by omega) s bHat rfl
        have ihR := ih (e - bHat) (by omega) bHat e rfl
        set L := labsGrid B C s bHat lam M R
        set Rset := labsGrid B C bHat e lam M R
        by_cases hLR : L.Nonempty ∨ Rset.Nonempty
        · rw [ite_eq_left hLR]
          set s' := if hL : L.Nonempty then L.max' hL else s
          set e' := if hR : Rset.Nonempty then Rset.min' hR else e
          have hs' : s ≤ s' := by
            dsimp only [s']
            by_cases hL : L.Nonempty
            · rw [dite_eq_left hL]
              exact (ihL _ (Finset.max'_mem L hL)).1.le
            · rw [dite_eq_right hL]
          have he' : e' ≤ e := by
            dsimp only [e']
            by_cases hR : Rset.Nonempty
            · rw [dite_eq_left hR]
              exact (ihR _ (Finset.min'_mem Rset hR)).2.le
            · rw [dite_eq_right hR]
          by_cases hne' : (gridCandidateSet B R s' e').Nonempty
          · rw [dite_eq_left hne']
            dsimp only
            set bHat' := leftmostArgmax (gridCandidateSet B R s' e') hne' (gridContrast B C R s' e')
            by_cases hgt' : gridContrast B C R s' e' bHat' > lam
            · rw [ite_eq_left hgt']
              have hb' := gridCandidateSet_subset_Ioo B hB R s' e' bHat'
                (leftmostArgmax_mem (gridCandidateSet B R s' e') hne' (gridContrast B C R s' e'))
              intro x hx
              simp only [Finset.mem_union, Finset.mem_singleton] at hx
              rcases hx with (hx | rfl) | hx
              · exact ⟨(ihL x hx).1, (ihL x hx).2.trans hb.2⟩
              · exact ⟨hs'.trans_lt hb'.1, hb'.2.trans_le he'⟩
              · exact ⟨hb.1.trans (ihR x hx).1, (ihR x hx).2⟩
            · rw [ite_eq_right hgt']
              intro x hx
              rcases Finset.mem_union.mp hx with hx | hx
              · exact ⟨(ihL x hx).1, (ihL x hx).2.trans hb.2⟩
              · exact ⟨hb.1.trans (ihR x hx).1, (ihR x hx).2⟩
          · rw [dite_eq_right hne']
            intro x hx
            rcases Finset.mem_union.mp hx with hx | hx
            · exact ⟨(ihL x hx).1, (ihL x hx).2.trans hb.2⟩
            · exact ⟨hb.1.trans (ihR x hx).1, (ihR x hx).2⟩
        · rw [ite_eq_right hLR]
          intro x hx
          simp only [Finset.mem_union, Finset.mem_singleton] at hx
          rcases hx with (hx | rfl) | hx
          · exact ⟨(ihL x hx).1, (ihL x hx).2.trans hb.2⟩
          · exact hb
          · exact ⟨hb.1.trans (ihR x hx).1, (ihR x hx).2⟩
      · rw [ite_eq_right hgt]
        simp
    · rw [dite_eq_right hne]
      simp

private lemma gridPoint_two_zero (s e : ℕ) : gridPoint s e 2 0 = s :=
  gridPoint_zero s e 2 (by omega)

private lemma gridPoint_two_one (s e : ℕ) : gridPoint s e 2 1 = e := by
  unfold gridPoint
  simp

private lemma fin_two_lt_eq {i j : Fin 2} (hlt : i < j) : i = 0 ∧ j = 1 := by
  have hlt' : i.1 < j.1 := hlt
  have hi : i.1 < 2 := i.2
  have hj : j.1 < 2 := j.2
  exact ⟨Fin.ext (by omega), Fin.ext (by omega)⟩

private lemma gridCandidateSet_two (B : ℕ → ℕ → Finset ℕ)
    (hmono : ∀ u₁ u₂ v₂ v₁, u₁ ≤ u₂ → v₂ ≤ v₁ → B u₂ v₂ ⊆ B u₁ v₁)
    (hle : ∀ u v, (B u v).Nonempty → u ≤ v) (s e : ℕ) :
    gridCandidateSet B 2 s e = B s e := by
  by_cases hne : (B s e).Nonempty
  · exact gridCandidateSet_eq_self B 2 s e le_rfl (hle s e hne) hmono
  · have hBempty : B s e = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
    rw [hBempty]
    apply Finset.eq_empty_of_forall_notMem
    intro b hb
    obtain ⟨p, hp, hbp⟩ := Finset.mem_biUnion.mp hb
    rw [mem_admissibleGridPairs] at hp
    rcases p with ⟨i, j⟩
    obtain ⟨rfl, rfl⟩ := fin_two_lt_eq hp.1
    rw [gridPoint_two_zero, gridPoint_two_one] at hbp
    exact hne ⟨b, hbp⟩

private lemma gridContrast_two (B : ℕ → ℕ → Finset ℕ) (C : ℕ → ℕ → ℕ → ℝ)
    (hle : ∀ u v, (B u v).Nonempty → u ≤ v) (s e b : ℕ) (hb : b ∈ B s e) :
    gridContrast B C 2 s e b = C s e b := by
  have _hse : s ≤ e := hle s e ⟨b, hb⟩
  have hp01 : (0, 1) ∈ admissibleGridPairs B s e 2 := by
    rw [mem_admissibleGridPairs, gridPoint_two_zero, gridPoint_two_one]
    exact ⟨by decide, ⟨b, hb⟩⟩
  apply le_antisymm
  · have hmem : b ∈ gridCandidateSet B 2 s e :=
      Finset.mem_biUnion.mpr ⟨(0, 1), hp01, by
        rw [gridPoint_two_zero, gridPoint_two_one]
        exact hb⟩
    obtain ⟨p, hp, _, hpeq⟩ := exists_eq_gridContrast B C 2 s e b hmem
    rw [mem_admissibleGridPairs] at hp
    rcases p with ⟨i, j⟩
    obtain ⟨rfl, rfl⟩ := fin_two_lt_eq hp.1
    rw [hpeq, gridPoint_two_zero, gridPoint_two_one]
  · have hle_gc := le_gridContrast B C 2 s e b hp01 (by
      rw [gridPoint_two_zero, gridPoint_two_one]
      exact hb)
    rwa [gridPoint_two_zero, gridPoint_two_one] at hle_gc

private lemma gridSearch_two (B : ℕ → ℕ → Finset ℕ) (C : ℕ → ℕ → ℕ → ℝ)
    (hmono : ∀ u₁ u₂ v₂ v₁, u₁ ≤ u₂ → v₂ ≤ v₁ → B u₂ v₂ ⊆ B u₁ v₁)
    (hle : ∀ u v, (B u v).Nonempty → u ≤ v) (s e : ℕ) :
    gridSearch B C 2 s e =
      if hne : (B s e).Nonempty then
        let bHat := leftmostArgmax (B s e) hne (C s e)
        some (bHat, C s e bHat)
      else none := by
  unfold gridSearch
  have hset : gridCandidateSet B 2 s e = B s e := gridCandidateSet_two B hmono hle s e
  by_cases hne : (B s e).Nonempty
  · have hne' : (gridCandidateSet B 2 s e).Nonempty := hset.symm ▸ hne
    rw [dite_eq_left hne', dite_eq_left hne]
    dsimp only
    have hbHat :
        leftmostArgmax (gridCandidateSet B 2 s e) hne' (gridContrast B C 2 s e) =
          leftmostArgmax (B s e) hne (C s e) := by
      refine leftmostArgmax_congr hset hne' fun b hb ↦ ?_
      rw [hset] at hb
      exact gridContrast_two B C hle s e b hb
    rw [hbHat, gridContrast_two B C hle s e _ (leftmostArgmax_mem (B s e) hne (C s e))]
  · have hne' : ¬ (gridCandidateSet B 2 s e).Nonempty := fun h ↦ hne (hset ▸ h)
    rw [dite_eq_right hne', dite_eq_right hne]

/-- When `B` is monotone under interval shrinking and nonemptiness of `B u v` implies `u ≤ v`,
`labsGrid` with `M = R = 2` coincides with `labs`. -/
theorem labsGrid_two_two_eq_labs (B : ℕ → ℕ → Finset ℕ) (C : ℕ → ℕ → ℕ → ℝ)
    (hmono : ∀ u₁ u₂ v₂ v₁, u₁ ≤ u₂ → v₂ ≤ v₁ → B u₂ v₂ ⊆ B u₁ v₁)
    (hle : ∀ u v, (B u v).Nonempty → u ≤ v)
    (s e : ℕ) (lam : ℝ) :
    labsGrid B C s e lam 2 2 = labs B C s e lam := by
  induction hn : e - s using Nat.strong_induction_on generalizing s e with
  | ind n ih =>
    rw [labsGrid, labs]
    have hset : gridCandidateSet B 2 s e = B s e := gridCandidateSet_two B hmono hle s e
    by_cases h₂ : (B s e).Nonempty ∧ ∀ b ∈ B s e, s < b ∧ b < e
    · have h₁ :
          (gridCandidateSet B 2 s e).Nonempty ∧
            ∀ b ∈ gridCandidateSet B 2 s e, s < b ∧ b < e :=
        ⟨hset.symm ▸ h₂.1, fun b hb ↦ h₂.2 b (hset ▸ hb)⟩
      rw [dite_eq_left h₁, dite_eq_left h₂]
      have hbHat :
          leftmostArgmax (gridCandidateSet B 2 s e) h₁.1 (gridContrast B C 2 s e) =
            leftmostArgmax (B s e) h₂.1 (C s e) := by
        refine leftmostArgmax_congr hset h₁.1 fun b hb ↦ ?_
        rw [hset] at hb
        exact gridContrast_two B C hle s e b hb
      set bHat := leftmostArgmax (B s e) h₂.1 (C s e)
      have hb_mem : bHat ∈ B s e := leftmostArgmax_mem (B s e) h₂.1 (C s e)
      have hb_bounds := h₂.2 bHat hb_mem
      have hW : gridContrast B C 2 s e bHat = C s e bHat :=
        gridContrast_two B C hle s e bHat hb_mem
      dsimp only
      rw [hbHat, hW]
      by_cases hgt : C s e bHat > lam
      · rw [ite_eq_left hgt, ite_eq_left hgt]
        have ihL : labsGrid B C s bHat lam 2 2 = labs B C s bHat lam :=
          ih (bHat - s) (by omega) s bHat rfl
        have ihR : labsGrid B C bHat e lam 2 2 = labs B C bHat e lam :=
          ih (e - bHat) (by omega) bHat e rfl
        rw [ihL, ihR]
        set L := labs B C s bHat lam
        set R := labs B C bHat e lam
        by_cases hLR : L.Nonempty ∨ R.Nonempty
        · rw [ite_eq_left hLR, ite_eq_left hLR]
          set s' := if hL : L.Nonempty then L.max' hL else s
          set e' := if hR : R.Nonempty then R.min' hR else e
          rw [gridSearch_two B C hmono hle s' e']
          by_cases hne' : (B s' e').Nonempty
          · rw [dite_eq_left hne', dite_eq_left hne']
          · rw [dite_eq_right hne', dite_eq_right hne']
        · rw [ite_eq_right hLR, ite_eq_right hLR]
      · rw [ite_eq_right hgt, ite_eq_right hgt]
    · have h₁ :
          ¬ ((gridCandidateSet B 2 s e).Nonempty ∧
            ∀ b ∈ gridCandidateSet B 2 s e, s < b ∧ b < e) :=
        fun h ↦ h₂ ⟨hset ▸ h.1, fun b hb ↦ h.2 b (hset ▸ hb)⟩
      rw [dite_eq_right h₁, dite_eq_right h₂]

end Papers.arxiv_2608_21122

end
