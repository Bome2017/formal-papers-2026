module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Beck-Tiefenbach, Robin Kaiser,
   "Stochastic Sandpiles with Uniform Toppling Rule on the Line", arXiv:2603.16304,
   https://arxiv.org/abs/2603.16304. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_16304.Stabilization

import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-!
# Sub-Segment Stabilization Factorization and Translation Invariance

Formalizes the Abelian sub-segment decomposition and translation symmetry used throughout Sections 3
and 4 of Beck-Tiefenbach & Kaiser (`arXiv:2603.16304`):

1. **Sub-interval embedding**: embedding a sub-segment `[[a', b']] ⊆ [[a, b]]` into `[[a, b]]`,
   lifting legal toppling words, computing exact boundary injections into `a' - 1` and `b' + 1`,
   and relating `stabilizeConfig` and `stabilizeOdom` before and after stabilizing `[[a', b']]`.
2. **Distributional sub-segment factorization**: conditioning on the countable odometer of a
   sub-segment `[[a', b']]`, the post-subsegment shifted stack `shiftStack u₁ ω` is independent of
   the sub-segment stabilization outcome `(η', nL, nR)` and distributed as `stackMeasure a b`.
3. **Translation invariance**: shifting `C_n = [[1, b - a + 1]]` via `shiftSite a b` to `[[a, b]]`
   preserves `stackMeasure`, `stabilizeConfig`, `leftExits`, and `rightExits`.

## Main declarations

* `embedSite`, `restrictConfig`, `restrictStack`, `embedOdom`: sub-interval restrictions and
  embeddings for `[[a', b']] ⊆ [[a, b]]`.
* `runFrom_embedSite`, `stabilizeState_eq_of_subsegment`: pathwise Abelian sub-segment
  stabilization identity and odometer decomposition.
* `subsegmentOutcome`, `stackMeasure_subsegment_outcome_inter`: exact product measure factorization
  for a stable sub-segment outcome paired with a measurable post-subsegment stack event.
* `shiftStackToInterval`, `stabilizeState_comp_shiftSite`, `map_shiftStackToInterval`:
  translation invariance from `[[1, b - a + 1]]` to `[[a, b]]`.

## Source correspondence

* `paper.tex`:
  * Section 3: translation reduction from `[[a, b]]` to
    `C_n := {1, ..., n}` and sub-segment stabilization in Lemma 3.1 (`lemma:sgr-recurrence`) and
    Lemma 3.2 (`lemma:transition-to-full`).
  * Section 4: sub-segment stabilization on `{1, ..., n-1}`
    and `{x+1, ..., n}` in Lemma 4.1 (`lemma:hole-recurrence`) and Corollary 4.2
    (`cor:hole-transitions`).

## Formalization Notes

None.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Finset
open scoped BigOperators ENNReal

namespace Papers.arxiv_2603_16304

/-! ### 1. Sub-Interval Embedding and Pathwise Sub-Segment Stabilization -/

section SubsegmentEmbedding

/-- Canonical inclusion of a sub-interval `[[a', b']] ⊆ [[a, b]]`. -/
def embedSite {a' b' a b : ℤ} (ha : a ≤ a') (hb : b' ≤ b) (v : IntervalSite a' b') :
    IntervalSite a b :=
  ⟨v.1, Finset.mem_Icc.mpr ⟨le_trans ha (Finset.mem_Icc.mp v.2).1,
    le_trans (Finset.mem_Icc.mp v.2).2 hb⟩⟩

@[simp] theorem embedSite_coe {a' b' a b : ℤ} (ha : a ≤ a') (hb : b' ≤ b)
    (v : IntervalSite a' b') : (embedSite ha hb v : ℤ) = (v : ℤ) := rfl

theorem embedSite_injective {a' b' a b : ℤ} (ha : a ≤ a') (hb : b' ≤ b) :
    Function.Injective (embedSite ha hb) :=
  fun _ _ h ↦ Subtype.ext (congrArg (fun z : IntervalSite a b ↦ z.1) h)

/-- Restrict a configuration on `[[a, b]]` to a sub-interval `[[a', b']]`. -/
def restrictConfig {a' b' a b : ℤ} (ha : a ≤ a') (hb : b' ≤ b) (η : Config a b) : Config a' b' :=
  fun v ↦ η (embedSite ha hb v)

@[simp] theorem restrictConfig_apply {a' b' a b : ℤ} (ha : a ≤ a') (hb : b' ≤ b)
    (η : Config a b) (v : IntervalSite a' b') :
    restrictConfig ha hb η v = η (embedSite ha hb v) := rfl

/-- Restrict an instruction stack on `[[a, b]]` to a sub-interval `[[a', b']]`. -/
def restrictStack {a' b' a b : ℤ} (ha : a ≤ a') (hb : b' ≤ b) (ω : StackSpace a b) :
    StackSpace a' b' :=
  fun p ↦ ω (embedSite ha hb p.1, p.2)

@[simp] theorem restrictStack_apply {a' b' a b : ℤ} (ha : a ≤ a') (hb : b' ≤ b)
    (ω : StackSpace a b) (p : IntervalSite a' b' × ℕ) :
    restrictStack ha hb ω p = ω (embedSite ha hb p.1, p.2) := rfl

/-- Extend an odometer on `[[a', b']]` by `0` outside `[[a', b']]`. -/
noncomputable def embedOdom {a' b' a b : ℤ} (u' : Odom a' b') : Odom a b := by
  classical
  exact fun v ↦ if hv : a' ≤ v.1 ∧ v.1 ≤ b' then u' ⟨v.1, Finset.mem_Icc.mpr hv⟩ else 0

@[simp] theorem embedOdom_embedSite {a' b' a b : ℤ} (ha : a ≤ a') (hb : b' ≤ b)
    (u' : Odom a' b') (v : IntervalSite a' b') :
    embedOdom (a := a) (b := b) u' (embedSite ha hb v) = u' v := by
  have hv : a' ≤ (embedSite ha hb v).1 ∧ (embedSite ha hb v).1 ≤ b' := Finset.mem_Icc.mp v.2
  simp only [embedOdom, hv, and_self, ↓reduceDIte]
  rfl

theorem embedOdom_of_not_mem {a' b' a b : ℤ} (u' : Odom a' b') {v : IntervalSite a b}
    (hv : ¬ (a' ≤ v.1 ∧ v.1 ≤ b')) :
    embedOdom (a := a) (b := b) u' v = 0 := by
  simp only [embedOdom, hv, ↓reduceDIte]

/-- Expected configuration on `[[a, b]]` after running a word with sub-interval configuration `η'`
and odometer `u'` on `[[a', b']]` starting from `η₀`. -/
def subsegmentConfig {a' b' a b : ℤ} (ha : a ≤ a') (hb : b' ≤ b) (ha'b' : a' ≤ b')
    (ω : StackSpace a b) (η₀ : Config a b) (η' : Config a' b') (u' : Odom a' b') : Config a b :=
  fun v ↦
    if hv : a' ≤ v.1 ∧ v.1 ≤ b' then
      η' ⟨v.1, Finset.mem_Icc.mpr hv⟩
    else if v.1 = a' - 1 then
      η₀ v + leftExits ha'b' (restrictStack ha hb ω) u'
    else if v.1 = b' + 1 then
      η₀ v + rightExits ha'b' (restrictStack ha hb ω) u'
    else
      η₀ v

theorem subsegmentConfig_apply {a' b' a b : ℤ} (ha : a ≤ a') (hb : b' ≤ b) (ha'b' : a' ≤ b')
    (ω : StackSpace a b) (η₀ : Config a b) (η' : Config a' b') (u' : Odom a' b')
    (v : IntervalSite a b) :
    subsegmentConfig ha hb ha'b' ω η₀ η' u' v =
      if hv : a' ≤ v.1 ∧ v.1 ≤ b' then
        η' ⟨v.1, Finset.mem_Icc.mpr hv⟩
      else if v.1 = a' - 1 then
        η₀ v + leftExits ha'b' (restrictStack ha hb ω) u'
      else if v.1 = b' + 1 then
        η₀ v + rightExits ha'b' (restrictStack ha hb ω) u'
      else
        η₀ v := rfl

/-- Single toppling step along `embedSite ha hb v` preserves the `subsegmentConfig` invariant. -/
private theorem toppleOne_embedSite {a' b' a b : ℤ} (ha : a ≤ a') (hb : b' ≤ b) (ha'b' : a' ≤ b')
    (ω : StackSpace a b) (η₀ : Config a b) (η' : Config a' b') (u' : Odom a' b')
    (v : IntervalSite a' b') :
    toppleOne a b ω (subsegmentConfig ha hb ha'b' ω η₀ η' u', embedOdom u')
        (embedSite ha hb v) =
      (subsegmentConfig ha hb ha'b' ω η₀
          (toppleOne a' b' (restrictStack ha hb ω) (η', u') v).1
          (toppleOne a' b' (restrictStack ha hb ω) (η', u') v).2,
        embedOdom (toppleOne a' b' (restrictStack ha hb ω) (η', u') v).2) := by
  have hv_mem : a' ≤ v.1 ∧ v.1 ≤ b' := Finset.mem_Icc.mp v.2
  have hdir : ω (embedSite ha hb v, embedOdom (a := a) (b := b) u' (embedSite ha hb v)) =
      (restrictStack ha hb ω) (v, u' v) := by
    rw [embedOdom_embedSite]; rfl
  ext x
  · simp only [toppleOne_fst, Pi.add_apply, subsegmentConfig, toppleOne_snd, hdir]
    by_cases hx : a' ≤ x.1 ∧ x.1 ≤ b'
    · set x' : IntervalSite a' b' := ⟨x.1, Finset.mem_Icc.mpr hx⟩
      simp only [hx, and_self, ↓reduceDIte]
      have hvec : ((restrictStack ha hb ω (v, u' v)).vec a b (embedSite ha hb v)) x =
          ((restrictStack ha hb ω (v, u' v)).vec a' b' v) x' := by
        cases h : restrictStack ha hb ω (v, u' v) <;>
          simp only [TopplingDir.vec_left, TopplingDir.vec_right, TopplingDir.vec_both,
            Pi.sub_apply, Pi.add_apply, Pi.smul_apply, deltaConfig_apply, embedSite_coe, x']
      rw [hvec]
    · simp only [hx, ↓reduceDIte]
      by_cases hxl : x.1 = a' - 1
      · simp only [hxl, ↓reduceIte]
        by_cases hvl : v = leftSite ha'b'
        · subst hvl
          have hex_l : leftExits ha'b' (restrictStack ha hb ω)
              (u' + Pi.single (leftSite ha'b') 1) =
              leftExits ha'b' (restrictStack ha hb ω) u' +
                if (restrictStack ha hb ω (leftSite ha'b', u' (leftSite ha'b'))).deltaL = 1
                then 1 else 0 := by
            rw [leftExits_def, leftExits_def]
            simp only [Pi.add_apply, Pi.single_eq_same, Finset.sum_range_succ]
            cases h : restrictStack ha hb ω (leftSite ha'b', u' (leftSite ha'b')) <;>
              simp only [TopplingDir.deltaL_left, TopplingDir.deltaL_right,
                TopplingDir.deltaL_both, ↓reduceIte, zero_ne_one]
          have hvec : ((restrictStack ha hb ω (leftSite ha'b', u' (leftSite ha'b'))).vec
              a b (embedSite ha hb (leftSite ha'b'))) x =
              if (restrictStack ha hb ω (leftSite ha'b', u' (leftSite ha'b'))).deltaL = 1
              then 1 else 0 := by
            cases h : restrictStack ha hb ω (leftSite ha'b', u' (leftSite ha'b')) <;>
              simp only [TopplingDir.vec_left, TopplingDir.vec_right, TopplingDir.vec_both,
                TopplingDir.deltaL_left, TopplingDir.deltaL_right, TopplingDir.deltaL_both,
                Pi.sub_apply, Pi.add_apply, two_nsmul, deltaConfig_apply,
                embedSite_coe, leftSite_val, hxl, ↓reduceIte, zero_ne_one] <;>
              split_ifs <;> omega
          rw [hvec, hex_l]; push_cast; split_ifs <;> ring
        · have hex_l : leftExits ha'b' (restrictStack ha hb ω) (u' + Pi.single v 1) =
              leftExits ha'b' (restrictStack ha hb ω) u' := by
            rw [leftExits_def, leftExits_def]
            simp only [Pi.add_apply, Pi.single_eq_of_ne (Ne.symm hvl), add_zero]
          have hv_gt : a' < v.1 := by
            have : v.1 ≠ a' := fun h ↦ hvl (Subtype.ext h)
            omega
          have hvec : ((restrictStack ha hb ω (v, u' v)).vec a b (embedSite ha hb v)) x = 0 := by
            cases h : restrictStack ha hb ω (v, u' v) <;>
              simp only [TopplingDir.vec_left, TopplingDir.vec_right, TopplingDir.vec_both,
                Pi.sub_apply, Pi.add_apply, two_nsmul, deltaConfig_apply,
                embedSite_coe, hxl] <;>
              split_ifs <;> omega
          rw [hvec, hex_l]; ring
      · by_cases hxr : x.1 = b' + 1
        · have hne_l : b' + 1 ≠ a' - 1 := by omega
          simp only [hxr, hne_l, ↓reduceIte]
          by_cases hvr : v = rightSite ha'b'
          · subst hvr
            have hex_r : rightExits ha'b' (restrictStack ha hb ω)
                (u' + Pi.single (rightSite ha'b') 1) =
                rightExits ha'b' (restrictStack ha hb ω) u' +
                  if (restrictStack ha hb ω (rightSite ha'b', u' (rightSite ha'b'))).deltaR = 1
                  then 1 else 0 := by
              rw [rightExits_def, rightExits_def]
              simp only [Pi.add_apply, Pi.single_eq_same, Finset.sum_range_succ]
              cases h : restrictStack ha hb ω (rightSite ha'b', u' (rightSite ha'b')) <;>
                simp only [TopplingDir.deltaR_left, TopplingDir.deltaR_right,
                  TopplingDir.deltaR_both, ↓reduceIte, zero_ne_one]
            have hvec : ((restrictStack ha hb ω (rightSite ha'b', u' (rightSite ha'b'))).vec
                a b (embedSite ha hb (rightSite ha'b'))) x =
                if (restrictStack ha hb ω (rightSite ha'b', u' (rightSite ha'b'))).deltaR = 1
                then 1 else 0 := by
              cases h : restrictStack ha hb ω (rightSite ha'b', u' (rightSite ha'b')) <;>
                simp only [TopplingDir.vec_left, TopplingDir.vec_right, TopplingDir.vec_both,
                  TopplingDir.deltaR_left, TopplingDir.deltaR_right, TopplingDir.deltaR_both,
                  Pi.sub_apply, Pi.add_apply, two_nsmul, deltaConfig_apply,
                  embedSite_coe, rightSite_val, hxr, ↓reduceIte, zero_ne_one] <;>
                split_ifs <;> omega
            rw [hvec, hex_r]; push_cast; split_ifs <;> ring
          · have hex_r : rightExits ha'b' (restrictStack ha hb ω) (u' + Pi.single v 1) =
                rightExits ha'b' (restrictStack ha hb ω) u' := by
              rw [rightExits_def, rightExits_def]
              simp only [Pi.add_apply, Pi.single_eq_of_ne (Ne.symm hvr), add_zero]
            have hv_lt : v.1 < b' := by
              have : v.1 ≠ b' := fun h ↦ hvr (Subtype.ext h)
              omega
            have hvec : ((restrictStack ha hb ω (v, u' v)).vec a b (embedSite ha hb v)) x = 0 := by
              cases h : restrictStack ha hb ω (v, u' v) <;>
                simp only [TopplingDir.vec_left, TopplingDir.vec_right, TopplingDir.vec_both,
                  Pi.sub_apply, Pi.add_apply, two_nsmul, deltaConfig_apply,
                  embedSite_coe, hxr] <;>
                split_ifs <;> omega
            rw [hvec, hex_r]; ring
        · simp only [hxl, hxr, ↓reduceIte]
          have hvec : ((restrictStack ha hb ω (v, u' v)).vec a b (embedSite ha hb v)) x = 0 := by
            cases h : restrictStack ha hb ω (v, u' v) <;>
              simp only [TopplingDir.vec_left, TopplingDir.vec_right, TopplingDir.vec_both,
                Pi.sub_apply, Pi.add_apply, two_nsmul, deltaConfig_apply,
                embedSite_coe] <;>
              split_ifs <;> omega
          rw [hvec, add_zero]
  · simp only [toppleOne_snd, embedOdom, Pi.add_apply]
    by_cases hx : a' ≤ x.1 ∧ x.1 ≤ b'
    · simp only [hx, and_self, ↓reduceDIte]
      by_cases hxv : x = embedSite ha hb v
      · subst hxv
        simp
      · have hsub : (⟨x.1, Finset.mem_Icc.mpr hx⟩ : IntervalSite a' b') ≠ v := fun h ↦
          hxv (Subtype.ext (congrArg (fun z : IntervalSite a' b' ↦ z.1) h))
        simp [Pi.single_eq_of_ne hxv, Pi.single_eq_of_ne hsub]
    · have hne : x ≠ embedSite ha hb v := fun h ↦ hx (h ▸ hv_mem)
      simp [hx, Pi.single_eq_of_ne hne]

/-- Running an embedded word `α'.map (embedSite ha hb)` from `(η₀, 0)` on `[[a, b]]` computes
`(subsegmentConfig ..., embedOdom ...)` and preserves legality. -/
theorem runFrom_embedSite {a' b' a b : ℤ} (ha : a ≤ a') (hb : b' ≤ b) (ha'b' : a' ≤ b')
    (ω : StackSpace a b) (η₀ : Config a b) (α' : List (IntervalSite a' b')) :
    runFrom a b ω (η₀, 0) (α'.map (embedSite ha hb)) =
      (subsegmentConfig ha hb ha'b' ω η₀
          (runFrom a' b' (restrictStack ha hb ω) (restrictConfig ha hb η₀, 0) α').1
          (runFrom a' b' (restrictStack ha hb ω) (restrictConfig ha hb η₀, 0) α').2,
        embedOdom
          (runFrom a' b' (restrictStack ha hb ω) (restrictConfig ha hb η₀, 0) α').2) ∧
    (IsLegalFrom a' b' (restrictStack ha hb ω) (restrictConfig ha hb η₀, 0) α' →
      IsLegalFrom a b ω (η₀, 0) (α'.map (embedSite ha hb))) := by
  induction α' using List.reverseRecOn with
  | nil =>
    refine ⟨?_, fun _ ↦ trivial⟩
    ext x
    · simp only [List.map_nil, runFrom_nil, subsegmentConfig, leftExits_zero, rightExits_zero,
        Nat.cast_zero, add_zero]
      split_ifs <;> rfl
    · simp [runFrom_nil, embedOdom]
  | append_singleton α' v ih =>
    obtain ⟨hrun, hleg⟩ := ih
    have hstep_l : runFrom a b ω (η₀, 0) ((α' ++ [v]).map (embedSite ha hb)) =
        toppleOne a b ω (runFrom a b ω (η₀, 0) (α'.map (embedSite ha hb)))
          (embedSite ha hb v) := by
      rw [List.map_append, List.map_singleton, runFrom_append]; rfl
    have hstep_r : runFrom a' b' (restrictStack ha hb ω) (restrictConfig ha hb η₀, 0)
        (α' ++ [v]) =
        toppleOne a' b' (restrictStack ha hb ω)
          (runFrom a' b' (restrictStack ha hb ω) (restrictConfig ha hb η₀, 0) α') v := by
      rw [runFrom_append]; rfl
    rw [hstep_l, hstep_r, hrun, toppleOne_embedSite]
    refine ⟨rfl, fun h ↦ ?_⟩
    rw [List.map_append, List.map_singleton, isLegalFrom_append]
    rw [isLegalFrom_append] at h
    refine ⟨hleg h.1, ?_⟩
    rw [isLegalFrom_cons, isLegalFrom_nil] at h ⊢
    refine ⟨?_, trivial⟩
    rw [hrun, isUnstableAt_def]
    dsimp only
    rw [subsegmentConfig_apply]
    have hv : a' ≤ v.1 ∧ v.1 ≤ b' := Finset.mem_Icc.mp v.2
    simp only [embedSite_coe, hv, and_self, ↓reduceDIte]
    exact h.2.1

private theorem runFrom_shiftStack_eq {a b : ℤ} (ω : StackSpace a b) (η : Config a b)
    (u₀ : Odom a b) (α : List (IntervalSite a b)) :
    runFrom a b ω (η, u₀) α =
      ((runFrom a b (shiftStack u₀ ω) (η, 0) α).1,
        u₀ + (runFrom a b (shiftStack u₀ ω) (η, 0) α).2) := by
  induction α using List.reverseRecOn with
  | nil => simp [runFrom_nil]
  | append_singleton α v ih =>
    have hl : runFrom a b ω (η, u₀) (α ++ [v]) =
        toppleOne a b ω (runFrom a b ω (η, u₀) α) v := by
      rw [runFrom_append]; rfl
    have hr : runFrom a b (shiftStack u₀ ω) (η, 0) (α ++ [v]) =
        toppleOne a b (shiftStack u₀ ω) (runFrom a b (shiftStack u₀ ω) (η, 0) α) v := by
      rw [runFrom_append]; rfl
    rw [hl, hr, ih]
    ext x
    · simp [toppleOne_fst, shiftStack_apply, Pi.add_apply]
    · simp [toppleOne_snd, Pi.add_apply]; abel

private theorem isLegalFrom_shiftStack_iff {a b : ℤ} (ω : StackSpace a b) (η : Config a b)
    (u₀ : Odom a b) (α : List (IntervalSite a b)) :
    IsLegalFrom a b ω (η, u₀) α ↔ IsLegalFrom a b (shiftStack u₀ ω) (η, 0) α := by
  induction α using List.reverseRecOn with
  | nil => simp [isLegalFrom_nil]
  | append_singleton α v ih =>
    rw [isLegalFrom_append, isLegalFrom_append, ih, runFrom_shiftStack_eq]
    simp [isLegalFrom_cons, isLegalFrom_nil]

/-- Pathwise Abelian sub-segment factorization: if `[[a', b']]` stabilizes on `restrictStack ω`
to `(η', u')` and the resulting configuration `subsegmentConfig ... η' u'` stabilizes on `shiftStack
(embedOdom u') ω`, then `stabilizeConfig a b η₀ ω` equals the second-stage stabilized
configuration, and the total odometer decomposes additively. -/
theorem stabilizeState_eq_of_subsegment {a' b' a b : ℤ} (ha : a ≤ a') (hb : b' ≤ b)
    (ha'b' : a' ≤ b') (ω : StackSpace a b) (η₀ : Config a b)
    (hsub : IsStable (stabilizeState a' b' (restrictConfig ha hb η₀) (restrictStack ha hb ω)).1)
    (hrem : IsStable (stabilizeState a b
      (subsegmentConfig ha hb ha'b' ω η₀
        (stabilizeConfig a' b' (restrictConfig ha hb η₀) (restrictStack ha hb ω))
        (stabilizeOdom a' b' (restrictConfig ha hb η₀) (restrictStack ha hb ω)))
      (shiftStack (embedOdom (a := a) (b := b)
        (stabilizeOdom a' b' (restrictConfig ha hb η₀) (restrictStack ha hb ω))) ω)).1) :
    let st' := stabilizeState a' b' (restrictConfig ha hb η₀) (restrictStack ha hb ω)
    let u₁ := embedOdom (a := a) (b := b) st'.2
    let η₁ := subsegmentConfig ha hb ha'b' ω η₀ st'.1 st'.2
    stabilizeConfig a b η₀ ω = stabilizeConfig a b η₁ (shiftStack u₁ ω) ∧
    stabilizeOdom a b η₀ ω = u₁ + stabilizeOdom a b η₁ (shiftStack u₁ ω) := by
  dsimp only
  set st' := stabilizeState a' b' (restrictConfig ha hb η₀) (restrictStack ha hb ω)
  set u₁ := embedOdom (a := a) (b := b) st'.2
  set η₁ := subsegmentConfig ha hb ha'b' ω η₀ st'.1 st'.2
  have hrem' : IsStable (stabilizeState a b η₁ (shiftStack u₁ ω)).1 := hrem
  obtain ⟨N₁, _, hst'_def⟩ := exists_detRun_eq_stabilizeState_of_isStable hsub
  obtain ⟨α', hlegα', heqα'⟩ :=
    exists_isLegalFrom_detRun a' b' (restrictStack ha hb ω) (restrictConfig ha hb η₀) N₁
  have hα'_eq : runFrom a' b' (restrictStack ha hb ω) (restrictConfig ha hb η₀, 0) α' = st' :=
    heqα'.symm.trans hst'_def
  obtain ⟨hrun_emb, hleg_emb⟩ := runFrom_embedSite ha hb ha'b' ω η₀ α'
  have hemb_eq : runFrom a b ω (η₀, 0) (α'.map (embedSite ha hb)) = (η₁, u₁) := by
    rw [hrun_emb, hα'_eq]
  obtain ⟨N₂, _, hst2_def⟩ := exists_detRun_eq_stabilizeState_of_isStable hrem'
  obtain ⟨β, hlegβ, heqβ⟩ := exists_isLegalFrom_detRun a b (shiftStack u₁ ω) η₁ N₂
  have hβ_eq : runFrom a b (shiftStack u₁ ω) (η₁, 0) β = stabilizeState a b η₁ (shiftStack u₁ ω) :=
    heqβ.symm.trans hst2_def
  have hword_run : runFrom a b ω (η₀, 0) (α'.map (embedSite ha hb) ++ β) =
      ((stabilizeState a b η₁ (shiftStack u₁ ω)).1,
        u₁ + (stabilizeState a b η₁ (shiftStack u₁ ω)).2) := by
    rw [runFrom_append, hemb_eq, runFrom_shiftStack_eq, hβ_eq]
  have hword_leg : IsLegalFrom a b ω (η₀, 0) (α'.map (embedSite ha hb) ++ β) := by
    rw [isLegalFrom_append, hemb_eq, isLegalFrom_shiftStack_iff ω η₁ u₁ β]
    exact ⟨hleg_emb hlegα', hlegβ⟩
  have hword_stab : IsStabilizingFrom a b ω (η₀, 0) (α'.map (embedSite ha hb) ++ β) := by
    refine ⟨hword_leg, ?_⟩
    rw [hword_run]
    exact hrem'
  have htot := stabilizeState_eq_runFrom_of_isStabilizingFrom hword_stab
  rw [hword_run] at htot
  exact ⟨(congrArg Prod.fst htot : (stabilizeState a b η₀ ω).1 = _),
    (congrArg Prod.snd htot : (stabilizeState a b η₀ ω).2 = _)⟩

end SubsegmentEmbedding

/-! ### 2. Distributional Sub-Segment Factorization -/

section SubsegmentIndependence

private theorem map_infinitePi_precomp_inj {ι' ι : Type*} {f : ι' → ι} (hf : Function.Injective f) :
    (Measure.infinitePi (fun _ : ι ↦ topplingDirMeasure)).map (fun ω j ↦ ω (f j)) =
      Measure.infinitePi (fun _ : ι' ↦ topplingDirMeasure) := by
  classical
  refine Measure.eq_infinitePi _ fun s t ht ↦ ?_
  have hmeas : Measurable (fun ω : ι → TopplingDir ↦ fun j : ι' ↦ ω (f j)) :=
    Measurable.of_eval fun j ↦ measurable_pi_apply (f j)
  rw [Measure.map_apply hmeas (MeasurableSet.pi s.countable_toSet fun j _ ↦ ht j)]
  have hpre : ((fun ω : ι → TopplingDir ↦ fun j : ι' ↦ ω (f j)) ⁻¹' (s : Set ι').pi t) =
      ((s.image f : Finset ι) : Set ι).pi
        (fun i ↦ if hi : ∃ j ∈ s, f j = i then t hi.choose else Set.univ) := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_pi, Finset.mem_coe, Finset.mem_image]
    constructor
    · rintro h i ⟨j, hj, rfl⟩
      have hex : ∃ j' ∈ s, f j' = f j := ⟨j, hj, rfl⟩
      simp only [hex, ↓reduceDIte]
      have heq : hex.choose = j := hf hex.choose_spec.2
      rw [heq]; exact h j hj
    · intro h j hj
      have hex : ∃ j' ∈ s, f j' = f j := ⟨j, hj, rfl⟩
      have h1 := h (f j) ⟨j, hj, rfl⟩
      simp only [hex, ↓reduceDIte] at h1
      have heq : hex.choose = j := hf hex.choose_spec.2
      rwa [heq] at h1
  rw [hpre, Measure.infinitePi_pi _ (fun i _ ↦ ?_), Finset.prod_image (fun _ _ _ _ h ↦ hf h)]
  · refine Finset.prod_congr rfl fun j hj ↦ ?_
    have hex : ∃ j' ∈ s, f j' = f j := ⟨j, hj, rfl⟩
    have heq : hex.choose = j := hf hex.choose_spec.2
    simp [hex, heq]
  · split_ifs with hex
    · exact ht hex.choose
    · exact MeasurableSet.univ

/-- `restrictStack ha hb` is measurable. -/
theorem measurable_restrictStack {a' b' a b : ℤ} (ha : a ≤ a') (hb : b' ≤ b) :
    Measurable (restrictStack (a := a) (b := b) ha hb) :=
  Measurable.of_eval fun p ↦ measurable_pi_apply (embedSite ha hb p.1, p.2)

/-- `restrictStack ha hb` pushes `stackMeasure a b` forward to `stackMeasure a' b'`. -/
theorem map_restrictStack {a' b' a b : ℤ} (ha : a ≤ a') (hb : b' ≤ b) :
    (stackMeasure a b).map (restrictStack ha hb) = stackMeasure a' b' :=
  map_infinitePi_precomp_inj
    (fun _ _ h ↦ Prod.ext (embedSite_injective ha hb (Prod.mk.inj h).1) (Prod.mk.inj h).2)

/-- General block independence factorization: any measurable event `E` on `StackSpace a b`
determined by `{p | p.2 < u₁ p.1}` is independent of `shiftStack u₁` under `stackMeasure a b`. -/
private theorem measure_domRestrict_preimage_inter_shiftStack {a b : ℤ} (u₁ : Odom a b)
    {E : Set (StackSpace a b)} (hE_meas : MeasurableSet E)
    (hE_inv : ∀ {ω₁ ω₂ : StackSpace a b},
      ({p : IntervalSite a b × ℕ | p.2 < u₁ p.1} : Set _).domRestrict ω₁ =
        ({p : IntervalSite a b × ℕ | p.2 < u₁ p.1} : Set _).domRestrict ω₂ →
      ω₁ ∈ E → ω₂ ∈ E)
    {F : Set (StackSpace a b)} (hF : MeasurableSet F) :
    stackMeasure a b (E ∩ (shiftStack u₁) ⁻¹' F) = stackMeasure a b E * stackMeasure a b F := by
  set S : Set (IntervalSite a b × ℕ) := {p | p.2 < u₁ p.1}
  let liftDom : (S → TopplingDir) → StackSpace a b :=
    fun y p ↦ if hp : p ∈ S then y ⟨p, hp⟩ else .right
  have hlift_meas : Measurable liftDom := by
    refine Measurable.of_eval fun p ↦ ?_
    dsimp [liftDom]
    split_ifs with hp
    · exact measurable_pi_apply (⟨p, hp⟩ : S)
    · exact measurable_const
  have hE_eq : E = (S.domRestrict) ⁻¹' (liftDom ⁻¹' E) := by
    ext ω
    simp only [Set.mem_preimage]
    constructor
    · intro h
      refine hE_inv ?_ h
      funext x
      have hx : x.1 ∈ S := x.2
      simp [Set.domRestrict, liftDom, hx]
    · intro h
      refine hE_inv ?_ h
      funext x
      have hx : x.1 ∈ S := x.2
      simp [Set.domRestrict, liftDom, hx]
  have hindep : IndepFun (S.domRestrict) (shiftStack u₁) (stackMeasure a b) :=
    indepFun_domRestrict_shiftStack a b u₁
  have hprod := hindep.measure_inter_preimage_eq_mul
    (liftDom ⁻¹' E) F (hlift_meas hE_meas) hF
  rw [← hE_eq] at hprod
  have hshift_meas : stackMeasure a b ((shiftStack u₁) ⁻¹' F) = stackMeasure a b F := by
    rw [← Measure.map_apply (measurable_shiftStack u₁) hF, map_shiftStack]
  rw [hprod, hshift_meas]

/-- On `{ω' | stabilizeState a' b' η₀' ω' = (η', u')}`, `stabilizeState` is determined by
coordinates `{p | p.2 < u' p.1}`. -/
private theorem stabilizeState_eq_of_domRestrict_eq {a' b' : ℤ} (η₀' η' : Config a' b')
    (u' : Odom a' b') {ω₁ ω₂ : StackSpace a' b'}
    (h1 : stabilizeState a' b' η₀' ω₁ = (η', u'))
    (hstab' : IsStable η')
    (hdom : ({p : IntervalSite a' b' × ℕ | p.2 < u' p.1} : Set _).domRestrict ω₁ =
      ({p : IntervalSite a' b' × ℕ | p.2 < u' p.1} : Set _).domRestrict ω₂) :
    stabilizeState a' b' η₀' ω₂ = (η', u') := by
  classical
  have hstab1 : IsStable (stabilizeState a' b' η₀' ω₁).1 := by rw [h1]; exact hstab'
  obtain ⟨N, _, hdet1'⟩ := exists_detRun_eq_stabilizeState_of_isStable hstab1
  have hdet1 : detRun a' b' ω₁ η₀' N = (η', u') := hdet1'.trans h1
  have hmono : ∀ r ≤ N, ∀ v, (detRun a' b' ω₁ η₀' r).2 v ≤ u' v := by
    intro r hrN v
    have hle : ∀ m n, m ≤ n → (detRun a' b' ω₁ η₀' m).2 v ≤ (detRun a' b' ω₁ η₀' n).2 v := by
      intro m n hmn
      induction n, hmn using Nat.le_induction with
      | base => exact le_rfl
      | succ n _ ih =>
        rw [detRun_succ, detStep_def]
        split_ifs
        · simp only [toppleOne_snd, Pi.add_apply]; exact ih.trans (Nat.le_add_right _ _)
        · exact ih
    have := hle r N hrN
    rwa [hdet1] at this
  have hdet2 : ∀ r ≤ N, detRun a' b' ω₂ η₀' r = detRun a' b' ω₁ η₀' r := by
    intro r hrN
    induction r with
    | zero => rfl
    | succ r ih =>
      have heq_r := ih (Nat.le_of_succ_le hrN)
      rw [detRun_succ, detRun_succ, heq_r, detStep_def, detStep_def]
      split_ifs with hU
      · set v := (unstableSites (detRun a' b' ω₁ η₀' r).1).min' hU
        have hlt : (detRun a' b' ω₁ η₀' r).2 v < u' v := by
          have hsucc := hmono (r + 1) hrN v
          rw [detRun_succ, detStep_def] at hsucc
          simp only [hU, ↓reduceDIte, toppleOne_snd, Pi.add_apply] at hsucc
          dsimp [v] at hsucc
          simp only [Pi.single_eq_same] at hsucc
          exact Nat.lt_of_succ_le hsucc
        have hω : ω₂ (v, (detRun a' b' ω₁ η₀' r).2 v) =
            ω₁ (v, (detRun a' b' ω₁ η₀' r).2 v) :=
          (congrFun hdom ⟨(v, (detRun a' b' ω₁ η₀' r).2 v), hlt⟩).symm
        simp [toppleOne_def, hω]
      · rfl
  have hdet2N : detRun a' b' ω₂ η₀' N = (η', u') := (hdet2 N le_rfl).trans hdet1
  exact (stabilizeState_eq_detRun_of_isStable (hdet2N ▸ hstab')).trans hdet2N

/-- Combined `(stabilized config, leftExits, rightExits)` outcome of stabilizing `η₀'` on
`[[a', b']]`. -/
noncomputable def subsegmentOutcome {a' b' : ℤ} (ha'b' : a' ≤ b') (η₀' : Config a' b')
    (ω' : StackSpace a' b') : Config a' b' × ℕ × ℕ :=
  let st' := stabilizeState a' b' η₀' ω'
  (st'.1, leftExits ha'b' ω' st'.2, rightExits ha'b' ω' st'.2)

theorem subsegmentOutcome_def {a' b' : ℤ} (ha'b' : a' ≤ b') (η₀' : Config a' b')
    (ω' : StackSpace a' b') :
    subsegmentOutcome ha'b' η₀' ω' =
      (stabilizeConfig a' b' η₀' ω',
        leftExits ha'b' ω' (stabilizeOdom a' b' η₀' ω'),
        rightExits ha'b' ω' (stabilizeOdom a' b' η₀' ω')) := rfl

private theorem measurable_leftExits_fixed {a' b' : ℤ} (ha'b' : a' ≤ b') (u' : Odom a' b') :
    Measurable (fun ω' : StackSpace a' b' ↦ leftExits ha'b' ω' u') := by
  simp_rw [leftExits_def]
  refine Finset.measurable_sum _ fun i _ ↦ ?_
  exact (measurable_of_countable (fun d : TopplingDir ↦ (d.deltaL : ℕ))).comp
    (measurable_pi_apply (leftSite ha'b', i))

private theorem measurable_rightExits_fixed {a' b' : ℤ} (ha'b' : a' ≤ b') (u' : Odom a' b') :
    Measurable (fun ω' : StackSpace a' b' ↦ rightExits ha'b' ω' u') := by
  simp_rw [rightExits_def]
  refine Finset.measurable_sum _ fun i _ ↦ ?_
  exact (measurable_of_countable (fun d : TopplingDir ↦ (d.deltaR : ℕ))).comp
    (measurable_pi_apply (rightSite ha'b', i))

private theorem stackMeasure_subsegment_piece_exits_inter {a' b' a b : ℤ} (ha : a ≤ a')
    (hb : b' ≤ b) (ha'b' : a' ≤ b') (η₀' η' : Config a' b') (hstab' : IsStable η')
    (u' : Odom a' b') (nL nR : ℕ) {F : Set (StackSpace a b)} (hF : MeasurableSet F) :
    let A : Set (StackSpace a' b') :=
      {ω' | stabilizeState a' b' η₀' ω' = (η', u') ∧
        leftExits ha'b' ω' u' = nL ∧ rightExits ha'b' ω' u' = nR}
    stackMeasure a b
      ((restrictStack ha hb ⁻¹' A) ∩ (shiftStack (embedOdom (a := a) (b := b) u')) ⁻¹' F) =
      stackMeasure a' b' A * stackMeasure a b F := by
  dsimp only
  set u₁ := embedOdom (a := a) (b := b) u'
  set A : Set (StackSpace a' b') :=
    {ω' | stabilizeState a' b' η₀' ω' = (η', u') ∧
      leftExits ha'b' ω' u' = nL ∧ rightExits ha'b' ω' u' = nR}
  have hA_meas : MeasurableSet A :=
    ((measurable_stabilizeState a' b' η₀') (MeasurableSet.singleton (η', u'))).inter
      (((measurable_leftExits_fixed ha'b' u') (MeasurableSet.singleton nL)).inter
        ((measurable_rightExits_fixed ha'b' u') (MeasurableSet.singleton nR)))
  have hprod := measure_domRestrict_preimage_inter_shiftStack u₁
    ((measurable_restrictStack ha hb) hA_meas)
    (fun {ω₁ ω₂} hdom h1 ↦ by
      simp only [Set.mem_preimage, A, Set.mem_ofPred_eq] at h1 ⊢
      have hsub_dom :
          ({p : IntervalSite a' b' × ℕ | p.2 < u' p.1} : Set _).domRestrict
            (restrictStack ha hb ω₁) =
          ({p : IntervalSite a' b' × ℕ | p.2 < u' p.1} : Set _).domRestrict
            (restrictStack ha hb ω₂) := by
        funext x
        rcases x with ⟨⟨v, i⟩, hi⟩
        have hi1 : i < u₁ (embedSite ha hb v) := by
          dsimp [u₁]; rw [embedOdom_embedSite]; exact hi
        exact congrFun hdom ⟨(embedSite ha hb v, i), hi1⟩
      have hL : leftExits ha'b' (restrictStack ha hb ω₁) u' =
          leftExits ha'b' (restrictStack ha hb ω₂) u' := by
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        have hi1 : i < u₁ (embedSite ha hb (leftSite ha'b')) := by
          dsimp [u₁]; rw [embedOdom_embedSite]; exact Finset.mem_range.mp hi
        have hω := congrFun hdom ⟨(embedSite ha hb (leftSite ha'b'), i), hi1⟩
        dsimp [Set.domRestrict, restrictStack] at hω ⊢
        rw [hω]
      have hR : rightExits ha'b' (restrictStack ha hb ω₁) u' =
          rightExits ha'b' (restrictStack ha hb ω₂) u' := by
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        have hi1 : i < u₁ (embedSite ha hb (rightSite ha'b')) := by
          dsimp [u₁]; rw [embedOdom_embedSite]; exact Finset.mem_range.mp hi
        have hω := congrFun hdom ⟨(embedSite ha hb (rightSite ha'b'), i), hi1⟩
        dsimp [Set.domRestrict, restrictStack] at hω ⊢
        rw [hω]
      exact ⟨stabilizeState_eq_of_domRestrict_eq η₀' η' u' h1.1 hstab' hsub_dom,
        hL.symm.trans h1.2.1, hR.symm.trans h1.2.2⟩)
    hF
  have hsub_meas : stackMeasure a b (restrictStack ha hb ⁻¹' A) = stackMeasure a' b' A := by
    rw [← Measure.map_apply (measurable_restrictStack ha hb) hA_meas, map_restrictStack]
  rw [hprod, hsub_meas]

/-- **Distributional Sub-Segment Factorization**: for any stable sub-segment outcome
`(η', nL, nR)` on `[[a', b']]` and any measurable second-stage stack event `F` on `[[a, b]]`,
the joint probability of observing `(η', nL, nR)` on `[[a', b']]` and `shiftStack u₁ ω ∈ F` factors
as the product of the sub-segment probability and `stackMeasure a b F`. -/
theorem stackMeasure_subsegment_outcome_inter {a' b' a b : ℤ} (ha : a ≤ a') (hb : b' ≤ b)
    (ha'b' : a' ≤ b') (η₀ : Config a b) (η' : Config a' b') (hstab' : IsStable η')
    (nL nR : ℕ) {F : Set (StackSpace a b)} (hF : MeasurableSet F) :
    stackMeasure a b
      {ω | subsegmentOutcome ha'b' (restrictConfig ha hb η₀) (restrictStack ha hb ω) =
          (η', nL, nR) ∧
        shiftStack (embedOdom (a := a) (b := b)
          (stabilizeOdom a' b' (restrictConfig ha hb η₀) (restrictStack ha hb ω))) ω ∈ F} =
      stackMeasure a' b'
        {ω' | subsegmentOutcome ha'b' (restrictConfig ha hb η₀) ω' = (η', nL, nR)} *
        stackMeasure a b F := by
  set η₀' := restrictConfig ha hb η₀
  let A : Odom a' b' → Set (StackSpace a' b') := fun u' ↦
    {ω' | stabilizeState a' b' η₀' ω' = (η', u') ∧
      leftExits ha'b' ω' u' = nL ∧ rightExits ha'b' ω' u' = nR}
  have hA_meas : ∀ u', MeasurableSet (A u') := fun u' ↦
    ((measurable_stabilizeState a' b' η₀') (MeasurableSet.singleton (η', u'))).inter
      (((measurable_leftExits_fixed ha'b' u') (MeasurableSet.singleton nL)).inter
        ((measurable_rightExits_fixed ha'b' u') (MeasurableSet.singleton nR)))
  have hA_disj : Pairwise fun u₁ u₂ ↦ Disjoint (A u₁) (A u₂) := by
    intro u₁ u₂ hne
    rw [Set.disjoint_left]
    intro ω' h1 h2
    exact hne (Prod.mk.inj (h1.1.symm.trans h2.1)).2
  have hunion_sub : {ω' | subsegmentOutcome ha'b' η₀' ω' = (η', nL, nR)} = ⋃ u', A u' := by
    ext ω'
    simp only [subsegmentOutcome, Prod.mk.injEq, Set.mem_ofPred_eq, Set.mem_iUnion, A]
    constructor
    · rintro ⟨h1, h2, h3⟩
      exact ⟨(stabilizeState a' b' η₀' ω').2, Prod.ext h1 rfl, h2, h3⟩
    · rintro ⟨u', h1, h2, h3⟩
      rw [h1]; exact ⟨rfl, h2, h3⟩
  let B : Odom a' b' → Set (StackSpace a b) := fun u' ↦
    (restrictStack ha hb ⁻¹' A u') ∩
      (shiftStack (embedOdom (a := a) (b := b) u')) ⁻¹' F
  have hB_meas : ∀ u', MeasurableSet (B u') := fun u' ↦
    ((measurable_restrictStack ha hb) (hA_meas u')).inter
      ((measurable_shiftStack (embedOdom (a := a) (b := b) u')) hF)
  have hB_disj : Pairwise fun u₁ u₂ ↦ Disjoint (B u₁) (B u₂) := by
    intro u₁ u₂ hne
    rw [Set.disjoint_left]
    intro ω h1 h2
    exact Set.disjoint_left.mp (hA_disj hne) h1.1 h2.1
  have hunion_tot :
      {ω | subsegmentOutcome ha'b' η₀' (restrictStack ha hb ω) = (η', nL, nR) ∧
        shiftStack (embedOdom (a := a) (b := b)
          (stabilizeOdom a' b' η₀' (restrictStack ha hb ω))) ω ∈ F} =
        ⋃ u', B u' := by
    ext ω
    simp only [subsegmentOutcome, stabilizeOdom_def, Prod.mk.injEq, Set.mem_ofPred_eq,
      Set.mem_iUnion, B, A, Set.mem_inter_iff, Set.mem_preimage]
    constructor
    · rintro ⟨⟨h1, h2, h3⟩, hFω⟩
      set u' := (stabilizeState a' b' η₀' (restrictStack ha hb ω)).2
      exact ⟨u', ⟨Prod.ext h1 rfl, h2, h3⟩, hFω⟩
    · rintro ⟨u', ⟨h1, h2, h3⟩, hFω⟩
      simp only [h1, h2, h3, hFω, and_self]
  rw [hunion_tot, measure_iUnion hB_disj hB_meas, hunion_sub, measure_iUnion hA_disj hA_meas,
    ← ENNReal.tsum_mul_right]
  refine tsum_congr fun u' ↦ ?_
  exact stackMeasure_subsegment_piece_exits_inter ha hb ha'b' η₀' η' hstab' u' nL nR hF

end SubsegmentIndependence

/-! ### 3. Spatial Translation Invariance (`C_n` to `[[a, b]]`) -/

section TranslationInvariance

/-- Transport an instruction stack from `C_n = [[1, b - a + 1]]` to `[[a, b]]`
via `shiftSite a b`. -/
def shiftStackToInterval (a b : ℤ) (ω : StackSpace 1 (b - a + 1)) : StackSpace a b :=
  fun p ↦ ω ((shiftSite a b).symm p.1, p.2)

@[simp] theorem shiftStackToInterval_apply (a b : ℤ) (ω : StackSpace 1 (b - a + 1))
    (p : IntervalSite a b × ℕ) :
    shiftStackToInterval a b ω p = ω ((shiftSite a b).symm p.1, p.2) := rfl

/-- `shiftStackToInterval a b` is measurable. -/
theorem measurable_shiftStackToInterval (a b : ℤ) :
    Measurable (shiftStackToInterval a b) :=
  Measurable.of_eval fun p ↦ measurable_pi_apply ((shiftSite a b).symm p.1, p.2)

/-- `shiftStackToInterval a b` pushes `stackMeasure 1 (b - a + 1)` forward to `stackMeasure a b`. -/
theorem map_shiftStackToInterval (a b : ℤ) :
    (stackMeasure 1 (b - a + 1)).map (shiftStackToInterval a b) = stackMeasure a b :=
  map_infinitePi_precomp_inj (fun _ _ h ↦
    Prod.ext ((shiftSite a b).symm.injective (Prod.mk.inj h).1) (Prod.mk.inj h).2)

private theorem toppleOne_comp_shiftSite (a b : ℤ) (ω : StackSpace 1 (b - a + 1))
    (η : Config 1 (b - a + 1)) (u : Odom 1 (b - a + 1)) (v : IntervalSite 1 (b - a + 1)) :
    toppleOne a b (shiftStackToInterval a b ω)
        (η ∘ (shiftSite a b).symm, u ∘ (shiftSite a b).symm) (shiftSite a b v) =
      ((toppleOne 1 (b - a + 1) ω (η, u) v).1 ∘ (shiftSite a b).symm,
        (toppleOne 1 (b - a + 1) ω (η, u) v).2 ∘ (shiftSite a b).symm) := by
  ext w
  · simp only [toppleOne_fst, shiftStackToInterval_apply, Function.comp_apply, Pi.add_apply,
      Equiv.symm_apply_apply]
    have hw_eq : shiftSite a b ((shiftSite a b).symm w) = w := (shiftSite a b).apply_symm_apply w
    conv_lhs => rw [← hw_eq, TopplingDir.vec_comp_shiftSite]
    simp
  · simp only [toppleOne_snd, Function.comp_apply, Pi.add_apply]
    by_cases hw : (shiftSite a b).symm w = v
    · have hw' : w = shiftSite a b v := (shiftSite a b).symm_apply_eq.mp hw
      simp [hw']
    · have hw' : w ≠ shiftSite a b v := fun h ↦ hw ((shiftSite a b).symm_apply_eq.mpr h)
      rw [Pi.single_eq_of_ne hw, Pi.single_eq_of_ne hw']

/-- `runFrom` commutes with `shiftSite a b`. -/
theorem runFrom_comp_shiftSite (a b : ℤ) (ω : StackSpace 1 (b - a + 1))
    (η : Config 1 (b - a + 1)) (α : List (IntervalSite 1 (b - a + 1))) :
    runFrom a b (shiftStackToInterval a b ω) (η ∘ (shiftSite a b).symm, 0)
        (α.map (shiftSite a b)) =
      ((runFrom 1 (b - a + 1) ω (η, 0) α).1 ∘ (shiftSite a b).symm,
        (runFrom 1 (b - a + 1) ω (η, 0) α).2 ∘ (shiftSite a b).symm) := by
  induction α using List.reverseRecOn with
  | nil => rfl
  | append_singleton α v ih =>
    rw [List.map_append, List.map_singleton, runFrom_append, ih, runFrom_append]
    exact toppleOne_comp_shiftSite a b ω _ _ v

/-- `IsLegalFrom` commutes with `shiftSite a b`. -/
theorem isLegalFrom_comp_shiftSite (a b : ℤ) (ω : StackSpace 1 (b - a + 1))
    (η : Config 1 (b - a + 1)) (α : List (IntervalSite 1 (b - a + 1))) :
    IsLegalFrom a b (shiftStackToInterval a b ω) (η ∘ (shiftSite a b).symm, 0)
        (α.map (shiftSite a b)) ↔
      IsLegalFrom 1 (b - a + 1) ω (η, 0) α := by
  induction α using List.reverseRecOn with
  | nil => simp [isLegalFrom_nil]
  | append_singleton α v ih =>
    rw [List.map_append, List.map_singleton, isLegalFrom_append, isLegalFrom_append, ih,
      runFrom_comp_shiftSite]
    simp [isLegalFrom_cons, isLegalFrom_nil, isUnstableAt_def]

/-- `IsStable` is invariant under `shiftSite a b`. -/
theorem isStable_comp_shiftSite (a b : ℤ) (η : Config 1 (b - a + 1)) :
    IsStable (η ∘ (shiftSite a b).symm) ↔ IsStable η := by
  constructor
  · intro h v
    simpa using h (shiftSite a b v)
  · intro h w
    exact h ((shiftSite a b).symm w)

/-- `stabilizeState` commutes with `shiftSite a b`. -/
theorem stabilizeState_comp_shiftSite (a b : ℤ) (ω : StackSpace 1 (b - a + 1))
    (η₀ : Config 1 (b - a + 1))
    (hstab : IsStable (stabilizeConfig 1 (b - a + 1) η₀ ω)) :
    stabilizeState a b (η₀ ∘ (shiftSite a b).symm) (shiftStackToInterval a b ω) =
      ((stabilizeConfig 1 (b - a + 1) η₀ ω) ∘ (shiftSite a b).symm,
        (stabilizeOdom 1 (b - a + 1) η₀ ω) ∘ (shiftSite a b).symm) := by
  classical
  obtain ⟨N, _, hdet'⟩ := exists_detRun_eq_stabilizeState_of_isStable hstab
  have hdet : detRun 1 (b - a + 1) ω η₀ N =
      (stabilizeConfig 1 (b - a + 1) η₀ ω, stabilizeOdom 1 (b - a + 1) η₀ ω) := hdet'
  obtain ⟨α, hlegα, heqα⟩ := exists_isLegalFrom_detRun 1 (b - a + 1) ω η₀ N
  have hα_stab : IsStabilizingFrom 1 (b - a + 1) ω (η₀, 0) α := ⟨hlegα, heqα ▸ hdet ▸ hstab⟩
  have hα_shift : IsStabilizingFrom a b (shiftStackToInterval a b ω)
      (η₀ ∘ (shiftSite a b).symm, 0) (α.map (shiftSite a b)) := by
    refine ⟨(isLegalFrom_comp_shiftSite a b ω η₀ α).mpr hlegα, ?_⟩
    rw [runFrom_comp_shiftSite, isStable_comp_shiftSite]
    exact hα_stab.2
  rw [stabilizeState_eq_runFrom_of_isStabilizingFrom hα_shift, runFrom_comp_shiftSite,
    heqα.symm.trans hdet]

/-- `leftExits` and `rightExits` are invariant under `shiftSite a b`. -/
theorem exits_comp_shiftSite {a b : ℤ} (hab : a ≤ b) (ω : StackSpace 1 (b - a + 1))
    (u : Odom 1 (b - a + 1)) :
    leftExits hab (shiftStackToInterval a b ω) (u ∘ (shiftSite a b).symm) =
      leftExits (by omega : (1 : ℤ) ≤ b - a + 1) ω u ∧
    rightExits hab (shiftStackToInterval a b ω) (u ∘ (shiftSite a b).symm) =
      rightExits (by omega : (1 : ℤ) ≤ b - a + 1) ω u := by
  have hl : (shiftSite a b).symm (leftSite hab) =
      leftSite (by omega : (1 : ℤ) ≤ b - a + 1) := by
    ext; simp
  have hr : (shiftSite a b).symm (rightSite hab) =
      rightSite (by omega : (1 : ℤ) ≤ b - a + 1) := by
    ext; simp
  refine ⟨?_, ?_⟩
  · rw [leftExits_def, leftExits_def]
    simp [shiftStackToInterval_apply, hl]
  · rw [rightExits_def, rightExits_def]
    simp [shiftStackToInterval_apply, hr]

end TranslationInvariance

end Papers.arxiv_2603_16304
