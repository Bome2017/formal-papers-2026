module
/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Luka Radić, Vikrant Singhal, Amartya Sanyal,
"Why Forget-Only Unlearning Needs Memorization", arXiv:2610.10519 (v1),
https://arxiv.org/abs/2610.10519. Original paper copyright (c) 2026 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section
5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See Papers/arxiv-2610.10519/README.md.
-/

public import Papers.arxiv_2610_10519.Impossibility
import Mathlib.Data.Fin.VecNotation

/-!
# Example 2: Canonical Thresholds Shared-Deletion Example and Tightness

This module formalizes Example 2 (`\label{ex:thresholds}`, `section_impossibility.tex` lines
154–163) and its tightness proof (`\label{app:proof-thresholds}`,
`appendix_impossibility_proofs.tex` lines 257–336) from Radić, Singhal, and Sanyal,
*Why Forget-Only Unlearning Needs Memorization* (`arXiv:2610.10519`):

1. **Canonical threshold learner (`Papers.«arxiv-2610.10519».canonicalThresholdLearner`)**:
   On a sample $S$ over $\{-c, \dots, c\} \times \{-1, +1\}$ containing both labels, returns the
   midpoint $\frac{1}{2}(\max\{x : (x, -1) \in S\} + \min\{x : (x, +1) \in S\})$.
2. **Shared-deletion witness
   (`Papers.«arxiv-2610.10519».exists_isSharedDeletionExample_canonicalThreshold`,
   `Papers.«arxiv-2610.10519».admitsSharedDeletionExample_canonicalThreshold`)**:
   For $c > 1$, $n > 2$, and $1 \le m \le n - 2$, $\mathcal{A}_c^{\mathrm{th}}$ admits a
   $(2, m, c - \frac{1}{2}, |\cdot|; 0, 0)$-shared-deletion example with realizable full and
   retained samples over $\{-c, \dots, c\} \times \{-1, +1\}$.
3. **Tightness (`Papers.«arxiv-2610.10519».canonicalThreshold_sde_gap_le`)**:
   No shared-deletion example on realizable threshold samples over $\{-c, \dots, c\}$ can achieve
   separation $\Delta > c - \frac{1}{2}$.

## Main declarations

* `Papers.«arxiv-2610.10519».thresholdNegCoords`, `Papers.«arxiv-2610.10519».thresholdPosCoords`,
  `Papers.«arxiv-2610.10519».IsRealizableThresholdSample`,
  `Papers.«arxiv-2610.10519».canonicalThresholdLearner`:
  canonical threshold learner and realizable sample predicate.
* `Papers.«arxiv-2610.10519».exists_isSharedDeletionExample_canonicalThreshold`,
  `Papers.«arxiv-2610.10519».admitsSharedDeletionExample_canonicalThreshold`: Example 2
  (`\label{ex:thresholds}`).
* `Papers.«arxiv-2610.10519».canonicalThreshold_sde_gap_le`: tightness bound $\Delta \le c -
  \frac{1}{2}$
  (`\label{app:proof-thresholds}`).

## Source correspondence

* `section_impossibility.tex`:
  - `\label{ex:thresholds}` (Example 2, lines 154–163):
    `Papers.«arxiv-2610.10519».canonicalThresholdLearner`,
    `Papers.«arxiv-2610.10519».exists_isSharedDeletionExample_canonicalThreshold`,
    `Papers.«arxiv-2610.10519».admitsSharedDeletionExample_canonicalThreshold`.
* `appendix_impossibility_proofs.tex`:
  - `\label{app:proof-thresholds}` (lines 257–336):
    `Papers.«arxiv-2610.10519».canonicalThreshold_sde_gap_le`.

## Formalization notes

None.
-/

public section

open MeasureTheory ProbabilityTheory Set
open InformationTheory
open scoped ENNReal NNReal

namespace Papers.arxiv_2610_10519

section CanonicalThresholds

/-- The finite set of negative feature coordinates $\{x \mid (x, -1) \in S\}$ of a labeled
integer sample $S \colon \mathrm{Multiset}\, (\mathbb{Z} \times \mathbb{Z})$. -/
noncomputable def thresholdNegCoords (S : Multiset (ℤ × ℤ)) : Finset ℤ := by
  classical exact (S.filter fun p ↦ p.2 = -1).toFinset.image Prod.fst

/-- The finite set of positive feature coordinates $\{x \mid (x, +1) \in S\}$ of a labeled
integer sample $S \colon \mathrm{Multiset}\, (\mathbb{Z} \times \mathbb{Z})$. -/
noncomputable def thresholdPosCoords (S : Multiset (ℤ × ℤ)) : Finset ℤ := by
  classical exact (S.filter fun p ↦ p.2 = 1).toFinset.image Prod.fst

/-- Membership in `thresholdNegCoords S`. -/
theorem mem_thresholdNegCoords {S : Multiset (ℤ × ℤ)} {x : ℤ} :
    x ∈ thresholdNegCoords S ↔ (x, (-1 : ℤ)) ∈ S := by
  classical
  simp only [thresholdNegCoords, Finset.mem_image, Multiset.mem_toFinset, Multiset.mem_filter,
    Prod.exists]
  exact ⟨fun ⟨a, b, ⟨hab, hb⟩, hax⟩ ↦ by subst hax hb; exact hab,
    fun hx ↦ ⟨x, -1, ⟨hx, rfl⟩, rfl⟩⟩

/-- Membership in `thresholdPosCoords S`. -/
theorem mem_thresholdPosCoords {S : Multiset (ℤ × ℤ)} {x : ℤ} :
    x ∈ thresholdPosCoords S ↔ (x, (1 : ℤ)) ∈ S := by
  classical
  simp only [thresholdPosCoords, Finset.mem_image, Multiset.mem_toFinset, Multiset.mem_filter,
    Prod.exists]
  exact ⟨fun ⟨a, b, ⟨hab, hb⟩, hax⟩ ↦ by subst hax hb; exact hab,
    fun hx ↦ ⟨x, 1, ⟨hx, rfl⟩, rfl⟩⟩

/-- Realizability on $\mathcal{X}_c \times \{-1, +1\}$ where
$\mathcal{X}_c = \{-c, \dots, c\}$: all labels lie in $\{-1, +1\}$, all features lie in
$[-c, c]$, both classes are nonempty, and every negative feature is strictly smaller than every
positive feature. -/
def IsRealizableThresholdSample (c : ℤ) (S : Multiset (ℤ × ℤ)) : Prop :=
  (∀ p ∈ S, p.1 ∈ Set.Icc (-c) c ∧ (p.2 = -1 ∨ p.2 = 1)) ∧
    (thresholdNegCoords S).Nonempty ∧
    (thresholdPosCoords S).Nonempty ∧
    ∀ x₁ ∈ thresholdNegCoords S, ∀ x₂ ∈ thresholdPosCoords S, x₁ < x₂

/-- The canonical threshold learner $\mathcal{A}_c^{\mathrm{th}}$: on any sample containing both
negative and positive examples, it returns the midpoint
$\frac{1}{2}(\max\{x : (x, -1) \in S\} + \min\{x : (x, +1) \in S\})$
(`section_impossibility.tex` lines 158–160, `appendix_impossibility_proofs.tex` lines 259–262). -/
noncomputable def canonicalThresholdLearner (S : Multiset (ℤ × ℤ)) : ℝ :=
  if h : (thresholdNegCoords S).Nonempty ∧ (thresholdPosCoords S).Nonempty then
    (((thresholdNegCoords S).max' h.1 : ℝ) + ((thresholdPosCoords S).min' h.2 : ℝ)) / 2
  else 0

/-- Evaluation of `canonicalThresholdLearner` when negative and positive coordinates have
explicit maxima and minima. -/
theorem canonicalThresholdLearner_eq_of_max'_min' {S : Multiset (ℤ × ℤ)}
    (hneg : (thresholdNegCoords S).Nonempty) (hpos : (thresholdPosCoords S).Nonempty) :
    canonicalThresholdLearner S =
      (((thresholdNegCoords S).max' hneg : ℝ) + ((thresholdPosCoords S).min' hpos : ℝ)) / 2 := by
  simp [canonicalThresholdLearner, hneg, hpos]

/-- **Example 2 (Canonical thresholds, explicit witness, `\label{ex:thresholds}`)**:
for integer $c > 1$, dataset size $n > 2$, and deletion budget $1 \le m \le n - 2$, constructs
datasets $(S_0, S_1)$ and a shared deletion request $U$ such that both $S_i$ and the retained
samples $S_i \setminus U$ are realizable threshold samples over $\{-c, \dots, c\} \times
\{-1, +1\}$ and form a $(2, m, c - \frac{1}{2}, |\cdot|; 0, 0)$-shared-deletion example for
`canonicalThresholdLearner`. -/
theorem exists_isSharedDeletionExample_canonicalThreshold {c : ℤ} (hc : 1 < c)
    {n m : ℕ} (hm1 : 1 ≤ m) (hmn : m + 2 ≤ n) {α : ℝ} (hα : 1 < α) :
    ∃ (S : Fin 2 → Multiset (ℤ × ℤ)) (U : Multiset (ℤ × ℤ)),
      (∀ i : Fin 2, IsRealizableThresholdSample c (S i)) ∧
      (∀ i : Fin 2, IsRealizableThresholdSample c (retainedDataset (S i) U)) ∧
      IsSharedDeletionExample n 2 m α ((c : ℝ) - 1 / 2) 0 0
        (deterministicLearner canonicalThresholdLearner) S U := by
  let U : Multiset (ℤ × ℤ) := Multiset.replicate m (-c + 1, 1)
  let pad : Multiset (ℤ × ℤ) := Multiset.replicate (n - m - 2) (-c, -1)
  let S₁ : Multiset (ℤ × ℤ) := U + ((-c, -1) ::ₘ (-c + 1, 1) ::ₘ 0) + pad
  let S₂ : Multiset (ℤ × ℤ) := U + ((-c, -1) ::ₘ (c, 1) ::ₘ 0) + pad
  have hm_pos : m ≠ 0 := by omega
  have hS₁_card : S₁.card = n := by simp [S₁, U, pad]; omega
  have hS₂_card : S₂.card = n := by simp [S₂, U, pad]; omega
  have hUS₁ : U ≤ S₁ := by dsimp [S₁]; exact le_add_of_le_left (le_add_right le_rfl)
  have hUS₂ : U ≤ S₂ := by dsimp [S₂]; exact le_add_of_le_left (le_add_right le_rfl)
  have hret₁ : retainedDataset S₁ U = ((-c, -1) ::ₘ (-c + 1, 1) ::ₘ 0) + pad := by
    dsimp [S₁]; rw [add_assoc, retainedDataset_add_left]
  have hret₂ : retainedDataset S₂ U = ((-c, -1) ::ₘ (c, 1) ::ₘ 0) + pad := by
    dsimp [S₂]; rw [add_assoc, retainedDataset_add_left]
  have hneg_S₁ : thresholdNegCoords S₁ = {-c} := by
    ext x; simp [mem_thresholdNegCoords, S₁, U, pad, Multiset.mem_replicate]
  have hpos_S₁ : thresholdPosCoords S₁ = {-c + 1} := by
    ext x; simp [mem_thresholdPosCoords, S₁, U, pad, Multiset.mem_replicate]
  have hneg_S₂ : thresholdNegCoords S₂ = {-c} := by
    ext x; simp [mem_thresholdNegCoords, S₂, U, pad, Multiset.mem_replicate]
  have hpos_S₂ : thresholdPosCoords S₂ = {-c + 1, c} := by
    ext x; simp [mem_thresholdPosCoords, S₂, U, pad, Multiset.mem_replicate, hm_pos, or_comm]
  have hneg_ret₁ : thresholdNegCoords (retainedDataset S₁ U) = {-c} := by
    ext x; simp [mem_thresholdNegCoords, hret₁, pad, Multiset.mem_replicate]
  have hpos_ret₁ : thresholdPosCoords (retainedDataset S₁ U) = {-c + 1} := by
    ext x; simp [mem_thresholdPosCoords, hret₁, pad, Multiset.mem_replicate]
  have hneg_ret₂ : thresholdNegCoords (retainedDataset S₂ U) = {-c} := by
    ext x; simp [mem_thresholdNegCoords, hret₂, pad, Multiset.mem_replicate]
  have hpos_ret₂ : thresholdPosCoords (retainedDataset S₂ U) = {c} := by
    ext x; simp [mem_thresholdPosCoords, hret₂, pad, Multiset.mem_replicate]
  have hreal_S₁ : IsRealizableThresholdSample c S₁ := by
    refine ⟨?_, hneg_S₁ ▸ Finset.singleton_nonempty _, hpos_S₁ ▸ Finset.singleton_nonempty _, ?_⟩
    · intro p hp
      simp only [S₁, U, pad, Multiset.mem_add, Multiset.mem_cons, Multiset.notMem_zero,
        or_false, Multiset.mem_replicate] at hp
      rcases hp with ((⟨_, h⟩ | h | h) | ⟨_, h⟩)
      · subst h; exact ⟨⟨by omega, by omega⟩, Or.inr rfl⟩
      · subst h; exact ⟨⟨by omega, by omega⟩, Or.inl rfl⟩
      · subst h; exact ⟨⟨by omega, by omega⟩, Or.inr rfl⟩
      · subst h; exact ⟨⟨by omega, by omega⟩, Or.inl rfl⟩
    · intro x₁ hx₁ x₂ hx₂
      rw [hneg_S₁, Finset.mem_singleton] at hx₁
      rw [hpos_S₁, Finset.mem_singleton] at hx₂
      subst hx₁ hx₂; omega
  have hreal_S₂ : IsRealizableThresholdSample c S₂ := by
    refine ⟨?_, hneg_S₂ ▸ Finset.singleton_nonempty _, hpos_S₂ ▸ Finset.insert_nonempty _ _, ?_⟩
    · intro p hp
      simp only [S₂, U, pad, Multiset.mem_add, Multiset.mem_cons, Multiset.notMem_zero,
        or_false, Multiset.mem_replicate] at hp
      rcases hp with ((⟨_, h⟩ | h | h) | ⟨_, h⟩)
      · subst h; exact ⟨⟨by omega, by omega⟩, Or.inr rfl⟩
      · subst h; exact ⟨⟨by omega, by omega⟩, Or.inl rfl⟩
      · subst h; exact ⟨⟨by omega, by omega⟩, Or.inr rfl⟩
      · subst h; exact ⟨⟨by omega, by omega⟩, Or.inl rfl⟩
    · intro x₁ hx₁ x₂ hx₂
      rw [hneg_S₂, Finset.mem_singleton] at hx₁
      rw [hpos_S₂, Finset.mem_insert, Finset.mem_singleton] at hx₂
      rcases hx₂ with hx₂ | hx₂ <;> omega
  have hreal_ret₁ : IsRealizableThresholdSample c (retainedDataset S₁ U) := by
    refine ⟨?_, hneg_ret₁ ▸ Finset.singleton_nonempty _, hpos_ret₁ ▸ Finset.singleton_nonempty _,
      ?_⟩
    · intro p hp
      exact hreal_S₁.1 p
        (Multiset.mem_of_le (by rw [retainedDataset_eq_sub]; exact Multiset.sub_le_self _ _) hp)
    · intro x₁ hx₁ x₂ hx₂
      rw [hneg_ret₁, Finset.mem_singleton] at hx₁
      rw [hpos_ret₁, Finset.mem_singleton] at hx₂
      subst hx₁ hx₂; omega
  have hreal_ret₂ : IsRealizableThresholdSample c (retainedDataset S₂ U) := by
    refine ⟨?_, hneg_ret₂ ▸ Finset.singleton_nonempty _, hpos_ret₂ ▸ Finset.singleton_nonempty _,
      ?_⟩
    · intro p hp
      exact hreal_S₂.1 p
        (Multiset.mem_of_le (by rw [retainedDataset_eq_sub]; exact Multiset.sub_le_self _ _) hp)
    · intro x₁ hx₁ x₂ hx₂
      rw [hneg_ret₂, Finset.mem_singleton] at hx₁
      rw [hpos_ret₂, Finset.mem_singleton] at hx₂
      subst hx₁ hx₂; omega
  have hf_S₁ : canonicalThresholdLearner S₁ = -(c : ℝ) + 1 / 2 := by
    rw [canonicalThresholdLearner_eq_of_max'_min' (hneg_S₁ ▸ Finset.singleton_nonempty _)
      (hpos_S₁ ▸ Finset.singleton_nonempty _)]
    simp only [hneg_S₁, hpos_S₁, Finset.max'_singleton, Finset.min'_singleton, Int.cast_neg,
      Int.cast_add, Int.cast_one]
    ring
  have hf_S₂ : canonicalThresholdLearner S₂ = -(c : ℝ) + 1 / 2 := by
    rw [canonicalThresholdLearner_eq_of_max'_min' (hneg_S₂ ▸ Finset.singleton_nonempty _)
      (hpos_S₂ ▸ Finset.insert_nonempty _ _)]
    have hmin : (({-c + 1, c} : Finset ℤ)).min' (Finset.insert_nonempty _ _) = -c + 1 := by
      rw [Finset.min'_insert _ _ (Finset.singleton_nonempty c), Finset.min'_singleton]
      exact min_eq_left (by omega)
    simp only [hneg_S₂, hpos_S₂, Finset.max'_singleton, hmin, Int.cast_neg, Int.cast_add,
      Int.cast_one]
    ring
  have hf_ret₁ : canonicalThresholdLearner (retainedDataset S₁ U) = -(c : ℝ) + 1 / 2 := by
    rw [canonicalThresholdLearner_eq_of_max'_min' (hneg_ret₁ ▸ Finset.singleton_nonempty _)
      (hpos_ret₁ ▸ Finset.singleton_nonempty _)]
    simp only [hneg_ret₁, hpos_ret₁, Finset.max'_singleton, Finset.min'_singleton, Int.cast_neg,
      Int.cast_add, Int.cast_one]
    ring
  have hf_ret₂ : canonicalThresholdLearner (retainedDataset S₂ U) = 0 := by
    rw [canonicalThresholdLearner_eq_of_max'_min' (hneg_ret₂ ▸ Finset.singleton_nonempty _)
      (hpos_ret₂ ▸ Finset.singleton_nonempty _)]
    simp only [hneg_ret₂, hpos_ret₂, Finset.max'_singleton, Finset.min'_singleton, Int.cast_neg]
    ring
  have hc2 : (2 : ℝ) ≤ (c : ℝ) := by exact_mod_cast (show (2 : ℤ) ≤ c by omega)
  refine ⟨![S₁, S₂], U, fun i ↦ by fin_cases i <;> assumption,
    fun i ↦ by fin_cases i <;> assumption,
    isSharedDeletionExample_deterministicLearner le_rfl hα (by linarith) canonicalThresholdLearner
      ?_ ?_ (by simp [U]) ?_ ?_⟩
  · intro i; fin_cases i <;> assumption
  · intro i; fin_cases i <;> assumption
  · intro i j; fin_cases i <;> fin_cases j <;> simp [hf_S₁, hf_S₂]
  · intro i j hij
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · simp only [Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, hf_ret₁, hf_ret₂, sub_zero, Real.norm_eq_abs]
      rw [abs_of_nonpos (by linarith)]
      linarith
    · simp only [Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, hf_ret₁, hf_ret₂, zero_sub, Real.norm_eq_abs]
      rw [abs_of_nonneg (by linarith)]
      linarith
    · exact absurd rfl hij

/-- **Example 2 (Canonical thresholds, `\label{ex:thresholds}`)**:
for integer $c > 1$, dataset size $n > 2$, and deletion budget $1 \le m \le n - 2$, the canonical
threshold learner admits a $(2, m, c - \frac{1}{2}, |\cdot|; 0, 0)$-shared-deletion example. -/
theorem admitsSharedDeletionExample_canonicalThreshold {c : ℤ} (hc : 1 < c)
    {n m : ℕ} (hm1 : 1 ≤ m) (hmn : m + 2 ≤ n) {α : ℝ} (hα : 1 < α) :
    AdmitsSharedDeletionExample n 2 m α ((c : ℝ) - 1 / 2) 0 0
      (deterministicLearner canonicalThresholdLearner) := by
  obtain ⟨_, _, _, _, hsde⟩ := exists_isSharedDeletionExample_canonicalThreshold hc hm1 hmn hα
  exact hsde.admitsSharedDeletionExample

/-- **Tightness of Example 2 (`\label{app:proof-thresholds}`)**:
for any shared-deletion example $(S_1, S_2, U)$ of `canonicalThresholdLearner` on realizable
threshold samples supported on $\{-c, \dots, c\} \times \{-1, +1\}$ such that each retained sample
$S_i \setminus U$ still contains both labels, the separation satisfies $\Delta \le c - \frac{1}{2}$.
-/
theorem canonicalThreshold_sde_gap_le {c : ℤ} {n m : ℕ} {α Δ : ℝ}
    {S : Fin 2 → Multiset (ℤ × ℤ)} {U : Multiset (ℤ × ℤ)}
    (hsde : IsSharedDeletionExample n 2 m α Δ 0 0 (deterministicLearner canonicalThresholdLearner) S
    U)
    (hreal : ∀ i : Fin 2, IsRealizableThresholdSample c (S i))
    (hret_nonempty : ∀ i : Fin 2,
      (thresholdNegCoords (retainedDataset (S i) U)).Nonempty ∧
      (thresholdPosCoords (retainedDataset (S i) U)).Nonempty) :
    Δ ≤ (c : ℝ) - 1 / 2 := by
  rw [isSharedDeletionExample_iff] at hsde
  obtain ⟨_, hα, _, _, _, ⟨_, hUS, _⟩, hcoll, E, hEmeas, hEsep, hEmass⟩ := hsde
  have hE_mem : ∀ i : Fin 2, canonicalThresholdLearner (retainedDataset (S i) U) ∈ E i := by
    intro i
    have hm := hEmass i
    rw [deterministicLearner_apply, Measure.real, Measure.dirac_apply' _ (hEmeas i)] at hm
    by_contra hnot
    simp [hnot] at hm
    linarith
  have hsep_ret : Δ ≤ |canonicalThresholdLearner (retainedDataset (S 1) U) -
      canonicalThresholdLearner (retainedDataset (S 0) U)| := by
    simpa [Real.norm_eq_abs] using hEsep 1 0 (by decide) _ (hE_mem 1) _ (hE_mem 0)
  have hcoll_eq : canonicalThresholdLearner (S 0) = canonicalThresholdLearner (S 1) := by
    have h0 := hcoll 0 1 (by decide)
    rw [deterministicLearner_apply, deterministicLearner_apply, symMaxRenyiDiv_le_iff,
      ENNReal.ofReal_zero] at h0
    have hdirac := (renyiDiv_eq_zero_iff (by positivity)).1 (le_antisymm h0.1 bot_le)
    have ha := congrArg (fun μ : Measure ℝ ↦ μ {canonicalThresholdLearner (S 0)}) hdirac
    rw [Measure.dirac_apply' _ (measurableSet_singleton _),
      Measure.dirac_apply' _ (measurableSet_singleton _)] at ha
    by_contra hne
    simp [Ne.symm hne] at ha
  let a : Fin 2 → ℤ := fun i ↦ (thresholdNegCoords (S i)).max' (hreal i).2.1
  let b : Fin 2 → ℤ := fun i ↦ (thresholdPosCoords (S i)).min' (hreal i).2.2.1
  let a' : Fin 2 → ℤ := fun i ↦ (thresholdNegCoords (retainedDataset (S i) U)).max' (hret_nonempty
  i).1
  let b' : Fin 2 → ℤ := fun i ↦ (thresholdPosCoords (retainedDataset (S i) U)).min' (hret_nonempty
  i).2
  have ha_mem : ∀ i, (a i, (-1 : ℤ)) ∈ S i := fun i ↦
    mem_thresholdNegCoords.1 (Finset.max'_mem _ _)
  have hb_mem : ∀ i, (b i, (1 : ℤ)) ∈ S i := fun i ↦
    mem_thresholdPosCoords.1 (Finset.min'_mem _ _)
  have ha'_mem : ∀ i, (a' i, (-1 : ℤ)) ∈ retainedDataset (S i) U := fun i ↦
    mem_thresholdNegCoords.1 (Finset.max'_mem _ _)
  have hb'_mem : ∀ i, (b' i, (1 : ℤ)) ∈ retainedDataset (S i) U := fun i ↦
    mem_thresholdPosCoords.1 (Finset.min'_mem _ _)
  have hret_sub : ∀ i, retainedDataset (S i) U ≤ S i := fun i ↦ by
    rw [retainedDataset_eq_sub]; exact Multiset.sub_le_self _ _
  have ha_bounds : ∀ i, -c ≤ a i ∧ a i ≤ c := fun i ↦ ((hreal i).1 _ (ha_mem i)).1
  have hb_bounds : ∀ i, -c ≤ b i ∧ b i ≤ c := fun i ↦ ((hreal i).1 _ (hb_mem i)).1
  have ha'_bounds : ∀ i, -c ≤ a' i ∧ a' i ≤ c := fun i ↦
    ((hreal i).1 _ (Multiset.mem_of_le (hret_sub i) (ha'_mem i))).1
  have hb'_bounds : ∀ i, -c ≤ b' i ∧ b' i ≤ c := fun i ↦
    ((hreal i).1 _ (Multiset.mem_of_le (hret_sub i) (hb'_mem i))).1
  have hab_lt : ∀ i, a i < b i := fun i ↦
    (hreal i).2.2.2 _ (Finset.max'_mem _ _) _ (Finset.min'_mem _ _)
  have ha'_le_a : ∀ i, a' i ≤ a i := fun i ↦
    Finset.le_max' _ _ (mem_thresholdNegCoords.2 (Multiset.mem_of_le (hret_sub i) (ha'_mem i)))
  have hb_le_b' : ∀ i, b i ≤ b' i := fun i ↦
    Finset.min'_le _ _ (mem_thresholdPosCoords.2 (Multiset.mem_of_le (hret_sub i) (hb'_mem i)))
  have hsum_eq : a 0 + b 0 = a 1 + b 1 := by
    have h0 : canonicalThresholdLearner (S 0) = ((a 0 : ℝ) + (b 0 : ℝ)) / 2 :=
      canonicalThresholdLearner_eq_of_max'_min' (hreal 0).2.1 (hreal 0).2.2.1
    have h1 : canonicalThresholdLearner (S 1) = ((a 1 : ℝ) + (b 1 : ℝ)) / 2 :=
      canonicalThresholdLearner_eq_of_max'_min' (hreal 1).2.1 (hreal 1).2.2.1
    rw [h0, h1] at hcoll_eq
    exact_mod_cast (show (a 0 : ℝ) + (b 0 : ℝ) = (a 1 : ℝ) + (b 1 : ℝ) by linarith)
  have hret_eval : ∀ i, canonicalThresholdLearner (retainedDataset (S i) U) =
      ((a' i : ℝ) + (b' i : ℝ)) / 2 := fun i ↦
    canonicalThresholdLearner_eq_of_max'_min' (hret_nonempty i).1 (hret_nonempty i).2
  have hbound_dir : ∀ i j : Fin 2, i ≠ j →
      ((a' j : ℝ) + (b' j : ℝ)) / 2 - ((a' i : ℝ) + (b' i : ℝ)) / 2 ≤ (c : ℝ) - 1 / 2 := by
    intro i j hij
    have hsum_ij : a i + b i = a j + b j := by
      fin_cases i <;> fin_cases j <;> simp_all
    by_cases hbj : b' j = b j
    · have h1 : (a' j : ℝ) ≤ (a j : ℝ) := by exact_mod_cast ha'_le_a j
      have h2 : (b' j : ℝ) = (b j : ℝ) := by exact_mod_cast hbj
      have h3 : -(c : ℝ) ≤ (a' i : ℝ) := by exact_mod_cast (ha'_bounds i).1
      have h4 : (b i : ℝ) ≤ (b' i : ℝ) := by exact_mod_cast hb_le_b' i
      have h5 : (a i : ℝ) + (b i : ℝ) = (a j : ℝ) + (b j : ℝ) := by exact_mod_cast hsum_ij
      have h6 : (a i : ℝ) ≤ (c : ℝ) - 1 := by
        have : a i ≤ c - 1 := by have := hab_lt i; have := (hb_bounds i).2; omega
        exact_mod_cast this
      linarith
    · by_cases hai : a' i = a i
      · have h1 : (a' j : ℝ) ≤ (a j : ℝ) := by exact_mod_cast ha'_le_a j
        have h2 : (b' j : ℝ) ≤ (c : ℝ) := by exact_mod_cast (hb'_bounds j).2
        have h3 : (a' i : ℝ) = (a i : ℝ) := by exact_mod_cast hai
        have h4 : (b i : ℝ) ≤ (b' i : ℝ) := by exact_mod_cast hb_le_b' i
        have h5 : (a i : ℝ) + (b i : ℝ) = (a j : ℝ) + (b j : ℝ) := by exact_mod_cast hsum_ij
        have h6 : -(c : ℝ) + 1 ≤ (b j : ℝ) := by
          have : -c + 1 ≤ b j := by have := hab_lt j; have := (ha_bounds j).1; omega
          exact_mod_cast this
        linarith
      · have hbj_not_ret : (b j, (1 : ℤ)) ∉ retainedDataset (S j) U := by
          intro hmem
          have hle : b' j ≤ b j := Finset.min'_le _ _ (mem_thresholdPosCoords.2 hmem)
          exact hbj (le_antisymm hle (hb_le_b' j))
        have hbj_U : (b j, (1 : ℤ)) ∈ U := by
          have hmem := hb_mem j
          rw [← retainedDataset_add_cancel (hUS j), Multiset.mem_add] at hmem
          exact hmem.resolve_left hbj_not_ret
        have hbi_le_bj : b i ≤ b j :=
          Finset.min'_le _ _ (mem_thresholdPosCoords.2 (Multiset.mem_of_le (hUS i) hbj_U))
        have hai_not_ret : (a i, (-1 : ℤ)) ∉ retainedDataset (S i) U := by
          intro hmem
          have hle : a i ≤ a' i := Finset.le_max' _ _ (mem_thresholdNegCoords.2 hmem)
          exact hai (le_antisymm (ha'_le_a i) hle)
        have hai_U : (a i, (-1 : ℤ)) ∈ U := by
          have hmem := ha_mem i
          rw [← retainedDataset_add_cancel (hUS i), Multiset.mem_add] at hmem
          exact hmem.resolve_left hai_not_ret
        have hai_le_aj : a i ≤ a j :=
          Finset.le_max' _ _ (mem_thresholdNegCoords.2 (Multiset.mem_of_le (hUS j) hai_U))
        have ha_eq : a i = a j := by omega
        have hb_eq : b i = b j := by omega
        have h1 : (a' j : ℝ) ≤ (a j : ℝ) := by exact_mod_cast ha'_le_a j
        have h2 : (b' j : ℝ) ≤ (c : ℝ) := by exact_mod_cast (hb'_bounds j).2
        have h3 : -(c : ℝ) ≤ (a' i : ℝ) := by exact_mod_cast (ha'_bounds i).1
        have h4 : (b i : ℝ) ≤ (b' i : ℝ) := by exact_mod_cast hb_le_b' i
        have h5 : (a i : ℝ) = (a j : ℝ) := by exact_mod_cast ha_eq
        have h6 : (b i : ℝ) = (b j : ℝ) := by exact_mod_cast hb_eq
        have h7 : (a i : ℝ) + 1 ≤ (b i : ℝ) := by
          have : a i + 1 ≤ b i := by have := hab_lt i; omega
          exact_mod_cast this
        linarith
  rw [hret_eval 1, hret_eval 0] at hsep_ret
  rcases le_abs.1 hsep_ret with h | h
  · exact h.trans (hbound_dir 0 1 (by decide))
  · have hneg : Δ ≤ ((a' 0 : ℝ) + (b' 0 : ℝ)) / 2 - ((a' 1 : ℝ) + (b' 1 : ℝ)) / 2 := by linarith
    exact hneg.trans (hbound_dir 1 0 (by decide))

end CanonicalThresholds

end Papers.arxiv_2610_10519
