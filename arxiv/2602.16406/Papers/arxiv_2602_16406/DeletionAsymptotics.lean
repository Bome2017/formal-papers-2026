module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zuo Ye, Yuling Li, Zhaojun Lan, Gennian Ge,
   "Bounds and Constructions of Codes for Ordered Composite DNA Sequences", arXiv:2602.16406
   (v1), https://arxiv.org/abs/2602.16406. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Probability.Distributions.Uniform
public import Mathlib.Probability.Moments.SubGaussian
public import Papers.arxiv_2602_16406.DeletionGSPB

import Mathlib.Analysis.MeanInequalities
import Mathlib.Probability.Independence.Basic
import Papers.arxiv_2602_16406.SubBallAndBounds

/-!
# Asymptotic Upper Bound for Binary Deletion Codes via Dependent Concentration

Formalization of Section 4.2 (lines 778–876) of *Bounds and Constructions of Codes for Ordered
Composite DNA Sequences* (`arXiv:2602.16406v1`), proved under standard Lean axioms:
1. Janson's fractional covers and fractional chromatic number $\chi^*(\mathscr{A})$
   (`IsIndepVarSet`, `IsFractionalCover`, `IsProperFractionalCover`, `fracChromaticNumber`).
2. Janson's dependent Hoeffding lower-tail inequality (`Lemma 4.6`, `dependent_hoeffding_sub_le`,
   `hoeffding_sub_le_of_dependent_hoeffding`).
3. First-row transition probability $m_{q,k}$ (`firstRowAdjNeProb`), binary non-independence
   (`adj_firstRow_indicator_not_indepFun_two`), and run concentration (`Lemma 4.7`,
   `card_numRuns_firstRow_lt_le`, `card_numRuns_firstRow_lt_le_nat`).
4. Binary $(1, 0, \dots, 0)$-CDCC asymptotic upper bound (`Theorem 4.5`,
   `maxDelCodeCard_two_asymptotic_le`, `maxDelCodeCard_two_asymptotic_le'`) and remark results
   (`gspb_sum_ge_card_delOutputSpace_div`, `card_delOutputSpace_two_div_pred_asymptotic`,
   `delOutputSpace_two_leading_asymptotic`, `maxDelCodeCard_two_asymptotic_le_closed`,
   `card_delOutputSpace_two_bounds`).

## Source correspondence and formalization notes

* `main.tex`, Section 4.2 (lines 778–876).
* `Lemma 4.6` (line 792) writes $X = \sum_{i=1}^n X_i$ in prose for $X = \sum_{\alpha} X_\alpha$.
* `Lemma 4.7` (lines 802–807) implicitly assumes $n \ge 1$ ($Q_{q,k}^0 / 0^t$ divides by zero).
* In the proof of `Lemma 4.7` at $q = 2$ (line 835, `arXiv:2602.16406v1`), the display writes
  $\frac{k^2+1}{(k+1)^3} \ne \frac{1}{(k+1)^2} = m_{2,k}^2$; the exact values are
  $\frac{k}{(k+1)^2}$ and $\frac{4k^2}{(k+1)^4}$ (line 866), which remain unequal for $k \ge 2$.
-/

public section

namespace Papers.arxiv_2602_16406

open Finset Filter Function MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

/-! ### 1. Fractional covers and fractional chromatic number -/

section FractionalChromatic

variable {Ω ι : Type*} [MeasurableSpace Ω]

/-- Mutual independence of the subfamily of random variables `(X a)_{a ∈ A}` under `μ`. -/
def IsIndepVarSet (μ : Measure Ω) (X : ι → Ω → ℝ) (A : Finset ι) : Prop :=
  iIndepFun (fun a : A ↦ X a.1) μ
theorem isIndepVarSet_def (μ : Measure Ω) (X : ι → Ω → ℝ) (A : Finset ι) :
    IsIndepVarSet μ X A = iIndepFun (fun a : A ↦ X a.1) μ := by rfl
@[simp] theorem isIndepVarSet_iff {μ : Measure Ω} {X : ι → Ω → ℝ} {A : Finset ι} :
    IsIndepVarSet μ X A ↔ iIndepFun (fun a : A ↦ X a.1) μ := by rfl

private lemma IsIndepVarSet.mono {μ : Measure Ω} {X : ι → Ω → ℝ} {A B : Finset ι}
    (hA : IsIndepVarSet μ X A) (hBA : B ⊆ A) : IsIndepVarSet μ X B := by
  rw [isIndepVarSet_iff] at hA ⊢
  exact hA.precomp (g := fun b : B ↦ ⟨b.1, hBA b.2⟩) (fun _ _ h ↦ Subtype.ext (by simpa using h))
private lemma isIndepVarSet_singleton (μ : Measure Ω) [IsProbabilityMeasure μ] (X : ι → Ω → ℝ)
    (i : ι) : IsIndepVarSet μ X {i} := by
  have : Subsingleton ({i} : Finset ι) := ⟨fun a b ↦
    Subtype.ext ((Finset.mem_singleton.mp a.2).trans (Finset.mem_singleton.mp b.2).symm)⟩
  exact isIndepVarSet_iff.mpr iIndepFun.of_subsingleton

variable [DecidableEq ι]

/-- A weighted family `(A_j, w_j)_{j < m}` is a fractional cover of `s` when every `A_j ⊆ s`,
`0 ≤ w_j ≤ 1`, and every `i ∈ s` receives total weight at least `1`. -/
def IsFractionalCover (s : Finset ι) (m : ℕ) (A : Fin m → Finset ι) (w : Fin m → ℝ) : Prop :=
  (∀ j : Fin m, A j ⊆ s) ∧ (∀ j : Fin m, 0 ≤ w j ∧ w j ≤ 1) ∧
    ∀ i ∈ s, 1 ≤ ∑ j : Fin m, if i ∈ A j then w j else 0
theorem isFractionalCover_def (s : Finset ι) (m : ℕ) (A : Fin m → Finset ι) (w : Fin m → ℝ) :
    IsFractionalCover s m A w = ((∀ j : Fin m, A j ⊆ s) ∧ (∀ j : Fin m, 0 ≤ w j ∧ w j ≤ 1) ∧
      ∀ i ∈ s, 1 ≤ ∑ j : Fin m, if i ∈ A j then w j else 0) := by rfl
@[simp] theorem isFractionalCover_iff {s : Finset ι} {m : ℕ} {A : Fin m → Finset ι}
    {w : Fin m → ℝ} : IsFractionalCover s m A w ↔ (∀ j : Fin m, A j ⊆ s) ∧
      (∀ j : Fin m, 0 ≤ w j ∧ w j ≤ 1) ∧
        ∀ i ∈ s, 1 ≤ ∑ j : Fin m, if i ∈ A j then w j else 0 := by rfl

/-- A fractional cover `(A_j, w_j)_{j < m}` of `s` is proper if each `A_j` is independent. -/
def IsProperFractionalCover (μ : Measure Ω) (X : ι → Ω → ℝ) (s : Finset ι) (m : ℕ)
    (A : Fin m → Finset ι) (w : Fin m → ℝ) : Prop :=
  IsFractionalCover s m A w ∧ ∀ j : Fin m, IsIndepVarSet μ X (A j)
theorem isProperFractionalCover_def (μ : Measure Ω) (X : ι → Ω → ℝ) (s : Finset ι) (m : ℕ)
    (A : Fin m → Finset ι) (w : Fin m → ℝ) : IsProperFractionalCover μ X s m A w =
      (IsFractionalCover s m A w ∧ ∀ j : Fin m, IsIndepVarSet μ X (A j)) := by rfl
@[simp] theorem isProperFractionalCover_iff {μ : Measure Ω} {X : ι → Ω → ℝ} {s : Finset ι}
    {m : ℕ} {A : Fin m → Finset ι} {w : Fin m → ℝ} : IsProperFractionalCover μ X s m A w ↔
      IsFractionalCover s m A w ∧ ∀ j : Fin m, IsIndepVarSet μ X (A j) := by rfl

/-- Fractional chromatic number $\chi^*(\mathscr{A})$ of `(X_i)_{i ∈ s}` over proper covers. -/
noncomputable def fracChromaticNumber (μ : Measure Ω) (X : ι → Ω → ℝ) (s : Finset ι) : ℝ :=
  sInf {W : ℝ | ∃ (m : ℕ) (A : Fin m → Finset ι) (w : Fin m → ℝ),
    IsProperFractionalCover μ X s m A w ∧ W = ∑ j : Fin m, w j}
theorem fracChromaticNumber_def (μ : Measure Ω) (X : ι → Ω → ℝ) (s : Finset ι) :
    fracChromaticNumber μ X s = sInf {W : ℝ | ∃ (m : ℕ) (A : Fin m → Finset ι) (w : Fin m → ℝ),
      IsProperFractionalCover μ X s m A w ∧ W = ∑ j : Fin m, w j} := by rfl

private lemma bddBelow_properCoverWeights (μ : Measure Ω) (X : ι → Ω → ℝ) (s : Finset ι) :
    BddBelow {W : ℝ | ∃ (m : ℕ) (A : Fin m → Finset ι) (w : Fin m → ℝ),
      IsProperFractionalCover μ X s m A w ∧ W = ∑ j : Fin m, w j} :=
  ⟨0, fun _ ⟨_, _, _, hcov, hW⟩ ↦ hW ▸ Finset.sum_nonneg fun j _ ↦ (hcov.1.2.1 j).1⟩
private lemma isProperFractionalCover_singletons (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : ι → Ω → ℝ) (s : Finset ι) :
    IsProperFractionalCover μ X s s.card (fun j ↦ {(s.equivFin.symm j).1}) (fun _ ↦ 1) := by
  rw [isProperFractionalCover_iff, isFractionalCover_iff]
  refine ⟨⟨fun j x hx ↦ Finset.mem_singleton.mp hx ▸ (s.equivFin.symm j).2,
    fun _ ↦ ⟨zero_le_one, le_rfl⟩, fun i hi ↦ ?_⟩, fun _ ↦ isIndepVarSet_singleton μ X _⟩
  let j₀ : Fin s.card := s.equivFin ⟨i, hi⟩
  have hj₀ : i ∈ ({(s.equivFin.symm j₀).1} : Finset ι) := by simp [j₀]
  simpa [hj₀] using Finset.single_le_sum
    (f := fun j : Fin s.card ↦ if i ∈ ({(s.equivFin.symm j).1} : Finset ι) then (1 : ℝ) else 0)
    (fun j _ ↦ by split_ifs <;> positivity) (Finset.mem_univ j₀)
private lemma nonempty_properCoverWeights (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : ι → Ω → ℝ) (s : Finset ι) :
    {W : ℝ | ∃ (m : ℕ) (A : Fin m → Finset ι) (w : Fin m → ℝ),
      IsProperFractionalCover μ X s m A w ∧ W = ∑ j : Fin m, w j}.Nonempty :=
  ⟨(s.card : ℝ), s.card, fun j ↦ {(s.equivFin.symm j).1}, fun _ ↦ 1,
    isProperFractionalCover_singletons μ X s, by simp⟩

/-- Any proper fractional cover `(m, A, w)` upper-bounds `fracChromaticNumber μ X s`. -/
theorem fracChromaticNumber_le_of_properCover {μ : Measure Ω} {X : ι → Ω → ℝ} {s : Finset ι}
    {m : ℕ} {A : Fin m → Finset ι} {w : Fin m → ℝ} (hcov : IsProperFractionalCover μ X s m A w) :
    fracChromaticNumber μ X s ≤ ∑ j : Fin m, w j :=
  csInf_le (bddBelow_properCoverWeights μ X s) ⟨m, A, w, hcov, rfl⟩
private lemma one_le_sum_of_isFractionalCover {s : Finset ι} (hs : s.Nonempty) {m : ℕ}
    {A : Fin m → Finset ι} {w : Fin m → ℝ} (hcov : IsFractionalCover s m A w) :
    1 ≤ ∑ j : Fin m, w j := by
  rcases hs with ⟨i₀, hi₀⟩
  exact (hcov.2.2 i₀ hi₀).trans <| Finset.sum_le_sum fun j _ ↦ by
    by_cases hj : i₀ ∈ A j <;> simp [hj, (hcov.2.1 j).1]

/-- When `s` is nonempty, `1 ≤ fracChromaticNumber μ X s`. -/
theorem one_le_fracChromaticNumber_of_nonempty (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : ι → Ω → ℝ) {s : Finset ι} (hs : s.Nonempty) : 1 ≤ fracChromaticNumber μ X s :=
  le_csInf (nonempty_properCoverWeights μ X s) fun _ ⟨_, _, _, hcov, hW⟩ ↦
    hW ▸ one_le_sum_of_isFractionalCover hs hcov.1

/-- If `X` is mutually independent and `s` is nonempty, then `fracChromaticNumber μ X s = 1`. -/
theorem fracChromaticNumber_eq_one_of_iIndepFun {μ : Measure Ω} {X : ι → Ω → ℝ}
    (h_indep : iIndepFun X μ) {s : Finset ι} (hs : s.Nonempty) :
    fracChromaticNumber μ X s = 1 := by
  have : IsProbabilityMeasure μ := h_indep.isProbabilityMeasure
  refine le_antisymm ?_ (one_le_fracChromaticNumber_of_nonempty μ X hs)
  have hunit : IsProperFractionalCover μ X s 1 (fun _ ↦ s) (fun _ ↦ 1) :=
    isProperFractionalCover_iff.mpr ⟨isFractionalCover_iff.mpr
      ⟨fun _ ↦ Subset.rfl, fun _ ↦ ⟨zero_le_one, le_rfl⟩, fun i hi ↦ by simp [hi]⟩,
      fun _ ↦ isIndepVarSet_iff.mpr (h_indep.precomp Subtype.val_injective)⟩
  simpa using fracChromaticNumber_le_of_properCover hunit

end FractionalChromatic

/-! ### 2. Janson's dependent Hoeffding inequality (`Lemma 4.6`) -/

section DependentHoeffding

variable {Ω ι : Type*} [MeasurableSpace Ω]

private lemma exactProperCover_step [DecidableEq ι] {μ : Measure Ω}
    {X : ι → Ω → ℝ} {s T : Finset ι} {i₀ : ι} (hi₀_s : i₀ ∈ s) (hi₀_T : i₀ ∉ T) {m : ℕ}
    {A : Fin m → Finset ι} {w : Fin m → ℝ} (hcov : IsProperFractionalCover μ X s m A w)
    (hexact : ∀ i ∈ T, (∑ j : Fin m, if i ∈ A j then w j else 0) = 1) :
    ∃ (m' : ℕ) (A' : Fin m' → Finset ι) (w' : Fin m' → ℝ),
      IsProperFractionalCover μ X s m' A' w' ∧ (∑ k : Fin m', w' k) = (∑ j : Fin m, w j) ∧
      ∀ i ∈ insert i₀ T, (∑ k : Fin m', if i ∈ A' k then w' k else 0) = 1 := by
  let S : ℝ := ∑ j : Fin m, if i₀ ∈ A j then w j else 0
  have h1S : 1 ≤ S := hcov.1.2.2 i₀ hi₀_s
  have hS_pos : 0 < S := lt_of_lt_of_le zero_lt_one h1S
  let A_sum : Fin m ⊕ Fin m → Finset ι := Sum.elim A (fun j ↦ (A j).erase i₀)
  let w_sum : Fin m ⊕ Fin m → ℝ := Sum.elim (fun j ↦ w j / S) (fun j ↦ w j * (1 - 1 / S))
  let e : Fin m ⊕ Fin m ≃ Fin (m + m) := finSumFinEquiv
  let A' : Fin (m + m) → Finset ι := fun k ↦ A_sum (e.symm k)
  let w' : Fin (m + m) → ℝ := fun k ↦ w_sum (e.symm k)
  have hpair_sum : ∀ j : Fin m, w j / S + w j * (1 - 1 / S) = w j := fun j ↦ by
    field_simp [hS_pos.ne']; ring
  have hcov_sum : ∀ i : ι, (∑ k : Fin (m + m), if i ∈ A' k then w' k else 0) =
      if i = i₀ then 1 else ∑ j : Fin m, if i ∈ A j then w j else 0 := fun i ↦ by
    have hsplit : (∑ k : Fin (m + m), if i ∈ A' k then w' k else 0) = ∑ j : Fin m,
        ((if i ∈ A j then w j / S else 0) +
          (if i ∈ (A j).erase i₀ then w j * (1 - 1 / S) else 0)) := by
      rw [show (∑ k : Fin (m + m), if i ∈ A' k then w' k else 0) =
        ∑ x : Fin m ⊕ Fin m, if i ∈ A_sum x then w_sum x else 0 from
        Fintype.sum_equiv e.symm _ _ fun _ ↦ rfl, Fintype.sum_sum_type, ← Finset.sum_add_distrib]
      rfl
    rw [hsplit]; by_cases hi : i = i₀
    · subst hi; simp only [↓reduceIte, Finset.notMem_erase, add_zero]
      have hdiv : (∑ j : Fin m, if i ∈ A j then w j / S else 0) = S / S := by
        dsimp only [S]; rw [Finset.sum_div]
        exact Finset.sum_congr rfl fun j _ ↦ by split_ifs <;> simp
      rw [hdiv, div_self hS_pos.ne']
    · simp only [hi, ↓reduceIte]; refine Finset.sum_congr rfl fun j _ ↦ ?_
      by_cases hj : i ∈ A j
      · simp only [Finset.mem_erase, ne_eq, hi, not_false_eq_true, hj, and_self, ↓reduceIte]
        exact hpair_sum j
      · simp [Finset.mem_erase, hj]
  refine ⟨m + m, A', w', ?_, ?_, ?_⟩
  · rw [isProperFractionalCover_iff, isFractionalCover_iff]
    refine ⟨⟨fun k ↦ ?_, fun k ↦ ?_, fun i hi ↦ ?_⟩, fun k ↦ ?_⟩
    · dsimp only [A']; rcases e.symm k with j | j
      · exact hcov.1.1 j
      · exact (Finset.erase_subset _ _).trans (hcov.1.1 j)
    · dsimp only [w']; rcases e.symm k with j | j
      · exact ⟨div_nonneg (hcov.1.2.1 j).1 hS_pos.le,
          div_le_one_of_le₀ ((hcov.1.2.1 j).2.trans h1S) hS_pos.le⟩
      · have hsub_nn : 0 ≤ 1 - 1 / S := sub_nonneg.mpr (div_le_one_of_le₀ h1S hS_pos.le)
        exact ⟨mul_nonneg (hcov.1.2.1 j).1 hsub_nn,
          (mul_le_mul_of_nonneg_left (sub_le_self 1 (by positivity)) (hcov.1.2.1 j).1).trans
            (by linarith [(hcov.1.2.1 j).2])⟩
    · rw [hcov_sum i]; by_cases h : i = i₀
      · simp [h]
      · simpa [h] using hcov.1.2.2 i hi
    · dsimp only [A']; rcases e.symm k with j | j
      · exact hcov.2 j
      · exact (hcov.2 j).mono (Finset.erase_subset _ _)
  · rw [show (∑ k : Fin (m + m), w' k) = ∑ x : Fin m ⊕ Fin m, w_sum x from
      Fintype.sum_equiv e.symm _ _ fun _ ↦ rfl, Fintype.sum_sum_type, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ hpair_sum j
  · intro i hi; rw [hcov_sum i]; rcases Finset.mem_insert.mp hi with rfl | hiT
    · simp
    · simp [show i ≠ i₀ from fun h ↦ hi₀_T (h ▸ hiT), hexact i hiT]
private lemma exists_exactProperFractionalCover [DecidableEq ι] {μ : Measure Ω}
    {X : ι → Ω → ℝ} {s : Finset ι} {m : ℕ} {A : Fin m → Finset ι}
    {w : Fin m → ℝ} (hcov : IsProperFractionalCover μ X s m A w) :
    ∃ (m' : ℕ) (A' : Fin m' → Finset ι) (w' : Fin m' → ℝ),
      IsProperFractionalCover μ X s m' A' w' ∧ (∑ k : Fin m', w' k) = (∑ j : Fin m, w j) ∧
      ∀ i ∈ s, (∑ k : Fin m', if i ∈ A' k then w' k else 0) = 1 := by
  suffices ∀ T : Finset ι, T ⊆ s → ∃ (m' : ℕ) (A' : Fin m' → Finset ι) (w' : Fin m' → ℝ),
      IsProperFractionalCover μ X s m' A' w' ∧ (∑ k : Fin m', w' k) = (∑ j : Fin m, w j) ∧
      ∀ i ∈ T, (∑ k : Fin m', if i ∈ A' k then w' k else 0) = 1 from this s Subset.rfl
  intro T; induction T using Finset.induction_on with
  | empty => exact fun _ ↦ ⟨m, A, w, hcov, rfl, fun _ h ↦ False.elim (Finset.notMem_empty _ h)⟩
  | insert i₀ T hi₀ ih =>
    intro hsub
    obtain ⟨m₁, A₁, w₁, hcov₁, hsum₁, hex₁⟩ := ih ((Finset.subset_insert i₀ T).trans hsub)
    obtain ⟨m₂, A₂, w₂, hcov₂, hsum₂, hex₂⟩ :=
      exactProperCover_step (hsub (Finset.mem_insert_self i₀ T)) hi₀ hcov₁ hex₁
    exact ⟨m₂, A₂, w₂, hcov₂, hsum₂.trans hsum₁, hex₂⟩
private lemma sum_weight_mul_subset_sum_eq [DecidableEq ι] {s : Finset ι} {m : ℕ}
    {A : Fin m → Finset ι} {w : Fin m → ℝ} (hsub : ∀ j : Fin m, A j ⊆ s)
    (hexact : ∀ i ∈ s, (∑ j : Fin m, if i ∈ A j then w j else 0) = 1) (g : ι → ℝ) :
    (∑ j : Fin m, w j * ∑ i ∈ A j, g i) = ∑ i ∈ s, g i := by
  have h1 : ∀ j : Fin m, w j * (∑ i ∈ A j, g i) =
      ∑ i ∈ s, (if i ∈ A j then w j else 0) * g i := fun j ↦ by
    calc w j * ∑ i ∈ A j, g i = ∑ i ∈ s ∩ A j, w j * g i := by
          rw [Finset.mul_sum, Finset.inter_eq_right.mpr (hsub j)]
      _ = ∑ i ∈ s, if i ∈ A j then w j * g i else 0 := (Finset.sum_ite_mem s (A j) _).symm
      _ = ∑ i ∈ s, (if i ∈ A j then w j else 0) * g i :=
          Finset.sum_congr rfl fun i _ ↦ by by_cases hi : i ∈ A j <;> simp [hi]
  simp_rw [h1]; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i hi ↦ by rw [← Finset.sum_mul, hexact i hi, one_mul]
private lemma integrable_exp_mul_finset_sum_of_subG {μ : Measure Ω} [IsProbabilityMeasure μ]
    {s : Finset ι} {Y : ι → Ω → ℝ} {c : ι → ℝ≥0}
    (hY : ∀ i ∈ s, HasSubgaussianMGF (Y i) (c i) μ) (r : ℝ) :
    Integrable (fun ω ↦ Real.exp (r * ∑ i ∈ s, Y i ω)) μ := by
  classical
  suffices ∃ C : ℝ≥0, HasSubgaussianMGF (fun ω ↦ ∑ i ∈ s, Y i ω) C μ from
    let ⟨C, hC⟩ := this; hC.integrable_exp_mul r
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | insert i₀ T hi₀ ih =>
    obtain ⟨C_T, hCT⟩ := ih (fun i hi ↦ hY i (Finset.mem_insert_of_mem hi))
    exact ⟨_, ((hY i₀ (Finset.mem_insert_self i₀ T)).add hCT).congr
      (ae_of_all μ fun ω ↦ (Finset.sum_insert (f := fun i ↦ Y i ω) hi₀).symm)⟩
private lemma integrable_and_integral_sum_fin {μ : Measure Ω} {m : ℕ} (f : Fin m → Ω → ℝ)
    (hf : ∀ k : Fin m, Integrable (f k) μ) : Integrable (fun ω ↦ ∑ k : Fin m, f k ω) μ ∧
      (∫ ω, (∑ k : Fin m, f k ω) ∂μ) = ∑ k : Fin m, ∫ ω, f k ω ∂μ := by
  induction m with
  | zero => simp
  | succ m ih =>
    obtain ⟨hint, heq⟩ := ih (fun k ↦ f k.succ) (fun k ↦ hf k.succ)
    simp_rw [Fin.sum_univ_succ]
    exact ⟨(hf 0).add hint, (integral_add (hf 0) hint).trans (by rw [heq])⟩
private lemma measureReal_sum_empty_sub_le (μ : Measure Ω) (X : ι → Ω → ℝ) {t : ℝ} (ht : 0 < t)
    (C : ℝ) : μ.real {ω | ∑ i ∈ (∅ : Finset ι), X i ω - ∑ i ∈ (∅ : Finset ι), μ[X i] ≤ -t} ≤
      Real.exp C := by
  have hempty : ({ω : Ω | ∑ i ∈ (∅ : Finset ι), X i ω - ∑ i ∈ (∅ : Finset ι), μ[X i] ≤ -t}) =
      ∅ := by
    ext ω; simp only [Finset.sum_empty, sub_self, Set.mem_ofPred_eq, Set.mem_empty_iff_false,
      iff_false]; linarith
  rw [hempty, measureReal_empty]; exact Real.exp_nonneg _
private lemma hasSubgaussianMGF_sum_of_properCover [DecidableEq ι] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {s : Finset ι} (hs : s.Nonempty) {X : ι → Ω → ℝ} {a b : ι → ℝ}
    (h_meas : ∀ i ∈ s, AEMeasurable (X i) μ)
    (h_mem : ∀ i ∈ s, ∀ᵐ ω ∂μ, X i ω ∈ Set.Icc (a i) (b i)) {m : ℕ} {A : Fin m → Finset ι}
    {w : Fin m → ℝ} (hcov : IsProperFractionalCover μ X s m A w) :
    HasSubgaussianMGF (fun ω ↦ ∑ i ∈ s, -(X i ω - μ[X i]))
      ⟨(∑ j : Fin m, w j) * (∑ i ∈ s, (b i - a i) ^ 2) / 4,
        div_nonneg (mul_nonneg (Finset.sum_nonneg fun j _ ↦ (hcov.1.2.1 j).1)
          (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)) (by norm_num)⟩ μ := by
  obtain ⟨m', A', w', hcov', hW_eq, hexact⟩ := exists_exactProperFractionalCover hcov
  set W : ℝ := ∑ j : Fin m, w j; set V : ℝ := ∑ i ∈ s, (b i - a i) ^ 2
  have hW_pos : 0 < W := lt_of_lt_of_le zero_lt_one (one_le_sum_of_isFractionalCover hs hcov.1)
  let c : ι → ℝ≥0 := fun i ↦ (‖b i - a i‖₊ / 2) ^ 2
  let Y : ι → Ω → ℝ := fun i ω ↦ -(X i ω - μ[X i])
  have hY_subG : ∀ i ∈ s, HasSubgaussianMGF (Y i) (c i) μ := fun i hi ↦
    (hasSubgaussianMGF_of_mem_Icc (h_meas i hi) (h_mem i hi)).neg
  have hc_sum : ∑ i ∈ s, (c i : ℝ) = V / 4 := by
    rw [Finset.sum_congr rfl fun i _ ↦ (by
      simp only [c, NNReal.coe_pow, NNReal.coe_div, NNReal.coe_ofNat, coe_nnNorm,
        Real.norm_eq_abs]; rw [div_pow, sq_abs]; norm_num : (c i : ℝ) = (b i - a i) ^ 2 / 4),
      ← Finset.sum_div]
  have hAk_subG : ∀ k : Fin m',
      HasSubgaussianMGF (fun ω ↦ ∑ i ∈ A' k, Y i ω) (∑ i ∈ A' k, c i) μ := fun k ↦ by
    have hindX : iIndepFun (fun x : A' k ↦ X x.1) μ := isIndepVarSet_iff.mp (hcov'.2 k)
    let g_neg : A' k → ℝ → ℝ := fun x v ↦ -(v - ∫ ω, X x.1 ω ∂μ)
    have hindY : iIndepFun (fun x : A' k ↦ Y x.1) μ := (hindX.comp g_neg
      (fun _ ↦ by fun_prop)).congr fun _ ↦ Filter.Eventually.of_forall fun _ ↦ rfl
    have hsum_coe := HasSubgaussianMGF.sum_of_iIndepFun hindY (s := Finset.univ)
      (c := fun x : A' k ↦ c x.1) (fun x _ ↦ hY_subG x.1 (hcov'.1.1 k x.2))
    rw [Finset.sum_coe_sort (A' k) c] at hsum_coe
    exact hsum_coe.congr (ae_of_all μ fun ω ↦ Finset.sum_coe_sort (A' k) (fun i ↦ Y i ω))
  refine ⟨integrable_exp_mul_finset_sum_of_subG hY_subG, fun r ↦ ?_⟩
  let D : ℝ := W * V / 4 * r ^ 2 / 2; let p : Fin m' → ℝ := fun k ↦ w' k / W
  have hp_nn : ∀ k ∈ (Finset.univ : Finset (Fin m')), 0 ≤ p k := fun k _ ↦
    div_nonneg (hcov'.1.2.1 k).1 hW_pos.le
  have hp_sum : ∑ k : Fin m', p k = 1 := by
    dsimp only [p]; rw [← Finset.sum_div, hW_eq, div_self hW_pos.ne']
  let B : Fin m' → ℝ := fun k ↦ Real.exp ((∑ i ∈ A' k, (c i : ℝ)) * (r * W) ^ 2 / 2)
  let u : Fin m' → Ω → ℝ := fun k ω ↦ Real.exp ((r * W) * ∑ i ∈ A' k, Y i ω) / B k
  have hpt : ∀ ω : Ω, Real.exp (-D) * Real.exp (r * ∑ i ∈ s, Y i ω) ≤
      ∑ k : Fin m', p k * u k ω := fun ω ↦ by
    refine le_trans (le_of_eq ?_) (Real.geom_mean_le_arith_mean_weighted Finset.univ p
      (fun k ↦ u k ω) hp_nn hp_sum (fun _ _ ↦ div_nonneg (Real.exp_nonneg _) (Real.exp_nonneg _)))
    have hprod_eq : (∏ k : Fin m', (u k ω) ^ (p k)) = Real.exp (∑ k : Fin m',
        (r * (w' k * ∑ i ∈ A' k, Y i ω) - r ^ 2 * W / 2 * (w' k * ∑ i ∈ A' k, (c i : ℝ)))) := by
      rw [Real.exp_sum]; refine (Finset.prod_congr rfl fun k _ ↦ ?_).symm
      dsimp only [u, B, p]; rw [← Real.exp_sub, ← Real.exp_mul]; congr 1; field_simp [hW_pos.ne']
    rw [hprod_eq, ← Real.exp_add]; congr 1; simp_rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [sum_weight_mul_subset_sum_eq hcov'.1.1 hexact (fun i ↦ Y i ω),
      sum_weight_mul_subset_sum_eq hcov'.1.1 hexact (fun i ↦ (c i : ℝ)), hc_sum]
    dsimp only [D]; ring
  have h_sum_int := integrable_and_integral_sum_fin (fun k ω ↦ p k * u k ω) fun k ↦
    (((hAk_subG k).integrable_exp_mul (r * W)).div_const (B k)).const_mul (p k)
  have hint_le := integral_mono
    ((integrable_exp_mul_finset_sum_of_subG hY_subG r).const_mul (Real.exp (-D))) h_sum_int.1 hpt
  rw [integral_const_mul, h_sum_int.2] at hint_le
  have hrhs_le1 : (∑ k : Fin m', ∫ ω, p k * u k ω ∂μ) ≤ 1 := by
    calc (∑ k : Fin m', ∫ ω, p k * u k ω ∂μ)
        = ∑ k : Fin m', p k * ((mgf (fun ω ↦ ∑ i ∈ A' k, Y i ω) μ (r * W)) / B k) :=
          Finset.sum_congr rfl fun k _ ↦ by
            dsimp only [u]; rw [integral_const_mul, integral_div, mgf]
      _ ≤ ∑ k : Fin m', p k * 1 := Finset.sum_le_sum fun k _ ↦
          mul_le_mul_of_nonneg_left ((div_le_one (Real.exp_pos _)).mpr <| by
            simpa [NNReal.coe_sum] using (hAk_subG k).mgf_le (r * W)) (hp_nn k (mem_univ k))
      _ = 1 := by simp [hp_sum]
  have hmul_le1 : Real.exp (-D) * mgf (fun ω ↦ ∑ i ∈ s, Y i ω) μ r ≤ 1 := by
    simpa [mgf] using hint_le.trans hrhs_le1
  have h1 := mul_le_mul_of_nonneg_left hmul_le1 (Real.exp_nonneg D)
  rwa [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul, mul_one] at h1
private lemma measure_sum_sub_le_of_properCover [DecidableEq ι] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {s : Finset ι} {X : ι → Ω → ℝ} {a b : ι → ℝ}
    (h_meas : ∀ i ∈ s, AEMeasurable (X i) μ)
    (h_mem : ∀ i ∈ s, ∀ᵐ ω ∂μ, X i ω ∈ Set.Icc (a i) (b i)) {m : ℕ} {A : Fin m → Finset ι}
    {w : Fin m → ℝ} (hcov : IsProperFractionalCover μ X s m A w) {t : ℝ} (ht : 0 < t) :
    μ.real {ω | ∑ i ∈ s, X i ω - ∑ i ∈ s, μ[X i] ≤ -t} ≤
      Real.exp (-2 * t ^ 2 / ((∑ j : Fin m, w j) * ∑ i ∈ s, (b i - a i) ^ 2)) := by
  by_cases hs : s.Nonempty
  · have htail := (hasSubgaussianMGF_sum_of_properCover hs h_meas h_mem hcov).measure_ge_le ht.le
    have hset : {ω | ∑ i ∈ s, X i ω - ∑ i ∈ s, μ[X i] ≤ -t} =
        {ω | t ≤ ∑ i ∈ s, -(X i ω - μ[X i])} := by
      ext ω; simp only [Set.mem_ofPred_eq, Finset.sum_neg_distrib, Finset.sum_sub_distrib]
      constructor <;> intro h <;> linarith
    rw [hset]; refine htail.trans_eq (congrArg Real.exp ?_)
    set U : ℝ := (∑ j : Fin m, w j) * ∑ i ∈ s, (b i - a i) ^ 2
    change -t ^ 2 / (2 * (U / 4)) = -2 * t ^ 2 / U
    by_cases hU : U = 0
    · simp [hU]
    · field_simp [hU]; ring
  · rw [Finset.not_nonempty_iff_eq_empty] at hs; subst hs
    exact measureReal_sum_empty_sub_le μ X ht _

/-- Janson's dependent Hoeffding lower-tail inequality for bounded random variables
`(X_i)_{i ∈ s}` satisfying `a_i ≤ X_i ≤ b_i` almost surely and any `t > 0`. -/
theorem dependent_hoeffding_sub_le [DecidableEq ι] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {s : Finset ι} {X : ι → Ω → ℝ} {a b : ι → ℝ} (h_meas : ∀ i ∈ s, AEMeasurable (X i) μ)
    (h_mem : ∀ i ∈ s, ∀ᵐ ω ∂μ, X i ω ∈ Set.Icc (a i) (b i)) {t : ℝ} (ht : 0 < t) :
    μ.real {ω | ∑ i ∈ s, X i ω - ∑ i ∈ s, μ[X i] ≤ -t} ≤
      Real.exp (-2 * t ^ 2 / (fracChromaticNumber μ X s * ∑ i ∈ s, (b i - a i) ^ 2)) := by
  set V : ℝ := ∑ i ∈ s, (b i - a i) ^ 2; set χ : ℝ := fracChromaticNumber μ X s
  by_cases hs : s.Nonempty
  · by_cases hV : V = 0
    · simp only [hV, mul_zero, div_zero, Real.exp_zero, measureReal_def]
      exact ENNReal.toReal_mono ENNReal.one_ne_top prob_le_one
    · have hV_pos : 0 < V := lt_of_le_of_ne (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Ne.symm hV)
      have hχ : 0 < χ := zero_lt_one.trans_le (one_le_fracChromaticNumber_of_nonempty μ X hs)
      have hseq : ∀ n : ℕ, μ.real {ω | ∑ i ∈ s, X i ω - ∑ i ∈ s, μ[X i] ≤ -t} ≤
          Real.exp (-2 * t ^ 2 / ((χ + 1 / ((n : ℝ) + 1)) * V)) := fun n ↦ by
        obtain ⟨W, ⟨m, A, w, hcov, rfl⟩, hW_lt⟩ := exists_lt_of_csInf_lt
          (nonempty_properCoverWeights μ X s)
          (lt_add_of_pos_right χ (by positivity : (0 : ℝ) < 1 / ((n : ℝ) + 1)))
        have hW_pos : 0 < ∑ j : Fin m, w j :=
          lt_of_lt_of_le zero_lt_one (one_le_sum_of_isFractionalCover hs hcov.1)
        refine (measure_sum_sub_le_of_properCover h_meas h_mem hcov ht).trans
          (Real.exp_le_exp.mpr ?_)
        have hdiv := div_le_div_of_nonneg_left (by positivity : 0 ≤ 2 * t ^ 2)
          (mul_pos hW_pos hV_pos) (mul_le_mul_of_nonneg_right hW_lt.le hV_pos.le)
        linarith [show -2 * t ^ 2 / ((∑ j : Fin m, w j) * V) =
            -(2 * t ^ 2 / ((∑ j : Fin m, w j) * V)) by ring,
          show -2 * t ^ 2 / ((χ + 1 / ((n : ℝ) + 1)) * V) =
            -(2 * t ^ 2 / ((χ + 1 / ((n : ℝ) + 1)) * V)) by ring]
      have h1 : Tendsto (fun n : ℕ ↦ (χ + 1 / ((n : ℝ) + 1)) * V) atTop (nhds (χ * V)) := by
        simpa using (tendsto_const_nhds.add tendsto_one_div_add_atTop_nhds_zero_nat).mul_const V
      exact ge_of_tendsto' (Real.continuous_exp.continuousAt.tendsto.comp
        (tendsto_const_nhds.div h1 (mul_pos hχ hV_pos).ne')) hseq
  · rw [Finset.not_nonempty_iff_eq_empty] at hs; subst hs
    exact measureReal_sum_empty_sub_le μ X ht _

/-- Specialization of `dependent_hoeffding_sub_le` to mutually independent variables `X`. -/
theorem hoeffding_sub_le_of_dependent_hoeffding {μ : Measure Ω} [IsProbabilityMeasure μ]
    {s : Finset ι} {X : ι → Ω → ℝ} {a b : ι → ℝ} (h_indep : iIndepFun X μ)
    (h_meas : ∀ i ∈ s, AEMeasurable (X i) μ)
    (h_mem : ∀ i ∈ s, ∀ᵐ ω ∂μ, X i ω ∈ Set.Icc (a i) (b i)) {t : ℝ} (ht : 0 < t) :
    μ.real {ω | ∑ i ∈ s, X i ω - ∑ i ∈ s, μ[X i] ≤ -t} ≤
      Real.exp (-2 * t ^ 2 / ∑ i ∈ s, (b i - a i) ^ 2) := by
  classical
  by_cases hs : s.Nonempty
  · simpa [fracChromaticNumber_eq_one_of_iIndepFun h_indep hs] using
      dependent_hoeffding_sub_le h_meas h_mem ht
  · rw [Finset.not_nonempty_iff_eq_empty] at hs; subst hs
    exact measureReal_sum_empty_sub_le μ X ht _

end DependentHoeffding

/-! ### 3. First-row transition probability `m_{q,k}` and run concentration (`Lemma 4.7`) -/

section FirstRowRuns

/-- Probability $m_{q,k} = 1 - \frac{1}{Q_{q,k}^2} \sum_{a \in \Sigma_q} \binom{k+q-a-2}{k-1}^2$
that two independent uniform letters in $\Phi_{q,k}$ differ in their first coordinate. -/
noncomputable def firstRowAdjNeProb (q k : ℕ) : ℝ :=
  1 - 1 / (alphabetSize q k : ℝ) ^ 2 * ∑ a : Fin q, ((k + q - a.val - 2).choose (k - 1) : ℝ) ^ 2
theorem firstRowAdjNeProb_def (q k : ℕ) : firstRowAdjNeProb q k =
    1 - 1 / (alphabetSize q k : ℝ) ^ 2 *
      ∑ a : Fin q, ((k + q - a.val - 2).choose (k - 1) : ℝ) ^ 2 := by rfl

/-- Binary specialization $m_{2,k} = \frac{2k}{(k + 1)^2}$ for `1 ≤ k`. -/
@[simp] theorem firstRowAdjNeProb_two {k : ℕ} (hk : 1 ≤ k) :
    firstRowAdjNeProb 2 k = 2 * (k : ℝ) / ((k : ℝ) + 1) ^ 2 := by
  rw [firstRowAdjNeProb_def, alphabetSize_two, Fin.sum_univ_two]
  have hc0 : (k + 2 - (0 : Fin 2).val - 2).choose (k - 1) = k := by
    have hsym := Nat.choose_symm (by omega : k - 1 ≤ k)
    rw [show k - (k - 1) = 1 by omega, Nat.choose_one_right] at hsym; simpa using hsym.symm
  have hc1 : (k + 2 - (1 : Fin 2).val - 2).choose (k - 1) = 1 := by
    rw [show k + 2 - (1 : Fin 2).val - 2 = k - 1 by simp, Nat.choose_self]
  rw [hc0, hc1]; have hk_pos : ((k : ℝ) + 1) ≠ 0 := by positivity
  push_cast; field_simp [hk_pos]; ring

/-- Number of letters $\sigma \in \Phi_{q,k}$ whose first coordinate equals `a` (`1 ≤ k`). -/
theorem card_orderedLetter_first_eq {q k : ℕ} (hk : 1 ≤ k) (a : Fin q) :
    (Finset.univ.filter fun σ : OrderedLetter q k ↦ σ.vec ⟨0, hk⟩ = a).card =
      (k + q - a.val - 2).choose (k - 1) := by
  have hqa : 1 ≤ q - a.val := by have := a.isLt; omega
  have hcard_sub : Fintype.card (OrderedLetter (q - a.val) (k - 1)) =
      (k + q - a.val - 2).choose (k - 1) := by
    rw [card_orderedLetter (q - a.val) (k - 1) hqa, alphabetSize_def,
      show k - 1 + (q - a.val) - 1 = k + q - a.val - 2 by omega]
    have hsym := Nat.choose_symm (by omega : q - a.val - 1 ≤ k + q - a.val - 2)
    rw [show k + q - a.val - 2 - (q - a.val - 1) = k - 1 by omega] at hsym; exact hsym.symm
  rw [← hcard_sub, ← Finset.card_univ]
  refine Finset.card_bij'
    (fun σ hσ ↦ ⟨fun i : Fin (k - 1) ↦ ⟨(σ.vec ⟨i.val + 1, by omega⟩).val - a.val, by
      have h0 : (σ.vec ⟨0, hk⟩).val = a.val := congrArg Fin.val (Finset.mem_filter.mp hσ).2
      have hle : (σ.vec ⟨0, hk⟩).val ≤ (σ.vec ⟨i.val + 1, by omega⟩).val :=
        σ.mono (Fin.le_def.mpr (Nat.zero_le _))
      have := (σ.vec ⟨i.val + 1, by omega⟩).isLt; omega⟩, fun i j hij ↦ by
      have hle : (σ.vec ⟨i.val + 1, by omega⟩).val ≤ (σ.vec ⟨j.val + 1, by omega⟩).val :=
        σ.mono (Fin.le_def.mpr (Nat.add_le_add_right hij 1))
      change (σ.vec ⟨i.val + 1, by omega⟩).val - a.val ≤
        (σ.vec ⟨j.val + 1, by omega⟩).val - a.val; omega⟩)
    (fun τ _ ↦ ⟨fun j : Fin k ↦ if hj : j.val = 0 then a
      else ⟨a.val + (τ.vec ⟨j.val - 1, by omega⟩).val, by
        have := (τ.vec ⟨j.val - 1, by omega⟩).isLt; omega⟩, fun j₁ j₂ hj₁₂ ↦ by
      dsimp only; split_ifs with h1 h2 h2
      · exact le_rfl
      · exact Fin.le_def.mpr (by dsimp; omega)
      · exfalso; have : j₁.val ≤ j₂.val := hj₁₂; omega
      · exact Fin.le_def.mpr (Nat.add_le_add_left
          (τ.mono (Fin.le_def.mpr (by have : j₁.val ≤ j₂.val := hj₁₂; dsimp; omega))) a.val)⟩)
    (fun _ _ ↦ Finset.mem_univ _) (fun _ _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩)
    ?_ (fun _ _ ↦ by ext i; dsimp; omega)
  intro σ hσ; have h0 := (Finset.mem_filter.mp hσ).2
  ext j; by_cases hj : j.val = 0
  · simp [show j = ⟨0, hk⟩ from Fin.ext hj, h0]
  · simp only [hj, ↓reduceDIte]
    have hle : a.val ≤ (σ.vec j).val :=
      congrArg Fin.val h0 ▸ σ.mono (Fin.le_def.mpr (Nat.zero_le _))
    rw [show (⟨j.val - 1 + 1, by omega⟩ : Fin k) = j from Fin.ext (by dsimp; omega)]; omega

private lemma card_pair_first_ne_eq {q k : ℕ} (hq : 1 ≤ q) (hk : 1 ≤ k) :
    ((Finset.univ.filter fun p : OrderedLetter q k × OrderedLetter q k ↦
      p.1.vec ⟨0, hk⟩ ≠ p.2.vec ⟨0, hk⟩).card : ℝ) =
      (alphabetSize q k : ℝ) ^ 2 * firstRowAdjNeProb q k := by
  let E : Finset (OrderedLetter q k × OrderedLetter q k) :=
    Finset.univ.filter fun p ↦ p.1.vec ⟨0, hk⟩ = p.2.vec ⟨0, hk⟩
  let N : Finset (OrderedLetter q k × OrderedLetter q k) :=
    Finset.univ.filter fun p ↦ p.1.vec ⟨0, hk⟩ ≠ p.2.vec ⟨0, hk⟩
  have htot : (E.card : ℝ) + (N.card : ℝ) = (alphabetSize q k : ℝ) ^ 2 := by
    have hnat : E.card + N.card = alphabetSize q k ^ 2 := by
      simpa [E, N, Fintype.card_prod, card_orderedLetter q k hq, sq] using
        Finset.card_filter_add_card_filter_not (s := Finset.univ)
          (p := fun p : OrderedLetter q k × OrderedLetter q k ↦
            p.1.vec ⟨0, hk⟩ = p.2.vec ⟨0, hk⟩)
    exact_mod_cast hnat
  let F (a : Fin q) : Finset (OrderedLetter q k) := Finset.univ.filter fun σ ↦ σ.vec ⟨0, hk⟩ = a
  have hE_bi : E = Finset.univ.biUnion fun a : Fin q ↦ F a ×ˢ F a := by
    ext ⟨σ, τ⟩; simp only [E, F, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
      Finset.mem_product]
    exact ⟨fun h ↦ ⟨σ.vec ⟨0, hk⟩, rfl, h.symm⟩, fun ⟨_, h1, h2⟩ ↦ h1.trans h2.symm⟩
  have hdisj : ((Finset.univ : Finset (Fin q)) : Set (Fin q)).PairwiseDisjoint
      (fun a ↦ F a ×ˢ F a) := fun a _ b _ hab ↦ Finset.disjoint_left.mpr fun ⟨σ, τ⟩ ha hb ↦
    hab (((Finset.mem_filter.mp (Finset.mem_product.mp ha).1).2).symm.trans
      (Finset.mem_filter.mp (Finset.mem_product.mp hb).1).2)
  have hE_card : E.card = ∑ a : Fin q, (k + q - a.val - 2).choose (k - 1) ^ 2 := by
    rw [hE_bi, Finset.card_biUnion hdisj]; exact Finset.sum_congr rfl fun a _ ↦ by
      rw [Finset.card_product, card_orderedLetter_first_eq hk a, sq]
  have hQ_pos : (alphabetSize q k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (alphabetSize_pos hq).ne'
  rw [show (Finset.univ.filter fun p : OrderedLetter q k × OrderedLetter q k ↦
      p.1.vec ⟨0, hk⟩ ≠ p.2.vec ⟨0, hk⟩) = N from rfl,
    show (N.card : ℝ) = (alphabetSize q k : ℝ) ^ 2 - (E.card : ℝ) by linarith, hE_card,
    firstRowAdjNeProb_def]; push_cast; field_simp [hQ_pos]
private lemma iIndepFun_finset_blocks {Ω κ ι β : Type*} [MeasurableSpace Ω] [MeasurableSpace β]
    {P : Measure Ω} [IsProbabilityMeasure P] {Z : κ → Ω → β} (hZ : ∀ k, Measurable (Z k))
    (hindep : iIndepFun Z P) (S : ι → Finset κ) (hdisj : Pairwise (Disjoint on S)) :
    iIndepFun (fun (j : ι) ω (k : S j) ↦ Z k.1 ω) P := by
  classical
  refine iIndepFun_iff_measure_inter_preimage_eq_mul.2 fun F sets hsets ↦ ?_
  induction F using Finset.induction_on with
  | empty => simp
  | insert j₀ F' hj₀ ih =>
    have hdisj_union : Disjoint (S j₀) (F'.biUnion S) := by
      rw [Finset.disjoint_biUnion_right]; exact fun j hj ↦ hdisj fun h ↦ hj₀ (h ▸ hj)
    have hind_two := hindep.indepFun_finset (S j₀) (F'.biUnion S) hdisj_union hZ
    let Φ : (F'.biUnion S → β) → ((j : F') → S j.1 → β) :=
      fun u j k ↦ u ⟨k.1, Finset.mem_biUnion.2 ⟨j.1, j.2, k.2⟩⟩
    have hΦ : Measurable Φ :=
      measurable_pi_iff.2 fun _ ↦ measurable_pi_iff.2 fun _ ↦ measurable_pi_apply _
    let E : Set ((j : F') → S j.1 → β) := Set.univ.pi fun j : F' ↦ sets j.1
    have hmul := (hind_two.comp measurable_id hΦ).measure_inter_preimage_eq_mul (sets j₀) E
      (hsets j₀ (Finset.mem_insert_self j₀ F'))
      (.univ_pi fun j ↦ hsets j.1 (Finset.mem_insert_of_mem j.2))
    have hpre : (Φ ∘ fun ω (k : F'.biUnion S) ↦ Z k.1 ω) ⁻¹' E =
        ⋂ j ∈ F', (fun ω (k : S j) ↦ Z k.1 ω) ⁻¹' sets j := by ext ω; simp [E, Φ]
    rw [Function.id_comp, hpre] at hmul; rw [Finset.set_biInter_insert, hmul,
      Finset.prod_insert hj₀, ih (fun j hj ↦ hsets j (Finset.mem_insert_of_mem hj))]
private lemma isProbabilityMeasure_uniformOrderedLetter {q k : ℕ} (hq : 1 ≤ q)
    [MeasurableSpace (OrderedLetter q k)] [MeasurableSingletonClass (OrderedLetter q k)] :
    IsProbabilityMeasure (Measure.uniformOfFinset (Finset.univ : Finset (OrderedLetter q k))) :=
  ⟨by rw [Measure.uniformOfFinset_apply]
      have hpos : (Fintype.card (OrderedLetter q k) : ℝ≥0∞) ≠ 0 := by
        rw [card_orderedLetter q k hq]; exact Nat.cast_ne_zero.mpr (alphabetSize_pos hq).ne'
      simpa using ENNReal.div_self hpos (ENNReal.natCast_ne_top _)⟩
private noncomputable abbrev unifOrderedSeq (q k n : ℕ) [MeasurableSpace (OrderedLetter q k)] :
    Measure (OrderedSeq q k n) := Measure.pi fun _ : Fin n ↦ Measure.uniformOfFinset Finset.univ
private lemma uniformOrderedSeq_real_finset {q k n : ℕ} (hq : 1 ≤ q)
    [MeasurableSpace (OrderedLetter q k)] [MeasurableSingletonClass (OrderedLetter q k)]
    (S : Finset (OrderedSeq q k n)) :
    (unifOrderedSeq q k n).real (S : Set (OrderedSeq q k n)) =
      (S.card : ℝ) / (alphabetSize q k : ℝ) ^ n := by
  have _ := isProbabilityMeasure_uniformOrderedLetter (k := k) hq
  have hsingle : ∀ c : OrderedSeq q k n,
      unifOrderedSeq q k n {c} = ((alphabetSize q k : ℝ≥0∞) ^ n)⁻¹ := fun c ↦ by
    rw [show ({c} : Set (OrderedSeq q k n)) = Set.univ.pi (fun j ↦ {c j}) by
      ext; simp [funext_iff], Measure.pi_pi]
    simp [Measure.uniformOfFinset_apply_singleton, card_orderedLetter q k hq, ENNReal.inv_pow]
  have hP_S : unifOrderedSeq q k n (S : Set (OrderedSeq q k n)) =
      (S.card : ℝ≥0∞) * ((alphabetSize q k : ℝ≥0∞) ^ n)⁻¹ := by
    rw [← sum_measure_singleton, Finset.sum_congr rfl fun c _ ↦ hsingle c, Finset.sum_const,
      nsmul_eq_mul]
  rw [measureReal_def, hP_S, ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_pow,
    ENNReal.toReal_natCast, ENNReal.toReal_natCast, div_eq_mul_inv]
private lemma uniformOrderedSeq_adj_prob_and_exp {q k n : ℕ} (hq : 1 ≤ q) (hk : 1 ≤ k)
    [MeasurableSpace (OrderedLetter q k)] [MeasurableSingletonClass (OrderedLetter q k)]
    (i : Fin (n - 1)) :
    let X : OrderedSeq q k n → ℝ := fun c ↦
      if seqRow c ⟨0, hk⟩ ⟨i.val, by omega⟩ ≠ seqRow c ⟨0, hk⟩ ⟨i.val + 1, by omega⟩ then 1 else 0
    (unifOrderedSeq q k n).real {c | X c = 1} = firstRowAdjNeProb q k ∧
      (unifOrderedSeq q k n)[X] = firstRowAdjNeProb q k := by
  let μ₀ : Measure (OrderedLetter q k) := Measure.uniformOfFinset Finset.univ
  let P : Measure (OrderedSeq q k n) := unifOrderedSeq q k n
  let X : OrderedSeq q k n → ℝ := fun c ↦
    if seqRow c ⟨0, hk⟩ ⟨i.val, by omega⟩ ≠ seqRow c ⟨0, hk⟩ ⟨i.val + 1, by omega⟩ then 1 else 0
  have _ : IsProbabilityMeasure μ₀ := isProbabilityMeasure_uniformOrderedLetter hq
  let j₁ : Fin n := ⟨i.val, by omega⟩; let j₂ : Fin n := ⟨i.val + 1, by omega⟩
  have hj_ne : j₁ ≠ j₂ := Fin.ne_of_val_ne (by dsimp [j₁, j₂]; omega)
  let φ : OrderedSeq q k n → OrderedLetter q k × OrderedLetter q k := fun c ↦ (c j₁, c j₂)
  have hφ_meas : Measurable φ := (measurable_pi_apply j₁).prodMk (measurable_pi_apply j₂)
  let hpair : OrderedLetter q k × OrderedLetter q k → ℝ := fun p ↦
    if p.1.vec ⟨0, hk⟩ ≠ p.2.vec ⟨0, hk⟩ then 1 else 0
  have hh_meas : Measurable hpair := measurable_of_countable _
  have hind := (iIndepFun_pi (μ := fun _ : Fin n ↦ μ₀) (X := fun _ x ↦ x)
    (fun _ ↦ measurable_id.aemeasurable)).indepFun hj_ne
  have hmap_φ : P.map φ = μ₀.prod μ₀ := by
    rw [indepFun_iff_map_prod_eq_prod_map_map (measurable_pi_apply j₁).aemeasurable
      (measurable_pi_apply j₂).aemeasurable] at hind
    rwa [(measurePreserving_eval (fun _ : Fin n ↦ μ₀) j₁).map_eq,
      (measurePreserving_eval (fun _ : Fin n ↦ μ₀) j₂).map_eq] at hind
  have hexp : P[X] = firstRowAdjNeProb q k := by
    have hint_eq : P[X] = ∫ p, hpair p ∂(μ₀.prod μ₀) := by
      change ∫ c, hpair (φ c) ∂P = _
      rw [← hmap_φ, integral_map_of_stronglyMeasurable hφ_meas hh_meas.stronglyMeasurable]
    rw [hint_eq, integral_fintype Integrable.of_finite]
    have hsingle_prod : ∀ p : OrderedLetter q k × OrderedLetter q k,
        (μ₀.prod μ₀).real {p} = 1 / (alphabetSize q k : ℝ) ^ 2 := fun p ↦ by
      rw [measureReal_def, show ({p} : Set _) = {p.1} ×ˢ {p.2} by ext q'; simp [Prod.ext_iff],
        Measure.prod_prod]
      simp [μ₀, Measure.uniformOfFinset_apply_singleton, card_orderedLetter q k hq, sq,
        div_eq_mul_inv]
    simp_rw [hsingle_prod, smul_eq_mul, ← Finset.mul_sum]
    have hsum_hpair : (∑ p : OrderedLetter q k × OrderedLetter q k, hpair p) =
        ((Finset.univ.filter fun p : OrderedLetter q k × OrderedLetter q k ↦
          p.1.vec ⟨0, hk⟩ ≠ p.2.vec ⟨0, hk⟩).card : ℝ) := by rw [Finset.card_filter]; simp [hpair]
    have hQ_ne : (alphabetSize q k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (alphabetSize_pos hq).ne'
    rw [hsum_hpair, card_pair_first_ne_eq hq hk]; field_simp [hQ_ne]
  have hprob_eq_exp : P.real {c | X c = 1} = P[X] := by
    have hmeas_set : MeasurableSet {c | X c = 1} := hφ_meas (hh_meas (measurableSet_singleton 1))
    have hindic : X = ({c | X c = 1} : Set (OrderedSeq q k n)).indicator (fun _ ↦ (1 : ℝ)) := by
      ext c; by_cases h : (c j₁).vec ⟨0, hk⟩ ≠ (c j₂).vec ⟨0, hk⟩ <;> simp [X, j₁, j₂, h]
    conv_rhs => rw [hindic, integral_indicator hmeas_set, integral_const, smul_eq_mul, mul_one]
    simp [measureReal_def]
  exact ⟨hprob_eq_exp.trans hexp, hexp⟩
private lemma fin2_zero_or_one (b : Fin 2) : b = 0 ∨ b = 1 := by fin_cases b <;> simp

/-- Non-independence of adjacent first-row transition indicators at `q = 2`, `2 ≤ k`, `3 ≤ n`:
the joint probability is $\frac{k}{(k + 1)^2} \ne \frac{4k^2}{(k + 1)^4} = m_{2,k}^2$. -/
theorem adj_firstRow_indicator_not_indepFun_two {k n : ℕ} (hk : 2 ≤ k) (hn : 3 ≤ n) :
    let _ : MeasurableSpace (OrderedLetter 2 k) := ⊤
    let μ₀ : Measure (OrderedLetter 2 k) := Measure.uniformOfFinset Finset.univ
    let P : Measure (OrderedSeq 2 k n) := Measure.pi (fun _ : Fin n ↦ μ₀)
    let X : Fin (n - 1) → OrderedSeq 2 k n → ℝ := fun i c ↦
      if seqRow c ⟨0, by omega⟩ ⟨i.val, by omega⟩ ≠
          seqRow c ⟨0, by omega⟩ ⟨i.val + 1, by omega⟩ then 1 else 0
    P.real {c | X ⟨0, by omega⟩ c = 1 ∧ X ⟨1, by omega⟩ c = 1} = (k : ℝ) / ((k : ℝ) + 1) ^ 2 ∧
      P.real {c | X ⟨0, by omega⟩ c = 1 ∧ X ⟨1, by omega⟩ c = 1} ≠
        P.real {c | X ⟨0, by omega⟩ c = 1} * P.real {c | X ⟨1, by omega⟩ c = 1} ∧
      ¬ IndepFun (X ⟨0, by omega⟩) (X ⟨1, by omega⟩) P := by
  dsimp only; let _ : MeasurableSpace (OrderedLetter 2 k) := ⊤
  have _ : MeasurableSingletonClass (OrderedLetter 2 k) := ⟨fun _ ↦ trivial⟩
  set P : Measure (OrderedSeq 2 k n) := unifOrderedSeq 2 k n
  set X : Fin (n - 1) → OrderedSeq 2 k n → ℝ := fun i c ↦
    if seqRow c ⟨0, by omega⟩ ⟨i.val, by omega⟩ ≠
        seqRow c ⟨0, by omega⟩ ⟨i.val + 1, by omega⟩ then 1 else 0
  have hQ : Fintype.card (OrderedLetter 2 k) = k + 1 := by
    rw [card_orderedLetter 2 k (by decide), alphabetSize_two]
  let F₀ : Finset (OrderedLetter 2 k) := Finset.univ.filter fun σ ↦ σ.vec ⟨0, by omega⟩ = 0
  let F₁ : Finset (OrderedLetter 2 k) := Finset.univ.filter fun σ ↦ σ.vec ⟨0, by omega⟩ = 1
  have hF₀ : F₀.card = k := by
    have hsym := Nat.choose_symm (by omega : k - 1 ≤ k)
    rw [show k - (k - 1) = 1 by omega, Nat.choose_one_right] at hsym
    exact (card_orderedLetter_first_eq (by omega) (0 : Fin 2)).trans (by simpa using hsym.symm)
  have hF₁ : F₁.card = 1 := (card_orderedLetter_first_eq (by omega) (1 : Fin 2)).trans (by simp)
  have hjoint : P.real {c | X ⟨0, by omega⟩ c = 1 ∧ X ⟨1, by omega⟩ c = 1} =
      (k : ℝ) / ((k : ℝ) + 1) ^ 2 := by
    let pat (G₀ G₁ G₂ : Finset (OrderedLetter 2 k)) : Finset (OrderedSeq 2 k n) :=
      Fintype.piFinset fun j : Fin n ↦
        if j.val = 0 then G₀ else if j.val = 1 then G₁ else if j.val = 2 then G₂ else Finset.univ
    have hmem_pat : ∀ G₀ G₁ G₂ c, c ∈ pat G₀ G₁ G₂ ↔
        c ⟨0, by omega⟩ ∈ G₀ ∧ c ⟨1, by omega⟩ ∈ G₁ ∧ c ⟨2, by omega⟩ ∈ G₂ := fun G₀ G₁ G₂ c ↦ by
      simp only [pat, Fintype.mem_piFinset]
      refine ⟨fun hall ↦ ⟨by simpa using hall ⟨0, by omega⟩, by simpa using hall ⟨1, by omega⟩,
        by simpa using hall ⟨2, by omega⟩⟩, fun ⟨h0, h1, h2⟩ j ↦ ?_⟩
      split_ifs with hj0 hj1 hj2
      · exact (Fin.ext hj0 : j = ⟨0, by omega⟩) ▸ h0
      · exact (Fin.ext hj1 : j = ⟨1, by omega⟩) ▸ h1
      · exact (Fin.ext hj2 : j = ⟨2, by omega⟩) ▸ h2
      · exact Finset.mem_univ _
    have hcard_pat : ∀ G₀ G₁ G₂, (pat G₀ G₁ G₂).card =
        G₀.card * G₁.card * G₂.card * (k + 1) ^ (n - 3) := fun G₀ G₁ G₂ ↦ by
      dsimp only [pat]; rw [Fintype.card_piFinset]
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
      rw [Fin.prod_univ_succ, Fin.prod_univ_succ, Fin.prod_univ_succ]
      simp only [Fin.val_zero, ↓reduceIte, Fin.val_succ, zero_add, Nat.reduceEqDiff,
        Nat.add_eq_zero_iff, one_ne_zero, and_false, Nat.add_eq_right, Finset.prod_const,
        Finset.card_univ, Fintype.card_fin, hQ, Nat.add_sub_cancel]; ring
    have hdisj_S : Disjoint (pat F₀ F₁ F₀) (pat F₁ F₀ F₁) :=
      Finset.disjoint_left.mpr fun c hc0 hc1 ↦ absurd
        (((Finset.mem_filter.mp ((hmem_pat F₀ F₁ F₀ c).mp hc0).1).2).symm.trans
          (Finset.mem_filter.mp ((hmem_pat F₁ F₀ F₁ c).mp hc1).1).2) (by decide)
    have hset_S : {c : OrderedSeq 2 k n | X ⟨0, by omega⟩ c = 1 ∧ X ⟨1, by omega⟩ c = 1} =
        ((pat F₀ F₁ F₀ ∪ pat F₁ F₀ F₁ : Finset (OrderedSeq 2 k n)) : Set (OrderedSeq 2 k n)) := by
      ext c; simp only [Set.mem_ofPred_eq, Finset.coe_union, Set.mem_union, Finset.mem_coe,
        hmem_pat, F₀, F₁, Finset.mem_filter, Finset.mem_univ, true_and, X, seqRow_apply]
      rcases fin2_zero_or_one ((c ⟨0, by omega⟩).vec ⟨0, by omega⟩) with h0 | h0 <;>
        rcases fin2_zero_or_one ((c ⟨1, by omega⟩).vec ⟨0, by omega⟩) with h1 | h1 <;>
        rcases fin2_zero_or_one ((c ⟨2, by omega⟩).vec ⟨0, by omega⟩) with h2 | h2 <;>
        simp [h0, h1, h2]
    rw [hset_S, uniformOrderedSeq_real_finset (by decide : 1 ≤ 2) (pat F₀ F₁ F₀ ∪ pat F₁ F₀ F₁),
      alphabetSize_two, Finset.card_union_of_disjoint hdisj_S, hcard_pat F₀ F₁ F₀,
      hcard_pat F₁ F₀ F₁, hF₀, hF₁]
    have hk1 : ((k : ℝ) + 1) ≠ 0 := by positivity
    have hpow_ne : ((k : ℝ) + 1) ^ (n - 3) ≠ 0 := pow_ne_zero _ hk1
    rw [show ((k + 1 : ℕ) : ℝ) ^ n = ((k : ℝ) + 1) ^ (n - 3) * ((k : ℝ) + 1) ^ 3 by
      push_cast; rw [← pow_add, show n - 3 + 3 = n by omega]]
    push_cast; field_simp [hk1, hpow_ne]
  have hm0 := (uniformOrderedSeq_adj_prob_and_exp (q := 2) (k := k) (n := n) (by decide)
    (by omega) ⟨0, by omega⟩).1.trans (firstRowAdjNeProb_two (by omega))
  have hm1 := (uniformOrderedSeq_adj_prob_and_exp (q := 2) (k := k) (n := n) (by decide)
    (by omega) ⟨1, by omega⟩).1.trans (firstRowAdjNeProb_two (by omega))
  have hne_prod : P.real {c | X ⟨0, by omega⟩ c = 1 ∧ X ⟨1, by omega⟩ c = 1} ≠
      P.real {c | X ⟨0, by omega⟩ c = 1} * P.real {c | X ⟨1, by omega⟩ c = 1} := by
    rw [hjoint, hm0, hm1]; intro heq; have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hdiff : (k : ℝ) / ((k : ℝ) + 1) ^ 2 -
        (2 * (k : ℝ) / ((k : ℝ) + 1) ^ 2) * (2 * (k : ℝ) / ((k : ℝ) + 1) ^ 2) =
        (k : ℝ) * ((k : ℝ) - 1) ^ 2 / ((k : ℝ) + 1) ^ 4 := by field_simp [hk1.ne']; ring
    have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have : 0 < (k : ℝ) * ((k : ℝ) - 1) ^ 2 / ((k : ℝ) + 1) ^ 4 :=
      div_pos (mul_pos (by linarith) (sq_pos_of_pos (by linarith))) (by positivity)
    linarith
  refine ⟨hjoint, hne_prod, fun hind ↦ hne_prod ?_⟩
  have hmul := hind.measure_inter_preimage_eq_mul ({1} : Set ℝ) ({1} : Set ℝ)
    (measurableSet_singleton 1) (measurableSet_singleton 1)
  change P {c | X ⟨0, by omega⟩ c = 1 ∧ X ⟨1, by omega⟩ c = 1} =
    P {c | X ⟨0, by omega⟩ c = 1} * P {c | X ⟨1, by omega⟩ c = 1} at hmul
  rw [measureReal_def, measureReal_def, measureReal_def, hmul, ENNReal.toReal_mul]

/-- Bound on the number of $\mathbf{c} \in \Phi_{q,k}^n$ (`2 ≤ q`, `2 ≤ k`, `1 ≤ n`, `0 < t`)
whose first row $\mathbf{c}_1$ has fewer than $(n-1) m_{q,k} + 1 - \sqrt{t(n-1)\ln n}$ runs. -/
theorem card_numRuns_firstRow_lt_le {q k n : ℕ} (hq : 2 ≤ q) (hk : 2 ≤ k) (hn : 1 ≤ n)
    {t : ℝ} (ht : 0 < t) :
    ((Finset.univ.filter fun c : OrderedSeq q k n ↦
      ((List.ofFn (seqRow c ⟨0, by omega⟩)).numRuns : ℝ) < ((n : ℝ) - 1) * firstRowAdjNeProb q k +
        1 - Real.sqrt (t * ((n : ℝ) - 1) * Real.log (n : ℝ))).card : ℝ) ≤
      (alphabetSize q k : ℝ) ^ n / (n : ℝ) ^ t := by
  by_cases hn1 : n = 1
  · subst hn1; rw [Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun c _ ↦ ?_)]
    · rw [Nat.cast_zero]; positivity
    · simp only [Nat.cast_one, sub_self, zero_mul, Real.log_one, mul_zero, Real.sqrt_zero,
        zero_add, sub_zero, not_lt]
      exact_mod_cast one_le_numRuns_ofFn le_rfl (seqRow c ⟨0, by omega⟩)
  have hn2 : 2 ≤ n := by omega
  let _ : MeasurableSpace (OrderedLetter q k) := ⊤
  have _ : MeasurableSingletonClass (OrderedLetter q k) := ⟨fun _ ↦ trivial⟩
  have _ := isProbabilityMeasure_uniformOrderedLetter (q := q) (k := k) (by omega)
  let P : Measure (OrderedSeq q k n) := unifOrderedSeq q k n
  let X : Fin (n - 1) → OrderedSeq q k n → ℝ := fun i c ↦
    if seqRow c ⟨0, by omega⟩ ⟨i.val, by omega⟩ ≠
        seqRow c ⟨0, by omega⟩ ⟨i.val + 1, by omega⟩ then 1 else 0
  have hX_meas : ∀ i ∈ (Finset.univ : Finset (Fin (n - 1))), AEMeasurable (X i) P := fun _ _ ↦
    (measurable_of_countable _).aemeasurable
  have hX_mem : ∀ i ∈ (Finset.univ : Finset (Fin (n - 1))),
      ∀ᵐ c ∂P, X i c ∈ Set.Icc (0 : ℝ) 1 := fun i _ ↦ ae_of_all P fun c ↦ by
    by_cases h : (c ⟨i.val, by omega⟩).vec ⟨0, by omega⟩ ≠
      (c ⟨i.val + 1, by omega⟩).vec ⟨0, by omega⟩ <;> simp [X, h]
  have hZ_indep : iIndepFun (fun j : Fin n ↦ fun c : OrderedSeq q k n ↦ c j) P :=
    iIndepFun_pi (fun _ ↦ measurable_id.aemeasurable)
  have h_spaced_indep : ∀ A : Finset (Fin (n - 1)),
      (∀ i ∈ A, ∀ j ∈ A, i ≠ j → i.val + 1 < j.val ∨ j.val + 1 < i.val) →
      IsIndepVarSet P X A := fun A hsep ↦ by
    rw [isIndepVarSet_iff]
    let blk : A → Finset (Fin n) := fun a ↦ {⟨a.1.val, by omega⟩, ⟨a.1.val + 1, by omega⟩}
    have hdisj : Pairwise (Disjoint on blk) := fun a b hab ↦ Finset.disjoint_left.mpr
      fun x hxa hxb ↦ by
        have hgap := hsep a.1 a.2 b.1 b.2 (fun h ↦ hab (Subtype.ext h))
        simp only [blk, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff] at hxa hxb; omega
    let g : (a : A) → (blk a → OrderedLetter q k) → ℝ := fun a u ↦
      if (u ⟨⟨a.1.val, by omega⟩, by simp [blk]⟩).vec ⟨0, by omega⟩ ≠
          (u ⟨⟨a.1.val + 1, by omega⟩, by simp [blk]⟩).vec ⟨0, by omega⟩ then 1 else 0
    exact (iIndepFun_finset_blocks (fun j ↦ measurable_pi_apply j) hZ_indep blk hdisj).comp g
      (fun _ ↦ measurable_of_countable _)
  let I_even : Finset (Fin (n - 1)) := Finset.univ.filter fun i ↦ i.val % 2 = 0
  let I_odd : Finset (Fin (n - 1)) := Finset.univ.filter fun i ↦ i.val % 2 = 1
  have hcov_two : IsProperFractionalCover P X Finset.univ 2
      (fun r : Fin 2 ↦ if r.val = 0 then I_even else I_odd) (fun _ ↦ 1) := by
    rw [isProperFractionalCover_iff, isFractionalCover_iff]
    refine ⟨⟨fun _ ↦ subset_univ _, fun _ ↦ ⟨zero_le_one, le_rfl⟩, fun i _ ↦ ?_⟩, fun r ↦ ?_⟩
    · rw [Fin.sum_univ_two]; by_cases hpar : i.val % 2 = 0
      · simp only [Fin.val_zero, ↓reduceIte, Fin.val_one, one_ne_zero, I_even, Finset.mem_filter,
          Finset.mem_univ, hpar, and_self]; split_ifs <;> linarith
      · simp [I_even, I_odd, show i.val % 2 = 1 by omega]
    · fin_cases r <;> dsimp <;> refine h_spaced_indep _ fun i hi j hj hij ↦ ?_ <;>
        (have := (Finset.mem_filter.mp hi).2; have := (Finset.mem_filter.mp hj).2
         have := Fin.val_ne_of_ne hij; omega)
  have hchi_le : fracChromaticNumber P X Finset.univ ≤ 2 := by
    simpa [Fin.sum_univ_two] using fracChromaticNumber_le_of_properCover hcov_two
  have hchi_pos : 0 < fracChromaticNumber P X Finset.univ := lt_of_lt_of_le zero_lt_one
    (one_le_fracChromaticNumber_of_nonempty P X ⟨⟨0, by omega⟩, Finset.mem_univ _⟩)
  have h_exp_i : ∀ i : Fin (n - 1), P[X i] = firstRowAdjNeProb q k := fun i ↦
    (uniformOrderedSeq_adj_prob_and_exp (q := q) (k := k) (by omega) (by omega) i).2
  have h_sum_exp : ∑ i : Fin (n - 1), P[X i] = ((n : ℝ) - 1) * firstRowAdjNeProb q k := by
    simp_rw [h_exp_i, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      Nat.cast_sub hn, Nat.cast_one]
  let u : ℝ := Real.sqrt (t * ((n : ℝ) - 1) * Real.log (n : ℝ))
  have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast hn2)
  have hn1_pos : 0 < (n : ℝ) - 1 := by linarith [show (2 : ℝ) ≤ (n : ℝ) by exact_mod_cast hn2]
  have h_janson := dependent_hoeffding_sub_le (s := Finset.univ) hX_meas hX_mem
    (Real.sqrt_pos.mpr (by positivity) : 0 < u)
  let S : Finset (OrderedSeq q k n) := Finset.univ.filter fun c : OrderedSeq q k n ↦
    ((List.ofFn (seqRow c ⟨0, by omega⟩)).numRuns : ℝ) <
      ((n : ℝ) - 1) * firstRowAdjNeProb q k + 1 - u
  have hS_sub : (S : Set (OrderedSeq q k n)) ⊆
      {c : OrderedSeq q k n | ∑ i : Fin (n - 1), X i c - ∑ i : Fin (n - 1), P[X i] ≤ -u} := by
    intro c hc
    have hruns : ((List.ofFn (seqRow c ⟨0, by omega⟩)).numRuns : ℝ) = 1 + ∑ i, X i c := by
      rw [numRuns_ofFn_eq_one_add_card_adj_ne hn, Finset.card_filter]; push_cast; simp [X]
    rw [Set.mem_ofPred_eq, h_sum_exp]; linarith [(Finset.mem_filter.mp hc).2]
  have hexp_le : Real.exp (-2 * u ^ 2 / (fracChromaticNumber P X Finset.univ *
        ∑ _i : Fin (n - 1), ((1 : ℝ) - 0) ^ 2)) ≤ 1 / (n : ℝ) ^ t := by
    rw [show ∑ _i : Fin (n - 1), ((1 : ℝ) - 0) ^ 2 = (n : ℝ) - 1 by
      simp [Finset.sum_const, nsmul_eq_mul, Nat.cast_sub hn]]
    have hu2 : u ^ 2 = t * ((n : ℝ) - 1) * Real.log (n : ℝ) := Real.sq_sqrt (by positivity)
    have hdiv_ge := div_le_div_of_nonneg_left (by positivity : 0 ≤ 2 * u ^ 2)
      (mul_pos hchi_pos hn1_pos) (mul_le_mul_of_nonneg_right hchi_le hn1_pos.le)
    have h1 : 2 * u ^ 2 / (2 * ((n : ℝ) - 1)) = t * Real.log (n : ℝ) := by
      rw [hu2]; field_simp [hn1_pos.ne']
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    calc Real.exp (-2 * u ^ 2 / (fracChromaticNumber P X Finset.univ * ((n : ℝ) - 1)))
        ≤ Real.exp (Real.log (n : ℝ) * (-t)) := Real.exp_le_exp.mpr <| by
          linarith [show -2 * u ^ 2 / (fracChromaticNumber P X Finset.univ * ((n : ℝ) - 1)) =
            -(2 * u ^ 2 / (fracChromaticNumber P X Finset.univ * ((n : ℝ) - 1))) by ring,
            show Real.log (n : ℝ) * (-t) = -(t * Real.log (n : ℝ)) by ring]
      _ = 1 / (n : ℝ) ^ t := by
          rw [← Real.rpow_def_of_pos hn_pos (-t), Real.rpow_neg hn_pos.le, one_div]
  have hQ_pos : (0 : ℝ) < (alphabetSize q k : ℝ) ^ n :=
    pow_pos (Nat.cast_pos.mpr (alphabetSize_pos (by omega))) n
  have hcomb : (S.card : ℝ) / (alphabetSize q k : ℝ) ^ n ≤ 1 / (n : ℝ) ^ t := by
    rw [← uniformOrderedSeq_real_finset (by omega : 1 ≤ q) S]
    exact (measureReal_mono hS_sub).trans (h_janson.trans hexp_le)
  have hmul := mul_le_mul_of_nonneg_right hcomb hQ_pos.le
  rwa [div_mul_cancel₀ _ hQ_pos.ne', one_div_mul_eq_div] at hmul

/-- Natural-exponent specialization of `card_numRuns_firstRow_lt_le` for `1 ≤ m`. -/
theorem card_numRuns_firstRow_lt_le_nat {q k n m : ℕ} (hq : 2 ≤ q) (hk : 2 ≤ k) (hn : 1 ≤ n)
    (hm : 1 ≤ m) :
    ((Finset.univ.filter fun c : OrderedSeq q k n ↦
      ((List.ofFn (seqRow c ⟨0, by omega⟩)).numRuns : ℝ) < ((n : ℝ) - 1) * firstRowAdjNeProb q k +
        1 - Real.sqrt ((m : ℝ) * ((n : ℝ) - 1) * Real.log (n : ℝ))).card : ℝ) ≤
      (alphabetSize q k : ℝ) ^ n / (n : ℝ) ^ m := by
  simpa [Real.rpow_natCast] using card_numRuns_firstRow_lt_le hq hk hn (Nat.cast_pos.mpr hm)

end FirstRowRuns

/-! ### 4. Asymptotic upper bound for binary deletion codes (`Theorem 4.5`) and Remark -/

section AsymptoticBoundAndRemark

private lemma card_delTupleBall_firstDelVec_eq_numRuns {q k n : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n)
    (s : OrderedSeq q k n) :
    (delTupleBall (firstDelVec k) s).card = (List.ofFn (seqRow s ⟨0, hk⟩)).numRuns := by
  rw [card_delTupleBall_eq]
  have h0 : (delBall (firstDelVec k ⟨0, hk⟩) (seqRow s ⟨0, hk⟩)).card =
      (List.ofFn (seqRow s ⟨0, hk⟩)).numRuns := by
    simpa using card_delBall_one_eq_numRuns hn (seqRow s ⟨0, hk⟩)
  have hrest : ∀ i : Fin k, i ≠ ⟨0, hk⟩ → (delBall (firstDelVec k i) (seqRow s i)).card = 1 :=
    fun i hi ↦ by
      rw [show firstDelVec k i = 0 by simp [show i.val ≠ 0 from fun hv ↦ hi (Fin.ext hv)],
        show delBall 0 (seqRow s i) = {seqRow s i} by
          ext y; rw [mem_delBall_iff, isSubseqOf_same_length_iff, Finset.mem_singleton],
        Finset.card_singleton]
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ ⟨0, hk⟩), h0,
    Finset.prod_eq_one (fun i hi ↦ hrest i (Finset.mem_erase.mp hi).1), mul_one]

/-- Asymptotic upper bound $A_{2,k}^D(n; (1, 0, \dots, 0)) \le \frac{(k + 1)^2}{2k} \cdot
\frac{|\mathcal{V}_{2,k,n}|}{n} (1 + o(1))$ for `2 ≤ k`. -/
theorem maxDelCodeCard_two_asymptotic_le {k : ℕ} (hk : 2 ≤ k) :
    ∃ δ : ℕ → ℝ, Tendsto δ atTop (nhds 0) ∧ ∀ᶠ n in atTop,
      (maxDelCodeCard 2 k n (firstDelVec k) : ℝ) ≤ ((k : ℝ) + 1) ^ 2 / (2 * (k : ℝ)) *
        ((delOutputSpace 2 k n).card : ℝ) / (n : ℝ) * (1 + δ n) := by
  let m₂ : ℝ := 2 * (k : ℝ) / ((k : ℝ) + 1) ^ 2; let K : ℝ := ((k : ℝ) + 1) ^ 2 / (2 * (k : ℝ))
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  have hm₂_pos : 0 < m₂ := by positivity
  have hK_pos : 0 < K := by positivity
  let n₀ (n : ℕ) : ℝ := ((n : ℝ) - 1) * m₂ + 1 - Real.sqrt (2 * ((n : ℝ) - 1) * Real.log (n : ℝ))
  have hsqrt_lim : Tendsto (fun n : ℕ ↦
      Real.sqrt (2 * ((n : ℝ) - 1) * Real.log (n : ℝ)) / (n : ℝ)) atTop (nhds 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (tendsto_sqrt_mul_log_div (by positivity : (0 : ℝ) ≤ 2)) ?_ ?_
    · filter_upwards [eventually_ge_atTop 1] with n _; positivity
    · filter_upwards [eventually_ge_atTop 1] with n hn
      have hn_nn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn)
      exact div_le_div_of_nonneg_right (Real.sqrt_le_sqrt (by nlinarith)) hn_nn
  have hn₀_div : Tendsto (fun n : ℕ ↦ n₀ n / (n : ℝ)) atTop (nhds m₂) := by
    have hinv : Tendsto (fun n : ℕ ↦ (1 : ℝ) / (n : ℝ)) atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    refine (?_ : Tendsto (fun n : ℕ ↦ ((1 : ℝ) - 1 / (n : ℝ)) * m₂ + 1 / (n : ℝ) -
        Real.sqrt (2 * ((n : ℝ) - 1) * Real.log (n : ℝ)) / (n : ℝ)) atTop (nhds m₂)).congr' ?_
    · simpa using
        ((((tendsto_const_nhds (x := (1 : ℝ))).sub hinv).mul_const m₂).add hinv).sub hsqrt_lim
    · filter_upwards [eventually_ge_atTop 1] with n hn
      dsimp only [n₀]; field_simp [(Nat.cast_pos.mpr hn : (0 : ℝ) < n).ne']
  have hn₀_pos : ∀ᶠ n in atTop, 0 < n₀ n := by
    filter_upwards [hn₀_div.eventually (eventually_gt_nhds hm₂_pos), eventually_ge_atTop 1]
      with n hdiv hn1
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
    simpa [div_mul_cancel₀ _ hn_pos.ne'] using mul_pos hdiv hn_pos
  have hrat_lim : Tendsto (fun n : ℕ ↦ (n : ℝ) / n₀ n) atTop (nhds K) := by
    have hinv := hn₀_div.inv₀ hm₂_pos.ne'
    rw [show m₂⁻¹ = K by dsimp only [m₂, K]; field_simp [hk_pos.ne']] at hinv
    exact hinv.congr' (by filter_upwards [eventually_ge_atTop 1] with n _; simp [inv_div])
  let δ (n : ℕ) : ℝ := ((n : ℝ) / n₀ n) / K - 1 + (2 * (k : ℝ)) / ((n : ℝ) * ((n : ℝ) - 1))
  refine ⟨δ, ?_, ?_⟩
  · have h1 : Tendsto (fun n : ℕ ↦ ((n : ℝ) / n₀ n) / K - 1) atTop (nhds 0) := by
      simpa [div_self hK_pos.ne'] using (hrat_lim.div_const K).sub_const 1
    have h2 : Tendsto (fun n : ℕ ↦ (2 * (k : ℝ)) / ((n : ℝ) * ((n : ℝ) - 1))) atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop <| Filter.Tendsto.atTop_mul_atTop₀ tendsto_natCast_atTop_atTop
        (tendsto_atTop_add_const_right atTop (-1 : ℝ) tendsto_natCast_atTop_atTop)
    simpa [δ] using h1.add h2
  · filter_upwards [eventually_ge_atTop 2, hn₀_pos] with n hn2 hn₀_n
    obtain ⟨C, hC, hC_card⟩ := exists_card_eq_maxDelCodeCard 2 k n (firstDelVec k)
    let C₁ := C.filter fun c ↦ n₀ n ≤ ((List.ofFn (seqRow c ⟨0, by omega⟩)).numRuns : ℝ)
    let C₂ := C \ C₁
    have hsplit : C.card = C₁.card + C₂.card :=
      (Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ C)).symm.trans (add_comm _ _)
    have hC₁_le : (C₁.card : ℝ) ≤ ((delOutputSpace 2 k n).card : ℝ) / n₀ n := by
      have hdisj_C := isDelCDCC_iff_pairwiseDisjoint.mp hC
      have hdisj_C₁ : (C₁ : Set (OrderedSeq 2 k n)).PairwiseDisjoint
          (delTupleBall (firstDelVec k)) := fun _ hc₁ _ hc₂ hne ↦
        hdisj_C (Finset.filter_subset _ C hc₁) (Finset.filter_subset _ C hc₂) hne
      refine (le_div_iff₀ hn₀_n).mpr ?_
      calc (C₁.card : ℝ) * n₀ n = ∑ _c ∈ C₁, n₀ n := by simp [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ c ∈ C₁, ((delTupleBall (firstDelVec k) c).card : ℝ) := Finset.sum_le_sum fun c hc ↦
            by rw [card_delTupleBall_firstDelVec_eq_numRuns (by omega) (by omega)]
               exact (Finset.mem_filter.mp hc).2
        _ = (((C₁.biUnion (delTupleBall (firstDelVec k))).card : ℕ) : ℝ) := by
            rw [Finset.card_biUnion hdisj_C₁]; push_cast; rfl
        _ ≤ ((delOutputSpace 2 k n).card : ℝ) := Nat.cast_le.mpr <| Finset.card_le_card fun v hv ↦
            let ⟨c, _, hvc⟩ := Finset.mem_biUnion.mp hv; mem_delOutputSpace_iff.mpr ⟨c, hvc⟩
    have hC₂_le : (C₂.card : ℝ) ≤ ((k : ℝ) + 1) ^ n / (n : ℝ) ^ 2 := by
      have hsub : C₂ ⊆ Finset.univ.filter fun c : OrderedSeq 2 k n ↦
          ((List.ofFn (seqRow c ⟨0, by omega⟩)).numRuns : ℝ) < ((n : ℝ) - 1) *
            firstRowAdjNeProb 2 k + 1 - Real.sqrt ((2 : ℕ) * ((n : ℝ) - 1) * Real.log (n : ℝ)) :=
        fun c hc ↦ by
          have hnot := (Finset.mem_sdiff.mp hc).2
          simp only [C₁, Finset.mem_filter, (Finset.mem_sdiff.mp hc).1, true_and, not_le] at hnot
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          rw [firstRowAdjNeProb_two (by omega : 1 ≤ k)]; simpa [n₀, m₂] using hnot
      have hlem := card_numRuns_firstRow_lt_le_nat (q := 2) (k := k) (n := n) (m := 2)
        le_rfl hk (by omega) (by omega)
      exact (Nat.cast_le.mpr (Finset.card_le_card hsub)).trans
        (by simpa [alphabetSize_two] using hlem)
    have hle_nat : (k + 1) ^ n * (n - 1) ≤ (k + 1) ^ 2 * (delOutputSpace 2 k n).card := by
      have hV_nat : (k + 1) ^ (n - 2) * (n - 1) ≤ (delOutputSpace 2 k n).card := by
        rw [card_delOutputSpace_two (by omega) (by omega)]
        exact (Nat.le_mul_of_pos_left _ (by omega : 0 < k - 1) |>
          fun h ↦ Nat.mul_le_mul_right (n - 1) h).trans (Nat.le_add_left _ _)
      rw [show (k + 1) ^ n * (n - 1) = (k + 1) ^ 2 * ((k + 1) ^ (n - 2) * (n - 1)) by
        rw [← mul_assoc, ← pow_add, show 2 + (n - 2) = n by omega]]
      exact Nat.mul_le_mul_left _ hV_nat
    have hV_ge : ((k : ℝ) + 1) ^ n * ((n : ℝ) - 1) ≤
        ((k : ℝ) + 1) ^ 2 * ((delOutputSpace 2 k n).card : ℝ) := by
      simpa [Nat.cast_sub (by omega : 1 ≤ n)] using (Nat.cast_le (α := ℝ)).mpr hle_nat
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have hn1_pos : 0 < (n : ℝ) - 1 := by linarith [show (2 : ℝ) ≤ (n : ℝ) by exact_mod_cast hn2]
    have hC₂_V : ((k : ℝ) + 1) ^ n / (n : ℝ) ^ 2 ≤ ((k : ℝ) + 1) ^ 2 /
        ((n : ℝ) * ((n : ℝ) - 1)) * (((delOutputSpace 2 k n).card : ℝ) / (n : ℝ)) := by
      rw [div_le_iff₀ (pow_pos hn_pos 2), show ((k : ℝ) + 1) ^ 2 / ((n : ℝ) * ((n : ℝ) - 1)) *
        (((delOutputSpace 2 k n).card : ℝ) / (n : ℝ)) * (n : ℝ) ^ 2 =
        (((k : ℝ) + 1) ^ 2 * ((delOutputSpace 2 k n).card : ℝ)) / ((n : ℝ) - 1) by
          field_simp [hn_pos.ne', hn1_pos.ne'], le_div_iff₀ hn1_pos]; exact hV_ge
    rw [← hC_card, hsplit, Nat.cast_add]
    calc (C₁.card : ℝ) + (C₂.card : ℝ) ≤ ((delOutputSpace 2 k n).card : ℝ) / n₀ n +
          ((k : ℝ) + 1) ^ 2 / ((n : ℝ) * ((n : ℝ) - 1)) *
            (((delOutputSpace 2 k n).card : ℝ) / (n : ℝ)) :=
            add_le_add hC₁_le (hC₂_le.trans hC₂_V)
      _ = ((k : ℝ) + 1) ^ 2 / (2 * (k : ℝ)) *
            ((delOutputSpace 2 k n).card : ℝ) / (n : ℝ) * (1 + δ n) := by
          dsimp only [δ, K]; field_simp [hn₀_n.ne', hn_pos.ne', hn1_pos.ne', hk_pos.ne']; ring

/-- Variant of `maxDelCodeCard_two_asymptotic_le` using `(fun i ↦ if i = 0 then 1 else 0)`. -/
theorem maxDelCodeCard_two_asymptotic_le' {k : ℕ} (hk : 2 ≤ k) :
    let _ : NeZero k := ⟨by omega⟩
    ∃ δ : ℕ → ℝ, Tendsto δ atTop (nhds 0) ∧ ∀ᶠ n in atTop,
      (maxDelCodeCard 2 k n (fun i ↦ if i = 0 then 1 else 0) : ℝ) ≤ ((k : ℝ) + 1) ^ 2 /
        (2 * (k : ℝ)) * ((delOutputSpace 2 k n).card : ℝ) / (n : ℝ) * (1 + δ n) := by
  let _ : NeZero k := ⟨by omega⟩
  simpa [firstDelVec_eq_ite_zero k] using maxDelCodeCard_two_asymptotic_le hk

/-- Generalized sphere-packing sum lower bound (`1 ≤ k`, `2 ≤ n`):
$\sum_{w, r} \frac{c(n-1; r; w) t(n, k; w)}{r} \ge \frac{|\mathcal{V}_{2,k,n}|}{n - 1}$. -/
theorem gspb_sum_ge_card_delOutputSpace_div {k n : ℕ} (hk : 1 ≤ k) (hn : 2 ≤ n) :
    ((delOutputSpace 2 k n).card : ℝ) / ((n - 1 : ℕ) : ℝ) ≤
      ∑ w ∈ Finset.Icc 0 (n - 1), ∑ r ∈ Finset.Icc 1 (2 * w + 1),
        (binRunWeightCount (n - 1) r w : ℝ) * (delTailExtCount n k w : ℝ) / (r : ℝ) := by
  have hzero_of_gt : ∀ r w : ℕ, n - 1 < r → binRunWeightCount (n - 1) r w = 0 := fun r w hgt ↦ by
    rw [← card_binSeq_numRuns_hammingNorm_eq (by omega : 1 ≤ n - 1) r w, Finset.card_eq_zero,
      Finset.eq_empty_iff_forall_notMem]
    intro y hy; have := (Finset.mem_filter.mp hy).2.1
    have : (List.ofFn y).numRuns ≤ n - 1 := by simpa using List.numRuns_le_length (List.ofFn y)
    omega
  rw [← sum_binRunWeightCount_mul_delTailExtCount hk hn]; push_cast
  rw [Finset.sum_div]; refine Finset.sum_le_sum fun w _ ↦ ?_
  rw [Finset.sum_div]; refine Finset.sum_le_sum fun r hr ↦ ?_
  by_cases hle : r ≤ n - 1
  · exact div_le_div_of_nonneg_left (by positivity)
      (Nat.cast_pos.mpr (Finset.mem_Icc.mp hr).1) (by exact_mod_cast hle)
  · rw [hzero_of_gt r w (not_le.mp hle)]; simp

/-- Asymptotic expansion of $|\mathcal{V}_{2,k,n}| / (n - 1)$ (`2 ≤ k`):
$\frac{|\mathcal{V}_{2,k,n}|}{n - 1} = (k - 1)(k + 1)^{n - 2} (1 + o(1))$. -/
theorem card_delOutputSpace_two_div_pred_asymptotic {k : ℕ} (hk : 2 ≤ k) :
    ∃ δ : ℕ → ℝ, Tendsto δ atTop (nhds 0) ∧ ∀ᶠ n in atTop,
      ((delOutputSpace 2 k n).card : ℝ) / ((n - 1 : ℕ) : ℝ) =
        ((k : ℝ) - 1) * ((k : ℝ) + 1) ^ (n - 2) * (1 + δ n) := by
  let δ : ℕ → ℝ := fun n ↦ (k : ℝ) * ((k : ℝ) + 1) / (((k : ℝ) - 1) * ((n - 1 : ℕ) : ℝ))
  have hk1_pos : (0 : ℝ) < (k : ℝ) - 1 := by linarith [show (2 : ℝ) ≤ k by exact_mod_cast hk]
  refine ⟨δ, ?_, ?_⟩
  · have hsub : Tendsto (fun n : ℕ ↦ ((n - 1 : ℕ) : ℝ)) atTop atTop :=
      (tendsto_atTop_add_const_right atTop (-1 : ℝ) tendsto_natCast_atTop_atTop).congr'
        (by filter_upwards [eventually_ge_atTop 1] with n hn
            rw [Nat.cast_sub hn, Nat.cast_one, sub_eq_add_neg])
    exact tendsto_const_nhds.div_atTop (Filter.Tendsto.const_mul_atTop hk1_pos hsub)
  · filter_upwards [eventually_ge_atTop 2] with n hn2
    rw [card_delOutputSpace_two (by omega) (by omega)]
    have hn1_ne : ((n - 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    push_cast [Nat.cast_sub (by omega : 1 ≤ k)]
    rw [show ((k : ℝ) + 1) ^ (n - 1) = ((k : ℝ) + 1) ^ (n - 2) * ((k : ℝ) + 1) by
      rw [show n - 1 = (n - 2) + 1 by omega, pow_succ]]
    dsimp only [δ]; field_simp [hn1_ne, hk1_pos.ne']; ring

/-- Asymptotic equivalence $\frac{(k + 1)^2}{2k} \frac{|\mathcal{V}_{2,k,n}|}{n} =
\frac{(k - 1)(k + 1)^n}{2k} (1 + o(1))$ for `2 ≤ k`. -/
theorem delOutputSpace_two_leading_asymptotic {k : ℕ} (hk : 2 ≤ k) :
    ∃ δ : ℕ → ℝ, Tendsto δ atTop (nhds 0) ∧ ∀ᶠ n in atTop,
      ((k : ℝ) + 1) ^ 2 / (2 * (k : ℝ)) * ((delOutputSpace 2 k n).card : ℝ) / (n : ℝ) =
        ((k : ℝ) - 1) * ((k : ℝ) + 1) ^ n / (2 * (k : ℝ)) * (1 + δ n) := by
  let δ : ℕ → ℝ := fun n ↦ ((k : ℝ) ^ 2 + 1) / (((k : ℝ) - 1) * (n : ℝ))
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  have hk1_pos : (0 : ℝ) < (k : ℝ) - 1 := by linarith [show (2 : ℝ) ≤ k by exact_mod_cast hk]
  refine ⟨δ, tendsto_const_nhds.div_atTop
    (Filter.Tendsto.const_mul_atTop hk1_pos tendsto_natCast_atTop_atTop), ?_⟩
  filter_upwards [eventually_ge_atTop 2] with n hn2
  rw [card_delOutputSpace_two (by omega) (by omega)]
  have hn_ne : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr (by omega : 0 < n)).ne'
  set P : ℝ := ((k : ℝ) + 1) ^ (n - 2)
  have hp1 : ((k : ℝ) + 1) ^ (n - 1) = P * ((k : ℝ) + 1) := by
    rw [show n - 1 = (n - 2) + 1 by omega, pow_succ]
  have hp2 : ((k : ℝ) + 1) ^ n = P * ((k : ℝ) + 1) ^ 2 := by
    rw [show n = (n - 2) + 2 by omega, pow_add]
  push_cast [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_sub (by omega : 1 ≤ n)]
  rw [hp1, hp2]; dsimp only [δ]; field_simp [hn_ne, hk_pos.ne', hk1_pos.ne']; ring

/-- Closed-form asymptotic bound $A_{2,k}^D(n; (1, 0, \dots, 0)) \le
\frac{(k - 1)(k + 1)^n}{2k} (1 + o(1))$ for `2 ≤ k`. -/
theorem maxDelCodeCard_two_asymptotic_le_closed {k : ℕ} (hk : 2 ≤ k) :
    ∃ δ : ℕ → ℝ, Tendsto δ atTop (nhds 0) ∧ ∀ᶠ n in atTop,
      (maxDelCodeCard 2 k n (firstDelVec k) : ℝ) ≤
        ((k : ℝ) - 1) * ((k : ℝ) + 1) ^ n / (2 * (k : ℝ)) * (1 + δ n) := by
  obtain ⟨δ₁, hδ₁, hle₁⟩ := maxDelCodeCard_two_asymptotic_le hk
  obtain ⟨δ₂, hδ₂, heq₂⟩ := delOutputSpace_two_leading_asymptotic hk
  refine ⟨fun n ↦ δ₁ n + δ₂ n + δ₂ n * δ₁ n, (by simpa using (hδ₁.add hδ₂).add (hδ₂.mul hδ₁)), ?_⟩
  filter_upwards [hle₁, heq₂] with n hn₁ hn₂
  calc (maxDelCodeCard 2 k n (firstDelVec k) : ℝ) ≤ ((k : ℝ) + 1) ^ 2 / (2 * (k : ℝ)) *
        ((delOutputSpace 2 k n).card : ℝ) / (n : ℝ) * (1 + δ₁ n) := hn₁
    _ = ((k : ℝ) - 1) * ((k : ℝ) + 1) ^ n / (2 * (k : ℝ)) *
          (1 + (δ₁ n + δ₂ n + δ₂ n * δ₁ n)) := by rw [hn₂]; ring

/-- Explicit $\Theta(n (k + 1)^n)$ two-sided bounds on $|\mathcal{V}_{2,k,n}|$ (`2 ≤ k, n`). -/
theorem card_delOutputSpace_two_bounds {k n : ℕ} (hk : 2 ≤ k) (hn : 2 ≤ n) :
    ((k : ℝ) - 1) / (2 * ((k : ℝ) + 1) ^ 2) * ((n : ℝ) * ((k : ℝ) + 1) ^ n) ≤
        ((delOutputSpace 2 k n).card : ℝ) ∧
      ((delOutputSpace 2 k n).card : ℝ) ≤ (n : ℝ) * ((k : ℝ) + 1) ^ n := by
  rw [card_delOutputSpace_two (by omega) (by omega)]
  set P : ℝ := ((k : ℝ) + 1) ^ (n - 2)
  have hP_nn : 0 ≤ P := by positivity
  have hp1 : ((k : ℝ) + 1) ^ (n - 1) = P * ((k : ℝ) + 1) := by
    rw [show n - 1 = (n - 2) + 1 by omega, pow_succ]
  have hp2 : ((k : ℝ) + 1) ^ n = P * ((k : ℝ) + 1) ^ 2 := by
    rw [show n = (n - 2) + 2 by omega, pow_add]
  have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hK_ne : ((k : ℝ) + 1) ≠ 0 := by positivity
  push_cast [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_sub (by omega : 1 ≤ n)]; rw [hp1, hp2]
  constructor
  · rw [show ((k : ℝ) - 1) / (2 * ((k : ℝ) + 1) ^ 2) * ((n : ℝ) * (P * ((k : ℝ) + 1) ^ 2)) =
      P * (((k : ℝ) - 1) * (n : ℝ) / 2) by field_simp [hK_ne],
      show (k : ℝ) * (P * ((k : ℝ) + 1)) + ((k : ℝ) - 1) * P * ((n : ℝ) - 1) =
        P * ((k : ℝ) * ((k : ℝ) + 1) + ((k : ℝ) - 1) * ((n : ℝ) - 1)) by ring]
    exact mul_le_mul_of_nonneg_left (by nlinarith) hP_nn
  · rw [show (k : ℝ) * (P * ((k : ℝ) + 1)) + ((k : ℝ) - 1) * P * ((n : ℝ) - 1) =
      P * ((k : ℝ) * ((k : ℝ) + 1) + ((k : ℝ) - 1) * ((n : ℝ) - 1)) by ring,
      show (n : ℝ) * (P * ((k : ℝ) + 1) ^ 2) = P * ((n : ℝ) * ((k : ℝ) + 1) ^ 2) by ring]
    exact mul_le_mul_of_nonneg_left (by
      nlinarith [mul_nonneg (by linarith : 0 ≤ (n : ℝ) - 1)
        (by nlinarith : 0 ≤ ((k : ℝ) + 1) ^ 2 - ((k : ℝ) - 1))]) hP_nn

end AsymptoticBoundAndRemark

end Papers.arxiv_2602_16406
