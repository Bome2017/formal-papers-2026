module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Divit Rawal, Nikita Zhivotovskiy,
   "Majority-of-Three is Optimal", arXiv:2606.13614 (v1), https://arxiv.org/abs/2606.13614v1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_13614.OverlapMoments

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

/-!
# Optimality of Majority-of-Three in Realizable PAC Learning

This module proves Theorem `thm:main` of Divit Rawal and Nikita Zhivotovskiy
(*Majority-of-Three is Optimal*, `arXiv:2606.13614v1`), together with three-block sample
splitting, the $L_q$-norm error bound for the majority-of-three classifier, and a concrete
non-degenerate intended-domain witness on `([0, 1], volume)` with closed left half-rays:

## Main declarations

- `Papers.arxiv_2606_13614.sampleBlock₁`, `Papers.arxiv_2606_13614.sampleBlock₂`,
  `Papers.arxiv_2606_13614.sampleBlock₃`, `Papers.arxiv_2606_13614.splitSample₃`,
  `Papers.arxiv_2606_13614.measurePreserving_splitSample₃`:
  partitioning a sample of size $n = 3m$ into three independent blocks of size $m$.
- `Papers.arxiv_2606_13614.majority_errProb_lpNorm_le`: for any $q \ge 1$,
  \[
    \bigl\|\mathrm{err}_P(\mathrm{Maj}(\widehat f_1, \widehat f_2, \widehat f_3))\bigr\|_{L_q}
    \le 561600\,\frac{d + q}{n}.
  \]
- `Papers.arxiv_2606_13614.majority_pac_bound_prod`,
  `Papers.arxiv_2606_13614.majority_pac_bound`:
  Theorem `thm:main`, proving that for $n = 3m$ ($m \ge 1$), every $\delta \in (0, 1)$, every
  probability distribution $P$, and every target concept $f^\star \in \mathcal{F}$,
  \[
    \mathbb{P}\left(\mathrm{err}_P\bigl(\mathrm{Maj}(\widehat f_1, \widehat f_2, \widehat f_3)\bigr)
      \le 10^7\,\frac{d + \log(1/\delta)}{n}\right) \ge 1 - \delta.
  \]
- `Papers.arxiv_2606_13614.halfRayConcepts`, `Papers.arxiv_2606_13614.halfRaySelector`,
  `Papers.arxiv_2606_13614.exists_nontrivial_majority_pac_witness`: non-degenerate
  intended-domain witness verifying joint satisfiability of all hypotheses on `([0, 1], volume)`
  with the uncountable class of closed left half-rays ($d = 1$) and an explicit ERM selector.

## Source correspondence

- `main.tex` (`arXiv:2606.13614v1`): Section 2,
  Theorem `thm:main` and its proof (lines 110–166).

## Formalization Notes

None.
-/

public section
noncomputable section

namespace Papers.arxiv_2606_13614

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal ProbabilityTheory Topology

/-! ### 1. Three-Block Sample Splitting and Measurability -/

section SampleSplitting

/-- First block $S_1 = (X_1, \dots, X_m)$ of a sample of size $3m$. -/
def sampleBlock₁ {α : Type*} {m : ℕ} (S : Fin (3 * m) → α) : Fin m → α :=
  fun i ↦ S ⟨i.val, by omega⟩

private lemma sampleBlock₁_def {α : Type*} {m : ℕ} (S : Fin (3 * m) → α) :
    sampleBlock₁ S = fun i ↦ S ⟨i.val, by omega⟩ := by
  unfold sampleBlock₁; rfl

/-- Coordinate evaluation of `sampleBlock₁`. -/
@[simp, grind =] theorem sampleBlock₁_apply {α : Type*} {m : ℕ}
    (S : Fin (3 * m) → α) (i : Fin m) :
    sampleBlock₁ S i = S ⟨i.val, by omega⟩ := by
  rw [sampleBlock₁_def]

/-- Second block $S_2 = (X_{m+1}, \dots, X_{2m})$ of a sample of size $3m$. -/
def sampleBlock₂ {α : Type*} {m : ℕ} (S : Fin (3 * m) → α) : Fin m → α :=
  fun i ↦ S ⟨m + i.val, by omega⟩

private lemma sampleBlock₂_def {α : Type*} {m : ℕ} (S : Fin (3 * m) → α) :
    sampleBlock₂ S = fun i ↦ S ⟨m + i.val, by omega⟩ := by
  unfold sampleBlock₂; rfl

/-- Coordinate evaluation of `sampleBlock₂`. -/
@[simp, grind =] theorem sampleBlock₂_apply {α : Type*} {m : ℕ}
    (S : Fin (3 * m) → α) (i : Fin m) :
    sampleBlock₂ S i = S ⟨m + i.val, by omega⟩ := by
  rw [sampleBlock₂_def]

/-- Third block $S_3 = (X_{2m+1}, \dots, X_{3m})$ of a sample of size $3m$. -/
def sampleBlock₃ {α : Type*} {m : ℕ} (S : Fin (3 * m) → α) : Fin m → α :=
  fun i ↦ S ⟨2 * m + i.val, by omega⟩

private lemma sampleBlock₃_def {α : Type*} {m : ℕ} (S : Fin (3 * m) → α) :
    sampleBlock₃ S = fun i ↦ S ⟨2 * m + i.val, by omega⟩ := by
  unfold sampleBlock₃; rfl

/-- Coordinate evaluation of `sampleBlock₃`. -/
@[simp, grind =] theorem sampleBlock₃_apply {α : Type*} {m : ℕ}
    (S : Fin (3 * m) → α) (i : Fin m) :
    sampleBlock₃ S i = S ⟨2 * m + i.val, by omega⟩ := by
  rw [sampleBlock₃_def]

/-- Equivalence splitting a sample of size $3m$ into three blocks of size $m$. -/
def splitSample₃ {α : Type*} (m : ℕ) :
    (Fin (3 * m) → α) ≃ (Fin m → α) × (Fin m → α) × (Fin m → α) where
  toFun S := (sampleBlock₁ S, sampleBlock₂ S, sampleBlock₃ S)
  invFun p i :=
    if h1 : i.val < m then p.1 ⟨i.val, h1⟩
    else if h2 : i.val < 2 * m then p.2.1 ⟨i.val - m, by omega⟩
    else p.2.2 ⟨i.val - 2 * m, by omega⟩
  left_inv S := by
    ext i
    by_cases h1 : i.val < m
    · simp [h1]
    · by_cases h2 : i.val < 2 * m
      · have hidx : (⟨m + (i.val - m), by omega⟩ : Fin (3 * m)) = i := by
          ext; exact Nat.add_sub_cancel' (not_lt.mp h1)
        simp [h1, h2, hidx]
      · have hidx : (⟨2 * m + (i.val - 2 * m), by omega⟩ : Fin (3 * m)) = i := by
          ext; exact Nat.add_sub_cancel' (not_lt.mp h2)
        simp [h1, h2, hidx]
  right_inv p := by
    rcases p with ⟨s₁, s₂, s₃⟩
    ext i
    · have h1 : (⟨i.val, by omega⟩ : Fin (3 * m)).val < m := i.isLt
      simp [h1]
    · have h1 : ¬ (⟨m + i.val, by omega⟩ : Fin (3 * m)).val < m := by simp
      have h2 : (⟨m + i.val, by omega⟩ : Fin (3 * m)).val < 2 * m := by
        change m + i.val < 2 * m; omega
      simp [h1, h2]
    · have h1 : ¬ (⟨2 * m + i.val, by omega⟩ : Fin (3 * m)).val < m := by
        change ¬ 2 * m + i.val < m; omega
      have h2 : ¬ (⟨2 * m + i.val, by omega⟩ : Fin (3 * m)).val < 2 * m := by simp
      simp [h1, h2]

private lemma splitSample₃_def {α : Type*} (m : ℕ) (S : Fin (3 * m) → α) :
    splitSample₃ m S = (sampleBlock₁ S, sampleBlock₂ S, sampleBlock₃ S) := by
  rw [splitSample₃]; rfl

/-- Evaluation of `splitSample₃`. -/
@[simp, grind =] theorem splitSample₃_apply {α : Type*} (m : ℕ) (S : Fin (3 * m) → α) :
    splitSample₃ m S = (sampleBlock₁ S, sampleBlock₂ S, sampleBlock₃ S) := by
  rw [splitSample₃_def]

private lemma measurable_splitSample₃ {α : Type*} [MeasurableSpace α] (m : ℕ) :
    Measurable (splitSample₃ m :
      (Fin (3 * m) → α) → (Fin m → α) × (Fin m → α) × (Fin m → α)) := by
  refine (measurable_pi_iff.mpr fun i ↦ measurable_pi_apply _).prodMk
    ((measurable_pi_iff.mpr fun i ↦ measurable_pi_apply _).prodMk
      (measurable_pi_iff.mpr fun i ↦ measurable_pi_apply _))

private lemma measurable_splitSample₃_symm {α : Type*} [MeasurableSpace α] (m : ℕ) :
    Measurable ((splitSample₃ m).symm :
      (Fin m → α) × (Fin m → α) × (Fin m → α) → Fin (3 * m) → α) := by
  refine measurable_pi_iff.mpr fun i ↦ ?_
  by_cases h1 : i.val < m
  · have heq : (fun p : (Fin m → α) × (Fin m → α) × (Fin m → α) ↦
        (splitSample₃ m).symm p i) = fun p ↦ p.1 ⟨i.val, h1⟩ := by
      ext p; simp [splitSample₃, h1]
    rw [heq]
    exact (measurable_pi_apply _).comp measurable_fst
  · by_cases h2 : i.val < 2 * m
    · have heq : (fun p : (Fin m → α) × (Fin m → α) × (Fin m → α) ↦
          (splitSample₃ m).symm p i) = fun p ↦ p.2.1 ⟨i.val - m, by omega⟩ := by
        ext p; simp [splitSample₃, h1, h2]
      rw [heq]
      exact (measurable_pi_apply _).comp (measurable_fst.comp measurable_snd)
    · have heq : (fun p : (Fin m → α) × (Fin m → α) × (Fin m → α) ↦
          (splitSample₃ m).symm p i) = fun p ↦ p.2.2 ⟨i.val - 2 * m, by omega⟩ := by
        ext p; simp [splitSample₃, h1, h2]
      rw [heq]
      exact (measurable_pi_apply _).comp (measurable_snd.comp measurable_snd)

/-- Splitting a sample from $P^{\otimes (3m)}$ into three blocks of size $m$ preserves the
product probability measure $P^{\otimes m} \otimes P^{\otimes m} \otimes P^{\otimes m}$. -/
theorem measurePreserving_splitSample₃ {α : Type*} [MeasurableSpace α]
    (P : Measure α) [IsProbabilityMeasure P] (m : ℕ) :
    MeasurePreserving (splitSample₃ m) (Measure.pi fun _ : Fin (3 * m) ↦ P)
      ((Measure.pi fun _ : Fin m ↦ P).prod
        ((Measure.pi fun _ : Fin m ↦ P).prod (Measure.pi fun _ : Fin m ↦ P))) := by
  let μm : Measure (Fin m → α) := Measure.pi fun _ : Fin m ↦ P
  let μ3m : Measure (Fin (3 * m) → α) := Measure.pi fun _ : Fin (3 * m) ↦ P
  let μProd3 : Measure ((Fin m → α) × (Fin m → α) × (Fin m → α)) := μm.prod (μm.prod μm)
  let e : (Fin (3 * m) → α) ≃ᵐ (Fin m → α) × (Fin m → α) × (Fin m → α) :=
    { toEquiv := splitSample₃ m
      measurable_toFun := measurable_splitSample₃ m
      measurable_invFun := measurable_splitSample₃_symm m }
  have hsymm_eq : Measure.map e.symm μProd3 = μ3m := by
    refine (Measure.pi_eq fun s _ ↦ ?_).symm
    rw [Measure.map_apply e.symm.measurable (MeasurableSet.univ_pi ‹_›)]
    have hpre : e.symm ⁻¹' Set.pi Set.univ s =
        Set.pi Set.univ (sampleBlock₁ s) ×ˢ
          (Set.pi Set.univ (sampleBlock₂ s) ×ˢ Set.pi Set.univ (sampleBlock₃ s)) := by
      ext ⟨s₁, s₂, s₃⟩
      simp only [mem_preimage, mem_univ_pi, mem_prod, sampleBlock₁_apply, sampleBlock₂_apply,
        sampleBlock₃_apply]
      constructor
      · intro h
        refine ⟨fun i ↦ ?_, fun i ↦ ?_, fun i ↦ ?_⟩
        · have h1 : (⟨i.val, by omega⟩ : Fin (3 * m)).val < m := i.isLt
          simpa [e, splitSample₃, h1] using h ⟨i.val, by omega⟩
        · have h1 : ¬ (⟨m + i.val, by omega⟩ : Fin (3 * m)).val < m := by simp
          have h2 : (⟨m + i.val, by omega⟩ : Fin (3 * m)).val < 2 * m := by
            change m + i.val < 2 * m; omega
          simpa [e, splitSample₃, h1, h2] using h ⟨m + i.val, by omega⟩
        · have h1 : ¬ (⟨2 * m + i.val, by omega⟩ : Fin (3 * m)).val < m := by
            change ¬ 2 * m + i.val < m; omega
          have h2 : ¬ (⟨2 * m + i.val, by omega⟩ : Fin (3 * m)).val < 2 * m := by simp
          simpa [e, splitSample₃, h1, h2] using h ⟨2 * m + i.val, by omega⟩
      · rintro ⟨h1, h2, h3⟩ i
        change (if hlt1 : i.val < m then s₁ ⟨i.val, hlt1⟩
          else if hlt2 : i.val < 2 * m then s₂ ⟨i.val - m, by omega⟩
          else s₃ ⟨i.val - 2 * m, by omega⟩) ∈ s i
        split_ifs with hi1 hi2
        · exact h1 ⟨i.val, hi1⟩
        · have hidx : (⟨m + (i.val - m), by omega⟩ : Fin (3 * m)) = i := by
            ext; exact Nat.add_sub_cancel' (not_lt.mp hi1)
          simpa [hidx] using h2 ⟨i.val - m, by omega⟩
        · have hidx : (⟨2 * m + (i.val - 2 * m), by omega⟩ : Fin (3 * m)) = i := by
            ext; exact Nat.add_sub_cancel' (not_lt.mp hi2)
          simpa [hidx] using h3 ⟨i.val - 2 * m, by omega⟩
    rw [hpre, Measure.prod_prod, Measure.prod_prod, Measure.pi_pi, Measure.pi_pi, Measure.pi_pi]
    let splitIdx : Fin m ⊕ Fin m ⊕ Fin m ≃ Fin (3 * m) :=
      { toFun := Sum.elim (fun i ↦ ⟨i.val, by omega⟩)
          (Sum.elim (fun i ↦ ⟨m + i.val, by omega⟩) (fun i ↦ ⟨2 * m + i.val, by omega⟩))
        invFun i :=
          if h1 : i.val < m then Sum.inl ⟨i.val, h1⟩
          else if h2 : i.val < 2 * m then Sum.inr (Sum.inl ⟨i.val - m, by omega⟩)
          else Sum.inr (Sum.inr ⟨i.val - 2 * m, by omega⟩)
        left_inv x := by
          rcases x with i | (i | i)
          · simp [i.isLt]
          · have h1 : ¬ (⟨m + i.val, by omega⟩ : Fin (3 * m)).val < m := by simp
            have h2 : (⟨m + i.val, by omega⟩ : Fin (3 * m)).val < 2 * m := by
              change m + i.val < 2 * m; omega
            simp only [Sum.elim_inr, Sum.elim_inl, h1, ↓reduceDIte, h2]
            congr 2; ext; simp
          · have h1 : ¬ (⟨2 * m + i.val, by omega⟩ : Fin (3 * m)).val < m := by
              change ¬ 2 * m + i.val < m; omega
            have h2 : ¬ (⟨2 * m + i.val, by omega⟩ : Fin (3 * m)).val < 2 * m := by simp
            simp only [Sum.elim_inr, h1, ↓reduceDIte, h2]
            congr 2; ext; simp
        right_inv i := by
          by_cases h1 : i.val < m
          · simp [h1]
          · by_cases h2 : i.val < 2 * m
            · simp only [h1, ↓reduceDIte, h2, Sum.elim_inr, Sum.elim_inl]
              ext; exact Nat.add_sub_cancel' (not_lt.mp h1)
            · simp only [h1, ↓reduceDIte, h2, Sum.elim_inr]
              ext; exact Nat.add_sub_cancel' (not_lt.mp h2) }
    rw [← Fintype.prod_equiv splitIdx (fun x ↦ P (s (splitIdx x))) (fun i ↦ P (s i))
      (fun _ ↦ rfl), Fintype.prod_sum_type, Fintype.prod_sum_type]
    rfl
  refine ⟨e.measurable, ?_⟩
  calc Measure.map e μ3m
      = Measure.map e (Measure.map e.symm μProd3) := by rw [hsymm_eq]
    _ = Measure.map (e ∘ e.symm) μProd3 := Measure.map_map e.measurable e.symm.measurable
    _ = μProd3 := by simp

private lemma measurable_errProb_majThree {α : Type*} [MeasurableSpace α]
    (P : Measure α) [IsProbabilityMeasure P] {m : ℕ}
    (sel : (Fin m → α) → (α → Fin 2))
    (hsel_meas : Measurable (fun p : (Fin m → α) × α ↦ sel p.1 p.2))
    {fStar : α → Fin 2} (hfStar_meas : Measurable fStar) :
    Measurable (fun p : (Fin m → α) × (Fin m → α) × (Fin m → α) ↦
      errProb P (majThree (sel p.1) (sel p.2.1) (sel p.2.2)) fStar) := by
  let Ω := (Fin m → α) × (Fin m → α) × (Fin m → α)
  let Bad : Set (Ω × α) :=
    {r | majThree (sel r.1.1) (sel r.1.2.1) (sel r.1.2.2) r.2 ≠ fStar r.2}
  have hf1 : Measurable (fun r : Ω × α ↦ sel r.1.1 r.2) :=
    hsel_meas.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)
  have hf2 : Measurable (fun r : Ω × α ↦ sel r.1.2.1 r.2) :=
    hsel_meas.comp
      ((measurable_fst.comp (measurable_snd.comp measurable_fst)).prodMk measurable_snd)
  have hf3 : Measurable (fun r : Ω × α ↦ sel r.1.2.2 r.2) :=
    hsel_meas.comp
      ((measurable_snd.comp (measurable_snd.comp measurable_fst)).prodMk measurable_snd)
  have hval : Measurable (fun x : Fin 2 ↦ (x : ℕ)) := measurable_of_countable _
  let majR : Ω × α → Fin 2 := fun r ↦ majThree (sel r.1.1) (sel r.1.2.1) (sel r.1.2.2) r.2
  have hmaj_eq : majR = fun r ↦
      if 2 ≤ (sel r.1.1 r.2 : ℕ) + (sel r.1.2.1 r.2 : ℕ) + (sel r.1.2.2 r.2 : ℕ) then 1
      else 0 := by
    ext r; simp [majR, majThree_apply]
  have hmaj : Measurable majR := by
    have hsum : Measurable (fun r : Ω × α ↦
        (sel r.1.1 r.2 : ℕ) + (sel r.1.2.1 r.2 : ℕ) + (sel r.1.2.2 r.2 : ℕ)) :=
      ((hval.comp hf1).add (hval.comp hf2)).add (hval.comp hf3)
    have hpred : MeasurableSet
        {r : Ω × α | 2 ≤ (sel r.1.1 r.2 : ℕ) + (sel r.1.2.1 r.2 : ℕ) + (sel r.1.2.2 r.2 : ℕ)} :=
      measurableSet_le measurable_const hsum
    rw [hmaj_eq]
    exact measurable_const.ite hpred measurable_const
  let fStarR : Ω × α → Fin 2 := fun r ↦ fStar r.2
  have hfStarR : Measurable fStarR := hfStar_meas.comp measurable_snd
  have hBad_meas : MeasurableSet Bad := by
    have heq : Bad =
        (majR ⁻¹' ({0} : Set (Fin 2)) ∩ fStarR ⁻¹' ({1} : Set (Fin 2))) ∪
        (majR ⁻¹' ({1} : Set (Fin 2)) ∩ fStarR ⁻¹' ({0} : Set (Fin 2))) := by
      ext r
      simp only [Bad, majR, fStarR, mem_ofPred_eq, mem_union, mem_inter_iff, mem_preimage,
        mem_singleton_iff]
      omega
    rw [heq]
    exact ((hmaj (measurableSet_singleton 0)).inter
        (hfStarR (measurableSet_singleton 1))).union
      ((hmaj (measurableSet_singleton 1)).inter
        (hfStarR (measurableSet_singleton 0)))
  have heq : (fun p : Ω ↦ errProb P (majThree (sel p.1) (sel p.2.1) (sel p.2.2)) fStar) =
      fun p : Ω ↦ (∫⁻ x : α, Bad.indicator (1 : Ω × α → ℝ≥0∞) (p, x) ∂P).toReal := by
    ext p
    have hsec_meas : MeasurableSet
        {x : α | majThree (sel p.1) (sel p.2.1) (sel p.2.2) x ≠ fStar x} :=
      hBad_meas.preimage (measurable_const.prodMk measurable_id)
    have hlint : ∫⁻ x : α, Bad.indicator (1 : Ω × α → ℝ≥0∞) (p, x) ∂P =
        P {x : α | majThree (sel p.1) (sel p.2.1) (sel p.2.2) x ≠ fStar x} := by
      rw [← lintegral_indicator_one hsec_meas]
      refine lintegral_congr_ae (ae_of_all P fun x ↦ ?_)
      by_cases hx : majThree (sel p.1) (sel p.2.1) (sel p.2.2) x ≠ fStar x
      · have hB : (p, x) ∈ Bad := hx
        have hS : x ∈ {x : α | majThree (sel p.1) (sel p.2.1) (sel p.2.2) x ≠ fStar x} := hx
        dsimp only; rw [indicator_of_mem hB, indicator_of_mem hS]; rfl
      · have hB : (p, x) ∉ Bad := hx
        have hS : x ∉ {x : α | majThree (sel p.1) (sel p.2.1) (sel p.2.2) x ≠ fStar x} := hx
        dsimp only; rw [indicator_of_notMem hB, indicator_of_notMem hS]
    rw [errProb_def, hlint, measureReal_def]
  rw [heq]
  exact (Measurable.lintegral_prod_right' (measurable_const.indicator hBad_meas)).ennreal_toReal

end SampleSplitting

/-! ### 2. $L_q$-Norm Error Bound and Main Realizable PAC Theorem -/

section MainTheorem

private lemma lpNorm_comp_measurePreserving {Ω₁ Ω₂ : Type*}
    [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    {μ₁ : Measure Ω₁} {μ₂ : Measure Ω₂} {proj : Ω₁ → Ω₂}
    (hmp : MeasurePreserving proj μ₁ μ₂) {f : Ω₂ → ℝ} (hf : Measurable f)
    {q : ℕ} (hq : 1 ≤ q) :
    MeasureTheory.lpNorm (f ∘ proj) q μ₁ = MeasureTheory.lpNorm f q μ₂ := by
  have hq0 : ((q : ℝ≥0∞)) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hq_top : ((q : ℝ≥0∞)) ≠ ∞ := ENNReal.natCast_ne_top q
  have hf1 : AEStronglyMeasurable (f ∘ proj) μ₁ :=
    (hf.comp hmp.measurable).aestronglyMeasurable
  have hf2 : AEStronglyMeasurable f μ₂ := hf.aestronglyMeasurable
  rw [MeasureTheory.lpNorm_eq_integral_norm_rpow_toReal (p := (q : ℝ≥0∞)) hq0 hq_top hf1,
    MeasureTheory.lpNorm_eq_integral_norm_rpow_toReal (p := (q : ℝ≥0∞)) hq0 hq_top hf2,
    ENNReal.toReal_natCast]
  congr 1
  have hpow_meas : Measurable (fun y : Ω₂ ↦ ‖f y‖ ^ (q : ℝ)) := hf.norm.pow_const (q : ℝ)
  have hint_map := integral_map hmp.measurable.aemeasurable
    (hpow_meas.aestronglyMeasurable :
      AEStronglyMeasurable (fun y : Ω₂ ↦ ‖f y‖ ^ (q : ℝ)) (Measure.map proj μ₁))
  rw [hmp.map_eq] at hint_map
  exact hint_map.symm

/-- **$L_q$-norm bound for the majority-of-three classifier** (`arXiv:2606.13614v1`, Section 2):
for three independent training blocks $S_1, S_2, S_3 \sim P^{\otimes m}$ ($m \ge 1$, $n = 3m$) and
any integer $q \ge 1$,
\[
  \bigl\|\mathrm{err}_P(\mathrm{Maj}(\widehat f_1, \widehat f_2, \widehat f_3))\bigr\|_{L_q}
  \le 561600\,\frac{d + q}{n}.
\] -/
theorem majority_errProb_lpNorm_le {α : Type*} [MeasurableSpace α]
    {ℱ : Set (α → Fin 2)} {d m q : ℕ} (hd : 1 ≤ d) (hm : 1 ≤ m) (hq : 1 ≤ q)
    (hvc : ProbabilityTheory.conceptVCDim ℱ = (d : ℕ∞))
    (hℱ_meas : ∀ f ∈ ℱ, Measurable f)
    (hsep : ProbabilityTheory.HasCountablePointwiseDense
      (ProbabilityTheory.indicatorClass (ProbabilityTheory.conceptSupportClass ℱ)))
    (P : Measure α) [IsProbabilityMeasure P]
    {fStar : α → Fin 2} (hfStar : fStar ∈ ℱ)
    (sel : (Fin m → α) → (α → Fin 2))
    (hsel_mem : ∀ S, sel S ∈ ℱ)
    (hsel_cons : ∀ S (i : Fin m), sel S (S i) = fStar (S i))
    (hsel_meas : Measurable (fun p : (Fin m → α) × α ↦ sel p.1 p.2)) :
    MeasureTheory.lpNorm
        (fun p : (Fin m → α) × (Fin m → α) × (Fin m → α) ↦
          errProb P (majThree (sel p.1) (sel p.2.1) (sel p.2.2)) fStar) q
        ((Measure.pi fun _ : Fin m ↦ P).prod
          ((Measure.pi fun _ : Fin m ↦ P).prod (Measure.pi fun _ : Fin m ↦ P))) ≤
      561600 * (((d : ℝ) + (q : ℝ)) / ((3 * m : ℕ) : ℝ)) := by
  let 𝒞 : Set (Set α) := ProbabilityTheory.errorSetFamily ℱ fStar
  have hvc_𝒞 : ProbabilityTheory.vcDim 𝒞 = (d : ℕ∞) := by
    rw [ProbabilityTheory.vcDim_errorSetFamily, hvc]
  have hfStar_meas : Measurable fStar := hℱ_meas fStar hfStar
  have hmeas_𝒞 : ∀ R ∈ 𝒞, MeasurableSet R := by
    rintro _ hR
    obtain ⟨f, hf, rfl⟩ := ProbabilityTheory.mem_errorSetFamily_iff.mp hR
    have hf_meas : Measurable f := hℱ_meas f hf
    have heq : {x : α | f x ≠ fStar x} =
        (f ⁻¹' ({0} : Set (Fin 2)) ∩ fStar ⁻¹' ({1} : Set (Fin 2))) ∪
        (f ⁻¹' ({1} : Set (Fin 2)) ∩ fStar ⁻¹' ({0} : Set (Fin 2))) := by
      ext x
      simp only [mem_ofPred_eq, mem_union, mem_inter_iff, mem_preimage, mem_singleton_iff]
      omega
    rw [heq]
    exact ((hf_meas (measurableSet_singleton 0)).inter
        (hfStar_meas (measurableSet_singleton 1))).union
      ((hf_meas (measurableSet_singleton 1)).inter
        (hfStar_meas (measurableSet_singleton 0)))
  have hsep_𝒞 : ProbabilityTheory.HasCountablePointwiseDense
      (ProbabilityTheory.indicatorClass 𝒞) :=
    hsep.errorSetFamily fStar
  let A : (Fin m → α) → Set α := errorSetSelector sel fStar
  have hA_mem : ∀ S, A S ∈ 𝒞 := fun S ↦ errorSetSelector_mem_errorSetFamily hsel_mem fStar S
  have hA_disj : ∀ S (i : Fin m), S i ∉ A S := fun S i ↦ notMem_errorSetSelector hsel_cons S i
  have hA_meas : MeasurableSet {p : (Fin m → α) × α | p.2 ∈ A p.1} :=
    measurableSet_errorSetSelector hsel_meas hfStar_meas
  let μm : Measure (Fin m → α) := Measure.pi fun _ : Fin m ↦ P
  let μProd2 : Measure ((Fin m → α) × (Fin m → α)) := μm.prod μm
  let μProd3 : Measure ((Fin m → α) × (Fin m → α) × (Fin m → α)) := μm.prod (μm.prod μm)
  let ov : (Fin m → α) × (Fin m → α) → ℝ := fun r ↦ P.real (A r.1 ∩ A r.2)
  have hov_meas : Measurable ov := measurable_overlap P hA_meas
  have hov_lp : MeasureTheory.lpNorm ov q μProd2 ≤ 62400 * (((d : ℝ) + (q : ℝ)) / (m : ℝ)) :=
    overlap_lpNorm_le P hd hm hq hvc_𝒞 hmeas_𝒞 hsep_𝒞 A hA_mem hA_disj hA_meas
  let Ω := (Fin m → α) × (Fin m → α) × (Fin m → α)
  let Z : Ω → ℝ := fun p ↦ errProb P (majThree (sel p.1) (sel p.2.1) (sel p.2.2)) fStar
  let proj₁₂ : Ω → (Fin m → α) × (Fin m → α) := fun p ↦ (p.1, p.2.1)
  let proj₂₃ : Ω → (Fin m → α) × (Fin m → α) := fun p ↦ (p.2.1, p.2.2)
  let proj₁₃ : Ω → (Fin m → α) × (Fin m → α) := fun p ↦ (p.1, p.2.2)
  have hmp₁₂ : MeasurePreserving proj₁₂ μProd3 μProd2 :=
    (MeasurePreserving.id μm).prod MeasureTheory.measurePreserving_fst
  have hmp₂₃ : MeasurePreserving proj₂₃ μProd3 μProd2 :=
    MeasureTheory.measurePreserving_snd
  have hmp₁₃ : MeasurePreserving proj₁₃ μProd3 μProd2 :=
    (MeasurePreserving.id μm).prod MeasureTheory.measurePreserving_snd
  have hlp₁₂ : MeasureTheory.lpNorm (ov ∘ proj₁₂) q μProd3 = MeasureTheory.lpNorm ov q μProd2 :=
    lpNorm_comp_measurePreserving hmp₁₂ hov_meas hq
  have hlp₂₃ : MeasureTheory.lpNorm (ov ∘ proj₂₃) q μProd3 = MeasureTheory.lpNorm ov q μProd2 :=
    lpNorm_comp_measurePreserving hmp₂₃ hov_meas hq
  have hlp₁₃ : MeasureTheory.lpNorm (ov ∘ proj₁₃) q μProd3 = MeasureTheory.lpNorm ov q μProd2 :=
    lpNorm_comp_measurePreserving hmp₁₃ hov_meas hq
  have hmem₁₂ : MemLp (ov ∘ proj₁₂) q μProd3 :=
    MemLp.of_bound (hov_meas.comp hmp₁₂.measurable).aestronglyMeasurable 1
      (ae_of_all μProd3 fun p ↦ by
        rw [Function.comp_apply, Real.norm_of_nonneg measureReal_nonneg]
        exact (measureReal_mono (subset_univ _)).trans_eq probReal_univ)
  have hmem₂₃ : MemLp (ov ∘ proj₂₃) q μProd3 :=
    MemLp.of_bound (hov_meas.comp hmp₂₃.measurable).aestronglyMeasurable 1
      (ae_of_all μProd3 fun p ↦ by
        rw [Function.comp_apply, Real.norm_of_nonneg measureReal_nonneg]
        exact (measureReal_mono (subset_univ _)).trans_eq probReal_univ)
  have hmem₁₃ : MemLp (ov ∘ proj₁₃) q μProd3 :=
    MemLp.of_bound (hov_meas.comp hmp₁₃.measurable).aestronglyMeasurable 1
      (ae_of_all μProd3 fun p ↦ by
        rw [Function.comp_apply, Real.norm_of_nonneg measureReal_nonneg]
        exact (measureReal_mono (subset_univ _)).trans_eq probReal_univ)
  have hpt_le : ∀ p : Ω, ‖Z p‖ ≤ (ov ∘ proj₁₂ + ov ∘ proj₂₃ + ov ∘ proj₁₃) p := fun p ↦ by
    rw [Real.norm_of_nonneg (errProb_nonneg P _ _)]
    dsimp only [Function.comp_apply, Pi.add_apply, ov, proj₁₂, proj₂₃, proj₁₃, A]
    simp_rw [errorSetSelector_def]
    exact errProb_majThree_le P (sel p.1) (sel p.2.1) (sel p.2.2) fStar
  have hmono : MeasureTheory.lpNorm Z q μProd3 ≤
      MeasureTheory.lpNorm (ov ∘ proj₁₂ + ov ∘ proj₂₃ + ov ∘ proj₁₃) q μProd3 :=
    MeasureTheory.lpNorm_mono_real ((hmem₁₂.add hmem₂₃).add hmem₁₃) hpt_le
  have hq_ge1 : (1 : ℝ≥0∞) ≤ (q : ℝ≥0∞) := by exact_mod_cast hq
  have htri1 : MeasureTheory.lpNorm ((ov ∘ proj₁₂ + ov ∘ proj₂₃) + ov ∘ proj₁₃) q μProd3 ≤
      MeasureTheory.lpNorm (ov ∘ proj₁₂ + ov ∘ proj₂₃) q μProd3 +
        MeasureTheory.lpNorm (ov ∘ proj₁₃) q μProd3 :=
    MeasureTheory.lpNorm_add_le (hmem₁₂.add hmem₂₃) hq_ge1
  have htri2 : MeasureTheory.lpNorm (ov ∘ proj₁₂ + ov ∘ proj₂₃) q μProd3 ≤
      MeasureTheory.lpNorm (ov ∘ proj₁₂) q μProd3 +
        MeasureTheory.lpNorm (ov ∘ proj₂₃) q μProd3 :=
    MeasureTheory.lpNorm_add_le hmem₁₂ hq_ge1
  have hsum_le : MeasureTheory.lpNorm Z q μProd3 ≤
      3 * (62400 * (((d : ℝ) + (q : ℝ)) / (m : ℝ))) := by
    calc MeasureTheory.lpNorm Z q μProd3
        ≤ MeasureTheory.lpNorm ((ov ∘ proj₁₂ + ov ∘ proj₂₃) + ov ∘ proj₁₃) q μProd3 := hmono
      _ ≤ MeasureTheory.lpNorm (ov ∘ proj₁₂ + ov ∘ proj₂₃) q μProd3 +
            MeasureTheory.lpNorm (ov ∘ proj₁₃) q μProd3 := htri1
      _ ≤ (MeasureTheory.lpNorm (ov ∘ proj₁₂) q μProd3 +
            MeasureTheory.lpNorm (ov ∘ proj₂₃) q μProd3) +
            MeasureTheory.lpNorm (ov ∘ proj₁₃) q μProd3 := by linarith
      _ = 3 * MeasureTheory.lpNorm ov q μProd2 := by
            rw [hlp₁₂, hlp₂₃, hlp₁₃]
            ring
      _ ≤ 3 * (62400 * (((d : ℝ) + (q : ℝ)) / (m : ℝ))) := by linarith
  refine hsum_le.trans_eq ?_
  push_cast
  ring

private lemma probReal_gt_le_exp_neg_of_lpNorm_le {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    {Z : Ω → ℝ} (hZ_meas : Measurable Z) (hZ_nn : ∀ ω, 0 ≤ Z ω) (hZ_le1 : ∀ ω, Z ω ≤ 1)
    {q : ℕ} (hq : 1 ≤ q) {M c : ℝ} (hM_nn : 0 ≤ M)
    (hlp : MeasureTheory.lpNorm Z q μ ≤ M) (hc_pos : 0 < c)
    (hec : Real.exp 1 * M ≤ c) :
    μ.real {ω : Ω | c < Z ω} ≤ Real.exp (-(q : ℝ)) := by
  have hq0 : ((q : ℝ≥0∞)) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hq_top : ((q : ℝ≥0∞)) ≠ ∞ := ENNReal.natCast_ne_top q
  have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  have hZq_int : Integrable (fun ω ↦ Z ω ^ q) μ := by
    refine (integrable_const (1 : ℝ)).mono' (hZ_meas.pow_const q).aestronglyMeasurable
      (ae_of_all μ fun ω ↦ ?_)
    have hnn : 0 ≤ Z ω ^ q := pow_nonneg (hZ_nn ω) q
    rw [Real.norm_of_nonneg hnn]
    exact pow_le_one₀ (hZ_nn ω) (hZ_le1 ω)
  have hlp_eq : MeasureTheory.lpNorm Z q μ = (∫ ω, Z ω ^ q ∂μ) ^ (q : ℝ)⁻¹ := by
    rw [MeasureTheory.lpNorm_eq_integral_norm_rpow_toReal (p := (q : ℝ≥0∞)) hq0 hq_top
      hZ_meas.aestronglyMeasurable, ENNReal.toReal_natCast]
    congr 1
    refine integral_congr_ae (ae_of_all μ fun ω ↦ ?_)
    dsimp only
    rw [Real.norm_of_nonneg (hZ_nn ω), Real.rpow_natCast]
  have hint_le : ∫ ω, Z ω ^ q ∂μ ≤ M ^ q := by
    have hpow_le : ((∫ ω, Z ω ^ q ∂μ) ^ (q : ℝ)⁻¹) ^ (q : ℝ) ≤ M ^ (q : ℝ) :=
      Real.rpow_le_rpow (Real.rpow_nonneg (integral_nonneg fun ω ↦ pow_nonneg (hZ_nn ω) q) _)
        (hlp_eq ▸ hlp) hq_pos.le
    have hL : ((∫ ω, Z ω ^ q ∂μ) ^ (q : ℝ)⁻¹) ^ (q : ℝ) = ∫ ω, Z ω ^ q ∂μ := by
      rw [← Real.rpow_mul (integral_nonneg fun ω ↦ pow_nonneg (hZ_nn ω) q),
        inv_mul_cancel₀ hq_pos.ne', Real.rpow_one]
    have hR : M ^ (q : ℝ) = M ^ q := Real.rpow_natCast M q
    linarith
  have hmarkov := mul_meas_ge_le_integral_of_nonneg
    (ae_of_all μ fun ω ↦ pow_nonneg (hZ_nn ω) q) hZq_int (c ^ q)
  have hsub : {ω : Ω | c < Z ω} ⊆ {ω : Ω | c ^ q ≤ Z ω ^ q} := fun ω hω ↦
    pow_le_pow_left₀ hc_pos.le (le_of_lt hω) q
  have hcq_pos : 0 < c ^ q := pow_pos hc_pos q
  have hmeas_cq : c ^ q * μ.real {ω : Ω | c < Z ω} ≤ M ^ q :=
    (mul_le_mul_of_nonneg_left (measureReal_mono hsub (measure_ne_top μ _))
      hcq_pos.le).trans (hmarkov.trans hint_le)
  by_cases hM0 : M = 0
  · subst hM0
    have hq_ne0 : q ≠ 0 := by omega
    rw [zero_pow hq_ne0] at hmeas_cq
    have hzero : μ.real {ω : Ω | c < Z ω} ≤ 0 :=
      nonpos_of_mul_nonpos_right hmeas_cq hcq_pos
    exact hzero.trans (Real.exp_pos _).le
  · have hM_pos : 0 < M := lt_of_le_of_ne hM_nn (Ne.symm hM0)
    have heM_pos : 0 < Real.exp 1 * M := mul_pos (Real.exp_pos 1) hM_pos
    have hpow_le : (Real.exp 1 * M) ^ q ≤ c ^ q := pow_le_pow_left₀ heM_pos.le hec q
    have hprod_le : (Real.exp 1 * M) ^ q * μ.real {ω : Ω | c < Z ω} ≤ M ^ q :=
      (mul_le_mul_of_nonneg_right hpow_le measureReal_nonneg).trans hmeas_cq
    rw [mul_pow, mul_assoc, mul_comm (M ^ q) (μ.real _), ← mul_assoc] at hprod_le
    have hMq_pos : 0 < M ^ q := pow_pos hM_pos q
    have hexp_le : Real.exp 1 ^ q * μ.real {ω : Ω | c < Z ω} ≤ 1 :=
      (mul_le_mul_iff_left₀ hMq_pos).mp (hprod_le.trans_eq (one_mul (M ^ q)).symm)
    have hexpq_pos : 0 < Real.exp 1 ^ q := pow_pos (Real.exp_pos 1) q
    rw [← le_div_iff₀' hexpq_pos, one_div, ← Real.exp_nat_mul, ← Real.exp_neg, mul_one] at hexp_le
    exact hexp_le

/-- **Product-block version of Theorem `thm:main` (`arXiv:2606.13614v1`)**:
for independent training blocks $(S_1, S_2, S_3) \sim P^{\otimes m} \otimes P^{\otimes m} \otimes
P^{\otimes m}$ ($m \ge 1$, $n = 3m$), every $\delta \in (0, 1)$, and every $f^\star \in
\mathcal{F}$,
\[
  \mathbb{P}\left(\mathrm{err}_P\bigl(\mathrm{Maj}(\widehat f_{S_1}, \widehat f_{S_2},
    \widehat f_{S_3})\bigr) \le 10^7\,\frac{d + \log(1/\delta)}{n}\right) \ge 1 - \delta.
\] -/
theorem majority_pac_bound_prod {α : Type*} [MeasurableSpace α]
    {ℱ : Set (α → Fin 2)} {d m : ℕ} (hd : 1 ≤ d) (hm : 1 ≤ m)
    (hvc : ProbabilityTheory.conceptVCDim ℱ = (d : ℕ∞))
    (hℱ_meas : ∀ f ∈ ℱ, Measurable f)
    (hsep : ProbabilityTheory.HasCountablePointwiseDense
      (ProbabilityTheory.indicatorClass (ProbabilityTheory.conceptSupportClass ℱ)))
    (P : Measure α) [IsProbabilityMeasure P]
    {fStar : α → Fin 2} (hfStar : fStar ∈ ℱ)
    (sel : (Fin m → α) → (α → Fin 2))
    (hsel_mem : ∀ S, sel S ∈ ℱ)
    (hsel_cons : ∀ S (i : Fin m), sel S (S i) = fStar (S i))
    (hsel_meas : Measurable (fun p : (Fin m → α) × α ↦ sel p.1 p.2))
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    1 - δ ≤ ((Measure.pi fun _ : Fin m ↦ P).prod
        ((Measure.pi fun _ : Fin m ↦ P).prod (Measure.pi fun _ : Fin m ↦ P))).real
      {p : (Fin m → α) × (Fin m → α) × (Fin m → α) |
        errProb P (majThree (sel p.1) (sel p.2.1) (sel p.2.2)) fStar ≤
          10 ^ 7 * (((d : ℝ) + Real.log (1 / δ)) / ((3 * m : ℕ) : ℝ))} := by
  let Ω := (Fin m → α) × (Fin m → α) × (Fin m → α)
  let μm : Measure (Fin m → α) := Measure.pi fun _ : Fin m ↦ P
  let μProd3 : Measure Ω := μm.prod (μm.prod μm)
  let q : ℕ := Nat.ceil (Real.log (1 / δ))
  have hlog_pos : 0 < Real.log (1 / δ) := Real.log_pos ((one_lt_div hδ0).mpr hδ1)
  have hq_ge1 : 1 ≤ q := Nat.one_le_ceil_iff.mpr hlog_pos
  have hq_lt : (q : ℝ) < Real.log (1 / δ) + 1 := Nat.ceil_lt_add_one hlog_pos.le
  have hd1 : (1 : ℝ) ≤ d := Nat.one_le_cast.mpr hd
  have hdq_le : (d : ℝ) + (q : ℝ) ≤ 2 * ((d : ℝ) + Real.log (1 / δ)) := by linarith
  let M : ℝ := 561600 * (((d : ℝ) + (q : ℝ)) / ((3 * m : ℕ) : ℝ))
  let c : ℝ := 10 ^ 7 * (((d : ℝ) + Real.log (1 / δ)) / ((3 * m : ℕ) : ℝ))
  have hm_pos : (0 : ℝ) < ((3 * m : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hM_nn : 0 ≤ M := by
    have h1 : (0 : ℝ) ≤ (d : ℝ) + (q : ℝ) := by positivity
    positivity
  have hc_pos : 0 < c := by
    have h1 : 0 < (d : ℝ) + Real.log (1 / δ) := by linarith
    positivity
  have hec : Real.exp 1 * M ≤ c := by
    have hexp_le : Real.exp 1 ≤ 3 := Real.exp_one_lt_three.le
    have hdiv_le : ((d : ℝ) + (q : ℝ)) / ((3 * m : ℕ) : ℝ) ≤
        2 * (((d : ℝ) + Real.log (1 / δ)) / ((3 * m : ℕ) : ℝ)) := by
      rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_right hdq_le hm_pos.le
    calc Real.exp 1 * M
        ≤ 3 * (561600 * (((d : ℝ) + (q : ℝ)) / ((3 * m : ℕ) : ℝ))) :=
          mul_le_mul_of_nonneg_right hexp_le hM_nn
      _ = 1684800 * (((d : ℝ) + (q : ℝ)) / ((3 * m : ℕ) : ℝ)) := by ring
      _ ≤ 1684800 * (2 * (((d : ℝ) + Real.log (1 / δ)) / ((3 * m : ℕ) : ℝ))) :=
          mul_le_mul_of_nonneg_left hdiv_le (by norm_num)
      _ = 3369600 * (((d : ℝ) + Real.log (1 / δ)) / ((3 * m : ℕ) : ℝ)) := by ring
      _ ≤ 10 ^ 7 * (((d : ℝ) + Real.log (1 / δ)) / ((3 * m : ℕ) : ℝ)) := by
          have hnonneg : 0 ≤ ((d : ℝ) + Real.log (1 / δ)) / ((3 * m : ℕ) : ℝ) :=
            div_nonneg (by linarith) hm_pos.le
          nlinarith
  let Z : Ω → ℝ := fun p ↦ errProb P (majThree (sel p.1) (sel p.2.1) (sel p.2.2)) fStar
  have hZ_meas : Measurable Z :=
    measurable_errProb_majThree P sel hsel_meas (hℱ_meas fStar hfStar)
  have hlp : MeasureTheory.lpNorm Z q μProd3 ≤ M :=
    majority_errProb_lpNorm_le hd hm hq_ge1 hvc hℱ_meas hsep P hfStar sel
      hsel_mem hsel_cons hsel_meas
  have htail : μProd3.real {p : Ω | c < Z p} ≤ Real.exp (-(q : ℝ)) :=
    probReal_gt_le_exp_neg_of_lpNorm_le μProd3 hZ_meas
      (fun p ↦ errProb_nonneg P _ _) (fun p ↦ errProb_le_one P _ _) hq_ge1 hM_nn hlp hc_pos hec
  have hexp_q_le : Real.exp (-(q : ℝ)) ≤ δ := by
    have hlog_eq : Real.exp (-Real.log (1 / δ)) = δ := by
      rw [Real.exp_neg, Real.exp_log (one_div_pos.mpr hδ0)]
      simp
    rw [← hlog_eq]
    exact Real.exp_le_exp.mpr (neg_le_neg (Nat.le_ceil (Real.log (1 / δ))))
  have hcompl_eq : {p : Ω | c < Z p}ᶜ = {p : Ω | Z p ≤ c} := by
    ext p
    simp [not_lt]
  have hmeas_gt : MeasurableSet {p : Ω | c < Z p} :=
    measurableSet_lt measurable_const hZ_meas
  rw [← hcompl_eq, probReal_compl_eq_one_sub hmeas_gt]
  linarith

/-- **Theorem `thm:main` (`arXiv:2606.13614v1`, Majority-of-Three is Optimal)**:
Let $\mathcal{F} \subseteq \{0, 1\}^{\mathcal{X}}$ be a measurable binary concept class of VC
dimension $d \ge 1$ whose indicator class admits a countable pointwise-dense subclass, and let
$\mathcal{A}$ be a fixed deterministic consistent selector mapping labeled samples $(S, y) \in
(\mathcal{X} \times \{0, 1\})^m$ ($m \ge 1$) to classifiers in $\mathcal{F}$. Given a sample of
size $n = 3m$ drawn from $P^{\otimes n}$, split it into three independent blocks $S_1, S_2, S_3$
of equal size $m$ and set $\widehat f_i = \mathcal{A}(S_i, f^\star(S_i))$. Then for every
$\delta \in (0, 1)$, every probability distribution $P$ on $\mathcal{X}$, and every target
$f^\star \in \mathcal{F}$,
\[
  \mathbb{P}\left(\mathrm{err}_P\bigl(\mathrm{Maj}(\widehat f_1, \widehat f_2, \widehat f_3)\bigr)
    \le 10^7\,\frac{d + \log(1/\delta)}{n}\right) \ge 1 - \delta.
\] -/
theorem majority_pac_bound {α : Type*} [MeasurableSpace α]
    {ℱ : Set (α → Fin 2)} {d m : ℕ} (hd : 1 ≤ d) (hm : 1 ≤ m)
    (hvc : ProbabilityTheory.conceptVCDim ℱ = (d : ℕ∞))
    (hℱ_meas : ∀ f ∈ ℱ, Measurable f)
    (hsep : ProbabilityTheory.HasCountablePointwiseDense
      (ProbabilityTheory.indicatorClass (ProbabilityTheory.conceptSupportClass ℱ)))
    (alg : (Fin m → α × Fin 2) → (α → Fin 2))
    (halg_mem : ∀ L, (∃ f ∈ ℱ, ∀ i : Fin m, f (L i).1 = (L i).2) → alg L ∈ ℱ)
    (halg_cons : ∀ L, (∃ f ∈ ℱ, ∀ i : Fin m, f (L i).1 = (L i).2) →
      ∀ i : Fin m, alg L (L i).1 = (L i).2)
    (halg_meas : Measurable (fun p : (Fin m → α × Fin 2) × α ↦ alg p.1 p.2))
    (P : Measure α) [IsProbabilityMeasure P]
    {fStar : α → Fin 2} (hfStar : fStar ∈ ℱ)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    let fHat : (Fin m → α) → (α → Fin 2) := fun S ↦ alg (fun i ↦ (S i, fStar (S i)))
    1 - δ ≤ (Measure.pi fun _ : Fin (3 * m) ↦ P).real
      {S : Fin (3 * m) → α |
        errProb P (majThree (fHat (sampleBlock₁ S)) (fHat (sampleBlock₂ S))
          (fHat (sampleBlock₃ S))) fStar ≤
          10 ^ 7 * (((d : ℝ) + Real.log (1 / δ)) / ((3 * m : ℕ) : ℝ))} := by
  intro fHat
  have hfStar_meas : Measurable fStar := hℱ_meas fStar hfStar
  have hreal : ∀ S : Fin m → α, ∃ f ∈ ℱ, ∀ i : Fin m, f (S i) = fStar (S i) :=
    fun _ ↦ ⟨fStar, hfStar, fun _ ↦ rfl⟩
  have hsel_mem : ∀ S, fHat S ∈ ℱ := fun S ↦ halg_mem (fun i ↦ (S i, fStar (S i))) (hreal S)
  have hsel_cons : ∀ S (i : Fin m), fHat S (S i) = fStar (S i) :=
    fun S i ↦ halg_cons (fun j ↦ (S j, fStar (S j))) (hreal S) i
  have hsel_meas : Measurable (fun p : (Fin m → α) × α ↦ fHat p.1 p.2) := by
    have hmap : Measurable (fun p : (Fin m → α) × α ↦
        ((fun i : Fin m ↦ (p.1 i, fStar (p.1 i))), p.2)) :=
      (measurable_pi_iff.mpr fun i ↦
        (measurable_pi_apply i).comp measurable_fst |>.prodMk
          (hfStar_meas.comp ((measurable_pi_apply i).comp measurable_fst))).prodMk measurable_snd
    exact halg_meas.comp hmap
  have hprod := majority_pac_bound_prod hd hm hvc hℱ_meas hsep P hfStar fHat
    hsel_mem hsel_cons hsel_meas hδ0 hδ1
  let c : ℝ := 10 ^ 7 * (((d : ℝ) + Real.log (1 / δ)) / ((3 * m : ℕ) : ℝ))
  let E : Set ((Fin m → α) × (Fin m → α) × (Fin m → α)) :=
    {p | errProb P (majThree (fHat p.1) (fHat p.2.1) (fHat p.2.2)) fStar ≤ c}
  have hE_meas : MeasurableSet E :=
    measurableSet_le (measurable_errProb_majThree P fHat hsel_meas hfStar_meas) measurable_const
  have hpre : (splitSample₃ m ⁻¹' E) =
      {S : Fin (3 * m) → α |
        errProb P (majThree (fHat (sampleBlock₁ S)) (fHat (sampleBlock₂ S))
          (fHat (sampleBlock₃ S))) fStar ≤ c} := by
    ext S
    simp [E, splitSample₃]
  have hmp_eq : ((Measure.pi fun _ : Fin m ↦ P).prod
      ((Measure.pi fun _ : Fin m ↦ P).prod (Measure.pi fun _ : Fin m ↦ P))).real E =
      (Measure.pi fun _ : Fin (3 * m) ↦ P).real (splitSample₃ m ⁻¹' E) :=
    ((measurePreserving_splitSample₃ P m).measureReal_preimage hE_meas.nullMeasurableSet).symm
  rw [← hpre, ← hmp_eq]
  exact hprod

end MainTheorem

/-! ### 3. Non-Degenerate Intended-Domain Witness -/

section Witness

/-- Binary concept class of closed left half-rays $\{\mathbf{1}_{(-\infty, t]} : t \in \mathbb{R}\}$
on $\mathbb{R}$. -/
def halfRayConcepts : Set (ℝ → Fin 2) :=
  Set.range fun t : ℝ ↦ fun x : ℝ ↦ if x ≤ t then 1 else 0

/-- Definitional expansion of `halfRayConcepts`. -/
theorem halfRayConcepts_def :
    halfRayConcepts = Set.range fun t : ℝ ↦ fun x : ℝ ↦ if x ≤ t then 1 else 0 := by
  rw [halfRayConcepts]

/-- Membership characterization for `halfRayConcepts`. -/
@[simp, grind =] theorem mem_halfRayConcepts_iff {f : ℝ → Fin 2} :
    f ∈ halfRayConcepts ↔ ∃ t : ℝ, (fun x : ℝ ↦ if x ≤ t then (1 : Fin 2) else 0) = f := by
  rw [halfRayConcepts_def]; rfl

/-- `conceptSupportClass halfRayConcepts` equals `closedLeftHalfRays`. -/
theorem conceptSupportClass_halfRayConcepts :
    ProbabilityTheory.conceptSupportClass halfRayConcepts =
      ProbabilityTheory.closedLeftHalfRays := by
  ext C
  simp only [mem_conceptSupportClass_iff, mem_halfRayConcepts_iff,
    mem_closedLeftHalfRays_iff]
  constructor
  · rintro ⟨f, ⟨t, rfl⟩, rfl⟩
    refine ⟨t, ?_⟩
    ext x
    by_cases hx : x ≤ t <;> simp [hx]
  · rintro ⟨t, rfl⟩
    refine ⟨fun x : ℝ ↦ if x ≤ t then 1 else 0, ⟨t, rfl⟩, ?_⟩
    ext x
    by_cases hx : x ≤ t <;> simp [hx]

/-- `halfRayConcepts` has exact VC dimension `1`. -/
@[simp] theorem conceptVCDim_halfRayConcepts :
    ProbabilityTheory.conceptVCDim halfRayConcepts = 1 := by
  rw [conceptVCDim_def, conceptSupportClass_halfRayConcepts, vcDim_closedLeftHalfRays]

/-- Threshold selected by empirical risk minimization on a labeled sample $L \in (\mathbb{R} \times
\mathrm{Fin}\,2)^m$ ($m \ge 1$): the maximum positive-labeled point when one exists, and
$\min_i x_i - 1$ otherwise. -/
def halfRayThreshold {m : ℕ} (hm : 1 ≤ m) (L : Fin m → ℝ × Fin 2) : ℝ :=
  let pos := Finset.univ.filter fun i : Fin m ↦ (L i).2 = 1
  if hpos : pos.Nonempty then
    pos.sup' hpos (fun i ↦ (L i).1)
  else
    Finset.univ.inf' ⟨⟨0, hm⟩, Finset.mem_univ _⟩ (fun i ↦ (L i).1) - 1

/-- Definitional expansion of `halfRayThreshold`. -/
theorem halfRayThreshold_def {m : ℕ} (hm : 1 ≤ m) (L : Fin m → ℝ × Fin 2) :
    halfRayThreshold hm L =
      let pos := Finset.univ.filter fun i : Fin m ↦ (L i).2 = 1
      if hpos : pos.Nonempty then
        pos.sup' hpos (fun i ↦ (L i).1)
      else
        Finset.univ.inf' ⟨⟨0, hm⟩, Finset.mem_univ _⟩ (fun i ↦ (L i).1) - 1 := by
  rw [halfRayThreshold]

/-- Deterministic consistent selector for `halfRayConcepts`. -/
def halfRaySelector {m : ℕ} (hm : 1 ≤ m) (L : Fin m → ℝ × Fin 2) : ℝ → Fin 2 :=
  fun x ↦ if x ≤ halfRayThreshold hm L then 1 else 0

/-- Definitional expansion of `halfRaySelector`. -/
theorem halfRaySelector_def {m : ℕ} (hm : 1 ≤ m) (L : Fin m → ℝ × Fin 2) :
    halfRaySelector hm L = fun x ↦ if x ≤ halfRayThreshold hm L then 1 else 0 := by
  unfold halfRaySelector; rfl

private lemma measurable_finset_sup' {Ω : Type*} [MeasurableSpace Ω] {ι : Type*}
    (s : Finset ι) (hs : s.Nonempty) (f : ι → Ω → ℝ) (hf : ∀ i ∈ s, Measurable (f i)) :
    Measurable (fun ω ↦ s.sup' hs (fun i ↦ f i ω)) := by
  classical
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a =>
    simpa using hf a (Finset.mem_singleton_self a)
  | cons a s ha hs ih =>
    have heq : (fun ω ↦ (Finset.cons a s ha).sup' ⟨a, Finset.mem_cons_self a s⟩
        (fun i ↦ f i ω)) = fun ω ↦ f a ω ⊔ s.sup' hs (fun i ↦ f i ω) := by
      ext ω
      exact Finset.sup'_cons hs (fun i ↦ f i ω)
    rw [heq]
    exact (hf a (Finset.mem_cons_self a s)).sup
      (ih fun i hi ↦ hf i (Finset.mem_cons_of_mem hi))

private lemma measurable_finset_inf' {Ω : Type*} [MeasurableSpace Ω] {ι : Type*}
    (s : Finset ι) (hs : s.Nonempty) (f : ι → Ω → ℝ) (hf : ∀ i ∈ s, Measurable (f i)) :
    Measurable (fun ω ↦ s.inf' hs (fun i ↦ f i ω)) := by
  classical
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a =>
    simpa using hf a (Finset.mem_singleton_self a)
  | cons a s ha hs ih =>
    have heq : (fun ω ↦ (Finset.cons a s ha).inf' ⟨a, Finset.mem_cons_self a s⟩
        (fun i ↦ f i ω)) = fun ω ↦ f a ω ⊓ s.inf' hs (fun i ↦ f i ω) := by
      ext ω
      exact Finset.inf'_cons hs (fun i ↦ f i ω)
    rw [heq]
    exact (hf a (Finset.mem_cons_self a s)).inf
      (ih fun i hi ↦ hf i (Finset.mem_cons_of_mem hi))

/-- **Concrete non-degenerate intended-domain witness for `majority_pac_bound`**:
on $\mathcal{X} = \mathbb{R}$ equipped with the uniform probability measure on $[0, 1]$, the
uncountable concept class `halfRayConcepts` ($\mathrm{VC} = 1$), the non-constant target
$f^\star = \mathbf{1}_{(-\infty, 1/2]}$, and the explicit empirical-threshold selector
`halfRaySelector`, all hypotheses of `majority_pac_bound` hold simultaneously and the PAC
bound holds for every block size $m \ge 1$ and confidence $\delta \in (0, 1)$. -/
theorem exists_nontrivial_majority_pac_witness {m : ℕ} (hm : 1 ≤ m)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    let P : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) 1)
    let fStar : ℝ → Fin 2 := fun x ↦ if x ≤ 1 / 2 then 1 else 0
    let fHat : (Fin m → ℝ) → (ℝ → Fin 2) :=
      fun S ↦ halfRaySelector hm (fun i ↦ (S i, fStar (S i)))
    IsProbabilityMeasure P ∧
      ProbabilityTheory.conceptVCDim halfRayConcepts = 1 ∧
      fStar ∈ halfRayConcepts ∧
      (∀ L, halfRaySelector hm L ∈ halfRayConcepts) ∧
      (∀ L, (∃ f ∈ halfRayConcepts, ∀ i : Fin m, f (L i).1 = (L i).2) →
        ∀ i : Fin m, halfRaySelector hm L (L i).1 = (L i).2) ∧
      1 - δ ≤ (Measure.pi fun _ : Fin (3 * m) ↦ P).real
        {S : Fin (3 * m) → ℝ |
          errProb P (majThree (fHat (sampleBlock₁ S)) (fHat (sampleBlock₂ S))
            (fHat (sampleBlock₃ S))) fStar ≤
            10 ^ 7 * (((1 : ℝ) + Real.log (1 / δ)) / ((3 * m : ℕ) : ℝ))} := by
  intro P fStar fHat
  have hP : IsProbabilityMeasure P := ⟨by simp [P, Real.volume_Icc]⟩
  have hfStar_mem : fStar ∈ halfRayConcepts := mem_halfRayConcepts_iff.mpr ⟨1 / 2, rfl⟩
  have hℱ_meas : ∀ f ∈ halfRayConcepts, Measurable f := by
    rintro f hf
    obtain ⟨t, rfl⟩ := mem_halfRayConcepts_iff.mp hf
    exact measurable_const.ite measurableSet_Iic measurable_const
  have hsep_ray : ProbabilityTheory.HasCountablePointwiseDense
      (ProbabilityTheory.indicatorClass ProbabilityTheory.closedLeftHalfRays) := by
    refine ⟨(fun q : ℚ ↦ (Set.Iic (q : ℝ)).indicator (1 : ℝ → ℝ)) '' Set.univ, ?_,
      (Set.countable_univ.image _), ?_⟩
    · rintro _ ⟨q, _, rfl⟩
      exact ⟨Set.Iic (q : ℝ), ⟨q, rfl⟩, rfl⟩
    · rintro _ ⟨_, ⟨t, rfl⟩, rfl⟩
      obtain ⟨u, _, hu_gt, hu_tend⟩ := exists_seq_rat_strictAnti_tendsto t
      refine ⟨fun k ↦ (Set.Iic (u k : ℝ)).indicator (1 : ℝ → ℝ),
        fun k ↦ ⟨u k, mem_univ _, rfl⟩, fun x ↦ ?_⟩
      dsimp only
      by_cases hxt : x ≤ t
      · have hev : ∀ k, (Set.Iic (u k : ℝ)).indicator (1 : ℝ → ℝ) x = 1 := fun k ↦
          indicator_of_mem (hxt.trans (hu_gt k).le) 1
        simp [hev, hxt]
      · have htx : t < x := lt_of_not_ge hxt
        have hev : ∀ᶠ k in atTop, (Set.Iic (u k : ℝ)).indicator (1 : ℝ → ℝ) x = 0 :=
          (hu_tend.eventually (eventually_lt_nhds htx)).mono fun k hk ↦
            indicator_of_notMem (not_le_of_gt hk) 1
        have hzero : (Set.Iic t).indicator (1 : ℝ → ℝ) x = 0 := indicator_of_notMem hxt 1
        rw [hzero]
        exact tendsto_const_nhds.congr' (hev.mono fun k hk ↦ hk.symm)
  have hsep : ProbabilityTheory.HasCountablePointwiseDense
      (ProbabilityTheory.indicatorClass
        (ProbabilityTheory.conceptSupportClass halfRayConcepts)) := by
    rwa [conceptSupportClass_halfRayConcepts]
  have halg_mem : ∀ L, halfRaySelector hm L ∈ halfRayConcepts := fun L ↦
    mem_halfRayConcepts_iff.mpr ⟨halfRayThreshold hm L, by rw [halfRaySelector_def]⟩
  have halg_cons : ∀ L, (∃ f ∈ halfRayConcepts, ∀ i : Fin m, f (L i).1 = (L i).2) →
      ∀ i : Fin m, halfRaySelector hm L (L i).1 = (L i).2 := by
    rintro L ⟨_, hf, hagree⟩ i
    obtain ⟨tStar, rfl⟩ := mem_halfRayConcepts_iff.mp hf
    rw [halfRaySelector_def]
    let pos := Finset.univ.filter fun j : Fin m ↦ (L j).2 = 1
    by_cases hpos : pos.Nonempty
    · have hthresh : halfRayThreshold hm L = pos.sup' hpos (fun j ↦ (L j).1) := by
        simp [halfRayThreshold_def, pos, hpos]
      rw [hthresh]
      rcases (by omega : (L i).2 = 0 ∨ (L i).2 = 1) with hi0 | hi1
      · have hi_gt : tStar < (L i).1 := by
          by_contra! hle
          have h1 : (if (L i).1 ≤ tStar then (1 : Fin 2) else 0) = 1 := ite_eq_left hle
          have h2 : (if (L i).1 ≤ tStar then (1 : Fin 2) else 0) = (L i).2 := hagree i
          rw [hi0] at h2
          exact absurd (h1.symm.trans h2) (by decide)
        have hsup_le : pos.sup' hpos (fun j ↦ (L j).1) ≤ tStar := by
          refine Finset.sup'_le hpos _ fun j hj ↦ ?_
          rw [Finset.mem_filter] at hj
          by_contra! hgt
          have h0 : (if (L j).1 ≤ tStar then (1 : Fin 2) else 0) = 0 :=
            ite_eq_right (not_le_of_gt hgt)
          have h2 : (if (L j).1 ≤ tStar then (1 : Fin 2) else 0) = (L j).2 := hagree j
          rw [hj.2] at h2
          exact absurd (h0.symm.trans h2) (by decide)
        have hnot : ¬ (L i).1 ≤ pos.sup' hpos (fun j ↦ (L j).1) :=
          not_le_of_gt (lt_of_le_of_lt hsup_le hi_gt)
        simp [hnot, hi0]
      · have hi_mem : i ∈ pos := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi1⟩
        have hle : (L i).1 ≤ pos.sup' hpos (fun j ↦ (L j).1) :=
          Finset.le_sup' (fun j ↦ (L j).1) hi_mem
        simp [hle, hi1]
    · have hthresh : halfRayThreshold hm L =
          Finset.univ.inf' ⟨⟨0, hm⟩, Finset.mem_univ _⟩ (fun j ↦ (L j).1) - 1 := by
        simp [halfRayThreshold_def, pos, hpos]
      have hi_not_pos : i ∉ pos := fun hi ↦ hpos ⟨i, hi⟩
      have hi_ne1 : (L i).2 ≠ 1 := by
        simpa [pos] using hi_not_pos
      have hi0 : (L i).2 = 0 := by omega
      have hinf_le : Finset.univ.inf' ⟨⟨0, hm⟩, Finset.mem_univ _⟩ (fun j ↦ (L j).1) ≤ (L i).1 :=
        Finset.inf'_le (fun j ↦ (L j).1) (Finset.mem_univ i)
      have hnot : ¬ (L i).1 ≤ halfRayThreshold hm L := by
        rw [hthresh]
        linarith
      simp [hnot, hi0]
  have halg_meas : Measurable (fun p : (Fin m → ℝ × Fin 2) × ℝ ↦ halfRaySelector hm p.1 p.2) := by
    let labels : (Fin m → ℝ × Fin 2) → (Fin m → Fin 2) := fun L i ↦ (L i).2
    have hlabels_meas : Measurable labels :=
      measurable_pi_iff.mpr fun i ↦ measurable_snd.comp (measurable_pi_apply i)
    let branch : (Fin m → Fin 2) → (Fin m → ℝ × Fin 2) → ℝ := fun y L ↦
      let pos := Finset.univ.filter fun i : Fin m ↦ y i = 1
      if hpos : pos.Nonempty then
        pos.sup' hpos (fun i ↦ (L i).1)
      else
        Finset.univ.inf' ⟨⟨0, hm⟩, Finset.mem_univ _⟩ (fun i ↦ (L i).1) - 1
    have hbranch_meas : ∀ y : Fin m → Fin 2, Measurable (branch y) := fun y ↦ by
      dsimp only [branch]
      split_ifs with hpos
      · exact measurable_finset_sup' _ hpos _ fun i _ ↦
          measurable_fst.comp (measurable_pi_apply i)
      · exact (measurable_finset_inf' _ ⟨⟨0, hm⟩, Finset.mem_univ _⟩ _ fun i _ ↦
          measurable_fst.comp (measurable_pi_apply i)).sub measurable_const
    have hthresh_eq : halfRayThreshold hm = fun L ↦ branch (labels L) L := by
      ext L
      rw [halfRayThreshold_def]
    have hthresh_meas : Measurable (halfRayThreshold hm) := by
      rw [hthresh_eq]
      intro s hs
      have hpre : (fun L ↦ branch (labels L) L) ⁻¹' s =
          ⋃ y : Fin m → Fin 2, (labels ⁻¹' {y}) ∩ (branch y ⁻¹' s) := by
        ext L
        simp
      rw [hpre]
      exact MeasurableSet.iUnion fun y ↦
        (hlabels_meas (measurableSet_singleton y)).inter (hbranch_meas y hs)
    have hpred : MeasurableSet
        {p : (Fin m → ℝ × Fin 2) × ℝ | p.2 ≤ halfRayThreshold hm p.1} :=
      measurableSet_le measurable_snd (hthresh_meas.comp measurable_fst)
    have hsel_eq : (fun p : (Fin m → ℝ × Fin 2) × ℝ ↦ halfRaySelector hm p.1 p.2) =
        fun p ↦ if p.2 ≤ halfRayThreshold hm p.1 then 1 else 0 := by
      ext p; rw [halfRaySelector_def]
    rw [hsel_eq]
    exact measurable_const.ite hpred measurable_const
  have hpac := majority_pac_bound le_rfl hm conceptVCDim_halfRayConcepts hℱ_meas hsep
    (halfRaySelector hm) (fun L _ ↦ halg_mem L) halg_cons halg_meas P hfStar_mem hδ0 hδ1
  dsimp only [P, fStar, fHat] at hpac ⊢
  rw [Nat.cast_one] at hpac
  exact ⟨hP, conceptVCDim_halfRayConcepts, hfStar_mem, halg_mem, halg_cons, hpac⟩

end Witness

end Papers.arxiv_2606_13614
