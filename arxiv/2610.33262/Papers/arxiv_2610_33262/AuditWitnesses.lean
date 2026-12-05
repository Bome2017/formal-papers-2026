module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fangyuan Lin, Noah Krever, Jakub Černý,
   Lily Xu, "Not All Mislabels Are Equal: Efficient Task-Aware Auditing with Confidence
   Sequences", arXiv:2610.33262 (v1), https://arxiv.org/abs/2610.33262. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_33262.CrossCapEntropy
public import Papers.arxiv_2610_33262.BenchmarksAndSupport
public import Papers.arxiv_2610_33262.EntropyAllocation
public import Papers.arxiv_2610_33262.BayesianAndPredictions

import Mathlib.Probability.ProbabilityMassFunction.Integrals

/-!
# Non-Vacuity Witnesses on a Sequential Stratified Audit Probability Space

This module proves that the paper's hypotheses hold jointly on genuine non-degenerate mathematical
objects:

- **Sequential without-replacement audit probability space**: `(Ω, ℱ, P)` over permutations
  `Ω = Equiv.Perm (Fin 4)` with prefix filtration `ℱ`, stratified population `I = Fin 4`,
  `L = G = Bool`, and verified mislabel rate `θ⋆ = 1 / 4 ∈ (0, 1)` (`0 < H(p^\star) < log 2`).
- **Generic adaptive-policy realization**: for any valid stratified policy `stratProb` (including
  both `pasPolicy` (`alg:pas`) and `entropyPasPolicy` (`alg:entropy`) with Laplace-smoothed
  adaptive predictions `q`), the trajectory product PMF satisfies `IsAdaptiveAudit` and
  `IsProbabilityMeasure P`.
- **Joint main-theorem witnesses**: `pasAudit_nonvacuous` (instantiating `linearConfSet_coverage`
  and `gridConfSet_coverage` with strictly positive stakes and non-constant `pasPolicy`),
  `entropyAudit_nonvacuous` (instantiating `twoSidedEntropyCS_valid`,
  `supportingPlaneLowerBound_le`, and `crossGrid_entropyCS_valid` with strictly positive stakes and
  adaptive `entropyPasPolicy`), `biodiversityAndCifar_nonvacuous` (instantiating
  `BiodiversityGroups`, `worstKPrecision_eq_inf_linearScore`,
  `worstKTaxonomicRisk_eq_sup_linearScore`, `bayesCredibleInterval_default`, and
  `one_verified_record_certifies_presence`), and `unseenSpecies_nonvacuous`.

## Main declarations

- `Papers.arxiv_2610_33262.pasAudit_nonvacuous`
- `Papers.arxiv_2610_33262.entropyAudit_nonvacuous`
- `Papers.arxiv_2610_33262.biodiversityAndCifar_nonvacuous`
- `Papers.arxiv_2610_33262.unseenSpecies_nonvacuous`

## Source correspondence

- Joint non-vacuity verification across `sections/{problem,auditing_linear,pas,entropy,bayes}.tex`
  and `appendices/*.tex`.

## Formalization Notes

None.
-/

public section

open Filter Finset Function MeasureTheory ProbabilityTheory Set

namespace Papers.arxiv_2610_33262

/-! ### Non-degenerate population and finite sequential audit probability space -/

section SequentialAuditSpace

/-- Stratified 4-record binary-label witness population with two nonempty strata. -/
def witnessPop : LabeledPopulation (Fin 4) Bool Bool where
  nonemptyRecords := ⟨0⟩
  nonemptyLabels := ⟨false⟩
  submitted i := decide (2 ≤ i.1)
  stratum i := decide (2 ≤ i.1)
  stratumRow := id
  submitted_eq_stratumRow _ := rfl

/-- Ground-truth verification labels on `witnessPop` with single mislabel at index `0`. -/
def witnessVerified : Fin 4 → Bool := fun i ↦ decide (i ≠ 0)

private lemma witnessPop_mislabelScore :
    linearScore witnessPop (mislabelMatrix Bool) witnessVerified = (1 / 4 : ℝ) := by
  rw [linearScore_def]; simp only [Fintype.card_fin]; rw [Fin.sum_univ_four]
  simp [witnessPop, witnessVerified, mislabelMatrix_apply]

private lemma witnessPop_correctedProp :
    correctedProp (fun r s ↦ (confusionMatrix witnessPop witnessVerified r s : ℝ)) =
      fun s : Bool ↦ if s then (3 / 4 : ℝ) else (1 / 4 : ℝ) := by
  have hcol (s : Bool) : (∑ r : Bool, confusionMatrix witnessPop witnessVerified r s) =
      if s then 3 else 1 := by
    cases s <;> (simp only [confusionMatrix_def]; decide)
  have htot : matrixTotal (fun r t ↦ (confusionMatrix witnessPop witnessVerified r t : ℝ)) =
      (4 : ℝ) := by
    rw [matrixTotal_def]
    exact_mod_cast (sum_confusionMatrix_all witnessPop witnessVerified).trans (by decide)
  ext s
  rw [correctedProp_def, colAbundance_def, htot]
  have hcolr : (∑ r : Bool, (confusionMatrix witnessPop witnessVerified r s : ℝ)) =
      ((if s then (3 : ℕ) else 1 : ℕ) : ℝ) := by exact_mod_cast hcol s
  rw [hcolr]; cases s <;> norm_num

private lemma witnessPop_shannon_bounds :
    let pstar := correctedProp (fun r s ↦ (confusionMatrix witnessPop witnessVerified r s : ℝ))
    0 < shannonVec pstar ∧ shannonVec pstar < Real.log (Fintype.card Bool) := by
  intro pstar
  have hp : pstar = fun s : Bool ↦ if s then (3 / 4 : ℝ) else (1 / 4 : ℝ) :=
    witnessPop_correctedProp
  have hcard : (Fintype.card Bool : ℝ) = 2 := by norm_num
  have hsh : shannonVec pstar =
      (1 / 4 : ℝ) * Real.log 4 + (3 / 4 : ℝ) * Real.log (4 / 3 : ℝ) := by
    rw [hp, shannonVec_eq_neg_sum_mul_log, Fintype.sum_bool]
    simp only [↓reduceIte, Bool.false_eq_true, neg_add_rev]
    rw [show (1 / 4 : ℝ) = (4 : ℝ)⁻¹ by norm_num, Real.log_inv,
      show (3 / 4 : ℝ) = (4 / 3 : ℝ)⁻¹ by norm_num, Real.log_inv]
    ring
  have hpos : 0 < shannonVec pstar := by
    rw [hsh]
    linarith [Real.log_pos (by norm_num : (1 : ℝ) < 4),
      Real.log_pos (by norm_num : (1 : ℝ) < 4 / 3)]
  have hlt : shannonVec pstar < Real.log (Fintype.card Bool) := by
    rw [hsh, hcard]
    have hl3 : Real.log (4 / 3 : ℝ) = Real.log 4 - Real.log 3 :=
      Real.log_div (by norm_num) (by norm_num)
    have hl4 : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow]; norm_num
    have h16 : (4 : ℝ) * Real.log 2 < 3 * Real.log 3 := by
      have h : Real.log ((2 : ℝ) ^ (4 : ℕ)) < Real.log ((3 : ℝ) ^ (3 : ℕ)) :=
        Real.log_lt_log (by norm_num) (by norm_num)
      simpa only [Real.log_pow, Nat.cast_ofNat] using h
    linarith
  exact ⟨hpos, hlt⟩

/-- Permutation sample space `Equiv.Perm (Fin 4)` for 4-record without-replacement audits. -/
abbrev Perm4 := Equiv.Perm (Fin 4)

private def permPrefix (n : ℕ) (ω : Perm4) : Fin (min n 4) → Fin 4 :=
  fun k ↦ ω ⟨k.1, lt_of_lt_of_le k.2 (min_le_right _ _)⟩

/-- Natural prefix filtration generated by the first `min n 4` selected records. -/
def permFiltration : Filtration ℕ (⊤ : MeasurableSpace Perm4) where
  seq n := MeasurableSpace.comap (permPrefix n) ⊤
  mono' m n hmn s hs := by
    rcases hs with ⟨t, _, rfl⟩
    exact ⟨(fun (f : Fin (min n 4) → Fin 4) (k : Fin (min m 4)) ↦ f ⟨k.1, by omega⟩) ⁻¹' t,
      trivial, rfl⟩
  le' _ := le_top

private lemma measurableSet_permFiltration_of_factor (n : ℕ)
    {p : (Fin (min n 4) → Fin 4) → Prop} :
    MeasurableSet[permFiltration n] {ω : Perm4 | p (permPrefix n ω)} :=
  ⟨{f | p f}, trivial, rfl⟩

private lemma stronglyMeasurable_permFiltration_of_factor (n : ℕ)
    (g : (Fin (min n 4) → Fin 4) → ℝ) :
    StronglyMeasurable[permFiltration n] (fun ω : Perm4 ↦ g (permPrefix n ω)) :=
  Measurable.stronglyMeasurable (mα := permFiltration n)
    fun s _ ↦ measurableSet_permFiltration_of_factor n (p := fun f ↦ g f ∈ s)

/-- Record selected at audit step `n` along permutation trajectory `ω` (`0` for `n ≥ 4`). -/
def permRec (n : ℕ) (ω : Perm4) : Fin 4 := if h : n < 4 then ω ⟨n, h⟩ else 0

/-- Set of records audited prior to step `n` along permutation trajectory `ω`. -/
def permAudited : ℕ → Perm4 → Finset (Fin 4)
  | 0, _ => ∅
  | n + 1, ω => insert (permRec n ω) (permAudited n ω)

private lemma image_permPrefix_of_ge {n : ℕ} (hn : 4 ≤ n) (ω : Perm4) :
    Finset.univ.image (permPrefix n ω) = Finset.univ := by
  rw [Finset.eq_univ_iff_forall]
  intro i
  obtain ⟨j, hj⟩ := ω.surjective i
  exact Finset.mem_image.mpr ⟨⟨j.1, by omega⟩, Finset.mem_univ _, by simpa [permPrefix] using hj⟩

private lemma permAudited_eq_image (n : ℕ) (ω : Perm4) :
    permAudited n ω = Finset.univ.image (permPrefix n ω) := by
  induction n with
  | zero => ext i; simp [permAudited]
  | succ n ih =>
    by_cases hn : n < 4
    · ext i
      rw [permAudited, ih]
      simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and, permRec, hn,
        ↓reduceDIte, permPrefix]
      constructor
      · rintro (rfl | ⟨k, rfl⟩)
        · exact ⟨⟨n, by omega⟩, rfl⟩
        · exact ⟨⟨k.1, by omega⟩, rfl⟩
      · rintro ⟨k, rfl⟩
        by_cases hk : k.1 = n
        · left; congr 1; exact Fin.ext hk
        · right; exact ⟨⟨k.1, by omega⟩, rfl⟩
    · have h4 : permAudited n ω = Finset.univ :=
        ih.trans (image_permPrefix_of_ge (le_of_not_gt hn) ω)
      rw [permAudited, h4, Finset.insert_eq_self.mpr (Finset.mem_univ _),
        (image_permPrefix_of_ge (n := n + 1) (by omega) ω).symm]

private lemma permAudited_of_ge (n : ℕ) (hn : 4 ≤ n) (ω : Perm4) :
    permAudited n ω = Finset.univ :=
  (permAudited_eq_image n ω).trans (image_permPrefix_of_ge hn ω)

private lemma permRec_notMem_permAudited (n : ℕ) (ω : Perm4)
    (hne : permAudited n ω ≠ Finset.univ) : permRec n ω ∉ permAudited n ω := by
  have hn : n < 4 := by
    by_contra hge
    exact hne (permAudited_of_ge n (le_of_not_gt hge) ω)
  rw [permAudited_eq_image, permRec]
  simp only [hn, ↓reduceDIte, Finset.mem_image, Finset.mem_univ, true_and, not_exists, permPrefix]
  intro k hk
  have heq := ω.injective hk
  have hk' : k.1 < n := lt_of_lt_of_le k.2 (min_le_left _ _)
  have : k.1 = n := Fin.ext_iff.mp heq
  omega

private lemma permRec_measurableSet (n : ℕ) (i : Fin 4) :
    MeasurableSet[permFiltration (n + 1)] {ω : Perm4 | permRec n ω = i} := by
  by_cases hn : n < 4
  · suffices h : {ω : Perm4 | permRec n ω = i} =
        {ω : Perm4 | permPrefix (n + 1) ω ⟨n, by omega⟩ = i} by
      rw [h]
      exact measurableSet_permFiltration_of_factor (n + 1) (p := fun f ↦ f ⟨n, by omega⟩ = i)
    ext ω; simp [permRec, hn, permPrefix]
  · simp only [permRec, hn, ↓reduceDIte]
    by_cases h0 : (0 : Fin 4) = i
    · rw [show {ω : Perm4 | (0 : Fin 4) = i} = Set.univ from by ext ω; simp [h0]]
      exact @MeasurableSet.univ _ (permFiltration (n + 1))
    · rw [show {ω : Perm4 | (0 : Fin 4) = i} = ∅ from by ext ω; simp [h0]]
      exact @MeasurableSet.empty _ (permFiltration (n + 1))

private def pfRec (n : ℕ) (pf : Fin (min n 4) → Fin 4) (i : ℕ) : Fin 4 :=
  if h : i < min n 4 then pf ⟨i, h⟩ else 0

private def pfAudited (n : ℕ) (pf : Fin (min n 4) → Fin 4) : ℕ → Finset (Fin 4)
  | 0 => ∅
  | i + 1 => insert (pfRec n pf i) (pfAudited n pf i)

private lemma permRec_eq_pfRec {n i : ℕ} (hi : i < n) (ω : Perm4) :
    permRec i ω = pfRec n (permPrefix n ω) i := by
  by_cases h4 : i < 4
  · have hmin : i < min n 4 := lt_min hi h4
    simp [permRec, h4, pfRec, hmin, permPrefix]
  · have hnmin : ¬ i < min n 4 := fun h ↦ h4 (lt_of_lt_of_le h (min_le_right _ _))
    simp [permRec, h4, pfRec, hnmin]

private lemma permAudited_eq_pfAudited {n i : ℕ} (hi : i ≤ n) (ω : Perm4) :
    permAudited i ω = pfAudited n (permPrefix n ω) i := by
  induction i with
  | zero => rfl
  | succ k ih =>
    rw [permAudited, pfAudited, ih (Nat.le_of_succ_le hi), permRec_eq_pfRec hi ω]

private noncomputable def stepWeight (stratProb : Finset (Fin 4) → Bool → ℝ) (A : Finset (Fin 4))
    (i : Fin 4) : ℝ :=
  stratProb A (witnessPop.stratum i) / (remSize witnessPop A (witnessPop.stratum i) : ℝ)

private lemma stepWeight_nonneg {stratProb : Finset (Fin 4) → Bool → ℝ}
    (hnn : ∀ A g, 0 ≤ stratProb A g) (A : Finset (Fin 4)) (i : Fin 4) :
    0 ≤ stepWeight stratProb A i := div_nonneg (hnn A _) (Nat.cast_nonneg _)

private lemma sum_stepWeight_sdiff {stratProb : Finset (Fin 4) → Bool → ℝ}
    (hsum : ∀ A, A ≠ Finset.univ → ∑ g : Bool, stratProb A g = 1)
    (hzero : ∀ A g, remSize witnessPop A g = 0 → stratProb A g = 0)
    {A : Finset (Fin 4)} (hA : A ≠ Finset.univ) :
    ∑ i ∈ Finset.univ \ A, stepWeight stratProb A i = 1 := by
  rw [← sum_remRecords_stratum witnessPop A (stepWeight stratProb A)]
  have hterm : ∀ g : Bool,
      ∑ i ∈ remRecords witnessPop A g, stepWeight stratProb A i = stratProb A g := fun g ↦ by
    have hin : ∀ i ∈ remRecords witnessPop A g,
        stepWeight stratProb A i = stratProb A g / (remSize witnessPop A g : ℝ) := fun i hi ↦ by
      rw [mem_remRecords_iff] at hi
      rw [stepWeight, hi.1]
    rw [Finset.sum_congr rfl hin, Finset.sum_const, nsmul_eq_mul, ← remSize_def]
    by_cases h0 : remSize witnessPop A g = 0
    · simp [h0, hzero A g h0]
    · exact mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr h0)
  simp_rw [hterm]
  exact hsum A hA

private noncomputable def tailWeight (stratProb : Finset (Fin 4) → Bool → ℝ) (m : ℕ)
    (ω : Perm4) : ℝ :=
  ∏ k ∈ (Finset.univ : Finset (Fin 4)).filter (fun k ↦ m ≤ k.1),
    stepWeight stratProb (permAudited k.1 ω) (ω k)

private lemma tailWeight_nonneg {stratProb : Finset (Fin 4) → Bool → ℝ}
    (hnn : ∀ A g, 0 ≤ stratProb A g) (m : ℕ) (ω : Perm4) :
    0 ≤ tailWeight stratProb m ω := Finset.prod_nonneg fun _ _ ↦ stepWeight_nonneg hnn _ _

private lemma tailWeight_four (stratProb : Finset (Fin 4) → Bool → ℝ) (ω : Perm4) :
    tailWeight stratProb 4 ω = 1 := by
  have hemp : (Finset.univ : Finset (Fin 4)).filter (fun k ↦ 4 ≤ k.1) = ∅ :=
    Finset.filter_eq_empty_iff.mpr fun k _ ↦ Nat.not_le_of_lt k.2
  rw [tailWeight, hemp, Finset.prod_empty]

private lemma tailWeight_succ {stratProb : Finset (Fin 4) → Bool → ℝ} {m : ℕ} (hm : m < 4)
    (ω : Perm4) :
    tailWeight stratProb m ω =
      stepWeight stratProb (permAudited m ω) (ω ⟨m, hm⟩) * tailWeight stratProb (m + 1) ω := by
  have hpart : (Finset.univ : Finset (Fin 4)).filter (fun k ↦ m ≤ k.1) =
      insert ⟨m, hm⟩ ((Finset.univ : Finset (Fin 4)).filter (fun k ↦ m + 1 ≤ k.1)) := by
    ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
    omega
  rw [tailWeight, hpart, Finset.prod_insert (by simp)]; rfl

private lemma sum_tailWeight_prefix {stratProb : Finset (Fin 4) → Bool → ℝ}
    (hsum : ∀ A, A ≠ Finset.univ → ∑ g : Bool, stratProb A g = 1)
    (hzero : ∀ A g, remSize witnessPop A g = 0 → stratProb A g = 0)
    (d : ℕ) :
    ∀ (m : ℕ) (hm : m + d = 4) (p : Fin m → Fin 4), Function.Injective p →
      ∑ ω ∈ (Finset.univ : Finset Perm4).filter
          (fun ω ↦ ∀ k : Fin m, ω ⟨k.1, by omega⟩ = p k),
        tailWeight stratProb m ω = 1 := by
  induction d with
  | zero =>
    intro m hm p hp
    have hm4 : m = 4 := by omega
    subst hm4
    have hbij : Function.Bijective p := Finite.injective_iff_bijective.mp hp
    let ω₀ : Perm4 := Equiv.ofBijective p hbij
    have hfilt : (Finset.univ : Finset Perm4).filter
        (fun ω ↦ ∀ k : Fin 4, ω ⟨k.1, by omega⟩ = p k) = {ω₀} := by
      ext ω
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
        Equiv.ext_iff]
      exact ⟨fun h k ↦ h k, fun h k ↦ h k⟩
    rw [hfilt, Finset.sum_singleton, tailWeight_four]
  | succ d ih =>
    intro m hm p hp
    have hm4 : m < 4 := by omega
    let A : Finset (Fin 4) := Finset.univ.image p
    have hA_card : A.card ≤ m := (Finset.card_image_le).trans (by simp)
    have hA_ne : A ≠ Finset.univ := by
      intro h
      have := congrArg Finset.card h
      rw [Finset.card_univ, Fintype.card_fin] at this
      omega
    let S : Finset Perm4 :=
      (Finset.univ : Finset Perm4).filter (fun ω ↦ ∀ k : Fin m, ω ⟨k.1, by omega⟩ = p k)
    have hA_eq : ∀ ω ∈ S, permAudited m ω = A := fun ω hω ↦ by
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hω
      rw [permAudited_eq_image]
      ext i
      simp only [Finset.mem_image, Finset.mem_univ, true_and, permPrefix, A]
      constructor
      · rintro ⟨k, rfl⟩
        exact ⟨⟨k.1, by omega⟩, (hω ⟨k.1, by omega⟩).symm⟩
      · rintro ⟨k, rfl⟩
        exact ⟨⟨k.1, by omega⟩, hω k⟩
    have hmaps : ∀ ω ∈ S, ω ⟨m, hm4⟩ ∈ Finset.univ \ A := fun ω hω ↦ by
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hω
      refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hmem ↦ ?_⟩
      simp only [A, Finset.mem_image, Finset.mem_univ, true_and] at hmem
      obtain ⟨k, hk⟩ := hmem
      have heq := ω.injective ((hω k).trans hk)
      have hk1 : k.1 < m := k.2
      have : k.1 = m := congrArg Fin.val heq
      omega
    have hcongr : ∑ ω ∈ S, tailWeight stratProb m ω =
        ∑ ω ∈ S, stepWeight stratProb A (ω ⟨m, hm4⟩) * tailWeight stratProb (m + 1) ω := by
      refine Finset.sum_congr rfl fun ω hω ↦ ?_
      rw [tailWeight_succ hm4 ω, hA_eq ω hω]
    rw [hcongr, ← Finset.sum_fiberwise_of_maps_to hmaps]
    have hfiber : ∀ i ∈ Finset.univ \ A,
        (∑ ω ∈ S.filter (fun ω ↦ ω ⟨m, hm4⟩ = i),
          stepWeight stratProb A (ω ⟨m, hm4⟩) * tailWeight stratProb (m + 1) ω) =
        stepWeight stratProb A i := fun i hi ↦ by
      have hiA : i ∉ A := (Finset.mem_sdiff.mp hi).2
      let p' : Fin (m + 1) → Fin 4 :=
        fun k ↦ if hk : k.1 < m then p ⟨k.1, hk⟩ else i
      have hp' : Function.Injective p' := fun k₁ k₂ heq ↦ by
        by_cases h1 : k₁.1 < m <;> by_cases h2 : k₂.1 < m
        · simp only [p', h1, h2, ↓reduceDIte] at heq
          exact Fin.ext (congrArg (Fin.val : Fin m → ℕ) (hp heq))
        · simp only [p', h1, h2, ↓reduceDIte] at heq
          exact False.elim (hiA (Finset.mem_image.mpr ⟨⟨k₁.1, h1⟩, Finset.mem_univ _, heq⟩))
        · simp only [p', h1, h2, ↓reduceDIte] at heq
          exact False.elim (hiA (Finset.mem_image.mpr ⟨⟨k₂.1, h2⟩, Finset.mem_univ _, heq.symm⟩))
        · exact Fin.ext (by omega)
      have hsf : S.filter (fun ω ↦ ω ⟨m, hm4⟩ = i) =
          (Finset.univ : Finset Perm4).filter
            (fun ω ↦ ∀ k : Fin (m + 1), ω ⟨k.1, by omega⟩ = p' k) := by
        ext ω
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, p']
        constructor
        · rintro ⟨hω, hiω⟩ k
          by_cases hk : k.1 < m
          · simp only [hk, ↓reduceDIte]; exact hω ⟨k.1, hk⟩
          · simp only [hk, ↓reduceDIte]
            have hkm : k.1 = m := by omega
            convert hiω using 2; exact Fin.ext hkm
        · intro hω
          refine ⟨fun k ↦ ?_, ?_⟩
          · simpa only [k.2, ↓reduceDIte] using hω ⟨k.1, by omega⟩
          · simpa only [Nat.lt_irrefl m, ↓reduceDIte] using hω ⟨m, Nat.lt_succ_self m⟩
      have hterm : ∑ ω ∈ S.filter (fun ω ↦ ω ⟨m, hm4⟩ = i),
          stepWeight stratProb A (ω ⟨m, hm4⟩) * tailWeight stratProb (m + 1) ω =
          stepWeight stratProb A i *
            ∑ ω ∈ (Finset.univ : Finset Perm4).filter
              (fun ω ↦ ∀ k : Fin (m + 1), ω ⟨k.1, by omega⟩ = p' k),
            tailWeight stratProb (m + 1) ω := by
        rw [Finset.mul_sum, ← hsf]
        refine Finset.sum_congr rfl fun ω hω ↦ ?_
        rw [(Finset.mem_filter.mp hω).2]
      rw [hterm, ih (m + 1) (by omega) p' hp', mul_one]
    rw [Finset.sum_congr rfl hfiber]
    exact sum_stepWeight_sdiff hsum hzero hA_ne

private lemma sum_tailWeight_zero {stratProb : Finset (Fin 4) → Bool → ℝ}
    (hsum : ∀ A, A ≠ Finset.univ → ∑ g : Bool, stratProb A g = 1)
    (hzero : ∀ A g, remSize witnessPop A g = 0 → stratProb A g = 0) :
    ∑ ω : Perm4, tailWeight stratProb 0 ω = 1 := by
  have h := sum_tailWeight_prefix hsum hzero 4 0 rfl Fin.elim0 (fun a ↦ Fin.elim0 a)
  simpa using h

private noncomputable def permPMF (stratProb : Finset (Fin 4) → Bool → ℝ)
    (hnn : ∀ A g, 0 ≤ stratProb A g)
    (hsum : ∀ A, A ≠ Finset.univ → ∑ g : Bool, stratProb A g = 1)
    (hzero : ∀ A g, remSize witnessPop A g = 0 → stratProb A g = 0) : PMF Perm4 :=
  PMF.ofFintype (fun ω ↦ ENNReal.ofReal (tailWeight stratProb 0 ω)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun ω _ ↦ tailWeight_nonneg hnn 0 ω),
      sum_tailWeight_zero hsum hzero, ENNReal.ofReal_one])

private lemma permPMF_toReal {stratProb : Finset (Fin 4) → Bool → ℝ}
    (hnn : ∀ A g, 0 ≤ stratProb A g)
    (hsum : ∀ A, A ≠ Finset.univ → ∑ g : Bool, stratProb A g = 1)
    (hzero : ∀ A g, remSize witnessPop A g = 0 → stratProb A g = 0) (ω : Perm4) :
    (permPMF stratProb hnn hsum hzero ω).toReal = tailWeight stratProb 0 ω := by
  rw [permPMF, PMF.ofFintype_apply, ENNReal.toReal_ofReal (tailWeight_nonneg hnn 0 ω)]

private lemma tailWeight_split_prefix {stratProb : Finset (Fin 4) → Bool → ℝ} {n : ℕ}
    (hn : n < 4) (p : Fin n → Fin 4) {ω : Perm4}
    (hω : ∀ k : Fin n, ω ⟨k.1, by omega⟩ = p k) :
    tailWeight stratProb 0 ω =
      (∏ k : Fin n, stepWeight stratProb (Finset.univ.image
        (fun j : Fin k.1 ↦ p ⟨j.1, lt_trans j.2 k.2⟩)) (p k)) *
      tailWeight stratProb n ω := by
  have hpart : (Finset.univ : Finset (Fin 4)) =
      (Finset.univ : Finset (Fin 4)).filter (fun k ↦ k.1 < n) ∪
      (Finset.univ : Finset (Fin 4)).filter (fun k ↦ n ≤ k.1) := by
    ext k; simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and, true_iff]
    omega
  have hdisj : Disjoint ((Finset.univ : Finset (Fin 4)).filter (fun k ↦ k.1 < n))
      ((Finset.univ : Finset (Fin 4)).filter (fun k ↦ n ≤ k.1)) :=
    Finset.disjoint_left.mpr fun k h₁ h₂ ↦ by simp only [Finset.mem_filter] at h₁ h₂; omega
  rw [show tailWeight stratProb 0 ω = ∏ k : Fin 4, stepWeight stratProb (permAudited k.1 ω) (ω k)
    from by simp [tailWeight], hpart, Finset.prod_union hdisj]
  congr 1
  refine Finset.prod_bij (fun (k : Fin 4) (hk : k ∈ Finset.univ.filter (fun k : Fin 4 ↦ k.1 < n)) ↦
      (⟨k.1, (Finset.mem_filter.mp hk).2⟩ : Fin n)) (fun _ _ ↦ Finset.mem_univ _)
    (fun _ _ _ _ h ↦ Fin.ext (congrArg (Fin.val : Fin n → ℕ) h))
    (fun b _ ↦ ⟨⟨b.1, lt_trans b.2 hn⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, b.2⟩, rfl⟩)
    (fun a ha ↦ ?_)
  have ha' : a.1 < n := (Finset.mem_filter.mp ha).2
  have hwk : ω a = p ⟨a.1, ha'⟩ := by
    convert hω ⟨a.1, ha'⟩ using 2
  have hAud : permAudited a.1 ω =
      Finset.univ.image (fun j : Fin a.1 ↦ p ⟨j.1, lt_trans j.2 ha'⟩) := by
    rw [permAudited_eq_image]
    ext i
    simp only [Finset.mem_image, Finset.mem_univ, true_and, permPrefix]
    constructor
    · rintro ⟨j, rfl⟩
      have hj' : j.1 < a.1 := lt_of_lt_of_le j.2 (min_le_left _ _)
      exact ⟨⟨j.1, hj'⟩, (hω ⟨j.1, lt_trans hj' ha'⟩).symm⟩
    · rintro ⟨j, rfl⟩
      exact ⟨⟨j.1, by omega⟩, hω ⟨j.1, lt_trans j.2 ha'⟩⟩
  rw [hwk, hAud]

private theorem permPMF_isAdaptiveAudit
    (stratProb : Finset (Fin 4) → Bool → ℝ)
    (hnn : ∀ A g, 0 ≤ stratProb A g)
    (hsum : ∀ A, A ≠ Finset.univ → ∑ g : Bool, stratProb A g = 1)
    (hzero : ∀ A g, remSize witnessPop A g = 0 → stratProb A g = 0)
    (hpos : ∀ A g, 0 < remSize witnessPop A g → 0 < stratProb A g) :
    let P : @Measure Perm4 ⊤ := @PMF.toMeasure Perm4 ⊤ (permPMF stratProb hnn hsum hzero)
    IsAdaptiveAudit permFiltration P witnessPop permAudited permRec
      (fun n ω g ↦ stratProb (permAudited n ω) g) := by
  classical
  let _ : MeasurableSpace Perm4 := ⊤
  let _ : MeasurableSingletonClass Perm4 := ⟨fun _ ↦ trivial⟩
  intro P
  refine ⟨fun _ ↦ rfl, fun _ _ ↦ rfl, permRec_measurableSet, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro n g
    have heq : (fun ω ↦ stratProb (permAudited n ω) g) =
        fun ω ↦ stratProb (Finset.univ.image (permPrefix n ω)) g :=
      funext fun ω ↦ by rw [permAudited_eq_image]
    exact heq ▸ stronglyMeasurable_permFiltration_of_factor n
      (fun f ↦ stratProb (Finset.univ.image f) g)
  · exact fun n g ↦ Eventually.of_forall fun ω ↦ hnn (permAudited n ω) g
  · exact fun n ↦ Eventually.of_forall fun ω hne ↦ hsum (permAudited n ω) hne
  · exact fun n g ↦ Eventually.of_forall fun ω hg ↦ hpos (permAudited n ω) g hg
  · exact fun n ↦ Eventually.of_forall fun ω hne ↦ permRec_notMem_permAudited n ω hne
  · intro n i
    by_cases hn : 4 ≤ n
    · have hf0 : (fun ω : Perm4 ↦
          if permAudited n ω ≠ Finset.univ ∧ permRec n ω = i then (1 : ℝ) else 0) = 0 := by
        ext ω; simp [permAudited_of_ge n hn ω]
      have hg0 : (fun ω : Perm4 ↦ if i ∉ permAudited n ω then
          stratProb (permAudited n ω) (witnessPop.stratum i) /
            (remSize witnessPop (permAudited n ω) (witnessPop.stratum i) : ℝ) else 0) = 0 := by
        ext ω; simp [permAudited_of_ge n hn ω]
      rw [hf0, hg0, condExp_zero]
    · have hn4 : n < 4 := lt_of_not_ge hn
      let f : Perm4 → ℝ := fun ω ↦
        if permAudited n ω ≠ Finset.univ ∧ permRec n ω = i then 1 else 0
      let g : Perm4 → ℝ := fun ω ↦ if i ∉ permAudited n ω then
        stratProb (permAudited n ω) (witnessPop.stratum i) /
          (remSize witnessPop (permAudited n ω) (witnessPop.stratum i) : ℝ) else 0
      let g_fac : (Fin (min n 4) → Fin 4) → ℝ := fun pf ↦ if i ∉ Finset.univ.image pf then
          stratProb (Finset.univ.image pf) (witnessPop.stratum i) /
            (remSize witnessPop (Finset.univ.image pf) (witnessPop.stratum i) : ℝ) else 0
      have hg_eq : g = fun ω ↦ g_fac (permPrefix n ω) :=
        funext fun ω ↦ by simp only [g, g_fac, permAudited_eq_image]
      have hg_sm : StronglyMeasurable[permFiltration n] g :=
        hg_eq ▸ stronglyMeasurable_permFiltration_of_factor n g_fac
      have hset_int : ∀ s : Set Perm4, MeasurableSet[permFiltration n] s →
          ∫ ω in s, g ω ∂P = ∫ ω in s, f ω ∂P := fun s hs ↦ by
        rcases hs with ⟨t, _, rfl⟩
        rw [← integral_indicator (permFiltration.le n _ ⟨t, trivial, rfl⟩),
          ← integral_indicator (permFiltration.le n _ ⟨t, trivial, rfl⟩),
          PMF.integral_eq_sum, PMF.integral_eq_sum]
        simp_rw [smul_eq_mul, permPMF_toReal]
        have hfib : ∀ (h : Perm4 → ℝ),
            (∑ ω : Perm4, tailWeight stratProb 0 ω *
              (permPrefix n ⁻¹' t).indicator h ω) =
            ∑ p ∈ (Finset.univ : Finset (Fin (min n 4) → Fin 4)).filter (· ∈ t),
              ∑ ω ∈ (Finset.univ : Finset Perm4).filter (fun ω ↦ permPrefix n ω = p),
                tailWeight stratProb 0 ω * h ω := fun h ↦ by
          have h1 : (fun ω : Perm4 ↦ tailWeight stratProb 0 ω *
                (permPrefix n ⁻¹' t).indicator h ω) =
              fun ω : Perm4 ↦ if permPrefix n ω ∈ t then tailWeight stratProb 0 ω * h ω else 0 := by
            ext ω; by_cases hm : permPrefix n ω ∈ t <;> simp [hm]
          rw [h1, ← Finset.sum_filter]
          refine (Finset.sum_fiberwise_of_maps_to
            (s := Finset.univ.filter (fun ω ↦ permPrefix n ω ∈ t))
            (t := Finset.univ.filter (· ∈ t)) (g := permPrefix n)
            (fun ω hω ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hω).2⟩)
            (fun ω ↦ tailWeight stratProb 0 ω * h ω)).symm.trans
              (Finset.sum_congr rfl fun p hp ↦ ?_)
          congr 1; ext ω; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨fun h ↦ h.2, fun h ↦ ⟨h ▸ (Finset.mem_filter.mp hp).2, h⟩⟩
        rw [hfib g, hfib f]
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        let p' : Fin n → Fin 4 := fun k ↦ p ⟨k.1, by omega⟩
        have hp_eq : (Finset.univ : Finset Perm4).filter (fun ω ↦ permPrefix n ω = p) =
            (Finset.univ : Finset Perm4).filter
              (fun ω ↦ ∀ k : Fin n, ω ⟨k.1, by omega⟩ = p' k) := by
          ext ω; simp only [Finset.mem_filter, Finset.mem_univ, true_and, p']
          exact ⟨fun h k ↦ congrFun h ⟨k.1, by omega⟩,
            fun h ↦ funext fun k ↦ h ⟨k.1, lt_of_lt_of_le k.2 (min_le_left _ _)⟩⟩
        rw [hp_eq]
        by_cases hp' : Function.Injective p'
        · let S_p : Finset Perm4 := (Finset.univ : Finset Perm4).filter
            (fun ω ↦ ∀ k : Fin n, ω ⟨k.1, by omega⟩ = p' k)
          let A : Finset (Fin 4) := Finset.univ.image p'
          have hA_ne : A ≠ Finset.univ := fun h ↦ by
            have hle : A.card ≤ n := (Finset.card_image_le).trans (by simp)
            have := congrArg Finset.card h; rw [Finset.card_univ, Fintype.card_fin] at this; omega
          let C : ℝ := ∏ k : Fin n, stepWeight stratProb (Finset.univ.image
            (fun j : Fin k.1 ↦ p' ⟨j.1, lt_trans j.2 k.2⟩)) (p' k)
          have hAud : ∀ ω ∈ S_p, permAudited n ω = A := fun ω hω ↦ by
            simp only [S_p, Finset.mem_filter, Finset.mem_univ, true_and] at hω
            rw [permAudited_eq_image]; ext x
            simp only [Finset.mem_image, Finset.mem_univ, true_and, permPrefix, A]
            exact ⟨fun ⟨k, hk⟩ ↦ ⟨⟨k.1, by omega⟩, hk ▸ (hω ⟨k.1, by omega⟩).symm⟩,
              fun ⟨k, hk⟩ ↦ ⟨⟨k.1, by omega⟩, hk ▸ hω k⟩⟩
          have hg_const : ∀ ω ∈ S_p, g ω = if i ∉ A then stepWeight stratProb A i else 0 :=
            fun ω hω ↦ by simp only [g, hAud ω hω, stepWeight]
          have hsum_g : ∑ ω ∈ S_p, tailWeight stratProb 0 ω * g ω =
              C * (if i ∉ A then stepWeight stratProb A i else 0) := by
            calc ∑ ω ∈ S_p, tailWeight stratProb 0 ω * g ω
                = ∑ ω ∈ S_p, (C * (if i ∉ A then stepWeight stratProb A i else 0)) *
                    tailWeight stratProb n ω := by
                  refine Finset.sum_congr rfl fun ω hω ↦ ?_
                  rw [tailWeight_split_prefix hn4 p' (Finset.mem_filter.mp hω).2, hg_const ω hω]
                  ring
              _ = (C * (if i ∉ A then stepWeight stratProb A i else 0)) *
                    ∑ ω ∈ S_p, tailWeight stratProb n ω := (Finset.mul_sum _ _ _).symm
              _ = C * (if i ∉ A then stepWeight stratProb A i else 0) := by
                  rw [sum_tailWeight_prefix hsum hzero (4 - n) n (by omega) p' hp', mul_one]
          have hsum_f : ∑ ω ∈ S_p, tailWeight stratProb 0 ω * f ω =
              C * (if i ∉ A then stepWeight stratProb A i else 0) := by
            by_cases hiA : i ∈ A
            · simp only [hiA, not_true_eq_false, ↓reduceIte, mul_zero]
              refine Finset.sum_eq_zero fun ω hω ↦ ?_
              have hnot := permRec_notMem_permAudited n ω (hAud ω hω ▸ hA_ne)
              rw [hAud ω hω] at hnot
              simp [f, show permRec n ω ≠ i from fun heq ↦ hnot (heq ▸ hiA)]
            · simp only [hiA, not_false_eq_true, ↓reduceIte]
              let p'' : Fin (n + 1) → Fin 4 := fun k ↦ if hk : k.1 < n then p' ⟨k.1, hk⟩ else i
              have hp'' : Function.Injective p'' := fun k₁ k₂ heq ↦ by
                by_cases h1 : k₁.1 < n <;> by_cases h2 : k₂.1 < n <;>
                  simp only [p'', h1, h2, ↓reduceDIte] at heq
                · exact Fin.ext (congrArg (Fin.val : Fin n → ℕ) (hp' heq))
                · exact False.elim (hiA (Finset.mem_image.mpr ⟨⟨k₁.1, h1⟩, Finset.mem_univ _, heq⟩))
                · exact False.elim
                    (hiA (Finset.mem_image.mpr ⟨⟨k₂.1, h2⟩, Finset.mem_univ _, heq.symm⟩))
                · exact Fin.ext (by omega)
              let S_p'' : Finset Perm4 := (Finset.univ : Finset Perm4).filter
                (fun ω ↦ ∀ k : Fin (n + 1), ω ⟨k.1, by omega⟩ = p'' k)
              have hf_ite : ∑ ω ∈ S_p, tailWeight stratProb 0 ω * f ω =
                  ∑ ω ∈ S_p.filter (fun ω ↦ permRec n ω = i), tailWeight stratProb 0 ω := by
                conv_rhs => rw [Finset.sum_filter]
                refine Finset.sum_congr rfl fun ω hω ↦ ?_
                have hne := hAud ω hω ▸ hA_ne
                by_cases hrec : permRec n ω = i <;> simp [f, hne, hrec]
              have hsf : S_p.filter (fun ω ↦ permRec n ω = i) = S_p'' := by
                ext ω
                simp only [S_p, S_p'', Finset.mem_filter, Finset.mem_univ, true_and, permRec,
                  hn4, ↓reduceDIte, p'']
                constructor
                · rintro ⟨hω, hiω⟩ k
                  by_cases hk : k.1 < n
                  · simp only [hk, ↓reduceDIte]; exact hω ⟨k.1, hk⟩
                  · simp only [hk, ↓reduceDIte]
                    have hkm : k.1 = n := by omega
                    convert hiω using 2; exact Fin.ext hkm
                · intro hω
                  refine ⟨fun k ↦ ?_, ?_⟩
                  · simpa only [k.2, ↓reduceDIte] using hω ⟨k.1, by omega⟩
                  · simpa only [Nat.lt_irrefl n, ↓reduceDIte] using hω ⟨n, Nat.lt_succ_self n⟩
              rw [hf_ite, hsf]
              calc ∑ ω ∈ S_p'', tailWeight stratProb 0 ω
                  = ∑ ω ∈ S_p'', (C * stepWeight stratProb A i) *
                      tailWeight stratProb (n + 1) ω := by
                    refine Finset.sum_congr rfl fun ω hω ↦ ?_
                    have hω' : ∀ k : Fin n, ω ⟨k.1, by omega⟩ = p' k := fun k ↦ by
                      simpa only [p'', k.2, ↓reduceDIte] using
                        (Finset.mem_filter.mp hω).2 ⟨k.1, by omega⟩
                    have hωn : ω ⟨n, hn4⟩ = i := by
                      simpa only [p'', Nat.lt_irrefl n, ↓reduceDIte] using
                        (Finset.mem_filter.mp hω).2 ⟨n, Nat.lt_succ_self n⟩
                    rw [tailWeight_split_prefix hn4 p' hω', tailWeight_succ hn4 ω,
                      hAud ω (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hω'⟩), hωn]
                    ring
                _ = (C * stepWeight stratProb A i) * ∑ ω ∈ S_p'', tailWeight stratProb (n + 1) ω :=
                    (Finset.mul_sum _ _ _).symm
                _ = C * stepWeight stratProb A i := by
                    rw [sum_tailWeight_prefix hsum hzero (4 - (n + 1)) (n + 1) (by omega) p'' hp'',
                      mul_one]
          rw [hsum_g, hsum_f]
        · have hemp : (Finset.univ : Finset Perm4).filter
              (fun ω ↦ ∀ k : Fin n, ω ⟨k.1, by omega⟩ = p' k) = ∅ := by
            rw [Finset.filter_eq_empty_iff]
            intro ω _ hω
            exact hp' fun k₁ k₂ h ↦ Fin.ext (congrArg (Fin.val : Fin 4 → ℕ) (ω.injective
              ((hω k₁).trans (h.trans (hω k₂).symm))))
          simp [hemp]
      exact (ae_eq_condExp_of_forall_setIntegral_eq (permFiltration.le n) Integrable.of_finite
        (fun _ _ _ ↦ Integrable.of_finite.integrableOn) (fun s hs _ ↦ hset_int s hs)
        hg_sm.aestronglyMeasurable).symm

end SequentialAuditSpace

/-! ### Adaptive Laplace predictions, PAS witness, and Entropy PAS witness -/

section PasAndEntropyWitnesses

/-- Laplace-smoothed conditional verified-label probability estimate on `witnessPop`. -/
noncomputable def laplacePred (A : Finset (Fin 4)) (g s : Bool) : ℝ :=
  ((stratumVerifiedCount witnessPop witnessVerified A g s : ℝ) + 1) /
    ((stratumVerifiedTotal witnessPop witnessVerified A g : ℝ) + 2)

private lemma laplacePred_nonneg (A : Finset (Fin 4)) (g s : Bool) : 0 ≤ laplacePred A g s :=
  div_nonneg (by positivity) (by positivity)

private lemma laplacePred_le_one (A : Finset (Fin 4)) (g s : Bool) : laplacePred A g s ≤ 1 := by
  rw [laplacePred, div_le_one (by positivity)]
  have hle : stratumVerifiedCount witnessPop witnessVerified A g s ≤
      stratumVerifiedTotal witnessPop witnessVerified A g := by
    rw [stratumVerifiedTotal_def]
    exact Finset.single_le_sum (f := fun t ↦ stratumVerifiedCount witnessPop witnessVerified A g t)
      (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ s)
  have : (stratumVerifiedCount witnessPop witnessVerified A g s : ℝ) ≤
      (stratumVerifiedTotal witnessPop witnessVerified A g : ℝ) := by exact_mod_cast hle
  linarith

private lemma sum_laplacePred (A : Finset (Fin 4)) (g : Bool) :
    ∑ s : Bool, laplacePred A g s = 1 := by
  simp only [laplacePred, ← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_bool, nsmul_eq_mul, mul_one, Nat.cast_ofNat]
  rw [show (∑ s : Bool, (stratumVerifiedCount witnessPop witnessVerified A g s : ℝ)) =
      (stratumVerifiedTotal witnessPop witnessVerified A g : ℝ) from by
    exact_mod_cast (stratumVerifiedTotal_def witnessPop witnessVerified A g).symm,
    div_self (by positivity)]

private noncomputable def pasStratProb (A : Finset (Fin 4)) (g : Bool) : ℝ :=
  pasAllocation witnessPop A (1 / 2)
    (predStratumStd witnessPop (mislabelMatrix Bool) (laplacePred A)) g

private lemma pasStratProb_nonneg (A : Finset (Fin 4)) (g : Bool) : 0 ≤ pasStratProb A g :=
  pasAllocation_nonneg witnessPop A (by norm_num) (by norm_num)
    (predStratumStd_nonneg witnessPop (mislabelMatrix Bool) (laplacePred A)) g

private lemma sum_pasStratProb (A : Finset (Fin 4)) (hA : A ≠ Finset.univ) :
    ∑ g : Bool, pasStratProb A g = 1 :=
  sum_pasAllocation_eq_one witnessPop hA (1 / 2)
    (predStratumStd witnessPop (mislabelMatrix Bool) (laplacePred A))

private lemma pasStratProb_zero (A : Finset (Fin 4)) (g : Bool) (h0 : remSize witnessPop A g = 0) :
    pasStratProb A g = 0 := by simp [pasStratProb, pasAllocation_def, h0]

private lemma pasStratProb_pos (A : Finset (Fin 4)) (g : Bool)
    (hg : 0 < remSize witnessPop A g) : 0 < pasStratProb A g :=
  pasAllocation_pos_of_rem_pos witnessPop A (by norm_num) (by norm_num)
    (predStratumStd_nonneg witnessPop (mislabelMatrix Bool) (laplacePred A)) hg

/-- Trajectory probability measure on `Perm4` induced by the adaptive `pasPolicy`. -/
noncomputable def pasAuditMeasure : @Measure Perm4 ⊤ :=
  @PMF.toMeasure Perm4 ⊤
    (permPMF pasStratProb pasStratProb_nonneg sum_pasStratProb pasStratProb_zero)

/-- **Joint non-vacuity witness for linear auditing and PAS (`sec:linear`, `thm:linear-cs`,
`sec:pas`, `alg:pas`)**: on a genuine sequential audit space over `Equiv.Perm (Fin 4)` with
`θ⋆ = 1 / 4 ∈ (0, 1)` and adaptive Laplace-smoothed `pasPolicy`, `pi` is non-constant,
`IsAdaptiveAudit` holds, and `linearConfSet_coverage` and `gridConfSet_coverage` apply jointly
with strictly positive stakes. -/
theorem pasAudit_nonvacuous :
    let _ : MeasurableSpace Perm4 := ⊤
    let P : Measure Perm4 := pasAuditMeasure
    let q : ℕ → Perm4 → Bool → Bool → ℝ := fun n ω ↦ laplacePred (permAudited n ω)
    let pi := pasPolicy witnessPop (mislabelMatrix Bool) (1 / 2) q permAudited
    let Z := fun n ω ↦ ipwObsAt witnessPop (mislabelMatrix Bool) witnessVerified
      (permAudited n ω) (q n ω) (pi n ω) (permRec n ω)
    let θstar := linearScore witnessPop (mislabelMatrix Bool) witnessVerified
    let lamPlus : ℕ → Perm4 → ℝ → ℝ := fun n ω m ↦
      if ipwLowerBound witnessPop (mislabelMatrix Bool) witnessVerified (permAudited n ω)
          (q n ω) (pi n ω) < m
      then min (1 / 10 : ℝ) ((9 / 10 : ℝ) / (m - ipwLowerBound witnessPop (mislabelMatrix Bool)
          witnessVerified (permAudited n ω) (q n ω) (pi n ω)))
      else (1 / 10 : ℝ)
    let lamMinus : ℕ → Perm4 → ℝ → ℝ := fun n ω m ↦
      if m < ipwUpperBound witnessPop (mislabelMatrix Bool) witnessVerified (permAudited n ω)
          (q n ω) (pi n ω)
      then min (1 / 10 : ℝ) ((9 / 10 : ℝ) / (ipwUpperBound witnessPop (mislabelMatrix Bool)
          witnessVerified (permAudited n ω) (q n ω) (pi n ω) - m))
      else (1 / 10 : ℝ)
    IsProbabilityMeasure P ∧
      0 < θstar ∧ θstar < 1 ∧
      (∃ ω₁ ω₂ : Perm4, pi 1 ω₁ false ≠ pi 1 ω₂ false) ∧
      IsAdaptiveAudit permFiltration P witnessPop permAudited permRec pi ∧
      (∀ n ω m, 0 < lamPlus n ω m ∧ 0 < lamMinus n ω m) ∧
      (1 - (1 / 5 : ℝ) ≤
        P.real {ω | ∀ t : ℕ, θstar ∈ linearConfSet Z lamPlus lamMinus (1 / 5) t ω}) ∧
      (1 - (1 / 5 : ℝ) ≤ P.real {ω | ∀ t : ℕ, θstar ∈ gridConfSet 4 Z
        (fun j n ω ↦ cappedPlusStake (fun _ ↦ 1 / 4) (fun ω' ↦
          ipwLowerBound witnessPop (mislabelMatrix Bool) witnessVerified (permAudited n ω')
            (q n ω') (pi n ω')) (gridPoint 4 (j + 1)) ω)
        (fun j n ω ↦ cappedMinusStake (fun _ ↦ 1 / 4) (fun ω' ↦
          ipwUpperBound witnessPop (mislabelMatrix Bool) witnessVerified (permAudited n ω')
            (q n ω') (pi n ω')) (gridPoint 4 j) ω) (1 / 5) t ω}) := by
  intro _ P q pi Z θstar lamPlus lamMinus
  have hP : IsProbabilityMeasure P := by
    dsimp only [P, pasAuditMeasure]; exact PMF.toMeasure.isProbabilityMeasure _
  have hθ_eq : θstar = (1 / 4 : ℝ) := witnessPop_mislabelScore
  have hpi_pas : pi = fun n ω g ↦ pasStratProb (permAudited n ω) g := by
    ext n ω g; dsimp only [pi]; rw [pasPolicy_apply, pasStratProb]
  have hAudit : IsAdaptiveAudit permFiltration P witnessPop permAudited permRec pi := by
    dsimp only [P, pasAuditMeasure]; rw [hpi_pas]
    exact permPMF_isAdaptiveAudit pasStratProb pasStratProb_nonneg sum_pasStratProb
      pasStratProb_zero pasStratProb_pos
  have hq_m : ∀ n g s, StronglyMeasurable[permFiltration n] (fun ω ↦ q n ω g s) := fun n g s ↦
    (funext fun ω ↦ by simp only [q, permAudited_eq_image] :
        (fun ω ↦ q n ω g s) = fun ω ↦ laplacePred (Finset.univ.image (permPrefix n ω)) g s) ▸
      stronglyMeasurable_permFiltration_of_factor n (fun f ↦ laplacePred (Finset.univ.image f) g s)
  have hq_bdd : ∀ n, ∃ C : ℝ, ∀ᵐ ω ∂P, ∀ g s, |q n ω g s| ≤ C := fun n ↦
    ⟨1, Eventually.of_forall fun ω g s ↦ abs_le.mpr
      ⟨by linarith [laplacePred_nonneg (permAudited n ω) g s],
        laplacePred_le_one (permAudited n ω) g s⟩⟩
  have hl_m (n : ℕ) := stronglyMeasurable_ipwLowerBound witnessPop hAudit n (mislabelMatrix Bool)
    witnessVerified (hq_m n)
  have hu_m (n : ℕ) := stronglyMeasurable_ipwUpperBound witnessPop hAudit n (mislabelMatrix Bool)
    witnessVerified (hq_m n)
  have hp_m (n : ℕ) : StronglyMeasurable[permFiltration n] (fun ω ↦ lamPlus n ω θstar) := by
    let g_fac : (Fin (min n 4) → Fin 4) → ℝ := fun pf ↦
      let A := Finset.univ.image pf
      let l := ipwLowerBound witnessPop (mislabelMatrix Bool) witnessVerified A (laplacePred A)
        (pasStratProb A)
      if l < θstar then min (1 / 10 : ℝ) ((9 / 10 : ℝ) / (θstar - l)) else (1 / 10 : ℝ)
    have heq : (fun ω ↦ lamPlus n ω θstar) = fun ω ↦ g_fac (permPrefix n ω) := funext fun ω ↦ by
      simp only [lamPlus, g_fac, hpi_pas, q, permAudited_eq_image]
    exact heq ▸ stronglyMeasurable_permFiltration_of_factor n g_fac
  have hm_m (n : ℕ) : StronglyMeasurable[permFiltration n] (fun ω ↦ lamMinus n ω θstar) := by
    let g_fac : (Fin (min n 4) → Fin 4) → ℝ := fun pf ↦
      let A := Finset.univ.image pf
      let u := ipwUpperBound witnessPop (mislabelMatrix Bool) witnessVerified A (laplacePred A)
        (pasStratProb A)
      if θstar < u then min (1 / 10 : ℝ) ((9 / 10 : ℝ) / (u - θstar)) else (1 / 10 : ℝ)
    have heq : (fun ω ↦ lamMinus n ω θstar) = fun ω ↦ g_fac (permPrefix n ω) := funext fun ω ↦ by
      simp only [lamMinus, g_fac, hpi_pas, q, permAudited_eq_image]
    exact heq ▸ stronglyMeasurable_permFiltration_of_factor n g_fac
  have hstake_pos : ∀ n ω m, 0 < lamPlus n ω m ∧ 0 < lamMinus n ω m := fun n ω m ↦ by
    refine ⟨?_, ?_⟩
    · dsimp only [lamPlus]; split_ifs with h
      · exact lt_min (by norm_num) (div_pos (by norm_num) (sub_pos.mpr h))
      · norm_num
    · dsimp only [lamMinus]; split_ifs with h
      · exact lt_min (by norm_num) (div_pos (by norm_num) (sub_pos.mpr h))
      · norm_num
  have hp_fac : ∀ n, ∀ᵐ ω ∂P, 0 ≤ 1 + lamPlus n ω θstar * (Z n ω - θstar) := fun n ↦ by
    filter_upwards [ae_ipwBounds_of_isAdaptiveAudit witnessPop hAudit n (mislabelMatrix Bool)
      witnessVerified (q n)] with ω hbd
    refine (one_add_mul_sub_ge_one_tenth (hstake_pos n ω θstar).1.le hbd.1 fun hlt ↦ ?_).trans'
      (by norm_num)
    dsimp only [lamPlus]; simp only [hlt, ↓reduceIte]; exact min_le_right _ _
  have hm_fac : ∀ n, ∀ᵐ ω ∂P, 0 ≤ 1 - lamMinus n ω θstar * (Z n ω - θstar) := fun n ↦ by
    filter_upwards [ae_ipwBounds_of_isAdaptiveAudit witnessPop hAudit n (mislabelMatrix Bool)
      witnessVerified (q n)] with ω hbd
    refine (one_sub_mul_sub_ge_one_tenth (hstake_pos n ω θstar).2.le hbd.2 fun hlt ↦ ?_).trans'
      (by norm_num)
    dsimp only [lamMinus]; simp only [hlt, ↓reduceIte]; exact min_le_right _ _
  have hcov_lin := linearConfSet_coverage hAudit (mislabelMatrix Bool) witnessVerified hq_m hq_bdd
    hp_m hm_m hp_fac hm_fac (α := 1 / 5) (by norm_num)
  have hcov_grid := gridConfSet_coverage hAudit mislabelMatrix_mem_Icc witnessVerified hq_m hq_bdd
    (lam := fun _ _ ↦ (1 / 4 : ℝ)) (fun _ ↦ stronglyMeasurable_const)
    (fun _ ↦ Eventually.of_forall fun _ ↦ by norm_num) (M := 4) (by norm_num)
    (α := 1 / 5) (by norm_num)
  have hpi_var : ∃ ω₁ ω₂ : Perm4, pi 1 ω₁ false ≠ pi 1 ω₂ false := by
    refine ⟨Equiv.refl (Fin 4), Equiv.swap (0 : Fin 4) (2 : Fin 4), ne_of_lt ?_⟩
    have hsq4 : Real.sqrt 4 = 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have hA1 : permAudited 1 (Equiv.refl (Fin 4)) = {(0 : Fin 4)} := by simp [permAudited, permRec]
    have hA2 : permAudited 1 (Equiv.swap (0 : Fin 4) 2) = {(2 : Fin 4)} := by
      simp [permAudited, permRec]
    have hrem : remSize witnessPop {0} false = 1 ∧ remSize witnessPop {0} true = 2 ∧
        remSize witnessPop {2} false = 2 ∧ remSize witnessPop {2} true = 1 := by
      simp only [remSize_def, remRecords_def, witnessPop]; decide
    have hstd_unif (A : Finset (Fin 4)) (g : Bool) (hq : ∀ s, laplacePred A g s = 1 / 2) :
        predStratumStd witnessPop (mislabelMatrix Bool) (laplacePred A) g = 1 / 2 := by
      have hm : predStratumMean witnessPop (mislabelMatrix Bool) (laplacePred A) g = 1 / 2 := by
        simp [predStratumMean_def, hq, mislabelMatrix_apply, witnessPop]; cases g <;> norm_num
      have hv : predStratumVar witnessPop (mislabelMatrix Bool) (laplacePred A) g =
          (1 / 2 : ℝ) ^ 2 := by
        rw [predStratumVar_def, hm]
        cases g <;> (simp [hq, mislabelMatrix_apply, witnessPop]; norm_num)
      rw [predStratumStd_def, hv, Real.sqrt_sq (by norm_num)]
    have hs1f_le : predStratumStd witnessPop (mislabelMatrix Bool)
        (q 1 (Equiv.refl (Fin 4))) false ≤ 1 / 2 := by
      have hc : ∀ s : Bool, stratumVerifiedCount witnessPop witnessVerified {0} false s =
          if s then 0 else 1 := fun s ↦ by cases s <;> (rw [stratumVerifiedCount_def]; decide)
      have h0 : q 1 (Equiv.refl (Fin 4)) false false = 2 / 3 := by
        simp [q, hA1, laplacePred, stratumVerifiedTotal_def, hc]; norm_num
      have h1 : q 1 (Equiv.refl (Fin 4)) false true = 1 / 3 := by
        simp [q, hA1, laplacePred, stratumVerifiedTotal_def, hc]; norm_num
      have hmu : predStratumMean witnessPop (mislabelMatrix Bool)
          (q 1 (Equiv.refl (Fin 4))) false = 1 / 3 := by
        simp [predStratumMean_def, witnessPop, mislabelMatrix_apply, h1]
      have hv : predStratumVar witnessPop (mislabelMatrix Bool)
          (q 1 (Equiv.refl (Fin 4))) false = 2 / 9 := by
        rw [predStratumVar_def, hmu]; simp [witnessPop, mislabelMatrix_apply, h0, h1]; norm_num
      rw [predStratumStd_def, hv]
      exact (Real.sqrt_le_sqrt (by norm_num : (2 / 9 : ℝ) ≤ 1 / 4)).trans_eq
        (by simp [Real.sqrt_inv, hsq4])
    have hs1t : predStratumStd witnessPop (mislabelMatrix Bool)
        (q 1 (Equiv.refl (Fin 4))) true = 1 / 2 := by
      have hc : ∀ s : Bool, stratumVerifiedCount witnessPop witnessVerified {0} true s = 0 :=
        fun s ↦ by cases s <;> (rw [stratumVerifiedCount_def]; decide)
      simpa only [q, hA1] using hstd_unif {0} true fun s ↦ by
        simp [laplacePred, stratumVerifiedTotal_def, hc]
    have hs2f : predStratumStd witnessPop (mislabelMatrix Bool)
        (q 1 (Equiv.swap (0 : Fin 4) 2)) false = 1 / 2 := by
      have hc : ∀ s : Bool, stratumVerifiedCount witnessPop witnessVerified {2} false s = 0 :=
        fun s ↦ by cases s <;> (rw [stratumVerifiedCount_def]; decide)
      simpa only [q, hA2] using hstd_unif {2} false fun s ↦ by
        simp [laplacePred, stratumVerifiedTotal_def, hc]
    have hs1f_nn := predStratumStd_nonneg witnessPop (mislabelMatrix Bool)
      (q 1 (Equiv.refl (Fin 4))) false
    have hs2t_nn := predStratumStd_nonneg witnessPop (mislabelMatrix Bool)
      (q 1 (Equiv.swap (0 : Fin 4) 2)) true
    have hval1 : pi 1 (Equiv.refl (Fin 4)) false ≤ 1 / 3 := by
      dsimp only [pi]; rw [pasPolicy_apply, pasAllocation_def, hA1]
      simp only [Fintype.sum_bool, hrem.1, hrem.2.1, hs1t, Nat.cast_one, Nat.cast_ofNat, one_mul,
        show (2 : ℝ) + 1 = 3 by norm_num, OfNat.ofNat_ne_zero, ↓reduceIte,
        show (2 : ℝ) * (1 / 2 : ℝ) = 1 by norm_num]
      simp only [show 1 + predStratumStd witnessPop (mislabelMatrix Bool)
        (q 1 (Equiv.refl (Fin 4))) false ≠ 0 by linarith, ↓reduceIte]
      have hrat : predStratumStd witnessPop (mislabelMatrix Bool) (q 1 (Equiv.refl (Fin 4))) false /
          (1 + predStratumStd witnessPop (mislabelMatrix Bool)
            (q 1 (Equiv.refl (Fin 4))) false) ≤ 1 / 3 :=
        (div_le_iff₀ (by linarith)).mpr (by linarith)
      linarith
    have hval2 : (1 / 3 : ℝ) < pi 1 (Equiv.swap (0 : Fin 4) 2) false := by
      dsimp only [pi]; rw [pasPolicy_apply, pasAllocation_def, hA2]
      simp only [Fintype.sum_bool, hrem.2.2.1, hrem.2.2.2, hs2f, Nat.cast_one, Nat.cast_ofNat,
        one_mul, show (1 : ℝ) + 2 = 3 by norm_num, OfNat.ofNat_ne_zero, ↓reduceIte,
        show (2 : ℝ) * (1 / 2 : ℝ) = 1 by norm_num]
      simp only [show predStratumStd witnessPop (mislabelMatrix Bool)
        (q 1 (Equiv.swap (0 : Fin 4) 2)) true + 1 ≠ 0 by linarith, ↓reduceIte]
      have hpos : (0 : ℝ) < 1 / (predStratumStd witnessPop (mislabelMatrix Bool)
          (q 1 (Equiv.swap (0 : Fin 4) 2)) true + 1) := div_pos zero_lt_one (by linarith)
      linarith
    exact lt_of_le_of_lt hval1 hval2
  exact ⟨hP, by rw [hθ_eq]; norm_num, by rw [hθ_eq]; norm_num, hpi_var, hAudit, hstake_pos,
    hcov_lin, hcov_grid⟩

private noncomputable def entStratProb (A : Finset (Fin 4)) (g : Bool) : ℝ :=
  let D : Bool → Bool → ℝ := fun _ s ↦ refCrossCoeff (1 / 10) (plugInProp witnessPop witnessVerified
    A (laplacePred A)) s
  entropyPasAllocation witnessPop A (predStratumMean witnessPop D (laplacePred A))
    (predStratumStd witnessPop D (laplacePred A)) g

private lemma entStratProb_h1p (A : Finset (Fin 4)) (k : Bool) :
    let D : Bool → Bool → ℝ := fun _ s ↦ refCrossCoeff (1 / 10)
      (plugInProp witnessPop witnessVerified A (laplacePred A)) s
    0 ≤ 1 + predStratumMean witnessPop D (laplacePred A) k := by
  intro D
  have hpsi : ∀ s, 0 ≤ D false s := fun s ↦ (refCrossCoeff_mem_Icc (by norm_num) (by norm_num)
    (plugInProp_nonneg witnessPop witnessVerified A (laplacePred_nonneg A))
    (sum_plugInProp witnessPop witnessVerified A (sum_laplacePred A)) s).1
  have hmu : 0 ≤ predStratumMean witnessPop D (laplacePred A) k := by
    rw [predStratumMean_def]
    exact Finset.sum_nonneg fun s _ ↦ mul_nonneg (hpsi s) (laplacePred_nonneg A k s)
  linarith

private lemma entStratProb_nonneg (A : Finset (Fin 4)) (g : Bool) : 0 ≤ entStratProb A g :=
  entropyPasAllocation_nonneg witnessPop A (entStratProb_h1p A)
    (predStratumStd_nonneg witnessPop _ (laplacePred A)) g

private lemma sum_entStratProb (A : Finset (Fin 4)) (hA : A ≠ Finset.univ) :
    ∑ g : Bool, entStratProb A g = 1 := sum_entropyPasAllocation_eq_one witnessPop hA _ _

private lemma entStratProb_zero (A : Finset (Fin 4)) (g : Bool) (h0 : remSize witnessPop A g = 0) :
    entStratProb A g = 0 := by simp [entStratProb, entropyPasAllocation_def, h0]

private lemma entStratProb_pos (A : Finset (Fin 4)) (g : Bool)
    (hg : 0 < remSize witnessPop A g) : 0 < entStratProb A g :=
  entropyPasAllocation_pos_of_rem_pos witnessPop A (entStratProb_h1p A)
    (predStratumStd_nonneg witnessPop _ (laplacePred A)) hg

/-- Trajectory probability measure on `Perm4` induced by the adaptive `entropyPasPolicy`. -/
noncomputable def entAuditMeasure : @Measure Perm4 ⊤ :=
  @PMF.toMeasure Perm4 ⊤
    (permPMF entStratProb entStratProb_nonneg sum_entStratProb entStratProb_zero)

/-- Positive uniform lower bound denominator ensuring `SatisfiesLowerCap` for `entLamL`. -/
noncomputable def entLamDenom (A : Finset (Fin 4)) (pi mu : Bool → ℝ) (n : ℕ) : ℝ :=
  1 + Real.log 2 + Real.log (1 + (Fintype.card Bool : ℝ) / (Fintype.card (Fin 4) : ℝ)) +
    (n : ℝ) / (Fintype.card (Fin 4) : ℝ) +
    ∑ g : Bool, (if 0 < remSize witnessPop A g then
      ((remSize witnessPop A g : ℝ) / ((Fintype.card (Fin 4) : ℝ) * pi g)) * (1 + |mu g|) else 0) +
    ((Fintype.card (Fin 4) : ℝ))⁻¹ * ∑ k : Bool, (remSize witnessPop A k : ℝ) * |mu k|

/-- Adaptive strictly positive lower-profile betting stake `1 / entLamDenom`. -/
noncomputable def entLamL (A : Finset (Fin 4)) (pi mu : Bool → ℝ) (n : ℕ) : ℝ :=
  1 / entLamDenom A pi mu n

private lemma entLamDenom_pos {A : Finset (Fin 4)} {pi mu : Bool → ℝ} {n : ℕ}
    (hpi : ∀ g, 0 < remSize witnessPop A g → 0 < pi g) : 0 < entLamDenom A pi mu n := by
  have hs1 : 0 ≤ ∑ g : Bool, (if 0 < remSize witnessPop A g then
      ((remSize witnessPop A g : ℝ) / ((Fintype.card (Fin 4) : ℝ) * pi g)) * (1 + |mu g|)
      else 0) := Finset.sum_nonneg fun g _ ↦ by
    split_ifs with hg
    · exact mul_nonneg (div_nonneg (Nat.cast_nonneg _)
        (mul_pos (by norm_num) (hpi g hg)).le) (by positivity)
    · exact le_rfl
  have hs2 : 0 ≤ ((Fintype.card (Fin 4) : ℝ))⁻¹ *
      ∑ k : Bool, (remSize witnessPop A k : ℝ) * |mu k| :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ by positivity)
  dsimp only [entLamDenom]
  linarith [Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2),
    Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 1 + (Fintype.card Bool : ℝ) /
      (Fintype.card (Fin 4) : ℝ)),
    show (0 : ℝ) ≤ (n : ℝ) / (Fintype.card (Fin 4) : ℝ) by positivity]

private lemma satisfiesLowerCap_entLamL (A : Finset (Fin 4)) {pi mu : Bool → ℝ} (n : ℕ)
    (hpi : ∀ g, 0 < remSize witnessPop A g → 0 < pi g) :
    SatisfiesLowerCap witnessPop A n mu pi (entLamL A pi mu n) (Real.log (Fintype.card Bool)) := by
  have hdenom_pos : 0 < entLamDenom A pi mu n := entLamDenom_pos hpi
  have hs1_nn : ∀ g : Bool, 0 ≤ if 0 < remSize witnessPop A g then
      ((remSize witnessPop A g : ℝ) / ((Fintype.card (Fin 4) : ℝ) * pi g)) * (1 + |mu g|)
      else 0 := fun g ↦ by
    split_ifs with hg
    · exact mul_nonneg (div_nonneg (Nat.cast_nonneg _)
        (mul_pos (by norm_num) (hpi g hg)).le) (by positivity)
    · exact le_rfl
  have hs1_sum_nn : 0 ≤ ∑ g : Bool, (if 0 < remSize witnessPop A g then
      ((remSize witnessPop A g : ℝ) / ((Fintype.card (Fin 4) : ℝ) * pi g)) * (1 + |mu g|)
      else 0) := Finset.sum_nonneg fun g _ ↦ hs1_nn g
  have hs2_nn : 0 ≤ ((Fintype.card (Fin 4) : ℝ))⁻¹ *
      ∑ k : Bool, (remSize witnessPop A k : ℝ) * |mu k| :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ by positivity)
  have hcard_log : Real.log (Fintype.card Bool) = Real.log 2 := by norm_num
  rw [satisfiesLowerCap_def]
  refine ⟨one_div_nonneg.mpr hdenom_pos.le, fun _ ↦ ?_, fun g hg ↦ ?_⟩
  · have hle : 1 + Real.log (Fintype.card Bool) +
        Real.log (1 + (Fintype.card Bool : ℝ) / (Fintype.card (Fin 4) : ℝ)) ≤
        entLamDenom A pi mu n := by
      dsimp only [entLamDenom]; rw [hcard_log]
      linarith [show (0 : ℝ) ≤ (n : ℝ) / (Fintype.card (Fin 4) : ℝ) by positivity]
    rw [entLamL, one_div_mul_eq_div, div_le_one hdenom_pos]; exact hle
  · have hterm_le : ((remSize witnessPop A g : ℝ) / ((Fintype.card (Fin 4) : ℝ) * pi g)) *
        (1 + mu g) ≤ ∑ k : Bool, (if 0 < remSize witnessPop A k then
          ((remSize witnessPop A k : ℝ) / ((Fintype.card (Fin 4) : ℝ) * pi k)) * (1 + |mu k|)
          else 0) := by
      refine le_trans ?_ (Finset.single_le_sum (fun k _ ↦ hs1_nn k) (Finset.mem_univ g))
      simp only [hg, ↓reduceIte]
      exact mul_le_mul_of_nonneg_left (by linarith [le_abs_self (mu g)])
        (div_nonneg (Nat.cast_nonneg _) (mul_pos (by norm_num) (hpi g hg)).le)
    have hneg_le : -(((Fintype.card (Fin 4) : ℝ))⁻¹ *
          ∑ k : Bool, (remSize witnessPop A k : ℝ) * mu k) ≤
        ((Fintype.card (Fin 4) : ℝ))⁻¹ *
          ∑ k : Bool, (remSize witnessPop A k : ℝ) * |mu k| := by
      rw [← mul_neg]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_le_sum fun k _ ↦ by
        rw [← mul_neg]; exact mul_le_mul_of_nonneg_left (neg_le_abs _) (Nat.cast_nonneg _)
    have hle : (n : ℝ) / (Fintype.card (Fin 4) : ℝ) +
        ((remSize witnessPop A g : ℝ) / ((Fintype.card (Fin 4) : ℝ) * pi g)) * (1 + mu g) -
        ((Fintype.card (Fin 4) : ℝ))⁻¹ * ∑ k : Bool, (remSize witnessPop A k : ℝ) * mu k +
        Real.log (Fintype.card Bool) +
        Real.log (1 + (Fintype.card Bool : ℝ) / (Fintype.card (Fin 4) : ℝ)) ≤
        entLamDenom A pi mu n := by
      dsimp only [entLamDenom]; rw [hcard_log]
      have hl2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num); linarith
    rw [entLamL, one_div_mul_eq_div, div_le_one hdenom_pos]; exact hle

private lemma supportingPlaneLowerBound_congr_lt {I L G Ω₁ Ω₂ : Type*} [Fintype I] [Fintype L]
    [Fintype G] [DecidableEq I] [DecidableEq L] [DecidableEq G]
    (pop : LabeledPopulation I L G) (v : I → L)
    {a₁ : ℕ → Ω₁ → Finset I} {r₁ : ℕ → Ω₁ → I} {pi₁ mu₁ : ℕ → Ω₁ → G → ℝ} {lam₁ : ℕ → Ω₁ → ℝ}
    {a₂ : ℕ → Ω₂ → Finset I} {r₂ : ℕ → Ω₂ → I} {pi₂ mu₂ : ℕ → Ω₂ → G → ℝ} {lam₂ : ℕ → Ω₂ → ℝ}
    (p₀ : L → ℝ) (h : ℝ) (t : ℕ) (ω₁ : Ω₁) (ω₂ : Ω₂)
    (ha_le : ∀ i ≤ t, a₁ i ω₁ = a₂ i ω₂) (hr : ∀ i < t, r₁ i ω₁ = r₂ i ω₂)
    (hpi : ∀ i < t, pi₁ i ω₁ = pi₂ i ω₂) (hmu : ∀ i < t, mu₁ i ω₁ = mu₂ i ω₂)
    (hlam : ∀ i < t, lam₁ i ω₁ = lam₂ i ω₂) :
    supportingPlaneLowerBound pop v a₁ r₁ pi₁ mu₁ lam₁ p₀ h t ω₁ =
      supportingPlaneLowerBound pop v a₂ r₂ pi₂ mu₂ lam₂ p₀ h t ω₂ := by
  have hE : lowerEntropyEProcess pop v a₁ r₁ pi₁ mu₁ lam₁ p₀ h t ω₁ =
      lowerEntropyEProcess pop v a₂ r₂ pi₂ mu₂ lam₂ p₀ h t ω₂ := by
    simp only [lowerEntropyEProcess_def, bettingWealthProcess_eq_prod]
    refine Finset.prod_congr rfl fun i hi ↦ ?_
    have hi' := Finset.mem_range.mp hi
    rw [ha_le i hi'.le, hr i hi', hpi i hi', hmu i hi', hlam i hi']
  have hF : lowerLogProfile pop v a₁ r₁ pi₁ mu₁ lam₁ p₀ h t ω₁ =
      lowerLogProfile pop v a₂ r₂ pi₂ mu₂ lam₂ p₀ h t ω₂ := by
    simp only [lowerLogProfile_def, hE]
  have hG : lowerLogProfileGrad pop v a₁ r₁ pi₁ mu₁ lam₁ t ω₁ h p₀ =
      lowerLogProfileGrad pop v a₂ r₂ pi₂ mu₂ lam₂ t ω₂ h p₀ := by
    ext s; simp only [lowerLogProfileGrad_def]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hi' := Finset.mem_range.mp hi
    rw [ha_le i hi'.le, hr i hi', hpi i hi', hmu i hi', hlam i hi']
  simp only [supportingPlaneLowerBound_def, hF, hG, ha_le t le_rfl]

/-- **Joint non-vacuity witness for entropy auditing (`sec:entropy`, `ent:prop:upper`,
`ent:thm:lower`, `ent:prop:profile`, `ent:prop:cross`, `alg:entropy`)**: on a genuine sequential
audit space over `Equiv.Perm (Fin 4)` with `0 < H(p^\star) < log 2`, adaptive `entropyPasPolicy`,
strictly positive stakes `lamU` and `lamL`, supporting-plane rule-out on `[0, 1/4, 1/2, 3/4]`,
and `α_- = α_+ = 1 / 10`, all hypotheses of `twoSidedEntropyCS_valid`,
`supportingPlaneLowerBound_le`, and `crossGrid_entropyCS_valid` hold jointly. -/
theorem entropyAudit_nonvacuous :
    let _ : MeasurableSpace Perm4 := ⊤
    let P : Measure Perm4 := entAuditMeasure
    let q : ℕ → Perm4 → Bool → Bool → ℝ := fun n ω ↦ laplacePred (permAudited n ω)
    let r : ℕ → Perm4 → Bool → ℝ := fun n ω ↦
      smoothedRef (1 / 10) (plugInProp witnessPop witnessVerified (permAudited n ω) (q n ω))
    let muHat : ℕ → Perm4 → Bool → ℝ := fun n ω ↦ predStratumMean witnessPop
      (fun _ s ↦ refCrossCoeff (1 / 10) (plugInProp witnessPop witnessVerified (permAudited n ω)
        (q n ω)) s) (q n ω)
    let pi := entropyPasPolicy witnessPop witnessVerified (1 / 10) q permAudited
    let lamU : ℕ → Perm4 → ℝ := fun n ω ↦ (9 / 10 : ℝ) / max 1
      (upperEntropyRange witnessPop witnessVerified (permAudited n ω) (q n ω) (r n ω) (pi n ω))
    let lamL : ℕ → Perm4 → ℝ := fun n ω ↦ entLamL (permAudited n ω) (pi n ω) (muHat n ω) n
    let pCand : ℕ → Perm4 → Bool → ℝ := fun _ _ _ ↦ (1 / 2 : ℝ)
    let ruleOut := supportingPlaneRuleOut witnessPop witnessVerified permAudited permRec pi
      muHat lamL pCand (1 / 10)
    let EU := upperEntropyEProcess witnessPop witnessVerified permAudited permRec pi q r lamU
    let L_b := lowerEntropyBound ruleOut (Fintype.card Bool)
    let U_b := upperEntropyBound EU (Fintype.card Bool) (1 / 10)
    let L_g := crossGridLower EU ruleOut [0, 1 / 4, 1 / 2, 3 / 4] (Fintype.card Bool) (1 / 10)
    let U_g := crossGridUpper EU ruleOut [0, 1 / 4, 1 / 2, 3 / 4] (Fintype.card Bool) (1 / 10)
    let pstar := correctedProp (fun r₀ s ↦ (confusionMatrix witnessPop witnessVerified r₀ s : ℝ))
    IsProbabilityMeasure P ∧
      0 < shannonVec pstar ∧ shannonVec pstar < Real.log (Fintype.card Bool) ∧
      IsAdaptiveAudit permFiltration P witnessPop permAudited permRec pi ∧
      (∀ n ω, 0 < lamU n ω ∧ 0 < lamL n ω) ∧
      (1 - (1 / 10 : ℝ) - (1 / 10 : ℝ) ≤
        P.real {ω | ∀ t : ℕ, L_b t ω ≤ shannonVec pstar ∧ shannonVec pstar ≤ U_b t ω}) ∧
      (1 - (1 / 10 : ℝ) - (1 / 10 : ℝ) ≤
        P.real {ω | ∀ t : ℕ, L_g t ω ≤ shannonVec pstar ∧ shannonVec pstar ≤ U_g t ω}) := by
  intro _ P q r muHat pi lamU lamL pCand ruleOut EU L_b U_b L_g U_g pstar
  have hP : IsProbabilityMeasure P := by
    dsimp only [P, entAuditMeasure]; exact PMF.toMeasure.isProbabilityMeasure _
  obtain ⟨hH0, hH1⟩ := witnessPop_shannon_bounds
  have hpi_ent : pi = fun n ω g ↦ entStratProb (permAudited n ω) g := by
    ext n ω g; dsimp only [pi, entStratProb]; rw [entropyPasPolicy_apply]
  have hAudit : IsAdaptiveAudit permFiltration P witnessPop permAudited permRec pi := by
    dsimp only [P, entAuditMeasure]; rw [hpi_ent]
    exact permPMF_isAdaptiveAudit entStratProb entStratProb_nonneg sum_entStratProb
      entStratProb_zero entStratProb_pos
  have hq_m : ∀ n g s, StronglyMeasurable[permFiltration n] (fun ω ↦ q n ω g s) := fun n g s ↦
    (funext fun ω ↦ by simp only [q, permAudited_eq_image] :
        (fun ω ↦ q n ω g s) = fun ω ↦ laplacePred (Finset.univ.image (permPrefix n ω)) g s) ▸
      stronglyMeasurable_permFiltration_of_factor n (fun f ↦ laplacePred (Finset.univ.image f) g s)
  have hq_bdd : ∀ n, ∃ C : ℝ, ∀ᵐ ω ∂P, ∀ g s, |q n ω g s| ≤ C := fun n ↦
    ⟨1, Eventually.of_forall fun ω g s ↦ abs_le.mpr
      ⟨by linarith [laplacePred_nonneg (permAudited n ω) g s],
        laplacePred_le_one (permAudited n ω) g s⟩⟩
  have hr_m : ∀ n s, StronglyMeasurable[permFiltration n] (fun ω ↦ r n ω s) := fun n s ↦ by
    let r_fac : (Fin (min n 4) → Fin 4) → ℝ := fun f ↦ smoothedRef (1 / 10)
      (plugInProp witnessPop witnessVerified (Finset.univ.image f)
        (laplacePred (Finset.univ.image f))) s
    have hr_eq : (fun ω ↦ r n ω s) = fun ω ↦ r_fac (permPrefix n ω) := funext fun ω ↦ by
      simp only [r, r_fac, q, permAudited_eq_image]
    exact hr_eq ▸ stronglyMeasurable_permFiltration_of_factor n r_fac
  have hr_bounds : ∀ n ω s,
      (1 / 20 : ℝ) ≤ r n ω s ∧ r n ω s ≤ 1 ∧ ∑ t : Bool, r n ω t = 1 := fun n ω s ↦ by
    have hp_nn := plugInProp_nonneg witnessPop witnessVerified (permAudited n ω)
      (laplacePred_nonneg (permAudited n ω))
    have hp_sum := sum_plugInProp witnessPop witnessVerified (permAudited n ω)
      (sum_laplacePred (permAudited n ω))
    have hbd := smoothedRef_bounds (η := 1 / 10) (by norm_num) (by norm_num) hp_nn hp_sum s
    have h3 := sum_smoothedRef (1 / 10) hp_sum
    have hlo : (1 / 20 : ℝ) ≤ (1 / 10 : ℝ) / (Fintype.card Bool : ℝ) := by norm_num
    exact ⟨hlo.trans hbd.1, hbd.2, h3⟩
  have hr_bdd : ∀ n, ∃ B : ℝ, ∀ᵐ ω ∂P, ∀ s, |Real.log (1 / r n ω s)| ≤ B := fun n ↦
    ⟨Real.log 20, Eventually.of_forall fun ω s ↦ by
      obtain ⟨hlo, hhi, _⟩ := hr_bounds n ω s
      have hpos : 0 < 1 / r n ω s := div_pos zero_lt_one (lt_of_lt_of_le (by norm_num) hlo)
      have hge1 : 1 ≤ 1 / r n ω s := (one_le_div (lt_of_lt_of_le (by norm_num) hlo)).mpr hhi
      have hle20 : 1 / r n ω s ≤ 20 := by rw [div_le_iff₀ (by linarith)]; linarith
      rw [abs_of_nonneg (Real.log_nonneg hge1)]; exact Real.log_le_log hpos hle20⟩
  have hr_simplex : ∀ n, ∀ᵐ ω ∂P, (∀ s, 0 < r n ω s) ∧ ∑ s : Bool, r n ω s ≤ 1 := fun n ↦
    Eventually.of_forall fun ω ↦
      ⟨fun s ↦ lt_of_lt_of_le (by norm_num) (hr_bounds n ω s).1, (hr_bounds n ω false).2.2.le⟩
  have hmu_m : ∀ n g, StronglyMeasurable[permFiltration n] (fun ω ↦ muHat n ω g) := fun n g ↦ by
    let mu_fac : (Fin (min n 4) → Fin 4) → ℝ := fun f ↦ predStratumMean witnessPop
      (fun _ s ↦ refCrossCoeff (1 / 10) (plugInProp witnessPop witnessVerified
        (Finset.univ.image f) (laplacePred (Finset.univ.image f))) s)
      (laplacePred (Finset.univ.image f)) g
    have hmu_eq : (fun ω ↦ muHat n ω g) = fun ω ↦ mu_fac (permPrefix n ω) := funext fun ω ↦ by
      simp only [muHat, mu_fac, q, permAudited_eq_image]
    exact hmu_eq ▸ stronglyMeasurable_permFiltration_of_factor n mu_fac
  have hmu_bdd : ∀ n, ∃ C : ℝ, ∀ᵐ ω ∂P, ∀ g, |muHat n ω g| ≤ C := fun n ↦
    ⟨Real.log 20, Eventually.of_forall fun ω g ↦ by
      have hp_nn := plugInProp_nonneg witnessPop witnessVerified (permAudited n ω)
        (laplacePred_nonneg (permAudited n ω))
      have hp_sum := sum_plugInProp witnessPop witnessVerified (permAudited n ω)
        (sum_laplacePred (permAudited n ω))
      have hψ := refCrossCoeff_mem_Icc (η := 1 / 10) (by norm_num) (by norm_num) hp_nn hp_sum
      have hψ_bdd : ∀ s : Bool, refCrossCoeff (1 / 10)
          (plugInProp witnessPop witnessVerified (permAudited n ω) (q n ω)) s ≤ Real.log 20 :=
        fun s ↦ (hψ s).2.trans_eq (by congr 1; norm_num)
      have hnn : 0 ≤ muHat n ω g := by
        dsimp only [muHat]; rw [predStratumMean_def]
        exact Finset.sum_nonneg fun s _ ↦ mul_nonneg (hψ s).1 (laplacePred_nonneg _ g s)
      have hle : muHat n ω g ≤ Real.log 20 := by
        dsimp only [muHat]; rw [predStratumMean_def]
        calc ∑ s : Bool, refCrossCoeff (1 / 10)
              (plugInProp witnessPop witnessVerified (permAudited n ω) (q n ω)) s * q n ω g s
            ≤ ∑ s : Bool, Real.log 20 * q n ω g s :=
              Finset.sum_le_sum fun s _ ↦
                mul_le_mul_of_nonneg_right (hψ_bdd s) (laplacePred_nonneg _ g s)
          _ = Real.log 20 * ∑ s : Bool, q n ω g s := (Finset.mul_sum _ _ _).symm
          _ = Real.log 20 := by rw [sum_laplacePred, mul_one]
      exact abs_le.mpr ⟨by linarith [Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 20)], hle⟩⟩
  have hlamU_m : ∀ n, StronglyMeasurable[permFiltration n] (lamU n) := fun n ↦ by
    let u_fac : (Fin (min n 4) → Fin 4) → ℝ := fun f ↦
      let A := Finset.univ.image f; let qf := laplacePred A
      let rf := smoothedRef (1 / 10) (plugInProp witnessPop witnessVerified A qf)
      (9 / 10 : ℝ) / max 1 (upperEntropyRange witnessPop witnessVerified A qf rf (entStratProb A))
    have hu_eq : lamU n = fun ω ↦ u_fac (permPrefix n ω) := funext fun ω ↦ by
      simp only [lamU, u_fac, q, r, hpi_ent, permAudited_eq_image]
    exact hu_eq ▸ stronglyMeasurable_permFiltration_of_factor n u_fac
  have hlamL_m : ∀ n, StronglyMeasurable[permFiltration n] (lamL n) := fun n ↦ by
    let l_fac : (Fin (min n 4) → Fin 4) → ℝ := fun f ↦
      let A := Finset.univ.image f; let qf := laplacePred A
      entLamL A (entStratProb A) (predStratumMean witnessPop (fun _ s ↦ refCrossCoeff (1 / 10)
        (plugInProp witnessPop witnessVerified A qf) s) qf) n
    have hl_eq : lamL n = fun ω ↦ l_fac (permPrefix n ω) := funext fun ω ↦ by
      simp only [lamL, l_fac, muHat, hpi_ent, q, permAudited_eq_image]
    exact hl_eq ▸ stronglyMeasurable_permFiltration_of_factor n l_fac
  have hstake_pos : ∀ n ω, 0 < lamU n ω ∧ 0 < lamL n ω := fun n ω ↦
    ⟨div_pos (by norm_num) (lt_of_lt_of_le zero_lt_one (le_max_left _ _)),
      one_div_pos.mpr (entLamDenom_pos fun g hg ↦ by
        rw [hpi_ent]; exact entStratProb_pos _ g hg)⟩
  have hcapU0 : ∀ n, ∀ᵐ ω ∂P, SatisfiesUpperCap
      (upperEntropyRange witnessPop witnessVerified (permAudited n ω) (q n ω) (r n ω) (pi n ω))
      0 (lamU n ω) := fun n ↦ Eventually.of_forall fun ω ↦ by
    rw [satisfiesUpperCap_def]
    refine ⟨(hstake_pos n ω).1.le, fun hpos ↦ ?_⟩
    rw [sub_zero] at hpos ⊢
    exact div_le_div_of_nonneg_left (by norm_num) hpos (le_max_right _ _)
  have hcapL_log : ∀ n, ∀ᵐ ω ∂P, SatisfiesLowerCap witnessPop (permAudited n ω) n (muHat n ω)
      (pi n ω) (lamL n ω) (Real.log (Fintype.card Bool)) :=
    fun n ↦ Eventually.of_forall fun ω ↦ by
      have hpi_at : pi n ω = entStratProb (permAudited n ω) := by
        ext g; rw [hpi_ent]
      dsimp only [lamL]; rw [hpi_at]
      exact satisfiesLowerCap_entLamL (permAudited n ω) n (entStratProb_pos _)
  have hpCand : ∀ s, ∀ᵐ (ω : Perm4) ∂P,
      pCand s ω ∈ Set.range fun u : Convexity.StdSimplex ℝ Bool ↦ ⇑u.weights := fun s ↦
    Eventually.of_forall fun ω ↦ (Convexity.StdSimplex.mem_range_toFun_comp_weights_iff
      (R := ℝ) (X := Bool)).mpr ⟨fun _ ↦ by norm_num, by simp [pCand]⟩
  have hae_capL := ae_all_iff.mpr hcapL_log
  have hae_rem := ae_all_iff.mpr fun i ↦ hAudit.ae_univ_or_notMem_and_pi_pos i
  have hae_cand := ae_all_iff.mpr hpCand
  have hcert_std : ∀ᵐ ω ∂P, ∀ s h, h ∈ Set.Icc (0 : ℝ) (Real.log (Fintype.card Bool)) →
      ruleOut s ω h → ∀ p ∈ feasibleCompSet witnessPop witnessVerified (permAudited s ω),
        Real.log (1 / (1 / 10 : ℝ)) ≤
          lowerLogProfile witnessPop witnessVerified permAudited permRec pi muHat lamL p h s ω := by
    filter_upwards [hae_capL, hae_rem, hae_cand] with ω hcapω hremω hcandω s h hh_icc hrule p hp
    have hle := supportingPlaneLowerBound_le witnessPop witnessVerified permAudited permRec pi
      muHat lamL (fun _ ↦ Real.log (Fintype.card Bool)) s ω
      (fun i _ ↦ hAudit.audited_card_le i ω) (fun i _ ↦ hcapω i) (fun _ _ ↦ hh_icc.2)
      (fun i _ ↦ hremω i) (hcandω s) hp
    dsimp only [ruleOut] at hrule; rw [supportingPlaneRuleOut_def] at hrule
    exact hrule.trans hle
  have hcov_two := twoSidedEntropyCS_valid hAudit witnessVerified hq_m hq_bdd hr_m hr_bdd
    hr_simplex hlamU_m hcapU0 hmu_m hmu_bdd hlamL_m hcapL_log (αm := (1 / 10 : ℝ))
    (αp := (1 / 10 : ℝ)) (by norm_num) (by norm_num) hcert_std
  have hrule_m : ∀ h ∈ ([0, 1 / 4, 1 / 2, 3 / 4] : List ℝ), ∀ n,
      MeasurableSet[permFiltration (n + 1)] {ω | ruleOut (n + 1) ω h} := by
    intro h _ n
    let sp_fac : (Fin (min (n + 1) 4) → Fin 4) → ℝ := fun pf ↦
      let aud_seq : ℕ → Unit → Finset (Fin 4) := fun i _ ↦ pfAudited (n + 1) pf i
      let rec_seq : ℕ → Unit → Fin 4 := fun i _ ↦ pfRec (n + 1) pf i
      let pi_seq : ℕ → Unit → Bool → ℝ := fun i _ ↦ entStratProb (aud_seq i ())
      let mu_seq : ℕ → Unit → Bool → ℝ := fun i _ ↦ predStratumMean witnessPop
        (fun _ s ↦ refCrossCoeff (1 / 10) (plugInProp witnessPop witnessVerified
          (aud_seq i ()) (laplacePred (aud_seq i ()))) s) (laplacePred (aud_seq i ()))
      let lam_seq : ℕ → Unit → ℝ := fun i _ ↦
        entLamL (aud_seq i ()) (pi_seq i ()) (mu_seq i ()) i
      supportingPlaneLowerBound witnessPop witnessVerified aud_seq rec_seq pi_seq mu_seq
        lam_seq (fun _ ↦ 1 / 2) h (n + 1) ()
    have hsp_eq : (fun ω ↦ supportingPlaneLowerBound witnessPop witnessVerified permAudited permRec
        pi muHat lamL (pCand (n + 1) ω) h (n + 1) ω) = fun ω ↦ sp_fac (permPrefix (n + 1) ω) :=
      (funext fun ω ↦ supportingPlaneLowerBound_congr_lt witnessPop witnessVerified
        (fun _ ↦ 1 / 2) h (n + 1) () ω
        (fun i hi ↦ (permAudited_eq_pfAudited hi ω).symm)
        (fun i hi ↦ (permRec_eq_pfRec hi ω).symm)
        (fun i hi ↦ by simp only [hpi_ent, permAudited_eq_pfAudited hi.le ω])
        (fun i hi ↦ by simp only [muHat, q, permAudited_eq_pfAudited hi.le ω])
        (fun i hi ↦ by simp only [lamL, muHat, hpi_ent, q, permAudited_eq_pfAudited hi.le ω])).symm
    have hsm : StronglyMeasurable[permFiltration (n + 1)] (fun ω ↦
        supportingPlaneLowerBound witnessPop witnessVerified permAudited permRec pi muHat lamL
          (pCand (n + 1) ω) h (n + 1) ω) :=
      hsp_eq ▸ stronglyMeasurable_permFiltration_of_factor (n + 1) sp_fac
    simp_rw [ruleOut, supportingPlaneRuleOut_def]
    exact @measurableSet_le _ _ _ _ _ (permFiltration (n + 1)) _ _ _ _ _
      (@measurable_const ℝ Perm4 _ (permFiltration (n + 1)) _) hsm.measurable
  have hcapU_grid : ∀ n, ∀ᵐ ω ∂P, SatisfiesUpperCap
      (upperEntropyRange witnessPop witnessVerified (permAudited n ω) (q n ω) (r n ω) (pi n ω))
      (L_g n ω) (lamU n ω) := fun n ↦ by
    filter_upwards [hcapU0 n] with ω hcap
    exact hcap.mono_hmin ((crossGridLower_zero _ _ _ _ _ ω) ▸
      crossGridLower_monotone EU ruleOut [0, 1 / 4, 1 / 2, 3 / 4] (Fintype.card Bool)
        (1 / 10) ω (Nat.zero_le n))
  have hcapL_grid : ∀ n, ∀ᵐ ω ∂P, SatisfiesLowerCap witnessPop (permAudited n ω) n (muHat n ω)
      (pi n ω) (lamL n ω) (U_g n ω) := fun n ↦ by
    filter_upwards [hcapL_log n] with ω hcap
    exact hcap.mono_hmax ((crossGridUpper_zero _ _ _ _ _ ω) ▸
      crossGridUpper_antitone EU ruleOut [0, 1 / 4, 1 / 2, 3 / 4] (Fintype.card Bool)
        (1 / 10) ω (Nat.zero_le n))
  have hcert_grid : ∀ᵐ ω ∂P, ∀ n : ℕ, ∀ h ∈ Set.Icc (L_g n ω) (U_g n ω),
      ruleOut (n + 1) ω h →
        ∀ p ∈ feasibleCompSet witnessPop witnessVerified (permAudited (n + 1) ω),
        Real.log (1 / (1 / 10 : ℝ)) ≤
          lowerLogProfile witnessPop witnessVerified permAudited permRec pi muHat lamL p h
            (n + 1) ω := by
    filter_upwards [hae_capL, hae_rem, hae_cand] with ω hcapω hremω hcandω n h hh_icc hrule p hp
    have hU_le : U_g n ω ≤ Real.log (Fintype.card Bool) :=
      (crossGridUpper_zero EU ruleOut [0, 1 / 4, 1 / 2, 3 / 4] (Fintype.card Bool) (1 / 10) ω) ▸
        crossGridUpper_antitone EU ruleOut [0, 1 / 4, 1 / 2, 3 / 4] (Fintype.card Bool) (1 / 10) ω
          (Nat.zero_le n)
    have hle := supportingPlaneLowerBound_le witnessPop witnessVerified permAudited permRec pi
      muHat lamL (fun _ ↦ Real.log (Fintype.card Bool)) (n + 1) ω
      (fun i _ ↦ hAudit.audited_card_le i ω) (fun i _ ↦ hcapω i)
      (fun _ _ ↦ hh_icc.2.trans hU_le) (fun i _ ↦ hremω i) (hcandω (n + 1)) hp
    dsimp only [ruleOut] at hrule; rw [supportingPlaneRuleOut_def] at hrule
    exact hrule.trans hle
  have hcov_grid := crossGrid_entropyCS_valid hAudit witnessVerified hq_m hq_bdd hr_m hr_bdd
    hr_simplex hmu_m hmu_bdd [0, 1 / 4, 1 / 2, 3 / 4] (by norm_num) (by norm_num)
    hlamU_m hlamL_m ruleOut hrule_m hcapU_grid hcapL_grid hcert_grid
  exact ⟨hP, hH0, hH1, hAudit, hstake_pos, hcov_two, hcov_grid⟩

end PasAndEntropyWitnesses

/-! ### Biodiversity multimetric, CIFAR-10N worst-k reduction, and unseen-species lower bound -/

section BiodiversityCifarSupportWitnesses

/-- Three-label, four-record witness population for biodiversity and CIFAR-10N tail scores. -/
def pop3 : LabeledPopulation (Fin 4) (Fin 3) (Fin 3) where
  nonemptyRecords := ⟨0⟩
  nonemptyLabels := ⟨0⟩
  submitted := ![0, 1, 2, 2]
  stratum := ![0, 1, 2, 2]
  stratumRow := id
  submitted_eq_stratumRow _ := rfl

/-- Ground-truth verification labels on `pop3` covering all three species. -/
def ver3 : Fin 4 → Fin 3 := ![0, 2, 1, 2]

/-- Two-group taxonomic structure and bounded distance metric over three species (`Fin 3`). -/
def biodiv3 : BiodiversityGroups (Fin 3) Bool where
  groupOf s := decide (s.1 = 2)
  taxDist i j := if i = j then 0 else if decide (i.1 = 2) = decide (j.1 = 2) then 1 else 2
  maxDist := 2
  taxDist_nonneg i j := by split_ifs <;> norm_num
  taxDist_symm i j := by by_cases hij : i = j <;> simp [hij, eq_comm]
  taxDist_le_max i j := by split_ifs <;> norm_num

/-- **Joint non-vacuity witness for biodiversity multimetric, CIFAR-10N tail reductions,
Bayesian credible intervals, and presence certification (`sec:biodiversity-setting`,
`app:cifar-tail-settings`, `sec:bayes`, `app:scores`)**: on a non-degenerate 3-label population
with 2 taxonomic groups and all 3 species present, `richnessPillar = 3`, `1 < hillShannon ≤ 3`,
`0 < taxonomicDiversityPillar`, `worstKPrecision` and `worstKTaxonomicRisk` (`k = 2`) match their
linear-score extrema, `bayesCredibleInterval_default` produces `[Q_{9/400}, Q_{391/400}]`, and
`one_verified_record_certifies_presence` certifies each observed label. -/
theorem biodiversityAndCifar_nonvacuous (draws : Fin 400 → ℝ) :
    let C : Fin 3 → Fin 3 → ℝ := fun r s ↦ (confusionMatrix pop3 ver3 r s : ℝ)
    let R : Finset (Fin 3) := Finset.univ
    let d : Fin 3 → Fin 3 → ℝ := biodiv3.taxDist
    richnessPillar biodiv3 C = 3 ∧
      1 < hillShannonDiversity (correctedProp C) ∧
      hillShannonDiversity (correctedProp C) ≤ 3 ∧
      0 < taxonomicDiversityPillar biodiv3 C ∧
      worstKPrecision R 2 (by norm_num) (by decide) C =
        (R.powersetCard 2).inf' (Finset.powersetCard_nonempty.mpr (by decide))
          (fun S ↦ linearScore pop3 (subsetPrecisionMatrix 4 (rowCount pop3) 2 S) ver3) ∧
      worstKTaxonomicRisk R 2 (by norm_num) (by decide) d C =
        (R.powersetCard 2).sup' (Finset.powersetCard_nonempty.mpr (by decide))
          (fun S ↦ linearScore pop3 (subsetTaxonomicMatrix 4 (rowCount pop3) 2 d S) ver3) ∧
      (bayesCredibleInterval (45 / 1000 : ℝ) draws).1 ≤
        (bayesCredibleInterval (45 / 1000 : ℝ) draws).2 ∧
      (∀ s : Fin 3, 1 ≤ auditedVerifiedCount ver3 Finset.univ s ∧ speciesPresent C s = 1) := by
  intro C R d
  have htot : matrixTotal C = 4 := by
    dsimp only [C]; rw [matrixTotal_def]
    exact_mod_cast (sum_confusionMatrix_all pop3 ver3).trans (by decide)
  have hpres_ex : ∀ s : Fin 3, ∃ i ∈ (Finset.univ : Finset (Fin 4)), ver3 i = s := fun s ↦ by
    fin_cases s <;> [exact ⟨0, Finset.mem_univ 0, rfl⟩;
      exact ⟨2, Finset.mem_univ 2, rfl⟩; exact ⟨1, Finset.mem_univ 1, rfl⟩]
  have hcert : ∀ s : Fin 3,
      1 ≤ auditedVerifiedCount ver3 Finset.univ s ∧ speciesPresent C s = 1 := fun s ↦ by
    have h := one_verified_record_certifies_presence pop3 ver3 Finset.univ (hpres_ex s)
    dsimp only [C]; exact ⟨h.1, h.2.2.1⟩
  have hrich : richnessPillar biodiv3 C = 3 := by
    rw [richnessPillar_eq_sum_present]; simp_rw [(hcert _).2]; norm_num
  have hp_mem : (∀ s, 0 ≤ correctedProp C s) ∧ ∑ s : Fin 3, correctedProp C s = 1 :=
    (Convexity.StdSimplex.mem_range_toFun_comp_weights_iff (R := ℝ) (X := Fin 3)).mp
      (pstar_mem_stdSimplex pop3 ver3)
  have hhill := hillShannonDiversity_bounds hp_mem.1 hp_mem.2
  have hp0 : correctedProp C 0 = 1 / 4 := by
    rw [correctedProp_def, colAbundance_def, htot]
    have hc_nat : ∑ r : Fin 3, confusionMatrix pop3 ver3 r 0 = 1 := by
      simp only [confusionMatrix_def]; decide
    have hc : ∑ r : Fin 3, C r 0 = 1 := by dsimp only [C]; exact_mod_cast hc_nat
    rw [hc]
  have hhill_gt : 1 < hillShannonDiversity (correctedProp C) := by
    rw [hillShannonDiversity_def, Real.one_lt_exp_iff, shannonVec_eq_neg_sum_mul_log,
      ← Finset.sum_neg_distrib]
    have hterm_nn : ∀ s : Fin 3, 0 ≤ -(correctedProp C s * Real.log (correctedProp C s)) :=
      fun s ↦ neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos (hp_mem.1 s) (Real.log_nonpos
        (hp_mem.1 s) (Finset.single_le_sum (fun t _ ↦ hp_mem.1 t)
          (Finset.mem_univ s) |>.trans_eq hp_mem.2)))
    have h0_pos : 0 < -(correctedProp C 0 * Real.log (correctedProp C 0)) := by
      rw [hp0]; have : Real.log (1 / 4 : ℝ) < 0 := Real.log_neg (by norm_num) (by norm_num)
      linarith
    exact lt_of_lt_of_le h0_pos (Finset.single_le_sum (fun s _ ↦ hterm_nn s) (Finset.mem_univ 0))
  have htax_pos : 0 < taxonomicDiversityPillar biodiv3 C := by
    rw [taxonomicDiversityPillar_def]
    have hcol_nn (t : Fin 3) : 0 ≤ colAbundance C t := by
      rw [colAbundance_def]
      exact Finset.sum_nonneg fun r _ ↦ by dsimp only [C]; exact Nat.cast_nonneg _
    have hwd_nn : ∀ (p : Fin 3 → ℝ), (∀ s, 0 ≤ p s) →
        0 ≤ withinGroupDissimilarity biodiv3.taxDist p := fun p hp ↦ by
      rw [withinGroupDissimilarity_def]
      refine div_nonneg (Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦
          mul_nonneg (mul_nonneg (biodiv3.taxDist_nonneg i j) (hp i)) (hp j))
        (Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ mul_nonneg (hp i) (hp j))
    have hwd_pos : 0 < withinGroupDissimilarity biodiv3.taxDist (speciesPresent C) := by
      rw [withinGroupDissimilarity_def]
      simp_rw [(hcert _).2, mul_one, Finset.sum_filter, Fin.sum_univ_three, biodiv3]
      norm_num
    refine add_pos_of_pos_of_nonneg hwd_pos
      (Finset.sum_nonneg fun k _ ↦ mul_nonneg (div_nonneg ?_ ?_) (hwd_nn _ fun s ↦ ?_))
    · rw [groupRichness_def]; exact Finset.sum_nonneg fun s _ ↦ by rw [(hcert s).2]; norm_num
    · rw [hrich]; norm_num
    · rw [withinGroupAbundance_apply]; split_ifs
      · exact div_nonneg (hcol_nn s) (Finset.sum_nonneg fun j _ ↦ hcol_nn j)
      · exact le_rfl
  have hRsub : R ⊆ submittedLabels pop3 := fun s _ ↦ by
    rw [mem_submittedLabels_iff]
    fin_cases s <;> first | exact ⟨0, rfl⟩ | exact ⟨1, rfl⟩ | exact ⟨2, rfl⟩
  have hprec := worstKPrecision_eq_inf_linearScore pop3 ver3 hRsub (k := 2) (by norm_num)
    (by decide)
  have htax := worstKTaxonomicRisk_eq_sup_linearScore pop3 ver3 hRsub (k := 2) (by norm_num)
    (by decide) d
  exact ⟨hrich, hhill_gt, by simpa using hhill.2, htax_pos, by simpa using hprec,
    by simpa using htax, (bayesCredibleInterval_default draws).2, hcert⟩

/-- Adaptive reviewed record subset on `Fin 2` for the `unseenSpecies_nonvacuous` witness. -/
def unseenReview (n : ℕ) (ω : Fin 4) : Finset (Fin 2) :=
  if n = 0 then ∅ else if ω = 0 then {0} else if ω = 1 then {1} else {0, 1}

private noncomputable def unseenNullPMF : PMF (Fin 4) :=
  PMF.ofFintype (fun ω ↦ if ω = 3 then 0 else ENNReal.ofReal (1 / 3 : ℝ)) (by
    rw [Fin.sum_univ_four]; simp only [Fin.isValue, Fin.reduceEq, ↓reduceIte, add_zero]
    rw [← ENNReal.ofReal_add (by norm_num) (by norm_num),
      ← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num)

/-- Uniform null probability measure over `{0, 1, 2}` in `Fin 4` for the unseen-species witness. -/
noncomputable def unseenNullMeasure : Measure (Fin 4) := unseenNullPMF.toMeasure

/-- **Sharp non-vacuity witness for `unseenSpecies_expected_reviews_ge_one_sub` (`app:scores`)**:
on `I = Fin 2` (`N = 2`), `Ω = Fin 4`, with uniform null `P₀` over `{0, 1, 2}`, adaptive review
counts `T = ![1, 1, 2, 2]`, and `α = 1 / 3`, all coupling hypotheses hold jointly and both sides
achieve `4 / 3 = (1 - α) N = 𝔼_{P₀}[T]`. -/
theorem unseenSpecies_nonvacuous :
    let P₀ : Measure (Fin 4) := unseenNullMeasure
    ∃ (P_alt : Fin 2 → Measure (Fin 4)) (_ : ∀ i, IsProbabilityMeasure (P_alt i))
      (T : Fin 4 → ℕ) (declaresAbsent : Fin 4 → Prop)
      (μ : Fin 2 → Measure (Fin 4 × Fin 4)) (_ : ∀ i, IsProbabilityMeasure (μ i)),
      IsProbabilityMeasure P₀ ∧
      (∀ ω, (unseenReview (T ω) ω).card ≤ T ω) ∧
      (∀ᵐ ω ∂P₀, declaresAbsent ω) ∧
      (∀ i, Measure.map Prod.fst (μ i) = P₀ ∧ Measure.map Prod.snd (μ i) = P_alt i) ∧
      (∀ i, ∀ᵐ p ∂(μ i), declaresAbsent p.1 ∧ i ∉ unseenReview (T p.1) p.1 →
        declaresAbsent p.2) ∧
      (∀ i, (P_alt i).real {ω | declaresAbsent ω} ≤ (1 / 3 : ℝ)) ∧
      (4 / 3 : ℝ) = (1 - (1 / 3 : ℝ)) * (Fintype.card (Fin 2) : ℝ) ∧
      ∫ ω, (T ω : ℝ) ∂P₀ = (4 / 3 : ℝ) ∧
      (1 - (1 / 3 : ℝ)) * (Fintype.card (Fin 2) : ℝ) ≤ ∫ ω, (T ω : ℝ) ∂P₀ := by
  intro P₀
  let T : Fin 4 → ℕ := ![1, 1, 2, 2]
  let declaresAbsent : Fin 4 → Prop := fun ω ↦ ω ≠ 3
  let altMap : Fin 2 → Fin 4 → Fin 4 := fun i ω ↦ if i ∈ unseenReview (T ω) ω then 3 else ω
  let P_alt : Fin 2 → Measure (Fin 4) := fun i ↦ P₀.map (altMap i)
  let μ : Fin 2 → Measure (Fin 4 × Fin 4) := fun i ↦ P₀.map (fun ω ↦ (ω, altMap i ω))
  have hP₀ : IsProbabilityMeasure P₀ := PMF.toMeasure.isProbabilityMeasure _
  have hPalt : ∀ i, IsProbabilityMeasure (P_alt i) :=
    fun i ↦ (Measure.isProbabilityMeasure_map_iff AEMeasurable.of_discrete).mpr hP₀
  have hμ : ∀ i, IsProbabilityMeasure (μ i) :=
    fun i ↦ (Measure.isProbabilityMeasure_map_iff AEMeasurable.of_discrete).mpr hP₀
  have hrev_card : ∀ ω, (unseenReview (T ω) ω).card ≤ T ω := fun ω ↦ by fin_cases ω <;> decide
  have hnull : ∀ᵐ ω ∂P₀, declaresAbsent ω := by
    have hset : {ω : Fin 4 | ¬ declaresAbsent ω} = {3} := by ext ω; simp [declaresAbsent]
    dsimp only [P₀, unseenNullMeasure]
    rw [ae_iff, hset, PMF.toMeasure_apply_singleton unseenNullPMF (3 : Fin 4)
      MeasurableSet.of_discrete]
    simp [unseenNullPMF]
  have hm_eq : ∀ i, Measure.map Prod.fst (μ i) = P₀ ∧ Measure.map Prod.snd (μ i) = P_alt i :=
    fun i ↦ ⟨by rw [Measure.map_map measurable_fst Measurable.of_discrete]; exact Measure.map_id,
      by rw [Measure.map_map measurable_snd Measurable.of_discrete]; rfl⟩
  have hagree : ∀ i, ∀ᵐ p ∂(μ i),
      declaresAbsent p.1 ∧ i ∉ unseenReview (T p.1) p.1 → declaresAbsent p.2 := fun i ↦ by
    rw [ae_map_iff AEMeasurable.of_discrete MeasurableSet.of_discrete]
    exact Eventually.of_forall fun ω ⟨hω, hnot⟩ ↦ by simpa [altMap, hnot] using hω
  have herr : ∀ i, (P_alt i).real {ω | declaresAbsent ω} ≤ (1 / 3 : ℝ) := fun i ↦ by
    dsimp only [P_alt, P₀, unseenNullMeasure]
    rw [measureReal_def, Measure.map_apply Measurable.of_discrete MeasurableSet.of_discrete,
      PMF.toMeasure_apply_fintype, Fin.sum_univ_four]
    fin_cases i <;> simp [altMap, declaresAbsent, unseenReview, T, unseenNullPMF]
  have hint : ∫ ω, (T ω : ℝ) ∂P₀ = (4 / 3 : ℝ) := by
    dsimp only [P₀, unseenNullMeasure]
    rw [PMF.integral_eq_sum, Fin.sum_univ_four]; simp [unseenNullPMF, T]; norm_num
  have hlb := unseenSpecies_expected_reviews_ge_one_sub P_alt T Integrable.of_finite unseenReview
    hrev_card (fun _ ↦ MeasurableSet.of_discrete) declaresAbsent MeasurableSet.of_discrete
    hnull μ (fun i ↦ (hm_eq i).1) (fun i ↦ (hm_eq i).2) hagree herr
  exact ⟨P_alt, hPalt, T, declaresAbsent, μ, hμ, hP₀, hrev_card, hnull, hm_eq, hagree, herr,
    by simp; norm_num, hint, hlb⟩

end BiodiversityCifarSupportWitnesses

end Papers.arxiv_2610_33262
