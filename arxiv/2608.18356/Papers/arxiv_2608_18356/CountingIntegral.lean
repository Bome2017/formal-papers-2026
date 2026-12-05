module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Ataleshvara Bhargava, "Mean Value Estimates for a Real-Exponent Analogue of Waring's Problem",
arXiv:2608.18356 (staged 2026-08-18), https://arxiv.org/abs/2608.18356. Original paper
copyright (c) 2026 Ataleshvara Bhargava, licensed under Creative Commons Attribution 4.0
International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original author
is implied. See README.md. -/

public import Papers.arxiv_2608_18356.Defs

import PaperLib.Analysis.Fourier.SincKernel
import Mathlib.MeasureTheory.Integral.Pi

/-!
# Counting-to-Integral Bounds for Mixed Real-Exponent Exponential Sums

This module establishes the Fourier-analytic counting-to-integral and integral-to-counting
comparisons linking `Papers.«arxiv-2608.18356».mixedMomentCount`,
`Papers.«arxiv-2608.18356».mixedMomentIntervalCount`,
and `Papers.«arxiv-2608.18356».mixedMomentDiagCount` to mean values of
`Papers.«arxiv-2608.18356».mixedExpPolySet`,
`Papers.«arxiv-2608.18356».mixedExpPoly`, `Papers.«arxiv-2608.18356».realExpSumOn`, and
`Papers.«arxiv-2608.18356».realExpSum` over
$[-\Delta, \Delta] \times [0, 1]^n$ with $\Delta = (2\delta)^{-1}$ and explicit universal constants
$\pi^2 / 2$ and $4 / \pi^2$.

## Main declarations

- **General mixed-moment bounds**: `Papers.«arxiv-2608.18356».mixedMomentCount_le_integral`,
  `Papers.«arxiv-2608.18356».mixedMomentCount_le_integral_norm_mul`,
  `Papers.«arxiv-2608.18356».mixedMomentIntervalCount_le_integral`,
  `Papers.«arxiv-2608.18356».integral_le_mixedMomentIntervalCount_zero`,
  `Papers.«arxiv-2608.18356».mixedMomentIntervalCount_eq_integral_pair`.
- **Degree-zero (`n = 0`) specializations**:
  `Papers.«arxiv-2608.18356».mixedMomentCount_zero_deg_le_integral`,
  `Papers.«arxiv-2608.18356».mixedMomentIntervalCount_zero_deg_le_integral`,
  `Papers.«arxiv-2608.18356».integral_le_mixedMomentIntervalCount_zero_deg`.
- **Diagonal (`h = r`) and half-width (`δ = 1 / 2`, `δ = (2 * κ)⁻¹`) specializations**:
  `Papers.«arxiv-2608.18356».mixedMomentDiagCount_le_integral`,
  `Papers.«arxiv-2608.18356».integral_le_mixedMomentDiagCount_zero`,
  `Papers.«arxiv-2608.18356».mixedMomentDiagCount_zero_deg_le_integral`,
  `Papers.«arxiv-2608.18356».integral_le_mixedMomentDiagCount_zero_deg`,
  `Papers.«arxiv-2608.18356».integral_Icc_realExpSumOn_le_mixedMomentDiagCount`,
  `Papers.«arxiv-2608.18356».integral_Icc_realExpSum_le_mixedMomentDiagCount`,
  `Papers.«arxiv-2608.18356».mixedMomentCount_half_le_integral`,
  `Papers.«arxiv-2608.18356».mixedMomentIntervalCount_half_le_integral`,
  `Papers.«arxiv-2608.18356».integral_Icc_one_le_mixedMomentIntervalCount_half`,
  `Papers.«arxiv-2608.18356».mixedMomentDiagCount_half_le_integral`,
  `Papers.«arxiv-2608.18356».integral_Icc_one_le_mixedMomentDiagCount_half`,
  `Papers.«arxiv-2608.18356».mixedMomentDiagCount_half_zero_deg_le_integral`,
  `Papers.«arxiv-2608.18356».integral_Icc_one_le_mixedMomentDiagCount_half_zero_deg`.
- **Concrete witnesses (`r = 1`, `h = 1`)**:
  `Papers.«arxiv-2608.18356».mixedMomentDiagCount_one_singleton`,
  `Papers.«arxiv-2608.18356».integral_Icc_realExpSumOn_singleton_eq_one`,
  `Papers.«arxiv-2608.18356».mixedMomentIntervalCount_one_one_witness`.

## Source correspondence

Corresponds to `MeanValEstimates.tex` (`arXiv:2608.18356`):
- `\label{lem:poulcount}` (lines 231--279): all five items
  (`Papers.«arxiv-2608.18356».mixedMomentCount_le_integral`,
  `Papers.«arxiv-2608.18356».mixedMomentIntervalCount_le_integral`,
  `Papers.«arxiv-2608.18356».integral_le_mixedMomentIntervalCount_zero`,
  `Papers.«arxiv-2608.18356».mixedMomentIntervalCount_eq_integral_pair`, and the `n = 0` / `h = r`
  / `δ = 1 / 2`
  specializations).

## Formalization notes

None.
-/

@[expose] public section

open MeasureTheory
open scoped BigOperators

namespace Papers.arxiv_2608_18356

open CircleMethod

/-! ### 1. Tuple splitting and exponential-polynomial expansion -/

private def joinTuple {r h : ℕ} (u : Fin h → ℤ) (v : Fin (r - h) → ℤ) : Fin r → ℤ :=
  fun i ↦ if hi : i.val < h then u ⟨i.val, hi⟩ else v ⟨i.val - h, by omega⟩

private def splitHead {r h : ℕ} (h_le : h ≤ r) (x : Fin r → ℤ) : Fin h → ℤ :=
  fun i ↦ x ⟨i.val, lt_of_lt_of_le i.isLt h_le⟩

private def splitTail {r h : ℕ} (x : Fin r → ℤ) : Fin (r - h) → ℤ :=
  fun k ↦ x ⟨h + k.val, by omega⟩

private lemma splitHead_joinTuple {r h : ℕ} (h_le : h ≤ r) (u : Fin h → ℤ) (v : Fin (r - h) → ℤ) :
    splitHead h_le (joinTuple u v) = u := by
  ext i; simp [splitHead, joinTuple, i.isLt]

private lemma splitTail_joinTuple {r h : ℕ} (u : Fin h → ℤ) (v : Fin (r - h) → ℤ) :
    splitTail (joinTuple u v) = v := by
  ext k
  have hnot : ¬ (h + k.val < h) := by omega
  simp [splitTail, joinTuple, hnot]

private lemma joinTuple_splitHead_splitTail {r h : ℕ} (h_le : h ≤ r) (x : Fin r → ℤ) :
    joinTuple (splitHead h_le x) (splitTail x) = x := by
  ext i
  by_cases hi : i.val < h
  · simp [joinTuple, splitHead, hi]
  · simp only [joinTuple, splitTail, hi, ↓reduceDIte]
    have hidx : (⟨h + (i.val - h), by omega⟩ : Fin r) = i := by ext; dsimp; omega
    rw [hidx]

private lemma sum_joinTuple {M : Type*} [AddCommMonoid M] {r h : ℕ} (h_le : h ≤ r)
    (f : ℤ → M) (u : Fin h → ℤ) (v : Fin (r - h) → ℤ) :
    ∑ i : Fin r, f (joinTuple u v i) =
      (∑ i : Fin h, f (u i)) + ∑ k : Fin (r - h), f (v k) := by
  rw [← Equiv.sum_comp (finCongr (Nat.add_sub_of_le h_le)) (fun i : Fin r ↦ f (joinTuple u v i)),
    Fin.sum_univ_add]
  congr 1
  · exact Finset.sum_congr rfl fun i _ ↦ by simp [finCongr, joinTuple, i.isLt]
  · refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hnot : ¬ (h + k.val < h) := by omega
    simp [finCongr, joinTuple, hnot]

private lemma prod_stdExp_eq_stdExp_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    ∏ i ∈ s, stdExp (f i) = stdExp (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hx ih => rw [Finset.prod_insert hx, Finset.sum_insert hx, ih, stdExp_add]

private noncomputable def ambientPairFinset (r h : ℕ)
    (S : Finset ((Fin h → ℤ) × (Fin h → ℤ))) (I₂ : Finset ℤ) :
    Finset (((Fin h → ℤ) × (Fin h → ℤ)) × ((Fin (r - h) → ℤ) × (Fin (r - h) → ℤ))) :=
  let B₂ := Fintype.piFinset fun _ : Fin (r - h) ↦ I₂
  S ×ˢ (B₂ ×ˢ B₂)

private noncomputable def sigmaTheta (θ : ℝ) {h d : ℕ}
    (q : ((Fin h → ℤ) × (Fin h → ℤ)) × ((Fin d → ℤ) × (Fin d → ℤ))) : ℝ :=
  (∑ i : Fin h, ((q.1.1 i : ℝ) ^ θ - (q.1.2 i : ℝ) ^ θ)) +
    ∑ k : Fin d, ((q.2.1 k : ℝ) ^ θ - (q.2.2 k : ℝ) ^ θ)

private def sigmaPoly {h d : ℕ}
    (q : ((Fin h → ℤ) × (Fin h → ℤ)) × ((Fin d → ℤ) × (Fin d → ℤ))) (j : ℕ) : ℤ :=
  (∑ i : Fin h, (q.1.1 i ^ j - q.1.2 i ^ j)) +
    ∑ k : Fin d, (q.2.1 k ^ j - q.2.2 k ^ j)

private lemma sigmaTheta_joinPair (θ : ℝ) {r h : ℕ} (h_le : h ≤ r)
    (q : ((Fin h → ℤ) × (Fin h → ℤ)) × ((Fin (r - h) → ℤ) × (Fin (r - h) → ℤ))) :
    ∑ i : Fin r, ((joinTuple q.1.1 q.2.1 i : ℝ) ^ θ - (joinTuple q.1.2 q.2.2 i : ℝ) ^ θ) =
      sigmaTheta θ q := by
  rw [Finset.sum_sub_distrib, sum_joinTuple h_le (fun x ↦ (x : ℝ) ^ θ),
    sum_joinTuple h_le (fun x ↦ (x : ℝ) ^ θ), sigmaTheta, Finset.sum_sub_distrib,
    Finset.sum_sub_distrib]
  ring

private lemma sigmaPoly_joinPair {r h : ℕ} (h_le : h ≤ r)
    (q : ((Fin h → ℤ) × (Fin h → ℤ)) × ((Fin (r - h) → ℤ) × (Fin (r - h) → ℤ))) (j : ℕ) :
    ∑ i : Fin r, (joinTuple q.1.1 q.2.1 i ^ j - joinTuple q.1.2 q.2.2 i ^ j) =
      sigmaPoly q j := by
  rw [Finset.sum_sub_distrib, sum_joinTuple h_le (fun x ↦ x ^ j),
    sum_joinTuple h_le (fun x ↦ x ^ j), sigmaPoly, Finset.sum_sub_distrib,
    Finset.sum_sub_distrib]
  ring

private lemma polySystem_iff_forall_fin (n : ℕ) (f : ℕ → ℤ) (m : ℤ) :
    (1 ≤ n → f n = m ∧ ∀ j ∈ Finset.Ico 1 n, f j = 0) ↔
      ∀ j : Fin n, f (j.val + 1) = if j.val + 1 = n then m else 0 := by
  constructor
  · intro h j
    have hn : 1 ≤ n := Nat.succ_le_of_lt (Nat.zero_lt_of_lt j.isLt)
    rcases h hn with ⟨hfn, hfo⟩
    split_ifs with hj
    · simpa [hj] using hfn
    · exact hfo (j.val + 1) (Finset.mem_Ico.mpr ⟨Nat.succ_pos _, by omega⟩)
  · intro h hn
    refine ⟨?_, fun j hj ↦ ?_⟩
    · have hj := h ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩
      simpa [Nat.sub_add_cancel hn] using hj
    · rw [Finset.mem_Ico] at hj
      have hj' := h ⟨j - 1, by omega⟩
      have hjne : j - 1 + 1 ≠ n := by omega
      simp only [hjne, ↓reduceIte] at hj'
      simpa [Nat.sub_add_cancel hj.1] using hj'

private lemma mixedMomentCount_eq_card_filter (θ : ℝ) {r h n : ℕ} (h_le : h ≤ r)
    (S : Finset ((Fin h → ℤ) × (Fin h → ℤ))) (I₂ : Finset ℤ) (δ : ℝ) (m : ℤ) :
    mixedMomentCount θ r h n S I₂ δ m =
      @Finset.card _ (@Finset.filter _ (fun q ↦ |sigmaTheta θ q| < δ ∧
        ∀ j : Fin n, sigmaPoly q (j.val + 1) = if j.val + 1 = n then m else 0)
        (Classical.decPred _) (ambientPairFinset r h S I₂)) := by
  classical
  rw [mixedMomentCount_def]
  refine (Finset.card_bij
    (fun q _ ↦ (joinTuple q.1.1 q.2.1, joinTuple q.1.2 q.2.2)) ?_ ?_ ?_).symm
  · intro q hq
    simp only [Finset.mem_filter, ambientPairFinset, Finset.mem_product,
      Fintype.mem_piFinset] at hq
    rcases hq with ⟨⟨hqS, hqu, hqv⟩, hδ, hpoly⟩
    rw [mem_mixedMomentSolFinset_of_le h_le]
    refine ⟨?_, fun i hi ↦ ?_, ?_, ?_⟩
    · have h1 : (fun i : Fin h ↦ joinTuple q.1.1 q.2.1 ⟨i.val, lt_of_lt_of_le i.isLt h_le⟩) =
          q.1.1 := splitHead_joinTuple h_le q.1.1 q.2.1
      have h2 : (fun i : Fin h ↦ joinTuple q.1.2 q.2.2 ⟨i.val, lt_of_lt_of_le i.isLt h_le⟩) =
          q.1.2 := splitHead_joinTuple h_le q.1.2 q.2.2
      change (_, _) ∈ S; rw [h1, h2]; exact hqS
    · have hnot : ¬ (i.val < h) := not_lt.mpr hi
      simp only [joinTuple, hnot, ↓reduceDIte]; exact ⟨hqu _, hqv _⟩
    · dsimp only
      rwa [sigmaTheta_joinPair θ h_le]
    · rw [polySystem_iff_forall_fin n
        (fun k ↦ ∑ i : Fin r, (joinTuple q.1.1 q.2.1 i ^ k - joinTuple q.1.2 q.2.2 i ^ k)) m]
      intro j; simpa [sigmaPoly_joinPair h_le] using hpoly j
  · intro q₁ _ q₂ _ hq
    have hs1 := congr_arg (splitHead h_le) (congr_arg Prod.fst hq)
    have hs2 := congr_arg (splitHead h_le) (congr_arg Prod.snd hq)
    have ht1 := congr_arg (@splitTail r h) (congr_arg Prod.fst hq)
    have ht2 := congr_arg (@splitTail r h) (congr_arg Prod.snd hq)
    rw [splitHead_joinTuple h_le, splitHead_joinTuple h_le] at hs1 hs2
    rw [splitTail_joinTuple, splitTail_joinTuple] at ht1 ht2
    exact Prod.ext (Prod.ext hs1 hs2) (Prod.ext ht1 ht2)
  · intro p hp
    rw [mem_mixedMomentSolFinset_of_le h_le] at hp
    rcases hp with ⟨hpS, hpI₂, hδ, hpoly⟩
    refine ⟨((splitHead h_le p.1, splitHead h_le p.2),
        ((@splitTail r h p.1), (@splitTail r h p.2))), ?_, ?_⟩
    · simp only [Finset.mem_filter, ambientPairFinset, Finset.mem_product, Fintype.mem_piFinset]
      refine ⟨⟨hpS, fun k ↦ (hpI₂ ⟨h + k.val, by omega⟩ (by simp)).1,
        fun k ↦ (hpI₂ ⟨h + k.val, by omega⟩ (by simp)).2⟩, ?_, ?_⟩
      · rwa [← sigmaTheta_joinPair θ h_le, joinTuple_splitHead_splitTail h_le,
          joinTuple_splitHead_splitTail h_le]
      · rw [polySystem_iff_forall_fin n
          (fun k ↦ ∑ i : Fin r, (p.1 i ^ k - p.2 i ^ k)) m] at hpoly
        intro j
        rw [← sigmaPoly_joinPair h_le, joinTuple_splitHead_splitTail h_le,
          joinTuple_splitHead_splitTail h_le]
        exact hpoly j
    · exact Prod.ext (joinTuple_splitHead_splitTail h_le p.1)
        (joinTuple_splitHead_splitTail h_le p.2)

private lemma mixedExpPolySet_mul_tail_mul_stdExp (θ : ℝ) (r h n : ℕ)
    (S : Finset ((Fin h → ℤ) × (Fin h → ℤ))) (I₂ : Finset ℤ) (target : Fin n → ℤ)
    (α : ℝ) (β : Fin n → ℝ) :
    mixedExpPolySet θ h n S α β *
        (mixedExpPoly θ n I₂ α β ^ (r - h) * star (mixedExpPoly θ n I₂ α β) ^ (r - h)) *
        stdExp (- ∑ j : Fin n, β j * (target j : ℝ)) =
      ∑ q ∈ ambientPairFinset r h S I₂,
        stdExp (α * sigmaTheta θ q) *
          ∏ j : Fin n, stdExp (β j * ((sigmaPoly q (j.val + 1) - target j : ℤ) : ℝ)) := by
  rw [← mixedExpPolySet_product θ (r - h) n I₂ α β, mixedExpPolySet_def, mixedExpPolySet_def,
    Finset.sum_mul_sum, ← Finset.sum_product', Finset.sum_mul]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  rw [← stdExp_add, ← stdExp_add, prod_stdExp_eq_stdExp_sum, ← stdExp_add]
  congr 1
  simp only [sigmaTheta, sigmaPoly, Int.cast_sub, Int.cast_add, Int.cast_sum, Int.cast_pow,
    mul_sub, mul_add, Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  ring

/-! ### 2. Unit-cube orthogonality and Fejér-sinc / tent-kernel identities -/

private lemma integral_Icc_zero_one_stdExp_mul_int (m : ℤ) :
    ∫ β in Set.Icc (0 : ℝ) 1, stdExp (β * m) = if m = 0 then (1 : ℂ) else 0 := by
  rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
  by_cases hm : m = 0
  · subst hm; simp
  · simp only [hm, ↓reduceIte]
    set c : ℂ := 2 * Real.pi * Complex.I * (m : ℂ)
    have hc : c ≠ 0 := by simp [c, Real.pi_ne_zero, Complex.I_ne_zero, hm]
    set F : ℝ → ℂ := fun β ↦ stdExp (β * m) / c
    have hF_cont : ContinuousOn F (Set.Icc 0 1) := by dsimp [F]; fun_prop
    have hF_deriv : ∀ β ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt F (stdExp (β * m)) β := fun β _ ↦ by
      have hlin : HasDerivAt (fun t : ℝ ↦ t * (m : ℝ)) (1 * (m : ℝ)) β :=
        (hasDerivAt_id β).mul_const (m : ℝ)
      have hdiv := ((hasDerivAt_stdExp (β * m)).scomp β hlin).div_const c
      have hd_eq : ((1 * (m : ℝ)) • (2 * Real.pi * Complex.I * stdExp (β * m))) / c =
          stdExp (β * m) := by
        rw [Complex.real_smul]; dsimp [c]; push_cast; field_simp [hc]
      simpa only [Function.comp_def, hd_eq] using hdiv
    have hint : IntervalIntegrable (fun β : ℝ ↦ stdExp (β * m)) volume 0 1 :=
      (by fun_prop : Continuous fun β : ℝ ↦ stdExp (β * m)).intervalIntegrable 0 1
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one hF_cont hF_deriv hint]
    dsimp [F]; simp [one_mul, zero_mul]

private lemma integral_pi_Icc_prod_stdExp (n : ℕ) (d : Fin n → ℤ) :
    ∫ β in Set.pi Set.univ (fun _ : Fin n ↦ Set.Icc (0 : ℝ) 1),
      ∏ j : Fin n, stdExp (β j * (d j : ℝ)) =
      if ∀ j : Fin n, d j = 0 then (1 : ℂ) else 0 := by
  have hpi :
      (volume : Measure (Fin n → ℝ)).restrict
          (Set.pi Set.univ (fun _ : Fin n ↦ Set.Icc (0 : ℝ) 1)) =
        Measure.pi (fun _ : Fin n ↦ (volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) 1)) := by
    rw [volume_pi]
    exact Measure.restrict_pi_pi
      (μ := fun _ : Fin n ↦ (volume : Measure ℝ)) (fun _ : Fin n ↦ Set.Icc (0 : ℝ) 1)
  rw [hpi, integral_fintype_prod_eq_prod (f := fun j (t : ℝ) ↦ stdExp (t * (d j : ℝ)))]
  simp_rw [integral_Icc_zero_one_stdExp_mul_int]
  by_cases h : ∀ j : Fin n, d j = 0
  · simp [h]
  · simp only [h, ↓reduceIte]
    push Not at h
    rcases h with ⟨j, hj⟩
    exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hj])

private lemma integral_pi_Icc_mixedExp_eq_sum (θ : ℝ) (r h n : ℕ)
    (S : Finset ((Fin h → ℤ) × (Fin h → ℤ))) (I₂ : Finset ℤ) (target : Fin n → ℤ) (α : ℝ) :
    ∫ β in Set.pi Set.univ (fun _ : Fin n ↦ Set.Icc (0 : ℝ) 1),
        mixedExpPolySet θ h n S α β *
          (mixedExpPoly θ n I₂ α β ^ (r - h) * star (mixedExpPoly θ n I₂ α β) ^ (r - h)) *
          stdExp (- ∑ j : Fin n, β j * (target j : ℝ)) =
      ∑ q ∈ ambientPairFinset r h S I₂, stdExp (α * sigmaTheta θ q) *
        (if ∀ j : Fin n, sigmaPoly q (j.val + 1) = target j then (1 : ℂ) else 0) := by
  have hG_eq : (fun β : Fin n → ℝ ↦
      mixedExpPolySet θ h n S α β *
        (mixedExpPoly θ n I₂ α β ^ (r - h) * star (mixedExpPoly θ n I₂ α β) ^ (r - h)) *
        stdExp (- ∑ j : Fin n, β j * (target j : ℝ))) = fun β ↦
      ∑ q ∈ ambientPairFinset r h S I₂, stdExp (α * sigmaTheta θ q) *
        ∏ j : Fin n, stdExp (β j * ((sigmaPoly q (j.val + 1) - target j : ℤ) : ℝ)) :=
    funext fun β ↦ mixedExpPolySet_mul_tail_mul_stdExp θ r h n S I₂ target α β
  rw [hG_eq, integral_finsetSum]
  · refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [integral_const_mul, integral_pi_Icc_prod_stdExp]
    have hiff : (∀ j : Fin n, sigmaPoly q (j.val + 1) - target j = 0) ↔
        ∀ j : Fin n, sigmaPoly q (j.val + 1) = target j := by simp [sub_eq_zero]
    split_ifs with h1 h2 h2
    · rfl
    · exact absurd (hiff.mp h1) h2
    · exact absurd (hiff.mpr h2) h1
    · rfl
  · intro q _
    have hcont : Continuous fun β : Fin n → ℝ ↦ stdExp (α * sigmaTheta θ q) *
        ∏ j : Fin n, stdExp (β j * ((sigmaPoly q (j.val + 1) - target j : ℤ) : ℝ)) := by
      fun_prop
    exact hcont.continuousOn.integrableOn_compact (isCompact_univ_pi fun _ ↦ isCompact_Icc)

private lemma sincSqKernel_div_eq_integral_Icc {δ : ℝ} (hδ : 0 < δ) (x : ℝ) :
    (Fourier.sincSqKernel (x / (2 * δ)) : ℂ) =
      (2 * δ : ℂ) * ∫ α in Set.Icc (-((2 * δ)⁻¹)) ((2 * δ)⁻¹),
        (Fourier.tentFun (2 * δ * α) : ℂ) * stdExp (α * x) := by
  let g : ℝ → ℂ := fun u ↦ stdExp (-u * (x / (2 * δ))) * (Fourier.tentFun u : ℂ)
  have hcomp := Measure.integral_comp_mul_left g (-2 * δ)
  have hsub : (fun α : ℝ ↦ g ((-2 * δ) * α)) =
      fun α : ℝ ↦ (Fourier.tentFun (2 * δ * α) : ℂ) * stdExp (α * x) := by
    ext α; dsimp only [g]
    have harg : -((-2 * δ) * α) * (x / (2 * δ)) = α * x := by field_simp [hδ.ne']
    have htent : Fourier.tentFun ((-2 * δ) * α) = Fourier.tentFun (2 * δ * α) := by
      rw [show (-2 * δ) * α = -(2 * δ * α) by ring, Fourier.tentFun_neg]
    rw [harg, htent, mul_comm]
  have habs : |(-2 * δ)⁻¹| = (2 * δ)⁻¹ := by
    rw [abs_inv, show -2 * δ = -(2 * δ) by ring, abs_neg, abs_of_pos (by positivity)]
  rw [hsub, habs, Fourier.integral_stdExp_neg_mul_tentFun (x / (2 * δ)), Complex.real_smul] at hcomp
  have hfull : (Fourier.sincSqKernel (x / (2 * δ)) : ℂ) =
      (2 * δ : ℂ) * ∫ α : ℝ, (Fourier.tentFun (2 * δ * α) : ℂ) * stdExp (α * x) := by
    calc (Fourier.sincSqKernel (x / (2 * δ)) : ℂ)
        = (((2 * δ) * (2 * δ)⁻¹ : ℝ) : ℂ) * (Fourier.sincSqKernel (x / (2 * δ)) : ℂ) := by
          rw [mul_inv_cancel₀ (by positivity), Complex.ofReal_one, one_mul]
      _ = (2 * δ : ℂ) * ((((2 * δ)⁻¹ : ℝ) : ℂ) * (Fourier.sincSqKernel (x / (2 * δ)) : ℂ)) := by
          rw [Complex.ofReal_mul, Complex.ofReal_mul, Complex.ofReal_ofNat, mul_assoc]
      _ = (2 * δ : ℂ) * ∫ α : ℝ, (Fourier.tentFun (2 * δ * α) : ℂ) * stdExp (α * x) := by
          rw [← hcomp]
  rw [hfull]; congr 1
  have hind : (Set.Icc (-((2 * δ)⁻¹)) ((2 * δ)⁻¹)).indicator
      (fun α : ℝ ↦ (Fourier.tentFun (2 * δ * α) : ℂ) * stdExp (α * x)) =
      fun α : ℝ ↦ (Fourier.tentFun (2 * δ * α) : ℂ) * stdExp (α * x) := by
    ext α
    by_cases hα : α ∈ Set.Icc (-((2 * δ)⁻¹)) ((2 * δ)⁻¹)
    · rw [Set.indicator_of_mem hα]
    · rw [Set.indicator_of_notMem hα]
      have h1 : 1 ≤ |2 * δ * α| := by
        rw [Set.mem_Icc, not_and_or, not_le, not_le] at hα
        rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * δ)]
        have hlt : (2 * δ)⁻¹ < |α| := by
          rcases hα with hα | hα
          · exact lt_of_lt_of_le (by linarith) (neg_le_abs α)
          · exact lt_of_lt_of_le hα (le_abs_self α)
        calc (1 : ℝ) = (2 * δ) * (2 * δ)⁻¹ := (mul_inv_cancel₀ (by positivity)).symm
          _ ≤ (2 * δ) * |α| := mul_le_mul_of_nonneg_left hlt.le (by positivity)
      rw [Fourier.tentFun_eq_zero_of_one_le_abs h1, Complex.ofReal_zero, zero_mul]
  rw [← integral_indicator measurableSet_Icc, hind]

private lemma continuous_integral_beta_product (n : ℕ) (F : ℝ → (Fin n → ℝ) → ℝ)
    (hF_cont : Continuous (fun p : ℝ × (Fin n → ℝ) ↦ F p.1 p.2))
    (C : ℝ) (hF_bd : ∀ α β, ‖F α β‖ ≤ C) :
    Continuous (fun α : ℝ ↦
      ∫ β in Set.pi Set.univ (fun _ : Fin n ↦ Set.Icc (0 : ℝ) 1), F α β) := by
  let Iβ : Set (Fin n → ℝ) := Set.pi Set.univ (fun _ : Fin n ↦ Set.Icc (0 : ℝ) 1)
  have hIβ_fin : (volume Iβ) < ⊤ := (isCompact_univ_pi fun _ ↦ isCompact_Icc).measure_lt_top
  have : IsFiniteMeasure (volume.restrict Iβ) := ⟨by simpa using hIβ_fin⟩
  exact continuous_of_dominated (bound := fun _ ↦ C)
    (fun α ↦ (hF_cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
    (fun α ↦ .of_forall fun β ↦ hF_bd α β) (integrable_const C)
    (.of_forall fun β ↦ hF_cont.comp (continuous_id.prodMk continuous_const))

private lemma norm_pow_mul_star_pow_eq (z : ℂ) (k : ℕ) :
    ((‖z‖ ^ (2 * k) : ℝ) : ℂ) = z ^ k * star z ^ k := by
  rw [← mul_pow, Complex.star_def, Complex.mul_conj', ← pow_mul, ← Complex.ofReal_pow, two_mul]

private lemma integrable_sincSqKernel_mul_beta_integral {δ C : ℝ} (hδ : 0 < δ)
    {g : ℝ → ℝ} (hg_cont : Continuous g) (hg_bd : ∀ α, ‖g α‖ ≤ C) :
    Integrable (fun α : ℝ ↦ Fourier.sincSqKernel (δ * α) * g α) := by
  refine ((Fourier.integrable_sincSqKernel_mul hδ.ne').const_mul C).mono' ?_ (.of_forall fun α ↦ ?_)
  · exact ((Fourier.continuous_sincSqKernel.comp (continuous_const.mul continuous_id)).mul
      hg_cont).aestronglyMeasurable
  · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Fourier.sincSqKernel_nonneg _), mul_comm C]
    exact mul_le_mul_of_nonneg_left (by simpa [Real.norm_eq_abs] using hg_bd α)
      (Fourier.sincSqKernel_nonneg _)

private lemma integrableOn_tentFun_mul_stdExp (δ θ_val : ℝ) (c : ℂ) :
    IntegrableOn (fun α : ℝ ↦ (Fourier.tentFun (2 * δ * α) : ℂ) * stdExp (α * θ_val) * c)
      (Set.Icc (-((2 * δ)⁻¹)) ((2 * δ)⁻¹)) :=
  (Continuous.continuousOn <| ((Complex.continuous_ofReal.comp
    (Fourier.continuous_tentFun.comp (continuous_const.mul continuous_id))).mul
    (continuous_stdExp.comp (continuous_id.mul continuous_const))).mul
    continuous_const).integrableOn_compact isCompact_Icc

/-! ### 3. General mixed-moment counting-to-integral bounds -/

/-- General counting-to-integral upper bound: for any `h ≤ r`, `δ > 0`, finite
`S ⊆ ℤ^h × ℤ^h`, `I₂ ⊆ ℤ`, and `m : ℤ`, the mixed-moment count `mixedMomentCount θ r h n S I₂ δ m`
is bounded above by `(π^2 / 2) * δ` times the integral over `[-Δ, Δ] × [0, 1]^n` (`Δ = (2 * δ)⁻¹`)
of `‖mixedExpPolySet θ h n S α β‖ * ‖mixedExpPoly θ n I₂ α β‖ ^ (2 * (r - h))`. -/
theorem mixedMomentCount_le_integral (θ : ℝ) {r h n : ℕ} (h_le : h ≤ r)
    (S : Finset ((Fin h → ℤ) × (Fin h → ℤ))) (I₂ : Finset ℤ) {δ : ℝ} (hδ : 0 < δ) (m : ℤ) :
    (mixedMomentCount θ r h n S I₂ δ m : ℝ) ≤
      (Real.pi ^ 2 / 2) * δ *
        ∫ α in Set.Icc (-((2 * δ)⁻¹)) ((2 * δ)⁻¹),
          ∫ β in Set.pi Set.univ (fun _ : Fin n ↦ Set.Icc (0 : ℝ) 1),
            ‖mixedExpPolySet θ h n S α β‖ * ‖mixedExpPoly θ n I₂ α β‖ ^ (2 * (r - h)) := by
  classical
  let Ω := ambientPairFinset r h S I₂
  let target : Fin n → ℤ := fun j ↦ if j.val + 1 = n then m else 0
  let polyInd : ((Fin h → ℤ) × (Fin h → ℤ)) × ((Fin (r - h) → ℤ) × (Fin (r - h) → ℤ)) → ℝ :=
    fun q ↦ if ∀ j : Fin n, sigmaPoly q (j.val + 1) = target j then 1 else 0
  let Δ : ℝ := (2 * δ)⁻¹
  let Iα : Set ℝ := Set.Icc (-Δ) Δ
  let Iβ : Set (Fin n → ℝ) := Set.pi Set.univ (fun _ : Fin n ↦ Set.Icc (0 : ℝ) 1)
  have hcount_le_sum : (mixedMomentCount θ r h n S I₂ δ m : ℝ) ≤
      (Real.pi ^ 2 / 4) *
        ∑ q ∈ Ω, Fourier.sincSqKernel (sigmaTheta θ q / (2 * δ)) * polyInd q := by
    rw [mixedMomentCount_eq_card_filter θ h_le, Finset.card_filter, Nat.cast_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun q _ ↦ ?_
    dsimp only [polyInd, target]
    split_ifs with hcond hpoly hpoly
    · simp only [Nat.cast_one, mul_one]
      have hξ : |sigmaTheta θ q / (2 * δ)| ≤ 1 / 2 := by
        rw [abs_div, abs_of_pos (by positivity : 0 < 2 * δ), div_le_iff₀ (by positivity)]
        linarith [hcond.1]
      exact Fourier.one_le_pi_sq_div_four_mul_sincSqKernel hξ
    · exact absurd hcond.2 hpoly
    · simp only [Nat.cast_zero, mul_one]
      exact mul_nonneg (by positivity) (Fourier.sincSqKernel_nonneg _)
    · simp
  let G : ℝ → (Fin n → ℝ) → ℂ := fun α β ↦
    mixedExpPolySet θ h n S α β *
      (mixedExpPoly θ n I₂ α β ^ (r - h) * star (mixedExpPoly θ n I₂ α β) ^ (r - h)) *
      stdExp (- ∑ j : Fin n, β j * (target j : ℝ))
  let F : ℝ → (Fin n → ℝ) → ℝ := fun α β ↦
    ‖mixedExpPolySet θ h n S α β‖ * ‖mixedExpPoly θ n I₂ α β‖ ^ (2 * (r - h))
  have hβ_sum_eq : ∀ α : ℝ, ∫ β in Iβ, G α β =
      ∑ q ∈ Ω, stdExp (α * sigmaTheta θ q) * (polyInd q : ℂ) := fun α ↦ by
    refine (integral_pi_Icc_mixedExp_eq_sum θ r h n S I₂ target α).trans ?_
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    dsimp [polyInd]; split_ifs <;> simp
  have hsum_eq_complex :
      ((∑ q ∈ Ω, Fourier.sincSqKernel (sigmaTheta θ q / (2 * δ)) * polyInd q : ℝ) : ℂ) =
        (2 * δ : ℂ) * ∫ α in Iα, (Fourier.tentFun (2 * δ * α) : ℂ) * ∫ β in Iβ, G α β := by
    have hterm : ∀ q ∈ Ω,
        ((Fourier.sincSqKernel (sigmaTheta θ q / (2 * δ)) * polyInd q : ℝ) : ℂ) =
          (2 * δ : ℂ) * ∫ α in Iα,
            (Fourier.tentFun (2 * δ * α) : ℂ) * stdExp (α * sigmaTheta θ q) *
              (polyInd q : ℂ) := by
      intro q _
      rw [Complex.ofReal_mul, sincSqKernel_div_eq_integral_Icc hδ (sigmaTheta θ q),
        mul_assoc, ← integral_mul_const]
    rw [Complex.ofReal_sum, Finset.sum_congr rfl hterm, ← Finset.mul_sum, ← integral_finsetSum]
    · congr 1
      refine setIntegral_congr_fun measurableSet_Icc fun α _ ↦ ?_
      rw [hβ_sum_eq α, Finset.mul_sum]
      refine Finset.sum_congr rfl fun q _ ↦ ?_; ring
    · intro q _
      exact integrableOn_tentFun_mul_stdExp δ (sigmaTheta θ q) (polyInd q : ℂ)
  have hsum_nonneg : 0 ≤ ∑ q ∈ Ω, Fourier.sincSqKernel (sigmaTheta θ q / (2 * δ)) * polyInd q :=
    Finset.sum_nonneg fun q _ ↦ mul_nonneg (Fourier.sincSqKernel_nonneg _)
      (by dsimp [polyInd]; split_ifs <;> norm_num)
  have hnorm_G : ∀ α β, ‖G α β‖ = F α β := fun α β ↦ by
    dsimp [G, F]
    rw [norm_mul, norm_mul, norm_stdExp, mul_one, norm_mul, norm_pow, norm_pow, Complex.norm_conj,
      ← pow_add, two_mul]
  have hF_cont : Continuous (fun p : ℝ × (Fin n → ℝ) ↦ F p.1 p.2) :=
    (continuous_mixedExpPolySet θ h n S).norm.mul ((continuous_mixedExpPoly θ n I₂).norm.pow _)
  have hF_bd : ∀ α β, ‖F α β‖ ≤ (S.card : ℝ) * (I₂.card : ℝ) ^ (2 * (r - h)) := fun α β ↦ by
    rw [Real.norm_of_nonneg (by dsimp [F]; positivity)]
    exact mul_le_mul (norm_mixedExpPolySet_le_card θ h n S α β)
      (pow_le_pow_left₀ (norm_nonneg _) (norm_mixedExpPoly_le θ n I₂ α β) _)
      (by positivity) (Nat.cast_nonneg _)
  have hRHS_int : IntegrableOn (fun α ↦ ∫ β in Iβ, F α β) Iα :=
    (continuous_integral_beta_product n F hF_cont _ hF_bd).continuousOn.integrableOn_compact
      isCompact_Icc
  have hLHS_int : IntegrableOn
      (fun α ↦ ‖(Fourier.tentFun (2 * δ * α) : ℂ) * ∫ β in Iβ, G α β‖) Iα := by
    have heq_sum : (fun α ↦ (Fourier.tentFun (2 * δ * α) : ℂ) * ∫ β in Iβ, G α β) =
        fun α ↦ ∑ q ∈ Ω, (Fourier.tentFun (2 * δ * α) : ℂ) * stdExp (α * sigmaTheta θ q) *
          (polyInd q : ℂ) := by
      ext α; rw [hβ_sum_eq α, Finset.mul_sum]; refine Finset.sum_congr rfl fun q _ ↦ ?_; ring
    exact (heq_sum ▸ integrable_finsetSum Ω fun q _ ↦
      integrableOn_tentFun_mul_stdExp δ (sigmaTheta θ q) (polyInd q : ℂ)).norm
  have hsum_le_int :
      ∑ q ∈ Ω, Fourier.sincSqKernel (sigmaTheta θ q / (2 * δ)) * polyInd q ≤
        2 * δ * ∫ α in Iα, ∫ β in Iβ, F α β := by
    calc ∑ q ∈ Ω, Fourier.sincSqKernel (sigmaTheta θ q / (2 * δ)) * polyInd q
        = ‖((∑ q ∈ Ω, Fourier.sincSqKernel (sigmaTheta θ q / (2 * δ)) * polyInd q : ℝ) : ℂ)‖ := by
          rw [Complex.norm_real, Real.norm_of_nonneg hsum_nonneg]
      _ = 2 * δ * ‖∫ α in Iα, (Fourier.tentFun (2 * δ * α) : ℂ) * ∫ β in Iβ, G α β‖ := by
          rw [hsum_eq_complex, norm_mul,
            show (2 : ℂ) * (δ : ℂ) = ((2 * δ : ℝ) : ℂ) by push_cast; ring,
            Complex.norm_real, Real.norm_of_nonneg (by positivity : 0 ≤ 2 * δ)]
      _ ≤ 2 * δ * ∫ α in Iα, ‖(Fourier.tentFun (2 * δ * α) : ℂ) * ∫ β in Iβ, G α β‖ :=
          mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) (by positivity)
      _ ≤ 2 * δ * ∫ α in Iα, ∫ β in Iβ, F α β := by
          refine mul_le_mul_of_nonneg_left
            (setIntegral_mono_on hLHS_int hRHS_int measurableSet_Icc fun α _ ↦ ?_) (by positivity)
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Fourier.tentFun_nonneg _)]
          calc Fourier.tentFun (2 * δ * α) * ‖∫ β in Iβ, G α β‖
              ≤ 1 * ‖∫ β in Iβ, G α β‖ :=
                mul_le_mul_of_nonneg_right (Fourier.tentFun_le_one _) (norm_nonneg _)
            _ = ‖∫ β in Iβ, G α β‖ := one_mul _
            _ ≤ ∫ β in Iβ, ‖G α β‖ := norm_integral_le_integral_norm _
            _ = ∫ β in Iβ, F α β := setIntegral_congr_fun
                (isCompact_univ_pi fun _ ↦ isCompact_Icc).measurableSet fun β _ ↦ hnorm_G α β
  calc (mixedMomentCount θ r h n S I₂ δ m : ℝ)
      ≤ (Real.pi ^ 2 / 4) *
          ∑ q ∈ Ω, Fourier.sincSqKernel (sigmaTheta θ q / (2 * δ)) * polyInd q := hcount_le_sum
    _ ≤ (Real.pi ^ 2 / 4) * (2 * δ * ∫ α in Iα, ∫ β in Iβ, F α β) :=
        mul_le_mul_of_nonneg_left hsum_le_int (by positivity)
    _ = (Real.pi ^ 2 / 2) * δ * ∫ α in Iα, ∫ β in Iβ, F α β := by ring

/-- Equivalent product-norm variant of `Papers.«arxiv-2608.18356».mixedMomentCount_le_integral` with
`‖mixedExpPolySet θ h n S α β * mixedExpPoly θ n I₂ α β ^ (2 * (r - h))‖` inside the integral. -/
theorem mixedMomentCount_le_integral_norm_mul (θ : ℝ) {r h n : ℕ} (h_le : h ≤ r)
    (S : Finset ((Fin h → ℤ) × (Fin h → ℤ))) (I₂ : Finset ℤ) {δ : ℝ} (hδ : 0 < δ) (m : ℤ) :
    (mixedMomentCount θ r h n S I₂ δ m : ℝ) ≤
      (Real.pi ^ 2 / 2) * δ *
        ∫ α in Set.Icc (-((2 * δ)⁻¹)) ((2 * δ)⁻¹),
          ∫ β in Set.pi Set.univ (fun _ : Fin n ↦ Set.Icc (0 : ℝ) 1),
            ‖mixedExpPolySet θ h n S α β * mixedExpPoly θ n I₂ α β ^ (2 * (r - h))‖ := by
  simpa only [norm_mul, norm_pow] using mixedMomentCount_le_integral θ h_le S I₂ hδ m

/-- Interval counting-to-integral upper bound: for `h ≤ r`, `0 < δ`, finite `I₁ I₂ ⊆ ℤ`, and
`m : ℤ`, `mixedMomentIntervalCount θ r h n I₁ I₂ δ m` is at most `(π^2 / 2) * δ` times the
integral over `[-Δ, Δ] × [0, 1]^n` (`Δ = (2 * δ)⁻¹`) of
`‖mixedExpPoly θ n I₁ α β‖ ^ (2 * h) * ‖mixedExpPoly θ n I₂ α β‖ ^ (2 * (r - h))`. -/
theorem mixedMomentIntervalCount_le_integral (θ : ℝ) {r h n : ℕ} (h_le : h ≤ r)
    (I₁ I₂ : Finset ℤ) {δ : ℝ} (hδ : 0 < δ) (m : ℤ) :
    (mixedMomentIntervalCount θ r h n I₁ I₂ δ m : ℝ) ≤
      (Real.pi ^ 2 / 2) * δ *
        ∫ α in Set.Icc (-((2 * δ)⁻¹)) ((2 * δ)⁻¹),
          ∫ β in Set.pi Set.univ (fun _ : Fin n ↦ Set.Icc (0 : ℝ) 1),
            ‖mixedExpPoly θ n I₁ α β‖ ^ (2 * h) * ‖mixedExpPoly θ n I₂ α β‖ ^ (2 * (r - h)) := by
  rw [mixedMomentIntervalCount_def]
  have hle := mixedMomentCount_le_integral θ (n := n) h_le
    ((Fintype.piFinset fun _ : Fin h ↦ I₁) ×ˢ (Fintype.piFinset fun _ : Fin h ↦ I₁)) I₂ hδ m
  have hcongr :
      ∫ α in Set.Icc (-((2 * δ)⁻¹)) ((2 * δ)⁻¹),
          ∫ β in Set.pi Set.univ (fun _ : Fin n ↦ Set.Icc (0 : ℝ) 1),
            ‖mixedExpPolySet θ h n
                ((Fintype.piFinset fun _ : Fin h ↦ I₁) ×ˢ
                  (Fintype.piFinset fun _ : Fin h ↦ I₁)) α β‖ *
              ‖mixedExpPoly θ n I₂ α β‖ ^ (2 * (r - h)) =
        ∫ α in Set.Icc (-((2 * δ)⁻¹)) ((2 * δ)⁻¹),
          ∫ β in Set.pi Set.univ (fun _ : Fin n ↦ Set.Icc (0 : ℝ) 1),
            ‖mixedExpPoly θ n I₁ α β‖ ^ (2 * h) * ‖mixedExpPoly θ n I₂ α β‖ ^ (2 * (r - h)) := by
    refine setIntegral_congr_fun measurableSet_Icc fun α _ ↦ ?_
    refine setIntegral_congr_fun
      (isCompact_univ_pi fun _ ↦ isCompact_Icc).measurableSet fun β _ ↦ ?_
    rw [mixedExpPolySet_product, norm_mul, norm_pow, norm_pow, norm_star, ← pow_add, ← two_mul]
  exact hle.trans_eq (congrArg _ hcongr)

/-- Integral-to-counting lower bound: for `h ≤ r`, `0 < δ`, and finite `I₁ I₂ ⊆ ℤ`, the scaled
mean value `δ * ∫_{-Δ}^Δ ∫_{[0,1]^n} ‖H₁‖^(2h) ‖H₂‖^(2(r-h))` (`Δ = (2 * δ)⁻¹`) is bounded
above by `(π^2 / 4) * mixedMomentIntervalCount θ r h n I₁ I₂ δ 0`. -/
theorem integral_le_mixedMomentIntervalCount_zero (θ : ℝ) {r h n : ℕ} (h_le : h ≤ r)
    (I₁ I₂ : Finset ℤ) {δ : ℝ} (hδ : 0 < δ) :
    δ *
        ∫ α in Set.Icc (-((2 * δ)⁻¹)) ((2 * δ)⁻¹),
          ∫ β in Set.pi Set.univ (fun _ : Fin n ↦ Set.Icc (0 : ℝ) 1),
            ‖mixedExpPoly θ n I₁ α β‖ ^ (2 * h) * ‖mixedExpPoly θ n I₂ α β‖ ^ (2 * (r - h)) ≤
      (Real.pi ^ 2 / 4) * (mixedMomentIntervalCount θ r h n I₁ I₂ δ 0 : ℝ) := by
  classical
  let S := (Fintype.piFinset fun _ : Fin h ↦ I₁) ×ˢ (Fintype.piFinset fun _ : Fin h ↦ I₁)
  let Ω := ambientPairFinset r h S I₂
  let Δ : ℝ := (2 * δ)⁻¹
  let Iα : Set ℝ := Set.Icc (-Δ) Δ
  let Iβ : Set (Fin n → ℝ) := Set.pi Set.univ (fun _ : Fin n ↦ Set.Icc (0 : ℝ) 1)
  let F : ℝ → (Fin n → ℝ) → ℝ := fun α β ↦
    ‖mixedExpPoly θ n I₁ α β‖ ^ (2 * h) * ‖mixedExpPoly θ n I₂ α β‖ ^ (2 * (r - h))
  let g : ℝ → ℝ := fun α ↦ ∫ β in Iβ, F α β
  have hF_cont : Continuous (fun p : ℝ × (Fin n → ℝ) ↦ F p.1 p.2) :=
    ((continuous_mixedExpPoly θ n I₁).norm.pow _).mul
      ((continuous_mixedExpPoly θ n I₂).norm.pow _)
  have hF_bd : ∀ α β, ‖F α β‖ ≤ (I₁.card : ℝ) ^ (2 * h) * (I₂.card : ℝ) ^ (2 * (r - h)) :=
    fun α β ↦ by
      have hF_nn : 0 ≤ F α β := by dsimp [F]; positivity
      rw [Real.norm_of_nonneg hF_nn]
      exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (norm_mixedExpPoly_le θ n I₁ α β) _)
        (pow_le_pow_left₀ (norm_nonneg _) (norm_mixedExpPoly_le θ n I₂ α β) _)
        (by positivity) (by positivity)
  have hg_cont : Continuous g := continuous_integral_beta_product n F hF_cont _ hF_bd
  have hg_bd : ∀ α, ‖g α‖ ≤
      ((I₁.card : ℝ) ^ (2 * h) * (I₂.card : ℝ) ^ (2 * (r - h))) * (volume.real Iβ) := fun α ↦ by
    have hg_nn : 0 ≤ g α := setIntegral_nonneg
      (isCompact_univ_pi fun _ ↦ isCompact_Icc).measurableSet fun β _ ↦ by dsimp [F]; positivity
    rw [Real.norm_of_nonneg hg_nn]
    calc ∫ β in Iβ, F α β
        ≤ ∫ _β in Iβ, ((I₁.card : ℝ) ^ (2 * h) * (I₂.card : ℝ) ^ (2 * (r - h))) :=
          setIntegral_mono_on ((hF_cont.comp (continuous_const.prodMk
              continuous_id)).continuousOn.integrableOn_compact
              (isCompact_univ_pi fun _ ↦ isCompact_Icc))
            (integrableOn_const (isCompact_univ_pi fun _ ↦ isCompact_Icc).measure_lt_top.ne)
            (isCompact_univ_pi fun _ ↦ isCompact_Icc).measurableSet fun β _ ↦
              by simpa [Real.norm_of_nonneg (by dsimp [F]; positivity : 0 ≤ F α β)] using hF_bd α β
      _ = ((I₁.card : ℝ) ^ (2 * h) * (I₂.card : ℝ) ^ (2 * (r - h))) * (volume.real Iβ) := by
          rw [setIntegral_const, smul_eq_mul, mul_comm]
  have hker_int : Integrable (fun α : ℝ ↦ Fourier.sincSqKernel (δ * α) * g α) :=
    integrable_sincSqKernel_mul_beta_integral hδ hg_cont hg_bd
  have hIcc_le_full : ∫ α in Iα, g α ≤
      (Real.pi ^ 2 / 4) * ∫ α : ℝ, Fourier.sincSqKernel (δ * α) * g α := by
    have hstep1 : ∫ α in Iα, g α ≤
        ∫ α in Iα, (Real.pi ^ 2 / 4) * (Fourier.sincSqKernel (δ * α) * g α) := by
      refine setIntegral_mono_on (hg_cont.continuousOn.integrableOn_compact isCompact_Icc)
        (hker_int.const_mul _).integrableOn measurableSet_Icc fun α hα ↦ ?_
      have hδα : |δ * α| ≤ 1 / 2 := by
        rw [abs_mul, abs_of_pos hδ]
        calc δ * |α| ≤ δ * (2 * δ)⁻¹ := mul_le_mul_of_nonneg_left (abs_le.mpr hα) hδ.le
          _ = 1 / 2 := by field_simp [hδ.ne']
      have hg_nn : 0 ≤ g α := setIntegral_nonneg
        (isCompact_univ_pi fun _ ↦ isCompact_Icc).measurableSet fun β _ ↦ by dsimp [F]; positivity
      calc g α = 1 * g α := (one_mul _).symm
        _ ≤ ((Real.pi ^ 2 / 4) * Fourier.sincSqKernel (δ * α)) * g α :=
          mul_le_mul_of_nonneg_right (Fourier.one_le_pi_sq_div_four_mul_sincSqKernel hδα) hg_nn
        _ = (Real.pi ^ 2 / 4) * (Fourier.sincSqKernel (δ * α) * g α) := by ring
    rw [integral_const_mul] at hstep1
    exact hstep1.trans (mul_le_mul_of_nonneg_left (setIntegral_le_integral hker_int (.of_forall
      fun α ↦ mul_nonneg (Fourier.sincSqKernel_nonneg _) (setIntegral_nonneg
        (isCompact_univ_pi fun _ ↦ isCompact_Icc).measurableSet fun β _ ↦ by
          dsimp [F]; positivity))) (by positivity))
  have hg_complex : ∀ α : ℝ, (g α : ℂ) =
      ∑ q ∈ Ω, stdExp (α * sigmaTheta θ q) *
        (if ∀ j : Fin n, sigmaPoly q (j.val + 1) = 0 then (1 : ℂ) else 0) := by
    intro α
    dsimp [g]
    rw [← integral_complex_ofReal]
    have hF_eq : (fun β : Fin n → ℝ ↦ (F α β : ℂ)) = fun β ↦
        mixedExpPolySet θ h n S α β *
          (mixedExpPoly θ n I₂ α β ^ (r - h) * star (mixedExpPoly θ n I₂ α β) ^ (r - h)) *
          stdExp (- ∑ j : Fin n, β j * ((0 : Fin n → ℤ) j : ℝ)) := by
      ext β; dsimp [F, S]
      rw [Complex.ofReal_mul, norm_pow_mul_star_pow_eq, norm_pow_mul_star_pow_eq,
        ← mixedExpPolySet_product θ h n I₁ α β]
      simp
    rw [hF_eq]
    exact integral_pi_Icc_mixedExp_eq_sum θ r h n S I₂ 0 α
  have hfull_real : δ * ∫ α : ℝ, Fourier.sincSqKernel (δ * α) * g α =
      ∑ q ∈ Ω, if ∀ j : Fin n, sigmaPoly q (j.val + 1) = 0 then
        Fourier.tentFun (sigmaTheta θ q / δ) else 0 := by
    apply Complex.ofReal_injective
    rw [Complex.ofReal_mul, ← integral_complex_ofReal]
    have hint_eq : (fun α : ℝ ↦ ((Fourier.sincSqKernel (δ * α) * g α : ℝ) : ℂ)) =
        fun α ↦ ∑ q ∈ Ω,
          (if ∀ j : Fin n, sigmaPoly q (j.val + 1) = 0 then (1 : ℂ) else 0) *
            (stdExp (α * sigmaTheta θ q) * (Fourier.sincSqKernel (δ * α) : ℂ)) := by
      ext α; rw [Complex.ofReal_mul, hg_complex α, Finset.mul_sum]
      exact Finset.sum_congr rfl fun q _ ↦ by ring
    rw [hint_eq, integral_finsetSum, Finset.mul_sum, Complex.ofReal_sum]
    · refine Finset.sum_congr rfl fun q _ ↦ ?_
      rw [integral_const_mul]
      have hF_α : ∫ α : ℝ, stdExp (α * sigmaTheta θ q) * (Fourier.sincSqKernel (δ * α) : ℂ) =
          (δ⁻¹ * Fourier.tentFun (sigmaTheta θ q / δ) : ℂ) := by
        simpa [mul_comm] using Fourier.integral_stdExp_mul_sincSqKernel_mul hδ (sigmaTheta θ q)
      rw [hF_α]
      split_ifs <;> simp [← mul_assoc, mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hδ.ne')]
    · intro q _
      refine ((Fourier.integrable_sincSqKernel_mul hδ.ne').const_mul 1).mono' ?_
        (.of_forall fun α ↦ ?_)
      · have hcont : Continuous fun α : ℝ ↦
            (if ∀ j : Fin n, sigmaPoly q (j.val + 1) = 0 then (1 : ℂ) else 0) *
              (stdExp (α * sigmaTheta θ q) * (Fourier.sincSqKernel (δ * α) : ℂ)) := by fun_prop
        exact hcont.aestronglyMeasurable
      · simp only [norm_mul, norm_stdExp, one_mul, Complex.norm_real,
          Real.norm_of_nonneg (Fourier.sincSqKernel_nonneg _)]
        split_ifs <;> simp [Fourier.sincSqKernel_nonneg]
  have htent_le_count :
      (∑ q ∈ Ω, if ∀ j : Fin n, sigmaPoly q (j.val + 1) = 0 then
        Fourier.tentFun (sigmaTheta θ q / δ) else 0) ≤
      (mixedMomentIntervalCount θ r h n I₁ I₂ δ 0 : ℝ) := by
    rw [mixedMomentIntervalCount_def, mixedMomentCount_eq_card_filter θ h_le, Finset.card_filter,
      Nat.cast_sum]
    refine Finset.sum_le_sum fun q _ ↦ ?_
    have hiff : (∀ j : Fin n, sigmaPoly q (j.val + 1) = if j.val + 1 = n then 0 else 0) ↔
        ∀ j : Fin n, sigmaPoly q (j.val + 1) = 0 := by simp
    split_ifs with hpoly hcond hcond
    · have hdiv : sigmaTheta θ q / δ ∈ Set.Ioo (-1 : ℝ) 1 := by
        rw [Set.mem_Ioo, lt_div_iff₀ hδ, div_lt_iff₀ hδ]
        have := abs_lt.mp hcond.1; exact ⟨by linarith, by linarith⟩
      have hle := Fourier.tentFun_le_indicator_Ioo (sigmaTheta θ q / δ)
      rw [Set.indicator_of_mem hdiv] at hle; simpa using hle
    · have hdiv : sigmaTheta θ q / δ ∉ Set.Ioo (-1 : ℝ) 1 := by
        rw [Set.mem_Ioo, not_and_or, not_lt, not_lt]
        have hna : ¬ |sigmaTheta θ q| < δ := fun h ↦ hcond ⟨h, hiff.mpr hpoly⟩
        rcases le_abs.mp (not_lt.mp hna) with h | h
        · exact Or.inr ((le_div_iff₀ hδ).mpr (by linarith))
        · exact Or.inl ((div_le_iff₀ hδ).mpr (by linarith))
      have hle := Fourier.tentFun_le_indicator_Ioo (sigmaTheta θ q / δ)
      rw [Set.indicator_of_notMem hdiv] at hle; simpa using hle
    · exact absurd (hiff.mp hcond.2) hpoly
    · simp
  calc δ * ∫ α in Iα, g α
      ≤ δ * ((Real.pi ^ 2 / 4) * ∫ α : ℝ, Fourier.sincSqKernel (δ * α) * g α) :=
        mul_le_mul_of_nonneg_left hIcc_le_full hδ.le
    _ = (Real.pi ^ 2 / 4) * (δ * ∫ α : ℝ, Fourier.sincSqKernel (δ * α) * g α) := by ring
    _ = (Real.pi ^ 2 / 4) * ∑ q ∈ Ω, if ∀ j : Fin n, sigmaPoly q (j.val + 1) = 0 then
          Fourier.tentFun (sigmaTheta θ q / δ) else 0 := by rw [hfull_real]
    _ ≤ (Real.pi ^ 2 / 4) * (mixedMomentIntervalCount θ r h n I₁ I₂ δ 0 : ℝ) :=
        mul_le_mul_of_nonneg_left htent_le_count (by positivity)

/-- Two-sided asymptotic equivalence pair comparing `mixedMomentIntervalCount θ r h n I₁ I₂ δ 0`
and the scaled integral over `[-Δ, Δ] × [0, 1]^n` (`Δ = (2 * δ)⁻¹`) with universal constants
`4 / π^2` and `π^2 / 2`. -/
theorem mixedMomentIntervalCount_eq_integral_pair (θ : ℝ) {r h n : ℕ} (h_le : h ≤ r)
    (I₁ I₂ : Finset ℤ) {δ : ℝ} (hδ : 0 < δ) :
    (4 / Real.pi ^ 2) * (δ *
        ∫ α in Set.Icc (-((2 * δ)⁻¹)) ((2 * δ)⁻¹),
          ∫ β in Set.pi Set.univ (fun _ : Fin n ↦ Set.Icc (0 : ℝ) 1),
            ‖mixedExpPoly θ n I₁ α β‖ ^ (2 * h) * ‖mixedExpPoly θ n I₂ α β‖ ^ (2 * (r - h))) ≤
      (mixedMomentIntervalCount θ r h n I₁ I₂ δ 0 : ℝ) ∧
    (mixedMomentIntervalCount θ r h n I₁ I₂ δ 0 : ℝ) ≤
      (Real.pi ^ 2 / 2) * (δ *
        ∫ α in Set.Icc (-((2 * δ)⁻¹)) ((2 * δ)⁻¹),
          ∫ β in Set.pi Set.univ (fun _ : Fin n ↦ Set.Icc (0 : ℝ) 1),
            ‖mixedExpPoly θ n I₁ α β‖ ^ (2 * h) * ‖mixedExpPoly θ n I₂ α β‖ ^ (2 * (r - h))) := by
  refine ⟨?_, ?_⟩
  · have hmul := mul_le_mul_of_nonneg_left
      (integral_le_mixedMomentIntervalCount_zero θ (n := n) h_le I₁ I₂ hδ)
      (by positivity : 0 ≤ 4 / Real.pi ^ 2)
    exact hmul.trans_eq (by field_simp [pow_ne_zero 2 Real.pi_ne_zero])
  · simpa only [mul_assoc] using mixedMomentIntervalCount_le_integral θ h_le I₁ I₂ hδ 0

/-! ### 4. Degree-zero (`n = 0`), diagonal (`h = r`), and half-width specializations -/

private lemma integral_pi_Icc_fin_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (f : (Fin 0 → ℝ) → E) :
    ∫ β in Set.pi Set.univ (fun _ : Fin 0 ↦ Set.Icc (0 : ℝ) 1), f β = f Fin.elim0 := by
  have hsub : (fun β : Fin 0 → ℝ ↦ f β) = fun _ ↦ f Fin.elim0 :=
    funext fun β ↦ congrArg f (Subsingleton.elim β Fin.elim0)
  have hvol : (volume : Measure (Fin 0 → ℝ)).real
      (Set.pi Set.univ (fun _ : Fin 0 ↦ Set.Icc (0 : ℝ) 1)) = 1 := by
    rw [measureReal_def, volume_pi, Measure.pi_pi]; simp
  rw [hsub, setIntegral_const, hvol, one_smul]

private lemma integral_Icc_fin_zero_congr (δ : ℝ) (f : ℝ → (Fin 0 → ℝ) → ℝ) (g : ℝ → ℝ)
    (hfg : ∀ α, f α Fin.elim0 = g α) :
    ∫ α in Set.Icc (-((2 * δ)⁻¹)) ((2 * δ)⁻¹),
        ∫ β in Set.pi Set.univ (fun _ : Fin 0 ↦ Set.Icc (0 : ℝ) 1), f α β =
      ∫ α in Set.Icc (-((2 * δ)⁻¹)) ((2 * δ)⁻¹), g α :=
  setIntegral_congr_fun measurableSet_Icc fun α _ ↦ by
    rw [integral_pi_Icc_fin_zero, hfg α]

/-- Degree-zero (`n = 0`) specialization of `Papers.«arxiv-2608.18356».mixedMomentCount_le_integral`
expressed directly in terms of `Papers.«arxiv-2608.18356».realExpSumOn`. -/
theorem mixedMomentCount_zero_deg_le_integral (θ : ℝ) {r h : ℕ} (h_le : h ≤ r)
    (S : Finset ((Fin h → ℤ) × (Fin h → ℤ))) (I₂ : Finset ℤ) {δ : ℝ} (hδ : 0 < δ) (m : ℤ) :
    (mixedMomentCount θ r h 0 S I₂ δ m : ℝ) ≤
      (Real.pi ^ 2 / 2) * δ *
        ∫ α in Set.Icc (-((2 * δ)⁻¹)) ((2 * δ)⁻¹),
          ‖mixedExpPolySet θ h 0 S α Fin.elim0‖ * ‖realExpSumOn θ I₂ α‖ ^ (2 * (r - h)) := by
  have h0 := mixedMomentCount_le_integral θ (n := 0) h_le S I₂ hδ m
  exact h0.trans_eq (congrArg _ (integral_Icc_fin_zero_congr δ _ _ fun α ↦ by
    rw [mixedExpPoly_zero_deg]))

/-- Degree-zero (`n = 0`) specialization of
`Papers.«arxiv-2608.18356».mixedMomentIntervalCount_le_integral`
expressed directly in terms of `Papers.«arxiv-2608.18356».realExpSumOn`. -/
theorem mixedMomentIntervalCount_zero_deg_le_integral (θ : ℝ) {r h : ℕ} (h_le : h ≤ r)
    (I₁ I₂ : Finset ℤ) {δ : ℝ} (hδ : 0 < δ) (m : ℤ) :
    (mixedMomentIntervalCount θ r h 0 I₁ I₂ δ m : ℝ) ≤
      (Real.pi ^ 2 / 2) * δ *
        ∫ α in Set.Icc (-((2 * δ)⁻¹)) ((2 * δ)⁻¹),
          ‖realExpSumOn θ I₁ α‖ ^ (2 * h) * ‖realExpSumOn θ I₂ α‖ ^ (2 * (r - h)) := by
  have h0 := mixedMomentIntervalCount_le_integral θ (n := 0) h_le I₁ I₂ hδ m
  exact h0.trans_eq (congrArg _ (integral_Icc_fin_zero_congr δ _ _ fun α ↦ by
    rw [mixedExpPoly_zero_deg, mixedExpPoly_zero_deg]))

/-- Degree-zero (`n = 0`) specialization of
`Papers.«arxiv-2608.18356».integral_le_mixedMomentIntervalCount_zero`
expressed directly in terms of `Papers.«arxiv-2608.18356».realExpSumOn`. -/
theorem integral_le_mixedMomentIntervalCount_zero_deg (θ : ℝ) {r h : ℕ} (h_le : h ≤ r)
    (I₁ I₂ : Finset ℤ) {δ : ℝ} (hδ : 0 < δ) :
    δ *
        ∫ α in Set.Icc (-((2 * δ)⁻¹)) ((2 * δ)⁻¹),
          ‖realExpSumOn θ I₁ α‖ ^ (2 * h) * ‖realExpSumOn θ I₂ α‖ ^ (2 * (r - h)) ≤
      (Real.pi ^ 2 / 4) * (mixedMomentIntervalCount θ r h 0 I₁ I₂ δ 0 : ℝ) := by
  have h0 := integral_le_mixedMomentIntervalCount_zero θ (n := 0) h_le I₁ I₂ hδ
  have hcongr := integral_Icc_fin_zero_congr δ
    (fun α β ↦ ‖mixedExpPoly θ 0 I₁ α β‖ ^ (2 * h) * ‖mixedExpPoly θ 0 I₂ α β‖ ^ (2 * (r - h)))
    (fun α ↦ ‖realExpSumOn θ I₁ α‖ ^ (2 * h) * ‖realExpSumOn θ I₂ α‖ ^ (2 * (r - h)))
    fun α ↦ by rw [mixedExpPoly_zero_deg, mixedExpPoly_zero_deg]
  exact (congrArg (δ * ·) hcongr.symm).le.trans h0

/-- Diagonal (`h = r`) upper bound comparing `Papers.«arxiv-2608.18356».mixedMomentDiagCount` to
the `2r`-th
moment integral of `Papers.«arxiv-2608.18356».mixedExpPoly`. -/
theorem mixedMomentDiagCount_le_integral (θ : ℝ) (r n : ℕ) (I : Finset ℤ)
    {δ : ℝ} (hδ : 0 < δ) (m : ℤ) :
    (mixedMomentDiagCount θ r n I δ m : ℝ) ≤
      (Real.pi ^ 2 / 2) * δ *
        ∫ α in Set.Icc (-((2 * δ)⁻¹)) ((2 * δ)⁻¹),
          ∫ β in Set.pi Set.univ (fun _ : Fin n ↦ Set.Icc (0 : ℝ) 1),
            ‖mixedExpPoly θ n I α β‖ ^ (2 * r) := by
  simpa [mixedMomentDiagCount_def] using mixedMomentIntervalCount_le_integral θ le_rfl I I hδ m

/-- Diagonal (`h = r`) lower bound comparing the `2r`-th moment integral of
`Papers.«arxiv-2608.18356».mixedExpPoly` to
`Papers.«arxiv-2608.18356».mixedMomentDiagCount θ r n I δ 0`. -/
theorem integral_le_mixedMomentDiagCount_zero (θ : ℝ) (r n : ℕ) (I : Finset ℤ)
    {δ : ℝ} (hδ : 0 < δ) :
    δ *
        ∫ α in Set.Icc (-((2 * δ)⁻¹)) ((2 * δ)⁻¹),
          ∫ β in Set.pi Set.univ (fun _ : Fin n ↦ Set.Icc (0 : ℝ) 1),
            ‖mixedExpPoly θ n I α β‖ ^ (2 * r) ≤
      (Real.pi ^ 2 / 4) * (mixedMomentDiagCount θ r n I δ 0 : ℝ) := by
  simpa [mixedMomentDiagCount_def] using integral_le_mixedMomentIntervalCount_zero θ le_rfl I I hδ

/-- Diagonal (`h = r`) and degree-zero (`n = 0`) upper bound for
`Papers.«arxiv-2608.18356».mixedMomentDiagCount` in terms of
`Papers.«arxiv-2608.18356».realExpSumOn`. -/
theorem mixedMomentDiagCount_zero_deg_le_integral (θ : ℝ) (r : ℕ) (I : Finset ℤ)
    {δ : ℝ} (hδ : 0 < δ) (m : ℤ) :
    (mixedMomentDiagCount θ r 0 I δ m : ℝ) ≤
      (Real.pi ^ 2 / 2) * δ *
        ∫ α in Set.Icc (-((2 * δ)⁻¹)) ((2 * δ)⁻¹), ‖realExpSumOn θ I α‖ ^ (2 * r) := by
  simpa [mixedMomentDiagCount_def] using
    mixedMomentIntervalCount_zero_deg_le_integral θ le_rfl I I hδ m

/-- Diagonal (`h = r`) and degree-zero (`n = 0`) lower bound for the `2r`-th moment of
`Papers.«arxiv-2608.18356».realExpSumOn` in terms of
`Papers.«arxiv-2608.18356».mixedMomentDiagCount`. -/
theorem integral_le_mixedMomentDiagCount_zero_deg (θ : ℝ) (r : ℕ) (I : Finset ℤ)
    {δ : ℝ} (hδ : 0 < δ) :
    δ * ∫ α in Set.Icc (-((2 * δ)⁻¹)) ((2 * δ)⁻¹), ‖realExpSumOn θ I α‖ ^ (2 * r) ≤
      (Real.pi ^ 2 / 4) * (mixedMomentDiagCount θ r 0 I δ 0 : ℝ) := by
  simpa [mixedMomentDiagCount_def] using
    integral_le_mixedMomentIntervalCount_zero_deg θ le_rfl I I hδ

/-- Symmetric-interval (`[-κ, κ]`, `κ > 0`) `2r`-th moment upper bound for
`Papers.«arxiv-2608.18356».realExpSumOn` in terms of
`Papers.«arxiv-2608.18356».mixedMomentDiagCount θ r 0 I (2 * κ)⁻¹ 0`. -/
theorem integral_Icc_realExpSumOn_le_mixedMomentDiagCount (θ : ℝ) (r : ℕ) (I : Finset ℤ)
    {κ : ℝ} (hκ : 0 < κ) :
    ∫ α in Set.Icc (-κ) κ, ‖realExpSumOn θ I α‖ ^ (2 * r) ≤
      (Real.pi ^ 2 / 2) * κ * (mixedMomentDiagCount θ r 0 I (2 * κ)⁻¹ 0 : ℝ) := by
  have hδ : 0 < (2 * κ)⁻¹ := by positivity
  have hle := integral_le_mixedMomentDiagCount_zero_deg θ r I hδ
  rw [show (2 * (2 * κ)⁻¹)⁻¹ = κ by field_simp [hκ.ne']] at hle
  have hmul := mul_le_mul_of_nonneg_left hle (by positivity : 0 ≤ 2 * κ)
  calc ∫ α in Set.Icc (-κ) κ, ‖realExpSumOn θ I α‖ ^ (2 * r)
      = (2 * κ) * ((2 * κ)⁻¹ * ∫ α in Set.Icc (-κ) κ, ‖realExpSumOn θ I α‖ ^ (2 * r)) := by
        field_simp [hκ.ne']
    _ ≤ (2 * κ) * ((Real.pi ^ 2 / 4) * (mixedMomentDiagCount θ r 0 I (2 * κ)⁻¹ 0 : ℝ)) := hmul
    _ = (Real.pi ^ 2 / 2) * κ * (mixedMomentDiagCount θ r 0 I (2 * κ)⁻¹ 0 : ℝ) := by ring

/-- Symmetric-interval (`[-κ, κ]`, `κ > 0`) `2r`-th moment upper bound for
`Papers.«arxiv-2608.18356».realExpSum` in terms of
`Papers.«arxiv-2608.18356».mixedMomentDiagCount`. -/
theorem integral_Icc_realExpSum_le_mixedMomentDiagCount (θ X : ℝ) (r : ℕ) {κ : ℝ} (hκ : 0 < κ) :
    ∫ α in Set.Icc (-κ) κ, ‖realExpSum θ X α‖ ^ (2 * r) ≤
      (Real.pi ^ 2 / 2) * κ *
        (mixedMomentDiagCount θ r 0 (intFinsetIoc X (2 * X)) (2 * κ)⁻¹ 0 : ℝ) := by
  simpa [realExpSum_eq_realExpSumOn] using
    integral_Icc_realExpSumOn_le_mixedMomentDiagCount θ r (intFinsetIoc X (2 * X)) hκ

/-- Unit-interval (`δ = 1 / 2`, `Δ = 1`) specialization of
`Papers.«arxiv-2608.18356».mixedMomentCount_le_integral`. -/
theorem mixedMomentCount_half_le_integral (θ : ℝ) {r h n : ℕ} (h_le : h ≤ r)
    (S : Finset ((Fin h → ℤ) × (Fin h → ℤ))) (I₂ : Finset ℤ) (m : ℤ) :
    (mixedMomentCount θ r h n S I₂ (1 / 2) m : ℝ) ≤
      (Real.pi ^ 2 / 4) *
        ∫ α in Set.Icc (-1 : ℝ) 1,
          ∫ β in Set.pi Set.univ (fun _ : Fin n ↦ Set.Icc (0 : ℝ) 1),
            ‖mixedExpPolySet θ h n S α β‖ * ‖mixedExpPoly θ n I₂ α β‖ ^ (2 * (r - h)) := by
  have hle := mixedMomentCount_le_integral θ (n := n) h_le S I₂ (by norm_num : (0 : ℝ) < 1 / 2) m
  rw [show (2 * (1 / 2 : ℝ))⁻¹ = (1 : ℝ) by norm_num,
    show (Real.pi ^ 2 / 2) * (1 / 2 : ℝ) = Real.pi ^ 2 / 4 by ring] at hle
  exact hle

/-- Unit-interval (`δ = 1 / 2`, `Δ = 1`) specialization of
`Papers.«arxiv-2608.18356».mixedMomentIntervalCount_le_integral`. -/
theorem mixedMomentIntervalCount_half_le_integral (θ : ℝ) {r h n : ℕ} (h_le : h ≤ r)
    (I₁ I₂ : Finset ℤ) (m : ℤ) :
    (mixedMomentIntervalCount θ r h n I₁ I₂ (1 / 2) m : ℝ) ≤
      (Real.pi ^ 2 / 4) *
        ∫ α in Set.Icc (-1 : ℝ) 1,
          ∫ β in Set.pi Set.univ (fun _ : Fin n ↦ Set.Icc (0 : ℝ) 1),
            ‖mixedExpPoly θ n I₁ α β‖ ^ (2 * h) * ‖mixedExpPoly θ n I₂ α β‖ ^ (2 * (r - h)) := by
  have hle := mixedMomentIntervalCount_le_integral θ (n := n) h_le I₁ I₂
    (by norm_num : (0 : ℝ) < 1 / 2) m
  rw [show (2 * (1 / 2 : ℝ))⁻¹ = (1 : ℝ) by norm_num,
    show (Real.pi ^ 2 / 2) * (1 / 2 : ℝ) = Real.pi ^ 2 / 4 by ring] at hle
  exact hle

/-- Unit-interval (`δ = 1 / 2`, `Δ = 1`) specialization of
`Papers.«arxiv-2608.18356».integral_le_mixedMomentIntervalCount_zero`. -/
theorem integral_Icc_one_le_mixedMomentIntervalCount_half (θ : ℝ) {r h n : ℕ} (h_le : h ≤ r)
    (I₁ I₂ : Finset ℤ) :
    ∫ α in Set.Icc (-1 : ℝ) 1,
        ∫ β in Set.pi Set.univ (fun _ : Fin n ↦ Set.Icc (0 : ℝ) 1),
          ‖mixedExpPoly θ n I₁ α β‖ ^ (2 * h) * ‖mixedExpPoly θ n I₂ α β‖ ^ (2 * (r - h)) ≤
      (Real.pi ^ 2 / 2) * (mixedMomentIntervalCount θ r h n I₁ I₂ (1 / 2) 0 : ℝ) := by
  have hle := integral_le_mixedMomentIntervalCount_zero θ (n := n) h_le I₁ I₂
    (by norm_num : (0 : ℝ) < 1 / 2)
  rw [show (2 * (1 / 2 : ℝ))⁻¹ = (1 : ℝ) by norm_num] at hle
  linarith

/-- Unit-interval (`δ = 1 / 2`, `Δ = 1`) diagonal (`h = r`) specialization of
`Papers.«arxiv-2608.18356».mixedMomentDiagCount_le_integral`. -/
theorem mixedMomentDiagCount_half_le_integral (θ : ℝ) (r n : ℕ) (I : Finset ℤ) (m : ℤ) :
    (mixedMomentDiagCount θ r n I (1 / 2) m : ℝ) ≤
      (Real.pi ^ 2 / 4) *
        ∫ α in Set.Icc (-1 : ℝ) 1,
          ∫ β in Set.pi Set.univ (fun _ : Fin n ↦ Set.Icc (0 : ℝ) 1),
            ‖mixedExpPoly θ n I α β‖ ^ (2 * r) := by
  simpa [mixedMomentDiagCount_def] using mixedMomentIntervalCount_half_le_integral θ le_rfl I I m

/-- Unit-interval (`δ = 1 / 2`, `Δ = 1`) diagonal (`h = r`) specialization of
`Papers.«arxiv-2608.18356».integral_le_mixedMomentDiagCount_zero`. -/
theorem integral_Icc_one_le_mixedMomentDiagCount_half (θ : ℝ) (r n : ℕ) (I : Finset ℤ) :
    ∫ α in Set.Icc (-1 : ℝ) 1,
        ∫ β in Set.pi Set.univ (fun _ : Fin n ↦ Set.Icc (0 : ℝ) 1),
          ‖mixedExpPoly θ n I α β‖ ^ (2 * r) ≤
      (Real.pi ^ 2 / 2) * (mixedMomentDiagCount θ r n I (1 / 2) 0 : ℝ) := by
  simpa [mixedMomentDiagCount_def] using
    integral_Icc_one_le_mixedMomentIntervalCount_half θ le_rfl I I

/-- Unit-interval (`δ = 1 / 2`, `Δ = 1`) diagonal (`h = r`) and degree-zero (`n = 0`) upper
bound for `Papers.«arxiv-2608.18356».mixedMomentDiagCount` in terms of
`Papers.«arxiv-2608.18356».realExpSumOn`. -/
theorem mixedMomentDiagCount_half_zero_deg_le_integral (θ : ℝ) (r : ℕ) (I : Finset ℤ) (m : ℤ) :
    (mixedMomentDiagCount θ r 0 I (1 / 2) m : ℝ) ≤
      (Real.pi ^ 2 / 4) *
        ∫ α in Set.Icc (-1 : ℝ) 1, ‖realExpSumOn θ I α‖ ^ (2 * r) := by
  have hle := mixedMomentDiagCount_zero_deg_le_integral θ r I (by norm_num : (0 : ℝ) < 1 / 2) m
  rw [show (2 * (1 / 2 : ℝ))⁻¹ = (1 : ℝ) by norm_num,
    show (Real.pi ^ 2 / 2) * (1 / 2 : ℝ) = Real.pi ^ 2 / 4 by ring] at hle
  exact hle

/-- Unit-interval (`δ = 1 / 2`, `Δ = 1`) diagonal (`h = r`) and degree-zero (`n = 0`) lower
bound for the `2r`-th moment of `Papers.«arxiv-2608.18356».realExpSumOn`. -/
theorem integral_Icc_one_le_mixedMomentDiagCount_half_zero_deg (θ : ℝ) (r : ℕ) (I : Finset ℤ) :
    ∫ α in Set.Icc (-1 : ℝ) 1, ‖realExpSumOn θ I α‖ ^ (2 * r) ≤
      (Real.pi ^ 2 / 2) * (mixedMomentDiagCount θ r 0 I (1 / 2) 0 : ℝ) := by
  have hle := integral_le_mixedMomentDiagCount_zero_deg θ r I (by norm_num : (0 : ℝ) < 1 / 2)
  rw [show (2 * (1 / 2 : ℝ))⁻¹ = (1 : ℝ) by norm_num] at hle
  linarith

/-! ### 5. Concrete `r = 1, h = 1` witness checks -/

/-- Exact evaluation witness for `r = 1, h = 1, n = 0` on a singleton `{x}`:
`mixedMomentDiagCount θ 1 0 {x} δ 0 = 1` for every `θ : ℝ`, `x : ℤ`, and `δ > 0`. -/
theorem mixedMomentDiagCount_one_singleton (θ : ℝ) (x : ℤ) {δ : ℝ} (hδ : 0 < δ) :
    mixedMomentDiagCount θ 1 0 {x} δ 0 = 1 := by
  rw [mixedMomentDiagCount_def, mixedMomentIntervalCount_def, mixedMomentCount_def]
  have hset : mixedMomentSolFinset θ 1 1 0
      ((Fintype.piFinset fun _ : Fin 1 ↦ {x}) ×ˢ (Fintype.piFinset fun _ : Fin 1 ↦ {x}))
      {x} δ 0 = {(fun _ ↦ x, fun _ ↦ x)} := by
    ext p
    simp only [mem_mixedMomentSolFinset_of_le le_rfl, Finset.mem_product, Fintype.mem_piFinset,
      Finset.mem_singleton, Prod.ext_iff]
    constructor
    · rintro ⟨⟨h1, h2⟩, -⟩
      exact ⟨funext fun i ↦ by fin_cases i; exact h1 0,
        funext fun i ↦ by fin_cases i; exact h2 0⟩
    · rintro ⟨h1, h2⟩
      rw [h1, h2]
      refine ⟨⟨fun _ ↦ rfl, fun _ ↦ rfl⟩, fun i hi ↦ absurd i.isLt (by omega),
        by simp [hδ], by simp⟩
  rw [hset, Finset.card_singleton]

/-- Exact integral normalization witness on a singleton `{x}`:
`δ * ∫ α in Set.Icc (-((2 * δ)⁻¹)) ((2 * δ)⁻¹), ‖realExpSumOn θ {x} α‖ ^ 2 = 1` for `0 < δ`. -/
theorem integral_Icc_realExpSumOn_singleton_eq_one (θ : ℝ) (x : ℤ) {δ : ℝ} (hδ : 0 < δ) :
    δ * ∫ α in Set.Icc (-((2 * δ)⁻¹)) ((2 * δ)⁻¹), ‖realExpSumOn θ {x} α‖ ^ 2 = 1 := by
  have hnorm : ∀ α : ℝ, ‖realExpSumOn θ {x} α‖ ^ 2 = 1 := fun α ↦ by
    rw [realExpSumOn_def, Finset.sum_singleton, norm_stdExp, one_pow]
  simp_rw [hnorm, setIntegral_const, smul_eq_mul, mul_one, measureReal_def, Real.volume_Icc]
  have hle : -((2 * δ)⁻¹) ≤ (2 * δ)⁻¹ := by linarith [inv_pos.mpr (by positivity : 0 < 2 * δ)]
  rw [ENNReal.toReal_ofReal (sub_nonneg.mpr hle)]
  field_simp [hδ.ne']; ring

/-- Non-vacuous `r = 1, h = 1` witness check for
`Papers.«arxiv-2608.18356».mixedMomentIntervalCount_eq_integral_pair` on a singleton `{x}` at
`n = 0`:
both `[-Δ, Δ]` bounds hold tightly. -/
theorem mixedMomentIntervalCount_one_one_witness (θ : ℝ) (x : ℤ) (I₂ : Finset ℤ)
    {δ : ℝ} (hδ : 0 < δ) :
    (4 / Real.pi ^ 2) * (δ *
        ∫ α in Set.Icc (-((2 * δ)⁻¹)) ((2 * δ)⁻¹),
          ∫ β in Set.pi Set.univ (fun _ : Fin 0 ↦ Set.Icc (0 : ℝ) 1),
            ‖mixedExpPoly θ 0 {x} α β‖ ^ (2 * 1) *
              ‖mixedExpPoly θ 0 I₂ α β‖ ^ (2 * (1 - 1))) ≤
      (mixedMomentIntervalCount θ 1 1 0 {x} I₂ δ 0 : ℝ) ∧
    (mixedMomentIntervalCount θ 1 1 0 {x} I₂ δ 0 : ℝ) ≤
      (Real.pi ^ 2 / 2) * (δ *
        ∫ α in Set.Icc (-((2 * δ)⁻¹)) ((2 * δ)⁻¹),
          ∫ β in Set.pi Set.univ (fun _ : Fin 0 ↦ Set.Icc (0 : ℝ) 1),
            ‖mixedExpPoly θ 0 {x} α β‖ ^ (2 * 1) *
              ‖mixedExpPoly θ 0 I₂ α β‖ ^ (2 * (1 - 1))) :=
  mixedMomentIntervalCount_eq_integral_pair θ (le_refl 1) {x} I₂ hδ

end Papers.arxiv_2608_18356
