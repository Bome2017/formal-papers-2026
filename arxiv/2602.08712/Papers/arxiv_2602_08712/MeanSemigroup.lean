module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rinaldo B. Schinazi, "How far from the edge
   need a population be to survive? A probability model", arXiv:2602.08712,
   https://arxiv.org/abs/2602.08712. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Papers.arxiv_2602_08712.LiggettMatrix
public import Papers.arxiv_2602_08712.RenewalSimplex

import Mathlib.SetTheory.Cardinal.ENNReal

/-!
# Continuous-Time Multi-Type Mean Matrix Semigroup Identity

This module proves under standard Lean axioms that when individuals in the finite box
`I_N = {-N, ..., N}` are typed by their distance `|x| ∈ {0, 1, ..., N}` from the origin, the
expected distance-type population vector at time `t ≥ 0` under `brwMeasure` is governed by the
continuous-time matrix exponential semigroup `M_N(t) = \exp(t A_N(\lambda))`
(`Papers.«arxiv-2602.08712».liggettMeanMatrix`), building on the distance-type slices and
renewal-simplex expectations in `Papers.«arxiv-2602.08712».RenewalSimplex`.

## Main declarations

* `Papers.«arxiv-2602.08712».dirLists`,
  `Papers.«arxiv-2602.08712».sum_dirLists_dirStaysIn_eq_liggettAdjMatrix_pow`: finset of length-`n`
  direction words and identification of confined walk counts with powers `C_N^n` of the folded
  adjacency matrix.
* `Papers.«arxiv-2602.08712».liggettAdjMatrix_pow_nonneg`,
  `Papers.«arxiv-2602.08712».liggettAdjMatrix_pow_le_two_pow`,
  `Papers.«arxiv-2602.08712».liggettMeanMatrix_apply_eq_tsum`,
  `Papers.«arxiv-2602.08712».liggettMeanMatrix_nonneg`: entrywise power-series expansion and
  nonnegativity of `M_N(t) = \exp(t A_N(\lambda))`.
* `Papers.«arxiv-2602.08712».measurable_coe_encard_typeAliveParticles`,
  `Papers.«arxiv-2602.08712».measurable_coe_encard_totalAliveParticles`,
  `Papers.«arxiv-2602.08712».lintegral_encard_totalAliveParticles_lt_top`,
  `Papers.«arxiv-2602.08712».ae_finite_totalAliveParticles_boxSet`: measurability, finite
  extended expectation, and almost-sure finiteness of alive populations in `I_N`.
* `Papers.«arxiv-2602.08712».integrable_typePopCount`,
  `Papers.«arxiv-2602.08712».integrable_boxPopCount`,
  `Papers.«arxiv-2602.08712».ofReal_integral_typePopCount_eq_lintegral_encard`,
  `Papers.«arxiv-2602.08712».integral_typePopCount_eq_vecMul_liggettMeanMatrix`,
  `Papers.«arxiv-2602.08712».integral_typePopCount_single_eq_liggettMeanMatrix`,
  `Papers.«arxiv-2602.08712».integral_boxPopCount_eq_sum_vecMul_liggettMeanMatrix`: Bochner
  integrability of type and total box population counts and exact matrix-exponential mean
  identities.

## Source correspondence

* Section 4.3 (`main_15.tex`, lines 117–129): distance-from-origin multi-type representation of the
  branching random walk on `I_N = \{-N, \dots, N\}`, identifying the expected number of type-`k`
  individuals alive at time `t` from a single type-`j` ancestor with the `(j, k)` entry of
  `M_N(t) = \exp(A_N t)`.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Matrix Interval

namespace Papers.arxiv_2602_08712

/-! ### 1. Walk Counting via `liggettAdjMatrix` and Power-Series Expansion of `liggettMeanMatrix` -/

/-- Finset of all spatial direction sequences of exact length `n`. -/
def dirLists : ℕ → Finset (List Bool)
  | 0 => {[]}
  | n + 1 => ((dirLists n).image (false :: ·)) ∪ ((dirLists n).image (true :: ·))

private lemma disjoint_dirLists_image (n : ℕ) :
    Disjoint ((dirLists n).image (false :: ·)) ((dirLists n).image (true :: ·)) :=
  Finset.disjoint_left.mpr fun _ h1 h2 ↦ by
    rcases Finset.mem_image.mp h1 with ⟨_, _, rfl⟩
    rcases Finset.mem_image.mp h2 with ⟨_, _, h⟩
    exact Bool.false_ne_true (List.cons.inj h).1.symm

/-- Base case `dirLists 0 = {[]}`. -/
@[simp]
theorem dirLists_zero : dirLists 0 = {[]} := rfl

/-- Membership characterization for `dirLists n`. -/
@[simp, grind =]
theorem mem_dirLists_iff {n : ℕ} {ds : List Bool} :
    ds ∈ dirLists n ↔ ds.length = n := by
  induction n generalizing ds with
  | zero => simp [dirLists]
  | succ n ih =>
    rw [dirLists, Finset.mem_union, Finset.mem_image, Finset.mem_image]
    constructor
    · rintro (⟨ds', hds', rfl⟩ | ⟨ds', hds', rfl⟩) <;> simp [ih.mp hds']
    · intro hlen
      cases ds with
      | nil => simp at hlen
      | cons d ds' =>
        have hlen' : ds'.length = n := by simpa using hlen
        cases d
        · exact Or.inl ⟨ds', ih.mpr hlen', rfl⟩
        · exact Or.inr ⟨ds', ih.mpr hlen', rfl⟩

/-- `dirLists n` has cardinality `2 ^ n`. -/
@[simp]
theorem card_dirLists (n : ℕ) : (dirLists n).card = 2 ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [dirLists, Finset.card_union_of_disjoint (disjoint_dirLists_image n),
      Finset.card_image_of_injective _ (fun _ _ h ↦ (List.cons.inj h).2),
      Finset.card_image_of_injective _ (fun _ _ h ↦ (List.cons.inj h).2), ih, pow_succ']
    ring

/-- Splitting a sum over `dirLists (n + 1)` into leftward and rightward first steps. -/
theorem sum_dirLists_succ {M : Type*} [AddCommMonoid M] (n : ℕ) (f : List Bool → M) :
    ∑ ds ∈ dirLists (n + 1), f ds =
      (∑ ds ∈ dirLists n, f (false :: ds)) + ∑ ds ∈ dirLists n, f (true :: ds) := by
  rw [dirLists, Finset.sum_union (disjoint_dirLists_image n),
    Finset.sum_image (fun _ _ _ _ h ↦ (List.cons.inj h).2),
    Finset.sum_image (fun _ _ _ _ h ↦ (List.cons.inj h).2)]

/-- Number of length-`n` direction walks starting at `x₀ ∈ boxSet N` that remain inside
`boxSet N` and end at distance `k` equals the `(j, k)` entry of `liggettAdjMatrix N ^ n`. -/
theorem sum_dirLists_dirStaysIn_eq_liggettAdjMatrix_pow {N : ℕ} {x₀ : ℤ}
    (hx₀ : x₀ ∈ boxSet N) (n : ℕ) (k : Fin (N + 1)) :
    (∑ ds ∈ dirLists n,
      {ds' : List Bool | dirStaysIn (boxSet N) x₀ ds' ∧ (dirWalkPos x₀ ds').natAbs = k.1}.indicator
        (fun _ ↦ (1 : ℝ)) ds) =
      (liggettAdjMatrix N ^ n)
        ⟨x₀.natAbs, Nat.lt_succ_of_le (mem_boxSet_iff_natAbs_le.mp hx₀)⟩ k := by
  classical
  induction n generalizing x₀ with
  | zero =>
    rw [dirLists_zero, Finset.sum_singleton, pow_zero, Matrix.one_apply, Set.indicator_apply]
    simp [hx₀, Fin.ext_iff]
  | succ n ih =>
    rw [sum_dirLists_succ]
    have hbranch (b : Bool) :
        (∑ ds ∈ dirLists n,
          {ds' : List Bool |
            dirStaysIn (boxSet N) x₀ ds' ∧ (dirWalkPos x₀ ds').natAbs = k.1}.indicator
            (fun _ ↦ (1 : ℝ)) (b :: ds)) =
          if hb : (x₀ + dirStep b).natAbs ≤ N then
            (liggettAdjMatrix N ^ n) ⟨(x₀ + dirStep b).natAbs, Nat.lt_succ_of_le hb⟩ k
          else 0 := by
      split_ifs with hb
      · have hxb : x₀ + dirStep b ∈ boxSet N := mem_boxSet_iff_natAbs_le.mpr hb
        rw [← ih hxb]
        refine Finset.sum_congr rfl fun ds _ ↦ ?_
        simp only [Set.indicator_apply, Set.mem_ofPred_eq, dirStaysIn_cons, dirWalkPos_cons,
          hx₀, true_and]
      · refine Finset.sum_eq_zero fun ds _ ↦ Set.indicator_of_notMem ?_ _
        rintro ⟨hstay, _⟩
        exact hb (mem_boxSet_iff_natAbs_le.mp (dirStaysIn_head_mem (Set.mem_ofPred_eq.mp hstay).2))
    have hL := hbranch false
    have hR := hbranch true
    rw [dirStep_false] at hL; rw [dirStep_true] at hR
    have hL' : (∑ ds ∈ dirLists n,
        {ds' : List Bool |
          dirStaysIn (boxSet N) x₀ ds' ∧ (dirWalkPos x₀ ds').natAbs = k.1}.indicator
          (fun _ ↦ (1 : ℝ)) (false :: ds)) =
        if h1 : (x₀ - 1).natAbs ≤ N then
          (liggettAdjMatrix N ^ n) ⟨(x₀ - 1).natAbs, Nat.lt_succ_of_le h1⟩ k
        else 0 := by
      simpa only [show x₀ + (-1 : ℤ) = x₀ - 1 by ring] using hL
    rw [hL', hR,
      liggettAdjMatrix_mulVec_natAbs N (fun j ↦ (liggettAdjMatrix N ^ n) j k)
        (mem_boxSet_iff_natAbs_le.mp hx₀),
      Matrix.mulVec, dotProduct, pow_succ', Matrix.mul_apply]

/-- Every entry of `liggettAdjMatrix N ^ n` is nonnegative. -/
theorem liggettAdjMatrix_pow_nonneg (N n : ℕ) (j k : Fin (N + 1)) :
    0 ≤ (liggettAdjMatrix N ^ n) j k := by
  have hx₀ : (j.1 : ℤ) ∈ boxSet N := by
    rw [mem_boxSet_iff_natAbs_le, Int.natAbs_natCast]; exact Nat.le_of_lt_succ j.2
  have hfin : (⟨((j.1 : ℤ)).natAbs,
      Nat.lt_succ_of_le (mem_boxSet_iff_natAbs_le.mp hx₀)⟩ : Fin (N + 1)) = j := by ext; simp
  rw [← hfin, ← sum_dirLists_dirStaysIn_eq_liggettAdjMatrix_pow hx₀ n k]
  exact Finset.sum_nonneg fun ds _ ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) ds

/-- Every entry of `liggettAdjMatrix N ^ n` is bounded above by `2 ^ n`. -/
theorem liggettAdjMatrix_pow_le_two_pow (N n : ℕ) (j k : Fin (N + 1)) :
    (liggettAdjMatrix N ^ n) j k ≤ (2 : ℝ) ^ n := by
  have hx₀ : (j.1 : ℤ) ∈ boxSet N := by
    rw [mem_boxSet_iff_natAbs_le, Int.natAbs_natCast]; exact Nat.le_of_lt_succ j.2
  have hfin : (⟨((j.1 : ℤ)).natAbs,
      Nat.lt_succ_of_le (mem_boxSet_iff_natAbs_le.mp hx₀)⟩ : Fin (N + 1)) = j := by ext; simp
  rw [← hfin, ← sum_dirLists_dirStaysIn_eq_liggettAdjMatrix_pow hx₀ n k]
  calc
    (∑ ds ∈ dirLists n,
        {ds' : List Bool |
          dirStaysIn (boxSet N) (j.1 : ℤ) ds' ∧ (dirWalkPos (j.1 : ℤ) ds').natAbs = k.1}.indicator
          (fun _ ↦ (1 : ℝ)) ds)
        ≤ ∑ _ ∈ dirLists n, (1 : ℝ) :=
          Finset.sum_le_sum fun ds _ ↦
            Set.indicator_le' (fun _ _ ↦ le_rfl) (fun _ _ ↦ zero_le_one) ds
    _ = (2 : ℝ) ^ n := by simp

/-- Power-series expansion of the `(j, k)` entry of `liggettMeanMatrix N lam t`. -/
theorem liggettMeanMatrix_apply_eq_tsum (N : ℕ) (lam t : ℝ) (j k : Fin (N + 1)) :
    liggettMeanMatrix N lam t j k =
      ∑' n : ℕ, Real.exp (-t) * ((t * lam) ^ n / n.factorial) * (liggettAdjMatrix N ^ n) j k := by
  let A : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ := (t * lam) • liggettAdjMatrix N
  let f : ℕ → Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ := fun n ↦ (n.factorial : ℝ)⁻¹ • A ^ n
  have hcoord_sum (r c : Fin (N + 1)) : Summable fun n : ℕ ↦ f n r c := by
    refine Summable.of_norm_bounded (g := fun n : ℕ ↦ (2 * |t * lam|) ^ n / n.factorial)
      (Real.summable_pow_div_factorial _) fun n ↦ ?_
    have hpow : f n r c = (t * lam) ^ n / n.factorial * (liggettAdjMatrix N ^ n) r c := by
      dsimp [f, A]; simp only [smul_pow, Matrix.smul_apply, smul_eq_mul]; ring
    rw [hpow, Real.norm_eq_abs, abs_mul, abs_div, abs_pow,
      abs_of_nonneg (a := (n.factorial : ℝ)) (Nat.cast_nonneg n.factorial),
      abs_of_nonneg (a := (liggettAdjMatrix N ^ n) r c) (liggettAdjMatrix_pow_nonneg N n r c)]
    calc
      |t * lam| ^ n / (n.factorial : ℝ) * (liggettAdjMatrix N ^ n) r c
          ≤ |t * lam| ^ n / (n.factorial : ℝ) * (2 : ℝ) ^ n := by
            gcongr; exact liggettAdjMatrix_pow_le_two_pow N n r c
      _ = (2 * |t * lam|) ^ n / n.factorial := by rw [mul_pow]; ring
  have hpi_sum : Summable fun n (r c : Fin (N + 1)) ↦ f n r c :=
    Pi.summable.mpr fun r ↦ Pi.summable.mpr fun c ↦ hcoord_sum r c
  let e : (Fin (N + 1) → Fin (N + 1) → ℝ) ≃+
      Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ :=
    { toFun := Matrix.of, invFun := fun M ↦ M, left_inv := fun _ ↦ rfl,
      right_inv := fun _ ↦ rfl, map_add' := fun _ _ ↦ rfl }
  have hf_hasSum : HasSum f (NormedSpace.exp A) := by
    have h1 : HasSum f (∑' n : ℕ, f n) :=
      (hpi_sum.hasSum.map e (Continuous.matrixOf continuous_id)).summable.hasSum
    have hexp : NormedSpace.exp A = ∑' n : ℕ, f n :=
      congr_fun (NormedSpace.exp_eq_tsum ℝ) A
    rwa [← hexp] at h1
  let eval_hom : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ →+ ℝ :=
    { toFun := fun M ↦ M j k, map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
  have hjk_sum : NormedSpace.exp A j k = ∑' n : ℕ, f n j k :=
    (hf_hasSum.map eval_hom (continuous_id.matrix_elem j k)).tsum_eq.symm
  rw [liggettMeanMatrix_eq_exp_neg_smul, Matrix.smul_apply, smul_eq_mul, hjk_sum, ← tsum_mul_left]
  refine tsum_congr fun n ↦ ?_
  dsimp [f, A]; simp only [smul_pow, Matrix.smul_apply, smul_eq_mul]; ring

/-- Every entry of `liggettMeanMatrix N lam t` is nonnegative when `0 ≤ lam` and `0 ≤ t`. -/
theorem liggettMeanMatrix_nonneg (N : ℕ) {lam t : ℝ} (hlam : 0 ≤ lam) (ht : 0 ≤ t)
    (j k : Fin (N + 1)) : 0 ≤ liggettMeanMatrix N lam t j k := by
  rw [liggettMeanMatrix_apply_eq_tsum]
  refine tsum_nonneg fun n ↦ ?_
  have htl : 0 ≤ t * lam := mul_nonneg ht hlam
  have hexp : 0 ≤ Real.exp (-t) := (Real.exp_pos _).le
  have hpow : 0 ≤ (liggettAdjMatrix N ^ n) j k := liggettAdjMatrix_pow_nonneg N n j k
  positivity

/-! ### 2. Measurability, Integrability, and Mean Semigroup Identity under `brwMeasure` -/

private lemma coe_encard_eq_tsum {α : Type*} (s : Set α) :
    (s.encard : ℝ≥0∞) = ∑' a : α, s.indicator (fun _ ↦ (1 : ℝ≥0∞)) a := by
  classical
  by_cases hs : s.Finite
  · rw [hs.encard_eq_coe_toFinset_card, ENat.toENNReal_coe]
    have hsupp : ∀ a : α, a ∉ hs.toFinset → s.indicator (fun _ ↦ (1 : ℝ≥0∞)) a = 0 := fun a ha ↦
      Set.indicator_of_notMem (by rwa [Set.Finite.mem_toFinset] at ha) _
    rw [tsum_eq_sum hsupp]
    calc
      (hs.toFinset.card : ℝ≥0∞) = ∑ _ ∈ hs.toFinset, (1 : ℝ≥0∞) := by simp
      _ = ∑ a ∈ hs.toFinset, s.indicator (fun _ ↦ (1 : ℝ≥0∞)) a :=
        Finset.sum_congr rfl fun a ha ↦
          (Set.indicator_of_mem (hs.mem_toFinset.mp ha) (fun _ ↦ (1 : ℝ≥0∞))).symm
  · have hinf : s.Infinite := hs
    rw [hinf.encard_eq, ENat.toENNReal_top]
    refine (eq_top_iff.mpr (le_of_forall_lt_imp_le_of_dense fun c hc ↦ ?_)).symm
    obtain ⟨n, hn⟩ := ENNReal.exists_nat_gt hc.ne
    obtain ⟨t, ht_sub, ht_card⟩ := hinf.exists_subset_card_eq n
    have hle : (n : ℝ≥0∞) ≤ ∑' a : α, s.indicator (fun _ ↦ (1 : ℝ≥0∞)) a := by
      calc
        (n : ℝ≥0∞) = ∑ _ ∈ t, (1 : ℝ≥0∞) := by simp [ht_card]
        _ = ∑ a ∈ t, s.indicator (fun _ ↦ (1 : ℝ≥0∞)) a :=
          Finset.sum_congr rfl fun a ha ↦
            (Set.indicator_of_mem (ht_sub ha) (fun _ ↦ (1 : ℝ≥0∞))).symm
        _ ≤ ∑' a : α, s.indicator (fun _ ↦ (1 : ℝ≥0∞)) a := sum_le_tsum t
    exact hn.le.trans hle

/-- Measurability of the extended distance-type population count
`ω ↦ (typeAliveParticles ...).encard` viewed in `ℝ≥0∞`. -/
@[fun_prop]
theorem measurable_coe_encard_typeAliveParticles (η₀ : ℤ →₀ ℕ) (N : ℕ) (lam t : ℝ)
    (k : Fin (N + 1)) :
    Measurable fun ω : BrwSample ↦ ((typeAliveParticles η₀ N lam t k ω).encard : ℝ≥0∞) := by
  classical
  have heq : (fun ω : BrwSample ↦ ((typeAliveParticles η₀ N lam t k ω).encard : ℝ≥0∞)) =
      fun ω ↦ ∑' q : InitParticle × List BrwStep,
        (typeAliveParticles η₀ N lam t k ω).indicator (fun _ ↦ (1 : ℝ≥0∞)) q :=
    funext fun ω ↦ coe_encard_eq_tsum (typeAliveParticles η₀ N lam t k ω)
  rw [heq]
  refine Measurable.tsum fun q ↦ ?_
  have hset : MeasurableSet {ω : BrwSample | q ∈ typeAliveParticles η₀ N lam t k ω} := by
    have hsub : {ω : BrwSample | q ∈ typeAliveParticles η₀ N lam t k ω} =
        {ω : BrwSample | q.1.2 < η₀ q.1.1 ∧ (walkPos q.1.1 q.2).natAbs = k.1} ∩
          ((fun ω : BrwSample ↦ ω q.1) ⁻¹'
            {τ : SingleTreeSample | isAliveTreeAt (boxSet N) lam t τ q.1.1 q.2}) := by
      ext ω; simp only [Set.mem_ofPred_eq, mem_typeAliveParticles_iff, Set.mem_inter_iff,
        Set.mem_preimage]; tauto
    rw [hsub]
    exact (MeasurableSet.const _).inter
      ((measurableSet_isAliveTreeAt (boxSet N) lam t q.1.1 q.2).preimage (measurable_pi_apply q.1))
  have hterm : (fun ω : BrwSample ↦
      (typeAliveParticles η₀ N lam t k ω).indicator (fun _ ↦ (1 : ℝ≥0∞)) q) =
      {ω : BrwSample | q ∈ typeAliveParticles η₀ N lam t k ω}.indicator (fun _ ↦ (1 : ℝ≥0∞)) := by
    ext ω
    rw [Set.indicator_apply, Set.indicator_apply]
    simp only [Set.mem_ofPred_eq]
  rw [hterm]
  exact measurable_const.indicator hset

/-- Measurability of the extended total population count on `boxSet N` viewed in `ℝ≥0∞`. -/
@[fun_prop]
theorem measurable_coe_encard_totalAliveParticles (η₀ : ℤ →₀ ℕ) (N : ℕ) (lam t : ℝ) :
    Measurable fun ω : BrwSample ↦
      ((totalAliveParticles η₀ (boxSet N) lam t ω).encard : ℝ≥0∞) := by
  classical
  have heq : (fun ω : BrwSample ↦
      ((totalAliveParticles η₀ (boxSet N) lam t ω).encard : ℝ≥0∞)) =
      fun ω ↦ ∑' q : InitParticle × List BrwStep,
        (totalAliveParticles η₀ (boxSet N) lam t ω).indicator (fun _ ↦ (1 : ℝ≥0∞)) q :=
    funext fun ω ↦ coe_encard_eq_tsum (totalAliveParticles η₀ (boxSet N) lam t ω)
  rw [heq]
  refine Measurable.tsum fun q ↦ ?_
  have hterm : (fun ω : BrwSample ↦
      (totalAliveParticles η₀ (boxSet N) lam t ω).indicator (fun _ ↦ (1 : ℝ≥0∞)) q) =
      {ω : BrwSample | q ∈ totalAliveParticles η₀ (boxSet N) lam t ω}.indicator
        (fun _ ↦ (1 : ℝ≥0∞)) := by
    ext ω
    rw [Set.indicator_apply, Set.indicator_apply]
    simp only [Set.mem_ofPred_eq]
  rw [hterm]
  exact measurable_const.indicator (measurableSet_mem_totalAliveParticles η₀ (boxSet N) lam t q)

private instance (N : ℕ) (x : ℤ) : Decidable (x ∈ boxSet N) :=
  decidable_of_iff (x ∈ boxFinset N) (by simp)

private lemma lintegral_singleTree_typeAlive {N : ℕ} (x₀ : ℤ) {lam t : ℝ} (hlam : 0 ≤ lam)
    (ht : 0 ≤ t) (k : Fin (N + 1)) :
    (∫⁻ τ : SingleTreeSample,
      ∑' u : List BrwStep,
        {u' : List BrwStep |
          (walkPos x₀ u').natAbs = k.1 ∧ isAliveTreeAt (boxSet N) lam t τ x₀ u'}.indicator
          (fun _ ↦ (1 : ℝ≥0∞)) u ∂singleTreeMeasure) =
      if hx₀ : x₀ ∈ boxSet N then
        ENNReal.ofReal (liggettMeanMatrix N lam t
          ⟨x₀.natAbs, Nat.lt_succ_of_le (mem_boxSet_iff_natAbs_le.mp hx₀)⟩ k)
      else 0 := by
  classical
  have hdecomp (τ : SingleTreeSample) :
      (∑' u : List BrwStep,
        {u' : List BrwStep |
          (walkPos x₀ u').natAbs = k.1 ∧ isAliveTreeAt (boxSet N) lam t τ x₀ u'}.indicator
          (fun _ ↦ (1 : ℝ≥0∞)) u) =
      ∑' n : ℕ, ∑ ds ∈ dirLists n,
        {ds' : List Bool | (dirWalkPos x₀ ds').natAbs = k.1}.indicator
          (fun _ ↦ (1 : ℝ≥0∞)) ds * dirAliveCount (boxSet N) lam t τ x₀ ds := by
    have hstep1 :
        (∑' u : List BrwStep,
          {u' : List BrwStep |
            (walkPos x₀ u').natAbs = k.1 ∧ isAliveTreeAt (boxSet N) lam t τ x₀ u'}.indicator
            (fun _ ↦ (1 : ℝ≥0∞)) u) =
        ∑' n : ℕ, ∑' u : List BrwStep,
          {u' : List BrwStep | u'.length = n ∧ (walkPos x₀ u').natAbs = k.1 ∧
            isAliveTreeAt (boxSet N) lam t τ x₀ u'}.indicator (fun _ ↦ (1 : ℝ≥0∞)) u := by
      rw [tsum_comm]
      refine tsum_congr fun u ↦ ?_
      by_cases hu : (walkPos x₀ u).natAbs = k.1 ∧ isAliveTreeAt (boxSet N) lam t τ x₀ u
      · rw [Set.indicator_of_mem
          (s := {u' : List BrwStep |
            (walkPos x₀ u').natAbs = k.1 ∧ isAliveTreeAt (boxSet N) lam t τ x₀ u'})
          (Set.mem_ofPred_eq.mpr hu)]
        symm
        rw [tsum_eq_sum (s := {u.length}), Finset.sum_singleton]
        · exact Set.indicator_of_mem (Set.mem_ofPred_eq.mpr ⟨rfl, hu⟩) _
        · intro n hn
          exact Set.indicator_of_notMem
            (fun h ↦ hn (Finset.mem_singleton.mpr (Set.mem_ofPred_eq.mp h).1.symm)) _
      · rw [Set.indicator_of_notMem
          (s := {u' : List BrwStep |
            (walkPos x₀ u').natAbs = k.1 ∧ isAliveTreeAt (boxSet N) lam t τ x₀ u'})
          (mt Set.mem_ofPred_eq.mp hu)]
        refine (tsum_eq_zero_iff (f := fun n : ℕ ↦
          {u' : List BrwStep | u'.length = n ∧ (walkPos x₀ u').natAbs = k.1 ∧
            isAliveTreeAt (boxSet N) lam t τ x₀ u'}.indicator (fun _ ↦ (1 : ℝ≥0∞)) u) |>.mpr
          fun n ↦ Set.indicator_of_notMem ?_ (fun _ ↦ (1 : ℝ≥0∞))).symm
        exact fun h ↦ hu (Set.mem_ofPred_eq.mp h).2
    rw [hstep1]
    refine tsum_congr fun n ↦ ?_
    have hinner (ds : List Bool) :
        {ds' : List Bool | (dirWalkPos x₀ ds').natAbs = k.1}.indicator
            (fun _ ↦ (1 : ℝ≥0∞)) ds * dirAliveCount (boxSet N) lam t τ x₀ ds =
          ∑' u : List BrwStep,
            {u' : List BrwStep | u'.map Prod.fst = ds ∧ (walkPos x₀ u').natAbs = k.1 ∧
              isAliveTreeAt (boxSet N) lam t τ x₀ u'}.indicator (fun _ ↦ (1 : ℝ≥0∞)) u := by
      rw [dirAliveCount_def, ← ENNReal.tsum_mul_left]
      refine tsum_congr fun u ↦ ?_
      by_cases hmap : u.map Prod.fst = ds <;>
        by_cases hk : (dirWalkPos x₀ ds).natAbs = k.1 <;>
        by_cases ha : isAliveTreeAt (boxSet N) lam t τ x₀ u <;>
        simp [hmap, hk, ha, walkPos_eq_dirWalkPos]
    simp_rw [hinner]
    rw [← Summable.tsum_finsetSum (fun _ _ ↦ CompleteLattice.summable)]
    refine tsum_congr fun u ↦ ?_
    by_cases hlen : u.length = n
    · have hmem : u.map Prod.fst ∈ dirLists n := by
        rw [mem_dirLists_iff, List.length_map, hlen]
      rw [Finset.sum_eq_single (u.map Prod.fst)]
      · simp [Set.indicator_apply, hlen]
      · intro ds _ hds
        exact Set.indicator_of_notMem (fun h ↦ hds (Set.mem_ofPred_eq.mp h).1.symm) _
      · intro hnot; exact absurd hmem hnot
    · have hlen_map : (u.map Prod.fst).length ≠ n := by simp [hlen]
      rw [Set.indicator_of_notMem (fun h ↦ hlen (Set.mem_ofPred_eq.mp h).1)]
      refine (Finset.sum_eq_zero fun ds hds ↦ Set.indicator_of_notMem (fun h ↦ ?_) _).symm
      rw [mem_dirLists_iff] at hds
      exact hlen_map ((Set.mem_ofPred_eq.mp h).1 ▸ hds)
  simp_rw [hdecomp]
  have hmeas_ds (ds : List Bool) :
      Measurable fun τ : SingleTreeSample ↦
        {ds' : List Bool | (dirWalkPos x₀ ds').natAbs = k.1}.indicator
          (fun _ ↦ (1 : ℝ≥0∞)) ds * dirAliveCount (boxSet N) lam t τ x₀ ds :=
    measurable_const.mul (measurable_dirAliveCount (boxSet N) lam t x₀ ds)
  rw [lintegral_tsum fun n ↦ (Finset.measurable_fun_sum _ fun ds _ ↦ hmeas_ds ds).aemeasurable]
  have hn_eval (n : ℕ) :
      (∫⁻ τ, ∑ ds ∈ dirLists n,
        {ds' : List Bool | (dirWalkPos x₀ ds').natAbs = k.1}.indicator
          (fun _ ↦ (1 : ℝ≥0∞)) ds * dirAliveCount (boxSet N) lam t τ x₀ ds ∂singleTreeMeasure) =
      ∑ ds ∈ dirLists n,
        {ds' : List Bool |
          dirStaysIn (boxSet N) x₀ ds' ∧ (dirWalkPos x₀ ds').natAbs = k.1}.indicator
          (fun _ ↦ ENNReal.ofReal (Real.exp (-t) * (lam * t) ^ n / n.factorial)) ds := by
    rw [lintegral_finsetSum _ fun ds _ ↦ hmeas_ds ds]
    refine Finset.sum_congr rfl fun ds hds ↦ ?_
    rw [lintegral_const_mul _ (measurable_dirAliveCount (boxSet N) lam t x₀ ds),
      lintegral_dirAliveCount (boxSet N) x₀ ds hlam ht]
    have hlen : ds.length = n := mem_dirLists_iff.mp hds
    simp only [Set.indicator_apply, Set.mem_ofPred_eq, hlen]
    split_ifs <;> simp_all
  simp_rw [hn_eval]
  split_ifs with hx₀
  · rw [liggettMeanMatrix_apply_eq_tsum]
    have hterm_n (n : ℕ) :
        (∑ ds ∈ dirLists n,
          {ds' : List Bool |
            dirStaysIn (boxSet N) x₀ ds' ∧ (dirWalkPos x₀ ds').natAbs = k.1}.indicator
            (fun _ ↦ ENNReal.ofReal (Real.exp (-t) * (lam * t) ^ n / n.factorial)) ds) =
        ENNReal.ofReal (Real.exp (-t) * ((t * lam) ^ n / n.factorial) *
          (liggettAdjMatrix N ^ n)
            ⟨x₀.natAbs, Nat.lt_succ_of_le (mem_boxSet_iff_natAbs_le.mp hx₀)⟩ k) := by
      have hfactor :
          (∑ ds ∈ dirLists n,
            {ds' : List Bool |
              dirStaysIn (boxSet N) x₀ ds' ∧ (dirWalkPos x₀ ds').natAbs = k.1}.indicator
              (fun _ ↦ ENNReal.ofReal (Real.exp (-t) * (lam * t) ^ n / n.factorial)) ds) =
          (∑ ds ∈ dirLists n,
            {ds' : List Bool |
              dirStaysIn (boxSet N) x₀ ds' ∧ (dirWalkPos x₀ ds').natAbs = k.1}.indicator
              (fun _ ↦ (1 : ℝ≥0∞)) ds) *
            ENNReal.ofReal (Real.exp (-t) * (lam * t) ^ n / n.factorial) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun ds _ ↦ ?_
        simp [Set.indicator_apply]
      have hsum_real :
          (∑ ds ∈ dirLists n,
            {ds' : List Bool |
              dirStaysIn (boxSet N) x₀ ds' ∧ (dirWalkPos x₀ ds').natAbs = k.1}.indicator
              (fun _ ↦ (1 : ℝ≥0∞)) ds) =
          ENNReal.ofReal (∑ ds ∈ dirLists n,
            {ds' : List Bool |
              dirStaysIn (boxSet N) x₀ ds' ∧ (dirWalkPos x₀ ds').natAbs = k.1}.indicator
              (fun _ ↦ (1 : ℝ)) ds) := by
        rw [ENNReal.ofReal_sum_of_nonneg
          (fun ds _ ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) ds)]
        refine Finset.sum_congr rfl fun ds _ ↦ ?_
        simp only [Set.indicator_apply, Set.mem_ofPred_eq]
        split_ifs <;> simp
      rw [hfactor, hsum_real, sum_dirLists_dirStaysIn_eq_liggettAdjMatrix_pow hx₀ n k,
        ← ENNReal.ofReal_mul (liggettAdjMatrix_pow_nonneg N n _ _)]
      congr 1; ring
    simp_rw [hterm_n]
    let c : ℕ → ℝ := fun n ↦
      Real.exp (-t) * ((t * lam) ^ n / n.factorial) *
        (liggettAdjMatrix N ^ n)
          ⟨x₀.natAbs, Nat.lt_succ_of_le (mem_boxSet_iff_natAbs_le.mp hx₀)⟩ k
    have hc_nn (n : ℕ) : 0 ≤ c n := by
      dsimp [c]
      have hexp : 0 ≤ Real.exp (-t) := (Real.exp_pos _).le
      have htl : 0 ≤ t * lam := mul_nonneg ht hlam
      have hpow : 0 ≤ (liggettAdjMatrix N ^ n)
          ⟨x₀.natAbs, Nat.lt_succ_of_le (mem_boxSet_iff_natAbs_le.mp hx₀)⟩ k :=
        liggettAdjMatrix_pow_nonneg N n _ k
      positivity
    have hc_sum : Summable c := by
      refine Summable.of_nonneg_of_le hc_nn (fun n ↦ ?_)
        ((Real.summable_pow_div_factorial (2 * (t * lam))).mul_left (Real.exp (-t)))
      dsimp [c]
      have hexp : 0 ≤ Real.exp (-t) := (Real.exp_pos _).le
      have htl : 0 ≤ t * lam := mul_nonneg ht hlam
      calc
        Real.exp (-t) * ((t * lam) ^ n / n.factorial) * (liggettAdjMatrix N ^ n) _ k
            ≤ Real.exp (-t) * ((t * lam) ^ n / n.factorial) * (2 : ℝ) ^ n := by
              gcongr; exact liggettAdjMatrix_pow_le_two_pow N n _ k
        _ = Real.exp (-t) * ((2 * (t * lam)) ^ n / n.factorial) := by rw [mul_pow]; ring
    exact (ENNReal.ofReal_tsum_of_nonneg hc_nn hc_sum).symm
  · refine tsum_eq_zero_iff.mpr fun n ↦ Finset.sum_eq_zero fun ds _ ↦
      Set.indicator_of_notMem (fun h ↦ hx₀ (dirStaysIn_head_mem (Set.mem_ofPred_eq.mp h).1)) _

private lemma lintegral_encard_typeAliveParticles_eq (η₀ : ℤ →₀ ℕ) (N : ℕ) {lam t : ℝ}
    (hlam : 0 ≤ lam) (ht : 0 ≤ t) (k : Fin (N + 1)) :
    (∫⁻ ω : BrwSample,
      ((typeAliveParticles η₀ N lam t k ω).encard : ℝ≥0∞) ∂brwMeasure) =
      ENNReal.ofReal ((initTypeVec η₀ N ᵥ* liggettMeanMatrix N lam t) k) := by
  classical
  have hencard (ω : BrwSample) :
      ((typeAliveParticles η₀ N lam t k ω).encard : ℝ≥0∞) =
        ∑ p ∈ activeInitFinset η₀, ∑' u : List BrwStep,
          {u' : List BrwStep |
            (walkPos p.1 u').natAbs = k.1 ∧
              isAliveTreeAt (boxSet N) lam t (ω p) p.1 u'}.indicator
            (fun _ ↦ (1 : ℝ≥0∞)) u := by
    rw [coe_encard_eq_tsum, tsum_prod']
    have hsupp : ∀ p : InitParticle, p ∉ activeInitFinset η₀ →
        (∑' u : List BrwStep,
          (typeAliveParticles η₀ N lam t k ω).indicator (fun _ ↦ (1 : ℝ≥0∞)) (p, u)) = 0 := by
      intro p hp
      rw [mem_activeInitFinset_iff] at hp
      exact tsum_eq_zero_iff.mpr fun u ↦
        Set.indicator_of_notMem (fun h ↦ hp (mem_typeAliveParticles_iff.mp h).1) _
    rw [tsum_eq_sum hsupp]
    refine Finset.sum_congr rfl fun p hp ↦ tsum_congr fun u ↦ ?_
    rw [mem_activeInitFinset_iff] at hp
    simp [Set.indicator_apply, mem_typeAliveParticles_iff, hp]
  have hmeas_u (p : InitParticle) :
      Measurable fun ω : BrwSample ↦ ∑' u : List BrwStep,
        {u' : List BrwStep |
          (walkPos p.1 u').natAbs = k.1 ∧
            isAliveTreeAt (boxSet N) lam t (ω p) p.1 u'}.indicator
          (fun _ ↦ (1 : ℝ≥0∞)) u := by
    refine Measurable.tsum fun u ↦ ?_
    have hset : MeasurableSet {ω : BrwSample |
        (walkPos p.1 u).natAbs = k.1 ∧ isAliveTreeAt (boxSet N) lam t (ω p) p.1 u} :=
      (MeasurableSet.const _).inter
        ((measurableSet_isAliveTreeAt (boxSet N) lam t p.1 u).preimage (measurable_pi_apply p))
    have heq : (fun ω : BrwSample ↦
        {u' : List BrwStep | (walkPos p.1 u').natAbs = k.1 ∧
          isAliveTreeAt (boxSet N) lam t (ω p) p.1 u'}.indicator (fun _ ↦ (1 : ℝ≥0∞)) u) =
        {ω : BrwSample | (walkPos p.1 u).natAbs = k.1 ∧
          isAliveTreeAt (boxSet N) lam t (ω p) p.1 u}.indicator (fun _ ↦ (1 : ℝ≥0∞)) := by
      ext ω; simp [Set.indicator_apply]
    rw [heq]; exact measurable_const.indicator hset
  simp_rw [hencard]
  rw [lintegral_finsetSum _ fun p _ ↦ hmeas_u p]
  have hp_eval (p : InitParticle) :
      (∫⁻ ω : BrwSample, (∑' u : List BrwStep,
        {u' : List BrwStep | (walkPos p.1 u').natAbs = k.1 ∧
          isAliveTreeAt (boxSet N) lam t (ω p) p.1 u'}.indicator (fun _ ↦ (1 : ℝ≥0∞)) u)
        ∂brwMeasure) =
      if hx₀ : p.1 ∈ boxSet N then
        ENNReal.ofReal (liggettMeanMatrix N lam t
          ⟨p.1.natAbs, Nat.lt_succ_of_le (mem_boxSet_iff_natAbs_le.mp hx₀)⟩ k)
      else 0 := by
    have hmp := measurePreserving_eval_brwMeasure p
    let g : SingleTreeSample → ℝ≥0∞ := fun τ ↦ ∑' u : List BrwStep,
      {u' : List BrwStep | (walkPos p.1 u').natAbs = k.1 ∧
        isAliveTreeAt (boxSet N) lam t τ p.1 u'}.indicator (fun _ ↦ (1 : ℝ≥0∞)) u
    have hmeas_τ : Measurable g := by
      refine Measurable.tsum fun u ↦ ?_
      have hset : MeasurableSet {τ : SingleTreeSample |
          (walkPos p.1 u).natAbs = k.1 ∧ isAliveTreeAt (boxSet N) lam t τ p.1 u} :=
        (MeasurableSet.const _).inter (measurableSet_isAliveTreeAt (boxSet N) lam t p.1 u)
      have heq : (fun τ : SingleTreeSample ↦
          {u' : List BrwStep | (walkPos p.1 u').natAbs = k.1 ∧
            isAliveTreeAt (boxSet N) lam t τ p.1 u'}.indicator (fun _ ↦ (1 : ℝ≥0∞)) u) =
          {τ : SingleTreeSample | (walkPos p.1 u).natAbs = k.1 ∧
            isAliveTreeAt (boxSet N) lam t τ p.1 u}.indicator (fun _ ↦ (1 : ℝ≥0∞)) := by
        ext τ; simp [Set.indicator_apply]
      rw [heq]; exact measurable_const.indicator hset
    change (∫⁻ ω : BrwSample, g (ω p) ∂brwMeasure) = _
    rw [← lintegral_map hmeas_τ (measurable_pi_apply p), hmp.map_eq,
      lintegral_singleTree_typeAlive p.1 hlam ht k]
  simp_rw [hp_eval]
  let wSite : ℤ → ℝ := fun x ↦
    if hx : x ∈ boxSet N then
      liggettMeanMatrix N lam t
        ⟨x.natAbs, Nat.lt_succ_of_le (mem_boxSet_iff_natAbs_le.mp hx)⟩ k
    else 0
  have hwSite_nn (x : ℤ) : 0 ≤ wSite x := by
    dsimp [wSite]; split_ifs with hx
    · exact liggettMeanMatrix_nonneg N hlam ht _ k
    · exact le_rfl
  rw [show (∑ p ∈ activeInitFinset η₀,
      if hx : p.1 ∈ boxSet N then
        ENNReal.ofReal (liggettMeanMatrix N lam t
          ⟨p.1.natAbs, Nat.lt_succ_of_le (mem_boxSet_iff_natAbs_le.mp hx)⟩ k)
      else 0) =
      ∑ p ∈ activeInitFinset η₀, ENNReal.ofReal (wSite p.1) from
        Finset.sum_congr rfl fun p _ ↦ by
          dsimp [wSite]; split_ifs <;> simp [ENNReal.ofReal_zero],
    ← ENNReal.ofReal_sum_of_nonneg fun p _ ↦ hwSite_nn p.1]
  congr 1
  rw [activeInitFinset_def, Finset.sum_biUnion]
  swap
  · intro x _ y _ hxy
    refine Finset.disjoint_left.mpr fun p hpx hpy ↦ hxy ?_
    rcases Finset.mem_map.mp hpx with ⟨_, _, rfl⟩
    rcases Finset.mem_map.mp hpy with ⟨_, _, h⟩
    exact (Prod.mk.inj h).1.symm
  have hsum_sup :
      (∑ x ∈ η₀.support, ∑ p ∈ (Finset.range (η₀ x)).map
          ⟨fun m ↦ (x, m), fun _ _ h ↦ (Prod.mk.inj h).2⟩, wSite p.1) =
        ∑ x ∈ η₀.support, (η₀ x : ℝ) * wSite x := by
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [Finset.sum_map]
    change (∑ _ ∈ Finset.range (η₀ x), wSite x) = (η₀ x : ℝ) * wSite x
    simp [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hbox_eq : (∑ x ∈ η₀.support, (η₀ x : ℝ) * wSite x) =
      ∑ x ∈ boxFinset N, (η₀ x : ℝ) * wSite x := by
    have hs1 : (∑ x ∈ η₀.support, (η₀ x : ℝ) * wSite x) =
        ∑ x ∈ η₀.support ∩ boxFinset N, (η₀ x : ℝ) * wSite x := by
      refine (Finset.sum_subset Finset.inter_subset_left fun x hxs hx ↦ ?_).symm
      have hnot : x ∉ boxSet N := by
        rw [← coe_boxFinset, Finset.mem_coe]
        exact fun hm ↦ hx (Finset.mem_inter.mpr ⟨hxs, hm⟩)
      dsimp [wSite]
      simp [hnot]
    have hs2 : (∑ x ∈ boxFinset N, (η₀ x : ℝ) * wSite x) =
        ∑ x ∈ η₀.support ∩ boxFinset N, (η₀ x : ℝ) * wSite x := by
      refine (Finset.sum_subset Finset.inter_subset_right fun x hxb hx ↦ ?_).symm
      have h0 : η₀ x = 0 := Finsupp.notMem_support_iff.mp fun hs ↦
        hx (Finset.mem_inter.mpr ⟨hs, hxb⟩)
      simp [h0]
    exact hs1.trans hs2.symm
  rw [hsum_sup, hbox_eq, ← biUnion_typeSitesFinset N, Finset.sum_biUnion]
  swap
  · intro j _ j' _ hjj'
    exact pairwiseDisjoint_typeSitesFinset N (Set.mem_univ j) (Set.mem_univ j') hjj'
  rw [Matrix.vecMul, dotProduct]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [initTypeVec_def, Finset.sum_mul]
  refine Finset.sum_congr rfl fun x hx ↦ ?_
  have hx_mem : x ∈ boxSet N := by
    rw [← coe_boxFinset, Finset.mem_coe]
    exact (mem_typeSitesFinset_iff.mp hx).1
  have hj_eq : (⟨x.natAbs, Nat.lt_succ_of_le (mem_boxSet_iff_natAbs_le.mp hx_mem)⟩ :
      Fin (N + 1)) = j := Fin.ext (mem_typeSitesFinset_iff.mp hx).2
  dsimp [wSite]
  simp [hx_mem, hj_eq]

/-- Under `brwMeasure`, the extended total alive population in `boxSet N` at any time `t ≥ 0`
and birth rate `lam ≥ 0` has finite expectation. -/
theorem lintegral_encard_totalAliveParticles_lt_top (η₀ : ℤ →₀ ℕ) (N : ℕ) {lam t : ℝ}
    (hlam : 0 ≤ lam) (ht : 0 ≤ t) :
    (∫⁻ ω : BrwSample,
      ((totalAliveParticles η₀ (boxSet N) lam t ω).encard : ℝ≥0∞) ∂brwMeasure) < ⊤ := by
  have heq : (fun ω : BrwSample ↦
      ((totalAliveParticles η₀ (boxSet N) lam t ω).encard : ℝ≥0∞)) =
      fun ω ↦ ∑ k : Fin (N + 1), ((typeAliveParticles η₀ N lam t k ω).encard : ℝ≥0∞) := by
    ext ω
    rw [← sum_encard_typeAliveParticles η₀ N lam t ω]
    exact map_sum ENat.toENNRealRingHom _ _
  rw [heq, lintegral_finsetSum _ fun k _ ↦ measurable_coe_encard_typeAliveParticles η₀ N lam t k]
  simp_rw [lintegral_encard_typeAliveParticles_eq η₀ N hlam ht]
  exact ENNReal.sum_lt_top.mpr fun k _ ↦ ENNReal.ofReal_lt_top

/-- Under `brwMeasure`, for `0 ≤ lam` and `0 ≤ t`, the alive population `totalAliveParticles` on
`boxSet N` is almost surely finite. -/
theorem ae_finite_totalAliveParticles_boxSet (η₀ : ℤ →₀ ℕ) (N : ℕ) {lam t : ℝ}
    (hlam : 0 ≤ lam) (ht : 0 ≤ t) :
    ∀ᵐ ω ∂brwMeasure, (totalAliveParticles η₀ (boxSet N) lam t ω).Finite := by
  have hlt : ∀ᵐ ω ∂brwMeasure,
      ((totalAliveParticles η₀ (boxSet N) lam t ω).encard : ℝ≥0∞) < ⊤ :=
    ae_lt_top (measurable_coe_encard_totalAliveParticles η₀ N lam t)
      (lintegral_encard_totalAliveParticles_lt_top η₀ N hlam ht).ne
  filter_upwards [hlt] with ω hω
  rwa [ENat.toENNReal_lt_top, Set.encard_lt_top_iff] at hω

/-- For `0 ≤ lam` and `0 ≤ t`, the distance-type population count `typePopCount η₀ N lam t k` is
integrable with respect to `brwMeasure`. -/
theorem integrable_typePopCount (η₀ : ℤ →₀ ℕ) (N : ℕ) {lam t : ℝ} (hlam : 0 ≤ lam)
    (ht : 0 ≤ t) (k : Fin (N + 1)) :
    Integrable (fun ω ↦ (typePopCount η₀ N lam t k ω : ℝ)) brwMeasure := by
  have hmeas :=
    (measurable_coe_encard_typeAliveParticles η₀ N lam t k).aemeasurable (μ := brwMeasure)
  have hne : (∫⁻ ω : BrwSample,
      ((typeAliveParticles η₀ N lam t k ω).encard : ℝ≥0∞) ∂brwMeasure) ≠ ∞ := by
    rw [lintegral_encard_typeAliveParticles_eq η₀ N hlam ht k]
    exact ENNReal.ofReal_ne_top
  have hrew : (fun ω : BrwSample ↦ (typePopCount η₀ N lam t k ω : ℝ)) =
      fun ω ↦ (((typeAliveParticles η₀ N lam t k ω).encard : ℝ≥0∞)).toReal := by
    ext ω
    cases h : (typeAliveParticles η₀ N lam t k ω).encard <;>
      simp [typePopCount_def, Set.ncard_def, h]
  rw [hrew]
  exact integrable_toReal_of_lintegral_ne_top hmeas hne

/-- For `0 ≤ lam` and `0 ≤ t`, the total box population count `boxPopCount η₀ N lam t` is
integrable with respect to `brwMeasure`. -/
theorem integrable_boxPopCount (η₀ : ℤ →₀ ℕ) (N : ℕ) {lam t : ℝ} (hlam : 0 ≤ lam)
    (ht : 0 ≤ t) :
    Integrable (fun ω ↦ (boxPopCount η₀ N lam t ω : ℝ)) brwMeasure := by
  have hmeas :=
    (measurable_coe_encard_totalAliveParticles η₀ N lam t).aemeasurable (μ := brwMeasure)
  have hne : (∫⁻ ω : BrwSample,
      ((totalAliveParticles η₀ (boxSet N) lam t ω).encard : ℝ≥0∞) ∂brwMeasure) ≠ ∞ :=
    (lintegral_encard_totalAliveParticles_lt_top η₀ N hlam ht).ne
  have hrew : (fun ω : BrwSample ↦ (boxPopCount η₀ N lam t ω : ℝ)) =
      fun ω ↦ (((totalAliveParticles η₀ (boxSet N) lam t ω).encard : ℝ≥0∞)).toReal := by
    ext ω
    cases h : (totalAliveParticles η₀ (boxSet N) lam t ω).encard <;>
      simp [boxPopCount_def, popCount_def, Set.ncard_def, h]
  rw [hrew]
  exact integrable_toReal_of_lintegral_ne_top hmeas hne

/-- Exact identification between the Bochner expectation of `typePopCount` and the Lebesgue
integral of `(typeAliveParticles ...).encard` under `brwMeasure`. -/
theorem ofReal_integral_typePopCount_eq_lintegral_encard (η₀ : ℤ →₀ ℕ) (N : ℕ) {lam t : ℝ}
    (hlam : 0 ≤ lam) (ht : 0 ≤ t) (k : Fin (N + 1)) :
    ENNReal.ofReal (∫ ω, (typePopCount η₀ N lam t k ω : ℝ) ∂brwMeasure) =
      ∫⁻ ω, ((typeAliveParticles η₀ N lam t k ω).encard : ℝ≥0∞) ∂brwMeasure := by
  rw [ofReal_integral_eq_lintegral_ofReal (integrable_typePopCount η₀ N hlam ht k)
    (Eventually.of_forall fun _ ↦ Nat.cast_nonneg _)]
  refine lintegral_congr_ae ?_
  filter_upwards [ae_finite_totalAliveParticles_boxSet η₀ N hlam ht] with ω hω
  have hsub : (typeAliveParticles η₀ N lam t k ω).Finite :=
    hω.subset (typeAliveParticles_subset_totalAliveParticles η₀ N lam t k ω)
  rw [typePopCount_def, ENNReal.ofReal_natCast, ← hsub.cast_ncard_eq, ENat.toENNReal_coe]

/-- Multi-type mean semigroup identity for general initial configurations `η₀`: the expected
number of type-`k` individuals alive at time `t` on `I_N` equals the `k`-th coordinate of
`initTypeVec η₀ N ᵥ* liggettMeanMatrix N lam t`. -/
theorem integral_typePopCount_eq_vecMul_liggettMeanMatrix (η₀ : ℤ →₀ ℕ) (N : ℕ)
    {lam t : ℝ} (hlam : 0 ≤ lam) (ht : 0 ≤ t) (k : Fin (N + 1)) :
    ∫ ω, (typePopCount η₀ N lam t k ω : ℝ) ∂brwMeasure =
      (initTypeVec η₀ N ᵥ* liggettMeanMatrix N lam t) k := by
  have hmeas :=
    (measurable_coe_encard_typeAliveParticles η₀ N lam t k).aemeasurable (μ := brwMeasure)
  have hae_fin : ∀ᵐ ω ∂brwMeasure,
      ((typeAliveParticles η₀ N lam t k ω).encard : ℝ≥0∞) < ∞ := by
    filter_upwards [ae_finite_totalAliveParticles_boxSet η₀ N hlam ht] with ω hω
    have hsub : (typeAliveParticles η₀ N lam t k ω).Finite :=
      hω.subset (typeAliveParticles_subset_totalAliveParticles η₀ N lam t k ω)
    rwa [ENat.toENNReal_lt_top, Set.encard_lt_top_iff]
  have hrew : (fun ω : BrwSample ↦ (typePopCount η₀ N lam t k ω : ℝ)) =
      fun ω ↦ (((typeAliveParticles η₀ N lam t k ω).encard : ℝ≥0∞)).toReal := by
    ext ω
    cases h : (typeAliveParticles η₀ N lam t k ω).encard <;>
      simp [typePopCount_def, Set.ncard_def, h]
  have hvec_nn : 0 ≤ (initTypeVec η₀ N ᵥ* liggettMeanMatrix N lam t) k := by
    rw [Matrix.vecMul, dotProduct]
    exact Finset.sum_nonneg fun j _ ↦
      mul_nonneg (initTypeVec_nonneg η₀ N j) (liggettMeanMatrix_nonneg N hlam ht j k)
  rw [hrew, integral_toReal hmeas hae_fin,
    lintegral_encard_typeAliveParticles_eq η₀ N hlam ht k, ENNReal.toReal_ofReal hvec_nn]

/-- Single-ancestor multi-type mean matrix identity: starting from one individual at `x₀ ∈ boxSet N`
of distance type `j = |x₀|`, the expected number of type-`k` individuals alive at time `t` equals
`liggettMeanMatrix N lam t j k`. -/
theorem integral_typePopCount_single_eq_liggettMeanMatrix {N : ℕ} {x₀ : ℤ} (hx₀ : x₀ ∈ boxSet N)
    {lam t : ℝ} (hlam : 0 ≤ lam) (ht : 0 ≤ t) (k : Fin (N + 1)) :
    ∫ ω, (typePopCount (Finsupp.single x₀ 1) N lam t k ω : ℝ) ∂brwMeasure =
      liggettMeanMatrix N lam t
        ⟨x₀.natAbs, Nat.lt_succ_of_le (mem_boxSet_iff_natAbs_le.mp hx₀)⟩ k := by
  let j₀ : Fin (N + 1) := ⟨x₀.natAbs, Nat.lt_succ_of_le (mem_boxSet_iff_natAbs_le.mp hx₀)⟩
  rw [integral_typePopCount_eq_vecMul_liggettMeanMatrix _ N hlam ht k, initTypeVec_single hx₀,
    Matrix.vecMul, dotProduct, Finset.sum_eq_single j₀]
  · simp [j₀]
  · intro j _ hj; simp [j₀, hj]
  · intro hnot; exact absurd (Finset.mem_univ j₀) hnot

/-- Expected total population `boxPopCount η₀ N lam t` equals the sum of coordinates of the mean
multi-type vector `initTypeVec η₀ N ᵥ* liggettMeanMatrix N lam t`. -/
theorem integral_boxPopCount_eq_sum_vecMul_liggettMeanMatrix (η₀ : ℤ →₀ ℕ) (N : ℕ)
    {lam t : ℝ} (hlam : 0 ≤ lam) (ht : 0 ≤ t) :
    ∫ ω, (boxPopCount η₀ N lam t ω : ℝ) ∂brwMeasure =
      ∑ k : Fin (N + 1), (initTypeVec η₀ N ᵥ* liggettMeanMatrix N lam t) k := by
  have hae : (fun ω : BrwSample ↦ (boxPopCount η₀ N lam t ω : ℝ)) =ᵐ[brwMeasure]
      fun ω ↦ ∑ k : Fin (N + 1), (typePopCount η₀ N lam t k ω : ℝ) := by
    filter_upwards [ae_finite_totalAliveParticles_boxSet η₀ N hlam ht] with ω hω
    rw [← sum_typePopCount_eq_boxPopCount hω, Nat.cast_sum]
  rw [integral_congr_ae hae,
    integral_finsetSum _ fun k _ ↦ integrable_typePopCount η₀ N hlam ht k]
  exact Finset.sum_congr rfl fun k _ ↦
    integral_typePopCount_eq_vecMul_liggettMeanMatrix η₀ N hlam ht k

end Papers.arxiv_2602_08712
