module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Evan T. R. Rosenman, Kristen B. Hunter,
   "Adaptive Experimental Design Using Shrinkage Estimators", arXiv:2602.07404 (v2),
   https://arxiv.org/abs/2602.07404. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_07404.Domination
public import Papers.arxiv_2602_07404.NeymanAlloc

/-!
# Static Greedy Swapping, Online Sequential Greedy Design, and Joint Non-Vacuity

Formalizes the static greedy swapping algorithm (`S^{(j)}`), its positivity-preserving variant for
trial risk evaluations, the online sequential greedy assignment rule (`N_{warm-up}`), and an
explicit joint non-vacuity witness in `K = 6` treatment arms and `N = 1000` units for
`arXiv:2602.07404v2` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `Papers.«arxiv-2602.07404».trialEstimatorRisk`: Gaussian risk of an estimator family at trial
  variances `V`, effects `τ`, and allocation `n`.
* `Papers.«arxiv-2602.07404».swapAlloc`, `Papers.«arxiv-2602.07404».swapSet`,
  `Papers.«arxiv-2602.07404».card_swapSet`: single-unit swap allocations and swap neighborhood of
  exact cardinality `K * (K + 1)`.
* `Papers.«arxiv-2602.07404».greedyBestSwap`, `Papers.«arxiv-2602.07404».greedySwapStep`,
  `Papers.«arxiv-2602.07404».greedySwapIter`: greedy swapping step, local-minimum
  characterization, and monotone risk trajectory.
* `Papers.«arxiv-2602.07404».posSwapSet`, `Papers.«arxiv-2602.07404».greedyPosBestSwap`,
  `Papers.«arxiv-2602.07404».greedyPosSwapStep`, `Papers.«arxiv-2602.07404».greedyPosSwapIter`:
  positivity-preserving greedy swapping preserving positive-definite `trialCovMatrix`.
* `Papers.«arxiv-2602.07404».sequentialGreedyStep`, `Papers.«arxiv-2602.07404».armCount_snoc`:
  sequential single-arrival greedy arm selection and exact count update.
* `Papers.«arxiv-2602.07404».joint_nonvacuity_six_arms_thousand_units`,
  `Papers.«arxiv-2602.07404».joint_nonvacuity_neymanCovMatrix_six_arms_thousand_units`: joint
  non-vacuity witnesses satisfying all domination and sensitivity conditions simultaneously.

## Source correspondence

Corresponds to `arXiv:2602.07404v2` (`revision_v2.tex`):
* Section 4.3.1 (`greedyAlgorithm`, `revision_v2.tex:601–620`): static greedy swapping algorithm.
* Section 4.3.2 (`revision_v2.tex:624–640`): simulation regimes with `K = 6` and `N = 1000`.
* Section 5.2 (`revision_v2.tex:883–888`): online sequential greedy treatment assignment rule.

## Formalization notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2602_07404

open Filter MeasureTheory ProbabilityTheory Real
open scoped BigOperators Matrix RealInnerProductSpace

/-! ### 1. Trial Estimator Risk and Single-Unit Swap Neighborhood -/

section SwapNeighborhood

/-- Gaussian risk of estimator family `δ` at variances `V`, effects `τ`, and allocation `n`. -/
def trialEstimatorRisk {K : ℕ}
    (δ : Matrix (Fin K) (Fin K) ℝ → EuclideanSpace ℝ (Fin K) → EuclideanSpace ℝ (Fin K))
    (V : Fin (K + 1) → ℝ) (τ : EuclideanSpace ℝ (Fin K)) (n : Fin (K + 1) → ℝ) : ℝ :=
  gaussianRisk (trialCovMatrix V n) (δ (trialCovMatrix V n)) τ

theorem trialEstimatorRisk_def {K : ℕ}
    (δ : Matrix (Fin K) (Fin K) ℝ → EuclideanSpace ℝ (Fin K) → EuclideanSpace ℝ (Fin K))
    (V : Fin (K + 1) → ℝ) (τ : EuclideanSpace ℝ (Fin K)) (n : Fin (K + 1) → ℝ) :
    trialEstimatorRisk δ V τ n =
      gaussianRisk (trialCovMatrix V n) (δ (trialCovMatrix V n)) τ := by rfl

theorem trialEstimatorRisk_id_eq {K : ℕ} {V n : Fin (K + 1) → ℝ}
    (hV0 : 0 ≤ V 0) (hVpos : ∀ k : Fin K, 0 < V k.succ) (hn : ∀ k : Fin (K + 1), 0 < n k)
    (τ : EuclideanSpace ℝ (Fin K)) :
    trialEstimatorRisk (fun _ ↦ id) V τ n =
      (K : ℝ) * (V 0 / n 0) + ∑ k : Fin K, V k.succ / n k.succ := by
  rw [trialEstimatorRisk_def, gaussianRisk_diffInMeans_eq_trace hV0 hVpos hn τ]

theorem trialEstimatorRisk_lt_id {K : ℕ}
    {δ : Matrix (Fin K) (Fin K) ℝ → EuclideanSpace ℝ (Fin K) → EuclideanSpace ℝ (Fin K)}
    {V n : Fin (K + 1) → ℝ} (hdom : Dominates (trialCovMatrix V n) (δ (trialCovMatrix V n)) id)
    (τ : EuclideanSpace ℝ (Fin K)) :
    trialEstimatorRisk δ V τ n < trialEstimatorRisk (fun _ ↦ id) V τ n :=
  hdom.gaussianRisk_lt τ

/-- Allocation obtained by moving one unit from arm `b` to arm `a`. -/
def swapAlloc {K : ℕ} (n : Fin (K + 1) → ℤ) (a b : Fin (K + 1)) : Fin (K + 1) → ℤ :=
  fun k ↦ if k = a then n k + 1 else if k = b then n k - 1 else n k

theorem swapAlloc_def {K : ℕ} (n : Fin (K + 1) → ℤ) (a b : Fin (K + 1)) :
    swapAlloc n a b = fun k ↦ if k = a then n k + 1 else if k = b then n k - 1 else n k := by
  rfl

@[simp] theorem swapAlloc_apply {K : ℕ} (n : Fin (K + 1) → ℤ) (a b k : Fin (K + 1)) :
    swapAlloc n a b k = if k = a then n k + 1 else if k = b then n k - 1 else n k := by rfl

theorem swapAlloc_apply_left {K : ℕ} (n : Fin (K + 1) → ℤ) (a b : Fin (K + 1)) :
    swapAlloc n a b a = n a + 1 := by simp

theorem swapAlloc_apply_right {K : ℕ} (n : Fin (K + 1) → ℤ) {a b : Fin (K + 1)}
    (hab : a ≠ b) : swapAlloc n a b b = n b - 1 := by simp [hab.symm]

theorem swapAlloc_apply_of_ne {K : ℕ} (n : Fin (K + 1) → ℤ) {a b k : Fin (K + 1)}
    (ha : k ≠ a) (hb : k ≠ b) : swapAlloc n a b k = n k := by simp [ha, hb]

theorem swapAlloc_self {K : ℕ} (n : Fin (K + 1) → ℤ) (a : Fin (K + 1)) :
    swapAlloc n a a = n + Pi.single a 1 := by
  ext k; by_cases h : k = a <;> simp [h]

theorem swapAlloc_add_sub {K : ℕ} (n : Fin (K + 1) → ℤ) {a b : Fin (K + 1)} (hab : a ≠ b) :
    swapAlloc n a b = n + Pi.single a 1 - Pi.single b 1 := by
  ext k
  by_cases ha : k = a
  · subst ha; simp [hab]
  · by_cases hb : k = b
    · subst hb; simp [ha]
    · simp [ha, hb]

theorem sum_swapAlloc {K : ℕ} (n : Fin (K + 1) → ℤ) {a b : Fin (K + 1)} (hab : a ≠ b) :
    ∑ k : Fin (K + 1), swapAlloc n a b k = ∑ k : Fin (K + 1), n k := by
  rw [swapAlloc_add_sub n hab]
  simp only [Pi.sub_apply, Pi.add_apply, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    Finset.sum_pi_single']
  simp

/-- Set of all allocations obtained by moving one unit between two distinct arms from `n`. -/
def swapSet {K : ℕ} (n : Fin (K + 1) → ℤ) : Finset (Fin (K + 1) → ℤ) :=
  (Finset.univ.filter fun p : Fin (K + 1) × Fin (K + 1) ↦ p.1 ≠ p.2).image
    (fun p ↦ swapAlloc n p.1 p.2)

theorem swapSet_def {K : ℕ} (n : Fin (K + 1) → ℤ) :
    swapSet n =
      (Finset.univ.filter fun p : Fin (K + 1) × Fin (K + 1) ↦ p.1 ≠ p.2).image
        (fun p ↦ swapAlloc n p.1 p.2) := by rfl

@[simp] theorem mem_swapSet_iff {K : ℕ} (n m : Fin (K + 1) → ℤ) :
    m ∈ swapSet n ↔ ∃ a b : Fin (K + 1), a ≠ b ∧ m = swapAlloc n a b := by
  rw [swapSet_def, Finset.mem_image]
  constructor
  · rintro ⟨⟨a, b⟩, hp, rfl⟩
    exact ⟨a, b, (Finset.mem_filter.mp hp).2, rfl⟩
  · rintro ⟨a, b, hab, rfl⟩
    exact ⟨(a, b), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hab⟩, rfl⟩

theorem swapAlloc_injOn {K : ℕ} (n : Fin (K + 1) → ℤ) :
    Set.InjOn (fun p : Fin (K + 1) × Fin (K + 1) ↦ swapAlloc n p.1 p.2)
      {p : Fin (K + 1) × Fin (K + 1) | p.1 ≠ p.2} := by
  rintro ⟨a₁, b₁⟩ h₁ ⟨a₂, b₂⟩ h₂ heq
  change a₁ ≠ b₁ at h₁; change a₂ ≠ b₂ at h₂
  dsimp only at heq
  have ha₁ : swapAlloc n a₂ b₂ a₁ = n a₁ + 1 := by
    rw [← heq, swapAlloc_apply_left]
  have ha : a₁ = a₂ := by
    by_contra hne
    by_cases hb : a₁ = b₂
    · rw [hb, swapAlloc_apply_right n h₂] at ha₁; omega
    · rw [swapAlloc_apply_of_ne n hne hb] at ha₁; omega
  subst ha
  have hb₁ : swapAlloc n a₁ b₂ b₁ = n b₁ - 1 := by
    rw [← heq, swapAlloc_apply_right n h₁]
  have hb : b₁ = b₂ := by
    by_contra hne
    rw [swapAlloc_apply_of_ne n h₁.symm hne] at hb₁
    omega
  subst hb; rfl

theorem card_swapSet {K : ℕ} (n : Fin (K + 1) → ℤ) : (swapSet n).card = K * (K + 1) := by
  rw [swapSet_def, Finset.card_image_of_injOn]
  · have hdiag : (Finset.univ.filter fun p : Fin (K + 1) × Fin (K + 1) ↦ p.1 = p.2) =
        (Finset.univ : Finset (Fin (K + 1))).image fun k ↦ (k, k) := by
      ext ⟨a, b⟩; simp [eq_comm]
    have hcard_eq : (Finset.univ.filter fun p : Fin (K + 1) × Fin (K + 1) ↦ p.1 = p.2).card =
        K + 1 := by
      rw [hdiag, Finset.card_image_of_injective _ (fun a b h ↦ (Prod.ext_iff.mp h).1),
        Finset.card_fin]
    have hsplit : (Finset.univ.filter fun p : Fin (K + 1) × Fin (K + 1) ↦ p.1 ≠ p.2).card +
        (Finset.univ.filter fun p : Fin (K + 1) × Fin (K + 1) ↦ p.1 = p.2).card =
        (K + 1) * (K + 1) := by
      have h := Finset.card_filter_add_card_filter_not
        (s := (Finset.univ : Finset (Fin (K + 1) × Fin (K + 1))))
        (p := fun p ↦ p.1 = p.2)
      simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_fin] at h
      linarith
    rw [hcard_eq] at hsplit
    nlinarith
  · simpa using swapAlloc_injOn n

theorem swapSet_nonempty {K : ℕ} (hK : 0 < K) (n : Fin (K + 1) → ℤ) :
    (swapSet n).Nonempty := by
  rw [← Finset.card_pos, card_swapSet]
  exact Nat.mul_pos hK (Nat.succ_pos K)

theorem swapSet_irrefl {K : ℕ} (n : Fin (K + 1) → ℤ) : n ∉ swapSet n := by
  intro hm
  obtain ⟨a, _, _, heq⟩ := (mem_swapSet_iff n n).mp hm
  have h := congrFun heq a
  rw [swapAlloc_apply_left] at h
  omega

theorem sum_mem_swapSet {K : ℕ} {n m : Fin (K + 1) → ℤ} (hm : m ∈ swapSet n) :
    ∑ k : Fin (K + 1), m k = ∑ k : Fin (K + 1), n k := by
  obtain ⟨a, b, hab, rfl⟩ := (mem_swapSet_iff n m).mp hm
  exact sum_swapAlloc n hab

end SwapNeighborhood

/-! ### 2. Static Greedy Swapping Algorithm -/

section GreedySwapping

/-- Best swap allocation in `swapSet n` minimizing `R` (or `n` when `K = 0`). -/
def greedyBestSwap {K : ℕ} (R : (Fin (K + 1) → ℤ) → ℝ) (n : Fin (K + 1) → ℤ) :
    Fin (K + 1) → ℤ :=
  if h : (swapSet n).Nonempty then
    Classical.choose ((swapSet n).exists_min_image R h)
  else n

theorem greedyBestSwap_def {K : ℕ} (R : (Fin (K + 1) → ℤ) → ℝ) (n : Fin (K + 1) → ℤ) :
    greedyBestSwap R n =
      if h : (swapSet n).Nonempty then
        Classical.choose ((swapSet n).exists_min_image R h)
      else n := by rfl

theorem greedyBestSwap_mem {K : ℕ} (hK : 0 < K) (R : (Fin (K + 1) → ℤ) → ℝ)
    (n : Fin (K + 1) → ℤ) : greedyBestSwap R n ∈ swapSet n := by
  have h := swapSet_nonempty hK n
  rw [greedyBestSwap_def]
  split_ifs
  exact (Classical.choose_spec ((swapSet n).exists_min_image R ‹_›)).1

theorem greedyBestSwap_min {K : ℕ} (R : (Fin (K + 1) → ℤ) → ℝ) (n : Fin (K + 1) → ℤ)
    {m : Fin (K + 1) → ℤ} (hm : m ∈ swapSet n) : R (greedyBestSwap R n) ≤ R m := by
  have h : (swapSet n).Nonempty := ⟨m, hm⟩
  rw [greedyBestSwap_def]
  split_ifs
  exact (Classical.choose_spec ((swapSet n).exists_min_image R ‹_›)).2 m hm

theorem greedyBestSwap_sum {K : ℕ} (R : (Fin (K + 1) → ℤ) → ℝ) (n : Fin (K + 1) → ℤ) :
    ∑ k : Fin (K + 1), greedyBestSwap R n k = ∑ k : Fin (K + 1), n k := by
  rw [greedyBestSwap_def]
  split_ifs with h
  · exact sum_mem_swapSet (Classical.choose_spec ((swapSet n).exists_min_image R h)).1
  · rfl

/-- One step of the static greedy swapping algorithm: move to `greedyBestSwap R n` iff it
strictly lowers `R`. -/
def greedySwapStep {K : ℕ} (R : (Fin (K + 1) → ℤ) → ℝ) (n : Fin (K + 1) → ℤ) :
    Fin (K + 1) → ℤ :=
  if R (greedyBestSwap R n) < R n then greedyBestSwap R n else n

theorem greedySwapStep_def {K : ℕ} (R : (Fin (K + 1) → ℤ) → ℝ) (n : Fin (K + 1) → ℤ) :
    greedySwapStep R n =
      if R (greedyBestSwap R n) < R n then greedyBestSwap R n else n := by rfl

theorem greedySwapStep_risk_le {K : ℕ} (R : (Fin (K + 1) → ℤ) → ℝ) (n : Fin (K + 1) → ℤ) :
    R (greedySwapStep R n) ≤ R n := by
  rw [greedySwapStep_def]
  split_ifs with h
  · exact h.le
  · exact le_rfl

theorem greedySwapStep_sum {K : ℕ} (R : (Fin (K + 1) → ℤ) → ℝ) (n : Fin (K + 1) → ℤ) :
    ∑ k : Fin (K + 1), greedySwapStep R n k = ∑ k : Fin (K + 1), n k := by
  rw [greedySwapStep_def]
  split_ifs
  · exact greedyBestSwap_sum R n
  · rfl

theorem greedySwapStep_eq_self_iff_localMin {K : ℕ} (hK : 0 < K)
    (R : (Fin (K + 1) → ℤ) → ℝ) (n : Fin (K + 1) → ℤ) :
    greedySwapStep R n = n ↔ ∀ m ∈ swapSet n, R n ≤ R m := by
  rw [greedySwapStep_def]
  constructor
  · intro heq m hm
    have hge : R n ≤ R (greedyBestSwap R n) := by
      by_contra hlt
      push Not at hlt
      rw [ite_eq_left_iff.mpr fun h' ↦ absurd hlt h'] at heq
      rw [heq] at hlt
      exact lt_irrefl _ hlt
    exact hge.trans (greedyBestSwap_min R n hm)
  · intro hmin
    have hge : R n ≤ R (greedyBestSwap R n) := hmin _ (greedyBestSwap_mem hK R n)
    split_ifs with hlt
    · exact absurd hge (not_le_of_gt hlt)
    · rfl

/-- Trajectory of the static greedy swapping algorithm starting from `n0`. -/
def greedySwapIter {K : ℕ} (R : (Fin (K + 1) → ℤ) → ℝ) (n0 : Fin (K + 1) → ℤ) :
    ℕ → Fin (K + 1) → ℤ
  | 0 => n0
  | j + 1 => greedySwapStep R (greedySwapIter R n0 j)

@[simp] theorem greedySwapIter_zero {K : ℕ} (R : (Fin (K + 1) → ℤ) → ℝ)
    (n0 : Fin (K + 1) → ℤ) : greedySwapIter R n0 0 = n0 := by rfl

@[simp] theorem greedySwapIter_succ {K : ℕ} (R : (Fin (K + 1) → ℤ) → ℝ)
    (n0 : Fin (K + 1) → ℤ) (j : ℕ) :
    greedySwapIter R n0 (j + 1) = greedySwapStep R (greedySwapIter R n0 j) := by rfl

theorem greedySwapIter_antitone {K : ℕ} (R : (Fin (K + 1) → ℤ) → ℝ) (n0 : Fin (K + 1) → ℤ) :
    Antitone (fun j ↦ R (greedySwapIter R n0 j)) :=
  antitone_nat_of_succ_le fun j ↦ greedySwapStep_risk_le R (greedySwapIter R n0 j)

theorem greedySwapIter_sum {K : ℕ} (R : (Fin (K + 1) → ℤ) → ℝ) (n0 : Fin (K + 1) → ℤ)
    (j : ℕ) : ∑ k : Fin (K + 1), greedySwapIter R n0 j k = ∑ k : Fin (K + 1), n0 k := by
  induction j with
  | zero => rfl
  | succ j ih => rw [greedySwapIter_succ, greedySwapStep_sum, ih]

end GreedySwapping

/-! ### 3. Positivity-Preserving Swap Variant -/

section PositiveSwapping

/-- Positivity-preserving swap neighborhood `{m ∈ swapSet n | ∀ k, 0 < m k}`. -/
def posSwapSet {K : ℕ} (n : Fin (K + 1) → ℤ) : Finset (Fin (K + 1) → ℤ) :=
  (swapSet n).filter fun m ↦ ∀ k : Fin (K + 1), 0 < m k

theorem posSwapSet_def {K : ℕ} (n : Fin (K + 1) → ℤ) :
    posSwapSet n = (swapSet n).filter fun m ↦ ∀ k : Fin (K + 1), 0 < m k := by rfl

@[simp] theorem mem_posSwapSet_iff {K : ℕ} (n m : Fin (K + 1) → ℤ) :
    m ∈ posSwapSet n ↔ m ∈ swapSet n ∧ ∀ k : Fin (K + 1), 0 < m k := by
  rw [posSwapSet_def, Finset.mem_filter]

theorem swapAlloc_pos_iff {K : ℕ} {n : Fin (K + 1) → ℤ} (hn : ∀ k : Fin (K + 1), 0 < n k)
    {a b : Fin (K + 1)} (hab : a ≠ b) :
    (∀ k : Fin (K + 1), 0 < swapAlloc n a b k) ↔ 1 < n b := by
  constructor
  · intro hpos
    have hb := hpos b
    rw [swapAlloc_apply_right n hab] at hb
    omega
  · intro hgt k
    by_cases ha : k = a
    · subst ha; rw [swapAlloc_apply_left]; linarith [hn k]
    · by_cases hb : k = b
      · subst hb; rw [swapAlloc_apply_right n hab]; omega
      · rw [swapAlloc_apply_of_ne n ha hb]; exact hn k

theorem posSwapSet_nonempty_of_exists_gt_one {K : ℕ} (hK : 0 < K) {n : Fin (K + 1) → ℤ}
    (hn : ∀ k : Fin (K + 1), 0 < n k) (hgt : ∃ b : Fin (K + 1), 1 < n b) :
    (posSwapSet n).Nonempty := by
  obtain ⟨b, hb⟩ := hgt
  let a : Fin (K + 1) := if b = 0 then ⟨1, by omega⟩ else 0
  have hab : a ≠ b := by
    by_cases hb0 : b = 0
    · subst hb0; simp [a, Fin.ext_iff]
    · simp [a, hb0, Ne.symm]
  refine ⟨swapAlloc n a b, (mem_posSwapSet_iff n _).mpr ⟨?_, ?_⟩⟩
  · exact (mem_swapSet_iff n _).mpr ⟨a, b, hab, rfl⟩
  · exact (swapAlloc_pos_iff hn hab).mpr hb

theorem posSwapSet_nonempty_of_sum_gt {K : ℕ} (hK : 0 < K) {n : Fin (K + 1) → ℤ}
    (hn : ∀ k : Fin (K + 1), 0 < n k) (hsum : (K : ℤ) + 1 < ∑ k : Fin (K + 1), n k) :
    (posSwapSet n).Nonempty := by
  refine posSwapSet_nonempty_of_exists_gt_one hK hn ?_
  by_contra hle
  push Not at hle
  have hsum_le : ∑ k : Fin (K + 1), n k ≤ ∑ _k : Fin (K + 1), (1 : ℤ) :=
    Finset.sum_le_sum fun k _ ↦ hle k
  simp at hsum_le
  omega

theorem sum_mem_posSwapSet {K : ℕ} {n m : Fin (K + 1) → ℤ} (hm : m ∈ posSwapSet n) :
    ∑ k : Fin (K + 1), m k = ∑ k : Fin (K + 1), n k :=
  sum_mem_swapSet ((mem_posSwapSet_iff n m).mp hm).1

/-- Best positivity-preserving swap allocation in `posSwapSet n` minimizing `R` (else `n`). -/
def greedyPosBestSwap {K : ℕ} (R : (Fin (K + 1) → ℤ) → ℝ) (n : Fin (K + 1) → ℤ) :
    Fin (K + 1) → ℤ :=
  if h : (posSwapSet n).Nonempty then
    Classical.choose ((posSwapSet n).exists_min_image R h)
  else n

theorem greedyPosBestSwap_def {K : ℕ} (R : (Fin (K + 1) → ℤ) → ℝ) (n : Fin (K + 1) → ℤ) :
    greedyPosBestSwap R n =
      if h : (posSwapSet n).Nonempty then
        Classical.choose ((posSwapSet n).exists_min_image R h)
      else n := by rfl

theorem greedyPosBestSwap_mem {K : ℕ} (R : (Fin (K + 1) → ℤ) → ℝ) {n : Fin (K + 1) → ℤ}
    (hne : (posSwapSet n).Nonempty) : greedyPosBestSwap R n ∈ posSwapSet n := by
  rw [greedyPosBestSwap_def]
  split_ifs
  exact (Classical.choose_spec ((posSwapSet n).exists_min_image R ‹_›)).1

theorem greedyPosBestSwap_min {K : ℕ} (R : (Fin (K + 1) → ℤ) → ℝ) (n : Fin (K + 1) → ℤ)
    {m : Fin (K + 1) → ℤ} (hm : m ∈ posSwapSet n) : R (greedyPosBestSwap R n) ≤ R m := by
  have h : (posSwapSet n).Nonempty := ⟨m, hm⟩
  rw [greedyPosBestSwap_def]
  split_ifs
  exact (Classical.choose_spec ((posSwapSet n).exists_min_image R ‹_›)).2 m hm

theorem greedyPosBestSwap_pos {K : ℕ} (R : (Fin (K + 1) → ℤ) → ℝ) {n : Fin (K + 1) → ℤ}
    (hn : ∀ k : Fin (K + 1), 0 < n k) (k : Fin (K + 1)) : 0 < greedyPosBestSwap R n k := by
  rw [greedyPosBestSwap_def]
  split_ifs with h
  · have hmem := (Classical.choose_spec ((posSwapSet n).exists_min_image R h)).1
    exact ((mem_posSwapSet_iff n _).mp hmem).2 k
  · exact hn k

theorem greedyPosBestSwap_sum {K : ℕ} (R : (Fin (K + 1) → ℤ) → ℝ) (n : Fin (K + 1) → ℤ) :
    ∑ k : Fin (K + 1), greedyPosBestSwap R n k = ∑ k : Fin (K + 1), n k := by
  rw [greedyPosBestSwap_def]
  split_ifs with h
  · exact sum_mem_posSwapSet (Classical.choose_spec ((posSwapSet n).exists_min_image R h)).1
  · rfl

/-- Positivity-preserving greedy swap step. -/
def greedyPosSwapStep {K : ℕ} (R : (Fin (K + 1) → ℤ) → ℝ) (n : Fin (K + 1) → ℤ) :
    Fin (K + 1) → ℤ :=
  if R (greedyPosBestSwap R n) < R n then greedyPosBestSwap R n else n

theorem greedyPosSwapStep_def {K : ℕ} (R : (Fin (K + 1) → ℤ) → ℝ) (n : Fin (K + 1) → ℤ) :
    greedyPosSwapStep R n =
      if R (greedyPosBestSwap R n) < R n then greedyPosBestSwap R n else n := by rfl

theorem greedyPosSwapStep_risk_le {K : ℕ} (R : (Fin (K + 1) → ℤ) → ℝ) (n : Fin (K + 1) → ℤ) :
    R (greedyPosSwapStep R n) ≤ R n := by
  rw [greedyPosSwapStep_def]
  split_ifs with h
  · exact h.le
  · exact le_rfl

theorem greedyPosSwapStep_pos {K : ℕ} (R : (Fin (K + 1) → ℤ) → ℝ) {n : Fin (K + 1) → ℤ}
    (hn : ∀ k : Fin (K + 1), 0 < n k) (k : Fin (K + 1)) : 0 < greedyPosSwapStep R n k := by
  rw [greedyPosSwapStep_def]
  split_ifs
  · exact greedyPosBestSwap_pos R hn k
  · exact hn k

theorem greedyPosSwapStep_sum {K : ℕ} (R : (Fin (K + 1) → ℤ) → ℝ) (n : Fin (K + 1) → ℤ) :
    ∑ k : Fin (K + 1), greedyPosSwapStep R n k = ∑ k : Fin (K + 1), n k := by
  rw [greedyPosSwapStep_def]
  split_ifs
  · exact greedyPosBestSwap_sum R n
  · rfl

theorem greedyPosSwapStep_eq_self_iff_localMin {K : ℕ} (R : (Fin (K + 1) → ℤ) → ℝ)
    {n : Fin (K + 1) → ℤ} (hne : (posSwapSet n).Nonempty) :
    greedyPosSwapStep R n = n ↔ ∀ m ∈ posSwapSet n, R n ≤ R m := by
  rw [greedyPosSwapStep_def]
  constructor
  · intro heq m hm
    have hge : R n ≤ R (greedyPosBestSwap R n) := by
      by_contra hlt
      push Not at hlt
      rw [ite_eq_left_iff.mpr fun h' ↦ absurd hlt h'] at heq
      rw [heq] at hlt
      exact lt_irrefl _ hlt
    exact hge.trans (greedyPosBestSwap_min R n hm)
  · intro hmin
    have hge : R n ≤ R (greedyPosBestSwap R n) := hmin _ (greedyPosBestSwap_mem R hne)
    split_ifs with hlt
    · exact absurd hge (not_le_of_gt hlt)
    · rfl

/-- Positivity-preserving greedy swapping trajectory starting from `n0`. -/
def greedyPosSwapIter {K : ℕ} (R : (Fin (K + 1) → ℤ) → ℝ) (n0 : Fin (K + 1) → ℤ) :
    ℕ → Fin (K + 1) → ℤ
  | 0 => n0
  | j + 1 => greedyPosSwapStep R (greedyPosSwapIter R n0 j)

@[simp] theorem greedyPosSwapIter_zero {K : ℕ} (R : (Fin (K + 1) → ℤ) → ℝ)
    (n0 : Fin (K + 1) → ℤ) : greedyPosSwapIter R n0 0 = n0 := by rfl

@[simp] theorem greedyPosSwapIter_succ {K : ℕ} (R : (Fin (K + 1) → ℤ) → ℝ)
    (n0 : Fin (K + 1) → ℤ) (j : ℕ) :
    greedyPosSwapIter R n0 (j + 1) = greedyPosSwapStep R (greedyPosSwapIter R n0 j) := by rfl

theorem greedyPosSwapIter_antitone {K : ℕ} (R : (Fin (K + 1) → ℤ) → ℝ)
    (n0 : Fin (K + 1) → ℤ) : Antitone (fun j ↦ R (greedyPosSwapIter R n0 j)) :=
  antitone_nat_of_succ_le fun j ↦ greedyPosSwapStep_risk_le R (greedyPosSwapIter R n0 j)

theorem greedyPosSwapIter_pos {K : ℕ} (R : (Fin (K + 1) → ℤ) → ℝ) {n0 : Fin (K + 1) → ℤ}
    (hn0 : ∀ k : Fin (K + 1), 0 < n0 k) (j : ℕ) (k : Fin (K + 1)) :
    0 < greedyPosSwapIter R n0 j k := by
  have hall : ∀ m : Fin (K + 1), 0 < greedyPosSwapIter R n0 j m := by
    induction j with
    | zero => exact hn0
    | succ j ih => exact fun m ↦ greedyPosSwapStep_pos R ih m
  exact hall k

theorem greedyPosSwapIter_sum {K : ℕ} (R : (Fin (K + 1) → ℤ) → ℝ) (n0 : Fin (K + 1) → ℤ)
    (j : ℕ) : ∑ k : Fin (K + 1), greedyPosSwapIter R n0 j k = ∑ k : Fin (K + 1), n0 k := by
  induction j with
  | zero => rfl
  | succ j ih => rw [greedyPosSwapIter_succ, greedyPosSwapStep_sum, ih]

/-- Along `greedyPosSwapIter` from a strictly positive initial allocation `n0`, the induced
`trialCovMatrix` remains positive definite at every iteration `j`. -/
theorem posDef_trialCovMatrix_greedyPosSwapIter {K : ℕ} {V : Fin (K + 1) → ℝ}
    (hV0 : 0 ≤ V 0) (hVpos : ∀ k : Fin K, 0 < V k.succ)
    (R : (Fin (K + 1) → ℤ) → ℝ) {n0 : Fin (K + 1) → ℤ}
    (hn0 : ∀ k : Fin (K + 1), 0 < n0 k) (j : ℕ) :
    (trialCovMatrix V (fun k ↦ (greedyPosSwapIter R n0 j k : ℝ))).PosDef :=
  posDef_trialCovMatrix hV0 hVpos fun k ↦ Int.cast_pos.mpr (greedyPosSwapIter_pos R hn0 j k)

end PositiveSwapping

/-! ### 4. Online Sequential Greedy Design -/

section SequentialGreedy

/-- Deterministic single-arrival greedy rule choosing an arm `k : Fin (K + 1)` that minimizes
`R (n + Pi.single k 1)`. -/
def sequentialGreedyStep {K : ℕ} (R : (Fin (K + 1) → ℝ) → ℝ)
    (n : Fin (K + 1) → ℝ) : Fin (K + 1) :=
  Classical.choose ((Finset.univ : Finset (Fin (K + 1))).exists_min_image
    (fun k ↦ R (n + Pi.single k 1)) Finset.univ_nonempty)

theorem sequentialGreedyStep_def {K : ℕ} (R : (Fin (K + 1) → ℝ) → ℝ)
    (n : Fin (K + 1) → ℝ) :
    sequentialGreedyStep R n =
      Classical.choose ((Finset.univ : Finset (Fin (K + 1))).exists_min_image
        (fun k ↦ R (n + Pi.single k 1)) Finset.univ_nonempty) := by rfl

theorem sequentialGreedyStep_isMin {K : ℕ} (R : (Fin (K + 1) → ℝ) → ℝ)
    (n : Fin (K + 1) → ℝ) (k : Fin (K + 1)) :
    R (n + Pi.single (sequentialGreedyStep R n) 1) ≤ R (n + Pi.single k 1) :=
  (Classical.choose_spec ((Finset.univ : Finset (Fin (K + 1))).exists_min_image
    (fun j ↦ R (n + Pi.single j 1)) Finset.univ_nonempty)).2 k (Finset.mem_univ k)

/-- Exact sample-count update upon appending one arrival assigned to arm `w`. -/
theorem armCount_snoc {N K : ℕ} (W : Fin N → Fin (K + 1)) (w k : Fin (K + 1)) :
    armCount (Fin.snoc W w) k = armCount W k + (Pi.single w (1 : ℕ) : Fin (K + 1) → ℕ) k := by
  rw [armCount_def, armCount_def, Finset.card_filter, Finset.card_filter, Fin.sum_univ_castSucc]
  simp only [Fin.snoc_castSucc, Fin.snoc_last, Pi.single_apply]
  congr 1
  by_cases h : w = k
  · subst h; simp
  · simp [h, Ne.symm h]

theorem armCount_snoc_cast {N K : ℕ} (W : Fin N → Fin (K + 1)) (w k : Fin (K + 1)) :
    (armCount (Fin.snoc W w) k : ℝ) =
      (armCount W k : ℝ) + (Pi.single w (1 : ℝ) : Fin (K + 1) → ℝ) k := by
  rw [armCount_snoc, Nat.cast_add]
  by_cases h : k = w
  · subst h; simp
  · simp [h]

theorem armCount_snoc_pos {N K : ℕ} (W : Fin N → Fin (K + 1))
    (hW : ∀ k : Fin (K + 1), 0 < armCount W k) (w k : Fin (K + 1)) :
    0 < armCount (Fin.snoc W w) k := by
  rw [armCount_snoc]; exact Nat.add_pos_left (hW k) _

theorem armCount_snoc_sequentialGreedyStep_eq {N K : ℕ} (R : (Fin (K + 1) → ℝ) → ℝ)
    (W : Fin N → Fin (K + 1)) :
    let kstar := sequentialGreedyStep R (fun j ↦ (armCount W j : ℝ))
    (fun j ↦ (armCount (Fin.snoc W kstar) j : ℝ)) =
      (fun j ↦ (armCount W j : ℝ)) + Pi.single kstar 1 := by
  intro kstar; ext j; exact armCount_snoc_cast W kstar j

theorem armCount_snoc_sequentialGreedyStep_isMin {N K : ℕ} (R : (Fin (K + 1) → ℝ) → ℝ)
    (W : Fin N → Fin (K + 1)) (k : Fin (K + 1)) :
    let kstar := sequentialGreedyStep R (fun j ↦ (armCount W j : ℝ))
    R (fun j ↦ (armCount (Fin.snoc W kstar) j : ℝ)) ≤
      R (fun j ↦ (armCount (Fin.snoc W k) j : ℝ)) := by
  intro kstar
  have hkstar : (fun j ↦ (armCount (Fin.snoc W kstar) j : ℝ)) =
      (fun j ↦ (armCount W j : ℝ)) + Pi.single kstar 1 :=
    armCount_snoc_sequentialGreedyStep_eq R W
  have hk : (fun j ↦ (armCount (Fin.snoc W k) j : ℝ)) =
      (fun j ↦ (armCount W j : ℝ)) + Pi.single k 1 := by
    ext j; exact armCount_snoc_cast W k j
  rw [hkstar, hk]
  exact sequentialGreedyStep_isMin R (fun j ↦ (armCount W j : ℝ)) k

end SequentialGreedy

/-! ### 5. Intended-Domain Joint Non-Vacuity Witnesses -/

section JointNonVacuity

private lemma lambdaMax_trialCovMatrix_le_of_diag_le {K : ℕ} (hK : 0 < K)
    {V n : Fin (K + 1) → ℝ} (hV0 : 0 ≤ V 0) (hn0 : 0 < n 0)
    {d : ℝ} (hd : ∀ k : Fin K, V k.succ / n k.succ ≤ d) :
    (trialCovMatrix V n).lambdaMax ≤ d + (K : ℝ) * (V 0 / n 0) := by
  refine lambdaMax_le_of_forall_inner_le (isHermitian_trialCovMatrix V n) hK fun x ↦ ?_
  have hinner : ⟪x, (trialCovMatrix V n).toEuclideanLin x⟫ =
      ∑ k : Fin K, (V k.succ / n k.succ) * x k ^ 2 +
        (V 0 / n 0) * (∑ k : Fin K, x k) ^ 2 := by
    rw [PiLp.inner_apply]
    simp only [RCLike.inner_apply, conj_trivial]
    have hmul (i : Fin K) :
        ((trialCovMatrix V n).toEuclideanLin x i) * (x i) =
          (V i.succ / n i.succ) * x i ^ 2 +
            (V 0 / n 0) * x i * ∑ j : Fin K, x j := by
      simp only [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, trialCovMatrix_apply]
      have hterm (j : Fin K) :
          ((if i = j then V j.succ / n j.succ else 0) + V 0 / n 0) * x j =
            (if i = j then (V i.succ / n i.succ) * x i else 0) + (V 0 / n 0) * x j := by
        split_ifs with hij
        · subst hij; ring
        · ring
      simp_rw [hterm, Finset.sum_add_distrib]
      simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, ← Finset.mul_sum]
      ring
    simp_rw [hmul, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum, sq]
    ring
  have h1 : ∑ k : Fin K, (V k.succ / n k.succ) * x k ^ 2 ≤ d * ‖x‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Finset.mul_sum]
    exact Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_right (hd k) (sq_nonneg _)
  have h2 : (∑ k : Fin K, x k) ^ 2 ≤ (K : ℝ) * ‖x‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    simpa using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : Fin K ↦ (1 : ℝ)) x
  have h3 : (V 0 / n 0) * (∑ k : Fin K, x k) ^ 2 ≤ (K : ℝ) * (V 0 / n 0) * ‖x‖ ^ 2 := by
    calc (V 0 / n 0) * (∑ k : Fin K, x k) ^ 2
        ≤ (V 0 / n 0) * ((K : ℝ) * ‖x‖ ^ 2) :=
          mul_le_mul_of_nonneg_left h2 (div_nonneg hV0 hn0.le)
      _ = (K : ℝ) * (V 0 / n 0) * ‖x‖ ^ 2 := by ring
  rw [hinner]
  have hlin : d * ‖x‖ ^ 2 + (K : ℝ) * (V 0 / n 0) * ‖x‖ ^ 2 =
      (d + (K : ℝ) * (V 0 / n 0)) * ‖x‖ ^ 2 := by ring
  linarith

/-- Joint non-vacuity witness with `K = 6` active arms, `N = 1000` units, `V 0 = 1400`,
`V k.succ = 350`, non-trivial `τ ≠ 0`, positive control-heavy integer allocation `n`, and modified
Neyman allocation `neymanAlloc V 1000`, witnessing `bockEstimator_dominates`,
`sureMinEstimator_dominates`, `dimmeryEstimator_dominates_trialCovMatrix`,
`bockMinAlloc_deriv_gt`, and strict positivity of `neymanAlloc V 1000`. -/
theorem joint_nonvacuity_six_arms_thousand_units :
    let K : ℕ := 6
    let N : ℝ := 1000
    let V : Fin 7 → ℝ := fun k ↦ if k = 0 then 1400 else 350
    let n : Fin 7 → ℝ := fun k ↦ if k = 0 then 880 else 20
    let nInt : Fin 7 → ℤ := fun k ↦ if k = 0 then 880 else 20
    let S : Matrix (Fin 6) (Fin 6) ℝ := trialCovMatrix V n
    let τ : EuclideanSpace ℝ (Fin 6) := WithLp.toLp 2 (fun _ : Fin 6 ↦ 1)
    V 0 ≠ V 1 ∧
    τ ≠ 0 ∧
    S.PosDef ∧
    0 < snr S τ ∧
    n ∈ feasibleAllocSet K N ∧
    (posSwapSet nInt).Nonempty ∧
    neymanAlloc V N ∈ feasibleAllocSet K N ∧
    (∀ k : Fin 7, 0 < neymanAlloc V N k) ∧
    2 * S.lambdaMax < S.trace ∧
    4 * S.lambdaMax < S.trace ∧
    Dominates S (bockEstimator S) id ∧
    Dominates S (sureMinEstimator S) id ∧
    ((1 / 2 : ℝ) *
      (Finset.univ.sup' Finset.univ_nonempty fun k : Fin 6 ↦ S k k) *
      (((6 : ℝ) - 2) *
        (Finset.univ.sup' Finset.univ_nonempty fun k : Fin 6 ↦ S k k) +
        4 * S.lambdaMax) ≤ ∑ k : Fin 6, (S k k) ^ 2) ∧
    Dominates S (dimmeryEstimator S) id ∧
    (∃ d0 : ℝ, ∃ dk : Fin 6 → ℝ,
      HasDerivAt (fun t ↦ tildeP (trialCovMatrix V (Function.update (neymanAlloc V N) 0 t)))
        d0 (neymanAlloc V N 0) ∧
      (∀ k : Fin 6, HasDerivAt
        (fun t ↦ tildeP (trialCovMatrix V (Function.update (neymanAlloc V N) k.succ t)))
        (dk k) (neymanAlloc V N k.succ)) ∧
      ∀ k : Fin 6, dk k < d0) := by
  intro K N V n nInt S τ
  have hV_ne : V 0 ≠ V 1 := by simp [V]
  have hτ_ne : τ ≠ 0 := by
    intro h0
    have h := congrFun (congrArg WithLp.ofLp h0) 0
    simp [τ] at h
  have hV0 : 0 < V 0 := by simp [V]
  have hVk : ∀ k : Fin 6, 0 < V k.succ := fun k ↦ by simp [V, Fin.succ_ne_zero k]
  have hVall : ∀ k : Fin 7, 0 < V k := fun k ↦ Fin.cases hV0 hVk k
  have hn_pos : ∀ k : Fin 7, 0 < n k := fun k ↦ by by_cases h : k = 0 <;> simp [n, h]
  have hS : S.PosDef := posDef_trialCovMatrix hV0.le hVk hn_pos
  have hsnr : 0 < snr S τ := mahalanobisForm_pos_of_ne_zero hS hτ_ne
  have hn_feas : n ∈ feasibleAllocSet K N := by
    rw [mem_feasibleAllocSet_iff]
    refine ⟨?_, hn_pos⟩
    rw [Fin.sum_univ_succ]
    simp [n, N, K]; norm_num
  have hposSwap : (posSwapSet nInt).Nonempty := by
    refine posSwapSet_nonempty_of_sum_gt (K := 6) (by omega)
      (fun k ↦ by by_cases h : k = 0 <;> simp [nInt, h]) ?_
    rw [Fin.sum_univ_succ]
    simp [nInt]
  have hNey_feas : neymanAlloc V N ∈ feasibleAllocSet K N :=
    neymanAlloc_mem_feasibleAllocSet (by omega) (by norm_num [N]) hVall
  have hNey_pos : ∀ k : Fin 7, 0 < neymanAlloc V N k := (mem_feasibleAllocSet_iff.mp hNey_feas).2
  have htrace : S.trace = 1260 / 11 := by
    rw [show S = trialCovMatrix V n from rfl, trace_trialCovMatrix]
    have hterm (k : Fin 6) : V k.succ / n k.succ = 35 / 2 := by
      simp [V, n, Fin.succ_ne_zero k]; norm_num
    simp_rw [hterm]
    simp [V, n]
    norm_num
  have hlam_le : S.lambdaMax ≤ 595 / 22 := by
    have hd (k : Fin 6) : V k.succ / n k.succ ≤ 35 / 2 := by
      simp [V, n, Fin.succ_ne_zero k]; norm_num
    have hle := lambdaMax_trialCovMatrix_le_of_diag_le (K := 6) (by omega) hV0.le (hn_pos 0) hd
    have hv0 : V 0 / n 0 = 35 / 22 := by simp [V, n]; norm_num
    rw [hv0] at hle
    linarith
  have hlam_pos : 0 < S.lambdaMax := lambdaMax_pos hS (by omega)
  have hdom2 : 2 * S.lambdaMax < S.trace := by linarith
  have hdom4 : 4 * S.lambdaMax < S.trace := by linarith
  have hdiag (k : Fin 6) : S k k = 210 / 11 := by
    rw [show S = trialCovMatrix V n from rfl, trialCovMatrix_diag]
    simp [V, n, Fin.succ_ne_zero k]; norm_num
  have hsup : (Finset.univ.sup' Finset.univ_nonempty fun k : Fin 6 ↦ S k k) = 210 / 11 := by
    apply le_antisymm
    · exact Finset.sup'_le _ _ fun k _ ↦ by rw [hdiag k]
    · exact le_trans (by rw [hdiag 0])
        (Finset.le_sup' (fun k : Fin 6 ↦ S k k) (Finset.mem_univ 0))
  have hdim_cond :
      (1 / 2 : ℝ) *
        (Finset.univ.sup' Finset.univ_nonempty fun k : Fin 6 ↦ S k k) *
        (((6 : ℝ) - 2) *
          (Finset.univ.sup' Finset.univ_nonempty fun k : Fin 6 ↦ S k k) +
          4 * S.lambdaMax) ≤ ∑ k : Fin 6, (S k k) ^ 2 := by
    rw [hsup]
    simp_rw [hdiag]
    simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    nlinarith
  have hdim_dom : Dominates S (dimmeryEstimator S) id :=
    dimmeryEstimator_dominates_trialCovMatrix (K := 6) (by omega) hV0 hVk hn_pos hdim_cond
  have hlemma6 :
      ∃ d0 : ℝ, ∃ dk : Fin 6 → ℝ,
        HasDerivAt (fun t ↦ tildeP (trialCovMatrix V (Function.update (neymanAlloc V N) 0 t)))
          d0 (neymanAlloc V N 0) ∧
        (∀ k : Fin 6, HasDerivAt
          (fun t ↦ tildeP (trialCovMatrix V (Function.update (neymanAlloc V N) k.succ t)))
          (dk k) (neymanAlloc V N k.succ)) ∧
        ∀ k : Fin 6, dk k < d0 := by
    refine bockMinAlloc_deriv_gt (K := 6) (by omega) (by norm_num [N]) hVall ?_
    have hsupV :
        Finset.univ.sup' Finset.univ_nonempty (fun k : Fin 6 ↦ √(V k.succ)) = √350 := by
      apply le_antisymm
      · exact Finset.sup'_le _ _ fun k _ ↦ by simp [V, Fin.succ_ne_zero k]
      · exact le_trans (by simp [V])
          (Finset.le_sup' (fun k : Fin 6 ↦ √(V k.succ)) (Finset.mem_univ 0))
    have hinfV :
        Finset.univ.inf' Finset.univ_nonempty (fun k : Fin 6 ↦ √(V k.succ)) = √350 := by
      apply le_antisymm
      · exact le_trans (Finset.inf'_le (fun k : Fin 6 ↦ √(V k.succ)) (Finset.mem_univ 0))
          (by simp [V])
      · exact Finset.le_inf' _ _ fun k _ ↦ by simp [V, Fin.succ_ne_zero k]
    rw [hsupV, hinfV, sub_self]
    positivity
  exact ⟨hV_ne, hτ_ne, hS, hsnr, hn_feas, hposSwap, hNey_feas, hNey_pos, hdom2, hdom4,
    bockEstimator_dominates hS hdom2, sureMinEstimator_dominates hS hdom4, hdim_cond, hdim_dom,
    hlemma6⟩

/-- Companion joint non-vacuity witness evaluated directly at `S = neymanCovMatrix V 1000`
(`K = 6`, `N = 1000`, `V 0 = 16`, `V k.succ = 350`), showing all dominance and sensitivity
conditions hold simultaneously at the Neyman covariance matrix itself. -/
theorem joint_nonvacuity_neymanCovMatrix_six_arms_thousand_units :
    let K : ℕ := 6
    let N : ℝ := 1000
    let V : Fin 7 → ℝ := fun k ↦ if k = 0 then 16 else 350
    let S : Matrix (Fin 6) (Fin 6) ℝ := neymanCovMatrix V N
    let τ : EuclideanSpace ℝ (Fin 6) := WithLp.toLp 2 (fun _ : Fin 6 ↦ 1)
    V 0 ≠ V 1 ∧
    τ ≠ 0 ∧
    S.PosDef ∧
    0 < snr S τ ∧
    neymanAlloc V N ∈ feasibleAllocSet K N ∧
    (∀ k : Fin 7, 0 < neymanAlloc V N k) ∧
    2 * S.lambdaMax < S.trace ∧
    4 * S.lambdaMax < S.trace ∧
    Dominates S (bockEstimator S) id ∧
    Dominates S (sureMinEstimator S) id ∧
    Dominates S (dimmeryEstimator S) id := by
  intro K N V S τ
  have hV_ne : V 0 ≠ V 1 := by simp [V]
  have hτ_ne : τ ≠ 0 := by
    intro h0
    have h := congrFun (congrArg WithLp.ofLp h0) 0
    simp [τ] at h
  have hV0 : 0 < V 0 := by simp [V]
  have hVk : ∀ k : Fin 6, 0 < V k.succ := fun k ↦ by simp [V, Fin.succ_ne_zero k]
  have hVall : ∀ k : Fin 7, 0 < V k := fun k ↦ Fin.cases hV0 hVk k
  have hNey_feas : neymanAlloc V N ∈ feasibleAllocSet K N :=
    neymanAlloc_mem_feasibleAllocSet (by omega) (by norm_num [N]) hVall
  have hNey_pos : ∀ k : Fin 7, 0 < neymanAlloc V N k := (mem_feasibleAllocSet_iff.mp hNey_feas).2
  have hS : S.PosDef := by
    rw [show S = trialCovMatrix V (neymanAlloc V N) from neymanCovMatrix_def V N]
    exact posDef_trialCovMatrix hV0.le hVk hNey_pos
  have hsnr : 0 < snr S τ := mahalanobisForm_pos_of_ne_zero hS hτ_ne
  have hs : 0 < neymanScale V N := neymanScale_pos (by omega) (by norm_num [N]) hVall
  have hlam_up : S.lambdaMax ≤ neymanScale V N * (√96 + √350) := by
    have hup := (neyman_lambdaMax_bounds (K := 6) (V := V) (N := N)
      (by omega) (by norm_num [N]) hVall).2
    have hsup :
        Finset.univ.sup' Finset.univ_nonempty (fun k : Fin 6 ↦ √(V k.succ)) = √350 := by
      apply le_antisymm
      · exact Finset.sup'_le _ _ fun k _ ↦ by simp [V, Fin.succ_ne_zero k]
      · exact le_trans (by simp [V])
          (Finset.le_sup' (fun k : Fin 6 ↦ √(V k.succ)) (Finset.mem_univ 0))
    have h96 : ((6 : ℕ) : ℝ) * V 0 = 96 := by simp [V]; norm_num
    rw [h96, hsup] at hup
    exact hup
  have htrace : S.trace = neymanScale V N * (√96 + 6 * √350) := by
    have htr := trace_neymanCovMatrix (K := 6) (V := V) (N := N) (fun k ↦ (hVall k).le)
    have hsum : √(((6 : ℕ) : ℝ) * V 0) + ∑ l : Fin 6, √(V l.succ) = √96 + 6 * √350 := by
      have hV0' : ((6 : ℕ) : ℝ) * V 0 = 96 := by simp [V]; norm_num
      have hVk' : ∀ l : Fin 6, √(V l.succ) = √350 := fun l ↦ by simp [V, Fin.succ_ne_zero l]
      simp_rw [hV0', hVk', Finset.sum_const, Finset.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
    have hns : N * neymanScale V N ^ 2 = neymanScale V N * (√96 + 6 * √350) := by
      rw [neymanScale_def, hsum]
      field_simp [show (N : ℝ) ≠ 0 by norm_num [N]]
    exact htr.trans hns
  have hsqrt_ineq : 3 * √96 < 2 * √350 := by
    have h96_nn : 0 ≤ 3 * √96 := by positivity
    have h350_nn : 0 ≤ 2 * √350 := by positivity
    have hsq : (3 * √96) ^ 2 < (2 * √350) ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num)]
      norm_num
    nlinarith
  have hdom4 : 4 * S.lambdaMax < S.trace := by
    rw [htrace]
    have h1 : 4 * S.lambdaMax ≤ neymanScale V N * (4 * √96 + 4 * √350) := by nlinarith
    have h2 : neymanScale V N * (4 * √96 + 4 * √350) < neymanScale V N * (√96 + 6 * √350) :=
      mul_lt_mul_of_pos_left (by linarith) hs
    linarith
  have hlam_pos : 0 < S.lambdaMax := lambdaMax_pos hS (by omega)
  have hdom2 : 2 * S.lambdaMax < S.trace := by linarith
  have hS_eq := neymanCovMatrix_eq (K := 6) (V := V) (N := N) (by omega) (by norm_num [N]) hVall
  have hdiag (k : Fin 6) : S k k = neymanScale V N * (√350 + √(16 / 6)) := by
    have h := congrFun (congrFun hS_eq k) k
    simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.diagonal_apply, Matrix.of_apply,
      ↓reduceIte, smul_eq_mul, mul_one] at h
    have hVk' : V k.succ = 350 := by simp [V, Fin.succ_ne_zero k]
    have hV0' : V 0 = 16 := by simp [V]
    rw [hVk', hV0'] at h
    exact h
  have hsupS :
      (Finset.univ.sup' Finset.univ_nonempty fun k : Fin 6 ↦ S k k) =
        neymanScale V N * (√350 + √(16 / 6)) := by
    apply le_antisymm
    · exact Finset.sup'_le _ _ fun k _ ↦ by rw [hdiag k]
    · exact le_trans (by rw [hdiag 0])
        (Finset.le_sup' (fun k : Fin 6 ↦ S k k) (Finset.mem_univ 0))
  have hdim_cond :
      (1 / 2 : ℝ) *
        (Finset.univ.sup' Finset.univ_nonempty fun k : Fin 6 ↦ S k k) *
        (((6 : ℝ) - 2) *
          (Finset.univ.sup' Finset.univ_nonempty fun k : Fin 6 ↦ S k k) +
          4 * S.lambdaMax) ≤ ∑ k : Fin 6, (S k k) ^ 2 := by
    rw [hsupS]
    simp_rw [hdiag]
    simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    have hsq_cmp : 4 * √(16 / 6) ≤ √350 := by
      have h1 : (4 * √(16 / 6)) ^ 2 ≤ (√350) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num)]
        norm_num
      nlinarith [Real.sqrt_nonneg (16 / 6), Real.sqrt_nonneg 350]
    have h96_6 : √96 = 6 * √(16 / 6) := by
      have hpos1 : (0 : ℝ) ≤ √96 := Real.sqrt_nonneg 96
      have hpos2 : (0 : ℝ) ≤ 6 * √(16 / 6) := by positivity
      have hsq : (√96) ^ 2 = (6 * √(16 / 6)) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num)]
        norm_num
      nlinarith
    have hlin : 4 * (√350 + √(16 / 6)) + 4 * (√96 + √350) ≤ 12 * (√350 + √(16 / 6)) := by
      rw [h96_6]; linarith
    have hprod1 :
        4 * (neymanScale V N * (√350 + √(16 / 6))) + 4 * S.lambdaMax ≤
          12 * (neymanScale V N * (√350 + √(16 / 6))) := by
      nlinarith
    have hfac_nn : 0 ≤ (1 / 2 : ℝ) * (neymanScale V N * (√350 + √(16 / 6))) := by positivity
    nlinarith
  have hdim_dom : Dominates S (dimmeryEstimator S) id := by
    rw [show S = trialCovMatrix V (neymanAlloc V N) from neymanCovMatrix_def V N] at hdim_cond ⊢
    exact dimmeryEstimator_dominates_trialCovMatrix (K := 6) (by omega) hV0 hVk hNey_pos hdim_cond
  exact ⟨hV_ne, hτ_ne, hS, hsnr, hNey_feas, hNey_pos, hdom2, hdom4,
    bockEstimator_dominates hS hdom2, sureMinEstimator_dominates hS hdom4, hdim_dom⟩

end JointNonVacuity

end Papers.arxiv_2602_07404

end
