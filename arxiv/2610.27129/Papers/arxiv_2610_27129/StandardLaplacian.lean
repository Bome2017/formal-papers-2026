module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elena Yarovaya, "Supercritical Branching
   Random Walks on Nested Lattices", arXiv:2610.27129, https://arxiv.org/abs/2610.27129.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Papers.arxiv_2610_27129.BranchingOperator
public import Papers.arxiv_2610_27129.DimensionMonotonicity
public import Papers.arxiv_2610_27129.GreenFunction
public import Papers.arxiv_2610_27129.HighIntensityAsymptotics
public import Papers.arxiv_2610_27129.NestedWalk

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Papers.arxiv_2610_27129.CubeIntegral

/-!
# Nearest-Neighbor Lattice Walks, Standard Laplacian, and Non-Vacuity Witnesses

Constructs concrete symmetric nearest-neighbor lattice walks on `ℤ ^ d`, establishes the
asymptotic transience `G_0(d, 0) → 0` of the standard `d`-dimensional lattice Laplacian as
`d → ∞`, instantiates `IsBranchingRates` on continuous-time birth-death branching mechanisms,
and verifies joint intended-domain inhabitation of the main theorems of `arXiv:2610.27129`.

## Main declarations

- `Papers.arxiv_2610_27129.isReachableRate_of_unit_steps`: reachability criterion on `ℤ ^ d`
  from strictly positive signed coordinate-step rates.
- `Papers.arxiv_2610_27129.nearestNeighborRate`,
  `Papers.arxiv_2610_27129.isLatticeRateMatrix_nearestNeighborRate`,
  `Papers.arxiv_2610_27129.hasFiniteJumpVariance_nearestNeighborRate`,
  `Papers.arxiv_2610_27129.isNestedConsistent_nearestNeighborRate`,
  `Papers.arxiv_2610_27129.fourierSymbol_nearestNeighborRate`: weighted nearest-neighbor
  symmetric random walks on `ℤ ^ d`.
- `Papers.arxiv_2610_27129.standardLaplacian`,
  `Papers.arxiv_2610_27129.isLatticeRateMatrix_standardLaplacian`,
  `Papers.arxiv_2610_27129.hasFiniteJumpVariance_standardLaplacian`,
  `Papers.arxiv_2610_27129.isNestedConsistent_standardLaplacian`,
  `Papers.arxiv_2610_27129.fourierSymbol_standardLaplacian`,
  `Papers.arxiv_2610_27129.transitionProb_standardLaplacian_zero`,
  `Papers.arxiv_2610_27129.greenFunctionZero_standardLaplacian_le`,
  `Papers.arxiv_2610_27129.tendsto_greenFunctionAtZero_standardLaplacian_zero`,
  `Papers.arxiv_2610_27129.exists_le_criticalIntensity_standardLaplacian`: standard `d`-cube
  Laplacian and `G_0(d, 0) → 0`.
- `Papers.arxiv_2610_27129.birthDeathBranchingRates`,
  `Papers.arxiv_2610_27129.isBranchingRates_birthDeath`,
  `Papers.arxiv_2610_27129.sourceIntensity_birthDeath`: concrete birth-death branching rates
  instantiating `IsBranchingRates` with arbitrary source intensity `birth - death`.
- `Papers.arxiv_2610_27129.standardLaplacian_finite_cutoff`,
  `Papers.arxiv_2610_27129.standardLaplacian_high_intensity`: intended-domain witnesses of
  finite-cutoff dimension monotonicity and high-intensity asymptotics on `standardLaplacian`.

## Source correspondence

- `Nestedlattices.tex` (`arXiv:2610.27129`):
  - Section `\label{S:RW}` (Definition `\label{def:multiRW}`, discussion lines 199–203):
    standard lattice Laplacian as the canonical nested lattice-consistent random walk.
  - Section `\label{S:5}`: concrete birth-death branching mechanism with `β = f'(1)`.
  - Section `\label{S:4}` (Theorem `\label{T:6}`, Corollary `\label{C:1}`, Theorem `\label{T:7}`,
    Corollary `\label{C:3}`): intended-domain verification on `standardLaplacian`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2610_27129

open MeasureTheory Filter Set
open scoped Topology ENNReal BigOperators Real

/-! ### Reachability and Weighted Nearest-Neighbor Lattice Walks -/

section NearestNeighbor

/-- Reachability on `ℤ ^ d` whenever every signed coordinate step `±e_k` has strictly positive
transition rate under a spatially homogeneous rate matrix. -/
theorem isReachableRate_of_unit_steps {d : ℕ}
    {A : (Fin d → ℤ) → (Fin d → ℤ) → ℝ}
    (hhom : ∀ x y, A x y = A 0 (y - x))
    (hstep : ∀ k : Fin d, 0 < A 0 (Pi.single k 1) ∧ 0 < A 0 (-Pi.single k 1))
    (x y : Fin d → ℤ) : IsReachableRate A x y := by
  suffices h : ∀ n : ℕ, ∀ u : Fin d → ℤ,
      (∑ k : Fin d, (y k - u k).natAbs) = n → IsReachableRate A u y from
    h _ x rfl
  intro n
  induction n with
  | zero =>
    intro u hu
    have hxy : u = y := by
      ext k
      have hk : (y k - u k).natAbs = 0 :=
        Nat.eq_zero_of_le_zero <|
          (Finset.single_le_sum (f := fun j : Fin d ↦ (y j - u j).natAbs)
            (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ k)).trans hu.le
      linarith [Int.natAbs_eq_zero.mp hk]
    subst hxy
    exact Relation.ReflTransGen.refl
  | succ n ih =>
    intro u hu
    obtain ⟨k, hk⟩ : ∃ k : Fin d, y k ≠ u k := by
      by_contra hall
      push Not at hall
      have : (∑ k : Fin d, (y k - u k).natAbs) = 0 :=
        Finset.sum_eq_zero fun k _ ↦ by simp [hall k]
      omega
    let s : ℤ := if y k < u k then -1 else 1
    let u' : Fin d → ℤ := u + Pi.single k s
    have hrate : 0 < A u u' := by
      rw [hhom]
      have hsub : u' - u = Pi.single k s := by simp [u']
      rw [hsub]
      dsimp only [s]
      split_ifs
      · simpa [Pi.single_neg] using (hstep k).2
      · exact (hstep k).1
    have hsum' : (∑ j : Fin d, (y j - u' j).natAbs) = n := by
      have hsplit := Finset.add_sum_erase Finset.univ
        (fun j : Fin d ↦ (y j - u j).natAbs) (Finset.mem_univ k)
      have hsplit' := Finset.add_sum_erase Finset.univ
        (fun j : Fin d ↦ (y j - u' j).natAbs) (Finset.mem_univ k)
      have herase :
          ∑ j ∈ Finset.univ.erase k, (y j - u' j).natAbs =
            ∑ j ∈ Finset.univ.erase k, (y j - u j).natAbs :=
        Finset.sum_congr rfl fun j hj ↦ by simp [u', Finset.ne_of_mem_erase hj]
      have hkval : (y k - u' k).natAbs + 1 = (y k - u k).natAbs := by
        have h1 : y k - u' k = y k - u k - s := by
          simp only [u', Pi.add_apply, Pi.single_eq_same]; ring
        rw [h1]
        dsimp only [s]
        split_ifs <;> omega
      omega
    exact Relation.ReflTransGen.head hrate (ih u' hsum')

private lemma pi_single_ne_zero {d : ℕ} (k : Fin d) {m : ℤ} (hm : m ≠ 0) :
    (Pi.single k m : Fin d → ℤ) ≠ 0 := by
  intro h
  exact hm (by simpa using congrFun h k)

private lemma pi_single_one_ne_neg_pi_single_one {d : ℕ} (k j : Fin d) :
    (Pi.single k (1 : ℤ) : Fin d → ℤ) ≠ -Pi.single j (1 : ℤ) := by
  intro h
  have h1 := congrFun h k
  by_cases hkj : k = j
  · subst hkj; simp at h1
  · simp [hkj] at h1

private lemma pi_single_eq_pi_single_of_ne_zero {d : ℕ} {k j : Fin d} {m : ℤ} (hm : m ≠ 0)
    (h : (Pi.single k m : Fin d → ℤ) = Pi.single j m) : k = j := by
  by_contra hkj
  exact hm (by simpa [hkj] using congrFun h k)

/-- Weighted symmetric nearest-neighbor transition rate matrix on `ℤ ^ d`, with jump rate `w k`
along each signed coordinate vector `±e_k` and holding rate `-2 ∑ k, w k`. -/
def nearestNeighborRate {d : ℕ} (w : Fin d → ℝ) (x y : Fin d → ℤ) : ℝ :=
  (if y - x = 0 then -(2 * ∑ k : Fin d, w k) else 0) +
    ∑ k : Fin d,
      ((if y - x = Pi.single k 1 then w k else 0) +
        (if y - x = -Pi.single k 1 then w k else 0))

/-- Definitional unfolding of `nearestNeighborRate`. -/
theorem nearestNeighborRate_def {d : ℕ} (w : Fin d → ℝ) (x y : Fin d → ℤ) :
    nearestNeighborRate w x y =
      (if y - x = 0 then -(2 * ∑ k : Fin d, w k) else 0) +
        ∑ k : Fin d,
          ((if y - x = Pi.single k 1 then w k else 0) +
            (if y - x = -Pi.single k 1 then w k else 0)) := by
  rfl

/-- Diagonal holding rate `a_d(0) = -2 ∑ k, w k` of `nearestNeighborRate w`. -/
theorem reducedRate_nearestNeighborRate_zero {d : ℕ} (w : Fin d → ℝ) :
    reducedRate (nearestNeighborRate w) 0 = -(2 * ∑ k : Fin d, w k) := by
  simp only [reducedRate_def, nearestNeighborRate_def, sub_zero, ↓reduceIte]
  have hsum :
      ∑ k : Fin d,
        ((if (0 : Fin d → ℤ) = Pi.single k 1 then w k else 0) +
          (if (0 : Fin d → ℤ) = -Pi.single k 1 then w k else 0)) = 0 := by
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    have h1 : (0 : Fin d → ℤ) ≠ Pi.single k 1 := (pi_single_ne_zero k one_ne_zero).symm
    have h2 : (0 : Fin d → ℤ) ≠ -Pi.single k 1 := by
      simp
    simp [h1, h2]
  rw [hsum, add_zero]

private lemma nearestNeighborRate_zero_single {d : ℕ} (w : Fin d → ℝ) (k : Fin d) :
    nearestNeighborRate w 0 (Pi.single k 1) = w k := by
  simp only [nearestNeighborRate_def, sub_zero, pi_single_ne_zero k one_ne_zero, ↓reduceIte,
    zero_add]
  rw [Finset.sum_eq_single k]
  · simp [pi_single_one_ne_neg_pi_single_one k k]
  · intro j _ hjk
    have hne : (Pi.single k (1 : ℤ) : Fin d → ℤ) ≠ Pi.single j 1 :=
      fun h ↦ hjk (pi_single_eq_pi_single_of_ne_zero one_ne_zero h).symm
    simp [hne, pi_single_one_ne_neg_pi_single_one k j]
  · intro hk; exact absurd (Finset.mem_univ k) hk

private lemma nearestNeighborRate_zero_neg_single {d : ℕ} (w : Fin d → ℝ) (k : Fin d) :
    nearestNeighborRate w 0 (-Pi.single k 1) = w k := by
  have hne0 : (-(Pi.single k (1 : ℤ) : Fin d → ℤ)) ≠ 0 := by
    simp
  simp only [nearestNeighborRate_def, sub_zero, hne0, ↓reduceIte, zero_add]
  rw [Finset.sum_eq_single k]
  · simp [(pi_single_one_ne_neg_pi_single_one k k).symm]
  · intro j _ hjk
    have hne : (-(Pi.single k (1 : ℤ) : Fin d → ℤ)) ≠ -Pi.single j 1 := by
      intro h
      exact hjk (pi_single_eq_pi_single_of_ne_zero one_ne_zero (neg_inj.mp h)).symm
    simp [(pi_single_one_ne_neg_pi_single_one j k).symm, hne]
  · intro hk; exact absurd (Finset.mem_univ k) hk

private lemma hasSum_nearestNeighborRate {d : ℕ} (w : Fin d → ℝ) (x : Fin d → ℤ) :
    HasSum (fun y : Fin d → ℤ ↦ nearestNeighborRate w x y) 0 := by
  have h0 : HasSum (fun y : Fin d → ℤ ↦ if y - x = 0 then -(2 * ∑ k : Fin d, w k) else 0)
      (-(2 * ∑ k : Fin d, w k)) := by
    refine (hasSum_ite_eq x (-(2 * ∑ k : Fin d, w k))).congr_fun fun y ↦ ?_
    simp [sub_eq_zero]
  have hstep : ∀ k : Fin d,
      HasSum (fun y : Fin d → ℤ ↦
        (if y - x = Pi.single k 1 then w k else 0) +
          (if y - x = -Pi.single k 1 then w k else 0)) (w k + w k) := by
    intro k
    have hp : HasSum (fun y : Fin d → ℤ ↦ if y - x = Pi.single k 1 then w k else 0) (w k) := by
      refine (hasSum_ite_eq (x + Pi.single k 1) (w k)).congr_fun fun y ↦ ?_
      simp [sub_eq_iff_eq_add']
    have hm : HasSum (fun y : Fin d → ℤ ↦ if y - x = -Pi.single k 1 then w k else 0) (w k) := by
      refine (hasSum_ite_eq (x + -Pi.single k 1) (w k)).congr_fun fun y ↦ ?_
      simp [sub_eq_iff_eq_add']
    exact hp.add hm
  have hsum_steps :
      HasSum (fun y : Fin d → ℤ ↦ ∑ k : Fin d,
        ((if y - x = Pi.single k 1 then w k else 0) +
          (if y - x = -Pi.single k 1 then w k else 0)))
        (∑ k : Fin d, (w k + w k)) :=
    hasSum_sum (s := (Finset.univ : Finset (Fin d))) fun k _ ↦ hstep k
  have htot := h0.add hsum_steps
  have hzero : -(2 * ∑ k : Fin d, w k) + ∑ k : Fin d, (w k + w k) = 0 := by
    rw [Finset.sum_add_distrib]; ring
  rw [hzero] at htot
  simpa [nearestNeighborRate_def] using htot

/-- Weighted nearest-neighbor transition rate matrices satisfy all lattice rate matrix axioms
whenever `d ≥ 1` and all coordinate weights are strictly positive. -/
theorem isLatticeRateMatrix_nearestNeighborRate {d : ℕ} (hd : 1 ≤ d)
    {w : Fin d → ℝ} (hw : ∀ k : Fin d, 0 < w k) :
    IsLatticeRateMatrix (nearestNeighborRate w) where
  offDiag_nonneg x y hxy := by
    have hsub : y - x ≠ 0 := sub_ne_zero.mpr (Ne.symm hxy)
    simp only [nearestNeighborRate_def, hsub, ↓reduceIte, zero_add]
    refine Finset.sum_nonneg fun k _ ↦ add_nonneg ?_ ?_
    · split_ifs
      · exact (hw k).le
      · exact le_rfl
    · split_ifs
      · exact (hw k).le
      · exact le_rfl
  diag_neg x := by
    have heq : nearestNeighborRate w x x = reducedRate (nearestNeighborRate w) 0 := by
      simp [reducedRate_def, nearestNeighborRate_def]
    rw [heq, reducedRate_nearestNeighborRate_zero]
    have hpos : 0 < ∑ k : Fin d, w k :=
      Finset.sum_pos (fun k _ ↦ hw k) ⟨⟨0, hd⟩, Finset.mem_univ _⟩
    linarith
  row_summable x := (hasSum_nearestNeighborRate w x).summable
  row_sum_zero x := (hasSum_nearestNeighborRate w x).tsum_eq
  symm x y := by
    simp only [nearestNeighborRate_def]
    have h0 : (y - x = 0) ↔ (x - y = 0) := by rw [sub_eq_zero, sub_eq_zero, eq_comm]
    have h1 : ∀ k : Fin d, (y - x = Pi.single k 1) ↔ (x - y = -Pi.single k 1) := fun k ↦ by
      constructor <;> intro h
      · rw [← neg_sub, h]
      · rw [← neg_sub, ← neg_inj, neg_neg, h]
    have h2 : ∀ k : Fin d, (y - x = -Pi.single k 1) ↔ (x - y = Pi.single k 1) := fun k ↦ by
      constructor <;> intro h
      · rw [← neg_sub, h, neg_neg]
      · rw [← neg_sub, h]
    congr 1
    · simp only [h0]
    · refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp only [h1 k, h2 k, add_comm]
  irreducible x y :=
    isReachableRate_of_unit_steps
      (fun u v ↦ by simp [nearestNeighborRate_def])
      (fun k ↦ ⟨by rw [nearestNeighborRate_zero_single]; exact hw k,
        by rw [nearestNeighborRate_zero_neg_single]; exact hw k⟩)
      x y
  homogeneous x y := by simp [nearestNeighborRate_def]

/-- Every weighted nearest-neighbor lattice walk has finite jump variance. -/
theorem hasFiniteJumpVariance_nearestNeighborRate {d : ℕ} (w : Fin d → ℝ) :
    HasFiniteJumpVariance (nearestNeighborRate w) := by
  let S : Finset (Fin d → ℤ) :=
    Finset.univ.image (fun k : Fin d ↦ (Pi.single k 1 : Fin d → ℤ)) ∪
      Finset.univ.image (fun k : Fin d ↦ -(Pi.single k 1 : Fin d → ℤ))
  refine summable_of_ne_finset_zero (s := S) fun z hz ↦ ?_
  have h1 : ∀ k : Fin d, z ≠ Pi.single k 1 := fun k hk ↦
    hz (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨k, Finset.mem_univ k, hk.symm⟩))
  have h2 : ∀ k : Fin d, z ≠ -Pi.single k 1 := fun k hk ↦
    hz (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨k, Finset.mem_univ k, hk.symm⟩))
  simp only [reducedRate_def, nearestNeighborRate_def, sub_zero]
  have hsum :
      ∑ k : Fin d,
        ((if z = Pi.single k 1 then w k else 0) + (if z = -Pi.single k 1 then w k else 0)) = 0 :=
    Finset.sum_eq_zero fun k _ ↦ by simp [h1 k, h2 k]
  rw [hsum, add_zero]
  split_ifs with hz0
  · subst hz0; simp
  · ring

/-- Exact Fourier symbol `ϕ_d(θ) = ∑_k 2 w_k (cos θ_k - 1)` of `nearestNeighborRate w`. -/
theorem fourierSymbol_nearestNeighborRate {d : ℕ} (w : Fin d → ℝ) (θ : Fin d → ℝ) :
    fourierSymbol (nearestNeighborRate w) θ = ∑ k : Fin d, 2 * w k * (Real.cos (θ k) - 1) := by
  rw [fourierSymbol_def]
  have hdecomp :
      (fun z : Fin d → ℤ ↦
        reducedRate (nearestNeighborRate w) z *
          (Real.cos (∑ i : Fin d, (z i : ℝ) * θ i) - 1)) =
      fun z : Fin d → ℤ ↦
        ∑ k : Fin d,
          ((if z = Pi.single k 1 then w k * (Real.cos (θ k) - 1) else 0) +
            (if z = -Pi.single k 1 then w k * (Real.cos (θ k) - 1) else 0)) := by
    funext z
    simp only [reducedRate_def, nearestNeighborRate_def, sub_zero, add_mul, Finset.sum_mul]
    have h0 :
        (if z = 0 then -(2 * ∑ k : Fin d, w k) else 0) *
          (Real.cos (∑ i : Fin d, (z i : ℝ) * θ i) - 1) = 0 := by
      split_ifs with hz
      · subst hz; simp
      · ring
    rw [h0, zero_add]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    congr 1
    · split_ifs with hz
      · subst hz
        have hdot : ∑ i : Fin d, ((Pi.single k (1 : ℤ) : Fin d → ℤ) i : ℝ) * θ i = θ k := by
          rw [Finset.sum_eq_single k]
          · simp
          · intro i _ hik; simp [hik]
          · intro hk; exact absurd (Finset.mem_univ k) hk
        rw [hdot]
      · ring
    · split_ifs with hz
      · subst hz
        have hdot : ∑ i : Fin d, ((-(Pi.single k (1 : ℤ) : Fin d → ℤ)) i : ℝ) * θ i = -θ k := by
          rw [Finset.sum_eq_single k]
          · simp
          · intro i _ hik; simp [hik]
          · intro hk; exact absurd (Finset.mem_univ k) hk
        rw [hdot, Real.cos_neg]
      · ring
  rw [hdecomp]
  have hstep : ∀ k : Fin d,
      HasSum (fun z : Fin d → ℤ ↦
        (if z = Pi.single k 1 then w k * (Real.cos (θ k) - 1) else 0) +
          (if z = -Pi.single k 1 then w k * (Real.cos (θ k) - 1) else 0))
        (2 * w k * (Real.cos (θ k) - 1)) := by
    intro k
    have hp : HasSum (fun z : Fin d → ℤ ↦
        if z = Pi.single k 1 then w k * (Real.cos (θ k) - 1) else 0)
        (w k * (Real.cos (θ k) - 1)) := by
      refine (hasSum_ite_eq (Pi.single k (1 : ℤ)) (w k * (Real.cos (θ k) - 1))).congr_fun
        fun z ↦ ?_
      by_cases hz : z = Pi.single k (1 : ℤ) <;> simp [hz]
    have hm : HasSum (fun z : Fin d → ℤ ↦
        if z = -Pi.single k 1 then w k * (Real.cos (θ k) - 1) else 0)
        (w k * (Real.cos (θ k) - 1)) := by
      refine (hasSum_ite_eq (-Pi.single k (1 : ℤ)) (w k * (Real.cos (θ k) - 1))).congr_fun
        fun z ↦ ?_
      by_cases hz : z = -Pi.single k (1 : ℤ) <;> simp [hz]
    have hadd := hp.add hm
    have hval : w k * (Real.cos (θ k) - 1) + w k * (Real.cos (θ k) - 1) =
        2 * w k * (Real.cos (θ k) - 1) := by ring
    rwa [hval] at hadd
  have hs := hasSum_sum (s := (Finset.univ : Finset (Fin d))) fun k _ ↦ hstep k
  exact hs.tsum_eq

private lemma snoc_zero_eq_pi_single_iff {d : ℕ} (x : Fin d → ℤ) (i : Fin d) (s : ℤ) :
    (Fin.snoc (α := fun _ ↦ ℤ) x 0 : Fin (d + 1) → ℤ) = Pi.single i.castSucc s ↔
      x = Pi.single i s := by
  constructor
  · intro h
    ext j
    have hj := congrFun h j.castSucc
    by_cases hji : j = i
    · subst hji; simpa using hj
    · have hne : j.castSucc ≠ i.castSucc := fun hc ↦ hji (Fin.castSucc_injective d hc)
      simpa [hji, hne] using hj
  · intro h
    ext j
    refine Fin.lastCases ?_ (fun j' ↦ ?_) j
    · have hne : Fin.last d ≠ i.castSucc := (Fin.castSucc_lt_last i).ne'
      simp [hne]
    · by_cases hji : j' = i
      · subst hji; simp [h]
      · have hne : j'.castSucc ≠ i.castSucc := fun hc ↦ hji (Fin.castSucc_injective d hc)
        simp [h, hji, hne]

/-- Nested lattice consistency for a family of weighted nearest-neighbor walks whose coordinate
weights are preserved under `Fin.castSucc`. -/
theorem isNestedConsistent_nearestNeighborRate
    {w : (d : ℕ) → Fin d → ℝ}
    (hw : ∀ d : ℕ, ∀ i : Fin d, w (d + 1) i.castSucc = w d i) :
    IsNestedConsistent (fun d ↦ nearestNeighborRate (w d)) := by
  intro d _ x hx
  have hsnoc_ne : (Fin.snoc (α := fun _ ↦ ℤ) x 0 : Fin (d + 1) → ℤ) ≠ 0 := fun h ↦
    hx (funext fun i ↦ by simpa using congrFun h i.castSucc)
  simp only [reducedRate_def, nearestNeighborRate_def, sub_zero, hx, hsnoc_ne, ↓reduceIte, zero_add]
  rw [Fin.sum_univ_castSucc]
  have hlast_pos : (Fin.snoc (α := fun _ ↦ ℤ) x 0 : Fin (d + 1) → ℤ) ≠
      Pi.single (Fin.last d) (1 : ℤ) := fun h ↦ by
    have := congrFun h (Fin.last d); simp at this
  have hlast_neg : (Fin.snoc (α := fun _ ↦ ℤ) x 0 : Fin (d + 1) → ℤ) ≠
      -Pi.single (Fin.last d) (1 : ℤ) := fun h ↦ by
    have := congrFun h (Fin.last d); simp at this
  rw [ite_eq_right_iff.mpr fun h ↦ absurd h hlast_pos,
    ite_eq_right_iff.mpr fun h ↦ absurd h hlast_neg, add_zero, add_zero]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hp := snoc_zero_eq_pi_single_iff x i 1
  have hm : (Fin.snoc (α := fun _ ↦ ℤ) x 0 : Fin (d + 1) → ℤ) = -Pi.single i.castSucc (1 : ℤ) ↔
      x = -Pi.single i 1 := by
    simpa [Pi.single_neg] using snoc_zero_eq_pi_single_iff x i (-1)
  simp only [hp, hm, hw d i]

end NearestNeighbor

/-! ### Standard Lattice Laplacian and `G_0(d, 0) → 0` -/

section StandardLaplacian

/-- The `d`-dimensional nearest-neighbor standard lattice Laplacian rate matrix on `ℤ ^ d`,
with unit rates `1` along each signed coordinate vector `±e_k` and holding rate `-2d`. -/
def standardLaplacian (d : ℕ) : (Fin d → ℤ) → (Fin d → ℤ) → ℝ :=
  nearestNeighborRate (fun _ : Fin d ↦ (1 : ℝ))

/-- Explicit coordinate formula for `standardLaplacian`. -/
theorem standardLaplacian_def (d : ℕ) (x y : Fin d → ℤ) :
    standardLaplacian d x y =
      (if y - x = 0 then -(2 * (d : ℝ)) else 0) +
        ∑ k : Fin d,
          ((if y - x = Pi.single k 1 then (1 : ℝ) else 0) +
            (if y - x = -Pi.single k 1 then (1 : ℝ) else 0)) := by
  simp [standardLaplacian, nearestNeighborRate_def]

/-- Diagonal holding rate `a_d(0) = -2d` of the standard lattice Laplacian. -/
theorem reducedRate_standardLaplacian_zero (d : ℕ) :
    reducedRate (standardLaplacian d) 0 = -(2 * (d : ℝ)) := by
  rw [standardLaplacian, reducedRate_nearestNeighborRate_zero]
  simp

/-- The standard lattice Laplacian on `ℤ ^ d` satisfies the lattice rate matrix axioms for
`d ≥ 1`. -/
theorem isLatticeRateMatrix_standardLaplacian {d : ℕ} (hd : 1 ≤ d) :
    IsLatticeRateMatrix (standardLaplacian d) :=
  isLatticeRateMatrix_nearestNeighborRate hd fun _ ↦ zero_lt_one

/-- The standard lattice Laplacian has finite jump variance in every dimension `d`. -/
theorem hasFiniteJumpVariance_standardLaplacian (d : ℕ) :
    HasFiniteJumpVariance (standardLaplacian d) :=
  hasFiniteJumpVariance_nearestNeighborRate _

/-- The family of standard lattice Laplacians is nested lattice-consistent across dimensions. -/
theorem isNestedConsistent_standardLaplacian :
    IsNestedConsistent standardLaplacian :=
  isNestedConsistent_nearestNeighborRate (w := fun _ _ ↦ (1 : ℝ)) fun _ _ ↦ rfl

/-- Exact Fourier symbol `ϕ_d(θ) = ∑_k 2 (cos θ_k - 1)` of the standard lattice Laplacian. -/
theorem fourierSymbol_standardLaplacian (d : ℕ) (θ : Fin d → ℝ) :
    fourierSymbol (standardLaplacian d) θ = ∑ k : Fin d, 2 * (Real.cos (θ k) - 1) := by
  rw [standardLaplacian, fourierSymbol_nearestNeighborRate]
  simp

private lemma cubeAvg_mul_last (d : ℕ) (f : (Fin d → ℝ) → ℝ) (g : ℝ → ℝ) :
    cubeAvg (d + 1) (fun θ ↦ f (Fin.init θ) * g (θ (Fin.last d))) =
      cubeAvg d f * ((2 * Real.pi)⁻¹ * ∫ u in Set.Icc (-Real.pi) Real.pi, g u) := by
  let e : (Fin (d + 1) → ℝ) ≃ᵐ ℝ × (Fin d → ℝ) :=
    MeasurableEquiv.piFinSuccAbove (fun _ ↦ ℝ) (Fin.last d)
  have hem : MeasurePreserving e.symm volume volume :=
    (volume_preserving_piFinSuccAbove (fun _ : Fin (d + 1) ↦ ℝ) (Fin.last d)).symm _
  have hpre : e.symm ⁻¹' fourierCube (d + 1) =
      Set.Icc (-Real.pi) Real.pi ×ˢ fourierCube d := by
    ext ⟨u, η⟩
    simp only [Set.mem_preimage, mem_fourierCube_iff, Set.mem_prod, e,
      MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv]
    constructor
    · intro h
      exact ⟨by simpa using h (Fin.last d), fun i ↦ by simpa using h i.castSucc⟩
    · intro ⟨hu, hη⟩ j
      refine Fin.lastCases (by simpa using hu) (fun i ↦ by simpa using hη i) j
  have hcomp :
      (fun p : ℝ × (Fin d → ℝ) ↦ f (Fin.init (e.symm p)) * g ((e.symm p) (Fin.last d))) =
        fun p : ℝ × (Fin d → ℝ) ↦ g p.1 * f p.2 := by
    funext ⟨u, η⟩
    have hinit : Fin.init (e.symm (u, η)) = η := funext fun i ↦ by simp [e, Fin.init]
    have hlast : (e.symm (u, η)) (Fin.last d) = u := by simp [e]
    rw [hinit, hlast, mul_comm]
  have hint_eq :
      ∫ θ in fourierCube (d + 1), f (Fin.init θ) * g (θ (Fin.last d)) =
        (∫ u in Set.Icc (-Real.pi) Real.pi, g u) * (∫ η in fourierCube d, f η) := by
    rw [← hem.setIntegral_preimage_emb e.symm.measurableEmbedding _ (fourierCube (d + 1)),
      hpre, hcomp, Measure.volume_eq_prod, ← Measure.prod_restrict]
    exact MeasureTheory.integral_prod_mul g f
  rw [cubeAvg_def, cubeAvg_def, hint_eq]
  rw [Nat.cast_add, Nat.cast_one, neg_add, Real.rpow_add Real.two_pi_pos, Real.rpow_neg_one]
  ring

private lemma transitionProb_standardLaplacian_one_eq (t : ℝ) :
    transitionProb (standardLaplacian 1) t 0 =
      (2 * Real.pi)⁻¹ * ∫ u in Set.Icc (-Real.pi) Real.pi, Real.exp (2 * t * (Real.cos u - 1)) := by
  have hfn :
      (fun θ : Fin 1 → ℝ ↦
        Real.exp (t * fourierSymbol (standardLaplacian 1) θ) * Real.cos (latticeInner 0 θ)) =
      fun θ : Fin 1 → ℝ ↦
        (fun _ : Fin 0 → ℝ ↦ (1 : ℝ)) (Fin.init θ) *
          (fun u : ℝ ↦ Real.exp (2 * t * (Real.cos u - 1))) (θ (Fin.last 0)) := by
    funext θ
    rw [fourierSymbol_standardLaplacian, latticeInner_zero_left, Real.cos_zero, mul_one, one_mul]
    simp only [Fin.sum_univ_one, Fin.last_zero]
    congr 1
    ring
  rw [transitionProb_def, hfn]
  have hmul := cubeAvg_mul_last 0 (fun _ : Fin 0 → ℝ ↦ (1 : ℝ))
    (fun u : ℝ ↦ Real.exp (2 * t * (Real.cos u - 1)))
  simpa [cubeAvg_const] using hmul

/-- Product factorization `p_d(t, 0) = p_1(t, 0) ^ d` of the return probability of the standard
lattice Laplacian. -/
theorem transitionProb_standardLaplacian_zero (d : ℕ) (t : ℝ) :
    transitionProb (standardLaplacian d) t 0 = (transitionProb (standardLaplacian 1) t 0) ^ d := by
  induction d with
  | zero =>
    rw [pow_zero, transitionProb_def]
    have hfn :
        (fun θ : Fin 0 → ℝ ↦
          Real.exp (t * fourierSymbol (standardLaplacian 0) θ) * Real.cos (latticeInner 0 θ)) =
        fun _ ↦ (1 : ℝ) := by
      funext θ
      rw [latticeInner_zero_left, fourierSymbol_standardLaplacian]
      simp
    rw [hfn, cubeAvg_const]
  | succ d ih =>
    rw [pow_succ, ← ih, transitionProb_standardLaplacian_one_eq, transitionProb_def]
    let f : (Fin d → ℝ) → ℝ := fun η ↦ Real.exp (t * fourierSymbol (standardLaplacian d) η)
    let g : ℝ → ℝ := fun u ↦ Real.exp (2 * t * (Real.cos u - 1))
    have hfn :
        (fun θ : Fin (d + 1) → ℝ ↦
          Real.exp (t * fourierSymbol (standardLaplacian (d + 1)) θ) *
            Real.cos (latticeInner 0 θ)) =
        fun θ : Fin (d + 1) → ℝ ↦ f (Fin.init θ) * g (θ (Fin.last d)) := by
      funext θ
      dsimp only [f, g]
      rw [latticeInner_zero_left, Real.cos_zero, mul_one,
        fourierSymbol_standardLaplacian (d + 1), fourierSymbol_standardLaplacian d,
        Fin.sum_univ_castSucc, mul_add, Real.exp_add]
      have hinit_sum :
          (∑ i : Fin d, 2 * (Real.cos (θ i.castSucc) - 1)) =
            ∑ i : Fin d, 2 * (Real.cos (Fin.init θ i) - 1) := rfl
      rw [hinit_sum]
      congr 2
      ring
    rw [hfn, cubeAvg_mul_last d f g]
    congr 1
    rw [transitionProb_def]
    congr 1
    funext η
    dsimp only [f]
    rw [latticeInner_zero_left, Real.cos_zero, mul_one]

private lemma transitionProb_standardLaplacian_one_nonneg (t : ℝ) :
    0 ≤ transitionProb (standardLaplacian 1) t 0 := by
  rw [transitionProb_standardLaplacian_one_eq]
  exact mul_nonneg (inv_nonneg.mpr Real.two_pi_pos.le)
    (setIntegral_nonneg measurableSet_Icc fun _ _ ↦ (Real.exp_pos _).le)

private lemma transitionProb_standardLaplacian_one_le_one {t : ℝ} (ht : 0 ≤ t) :
    transitionProb (standardLaplacian 1) t 0 ≤ 1 := by
  rw [transitionProb_standardLaplacian_one_eq]
  have hint_g : IntegrableOn (fun u : ℝ ↦ Real.exp (2 * t * (Real.cos u - 1)))
      (Set.Icc (-Real.pi) Real.pi) :=
    (Real.continuous_exp.comp
      (continuous_const.mul
        (Real.continuous_cos.sub continuous_const))).continuousOn.integrableOn_Icc
  have hle :
      ∫ u in Set.Icc (-Real.pi) Real.pi, Real.exp (2 * t * (Real.cos u - 1)) ≤
        ∫ _ in Set.Icc (-Real.pi) Real.pi, (1 : ℝ) :=
    setIntegral_mono_on hint_g (integrableOn_const (hs := measure_Icc_lt_top.ne))
      measurableSet_Icc fun u _ ↦
        Real.exp_le_one_iff.mpr
          (mul_nonpos_of_nonneg_of_nonpos (by linarith) (sub_nonpos.mpr (Real.cos_le_one u)))
  have h1 : ∫ _ in Set.Icc (-Real.pi) Real.pi, (1 : ℝ) = 2 * Real.pi := by
    rw [setIntegral_const, smul_eq_mul, mul_one, Measure.real_def, Real.volume_Icc,
      sub_neg_eq_add, ← two_mul, ENNReal.toReal_ofReal Real.two_pi_pos.le]
  rw [h1] at hle
  calc
    (2 * Real.pi)⁻¹ * ∫ u in Set.Icc (-Real.pi) Real.pi, Real.exp (2 * t * (Real.cos u - 1)) ≤
        (2 * Real.pi)⁻¹ * (2 * Real.pi) :=
      mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr Real.two_pi_pos.le)
    _ = 1 := inv_mul_cancel₀ Real.two_pi_pos.ne'

private lemma transitionProb_standardLaplacian_one_le_rational {t : ℝ} (ht : 0 ≤ t) :
    transitionProb (standardLaplacian 1) t 0 ≤ 3 / 4 + (1 / 4) * (1 + 2 * t)⁻¹ := by
  let g : ℝ → ℝ := fun u ↦ Real.exp (2 * t * (Real.cos u - 1))
  have hg_cont : Continuous g :=
    Real.continuous_exp.comp (continuous_const.mul (Real.continuous_cos.sub continuous_const))
  rw [transitionProb_standardLaplacian_one_eq, MeasureTheory.integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos] : -Real.pi ≤ Real.pi)]
  have hsplit := (intervalIntegral.integral_add_adjacent_intervals
    (hg_cont.intervalIntegrable (μ := volume) (-Real.pi) (Real.pi / 2))
    (hg_cont.intervalIntegrable (μ := volume) (Real.pi / 2) Real.pi)).symm
  have hleft : ∫ u in (-Real.pi)..(Real.pi / 2), g u ≤ (3 / 2) * Real.pi := by
    have h1 := intervalIntegral.integral_mono_on (by linarith [Real.pi_pos])
      (hg_cont.intervalIntegrable (μ := volume) (-Real.pi) (Real.pi / 2))
      intervalIntegrable_const fun u _ ↦
        Real.exp_le_one_iff.mpr
          (mul_nonpos_of_nonneg_of_nonpos (by linarith) (sub_nonpos.mpr (Real.cos_le_one u)))
    rw [intervalIntegral.integral_const, smul_eq_mul, mul_one] at h1
    linarith
  have hright : ∫ u in (Real.pi / 2)..Real.pi, g u ≤ (Real.pi / 2) * (1 + 2 * t)⁻¹ := by
    have h1 := intervalIntegral.integral_mono_on (by linarith [Real.pi_pos])
      (hg_cont.intervalIntegrable (μ := volume) (Real.pi / 2) Real.pi)
      intervalIntegrable_const fun u hu ↦ by
        have hcos : Real.cos u ≤ 0 :=
          Real.cos_nonpos_of_pi_div_two_le_of_le hu.1 (by linarith [hu.2, Real.pi_pos])
        have hexp : g u ≤ Real.exp (-(2 * t)) := Real.exp_le_exp.mpr (by nlinarith)
        have hinv : Real.exp (-(2 * t)) ≤ (1 + 2 * t)⁻¹ := by
          rw [Real.exp_neg]
          exact inv_anti₀ (by linarith) (by linarith [Real.add_one_le_exp (2 * t)])
        exact hexp.trans hinv
    rw [intervalIntegral.integral_const, smul_eq_mul] at h1
    linarith
  have hsum : ∫ u in (-Real.pi)..Real.pi, g u ≤
      (3 / 2) * Real.pi + (Real.pi / 2) * (1 + 2 * t)⁻¹ := by
    rw [hsplit]; exact add_le_add hleft hright
  calc
    (2 * Real.pi)⁻¹ * ∫ u in (-Real.pi)..Real.pi, g u ≤
        (2 * Real.pi)⁻¹ * ((3 / 2) * Real.pi + (Real.pi / 2) * (1 + 2 * t)⁻¹) :=
      mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr Real.two_pi_pos.le)
    _ = 3 / 4 + (1 / 4) * (1 + 2 * t)⁻¹ := by
      field_simp [Real.pi_pos.ne']
      ring

private lemma transitionProb_standardLaplacian_one_le_exp {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    transitionProb (standardLaplacian 1) t 0 ≤ Real.exp (-t / 6) := by
  have h1 := transitionProb_standardLaplacian_one_le_rational ht0
  have hpos : 0 < 1 + 2 * t := by linarith
  have h2 : 3 / 4 + (1 / 4) * (1 + 2 * t)⁻¹ ≤ 1 - t / 6 := by
    have hmul : (3 / 4 + (1 / 4) * (1 + 2 * t)⁻¹) * (1 + 2 * t) ≤ (1 - t / 6) * (1 + 2 * t) := by
      have hlhs : (3 / 4 + (1 / 4) * (1 + 2 * t)⁻¹) * (1 + 2 * t) =
          (3 / 4) * (1 + 2 * t) + 1 / 4 := by
        field_simp [hpos.ne']
      rw [hlhs]
      nlinarith
    exact le_of_mul_le_mul_right hmul hpos
  exact h1.trans (h2.trans (by linarith [Real.add_one_le_exp (-t / 6)]))

private lemma transitionProb_standardLaplacian_one_le_five_sixths {t : ℝ} (ht : 1 ≤ t) :
    transitionProb (standardLaplacian 1) t 0 ≤ 5 / 6 := by
  have h1 := transitionProb_standardLaplacian_one_le_rational (by linarith)
  have hinv : (1 + 2 * t)⁻¹ ≤ (3 : ℝ)⁻¹ := inv_anti₀ (by norm_num) (by linarith)
  linarith

private lemma transitionProb_standardLaplacian_one_le_rpow {t : ℝ} (ht : 1 ≤ t) :
    transitionProb (standardLaplacian 1) t 0 ≤ 2 * t ^ (-(1 / 3 : ℝ)) := by
  have ht_pos : 0 < t := by linarith
  let g : ℝ → ℝ := fun u ↦ Real.exp (2 * t * (Real.cos u - 1))
  have hg_cont : Continuous g :=
    Real.continuous_exp.comp (continuous_const.mul (Real.continuous_cos.sub continuous_const))
  let r : ℝ := Real.pi * t ^ (-(1 / 3 : ℝ))
  have ht_rpow_le_one : t ^ (-(1 / 3 : ℝ)) ≤ 1 := by
    rw [Real.rpow_neg ht_pos.le]
    exact inv_le_one_of_one_le₀ (Real.one_le_rpow ht (by norm_num))
  have hr_pos : 0 < r := mul_pos Real.pi_pos (Real.rpow_pos_of_pos ht_pos _)
  have hr_le_pi : r ≤ Real.pi := mul_le_of_le_one_right Real.pi_pos.le ht_rpow_le_one
  have htail_bound : ∀ u ∈ Set.Icc (-Real.pi) Real.pi, r ≤ |u| →
      g u ≤ (1 / 4) * t ^ (-(1 / 3 : ℝ)) := by
    intro u hu hru
    have hcos_lb : (2 / Real.pi ^ 2) * r ^ 2 ≤ 1 - Real.cos u := by
      have hsq : r ^ 2 ≤ |u| ^ 2 := by nlinarith
      calc
        (2 / Real.pi ^ 2) * r ^ 2 ≤ (2 / Real.pi ^ 2) * |u| ^ 2 :=
          mul_le_mul_of_nonneg_left hsq (by positivity)
        _ = (2 / Real.pi ^ 2) * distToTwoPiZ u ^ 2 := by rw [distToTwoPiZ_eq_abs_of_mem_Icc hu]
        _ ≤ 1 - Real.cos u := one_sub_cos_ge_distToTwoPiZ_sq u
    have hr_sq : (2 / Real.pi ^ 2) * r ^ 2 = 2 * t ^ (-(2 / 3 : ℝ)) := by
      have hp : (t ^ (-(1 / 3 : ℝ))) ^ 2 = t ^ (-(2 / 3 : ℝ)) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul ht_pos.le]; norm_num
      dsimp only [r]
      rw [mul_pow, hp]
      field_simp [Real.pi_pos.ne']
    have hpow : t * t ^ (-(2 / 3 : ℝ)) = t ^ (1 / 3 : ℝ) := by
      have h1 : t ^ (1 : ℝ) * t ^ (-(2 / 3 : ℝ)) = t ^ (1 / 3 : ℝ) := by
        rw [← Real.rpow_add ht_pos]; norm_num
      simpa using h1
    have harg_ub : 2 * t * (Real.cos u - 1) ≤ -(4 * t ^ (1 / 3 : ℝ)) := by
      have hmul := mul_le_mul_of_nonneg_left hcos_lb (by linarith : 0 ≤ 2 * t)
      rw [hr_sq] at hmul
      linarith [hpow]
    have hinv : Real.exp (-(4 * t ^ (1 / 3 : ℝ))) ≤ (4 * t ^ (1 / 3 : ℝ))⁻¹ := by
      rw [Real.exp_neg]
      exact inv_anti₀ (by positivity) (by linarith [Real.add_one_le_exp (4 * t ^ (1 / 3 : ℝ))])
    have hrew : (4 * t ^ (1 / 3 : ℝ))⁻¹ = (1 / 4) * t ^ (-(1 / 3 : ℝ)) := by
      rw [mul_inv, Real.rpow_neg ht_pos.le]; ring
    exact (Real.exp_le_exp.mpr harg_ub).trans (hinv.trans_eq hrew)
  rw [transitionProb_standardLaplacian_one_eq, MeasureTheory.integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos] : -Real.pi ≤ Real.pi)]
  have hsplit1 := (intervalIntegral.integral_add_adjacent_intervals
    (hg_cont.intervalIntegrable (μ := volume) (-Real.pi) (-r))
    (hg_cont.intervalIntegrable (μ := volume) (-r) Real.pi)).symm
  have hsplit2 := (intervalIntegral.integral_add_adjacent_intervals
    (hg_cont.intervalIntegrable (μ := volume) (-r) r)
    (hg_cont.intervalIntegrable (μ := volume) r Real.pi)).symm
  have hmid : ∫ u in (-r)..r, g u ≤ 2 * r := by
    have h1 := intervalIntegral.integral_mono_on (by linarith)
      (hg_cont.intervalIntegrable (μ := volume) (-r) r) intervalIntegrable_const fun u _ ↦
        Real.exp_le_one_iff.mpr
          (mul_nonpos_of_nonneg_of_nonpos (by linarith) (sub_nonpos.mpr (Real.cos_le_one u)))
    rw [intervalIntegral.integral_const, smul_eq_mul, mul_one] at h1
    linarith
  have hleft : ∫ u in (-Real.pi)..(-r), g u ≤
      (Real.pi - r) * ((1 / 4) * t ^ (-(1 / 3 : ℝ))) := by
    have h1 := intervalIntegral.integral_mono_on (by linarith)
      (hg_cont.intervalIntegrable (μ := volume) (-Real.pi) (-r))
      intervalIntegrable_const fun u hu ↦
        htail_bound u ⟨hu.1, by linarith [hu.2, hr_pos, Real.pi_pos]⟩
          (by rw [abs_of_nonpos (by linarith [hu.2, hr_pos])]; linarith [hu.2])
    rw [intervalIntegral.integral_const, smul_eq_mul] at h1
    linarith
  have hright : ∫ u in r..Real.pi, g u ≤
      (Real.pi - r) * ((1 / 4) * t ^ (-(1 / 3 : ℝ))) := by
    have h1 := intervalIntegral.integral_mono_on hr_le_pi
      (hg_cont.intervalIntegrable (μ := volume) r Real.pi)
      intervalIntegrable_const fun u hu ↦
        htail_bound u ⟨by linarith [hu.1, hr_pos, Real.pi_pos], hu.2⟩
          (by rw [abs_of_nonneg (by linarith [hu.1, hr_pos])]; exact hu.1)
    rw [intervalIntegral.integral_const, smul_eq_mul] at h1
    exact h1
  have hsum : ∫ u in (-Real.pi)..Real.pi, g u ≤
      2 * Real.pi * t ^ (-(1 / 3 : ℝ)) + 2 * Real.pi * ((1 / 4) * t ^ (-(1 / 3 : ℝ))) := by
    rw [hsplit1, hsplit2]
    have hl : (Real.pi - r) * ((1 / 4) * t ^ (-(1 / 3 : ℝ))) ≤
        Real.pi * ((1 / 4) * t ^ (-(1 / 3 : ℝ))) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    dsimp only [r] at hmid
    linarith
  calc
    (2 * Real.pi)⁻¹ * ∫ u in (-Real.pi)..Real.pi, g u ≤
        (2 * Real.pi)⁻¹ *
          (2 * Real.pi * t ^ (-(1 / 3 : ℝ)) + 2 * Real.pi * ((1 / 4) * t ^ (-(1 / 3 : ℝ)))) :=
      mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr Real.two_pi_pos.le)
    _ = (5 / 4) * t ^ (-(1 / 3 : ℝ)) := by field_simp [Real.pi_pos.ne']; ring
    _ ≤ 2 * t ^ (-(1 / 3 : ℝ)) := by
      have hpos := Real.rpow_pos_of_pos ht_pos (-(1 / 3 : ℝ))
      linarith

/-- Explicit quantitative upper bound on the diagonal Green's function `G_λ(d, 0)` of the standard
lattice Laplacian for `d ≥ 7` and `λ > 0`. -/
theorem greenFunctionZero_standardLaplacian_le {d : ℕ} (hd : 7 ≤ d) {lam : ℝ} (hlam : 0 < lam) :
    greenFunctionZero (standardLaplacian d) lam ≤ 6 / (d : ℝ) + 64 * (5 / 6 : ℝ) ^ (d - 6) := by
  have hd1 : 1 ≤ d := by omega
  have hA := isLatticeRateMatrix_standardLaplacian hd1
  rw [← greenFunction_zero_eq, ← integral_exp_mul_transitionProb hA hlam 0]
  simp_rw [transitionProb_standardLaplacian_zero d]
  let p : ℝ → ℝ := fun t ↦ transitionProb (standardLaplacian 1) t 0
  have hp_diff : Differentiable ℝ p := fun t ↦
    (hasDerivAt_transitionProb (isLatticeRateMatrix_standardLaplacian le_rfl) t 0).differentiableAt
  have hp_cont : Continuous p := hp_diff.continuous
  have hf_int : IntegrableOn (fun t : ℝ ↦ Real.exp (-lam * t) * p t ^ d) (Set.Ioi 0) := by
    refine (integrableOn_exp_mul_Ioi (a := -lam) (by linarith) 0).mono'
      (((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
        (hp_cont.pow d)).aestronglyMeasurable) ?_
    refine (ae_restrict_iff' measurableSet_Ioi).mpr (Filter.Eventually.of_forall fun t ht ↦ ?_)
    have hp0 : 0 ≤ p t := transitionProb_standardLaplacian_one_nonneg t
    have hp1 : p t ≤ 1 := transitionProb_standardLaplacian_one_le_one ht.le
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.exp_pos _).le (pow_nonneg hp0 d))]
    exact mul_le_of_le_one_right (Real.exp_pos _).le (pow_le_one₀ hp0 hp1)
  have hint1 : IntegrableOn (fun t : ℝ ↦ Real.exp (-lam * t) * p t ^ d) (Set.Ioc 0 1) :=
    hf_int.mono_set Set.Ioc_subset_Ioi_self
  have hint2 := hf_int.mono_set (Set.Ioi_subset_Ioi zero_le_one)
  rw [(Set.Ioc_union_Ioi_eq_Ioi zero_le_one).symm,
    setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi hint1 hint2]
  have hpart1 :
      ∫ t in Set.Ioc (0 : ℝ) 1, Real.exp (-lam * t) * p t ^ d ≤ 6 / (d : ℝ) := by
    have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
    let c : ℝ := -(d : ℝ) / 6
    have hc_ne : c ≠ 0 := by dsimp only [c]; linarith
    have hdom_cont : Continuous (fun t : ℝ ↦ Real.exp (c * t)) :=
      Real.continuous_exp.comp (continuous_const.mul continuous_id)
    have hle :
        ∫ t in Set.Ioc (0 : ℝ) 1, Real.exp (-lam * t) * p t ^ d ≤
          ∫ t in Set.Ioc (0 : ℝ) 1, Real.exp (c * t) := by
      refine setIntegral_mono_on hint1
        (hdom_cont.continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self)
        measurableSet_Ioc fun t ht ↦ ?_
      have hexp1 : Real.exp (-lam * t) ≤ 1 :=
        Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith) ht.1.le)
      have hp0 : 0 ≤ p t := transitionProb_standardLaplacian_one_nonneg t
      have hpow : p t ^ d ≤ Real.exp (c * t) := by
        calc
          p t ^ d ≤ (Real.exp (-t / 6)) ^ d :=
            pow_le_pow_left₀ hp0 (transitionProb_standardLaplacian_one_le_exp ht.1.le ht.2) d
          _ = Real.exp ((d : ℝ) * (-t / 6)) := (Real.exp_nat_mul (-t / 6) d).symm
          _ = Real.exp (c * t) := by congr 1; dsimp only [c]; ring
      exact (mul_le_mul hexp1 hpow (pow_nonneg hp0 d) zero_le_one).trans_eq (one_mul _)
    have heval : ∫ t in Set.Ioc (0 : ℝ) 1, Real.exp (c * t) = (Real.exp c - 1) / c := by
      rw [← intervalIntegral.integral_of_le zero_le_one]
      have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
          HasDerivAt (fun s : ℝ ↦ Real.exp (c * s) / c) (Real.exp (c * t)) t := fun t _ ↦ by
        have h1 : HasDerivAt (fun s : ℝ ↦ c * s) c t := by
          simpa using (hasDerivAt_id t).const_mul c
        simpa [mul_div_cancel_right₀ _ hc_ne] using h1.exp.div_const c
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hdom_cont.intervalIntegrable 0 1)]
      simp [sub_div]
    rw [heval] at hle
    have hval_le : (Real.exp c - 1) / c ≤ 6 / (d : ℝ) := by
      have heq : (Real.exp c - 1) / c = (6 / (d : ℝ)) * (1 - Real.exp c) := by
        dsimp only [c]; field_simp [hd_pos.ne']; ring
      rw [heq]
      nlinarith [Real.exp_pos c, div_pos (show (0 : ℝ) < 6 by norm_num) hd_pos]
    exact hle.trans hval_le
  have hpart2 :
      ∫ t in Set.Ioi (1 : ℝ), Real.exp (-lam * t) * p t ^ d ≤ 64 * (5 / 6 : ℝ) ^ (d - 6) := by
    let C : ℝ := 64 * (5 / 6 : ℝ) ^ (d - 6)
    have hdom_int : IntegrableOn (fun t : ℝ ↦ C * t ^ (-2 : ℝ)) (Set.Ioi (1 : ℝ)) :=
      (integrableOn_Ioi_rpow_of_lt (by norm_num) zero_lt_one).const_mul C
    have hle :
        ∫ t in Set.Ioi (1 : ℝ), Real.exp (-lam * t) * p t ^ d ≤
          ∫ t in Set.Ioi (1 : ℝ), C * t ^ (-2 : ℝ) := by
      refine setIntegral_mono_on hint2 hdom_int measurableSet_Ioi fun t ht ↦ ?_
      have ht1 : 1 ≤ t := ht.le
      have ht_pos : 0 < t := by linarith
      have hexp1 : Real.exp (-lam * t) ≤ 1 :=
        Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith) ht_pos.le)
      have hp0 : 0 ≤ p t := transitionProb_standardLaplacian_one_nonneg t
      have hpow_d : p t ^ d ≤ C * t ^ (-2 : ℝ) := by
        have hd_split : d = (d - 6) + 6 := by omega
        conv_lhs => rw [hd_split, pow_add]
        have h1 : p t ^ (d - 6) ≤ (5 / 6 : ℝ) ^ (d - 6) :=
          pow_le_pow_left₀ hp0 (transitionProb_standardLaplacian_one_le_five_sixths ht1) (d - 6)
        have h2 : p t ^ 6 ≤ (2 * t ^ (-(1 / 3 : ℝ))) ^ 6 :=
          pow_le_pow_left₀ hp0 (transitionProb_standardLaplacian_one_le_rpow ht1) 6
        have hpow6 : (t ^ (-(1 / 3 : ℝ))) ^ 6 = t ^ (-2 : ℝ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul ht_pos.le]; norm_num
        have h3 : (2 * t ^ (-(1 / 3 : ℝ))) ^ 6 = 64 * t ^ (-2 : ℝ) := by
          rw [mul_pow, hpow6]; norm_num
        rw [h3] at h2
        calc
          p t ^ (d - 6) * p t ^ 6 ≤ (5 / 6 : ℝ) ^ (d - 6) * (64 * t ^ (-2 : ℝ)) :=
            mul_le_mul h1 h2 (pow_nonneg hp0 6) (by positivity)
          _ = C * t ^ (-2 : ℝ) := by dsimp only [C]; ring
      exact (mul_le_mul hexp1 hpow_d (pow_nonneg hp0 d) zero_le_one).trans_eq (one_mul _)
    have heval : ∫ t in Set.Ioi (1 : ℝ), C * t ^ (-2 : ℝ) = C := by
      rw [integral_const_mul, integral_Ioi_rpow_of_lt (by norm_num) zero_lt_one]; norm_num
    rw [heval] at hle
    exact hle
  exact add_le_add hpart1 hpart2

/-- Quantitative upper bound on `G_0(d, 0)` for the standard lattice Laplacian in dimensions
`d ≥ 7`. -/
theorem greenFunctionAtZero_standardLaplacian_le {d : ℕ} (hd : 7 ≤ d) :
    greenFunctionAtZero (standardLaplacian d) ≤
      ENNReal.ofReal (6 / (d : ℝ) + 64 * (5 / 6 : ℝ) ^ (d - 6)) := by
  rw [greenFunctionAtZero_def]
  exact iSup₂_le fun lam hlam ↦
    ENNReal.ofReal_le_ofReal (greenFunctionZero_standardLaplacian_le hd hlam)

/-- The return Green's function at zero `G_0(d, 0)` of the standard lattice Laplacian vanishes as
the lattice dimension `d → ∞`. -/
theorem tendsto_greenFunctionAtZero_standardLaplacian_zero :
    Tendsto (fun d : ℕ ↦ greenFunctionAtZero (standardLaplacian d)) atTop (nhds 0) := by
  have h1 : Tendsto (fun d : ℕ ↦ (6 : ℝ) / (d : ℝ)) atTop (nhds 0) :=
    tendsto_const_div_atTop_nhds_zero_nat 6
  have h2 : Tendsto (fun d : ℕ ↦ (64 : ℝ) * (5 / 6 : ℝ) ^ (d - 6)) atTop (nhds 0) := by
    have hpow : Tendsto (fun n : ℕ ↦ (5 / 6 : ℝ) ^ n) atTop (nhds 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    simpa using (hpow.comp (tendsto_sub_atTop_nat 6)).const_mul (64 : ℝ)
  have hreal : Tendsto (fun d : ℕ ↦ 6 / (d : ℝ) + 64 * (5 / 6 : ℝ) ^ (d - 6)) atTop (nhds 0) := by
    simpa using h1.add h2
  have henn :
      Tendsto (fun d : ℕ ↦ ENNReal.ofReal (6 / (d : ℝ) + 64 * (5 / 6 : ℝ) ^ (d - 6)))
        atTop (nhds 0) := by
    simpa [Function.comp_def] using (ENNReal.continuous_ofReal.tendsto 0).comp hreal
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds henn
    (Filter.Eventually.of_forall fun _ ↦ zero_le) ?_
  filter_upwards [eventually_ge_atTop 7] with d hd
  exact greenFunctionAtZero_standardLaplacian_le hd

/-- For every branching intensity `β : ℝ`, there exists a dimension `d ≥ 1` at which the critical
intensity `β_c(d)` of the standard lattice Laplacian is at least `β`. -/
theorem exists_le_criticalIntensity_standardLaplacian (β : ℝ) :
    ∃ d : ℕ, 1 ≤ d ∧ β ≤ criticalIntensity (standardLaplacian d) := by
  by_cases hβ : 0 < β
  · have hpos : (0 : ℝ≥0∞) < ENNReal.ofReal β⁻¹ := ENNReal.ofReal_pos.mpr (inv_pos.mpr hβ)
    have hev : ∀ᶠ d : ℕ in atTop,
        greenFunctionAtZero (standardLaplacian d) < ENNReal.ofReal β⁻¹ :=
      tendsto_greenFunctionAtZero_standardLaplacian_zero.eventually (isOpen_Iio.mem_nhds hpos)
    obtain ⟨d, hd1, hdlt⟩ := (eventually_ge_atTop 1 |>.and hev).exists
    refine ⟨d, hd1, ?_⟩
    by_contra hlt
    push Not at hlt
    exact (not_lt_of_gt hdlt)
      ((criticalIntensity_lt_iff (isLatticeRateMatrix_standardLaplacian hd1) hβ).mp hlt)
  · exact ⟨1, le_rfl, le_trans (le_of_not_gt hβ) (criticalIntensity_nonneg _)⟩

end StandardLaplacian

/-! ### Birth-Death Branching Witness and Intended-Domain Non-Vacuity Checks -/

section NonVacuityWitnesses

/-- Binary birth-death branching rate sequence (`b_0 = death`, `b_1 = -(birth + death)`,
`b_2 = birth`, `b_n = 0` for `n ≥ 3`). -/
def birthDeathBranchingRates (birth death : ℝ) : ℕ → ℝ
  | 0 => death
  | 1 => -(birth + death)
  | 2 => birth
  | _ + 3 => 0

/-- The binary birth-death branching rates satisfy `IsBranchingRates` whenever `0 ≤ death`,
`0 ≤ birth`, and `0 < birth + death`. -/
theorem isBranchingRates_birthDeath {birth death : ℝ} (hb : 0 ≤ birth) (hd : 0 ≤ death)
    (hpos : 0 < birth + death) :
    IsBranchingRates (birthDeathBranchingRates birth death) where
  offOne_nonneg n hn := by
    match n with
    | 0 => exact hd
    | 1 => exact absurd rfl hn
    | 2 => exact hb
    | _ + 3 => exact le_rfl
  one_neg := by
    simp only [birthDeathBranchingRates]
    linarith
  summable := by
    refine summable_of_ne_finset_zero (s := Finset.range 3) fun n hn ↦ ?_
    have hge : 3 ≤ n := by simpa [Finset.mem_range] using hn
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hge
    rfl
  tsum_eq_zero := by
    rw [tsum_eq_sum (s := Finset.range 3)]
    · simp [Finset.sum_range_succ, birthDeathBranchingRates]
    · intro n hn
      have hge : 3 ≤ n := by simpa [Finset.mem_range] using hn
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hge
      rfl

/-- First-moment summability of binary birth-death branching rates. -/
theorem summable_mul_birthDeathBranchingRates (birth death : ℝ) :
    Summable (fun n : ℕ ↦ (n : ℝ) * birthDeathBranchingRates birth death n) := by
  refine summable_of_ne_finset_zero (s := Finset.range 3) fun n hn ↦ ?_
  have hge : 3 ≤ n := by simpa [Finset.mem_range] using hn
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hge
  simp [birthDeathBranchingRates]

/-- Source intensity `β = birth - death` of binary birth-death branching rates. -/
theorem sourceIntensity_birthDeath (birth death : ℝ) :
    sourceIntensity (birthDeathBranchingRates birth death) = birth - death := by
  rw [sourceIntensity_def, tsum_eq_sum (s := Finset.range 3)]
  · simp [Finset.sum_range_succ, birthDeathBranchingRates]
    ring
  · intro n hn
    have hge : 3 ≤ n := by simpa [Finset.mem_range] using hn
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hge
    simp [birthDeathBranchingRates]

/-- Intended-domain witness: for the standard lattice Laplacian and every `β > 0`, there is a
unique finite cutoff dimension `d_β ≥ 1` separating supercritical dimensions `1 ≤ d ≤ d_β` from
non-supercritical dimensions `d > d_β`, with `λ_0(d, β)` strictly decreasing on `[1, d_β]`. -/
theorem standardLaplacian_finite_cutoff {β : ℝ} (hβ : 0 < β) :
    ∃! dβ : ℕ, 1 ≤ dβ ∧
      (∀ d ∈ Set.Icc 1 dβ,
        (∃! lam : ℝ, 0 < lam ∧ greenFunctionZero (standardLaplacian d) lam = β⁻¹) ∧
          principalEigenvalue (standardLaplacian d) β ∈ Set.Ioo 0 β) ∧
      (∀ d > dβ, ¬ ∃ lam : ℝ, 0 < lam ∧ greenFunctionZero (standardLaplacian d) lam = β⁻¹) ∧
      StrictAntiOn (fun d ↦ principalEigenvalue (standardLaplacian d) β) (Set.Icc 1 dβ) := by
  have hcrit1 : criticalIntensity (standardLaplacian 1) = 0 :=
    (criticalIntensity_eq_zero_iff (isLatticeRateMatrix_standardLaplacian le_rfl)).mpr
      (greenFunctionAtZero_eq_top_of_hasFiniteJumpVariance (Or.inl rfl)
        (isLatticeRateMatrix_standardLaplacian le_rfl)
        (hasFiniteJumpVariance_standardLaplacian 1))
  exact theorem_T6_of_tendsto_greenFunctionAtZero_zero
    isNestedConsistent_standardLaplacian.isIncreasingNestedConsistent
    (fun _ hd ↦ isLatticeRateMatrix_standardLaplacian hd)
    tendsto_greenFunctionAtZero_standardLaplacian_zero hβ (by linarith)

/-- Intended-domain witness: high-intensity asymptotics `λ_0(d, β) = β - 2d + O(β⁻¹)` and
limiting gap `λ_0(1, β) - λ_0(d, β) → 2(d - 1)` for the standard lattice Laplacian. -/
theorem standardLaplacian_high_intensity {d : ℕ} (hd : 1 ≤ d) :
    ((fun β : ℝ ↦ principalEigenvalue (standardLaplacian d) β - (β - 2 * (d : ℝ))) =O[atTop]
        (fun β ↦ β⁻¹)) ∧
      Tendsto (fun β : ℝ ↦
        principalEigenvalue (standardLaplacian 1) β - principalEigenvalue (standardLaplacian d) β)
        atTop (nhds (2 * ((d : ℝ) - 1))) := by
  have hT7 := theorem_T7_general (isLatticeRateMatrix_standardLaplacian hd)
  rw [reducedRate_standardLaplacian_zero] at hT7
  have hC3 := corollary_C3_dim_one standardLaplacian
    (isLatticeRateMatrix_standardLaplacian le_rfl) (isLatticeRateMatrix_standardLaplacian hd)
  rw [reducedRate_standardLaplacian_zero, reducedRate_standardLaplacian_zero] at hC3
  refine ⟨?_, ?_⟩
  · simpa only [sub_eq_add_neg] using hT7
  · convert hC3 using 2
    norm_num
    ring

end NonVacuityWitnesses

end Papers.arxiv_2610_27129
