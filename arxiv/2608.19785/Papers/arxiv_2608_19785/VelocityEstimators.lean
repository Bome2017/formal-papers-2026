module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Davide Murari, Erik Jansson, Chris Budd OBE,
   and Carola-Bibiane Schönlieb, "Learning piecewise-smooth dynamical systems", arXiv:2608.19785,
   https://arxiv.org/abs/2608.19785. Original paper copyright (c) 2026 the authors, licensed under
   CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4 (licensed under Apache-2.0); no endorsement by
   the original authors is implied. See README.md.
-/

public import Mathlib.Probability.Independence.Basic
public import Papers.arxiv_2608_19785.PiecewiseSystems
public import TauCeti.Probability.Distributions.Gaussian.Affine
public import TauCeti.Probability.Distributions.Gaussian.Moments
public import TauCeti.Probability.Distributions.Gaussian.Multivariate
public import TauCeti.Probability.Distributions.Gaussian.Sum

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Probability.Distributions.Gaussian.Basic
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Independence.CharacteristicFunction
import Mathlib.Probability.Moments.Variance

/-!
# Linear Velocity Estimators, Noise Floor, and Gaussian Bounds

Formalizes the linear velocity estimators, Savitzky–Golay noise floor, velocity-jump annihilation
properties, zero-jump non-identifiability witness, and multivariate Gaussian linear-combination and
expected-norm bounds from Sections 3.1–3.2 and 4.1 of Davide Murari, Erik Jansson, Chris Budd OBE,
and Carola-Bibiane Schönlieb, *Learning piecewise-smooth dynamical systems* (`arXiv:2608.19785`,
dated `2026-08-20`).

## Main declarations

- **Linear velocity and velocity-jump estimators**:
  `Papers.arxiv_2608_19785.stencilIndexSet`,
  `Papers.arxiv_2608_19785.jumpStencilIndexSet`,
  `Papers.arxiv_2608_19785.linearVelocityEstimate`,
  `Papers.arxiv_2608_19785.velocityJumpEstimate`,
  `Papers.arxiv_2608_19785.jumpWeights`,
  `Papers.arxiv_2608_19785.IsConsistentVelocityWeights`,
  `Papers.arxiv_2608_19785.centralDiffWeights`,
  `Papers.arxiv_2608_19785.savgolDegreeOneWeights`,
  `Papers.arxiv_2608_19785.inv_le_sqrt_sum_sq_of_isConsistent`,
  `Papers.arxiv_2608_19785.savgolDegreeOneWeights_noise_floor_eq`,
  `Papers.arxiv_2608_19785.velocityJumpEstimate_affine_eq_zero`,
  `Papers.arxiv_2608_19785.norm_jumpWeights_le_two_mul`.
- **Zero-jump non-identifiability witness**:
  `Papers.arxiv_2608_19785.nonidentifiableField`,
  `Papers.arxiv_2608_19785.nonidentifiable_hasDerivAt`,
  `Papers.arxiv_2608_19785.nonidentifiable_velocityJump_eq_zero`.
- **Gaussian linear combinations and expected-norm bounds**:
  `Papers.arxiv_2608_19785.hasLaw_linearComb_multivariateGaussian`,
  `Papers.arxiv_2608_19785.hasLaw_linearVelocityEstimate_noise`,
  `Papers.arxiv_2608_19785.hasLaw_inner_gaussianReal`,
  `Papers.arxiv_2608_19785.hasLaw_eval_sub_gaussianReal`,
  `Papers.arxiv_2608_19785.integral_norm_sq_multivariateGaussian_smul_one`,
  `Papers.arxiv_2608_19785.integral_norm_le_sqrt_multivariateGaussian`,
  `Papers.arxiv_2608_19785.norm_integral_le_integral_norm_hasLaw`.

## Source correspondence

From `arXiv:2608.19785` (`arXiv:2608.19785`, dated `2026-08-20`):
- `\label{eq:data}`, `\label{eq:lin_est}`
  (`mainArxiv.tex:323-358`): `linearVelocityEstimate`, `centralDiffWeights`,
  `savgolDegreeOneWeights`, `velocityJumpEstimate`.
- Zero-jump remark (`mainArxiv.tex:365-367`): `nonidentifiableField`,
  `nonidentifiable_hasDerivAt`, `nonidentifiable_velocityJump_eq_zero`.
- Noise floor and jump annihilation (`mainArxiv.tex:527-551`):
  `hasLaw_linearVelocityEstimate_noise`, `sum_sq_Icc_int`,
  `inv_le_sqrt_sum_sq_of_isConsistent`, `sum_jumpWeights_eq_zero`,
  `sum_jumpWeights_mul_eq_zero`, `norm_jumpWeights_le_two_mul`,
  `velocityJumpEstimate_affine_eq_zero`.
- Signed-distance Gaussian noise (`mainArxiv.tex:632`): `hasLaw_inner_gaussianReal`,
  `hasLaw_eval_sub_gaussianReal`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2608_19785

open Filter MeasureTheory ProbabilityTheory Set
open scoped InnerProductSpace NNReal Topology

/-! ### 1. Linear Velocity Estimators, Jump Stencil, and Noise Floor -/

section LinearEstimators

/-- Centered discrete window index set `{-r, ..., r}`. -/
def stencilIndexSet (r : ℕ) : Finset ℤ := Finset.Icc (-(r : ℤ)) r

lemma stencilIndexSet_def (r : ℕ) : stencilIndexSet r = Finset.Icc (-(r : ℤ)) r := rfl

/-- Asymmetric velocity-jump stencil index set `{-r, ..., r + 1}`. -/
def jumpStencilIndexSet (r : ℕ) : Finset ℤ := Finset.Icc (-(r : ℤ)) ((r : ℤ) + 1)

lemma jumpStencilIndexSet_def (r : ℕ) :
    jumpStencilIndexSet r = Finset.Icc (-(r : ℤ)) ((r : ℤ) + 1) := rfl

/-- Zero-padded extension of velocity weights `w` outside `stencilIndexSet r`. -/
def extWeight (r : ℕ) (w : ℤ → ℝ) (k : ℤ) : ℝ :=
  if k ∈ stencilIndexSet r then w k else 0

/-- Linear velocity estimator `v_{h,j} = ∑_{k=-r}^r w_k y_{j+k}` (`eq:lin_est`,
`mainArxiv.tex:353-356`). -/
def linearVelocityEstimate {d : ℕ} (r : ℕ) (w : ℤ → ℝ)
    (y : ℤ → EuclideanSpace ℝ (Fin d)) (j : ℤ) : EuclideanSpace ℝ (Fin d) :=
  ∑ k ∈ stencilIndexSet r, w k • y (j + k)

/-- Estimated velocity jump `Δv_{h,j} = v_{h,j+1} - v_{h,j}` (`mainArxiv.tex:540-542`). -/
def velocityJumpEstimate {d : ℕ} (r : ℕ) (w : ℤ → ℝ)
    (y : ℤ → EuclideanSpace ℝ (Fin d)) (j : ℤ) : EuclideanSpace ℝ (Fin d) :=
  linearVelocityEstimate r w y (j + 1) - linearVelocityEstimate r w y j

/-- Equivalent weights `c_k` (`mainArxiv.tex:544-550`) for the velocity jump
`Δv_{h,j} = ∑_{k=-r}^{r+1} c_k y_{j+k}`. -/
def jumpWeights (r : ℕ) (w : ℤ → ℝ) (k : ℤ) : ℝ :=
  extWeight r w (k - 1) - extWeight r w k

lemma jumpWeights_eq_left (r : ℕ) (w : ℤ → ℝ) :
    jumpWeights r w (-(r : ℤ)) = -w (-(r : ℤ)) := by
  have h1 : (-(r : ℤ)) - 1 ∉ stencilIndexSet r := by
    simp only [stencilIndexSet, Finset.mem_Icc]; omega
  have h2 : (-(r : ℤ)) ∈ stencilIndexSet r := by
    simp only [stencilIndexSet, Finset.mem_Icc]; omega
  simp [jumpWeights, extWeight, h1, h2]

lemma jumpWeights_eq_right (r : ℕ) (w : ℤ → ℝ) :
    jumpWeights r w ((r : ℤ) + 1) = w r := by
  have h1 : (r : ℤ) ∈ stencilIndexSet r := by
    simp only [stencilIndexSet, Finset.mem_Icc]; omega
  have h2 : (r : ℤ) + 1 ∉ stencilIndexSet r := by
    simp only [stencilIndexSet, Finset.mem_Icc]; omega
  simp [jumpWeights, extWeight, h1, h2]

lemma jumpWeights_eq_mid {r : ℕ} (w : ℤ → ℝ) {k : ℤ}
    (hk1 : -(r : ℤ) < k) (hk2 : k ≤ (r : ℤ)) :
    jumpWeights r w k = w (k - 1) - w k := by
  have h1 : k - 1 ∈ stencilIndexSet r := by
    simp only [stencilIndexSet, Finset.mem_Icc]; omega
  have h2 : k ∈ stencilIndexSet r := by
    simp only [stencilIndexSet, Finset.mem_Icc]; omega
  simp [jumpWeights, extWeight, h1, h2]

/-- Piecewise characterization of velocity-jump weights `c_k` (`mainArxiv.tex:544-550`). -/
theorem jumpWeights_eq_piecewise (r : ℕ) (w : ℤ → ℝ) (k : ℤ)
    (hk : k ∈ jumpStencilIndexSet r) :
    jumpWeights r w k =
      if k = -(r : ℤ) then -w (-(r : ℤ))
      else if k = (r : ℤ) + 1 then w r
      else w (k - 1) - w k := by
  simp only [jumpStencilIndexSet, Finset.mem_Icc] at hk
  by_cases hleft : k = -(r : ℤ)
  · simp [hleft, jumpWeights_eq_left]
  · by_cases hright : k = (r : ℤ) + 1
    · have hne : (r : ℤ) + 1 ≠ -(r : ℤ) := by omega
      subst hright
      simp [hne, jumpWeights_eq_right]
    · simp [hleft, hright, jumpWeights_eq_mid w (lt_of_le_of_ne hk.1 (Ne.symm hleft))
        (by omega)]

/-- Expansion `Δv_{h,j} = ∑_{k=-r}^{r+1} c_k y_{j+k}` (`mainArxiv.tex:541`). -/
theorem velocityJumpEstimate_eq_sum {d : ℕ} (r : ℕ) (w : ℤ → ℝ)
    (y : ℤ → EuclideanSpace ℝ (Fin d)) (j : ℤ) :
    velocityJumpEstimate r w y j =
      ∑ k ∈ jumpStencilIndexSet r, jumpWeights r w k • y (j + k) := by
  have hshift : linearVelocityEstimate r w y (j + 1) =
      ∑ k ∈ jumpStencilIndexSet r, extWeight r w (k - 1) • y (j + k) := by
    dsimp only [linearVelocityEstimate]
    have hbij :
        ∑ k ∈ stencilIndexSet r, w k • y (j + 1 + k) =
          ∑ k ∈ Finset.Icc (-(r : ℤ) + 1) ((r : ℤ) + 1), extWeight r w (k - 1) • y (j + k) := by
      refine Finset.sum_bij (fun k _ ↦ k + 1) ?_ ?_ ?_ ?_
      · intro k hk; simp only [stencilIndexSet, Finset.mem_Icc] at hk ⊢; omega
      · intro a _ b _ hab; omega
      · intro k hk
        simp only [stencilIndexSet, Finset.mem_Icc] at hk ⊢
        exact ⟨k - 1, by omega, by omega⟩
      · intro k hk; simp only [extWeight, add_sub_cancel_right, hk, ↓reduceIte, add_assoc]; ring_nf
    rw [hbij]
    have hsplit : jumpStencilIndexSet r =
        insert (-(r : ℤ)) (Finset.Icc (-(r : ℤ) + 1) ((r : ℤ) + 1)) := by
      ext k; simp only [jumpStencilIndexSet, Finset.mem_insert, Finset.mem_Icc]; omega
    have hnot : -(r : ℤ) ∉ Finset.Icc (-(r : ℤ) + 1) ((r : ℤ) + 1) := by
      simp only [Finset.mem_Icc]; omega
    have hzero : extWeight r w (-(r : ℤ) - 1) = 0 := by
      have hnot_s : -(r : ℤ) - 1 ∉ stencilIndexSet r := by
        simp only [stencilIndexSet, Finset.mem_Icc]; omega
      simp [extWeight, hnot_s]
    rw [hsplit, Finset.sum_insert hnot, hzero, zero_smul, zero_add]
  have hcurr : linearVelocityEstimate r w y j =
      ∑ k ∈ jumpStencilIndexSet r, extWeight r w k • y (j + k) := by
    dsimp only [linearVelocityEstimate]
    have hsplit : jumpStencilIndexSet r = insert ((r : ℤ) + 1) (stencilIndexSet r) := by
      ext k
      simp only [jumpStencilIndexSet, stencilIndexSet, Finset.mem_insert, Finset.mem_Icc]
      omega
    have hnot : (r : ℤ) + 1 ∉ stencilIndexSet r := by
      simp only [stencilIndexSet, Finset.mem_Icc]; omega
    have hzero : extWeight r w ((r : ℤ) + 1) = 0 := by simp [extWeight, hnot]
    rw [hsplit, Finset.sum_insert hnot, hzero, zero_smul, zero_add]
    exact Finset.sum_congr rfl fun k hk ↦ by simp [extWeight, hk]
  dsimp only [velocityJumpEstimate]
  rw [hshift, hcurr, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [jumpWeights, sub_smul]

/-- Sum of velocity-jump weights vanishes identically (`∑_{k=-r}^{r+1} c_k = 0`,
`mainArxiv.tex:551`). -/
theorem sum_jumpWeights_eq_zero (r : ℕ) (w : ℤ → ℝ) :
    ∑ k ∈ jumpStencilIndexSet r, jumpWeights r w k = 0 := by
  have hsum := velocityJumpEstimate_eq_sum (d := 1) r w
    (fun _ ↦ EuclideanSpace.single 0 (1 : ℝ)) 0
  have hlhs : velocityJumpEstimate r w (fun _ ↦ EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) 0 = 0 :=
    by simp [velocityJumpEstimate, linearVelocityEstimate]
  rw [hlhs] at hsum
  have hcoord := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) hsum
  simpa [Finset.sum_apply, PiLp.smul_apply, smul_eq_mul] using hcoord.symm

/-- First-order consistency condition for linear velocity estimators (`mainArxiv.tex:531`):
`∑_{k=-r}^r w_k = 0` and `∑_{k=-r}^r w_k k h = 1`. -/
def IsConsistentVelocityWeights (r : ℕ) (h : ℝ) (w : ℤ → ℝ) : Prop :=
  (∑ k ∈ stencilIndexSet r, w k = 0) ∧
    (∑ k ∈ stencilIndexSet r, w k * ((k : ℝ) * h) = 1)

/-- Second-order central finite-difference weights (`eq:central_diff`, `mainArxiv.tex:337-340`). -/
noncomputable def centralDiffWeights (h : ℝ) (k : ℤ) : ℝ :=
  if k = 1 then 1 / (2 * h) else if k = -1 then -(1 / (2 * h)) else 0

lemma centralDiffWeights_def (h : ℝ) (k : ℤ) :
    centralDiffWeights h k =
      if k = 1 then 1 / (2 * h) else if k = -1 then -(1 / (2 * h)) else 0 := rfl

/-- Central-difference evaluation matches `(y (j + 1) - y (j - 1)) / (2 * h)`. -/
theorem linearVelocityEstimate_centralDiffWeights {d : ℕ} (h : ℝ)
    (y : ℤ → EuclideanSpace ℝ (Fin d)) (j : ℤ) :
    linearVelocityEstimate 1 (centralDiffWeights h) y j =
      (1 / (2 * h)) • (y (j + 1) - y (j - 1)) := by
  have hset : stencilIndexSet 1 = {-1, 0, 1} := by decide
  simp only [linearVelocityEstimate, hset]
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  simp only [centralDiffWeights]; norm_num
  simp only [sub_eq_add_neg, smul_add, smul_neg]; abel

/-- Central finite-difference weights satisfy first-order consistency whenever `h ≠ 0`. -/
theorem centralDiffWeights_isConsistent {h : ℝ} (hh : h ≠ 0) :
    IsConsistentVelocityWeights 1 h (centralDiffWeights h) := by
  have hset : stencilIndexSet 1 = {-1, 0, 1} := by decide
  simp only [IsConsistentVelocityWeights, hset]
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  simp only [centralDiffWeights]; norm_num; field_simp [hh]; ring

lemma sum_int_Icc_eq_zero (r : ℕ) :
    ∑ k ∈ stencilIndexSet r, (k : ℝ) = 0 := by
  induction r with
  | zero => simp [stencilIndexSet]
  | succ r ih =>
    have hsplit : stencilIndexSet (r + 1) =
        insert (-((r + 1 : ℕ) : ℤ)) (insert ((r + 1 : ℕ) : ℤ) (stencilIndexSet r)) := by
      ext k; simp only [stencilIndexSet, Finset.mem_insert, Finset.mem_Icc]; omega
    have hnot1 : -((r + 1 : ℕ) : ℤ) ∉ insert ((r + 1 : ℕ) : ℤ) (stencilIndexSet r) := by
      simp only [stencilIndexSet, Finset.mem_insert, Finset.mem_Icc]; omega
    have hnot2 : ((r + 1 : ℕ) : ℤ) ∉ stencilIndexSet r := by
      simp only [stencilIndexSet, Finset.mem_Icc]; omega
    rw [hsplit, Finset.sum_insert hnot1, Finset.sum_insert hnot2, ih]; push_cast; ring

/-- Sum of squares `S_r = ∑_{k=-r}^r k^2 = r (r + 1) (2 r + 1) / 3` (`mainArxiv.tex:533`). -/
theorem sum_sq_Icc_int (r : ℕ) :
    ∑ k ∈ stencilIndexSet r, (k : ℝ) ^ 2 =
      (r : ℝ) * ((r : ℝ) + 1) * (2 * (r : ℝ) + 1) / 3 := by
  induction r with
  | zero => simp [stencilIndexSet]
  | succ r ih =>
    have hsplit : stencilIndexSet (r + 1) =
        insert (-((r + 1 : ℕ) : ℤ)) (insert ((r + 1 : ℕ) : ℤ) (stencilIndexSet r)) := by
      ext k; simp only [stencilIndexSet, Finset.mem_insert, Finset.mem_Icc]; omega
    have hnot1 : -((r + 1 : ℕ) : ℤ) ∉ insert ((r + 1 : ℕ) : ℤ) (stencilIndexSet r) := by
      simp only [stencilIndexSet, Finset.mem_insert, Finset.mem_Icc]; omega
    have hnot2 : ((r + 1 : ℕ) : ℤ) ∉ stencilIndexSet r := by
      simp only [stencilIndexSet, Finset.mem_Icc]; omega
    rw [hsplit, Finset.sum_insert hnot1, Finset.sum_insert hnot2, ih]; push_cast; ring

/-- Any consistent linear velocity stencil has strictly positive half-width `0 < r`. -/
theorem pos_of_isConsistentVelocityWeights {r : ℕ} {h : ℝ} {w : ℤ → ℝ}
    (hw : IsConsistentVelocityWeights r h w) : 0 < r := by
  by_contra hr
  have hr0 : r = 0 := Nat.eq_zero_of_not_pos hr
  subst hr0
  have h1 := hw.2
  simp [stencilIndexSet] at h1

/-- Noise amplification lower bound (`mainArxiv.tex:531-535`):
`‖w‖₂ ≥ 1 / (h √S_r)` for every consistent linear velocity estimator. -/
theorem inv_le_sqrt_sum_sq_of_isConsistent (r : ℕ) {h : ℝ} (hh : 0 < h) {w : ℤ → ℝ}
    (hw : IsConsistentVelocityWeights r h w) :
    1 / (h * Real.sqrt ((r : ℝ) * ((r : ℝ) + 1) * (2 * (r : ℝ) + 1) / 3)) ≤
      Real.sqrt (∑ k ∈ stencilIndexSet r, w k ^ 2) := by
  have hr : 0 < r := pos_of_isConsistentVelocityWeights hw
  have hS_pos : 0 < (r : ℝ) * ((r : ℝ) + 1) * (2 * (r : ℝ) + 1) / 3 := by positivity
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (stencilIndexSet r) w (fun k : ℤ ↦ (k : ℝ))
  rw [sum_sq_Icc_int r] at hcs
  have heq1 : h * ∑ k ∈ stencilIndexSet r, w k * (k : ℝ) = 1 := by
    calc h * ∑ k ∈ stencilIndexSet r, w k * (k : ℝ)
        = ∑ k ∈ stencilIndexSet r, h * (w k * (k : ℝ)) := Finset.mul_sum _ _ _
      _ = ∑ k ∈ stencilIndexSet r, w k * ((k : ℝ) * h) := Finset.sum_congr rfl fun k _ ↦ by ring
      _ = 1 := hw.2
  have hsq : 1 ≤ h ^ 2 * ((∑ k ∈ stencilIndexSet r, w k ^ 2) *
      ((r : ℝ) * ((r : ℝ) + 1) * (2 * (r : ℝ) + 1) / 3)) := by
    calc (1 : ℝ) = (h * ∑ k ∈ stencilIndexSet r, w k * (k : ℝ)) ^ 2 := by rw [heq1]; norm_num
      _ = h ^ 2 * (∑ k ∈ stencilIndexSet r, w k * (k : ℝ)) ^ 2 := by ring
      _ ≤ h ^ 2 * ((∑ k ∈ stencilIndexSet r, w k ^ 2) *
            ((r : ℝ) * ((r : ℝ) + 1) * (2 * (r : ℝ) + 1) / 3)) := by gcongr
  have hdenom_pos :
      0 < h * Real.sqrt ((r : ℝ) * ((r : ℝ) + 1) * (2 * (r : ℝ) + 1) / 3) := by positivity
  have hsq' : (1 / (h * Real.sqrt ((r : ℝ) * ((r : ℝ) + 1) * (2 * (r : ℝ) + 1) / 3))) ^ 2 ≤
      ∑ k ∈ stencilIndexSet r, w k ^ 2 := by
    rw [div_pow, one_pow, mul_pow, Real.sq_sqrt hS_pos.le, div_le_iff₀ (by positivity)]
    linarith
  exact Real.le_sqrt_of_sq_le hsq'

/-- Savitzky–Golay degree-1 least-squares weights (`s_k = k / (h S_r)`) achieving the exact
noise floor (`mainArxiv.tex:345-350, 535`). -/
noncomputable def savgolDegreeOneWeights (r : ℕ) (h : ℝ) (k : ℤ) : ℝ :=
  (k : ℝ) / (h * ((r : ℝ) * ((r : ℝ) + 1) * (2 * (r : ℝ) + 1) / 3))

/-- Savitzky–Golay degree-1 weights satisfy first-order consistency for `0 < r` and `h ≠ 0`. -/
theorem savgolDegreeOneWeights_isConsistent {r : ℕ} (hr : 0 < r) {h : ℝ} (hh : h ≠ 0) :
    IsConsistentVelocityWeights r h (savgolDegreeOneWeights r h) := by
  have hS_pos : 0 < (r : ℝ) * ((r : ℝ) + 1) * (2 * (r : ℝ) + 1) / 3 := by positivity
  constructor
  · calc ∑ k ∈ stencilIndexSet r, savgolDegreeOneWeights r h k
        = (∑ k ∈ stencilIndexSet r, (k : ℝ)) /
            (h * ((r : ℝ) * ((r : ℝ) + 1) * (2 * (r : ℝ) + 1) / 3)) := by
          simp_rw [savgolDegreeOneWeights, div_eq_mul_inv, ← Finset.sum_mul]
      _ = 0 := by rw [sum_int_Icc_eq_zero r, zero_div]
  · calc ∑ k ∈ stencilIndexSet r, savgolDegreeOneWeights r h k * ((k : ℝ) * h)
        = ∑ k ∈ stencilIndexSet r, ((k : ℝ) ^ 2 * h) /
            (h * ((r : ℝ) * ((r : ℝ) + 1) * (2 * (r : ℝ) + 1) / 3)) :=
          Finset.sum_congr rfl fun k _ ↦ by simp only [savgolDegreeOneWeights]; ring
      _ = ((∑ k ∈ stencilIndexSet r, (k : ℝ) ^ 2) * h) /
            (h * ((r : ℝ) * ((r : ℝ) + 1) * (2 * (r : ℝ) + 1) / 3)) := by
          simp_rw [div_eq_mul_inv, ← Finset.sum_mul]
      _ = 1 := by rw [sum_sq_Icc_int r]; field_simp [hh, hS_pos.ne']

/-- Savitzky–Golay degree-1 weights achieve equality in `inv_le_sqrt_sum_sq_of_isConsistent`. -/
theorem savgolDegreeOneWeights_noise_floor_eq {r : ℕ} (hr : 0 < r) {h : ℝ} (hh : 0 < h) :
    Real.sqrt (∑ k ∈ stencilIndexSet r, savgolDegreeOneWeights r h k ^ 2) =
      1 / (h * Real.sqrt ((r : ℝ) * ((r : ℝ) + 1) * (2 * (r : ℝ) + 1) / 3)) := by
  have hS_pos : 0 < (r : ℝ) * ((r : ℝ) + 1) * (2 * (r : ℝ) + 1) / 3 := by positivity
  set S : ℝ := (r : ℝ) * ((r : ℝ) + 1) * (2 * (r : ℝ) + 1) / 3
  have hsum : ∑ k ∈ stencilIndexSet r, savgolDegreeOneWeights r h k ^ 2 =
      1 / (h * Real.sqrt S) ^ 2 := by
    calc ∑ k ∈ stencilIndexSet r, savgolDegreeOneWeights r h k ^ 2
        = ∑ k ∈ stencilIndexSet r, (k : ℝ) ^ 2 * ((h * S) ^ 2)⁻¹ :=
          Finset.sum_congr rfl fun k _ ↦ by
            simp only [savgolDegreeOneWeights, S]; rw [div_pow, div_eq_mul_inv]
      _ = (∑ k ∈ stencilIndexSet r, (k : ℝ) ^ 2) * ((h * S) ^ 2)⁻¹ := (Finset.sum_mul _ _ _).symm
      _ = S * ((h * S) ^ 2)⁻¹ := by rw [sum_sq_Icc_int r]
      _ = 1 / (h * Real.sqrt S) ^ 2 := by
          rw [mul_pow, mul_pow, Real.sq_sqrt hS_pos.le]
          field_simp [hh.ne', hS_pos.ne']
  rw [hsum, Real.sqrt_div (by norm_num), Real.sqrt_one, Real.sqrt_sq (by positivity)]

/-- Consistent weights annihilate linear time trends in `Δv_{h,j}` (`∑ c_k k h = 0`,
`mainArxiv.tex:551`). -/
theorem sum_jumpWeights_mul_eq_zero (r : ℕ) (h : ℝ) (w : ℤ → ℝ)
    (hw : IsConsistentVelocityWeights r h w) :
    ∑ k ∈ jumpStencilIndexSet r, jumpWeights r w k * ((k : ℝ) * h) = 0 := by
  have hsum := velocityJumpEstimate_eq_sum (d := 1) r w
    (fun k ↦ EuclideanSpace.single 0 ((k : ℝ) * h)) 0
  have he₀ : ∀ c : ℝ, EuclideanSpace.single (0 : Fin 1) c =
      c • EuclideanSpace.single (0 : Fin 1) (1 : ℝ) := fun c ↦ by
    ext i; fin_cases i; simp [EuclideanSpace.single]
  have hlhs :
      velocityJumpEstimate r w (fun k ↦ EuclideanSpace.single (0 : Fin 1) ((k : ℝ) * h)) 0 = 0 := by
    dsimp only [velocityJumpEstimate, linearVelocityEstimate]
    have hnext :
        (∑ k ∈ stencilIndexSet r,
          w k • EuclideanSpace.single (0 : Fin 1) (((0 + 1 + k : ℤ) : ℝ) * h)) =
          EuclideanSpace.single (0 : Fin 1) (1 : ℝ) := by
      have heach :
          (∑ k ∈ stencilIndexSet r,
            w k • EuclideanSpace.single (0 : Fin 1) (((0 + 1 + k : ℤ) : ℝ) * h)) =
            (∑ k ∈ stencilIndexSet r, w k * (((k : ℝ) + 1) * h)) •
              EuclideanSpace.single (0 : Fin 1) (1 : ℝ) := by
        rw [Finset.sum_smul]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [he₀ (((0 + 1 + k : ℤ) : ℝ) * h), smul_smul]; congr 1; push_cast; ring
      have hlin : ∑ k ∈ stencilIndexSet r, w k * (((k : ℝ) + 1) * h) =
          (∑ k ∈ stencilIndexSet r, w k * ((k : ℝ) * h)) + h * ∑ k ∈ stencilIndexSet r, w k := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k _ ↦ by ring
      rw [heach, hlin, hw.2, hw.1, mul_zero, add_zero, one_smul]
    have hcurr :
        (∑ k ∈ stencilIndexSet r,
          w k • EuclideanSpace.single (0 : Fin 1) (((0 + k : ℤ) : ℝ) * h)) =
          EuclideanSpace.single (0 : Fin 1) (1 : ℝ) := by
      have heach :
          (∑ k ∈ stencilIndexSet r,
            w k • EuclideanSpace.single (0 : Fin 1) (((0 + k : ℤ) : ℝ) * h)) =
            (∑ k ∈ stencilIndexSet r, w k * ((k : ℝ) * h)) •
              EuclideanSpace.single (0 : Fin 1) (1 : ℝ) := by
        rw [Finset.sum_smul]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [he₀ (((0 + k : ℤ) : ℝ) * h), smul_smul]; congr 1; push_cast; ring
      rw [heach, hw.2, one_smul]
    rw [hnext, hcurr, sub_self]
  rw [hlhs] at hsum
  have hcoord := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) hsum
  simpa [Finset.sum_apply, PiLp.smul_apply, smul_eq_mul] using hcoord.symm

/-- Jump estimator vanishes identically on affine (constant and constant-velocity) trajectories
(`mainArxiv.tex:551`). -/
theorem velocityJumpEstimate_affine_eq_zero {d : ℕ} (r : ℕ) {h : ℝ} {w : ℤ → ℝ}
    (hw : IsConsistentVelocityWeights r h w) (x₀ v : EuclideanSpace ℝ (Fin d))
    (t₀ : ℝ) (j : ℤ) :
    velocityJumpEstimate r w (fun k ↦ x₀ + ((t₀ + (k : ℝ) * h) - t₀) • v) j = 0 := by
  rw [velocityJumpEstimate_eq_sum]
  have heach : ∀ k ∈ jumpStencilIndexSet r,
      jumpWeights r w k • (x₀ + ((t₀ + ((j + k : ℤ) : ℝ) * h) - t₀) • v) =
        jumpWeights r w k • (x₀ + ((j : ℝ) * h) • v) +
          (jumpWeights r w k * ((k : ℝ) * h)) • v := by
    intro k _
    have hlin : (t₀ + ((j + k : ℤ) : ℝ) * h) - t₀ = (j : ℝ) * h + (k : ℝ) * h := by
      push_cast; ring
    rw [hlin, add_smul, ← add_assoc, smul_add, smul_smul]
  rw [Finset.sum_congr rfl heach, Finset.sum_add_distrib, ← Finset.sum_smul, ← Finset.sum_smul,
    sum_jumpWeights_eq_zero r w, sum_jumpWeights_mul_eq_zero r h w hw, zero_smul, zero_smul,
    add_zero]

/-- Squared Euclidean norm bound `∑ c_k^2 ≤ 4 ∑ w_k^2` (`mainArxiv.tex:551`). -/
theorem sum_sq_jumpWeights_le (r : ℕ) (w : ℤ → ℝ) :
    ∑ k ∈ jumpStencilIndexSet r, jumpWeights r w k ^ 2 ≤
      4 * ∑ k ∈ stencilIndexSet r, w k ^ 2 := by
  have hpt : ∀ k ∈ jumpStencilIndexSet r,
      jumpWeights r w k ^ 2 ≤ 2 * extWeight r w (k - 1) ^ 2 + 2 * extWeight r w k ^ 2 := by
    intro k _
    dsimp only [jumpWeights]
    nlinarith [sq_nonneg (extWeight r w (k - 1) + extWeight r w k)]
  have hsum1 : ∑ k ∈ jumpStencilIndexSet r, extWeight r w k ^ 2 =
      ∑ k ∈ stencilIndexSet r, w k ^ 2 := by
    have hsplit : jumpStencilIndexSet r = insert ((r : ℤ) + 1) (stencilIndexSet r) := by
      ext k
      simp only [jumpStencilIndexSet, stencilIndexSet, Finset.mem_insert, Finset.mem_Icc]
      omega
    have hnot : (r : ℤ) + 1 ∉ stencilIndexSet r := by
      simp only [stencilIndexSet, Finset.mem_Icc]; omega
    rw [hsplit, Finset.sum_insert hnot]
    simp only [extWeight, hnot, ↓reduceIte, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, zero_add]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    simp [hk]
  have hsum2 : ∑ k ∈ jumpStencilIndexSet r, extWeight r w (k - 1) ^ 2 =
      ∑ k ∈ stencilIndexSet r, w k ^ 2 := by
    have hsplit : jumpStencilIndexSet r =
        insert (-(r : ℤ)) (Finset.Icc (-(r : ℤ) + 1) ((r : ℤ) + 1)) := by
      ext k
      simp only [jumpStencilIndexSet, Finset.mem_insert, Finset.mem_Icc]
      omega
    have hnot : -(r : ℤ) ∉ Finset.Icc (-(r : ℤ) + 1) ((r : ℤ) + 1) := by
      simp only [Finset.mem_Icc]; omega
    have hnot_ext : -(r : ℤ) - 1 ∉ stencilIndexSet r := by
      simp only [stencilIndexSet, Finset.mem_Icc]; omega
    rw [hsplit, Finset.sum_insert hnot]
    simp only [extWeight, hnot_ext, ↓reduceIte, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, zero_add]
    refine Finset.sum_bij (fun k _ ↦ k - 1) ?_ ?_ ?_ ?_
    · intro k hk
      simp only [stencilIndexSet, Finset.mem_Icc] at hk ⊢; omega
    · intro a _ b _ hab; omega
    · intro k hk
      simp only [stencilIndexSet, Finset.mem_Icc] at hk ⊢
      exact ⟨k + 1, by omega, by omega⟩
    · intro k hk
      simp only [Finset.mem_Icc] at hk
      have hk' : k - 1 ∈ stencilIndexSet r := by
        simp only [stencilIndexSet, Finset.mem_Icc]; omega
      simp [hk']
  calc ∑ k ∈ jumpStencilIndexSet r, jumpWeights r w k ^ 2
      ≤ ∑ k ∈ jumpStencilIndexSet r,
          (2 * extWeight r w (k - 1) ^ 2 + 2 * extWeight r w k ^ 2) :=
        Finset.sum_le_sum hpt
    _ = 2 * (∑ k ∈ jumpStencilIndexSet r, extWeight r w (k - 1) ^ 2) +
          2 * (∑ k ∈ jumpStencilIndexSet r, extWeight r w k ^ 2) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    _ = 4 * ∑ k ∈ stencilIndexSet r, w k ^ 2 := by rw [hsum1, hsum2]; ring

/-- Jump weight norm bound `‖c‖₂ ≤ 2 ‖w‖₂` (`mainArxiv.tex:551`). -/
theorem norm_jumpWeights_le_two_mul (r : ℕ) (w : ℤ → ℝ) :
    Real.sqrt (∑ k ∈ jumpStencilIndexSet r, jumpWeights r w k ^ 2) ≤
      2 * Real.sqrt (∑ k ∈ stencilIndexSet r, w k ^ 2) := by
  have hnonneg : 0 ≤ ∑ k ∈ stencilIndexSet r, w k ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  calc Real.sqrt (∑ k ∈ jumpStencilIndexSet r, jumpWeights r w k ^ 2)
      ≤ Real.sqrt (4 * ∑ k ∈ stencilIndexSet r, w k ^ 2) :=
        Real.sqrt_le_sqrt (sum_sq_jumpWeights_le r w)
    _ = Real.sqrt (2 ^ 2 * ∑ k ∈ stencilIndexSet r, w k ^ 2) := by norm_num
    _ = 2 * Real.sqrt (∑ k ∈ stencilIndexSet r, w k ^ 2) := by
        rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num)]

end LinearEstimators

/-! ### 2. Zero-Jump Non-Identifiability Witness (`mainArxiv.tex:366`) -/

section NonIdentifiabilityWitness

/-- Discontinuous vector field `(x', y') = (sign(y), 0)` across `Σ = {y = 0}`
(`mainArxiv.tex:366`). -/
noncomputable def nonidentifiableField (x : EuclideanSpace ℝ (Fin 2)) (_t : ℝ) :
    EuclideanSpace ℝ (Fin 2) :=
  vec2 (if 0 < x.ofLp 1 then 1 else if x.ofLp 1 < 0 then -1 else 0) 0

/-- Every trajectory starting away from `y = 0` solves `nonidentifiableField` with constant `y₀`
and constant velocity `(±1, 0)`. -/
theorem nonidentifiable_hasDerivAt {x₀ y₀ : ℝ} (hy₀ : y₀ ≠ 0) (t : ℝ) :
    let v := vec2 (if 0 < y₀ then 1 else -1) 0
    HasDerivAt (fun s ↦ vec2 x₀ y₀ + s • v) (nonidentifiableField (vec2 x₀ y₀ + t • v) t) t := by
  dsimp only
  have hv_y :
      ((vec2 x₀ y₀ + t • vec2 (if 0 < y₀ then 1 else -1) 0) :
        EuclideanSpace ℝ (Fin 2)).ofLp 1 = y₀ := by
    simp
  have hfield : nonidentifiableField (vec2 x₀ y₀ + t • vec2 (if 0 < y₀ then 1 else -1) 0) t =
      vec2 (if 0 < y₀ then 1 else -1) 0 := by
    rw [nonidentifiableField, hv_y]
    rcases lt_or_gt_of_ne hy₀ with hneg | hpos
    · have hnot : ¬ 0 < y₀ := not_lt.mpr hneg.le
      simp [hneg, hnot]
    · simp [hpos]
  rw [hfield]
  have hconst : HasDerivAt (fun _ : ℝ ↦ vec2 x₀ y₀) 0 t := hasDerivAt_const t _
  have hlin : HasDerivAt (fun s : ℝ ↦ s • vec2 (if 0 < y₀ then 1 else -1) 0)
      (vec2 (if 0 < y₀ then 1 else -1) 0) t := by
    simpa using (hasDerivAt_id t).smul_const (vec2 (if 0 < y₀ then 1 else -1) 0)
  convert hconst.add hlin using 1
  simp

/-- Every consistent linear velocity-jump estimator returns `0` along every off-switch trajectory
of `nonidentifiableField` (`mainArxiv.tex:366`). -/
theorem nonidentifiable_velocityJump_eq_zero (r : ℕ) {h : ℝ} {w : ℤ → ℝ}
    (hw : IsConsistentVelocityWeights r h w) (x₀ y₀ t₀ : ℝ) (j : ℤ) :
    let v := vec2 (if 0 < y₀ then 1 else -1) 0
    let x := fun t : ℝ ↦ vec2 x₀ y₀ + (t - t₀) • v
    velocityJumpEstimate r w (fun k ↦ x (t₀ + (k : ℝ) * h)) j = 0 :=
  velocityJumpEstimate_affine_eq_zero r hw (vec2 x₀ y₀) _ t₀ j

end NonIdentifiabilityWitness

/-! ### 3. Multivariate Gaussian Linear Combinations and Expected-Norm Bounds -/

section GaussianLemmas

lemma posSemidef_smul_one {d : ℕ} {c : ℝ} (hc : 0 ≤ c) :
    (c • (1 : Matrix (Fin d) (Fin d) ℝ)).PosSemidef :=
  Matrix.PosSemidef.one.smul hc

/-- Finite linear combination of independent isotropic multivariate Gaussians:
`∑_{k ∈ s} a_k η_k ~ N(0, (v ∑_{k ∈ s} a_k^2) I_d)`. -/
theorem hasLaw_finsetSum_smul_multivariateGaussian {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {s : Finset ℤ}
    {η : ℤ → Ω → EuclideanSpace ℝ (Fin d)} {v : ℝ} (hv : 0 ≤ v)
    (hind : iIndepFun η P)
    (hlaw : ∀ k ∈ s, HasLaw (η k)
      (multivariateGaussian 0 (v • (1 : Matrix (Fin d) (Fin d) ℝ))) P)
    (a : ℤ → ℝ) :
    HasLaw (fun ω ↦ ∑ k ∈ s, a k • η k ω)
      (multivariateGaussian 0 ((v * ∑ k ∈ s, a k ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ))) P := by
  classical
  induction s using Finset.induction with
  | empty =>
    refine ⟨aemeasurable_const, ?_⟩
    simp only [Finset.sum_empty, mul_zero, zero_smul,
      TauCeti.Probability.multivariateGaussian_zero_right]
    exact Measure.map_const P (0 : EuclideanSpace ℝ (Fin d)) ▸ by simp
  | insert k s hk ih =>
    have hlaw_s : ∀ i ∈ s, HasLaw (η i)
        (multivariateGaussian 0 (v • (1 : Matrix (Fin d) (Fin d) ℝ))) P :=
      fun i hi ↦ hlaw i (Finset.mem_insert_of_mem hi)
    have hY : HasLaw (fun ω ↦ ∑ i ∈ s, a i • η i ω)
        (multivariateGaussian 0 ((v * ∑ i ∈ s, a i ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ))) P :=
      ih hlaw_s
    have hX : HasLaw (fun ω ↦ a k • η k ω)
        (multivariateGaussian 0 ((v * a k ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ))) P := by
      have hmap :
          (multivariateGaussian (0 : EuclideanSpace ℝ (Fin d))
              (v • (1 : Matrix (Fin d) (Fin d) ℝ))).map (fun z ↦ 0 + a k • z) =
            multivariateGaussian 0 ((v * a k ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ)) := by
        rw [TauCeti.Probability.map_add_smul_multivariateGaussian 0
          (posSemidef_smul_one hv) 0 (a k)]
        simp only [smul_zero, add_zero, smul_smul, mul_comm]
      have hcomp := (hasLaw_map (P := multivariateGaussian (0 : EuclideanSpace ℝ (Fin d))
          (v • (1 : Matrix (Fin d) (Fin d) ℝ))) (X := fun z ↦ 0 + a k • z)
          (by fun_prop)).fun_comp (hlaw k (Finset.mem_insert_self k s))
      rw [← hmap]
      simpa only [zero_add] using hcomp
    have hind_scaled : iIndepFun (fun i ω ↦ a i • η i ω) P :=
      hind.comp (fun i z ↦ a i • z) (fun _ ↦ by fun_prop)
    have hlaw_ins : ∀ i ∈ insert k s, AEMeasurable (fun ω ↦ a i • η i ω) P := fun i hi ↦
      (measurable_id.const_smul (a i)).comp_aemeasurable (hlaw i hi).aemeasurable
    have hind_restr :
        iIndepFun (fun (x : (insert k s : Finset ℤ)) ω ↦ a x.1 • η x.1 ω) P :=
      hind_scaled.precomp Subtype.val_injective
    have hindep_sum : IndepFun (fun ω ↦ a k • η k ω) (fun ω ↦ ∑ i ∈ s, a i • η i ω) P := by
      have hsub :=
        (iIndepFun.indepFun_finsetSum_of_notMem₀
          (i := (⟨k, Finset.mem_insert_self k s⟩ : (insert k s : Finset ℤ)))
          (f := fun (x : (insert k s : Finset ℤ)) ω ↦ a x.1 • η x.1 ω)
          (s := Finset.univ.filter (fun x : (insert k s : Finset ℤ) ↦ x.1 ∈ s))
          hind_restr (fun x ↦ hlaw_ins x.1 x.2) (by simpa using hk)).symm
      convert hsub using 2
      simp only [Finset.sum_apply]
      refine (Finset.sum_bij (fun j _ ↦ j.1) ?_ ?_ ?_ ?_).symm
      · intro j hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
        exact hj
      · intro _ _ _ _ h; exact Subtype.ext h
      · intro i hi
        exact ⟨⟨i, Finset.mem_insert_of_mem hi⟩, by simp [hi], rfl⟩
      · intro _ _; rfl
    have hsum_law := hindep_sum.hasLaw_fun_add hX hY
    have hconv :
        (multivariateGaussian (0 : EuclideanSpace ℝ (Fin d))
            ((v * a k ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ))) ∗
          (multivariateGaussian (0 : EuclideanSpace ℝ (Fin d))
            ((v * ∑ i ∈ s, a i ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ))) =
          multivariateGaussian 0
            ((v * ∑ i ∈ insert k s, a i ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ)) := by
      rw [TauCeti.Probability.multivariateGaussian_conv_multivariateGaussian
        0 0 (posSemidef_smul_one (mul_nonneg hv (sq_nonneg _)))
        (posSemidef_smul_one (mul_nonneg hv (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)))]
      congr 1
      · simp
      · rw [Finset.sum_insert hk, ← add_smul]
        congr 1
        ring
    have hfun_eq : (fun ω ↦ a k • η k ω + ∑ i ∈ s, a i • η i ω) =
        (fun ω ↦ ∑ i ∈ insert k s, a i • η i ω) := by
      ext ω i
      rw [Finset.sum_insert hk]
    rw [hfun_eq, hconv] at hsum_law
    exact hsum_law

/-- Shifted Gaussian linear combination (`mainArxiv.tex:529, 579`):
`m + ∑_{k ∈ s} a_k η_k ~ N(m, (v ∑_{k ∈ s} a_k^2) I_d)`. -/
theorem hasLaw_linearComb_multivariateGaussian {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {s : Finset ℤ}
    {η : ℤ → Ω → EuclideanSpace ℝ (Fin d)} {v : ℝ} (hv : 0 ≤ v)
    (hind : iIndepFun η P)
    (hlaw : ∀ k ∈ s, HasLaw (η k)
      (multivariateGaussian 0 (v • (1 : Matrix (Fin d) (Fin d) ℝ))) P)
    (a : ℤ → ℝ) (m : EuclideanSpace ℝ (Fin d)) :
    HasLaw (fun ω ↦ m + ∑ k ∈ s, a k • η k ω)
      (multivariateGaussian m ((v * ∑ k ∈ s, a k ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ))) P := by
  have hsum := hasLaw_finsetSum_smul_multivariateGaussian hv hind hlaw a
  have hvar : 0 ≤ v * ∑ k ∈ s, a k ^ 2 :=
    mul_nonneg hv (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have hmap :
      (multivariateGaussian (0 : EuclideanSpace ℝ (Fin d))
          ((v * ∑ k ∈ s, a k ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ))).map
            (fun z ↦ m + (1 : ℝ) • z) =
        multivariateGaussian m ((v * ∑ k ∈ s, a k ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ)) := by
    rw [TauCeti.Probability.map_add_smul_multivariateGaussian 0 (posSemidef_smul_one hvar) m 1]
    simp
  have hcomp := (hasLaw_map (P := multivariateGaussian (0 : EuclideanSpace ℝ (Fin d))
      ((v * ∑ k ∈ s, a k ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ)))
      (X := fun z ↦ m + (1 : ℝ) • z) (by fun_prop)).fun_comp hsum
  rw [← hmap]
  simpa only [one_smul] using hcomp

/-- Law of the single velocity estimator residual (`mainArxiv.tex:529`):
`v_{h,j} - ∑ w_k x_*(t_{j+k}) ~ N(0, σ² ‖w‖₂² I_d)`. -/
theorem hasLaw_linearVelocityEstimate_noise {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (r : ℕ) (w : ℤ → ℝ)
    (xStar : ℤ → EuclideanSpace ℝ (Fin d))
    {η : ℤ → Ω → EuclideanSpace ℝ (Fin d)} (σ : ℝ) (j : ℤ)
    (hind : iIndepFun η P)
    (hlaw : ∀ k ∈ stencilIndexSet r, HasLaw (η (j + k))
      (multivariateGaussian 0 (σ ^ 2 • (1 : Matrix (Fin d) (Fin d) ℝ))) P) :
    HasLaw (fun ω ↦
        linearVelocityEstimate r w (fun k ↦ xStar k + η k ω) j -
          linearVelocityEstimate r w xStar j)
      (multivariateGaussian 0
        ((σ ^ 2 * ∑ k ∈ stencilIndexSet r, w k ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ))) P := by
  have hind_shift : iIndepFun (fun k ω ↦ η (j + k) ω) P :=
    hind.precomp (g := fun k : ℤ ↦ j + k) fun _ _ hab ↦ add_left_cancel hab
  have hsum := hasLaw_finsetSum_smul_multivariateGaussian (sq_nonneg σ) hind_shift hlaw w
  have heq : (fun ω ↦
        linearVelocityEstimate r w (fun k ↦ xStar k + η k ω) j -
          linearVelocityEstimate r w xStar j) =
      (fun ω ↦ ∑ k ∈ stencilIndexSet r, w k • η (j + k) ω) := by
    ext ω i
    dsimp only [linearVelocityEstimate]
    simp only [smul_add, Finset.sum_add_distrib, add_sub_cancel_left]
  rw [heq]
  exact hsum

/-- One-dimensional normal projection (`mainArxiv.tex:632`): for a unit vector `a` and
`η ~ N(0, σ² I_d)`, `⟪a, η⟫ ~ N(0, σ²)`. -/
theorem hasLaw_inner_gaussianReal {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {η : Ω → EuclideanSpace ℝ (Fin d)} (σ : ℝ)
    (hη : HasLaw η (multivariateGaussian 0 (σ ^ 2 • (1 : Matrix (Fin d) (Fin d) ℝ))) P)
    {a : EuclideanSpace ℝ (Fin d)} (ha : ‖a‖ = 1) :
    HasLaw (fun ω ↦ ⟪a, η ω⟫_ℝ) (gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩) P := by
  let μ := multivariateGaussian (0 : EuclideanSpace ℝ (Fin d))
    (σ ^ 2 • (1 : Matrix (Fin d) (Fin d) ℝ))
  let L : StrongDual ℝ (EuclideanSpace ℝ (Fin d)) := innerSL ℝ a
  have hLfun : (L : EuclideanSpace ℝ (Fin d) → ℝ) = fun u ↦ ⟪a, u⟫_ℝ := rfl
  have hmap : μ.map L = gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩ := by
    rw [IsGaussian.map_eq_gaussianReal (μ := μ) L]
    have hmean : μ[L] = 0 := by
      rw [L.integral_comp_id_comm IsGaussian.integrable_id, integral_id_multivariateGaussian,
        map_zero]
    have hvar : Var[L; μ] = σ ^ 2 := by
      rw [← covariance_self L.continuous.measurable.aemeasurable, hLfun,
        ← covarianceBilin_apply_eq_cov IsGaussian.memLp_two_id,
        covarianceBilin_multivariateGaussian (posSemidef_smul_one (sq_nonneg σ))]
      have ha2 : a.ofLp ⬝ᵥ a.ofLp = ⟪a, a⟫_ℝ := by
        rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
      rw [Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul, ha2,
        real_inner_self_eq_norm_sq, ha, one_pow, mul_one]
    rw [hmean, hvar]
    congr 1
    exact NNReal.coe_injective (Real.coe_toNNReal _ (sq_nonneg σ))
  have hcomp := (hasLaw_map (P := μ) (X := fun z : EuclideanSpace ℝ (Fin d) ↦ L z)
    L.continuous.measurable.aemeasurable).fun_comp hη
  rw [← hmap]
  exact hcomp

/-- Signed-distance observation noise (`mainArxiv.tex:632`): for a unit-normal hyperplane `H`
and `η ~ N(0, σ² I_d)`, `s(x + η) - s(x) = ⟪H.normal, η⟫ ~ N(0, σ²)`. -/
theorem hasLaw_eval_sub_gaussianReal {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {H : AffineHyperplane d} (hH : ‖H.normal‖ = 1)
    (x : EuclideanSpace ℝ (Fin d)) {η : Ω → EuclideanSpace ℝ (Fin d)} (σ : ℝ)
    (hη : HasLaw η (multivariateGaussian 0 (σ ^ 2 • (1 : Matrix (Fin d) (Fin d) ℝ))) P) :
    HasLaw (fun ω ↦ H.eval (x + η ω) - H.eval x) (gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩) P := by
  have heq : (fun ω ↦ H.eval (x + η ω) - H.eval x) = fun ω ↦ ⟪H.normal, η ω⟫_ℝ := by
    funext ω
    rw [AffineHyperplane.eval_def, AffineHyperplane.eval_def, inner_add_right]
    ring
  rw [heq]
  exact hasLaw_inner_gaussianReal σ hη hH

/-- Second raw moment of the squared Euclidean norm of `Z ~ N(0, v I_d)`: `𝔼[‖Z‖₂²] = v * d`. -/
theorem integral_norm_sq_multivariateGaussian_smul_one (d : ℕ) {v : ℝ} (hv : 0 ≤ v) :
    ∫ x : EuclideanSpace ℝ (Fin d), ‖x‖ ^ 2 ∂
      multivariateGaussian 0 (v • (1 : Matrix (Fin d) (Fin d) ℝ)) = v * (d : ℝ) := by
  let μ := multivariateGaussian (0 : EuclideanSpace ℝ (Fin d))
    (v • (1 : Matrix (Fin d) (Fin d) ℝ))
  have hnorm : ∀ x : EuclideanSpace ℝ (Fin d), ‖x‖ ^ 2 = ∑ i : Fin d, (x i) ^ 2 := fun x ↦ by
    simp [EuclideanSpace.real_norm_sq_eq]
  have hmem : ∀ i : Fin d, MemLp (fun x : EuclideanSpace ℝ (Fin d) ↦ x i) 2 μ := fun i ↦
    (IsGaussian.hasGaussianLaw_id (μ := μ).map_fun (EuclideanSpace.proj (𝕜 := ℝ) i)).memLp_two
  have hint : ∀ i : Fin d, Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ (x i) ^ 2) μ :=
    fun i ↦ by simpa using (hmem i).integrable_sq
  have hcoord : ∀ i : Fin d, ∫ x : EuclideanSpace ℝ (Fin d), (x i) ^ 2 ∂μ = v := fun i ↦ by
    have hvar := variance_eval_multivariateGaussian (μ := (0 : EuclideanSpace ℝ (Fin d)))
      (posSemidef_smul_one hv) i
    rw [variance_eq_sub (hmem i), TauCeti.Probability.integral_eval_multivariateGaussian] at hvar
    simpa [Pi.pow_apply] using hvar
  calc ∫ x : EuclideanSpace ℝ (Fin d), ‖x‖ ^ 2 ∂μ
      = ∫ x : EuclideanSpace ℝ (Fin d), ∑ i : Fin d, (x i) ^ 2 ∂μ :=
        integral_congr_ae (ae_of_all _ hnorm)
    _ = ∑ i : Fin d, ∫ x : EuclideanSpace ℝ (Fin d), (x i) ^ 2 ∂μ :=
        integral_finsetSum Finset.univ fun i _ ↦ hint i
    _ = ∑ _i : Fin d, v := Finset.sum_congr rfl fun i _ ↦ hcoord i
    _ = v * (d : ℝ) := by simp [mul_comm]

/-- Expected Euclidean norm upper bound for `X ~ N(m, v I_d)`:
`𝔼[‖X‖₂] ≤ ‖m‖₂ + √v √d` (`mainArxiv.tex:608`). -/
theorem integral_norm_le_sqrt_multivariateGaussian {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : Ω → EuclideanSpace ℝ (Fin d)}
    {m : EuclideanSpace ℝ (Fin d)} {v : ℝ} (hv : 0 ≤ v)
    (hX : HasLaw X (multivariateGaussian m (v • (1 : Matrix (Fin d) (Fin d) ℝ))) P) :
    ∫ ω, ‖X ω‖ ∂P ≤ ‖m‖ + Real.sqrt v * Real.sqrt (d : ℝ) := by
  let μ₀ := multivariateGaussian (0 : EuclideanSpace ℝ (Fin d))
    (v • (1 : Matrix (Fin d) (Fin d) ℝ))
  let μm := multivariateGaussian m (v • (1 : Matrix (Fin d) (Fin d) ℝ))
  have hlaw_int : ∫ ω, ‖X ω‖ ∂P = ∫ x, ‖x‖ ∂μm :=
    hX.integral_comp (continuous_norm.aestronglyMeasurable)
  have hshift : μm = μ₀.map (fun z ↦ m + z) := by
    simpa [μm, μ₀, one_smul] using
      (TauCeti.Probability.map_add_smul_multivariateGaussian 0 (posSemidef_smul_one hv) m 1).symm
  have hint_m : ∫ x, ‖x‖ ∂μm = ∫ z, ‖m + z‖ ∂μ₀ := by
    rw [hshift, integral_map (by fun_prop) (by fun_prop)]
  have htri : ∫ z, ‖m + z‖ ∂μ₀ ≤ ‖m‖ + ∫ z, ‖z‖ ∂μ₀ := by
    have h1 : Integrable (fun _ : EuclideanSpace ℝ (Fin d) ↦ ‖m‖) μ₀ := integrable_const _
    have h2 : Integrable (fun z : EuclideanSpace ℝ (Fin d) ↦ ‖z‖) μ₀ :=
      IsGaussian.integrable_id.norm
    calc ∫ z, ‖m + z‖ ∂μ₀
        ≤ ∫ z, (‖m‖ + ‖z‖) ∂μ₀ :=
          integral_mono ((integrable_const m).add IsGaussian.integrable_id).norm (h1.add h2)
            fun z ↦ norm_add_le m z
      _ = ‖m‖ + ∫ z, ‖z‖ ∂μ₀ := by
          rw [integral_add h1 h2, integral_const, probReal_univ, one_smul]
  have hmem : MemLp (fun z : EuclideanSpace ℝ (Fin d) ↦ ‖z‖) 2 μ₀ :=
    IsGaussian.memLp_two_id.norm
  have hvar := variance_nonneg (fun z : EuclideanSpace ℝ (Fin d) ↦ ‖z‖) μ₀
  rw [variance_eq_sub hmem, sub_nonneg] at hvar
  have hnorm_le : ∫ z, ‖z‖ ∂μ₀ ≤ Real.sqrt v * Real.sqrt (d : ℝ) := by
    have hsq : (∫ z, ‖z‖ ∂μ₀) ^ 2 ≤ v * (d : ℝ) :=
      hvar.trans_eq (integral_norm_sq_multivariateGaussian_smul_one d hv)
    calc ∫ z, ‖z‖ ∂μ₀
        ≤ Real.sqrt (v * (d : ℝ)) := Real.le_sqrt_of_sq_le hsq
      _ = Real.sqrt v * Real.sqrt (d : ℝ) := Real.sqrt_mul hv _
  linarith [hlaw_int, hint_m, htri, hnorm_le]

/-- Jensen lower bound for `X ~ N(m, S)`: `‖m‖₂ ≤ 𝔼[‖X‖₂]` (`mainArxiv.tex:613`). -/
theorem norm_integral_le_integral_norm_hasLaw {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : Ω → EuclideanSpace ℝ (Fin d)}
    {m : EuclideanSpace ℝ (Fin d)} {S : Matrix (Fin d) (Fin d) ℝ}
    (hX : HasLaw X (multivariateGaussian m S) P) :
    ‖m‖ ≤ ∫ ω, ‖X ω‖ ∂P := by
  have hm : ∫ ω, X ω ∂P = m := TauCeti.Probability.integral_of_hasLaw_multivariateGaussian hX
  calc ‖m‖ = ‖∫ ω, X ω ∂P‖ := by rw [hm]
    _ ≤ ∫ ω, ‖X ω‖ ∂P := norm_integral_le_integral_norm X

end GaussianLemmas

end Papers.arxiv_2608_19785
