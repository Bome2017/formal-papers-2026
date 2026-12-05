module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chris Jones, Giulio Malavolta, "The
   Grothendieck Constant is Strictly Larger than Davie-Reeds' Bound", arXiv:2603.30039v2,
   https://arxiv.org/abs/2603.30039. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.HermiteProjectionGames.CoordinateZeroReduction
public import PaperLib.Probability.HermiteProjectionGames.HermiteGame
public import Papers.arxiv_2603_30039.Constants

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Probability.Distributions.Gaussian.PolynomialMemLp

/-!
# The Davie–Reeds Game, Square-Wave Optimizers, and Degree-3 Lower Bound

This file defines the Davie–Reeds Hermite projection game `A_{DR} = Π_1 - λ* I` and its cubic
perturbation `A_ε = Π_1 - λ* I - ε Π_3`, formalizes Davie–Reeds strip functions
(Lemma 3.2) and the square-wave optimizer example (Figure 1),
and proves the uniform degree-3 Hermite lower bound `⟪Π_3 f, Π_3 g⟫ ≥ 0.046` for all Davie–Reeds
strip pairs (Lemma 3.3).
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped Topology InnerProductSpace

namespace Papers.arxiv_2603_30039

section GameDefinitions

/-- Hermite projector coefficients `c_1 = 1 - λ*`, `c_k = -λ*` (`k ≠ 1`) for the Davie–Reeds
game `A_{DR} = Π_1 - λ* I`. -/
noncomputable def drCoeffs (k : ℕ) : ℝ :=
  if k = 1 then 1 - lambdaStar else -lambdaStar

theorem drCoeffs_def (k : ℕ) :
    drCoeffs k = if k = 1 then 1 - lambdaStar else -lambdaStar :=
  rfl

@[simp]
theorem drCoeffs_one : drCoeffs 1 = 1 - lambdaStar :=
  rfl

theorem drCoeffs_of_ne_one {k : ℕ} (hk : k ≠ 1) :
    drCoeffs k = -lambdaStar :=
  ite_eq_right_iff.2 fun h ↦ absurd h hk

theorem abs_drCoeffs_le_one (k : ℕ) : |drCoeffs k| ≤ 1 := by
  by_cases hk : k = 1
  · subst hk
    rw [drCoeffs_one, abs_of_nonneg (by linarith [lambdaStar_le])]
    linarith [lambdaStar_pos]
  · rw [drCoeffs_of_ne_one hk, abs_neg, abs_of_pos lambdaStar_pos]
    linarith [lambdaStar_le]

theorem bddAbove_abs_drCoeffs :
    BddAbove (Set.range fun k : ℕ ↦ |drCoeffs k|) :=
  ⟨1, by rintro _ ⟨k, rfl⟩; exact abs_drCoeffs_le_one k⟩

theorem sSup_abs_drCoeffs :
    sSup (Set.range fun k : ℕ ↦ |drCoeffs k|) = 1 - lambdaStar := by
  refine le_antisymm ?_ ?_
  · refine csSup_le (Set.range_nonempty _) ?_
    rintro _ ⟨k, rfl⟩
    dsimp only
    by_cases hk : k = 1
    · subst hk
      rw [drCoeffs_one, abs_of_nonneg (by linarith [lambdaStar_le])]
    · rw [drCoeffs_of_ne_one hk, abs_neg, abs_of_pos lambdaStar_pos]
      linarith [lambdaStar_le]
  · have h1 : |drCoeffs 1| ≤ sSup (Set.range fun k : ℕ ↦ |drCoeffs k|) :=
      le_csSup bddAbove_abs_drCoeffs ⟨1, rfl⟩
    rw [drCoeffs_one, abs_of_nonneg (by linarith [lambdaStar_le])] at h1
    exact h1

/-- The Davie–Reeds Hermite projection game `A_{DR} = Π_1 - λ* I` on `L²(γ^{(n)})`. -/
noncomputable def davieReedsGame (n : ℕ) :
    Lp ℝ 2 (stdGaussian (EuclideanSpace ℝ (Fin n))) →L[ℝ]
      Lp ℝ 2 (stdGaussian (EuclideanSpace ℝ (Fin n))) :=
  hermiteGame n drCoeffs bddAbove_abs_drCoeffs

theorem davieReedsGame_def (n : ℕ) :
    davieReedsGame n = hermiteGame n drCoeffs bddAbove_abs_drCoeffs :=
  rfl

/-- The Davie–Reeds operator `A_{DR} : L^∞(γ^{(n)}) → L^1(γ^{(n)})`. -/
noncomputable def davieReedsOp (n : ℕ) :
    Lp ℝ ⊤ (stdGaussian (EuclideanSpace ℝ (Fin n))) →L[ℝ]
      Lp ℝ 1 (stdGaussian (EuclideanSpace ℝ (Fin n))) :=
  hermiteGameOp n drCoeffs bddAbove_abs_drCoeffs

theorem davieReedsOp_def (n : ℕ) :
    davieReedsOp n = hermiteGameOp n drCoeffs bddAbove_abs_drCoeffs :=
  rfl

/-- Hermite projector coefficients for the perturbed Davie–Reeds game
`A_ε = Π_1 - λ* I - ε Π_3`. -/
noncomputable def perturbedDrCoeffs (ε : ℝ) (k : ℕ) : ℝ :=
  drCoeffs k - (if k = 3 then ε else 0)

theorem perturbedDrCoeffs_def (ε : ℝ) (k : ℕ) :
    perturbedDrCoeffs ε k = drCoeffs k - (if k = 3 then ε else 0) :=
  rfl

theorem abs_perturbedDrCoeffs_le (ε : ℝ) (k : ℕ) :
    |perturbedDrCoeffs ε k| ≤ 1 + |ε| := by
  rw [perturbedDrCoeffs_def]
  have h1 : |drCoeffs k - (if k = 3 then ε else 0)| ≤
      |drCoeffs k| + |if k = 3 then ε else 0| := abs_sub _ _
  have h2 : |if k = 3 then ε else 0| ≤ |ε| := by
    split_ifs <;> simp
  linarith [abs_drCoeffs_le_one k]

theorem bddAbove_abs_perturbedDrCoeffs (ε : ℝ) :
    BddAbove (Set.range fun k : ℕ ↦ |perturbedDrCoeffs ε k|) :=
  ⟨1 + |ε|, by rintro _ ⟨k, rfl⟩; exact abs_perturbedDrCoeffs_le ε k⟩

theorem sSup_abs_perturbedDrCoeffs_of_small {ε : ℝ} (hε0 : 0 ≤ ε)
    (hε1 : ε ≤ 1 - 2 * lambdaStar) :
    sSup (Set.range fun k : ℕ ↦ |perturbedDrCoeffs ε k|) = 1 - lambdaStar := by
  refine le_antisymm ?_ ?_
  · refine csSup_le (Set.range_nonempty _) ?_
    rintro _ ⟨k, rfl⟩
    dsimp only
    rw [perturbedDrCoeffs_def]
    by_cases hk1 : k = 1
    · subst hk1
      simp only [drCoeffs_one, show (1 : ℕ) ≠ 3 by decide, ↓reduceIte, sub_zero]
      rw [abs_of_nonneg (by linarith [lambdaStar_le])]
    · by_cases hk3 : k = 3
      · subst hk3
        rw [drCoeffs_of_ne_one (by decide)]
        simp only [↓reduceIte]
        have hpos : 0 ≤ lambdaStar + ε := add_nonneg lambdaStar_pos.le hε0
        have hneg : -lambdaStar - ε = -(lambdaStar + ε) := by ring
        rw [hneg, abs_neg, abs_of_nonneg hpos]
        linarith
      · rw [drCoeffs_of_ne_one hk1]
        simp only [hk3, ↓reduceIte, sub_zero, abs_neg, abs_of_pos lambdaStar_pos]
        linarith [lambdaStar_le]
  · have h1 : |perturbedDrCoeffs ε 1| ≤
        sSup (Set.range fun k : ℕ ↦ |perturbedDrCoeffs ε k|) :=
      le_csSup (bddAbove_abs_perturbedDrCoeffs ε) ⟨1, rfl⟩
    simp only [perturbedDrCoeffs_def, drCoeffs_one, show (1 : ℕ) ≠ 3 by decide,
      ↓reduceIte, sub_zero] at h1
    rw [abs_of_nonneg (by linarith [lambdaStar_le])] at h1
    exact h1

/-- The perturbed Davie–Reeds game `A_ε = Π_1 - λ* I - ε Π_3` on `L²(γ^{(n)})`. -/
noncomputable def perturbedDrGame (n : ℕ) (ε : ℝ) :
    Lp ℝ 2 (stdGaussian (EuclideanSpace ℝ (Fin n))) →L[ℝ]
      Lp ℝ 2 (stdGaussian (EuclideanSpace ℝ (Fin n))) :=
  hermiteGame n (perturbedDrCoeffs ε) (bddAbove_abs_perturbedDrCoeffs ε)

/-- The perturbed Davie–Reeds operator `A_ε : L^∞(γ^{(n)}) → L^1(γ^{(n)})`. -/
noncomputable def perturbedDrOp (n : ℕ) (ε : ℝ) :
    Lp ℝ ⊤ (stdGaussian (EuclideanSpace ℝ (Fin n))) →L[ℝ]
      Lp ℝ 1 (stdGaussian (EuclideanSpace ℝ (Fin n))) :=
  hermiteGameOp n (perturbedDrCoeffs ε) (bddAbove_abs_perturbedDrCoeffs ε)

theorem perturbedDrOp_def (n : ℕ) (ε : ℝ) :
    perturbedDrOp n ε =
      hermiteGameOp n (perturbedDrCoeffs ε) (bddAbove_abs_perturbedDrCoeffs ε) :=
  rfl

/-- Equation (13):
`val_{A_ε}(f, g) = val_{A_{DR}}(f, g) - ε ⟪Π_3 f, Π_3 g⟫`. -/
theorem hermiteGameVal_perturbedDrCoeffs (n : ℕ) (ε : ℝ)
    (f g : Lp ℝ 2 (stdGaussian (EuclideanSpace ℝ (Fin n)))) :
    hermiteGameVal n (perturbedDrCoeffs ε) (bddAbove_abs_perturbedDrCoeffs ε) f g =
      hermiteGameVal n drCoeffs bddAbove_abs_drCoeffs f g -
        ε * ⟪hermiteProj n 3 f, hermiteProj n 3 g⟫_ℝ := by
  have h1 := hasSum_inner_hermiteGame n (perturbedDrCoeffs ε)
    (bddAbove_abs_perturbedDrCoeffs ε) f g
  have h2 := hasSum_inner_hermiteGame n drCoeffs bddAbove_abs_drCoeffs f g
  have h3 : HasSum
      (fun k : ℕ ↦ (if k = 3 then ε else 0) * ⟪hermiteProj n k f, hermiteProj n k g⟫_ℝ)
      (ε * ⟪hermiteProj n 3 f, hermiteProj n 3 g⟫_ℝ) := by
    simpa using (hasSum_single (3 : ℕ)
      (f := fun k : ℕ ↦ (if k = 3 then ε else 0) * ⟪hermiteProj n k f, hermiteProj n k g⟫_ℝ)
      (fun k hk ↦ by simp [hk]))
  have hsub := h2.sub h3
  have hfun : (fun k : ℕ ↦ perturbedDrCoeffs ε k * ⟪hermiteProj n k f, hermiteProj n k g⟫_ℝ) =
      fun k : ℕ ↦ drCoeffs k * ⟪hermiteProj n k f, hermiteProj n k g⟫_ℝ -
        (if k = 3 then ε else 0) * ⟪hermiteProj n k f, hermiteProj n k g⟫_ℝ := by
    ext k
    rw [perturbedDrCoeffs_def, sub_mul]
  rw [hfun] at h1
  exact h1.unique hsub

/-- Measurable `{±1}`-valued strategy on `ℝ^n`. -/
def IsSignFunction (n : ℕ) (f : EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  Measurable f ∧ ∀ x, f x = 1 ∨ f x = -1

theorem IsSignFunction.abs_le_one {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : IsSignFunction n f) (x : EuclideanSpace ℝ (Fin n)) : |f x| ≤ 1 :=
  abs_le_one_of_pm_one hf.2 x

theorem IsSignFunction.comp_orthogonal {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : IsSignFunction n f)
    (T : Matrix.orthogonalGroup (Fin n) ℝ) :
    IsSignFunction n (fun x ↦ f (orthogonalToLinearIsometryEquiv T x)) :=
  ⟨hf.1.comp (orthogonalToLinearIsometryEquiv T).continuous.measurable,
    fun x ↦ hf.2 (orthogonalToLinearIsometryEquiv T x)⟩

/-- Outer sign function `u(x) = sgn(x_0) 1_{|x_0| ≥ C*}` outside the Davie–Reeds strip. -/
noncomputable def drStripOuter (n : ℕ) [NeZero n] (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  if cStar ≤ x 0 then 1 else if x 0 ≤ -cStar then -1 else 0

theorem drStripOuter_def (n : ℕ) [NeZero n] (x : EuclideanSpace ℝ (Fin n)) :
    drStripOuter n x = if cStar ≤ x 0 then 1 else if x 0 ≤ -cStar then -1 else 0 :=
  rfl

theorem measurable_drStripOuter (n : ℕ) [NeZero n] :
    Measurable (drStripOuter n) := by
  have hx0 : Measurable (fun x : EuclideanSpace ℝ (Fin n) ↦ x 0) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin n)).continuous.measurable
  unfold drStripOuter
  exact Measurable.ite (measurableSet_Ici.preimage hx0) measurable_const
    (Measurable.ite (measurableSet_Iic.preimage hx0) measurable_const measurable_const)

theorem abs_drStripOuter_le_one (n : ℕ) [NeZero n] (x : EuclideanSpace ℝ (Fin n)) :
    |drStripOuter n x| ≤ 1 := by
  unfold drStripOuter
  split_ifs <;> norm_num

/-- Strip restriction `h(x) = f(x) 1_{|x_0| < C*}` on the open Davie–Reeds strip. -/
noncomputable def drStripInner (n : ℕ) [NeZero n]
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  if |x 0| < cStar then f x else 0

theorem measurable_drStripInner {n : ℕ} [NeZero n]
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : Measurable f) :
    Measurable (drStripInner n f) := by
  have hx0 : Measurable (fun x : EuclideanSpace ℝ (Fin n) ↦ |x 0|) :=
    continuous_abs.measurable.comp
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin n)).continuous.measurable
  unfold drStripInner
  exact Measurable.ite (measurableSet_Iio.preimage hx0) hf measurable_const

theorem abs_drStripInner_le_one {n : ℕ} [NeZero n]
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : ∀ x, |f x| ≤ 1)
    (x : EuclideanSpace ℝ (Fin n)) :
    |drStripInner n f x| ≤ 1 := by
  unfold drStripInner
  split_ifs
  · exact hf x
  · norm_num

/-- Closed-strip restriction `h(x) = f(x) 1_{|x_0| ≤ C*}` from Lemma 3.2(ii). -/
noncomputable def drStripInnerClosed (n : ℕ) [NeZero n]
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  if |x 0| ≤ cStar then f x else 0

theorem drStripInnerClosed_def (n : ℕ) [NeZero n]
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    drStripInnerClosed n f x = if |x 0| ≤ cStar then f x else 0 :=
  rfl

theorem measurable_drStripInnerClosed {n : ℕ} [NeZero n]
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : Measurable f) :
    Measurable (drStripInnerClosed n f) := by
  have hx0 : Measurable (fun x : EuclideanSpace ℝ (Fin n) ↦ |x 0|) :=
    continuous_abs.measurable.comp
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin n)).continuous.measurable
  unfold drStripInnerClosed
  exact Measurable.ite (measurableSet_Iic.preimage hx0) hf measurable_const

theorem abs_drStripInnerClosed_le_one {n : ℕ} [NeZero n]
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : ∀ x, |f x| ≤ 1)
    (x : EuclideanSpace ℝ (Fin n)) :
    |drStripInnerClosed n f x| ≤ 1 := by
  unfold drStripInnerClosed
  split_ifs
  · exact hf x
  · norm_num

/-- Axis-aligned Davie–Reeds strip pair along coordinate `0` (Lemma 3.2(i)). -/
def IsDrAlignedStripPair (n : ℕ) [NeZero n]
    (f g : EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  IsSignFunction n f ∧ IsSignFunction n g ∧
    ∀ᵐ x ∂stdGaussian (EuclideanSpace ℝ (Fin n)),
      (cStar ≤ x 0 → f x = 1 ∧ g x = 1) ∧
      (x 0 ≤ -cStar → f x = -1 ∧ g x = -1) ∧
      (-cStar < x 0 → x 0 < cStar → f x = -g x)

/-- General Davie–Reeds strip functions: rotated via some `T ∈ O(n)` into an axis-aligned
Davie–Reeds strip pair. -/
def IsDrStripPair (n : ℕ) [NeZero n]
    (f g : EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  ∃ T : Matrix.orthogonalGroup (Fin n) ℝ,
    IsDrAlignedStripPair n
      (fun x ↦ f (orthogonalToLinearIsometryEquiv T x))
      (fun x ↦ g (orthogonalToLinearIsometryEquiv T x))

theorem IsDrAlignedStripPair.isDrStripPair {n : ℕ} [NeZero n]
    {f g : EuclideanSpace ℝ (Fin n) → ℝ} (h : IsDrAlignedStripPair n f g) :
    IsDrStripPair n f g := by
  refine ⟨1, ?_⟩
  have h1 : ∀ x : EuclideanSpace ℝ (Fin n),
      orthogonalToLinearIsometryEquiv (1 : Matrix.orthogonalGroup (Fin n) ℝ) x = x := by
    intro x
    ext i
    simp [orthogonalToLinearIsometryEquiv_apply, Matrix.one_apply]
  simpa [h1] using h

/-- Optimality predicate for `f, g : ℝ^n → {±1}` in the Davie–Reeds game `A_{DR}`. -/
def IsDrOptimal (n : ℕ) (f g : EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  ∃ (hf : IsSignFunction n f) (_hg : IsSignFunction n g),
    operatorBilin (davieReedsOp n) f g hf.1 (abs_le_one_of_pm_one hf.2) =
      operatorVal (davieReedsOp n)

end GameDefinitions

section SquareWaveExample

private theorem gaussianPDF_toReal_eq_phi (t : ℝ) :
    (gaussianPDF 0 1 t).toReal = phi t := by
  rw [gaussianPDF_def, phi_eq_gaussianPDFReal,
    ENNReal.toReal_ofReal (gaussianPDFReal_nonneg 0 1 t)]

/-- First square-wave optimizer `f(x) = 1` for `x_0 ≥ -C*`, `-1` for `x_0 < -C*`
(Figure 1, left column). -/
noncomputable def drSquareWaveF (n : ℕ) [NeZero n]
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  if -cStar ≤ x 0 then 1 else -1

theorem drSquareWaveF_def (n : ℕ) [NeZero n]
    (x : EuclideanSpace ℝ (Fin n)) :
    drSquareWaveF n x = if -cStar ≤ x 0 then 1 else -1 :=
  rfl

/-- Second square-wave optimizer `g(x) = 1` for `x_0 ≥ C*`, `-1` for `x_0 < C*`
(Figure 1, left column). -/
noncomputable def drSquareWaveG (n : ℕ) [NeZero n]
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  if cStar ≤ x 0 then 1 else -1

theorem drSquareWaveG_def (n : ℕ) [NeZero n]
    (x : EuclideanSpace ℝ (Fin n)) :
    drSquareWaveG n x = if cStar ≤ x 0 then 1 else -1 :=
  rfl

theorem isSignFunction_drSquareWaveF (n : ℕ) [NeZero n] :
    IsSignFunction n (drSquareWaveF n) := by
  have hx0 : Measurable (fun x : EuclideanSpace ℝ (Fin n) ↦ x 0) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin n)).continuous.measurable
  refine ⟨Measurable.ite (measurableSet_Ici.preimage hx0) measurable_const measurable_const,
    fun x ↦ ?_⟩
  unfold drSquareWaveF
  split_ifs <;> simp

theorem isSignFunction_drSquareWaveG (n : ℕ) [NeZero n] :
    IsSignFunction n (drSquareWaveG n) := by
  have hx0 : Measurable (fun x : EuclideanSpace ℝ (Fin n) ↦ x 0) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin n)).continuous.measurable
  refine ⟨Measurable.ite (measurableSet_Ici.preimage hx0) measurable_const measurable_const,
    fun x ↦ ?_⟩
  unfold drSquareWaveG
  split_ifs <;> simp

theorem isDrAlignedStripPair_drSquareWave (n : ℕ) [NeZero n] :
    IsDrAlignedStripPair n (drSquareWaveF n) (drSquareWaveG n) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne n)
  have hnull1d : (gaussianReal 0 1) {-cStar} = 0 := by
    rw [gaussianReal_of_var_ne_zero 0 one_ne_zero,
      withDensity_apply _ (measurableSet_singleton (-cStar)), lintegral_singleton]
    simp
  have hne_ae : ∀ᵐ x ∂stdGaussian (EuclideanSpace ℝ (Fin (m + 1))), x 0 ≠ -cStar := by
    have hpre : {x : EuclideanSpace ℝ (Fin (m + 1)) | x 0 = -cStar} =
        (fun x : EuclideanSpace ℝ (Fin (m + 1)) ↦ x 0) ⁻¹' {-cStar} := rfl
    rw [ae_iff]
    simp only [not_not]
    change (stdGaussian (EuclideanSpace ℝ (Fin (m + 1))))
      {x : EuclideanSpace ℝ (Fin (m + 1)) | x 0 = -cStar} = 0
    rw [hpre, (measurePreserving_coord_zero m).measure_preimage
      (measurableSet_singleton (-cStar)).nullMeasurableSet, hnull1d]
  refine ⟨isSignFunction_drSquareWaveF (m + 1), isSignFunction_drSquareWaveG (m + 1), ?_⟩
  filter_upwards [hne_ae] with x hne
  have hc : 0 < cStar := cStar_pos
  unfold drSquareWaveF drSquareWaveG
  refine ⟨fun h1 ↦ ?_, fun h2 ↦ ?_, fun h3 h4 ↦ ?_⟩
  · simp only [show -cStar ≤ x 0 by linarith, h1, ↓reduceIte, and_self]
  · have hlt : x 0 < -cStar := lt_of_le_of_ne h2 hne
    simp only [not_le.2 hlt, show ¬(cStar ≤ x 0) by linarith, ↓reduceIte, and_self]
  · simp only [h3.le, not_le.2 h4, ↓reduceIte]
    norm_num

private theorem integral_gaussianReal_indicator_Ici (a : ℝ) :
    ∫ t : ℝ, (Set.Ici a).indicator (fun _ : ℝ ↦ (1 : ℝ)) t ∂gaussianReal 0 1 =
      Phi (-a) := by
  have h1 : ∫ t : ℝ, (Set.Ici a).indicator (fun _ : ℝ ↦ (1 : ℝ)) t ∂gaussianReal 0 1 =
      (gaussianReal 0 1).real (Set.Ici a) := by
    rw [integral_indicator measurableSet_Ici, setIntegral_const, smul_eq_mul, mul_one]
  exact h1.trans (gaussianReal_Ici_eq_Phi_neg a)

private theorem integral_gaussianReal_mul_indicator_Ici (a : ℝ) :
    ∫ t : ℝ, t * (Set.Ici a).indicator (fun _ : ℝ ↦ (1 : ℝ)) t ∂gaussianReal 0 1 =
      phi a := by
  have hdens : ∫ t : ℝ, t * (Set.Ici a).indicator (fun _ : ℝ ↦ (1 : ℝ)) t ∂gaussianReal 0 1 =
      ∫ t : ℝ, t * (Set.Ici a).indicator (fun _ : ℝ ↦ (1 : ℝ)) t * phi t := by
    rw [gaussianReal_of_var_ne_zero 0 one_ne_zero,
      integral_withDensity_eq_integral_toReal_smul (measurable_gaussianPDF 0 1)
        (ae_of_all _ fun _ ↦ gaussianPDF_lt_top)]
    refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
    dsimp only
    rw [smul_eq_mul, gaussianPDF_toReal_eq_phi, mul_comm (phi t)]
  rw [hdens]
  have hfun : (fun t : ℝ ↦ t * (Set.Ici a).indicator (fun _ : ℝ ↦ (1 : ℝ)) t * phi t) =
      (Set.Ici a).indicator (fun t : ℝ ↦ t * phi t) := by
    ext t
    simp [Set.indicator_apply]
  rw [hfun, integral_indicator measurableSet_Ici, integral_Ici_eq_integral_Ioi]
  have hderiv : ∀ t ∈ Set.Ioi a, HasDerivAt (fun u : ℝ ↦ -phi u) (t * phi t) t := fun t _ ↦ by
    convert (hasDerivAt_phi t).neg using 1
    ring
  have htend : Tendsto (fun u : ℝ ↦ -phi u) atTop (𝓝 0) := by
    have h0 : Tendsto (fun u : ℝ ↦ -(1 / √(2 * Real.pi)) * Real.exp (-(u ^ 2) / 2))
        atTop (𝓝 0) := by
      have hexp : Tendsto (fun u : ℝ ↦ Real.exp (-(u ^ 2) / 2)) atTop (𝓝 0) := by
        refine Real.tendsto_exp_atBot.comp ?_
        have hsq : Tendsto (fun u : ℝ ↦ u ^ 2) atTop atTop :=
          tendsto_pow_atTop (by decide : 2 ≠ 0)
        have hdiv : Tendsto (fun u : ℝ ↦ u ^ 2 / 2) atTop atTop :=
          Tendsto.atTop_div_const zero_lt_two hsq
        have hneg := tendsto_neg_atTop_atBot.comp hdiv
        convert hneg using 1
        ext u
        simp [neg_div]
      simpa using hexp.const_mul (-(1 / √(2 * Real.pi)))
    convert h0 using 1
    ext u
    simp [phi_def]
  have hint : IntegrableOn (fun t : ℝ ↦ t * phi t) (Set.Ioi a) := by
    have hi : Integrable (fun t : ℝ ↦ t) (gaussianReal 0 1) := by
      simpa using TauCeti.integrable_pow_gaussianReal 0 1 1
    rw [gaussianReal_of_var_ne_zero 0 one_ne_zero,
      integrable_withDensity_iff (measurable_gaussianPDF 0 1)
        (ae_of_all _ fun _ ↦ gaussianPDF_lt_top)] at hi
    have heq : (fun t : ℝ ↦ t * phi t) =
        fun t : ℝ ↦ t * (gaussianPDF 0 1 t).toReal := by
      ext t
      rw [gaussianPDF_toReal_eq_phi]
    rw [heq]
    exact hi.integrableOn
  have hftc := integral_Ioi_of_hasDerivAt_of_tendsto (f := fun u : ℝ ↦ -phi u)
    (f' := fun t : ℝ ↦ t * phi t) (a := a)
    (hasDerivAt_phi a).neg.continuousAt.continuousWithinAt hderiv hint htend
  linarith

/-- For the simplest square-wave optimizer (Figure 1, left column), the strip
restriction `h(x) = f(x) 1_{|x_0| ≤ C*}` satisfies `Π_1 h = 0` (Lemma 3.2(ii)). -/
theorem hermiteProj_one_drSquareWave_inner_eq_zero (n : ℕ) [NeZero n] :
    hermiteProj n 1
      (boundedMeasurableToLpTwo n (drStripInnerClosed n (drSquareWaveF n))
        (measurable_drStripInnerClosed (isSignFunction_drSquareWaveF n).1)
        (abs_drStripInnerClosed_le_one (isSignFunction_drSquareWaveF n).abs_le_one)) = 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne n)
  let hLp := boundedMeasurableToLpTwo (m + 1) (drStripInnerClosed (m + 1) (drSquareWaveF (m + 1)))
    (measurable_drStripInnerClosed (isSignFunction_drSquareWaveF (m + 1)).1)
    (abs_drStripInnerClosed_le_one (isSignFunction_drSquareWaveF (m + 1)).abs_le_one)
  have hnorm : ‖hermiteProj (m + 1) 1 hLp‖ ^ 2 = 0 := by
    rw [norm_hermiteProj_one_sq, Fin.sum_univ_succ]
    let φ : ℝ → ℝ := fun t ↦ if |t| ≤ cStar then (if -cStar ≤ t then (1 : ℝ) else -1) else 0
    have hae_coord : (⇑hLp : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) =ᵐ[
        stdGaussian (EuclideanSpace ℝ (Fin (m + 1)))] fun x ↦ φ (x 0) :=
      coeFn_boundedMeasurableToLpTwo (m + 1) _ _ _
    have hsucc : ∀ i : Fin m, hermiteOneCoeff (m + 1) hLp i.succ = 0 := fun i ↦
      hermiteOneCoeff_succ_eq_zero_of_eq_coord_zero m hLp (φ := φ) hae_coord i
    have h0 : hermiteOneCoeff (m + 1) hLp 0 = 0 := by
      rw [hermiteOneCoeff_def]
      have hcongr : ∫ x : EuclideanSpace ℝ (Fin (m + 1)), x 0 * hLp x
            ∂stdGaussian (EuclideanSpace ℝ (Fin (m + 1))) =
          ∫ x : EuclideanSpace ℝ (Fin (m + 1)),
            x 0 * drStripInnerClosed (m + 1) (drSquareWaveF (m + 1)) x
            ∂stdGaussian (EuclideanSpace ℝ (Fin (m + 1))) := by
        refine integral_congr_ae ?_
        filter_upwards [hae_coord] with x hx
        rw [hx]
        rfl
      rw [hcongr]
      have h1d := integral_comp_coord_zero m (fun t : ℝ ↦
        t * (if |t| ≤ cStar then (if -cStar ≤ t then (1 : ℝ) else -1) else 0))
      have heq1d : ∫ t : ℝ,
            t * (if |t| ≤ cStar then (if -cStar ≤ t then (1 : ℝ) else -1) else 0)
            ∂gaussianReal 0 1 =
          (∫ t : ℝ, t * (Set.Ici (-cStar)).indicator (fun _ : ℝ ↦ (1 : ℝ)) t
            ∂gaussianReal 0 1) -
          (∫ t : ℝ, t * (Set.Ioi cStar).indicator (fun _ : ℝ ↦ (1 : ℝ)) t
            ∂gaussianReal 0 1) := by
        have hi : Integrable (fun t : ℝ ↦ t) (gaussianReal 0 1) := by
          simpa using TauCeti.integrable_pow_gaussianReal 0 1 1
        have hi1 : Integrable
            (fun t : ℝ ↦ t * (Set.Ici (-cStar)).indicator (fun _ : ℝ ↦ (1 : ℝ)) t)
            (gaussianReal 0 1) := by
          have hcomp : (fun t : ℝ ↦ t * (Set.Ici (-cStar)).indicator (fun _ : ℝ ↦ (1 : ℝ)) t) =
              (Set.Ici (-cStar)).indicator (fun t : ℝ ↦ t) := by
            ext t
            simp [Set.indicator_apply]
          rw [hcomp]
          exact hi.indicator measurableSet_Ici
        have hi2 : Integrable
            (fun t : ℝ ↦ t * (Set.Ioi cStar).indicator (fun _ : ℝ ↦ (1 : ℝ)) t)
            (gaussianReal 0 1) := by
          have hcomp : (fun t : ℝ ↦ t * (Set.Ioi cStar).indicator (fun _ : ℝ ↦ (1 : ℝ)) t) =
              (Set.Ioi cStar).indicator (fun t : ℝ ↦ t) := by
            ext t
            simp [Set.indicator_apply]
          rw [hcomp]
          exact hi.indicator measurableSet_Ioi
        rw [← integral_sub hi1 hi2]
        refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
        simp only [Set.indicator_apply, Set.mem_Ici, Set.mem_Ioi, abs_le]
        by_cases h1 : -cStar ≤ t <;> by_cases h2 : t ≤ cStar
        · simp only [h1, h2, and_self, not_lt.2 h2, ↓reduceIte]
          ring
        · simp only [h1, h2, and_false, not_le.1 h2, ↓reduceIte]
          ring
        · simp only [h1, h2, false_and, show ¬(cStar < t) by linarith, ↓reduceIte]
          ring
        · exfalso
          linarith [cStar_pos]
      have hioi : ∫ t : ℝ, t * (Set.Ioi cStar).indicator (fun _ : ℝ ↦ (1 : ℝ)) t
            ∂gaussianReal 0 1 =
          ∫ t : ℝ, t * (Set.Ici cStar).indicator (fun _ : ℝ ↦ (1 : ℝ)) t
            ∂gaussianReal 0 1 := by
        have hcomp1 : (fun t : ℝ ↦ t * (Set.Ioi cStar).indicator (fun _ : ℝ ↦ (1 : ℝ)) t) =
            (Set.Ioi cStar).indicator (fun t : ℝ ↦ t) := by
          ext t
          simp [Set.indicator_apply]
        have hcomp2 : (fun t : ℝ ↦ t * (Set.Ici cStar).indicator (fun _ : ℝ ↦ (1 : ℝ)) t) =
            (Set.Ici cStar).indicator (fun t : ℝ ↦ t) := by
          ext t
          simp [Set.indicator_apply]
        have hnull : (gaussianReal 0 1) {cStar} = 0 := by
          rw [gaussianReal_of_var_ne_zero 0 one_ne_zero,
            withDensity_apply _ (measurableSet_singleton cStar), lintegral_singleton]
          simp
        rw [hcomp1, hcomp2, integral_indicator measurableSet_Ioi,
          integral_indicator measurableSet_Ici, setIntegral_congr_set (Ioi_ae_eq_Ici' hnull)]
      dsimp only [drStripInnerClosed, drSquareWaveF]
      rw [h1d, heq1d, hioi, integral_gaussianReal_mul_indicator_Ici,
        integral_gaussianReal_mul_indicator_Ici, phi_even, sub_self]
    simp [h0, hsucc]
  have h0' : ‖hermiteProj (m + 1) 1 hLp‖ = 0 := by
    nlinarith [norm_nonneg (hermiteProj (m + 1) 1 hLp)]
  exact norm_eq_zero.1 h0'

/-- Inner product `⟪f_{SW}, g_{SW}⟫ = 4 Φ(-C*) - 1` of the canonical square-wave pair. -/
theorem inner_drSquareWave_eq (m : ℕ) :
    ⟪boundedMeasurableToLpTwo (m + 1) (drSquareWaveF (m + 1))
        (isSignFunction_drSquareWaveF (m + 1)).1
        (isSignFunction_drSquareWaveF (m + 1)).abs_le_one,
      boundedMeasurableToLpTwo (m + 1) (drSquareWaveG (m + 1))
        (isSignFunction_drSquareWaveG (m + 1)).1
        (isSignFunction_drSquareWaveG (m + 1)).abs_le_one⟫_ℝ = 4 * Phi (-cStar) - 1 := by
  let hf := isSignFunction_drSquareWaveF (m + 1)
  let hg := isSignFunction_drSquareWaveG (m + 1)
  let fLp := boundedMeasurableToLpTwo (m + 1) (drSquareWaveF (m + 1)) hf.1 hf.abs_le_one
  let gLp := boundedMeasurableToLpTwo (m + 1) (drSquareWaveG (m + 1)) hg.1 hg.abs_le_one
  let φf : ℝ → ℝ := fun t ↦ if -cStar ≤ t then (1 : ℝ) else -1
  let φg : ℝ → ℝ := fun t ↦ if cStar ≤ t then (1 : ℝ) else -1
  have hae_f : (⇑fLp : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) =ᵐ[
      stdGaussian (EuclideanSpace ℝ (Fin (m + 1)))] fun x ↦ φf (x 0) :=
    coeFn_boundedMeasurableToLpTwo (m + 1) _ _ _
  have hae_g : (⇑gLp : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) =ᵐ[
      stdGaussian (EuclideanSpace ℝ (Fin (m + 1)))] fun x ↦ φg (x 0) :=
    coeFn_boundedMeasurableToLpTwo (m + 1) _ _ _
  rw [L2.inner_def]
  have hcongr : ∫ x : EuclideanSpace ℝ (Fin (m + 1)), ⟪fLp x, gLp x⟫_ℝ
        ∂stdGaussian (EuclideanSpace ℝ (Fin (m + 1))) =
      ∫ x : EuclideanSpace ℝ (Fin (m + 1)),
        drSquareWaveF (m + 1) x * drSquareWaveG (m + 1) x
        ∂stdGaussian (EuclideanSpace ℝ (Fin (m + 1))) := by
    refine integral_congr_ae ?_
    filter_upwards [hae_f, hae_g] with x hfx hgx
    rw [hfx, hgx]
    simp [RCLike.inner_apply, conj_trivial, mul_comm, drSquareWaveF, drSquareWaveG, φf, φg]
  rw [hcongr]
  simp only [drSquareWaveF, drSquareWaveG]
  rw [integral_comp_coord_zero m (fun t : ℝ ↦
    (if -cStar ≤ t then (1 : ℝ) else -1) * (if cStar ≤ t then (1 : ℝ) else -1))]
  have hsplit : ∫ t : ℝ,
        (if -cStar ≤ t then (1 : ℝ) else -1) * (if cStar ≤ t then (1 : ℝ) else -1)
        ∂gaussianReal 0 1 =
      ∫ t : ℝ, (2 * (Set.Ici cStar).indicator (fun _ : ℝ ↦ (1 : ℝ)) t +
        2 * (Set.Iic (-cStar)).indicator (fun _ : ℝ ↦ (1 : ℝ)) t - 1)
        ∂gaussianReal 0 1 := by
    have hnull1d : (gaussianReal 0 1) {-cStar} = 0 := by
      rw [gaussianReal_of_var_ne_zero 0 one_ne_zero,
        withDensity_apply _ (measurableSet_singleton (-cStar)), lintegral_singleton]
      simp
    have hne : ∀ᵐ t ∂gaussianReal 0 1, t ≠ -cStar :=
      ae_iff.2 (by simpa [not_not] using hnull1d)
    refine integral_congr_ae ?_
    filter_upwards [hne] with t ht
    simp only [Set.indicator_apply, Set.mem_Ici, Set.mem_Iic]
    have hc : 0 < cStar := cStar_pos
    by_cases h1 : cStar ≤ t
    · simp only [show -cStar ≤ t by linarith, h1, show ¬(t ≤ -cStar) by linarith, ↓reduceIte]
      ring
    · by_cases h2 : t ≤ -cStar
      · have hlt : t < -cStar := lt_of_le_of_ne h2 ht
        simp only [not_le.2 hlt, h1, h2, ↓reduceIte]
        ring
      · simp only [show -cStar ≤ t by linarith, h1, h2, ↓reduceIte]
        ring
  have hi1 : Integrable (fun t : ℝ ↦ 2 * (Set.Ici cStar).indicator (fun _ : ℝ ↦ (1 : ℝ)) t)
      (gaussianReal 0 1) :=
    ((integrable_const (1 : ℝ)).indicator measurableSet_Ici).const_mul 2
  have hi2 : Integrable (fun t : ℝ ↦ 2 * (Set.Iic (-cStar)).indicator (fun _ : ℝ ↦ (1 : ℝ)) t)
      (gaussianReal 0 1) :=
    ((integrable_const (1 : ℝ)).indicator measurableSet_Iic).const_mul 2
  have hi12 : Integrable (fun t : ℝ ↦
      2 * (Set.Ici cStar).indicator (fun _ : ℝ ↦ (1 : ℝ)) t +
        2 * (Set.Iic (-cStar)).indicator (fun _ : ℝ ↦ (1 : ℝ)) t)
      (gaussianReal 0 1) :=
    hi1.add hi2
  have hIic : ∫ t : ℝ, (Set.Iic (-cStar)).indicator (fun _ : ℝ ↦ (1 : ℝ)) t
        ∂gaussianReal 0 1 = Phi (-cStar) := by
    rw [integral_indicator measurableSet_Iic, setIntegral_const, smul_eq_mul, mul_one]
    exact gaussianReal_Iic_eq_Phi (-cStar)
  rw [hsplit, integral_sub hi12 (integrable_const (1 : ℝ)),
    integral_add hi1 hi2, integral_const_mul, integral_const_mul,
    integral_gaussianReal_indicator_Ici, hIic, integral_const]
  simp only [Measure.real_def, measure_univ, ENNReal.toReal_one, one_smul]
  ring

/-- The simplest square-wave optimizer achieves `val_{A_{DR}}(f, g) = davieReedsVal`, hence
`davieReedsVal ≤ val(A_{DR})` for every `n ≥ 1`. -/
theorem operatorBilin_davieReedsOp_drSquareWave (n : ℕ) [NeZero n] :
    operatorBilin (davieReedsOp n) (drSquareWaveF n) (drSquareWaveG n)
      (isSignFunction_drSquareWaveF n).1
      (isSignFunction_drSquareWaveF n).abs_le_one = davieReedsVal := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne n)
  let hf := isSignFunction_drSquareWaveF (m + 1)
  let hg := isSignFunction_drSquareWaveG (m + 1)
  let fLp := boundedMeasurableToLpTwo (m + 1) (drSquareWaveF (m + 1)) hf.1 hf.abs_le_one
  let gLp := boundedMeasurableToLpTwo (m + 1) (drSquareWaveG (m + 1)) hg.1 hg.abs_le_one
  rw [davieReedsOp_def, operatorBilin_hermiteGameOp_eq_hermiteGameVal (m + 1) drCoeffs
    bddAbove_abs_drCoeffs hf.1 hf.abs_le_one hg.1 hg.abs_le_one, hermiteGameVal_def]
  have hsum : HasSum
      (fun k : ℕ ↦ drCoeffs k * ⟪hermiteProj (m + 1) k fLp, hermiteProj (m + 1) k gLp⟫_ℝ)
      ⟪hermiteGame (m + 1) drCoeffs bddAbove_abs_drCoeffs fLp, gLp⟫_ℝ :=
    hasSum_inner_hermiteGame (m + 1) drCoeffs bddAbove_abs_drCoeffs fLp gLp
  have hinner : HasSum
      (fun k : ℕ ↦ ⟪hermiteProj (m + 1) k fLp, hermiteProj (m + 1) k gLp⟫_ℝ)
      ⟪fLp, gLp⟫_ℝ :=
    hasSum_inner_hermiteProj (m + 1) fLp gLp
  have h1term : HasSum
      (fun k : ℕ ↦ (if k = 1 then (1 : ℝ) else 0) *
        ⟪hermiteProj (m + 1) k fLp, hermiteProj (m + 1) k gLp⟫_ℝ)
      (1 * ⟪hermiteProj (m + 1) 1 fLp, hermiteProj (m + 1) 1 gLp⟫_ℝ) := by
    simpa using (hasSum_single (1 : ℕ)
      (f := fun k : ℕ ↦ (if k = 1 then (1 : ℝ) else 0) *
        ⟪hermiteProj (m + 1) k fLp, hermiteProj (m + 1) k gLp⟫_ℝ)
      (fun k hk ↦ by simp [hk]))
  have hcomb := h1term.sub (hinner.mul_left lambdaStar)
  have hfun : (fun k : ℕ ↦ drCoeffs k * ⟪hermiteProj (m + 1) k fLp, hermiteProj (m + 1) k gLp⟫_ℝ) =
      fun k : ℕ ↦ (if k = 1 then (1 : ℝ) else 0) *
        ⟪hermiteProj (m + 1) k fLp, hermiteProj (m + 1) k gLp⟫_ℝ -
        lambdaStar * ⟪hermiteProj (m + 1) k fLp, hermiteProj (m + 1) k gLp⟫_ℝ := by
    ext k
    rw [drCoeffs_def]
    split_ifs <;> ring
  rw [hfun] at hsum
  have hval_eq : ⟪hermiteGame (m + 1) drCoeffs bddAbove_abs_drCoeffs fLp, gLp⟫_ℝ =
      1 * ⟪hermiteProj (m + 1) 1 fLp, hermiteProj (m + 1) 1 gLp⟫_ℝ -
        lambdaStar * ⟪fLp, gLp⟫_ℝ :=
    hsum.unique hcomb
  let φf : ℝ → ℝ := fun t ↦ if -cStar ≤ t then (1 : ℝ) else -1
  let φg : ℝ → ℝ := fun t ↦ if cStar ≤ t then (1 : ℝ) else -1
  have hae_f : (⇑fLp : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) =ᵐ[
      stdGaussian (EuclideanSpace ℝ (Fin (m + 1)))] fun x ↦ φf (x 0) :=
    coeFn_boundedMeasurableToLpTwo (m + 1) _ _ _
  have hae_g : (⇑gLp : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) =ᵐ[
      stdGaussian (EuclideanSpace ℝ (Fin (m + 1)))] fun x ↦ φg (x 0) :=
    coeFn_boundedMeasurableToLpTwo (m + 1) _ _ _
  have hp1 : ⟪hermiteProj (m + 1) 1 fLp, hermiteProj (m + 1) 1 gLp⟫_ℝ = 4 * phi cStar ^ 2 := by
    rw [inner_hermiteProj_one, Fin.sum_univ_succ]
    have hsucc : ∀ i : Fin m, hermiteOneCoeff (m + 1) fLp i.succ = 0 := fun i ↦
      hermiteOneCoeff_succ_eq_zero_of_eq_coord_zero m fLp (φ := φf) hae_f i
    have hf0 : hermiteOneCoeff (m + 1) fLp 0 = 2 * phi cStar := by
      rw [hermiteOneCoeff_def]
      have hcongr : ∫ x : EuclideanSpace ℝ (Fin (m + 1)), x 0 * fLp x
            ∂stdGaussian (EuclideanSpace ℝ (Fin (m + 1))) =
          ∫ x : EuclideanSpace ℝ (Fin (m + 1)), x 0 * drSquareWaveF (m + 1) x
            ∂stdGaussian (EuclideanSpace ℝ (Fin (m + 1))) := by
        refine integral_congr_ae ?_
        filter_upwards [hae_f] with x hx
        rw [hx]
        rfl
      rw [hcongr]
      simp only [drSquareWaveF]
      rw [integral_comp_coord_zero m (fun t : ℝ ↦
        t * (if -cStar ≤ t then (1 : ℝ) else -1))]
      have hi : Integrable (fun t : ℝ ↦ t) (gaussianReal 0 1) := by
        simpa using TauCeti.integrable_pow_gaussianReal 0 1 1
      have hi_ind : Integrable
          (fun t : ℝ ↦ 2 * (t * (Set.Ici (-cStar)).indicator (fun _ : ℝ ↦ (1 : ℝ)) t))
          (gaussianReal 0 1) := by
        have hcomp : ∀ t : ℝ, t * (Set.Ici (-cStar)).indicator (fun _ : ℝ ↦ (1 : ℝ)) t =
            (Set.Ici (-cStar)).indicator (fun s : ℝ ↦ s) t := fun t ↦ by
          simp [Set.indicator_apply]
        simp_rw [hcomp]
        exact (hi.indicator measurableSet_Ici).const_mul 2
      have hsplit : ∫ t : ℝ, t * (if -cStar ≤ t then (1 : ℝ) else -1) ∂gaussianReal 0 1 =
          ∫ t : ℝ, (2 * (t * (Set.Ici (-cStar)).indicator (fun _ : ℝ ↦ (1 : ℝ)) t) - t)
            ∂gaussianReal 0 1 := by
        refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
        simp only [Set.indicator_apply, Set.mem_Ici]
        split_ifs <;> ring
      have ht0 : ∫ t : ℝ, t ∂gaussianReal 0 1 = 0 :=
        integral_id_gaussianReal (μ := 0) (v := 1)
      rw [hsplit, integral_sub hi_ind hi, integral_const_mul,
        integral_gaussianReal_mul_indicator_Ici, phi_even]
      simp [ht0]
    have hg0 : hermiteOneCoeff (m + 1) gLp 0 = 2 * phi cStar := by
      rw [hermiteOneCoeff_def]
      have hcongr : ∫ x : EuclideanSpace ℝ (Fin (m + 1)), x 0 * gLp x
            ∂stdGaussian (EuclideanSpace ℝ (Fin (m + 1))) =
          ∫ x : EuclideanSpace ℝ (Fin (m + 1)), x 0 * drSquareWaveG (m + 1) x
            ∂stdGaussian (EuclideanSpace ℝ (Fin (m + 1))) := by
        refine integral_congr_ae ?_
        filter_upwards [hae_g] with x hx
        rw [hx]
        rfl
      rw [hcongr]
      simp only [drSquareWaveG]
      rw [integral_comp_coord_zero m (fun t : ℝ ↦
        t * (if cStar ≤ t then (1 : ℝ) else -1))]
      have hi : Integrable (fun t : ℝ ↦ t) (gaussianReal 0 1) := by
        simpa using TauCeti.integrable_pow_gaussianReal 0 1 1
      have hi_ind : Integrable
          (fun t : ℝ ↦ 2 * (t * (Set.Ici cStar).indicator (fun _ : ℝ ↦ (1 : ℝ)) t))
          (gaussianReal 0 1) := by
        have hcomp : ∀ t : ℝ, t * (Set.Ici cStar).indicator (fun _ : ℝ ↦ (1 : ℝ)) t =
            (Set.Ici cStar).indicator (fun s : ℝ ↦ s) t := fun t ↦ by
          simp [Set.indicator_apply]
        simp_rw [hcomp]
        exact (hi.indicator measurableSet_Ici).const_mul 2
      have hsplit : ∫ t : ℝ, t * (if cStar ≤ t then (1 : ℝ) else -1) ∂gaussianReal 0 1 =
          ∫ t : ℝ, (2 * (t * (Set.Ici cStar).indicator (fun _ : ℝ ↦ (1 : ℝ)) t) - t)
            ∂gaussianReal 0 1 := by
        refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
        simp only [Set.indicator_apply, Set.mem_Ici]
        split_ifs <;> ring
      have ht0 : ∫ t : ℝ, t ∂gaussianReal 0 1 = 0 :=
        integral_id_gaussianReal (μ := 0) (v := 1)
      rw [hsplit, integral_sub hi_ind hi, integral_const_mul,
        integral_gaussianReal_mul_indicator_Ici]
      simp [ht0]
    simp only [hsucc, zero_mul, Finset.sum_const_zero, add_zero, hf0, hg0]
    ring
  rw [hval_eq, hp1, inner_drSquareWave_eq m, davieReedsVal_def]
  ring

theorem davieReedsVal_le_operatorVal_davieReedsOp (n : ℕ) [NeZero n] :
    davieReedsVal ≤ operatorVal (davieReedsOp n) := by
  rw [← operatorBilin_davieReedsOp_drSquareWave n]
  exact operatorBilin_le_operatorVal (davieReedsOp n)
    (isSignFunction_drSquareWaveF n).1 (isSignFunction_drSquareWaveG n).1
    (isSignFunction_drSquareWaveF n).2 (isSignFunction_drSquareWaveG n).2

end SquareWaveExample

section DegreeThreeLowerBound

private theorem integral_Ioi_he3_mul_phi (a : ℝ) :
    ∫ t in Set.Ioi a, (t ^ 3 - 3 * t) * phi t = (a ^ 2 - 1) * phi a := by
  have hderiv : ∀ t ∈ Set.Ioi a,
      HasDerivAt (fun u : ℝ ↦ (1 - u ^ 2) * phi u) ((t ^ 3 - 3 * t) * phi t) t := fun t _ ↦ by
    have h1 : HasDerivAt (fun u : ℝ ↦ 1 - u ^ 2) (-2 * t) t := by
      convert ((hasDerivAt_pow 2 t).const_sub (1 : ℝ)) using 1
      ring
    convert h1.mul (hasDerivAt_phi t) using 1
    ring
  have htend : Tendsto (fun u : ℝ ↦ (1 - u ^ 2) * phi u) atTop (𝓝 0) := by
    have hpoly : Tendsto (fun u : ℝ ↦ (1 - u ^ 2) * Real.exp (-(u ^ 2) / 2)) atTop (𝓝 0) := by
      refine squeeze_zero_norm' (a := fun u : ℝ ↦ 8 / u ^ 2)
        (eventually_atTop.2 ⟨2, fun u hu ↦ ?_⟩) ?_
      · have hpos : 0 ≤ u ^ 2 / 2 := by positivity
        have hexp : (u ^ 2 / 2) ^ 2 / 2 ≤ Real.exp (u ^ 2 / 2) := by
          have hsum := Real.sum_le_exp_of_nonneg hpos 3
          simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
            Nat.factorial] at hsum
          norm_num at hsum
          nlinarith
        have hexp_pos : 0 < Real.exp (u ^ 2 / 2) := Real.exp_pos _
        have hinv : Real.exp (-(u ^ 2) / 2) = (Real.exp (u ^ 2 / 2))⁻¹ := by
          rw [← Real.exp_neg]
          ring_nf
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), hinv]
        have habs : |1 - u ^ 2| ≤ u ^ 2 := by
          rw [abs_le]
          constructor <;> nlinarith
        have hbound : u ^ 2 * (Real.exp (u ^ 2 / 2))⁻¹ ≤ 8 / u ^ 2 := by
          have hu4 : 0 < u ^ 4 := by positivity
          rw [← div_eq_mul_inv, div_le_div_iff₀ hexp_pos (by positivity : (0 : ℝ) < u ^ 2)]
          nlinarith
        exact (mul_le_mul_of_nonneg_right habs (inv_nonneg.2 hexp_pos.le)).trans hbound
      · simpa using (tendsto_const_nhds (x := (8 : ℝ))).div_atTop
          (tendsto_pow_atTop (by decide : 2 ≠ 0))
    have hphi_eq : (fun u : ℝ ↦ (1 - u ^ 2) * phi u) =
        fun u : ℝ ↦ (1 / √(2 * Real.pi)) * ((1 - u ^ 2) * Real.exp (-(u ^ 2) / 2)) := by
      ext u
      simp [phi_def]
      ring
    rw [hphi_eq]
    simpa using hpoly.const_mul (1 / √(2 * Real.pi))
  have hint : IntegrableOn (fun t : ℝ ↦ (t ^ 3 - 3 * t) * phi t) (Set.Ioi a) := by
    have h3 : Integrable (fun t : ℝ ↦ t ^ 3) (gaussianReal 0 1) :=
      TauCeti.integrable_pow_gaussianReal 0 1 3
    have h1 : Integrable (fun t : ℝ ↦ t) (gaussianReal 0 1) := by
      simpa using TauCeti.integrable_pow_gaussianReal 0 1 1
    have hi : Integrable (fun t : ℝ ↦ t ^ 3 - 3 * t) (gaussianReal 0 1) :=
      h3.sub (h1.const_mul 3)
    rw [gaussianReal_of_var_ne_zero 0 one_ne_zero,
      integrable_withDensity_iff (measurable_gaussianPDF 0 1)
        (ae_of_all _ fun _ ↦ gaussianPDF_lt_top)] at hi
    have heq : (fun t : ℝ ↦ (t ^ 3 - 3 * t) * phi t) =
        fun t : ℝ ↦ (t ^ 3 - 3 * t) * (gaussianPDF 0 1 t).toReal := by
      ext t
      rw [gaussianPDF_toReal_eq_phi]
    rw [heq]
    exact hi.integrableOn
  have hcont : ContinuousAt (fun u : ℝ ↦ (1 - u ^ 2) * phi u) a :=
    ((continuous_const.sub (continuous_pow 2)).mul continuous_phi).continuousAt
  have hftc := integral_Ioi_of_hasDerivAt_of_tendsto hcont.continuousWithinAt hderiv hint htend
  linarith

private theorem integral_he3_mul_drStripOuter1D :
    ∫ t : ℝ, (t ^ 3 - 3 * t) *
      (if cStar ≤ t then (1 : ℝ) else if t ≤ -cStar then -1 else 0)
      ∂gaussianReal 0 1 = 2 * (cStar ^ 2 - 1) * phi cStar := by
  let u1 : ℝ → ℝ := fun t ↦ if cStar ≤ t then 1 else if t ≤ -cStar then -1 else 0
  have hdens : ∫ t : ℝ, (t ^ 3 - 3 * t) * u1 t ∂gaussianReal 0 1 =
      ∫ t : ℝ, (t ^ 3 - 3 * t) * u1 t * phi t := by
    rw [gaussianReal_of_var_ne_zero 0 one_ne_zero,
      integral_withDensity_eq_integral_toReal_smul (measurable_gaussianPDF 0 1)
        (ae_of_all _ fun _ ↦ gaussianPDF_lt_top)]
    refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
    dsimp only
    rw [smul_eq_mul, gaussianPDF_toReal_eq_phi, mul_comm (phi t)]
  have h3 : Integrable (fun t : ℝ ↦ t ^ 3) (gaussianReal 0 1) :=
    TauCeti.integrable_pow_gaussianReal 0 1 3
  have h1 : Integrable (fun t : ℝ ↦ t) (gaussianReal 0 1) := by
    simpa using TauCeti.integrable_pow_gaussianReal 0 1 1
  have hi_base : Integrable (fun t : ℝ ↦ t ^ 3 - 3 * t) (gaussianReal 0 1) :=
    h3.sub (h1.const_mul 3)
  have hu1_meas : Measurable u1 :=
    Measurable.ite measurableSet_Ici measurable_const
      (Measurable.ite measurableSet_Iic measurable_const measurable_const)
  have hi_prod : Integrable (fun t : ℝ ↦ (t ^ 3 - 3 * t) * u1 t) (gaussianReal 0 1) := by
    have hmul := hi_base.bdd_mul (c := 1) hu1_meas.aestronglyMeasurable (ae_of_all _ fun t ↦ ?_)
    · exact hmul.congr (ae_of_all _ fun t ↦ mul_comm _ _)
    · dsimp only [u1]
      split_ifs <;> norm_num
  rw [gaussianReal_of_var_ne_zero 0 one_ne_zero,
    integrable_withDensity_iff (measurable_gaussianPDF 0 1)
      (ae_of_all _ fun _ ↦ gaussianPDF_lt_top)] at hi_prod
  have hi_vol : Integrable (fun t : ℝ ↦ (t ^ 3 - 3 * t) * u1 t * phi t) := by
    refine hi_prod.congr (ae_of_all _ fun t ↦ ?_)
    dsimp only
    rw [gaussianPDF_toReal_eq_phi]
  have hsplit : ∫ t : ℝ, (t ^ 3 - 3 * t) * u1 t * phi t =
      (∫ t in Set.Iio (0 : ℝ), (t ^ 3 - 3 * t) * u1 t * phi t) +
      (∫ t in Set.Ioi (0 : ℝ), (t ^ 3 - 3 * t) * u1 t * phi t) := by
    have hci : ∫ t in Set.Ici (0 : ℝ), (t ^ 3 - 3 * t) * u1 t * phi t =
        ∫ t in Set.Ioi (0 : ℝ), (t ^ 3 - 3 * t) * u1 t * phi t :=
      setIntegral_congr_set Ioi_ae_eq_Ici.symm
    rw [← hci, ← setIntegral_union (Set.Iio_disjoint_Ici le_rfl) measurableSet_Ici
      hi_vol.integrableOn hi_vol.integrableOn, Set.Iio_union_Ici, setIntegral_univ]
  have hneg_eq : ∫ t in Set.Iio (0 : ℝ), (t ^ 3 - 3 * t) * u1 t * phi t =
      ∫ t in Set.Ioi (0 : ℝ), (t ^ 3 - 3 * t) * u1 t * phi t := by
    rw [← integral_indicator measurableSet_Iio, ← integral_indicator measurableSet_Ioi,
      ← integral_neg_eq_self (fun t ↦ (Set.Ioi (0 : ℝ)).indicator
        (fun s ↦ (s ^ 3 - 3 * s) * u1 s * phi s) t)]
    refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
    simp only [Set.indicator_apply, Set.mem_Iio, Set.mem_Ioi, phi_even]
    by_cases ht0 : t = 0
    · subst ht0
      simp
    · by_cases hlt : t < 0
      · have hgt : 0 < -t := neg_pos.2 hlt
        simp only [hlt, hgt, ↓reduceIte]
        dsimp only [u1]
        have hc : 0 < cStar := cStar_pos
        by_cases h1' : t ≤ -cStar
        · simp only [show ¬(cStar ≤ t) by linarith, h1', show cStar ≤ -t by linarith, ↓reduceIte]
          ring
        · simp only [show ¬(cStar ≤ t) by linarith, h1',
            show ¬(cStar ≤ -t) by linarith, show ¬(-t ≤ -cStar) by linarith, ↓reduceIte]
          ring
      · have hgt : 0 < t := lt_of_le_of_ne (not_lt.1 hlt) (Ne.symm ht0)
        simp only [hlt, show ¬(0 < -t) by linarith, ↓reduceIte]
  have hpos_eq : ∫ t in Set.Ioi (0 : ℝ), (t ^ 3 - 3 * t) * u1 t * phi t =
      ∫ t in Set.Ioi cStar, (t ^ 3 - 3 * t) * phi t := by
    rw [setIntegral_congr_set (s := Set.Ioi cStar) (t := Set.Ici cStar) Ioi_ae_eq_Ici,
      ← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ici]
    refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
    simp only [Set.indicator_apply, Set.mem_Ioi, Set.mem_Ici]
    have hc : 0 < cStar := cStar_pos
    dsimp only [u1]
    by_cases hgt : 0 < t
    · by_cases hge : cStar ≤ t
      · simp only [hgt, hge, ↓reduceIte]; ring
      · simp only [hgt, hge, show ¬(t ≤ -cStar) by linarith, ↓reduceIte]; ring
    · simp only [hgt, show ¬(cStar ≤ t) by linarith, ↓reduceIte]
  rw [hdens, hsplit, hneg_eq, hpos_eq, integral_Ioi_he3_mul_phi]
  ring

private theorem norm_hermiteProj_three_drStripOuter_sq_ge (m : ℕ) :
    (0.0868 : ℝ) ≤
      ‖hermiteProj (m + 1) 3
        (boundedMeasurableToLpTwo (m + 1) (drStripOuter (m + 1))
          (measurable_drStripOuter (m + 1)) (abs_drStripOuter_le_one (m + 1)))‖ ^ 2 := by
  let uLp := boundedMeasurableToLpTwo (m + 1) (drStripOuter (m + 1))
    (measurable_drStripOuter (m + 1)) (abs_drStripOuter_le_one (m + 1))
  let φ : ℝ → ℝ := fun t ↦ if cStar ≤ t then (1 : ℝ) else if t ≤ -cStar then -1 else 0
  have hae : (⇑uLp : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) =ᵐ[
      stdGaussian (EuclideanSpace ℝ (Fin (m + 1)))] fun x ↦ φ (x 0) :=
    coeFn_boundedMeasurableToLpTwo (m + 1) (drStripOuter (m + 1))
      (measurable_drStripOuter (m + 1)) (abs_drStripOuter_le_one (m + 1))
  have hnorm := norm_hermiteProj_three_sq_of_eq_coord_zero m uLp (φ := φ) hae
  rw [hnorm, integral_he3_mul_drStripOuter1D]
  have hc0 : 0 ≤ cStar := cStar_pos.le
  have hc2 : cStar ^ 2 ≤ (0.2558 : ℝ) ^ 2 := by
    nlinarith [cStar_le]
  have h1mc : (0.9345 : ℝ) ≤ 1 - cStar ^ 2 := by linarith
  have hphi : (0.3861 : ℝ) ≤ phi cStar := phi_cStar_ge
  have hprod : (0.7216 : ℝ) ≤ 2 * (1 - cStar ^ 2) * phi cStar := by
    nlinarith
  have hsq : (2 * (cStar ^ 2 - 1) * phi cStar) ^ 2 =
      (2 * (1 - cStar ^ 2) * phi cStar) ^ 2 := by ring
  rw [hsq]
  nlinarith

private theorem gaussianReal_abs_lt_cStar_le :
    (gaussianReal 0 1).real {t : ℝ | |t| < cStar} ≤ (0.2019 : ℝ) := by
  have hcompl : {t : ℝ | |t| < cStar} = ({t : ℝ | cStar ≤ |t|})ᶜ := by
    ext t
    simp [not_le]
  have hmeas : MeasurableSet {t : ℝ | cStar ≤ |t|} :=
    measurableSet_Ici.preimage continuous_abs.measurable
  rw [hcompl, measureReal_compl hmeas]
  simp only [Measure.real_def, measure_univ, ENNReal.toReal_one]
  rw [← Measure.real_def, gaussianReal_abs_ge_eq cStar_pos.le]
  have hphi4 : 4 * Phi (-cStar) - 1 = 4 * phi cStar ^ 2 :=
    four_mul_Phi_neg_cStar_sub_one
  have hphi_sq : (0.3861 : ℝ) ^ 2 ≤ phi cStar ^ 2 := by
    nlinarith [phi_cStar_ge]
  linarith

private theorem norm_hermiteProj_three_drStripInner_sq_le (m : ℕ)
    {f : EuclideanSpace ℝ (Fin (m + 1)) → ℝ} (hf : Measurable f)
    (hf1 : ∀ x, |f x| ≤ 1) :
    ‖hermiteProj (m + 1) 3
      (boundedMeasurableToLpTwo (m + 1) (drStripInner (m + 1) f)
        (measurable_drStripInner hf) (abs_drStripInner_le_one hf1))‖ ^ 2 ≤
      (0.0408 : ℝ) := by
  let h := drStripInner (m + 1) f
  let hLp := boundedMeasurableToLpTwo (m + 1) h
    (measurable_drStripInner hf) (abs_drStripInner_le_one hf1)
  have hzero : ∀ x : EuclideanSpace ℝ (Fin (m + 1)), cStar ≤ |x 0| → h x = 0 := by
    intro x hx
    simp [h, drStripInner, not_lt.2 hx]
  have hbound := norm_hermiteProj_three_sq_le_of_eq_zero_outside_strip m cStar_lt_one.le
    h (measurable_drStripInner hf) (abs_drStripInner_le_one hf1) hzero
  have hh_norm : ‖hLp‖ ^ 2 ≤ (0.2019 : ℝ) := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    have hcongr : ∫ x : EuclideanSpace ℝ (Fin (m + 1)), ⟪hLp x, hLp x⟫_ℝ
          ∂stdGaussian (EuclideanSpace ℝ (Fin (m + 1))) =
        ∫ x : EuclideanSpace ℝ (Fin (m + 1)), (h x) ^ 2
          ∂stdGaussian (EuclideanSpace ℝ (Fin (m + 1))) := by
      refine integral_congr_ae ?_
      filter_upwards [coeFn_boundedMeasurableToLpTwo (m + 1) h
        (measurable_drStripInner hf) (abs_drStripInner_le_one hf1)] with x hx
      rw [hx]
      simp [sq]
    rw [hcongr]
    let stripSet : Set (EuclideanSpace ℝ (Fin (m + 1))) := {x | |x 0| < cStar}
    have hmeas_strip : MeasurableSet stripSet :=
      measurableSet_Iio.preimage (continuous_abs.measurable.comp
        (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin (m + 1))).continuous.measurable)
    have hi_h : Integrable (fun x : EuclideanSpace ℝ (Fin (m + 1)) ↦ (h x) ^ 2)
        (stdGaussian (EuclideanSpace ℝ (Fin (m + 1)))) := by
      refine Integrable.of_bound
        ((measurable_drStripInner hf).pow_const 2).aestronglyMeasurable 1
        (ae_of_all _ fun x ↦ ?_)
      rw [Real.norm_eq_abs, abs_sq]
      obtain ⟨hb1, hb2⟩ := abs_le.1 (abs_drStripInner_le_one hf1 x)
      nlinarith
    have hi_ind : Integrable (stripSet.indicator (fun _ ↦ (1 : ℝ)))
        (stdGaussian (EuclideanSpace ℝ (Fin (m + 1)))) :=
      (integrable_const (1 : ℝ)).indicator hmeas_strip
    have hle_ind : ∫ x : EuclideanSpace ℝ (Fin (m + 1)), (h x) ^ 2
          ∂stdGaussian (EuclideanSpace ℝ (Fin (m + 1))) ≤
        ∫ x : EuclideanSpace ℝ (Fin (m + 1)), stripSet.indicator (fun _ ↦ (1 : ℝ)) x
          ∂stdGaussian (EuclideanSpace ℝ (Fin (m + 1))) := by
      refine integral_mono hi_h hi_ind fun x ↦ ?_
      simp only [Set.indicator_apply, stripSet, Set.mem_ofPred_eq, h, drStripInner]
      split_ifs with hlt
      · obtain ⟨hb1, hb2⟩ := abs_le.1 (hf1 x)
        nlinarith
      · norm_num
    have hind_val : ∫ x : EuclideanSpace ℝ (Fin (m + 1)),
          stripSet.indicator (fun _ ↦ (1 : ℝ)) x
          ∂stdGaussian (EuclideanSpace ℝ (Fin (m + 1))) =
        (gaussianReal 0 1).real {t : ℝ | |t| < cStar} := by
      rw [integral_indicator hmeas_strip, setIntegral_const, smul_eq_mul, mul_one]
      have hmp := measurePreserving_coord_zero m
      have hpre : stripSet =
          (fun x : EuclideanSpace ℝ (Fin (m + 1)) ↦ x 0) ⁻¹' {t : ℝ | |t| < cStar} := rfl
      have hmeas_t : MeasurableSet {t : ℝ | |t| < cStar} :=
        measurableSet_Iio.preimage continuous_abs.measurable
      rw [hpre, Measure.real_def, hmp.measure_preimage hmeas_t.nullMeasurableSet,
        ← Measure.real_def]
    linarith [gaussianReal_abs_lt_cStar_le]
  have hmeas_strip_le : (gaussianReal 0 1).real {t : ℝ | |t| < cStar} ≤ (0.2019 : ℝ) :=
    gaussianReal_abs_lt_cStar_le
  have hnonneg1 : 0 ≤ (gaussianReal 0 1).real {t : ℝ | |t| < cStar} := measureReal_nonneg
  have hnonneg2 : 0 ≤ ‖hLp‖ ^ 2 := sq_nonneg _
  nlinarith

private theorem he3_inner_ge_of_isDrAlignedStripPair (m : ℕ)
    {f g : EuclideanSpace ℝ (Fin (m + 1)) → ℝ}
    (hstrip : IsDrAlignedStripPair (m + 1) f g) :
    (0.046 : ℝ) ≤
      ⟪hermiteProj (m + 1) 3
          (boundedMeasurableToLpTwo (m + 1) f hstrip.1.1 hstrip.1.abs_le_one),
        hermiteProj (m + 1) 3
          (boundedMeasurableToLpTwo (m + 1) g hstrip.2.1.1 hstrip.2.1.abs_le_one)⟫_ℝ := by
  let fLp := boundedMeasurableToLpTwo (m + 1) f hstrip.1.1 hstrip.1.abs_le_one
  let gLp := boundedMeasurableToLpTwo (m + 1) g hstrip.2.1.1 hstrip.2.1.abs_le_one
  let uLp := boundedMeasurableToLpTwo (m + 1) (drStripOuter (m + 1))
    (measurable_drStripOuter (m + 1)) (abs_drStripOuter_le_one (m + 1))
  let hLp := boundedMeasurableToLpTwo (m + 1) (drStripInner (m + 1) f)
    (measurable_drStripInner hstrip.1.1) (abs_drStripInner_le_one hstrip.1.abs_le_one)
  have hf_eq : fLp = uLp + hLp := by
    ext1
    filter_upwards [coeFn_boundedMeasurableToLpTwo (m + 1) f hstrip.1.1 hstrip.1.abs_le_one,
      coeFn_boundedMeasurableToLpTwo (m + 1) (drStripOuter (m + 1))
        (measurable_drStripOuter (m + 1)) (abs_drStripOuter_le_one (m + 1)),
      coeFn_boundedMeasurableToLpTwo (m + 1) (drStripInner (m + 1) f)
        (measurable_drStripInner hstrip.1.1) (abs_drStripInner_le_one hstrip.1.abs_le_one),
      Lp.coeFn_add uLp hLp, hstrip.2.2] with x hfx hux hhx hadd hst
    rw [hadd, Pi.add_apply, hfx, hux, hhx]
    dsimp only [drStripOuter, drStripInner]
    have hc : 0 < cStar := cStar_pos
    by_cases h1 : cStar ≤ x 0
    · simp only [h1, not_lt.2 (h1.trans (le_abs_self _)), ↓reduceIte, add_zero]
      exact (hst.1 h1).1
    · by_cases h2 : x 0 ≤ -cStar
      · have habs : cStar ≤ |x 0| := le_abs.2 (Or.inr (by linarith))
        simp only [h1, h2, not_lt.2 habs, ↓reduceIte, add_zero]
        exact (hst.2.1 h2).1
      · have hlt1 : -cStar < x 0 := lt_of_not_ge h2
        have hlt2 : x 0 < cStar := lt_of_not_ge h1
        have habs : |x 0| < cStar := abs_lt.2 ⟨hlt1, hlt2⟩
        simp only [h1, h2, habs, ↓reduceIte, zero_add]
  have hg_eq : gLp = uLp - hLp := by
    ext1
    filter_upwards [coeFn_boundedMeasurableToLpTwo (m + 1) g hstrip.2.1.1 hstrip.2.1.abs_le_one,
      coeFn_boundedMeasurableToLpTwo (m + 1) (drStripOuter (m + 1))
        (measurable_drStripOuter (m + 1)) (abs_drStripOuter_le_one (m + 1)),
      coeFn_boundedMeasurableToLpTwo (m + 1) (drStripInner (m + 1) f)
        (measurable_drStripInner hstrip.1.1) (abs_drStripInner_le_one hstrip.1.abs_le_one),
      Lp.coeFn_sub uLp hLp, hstrip.2.2] with x hgx hux hhx hsub hst
    rw [hsub, Pi.sub_apply, hgx, hux, hhx]
    dsimp only [drStripOuter, drStripInner]
    have hc : 0 < cStar := cStar_pos
    by_cases h1 : cStar ≤ x 0
    · simp only [h1, not_lt.2 (h1.trans (le_abs_self _)), ↓reduceIte, sub_zero]
      exact (hst.1 h1).2
    · by_cases h2 : x 0 ≤ -cStar
      · have habs : cStar ≤ |x 0| := le_abs.2 (Or.inr (by linarith))
        simp only [h1, h2, not_lt.2 habs, ↓reduceIte, sub_zero]
        exact (hst.2.1 h2).2
      · have hlt1 : -cStar < x 0 := lt_of_not_ge h2
        have hlt2 : x 0 < cStar := lt_of_not_ge h1
        have habs : |x 0| < cStar := abs_lt.2 ⟨hlt1, hlt2⟩
        simp only [h1, h2, habs, ↓reduceIte, zero_sub]
        linarith [hst.2.2 hlt1 hlt2]
  have hproj_f : hermiteProj (m + 1) 3 fLp =
      hermiteProj (m + 1) 3 uLp + hermiteProj (m + 1) 3 hLp := by
    rw [hf_eq, map_add]
  have hproj_g : hermiteProj (m + 1) 3 gLp =
      hermiteProj (m + 1) 3 uLp - hermiteProj (m + 1) 3 hLp := by
    rw [hg_eq, map_sub]
  have hinner_split :
      ⟪hermiteProj (m + 1) 3 fLp, hermiteProj (m + 1) 3 gLp⟫_ℝ =
        ‖hermiteProj (m + 1) 3 uLp‖ ^ 2 - ‖hermiteProj (m + 1) 3 hLp‖ ^ 2 := by
    rw [hproj_f, hproj_g, inner_add_left, inner_sub_right, inner_sub_right,
      real_inner_comm (hermiteProj (m + 1) 3 hLp) (hermiteProj (m + 1) 3 uLp),
      real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
    ring
  have hu := norm_hermiteProj_three_drStripOuter_sq_ge m
  have hh := norm_hermiteProj_three_drStripInner_sq_le m hstrip.1.1 hstrip.1.abs_le_one
  linarith

/-- **Lemma 3.3**: Every pair of Davie–Reeds strip functions
`f, g : ℝ^n → {±1}` (`n ≥ 1`) satisfies `⟪Π_3 f, Π_3 g⟫ ≥ 0.046`. -/
theorem he3_inner_ge_of_isDrStripPair (n : ℕ) [NeZero n]
    {f g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : Measurable f) (hf1 : ∀ x, |f x| ≤ 1)
    (hg : Measurable g) (hg1 : ∀ x, |g x| ≤ 1)
    (hstrip : IsDrStripPair n f g) :
    (0.046 : ℝ) ≤
      ⟪hermiteProj n 3 (boundedMeasurableToLpTwo n f hf hf1),
        hermiteProj n 3 (boundedMeasurableToLpTwo n g hg hg1)⟫_ℝ := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne n)
  obtain ⟨T, hT⟩ := hstrip
  let E := orthogonalToLinearIsometryEquiv T
  let fT : EuclideanSpace ℝ (Fin (m + 1)) → ℝ := fun x ↦ f (E x)
  let gT : EuclideanSpace ℝ (Fin (m + 1)) → ℝ := fun x ↦ g (E x)
  have hfT : Measurable fT := hf.comp E.continuous.measurable
  have hgT : Measurable gT := hg.comp E.continuous.measurable
  have hfT1 : ∀ x, |fT x| ≤ 1 := fun x ↦ hf1 (E x)
  have hgT1 : ∀ x, |gT x| ≤ 1 := fun x ↦ hg1 (E x)
  have hrot_f : boundedMeasurableToLpTwo (m + 1) fT hfT hfT1 =
      rotateLp E (boundedMeasurableToLpTwo (m + 1) f hf hf1) :=
    (rotateLp_boundedMeasurableToLpTwo (m + 1) E hf hf1).symm
  have hrot_g : boundedMeasurableToLpTwo (m + 1) gT hgT hgT1 =
      rotateLp E (boundedMeasurableToLpTwo (m + 1) g hg hg1) :=
    (rotateLp_boundedMeasurableToLpTwo (m + 1) E hg hg1).symm
  have hinner_rot :
      ⟪hermiteProj (m + 1) 3 (boundedMeasurableToLpTwo (m + 1) fT hfT hfT1),
        hermiteProj (m + 1) 3 (boundedMeasurableToLpTwo (m + 1) gT hgT hgT1)⟫_ℝ =
      ⟪hermiteProj (m + 1) 3 (boundedMeasurableToLpTwo (m + 1) f hf hf1),
        hermiteProj (m + 1) 3 (boundedMeasurableToLpTwo (m + 1) g hg hg1)⟫_ℝ := by
    rw [hrot_f, hrot_g, hermiteProj_rotateLp, hermiteProj_rotateLp, (rotateLp E).inner_map_map]
  rw [← hinner_rot]
  exact he3_inner_ge_of_isDrAlignedStripPair m hT

end DegreeThreeLowerBound

end Papers.arxiv_2603_30039
