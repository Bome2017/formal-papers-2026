module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gholamreza Rahimlou, Vahid Sadri,
   "Generalized norm retrieval and generalized phase retrieval in Hilbert spaces",
   arXiv:2606.12593, https://arxiv.org/abs/2606.12593. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.GeneralizedFrame.Defs
import Mathlib.Analysis.InnerProductSpace.l2Space

/-!
# Generalized Phase Retrieval and Generalized Norm Retrieval: Definitions and Perturbation

Core definitions of generalized phase retrieval (`IsGPhaseRetrieval`) and generalized norm
retrieval (`IsGNormRetrieval`) for families of bounded linear operators between inner product
spaces, together with g-frame/g-Bessel perturbation bounds and basic implications from tight
g-frames.

## Main declarations

- `IsGPhaseRetrieval`, `isGPhaseRetrieval_def`, `isGPhaseRetrieval_iff`: generalized phase
  retrieval predicate for fiberwise operator families `Λ : ∀ i : ι, H →L[𝕜] K i`.
- `IsGNormRetrieval`, `isGNormRetrieval_def`, `isGNormRetrieval_iff`: generalized norm
  retrieval predicate for fiberwise operator families `Λ : ∀ i : ι, H →L[𝕜] K i`.
- `IsGPhaseRetrieval.isGNormRetrieval`: every g-phase retrieval family is a g-norm retrieval
  family.
- `IsTightGFrameWithBound.isGNormRetrieval`, `IsTightGFrame.isGNormRetrieval`: every tight
  g-frame performs g-norm retrieval.
- `gBessel_perturbation`, `gFrame_perturbation`: perturbation stability of g-Bessel families
  and g-frames under `ℓ²` operator-difference bounds.

## Source correspondence

From `g-retrieval-new.tex` (`arXiv:2606.12593`):

- Section 1 (Definitions 1.1–1.2): classical frames and g-frames are imported directly
  from `PaperLib.Analysis.SeipSamplingInterpolation.HilbertFrame` and
  `PaperLib.Analysis.GeneralizedFrame.Defs`.
- Section 1 (Lemma 1.1, lines 102–109): `gFrame_perturbation` and `gBessel_perturbation`.
- Section 2 (lines 113–123): `IsGPhaseRetrieval`, `IsGNormRetrieval`,
  `IsGPhaseRetrieval.isGNormRetrieval`, and `IsTightGFrame.isGNormRetrieval`.

See `README.md#formalization-notes` for Section 2 formalization notes addressed in
`EuclideanStability.lean` and `Examples.lean`.
-/

public section

open Filter Set Topology ContinuousLinearMap InnerProductSpace
open scoped ENNReal NNReal lp

namespace Papers.arxiv_2606_12593

section Definitions

variable {𝕜 H ι : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
variable {K : ι → Type*} [∀ i, NormedAddCommGroup (K i)] [∀ i, InnerProductSpace 𝕜 (K i)]
variable {Λ : ∀ i : ι, H →L[𝕜] K i}

/-- A fiberwise family of bounded linear operators `Λ : ∀ i : ι, H →L[𝕜] K i` performs
generalized phase retrieval (g-phase retrieval) if any two vectors `x, y : H` satisfying
`‖Λ i x‖ = ‖Λ i y‖` for all `i : ι` differ by a unimodular scalar `c : 𝕜` (`‖c‖ = 1`). -/
def IsGPhaseRetrieval (Λ : ∀ i : ι, H →L[𝕜] K i) : Prop :=
  ∀ x y : H, (∀ i : ι, ‖Λ i x‖ = ‖Λ i y‖) → ∃ c : 𝕜, ‖c‖ = 1 ∧ x = c • y

/-- Definitional equation for `IsGPhaseRetrieval`. -/
theorem isGPhaseRetrieval_def (Λ : ∀ i : ι, H →L[𝕜] K i) :
    IsGPhaseRetrieval Λ =
      ∀ x y : H, (∀ i : ι, ‖Λ i x‖ = ‖Λ i y‖) → ∃ c : 𝕜, ‖c‖ = 1 ∧ x = c • y := by
  rfl

/-- Characterization of `IsGPhaseRetrieval`. -/
@[simp] theorem isGPhaseRetrieval_iff :
    IsGPhaseRetrieval Λ ↔
      ∀ x y : H, (∀ i : ι, ‖Λ i x‖ = ‖Λ i y‖) → ∃ c : 𝕜, ‖c‖ = 1 ∧ x = c • y := by
  rfl

/-- A fiberwise family of bounded linear operators `Λ : ∀ i : ι, H →L[𝕜] K i` performs
generalized norm retrieval (g-norm retrieval) if any two vectors `x, y : H` satisfying
`‖Λ i x‖ = ‖Λ i y‖` for all `i : ι` have equal norms `‖x‖ = ‖y‖`. -/
def IsGNormRetrieval (Λ : ∀ i : ι, H →L[𝕜] K i) : Prop :=
  ∀ x y : H, (∀ i : ι, ‖Λ i x‖ = ‖Λ i y‖) → ‖x‖ = ‖y‖

/-- Definitional equation for `IsGNormRetrieval`. -/
theorem isGNormRetrieval_def (Λ : ∀ i : ι, H →L[𝕜] K i) :
    IsGNormRetrieval Λ = ∀ x y : H, (∀ i : ι, ‖Λ i x‖ = ‖Λ i y‖) → ‖x‖ = ‖y‖ := by
  rfl

/-- Characterization of `IsGNormRetrieval`. -/
@[simp] theorem isGNormRetrieval_iff :
    IsGNormRetrieval Λ ↔ ∀ x y : H, (∀ i : ι, ‖Λ i x‖ = ‖Λ i y‖) → ‖x‖ = ‖y‖ := by
  rfl

/-- Every g-phase retrieval family is a g-norm retrieval family. -/
theorem IsGPhaseRetrieval.isGNormRetrieval (hΛ : IsGPhaseRetrieval Λ) :
    IsGNormRetrieval Λ := by
  intro x y hxy
  obtain ⟨c, hc, rfl⟩ := hΛ x y hxy
  rw [norm_smul, hc, one_mul]

/-- Every `A`-tight g-frame performs g-norm retrieval. -/
theorem IsTightGFrameWithBound.isGNormRetrieval {A : ℝ} (hΛ : IsTightGFrameWithBound Λ A) :
    IsGNormRetrieval Λ := by
  have hAA : IsGFrameWithBounds Λ A A := isTightGFrameWithBound_iff.mp hΛ
  intro x y hxy
  have hsq : A * ‖x‖ ^ 2 = A * ‖y‖ ^ 2 := by
    calc A * ‖x‖ ^ 2 = ∑' i, ‖Λ i x‖ ^ 2 := (hΛ.tsum_eq x).symm
      _ = ∑' i, ‖Λ i y‖ ^ 2 := by
          congr 1; ext i; rw [hxy i]
      _ = A * ‖y‖ ^ 2 := hΛ.tsum_eq y
  have hnorm_sq : ‖x‖ ^ 2 = ‖y‖ ^ 2 := mul_left_cancel₀ hAA.lower_pos.ne' hsq
  nlinarith [norm_nonneg x, norm_nonneg y]

/-- Every tight g-frame performs g-norm retrieval. -/
theorem IsTightGFrame.isGNormRetrieval (hΛ : IsTightGFrame Λ) :
    IsGNormRetrieval Λ := by
  obtain ⟨A, hA⟩ := isTightGFrame_iff.mp hΛ
  exact IsTightGFrameWithBound.isGNormRetrieval hA

end Definitions

section Perturbation

variable {𝕜 H ι : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
variable {K : ι → Type*} [∀ i, NormedAddCommGroup (K i)] [∀ i, InnerProductSpace 𝕜 (K i)]

private lemma tsum_norm_sq_eq_lp_norm_sq (u : lp K 2) :
    (∑' i, ‖u i‖ ^ 2) = ‖u‖ ^ 2 := by
  have h2 : ((2 : ℝ≥0∞).toReal : ℝ) = 2 := by norm_num
  have hnorm := lp.norm_rpow_eq_tsum (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal) u
  simpa [h2, Real.rpow_two] using hnorm.symm

private lemma norm_lp_le_sqrt_mul_norm (u : lp K 2) {C : ℝ} (hC : 0 ≤ C)
    {x : H} (hsum : (∑' i, ‖u i‖ ^ 2) ≤ C * ‖x‖ ^ 2) :
    ‖u‖ ≤ Real.sqrt C * ‖x‖ := by
  rw [← Real.sqrt_sq (norm_nonneg u),
    ← Real.sqrt_sq (mul_nonneg (Real.sqrt_nonneg C) (norm_nonneg x))]
  refine Real.sqrt_le_sqrt ?_
  rw [← tsum_norm_sq_eq_lp_norm_sq u, mul_pow, Real.sq_sqrt hC]
  exact hsum

private lemma sqrt_mul_norm_le_norm_lp (u : lp K 2) {C : ℝ} (hC : 0 ≤ C)
    {x : H} (hsum : C * ‖x‖ ^ 2 ≤ ∑' i, ‖u i‖ ^ 2) :
    Real.sqrt C * ‖x‖ ≤ ‖u‖ := by
  rw [← Real.sqrt_sq (norm_nonneg u),
    ← Real.sqrt_sq (mul_nonneg (Real.sqrt_nonneg C) (norm_nonneg x))]
  refine Real.sqrt_le_sqrt ?_
  rw [← tsum_norm_sq_eq_lp_norm_sq u, mul_pow, Real.sq_sqrt hC]
  exact hsum

/-- Perturbation stability of g-Bessel families: if `Λ` is a `B`-g-Bessel family and
`∑' i, ‖Λ i x - Θ i x‖ ^ 2 ≤ R * ‖x‖ ^ 2` for all `x : H` with `0 ≤ R`, then `Θ` is a
`(√B + √R)²`-g-Bessel family. -/
theorem gBessel_perturbation {Λ Θ : ∀ i : ι, H →L[𝕜] K i} {B R : ℝ}
    (hΛ : IsGBesselWithBound Λ B) (hR : 0 ≤ R)
    (hdiff : ∀ x : H,
      Summable (fun i ↦ ‖Λ i x - Θ i x‖ ^ 2) ∧ (∑' i, ‖Λ i x - Θ i x‖ ^ 2) ≤ R * ‖x‖ ^ 2) :
    IsGBesselWithBound Θ ((Real.sqrt B + Real.sqrt R) ^ 2) := by
  have hDiffBess : IsGBesselWithBound (fun i ↦ Λ i - Θ i) R :=
    isGBesselWithBound_iff.mpr ⟨hR, hdiff⟩
  refine isGBesselWithBound_iff.mpr ⟨sq_nonneg _, fun x ↦ ?_⟩
  let u : lp K 2 := ⟨fun i ↦ Λ i x, hΛ.memℓp x⟩
  let d : lp K 2 := ⟨fun i ↦ (Λ i - Θ i) x, hDiffBess.memℓp x⟩
  have hud : ((u - d : lp K 2) : ∀ i, K i) = fun i ↦ Θ i x := by
    ext i
    simp only [lp.coeFn_sub, u, d, sub_apply, Pi.sub_apply]
    exact sub_sub_cancel _ _
  have hmem : Memℓp (fun i ↦ Θ i x) 2 := hud ▸ (u - d).2
  have h2 : ((2 : ℝ≥0∞).toReal : ℝ) = 2 := by norm_num
  have hsum : Summable (fun i ↦ ‖Θ i x‖ ^ 2) := by
    simpa [h2, Real.rpow_two] using hmem.summable (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)
  refine ⟨hsum, ?_⟩
  let w : lp K 2 := ⟨fun i ↦ Θ i x, hmem⟩
  have hw_eq : w = u - d := by
    ext i
    simp only [lp.coeFn_sub, w, u, d, sub_apply, Pi.sub_apply]
    exact (sub_sub_cancel _ _).symm
  have hnorm_le : ‖w‖ ≤ (Real.sqrt B + Real.sqrt R) * ‖x‖ := by
    rw [hw_eq]
    calc ‖u - d‖ ≤ ‖u‖ + ‖d‖ := norm_sub_le u d
      _ ≤ Real.sqrt B * ‖x‖ + Real.sqrt R * ‖x‖ :=
          add_le_add (norm_lp_le_sqrt_mul_norm u hΛ.nonneg (by simpa [u] using hΛ.tsum_le x))
            (norm_lp_le_sqrt_mul_norm d hR (by simpa [d] using (hdiff x).2))
      _ = (Real.sqrt B + Real.sqrt R) * ‖x‖ := by ring
  have htsum_w : (∑' i, ‖Θ i x‖ ^ 2) = ‖w‖ ^ 2 := by
    simpa [w] using tsum_norm_sq_eq_lp_norm_sq w
  rw [htsum_w]
  calc ‖w‖ ^ 2 ≤ ((Real.sqrt B + Real.sqrt R) * ‖x‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg w) hnorm_le 2
    _ = (Real.sqrt B + Real.sqrt R) ^ 2 * ‖x‖ ^ 2 := by ring

/-- Perturbation stability of g-frames (Najati–Faroughi–Rahimi 2008): if `Λ` is an
`(A, B)`-g-frame and `∑' i, ‖Λ i x - Θ i x‖ ^ 2 ≤ R * ‖x‖ ^ 2` for all `x : H` with `0 ≤ R < A`,
then `Θ` is a `((√A - √R)², (√B + √R)²) `-g-frame. -/
theorem gFrame_perturbation {Λ Θ : ∀ i : ι, H →L[𝕜] K i} {A B R : ℝ}
    (hΛ : IsGFrameWithBounds Λ A B) (hR0 : 0 ≤ R) (hRA : R < A)
    (hdiff : ∀ x : H,
      Summable (fun i ↦ ‖Λ i x - Θ i x‖ ^ 2) ∧ (∑' i, ‖Λ i x - Θ i x‖ ^ 2) ≤ R * ‖x‖ ^ 2) :
    IsGFrameWithBounds Θ ((Real.sqrt A - Real.sqrt R) ^ 2) ((Real.sqrt B + Real.sqrt R) ^ 2) := by
  have hbess := gBessel_perturbation hΛ.isGBesselWithBound hR0 hdiff
  have hDiffBess : IsGBesselWithBound (fun i ↦ Λ i - Θ i) R :=
    isGBesselWithBound_iff.mpr ⟨hR0, hdiff⟩
  have hsqrt_lt : Real.sqrt R < Real.sqrt A := Real.sqrt_lt_sqrt hR0 hRA
  have hdiff_pos : 0 < Real.sqrt A - Real.sqrt R := sub_pos.mpr hsqrt_lt
  have hle_bounds : (Real.sqrt A - Real.sqrt R) ^ 2 ≤ (Real.sqrt B + Real.sqrt R) ^ 2 := by
    refine pow_le_pow_left₀ hdiff_pos.le ?_ 2
    have hAB : Real.sqrt A ≤ Real.sqrt B := Real.sqrt_le_sqrt hΛ.le
    linarith [Real.sqrt_nonneg R]
  refine isGFrameWithBounds_iff.mpr ⟨sq_pos_of_pos hdiff_pos, hle_bounds, fun x ↦ ?_⟩
  refine ⟨hbess.summable x, ?_, hbess.tsum_le x⟩
  let u : lp K 2 := ⟨fun i ↦ Λ i x, hΛ.isGBesselWithBound.memℓp x⟩
  let d : lp K 2 := ⟨fun i ↦ (Λ i - Θ i) x, hDiffBess.memℓp x⟩
  let w : lp K 2 := ⟨fun i ↦ Θ i x, hbess.memℓp x⟩
  have huw : u = w + d := by
    ext i
    simp only [lp.coeFn_add, u, w, d, sub_apply, Pi.add_apply]
    exact (add_sub_cancel _ _).symm
  have hlow : (Real.sqrt A - Real.sqrt R) * ‖x‖ ≤ ‖w‖ := by
    have hu_ge : Real.sqrt A * ‖x‖ ≤ ‖u‖ :=
      sqrt_mul_norm_le_norm_lp u hΛ.lower_pos.le (by simpa [u] using hΛ.lower_le x)
    have hd_le : ‖d‖ ≤ Real.sqrt R * ‖x‖ :=
      norm_lp_le_sqrt_mul_norm d hR0 (by simpa [d] using (hdiff x).2)
    have htri : ‖u‖ ≤ ‖w‖ + ‖d‖ := by
      rw [huw]
      exact norm_add_le w d
    linarith
  have htsum_w : (∑' i, ‖Θ i x‖ ^ 2) = ‖w‖ ^ 2 := by
    simpa [w] using tsum_norm_sq_eq_lp_norm_sq w
  rw [htsum_w]
  calc (Real.sqrt A - Real.sqrt R) ^ 2 * ‖x‖ ^ 2
      = ((Real.sqrt A - Real.sqrt R) * ‖x‖) ^ 2 := by ring
    _ ≤ ‖w‖ ^ 2 := pow_le_pow_left₀ (mul_nonneg hdiff_pos.le (norm_nonneg x)) hlow 2

end Perturbation

end Papers.arxiv_2606_12593
