module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dae Won Yoon, Chul Woo Lee, Jae won Lee,
   "Intrinsic Finite-Step Characterizations of Discrete General Helices", arXiv:2609.00673,
   https://arxiv.org/abs/2609.00673. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_00673.SmoothExpansions

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Uniform Asymptotic Expansions of Chord Turning Angle, Binormal, and Normal

This module builds on `Papers.«arxiv-2609.00673».SmoothExpansions` to establish the uniform
symmetric chord-tangent expansions and the uniform asymptotic expansions of the discrete
half-turning-angle tangent `chordTurningTanHalf`, discrete binormal `chordBinormal`, and discrete
principal normal `chordNormal` along a unit-speed $C^6$ curve $\gamma : I \to \mathbb{R}^3$ on a
compact subinterval $J = [a, b] \subset \mathrm{int}(I)$ with $\kappa \ge \kappa_0 > 0$.

## Main declarations

- `Papers.«arxiv-2609.00673».chordUnitTangentCoeff4_contDiffOn`,
  `Papers.«arxiv-2609.00673».chordUnitTangentCoeff4_lipschitzOnWith`: $C^1$ regularity and
  Lipschitz bound for `chordUnitTangentCoeff4` on $J$.
- `Papers.«arxiv-2609.00673».chordTangentAvgCoeff2`,
  `Papers.«arxiv-2609.00673».chordTangentDiffCoeff3`: explicit $O(h^2)$ Frenet coefficients in
  the symmetric chord-tangent average and divided difference expansions.
- `Papers.«arxiv-2609.00673».chordUnitTangent_symm_diff_o5_expansion`,
  `Papers.«arxiv-2609.00673».chordUnitTangent_symm_diff_div_expansion`,
  `Papers.«arxiv-2609.00673».chordUnitTangent_symm_avg_expansion`,
  `Papers.«arxiv-2609.00673».chordUnitTangent_vertex_expansion`: uniform symmetric $O(h^5)$/$O(h^4)$
  difference and average expansions and vertex-centered $O(h^2)$ expansion of `chordUnitTangent`.
- `Papers.«arxiv-2609.00673».chordTurningTanHalf_expansion_refined`,
  `Papers.«arxiv-2609.00673».chordTurningTanHalf_expansion`: uniform $O(h^4)$ and $O(h^3)$
  expansions of `chordTurningTanHalf` with nondegeneracy guarantees.
- `Papers.«arxiv-2609.00673».chordBinormal_expansion`: uniform $O(h^4)$ expansion of
  `chordBinormal` about $s_i$ with explicit coefficient `chordBinormalCoeff2`.
- `Papers.«arxiv-2609.00673».chordNormal_expansion`: uniform $O(h^2)$ expansion of `chordNormal`
  about $s_i$.

## Source correspondence

- Smooth consistency expansions (`arXiv:2609.00673`, Section 5, Proposition
  `prop:smooth-consistency` and Corollary `cor:axis-smooth-convergence`): symmetric chord-tangent
  expansions, refined and leading half-turning-angle tangent expansions, discrete binormal
  expansion with $C_B$, and discrete normal expansion
  $N_i^h = N(s_i) - \frac{h}{2}\kappa(s_i) T(s_i) + O(h^2)$.

-/

@[expose] public section

open Set Filter WithLp
open InnerProductGeometry (curveTangent principalNormal curveBinormal frenetCurvature
  frenetTorsion cross3 IsRightHandedFrame3 isRightHandedFrame3_frenetFrame norm_cross3_sq
  frenetCurvature_pos_iff frenetCurvature_nonneg hasDerivAt_curveTangent
  hasDerivAt_principalNormal hasDerivAt_curveBinormal cross3_add_left cross3_add_right
  cross3_sub_left cross3_sub_right cross3_smul_left cross3_smul_right cross3_self
  cross3_anticomm)
open scoped Topology RealInnerProductSpace

namespace Papers.arxiv_2609_00673

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

section RegularityAndTaylorHelpers

/-- Definitional unfolding of `chordUnitTangentCoeff4` inside this module. -/
private lemma chordUnitTangentCoeff4_eq (γ : ℝ → ℝ³) (m : ℝ) :
    chordUnitTangentCoeff4 γ m =
      (1 / 1920 : ℝ) • iteratedDeriv 4 (curveTangent γ) m -
        ⟪curveTangent γ m, (1 / 24 : ℝ) • iteratedDeriv 2 (curveTangent γ) m⟫ •
          ((1 / 24 : ℝ) • iteratedDeriv 2 (curveTangent γ) m) +
        (3 / 2 * ⟪curveTangent γ m,
            (1 / 24 : ℝ) • iteratedDeriv 2 (curveTangent γ) m⟫ ^ 2 -
          ‖(1 / 24 : ℝ) • iteratedDeriv 2 (curveTangent γ) m‖ ^ 2 / 2 -
          ⟪curveTangent γ m, (1 / 1920 : ℝ) • iteratedDeriv 4 (curveTangent γ) m⟫) •
          curveTangent γ m := rfl

/-- If `f` is `C^m` at `y` and `k ≤ m`, then `iteratedDeriv k f` is `C^(m - k)` at `y`. -/
private lemma contDiffAt_iteratedDeriv_sub {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} {y : ℝ} {m k : ℕ} (hf : ContDiffAt ℝ (m : ℕ) f y) (hk : k ≤ m) :
    ContDiffAt ℝ (m - k : ℕ) (iteratedDeriv k f) y := by
  induction k generalizing m f with
  | zero => simpa [iteratedDeriv_zero] using hf
  | succ k ih =>
    have h1 : ContDiffAt ℝ (m - 1 : ℕ) (deriv f) y :=
      hf.derivWithin (m := (m - 1 : ℕ)) (by norm_cast; omega)
    rw [iteratedDeriv_succ', show m - (k + 1) = m - 1 - k by omega]
    exact ih h1 (by omega)

/-- Order-downgraded `ContDiffAt` for `iteratedDeriv k f`. -/
private lemma contDiffAt_iteratedDeriv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} {y : ℝ} (m k : ℕ) {N : WithTop ℕ∞}
    (hf : ContDiffAt ℝ (m : ℕ) f y) (hk : k ≤ m) (hN : N ≤ (m - k : ℕ)) :
    ContDiffAt ℝ N (iteratedDeriv k f) y :=
  (contDiffAt_iteratedDeriv_sub hf hk).of_le hN

/-- Pointwise `C^1` regularity of `chordUnitTangentCoeff4 γ` at `y ∈ interior I`. -/
private lemma contDiffAt_chordUnitTangentCoeff4 {γ : ℝ → ℝ³} {I : Set ℝ} {y : ℝ}
    (hγ : ContDiffOn ℝ 6 γ I) (hunit : ∀ t ∈ I, ‖deriv γ t‖ = 1) (hy : y ∈ interior I) :
    ContDiffAt ℝ 1 (chordUnitTangentCoeff4 γ) y := by
  have hT5 := contDiffAt_curveTangent_of_mem_interior hγ hunit hy
  have hT1 : ContDiffAt ℝ 1 (curveTangent γ) y := hT5.of_le (by norm_num)
  have hT2 : ContDiffAt ℝ 1 (fun t ↦ (1 / 24 : ℝ) • iteratedDeriv 2 (curveTangent γ) t) y :=
    (contDiffAt_const (c := (1 / 24 : ℝ))).smul (contDiffAt_iteratedDeriv 5 2 (N := 1) hT5
      (by omega) (by exact_mod_cast (by omega : 1 ≤ 5 - 2)))
  have hT4 : ContDiffAt ℝ 1 (fun t ↦ (1 / 1920 : ℝ) • iteratedDeriv 4 (curveTangent γ) t) y :=
    (contDiffAt_const (c := (1 / 1920 : ℝ))).smul (contDiffAt_iteratedDeriv 5 4 (N := 1) hT5
      (by omega) (by exact_mod_cast (by omega : 1 ≤ 5 - 4)))
  have hdot2 := hT1.inner ℝ hT2
  have hdot4 := hT1.inner ℝ hT4
  have hnorm2 : ContDiffAt ℝ 1
      (fun t ↦ ‖(1 / 24 : ℝ) • iteratedDeriv 2 (curveTangent γ) t‖ ^ 2) y :=
    ((contDiff_norm_sq ℝ).contDiffAt (x := _)).comp y hT2
  have hfull := (hT4.sub (hdot2.smul hT2)).add
    (((((contDiffAt_const (c := (3 / 2 : ℝ))).mul (hdot2.pow 2)).sub
      (hnorm2.div_const 2)).sub hdot4).smul hT1)
  exact hfull.congr_of_eventuallyEq (Eventually.of_forall fun t ↦ chordUnitTangentCoeff4_eq γ t)

/-- `chordUnitTangentCoeff4 γ` is `ContDiffOn ℝ 1` on `Icc a b ⊆ interior I`. -/
theorem chordUnitTangentCoeff4_contDiffOn {γ : ℝ → ℝ³} {I : Set ℝ} {a b : ℝ}
    (hγ : ContDiffOn ℝ 6 γ I) (hunit : ∀ t ∈ I, ‖deriv γ t‖ = 1)
    (hJ : Icc a b ⊆ interior I) :
    ContDiffOn ℝ 1 (chordUnitTangentCoeff4 γ) (Icc a b) :=
  fun _ hy ↦ (contDiffAt_chordUnitTangentCoeff4 hγ hunit (hJ hy)).contDiffWithinAt

/-- `chordUnitTangentCoeff4 γ` is uniformly Lipschitz on `Icc a b ⊆ interior I`. -/
theorem chordUnitTangentCoeff4_lipschitzOnWith {γ : ℝ → ℝ³} {I : Set ℝ} {a b : ℝ}
    (hγ : ContDiffOn ℝ 6 γ I) (hunit : ∀ t ∈ I, ‖deriv γ t‖ = 1)
    (hJ : Icc a b ⊆ interior I) :
    ∃ L : NNReal, LipschitzOnWith L (chordUnitTangentCoeff4 γ) (Icc a b) :=
  (chordUnitTangentCoeff4_contDiffOn hγ hunit hJ).exists_lipschitzOnWith (by norm_num)
    (convex_Icc a b) isCompact_Icc

/-- Generic symmetric Taylor combination bound at `m + d` and `m - d` for `|σ| ≤ 1`. -/
private lemma uniform_taylor_pm_comb {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} {a b m d C σ : ℝ} {n : ℕ} {S : E}
    (hf : ∀ y ∈ Icc a b, ContDiffAt ℝ (n + 1) f y)
    (hm1 : m - d ∈ Icc a b) (hm2 : m + d ∈ Icc a b) (hd : 0 ≤ d)
    (hC : ∀ y ∈ Icc a b, ‖iteratedDeriv (n + 1) f y‖ ≤ C) (hσ : |σ| ≤ 1)
    (hS : ∑ k ∈ Finset.range (n + 1),
        ((Nat.factorial k : ℝ)⁻¹ * (d ^ k + σ * (-d) ^ k)) • iteratedDeriv k f m = S) :
    ‖f (m + d) + σ • f (m - d) - S‖ ≤ 2 * C * d ^ (n + 1) / (Nat.factorial n : ℝ) := by
  have hm : m ∈ Icc a b := ⟨by linarith [hm1.1, hm2.1], by linarith [hm1.2, hm2.2]⟩
  have h1 := uniform_taylor_remainder_bound (n := n) hf hm hm2 hC
  have h2 := uniform_taylor_remainder_bound (n := n) hf hm hm1 hC
  rw [add_sub_cancel_left, abs_of_nonneg hd] at h1
  rw [show m - d - m = -d by ring, abs_neg, abs_of_nonneg hd] at h2
  have hcongr : (∑ k ∈ Finset.range (n + 1),
          ((Nat.factorial k : ℝ)⁻¹ * d ^ k) • iteratedDeriv k f m) +
        σ • (∑ k ∈ Finset.range (n + 1),
          ((Nat.factorial k : ℝ)⁻¹ * (-d) ^ k) • iteratedDeriv k f m) = S := by
    rw [← hS, Finset.smul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [smul_smul, ← add_smul]; congr 1; ring
  rw [show f (m + d) + σ • f (m - d) - S =
    (f (m + d) - ∑ k ∈ Finset.range (n + 1),
      ((Nat.factorial k : ℝ)⁻¹ * d ^ k) • iteratedDeriv k f m) +
    σ • (f (m - d) - ∑ k ∈ Finset.range (n + 1),
      ((Nat.factorial k : ℝ)⁻¹ * (-d) ^ k) • iteratedDeriv k f m) by
    rw [← hcongr, smul_sub]; module]
  have h2' : ‖σ • (f (m - d) - ∑ k ∈ Finset.range (n + 1),
      ((Nat.factorial k : ℝ)⁻¹ * (-d) ^ k) • iteratedDeriv k f m)‖ ≤
      C * d ^ (n + 1) / (Nat.factorial n : ℝ) := by
    rw [norm_smul, Real.norm_eq_abs]
    exact (mul_le_mul hσ h2 (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
  exact ((norm_add_le _ _).trans (add_le_add h1 h2')).trans_eq (by ring)

/-- Symmetric 5th-order Taylor difference bound. -/
private lemma symmetric_diff_taylor5 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} {a b m d C : ℝ} (hf : ∀ y ∈ Icc a b, ContDiffAt ℝ 5 f y)
    (hm1 : m - d ∈ Icc a b) (hm2 : m + d ∈ Icc a b) (hd : 0 ≤ d)
    (hC : ∀ y ∈ Icc a b, ‖iteratedDeriv 5 f y‖ ≤ C) :
    ‖f (m + d) - f (m - d) - ((2 * d) • deriv f m + (d ^ 3 / 3) • iteratedDeriv 3 f m)‖ ≤
      (C / 12) * d ^ 5 := by
  rw [show f (m + d) - f (m - d) = f (m + d) + (-1 : ℝ) • f (m - d) by simp [sub_eq_add_neg]]
  refine (uniform_taylor_pm_comb (n := 4) (σ := -1) hf hm1 hm2 hd hC (by norm_num) ?_).trans_eq
    (by norm_num [Nat.factorial]; ring)
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    iteratedDeriv_one, Nat.factorial]
  norm_num; module

/-- Symmetric 3rd-order Taylor difference bound. -/
private lemma symmetric_diff_taylor3 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} {a b m d C : ℝ} (hf : ∀ y ∈ Icc a b, ContDiffAt ℝ 3 f y)
    (hm1 : m - d ∈ Icc a b) (hm2 : m + d ∈ Icc a b) (hd : 0 ≤ d)
    (hC : ∀ y ∈ Icc a b, ‖iteratedDeriv 3 f y‖ ≤ C) :
    ‖f (m + d) - f (m - d) - (2 * d) • deriv f m‖ ≤ C * d ^ 3 := by
  rw [show f (m + d) - f (m - d) = f (m + d) + (-1 : ℝ) • f (m - d) by simp [sub_eq_add_neg]]
  refine (uniform_taylor_pm_comb (n := 2) (σ := -1) hf hm1 hm2 hd hC (by norm_num) ?_).trans_eq
    (by norm_num [Nat.factorial]; ring)
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    iteratedDeriv_one, Nat.factorial]
  norm_num; module

/-- Symmetric 4th-order Taylor sum bound. -/
private lemma symmetric_sum_taylor4 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} {a b m d C : ℝ} (hf : ∀ y ∈ Icc a b, ContDiffAt ℝ 4 f y)
    (hm1 : m - d ∈ Icc a b) (hm2 : m + d ∈ Icc a b) (hd : 0 ≤ d)
    (hC : ∀ y ∈ Icc a b, ‖iteratedDeriv 4 f y‖ ≤ C) :
    ‖f (m + d) + f (m - d) - ((2 : ℝ) • f m + d ^ 2 • iteratedDeriv 2 f m)‖ ≤
      (C / 3) * d ^ 4 := by
  rw [← one_smul ℝ (f (m - d))]
  refine (uniform_taylor_pm_comb (n := 3) (σ := 1) hf hm1 hm2 hd hC (by norm_num) ?_).trans_eq
    (by norm_num [Nat.factorial]; ring)
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    iteratedDeriv_zero, Nat.factorial]
  norm_num; module

/-- Symmetric 2nd-order Taylor sum bound. -/
private lemma symmetric_sum_taylor2 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} {a b m d C : ℝ} (hf : ∀ y ∈ Icc a b, ContDiffAt ℝ 2 f y)
    (hm1 : m - d ∈ Icc a b) (hm2 : m + d ∈ Icc a b) (hd : 0 ≤ d)
    (hC : ∀ y ∈ Icc a b, ‖iteratedDeriv 2 f y‖ ≤ C) :
    ‖f (m + d) + f (m - d) - (2 : ℝ) • f m‖ ≤ 2 * C * d ^ 2 := by
  rw [← one_smul ℝ (f (m - d))]
  refine (uniform_taylor_pm_comb (n := 1) (σ := 1) hf hm1 hm2 hd hC (by norm_num) ?_).trans_eq
    (by norm_num [Nat.factorial])
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    iteratedDeriv_zero, Nat.factorial]
  norm_num

end RegularityAndTaylorHelpers

section RawTangentA2AndFrenetCoeffs

/-- Raw $O(h^2)$ projection coefficient from `chordUnitTangent_expansion_o5`. -/
private noncomputable def rawChordTangentA2 (γ : ℝ → ℝ³) (m : ℝ) : ℝ³ :=
  (1 / 24 : ℝ) • (iteratedDeriv 2 (curveTangent γ) m -
    ⟪curveTangent γ m, iteratedDeriv 2 (curveTangent γ) m⟫ • curveTangent γ m)

/-- `rawChordTangentA2 γ` is `ContDiffAt ℝ 3` at every interior point `y ∈ interior I`. -/
private lemma contDiffAt_rawChordTangentA2 {γ : ℝ → ℝ³} {I : Set ℝ} {y : ℝ}
    (hγ : ContDiffOn ℝ 6 γ I) (hunit : ∀ t ∈ I, ‖deriv γ t‖ = 1) (hy : y ∈ interior I) :
    ContDiffAt ℝ 3 (rawChordTangentA2 γ) y := by
  have hT5 := contDiffAt_curveTangent_of_mem_interior hγ hunit hy
  have hT3 : ContDiffAt ℝ 3 (curveTangent γ) y := hT5.of_le (by norm_num)
  have hT2 := contDiffAt_iteratedDeriv 5 2 (N := 3) hT5 (by omega)
    (by exact_mod_cast (by omega : 3 ≤ 5 - 2))
  exact (contDiffAt_const (c := (1 / 24 : ℝ))).smul (hT2.sub ((hT3.inner ℝ hT2).smul hT3))

/-- Unit-speed `HasDerivAt` helper for `curveTangent γ`, `principalNormal γ`, `curveBinormal γ`. -/
private lemma hasDerivAt_frenet_unitSpeed {γ : ℝ → ℝ³} {I : Set ℝ} {s : ℝ}
    (hγ : ContDiffOn ℝ 6 γ I) (hunit : ∀ t ∈ I, ‖deriv γ t‖ = 1)
    (hs : s ∈ interior I) (hκ : frenetCurvature γ s ≠ 0) :
    HasDerivAt (curveTangent γ) (frenetCurvature γ s • principalNormal γ s) s ∧
      HasDerivAt (principalNormal γ)
        (-frenetCurvature γ s • curveTangent γ s + frenetTorsion γ s • curveBinormal γ s) s ∧
      HasDerivAt (curveBinormal γ) (-frenetTorsion γ s • principalNormal γ s) s := by
  have hγ3 : ContDiffAt ℝ 3 γ s := (contDiffAt_of_mem_interior hγ hs).of_le (by norm_num)
  have hreg : deriv γ s ≠ 0 := by
    intro h0; have h1 := hunit s (interior_subset hs); rw [h0, norm_zero] at h1; norm_num at h1
  have hacc := (frenetCurvature_pos_iff.mp
    (lt_of_le_of_ne (frenetCurvature_nonneg γ s) hκ.symm)).2
  have hu := hunit s (interior_subset hs)
  refine ⟨?_, ?_, ?_⟩
  · simpa [hu] using hasDerivAt_curveTangent (hγ3.of_le (by norm_num)) hreg
  · simpa [hu, neg_smul] using hasDerivAt_principalNormal hγ3 hreg hacc
  · simpa [hu, neg_smul] using hasDerivAt_curveBinormal hγ3 hreg hacc

/-- Pointwise Frenet frame helper `IsRightHandedFrame3 (T s) (N s) (B s)`. -/
private lemma frenetFrame_at {γ : ℝ → ℝ³} {I : Set ℝ} {s : ℝ}
    (hunit : ∀ t ∈ I, ‖deriv γ t‖ = 1) (hs : s ∈ interior I) (hκ : frenetCurvature γ s ≠ 0) :
    IsRightHandedFrame3 (curveTangent γ s) (principalNormal γ s) (curveBinormal γ s) := by
  refine isRightHandedFrame3_frenetFrame (γ := γ) (t := s) ?_ ?_
  · intro h0; have h1 := hunit s (interior_subset hs); rw [h0, norm_zero] at h1; norm_num at h1
  · exact (frenetCurvature_pos_iff.mp (lt_of_le_of_ne (frenetCurvature_nonneg γ s) hκ.symm)).2

/-- Frenet expression of `rawChordTangentA2 γ s` at any interior point with `κ(s) ≠ 0`. -/
private lemma rawChordTangentA2_eq_frenet {γ : ℝ → ℝ³} {I : Set ℝ} {s : ℝ}
    (hγ : ContDiffOn ℝ 6 γ I) (hunit : ∀ t ∈ I, ‖deriv γ t‖ = 1)
    (hs : s ∈ interior I) (hκ : frenetCurvature γ s ≠ 0) :
    rawChordTangentA2 γ s =
      (1 / 24 : ℝ) • (deriv (frenetCurvature γ) s • principalNormal γ s +
        (frenetCurvature γ s * frenetTorsion γ s) • curveBinormal γ s) := by
  have hf := frenetFrame_at hunit hs hκ
  have hT2 := iteratedDeriv_two_curveTangent_unitSpeed hγ hunit hs hκ
  rw [rawChordTangentA2, hT2, inner_add_right, inner_add_right, real_inner_smul_right,
    real_inner_smul_right, real_inner_smul_right, hf.inner_t_t, hf.inner_t_n, hf.inner_t_b,
    mul_one, mul_zero, mul_zero, add_zero, add_zero]
  congr 1; module

/-- Derivative of `rawChordTangentA2 γ` at an interior point `s` with `κ(s) ≠ 0`. -/
private lemma deriv_rawChordTangentA2 {γ : ℝ → ℝ³} {I : Set ℝ} {s : ℝ}
    (hγ : ContDiffOn ℝ 6 γ I) (hunit : ∀ t ∈ I, ‖deriv γ t‖ = 1)
    (hs : s ∈ interior I) (hκ : frenetCurvature γ s ≠ 0) :
    deriv (rawChordTangentA2 γ) s =
      (1 / 24 : ℝ) •
        (-(frenetCurvature γ s * deriv (frenetCurvature γ) s) • curveTangent γ s +
          (iteratedDeriv 2 (frenetCurvature γ) s -
            frenetCurvature γ s * frenetTorsion γ s ^ 2) • principalNormal γ s +
          (2 * deriv (frenetCurvature γ) s * frenetTorsion γ s +
            frenetCurvature γ s * deriv (frenetTorsion γ) s) • curveBinormal γ s) := by
  have hκ4 := contDiffAt_frenetCurvature hγ hunit hs hκ
  have hτ3 := contDiffAt_frenetTorsion hγ hunit hs hκ
  have hev : rawChordTangentA2 γ =ᶠ[nhds s] fun t ↦ (1 / 24 : ℝ) •
      (deriv (frenetCurvature γ) t • principalNormal γ t +
        (frenetCurvature γ t * frenetTorsion γ t) • curveBinormal γ t) := by
    filter_upwards [isOpen_interior.mem_nhds hs, hκ4.continuousAt.eventually_ne hκ] with t ht hκt
    exact rawChordTangentA2_eq_frenet hγ hunit ht hκt
  have hκ_d := (hκ4.differentiableAt (by norm_num)).hasDerivAt
  have hκ'_d :
      HasDerivAt (deriv (frenetCurvature γ)) (iteratedDeriv 2 (frenetCurvature γ) s) s := by
    rw [← show deriv (deriv (frenetCurvature γ)) s = iteratedDeriv 2 (frenetCurvature γ) s by
      rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one]]
    exact ((hκ4.derivWithin (m := 3) (by norm_num)).differentiableAt (by norm_num)).hasDerivAt
  have hτ_d := (hτ3.differentiableAt (by norm_num)).hasDerivAt
  obtain ⟨_, hN_d, hB_d⟩ := hasDerivAt_frenet_unitSpeed hγ hunit hs hκ
  have hsum := (((hκ'_d.smul hN_d).fun_add
    ((hκ_d.fun_mul hτ_d).smul hB_d)).const_smul (1 / 24 : ℝ)).congr_of_eventuallyEq hev
  rw [hsum.deriv]; simp only [smul_add, smul_smul, neg_smul]; module

/-- Explicit $O(h^2)$ vector coefficient in the symmetric chord-tangent average expansion
$(T_i^h + T_{i-1}^h)/2 = T(s_i) + h^2 A_2(s_i) + O(h^4)$. -/
noncomputable def chordTangentAvgCoeff2 (γ : ℝ → ℝ³) (s : ℝ) : ℝ³ :=
  -(frenetCurvature γ s ^ 2 / 8) • curveTangent γ s +
    (deriv (frenetCurvature γ) s / 6) • principalNormal γ s +
    (frenetCurvature γ s * frenetTorsion γ s / 6) • curveBinormal γ s

/-- Definitional unfolding of `chordTangentAvgCoeff2`. -/
lemma chordTangentAvgCoeff2_def (γ : ℝ → ℝ³) (s : ℝ) :
    chordTangentAvgCoeff2 γ s =
      -(frenetCurvature γ s ^ 2 / 8) • curveTangent γ s +
        (deriv (frenetCurvature γ) s / 6) • principalNormal γ s +
        (frenetCurvature γ s * frenetTorsion γ s / 6) • curveBinormal γ s := rfl

/-- Explicit $O(h^2)$ vector coefficient $B_3$ in the normalized chord-tangent difference
$(2h)^{-1}(T_i^h - T_{i-1}^h) = \frac{1}{2}\kappa(s_i) N(s_i) + h^2 B_3(s_i) + O(h^4)$. -/
noncomputable def chordTangentDiffCoeff3 (γ : ℝ → ℝ³) (s : ℝ) : ℝ³ :=
  -(frenetCurvature γ s * deriv (frenetCurvature γ) s / 12) • curveTangent γ s +
    ((2 * iteratedDeriv 2 (frenetCurvature γ) s - frenetCurvature γ s ^ 3 -
        2 * frenetCurvature γ s * frenetTorsion γ s ^ 2) / 48) • principalNormal γ s +
    ((2 * deriv (frenetCurvature γ) s * frenetTorsion γ s +
        frenetCurvature γ s * deriv (frenetTorsion γ) s) / 24) • curveBinormal γ s

/-- Definitional unfolding of `chordTangentDiffCoeff3`. -/
lemma chordTangentDiffCoeff3_def (γ : ℝ → ℝ³) (s : ℝ) :
    chordTangentDiffCoeff3 γ s =
      -(frenetCurvature γ s * deriv (frenetCurvature γ) s / 12) • curveTangent γ s +
        ((2 * iteratedDeriv 2 (frenetCurvature γ) s - frenetCurvature γ s ^ 3 -
            2 * frenetCurvature γ s * frenetTorsion γ s ^ 2) / 48) • principalNormal γ s +
        ((2 * deriv (frenetCurvature γ) s * frenetTorsion γ s +
            frenetCurvature γ s * deriv (frenetTorsion γ) s) / 24) • curveBinormal γ s := rfl

/-- Raw-to-Frenet identity for `chordTangentAvgCoeff2`. -/
private lemma chordTangentAvgCoeff2_eq_raw {γ : ℝ → ℝ³} {I : Set ℝ} {s : ℝ}
    (hγ : ContDiffOn ℝ 6 γ I) (hunit : ∀ t ∈ I, ‖deriv γ t‖ = 1)
    (hs : s ∈ interior I) (hκ : frenetCurvature γ s ≠ 0) :
    (1 / 8 : ℝ) • iteratedDeriv 2 (curveTangent γ) s + rawChordTangentA2 γ s =
      chordTangentAvgCoeff2 γ s := by
  rw [iteratedDeriv_two_curveTangent_unitSpeed hγ hunit hs hκ,
    rawChordTangentA2_eq_frenet hγ hunit hs hκ, chordTangentAvgCoeff2_def]
  simp only [smul_add, smul_smul, neg_smul]; module

/-- Raw-to-Frenet identity for `(2 : ℝ) • chordTangentDiffCoeff3`. -/
private lemma two_smul_chordTangentDiffCoeff3_eq_raw {γ : ℝ → ℝ³} {I : Set ℝ} {s : ℝ}
    (hγ : ContDiffOn ℝ 6 γ I) (hunit : ∀ t ∈ I, ‖deriv γ t‖ = 1)
    (hs : s ∈ interior I) (hκ : frenetCurvature γ s ≠ 0) :
    (1 / 24 : ℝ) • iteratedDeriv 3 (curveTangent γ) s + deriv (rawChordTangentA2 γ) s =
      (2 : ℝ) • chordTangentDiffCoeff3 γ s := by
  rw [iteratedDeriv_three_curveTangent_unitSpeed hγ hunit hs hκ,
    deriv_rawChordTangentA2 hγ hunit hs hκ, chordTangentDiffCoeff3_def]
  simp only [smul_add, smul_smul, neg_smul]; module

/-- Connecting `⟪N s, chordTangentDiffCoeff3 γ s⟫ + κ(s)^3 / 16` to `chordHalfTanCoeff3 γ s`. -/
private lemma inner_principalNormal_chordTangentDiffCoeff3 {γ : ℝ → ℝ³} {I : Set ℝ} {s : ℝ}
    (hunit : ∀ t ∈ I, ‖deriv γ t‖ = 1) (hs : s ∈ interior I) (hκ : frenetCurvature γ s ≠ 0) :
    ⟪principalNormal γ s, chordTangentDiffCoeff3 γ s⟫ + frenetCurvature γ s ^ 3 / 16 =
      chordHalfTanCoeff3 γ s := by
  have hf := frenetFrame_at hunit hs hκ
  rw [chordTangentDiffCoeff3_def, chordHalfTanCoeff3_def, inner_add_right, inner_add_right,
    real_inner_smul_right, real_inner_smul_right, real_inner_smul_right,
    hf.inner_n_t, hf.inner_n_n, hf.inner_n_b]
  ring

/-- Connecting the cross-product perturbation directly to `chordBinormalCoeff2 γ s`. -/
private lemma chordBinormal_vB_proj {γ : ℝ → ℝ³} {I : Set ℝ} {s : ℝ}
    (hunit : ∀ t ∈ I, ‖deriv γ t‖ = 1) (hs : s ∈ interior I) (hκ : frenetCurvature γ s ≠ 0) :
    ((2 / frenetCurvature γ s) • cross3 (curveTangent γ s) (chordTangentDiffCoeff3 γ s) +
        cross3 (chordTangentAvgCoeff2 γ s) (principalNormal γ s)) -
      ⟪curveBinormal γ s,
        (2 / frenetCurvature γ s) • cross3 (curveTangent γ s) (chordTangentDiffCoeff3 γ s) +
          cross3 (chordTangentAvgCoeff2 γ s) (principalNormal γ s)⟫ • curveBinormal γ s =
      chordBinormalCoeff2 γ s := by
  have hf := frenetFrame_at hunit hs hκ
  have hc1 : cross3 (curveTangent γ s) (chordTangentDiffCoeff3 γ s) =
      ((2 * iteratedDeriv 2 (frenetCurvature γ) s - frenetCurvature γ s ^ 3 -
          2 * frenetCurvature γ s * frenetTorsion γ s ^ 2) / 48) • curveBinormal γ s -
        ((2 * deriv (frenetCurvature γ) s * frenetTorsion γ s +
          frenetCurvature γ s * deriv (frenetTorsion γ) s) / 24) • principalNormal γ s := by
    rw [chordTangentDiffCoeff3_def, cross3_add_right, cross3_add_right, cross3_smul_right,
      cross3_smul_right, cross3_smul_right, cross3_self, smul_zero, zero_add,
      hf.cross3_t_n, hf.cross3_t_b, smul_neg]
    module
  have hc2 : cross3 (chordTangentAvgCoeff2 γ s) (principalNormal γ s) =
      -(frenetCurvature γ s ^ 2 / 8) • curveBinormal γ s -
        (frenetCurvature γ s * frenetTorsion γ s / 6) • curveTangent γ s := by
    rw [chordTangentAvgCoeff2_def, cross3_add_left, cross3_add_left, cross3_smul_left,
      cross3_smul_left, cross3_smul_left, cross3_self, smul_zero, add_zero,
      hf.cross3_t_n, hf.cross3_b_n, smul_neg, neg_smul]
    module
  rw [hc1, hc2, smul_sub, smul_smul, smul_smul,
    show (2 / frenetCurvature γ s) *
        ((2 * deriv (frenetCurvature γ) s * frenetTorsion γ s +
          frenetCurvature γ s * deriv (frenetTorsion γ) s) / 24) =
      (2 * deriv (frenetCurvature γ) s * frenetTorsion γ s +
        frenetCurvature γ s * deriv (frenetTorsion γ) s) / (12 * frenetCurvature γ s) by
      field_simp [hκ]; ring]
  simp only [inner_add_right, inner_sub_right, inner_neg_right, real_inner_smul_right,
    hf.inner_b_t, hf.inner_b_n, hf.inner_b_b, mul_zero, mul_one, sub_zero,
    chordBinormalCoeff2_def, add_smul, neg_smul]
  module

end RawTangentA2AndFrenetCoeffs

section SymmetricChordExpansions

/-- Continuity of `chordTangentAvgCoeff2 γ` at `y ∈ interior I` with `κ(y) ≠ 0`. -/
private lemma continuousAt_chordTangentAvgCoeff2 {γ : ℝ → ℝ³} {I : Set ℝ} {y : ℝ}
    (hγ : ContDiffOn ℝ 6 γ I) (hunit : ∀ t ∈ I, ‖deriv γ t‖ = 1)
    (hy : y ∈ interior I) (hκ : frenetCurvature γ y ≠ 0) :
    ContinuousAt (chordTangentAvgCoeff2 γ) y := by
  have hT := (contDiffAt_curveTangent_of_mem_interior hγ hunit hy).continuousAt
  have hN := (contDiffAt_principalNormal hγ hunit hy hκ).continuousAt
  have hB := (contDiffAt_curveBinormal hγ hunit hy hκ).continuousAt
  have hκ4 := contDiffAt_frenetCurvature hγ hunit hy hκ
  have hτ0 := (contDiffAt_frenetTorsion hγ hunit hy hκ).continuousAt
  have hκ0 := hκ4.continuousAt
  have hκ' := (hκ4.derivWithin (m := 3) (by norm_num)).continuousAt
  rw [show chordTangentAvgCoeff2 γ = fun t ↦ _ from funext fun t ↦ chordTangentAvgCoeff2_def γ t]
  exact ((((hκ0.pow 2).div_const 8).neg.smul hT).add ((hκ'.div_const 6).smul hN)).add
    (((hκ0.mul hτ0).div_const 6).smul hB)

/-- Continuity of `chordTangentDiffCoeff3 γ` at `y ∈ interior I` with `κ(y) ≠ 0`. -/
private lemma continuousAt_chordTangentDiffCoeff3 {γ : ℝ → ℝ³} {I : Set ℝ} {y : ℝ}
    (hγ : ContDiffOn ℝ 6 γ I) (hunit : ∀ t ∈ I, ‖deriv γ t‖ = 1)
    (hy : y ∈ interior I) (hκ : frenetCurvature γ y ≠ 0) :
    ContinuousAt (chordTangentDiffCoeff3 γ) y := by
  have hT := (contDiffAt_curveTangent_of_mem_interior hγ hunit hy).continuousAt
  have hN := (contDiffAt_principalNormal hγ hunit hy hκ).continuousAt
  have hB := (contDiffAt_curveBinormal hγ hunit hy hκ).continuousAt
  have hκ4 := contDiffAt_frenetCurvature hγ hunit hy hκ
  have hτ3 := contDiffAt_frenetTorsion hγ hunit hy hκ
  have hκ0 := hκ4.continuousAt
  have hκ' := (hκ4.derivWithin (m := 3) (by norm_num)).continuousAt
  have hκ'' := (contDiffAt_iteratedDeriv_sub (m := 4) (k := 2) hκ4 (by omega)).continuousAt
  have hτ0 := hτ3.continuousAt
  have hτ' := (hτ3.derivWithin (m := 2) (by norm_num)).continuousAt
  rw [show chordTangentDiffCoeff3 γ = fun t ↦ _ from funext fun t ↦ chordTangentDiffCoeff3_def γ t]
  have hc : ContinuousAt (fun _ : ℝ ↦ (2 : ℝ)) y := continuousAt_const
  exact (((((hκ0.mul hκ').div_const 12).neg).smul hT).add
    ((((((hc.mul hκ'').sub (hκ0.pow 3)).sub ((hc.mul hκ0).mul (hτ0.pow 2))).div_const 48)).smul
      hN)).add (((((hc.mul hκ').mul hτ0).add (hκ0.mul hτ')).div_const 24).smul hB)

/-- Shared pair of $O(h^5)$ midpoint expansions for `chordUnitTangent` at `s` and `s - h`. -/
private lemma chordUnitTangent_pm_o5 {γ : ℝ → ℝ³} {I : Set ℝ} {a b : ℝ}
    (hγ : ContDiffOn ℝ 6 γ I) (hunit : ∀ t ∈ I, ‖deriv γ t‖ = 1)
    (hJ : Icc a b ⊆ interior I) (hab : a ≤ b) :
    ∃ h₀ C₅ : ℝ, 0 < h₀ ∧ 0 ≤ C₅ ∧
      ∀ ⦃s h : ℝ⦄, 0 < h → h < h₀ → s - h ∈ Icc a b → s ∈ Icc a b → s + h ∈ Icc a b →
        ‖chordUnitTangent γ s h - (curveTangent γ (s + h / 2) +
            h ^ 2 • rawChordTangentA2 γ (s + h / 2) +
            h ^ 4 • chordUnitTangentCoeff4 γ (s + h / 2))‖ ≤ C₅ * h ^ 5 ∧
        ‖chordUnitTangent γ (s - h) h - (curveTangent γ (s - h / 2) +
            h ^ 2 • rawChordTangentA2 γ (s - h / 2) +
            h ^ 4 • chordUnitTangentCoeff4 γ (s - h / 2))‖ ≤ C₅ * h ^ 5 := by
  obtain ⟨h₀, C₅, hh0, hC5, h5⟩ := chordUnitTangent_expansion_o5 hγ hunit hJ hab
  refine ⟨h₀, C₅, hh0, hC5, fun s h hh_pos hh_lt hsm hs hsp ↦ ⟨h5 hh_pos hh_lt hs hsp, ?_⟩⟩
  have hs' := h5 hh_pos hh_lt hsm (by simpa only [sub_add_cancel] using hs)
  rwa [show (s - h) + h / 2 = s - h / 2 by ring] at hs'

/-- Norm bound `‖h ^ k • v‖ ≤ M * h ^ k` from `0 ≤ h` and `‖v‖ ≤ M`. -/
private lemma norm_pow_smul_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {h M : ℝ} {k : ℕ} {v : E} (hh : 0 ≤ h) (hv : ‖v‖ ≤ M) : ‖h ^ k • v‖ ≤ M * h ^ k := by
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hh k)]
  exact (mul_le_mul_of_nonneg_left hv (pow_nonneg hh k)).trans_eq (mul_comm _ _)

/-- Triangle bound for a four-term sum in a normed group. -/
private lemma norm_sum4_le {E : Type*} [NormedAddCommGroup E] {x₁ x₂ x₃ x₄ : E} {b₁ b₂ b₃ b₄ : ℝ}
    (h₁ : ‖x₁‖ ≤ b₁) (h₂ : ‖x₂‖ ≤ b₂) (h₃ : ‖x₃‖ ≤ b₃) (h₄ : ‖x₄‖ ≤ b₄) :
    ‖x₁ + x₂ + x₃ + x₄‖ ≤ b₁ + b₂ + b₃ + b₄ :=
  (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
    (add_le_add ((norm_add_le _ _).trans (add_le_add h₁ h₂)) h₃)) h₄)

/-- Uniform $O(h^5)$ symmetric difference expansion for
`chordUnitTangent γ s h - chordUnitTangent γ (s - h) h` about `s`. -/
theorem chordUnitTangent_symm_diff_o5_expansion {γ : ℝ → ℝ³} {I : Set ℝ} {a b κ₀ : ℝ}
    (hγ : ContDiffOn ℝ 6 γ I) (hunit : ∀ t ∈ I, ‖deriv γ t‖ = 1)
    (hJ : Icc a b ⊆ interior I) (hab : a ≤ b) (hκ₀ : 0 < κ₀)
    (hκ : ∀ s ∈ Icc a b, κ₀ ≤ frenetCurvature γ s) :
    ∃ h₀ C : ℝ, 0 < h₀ ∧ 0 ≤ C ∧
      ∀ ⦃s h : ℝ⦄, 0 < h → h < h₀ → s - h ∈ Icc a b → s ∈ Icc a b → s + h ∈ Icc a b →
        ‖chordUnitTangent γ s h - chordUnitTangent γ (s - h) h -
            (h • (frenetCurvature γ s • principalNormal γ s) +
              h ^ 3 • ((2 : ℝ) • chordTangentDiffCoeff3 γ s))‖ ≤ C * h ^ 5 := by
  obtain ⟨h₀, C₅, hh0, hC5, h5pm⟩ := chordUnitTangent_pm_o5 hγ hunit hJ hab
  obtain ⟨L₄, hL4⟩ := chordUnitTangentCoeff4_lipschitzOnWith hγ hunit hJ
  have hT5_mem : ∀ y ∈ Icc a b, ContDiffAt ℝ 5 (curveTangent γ) y :=
    fun y hy ↦ contDiffAt_curveTangent_of_mem_interior hγ hunit (hJ hy)
  have hA3_mem : ∀ y ∈ Icc a b, ContDiffAt ℝ 3 (rawChordTangentA2 γ) y :=
    fun y hy ↦ contDiffAt_rawChordTangentA2 hγ hunit (hJ hy)
  obtain ⟨M_T5, hMT5_nn, hMT5⟩ := uniform_iteratedDeriv_bound hab hT5_mem (k := 5) le_rfl
  obtain ⟨M_A3, hMA3_nn, hMA3⟩ := uniform_iteratedDeriv_bound hab hA3_mem (k := 3) le_rfl
  refine ⟨h₀, 2 * C₅ + M_T5 / 384 + M_A3 / 8 + (L₄ : ℝ), hh0, by positivity, ?_⟩
  intro s h hh_pos hh_lt hsm hs hsp
  obtain ⟨h_diff1, h_diff2⟩ := h5pm hh_pos hh_lt hsm hs hsp
  have hm1 : s - h / 2 ∈ Icc a b := ⟨by linarith [hsm.1, hs.1], by linarith [hs.2, hsp.2]⟩
  have hm2 : s + h / 2 ∈ Icc a b := ⟨by linarith [hs.1, hsp.1], by linarith [hs.2, hsp.2]⟩
  have htT := symmetric_diff_taylor5 hT5_mem hm1 hm2 (by linarith) hMT5
  have htA := symmetric_diff_taylor3 hA3_mem hm1 hm2 (by linarith) hMA3
  rw [show (2 * (h / 2) : ℝ) = h by ring] at htT htA
  have hT_sc : ‖curveTangent γ (s + h / 2) - curveTangent γ (s - h / 2) -
      (h • deriv (curveTangent γ) s +
        ((h / 2) ^ 3 / 3) • iteratedDeriv 3 (curveTangent γ) s)‖ ≤ (M_T5 / 384) * h ^ 5 :=
    htT.trans_eq (by ring)
  have hlip : ‖chordUnitTangentCoeff4 γ (s + h / 2) - chordUnitTangentCoeff4 γ (s - h / 2)‖ ≤
      (L₄ : ℝ) * h := by
    have hdist := hL4.dist_le_mul (s + h / 2) hm2 (s - h / 2) hm1
    rwa [dist_eq_norm, Real.dist_eq, show (s + h / 2) - (s - h / 2) = h by ring,
      abs_of_pos hh_pos] at hdist
  set R₁ := chordUnitTangent γ s h - (curveTangent γ (s + h / 2) +
    h ^ 2 • rawChordTangentA2 γ (s + h / 2) + h ^ 4 • chordUnitTangentCoeff4 γ (s + h / 2))
  set R₂ := chordUnitTangent γ (s - h) h - (curveTangent γ (s - h / 2) +
    h ^ 2 • rawChordTangentA2 γ (s - h / 2) + h ^ 4 • chordUnitTangentCoeff4 γ (s - h / 2))
  have h12 : ‖R₁ - R₂‖ ≤ 2 * C₅ * h ^ 5 :=
    (norm_sub_le _ _).trans ((add_le_add h_diff1 h_diff2).trans_eq (by ring))
  have hA_sc : ‖h ^ 2 • (rawChordTangentA2 γ (s + h / 2) - rawChordTangentA2 γ (s - h / 2) -
      h • deriv (rawChordTangentA2 γ) s)‖ ≤ (M_A3 / 8) * h ^ 5 :=
    (norm_pow_smul_le hh_pos.le htA).trans_eq (by ring)
  have hC4_sc : ‖h ^ 4 • (chordUnitTangentCoeff4 γ (s + h / 2) -
      chordUnitTangentCoeff4 γ (s - h / 2))‖ ≤ (L₄ : ℝ) * h ^ 5 :=
    (norm_pow_smul_le hh_pos.le hlip).trans_eq (by ring)
  have hκne : frenetCurvature γ s ≠ 0 := (hκ₀.trans_le (hκ s hs)).ne'
  rw [show chordUnitTangent γ s h - chordUnitTangent γ (s - h) h -
      (h • (frenetCurvature γ s • principalNormal γ s) +
        h ^ 3 • ((2 : ℝ) • chordTangentDiffCoeff3 γ s)) =
    (R₁ - R₂) +
    (curveTangent γ (s + h / 2) - curveTangent γ (s - h / 2) -
      (h • deriv (curveTangent γ) s + ((h / 2) ^ 3 / 3) • iteratedDeriv 3 (curveTangent γ) s)) +
    h ^ 2 • (rawChordTangentA2 γ (s + h / 2) - rawChordTangentA2 γ (s - h / 2) -
      h • deriv (rawChordTangentA2 γ) s) +
    h ^ 4 • (chordUnitTangentCoeff4 γ (s + h / 2) - chordUnitTangentCoeff4 γ (s - h / 2)) by
    dsimp only [R₁, R₂]
    rw [← deriv_curveTangent_unitSpeed hγ hunit (hJ hs),
      ← two_smul_chordTangentDiffCoeff3_eq_raw hγ hunit (hJ hs) hκne]
    simp only [smul_add, smul_sub, smul_smul]
    rw [show h ^ 3 * (1 / 24 : ℝ) = (h / 2) ^ 3 / 3 by ring]; module]
  exact (norm_sum4_le h12 hT_sc hA_sc hC4_sc).trans_eq (by ring)

/-- Uniform $O(h^4)$ expansion of the divided symmetric chord-tangent difference:
`(2 * h)⁻¹ • (chordUnitTangent γ s h - chordUnitTangent γ (s - h) h) =
  (1 / 2 * κ s) • N s + h ^ 2 • chordTangentDiffCoeff3 γ s + O(h^4)`. -/
theorem chordUnitTangent_symm_diff_div_expansion {γ : ℝ → ℝ³} {I : Set ℝ} {a b κ₀ : ℝ}
    (hγ : ContDiffOn ℝ 6 γ I) (hunit : ∀ t ∈ I, ‖deriv γ t‖ = 1)
    (hJ : Icc a b ⊆ interior I) (hab : a ≤ b) (hκ₀ : 0 < κ₀)
    (hκ : ∀ s ∈ Icc a b, κ₀ ≤ frenetCurvature γ s) :
    ∃ h₀ C : ℝ, 0 < h₀ ∧ 0 ≤ C ∧
      ∀ ⦃s h : ℝ⦄, 0 < h → h < h₀ → s - h ∈ Icc a b → s ∈ Icc a b → s + h ∈ Icc a b →
        ‖(2 * h)⁻¹ • (chordUnitTangent γ s h - chordUnitTangent γ (s - h) h) -
            ((1 / 2 * frenetCurvature γ s) • principalNormal γ s +
              h ^ 2 • chordTangentDiffCoeff3 γ s)‖ ≤ C * h ^ 4 := by
  obtain ⟨h₀, C, hh0, hC, hdiff⟩ :=
    chordUnitTangent_symm_diff_o5_expansion hγ hunit hJ hab hκ₀ hκ
  refine ⟨h₀, C / 2, hh0, by positivity, fun s h hh_pos hh_lt hsm hs hsp ↦ ?_⟩
  have hvec : (2 * h)⁻¹ • (chordUnitTangent γ s h - chordUnitTangent γ (s - h) h -
        (h • (frenetCurvature γ s • principalNormal γ s) +
          h ^ 3 • ((2 : ℝ) • chordTangentDiffCoeff3 γ s))) =
      (2 * h)⁻¹ • (chordUnitTangent γ s h - chordUnitTangent γ (s - h) h) -
        ((1 / 2 * frenetCurvature γ s) • principalNormal γ s +
          h ^ 2 • chordTangentDiffCoeff3 γ s) := by
    rw [smul_sub, smul_add, smul_smul, smul_smul, smul_smul, smul_smul,
      show (2 * h)⁻¹ * h * frenetCurvature γ s = 1 / 2 * frenetCurvature γ s by
        field_simp [hh_pos.ne'],
      show (2 * h)⁻¹ * h ^ 3 * 2 = h ^ 2 by field_simp [hh_pos.ne']]
  have hsm := mul_le_mul_of_nonneg_left (hdiff hh_pos hh_lt hsm hs hsp) (norm_nonneg (2 * h)⁻¹)
  rw [← norm_smul, hvec, Real.norm_eq_abs, abs_inv, abs_of_pos (by positivity)] at hsm
  refine hsm.trans_eq ?_; field_simp [hh_pos.ne']

/-- Uniform $O(h^4)$ symmetric chord-tangent average expansion:
`(2 : ℝ)⁻¹ • (chordUnitTangent γ s h + chordUnitTangent γ (s - h) h) =
  T s + h ^ 2 • chordTangentAvgCoeff2 γ s + O(h^4)`. -/
theorem chordUnitTangent_symm_avg_expansion {γ : ℝ → ℝ³} {I : Set ℝ} {a b κ₀ : ℝ}
    (hγ : ContDiffOn ℝ 6 γ I) (hunit : ∀ t ∈ I, ‖deriv γ t‖ = 1)
    (hJ : Icc a b ⊆ interior I) (hab : a ≤ b) (hκ₀ : 0 < κ₀)
    (hκ : ∀ s ∈ Icc a b, κ₀ ≤ frenetCurvature γ s) :
    ∃ h₀ C : ℝ, 0 < h₀ ∧ 0 ≤ C ∧
      ∀ ⦃s h : ℝ⦄, 0 < h → h < h₀ → s - h ∈ Icc a b → s ∈ Icc a b → s + h ∈ Icc a b →
        ‖(2 : ℝ)⁻¹ • (chordUnitTangent γ s h + chordUnitTangent γ (s - h) h) -
            (curveTangent γ s + h ^ 2 • chordTangentAvgCoeff2 γ s)‖ ≤ C * h ^ 4 := by
  obtain ⟨h₀, C₅, hh0, hC5, h5pm⟩ := chordUnitTangent_pm_o5 hγ hunit hJ hab
  have hT4_mem : ∀ y ∈ Icc a b, ContDiffAt ℝ 4 (curveTangent γ) y :=
    fun y hy ↦ (contDiffAt_curveTangent_of_mem_interior hγ hunit (hJ hy)).of_le (by norm_num)
  have hA2_mem : ∀ y ∈ Icc a b, ContDiffAt ℝ 2 (rawChordTangentA2 γ) y :=
    fun y hy ↦ (contDiffAt_rawChordTangentA2 hγ hunit (hJ hy)).of_le (by norm_num)
  obtain ⟨M_T4, hMT4_nn, hMT4⟩ := uniform_iteratedDeriv_bound hab hT4_mem (k := 4) le_rfl
  obtain ⟨M_A2, hMA2_nn, hMA2⟩ := uniform_iteratedDeriv_bound hab hA2_mem (k := 2) le_rfl
  obtain ⟨M_C4, hMC4_nn, hMC4⟩ := uniform_norm_bound_on_Icc hab
    (fun y hy ↦ (contDiffAt_chordUnitTangentCoeff4 hγ hunit (hJ hy)).continuousAt)
  refine ⟨min h₀ 1, C₅ + M_T4 / 96 + M_A2 / 4 + M_C4, lt_min hh0 zero_lt_one, by positivity, ?_⟩
  intro s h hh_pos hh_lt hsm hs hsp
  obtain ⟨h_sum1, h_sum2⟩ := h5pm hh_pos (hh_lt.trans_le (min_le_left _ _)) hsm hs hsp
  have hm1 : s - h / 2 ∈ Icc a b := ⟨by linarith [hsm.1, hs.1], by linarith [hs.2, hsp.2]⟩
  have hm2 : s + h / 2 ∈ Icc a b := ⟨by linarith [hs.1, hsp.1], by linarith [hs.2, hsp.2]⟩
  have htT := symmetric_sum_taylor4 hT4_mem hm1 hm2 (by linarith) hMT4
  have htA := symmetric_sum_taylor2 hA2_mem hm1 hm2 (by linarith) hMA2
  have hκne : frenetCurvature γ s ≠ 0 := (hκ₀.trans_le (hκ s hs)).ne'
  have hh5_le : h ^ 5 ≤ h ^ 4 :=
    pow_le_pow_of_le_one hh_pos.le (hh_lt.le.trans (min_le_right _ _)) (by omega)
  set R₁ := chordUnitTangent γ s h - (curveTangent γ (s + h / 2) +
    h ^ 2 • rawChordTangentA2 γ (s + h / 2) + h ^ 4 • chordUnitTangentCoeff4 γ (s + h / 2))
  set R₂ := chordUnitTangent γ (s - h) h - (curveTangent γ (s - h / 2) +
    h ^ 2 • rawChordTangentA2 γ (s - h / 2) + h ^ 4 • chordUnitTangentCoeff4 γ (s - h / 2))
  have h12 : ‖R₁ + R₂‖ ≤ 2 * C₅ * h ^ 4 :=
    (norm_add_le _ _).trans ((add_le_add h_sum1 h_sum2).trans
      ((add_le_add (mul_le_mul_of_nonneg_left hh5_le hC5)
        (mul_le_mul_of_nonneg_left hh5_le hC5)).trans_eq (by ring)))
  have hT_sc : ‖curveTangent γ (s + h / 2) + curveTangent γ (s - h / 2) -
      ((2 : ℝ) • curveTangent γ s + (h / 2) ^ 2 • iteratedDeriv 2 (curveTangent γ) s)‖ ≤
      (M_T4 / 48) * h ^ 4 := htT.trans_eq (by ring)
  have hA_sc : ‖h ^ 2 • (rawChordTangentA2 γ (s + h / 2) + rawChordTangentA2 γ (s - h / 2) -
      (2 : ℝ) • rawChordTangentA2 γ s)‖ ≤ (M_A2 / 2) * h ^ 4 :=
    (norm_pow_smul_le hh_pos.le htA).trans_eq (by ring)
  have hC4_bd : ‖h ^ 4 • (chordUnitTangentCoeff4 γ (s + h / 2) +
      chordUnitTangentCoeff4 γ (s - h / 2))‖ ≤ 2 * M_C4 * h ^ 4 :=
    (norm_pow_smul_le hh_pos.le ((norm_add_le _ _).trans
      (add_le_add (hMC4 _ hm2) (hMC4 _ hm1)))).trans_eq (by ring)
  have hsum_bd : ‖chordUnitTangent γ s h + chordUnitTangent γ (s - h) h -
        ((2 : ℝ) • curveTangent γ s + (2 * h ^ 2) • chordTangentAvgCoeff2 γ s)‖ ≤
      (2 * C₅ + M_T4 / 48 + M_A2 / 2 + 2 * M_C4) * h ^ 4 := by
    rw [show chordUnitTangent γ s h + chordUnitTangent γ (s - h) h -
        ((2 : ℝ) • curveTangent γ s + (2 * h ^ 2) • chordTangentAvgCoeff2 γ s) =
      (R₁ + R₂) +
      (curveTangent γ (s + h / 2) + curveTangent γ (s - h / 2) -
        ((2 : ℝ) • curveTangent γ s + (h / 2) ^ 2 • iteratedDeriv 2 (curveTangent γ) s)) +
      h ^ 2 • (rawChordTangentA2 γ (s + h / 2) + rawChordTangentA2 γ (s - h / 2) -
        (2 : ℝ) • rawChordTangentA2 γ s) +
      h ^ 4 • (chordUnitTangentCoeff4 γ (s + h / 2) + chordUnitTangentCoeff4 γ (s - h / 2)) by
      dsimp only [R₁, R₂]
      rw [← chordTangentAvgCoeff2_eq_raw hγ hunit (hJ hs) hκne]
      simp only [smul_add, smul_smul]; rw [show 2 * h ^ 2 * (1 / 8 : ℝ) = (h / 2) ^ 2 by ring]
      module]
    exact (norm_sum4_le h12 hT_sc hA_sc hC4_bd).trans_eq (by ring)
  have hsm := mul_le_mul_of_nonneg_left hsum_bd (norm_nonneg (2 : ℝ)⁻¹)
  rw [← norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at hsm
  have hvec : (2 : ℝ)⁻¹ • (chordUnitTangent γ s h + chordUnitTangent γ (s - h) h -
        ((2 : ℝ) • curveTangent γ s + (2 * h ^ 2) • chordTangentAvgCoeff2 γ s)) =
      (2 : ℝ)⁻¹ • (chordUnitTangent γ s h + chordUnitTangent γ (s - h) h) -
        (curveTangent γ s + h ^ 2 • chordTangentAvgCoeff2 γ s) := by
    rw [smul_sub, smul_add, smul_add, smul_smul, smul_smul]; norm_num; module
  rw [hvec] at hsm
  exact hsm.trans_eq (by ring)

/-- Uniform vertex-centered $O(h^2)$ expansion of `chordUnitTangent γ s h`:
`chordUnitTangent γ s h = T s + (h / 2 * κ s) • N s + O(h^2)`. -/
theorem chordUnitTangent_vertex_expansion {γ : ℝ → ℝ³} {I : Set ℝ} {a b κ₀ : ℝ}
    (hγ : ContDiffOn ℝ 6 γ I) (hunit : ∀ t ∈ I, ‖deriv γ t‖ = 1)
    (hJ : Icc a b ⊆ interior I) (hab : a ≤ b) (hκ₀ : 0 < κ₀)
    (hκ : ∀ s ∈ Icc a b, κ₀ ≤ frenetCurvature γ s) :
    ∃ h₀ C : ℝ, 0 < h₀ ∧ 0 ≤ C ∧
      ∀ ⦃s h : ℝ⦄, 0 < h → h < h₀ → s ∈ Icc a b → s + h ∈ Icc a b →
        ‖chordUnitTangent γ s h -
            (curveTangent γ s + (h / 2 * frenetCurvature γ s) • principalNormal γ s)‖ ≤
          C * h ^ 2 := by
  obtain ⟨h₀, C₁, hh0, hC1, h4⟩ := chordUnitTangent_expansion hγ hunit hJ hab hκ₀ hκ
  have hT2_mem : ∀ y ∈ Icc a b, ContDiffAt ℝ 2 (curveTangent γ) y :=
    fun y hy ↦ (contDiffAt_curveTangent_of_mem_interior hγ hunit (hJ hy)).of_le (by norm_num)
  obtain ⟨M_T2, hMT2_nn, hMT2⟩ := uniform_iteratedDeriv_bound hab hT2_mem (k := 2) le_rfl
  obtain ⟨M_A, hMA_nn, hMA⟩ := uniform_norm_bound_on_Icc hab
    (fun y hy ↦ (contDiffAt_rawChordTangentA2 hγ hunit (hJ hy)).continuousAt)
  refine ⟨min h₀ 1, C₁ + M_A + M_T2 / 4, lt_min hh0 zero_lt_one, by positivity, ?_⟩
  intro s h hh_pos hh_lt hs hsh
  have hm_mem : s + h / 2 ∈ Icc a b := ⟨by linarith [hs.1], by linarith [hsh.2]⟩
  have h4s := h4 hh_pos (hh_lt.trans_le (min_le_left _ _)) hs hsh
  have hκne : frenetCurvature γ (s + h / 2) ≠ 0 := (hκ₀.trans_le (hκ (s + h / 2) hm_mem)).ne'
  set A₂m := (1 / 24 : ℝ) • (deriv (frenetCurvature γ) (s + h / 2) •
      principalNormal γ (s + h / 2) +
    (frenetCurvature γ (s + h / 2) * frenetTorsion γ (s + h / 2)) •
      curveBinormal γ (s + h / 2))
  have hA_bd : ‖h ^ 2 • A₂m‖ ≤ M_A * h ^ 2 := by
    rw [show A₂m = rawChordTangentA2 γ (s + h / 2) from
      (rawChordTangentA2_eq_frenet hγ hunit (hJ hm_mem) hκne).symm]
    exact norm_pow_smul_le hh_pos.le (hMA (s + h / 2) hm_mem)
  have htay := uniform_taylor_remainder_bound (n := 1) hT2_mem hs hm_mem hMT2
  have hsum : ∑ k ∈ Finset.range 2,
        ((Nat.factorial k : ℝ)⁻¹ * (s + h / 2 - s) ^ k) • iteratedDeriv k (curveTangent γ) s =
      curveTangent γ s + (h / 2 * frenetCurvature γ s) • principalNormal γ s := by
    rw [Finset.sum_range_succ, Finset.sum_range_one]
    simp only [Nat.factorial, iteratedDeriv_zero, iteratedDeriv_one, add_sub_cancel_left,
      pow_zero, pow_one, Nat.cast_one, inv_one, mul_one,
      deriv_curveTangent_unitSpeed hγ hunit (hJ hs), smul_smul, one_smul]
    congr 2; ring
  rw [hsum, add_sub_cancel_left, abs_of_pos (by linarith)] at htay
  have htay' : ‖curveTangent γ (s + h / 2) -
      (curveTangent γ s + (h / 2 * frenetCurvature γ s) • principalNormal γ s)‖ ≤
      (M_T2 / 4) * h ^ 2 := htay.trans_eq (by norm_num [Nat.factorial]; ring)
  have hh4_le : h ^ 4 ≤ h ^ 2 :=
    pow_le_pow_of_le_one hh_pos.le (hh_lt.le.trans (min_le_right _ _)) (by omega)
  rw [show chordUnitTangent γ s h -
      (curveTangent γ s + (h / 2 * frenetCurvature γ s) • principalNormal γ s) =
    (chordUnitTangent γ s h - (curveTangent γ (s + h / 2) + h ^ 2 • A₂m)) + h ^ 2 • A₂m +
      (curveTangent γ (s + h / 2) -
        (curveTangent γ s + (h / 2 * frenetCurvature γ s) • principalNormal γ s)) by module]
  have h1 := (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add h4s hA_bd))
    htay')
  exact (h1.trans (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hh4_le hC1) le_rfl)
    le_rfl)).trans_eq (by ring)

end SymmetricChordExpansions

section FrameAndTurningAngleExpansions

/-- Any `chordUnitTangent` has norm at most `1`. -/
private lemma norm_chordUnitTangent_le_one (γ : ℝ → ℝ³) (s h : ℝ) :
    ‖chordUnitTangent γ s h‖ ≤ 1 := by
  rw [chordUnitTangent_def]
  by_cases h0 : γ (s + h) - γ s = 0
  · simp [h0]
  · rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr h0)]

/-- A nonzero `chordUnitTangent` has norm `1`. -/
private lemma norm_chordUnitTangent_eq_one_of_ne_zero {γ : ℝ → ℝ³} {s h : ℝ}
    (hT : chordUnitTangent γ s h ≠ 0) : ‖chordUnitTangent γ s h‖ = 1 := by
  rw [chordUnitTangent_def, norm_smul, Real.norm_eq_abs, abs_inv, abs_norm]
  have h0 : γ (s + h) - γ s ≠ 0 := fun hz ↦ hT (by simp [chordUnitTangent_def, hz])
  exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr h0)

/-- Quadratic residual transfer `‖x - e‖ ≤ (M + R) * h^2` from `‖x - (e + h^2 • u)‖ ≤ R * h^4`. -/
private lemma norm_sub_of_quad_bound {x e u : ℝ³} {h M R : ℝ}
    (hR : 0 ≤ R) (hh0 : 0 < h) (hh1 : h ≤ 1) (hu : ‖u‖ ≤ M)
    (hx : ‖x - (e + h ^ 2 • u)‖ ≤ R * h ^ 4) : ‖x - e‖ ≤ (M + R) * h ^ 2 := by
  have hh4_le : h ^ 4 ≤ h ^ 2 := pow_le_pow_of_le_one hh0.le hh1 (by omega)
  rw [show x - e = (x - (e + h ^ 2 • u)) + h ^ 2 • u by module]
  calc ‖_‖ ≤ R * h ^ 4 + M * h ^ 2 :=
        (norm_add_le _ _).trans (add_le_add hx (norm_pow_smul_le hh0.le hu))
    _ ≤ R * h ^ 2 + M * h ^ 2 := add_le_add (mul_le_mul_of_nonneg_left hh4_le hR) le_rfl
    _ = (M + R) * h ^ 2 := by ring

/-- Lower norm bound `1 / 2 ≤ ‖x‖` when `‖e‖ = 1` and `‖x - e‖ ≤ 1 / 2`. -/
private lemma norm_ge_half_of_sub_le {x e : ℝ³} (he : ‖e‖ = 1) (hxe : ‖x - e‖ ≤ 1 / 2) :
    1 / 2 ≤ ‖x‖ := by
  have htr := norm_add_le (e - x) x
  rw [sub_add_cancel, he, norm_sub_rev] at htr
  linarith only [htr, hxe]

/-- Nondegeneracy of a chord tangent from the vertex expansion. -/
private lemma chordUnitTangent_ne_zero_of_vertex_bound {T_h T N : ℝ³} {h κ M_κ C_T : ℝ}
    (hT : ‖T‖ = 1) (hN : ‖N‖ = 1) (hκ0 : 0 ≤ κ) (hκM : κ ≤ M_κ) (hCT : 0 ≤ C_T)
    (hh0 : 0 < h) (hh1 : h ≤ 1) (hsmall : (M_κ / 2 + C_T) * h ≤ 1 / 2)
    (hv : ‖T_h - (T + (h / 2 * κ) • N)‖ ≤ C_T * h ^ 2) : T_h ≠ 0 := by
  have h1 : ‖(h / 2 * κ) • N‖ ≤ (M_κ / 2) * h := by
    rw [norm_smul, hN, mul_one, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (by linarith) hκ0)]
    nlinarith only [hh0, hκM]
  have hh2_le : h ^ 2 ≤ h := by nlinarith only [hh0, hh1]
  have hdiff : ‖T_h - T‖ ≤ 1 / 2 := by
    rw [show T_h - T = (T_h - (T + (h / 2 * κ) • N)) + (h / 2 * κ) • N by module]
    calc ‖_‖ ≤ C_T * h ^ 2 + (M_κ / 2) * h := (norm_add_le _ _).trans (add_le_add hv h1)
      _ ≤ C_T * h + (M_κ / 2) * h := add_le_add (mul_le_mul_of_nonneg_left hh2_le hCT) le_rfl
      _ = (M_κ / 2 + C_T) * h := by ring
      _ ≤ 1 / 2 := hsmall
  have hge := norm_ge_half_of_sub_le hT hdiff
  intro hz; rw [hz, norm_zero] at hge; linarith only [hge]

/-- Submultiplicativity of `cross3`: `‖cross3 u v‖ ≤ ‖u‖ * ‖v‖`. -/
private lemma norm_cross3_le (u v : ℝ³) : ‖cross3 u v‖ ≤ ‖u‖ * ‖v‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg u) (norm_nonneg v))).mp ?_
  rw [norm_cross3_sq, mul_pow]; linarith only [sq_nonneg ⟪u, v⟫]

/-- Second-order error bound for `(√(1 - t))⁻¹ ≈ 1 + t / 2` when `0 ≤ t ≤ 1 / 2`. -/
private lemma abs_inv_sqrt_one_sub_le {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / 2) :
    |(√(1 - t))⁻¹ - (1 + t / 2)| ≤ 2 * t ^ 2 := by
  have hs_gt : (1 / 2 : ℝ) < √(1 - t) := Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 2) ▸
    Real.sqrt_lt_sqrt (by positivity) (by linarith only [ht1])
  have h1t : 1 ≤ 1 + t / 2 := by linarith only [ht0]
  have hfac : 3 / 2 < 1 + √(1 - t) * (1 + t / 2) := by nlinarith only [hs_gt, h1t]
  have hden_pos : 3 / 4 < √(1 - t) * (1 + √(1 - t) * (1 + t / 2)) := by nlinarith only [hs_gt, hfac]
  have hs0 : √(1 - t) ≠ 0 := by linarith only [hs_gt]
  have h1 : 1 + √(1 - t) * (1 + t / 2) ≠ 0 := by linarith only [hfac]
  have hsq : √(1 - t) ^ 2 = 1 - t := Real.sq_sqrt (by linarith only [ht1])
  have hdiff : (√(1 - t))⁻¹ - (1 + t / 2) =
      t ^ 2 * (3 / 4 + t / 4) / (√(1 - t) * (1 + √(1 - t) * (1 + t / 2))) := by
    rw [eq_div_iff (mul_ne_zero hs0 h1)]
    calc ((√(1 - t))⁻¹ - (1 + t / 2)) * (√(1 - t) * (1 + √(1 - t) * (1 + t / 2)))
        = (1 + √(1 - t) * (1 + t / 2)) - (1 + t / 2) * √(1 - t) -
            (1 + t / 2) ^ 2 * √(1 - t) ^ 2 := by rw [sub_mul, inv_mul_cancel_left₀ hs0]; ring
      _ = t ^ 2 * (3 / 4 + t / 4) := by rw [hsq]; ring
  rw [hdiff, abs_div, abs_mul, abs_sq,
    abs_of_pos (by linarith only [hden_pos] : 0 < √(1 - t) * (1 + √(1 - t) * (1 + t / 2)))]
  have hnum : |3 / 4 + t / 4| ≤ 1 := abs_le.mpr ⟨by linarith only [ht0], by linarith only [ht1]⟩
  calc t ^ 2 * |3 / 4 + t / 4| / (√(1 - t) * (1 + √(1 - t) * (1 + t / 2)))
      ≤ t ^ 2 * 1 / (1 / 2) := div_le_div₀ (by positivity)
        (mul_le_mul_of_nonneg_left hnum (sq_nonneg _)) (by norm_num) (by linarith only [hden_pos])
    _ = 2 * t ^ 2 := by ring

/-- Algebraic norm expansion for `‖e + h^2 • u + r‖ = 1 + h^2 ⟪e, u⟫ + O(h^4)`. -/
private lemma norm_unit_add_sq_expansion {e u r : ℝ³} {h M R : ℝ}
    (he : ‖e‖ = 1) (hh0 : 0 < h) (hh1 : h ≤ 1) (hM : 0 ≤ M) (hR : 0 ≤ R)
    (hu : ‖u‖ ≤ M) (hr : ‖r‖ ≤ R * h ^ 4) (hsmall : (M + R) * h ^ 2 ≤ 1 / 2) :
    |‖e + h ^ 2 • u + r‖ - (1 + h ^ 2 * ⟪e, u⟫)| ≤
      (M ^ 2 + (M + R) ^ 2 + 2 * R) * h ^ 4 := by
  set w := e + h ^ 2 • u + r
  have hh2_le : h ^ 2 ≤ 1 := (sq_le_sq' (by linarith only [hh0]) hh1).trans_eq (one_pow 2)
  have hh4_le : h ^ 4 ≤ 1 := pow_le_one₀ hh0.le hh1
  have hMh2 : M * h ^ 2 ≤ 1 / 2 := by nlinarith only [hR, sq_nonneg h, hsmall]
  have hinner_eu : |⟪e, u⟫| ≤ M :=
    (abs_real_inner_le_norm e u).trans (by rw [he, one_mul]; exact hu)
  have ha_ge : 1 / 2 ≤ 1 + h ^ 2 * ⟪e, u⟫ := by
    have h1 : |h ^ 2 * ⟪e, u⟫| ≤ M * h ^ 2 := by
      rw [abs_mul, abs_of_nonneg (sq_nonneg h)]
      exact (mul_le_mul_of_nonneg_left hinner_eu (sq_nonneg h)).trans_eq (mul_comm _ _)
    linarith only [(abs_le.mp h1).1, hMh2]
  have hw_ge : 1 / 2 ≤ ‖w‖ := norm_ge_half_of_sub_le he
    ((norm_sub_of_quad_bound hR hh0 hh1 hu (by simpa [w] using hr)).trans hsmall)
  have hden : 1 ≤ ‖w‖ + (1 + h ^ 2 * ⟪e, u⟫) := by linarith only [hw_ge, ha_ge]
  have hden_pos : 0 < ‖w‖ + (1 + h ^ 2 * ⟪e, u⟫) := by linarith only [hden]
  have hstep : |‖w‖ - (1 + h ^ 2 * ⟪e, u⟫)| ≤ |‖w‖ ^ 2 - (1 + h ^ 2 * ⟪e, u⟫) ^ 2| := by
    have hle := le_mul_of_one_le_right (abs_nonneg (‖w‖ - (1 + h ^ 2 * ⟪e, u⟫))) hden
    rwa [← abs_of_pos hden_pos, ← abs_mul,
      show (‖w‖ - (1 + h ^ 2 * ⟪e, u⟫)) * (‖w‖ + (1 + h ^ 2 * ⟪e, u⟫)) =
        ‖w‖ ^ 2 - (1 + h ^ 2 * ⟪e, u⟫) ^ 2 by ring] at hle
  have heu_norm : ‖e + h ^ 2 • u‖ ≤ 1 + M := by
    have h2 : ‖h ^ 2 • u‖ ≤ M := (norm_pow_smul_le hh0.le hu).trans
      ((mul_le_mul_of_nonneg_left hh2_le hM).trans_eq (mul_one _))
    exact (norm_add_le _ _).trans (by rw [he]; exact add_le_add le_rfl h2)
  have hdiff_id : ‖w‖ ^ 2 - (1 + h ^ 2 * ⟪e, u⟫) ^ 2 =
      h ^ 4 * ‖u‖ ^ 2 - h ^ 4 * ⟪e, u⟫ ^ 2 + 2 * ⟪e + h ^ 2 • u, r⟫ + ‖r‖ ^ 2 := by
    have h1 : ‖e + h ^ 2 • u‖ ^ 2 = 1 + 2 * h ^ 2 * ⟪e, u⟫ + h ^ 4 * ‖u‖ ^ 2 := by
      rw [norm_add_sq_real, he, one_pow, real_inner_smul_right, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg (sq_nonneg h)]
      ring
    dsimp only [w]; rw [norm_add_sq_real, h1]; ring
  have ha : |h ^ 4 * ‖u‖ ^ 2| ≤ M ^ 2 * h ^ 4 := by
    rw [abs_of_nonneg (by positivity)]
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg u) hu 2)
      (pow_nonneg hh0.le 4)).trans_eq (by ring)
  have hb : |h ^ 4 * ⟪e, u⟫ ^ 2| ≤ M ^ 2 * h ^ 4 := by
    rw [abs_of_nonneg (by positivity)]
    exact (mul_le_mul_of_nonneg_left (sq_le_sq.mpr (by rw [abs_of_nonneg hM]; exact hinner_eu))
      (pow_nonneg hh0.le 4)).trans_eq (by ring)
  have hc : |2 * ⟪e + h ^ 2 • u, r⟫| ≤ 2 * (1 + M) * R * h ^ 4 := by
    rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    have hinner := (abs_real_inner_le_norm (e + h ^ 2 • u) r).trans
      (mul_le_mul heu_norm hr (norm_nonneg _) (by positivity))
    exact (mul_le_mul_of_nonneg_left hinner (by norm_num)).trans_eq (by ring)
  have hd : |‖r‖ ^ 2| ≤ R ^ 2 * h ^ 4 := by
    rw [abs_of_nonneg (sq_nonneg _)]
    calc ‖r‖ ^ 2 ≤ R ^ 2 * h ^ 4 * h ^ 4 :=
          (pow_le_pow_left₀ (norm_nonneg r) hr 2).trans_eq (by ring)
      _ ≤ R ^ 2 * h ^ 4 * 1 := mul_le_mul_of_nonneg_left hh4_le (by positivity)
      _ = R ^ 2 * h ^ 4 := mul_one _
  refine hstep.trans ?_; rw [hdiff_id]
  exact ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans
    (add_le_add ((abs_sub _ _).trans (add_le_add ha hb)) hc)) hd)).trans_eq (by ring)

/-- Product approximation error helper for `O(h^4)` estimates. -/
private lemma abs_mul_sub_o4_le {X X₀ Y Y₀ E_X E_Y B_X B_Y h : ℝ}
    (hX : |X - X₀| ≤ E_X * h ^ 4) (hY : |Y - Y₀| ≤ E_Y * h ^ 4)
    (hX0 : |X₀| ≤ B_X) (hYb : |Y| ≤ B_Y) (hEX : 0 ≤ E_X) :
    |X * Y - X₀ * Y₀| ≤ (E_X * B_Y + B_X * E_Y) * h ^ 4 := by
  rw [show X * Y - X₀ * Y₀ = (X - X₀) * Y + X₀ * (Y - Y₀) by ring]
  have h1 : |(X - X₀) * Y| ≤ E_X * h ^ 4 * B_Y := by
    rw [abs_mul]; exact mul_le_mul hX hYb (abs_nonneg _) (by positivity)
  have h2 : |X₀ * (Y - Y₀)| ≤ B_X * (E_Y * h ^ 4) := by
    rw [abs_mul]; exact mul_le_mul hX0 hY (abs_nonneg _) ((abs_nonneg _).trans hX0)
  exact ((abs_add_le _ _).trans (add_le_add h1 h2)).trans_eq (by ring)

/-- Smallness transfer: if `0 < D`, `h ≤ 1 / √D`, and `0 ≤ P ≤ D / 2`, then `P * h^2 ≤ 1 / 2`. -/
private lemma sq_mul_le_half {D P h : ℝ} (hD : 0 < D) (hh0 : 0 < h) (hh1 : h ≤ 1 / √D)
    (hP : 0 ≤ P) (hPD : P ≤ D / 2) : P * h ^ 2 ≤ 1 / 2 := by
  have hsq : h ^ 2 ≤ 1 / D := by
    have h1 := pow_le_pow_left₀ hh0.le hh1 2
    rwa [div_pow, one_pow, Real.sq_sqrt hD.le] at h1
  calc P * h ^ 2 ≤ P * (1 / D) := mul_le_mul_of_nonneg_left hsq hP
    _ ≤ 1 / 2 := by rw [mul_one_div, div_le_div_iff₀ hD (by norm_num)]; linarith only [hPD]

/-- Uniform constant for `chordTurningTanHalf_pointwise_estimate`. -/
private noncomputable def tanHalfEstConst (κ₀ M_κ M_B3 C_v : ℝ) : ℝ :=
  let M_u := (2 / κ₀) * M_B3
  let R_u := (2 / κ₀) * C_v
  let M_v := M_κ / 2 + M_B3 + C_v
  M_κ * (M_u ^ 2 + (M_u + R_u) ^ 2 + 2 * R_u) +
    (M_κ / 2 + M_B3) * (2 * M_v ^ 4 + (M_v + M_κ / 2) * (M_B3 + C_v) / 2) +
    M_B3 * (M_κ ^ 2 / 8)

/-- Pointwise abstract core of `chordTurningTanHalf_expansion_refined`. -/
private lemma chordTurningTanHalf_pointwise_estimate
    {T_m T_p N B₃ : ℝ³} {h κ κ₀ M_κ M_B3 C_v : ℝ}
    (hnTm : ‖T_m‖ = 1) (hnTp : ‖T_p‖ = 1) (hN : ‖N‖ = 1)
    (hκ0 : 0 < κ₀) (hκ_ge : κ₀ ≤ κ) (hκM : κ ≤ M_κ)
    (hMB3 : ‖B₃‖ ≤ M_B3) (hCv : 0 ≤ C_v) (hh0 : 0 < h) (hh1 : h ≤ 1)
    (hv : ‖(2 * h)⁻¹ • (T_p - T_m) - ((1 / 2 * κ) • N + h ^ 2 • B₃)‖ ≤ C_v * h ^ 4)
    (hsmall_norm : ((2 / κ₀) * M_B3 + (2 / κ₀) * C_v) * h ^ 2 ≤ 1 / 2)
    (hsmall_v : (M_B3 + C_v) * h ^ 2 ≤ κ₀ / 4)
    (hsmall_sq : (M_κ / 2 + M_B3 + C_v) ^ 2 * h ^ 2 ≤ 1 / 2) :
    -1 < ⟪T_m, T_p⟫ ∧ ⟪T_m, T_p⟫ < 1 ∧ cross3 T_m T_p ≠ 0 ∧
      |Real.tan (Real.arccos ⟪T_m, T_p⟫ / 2) -
          ((h / 2) * κ + h ^ 3 * (⟪N, B₃⟫ + κ ^ 3 / 16))| ≤
        tanHalfEstConst κ₀ M_κ M_B3 C_v * h ^ 4 := by
  have hκ_pos : 0 < κ := hκ0.trans_le hκ_ge
  have hMB3_nn : 0 ≤ M_B3 := (norm_nonneg _).trans hMB3
  have hMκ_nn : 0 ≤ M_κ := hκ_pos.le.trans hκM
  set v_h := (2 * h)⁻¹ • (T_p - T_m)
  set M_u := (2 / κ₀) * M_B3
  set R_u := (2 / κ₀) * C_v
  set M_v := M_κ / 2 + M_B3 + C_v
  set u := (2 / κ) • B₃
  set r := (2 / κ) • (v_h - ((1 / 2 * κ) • N + h ^ 2 • B₃))
  have h2κ : 0 < 2 / κ := by positivity
  have h2κ_le : 2 / κ ≤ 2 / κ₀ := div_le_div_of_nonneg_left (by norm_num) hκ0 hκ_ge
  have hu_bd : ‖u‖ ≤ M_u := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos h2κ]
    exact mul_le_mul h2κ_le hMB3 (norm_nonneg _) (by positivity)
  have hr_bd : ‖r‖ ≤ R_u * h ^ 4 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos h2κ]
    exact (mul_le_mul h2κ_le hv (norm_nonneg _) (by positivity)).trans_eq (by ring)
  have hw_eq : (2 / κ) • v_h = N + h ^ 2 • u + r := by
    dsimp only [v_h, u, r]; simp only [smul_sub, smul_add, smul_smul]
    rw [show (2 / κ) * (1 / 2 * κ) = 1 by field_simp [hκ_pos.ne'], one_smul]; module
  have hw_norm_exp := norm_unit_add_sq_expansion hN hh0 hh1 (by positivity) (by positivity)
    hu_bd hr_bd hsmall_norm
  rw [← hw_eq] at hw_norm_exp
  have hv_exp : |‖v_h‖ - (κ / 2 + h ^ 2 * ⟪N, B₃⟫)| ≤
      (M_κ / 2) * (M_u ^ 2 + (M_u + R_u) ^ 2 + 2 * R_u) * h ^ 4 := by
    dsimp only [u] at hw_norm_exp
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos h2κ, real_inner_smul_right] at hw_norm_exp
    have hfac : ‖v_h‖ - (κ / 2 + h ^ 2 * ⟪N, B₃⟫) =
        (κ / 2) * ((2 / κ) * ‖v_h‖ - (1 + h ^ 2 * ((2 / κ) * ⟪N, B₃⟫))) := by
      field_simp [hκ_pos.ne']
    rw [hfac, abs_mul, abs_of_pos (by positivity : 0 < κ / 2)]
    calc (κ / 2) * |(2 / κ) * ‖v_h‖ - (1 + h ^ 2 * ((2 / κ) * ⟪N, B₃⟫))|
        ≤ (M_κ / 2) * ((M_u ^ 2 + (M_u + R_u) ^ 2 + 2 * R_u) * h ^ 4) :=
          mul_le_mul (by linarith only [hκM]) hw_norm_exp (abs_nonneg _) (by positivity)
      _ = (M_κ / 2) * (M_u ^ 2 + (M_u + R_u) ^ 2 + 2 * R_u) * h ^ 4 := by ring
  have hv_sub := norm_sub_of_quad_bound hCv hh0 hh1 hMB3 hv
  have hnorm_eq : ‖(1 / 2 * κ) • N‖ = κ / 2 := by
    rw [norm_smul, hN, mul_one, Real.norm_eq_abs, abs_of_pos (by positivity)]; ring
  have hv_pos : 0 < ‖v_h‖ := by
    have htr := norm_add_le ((1 / 2 * κ) • N - v_h) v_h
    rw [sub_add_cancel, hnorm_eq, norm_sub_rev] at htr
    linarith only [htr, hv_sub, hsmall_v, hκ_ge, hκ0]
  have hv_sub_κ : |‖v_h‖ - κ / 2| ≤ (M_B3 + C_v) * h ^ 2 := by
    rw [← hnorm_eq]; exact (abs_norm_sub_norm_le _ _).trans hv_sub
  have hv_le : ‖v_h‖ ≤ M_v := by
    have hh2_le : h ^ 2 ≤ 1 := (sq_le_sq' (by linarith only [hh0]) hh1).trans_eq (one_pow 2)
    have hbd : (M_B3 + C_v) * h ^ 2 ≤ M_B3 + C_v :=
      (mul_le_mul_of_nonneg_left hh2_le (by positivity)).trans_eq (mul_one _)
    dsimp only [M_v]; linarith only [(abs_le.mp hv_sub_κ).2, hbd, hκM]
  have hnorm_diff_half : ‖(2 : ℝ)⁻¹ • (T_p - T_m)‖ = h * ‖v_h‖ := by
    rw [show (2 : ℝ)⁻¹ • (T_p - T_m) = h • v_h by
      dsimp only [v_h]; rw [smul_smul]; congr 1; field_simp [hh0.ne'],
      norm_smul, Real.norm_eq_abs, abs_of_pos hh0]
  have ht_le : h ^ 2 * ‖v_h‖ ^ 2 ≤ 1 / 2 :=
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg v_h) hv_le 2)
      (sq_nonneg h)).trans ((by ring : h ^ 2 * M_v ^ 2 = M_v ^ 2 * h ^ 2).symm ▸ hsmall_sq)
  have hinner_id : ‖(2 : ℝ)⁻¹ • (T_p - T_m)‖ ^ 2 = (1 - ⟪T_m, T_p⟫) / 2 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by norm_num), mul_pow, norm_sub_sq_real,
      hnTm, hnTp, real_inner_comm T_p T_m]
    ring
  have h_gt : -1 < ⟪T_m, T_p⟫ := by
    have h1 : ‖(2 : ℝ)⁻¹ • (T_p - T_m)‖ ^ 2 ≤ 1 / 2 := by
      rw [hnorm_diff_half, mul_pow]; exact ht_le
    linarith only [hinner_id, h1]
  have h_lt : ⟪T_m, T_p⟫ < 1 := by
    have h1 : 0 < ‖(2 : ℝ)⁻¹ • (T_p - T_m)‖ ^ 2 := by
      rw [hnorm_diff_half]; exact pow_pos (mul_pos hh0 hv_pos) 2
    linarith only [hinner_id, h1]
  have h_cross : cross3 T_m T_p ≠ 0 := by
    intro h0; have hsq := norm_cross3_sq T_m T_p
    rw [h0, norm_zero, zero_pow two_ne_zero, hnTm, hnTp, one_pow, one_mul] at hsq
    nlinarith only [hsq, h_gt, h_lt]
  refine ⟨h_gt, h_lt, h_cross, ?_⟩
  rw [tan_half_arccos_inner_eq_norm_diff_half hnTm hnTp h_gt, hnorm_diff_half, mul_pow,
    div_eq_mul_inv]
  have hY_exp : |(√(1 - h ^ 2 * ‖v_h‖ ^ 2))⁻¹ - (1 + h ^ 2 * (κ ^ 2 / 8))| ≤
      (2 * M_v ^ 4 + (M_v + M_κ / 2) * (M_B3 + C_v) / 2) * h ^ 4 := by
    have hinv1 := abs_inv_sqrt_one_sub_le (by positivity) ht_le
    have hinv2 : 2 * (h ^ 2 * ‖v_h‖ ^ 2) ^ 2 ≤ 2 * M_v ^ 4 * h ^ 4 :=
      (mul_le_mul_of_nonneg_left ((show (h ^ 2 * ‖v_h‖ ^ 2) ^ 2 = ‖v_h‖ ^ 4 * h ^ 4 by ring) ▸
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hv_le 4) (by positivity))
        (by norm_num)).trans_eq (by ring)
    have hlin : |(1 + (h ^ 2 * ‖v_h‖ ^ 2) / 2) - (1 + h ^ 2 * (κ ^ 2 / 8))| ≤
        ((M_v + M_κ / 2) * (M_B3 + C_v) / 2) * h ^ 4 := by
      rw [show (1 + (h ^ 2 * ‖v_h‖ ^ 2) / 2) - (1 + h ^ 2 * (κ ^ 2 / 8)) =
        (h ^ 2 / 2) * ((‖v_h‖ + κ / 2) * (‖v_h‖ - κ / 2)) by ring, abs_mul, abs_mul,
        abs_of_nonneg (by positivity : 0 ≤ h ^ 2 / 2),
        abs_of_nonneg (by positivity : 0 ≤ ‖v_h‖ + κ / 2)]
      calc (h ^ 2 / 2) * ((‖v_h‖ + κ / 2) * |‖v_h‖ - κ / 2|)
          ≤ (h ^ 2 / 2) * ((M_v + M_κ / 2) * ((M_B3 + C_v) * h ^ 2)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul (by linarith only [hv_le, hκM]) hv_sub_κ
              (abs_nonneg _) (by positivity)) (by positivity)
        _ = ((M_v + M_κ / 2) * (M_B3 + C_v) / 2) * h ^ 4 := by ring
    rw [show (√(1 - h ^ 2 * ‖v_h‖ ^ 2))⁻¹ - (1 + h ^ 2 * (κ ^ 2 / 8)) =
      ((√(1 - h ^ 2 * ‖v_h‖ ^ 2))⁻¹ - (1 + (h ^ 2 * ‖v_h‖ ^ 2) / 2)) +
        ((1 + (h ^ 2 * ‖v_h‖ ^ 2) / 2) - (1 + h ^ 2 * (κ ^ 2 / 8))) by ring]
    exact ((abs_add_le _ _).trans (add_le_add (hinv1.trans hinv2) hlin)).trans_eq (by ring)
  have hinner_NB3 : |⟪N, B₃⟫| ≤ M_B3 :=
    (abs_real_inner_le_norm N B₃).trans (by rw [hN, one_mul]; exact hMB3)
  have hX0_bd : |κ / 2 + h ^ 2 * ⟪N, B₃⟫| ≤ M_κ / 2 + M_B3 := by
    have h1 : |h ^ 2 * ⟪N, B₃⟫| ≤ M_B3 := by
      rw [abs_mul, abs_of_nonneg (sq_nonneg h)]
      exact (mul_le_mul ((sq_le_sq' (by linarith only [hh0]) hh1).trans_eq (one_pow 2))
        hinner_NB3 (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
    exact (abs_add_le _ _).trans
      (add_le_add (by rw [abs_of_pos (by positivity)]; linarith only [hκM]) h1)
  have hYb_bd : |(√(1 - h ^ 2 * ‖v_h‖ ^ 2))⁻¹| ≤ 2 := by
    have hs_gt : (1 / 2 : ℝ) < √(1 - h ^ 2 * ‖v_h‖ ^ 2) :=
      Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 2) ▸
        Real.sqrt_lt_sqrt (by positivity) (by linarith only [ht_le])
    rw [abs_inv, abs_of_pos (by linarith only [hs_gt]),
      inv_le_iff_one_le_mul₀ (by linarith only [hs_gt])]
    linarith only [hs_gt]
  have hprod := abs_mul_sub_o4_le hv_exp hY_exp hX0_bd hYb_bd (by positivity)
  have hcross_term : |h ^ 4 * (⟪N, B₃⟫ * (κ ^ 2 / 8))| ≤ M_B3 * (M_κ ^ 2 / 8) * h ^ 4 := by
    rw [abs_mul, abs_mul, abs_of_nonneg (pow_nonneg hh0.le 4),
      abs_of_nonneg (by positivity : 0 ≤ κ ^ 2 / 8)]
    have h2 : κ ^ 2 / 8 ≤ M_κ ^ 2 / 8 := by nlinarith only [hκ_pos, hκM]
    calc h ^ 4 * (|⟪N, B₃⟫| * (κ ^ 2 / 8)) ≤ h ^ 4 * (M_B3 * (M_κ ^ 2 / 8)) := by gcongr
      _ = M_B3 * (M_κ ^ 2 / 8) * h ^ 4 := by ring
  have hinner_bd : |‖v_h‖ * (√(1 - h ^ 2 * ‖v_h‖ ^ 2))⁻¹ -
        (κ / 2 + h ^ 2 * (⟪N, B₃⟫ + κ ^ 3 / 16))| ≤
      tanHalfEstConst κ₀ M_κ M_B3 C_v * h ^ 4 := by
    rw [show ‖v_h‖ * (√(1 - h ^ 2 * ‖v_h‖ ^ 2))⁻¹ - (κ / 2 + h ^ 2 * (⟪N, B₃⟫ + κ ^ 3 / 16)) =
      (‖v_h‖ * (√(1 - h ^ 2 * ‖v_h‖ ^ 2))⁻¹ -
          (κ / 2 + h ^ 2 * ⟪N, B₃⟫) * (1 + h ^ 2 * (κ ^ 2 / 8))) +
        h ^ 4 * (⟪N, B₃⟫ * (κ ^ 2 / 8)) by ring]
    refine ((abs_add_le _ _).trans (add_le_add hprod hcross_term)).trans_eq ?_
    dsimp only [tanHalfEstConst]; ring
  rw [show h * ‖v_h‖ * (√(1 - h ^ 2 * ‖v_h‖ ^ 2))⁻¹ -
      ((h / 2) * κ + h ^ 3 * (⟪N, B₃⟫ + κ ^ 3 / 16)) =
    h * (‖v_h‖ * (√(1 - h ^ 2 * ‖v_h‖ ^ 2))⁻¹ - (κ / 2 + h ^ 2 * (⟪N, B₃⟫ + κ ^ 3 / 16))) by ring,
    abs_mul, abs_of_pos hh0]
  refine (mul_le_mul_of_nonneg_left hinner_bd hh0.le).trans ((by ring :
    h * (tanHalfEstConst κ₀ M_κ M_B3 C_v * h ^ 4) =
      tanHalfEstConst κ₀ M_κ M_B3 C_v * h ^ 5).symm ▸
    mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hh0.le hh1 (by omega))
      (by dsimp only [tanHalfEstConst]; positivity))

/-- Refined uniform $O(h^4)$ expansion of `chordTurningTanHalf γ s h` about `s` together with
nondegeneracy of consecutive chord tangents, turning angle `0 < θ < π`, and binormal cross
product. -/
theorem chordTurningTanHalf_expansion_refined {γ : ℝ → ℝ³} {I : Set ℝ} {a b κ₀ : ℝ}
    (hγ : ContDiffOn ℝ 6 γ I) (hunit : ∀ t ∈ I, ‖deriv γ t‖ = 1)
    (hJ : Icc a b ⊆ interior I) (hab : a ≤ b) (hκ₀ : 0 < κ₀)
    (hκ : ∀ s ∈ Icc a b, κ₀ ≤ frenetCurvature γ s) :
    ∃ h₀ C : ℝ, 0 < h₀ ∧ 0 ≤ C ∧
      ∀ ⦃s h : ℝ⦄, 0 < h → h < h₀ → s - h ∈ Icc a b → s ∈ Icc a b → s + h ∈ Icc a b →
        chordUnitTangent γ (s - h) h ≠ 0 ∧ chordUnitTangent γ s h ≠ 0 ∧
          -1 < ⟪chordUnitTangent γ (s - h) h, chordUnitTangent γ s h⟫ ∧
          ⟪chordUnitTangent γ (s - h) h, chordUnitTangent γ s h⟫ < 1 ∧
          cross3 (chordUnitTangent γ (s - h) h) (chordUnitTangent γ s h) ≠ 0 ∧
          |chordTurningTanHalf γ s h -
              ((h / 2) * frenetCurvature γ s + h ^ 3 * chordHalfTanCoeff3 γ s)| ≤ C * h ^ 4 := by
  obtain ⟨h₁, C_v, hh1, hCv, hdiff⟩ :=
    chordUnitTangent_symm_diff_div_expansion hγ hunit hJ hab hκ₀ hκ
  obtain ⟨h₂, C_T, hh2, hCT, hvert⟩ :=
    chordUnitTangent_vertex_expansion hγ hunit hJ hab hκ₀ hκ
  obtain ⟨M_κ, hMκ_nn, hMκ⟩ := uniform_norm_bound_on_Icc hab (fun y hy ↦
    (contDiffAt_frenetCurvature hγ hunit (hJ hy) (hκ₀.trans_le (hκ y hy)).ne').continuousAt)
  obtain ⟨M_B3, hMB3_nn, hMB3⟩ := uniform_norm_bound_on_Icc hab (fun y hy ↦
    continuousAt_chordTangentDiffCoeff3 hγ hunit (hJ hy) (hκ₀.trans_le (hκ y hy)).ne')
  let M_u := (2 / κ₀) * M_B3
  let R_u := (2 / κ₀) * C_v
  let M_v := M_κ / 2 + M_B3 + C_v
  let D_sq := 2 * (M_u + R_u) + 4 * (M_B3 + C_v) / κ₀ + 2 * M_v ^ 2 + 1
  have hD_pos : 0 < D_sq := by positivity
  let h₀ := min (min h₁ h₂) (min (min 1 (1 / (2 * (M_κ / 2 + C_T) + 1))) (1 / √D_sq))
  refine ⟨h₀, tanHalfEstConst κ₀ M_κ M_B3 C_v,
    lt_min (lt_min hh1 hh2) (lt_min (lt_min zero_lt_one (by positivity))
      (one_div_pos.mpr (Real.sqrt_pos.mpr hD_pos))),
    by dsimp only [tanHalfEstConst]; positivity, ?_⟩
  intro s h hh_pos hh_lt hsm hs hsp
  have hh_lt1 : h < h₁ := hh_lt.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have hh_lt2 : h < h₂ := hh_lt.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have hh_le1 : h ≤ 1 := hh_lt.le.trans ((min_le_right _ _).trans
    ((min_le_left _ _).trans (min_le_left _ _)))
  have hh_vert : (M_κ / 2 + C_T) * h ≤ 1 / 2 := by
    have h1 := hh_lt.le.trans ((min_le_right _ _).trans
      ((min_le_left _ _).trans (min_le_right _ _)))
    have hden : 0 < 2 * (M_κ / 2 + C_T) + 1 := by positivity
    calc (M_κ / 2 + C_T) * h ≤ (M_κ / 2 + C_T) * (1 / (2 * (M_κ / 2 + C_T) + 1)) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ ≤ 1 / 2 := by rw [mul_one_div, div_le_div_iff₀ hden (by norm_num)]; linarith only
  have h1_D := hh_lt.le.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hsmall_v : (M_B3 + C_v) * h ^ 2 ≤ κ₀ / 4 := by
    have hP : (2 / κ₀) * (M_B3 + C_v) ≤ D_sq / 2 := by
      have h1 : 2 * (2 / κ₀ * (M_B3 + C_v)) = 4 * (M_B3 + C_v) / κ₀ := by ring
      dsimp only [D_sq]; linarith only [h1, (by positivity : 0 ≤ M_u + R_u), sq_nonneg M_v]
    have h2 := sq_mul_le_half hD_pos hh_pos h1_D (by positivity) hP
    calc (M_B3 + C_v) * h ^ 2 = (κ₀ / 2) * ((2 / κ₀) * (M_B3 + C_v) * h ^ 2) := by
          field_simp [hκ₀.ne']
      _ ≤ (κ₀ / 2) * (1 / 2) := mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = κ₀ / 4 := by ring
  have hκs_pos : 0 < frenetCurvature γ s := hκ₀.trans_le (hκ s hs)
  have hκs_le : frenetCurvature γ s ≤ M_κ := by
    have h1 := hMκ s hs; rwa [Real.norm_eq_abs, abs_of_pos hκs_pos] at h1
  have hκm_pos : 0 < frenetCurvature γ (s - h) := hκ₀.trans_le (hκ (s - h) hsm)
  have hκm_le : frenetCurvature γ (s - h) ≤ M_κ := by
    have h1 := hMκ (s - h) hsm; rwa [Real.norm_eq_abs, abs_of_pos hκm_pos] at h1
  have hf_s := frenetFrame_at hunit (hJ hs) hκs_pos.ne'
  have hf_m := frenetFrame_at hunit (hJ hsm) hκm_pos.ne'
  have hTm_ne : chordUnitTangent γ (s - h) h ≠ 0 :=
    chordUnitTangent_ne_zero_of_vertex_bound hf_m.norm_t hf_m.norm_n hκm_pos.le hκm_le hCT
      hh_pos hh_le1 hh_vert (hvert hh_pos hh_lt2 hsm (by simpa only [sub_add_cancel] using hs))
  have hTp_ne : chordUnitTangent γ s h ≠ 0 :=
    chordUnitTangent_ne_zero_of_vertex_bound hf_s.norm_t hf_s.norm_n hκs_pos.le hκs_le hCT
      hh_pos hh_le1 hh_vert (hvert hh_pos hh_lt2 hs hsp)
  have hcore := chordTurningTanHalf_pointwise_estimate
    (norm_chordUnitTangent_eq_one_of_ne_zero hTm_ne)
    (norm_chordUnitTangent_eq_one_of_ne_zero hTp_ne)
    hf_s.norm_n hκ₀ (hκ s hs) hκs_le (hMB3 s hs) hCv hh_pos hh_le1
    (hdiff hh_pos hh_lt1 hsm hs hsp)
    (sq_mul_le_half hD_pos hh_pos h1_D (by positivity)
      (by dsimp only [D_sq, M_u, R_u]; linarith only [(by positivity : 0 ≤ 4 * (M_B3 + C_v) / κ₀),
        sq_nonneg M_v]))
    hsmall_v
    (sq_mul_le_half hD_pos hh_pos h1_D (by positivity)
      (by dsimp only [D_sq, M_v]; linarith only [(by positivity : 0 ≤ M_u + R_u),
        (by positivity : 0 ≤ 4 * (M_B3 + C_v) / κ₀)]))
  rw [inner_principalNormal_chordTangentDiffCoeff3 hunit (hJ hs) hκs_pos.ne',
    ← chordTurningTanHalf_def] at hcore
  exact ⟨hTm_ne, hTp_ne, hcore.1, hcore.2.1, hcore.2.2.1, hcore.2.2.2⟩

/-- Leading uniform $O(h^3)$ expansion of `chordTurningTanHalf γ s h` about `s`. -/
theorem chordTurningTanHalf_expansion {γ : ℝ → ℝ³} {I : Set ℝ} {a b κ₀ : ℝ}
    (hγ : ContDiffOn ℝ 6 γ I) (hunit : ∀ t ∈ I, ‖deriv γ t‖ = 1)
    (hJ : Icc a b ⊆ interior I) (hab : a ≤ b) (hκ₀ : 0 < κ₀)
    (hκ : ∀ s ∈ Icc a b, κ₀ ≤ frenetCurvature γ s) :
    ∃ h₀ C : ℝ, 0 < h₀ ∧ 0 ≤ C ∧
      ∀ ⦃s h : ℝ⦄, 0 < h → h < h₀ → s - h ∈ Icc a b → s ∈ Icc a b → s + h ∈ Icc a b →
        |chordTurningTanHalf γ s h - (h / 2) * frenetCurvature γ s| ≤ C * h ^ 3 := by
  obtain ⟨h₀, C₄, hh0, hC4, href⟩ :=
    chordTurningTanHalf_expansion_refined hγ hunit hJ hab hκ₀ hκ
  have hcd := (chordHalfTanCoeff3_lipschitzOnWith hγ hunit hJ hκ₀ hκ).1
  obtain ⟨y₀, _, hy₀⟩ :=
    isCompact_Icc.exists_isMaxOn ⟨a, left_mem_Icc.mpr hab⟩ hcd.continuousOn.norm
  let M₃ := ‖chordHalfTanCoeff3 γ y₀‖
  have hM3_nn : 0 ≤ M₃ := norm_nonneg _
  refine ⟨min h₀ 1, C₄ + M₃, lt_min hh0 zero_lt_one, by positivity, ?_⟩
  intro s h hh_pos hh_lt hsm hs hsp
  have hbound := (href hh_pos (hh_lt.trans_le (min_le_left _ _)) hsm hs hsp).2.2.2.2.2
  have hh4_le : h ^ 4 ≤ h ^ 3 :=
    pow_le_pow_of_le_one hh_pos.le (hh_lt.le.trans (min_le_right _ _)) (by omega)
  have hterm3 : |h ^ 3 * chordHalfTanCoeff3 γ s| ≤ M₃ * h ^ 3 := by
    rw [abs_mul, abs_of_nonneg (pow_nonneg hh_pos.le 3)]
    exact (mul_le_mul_of_nonneg_left (hy₀ hs) (pow_nonneg hh_pos.le 3)).trans_eq (mul_comm _ _)
  rw [show chordTurningTanHalf γ s h - (h / 2) * frenetCurvature γ s =
    (chordTurningTanHalf γ s h - ((h / 2) * frenetCurvature γ s + h ^ 3 * chordHalfTanCoeff3 γ s)) +
    h ^ 3 * chordHalfTanCoeff3 γ s by ring]
  calc |_| ≤ C₄ * h ^ 4 + M₃ * h ^ 3 := (abs_add_le _ _).trans (add_le_add hbound hterm3)
    _ ≤ C₄ * h ^ 3 + M₃ * h ^ 3 := add_le_add (mul_le_mul_of_nonneg_left hh4_le hC4) le_rfl
    _ = (C₄ + M₃) * h ^ 3 := by ring

/-- Algebraic identity `(A - h • v) × (A + h • v) = (2 * h) • (A × v)`. -/
private lemma cross3_sub_add_smul (A v : ℝ³) (h : ℝ) :
    cross3 (A - h • v) (A + h • v) = (2 * h) • cross3 A v := by
  simp only [cross3_sub_left, cross3_add_right, cross3_smul_left, cross3_smul_right,
    cross3_self, cross3_anticomm v A]
  simp only [smul_zero, zero_add, sub_zero, smul_neg, sub_neg_eq_add, ← two_smul ℝ, smul_smul]

/-- Cross-product splitting for `cross3 A_h v_h` up to `O(h^4)`. -/
private lemma cross3_o4_perturbation {T N B A₂ B₃ rA rv : ℝ³} {h κ : ℝ} (hBN : cross3 T N = B) :
    cross3 (T + h ^ 2 • A₂ + rA) ((1 / 2 * κ) • N + h ^ 2 • B₃ + rv) -
        ((κ / 2) • B + h ^ 2 • (cross3 T B₃ + (κ / 2) • cross3 A₂ N)) =
      cross3 (T + h ^ 2 • A₂ + rA) rv + cross3 rA ((1 / 2 * κ) • N + h ^ 2 • B₃) +
        h ^ 4 • cross3 A₂ B₃ := by
  simp only [cross3_add_left, cross3_add_right, cross3_smul_left, cross3_smul_right, hBN,
    smul_smul, smul_add, show (1 / 2 * κ : ℝ) = κ / 2 by ring, show h ^ 2 * h ^ 2 = h ^ 4 by ring]
  module

/-- Uniform constant for `chordBinormal_pointwise_estimate`. -/
private noncomputable def binormalEstConst (κ₀ M_κ M_A M_B3 C_A C_v : ℝ) : ℝ :=
  let M_B := (2 / κ₀) * M_B3 + M_A
  let R_B := (2 / κ₀) * (C_v + C_A * (M_κ / 2 + M_B3) + M_A * M_B3)
  let K_B := 2 * M_B + (M_B + R_B) ^ 2 + 2 * R_B
  (2 * K_B ^ 2 + ((M_B + R_B) ^ 2 + 2 * R_B) / 2) * (1 + M_B + R_B) + R_B * (1 + M_B) + M_B ^ 2

/-- Pointwise abstract core of `chordBinormal_expansion`. -/
private lemma chordBinormal_pointwise_estimate
    {T_m T_p T N B A₂ B₃ : ℝ³} {h κ κ₀ M_κ M_A M_B3 C_A C_v : ℝ}
    (hf : IsRightHandedFrame3 T N B) (hnTm : ‖T_m‖ ≤ 1) (hnTp : ‖T_p‖ ≤ 1)
    (hκ0 : 0 < κ₀) (hκ_ge : κ₀ ≤ κ) (hκM : κ ≤ M_κ)
    (hMA : ‖A₂‖ ≤ M_A) (hMB3 : ‖B₃‖ ≤ M_B3) (hCA : 0 ≤ C_A) (hCv : 0 ≤ C_v)
    (hh0 : 0 < h) (hh1 : h ≤ 1)
    (havg : ‖(2 : ℝ)⁻¹ • (T_p + T_m) - (T + h ^ 2 • A₂)‖ ≤ C_A * h ^ 4)
    (hdiff : ‖(2 * h)⁻¹ • (T_p - T_m) - ((1 / 2 * κ) • N + h ^ 2 • B₃)‖ ≤ C_v * h ^ 4)
    (hsmall_K : (2 * ((2 / κ₀) * M_B3 + M_A) +
        (((2 / κ₀) * M_B3 + M_A) +
          (2 / κ₀) * (C_v + C_A * (M_κ / 2 + M_B3) + M_A * M_B3)) ^ 2 +
        2 * ((2 / κ₀) * (C_v + C_A * (M_κ / 2 + M_B3) + M_A * M_B3))) * h ^ 2 ≤ 1 / 2)
    (hsmall_norm : (((2 / κ₀) * M_B3 + M_A) +
        (2 / κ₀) * (C_v + C_A * (M_κ / 2 + M_B3) + M_A * M_B3)) * h ^ 2 ≤ 1 / 2) :
    cross3 T_m T_p ≠ 0 ∧
      ‖‖cross3 T_m T_p‖⁻¹ • cross3 T_m T_p -
          (B + h ^ 2 • (((2 / κ) • cross3 T B₃ + cross3 A₂ N) -
            ⟪B, (2 / κ) • cross3 T B₃ + cross3 A₂ N⟫ • B))‖ ≤
        binormalEstConst κ₀ M_κ M_A M_B3 C_A C_v * h ^ 4 := by
  have hκ_pos : 0 < κ := hκ0.trans_le hκ_ge
  have hMA_nn : 0 ≤ M_A := (norm_nonneg _).trans hMA
  have hMB3_nn : 0 ≤ M_B3 := (norm_nonneg _).trans hMB3
  have hMκ_nn : 0 ≤ M_κ := hκ_pos.le.trans hκM
  set A_h := (2 : ℝ)⁻¹ • (T_p + T_m)
  set v_h := (2 * h)⁻¹ • (T_p - T_m)
  set vB := (2 / κ) • cross3 T B₃ + cross3 A₂ N
  set M_B := (2 / κ₀) * M_B3 + M_A
  set R_B := (2 / κ₀) * (C_v + C_A * (M_κ / 2 + M_B3) + M_A * M_B3)
  have hcross_eq : cross3 T_m T_p = (2 * h) • cross3 A_h v_h := by
    have hpm : T_m = A_h - h • v_h ∧ T_p = A_h + h • v_h := by
      dsimp only [A_h, v_h]; simp only [smul_smul, smul_add, smul_sub,
        show h * (2 * h)⁻¹ = (2 : ℝ)⁻¹ by field_simp [hh0.ne']]
      exact ⟨by module, by module⟩
    rw [hpm.1, hpm.2, cross3_sub_add_smul]
  set wB := (2 / κ) • cross3 A_h v_h
  have hwB_eq : wB = (h * κ)⁻¹ • cross3 T_m T_p := by
    dsimp only [wB]; rw [hcross_eq, smul_smul]; congr 1; field_simp [hh0.ne', hκ_pos.ne']
  have hAh_bd : ‖A_h‖ ≤ 1 := by
    dsimp only [A_h]; rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by norm_num)]
    linarith only [norm_add_le T_p T_m, hnTm, hnTp]
  set rA := A_h - (T + h ^ 2 • A₂)
  set rv := v_h - ((1 / 2 * κ) • N + h ^ 2 • B₃)
  have hcross_bd : ‖cross3 A_h v_h - ((κ / 2) • B + h ^ 2 • (cross3 T B₃ +
        (κ / 2) • cross3 A₂ N))‖ ≤ (C_v + C_A * (M_κ / 2 + M_B3) + M_A * M_B3) * h ^ 4 := by
    have hA_eq : A_h = T + h ^ 2 • A₂ + rA := by dsimp only [rA]; module
    have hv_eq : v_h = (1 / 2 * κ) • N + h ^ 2 • B₃ + rv := by dsimp only [rv]; module
    rw [hA_eq, hv_eq, cross3_o4_perturbation hf.cross3_t_n, ← hA_eq]
    have hh2_le : h ^ 2 ≤ 1 := (sq_le_sq' (by linarith only [hh0]) hh1).trans_eq (one_pow 2)
    have ht1 : ‖cross3 A_h rv‖ ≤ C_v * h ^ 4 := (norm_cross3_le _ _).trans
      ((mul_le_mul hAh_bd hdiff (norm_nonneg _) zero_le_one).trans_eq (one_mul _))
    have ht2 : ‖cross3 rA ((1 / 2 * κ) • N + h ^ 2 • B₃)‖ ≤
        C_A * (M_κ / 2 + M_B3) * h ^ 4 := by
      have hn : ‖(1 / 2 * κ) • N + h ^ 2 • B₃‖ ≤ M_κ / 2 + M_B3 := by
        have h1 : ‖(1 / 2 * κ) • N‖ ≤ M_κ / 2 := by
          rw [norm_smul, hf.norm_n, mul_one, Real.norm_eq_abs, abs_of_pos (by positivity)]
          linarith only [hκM]
        have h2 : ‖h ^ 2 • B₃‖ ≤ M_B3 := (norm_pow_smul_le hh0.le hMB3).trans
          ((mul_le_mul_of_nonneg_left hh2_le hMB3_nn).trans_eq (mul_one _))
        exact (norm_add_le _ _).trans (add_le_add h1 h2)
      exact (norm_cross3_le _ _).trans
        ((mul_le_mul havg hn (norm_nonneg _) (by positivity)).trans_eq (by ring))
    have ht3 : ‖h ^ 4 • cross3 A₂ B₃‖ ≤ M_A * M_B3 * h ^ 4 :=
      norm_pow_smul_le hh0.le ((norm_cross3_le A₂ B₃).trans (mul_le_mul hMA hMB3 (norm_nonneg _)
        hMA_nn))
    exact ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
      (add_le_add ht1 ht2)) ht3)).trans_eq (by ring)
  have h2κ : 0 < 2 / κ := by positivity
  have h2κ_le : 2 / κ ≤ 2 / κ₀ := div_le_div_of_nonneg_left (by norm_num) hκ0 hκ_ge
  have hwB_bd : ‖wB - (B + h ^ 2 • vB)‖ ≤ R_B * h ^ 4 := by
    have hvec : (2 / κ) • (cross3 A_h v_h -
          ((κ / 2) • B + h ^ 2 • (cross3 T B₃ + (κ / 2) • cross3 A₂ N))) =
        wB - (B + h ^ 2 • vB) := by
      dsimp only [wB, vB]
      simp only [smul_sub, smul_add, smul_smul,
        show (2 / κ) * (κ / 2) = 1 by field_simp [hκ_pos.ne'], one_smul,
        show (2 / κ) * (h ^ 2 * (κ / 2)) = h ^ 2 by field_simp [hκ_pos.ne']]
      rw [show (2 / κ) * h ^ 2 = h ^ 2 * (2 / κ) by ring]
    rw [← hvec, norm_smul, Real.norm_eq_abs, abs_of_pos h2κ]
    exact (mul_le_mul h2κ_le hcross_bd (norm_nonneg _) (by positivity)).trans_eq (by ring)
  have hvB_bd : ‖vB‖ ≤ M_B := by
    have hc1 : ‖(2 / κ) • cross3 T B₃‖ ≤ (2 / κ₀) * M_B3 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos h2κ]
      exact mul_le_mul h2κ_le
        ((norm_cross3_le T B₃).trans (by rw [hf.norm_t, one_mul]; exact hMB3))
        (norm_nonneg _) (by positivity)
    exact (norm_add_le _ _).trans (add_le_add hc1 ((norm_cross3_le A₂ N).trans
      (by rw [hf.norm_n, mul_one]; exact hMA)))
  have hwB_ne : wB ≠ 0 := by
    have hge := norm_ge_half_of_sub_le hf.norm_b ((norm_sub_of_quad_bound
      (by positivity : 0 ≤ R_B) hh0 hh1 hvB_bd hwB_bd).trans hsmall_norm)
    intro h0; rw [h0, norm_zero] at hge; linarith only [hge]
  have hcross_ne : cross3 T_m T_p ≠ 0 := fun h0 ↦ hwB_ne (by simp [hwB_eq, h0])
  have hunit_eq : ‖wB‖⁻¹ • wB = ‖cross3 T_m T_p‖⁻¹ • cross3 T_m T_p := by
    rw [hwB_eq, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (mul_pos hh0 hκ_pos),
      mul_inv, inv_inv, smul_smul, mul_right_comm, mul_inv_cancel₀ (mul_pos hh0 hκ_pos).ne',
      one_mul]
  have hnorm_res := normInv_smul_add_sq_expansion hf.norm_b hh0 hh1 (by positivity) (by positivity)
    hvB_bd hwB_bd hsmall_K
  exact ⟨hcross_ne, hunit_eq ▸ hnorm_res⟩

/-- Uniform $O(h^4)$ expansion of `chordBinormal γ s h` about `s` with explicit coefficient
`chordBinormalCoeff2 γ s` and nondegeneracy of `cross3`. -/
theorem chordBinormal_expansion {γ : ℝ → ℝ³} {I : Set ℝ} {a b κ₀ : ℝ}
    (hγ : ContDiffOn ℝ 6 γ I) (hunit : ∀ t ∈ I, ‖deriv γ t‖ = 1)
    (hJ : Icc a b ⊆ interior I) (hab : a ≤ b) (hκ₀ : 0 < κ₀)
    (hκ : ∀ s ∈ Icc a b, κ₀ ≤ frenetCurvature γ s) :
    ∃ h₀ C : ℝ, 0 < h₀ ∧ 0 ≤ C ∧
      ∀ ⦃s h : ℝ⦄, 0 < h → h < h₀ → s - h ∈ Icc a b → s ∈ Icc a b → s + h ∈ Icc a b →
        cross3 (chordUnitTangent γ (s - h) h) (chordUnitTangent γ s h) ≠ 0 ∧
          ‖chordBinormal γ s h - (curveBinormal γ s + h ^ 2 • chordBinormalCoeff2 γ s)‖ ≤
            C * h ^ 4 := by
  obtain ⟨h₁, C_A, hh1, hCA, havg⟩ := chordUnitTangent_symm_avg_expansion hγ hunit hJ hab hκ₀ hκ
  obtain ⟨h₂, C_v, hh2, hCv, hdiff⟩ :=
    chordUnitTangent_symm_diff_div_expansion hγ hunit hJ hab hκ₀ hκ
  obtain ⟨M_κ, hMκ_nn, hMκ⟩ := uniform_norm_bound_on_Icc hab (fun y hy ↦
    (contDiffAt_frenetCurvature hγ hunit (hJ hy) (hκ₀.trans_le (hκ y hy)).ne').continuousAt)
  obtain ⟨M_A, hMA_nn, hMA⟩ := uniform_norm_bound_on_Icc hab (fun y hy ↦
    continuousAt_chordTangentAvgCoeff2 hγ hunit (hJ hy) (hκ₀.trans_le (hκ y hy)).ne')
  obtain ⟨M_B3, hMB3_nn, hMB3⟩ := uniform_norm_bound_on_Icc hab (fun y hy ↦
    continuousAt_chordTangentDiffCoeff3 hγ hunit (hJ hy) (hκ₀.trans_le (hκ y hy)).ne')
  let M_B := (2 / κ₀) * M_B3 + M_A
  let R_B := (2 / κ₀) * (C_v + C_A * (M_κ / 2 + M_B3) + M_A * M_B3)
  let K_B := 2 * M_B + (M_B + R_B) ^ 2 + 2 * R_B
  let D_sq := 2 * K_B + 2 * (M_B + R_B) + 1
  have hD_pos : 0 < D_sq := by positivity
  have hK_le : K_B ≤ D_sq / 2 := by
    dsimp only [D_sq]; linarith only [(by positivity : 0 ≤ M_B + R_B)]
  have hMR_le : M_B + R_B ≤ D_sq / 2 := by
    dsimp only [D_sq]; linarith only [(by positivity : 0 ≤ K_B)]
  dsimp only [K_B, M_B, R_B] at hK_le hMR_le
  let h₀ := min (min h₁ h₂) (min 1 (1 / √D_sq))
  refine ⟨h₀, binormalEstConst κ₀ M_κ M_A M_B3 C_A C_v, lt_min (lt_min hh1 hh2)
    (lt_min zero_lt_one (one_div_pos.mpr (Real.sqrt_pos.mpr hD_pos))),
    by dsimp only [binormalEstConst]; positivity, ?_⟩
  intro s h hh_pos hh_lt hsm hs hsp
  have h1_D := hh_lt.le.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hκs_pos : 0 < frenetCurvature γ s := hκ₀.trans_le (hκ s hs)
  have hκs_le : frenetCurvature γ s ≤ M_κ := by
    have h1 := hMκ s hs; rwa [Real.norm_eq_abs, abs_of_pos hκs_pos] at h1
  have hf := frenetFrame_at hunit (hJ hs) hκs_pos.ne'
  have hcore := chordBinormal_pointwise_estimate hf
    (norm_chordUnitTangent_le_one γ (s - h) h) (norm_chordUnitTangent_le_one γ s h)
    hκ₀ (hκ s hs) hκs_le (hMA s hs) (hMB3 s hs) hCA hCv hh_pos
    (hh_lt.le.trans ((min_le_right _ _).trans (min_le_left _ _)))
    (havg hh_pos (hh_lt.trans_le ((min_le_left _ _).trans (min_le_left _ _))) hsm hs hsp)
    (hdiff hh_pos (hh_lt.trans_le ((min_le_left _ _).trans (min_le_right _ _))) hsm hs hsp)
    (sq_mul_le_half hD_pos hh_pos h1_D (by positivity) hK_le)
    (sq_mul_le_half hD_pos hh_pos h1_D (by positivity) hMR_le)
  rwa [chordBinormal_vB_proj hunit (hJ hs) hκs_pos.ne', ← chordBinormal_def] at hcore

/-- Uniform $O(h^2)$ expansion of `chordNormal γ s h` about `s`:
`chordNormal γ s h = N s - (h / 2 * κ s) • T s + O(h^2)`. -/
theorem chordNormal_expansion {γ : ℝ → ℝ³} {I : Set ℝ} {a b κ₀ : ℝ}
    (hγ : ContDiffOn ℝ 6 γ I) (hunit : ∀ t ∈ I, ‖deriv γ t‖ = 1)
    (hJ : Icc a b ⊆ interior I) (hab : a ≤ b) (hκ₀ : 0 < κ₀)
    (hκ : ∀ s ∈ Icc a b, κ₀ ≤ frenetCurvature γ s) :
    ∃ h₀ C : ℝ, 0 < h₀ ∧ 0 ≤ C ∧
      ∀ ⦃s h : ℝ⦄, 0 < h → h < h₀ → s - h ∈ Icc a b → s ∈ Icc a b → s + h ∈ Icc a b →
        ‖chordNormal γ s h -
            (principalNormal γ s - (h / 2 * frenetCurvature γ s) • curveTangent γ s)‖ ≤
          C * h ^ 2 := by
  obtain ⟨h₁, C_B, hh1, hCB, hbin⟩ := chordBinormal_expansion hγ hunit hJ hab hκ₀ hκ
  obtain ⟨h₂, C_T, hh2, hCT, hvert⟩ := chordUnitTangent_vertex_expansion hγ hunit hJ hab hκ₀ hκ
  obtain ⟨y₀, _, hy₀⟩ := isCompact_Icc.exists_isMaxOn ⟨a, left_mem_Icc.mpr hab⟩
    (chordBinormalCoeff2_regularity hγ hunit hJ hκ₀ hκ).1.continuousOn.norm
  let M_CB := ‖chordBinormalCoeff2 γ y₀‖
  have hMCB_nn : 0 ≤ M_CB := norm_nonneg _
  refine ⟨min (min h₁ h₂) 1, C_B + M_CB + C_T, lt_min (lt_min hh1 hh2) zero_lt_one,
    by positivity, ?_⟩
  intro s h hh_pos hh_lt hsm hs hsp
  have hb4 := (hbin hh_pos (hh_lt.trans_le ((min_le_left _ _).trans (min_le_left _ _)))
    hsm hs hsp).2
  have ht2 := hvert hh_pos (hh_lt.trans_le ((min_le_left _ _).trans (min_le_right _ _))) hs hsp
  have hκs_pos : 0 < frenetCurvature γ s := hκ₀.trans_le (hκ s hs)
  have hf := frenetFrame_at hunit (hJ hs) hκs_pos.ne'
  have hB2 := norm_sub_of_quad_bound hCB hh_pos (hh_lt.le.trans (min_le_right _ _)) (hy₀ hs) hb4
  rw [add_comm M_CB C_B] at hB2
  have hcross_ref : cross3 (curveBinormal γ s)
        (curveTangent γ s + (h / 2 * frenetCurvature γ s) • principalNormal γ s) =
      principalNormal γ s - (h / 2 * frenetCurvature γ s) • curveTangent γ s := by
    rw [cross3_add_right, cross3_smul_right, hf.cross3_b_t, hf.cross3_b_n, smul_neg, sub_eq_add_neg]
  rw [show chordNormal γ s h -
      (principalNormal γ s - (h / 2 * frenetCurvature γ s) • curveTangent γ s) =
    cross3 (chordBinormal γ s h - curveBinormal γ s) (chordUnitTangent γ s h) +
      cross3 (curveBinormal γ s) (chordUnitTangent γ s h -
        (curveTangent γ s + (h / 2 * frenetCurvature γ s) • principalNormal γ s)) by
    rw [chordNormal_def, ← hcross_ref, cross3_sub_left, cross3_sub_right]; module]
  have hn1 : ‖cross3 (chordBinormal γ s h - curveBinormal γ s) (chordUnitTangent γ s h)‖ ≤
      (C_B + M_CB) * h ^ 2 :=
    (norm_cross3_le _ _).trans ((mul_le_mul hB2 (norm_chordUnitTangent_le_one γ s h)
      (norm_nonneg _) (by positivity)).trans_eq (mul_one _))
  have hn2 : ‖cross3 (curveBinormal γ s) (chordUnitTangent γ s h -
        (curveTangent γ s + (h / 2 * frenetCurvature γ s) • principalNormal γ s))‖ ≤
      C_T * h ^ 2 :=
    (norm_cross3_le _ _).trans (by rw [hf.norm_b, one_mul]; exact ht2)
  exact ((norm_add_le _ _).trans (add_le_add hn1 hn2)).trans_eq (by ring)

end FrameAndTurningAngleExpansions

end Papers.arxiv_2609_00673
