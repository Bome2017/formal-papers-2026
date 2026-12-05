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

public import Papers.arxiv_2609_00673.SmoothTorsionExpansions
public import Papers.arxiv_2609_00673.FiniteStepAndPhase
public import PaperLib.Geometry.DifferentialGeometry.Lancret

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Smooth Conserved Vectors and Second-Order Smooth Consistency

Formalization of Section 3's smooth conserved-vector remark, the uniform-sampling chord polygon
bridge, and Section 5's smooth consistency results (`prop:smooth-consistency`,
`cor:axis-smooth-convergence`, `rem:axis-order`) for `arXiv:2609.00673`, together with a joint
non-vacuity witness on `InnerProductGeometry.circularHelix (4 / 5) (3 / 5)`.

## Main declarations

- Section 3 remark: `hasDerivAt_smoothConservedVector`, `deriv_smoothConservedVector`,
  `smoothConservedVector_eq_const_of_isGeneralizedHelixOn`.
- Sampling bridge: `uniformSamplePolygon`, `uniformSamplePolygon_generic_branch`.
- `\label{prop:smooth-consistency}`: `chordQuotient`, `chordQuotientDefect`,
  `chordQuotientNumCoeff3`, `chordQuotientCoeff2`, `chordQuotient_expansion_refined`,
  `chordQuotient_expansion`, `chordQuotientDefect_div_expansion`,
  `chordQuotientDefect_of_const_ratio`, `chordQuotientDefect_of_helix`.
- `\label{cor:axis-smooth-convergence}` & `\label{rem:axis-order}`: `localBinormalCoeff`,
  `localAxisVec`, `localHelicalDir`, `localCosAlpha`, `localAxisVec_general_expansion`,
  `localAxisVec_order_one_lower_bound`, `cor_axis_smooth_convergence`.
- Non-vacuity witness: `circularHelix_witness_unitSpeed`, `exists_smoothConsistency_helix_witness`.

-/

@[expose] public section

open Set Filter WithLp
open InnerProductGeometry (curveTangent principalNormal curveBinormal frenetCurvature
  frenetTorsion cross3 IsRightHandedFrame3 isRightHandedFrame3_frenetFrame
  isGeneralizedHelixOn_iff hasDerivAt_curveTangent hasDerivAt_principalNormal
  hasDerivAt_curveBinormal IsGeneralizedHelixOn circularHelix contDiff_circularHelix
  frenetCurvature_circularHelix frenetTorsion_circularHelix isGeneralizedHelixOn_circularHelix)
open scoped Topology Real RealInnerProductSpace

namespace Papers.arxiv_2609_00673

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

section PrivateHelpers

private lemma sc_deriv_ne_zero {γ : ℝ → ℝ³} {I : Set ℝ} {s : ℝ}
    (hunit : ∀ t ∈ I, ‖deriv γ t‖ = 1) (hs : s ∈ interior I) : deriv γ s ≠ 0 := by
  intro h0; have h1 := hunit s (interior_subset hs); rw [h0, norm_zero] at h1; norm_num at h1

private lemma sc_normalAccel_ne_zero {γ : ℝ → ℝ³} {s : ℝ} (hκ : frenetCurvature γ s ≠ 0) :
    InnerProductGeometry.curveNormalAccel γ s ≠ 0 :=
  (InnerProductGeometry.frenetCurvature_pos_iff.mp
    (lt_of_le_of_ne (InnerProductGeometry.frenetCurvature_nonneg γ s) hκ.symm)).2

private lemma sc_frenetFrame {γ : ℝ → ℝ³} {I : Set ℝ} {s : ℝ}
    (hunit : ∀ t ∈ I, ‖deriv γ t‖ = 1) (hs : s ∈ interior I) (hκ : frenetCurvature γ s ≠ 0) :
    IsRightHandedFrame3 (curveTangent γ s) (principalNormal γ s) (curveBinormal γ s) :=
  isRightHandedFrame3_frenetFrame (sc_deriv_ne_zero hunit hs) (sc_normalAccel_ne_zero hκ)

private lemma sc_hasDerivAt_frenet {γ : ℝ → ℝ³} {I : Set ℝ} {s : ℝ}
    (hγ : ContDiffOn ℝ 6 γ I) (hunit : ∀ t ∈ I, ‖deriv γ t‖ = 1)
    (hs : s ∈ interior I) (hκ : frenetCurvature γ s ≠ 0) :
    HasDerivAt (curveTangent γ) (frenetCurvature γ s • principalNormal γ s) s ∧
      HasDerivAt (principalNormal γ)
        (-frenetCurvature γ s • curveTangent γ s + frenetTorsion γ s • curveBinormal γ s) s ∧
      HasDerivAt (curveBinormal γ) (-frenetTorsion γ s • principalNormal γ s) s := by
  have hγ3 := (contDiffAt_of_mem_interior hγ hs).of_le (by norm_num : (3 : WithTop ℕ∞) ≤ 6)
  have hreg := sc_deriv_ne_zero hunit hs; have hacc := sc_normalAccel_ne_zero hκ
  have hu := hunit s (interior_subset hs)
  exact ⟨by simpa [hu] using hasDerivAt_curveTangent (hγ3.of_le (by norm_num)) hreg,
    by simpa [hu, neg_smul] using hasDerivAt_principalNormal hγ3 hreg hacc,
    by simpa [hu, neg_smul] using hasDerivAt_curveBinormal hγ3 hreg hacc⟩

private lemma sc_eq_of_hasDerivAt_zero_Icc {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} {a b : ℝ} (hf : ∀ t ∈ Icc a b, HasDerivAt f 0 t)
    {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ Icc a b) (ht₂ : t₂ ∈ Icc a b) : f t₁ = f t₂ := by
  wlog hle : t₁ ≤ t₂; · exact (this hf ht₂ ht₁ (le_of_not_ge hle)).symm
  rcases eq_or_lt_of_le hle with rfl | hlt; · rfl
  refine (convex_Icc _ _).is_const_of_fderivWithin_eq_zero
    (fun r hr ↦ (hf r (Icc_subset_Icc ht₁.1 ht₂.2 hr)).differentiableAt.differentiableWithinAt)
    (fun r hr ↦ by rw [((hf r (Icc_subset_Icc ht₁.1 ht₂.2 hr)).hasFDerivAt.hasFDerivWithinAt
      ).fderivWithin (uniqueDiffOn_Icc hlt r hr)]; ext; simp)
    (left_mem_Icc.mpr hlt.le) (right_mem_Icc.mpr hlt.le)

private lemma sc_mem_cell4 {a b s h : ℝ} (hh : 0 < h) (hsm : s - h ∈ Icc a b)
    (hs2 : s + 2 * h ∈ Icc a b) : s ∈ Icc a b ∧ s + h / 2 ∈ Icc a b ∧ s + h ∈ Icc a b := by
  refine ⟨?_, ?_, ?_⟩ <;> exact ⟨by linarith [hsm.1], by linarith [hs2.2]⟩

private lemma sc_mem_cell5 {a b s h : ℝ} (hh : 0 < h) (hsm : s - h ∈ Icc a b)
    (hs3 : s + 3 * h ∈ Icc a b) : s ∈ Icc a b ∧ s + h / 2 ∈ Icc a b ∧ s + h ∈ Icc a b ∧
      s + 3 * h / 2 ∈ Icc a b ∧ s + 2 * h ∈ Icc a b := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> exact ⟨by linarith [hsm.1], by linarith [hs3.2]⟩

private lemma sc_shift_cell3 {a b s h : ℝ} (hs : s ∈ Icc a b) (hs2 : s + 2 * h ∈ Icc a b) :
    (s + h) - h ∈ Icc a b ∧ (s + h) + h ∈ Icc a b :=
  ⟨by simpa [add_sub_cancel_right] using hs, by simpa [two_mul, add_assoc] using hs2⟩

private lemma sc_shift_cell4 {a b s h : ℝ} (hs : s ∈ Icc a b) (hs3 : s + 3 * h ∈ Icc a b) :
    (s + h) - h ∈ Icc a b ∧ (s + h) + 2 * h ∈ Icc a b :=
  ⟨by simpa [add_sub_cancel_right] using hs, by simpa [show s + h + 2 * h = s + 3 * h by ring]
    using hs3⟩

private lemma sc_mem_grid {a b s₀ h : ℝ} {n m : ℕ} (hh : 0 ≤ h) (hs0 : s₀ ∈ Icc a b)
    (hsn : s₀ + (n : ℝ) * h ∈ Icc a b) (hm : m ≤ n) : s₀ + (m : ℝ) * h ∈ Icc a b :=
  ⟨by nlinarith [(Nat.cast_le.mpr hm : (m : ℝ) ≤ n), hs0.1],
   by nlinarith [(Nat.cast_le.mpr hm : (m : ℝ) ≤ n), hsn.2]⟩

private lemma sc_uniform_norm_bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} {a b : ℝ} {n : WithTop ℕ∞} (hab : a ≤ b)
    (hf : ContDiffOn ℝ n f (Icc a b)) : ∃ M : ℝ, 0 ≤ M ∧ ∀ y ∈ Icc a b, ‖f y‖ ≤ M := by
  obtain ⟨y₀, _, hy₀⟩ := isCompact_Icc.exists_isMaxOn ⟨a, left_mem_Icc.mpr hab⟩ hf.continuousOn.norm
  exact ⟨‖f y₀‖, norm_nonneg _, fun _ hy ↦ hy₀ hy⟩

private lemma sc_uniform_abs_bound {f : ℝ → ℝ} {a b : ℝ} {n : WithTop ℕ∞} (hab : a ≤ b)
    (hf : ContDiffOn ℝ n f (Icc a b)) : ∃ M : ℝ, 0 ≤ M ∧ ∀ y ∈ Icc a b, |f y| ≤ M := by
  simpa [Real.norm_eq_abs] using sc_uniform_norm_bound hab hf

private lemma sc_pow_le {h : ℝ} {m k : ℕ} (hh0 : 0 ≤ h) (hh1 : h ≤ 1) (hk : k ≤ m) :
    h ^ m ≤ h ^ k := pow_le_pow_of_le_one hh0 hh1 hk

private lemma sc_abs_pow_mul_le {h a M : ℝ} {k : ℕ} (hh : 0 ≤ h) (ha : |a| ≤ M) :
    |h ^ k * a| ≤ M * h ^ k := by
  rw [abs_mul, abs_of_nonneg (pow_nonneg hh k)]
  exact (mul_le_mul_of_nonneg_left ha (pow_nonneg hh k)).trans_eq (mul_comm _ _)

private lemma sc_abs_pow_le (m k : ℕ) {h a M : ℝ} (hh0 : 0 ≤ h) (hh1 : h ≤ 1) (hk : k ≤ m)
    (ha : |a| ≤ M) : |h ^ m * a| ≤ M * h ^ k :=
  (sc_abs_pow_mul_le hh0 ha).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hh0 hh1 hk) ((abs_nonneg _).trans ha))

private lemma sc_abs_add_mul {a b A B x : ℝ} (ha : |a| ≤ A * x) (hb : |b| ≤ B * x) :
    |a + b| ≤ (A + B) * x :=
  ((abs_add_le a b).trans (add_le_add ha hb)).trans_eq (add_mul A B x).symm

private lemma sc_abs_sub_mul {a b A B x : ℝ} (ha : |a| ≤ A * x) (hb : |b| ≤ B * x) :
    |a - b| ≤ (A + B) * x :=
  ((abs_sub a b).trans (add_le_add ha hb)).trans_eq (add_mul A B x).symm

private lemma sc_norm_add_mul {E : Type*} [SeminormedAddCommGroup E] {a b : E} {A B x : ℝ}
    (ha : ‖a‖ ≤ A * x) (hb : ‖b‖ ≤ B * x) : ‖a + b‖ ≤ (A + B) * x :=
  ((norm_add_le a b).trans (add_le_add ha hb)).trans_eq (add_mul A B x).symm

private lemma sc_norm_sub_mul {E : Type*} [SeminormedAddCommGroup E] {a b : E} {A B x : ℝ}
    (ha : ‖a‖ ≤ A * x) (hb : ‖b‖ ≤ B * x) : ‖a - b‖ ≤ (A + B) * x :=
  ((norm_sub_le a b).trans (add_le_add ha hb)).trans_eq (add_mul A B x).symm

private lemma sc_abs_of_sub_le {a b B C h : ℝ} {k : ℕ} (hh0 : 0 ≤ h) (hh1 : h ≤ 1) (hC : 0 ≤ C)
    (hab : |a - b| ≤ C * h ^ k) (hb : |b| ≤ B) : |a| ≤ B + C := by
  have h2 := hab.trans ((mul_le_mul_of_nonneg_left (pow_le_one₀ hh0 hh1) hC).trans_eq (mul_one _))
  rw [show a = b + (a - b) by ring]; exact (abs_add_le _ _).trans (add_le_add hb h2)

private lemma sc_half_sq_mul_le {h τ M : ℝ} (hM : |τ| ≤ M) :
    |h ^ 2 / 2 * τ ^ 2| ≤ (M ^ 2 / 2) * h ^ 2 := by
  rw [abs_of_nonneg (by positivity)]
  exact (mul_le_mul_of_nonneg_left (sq_le_sq' (abs_le.mp hM).1 (abs_le.mp hM).2)
    (by positivity)).trans_eq (by ring)

private lemma sc_lip_pow_sub_le {f : ℝ → ℝ} {a b h M : ℝ} {L : NNReal} (k : ℕ)
    (hh : 0 ≤ h) (hL : LipschitzOnWith L f (Icc a b)) {x y : ℝ}
    (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) (hxy : |x - y| ≤ M * h) :
    |h ^ k * (f x - f y)| ≤ ((L : ℝ) * M) * h ^ (k + 1) := by
  have hd : |f x - f y| ≤ (L : ℝ) * M * h := by
    have := hL.dist_le_mul x hx y hy; rw [Real.dist_eq, Real.dist_eq] at this
    exact this.trans ((mul_le_mul_of_nonneg_left hxy L.coe_nonneg).trans_eq (by ring))
  exact (sc_abs_pow_mul_le hh hd).trans_eq (by ring)

private lemma sc_half_abs_le {h c M : ℝ} (hh0 : 0 < h) (hc : |c| ≤ M) :
    |h / 2 * c| ≤ (M / 2) * h := by
  rw [abs_mul, abs_of_pos (half_pos hh0)]
  exact (mul_le_mul_of_nonneg_left hc (half_pos hh0).le).trans_eq (by ring)

private lemma sc_half_mul_le {h c M : ℝ} (hh0 : 0 < h) (hh1 : h ≤ 1) (hc : |c| ≤ M) :
    |(h / 2) * c| ≤ M / 2 :=
  (sc_half_abs_le hh0 hc).trans (mul_le_of_le_one_right (by linarith [abs_nonneg c]) hh1)

private lemma sc_taylor1_bound {f : ℝ → ℝ} {a b m d M₂ : ℝ}
    (hf : ∀ y ∈ Icc a b, ContDiffAt ℝ 2 f y) (hm : m ∈ Icc a b) (hx : m + d ∈ Icc a b)
    (hM2 : ∀ y ∈ Icc a b, ‖iteratedDeriv 2 f y‖ ≤ M₂) :
    |f (m + d) - (f m + d * deriv f m)| ≤ M₂ * |d| ^ 2 := by
  have ht := uniform_taylor_remainder_bound (n := 1) hf hm hx hM2
  have hsum : ∑ k ∈ Finset.range 2, ((Nat.factorial k : ℝ)⁻¹ * d ^ k) • iteratedDeriv k f m =
      f m + d * deriv f m := by simp [Finset.sum_range_succ, iteratedDeriv_zero, iteratedDeriv_one]
  rw [add_sub_cancel_left, hsum] at ht; simpa [Real.norm_eq_abs, sq_abs] using ht

private lemma sc_taylor2_half_bound {f : ℝ → ℝ} {a b m h σ M₃ : ℝ}
    (hf : ∀ y ∈ Icc a b, ContDiffAt ℝ 3 f y) (hm : m ∈ Icc a b)
    (hx : m + σ * (h / 2) ∈ Icc a b) (hM3 : ∀ y ∈ Icc a b, ‖iteratedDeriv 3 f y‖ ≤ M₃)
    (hh : 0 ≤ h) (hσ : |σ| = 1) :
    |f (m + σ * (h / 2)) - (f m + (σ * h / 2) * deriv f m +
      (h ^ 2 / 8) * iteratedDeriv 2 f m)| ≤ (M₃ / 16) * h ^ 3 := by
  have ht := uniform_taylor_remainder_bound (n := 2) hf hm hx hM3
  have hσ2 : σ ^ 2 = 1 := by nlinarith [sq_abs σ]
  have hsum : ∑ k ∈ Finset.range 3, ((Nat.factorial k : ℝ)⁻¹ * (σ * (h / 2)) ^ k) •
      iteratedDeriv k f m = f m + (σ * h / 2) * deriv f m + (h ^ 2 / 8) * iteratedDeriv 2 f m := by
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      Nat.factorial_zero, Nat.factorial_one, Nat.factorial_two, Nat.cast_one, Nat.cast_ofNat,
      pow_zero, pow_one, inv_one, one_mul, iteratedDeriv_zero, iteratedDeriv_one, smul_eq_mul]
    rw [show (2 : ℝ)⁻¹ * (σ * (h / 2)) ^ 2 = σ ^ 2 * (h ^ 2 / 8) by ring, hσ2]; ring
  rw [add_sub_cancel_left, hsum, Real.norm_eq_abs, abs_mul, hσ, one_mul,
    abs_of_nonneg (div_nonneg hh zero_le_two)] at ht
  exact ht.trans_eq (by norm_num [Nat.factorial]; ring)

private lemma sc_normInv_sub_le {Q W : ℝ³} (hW : 1 ≤ ‖W‖) (hQW : ‖Q - W‖ ≤ 1 / 2) :
    Q ≠ 0 ∧ |‖Q‖⁻¹ - ‖W‖⁻¹| ≤ 2 * ‖Q - W‖ ∧ ‖‖Q‖⁻¹ • Q - ‖W‖⁻¹ • W‖ ≤ 4 * ‖Q - W‖ := by
  have hdiff : |‖W‖ - ‖Q‖| ≤ ‖Q - W‖ := abs_sub_comm ‖W‖ ‖Q‖ ▸ abs_norm_sub_norm_le Q W
  have hQ_ge : 1 / 2 ≤ ‖Q‖ := by linarith [(abs_le.mp hdiff).2]
  have hQ_pos : 0 < ‖Q‖ := by linarith
  have hW_pos : 0 < ‖W‖ := by linarith
  have ht1 : ‖(‖Q‖⁻¹ - ‖W‖⁻¹) • W‖ ≤ 2 * ‖Q - W‖ := by
    rw [norm_smul, Real.norm_eq_abs, show ‖Q‖⁻¹ - ‖W‖⁻¹ = (‖W‖ - ‖Q‖) / (‖Q‖ * ‖W‖) by
      field_simp [hQ_pos.ne', hW_pos.ne'], abs_div, abs_of_pos (mul_pos hQ_pos hW_pos),
      show |‖W‖ - ‖Q‖| / (‖Q‖ * ‖W‖) * ‖W‖ = |‖W‖ - ‖Q‖| / ‖Q‖ by field_simp [hW_pos.ne']]
    exact (div_le_div₀ (norm_nonneg _) hdiff (by norm_num) hQ_ge).trans_eq (by ring)
  have hinv : |‖Q‖⁻¹ - ‖W‖⁻¹| ≤ 2 * ‖Q - W‖ := (le_mul_of_one_le_right (abs_nonneg _) hW).trans
    (by simpa [norm_smul, Real.norm_eq_abs] using ht1)
  have ht2 : ‖‖Q‖⁻¹ • (Q - W)‖ ≤ 2 * ‖Q - W‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hQ_pos]
    exact mul_le_mul_of_nonneg_right (inv_le_of_inv_le₀ (by norm_num) (by linarith)) (norm_nonneg _)
  refine ⟨norm_ne_zero_iff.mp hQ_pos.ne', hinv, ?_⟩
  rw [show ‖Q‖⁻¹ • Q - ‖W‖⁻¹ • W = (‖Q‖⁻¹ - ‖W‖⁻¹) • W + ‖Q‖⁻¹ • (Q - W) by
    rw [sub_smul, smul_sub]; module]
  exact (norm_add_le _ _).trans (by linarith)

end PrivateHelpers

section SmoothConservedVector

/-- **Section 3 Remark (smooth conserved vector derivative)**: for a unit-speed $C^6$ curve on $I$
at an interior point $s \in \mathrm{int}(I)$ with $\kappa(s) \neq 0$ and $\tau(s) \neq 0$,
$\frac{d}{ds}\bigl(T + \frac{\kappa}{\tau}B\bigr) = \bigl(\frac{\kappa}{\tau}\bigr)' B$. -/
theorem hasDerivAt_smoothConservedVector {γ : ℝ → ℝ³} {I : Set ℝ} {s : ℝ}
    (hγ : ContDiffOn ℝ 6 γ I) (hunit : ∀ t ∈ I, ‖deriv γ t‖ = 1)
    (hs : s ∈ interior I) (hκ : frenetCurvature γ s ≠ 0) (hτ : frenetTorsion γ s ≠ 0) :
    HasDerivAt
      (fun t ↦ curveTangent γ t + (frenetCurvature γ t / frenetTorsion γ t) • curveBinormal γ t)
      (deriv (fun t ↦ frenetCurvature γ t / frenetTorsion γ t) s • curveBinormal γ s) s := by
  have hρ_cd : ContDiffAt ℝ 1 (fun t ↦ frenetCurvature γ t / frenetTorsion γ t) s :=
    ((contDiffAt_frenetCurvature hγ hunit hs hκ).of_le (by norm_num)).div
      ((contDiffAt_frenetTorsion hγ hunit hs hκ).of_le (by norm_num)) hτ
  obtain ⟨hT_d, _, hB_d⟩ := sc_hasDerivAt_frenet hγ hunit hs hκ
  refine (hT_d.add ((hρ_cd.differentiableAt one_ne_zero).hasDerivAt.smul hB_d)).congr_deriv ?_
  rw [smul_smul, mul_neg, div_mul_cancel₀ _ hτ, neg_smul]; abel

/-- Derivative form of `hasDerivAt_smoothConservedVector`. -/
theorem deriv_smoothConservedVector {γ : ℝ → ℝ³} {I : Set ℝ} {s : ℝ}
    (hγ : ContDiffOn ℝ 6 γ I) (hunit : ∀ t ∈ I, ‖deriv γ t‖ = 1)
    (hs : s ∈ interior I) (hκ : frenetCurvature γ s ≠ 0) (hτ : frenetTorsion γ s ≠ 0) :
    deriv (fun t ↦ curveTangent γ t +
        (frenetCurvature γ t / frenetTorsion γ t) • curveBinormal γ t) s =
      deriv (fun t ↦ frenetCurvature γ t / frenetTorsion γ t) s • curveBinormal γ s :=
  (hasDerivAt_smoothConservedVector hγ hunit hs hκ hτ).deriv

private lemma helix_dir_frame_relations_at {γ : ℝ → ℝ³} {I : Set ℝ} {a' b' t : ℝ}
    (hγ : ContDiffOn ℝ 6 γ I) (hunit : ∀ r ∈ I, ‖deriv γ r‖ = 1)
    (hJ' : Ioo a' b' ⊆ interior I) (ht : t ∈ Ioo a' b') (hκ : frenetCurvature γ t ≠ 0)
    {U' : ℝ³} {c' : ℝ} (hc' : ∀ r ∈ Ioo a' b', ⟪curveTangent γ r, U'⟫ = c') :
    ⟪principalNormal γ t, U'⟫ = 0 ∧
      frenetTorsion γ t * ⟪curveBinormal γ t, U'⟫ = frenetCurvature γ t * c' ∧
      HasDerivAt (fun r ↦ ⟪curveBinormal γ r, U'⟫) 0 t := by
  have hev_N : (fun r ↦ ⟪principalNormal γ r, U'⟫) =ᶠ[nhds t] fun _ ↦ (0 : ℝ) := by
    filter_upwards [isOpen_Ioo.mem_nhds ht,
      (contDiffAt_frenetCurvature hγ hunit (hJ' ht) hκ).continuousAt.eventually_ne hκ] with r hr hκr
    have hin : HasDerivAt (fun q ↦ ⟪curveTangent γ q, U'⟫)
        (frenetCurvature γ r * ⟪principalNormal γ r, U'⟫) r := by
      simpa [real_inner_smul_left] using
        (sc_hasDerivAt_frenet hγ hunit (hJ' hr) hκr).1.inner ℝ (hasDerivAt_const r U')
    exact (mul_eq_zero.mp (hin.unique ((hasDerivAt_const r c').congr_of_eventuallyEq
      (Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hr) hc')))).resolve_left hκr
  have hNt := hev_N.eq_of_nhds
  obtain ⟨_, hN_d, hB_d⟩ := sc_hasDerivAt_frenet hγ hunit (hJ' ht) hκ
  have hrel : frenetTorsion γ t * ⟪curveBinormal γ t, U'⟫ = frenetCurvature γ t * c' := by
    have hin : HasDerivAt (fun q ↦ ⟪principalNormal γ q, U'⟫) (-frenetCurvature γ t *
        ⟪curveTangent γ t, U'⟫ + frenetTorsion γ t * ⟪curveBinormal γ t, U'⟫) t := by
      simpa [inner_add_left, real_inner_smul_left, neg_mul] using
        hN_d.inner ℝ (hasDerivAt_const t U')
    have h0 := hin.unique ((hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq hev_N)
    rw [hc' t ht] at h0; linarith
  exact ⟨hNt, hrel, by simpa [real_inner_smul_left, hNt] using hB_d.inner ℝ (hasDerivAt_const t U')⟩

private lemma sc_eq_const_Icc_of_Ioo {E : Type*} [TopologicalSpace E] [T2Space E]
    {f : ℝ → E} {a b : ℝ} {c : E} (hab : a < b) (hf : ContinuousOn f (Icc a b))
    (hIoo : ∀ t ∈ Ioo a b, f t = c) {t : ℝ} (ht : t ∈ Icc a b) : f t = c := by
  have : (𝓝[Ioo a b] t).NeBot :=
    mem_closure_iff_nhdsWithin_neBot.mp ((closure_Ioo hab.ne).symm ▸ ht)
  exact tendsto_nhds_unique ((hf t ht).mono Ioo_subset_Icc_self).tendsto
    (tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun _ hr ↦ (hIoo _ hr).symm))

private lemma helix_dir_const_expansion {γ : ℝ → ℝ³} {I : Set ℝ} {a b : ℝ}
    (hγ : ContDiffOn ℝ 6 γ I) (hunit : ∀ t ∈ I, ‖deriv γ t‖ = 1)
    (hJ : Icc a b ⊆ interior I) (hab : a < b)
    (hκne : ∀ t ∈ Icc a b, frenetCurvature γ t ≠ 0)
    (hτne : ∀ t ∈ Icc a b, frenetTorsion γ t ≠ 0)
    {U' : ℝ³} {c' : ℝ} (hU' : ‖U'‖ = 1) (hc' : ∀ t ∈ Icc a b, ⟪curveTangent γ t, U'⟫ = c') :
    c' ≠ 0 ∧ ⟪curveBinormal γ a, U'⟫ ≠ 0 ∧
      (∀ t ∈ Icc a b, frenetCurvature γ t / frenetTorsion γ t = ⟪curveBinormal γ a, U'⟫ / c') ∧
      (∀ t ∈ Icc a b,
        U' = c' • (curveTangent γ t + (⟪curveBinormal γ a, U'⟫ / c') • curveBinormal γ t)) := by
  let t₀ : ℝ := (a + b) / 2
  have ht₀_oo : t₀ ∈ Ioo a b := ⟨by dsimp [t₀]; linarith, by dsimp [t₀]; linarith⟩
  have ht₀ : t₀ ∈ Icc a b := Ioo_subset_Icc_self ht₀_oo
  have hJoo : Ioo a b ⊆ interior I := Ioo_subset_Icc_self.trans hJ
  have hc'oo : ∀ r ∈ Ioo a b, ⟪curveTangent γ r, U'⟫ = c' :=
    fun r hr ↦ hc' r (Ioo_subset_Icc_self hr)
  have hκ_cont : ContinuousOn (frenetCurvature γ) (Icc a b) := fun t ht ↦
    (contDiffAt_frenetCurvature hγ hunit (hJ ht) (hκne t ht)).continuousAt.continuousWithinAt
  have hN_cont : ContinuousOn (principalNormal γ) (Icc a b) := fun t ht ↦
    (contDiffAt_principalNormal hγ hunit (hJ ht) (hκne t ht)).continuousAt.continuousWithinAt
  have hB_cont : ContinuousOn (curveBinormal γ) (Icc a b) := fun t ht ↦
    (contDiffAt_curveBinormal hγ hunit (hJ ht) (hκne t ht)).continuousAt.continuousWithinAt
  have hτ_cont : ContinuousOn (frenetTorsion γ) (Icc a b) := fun t ht ↦
    (contDiffAt_frenetTorsion hγ hunit (hJ ht) (hκne t ht)).continuousAt.continuousWithinAt
  have hB_oo : ∀ t ∈ Ioo a b, ⟪curveBinormal γ t, U'⟫ = ⟪curveBinormal γ t₀, U'⟫ := fun t ht ↦ by
    refine sc_eq_of_hasDerivAt_zero_Icc (f := fun r ↦ ⟪curveBinormal γ r, U'⟫)
      (a := min t t₀) (b := max t t₀) (fun r hr ↦ ?_)
      (⟨min_le_left _ _, le_max_left _ _⟩) (⟨min_le_right _ _, le_max_right _ _⟩)
    have hr_oo : r ∈ Ioo a b := ⟨lt_of_lt_of_le (lt_min ht.1 ht₀_oo.1) hr.1,
      lt_of_le_of_lt hr.2 (max_lt ht.2 ht₀_oo.2)⟩
    exact (helix_dir_frame_relations_at hγ hunit hJoo hr_oo
      (hκne r (Ioo_subset_Icc_self hr_oo)) hc'oo).2.2
  have hB_const : ∀ t ∈ Icc a b, ⟪curveBinormal γ t, U'⟫ = ⟪curveBinormal γ t₀, U'⟫ :=
    fun t ht ↦ sc_eq_const_Icc_of_Ioo hab (hB_cont.inner continuousOn_const) hB_oo ht
  have hBa_eq : ⟪curveBinormal γ a, U'⟫ = ⟪curveBinormal γ t₀, U'⟫ :=
    hB_const a (left_mem_Icc.mpr hab.le)
  have hN_zero : ∀ t ∈ Icc a b, ⟪principalNormal γ t, U'⟫ = 0 := fun t ht ↦
    sc_eq_const_Icc_of_Ioo hab (hN_cont.inner continuousOn_const) (fun r hr ↦
      (helix_dir_frame_relations_at hγ hunit hJoo hr
        (hκne r (Ioo_subset_Icc_self hr)) hc'oo).1) ht
  have hrel_t₀ := helix_dir_frame_relations_at hγ hunit hJoo ht₀_oo (hκne t₀ ht₀) hc'oo
  have hc'_ne : c' ≠ 0 := fun hz ↦ by
    have hBt₀ := (mul_eq_zero.mp (by simpa [hz] using hrel_t₀.2.1)).resolve_left (hτne t₀ ht₀)
    have hexp := (sc_frenetFrame hunit (hJ ht₀) (hκne t₀ ht₀)).eq_inner_smul_add U'
    simp only [hc' t₀ ht₀, hz, hrel_t₀.1, hBt₀, zero_smul, add_zero] at hexp
    rw [hexp, norm_zero] at hU'; norm_num at hU'
  have hrel_eq : ∀ t ∈ Icc a b,
      frenetTorsion γ t * ⟪curveBinormal γ t, U'⟫ - frenetCurvature γ t * c' = 0 := fun t ht ↦
    sc_eq_const_Icc_of_Ioo hab ((hτ_cont.mul (hB_cont.inner continuousOn_const)).sub
      (hκ_cont.mul continuousOn_const)) (fun r hr ↦ sub_eq_zero.mpr
        (helix_dir_frame_relations_at hγ hunit hJoo hr
          (hκne r (Ioo_subset_Icc_self hr)) hc'oo).2.1) ht
  refine ⟨hc'_ne, fun hz ↦ mul_ne_zero (hκne t₀ ht₀) hc'_ne (by
      rw [hBa_eq] at hz; simpa [hz] using hrel_t₀.2.1.symm),
    fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · have hrt := sub_eq_zero.mp (hrel_eq t ht)
    rw [hB_const t ht, ← hBa_eq] at hrt; field_simp [hτne t ht, hc'_ne]; linarith
  · have hexp := (sc_frenetFrame hunit (hJ ht) (hκne t ht)).eq_inner_smul_add U'
    rw [hc' t ht, hN_zero t ht, hB_const t ht, ← hBa_eq, zero_smul, add_zero] at hexp
    nth_rw 1 [hexp]; rw [smul_add, smul_smul, mul_div_cancel₀ _ hc'_ne]

/-- **Section 3 Remark (smooth conserved vector on a generalized helix)**: on a nondegenerate
compact subinterval `Icc a b ⊆ interior I` (`a < b`) with `κ ≥ κ₀ > 0`, `|τ| ≥ τ₀ > 0`, and
`IsGeneralizedHelixOn γ (Icc a b)`, `κ / τ` is a nonzero constant `ρ₀` on `Icc a b`, and there is a
unique positively oriented unit helical direction `U` (`⟪T t, U⟫ = (√(1 + ρ₀ ^ 2))⁻¹ > 0`) such
that `T t + ρ₀ • B t = √(1 + ρ₀ ^ 2) • U` for every `t ∈ Icc a b`. -/
theorem smoothConservedVector_eq_const_of_isGeneralizedHelixOn
    {γ : ℝ → ℝ³} {I : Set ℝ} {a b κ₀ τ₀ : ℝ}
    (hγ : ContDiffOn ℝ 6 γ I) (hunit : ∀ t ∈ I, ‖deriv γ t‖ = 1)
    (hJ : Icc a b ⊆ interior I) (hab : a < b)
    (hκ₀ : 0 < κ₀) (hκ : ∀ s ∈ Icc a b, κ₀ ≤ frenetCurvature γ s)
    (hτ₀ : 0 < τ₀) (hτ : ∀ s ∈ Icc a b, τ₀ ≤ |frenetTorsion γ s|)
    (hhel : IsGeneralizedHelixOn γ (Icc a b)) :
    ∃ (ρ₀ : ℝ) (U : ℝ³),
      ρ₀ ≠ 0 ∧ ‖U‖ = 1 ∧ 0 < (√(1 + ρ₀ ^ 2))⁻¹ ∧
        (∀ t ∈ Icc a b, frenetCurvature γ t / frenetTorsion γ t = ρ₀) ∧
        (∀ t ∈ Icc a b, ⟪curveTangent γ t, U⟫ = (√(1 + ρ₀ ^ 2))⁻¹) ∧
        (∀ t ∈ Icc a b, curveTangent γ t + ρ₀ • curveBinormal γ t = √(1 + ρ₀ ^ 2) • U) ∧
        ∀ {U' : ℝ³} {c' : ℝ}, ‖U'‖ = 1 → (∀ t ∈ Icc a b, ⟪curveTangent γ t, U'⟫ = c') →
          c' ≠ 0 ∧ (0 < c' → U' = U) ∧ (U' = U ∨ U' = -U) := by
  obtain ⟨U₀, hU₀, c₀, hc₀⟩ := isGeneralizedHelixOn_iff.mp hhel
  have hκne : ∀ t ∈ Icc a b, frenetCurvature γ t ≠ 0 := fun t ht ↦ (hκ₀.trans_le (hκ t ht)).ne'
  have hτne : ∀ t ∈ Icc a b, frenetTorsion γ t ≠ 0 := fun t ht ↦ abs_pos.mp (hτ₀.trans_le (hτ t ht))
  have ha : a ∈ Icc a b := left_mem_Icc.mpr hab.le
  obtain ⟨hc₀_ne, hBa_ne, hratio₀, hU₀_vec⟩ :=
    helix_dir_const_expansion hγ hunit hJ hab hκne hτne hU₀ hc₀
  let ρ₀ := ⟪curveBinormal γ a, U₀⟫ / c₀
  let sgn : ℝ := if 0 < c₀ then 1 else -1; let U := sgn • U₀; let c := sgn * c₀
  have hc_pos : 0 < c := by dsimp only [c, sgn]; split_ifs with h <;>
    first | linarith | linarith [lt_of_le_of_ne (not_lt.mp h) hc₀_ne]
  have hU_norm : ‖U‖ = 1 := by dsimp only [U, sgn]; split_ifs <;> simp [hU₀]
  have hc_Icc : ∀ t ∈ Icc a b, ⟪curveTangent γ t, U⟫ = c :=
    fun t ht ↦ by dsimp only [U, c]; rw [real_inner_smul_right, hc₀ t ht]
  have hU_vec' : ∀ t ∈ Icc a b, U = c • (curveTangent γ t + ρ₀ • curveBinormal γ t) :=
    fun t ht ↦ by dsimp only [U, c]; rw [mul_smul]; exact congrArg (sgn • ·) (hU₀_vec t ht)
  have hs_pos : 0 < √(1 + ρ₀ ^ 2) := Real.sqrt_pos.mpr (by positivity)
  have hc_eq : c = (√(1 + ρ₀ ^ 2))⁻¹ := by
    have hf := sc_frenetFrame hunit (hJ ha) (hκne a ha)
    have hnsq : ‖curveTangent γ a + ρ₀ • curveBinormal γ a‖ ^ 2 = 1 + ρ₀ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq]
      simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
        hf.inner_t_t, hf.inner_t_b, hf.inner_b_t, hf.inner_b_b]; ring
    have h1 : ‖U‖ = c * √(1 + ρ₀ ^ 2) := by
      rw [hU_vec' a ha, norm_smul, Real.norm_eq_abs, abs_of_pos hc_pos,
        ← Real.sqrt_sq (norm_nonneg _), hnsq]
    rw [hU_norm] at h1; field_simp [hs_pos.ne']; linarith
  have hW_eq : ∀ t ∈ Icc a b, curveTangent γ t + ρ₀ • curveBinormal γ t = √(1 + ρ₀ ^ 2) • U :=
    fun t ht ↦ by rw [hU_vec' t ht, hc_eq, smul_smul, mul_inv_cancel₀ hs_pos.ne', one_smul]
  refine ⟨ρ₀, U, div_ne_zero hBa_ne hc₀_ne, hU_norm, hc_eq ▸ hc_pos, hratio₀,
    fun t ht ↦ hc_eq ▸ hc_Icc t ht, hW_eq, ?_⟩
  intro U' c' hU' hc'
  obtain ⟨hc'_ne, _, hratio', hU'_vec⟩ :=
    helix_dir_const_expansion hγ hunit hJ hab hκne hτne hU' hc'
  have hU'_eq : U' = (c' * √(1 + ρ₀ ^ 2)) • U := by
    rw [hU'_vec a ha, ← hratio' a ha, hratio₀ a ha, hW_eq a ha, smul_smul]
  have hcsq : c' * √(1 + ρ₀ ^ 2) = 1 ∨ c' * √(1 + ρ₀ ^ 2) = -1 := by
    have hnorm : ‖(c' * √(1 + ρ₀ ^ 2)) • U‖ = 1 := hU'_eq ▸ hU'
    rw [norm_smul, hU_norm, mul_one, Real.norm_eq_abs] at hnorm; exact eq_or_eq_neg_of_abs_eq hnorm
  refine ⟨hc'_ne, fun hc'_pos ↦ ?_, hcsq.imp (fun h ↦ by rw [hU'_eq, h, one_smul])
    (fun h ↦ by rw [hU'_eq, h, neg_one_smul])⟩
  rw [hU'_eq, hcsq.resolve_right fun h ↦ by linarith [mul_pos hc'_pos hs_pos], one_smul]

end SmoothConservedVector

section UniformSampleAndQuotientDefs

/-- Uniform arclength sampling polygon $P_k = \gamma(s_0 + k h)$ for $k \in \mathrm{Fin}(n+1)$. -/
def uniformSamplePolygon (γ : ℝ → ℝ³) (s₀ h : ℝ) (n : ℕ) : Fin (n + 1) → ℝ³ :=
  fun k ↦ γ (s₀ + (k.1 : ℝ) * h)

/-- Definitional unfolding of `uniformSamplePolygon`. -/
lemma uniformSamplePolygon_def (γ : ℝ → ℝ³) (s₀ h : ℝ) (n : ℕ) :
    uniformSamplePolygon γ s₀ h n = fun k ↦ γ (s₀ + (k.1 : ℝ) * h) := rfl

/-- Evaluation formula for `uniformSamplePolygon`. -/
@[simp, grind =]
lemma uniformSamplePolygon_apply (γ : ℝ → ℝ³) (s₀ h : ℝ) (n : ℕ) (k : Fin (n + 1)) :
    uniformSamplePolygon γ s₀ h n k = γ (s₀ + (k.1 : ℝ) * h) := rfl

/-- Finite-step quotient $q_i^h = (x_i^h + x_{i+1}^h \cos \phi_i^h) / \sin \phi_i^h$. -/
noncomputable def chordQuotient (γ : ℝ → ℝ³) (s h : ℝ) : ℝ := (chordTurningTanHalf γ s h +
  chordTurningTanHalf γ (s + h) h * Real.cos (chordTorsionAngle γ s h)) /
  Real.sin (chordTorsionAngle γ s h)

/-- Definitional unfolding of `chordQuotient`. -/
lemma chordQuotient_def (γ : ℝ → ℝ³) (s h : ℝ) : chordQuotient γ s h =
    (chordTurningTanHalf γ s h + chordTurningTanHalf γ (s + h) h *
      Real.cos (chordTorsionAngle γ s h)) / Real.sin (chordTorsionAngle γ s h) := rfl

/-- Finite-step quotient defect $D_i^h = q_{i+1}^h - q_i^h$. -/
noncomputable def chordQuotientDefect (γ : ℝ → ℝ³) (s h : ℝ) : ℝ :=
  chordQuotient γ (s + h) h - chordQuotient γ s h

/-- Definitional unfolding of `chordQuotientDefect`. -/
lemma chordQuotientDefect_def (γ : ℝ → ℝ³) (s h : ℝ) :
    chordQuotientDefect γ s h = chordQuotient γ (s + h) h - chordQuotient γ s h := rfl

/-- Explicit $O(h^3)$ numerator coefficient $K = \kappa'' / 8 + 2 A_x - \kappa \tau^2 / 4$. -/
noncomputable def chordQuotientNumCoeff3 (γ : ℝ → ℝ³) (m : ℝ) : ℝ :=
  iteratedDeriv 2 (frenetCurvature γ) m / 8 + 2 * chordHalfTanCoeff3 γ m -
    frenetCurvature γ m * frenetTorsion γ m ^ 2 / 4

/-- Definitional unfolding of `chordQuotientNumCoeff3`. -/
lemma chordQuotientNumCoeff3_def (γ : ℝ → ℝ³) (m : ℝ) : chordQuotientNumCoeff3 γ m =
    iteratedDeriv 2 (frenetCurvature γ) m / 8 + 2 * chordHalfTanCoeff3 γ m -
      frenetCurvature γ m * frenetTorsion γ m ^ 2 / 4 := rfl

/-- Explicit $O(h^2)$ quotient coefficient $S = K / \tau - \kappa L / \tau^2$. -/
noncomputable def chordQuotientCoeff2 (γ : ℝ → ℝ³) (m : ℝ) : ℝ :=
  chordQuotientNumCoeff3 γ m / frenetTorsion γ m -
    frenetCurvature γ m * chordSinPhiCoeff3 γ m / frenetTorsion γ m ^ 2

/-- Definitional unfolding of `chordQuotientCoeff2`. -/
lemma chordQuotientCoeff2_def (γ : ℝ → ℝ³) (m : ℝ) : chordQuotientCoeff2 γ m =
    chordQuotientNumCoeff3 γ m / frenetTorsion γ m -
      frenetCurvature γ m * chordSinPhiCoeff3 γ m / frenetTorsion γ m ^ 2 := rfl

/-- Local binormal coefficient $\widehat{y}_i^h =
(x_{i+1}^h + x_i^h \cos \phi_i^h) / \sin \phi_i^h$. -/
noncomputable def localBinormalCoeff (γ : ℝ → ℝ³) (s h : ℝ) : ℝ :=
  (chordTurningTanHalf γ (s + h) h + chordTurningTanHalf γ s h *
    Real.cos (chordTorsionAngle γ s h)) / Real.sin (chordTorsionAngle γ s h)

/-- Definitional unfolding of `localBinormalCoeff`. -/
lemma localBinormalCoeff_def (γ : ℝ → ℝ³) (s h : ℝ) : localBinormalCoeff γ s h =
    (chordTurningTanHalf γ (s + h) h + chordTurningTanHalf γ s h *
      Real.cos (chordTorsionAngle γ s h)) / Real.sin (chordTorsionAngle γ s h) := rfl

/-- Local axis vector $\widehat{Q}_i^h = T_i^h - x_i^h N_i^h + \widehat{y}_i^h B_i^h$. -/
noncomputable def localAxisVec (γ : ℝ → ℝ³) (s h : ℝ) : ℝ³ :=
  chordUnitTangent γ s h - chordTurningTanHalf γ s h • chordNormal γ s h +
    localBinormalCoeff γ s h • chordBinormal γ s h

/-- Definitional unfolding of `localAxisVec`. -/
lemma localAxisVec_def (γ : ℝ → ℝ³) (s h : ℝ) : localAxisVec γ s h = chordUnitTangent γ s h -
    chordTurningTanHalf γ s h • chordNormal γ s h +
    localBinormalCoeff γ s h • chordBinormal γ s h := rfl

/-- Local reconstructed unit helical direction
$\widehat{U}_i^h = \widehat{Q}_i^h / \|\widehat{Q}_i^h\|$. -/
noncomputable def localHelicalDir (γ : ℝ → ℝ³) (s h : ℝ) : ℝ³ :=
  ‖localAxisVec γ s h‖⁻¹ • localAxisVec γ s h

/-- Definitional unfolding of `localHelicalDir`. -/
lemma localHelicalDir_def (γ : ℝ → ℝ³) (s h : ℝ) :
    localHelicalDir γ s h = ‖localAxisVec γ s h‖⁻¹ • localAxisVec γ s h := rfl

/-- Local reconstructed cosine $\cos \widehat{\alpha}_i^h = 1 / \|\widehat{Q}_i^h\|$. -/
noncomputable def localCosAlpha (γ : ℝ → ℝ³) (s h : ℝ) : ℝ := (‖localAxisVec γ s h‖)⁻¹

/-- Definitional unfolding of `localCosAlpha`. -/
lemma localCosAlpha_def (γ : ℝ → ℝ³) (s h : ℝ) :
    localCosAlpha γ s h = (‖localAxisVec γ s h‖)⁻¹ := rfl

end UniformSampleAndQuotientDefs

section UniformSampleBridge

private lemma sample_prev_shift (s₀ h : ℝ) (m : ℕ) :
    (s₀ + ((m : ℝ) + 1) * h) - h = s₀ + (m : ℝ) * h := by ring

private lemma sample_succ_shift (s₀ h : ℝ) (m : ℕ) :
    (s₀ + ((m : ℝ) + 1) * h) + h = s₀ + (((m : ℝ) + 1) + 1) * h := by ring

/-- Edge vector of `uniformSamplePolygon γ s₀ h n` at edge `k`. -/
theorem edgeVec_uniformSamplePolygon (γ : ℝ → ℝ³) (s₀ h : ℝ) (n : ℕ) (k : Fin n) :
    edgeVec (uniformSamplePolygon γ s₀ h n) k =
      γ ((s₀ + (k.1 : ℝ) * h) + h) - γ (s₀ + (k.1 : ℝ) * h) := by
  rw [edgeVec_def, uniformSamplePolygon_apply, uniformSamplePolygon_apply]
  simp only [Fin.val_succ, Fin.val_castSucc, Nat.cast_add, Nat.cast_one]; ring_nf

/-- Unit edge tangent of `uniformSamplePolygon γ s₀ h n` equals `chordUnitTangent`. -/
theorem unitEdgeTangent_uniformSamplePolygon (γ : ℝ → ℝ³) (s₀ h : ℝ) (n : ℕ) (k : Fin n) :
    unitEdgeTangent (uniformSamplePolygon γ s₀ h n) k =
      chordUnitTangent γ (s₀ + (k.1 : ℝ) * h) h := by
  rw [unitEdgeTangent_def, edgeLength_def, edgeVec_uniformSamplePolygon, chordUnitTangent_def]

/-- Turning angle of `uniformSamplePolygon γ s₀ h n` in terms of `chordUnitTangent`. -/
theorem turningAngle_uniformSamplePolygon (γ : ℝ → ℝ³) (s₀ h : ℝ) (n : ℕ) (i : Fin (n - 1)) :
    turningAngle (uniformSamplePolygon γ s₀ h n) i =
      Real.arccos ⟪chordUnitTangent γ ((s₀ + ((i.1 : ℝ) + 1) * h) - h) h,
        chordUnitTangent γ (s₀ + ((i.1 : ℝ) + 1) * h) h⟫ := by
  rw [turningAngle_def, unitEdgeTangent_uniformSamplePolygon, unitEdgeTangent_uniformSamplePolygon,
    prevEdgeIdx_val, currEdgeIdx_val, Nat.cast_add, Nat.cast_one, sample_prev_shift]

/-- Half-turning-angle tangent of `uniformSamplePolygon` equals `chordTurningTanHalf`. -/
theorem halfTurningTan_uniformSamplePolygon (γ : ℝ → ℝ³) (s₀ h : ℝ) (n : ℕ) (i : Fin (n - 1)) :
    halfTurningTan (uniformSamplePolygon γ s₀ h n) i =
      chordTurningTanHalf γ (s₀ + ((i.1 : ℝ) + 1) * h) h := by
  rw [halfTurningTan_def, turningAngle_uniformSamplePolygon, chordTurningTanHalf_def]

/-- Discrete binormal of `uniformSamplePolygon` equals `chordBinormal`. -/
theorem discreteBinormal_uniformSamplePolygon (γ : ℝ → ℝ³) (s₀ h : ℝ) (n : ℕ) (i : Fin (n - 1)) :
    discreteBinormal (uniformSamplePolygon γ s₀ h n) i =
      chordBinormal γ (s₀ + ((i.1 : ℝ) + 1) * h) h := by
  rw [discreteBinormal_def, chordBinormal_def, unitEdgeTangent_uniformSamplePolygon,
    unitEdgeTangent_uniformSamplePolygon, prevEdgeIdx_val, currEdgeIdx_val, Nat.cast_add,
    Nat.cast_one, sample_prev_shift]

/-- Discrete normal of `uniformSamplePolygon` equals `chordNormal`. -/
theorem discreteNormal_uniformSamplePolygon (γ : ℝ → ℝ³) (s₀ h : ℝ) (n : ℕ) (i : Fin (n - 1)) :
    discreteNormal (uniformSamplePolygon γ s₀ h n) i =
      chordNormal γ (s₀ + ((i.1 : ℝ) + 1) * h) h := by
  rw [discreteNormal_def, chordNormal_def, discreteBinormal_uniformSamplePolygon,
    unitEdgeTangent_uniformSamplePolygon, currEdgeIdx_val, Nat.cast_add, Nat.cast_one]

/-- Signed torsion angle of `uniformSamplePolygon` equals `chordTorsionAngle`. -/
theorem torsionAngle_uniformSamplePolygon (γ : ℝ → ℝ³) (s₀ h : ℝ) (n : ℕ) (j : Fin (n - 2)) :
    torsionAngle (uniformSamplePolygon γ s₀ h n) j =
      chordTorsionAngle γ (s₀ + ((j.1 : ℝ) + 1) * h) h := by
  rw [torsionAngle_def, chordTorsionAngle_def, discreteBinormal_uniformSamplePolygon,
    discreteBinormal_uniformSamplePolygon, discreteNormal_uniformSamplePolygon,
    currFrameIdx_val, prevFrameIdx_val, Nat.cast_add, Nat.cast_one, sample_succ_shift]

/-- Left finite-step quotient of `uniformSamplePolygon` equals `chordQuotient`. -/
theorem finiteStepLeftQuotient_uniformSamplePolygon (γ : ℝ → ℝ³) (s₀ h : ℝ) (n : ℕ)
    (j : Fin (n - 2)) :
    let P := uniformSamplePolygon γ s₀ h n
    finiteStepLeftQuotient (halfTurningTan P) (torsionAngle P) j =
      chordQuotient γ (s₀ + ((j.1 : ℝ) + 1) * h) h := by
  intro P; rw [finiteStepLeftQuotient_def, chordQuotient_def, halfTurningTan_uniformSamplePolygon,
    halfTurningTan_uniformSamplePolygon, torsionAngle_uniformSamplePolygon, prevFrameIdx_val,
    currFrameIdx_val, Nat.cast_add, Nat.cast_one, sample_succ_shift]

/-- Right finite-step quotient of `uniformSamplePolygon` equals `localBinormalCoeff`. -/
theorem finiteStepRightQuotient_uniformSamplePolygon (γ : ℝ → ℝ³) (s₀ h : ℝ) (n : ℕ)
    (j : Fin (n - 2)) :
    let P := uniformSamplePolygon γ s₀ h n
    finiteStepRightQuotient (halfTurningTan P) (torsionAngle P) j =
      localBinormalCoeff γ (s₀ + ((j.1 : ℝ) + 1) * h) h := by
  intro P; rw [finiteStepRightQuotient_def, localBinormalCoeff_def,
    halfTurningTan_uniformSamplePolygon, halfTurningTan_uniformSamplePolygon,
    torsionAngle_uniformSamplePolygon, prevFrameIdx_val, currFrameIdx_val, Nat.cast_add,
    Nat.cast_one, sample_succ_shift]

/-- Consecutive finite-step quotient difference on `uniformSamplePolygon` equals
`chordQuotientDefect`. -/
theorem finiteStepDefect_uniformSamplePolygon (γ : ℝ → ℝ³) (s₀ h : ℝ) (n : ℕ) (k : Fin (n - 3)) :
    let P := uniformSamplePolygon γ s₀ h n
    finiteStepLeftQuotient (halfTurningTan P) (torsionAngle P) (rightTorsionIdx k) -
        finiteStepLeftQuotient (halfTurningTan P) (torsionAngle P) (leftTorsionIdx k) =
      chordQuotientDefect γ (s₀ + ((k.1 : ℝ) + 1) * h) h := by
  intro P; rw [chordQuotientDefect_def, finiteStepLeftQuotient_uniformSamplePolygon,
    finiteStepLeftQuotient_uniformSamplePolygon, rightTorsionIdx_val, leftTorsionIdx_val,
    Nat.cast_add, Nat.cast_one, sample_succ_shift]

/-- **Generic-branch bridge (`prop:smooth-consistency`)**: for $0 < h < h_0$, any uniform
arclength sample polygon $P_k = \gamma(s_0 + k h)$ in $[a, b] \subset \mathrm{int}(I)$ with
$\kappa \ge \kappa_0 > 0$ and $|\tau| \ge \tau_0 > 0$ lies on the generic Frenet branch
($\theta_i \in (0, \pi)$, $\phi_j \in (-\pi, \pi) \setminus \{0\}$) and identifies every discrete
Frenet invariant and finite-step quotient with its chordal counterpart. -/
theorem uniformSamplePolygon_generic_branch {γ : ℝ → ℝ³} {I : Set ℝ} {a b κ₀ τ₀ : ℝ}
    (hγ : ContDiffOn ℝ 6 γ I) (hunit : ∀ t ∈ I, ‖deriv γ t‖ = 1)
    (hJ : Icc a b ⊆ interior I) (hab : a ≤ b) (hκ₀ : 0 < κ₀)
    (hκ : ∀ s ∈ Icc a b, κ₀ ≤ frenetCurvature γ s) (hτ₀ : 0 < τ₀)
    (hτ : ∀ s ∈ Icc a b, τ₀ ≤ |frenetTorsion γ s|) :
    ∃ h₀ : ℝ, 0 < h₀ ∧
      ∀ ⦃s₀ h : ℝ⦄ ⦃n : ℕ⦄, 0 < h → h < h₀ → s₀ ∈ Icc a b → s₀ + (n : ℝ) * h ∈ Icc a b →
        let P := uniformSamplePolygon γ s₀ h n
        HasNonzeroEdges P ∧ IsFrenetPolygonalCurve P ∧
          (∀ k : Fin n, unitEdgeTangent P k = chordUnitTangent γ (s₀ + (k.1 : ℝ) * h) h) ∧
          (∀ i : Fin (n - 1),
            turningAngle P i ∈ Set.Ioo 0 π ∧
              halfTurningTan P i = chordTurningTanHalf γ (s₀ + ((i.1 : ℝ) + 1) * h) h ∧
              discreteBinormal P i = chordBinormal γ (s₀ + ((i.1 : ℝ) + 1) * h) h ∧
              discreteNormal P i = chordNormal γ (s₀ + ((i.1 : ℝ) + 1) * h) h) ∧
          (∀ j : Fin (n - 2),
            torsionAngle P j ∈ Set.Ioo (-π) π \ {0} ∧
              torsionAngle P j = chordTorsionAngle γ (s₀ + ((j.1 : ℝ) + 1) * h) h ∧
              finiteStepLeftQuotient (halfTurningTan P) (torsionAngle P) j =
                chordQuotient γ (s₀ + ((j.1 : ℝ) + 1) * h) h ∧
              finiteStepRightQuotient (halfTurningTan P) (torsionAngle P) j =
                localBinormalCoeff γ (s₀ + ((j.1 : ℝ) + 1) * h) h) ∧
          (∀ k : Fin (n - 3),
            finiteStepLeftQuotient (halfTurningTan P) (torsionAngle P) (rightTorsionIdx k) -
                finiteStepLeftQuotient (halfTurningTan P) (torsionAngle P) (leftTorsionIdx k) =
              chordQuotientDefect γ (s₀ + ((k.1 : ℝ) + 1) * h) h) := by
  obtain ⟨h₁, C_T, hh1, hCT, hvert⟩ := chordUnitTangent_vertex_expansion hγ hunit hJ hab hκ₀ hκ
  obtain ⟨h₂, _, hh2, _, htan⟩ := chordTurningTanHalf_expansion_refined hγ hunit hJ hab hκ₀ hκ
  obtain ⟨h₃, hh3, htor⟩ :=
    chordTorsionAngle_ne_zero_ne_pi_of_torsion_bound hγ hunit hJ hab hκ₀ hκ hτ₀ hτ
  obtain ⟨M_κ, _, hMκ⟩ :=
    sc_uniform_abs_bound hab (frenet_contDiffOn_of_unitSpeed hγ hunit hJ hκ₀ hκ).1
  let h_small := 1 / (2 * (M_κ / 2 + C_T) + 1)
  refine ⟨min (min h₁ h₂) (min h₃ (min 1 h_small)),
    lt_min (lt_min hh1 hh2) (lt_min hh3 (lt_min zero_lt_one (by positivity))), ?_⟩
  intro s₀ h n hh_pos hh_lt hs0 hsn P; simp only [lt_min_iff] at hh_lt
  obtain ⟨⟨hh_lt1, hh_lt2⟩, hh_lt3, hh_lt_one, hh_lt_s⟩ := hh_lt
  have hg : ∀ m ≤ n, s₀ + (m : ℝ) * h ∈ Icc a b := fun m hm ↦ sc_mem_grid hh_pos.le hs0 hsn hm
  have hnz : HasNonzeroEdges P := (hasNonzeroEdges_iff P).mpr fun k he0 ↦ by
    set t := s₀ + (k.1 : ℝ) * h; have hsk := hg k.1 k.2.le
    have hsk1 : t + h ∈ Icc a b := (by push_cast; ring : s₀ + ((k.1 + 1 : ℕ) : ℝ) * h = t + h) ▸
      hg (k.1 + 1) k.2
    have hf := sc_frenetFrame hunit (hJ hsk) (hκ₀.trans_le (hκ t hsk)).ne'
    have hmul : (C_T + M_κ / 2) * h ≤ 1 / 2 := (mul_le_mul_of_nonneg_left hh_lt_s.le
      (by positivity)).trans (by dsimp only [h_small]; rw [mul_one_div,
      div_le_div_iff₀ (by positivity) (by norm_num)]; linarith)
    have hdiff : ‖chordUnitTangent γ t h - curveTangent γ t‖ ≤ 1 / 2 := by
      rw [show chordUnitTangent γ t h - curveTangent γ t = (chordUnitTangent γ t h -
          (curveTangent γ t + (h / 2 * frenetCurvature γ t) • principalNormal γ t)) +
          (h / 2 * frenetCurvature γ t) • principalNormal γ t by module]
      refine (sc_norm_add_mul ((hvert hh_pos hh_lt1 hsk hsk1).trans (mul_le_mul_of_nonneg_left
        (by simpa using sc_pow_le hh_pos.le hh_lt_one.le (by omega : 1 ≤ 2)) hCT)) ?_).trans hmul
      rw [norm_smul, hf.norm_n, mul_one, Real.norm_eq_abs]; exact sc_half_abs_le hh_pos (hMκ t hsk)
    have h0 : chordUnitTangent γ t h = 0 := by
      rw [← unitEdgeTangent_uniformSamplePolygon, unitEdgeTangent_def, he0, smul_zero]
    rw [h0, zero_sub, norm_neg, hf.norm_t] at hdiff; norm_num at hdiff
  have hfren : IsFrenetPolygonalCurve P := ⟨hnz, fun i ↦ by
    let s := s₀ + ((i.1 : ℝ) + 1) * h
    have hcr := (htan hh_pos hh_lt2 ((by ring : s₀ + (i.1 : ℝ) * h = s - h) ▸ hg i.1 (by omega))
      ((by push_cast; ring : s₀ + ((i.1 + 1 : ℕ) : ℝ) * h = s) ▸ hg (i.1 + 1) (by omega))
      ((by push_cast; ring : s₀ + ((i.1 + 2 : ℕ) : ℝ) * h = s + h) ▸
        hg (i.1 + 2) (by omega))).2.2.2.2.1
    rwa [unitEdgeTangent_uniformSamplePolygon, unitEdgeTangent_uniformSamplePolygon,
      prevEdgeIdx_val, currEdgeIdx_val, Nat.cast_add, Nat.cast_one, ← sample_prev_shift s₀ h i.1]⟩
  refine ⟨hnz, hfren, unitEdgeTangent_uniformSamplePolygon γ s₀ h n, fun i ↦
    ⟨turningAngle_mem_Ioo hfren i, halfTurningTan_uniformSamplePolygon γ s₀ h n i,
      discreteBinormal_uniformSamplePolygon γ s₀ h n i,
      discreteNormal_uniformSamplePolygon γ s₀ h n i⟩, fun j ↦ ?_,
    finiteStepDefect_uniformSamplePolygon γ s₀ h n⟩
  let s := s₀ + ((j.1 : ℝ) + 1) * h
  have hnd := htor hh_pos hh_lt3 ((by ring : s₀ + (j.1 : ℝ) * h = s - h) ▸ hg j.1 (by omega))
    ((by push_cast; ring : s₀ + ((j.1 + 3 : ℕ) : ℝ) * h = s + 2 * h) ▸ hg (j.1 + 3) (by omega))
  have hteq := torsionAngle_uniformSamplePolygon γ s₀ h n j
  exact ⟨⟨hteq ▸ hnd.1, hteq ▸ hnd.2.1⟩, hteq,
    finiteStepLeftQuotient_uniformSamplePolygon γ s₀ h n j,
    finiteStepRightQuotient_uniformSamplePolygon γ s₀ h n j⟩

end UniformSampleBridge

section SmoothConsistencyProp

private lemma curvature_div_torsion_contDiffAt {γ : ℝ → ℝ³} {I : Set ℝ} {a b κ₀ τ₀ : ℝ}
    (hγ : ContDiffOn ℝ 6 γ I) (hunit : ∀ t ∈ I, ‖deriv γ t‖ = 1)
    (hJ : Icc a b ⊆ interior I) (hκ₀ : 0 < κ₀)
    (hκ : ∀ s ∈ Icc a b, κ₀ ≤ frenetCurvature γ s)
    (hτ₀ : 0 < τ₀) (hτ : ∀ s ∈ Icc a b, τ₀ ≤ |frenetTorsion γ s|) :
    ∀ s ∈ Icc a b, ContDiffAt ℝ 3 (fun t ↦ frenetCurvature γ t / frenetTorsion γ t) s := fun s hs ↦
  ((contDiffAt_frenetCurvature hγ hunit (hJ hs) (hκ₀.trans_le (hκ s hs)).ne').of_le
    (by norm_num : (3 : WithTop ℕ∞) ≤ 4)).div (contDiffAt_frenetTorsion hγ hunit (hJ hs)
    (hκ₀.trans_le (hκ s hs)).ne') (abs_pos.mp (hτ₀.trans_le (hτ s hs)))

private lemma chordQuotientCoeff2_regularity {γ : ℝ → ℝ³} {I : Set ℝ} {a b κ₀ τ₀ : ℝ}
    (hγ : ContDiffOn ℝ 6 γ I) (hunit : ∀ t ∈ I, ‖deriv γ t‖ = 1)
    (hJ : Icc a b ⊆ interior I) (hκ₀ : 0 < κ₀)
    (hκ : ∀ s ∈ Icc a b, κ₀ ≤ frenetCurvature γ s)
    (hτ₀ : 0 < τ₀) (hτ : ∀ s ∈ Icc a b, τ₀ ≤ |frenetTorsion γ s|) :
    ContDiffOn ℝ 1 (chordQuotientNumCoeff3 γ) (Icc a b) ∧
      ContDiffOn ℝ 1 (chordQuotientCoeff2 γ) (Icc a b) ∧
      ∃ L : NNReal, LipschitzOnWith L (chordQuotientCoeff2 γ) (Icc a b) := by
  let hfc := frenet_contDiffOn_of_unitSpeed hγ hunit hJ hκ₀ hκ
  have hAx_cd := (chordHalfTanCoeff3_lipschitzOnWith hγ hunit hJ hκ₀ hκ).1
  have hL_cd := (chordPhiCoeff3_regularity hγ hunit hJ hκ₀ hκ).1
  have hK : ContDiffOn ℝ 1 (chordQuotientNumCoeff3 γ) (Icc a b) := fun s hs ↦ by
    have hκ4 := contDiffAt_frenetCurvature hγ hunit (hJ hs) (hκ₀.trans_le (hκ s hs)).ne'
    have hτ3 := contDiffAt_frenetTorsion hγ hunit (hJ hs) (hκ₀.trans_le (hκ s hs)).ne'
    have hκ'' : ContDiffAt ℝ 1 (iteratedDeriv 2 (frenetCurvature γ)) s := by
      rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one]
      exact (hκ4.derivWithin (m := 2) (by norm_num)).derivWithin (m := 1) (by norm_num)
    exact (((hκ''.div_const 8).contDiffWithinAt (s := Icc a b)).add ((contDiffWithinAt_const
      (c := (2 : ℝ))).mul ((hAx_cd s hs).of_le (by norm_num)))).sub
      (((hκ4.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 4)).mul
        ((hτ3.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 3)).pow 2)).div_const 4).contDiffWithinAt
  have hS : ContDiffOn ℝ 1 (chordQuotientCoeff2 γ) (Icc a b) := fun s hs ↦ by
    have hτne : frenetTorsion γ s ≠ 0 := abs_pos.mp (hτ₀.trans_le (hτ s hs))
    exact ((hK s hs).div ((hfc.2.2.2 s hs).of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 3)) hτne).sub
      ((((hfc.1 s hs).of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 4)).mul (hL_cd s hs)).div
        (((hfc.2.2.2 s hs).of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 3)).pow 2)
        (pow_ne_zero 2 hτne))
  exact ⟨hK, hS, hS.exists_lipschitzOnWith (by norm_num) (convex_Icc a b) isCompact_Icc⟩

private lemma chordTurningTanHalf_midpoint_signed_expansion {γ : ℝ → ℝ³} {I : Set ℝ}
    {a b κ₀ : ℝ} (hγ : ContDiffOn ℝ 6 γ I) (hunit : ∀ t ∈ I, ‖deriv γ t‖ = 1)
    (hJ : Icc a b ⊆ interior I) (hab : a ≤ b) (hκ₀ : 0 < κ₀)
    (hκ : ∀ s ∈ Icc a b, κ₀ ≤ frenetCurvature γ s) :
    ∃ h₀ C : ℝ, 0 < h₀ ∧ 0 ≤ C ∧
      ∀ ⦃s h σ : ℝ⦄, 0 < h → h < h₀ → |σ| = 1 →
        s - h ∈ Icc a b → s + 2 * h ∈ Icc a b →
        let m := s + h / 2
        |chordTurningTanHalf γ (m + σ * (h / 2)) h -
            ((h / 2) * frenetCurvature γ m + (σ * h ^ 2 / 4) * deriv (frenetCurvature γ) m +
              h ^ 3 * (iteratedDeriv 2 (frenetCurvature γ) m / 16 +
                chordHalfTanCoeff3 γ m))| ≤ C * h ^ 4 := by
  obtain ⟨h₁, C_x, hh1, _, href⟩ := chordTurningTanHalf_expansion_refined hγ hunit hJ hab hκ₀ hκ
  have hκ3_mem : ∀ y ∈ Icc a b, ContDiffAt ℝ 3 (frenetCurvature γ) y := fun y hy ↦
    (contDiffAt_frenetCurvature hγ hunit (hJ hy) (hκ₀.trans_le (hκ y hy)).ne').of_le (by norm_num)
  obtain ⟨M_κ3, _, hMκ3⟩ := uniform_iteratedDeriv_bound hab hκ3_mem (k := 3) le_rfl
  obtain ⟨L_x, hLx⟩ := (chordHalfTanCoeff3_lipschitzOnWith hγ hunit hJ hκ₀ hκ).2
  refine ⟨h₁, C_x + M_κ3 / 32 + (L_x : ℝ) * (1 / 2), hh1, by positivity, ?_⟩
  intro s h σ hh_pos hh_lt hσ hsm hs2 m; obtain ⟨hs, hm, hsp⟩ := sc_mem_cell4 hh_pos hsm hs2
  have hσb : -1 ≤ σ ∧ σ ≤ 1 := abs_le.mp hσ.le
  have hpt : m + σ * (h / 2) ∈ Icc a b ∧ (m + σ * (h / 2)) - h ∈ Icc a b ∧
      (m + σ * (h / 2)) + h ∈ Icc a b := by
    dsimp only [m]; exact ⟨⟨by nlinarith [hsm.1], by nlinarith [hs2.2]⟩,
      ⟨by nlinarith [hsm.1], by nlinarith [hs2.2]⟩, ⟨by nlinarith [hsm.1], by nlinarith [hs2.2]⟩⟩
  have htay_sc : |(h / 2) * frenetCurvature γ (m + σ * (h / 2)) - ((h / 2) *
      frenetCurvature γ m + (σ * h ^ 2 / 4) * deriv (frenetCurvature γ) m +
      (h ^ 3 / 16) * iteratedDeriv 2 (frenetCurvature γ) m)| ≤ (M_κ3 / 32) * h ^ 4 := by
    rw [show (h / 2) * frenetCurvature γ (m + σ * (h / 2)) - ((h / 2) * frenetCurvature γ m +
        (σ * h ^ 2 / 4) * deriv (frenetCurvature γ) m + (h ^ 3 / 16) *
        iteratedDeriv 2 (frenetCurvature γ) m) = (h / 2) * (frenetCurvature γ (m + σ * (h / 2)) -
        (frenetCurvature γ m + (σ * h / 2) * deriv (frenetCurvature γ) m + (h ^ 2 / 8) *
        iteratedDeriv 2 (frenetCurvature γ) m)) by ring, abs_mul, abs_of_pos (half_pos hh_pos)]
    exact (mul_le_mul_of_nonneg_left (sc_taylor2_half_bound hκ3_mem hm hpt.1 hMκ3 hh_pos.le hσ)
      (by positivity)).trans_eq (by ring)
  have hlip := sc_lip_pow_sub_le 3 hh_pos.le hLx hpt.1 hm (M := 1 / 2) (by
    rw [add_sub_cancel_left, abs_mul, hσ, one_mul, abs_of_pos (half_pos hh_pos)]; ring_nf; rfl)
  rw [show chordTurningTanHalf γ (m + σ * (h / 2)) h - ((h / 2) * frenetCurvature γ m +
      (σ * h ^ 2 / 4) * deriv (frenetCurvature γ) m + h ^ 3 * (iteratedDeriv 2
      (frenetCurvature γ) m / 16 + chordHalfTanCoeff3 γ m)) = (chordTurningTanHalf γ
      (m + σ * (h / 2)) h - ((h / 2) * frenetCurvature γ (m + σ * (h / 2)) + h ^ 3 *
      chordHalfTanCoeff3 γ (m + σ * (h / 2)))) + ((h / 2) * frenetCurvature γ
      (m + σ * (h / 2)) - ((h / 2) * frenetCurvature γ m + (σ * h ^ 2 / 4) *
      deriv (frenetCurvature γ) m + (h ^ 3 / 16) * iteratedDeriv 2 (frenetCurvature γ) m)) +
    h ^ 3 * (chordHalfTanCoeff3 γ (m + σ * (h / 2)) - chordHalfTanCoeff3 γ m) by ring]
  exact sc_abs_add_mul
    (sc_abs_add_mul (href hh_pos hh_lt hpt.2.1 hpt.1 hpt.2.2).2.2.2.2.2 htay_sc) hlip

private lemma abs_div_expansion_o3 {N D κ τ K L h C_N C_D τ₀ M_κ M_K M_L : ℝ}
    (hh0 : 0 < h) (hh1 : h ≤ 1) (hτ₀ : 0 < τ₀) (hτ_ge : τ₀ ≤ |τ|)
    (hκ : |κ| ≤ M_κ) (hK : |K| ≤ M_K) (hL : |L| ≤ M_L) (hCN : 0 ≤ C_N) (hCD : 0 ≤ C_D)
    (hN : |N - (h * κ + h ^ 3 * K)| ≤ C_N * h ^ 4)
    (hD : |D - (h * τ + h ^ 3 * L)| ≤ C_D * h ^ 4) (hD_lo : τ₀ / 2 * h ≤ |D|) :
    |N / D - (κ / τ + h ^ 2 * (K / τ - κ * L / τ ^ 2))| ≤
      2 * (C_N + C_D * (M_κ / τ₀ + (M_K / τ₀ + M_κ * M_L / τ₀ ^ 2)) +
        M_L * (M_K / τ₀ + M_κ * M_L / τ₀ ^ 2)) / τ₀ * h ^ 3 := by
  have hMκ : 0 ≤ M_κ := (abs_nonneg _).trans hκ; have hMK : 0 ≤ M_K := (abs_nonneg _).trans hK
  have hML : 0 ≤ M_L := (abs_nonneg _).trans hL
  have hτ_ne : τ ≠ 0 := abs_pos.mp (hτ₀.trans_le hτ_ge)
  have hD_ne : D ≠ 0 := abs_pos.mp (lt_of_lt_of_le (mul_pos (half_pos hτ₀) hh0) hD_lo)
  set S := K / τ - κ * L / τ ^ 2; set M_S := M_K / τ₀ + M_κ * M_L / τ₀ ^ 2
  have hS_bd : |S| ≤ M_S := by
    refine (abs_sub _ _).trans (add_le_add (by rw [abs_div]; exact div_le_div₀ hMK hK hτ₀ hτ_ge) ?_)
    rw [abs_div, abs_mul, abs_sq]
    exact div_le_div₀ (by positivity) (mul_le_mul hκ hL (abs_nonneg _) hMκ) (sq_pos_of_pos hτ₀)
      (by rw [← sq_abs τ]; exact pow_le_pow_left₀ hτ₀.le hτ_ge 2)
  have hQ_bd : |κ / τ + h ^ 2 * S| ≤ M_κ / τ₀ + M_S := (abs_add_le _ _).trans (add_le_add
    (by rw [abs_div]; exact div_le_div₀ hMκ hκ hτ₀ hτ_ge)
    ((sc_abs_pow_le 2 0 hh0.le hh1 (by omega) hS_bd).trans_eq (by ring)))
  have hnum_bd : |N - D * (κ / τ + h ^ 2 * S)| ≤
      (C_N + C_D * (M_κ / τ₀ + M_S) + M_L * M_S) * h ^ 4 := by
    rw [show N - D * (κ / τ + h ^ 2 * S) = (N - (h * κ + h ^ 3 * K)) -
      (D - (h * τ + h ^ 3 * L)) * (κ / τ + h ^ 2 * S) - h ^ 5 * (L * S) by
      dsimp only [S]; field_simp [hτ_ne]; ring]
    refine sc_abs_sub_mul (sc_abs_sub_mul hN ?_) (sc_abs_pow_le 5 4 hh0.le hh1 (by omega)
      (by rw [abs_mul]; exact mul_le_mul hL hS_bd (abs_nonneg _) hML))
    rw [abs_mul]; exact (mul_le_mul hD hQ_bd (abs_nonneg _) (by positivity)).trans_eq (by ring)
  rw [show N / D - (κ / τ + h ^ 2 * S) = (N - D * (κ / τ + h ^ 2 * S)) / D by
    field_simp [hD_ne], abs_div]
  exact (div_le_div₀ (by positivity) hnum_bd (mul_pos (half_pos hτ₀) hh0) hD_lo).trans_eq
    (by field_simp [hh0.ne', hτ₀.ne'])

private lemma chordQuotient_num_expansion {γ : ℝ → ℝ³} {I : Set ℝ} {a b κ₀ : ℝ}
    (hγ : ContDiffOn ℝ 6 γ I) (hunit : ∀ t ∈ I, ‖deriv γ t‖ = 1)
    (hJ : Icc a b ⊆ interior I) (hab : a ≤ b) (hκ₀ : 0 < κ₀)
    (hκ : ∀ s ∈ Icc a b, κ₀ ≤ frenetCurvature γ s) :
    ∃ h₀ C : ℝ, 0 < h₀ ∧ 0 ≤ C ∧
      ∀ ⦃s h : ℝ⦄, 0 < h → h < h₀ → s - h ∈ Icc a b → s + 2 * h ∈ Icc a b →
        |(chordTurningTanHalf γ s h +
            chordTurningTanHalf γ (s + h) h * Real.cos (chordTorsionAngle γ s h)) -
            (h * frenetCurvature γ (s + h / 2) +
              h ^ 3 * chordQuotientNumCoeff3 γ (s + h / 2))| ≤ C * h ^ 4 := by
  let hfc := frenet_contDiffOn_of_unitSpeed hγ hunit hJ hκ₀ hκ
  obtain ⟨h₁, C_x, hh1, _, htan⟩ :=
    chordTurningTanHalf_midpoint_signed_expansion hγ hunit hJ hab hκ₀ hκ
  obtain ⟨h₂, C_c, hh2, _, hcos⟩ := cos_chordTorsionAngle_expansion hγ hunit hJ hab hκ₀ hκ
  obtain ⟨h₃, C_0, hh3, hC0, htan0⟩ := chordTurningTanHalf_expansion hγ hunit hJ hab hκ₀ hκ
  obtain ⟨L_κ, hLκ⟩ := (hfc.1.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 4)).exists_lipschitzOnWith
    (by norm_num) (convex_Icc a b) isCompact_Icc
  obtain ⟨M_κ, _, hMκ⟩ := sc_uniform_abs_bound hab hfc.1
  obtain ⟨M_τ, _, hMτ⟩ := sc_uniform_abs_bound hab hfc.2.2.2
  let R_xp := C_0 + (L_κ : ℝ) / 4; let M_xp := M_κ / 2 + R_xp
  refine ⟨min (min h₁ h₂) (min h₃ 1), 2 * C_x + M_xp * C_c + R_xp * (M_τ ^ 2 / 2),
    lt_min (lt_min hh1 hh2) (lt_min hh3 zero_lt_one), by positivity, ?_⟩
  intro s h hh_pos hh_lt hsm hs2; obtain ⟨hs, hm, hsp⟩ := sc_mem_cell4 hh_pos hsm hs2
  obtain ⟨hs_m, hs_p⟩ := sc_shift_cell3 hs hs2
  simp only [lt_min_iff] at hh_lt; obtain ⟨⟨hh_lt1, hh_lt2⟩, hh_lt3, hh_lt_one⟩ := hh_lt
  have hh_le1 := hh_lt_one.le
  have hxm_bd := htan hh_pos hh_lt1 (by norm_num : |(-1 : ℝ)| = 1) hsm hs2
  have hxp_bd := htan hh_pos hh_lt1 (by norm_num : |(1 : ℝ)| = 1) hsm hs2
  dsimp only at hxm_bd hxp_bd
  rw [show (s + h / 2) + -1 * (h / 2) = s by ring] at hxm_bd
  rw [show (s + h / 2) + 1 * (h / 2) = s + h by ring] at hxp_bd
  set m := s + h / 2; set κm := frenetCurvature γ m; set κ'm := deriv (frenetCurvature γ) m
  set c3 := iteratedDeriv 2 (frenetCurvature γ) m / 16 + chordHalfTanCoeff3 γ m
  set x0 := chordTurningTanHalf γ s h; set x1 := chordTurningTanHalf γ (s + h) h
  have hxp_sub : |x1 - (h / 2) * κm| ≤ R_xp * h ^ 2 := by
    have hdk : |(h / 2) * (frenetCurvature γ (s + h) - κm)| ≤ ((L_κ : ℝ) / 4) * h ^ 2 := by
      have hd := hLκ.dist_le_mul (s + h) hsp m hm
      rw [Real.dist_eq, Real.dist_eq, show s + h - m = h / 2 by dsimp [m]; ring,
        abs_of_pos (half_pos hh_pos)] at hd; rw [abs_mul, abs_of_pos (half_pos hh_pos)]
      exact (mul_le_mul_of_nonneg_left hd (half_pos hh_pos).le).trans_eq (by ring)
    rw [show x1 - (h / 2) * κm = (x1 - (h / 2) * frenetCurvature γ (s + h)) +
      (h / 2) * (frenetCurvature γ (s + h) - κm) by ring]
    exact sc_abs_add_mul ((htan0 hh_pos hh_lt3 hs_m hsp hs_p).trans
      (mul_le_mul_of_nonneg_left (sc_pow_le hh_pos.le hh_le1 (by omega : 2 ≤ 3)) hC0)) hdk
  have hxp_bd' : |x1| ≤ M_xp := sc_abs_of_sub_le hh_pos.le hh_le1 (by dsimp only [R_xp]; positivity)
    hxp_sub (sc_half_mul_le hh_pos hh_le1 (hMκ m hm))
  have ht3 : |x1 * (Real.cos (chordTorsionAngle γ s h) - (1 - h ^ 2 / 2 *
      frenetTorsion γ m ^ 2))| ≤ (M_xp * C_c) * h ^ 4 := by
    rw [abs_mul]; exact (mul_le_mul hxp_bd' (hcos hh_pos hh_lt2 hsm hs2) (abs_nonneg _)
      (by dsimp only [M_xp, R_xp]; positivity)).trans_eq (by ring)
  have ht4 : |(x1 - (h / 2) * κm) * (h ^ 2 / 2 * frenetTorsion γ m ^ 2)| ≤
      (R_xp * (M_τ ^ 2 / 2)) * h ^ 4 := by
    rw [abs_mul]; exact (mul_le_mul hxp_sub (sc_half_sq_mul_le (hMτ m hm)) (abs_nonneg _)
      (by dsimp only [R_xp]; positivity)).trans_eq (by ring)
  rw [show (x0 + x1 * Real.cos (chordTorsionAngle γ s h)) - (h * κm + h ^ 3 *
      chordQuotientNumCoeff3 γ m) = (x0 - ((h / 2) * κm + (-1 * h ^ 2 / 4) * κ'm +
      h ^ 3 * c3)) + (x1 - ((h / 2) * κm + (1 * h ^ 2 / 4) * κ'm + h ^ 3 * c3)) +
    x1 * (Real.cos (chordTorsionAngle γ s h) - (1 - h ^ 2 / 2 * frenetTorsion γ m ^ 2)) -
    (x1 - (h / 2) * κm) * (h ^ 2 / 2 * frenetTorsion γ m ^ 2) by
    rw [chordQuotientNumCoeff3_def]; dsimp only [κm, κ'm, c3]; ring]
  exact (sc_abs_sub_mul (sc_abs_add_mul (sc_abs_add_mul hxm_bd hxp_bd) ht3) ht4).trans_eq (by ring)

/-- **Proposition `prop:smooth-consistency` (Refined $O(h^3)$ quotient expansion and
nondegeneracy)**: uniformly on 4-point cells `[s - h, s + 2 * h] ⊆ Icc a b` for `0 < h < h₀`,
the chord turning and torsion angles lie in the generic Frenet branch (`θ ∈ (0, π)`,
`φ ∈ (-π, π) \ {0}`) and `q_i^h = (κ / τ)(s + h / 2) + h^2 S(s + h / 2) + O(h^3)`. -/
theorem chordQuotient_expansion_refined {γ : ℝ → ℝ³} {I : Set ℝ} {a b κ₀ τ₀ : ℝ}
    (hγ : ContDiffOn ℝ 6 γ I) (hunit : ∀ t ∈ I, ‖deriv γ t‖ = 1)
    (hJ : Icc a b ⊆ interior I) (hab : a ≤ b) (hκ₀ : 0 < κ₀)
    (hκ : ∀ s ∈ Icc a b, κ₀ ≤ frenetCurvature γ s) (hτ₀ : 0 < τ₀)
    (hτ : ∀ s ∈ Icc a b, τ₀ ≤ |frenetTorsion γ s|) :
    ∃ h₀ C : ℝ, 0 < h₀ ∧ 0 ≤ C ∧
      ∀ ⦃s h : ℝ⦄, 0 < h → h < h₀ → s - h ∈ Icc a b → s + 2 * h ∈ Icc a b →
        chordUnitTangent γ (s - h) h ≠ 0 ∧ chordUnitTangent γ s h ≠ 0 ∧
          chordUnitTangent γ (s + h) h ≠ 0 ∧
          cross3 (chordUnitTangent γ (s - h) h) (chordUnitTangent γ s h) ≠ 0 ∧
          cross3 (chordUnitTangent γ s h) (chordUnitTangent γ (s + h) h) ≠ 0 ∧
          Real.arccos ⟪chordUnitTangent γ (s - h) h, chordUnitTangent γ s h⟫ ∈ Set.Ioo 0 π ∧
          Real.arccos ⟪chordUnitTangent γ s h, chordUnitTangent γ (s + h) h⟫ ∈ Set.Ioo 0 π ∧
          chordTorsionAngle γ s h ∈ Set.Ioo (-π) π ∧
          chordTorsionAngle γ s h ≠ 0 ∧ Real.sin (chordTorsionAngle γ s h) ≠ 0 ∧
          |chordQuotient γ s h -
              (frenetCurvature γ (s + h / 2) / frenetTorsion γ (s + h / 2) +
                h ^ 2 * chordQuotientCoeff2 γ (s + h / 2))| ≤ C * h ^ 3 := by
  obtain ⟨h₁, C_N, hh1, hCN, hnum⟩ := chordQuotient_num_expansion hγ hunit hJ hab hκ₀ hκ
  obtain ⟨h₂, C_D, hh2, hCD, hsin⟩ := sin_chordTorsionAngle_expansion hγ hunit hJ hab hκ₀ hκ
  obtain ⟨h₃, hh3, htor⟩ :=
    chordTorsionAngle_ne_zero_ne_pi_of_torsion_bound hγ hunit hJ hab hκ₀ hκ hτ₀ hτ
  obtain ⟨h₄, _, hh4, _, htan⟩ := chordTurningTanHalf_expansion_refined hγ hunit hJ hab hκ₀ hκ
  obtain ⟨M_κ, _, hMκ⟩ :=
    sc_uniform_abs_bound hab (frenet_contDiffOn_of_unitSpeed hγ hunit hJ hκ₀ hκ).1
  obtain ⟨M_K, _, hMK⟩ := sc_uniform_abs_bound hab
    (chordQuotientCoeff2_regularity hγ hunit hJ hκ₀ hκ hτ₀ hτ).1
  obtain ⟨M_L, _, hML⟩ := sc_uniform_abs_bound hab (chordPhiCoeff3_regularity hγ hunit hJ hκ₀ hκ).1
  let M_S := M_K / τ₀ + M_κ * M_L / τ₀ ^ 2
  refine ⟨min (min h₁ h₂) (min (min h₃ h₄) 1), 2 * (C_N + C_D * (M_κ / τ₀ + M_S) + M_L * M_S) / τ₀,
    lt_min (lt_min hh1 hh2) (lt_min (lt_min hh3 hh4) zero_lt_one), by positivity, ?_⟩
  intro s h hh_pos hh_lt hsm hs2; obtain ⟨hs, hm, hsp⟩ := sc_mem_cell4 hh_pos hsm hs2
  obtain ⟨hs_m, hs_p⟩ := sc_shift_cell3 hs hs2
  simp only [lt_min_iff] at hh_lt; obtain ⟨⟨hh_lt1, hh_lt2⟩, ⟨hh_lt3, hh_lt4⟩, hh_lt_one⟩ := hh_lt
  have hs_nd := hsin hh_pos hh_lt2 hsm hs2; have ht_nd := htor hh_pos hh_lt3 hsm hs2
  have ha1 := htan hh_pos hh_lt4 hsm hs hsp
  have ha2 := htan hh_pos hh_lt4 hs_m hsp hs_p; rw [add_sub_cancel_right] at ha2
  refine ⟨hs_nd.1, hs_nd.2.1, hs_nd.2.2.1, hs_nd.2.2.2.1, hs_nd.2.2.2.2.1,
    ⟨Real.arccos_pos.mpr ha1.2.2.2.1, Real.arccos_lt_pi.mpr ha1.2.2.1⟩,
    ⟨Real.arccos_pos.mpr ha2.2.2.2.1, Real.arccos_lt_pi.mpr ha2.2.2.1⟩,
    ht_nd.1, ht_nd.2.1, ht_nd.2.2.2.1, ?_⟩
  rw [chordQuotient_def, chordQuotientCoeff2_def]
  exact abs_div_expansion_o3 hh_pos hh_lt_one.le hτ₀ (hτ _ hm) (hMκ _ hm) (hMK _ hm) (hML _ hm)
    hCN hCD (hnum hh_pos hh_lt1 hsm hs2) hs_nd.2.2.2.2.2 ht_nd.2.2.2.2

/-- **Proposition `prop:smooth-consistency` (Second-order quotient consistency)**:
$|q_i^h - (\kappa / \tau)(s + h / 2)| \le C h^2$ uniformly on 4-point cells `[s - h, s + 2 * h]`. -/
theorem chordQuotient_expansion {γ : ℝ → ℝ³} {I : Set ℝ} {a b κ₀ τ₀ : ℝ}
    (hγ : ContDiffOn ℝ 6 γ I) (hunit : ∀ t ∈ I, ‖deriv γ t‖ = 1)
    (hJ : Icc a b ⊆ interior I) (hab : a ≤ b) (hκ₀ : 0 < κ₀)
    (hκ : ∀ s ∈ Icc a b, κ₀ ≤ frenetCurvature γ s) (hτ₀ : 0 < τ₀)
    (hτ : ∀ s ∈ Icc a b, τ₀ ≤ |frenetTorsion γ s|) :
    ∃ h₀ C : ℝ, 0 < h₀ ∧ 0 ≤ C ∧
      ∀ ⦃s h : ℝ⦄, 0 < h → h < h₀ → s - h ∈ Icc a b → s + 2 * h ∈ Icc a b →
        |chordQuotient γ s h - frenetCurvature γ (s + h / 2) / frenetTorsion γ (s + h / 2)| ≤
          C * h ^ 2 := by
  obtain ⟨h₀, C₃, hh0, hC3, href⟩ := chordQuotient_expansion_refined hγ hunit hJ hab hκ₀ hκ hτ₀ hτ
  obtain ⟨M_S, _, hMS⟩ := sc_uniform_abs_bound hab
    (chordQuotientCoeff2_regularity hγ hunit hJ hκ₀ hκ hτ₀ hτ).2.1
  refine ⟨min h₀ 1, C₃ + M_S, lt_min hh0 zero_lt_one, by positivity, ?_⟩
  intro s h hh_pos hh_lt hsm hs2; obtain ⟨_, hm, _⟩ := sc_mem_cell4 hh_pos hsm hs2
  have hbd := (href hh_pos (hh_lt.trans_le (min_le_left _ _)) hsm hs2).2.2.2.2.2.2.2.2.2.2
  rw [show chordQuotient γ s h - frenetCurvature γ (s + h / 2) / frenetTorsion γ (s + h / 2) =
    (chordQuotient γ s h - (frenetCurvature γ (s + h / 2) / frenetTorsion γ (s + h / 2) +
      h ^ 2 * chordQuotientCoeff2 γ (s + h / 2))) + h ^ 2 * chordQuotientCoeff2 γ (s + h / 2) by
    ring]
  exact sc_abs_add_mul (hbd.trans (mul_le_mul_of_nonneg_left
    (sc_pow_le hh_pos.le (hh_lt.le.trans (min_le_right _ _)) (by omega : 2 ≤ 3)) hC3))
    (sc_abs_pow_mul_le hh_pos.le (hMS _ hm))

/-- **Proposition `prop:smooth-consistency` (First-order normalized defect expansion)**:
uniformly on 5-point cells `[s - h, s + 3 * h] ⊆ Icc a b`,
$|D_i^h / h - (\kappa / \tau)'(s + h / 2)| \le C h$. -/
theorem chordQuotientDefect_div_expansion {γ : ℝ → ℝ³} {I : Set ℝ} {a b κ₀ τ₀ : ℝ}
    (hγ : ContDiffOn ℝ 6 γ I) (hunit : ∀ t ∈ I, ‖deriv γ t‖ = 1)
    (hJ : Icc a b ⊆ interior I) (hab : a ≤ b) (hκ₀ : 0 < κ₀)
    (hκ : ∀ s ∈ Icc a b, κ₀ ≤ frenetCurvature γ s) (hτ₀ : 0 < τ₀)
    (hτ : ∀ s ∈ Icc a b, τ₀ ≤ |frenetTorsion γ s|) :
    ∃ h₀ C : ℝ, 0 < h₀ ∧ 0 ≤ C ∧
      ∀ ⦃s h : ℝ⦄, 0 < h → h < h₀ → s - h ∈ Icc a b → s + 3 * h ∈ Icc a b →
        |chordQuotientDefect γ s h / h -
            deriv (fun t ↦ frenetCurvature γ t / frenetTorsion γ t) (s + h / 2)| ≤ C * h := by
  obtain ⟨h₀, C_q, hh0, _, hq⟩ := chordQuotient_expansion hγ hunit hJ hab hκ₀ hκ hτ₀ hτ
  let ρ : ℝ → ℝ := fun t ↦ frenetCurvature γ t / frenetTorsion γ t
  have hρ_cd : ∀ y ∈ Icc a b, ContDiffAt ℝ 2 ρ y := fun y hy ↦
    (curvature_div_torsion_contDiffAt hγ hunit hJ hκ₀ hκ hτ₀ hτ y hy).of_le (by norm_num)
  obtain ⟨M_ρ2, _, hMρ2⟩ := uniform_iteratedDeriv_bound hab hρ_cd (k := 2) le_rfl
  refine ⟨h₀, C_q + C_q + M_ρ2, hh0, by positivity, ?_⟩
  intro s h hh_pos hh_lt hsm hs3; obtain ⟨hs, hm1, _, hm2, hs2⟩ := sc_mem_cell5 hh_pos hsm hs3
  obtain ⟨hs_m, hs_p⟩ := sc_shift_cell4 hs hs3
  have hq2 := hq hh_pos hh_lt hs_m hs_p; rw [show (s + h) + h / 2 = s + 3 * h / 2 by ring] at hq2
  have htay := sc_taylor1_bound (d := h) hρ_cd hm1
    (by simpa [show s + h / 2 + h = s + 3 * h / 2 by ring] using hm2) hMρ2
  rw [show (s + h / 2) + h = s + 3 * h / 2 by ring, abs_of_pos hh_pos] at htay
  have hdef : |chordQuotientDefect γ s h - h * deriv ρ (s + h / 2)| ≤
      (C_q + C_q + M_ρ2) * h ^ 2 := by
    rw [chordQuotientDefect_def, show (chordQuotient γ (s + h) h - chordQuotient γ s h) -
      h * deriv ρ (s + h / 2) = (chordQuotient γ (s + h) h - ρ (s + 3 * h / 2)) -
      (chordQuotient γ s h - ρ (s + h / 2)) + (ρ (s + 3 * h / 2) - (ρ (s + h / 2) +
      h * deriv ρ (s + h / 2))) by ring]
    exact sc_abs_add_mul (sc_abs_sub_mul hq2 (hq hh_pos hh_lt hsm hs2)) htay
  rw [show chordQuotientDefect γ s h / h - deriv ρ (s + h / 2) = (chordQuotientDefect γ s h -
    h * deriv ρ (s + h / 2)) / h by field_simp [hh_pos.ne'], abs_div, abs_of_pos hh_pos]
  exact (div_le_div_of_nonneg_right hdef hh_pos.le).trans_eq (by field_simp [hh_pos.ne'])

/-- **Proposition `prop:smooth-consistency` ($O(h^3)$ defect for constant $\kappa/\tau$)**:
if $\kappa / \tau = \rho_0$ is constant on `Icc a b`, then $|D_i^h| \le C h^3$ uniformly on
5-point cells `[s - h, s + 3 * h] ⊆ Icc a b`. -/
theorem chordQuotientDefect_of_const_ratio {γ : ℝ → ℝ³} {I : Set ℝ} {a b κ₀ τ₀ ρ₀ : ℝ}
    (hγ : ContDiffOn ℝ 6 γ I) (hunit : ∀ t ∈ I, ‖deriv γ t‖ = 1)
    (hJ : Icc a b ⊆ interior I) (hab : a ≤ b) (hκ₀ : 0 < κ₀)
    (hκ : ∀ s ∈ Icc a b, κ₀ ≤ frenetCurvature γ s) (hτ₀ : 0 < τ₀)
    (hτ : ∀ s ∈ Icc a b, τ₀ ≤ |frenetTorsion γ s|)
    (hconst : ∀ t ∈ Icc a b, frenetCurvature γ t / frenetTorsion γ t = ρ₀) :
    ∃ h₀ C : ℝ, 0 < h₀ ∧ 0 ≤ C ∧
      ∀ ⦃s h : ℝ⦄, 0 < h → h < h₀ → s - h ∈ Icc a b → s + 3 * h ∈ Icc a b →
        |chordQuotientDefect γ s h| ≤ C * h ^ 3 := by
  obtain ⟨h₀, C₃, hh0, _, href⟩ := chordQuotient_expansion_refined hγ hunit hJ hab hκ₀ hκ hτ₀ hτ
  obtain ⟨L_S, hLS⟩ := (chordQuotientCoeff2_regularity hγ hunit hJ hκ₀ hκ hτ₀ hτ).2.2
  refine ⟨h₀, C₃ + C₃ + (L_S : ℝ) * 1, hh0, by positivity, ?_⟩
  intro s h hh_pos hh_lt hsm hs3; obtain ⟨hs, hm1, _, hm2, hs2⟩ := sc_mem_cell5 hh_pos hsm hs3
  obtain ⟨hs_m, hs_p⟩ := sc_shift_cell4 hs hs3
  have hq1 := (href hh_pos hh_lt hsm hs2).2.2.2.2.2.2.2.2.2.2
  have hq2 := (href hh_pos hh_lt hs_m hs_p).2.2.2.2.2.2.2.2.2.2
  rw [show (s + h) + h / 2 = s + 3 * h / 2 by ring] at hq2
  rw [hconst _ hm1] at hq1; rw [hconst _ hm2] at hq2
  have hlip := sc_lip_pow_sub_le 2 hh_pos.le hLS hm2 hm1 (M := 1) (by
    rw [show (s + 3 * h / 2) - (s + h / 2) = h by ring, abs_of_pos hh_pos, one_mul])
  rw [chordQuotientDefect_def, show chordQuotient γ (s + h) h - chordQuotient γ s h =
    (chordQuotient γ (s + h) h - (ρ₀ + h ^ 2 * chordQuotientCoeff2 γ (s + 3 * h / 2))) -
    (chordQuotient γ s h - (ρ₀ + h ^ 2 * chordQuotientCoeff2 γ (s + h / 2))) + h ^ 2 *
    (chordQuotientCoeff2 γ (s + 3 * h / 2) - chordQuotientCoeff2 γ (s + h / 2)) by ring]
  exact sc_abs_add_mul (sc_abs_sub_mul hq2 hq1) hlip

/-- **Proposition `prop:smooth-consistency` ($O(h^3)$ defect for smooth generalized helices)**:
under `IsGeneralizedHelixOn γ (Icc a b)` on `Icc a b ⊆ interior I` (in particular whenever
`IsGeneralizedHelixOn γ I`), $|D_i^h| \le C h^3$ uniformly on 5-point cells
`[s - h, s + 3 * h] ⊆ Icc a b`. -/
theorem chordQuotientDefect_of_helix {γ : ℝ → ℝ³} {I : Set ℝ} {a b κ₀ τ₀ : ℝ}
    (hγ : ContDiffOn ℝ 6 γ I) (hunit : ∀ t ∈ I, ‖deriv γ t‖ = 1)
    (hJ : Icc a b ⊆ interior I) (hab : a ≤ b)
    (hκ₀ : 0 < κ₀) (hκ : ∀ s ∈ Icc a b, κ₀ ≤ frenetCurvature γ s)
    (hτ₀ : 0 < τ₀) (hτ : ∀ s ∈ Icc a b, τ₀ ≤ |frenetTorsion γ s|)
    (hhel : IsGeneralizedHelixOn γ (Icc a b)) :
    ∃ h₀ C : ℝ, 0 < h₀ ∧ 0 ≤ C ∧
      ∀ ⦃s h : ℝ⦄, 0 < h → h < h₀ → s - h ∈ Icc a b → s + 3 * h ∈ Icc a b →
        |chordQuotientDefect γ s h| ≤ C * h ^ 3 := by
  rcases eq_or_lt_of_le hab with rfl | hab_lt
  · exact ⟨1, 0, zero_lt_one, le_rfl, fun _ _ hh _ hsm hs3 ↦ by linarith [hsm.1, hs3.2]⟩
  · obtain ⟨ρ₀, _, _, _, _, hratio, _⟩ :=
      smoothConservedVector_eq_const_of_isGeneralizedHelixOn hγ hunit hJ hab_lt hκ₀ hκ hτ₀ hτ hhel
    exact chordQuotientDefect_of_const_ratio hγ hunit hJ hab hκ₀ hκ hτ₀ hτ hratio

end SmoothConsistencyProp

section AxisSmoothConvergence

private lemma localBinormalCoeff_sub_chordQuotient_le {γ : ℝ → ℝ³} {I : Set ℝ} {a b κ₀ τ₀ : ℝ}
    (hγ : ContDiffOn ℝ 6 γ I) (hunit : ∀ t ∈ I, ‖deriv γ t‖ = 1)
    (hJ : Icc a b ⊆ interior I) (hab : a ≤ b) (hκ₀ : 0 < κ₀)
    (hκ : ∀ s ∈ Icc a b, κ₀ ≤ frenetCurvature γ s) (hτ₀ : 0 < τ₀)
    (hτ : ∀ s ∈ Icc a b, τ₀ ≤ |frenetTorsion γ s|) :
    ∃ h₀ C : ℝ, 0 < h₀ ∧ 0 ≤ C ∧
      ∀ ⦃s h : ℝ⦄, 0 < h → h < h₀ → s - h ∈ Icc a b → s + 2 * h ∈ Icc a b →
        |localBinormalCoeff γ s h - chordQuotient γ s h| ≤ C * h ^ 3 := by
  let hfc := frenet_contDiffOn_of_unitSpeed hγ hunit hJ hκ₀ hκ
  obtain ⟨h₁, C_x, hh1, hCx, htan⟩ := chordTurningTanHalf_expansion hγ hunit hJ hab hκ₀ hκ
  obtain ⟨h₂, C_c, hh2, hCc, hcos⟩ := cos_chordTorsionAngle_expansion hγ hunit hJ hab hκ₀ hκ
  obtain ⟨h₃, hh3, htor⟩ :=
    chordTorsionAngle_ne_zero_ne_pi_of_torsion_bound hγ hunit hJ hab hκ₀ hκ hτ₀ hτ
  obtain ⟨L_κ, hLκ⟩ := (hfc.1.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 4)).exists_lipschitzOnWith
    (by norm_num) (convex_Icc a b) isCompact_Icc
  obtain ⟨M_τ, _, hMτ⟩ := sc_uniform_abs_bound hab hfc.2.2.2
  let C_diff := 2 * (C_x + C_x + (L_κ : ℝ) * 1 / 2) * (M_τ ^ 2 / 2 + C_c) / τ₀
  refine ⟨min (min h₁ h₂) (min h₃ 1), C_diff,
    lt_min (lt_min hh1 hh2) (lt_min hh3 zero_lt_one), by positivity, ?_⟩
  intro s h hh_pos hh_lt hsm hs2
  obtain ⟨hs, hm, hsp⟩ := sc_mem_cell4 hh_pos hsm hs2
  obtain ⟨hs_m, hs_p⟩ := sc_shift_cell3 hs hs2
  simp only [lt_min_iff] at hh_lt; obtain ⟨⟨hh_lt1, hh_lt2⟩, hh_lt3, hh_lt_one⟩ := hh_lt
  have hh_le1 := hh_lt_one.le
  set x0 := chordTurningTanHalf γ s h; set x1 := chordTurningTanHalf γ (s + h) h
  set φ := chordTorsionAngle γ s h
  have hdx : |x1 - x0| ≤ (C_x + C_x + (L_κ : ℝ) * 1 / 2) * h ^ 2 := by
    have hlip : |(h / 2) * (frenetCurvature γ (s + h) - frenetCurvature γ s)| ≤
        ((L_κ : ℝ) * 1 / 2) * h ^ 2 := by
      have h1 := sc_lip_pow_sub_le 1 hh_pos.le hLκ hsp hs (M := 1)
        (by rw [add_sub_cancel_left, abs_of_pos hh_pos, one_mul])
      rw [show h / 2 * (frenetCurvature γ (s + h) - frenetCurvature γ s) = h ^ 1 *
        (frenetCurvature γ (s + h) - frenetCurvature γ s) / 2 by ring, abs_div,
        abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      exact (div_le_div_of_nonneg_right h1 (by norm_num : (0 : ℝ) ≤ 2)).trans_eq (by ring)
    have hle := sc_pow_le hh_pos.le hh_le1 (by omega : 2 ≤ 3)
    rw [show x1 - x0 = (x1 - (h / 2) * frenetCurvature γ (s + h)) -
      (x0 - (h / 2) * frenetCurvature γ s) +
      (h / 2) * (frenetCurvature γ (s + h) - frenetCurvature γ s) by ring]
    exact sc_abs_add_mul (sc_abs_sub_mul
      ((htan hh_pos hh_lt1 hs_m hsp hs_p).trans (mul_le_mul_of_nonneg_left hle hCx))
      ((htan hh_pos hh_lt1 hsm hs hsp).trans (mul_le_mul_of_nonneg_left hle hCx))) hlip
  have h1c : |1 - Real.cos φ| ≤ (M_τ ^ 2 / 2 + C_c) * h ^ 2 := by
    rw [show 1 - Real.cos φ = h ^ 2 / 2 * frenetTorsion γ (s + h / 2) ^ 2 - (Real.cos φ -
      (1 - h ^ 2 / 2 * frenetTorsion γ (s + h / 2) ^ 2)) by ring]
    exact sc_abs_sub_mul (sc_half_sq_mul_le (hMτ _ hm)) ((hcos hh_pos hh_lt2 hsm hs2).trans
      (mul_le_mul_of_nonneg_left (sc_pow_le hh_pos.le hh_le1 (by omega : 2 ≤ 4)) hCc))
  rw [show localBinormalCoeff γ s h - chordQuotient γ s h = (x1 - x0) * (1 - Real.cos φ) /
    Real.sin φ by rw [localBinormalCoeff_def, chordQuotient_def]; ring, abs_div, abs_mul]
  exact (div_le_div₀ (by positivity) (mul_le_mul hdx h1c (abs_nonneg _) (by positivity))
    (mul_pos (half_pos hτ₀) hh_pos) (htor hh_pos hh_lt3 hsm hs2).2.2.2.2).trans_eq
    (by dsimp only [C_diff]; field_simp [hh_pos.ne', hτ₀.ne'])

private lemma localAxisVec_TN_and_B_bounds {γ : ℝ → ℝ³} {I : Set ℝ} {a b κ₀ : ℝ}
    (hγ : ContDiffOn ℝ 6 γ I) (hunit : ∀ t ∈ I, ‖deriv γ t‖ = 1)
    (hJ : Icc a b ⊆ interior I) (hab : a ≤ b) (hκ₀ : 0 < κ₀)
    (hκ : ∀ s ∈ Icc a b, κ₀ ≤ frenetCurvature γ s) :
    ∃ h₀ C_TN C_B : ℝ, 0 < h₀ ∧ 0 ≤ C_TN ∧ 0 ≤ C_B ∧
      ∀ ⦃s h : ℝ⦄, 0 < h → h < h₀ → s - h ∈ Icc a b → s + 2 * h ∈ Icc a b →
        ‖chordUnitTangent γ s h - chordTurningTanHalf γ s h • chordNormal γ s h -
            curveTangent γ s‖ ≤ C_TN * h ^ 2 ∧
          ‖chordBinormal γ s h - curveBinormal γ s‖ ≤ C_B * h ^ 2 := by
  obtain ⟨h₁, C_T, hh1, _, hvert⟩ := chordUnitTangent_vertex_expansion hγ hunit hJ hab hκ₀ hκ
  obtain ⟨h₂, C_N, hh2, hCN, hnor⟩ := chordNormal_expansion hγ hunit hJ hab hκ₀ hκ
  obtain ⟨h₃, C_x, hh3, hCx, htan⟩ := chordTurningTanHalf_expansion hγ hunit hJ hab hκ₀ hκ
  obtain ⟨h₄, C_B4, hh4, hCB4, hbin⟩ := chordBinormal_expansion hγ hunit hJ hab hκ₀ hκ
  obtain ⟨M_κ, _, hMκ⟩ :=
    sc_uniform_abs_bound hab (frenet_contDiffOn_of_unitSpeed hγ hunit hJ hκ₀ hκ).1
  obtain ⟨M_CB, _, hMCB⟩ :=
    sc_uniform_norm_bound hab (chordBinormalCoeff2_regularity hγ hunit hJ hκ₀ hκ).1
  refine ⟨min (min h₁ h₂) (min h₃ (min h₄ 1)), C_T + (M_κ / 2 + C_x) * (C_N + M_κ / 2) + C_x,
    C_B4 + M_CB, lt_min (lt_min hh1 hh2) (lt_min hh3 (lt_min hh4 zero_lt_one)),
    by positivity, by positivity, ?_⟩
  intro s h hh_pos hh_lt hsm hs2; obtain ⟨hs, _, hsp⟩ := sc_mem_cell4 hh_pos hsm hs2
  simp only [lt_min_iff] at hh_lt; obtain ⟨⟨hh_lt1, hh_lt2⟩, hh_lt3, hh_lt4, hh_lt_one⟩ := hh_lt
  have hh_le1 := hh_lt_one.le; have hh3_le2 := sc_pow_le hh_pos.le hh_le1 (by omega : 2 ≤ 3)
  have hf := sc_frenetFrame hunit (hJ hs) (hκ₀.trans_le (hκ s hs)).ne'
  have hx_bd := htan hh_pos hh_lt3 hsm hs hsp
  set x0 := chordTurningTanHalf γ s h; set T0 := chordUnitTangent γ s h
  set N0 := chordNormal γ s h; set B0 := chordBinormal γ s h; set κs := frenetCurvature γ s
  have hx_le : |x0| ≤ (M_κ / 2 + C_x) * h := by
    rw [show x0 = (h / 2) * κs + (x0 - (h / 2) * κs) by ring]
    exact sc_abs_add_mul (sc_half_abs_le hh_pos (hMκ s hs)) (hx_bd.trans ((mul_le_mul_of_nonneg_left
      (sc_pow_le hh_pos.le hh_le1 (by omega : 1 ≤ 3)) hCx).trans_eq (by ring)))
  have hNs_bd : ‖N0 - principalNormal γ s‖ ≤ (C_N + M_κ / 2) * h := by
    rw [show N0 - principalNormal γ s = (N0 - (principalNormal γ s - (h / 2 * κs) •
      curveTangent γ s)) - (h / 2 * κs) • curveTangent γ s by module]
    refine sc_norm_sub_mul ((hnor hh_pos hh_lt2 hsm hs hsp).trans
      (mul_le_mul_of_nonneg_left (by nlinarith : h ^ 2 ≤ h) hCN)) ?_
    rw [norm_smul, hf.norm_t, mul_one, Real.norm_eq_abs]; exact sc_half_abs_le hh_pos (hMκ s hs)
  refine ⟨?_, ?_⟩
  · rw [show T0 - x0 • N0 - curveTangent γ s = (T0 - (curveTangent γ s + (h / 2 * κs) •
      principalNormal γ s)) - x0 • (N0 - principalNormal γ s) -
      (x0 - (h / 2) * κs) • principalNormal γ s by simp only [sub_smul, smul_sub]; module]
    refine sc_norm_sub_mul (sc_norm_sub_mul (hvert hh_pos hh_lt1 hs hsp) ?_) ?_
    · rw [norm_smul, Real.norm_eq_abs]
      exact (mul_le_mul hx_le hNs_bd (norm_nonneg _) (by positivity)).trans_eq (by ring)
    · rw [norm_smul, hf.norm_n, mul_one, Real.norm_eq_abs]
      exact hx_bd.trans (mul_le_mul_of_nonneg_left hh3_le2 hCx)
  · rw [show B0 - curveBinormal γ s = (B0 - (curveBinormal γ s + h ^ 2 •
      chordBinormalCoeff2 γ s)) + h ^ 2 • chordBinormalCoeff2 γ s by module]
    refine sc_norm_add_mul ((hbin hh_pos hh_lt4 hsm hs hsp).2.trans
      (mul_le_mul_of_nonneg_left (sc_pow_le hh_pos.le hh_le1 (by omega : 2 ≤ 4)) hCB4)) ?_
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg h)]
    exact (mul_le_mul_of_nonneg_left (hMCB s hs) (sq_nonneg h)).trans_eq (mul_comm _ _)

private lemma localBinormalCoeff_midpoint_expansion {γ : ℝ → ℝ³} {I : Set ℝ} {a b κ₀ τ₀ : ℝ}
    (hγ : ContDiffOn ℝ 6 γ I) (hunit : ∀ t ∈ I, ‖deriv γ t‖ = 1)
    (hJ : Icc a b ⊆ interior I) (hab : a ≤ b) (hκ₀ : 0 < κ₀)
    (hκ : ∀ s ∈ Icc a b, κ₀ ≤ frenetCurvature γ s) (hτ₀ : 0 < τ₀)
    (hτ : ∀ s ∈ Icc a b, τ₀ ≤ |frenetTorsion γ s|) :
    ∃ h₀ C : ℝ, 0 < h₀ ∧ 0 ≤ C ∧
      ∀ ⦃s h : ℝ⦄, 0 < h → h < h₀ → s - h ∈ Icc a b → s + 2 * h ∈ Icc a b →
        |localBinormalCoeff γ s h -
            frenetCurvature γ (s + h / 2) / frenetTorsion γ (s + h / 2)| ≤ C * h ^ 2 := by
  obtain ⟨h₁, C_Δ, hh1, hCΔ, hdiff⟩ :=
    localBinormalCoeff_sub_chordQuotient_le hγ hunit hJ hab hκ₀ hκ hτ₀ hτ
  obtain ⟨h₂, C_q, hh2, _, hq⟩ := chordQuotient_expansion hγ hunit hJ hab hκ₀ hκ hτ₀ hτ
  refine ⟨min (min h₁ h₂) 1, C_Δ + C_q, lt_min (lt_min hh1 hh2) zero_lt_one, by positivity, ?_⟩
  intro s h hh_pos hh_lt hsm hs2
  simp only [lt_min_iff] at hh_lt; obtain ⟨⟨hh_lt1, hh_lt2⟩, hh_lt_one⟩ := hh_lt
  rw [show localBinormalCoeff γ s h - frenetCurvature γ (s + h / 2) / frenetTorsion γ (s + h / 2) =
    (localBinormalCoeff γ s h - chordQuotient γ s h) +
      (chordQuotient γ s h - frenetCurvature γ (s + h / 2) / frenetTorsion γ (s + h / 2)) by ring]
  exact sc_abs_add_mul ((hdiff hh_pos hh_lt1 hsm hs2).trans (mul_le_mul_of_nonneg_left
    (sc_pow_le hh_pos.le hh_lt_one.le (by omega : 2 ≤ 3)) hCΔ)) (hq hh_pos hh_lt2 hsm hs2)

/-- **Remark `rem:axis-order` (General-curve local-axis expansion)**: for any unit-speed $C^6$
curve with $\kappa \ge \kappa_0 > 0$ and $|\tau| \ge \tau_0 > 0$,
$\widehat{Q}_i^h = T(s_i) + (\kappa/\tau)(s_i) B(s_i) + \frac{h}{2}(\kappa/\tau)'(s_i) B(s_i) +
O(h^2)$ uniformly on 4-point cells `[s - h, s + 2 * h] ⊆ Icc a b`. -/
theorem localAxisVec_general_expansion {γ : ℝ → ℝ³} {I : Set ℝ} {a b κ₀ τ₀ : ℝ}
    (hγ : ContDiffOn ℝ 6 γ I) (hunit : ∀ t ∈ I, ‖deriv γ t‖ = 1)
    (hJ : Icc a b ⊆ interior I) (hab : a ≤ b) (hκ₀ : 0 < κ₀)
    (hκ : ∀ s ∈ Icc a b, κ₀ ≤ frenetCurvature γ s) (hτ₀ : 0 < τ₀)
    (hτ : ∀ s ∈ Icc a b, τ₀ ≤ |frenetTorsion γ s|) :
    ∃ h₀ C : ℝ, 0 < h₀ ∧ 0 ≤ C ∧
      ∀ ⦃s h : ℝ⦄, 0 < h → h < h₀ → s - h ∈ Icc a b → s + 2 * h ∈ Icc a b →
        ‖localAxisVec γ s h -
            (curveTangent γ s +
              (frenetCurvature γ s / frenetTorsion γ s) • curveBinormal γ s +
              (h / 2 * deriv (fun t ↦ frenetCurvature γ t / frenetTorsion γ t) s) •
                curveBinormal γ s)‖ ≤ C * h ^ 2 := by
  let ρ : ℝ → ℝ := fun t ↦ frenetCurvature γ t / frenetTorsion γ t
  obtain ⟨h₁, C_TN, C_B, hh1, _, _, hTNB⟩ := localAxisVec_TN_and_B_bounds hγ hunit hJ hab hκ₀ hκ
  obtain ⟨h₂, C_y, hh2, _, hy_mid⟩ :=
    localBinormalCoeff_midpoint_expansion hγ hunit hJ hab hκ₀ hκ hτ₀ hτ
  have hρ_cd : ∀ y ∈ Icc a b, ContDiffAt ℝ 2 ρ y := fun y hy ↦
    (curvature_div_torsion_contDiffAt hγ hunit hJ hκ₀ hκ hτ₀ hτ y hy).of_le (by norm_num)
  obtain ⟨M_ρ, _, hMρ⟩ := uniform_iteratedDeriv_bound hab hρ_cd (k := 0) (by norm_num)
  obtain ⟨M_ρ1, _, hMρ1⟩ := uniform_iteratedDeriv_bound hab hρ_cd (k := 1) (by norm_num)
  obtain ⟨M_ρ2, _, hMρ2⟩ := uniform_iteratedDeriv_bound hab hρ_cd (k := 2) le_rfl
  let C_r := C_y + M_ρ2 / 4; let M_y := M_ρ + M_ρ1 / 2 + C_r
  refine ⟨min (min h₁ h₂) 1, C_TN + M_y * C_B + C_r, lt_min (lt_min hh1 hh2) zero_lt_one,
    by positivity, ?_⟩
  intro s h hh_pos hh_lt hsm hs2; obtain ⟨hs, hm, _⟩ := sc_mem_cell4 hh_pos hsm hs2
  simp only [lt_min_iff] at hh_lt; obtain ⟨⟨hh_lt1, hh_lt2⟩, hh_lt_one⟩ := hh_lt
  obtain ⟨hTN, hB⟩ := hTNB hh_pos hh_lt1 hsm hs2
  have hf := sc_frenetFrame hunit (hJ hs) (hκ₀.trans_le (hκ s hs)).ne'
  set r := ρ s + h / 2 * deriv ρ s; set y0 := localBinormalCoeff γ s h
  have hy_bd : |y0 - r| ≤ C_r * h ^ 2 := by
    have ht := sc_taylor1_bound hρ_cd hs hm hMρ2; rw [abs_of_pos (half_pos hh_pos)] at ht
    rw [show y0 - r = (y0 - ρ (s + h / 2)) + (ρ (s + h / 2) - r) by dsimp only [ρ, r]; ring]
    exact sc_abs_add_mul (hy_mid hh_pos hh_lt2 hsm hs2) (ht.trans_eq (by ring))
  have hy_abs : |y0| ≤ M_y := sc_abs_of_sub_le hh_pos.le hh_lt_one.le
    (by dsimp only [C_r]; positivity) hy_bd ((abs_add_le _ _).trans (add_le_add
      (by simpa [iteratedDeriv_zero, Real.norm_eq_abs] using hMρ s hs)
      (sc_half_mul_le hh_pos hh_lt_one.le
        (by simpa [iteratedDeriv_one, Real.norm_eq_abs] using hMρ1 s hs))))
  rw [show localAxisVec γ s h - (curveTangent γ s + ρ s • curveBinormal γ s +
      (h / 2 * deriv ρ s) • curveBinormal γ s) =
    (chordUnitTangent γ s h - chordTurningTanHalf γ s h • chordNormal γ s h - curveTangent γ s) +
      y0 • (chordBinormal γ s h - curveBinormal γ s) + (y0 - r) • curveBinormal γ s by
    rw [localAxisVec_def]; simp only [r, smul_sub, add_smul, sub_smul]; module]
  refine sc_norm_add_mul (sc_norm_add_mul hTN (by rw [norm_smul, Real.norm_eq_abs]; exact
    (mul_le_mul hy_abs hB (norm_nonneg _) (by positivity)).trans_eq (by ring))) (by
    rw [norm_smul, hf.norm_b, mul_one, Real.norm_eq_abs]; exact hy_bd)

/-- **Remark `rem:axis-order` (First-order lower bound off the helical locus)**: at any interior
point `s ∈ Ioo a b` where `(κ / τ)'(s) ≠ 0`, `‖localAxisVec γ s h - (T s + (κ s / τ s) • B s)‖`
is bounded below by `c * h` (`c > 0`) for small `h > 0`. -/
theorem localAxisVec_order_one_lower_bound {γ : ℝ → ℝ³} {I : Set ℝ} {a b κ₀ τ₀ s : ℝ}
    (hγ : ContDiffOn ℝ 6 γ I) (hunit : ∀ t ∈ I, ‖deriv γ t‖ = 1)
    (hJ : Icc a b ⊆ interior I) (hκ₀ : 0 < κ₀)
    (hκ : ∀ t ∈ Icc a b, κ₀ ≤ frenetCurvature γ t) (hτ₀ : 0 < τ₀)
    (hτ : ∀ t ∈ Icc a b, τ₀ ≤ |frenetTorsion γ t|) (hs_oo : s ∈ Ioo a b)
    (hderiv_ne : deriv (fun t ↦ frenetCurvature γ t / frenetTorsion γ t) s ≠ 0) :
    ∃ h₀ c : ℝ, 0 < h₀ ∧ 0 < c ∧
      ∀ ⦃h : ℝ⦄, 0 < h → h < h₀ →
        c * h ≤ ‖localAxisVec γ s h -
          (curveTangent γ s + (frenetCurvature γ s / frenetTorsion γ s) • curveBinormal γ s)‖ := by
  set ρ := fun t ↦ frenetCurvature γ t / frenetTorsion γ t
  obtain ⟨h₁, C, hh1, _, hgen⟩ :=
    localAxisVec_general_expansion hγ hunit hJ (hs_oo.1.le.trans hs_oo.2.le) hκ₀ hκ hτ₀ hτ
  let d := |deriv ρ s|; have hd_pos : 0 < d := abs_pos.mpr hderiv_ne
  refine ⟨min (min h₁ (d / (4 * (C + 1)))) (min (s - a) ((b - s) / 2)), d / 4,
    lt_min (lt_min hh1 (by positivity)) (lt_min (by linarith [hs_oo.1]) (by linarith [hs_oo.2])),
    by positivity, ?_⟩
  intro h hh_pos hh_lt; simp only [lt_min_iff] at hh_lt
  obtain ⟨⟨hh_lt1, hh_ltd⟩, _, _⟩ := hh_lt
  have hf := sc_frenetFrame hunit (hJ (Ioo_subset_Icc_self hs_oo))
    (hκ₀.trans_le (hκ s (Ioo_subset_Icc_self hs_oo))).ne'
  have herr := hgen (s := s) hh_pos hh_lt1 ⟨by linarith, by linarith [hs_oo.2]⟩
    ⟨by linarith [hs_oo.1], by linarith⟩
  have hCh : C * h ≤ d / 4 := (mul_le_mul (by linarith : C ≤ C + 1) hh_ltd.le hh_pos.le
    (by linarith)).trans_eq (by field_simp [show C + 1 ≠ 0 by linarith])
  have hnorm_lead : ‖(h / 2 * deriv ρ s) • curveBinormal γ s‖ = d / 2 * h := by
    rw [norm_smul, hf.norm_b, mul_one, Real.norm_eq_abs, abs_mul, abs_div,
      abs_of_pos hh_pos, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; dsimp only [d]; ring
  have hrev := norm_sub_norm_le ((h / 2 * deriv ρ s) • curveBinormal γ s)
    ((h / 2 * deriv ρ s) • curveBinormal γ s -
      (localAxisVec γ s h - (curveTangent γ s + ρ s • curveBinormal γ s)))
  rw [sub_sub_cancel, hnorm_lead, norm_sub_rev, show localAxisVec γ s h -
    (curveTangent γ s + ρ s • curveBinormal γ s) - (h / 2 * deriv ρ s) • curveBinormal γ s =
    localAxisVec γ s h - (curveTangent γ s + ρ s • curveBinormal γ s +
      (h / 2 * deriv ρ s) • curveBinormal γ s) by module] at hrev
  nlinarith [hrev, herr]

/-- **Corollary `cor:axis-smooth-convergence` (Second-order convergence of the locally
reconstructed helical direction)**: for a smooth generalized helix on a nondegenerate compact
subinterval `Icc a b ⊆ interior I` (`a < b`) with `κ ≥ κ₀ > 0` and `|τ| ≥ τ₀ > 0`, with oriented
unit axis `U` and acute angle `α ∈ (0, π / 2)` satisfying `T t + ρ₀ • B t = (cos α)⁻¹ • U`, we
have uniformly: `|localBinormalCoeff - κ/τ| ≤ C h²`, `‖localAxisVec - W‖ ≤ C h²`,
`‖localHelicalDir - U‖ ≤ C h²`, `|localCosAlpha - cos α| ≤ C h²`, and
`|chordQuotientDefect| ≤ C h³`. -/
theorem cor_axis_smooth_convergence {γ : ℝ → ℝ³} {I : Set ℝ} {a b κ₀ τ₀ : ℝ}
    (hγ : ContDiffOn ℝ 6 γ I) (hunit : ∀ t ∈ I, ‖deriv γ t‖ = 1)
    (hJ : Icc a b ⊆ interior I) (hab : a < b)
    (hκ₀ : 0 < κ₀) (hκ : ∀ s ∈ Icc a b, κ₀ ≤ frenetCurvature γ s)
    (hτ₀ : 0 < τ₀) (hτ : ∀ s ∈ Icc a b, τ₀ ≤ |frenetTorsion γ s|)
    (hhel : IsGeneralizedHelixOn γ (Icc a b)) :
    ∃ (ρ₀ α : ℝ) (U W : ℝ³) (h₀ C : ℝ),
      ρ₀ ≠ 0 ∧ α ∈ Set.Ioo 0 (π / 2) ∧ ‖U‖ = 1 ∧ 0 < Real.cos α ∧
        Real.cos α = (√(1 + ρ₀ ^ 2))⁻¹ ∧ W = (Real.cos α)⁻¹ • U ∧
        0 < h₀ ∧ 0 ≤ C ∧
        (∀ t ∈ Icc a b,
          frenetCurvature γ t / frenetTorsion γ t = ρ₀ ∧ ⟪curveTangent γ t, U⟫ = Real.cos α ∧
            curveTangent γ t + (frenetCurvature γ t / frenetTorsion γ t) • curveBinormal γ t = W) ∧
        (∀ ⦃s h : ℝ⦄, 0 < h → h < h₀ → s - h ∈ Icc a b → s + 2 * h ∈ Icc a b →
          localAxisVec γ s h ≠ 0 ∧
            |localBinormalCoeff γ s h - frenetCurvature γ s / frenetTorsion γ s| ≤ C * h ^ 2 ∧
            ‖localAxisVec γ s h - W‖ ≤ C * h ^ 2 ∧ ‖localHelicalDir γ s h - U‖ ≤ C * h ^ 2 ∧
            |localCosAlpha γ s h - Real.cos α| ≤ C * h ^ 2) ∧
        (∀ ⦃s h : ℝ⦄, 0 < h → h < h₀ → s - h ∈ Icc a b → s + 3 * h ∈ Icc a b →
          |chordQuotientDefect γ s h| ≤ C * h ^ 3) := by
  obtain ⟨ρ₀, U, hρ₀_ne, hU_norm, hc_pos, hratio, hc_Icc, hW_Icc, _⟩ :=
    smoothConservedVector_eq_const_of_isGeneralizedHelixOn hγ hunit hJ hab hκ₀ hκ hτ₀ hτ hhel
  let c := (√(1 + ρ₀ ^ 2))⁻¹; let α := Real.arccos c; let W := √(1 + ρ₀ ^ 2) • U
  have hsqrt_gt : 1 < √(1 + ρ₀ ^ 2) := calc
    (1 : ℝ) = √1 := Real.sqrt_one.symm
    _ < √(1 + ρ₀ ^ 2) := Real.sqrt_lt_sqrt zero_le_one (by nlinarith [sq_pos_of_ne_zero hρ₀_ne])
  have hc_lt1 : c < 1 := inv_lt_one_iff₀.mpr (Or.inr hsqrt_gt)
  have hcos_α : Real.cos α = c := Real.cos_arccos (by linarith) hc_lt1.le
  have hW_norm_eq : ‖W‖ = √(1 + ρ₀ ^ 2) := by
    dsimp only [W]; rw [norm_smul, hU_norm, mul_one, Real.norm_eq_abs, abs_of_pos (by linarith)]
  have hW_inv : ‖W‖⁻¹ • W = U := by
    dsimp only [W]; rw [hW_norm_eq, smul_smul, inv_mul_cancel₀ (by linarith), one_smul]
  obtain ⟨h₁, C_y, hh1, hCy, hy_mid⟩ :=
    localBinormalCoeff_midpoint_expansion hγ hunit hJ hab.le hκ₀ hκ hτ₀ hτ
  obtain ⟨h₂, C_Q, hh2, _, hgen⟩ :=
    localAxisVec_general_expansion hγ hunit hJ hab.le hκ₀ hκ hτ₀ hτ
  obtain ⟨h₃, C_D, hh3, _, hdef⟩ :=
    chordQuotientDefect_of_const_ratio hγ hunit hJ hab.le hκ₀ hκ hτ₀ hτ hratio
  let C := max (max C_y (4 * C_Q)) C_D
  refine ⟨ρ₀, α, U, W, min (min h₁ h₂) (min h₃ (√(1 / (2 * (C_Q + 1))))), C, hρ₀_ne,
    ⟨Real.arccos_pos.mpr hc_lt1, Real.arccos_lt_pi_div_two.mpr hc_pos⟩, hU_norm, hcos_α ▸ hc_pos,
    hcos_α, by rw [hcos_α]; dsimp only [W, c]; rw [inv_inv],
    lt_min (lt_min hh1 hh2) (lt_min hh3 (Real.sqrt_pos.mpr (by positivity))),
    le_trans hCy (le_trans (le_max_left _ _) (le_max_left _ _)),
    fun t ht ↦ ⟨hratio t ht, hcos_α ▸ hc_Icc t ht, (hratio t ht).symm ▸ hW_Icc t ht⟩, ?_, ?_⟩
  · intro s h hh_pos hh_lt hsm hs2; obtain ⟨hs, hm, _⟩ := sc_mem_cell4 hh_pos hsm hs2
    simp only [lt_min_iff] at hh_lt; obtain ⟨⟨hh_lt1, hh_lt2⟩, _, hh_ltn⟩ := hh_lt
    have hy_bd : |localBinormalCoeff γ s h - frenetCurvature γ s / frenetTorsion γ s| ≤
        C_y * h ^ 2 := by simpa [hratio _ hm, hratio _ hs] using hy_mid hh_pos hh_lt1 hsm hs2
    have hderiv0 : deriv (fun t ↦ frenetCurvature γ t / frenetTorsion γ t) s = 0 := by
      have hev : (fun t ↦ frenetCurvature γ t / frenetTorsion γ t) =ᶠ[nhds s] fun _ ↦ ρ₀ :=
        Filter.eventually_of_mem (isOpen_Ioo.mem_nhds ⟨by linarith [hsm.1], by linarith [hs2.2]⟩)
          fun _ ht ↦ hratio _ (Ioo_subset_Icc_self ht)
      rw [hev.deriv_eq, deriv_const]
    have hQ_bd : ‖localAxisVec γ s h - W‖ ≤ C_Q * h ^ 2 := by
      simpa [hratio _ hs, hderiv0, hW_Icc s hs] using hgen hh_pos hh_lt2 hsm hs2
    have hQ_half : ‖localAxisVec γ s h - W‖ ≤ 1 / 2 := by
      have hsq : h ^ 2 ≤ 1 / (2 * (C_Q + 1)) := (pow_le_pow_left₀ hh_pos.le hh_ltn.le 2).trans_eq
        (Real.sq_sqrt (by positivity))
      exact hQ_bd.trans ((mul_le_mul (by linarith : C_Q ≤ C_Q + 1) hsq (by positivity)
        (by positivity)).trans_eq (by field_simp [show C_Q + 1 ≠ 0 by linarith]))
    obtain ⟨hQ_ne, hinv_bd, hdir_bd⟩ := sc_normInv_sub_le (hW_norm_eq ▸ hsqrt_gt.le) hQ_half
    have h4CQ_C : 4 * C_Q ≤ C := le_trans (le_max_right _ _) (le_max_left _ _)
    refine ⟨hQ_ne, hy_bd.trans (mul_le_mul_of_nonneg_right
        (le_trans (le_max_left _ _) (le_max_left _ _)) (sq_nonneg _)),
      hQ_bd.trans (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)), ?_, ?_⟩
    · rw [localHelicalDir_def, ← hW_inv]; nlinarith [hdir_bd, hQ_bd, h4CQ_C, sq_nonneg h]
    · rw [localCosAlpha_def, hcos_α, show c = ‖W‖⁻¹ by rw [hW_norm_eq]]
      nlinarith [hinv_bd, hQ_bd, h4CQ_C, sq_nonneg h]
  · intro s h hh_pos hh_lt hsm hs3
    exact (hdef hh_pos (hh_lt.trans_le ((min_le_right _ _).trans (min_le_left _ _))) hsm hs3).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (pow_nonneg hh_pos.le 3))

end AxisSmoothConvergence

section JointNonVacuityWitness

private lemma sc_hasDerivAt_vec3 {f₀ f₁ f₂ : ℝ → ℝ} {a₀ a₁ a₂ t : ℝ}
    (h₀ : HasDerivAt f₀ a₀ t) (h₁ : HasDerivAt f₁ a₁ t) (h₂ : HasDerivAt f₂ a₂ t) :
    HasDerivAt (fun s ↦ (toLp 2 ![f₀ s, f₁ s, f₂ s] : ℝ³)) (toLp 2 ![a₀, a₁, a₂]) t := by
  rw [← hasDerivWithinAt_univ, hasDerivWithinAt_iff_hasFDerivWithinAt, hasFDerivWithinAt_euclidean]
  intro i
  have hclm : PiLp.proj 2 (fun _ : Fin 3 ↦ ℝ) i ∘L
      ContinuousLinearMap.toSpanSingleton ℝ (toLp 2 ![a₀, a₁, a₂] : ℝ³) =
      ContinuousLinearMap.toSpanSingleton ℝ ((![a₀, a₁, a₂] : Fin 3 → ℝ) i) := by ext; simp
  rw [hclm, ← hasDerivWithinAt_iff_hasFDerivWithinAt, hasDerivWithinAt_univ]
  fin_cases i <;> [exact h₀; exact h₁; exact h₂]

/-- The circular helix `InnerProductGeometry.circularHelix (4 / 5) (3 / 5)` is globally
unit-speed. -/
theorem circularHelix_witness_unitSpeed (t : ℝ) :
    ‖deriv (circularHelix (4 / 5) (3 / 5)) t‖ = 1 := by
  have hd : deriv (circularHelix (4 / 5) (3 / 5)) t =
      toLp 2 ![-(4 / 5 : ℝ) * Real.sin t, (4 / 5 : ℝ) * Real.cos t, (3 / 5 : ℝ)] := by
    rw [show circularHelix (4 / 5) (3 / 5) = fun s ↦ (toLp 2 ![(4 / 5 : ℝ) * Real.cos s,
        (4 / 5 : ℝ) * Real.sin s, (3 / 5 : ℝ) * s] : ℝ³) from
      funext (InnerProductGeometry.circularHelix_def (4 / 5) (3 / 5))]
    exact (sc_hasDerivAt_vec3 (((Real.hasDerivAt_cos t).const_mul (4 / 5 : ℝ)).congr_deriv (by
      ring)) (((Real.hasDerivAt_sin t).const_mul (4 / 5 : ℝ)).congr_deriv (by ring))
      (((hasDerivAt_id' t).const_mul (3 / 5 : ℝ)).congr_deriv (by ring))).deriv
  refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
  rw [hd, ← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
    dotProduct_comm, ofLp_toLp, Matrix.vec3_dotProduct]; dsimp only [Matrix.cons_val]
  linear_combination (16 / 25 : ℝ) * Real.sin_sq_add_cos_sq t

/-- **Joint non-vacuity witness**: `InnerProductGeometry.circularHelix (4 / 5) (3 / 5)` on
`I = Set.univ` with `J = [0, 1] ⊆ interior I` jointly satisfies every hypothesis of
`smoothConservedVector_eq_const_of_isGeneralizedHelixOn`, `uniformSamplePolygon_generic_branch`,
`chordQuotient_expansion_refined`, `chordQuotientDefect_of_helix`, and
`cor_axis_smooth_convergence`, with curvature `4 / 5`, torsion `3 / 5`, and ratio `4 / 3`. -/
theorem exists_smoothConsistency_helix_witness :
    let γ : ℝ → ℝ³ := circularHelix (4 / 5) (3 / 5)
    ContDiffOn ℝ 6 γ Set.univ ∧
      (∀ t ∈ Set.univ, ‖deriv γ t‖ = 1) ∧
      Icc (0 : ℝ) 1 ⊆ interior Set.univ ∧
      (∀ s ∈ Icc (0 : ℝ) 1, (4 / 5 : ℝ) ≤ frenetCurvature γ s) ∧
      (∀ s ∈ Icc (0 : ℝ) 1, (3 / 5 : ℝ) ≤ |frenetTorsion γ s|) ∧
      IsGeneralizedHelixOn γ (Icc 0 1) ∧
      (∀ s : ℝ, frenetCurvature γ s / frenetTorsion γ s = 4 / 3) ∧
      (∃ (U W : ℝ³) (α h₀ C : ℝ),
        α ∈ Set.Ioo 0 (π / 2) ∧ ‖U‖ = 1 ∧ Real.cos α = 3 / 5 ∧ W = (5 / 3 : ℝ) • U ∧
        0 < h₀ ∧ 0 ≤ C ∧
        (∀ t ∈ Icc (0 : ℝ) 1,
          ⟪curveTangent γ t, U⟫ = 3 / 5 ∧ curveTangent γ t + (4 / 3 : ℝ) • curveBinormal γ t = W) ∧
        (∀ ⦃s h : ℝ⦄, 0 < h → h < h₀ → s - h ∈ Icc (0 : ℝ) 1 → s + 2 * h ∈ Icc (0 : ℝ) 1 →
          |chordQuotient γ s h - (4 / 3 + h ^ 2 * chordQuotientCoeff2 γ (s + h / 2))| ≤ C * h ^ 3 ∧
          |localBinormalCoeff γ s h - 4 / 3| ≤ C * h ^ 2 ∧
          ‖localAxisVec γ s h - W‖ ≤ C * h ^ 2 ∧
          ‖localHelicalDir γ s h - U‖ ≤ C * h ^ 2 ∧
          |localCosAlpha γ s h - 3 / 5| ≤ C * h ^ 2) ∧
        (∀ ⦃s h : ℝ⦄, 0 < h → h < h₀ → s - h ∈ Icc (0 : ℝ) 1 → s + 3 * h ∈ Icc (0 : ℝ) 1 →
          |chordQuotientDefect γ s h| ≤ C * h ^ 3) ∧
        (∀ ⦃h : ℝ⦄, 0 < h → h < min h₀ (1 / 4) →
          IsFrenetPolygonalCurve (uniformSamplePolygon γ 0 h 4) ∧
          (∀ j : Fin 2,
            torsionAngle (uniformSamplePolygon γ 0 h 4) j ∈ Set.Ioo (-π) π \ {0}))) := by
  intro γ
  have hγ : ContDiffOn ℝ 6 γ Set.univ := (contDiff_circularHelix (4 / 5) (3 / 5)).contDiffOn
  have hunit : ∀ t ∈ Set.univ, ‖deriv γ t‖ = 1 := fun t _ ↦ circularHelix_witness_unitSpeed t
  have hJ : Icc (0 : ℝ) 1 ⊆ interior Set.univ := by simp
  have hκs : ∀ s : ℝ, frenetCurvature γ s = 4 / 5 := fun s ↦ by
    rw [show γ = _ from rfl, frenetCurvature_circularHelix (by norm_num)]; norm_num
  have hτs : ∀ s : ℝ, frenetTorsion γ s = 3 / 5 := fun s ↦ by
    rw [show γ = _ from rfl, frenetTorsion_circularHelix (by norm_num)]; norm_num
  have hκ : ∀ s ∈ Icc (0 : ℝ) 1, (4 / 5 : ℝ) ≤ frenetCurvature γ s := fun s _ ↦ (hκs s).ge
  have hτ : ∀ s ∈ Icc (0 : ℝ) 1, (3 / 5 : ℝ) ≤ |frenetTorsion γ s| := fun s _ ↦ by
    rw [hτs s]; norm_num
  have hhel := isGeneralizedHelixOn_circularHelix (4 / 5) (3 / 5) (Icc 0 1)
  have hratio_all : ∀ s : ℝ, frenetCurvature γ s / frenetTorsion γ s = 4 / 3 := fun s ↦ by
    rw [hκs s, hτs s]; norm_num
  obtain ⟨ρ₀, α, U, W, h₁, C₁, _, hα_mem, hU_norm, _, hcos_eq, hW_eq, hh1, hC1,
      haxis_Icc, haxis_4, hdef_5⟩ := cor_axis_smooth_convergence
    hγ hunit hJ (by norm_num) (by norm_num) hκ (by norm_num) hτ hhel
  obtain ⟨h₂, C₂, hh2, _, href⟩ := chordQuotient_expansion_refined
    hγ hunit hJ (by norm_num) (by norm_num) hκ (by norm_num) hτ
  obtain ⟨h₃, hh3, hpoly⟩ := uniformSamplePolygon_generic_branch
    hγ hunit hJ (by norm_num) (by norm_num) hκ (by norm_num) hτ
  have hρ₀ : ρ₀ = 4 / 3 := by
    have h0 := (haxis_Icc 0 ⟨le_rfl, zero_le_one⟩).1; rwa [hratio_all 0, eq_comm] at h0
  have hcos_35 : Real.cos α = 3 / 5 := by
    rw [hcos_eq, hρ₀, show 1 + (4 / 3 : ℝ) ^ 2 = (5 / 3) ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]; norm_num
  refine ⟨hγ, hunit, hJ, hκ, hτ, hhel, hratio_all, U, W, α, min (min h₁ h₂) h₃, max C₁ C₂,
    hα_mem, hU_norm, hcos_35, by rw [hW_eq, hcos_35]; norm_num, lt_min (lt_min hh1 hh2) hh3,
    le_trans hC1 (le_max_left _ _), fun t ht ↦ ?_, fun s h hh_pos hh_lt hsm hs2 ↦ ?_,
    fun s h hh_pos hh_lt hsm hs3 ↦ ?_, fun h hh_pos hh_lt ↦ ?_⟩
  · have ht' := haxis_Icc t ht; rw [hcos_35, hratio_all t] at ht'; exact ⟨ht'.2.1, ht'.2.2⟩
  · have h4a := haxis_4 hh_pos
      (hh_lt.trans_le ((min_le_left _ _).trans (min_le_left _ _))) hsm hs2
    have h4b := (href hh_pos (hh_lt.trans_le ((min_le_left _ _).trans (min_le_right _ _)))
      hsm hs2).2.2.2.2.2.2.2.2.2.2
    rw [hratio_all (s + h / 2)] at h4b; rw [hratio_all s, hcos_35] at h4a
    have hm1 := mul_le_mul_of_nonneg_right (le_max_left C₁ C₂) (sq_nonneg h)
    exact ⟨h4b.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)),
      h4a.2.1.trans hm1, h4a.2.2.1.trans hm1, h4a.2.2.2.1.trans hm1, h4a.2.2.2.2.trans hm1⟩
  · exact (hdef_5 hh_pos (hh_lt.trans_le ((min_le_left _ _).trans (min_le_left _ _)))
      hsm hs3).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg hh_pos.le 3))
  · have := hh_lt.trans_le (min_le_right _ _)
    have hp := hpoly (n := 4) hh_pos (hh_lt.trans_le ((min_le_left _ _).trans
      (min_le_right _ _))) ⟨le_rfl, zero_le_one⟩ (by norm_num; exact ⟨by linarith, by linarith⟩)
    exact ⟨hp.2.1, fun j ↦ (hp.2.2.2.2.1 j).1⟩

end JointNonVacuityWitness

end Papers.arxiv_2609_00673
