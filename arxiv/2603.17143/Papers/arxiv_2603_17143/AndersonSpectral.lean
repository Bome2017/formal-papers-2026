module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giulia Sambataro, Irina Tezaur, "On the
   role of relaxation and acceleration in the non-overlapping Schwarz alternating method for
   coupling", arXiv:2603.17143 (v1), https://arxiv.org/abs/2603.17143. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.FixedPoint.SimplexMixing
public import PaperLib.Probability.ProbabilityMassFunction.Basic
public import Mathlib.Algebra.Algebra.Spectrum.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Tactic.FinCases
import Mathlib.Topology.Algebra.Module.FiniteDimension
import TauCeti.Analysis.InnerProductSpace.OrthogonalFamily

/-!
# Spectral Analysis of Anderson-Accelerated Schwarz, Counterexample, and Repairs

This module formalizes Section 2.4.5 of Giulia Sambataro and Irina Tezaur, *On the role of
relaxation and acceleration in the non-overlapping Schwarz alternating method for coupling*
(`arXiv:2603.17143v1`), under standard Lean axioms: weighted-variance minimization, a $d = 1$
linear counterexample, repaired scalar depth-$1$ formulas, and orthogonal-residual realizations.

## Main declarations
* `Papers.«arxiv-2603.17143».andersonWeightedVarObj`,
  `Papers.«arxiv-2603.17143».andersonGeometricWeight`,
  `Papers.«arxiv-2603.17143».isLeast_andersonWeightedVarObj`,
  `Papers.«arxiv-2603.17143».andersonWeightedVarObj_le_min_iff`.
* `Papers.«arxiv-2603.17143».scalarHalfOp`, `Papers.«arxiv-2603.17143».spectrum_scalarHalfOp`,
  `Papers.«arxiv-2603.17143».scalarLinearNotGeometricMinimizer`.
* `Papers.«arxiv-2603.17143».isAndersonMinimizer_scalarLinear_fin_two_iff`,
  `Papers.«arxiv-2603.17143».scalarLinear_weights_pos_iff`,
  `Papers.«arxiv-2603.17143».isSimplexAndersonMinimizer_scalarLinear_fin_two_iff`.
* `Papers.«arxiv-2603.17143».isAndersonMinimizer_orthogonal_iff_eq_andersonGeometricWeight`,
  `Papers.«arxiv-2603.17143».exists_linearOp_spectrum_and_geometricMinimizer`.

## Source correspondence
* Section 2.4.5 (`\label{sec:anderson_anal}`, Theorem 2 `\label{theo:anderson_coeff}`,
  `\eqref{eq:anderson_weighted_var_min}`, `\eqref{eq:alpha_and_proportional_to_ellmax}`, Remark 8
  `\label{remark:anderson_sign}`): all declarations above.
-/

public section
namespace Papers.arxiv_2603_17143

/-! ### Weighted variance functional and geometric weight distribution -/

/-- Weighted sum-of-squares objective $\sum_{j=0}^{m} \alpha_j^2 / r^j$ over $\mathrm{Fin}(m+1)$. -/
noncomputable def andersonWeightedVarObj (r : ℝ) {m : ℕ} (α : Fin (m + 1) → ℝ) : ℝ :=
  ∑ j : Fin (m + 1), α j ^ 2 / r ^ (j : ℕ)
theorem andersonWeightedVarObj_def (r : ℝ) (m : ℕ) :
    andersonWeightedVarObj r (m := m) = fun α ↦ ∑ j : Fin (m + 1), α j ^ 2 / r ^ (j : ℕ) := by rfl
@[simp, grind =] theorem andersonWeightedVarObj_apply (r : ℝ) {m : ℕ} (α : Fin (m + 1) → ℝ) :
    andersonWeightedVarObj r α = ∑ j : Fin (m + 1), α j ^ 2 / r ^ (j : ℕ) := by rfl

/-- Normalized geometric weight $\alpha_j = r^j / \sum_{i=0}^{m} r^i$ on $\mathrm{Fin}(m + 1)$. -/
noncomputable def andersonGeometricWeight (r : ℝ) (m : ℕ) (j : Fin (m + 1)) : ℝ :=
  r ^ (j : ℕ) / ∑ i : Fin (m + 1), r ^ (i : ℕ)
theorem andersonGeometricWeight_def (r : ℝ) (m : ℕ) : andersonGeometricWeight r m =
    fun j : Fin (m + 1) ↦ r ^ (j : ℕ) / ∑ i : Fin (m + 1), r ^ (i : ℕ) := by rfl
@[simp, grind =] theorem andersonGeometricWeight_apply (r : ℝ) (m : ℕ) (j : Fin (m + 1)) :
    andersonGeometricWeight r m j = r ^ (j : ℕ) / ∑ i : Fin (m + 1), r ^ (i : ℕ) := by rfl
private lemma sum_pow_pos {r : ℝ} (hr : 0 < r) (m : ℕ) : 0 < ∑ i : Fin (m + 1), r ^ (i : ℕ) :=
  Finset.sum_pos (fun i _ ↦ pow_pos hr (i : ℕ)) Finset.univ_nonempty

/-- For $r > 0$, every entry of `andersonGeometricWeight r m` is strictly positive. -/
theorem andersonGeometricWeight_pos {r : ℝ} (hr : 0 < r) (m : ℕ) (j : Fin (m + 1)) :
    0 < andersonGeometricWeight r m j := div_pos (pow_pos hr (j : ℕ)) (sum_pow_pos hr m)
/-- For $r > 0$, `andersonGeometricWeight r m` sums to $1$ and satisfies `IsAffineWeight`. -/
theorem isAffineWeight_andersonGeometricWeight {r : ℝ} (hr : 0 < r) (m : ℕ) :
    IsAffineWeight (andersonGeometricWeight r m) := by
  rw [isAffineWeight_iff]; simp only [andersonGeometricWeight_apply, ← Finset.sum_div]
  exact div_self (sum_pow_pos hr m).ne'
/-- For $r > 0$, `andersonGeometricWeight r m` is a probability distribution. -/
theorem isProbDist_andersonGeometricWeight {r : ℝ} (hr : 0 < r) (m : ℕ) :
    ProbabilityTheory.IsProbDist (andersonGeometricWeight r m) :=
  ProbabilityTheory.isProbDist_iff.mpr ⟨fun j ↦ (andersonGeometricWeight_pos hr m j).le,
    isAffineWeight_iff.mp (isAffineWeight_andersonGeometricWeight hr m)⟩
/-- At $r = 1$, `andersonGeometricWeight 1 m` reduces to the uniform weight $1 / (m + 1)$. -/
theorem andersonGeometricWeight_one (m : ℕ) (j : Fin (m + 1)) :
    andersonGeometricWeight 1 m j = 1 / ((m : ℝ) + 1) := by
  rw [andersonGeometricWeight_apply]; simp [Nat.cast_add, Nat.cast_one]

/-- Completion-of-squares identity for `andersonWeightedVarObj` ($r > 0$, $\sum \alpha = 1$). -/
theorem andersonWeightedVarObj_eq_min_add_sq {r : ℝ} (hr : 0 < r) {m : ℕ}
    {α : Fin (m + 1) → ℝ} (hα : IsAffineWeight α) :
    andersonWeightedVarObj r α = 1 / (∑ i : Fin (m + 1), r ^ (i : ℕ)) +
      ∑ j : Fin (m + 1), (α j - andersonGeometricWeight r m j) ^ 2 / r ^ (j : ℕ) := by
  let S : ℝ := ∑ i : Fin (m + 1), r ^ (i : ℕ); have hS : S ≠ 0 := (sum_pow_pos hr m).ne'
  have hS_def : (∑ i : Fin (m + 1), r ^ (i : ℕ)) = S := rfl
  have hterm : ∀ j : Fin (m + 1), (α j - andersonGeometricWeight r m j) ^ 2 / r ^ (j : ℕ) =
      α j ^ 2 / r ^ (j : ℕ) - 2 / S * α j + r ^ (j : ℕ) / S ^ 2 := fun j ↦ by
    have hrj : r ^ (j : ℕ) ≠ 0 := (pow_pos hr (j : ℕ)).ne'
    rw [andersonGeometricWeight_apply, hS_def]; field_simp [hS, hrj]; ring
  have hsum_sq : ∑ j : Fin (m + 1), (α j - andersonGeometricWeight r m j) ^ 2 / r ^ (j : ℕ) =
      andersonWeightedVarObj r α - 2 / S * (∑ j : Fin (m + 1), α j) + S / S ^ 2 := by
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      ← Finset.sum_div, hS_def, andersonWeightedVarObj_apply]
  rw [hsum_sq, hS_def, isAffineWeight_iff.mp hα]; field_simp [hS]; ring

/-- Value of `andersonWeightedVarObj r` at `andersonGeometricWeight r m` for $r > 0$. -/
theorem andersonWeightedVarObj_andersonGeometricWeight {r : ℝ} (hr : 0 < r) (m : ℕ) :
    andersonWeightedVarObj r (andersonGeometricWeight r m) =
      1 / ∑ i : Fin (m + 1), r ^ (i : ℕ) := by
  rw [andersonWeightedVarObj_eq_min_add_sq hr (isAffineWeight_andersonGeometricWeight hr m)]; simp
/-- Minimum value of `andersonWeightedVarObj r` over unit-sum affine weights for $r > 0$. -/
theorem isLeast_andersonWeightedVarObj {r : ℝ} (hr : 0 < r) (m : ℕ) :
    IsLeast (andersonWeightedVarObj r '' {α : Fin (m + 1) → ℝ | IsAffineWeight α})
      (1 / ∑ i : Fin (m + 1), r ^ (i : ℕ)) := by
  refine ⟨⟨andersonGeometricWeight r m, isAffineWeight_andersonGeometricWeight hr m,
    andersonWeightedVarObj_andersonGeometricWeight hr m⟩, fun _ ⟨α, hα, hval⟩ ↦ ?_⟩
  rw [← hval, andersonWeightedVarObj_eq_min_add_sq hr hα]; exact le_add_of_nonneg_right
    (Finset.sum_nonneg fun j _ ↦ div_nonneg (sq_nonneg _) (pow_pos hr (j : ℕ)).le)
/-- Unique global optimality of `andersonGeometricWeight r m` for $r > 0$ over unit-sum weights. -/
theorem andersonWeightedVarObj_le_min_iff {r : ℝ} (hr : 0 < r) {m : ℕ}
    {α : Fin (m + 1) → ℝ} (hα : IsAffineWeight α) :
    andersonWeightedVarObj r α ≤ andersonWeightedVarObj r (andersonGeometricWeight r m) ↔
      α = andersonGeometricWeight r m := by
  refine ⟨fun hle ↦ ?_, fun h ↦ h ▸ le_rfl⟩
  rw [andersonWeightedVarObj_eq_min_add_sq hr hα,
    andersonWeightedVarObj_andersonGeometricWeight hr m] at hle
  have hnn : ∀ j ∈ (Finset.univ : Finset (Fin (m + 1))),
      0 ≤ (α j - andersonGeometricWeight r m j) ^ 2 / r ^ (j : ℕ) :=
    fun j _ ↦ div_nonneg (sq_nonneg _) (pow_pos hr (j : ℕ)).le
  have hall := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp
    (le_antisymm (by linarith) (Finset.sum_nonneg hnn))
  ext j; exact sub_eq_zero.mp <| sq_eq_zero_iff.mp <|
    (div_eq_zero_iff.mp (hall j (Finset.mem_univ j))).resolve_right (pow_pos hr (j : ℕ)).ne'

/-! ### Repaired scalar linear depth-1 formula, sign dichotomy, and counterexample -/
private lemma not_isUnit_of_map_eq_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {L : E →L[ℝ] E} {v : E} (hv : v ≠ 0) (hLv : L v = 0) : ¬ IsUnit L := by
  rintro ⟨⟨a, b, _, hba⟩, rfl⟩; apply hv; have h1 : (b * a) v = v := by rw [hba]; rfl
  change b (a v) = v at h1; rw [hLv, map_zero] at h1; exact h1.symm
private lemma isAndersonMinimizer_comp_equiv_iff {E : Type*} [AddCommGroup E] [Module ℝ E]
    (B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) {m n : ℕ} (e : Fin (m + 1) ≃ Fin (n + 1))
    (w : Fin (n + 1) → E) (α : Fin (m + 1) → ℝ) :
    IsAndersonMinimizer B (w ∘ e) α ↔ IsAndersonMinimizer B w (α ∘ e.symm) := by
  have hw : ∀ β, IsAffineWeight β ↔ IsAffineWeight (β ∘ e.symm) := fun β ↦ by
    rw [isAffineWeight_iff, isAffineWeight_iff, ← Equiv.sum_comp e.symm]; simp
  have hc : ∀ β, affineComb (w ∘ e) β = affineComb w (β ∘ e.symm) := fun β ↦ by
    rw [affineComb_def, affineComb_def, ← Equiv.sum_comp e.symm]; simp
  rw [isAndersonMinimizer_iff, isAndersonMinimizer_iff, hw α, hc α]
  refine and_congr_right fun _ ↦ ⟨fun h α' hα' ↦ ?_, fun h β hβ ↦ hc β ▸ h _ ((hw β).mp hβ)⟩
  have hcomp : (α' ∘ e) ∘ e.symm = α' := by ext i; simp
  have hle := h (α' ∘ e) ((hw (α' ∘ e)).mpr (hcomp.symm ▸ hα')); rwa [hc (α' ∘ e), hcomp] at hle
private lemma andersonOneWeight_scalarLinear_pair {lam gPrev : ℝ} (hlam1 : lam ≠ 1)
    (hg : gPrev ≠ 0) : andersonResidual (fun x ↦ lam * x) gPrev ≠
        andersonResidual (fun x ↦ lam * x) (lam * gPrev) ∧
      andersonOneWeight (LinearMap.mul ℝ ℝ) (andersonResidual (fun x ↦ lam * x) gPrev)
        (andersonResidual (fun x ↦ lam * x) (lam * gPrev)) = 1 / (1 - lam) := by
  have h1m : 1 - lam ≠ 0 := sub_ne_zero.mpr hlam1.symm
  have hdiff : andersonResidual (fun x ↦ lam * x) gPrev -
      andersonResidual (fun x ↦ lam * x) (lam * gPrev) = -(1 - lam) ^ 2 * gPrev := by
    simp only [andersonResidual_apply]; ring
  refine ⟨sub_ne_zero.mp (hdiff ▸ mul_ne_zero (neg_ne_zero.mpr (pow_ne_zero 2 h1m)) hg), ?_⟩
  rw [andersonOneWeight_def, formNorm_sq isInnerProductForm_mul_real]
  simp only [LinearMap.mul_apply', andersonResidual_apply]; field_simp [h1m, hg]

/-- Closed-form depth-$1$ Anderson minimizer for $T(x) = \lambda x$ ($\lambda \ne 1$,
$g_{\mathrm{prev}} \ne 0$) in chronological residual order. -/
theorem isAndersonMinimizer_scalarLinear_fin_two_iff {lam gPrev : ℝ}
    (hlam1 : lam ≠ 1) (hg : gPrev ≠ 0) (α : Fin 2 → ℝ) :
    IsAndersonMinimizer (LinearMap.mul ℝ ℝ) ![andersonResidual (fun x ↦ lam * x) gPrev,
      andersonResidual (fun x ↦ lam * x) (lam * gPrev)] α ↔
      α = ![-lam / (1 - lam), 1 / (1 - lam)] := by
  obtain ⟨hne, hw⟩ := andersonOneWeight_scalarLinear_pair hlam1 hg
  set w₀ := andersonResidual (fun x ↦ lam * x) gPrev
  set w₁ := andersonResidual (fun x ↦ lam * x) (lam * gPrev)
  have hlead : 1 - 1 / (1 - lam) = -lam / (1 - lam) := by
    have h1m : 1 - lam ≠ 0 := sub_ne_zero.mpr hlam1.symm; field_simp [h1m]; ring
  refine ⟨fun hα ↦ ?_, fun h ↦ h ▸ by
    have hmin := isAndersonMinimizer_andersonOneWeight isInnerProductForm_mul_real w₀ w₁
    rwa [hw, hlead] at hmin⟩
  have hα' : IsAndersonMinimizer (LinearMap.mul ℝ ℝ) ![w₀, w₁] ![α 0, α 1] := by
    convert hα using 1; ext i; fin_cases i <;> rfl
  have h1 := (eq_andersonOneWeight_of_isAndersonMinimizer isInnerProductForm_mul_real hne hα'
    ).trans hw
  have h0 := (eq_one_sub_andersonOneWeight_of_isAndersonMinimizer
    isInnerProductForm_mul_real hne hα').trans (by rw [hw, hlead])
  ext i; fin_cases i <;> assumption
/-- Closed-form depth-$1$ Anderson minimizer for $T(x) = \lambda x$ ($\lambda \ne 1$,
$g_{\mathrm{prev}} \ne 0$) in reverse-chronological residual order. -/
theorem isAndersonMinimizer_scalarLinear_rev_fin_two_iff {lam gPrev : ℝ}
    (hlam1 : lam ≠ 1) (hg : gPrev ≠ 0) (α : Fin 2 → ℝ) :
    IsAndersonMinimizer (LinearMap.mul ℝ ℝ) ![andersonResidual (fun x ↦ lam * x) (lam * gPrev),
      andersonResidual (fun x ↦ lam * x) gPrev] α ↔
      α = ![1 / (1 - lam), -lam / (1 - lam)] := by
  have hswap : ![andersonResidual (fun x ↦ lam * x) (lam * gPrev),
      andersonResidual (fun x ↦ lam * x) gPrev] = ![andersonResidual (fun x ↦ lam * x) gPrev,
      andersonResidual (fun x ↦ lam * x) (lam * gPrev)] ∘ Equiv.swap 0 1 := by
    ext i; fin_cases i <;> rfl
  rw [hswap, isAndersonMinimizer_comp_equiv_iff,
    isAndersonMinimizer_scalarLinear_fin_two_iff hlam1 hg]; refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · ext i; fin_cases i; · simpa using congrFun h 1
    · simpa using congrFun h 0
  · ext i; fin_cases i <;> simp [h]
/-- One-step exactness for $T(x) = \lambda x$ ($\lambda \ne 1$) with depth-$1$ Anderson weights. -/
theorem andersonStep_scalarLinear_fin_two_one {lam : ℝ} (hlam1 : lam ≠ 1) (gPrev : ℝ) :
    IsAffineWeight ![-lam / (1 - lam), 1 / (1 - lam)] ∧
      andersonStep (fun x : ℝ ↦ lam * x) ![gPrev, lam * gPrev]
        ![-lam / (1 - lam), 1 / (1 - lam)] 1 = 0 := by
  have h1m : 1 - lam ≠ 0 := sub_ne_zero.mpr hlam1.symm
  refine ⟨by rw [isAffineWeight_iff, Fin.sum_univ_two]; simp only [Matrix.cons_val_zero,
    Matrix.cons_val_one]; field_simp [h1m]; ring, ?_⟩; rw [andersonStep_one, Fin.sum_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul]; field_simp [h1m]; ring
/-- One-step exactness for $T(x) = g^\star + \lambda (x - g^\star)$ with $\lambda \ne 1$. -/
theorem andersonStep_scalarAffine_fin_two_one {lam : ℝ} (hlam1 : lam ≠ 1) (gStar gPrev : ℝ) :
    andersonStep (fun x : ℝ ↦ gStar + lam * (x - gStar))
      ![gPrev, gStar + lam * (gPrev - gStar)] ![-lam / (1 - lam), 1 / (1 - lam)] 1 = gStar := by
  have h1m : 1 - lam ≠ 0 := sub_ne_zero.mpr hlam1.symm; rw [andersonStep_one, Fin.sum_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul]; field_simp [h1m]; ring
/-- Both entries of $(-\lambda/(1-\lambda), 1/(1-\lambda))$ are positive iff $\lambda < 0$. -/
theorem scalarLinear_weights_pos_iff (lam : ℝ) :
    (0 < -lam / (1 - lam) ∧ 0 < 1 / (1 - lam)) ↔ lam < 0 := by
  refine ⟨fun ⟨h₀, h₁⟩ ↦ ?_, fun hlam ↦ ⟨div_pos (neg_pos.mpr hlam) (by linarith),
    div_pos one_pos (by linarith)⟩⟩
  linarith [(div_pos_iff_of_pos_right (by rwa [one_div, inv_pos] at h₁)).mp h₀]
/-- Simplex-constrained (EDIIS) depth-$1$ characterization for $0 < \lambda < 1$, $g_{\mathrm{prev}}
\ne 0$: clamping onto the simplex uniquely selects $(0, 1)$. -/
theorem isSimplexAndersonMinimizer_scalarLinear_fin_two_iff
    {lam gPrev : ℝ} (hlam0 : 0 < lam) (hlam1 : lam < 1) (hg : gPrev ≠ 0) (α : Fin 2 → ℝ) :
    IsSimplexAndersonMinimizer (LinearMap.mul ℝ ℝ) ![andersonResidual (fun x ↦ lam * x) gPrev,
      andersonResidual (fun x ↦ lam * x) (lam * gPrev)] α ↔ α = ![0, 1] := by
  obtain ⟨hne, hweight⟩ := andersonOneWeight_scalarLinear_pair hlam1.ne hg
  set w₀ := andersonResidual (fun x ↦ lam * x) gPrev
  set w₁ := andersonResidual (fun x ↦ lam * x) (lam * gPrev)
  have hgt1 : 1 ≤ andersonOneWeight (LinearMap.mul ℝ ℝ) w₀ w₁ := by
    rw [hweight, le_div_iff₀ (sub_pos.mpr hlam1)]; linarith
  have hediis : ediisOneWeight (LinearMap.mul ℝ ℝ) w₀ w₁ = 1 := by
    rw [ediisOneWeight_eq_max_min, min_eq_left hgt1, max_eq_right zero_le_one]
  refine ⟨fun hα ↦ ?_, fun h ↦ h ▸ by simpa [hediis] using
    isSimplexAndersonMinimizer_ediisOneWeight isInnerProductForm_mul_real w₀ w₁⟩
  have hα' : IsSimplexAndersonMinimizer (LinearMap.mul ℝ ℝ) ![w₀, w₁] ![α 0, α 1] := by
    convert hα using 1; ext i; fin_cases i <;> rfl
  have h1 := (eq_ediisOneWeight_of_isSimplexAndersonMinimizer isInnerProductForm_mul_real hne hα'
    ).trans hediis
  have h0 := (eq_one_sub_ediisOneWeight_of_isSimplexAndersonMinimizer
    isInnerProductForm_mul_real hne hα').trans (by rw [hediis, sub_self])
  ext i; fin_cases i <;> assumption

/-- Contractive scalar continuous linear operator $T(x) = \frac{1}{2} x$ on $\mathbb{R}$. -/
noncomputable def scalarHalfOp : ℝ →L[ℝ] ℝ := (1 / 2 : ℝ) • ContinuousLinearMap.id ℝ ℝ
theorem scalarHalfOp_def : scalarHalfOp = (1 / 2 : ℝ) • ContinuousLinearMap.id ℝ ℝ := by rfl
@[simp, grind =] theorem scalarHalfOp_apply (x : ℝ) : scalarHalfOp x = 2⁻¹ * x := by
  simp [scalarHalfOp_def]
/-- The spectrum of `scalarHalfOp` over $\mathbb{R}$ is the singleton $\{1 / 2\}$. -/
theorem spectrum_scalarHalfOp : spectrum ℝ scalarHalfOp = {(1 / 2 : ℝ)} := by
  ext μ; rw [spectrum.mem_iff, Set.mem_singleton_iff]
  have hsub : algebraMap ℝ (ℝ →L[ℝ] ℝ) μ - scalarHalfOp = (μ - 1 / 2) • (1 : ℝ →L[ℝ] ℝ) :=
    ContinuousLinearMap.ext fun x ↦ by
      rw [Algebra.algebraMap_eq_smul_one]
      change μ * x - scalarHalfOp x = (μ - 1 / 2) * x; rw [scalarHalfOp_apply]; ring
  rw [hsub]; refine ⟨fun hnot ↦ ?_, fun h ↦ h ▸ not_isUnit_of_map_eq_zero (v := (1 : ℝ))
    one_ne_zero (by rw [sub_self, zero_smul]; rfl)⟩
  by_contra hne; have hd : μ - 1 / 2 ≠ 0 := sub_ne_zero.mpr hne
  exact hnot ⟨⟨_, (μ - 1 / 2)⁻¹ • (1 : ℝ →L[ℝ] ℝ),
    by rw [smul_mul_assoc, mul_smul_comm, mul_one, smul_smul, mul_inv_cancel₀ hd, one_smul],
    by rw [smul_mul_assoc, mul_smul_comm, mul_one, smul_smul, inv_mul_cancel₀ hd, one_smul]⟩, rfl⟩
/-- The greatest absolute value in the spectrum of `scalarHalfOp` equals $1 / 2$. -/
theorem isGreatest_abs_spectrum_scalarHalfOp :
    IsGreatest (abs '' spectrum ℝ scalarHalfOp) (1 / 2) := by
  rw [spectrum_scalarHalfOp, Set.image_singleton, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  exact isGreatest_singleton
/-- Picard trajectory $g_k = T^k(2)$ of `scalarHalfOp` starting from $g_0 = 2$. -/
noncomputable def scalarHalfPicard (k : ℕ) : ℝ := (scalarHalfOp^[k]) 2
theorem scalarHalfPicard_def : scalarHalfPicard = fun k : ℕ ↦ (scalarHalfOp^[k]) 2 := by rfl
@[simp, grind =] theorem scalarHalfPicard_apply (k : ℕ) :
    scalarHalfPicard k = (scalarHalfOp^[k]) 2 := by rfl
/-- Closed-form geometric formula $g_k = (1 / 2)^k \cdot 2$ for `scalarHalfPicard`. -/
theorem scalarHalfPicard_eq_pow (k : ℕ) : scalarHalfPicard k = (1 / 2 : ℝ) ^ k * 2 := by
  rw [scalarHalfPicard_apply]; induction k with
  | zero => simp
  | succ n ih => rw [Function.iterate_succ_apply', ih, scalarHalfOp_apply, pow_succ]; ring
/-- Counterexample in $d = 1$: along `scalarHalfPicard` for every $k \ge 1$, the unique depth-$1$
Anderson minimizer is $(2, -1)$ in `andersonWindow` order and $(-1, 2)$ in chronological order, so
one weight is $-1 < 0$ and `andersonGeometricWeight (1 / 2) 1` is never optimal. -/
theorem scalarLinearNotGeometricMinimizer {k : ℕ} (hk : 1 ≤ k) :
    let e : Fin (min k 1 + 1) ≃ Fin 2 := finCongr (Nat.succ_inj.mpr (Nat.min_eq_right hk))
    (∀ α : Fin (min k 1 + 1) → ℝ, IsAndersonMinimizer (LinearMap.mul ℝ ℝ)
      (fun j ↦ andersonResidual scalarHalfOp (andersonWindow scalarHalfPicard 1 k j)) α ↔
      α = ![2, -1] ∘ e) ∧
    ¬ IsAndersonMinimizer (LinearMap.mul ℝ ℝ)
      (fun j ↦ andersonResidual scalarHalfOp (andersonWindow scalarHalfPicard 1 k j))
      (andersonGeometricWeight (1 / 2) 1 ∘ e) ∧
    (∀ α : Fin 2 → ℝ, IsAndersonMinimizer (LinearMap.mul ℝ ℝ)
      ![andersonResidual scalarHalfOp (scalarHalfPicard (k - 1)),
        andersonResidual scalarHalfOp (scalarHalfPicard k)] α ↔ α = ![-1, 2]) ∧
    ¬ IsAndersonMinimizer (LinearMap.mul ℝ ℝ)
      ![andersonResidual scalarHalfOp (scalarHalfPicard (k - 1)),
        andersonResidual scalarHalfOp (scalarHalfPicard k)]
      (andersonGeometricWeight (1 / 2) 1) := by
  intro e; have hprev : scalarHalfPicard (k - 1) ≠ 0 := by rw [scalarHalfPicard_eq_pow]; positivity
  have hcurr : scalarHalfPicard k = (1 / 2 : ℝ) * scalarHalfPicard (k - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hk]
    rw [scalarHalfPicard_eq_pow, scalarHalfPicard_eq_pow, pow_succ]; ring
  have hhalf : (1 / 2 : ℝ) ≠ 1 := by norm_num
  have hfn : (scalarHalfOp : ℝ → ℝ) = fun x ↦ (1 / 2 : ℝ) * x := by
    ext x; rw [scalarHalfOp_apply]; norm_num
  set r₀ := andersonResidual scalarHalfOp (scalarHalfPicard (k - 1))
  set r₁ := andersonResidual scalarHalfOp (scalarHalfPicard k)
  have hchrono : ∀ α : Fin 2 → ℝ, IsAndersonMinimizer (LinearMap.mul ℝ ℝ) ![r₀, r₁] α ↔
      α = ![-1, 2] := fun α ↦ by
    dsimp only [r₀, r₁]; rw [hfn, hcurr, isAndersonMinimizer_scalarLinear_fin_two_iff hhalf hprev α]
    exact iff_of_eq (congrArg (α = ·) (by ext i; fin_cases i <;> norm_num))
  have hrev2 : ∀ β : Fin 2 → ℝ, IsAndersonMinimizer (LinearMap.mul ℝ ℝ) ![r₁, r₀] β ↔
      β = ![2, -1] := fun β ↦ by
    dsimp only [r₀, r₁]; rw [hfn, hcurr,
      isAndersonMinimizer_scalarLinear_rev_fin_two_iff hhalf hprev β]
    exact iff_of_eq (congrArg (β = ·) (by ext i; fin_cases i <;> norm_num))
  have hwin : (fun j ↦ andersonResidual scalarHalfOp (andersonWindow scalarHalfPicard 1 k j)) =
      ![r₁, r₀] ∘ e := by
    ext j; rcases Fin.exists_fin_two.mp ⟨e j, rfl⟩ with hj0 | hj1
    · simp [r₁, Function.comp_apply, hj0, andersonWindow_apply,
        show j.1 = 0 from congrArg Fin.val hj0]
    · simp [r₀, Function.comp_apply, hj1, andersonWindow_apply,
        show j.1 = 1 from congrArg Fin.val hj1]
  have hrev : ∀ α, IsAndersonMinimizer (LinearMap.mul ℝ ℝ)
      (fun j ↦ andersonResidual scalarHalfOp (andersonWindow scalarHalfPicard 1 k j)) α ↔
      α = ![2, -1] ∘ e := fun α ↦ by
    rw [hwin, isAndersonMinimizer_comp_equiv_iff, hrev2]
    exact ⟨fun h ↦ by ext j; simpa using congrFun h (e j),
      fun h ↦ by ext i; simpa using congrFun h (e.symm i)⟩
  refine ⟨hrev, fun hg ↦ ?_, hchrono, fun hg ↦ ?_⟩
  · have hval := congrFun ((hrev _).mp hg) (e.symm 1)
    simp only [Function.comp_apply, Equiv.apply_symm_apply] at hval
    linarith [andersonGeometricWeight_pos (by norm_num : (0 : ℝ) < 1 / 2) 1 1,
      show (![(2 : ℝ), -1] : Fin 2 → ℝ) 1 = -1 from rfl]
  · linarith [congrFun ((hchrono _).mp hg) 0,
      andersonGeometricWeight_pos (by norm_num : (0 : ℝ) < 1 / 2) 1 0,
      show (![(-1 : ℝ), 2] : Fin 2 → ℝ) 0 = -1 from rfl]

/-! ### Orthogonal-residual equivalence and continuous linear spectral realization -/
/-- For pairwise orthogonal $w_j$ with $\|w_j\|^2 = c / r^j$, $\|\sum_{j=0}^{m} \alpha_j w_j\|^2 =
c \cdot \mathrm{andersonWeightedVarObj}(r, \alpha)$. -/
theorem norm_affineComb_sq_eq_weightedVarObj {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] {m : ℕ} {w : Fin (m + 1) → H} {c r : ℝ}
    (horth : Pairwise fun i j ↦ inner ℝ (w i) (w j) = 0)
    (hnorm : ∀ j : Fin (m + 1), ‖w j‖ ^ 2 = c / r ^ (j : ℕ)) (α : Fin (m + 1) → ℝ) :
    ‖affineComb w α‖ ^ 2 = c * andersonWeightedVarObj r α := by
  have hsmul : Pairwise fun i j ↦ inner ℝ (α i • w i) (α j • w j) = 0 := fun i j hij ↦ by
    dsimp only; rw [real_inner_smul_left, real_inner_smul_right, horth hij, mul_zero, mul_zero]
  rw [affineComb_def,
    TauCeti.norm_sum_sq_eq_sum_norm_sq_of_pairwise_inner_eq_zero (fun i _ j _ hij ↦ hsmul hij),
    andersonWeightedVarObj_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by
    rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, hnorm j]; ring
/-- Unique unconstrained Anderson optimality of `andersonGeometricWeight r m` for pairwise
orthogonal residuals with $\|w_j\|^2 = c / r^j$ ($c > 0$, $r > 0$). -/
theorem isAndersonMinimizer_orthogonal_iff_eq_andersonGeometricWeight {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] {m : ℕ} {w : Fin (m + 1) → H} {c r : ℝ}
    (horth : Pairwise fun i j ↦ inner ℝ (w i) (w j) = 0)
    (hnorm : ∀ j : Fin (m + 1), ‖w j‖ ^ 2 = c / r ^ (j : ℕ))
    (hc : 0 < c) (hr : 0 < r) (α : Fin (m + 1) → ℝ) :
    IsAndersonMinimizer (innerₗ H) w α ↔ α = andersonGeometricWeight r m := by
  refine ⟨fun hα ↦ ?_, fun h ↦ h ▸ ⟨isAffineWeight_andersonGeometricWeight hr m, fun α' hα' ↦ ?_⟩⟩
  · have hsq := pow_le_pow_left₀ (norm_nonneg _) (by
      simpa [formNorm_innerₗ] using hα.formNorm_le (isAffineWeight_andersonGeometricWeight hr m)) 2
    rw [norm_affineComb_sq_eq_weightedVarObj horth hnorm,
      norm_affineComb_sq_eq_weightedVarObj horth hnorm] at hsq
    exact (andersonWeightedVarObj_le_min_iff hr hα.isAffineWeight).mp (le_of_mul_le_mul_left hsq hc)
  · rw [formNorm_innerₗ, formNorm_innerₗ]
    have hsq : ‖affineComb w (andersonGeometricWeight r m)‖ ^ 2 ≤ ‖affineComb w α'‖ ^ 2 := by
      rw [norm_affineComb_sq_eq_weightedVarObj horth hnorm,
        norm_affineComb_sq_eq_weightedVarObj horth hnorm]
      exact mul_le_mul_of_nonneg_left ((andersonWeightedVarObj_andersonGeometricWeight hr m
        ).trans_le ((isLeast_andersonWeightedVarObj hr m).2 ⟨α', hα', rfl⟩)) hc.le
    exact nonneg_le_nonneg_of_sq_le_sq (norm_nonneg _) (by simpa [sq] using hsq)
/-- Unique simplex-constrained Anderson optimality of `andersonGeometricWeight r m` for pairwise
orthogonal residuals with $\|w_j\|^2 = c / r^j$ ($c > 0$, $r > 0$). -/
theorem isSimplexAndersonMinimizer_orthogonal_iff_eq_andersonGeometricWeight {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] {m : ℕ} {w : Fin (m + 1) → H} {c r : ℝ}
    (horth : Pairwise fun i j ↦ inner ℝ (w i) (w j) = 0)
    (hnorm : ∀ j : Fin (m + 1), ‖w j‖ ^ 2 = c / r ^ (j : ℕ))
    (hc : 0 < c) (hr : 0 < r) (α : Fin (m + 1) → ℝ) :
    IsSimplexAndersonMinimizer (innerₗ H) w α ↔ α = andersonGeometricWeight r m := by
  refine ⟨fun hα ↦ ?_, fun h ↦ h ▸
    ((isAndersonMinimizer_orthogonal_iff_eq_andersonGeometricWeight horth hnorm hc hr _).mpr
      rfl).isSimplexAndersonMinimizer_of_nonneg fun j ↦ (andersonGeometricWeight_pos hr m j).le⟩
  have hsq := pow_le_pow_left₀ (norm_nonneg _)
    (by simpa [formNorm_innerₗ] using hα.formNorm_le (isProbDist_andersonGeometricWeight hr m)) 2
  rw [norm_affineComb_sq_eq_weightedVarObj horth hnorm,
    norm_affineComb_sq_eq_weightedVarObj horth hnorm] at hsq
  exact (andersonWeightedVarObj_le_min_iff hr hα.isAffineWeight).mp (le_of_mul_le_mul_left hsq hc)

private noncomputable abbrev eVec {n : ℕ} (i : Fin n) : EuclideanSpace ℝ (Fin n) :=
  EuclideanSpace.single i (1 : ℝ)
private abbrev shiftIdx₀ (m : ℕ) (k : Fin (m + 1)) : Fin (m + 3) := ⟨k.1, by omega⟩
private abbrev shiftIdx₁ (m : ℕ) (k : Fin (m + 1)) : Fin (m + 3) := ⟨k.1 + 1, by omega⟩
private noncomputable def shiftBlockCLM (m : ℕ) (r : ℝ) :
    EuclideanSpace ℝ (Fin (m + 3)) →L[ℝ] EuclideanSpace ℝ (Fin (m + 3)) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x ↦ ∑ k : Fin (m + 1), (Real.sqrt r * x (shiftIdx₀ m k)) • eVec (shiftIdx₁ m k)
      map_add' := fun x y ↦ by simp only [PiLp.add_apply, mul_add, add_smul, Finset.sum_add_distrib]
      map_smul' := fun c x ↦ by
        simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.smul_sum]
        exact Finset.sum_congr rfl fun k _ ↦ by rw [← mul_smul]; congr 1; ring }
private noncomputable def lastProjCLM (m : ℕ) :
    EuclideanSpace ℝ (Fin (m + 3)) →L[ℝ] EuclideanSpace ℝ (Fin (m + 3)) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x ↦ x (Fin.last (m + 2)) • eVec (Fin.last (m + 2))
      map_add' := fun x y ↦ by simp [add_smul]
      map_smul' := fun c x ↦ by simp [mul_smul] }
private lemma clm_ext_single {n : ℕ} {A B : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)}
    (h : ∀ i : Fin n, A (eVec i) = B (eVec i)) : A = B := ContinuousLinearMap.ext fun x ↦ by
  have hx : x = ∑ i : Fin n, x i • eVec i := by ext j; simp [eVec, Pi.single_apply]
  rw [hx, map_sum, map_sum]; exact Finset.sum_congr rfl fun i _ ↦ by rw [map_smul, map_smul, h i]
private lemma shiftBlockCLM_single_lt (m : ℕ) (r : ℝ) {i : Fin (m + 3)} (hi : i.1 ≤ m) :
    shiftBlockCLM m r (eVec i) = Real.sqrt r • eVec ⟨i.1 + 1, by omega⟩ := by
  let k₀ : Fin (m + 1) := ⟨i.1, Nat.lt_succ_of_le hi⟩
  change (∑ k : Fin (m + 1), (Real.sqrt r * (eVec i) (shiftIdx₀ m k)) • eVec (shiftIdx₁ m k)) = _
  rw [Finset.sum_eq_single k₀]
  · rw [show shiftIdx₀ m k₀ = i from Fin.ext rfl,
      show shiftIdx₁ m k₀ = ⟨i.1 + 1, by omega⟩ from Fin.ext rfl, PiLp.single_eq_same, mul_one]
  · intro k _ hk
    have hne : shiftIdx₀ m k ≠ i := fun h ↦
      hk (Fin.ext (by have hv : k.1 = i.1 := congrArg Fin.val h; exact hv))
    rw [PiLp.single_eq_of_ne (p := 2) hne, mul_zero, zero_smul]
  · exact fun h ↦ False.elim (h (Finset.mem_univ k₀))
private lemma shiftBlockCLM_single_ge (m : ℕ) (r : ℝ) {i : Fin (m + 3)} (hi : m + 1 ≤ i.1) :
    shiftBlockCLM m r (eVec i) = 0 := by
  change (∑ k : Fin (m + 1), (Real.sqrt r * (eVec i) (shiftIdx₀ m k)) • eVec (shiftIdx₁ m k)) = 0
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  have hne : shiftIdx₀ m k ≠ i := fun h ↦ by have hv : k.1 = i.1 := congrArg Fin.val h; omega
  rw [PiLp.single_eq_of_ne (p := 2) hne, mul_zero, zero_smul]
private lemma lastProjCLM_single_last (m : ℕ) :
    lastProjCLM m (eVec (Fin.last (m + 2))) = eVec (Fin.last (m + 2)) := by
  let idx := Fin.last (m + 2)
  change (eVec idx idx) • eVec idx = _; rw [PiLp.single_eq_same, one_smul]
private lemma lastProjCLM_single_ne (m : ℕ) {i : Fin (m + 3)} (hi : i ≠ Fin.last (m + 2)) :
    lastProjCLM m (eVec i) = 0 := by
  change (eVec i (Fin.last (m + 2))) • eVec (Fin.last (m + 2)) = 0
  rw [PiLp.single_eq_of_ne (p := 2) (Ne.symm hi), zero_smul]
private lemma lastProjCLM_algebra (m : ℕ) (r : ℝ) :
    lastProjCLM m * lastProjCLM m = lastProjCLM m ∧
      lastProjCLM m * shiftBlockCLM m r = 0 ∧ shiftBlockCLM m r * lastProjCLM m = 0 := by
  refine ⟨clm_ext_single fun i ↦ ?_, clm_ext_single fun i ↦ ?_, clm_ext_single fun i ↦ ?_⟩
  · change lastProjCLM m (lastProjCLM m (eVec i)) = _; by_cases h : i = Fin.last (m + 2)
    · subst h; rw [lastProjCLM_single_last, lastProjCLM_single_last]
    · rw [lastProjCLM_single_ne m h, map_zero]
  · change lastProjCLM m (shiftBlockCLM m r (eVec i)) = 0; by_cases hi : i.1 ≤ m
    · rw [shiftBlockCLM_single_lt m r hi, map_smul, lastProjCLM_single_ne m, smul_zero]
      intro h; have hv : i.1 + 1 = m + 2 := congrArg Fin.val h; omega
    · rw [shiftBlockCLM_single_ge m r (by omega), map_zero]
  · change shiftBlockCLM m r (lastProjCLM m (eVec i)) = 0; by_cases h : i = Fin.last (m + 2)
    · subst h; rw [lastProjCLM_single_last]; exact shiftBlockCLM_single_ge m r (by simp)
    · rw [lastProjCLM_single_ne m h, map_zero]
private lemma shiftBlockCLM_pow_zero (m : ℕ) (r : ℝ) : shiftBlockCLM m r ^ (m + 2) = 0 := by
  have hkill : ∀ (q : ℕ) (i : Fin (m + 3)), m + 2 ≤ i.1 + (q + 1) →
      (shiftBlockCLM m r ^ (q + 1)) (eVec i) = 0 := fun q ↦ by
    induction q with
    | zero => intro i hi; rw [pow_one]; exact shiftBlockCLM_single_ge m r (by omega)
    | succ q ih =>
      intro i hi; rw [pow_succ (shiftBlockCLM m r) (q + 1)]
      change (shiftBlockCLM m r ^ (q + 1)) (shiftBlockCLM m r (eVec i)) = 0; by_cases hle : i.1 ≤ m
      · rw [shiftBlockCLM_single_lt m r hle, map_smul,
          ih ⟨i.1 + 1, by omega⟩ (by simp only; omega), smul_zero]
      · rw [shiftBlockCLM_single_ge m r (by omega), map_zero]
  exact clm_ext_single fun i ↦ hkill (m + 1) i (by omega)

/-- Continuous linear spectral and Picard realization of `andersonGeometricWeight` on
$\mathbb{R}^{m + 3}$ with $\sigma_{\mathbb{R}}(T) = \{0, r\}$ and spectral radius $r > 0$. -/
theorem exists_linearOp_spectrum_and_geometricMinimizer (m : ℕ) {r : ℝ} (hr : 0 < r) :
    ∃ (T : EuclideanSpace ℝ (Fin (m + 3)) →L[ℝ] EuclideanSpace ℝ (Fin (m + 3)))
      (u₀ : EuclideanSpace ℝ (Fin (m + 3))),
      let u : ℕ → EuclideanSpace ℝ (Fin (m + 3)) := fun k ↦ (T^[k]) u₀
      spectrum ℝ T = {0, r} ∧ IsGreatest (abs '' spectrum ℝ T) r ∧
      (∀ k : ℕ, u (k + 1) = T (u k)) ∧ ∀ α : Fin (m + 1) → ℝ,
        IsAndersonMinimizer (innerₗ (EuclideanSpace ℝ (Fin (m + 3))))
          (fun j ↦ andersonResidual T
            (andersonWindow u m m (finCongr (congrArg (· + 1) (min_self m).symm) j))) α ↔
          α = andersonGeometricWeight r m := by
  let H := EuclideanSpace ℝ (Fin (m + 3))
  set N : H →L[ℝ] H := shiftBlockCLM m r; set P : H →L[ℝ] H := lastProjCLM m
  let Q : H →L[ℝ] H := 1 - P; let T : H →L[ℝ] H := N + r • P
  let u₀ : H := ∑ t : Fin (m + 2), (-(Real.sqrt r) ^ t.1) • eVec ⟨t.1, Nat.lt_succ_of_lt t.2⟩
  obtain ⟨hPP, hPN, hNP⟩ := lastProjCLM_algebra m r; have hNnil : N ^ (m + 2) = 0 :=
    shiftBlockCLM_pow_zero m r
  have hQP : Q * P = 0 := by rw [show Q = 1 - P from rfl, sub_mul, one_mul, hPP, sub_self]
  have hPQ : P * Q = 0 := by rw [show Q = 1 - P from rfl, mul_sub, mul_one, hPP, sub_self]
  have hQQ : Q * Q = Q := by rw [show Q = 1 - P from rfl, mul_sub, mul_one, hQP, sub_zero]
  have hQN : Q * N = N := by rw [show Q = 1 - P from rfl, sub_mul, one_mul, hPN, sub_zero]
  have hNQ : N * Q = N := by rw [show Q = 1 - P from rfl, mul_sub, mul_one, hNP, sub_zero]
  have hspec : spectrum ℝ T = {0, r} := by
    ext μ; rw [spectrum.mem_iff, Set.mem_insert_iff, Set.mem_singleton_iff]; constructor
    · intro hnot; by_contra hmem; push Not at hmem; obtain ⟨hμ0, hμr⟩ := hmem; apply hnot
      have hμr' : μ - r ≠ 0 := sub_ne_zero.mpr hμr
      let S : H →L[ℝ] H :=
        (∑ q ∈ Finset.range (m + 2), (μ⁻¹ ^ (q + 1)) • (Q * N ^ q)) + (μ - r)⁻¹ • P
      have hA : algebraMap ℝ (H →L[ℝ] H) μ - T = (μ • Q - N) + (μ - r) • P := by
        rw [Algebra.algebraMap_eq_smul_one]
        change μ • (1 : H →L[ℝ] H) - (N + r • P) = (μ • (1 - P) - N) + (μ - r) • P
        rw [smul_sub, sub_smul]; abel
      have htele : (μ • Q - N) * ∑ q ∈ Finset.range (m + 2), (μ⁻¹ ^ (q + 1)) • (Q * N ^ q) = Q := by
        rw [Finset.mul_sum]
        have hstep : ∀ q : ℕ, (μ • Q - N) * ((μ⁻¹ ^ (q + 1)) • (Q * N ^ q)) =
            (μ⁻¹ ^ q) • (Q * N ^ q) - (μ⁻¹ ^ (q + 1)) • (Q * N ^ (q + 1)) := fun q ↦ by
          have hNs : N * (Q * N ^ q) = Q * N ^ (q + 1) := by
            rw [← mul_assoc, hNQ, ← pow_succ', pow_succ', ← mul_assoc, hQN]
          have hsc : μ * μ⁻¹ ^ (q + 1) = μ⁻¹ ^ q := by
            rw [pow_succ', ← mul_assoc, mul_inv_cancel₀ hμ0, one_mul]
          rw [mul_smul_comm, sub_mul, smul_mul_assoc, ← mul_assoc Q Q, hQQ, hNs, smul_sub,
            smul_smul, mul_comm (μ⁻¹ ^ (q + 1)) μ, hsc]
        simp_rw [hstep]
        rw [Finset.sum_range_sub' (fun q ↦ (μ⁻¹ ^ q) • (Q * N ^ q)) (m + 2)]; simp [hNnil]
      have hmul₁ : (algebraMap ℝ (H →L[ℝ] H) μ - T) * S = 1 := by
        rw [hA]; simp only [S, add_mul, mul_add]
        have hc₁ : (μ • Q - N) * ((μ - r)⁻¹ • P) = 0 := by
          rw [mul_smul_comm, sub_mul, smul_mul_assoc, hQP, hNP, smul_zero, sub_zero, smul_zero]
        have hc₂ :
            ((μ - r) • P) * ∑ q ∈ Finset.range (m + 2), (μ⁻¹ ^ (q + 1)) • (Q * N ^ q) = 0 := by
          rw [smul_mul_assoc, Finset.mul_sum, Finset.sum_eq_zero (fun q _ ↦ by
            rw [mul_smul_comm, ← mul_assoc, hPQ, zero_mul, smul_zero]), smul_zero]
        have hc₃ : ((μ - r) • P) * ((μ - r)⁻¹ • P) = P := by
          rw [smul_mul_assoc, mul_smul_comm, hPP, smul_smul, mul_inv_cancel₀ hμr', one_smul]
        rw [htele, hc₁, hc₂, hc₃]; simp [Q]
      have hcQP : Commute Q P := hQP.trans hPQ.symm; have hcQN : Commute Q N := hQN.trans hNQ.symm
      have hcPN : Commute P N := hPN.trans hNP.symm
      have hcAQ : Commute (algebraMap ℝ (H →L[ℝ] H) μ - T) Q := hA ▸
        (((Commute.refl Q).smul_left μ).sub_left hcQN.symm).add_left (hcQP.symm.smul_left _)
      have hcAN : Commute (algebraMap ℝ (H →L[ℝ] H) μ - T) N := hA ▸
        ((hcQN.smul_left μ).sub_left (Commute.refl N)).add_left (hcPN.smul_left _)
      have hcAP : Commute (algebraMap ℝ (H →L[ℝ] H) μ - T) P := hA ▸
        ((hcQP.smul_left μ).sub_left hcPN.symm).add_left ((Commute.refl P).smul_left _)
      have hcomm : Commute (algebraMap ℝ (H →L[ℝ] H) μ - T) S :=
        (Commute.sum_right _ _ _ fun q _ ↦ (hcAQ.mul_right (hcAN.pow_right q)).smul_right _
          ).add_right (hcAP.smul_right _)
      exact ⟨⟨_, S, hmul₁, hcomm.symm.trans hmul₁⟩, rfl⟩
    · rintro (hμ | hμ) <;> rw [hμ]
      · refine not_isUnit_of_map_eq_zero (v := eVec (⟨m + 1, by omega⟩ : Fin (m + 3)))
          ((PiLp.single_eq_zero_iff 2 _).not.mpr one_ne_zero) ?_
        have hP0 := lastProjCLM_single_ne m (i := ⟨m + 1, by omega⟩) fun h ↦ by
          have hv : m + 1 = m + 2 := congrArg Fin.val h; omega
        rw [Algebra.algebraMap_eq_smul_one, zero_smul, zero_sub]; change -(N _ + r • P _) = 0
        rw [shiftBlockCLM_single_ge m r (le_refl _), hP0, smul_zero, add_zero, neg_zero]
      · refine not_isUnit_of_map_eq_zero (v := eVec (Fin.last (m + 2)))
          ((PiLp.single_eq_zero_iff 2 _).not.mpr one_ne_zero) ?_
        rw [Algebra.algebraMap_eq_smul_one]
        change r • eVec (Fin.last (m + 2)) - (N _ + r • P _) = 0
        rw [shiftBlockCLM_single_ge m r (by simp), lastProjCLM_single_last m, zero_add, sub_self]
  have hgreat : IsGreatest (abs '' spectrum ℝ T) r := by
    rw [hspec]; refine ⟨⟨r, by simp, abs_of_pos hr⟩, fun _ ⟨x, hx, hval⟩ ↦ ?_⟩
    rw [← hval]; rcases hx with rfl | rfl <;> simp [abs_of_pos hr, hr.le]
  have hres₀ : T u₀ - u₀ = eVec (0 : Fin (m + 3)) := by
    have hPu₀ : P u₀ = 0 := by
      simp only [u₀, map_sum, map_smul]; refine Finset.sum_eq_zero fun t _ ↦ ?_
      rw [lastProjCLM_single_ne m (fun h ↦ by have hv : t.1 = m + 2 := congrArg Fin.val h; omega),
        smul_zero]
    have hNu₀ : N u₀ = ∑ k : Fin (m + 1), (-(Real.sqrt r) ^ (k.1 + 1)) • eVec (shiftIdx₁ m k) := by
      simp only [u₀, map_sum, map_smul]; rw [Fin.sum_univ_castSucc]
      have hlast : (-(Real.sqrt r) ^ (Fin.last (m + 1)).1) •
          N (eVec ⟨(Fin.last (m + 1)).1, Nat.lt_succ_of_lt (Fin.last (m + 1)).2⟩) = 0 := by
        rw [shiftBlockCLM_single_ge m r (by simp), smul_zero]
      rw [hlast, add_zero]; refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [shiftBlockCLM_single_lt m r (by rw [Fin.val_castSucc]; omega), smul_smul]
      simp only [Fin.val_castSucc]; rw [show (⟨k.1 + 1, _⟩ : Fin (m + 3)) = shiftIdx₁ m k from
        Fin.ext rfl, pow_succ]; congr 1; ring
    have hu₀_split : u₀ = -eVec (0 : Fin (m + 3)) +
        ∑ k : Fin (m + 1), (-(Real.sqrt r) ^ (k.1 + 1)) • eVec (shiftIdx₁ m k) := by
      simp only [u₀]; rw [Fin.sum_univ_succ]; congr 1; simp
    have hTu₀ : T u₀ = N u₀ := by change N u₀ + r • P u₀ = N u₀; rw [hPu₀, smul_zero, add_zero]
    rw [hTu₀, hNu₀, hu₀_split]; abel
  have hT_iter_e0 : ∀ (t : ℕ) (ht : t ≤ m + 1),
      (T^[t]) (eVec (0 : Fin (m + 3))) = (Real.sqrt r) ^ t • eVec ⟨t, by omega⟩ := fun t ↦ by
    induction t with
    | zero => intro _; simp
    | succ t ih =>
      intro ht; rw [Function.iterate_succ_apply', ih (by omega), map_smul]
      have hPt := lastProjCLM_single_ne m (i := ⟨t, by omega⟩) fun h ↦ by
        have hv : t = m + 2 := congrArg Fin.val h; omega
      have hTe : T (eVec ⟨t, by omega⟩) = Real.sqrt r • eVec ⟨t + 1, by omega⟩ := by
        change N _ + r • P _ = _
        rw [shiftBlockCLM_single_lt m r (by simp only; omega), hPt, smul_zero, add_zero]
      rw [hTe, smul_smul, pow_succ, mul_comm]
  have hres_iter : ∀ (t : ℕ) (ht : t ≤ m + 1), andersonResidual T ((T^[t]) u₀) =
      (Real.sqrt r) ^ t • eVec ⟨t, by omega⟩ := fun t ht ↦ by
    have hcomm : ∀ n : ℕ, T ((T^[n]) u₀) - (T^[n]) u₀ = (T^[n]) (T u₀ - u₀) := fun n ↦ by
      induction n with
      | zero => simp
      | succ n ihn =>
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← map_sub, ihn]
    rw [andersonResidual_apply, hcomm t, hres₀, hT_iter_e0 t ht]
  refine ⟨T, u₀, hspec, hgreat, fun k ↦ Function.iterate_succ_apply' T k u₀, fun α ↦ ?_⟩
  set e : Fin (m + 1) ≃ Fin (min m m + 1) := finCongr (congrArg (· + 1) (min_self m).symm)
  set w : Fin (m + 1) → H := fun j ↦
    andersonResidual T (andersonWindow (fun k ↦ (T^[k]) u₀) m m (e j))
  have hw_eq : ∀ j : Fin (m + 1), w j = (Real.sqrt r) ^ (m - j.1) • eVec ⟨m - j.1, by omega⟩ :=
    fun j ↦ by
      simp only [w, andersonWindow_apply, show (e j).1 = j.1 from rfl]
      exact hres_iter (m - j.1) (by omega)
  have horth : Pairwise fun i j ↦ inner ℝ (w i) (w j) = 0 := fun i j hij ↦ by
    dsimp only; rw [hw_eq i, hw_eq j, real_inner_smul_left, real_inner_smul_right]
    have hidx : (⟨m - i.1, by omega⟩ : Fin (m + 3)) ≠ ⟨m - j.1, by omega⟩ := fun h ↦
      hij (Fin.ext (by have hv : m - i.1 = m - j.1 := congrArg Fin.val h; omega))
    rw [EuclideanSpace.orthonormal_single.2 hidx, mul_zero, mul_zero]
  have hnorm : ∀ j : Fin (m + 1), ‖w j‖ ^ 2 = r ^ m / r ^ (j : ℕ) := fun j ↦ by
    rw [hw_eq j, norm_smul, PiLp.norm_single, norm_one, mul_one, Real.norm_eq_abs, sq_abs,
      ← pow_mul, mul_comm (m - j.1) 2, pow_mul, Real.sq_sqrt hr.le,
      eq_div_iff (pow_pos hr j.1).ne', ← pow_add, Nat.sub_add_cancel (by omega)]
  exact isAndersonMinimizer_orthogonal_iff_eq_andersonGeometricWeight horth hnorm
    (pow_pos hr m) hr α

end Papers.arxiv_2603_17143
