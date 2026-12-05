module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Min Tao, "Counterexamples to Whole-Sequence
   Convergence of Variable-Smoothing Full-Splitting Methods", arXiv:2608.20859,
   https://arxiv.org/abs/2608.20859. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Basic
public import Mathlib.Topology.ClusterPt

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.InvLog
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SumIntegralComparisons
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import TauCeti.Analysis.SpecialFunctions.Trigonometric.Sinc
import TauCeti.Analysis.SumIntegralComparisons

/-!
# Spiral Construction, Chord Bounds, and Whitney-Jet Estimates

This module formalizes the two-dimensional rotating spiral counterexample geometry, elementary
finite-difference and tail-sum estimates, local half-turn and quadratic remainder bounds,
different-turn separation, infinite trajectory length, cluster set identification, and global
first-order Whitney compatibility bounds for the variable-smoothing full-splitting counterexample
of Min Tao (arXiv:2608.20859), all proved under standard Lean axioms.

## Main declarations

* `gammaSeq`, `deltaSeq`, `alphaSeq`, `dSeq`, `rSeq`, `betaSeq`, `phiSeq`: auxiliary scalar
  sequences governing smoothing, step size, radial deficit, radius, and angular increments.
* `unitVec`, `unitCircle2`, `closedUnitBall2`, `spiralPt`, `jetGrad`, `jetVal`: Euclidean spiral
  orbit and prescribed first-order Whitney-jet data.
* `HasValidK0`, `exists_K0_valid`: admissibility predicate and existence of the initial index shift
  `K₀`.
* `chord_lower_bound`: lower bound `β_k / π ≤ ‖p^{k+1} - p^k‖` on consecutive chords.
* `elementary_spiral_estimates`: finite-difference bounds for `d_k`, `v_k`, `v_{k+1} - v_k`, and
  the summable tail bound for `a_k`.
* `local_half_turn`, `local_quadratic`: arc-length, gradient-Lipschitz, and quadratic Taylor
  remainder bounds for pairs separated in angle by at most `π`.
* `different_turn_separation`: radial separation bound for pairs separated in angle by at least `π`.
* `not_summable_norm_spiralPt_succ_sub`, `tendsto_sum_norm_spiralPt_succ_sub_atTop`,
  `clusterPts_spiralPt_eq_unitCircle`: infinite path length and full unit-circle cluster set.
* `spiralJetSet`, `spiralJetVal`, `spiralJetGrad`, `whitneySpiralConst`, `jet_whitney_bounds`:
  well-defined Whitney jet on `S¹ ∪ {p^k}` and global `C^{1,1}` compatibility inequalities.

## Source correspondence

* Section 4, Step 2 (`eq:K0-conditions`, `dkvark`, `uk`, `adddk`, `eq:chord`), Step 3 (`vkak`),
  Steps 4–7 (`eq:mixed-gradient`–`eq:different-value`): definitions, cluster set, infinite
  length, and global Whitney-jet estimates.
* Appendix C: `chord_lower_bound`.
* Appendix D:
  `elementary_spiral_estimates`.
* Appendix E: `local_half_turn`, `local_quadratic`.
* Appendix F: `different_turn_separation`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped Real RealInnerProductSpace Topology

namespace Papers.arxiv_2608_20859

/-! ### Core sequences, spiral orbit, and `K₀` validity -/

/-- Smoothing parameter sequence `γ_k = 1 / (k + K₀)`. -/
noncomputable def gammaSeq (K₀ k : ℕ) : ℝ := 1 / ((k : ℝ) + K₀)

/-- Step-size denominator sequence `δ_k = 2 * (k + K₀ + 1)`. -/
noncomputable def deltaSeq (K₀ k : ℕ) : ℝ := 2 * ((k : ℝ) + K₀ + 1)

/-- Effective step size `α_k = δ_k⁻¹ = 1 / (2 * (k + K₀ + 1))`. -/
noncomputable def alphaSeq (K₀ k : ℕ) : ℝ := (deltaSeq K₀ k)⁻¹

/-- Radial deficit sequence `d_k = 1 / √(log (k + K₀))`. -/
noncomputable def dSeq (K₀ k : ℕ) : ℝ := 1 / Real.sqrt (Real.log ((k : ℝ) + K₀))

/-- Spiral radius sequence `r_k = 1 - d_k`. -/
noncomputable def rSeq (K₀ k : ℕ) : ℝ := 1 - dSeq K₀ k

/-- Angular increment sequence `β_k = η * α_k * d_k ^ 2`. -/
noncomputable def betaSeq (η : ℝ) (K₀ k : ℕ) : ℝ := η * alphaSeq K₀ k * (dSeq K₀ k) ^ 2

/-- Cumulative angle sequence `φ_k = ∑_{l < k} β_l`. -/
noncomputable def phiSeq (η : ℝ) (K₀ k : ℕ) : ℝ := ∑ l ∈ Finset.range k, betaSeq η K₀ l

/-- Unit vector in `ℝ²` at polar angle `θ`. -/
noncomputable def unitVec (θ : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![Real.cos θ, Real.sin θ]

/-- Orthonormal companion vector `(-sin θ, cos θ)` in `ℝ²`. -/
private noncomputable def orthoVec (θ : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![-Real.sin θ, Real.cos θ]

/-- The unit circle `S¹ ⊆ ℝ²`. -/
def unitCircle2 : Set (EuclideanSpace ℝ (Fin 2)) := {x | ‖x‖ = 1}

/-- The closed unit ball in `ℝ²`. -/
def closedUnitBall2 : Set (EuclideanSpace ℝ (Fin 2)) := {x | ‖x‖ ≤ 1}

/-- The `k`-th point `p^k = r_k u(φ_k)` of the spiral trajectory. -/
noncomputable def spiralPt (η : ℝ) (K₀ k : ℕ) : EuclideanSpace ℝ (Fin 2) :=
  rSeq K₀ k • unitVec (phiSeq η K₀ k)

/-- Prescribed gradient `v_k = α_k⁻¹ (p^k - p^{k+1})` at the `k`-th spiral point. -/
noncomputable def jetGrad (η : ℝ) (K₀ k : ℕ) : EuclideanSpace ℝ (Fin 2) :=
  (alphaSeq K₀ k)⁻¹ • (spiralPt η K₀ k - spiralPt η K₀ (k + 1))

/-- Prescribed function value `a_k = ∑_{l ≥ 0} α_{k+l} ‖v_{k+l}‖²` at the `k`-th spiral point. -/
noncomputable def jetVal (η : ℝ) (K₀ k : ℕ) : ℝ :=
  ∑' l : ℕ, alphaSeq K₀ (k + l) * ‖jetGrad η K₀ (k + l)‖ ^ 2

/-- Admissibility condition on the index shift `K₀` relative to `η`. -/
def HasValidK0 (η : ℝ) (K₀ : ℕ) : Prop :=
  Real.exp 4 < (K₀ : ℝ) ∧ dSeq K₀ 0 ≤ η ^ 2 ∧ η * alphaSeq K₀ 0 * (dSeq K₀ 0) ^ 2 ≤ 1

theorem gammaSeq_def (K₀ k : ℕ) : gammaSeq K₀ k = 1 / ((k : ℝ) + K₀) := rfl
theorem deltaSeq_def (K₀ k : ℕ) : deltaSeq K₀ k = 2 * ((k : ℝ) + K₀ + 1) := rfl
theorem alphaSeq_def (K₀ k : ℕ) : alphaSeq K₀ k = (deltaSeq K₀ k)⁻¹ := rfl
theorem dSeq_def (K₀ k : ℕ) : dSeq K₀ k = 1 / Real.sqrt (Real.log ((k : ℝ) + K₀)) := rfl
theorem rSeq_def (K₀ k : ℕ) : rSeq K₀ k = 1 - dSeq K₀ k := rfl
theorem betaSeq_def (η : ℝ) (K₀ k : ℕ) :
    betaSeq η K₀ k = η * alphaSeq K₀ k * (dSeq K₀ k) ^ 2 := rfl
theorem phiSeq_def (η : ℝ) (K₀ k : ℕ) :
    phiSeq η K₀ k = ∑ l ∈ Finset.range k, betaSeq η K₀ l := rfl
@[simp] theorem phiSeq_zero (η : ℝ) (K₀ : ℕ) : phiSeq η K₀ 0 = 0 := by simp [phiSeq]
theorem phiSeq_succ (η : ℝ) (K₀ k : ℕ) :
    phiSeq η K₀ (k + 1) = phiSeq η K₀ k + betaSeq η K₀ k := by
  simp [phiSeq, Finset.sum_range_succ]
theorem unitVec_def (θ : ℝ) : unitVec θ = WithLp.toLp 2 ![Real.cos θ, Real.sin θ] := rfl
@[simp] theorem unitVec_apply_zero (θ : ℝ) : unitVec θ 0 = Real.cos θ := rfl
@[simp] theorem unitVec_apply_one (θ : ℝ) : unitVec θ 1 = Real.sin θ := rfl
@[simp] theorem mem_unitCircle2 {x : EuclideanSpace ℝ (Fin 2)} : x ∈ unitCircle2 ↔ ‖x‖ = 1 :=
  Iff.rfl
@[simp] theorem mem_closedUnitBall2 {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ closedUnitBall2 ↔ ‖x‖ ≤ 1 := Iff.rfl
theorem spiralPt_def (η : ℝ) (K₀ k : ℕ) :
    spiralPt η K₀ k = rSeq K₀ k • unitVec (phiSeq η K₀ k) := rfl
theorem jetGrad_def (η : ℝ) (K₀ k : ℕ) :
    jetGrad η K₀ k = (alphaSeq K₀ k)⁻¹ • (spiralPt η K₀ k - spiralPt η K₀ (k + 1)) := rfl
theorem jetVal_def (η : ℝ) (K₀ k : ℕ) :
    jetVal η K₀ k = ∑' l : ℕ, alphaSeq K₀ (k + l) * ‖jetGrad η K₀ (k + l)‖ ^ 2 := rfl
theorem hasValidK0_iff {η : ℝ} {K₀ : ℕ} :
    HasValidK0 η K₀ ↔
      Real.exp 4 < (K₀ : ℝ) ∧ dSeq K₀ 0 ≤ η ^ 2 ∧ η * alphaSeq K₀ 0 * (dSeq K₀ 0) ^ 2 ≤ 1 :=
  Iff.rfl

private theorem sum_Ico_succ_sub {G : Type*} [AddCommGroup G] (f : ℕ → G) {j i : ℕ}
    (h : j ≤ i) : ∑ l ∈ Finset.Ico j i, (f (l + 1) - f l) = f i - f j := by
  rw [Finset.sum_Ico_eq_sum_range]
  simpa [add_assoc, Nat.add_sub_of_le h] using Finset.sum_range_sub (fun n ↦ f (j + n)) (i - j)

@[simp] theorem norm_unitVec (θ : ℝ) : ‖unitVec θ‖ = 1 :=
  (sq_eq_sq₀ (norm_nonneg _) zero_le_one).1 (by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; simp [Real.cos_sq_add_sin_sq])

@[simp] private theorem norm_orthoVec (θ : ℝ) : ‖orthoVec θ‖ = 1 :=
  (sq_eq_sq₀ (norm_nonneg _) zero_le_one).1 (by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; simp [orthoVec, Real.sin_sq_add_cos_sq])

private theorem inner_unitVec (θ₁ θ₂ : ℝ) : ⟪unitVec θ₁, unitVec θ₂⟫ = Real.cos (θ₁ - θ₂) := by
  simp only [PiLp.inner_apply, Fin.sum_univ_two, unitVec_apply_zero, unitVec_apply_one,
    RCLike.inner_apply, conj_trivial]; rw [Real.cos_sub]; ring

private theorem norm_sq_smul_unitVec_sub (r₁ r₂ θ₁ θ₂ : ℝ) :
    ‖r₁ • unitVec θ₁ - r₂ • unitVec θ₂‖ ^ 2 =
      (r₁ - r₂) ^ 2 + 4 * r₁ * r₂ * Real.sin ((θ₁ - θ₂) / 2) ^ 2 := by
  rw [norm_sub_sq_real, norm_smul, norm_smul, norm_unitVec, norm_unitVec, mul_one, mul_one,
    Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs, real_inner_smul_left,
    real_inner_smul_right, inner_unitVec]
  have h2 := Real.cos_two_mul ((θ₁ - θ₂) / 2); have hsc := Real.sin_sq_add_cos_sq ((θ₁ - θ₂) / 2)
  rw [show 2 * ((θ₁ - θ₂) / 2) = θ₁ - θ₂ by ring] at h2
  rw [show Real.cos (θ₁ - θ₂) = 1 - 2 * Real.sin ((θ₁ - θ₂) / 2) ^ 2 by linarith]; ring

private theorem unitVec_add (θ β : ℝ) :
    unitVec (θ + β) = Real.cos β • unitVec θ + Real.sin β • orthoVec θ := by
  ext i; fin_cases i <;> simp [orthoVec, Real.cos_add, Real.sin_add] <;> ring

private theorem norm_unitVec_sub_le (θ₁ θ₂ : ℝ) : ‖unitVec θ₁ - unitVec θ₂‖ ≤ |θ₁ - θ₂| := by
  have hsq : ‖unitVec θ₁ - unitVec θ₂‖ ^ 2 = 4 * Real.sin ((θ₁ - θ₂) / 2) ^ 2 := by
    simpa using norm_sq_smul_unitVec_sub 1 1 θ₁ θ₂
  have hsin := Real.abs_sin_le_abs (x := (θ₁ - θ₂) / 2)
  refine (sq_le_sq₀ (norm_nonneg _) (abs_nonneg _)).1 (hsq.symm ▸ ?_)
  calc 4 * Real.sin ((θ₁ - θ₂) / 2) ^ 2 = (2 * |Real.sin ((θ₁ - θ₂) / 2)|) ^ 2 := by
        rw [mul_pow, sq_abs]; norm_num
    _ ≤ (2 * |(θ₁ - θ₂) / 2|) ^ 2 := by gcongr
    _ = |θ₁ - θ₂| ^ 2 := by rw [abs_div, abs_two]; ring

private theorem norm_orthoVec_sub_le (θ₁ θ₂ : ℝ) : ‖orthoVec θ₁ - orthoVec θ₂‖ ≤ |θ₁ - θ₂| := by
  have h : ‖orthoVec θ₁ - orthoVec θ₂‖ = ‖unitVec θ₁ - unitVec θ₂‖ := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.real_norm_sq_eq,
      EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two]; simp [orthoVec]; ring
  exact h ▸ norm_unitVec_sub_le θ₁ θ₂

private theorem five_lt_exp_four : (5 : ℝ) < Real.exp 4 := by
  linarith [Real.add_one_lt_exp (by norm_num : (4 : ℝ) ≠ 0)]

private theorem five_lt_K0 {η : ℝ} {K₀ : ℕ} (hK : HasValidK0 η K₀) : (5 : ℝ) < K₀ :=
  five_lt_exp_four.trans hK.1

private theorem four_lt_log_add {η : ℝ} {K₀ : ℕ} (hK : HasValidK0 η K₀) (k : ℕ) :
    4 < Real.log ((k : ℝ) + K₀) := by
  have := five_lt_K0 hK
  exact ((Real.lt_log_iff_exp_lt (by positivity)).2 hK.1).trans_le
    (Real.log_le_log (by positivity) (le_add_of_nonneg_left (Nat.cast_nonneg k)))

private theorem alphaSeq_pos {η : ℝ} {K₀ : ℕ} (hK : HasValidK0 η K₀) (k : ℕ) :
    0 < alphaSeq K₀ k := by
  have := five_lt_K0 hK; rw [alphaSeq_def, deltaSeq_def, inv_pos]; positivity

private theorem alphaSeq_anti {η : ℝ} {K₀ : ℕ} (hK : HasValidK0 η K₀) {i j : ℕ} (hij : i ≤ j) :
    alphaSeq K₀ j ≤ alphaSeq K₀ i := by
  have := five_lt_K0 hK; rw [alphaSeq_def, alphaSeq_def, deltaSeq_def, deltaSeq_def]; gcongr

private theorem dSeq_pos {η : ℝ} {K₀ : ℕ} (hK : HasValidK0 η K₀) (k : ℕ) : 0 < dSeq K₀ k := by
  have := four_lt_log_add hK k; rw [dSeq_def, one_div_pos]; exact Real.sqrt_pos.mpr (by linarith)

private theorem dSeq_lt_half {η : ℝ} {K₀ : ℕ} (hK : HasValidK0 η K₀) (k : ℕ) :
    dSeq K₀ k < 1 / 2 := by
  have h2 := Real.lt_sqrt_of_sq_lt (by linarith [four_lt_log_add hK k] : (2 : ℝ) ^ 2 < _)
  rw [dSeq_def, one_div]; exact inv_lt_of_inv_lt₀ (by norm_num) (by simpa using h2)

private theorem dSeq_le_one {η : ℝ} {K₀ : ℕ} (hK : HasValidK0 η K₀) (k : ℕ) : dSeq K₀ k ≤ 1 :=
  (dSeq_lt_half hK k).le.trans (by norm_num)

private theorem dSeq_strictAnti {η : ℝ} {K₀ : ℕ} (hK : HasValidK0 η K₀) : StrictAnti (dSeq K₀) :=
  fun i j hij ↦ by
    have := five_lt_K0 hK; have := four_lt_log_add hK i; have := four_lt_log_add hK j
    rw [dSeq_def, dSeq_def, one_div_lt_one_div (Real.sqrt_pos.mpr (by linarith))
      (Real.sqrt_pos.mpr (by linarith))]
    exact Real.sqrt_lt_sqrt (by linarith) (Real.log_lt_log
      (by linarith [Nat.cast_nonneg (α := ℝ) i]) (by exact_mod_cast Nat.add_lt_add_right hij K₀))

private theorem dSeq_anti {η : ℝ} {K₀ : ℕ} (hK : HasValidK0 η K₀) {i j : ℕ} (hij : i ≤ j) :
    dSeq K₀ j ≤ dSeq K₀ i := (dSeq_strictAnti hK).antitone hij

private theorem rSeq_strictMono {η : ℝ} {K₀ : ℕ} (hK : HasValidK0 η K₀) : StrictMono (rSeq K₀) :=
  fun _ _ hij ↦ sub_lt_sub_left ((dSeq_strictAnti hK) hij) 1

private theorem rSeq_mono {η : ℝ} {K₀ : ℕ} (hK : HasValidK0 η K₀) {i j : ℕ} (hij : i ≤ j) :
    rSeq K₀ i ≤ rSeq K₀ j := (rSeq_strictMono hK).monotone hij

/-- Existence of an admissible `K₀` for every `η > 0`. -/
theorem exists_K0_valid : ∀ {η : ℝ}, 0 < η → ∃ K₀ : ℕ, HasValidK0 η K₀ := by
  intro η hη
  obtain ⟨K₀, hK₀⟩ := exists_nat_gt (max (Real.exp 4) (max (Real.exp (1 / η ^ 4)) (η / 8)))
  have hexp4 : Real.exp 4 < (K₀ : ℝ) := (le_max_left _ _).trans_lt hK₀
  have hexpη := ((le_max_left _ _).trans (le_max_right _ _)).trans_lt hK₀
  have hη8 := ((le_max_right _ _).trans (le_max_right _ _)).trans_lt hK₀
  have hKpos : (0 : ℝ) < K₀ := (Real.exp_pos 4).trans hexp4
  have hlog4 := (Real.lt_log_iff_exp_lt hKpos).2 hexp4
  have hlogη := (Real.lt_log_iff_exp_lt hKpos).2 hexpη
  refine ⟨K₀, hexp4, ?_, ?_⟩
  · rw [dSeq_def, Nat.cast_zero, zero_add, one_div,
      inv_le_iff_one_le_mul₀ (Real.sqrt_pos.mpr (by linarith))]
    have hsq : (1 / η ^ 2) ^ 2 < Real.log (K₀ : ℝ) := by
      simpa [div_pow, one_pow, show (η ^ 2) ^ 2 = η ^ 4 by ring] using hlogη
    exact (div_le_iff₀' (by positivity)).1 (Real.lt_sqrt_of_sq_lt hsq).le
  · rw [alphaSeq_def, deltaSeq_def, dSeq_def, Nat.cast_zero, zero_add, one_div, inv_pow,
      Real.sq_sqrt (by linarith)]
    have hKge : (4 : ℝ) * K₀ ≤ (K₀ + 1) * Real.log (K₀ : ℝ) := by nlinarith
    calc η * (2 * ((K₀ : ℝ) + 1))⁻¹ * (Real.log (K₀ : ℝ))⁻¹
        = η / (2 * ((K₀ + 1) * Real.log (K₀ : ℝ))) := by field_simp
      _ ≤ η / (2 * (4 * (K₀ : ℝ))) := by gcongr
      _ = (η / 8) / (K₀ : ℝ) := by ring
      _ ≤ 1 := (div_le_one hKpos).2 hη8.le

/-- Every `d_k` is bounded above by `η²` once `HasValidK0 η K₀` holds. -/
theorem dSeq_le_eta_sq {η : ℝ} {K₀ : ℕ} (hK : HasValidK0 η K₀) (k : ℕ) : dSeq K₀ k ≤ η ^ 2 :=
  (dSeq_anti hK k.zero_le).trans hK.2.1

/-- Every angular increment `β_k` is at most `1`. -/
theorem betaSeq_le_one {η : ℝ} {K₀ : ℕ} (hK : HasValidK0 η K₀) (k : ℕ) : betaSeq η K₀ k ≤ 1 := by
  rcases le_or_gt 0 η with hη | hη
  · have := alphaSeq_anti hK k.zero_le
    have := pow_le_pow_left₀ (dSeq_pos hK k).le (dSeq_anti hK k.zero_le) 2
    have : 0 ≤ η * alphaSeq K₀ 0 := mul_nonneg hη (alphaSeq_pos hK 0).le
    calc betaSeq η K₀ k ≤ η * alphaSeq K₀ 0 * (dSeq K₀ 0) ^ 2 := by rw [betaSeq_def]; gcongr
      _ ≤ 1 := hK.2.2
  · exact (mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg hη.le (alphaSeq_pos hK k).le) (sq_nonneg _)).trans zero_le_one

private theorem betaSeq_pos {η : ℝ} {K₀ : ℕ} (hη : 0 < η) (hK : HasValidK0 η K₀) (k : ℕ) :
    0 < betaSeq η K₀ k := by
  have := alphaSeq_pos hK k; have := dSeq_pos hK k; rw [betaSeq_def]; positivity

private theorem betaSeq_anti {η : ℝ} {K₀ : ℕ} (hη : 0 ≤ η) (hK : HasValidK0 η K₀)
    {i j : ℕ} (hij : i ≤ j) : betaSeq η K₀ j ≤ betaSeq η K₀ i := by
  rw [betaSeq_def, betaSeq_def]; have := alphaSeq_anti hK hij
  have := pow_le_pow_left₀ (dSeq_pos hK j).le (dSeq_anti hK hij) 2; have := (alphaSeq_pos hK j).le
  have : 0 ≤ η * alphaSeq K₀ i := mul_nonneg hη (alphaSeq_pos hK i).le; gcongr

private theorem phiSeq_mono {η : ℝ} {K₀ : ℕ} (hη : 0 ≤ η) (hK : HasValidK0 η K₀)
    {i j : ℕ} (hij : i ≤ j) : phiSeq η K₀ i ≤ phiSeq η K₀ j :=
  Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hij)
    fun l _ _ ↦ by rw [betaSeq_def]; have := (alphaSeq_pos hK l).le; positivity

/-- Every radius `r_k` satisfies `1 / 2 ≤ r_k`. -/
theorem rSeq_ge_half {η : ℝ} {K₀ : ℕ} (hK : HasValidK0 η K₀) (k : ℕ) : 1 / 2 ≤ rSeq K₀ k := by
  rw [rSeq_def]; linarith [dSeq_lt_half hK k]

/-- Every radius `r_k` satisfies `r_k < 1`. -/
theorem rSeq_lt_one {η : ℝ} {K₀ : ℕ} (hK : HasValidK0 η K₀) (k : ℕ) : rSeq K₀ k < 1 := by
  rw [rSeq_def]; linarith [dSeq_pos hK k]

private theorem norm_spiralPt {η : ℝ} {K₀ : ℕ} (hK : HasValidK0 η K₀) (k : ℕ) :
    ‖spiralPt η K₀ k‖ = rSeq K₀ k := by
  rw [spiralPt_def, norm_smul, norm_unitVec, mul_one,
    Real.norm_of_nonneg (by linarith [rSeq_ge_half hK k])]

/-- Every spiral iterate `p^k` lies in the closed unit ball `closedUnitBall2`. -/
theorem spiralPt_mem_closedUnitBall2 {η : ℝ} {K₀ : ℕ} (hK : HasValidK0 η K₀) (k : ℕ) :
    spiralPt η K₀ k ∈ closedUnitBall2 := by
  rw [mem_closedUnitBall2, norm_spiralPt hK k]; exact (rSeq_lt_one hK k).le

/-- Every spiral iterate `p^k` has norm strictly less than `1`, hence avoids `S¹`. -/
theorem spiralPt_notMem_unitCircle2 {η : ℝ} {K₀ : ℕ} (hK : HasValidK0 η K₀) (k : ℕ) :
    spiralPt η K₀ k ∉ unitCircle2 := by
  rw [mem_unitCircle2, norm_spiralPt hK k]; exact (rSeq_lt_one hK k).ne

/-- The spiral trajectory `k ↦ p^k` is injective because `r_k` is strictly increasing. -/
theorem spiralPt_injective {η : ℝ} {K₀ : ℕ} (hK : HasValidK0 η K₀) :
    Function.Injective (spiralPt η K₀) := fun i j hij ↦
  (rSeq_strictMono hK).injective (by rw [← norm_spiralPt hK i, ← norm_spiralPt hK j, hij])

/-! ### Chord lower bound -/

/-- Consecutive chords satisfy `‖p^{k+1} - p^k‖ ≥ β_k / π`. -/
theorem chord_lower_bound {η : ℝ} {K₀ : ℕ} (hη₀ : 0 < η)
    (hK : HasValidK0 η K₀) (k : ℕ) :
    betaSeq η K₀ k / Real.pi ≤ ‖spiralPt η K₀ (k + 1) - spiralPt η K₀ k‖ := by
  have hβ0 := (betaSeq_pos hη₀ hK k).le; have hβ1 := betaSeq_le_one hK k
  have hsin : betaSeq η K₀ k / Real.pi ≤ Real.sin (betaSeq η K₀ k / 2) := by
    have := Real.mul_le_sin (div_nonneg hβ0 zero_le_two) (by linarith [Real.two_le_pi])
    linarith [show (2 : ℝ) / Real.pi * (betaSeq η K₀ k / 2) = betaSeq η K₀ k / Real.pi by ring]
  have hprod : 1 ≤ 4 * rSeq K₀ (k + 1) * rSeq K₀ k := by
    nlinarith [rSeq_ge_half hK k, rSeq_ge_half hK (k + 1)]
  refine (sq_le_sq₀ (div_nonneg hβ0 Real.pi_pos.le) (norm_nonneg _)).1 ?_
  rw [spiralPt_def, spiralPt_def, norm_sq_smul_unitVec_sub, phiSeq_succ, add_sub_cancel_left]
  have := pow_le_pow_left₀ (div_nonneg hβ0 Real.pi_pos.le) hsin 2
  nlinarith [sq_nonneg (rSeq K₀ (k + 1) - rSeq K₀ k), sq_nonneg (Real.sin (betaSeq η K₀ k / 2))]

/-! ### Elementary finite-difference and tail-sum estimates -/

private noncomputable def dFun (t : ℝ) : ℝ := (Real.sqrt (Real.log t))⁻¹
private noncomputable def fFun (t : ℝ) : ℝ := (t * (Real.sqrt (Real.log t)) ^ 3)⁻¹
private noncomputable def fDerivFun (t : ℝ) : ℝ :=
  -((t ^ 2 * (Real.sqrt (Real.log t)) ^ 3)⁻¹ + 3 / (2 * t ^ 2 * (Real.sqrt (Real.log t)) ^ 5))
private noncomputable def diffRatioFun (t : ℝ) : ℝ := 2 * (t + 1) * (dFun t - dFun (t + 1))
private noncomputable def diffRatioDerivFun (t : ℝ) : ℝ :=
  2 * (dFun t - dFun (t + 1)) - (t + 1) * (fFun t - fFun (t + 1))

private theorem hasDerivAt_dFun {t : ℝ} (ht : 1 < t) : HasDerivAt dFun (-(1 / 2) * fFun t) t := by
  have hlog := Real.log_pos ht
  refine (((Real.hasDerivAt_log (by linarith)).sqrt hlog.ne').inv
    (Real.sqrt_pos.mpr hlog).ne').congr_deriv ?_
  dsimp only [fFun]; have := (Real.sqrt_pos.mpr hlog).ne'; field_simp

private theorem hasDerivAt_fFun {t : ℝ} (ht : 1 < t) : HasDerivAt fFun (fDerivFun t) t := by
  have hlog := Real.log_pos ht
  have hsqrt := (Real.hasDerivAt_log (by linarith)).sqrt hlog.ne'
  refine (((hasDerivAt_id t).fun_mul (hsqrt.fun_pow 3)).inv
    (by positivity : t * (Real.sqrt (Real.log t)) ^ 3 ≠ 0)).congr_deriv ?_
  simp only [fDerivFun, id_eq]; norm_num; have := (Real.sqrt_pos.mpr hlog).ne'; field_simp

private theorem hasDerivAt_diffRatioFun {t : ℝ} (ht : 1 < t) :
    HasDerivAt diffRatioFun (diffRatioDerivFun t) t := by
  have hd1 : HasDerivAt (fun x ↦ dFun (x + 1)) (-(1 / 2) * fFun (t + 1)) t := by
    simpa only [Function.comp_def, id_eq, mul_one] using
      (hasDerivAt_dFun (by linarith : 1 < t + 1)).comp t ((hasDerivAt_id t).add_const 1)
  have hlin : HasDerivAt (fun x ↦ 2 * (x + 1)) 2 t := by
    simpa using ((hasDerivAt_id t).add_const 1).const_mul 2
  refine (hlin.fun_mul ((hasDerivAt_dFun ht).fun_sub hd1)).congr_deriv ?_
  dsimp only [diffRatioDerivFun]; ring

private theorem fFun_anti : AntitoneOn fFun (Ioi 1) := fun x hx y hy hxy ↦ by
  have hx1 : 1 < x := hx; have hy1 : 1 < y := hy; have hxlog := Real.log_pos hx1
  have hcube := pow_le_pow_left₀ (Real.sqrt_nonneg _)
    (Real.sqrt_le_sqrt (Real.log_le_log (by linarith) hxy)) 3
  exact inv_anti₀ (by positivity) (mul_le_mul hxy hcube (by positivity) (by linarith))

private theorem fFun_pos {t : ℝ} (ht : 1 < t) : 0 < fFun t := by
  have := Real.log_pos ht; rw [fFun, inv_pos]; positivity

private theorem dSeq_eq_dFun (K₀ k : ℕ) : dSeq K₀ k = dFun ((k : ℝ) + K₀) := by
  rw [dSeq_def, dFun, one_div]

private theorem dSeq_sub_succ_bounds {η : ℝ} {K₀ : ℕ} (hK : HasValidK0 η K₀) (k : ℕ) :
    0 < dSeq K₀ k - dSeq K₀ (k + 1) ∧
      dSeq K₀ k - dSeq K₀ (k + 1) ≤ 2 * alphaSeq K₀ k * dSeq K₀ k ^ 3 := by
  have ha1 : 1 < (k : ℝ) + K₀ := by linarith [five_lt_K0 hK, Nat.cast_nonneg (α := ℝ) k]
  obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope dFun (fun x ↦ -(1 / 2) * fFun x)
    (by linarith : (k : ℝ) + K₀ < (k : ℝ) + K₀ + 1)
    (fun x hx ↦ (hasDerivAt_dFun (ha1.trans_le hx.1)).continuousAt.continuousWithinAt)
    (fun x hx ↦ hasDerivAt_dFun (ha1.trans hx.1))
  have hdiff : dSeq K₀ k - dSeq K₀ (k + 1) = (1 / 2) * fFun ξ := by
    have hs := hslope.symm; simp only [add_sub_cancel_left, div_one] at hs
    rw [dSeq_eq_dFun, dSeq_eq_dFun]; push_cast
    rw [show (k : ℝ) + 1 + K₀ = (k : ℝ) + K₀ + 1 by ring]; linarith
  have hξ1 := ha1.trans hξ.1
  have hα_cmp : 1 / (2 * ((k : ℝ) + K₀)) ≤ 2 * alphaSeq K₀ k := by
    rw [alphaSeq_def, deltaSeq_def, ← div_eq_mul_inv, div_le_div_iff₀ (by linarith) (by linarith)]
    nlinarith
  have hd3 : dSeq K₀ k ^ 3 = ((Real.sqrt (Real.log ((k : ℝ) + K₀))) ^ 3)⁻¹ := by
    rw [dSeq_def, one_div, inv_pow]
  have h3pos : 0 ≤ dSeq K₀ k ^ 3 := pow_nonneg (dSeq_pos hK k).le 3
  refine ⟨by rw [hdiff]; exact mul_pos (by norm_num) (fFun_pos hξ1), ?_⟩
  calc dSeq K₀ k - dSeq K₀ (k + 1) = (1 / 2) * fFun ξ := hdiff
    _ ≤ (1 / 2) * fFun ((k : ℝ) + K₀) := by gcongr; exact fFun_anti ha1 hξ1 hξ.1.le
    _ = 1 / (2 * ((k : ℝ) + K₀)) * dSeq K₀ k ^ 3 := by rw [fFun, hd3, mul_inv]; field_simp
    _ ≤ (2 * alphaSeq K₀ k) * dSeq K₀ k ^ 3 := by gcongr

private theorem abs_diffRatioDerivFun_le {t : ℝ} (ht : Real.exp 4 < t) :
    |diffRatioDerivFun t| ≤ 3 * fFun t := by
  have ht5 := five_lt_exp_four.trans ht; have ht1 : 1 < t := by linarith
  have hlog4 : 4 < Real.log t := (Real.lt_log_iff_exp_lt (by linarith)).2 ht
  obtain ⟨ξ₁, hξ₁, hslope₁⟩ := exists_hasDerivAt_eq_slope dFun (fun x ↦ -(1 / 2) * fFun x)
    (by linarith : t < t + 1)
    (fun x hx ↦ (hasDerivAt_dFun (ht1.trans_le hx.1)).continuousAt.continuousWithinAt)
    (fun x hx ↦ hasDerivAt_dFun (ht1.trans hx.1))
  have hd_eq : 2 * (dFun t - dFun (t + 1)) = fFun ξ₁ := by
    have h1 := hslope₁.symm; simp only [add_sub_cancel_left, div_one] at h1; linarith
  have hd_nn : 0 ≤ 2 * (dFun t - dFun (t + 1)) := hd_eq ▸ (fFun_pos (ht1.trans hξ₁.1)).le
  have hd_le : 2 * (dFun t - dFun (t + 1)) ≤ fFun t :=
    hd_eq ▸ fFun_anti ht1 (ht1.trans hξ₁.1) hξ₁.1.le
  obtain ⟨ξ₂, hξ₂, hslope₂⟩ := exists_hasDerivAt_eq_slope fFun fDerivFun (by linarith : t < t + 1)
    (fun x hx ↦ (hasDerivAt_fFun (ht1.trans_le hx.1)).continuousAt.continuousWithinAt)
    (fun x hx ↦ hasDerivAt_fFun (ht1.trans hx.1))
  have hlog_ξ₂ := Real.log_pos (ht1.trans hξ₂.1)
  have hf_diff : fFun t - fFun (t + 1) = (ξ₂ ^ 2 * (Real.sqrt (Real.log ξ₂)) ^ 3)⁻¹ +
      3 / (2 * ξ₂ ^ 2 * (Real.sqrt (Real.log ξ₂)) ^ 5) := by
    have h2 := hslope₂.symm; simp only [add_sub_cancel_left, div_one, fDerivFun] at h2; linarith
  have hf_nn : 0 ≤ fFun t - fFun (t + 1) := by rw [hf_diff]; positivity
  have hsqrt_le := Real.sqrt_le_sqrt (Real.log_le_log (by linarith) hξ₂.1.le)
  have hf_diff_le : fFun t - fFun (t + 1) ≤ (t ^ 2 * (Real.sqrt (Real.log t)) ^ 3)⁻¹ +
      3 / (2 * t ^ 2 * (Real.sqrt (Real.log t)) ^ 5) := by
    rw [hf_diff]; have : 0 < Real.log t := by linarith
    have := pow_le_pow_left₀ (Real.sqrt_nonneg _) hsqrt_le 3
    have := pow_le_pow_left₀ (Real.sqrt_nonneg _) hsqrt_le 5
    have := pow_le_pow_left₀ (by linarith) hξ₂.1.le 2; gcongr
  have hpow5 : (Real.sqrt (Real.log t)) ^ 5 = (Real.sqrt (Real.log t)) ^ 3 * Real.log t := by
    calc _ = (Real.sqrt (Real.log t)) ^ 3 * (Real.sqrt (Real.log t)) ^ 2 := by ring
      _ = _ := by rw [Real.sq_sqrt (by linarith)]
  have htr : (t + 1) / t ≤ 4 / 3 := by rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
  have hlogr : 1 + 3 / (2 * Real.log t) ≤ 11 / 8 := by
    have : 3 / (2 * Real.log t) ≤ 3 / 8 := by gcongr; linarith
    linarith
  have hf_term : (t + 1) * (fFun t - fFun (t + 1)) ≤ 11 / 6 * fFun t := by
    have := (fFun_pos ht1).le; have : 0 ≤ 1 + 3 / (2 * Real.log t) := by positivity
    have hsqrt_pos := Real.sqrt_pos.mpr (by linarith : 0 < Real.log t)
    calc _ ≤ (t + 1) * ((t ^ 2 * (Real.sqrt (Real.log t)) ^ 3)⁻¹ +
            3 / (2 * t ^ 2 * (Real.sqrt (Real.log t)) ^ 5)) :=
          mul_le_mul_of_nonneg_left hf_diff_le (by linarith)
      _ = ((t + 1) / t) * (1 + 3 / (2 * Real.log t)) * fFun t := by
          rw [hpow5, fFun]; field_simp
      _ ≤ (4 / 3) * (11 / 8) * fFun t := by gcongr
      _ = 11 / 6 * fFun t := by ring
  calc |diffRatioDerivFun t|
      ≤ |2 * (dFun t - dFun (t + 1))| + |(t + 1) * (fFun t - fFun (t + 1))| := abs_sub _ _
    _ ≤ fFun t + 11 / 6 * fFun t := by
        rw [abs_of_nonneg hd_nn, abs_of_nonneg (mul_nonneg (by linarith) hf_nn)]
        exact add_le_add hd_le hf_term
    _ ≤ 3 * fFun t := by linarith [(fFun_pos ht1).le]

private noncomputable def rhoSeq (K₀ k : ℕ) : ℝ :=
  (rSeq K₀ (k + 1) - rSeq K₀ k) / alphaSeq K₀ k

private theorem rhoSeq_eq_diffRatioFun (K₀ k : ℕ) :
    rhoSeq K₀ k = diffRatioFun ((k : ℝ) + K₀) := by
  rw [rhoSeq, rSeq_def, rSeq_def, alphaSeq_def, deltaSeq_def, dSeq_eq_dFun, dSeq_eq_dFun,
    diffRatioFun]
  push_cast; rw [show (k : ℝ) + 1 + K₀ = (k : ℝ) + K₀ + 1 by ring, div_inv_eq_mul]; ring

private theorem rhoSeq_nonneg_and_le {η : ℝ} {K₀ : ℕ} (hK : HasValidK0 η K₀) (k : ℕ) :
    0 ≤ rhoSeq K₀ k ∧ rhoSeq K₀ k ≤ 2 * dSeq K₀ k ^ 3 := by
  have ⟨hpos, hle⟩ := dSeq_sub_succ_bounds hK k; have hα := alphaSeq_pos hK k
  rw [rhoSeq, rSeq_def, rSeq_def,
    show 1 - dSeq K₀ (k + 1) - (1 - dSeq K₀ k) = dSeq K₀ k - dSeq K₀ (k + 1) by ring]
  exact ⟨div_nonneg hpos.le hα.le, (div_le_iff₀ hα).2 (by linarith)⟩

private theorem abs_rhoSeq_succ_sub_le {η : ℝ} {K₀ : ℕ} (hK : HasValidK0 η K₀) (k : ℕ) :
    |rhoSeq K₀ (k + 1) - rhoSeq K₀ k| ≤ 12 * alphaSeq K₀ k * dSeq K₀ k ^ 3 := by
  have ha_exp := hK.1.trans_le (le_add_of_nonneg_left (Nat.cast_nonneg k))
  have ha1 : 1 < (k : ℝ) + K₀ := by linarith [five_lt_exp_four]
  obtain ⟨ζ, hζ, hslope⟩ := exists_hasDerivAt_eq_slope diffRatioFun diffRatioDerivFun
    (by linarith : (k : ℝ) + K₀ < (k : ℝ) + K₀ + 1)
    (fun x hx ↦ (hasDerivAt_diffRatioFun (ha1.trans_le hx.1)).continuousAt.continuousWithinAt)
    (fun x hx ↦ hasDerivAt_diffRatioFun (ha1.trans hx.1))
  have hdiff : rhoSeq K₀ (k + 1) - rhoSeq K₀ k = diffRatioDerivFun ζ := by
    have h1 := hslope.symm; simp only [add_sub_cancel_left, div_one] at h1
    rw [rhoSeq_eq_diffRatioFun, rhoSeq_eq_diffRatioFun]; push_cast
    simpa [show ((k : ℝ) + 1 + K₀) = (k : ℝ) + K₀ + 1 by ring] using h1
  have hk_cmp : 1 / ((k : ℝ) + K₀) ≤ 4 * alphaSeq K₀ k := by
    rw [alphaSeq_def, deltaSeq_def, ← div_eq_mul_inv, div_le_div_iff₀ (by linarith) (by linarith)]
    nlinarith [five_lt_K0 hK, Nat.cast_nonneg (α := ℝ) k]
  have hd3 : dSeq K₀ k ^ 3 = ((Real.sqrt (Real.log ((k : ℝ) + K₀))) ^ 3)⁻¹ := by
    rw [dSeq_def, one_div, inv_pow]
  have h3pos : 0 ≤ dSeq K₀ k ^ 3 := pow_nonneg (dSeq_pos hK k).le 3
  calc |rhoSeq K₀ (k + 1) - rhoSeq K₀ k| = |diffRatioDerivFun ζ| := congrArg abs hdiff
    _ ≤ 3 * fFun ((k : ℝ) + K₀) := (abs_diffRatioDerivFun_le (ha_exp.trans hζ.1)).trans
        (mul_le_mul_of_nonneg_left (fFun_anti ha1 (ha1.trans hζ.1) hζ.1.le) (by norm_num))
    _ = 3 * (1 / ((k : ℝ) + K₀)) * dSeq K₀ k ^ 3 := by rw [fFun, hd3, mul_inv]; field_simp
    _ ≤ 3 * (4 * alphaSeq K₀ k) * dSeq K₀ k ^ 3 := by gcongr
    _ = 12 * alphaSeq K₀ k * dSeq K₀ k ^ 3 := by ring

private noncomputable def cCoeff (η : ℝ) (K₀ k : ℕ) : ℝ :=
  rSeq K₀ (k + 1) * (1 - Real.cos (betaSeq η K₀ k)) / alphaSeq K₀ k
private noncomputable def aCoeff (η : ℝ) (K₀ k : ℕ) : ℝ := -rhoSeq K₀ k + cCoeff η K₀ k
private noncomputable def bCoeff (η : ℝ) (K₀ k : ℕ) : ℝ :=
  rSeq K₀ (k + 1) * Real.sin (betaSeq η K₀ k) / alphaSeq K₀ k

private theorem jetGrad_eq_frame (η : ℝ) (K₀ : ℕ) (hK : HasValidK0 η K₀) (k : ℕ) :
    jetGrad η K₀ k =
      aCoeff η K₀ k • unitVec (phiSeq η K₀ k) - bCoeff η K₀ k • orthoVec (phiSeq η K₀ k) := by
  have hα := (alphaSeq_pos hK k).ne'
  rw [jetGrad_def, spiralPt_def, spiralPt_def, phiSeq_succ, unitVec_add, smul_add, smul_smul,
    smul_smul, aCoeff, rhoSeq, cCoeff, bCoeff]
  ext i; fin_cases i <;> simp [orthoVec] <;> field_simp <;> ring

private theorem cCoeff_bounds {η : ℝ} {K₀ : ℕ} (hK : HasValidK0 η K₀) (k : ℕ) :
    0 ≤ cCoeff η K₀ k ∧ cCoeff η K₀ k ≤ (1 / 2) * η ^ 2 * alphaSeq K₀ k * dSeq K₀ k ^ 4 := by
  have hα := alphaSeq_pos hK k; have hr0 : 0 ≤ rSeq K₀ (k + 1) := by
    linarith [rSeq_ge_half hK (k + 1)]
  have hr1 := (rSeq_lt_one hK (k + 1)).le
  have hcos0 : 0 ≤ 1 - Real.cos (betaSeq η K₀ k) := sub_nonneg.mpr (Real.cos_le_one _)
  have hcos1 : 1 - Real.cos (betaSeq η K₀ k) ≤ betaSeq η K₀ k ^ 2 / 2 := by
    linarith [Real.one_sub_sq_div_two_le_cos (x := betaSeq η K₀ k)]
  refine ⟨div_nonneg (mul_nonneg hr0 hcos0) hα.le, ?_⟩
  calc cCoeff η K₀ k ≤ 1 * (betaSeq η K₀ k ^ 2 / 2) / alphaSeq K₀ k := by rw [cCoeff]; gcongr
    _ = (1 / 2) * η ^ 2 * alphaSeq K₀ k * dSeq K₀ k ^ 4 := by rw [betaSeq_def]; field_simp

private theorem abs_bCoeff_le {η : ℝ} {K₀ : ℕ} (hη₀ : 0 < η) (hK : HasValidK0 η K₀) (k : ℕ) :
    |bCoeff η K₀ k| ≤ η * dSeq K₀ k ^ 2 := by
  have hα := alphaSeq_pos hK k
  have hr0 : 0 ≤ rSeq K₀ (k + 1) := by linarith [rSeq_ge_half hK (k + 1)]
  rw [bCoeff, abs_div, abs_mul, abs_of_nonneg hr0, abs_of_pos hα]
  calc _ ≤ 1 * |betaSeq η K₀ k| / alphaSeq K₀ k := div_le_div_of_nonneg_right
        (mul_le_mul (rSeq_lt_one hK (k + 1)).le Real.abs_sin_le_abs (abs_nonneg _) zero_le_one)
        hα.le
    _ = η * dSeq K₀ k ^ 2 := by
        rw [abs_of_nonneg (betaSeq_pos hη₀ hK k).le, betaSeq_def]; field_simp

private theorem abs_aCoeff_le {η : ℝ} {K₀ : ℕ} (hK : HasValidK0 η K₀) (k : ℕ) :
    |aCoeff η K₀ k| ≤ 2 * dSeq K₀ k ^ 3 + (1 / 2) * η ^ 2 * alphaSeq K₀ k * dSeq K₀ k ^ 4 := by
  have ⟨hρ0, hρ1⟩ := rhoSeq_nonneg_and_le hK k; have ⟨hc0, hc1⟩ := cCoeff_bounds hK k
  calc |aCoeff η K₀ k| ≤ |-rhoSeq K₀ k| + |cCoeff η K₀ k| := abs_add_le _ _
    _ = rhoSeq K₀ k + cCoeff η K₀ k := by rw [abs_neg, abs_of_nonneg hρ0, abs_of_nonneg hc0]
    _ ≤ _ := add_le_add hρ1 hc1

/-- Norm bound `‖v_k‖ ≤ (5 / 2) η d_k²`. -/
theorem norm_jetGrad_le {η : ℝ} {K₀ : ℕ} (hη₀ : 0 < η) (hη₁ : η ≤ 1 / 2)
    (hK : HasValidK0 η K₀) (k : ℕ) : ‖jetGrad η K₀ k‖ ≤ (5 / 2 : ℝ) * η * dSeq K₀ k ^ 2 := by
  have ha := abs_aCoeff_le hK k; have hb := abs_bCoeff_le hη₀ hK k
  have hd_pos := (dSeq_pos hK k).le
  have hd_half_η : dSeq K₀ k ≤ η / 2 := (dSeq_le_eta_sq hK k).trans (by nlinarith)
  have hβ1 : η * alphaSeq K₀ k * dSeq K₀ k ^ 2 ≤ 1 := by
    simpa [betaSeq_def] using betaSeq_le_one hK k
  have h1 : 2 * dSeq K₀ k ^ 3 ≤ η * dSeq K₀ k ^ 2 := by nlinarith [sq_nonneg (dSeq K₀ k)]
  have h2 : (1 / 2) * η ^ 2 * alphaSeq K₀ k * dSeq K₀ k ^ 4 ≤ (1 / 2) * η * dSeq K₀ k ^ 2 := by
    have : 0 ≤ η * dSeq K₀ k ^ 2 := by positivity
    calc _ = (1 / 2) * (η * alphaSeq K₀ k * dSeq K₀ k ^ 2) * (η * dSeq K₀ k ^ 2) := by ring
      _ ≤ (1 / 2) * 1 * (η * dSeq K₀ k ^ 2) := by gcongr
      _ = _ := by ring
  calc ‖jetGrad η K₀ k‖ = ‖aCoeff η K₀ k • unitVec (phiSeq η K₀ k) -
          bCoeff η K₀ k • orthoVec (phiSeq η K₀ k)‖ := by rw [jetGrad_eq_frame η K₀ hK k]
    _ ≤ |aCoeff η K₀ k| + |bCoeff η K₀ k| := by
        grw [norm_sub_le]; rw [norm_smul, norm_smul, norm_unitVec, norm_orthoVec, mul_one, mul_one,
          Real.norm_eq_abs, Real.norm_eq_abs]
    _ ≤ (5 / 2 : ℝ) * η * dSeq K₀ k ^ 2 := by linarith

private theorem abs_sinc_sub_one_le (t : ℝ) : |Real.sinc t - 1| ≤ t ^ 2 / 6 := by
  by_cases ht : t = 0
  · simp [ht]
  · rw [Real.sinc_of_ne_zero ht, div_sub_one ht, abs_div, abs_sub_comm,
      div_le_iff₀ (abs_pos.mpr ht)]
    calc |t - Real.sin t| ≤ |t| ^ 3 / 6 := Real.abs_sub_sin_le t
      _ = t ^ 2 / 6 * |t| := by rw [pow_succ, sq_abs]; ring

private theorem abs_bCoeff_succ_sub_le {η : ℝ} {K₀ : ℕ} (hη₀ : 0 < η) (hη₁ : η ≤ 1 / 2)
    (hK : HasValidK0 η K₀) (k : ℕ) :
    |bCoeff η K₀ (k + 1) - bCoeff η K₀ k| ≤ (19 / 3 : ℝ) * η * alphaSeq K₀ k * dSeq K₀ k ^ 4 := by
  have hb_eq (m : ℕ) :
      bCoeff η K₀ m = η * rSeq K₀ (m + 1) * dSeq K₀ m ^ 2 * Real.sinc (betaSeq η K₀ m) := by
    have := (alphaSeq_pos hK m).ne'
    rw [bCoeff, (Real.mul_sinc (betaSeq η K₀ m)).symm, betaSeq_def]; field_simp
  have hd_pos := (dSeq_pos hK k).le; have hd1_pos := (dSeq_pos hK (k + 1)).le
  have hd_le := dSeq_anti hK k.le_succ; have hd1_le1 := dSeq_le_one hK k
  have hα1 := alphaSeq_anti hK k.le_succ; have hα_nn := (alphaSeq_pos hK k).le
  have hr_pos1 : 0 ≤ rSeq K₀ (k + 1) := by linarith [rSeq_ge_half hK (k + 1)]
  have hr_pos2 : 0 ≤ rSeq K₀ (k + 2) := by linarith [rSeq_ge_half hK (k + 2)]
  have hr_le1 := (rSeq_lt_one hK (k + 1)).le; have hr_le2 := (rSeq_lt_one hK (k + 2)).le
  have hr_diff : |rSeq K₀ (k + 2) - rSeq K₀ (k + 1)| ≤ 2 * alphaSeq K₀ k * dSeq K₀ k ^ 3 := by
    rw [rSeq_def, rSeq_def, show 1 - dSeq K₀ (k + 2) - (1 - dSeq K₀ (k + 1)) =
      dSeq K₀ (k + 1) - dSeq K₀ (k + 2) by ring, abs_of_pos (dSeq_sub_succ_bounds hK (k + 1)).1]
    have := pow_le_pow_left₀ hd1_pos hd_le 3
    exact (dSeq_sub_succ_bounds hK (k + 1)).2.trans (by gcongr)
  have hd_sq_diff : |dSeq K₀ (k + 1) ^ 2 - dSeq K₀ k ^ 2| ≤ 4 * alphaSeq K₀ k * dSeq K₀ k ^ 4 := by
    rw [show dSeq K₀ (k + 1) ^ 2 - dSeq K₀ k ^ 2 =
        -(dSeq K₀ k - dSeq K₀ (k + 1)) * (dSeq K₀ k + dSeq K₀ (k + 1)) by ring, abs_mul, abs_neg,
      abs_of_pos (dSeq_sub_succ_bounds hK k).1, abs_of_nonneg (add_nonneg hd_pos hd1_pos)]
    nlinarith [(dSeq_sub_succ_bounds hK k).2, (dSeq_sub_succ_bounds hK k).1]
  have hkey : |rSeq K₀ (k + 2) * dSeq K₀ (k + 1) ^ 2 - rSeq K₀ (k + 1) * dSeq K₀ k ^ 2| ≤
      6 * alphaSeq K₀ k * dSeq K₀ k ^ 4 := by
    rw [show rSeq K₀ (k + 2) * dSeq K₀ (k + 1) ^ 2 - rSeq K₀ (k + 1) * dSeq K₀ k ^ 2 =
        (rSeq K₀ (k + 2) - rSeq K₀ (k + 1)) * dSeq K₀ (k + 1) ^ 2 +
          rSeq K₀ (k + 1) * (dSeq K₀ (k + 1) ^ 2 - dSeq K₀ k ^ 2) by ring]
    have hdsq : dSeq K₀ (k + 1) ^ 2 ≤ dSeq K₀ k * 1 := by
      have := pow_le_pow_left₀ hd1_pos hd_le 2; nlinarith
    calc _ ≤ |rSeq K₀ (k + 2) - rSeq K₀ (k + 1)| * dSeq K₀ (k + 1) ^ 2 +
            rSeq K₀ (k + 1) * |dSeq K₀ (k + 1) ^ 2 - dSeq K₀ k ^ 2| := by
          grw [abs_add_le]; rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg (dSeq K₀ (k + 1))),
            abs_of_nonneg hr_pos1]
      _ ≤ (2 * alphaSeq K₀ k * dSeq K₀ k ^ 3) * (dSeq K₀ k * 1) +
            1 * (4 * alphaSeq K₀ k * dSeq K₀ k ^ 4) := by gcongr
      _ = 6 * alphaSeq K₀ k * dSeq K₀ k ^ 4 := by ring
  have hβ1_le := pow_le_pow_left₀ (betaSeq_pos hη₀ hK (k + 1)).le
    (betaSeq_anti hη₀.le hK k.le_succ) 2
  have hβ_one : η * alphaSeq K₀ k * dSeq K₀ k ^ 2 ≤ 1 := by
    simpa [betaSeq_def] using betaSeq_le_one hK k
  have hsinc_tail :
      η * rSeq K₀ (k + 2) * dSeq K₀ (k + 1) ^ 2 * |Real.sinc (betaSeq η K₀ (k + 1)) - 1| +
        η * rSeq K₀ (k + 1) * dSeq K₀ k ^ 2 * |Real.sinc (betaSeq η K₀ k) - 1| ≤
        (1 / 3 : ℝ) * η * alphaSeq K₀ k * dSeq K₀ k ^ 4 := by
    have hd_sq := pow_le_pow_left₀ hd1_pos hd_le 2
    have hs1 : |Real.sinc (betaSeq η K₀ (k + 1)) - 1| ≤ betaSeq η K₀ k ^ 2 / 6 :=
      (abs_sinc_sub_one_le _).trans (div_le_div_of_nonneg_right hβ1_le (by norm_num))
    have hs0 := abs_sinc_sub_one_le (betaSeq η K₀ k)
    have hA : η * rSeq K₀ (k + 2) * dSeq K₀ (k + 1) ^ 2 * |Real.sinc (betaSeq η K₀ (k + 1)) - 1| ≤
        η * 1 * dSeq K₀ k ^ 2 * (betaSeq η K₀ k ^ 2 / 6) := by gcongr
    have hB : η * rSeq K₀ (k + 1) * dSeq K₀ k ^ 2 * |Real.sinc (betaSeq η K₀ k) - 1| ≤
        η * 1 * dSeq K₀ k ^ 2 * (betaSeq η K₀ k ^ 2 / 6) := by gcongr
    have hprod1 : η * (η * alphaSeq K₀ k * dSeq K₀ k ^ 2) ≤ 1 * 1 :=
      mul_le_mul (by linarith) hβ_one (by positivity) zero_le_one
    calc _ ≤ (1 / 3 : ℝ) * η * dSeq K₀ k ^ 2 * betaSeq η K₀ k ^ 2 := by linarith
      _ = (1 / 3 : ℝ) * (η * (η * alphaSeq K₀ k * dSeq K₀ k ^ 2)) *
            (η * alphaSeq K₀ k * dSeq K₀ k ^ 4) := by rw [betaSeq_def]; ring
      _ ≤ (1 / 3 : ℝ) * (1 * 1) * (η * alphaSeq K₀ k * dSeq K₀ k ^ 4) := by gcongr
      _ = _ := by ring
  rw [show bCoeff η K₀ (k + 1) - bCoeff η K₀ k =
      η * (rSeq K₀ (k + 2) * dSeq K₀ (k + 1) ^ 2 - rSeq K₀ (k + 1) * dSeq K₀ k ^ 2) +
        η * rSeq K₀ (k + 2) * dSeq K₀ (k + 1) ^ 2 * (Real.sinc (betaSeq η K₀ (k + 1)) - 1) -
        η * rSeq K₀ (k + 1) * dSeq K₀ k ^ 2 * (Real.sinc (betaSeq η K₀ k) - 1) by
      rw [hb_eq (k + 1), hb_eq k]; ring]
  calc _ ≤ η * |rSeq K₀ (k + 2) * dSeq K₀ (k + 1) ^ 2 - rSeq K₀ (k + 1) * dSeq K₀ k ^ 2| +
          (η * rSeq K₀ (k + 2) * dSeq K₀ (k + 1) ^ 2 * |Real.sinc (betaSeq η K₀ (k + 1)) - 1| +
            η * rSeq K₀ (k + 1) * dSeq K₀ k ^ 2 * |Real.sinc (betaSeq η K₀ k) - 1|) := by
        grw [abs_sub, abs_add_le]; simp only [abs_mul, abs_pow, abs_of_pos hη₀,
          abs_of_nonneg hr_pos1, abs_of_nonneg hr_pos2, abs_of_nonneg hd_pos,
          abs_of_nonneg hd1_pos]; ring_nf; rfl
    _ ≤ η * (6 * alphaSeq K₀ k * dSeq K₀ k ^ 4) +
          (1 / 3 : ℝ) * η * alphaSeq K₀ k * dSeq K₀ k ^ 4 := by gcongr
    _ = _ := by ring

/-- Consecutive gradient difference bound `‖v_{k+1} - v_k‖ ≤ (27 / 2) π η ‖p^{k+1} - p^k‖`. -/
theorem norm_jetGrad_succ_sub_le {η : ℝ} {K₀ : ℕ} (hη₀ : 0 < η) (hη₁ : η ≤ 1 / 2)
    (hK : HasValidK0 η K₀) (k : ℕ) :
    ‖jetGrad η K₀ (k + 1) - jetGrad η K₀ k‖ ≤
      (27 / 2 * Real.pi) * η * ‖spiralPt η K₀ (k + 1) - spiralPt η K₀ k‖ := by
  have hα_pos := (alphaSeq_pos hK k).le; have hα1_le := alphaSeq_anti hK k.le_succ
  have hα_le1 : alphaSeq K₀ k ≤ 1 := by
    have := five_lt_K0 hK; rw [alphaSeq_def, deltaSeq_def]
    exact inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) k])
  have hd_pos := (dSeq_pos hK k).le; have hd1_pos := (dSeq_pos hK (k + 1)).le
  have hd1_le := dSeq_anti hK k.le_succ; have hd_η2 := dSeq_le_eta_sq hK k
  have hc0 := (cCoeff_bounds hK k).1; have hc1 := (cCoeff_bounds hK k).2
  have hc0' := (cCoeff_bounds hK (k + 1)).1; have hc1' := (cCoeff_bounds hK (k + 1)).2
  have hc_diff : |cCoeff η K₀ (k + 1) - cCoeff η K₀ k| ≤
      η ^ 2 * alphaSeq K₀ k * dSeq K₀ k ^ 4 := by
    have := pow_le_pow_left₀ hd1_pos hd1_le 4
    have := hc1'.trans (by gcongr : (1 / 2) * η ^ 2 * alphaSeq K₀ (k + 1) * dSeq K₀ (k + 1) ^ 4 ≤
      (1 / 2) * η ^ 2 * alphaSeq K₀ k * dSeq K₀ k ^ 4)
    grw [abs_sub]; rw [abs_of_nonneg hc0', abs_of_nonneg hc0]; linarith
  have ha_diff : |aCoeff η K₀ (k + 1) - aCoeff η K₀ k| ≤
      12 * alphaSeq K₀ k * dSeq K₀ k ^ 3 + η ^ 2 * alphaSeq K₀ k * dSeq K₀ k ^ 4 := by
    rw [aCoeff, aCoeff, show -rhoSeq K₀ (k + 1) + cCoeff η K₀ (k + 1) -
      (-rhoSeq K₀ k + cCoeff η K₀ k) = -(rhoSeq K₀ (k + 1) - rhoSeq K₀ k) +
      (cCoeff η K₀ (k + 1) - cCoeff η K₀ k) by ring]
    grw [abs_add_le, abs_neg]; exact add_le_add (abs_rhoSeq_succ_sub_le hK k) hc_diff
  have ha1_bound : |aCoeff η K₀ (k + 1)| ≤
      2 * dSeq K₀ k ^ 3 + (1 / 2) * η ^ 2 * alphaSeq K₀ k * dSeq K₀ k ^ 4 := by
    have := pow_le_pow_left₀ hd1_pos hd1_le 3; have := pow_le_pow_left₀ hd1_pos hd1_le 4
    exact (abs_aCoeff_le hK (k + 1)).trans (by gcongr)
  have hb1_bound : |bCoeff η K₀ (k + 1)| ≤ η * dSeq K₀ k ^ 2 := by
    have := pow_le_pow_left₀ hd1_pos hd1_le 2
    exact (abs_bCoeff_le hη₀ hK (k + 1)).trans (by gcongr)
  have hu_diff : ‖unitVec (phiSeq η K₀ (k + 1)) - unitVec (phiSeq η K₀ k)‖ ≤ betaSeq η K₀ k :=
    (norm_unitVec_sub_le _ _).trans
      (by rw [phiSeq_succ, add_sub_cancel_left, abs_of_nonneg (betaSeq_pos hη₀ hK k).le])
  have he_diff : ‖orthoVec (phiSeq η K₀ (k + 1)) - orthoVec (phiSeq η K₀ k)‖ ≤ betaSeq η K₀ k :=
    (norm_orthoVec_sub_le _ _).trans
      (by rw [phiSeq_succ, add_sub_cancel_left, abs_of_nonneg (betaSeq_pos hη₀ hK k).le])
  have hv_norm : ‖jetGrad η K₀ (k + 1) - jetGrad η K₀ k‖ ≤
      |aCoeff η K₀ (k + 1) - aCoeff η K₀ k| + |bCoeff η K₀ (k + 1) - bCoeff η K₀ k| +
        (|aCoeff η K₀ (k + 1)| + |bCoeff η K₀ (k + 1)|) * betaSeq η K₀ k := by
    rw [show jetGrad η K₀ (k + 1) - jetGrad η K₀ k =
        ((aCoeff η K₀ (k + 1) - aCoeff η K₀ k) • unitVec (phiSeq η K₀ k) +
          aCoeff η K₀ (k + 1) • (unitVec (phiSeq η K₀ (k + 1)) - unitVec (phiSeq η K₀ k))) -
        ((bCoeff η K₀ (k + 1) - bCoeff η K₀ k) • orthoVec (phiSeq η K₀ k) +
          bCoeff η K₀ (k + 1) • (orthoVec (phiSeq η K₀ (k + 1)) - orthoVec (phiSeq η K₀ k))) by
        rw [jetGrad_eq_frame η K₀ hK (k + 1), jetGrad_eq_frame η K₀ hK k]; module]
    calc _ ≤ |aCoeff η K₀ (k + 1) - aCoeff η K₀ k| + |aCoeff η K₀ (k + 1)| * betaSeq η K₀ k +
            (|bCoeff η K₀ (k + 1) - bCoeff η K₀ k| + |bCoeff η K₀ (k + 1)| * betaSeq η K₀ k) := by
          grw [norm_sub_le, norm_add_le, norm_add_le]
          simp only [norm_smul, norm_unitVec, norm_orthoVec, mul_one, Real.norm_eq_abs]; gcongr
      _ = _ := by ring
  have hβ_pos := (betaSeq_pos hη₀ hK k).le; have hb_diff := abs_bCoeff_succ_sub_le hη₀ hη₁ hK k
  have hprelim : ‖jetGrad η K₀ (k + 1) - jetGrad η K₀ k‖ ≤ 12 * alphaSeq K₀ k * dSeq K₀ k ^ 3 +
      (2 * η ^ 2 * alphaSeq K₀ k + 19 / 3 * η * alphaSeq K₀ k) * dSeq K₀ k ^ 4 +
      2 * η * alphaSeq K₀ k * dSeq K₀ k ^ 5 + 1 / 2 * η ^ 3 * alphaSeq K₀ k ^ 2 * dSeq K₀ k ^ 6 :=
    hv_norm.trans ((by gcongr : _ ≤ (12 * alphaSeq K₀ k * dSeq K₀ k ^ 3 +
      η ^ 2 * alphaSeq K₀ k * dSeq K₀ k ^ 4) + (19 / 3 : ℝ) * η * alphaSeq K₀ k * dSeq K₀ k ^ 4 +
      (2 * dSeq K₀ k ^ 3 + (1 / 2) * η ^ 2 * alphaSeq K₀ k * dSeq K₀ k ^ 4 +
        η * dSeq K₀ k ^ 2) * betaSeq η K₀ k).trans_eq (by rw [betaSeq_def]; ring))
  have hd2_le : dSeq K₀ k ^ 2 ≤ η ^ 4 := (pow_le_pow_left₀ hd_pos hd_η2 2).trans_eq (by ring)
  have hd3_le : dSeq K₀ k ^ 3 ≤ η ^ 6 := (pow_le_pow_left₀ hd_pos hd_η2 3).trans_eq (by ring)
  have hd4_le : dSeq K₀ k ^ 4 ≤ η ^ 8 := (pow_le_pow_left₀ hd_pos hd_η2 4).trans_eq (by ring)
  let T := alphaSeq K₀ k * dSeq K₀ k ^ 2; let S := η ^ 2 * T; have hT : 0 ≤ T := by positivity
  have hS_nn : 0 ≤ S := by positivity
  have h1 : 12 * alphaSeq K₀ k * dSeq K₀ k ^ 3 ≤ 12 * S := by
    rw [show 12 * alphaSeq K₀ k * dSeq K₀ k ^ 3 = 12 * dSeq K₀ k * T by dsimp [T]; ring,
      show 12 * S = 12 * η ^ 2 * T by dsimp [S]; ring]; gcongr
  have h2 : (2 * η ^ 2 * alphaSeq K₀ k + 19 / 3 * η * alphaSeq K₀ k) * dSeq K₀ k ^ 4 ≤
      (2 * η ^ 4 + 19 / 3 * η ^ 3) * S := by
    rw [show (2 * η ^ 2 * alphaSeq K₀ k + 19 / 3 * η * alphaSeq K₀ k) * dSeq K₀ k ^ 4 =
        (2 * η ^ 2 + 19 / 3 * η) * dSeq K₀ k ^ 2 * T by dsimp [T]; ring,
      show (2 * η ^ 4 + 19 / 3 * η ^ 3) * S = (2 * η ^ 2 + 19 / 3 * η) * η ^ 4 * T by
        dsimp [S]; ring]; gcongr
  have h3 : 2 * η * alphaSeq K₀ k * dSeq K₀ k ^ 5 ≤ 2 * η ^ 5 * S := by
    rw [show 2 * η * alphaSeq K₀ k * dSeq K₀ k ^ 5 = 2 * η * dSeq K₀ k ^ 3 * T by dsimp [T]; ring,
      show 2 * η ^ 5 * S = 2 * η * η ^ 6 * T by dsimp [S]; ring]; gcongr
  have h4 : 1 / 2 * η ^ 3 * alphaSeq K₀ k ^ 2 * dSeq K₀ k ^ 6 ≤ 1 / 2 * η ^ 9 * S := by
    rw [show 1 / 2 * η ^ 3 * alphaSeq K₀ k ^ 2 * dSeq K₀ k ^ 6 =
        1 / 2 * η ^ 3 * alphaSeq K₀ k * dSeq K₀ k ^ 4 * T by dsimp [T]; ring,
      show 1 / 2 * η ^ 9 * S = 1 / 2 * η ^ 3 * 1 * η ^ 8 * T by dsimp [S]; ring]; gcongr
  have hpoly : 12 + (2 * η ^ 4 + 19 / 3 * η ^ 3) + 2 * η ^ 5 + 1 / 2 * η ^ 9 ≤ 27 / 2 := by
    have := pow_le_pow_left₀ hη₀.le hη₁ 3; have := pow_le_pow_left₀ hη₀.le hη₁ 4
    have := pow_le_pow_left₀ hη₀.le hη₁ 5; have := pow_le_pow_left₀ hη₀.le hη₁ 9; linarith
  have hstep1 : ‖jetGrad η K₀ (k + 1) - jetGrad η K₀ k‖ ≤ (27 / 2 : ℝ) * S := by
    calc _ ≤ (12 + (2 * η ^ 4 + 19 / 3 * η ^ 3) + 2 * η ^ 5 + 1 / 2 * η ^ 9) * S := by linarith
      _ ≤ (27 / 2 : ℝ) * S := mul_le_mul_of_nonneg_right hpoly hS_nn
  have hβ_chord : η * alphaSeq K₀ k * dSeq K₀ k ^ 2 ≤
      Real.pi * ‖spiralPt η K₀ (k + 1) - spiralPt η K₀ k‖ :=
    (div_le_iff₀' Real.pi_pos).1 (by rw [← betaSeq_def]; exact chord_lower_bound hη₀ hK k)
  calc _ ≤ (27 / 2 : ℝ) * η * (η * alphaSeq K₀ k * dSeq K₀ k ^ 2) := by
        linarith [show S = η * (η * alphaSeq K₀ k * dSeq K₀ k ^ 2) by dsimp [S, T]; ring]
    _ ≤ (27 / 2 : ℝ) * η * (Real.pi * ‖spiralPt η K₀ (k + 1) - spiralPt η K₀ k‖) := by gcongr
    _ = (27 / 2 * Real.pi) * η * ‖spiralPt η K₀ (k + 1) - spiralPt η K₀ k‖ := by ring

private theorem tail_inv_add_log_sq_summable_and_le {a : ℝ} (ha : Real.exp 4 < a) :
    Summable (fun l : ℕ ↦ 1 / ((a + l) * (Real.log (a + l)) ^ 2)) ∧
      ∑' l : ℕ, 1 / ((a + l) * (Real.log (a + l)) ^ 2) ≤ 2 / Real.log a := by
  have ha5 := five_lt_exp_four.trans ha
  have hlog4 : 4 < Real.log a := (Real.lt_log_iff_exp_lt (by linarith)).2 ha
  let g (t : ℝ) : ℝ := -(Real.log (a + t))⁻¹
  let f (t : ℝ) : ℝ := 1 / ((a + t) * (Real.log (a + t)) ^ 2)
  have hderiv : ∀ t ∈ Ici (0 : ℝ), HasDerivAt g (f t) t := fun t ht ↦ by
    have hat1 : 1 < a + t := by linarith [mem_Ici.mp ht]
    have hlogt := Real.log_pos hat1
    refine ((Real.hasDerivAt_inv_log (by linarith) hat1.ne' (by linarith)).comp t
      ((hasDerivAt_id t).const_add a)).neg.congr_deriv ?_; dsimp only [f]; field_simp
  have hf_nonneg : ∀ t ∈ Ioi (0 : ℝ), 0 ≤ f t := fun t ht ↦ by
    have hat0 : 0 < a + t := by linarith [mem_Ioi.mp ht]
    have := Real.log_pos (by linarith [mem_Ioi.mp ht] : 1 < a + t); dsimp only [f]; positivity
  have hg_tendsto : Tendsto g atTop (𝓝 0) := by
    simpa [g] using (Real.tendsto_log_atTop.comp
      ((tendsto_const_nhds (x := a)).add_atTop tendsto_id)).inv_tendsto_atTop.neg
  have hf_int := integrableOn_Ioi_deriv_of_nonneg' hderiv hf_nonneg hg_tendsto
  have hf_int_val : ∫ t in Ioi (0 : ℝ), f t = 1 / Real.log a := by
    simpa [g] using integral_Ioi_of_hasDerivAt_of_nonneg' hderiv hf_nonneg hg_tendsto
  have hf_anti : AntitoneOn f (Ici 0) := fun x hx y hy hxy ↦ by
    have hx0 := mem_Ici.mp hx; have hy0 := mem_Ici.mp hy
    have hxlog := Real.log_pos (by linarith : 1 < a + x)
    have hsq := pow_le_pow_left₀ hxlog.le
      (Real.log_le_log (by linarith : 0 < a + x) (by linarith : a + x ≤ a + y)) 2
    exact one_div_le_one_div_of_le (by positivity)
      (mul_le_mul (by linarith : a + x ≤ a + y) hsq (by positivity) (by linarith : 0 ≤ a + y))
  have hf0 : f 0 ≤ 1 / Real.log a := by
    dsimp only [f]; rw [add_zero, div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
  have h2a : 1 / Real.log a + 1 / Real.log a = 2 / Real.log a := by ring
  exact ⟨hf_anti.summable_of_integrableOn_Ioi_zero hf_int hf_nonneg,
    (hf_anti.tsum_le_integral hf_int hf_nonneg).trans (by rw [hf_int_val]; linarith [hf0, h2a])⟩

/-- Summability and upper bound `a_k ≤ (25 / 4) η² d_k²` for `jetVal`. -/
theorem summable_and_jetVal_bounds {η : ℝ} {K₀ : ℕ} (hη₀ : 0 < η) (hη₁ : η ≤ 1 / 2)
    (hK : HasValidK0 η K₀) (k : ℕ) :
    Summable (fun l ↦ alphaSeq K₀ (k + l) * ‖jetGrad η K₀ (k + l)‖ ^ 2) ∧
      0 ≤ jetVal η K₀ k ∧ jetVal η K₀ k ≤ (25 / 4 : ℝ) * η ^ 2 * dSeq K₀ k ^ 2 := by
  obtain ⟨hsumm_tail, htail_le⟩ := tail_inv_add_log_sq_summable_and_le
    (hK.1.trans_le (le_add_of_nonneg_left (Nat.cast_nonneg k)))
  let maj (l : ℕ) : ℝ :=
    (25 / 8 : ℝ) * η ^ 2 * (1 / (((k : ℝ) + K₀ + l) * (Real.log ((k : ℝ) + K₀ + l)) ^ 2))
  have hnn (l : ℕ) : 0 ≤ alphaSeq K₀ (k + l) * ‖jetGrad η K₀ (k + l)‖ ^ 2 :=
    mul_nonneg (alphaSeq_pos hK (k + l)).le (sq_nonneg _)
  have hle (l : ℕ) : alphaSeq K₀ (k + l) * ‖jetGrad η K₀ (k + l)‖ ^ 2 ≤ maj l := by
    have hvsq : ‖jetGrad η K₀ (k + l)‖ ^ 2 ≤ (25 / 4 : ℝ) * η ^ 2 * dSeq K₀ (k + l) ^ 4 :=
      (pow_le_pow_left₀ (norm_nonneg _) (norm_jetGrad_le hη₀ hη₁ hK (k + l)) 2).trans_eq (by ring)
    have hlog := four_lt_log_add hK (k + l)
    rw [show ((k + l : ℕ) : ℝ) + K₀ = (k : ℝ) + K₀ + l by push_cast; ring] at hlog
    have hd4 : dSeq K₀ (k + l) ^ 4 = (Real.log ((k : ℝ) + K₀ + l) ^ 2)⁻¹ := by
      rw [dSeq_def, one_div, inv_pow, show ((k + l : ℕ) : ℝ) + K₀ = (k : ℝ) + K₀ + l by
        push_cast; ring, show (Real.sqrt (Real.log ((k : ℝ) + K₀ + l))) ^ 4 =
        (Real.sqrt (Real.log ((k : ℝ) + K₀ + l)) ^ 2) ^ 2 by ring, Real.sq_sqrt (by linarith)]
    have hα : alphaSeq K₀ (k + l) ≤ 1 / (2 * ((k : ℝ) + K₀ + l)) := by
      have := five_lt_K0 hK; rw [alphaSeq_def, deltaSeq_def, one_div]
      refine inv_anti₀ (by positivity) ?_; push_cast; linarith
    refine (mul_le_mul hα hvsq (sq_nonneg _) (by positivity)).trans_eq ?_
    dsimp only [maj]; rw [hd4]; field_simp; ring
  have hsm := hsumm_tail.mul_left ((25 / 8 : ℝ) * η ^ 2)
  have hsumm := Summable.of_nonneg_of_le hnn hle hsm
  have h1 := hsumm.tsum_le_tsum hle hsm
  have h2 : ∑' l : ℕ, maj l = (25 / 8 : ℝ) * η ^ 2 *
      ∑' l : ℕ, 1 / (((k : ℝ) + K₀ + l) * (Real.log ((k : ℝ) + K₀ + l)) ^ 2) := tsum_mul_left
  have hd2 : dSeq K₀ k ^ 2 = 1 / Real.log ((k : ℝ) + K₀) := by
    rw [dSeq_def, div_pow, one_pow, Real.sq_sqrt (by linarith [four_lt_log_add hK k])]
  rw [← jetVal_def, h2] at h1
  exact ⟨hsumm, tsum_nonneg hnn,
    (h1.trans (mul_le_mul_of_nonneg_left htail_le (by positivity))).trans_eq (by rw [hd2]; ring)⟩

/-- Summability of the series defining `jetVal η K₀ k`. -/
theorem summable_jetVal_term {η : ℝ} {K₀ : ℕ} (hη₀ : 0 < η) (hη₁ : η ≤ 1 / 2)
    (hK : HasValidK0 η K₀) (k : ℕ) :
    Summable (fun l ↦ alphaSeq K₀ (k + l) * ‖jetGrad η K₀ (k + l)‖ ^ 2) :=
  (summable_and_jetVal_bounds hη₀ hη₁ hK k).1

/-- Recurrence `a_{k+1} - a_k = -α_k ‖v_k‖²`. -/
theorem jetVal_succ_sub {η : ℝ} {K₀ : ℕ} (hη₀ : 0 < η) (hη₁ : η ≤ 1 / 2)
    (hK : HasValidK0 η K₀) (k : ℕ) :
    jetVal η K₀ (k + 1) - jetVal η K₀ k = -(alphaSeq K₀ k * ‖jetGrad η K₀ k‖ ^ 2) := by
  have hsplit := (summable_jetVal_term hη₀ hη₁ hK k).tsum_eq_zero_add
  simp only [add_zero] at hsplit
  have hshift : (∑' l : ℕ, alphaSeq K₀ (k + (l + 1)) * ‖jetGrad η K₀ (k + (l + 1))‖ ^ 2) =
      jetVal η K₀ (k + 1) := by
    rw [jetVal_def]; refine tsum_congr fun l ↦ ?_; rw [show k + (l + 1) = k + 1 + l by omega]
  have hval_k : jetVal η K₀ k = alphaSeq K₀ k * ‖jetGrad η K₀ k‖ ^ 2 + jetVal η K₀ (k + 1) := by
    rw [jetVal_def, hsplit, hshift]
  rw [hval_k]; ring

/-- Every prescribed value `a_k` is strictly positive. -/
theorem jetVal_pos {η : ℝ} {K₀ : ℕ} (hη₀ : 0 < η) (hη₁ : η ≤ 1 / 2)
    (hK : HasValidK0 η K₀) (k : ℕ) : 0 < jetVal η K₀ k := by
  have hrec := jetVal_succ_sub hη₀ hη₁ hK k
  have hnonneg := (summable_and_jetVal_bounds hη₀ hη₁ hK (k + 1)).2.1
  have hpne :=
    (div_pos (betaSeq_pos hη₀ hK k) Real.pi_pos).trans_le (chord_lower_bound hη₀ hK k)
  have hvpos : 0 < ‖jetGrad η K₀ k‖ := by
    rw [jetGrad_def, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (alphaSeq_pos hK k).le),
      norm_sub_rev]; exact mul_pos (inv_pos.mpr (alphaSeq_pos hK k)) hpne
  linarith [mul_pos (alphaSeq_pos hK k) (pow_pos hvpos 2)]

/-- Bundled elementary spiral estimates (`d_k`, `v_k`, `v_{k+1} - v_k`, and `a_k`). -/
theorem elementary_spiral_estimates {η : ℝ} {K₀ : ℕ} (hη₀ : 0 < η) (hη₁ : η ≤ 1 / 2)
    (hK : HasValidK0 η K₀) (k : ℕ) :
    (0 < dSeq K₀ k - dSeq K₀ (k + 1) ∧
        dSeq K₀ k - dSeq K₀ (k + 1) ≤ 2 * alphaSeq K₀ k * dSeq K₀ k ^ 3) ∧
      ‖jetGrad η K₀ k‖ ≤ (5 / 2 : ℝ) * η * dSeq K₀ k ^ 2 ∧
      ‖jetGrad η K₀ (k + 1) - jetGrad η K₀ k‖ ≤
        (27 / 2 * Real.pi) * η * ‖spiralPt η K₀ (k + 1) - spiralPt η K₀ k‖ ∧
      (Summable (fun l ↦ alphaSeq K₀ (k + l) * ‖jetGrad η K₀ (k + l)‖ ^ 2) ∧
        0 ≤ jetVal η K₀ k ∧ jetVal η K₀ k ≤ (25 / 4 : ℝ) * η ^ 2 * dSeq K₀ k ^ 2) :=
  ⟨dSeq_sub_succ_bounds hK k, norm_jetGrad_le hη₀ hη₁ hK k,
    norm_jetGrad_succ_sub_le hη₀ hη₁ hK k, summable_and_jetVal_bounds hη₀ hη₁ hK k⟩

/-! ### Local half-turn and quadratic Whitney-jet remainder -/

private theorem local_half_turn_of_le {η : ℝ} {K₀ i j : ℕ} (hη₀ : 0 < η) (hη₁ : η ≤ 1 / 2)
    (hK : HasValidK0 η K₀) (hij : j ≤ i) (hφ₀ : 0 ≤ phiSeq η K₀ i - phiSeq η K₀ j)
    (hφπ : phiSeq η K₀ i - phiSeq η K₀ j ≤ Real.pi) :
    (∑ l ∈ Finset.Ico j i, ‖spiralPt η K₀ (l + 1) - spiralPt η K₀ l‖ ≤
        (1 + Real.pi / Real.sqrt 2) * ‖spiralPt η K₀ i - spiralPt η K₀ j‖) ∧
      ‖jetGrad η K₀ i - jetGrad η K₀ j‖ ≤
        (27 / 2 * Real.pi * (1 + Real.pi / Real.sqrt 2)) * η *
          ‖spiralPt η K₀ i - spiralPt η K₀ j‖ := by
  have hri_nn : 0 ≤ rSeq K₀ i := by linarith [rSeq_ge_half hK i]
  have hstep (l : ℕ) (hl : l ∈ Finset.Ico j i) : ‖spiralPt η K₀ (l + 1) - spiralPt η K₀ l‖ ≤
      (rSeq K₀ (l + 1) - rSeq K₀ l) + rSeq K₀ i * (phiSeq η K₀ (l + 1) - phiSeq η K₀ l) := by
    have hrl_nn : 0 ≤ rSeq K₀ l := by linarith [rSeq_ge_half hK l]
    have hrl_le := rSeq_mono hK (Nat.le_of_lt (Finset.mem_Ico.mp hl).2)
    have hrr : 0 ≤ rSeq K₀ (l + 1) - rSeq K₀ l := sub_nonneg.mpr (rSeq_mono hK l.le_succ)
    have hφ_nn : 0 ≤ phiSeq η K₀ (l + 1) - phiSeq η K₀ l := by
      rw [phiSeq_succ, add_sub_cancel_left]; exact (betaSeq_pos hη₀ hK l).le
    have hnorm_u := (norm_unitVec_sub_le (phiSeq η K₀ (l + 1)) (phiSeq η K₀ l)).trans_eq
      (abs_of_nonneg hφ_nn)
    rw [show spiralPt η K₀ (l + 1) - spiralPt η K₀ l =
        (rSeq K₀ (l + 1) - rSeq K₀ l) • unitVec (phiSeq η K₀ (l + 1)) +
          rSeq K₀ l • (unitVec (phiSeq η K₀ (l + 1)) - unitVec (phiSeq η K₀ l)) by
        rw [spiralPt_def, spiralPt_def]; module]
    calc _ ≤ (rSeq K₀ (l + 1) - rSeq K₀ l) +
            rSeq K₀ l * ‖unitVec (phiSeq η K₀ (l + 1)) - unitVec (phiSeq η K₀ l)‖ := by
          grw [norm_add_le]; rw [norm_smul, norm_smul, norm_unitVec, mul_one,
            Real.norm_of_nonneg hrr, Real.norm_of_nonneg hrl_nn]
      _ ≤ _ := by gcongr
  have hsum_step : ∑ l ∈ Finset.Ico j i, ‖spiralPt η K₀ (l + 1) - spiralPt η K₀ l‖ ≤
      (rSeq K₀ i - rSeq K₀ j) + rSeq K₀ i * (phiSeq η K₀ i - phiSeq η K₀ j) :=
    (Finset.sum_le_sum hstep).trans_eq (by rw [Finset.sum_add_distrib, ← Finset.mul_sum,
      sum_Ico_succ_sub (rSeq K₀) hij, sum_Ico_succ_sub (phiSeq η K₀) hij])
  let D := ‖spiralPt η K₀ i - spiralPt η K₀ j‖; let φ := phiSeq η K₀ i - phiSeq η K₀ j
  have hDsq : D ^ 2 = (rSeq K₀ i - rSeq K₀ j) ^ 2 +
      4 * rSeq K₀ i * rSeq K₀ j * Real.sin (φ / 2) ^ 2 := by
    simpa [D, φ, spiralPt_def] using
      norm_sq_smul_unitVec_sub (rSeq K₀ i) (rSeq K₀ j) (phiSeq η K₀ i) (phiSeq η K₀ j)
  have hrj_half := rSeq_ge_half hK j; have hri_le1 := (rSeq_lt_one hK i).le
  have hr_diff_le : rSeq K₀ i - rSeq K₀ j ≤ D :=
    (sq_le_sq₀ (sub_nonneg.mpr (rSeq_mono hK hij)) (norm_nonneg _)).1
      (by linarith [show 0 ≤ 4 * rSeq K₀ i * rSeq K₀ j * Real.sin (φ / 2) ^ 2 by positivity])
  have hsin : φ / Real.pi ≤ Real.sin (φ / 2) := by
    have := Real.mul_le_sin (div_nonneg hφ₀ zero_le_two) (by linarith)
    linarith [show (2 : ℝ) / Real.pi * (φ / 2) = φ / Real.pi by ring]
  have hri_φ_le : rSeq K₀ i * φ ≤ (Real.pi / Real.sqrt 2) * D := by
    have hsinsq := pow_le_pow_left₀ (div_nonneg hφ₀ Real.pi_pos.le) hsin 2
    have hri_sq : rSeq K₀ i ^ 2 ≤ 2 * rSeq K₀ i * rSeq K₀ j := by nlinarith
    have hle : 4 * rSeq K₀ i * rSeq K₀ j * Real.sin (φ / 2) ^ 2 ≤ D ^ 2 := by
      nlinarith [sq_nonneg (rSeq K₀ i - rSeq K₀ j)]
    have hsq2 : (rSeq K₀ i * φ) ^ 2 ≤ ((Real.pi / Real.sqrt 2) * D) ^ 2 := by
      calc _ = rSeq K₀ i ^ 2 * Real.pi ^ 2 * (φ / Real.pi) ^ 2 := by field_simp [Real.pi_ne_zero]
        _ ≤ (2 * rSeq K₀ i * rSeq K₀ j) * Real.pi ^ 2 * Real.sin (φ / 2) ^ 2 := by gcongr
        _ = (Real.pi ^ 2 / 2) * (4 * rSeq K₀ i * rSeq K₀ j * Real.sin (φ / 2) ^ 2) := by ring
        _ ≤ (Real.pi ^ 2 / 2) * D ^ 2 := by gcongr
        _ = ((Real.pi / Real.sqrt 2) * D) ^ 2 := by
            rw [mul_pow, div_pow, Real.sq_sqrt (by norm_num)]
    exact (sq_le_sq₀ (mul_nonneg hri_nn hφ₀) (by positivity)).1 hsq2
  have harc : ∑ l ∈ Finset.Ico j i, ‖spiralPt η K₀ (l + 1) - spiralPt η K₀ l‖ ≤
      (1 + Real.pi / Real.sqrt 2) * D := by linarith
  have hgrad : ‖jetGrad η K₀ i - jetGrad η K₀ j‖ ≤
      (27 / 2 * Real.pi * (1 + Real.pi / Real.sqrt 2)) * η * D := by
    rw [← sum_Ico_succ_sub (fun m ↦ jetGrad η K₀ m) hij]
    calc _ ≤ ∑ l ∈ Finset.Ico j i, (27 / 2 * Real.pi) * η *
            ‖spiralPt η K₀ (l + 1) - spiralPt η K₀ l‖ := (norm_sum_le _ _).trans
          (Finset.sum_le_sum fun l _ ↦ norm_jetGrad_succ_sub_le hη₀ hη₁ hK l)
      _ = (27 / 2 * Real.pi) * η *
            ∑ l ∈ Finset.Ico j i, ‖spiralPt η K₀ (l + 1) - spiralPt η K₀ l‖ := by
          rw [← Finset.mul_sum]
      _ ≤ (27 / 2 * Real.pi) * η * ((1 + Real.pi / Real.sqrt 2) * D) := by gcongr
      _ = _ := by ring
  exact ⟨harc, hgrad⟩

/-- Local half-turn arc-length and gradient-Lipschitz estimates when `0 ≤ φ_i - φ_j ≤ π`. -/
theorem local_half_turn {η : ℝ} {K₀ i j : ℕ} (hη₀ : 0 < η) (hη₁ : η ≤ 1 / 2)
    (hK : HasValidK0 η K₀) (hij : j < i) (hφ₀ : 0 ≤ phiSeq η K₀ i - phiSeq η K₀ j)
    (hφπ : phiSeq η K₀ i - phiSeq η K₀ j ≤ Real.pi) :
    (∑ l ∈ Finset.Ico j i, ‖spiralPt η K₀ (l + 1) - spiralPt η K₀ l‖ ≤
        (1 + Real.pi / Real.sqrt 2) * ‖spiralPt η K₀ i - spiralPt η K₀ j‖) ∧
      ‖jetGrad η K₀ i - jetGrad η K₀ j‖ ≤
        (27 / 2 * Real.pi * (1 + Real.pi / Real.sqrt 2)) * η *
          ‖spiralPt η K₀ i - spiralPt η K₀ j‖ :=
  local_half_turn_of_le hη₀ hη₁ hK hij.le hφ₀ hφπ

/-- Local quadratic Whitney remainder when `0 ≤ φ_i - φ_j ≤ π`. -/
theorem local_quadratic {η : ℝ} {K₀ i j : ℕ} (hη₀ : 0 < η) (hη₁ : η ≤ 1 / 2)
    (hK : HasValidK0 η K₀) (hij : j < i) (hφ₀ : 0 ≤ phiSeq η K₀ i - phiSeq η K₀ j)
    (hφπ : phiSeq η K₀ i - phiSeq η K₀ j ≤ Real.pi) :
    |jetVal η K₀ i - jetVal η K₀ j - ⟪jetGrad η K₀ j, spiralPt η K₀ i - spiralPt η K₀ j⟫| ≤
      (27 / 2 * Real.pi * (1 + Real.pi / Real.sqrt 2) ^ 3) * η *
        ‖spiralPt η K₀ i - spiralPt η K₀ j‖ ^ 2 := by
  have hp_step (l : ℕ) : spiralPt η K₀ (l + 1) - spiralPt η K₀ l =
      -(alphaSeq K₀ l • jetGrad η K₀ l) := by
    rw [jetGrad_def, smul_smul, mul_inv_cancel₀ (alphaSeq_pos hK l).ne', one_smul, neg_sub]
  have hp_tele : spiralPt η K₀ i - spiralPt η K₀ j =
      -(∑ l ∈ Finset.Ico j i, alphaSeq K₀ l • jetGrad η K₀ l) := by
    rw [← sum_Ico_succ_sub (fun m ↦ spiralPt η K₀ m) hij.le]
    simp_rw [hp_step, Finset.sum_neg_distrib]
  have ha_tele : jetVal η K₀ i - jetVal η K₀ j =
      -(∑ l ∈ Finset.Ico j i, alphaSeq K₀ l * ‖jetGrad η K₀ l‖ ^ 2) := by
    rw [← sum_Ico_succ_sub (fun m ↦ jetVal η K₀ m) hij.le]
    simp_rw [jetVal_succ_sub hη₀ hη₁ hK, Finset.sum_neg_distrib]
  have hrem : jetVal η K₀ i - jetVal η K₀ j -
      ⟪jetGrad η K₀ j, spiralPt η K₀ i - spiralPt η K₀ j⟫ =
      ∑ l ∈ Finset.Ico j i, alphaSeq K₀ l * ⟪jetGrad η K₀ j - jetGrad η K₀ l, jetGrad η K₀ l⟫ := by
    rw [ha_tele, hp_tele, inner_neg_right, sub_neg_eq_add, inner_sum, ← Finset.sum_neg_distrib,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [real_inner_smul_right, inner_sub_left, real_inner_self_eq_norm_sq]; ring
  let L := ∑ l ∈ Finset.Ico j i, ‖spiralPt η K₀ (l + 1) - spiralPt η K₀ l‖
  have hL_nn : 0 ≤ L := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  have harc := (local_half_turn_of_le hη₀ hη₁ hK hij.le hφ₀ hφπ).1
  have hterm (l : ℕ) (hl : l ∈ Finset.Ico j i) :
      |alphaSeq K₀ l * ⟪jetGrad η K₀ j - jetGrad η K₀ l, jetGrad η K₀ l⟫| ≤
        (27 / 2 * Real.pi * (1 + Real.pi / Real.sqrt 2)) * η * L *
          ‖spiralPt η K₀ (l + 1) - spiralPt η K₀ l‖ := by
    obtain ⟨hjl, hli⟩ := Finset.mem_Ico.mp hl
    have hgrad_l := (local_half_turn_of_le hη₀ hη₁ hK hjl
      (sub_nonneg.mpr (phiSeq_mono hη₀.le hK hjl))
      ((sub_le_sub_right (phiSeq_mono hη₀.le hK hli.le) _).trans hφπ)).2
    have hp_l : ‖spiralPt η K₀ l - spiralPt η K₀ j‖ ≤ L := by
      rw [← sum_Ico_succ_sub (fun m ↦ spiralPt η K₀ m) hjl]
      exact (norm_sum_le _ _).trans (Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.Ico_subset_Ico_right hli.le) fun _ _ _ ↦ norm_nonneg _)
    have hαv : alphaSeq K₀ l * ‖jetGrad η K₀ l‖ = ‖spiralPt η K₀ (l + 1) - spiralPt η K₀ l‖ := by
      rw [hp_step, norm_neg, norm_smul, Real.norm_of_nonneg (alphaSeq_pos hK l).le]
    have hcs := abs_real_inner_le_norm (jetGrad η K₀ j - jetGrad η K₀ l) (jetGrad η K₀ l)
    rw [abs_mul, abs_of_nonneg (alphaSeq_pos hK l).le]
    calc _ ≤ ‖jetGrad η K₀ l - jetGrad η K₀ j‖ * (alphaSeq K₀ l * ‖jetGrad η K₀ l‖) := by
          rw [norm_sub_rev]; nlinarith [alphaSeq_pos hK l]
      _ ≤ ((27 / 2 * Real.pi * (1 + Real.pi / Real.sqrt 2)) * η *
            ‖spiralPt η K₀ l - spiralPt η K₀ j‖) *
            ‖spiralPt η K₀ (l + 1) - spiralPt η K₀ l‖ := by rw [hαv]; gcongr
      _ ≤ _ := by gcongr
  calc _ = |∑ l ∈ Finset.Ico j i,
          alphaSeq K₀ l * ⟪jetGrad η K₀ j - jetGrad η K₀ l, jetGrad η K₀ l⟫| := by rw [hrem]
    _ ≤ (27 / 2 * Real.pi * (1 + Real.pi / Real.sqrt 2)) * η * L ^ 2 := by
        have hsum := (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum hterm)
        rw [← Finset.mul_sum] at hsum; linarith
    _ ≤ (27 / 2 * Real.pi * (1 + Real.pi / Real.sqrt 2)) * η *
          ((1 + Real.pi / Real.sqrt 2) * ‖spiralPt η K₀ i - spiralPt η K₀ j‖) ^ 2 := by
        have := pow_le_pow_left₀ hL_nn harc 2; gcongr
    _ = _ := by ring

/-! ### Different-turn separation -/

private theorem log_log_succ_sub_bounds {n : ℝ} (hn : Real.exp 4 < n) :
    1 / (2 * (n + 1) * Real.log n) ≤ Real.log (Real.log (n + 1)) - Real.log (Real.log n) ∧
      Real.log (Real.log (n + 1)) - Real.log (Real.log n) ≤ 2 / ((n + 1) * Real.log n) := by
  have hn5 := five_lt_exp_four.trans hn
  have hlogn : 4 < Real.log n := (Real.lt_log_iff_exp_lt (by linarith)).2 hn
  obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope (fun t ↦ Real.log (Real.log t))
    (fun t ↦ t⁻¹ / Real.log t) (by linarith : n < n + 1)
    (fun t ht ↦ (Real.hasDerivAt_log_log (by linarith [ht.1]) (by linarith [ht.1])
      (by linarith [ht.1])).continuousAt.continuousWithinAt)
    (fun t ht ↦ Real.hasDerivAt_log_log (by linarith [ht.1]) (by linarith [ht.1])
      (by linarith [ht.1]))
  have hdiff : Real.log (Real.log (n + 1)) - Real.log (Real.log n) = 1 / (ξ * Real.log ξ) := by
    have h1 := hslope.symm; simp only [add_sub_cancel_left, div_one] at h1; rw [h1]; field_simp
  have hξ_pos : 0 < ξ := by linarith [hξ.1]
  have hlog_ξ_pos := Real.log_pos (by linarith [hξ.1])
  have hlog_ξ_le : Real.log ξ ≤ 2 * Real.log n := by
    calc Real.log ξ ≤ Real.log (n + 1) := Real.log_le_log hξ_pos hξ.2.le
      _ ≤ Real.log (n ^ 2) := Real.log_le_log (by linarith) (by nlinarith)
      _ = 2 * Real.log n := by rw [Real.log_pow]; norm_num
  have hlower : 1 / (2 * (n + 1) * Real.log n) ≤
      Real.log (Real.log (n + 1)) - Real.log (Real.log n) := by
    rw [hdiff]; refine one_div_le_one_div_of_le (by positivity) ?_
    nlinarith [mul_le_mul hξ.2.le hlog_ξ_le hlog_ξ_pos.le (by linarith)]
  have hupper : Real.log (Real.log (n + 1)) - Real.log (Real.log n) ≤
      2 / ((n + 1) * Real.log n) := by
    rw [hdiff]
    have h1 : 1 / (ξ * Real.log ξ) ≤ 1 / (n * Real.log n) := one_div_le_one_div_of_le
      (by positivity) (mul_le_mul hξ.1.le (Real.log_le_log (by linarith) hξ.1.le)
        (by linarith) hξ_pos.le)
    refine h1.trans ?_; rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
  exact ⟨hlower, hupper⟩

/-- Different-turn separation: if `j < i` and `φ_i - φ_j ≥ π`, then
`‖p^i - p^j‖ ≥ (1 - exp (-π / 2)) * max d_i d_j`. -/
theorem different_turn_separation {η : ℝ} {K₀ i j : ℕ} (hη₀ : 0 < η) (hη₁ : η ≤ 1 / 2)
    (hK : HasValidK0 η K₀) (hij : j < i) (hφ : Real.pi ≤ phiSeq η K₀ i - phiSeq η K₀ j) :
    (1 - Real.exp (-Real.pi / 2)) * max (dSeq K₀ i) (dSeq K₀ j) ≤
      ‖spiralPt η K₀ i - spiralPt η K₀ j‖ := by
  have hφ_sum : phiSeq η K₀ i - phiSeq η K₀ j =
      (η / 2) * ∑ k ∈ Finset.Ico j i, 1 / (((k : ℝ) + K₀ + 1) * Real.log ((k : ℝ) + K₀)) := by
    rw [← sum_Ico_succ_sub (phiSeq η K₀) hij.le, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have := four_lt_log_add hK k
    rw [phiSeq_succ, add_sub_cancel_left, betaSeq_def, alphaSeq_def, deltaSeq_def, dSeq_def,
      div_pow, one_pow, Real.sq_sqrt (by linarith)]; field_simp
  have hφ_ub : phiSeq η K₀ i - phiSeq η K₀ j ≤
      η * Real.log (Real.log ((i : ℝ) + K₀) / Real.log ((j : ℝ) + K₀)) := by
    have hterm : ∀ k ∈ Finset.Ico j i,
        (η / 2) * (1 / (((k : ℝ) + K₀ + 1) * Real.log ((k : ℝ) + K₀))) ≤
          η * (Real.log (Real.log (((k + 1 : ℕ) : ℝ) + K₀)) -
            Real.log (Real.log ((k : ℝ) + K₀))) := fun k _ ↦ by
      have hb := (log_log_succ_sub_bounds
        (hK.1.trans_le (le_add_of_nonneg_left (Nat.cast_nonneg k)))).1
      push_cast; rw [show (k : ℝ) + 1 + K₀ = (k : ℝ) + K₀ + 1 by ring]
      have := four_lt_log_add hK k; have := five_lt_K0 hK
      have h2 := mul_le_mul_of_nonneg_left hb zero_le_two
      rw [show 2 * (1 / (2 * ((k : ℝ) + K₀ + 1) * Real.log ((k : ℝ) + K₀))) =
          1 / (((k : ℝ) + K₀ + 1) * Real.log ((k : ℝ) + K₀)) by field_simp] at h2
      nlinarith
    rw [hφ_sum, Finset.mul_sum]
    calc _ ≤ ∑ k ∈ Finset.Ico j i, η * (Real.log (Real.log (((k + 1 : ℕ) : ℝ) + K₀)) -
              Real.log (Real.log ((k : ℝ) + K₀))) := Finset.sum_le_sum hterm
      _ = η * (Real.log (Real.log ((i : ℝ) + K₀)) - Real.log (Real.log ((j : ℝ) + K₀))) := by
          rw [← Finset.mul_sum,
            sum_Ico_succ_sub (fun m ↦ Real.log (Real.log ((m : ℝ) + K₀))) hij.le]
      _ = η * Real.log (Real.log ((i : ℝ) + K₀) / Real.log ((j : ℝ) + K₀)) := by
          rw [Real.log_div (by linarith [four_lt_log_add hK i])
            (by linarith [four_lt_log_add hK j])]
  have hlog_i := four_lt_log_add hK i; have hlog_j := four_lt_log_add hK j
  have hexp_ratio : Real.exp (Real.pi / η) ≤ Real.log ((i : ℝ) + K₀) / Real.log ((j : ℝ) + K₀) :=
    (Real.le_log_iff_exp_le (by positivity)).1 ((div_le_iff₀' hη₀).2 (hφ.trans hφ_ub))
  have hdi_le : dSeq K₀ i ≤ Real.exp (-Real.pi / 2) * dSeq K₀ j := by
    have hsq_eq : (dSeq K₀ i / dSeq K₀ j) ^ 2 =
        Real.log ((j : ℝ) + K₀) / Real.log ((i : ℝ) + K₀) := by
      rw [div_pow, dSeq_def, dSeq_def, div_pow, div_pow, one_pow,
        Real.sq_sqrt (by linarith), Real.sq_sqrt (by linarith)]; field_simp
    have hexp_pi : Real.exp Real.pi ≤ Real.exp (Real.pi / η) := Real.exp_le_exp.mpr
      ((le_div_iff₀ hη₀).2 (mul_le_of_le_one_right Real.pi_pos.le (by linarith)))
    have hinv : Real.log ((j : ℝ) + K₀) / Real.log ((i : ℝ) + K₀) ≤ Real.exp (-Real.pi) := by
      rw [Real.exp_neg, ← one_div, le_div_iff₀ (Real.exp_pos _)]
      have hli : Real.log ((i : ℝ) + K₀) ≠ 0 := by linarith
      have hlj : Real.log ((j : ℝ) + K₀) ≠ 0 := by linarith
      exact (mul_le_mul_of_nonneg_left (hexp_pi.trans hexp_ratio) (by positivity)).trans_eq
        (by field_simp)
    have hratio : (dSeq K₀ i / dSeq K₀ j) ^ 2 ≤ Real.exp (-Real.pi / 2) ^ 2 :=
      (hsq_eq.trans_le hinv).trans_eq (by rw [← Real.exp_nat_mul]; congr 1; norm_num; ring)
    exact (div_le_iff₀ (dSeq_pos hK j)).1 ((sq_le_sq₀
      (div_nonneg (dSeq_pos hK i).le (dSeq_pos hK j).le) (Real.exp_pos _).le).1 hratio)
  rw [max_eq_right ((dSeq_strictAnti hK) hij).le]
  calc (1 - Real.exp (-Real.pi / 2)) * dSeq K₀ j ≤ dSeq K₀ j - dSeq K₀ i := by linarith
    _ = ‖spiralPt η K₀ i‖ - ‖spiralPt η K₀ j‖ := by
        rw [norm_spiralPt hK i, norm_spiralPt hK j, rSeq_def, rSeq_def]; ring
    _ ≤ ‖spiralPt η K₀ i - spiralPt η K₀ j‖ := (le_abs_self _).trans (abs_norm_sub_norm_le _ _)

/-! ### Step 2 & Steps 4–7 spiral consequences: infinite length, cluster set, and Whitney bounds -/

/-- The angular increments `β_k` tend to `0`. -/
theorem tendsto_betaSeq_zero {η : ℝ} {K₀ : ℕ} (hK : HasValidK0 η K₀) :
    Tendsto (betaSeq η K₀) atTop (𝓝 0) := by
  have h5 := five_lt_K0 hK
  have hbound : ∀ k : ℕ, ‖betaSeq η K₀ k‖ ≤ |η| / (8 * ((k : ℝ) + 1)) := fun k ↦ by
    have hlog := four_lt_log_add hK k
    have hd2 : dSeq K₀ k ^ 2 ≤ 1 / 4 := by
      rw [dSeq_def, div_pow, one_pow, Real.sq_sqrt (by linarith)]
      exact one_div_le_one_div_of_le (by norm_num) hlog.le
    have hα : alphaSeq K₀ k ≤ 1 / (2 * ((k : ℝ) + 1)) := by
      rw [alphaSeq_def, deltaSeq_def, one_div]; gcongr; linarith
    rw [Real.norm_eq_abs, betaSeq_def, abs_mul, abs_mul, abs_of_pos (alphaSeq_pos hK k),
      abs_of_nonneg (sq_nonneg (dSeq K₀ k))]
    calc |η| * alphaSeq K₀ k * dSeq K₀ k ^ 2
        ≤ |η| * (1 / (2 * ((k : ℝ) + 1))) * (1 / 4) := by gcongr
      _ = |η| / (8 * ((k : ℝ) + 1)) := by field_simp; ring
  exact squeeze_zero_norm hbound (tendsto_const_nhds.div_atTop
    (Tendsto.const_mul_atTop (by norm_num)
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)))

/-- The cumulative angles `φ_k` diverge to `+∞`. -/
theorem tendsto_phiSeq_atTop {η : ℝ} {K₀ : ℕ} (hη₀ : 0 < η) (hK : HasValidK0 η K₀) :
    Tendsto (phiSeq η K₀) atTop atTop := by
  have hlb (N : ℕ) : (η / 4) * (Real.log (Real.log ((N : ℝ) + K₀)) - Real.log (Real.log K₀)) ≤
      phiSeq η K₀ N := by
    have hterm (k : ℕ) : (η / 4) * (Real.log (Real.log (((k + 1 : ℕ) : ℝ) + K₀)) -
        Real.log (Real.log ((k : ℝ) + K₀))) ≤ betaSeq η K₀ k := by
      have hb := (log_log_succ_sub_bounds
        (hK.1.trans_le (le_add_of_nonneg_left (Nat.cast_nonneg k)))).2
      have := four_lt_log_add hK k; push_cast
      rw [show (k : ℝ) + 1 + K₀ = (k : ℝ) + K₀ + 1 by ring, betaSeq_def, alphaSeq_def,
        deltaSeq_def, dSeq_def, div_pow, one_pow, Real.sq_sqrt (by linarith)]
      refine (mul_le_mul_of_nonneg_left hb (by linarith)).trans_eq ?_; field_simp; ring
    have hsum := Finset.sum_le_sum (s := Finset.range N) fun k _ ↦ hterm k
    rw [← Finset.mul_sum, Finset.sum_range_sub (fun m ↦ Real.log (Real.log ((m : ℝ) + K₀)))]
      at hsum
    simpa [phiSeq_def] using hsum
  have h2 := Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp
    (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (K₀ : ℝ)))))
  exact tendsto_atTop_mono hlb (Tendsto.const_mul_atTop (by linarith) (by
    simp_rw [sub_eq_add_neg]
    exact h2.atTop_add (tendsto_const_nhds (x := -Real.log (Real.log K₀)))))

/-- The angular increments `β_k` are not summable. -/
theorem not_summable_betaSeq {η : ℝ} {K₀ : ℕ} (hη₀ : 0 < η) (hK : HasValidK0 η K₀) :
    ¬ Summable (betaSeq η K₀) := by
  rw [not_summable_iff_tendsto_nat_atTop_of_nonneg (fun k ↦ (betaSeq_pos hη₀ hK k).le)]
  simpa only [← phiSeq_def] using tendsto_phiSeq_atTop hη₀ hK

/-- Consecutive chord lengths along the spiral are not summable. -/
theorem not_summable_norm_spiralPt_succ_sub {η : ℝ} {K₀ : ℕ} (hη₀ : 0 < η)
    (hK : HasValidK0 η K₀) :
    ¬ Summable (fun k ↦ ‖spiralPt η K₀ (k + 1) - spiralPt η K₀ k‖) := by
  intro hsumm
  have hdiv := Summable.of_nonneg_of_le
    (fun k ↦ div_nonneg (betaSeq_pos hη₀ hK k).le Real.pi_pos.le)
    (chord_lower_bound hη₀ hK) hsumm
  exact not_summable_betaSeq hη₀ hK
    (by simpa [div_mul_cancel₀ _ Real.pi_ne_zero] using hdiv.mul_right Real.pi)

/-- The spiral trajectory has infinite total length. -/
theorem tendsto_sum_norm_spiralPt_succ_sub_atTop {η : ℝ} {K₀ : ℕ} (hη₀ : 0 < η)
    (hK : HasValidK0 η K₀) :
    Tendsto (fun N ↦ ∑ k ∈ Finset.range N, ‖spiralPt η K₀ (k + 1) - spiralPt η K₀ k‖)
      atTop atTop := by
  rw [← not_summable_iff_tendsto_nat_atTop_of_nonneg (fun _ ↦ norm_nonneg _)]
  exact not_summable_norm_spiralPt_succ_sub hη₀ hK

private theorem tendsto_dSeq_zero (K₀ : ℕ) : Tendsto (dSeq K₀) atTop (𝓝 0) :=
  (Real.tendsto_sqrt_atTop.comp (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.atTop_add
    (tendsto_const_nhds (x := (K₀ : ℝ)))))).inv_tendsto_atTop.congr fun _ ↦ (one_div _).symm

private theorem tendsto_rSeq_one (K₀ : ℕ) : Tendsto (rSeq K₀) atTop (𝓝 1) := by
  simpa only [sub_zero] using ((tendsto_const_nhds (x := (1 : ℝ))).sub
    (tendsto_dSeq_zero K₀)).congr fun _ ↦ (rSeq_def _ _).symm

private theorem exists_angle_unitVec_eq {q : EuclideanSpace ℝ (Fin 2)} (hq : q ∈ unitCircle2) :
    ∃ θ : ℝ, unitVec θ = q := by
  have hsq : q 0 ^ 2 + q 1 ^ 2 = 1 := by
    have hq1 : ‖q‖ ^ 2 = 1 := by rw [mem_unitCircle2.mp hq, one_pow]
    rwa [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two] at hq1
  have hcos := Real.cos_arccos (by nlinarith : -1 ≤ q 0) (by nlinarith : q 0 ≤ 1)
  have hsin_sq : Real.sin (Real.arccos (q 0)) ^ 2 = (q 1) ^ 2 := by
    have := Real.sin_sq_add_cos_sq (Real.arccos (q 0)); rw [hcos] at this; linarith
  have hsin_nn := Real.sin_nonneg_of_nonneg_of_le_pi (Real.arccos_nonneg (q 0))
    (Real.arccos_le_pi (q 0))
  rcases le_or_gt 0 (q 1) with hq1 | hq1
  · refine ⟨Real.arccos (q 0), ?_⟩
    have hsin := (sq_eq_sq₀ hsin_nn hq1).1 hsin_sq; ext i; fin_cases i <;> simp [hcos, hsin]
  · refine ⟨-Real.arccos (q 0), ?_⟩
    have hsin := (sq_eq_sq₀ hsin_nn (by linarith : 0 ≤ -q 1)).1 (by linarith)
    ext i; fin_cases i <;> simp [hcos, hsin]

/-- The set of cluster points of the spiral `{p^k}` is exactly the unit circle `S¹`. -/
theorem clusterPts_spiralPt_eq_unitCircle {η : ℝ} {K₀ : ℕ} (hη₀ : 0 < η)
    (hK : HasValidK0 η K₀) : {q | MapClusterPt q atTop (spiralPt η K₀)} = unitCircle2 := by
  ext q; simp only [mem_ofPred_eq, mem_unitCircle2]; constructor
  · intro hq; rw [Metric.nhds_basis_ball.mapClusterPt_iff_frequently] at hq
    by_contra hne
    obtain ⟨k, hk1, hk2⟩ := (((hq (|‖q‖ - 1| / 2) (half_pos (abs_pos.mpr
      (sub_ne_zero.mpr hne)))).and_eventually ((tendsto_rSeq_one K₀).eventually
        (Metric.ball_mem_nhds 1 (half_pos (abs_pos.mpr (sub_ne_zero.mpr hne))))))).exists
    have h3 : |rSeq K₀ k - ‖q‖| < |‖q‖ - 1| / 2 := by
      simpa [dist_eq_norm, norm_spiralPt hK k] using
        (abs_norm_sub_norm_le (spiralPt η K₀ k) q).trans_lt (Metric.mem_ball.mp hk1)
    rw [Real.dist_eq] at hk2
    have h4 := abs_lt.mp h3; have h5 := abs_lt.mp hk2
    rcases le_total 1 ‖q‖ with hq1 | hq1
    · rw [abs_of_nonneg (sub_nonneg.mpr hq1)] at h4 h5; linarith
    · rw [abs_of_nonpos (sub_nonpos.mpr hq1)] at h4 h5; linarith
  · intro hq; obtain ⟨θ, rfl⟩ := exists_angle_unitVec_eq hq
    rw [Metric.nhds_basis_ball.mapClusterPt_iff_frequently]; intro ε hε
    rw [Filter.frequently_atTop]; intro N
    have he1 : ∀ᶠ k in atTop, |rSeq K₀ k - 1| < ε / 2 := by
      simpa [Real.dist_eq] using
        (tendsto_rSeq_one K₀).eventually (Metric.ball_mem_nhds 1 (half_pos hε))
    have he2 : ∀ᶠ k in atTop, betaSeq η K₀ k < ε / 2 := by
      filter_upwards [(tendsto_betaSeq_zero hK).eventually
        (Metric.ball_mem_nhds 0 (half_pos hε))] with k hk
      rwa [Real.dist_eq, sub_zero, abs_of_pos (betaSeq_pos hη₀ hK k)] at hk
    obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp (he1.and he2); let N₂ := max N N₁
    obtain ⟨m, hm⟩ := exists_nat_gt ((phiSeq η K₀ N₂ - θ) / (2 * Real.pi))
    have hlt : phiSeq η K₀ N₂ < θ + (m : ℝ) * (2 * Real.pi) := by
      linarith [(div_lt_iff₀ Real.two_pi_pos).1 hm]
    have hex : ∃ k : ℕ, θ + (m : ℝ) * (2 * Real.pi) ≤ phiSeq η K₀ k :=
      ((tendsto_phiSeq_atTop hη₀ hK).eventually_ge_atTop (θ + (m : ℝ) * (2 * Real.pi))).exists
    classical
    let k := Nat.find hex; have hk_spec := Nat.find_spec hex
    have hk_gt : N₂ < k := by
      by_contra hle; linarith [phiSeq_mono hη₀.le hK (Nat.le_of_not_lt hle)]
    have hk_pred : phiSeq η K₀ (k - 1) < θ + (m : ℝ) * (2 * Real.pi) := lt_of_not_ge
      (Nat.find_min hex (Nat.sub_lt (lt_of_le_of_lt (Nat.zero_le N₂) hk_gt) Nat.one_pos))
    have hφ_succ : phiSeq η K₀ k = phiSeq η K₀ (k - 1) + betaSeq η K₀ (k - 1) := by
      conv_lhs => rw [show k = (k - 1) + 1 by omega]; exact phiSeq_succ η K₀ (k - 1)
    have hφ_close : |phiSeq η K₀ k - (θ + (m : ℝ) * (2 * Real.pi))| < ε / 2 := by
      rw [abs_of_nonneg (sub_nonneg.mpr hk_spec)]; linarith [(hN₁ (k - 1) (by omega)).2]
    have hperiod : unitVec (θ + (m : ℝ) * (2 * Real.pi)) = unitVec θ := by
      ext i; fin_cases i <;> simp [Real.cos_add_nat_mul_two_pi, Real.sin_add_nat_mul_two_pi]
    refine ⟨k, by omega, ?_⟩; rw [Metric.mem_ball, dist_eq_norm, spiralPt_def, ← hperiod]
    have hsplit : rSeq K₀ k • unitVec (phiSeq η K₀ k) - unitVec (θ + (m : ℝ) * (2 * Real.pi)) =
        (rSeq K₀ k - 1) • unitVec (phiSeq η K₀ k) +
          (unitVec (phiSeq η K₀ k) - unitVec (θ + (m : ℝ) * (2 * Real.pi))) := by module
    calc _ ≤ |rSeq K₀ k - 1| + |phiSeq η K₀ k - (θ + (m : ℝ) * (2 * Real.pi))| := by
          rw [hsplit]; grw [norm_add_le, norm_smul, norm_unitVec, mul_one,
            Real.norm_eq_abs, norm_unitVec_sub_le]
      _ < ε / 2 + ε / 2 := add_lt_add (hN₁ k (by omega)).1 hφ_close
      _ = ε := add_halves ε

/-- The Whitney jet domain `E = S¹ ∪ {p^k : k ≥ 0}`. -/
noncomputable def spiralJetSet (η : ℝ) (K₀ : ℕ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  unitCircle2 ∪ Set.range (spiralPt η K₀)

theorem mem_spiralJetSet {η : ℝ} {K₀ : ℕ} {p : EuclideanSpace ℝ (Fin 2)} :
    p ∈ spiralJetSet η K₀ ↔ p ∈ unitCircle2 ∨ p ∈ Set.range (spiralPt η K₀) := Iff.rfl

/-- Prescribed jet value `a` on `E = S¹ ∪ {p^k}` (`0` on `S¹`, `a_k` at `p^k`). -/
noncomputable def spiralJetVal (η : ℝ) (K₀ : ℕ) (p : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  @dite _ (p ∈ Set.range (spiralPt η K₀)) (Classical.propDecidable _)
    (fun hp ↦ jetVal η K₀ (Classical.choose hp)) (fun _ ↦ 0)

/-- Prescribed jet gradient `v` on `E = S¹ ∪ {p^k}` (`0` on `S¹`, `v_k` at `p^k`). -/
noncomputable def spiralJetGrad (η : ℝ) (K₀ : ℕ) (p : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  @dite _ (p ∈ Set.range (spiralPt η K₀)) (Classical.propDecidable _)
    (fun hp ↦ jetGrad η K₀ (Classical.choose hp)) (fun _ ↦ 0)

@[simp] theorem spiralJetVal_unitCircle2 {η : ℝ} {K₀ : ℕ} (hK : HasValidK0 η K₀)
    {q : EuclideanSpace ℝ (Fin 2)} (hq : q ∈ unitCircle2) : spiralJetVal η K₀ q = 0 := by
  rw [spiralJetVal]; split_ifs with h <;>
    [exact absurd hq ((Classical.choose_spec h) ▸ spiralPt_notMem_unitCircle2 hK _); rfl]

@[simp] theorem spiralJetGrad_unitCircle2 {η : ℝ} {K₀ : ℕ} (hK : HasValidK0 η K₀)
    {q : EuclideanSpace ℝ (Fin 2)} (hq : q ∈ unitCircle2) : spiralJetGrad η K₀ q = 0 := by
  rw [spiralJetGrad]; split_ifs with h <;>
    [exact absurd hq ((Classical.choose_spec h) ▸ spiralPt_notMem_unitCircle2 hK _); rfl]

@[simp] theorem spiralJetVal_spiralPt {η : ℝ} {K₀ : ℕ} (hK : HasValidK0 η K₀) (k : ℕ) :
    spiralJetVal η K₀ (spiralPt η K₀ k) = jetVal η K₀ k := by
  rw [spiralJetVal]; split_ifs with h <;>
    [rw [spiralPt_injective hK (Classical.choose_spec h)]; exact absurd ⟨k, rfl⟩ h]

@[simp] theorem spiralJetGrad_spiralPt {η : ℝ} {K₀ : ℕ} (hK : HasValidK0 η K₀) (k : ℕ) :
    spiralJetGrad η K₀ (spiralPt η K₀ k) = jetGrad η K₀ k := by
  rw [spiralJetGrad]; split_ifs with h <;>
    [rw [spiralPt_injective hK (Classical.choose_spec h)]; exact absurd ⟨k, rfl⟩ h]

/-- Universal constant `C > 0` (independent of `η`, `K₀`, and `k`) in the Whitney compatibility
inequalities for `(spiralJetVal, spiralJetGrad)`. -/
noncomputable def whitneySpiralConst : ℝ :=
  let c := 1 - Real.exp (-Real.pi / 2)
  let c5 := 27 / 2 * Real.pi * (1 + Real.pi / Real.sqrt 2)
  let c6 := 27 / 2 * Real.pi * (1 + Real.pi / Real.sqrt 2) ^ 3
  max (25 / 2) (max c5 (2 * (5 / 2) / c) + max c6 (2 * (25 / 4) / c ^ 2 + (5 / 2) / c))

theorem whitneySpiralConst_pos : 0 < whitneySpiralConst := by
  rw [whitneySpiralConst]; exact lt_max_of_lt_left (by norm_num)

private theorem one_sub_exp_neg_pi_div_two_pos : 0 < 1 - Real.exp (-Real.pi / 2) := by
  linarith [Real.exp_lt_one_iff.mpr (by linarith [Real.pi_pos] : -Real.pi / 2 < 0)]

private theorem whitney_spiral_spiral_ordered {η : ℝ} {K₀ i j : ℕ} (hη₀ : 0 < η)
    (hη₁ : η ≤ 1 / 2) (hK : HasValidK0 η K₀) (hij : j < i) :
    ‖jetGrad η K₀ i - jetGrad η K₀ j‖ ≤
        max (27 / 2 * Real.pi * (1 + Real.pi / Real.sqrt 2))
          (2 * (5 / 2 : ℝ) / (1 - Real.exp (-Real.pi / 2))) *
          η * ‖spiralPt η K₀ i - spiralPt η K₀ j‖ ∧
      |jetVal η K₀ i - jetVal η K₀ j -
          ⟪jetGrad η K₀ j, spiralPt η K₀ i - spiralPt η K₀ j⟫| ≤
        max (27 / 2 * Real.pi * (1 + Real.pi / Real.sqrt 2) ^ 3)
          (2 * (25 / 4 : ℝ) / (1 - Real.exp (-Real.pi / 2)) ^ 2 +
            (5 / 2 : ℝ) / (1 - Real.exp (-Real.pi / 2))) *
          η * ‖spiralPt η K₀ i - spiralPt η K₀ j‖ ^ 2 := by
  let c := 1 - Real.exp (-Real.pi / 2); have hc_pos : 0 < c := one_sub_exp_neg_pi_div_two_pos
  rcases le_total (phiSeq η K₀ i - phiSeq η K₀ j) Real.pi with hφ | hφ
  · have hφ0 := sub_nonneg.mpr (phiSeq_mono hη₀.le hK hij.le)
    refine ⟨(local_half_turn hη₀ hη₁ hK hij hφ0 hφ).2.trans ?_,
      (local_quadratic hη₀ hη₁ hK hij hφ0 hφ).trans ?_⟩ <;>
      [gcongr; gcongr] <;> exact le_max_left _ _
  · have hsep := different_turn_separation hη₀ hη₁ hK hij hφ
    rw [max_eq_right ((dSeq_strictAnti hK) hij).le] at hsep
    have hD_le : dSeq K₀ j ≤ ‖spiralPt η K₀ i - spiralPt η K₀ j‖ / c := (le_div_iff₀' hc_pos).2 hsep
    have hD_le1 := dSeq_le_one hK j; have hdi_le := (dSeq_strictAnti hK hij).le
    have hvi := norm_jetGrad_le hη₀ hη₁ hK i; have hvj := norm_jetGrad_le hη₀ hη₁ hK j
    have hai := (summable_and_jetVal_bounds hη₀ hη₁ hK i).2
    have haj := (summable_and_jetVal_bounds hη₀ hη₁ hK j).2
    have hη_le1 : η ≤ 1 := hη₁.trans (by norm_num); have hD_pos := (dSeq_pos hK j).le
    have hD_sq : dSeq K₀ j ^ 2 ≤ dSeq K₀ j := by nlinarith
    have hdsq_ij : dSeq K₀ i ^ 2 ≤ dSeq K₀ j ^ 2 := pow_le_pow_left₀ (dSeq_pos hK i).le hdi_le 2
    have hgrad : ‖jetGrad η K₀ i - jetGrad η K₀ j‖ ≤
        (2 * (5 / 2 : ℝ) / c) * η * ‖spiralPt η K₀ i - spiralPt η K₀ j‖ := by
      have : dSeq K₀ i ^ 2 + dSeq K₀ j ^ 2 ≤ 2 * (‖spiralPt η K₀ i - spiralPt η K₀ j‖ / c) := by
        linarith [hD_sq.trans hD_le]
      exact ((norm_sub_le _ _).trans (add_le_add hvi hvj)).trans
        ((by nlinarith : (5 / 2 : ℝ) * η * dSeq K₀ i ^ 2 + (5 / 2 : ℝ) * η * dSeq K₀ j ^ 2 ≤
          2 * (5 / 2 : ℝ) * η * (‖spiralPt η K₀ i - spiralPt η K₀ j‖ / c)).trans_eq (by ring))
    have hval : |jetVal η K₀ i - jetVal η K₀ j -
          ⟪jetGrad η K₀ j, spiralPt η K₀ i - spiralPt η K₀ j⟫| ≤
        (2 * (25 / 4 : ℝ) / c ^ 2 + (5 / 2 : ℝ) / c) * η *
          ‖spiralPt η K₀ i - spiralPt η K₀ j‖ ^ 2 := by
      have hcs := abs_real_inner_le_norm (jetGrad η K₀ j) (spiralPt η K₀ i - spiralPt η K₀ j)
      have := pow_le_pow_left₀ hD_pos hD_le 2; have hD_sq_le' := hD_sq.trans hD_le
      have hηsq : η ^ 2 ≤ η := by nlinarith
      calc _ ≤ |jetVal η K₀ i - jetVal η K₀ j| +
              |⟪jetGrad η K₀ j, spiralPt η K₀ i - spiralPt η K₀ j⟫| := abs_sub _ _
        _ ≤ jetVal η K₀ i + jetVal η K₀ j +
              ‖jetGrad η K₀ j‖ * ‖spiralPt η K₀ i - spiralPt η K₀ j‖ := by
            have := add_le_add (abs_sub (jetVal η K₀ i) (jetVal η K₀ j)) hcs
            rwa [abs_of_nonneg hai.1, abs_of_nonneg haj.1] at this
        _ ≤ 2 * (25 / 4 : ℝ) * η * dSeq K₀ j ^ 2 +
              (5 / 2 : ℝ) * η * dSeq K₀ j ^ 2 * ‖spiralPt η K₀ i - spiralPt η K₀ j‖ := by
            have := hai.2; have := haj.2
            nlinarith [mul_le_mul_of_nonneg_right hvj
              (norm_nonneg (spiralPt η K₀ i - spiralPt η K₀ j))]
        _ ≤ 2 * (25 / 4 : ℝ) * η * (‖spiralPt η K₀ i - spiralPt η K₀ j‖ / c) ^ 2 +
              (5 / 2 : ℝ) * η * (‖spiralPt η K₀ i - spiralPt η K₀ j‖ / c) *
                ‖spiralPt η K₀ i - spiralPt η K₀ j‖ := by gcongr
        _ = (2 * (25 / 4 : ℝ) / c ^ 2 + (5 / 2 : ℝ) / c) * η *
              ‖spiralPt η K₀ i - spiralPt η K₀ j‖ ^ 2 := by field_simp
    exact ⟨hgrad.trans (by gcongr; exact le_max_right _ _),
      hval.trans (by gcongr; exact le_max_right _ _)⟩

private theorem whitney_spiral_spiral_pair {η : ℝ} {K₀ i j : ℕ} (hη₀ : 0 < η)
    (hη₁ : η ≤ 1 / 2) (hK : HasValidK0 η K₀) :
    ‖jetGrad η K₀ i - jetGrad η K₀ j‖ ≤
        whitneySpiralConst * η * ‖spiralPt η K₀ i - spiralPt η K₀ j‖ ∧
      |jetVal η K₀ i - jetVal η K₀ j -
          ⟪jetGrad η K₀ j, spiralPt η K₀ i - spiralPt η K₀ j⟫| ≤
        whitneySpiralConst * η * ‖spiralPt η K₀ i - spiralPt η K₀ j‖ ^ 2 := by
  let c := 1 - Real.exp (-Real.pi / 2)
  let M₁ := max (27 / 2 * Real.pi * (1 + Real.pi / Real.sqrt 2)) (2 * (5 / 2 : ℝ) / c)
  let M₂ := max (27 / 2 * Real.pi * (1 + Real.pi / Real.sqrt 2) ^ 3)
    (2 * (25 / 4 : ℝ) / c ^ 2 + (5 / 2 : ℝ) / c)
  have hc_pos := one_sub_exp_neg_pi_div_two_pos
  have hM₁_nn : 0 ≤ M₁ := le_max_of_le_right (by positivity)
  have hM₂_nn : 0 ≤ M₂ := le_max_of_le_right (by positivity)
  have hM_sum : M₁ + M₂ ≤ whitneySpiralConst := by rw [whitneySpiralConst]; exact le_max_right _ _
  have hM₁_le : M₁ ≤ whitneySpiralConst := (le_add_of_nonneg_right hM₂_nn).trans hM_sum
  have hM₂_le : M₂ ≤ whitneySpiralConst := (le_add_of_nonneg_left hM₁_nn).trans hM_sum
  rcases lt_trichotomy j i with hji | rfl | hij
  · obtain ⟨hg, hv⟩ := whitney_spiral_spiral_ordered hη₀ hη₁ hK hji
    exact ⟨hg.trans (by gcongr), hv.trans (by gcongr)⟩
  · simp
  · obtain ⟨hg, hv⟩ := whitney_spiral_spiral_ordered hη₀ hη₁ hK hij
    have hg' : ‖jetGrad η K₀ i - jetGrad η K₀ j‖ ≤
        M₁ * η * ‖spiralPt η K₀ i - spiralPt η K₀ j‖ := by simpa [norm_sub_rev] using hg
    have hrev : jetVal η K₀ i - jetVal η K₀ j -
        ⟪jetGrad η K₀ j, spiralPt η K₀ i - spiralPt η K₀ j⟫ =
        -(jetVal η K₀ j - jetVal η K₀ i -
            ⟪jetGrad η K₀ i, spiralPt η K₀ j - spiralPt η K₀ i⟫) +
          ⟪jetGrad η K₀ j - jetGrad η K₀ i, spiralPt η K₀ j - spiralPt η K₀ i⟫ := by
      rw [inner_sub_right, inner_sub_left, inner_sub_right, inner_sub_right]; ring
    have hval' : |jetVal η K₀ i - jetVal η K₀ j -
          ⟪jetGrad η K₀ j, spiralPt η K₀ i - spiralPt η K₀ j⟫| ≤
        (M₁ + M₂) * η * ‖spiralPt η K₀ i - spiralPt η K₀ j‖ ^ 2 := by
      rw [hrev]
      have hcs := abs_real_inner_le_norm (jetGrad η K₀ j - jetGrad η K₀ i)
        (spiralPt η K₀ j - spiralPt η K₀ i)
      calc _ ≤ |-(jetVal η K₀ j - jetVal η K₀ i -
                ⟪jetGrad η K₀ i, spiralPt η K₀ j - spiralPt η K₀ i⟫)| +
              |⟪jetGrad η K₀ j - jetGrad η K₀ i, spiralPt η K₀ j - spiralPt η K₀ i⟫| :=
            abs_add_le _ _
        _ ≤ M₂ * η * ‖spiralPt η K₀ j - spiralPt η K₀ i‖ ^ 2 +
              (M₁ * η * ‖spiralPt η K₀ j - spiralPt η K₀ i‖) *
                ‖spiralPt η K₀ j - spiralPt η K₀ i‖ := by
            rw [abs_neg]
            exact add_le_add hv (hcs.trans (mul_le_mul_of_nonneg_right hg (norm_nonneg _)))
        _ = (M₁ + M₂) * η * ‖spiralPt η K₀ i - spiralPt η K₀ j‖ ^ 2 := by rw [norm_sub_rev]; ring
    exact ⟨hg'.trans (by gcongr), hval'.trans (by gcongr)⟩

private theorem whitney_spiral_circle {η : ℝ} {K₀ : ℕ} (hη₀ : 0 < η) (hη₁ : η ≤ 1 / 2)
    (hK : HasValidK0 η K₀) (k : ℕ) {q : EuclideanSpace ℝ (Fin 2)} (hq : q ∈ unitCircle2) :
    ‖jetGrad η K₀ k‖ ≤ whitneySpiralConst * η * ‖spiralPt η K₀ k - q‖ ∧
      jetVal η K₀ k ≤ whitneySpiralConst * η * ‖spiralPt η K₀ k - q‖ ^ 2 ∧
      |-jetVal η K₀ k - ⟪jetGrad η K₀ k, q - spiralPt η K₀ k⟫| ≤
        whitneySpiralConst * η * ‖q - spiralPt η K₀ k‖ ^ 2 := by
  have hR : dSeq K₀ k ≤ ‖spiralPt η K₀ k - q‖ := by
    rw [norm_sub_rev]; exact (show dSeq K₀ k = ‖q‖ - ‖spiralPt η K₀ k‖ by
      rw [mem_unitCircle2.mp hq, norm_spiralPt hK k, rSeq_def]; ring) ▸
      (le_abs_self _).trans (abs_norm_sub_norm_le _ _)
  have hR_rev : dSeq K₀ k ≤ ‖q - spiralPt η K₀ k‖ := by rwa [norm_sub_rev]
  have hd_pos := (dSeq_pos hK k).le; have hd1 := dSeq_le_one hK k
  have hv := norm_jetGrad_le hη₀ hη₁ hK k; have ha := (summable_and_jetVal_bounds hη₀ hη₁ hK k).2
  have hηsq : η ^ 2 ≤ η := by nlinarith
  have hC : (25 / 2 : ℝ) ≤ whitneySpiralConst := by rw [whitneySpiralConst]; exact le_max_left _ _
  have hdsq_d : dSeq K₀ k ^ 2 ≤ dSeq K₀ k := by nlinarith
  have hdsq_le1 : dSeq K₀ k ^ 2 ≤ ‖q - spiralPt η K₀ k‖ := hdsq_d.trans hR_rev
  refine ⟨by have := hdsq_d.trans hR; exact (hv.trans (by gcongr)).trans (by gcongr; linarith),
    by have := pow_le_pow_left₀ hd_pos hR 2; exact (ha.2.trans (by gcongr)).trans (by
      gcongr; linarith), ?_⟩
  have hcs := abs_real_inner_le_norm (jetGrad η K₀ k) (q - spiralPt η K₀ k)
  have := pow_le_pow_left₀ hd_pos hR_rev 2
  have h1 : jetVal η K₀ k ≤ (25 / 4 : ℝ) * η * ‖q - spiralPt η K₀ k‖ ^ 2 := ha.2.trans (by gcongr)
  have h2 : ‖jetGrad η K₀ k‖ * ‖q - spiralPt η K₀ k‖ ≤
      (5 / 2 : ℝ) * η * ‖q - spiralPt η K₀ k‖ ^ 2 :=
    (mul_le_mul_of_nonneg_right hv (norm_nonneg _)).trans (by
      rw [show (5 / 2 : ℝ) * η * ‖q - spiralPt η K₀ k‖ ^ 2 =
        (5 / 2 : ℝ) * η * ‖q - spiralPt η K₀ k‖ * ‖q - spiralPt η K₀ k‖ by ring]; gcongr)
  calc _ ≤ |-jetVal η K₀ k| + |⟪jetGrad η K₀ k, q - spiralPt η K₀ k⟫| := abs_sub _ _
    _ ≤ jetVal η K₀ k + ‖jetGrad η K₀ k‖ * ‖q - spiralPt η K₀ k‖ := by
        rw [abs_neg, abs_of_nonneg ha.1]; exact add_le_add le_rfl hcs
    _ ≤ (35 / 4 : ℝ) * η * ‖q - spiralPt η K₀ k‖ ^ 2 := by linarith
    _ ≤ whitneySpiralConst * η * ‖q - spiralPt η K₀ k‖ ^ 2 := by gcongr; linarith

/-- Global Whitney compatibility inequalities for `(spiralJetVal, spiralJetGrad)` on
`E = S¹ ∪ {p^k}`. -/
theorem jet_whitney_bounds {η : ℝ} {K₀ : ℕ} (hη₀ : 0 < η) (hη₁ : η ≤ 1 / 2)
    (hK : HasValidK0 η K₀) {p q : EuclideanSpace ℝ (Fin 2)}
    (hp : p ∈ spiralJetSet η K₀) (hq : q ∈ spiralJetSet η K₀) :
    ‖spiralJetGrad η K₀ p - spiralJetGrad η K₀ q‖ ≤ whitneySpiralConst * η * ‖p - q‖ ∧
      |spiralJetVal η K₀ p - spiralJetVal η K₀ q - ⟪spiralJetGrad η K₀ q, p - q⟫| ≤
        whitneySpiralConst * η * ‖p - q‖ ^ 2 := by
  have := whitneySpiralConst_pos.le; rcases hp with hp | ⟨i, rfl⟩ <;> rcases hq with hq | ⟨j, rfl⟩
  · simp only [spiralJetGrad_unitCircle2 hK hp, spiralJetGrad_unitCircle2 hK hq, sub_self,
      norm_zero, spiralJetVal_unitCircle2 hK hp, spiralJetVal_unitCircle2 hK hq, inner_zero_left,
      abs_zero]; exact ⟨by positivity, by positivity⟩
  · obtain ⟨hg, _, ha2⟩ := whitney_spiral_circle hη₀ hη₁ hK j hp
    rw [spiralJetGrad_unitCircle2 hK hp, spiralJetGrad_spiralPt hK j,
      spiralJetVal_unitCircle2 hK hp, spiralJetVal_spiralPt hK j, zero_sub, zero_sub, norm_neg,
      norm_sub_rev p]; exact ⟨hg, by simpa [norm_sub_rev] using ha2⟩
  · obtain ⟨hg, ha1, _⟩ := whitney_spiral_circle hη₀ hη₁ hK i hq
    rw [spiralJetGrad_spiralPt hK i, spiralJetGrad_unitCircle2 hK hq, spiralJetVal_spiralPt hK i,
      spiralJetVal_unitCircle2 hK hq, sub_zero, sub_zero, inner_zero_left, sub_zero,
      abs_of_nonneg (summable_and_jetVal_bounds hη₀ hη₁ hK i).2.1]; exact ⟨hg, ha1⟩
  · simpa [spiralJetGrad_spiralPt hK, spiralJetVal_spiralPt hK] using
      whitney_spiral_spiral_pair hη₀ hη₁ hK

end Papers.arxiv_2608_20859
