module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Syed Asad Shah, A. Yavuz Oruc, "On the
   Reachability Problem in Quantum Petri Nets", arXiv:2608.21428,
   https://arxiv.org/abs/2608.21428. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.QueryComplexity.Quantum.Grover
public import Papers.arxiv_2608_21428.PhaseI
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Phase II (Grover Amplitude Amplification) and Theorem 1

Formalizes Phase II of Algorithm 1 (`main.tex:206-249`) and Theorem 1 (`main.tex:295-317`) of
Shah and Oruc, *On the Reachability Problem in Quantum Petri Nets* (`arXiv:2608.21428`).

## Main definitions

* `Papers.arxiv_2608_21428.phaseOracleOp` ($O_{\mu_d}$),
  `Papers.arxiv_2608_21428.reflectZeroOp` ($S_0$), `Papers.arxiv_2608_21428.groverStepOp`
  ($A S_0 A^\dagger O_{\mu_d}$), `Papers.arxiv_2608_21428.groverState`, and
  `Papers.arxiv_2608_21428.markingMeasureProb`: Phase II of Algorithm 1 (Steps 7–12).
* `Papers.arxiv_2608_21428.optimalGroverIterations`,
  `Papers.arxiv_2608_21428.algoOptimalIterations`, and
  `Papers.arxiv_2608_21428.algoSingleShotProb`: optimal iteration count and acceptance
  probability.

## Main results

* `Papers.arxiv_2608_21428.measureProb_groverIter`: general Brassard–Høyer–Mosca–Tapp
  amplitude amplification identity $\sin^2((2r + 1)\theta)$ for any unitary `A`.
* `Papers.arxiv_2608_21428.markingMeasureProb_groverState`: exact measurement probability
  $\sin^2((2r + 1)\,\mathrm{searchAngle}(K^p, M_{\mathrm{sol}}))$ for Algorithm 1.
* `Papers.arxiv_2608_21428.algorithm1_unreachable_prob_zero`,
  `Papers.arxiv_2608_21428.algorithm1_reachable_prob_ge`,
  `Papers.arxiv_2608_21428.algorithm1_boosted_correctness`, and
  `Papers.arxiv_2608_21428.algorithm1_decides_conservative_reachability`: Theorem 1
  (`main.tex:295-317`) and its conservative unbounded-reachability corollary.
-/

public section

namespace Papers.arxiv_2608_21428

open Finset Cslib.Quantum

universe u v

section AmplitudeAmplification

section OracleAndProjections

variable {ι : Type*} [Fintype ι]

/-- Phase oracle $O_P$ flipping the phase of every basis state satisfying predicate `P`
(Algorithm 1, Step 7, `main.tex:209-217`). -/
noncomputable def phaseOracleOp (P : ι → Prop) [DecidablePred P] :
    EuclideanSpace ℂ ι ≃ₗᵢ[ℂ] EuclideanSpace ℂ ι where
  toFun ψ := WithLp.toLp 2 fun x ↦ (if P x then (-1 : ℂ) else 1) * ψ.ofLp x
  map_add' _ _ := by ext x; simp [mul_add]
  map_smul' _ _ := by ext x; simp [PiLp.smul_apply, mul_left_comm]
  invFun ψ := WithLp.toLp 2 fun x ↦ (if P x then (-1 : ℂ) else 1) * ψ.ofLp x
  left_inv ψ := by
    ext x
    dsimp only
    split_ifs <;> ring
  right_inv ψ := by
    ext x
    dsimp only
    split_ifs <;> ring
  norm_map' ψ := by
    have hsq : ‖WithLp.toLp 2 (fun x ↦ (if P x then (-1 : ℂ) else 1) * ψ.ofLp x)‖ ^ 2 =
        ‖ψ‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      simp only [norm_mul]
      split_ifs <;> simp
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- Evaluating `phaseOracleOp P` at coordinate `x`. -/
@[simp]
theorem phaseOracleOp_apply (P : ι → Prop) [DecidablePred P] (ψ : EuclideanSpace ℂ ι) (x : ι) :
    (phaseOracleOp P ψ).ofLp x = (if P x then (-1 : ℂ) else 1) * ψ.ofLp x := by rfl

private noncomputable def goodProj (P : ι → Prop) [DecidablePred P] (ψ : EuclideanSpace ℂ ι) :
    EuclideanSpace ℂ ι :=
  WithLp.toLp 2 fun x ↦ if P x then ψ.ofLp x else 0

private noncomputable def badProj (P : ι → Prop) [DecidablePred P] (ψ : EuclideanSpace ℂ ι) :
    EuclideanSpace ℂ ι :=
  WithLp.toLp 2 fun x ↦ if P x then 0 else ψ.ofLp x

omit [Fintype ι] in
private theorem goodProj_add_badProj (P : ι → Prop) [DecidablePred P] (ψ : EuclideanSpace ℂ ι) :
    goodProj P ψ + badProj P ψ = ψ := by
  ext x
  simp only [PiLp.add_apply, goodProj, badProj]
  split_ifs <;> simp

private theorem phaseOracleOp_goodProj (P : ι → Prop) [DecidablePred P] (ψ : EuclideanSpace ℂ ι) :
    phaseOracleOp P (goodProj P ψ) = -goodProj P ψ := by
  ext x
  simp only [phaseOracleOp_apply, PiLp.neg_apply, goodProj]
  split_ifs <;> simp

private theorem phaseOracleOp_badProj (P : ι → Prop) [DecidablePred P] (ψ : EuclideanSpace ℂ ι) :
    phaseOracleOp P (badProj P ψ) = badProj P ψ := by
  ext x
  simp only [phaseOracleOp_apply, badProj]
  split_ifs <;> simp

private theorem inner_goodProj_badProj (P : ι → Prop) [DecidablePred P] (ψ : EuclideanSpace ℂ ι) :
    inner ℂ (goodProj P ψ) (badProj P ψ) = 0 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
  refine Finset.sum_eq_zero fun x _ ↦ ?_
  simp only [goodProj, badProj, Pi.star_apply]
  split_ifs <;> simp

private theorem norm_sq_goodProj (P : ι → Prop) [DecidablePred P] (ψ : EuclideanSpace ℂ ι) :
    ‖goodProj P ψ‖ ^ 2 = measureProb ψ (Finset.univ.filter P) := by
  rw [EuclideanSpace.norm_sq_eq, measureProb, Finset.sum_filter]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  simp only [goodProj]
  split_ifs <;> simp

private theorem norm_sq_badProj (P : ι → Prop) [DecidablePred P] (ψ : EuclideanSpace ℂ ι) :
    ‖badProj P ψ‖ ^ 2 = ‖ψ‖ ^ 2 - measureProb ψ (Finset.univ.filter P) := by
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, measureProb, Finset.sum_filter]
  have hadd :
      ∑ x : ι, ‖(badProj P ψ).ofLp x‖ ^ 2 + ∑ x : ι, (if P x then ‖ψ.ofLp x‖ ^ 2 else 0) =
        ∑ x : ι, ‖ψ.ofLp x‖ ^ 2 := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    simp only [badProj]
    split_ifs <;> simp
  linarith

end OracleAndProjections

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Reflection operator $S_0$ flipping the phase of basis state `|z₀⟩` and leaving all other
computational basis states unchanged (Algorithm 1, Step 10, Footnote 6, `main.tex:232-238`). -/
noncomputable def reflectZeroOp (z₀ : ι) : EuclideanSpace ℂ ι ≃ₗᵢ[ℂ] EuclideanSpace ℂ ι :=
  phaseOracleOp (fun x ↦ x = z₀)

/-- One Grover amplitude-amplification iteration $G = A S_0 A^\dagger O_P$
(Algorithm 1, Steps 8–11, `main.tex:224-242`). -/
noncomputable def groverStepOp (A : EuclideanSpace ℂ ι ≃ₗᵢ[ℂ] EuclideanSpace ℂ ι) (z₀ : ι)
    (P : ι → Prop) [DecidablePred P] : EuclideanSpace ℂ ι ≃ₗᵢ[ℂ] EuclideanSpace ℂ ι :=
  (phaseOracleOp P).trans (A.symm.trans ((reflectZeroOp z₀).trans A))

private theorem inner_ket_left (z : ι) (v : EuclideanSpace ℂ ι) :
    inner ℂ (ket z) v = v.ofLp z := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
  rw [Finset.sum_eq_single z]
  · simp [ket_apply]
  · intro x _ hx; simp [ket_apply, hx]
  · intro h; exact absurd (Finset.mem_univ z) h

private theorem reflectZeroOp_eq_sub_two_inner (z₀ : ι) (v : EuclideanSpace ℂ ι) :
    reflectZeroOp z₀ v = v - ((2 : ℂ) * inner ℂ (ket z₀) v) • ket z₀ := by
  ext x
  rw [reflectZeroOp, phaseOracleOp_apply, inner_ket_left]
  simp only [PiLp.sub_apply, PiLp.smul_apply, ket_apply, smul_eq_mul]
  by_cases h : x = z₀
  · subst h; simp; ring
  · simp [h]

private theorem groverStepOp_apply_vec (A : EuclideanSpace ℂ ι ≃ₗᵢ[ℂ] EuclideanSpace ℂ ι)
    (z₀ : ι) (P : ι → Prop) [DecidablePred P] (v : EuclideanSpace ℂ ι) :
    groverStepOp A z₀ P v =
      phaseOracleOp P v - ((2 : ℂ) * inner ℂ (A (ket z₀)) (phaseOracleOp P v)) • A (ket z₀) := by
  simp only [groverStepOp, LinearIsometryEquiv.trans_apply]
  rw [reflectZeroOp_eq_sub_two_inner, map_sub, map_smul, A.apply_symm_apply]
  congr 2
  have hin : inner ℂ (ket z₀) (A.symm (phaseOracleOp P v)) =
      inner ℂ (A (ket z₀)) (phaseOracleOp P v) := by
    simpa [A.apply_symm_apply] using (A.inner_map_map (ket z₀) (A.symm (phaseOracleOp P v))).symm
  rw [hin]

/-- Single Grover-rotation step in the 2D invariant plane spanned by orthonormal `eg`, `eb`. -/
private theorem groverStep_plane_step (A : EuclideanSpace ℂ ι ≃ₗᵢ[ℂ] EuclideanSpace ℂ ι) (z₀ : ι)
    (P : ι → Prop) [DecidablePred P] (eg eb : EuclideanSpace ℂ ι) (θ φ : ℝ)
    (hψ : A (ket z₀) = (Real.sin θ : ℂ) • eg + (Real.cos θ : ℂ) • eb)
    (hO_eg : phaseOracleOp P eg = -eg) (hO_eb : phaseOracleOp P eb = eb)
    (hgg : inner ℂ eg eg = (1 : ℂ)) (hbb : inner ℂ eb eb = (1 : ℂ))
    (hgb : inner ℂ eg eb = 0) (hbg : inner ℂ eb eg = 0) :
    groverStepOp A z₀ P ((Real.sin φ : ℂ) • eg + (Real.cos φ : ℂ) • eb) =
      (-1 : ℂ) •
        ((Real.sin (φ + 2 * θ) : ℂ) • eg + (Real.cos (φ + 2 * θ) : ℂ) • eb) := by
  rw [groverStepOp_apply_vec]
  have hOv :
      phaseOracleOp P ((Real.sin φ : ℂ) • eg + (Real.cos φ : ℂ) • eb) =
        (-(Real.sin φ : ℂ)) • eg + (Real.cos φ : ℂ) • eb := by
    rw [map_add, map_smul, map_smul, hO_eg, hO_eb, smul_neg, neg_smul]
  rw [hOv, hψ]
  have hinner :
      inner ℂ ((Real.sin θ : ℂ) • eg + (Real.cos θ : ℂ) • eb)
          ((-(Real.sin φ : ℂ)) • eg + (Real.cos φ : ℂ) • eb) =
        ((-(Real.sin θ * Real.sin φ) + Real.cos θ * Real.cos φ : ℝ) : ℂ) := by
    rw [inner_add_left, inner_add_right, inner_add_right,
      inner_smul_left, inner_smul_left, inner_smul_left, inner_smul_left,
      inner_smul_right, inner_smul_right, inner_smul_right, inner_smul_right,
      hgg, hbb, hgb, hbg]
    simp only [Complex.conj_ofReal, mul_zero, mul_one, add_zero, zero_add]
    push_cast
    ring
  rw [hinner]
  have hsc : Real.sin θ ^ 2 + Real.cos θ ^ 2 = 1 := Real.sin_sq_add_cos_sq θ
  have htrig_sin :
      Real.sin (φ + 2 * θ) =
        Real.sin φ + 2 * (-(Real.sin θ * Real.sin φ) + Real.cos θ * Real.cos φ) * Real.sin θ := by
    rw [Real.sin_add, Real.sin_two_mul, Real.cos_two_mul]
    linear_combination 2 * Real.sin φ * hsc
  have htrig_cos :
      Real.cos (φ + 2 * θ) =
        -Real.cos φ + 2 * (-(Real.sin θ * Real.sin φ) + Real.cos θ * Real.cos φ) *
          Real.cos θ := by
    rw [Real.cos_add, Real.sin_two_mul, Real.cos_two_mul]
    ring
  rw [htrig_sin, htrig_cos]
  ext x
  simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  push_cast
  ring

/-- **General Amplitude Amplification Exact Formula** (Brassard–Høyer–Mosca–Tapp): for any unitary
state-preparation operator `A`, basis state `z₀`, and decidable target predicate `P`, after `r`
Grover iterations $G = A S_0 A^\dagger O_P$ the probability of measuring a state satisfying `P` is
exactly $\sin^2((2r + 1)\theta)$ where $\theta = \arcsin\sqrt{\mathrm{measureProb}(A\ket{z_0}, S)}$.
-/
theorem measureProb_groverIter (A : EuclideanSpace ℂ ι ≃ₗᵢ[ℂ] EuclideanSpace ℂ ι) (z₀ : ι)
    (P : ι → Prop) [DecidablePred P] (r : ℕ) :
    measureProb ((groverStepOp A z₀ P)^[r] (A (ket z₀))) (Finset.univ.filter P) =
      Real.sin ((2 * (r : ℝ) + 1) *
        Real.arcsin (Real.sqrt (measureProb (A (ket z₀)) (Finset.univ.filter P)))) ^ 2 := by
  set ψ := A (ket z₀)
  set S := Finset.univ.filter P
  set a := measureProb ψ S
  set θ := Real.arcsin (Real.sqrt a)
  have hψ : ‖ψ‖ = 1 := by simp [ψ, norm_ket]
  have ha0 : 0 ≤ a := measureProb_nonneg ψ S
  have ha1 : a ≤ 1 := by
    have hle := measureProb_le_measureProb_univ ψ S
    rw [measureProb_univ, hψ, one_pow] at hle
    exact hle
  have hsin : Real.sin θ = Real.sqrt a :=
    Real.sin_arcsin (by linarith [Real.sqrt_nonneg a]) (Real.sqrt_le_one.mpr ha1)
  have hcos : Real.cos θ = Real.sqrt (1 - a) := by
    rw [Real.cos_arcsin, Real.sq_sqrt ha0]
  -- Case 1: `a = 0` (no marked amplitude in `ψ`).
  by_cases ha_zero : a = 0
  · have hg0 : goodProj P ψ = 0 := by
      have hsq : ‖goodProj P ψ‖ ^ 2 = 0 := by rw [norm_sq_goodProj]; exact ha_zero
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq)
    have hbψ : badProj P ψ = ψ := by
      have h := goodProj_add_badProj P ψ
      rwa [hg0, zero_add] at h
    have hOψ : phaseOracleOp P ψ = ψ := by
      rw [← hbψ, phaseOracleOp_badProj]
    have hiter : ∀ k : ℕ, (groverStepOp A z₀ P)^[k] ψ = ((-1 : ℂ) ^ k) • ψ := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        rw [Function.iterate_succ_apply', ih, map_smul, groverStepOp_apply_vec, hOψ]
        have hinner : inner ℂ ψ ψ = (1 : ℂ) := by
          rw [inner_self_eq_norm_sq_to_K, hψ]
          simp
        rw [hinner]
        have hstep : ψ - (2 * 1 : ℂ) • ψ = (-1 : ℂ) • ψ := by
          ext x
          simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
          ring
        rw [hstep, smul_smul, pow_succ]
    rw [hiter r, measureProb_smul]
    simp [θ, ha_zero, a]
  -- Case 2: `a = 1` (all amplitude in `ψ` is marked).
  by_cases ha_one : a = 1
  · have hb0 : badProj P ψ = 0 := by
      have hsq : ‖badProj P ψ‖ ^ 2 = 0 := by
        rw [norm_sq_badProj, hψ, one_pow]
        linarith [ha_one]
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq)
    have hgψ : goodProj P ψ = ψ := by
      have h := goodProj_add_badProj P ψ
      rwa [hb0, add_zero] at h
    have hOψ : phaseOracleOp P ψ = -ψ := by
      rw [← hgψ, phaseOracleOp_goodProj]
    have hiter : ∀ k : ℕ, (groverStepOp A z₀ P)^[k] ψ = ψ := by
      intro k
      induction k with
      | zero => rfl
      | succ k ih =>
        rw [Function.iterate_succ_apply', ih, groverStepOp_apply_vec, hOψ, inner_neg_right]
        have hinner : inner ℂ ψ ψ = (1 : ℂ) := by
          rw [inner_self_eq_norm_sq_to_K, hψ]
          simp
        rw [hinner]
        ext x
        simp only [PiLp.sub_apply, PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul]
        ring
    rw [hiter r]
    have hθpi : θ = Real.pi / 2 := by simp [θ, ha_one]
    have hneg_sq : ((-1 : ℝ) ^ r) ^ 2 = 1 := by
      rw [← pow_mul, mul_comm r 2, pow_mul]
      norm_num
    have hsin_odd : Real.sin ((2 * (r : ℝ) + 1) * (Real.pi / 2)) ^ 2 = 1 := by
      have harg : (2 * (r : ℝ) + 1) * (Real.pi / 2) = (r : ℝ) * Real.pi + Real.pi / 2 := by ring
      rw [harg, Real.sin_add_pi_div_two, Real.cos_nat_mul_pi, hneg_sq]
    rw [hθpi, hsin_odd]
    exact ha_one
  -- Case 3: `0 < a < 1` (genuine 2D Grover rotation in `span {eg, eb}`).
  have ha_pos : 0 < a := lt_of_le_of_ne ha0 (Ne.symm ha_zero)
  have h1a_pos : 0 < 1 - a := sub_pos.mpr (lt_of_le_of_ne ha1 ha_one)
  set sa := Real.sqrt a
  set sb := Real.sqrt (1 - a)
  have hsa_pos : 0 < sa := Real.sqrt_pos.mpr ha_pos
  have hsb_pos : 0 < sb := Real.sqrt_pos.mpr h1a_pos
  set eg : EuclideanSpace ℂ ι := ((sa : ℂ)⁻¹) • goodProj P ψ
  set eb : EuclideanSpace ℂ ι := ((sb : ℂ)⁻¹) • badProj P ψ
  have hnorm_g : ‖goodProj P ψ‖ = sa := by
    have h1 := norm_sq_goodProj P ψ
    have h2 : sa ^ 2 = a := Real.sq_sqrt ha0
    exact (sq_eq_sq₀ (norm_nonneg _) hsa_pos.le).mp (h1.trans h2.symm)
  have hnorm_b : ‖badProj P ψ‖ = sb := by
    have h1 := norm_sq_badProj P ψ
    rw [hψ, one_pow] at h1
    have h2 : sb ^ 2 = 1 - a := Real.sq_sqrt h1a_pos.le
    exact (sq_eq_sq₀ (norm_nonneg _) hsb_pos.le).mp (h1.trans h2.symm)
  have hnorm_eg : ‖eg‖ = 1 := by
    rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hsa_pos.le, hnorm_g,
      inv_mul_cancel₀ hsa_pos.ne']
  have hnorm_eb : ‖eb‖ = 1 := by
    rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hsb_pos.le, hnorm_b,
      inv_mul_cancel₀ hsb_pos.ne']
  have hinner_eg_eg : inner ℂ eg eg = (1 : ℂ) := by
    rw [inner_self_eq_norm_sq_to_K, hnorm_eg]; simp
  have hinner_eb_eb : inner ℂ eb eb = (1 : ℂ) := by
    rw [inner_self_eq_norm_sq_to_K, hnorm_eb]; simp
  have hinner_eg_eb : inner ℂ eg eb = 0 := by
    simp [eg, eb, inner_smul_left, inner_smul_right, inner_goodProj_badProj]
  have hinner_eb_eg : inner ℂ eb eg = 0 := by
    rw [← inner_conj_symm, hinner_eg_eb, map_zero]
  have hO_eg : phaseOracleOp P eg = -eg := by
    simp [eg, map_smul, phaseOracleOp_goodProj]
  have hO_eb : phaseOracleOp P eb = eb := by
    simp [eb, map_smul, phaseOracleOp_badProj]
  have hψ_decomp : ψ = (Real.sin θ : ℂ) • eg + (Real.cos θ : ℂ) • eb := by
    rw [hsin, hcos]
    simp only [eg, eb, smul_smul]
    have hsa_c : (sa : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hsa_pos.ne'
    have hsb_c : (sb : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hsb_pos.ne'
    rw [mul_inv_cancel₀ hsa_c, mul_inv_cancel₀ hsb_c, one_smul, one_smul, goodProj_add_badProj]
  have hiter : ∀ k : ℕ,
      (groverStepOp A z₀ P)^[k] ψ =
        ((-1 : ℂ) ^ k) •
          ((Real.sin ((2 * (k : ℝ) + 1) * θ) : ℂ) • eg +
            (Real.cos ((2 * (k : ℝ) + 1) * θ) : ℂ) • eb) := by
    intro k
    induction k with
    | zero =>
      simp [hψ_decomp]
    | succ k ih =>
      rw [Function.iterate_succ_apply', ih, map_smul]
      have hstep := groverStep_plane_step A z₀ P eg eb θ ((2 * (k : ℝ) + 1) * θ)
        hψ_decomp hO_eg hO_eb hinner_eg_eg hinner_eb_eb hinner_eg_eb hinner_eb_eg
      have harg : (2 * (k : ℝ) + 1) * θ + 2 * θ = (2 * ((k + 1 : ℕ) : ℝ) + 1) * θ := by
        push_cast; ring
      rw [harg] at hstep
      rw [hstep, smul_smul, pow_succ]
  rw [hiter r, measureProb_smul]
  have hnorm_neg1 : ‖(-1 : ℂ) ^ r‖ ^ 2 = 1 := by simp
  rw [hnorm_neg1, one_mul, measureProb]
  have hsum_eg : ∑ x ∈ S, ‖eg.ofLp x‖ ^ 2 = 1 := by
    have h : ∑ x ∈ S, ‖eg.ofLp x‖ ^ 2 = ‖eg‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Finset.sum_filter]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      simp only [eg, goodProj, PiLp.smul_apply, smul_eq_mul]
      split_ifs <;> simp
    rw [h, hnorm_eg, one_pow]
  calc
    ∑ x ∈ S, ‖((Real.sin ((2 * (r : ℝ) + 1) * θ) : ℂ) • eg +
        (Real.cos ((2 * (r : ℝ) + 1) * θ) : ℂ) • eb).ofLp x‖ ^ 2
      = ∑ x ∈ S, Real.sin ((2 * (r : ℝ) + 1) * θ) ^ 2 * ‖eg.ofLp x‖ ^ 2 := by
        refine Finset.sum_congr rfl fun x hx ↦ ?_
        have hPx : P x := (Finset.mem_filter.mp hx).2
        have heb0 : eb.ofLp x = 0 := by simp [eb, badProj, hPx]
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, heb0, mul_zero, add_zero,
          norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    _ = Real.sin ((2 * (r : ℝ) + 1) * θ) ^ 2 * ∑ x ∈ S, ‖eg.ofLp x‖ ^ 2 := by
        rw [← Finset.mul_sum]
    _ = Real.sin ((2 * (r : ℝ) + 1) * θ) ^ 2 := by rw [hsum_eg, mul_one]

/-- Optimal Grover iteration count $r^* = \lfloor \pi / (4\theta) \rfloor$ for
$\theta = \mathrm{searchAngle}(N, M) = \arcsin\sqrt{M / N}$ (`main.tex:220-221`). -/
noncomputable def optimalGroverIterations (N M : ℕ) : ℕ :=
  ⌊Real.pi / (4 * searchAngle N M)⌋₊

/-- Elementary trigonometric lower bound for amplitude amplification: for any $0 < M \le N$,
running $r^* = \lfloor \pi / (4\theta) \rfloor$ iterations satisfies both the iteration bound
$r^* \le \frac{\pi}{4}\sqrt{N / M}$ and the success-probability lower bound
$\max(M / N, 1 - M / N) \le \sin^2((2r^* + 1)\theta)$ (and in particular $\ge 1/2$). -/
theorem sin_sq_optimalGroverIterations_ge {N M : ℕ} (hM : 0 < M) (hMN : M ≤ N) :
    max ((M : ℝ) / (N : ℝ)) (1 - (M : ℝ) / (N : ℝ)) ≤
        Real.sin ((2 * (optimalGroverIterations N M : ℝ) + 1) * searchAngle N M) ^ 2 ∧
      (optimalGroverIterations N M : ℝ) ≤ Real.pi / 4 * Real.sqrt ((N : ℝ) / (M : ℝ)) := by
  have hN : 0 < N := lt_of_lt_of_le hM hMN
  have hM0 : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  have hN0 : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  set θ := searchAngle N M
  set a : ℝ := (M : ℝ) / (N : ℝ)
  have ha_pos : 0 < a := div_pos hM0 hN0
  have ha_le : a ≤ 1 := (div_le_one hN0).mpr (Nat.cast_le.mpr hMN)
  have hsin : Real.sin θ = Real.sqrt a := sin_searchAngle hMN
  have hθ_pos : 0 < θ := Real.arcsin_pos.mpr (Real.sqrt_pos.mpr ha_pos)
  have hθ_le : θ ≤ Real.pi / 2 := Real.arcsin_le_pi_div_two _
  set r := optimalGroverIterations N M
  have hr1 : (r : ℝ) ≤ Real.pi / (4 * θ) := Nat.floor_le (by positivity)
  have hr2 : Real.pi / (4 * θ) < (r : ℝ) + 1 := Nat.lt_floor_add_one _
  refine ⟨?_, ?_⟩
  · by_cases hhalf : a ≤ 1 / 2
    · rw [max_eq_right (by linarith)]
      set y := (2 * (r : ℝ) + 1) * θ
      have hy1 : y ≤ Real.pi / 2 + θ := by
        nlinarith [(le_div_iff₀ (by positivity : 0 < 4 * θ)).mp hr1,
          show y = (2 * (r : ℝ) + 1) * θ from rfl]
      have hy2 : Real.pi / 2 - θ < y := by
        nlinarith [(div_lt_iff₀ (by positivity : 0 < 4 * θ)).mp hr2,
          show y = (2 * (r : ℝ) + 1) * θ from rfl]
      have hcos : Real.cos y ^ 2 ≤ Real.sin θ ^ 2 := by
        rw [← Real.sin_pi_div_two_sub]
        have h1 : Real.sin (Real.pi / 2 - y) ≤ Real.sin θ :=
          Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) hθ_le (by linarith)
        have h2 : -Real.sin θ ≤ Real.sin (Real.pi / 2 - y) := by
          rw [← Real.sin_neg]
          exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) (by linarith)
        nlinarith
      rw [hsin, Real.sq_sqrt ha_pos.le] at hcos
      nlinarith [Real.sin_sq_add_cos_sq y]
    · push Not at hhalf
      rw [max_eq_left (by linarith)]
      have hpi4_lt_θ : Real.pi / 4 < θ := by
        have hsin_pi4 : Real.sin (Real.pi / 4) < Real.sin θ := by
          rw [Real.sin_pi_div_four, hsin]
          have h1 : (Real.sqrt 2 / 2) ^ 2 = 1 / 2 := by
            rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
          have h2 : (Real.sqrt a) ^ 2 = a := Real.sq_sqrt ha_pos.le
          nlinarith [Real.sqrt_nonneg 2, Real.sqrt_nonneg a]
        by_contra hle
        push Not at hle
        have hmono := Real.sin_le_sin_of_le_of_le_pi_div_two
          (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos]) hle
        linarith
      have hdiv_lt : Real.pi / (4 * θ) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
      have hr0 : r = 0 := Nat.floor_eq_zero.mpr hdiv_lt
      rw [hr0]
      simp [hsin, Real.sq_sqrt ha_pos.le]
  · have hsin_le : Real.sin θ ≤ θ := Real.sin_le hθ_pos.le
    calc
      (r : ℝ) ≤ Real.pi / (4 * θ) := hr1
      _ ≤ Real.pi / (4 * Real.sin θ) := by
        gcongr
        rw [hsin]
        exact mul_pos (by norm_num) (Real.sqrt_pos.mpr ha_pos)
      _ = Real.pi / 4 * Real.sqrt ((N : ℝ) / (M : ℝ)) := by
        rw [hsin, Real.sqrt_div hM0.le, Real.sqrt_div hN0.le]
        have hsM : Real.sqrt (M : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hM0).ne'
        have hsN : Real.sqrt (N : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hN0).ne'
        field_simp

end AmplitudeAmplification

section Theorem1

variable {P : Type u} {T : Type v} [Fintype P] [Fintype T] [DecidableEq P] [DecidableEq T]

/-- Quantum state produced by Algorithm 1 after Phase I and `r` Grover iterations of Phase II
targeting `μ_d` (`main.tex:145-249`). -/
noncomputable def groverState (N : QPNNet P T) (eT : T ≃ Fin (Fintype.card T)) (n p : ℕ)
    (μ₀ μ_d : MarkingReg P n) (r : ℕ) : AlgoState P T n p :=
  (groverStepOp (phaseIOp N eT n p μ₀) (zeroBasis P T n p) (fun x ↦ x.1 = μ_d))^[r]
    (phaseIState N eT n p μ₀)

/-- Probability of measuring target marking `μ_d` in the marking register `M` of state `ψ`
(Algorithm 1, Step 12, `main.tex:244-248`), defined via `Cslib.Quantum.measureProb`. -/
noncomputable def markingMeasureProb {n p : ℕ} (ψ : AlgoState P T n p) (μ_d : MarkingReg P n) :
    ℝ :=
  measureProb ψ (Finset.univ.filter fun x : AlgoBasis P T n p ↦ x.1 = μ_d)

/-- Optimal Grover iteration count for Algorithm 1 with bound `p` targeting `μ_d`. -/
noncomputable def algoOptimalIterations (N : QPNNet P T) (eT : T ≃ Fin (Fintype.card T))
    (p : ℕ) (μ₀ μ_d : P → ℕ) : ℕ :=
  optimalGroverIterations ((2 ^ transWidth (Fintype.card T)) ^ p) (solutionCount N eT p μ₀ μ_d)

/-- Whenever `μ_d` is reachable within `p` steps, `algoOptimalIterations` is bounded by
$\frac{\pi}{4}\sqrt{K^p / M_{\mathrm{sol}}}$. -/
theorem algoOptimalIterations_le (N : QPNNet P T) (eT : T ≃ Fin (Fintype.card T))
    {p : ℕ} {μ₀ μ_d : P → ℕ} (hreach : N.ReachableWithin p μ₀ μ_d) :
    (algoOptimalIterations N eT p μ₀ μ_d : ℝ) ≤
      Real.pi / 4 * Real.sqrt ((((2 ^ transWidth (Fintype.card T)) ^ p : ℕ) : ℝ) /
        (solutionCount N eT p μ₀ μ_d : ℝ)) := by
  have hMpos : 0 < solutionCount N eT p μ₀ μ_d :=
    (reachableWithin_iff_zero_lt_solutionCount N eT p μ₀ μ_d).mp hreach
  have hMN : solutionCount N eT p μ₀ μ_d ≤ (2 ^ transWidth (Fintype.card T)) ^ p :=
    solutionCount_le N eT p μ₀ μ_d
  exact (sin_sq_optimalGroverIterations_ge hMpos hMN).2

/-- Single-shot acceptance probability of Algorithm 1 at its optimal Grover iteration count. -/
noncomputable def algoSingleShotProb (N : QPNNet P T) (eT : T ≃ Fin (Fintype.card T))
    {n : ℕ} (p : ℕ) {μ₀ μ_d : P → ℕ} (hμ₀ : ∀ q, μ₀ q ≤ n) (hμ_d : ∀ q, μ_d q ≤ n) : ℝ :=
  markingMeasureProb
    (groverState N eT n p (encodeMarking n μ₀ hμ₀) (encodeMarking n μ_d hμ_d)
      (algoOptimalIterations N eT p μ₀ μ_d))
    (encodeMarking n μ_d hμ_d)

/-- Exact Phase-I marking measurement probability before Grover iterations:
`solutionCount / (2 ^ transWidth |T|) ^ p`. -/
theorem markingMeasureProb_phaseIState (N : QPNNet P T) (hcons : N.IsConservative)
    (eT : T ≃ Fin (Fintype.card T)) {n p : ℕ} {μ₀ μ_d : P → ℕ}
    (hsum : ∑ q : P, μ₀ q ≤ n) (hμ₀ : ∀ q, μ₀ q ≤ n) (hμ_d : ∀ q, μ_d q ≤ n) :
    markingMeasureProb (phaseIState N eT n p (encodeMarking n μ₀ hμ₀))
        (encodeMarking n μ_d hμ_d) =
      (solutionCount N eT p μ₀ μ_d : ℝ) / ((2 ^ transWidth (Fintype.card T)) ^ p : ℝ) := by
  set K := 2 ^ transWidth (Fintype.card T)
  have hKpos : (0 : ℝ) < (K ^ p : ℕ) := by positivity
  unfold markingMeasureProb measureProb
  rw [Finset.sum_filter]
  have hterm : ∀ x : AlgoBasis P T n p,
      (if x.1 = encodeMarking n μ_d hμ_d then
        ‖(phaseIState N eT n p (encodeMarking n μ₀ hμ₀)).ofLp x‖ ^ 2 else 0) =
      if x.1 = encodeMarking n (traceMarking N eT μ₀ x.2.1)
          (traceMarking_le N hcons eT hsum x.2.1) ∧
          x.2.2 = traceFired N eT μ₀ x.2.1 ∧ traceMarking N eT μ₀ x.2.1 = μ_d then
        ((K ^ p : ℕ) : ℝ)⁻¹ else 0 := by
    intro x
    rw [phaseIState_apply N hcons eT hsum hμ₀ x]
    by_cases h1 : x.1 = encodeMarking n (traceMarking N eT μ₀ x.2.1)
          (traceMarking_le N hcons eT hsum x.2.1) ∧ x.2.2 = traceFired N eT μ₀ x.2.1
    · have heq_iff : x.1 = encodeMarking n μ_d hμ_d ↔ traceMarking N eT μ₀ x.2.1 = μ_d := by
        rw [h1.1]
        exact ⟨fun h ↦ encodeMarking_injective n _ _ h, fun h ↦ encodeMarking_congr n _ _ h⟩
      by_cases h2 : traceMarking N eT μ₀ x.2.1 = μ_d
      · have hx1 : x.1 = encodeMarking n μ_d hμ_d := heq_iff.mpr h2
        have h3 : x.1 = encodeMarking n (traceMarking N eT μ₀ x.2.1)
            (traceMarking_le N hcons eT hsum x.2.1) ∧
            x.2.2 = traceFired N eT μ₀ x.2.1 ∧ traceMarking N eT μ₀ x.2.1 = μ_d :=
          ⟨h1.1, h1.2, h2⟩
        rw [ite_eq_left_iff.mpr (fun hc ↦ absurd hx1 hc),
            ite_eq_left_iff.mpr (fun hc ↦ absurd h1 hc),
            ite_eq_left_iff.mpr (fun hc ↦ absurd h3 hc)]
        rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), inv_pow,
          Real.sq_sqrt hKpos.le]
      · have hx1 : x.1 ≠ encodeMarking n μ_d hμ_d := mt heq_iff.mp h2
        have h3 : ¬ (x.1 = encodeMarking n (traceMarking N eT μ₀ x.2.1)
            (traceMarking_le N hcons eT hsum x.2.1) ∧
            x.2.2 = traceFired N eT μ₀ x.2.1 ∧ traceMarking N eT μ₀ x.2.1 = μ_d) :=
          fun hc ↦ h2 hc.2.2
        rw [ite_eq_right_iff.mpr (fun hc ↦ absurd hc hx1),
            ite_eq_right_iff.mpr (fun hc ↦ absurd hc h3)]
    · have hnot : ¬ (x.1 = encodeMarking n (traceMarking N eT μ₀ x.2.1)
          (traceMarking_le N hcons eT hsum x.2.1) ∧
          x.2.2 = traceFired N eT μ₀ x.2.1 ∧ traceMarking N eT μ₀ x.2.1 = μ_d) :=
        fun hc ↦ h1 ⟨hc.1, hc.2.1⟩
      rw [ite_eq_right_iff.mpr (fun hc ↦ absurd hc h1),
          ite_eq_right_iff.mpr (fun hc ↦ absurd hc hnot)]
      split_ifs <;> simp
  simp_rw [hterm]
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]
  have hcard :
      (Finset.univ.filter fun x : AlgoBasis P T n p ↦
        x.1 = encodeMarking n (traceMarking N eT μ₀ x.2.1)
            (traceMarking_le N hcons eT hsum x.2.1) ∧
          x.2.2 = traceFired N eT μ₀ x.2.1 ∧ traceMarking N eT μ₀ x.2.1 = μ_d).card =
      solutionCount N eT p μ₀ μ_d := by
    rw [solutionCount_eq]
    refine Finset.card_bij (fun x _ ↦ x.2.1) ?_ ?_ ?_
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      exact hx.2.2
    · intro x₁ hx₁ x₂ hx₂ hα
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx₁ hx₂
      rcases x₁ with ⟨r₁, α₁, h₁⟩
      rcases x₂ with ⟨r₂, α₂, h₂⟩
      dsimp only at hα hx₁ hx₂
      subst hα
      exact Prod.ext (hx₁.1.trans hx₂.1.symm) (Prod.ext rfl (hx₁.2.1.trans hx₂.2.1.symm))
    · intro α hα
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hα
      refine ⟨(encodeMarking n (traceMarking N eT μ₀ α)
          (traceMarking_le N hcons eT hsum α), α, traceFired N eT μ₀ α), ?_, rfl⟩
      simp [hα]
  rw [hcard]
  simp only [K, Nat.cast_pow, Nat.cast_ofNat]

/-- **Exact Phase-II Measurement Probability Formula**: after `r` Grover iterations of Algorithm 1,
the probability of measuring target marking `μ_d` in the marking register is exactly
$\sin^2((2r + 1)\,\mathrm{searchAngle}(K^p, M_{\mathrm{sol}}))$. -/
theorem markingMeasureProb_groverState (N : QPNNet P T) (hcons : N.IsConservative)
    (eT : T ≃ Fin (Fintype.card T)) {n p : ℕ} {μ₀ μ_d : P → ℕ}
    (hsum : ∑ q : P, μ₀ q ≤ n) (hμ₀ : ∀ q, μ₀ q ≤ n) (hμ_d : ∀ q, μ_d q ≤ n) (r : ℕ) :
    markingMeasureProb
        (groverState N eT n p (encodeMarking n μ₀ hμ₀) (encodeMarking n μ_d hμ_d) r)
        (encodeMarking n μ_d hμ_d) =
      Real.sin ((2 * (r : ℝ) + 1) *
        searchAngle ((2 ^ transWidth (Fintype.card T)) ^ p) (solutionCount N eT p μ₀ μ_d)) ^ 2 := by
  unfold groverState markingMeasureProb
  rw [phaseIState_eq_phaseIOp_ket_zero, measureProb_groverIter]
  have hprob := markingMeasureProb_phaseIState N hcons eT (p := p) hsum hμ₀ hμ_d
  unfold markingMeasureProb at hprob
  rw [phaseIState_eq_phaseIOp_ket_zero] at hprob
  rw [hprob]
  simp only [searchAngle, Nat.cast_pow, Nat.cast_ofNat]

/-- **Theorem 1 — Soundness (Unreachable Case, `main.tex:311-315`)**: if `μ_d` is not reachable
from `μ₀` within `p` iterations, then for **every** number `r` of Grover iterations, measuring the
marking register produces `μ_d` with probability **exactly `0`** (zero false positives). -/
theorem algorithm1_unreachable_prob_zero (N : QPNNet P T) (hcons : N.IsConservative)
    (eT : T ≃ Fin (Fintype.card T)) {n p : ℕ} {μ₀ μ_d : P → ℕ}
    (hsum : ∑ q : P, μ₀ q ≤ n) (hμ₀ : ∀ q, μ₀ q ≤ n) (hμ_d : ∀ q, μ_d q ≤ n)
    (hunreach : ¬ N.ReachableWithin p μ₀ μ_d) (r : ℕ) :
    markingMeasureProb
        (groverState N eT n p (encodeMarking n μ₀ hμ₀) (encodeMarking n μ_d hμ_d) r)
        (encodeMarking n μ_d hμ_d) = 0 := by
  rw [markingMeasureProb_groverState N hcons eT hsum hμ₀ hμ_d r]
  have hM0 : solutionCount N eT p μ₀ μ_d = 0 := by
    by_contra hne
    exact hunreach ((reachableWithin_iff_zero_lt_solutionCount N eT p μ₀ μ_d).mpr
      (Nat.pos_of_ne_zero hne))
  rw [hM0, searchAngle_zero, mul_zero, Real.sin_zero, zero_pow (by norm_num)]

/-- **Theorem 1 — Completeness (Reachable Case, `main.tex:303-310`)**: if `μ_d` is reachable from
`μ₀` within `p` iterations, then at `r* = algoOptimalIterations N eT p μ₀ μ_d` Grover iterations
(bounded by $\frac{\pi}{4}\sqrt{K^p / M_{\mathrm{sol}}}$), measuring the marking register returns
`μ_d` with probability at least $\max(a, 1 - a) \ge 1/2$ where $a = M_{\mathrm{sol}} / K^p$. -/
theorem algorithm1_reachable_prob_ge (N : QPNNet P T) (hcons : N.IsConservative)
    (eT : T ≃ Fin (Fintype.card T)) {n p : ℕ} {μ₀ μ_d : P → ℕ}
    (hsum : ∑ q : P, μ₀ q ≤ n) (hμ₀ : ∀ q, μ₀ q ≤ n) (hμ_d : ∀ q, μ_d q ≤ n)
    (hreach : N.ReachableWithin p μ₀ μ_d) :
    max ((solutionCount N eT p μ₀ μ_d : ℝ) / ((2 ^ transWidth (Fintype.card T)) ^ p : ℝ))
          (1 - (solutionCount N eT p μ₀ μ_d : ℝ) / ((2 ^ transWidth (Fintype.card T)) ^ p : ℝ)) ≤
        algoSingleShotProb N eT p hμ₀ hμ_d ∧
      (1 / 2 : ℝ) ≤ algoSingleShotProb N eT p hμ₀ hμ_d ∧
      (algoOptimalIterations N eT p μ₀ μ_d : ℝ) ≤
        Real.pi / 4 * Real.sqrt ((((2 ^ transWidth (Fintype.card T)) ^ p : ℕ) : ℝ) /
          (solutionCount N eT p μ₀ μ_d : ℝ)) := by
  set K := 2 ^ transWidth (Fintype.card T)
  set M := solutionCount N eT p μ₀ μ_d
  have hMpos : 0 < M := (reachableWithin_iff_zero_lt_solutionCount N eT p μ₀ μ_d).mp hreach
  have hMN : M ≤ K ^ p := solutionCount_le N eT p μ₀ μ_d
  have hprob := markingMeasureProb_groverState N hcons eT (p := p) hsum hμ₀ hμ_d
    (algoOptimalIterations N eT p μ₀ μ_d)
  have ⟨hge, hiter⟩ := sin_sq_optimalGroverIterations_ge hMpos hMN
  have hge' : max ((M : ℝ) / ((K ^ p : ℕ) : ℝ)) (1 - (M : ℝ) / ((K ^ p : ℕ) : ℝ)) ≤
      algoSingleShotProb N eT p hμ₀ hμ_d := by
    unfold algoSingleShotProb
    rw [hprob]
    exact hge
  have hhalf : (1 / 2 : ℝ) ≤
      max ((M : ℝ) / ((K ^ p : ℕ) : ℝ)) (1 - (M : ℝ) / ((K ^ p : ℕ) : ℝ)) := by
    rcases le_total ((M : ℝ) / ((K ^ p : ℕ) : ℝ)) (1 / 2) with h | h
    · exact le_trans (by linarith) (le_max_right _ _)
    · exact le_trans h (le_max_left _ _)
  exact ⟨by simpa [K, M] using hge', le_trans hhalf hge', hiter⟩

/-- **Theorem 1 — Multi-Shot High-Probability Decision (`main.tex:295-317`)**: because Algorithm 1
has one-sided error (`0` false positives), repeating `s` independent runs at optimal Grover
iterations and reporting *Reachable* iff at least one shot measures `μ_d` succeeds with probability
`1 - (1 - pSucc)^s ≥ 1 - 2^{-s}` when reachable, and accepts with probability **exactly `0`** when
unreachable. -/
theorem algorithm1_boosted_correctness (N : QPNNet P T) (hcons : N.IsConservative)
    (eT : T ≃ Fin (Fintype.card T)) {n p : ℕ} {μ₀ μ_d : P → ℕ}
    (hsum : ∑ q : P, μ₀ q ≤ n) (hμ₀ : ∀ q, μ₀ q ≤ n) (hμ_d : ∀ q, μ_d q ≤ n) (s : ℕ) :
    (N.ReachableWithin p μ₀ μ_d →
        1 - (1 / 2 : ℝ) ^ s ≤ 1 - (1 - algoSingleShotProb N eT p hμ₀ hμ_d) ^ s) ∧
      (¬ N.ReachableWithin p μ₀ μ_d →
        1 - (1 - algoSingleShotProb N eT p hμ₀ hμ_d) ^ s = 0) := by
  refine ⟨fun hreach ↦ ?_, fun hunreach ↦ ?_⟩
  · have ⟨_, hhalf, _⟩ := algorithm1_reachable_prob_ge N hcons eT hsum hμ₀ hμ_d hreach
    have hp1 : algoSingleShotProb N eT p hμ₀ hμ_d ≤ 1 := by
      unfold algoSingleShotProb markingMeasureProb
      have hle := measureProb_le_measureProb_univ
        (groverState N eT n p (encodeMarking n μ₀ hμ₀) (encodeMarking n μ_d hμ_d)
          (algoOptimalIterations N eT p μ₀ μ_d))
        (Finset.univ.filter fun x : AlgoBasis P T n p ↦ x.1 = encodeMarking n μ_d hμ_d)
      have hnorm : ∀ k, ‖groverState N eT n p (encodeMarking n μ₀ hμ₀)
          (encodeMarking n μ_d hμ_d) k‖ = 1 := by
        intro k
        unfold groverState
        induction k with
        | zero => exact norm_phaseIState N eT n p _
        | succ k ih =>
          rw [Function.iterate_succ_apply', LinearIsometryEquiv.norm_map, ih]
      rw [measureProb_univ, hnorm, one_pow] at hle
      exact hle
    have hpow : (1 - algoSingleShotProb N eT p hμ₀ hμ_d) ^ s ≤ (1 / 2 : ℝ) ^ s :=
      pow_le_pow_left₀ (by linarith) (by linarith) s
    linarith
  · have hp0 : algoSingleShotProb N eT p hμ₀ hμ_d = 0 :=
      algorithm1_unreachable_prob_zero N hcons eT hsum hμ₀ hμ_d hunreach _
    rw [hp0, sub_zero, one_pow, sub_self]

/-- **Corollary (Unbounded Reachability in Conservative QPNs)**: combining Definition 3 and
Theorem 1, setting `p = maxMarkings (∑ q, μ₀ q) |P| - 1` makes Algorithm 1 decide full unbounded
reachability `N.Reachable μ₀ μ_d` with zero false positives and multi-shot success probability
`≥ 1 - 2^{-s}`. -/
theorem algorithm1_decides_conservative_reachability (N : QPNNet P T) (hcons : N.IsConservative)
    (eT : T ≃ Fin (Fintype.card T)) {n : ℕ} {μ₀ μ_d : P → ℕ}
    (hsum : ∑ q : P, μ₀ q ≤ n) (hμ₀ : ∀ q, μ₀ q ≤ n) (hμ_d : ∀ q, μ_d q ≤ n) (s : ℕ) :
    (N.Reachable μ₀ μ_d →
        1 - (1 / 2 : ℝ) ^ s ≤
          1 - (1 - algoSingleShotProb N eT (maxMarkings (∑ q : P, μ₀ q) (Fintype.card P) - 1)
            hμ₀ hμ_d) ^ s) ∧
      (¬ N.Reachable μ₀ μ_d →
        1 - (1 - algoSingleShotProb N eT (maxMarkings (∑ q : P, μ₀ q) (Fintype.card P) - 1)
          hμ₀ hμ_d) ^ s = 0) := by
  have hiff := N.reachable_iff_reachableWithin_maxMarkings_sub_one hcons μ₀ μ_d
  have ⟨h1, h2⟩ := algorithm1_boosted_correctness N hcons eT
    (p := maxMarkings (∑ q : P, μ₀ q) (Fintype.card P) - 1) hsum hμ₀ hμ_d s
  exact ⟨fun hr ↦ h1 (hiff.mp hr), fun hu ↦ h2 (fun hr ↦ hu (hiff.mpr hr))⟩

end Theorem1

end Papers.arxiv_2608_21428
